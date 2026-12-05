module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili,
"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube",
arXiv:2609.12427 (v1), https://arxiv.org/abs/2609.12427.
Original paper copyright (c) 2026 Paata Ivanisvili, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_12427.Defs

import PaperLib.Analysis.BooleanFunction.ComplexLaplacian
import PaperLib.Analysis.BooleanFunction.Hypercontractivity
import PaperLib.Analysis.Polynomial.Markov
import Papers.arxiv_2609_12427.AnalyticBounds
import Papers.arxiv_2609_12427.Partition

/-!
# Low-Degree Markov, Homogeneous Bohnenblust–Hille, and Head Square-Function Bounds

Quantitative low-degree estimates for Walsh–Fourier polynomials on the Boolean hypercube,
formalizing the low-degree regime of Section 2 (`lines 224–255`) in Paata Ivanisvili,
*"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube"*
(`arXiv:2609.12427v1`, https://arxiv.org/abs/2609.12427), under standard Lean axioms:
- Pointwise and supremum-norm Markov bounds $\|f^{=r}\|_\infty \le \frac{m^{2r}}{r!}\|f\|_\infty$
  for homogeneous Walsh–Fourier level projections of complex degree-$\le m$ functions, proved via
  restriction along the real noise semigroup $t \mapsto T_t f(x)$ and the iterated algebraic
  Markov derivative inequality on $[-1, 1]$.
- Complex $L^2$–$L^1$ hypercontractivity $\|f\|_2 \le \sqrt{2}\,3^d\,\|f\|_1$ for functions of
  complex Walsh–Fourier degree at most $d$, together with the degree-one homogeneous $\ell_1$
  coefficient bound $\mathcal{S}_1(g) \le 2\|g\|_\infty$.
- Explicit finite dimension-free homogeneous Boolean Bohnenblust–Hille constants `homogBhConst r`
  satisfying $\mathcal{S}_r(g) \le C_r \|g\|_\infty$ on every homogeneous degree-$r$ Walsh
  polynomial ($r \ge 1$), constructed inductively via random coordinate partitions and two-block
  mixed-norm interpolation.
- Uniform low-degree head estimate $H(f) \le K m^{22}\|f\|_\infty$ (`headConst`) and the resulting
  full weighted square-function bound $S_m(f) \le K m^{22}\|f\|_\infty$ for $1 \le m \le 11$.

## Main declarations

- **Multilinear cube Markov inequality on level projections**:
  - `Papers.«arxiv-2609.12427».norm_fourierLevelProjC_apply_le`,
    `Papers.«arxiv-2609.12427».norm_fourierLevelProjC_le`.
- **Complex $L^2$–$L^1$ hypercontractivity and degree-one coefficient bound**:
  - `Papers.«arxiv-2609.12427».cubeLpNormC_two_le_sqrt_two_mul_one`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm_one_le`.
- **Homogeneous Boolean Bohnenblust–Hille constants**:
  - `Papers.«arxiv-2609.12427».homogBhConst`, `Papers.«arxiv-2609.12427».homogBhConst_def`,
    `Papers.«arxiv-2609.12427».homogBhConst_zero`, `Papers.«arxiv-2609.12427».homogBhConst_one`,
    `Papers.«arxiv-2609.12427».homogBhConst_succ_succ`,
    `Papers.«arxiv-2609.12427».homogBhConst_pos`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm_le_homogBhConst`.
- **Low-degree head square-function bound**:
  - `Papers.«arxiv-2609.12427».headConst`, `Papers.«arxiv-2609.12427».headConst_def`,
    `Papers.«arxiv-2609.12427».headConst_pos`,
    `Papers.«arxiv-2609.12427».lowDegreeSquareFun_le`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_le_of_le_eleven`.

## Source correspondence

- `arXiv:2609.12427v1`, Section 2 (`\label{sec:proof}`, `lines 224–255`):
  - Homogeneous level Markov inequality $|f^{=r}(x)| \le \frac{m^{2r}}{r!}\|f\|_\infty$
    (`lines 224–243`): `Papers.«arxiv-2609.12427».norm_fourierLevelProjC_apply_le`,
    `Papers.«arxiv-2609.12427».norm_fourierLevelProjC_le`.
  - Homogeneous Bohnenblust–Hille constants $C_r$ (`lines 244–248`):
    `Papers.«arxiv-2609.12427».cubeLpNormC_two_le_sqrt_two_mul_one`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm_one_le`,
    `Papers.«arxiv-2609.12427».homogBhConst`, `Papers.«arxiv-2609.12427».homogBhConst_pos`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm_le_homogBhConst`.
  - Low-degree head estimate `\label{eq:head}` (`lines 249–255`, plus `lines 215–216` for
    $m \le 11$): `Papers.«arxiv-2609.12427».headConst`, `Papers.«arxiv-2609.12427».headConst_pos`,
    `Papers.«arxiv-2609.12427».lowDegreeSquareFun_le`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_le_of_le_eleven`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2609_12427

open BooleanFunction

open scoped BigOperators BooleanFunction

/-! ### Multilinear Cube Markov Inequality on Homogeneous Level Projections -/

section LevelMarkov

private lemma fourierLevelProjC_complexNoiseOp {ι : Type*} [Fintype ι] (k : ℕ) (z : ℂ)
    (f : (ι → Bool) → ℂ) (x : ι → Bool) :
    fourierLevelProjC k (complexNoiseOp z f) x = z ^ k * fourierLevelProjC k f x := by
  rw [fourierLevelProjC_def, fourierLevelProjC_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [fourierCoeffC_complexNoiseOp, (Finset.mem_powersetCard.mp hS).2]
  ring

private lemma norm_complexNoiseOp_real_apply_le_norm {ι : Type*} [Fintype ι] {t : ℝ}
    (ht : |t| ≤ 1) (f : (ι → Bool) → ℂ) (x : ι → Bool) :
    ‖complexNoiseOp (t : ℂ) f x‖ ≤ ‖f‖ := by
  calc
    ‖complexNoiseOp (t : ℂ) f x‖ ≤ noiseOp t (fun y ↦ ‖f y‖) x :=
      norm_complexNoiseOp_real_le ht f x
    _ ≤ noiseOp t (fun _ ↦ ‖f‖) x :=
      noiseOp_mono ht (norm_le_pi_norm f) x
    _ = ‖f‖ := congr_fun (noiseOp_const t ‖f‖) x

private lemma prod_range_sub_sq_le_pow {m r : ℕ} (hrm : r ≤ m) :
    ∏ j ∈ Finset.range r, ((m : ℝ) - (j : ℝ)) ^ 2 ≤ (m : ℝ) ^ (2 * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ]
    have hrm_le : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hterm : ((m : ℝ) - (r : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hmul := mul_le_mul (ih (by omega)) hterm (sq_nonneg _) (by positivity)
    exact hmul.trans_eq (by ring)

private lemma abs_re_mul_fourierLevelProjC_le {ι : Type*} [Fintype ι] {m r : ℕ} (hrm : r ≤ m)
    {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) (x : ι → Bool) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    |(u * fourierLevelProjC r f x).re| ≤ ((m : ℝ) ^ (2 * r) / (r.factorial : ℝ)) * ‖f‖ := by
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (u * fourierLevelProjC k f x).re * Polynomial.X ^ k
  have hP_coeff : ∀ j : ℕ, P.coeff j =
      if j ≤ m then (u * fourierLevelProjC j f x).re else 0 := fun j ↦ by
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hjm : j ≤ m
    · rw [ite_eq_left hjm, Finset.sum_eq_single j]
      · exact ite_eq_left rfl
      · intro k _ hkj
        exact ite_eq_right (Ne.symm hkj)
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)) hnot
    · rw [ite_eq_right hjm]
      refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
  have hdeg : ∀ j > m, P.coeff j = 0 := fun j hj ↦ by
    rw [hP_coeff j, ite_eq_right (not_le_of_gt hj)]
  have hP_eval : ∀ t : ℝ, P.eval t = (u * complexNoiseOp (t : ℂ) f x).re := fun t ↦ by
    have hsum := (hf.complexNoiseOp (t : ℂ)).eq_sum_fourierLevelProjC x
    rw [hsum, Finset.mul_sum, Complex.re_sum]
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      fourierLevelProjC_complexNoiseOp, ← Complex.ofReal_pow,
      show u * (((t ^ k : ℝ) : ℂ) * fourierLevelProjC k f x) =
        ((t ^ k : ℝ) : ℂ) * (u * fourierLevelProjC k f x) by ring,
      Complex.re_ofReal_mul]
    ring
  have hbnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ ‖f‖ := fun t ht ↦ by
    have ht_abs : |t| ≤ 1 := abs_le.mpr ht
    calc
      |P.eval t| = |(u * complexNoiseOp (t : ℂ) f x).re| := by rw [hP_eval t]
      _ ≤ ‖u * complexNoiseOp (t : ℂ) f x‖ := Complex.abs_re_le_norm _
      _ = ‖u‖ * ‖complexNoiseOp (t : ℂ) f x‖ := norm_mul u _
      _ ≤ 1 * ‖complexNoiseOp (t : ℂ) f x‖ :=
        mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ = ‖complexNoiseOp (t : ℂ) f x‖ := one_mul _
      _ ≤ ‖f‖ := norm_complexNoiseOp_real_apply_le_norm ht_abs f x
  have hmarkov := Polynomial.abs_eval_iterate_derivative_le_prod_sq_mul hdeg hbnd r
    (x := 0) ⟨by norm_num, by norm_num⟩
  have heval0 : (Polynomial.derivative^[r] P).eval 0 =
      (r.factorial : ℝ) * (u * fourierLevelProjC r f x).re := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, hP_coeff r, ite_eq_left hrm]
  have hrfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [heval0, abs_mul, abs_of_pos hrfac_pos] at hmarkov
  have hprod := mul_le_mul_of_nonneg_right (prod_range_sub_sq_le_pow hrm) (norm_nonneg f)
  rw [div_mul_eq_mul_div, le_div_iff₀ hrfac_pos, mul_comm]
  exact hmarkov.trans hprod

/-- Pointwise Markov bound $\|f^{=r}(x)\| \le \frac{m^{2r}}{r!}\,\|f\|_\infty$ for the degree-$r$
homogeneous Walsh–Fourier projection of a complex function $f$ on $\iota \to \mathrm{Bool}$ of
Fourier degree at most $m$. -/
theorem norm_fourierLevelProjC_apply_le {ι : Type*} [Fintype ι] {m : ℕ}
    {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) (r : ℕ) (x : ι → Bool) :
    ‖fourierLevelProjC r f x‖ ≤ ((m : ℝ) ^ (2 * r) / (r.factorial : ℝ)) * ‖f‖ := by
  rcases lt_or_ge m r with hlt | hrm
  · have hzero : fourierLevelProjC r f x = 0 := by
      rw [fourierLevelProjC_def]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hcard : m < S.card := by
        rw [(Finset.mem_powersetCard.mp hS).2]
        exact hlt
      rw [hasFourierDegreeLEC_iff.mp hf S hcard, zero_mul]
    rw [hzero, norm_zero]
    exact mul_nonneg (by positivity) (norm_nonneg f)
  · set z : ℂ := fourierLevelProjC r f x
    by_cases hz : z = 0
    · rw [hz, norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg f)
    · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let u : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)
      have hu_norm : ‖u‖ ≤ 1 := by
        dsimp [u]
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hnz.le,
          div_self hnz.ne']
      have huz_re : (u * z).re = ‖z‖ := by
        dsimp [u]
        rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnz.ne'), Complex.ofReal_re]
      have hbound := abs_re_mul_fourierLevelProjC_le hrm hf x hu_norm
      simpa only [z, huz_re, abs_of_pos hnz] using hbound

/-- Supremum-norm Markov bound $\|f^{=r}\|_\infty \le \frac{m^{2r}}{r!}\,\|f\|_\infty$ for the
degree-$r$ homogeneous Walsh–Fourier projection of a complex function $f$ on
$\iota \to \mathrm{Bool}$ of Fourier degree at most $m$. -/
theorem norm_fourierLevelProjC_le {ι : Type*} [Fintype ι] {m : ℕ}
    {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) (r : ℕ) :
    ‖fourierLevelProjC r f‖ ≤ ((m : ℝ) ^ (2 * r) / (r.factorial : ℝ)) * ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg f))).mpr
    (norm_fourierLevelProjC_apply_le hf r)

end LevelMarkov

/-! ### Complex $L^2$–$L^1$ Hypercontractivity and Degree-One Coefficient Bound -/

section HypercontractivityAndDegreeOne

/-- Complex $L^2$–$L^1$ hypercontractive moment bound $\|f\|_2 \le \sqrt{2}\,3^d\,\|f\|_1$ for any
complex function $f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier degree at most
$d$. -/
theorem cubeLpNormC_two_le_sqrt_two_mul_one {ι : Type*} [Fintype ι] {d : ℕ}
    {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC d f) :
    cubeLpNormC 2 f ≤ Real.sqrt 2 * (3 : ℝ) ^ d * cubeLpNormC 1 f := by
  obtain ⟨hre, him⟩ := hasFourierDegreeLEC_iff_re_im.mp hf
  have hre_l1 : cubeLpNorm 1 (fun x ↦ (f x).re) ≤ cubeLpNormC 1 f := by
    rw [cubeLpNorm_one, cubeLpNormC_one]
    exact cubeExpect_mono fun x ↦ Complex.abs_re_le_norm (f x)
  have him_l1 : cubeLpNorm 1 (fun x ↦ (f x).im) ≤ cubeLpNormC 1 f := by
    rw [cubeLpNorm_one, cubeLpNormC_one]
    exact cubeExpect_mono fun x ↦ Complex.abs_im_le_norm (f x)
  have hre_l2 : cubeLpNorm 2 (fun x ↦ (f x).re) ≤ (3 : ℝ) ^ d * cubeLpNormC 1 f :=
    hre.cubeLpNorm_two_le_one.trans (mul_le_mul_of_nonneg_left hre_l1 (by positivity))
  have him_l2 : cubeLpNorm 2 (fun x ↦ (f x).im) ≤ (3 : ℝ) ^ d * cubeLpNormC 1 f :=
    him.cubeLpNorm_two_le_one.trans (mul_le_mul_of_nonneg_left him_l1 (by positivity))
  have hsq_decomp : cubeLpNormC 2 f ^ 2 =
      cubeLpNorm 2 (fun x ↦ (f x).re) ^ 2 + cubeLpNorm 2 (fun x ↦ (f x).im) ^ 2 := by
    rw [cubeLpNormC_two_sq, cubeLpNorm_two_sq, cubeLpNorm_two_sq, ← cubeExpect_add]
    congr 1
    ext x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hsq_le : cubeLpNormC 2 f ^ 2 ≤ (Real.sqrt 2 * (3 : ℝ) ^ d * cubeLpNormC 1 f) ^ 2 := by
    have hre_sq := pow_le_pow_left₀ (cubeLpNorm_nonneg 2 _) hre_l2 2
    have him_sq := pow_le_pow_left₀ (cubeLpNorm_nonneg 2 _) him_l2 2
    have hrhs_eq : (Real.sqrt 2 * (3 : ℝ) ^ d * cubeLpNormC 1 f) ^ 2 =
        2 * ((3 : ℝ) ^ d * cubeLpNormC 1 f) ^ 2 := by
      rw [mul_assoc, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  exact le_of_sq_le_sq hsq_le (mul_nonneg (by positivity) (cubeLpNormC_nonneg 1 f))

/-- Degree-one homogeneous Bohnenblust–Hille bound $\mathcal{S}_1(g) \le 2\,\|g\|_\infty$ for any
homogeneous degree-$1$ Walsh polynomial $g : (\iota \to \mathrm{Bool}) \to \mathbb{C}$. -/
theorem levelCoeffNorm_one_le {ι : Type*} [Fintype ι]
    {g : (ι → Bool) → ℂ} (hg : IsWalshHomogeneous 1 g) :
    levelCoeffNorm 1 g ≤ 2 * ‖g‖ := by
  have hpt : ∀ x : ι → Bool, ‖g x‖ ≤ ‖g‖ := norm_le_pi_norm g
  have hlhs : levelCoeffNorm 1 g = ∑ i : ι, ‖fourierCoeffC g {i}‖ := by
    rw [levelCoeffNorm_def, bhExponent_one, div_one, Real.rpow_one, Finset.powersetCard_one,
      Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ Real.rpow_one _
  have hexp : ∀ x : ι → Bool,
      g x = ∑ i : ι, fourierCoeffC g {i} * (walshChar {i} x : ℂ) := fun x ↦ by
    rw [hg.eq_sum_powersetCard x, Finset.powersetCard_one, Finset.sum_map]
    rfl
  let xRe : ι → Bool := fun i ↦ by
    classical exact if 0 ≤ (fourierCoeffC g {i}).re then false else true
  let xIm : ι → Bool := fun i ↦ by
    classical exact if 0 ≤ (fourierCoeffC g {i}).im then false else true
  have hval_re : (g xRe).re = ∑ i : ι, |(fourierCoeffC g {i}).re| := by
    classical
    rw [hexp xRe, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [xRe, walshChar_singleton, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    by_cases hpos : 0 ≤ (fourierCoeffC g {i}).re
    · simp [hpos, CommunicationComplexity.boolSign_false, abs_of_nonneg hpos]
    · have hneg : (fourierCoeffC g {i}).re < 0 := lt_of_not_ge hpos
      simp [hpos, CommunicationComplexity.boolSign_true, abs_of_neg hneg]
  have hre_sum : ∑ i : ι, |(fourierCoeffC g {i}).re| ≤ ‖g‖ := by
    calc
      ∑ i : ι, |(fourierCoeffC g {i}).re| = (g xRe).re := hval_re.symm
      _ ≤ |(g xRe).re| := le_abs_self _
      _ ≤ ‖g xRe‖ := Complex.abs_re_le_norm (g xRe)
      _ ≤ ‖g‖ := hpt xRe
  have hval_im : (g xIm).im = ∑ i : ι, |(fourierCoeffC g {i}).im| := by
    classical
    rw [hexp xIm, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [xIm, walshChar_singleton, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
    by_cases hpos : 0 ≤ (fourierCoeffC g {i}).im
    · simp [hpos, CommunicationComplexity.boolSign_false, abs_of_nonneg hpos]
    · have hneg : (fourierCoeffC g {i}).im < 0 := lt_of_not_ge hpos
      simp [hpos, CommunicationComplexity.boolSign_true, abs_of_neg hneg]
  have him_sum : ∑ i : ι, |(fourierCoeffC g {i}).im| ≤ ‖g‖ := by
    calc
      ∑ i : ι, |(fourierCoeffC g {i}).im| = (g xIm).im := hval_im.symm
      _ ≤ |(g xIm).im| := le_abs_self _
      _ ≤ ‖g xIm‖ := Complex.abs_im_le_norm (g xIm)
      _ ≤ ‖g‖ := hpt xIm
  have hnorm_le : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := fun z ↦ by
    refine le_of_sq_le_sq ?_ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, mul_nonneg (abs_nonneg z.re) (abs_nonneg z.im)]
  rw [hlhs]
  calc
    ∑ i : ι, ‖fourierCoeffC g {i}‖
      ≤ ∑ i : ι, (|(fourierCoeffC g {i}).re| + |(fourierCoeffC g {i}).im|) :=
        Finset.sum_le_sum fun i _ ↦ hnorm_le _
    _ = (∑ i : ι, |(fourierCoeffC g {i}).re|) + ∑ i : ι, |(fourierCoeffC g {i}).im| :=
        Finset.sum_add_distrib
    _ ≤ ‖g‖ + ‖g‖ := add_le_add hre_sum him_sum
    _ = 2 * ‖g‖ := by ring

end HypercontractivityAndDegreeOne

/-! ### Qualitative Homogeneous Boolean Bohnenblust–Hille Constants -/

section HomogBhConst

/-- Explicit recursive upper bound $C_r$ on the dimension-free homogeneous degree-$r$ Boolean
Bohnenblust–Hille constant over $\mathbb{C}$. -/
def homogBhConst : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | k + 2 =>
    let e := k + 1
    let r := k + 2
    (((2 : ℝ) ^ r / (r : ℝ)) ^ (1 / bhExponent r)) *
      ((2 * Real.sqrt 2 * (3 : ℝ) ^ e * (r : ℝ) ^ 2) ^ (1 / (r : ℝ))) *
      ((3 * Real.sqrt 2 * homogBhConst e * ((r : ℝ) ^ (2 * e) / (e.factorial : ℝ))) ^
        ((e : ℝ) / (r : ℝ)))

/-- Definitional case splitting of `Papers.«arxiv-2609.12427».homogBhConst`. -/
lemma homogBhConst_def (r : ℕ) :
    homogBhConst r =
      match r with
      | 0 => 1
      | 1 => 2
      | k + 2 =>
        let e := k + 1
        let r' := k + 2
        (((2 : ℝ) ^ r' / (r' : ℝ)) ^ (1 / bhExponent r')) *
          ((2 * Real.sqrt 2 * (3 : ℝ) ^ e * (r' : ℝ) ^ 2) ^ (1 / (r' : ℝ))) *
          ((3 * Real.sqrt 2 * homogBhConst e * ((r' : ℝ) ^ (2 * e) / (e.factorial : ℝ))) ^
            ((e : ℝ) / (r' : ℝ))) := by
  cases r with
  | zero => rfl
  | succ n =>
    cases n <;> rfl

/-- Value of `Papers.«arxiv-2609.12427».homogBhConst` at $r = 0$. -/
@[simp, grind =] lemma homogBhConst_zero : homogBhConst 0 = 1 := rfl

/-- Value of `Papers.«arxiv-2609.12427».homogBhConst` at $r = 1$. -/
@[simp, grind =] lemma homogBhConst_one : homogBhConst 1 = 2 := rfl

/-- Recursive step equation for `Papers.«arxiv-2609.12427».homogBhConst` at $r = k + 2$. -/
lemma homogBhConst_succ_succ (k : ℕ) :
    homogBhConst (k + 2) =
      (((2 : ℝ) ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) ^ (1 / bhExponent (k + 2))) *
        ((2 * Real.sqrt 2 * (3 : ℝ) ^ (k + 1) * ((k + 2 : ℕ) : ℝ) ^ 2) ^
          (1 / ((k + 2 : ℕ) : ℝ))) *
        ((3 * Real.sqrt 2 * homogBhConst (k + 1) *
            (((k + 2 : ℕ) : ℝ) ^ (2 * (k + 1)) / ((k + 1).factorial : ℝ))) ^
          (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) := rfl

/-- Strict positivity $0 < C_r$ of `Papers.«arxiv-2609.12427».homogBhConst` for every $r \in
\mathbb{N}$. -/
theorem homogBhConst_pos (r : ℕ) : 0 < homogBhConst r := by
  match r with
  | 0 => norm_num
  | 1 => norm_num
  | k + 2 =>
    have ih : 0 < homogBhConst (k + 1) := homogBhConst_pos (k + 1)
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
    rw [homogBhConst_succ_succ]
    positivity

private lemma singleton_split_expect_eq {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (g : (ι → Bool) → ℂ) :
    ((r : ℝ) / (2 : ℝ) ^ r) * levelCoeffNorm r g ^ bhExponent r =
      cubeExpect (fun ω : ι → Bool ↦
        ∑ S ∈ (Finset.powersetCard r (Finset.univ : Finset ι)).filter
            (fun S ↦ (S.filter (fun i ↦ ω i = false)).card = 1),
          ‖fourierCoeffC g S‖ ^ bhExponent r) := by
  rw [levelCoeffNorm_rpow hr g, Finset.mul_sum]
  have hterm : ∀ S ∈ Finset.powersetCard r (Finset.univ : Finset ι),
      ((r : ℝ) / (2 : ℝ) ^ r) * ‖fourierCoeffC g S‖ ^ bhExponent r =
        cubeExpect (fun ω : ι → Bool ↦
          if (S.filter (fun i ↦ ω i = false)).card = 1 then
            ‖fourierCoeffC g S‖ ^ bhExponent r
          else 0) := fun S hS ↦ by
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    rw [← cubeExpect_partitionLeftCount_eq_one hScard, mul_comm, ← cubeExpect_smul]
    congr 1
    ext ω
    rw [partitionLeftCount_def]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← cubeExpect_sum]
  congr 1
  ext ω
  rw [Finset.sum_filter]

private lemma rowPoly_isWalshHomogeneous_of_singleton {ι : Type*} [Fintype ι] {k : ℕ}
    {g : (ι → Bool) → ℂ} (hg : IsWalshHomogeneous (k + 2) g) (ω : ι → Bool)
    {A : Finset {i : ι // ω i = false}} (hA : A.card = 1) :
    IsWalshHomogeneous (k + 1) (rowPoly ω g A) := by
  rw [isWalshHomogeneous_iff]
  intro B hB
  rw [fourierCoeffC_rowPoly]
  refine isWalshHomogeneous_iff.mp hg (partitionUnion ω A B) ?_
  rw [card_partitionUnion, hA]
  omega

private lemma colPoly_isWalshHomogeneous_one {ι : Type*} [Fintype ι] {k : ℕ}
    {g : (ι → Bool) → ℂ} (hg : IsWalshHomogeneous (k + 2) g) (ω : ι → Bool)
    {B : Finset {j : ι // ω j = true}} (hB : B.card = k + 1) :
    IsWalshHomogeneous 1 (colPoly ω g B) := by
  rw [isWalshHomogeneous_iff]
  intro A hA
  rw [fourierCoeffC_colPoly]
  refine isWalshHomogeneous_iff.mp hg (partitionUnion ω A B) ?_
  rw [card_partitionUnion, hB]
  omega

private lemma sum_powersetCard_norm_sq_eq_cubeLpNormC_two_sq {α : Type*} [Fintype α] {d : ℕ}
    {h : (α → Bool) → ℂ} (hh : IsWalshHomogeneous d h) :
    ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset α), ‖fourierCoeffC h S‖ ^ 2 =
      cubeLpNormC 2 h ^ 2 := by
  rw [parseval_C h]
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_
  have hne : S.card ≠ d := fun heq ↦
    hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, heq⟩)
  rw [isWalshHomogeneous_iff.mp hh S hne, norm_zero, sq, zero_mul]

private lemma row_mixed_norm_singleton_le {ι : Type*} [Fintype ι] (k : ℕ)
    {g : (ι → Bool) → ℂ} (hg : IsWalshHomogeneous (k + 2) g) (ω : ι → Bool) :
    ((∑ A ∈ Finset.powersetCard 1 (Finset.univ : Finset {i : ι // ω i = false}),
        (∑ B ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset {j : ι // ω j = true}),
            ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2) ^
          ((2 * (1 : ℝ) / (1 + 1)) / 2)) ^
      (1 / (2 * (1 : ℝ) / (1 + 1)))) ≤
      (2 * Real.sqrt 2 * (3 : ℝ) ^ (k + 1) * ((k + 2 : ℕ) : ℝ) ^ 2) * ‖g‖ := by
  let e := k + 1
  let r := k + 2
  let sA := Finset.powersetCard 1 (Finset.univ : Finset {i : ι // ω i = false})
  let sB := Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true})
  have hqd1 : (2 * (1 : ℝ) / (1 + 1)) = 1 := by norm_num
  rw [hqd1, div_one, Real.rpow_one]
  have hrow_term : ∀ A ∈ sA,
      (∑ B ∈ sB, ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
        Real.sqrt 2 * (3 : ℝ) ^ e * cubeLpNormC 1 (rowPoly ω g A) := fun A hA ↦ by
    have hAc : A.card = 1 := (Finset.mem_powersetCard.mp hA).2
    have hhom : IsWalshHomogeneous e (rowPoly ω g A) :=
      rowPoly_isWalshHomogeneous_of_singleton hg ω hAc
    have hparseval : ∑ B ∈ sB, ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2 =
        cubeLpNormC 2 (rowPoly ω g A) ^ 2 := by
      simp_rw [← fourierCoeffC_rowPoly]
      exact sum_powersetCard_norm_sq_eq_cubeLpNormC_two_sq hhom
    have hsqrt : (cubeLpNormC 2 (rowPoly ω g A) ^ 2) ^ ((1 : ℝ) / 2) =
        cubeLpNormC 2 (rowPoly ω g A) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (cubeLpNormC_nonneg 2 _)]
      norm_num
    rw [hparseval, hsqrt]
    exact cubeLpNormC_two_le_sqrt_two_mul_one (HasFourierDegreeLEC.of_isWalshHomogeneous hhom)
  have hsum_l1 : ∑ A ∈ sA, cubeLpNormC 1 (rowPoly ω g A) =
      cubeExpect (fun y : {j : ι // ω j = true} → Bool ↦
        levelCoeffNorm 1 (fun x ↦ g (partitionGlue ω x y))) := by
    simp_rw [cubeLpNormC_one]
    rw [← cubeExpect_sum]
    congr 1
    ext y
    rw [levelCoeffNorm_def, bhExponent_one, div_one, Real.rpow_one]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [rowPoly_def, Real.rpow_one]
  have hslice_le : ∀ y : {j : ι // ω j = true} → Bool,
      levelCoeffNorm 1 (fun x ↦ g (partitionGlue ω x y)) ≤
        2 * ((r : ℝ) ^ 2 * ‖g‖) := fun y ↦ by
    let hy : ({i : ι // ω i = false} → Bool) → ℂ := fun x ↦ g (partitionGlue ω x y)
    have hdeg_y : HasFourierDegreeLEC r hy :=
      hasFourierDegreeLEC_slice_left (HasFourierDegreeLEC.of_isWalshHomogeneous hg) ω y
    have hnorm_y : ‖hy‖ ≤ ‖g‖ := norm_slice_left_le ω g y
    have hproj_norm : ‖fourierLevelProjC 1 hy‖ ≤ (r : ℝ) ^ 2 * ‖g‖ := by
      calc
        ‖fourierLevelProjC 1 hy‖
          ≤ ((r : ℝ) ^ (2 * 1) / ((1 : ℕ).factorial : ℝ)) * ‖hy‖ :=
            norm_fourierLevelProjC_le hdeg_y 1
        _ = (r : ℝ) ^ 2 * ‖hy‖ := by norm_num [Nat.factorial]
        _ ≤ (r : ℝ) ^ 2 * ‖g‖ := mul_le_mul_of_nonneg_left hnorm_y (by positivity)
    calc
      levelCoeffNorm 1 hy = levelCoeffNorm 1 (fourierLevelProjC 1 hy) :=
        (levelCoeffNorm_fourierLevelProjC le_rfl hy).symm
      _ ≤ 2 * ‖fourierLevelProjC 1 hy‖ :=
        levelCoeffNorm_one_le (isWalshHomogeneous_fourierLevelProjC 1 hy)
      _ ≤ 2 * ((r : ℝ) ^ 2 * ‖g‖) := mul_le_mul_of_nonneg_left hproj_norm zero_le_two
  calc
    ∑ A ∈ sA, (∑ B ∈ sB, ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2) ^ ((1 : ℝ) / 2)
      ≤ ∑ A ∈ sA, Real.sqrt 2 * (3 : ℝ) ^ e * cubeLpNormC 1 (rowPoly ω g A) :=
        Finset.sum_le_sum hrow_term
    _ = Real.sqrt 2 * (3 : ℝ) ^ e * ∑ A ∈ sA, cubeLpNormC 1 (rowPoly ω g A) :=
        (Finset.mul_sum _ _ _).symm
    _ = Real.sqrt 2 * (3 : ℝ) ^ e *
          cubeExpect (fun y : {j : ι // ω j = true} → Bool ↦
            levelCoeffNorm 1 (fun x ↦ g (partitionGlue ω x y))) := by
        rw [hsum_l1]
    _ ≤ Real.sqrt 2 * (3 : ℝ) ^ e * (2 * ((r : ℝ) ^ 2 * ‖g‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (cubeExpect_mono hslice_le).trans_eq (cubeExpect_const _)
    _ = (2 * Real.sqrt 2 * (3 : ℝ) ^ e * (r : ℝ) ^ 2) * ‖g‖ := by ring

private lemma col_mixed_norm_singleton_le.{u} (k : ℕ)
    (ih : ∀ {ι' : Type u} [Fintype ι'] {h : (ι' → Bool) → ℂ},
      IsWalshHomogeneous (k + 1) h → levelCoeffNorm (k + 1) h ≤ homogBhConst (k + 1) * ‖h‖)
    {ι : Type u} [Fintype ι] {g : (ι → Bool) → ℂ}
    (hg : IsWalshHomogeneous (k + 2) g) (ω : ι → Bool) :
    ((∑ B ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset {j : ι // ω j = true}),
        (∑ A ∈ Finset.powersetCard 1 (Finset.univ : Finset {i : ι // ω i = false}),
            ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2) ^
          (((2 * ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) + 1)) / 2)) ^
      (1 / ((2 * ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) + 1)))) ≤
      (3 * Real.sqrt 2 * homogBhConst (k + 1) *
        (((k + 2 : ℕ) : ℝ) ^ (2 * (k + 1)) / ((k + 1).factorial : ℝ))) * ‖g‖ := by
  let e := k + 1
  let r := k + 2
  have he1 : 1 ≤ e := by omega
  let qe := bhExponent e
  have hqe_def : (2 * ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) + 1) = qe :=
    (bhExponent_def e).symm
  have hqe_pos : 0 < qe := bhExponent_pos he1
  have h1_le_qe : 1 ≤ qe := one_le_bhExponent he1
  let sA := Finset.powersetCard 1 (Finset.univ : Finset {i : ι // ω i = false})
  let sB := Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true})
  rw [hqe_def]
  have hcol_term : ∀ B ∈ sB,
      (∑ A ∈ sA, ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2) ^ (qe / 2) ≤
        (3 * Real.sqrt 2) ^ qe * cubeExpect (fun x ↦ ‖colPoly ω g B x‖ ^ qe) := fun B hB ↦ by
    have hBc : B.card = e := (Finset.mem_powersetCard.mp hB).2
    have hhom : IsWalshHomogeneous 1 (colPoly ω g B) := colPoly_isWalshHomogeneous_one hg ω hBc
    have hparseval : ∑ A ∈ sA, ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2 =
        cubeLpNormC 2 (colPoly ω g B) ^ 2 := by
      simp_rw [← fourierCoeffC_colPoly]
      exact sum_powersetCard_norm_sq_eq_cubeLpNormC_two_sq hhom
    have hrpow_sq : (cubeLpNormC 2 (colPoly ω g B) ^ 2) ^ (qe / 2) =
        cubeLpNormC 2 (colPoly ω g B) ^ qe := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (cubeLpNormC_nonneg 2 _)]
      congr 1
      ring
    have hl2_le : cubeLpNormC 2 (colPoly ω g B) ≤
        3 * Real.sqrt 2 * cubeLpNormC qe (colPoly ω g B) := by
      calc
        cubeLpNormC 2 (colPoly ω g B)
          ≤ Real.sqrt 2 * (3 : ℝ) ^ 1 * cubeLpNormC 1 (colPoly ω g B) :=
            cubeLpNormC_two_le_sqrt_two_mul_one
              (HasFourierDegreeLEC.of_isWalshHomogeneous hhom)
        _ = 3 * Real.sqrt 2 * cubeLpNormC 1 (colPoly ω g B) := by ring
        _ ≤ 3 * Real.sqrt 2 * cubeLpNormC qe (colPoly ω g B) :=
            mul_le_mul_of_nonneg_left
              (cubeLpNormC_mono zero_lt_one h1_le_qe (colPoly ω g B)) (by positivity)
    rw [hparseval, hrpow_sq]
    calc
      cubeLpNormC 2 (colPoly ω g B) ^ qe
        ≤ (3 * Real.sqrt 2 * cubeLpNormC qe (colPoly ω g B)) ^ qe :=
          Real.rpow_le_rpow (cubeLpNormC_nonneg 2 _) hl2_le hqe_pos.le
      _ = (3 * Real.sqrt 2) ^ qe * cubeLpNormC qe (colPoly ω g B) ^ qe :=
          Real.mul_rpow (by positivity) (cubeLpNormC_nonneg qe _)
      _ = (3 * Real.sqrt 2) ^ qe * cubeExpect (fun x ↦ ‖colPoly ω g B x‖ ^ qe) := by
          rw [cubeLpNormC_rpow hqe_pos]
  let Cslice : ℝ := homogBhConst e * (((r : ℝ) ^ (2 * e) / (e.factorial : ℝ)) * ‖g‖)
  have hCslice_nn : 0 ≤ Cslice :=
    mul_nonneg (homogBhConst_pos e).le (mul_nonneg (by positivity) (norm_nonneg g))
  have hslice_x : ∀ x : {i : ι // ω i = false} → Bool,
      levelCoeffNorm e (fun y ↦ g (partitionGlue ω x y)) ≤ Cslice := fun x ↦ by
    let hx : ({j : ι // ω j = true} → Bool) → ℂ := fun y ↦ g (partitionGlue ω x y)
    have hdeg_x : HasFourierDegreeLEC r hx :=
      hasFourierDegreeLEC_slice_right (HasFourierDegreeLEC.of_isWalshHomogeneous hg) ω x
    have hnorm_x : ‖hx‖ ≤ ‖g‖ := norm_slice_right_le ω g x
    have hproj_norm : ‖fourierLevelProjC e hx‖ ≤
        ((r : ℝ) ^ (2 * e) / (e.factorial : ℝ)) * ‖g‖ :=
      (norm_fourierLevelProjC_le hdeg_x e).trans
        (mul_le_mul_of_nonneg_left hnorm_x (by positivity))
    calc
      levelCoeffNorm e hx = levelCoeffNorm e (fourierLevelProjC e hx) :=
        (levelCoeffNorm_fourierLevelProjC he1 hx).symm
      _ ≤ homogBhConst e * ‖fourierLevelProjC e hx‖ :=
        ih (isWalshHomogeneous_fourierLevelProjC e hx)
      _ ≤ Cslice := mul_le_mul_of_nonneg_left hproj_norm (homogBhConst_pos e).le
  have hsum_B : ∑ B ∈ sB,
      (∑ A ∈ sA, ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2) ^ (qe / 2) ≤
      (3 * Real.sqrt 2 * Cslice) ^ qe := by
    have hswap : ∑ B ∈ sB, cubeExpect (fun x ↦ ‖colPoly ω g B x‖ ^ qe) =
        cubeExpect (fun x ↦ levelCoeffNorm e (fun y ↦ g (partitionGlue ω x y)) ^ qe) := by
      rw [← cubeExpect_sum]
      congr 1
      ext x
      rw [levelCoeffNorm_rpow he1]
      exact Finset.sum_congr rfl fun B _ ↦ by rw [colPoly_def]
    calc
      ∑ B ∈ sB, (∑ A ∈ sA, ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2) ^ (qe / 2)
        ≤ ∑ B ∈ sB, (3 * Real.sqrt 2) ^ qe * cubeExpect (fun x ↦ ‖colPoly ω g B x‖ ^ qe) :=
          Finset.sum_le_sum hcol_term
      _ = (3 * Real.sqrt 2) ^ qe *
            cubeExpect (fun x ↦ levelCoeffNorm e (fun y ↦ g (partitionGlue ω x y)) ^ qe) := by
          rw [← Finset.mul_sum, hswap]
      _ ≤ (3 * Real.sqrt 2) ^ qe * (Cslice ^ qe) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (cubeExpect_mono fun x ↦ ?_).trans_eq (cubeExpect_const _)
          exact Real.rpow_le_rpow (levelCoeffNorm_nonneg e _) (hslice_x x) hqe_pos.le
      _ = (3 * Real.sqrt 2 * Cslice) ^ qe :=
          (Real.mul_rpow (by positivity) hCslice_nn).symm
  have hbase_nn : 0 ≤ ∑ B ∈ sB,
      (∑ A ∈ sA, ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2) ^ (qe / 2) :=
    Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hrpow := Real.rpow_le_rpow hbase_nn hsum_B (by positivity : 0 ≤ 1 / qe)
  rw [← Real.rpow_mul (mul_nonneg (by positivity) hCslice_nn), mul_one_div_cancel hqe_pos.ne',
    Real.rpow_one] at hrpow
  refine hrpow.trans_eq ?_
  dsimp [Cslice]
  ring

private lemma levelCoeffNorm_le_homogBhConst_succ.{u} (n : ℕ) :
    ∀ {ι : Type u} [Fintype ι] {g : (ι → Bool) → ℂ},
      IsWalshHomogeneous (n + 1) g →
        levelCoeffNorm (n + 1) g ≤ homogBhConst (n + 1) * ‖g‖ := by
  induction n with
  | zero =>
    intro ι _ g hg
    exact levelCoeffNorm_one_le hg
  | succ k ih =>
    intro ι _ g hg
    let e := k + 1
    let r := k + 2
    have hr1 : 1 ≤ r := by omega
    have h1e : 1 + e = r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    let qr := bhExponent r
    have hqr_pos : 0 < qr := bhExponent_pos hr1
    let AX : ℝ := 2 * Real.sqrt 2 * (3 : ℝ) ^ e * (r : ℝ) ^ 2
    let AY : ℝ :=
      3 * Real.sqrt 2 * homogBhConst e * ((r : ℝ) ^ (2 * e) / (e.factorial : ℝ))
    have hAX_nn : 0 ≤ AX := by positivity
    have hAY_nn : 0 ≤ AY := by
      have hhe : 0 ≤ homogBhConst e := (homogBhConst_pos e).le
      positivity
    let Mstep : ℝ := AX ^ (1 / (r : ℝ)) * AY ^ ((e : ℝ) / (r : ℝ))
    have hMstep_nn : 0 ≤ Mstep := by positivity
    have hω_bound : ∀ ω : ι → Bool,
        ∑ S ∈ (Finset.powersetCard r (Finset.univ : Finset ι)).filter
            (fun S ↦ (S.filter (fun i ↦ ω i = false)).card = 1),
          ‖fourierCoeffC g S‖ ^ qr ≤ (Mstep * ‖g‖) ^ qr := fun ω ↦ by
      let sA := Finset.powersetCard 1 (Finset.univ : Finset {i : ι // ω i = false})
      let sB := Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true})
      have hsplit :
          ∑ S ∈ (Finset.powersetCard r (Finset.univ : Finset ι)).filter
              (fun S ↦ (S.filter (fun i ↦ ω i = false)).card = 1),
            ‖fourierCoeffC g S‖ ^ qr =
          ∑ A ∈ sA, ∑ B ∈ sB, ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ qr := by
        rw [← h1e]
        exact sum_powersetCard_filter_left_card ω 1 e (fun S ↦ ‖fourierCoeffC g S‖ ^ qr)
      have hmix := two_block_mixed_norm_le sA sB le_rfl (by omega : 1 ≤ e)
        (fun A B ↦ fourierCoeffC g (partitionUnion ω A B))
      have hqr_lit : (2 * ((1 + e : ℕ) : ℝ)) / (((1 + e : ℕ) : ℝ) + 1) = qr := by
        rw [h1e, ← bhExponent_def]
      rw [hqr_lit, h1e, Nat.cast_one] at hmix
      have hX := row_mixed_norm_singleton_le k hg ω
      have hY := col_mixed_norm_singleton_le k ih hg ω
      have hX_nn : 0 ≤ (∑ A ∈ sA,
          (∑ B ∈ sB, ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2) ^
            ((2 * (1 : ℝ) / (1 + 1)) / 2)) ^
          (1 / (2 * (1 : ℝ) / (1 + 1))) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) _
      have hY_nn : 0 ≤ (∑ B ∈ sB,
          (∑ A ∈ sA, ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ 2) ^
            (((2 * (e : ℝ)) / ((e : ℝ) + 1)) / 2)) ^
          (1 / ((2 * (e : ℝ)) / ((e : ℝ) + 1))) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) _
      have hexp_sum : 1 / (r : ℝ) + (e : ℝ) / (r : ℝ) = 1 := by
        have h1er : (1 : ℝ) + (e : ℝ) = (r : ℝ) := by exact_mod_cast h1e
        rw [← add_div, h1er, div_self hr_pos.ne']
      have hcomb :
          (AX * ‖g‖) ^ (1 / (r : ℝ)) * (AY * ‖g‖) ^ ((e : ℝ) / (r : ℝ)) =
            Mstep * ‖g‖ := by
        rw [Real.mul_rpow hAX_nn (norm_nonneg g), Real.mul_rpow hAY_nn (norm_nonneg g),
          mul_mul_mul_comm, ← Real.rpow_add' (norm_nonneg g) (by rw [hexp_sum]; exact one_ne_zero),
          hexp_sum, Real.rpow_one]
      have hlq_le : (∑ A ∈ sA, ∑ B ∈ sB,
            ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ qr) ^ (1 / qr) ≤ Mstep * ‖g‖ := by
        refine hmix.trans ((mul_le_mul
          (Real.rpow_le_rpow hX_nn hX (by positivity))
          (Real.rpow_le_rpow hY_nn hY (by positivity))
          (Real.rpow_nonneg hY_nn _)
          (Real.rpow_nonneg (mul_nonneg hAX_nn (norm_nonneg g)) _)).trans_eq hcomb)
      have hsum_nn : 0 ≤ ∑ A ∈ sA, ∑ B ∈ sB,
          ‖fourierCoeffC g (partitionUnion ω A B)‖ ^ qr :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hlq_le hqr_pos.le
      rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hqr_pos.ne', Real.rpow_one,
        ← hsplit] at hrpow
      exact hrpow
    have hexpect_le : ((r : ℝ) / (2 : ℝ) ^ r) * levelCoeffNorm r g ^ qr ≤
        (Mstep * ‖g‖) ^ qr := by
      rw [singleton_split_expect_eq hr1 g]
      exact (cubeExpect_mono hω_bound).trans_eq (cubeExpect_const _)
    have hpow_le : levelCoeffNorm r g ^ qr ≤
        ((2 : ℝ) ^ r / (r : ℝ)) * (Mstep * ‖g‖) ^ qr := by
      have hmul := mul_le_mul_of_nonneg_left hexpect_le
        (by positivity : 0 ≤ (2 : ℝ) ^ r / (r : ℝ))
      have hcancel : ((2 : ℝ) ^ r / (r : ℝ)) * ((r : ℝ) / (2 : ℝ) ^ r) = 1 := by
        field_simp [hr_pos.ne']
      rwa [← mul_assoc, hcancel, one_mul] at hmul
    have hfinal := Real.rpow_le_rpow
      (Real.rpow_nonneg (levelCoeffNorm_nonneg r g) qr) hpow_le (by positivity : 0 ≤ 1 / qr)
    rw [← Real.rpow_mul (levelCoeffNorm_nonneg r g), mul_one_div_cancel hqr_pos.ne',
      Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (mul_nonneg hMstep_nn (norm_nonneg g)) _),
      ← Real.rpow_mul (mul_nonneg hMstep_nn (norm_nonneg g)), mul_one_div_cancel hqr_pos.ne',
      Real.rpow_one] at hfinal
    refine hfinal.trans_eq ?_
    rw [homogBhConst_succ_succ]
    dsimp [Mstep, AX, AY, qr, r, e]
    ring

/-- Dimension-free homogeneous Boolean Bohnenblust–Hille inequality: for every $r \ge 1$ and every
homogeneous degree-$r$ Walsh polynomial $g : (\iota \to \mathrm{Bool}) \to \mathbb{C}$,
$\mathcal{S}_r(g) \le C_r\,\|g\|_\infty$. -/
theorem levelCoeffNorm_le_homogBhConst {ι : Type*} {r : ℕ} (hr : 1 ≤ r)
    [Fintype ι] {g : (ι → Bool) → ℂ} (hg : IsWalshHomogeneous r g) :
    levelCoeffNorm r g ≤ homogBhConst r * ‖g‖ := by
  cases r with
  | zero => omega
  | succ n => exact levelCoeffNorm_le_homogBhConst_succ n hg

end HomogBhConst

/-! ### Low-Degree Head Square-Function Bound -/

section LowDegreeHead

/-- Dimension- and degree-independent constant
$K := \left(\sum_{r = 1}^{11} \frac{C_r^2}{r^{10}(r!)^2}\right)^{1/2}$ controlling the low-degree
head square function $H(f)$. -/
def headConst : ℝ :=
  (∑ r ∈ Finset.Icc 1 11, homogBhConst r ^ 2 / ((r : ℝ) ^ 10 * (r.factorial : ℝ) ^ 2)) ^
    ((1 : ℝ) / 2)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».headConst`. -/
lemma headConst_def :
    headConst =
      (∑ r ∈ Finset.Icc 1 11, homogBhConst r ^ 2 / ((r : ℝ) ^ 10 * (r.factorial : ℝ) ^ 2)) ^
        ((1 : ℝ) / 2) := rfl

/-- Strict positivity $0 < K$ of `Papers.«arxiv-2609.12427».headConst`. -/
theorem headConst_pos : 0 < headConst := by
  rw [headConst_def]
  refine Real.rpow_pos_of_pos ?_ _
  let w : ℕ → ℝ := fun r ↦ homogBhConst r ^ 2 / ((r : ℝ) ^ 10 * (r.factorial : ℝ) ^ 2)
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 11 := by simp
  have h1_pos : 0 < w 1 := by
    have hc1 : 0 < homogBhConst 1 := homogBhConst_pos 1
    have hf1 : (0 : ℝ) < ((1 : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 1)
    dsimp [w]
    positivity
  exact lt_of_lt_of_le h1_pos
    (Finset.single_le_sum (f := w) (fun r _ ↦ by dsimp [w]; positivity) h1_mem)

/-- Low-degree head square-function bound $H(f) \le K m^{22}\,\|f\|_\infty$ for every $m \ge 1$
and every complex function $f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier degree
at most $m$. -/
theorem lowDegreeSquareFun_le {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) :
    lowDegreeSquareFun f ≤ headConst * (m : ℝ) ^ 22 * ‖f‖ := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hhead_sq : headConst ^ 2 =
      ∑ r ∈ Finset.Icc 1 11, homogBhConst r ^ 2 / ((r : ℝ) ^ 10 * (r.factorial : ℝ) ^ 2) := by
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 11,
        homogBhConst r ^ 2 / ((r : ℝ) ^ 10 * (r.factorial : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [headConst_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nn]
    norm_num
  have hterm : ∀ r ∈ Finset.Icc 1 11,
      levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10 ≤
        (homogBhConst r ^ 2 / ((r : ℝ) ^ 10 * (r.factorial : ℝ) ^ 2)) *
          ((m : ℝ) ^ 22 * ‖f‖) ^ 2 := fun r hr ↦ by
    obtain ⟨hr1, hr11⟩ := Finset.mem_Icc.mp hr
    have hpow_m : (m : ℝ) ^ (2 * r) ≤ (m : ℝ) ^ 22 :=
      pow_le_pow_right₀ hm1 (by omega)
    have hlvl : levelCoeffNorm r f ≤
        (homogBhConst r / (r.factorial : ℝ)) * ((m : ℝ) ^ 22 * ‖f‖) := by
      calc
        levelCoeffNorm r f = levelCoeffNorm r (fourierLevelProjC r f) :=
          (levelCoeffNorm_fourierLevelProjC hr1 f).symm
        _ ≤ homogBhConst r * ‖fourierLevelProjC r f‖ :=
          levelCoeffNorm_le_homogBhConst hr1 (isWalshHomogeneous_fourierLevelProjC r f)
        _ ≤ homogBhConst r * (((m : ℝ) ^ (2 * r) / (r.factorial : ℝ)) * ‖f‖) :=
          mul_le_mul_of_nonneg_left (norm_fourierLevelProjC_le hf r)
            (homogBhConst_pos r).le
        _ ≤ homogBhConst r * (((m : ℝ) ^ 22 / (r.factorial : ℝ)) * ‖f‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (homogBhConst_pos r).le
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hpow_m (by positivity)) (norm_nonneg f)
        _ = (homogBhConst r / (r.factorial : ℝ)) * ((m : ℝ) ^ 22 * ‖f‖) := by ring
    have hsq := pow_le_pow_left₀ (levelCoeffNorm_nonneg r f) hlvl 2
    have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ (r : ℝ) ^ 10)
    refine hdiv.trans_eq ?_
    ring
  have hsq_le : lowDegreeSquareFun f ^ 2 ≤ (headConst * (m : ℝ) ^ 22 * ‖f‖) ^ 2 := by
    rw [lowDegreeSquareFun_sq]
    calc
      ∑ r ∈ Finset.Icc 1 11, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10
        ≤ ∑ r ∈ Finset.Icc 1 11,
            (homogBhConst r ^ 2 / ((r : ℝ) ^ 10 * (r.factorial : ℝ) ^ 2)) *
              ((m : ℝ) ^ 22 * ‖f‖) ^ 2 := Finset.sum_le_sum hterm
      _ = headConst ^ 2 * ((m : ℝ) ^ 22 * ‖f‖) ^ 2 := by rw [← Finset.sum_mul, hhead_sq]
      _ = (headConst * (m : ℝ) ^ 22 * ‖f‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq_le
    (mul_nonneg (mul_nonneg headConst_pos.le (by positivity)) (norm_nonneg f))

/-- For low degrees $1 \le m \le 11$, the full weighted square function satisfies
$S_m(f) \le K m^{22}\,\|f\|_\infty$ for every complex function
$f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier degree at most $m$. -/
theorem weightedSquareFun_le_of_le_eleven {ι : Type*} [Fintype ι] {m : ℕ}
    (hm1 : 1 ≤ m) (hm11 : m ≤ 11) {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) :
    weightedSquareFun m f ≤ headConst * (m : ℝ) ^ 22 * ‖f‖ :=
  (weightedSquareFun_le_lowDegreeSquareFun hm11 f).trans (lowDegreeSquareFun_le hm1 hf)

end LowDegreeHead

end Papers.arxiv_2609_12427
end
