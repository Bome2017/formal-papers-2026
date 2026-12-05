module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Shobhit Kumar, "The
   second and third Hankel determinants for certain convex subclass of functions",
   arXiv:2604.10301, https://arxiv.org/abs/2604.10301v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10301.MaMindaClass
public import Papers.arxiv_2604_10301.SchurCaratheodory

import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Papers.arxiv_2604_10301.ChoiKimSugawa

/-!
# Sharp Second Hankel Determinant Bound for the Quadratic Ma–Minda Convex Subclass

Formalizes the sharp Fekete–Szegő / second Hankel determinant bound $|H_2(2)| \le 1 / 36$ for the
quadratic Ma–Minda convex subclass $\mathcal{C}(\varphi)$ (`Complex.IsMaMindaConvex quadMaMinda`,
where $\varphi(z) = (1 + z / 2)^2 = 1 + z + z^2 / 4$) on the open unit disc
`Metric.ball (0 : ℂ) 1` under standard Lean axioms.

The proof establishes the rotational covariance $H_2(2; f_\theta) = e^{4 i \theta} H_2(2; f)$ under
$f_\theta(z) = e^{-i\theta} f(e^{i\theta} z)$, reduces to an associated Carathéodory function
$p \in \mathcal{P}$ with real nonnegative first coefficient $p_1 \in [0, 2]$, derives the Maclaurin
coefficient formulas for $a_2, a_3, a_4, a_5$ and the identity
$2304\,H_2(2) = -p_1^4 - 4 p_1^2 p_2 - 16 p_2^2 + 24 p_1 p_3$, applies the fourth-order
Libera–Złotkiewicz Carathéodory parameterization together with the Choi–Kim–Sugawa quadratic
modulus maximum formula in the same-sign regime $A C \ge 0$, and constructs the extremal function
`extremalSecondHankel` from the Schwarz map $z \mapsto z^2$ attaining $H_2(2) = -1 / 36$.

## Main declarations

- `Papers.arxiv_2604_10301.secondHankelDet_rotateNormalized`,
  `Papers.arxiv_2604_10301.norm_secondHankelDet_rotateNormalized`,
  `Papers.arxiv_2604_10301.exists_caratheodory_rotateNormalized_secondHankelDet`: rotational
  covariance of $H_2(2)$, rotational invariance of $|H_2(2)|$, and reduction to a normalized
  Carathéodory function with real first coefficient $p_1 \in [0, 2]$.
- `Papers.arxiv_2604_10301.taylorCoeffZero_of_quadMaMinda_caratheodory`,
  `Papers.arxiv_2604_10301.mul_secondHankelDet_eq_of_caratheodory`: closed-form Maclaurin
  coefficients $a_2, a_3, a_4, a_5$ and scaled second Hankel determinant $2304\,H_2(2)$ in terms
  of the Carathéodory coefficients $p_1, p_2, p_3, p_4$.
- `Papers.arxiv_2604_10301.exists_param_mul_secondHankelDet`,
  `Papers.arxiv_2604_10301.norm_mul_secondHankelDet_le_sixty_four`,
  `Papers.arxiv_2604_10301.norm_secondHankelDet_le`: Libera–Złotkiewicz disc parameterization of
  $2304\,H_2(2)$, endpoint and interior Choi–Kim–Sugawa bounds $\le 64$, and the upper bound
  $|H_2(2)| \le 1 / 36$ on $\mathcal{C}(\varphi)$.
- `Papers.arxiv_2604_10301.extremalSecondHankel`,
  `Papers.arxiv_2604_10301.isMaMindaConvex_extremalSecondHankel`,
  `Papers.arxiv_2604_10301.taylorCoeffZero_extremalSecondHankel`,
  `Papers.arxiv_2604_10301.secondHankelDet_extremalSecondHankel`,
  `Papers.arxiv_2604_10301.norm_secondHankelDet_extremalSecondHankel`,
  `Papers.arxiv_2604_10301.sharp_secondHankelDet_quadMaMinda`: extremal function constructed from
  $\omega(z) = z^2$, its Maclaurin coefficients up to order $5$, evaluation $H_2(2) = -1 / 36$, and
  the combined sharp theorem.

## Source correspondence

In `Bern_Con_quad.tex` (`arXiv:2604.10301`):
- Section 3, lines 536–570 (`\label{eq:3.5}`, rotational invariance and
  Carathéodory reduction): `secondHankelDet_rotateNormalized`,
  `norm_secondHankelDet_rotateNormalized`, `exists_caratheodory_rotateNormalized_secondHankelDet`.
- Section 3, lines 571–597:
  `taylorCoeffZero_of_quadMaMinda_caratheodory`, `mul_secondHankelDet_eq_of_caratheodory`.
- Section 3, lines 598–774 (`\label{eq:3.9}`–`\label{eq:3.17}`, `\label{thm4.2}` upper bound):
  `exists_param_mul_secondHankelDet`, `norm_mul_secondHankelDet_le_sixty_four`,
  `norm_secondHankelDet_le`.
- Section 3, lines 775–806 (`\label{thm4.2}` sharpness): `extremalSecondHankel`,
  `extremalSecondHankel_def`, `extremalSecondHankel_apply`,
  `isMaMindaConvex_extremalSecondHankel`, `ode_extremalSecondHankel`,
  `taylorCoeffZero_extremalSecondHankel`, `secondHankelDet_extremalSecondHankel`,
  `norm_secondHankelDet_extremalSecondHankel`, `sharp_secondHankelDet_quadMaMinda`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2604_10301

/-! ### 1. Rotational covariance of $H_2(2)$ and Carathéodory reduction -/

/-- Under the normalized rotation $f_\theta(z) = e^{-i\theta} f(e^{i\theta} z)$ of a function `f`
holomorphic on `Metric.ball (0 : ℂ) 1`, the second Hankel determinant transforms by
$H_2(2; f_\theta) = e^{4 i \theta} H_2(2; f)$. -/
theorem secondHankelDet_rotateNormalized (θ : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    secondHankelDet (rotateNormalized θ f) =
      Complex.exp (4 * (θ : ℂ) * Complex.I) * secondHankelDet f := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hscale : secondHankelDet (rotateNormalized θ f) = u ^ 4 * secondHankelDet f :=
    secondHankelDet_of_coeff_scale fun k hk ↦ by
      rw [taylorCoeffZero_rotateNormalized θ hf hk]; dsimp only [u]
      rw [← Complex.exp_nat_mul]; ring_nf
  have hu4 : u ^ 4 = Complex.exp (4 * (θ : ℂ) * Complex.I) := by
    dsimp only [u]; rw [← Complex.exp_nat_mul]; norm_num; ring_nf
  rw [hscale, hu4]

/-- The modulus $|H_2(2)|$ of the second Hankel determinant is invariant under `rotateNormalized θ`
for every function `f` holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_secondHankelDet_rotateNormalized (θ : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    ‖secondHankelDet (rotateNormalized θ f)‖ = ‖secondHankelDet f‖ := by
  rw [secondHankelDet_rotateNormalized θ hf, norm_mul]
  have hexp : 4 * (θ : ℂ) * Complex.I = ((4 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma exp_mul_I_mem_ball' (θ : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.exp ((θ : ℂ) * Complex.I) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mem_ball_zero_iff.mp hz

private lemma deriv_and_second_deriv_rotateNormalized (θ : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (rotateNormalized θ f) z = deriv f (Complex.exp ((θ : ℂ) * Complex.I) * z) ∧
      deriv (deriv (rotateNormalized θ f)) z =
        Complex.exp ((θ : ℂ) * Complex.I) *
          deriv (deriv f) (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let u_inv : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hu_mul : u_inv * u = 1 := by
    dsimp only [u, u_inv]
    rw [← Complex.exp_add, show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  have hd1 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (rotateNormalized θ f) (deriv f (u * w)) w := fun w hw ↦ by
    rw [rotateNormalized_def]
    exact (((hf.differentiableAt (isOpen_ball.mem_nhds (exp_mul_I_mem_ball' θ hw))).hasDerivAt.comp
      w (by simpa using (hasDerivAt_id w).const_mul u)).const_mul u_inv).congr_deriv
      (by linear_combination deriv f (u * w) * hu_mul)
  have hdf_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      deriv (rotateNormalized θ f) w = deriv f (u * w) := fun w hw ↦ (hd1 w hw).deriv
  refine ⟨hdf_eq z hz, ?_⟩
  have hev : deriv (rotateNormalized θ f) =ᶠ[𝓝 z] fun w ↦ deriv f (u * w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdf_eq
  rw [hev.deriv_eq]
  exact ((((hf.deriv isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (exp_mul_I_mem_ball' θ hz))).hasDerivAt.comp z
    (by simpa using (hasDerivAt_id z).const_mul u)).congr_deriv (mul_comm _ _)).deriv

/-- **Rotational Carathéodory reduction for $\mathcal{C}(\varphi)$.** Every
`f ∈ Complex.IsMaMindaConvex quadMaMinda` admits a rotation angle `θ : ℝ` and a normalized
Carathéodory function `p ∈ Complex.IsNormalizedCaratheodory` such that
`f_θ := rotateNormalized θ f` remains in `Complex.IsMaMindaConvex quadMaMinda`, the first Taylor
coefficient `p₁ = Complex.taylorCoeffZero p 1` has vanishing imaginary part and real part in
`[0, 2]`, `1 + z * f_θ''(z) / f_θ'(z) = quadMaMinda (Complex.cayleySchwarzMap p z)` throughout
`Metric.ball (0 : ℂ) 1`, and `‖secondHankelDet f_θ‖ = ‖secondHankelDet f‖`. -/
theorem exists_caratheodory_rotateNormalized_secondHankelDet {f : ℂ → ℂ}
    (hf : Complex.IsMaMindaConvex quadMaMinda f) :
    ∃ (θ : ℝ) (p : ℂ → ℂ),
      Complex.IsMaMindaConvex quadMaMinda (rotateNormalized θ f) ∧
      Complex.IsNormalizedCaratheodory p ∧
      (Complex.taylorCoeffZero p 1).im = 0 ∧
      0 ≤ (Complex.taylorCoeffZero p 1).re ∧
      (Complex.taylorCoeffZero p 1).re ≤ 2 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv (rotateNormalized θ f)) z / deriv (rotateNormalized θ f) z =
          quadMaMinda (Complex.cayleySchwarzMap p z)) ∧
      ‖secondHankelDet (rotateNormalized θ f)‖ = ‖secondHankelDet f‖ := by
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.isNormalizedAnalytic.differentiableOn
  obtain ⟨ω, hω, hsub⟩ := Complex.isSubordinate_iff.mp hf.isSubordinate
  let c₁ : ℂ := Complex.taylorCoeffZero ω 1
  let θ : ℝ := if c₁ = 0 then 0 else -Complex.arg c₁
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_le : ‖u‖ ≤ 1 := by dsimp only [u]; rw [Complex.norm_exp_ofReal_mul_I]
  let ω_θ : ℂ → ℂ := fun z ↦ ω (u * z)
  have hω_θ : Complex.IsSchwarzMap ω_θ := hω.comp_mul hu_le
  let p : ℂ → ℂ := fun z ↦ (1 + ω_θ z) / (1 - ω_θ z)
  have hp : Complex.IsNormalizedCaratheodory p :=
    Complex.isNormalizedCaratheodory_iff_exists_schwarz.mpr
      ⟨ω_θ, hω_θ.differentiableOn, hω_θ.map_zero, fun _ hz ↦ hω_θ.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have hcayley : Set.EqOn (Complex.cayleySchwarzMap p) ω_θ (Metric.ball 0 1) := fun z hz ↦ by
    have h1_sub : 1 - ω_θ z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω_θ.mapsTo hz))).ne_zero
    rw [Complex.cayleySchwarzMap_apply]
    dsimp only [p]
    have hp_sub : (1 + ω_θ z) / (1 - ω_θ z) - 1 = 2 * ω_θ z / (1 - ω_θ z) := by
      field_simp [h1_sub]; ring
    have hp_add : (1 + ω_θ z) / (1 - ω_θ z) + 1 = 2 / (1 - ω_θ z) := by
      field_simp [h1_sub]; ring
    rw [hp_sub, hp_add, div_div_div_cancel_right₀ h1_sub]
    ring
  have hrot_c₁ : u * c₁ = (‖c₁‖ : ℂ) := by
    dsimp only [u, θ]
    split_ifs with hc₁0
    · simp [hc₁0]
    · rw [Complex.ofReal_neg, neg_mul]
      have hpolar := Complex.norm_mul_exp_arg_mul_I c₁
      calc
        Complex.exp (-((Complex.arg c₁ : ℂ) * Complex.I)) * c₁
            = Complex.exp (-((Complex.arg c₁ : ℂ) * Complex.I)) *
                ((‖c₁‖ : ℂ) * Complex.exp ((Complex.arg c₁ : ℂ) * Complex.I)) :=
              congrArg (Complex.exp (-((Complex.arg c₁ : ℂ) * Complex.I)) * ·) hpolar.symm
        _ = (‖c₁‖ : ℂ) *
              (Complex.exp (-((Complex.arg c₁ : ℂ) * Complex.I)) *
                Complex.exp ((Complex.arg c₁ : ℂ) * Complex.I)) := by ring
        _ = (‖c₁‖ : ℂ) := by
              rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hp₁_eq : Complex.taylorCoeffZero p 1 = ((2 * ‖c₁‖ : ℝ) : ℂ) := by
    have hp₁_rel := (cayleySchwarzMap_taylorCoeffZero_rel hp).2.1
    rw [hp₁_rel, Complex.taylorCoeffZero_congr_ball hcayley 1]
    dsimp only [ω_θ]
    rw [taylorCoeffZero_comp_mul hω.differentiableOn hu_le 1, pow_one]
    change 2 * (u * c₁) = ((2 * ‖c₁‖ : ℝ) : ℂ)
    rw [hrot_c₁]; push_cast; rfl
  refine ⟨θ, p, isMaMindaConvex_rotateNormalized θ hf, hp, ?_, ?_, ?_, ?_,
    norm_secondHankelDet_rotateNormalized θ hf_diff⟩
  · rw [hp₁_eq, Complex.ofReal_im]
  · rw [hp₁_eq, Complex.ofReal_re]; exact mul_nonneg zero_le_two (norm_nonneg c₁)
  · exact (Complex.re_le_norm _).trans (norm_taylorCoeffZero_one_le_two hp)
  · intro z hz
    obtain ⟨hd1, hd2⟩ := deriv_and_second_deriv_rotateNormalized θ hf_diff hz
    rw [hd1, hd2, hcayley hz]; dsimp only [ω_θ, u]
    rw [← mul_assoc, mul_comm z (Complex.exp ((θ : ℂ) * Complex.I))]
    exact hsub (exp_mul_I_mem_ball' θ hz)

/-! ### 2. Taylor coefficient formulas and Carathéodory expression for $2304\,H_2(2)$ -/

private lemma taylorCoeffZero_of_ode_quadMaMinda_schwarz {f ω : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hω : Complex.IsSchwarzMap ω)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = quadMaMinda (ω z)) :
    Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero ω 1 / 2 ∧
      Complex.taylorCoeffZero f 3 =
        (5 * Complex.taylorCoeffZero ω 1 ^ 2 + 4 * Complex.taylorCoeffZero ω 2) / 24 ∧
      Complex.taylorCoeffZero f 4 =
        (7 * Complex.taylorCoeffZero ω 1 ^ 3 +
            16 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
            8 * Complex.taylorCoeffZero ω 3) / 96 ∧
      Complex.taylorCoeffZero f 5 =
        (43 * Complex.taylorCoeffZero ω 1 ^ 4 +
            184 * Complex.taylorCoeffZero ω 1 ^ 2 * Complex.taylorCoeffZero ω 2 +
            176 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 3 +
            72 * Complex.taylorCoeffZero ω 2 ^ 2 +
            96 * Complex.taylorCoeffZero ω 4) / 1920 := by
  let q : ℂ → ℂ := fun z ↦ ω z + (1 / 4 : ℂ) * (ω z * ω z)
  have hmul_ode : Set.EqOn (fun z ↦ z * deriv (deriv f) z)
      (fun z ↦ q z * deriv f z) (Metric.ball 0 1) := fun z hz ↦ by
    dsimp only
    have hdiv : z * deriv (deriv f) z / deriv f z = q z := by
      have h := hode z hz; rw [quadMaMinda_eq_poly] at h; dsimp only [q]; linear_combination h
    rw [← hdiv, div_mul_cancel₀ _ (hf' z hz)]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.differentiableOn
  have hf1_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf_diff.deriv isOpen_ball
  have hf2_diff : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) :=
    hf1_diff.deriv isOpen_ball
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) := hω.differentiableOn
  have hωsq_diff : DifferentiableOn ℂ (fun z ↦ ω z * ω z) (Metric.ball 0 1) :=
    hω_diff.mul hω_diff
  have hcq_diff : DifferentiableOn ℂ (fun z ↦ (1 / 4 : ℂ) * (ω z * ω z)) (Metric.ball 0 1) :=
    fun z hz ↦ (hωsq_diff z hz).const_mul (1 / 4 : ℂ)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hω_diff.add hcq_diff
  have hcoeff_eq : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℂ) * (((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2)) =
        ∑ k ∈ Finset.range (n + 2),
          Complex.taylorCoeffZero q k *
            (((n + 1 - k + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 1 - k + 1)) := fun n ↦ by
    have hlhs : Complex.taylorCoeffZero (fun z ↦ z * deriv (deriv f) z) (n + 1) =
        ((n + 1 : ℕ) : ℂ) * (((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2)) := by
      rw [taylorCoeffZero_mul_id hf2_diff n, taylorCoeffZero_deriv hf1_diff n,
        taylorCoeffZero_deriv hf_diff (n + 1)]
    rw [← hlhs, Complex.taylorCoeffZero_congr_ball hmul_ode (n + 1),
      taylorCoeffZero_mul hq_diff hf1_diff (n + 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [taylorCoeffZero_deriv hf_diff (n + 1 - k)]
  have hq_coeff : ∀ m : ℕ,
      Complex.taylorCoeffZero q m =
        Complex.taylorCoeffZero ω m +
          (1 / 4 : ℂ) * ∑ j ∈ Finset.range (m + 1),
            Complex.taylorCoeffZero ω j * Complex.taylorCoeffZero ω (m - j) := fun m ↦ by
    dsimp only [q]
    rw [taylorCoeffZero_add hω_diff hcq_diff m, taylorCoeffZero_const_mul,
      taylorCoeffZero_mul hω_diff hω_diff m]
  have hc0 : Complex.taylorCoeffZero ω 0 = 0 := hω.taylorCoeffZero_zero
  have hf1 : Complex.taylorCoeffZero f 1 = 1 := hf.taylorCoeffZero_eq_one
  have hq0 : Complex.taylorCoeffZero q 0 = 0 := by
    have h := hq_coeff 0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.sub_self, hc0] at h
    linear_combination h
  have hq1 : Complex.taylorCoeffZero q 1 = Complex.taylorCoeffZero ω 1 := by
    have h := hq_coeff 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.sub_self, hc0] at h
    linear_combination h
  have hq2 : Complex.taylorCoeffZero q 2 =
      Complex.taylorCoeffZero ω 2 + (1 / 4 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 2 := by
    have h := hq_coeff 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.sub_self, hc0] at h
    linear_combination h
  have hq3 : Complex.taylorCoeffZero q 3 =
      Complex.taylorCoeffZero ω 3 +
        (1 / 2 : ℂ) * (Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2) := by
    have h := hq_coeff 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.sub_self, hc0] at h
    linear_combination h
  have hq4 : Complex.taylorCoeffZero q 4 =
      Complex.taylorCoeffZero ω 4 +
        (1 / 2 : ℂ) * (Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 3) +
        (1 / 4 : ℂ) * Complex.taylorCoeffZero ω 2 ^ 2 := by
    have h := hq_coeff 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.sub_self, hc0] at h
    linear_combination h
  have ha₂ : Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero ω 1 / 2 := by
    have h0 := hcoeff_eq 0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, hq0, hq1, hf1, Nat.cast_ofNat, Nat.cast_one] at h0
    linear_combination h0 / 2
  have ha₃ : Complex.taylorCoeffZero f 3 =
      (5 * Complex.taylorCoeffZero ω 1 ^ 2 + 4 * Complex.taylorCoeffZero ω 2) / 24 := by
    have h1 := hcoeff_eq 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceAdd, Nat.reduceSub, hq0, hq1, hq2, hf1, ha₂, Nat.cast_ofNat, Nat.cast_one] at h1
    linear_combination h1 / 6
  have ha₄ : Complex.taylorCoeffZero f 4 =
      (7 * Complex.taylorCoeffZero ω 1 ^ 3 +
        16 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        8 * Complex.taylorCoeffZero ω 3) / 96 := by
    have h2 := hcoeff_eq 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceAdd, Nat.reduceSub, hq0, hq1, hq2, hq3, hf1, ha₂, ha₃, Nat.cast_ofNat,
      Nat.cast_one] at h2
    linear_combination h2 / 12
  have ha₅ : Complex.taylorCoeffZero f 5 =
      (43 * Complex.taylorCoeffZero ω 1 ^ 4 +
        184 * Complex.taylorCoeffZero ω 1 ^ 2 * Complex.taylorCoeffZero ω 2 +
        176 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 3 +
        72 * Complex.taylorCoeffZero ω 2 ^ 2 +
        96 * Complex.taylorCoeffZero ω 4) / 1920 := by
    have h3 := hcoeff_eq 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceAdd, Nat.reduceSub, hq0, hq1, hq2, hq3, hq4, hf1, ha₂, ha₃, ha₄, Nat.cast_ofNat,
      Nat.cast_one] at h3
    linear_combination h3 / 20
  exact ⟨ha₂, ha₃, ha₄, ha₅⟩

/-- **Maclaurin coefficient formulas for $\mathcal{C}(\varphi)$ in terms of Carathéodory
coefficients.** If `f ∈ Complex.IsNormalizedAnalytic` has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1` and satisfies
`1 + z * f''(z) / f'(z) = quadMaMinda (Complex.cayleySchwarzMap p z)` on `Metric.ball (0 : ℂ) 1`
for `p ∈ Complex.IsNormalizedCaratheodory`, then the Maclaurin coefficients $a_2, a_3, a_4, a_5$ of
`f` are expressed polynomially in $p_1, p_2, p_3, p_4$. -/
theorem taylorCoeffZero_of_quadMaMinda_caratheodory {f p : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hp : Complex.IsNormalizedCaratheodory p)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = quadMaMinda (Complex.cayleySchwarzMap p z)) :
    Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero p 1 / 4 ∧
      Complex.taylorCoeffZero f 3 =
        (Complex.taylorCoeffZero p 1 ^ 2 + 8 * Complex.taylorCoeffZero p 2) / 96 ∧
      Complex.taylorCoeffZero f 4 =
        (-Complex.taylorCoeffZero p 1 ^ 3 + 32 * Complex.taylorCoeffZero p 3) / 768 ∧
      Complex.taylorCoeffZero f 5 =
        (11 * Complex.taylorCoeffZero p 1 ^ 4 -
            48 * Complex.taylorCoeffZero p 1 ^ 2 * Complex.taylorCoeffZero p 2 -
            64 * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 3 -
            96 * Complex.taylorCoeffZero p 2 ^ 2 +
            768 * Complex.taylorCoeffZero p 4) / 30720 := by
  obtain ⟨hω, hp₁, hp₂, hp₃, hp₄⟩ := cayleySchwarzMap_taylorCoeffZero_rel hp
  obtain ⟨ha₂, ha₃, ha₄, ha₅⟩ := taylorCoeffZero_of_ode_quadMaMinda_schwarz hf hf' hω hode
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha₂, hp₁]; ring
  · rw [ha₃, hp₁, hp₂]; ring
  · rw [ha₄, hp₁, hp₃]; ring
  · rw [ha₅, hp₁, hp₂, hp₃, hp₄]; ring

/-- **Carathéodory polynomial formula for $2304\,H_2(2)$.** For `f ∈ Complex.IsNormalizedAnalytic`
with nonvanishing derivative on `Metric.ball (0 : ℂ) 1` and `p ∈ Complex.IsNormalizedCaratheodory`
satisfying `1 + z * f''(z) / f'(z) = quadMaMinda (Complex.cayleySchwarzMap p z)` on
`Metric.ball (0 : ℂ) 1`, one has
$2304\,H_2(2) = -p_1^4 - 4 p_1^2 p_2 - 16 p_2^2 + 24 p_1 p_3$. -/
theorem mul_secondHankelDet_eq_of_caratheodory {f p : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hp : Complex.IsNormalizedCaratheodory p)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = quadMaMinda (Complex.cayleySchwarzMap p z)) :
    2304 * secondHankelDet f =
      -Complex.taylorCoeffZero p 1 ^ 4 -
        4 * Complex.taylorCoeffZero p 1 ^ 2 * Complex.taylorCoeffZero p 2 -
        16 * Complex.taylorCoeffZero p 2 ^ 2 +
        24 * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 3 := by
  obtain ⟨ha₂, ha₃, ha₄, _⟩ := taylorCoeffZero_of_quadMaMinda_caratheodory hf hf' hp hode
  rw [secondHankelDet_eq, ha₂, ha₃, ha₄]; ring

/-! ### 3. Libera–Złotkiewicz disc parameterization and Choi–Kim–Sugawa bound -/

private noncomputable def secondHankelQuadForm (x : ℝ) (γ η : ℂ) : ℂ :=
  ((-x ^ 4 : ℝ) : ℂ) +
    ((2 * x ^ 2 * (4 - x ^ 2) : ℝ) : ℂ) * γ +
    ((2 * (-32 + 4 * x ^ 2 + x ^ 4) : ℝ) : ℂ) * γ ^ 2 +
    η * ((12 * x * (4 - x ^ 2) : ℝ) : ℂ) * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ)

/-- **Closed-disc parameterization of $2304\,H_2(2)$ for real first Carathéodory coefficient.**
When `p ∈ Complex.IsNormalizedCaratheodory` has `(Complex.taylorCoeffZero p 1).im = 0` with real
part `p₁ := (Complex.taylorCoeffZero p 1).re`, there exist `γ, η : ℂ` in the closed unit disc
(`‖γ‖ ≤ 1`, `‖η‖ ≤ 1`) representing $2304\,H_2(2)$ in the quadratic form
$A + B \gamma + C \gamma^2 + \eta D_0 (1 - |\gamma|^2)$ with $A = -p_1^4$,
$B = 2 p_1^2 (4 - p_1^2)$, $C = 2 (-32 + 4 p_1^2 + p_1^4)$, and $D_0 = 12 p_1 (4 - p_1^2)$. -/
theorem exists_param_mul_secondHankelDet {f p : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hp : Complex.IsNormalizedCaratheodory p)
    (him : (Complex.taylorCoeffZero p 1).im = 0)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = quadMaMinda (Complex.cayleySchwarzMap p z)) :
    let p₁ : ℝ := (Complex.taylorCoeffZero p 1).re
    ∃ γ η : ℂ, ‖γ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧
      2304 * secondHankelDet f =
        ((-p₁ ^ 4 : ℝ) : ℂ) +
          ((2 * p₁ ^ 2 * (4 - p₁ ^ 2) : ℝ) : ℂ) * γ +
          ((2 * (-32 + 4 * p₁ ^ 2 + p₁ ^ 4) : ℝ) : ℂ) * γ ^ 2 +
          η * ((12 * p₁ * (4 - p₁ ^ 2) : ℝ) : ℂ) * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) := by
  intro p₁
  have hdet := mul_secondHankelDet_eq_of_caratheodory hf hf' hp hode
  obtain ⟨γ, η, _, hγ, hη, _, h2, h3, _⟩ := exists_caratheodory_fourth_order_of_im_zero hp him
  have hp₁_eq : Complex.taylorCoeffZero p 1 = (p₁ : ℂ) := by
    have h := (Complex.re_add_im (Complex.taylorCoeffZero p 1)).symm
    dsimp only [p₁]
    simpa only [him, Complex.ofReal_zero, zero_mul, add_zero] using h
  refine ⟨γ, η, hγ, hη, ?_⟩
  rw [hdet]
  have hp₂ : Complex.taylorCoeffZero p 2 = ((p₁ : ℂ) ^ 2 + γ * (4 - (p₁ : ℂ) ^ 2)) / 2 := by
    rw [hp₁_eq] at h2; linear_combination h2 / 2
  have hp₃ : Complex.taylorCoeffZero p 3 =
      ((p₁ : ℂ) ^ 3 + 2 * (4 - (p₁ : ℂ) ^ 2) * (p₁ : ℂ) * γ -
        (4 - (p₁ : ℂ) ^ 2) * (p₁ : ℂ) * γ ^ 2 +
        2 * (4 - (p₁ : ℂ) ^ 2) * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * η) / 4 := by
    rw [hp₁_eq] at h3; linear_combination h3 / 4
  rw [hp₁_eq, hp₂, hp₃]; push_cast; ring

/-- Endpoint bound at $p_1 = 0$: for `‖γ‖ ≤ 1` and any `η : ℂ`, the parameterized quadratic form
evaluates to $-64 \gamma^2$ and satisfies modulus bound $\le 64$. -/
private lemma norm_secondHankelQuadForm_at_zero_le {γ η : ℂ} (hγ : ‖γ‖ ≤ 1) :
    secondHankelQuadForm 0 γ η = -64 * γ ^ 2 ∧ ‖secondHankelQuadForm 0 γ η‖ ≤ 64 := by
  have heq : secondHankelQuadForm 0 γ η = -64 * γ ^ 2 := by
    dsimp only [secondHankelQuadForm]; push_cast; ring
  refine ⟨heq, ?_⟩
  rw [heq, norm_mul, norm_pow, show ‖(-64 : ℂ)‖ = 64 by norm_num]
  nlinarith [norm_nonneg γ, sq_nonneg ‖γ‖]

/-- Endpoint evaluation at $p_1 = 2$: for any `γ, η : ℂ`, the parameterized quadratic form
collapses to $-16$, whose modulus is $16 < 64$. -/
private lemma norm_secondHankelQuadForm_at_two (γ η : ℂ) :
    secondHankelQuadForm 2 γ η = -16 ∧ ‖secondHankelQuadForm 2 γ η‖ = 16 := by
  have heq : secondHankelQuadForm 2 γ η = -16 := by
    dsimp only [secondHankelQuadForm]; push_cast; ring
  refine ⟨heq, ?_⟩
  rw [heq]; norm_num

/-- Interior bound for $0 < p_1 < 2$: applying the Choi–Kim–Sugawa maximum formula in the
same-sign regime $A C \ge 0$ with $|\widetilde{B}| \ge 2 (1 - |\widetilde{C}|)$ yields
`‖secondHankelQuadForm p₁ γ η‖ ≤ 64 - 3 * p₁ ^ 4 < 64`. -/
private lemma norm_secondHankelQuadForm_lt_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2)
    {γ η : ℂ} (hγ : ‖γ‖ ≤ 1) (hη : ‖η‖ ≤ 1) :
    ‖secondHankelQuadForm x γ η‖ ≤ 64 - 3 * x ^ 4 ∧
      ‖secondHankelQuadForm x γ η‖ < 64 := by
  let A : ℝ := -x ^ 4
  let B : ℝ := 2 * x ^ 2 * (4 - x ^ 2)
  let C : ℝ := 2 * (-32 + 4 * x ^ 2 + x ^ 4)
  let D₀ : ℝ := 12 * x * (4 - x ^ 2)
  have hx_sq : x ^ 2 < 4 := by nlinarith
  have hx_pow4 : 0 < x ^ 4 := by positivity
  have h4x : 0 < 4 - x ^ 2 := by linarith
  have hD₀ : 0 < D₀ := by dsimp only [D₀]; positivity
  have hA_neg : A < 0 := by dsimp only [A]; linarith
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hC_neg : C < 0 := by dsimp only [C]; nlinarith [hx_sq, sq_nonneg x]
  have h1γ : 0 ≤ 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  let Z : ℂ := (A : ℂ) + (B : ℂ) * γ + (C : ℂ) * γ ^ 2
  have htri : ‖secondHankelQuadForm x γ η‖ ≤ ‖Z‖ + D₀ * (1 - ‖γ‖ ^ 2) := by
    change ‖Z + η * (D₀ : ℂ) * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖Z‖ + D₀ * (1 - ‖γ‖ ^ 2)
    have h1 := norm_add_le Z (η * (D₀ : ℂ) * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ))
    have h2 : ‖η * (D₀ : ℂ) * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ)‖ = ‖η‖ * (D₀ * (1 - ‖γ‖ ^ 2)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hD₀.le,
        Real.norm_of_nonneg h1γ, mul_assoc]
    rw [h2] at h1
    have h3 : ‖η‖ * (D₀ * (1 - ‖γ‖ ^ 2)) ≤ 1 * (D₀ * (1 - ‖γ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right hη (mul_nonneg hD₀.le h1γ)
    linarith
  let A' : ℝ := A / D₀
  let B' : ℝ := B / D₀
  let C' : ℝ := C / D₀
  have hZ_factor : Z = (D₀ : ℂ) * ((A' : ℂ) + (B' : ℂ) * γ + (C' : ℂ) * γ ^ 2) := by
    dsimp only [Z, A', B', C']
    have hD₀_c : (D₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD₀.ne'
    push_cast; field_simp [hD₀_c]
  have hfactor_obj : ‖Z‖ + D₀ * (1 - ‖γ‖ ^ 2) = D₀ * choiKimSugawaObj A' B' C' γ := by
    rw [hZ_factor, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD₀.le, choiKimSugawaObj_apply]
    ring
  have hγ_mem : γ ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hγ
  have hle_Y : choiKimSugawaObj A' B' C' γ ≤ choiKimSugawaY A' B' C' := le_choiKimSugawaY hγ_mem
  have hA'_neg : A' < 0 := div_neg_of_neg_of_pos hA_neg hD₀
  have hB'_pos : 0 < B' := div_pos hB_pos hD₀
  have hC'_neg : C' < 0 := div_neg_of_neg_of_pos hC_neg hD₀
  have hAC' : 0 ≤ A' * C' := (mul_pos_of_neg_of_neg hA'_neg hC'_neg).le
  have hC'_eq : C' = -(8 + x ^ 2) / (6 * x) := by
    dsimp only [C', C, D₀]; field_simp [hx0.ne', h4x.ne']; ring
  have hC'_gt_one : 1 < |C'| := by
    rw [abs_of_neg hC'_neg, hC'_eq, neg_div, neg_neg, one_lt_div (by positivity)]
    have hprod : 0 < (2 - x) * (4 - x) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hB'_cond : 2 * (1 - |C'|) ≤ |B'| :=
    (show 2 * (1 - |C'|) < 0 by linarith).le.trans (abs_nonneg B')
  have hY_eq : choiKimSugawaY A' B' C' = |A'| + |B'| + |C'| :=
    choiKimSugawaY_of_mul_nonneg_of_ge hAC' hB'_cond
  have hsum_eq : D₀ * (|A'| + |B'| + |C'|) = 64 - 3 * x ^ 4 := by
    rw [abs_of_neg hA'_neg, abs_of_pos hB'_pos, abs_of_neg hC'_neg]
    dsimp only [A', B', C', A, B, C]; field_simp [hD₀.ne']; ring
  have hmain_le : ‖secondHankelQuadForm x γ η‖ ≤ 64 - 3 * x ^ 4 := by
    calc
      ‖secondHankelQuadForm x γ η‖ ≤ ‖Z‖ + D₀ * (1 - ‖γ‖ ^ 2) := htri
      _ = D₀ * choiKimSugawaObj A' B' C' γ := hfactor_obj
      _ ≤ D₀ * choiKimSugawaY A' B' C' := mul_le_mul_of_nonneg_left hle_Y hD₀.le
      _ = 64 - 3 * x ^ 4 := by rw [hY_eq, hsum_eq]
  exact ⟨hmain_le, by linarith⟩

/-- Uniform scaled bound `2304 * ‖secondHankelDet f‖ ≤ 64` for every function
`f ∈ Complex.IsMaMindaConvex quadMaMinda`. -/
theorem norm_mul_secondHankelDet_le_sixty_four {f : ℂ → ℂ}
    (hf : Complex.IsMaMindaConvex quadMaMinda f) :
    2304 * ‖secondHankelDet f‖ ≤ 64 := by
  obtain ⟨θ, p, hf_θ, hp, him, hp₁_nonneg, hp₁_le, hode, hnorm_eq⟩ :=
    exists_caratheodory_rotateNormalized_secondHankelDet hf
  obtain ⟨γ, η, hγ, hη, hparam⟩ := exists_param_mul_secondHankelDet
    hf_θ.isNormalizedAnalytic (fun _ hz ↦ hf_θ.deriv_ne_zero hz) hp him hode
  let p₁ : ℝ := (Complex.taylorCoeffZero p 1).re
  have h2304 : 2304 * ‖secondHankelDet f‖ = ‖secondHankelQuadForm p₁ γ η‖ := by
    rw [← hnorm_eq, show (2304 : ℝ) = ‖(2304 : ℂ)‖ by norm_num, ← norm_mul, hparam]; rfl
  rw [h2304]
  rcases hp₁_nonneg.eq_or_lt with hp₁0 | hp₁_pos
  · have hx0 : p₁ = 0 := hp₁0.symm
    rw [hx0]; exact (norm_secondHankelQuadForm_at_zero_le hγ).2
  · rcases hp₁_le.eq_or_lt with hp₁2 | hp₁_lt
    · dsimp only [p₁]; rw [hp₁2, (norm_secondHankelQuadForm_at_two γ η).2]; norm_num
    · exact (norm_secondHankelQuadForm_lt_of_mem_Ioo hp₁_pos hp₁_lt hγ hη).2.le

/-- **Upper bound on the second Hankel determinant for $\mathcal{C}(\varphi)$.** Every function
`f ∈ Complex.IsMaMindaConvex quadMaMinda` satisfies `‖secondHankelDet f‖ ≤ 1 / 36`. -/
theorem norm_secondHankelDet_le {f : ℂ → ℂ} (hf : Complex.IsMaMindaConvex quadMaMinda f) :
    ‖secondHankelDet f‖ ≤ 1 / 36 := by
  linarith [norm_mul_secondHankelDet_le_sixty_four hf]

/-! ### 4. Extremal function and sharpness of $|H_2(2)| \le 1 / 36$ -/

/-- Extremal function in $\mathcal{C}(\varphi)$ for the second Hankel determinant $H_2(2)$,
constructed via `quadConvexFromSchwarz` from the two-fold Schwarz map $z \mapsto z^2$. -/
noncomputable def extremalSecondHankel : ℂ → ℂ := quadConvexFromSchwarz (fun z ↦ z ^ 2)

/-- Definitional formula for `extremalSecondHankel`. -/
theorem extremalSecondHankel_def :
    extremalSecondHankel = quadConvexFromSchwarz (fun z ↦ z ^ 2) := by rfl

/-- Pointwise evaluation formula for `extremalSecondHankel`. -/
@[simp, grind =]
theorem extremalSecondHankel_apply (z : ℂ) :
    extremalSecondHankel z = quadConvexFromSchwarz (fun z ↦ z ^ 2) z := by rfl

/-- `extremalSecondHankel` belongs to `Complex.IsMaMindaConvex quadMaMinda`. -/
theorem isMaMindaConvex_extremalSecondHankel :
    Complex.IsMaMindaConvex quadMaMinda extremalSecondHankel := by
  rw [extremalSecondHankel_def]
  exact isMaMindaConvex_quadConvexFromSchwarz (isSchwarzMap_pow (by decide))

/-- `extremalSecondHankel` satisfies the differential equation
$1 + z \widetilde{f}''(z) / \widetilde{f}'(z) = \varphi(z^2)$ throughout `Metric.ball (0 : ℂ) 1`. -/
theorem ode_extremalSecondHankel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv extremalSecondHankel) z / deriv extremalSecondHankel z =
      quadMaMinda (z ^ 2) := by
  rw [extremalSecondHankel_def]
  exact ode_quadConvexFromSchwarz (isSchwarzMap_pow (k := 2) (by decide)) hz

private lemma taylorCoeffZero_sq_one_to_four :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 1 = 0 ∧
      Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 2 = 1 ∧
      Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 3 = 0 ∧
      Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 4 = 0 := by
  have hsq_eq : (fun z : ℂ ↦ z ^ 2) = fun z : ℂ ↦ z * z := funext sq
  have hid_eq : (fun z : ℂ ↦ z) = fun z : ℂ ↦ z * (1 : ℂ) := funext fun z ↦ (mul_one z).symm
  have hd_id : DifferentiableOn ℂ (fun z : ℂ ↦ z) (Metric.ball 0 1) := differentiableOn_id
  have hd_one : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (Metric.ball 0 1) :=
    differentiableOn_const 1
  have h1 : Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 1 = 0 := by
    rw [hsq_eq, taylorCoeffZero_mul_id hd_id 0, Complex.taylorCoeffZero_zero]
  have h2 : Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 2 = 1 := by
    rw [hsq_eq, taylorCoeffZero_mul_id hd_id 1, Complex.taylorCoeffZero_one, deriv_id'']
  have h3 : Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 3 = 0 := by
    rw [hsq_eq, taylorCoeffZero_mul_id hd_id 2, hid_eq, taylorCoeffZero_mul_id hd_one 1,
      taylorCoeffZero_const]; simp
  have h4 : Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 4 = 0 := by
    rw [hsq_eq, taylorCoeffZero_mul_id hd_id 3, hid_eq, taylorCoeffZero_mul_id hd_one 2,
      taylorCoeffZero_const]; simp
  exact ⟨h1, h2, h3, h4⟩

/-- Maclaurin coefficients of `extremalSecondHankel` of orders $2, 3, 4, 5$:
$a_2 = 0$, $a_3 = 1 / 6$, $a_4 = 0$, and $a_5 = 3 / 80$. -/
theorem taylorCoeffZero_extremalSecondHankel :
    Complex.taylorCoeffZero extremalSecondHankel 2 = 0 ∧
      Complex.taylorCoeffZero extremalSecondHankel 3 = 1 / 6 ∧
      Complex.taylorCoeffZero extremalSecondHankel 4 = 0 ∧
      Complex.taylorCoeffZero extremalSecondHankel 5 = 3 / 80 := by
  have hf := isMaMindaConvex_extremalSecondHankel
  have hω : Complex.IsSchwarzMap (fun z : ℂ ↦ z ^ 2) := isSchwarzMap_pow (by decide)
  obtain ⟨ha₂, ha₃, ha₄, ha₅⟩ := taylorCoeffZero_of_ode_quadMaMinda_schwarz
    hf.isNormalizedAnalytic (fun _ hz ↦ hf.deriv_ne_zero hz) hω fun _ hz ↦
      ode_extremalSecondHankel hz
  obtain ⟨hc₁, hc₂, hc₃, hc₄⟩ := taylorCoeffZero_sq_one_to_four
  rw [ha₂, ha₃, ha₄, ha₅, hc₁, hc₂, hc₃, hc₄]; norm_num

/-- Exact evaluation $H_2(2) = -1 / 36$ on `extremalSecondHankel`. -/
theorem secondHankelDet_extremalSecondHankel :
    secondHankelDet extremalSecondHankel = -1 / 36 := by
  obtain ⟨ha₂, ha₃, ha₄, _⟩ := taylorCoeffZero_extremalSecondHankel
  rw [secondHankelDet_eq, ha₂, ha₃, ha₄]; norm_num

/-- `extremalSecondHankel` attains the sharp modulus $|H_2(2)| = 1 / 36$. -/
theorem norm_secondHankelDet_extremalSecondHankel :
    ‖secondHankelDet extremalSecondHankel‖ = 1 / 36 := by
  rw [secondHankelDet_extremalSecondHankel]; norm_num

/-- **Sharp second Hankel determinant bound for $\mathcal{C}(\varphi)$.** Every function in
`Complex.IsMaMindaConvex quadMaMinda` satisfies `‖secondHankelDet f‖ ≤ 1 / 36`, and equality is
attained by `extremalSecondHankel ∈ Complex.IsMaMindaConvex quadMaMinda` with
`secondHankelDet extremalSecondHankel = -1 / 36`. -/
theorem sharp_secondHankelDet_quadMaMinda :
    (∀ f : ℂ → ℂ, Complex.IsMaMindaConvex quadMaMinda f → ‖secondHankelDet f‖ ≤ 1 / 36) ∧
      ∃ f : ℂ → ℂ, Complex.IsMaMindaConvex quadMaMinda f ∧
        secondHankelDet f = -1 / 36 ∧ ‖secondHankelDet f‖ = 1 / 36 :=
  ⟨fun _ hf ↦ norm_secondHankelDet_le hf,
    extremalSecondHankel, isMaMindaConvex_extremalSecondHankel,
    secondHankelDet_extremalSecondHankel, norm_secondHankelDet_extremalSecondHankel⟩

end Papers.arxiv_2604_10301
