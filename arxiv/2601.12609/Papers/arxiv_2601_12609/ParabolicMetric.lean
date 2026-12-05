module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Jorge
   Rivera-Noriega, "A class of non-cylindrical domains for parabolic equations",
   arXiv:2601.12609, https://arxiv.org/abs/2601.12609. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Parabolic Homogeneity, Quasi-Norm, and Metric on Space-Time

Formalization under standard Lean axioms of Section 2.1 and Theorem 3 of
Alberto Domínguez Corella and Jorge Rivera-Noriega,
*"A class of non-cylindrical domains for parabolic equations"* (`arXiv:2601.12609`),
developing parabolic homogeneity on $\dot{\mathbb{R}}^{n+1} = \mathbb{R} \times \mathbb{R}^n$,
general $(\alpha, \beta)$ and parabolic scaling of the heat operator, the non-isotropic dilation
$T_\lambda$ and its product and Euclidean operator norms, the defining equation
$t^2 / \rho^4 + \|x\|^2 / \rho^2 = 1$, and the parabolic metric of Jones and Fabes–Rivière.

## Main declarations

* `Papers.arxiv_2601_12609.heatOperator`, `heatOperator_scaling_eq`,
  `heatOperator_scaling_eq_of_eq_two_mul`, `heatOperator_parabolicDilation_eq`: heat operator
  $H u = \partial_t u - \Delta_x u$ and its general $(\alpha, \beta)$ and parabolic scaling laws.
* `Papers.arxiv_2601_12609.parabolicDilation`, `parabolicDilationCLM`,
  `norm_parabolicDilationCLM`, `parabolicDilationEuclidCLM`,
  `norm_parabolicDilationEuclidCLM`: parabolic dilation $T_\lambda(t, x) = (\lambda^2 t, \lambda x)$
  and its product and Euclidean operator norms $\max\{\lambda, \lambda^2\}$ (Eq. `(3)`).
* `Papers.arxiv_2601_12609.parabolicDefiningFun`, `continuousOn_parabolicDefiningFun`,
  `strictAntiOn_parabolicDefiningFun`, `tendsto_parabolicDefiningFun_atTop`,
  `tendsto_parabolicDefiningFun_nhdsWithin_zero`: defining function $F(t, x, \rho)$ and its
  monotonicity and limits (Eq. `(4)`).
* `Papers.arxiv_2601_12609.parabolicNorm`, `parabolicDefiningFun_parabolicNorm_eq_one`,
  `parabolicNorm_unique_of_parabolicDefiningFun_eq_one`, `parabolicNorm_parabolicDilation`:
  parabolic quasi-norm $\rho(t, x)$ and degree-$1$ parabolic homogeneity.
* `Papers.arxiv_2601_12609.parabolicDist`, `parabolicNorm_add_le`, `parabolicDist_triangle`,
  `parabolicMetricSpace`, `parabolicMetricSpace_toTopologicalSpace_eq`,
  `parabolicNorm_comparability`: parabolic metric on $\dot{\mathbb{R}}^{n+1}$ (Theorem 3),
  equivalence with the Euclidean product topology, and comparability with $|t|^{1/2} + \|x\|$
  (Eq. `(6)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12609

/-! ### Heat operator and parabolic dilation scaling -/

/-- The heat operator $H u(t, x) = \partial_t u(t, x) - \sum_{j=1}^n \partial_{x_j}^2 u(t, x)$
on space-time $\mathbb{R} \times \mathbb{R}^n$. -/
noncomputable def heatOperator {n : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun t ↦ u (t, p.2)) p.1 -
    ∑ j : Fin n,
      deriv (fun s : ℝ ↦
        deriv (fun r : ℝ ↦ u (p.1, p.2 + r • EuclideanSpace.single j (1 : ℝ))) s) 0

/-- Unfolding identity for `heatOperator`. -/
theorem heatOperator_def {n : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    heatOperator u p =
      deriv (fun t ↦ u (t, p.2)) p.1 -
        ∑ j : Fin n,
          deriv (fun s : ℝ ↦
            deriv (fun r : ℝ ↦
              u (p.1, p.2 + r • EuclideanSpace.single j (1 : ℝ))) s) 0 := by
  unfold heatOperator
  rfl

private lemma deriv_comp_const_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x : ℝ) :
    deriv (fun t ↦ f (c * t)) x = c * deriv f (c * x) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * t) (c * 1) x := (hasDerivAt_id x).const_mul c
  have h2 : HasDerivAt (fun t : ℝ ↦ f (c * t)) (deriv f (c * x) * (c * 1)) x :=
    (hf (c * x)).hasDerivAt.comp x h1
  rw [h2.deriv]
  ring

private lemma heatOperator_linear_scaling_eq {n : ℕ} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (a b : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    heatOperator (fun q ↦ u (a * q.1, b • q.2)) p =
      a * deriv (fun t ↦ u (t, b • p.2)) (a * p.1) -
        b ^ 2 *
          ∑ j : Fin n,
            deriv (fun s : ℝ ↦
              deriv (fun r : ℝ ↦
                u (a * p.1, b • p.2 + r • EuclideanSpace.single j (1 : ℝ))) s) 0 := by
  have ht_diff : Differentiable ℝ (fun t ↦ u (t, b • p.2)) :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide)
  have ht : deriv (fun t ↦ u (a * t, b • p.2)) p.1 =
      a * deriv (fun t ↦ u (t, b • p.2)) (a * p.1) :=
    deriv_comp_const_mul ht_diff a p.1
  have hx : ∀ j : Fin n,
      deriv (fun s : ℝ ↦
        deriv (fun r : ℝ ↦ u (a * p.1, b • (p.2 + r • EuclideanSpace.single j (1 : ℝ)))) s)
        0 =
      b ^ 2 *
        deriv (fun s : ℝ ↦
          deriv (fun r : ℝ ↦ u (a * p.1, b • p.2 + r • EuclideanSpace.single j (1 : ℝ))) s)
          0 := by
    intro j
    let g : ℝ → ℝ := fun r ↦ u (a * p.1, b • p.2 + r • EuclideanSpace.single j (1 : ℝ))
    have hg_c2 : ContDiff ℝ (1 + 1) g :=
      hu.comp (contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const)))
    have hg_diff : Differentiable ℝ g := hg_c2.differentiable (by decide)
    have hdg_diff : Differentiable ℝ (deriv g) :=
      (contDiff_succ_iff_deriv.mp hg_c2).2.2.differentiable one_ne_zero
    have h_inner :
        (fun s : ℝ ↦
          deriv (fun r : ℝ ↦ u (a * p.1, b • (p.2 + r • EuclideanSpace.single j (1 : ℝ))))
            s) =
        fun s : ℝ ↦ b * deriv g (b * s) := by
      ext s
      simpa [g, smul_add, mul_smul] using deriv_comp_const_mul hg_diff b s
    have h_outer : deriv (fun s : ℝ ↦ b * deriv g (b * s)) 0 =
        b * deriv (fun s : ℝ ↦ deriv g (b * s)) 0 :=
      deriv_const_mul b (hdg_diff.comp (differentiable_id.const_mul b)).differentiableAt
    rw [h_inner, h_outer, deriv_comp_const_mul hdg_diff b 0]
    dsimp only [g]
    ring
  simp only [heatOperator, ht, hx, ← Finset.mul_sum]

/-- General $(\alpha, \beta)$ scaling of the heat operator: for $\lambda > 0$ and
$v(t, x) = u(\lambda^\alpha t, \lambda^\beta x)$,
$H v(t, x) = \lambda^\alpha \partial_t u(\lambda^\alpha t, \lambda^\beta x) -
\lambda^{2\beta} \Delta_x u(\lambda^\alpha t, \lambda^\beta x)$. -/
theorem heatOperator_scaling_eq {n : ℕ} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) {lam : ℝ} (hlam : 0 < lam) (α β : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    heatOperator (fun q ↦ u (lam ^ α * q.1, (lam ^ β) • q.2)) p =
      lam ^ α * deriv (fun t ↦ u (t, (lam ^ β) • p.2)) (lam ^ α * p.1) -
        lam ^ (2 * β) *
          ∑ j : Fin n,
            deriv (fun s : ℝ ↦
              deriv (fun r : ℝ ↦
                u (lam ^ α * p.1,
                  (lam ^ β) • p.2 + r • EuclideanSpace.single j (1 : ℝ))) s) 0 := by
  have h := heatOperator_linear_scaling_eq hu (lam ^ α) (lam ^ β) p
  have hpow : (lam ^ β) ^ 2 = lam ^ (2 * β) := by
    rw [sq, ← Real.rpow_add hlam, two_mul]
  rwa [hpow] at h

/-- When $\alpha = 2\beta$, the general $(\alpha, \beta)$ rescaling $v(t, x) = u(\lambda^\alpha t,
\lambda^\beta x)$ scales the heat operator homogeneously:
$H v(t, x) = \lambda^\alpha (H u)(\lambda^\alpha t, \lambda^\beta x)$. -/
theorem heatOperator_scaling_eq_of_eq_two_mul {n : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    {lam : ℝ} (hlam : 0 < lam) {α β : ℝ} (hαβ : α = 2 * β)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    heatOperator (fun q ↦ u (lam ^ α * q.1, (lam ^ β) • q.2)) p =
      lam ^ α * heatOperator u (lam ^ α * p.1, (lam ^ β) • p.2) := by
  rw [heatOperator_scaling_eq hu hlam α β p, ← hαβ, ← mul_sub, heatOperator_def]

/-- Parabolic dilation scaling of the heat operator: if $v(t, x) = u(\lambda^2 t, \lambda x)$
for a $C^2$ function $u$, then $H v(t, x) = \lambda^2 (H u)(\lambda^2 t, \lambda x)$. -/
theorem heatOperator_parabolicDilation_eq {n : ℕ} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    heatOperator (fun q ↦ u (lam ^ 2 * q.1, lam • q.2)) p =
      lam ^ 2 * heatOperator u (lam ^ 2 * p.1, lam • p.2) := by
  rw [heatOperator_linear_scaling_eq hu (lam ^ 2) lam p, ← mul_sub, heatOperator_def]

/-! ### Parabolic dilation $T_\lambda$ -/

/-- The non-isotropic parabolic dilation $T_\lambda(t, x) = (\lambda^2 t, \lambda x)$ on
$\mathbb{R} \times \mathbb{R}^n$. -/
@[expose]
def parabolicDilation {n : ℕ} (lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    ℝ × EuclideanSpace ℝ (Fin n) :=
  (lam ^ 2 * p.1, lam • p.2)

/-- Coordinate formula for `parabolicDilation`. -/
theorem parabolicDilation_def {n : ℕ} (lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDilation lam p = (lam ^ 2 * p.1, lam • p.2) :=
  rfl

@[simp]
theorem parabolicDilation_fst {n : ℕ} (lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (parabolicDilation lam p).1 = lam ^ 2 * p.1 :=
  rfl

@[simp]
theorem parabolicDilation_snd {n : ℕ} (lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (parabolicDilation lam p).2 = lam • p.2 :=
  rfl

@[simp]
theorem parabolicDilation_zero {n : ℕ} (lam : ℝ) :
    parabolicDilation lam (0 : ℝ × EuclideanSpace ℝ (Fin n)) = 0 := by
  ext <;> simp

@[simp]
theorem parabolicDilation_zero_left {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDilation 0 p = 0 := by
  ext <;> simp

@[simp]
theorem parabolicDilation_one {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDilation 1 p = p := by
  ext <;> simp

@[simp]
theorem parabolicDilation_add {n : ℕ} (lam : ℝ) (p q : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDilation lam (p + q) = parabolicDilation lam p + parabolicDilation lam q := by
  ext <;> simp [mul_add, smul_add]

@[simp]
theorem parabolicDilation_neg {n : ℕ} (lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDilation lam (-p) = -parabolicDilation lam p := by
  ext <;> simp

/-- Composition of parabolic dilations satisfies $T_\lambda \circ T_\mu = T_{\lambda \mu}$. -/
theorem parabolicDilation_comp {n : ℕ} (lam mu : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDilation lam (parabolicDilation mu p) = parabolicDilation (lam * mu) p := by
  ext
  · simp only [parabolicDilation_fst]
    ring
  · simp [smul_smul]

/-- The parabolic dilation $T_\lambda$ packaged as a continuous $\mathbb{R}$-linear operator on
$\mathbb{R} \times \mathbb{R}^n$. -/
noncomputable def parabolicDilationCLM {n : ℕ} (lam : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (lam ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap
    (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))

@[simp]
theorem parabolicDilationCLM_apply {n : ℕ} (lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDilationCLM lam p = parabolicDilation lam p := by
  unfold parabolicDilationCLM
  rfl

/-- Upper bound on the Euclidean norm of $T_\lambda(t, x)$ for $\lambda \ge 0$:
$\sqrt{(\lambda^2 t)^2 + \|\lambda x\|^2} \le \max\{\lambda, \lambda^2\} \sqrt{t^2 + \|x\|^2}$. -/
theorem parabolicDilation_euclidNorm_le {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    Real.sqrt ((parabolicDilation lam p).1 ^ 2 + ‖(parabolicDilation lam p).2‖ ^ 2) ≤
      max lam (lam ^ 2) * Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) := by
  set M := max lam (lam ^ 2)
  have hM : 0 ≤ M := le_max_of_le_left hlam
  have h1 : lam ≤ M := le_max_left _ _
  have h2 : lam ^ 2 ≤ M := le_max_right _ _
  rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
  refine Real.sqrt_le_sqrt ?_
  simp only [parabolicDilation_fst, parabolicDilation_snd, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hlam]
  have ht : (lam ^ 2 * p.1) ^ 2 ≤ M ^ 2 * p.1 ^ 2 := by
    calc (lam ^ 2 * p.1) ^ 2 = (lam ^ 2) ^ 2 * p.1 ^ 2 := by ring
      _ ≤ M ^ 2 * p.1 ^ 2 := by gcongr
  have hx : (lam * ‖p.2‖) ^ 2 ≤ M ^ 2 * ‖p.2‖ ^ 2 := by
    calc (lam * ‖p.2‖) ^ 2 = lam ^ 2 * ‖p.2‖ ^ 2 := by ring
      _ ≤ M ^ 2 * ‖p.2‖ ^ 2 := by gcongr
  linarith

/-- Upper bound on the product norm of $T_\lambda(t, x)$ for $\lambda \ge 0$. -/
theorem parabolicDilation_norm_le {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖parabolicDilation lam p‖ ≤ max lam (lam ^ 2) * ‖p‖ := by
  set M := max lam (lam ^ 2)
  have hM : 0 ≤ M := le_max_of_le_left hlam
  rw [Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · simp only [parabolicDilation_fst, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hlam]
    calc lam ^ 2 * |p.1| ≤ M * |p.1| := by gcongr; exact le_max_right _ _
      _ ≤ M * ‖p‖ := by gcongr; exact norm_fst_le p
  · simp only [parabolicDilation_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam]
    calc lam * ‖p.2‖ ≤ M * ‖p.2‖ := by gcongr; exact le_max_left _ _
      _ ≤ M * ‖p‖ := by gcongr; exact norm_snd_le p

/-- Exact product operator norm $\|T_\lambda\| = \max\{\lambda, \lambda^2\}$ for $\lambda > 0$
when $n \ge 1$. -/
theorem norm_parabolicDilationCLM {n : ℕ} [NeZero n] {lam : ℝ} (hlam : 0 < lam) :
    ‖parabolicDilationCLM (n := n) lam‖ = max lam (lam ^ 2) := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left hlam.le)
      (parabolicDilation_norm_le hlam.le)
  · refine max_le ?_ ?_
    · let e : ℝ × EuclideanSpace ℝ (Fin n) := (0, EuclideanSpace.single 0 (1 : ℝ))
      have he_norm : ‖e‖ = 1 := by
        simp [e, Prod.norm_def, PiLp.norm_single]
      have hTe_norm : ‖parabolicDilationCLM lam e‖ = lam := by
        simp only [parabolicDilationCLM_apply, parabolicDilation_fst, parabolicDilation_snd, e,
          mul_zero, Prod.norm_def, norm_zero, PiLp.norm_single, norm_one, norm_smul,
          Real.norm_eq_abs, abs_of_pos hlam, mul_one, max_eq_right hlam.le]
      have hle := ContinuousLinearMap.le_opNorm (parabolicDilationCLM lam) e
      rwa [he_norm, hTe_norm, mul_one] at hle
    · let e : ℝ × EuclideanSpace ℝ (Fin n) := (1, 0)
      have he_norm : ‖e‖ = 1 := by simp [e, Prod.norm_def]
      have hTe_norm : ‖parabolicDilationCLM lam e‖ = lam ^ 2 := by
        simp only [parabolicDilationCLM_apply, parabolicDilation_fst, parabolicDilation_snd, e,
          mul_one, smul_zero, Prod.norm_def, Real.norm_eq_abs, abs_pow, abs_of_pos hlam, norm_zero,
          max_eq_left (sq_nonneg lam)]
      have hle := ContinuousLinearMap.le_opNorm (parabolicDilationCLM lam) e
      rwa [he_norm, hTe_norm, mul_one] at hle

/-- The parabolic dilation $T_\lambda$ regarded as a continuous $\mathbb{R}$-linear operator on
the Euclidean space $\mathbb{R}^{n+1} \cong \ell^2(\mathbb{R} \times \mathbb{R}^n)$. -/
noncomputable def parabolicDilationEuclidCLM {n : ℕ} (lam : ℝ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
    (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
    ((parabolicDilationCLM lam).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap)

@[simp]
theorem parabolicDilationEuclidCLM_apply {n : ℕ} (lam : ℝ)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    parabolicDilationEuclidCLM lam p = WithLp.toLp 2 (parabolicDilation lam (WithLp.ofLp p)) := by
  unfold parabolicDilationEuclidCLM
  rfl

/-- Exact Euclidean operator norm $\|T_\lambda\| = \max\{\lambda, \lambda^2\}$ on
$\mathbb{R}^{n+1}$ for $\lambda > 0$ when $n \ge 1$. -/
theorem norm_parabolicDilationEuclidCLM {n : ℕ} [NeZero n] {lam : ℝ} (hlam : 0 < lam) :
    ‖parabolicDilationEuclidCLM (n := n) lam‖ = max lam (lam ^ 2) := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left hlam.le) fun p ↦ ?_
    rw [parabolicDilationEuclidCLM_apply, WithLp.prod_norm_eq_of_L2,
      WithLp.prod_norm_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    exact parabolicDilation_euclidNorm_le hlam.le (WithLp.ofLp p)
  · refine max_le ?_ ?_
    · let e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
        WithLp.toLp 2 (0, EuclideanSpace.single 0 (1 : ℝ))
      have he_norm : ‖e‖ = 1 := by
        rw [WithLp.prod_norm_eq_of_L2]
        simp [e, PiLp.norm_single]
      have hTe_norm : ‖parabolicDilationEuclidCLM lam e‖ = lam := by
        rw [parabolicDilationEuclidCLM_apply, WithLp.prod_norm_eq_of_L2]
        simp [e, norm_smul, PiLp.norm_single, Real.sqrt_sq hlam.le]
      have hle := ContinuousLinearMap.le_opNorm (parabolicDilationEuclidCLM lam) e
      rwa [he_norm, hTe_norm, mul_one] at hle
    · let e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 (1, 0)
      have he_norm : ‖e‖ = 1 := by
        rw [WithLp.prod_norm_eq_of_L2]
        simp [e]
      have hTe_norm : ‖parabolicDilationEuclidCLM lam e‖ = lam ^ 2 := by
        rw [parabolicDilationEuclidCLM_apply, WithLp.prod_norm_eq_of_L2]
        simp [e, Real.sqrt_sq (sq_nonneg lam)]
      have hle := ContinuousLinearMap.le_opNorm (parabolicDilationEuclidCLM lam) e
      rwa [he_norm, hTe_norm, mul_one] at hle

/-! ### Defining function $F(t, x, \rho)$ and parabolic norm $\rho(t, x)$ -/

/-- The parabolic defining function $F(t, x, r) = t^2 / r^4 + \|x\|^2 / r^2$. -/
noncomputable def parabolicDefiningFun {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ :=
  p.1 ^ 2 / r ^ 4 + ‖p.2‖ ^ 2 / r ^ 2

/-- Explicit formula for `parabolicDefiningFun`. -/
theorem parabolicDefiningFun_def {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    parabolicDefiningFun p r = p.1 ^ 2 / r ^ 4 + ‖p.2‖ ^ 2 / r ^ 2 := by
  unfold parabolicDefiningFun
  rfl

private lemma euclidNormSq_pos_of_ne_zero {n : ℕ}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    0 < p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  by_contra hle
  push Not at hle
  have ht : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg ‖p.2‖]
  have hx : p.2 = 0 := by
    have : ‖p.2‖ = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg ‖p.2‖]
    exact norm_eq_zero.mp this
  exact hp (Prod.ext ht hx)

/-- For fixed $(t, x) \in \dot{\mathbb{R}}^{n+1}$, the function $\rho \mapsto F(t, x, \rho)$ is
continuous on $(0, \infty)$. -/
theorem continuousOn_parabolicDefiningFun {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (parabolicDefiningFun p) (Set.Ioi 0) := by
  have h1 : ContinuousOn (fun r : ℝ ↦ p.1 ^ 2 / r ^ 4) (Set.Ioi 0) :=
    continuousOn_const.div (continuousOn_pow 4) fun _ hr ↦ pow_ne_zero 4 (Set.mem_Ioi.mp hr).ne'
  have h2 : ContinuousOn (fun r : ℝ ↦ ‖p.2‖ ^ 2 / r ^ 2) (Set.Ioi 0) :=
    continuousOn_const.div (continuousOn_pow 2) fun _ hr ↦ pow_ne_zero 2 (Set.mem_Ioi.mp hr).ne'
  exact (h1.add h2).congr fun r _ ↦ (parabolicDefiningFun_def p r).symm

/-- For $(t, x) \ne (0, 0)$, the defining function $\rho \mapsto F(t, x, \rho)$ is strictly
decreasing on $(0, \infty)$. -/
theorem strictAntiOn_parabolicDefiningFun {n : ℕ}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    StrictAntiOn (parabolicDefiningFun p) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := Set.mem_Ioi.mp hr₁
  have hp_pos : 0 < p.1 ^ 2 + ‖p.2‖ ^ 2 := euclidNormSq_pos_of_ne_zero hp
  have h1 : p.1 ^ 2 / r₂ ^ 4 ≤ p.1 ^ 2 / r₁ ^ 4 := by gcongr
  have h2 : ‖p.2‖ ^ 2 / r₂ ^ 2 ≤ ‖p.2‖ ^ 2 / r₁ ^ 2 := by gcongr
  rw [parabolicDefiningFun_def, parabolicDefiningFun_def]
  by_cases ht0 : p.1 = 0
  · have hx_pos : 0 < ‖p.2‖ ^ 2 := by simpa [ht0] using hp_pos
    have hstrict : ‖p.2‖ ^ 2 / r₂ ^ 2 < ‖p.2‖ ^ 2 / r₁ ^ 2 := by gcongr
    linarith
  · have ht_pos : 0 < p.1 ^ 2 := sq_pos_of_ne_zero ht0
    have hstrict : p.1 ^ 2 / r₂ ^ 4 < p.1 ^ 2 / r₁ ^ 4 := by gcongr
    linarith

/-- For fixed $(t, x)$, $\lim_{\rho \to \infty} F(t, x, \rho) = 0$. -/
theorem tendsto_parabolicDefiningFun_atTop {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (parabolicDefiningFun p) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun r : ℝ ↦ p.1 ^ 2 / r ^ 4) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num))
  have h2 : Filter.Tendsto (fun r : ℝ ↦ ‖p.2‖ ^ 2 / r ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num))
  have hadd := h1.add h2
  rw [add_zero] at hadd
  exact hadd.congr fun r ↦ (parabolicDefiningFun_def p r).symm

/-- For $(t, x) \ne (0, 0)$, $\lim_{\rho \to 0^+} F(t, x, \rho) = \infty$. -/
theorem tendsto_parabolicDefiningFun_nhdsWithin_zero {n : ℕ}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    Filter.Tendsto (parabolicDefiningFun p) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hp_pos : 0 < p.1 ^ 2 + ‖p.2‖ ^ 2 := euclidNormSq_pos_of_ne_zero hp
  have hinv : Filter.Tendsto (fun r : ℝ ↦ r⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  by_cases ht0 : p.1 = 0
  · have hx_pos : 0 < ‖p.2‖ ^ 2 := by simpa [ht0] using hp_pos
    have hterm :
        Filter.Tendsto (fun r : ℝ ↦ ‖p.2‖ ^ 2 * (r⁻¹) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hx_pos ((Filter.tendsto_pow_atTop (by norm_num)).comp hinv)
    refine Filter.tendsto_atTop_mono (fun r ↦ ?_) hterm
    rw [parabolicDefiningFun_def, ht0, zero_pow (by norm_num), zero_div, zero_add,
      div_eq_mul_inv, inv_pow]
  · have ht_pos : 0 < p.1 ^ 2 := sq_pos_of_ne_zero ht0
    have hterm :
        Filter.Tendsto (fun r : ℝ ↦ p.1 ^ 2 * (r⁻¹) ^ 4)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop ht_pos ((Filter.tendsto_pow_atTop (by norm_num)).comp hinv)
    refine Filter.tendsto_atTop_mono (fun r ↦ ?_) hterm
    rw [parabolicDefiningFun_def, div_eq_mul_inv, inv_pow]
    exact le_add_of_nonneg_right (by positivity)

/-- The parabolic quasi-norm $\rho(t, x) = \|(t, x)\|$, given explicitly by the unique positive
solution of $t^2 / \rho^4 + \|x\|^2 / \rho^2 = 1$ for $(t, x) \ne (0, 0)$ and $\rho(0, 0) = 0$. -/
noncomputable def parabolicNorm {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt ((‖p.2‖ ^ 2 + Real.sqrt (‖p.2‖ ^ 4 + 4 * p.1 ^ 2)) / 2)

/-- Explicit radical formula for `parabolicNorm`. -/
theorem parabolicNorm_def {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicNorm p = Real.sqrt ((‖p.2‖ ^ 2 + Real.sqrt (‖p.2‖ ^ 4 + 4 * p.1 ^ 2)) / 2) := by
  unfold parabolicNorm
  rfl

private lemma parabolicNorm_radicand_nonneg {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    0 ≤ (‖p.2‖ ^ 2 + Real.sqrt (‖p.2‖ ^ 4 + 4 * p.1 ^ 2)) / 2 := by
  positivity

private lemma parabolicNorm_sq {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicNorm p ^ 2 = (‖p.2‖ ^ 2 + Real.sqrt (‖p.2‖ ^ 4 + 4 * p.1 ^ 2)) / 2 :=
  Real.sq_sqrt (parabolicNorm_radicand_nonneg p)

/-- Nonnegativity of the parabolic norm. -/
theorem parabolicNorm_nonneg {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    0 ≤ parabolicNorm p :=
  Real.sqrt_nonneg _

@[simp]
theorem parabolicNorm_zero {n : ℕ} :
    parabolicNorm (0 : ℝ × EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [parabolicNorm]

/-- Definiteness of the parabolic norm: $\rho(t, x) = 0 \iff (t, x) = (0, 0)$. -/
theorem parabolicNorm_eq_zero_iff {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicNorm p = 0 ↔ p = 0 := by
  refine ⟨fun hp ↦ ?_, by rintro rfl; exact parabolicNorm_zero⟩
  have hsum : ‖p.2‖ ^ 2 + Real.sqrt (‖p.2‖ ^ 4 + 4 * p.1 ^ 2) = 0 := by
    linarith [parabolicNorm_sq p, show parabolicNorm p ^ 2 = 0 by simp [hp]]
  have hx : p.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith [sq_nonneg ‖p.2‖, Real.sqrt_nonneg (‖p.2‖ ^ 4 + 4 * p.1 ^ 2)]))
  have hrt : Real.sqrt (4 * p.1 ^ 2) = 0 := by simpa [hx] using hsum
  have hrad : 4 * p.1 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hrt
  exact Prod.ext (sq_eq_zero_iff.mp (by linarith)) hx

/-- Strict positivity of $\rho(p)$ for $p \ne 0$. -/
theorem parabolicNorm_pos_of_ne_zero {n : ℕ} {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    0 < parabolicNorm p :=
  lt_of_le_of_ne (parabolicNorm_nonneg p) (Ne.symm ((parabolicNorm_eq_zero_iff p).not.mpr hp))

/-- For $p \ne 0$, $r = \rho(p)$ satisfies the defining equation $F(p, r) = 1$. -/
theorem parabolicDefiningFun_parabolicNorm_eq_one {n : ℕ}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    parabolicDefiningFun p (parabolicNorm p) = 1 := by
  set r := parabolicNorm p
  have hr : r ≠ 0 := (parabolicNorm_pos_of_ne_zero hp).ne'
  have hdiff : 2 * r ^ 2 - ‖p.2‖ ^ 2 = Real.sqrt (‖p.2‖ ^ 4 + 4 * p.1 ^ 2) := by
    linarith [parabolicNorm_sq p]
  have hsq : (2 * r ^ 2 - ‖p.2‖ ^ 2) ^ 2 = ‖p.2‖ ^ 4 + 4 * p.1 ^ 2 := by
    rw [hdiff, Real.sq_sqrt (by positivity)]
  rw [parabolicDefiningFun_def]
  field_simp
  linarith

/-- Uniqueness of the positive solution to $F(p, r) = 1$: if $r > 0$ and $F(p, r) = 1$, then
$r = \rho(p)$. -/
theorem parabolicNorm_unique_of_parabolicDefiningFun_eq_one {n : ℕ}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hF : parabolicDefiningFun p r = 1) :
    r = parabolicNorm p := by
  have hr4_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.ne'
  rw [parabolicDefiningFun_def] at hF
  have hpoly : p.1 ^ 2 + ‖p.2‖ ^ 2 * r ^ 2 = r ^ 4 := by
    have hmul := congrArg (· * r ^ 4) hF
    field_simp at hmul
    linarith
  have hnonneg : 0 ≤ 2 * r ^ 2 - ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg p.1, sq_pos_of_pos hr]
  have hdiff : 2 * r ^ 2 - ‖p.2‖ ^ 2 = Real.sqrt (‖p.2‖ ^ 4 + 4 * p.1 ^ 2) := by
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    linarith
  nlinarith [parabolicNorm_nonneg p, parabolicNorm_sq p]

/-- Degree-$1$ parabolic homogeneity: $\rho(T_\lambda(p)) = \lambda \rho(p)$ for $\lambda \ge 0$. -/
theorem parabolicNorm_parabolicDilation {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicNorm (parabolicDilation lam p) = lam * parabolicNorm p := by
  rw [parabolicNorm_def, parabolicNorm_def]
  simp only [parabolicDilation_fst, parabolicDilation_snd, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hlam]
  have hrad : (lam * ‖p.2‖) ^ 4 + 4 * (lam ^ 2 * p.1) ^ 2 =
      (lam ^ 2) ^ 2 * (‖p.2‖ ^ 4 + 4 * p.1 ^ 2) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg (lam ^ 2)), Real.sqrt_sq (sq_nonneg lam)]
  have hnum : ((lam * ‖p.2‖) ^ 2 + lam ^ 2 * Real.sqrt (‖p.2‖ ^ 4 + 4 * p.1 ^ 2)) / 2 =
      lam ^ 2 * ((‖p.2‖ ^ 2 + Real.sqrt (‖p.2‖ ^ 4 + 4 * p.1 ^ 2)) / 2) := by ring
  rw [hnum, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]

/-- Symmetry of the parabolic norm under negation: $\rho(-p) = \rho(p)$. -/
@[simp]
theorem parabolicNorm_neg {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicNorm (-p) = parabolicNorm p := by
  simp [parabolicNorm]

/-- Relation between the Euclidean norm of $T_{\lambda^{-1}}(p)$ and the defining function
$F(p, \lambda)$ for $\lambda > 0$. -/
theorem euclidNormSq_parabolicDilation_inv {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (parabolicDilation lam⁻¹ p).1 ^ 2 + ‖(parabolicDilation lam⁻¹ p).2‖ ^ 2 =
      parabolicDefiningFun p lam := by
  simp only [parabolicDilation_fst, parabolicDilation_snd, parabolicDefiningFun_def, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
  field_simp

private lemma parabolicDefiningFun_le_one_iff {n : ℕ}
    (p : ℝ × EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    parabolicDefiningFun p r ≤ 1 ↔ parabolicNorm p ≤ r := by
  by_cases hp : p = 0
  · subst hp
    simp [parabolicDefiningFun_def, hr.le]
  · have hrp : 0 < parabolicNorm p := parabolicNorm_pos_of_ne_zero hp
    rw [← parabolicDefiningFun_parabolicNorm_eq_one hp]
    exact (strictAntiOn_parabolicDefiningFun hp).le_iff_ge hr hrp

/-! ### Parabolic metric and comparability -/

/-- The parabolic distance $D((t, x), (s, y)) = \rho(t - s, x - y)$ on
$\dot{\mathbb{R}}^{n+1}$. -/
noncomputable def parabolicDist {n : ℕ} (p q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  parabolicNorm (p - q)

/-- Unfolding identity for `parabolicDist`. -/
theorem parabolicDist_def {n : ℕ} (p q : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDist p q = parabolicNorm (p - q) := by
  unfold parabolicDist
  rfl

theorem parabolicDist_nonneg {n : ℕ} (p q : ℝ × EuclideanSpace ℝ (Fin n)) :
    0 ≤ parabolicDist p q :=
  parabolicNorm_nonneg (p - q)

@[simp]
theorem parabolicDist_self {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDist p p = 0 := by
  simp [parabolicDist_def]

theorem parabolicDist_eq_zero_iff {n : ℕ} (p q : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDist p q = 0 ↔ p = q := by
  rw [parabolicDist_def, parabolicNorm_eq_zero_iff, sub_eq_zero]

theorem parabolicDist_comm {n : ℕ} (p q : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDist p q = parabolicDist q p := by
  rw [parabolicDist_def, parabolicDist_def, ← neg_sub, parabolicNorm_neg]

private noncomputable def euclidNormR1 {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)

private lemma euclidNormR1_sq {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    euclidNormR1 p ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma euclidNormR1_nonneg {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    0 ≤ euclidNormR1 p :=
  Real.sqrt_nonneg _

private lemma euclidNormR1_eq_norm_toLp {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    euclidNormR1 p = ‖WithLp.toLp 2 p‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [euclidNormR1]

private lemma euclidNormR1_add_le {n : ℕ} (p q : ℝ × EuclideanSpace ℝ (Fin n)) :
    euclidNormR1 (p + q) ≤ euclidNormR1 p + euclidNormR1 q := by
  simpa only [euclidNormR1_eq_norm_toLp, WithLp.toLp_add] using
    norm_add_le (WithLp.toLp 2 p) (WithLp.toLp 2 q)

private lemma euclidNormR1_parabolicDilation_le_of_le_one {n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    euclidNormR1 (parabolicDilation θ p) ≤ θ * euclidNormR1 p := by
  have hmax : max θ (θ ^ 2) = θ := max_eq_left (by nlinarith)
  simpa [euclidNormR1, hmax] using parabolicDilation_euclidNorm_le hθ0 p

/-- Subadditivity (quasi-triangle inequality) of the parabolic norm:
$\rho(p + q) \le \rho(p) + \rho(q)$. -/
theorem parabolicNorm_add_le {n : ℕ} (p q : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicNorm (p + q) ≤ parabolicNorm p + parabolicNorm q := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  set lam1 := parabolicNorm p
  set lam2 := parabolicNorm q
  have hlam1 : 0 < lam1 := parabolicNorm_pos_of_ne_zero hp
  have hlam2 : 0 < lam2 := parabolicNorm_pos_of_ne_zero hq
  set lam := lam1 + lam2
  have hlam : 0 < lam := add_pos hlam1 hlam2
  set θ1 := lam1 / lam
  set θ2 := lam2 / lam
  have hdecomp : parabolicDilation lam⁻¹ (p + q) =
      parabolicDilation θ1 (parabolicDilation lam1⁻¹ p) +
        parabolicDilation θ2 (parabolicDilation lam2⁻¹ q) := by
    rw [parabolicDilation_add, parabolicDilation_comp, parabolicDilation_comp]
    have hc1 : θ1 * lam1⁻¹ = lam⁻¹ := by simp only [θ1]; field_simp
    have hc2 : θ2 * lam2⁻¹ = lam⁻¹ := by simp only [θ2]; field_simp
    rw [hc1, hc2]
  have hunit1 : euclidNormR1 (parabolicDilation lam1⁻¹ p) = 1 := by
    rw [euclidNormR1, euclidNormSq_parabolicDilation_inv hlam1 p,
      parabolicDefiningFun_parabolicNorm_eq_one hp, Real.sqrt_one]
  have hunit2 : euclidNormR1 (parabolicDilation lam2⁻¹ q) = 1 := by
    rw [euclidNormR1, euclidNormSq_parabolicDilation_inv hlam2 q,
      parabolicDefiningFun_parabolicNorm_eq_one hq, Real.sqrt_one]
  have heuclid : euclidNormR1 (parabolicDilation lam⁻¹ (p + q)) ≤ 1 := by
    calc euclidNormR1 (parabolicDilation lam⁻¹ (p + q))
        = euclidNormR1 (parabolicDilation θ1 (parabolicDilation lam1⁻¹ p) +
            parabolicDilation θ2 (parabolicDilation lam2⁻¹ q)) := by rw [hdecomp]
      _ ≤ euclidNormR1 (parabolicDilation θ1 (parabolicDilation lam1⁻¹ p)) +
            euclidNormR1 (parabolicDilation θ2 (parabolicDilation lam2⁻¹ q)) :=
          euclidNormR1_add_le _ _
      _ ≤ θ1 * euclidNormR1 (parabolicDilation lam1⁻¹ p) +
            θ2 * euclidNormR1 (parabolicDilation lam2⁻¹ q) :=
          add_le_add
            (euclidNormR1_parabolicDilation_le_of_le_one (div_nonneg hlam1.le hlam.le)
              ((div_le_one hlam).mpr (by linarith)) _)
            (euclidNormR1_parabolicDilation_le_of_le_one (div_nonneg hlam2.le hlam.le)
              ((div_le_one hlam).mpr (by linarith)) _)
      _ = 1 := by
          rw [hunit1, hunit2, mul_one, mul_one]
          simp only [θ1, θ2, ← add_div]
          exact div_self hlam.ne'
  have hF_le : parabolicDefiningFun (p + q) lam ≤ 1 := by
    rw [← euclidNormSq_parabolicDilation_inv hlam (p + q), ← euclidNormR1_sq]
    nlinarith [euclidNormR1_nonneg (parabolicDilation lam⁻¹ (p + q))]
  exact (parabolicDefiningFun_le_one_iff (p + q) hlam).mp hF_le

/-- Triangle inequality for the parabolic distance on $\dot{\mathbb{R}}^{n+1}$. -/
theorem parabolicDist_triangle {n : ℕ} (p q r : ℝ × EuclideanSpace ℝ (Fin n)) :
    parabolicDist p r ≤ parabolicDist p q + parabolicDist q r := by
  rw [parabolicDist_def, parabolicDist_def, parabolicDist_def]
  have hsub : p - r = (p - q) + (q - r) := by abel
  rw [hsub]
  exact parabolicNorm_add_le (p - q) (q - r)

/-- The parabolic `MetricSpace` structure on $\dot{\mathbb{R}}^{n+1}$ induced by `parabolicDist`.
Defined as a `def` rather than a global `instance` so it does not conflict with the standard
product metric on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
@[expose, instance_reducible]
noncomputable def parabolicMetricSpace (n : ℕ) : MetricSpace (ℝ × EuclideanSpace ℝ (Fin n)) where
  dist := parabolicDist
  dist_self := parabolicDist_self
  dist_comm := parabolicDist_comm
  dist_triangle := parabolicDist_triangle
  edist_dist x y := by
    rw [ENNReal.ofReal_eq_coe_nnreal (parabolicDist_nonneg x y)]
  eq_of_dist_eq_zero h := (parabolicDist_eq_zero_iff _ _).mp h

/-- Distance function induced by `parabolicMetricSpace` coincides with `parabolicDist`. -/
@[simp]
theorem parabolicMetricSpace_dist (n : ℕ) :
    @dist _ (parabolicMetricSpace n).toDist = parabolicDist :=
  rfl

/-- Equivalence of the parabolic quasi-norm with $|t|^{1/2} + \|x\|$:
$\frac{1}{2}(|t|^{1/2} + \|x\|) \le \rho(t, x) \le |t|^{1/2} + \|x\|$. -/
theorem parabolicNorm_comparability {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * (Real.sqrt |p.1| + ‖p.2‖) ≤ parabolicNorm p ∧
      parabolicNorm p ≤ Real.sqrt |p.1| + ‖p.2‖ := by
  set a := Real.sqrt |p.1|
  set b := ‖p.2‖
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have ha4 : a ^ 4 = p.1 ^ 2 := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ = |p.1| ^ 2 := by rw [Real.sq_sqrt (abs_nonneg _)]
      _ = p.1 ^ 2 := sq_abs p.1
  set S := Real.sqrt (b ^ 4 + 4 * p.1 ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = b ^ 4 + 4 * a ^ 4 := by rw [Real.sq_sqrt (by positivity), ha4]
  have hr2 : parabolicNorm p ^ 2 = (b ^ 2 + S) / 2 := parabolicNorm_sq p
  refine ⟨?_, ?_⟩
  · have hstep : ((1 / 2 : ℝ) * (a + b)) ^ 2 ≤ parabolicNorm p ^ 2 := by
      rw [hr2]
      by_cases hneg : a ^ 2 + 2 * a * b - b ^ 2 ≤ 0
      · nlinarith
      · push Not at hneg
        have hpoly : (a ^ 2 + 2 * a * b - b ^ 2) ^ 2 ≤ 4 * (b ^ 4 + 4 * a ^ 4) := by
          nlinarith [sq_nonneg (2 * a ^ 2 - a * b - b ^ 2), sq_nonneg (a * b - b ^ 2),
            sq_nonneg a, sq_nonneg b, mul_nonneg ha (pow_nonneg hb 3)]
        have hlin : a ^ 2 + 2 * a * b - b ^ 2 ≤ 2 * S := by nlinarith
        linarith
    nlinarith [parabolicNorm_nonneg p]
  · have hstep : parabolicNorm p ^ 2 ≤ (a + b) ^ 2 := by
      rw [hr2]
      have hrhs_nonneg : 0 ≤ 2 * a ^ 2 + 4 * a * b + b ^ 2 := by positivity
      have hpoly : b ^ 4 + 4 * a ^ 4 ≤ (2 * a ^ 2 + 4 * a * b + b ^ 2) ^ 2 := by
        nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg (pow_nonneg ha 3) hb,
          mul_nonneg (sq_nonneg a) (sq_nonneg b), mul_nonneg ha (pow_nonneg hb 3)]
      have hsq_le : S ^ 2 ≤ (2 * a ^ 2 + 4 * a * b + b ^ 2) ^ 2 := by linarith [hS2]
      have hlin : S ≤ 2 * a ^ 2 + 4 * a * b + b ^ 2 := by nlinarith
      linarith
    nlinarith [parabolicNorm_nonneg p]

/-- The topology induced by `parabolicMetricSpace n` coincides with the standard Euclidean product
topology on $\mathbb{R} \times \mathbb{R}^n$. -/
theorem parabolicMetricSpace_toTopologicalSpace_eq (n : ℕ) :
    (parabolicMetricSpace n).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℝ × EuclideanSpace ℝ (Fin n))) := by
  refine TopologicalSpace.ext_nhds fun p ↦
    Filter.ext fun (s : Set (ℝ × EuclideanSpace ℝ (Fin n))) ↦ ?_
  rw [@Metric.mem_nhds_iff (ℝ × EuclideanSpace ℝ (Fin n))
      (parabolicMetricSpace n).toPseudoMetricSpace p s,
    Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hball⟩
    refine ⟨min (ε / 2) ((ε / 2) ^ 2), lt_min (half_pos hε) (sq_pos_of_pos (half_pos hε)),
      fun q hq ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hq
    have hlt1 : |q.1 - p.1| < (ε / 2) ^ 2 :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hq (min_le_right _ _))
    have hlt2 : ‖q.2 - p.2‖ < ε / 2 :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hq (min_le_left _ _))
    have hsqrt : Real.sqrt |q.1 - p.1| < ε / 2 := by
      simpa [Real.sqrt_sq (half_pos hε).le] using Real.sqrt_lt_sqrt (abs_nonneg _) hlt1
    have hcomp := (parabolicNorm_comparability (q - p)).2
    simp only [Prod.fst_sub, Prod.snd_sub] at hcomp
    change parabolicNorm (q - p) < ε
    linarith
  · rintro ⟨δ, hδ, hball⟩
    refine ⟨(1 / 2 : ℝ) * min δ (Real.sqrt δ),
      mul_pos (by norm_num) (lt_min hδ (Real.sqrt_pos.mpr hδ)), fun q hq ↦ hball ?_⟩
    change parabolicNorm (q - p) < (1 / 2 : ℝ) * min δ (Real.sqrt δ) at hq
    have hcomp := (parabolicNorm_comparability (q - p)).1
    have hsum : Real.sqrt |q.1 - p.1| + ‖q.2 - p.2‖ < min δ (Real.sqrt δ) := by
      change (1 / 2 : ℝ) * (Real.sqrt |q.1 - p.1| + ‖q.2 - p.2‖) ≤ parabolicNorm (q - p) at hcomp
      linarith
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
    refine ⟨?_, lt_of_le_of_lt (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (lt_of_lt_of_le hsum (min_le_left _ _))⟩
    have hrt : Real.sqrt |q.1 - p.1| < Real.sqrt δ :=
      lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _))
        (lt_of_lt_of_le hsum (min_le_right _ _))
    calc |q.1 - p.1| = Real.sqrt |q.1 - p.1| ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
      _ < Real.sqrt δ ^ 2 := by gcongr
      _ = δ := Real.sq_sqrt hδ.le

end Papers.arxiv_2601_12609
