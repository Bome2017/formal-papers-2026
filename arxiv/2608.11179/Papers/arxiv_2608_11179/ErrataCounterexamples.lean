module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Aydogmus, Mustafa Mullahasanoglu,
   "Arithmetic selection rules in dispersionless Hamiltonian systems", arXiv:2608.11179 (v1),
   https://arxiv.org/abs/2608.11179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2608_11179.SelectionRules
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Algebraic Counterexamples and Repairs for Intermediate Equations

Constructs compiling counterexamples on genuine smooth fields for the two intermediate prefactor
and sign discrepancies in Fatma Aydogmus and Mustafa Mullahasanoglu,
*Arithmetic selection rules in dispersionless Hamiltonian systems* (`arXiv:2608.11179v1`):

1. **Zero-curvature Lax pair `\eqref{eq:levi-UV}` (line 238)**: the derivative matrix in $V$ carries
   an extra factor of $2$, leaving spurious $\pm 2 \lambda u_x, \pm 2 \lambda v_x$ and doubled
   $u_{xx}, v_{xx}$ terms in $V_x + [V, U]$; removing that factor of $2$ restores the exact
   zero-curvature representation of the Levi system `\eqref{Levi}`.
2. **Flux potential in eq. (49) (line 536)**: the integrand inside $[\,\cdot\,]_x$ sums the two
   equal selection-rule fractions with a plus sign instead of taking minus one copy, differing
   by a factor of $-2$ from the true Poisson bracket flux potential
   $-\frac{(m-l)nk}{n+k-1}\pi^{n+k-1}\phi'^{m+l-1}$.

## Main declarations

- `Papers.arxiv_2608_11179.leviU`, `Papers.arxiv_2608_11179.leviVLiteral`,
  `Papers.arxiv_2608_11179.leviVCorrected`: Literal and corrected $2 \times 2$ Lax matrices for
  the Levi system (`\eqref{eq:levi-UV}`).
- `Papers.arxiv_2608_11179.levi_literal_counterexample_u_sin`,
  `Papers.arxiv_2608_11179.levi_literal_counterexample_v_sin`: Explicit smooth counterexamples
  at $(u, v) = (\sin x, 0)$ and $(u, v) = (0, \sin x)$ with $\lambda = 1$, $k = 0$.
- `Papers.arxiv_2608_11179.levi_corrected_zeroCurvature_offDiag`: Exact off-diagonal
  zero-curvature identity for `leviVCorrected` on arbitrary $C^2$ fields $u, v$.
- `Papers.arxiv_2608_11179.eq49FluxLiteral`, `Papers.arxiv_2608_11179.eq49FluxCorrected`:
  Literal and corrected flux potentials in eq. (49).
- `Papers.arxiv_2608_11179.eq49_counterexample_pell_one_two`: Explicit smooth $2\pi$-periodic
  counterexample on $\pi(x) = 2 + \sin x$, $\phi(x) = 2x - \cos x$ for Pell exponents
  $(n, m) = (1, 1)$ and $(k, l) = (2, 3)$.
-/

public section

namespace Papers.arxiv_2608_11179

/-! ### 1. Discrepancy in `\eqref{eq:levi-UV}` (Line 238) -/

/-- Entrywise spatial derivative $\partial_x M(x)$ of a $2 \times 2$ matrix-valued function. -/
noncomputable def dxMat (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ dx (fun y ↦ M y i j) x

/-- Zero-curvature spatial expression $V_x + [V, U] = V_x + V U - U V$. -/
noncomputable def zeroCurvatureRHS (U V : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  dxMat V x + (V x * U x - U x * V x)

/-- Auxiliary variable $s = \frac{1}{2}(u + v + k/2)$ in `\eqref{eq:levi-UV}`. -/
noncomputable def leviS (u v : ℝ → ℝ) (k x : ℝ) : ℝ :=
  (u x + v x + k / 2) / 2

/-- Spectral matrix $U$ in `\eqref{eq:levi-UV}`. -/
noncomputable def leviU (u v : ℝ → ℝ) (k lam x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![leviS u v k x - lam, -v x; u x, lam - leviS u v k x]

/-- Undifferentiated matrix $\begin{pmatrix} \frac{1}{2}(u-v) & v \\ u & \frac{1}{2}(v-u)
\end{pmatrix}$ in `\eqref{eq:levi-UV}`. -/
noncomputable def leviDerivMat (u v : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(u x - v x) / 2, v x; u x, (v x - u x) / 2]

/-- Literal $V$-matrix printed in `\eqref{eq:levi-UV}` (with factor $2$ on the derivative
matrix). -/
noncomputable def leviVLiteral (u v : ℝ → ℝ) (k lam x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * (lam + leviS u v k x)) • leviU u v k lam x + (2 : ℝ) • dxMat (leviDerivMat u v) x

/-- Corrected $V$-matrix (removing the extra factor $2$ on the derivative matrix). -/
noncomputable def leviVCorrected (u v : ℝ → ℝ) (k lam x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * (lam + leviS u v k x)) • leviU u v k lam x + dxMat (leviDerivMat u v) x

/-- Right-hand side $u_{xx} + (u^2 + 2uv + ku)_x$ of the first Levi equation `\eqref{Levi}`. -/
noncomputable def leviRHSU (u v : ℝ → ℝ) (k x : ℝ) : ℝ :=
  dx (dx u) x + dx (fun y ↦ u y ^ 2 + 2 * u y * v y + k * u y) x

/-- Right-hand side $-v_{xx} + (v^2 + 2uv + kv)_x$ of the second Levi equation `\eqref{Levi}`. -/
noncomputable def leviRHSV (u v : ℝ → ℝ) (k x : ℝ) : ℝ :=
  -dx (dx v) x + dx (fun y ↦ v y ^ 2 + 2 * u y * v y + k * v y) x

private lemma differentiable_dx_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (dx f) := by
  have h1 : dx f = fun x ↦ fderiv ℝ f x 1 := by
    ext x
    have hd : HasDerivAt f (fderiv ℝ f x 1) x :=
      (hf.differentiable two_ne_zero x).hasFDerivAt.hasDerivAt
    rw [dx_def, hd.deriv]
  rw [h1]
  exact ((hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable
    one_ne_zero

private lemma dx_leviS {u v : ℝ → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (k x : ℝ) : dx (leviS u v k) x = (dx u x + dx v x) / 2 := by
  have hd : HasDerivAt (fun y ↦ (u y + v y + k / 2) / 2) ((dx u x + dx v x + 0) / 2) x := by
    rw [dx_def, dx_def]
    exact (((hu x).hasDerivAt.add (hv x).hasDerivAt).add (hasDerivAt_const x (k / 2))).div_const 2
  rw [dx_def]
  calc deriv (leviS u v k) x = (dx u x + dx v x + 0) / 2 := hd.deriv
    _ = (dx u x + dx v x) / 2 := by ring

private lemma levi_general_offDiag {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (c k lam x : ℝ) :
    let V : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ (2 * (lam + leviS u v k y)) • leviU u v k lam y + c • dxMat (leviDerivMat u v) y
    zeroCurvatureRHS (leviU u v k lam) V x 1 0 =
      c * dx (dx u) x + (2 + 2 * c) * leviS u v k x * dx u x +
        (2 - 2 * c) * lam * dx u x + 2 * dx (leviS u v k) x * u x +
        c * (dx v x - dx u x) * u x ∧
    zeroCurvatureRHS (leviU u v k lam) V x 0 1 =
      c * dx (dx v) x - (2 + 2 * c) * leviS u v k x * dx v x -
        (2 - 2 * c) * lam * dx v x - 2 * dx (leviS u v k) x * v x -
        c * (dx u x - dx v x) * v x := by
  intro V
  have hu1 : Differentiable ℝ u := hu.differentiable two_ne_zero
  have hv1 : Differentiable ℝ v := hv.differentiable two_ne_zero
  have hdu1 : Differentiable ℝ (dx u) := differentiable_dx_of_contDiff2 hu
  have hdv1 : Differentiable ℝ (dx v) := differentiable_dx_of_contDiff2 hv
  have hs1 : Differentiable ℝ (leviS u v k) :=
    ((hu1.add hv1).add (differentiable_const _)).div_const 2
  have hV10 : (fun y ↦ V y 1 0) =
      fun y ↦ 2 * (lam + leviS u v k y) * u y + c * dx u y := by
    ext y
    simp [V, leviU, dxMat, leviDerivMat]
  have hV01 : (fun y ↦ V y 0 1) =
      fun y ↦ -(2 * (lam + leviS u v k y) * v y) + c * dx v y := by
    ext y
    simp [V, leviU, dxMat, leviDerivMat]
  have hD00 : (fun y ↦ dxMat (leviDerivMat u v) y 0 0) = fun y ↦ (dx u y - dx v y) / 2 := by
    ext y
    have hd : HasDerivAt (fun z ↦ (u z - v z) / 2) ((dx u y - dx v y) / 2) y := by
      rw [dx_def, dx_def]
      exact ((hu1 y).hasDerivAt.sub (hv1 y).hasDerivAt).div_const 2
    simp only [dxMat, leviDerivMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, dx_def]
    exact hd.deriv
  have hD11 : (fun y ↦ dxMat (leviDerivMat u v) y 1 1) = fun y ↦ (dx v y - dx u y) / 2 := by
    ext y
    have hd : HasDerivAt (fun z ↦ (v z - u z) / 2) ((dx v y - dx u y) / 2) y := by
      rw [dx_def, dx_def]
      exact ((hv1 y).hasDerivAt.sub (hu1 y).hasDerivAt).div_const 2
    simp only [dxMat, leviDerivMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, dx_def]
    exact hd.deriv
  have hD10 : ∀ y, dxMat (leviDerivMat u v) y 1 0 = dx u y := fun y ↦ by
    simp [dxMat, leviDerivMat]
  have hD01 : ∀ y, dxMat (leviDerivMat u v) y 0 1 = dx v y := fun y ↦ by
    simp [dxMat, leviDerivMat]
  refine ⟨?_, ?_⟩
  · have hdV : HasDerivAt (fun y ↦ 2 * (lam + leviS u v k y) * u y + c * dx u y)
        (2 * (0 + dx (leviS u v k) x) * u x + 2 * (lam + leviS u v k x) * dx u x +
          c * dx (dx u) x) x := by
      rw [dx_def, dx_def, dx_def]
      exact ((((hasDerivAt_const x lam).add (hs1 x).hasDerivAt).const_mul 2).mul
        (hu1 x).hasDerivAt).add ((hdu1 x).hasDerivAt.const_mul c)
    simp only [zeroCurvatureRHS, dxMat, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
    rw [hV10, dx_def, hdV.deriv]
    have h00 := congrFun hD00 x
    have h11 := congrFun hD11 x
    dsimp only [V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h00, h11, hD10 x]
    simp only [leviU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · have hdV : HasDerivAt (fun y ↦ -(2 * (lam + leviS u v k y) * v y) + c * dx v y)
        (-(2 * (0 + dx (leviS u v k) x) * v x + 2 * (lam + leviS u v k x) * dx v x) +
          c * dx (dx v) x) x := by
      rw [dx_def, dx_def, dx_def]
      exact (((((hasDerivAt_const x lam).add (hs1 x).hasDerivAt).const_mul 2).mul
        (hv1 x).hasDerivAt).neg).add ((hdv1 x).hasDerivAt.const_mul c)
    simp only [zeroCurvatureRHS, dxMat, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
    rw [hV01, dx_def, hdV.deriv]
    have h00 := congrFun hD00 x
    have h11 := congrFun hD11 x
    dsimp only [V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h00, h11, hD01 x]
    simp only [leviU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- **Exact zero-curvature theorem for `leviVCorrected`**: for any $C^2$ fields $u, v$ and
constants $k, \lambda$, the off-diagonal entries of $V_{\mathrm{corr}, x} + [V_{\mathrm{corr}}, U]$
reproduce the Levi system `\eqref{Levi}` identically. -/
theorem levi_corrected_zeroCurvature_offDiag {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (k lam x : ℝ) :
    zeroCurvatureRHS (leviU u v k lam) (leviVCorrected u v k lam) x 1 0 = leviRHSU u v k x ∧
    zeroCurvatureRHS (leviU u v k lam) (leviVCorrected u v k lam) x 0 1 = -leviRHSV u v k x := by
  have hu1 : Differentiable ℝ u := hu.differentiable two_ne_zero
  have hv1 : Differentiable ℝ v := hv.differentiable two_ne_zero
  have hgen := levi_general_offDiag hu hv 1 k lam x
  have hVeq : (fun y ↦ (2 * (lam + leviS u v k y)) • leviU u v k lam y +
      (1 : ℝ) • dxMat (leviDerivMat u v) y) = leviVCorrected u v k lam := by
    ext y i j; simp [leviVCorrected]
  rw [hVeq] at hgen
  refine ⟨?_, ?_⟩
  · have hpoly : dx (fun y ↦ u y ^ 2 + 2 * u y * v y + k * u y) x =
        2 * u x * dx u x + (2 * dx u x * v x + 2 * u x * dx v x) + k * dx u x := by
      rw [dx_def, dx_def, dx_def]
      exact ((((hu1 x).hasDerivAt.pow 2).add
        (((hu1 x).hasDerivAt.const_mul 2).mul (hv1 x).hasDerivAt)).add
        ((hu1 x).hasDerivAt.const_mul k)).congr_deriv (by ring) |>.deriv
    rw [hgen.1, leviRHSU, dx_leviS hu1 hv1, hpoly]
    unfold leviS
    ring
  · have hpoly : dx (fun y ↦ v y ^ 2 + 2 * u y * v y + k * v y) x =
        2 * v x * dx v x + (2 * dx u x * v x + 2 * u x * dx v x) + k * dx v x := by
      rw [dx_def, dx_def, dx_def]
      exact ((((hv1 x).hasDerivAt.pow 2).add
        (((hu1 x).hasDerivAt.const_mul 2).mul (hv1 x).hasDerivAt)).add
        ((hv1 x).hasDerivAt.const_mul k)).congr_deriv (by ring) |>.deriv
    rw [hgen.2, leviRHSV, dx_leviS hu1 hv1, hpoly]
    unfold leviS
    ring

private lemma dx_sin_eq : dx Real.sin = Real.cos := by
  ext x; rw [dx_def, Real.deriv_sin]

private lemma dx_cos_eq : dx Real.cos = fun x ↦ -Real.sin x := by
  ext x; rw [dx_def, Real.deriv_cos]

private lemma dx_const_zero (x : ℝ) : dx (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
  rw [dx_def, deriv_const]

/-- **Counterexample to literal `\eqref{eq:levi-UV}` (entry $(2, 1)$)**: for smooth fields
$u(x) = \sin x$, $v(x) = 0$ with $k = 0$ and $\lambda = 1$ at $x = 0$, the literal matrices $U, V$
give $(V_x + [V, U])_{2,1}(0) = -2 \ne 0 = u_{xx}(0) + (u^2 + 2uv + ku)_x(0)$. -/
theorem levi_literal_counterexample_u_sin :
    zeroCurvatureRHS (leviU Real.sin (fun _ ↦ 0) 0 1)
      (leviVLiteral Real.sin (fun _ ↦ 0) 0 1) 0 1 0 = -2 ∧
    leviRHSU Real.sin (fun _ ↦ 0) 0 0 = 0 ∧
    zeroCurvatureRHS (leviU Real.sin (fun _ ↦ 0) 0 1)
      (leviVLiteral Real.sin (fun _ ↦ 0) 0 1) 0 1 0 ≠
      leviRHSU Real.sin (fun _ ↦ 0) 0 0 := by
  have hc0 : ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
  have hgen := levi_general_offDiag Real.contDiff_sin hc0 2 0 1 0
  have hVeq : (fun y ↦ (2 * (1 + leviS Real.sin (fun _ ↦ 0) 0 y)) •
      leviU Real.sin (fun _ ↦ 0) 0 1 y +
      (2 : ℝ) • dxMat (leviDerivMat Real.sin (fun _ ↦ 0)) y) =
      leviVLiteral Real.sin (fun _ ↦ 0) 0 1 := by
    ext y i j; simp [leviVLiteral]
  rw [hVeq] at hgen
  have h1 : zeroCurvatureRHS (leviU Real.sin (fun _ ↦ 0) 0 1)
      (leviVLiteral Real.sin (fun _ ↦ 0) 0 1) 0 1 0 = -2 := by
    rw [hgen.1, dx_sin_eq, dx_cos_eq]
    simp [leviS, dx_const_zero]
    norm_num
  have h2 : leviRHSU Real.sin (fun _ ↦ 0) 0 0 = 0 := by
    have hcorr := (levi_corrected_zeroCurvature_offDiag Real.contDiff_sin hc0 0 1 0).1
    have hgen1 := levi_general_offDiag Real.contDiff_sin hc0 1 0 1 0
    have hV1 : (fun y ↦ (2 * (1 + leviS Real.sin (fun _ ↦ 0) 0 y)) •
        leviU Real.sin (fun _ ↦ 0) 0 1 y +
        (1 : ℝ) • dxMat (leviDerivMat Real.sin (fun _ ↦ 0)) y) =
        leviVCorrected Real.sin (fun _ ↦ 0) 0 1 := by
      ext y i j; simp [leviVCorrected]
    rw [hV1] at hgen1
    rw [← hcorr, hgen1.1, dx_sin_eq, dx_cos_eq]
    simp [leviS, dx_const_zero]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- **Counterexample to literal `\eqref{eq:levi-UV}` (entry $(1, 2)$)**: for smooth fields
$u(x) = 0$, $v(x) = \sin x$ with $k = 0$ and $\lambda = 1$ at $x = 0$, the literal matrices $U, V$
give $(V_x + [V, U])_{1,2}(0) = 2 \ne 0 = -v_t(0)$. -/
theorem levi_literal_counterexample_v_sin :
    zeroCurvatureRHS (leviU (fun _ ↦ 0) Real.sin 0 1)
      (leviVLiteral (fun _ ↦ 0) Real.sin 0 1) 0 0 1 = 2 ∧
    -leviRHSV (fun _ ↦ 0) Real.sin 0 0 = 0 ∧
    zeroCurvatureRHS (leviU (fun _ ↦ 0) Real.sin 0 1)
      (leviVLiteral (fun _ ↦ 0) Real.sin 0 1) 0 0 1 ≠
      -leviRHSV (fun _ ↦ 0) Real.sin 0 0 := by
  have hc0 : ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
  have hgen := levi_general_offDiag hc0 Real.contDiff_sin 2 0 1 0
  have hVeq : (fun y ↦ (2 * (1 + leviS (fun _ ↦ 0) Real.sin 0 y)) •
      leviU (fun _ ↦ 0) Real.sin 0 1 y +
      (2 : ℝ) • dxMat (leviDerivMat (fun _ ↦ 0) Real.sin) y) =
      leviVLiteral (fun _ ↦ 0) Real.sin 0 1 := by
    ext y i j; simp [leviVLiteral]
  rw [hVeq] at hgen
  have h1 : zeroCurvatureRHS (leviU (fun _ ↦ 0) Real.sin 0 1)
      (leviVLiteral (fun _ ↦ 0) Real.sin 0 1) 0 0 1 = 2 := by
    rw [hgen.2, dx_sin_eq, dx_cos_eq]
    simp [leviS, dx_const_zero]
    norm_num
  have h2 : -leviRHSV (fun _ ↦ 0) Real.sin 0 0 = 0 := by
    have hcorr := (levi_corrected_zeroCurvature_offDiag hc0 Real.contDiff_sin 0 1 0).2
    have hgen1 := levi_general_offDiag hc0 Real.contDiff_sin 1 0 1 0
    have hV1 : (fun y ↦ (2 * (1 + leviS (fun _ ↦ 0) Real.sin 0 y)) •
        leviU (fun _ ↦ 0) Real.sin 0 1 y +
        (1 : ℝ) • dxMat (leviDerivMat (fun _ ↦ 0) Real.sin) y) =
        leviVCorrected (fun _ ↦ 0) Real.sin 0 1 := by
      ext y i j; simp [leviVCorrected]
    rw [hV1] at hgen1
    rw [← hcorr, hgen1.2, dx_sin_eq, dx_cos_eq]
    simp [leviS, dx_const_zero]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-! ### 2. Discrepancy in Eq. (49) (Line 536) -/

/-- Literal flux expression inside $[\,\cdot\,]_x$ in eq. (49) (line 536). -/
noncomputable def eq49FluxLiteral (n m k l : ℕ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ (n + k - 1) * p.2 ^ (m + l - 1) *
    ((((m : ℝ) - l) * n * k) / ((n : ℝ) + k - 1) +
     (((m : ℝ) * (m - 1) * k - l * (l - 1) * n) / ((m : ℝ) + l - 1)))

/-- True flux potential $-\frac{(m - l) n k}{n + k - 1} \pi^{n+k-1} \phi'^{m+l-1}$ for
$\{I_{n,m}, I_{k,l}\}$ under the second selection rule `\eqref{2ndASR}`. -/
noncomputable def eq49FluxCorrected (n m k l : ℕ) (p : ℝ × ℝ) : ℝ :=
  -((((m : ℝ) - l) * n * k) / ((n : ℝ) + k - 1)) * p.1 ^ (n + k - 1) * p.2 ^ (m + l - 1)

/-- Under `secondSelectionRule n m k l`, the literal flux expression of eq. (49) equals
$-2$ times the true flux potential `eq49FluxCorrected`. -/
theorem eq49_flux_ratio_of_secondSelectionRule {n m k l : ℕ}
    (hsel : secondSelectionRule n m k l) (p : ℝ × ℝ) :
    eq49FluxLiteral n m k l p = -2 * eq49FluxCorrected n m k l p := by
  have hrat : ((((m : ℝ) - l) * n * k) / ((n : ℝ) + k - 1)) =
      (((m : ℝ) * (m - 1) * k - l * (l - 1) * n) / ((m : ℝ) + l - 1)) := by
    have hq := hsel
    rw [secondSelectionRule_def] at hq
    exact_mod_cast hq
  unfold eq49FluxLiteral eq49FluxCorrected
  rw [← hrat]
  ring

/-- **Counterexample to eq. (49) on smooth $2\pi$-periodic fields**: for
$\pi(x) = 2 + \sin x$, $\phi(x) = 2x - \cos x$ ($\phi'(x) = 2 + \sin x$) and Pell exponents
$(n, m) = (1, 1)$, $(k, l) = (2, 3)$, the literal flux potential at $x = 0$ equals $-128$ while
the true flux potential equals $64$, and the literal spatial derivative at $x = 0$ equals $-320$
whereas the true Poisson bracket integrand equals $160$. -/
theorem eq49_counterexample_pell_one_two :
    let π : ℝ → ℝ := fun x ↦ 2 + Real.sin x
    let φ : ℝ → ℝ := fun x ↦ 2 * x - Real.cos x
    Function.Periodic π (2 * Real.pi) ∧
    Function.Periodic (dx φ) (2 * Real.pi) ∧
    eq49FluxLiteral 1 1 2 3 (π 0, dx φ 0) = -128 ∧
    eq49FluxCorrected 1 1 2 3 (π 0, dx φ 0) = 64 ∧
    dx (fun y ↦ eq49FluxLiteral 1 1 2 3 (π y, dx φ y)) 0 = -320 ∧
    (varDerivPhi (monomialDensity 1 1) φ π 0 * varDerivPi (monomialDensity 2 3) φ π 0 -
      varDerivPi (monomialDensity 1 1) φ π 0 * varDerivPhi (monomialDensity 2 3) φ π 0) = 160 := by
  intro π φ
  have hdxφ : dx φ = π := by
    ext x
    have hd : HasDerivAt (fun y ↦ 2 * y - Real.cos y) (2 * 1 - (-Real.sin x)) x :=
      ((hasDerivAt_id' x).const_mul 2).sub (Real.hasDerivAt_cos x)
    rw [dx_def]
    calc deriv φ x = 2 * 1 - (-Real.sin x) := hd.deriv
      _ = π x := by dsimp [π]; ring
  have hπ_cd : ContDiff ℝ 1 π := contDiff_const.add (Real.contDiff_sin.of_le le_top)
  have hπ0 : π 0 = 2 := by simp [π]
  have hdxπ : dx π = Real.cos := by
    ext x
    have hd : HasDerivAt (fun y ↦ 2 + Real.sin y) (0 + Real.cos x) x :=
      (hasDerivAt_const x (2 : ℝ)).add (Real.hasDerivAt_sin x)
    rw [dx_def]
    calc deriv π x = 0 + Real.cos x := hd.deriv
      _ = Real.cos x := zero_add _
  have hdxπ0 : dx π 0 = 1 := by rw [hdxπ, Real.cos_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [π, Real.sin_add_two_pi]
  · rw [hdxφ]; intro x; simp [π, Real.sin_add_two_pi]
  · rw [hdxφ, hπ0]; unfold eq49FluxLiteral; norm_num
  · rw [hdxφ, hπ0]; unfold eq49FluxCorrected; norm_num
  · have hlit_eq : (fun y ↦ eq49FluxLiteral 1 1 2 3 (π y, dx φ y)) =
        fun y ↦ (-4 : ℝ) * (π y ^ 5) := by
      ext y; rw [hdxφ]; unfold eq49FluxLiteral; norm_num; ring
    have hd5 : HasDerivAt (fun y ↦ (-4 : ℝ) * (π y ^ 5)) ((-4 : ℝ) * (5 * π 0 ^ 4 * dx π 0)) 0 := by
      rw [dx_def]
      exact (((hasDerivAt_pow 5 (π 0)).comp 0
        ((hπ_cd.differentiable one_ne_zero 0).hasDerivAt)).const_mul (-4 : ℝ))
    rw [hlit_eq, dx_def, hd5.deriv, hπ0, hdxπ0]
    norm_num
  · rw [monomialPoissonBracket_integrand_eq le_rfl le_rfl (by omega) (by omega) hπ_cd
      (by rw [hdxφ]; exact hπ_cd) 0, hdxφ, hπ0, hdxπ0]
    norm_num

end Papers.arxiv_2608_11179
