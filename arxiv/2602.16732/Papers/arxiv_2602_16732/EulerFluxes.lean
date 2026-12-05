module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, Guosheng Fu, "An
   entropy-stable oscillation-eliminating dgsem for the euler equations on curvilinear meshes",
   arXiv:2602.16732 (v1), https://arxiv.org/abs/2602.16732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16732.EulerEntropy
public import Papers.arxiv_2602_16732.ReferenceDG
public import PaperLib.NumericalAnalysis.SummationByParts.KineticEnergyPreserving
public import PaperLib.Analysis.Real.LogarithmicMean

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvilinear Euler Fluxes, Nanson Push-Forward, LLF Interface Flux, and Chandrashekar EC Flux

Formalization of Sections 2.1–2.2 and 3.1–3.2 of Jielin Yang and Guosheng Fu, *An Entropy-Stable
Oscillation-Eliminating DGSEM for the Euler Equations on Curvilinear Meshes* (`arXiv:2602.16732v1`),
under standard Lean axioms, including disproofs of Source Discrepancies 2 and 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16732

open NumericalAnalysis.SummationByParts
open scoped Matrix

private lemma dotProduct_vec4 (u : Fin 4 → ℝ) (a b c d : ℝ) :
    u ⬝ᵥ ![a, b, c, d] = u 0 * a + u 1 * b + u 2 * c + u 3 * d := by
  rw [dotProduct, Fin.sum_univ_four]; rfl

/-! ### 1. Ideal-Gas Entropy Potential Function -/

/-- Dual entropy potential $\phi(\mathbf{U}) = \mathbf{U} \cdot \mathbf{V}(\mathbf{U}) -
\eta(\mathbf{U})$ for 2D compressible Euler. -/
def eulerPotentialFn2D (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  U ⬝ᵥ eulerEntropyVar2D γ U - eulerEntropy2D γ U
theorem eulerPotentialFn2D_def (γ : ℝ) :
    eulerPotentialFn2D γ = fun U ↦ U ⬝ᵥ eulerEntropyVar2D γ U - eulerEntropy2D γ U := by rfl
@[simp, grind =] theorem eulerPotentialFn2D_apply (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerPotentialFn2D γ U = U ⬝ᵥ eulerEntropyVar2D γ U - eulerEntropy2D γ U := by rfl
/-- Reduction $\phi(\mathbf{U}) = \rho$ when $\gamma \ne 1$, $\rho \ne 0$, and $p \ne 0$. -/
theorem eulerPotentialFn2D_eq_density_of_ne {γ : ℝ} {U : Fin 4 → ℝ} (hγ : γ ≠ 1)
    (hρ : U 0 ≠ 0) (hp : eulerPressure2D γ U ≠ 0) : eulerPotentialFn2D γ U = U 0 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [eulerPotentialFn2D_apply, eulerEntropyVar2D_eq_rho_vel_div_p hρ, dotProduct_vec4,
    eulerEntropy2D_eq, eulerVelX_apply, eulerVelY_apply]
  have hE : U 3 = eulerPressure2D γ U / (γ - 1) + (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0) := by
    rw [eulerPressure2D_eq γ U, mul_div_cancel_left₀ _ hγ1]; ring
  rw [hE]; field_simp [hγ1, hρ, hp]; ring
/-- For $\gamma > 1$ and $\mathbf{U} \in \Omega_{\mathrm{adm}}$, $\phi(\mathbf{U}) = U_0$. -/
theorem eulerPotentialFn2D_eq_density {γ : ℝ} {U : Fin 4 → ℝ} (hγ : 1 < γ)
    (hU : U ∈ eulerAdmissible2D) : eulerPotentialFn2D γ U = U 0 :=
  eulerPotentialFn2D_eq_density_of_ne hγ.ne' (eulerAdmissible2D_density_pos hU).ne'
    (eulerAdmissible2D_pressure_pos hγ hU).ne'

/-! ### 2. Continuous Curvilinear Coordinates and Metric Identities -/

/-- Coordinate map Jacobian matrix $D\Phi$. -/
def coordJacobian2D (xξ xη yξ yη : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![xξ, xη], ![yξ, yη]]
theorem coordJacobian2D_def :
    coordJacobian2D = fun xξ xη yξ yη ↦ ![![xξ, xη], ![yξ, yη]] := by rfl
@[simp, grind =] theorem coordJacobian2D_apply (xξ xη yξ yη : ℝ) :
    coordJacobian2D xξ xη yξ yη = ![![xξ, xη], ![yξ, yη]] := by rfl
/-- Coordinate map Jacobian determinant $\mathcal{J} = x_\xi y_\eta - x_\eta y_\xi$. -/
def coordDet2D (xξ xη yξ yη : ℝ) : ℝ := xξ * yη - xη * yξ
theorem coordDet2D_def : coordDet2D = fun xξ xη yξ yη ↦ xξ * yη - xη * yξ := by rfl
@[simp, grind =] theorem coordDet2D_apply (xξ xη yξ yη : ℝ) :
    coordDet2D xξ xη yξ yη = xξ * yη - xη * yξ := by rfl
theorem det_coordJacobian2D (xξ xη yξ yη : ℝ) :
    (coordJacobian2D xξ xη yξ yη).det = coordDet2D xξ xη yξ yη := by rw [Matrix.det_fin_two]; rfl
/-- Contravariant $\xi$-flux $\tilde{\mathbf{f}} = y_\eta \mathbf{f} - x_\eta \mathbf{g}$. -/
def contravariantFluxX {α β : Type*} [AddCommGroup β] [Module ℝ β]
    (f g : α → β) (yη xη : ℝ) (U : α) : β := yη • f U - xη • g U
theorem contravariantFluxX_def {α β : Type*} [AddCommGroup β] [Module ℝ β] (f g : α → β) :
    contravariantFluxX f g = fun yη xη U ↦ yη • f U - xη • g U := by rfl
@[simp, grind =] theorem contravariantFluxX_apply {α β : Type*} [AddCommGroup β] [Module ℝ β]
    (f g : α → β) (yη xη : ℝ) (U : α) :
    contravariantFluxX f g yη xη U = yη • f U - xη • g U := by rfl
/-- Contravariant $\eta$-flux $\tilde{\mathbf{g}} = -y_\xi \mathbf{f} + x_\xi \mathbf{g}$. -/
def contravariantFluxY {α β : Type*} [AddCommGroup β] [Module ℝ β]
    (f g : α → β) (yξ xξ : ℝ) (U : α) : β := -yξ • f U + xξ • g U
theorem contravariantFluxY_def {α β : Type*} [AddCommGroup β] [Module ℝ β] (f g : α → β) :
    contravariantFluxY f g = fun yξ xξ U ↦ -yξ • f U + xξ • g U := by rfl
@[simp, grind =] theorem contravariantFluxY_apply {α β : Type*} [AddCommGroup β] [Module ℝ β]
    (f g : α → β) (yξ xξ : ℝ) (U : α) :
    contravariantFluxY f g yξ xξ U = -yξ • f U + xξ • g U := by rfl
/-- Coordinate partial derivative $\partial_i u(z)$ on $\mathbb{R}^2$. -/
def coordPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 2) (u : (Fin 2 → ℝ) → F) (z : Fin 2 → ℝ) : F := fderiv ℝ u z (Pi.single i 1)
theorem coordPartial_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 2) :
    coordPartial (F := F) i = fun u z ↦ fderiv ℝ u z (Pi.single i 1) := by rfl
@[simp, grind =] theorem coordPartial_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 2) (u : (Fin 2 → ℝ) → F) (z : Fin 2 → ℝ) :
    coordPartial i u z = fderiv ℝ u z (Pi.single i 1) := by rfl

theorem coordPartial_zero_eq_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : (Fin 2 → ℝ) → F} {ξ η : ℝ} (hu : DifferentiableAt ℝ u ![ξ, η]) :
    coordPartial 0 u ![ξ, η] = deriv (fun t ↦ u ![t, η]) ξ := by
  have hl : HasDerivAt (fun t : ℝ ↦ (![t, η] : Fin 2 → ℝ)) (Pi.single 0 1) ξ := by
    rw [show (fun t : ℝ ↦ (![t, η] : Fin 2 → ℝ)) =
      fun t ↦ t • Pi.single (0 : Fin 2) (1 : ℝ) + ![0, η] by ext t i; fin_cases i <;> simp]
    simpa using ((hasDerivAt_id ξ).smul_const (Pi.single (0 : Fin 2) (1 : ℝ))).add_const ![0, η]
  exact (hu.hasFDerivAt.comp_hasDerivAt ξ hl).deriv.symm
theorem coordPartial_one_eq_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : (Fin 2 → ℝ) → F} {ξ η : ℝ} (hu : DifferentiableAt ℝ u ![ξ, η]) :
    coordPartial 1 u ![ξ, η] = deriv (fun s ↦ u ![ξ, s]) η := by
  have hl : HasDerivAt (fun s : ℝ ↦ (![ξ, s] : Fin 2 → ℝ)) (Pi.single 1 1) η := by
    rw [show (fun s : ℝ ↦ (![ξ, s] : Fin 2 → ℝ)) =
      fun s ↦ s • Pi.single (1 : Fin 2) (1 : ℝ) + ![ξ, 0] by ext s i; fin_cases i <;> simp]
    simpa using ((hasDerivAt_id η).smul_const (Pi.single (1 : Fin 2) (1 : ℝ))).add_const ![ξ, 0]
  exact (hu.hasFDerivAt.comp_hasDerivAt η hl).deriv.symm
theorem differentiableAt_coordPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : (Fin 2 → ℝ) → F} {z : Fin 2 → ℝ} (hu : ContDiffAt ℝ 2 u z) (i : Fin 2) :
    DifferentiableAt ℝ (coordPartial i u) z := by
  rw [coordPartial_def]
  exact ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const _)
/-- Clairaut commutation of mixed second partial derivatives for $C^2$ maps on $\mathbb{R}^2$. -/
theorem coordPartial_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : (Fin 2 → ℝ) → F} {z : Fin 2 → ℝ} (hu : ContDiffAt ℝ 2 u z) (i j : Fin 2) :
    coordPartial i (coordPartial j u) z = coordPartial j (coordPartial i u) z := by
  have hfd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hstep : ∀ a b : Fin 2, coordPartial a (coordPartial b u) z =
      fderiv ℝ (fderiv ℝ u) z (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
    rw [coordPartial_apply, coordPartial_def, fderiv_clm_apply hfd (differentiableAt_const _)]; simp
  rw [hstep i j, hstep j i]; exact (hu.isSymmSndFDerivAt (by norm_num)).eq _ _

private lemma coordProj2_contDiffAt {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {z : Fin 2 → ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ z) (k : Fin 2) : ContDiffAt ℝ 2 (fun w ↦ Φ w k) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).contDiff.contDiffAt.comp z hΦ
/-- Continuous $x$-metric identity $\partial_\xi x_\eta = \partial_\eta x_\xi$. -/
theorem cont_metric_identity_x_at {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {z : Fin 2 → ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ z) : coordPartial 0 (coordPartial 1 (fun w ↦ Φ w 0)) z =
      coordPartial 1 (coordPartial 0 (fun w ↦ Φ w 0)) z :=
  coordPartial_comm (coordProj2_contDiffAt hΦ 0) 0 1
theorem cont_metric_identity_x {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hΦ : ContDiff ℝ 2 Φ)
    (z : Fin 2 → ℝ) : coordPartial 0 (coordPartial 1 (fun w ↦ Φ w 0)) z =
      coordPartial 1 (coordPartial 0 (fun w ↦ Φ w 0)) z :=
  cont_metric_identity_x_at hΦ.contDiffAt
/-- Continuous $y$-metric identity $\partial_\xi y_\eta = \partial_\eta y_\xi$. -/
theorem cont_metric_identity_y_at {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {z : Fin 2 → ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ z) : coordPartial 0 (coordPartial 1 (fun w ↦ Φ w 1)) z =
      coordPartial 1 (coordPartial 0 (fun w ↦ Φ w 1)) z :=
  coordPartial_comm (coordProj2_contDiffAt hΦ 1) 0 1
theorem cont_metric_identity_y {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hΦ : ContDiff ℝ 2 Φ)
    (z : Fin 2 → ℝ) : coordPartial 0 (coordPartial 1 (fun w ↦ Φ w 1)) z =
      coordPartial 1 (coordPartial 0 (fun w ↦ Φ w 1)) z :=
  cont_metric_identity_y_at hΦ.contDiffAt

private lemma coordPartial_sub {a b : (Fin 2 → ℝ) → ℝ} {z : Fin 2 → ℝ}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (i : Fin 2) :
    coordPartial i (fun w ↦ a w - b w) z = coordPartial i a z - coordPartial i b z :=
  congrArg (· (Pi.single i 1)) (fderiv_sub ha hb)
private lemma coordPartial_neg_add {a b : (Fin 2 → ℝ) → ℝ} {z : Fin 2 → ℝ}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (i : Fin 2) :
    coordPartial i (fun w ↦ -(a w) + b w) z = -coordPartial i a z + coordPartial i b z := by
  rw [coordPartial_apply]; change fderiv ℝ (-a + b) z _ = _
  rw [fderiv_add ha.neg hb, fderiv_neg]; rfl
private lemma coordPartial_mul_add {a b : (Fin 2 → ℝ) → ℝ} {z : Fin 2 → ℝ}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (i : Fin 2) :
    coordPartial i (fun w ↦ a w * b w) z = coordPartial i a z * b z + a z * coordPartial i b z := by
  rw [coordPartial_apply]; change fderiv ℝ (a * b) z (Pi.single i 1) = _
  rw [fderiv_mul ha hb, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← coordPartial_apply, ← coordPartial_apply]; ring
private lemma coordPartial_comp_vec2 {F : (Fin 2 → ℝ) → ℝ} {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {z : Fin 2 → ℝ} (hF : DifferentiableAt ℝ F (Φ z)) (hΦ : DifferentiableAt ℝ Φ z) (i : Fin 2) :
    coordPartial i (fun w ↦ F (Φ w)) z =
      coordPartial 0 F (Φ z) * coordPartial i (fun w ↦ Φ w 0) z +
        coordPartial 1 F (Φ z) * coordPartial i (fun w ↦ Φ w 1) z := by
  have hproj : ∀ k : Fin 2, coordPartial i (fun w ↦ Φ w k) z = fderiv ℝ Φ z (Pi.single i 1) k :=
    fun k ↦ congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).hasFDerivAt.comp
        z hΦ.hasFDerivAt).fderiv
  rw [coordPartial_apply]; change fderiv ℝ (F ∘ Φ) z (Pi.single i 1) = _
  rw [(hF.hasFDerivAt.comp z hΦ.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    show fderiv ℝ Φ z (Pi.single i 1) = fderiv ℝ Φ z (Pi.single i 1) 0 • Pi.single 0 1 +
      fderiv ℝ Φ z (Pi.single i 1) 1 • Pi.single 1 1 by ext k; fin_cases k <;> simp,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hproj 0, ← hproj 1]
  simp only [coordPartial_apply]; ring

/-- Exact mapped Euler divergence identity on the reference domain. -/
theorem mapped_euler_operator_eq {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {z : Fin 2 → ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ z) {f g : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {U_phys : (Fin 2 → ℝ) → ℝ → (Fin 4 → ℝ)} {t : ℝ}
    (hU : DifferentiableAt ℝ (fun x ↦ U_phys x t) (Φ z))
    (hf : DifferentiableAt ℝ f (U_phys (Φ z) t))
    (hg : DifferentiableAt ℝ g (U_phys (Φ z) t)) (k : Fin 4) :
    let xξ := coordPartial 0 (fun w ↦ Φ w 0); let xη := coordPartial 1 (fun w ↦ Φ w 0)
    let yξ := coordPartial 0 (fun w ↦ Φ w 1); let yη := coordPartial 1 (fun w ↦ Φ w 1)
    let J := coordDet2D (xξ z) (xη z) (yξ z) (yη z)
    J * deriv (fun τ ↦ U_phys (Φ z) τ k) t +
      coordPartial 0 (fun w ↦ contravariantFluxX f g (yη w) (xη w) (U_phys (Φ w) t) k) z +
      coordPartial 1 (fun w ↦ contravariantFluxY f g (yξ w) (xξ w) (U_phys (Φ w) t) k) z =
      J * (deriv (fun τ ↦ U_phys (Φ z) τ k) t +
        coordPartial 0 (fun x ↦ f (U_phys x t) k) (Φ z) +
        coordPartial 1 (fun y ↦ g (U_phys y t) k) (Φ z)) := by
  dsimp only
  let x0 w := Φ w 0; let y0 w := Φ w 1
  let Fk x := f (U_phys x t) k; let Gk x := g (U_phys x t) k
  have hΦd := hΦ.differentiableAt (by norm_num)
  have hpk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).differentiable
  have hFk : DifferentiableAt ℝ Fk (Φ z) := (hpk _).comp (Φ z) (hf.comp (Φ z) hU)
  have hGk : DifferentiableAt ℝ Gk (Φ z) := (hpk _).comp (Φ z) (hg.comp (Φ z) hU)
  have hFkΦ : DifferentiableAt ℝ (fun w ↦ Fk (Φ w)) z := hFk.comp z hΦd
  have hGkΦ : DifferentiableAt ℝ (fun w ↦ Gk (Φ w)) z := hGk.comp z hΦd
  have hd : ∀ i j : Fin 2, DifferentiableAt ℝ (coordPartial j fun w ↦ Φ w i) z := fun i j ↦
    differentiableAt_coordPartial (coordProj2_contDiffAt hΦ i) j
  have hfx : (fun w ↦ contravariantFluxX f g (coordPartial 1 y0 w) (coordPartial 1 x0 w)
      (U_phys (Φ w) t) k) =
      fun w ↦ coordPartial 1 y0 w * Fk (Φ w) - coordPartial 1 x0 w * Gk (Φ w) :=
    funext fun w ↦ by simp [contravariantFluxX_apply, Fk, Gk]
  have hgy : (fun w ↦ contravariantFluxY f g (coordPartial 0 y0 w) (coordPartial 0 x0 w)
      (U_phys (Φ w) t) k) =
      fun w ↦ -(coordPartial 0 y0 w * Fk (Φ w)) + coordPartial 0 x0 w * Gk (Φ w) :=
    funext fun w ↦ by simp [contravariantFluxY_apply, Fk, Gk]
  rw [hfx, hgy, coordPartial_sub ((hd 1 1).fun_mul hFkΦ) ((hd 0 1).fun_mul hGkΦ) 0,
    coordPartial_neg_add ((hd 1 0).fun_mul hFkΦ) ((hd 0 0).fun_mul hGkΦ) 1,
    coordPartial_mul_add (hd 1 1) hFkΦ 0, coordPartial_mul_add (hd 0 1) hGkΦ 0,
    coordPartial_mul_add (hd 1 0) hFkΦ 1, coordPartial_mul_add (hd 0 0) hGkΦ 1,
    coordPartial_comp_vec2 hFk hΦd 0, coordPartial_comp_vec2 hGk hΦd 0,
    coordPartial_comp_vec2 hFk hΦd 1, coordPartial_comp_vec2 hGk hΦd 1, coordDet2D_apply]
  linear_combination Fk (Φ z) * cont_metric_identity_y_at hΦ -
    Gk (Φ z) * cont_metric_identity_x_at hΦ

/-- Continuous mapped Euler PDE equivalence (`\eqref{eq_curve_coord}`). -/
theorem mapped_euler_pde_eq {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {z : Fin 2 → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) {f g : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {U_phys : (Fin 2 → ℝ) → ℝ → (Fin 4 → ℝ)} {t : ℝ}
    (hU : DifferentiableAt ℝ (fun x ↦ U_phys x t) (Φ z))
    (hf : DifferentiableAt ℝ f (U_phys (Φ z) t))
    (hg : DifferentiableAt ℝ g (U_phys (Φ z) t)) (k : Fin 4)
    (hPDE : deriv (fun τ ↦ U_phys (Φ z) τ k) t +
      coordPartial 0 (fun x ↦ f (U_phys x t) k) (Φ z) +
      coordPartial 1 (fun y ↦ g (U_phys y t) k) (Φ z) = 0) :
    let xξ := coordPartial 0 (fun w ↦ Φ w 0); let xη := coordPartial 1 (fun w ↦ Φ w 0)
    let yξ := coordPartial 0 (fun w ↦ Φ w 1); let yη := coordPartial 1 (fun w ↦ Φ w 1)
    coordDet2D (xξ z) (xη z) (yξ z) (yη z) * deriv (fun τ ↦ U_phys (Φ z) τ k) t +
      coordPartial 0 (fun w ↦ contravariantFluxX f g (yη w) (xη w) (U_phys (Φ w) t) k) z +
      coordPartial 1 (fun w ↦ contravariantFluxY f g (yξ w) (xξ w) (U_phys (Φ w) t) k) z = 0 := by
  dsimp only; rw [mapped_euler_operator_eq hΦ.contDiffAt hU hf hg k, hPDE, mul_zero]

/-- Specialization of `mapped_euler_pde_eq` to the 2D ideal-gas Euler fluxes. -/
theorem mapped_euler_pde_idealGas {γ : ℝ} (hγ : 1 < γ) {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {z : Fin 2 → ℝ} (hΦ : ContDiff ℝ 2 Φ) {U_phys : (Fin 2 → ℝ) → ℝ → (Fin 4 → ℝ)} {t : ℝ}
    (hU : DifferentiableAt ℝ (fun x ↦ U_phys x t) (Φ z))
    (hAdm : U_phys (Φ z) t ∈ eulerAdmissible2D) (k : Fin 4)
    (hPDE : deriv (fun τ ↦ U_phys (Φ z) τ k) t +
      coordPartial 0 (fun x ↦ eulerFlux2DX γ (U_phys x t) k) (Φ z) +
      coordPartial 1 (fun y ↦ eulerFlux2DY γ (U_phys y t) k) (Φ z) = 0) :
    let xξ := coordPartial 0 (fun w ↦ Φ w 0); let xη := coordPartial 1 (fun w ↦ Φ w 0)
    let yξ := coordPartial 0 (fun w ↦ Φ w 1); let yη := coordPartial 1 (fun w ↦ Φ w 1)
    coordDet2D (xξ z) (xη z) (yξ z) (yη z) * deriv (fun τ ↦ U_phys (Φ z) τ k) t +
      coordPartial 0 (fun w ↦ contravariantFluxX (eulerFlux2DX γ) (eulerFlux2DY γ)
        (yη w) (xη w) (U_phys (Φ w) t) k) z +
      coordPartial 1 (fun w ↦ contravariantFluxY (eulerFlux2DX γ) (eulerFlux2DY γ)
        (yξ w) (xξ w) (U_phys (Φ w) t) k) z = 0 := by
  obtain ⟨_, hfx, _⟩ := hasFDerivAt_eulerEntropyFlux2DX hγ hAdm
  obtain ⟨_, hgy, _⟩ := hasFDerivAt_eulerEntropyFlux2DY hγ hAdm
  exact mapped_euler_pde_eq hΦ hU hfx.differentiableAt hgy.differentiableAt k hPDE

/-! ### 3. Nanson Push-Forward Identity and Erratum 2 Disproof (`\eqref{eq_map}`) -/

/-- Literal Jacobian matrix $\mathcal{G}^e = (D\Phi)^T$ printed in `main_V2.tex`. -/
def paperJacobianMatrixG (xξ xη yξ yη : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![xξ, yξ], ![xη, yη]]
theorem paperJacobianMatrixG_def :
    paperJacobianMatrixG = fun xξ xη yξ yη ↦ ![![xξ, yξ], ![xη, yη]] := by rfl
@[simp, grind =] theorem paperJacobianMatrixG_apply (xξ xη yξ yη : ℝ) :
    paperJacobianMatrixG xξ xη yξ yη = ![![xξ, yξ], ![xη, yη]] := by rfl
theorem paperJacobianMatrixG_eq_transpose (xξ xη yξ yη : ℝ) :
    paperJacobianMatrixG xξ xη yξ yη = (coordJacobian2D xξ xη yξ yη)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem det_paperJacobianMatrixG (xξ xη yξ yη : ℝ) :
    (paperJacobianMatrixG xξ xη yξ yη).det = coordDet2D xξ xη yξ yη := by
  rw [paperJacobianMatrixG_eq_transpose, Matrix.det_transpose, det_coordJacobian2D]
/-- True Nanson-scaled outward normal $\mathcal{J} (D\Phi)^{-T} \hat{\mathbf{n}}$. -/
def nansonNormal2D (xξ xη yξ yη : ℝ) (nHat : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![![yη, -yξ], ![-xη, xξ]] *ᵥ nHat
theorem nansonNormal2D_def :
    nansonNormal2D = fun xξ xη yξ yη nHat ↦ ![![yη, -yξ], ![-xη, xξ]] *ᵥ nHat := by rfl
@[simp, grind =] theorem nansonNormal2D_apply (xξ xη yξ yη : ℝ) (nHat : Fin 2 → ℝ) :
    nansonNormal2D xξ xη yξ yη nHat = ![![yη, -yξ], ![-xη, xξ]] *ᵥ nHat := by rfl

private lemma inv_coordJacobian2D_eq (xξ xη yξ yη : ℝ) :
    (coordJacobian2D xξ xη yξ yη)⁻¹ = (coordDet2D xξ xη yξ yη)⁻¹ • !![yη, -xη; -yξ, xξ] := by
  rw [Matrix.inv_def, det_coordJacobian2D, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem nansonNormal2D_eq_inv_transpose {xξ xη yξ yη : ℝ} (hdet : coordDet2D xξ xη yξ yη ≠ 0)
    (nHat : Fin 2 → ℝ) : nansonNormal2D xξ xη yξ yη nHat =
      coordDet2D xξ xη yξ yη • (((coordJacobian2D xξ xη yξ yη)⁻¹)ᵀ *ᵥ nHat) := by
  rw [inv_coordJacobian2D_eq, Matrix.transpose_smul, Matrix.smul_mulVec, smul_smul,
    mul_inv_cancel₀ hdet, one_smul, nansonNormal2D_apply]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem nansonNormal2D_eq_paperG_inv {xξ xη yξ yη : ℝ} (hdet : coordDet2D xξ xη yξ yη ≠ 0)
    (nHat : Fin 2 → ℝ) : nansonNormal2D xξ xη yξ yη nHat =
      coordDet2D xξ xη yξ yη • ((paperJacobianMatrixG xξ xη yξ yη)⁻¹ *ᵥ nHat) := by
  rw [paperJacobianMatrixG_eq_transpose, ← Matrix.transpose_nonsing_inv,
    ← nansonNormal2D_eq_inv_transpose hdet nHat]

/-- Scalar contravariant numerical $\xi$-flux $\tilde{f}_k^* = y_\eta f_k^* - x_\eta g_k^*$. -/
def contravariantNumFluxX (fkStar gkStar yη xη : ℝ) : ℝ := yη * fkStar - xη * gkStar
theorem contravariantNumFluxX_def :
    contravariantNumFluxX = fun fkStar gkStar yη xη ↦ yη * fkStar - xη * gkStar := by rfl
@[simp, grind =] theorem contravariantNumFluxX_apply (fkStar gkStar yη xη : ℝ) :
    contravariantNumFluxX fkStar gkStar yη xη = yη * fkStar - xη * gkStar := by rfl
/-- Scalar contravariant numerical $\eta$-flux $\tilde{g}_k^* = -y_\xi f_k^* + x_\xi g_k^*$. -/
def contravariantNumFluxY (fkStar gkStar yξ xξ : ℝ) : ℝ := -yξ * fkStar + xξ * gkStar
theorem contravariantNumFluxY_def :
    contravariantNumFluxY = fun fkStar gkStar yξ xξ ↦ -yξ * fkStar + xξ * gkStar := by rfl
@[simp, grind =] theorem contravariantNumFluxY_apply (fkStar gkStar yξ xξ : ℝ) :
    contravariantNumFluxY fkStar gkStar yξ xξ = -yξ * fkStar + xξ * gkStar := by rfl
/-- Repaired boundary push-forward identity `\eqref{eq_map}`. -/
theorem pushforward_nanson_eq (fkStar gkStar xξ xη yξ yη : ℝ) (nHat : Fin 2 → ℝ) :
    ![fkStar, gkStar] ⬝ᵥ nansonNormal2D xξ xη yξ yη nHat =
      ![contravariantNumFluxX fkStar gkStar yη xη,
        contravariantNumFluxY fkStar gkStar yξ xξ] ⬝ᵥ nHat := by
  simp only [nansonNormal2D_apply, contravariantNumFluxX_apply, contravariantNumFluxY_apply,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Literal boundary push-forward printed in `main_V2.tex` `\eqref{eq_map}`, using
$(\mathcal{G}^e)^{-T}$ instead of $(\mathcal{G}^e)^{-1} = (D\Phi)^{-T}$. -/
def printedPushforward2D (fkStar gkStar xξ xη yξ yη : ℝ) (nHat : Fin 2 → ℝ) : ℝ :=
  ![fkStar, gkStar] ⬝ᵥ
    (coordDet2D xξ xη yξ yη • (((paperJacobianMatrixG xξ xη yξ yη)⁻¹)ᵀ *ᵥ nHat))
theorem printedPushforward2D_def :
    printedPushforward2D = fun fkStar gkStar xξ xη yξ yη nHat ↦ ![fkStar, gkStar] ⬝ᵥ
      (coordDet2D xξ xη yξ yη • (((paperJacobianMatrixG xξ xη yξ yη)⁻¹)ᵀ *ᵥ nHat)) := by rfl
@[simp, grind =] theorem printedPushforward2D_apply (fkStar gkStar xξ xη yξ yη : ℝ)
    (nHat : Fin 2 → ℝ) : printedPushforward2D fkStar gkStar xξ xη yξ yη nHat = ![fkStar, gkStar] ⬝ᵥ
      (coordDet2D xξ xη yξ yη • (((paperJacobianMatrixG xξ xη yξ yη)⁻¹)ᵀ *ᵥ nHat)) := by rfl
theorem printedPushforward2D_eq_of_det_ne_zero {fkStar gkStar xξ xη yξ yη : ℝ}
    (hdet : coordDet2D xξ xη yξ yη ≠ 0) (nHat : Fin 2 → ℝ) :
    printedPushforward2D fkStar gkStar xξ xη yξ yη nHat =
      (yη * fkStar - yξ * gkStar) * nHat 0 + (-xη * fkStar + xξ * gkStar) * nHat 1 := by
  rw [printedPushforward2D_apply, paperJacobianMatrixG_eq_transpose,
    ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, inv_coordJacobian2D_eq,
    Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hdet, one_smul]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply]; ring

/-- **Source Erratum 2 Disproof**: when $\mathcal{J} \ne 0$, $x_\eta \ne y_\xi$, $g_k^* \ne 0$,
`printedPushforward2D` differs from the contravariant flux on $\hat{\mathbf{n}} = (1, 0)^T$. -/
theorem erratum2_eq_map_ne {fkStar gkStar xξ xη yξ yη : ℝ}
    (hdet : coordDet2D xξ xη yξ yη ≠ 0) (hxy : xη ≠ yξ) (hg : gkStar ≠ 0) :
    printedPushforward2D fkStar gkStar xξ xη yξ yη ![1, 0] ≠
      ![contravariantNumFluxX fkStar gkStar yη xη,
        contravariantNumFluxY fkStar gkStar yξ xξ] ⬝ᵥ ![1, 0] := by
  rw [printedPushforward2D_eq_of_det_ne_zero hdet]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    contravariantNumFluxX_apply, contravariantNumFluxY_apply, mul_one, mul_zero, add_zero]
  intro heq; exact hxy (mul_right_cancel₀ hg (by linarith))

/-- Explicit non-degenerate curved-bilinear witness for Erratum 2 at $(\xi, \eta) = (1, 0)$. -/
theorem erratum2_witness_curvedBilinear :
    let z : Fin 2 → ℝ := ![1, 0]
    let xξ := coordPartial 0 (fun w ↦ curvedBilinearX (w 0) (w 1)) z
    let xη := coordPartial 1 (fun w ↦ curvedBilinearX (w 0) (w 1)) z
    let yξ := coordPartial 0 (fun w ↦ curvedBilinearY (w 0) (w 1)) z
    let yη := coordPartial 1 (fun w ↦ curvedBilinearY (w 0) (w 1)) z
    0 < coordDet2D xξ xη yξ yη ∧
      printedPushforward2D 1 1 xξ xη yξ yη ![1, 0] ≠
        ![contravariantNumFluxX 1 1 yη xη, contravariantNumFluxY 1 1 yξ xξ] ⬝ᵥ ![1, 0] := by
  intro z xξ xη yξ yη
  have hDiffX : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ curvedBilinearX (w 0) (w 1)) ![1, 0] := by
    simp only [curvedBilinearX_apply]; fun_prop
  have hDiffY : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ curvedBilinearY (w 0) (w 1)) ![1, 0] := by
    simp only [curvedBilinearY_apply]; fun_prop
  have hxξ : xξ = 1 :=
    (coordPartial_zero_eq_deriv hDiffX).trans (by simp [curvedBilinearX_apply])
  have hxη : xη = 1 / 5 :=
    (coordPartial_one_eq_deriv hDiffX).trans (by simp [curvedBilinearX_apply])
  have hyξ : yξ = 0 :=
    (coordPartial_zero_eq_deriv hDiffY).trans (by simp [curvedBilinearY_apply])
  have hyη : yη = 11 / 10 := by
    rw [show yη = deriv (fun s ↦ curvedBilinearY (![1, s] 0) (![1, s] 1)) 0 from
      coordPartial_one_eq_deriv hDiffY, show (fun s ↦ curvedBilinearY (![1, s] 0) (![1, s] 1)) =
      fun s ↦ (11 / 10 : ℝ) * s by ext s; simp [curvedBilinearY_apply]; ring]; simp
  have hdet : 0 < coordDet2D xξ xη yξ yη := by rw [coordDet2D_apply, hxξ, hxη, hyξ, hyη]; norm_num
  refine ⟨hdet, erratum2_eq_map_ne hdet.ne' ?_ one_ne_zero⟩; rw [hxη, hyξ]; norm_num

/-! ### 4. Local Lax-Friedrichs (Rusanov) Normal Flux -/

/-- Local Lax-Friedrichs wave-speed parameter $\alpha(\mathbf{U}_L, \mathbf{U}_R, \mathbf{n})$.
-/
def llfAlpha2D (γ : ℝ) (n : Fin 2 → ℝ) (UL UR : Fin 4 → ℝ) : ℝ :=
  max (|eulerVelX UL * n 0 + eulerVelY UL * n 1| + eulerSoundSpeed2D γ UL)
    (|eulerVelX UR * n 0 + eulerVelY UR * n 1| + eulerSoundSpeed2D γ UR)
theorem llfAlpha2D_def (γ : ℝ) (n : Fin 2 → ℝ) : llfAlpha2D γ n = fun UL UR ↦
    max (|eulerVelX UL * n 0 + eulerVelY UL * n 1| + eulerSoundSpeed2D γ UL)
      (|eulerVelX UR * n 0 + eulerVelY UR * n 1| + eulerSoundSpeed2D γ UR) := by rfl
@[simp, grind =] theorem llfAlpha2D_apply (γ : ℝ) (n : Fin 2 → ℝ) (UL UR : Fin 4 → ℝ) :
    llfAlpha2D γ n UL UR = max (|eulerVelX UL * n 0 + eulerVelY UL * n 1| + eulerSoundSpeed2D γ UL)
      (|eulerVelX UR * n 0 + eulerVelY UR * n 1| + eulerSoundSpeed2D γ UR) := by rfl
/-- Local Lax-Friedrichs (Rusanov) normal numerical flux `\eqref{eq:llf_normal_flux}`. -/
def llfNormalFlux2D (γ : ℝ) (n : Fin 2 → ℝ) (UL UR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (1 / 2 : ℝ) • ((n 0 • eulerFlux2DX γ UL + n 1 • eulerFlux2DY γ UL) +
    (n 0 • eulerFlux2DX γ UR + n 1 • eulerFlux2DY γ UR)) -
    ((1 / 2) * llfAlpha2D γ n UL UR) • (UR - UL)
theorem llfNormalFlux2D_def (γ : ℝ) (n : Fin 2 → ℝ) : llfNormalFlux2D γ n = fun UL UR ↦
    (1 / 2 : ℝ) • ((n 0 • eulerFlux2DX γ UL + n 1 • eulerFlux2DY γ UL) +
      (n 0 • eulerFlux2DX γ UR + n 1 • eulerFlux2DY γ UR)) -
      ((1 / 2) * llfAlpha2D γ n UL UR) • (UR - UL) := by rfl
@[simp, grind =] theorem llfNormalFlux2D_apply (γ : ℝ) (n : Fin 2 → ℝ) (UL UR : Fin 4 → ℝ) :
    llfNormalFlux2D γ n UL UR = (1 / 2 : ℝ) • ((n 0 • eulerFlux2DX γ UL + n 1 • eulerFlux2DY γ UL) +
      (n 0 • eulerFlux2DX γ UR + n 1 • eulerFlux2DY γ UR)) -
      ((1 / 2) * llfAlpha2D γ n UL UR) • (UR - UL) := by rfl
theorem llfAlpha2D_nonneg (γ : ℝ) (n : Fin 2 → ℝ) (UL UR : Fin 4 → ℝ) :
    0 ≤ llfAlpha2D γ n UL UR := by
  rw [llfAlpha2D_apply, eulerSoundSpeed2D_eq]
  exact le_max_of_le_left (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
theorem llfAlpha2D_pos {γ : ℝ} (hγ : 1 < γ) (n : Fin 2 → ℝ) {UL UR : Fin 4 → ℝ}
    (hUL : UL ∈ eulerAdmissible2D) (_hUR : UR ∈ eulerAdmissible2D) :
    0 < llfAlpha2D γ n UL UR := by
  rw [llfAlpha2D_apply, eulerSoundSpeed2D_eq]
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (abs_nonneg _)
    (Real.sqrt_pos.mpr (eulerSoundSpeedSq2D_pos hγ hUL))) (le_max_left _ _)
theorem llfAlpha2D_swap_neg (γ : ℝ) (n : Fin 2 → ℝ) (UL UR : Fin 4 → ℝ) :
    llfAlpha2D γ (-n) UR UL = llfAlpha2D γ n UL UR := by
  simp only [llfAlpha2D_apply, Pi.neg_apply, mul_neg, ← neg_add, abs_neg]; exact max_comm _ _
theorem llfNormalFlux2D_self (γ : ℝ) (n : Fin 2 → ℝ) (U : Fin 4 → ℝ) :
    llfNormalFlux2D γ n U U = n 0 • eulerFlux2DX γ U + n 1 • eulerFlux2DY γ U := by
  rw [llfNormalFlux2D_apply, sub_self, smul_zero, sub_zero, ← two_smul ℝ, smul_smul]; norm_num
theorem llfNormalFlux2D_antisymm (γ : ℝ) (n : Fin 2 → ℝ) (UL UR : Fin 4 → ℝ) :
    llfNormalFlux2D γ (-n) UR UL = -llfNormalFlux2D γ n UL UR := by
  rw [llfNormalFlux2D_apply, llfNormalFlux2D_apply, llfAlpha2D_swap_neg]
  ext k; simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ### 5. Definition 3.1, Chandrashekar EC Flux, Contravariant EC Fluxes, and Erratum 3 -/

/-- Definition 3.1 (`def_ec_vol_flux`): $(\mathbf{f}^\#, \mathbf{g}^\#)$ is entropy conservative
on $\Omega$ if each direction satisfies consistency, symmetry, and Tadmor's jump identity. -/
def IsEulerECFlux2D (γ : ℝ) (Ω : Set (Fin 4 → ℝ))
    (fSharp gSharp : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop :=
  IsEntropyConservativeFlux Ω (eulerFlux2DX γ) (eulerEntropyFlux2DX γ) (eulerEntropyVar2D γ)
    fSharp ∧ IsEntropyConservativeFlux Ω (eulerFlux2DY γ) (eulerEntropyFlux2DY γ)
    (eulerEntropyVar2D γ) gSharp
theorem isEulerECFlux2D_def (γ : ℝ) (Ω : Set (Fin 4 → ℝ))
    (fSharp gSharp : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    IsEulerECFlux2D γ Ω fSharp gSharp =
      (IsEntropyConservativeFlux Ω (eulerFlux2DX γ) (eulerEntropyFlux2DX γ)
        (eulerEntropyVar2D γ) fSharp ∧ IsEntropyConservativeFlux Ω (eulerFlux2DY γ)
        (eulerEntropyFlux2DY γ) (eulerEntropyVar2D γ) gSharp) := by rfl
@[simp, grind =] theorem isEulerECFlux2D_iff (γ : ℝ) (Ω : Set (Fin 4 → ℝ))
    (fSharp gSharp : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    IsEulerECFlux2D γ Ω fSharp gSharp ↔
      IsEntropyConservativeFlux Ω (eulerFlux2DX γ) (eulerEntropyFlux2DX γ) (eulerEntropyVar2D γ)
        fSharp ∧ IsEntropyConservativeFlux Ω (eulerFlux2DY γ) (eulerEntropyFlux2DY γ)
        (eulerEntropyVar2D γ) gSharp := Iff.rfl

/-- Unfolded characterization of `IsEulerECFlux2D` on subsets of `eulerAdmissible2D`. -/
theorem isEulerECFlux2D_iff_potential {γ : ℝ} (hγ : 1 < γ) {Ω : Set (Fin 4 → ℝ)}
    (hΩ : Ω ⊆ eulerAdmissible2D) (fSharp gSharp : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    IsEulerECFlux2D γ Ω fSharp gSharp ↔
      (IsConsistentFlux Ω (eulerFlux2DX γ) fSharp ∧ IsSymmetricFlux Ω fSharp ∧
        ∀ UL ∈ Ω, ∀ UR ∈ Ω, (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ fSharp UL UR =
          eulerEntropyPotential2DX UR - eulerEntropyPotential2DX UL) ∧
      (IsConsistentFlux Ω (eulerFlux2DY γ) gSharp ∧ IsSymmetricFlux Ω gSharp ∧
        ∀ UL ∈ Ω, ∀ UR ∈ Ω, (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ gSharp UL UR =
          eulerEntropyPotential2DY UR - eulerEntropyPotential2DY UL) := by
  have hp : ∀ U ∈ Ω, fluxPotential (eulerFlux2DX γ) (eulerEntropyFlux2DX γ) (eulerEntropyVar2D γ)
      U = eulerEntropyPotential2DX U ∧ fluxPotential (eulerFlux2DY γ) (eulerEntropyFlux2DY γ)
      (eulerEntropyVar2D γ) U = eulerEntropyPotential2DY U := fun U hU ↦
    ⟨fluxPotential_euler2DX_eq hγ.ne' (eulerAdmissible2D_density_pos (hΩ hU)).ne'
      (eulerAdmissible2D_pressure_pos hγ (hΩ hU)).ne', fluxPotential_euler2DY_eq hγ.ne'
      (eulerAdmissible2D_density_pos (hΩ hU)).ne' (eulerAdmissible2D_pressure_pos hγ (hΩ hU)).ne'⟩
  rw [isEulerECFlux2D_iff, isEntropyConservativeFlux_iff, isEntropyConservativeFlux_iff]
  constructor <;> rintro ⟨⟨hfc, hfs, hfe⟩, ⟨hgc, hgs, hge⟩⟩ <;>
    refine ⟨⟨hfc, hfs, fun UL hUL UR hUR ↦ ?_⟩, ⟨hgc, hgs, fun UL hUL UR hUR ↦ ?_⟩⟩
  · have h := hfe UR hUR UL hUL; rwa [hfs UR hUR UL hUL, (hp UR hUR).1, (hp UL hUL).1] at h
  · have h := hge UR hUR UL hUL; rwa [hgs UR hUR UL hUL, (hp UR hUR).2, (hp UL hUL).2] at h
  · have h := hfe UR hUR UL hUL; rw [hfs UR hUR UL hUL] at h; rwa [(hp UL hUL).1, (hp UR hUR).1]
  · have h := hge UR hUR UL hUL; rw [hgs UR hUR UL hUL] at h; rwa [(hp UL hUL).2, (hp UR hUR).2]

/-- Symmetric arithmetic average $\{\!\{a\}\!\} = \frac{1}{2}(a + b)$. -/
def metricAvg (a b : ℝ) : ℝ := (1 / 2 : ℝ) * (a + b)
theorem metricAvg_def : metricAvg = fun a b ↦ (1 / 2 : ℝ) * (a + b) := by rfl
@[simp, grind =] theorem metricAvg_apply (a b : ℝ) : metricAvg a b = (1 / 2 : ℝ) * (a + b) := by rfl
theorem metricAvg_comm (a b : ℝ) : metricAvg a b = metricAvg b a := by simp [add_comm]
theorem metricAvg_self (a : ℝ) : metricAvg a a = a := by simp; ring
/-- Chandrashekar entropy-conservative 2D $x$-flux $\mathbf{f}^\#$. -/
def chandrashekarFlux2DX (γ : ℝ) (UL UR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  chandrashekarEulerFluxFin γ 0 UL UR
theorem chandrashekarFlux2DX_def (γ : ℝ) :
    chandrashekarFlux2DX γ = fun UL UR ↦ chandrashekarEulerFluxFin γ 0 UL UR := by rfl
@[simp, grind =] theorem chandrashekarFlux2DX_apply (γ : ℝ) (UL UR : Fin 4 → ℝ) :
    chandrashekarFlux2DX γ UL UR = chandrashekarEulerFluxFin γ 0 UL UR := by rfl
/-- Chandrashekar entropy-conservative 2D $y$-flux $\mathbf{g}^\#$. -/
def chandrashekarFlux2DY (γ : ℝ) (UL UR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  chandrashekarEulerFluxFin γ 1 UL UR
theorem chandrashekarFlux2DY_def (γ : ℝ) :
    chandrashekarFlux2DY γ = fun UL UR ↦ chandrashekarEulerFluxFin γ 1 UL UR := by rfl
@[simp, grind =] theorem chandrashekarFlux2DY_apply (γ : ℝ) (UL UR : Fin 4 → ℝ) :
    chandrashekarFlux2DY γ UL UR = chandrashekarEulerFluxFin γ 1 UL UR := by rfl
theorem chandrashekarFlux2DX_comm (γ : ℝ) (UL UR : Fin 4 → ℝ) :
    chandrashekarFlux2DX γ UL UR = chandrashekarFlux2DX γ UR UL := by
  simp only [chandrashekarFlux2DX_apply, chandrashekarEulerFluxFin_apply]
  rw [chandrashekarEulerFlux_comm]
theorem chandrashekarFlux2DY_comm (γ : ℝ) (UL UR : Fin 4 → ℝ) :
    chandrashekarFlux2DY γ UL UR = chandrashekarFlux2DY γ UR UL := by
  simp only [chandrashekarFlux2DY_apply, chandrashekarEulerFluxFin_apply]
  rw [chandrashekarEulerFlux_comm]

private lemma finToCons_norm_vel_sq (U : Fin 4 → ℝ) :
    ‖CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) U)‖ ^ 2 =
      eulerVelX U ^ 2 + eulerVelY U ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, eulerVelX_def, eulerVelY_def]; ring
private lemma finToCons_chandrashekarBeta (γ : ℝ) (U : Fin 4 → ℝ) :
    chandrashekarBeta γ (CompressibleEuler.finToCons (d := 2) U) = eulerBeta2D γ U := by
  rw [chandrashekarBeta_def, eulerBeta2D_eq, CompressibleEuler.finToCons_fst, eulerPressure2D_def]
private lemma consToFin_eq_vec (W : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    CompressibleEuler.consToFin (d := 2) W = ![W.1, W.2.1 0, W.2.1 1, W.2.2] := by
  ext k; fin_cases k <;> [exact CompressibleEuler.consToFin_zero_idx W;
    exact CompressibleEuler.consToFin_momentum_idx W 0;
    exact CompressibleEuler.consToFin_momentum_idx W 1;
    exact CompressibleEuler.consToFin_last_idx W]

private lemma chandrashekarEulerFluxFin_eq (γ : ℝ) (j : Fin 2) {UL UR : Fin 4 → ℝ}
    (hρL : 0 < UL 0) (hρR : 0 < UR 0) :
    let u := metricAvg (eulerVelX UL) (eulerVelX UR)
    let v := metricAvg (eulerVelY UL) (eulerVelY UR)
    let m1 := Real.logarithmicMean (UL 0) (UR 0) * (if j = 0 then u else v)
    let pHat := (UL 0 + UR 0) / (2 * (eulerBeta2D γ UL + eulerBeta2D γ UR))
    chandrashekarEulerFluxFin γ j UL UR = ![m1, m1 * u + (if j = 0 then pHat else 0),
      m1 * v + (if j = 1 then pHat else 0),
      m1 * (1 / (2 * Real.logarithmicMean (eulerBeta2D γ UL) (eulerBeta2D γ UR) * (γ - 1)) -
        (1 / 2) * (metricAvg (eulerVelX UL ^ 2) (eulerVelX UR ^ 2) +
          metricAvg (eulerVelY UL ^ 2) (eulerVelY UR ^ 2)) +
        pHat / Real.logarithmicMean (UL 0) (UR 0) + u ^ 2 + v ^ 2)] := by
  dsimp only
  let uL := CompressibleEuler.finToCons (d := 2) UL
  let uR := CompressibleEuler.finToCons (d := 2) UR
  have hρlog_ne := (Real.logarithmicMean_pos hρL hρR).ne'
  have hp : chandrashekarPressureAvg γ uL uR =
      (UL 0 + UR 0) / (2 * (eulerBeta2D γ UL + eulerBeta2D γ UR)) := by
    rw [chandrashekarPressureAvg_def, CompressibleEuler.finToCons_fst,
      CompressibleEuler.finToCons_fst, finToCons_chandrashekarBeta, finToCons_chandrashekarBeta]
  have hm1 : (chandrashekarEulerFlux γ j uL uR).1 = Real.logarithmicMean (UL 0) (UR 0) *
      (if j = 0 then metricAvg (eulerVelX UL) (eulerVelX UR)
        else metricAvg (eulerVelY UL) (eulerVelY UR)) := by
    rw [chandrashekarEulerFlux_fst, CompressibleEuler.finToCons_fst,
      CompressibleEuler.finToCons_fst]; fin_cases j <;> simp [uL, uR, metricAvg_apply]
  have hm : ∀ k : Fin 2, (chandrashekarEulerFlux γ j uL uR).2.1 k =
      (chandrashekarEulerFlux γ j uL uR).1 * (if k = 0 then metricAvg (eulerVelX UL) (eulerVelX UR)
        else metricAvg (eulerVelY UL) (eulerVelY UR)) +
        if j = k then (UL 0 + UR 0) / (2 * (eulerBeta2D γ UL + eulerBeta2D γ UR)) else 0 := by
    intro k; rw [chandrashekarEulerFlux_momentum, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hp]
    change _ + _ * EuclideanSpace.single j (1 : ℝ) k = _
    fin_cases j <;> fin_cases k <;> simp [uL, uR, eulerVelX_def, eulerVelY_def, metricAvg_apply]
  have hinner : inner ℝ ((2⁻¹ : ℝ) •
      (CompressibleEuler.velocityOfCons uL + CompressibleEuler.velocityOfCons uR))
      (chandrashekarEulerFlux γ j uL uR).2.1 =
      metricAvg (eulerVelX UL) (eulerVelX UR) * (chandrashekarEulerFlux γ j uL uR).2.1 0 +
      metricAvg (eulerVelY UL) (eulerVelY UR) * (chandrashekarEulerFlux γ j uL uR).2.1 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [uL, uR, eulerVelX_def, eulerVelY_def]; ring
  rw [chandrashekarEulerFluxFin_apply, consToFin_eq_vec, hm 0, hm 1, chandrashekarEulerFlux_energy,
    hinner, hm 0, hm 1, hm1, finToCons_chandrashekarBeta, finToCons_chandrashekarBeta,
    finToCons_norm_vel_sq, finToCons_norm_vel_sq, metricAvg_apply, metricAvg_apply]
  fin_cases j <;> simp <;> field_simp [hρlog_ne] <;> ring

/-- Explicit component formula for `chandrashekarFlux2DX` matching Chandrashekar (2013). -/
theorem chandrashekarFlux2DX_eq (γ : ℝ) {UL UR : Fin 4 → ℝ} (hρL : 0 < UL 0) (hρR : 0 < UR 0) :
    let uAvg := metricAvg (eulerVelX UL) (eulerVelX UR)
    let vAvg := metricAvg (eulerVelY UL) (eulerVelY UR)
    let f1 := Real.logarithmicMean (UL 0) (UR 0) * uAvg
    let pHat := (UL 0 + UR 0) / (2 * (eulerBeta2D γ UL + eulerBeta2D γ UR))
    let hHat := 1 / (2 * Real.logarithmicMean (eulerBeta2D γ UL) (eulerBeta2D γ UR) * (γ - 1)) -
      (1 / 2) * (metricAvg (eulerVelX UL ^ 2) (eulerVelX UR ^ 2) +
        metricAvg (eulerVelY UL ^ 2) (eulerVelY UR ^ 2)) +
      pHat / Real.logarithmicMean (UL 0) (UR 0) + uAvg ^ 2 + vAvg ^ 2
    chandrashekarFlux2DX γ UL UR = ![f1, f1 * uAvg + pHat, f1 * vAvg, f1 * hHat] := by
  dsimp only; simpa only [chandrashekarFlux2DX_apply, ↓reduceIte, Fin.isValue,
    Fin.zero_eq_one_iff, Nat.reduceEqDiff, add_zero] using chandrashekarEulerFluxFin_eq γ 0 hρL hρR

/-- Explicit component formula for `chandrashekarFlux2DY` matching Chandrashekar (2013). -/
theorem chandrashekarFlux2DY_eq (γ : ℝ) {UL UR : Fin 4 → ℝ} (hρL : 0 < UL 0) (hρR : 0 < UR 0) :
    let uAvg := metricAvg (eulerVelX UL) (eulerVelX UR)
    let vAvg := metricAvg (eulerVelY UL) (eulerVelY UR)
    let g1 := Real.logarithmicMean (UL 0) (UR 0) * vAvg
    let pHat := (UL 0 + UR 0) / (2 * (eulerBeta2D γ UL + eulerBeta2D γ UR))
    let hHat := 1 / (2 * Real.logarithmicMean (eulerBeta2D γ UL) (eulerBeta2D γ UR) * (γ - 1)) -
      (1 / 2) * (metricAvg (eulerVelX UL ^ 2) (eulerVelX UR ^ 2) +
        metricAvg (eulerVelY UL ^ 2) (eulerVelY UR ^ 2)) +
      pHat / Real.logarithmicMean (UL 0) (UR 0) + uAvg ^ 2 + vAvg ^ 2
    chandrashekarFlux2DY γ UL UR = ![g1, g1 * uAvg, g1 * vAvg + pHat, g1 * hHat] := by
  dsimp only; simpa only [chandrashekarFlux2DY_apply, ↓reduceIte, Fin.isValue,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff, add_zero] using chandrashekarEulerFluxFin_eq γ 1 hρL hρR

private lemma eulerAdmissible2D_eq_image :
    eulerAdmissible2D = CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2 := by
  ext U; rw [mem_eulerAdmissible2D_iff_finToCons, Set.mem_image]
  exact ⟨fun h ↦ ⟨_, h, CompressibleEuler.consToFin_finToCons U⟩,
    fun ⟨_, hu, h⟩ ↦ h ▸ (CompressibleEuler.finToCons_consToFin _).symm ▸ hu⟩

/-- Chandrashekar's two-point flux pair satisfies Definition 3.1 (`IsEulerECFlux2D`) on
`eulerAdmissible2D` for every $\gamma > 1$. -/
theorem isEulerECFlux2D_chandrashekar {γ : ℝ} (hγ : 1 < γ) :
    IsEulerECFlux2D γ eulerAdmissible2D (chandrashekarFlux2DX γ) (chandrashekarFlux2DY γ) := by
  rw [isEulerECFlux2D_iff, eulerAdmissible2D_eq_image]
  exact ⟨by simpa only [eulerFlux2DX_def, eulerEntropyFlux2DX_def, eulerEntropyVar2D_def,
      chandrashekarFlux2DX_def] using
      isEntropyConservativeFlux_chandrashekarEulerFluxFin (d := 2) hγ zero_lt_one zero_lt_one 0,
    by simpa only [eulerFlux2DY_def, eulerEntropyFlux2DY_def, eulerEntropyVar2D_def,
      chandrashekarFlux2DY_def] using
      isEntropyConservativeFlux_chandrashekarEulerFluxFin (d := 2) hγ zero_lt_one zero_lt_one 1⟩

theorem chandrashekarFlux2DX_self {γ : ℝ} (hγ : 1 < γ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) : chandrashekarFlux2DX γ U U = eulerFlux2DX γ U :=
  (isEulerECFlux2D_chandrashekar hγ).1.isConsistent.apply hU
theorem chandrashekarFlux2DY_self {γ : ℝ} (hγ : 1 < γ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) : chandrashekarFlux2DY γ U U = eulerFlux2DY γ U :=
  (isEulerECFlux2D_chandrashekar hγ).2.isConsistent.apply hU
theorem dotProduct_sub_entropyVar_chandrashekarFlux2DX {γ : ℝ} (hγ : 1 < γ)
    {UL UR : Fin 4 → ℝ} (hUL : UL ∈ eulerAdmissible2D) (hUR : UR ∈ eulerAdmissible2D) :
    (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ chandrashekarFlux2DX γ UL UR =
      eulerEntropyPotential2DX UR - eulerEntropyPotential2DX UL :=
  ((isEulerECFlux2D_iff_potential hγ Set.Subset.rfl _ _).mp
    (isEulerECFlux2D_chandrashekar hγ)).1.2.2 UL hUL UR hUR
theorem dotProduct_sub_entropyVar_chandrashekarFlux2DY {γ : ℝ} (hγ : 1 < γ)
    {UL UR : Fin 4 → ℝ} (hUL : UL ∈ eulerAdmissible2D) (hUR : UR ∈ eulerAdmissible2D) :
    (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ chandrashekarFlux2DY γ UL UR =
      eulerEntropyPotential2DY UR - eulerEntropyPotential2DY UL :=
  ((isEulerECFlux2D_iff_potential hγ Set.Subset.rfl _ _).mp
    (isEulerECFlux2D_chandrashekar hγ)).2.2.2 UL hUL UR hUR

/-- Metric-averaged entropy-conservative contravariant $\xi$-flux `\eqref{ec}`. -/
def ecContraFluxX (γ yηL yηR xηL xηR : ℝ) (UL UR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  metricAvg yηL yηR • chandrashekarFlux2DX γ UL UR -
    metricAvg xηL xηR • chandrashekarFlux2DY γ UL UR
theorem ecContraFluxX_def (γ yηL yηR xηL xηR : ℝ) : ecContraFluxX γ yηL yηR xηL xηR =
    fun UL UR ↦ metricAvg yηL yηR • chandrashekarFlux2DX γ UL UR -
      metricAvg xηL xηR • chandrashekarFlux2DY γ UL UR := by rfl
@[simp, grind =] theorem ecContraFluxX_apply (γ yηL yηR xηL xηR : ℝ) (UL UR : Fin 4 → ℝ) :
    ecContraFluxX γ yηL yηR xηL xηR UL UR = metricAvg yηL yηR • chandrashekarFlux2DX γ UL UR -
      metricAvg xηL xηR • chandrashekarFlux2DY γ UL UR := by rfl
/-- Metric-averaged entropy-conservative contravariant $\eta$-flux `\eqref{ec}`. -/
def ecContraFluxY (γ yξL yξR xξL xξR : ℝ) (UL UR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  -(metricAvg yξL yξR • chandrashekarFlux2DX γ UL UR) +
    metricAvg xξL xξR • chandrashekarFlux2DY γ UL UR
theorem ecContraFluxY_def (γ yξL yξR xξL xξR : ℝ) : ecContraFluxY γ yξL yξR xξL xξR =
    fun UL UR ↦ -(metricAvg yξL yξR • chandrashekarFlux2DX γ UL UR) +
      metricAvg xξL xξR • chandrashekarFlux2DY γ UL UR := by rfl
@[simp, grind =] theorem ecContraFluxY_apply (γ yξL yξR xξL xξR : ℝ) (UL UR : Fin 4 → ℝ) :
    ecContraFluxY γ yξL yξR xξL xξR UL UR = -(metricAvg yξL yξR • chandrashekarFlux2DX γ UL UR) +
      metricAvg xξL xξR • chandrashekarFlux2DY γ UL UR := by rfl
theorem ecContraFluxX_comm (γ yηL yηR xηL xηR : ℝ) (UL UR : Fin 4 → ℝ) :
    ecContraFluxX γ yηR yηL xηR xηL UR UL = ecContraFluxX γ yηL yηR xηL xηR UL UR := by
  rw [ecContraFluxX_apply, ecContraFluxX_apply, metricAvg_comm yηR yηL, metricAvg_comm xηR xηL,
    chandrashekarFlux2DX_comm, chandrashekarFlux2DY_comm]
theorem ecContraFluxY_comm (γ yξL yξR xξL xξR : ℝ) (UL UR : Fin 4 → ℝ) :
    ecContraFluxY γ yξR yξL xξR xξL UR UL = ecContraFluxY γ yξL yξR xξL xξR UL UR := by
  rw [ecContraFluxY_apply, ecContraFluxY_apply, metricAvg_comm yξR yξL, metricAvg_comm xξR xξL,
    chandrashekarFlux2DX_comm, chandrashekarFlux2DY_comm]
theorem ecContraFluxX_self {γ : ℝ} (hγ : 1 < γ) (yη xη : ℝ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) : ecContraFluxX γ yη yη xη xη U U =
      contravariantFluxX (eulerFlux2DX γ) (eulerFlux2DY γ) yη xη U := by
  rw [ecContraFluxX_apply, metricAvg_self, metricAvg_self,
    chandrashekarFlux2DX_self hγ hU, chandrashekarFlux2DY_self hγ hU, contravariantFluxX_apply]
theorem ecContraFluxY_self {γ : ℝ} (hγ : 1 < γ) (yξ xξ : ℝ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) : ecContraFluxY γ yξ yξ xξ xξ U U =
      contravariantFluxY (eulerFlux2DX γ) (eulerFlux2DY γ) yξ xξ U := by
  rw [ecContraFluxY_apply, metricAvg_self, metricAvg_self, chandrashekarFlux2DX_self hγ hU,
    chandrashekarFlux2DY_self hγ hU, contravariantFluxY_apply, neg_smul]
theorem dotProduct_sub_entropyVar_ecContraFluxX {γ : ℝ} (hγ : 1 < γ) (yηL yηR xηL xηR : ℝ)
    {UL UR : Fin 4 → ℝ} (hUL : UL ∈ eulerAdmissible2D) (hUR : UR ∈ eulerAdmissible2D) :
    (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ
        ecContraFluxX γ yηL yηR xηL xηR UL UR =
      metricAvg yηL yηR * (eulerEntropyPotential2DX UR - eulerEntropyPotential2DX UL) -
        metricAvg xηL xηR * (eulerEntropyPotential2DY UR - eulerEntropyPotential2DY UL) := by
  rw [ecContraFluxX_apply, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_sub_entropyVar_chandrashekarFlux2DX hγ hUL hUR,
    dotProduct_sub_entropyVar_chandrashekarFlux2DY hγ hUL hUR]
theorem dotProduct_sub_entropyVar_ecContraFluxY {γ : ℝ} (hγ : 1 < γ) (yξL yξR xξL xξR : ℝ)
    {UL UR : Fin 4 → ℝ} (hUL : UL ∈ eulerAdmissible2D) (hUR : UR ∈ eulerAdmissible2D) :
    (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ
        ecContraFluxY γ yξL yξR xξL xξR UL UR =
      -(metricAvg yξL yξR * (eulerEntropyPotential2DX UR - eulerEntropyPotential2DX UL)) +
        metricAvg xξL xξR * (eulerEntropyPotential2DY UR - eulerEntropyPotential2DY UL) := by
  rw [ecContraFluxY_apply, dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_sub_entropyVar_chandrashekarFlux2DX hγ hUL hUR,
    dotProduct_sub_entropyVar_chandrashekarFlux2DY hγ hUL hUR]

/-- Literal printed enthalpy in `main_V2.tex` line 1040 (`\{\!\{u\}\!\}^2 + \{\!\{v\}\!\}^2`
in place of `\{\!\{u^2\}\!\} + \{\!\{v^2\}\!\}`). -/
def printedChandrashekarEnthalpy (γ : ℝ) (UL UR : Fin 4 → ℝ) : ℝ :=
  let u := metricAvg (eulerVelX UL) (eulerVelX UR)
  let v := metricAvg (eulerVelY UL) (eulerVelY UR)
  1 / (2 * Real.logarithmicMean (eulerBeta2D γ UL) (eulerBeta2D γ UR) * (γ - 1)) - (1 / 2) *
    (u ^ 2 + v ^ 2) + ((UL 0 + UR 0) / (2 * (eulerBeta2D γ UL + eulerBeta2D γ UR))) /
    Real.logarithmicMean (UL 0) (UR 0) + u ^ 2 + v ^ 2
theorem printedChandrashekarEnthalpy_def (γ : ℝ) : printedChandrashekarEnthalpy γ = fun UL UR ↦
    let u := metricAvg (eulerVelX UL) (eulerVelX UR)
    let v := metricAvg (eulerVelY UL) (eulerVelY UR)
    1 / (2 * Real.logarithmicMean (eulerBeta2D γ UL) (eulerBeta2D γ UR) * (γ - 1)) - (1 / 2) *
      (u ^ 2 + v ^ 2) + ((UL 0 + UR 0) / (2 * (eulerBeta2D γ UL + eulerBeta2D γ UR))) /
      Real.logarithmicMean (UL 0) (UR 0) + u ^ 2 + v ^ 2 := by rfl
@[simp, grind =] theorem printedChandrashekarEnthalpy_apply (γ : ℝ) (UL UR : Fin 4 → ℝ) :
    printedChandrashekarEnthalpy γ UL UR = let u := metricAvg (eulerVelX UL) (eulerVelX UR)
      let v := metricAvg (eulerVelY UL) (eulerVelY UR)
      1 / (2 * Real.logarithmicMean (eulerBeta2D γ UL) (eulerBeta2D γ UR) * (γ - 1)) - (1 / 2) *
        (u ^ 2 + v ^ 2) + ((UL 0 + UR 0) / (2 * (eulerBeta2D γ UL + eulerBeta2D γ UR))) /
        Real.logarithmicMean (UL 0) (UR 0) + u ^ 2 + v ^ 2 := by rfl
/-- Literal printed Chandrashekar $x$-flux using `printedChandrashekarEnthalpy`. -/
def printedChandrashekarFlux2DX (γ : ℝ) (UL UR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let f1 := Real.logarithmicMean (UL 0) (UR 0) * metricAvg (eulerVelX UL) (eulerVelX UR)
  let pHat := (UL 0 + UR 0) / (2 * (eulerBeta2D γ UL + eulerBeta2D γ UR))
  ![f1, f1 * metricAvg (eulerVelX UL) (eulerVelX UR) + pHat,
    f1 * metricAvg (eulerVelY UL) (eulerVelY UR), f1 * printedChandrashekarEnthalpy γ UL UR]
theorem printedChandrashekarFlux2DX_def (γ : ℝ) : printedChandrashekarFlux2DX γ = fun UL UR ↦
    let f1 := Real.logarithmicMean (UL 0) (UR 0) * metricAvg (eulerVelX UL) (eulerVelX UR)
    let pHat := (UL 0 + UR 0) / (2 * (eulerBeta2D γ UL + eulerBeta2D γ UR))
    ![f1, f1 * metricAvg (eulerVelX UL) (eulerVelX UR) + pHat,
      f1 * metricAvg (eulerVelY UL) (eulerVelY UR),
      f1 * printedChandrashekarEnthalpy γ UL UR] := by rfl
@[simp, grind =] theorem printedChandrashekarFlux2DX_apply (γ : ℝ) (UL UR : Fin 4 → ℝ) :
    printedChandrashekarFlux2DX γ UL UR =
      let f1 := Real.logarithmicMean (UL 0) (UR 0) * metricAvg (eulerVelX UL) (eulerVelX UR)
      let pHat := (UL 0 + UR 0) / (2 * (eulerBeta2D γ UL + eulerBeta2D γ UR))
      ![f1, f1 * metricAvg (eulerVelX UL) (eulerVelX UR) + pHat,
        f1 * metricAvg (eulerVelY UL) (eulerVelY UR),
        f1 * printedChandrashekarEnthalpy γ UL UR] := by rfl

/-- Exact entropy-conservation residual of the literal printed Chandrashekar flux. -/
theorem erratum3_printedChandrashekar_residual {γ : ℝ} (hγ : 1 < γ)
    {UL UR : Fin 4 → ℝ} (hUL : UL ∈ eulerAdmissible2D) (hUR : UR ∈ eulerAdmissible2D) :
    (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ printedChandrashekarFlux2DX γ UL UR -
        (eulerEntropyPotential2DX UR - eulerEntropyPotential2DX UL) =
      -(1 / 4) * (eulerBeta2D γ UR - eulerBeta2D γ UL) *
        Real.logarithmicMean (UL 0) (UR 0) * metricAvg (eulerVelX UL) (eulerVelX UR) *
        ((eulerVelX UL - eulerVelX UR) ^ 2 + (eulerVelY UL - eulerVelY UR) ^ 2) := by
  rw [← dotProduct_sub_entropyVar_chandrashekarFlux2DX hγ hUL hUR, ← dotProduct_sub]
  have hflux : printedChandrashekarFlux2DX γ UL UR - chandrashekarFlux2DX γ UL UR =
      ![0, 0, 0, Real.logarithmicMean (UL 0) (UR 0) * metricAvg (eulerVelX UL) (eulerVelX UR) *
        ((1 / 8) * ((eulerVelX UL - eulerVelX UR) ^ 2 + (eulerVelY UL - eulerVelY UR) ^ 2))] := by
    rw [printedChandrashekarFlux2DX_apply, chandrashekarFlux2DX_eq γ
      (eulerAdmissible2D_density_pos hUL) (eulerAdmissible2D_density_pos hUR)]
    ext k; fin_cases k <;> simp [printedChandrashekarEnthalpy_apply, metricAvg_apply]; ring
  rw [hflux, eulerEntropyVar2D_eq_beta, eulerEntropyVar2D_eq_beta, dotProduct, Fin.sum_univ_four]
  simp; ring

/-- **Source Erratum 3 Disproof**: when $\beta_L \ne \beta_R$, $u_L + u_R \ne 0$, and
$(u_L, v_L) \ne (u_R, v_R)$, `printedChandrashekarFlux2DX` violates Tadmor's jump identity. -/
theorem erratum3_printedChandrashekar_ne_ec {γ : ℝ} (hγ : 1 < γ)
    {UL UR : Fin 4 → ℝ} (hUL : UL ∈ eulerAdmissible2D) (hUR : UR ∈ eulerAdmissible2D)
    (hβ : eulerBeta2D γ UL ≠ eulerBeta2D γ UR) (huSum : eulerVelX UL + eulerVelX UR ≠ 0)
    (hVel : eulerVelX UL ≠ eulerVelX UR ∨ eulerVelY UL ≠ eulerVelY UR) :
    (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ printedChandrashekarFlux2DX γ UL UR ≠
      eulerEntropyPotential2DX UR - eulerEntropyPotential2DX UL := by
  intro heq
  have hres := erratum3_printedChandrashekar_residual hγ hUL hUR; rw [heq, sub_self] at hres
  have hρne := (Real.logarithmicMean_pos (eulerAdmissible2D_density_pos hUL)
    (eulerAdmissible2D_density_pos hUR)).ne'
  have hdv : (eulerVelX UL - eulerVelX UR) ^ 2 + (eulerVelY UL - eulerVelY UR) ^ 2 ≠ 0 := fun h ↦
    hVel.elim (fun he ↦ he (by nlinarith)) (fun he ↦ he (by nlinarith))
  have hm : metricAvg (eulerVelX UL) (eulerVelX UR) ≠ 0 := by
    rw [metricAvg_apply]; exact mul_ne_zero (by norm_num) huSum
  refine absurd hres.symm (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (sub_ne_zero.mpr hβ.symm)) hρne) hm) hdv)

/-- Explicit diatomic-air witness ($\gamma = 7/5$) refuting `IsEulerECFlux2D` for
`printedChandrashekarFlux2DX`. -/
theorem erratum3_witness_air (gSharp : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    let UL : Fin 4 → ℝ := ![1, 1, 0, 3]; let UR : Fin 4 → ℝ := ![1, 2, 0, 10]
    UL ∈ eulerAdmissible2D ∧ UR ∈ eulerAdmissible2D ∧
      ¬ IsEulerECFlux2D (7 / 5) eulerAdmissible2D (printedChandrashekarFlux2DX (7 / 5)) gSharp := by
  intro UL UR
  have hUL : UL ∈ eulerAdmissible2D := by rw [mem_eulerAdmissible2D_iff]; norm_num [UL]
  have hUR : UR ∈ eulerAdmissible2D := by rw [mem_eulerAdmissible2D_iff]; norm_num [UR]
  refine ⟨hUL, hUR, fun hEC ↦ erratum3_printedChandrashekar_ne_ec (by norm_num) hUL hUR
    (by rw [eulerBeta2D_eq, eulerBeta2D_eq, eulerPressure2D_eq, eulerPressure2D_eq]
        norm_num [UL, UR])
    (by simp [UL, UR, eulerVelX_apply]; norm_num) (Or.inl (by simp [UL, UR, eulerVelX_apply]))
    (((isEulerECFlux2D_iff_potential (by norm_num) Set.Subset.rfl _ _).mp hEC).1.2.2
      UL hUL UR hUR)⟩

end Papers.arxiv_2602_16732
