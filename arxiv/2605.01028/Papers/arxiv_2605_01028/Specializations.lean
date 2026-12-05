module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Hulak, Arthur F. Ramos, Ruy J. G.
   B. de Queiroz, "Stokes' Theorem for Smooth Singular Cubes in Lean 4: True Pullback, Bridges
   to mathlib4, and Chain-Level d^2=0", arXiv:2605.01028 (v1), https://arxiv.org/abs/2605.01028v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_01028.BoxForms
public import Papers.arxiv_2605_01028.Bridge

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dimensional Specializations and 1D Validation Check

Specializes the smooth box Stokes theorem `stokes_smooth` to classical theorems of calculus
and vector analysis: the Fundamental Theorem of Calculus (`ftc_stokes`), rectangular Green's
theorem (`green_stokes` and its four-edge decomposition `green_four_edges`), divergence theorem
consistency in arbitrary dimension (`divergence_stokes`) and in dimension 3 (`gauss_3d`), and
integration by parts (`integration_by_parts_set` and `integration_by_parts`), together with a 1D
agreement check (`ftc_intervalIntegral` and `ftc_paths_agree`) against `mathlib4`'s interval
integral FTC.

Verified in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no `sorry` or custom axioms.

## Main declarations

- **1D coordinate form helpers**: `Papers.arxiv_2605_01028.bdryIntegral_fin1`,
  `Papers.arxiv_2605_01028.extDerivCoord_of_comp_proj`.
- **Fundamental Theorem of Calculus**: `Papers.arxiv_2605_01028.ftc_stokes`.
- **Rectangular Green's theorem**: `Papers.arxiv_2605_01028.green_stokes`,
  `Papers.arxiv_2605_01028.bdryIntegral_fin2`, `Papers.arxiv_2605_01028.green_four_edges`.
- **Divergence theorem and 3D Gauss**: `Papers.arxiv_2605_01028.divergence_stokes`,
  `Papers.arxiv_2605_01028.gauss_3d`.
- **Integration by parts**: `Papers.arxiv_2605_01028.integration_by_parts_set`,
  `Papers.arxiv_2605_01028.integration_by_parts`.
- **1D validation check**: `Papers.arxiv_2605_01028.ftc_intervalIntegral`,
  `Papers.arxiv_2605_01028.ftc_paths_agree`.

## Source correspondence

Covers Section 6 and Subsection 6.1,
together with the 3D Gauss specialization (`gauss_3d`), of
`main.tex` (`arXiv:2605.01028v1`):
- Corollary `\label{cor:ftc}`: `ftc_stokes`, supported by `bdryIntegral_fin1` and
  `extDerivCoord_of_comp_proj`.
- Corollary `\label{cor:green}`: `green_stokes`.
- Corollary `\label{cor:div}`: `divergence_stokes` and `gauss_3d`.
- Corollary `\label{cor:green-edges}`: `bdryIntegral_fin2` and `green_four_edges`.
- Corollary `\label{cor:ibp}`: `integration_by_parts_set` and `integration_by_parts`.
- Subsection 6.1: `ftc_intervalIntegral` and `ftc_paths_agree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01028

open MeasureTheory

/-! ### 1. 1D Helpers and Fundamental Theorem of Calculus (Section 6, Corollary `cor:ftc`) -/

private theorem setIntegral_fin0_const (u v : Fin 0 → ℝ) (c : ℝ) :
    (∫ _ in Set.Icc u v, c) = c := by
  have hIcc : Set.Icc u v = Set.univ := by
    ext x
    simp
  have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_univ]
    simp
  rw [hIcc, setIntegral_univ, integral_const, Measure.real_def, hvol]
  simp

private theorem setIntegral_fin1_Icc_eq_intervalIntegral (h : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), h (x 0)) =
      ∫ x in a..b, h x := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Set.Icc a b = Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := by
    ext x
    simp [e, MeasurableEquiv.funUnique, Pi.le_def]
  have hset :
      (∫ x in Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), h (x 0)) =
        ∫ y in Set.Icc a b, h y := by
    rw [← hpre]
    exact he.setIntegral_preimage_emb e.measurableEmbedding h (Set.Icc a b)
  rw [hset, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

open scoped ContDiff in
private theorem continuous_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (deriv f) := by
  have hfn : deriv f = fun x ↦ fderiv ℝ f x 1 := by
    ext x
    rw [fderiv_eq_smul_deriv, one_smul]
  rw [hfn]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp (hf.continuous_fderiv (by simp))

/-- Boundary integral of a coordinate $0$-form $\omega$ on $\mathbb{R}^1$ over $[a, b]$ reduces to
evaluating $\omega_0$ at the two endpoints. -/
theorem bdryIntegral_fin1 (omega : CoordNForm 0) (a b : Fin 1 → ℝ) :
    bdryIntegral omega a b = omega 0 (fun _ ↦ b 0) - omega 0 (fun _ ↦ a 0) := by
  rw [bdryIntegral_def, Fin.sum_univ_one]
  have hpt : ∀ (r : ℝ) (x : Fin 0 → ℝ), Fin.insertNth 0 r x = fun _ : Fin 1 ↦ r := by
    intro r x
    ext j
    rw [Fin.fin_one_eq_zero j, Fin.insertNth_apply_same]
  simp only [signedCoeff_apply, Fin.val_zero, pow_zero, one_mul, hpt]
  rw [setIntegral_fin0_const, setIntegral_fin0_const]

/-- Exterior derivative of the coordinate $0$-form $y \mapsto f(y_0)$ on $\mathbb{R}^1$ equals
$f'(x_0)$. -/
theorem extDerivCoord_of_comp_proj (f : ℝ → ℝ) (x : Fin 1 → ℝ) :
    extDerivCoord (fun (_ : Fin 1) (y : Fin 1 → ℝ) ↦ f (y 0)) x = deriv f (x 0) := by
  rw [extDerivCoord_eq_sum, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul]
  let p : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0
  have hfn : (fun y : Fin 1 → ℝ ↦ f (y 0)) = f ∘ p := rfl
  rw [hfn]
  by_cases hf : DifferentiableAt ℝ f (x 0)
  · have hfderiv : fderiv ℝ (f ∘ p) x = (fderiv ℝ f (x 0)).comp p :=
      (hf.hasFDerivAt.comp x p.hasFDerivAt).fderiv
    rw [hfderiv, ContinuousLinearMap.comp_apply]
    have hp1 : p (Pi.single 0 1) = 1 := by
      simp [p]
    rw [hp1, fderiv_eq_smul_deriv, one_smul]
  · have hnot : ¬ DifferentiableAt ℝ (f ∘ p) x := by
      intro hcomp
      let q : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single 0 1)
      have hqx : q (x 0) = x := by
        ext i
        rw [Fin.fin_one_eq_zero i]
        simp [q]
      rw [← hqx] at hcomp
      have hcomp2 : DifferentiableAt ℝ ((f ∘ p) ∘ q) (x 0) :=
        hcomp.comp (x 0) q.differentiableAt
      have hfq : (f ∘ p) ∘ q = f := by
        ext t
        simp [p, q]
      rw [hfq] at hcomp2
      exact hf hcomp2
    rw [fderiv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf]
    simp

open scoped ContDiff in
/-- Fundamental Theorem of Calculus obtained by applying `stokes_smooth` at $n = 0$ to the
coordinate $0$-form $y \mapsto f(y_0)$. -/
theorem ftc_stokes (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : ContDiff ℝ ∞ f) :
    (∫ x in Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), deriv f (x 0)) =
      f b - f a := by
  let omega : CoordNForm 0 := fun _ y ↦ f (y 0)
  have homega : IsSmooth omega := by
    rw [isSmooth_iff]
    intro _
    exact hf.comp (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).contDiff
  have hstokes :=
    stokes_smooth (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) (fun _ ↦ hab) omega homega
  rw [bdryIntegral_fin1] at hstokes
  have hcongr :
      (∫ x in Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), deriv f (x 0)) =
        boxIntegral (extDerivCoord omega) (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := by
    rw [boxIntegral_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (extDerivCoord_of_comp_proj f x).symm
  rw [hcongr, hstokes]

/-! ### 2. Rectangular Green's Theorem and Four-Edge Decomposition -/

private theorem extDerivCoord_fin2 (Q P : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    extDerivCoord ![Q, P] x = fderiv ℝ Q x (Pi.single 0 1) - fderiv ℝ P x (Pi.single 1 1) := by
  rw [extDerivCoord_eq_sum, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

open scoped ContDiff in
/-- Rectangular Green's theorem obtained by applying `stokes_smooth` at $n = 1$ to the coordinate
$1$-form $[Q, P]$. -/
theorem green_stokes (Q P : (Fin 2 → ℝ) → ℝ) (a b : Fin 2 → ℝ) (hle : a ≤ b)
    (hQ : ContDiff ℝ ∞ Q) (hP : ContDiff ℝ ∞ P) :
    boxIntegral (fun x ↦ fderiv ℝ Q x (Pi.single 0 1) - fderiv ℝ P x (Pi.single 1 1)) a b =
      bdryIntegral ![Q, P] a b := by
  have homega : IsSmooth ![Q, P] := by
    rw [isSmooth_iff, Fin.forall_fin_two]
    exact ⟨hQ, hP⟩
  have hcongr :
      (fun x ↦ fderiv ℝ Q x (Pi.single 0 1) - fderiv ℝ P x (Pi.single 1 1)) =
        extDerivCoord ![Q, P] := by
    ext x
    exact (extDerivCoord_fin2 Q P x).symm
  rw [hcongr]
  exact stokes_smooth a b hle ![Q, P] homega

/-- Decomposition of the boundary integral `bdryIntegral ![Q, P] a b` into four oriented 1D edge
integrals. -/
theorem bdryIntegral_fin2 (Q P : (Fin 2 → ℝ) → ℝ) (a b : Fin 2 → ℝ) (hle : a ≤ b) :
    bdryIntegral ![Q, P] a b =
      (∫ y in a 1..b 1, Q ![b 0, y]) - (∫ y in a 1..b 1, Q ![a 0, y]) -
        (∫ x in a 0..b 0, P ![x, b 1]) + (∫ x in a 0..b 0, P ![x, a 1]) := by
  rw [bdryIntegral_def, Fin.sum_univ_two]
  have hsucc0 : ∀ u : Fin 2 → ℝ, (u ∘ Fin.succAbove 0) = fun _ : Fin 1 ↦ u 1 := by
    intro u
    ext k
    rw [Fin.fin_one_eq_zero k]
    rfl
  have hsucc1 : ∀ u : Fin 2 → ℝ, (u ∘ Fin.succAbove 1) = fun _ : Fin 1 ↦ u 0 := by
    intro u
    ext k
    rw [Fin.fin_one_eq_zero k]
    rfl
  have hins0 : ∀ (r : ℝ) (x : Fin 1 → ℝ), Fin.insertNth (0 : Fin 2) r x = ![r, x 0] := by
    intro r x
    ext j
    fin_cases j <;> rfl
  have hins1 : ∀ (r : ℝ) (x : Fin 1 → ℝ), Fin.insertNth (1 : Fin 2) r x = ![x 0, r] := by
    intro r x
    ext j
    fin_cases j <;> rfl
  simp only [signedCoeff_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
    neg_one_mul, hsucc0, hsucc1, hins0, hins1, Matrix.cons_val_zero, Matrix.cons_val_one,
    integral_neg]
  rw [setIntegral_fin1_Icc_eq_intervalIntegral (fun y ↦ Q ![b 0, y]) (hle 1),
    setIntegral_fin1_Icc_eq_intervalIntegral (fun y ↦ Q ![a 0, y]) (hle 1),
    setIntegral_fin1_Icc_eq_intervalIntegral (fun x ↦ P ![x, b 1]) (hle 0),
    setIntegral_fin1_Icc_eq_intervalIntegral (fun x ↦ P ![x, a 1]) (hle 0)]
  ring

open scoped ContDiff in
/-- Rectangular Green's four-edge decomposition equating the box integral of
$\partial_x Q - \partial_y P$ with the four oriented edge integrals. -/
theorem green_four_edges (Q P : (Fin 2 → ℝ) → ℝ) (a b : Fin 2 → ℝ) (hle : a ≤ b)
    (hQ : ContDiff ℝ ∞ Q) (hP : ContDiff ℝ ∞ P) :
    boxIntegral (fun x ↦ fderiv ℝ Q x (Pi.single 0 1) - fderiv ℝ P x (Pi.single 1 1)) a b =
      (∫ y in a 1..b 1, Q ![b 0, y]) - (∫ y in a 1..b 1, Q ![a 0, y]) -
        (∫ x in a 0..b 0, P ![x, b 1]) + (∫ x in a 0..b 0, P ![x, a 1]) := by
  rw [green_stokes Q P a b hle hQ hP, bdryIntegral_fin2 Q P a b hle]

/-! ### 3. Divergence Theorem Consistency and 3D Gauss (Corollary `cor:div`) -/

open scoped ContDiff in
/-- Divergence theorem on axis-aligned boxes recovered from `stokes_smooth` via signed
coefficients $\omega_i = (-1)^i F_i$. -/
theorem divergence_stokes {n : ℕ} (F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (hF : ∀ i, ContDiff ℝ ∞ (fun x ↦ F x i)) :
    boxIntegral (fun x ↦ ∑ i : Fin (n + 1), fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1)) a b =
      ∑ i : Fin (n + 1),
        ((∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
            F (Fin.insertNth i (b i) x) i) -
          ∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
            F (Fin.insertNth i (a i) x) i) := by
  let omega : CoordNForm n := fun i x ↦ (-1 : ℝ) ^ (i : ℕ) * F x i
  have homega : IsSmooth omega := by
    rw [isSmooth_iff]
    intro i
    exact contDiff_const.mul (hF i)
  have hsgn : ∀ i x, signedCoeff omega i x = F x i := by
    intro i x
    rw [signedCoeff_apply]
    have hsq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (i : ℕ) * F x i)
          = ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) * F x i := by ring
      _ = 1 * F x i := by rw [hsq]
      _ = F x i := one_mul (F x i)
  have hext :
      (fun x ↦ ∑ i : Fin (n + 1), fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1)) =
        extDerivCoord omega := by
    ext x
    rw [extDerivCoord_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsmul :
        fderiv ℝ (fun y ↦ (-1 : ℝ) ^ (i : ℕ) * F y i) x =
          (-1 : ℝ) ^ (i : ℕ) • fderiv ℝ (fun y ↦ F y i) x := by
      have hfn : (fun y ↦ (-1 : ℝ) ^ (i : ℕ) * F y i) =
          ((-1 : ℝ) ^ (i : ℕ)) • (fun y ↦ F y i) := rfl
      rw [hfn]
      exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) ((-1 : ℝ) ^ (i : ℕ))) x
    have hsq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    change fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1) =
      (-1 : ℝ) ^ (i : ℕ) * fderiv ℝ (fun y ↦ (-1 : ℝ) ^ (i : ℕ) * F y i) x (Pi.single i 1)
    rw [hsmul, smul_apply, smul_eq_mul]
    calc
      fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1)
          = 1 * fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1) := (one_mul _).symm
      _ = ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) *
            fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1) := by rw [hsq]
      _ = (-1 : ℝ) ^ (i : ℕ) *
            ((-1 : ℝ) ^ (i : ℕ) * fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1)) := by ring
  have hstokes := stokes_smooth a b hle omega homega
  rw [← hext] at hstokes
  rw [hstokes, bdryIntegral_def]
  simp_rw [hsgn]

open scoped ContDiff in
/-- Three-dimensional Gauss divergence theorem on axis-aligned boxes, obtained by specializing
`divergence_stokes` to $n = 2$ ($\mathbb{R}^3$). -/
theorem gauss_3d (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (a b : Fin 3 → ℝ) (hle : a ≤ b)
    (hF : ∀ i, ContDiff ℝ ∞ (fun x ↦ F x i)) :
    boxIntegral (fun x ↦ ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1)) a b =
      ∑ i : Fin 3,
        ((∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
            F (Fin.insertNth i (b i) x) i) -
          ∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
            F (Fin.insertNth i (a i) x) i) :=
  divergence_stokes F a b hle hF

/-! ### 4. Integration by Parts and 1D Validation Check (Corollary `cor:ibp`, Subsection 6.1) -/

open scoped ContDiff in
/-- Integration by parts over `Set.Icc` on $\mathbb{R}^1$, derived from `ftc_stokes` applied to
$f \cdot g$ together with the product rule. -/
theorem integration_by_parts_set (f g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ x in Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), f (x 0) * deriv g (x 0)) =
      f b * g b - f a * g a -
        ∫ x in Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), deriv f (x 0) * g (x 0) := by
  have hftc := ftc_stokes (fun x ↦ f x * g x) a b hab (hf.mul hg)
  have hderiv : ∀ y : ℝ, deriv (fun z ↦ f z * g z) y = deriv f y * g y + f y * deriv g y :=
    fun y ↦ deriv_mul ((hf.differentiable (by simp)) y) ((hg.differentiable (by simp)) y)
  have hcongr :
      (∫ x in Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b),
          deriv (fun z ↦ f z * g z) (x 0)) =
        ∫ x in Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b),
          deriv f (x 0) * g (x 0) + f (x 0) * deriv g (x 0) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hderiv (x 0))
  have hint1 :
      IntegrableOn (fun x : Fin 1 → ℝ ↦ deriv f (x 0) * g (x 0))
        (Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) := by
    refine Continuous.continuousOn ?_ |>.integrableOn_Icc
    exact ((continuous_deriv_of_contDiff hf).comp (continuous_apply 0)).mul
      (hg.continuous.comp (continuous_apply 0))
  have hint2 :
      IntegrableOn (fun x : Fin 1 → ℝ ↦ f (x 0) * deriv g (x 0))
        (Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) := by
    refine Continuous.continuousOn ?_ |>.integrableOn_Icc
    exact (hf.continuous.comp (continuous_apply 0)).mul
      ((continuous_deriv_of_contDiff hg).comp (continuous_apply 0))
  rw [hcongr, integral_add hint1 hint2] at hftc
  linarith

open scoped ContDiff in
/-- Integration by parts for interval integrals, derived from `ftc_stokes` applied to $f \cdot g$
together with the product rule. -/
theorem integration_by_parts (f g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ x in a..b, f x * deriv g x) =
      f b * g b - f a * g a - ∫ x in a..b, deriv f x * g x := by
  have hibp := integration_by_parts_set f g a b hab hf hg
  rw [setIntegral_fin1_Icc_eq_intervalIntegral (fun x ↦ f x * deriv g x) hab,
    setIntegral_fin1_Icc_eq_intervalIntegral (fun x ↦ deriv f x * g x) hab] at hibp
  exact hibp

open scoped ContDiff in
/-- Path 2 of the 1D validation check: Fundamental Theorem of Calculus via
`intervalIntegral.integral_eq_sub_of_hasDerivAt`. -/
theorem ftc_intervalIntegral (f : ℝ → ℝ) (a b : ℝ) (hf : ContDiff ℝ ∞ f) :
    (∫ x in a..b, deriv f x) = f b - f a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt) ?_
  exact (continuous_deriv_of_contDiff hf).intervalIntegrable a b

open scoped ContDiff in
/-- Agreement between Path 1 (`ftc_stokes` via box Stokes on $\mathbb{R}^1$) and Path 2
(`ftc_intervalIntegral` via `mathlib4`'s interval-integral FTC). -/
theorem ftc_paths_agree (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : ContDiff ℝ ∞ f) :
    (∫ x in Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), deriv f (x 0)) =
      ∫ x in a..b, deriv f x :=
  (ftc_stokes f a b hab hf).trans (ftc_intervalIntegral f a b hf).symm

end Papers.arxiv_2605_01028
