module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congpei An, Alvise Sommariva, Marco
   Vianello, "On the role of weak Marcinkiewicz-Zygmund constants in polynomial approximation by
   orthogonal bases", arXiv:2601.04708, https://arxiv.org/abs/2601.04708. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Approximation
public import PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Spectral
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic

/-!
# Core Definitions for Weak Marcinkiewicz–Zygmund Constants and Orthogonal Approximation

Formalizes the foundational cubature, weak Marcinkiewicz–Zygmund (MZ), exactness-relaxed
(unfettered) hyperinterpolation, Gram-matrix, and discrete weighted least-squares definitions of
Congpei An, Alvise Sommariva, and Marco Vianello, *On the role of weak Marcinkiewicz-Zygmund
constants in polynomial approximation by orthogonal bases* (`arXiv:2601.04708v1`).

## Main declarations

* `cubatureEval`, `domainIntegral`, `domainL2NormSq`: cubature functional
  $S(f) = \sum_i w_i f(x_i)$, domain integral $I(f) = \int_\Omega f\,\mathrm{d}\mu$, and squared
  $L^2(\Omega, \mu)$ norm.
* `HasWeakMZProperty`, `mzRelBoundConst`, `HasAccessoryMZBound`: weak MZ inequality
  $A \|p\|_{L^2}^2 \le S(p^2) \le B \|p\|_{L^2}^2$ ($A, B > 0$), relative constant
  $\eta = \max\{|A - 1|, |B - 1|\}$, and accessory MZ inequality
  $|S(p^2) - I(p^2)| \le \eta I(p^2)$.
* `unfetteredHyperinterp`, `cubatureGram`, `gramErrorMatrix`, `optimalMZLower`, `optimalMZUpper`,
  `optimalMZRelConst`, `weightedLeastSquaresPoly`: hyperinterpolation operator $\mathcal{H}_n$,
  discrete Gram matrix $G = (S(\phi_i \phi_j))$, error matrix $E = I - G$, optimal spectral
  constants $A(n), B(n), \eta(n)$, and discrete weighted least-squares projection $\mathcal{G}_n$.
* `dim_poly1D_eq`, `dim_poly2D_eq`, `dim_poly2D_deg15`: total-degree polynomial space dimensions
  $d_n = n + 1$ in 1D and $d_n = (n + 1)(n + 2) / 2$ in 2D ($d_{15} = 136$).

## Source correspondence

`MZ-new.tex` (`arXiv:2601.04708v1`):
* Equations: `cubatureEval`, `domainIntegral`, `HasWeakMZProperty`, `mzRelBoundConst`,
  `HasAccessoryMZBound`, `unfetteredHyperinterp`, `cubatureGram`, `weightedLeastSquaresPoly`.
* Section 2:
  `gramErrorMatrix`, `optimalMZLower`, `optimalMZUpper`, `optimalMZRelConst`.
* Section 3 (`MZ-new.tex:384, 438, 638`): `dim_poly1D_eq`, `dim_poly2D_eq`, `dim_poly2D_deg15`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace Papers.arxiv_2601_04708

/-! ### 1. Cubature Rules, Domain Integrals, and Weak MZ Predicates (`\ref{S}`–`\ref{etabound}`) -/

section CoreDefinitions

variable {α κ ι : Type*} [Fintype κ]

/-- Positive-weight cubature rule $S(f) = \sum_{i=1}^M w_i f(x_i)$. -/
def cubatureEval (w : κ → ℝ) (x : κ → α) (f : α → ℝ) : ℝ :=
  ∑ i : κ, w i * f (x i)

theorem cubatureEval_def (w : κ → ℝ) (x : κ → α) (f : α → ℝ) :
    cubatureEval w x f = ∑ i : κ, w i * f (x i) := rfl

@[simp, grind =]
theorem cubatureEval_apply (w : κ → ℝ) (x : κ → α) (f : α → ℝ) :
    cubatureEval w x f = ∑ i : κ, w i * f (x i) := rfl

/-- Evaluation of `cubatureEval w x (f * g)` coincides with `Quadrature.quadInner w x f g`. -/
theorem cubatureEval_mul_eq_quadInner (w : κ → ℝ) (x : κ → α) (f g : α → ℝ) :
    cubatureEval w x (fun a ↦ f a * g a) = Quadrature.quadInner w x f g := by
  rw [cubatureEval_apply, Quadrature.quadInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Evaluation of `cubatureEval w x (fun a ↦ p a ^ 2)` coincides with
`Quadrature.quadInner w x p p`. -/
theorem cubatureEval_sq_eq_quadInner (w : κ → ℝ) (x : κ → α) (p : α → ℝ) :
    cubatureEval w x (fun a ↦ p a ^ 2) = Quadrature.quadInner w x p p := by
  simpa [sq] using cubatureEval_mul_eq_quadInner w x p p

/-- Evaluation of `cubatureEval` on the constant function `1` equals the sum of weights. -/
theorem cubatureEval_one (w : κ → ℝ) (x : κ → α) :
    cubatureEval w x (fun _ : α ↦ (1 : ℝ)) = ∑ i : κ, w i := by
  simp [cubatureEval_apply]

/-- Domain integral $I(f) = \int_\Omega f(x)\,\mathrm{d}\mu(x)$. -/
noncomputable def domainIntegral [MeasurableSpace α] (μ : Measure α) (Ω : Set α)
    (f : α → ℝ) : ℝ :=
  ∫ a in Ω, f a ∂μ

theorem domainIntegral_def [MeasurableSpace α] (μ : Measure α) (Ω : Set α) (f : α → ℝ) :
    domainIntegral μ Ω f = ∫ a in Ω, f a ∂μ := rfl

/-- Squared $L^2(\Omega, \mu)$ norm $\|p\|_{L^2}^2 = I(p^2)$. -/
noncomputable def domainL2NormSq [MeasurableSpace α] (μ : Measure α) (Ω : Set α)
    (p : α → ℝ) : ℝ :=
  domainIntegral μ Ω (fun a ↦ p a ^ 2)

theorem domainL2NormSq_def [MeasurableSpace α] (μ : Measure α) (Ω : Set α) (p : α → ℝ) :
    domainL2NormSq μ Ω p = ∫ a in Ω, p a ^ 2 ∂μ := rfl

/-- Weak Marcinkiewicz–Zygmund (MZ) property on a subspace $V$ over $(\Omega, \mu)$ with
strictly positive constants $A > 0$ and $B > 0$. -/
def HasWeakMZProperty [MeasurableSpace α] (w : κ → ℝ) (x : κ → α) (μ : Measure α)
    (Ω : Set α) (V : Submodule ℝ (α → ℝ)) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧
    ∀ p ∈ V, IntegrableOn (fun a ↦ p a ^ 2) Ω μ ∧
      A * domainL2NormSq μ Ω p ≤ cubatureEval w x (fun a ↦ p a ^ 2) ∧
      cubatureEval w x (fun a ↦ p a ^ 2) ≤ B * domainL2NormSq μ Ω p

theorem hasWeakMZProperty_def [MeasurableSpace α] (w : κ → ℝ) (x : κ → α) (μ : Measure α)
    (Ω : Set α) (V : Submodule ℝ (α → ℝ)) (A B : ℝ) :
    HasWeakMZProperty w x μ Ω V A B =
      (0 < A ∧ 0 < B ∧
        ∀ p ∈ V, IntegrableOn (fun a ↦ p a ^ 2) Ω μ ∧
          A * domainL2NormSq μ Ω p ≤ cubatureEval w x (fun a ↦ p a ^ 2) ∧
          cubatureEval w x (fun a ↦ p a ^ 2) ≤ B * domainL2NormSq μ Ω p) := rfl

@[simp, grind =]
theorem hasWeakMZProperty_iff [MeasurableSpace α] {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {Ω : Set α} {V : Submodule ℝ (α → ℝ)} {A B : ℝ} :
    HasWeakMZProperty w x μ Ω V A B ↔
      0 < A ∧ 0 < B ∧
        ∀ p ∈ V, IntegrableOn (fun a ↦ p a ^ 2) Ω μ ∧
          A * domainL2NormSq μ Ω p ≤ cubatureEval w x (fun a ↦ p a ^ 2) ∧
          cubatureEval w x (fun a ↦ p a ^ 2) ≤ B * domainL2NormSq μ Ω p := Iff.rfl

/-- Bridge from `HasWeakMZProperty` on `Ω` to `Quadrature.HasWeakMZBounds` for `μ.restrict Ω`. -/
theorem HasWeakMZProperty.toHasWeakMZBounds [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {μ : Measure α} {Ω : Set α} {V : Submodule ℝ (α → ℝ)} {A B : ℝ}
    (h : HasWeakMZProperty w x μ Ω V A B) :
    Quadrature.HasWeakMZBounds w x (μ.restrict Ω) V A B := fun p hp ↦ by
  obtain ⟨_, _, hMZ⟩ := h
  obtain ⟨hint, hlo, hhi⟩ := hMZ p hp
  rw [← cubatureEval_sq_eq_quadInner, ← domainL2NormSq_def]
  exact ⟨hint, hlo, hhi⟩

/-- Relative MZ constant $\eta = \max\{|A - 1|, |B - 1|\}$. -/
def mzRelBoundConst (A B : ℝ) : ℝ :=
  max |A - 1| |B - 1|

theorem mzRelBoundConst_def (A B : ℝ) :
    mzRelBoundConst A B = max |A - 1| |B - 1| := rfl

/-- Accessory weak MZ inequality $|S(p^2) - I(p^2)| \le \eta I(p^2)$ on $V$. -/
def HasAccessoryMZBound [MeasurableSpace α] (w : κ → ℝ) (x : κ → α) (μ : Measure α)
    (Ω : Set α) (V : Submodule ℝ (α → ℝ)) (η : ℝ) : Prop :=
  ∀ p ∈ V, IntegrableOn (fun a ↦ p a ^ 2) Ω μ ∧
    |cubatureEval w x (fun a ↦ p a ^ 2) - domainL2NormSq μ Ω p| ≤ η * domainL2NormSq μ Ω p

theorem hasAccessoryMZBound_def [MeasurableSpace α] (w : κ → ℝ) (x : κ → α) (μ : Measure α)
    (Ω : Set α) (V : Submodule ℝ (α → ℝ)) (η : ℝ) :
    HasAccessoryMZBound w x μ Ω V η =
      (∀ p ∈ V, IntegrableOn (fun a ↦ p a ^ 2) Ω μ ∧
        |cubatureEval w x (fun a ↦ p a ^ 2) - domainL2NormSq μ Ω p| ≤
          η * domainL2NormSq μ Ω p) := rfl

@[simp, grind =]
theorem hasAccessoryMZBound_iff [MeasurableSpace α] {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {Ω : Set α} {V : Submodule ℝ (α → ℝ)} {η : ℝ} :
    HasAccessoryMZBound w x μ Ω V η ↔
      ∀ p ∈ V, IntegrableOn (fun a ↦ p a ^ 2) Ω μ ∧
        |cubatureEval w x (fun a ↦ p a ^ 2) - domainL2NormSq μ Ω p| ≤
          η * domainL2NormSq μ Ω p :=
  Iff.rfl

/-- Bridge from `HasAccessoryMZBound` on `Ω` to `Quadrature.HasWeakMZRelError` for `μ.restrict Ω`.
-/
theorem HasAccessoryMZBound.toHasWeakMZRelError [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {μ : Measure α} {Ω : Set α} {V : Submodule ℝ (α → ℝ)} {η : ℝ}
    (h : HasAccessoryMZBound w x μ Ω V η) :
    Quadrature.HasWeakMZRelError w x (μ.restrict Ω) V η := fun p hp ↦ by
  obtain ⟨hint, hbd⟩ := h p hp
  rw [← cubatureEval_sq_eq_quadInner, ← domainL2NormSq_def]
  exact ⟨hint, hbd⟩

/-- Bridge from `Quadrature.HasWeakMZRelError` on `μ.restrict Ω` to `HasAccessoryMZBound`. -/
theorem hasAccessoryMZBound_of_hasWeakMZRelError [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {μ : Measure α} {Ω : Set α} {V : Submodule ℝ (α → ℝ)} {η : ℝ}
    (h : Quadrature.HasWeakMZRelError w x (μ.restrict Ω) V η) :
    HasAccessoryMZBound w x μ Ω V η := fun p hp ↦ by
  obtain ⟨hint, hbd⟩ := h p hp
  rw [cubatureEval_sq_eq_quadInner, domainL2NormSq_def]
  exact ⟨hint, hbd⟩

/-- Weak MZ property implies the accessory MZ inequality
with $\eta = \max\{|A - 1|, |B - 1|\}$. -/
theorem HasWeakMZProperty.hasAccessoryMZBound [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {μ : Measure α} {Ω : Set α} {V : Submodule ℝ (α → ℝ)} {A B : ℝ}
    (h : HasWeakMZProperty w x μ Ω V A B) :
    HasAccessoryMZBound w x μ Ω V (mzRelBoundConst A B) := by
  have hrel := h.toHasWeakMZBounds.hasWeakMZRelError
  have habs : max |1 - A| |1 - B| = mzRelBoundConst A B := by
    rw [mzRelBoundConst_def, abs_sub_comm 1 A, abs_sub_comm 1 B]
  rw [habs] at hrel
  exact hasAccessoryMZBound_of_hasWeakMZRelError hrel

/-- When $0 \le \eta < 1$, the accessory MZ inequality implies
`HasWeakMZProperty` with constants $(1 - \eta, 1 + \eta)$. -/
theorem HasAccessoryMZBound.hasWeakMZProperty [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {μ : Measure α} {Ω : Set α} {V : Submodule ℝ (α → ℝ)} {η : ℝ}
    (h : HasAccessoryMZBound w x μ Ω V η) (hη0 : 0 ≤ η) (hη : η < 1) :
    HasWeakMZProperty w x μ Ω V (1 - η) (1 + η) := by
  refine ⟨sub_pos.mpr hη, by linarith, fun p hp ↦ ?_⟩
  have hb := h.toHasWeakMZRelError.hasWeakMZBounds p hp
  rw [cubatureEval_sq_eq_quadInner, domainL2NormSq_def]
  exact hb

/-! ### 2. Operators and Spectral Weak MZ Constants (`\ref{hyper}`–`\ref{eq:eta}`) -/

/-- Exactness-relaxed ("unfettered") hyperinterpolation operator
$\mathcal{H}_n f = \sum_{j=1}^{d_n} S(f \phi_j) \phi_j$. -/
def unfetteredHyperinterp [Fintype ι] (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f : α → ℝ)
    (a : α) : ℝ :=
  ∑ j : ι, cubatureEval w x (fun z ↦ f z * Φ j z) * Φ j a

theorem unfetteredHyperinterp_def [Fintype ι] (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ)
    (f : α → ℝ) :
    unfetteredHyperinterp w x Φ f =
      fun a ↦ ∑ j : ι, cubatureEval w x (fun z ↦ f z * Φ j z) * Φ j a := rfl

@[simp, grind =]
theorem unfetteredHyperinterp_apply [Fintype ι] (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ)
    (f : α → ℝ) (a : α) :
    unfetteredHyperinterp w x Φ f a =
      ∑ j : ι, cubatureEval w x (fun z ↦ f z * Φ j z) * Φ j a := rfl

/-- `unfetteredHyperinterp` coincides identically with `Quadrature.hyperinterp`. -/
theorem unfetteredHyperinterp_eq_hyperinterp [Fintype ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) :
    unfetteredHyperinterp w x Φ = Quadrature.hyperinterp w x Φ := by
  ext f a
  rw [unfetteredHyperinterp_apply, Quadrature.hyperinterp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cubatureEval_mul_eq_quadInner]

/-- Discrete Gram matrix $G_{j,k} = S(\phi_j \phi_k)$. -/
def cubatureGram (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ cubatureEval w x (fun z ↦ Φ j z * Φ k z)

theorem cubatureGram_def (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    cubatureGram w x Φ = Matrix.of fun j k ↦ cubatureEval w x (fun z ↦ Φ j z * Φ k z) := rfl

@[simp, grind =]
theorem cubatureGram_apply (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (j k : ι) :
    cubatureGram w x Φ j k = cubatureEval w x (fun z ↦ Φ j z * Φ k z) := rfl

/-- `cubatureGram w x Φ` coincides with `Quadrature.massMatrix w x Φ`. -/
theorem cubatureGram_eq_massMatrix (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    cubatureGram w x Φ = Quadrature.massMatrix w x Φ := by
  ext j k
  rw [cubatureGram_apply, Quadrature.massMatrix_apply, cubatureEval_mul_eq_quadInner,
    Quadrature.quadInner_comm]

/-- Gram error matrix $E = I - G$. -/
def gramErrorMatrix [DecidableEq ι] (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) : Matrix ι ι ℝ :=
  1 - cubatureGram w x Φ

theorem gramErrorMatrix_def [DecidableEq ι] (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    gramErrorMatrix w x Φ = 1 - cubatureGram w x Φ := rfl

/-- `gramErrorMatrix w x Φ` coincides with `Quadrature.mzErrorMatrix w x Φ`. -/
theorem gramErrorMatrix_eq_mzErrorMatrix [DecidableEq ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) :
    gramErrorMatrix w x Φ = Quadrature.mzErrorMatrix w x Φ := by
  rw [gramErrorMatrix_def, Quadrature.mzErrorMatrix_def, cubatureGram_eq_massMatrix]

/-- Optimal lower weak MZ constant $A(n) = \lambda_{\min}(G)$. -/
noncomputable def optimalMZLower [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) : ℝ :=
  Quadrature.mzLowerConst w x Φ

theorem optimalMZLower_def [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) :
    optimalMZLower w x Φ = Quadrature.mzLowerConst w x Φ := rfl

/-- Optimal upper weak MZ constant $B(n) = \lambda_{\max}(G)$. -/
noncomputable def optimalMZUpper [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) : ℝ :=
  Quadrature.mzUpperConst w x Φ

theorem optimalMZUpper_def [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) :
    optimalMZUpper w x Φ = Quadrature.mzUpperConst w x Φ := rfl

/-- Optimal weak MZ relative error constant $\eta(n) = \max\{|1 - A(n)|, |1 - B(n)|\}$. -/
noncomputable def optimalMZRelConst [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) : ℝ :=
  Quadrature.mzRelConst w x Φ

theorem optimalMZRelConst_def [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) :
    optimalMZRelConst w x Φ = Quadrature.mzRelConst w x Φ := rfl

/-- Discrete weighted least-squares polynomial $\mathcal{G}_n f = \sum_{j=1}^{d_n} c_j \phi_j$
with $\{c_j\} = G^{-1} \{S(f \phi_j)\}$. -/
noncomputable def weightedLeastSquaresPoly [Fintype ι] [DecidableEq ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) (f : α → ℝ) (a : α) : ℝ :=
  ∑ j : ι, ((cubatureGram w x Φ)⁻¹ *ᵥ fun k ↦ cubatureEval w x (fun z ↦ f z * Φ k z)) j * Φ j a

theorem weightedLeastSquaresPoly_def [Fintype ι] [DecidableEq ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) (f : α → ℝ) :
    weightedLeastSquaresPoly w x Φ f = fun a ↦
      ∑ j : ι, ((cubatureGram w x Φ)⁻¹ *ᵥ fun k ↦ cubatureEval w x (fun z ↦ f z * Φ k z)) j *
        Φ j a :=
  rfl

@[simp, grind =]
theorem weightedLeastSquaresPoly_apply [Fintype ι] [DecidableEq ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) (f : α → ℝ) (a : α) :
    weightedLeastSquaresPoly w x Φ f a =
      ∑ j : ι, ((cubatureGram w x Φ)⁻¹ *ᵥ fun k ↦ cubatureEval w x (fun z ↦ f z * Φ k z)) j *
        Φ j a :=
  rfl

/-- `weightedLeastSquaresPoly` coincides identically with `Quadrature.lsApprox`. -/
theorem weightedLeastSquaresPoly_eq_lsApprox [Fintype ι] [DecidableEq ι] (w : κ → ℝ) (x : κ → α)
    (Φ : ι → α → ℝ) :
    weightedLeastSquaresPoly w x Φ = Quadrature.lsApprox w x Φ := by
  ext f a
  rw [weightedLeastSquaresPoly_apply, Quadrature.lsApprox_apply, cubatureGram_eq_massMatrix]
  have hb : (fun k ↦ cubatureEval w x (fun z ↦ f z * Φ k z)) =
      fun k ↦ Quadrature.quadInner w x f (Φ k) := by
    ext k; exact cubatureEval_mul_eq_quadInner w x f (Φ k)
  rw [hb]

end CoreDefinitions

/-! ### 3. Polynomial Space Dimensions (`MZ-new.tex:384, 438, 638`) -/

section PolynomialDimensions

/-- Univariate polynomial space $\mathbb{P}_n$ has dimension $d_n = n + 1$
(`MZ-new.tex:384`). -/
theorem dim_poly1D_eq (n : ℕ) :
    Module.finrank ℝ (RadialBasis.euclideanPolySubspace 1 n) = n + 1 := by
  rw [RadialBasis.finrank_euclideanPolySubspace, Nat.add_comm 1 n, Nat.choose_succ_self_right]

/-- Bivariate total-degree polynomial space $\mathbb{P}_n(\mathbb{R}^2)$ has dimension
$d_n = (n + 1)(n + 2) / 2$ (`MZ-new.tex:438`). -/
theorem dim_poly2D_eq (n : ℕ) :
    Module.finrank ℝ (RadialBasis.euclideanPolySubspace 2 n) = (n + 1) * (n + 2) / 2 := by
  rw [RadialBasis.finrank_euclideanPolySubspace, Nat.add_comm 2 n,
    ← Nat.choose_symm (by omega : n ≤ n + 2), show n + 2 - n = 2 by omega, Nat.choose_two_right]
  cases n with
  | zero => simp
  | succ n =>
    simp [Nat.add_comm]
    ring

/-- At $n = 15$ on the square, $d_{15} = 16 \times 17 / 2 = 136$, strictly smaller than the
$167$-point near-minimal rule and the $256$-point tensor Gauss–Legendre rule
(`MZ-new.tex:638–639`). -/
theorem dim_poly2D_deg15 :
    Module.finrank ℝ (RadialBasis.euclideanPolySubspace 2 15) = 136 ∧
      136 < 167 ∧ 167 < (15 + 1) ^ 2 := by
  rw [dim_poly2D_eq]
  norm_num

end PolynomialDimensions

end Papers.arxiv_2601_04708

end
