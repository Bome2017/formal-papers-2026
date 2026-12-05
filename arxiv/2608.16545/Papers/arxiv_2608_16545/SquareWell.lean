module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva-Maria Graefe, "Imaginary Barrier, Real
   Transfer: Non-Hermitian Dynamical Tunnelling", arXiv:2608.16545 (v1),
   https://arxiv.org/abs/2608.16545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.Complex.Sqrt

/-!
# Infinite Square Well with a Central Absorbing Barrier

Formalization of the non-Hermitian infinite square well on `[-L, L]` with central absorbing
region `(-a, a)` of strength `Γ₀` (`dynamical_tunneling_absorbing_barrier.tex:69-97`,
`arXiv:2608.16545v1`), under standard Lean axioms.

## Main declarations
* `wellPotential`, `IsSquareWellEigenpair`: absorbing potential and `C^1` boundary-value eigenpairs.
* `evenPart`, `oddPart`, `exists_even_or_odd_isSquareWellEigenpair`: parity decomposition.
* `re_energy_pos_of_isSquareWellEigenpair`, `im_energy_neg_of_isSquareWellEigenpair`,
  `neg_absorbing_lt_im_energy_of_isSquareWellEigenpair`: `E.re > 0` and `-Γ₀ < E.im < 0`.
* `waveNumber`, `innerWaveNumber`, `evenQuantCond`, `oddQuantCond`, `*_iff_of_sq_eq`: wave numbers,
  quantization conditions, and branch independence.
* `exists_even_eigenpair_iff_evenQuantCond`, `exists_odd_eigenpair_iff_oddQuantCond`,
  `exists_eigenpair_iff_quantCond`, and boundary cases `E = 0`, `E = -I * Γ₀`.

## Source correspondence
`dynamical_tunneling_absorbing_barrier.tex:71-96` (Eqs. 90, 94, 96).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_16545

open Complex MeasureTheory Set Filter Topology

/-! ### 1. Piecewise-Constant Absorbing Potential and Eigenpairs -/

/-- Piecewise-constant absorbing potential on `ℝ`: `-I * Γ₀` on `(-a, a)` and `0` outside. -/
noncomputable def wellPotential (a Γ₀ : ℝ) (x : ℝ) : ℂ :=
  if |x| < a then -(Complex.I * (Γ₀ : ℂ)) else 0

/-- Unapplied defining identity for `wellPotential`. -/
theorem wellPotential_def (a Γ₀ : ℝ) :
    wellPotential a Γ₀ = fun x ↦ if |x| < a then -(Complex.I * (Γ₀ : ℂ)) else 0 := by rfl

/-- Pointwise defining identity for `wellPotential`. -/
theorem wellPotential_eq (a Γ₀ x : ℝ) :
    wellPotential a Γ₀ x = if |x| < a then -(Complex.I * (Γ₀ : ℂ)) else 0 := by rfl

@[simp] theorem wellPotential_of_abs_lt {a Γ₀ x : ℝ} (hx : |x| < a) :
    wellPotential a Γ₀ x = -(Complex.I * (Γ₀ : ℂ)) := by simp [wellPotential_eq, hx]

@[simp] theorem wellPotential_of_le_abs {a Γ₀ x : ℝ} (hx : a ≤ |x|) :
    wellPotential a Γ₀ x = 0 := by simp [wellPotential_eq, hx.not_gt]

@[simp] theorem wellPotential_of_mem_Ioo {a Γ₀ x : ℝ} (hx : x ∈ Ioo (-a) a) :
    wellPotential a Γ₀ x = -(Complex.I * (Γ₀ : ℂ)) := wellPotential_of_abs_lt (abs_lt.mpr hx)

theorem wellPotential_of_mem_Icc_right {L a Γ₀ x : ℝ} (hx : x ∈ Icc a L) :
    wellPotential a Γ₀ x = 0 := wellPotential_of_le_abs (hx.1.trans (le_abs_self x))

theorem wellPotential_of_mem_Icc_left {L a Γ₀ x : ℝ} (hx : x ∈ Icc (-L) (-a)) :
    wellPotential a Γ₀ x = 0 := wellPotential_of_le_abs (by linarith [neg_le_abs x, hx.2])

@[simp] theorem wellPotential_neg (a Γ₀ x : ℝ) :
    wellPotential a Γ₀ (-x) = wellPotential a Γ₀ x := by simp [wellPotential_eq, abs_neg]

private lemma kin_ne_zero {m ℏ : ℝ} (hm : 0 < m) (hℏ : 0 < ℏ) :
    ((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hℏ.ne'))
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne'))

private def IsWellSolution (L a m ℏ Γ₀ : ℝ) (E : ℂ) (φ φ' : ℝ → ℂ) : Prop :=
  ContinuousOn φ (Icc (-L) L) ∧ ContinuousOn φ' (Icc (-L) L) ∧
  (∀ x ∈ Ioo (-L) L, HasDerivAt φ (φ' x) x) ∧ φ (-L) = 0 ∧ φ L = 0 ∧
  ∀ x ∈ Ioo (-L) (-a) ∪ Ioo (-a) a ∪ Ioo a L,
    DifferentiableAt ℝ φ' x ∧
    -((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv φ' x + wellPotential a Γ₀ x * φ x = E * φ x

/-- Eigenpair `(E, φ)` of the absorbing infinite square well on `[-L, L]`. -/
def IsSquareWellEigenpair (L a m ℏ Γ₀ : ℝ) (E : ℂ) (φ : ℝ → ℂ) : Prop :=
  ∃ φ' : ℝ → ℂ, IsWellSolution L a m ℏ Γ₀ E φ φ' ∧ ∃ x ∈ Icc (-L) L, φ x ≠ 0

/-- Unfolding characterization of `IsSquareWellEigenpair`. -/
theorem isSquareWellEigenpair_iff (L a m ℏ Γ₀ : ℝ) (E : ℂ) (φ : ℝ → ℂ) :
    IsSquareWellEigenpair L a m ℏ Γ₀ E φ ↔
      ∃ φ' : ℝ → ℂ,
        ContinuousOn φ (Icc (-L) L) ∧ ContinuousOn φ' (Icc (-L) L) ∧
        (∀ x ∈ Ioo (-L) L, HasDerivAt φ (φ' x) x) ∧ φ (-L) = 0 ∧ φ L = 0 ∧
        (∀ x ∈ Ioo (-L) (-a) ∪ Ioo (-a) a ∪ Ioo a L,
          DifferentiableAt ℝ φ' x ∧
          -((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv φ' x + wellPotential a Γ₀ x * φ x = E * φ x) ∧
        ∃ x ∈ Icc (-L) L, φ x ≠ 0 :=
  ⟨fun ⟨φ', ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ ↦ ⟨φ', h1, h2, h3, h4, h5, h6, h7⟩,
   fun ⟨φ', h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨φ', ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩⟩

/-! ### 2. Parity Decomposition -/

/-- Even (symmetric) part of a complex-valued wavefunction on `ℝ`. -/
noncomputable def evenPart (φ : ℝ → ℂ) (x : ℝ) : ℂ := (φ x + φ (-x)) / 2

/-- Unapplied defining identity for `evenPart`. -/
theorem evenPart_def (φ : ℝ → ℂ) : evenPart φ = fun x ↦ (φ x + φ (-x)) / 2 := by rfl

@[simp] theorem evenPart_apply (φ : ℝ → ℂ) (x : ℝ) :
    evenPart φ x = (φ x + φ (-x)) / 2 := by rfl

/-- `evenPart φ` is even on `ℝ`. -/
theorem evenPart_neg (φ : ℝ → ℂ) (x : ℝ) : evenPart φ (-x) = evenPart φ x := by
  simp [evenPart_apply, add_comm]

/-- Odd (antisymmetric) part of a complex-valued wavefunction on `ℝ`. -/
noncomputable def oddPart (φ : ℝ → ℂ) (x : ℝ) : ℂ := (φ x - φ (-x)) / 2

/-- Unapplied defining identity for `oddPart`. -/
theorem oddPart_def (φ : ℝ → ℂ) : oddPart φ = fun x ↦ (φ x - φ (-x)) / 2 := by rfl

@[simp] theorem oddPart_apply (φ : ℝ → ℂ) (x : ℝ) :
    oddPart φ x = (φ x - φ (-x)) / 2 := by rfl

/-- `oddPart φ` is odd on `ℝ`. -/
theorem oddPart_neg (φ : ℝ → ℂ) (x : ℝ) : oddPart φ (-x) = -oddPart φ x := by
  simp [oddPart_apply]; ring

/-- Decomposition of `φ` into even and odd parts. -/
theorem evenPart_add_oddPart (φ : ℝ → ℂ) (x : ℝ) : evenPart φ x + oddPart φ x = φ x := by
  simp [evenPart_apply, oddPart_apply]; ring

private lemma mem_three_open_neg_iff {L a x : ℝ} :
    -x ∈ Ioo (-L) (-a) ∪ Ioo (-a) a ∪ Ioo a L ↔
      x ∈ Ioo (-L) (-a) ∪ Ioo (-a) a ∪ Ioo a L := by
  simp only [mem_union, mem_Ioo]
  constructor <;> rintro ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;>
    first | exact Or.inr ⟨by linarith, by linarith⟩
          | exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
          | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)

private lemma symmPart_isSquareWellEigenpair {L a m ℏ Γ₀ : ℝ} {E s : ℂ} {φ : ℝ → ℂ}
    (hφ : IsSquareWellEigenpair L a m ℏ Γ₀ E φ)
    (hne : ∃ x ∈ Icc (-L) L, (φ x + s * φ (-x)) / 2 ≠ 0) :
    IsSquareWellEigenpair L a m ℏ Γ₀ E (fun x ↦ (φ x + s * φ (-x)) / 2) := by
  rcases hφ with ⟨φ', ⟨hc, hc', hd, hL1, hL2, hode⟩, _⟩
  have hm : MapsTo Neg.neg (Icc (-L) L) (Icc (-L) L) :=
    fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨fun x ↦ (φ' x - s * φ' (-x)) / 2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hne⟩
  · exact (hc.add ((hc.comp continuous_neg.continuousOn hm).const_smul s)).div_const 2
  · exact (hc'.sub ((hc'.comp continuous_neg.continuousOn hm).const_smul s)).div_const 2
  · intro x hx
    have hdn : HasDerivAt (fun y ↦ s * φ (-y)) (-(s * φ' (-x))) x := by
      convert ((hd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).scomp x
        (hasDerivAt_neg x)).const_mul s using 1
      · rfl
      · rw [Complex.real_smul]; push_cast; ring
    exact ((hd x hx).add hdn).div_const 2
  · simp [hL1, hL2]
  · simp [hL1, hL2]
  · intro x hx; obtain ⟨hd1, he1⟩ := hode x hx
    obtain ⟨hd2, he2⟩ := hode (-x) (mem_three_open_neg_iff.mpr hx)
    have hdn : HasDerivAt (fun y ↦ s * φ' (-y)) (-(s * deriv φ' (-x))) x := by
      convert (hd2.hasDerivAt.scomp x (hasDerivAt_neg x)).const_mul s using 1
      · rfl
      · rw [Complex.real_smul]; push_cast; ring
    have hdd : HasDerivAt (fun x ↦ (φ' x - s * φ' (-x)) / 2)
        ((deriv φ' x - -(s * deriv φ' (-x))) / 2) x := (hd1.hasDerivAt.sub hdn).div_const 2
    refine ⟨hdd.differentiableAt, ?_⟩; rw [hdd.deriv]
    simp only [wellPotential_neg] at he2; linear_combination (he1 + s * he2) / 2

/-- If `evenPart φ` does not vanish identically on `[-L, L]`, it is an eigenpair with `E`. -/
theorem evenPart_isSquareWellEigenpair {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ : ℝ → ℂ}
    (hφ : IsSquareWellEigenpair L a m ℏ Γ₀ E φ) (hne : ∃ x ∈ Icc (-L) L, evenPart φ x ≠ 0) :
    IsSquareWellEigenpair L a m ℏ Γ₀ E (evenPart φ) := by
  convert symmPart_isSquareWellEigenpair (s := 1) hφ (by simpa [evenPart_apply] using hne) using 1
  ext x; simp [evenPart_apply]

/-- If `oddPart φ` does not vanish identically on `[-L, L]`, it is an eigenpair with `E`. -/
theorem oddPart_isSquareWellEigenpair {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ : ℝ → ℂ}
    (hφ : IsSquareWellEigenpair L a m ℏ Γ₀ E φ) (hne : ∃ x ∈ Icc (-L) L, oddPart φ x ≠ 0) :
    IsSquareWellEigenpair L a m ℏ Γ₀ E (oddPart φ) := by
  convert symmPart_isSquareWellEigenpair (s := -1) hφ
    (by simpa [oddPart_apply, sub_eq_add_neg] using hne) using 1
  ext x; simp [oddPart_apply, sub_eq_add_neg]

/-- Every square-well eigenfunction yields an even or odd eigenfunction with energy `E`. -/
theorem exists_even_or_odd_isSquareWellEigenpair {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ : ℝ → ℂ}
    (hφ : IsSquareWellEigenpair L a m ℏ Γ₀ E φ) :
    (IsSquareWellEigenpair L a m ℏ Γ₀ E (evenPart φ) ∧ ∀ x, evenPart φ (-x) = evenPart φ x) ∨
    (IsSquareWellEigenpair L a m ℏ Γ₀ E (oddPart φ) ∧ ∀ x, oddPart φ (-x) = -oddPart φ x) := by
  by_cases he : ∃ x ∈ Icc (-L) L, evenPart φ x ≠ 0
  · exact Or.inl ⟨evenPart_isSquareWellEigenpair hφ he, evenPart_neg φ⟩
  · push Not at he
    have ho : ∃ x ∈ Icc (-L) L, oddPart φ x ≠ 0 := by
      rcases hφ with ⟨_, _, x, hx, hne⟩
      exact ⟨x, hx, fun hz ↦ hne (by rw [← evenPart_add_oddPart φ x, he x hx, hz, add_zero])⟩
    exact Or.inr ⟨oddPart_isSquareWellEigenpair hφ ho, oddPart_neg φ⟩

/-! ### 3. Second-Order Constant-Coefficient ODE Classification -/

private lemma eqOn_const_of_hasDerivAt_zero {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : f x = f y := by
  have hopen : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, f u = f v := fun u hu v hv ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hd z hz).deriv) hu hv
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hval : ∀ z ∈ Icc a b, f z = f ((a + b) / 2) := fun z hz ↦ by
    have : NeBot (𝓝[Ioo a b] z) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
    exact tendsto_nhds_unique ((hc z hz).mono_left (nhdsWithin_mono z Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun u hu ↦ (hopen u hu _ hm).symm))
  rw [hval x hx, hval y hy]

private lemma wronskian_const {f f' g g' : ℝ → ℂ} {c : ℂ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hf'c : ContinuousOn f' (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hf'd : ∀ x ∈ Ioo a b, HasDerivAt f' (-c * f x) x)
    (hgc : Continuous g) (hg'c : Continuous g')
    (hgd : ∀ x, HasDerivAt g (g' x) x) (hg'd : ∀ x, HasDerivAt g' (-c * g x) x)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) :
    f x * g' x - f' x * g x = f x₀ * g' x₀ - f' x₀ * g x₀ := by
  refine eqOn_const_of_hasDerivAt_zero hab
    ((hfc.mul hg'c.continuousOn).sub (hf'c.mul hgc.continuousOn)) ?_ hx hx₀
  intro y hy; convert ((hfd y hy).fun_mul (hg'd y)).sub ((hf'd y hy).fun_mul (hgd y)) using 1; ring

private lemma hasDerivAt_cos_affine (α β : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.cos (α * (y : ℂ) + β))
      (-α * Complex.sin (α * (x : ℂ) + β)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Complex.hasDerivAt_cos (α * (x : ℂ) + β)).comp x
      (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α).add_const β)

private lemma hasDerivAt_sin_affine (α β : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.sin (α * (y : ℂ) + β))
      (α * Complex.cos (α * (x : ℂ) + β)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Complex.hasDerivAt_sin (α * (x : ℂ) + β)).comp x
      (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α).add_const β)

private lemma hasDerivAt_cos_mul (α : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.cos (α * (y : ℂ)))
      (-α * Complex.sin (α * (x : ℂ))) x := by simpa using hasDerivAt_cos_affine α 0 x

private lemma hasDerivAt_sin_mul (α : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.sin (α * (y : ℂ)))
      (α * Complex.cos (α * (x : ℂ))) x := by simpa using hasDerivAt_sin_affine α 0 x

private lemma ode_formula_of_sq_eq {f f' : ℝ → ℂ} {c ω : ℂ} (a b x₀ : ℝ) (hab : a < b)
    (hω : ω ≠ 0) (hωsq : ω ^ 2 = c) (hx₀ : x₀ ∈ Icc a b)
    (hfc : ContinuousOn f (Icc a b)) (hf'c : ContinuousOn f' (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hf'd : ∀ x ∈ Ioo a b, HasDerivAt f' (-c * f x) x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f x = f x₀ * Complex.cos (ω * ((x : ℂ) - (x₀ : ℂ))) +
      f' x₀ * Complex.sin (ω * ((x : ℂ) - (x₀ : ℂ))) / ω ∧
    f' x = -f x₀ * ω * Complex.sin (ω * ((x : ℂ) - (x₀ : ℂ))) +
      f' x₀ * Complex.cos (ω * ((x : ℂ) - (x₀ : ℂ))) := by
  let β : ℂ := -ω * (x₀ : ℂ); let θ : ℝ → ℂ := fun y ↦ ω * (y : ℂ) + β
  have hθ : ∀ y : ℝ, ω * ((y : ℂ) - (x₀ : ℂ)) = θ y := fun _ ↦ by dsimp [θ, β]; ring
  let g₁ : ℝ → ℂ := fun y ↦ Complex.cos (θ y); let g₁' : ℝ → ℂ := fun y ↦ -ω * Complex.sin (θ y)
  let g₂ : ℝ → ℂ := fun y ↦ Complex.sin (θ y) / ω; let g₂' : ℝ → ℂ := fun y ↦ Complex.cos (θ y)
  have hg₁d : ∀ y, HasDerivAt g₁ (g₁' y) y := fun y ↦ hasDerivAt_cos_affine ω β y
  have hg₂d : ∀ y, HasDerivAt g₂ (g₂' y) y := fun y ↦ by
    convert (hasDerivAt_sin_affine ω β y).div_const ω using 1; dsimp [g₂', θ]; field_simp [hω]
  have hg₁'d : ∀ y, HasDerivAt g₁' (-c * g₁ y) y := fun y ↦ by
    convert (hasDerivAt_sin_affine ω β y).const_mul (-ω) using 1
    dsimp [g₁, θ]; rw [← hωsq]; ring
  have hg₂'d : ∀ y, HasDerivAt g₂' (-c * g₂ y) y := fun y ↦ by
    convert hasDerivAt_cos_affine ω β y using 1; dsimp [g₂, θ]; rw [← hωsq]; field_simp [hω]
  have hW1 := wronskian_const hab hfc hf'c hfd hf'd
    (continuous_iff_continuousAt.mpr fun y ↦ (hg₁d y).continuousAt)
    (continuous_iff_continuousAt.mpr fun y ↦ (hg₁'d y).continuousAt) hg₁d hg₁'d hx₀ hx
  have hW2 := wronskian_const hab hfc hf'c hfd hf'd
    (continuous_iff_continuousAt.mpr fun y ↦ (hg₂d y).continuousAt)
    (continuous_iff_continuousAt.mpr fun y ↦ (hg₂'d y).continuousAt) hg₂d hg₂'d hx₀ hx
  have hθ0 : θ x₀ = 0 := by dsimp [θ, β]; ring
  simp only [g₁, g₁', g₂, g₂', hθ0, Complex.cos_zero, Complex.sin_zero, mul_zero, zero_div,
    mul_one, sub_zero, zero_sub] at hW1 hW2
  have hW2' : ω * f x * Complex.cos (θ x) - f' x * Complex.sin (θ x) = ω * f x₀ := by
    rw [← hW2]; field_simp [hω]
  have htrig := Complex.sin_sq_add_cos_sq (θ x); simp only [hθ x]
  refine ⟨?_, ?_⟩
  · have hm : ω * (f x * (Complex.sin (θ x) ^ 2 + Complex.cos (θ x) ^ 2)) =
        ω * (f x₀ * Complex.cos (θ x)) + f' x₀ * Complex.sin (θ x) := by
      linear_combination Complex.cos (θ x) * hW2' - Complex.sin (θ x) * hW1
    rw [htrig, mul_one] at hm
    calc f x = (ω * f x) / ω := by field_simp [hω]
      _ = f x₀ * Complex.cos (θ x) + f' x₀ * Complex.sin (θ x) / ω := by rw [hm]; field_simp [hω]
  · have hc : f' x * (Complex.sin (θ x) ^ 2 + Complex.cos (θ x) ^ 2) =
        -f x₀ * ω * Complex.sin (θ x) + f' x₀ * Complex.cos (θ x) := by
      linear_combination -Complex.sin (θ x) * hW2' - Complex.cos (θ x) * hW1
    simpa [htrig] using hc

private lemma ode_uniqueness_on_Icc {f f' : ℝ → ℂ} {c : ℂ} {a b x₀ : ℝ} (hab : a < b)
    (hx₀ : x₀ ∈ Icc a b) (hfc : ContinuousOn f (Icc a b)) (hf'c : ContinuousOn f' (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hf'd : ∀ x ∈ Ioo a b, HasDerivAt f' (-c * f x) x)
    (hf0 : f x₀ = 0) (hf'0 : f' x₀ = 0) {x : ℝ} (hx : x ∈ Icc a b) : f x = 0 ∧ f' x = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hf'x : ∀ y ∈ Icc a b, f' y = 0 := fun y hy ↦ by
      rw [eqOn_const_of_hasDerivAt_zero hab hf'c (fun z hz ↦ by simpa using hf'd z hz) hy hx₀, hf'0]
    have hfx : f x = 0 := by
      rw [eqOn_const_of_hasDerivAt_zero hab hfc (fun z hz ↦ by
        have h := hfd z hz; rwa [hf'x z ⟨hz.1.le, hz.2.le⟩] at h) hx hx₀, hf0]
    exact ⟨hfx, hf'x x hx⟩
  · have hω : Complex.sqrt c ≠ 0 := fun h ↦ hc (by simpa [h] using (Complex.sq_sqrt c).symm)
    obtain ⟨h1, h2⟩ := ode_formula_of_sq_eq a b x₀ hab hω (Complex.sq_sqrt c)
      hx₀ hfc hf'c hfd hf'd hx
    simp only [hf0, hf'0, zero_mul, neg_zero, zero_div, add_zero] at h1 h2; exact ⟨h1, h2⟩

/-! ### 4. Energy Identity, Real-Part Positivity, and Strict Dissipativity -/

private lemma eqOn_zero_of_integral_norm_sq_eq_zero {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hint : ∫ x in a..b, ‖f x‖ ^ 2 = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  by_contra! hne; rcases hne with ⟨c, hc, hfc⟩
  have hpos := intervalIntegral.integral_pos hab (hf.norm.pow 2)
    (fun _ _ ↦ sq_nonneg _) ⟨c, hc, sq_pos_of_pos (norm_pos_iff.mpr hfc)⟩
  simp only [Pi.pow_apply] at hpos; linarith

private lemma deriv_eq_of_mem_three_open {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ φ' : ℝ → ℂ}
    (hm : 0 < m) (hℏ : 0 < ℏ) (hsol : IsWellSolution L a m ℏ Γ₀ E φ φ')
    {x : ℝ} (hx : x ∈ Ioo (-L) (-a) ∪ Ioo (-a) a ∪ Ioo a L) :
    HasDerivAt φ' (((wellPotential a Γ₀ x - E) / ((ℏ : ℂ) ^ 2 / (2 * (m : ℂ)))) * φ x) x := by
  obtain ⟨hd, heq⟩ := hsol.2.2.2.2.2 x hx; have hc0 := kin_ne_zero hm hℏ
  have hval : deriv φ' x = ((wellPotential a Γ₀ x - E) / ((ℏ : ℂ) ^ 2 / (2 * (m : ℂ)))) * φ x := by
    rw [div_mul_eq_mul_div, eq_div_iff hc0]; linear_combination -heq
  rw [← hval]; exact hd.hasDerivAt

private lemma integral_add_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L a : ℝ} (ha : 0 < a) (haL : a < L) {g : ℝ → E} (hg : ContinuousOn g (Icc (-L) L)) :
    (∫ x in (-L)..(-a), g x) + (∫ x in (-a)..a, g x) + (∫ x in a..L, g x) =
      ∫ x in (-L)..L, g x := by
  have hi : ∀ u v, Icc u v ⊆ Icc (-L) L → u ≤ v → IntervalIntegrable g volume u v :=
    fun _ _ hs huv ↦ (hg.mono hs).intervalIntegrable_of_Icc huv
  rw [intervalIntegral.integral_add_adjacent_intervals
      (hi (-L) (-a) (fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩) (by linarith))
      (hi (-a) a (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by linarith)),
    intervalIntegral.integral_add_adjacent_intervals
      (hi (-L) a (fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩) (by linarith))
      (hi a L (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩) haL.le)]

private lemma ibp_piece {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ φ' : ℝ → ℂ} {u v : ℝ} {V₀ : ℂ}
    (huv : u ≤ v) (hsub : Icc u v ⊆ Icc (-L) L) (hsub_open : Ioo u v ⊆ Ioo (-L) L)
    (hm : 0 < m) (hℏ : 0 < ℏ) (hsol : IsWellSolution L a m ℏ Γ₀ E φ φ')
    (hpiece : ∀ x ∈ Ioo u v,
      x ∈ Ioo (-L) (-a) ∪ Ioo (-a) a ∪ Ioo a L ∧ wellPotential a Γ₀ x = V₀) :
    ((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) * (∫ x in u..v, star (φ' x) * φ' x) +
        V₀ * (∫ x in u..v, star (φ x) * φ x) =
      ((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) * (star (φ v) * φ' v - star (φ u) * φ' u) +
        E * (∫ x in u..v, star (φ x) * φ x) := by
  let ckin : ℂ := (ℏ : ℂ) ^ 2 / (2 * (m : ℂ)); have hc0 : ckin ≠ 0 := kin_ne_zero hm hℏ
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by rw [uIcc_of_le huv]; exact (hsol.1.mono hsub).star)
    (by rw [uIcc_of_le huv]; exact hsol.2.1.mono hsub)
    (fun x hx ↦ by
      rw [min_eq_left huv, max_eq_right huv] at hx; exact (hsol.2.2.1 x (hsub_open hx)).star)
    (fun x hx ↦ by
      rw [min_eq_left huv, max_eq_right huv] at hx; obtain ⟨hx3, hV⟩ := hpiece x hx
      have hd := deriv_eq_of_mem_three_open hm hℏ hsol hx3; rwa [hV] at hd)
    ((hsol.2.1.mono hsub).star.intervalIntegrable_of_Icc huv)
    (((hsol.1.mono hsub).const_mul ((V₀ - E) / ckin)).intervalIntegrable_of_Icc huv)
  dsimp only [Pi.star_apply] at hibp
  have hcongr : ∫ x in u..v, star (φ x) * (((V₀ - E) / ckin) * φ x) =
      ((V₀ - E) / ckin) * ∫ x in u..v, star (φ x) * φ x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcongr] at hibp
  have hmul := congrArg (fun z ↦ -ckin * z) hibp
  have hleft : -ckin * (((V₀ - E) / ckin) * ∫ x in u..v, star (φ x) * φ x) =
      (E - V₀) * ∫ x in u..v, star (φ x) * φ x := by field_simp [hc0]; ring
  rw [hleft] at hmul; linear_combination -hmul

private lemma energy_identity {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ φ' : ℝ → ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hsol : IsWellSolution L a m ℏ Γ₀ E φ φ') :
    (((ℏ ^ 2 / (2 * m) : ℝ) : ℂ)) * ((∫ x in (-L)..L, ‖φ' x‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * (Γ₀ : ℂ) * ((∫ x in (-a)..a, ‖φ x‖ ^ 2 : ℝ) : ℂ) =
      E * ((∫ x in (-L)..L, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := ibp_piece (u := -L) (v := -a) (V₀ := 0) (by linarith)
    (fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩) (fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩) hm hℏ hsol
    fun _ hx ↦ ⟨Or.inl (Or.inl hx), wellPotential_of_mem_Icc_left ⟨hx.1.le, hx.2.le⟩⟩
  have h2 := ibp_piece (u := -a) (v := a) (V₀ := -(Complex.I * (Γ₀ : ℂ))) (by linarith)
    (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) hm hℏ hsol
    fun _ hx ↦ ⟨Or.inl (Or.inr hx), wellPotential_of_mem_Ioo hx⟩
  have h3 := ibp_piece (u := a) (v := L) (V₀ := 0) (by linarith)
    (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩) (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩) hm hℏ hsol
    fun _ hx ↦ ⟨Or.inr hx, wellPotential_of_mem_Icc_right ⟨hx.1.le, hx.2.le⟩⟩
  have hadd_φ := integral_add_three ha haL (hsol.1.star.mul hsol.1)
  have hadd_φ' := integral_add_three ha haL (hsol.2.1.star.mul hsol.2.1)
  simp only [Pi.mul_apply, Pi.star_apply] at hadd_φ hadd_φ'
  have hsum : ((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) * (∫ x in (-L)..L, star (φ' x) * φ' x) -
      Complex.I * (Γ₀ : ℂ) * (∫ x in (-a)..a, star (φ x) * φ x) =
      E * (∫ x in (-L)..L, star (φ x) * φ x) := by
    have hcomb := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    simp only [zero_mul, add_zero] at hcomb; rw [← hadd_φ, ← hadd_φ']
    have hbdry : ((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) *
        (star (φ L) * φ' L - star (φ (-L)) * φ' (-L)) = 0 := by
      simp [hsol.2.2.2.1, hsol.2.2.2.2.1]
    linear_combination hcomb + hbdry
  have hofReal : ∀ (g : ℝ → ℂ) (u v : ℝ), u ≤ v → ContinuousOn g (Icc u v) →
      ∫ x in u..v, star (g x) * g x = ((∫ x in u..v, ‖g x‖ ^ 2 : ℝ) : ℂ) := fun g u v huv hcg ↦ by
    have hc : ∫ x in u..v, star (g x) * g x = ∫ x in u..v, Complex.ofRealCLM (‖g x‖ ^ 2) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        simpa [Complex.ofRealCLM_apply] using Complex.conj_mul' (g x)
    have hi : IntervalIntegrable (fun x ↦ ‖g x‖ ^ 2) volume u v :=
      (hcg.norm.pow 2).intervalIntegrable_of_Icc huv
    rw [hc, Complex.ofRealCLM.intervalIntegral_comp_comm hi]; rfl
  rw [hofReal φ' (-L) L (by linarith) hsol.2.1,
    hofReal φ (-a) a (by linarith)
      (hsol.1.mono fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩),
    hofReal φ (-L) L (by linarith) hsol.1] at hsum
  simpa [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul] using hsum

private lemma eigenpair_deriv_eq_zero_at_boundary_of_eqOn {f f' : ℝ → ℂ} {u v b : ℝ} (huv : u < v)
    (hb : b ∈ Icc u v) (hf : ∀ x ∈ Ioo u v, f x = 0) (hd : ∀ x ∈ Ioo u v, HasDerivAt f (f' x) x)
    (hc' : ContinuousOn f' (Icc u v)) : f' b = 0 := by
  have hf'0 : ∀ x ∈ Ioo u v, f' x = 0 := fun x hx ↦ (hd x hx).unique
    ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hf))
  have : NeBot (𝓝[Ioo u v] b) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo huv.ne])
  exact tendsto_nhds_unique ((hc' b hb).mono_left (nhdsWithin_mono b Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hf'0 x hx).symm))

private lemma ode_piece_deriv {L a m ℏ Γ₀ : ℝ} {E V₀ c : ℂ} {φ φ' : ℝ → ℂ}
    (hm : 0 < m) (hℏ : 0 < ℏ) (hsol : IsWellSolution L a m ℏ Γ₀ E φ φ')
    {S : Set ℝ} (hS : S ⊆ Ioo (-L) (-a) ∪ Ioo (-a) a ∪ Ioo a L)
    (hV : ∀ x ∈ S, wellPotential a Γ₀ x = V₀) (hceq : 2 * (m : ℂ) * (E - V₀) / (ℏ : ℂ) ^ 2 = c) :
    ∀ x ∈ S, HasDerivAt φ' (-c * φ x) x := fun x hx ↦ by
  have h := deriv_eq_of_mem_three_open hm hℏ hsol (hS hx); rw [hV x hx] at h
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hℏ' : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  convert h using 1; rw [← hceq]; field_simp [hm', hℏ']; ring

private lemma ode_zero_of_zero_on_a {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ φ' : ℝ → ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hsol : IsWellSolution L a m ℏ Γ₀ E φ φ') (h0 : φ a = 0) (h0' : φ' a = 0) :
    ∀ x ∈ Icc (-L) L, φ x = 0 := by
  have hmid : ∀ x ∈ Icc (-a) a, φ x = 0 ∧ φ' x = 0 := fun x hx ↦
    ode_uniqueness_on_Icc (by linarith) ⟨by linarith, le_rfl⟩
      (hsol.1.mono fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (hsol.2.1.mono fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (fun y hy ↦ hsol.2.2.1 y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (ode_piece_deriv hm hℏ hsol (fun _ hy ↦ Or.inl (Or.inr hy))
        (fun _ hy ↦ wellPotential_of_mem_Ioo hy) rfl) h0 h0' hx
  obtain ⟨hna0, hna0'⟩ := hmid (-a) ⟨le_rfl, by linarith⟩
  intro x hx
  rcases le_or_gt x (-a) with hx1 | hx1
  · exact (ode_uniqueness_on_Icc (by linarith) ⟨by linarith, le_rfl⟩
      (hsol.1.mono fun _ hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
      (hsol.2.1.mono fun _ hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
      (fun y hy ↦ hsol.2.2.1 y ⟨hy.1, by linarith [hy.2]⟩)
      (ode_piece_deriv hm hℏ hsol (fun _ hy ↦ Or.inl (Or.inl hy))
        (fun _ hy ↦ wellPotential_of_mem_Icc_left ⟨hy.1.le, hy.2.le⟩) rfl)
      hna0 hna0' ⟨hx.1, hx1⟩).1
  · rcases le_or_gt x a with hx2 | hx2
    · exact (hmid x ⟨hx1.le, hx2⟩).1
    · exact (ode_uniqueness_on_Icc haL ⟨le_rfl, haL.le⟩
        (hsol.1.mono fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩)
        (hsol.2.1.mono fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩)
        (fun y hy ↦ hsol.2.2.1 y ⟨by linarith [hy.1], hy.2⟩)
        (ode_piece_deriv hm hℏ hsol (fun _ hy ↦ Or.inr hy)
          (fun _ hy ↦ wellPotential_of_mem_Icc_right ⟨hy.1.le, hy.2.le⟩) rfl)
        h0 h0' ⟨hx2.le, hx.2⟩).1

private lemma integral_norm_sq_bounds {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ φ' : ℝ → ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hsol : IsWellSolution L a m ℏ Γ₀ E φ φ') (hne : ∃ x ∈ Icc (-L) L, φ x ≠ 0) :
    0 < (∫ x in (-a)..a, ‖φ x‖ ^ 2) ∧
      (∫ x in (-a)..a, ‖φ x‖ ^ 2) < (∫ x in (-L)..L, ‖φ x‖ ^ 2) := by
  have hpos : ∀ (u v : ℝ), u < v → Icc u v ⊆ Icc (-L) L → Ioo u v ⊆ Ioo (-L) L →
      a ∈ Icc u v → 0 < ∫ x in u..v, ‖φ x‖ ^ 2 := fun u v huv hsub hopen ha_mem ↦ by
    refine lt_of_le_of_ne (intervalIntegral.integral_nonneg huv.le fun _ _ ↦ sq_nonneg _) fun h ↦ ?_
    have h0 := eqOn_zero_of_integral_norm_sq_eq_zero huv (hsol.1.mono hsub) h.symm
    have ha0' := eigenpair_deriv_eq_zero_at_boundary_of_eqOn huv ha_mem
      (fun y hy ↦ h0 y ⟨hy.1.le, hy.2.le⟩) (fun y hy ↦ hsol.2.2.1 y (hopen hy)) (hsol.2.1.mono hsub)
    rcases hne with ⟨c, hc, hfc⟩
    exact hfc (ode_zero_of_zero_on_a ha haL hm hℏ hsol (h0 a ha_mem) ha0' c hc)
  have hin := hpos (-a) a (by linarith) (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) ⟨by linarith, le_rfl⟩
  have hr := hpos a L haL (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)
    (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩) ⟨le_rfl, haL.le⟩
  have hl : 0 ≤ ∫ x in (-L)..(-a), ‖φ x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hadd := integral_add_three ha haL (hsol.1.norm.pow 2)
  simp only [Pi.pow_apply] at hadd; exact ⟨hin, by linarith⟩

/-- Every square-well eigenpair has strictly positive real energy part `E.re > 0`. -/
theorem re_energy_pos_of_isSquareWellEigenpair {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ : ℝ → ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hφ : IsSquareWellEigenpair L a m ℏ Γ₀ E φ) : 0 < E.re := by
  rcases hφ with ⟨φ', hsol, x₀, hx₀, hne⟩
  have hre := congrArg Complex.re (energy_identity ha haL hm hℏ hsol)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, zero_mul, sub_self] at hre
  obtain ⟨hin, hlt⟩ := integral_norm_sq_bounds ha haL hm hℏ hsol ⟨x₀, hx₀, hne⟩
  have hall : 0 < ∫ x in (-L)..L, ‖φ x‖ ^ 2 := hin.trans hlt
  have hkin_nn : 0 ≤ ∫ x in (-L)..L, ‖φ' x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hcoef : 0 < ℏ ^ 2 / (2 * m) := by positivity
  by_contra! hle
  have hkin0 : ∫ x in (-L)..L, ‖φ' x‖ ^ 2 = 0 := by nlinarith
  have hφ'0 := eqOn_zero_of_integral_norm_sq_eq_zero (by linarith) hsol.2.1 hkin0
  have hconst := eqOn_const_of_hasDerivAt_zero (by linarith) hsol.1
    (fun y hy ↦ by have h := hsol.2.2.1 y hy; rwa [hφ'0 y ⟨hy.1.le, hy.2.le⟩] at h)
    hx₀ ⟨le_rfl, by linarith⟩
  rw [hsol.2.2.2.1] at hconst; exact hne hconst

private lemma energy_im_bounds {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ : ℝ → ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hφ : IsSquareWellEigenpair L a m ℏ Γ₀ E φ) :
    0 < (∫ x in (-a)..a, ‖φ x‖ ^ 2) ∧
      (∫ x in (-a)..a, ‖φ x‖ ^ 2) < (∫ x in (-L)..L, ‖φ x‖ ^ 2) ∧
      E.im * (∫ x in (-L)..L, ‖φ x‖ ^ 2) = -Γ₀ * (∫ x in (-a)..a, ‖φ x‖ ^ 2) := by
  rcases hφ with ⟨φ', hsol, hne⟩
  have him := congrArg Complex.im (energy_identity ha haL hm hℏ hsol)
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, add_zero, one_mul, zero_sub] at him
  obtain ⟨hin, hlt⟩ := integral_norm_sq_bounds ha haL hm hℏ hsol hne
  exact ⟨hin, hlt, by linarith⟩

/-- Strict dissipativity: when `0 < Γ₀`, every eigenenergy satisfies `E.im < 0`. -/
theorem im_energy_neg_of_isSquareWellEigenpair {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ : ℝ → ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) (hΓ : 0 < Γ₀)
    (hφ : IsSquareWellEigenpair L a m ℏ Γ₀ E φ) : E.im < 0 := by
  obtain ⟨_, _, _⟩ := energy_im_bounds ha haL hm hℏ hφ; nlinarith

/-- Lower bound on the imaginary part of every eigenenergy: `-Γ₀ < E.im` when `0 < Γ₀`. -/
theorem neg_absorbing_lt_im_energy_of_isSquareWellEigenpair {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ : ℝ → ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) (hΓ : 0 < Γ₀)
    (hφ : IsSquareWellEigenpair L a m ℏ Γ₀ E φ) : -Γ₀ < E.im := by
  obtain ⟨_, _, _⟩ := energy_im_bounds ha haL hm hℏ hφ; nlinarith

/-! ### 5. Wave Numbers, Quantization Conditions, and Branch Independence -/

/-- Outer wave number `k = √(2 m E) / ℏ` in the zero-potential regions. -/
noncomputable def waveNumber (m ℏ : ℝ) (E : ℂ) : ℂ := Complex.sqrt (2 * (m : ℂ) * E) / (ℏ : ℂ)

/-- Unapplied defining identity for `waveNumber`. -/
theorem waveNumber_def (m ℏ : ℝ) :
    waveNumber m ℏ = fun E ↦ Complex.sqrt (2 * (m : ℂ) * E) / (ℏ : ℂ) := by rfl

/-- Pointwise defining identity for `waveNumber`. -/
theorem waveNumber_apply (m ℏ : ℝ) (E : ℂ) :
    waveNumber m ℏ E = Complex.sqrt (2 * (m : ℂ) * E) / (ℏ : ℂ) := by rfl

@[simp] theorem waveNumber_zero (m ℏ : ℝ) : waveNumber m ℏ 0 = 0 := by simp [waveNumber_apply]

/-- Squared identity `(waveNumber m ℏ E)^2 = 2 m E / ℏ^2`. -/
theorem waveNumber_sq (m ℏ : ℝ) (E : ℂ) :
    waveNumber m ℏ E ^ 2 = 2 * (m : ℂ) * E / (ℏ : ℂ) ^ 2 := by
  rw [waveNumber_apply, div_pow, Complex.sq_sqrt]

/-- Nonvanishing of `waveNumber` when `m > 0`, `ℏ > 0`, and `E ≠ 0`. -/
theorem waveNumber_ne_zero {m ℏ : ℝ} {E : ℂ} (hm : 0 < m) (hℏ : 0 < ℏ) (hE : E ≠ 0) :
    waveNumber m ℏ E ≠ 0 := by
  intro h; have hsq : waveNumber m ℏ E ^ 2 = 0 := by simp [h]
  rw [waveNumber_sq] at hsq
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hℏ' : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  exact hE (by simpa [hm'] using (div_eq_zero_iff.mp hsq).resolve_right (pow_ne_zero 2 hℏ'))

/-- Inner wave number `k̃ = √(2 m (E + i Γ₀)) / ℏ` in `(-a, a)`. -/
noncomputable def innerWaveNumber (m ℏ Γ₀ : ℝ) (E : ℂ) : ℂ :=
  Complex.sqrt (2 * (m : ℂ) * (E + Complex.I * (Γ₀ : ℂ))) / (ℏ : ℂ)

/-- Unapplied defining identity for `innerWaveNumber`. -/
theorem innerWaveNumber_def (m ℏ Γ₀ : ℝ) :
    innerWaveNumber m ℏ Γ₀ =
      fun E ↦ Complex.sqrt (2 * (m : ℂ) * (E + Complex.I * (Γ₀ : ℂ))) / (ℏ : ℂ) := by rfl

/-- Pointwise defining identity for `innerWaveNumber`. -/
theorem innerWaveNumber_apply (m ℏ Γ₀ : ℝ) (E : ℂ) :
    innerWaveNumber m ℏ Γ₀ E =
      Complex.sqrt (2 * (m : ℂ) * (E + Complex.I * (Γ₀ : ℂ))) / (ℏ : ℂ) := by rfl

@[simp] theorem innerWaveNumber_absorbing (m ℏ Γ₀ : ℝ) :
    innerWaveNumber m ℏ Γ₀ (-(Complex.I * (Γ₀ : ℂ))) = 0 := by simp [innerWaveNumber_apply]

/-- Squared identity `(innerWaveNumber m ℏ Γ₀ E)^2 = 2 m (E + i Γ₀) / ℏ^2`. -/
theorem innerWaveNumber_sq (m ℏ Γ₀ : ℝ) (E : ℂ) :
    innerWaveNumber m ℏ Γ₀ E ^ 2 = 2 * (m : ℂ) * (E + Complex.I * (Γ₀ : ℂ)) / (ℏ : ℂ) ^ 2 := by
  rw [innerWaveNumber_apply, div_pow, Complex.sq_sqrt]

/-- Nonvanishing of `innerWaveNumber` when `m > 0`, `ℏ > 0`, and `E ≠ -I * Γ₀`. -/
theorem innerWaveNumber_ne_zero {m ℏ Γ₀ : ℝ} {E : ℂ} (hm : 0 < m) (hℏ : 0 < ℏ)
    (hE : E ≠ -Complex.I * (Γ₀ : ℂ)) : innerWaveNumber m ℏ Γ₀ E ≠ 0 := by
  intro h; have hsq : innerWaveNumber m ℏ Γ₀ E ^ 2 = 0 := by simp [h]
  rw [innerWaveNumber_sq] at hsq
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hℏ' : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  have hsum : E + Complex.I * (Γ₀ : ℂ) = 0 := by
    simpa [hm'] using (div_eq_zero_iff.mp hsq).resolve_right (pow_ne_zero 2 hℏ')
  exact hE (by linear_combination hsum)

/-- Quantization condition for even eigenfunctions in the absorbing square well. -/
noncomputable def evenQuantCond (L a m ℏ Γ₀ : ℝ) (E : ℂ) : Prop :=
  let k := waveNumber m ℏ E; let kt := innerWaveNumber m ℏ Γ₀ E
  k * Complex.cos (((L - a : ℝ) : ℂ) * k) * Complex.cos ((a : ℂ) * kt) =
    kt * Complex.sin ((a : ℂ) * kt) * Complex.sin (((L - a : ℝ) : ℂ) * k)

/-- Unfolding equivalence for `evenQuantCond`. -/
theorem evenQuantCond_iff (L a m ℏ Γ₀ : ℝ) (E : ℂ) :
    evenQuantCond L a m ℏ Γ₀ E ↔
      waveNumber m ℏ E * Complex.cos (((L - a : ℝ) : ℂ) * waveNumber m ℏ E) *
          Complex.cos ((a : ℂ) * innerWaveNumber m ℏ Γ₀ E) =
        innerWaveNumber m ℏ Γ₀ E * Complex.sin ((a : ℂ) * innerWaveNumber m ℏ Γ₀ E) *
          Complex.sin (((L - a : ℝ) : ℂ) * waveNumber m ℏ E) := by rfl

@[simp] theorem evenQuantCond_zero (L a m ℏ Γ₀ : ℝ) : evenQuantCond L a m ℏ Γ₀ 0 := by
  simp [evenQuantCond_iff]

/-- Quantization condition for odd eigenfunctions in the absorbing square well. -/
noncomputable def oddQuantCond (L a m ℏ Γ₀ : ℝ) (E : ℂ) : Prop :=
  let k := waveNumber m ℏ E; let kt := innerWaveNumber m ℏ Γ₀ E
  k * Complex.cos (((L - a : ℝ) : ℂ) * k) * Complex.sin ((a : ℂ) * kt) =
    -kt * Complex.cos ((a : ℂ) * kt) * Complex.sin (((L - a : ℝ) : ℂ) * k)

/-- Unfolding equivalence for `oddQuantCond`. -/
theorem oddQuantCond_iff (L a m ℏ Γ₀ : ℝ) (E : ℂ) :
    oddQuantCond L a m ℏ Γ₀ E ↔
      waveNumber m ℏ E * Complex.cos (((L - a : ℝ) : ℂ) * waveNumber m ℏ E) *
          Complex.sin ((a : ℂ) * innerWaveNumber m ℏ Γ₀ E) =
        -innerWaveNumber m ℏ Γ₀ E * Complex.cos ((a : ℂ) * innerWaveNumber m ℏ Γ₀ E) *
          Complex.sin (((L - a : ℝ) : ℂ) * waveNumber m ℏ E) := by rfl

@[simp] theorem oddQuantCond_zero (L a m ℏ Γ₀ : ℝ) : oddQuantCond L a m ℏ Γ₀ 0 := by
  simp [oddQuantCond_iff]

@[simp] theorem oddQuantCond_absorbing (L a m ℏ Γ₀ : ℝ) :
    oddQuantCond L a m ℏ Γ₀ (-(Complex.I * (Γ₀ : ℂ))) := by simp [oddQuantCond_iff]

/-- Branch independence of `evenQuantCond`. -/
theorem evenQuantCond_iff_of_sq_eq {L a m ℏ Γ₀ : ℝ} {E k kt : ℂ}
    (hk : k ^ 2 = 2 * (m : ℂ) * E / (ℏ : ℂ) ^ 2)
    (hkt : kt ^ 2 = 2 * (m : ℂ) * (E + Complex.I * (Γ₀ : ℂ)) / (ℏ : ℂ) ^ 2) :
    evenQuantCond L a m ℏ Γ₀ E ↔
      k * Complex.cos (((L - a : ℝ) : ℂ) * k) * Complex.cos ((a : ℂ) * kt) =
        kt * Complex.sin ((a : ℂ) * kt) * Complex.sin (((L - a : ℝ) : ℂ) * k) := by
  rw [evenQuantCond_iff]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hk.trans (waveNumber_sq m ℏ E).symm) with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (hkt.trans (innerWaveNumber_sq m ℏ Γ₀ E).symm) with rfl | rfl <;>
    simp [mul_neg, Complex.cos_neg, Complex.sin_neg]

/-- Branch independence of `oddQuantCond`. -/
theorem oddQuantCond_iff_of_sq_eq {L a m ℏ Γ₀ : ℝ} {E k kt : ℂ}
    (hk : k ^ 2 = 2 * (m : ℂ) * E / (ℏ : ℂ) ^ 2)
    (hkt : kt ^ 2 = 2 * (m : ℂ) * (E + Complex.I * (Γ₀ : ℂ)) / (ℏ : ℂ) ^ 2) :
    oddQuantCond L a m ℏ Γ₀ E ↔
      k * Complex.cos (((L - a : ℝ) : ℂ) * k) * Complex.sin ((a : ℂ) * kt) =
        -kt * Complex.cos ((a : ℂ) * kt) * Complex.sin (((L - a : ℝ) : ℂ) * k) := by
  rw [oddQuantCond_iff]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hk.trans (waveNumber_sq m ℏ E).symm) with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (hkt.trans (innerWaveNumber_sq m ℏ Γ₀ E).symm) with rfl | rfl <;>
    simp only [mul_neg, neg_mul, Complex.cos_neg, Complex.sin_neg, neg_neg] <;>
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-! ### 6. Exact Equivalence with Quantization Conditions and Boundary Cases -/

private lemma hasDerivAt_ite_le {f f' g g' : ℝ → ℂ} (b : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hf' : Continuous f') (hg' : Continuous g') (hfg : f b = g b) (hfg' : f' b = g' b) :
    (∀ x, HasDerivAt (fun y ↦ if y ≤ b then f y else g y) (if x ≤ b then f' x else g' x) x) ∧
    Continuous (fun y ↦ if y ≤ b then f' y else g' y) := by
  have hL : ∀ {u v : ℝ → ℂ} {y : ℝ}, y ≤ b → (if y ≤ b then u y else v y) = u y :=
    fun hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
  have hR : ∀ {u v : ℝ → ℂ} {y : ℝ}, ¬y ≤ b → (if y ≤ b then u y else v y) = v y :=
    fun hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy
  have hGe : ∀ {u v : ℝ → ℂ} {y : ℝ}, u b = v b → b ≤ y →
      (if y ≤ b then u y else v y) = v y := fun huv hy ↦ by
    split_ifs with h
    · exact (le_antisymm h hy) ▸ huv
    · rfl
  refine ⟨fun x ↦ ?_, hf'.if_le hg' continuous_id continuous_const fun _ h ↦ h ▸ hfg'⟩
  rcases lt_trichotomy x b with hx | rfl | hx
  · exact ((hf x).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx)
      fun _ hy ↦ hL hy.le)).congr_deriv (hL hx.le).symm
  · have hu := ((hf x).hasDerivWithinAt (s := Iic x) |>.congr
      (fun _ hy ↦ hL hy) (hL le_rfl)).union (by
      rw [hfg']; exact (hg x).hasDerivWithinAt (s := Ici x) |>.congr
        (fun _ hy ↦ hGe hfg hy) (hGe hfg le_rfl))
    rw [Iic_union_Ici] at hu; simpa [hL le_rfl] using hasDerivWithinAt_univ.mp hu
  · exact ((hg x).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx)
      fun _ hy ↦ hR hy.not_ge)).congr_deriv (hR hx.not_ge).symm

private lemma not_all_zero_sin_affine {C α β : ℂ} {u v : ℝ} (huv : u < v)
    (hC : C ≠ 0) (hα : α ≠ 0) : ∃ x ∈ Ioo u v, C * Complex.sin (α * (x : ℂ) + β) ≠ 0 := by
  by_contra! hall
  have hx₀ : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hzero : ∀ x ∈ Ioo u v, Complex.sin (α * (x : ℂ) + β) = 0 :=
    fun x hx ↦ (mul_eq_zero.mp (hall x hx)).resolve_left hC
  have hcos : Complex.cos (α * (((u + v) / 2 : ℝ) : ℂ) + β) = 0 :=
    (mul_eq_zero.mp ((hasDerivAt_sin_affine α β ((u + v) / 2)).unique
      ((hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx₀) hzero)))).resolve_left hα
  have htrig := Complex.sin_sq_add_cos_sq (α * (((u + v) / 2 : ℝ) : ℂ) + β)
  rw [hzero ((u + v) / 2) hx₀, hcos] at htrig; norm_num at htrig

private lemma exists_nonzero_pair_of_det_eq {k θ v₁ v₂ : ℂ} (hk0 : k ≠ 0)
    (hdet : k * Complex.cos θ * v₁ = v₂ * Complex.sin θ) :
    ∃ A C : ℂ, (A ≠ 0 ∨ C ≠ 0) ∧
      A * v₁ = C * Complex.sin θ ∧ A * v₂ = C * (k * Complex.cos θ) := by
  by_cases hs0 : Complex.sin θ = 0
  · have htrig := Complex.sin_sq_add_cos_sq θ
    have hcne : Complex.cos θ ≠ 0 := fun h ↦ by rw [hs0, h] at htrig; norm_num at htrig
    exact ⟨k * Complex.cos θ, v₂, Or.inl (mul_ne_zero hk0 hcne),
      by linear_combination hdet, by ring⟩
  · exact ⟨Complex.sin θ, v₁, Or.inl hs0, by ring, by linear_combination -hdet⟩

private lemma build_well_eigenpair {L a m ℏ Γ₀ : ℝ} {E k kt s C : ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) (hk0 : k ≠ 0)
    (hk : k ^ 2 = 2 * (m : ℂ) * E / (ℏ : ℂ) ^ 2)
    (hkt : kt ^ 2 = 2 * (m : ℂ) * (E + Complex.I * (Γ₀ : ℂ)) / (ℏ : ℂ) ^ 2) (hs : s ^ 2 = 1)
    {f_in f_in' : ℝ → ℂ} (hin_d : ∀ x, HasDerivAt f_in (f_in' x) x)
    (hin_dd : ∀ x, HasDerivAt f_in' (-(kt ^ 2) * f_in x) x)
    (hin_symm : ∀ x, f_in (-x) = s * f_in x) (hin'_symm : ∀ x, f_in' (-x) = -(s * f_in' x))
    (hmatch : f_in a = C * Complex.sin (((L - a : ℝ) : ℂ) * k))
    (hmatch' : f_in' a = -C * k * Complex.cos (((L - a : ℝ) : ℂ) * k))
    (hne_or : (∃ x ∈ Ioo (-a) a, f_in x ≠ 0) ∨ C ≠ 0) :
    ∃ φ : ℝ → ℂ, IsSquareWellEigenpair L a m ℏ Γ₀ E φ ∧ ∀ x, φ (-x) = s * φ x := by
  let f_out : ℝ → ℂ := fun x ↦ C * Complex.sin ((-k) * (x : ℂ) + k * (L : ℂ))
  let f_out' : ℝ → ℂ := fun x ↦ -C * k * Complex.cos ((-k) * (x : ℂ) + k * (L : ℂ))
  have hm_out : ∀ y : ℝ, (-k) * (y : ℂ) + k * (L : ℂ) = k * ((L : ℂ) - (y : ℂ)) := fun _ ↦ by ring
  have hout_d : ∀ x, HasDerivAt f_out (f_out' x) x := fun x ↦ by
    convert (hasDerivAt_sin_affine (-k) (k * (L : ℂ)) x).const_mul C using 1; dsimp [f_out']; ring
  have hout_dd : ∀ x, HasDerivAt f_out' (-(k ^ 2) * f_out x) x := fun x ↦ by
    convert (hasDerivAt_cos_affine (-k) (k * (L : ℂ)) x).const_mul (-C * k) using 1
    dsimp [f_out]; ring
  have hma : f_in a = f_out a := by
    rw [hmatch]; dsimp [f_out]; rw [hm_out a, Complex.ofReal_sub, mul_comm ((L : ℂ) - (a : ℂ)) k]
  have hma' : f_in' a = f_out' a := by
    rw [hmatch']; dsimp [f_out']; rw [hm_out a, Complex.ofReal_sub, mul_comm ((L : ℂ) - (a : ℂ)) k]
  have hL : f_out L = 0 := by dsimp [f_out]; rw [hm_out L]; simp
  let h := fun x ↦ if x ≤ a then f_in x else f_out x
  let h' := fun x ↦ if x ≤ a then f_in' x else f_out' x
  let fL := fun x ↦ s * f_out (-x); let fL' := fun x ↦ -(s * f_out' (-x))
  obtain ⟨hh_d, hh'_c⟩ := hasDerivAt_ite_le a hin_d hout_d
    (continuous_iff_continuousAt.mpr fun x ↦ (hin_dd x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x ↦ (hout_dd x).continuousAt) hma hma'
  have hLd : ∀ x, HasDerivAt fL (fL' x) x := fun x ↦ by
    convert ((hout_d (-x)).scomp x (hasDerivAt_neg x)).const_mul s using 1
    · rfl
    · dsimp [fL']; push_cast; ring
  have hLdd : ∀ x, HasDerivAt fL' (-(k ^ 2) * fL x) x := fun x ↦ by
    convert (((hout_dd (-x)).scomp x (hasDerivAt_neg x)).const_mul s).neg using 1
    · rfl
    · dsimp [fL]; push_cast; ring
  obtain ⟨hφ_d, hφ'_c⟩ := hasDerivAt_ite_le (-a) hLd hh_d
    (continuous_iff_continuousAt.mpr fun x ↦ (hLdd x).continuousAt) hh'_c
    (by dsimp [fL, h]; rw [ite_eq_left_iff.mpr (absurd (show -a ≤ a by linarith) ·),
      neg_neg, hin_symm a, hma])
    (by dsimp [fL', h']; rw [ite_eq_left_iff.mpr (absurd (show -a ≤ a by linarith) ·),
      neg_neg, hin'_symm a, hma'])
  let φ := fun x ↦ if x ≤ -a then fL x else h x
  let φ' := fun x ↦ if x ≤ -a then fL' x else h' x
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hℏ' : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  have hode : ∀ x ∈ Ioo (-L) (-a) ∪ Ioo (-a) a ∪ Ioo a L, DifferentiableAt ℝ φ' x ∧
      -((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv φ' x + wellPotential a Γ₀ x * φ x = E * φ x := by
    rintro x ((hx | hx) | hx)
    · have hdd : HasDerivAt φ' (-(k ^ 2) * fL x) x := (hLdd x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx.2) fun y hy ↦ by
          dsimp [φ']; split_ifs <;> first | rfl | linarith [hy.out])
      refine ⟨hdd.differentiableAt, ?_⟩
      rw [hdd.deriv, wellPotential_of_mem_Icc_left ⟨hx.1.le, hx.2.le⟩]
      dsimp [φ]; rw [ite_eq_left_iff.mpr (absurd hx.2.le ·), hk]; field_simp [hm', hℏ']; ring
    · have hdd : HasDerivAt φ' (-(kt ^ 2) * f_in x) x := (hin_dd x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
          dsimp [φ', h']; split_ifs <;> first | rfl | linarith [hy.1, hy.2])
      refine ⟨hdd.differentiableAt, ?_⟩; rw [hdd.deriv, wellPotential_of_mem_Ioo hx]
      dsimp [φ, h]; split_ifs <;> try linarith [hx.1, hx.2]
      rw [hkt]; field_simp [hm', hℏ']; ring
    · have hdd : HasDerivAt φ' (-(k ^ 2) * f_out x) x := (hout_dd x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx.1) fun y hy ↦ by
          dsimp [φ', h']; split_ifs <;> first | rfl | linarith [hy.out])
      refine ⟨hdd.differentiableAt, ?_⟩
      rw [hdd.deriv, wellPotential_of_mem_Icc_right ⟨hx.1.le, hx.2.le⟩]
      dsimp [φ, h]; split_ifs <;> try linarith [hx.1]
      rw [hk]; field_simp [hm', hℏ']; ring
  have hne : ∃ x ∈ Icc (-L) L, φ x ≠ 0 := by
    rcases hne_or with ⟨x, hx, hfx⟩ | hC
    · refine ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      dsimp [φ, h]; split_ifs <;> first | exact hfx | linarith [hx.1, hx.2]
    · obtain ⟨x, hx, hfx⟩ := not_all_zero_sin_affine haL hC (neg_ne_zero.mpr hk0)
      refine ⟨x, ⟨by linarith [hx.1], hx.2.le⟩, ?_⟩
      dsimp [φ, h]; split_ifs <;> first | exact hfx | linarith [hx.1]
  have hparity : ∀ x, φ (-x) = s * φ x := fun x ↦ by
    dsimp [φ, h, fL]
    rcases lt_trichotomy x (-a) with hlt | rfl | hgt
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hlt.le]
      rw [← mul_assoc, ← sq, hs, one_mul]
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_left le_rfl,
        neg_neg, hma, ← mul_assoc, ← sq, hs, one_mul]
    · rcases lt_trichotomy x a with hlt' | rfl | hgt'
      · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_right hgt.not_ge,
          ite_eq_left hlt'.le, hin_symm]
      · rw [ite_eq_left le_rfl, neg_neg, ite_eq_right (by linarith), ite_eq_left le_rfl, hma]
      · rw [ite_eq_left (by linarith), neg_neg, ite_eq_right (by linarith),
          ite_eq_right hgt'.not_ge]
  exact ⟨φ, ⟨φ', ⟨(continuous_iff_continuousAt.mpr fun x ↦ (hφ_d x).continuousAt).continuousOn,
    hφ'_c.continuousOn, fun x _ ↦ hφ_d x,
    by dsimp [φ, fL]; split_ifs <;> first | simp [hL] | linarith,
    by dsimp [φ, h]; split_ifs <;> first | exact hL | linarith, hode⟩, hne⟩, hparity⟩

private lemma eigenpair_right_matching {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ φ' : ℝ → ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) (hE0 : E ≠ 0)
    (hsol : IsWellSolution L a m ℏ Γ₀ E φ φ') :
    let k := waveNumber m ℏ E
    ∃ C : ℂ, φ a = C * Complex.sin (((L - a : ℝ) : ℂ) * k) ∧
      φ' a = -C * k * Complex.cos (((L - a : ℝ) : ℂ) * k) := by
  let k := waveNumber m ℏ E; have hk0 : k ≠ 0 := waveNumber_ne_zero hm hℏ hE0
  have hsub : Icc a L ⊆ Icc (-L) L := fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨hR, hR'⟩ := ode_formula_of_sq_eq a L L haL hk0 (waveNumber_sq m ℏ E) ⟨haL.le, le_rfl⟩
    (hsol.1.mono hsub) (hsol.2.1.mono hsub) (fun y hy ↦ hsol.2.2.1 y ⟨by linarith [hy.1], hy.2⟩)
    (ode_piece_deriv hm hℏ hsol (fun _ hy ↦ Or.inr hy)
      (fun _ hy ↦ wellPotential_of_mem_Icc_right ⟨hy.1.le, hy.2.le⟩) (by ring))
    (x := a) ⟨le_rfl, haL.le⟩
  simp only [hsol.2.2.2.2.1, zero_mul, zero_add] at hR hR'
  have hsin : Complex.sin (k * ((a : ℂ) - (L : ℂ))) =
      -Complex.sin (k * ((L : ℂ) - (a : ℂ))) := by rw [← Complex.sin_neg]; congr 1; ring
  have hcos : Complex.cos (k * ((a : ℂ) - (L : ℂ))) =
      Complex.cos (k * ((L : ℂ) - (a : ℂ))) := by rw [← Complex.cos_neg]; congr 1; ring
  refine ⟨-φ' L / k, ?_, ?_⟩
  · dsimp only [k] at hR ⊢; rw [hR, Complex.ofReal_sub, mul_comm ((L : ℂ) - (a : ℂ)) k, hsin]
    field_simp [hk0]
  · rw [hR', Complex.ofReal_sub, mul_comm ((L : ℂ) - (a : ℂ)) (waveNumber m ℏ E), hcos]
    simp only [neg_zero, zero_mul, zero_add]
    have hk0' : waveNumber m ℏ E ≠ 0 := hk0
    change (φ' L * Complex.cos (k * ((L : ℂ) - (a : ℂ)))) =
      -(-φ' L / waveNumber m ℏ E) * waveNumber m ℏ E *
        Complex.cos (waveNumber m ℏ E * ((L : ℂ) - (a : ℂ)))
    dsimp only [k]; field_simp [hk0']

private lemma eigenpair_center_values {L a m ℏ Γ₀ : ℝ} {E : ℂ} {φ φ' : ℝ → ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) (hEabs : E ≠ -Complex.I * (Γ₀ : ℂ))
    (hsol : IsWellSolution L a m ℏ Γ₀ E φ φ') :
    let kt := innerWaveNumber m ℏ Γ₀ E
    φ a = φ 0 * Complex.cos ((a : ℂ) * kt) + φ' 0 * Complex.sin ((a : ℂ) * kt) / kt ∧
    φ' a = -φ 0 * kt * Complex.sin ((a : ℂ) * kt) + φ' 0 * Complex.cos ((a : ℂ) * kt) := by
  have hsub : Icc (-a) a ⊆ Icc (-L) L := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hv, hv'⟩ := ode_formula_of_sq_eq (-a) a 0 (by linarith)
    (innerWaveNumber_ne_zero hm hℏ hEabs) (innerWaveNumber_sq m ℏ Γ₀ E)
    ⟨by linarith, by linarith⟩ (hsol.1.mono hsub) (hsol.2.1.mono hsub)
    (fun y hy ↦ hsol.2.2.1 y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (ode_piece_deriv hm hℏ hsol (fun _ hy ↦ Or.inl (Or.inr hy))
      (fun _ hy ↦ wellPotential_of_mem_Ioo hy) (by ring)) (x := a) ⟨by linarith, le_rfl⟩
  simpa [Complex.ofReal_zero, sub_zero, mul_comm (a : ℂ) _] using And.intro hv hv'

/-- Exact equivalence between existence of an even eigenpair at energy `E ≠ 0, -I * Γ₀` and
the even quantization condition. -/
theorem exists_even_eigenpair_iff_evenQuantCond {L a m ℏ Γ₀ : ℝ} {E : ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hE0 : E ≠ 0) (hEabs : E ≠ -Complex.I * (Γ₀ : ℂ)) :
    (∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ E φ ∧ ∀ x, φ (-x) = φ x) ↔
      evenQuantCond L a m ℏ Γ₀ E := by
  let k := waveNumber m ℏ E; let kt := innerWaveNumber m ℏ Γ₀ E
  have hk0 := waveNumber_ne_zero hm hℏ hE0
  constructor
  · rintro ⟨φ, ⟨φ', hsol, x₀, hx₀, hne⟩, heven⟩
    have h0' : φ' 0 = 0 := by
      have hd0 := hsol.2.2.1 0 ⟨by linarith, by linarith⟩
      have hd0n : HasDerivAt φ (-φ' 0) 0 := by
        convert (show HasDerivAt φ (φ' 0) (-0) by simpa using hd0).scomp
          (0 : ℝ) (hasDerivAt_neg 0) using 1
        · ext y; exact (heven y).symm
        · simp [neg_smul]
      linear_combination (hd0.unique hd0n) / 2
    obtain ⟨ha_v, ha'_v⟩ := eigenpair_center_values ha haL hm hℏ hEabs hsol
    rw [h0'] at ha_v ha'_v; simp only [zero_mul, zero_div, add_zero] at ha_v ha'_v
    have hφ0_ne : φ 0 ≠ 0 := fun h0 ↦ hne (ode_zero_of_zero_on_a ha haL hm hℏ hsol
      (by rw [h0, zero_mul] at ha_v; exact ha_v)
      (by rw [h0, neg_zero, zero_mul, zero_mul] at ha'_v; exact ha'_v) x₀ hx₀)
    obtain ⟨C, hCa, hCa'⟩ := eigenpair_right_matching ha haL hm hℏ hE0 hsol
    have h1 : φ 0 * Complex.cos ((a : ℂ) * kt) = C * Complex.sin (((L - a : ℝ) : ℂ) * k) :=
      ha_v.symm.trans hCa
    have h2 : -φ 0 * kt * Complex.sin ((a : ℂ) * kt) =
        -C * k * Complex.cos (((L - a : ℝ) : ℂ) * k) := ha'_v.symm.trans hCa'
    have hprod : φ 0 * (k * Complex.cos (((L - a : ℝ) : ℂ) * k) * Complex.cos ((a : ℂ) * kt) -
        kt * Complex.sin ((a : ℂ) * kt) * Complex.sin (((L - a : ℝ) : ℂ) * k)) = 0 := by
      linear_combination k * Complex.cos (((L - a : ℝ) : ℂ) * k) * h1 +
        Complex.sin (((L - a : ℝ) : ℂ) * k) * h2
    rw [evenQuantCond_iff]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hφ0_ne)
  · intro hquant; rw [evenQuantCond_iff] at hquant
    obtain ⟨A, C, hAC, hm1, hm2⟩ := exists_nonzero_pair_of_det_eq hk0
      (show k * Complex.cos (((L - a : ℝ) : ℂ) * k) * Complex.cos ((a : ℂ) * kt) =
        (kt * Complex.sin ((a : ℂ) * kt)) * Complex.sin (((L - a : ℝ) : ℂ) * k) by
        linear_combination hquant)
    obtain ⟨φ, hsol, hpar⟩ := build_well_eigenpair (s := 1)
      (f_in := fun x ↦ A * Complex.cos (kt * (x : ℂ)))
      (f_in' := fun x ↦ -A * kt * Complex.sin (kt * (x : ℂ)))
      ha haL hm hℏ hk0 (waveNumber_sq m ℏ E) (innerWaveNumber_sq m ℏ Γ₀ E) (one_pow 2)
      (fun x ↦ by convert (hasDerivAt_cos_mul kt x).const_mul A using 1; ring)
      (fun x ↦ by convert (hasDerivAt_sin_mul kt x).const_mul (-A * kt) using 1; ring)
      (fun x ↦ by simp [mul_neg, Complex.cos_neg])
      (fun x ↦ by simp [mul_neg, Complex.sin_neg])
      (by simpa [mul_comm (a : ℂ) kt] using hm1)
      (by rw [mul_comm kt (a : ℂ)]; linear_combination -hm2)
      (hAC.imp (fun hA ↦ ⟨0, ⟨by linarith, ha⟩, by simp [hA]⟩) id)
    exact ⟨φ, hsol, fun x ↦ by simpa using hpar x⟩

/-- Exact equivalence between existence of an odd eigenpair at energy `E ≠ 0, -I * Γ₀` and
the odd quantization condition. -/
theorem exists_odd_eigenpair_iff_oddQuantCond {L a m ℏ Γ₀ : ℝ} {E : ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hE0 : E ≠ 0) (hEabs : E ≠ -Complex.I * (Γ₀ : ℂ)) :
    (∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ E φ ∧ ∀ x, φ (-x) = -φ x) ↔
      oddQuantCond L a m ℏ Γ₀ E := by
  let k := waveNumber m ℏ E; let kt := innerWaveNumber m ℏ Γ₀ E
  have hk0 : k ≠ 0 := waveNumber_ne_zero hm hℏ hE0
  have hkt0 : kt ≠ 0 := innerWaveNumber_ne_zero hm hℏ hEabs
  constructor
  · rintro ⟨φ, ⟨φ', hsol, x₀, hx₀, hne⟩, hodd⟩
    have h0 : φ 0 = 0 := by have h := hodd 0; simp only [neg_zero] at h; linear_combination h / 2
    obtain ⟨ha_v, ha'_v⟩ := eigenpair_center_values ha haL hm hℏ hEabs hsol
    rw [h0] at ha_v ha'_v; simp only [zero_mul, neg_zero, zero_add] at ha_v ha'_v
    have hφ'0_ne : φ' 0 ≠ 0 := fun h0' ↦ hne (ode_zero_of_zero_on_a ha haL hm hℏ hsol
      (by rw [h0', zero_mul, zero_div] at ha_v; exact ha_v)
      (by rw [h0', zero_mul] at ha'_v; exact ha'_v) x₀ hx₀)
    obtain ⟨C, hCa, hCa'⟩ := eigenpair_right_matching ha haL hm hℏ hE0 hsol
    let A := φ' 0 / kt
    have h1 : A * Complex.sin ((a : ℂ) * kt) = C * Complex.sin (((L - a : ℝ) : ℂ) * k) := by
      rw [← hCa, ha_v]; dsimp [A]; ring
    have h2 : A * kt * Complex.cos ((a : ℂ) * kt) =
        -C * k * Complex.cos (((L - a : ℝ) : ℂ) * k) := by
      rw [← hCa', ha'_v]; dsimp only [A]; rw [mul_comm (a : ℂ) kt]; field_simp [hkt0]
    have hprod : A * (k * Complex.cos (((L - a : ℝ) : ℂ) * k) * Complex.sin ((a : ℂ) * kt) +
        kt * Complex.cos ((a : ℂ) * kt) * Complex.sin (((L - a : ℝ) : ℂ) * k)) = 0 := by
      linear_combination k * Complex.cos (((L - a : ℝ) : ℂ) * k) * h1 +
        Complex.sin (((L - a : ℝ) : ℂ) * k) * h2
    rw [oddQuantCond_iff]
    linear_combination (mul_eq_zero.mp hprod).resolve_left (div_ne_zero hφ'0_ne hkt0)
  · intro hquant; rw [oddQuantCond_iff] at hquant
    obtain ⟨A, C, hAC, hm1, hm2⟩ := exists_nonzero_pair_of_det_eq hk0
      (show k * Complex.cos (((L - a : ℝ) : ℂ) * k) * Complex.sin ((a : ℂ) * kt) =
        (-kt * Complex.cos ((a : ℂ) * kt)) * Complex.sin (((L - a : ℝ) : ℂ) * k) by
        linear_combination hquant)
    obtain ⟨φ, hsol, hpar⟩ := build_well_eigenpair (s := -1)
      (f_in := fun x ↦ A * Complex.sin (kt * (x : ℂ)))
      (f_in' := fun x ↦ A * kt * Complex.cos (kt * (x : ℂ)))
      ha haL hm hℏ hk0 (waveNumber_sq m ℏ E) (innerWaveNumber_sq m ℏ Γ₀ E) (by norm_num)
      (fun x ↦ by convert (hasDerivAt_sin_mul kt x).const_mul A using 1; ring)
      (fun x ↦ by convert (hasDerivAt_cos_mul kt x).const_mul (A * kt) using 1; ring)
      (fun x ↦ by simp [mul_neg, Complex.sin_neg])
      (fun x ↦ by simp [mul_neg, Complex.cos_neg])
      (by simpa [mul_comm (a : ℂ) kt] using hm1)
      (by rw [mul_comm kt (a : ℂ)]; linear_combination -hm2)
      (hAC.imp (fun hA ↦ by
        obtain ⟨x, hx, hfx⟩ := not_all_zero_sin_affine (β := 0) ha hA hkt0
        exact ⟨x, ⟨by linarith [hx.1], hx.2⟩, by simpa using hfx⟩) id)
    exact ⟨φ, hsol, fun x ↦ by simpa using hpar x⟩

/-- Exact equivalence between existence of any square-well eigenpair at `E ≠ 0, -I * Γ₀` and the
disjunction of `evenQuantCond` and `oddQuantCond`. -/
theorem exists_eigenpair_iff_quantCond {L a m ℏ Γ₀ : ℝ} {E : ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hE0 : E ≠ 0) (hEabs : E ≠ -Complex.I * (Γ₀ : ℂ)) :
    (∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ E φ) ↔
      evenQuantCond L a m ℏ Γ₀ E ∨ oddQuantCond L a m ℏ Γ₀ E := by
  constructor
  · rintro ⟨φ, hφ⟩
    rcases exists_even_or_odd_isSquareWellEigenpair hφ with ⟨he, hp⟩ | ⟨ho, hp⟩
    · exact Or.inl ((exists_even_eigenpair_iff_evenQuantCond ha haL hm hℏ hE0 hEabs).mp ⟨_, he, hp⟩)
    · exact Or.inr ((exists_odd_eigenpair_iff_oddQuantCond ha haL hm hℏ hE0 hEabs).mp ⟨_, ho, hp⟩)
  · rintro (he | ho)
    · obtain ⟨φ, hφ, _⟩ := (exists_even_eigenpair_iff_evenQuantCond ha haL hm hℏ hE0 hEabs).mpr he
      exact ⟨φ, hφ⟩
    · obtain ⟨φ, hφ, _⟩ := (exists_odd_eigenpair_iff_oddQuantCond ha haL hm hℏ hE0 hEabs).mpr ho
      exact ⟨φ, hφ⟩

/-- Boundary case `E = 0`: no even eigenpair exists at zero energy. -/
theorem exists_even_eigenpair_zero_iff {L a m ℏ Γ₀ : ℝ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) :
    (∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ 0 φ ∧ ∀ x, φ (-x) = φ x) ↔ False :=
  iff_false_intro fun ⟨_, hφ, _⟩ ↦
    (re_energy_pos_of_isSquareWellEigenpair ha haL hm hℏ hφ).ne' Complex.zero_re

/-- Boundary case `E = 0`: no odd eigenpair exists at zero energy. -/
theorem exists_odd_eigenpair_zero_iff {L a m ℏ Γ₀ : ℝ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) :
    (∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ 0 φ ∧ ∀ x, φ (-x) = -φ x) ↔ False :=
  iff_false_intro fun ⟨_, hφ, _⟩ ↦
    (re_energy_pos_of_isSquareWellEigenpair ha haL hm hℏ hφ).ne' Complex.zero_re

/-- Boundary case `E = -I * Γ₀`: no even eigenpair exists at `-I * Γ₀`. -/
theorem exists_even_eigenpair_absorbing_iff {L a m ℏ Γ₀ : ℝ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) :
    (∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ (-Complex.I * (Γ₀ : ℂ)) φ ∧
        ∀ x, φ (-x) = φ x) ↔ False :=
  iff_false_intro fun ⟨_, hφ, _⟩ ↦
    (re_energy_pos_of_isSquareWellEigenpair ha haL hm hℏ hφ).ne' (by simp)

/-- Boundary case `E = -I * Γ₀`: no odd eigenpair exists at `-I * Γ₀`. -/
theorem exists_odd_eigenpair_absorbing_iff {L a m ℏ Γ₀ : ℝ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) :
    (∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ (-Complex.I * (Γ₀ : ℂ)) φ ∧
        ∀ x, φ (-x) = -φ x) ↔ False :=
  iff_false_intro fun ⟨_, hφ, _⟩ ↦
    (re_energy_pos_of_isSquareWellEigenpair ha haL hm hℏ hφ).ne' (by simp)

/-- Full spectral characterization across all `E : ℂ`. -/
theorem exists_eigenpair_iff_quantCond_ne {L a m ℏ Γ₀ : ℝ} {E : ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) :
    (∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ E φ) ↔
      E ≠ 0 ∧ E ≠ -Complex.I * (Γ₀ : ℂ) ∧
        (evenQuantCond L a m ℏ Γ₀ E ∨ oddQuantCond L a m ℏ Γ₀ E) := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hre := re_energy_pos_of_isSquareWellEigenpair ha haL hm hℏ hφ
    have hE0 : E ≠ 0 := fun h ↦ by simp [h] at hre
    have hEabs : E ≠ -Complex.I * (Γ₀ : ℂ) := fun h ↦ by simp [h] at hre
    exact ⟨hE0, hEabs, (exists_eigenpair_iff_quantCond ha haL hm hℏ hE0 hEabs).mp ⟨φ, hφ⟩⟩
  · rintro ⟨hE0, hEabs, hq⟩
    exact (exists_eigenpair_iff_quantCond ha haL hm hℏ hE0 hEabs).mpr hq

end Papers.arxiv_2608_16545
