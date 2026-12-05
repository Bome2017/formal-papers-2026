module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. Shikakhwa, "The Vector and Canonical
   Components of the Momentum Operator in 3D Euclidean Space Spanned by General Curvilinear
   Coordinates", arXiv:2606.24572 (v1), https://arxiv.org/abs/2606.24572, DOI:
   https://doi.org/10.1088/1361-6404/ae68c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.MetricFrame
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Quantum Momentum, Laplacian, and Symmetrized Operators in Curvilinear Coordinates

Complex vector calculus, weighted $L^2(\sqrt{g}\,\mathrm{d}q)$ sesquilinear pairings, quantum
differential operators (full momentum $\vec{p}$, naive vector components $\vec{p}_a$, Hermitian
vector components $\vec{p}_a^{\,H}$, canonical scalar momenta $p_a^H$, Laplace--Beltrami
operator $\Delta$, and Hamiltonian $H$), symmetrized projections, and operator commutators on
`EuclideanSpace ℝ (Fin D)` for the formalization of `arXiv:2606.24572v1`.

## Main declarations

* `Papers.arxiv_2606_24572.toComplexVec`, `Papers.arxiv_2606_24572.conjVec`,
  `Papers.arxiv_2606_24572.complexDot`: complexification and conjugation on
  `EuclideanSpace ℂ (Fin D)`.
* `Papers.arxiv_2606_24572.curvilinearInner`,
  `Papers.arxiv_2606_24572.curvilinearVecInnerLeft`,
  `Papers.arxiv_2606_24572.curvilinearVecInnerRight`: volume-weighted inner product and
  vector-valued sesquilinear pairings.
* `Papers.arxiv_2606_24572.momVec`, `Papers.arxiv_2606_24572.naiveMomVecComp`,
  `Papers.arxiv_2606_24572.hermitianMomVecComp`, `Papers.arxiv_2606_24572.symDeriv`,
  `Papers.arxiv_2606_24572.canonMom`, `Papers.arxiv_2606_24572.naiveScalarMom`,
  `Papers.arxiv_2606_24572.laplaceBeltramiCoord`, `Papers.arxiv_2606_24572.hamiltonian`.
* `Papers.arxiv_2606_24572.symVecScalarOp`, `Papers.arxiv_2606_24572.symDotProj`,
  `Papers.arxiv_2606_24572.scalarComm`, `Papers.arxiv_2606_24572.scalarVecComm`,
  `Papers.arxiv_2606_24572.vecScalarComm`.

## Source correspondence

* `pedagogical_momentum_GCC_arxiv.tex` (`arXiv:2606.24572v1`):
  - Eqs. (`canonical momentum`), (`Leaf definition`), (`6`),
    (`not hermitian`)--(`non-vanishing CR2`), and Appendices A.1--A.3: curvilinear quantum
    differential operators, weighted pairings, symmetrized vector-scalar operators, projections,
    and commutators.

## Formalization Notes

None in this operator-framework module; compiled source discrepancies are documented in
`README.md#formalization-notes`.
-/

public section

open scoped Matrix InnerProductSpace Topology ContDiff
open MeasureTheory PaperLib

namespace Papers.arxiv_2606_24572

/-! ### Complex vector algebra and calculus on EuclideanSpace -/

section ComplexVectorCalculus

variable {D : ℕ}

/-- Embed a real Euclidean vector into `EuclideanSpace ℂ (Fin D)` componentwise. -/
noncomputable def toComplexVec (v : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  WithLp.toLp 2 (fun m ↦ (v m : ℂ))

theorem toComplexVec_def (v : EuclideanSpace ℝ (Fin D)) :
    toComplexVec v = WithLp.toLp 2 (fun m ↦ (v m : ℂ)) := (rfl)

@[simp]
theorem toComplexVec_apply (v : EuclideanSpace ℝ (Fin D)) (m : Fin D) :
    toComplexVec v m = (v m : ℂ) := (rfl)

/-- Continuous `ℝ`-linear map realizing `toComplexVec`. -/
noncomputable def toComplexVecCLM (D : ℕ) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℂ (Fin D) where
  toFun := toComplexVec
  map_add' u v := by ext m; simp
  map_smul' c u := by ext m; simp
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m ↦
    Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) m).continuous)

@[simp]
theorem toComplexVecCLM_apply (v : EuclideanSpace ℝ (Fin D)) :
    toComplexVecCLM D v = toComplexVec v := (rfl)

@[simp]
theorem toComplexVec_zero : toComplexVec (0 : EuclideanSpace ℝ (Fin D)) = 0 := by
  ext m; simp

@[simp]
theorem toComplexVec_neg (v : EuclideanSpace ℝ (Fin D)) :
    toComplexVec (-v) = -toComplexVec v := by
  ext m; simp

@[simp]
theorem toComplexVec_add (u v : EuclideanSpace ℝ (Fin D)) :
    toComplexVec (u + v) = toComplexVec u + toComplexVec v := by
  ext m; simp

@[simp]
theorem toComplexVec_sub (u v : EuclideanSpace ℝ (Fin D)) :
    toComplexVec (u - v) = toComplexVec u - toComplexVec v := by
  ext m; simp

@[simp]
theorem toComplexVec_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    toComplexVec (c • v) = (c : ℂ) • toComplexVec v := by
  ext m; simp

theorem toComplexVec_sum {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin D)) :
    toComplexVec (∑ i ∈ s, f i) = ∑ i ∈ s, toComplexVec (f i) :=
  map_sum (toComplexVecCLM D) f s

/-- Componentwise complex conjugation on `EuclideanSpace ℂ (Fin D)`. -/
noncomputable def conjVec (v : EuclideanSpace ℂ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  WithLp.toLp 2 (fun m ↦ star (v m))

theorem conjVec_def (v : EuclideanSpace ℂ (Fin D)) :
    conjVec v = WithLp.toLp 2 (fun m ↦ star (v m)) := (rfl)

@[simp]
theorem conjVec_apply (v : EuclideanSpace ℂ (Fin D)) (m : Fin D) :
    conjVec v m = star (v m) := (rfl)

@[simp]
theorem conjVec_toComplexVec (v : EuclideanSpace ℝ (Fin D)) :
    conjVec (toComplexVec v) = toComplexVec v := by
  ext m; simp

@[simp]
theorem conjVec_zero : conjVec (0 : EuclideanSpace ℂ (Fin D)) = 0 := by
  ext m; simp

@[simp]
theorem conjVec_add (u v : EuclideanSpace ℂ (Fin D)) :
    conjVec (u + v) = conjVec u + conjVec v := by
  ext m; simp

@[simp]
theorem conjVec_smul (c : ℂ) (v : EuclideanSpace ℂ (Fin D)) :
    conjVec (c • v) = star c • conjVec v := by
  ext m; simp

theorem conjVec_sum {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℂ (Fin D)) :
    conjVec (∑ i ∈ s, f i) = ∑ i ∈ s, conjVec (f i) := by
  ext m
  have h1 : (conjVec (∑ i ∈ s, f i)) m = star ((∑ i ∈ s, f i) m) := rfl
  have h2 : (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m :=
    congrArg (fun g : Fin D → ℂ ↦ g m) (map_sum (EuclideanSpace.equiv (Fin D) ℂ).toLinearMap f s)
    |>.trans (Finset.sum_apply m s _)
  have h3 : (∑ i ∈ s, conjVec (f i)) m = ∑ i ∈ s, star (f i m) :=
    congrArg (fun g : Fin D → ℂ ↦ g m)
      (map_sum (EuclideanSpace.equiv (Fin D) ℂ).toLinearMap (fun i ↦ conjVec (f i)) s)
    |>.trans (Finset.sum_apply m s _)
  rw [h1, h2, h3, star_sum]

/-- Continuous `ℝ`-linear map realizing `conjVec`. -/
noncomputable def conjVecCLM (D : ℕ) :
    EuclideanSpace ℂ (Fin D) →L[ℝ] EuclideanSpace ℂ (Fin D) where
  toFun := conjVec
  map_add' := conjVec_add
  map_smul' c v := by ext m; simp
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m ↦
    continuous_star.comp (EuclideanSpace.proj (𝕜 := ℂ) m).continuous)

@[simp]
theorem conjVecCLM_apply (v : EuclideanSpace ℂ (Fin D)) :
    conjVecCLM D v = conjVec v := (rfl)

/-- Bilinear Cartesian dot product on `EuclideanSpace ℂ (Fin D)`: `∑ m, u m * v m`. -/
noncomputable def complexDot (u v : EuclideanSpace ℂ (Fin D)) : ℂ :=
  ∑ m : Fin D, u m * v m

theorem complexDot_def (u v : EuclideanSpace ℂ (Fin D)) :
    complexDot u v = ∑ m : Fin D, u m * v m := (rfl)

@[simp]
theorem complexDot_toComplexVec (u v : EuclideanSpace ℝ (Fin D)) :
    complexDot (toComplexVec u) (toComplexVec v) = (⟪u, v⟫_ℝ : ℂ) := by
  simp only [complexDot_def, toComplexVec_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

theorem complexDot_comm (u v : EuclideanSpace ℂ (Fin D)) :
    complexDot u v = complexDot v u := by
  simp only [complexDot_def]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

@[simp]
theorem complexDot_smul_left (c : ℂ) (u v : EuclideanSpace ℂ (Fin D)) :
    complexDot (c • u) v = c * complexDot u v := by
  simp only [complexDot_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

@[simp]
theorem complexDot_smul_right (c : ℂ) (u v : EuclideanSpace ℂ (Fin D)) :
    complexDot u (c • v) = c * complexDot u v := by
  rw [complexDot_comm, complexDot_smul_left, complexDot_comm]

@[simp]
theorem complexDot_add_left (u₁ u₂ v : EuclideanSpace ℂ (Fin D)) :
    complexDot (u₁ + u₂) v = complexDot u₁ v + complexDot u₂ v := by
  simp only [complexDot_def, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

@[simp]
theorem complexDot_add_right (u v₁ v₂ : EuclideanSpace ℂ (Fin D)) :
    complexDot u (v₁ + v₂) = complexDot u v₁ + complexDot u v₂ := by
  rw [complexDot_comm, complexDot_add_left, complexDot_comm u v₁, complexDot_comm u v₂]

@[simp]
theorem complexDot_zero_left (v : EuclideanSpace ℂ (Fin D)) : complexDot 0 v = 0 := by
  simp [complexDot_def]

@[simp]
theorem complexDot_zero_right (u : EuclideanSpace ℂ (Fin D)) : complexDot u 0 = 0 := by
  simp [complexDot_def]

theorem complexDot_sum_left {ι : Type*} (s : Finset ι) (u : ι → EuclideanSpace ℂ (Fin D))
    (v : EuclideanSpace ℂ (Fin D)) :
    complexDot (∑ i ∈ s, u i) v = ∑ i ∈ s, complexDot (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, complexDot_add_left, ih, Finset.sum_insert hi]

theorem complexDot_sum_right {ι : Type*} (s : Finset ι) (u : EuclideanSpace ℂ (Fin D))
    (v : ι → EuclideanSpace ℂ (Fin D)) :
    complexDot u (∑ i ∈ s, v i) = ∑ i ∈ s, complexDot u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, complexDot_add_right, ih, Finset.sum_insert hi]

private noncomputable def complexVecProj (m : Fin D) : EuclideanSpace ℂ (Fin D) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℂ) m).restrictScalars ℝ

/-- Componentwise evaluation of `TauCeti.coordinateDeriv [i]` for `EuclideanSpace ℂ (Fin D)`. -/
@[simp]
theorem coordinateDeriv_vecC_apply
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f q) (i m : Fin D) :
    TauCeti.coordinateDeriv [i] f q m = TauCeti.coordinateDeriv [i] (fun y ↦ f y m) q := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hcomp := ((complexVecProj m).hasFDerivAt.comp q hf.hasFDerivAt).fderiv
  have hfun : ((complexVecProj m : EuclideanSpace ℂ (Fin D) → ℂ) ∘ f) = fun y ↦ f y m := rfl
  rw [hfun] at hcomp
  rw [hcomp]
  rfl

/-- Componentwise `sum_apply` on `EuclideanSpace ℂ (Fin D)`. -/
theorem euclideanSpaceC_sum_apply {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℂ (Fin D)) (m : Fin D) :
    (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := by
  have h := congrArg (fun f : Fin D → ℂ ↦ f m)
    (map_sum (EuclideanSpace.equiv (Fin D) ℂ).toLinearMap g s)
  simp [Finset.sum_apply]

/-- Derivative of `toComplexVec ∘ u` along coordinate `i`. -/
theorem coordinateDeriv_toComplexVec
    {u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hu : DifferentiableAt ℝ u q) (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ toComplexVec (u y)) q =
      toComplexVec (TauCeti.coordinateDeriv [i] u q) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hcomp := ((toComplexVecCLM D).hasFDerivAt.comp q hu.hasFDerivAt).fderiv
  have hfun : ((toComplexVecCLM D : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)) ∘ u) =
      fun y ↦ toComplexVec (u y) := rfl
  rw [hfun] at hcomp
  rw [hcomp]
  rfl

/-- Derivative of `ofReal ∘ f` along coordinate `i`. -/
theorem coordinateDeriv_ofReal
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {q : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f q) (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ (f y : ℂ)) q =
      (Curvilinear.partialDeriv i f q : ℂ) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, Curvilinear.partialDeriv_eq_fderiv]
  have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp q hf.hasFDerivAt).fderiv
  have hfun : ((Complex.ofRealCLM : ℝ → ℂ) ∘ f) = fun y ↦ (f y : ℂ) := rfl
  rw [hfun] at hcomp
  rw [hcomp]
  rfl

/-- Derivative of `conjVec ∘ v` along coordinate `i`. -/
theorem coordinateDeriv_conjVec
    {v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hv : DifferentiableAt ℝ v q) (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ conjVec (v y)) q =
      conjVec (TauCeti.coordinateDeriv [i] v q) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hcomp := ((conjVecCLM D).hasFDerivAt.comp q hv.hasFDerivAt).fderiv
  have hfun : ((conjVecCLM D : EuclideanSpace ℂ (Fin D) → EuclideanSpace ℂ (Fin D)) ∘ v) =
      fun y ↦ conjVec (v y) := rfl
  rw [hfun] at hcomp
  rw [hcomp]
  rfl

/-- Derivative of `star ∘ f` along coordinate `i` for `f : E → ℂ`. -/
theorem coordinateDeriv_star
    {f : EuclideanSpace ℝ (Fin D) → ℂ} {q : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f q) (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ star (f y)) q =
      star (TauCeti.coordinateDeriv [i] f q) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hcomp := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp q hf.hasFDerivAt).fderiv
  have hfun : ((Complex.conjCLE.toContinuousLinearMap : ℂ → ℂ) ∘ f) = fun y ↦ star (f y) := rfl
  rw [hfun] at hcomp
  rw [hcomp]
  rfl

/-- `ℝ`-linearity of `TauCeti.coordinateDeriv [i]` for addition. -/
theorem coordinateDeriv_add {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : EuclideanSpace ℝ (Fin D) → A} {q : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ f y + g y) q =
      TauCeti.coordinateDeriv [i] f q + TauCeti.coordinateDeriv [i] g q := by
  simp only [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  change fderiv ℝ (f + g) q _ = _
  rw [fderiv_add hf hg, add_apply]

/-- `ℝ`-linearity of `TauCeti.coordinateDeriv [i]` for subtraction. -/
theorem coordinateDeriv_sub {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : EuclideanSpace ℝ (Fin D) → A} {q : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ f y - g y) q =
      TauCeti.coordinateDeriv [i] f q - TauCeti.coordinateDeriv [i] g q := by
  simp only [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  change fderiv ℝ (f - g) q _ = _
  rw [fderiv_sub hf hg, sub_apply]

/-- Constant scalar multiplication pulls out of `TauCeti.coordinateDeriv [i]` for `ℂ`-spaces. -/
theorem coordinateDeriv_const_smul_complex {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    (c : ℂ) {f : EuclideanSpace ℝ (Fin D) → A} {q : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f q) (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ c • f y) q =
      c • TauCeti.coordinateDeriv [i] f q := by
  let L : A →L[ℝ] A := (c • ContinuousLinearMap.id ℂ A).restrictScalars ℝ
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hcomp := (L.hasFDerivAt.comp q hf.hasFDerivAt).fderiv
  have hfun : ((L : A → A) ∘ f) = fun y ↦ c • f y := rfl
  rw [hfun] at hcomp
  rw [hcomp]
  rfl

/-- Constant function derivative vanishes. -/
theorem coordinateDeriv_const {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (c : A) (q : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun _ ↦ c) q = 0 := by
  simp [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

/-- Local congruence for `TauCeti.coordinateDeriv [i]`. -/
theorem coordinateDeriv_congr_eventuallyEq {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : EuclideanSpace ℝ (Fin D) → A} {q : EuclideanSpace ℝ (Fin D)}
    (h : f =ᶠ[nhds q] g) (i : Fin D) :
    TauCeti.coordinateDeriv [i] f q = TauCeti.coordinateDeriv [i] g q := by
  simp only [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, h.fderiv_eq]

/-- Product rule for `ℂ`-valued functions under `TauCeti.coordinateDeriv [i]`. -/
theorem coordinateDeriv_mul_complex
    {f g : EuclideanSpace ℝ (Fin D) → ℂ} {q : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ f y * g y) q =
      TauCeti.coordinateDeriv [i] f q * g q + f q * TauCeti.coordinateDeriv [i] g q := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).restrictScalars ℝ
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have h := (B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv
  have hev := congrArg
    (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] ℂ ↦ L (EuclideanSpace.single i 1)) h
  simpa [B, add_comm] using hev

/-- Product rule for `ℂ`-scalar times `A`-vector functions under `TauCeti.coordinateDeriv [i]`. -/
theorem coordinateDeriv_smul_complex {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    {f : EuclideanSpace ℝ (Fin D) → ℂ} {v : EuclideanSpace ℝ (Fin D) → A}
    {q : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f q) (hv : DifferentiableAt ℝ v q)
    (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ f y • v y) q =
      TauCeti.coordinateDeriv [i] f q • v q + f q • TauCeti.coordinateDeriv [i] v q := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have h := (hf.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  have hfun : (f • v) = fun y ↦ f y • v y := rfl
  rw [hfun] at h
  have hev0 := congrArg
    (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] A ↦ L (EuclideanSpace.single i 1)) h
  simpa [add_comm] using hev0

/-- Finite-sum linearity of `TauCeti.coordinateDeriv [i]`. -/
theorem coordinateDeriv_finset_sum {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {ι : Type*} (s : Finset ι) (F : ι → EuclideanSpace ℝ (Fin D) → A)
    {q : EuclideanSpace ℝ (Fin D)} (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) q) (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ ∑ k ∈ s, F k y) q =
      ∑ k ∈ s, TauCeti.coordinateDeriv [i] (F k) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact coordinateDeriv_const 0 q i
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hd1 := hF k (Finset.mem_insert_self k s)
    have hd2 : DifferentiableAt ℝ (fun y ↦ ∑ j ∈ s, F j y) q :=
      DifferentiableAt.fun_sum fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    rw [coordinateDeriv_add hd1 hd2 i, ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

/-- Product rule for `complexDot` under `TauCeti.coordinateDeriv [i]`. -/
theorem coordinateDeriv_complexDot
    {u v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hu : DifferentiableAt ℝ u q) (hv : DifferentiableAt ℝ v q)
    (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ complexDot (u y) (v y)) q =
      complexDot (TauCeti.coordinateDeriv [i] u q) (v q) +
        complexDot (u q) (TauCeti.coordinateDeriv [i] v q) := by
  have hu_m : ∀ m : Fin D, DifferentiableAt ℝ (fun y ↦ u y m) q := fun m ↦
    (complexVecProj m).differentiableAt.comp q hu
  have hv_m : ∀ m : Fin D, DifferentiableAt ℝ (fun y ↦ v y m) q := fun m ↦
    (complexVecProj m).differentiableAt.comp q hv
  have hsum_fn : (fun y ↦ complexDot (u y) (v y)) =
      fun y ↦ ∑ m : Fin D, u y m * v y m := by
    funext y; simp [complexDot_def]
  rw [hsum_fn, coordinateDeriv_finset_sum Finset.univ (fun m y ↦ u y m * v y m)
    (fun m _ ↦ (hu_m m).mul (hv_m m)) i]
  simp only [complexDot_def, coordinateDeriv_vecC_apply hu, coordinateDeriv_vecC_apply hv,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact coordinateDeriv_mul_complex (hu_m m) (hv_m m) i

/-- Schwarz symmetry of mixed second coordinate derivatives for `A`-valued functions. -/
theorem coordinateDeriv_comm {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : EuclideanSpace ℝ (Fin D) → A} {q : EuclideanSpace ℝ (Fin D)}
    (hf : ContDiffAt ℝ 2 f q) (i j : Fin D) :
    TauCeti.coordinateDeriv [i] (TauCeti.coordinateDeriv [j] f) q =
      TauCeti.coordinateDeriv [j] (TauCeti.coordinateDeriv [i] f) q := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hstep : ∀ a b : Fin D,
      TauCeti.coordinateDeriv [a] (TauCeti.coordinateDeriv [b] f) q =
        fderiv ℝ (fderiv ℝ f) q (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have hfun : TauCeti.coordinateDeriv [b] f =
        fun y ↦ fderiv ℝ f y (EuclideanSpace.single b 1) := by
      funext y; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfun]
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) q :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [hstep i j, hstep j i]
  exact hsymm.eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Differentiability of `TauCeti.coordinateDeriv [i] f` at `q` when `f` is `C²` at `q`. -/
theorem differentiableAt_coordinateDeriv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : EuclideanSpace ℝ (Fin D) → A} {q : EuclideanSpace ℝ (Fin D)}
    (hf : ContDiffAt ℝ 2 f q) (i : Fin D) :
    DifferentiableAt ℝ (TauCeti.coordinateDeriv [i] f) q := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfun : TauCeti.coordinateDeriv [i] f =
      fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) := by
    funext y; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [hfun]
  exact hfd.clm_apply (differentiableAt_const _)

/-- `toComplexVec` preserves differentiability at `q`. -/
theorem differentiableAt_toComplexVec
    {u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hu : DifferentiableAt ℝ u q) :
    DifferentiableAt ℝ (fun y ↦ toComplexVec (u y)) q :=
  (toComplexVecCLM D).differentiableAt.comp q hu

/-- `toComplexVec` preserves `C^n` regularity at `q`. -/
theorem contDiffAt_toComplexVec {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hu : ContDiffAt ℝ n u q) :
    ContDiffAt ℝ n (fun y ↦ toComplexVec (u y)) q :=
  (toComplexVecCLM D).contDiff.contDiffAt.comp q hu

/-- `complexDot` preserves differentiability at `q`. -/
theorem differentiableAt_complexDot
    {u v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hu : DifferentiableAt ℝ u q) (hv : DifferentiableAt ℝ v q) :
    DifferentiableAt ℝ (fun y ↦ complexDot (u y) (v y)) q := by
  have hfn : (fun y ↦ complexDot (u y) (v y)) = fun y ↦ ∑ m : Fin D, u y m * v y m := rfl
  rw [hfn]
  refine DifferentiableAt.fun_sum fun m _ ↦ ?_
  exact ((complexVecProj m).differentiableAt.comp q hu).mul
    ((complexVecProj m).differentiableAt.comp q hv)

/-- Derivative of `(f y : ℂ) • toComplexVec (u y)` along coordinate `i`. -/
theorem coordinateDeriv_ofReal_smul_toComplexVec
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f q) (hu : DifferentiableAt ℝ u q)
    (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ (f y : ℂ) • toComplexVec (u y)) q =
      toComplexVec (TauCeti.coordinateDeriv [i] (fun y ↦ f y • u y) q) := by
  have hfun : (fun y ↦ (f y : ℂ) • toComplexVec (u y)) =
      fun y ↦ toComplexVec (f y • u y) := by
    funext y; simp [toComplexVec_smul]
  rw [hfun]
  exact coordinateDeriv_toComplexVec (hf.smul hu) i

end ComplexVectorCalculus

/-! ### Curvilinear weighted inner products and integration by parts -/

section WeightedInnerProduct

variable {D : ℕ}

/-- Scalar curvilinear $L^2(\sqrt{g}\,\mathrm{d}q)$ inner product on `U ⊆ EuclideanSpace ℝ (Fin D)`,
conjugate-linear in the left argument and linear in the right argument. -/
noncomputable def curvilinearInner
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (U : Set (EuclideanSpace ℝ (Fin D)))
    (ψ χ : EuclideanSpace ℝ (Fin D) → ℂ) : ℂ :=
  ∫ q in U, (Curvilinear.volumeFactor Φ q : ℂ) * (star (ψ q) * χ q)

theorem curvilinearInner_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (U : Set (EuclideanSpace ℝ (Fin D)))
    (ψ χ : EuclideanSpace ℝ (Fin D) → ℂ) :
    curvilinearInner Φ U ψ χ =
      ∫ q in U, (Curvilinear.volumeFactor Φ q : ℂ) * (star (ψ q) * χ q) := (rfl)

/-- Left vector-valued curvilinear pairing `⟨ψ | χ⟩ = ∫_U √g ψ* χ ∈ ℂ^D`. -/
noncomputable def curvilinearVecInnerLeft
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (U : Set (EuclideanSpace ℝ (Fin D)))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (χ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  ∫ q in U, ((Curvilinear.volumeFactor Φ q : ℂ) * star (ψ q)) • χ q

theorem curvilinearVecInnerLeft_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (U : Set (EuclideanSpace ℝ (Fin D)))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (χ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)) :
    curvilinearVecInnerLeft Φ U ψ χ =
      ∫ q in U, ((Curvilinear.volumeFactor Φ q : ℂ) * star (ψ q)) • χ q := (rfl)

/-- Right vector-valued curvilinear pairing `⟨χ | ψ⟩ = ∫_U √g χ* ψ ∈ ℂ^D`. -/
noncomputable def curvilinearVecInnerRight
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (U : Set (EuclideanSpace ℝ (Fin D)))
    (χ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) : EuclideanSpace ℂ (Fin D) :=
  ∫ q in U, ((Curvilinear.volumeFactor Φ q : ℂ) * ψ q) • conjVec (χ q)

theorem curvilinearVecInnerRight_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (U : Set (EuclideanSpace ℝ (Fin D)))
    (χ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) :
    curvilinearVecInnerRight Φ U χ ψ =
      ∫ q in U, ((Curvilinear.volumeFactor Φ q : ℂ) * ψ q) • conjVec (χ q) := (rfl)

theorem curvilinearVecInnerLeft_apply
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {U : Set (EuclideanSpace ℝ (Fin D))}
    {ψ : EuclideanSpace ℝ (Fin D) → ℂ}
    {χ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)}
    (hint : IntegrableOn (fun q ↦ ((Curvilinear.volumeFactor Φ q : ℂ) * star (ψ q)) • χ q)
      U volume) (m : Fin D) :
    curvilinearVecInnerLeft Φ U ψ χ m =
      ∫ q in U, (Curvilinear.volumeFactor Φ q : ℂ) * star (ψ q) * χ q m := by
  have hcomp := (complexVecProj (D := D) m).integral_comp_comm hint
  simpa [curvilinearVecInnerLeft_def, complexVecProj, mul_assoc] using hcomp.symm

theorem curvilinearVecInnerRight_apply
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {U : Set (EuclideanSpace ℝ (Fin D))}
    {χ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)}
    {ψ : EuclideanSpace ℝ (Fin D) → ℂ}
    (hint : IntegrableOn
      (fun q ↦ ((Curvilinear.volumeFactor Φ q : ℂ) * ψ q) • conjVec (χ q)) U volume)
    (m : Fin D) :
    curvilinearVecInnerRight Φ U χ ψ m =
      ∫ q in U, (Curvilinear.volumeFactor Φ q : ℂ) * star (χ q m) * ψ q := by
  have hcomp := (complexVecProj (D := D) m).integral_comp_comm hint
  simpa [curvilinearVecInnerRight_def, complexVecProj, mul_assoc, mul_left_comm, mul_comm] using
    hcomp.symm

end WeightedInnerProduct

/-! ### Quantum momentum, Laplacian, and symmetrized operators -/

section QuantumOperators

variable {D : ℕ}

/-- Naive vector component of the momentum operator:
`vec_p_a ψ(q) = -i ħ (∂_a ψ(q)) u^a(q)` (no summation over `a`). -/
noncomputable def naiveMomVecComp (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  (-Complex.I * (hbar : ℂ)) •
    (TauCeti.coordinateDeriv [a] ψ q • toComplexVec (Curvilinear.contravariantBasis Φ a q))

theorem naiveMomVecComp_def (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    naiveMomVecComp hbar Φ a ψ q =
      (-Complex.I * (hbar : ℂ)) •
        (TauCeti.coordinateDeriv [a] ψ q • toComplexVec (Curvilinear.contravariantBasis Φ a q)) :=
  (rfl)

@[simp]
theorem naiveMomVecComp_apply (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (m : Fin D) :
    naiveMomVecComp hbar Φ a ψ q m =
      (-Complex.I * (hbar : ℂ)) *
        (TauCeti.coordinateDeriv [a] ψ q * (Curvilinear.contravariantBasis Φ a q m : ℂ)) := by
  simp [naiveMomVecComp_def, mul_assoc]

/-- Full vector momentum operator:
`vec_p ψ(q) = -i ħ ∑_a (∂_a ψ(q)) u^a(q)`. -/
noncomputable def momVec (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  ∑ a : Fin D, naiveMomVecComp hbar Φ a ψ q

theorem momVec_def (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    momVec hbar Φ ψ q = ∑ a : Fin D, naiveMomVecComp hbar Φ a ψ q := (rfl)

@[simp]
theorem momVec_apply (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (m : Fin D) :
    momVec hbar Φ ψ q m =
      ∑ a : Fin D, (-Complex.I * (hbar : ℂ)) *
        (TauCeti.coordinateDeriv [a] ψ q * (Curvilinear.contravariantBasis Φ a q m : ℂ)) := by
  rw [momVec_def, euclideanSpaceC_sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact naiveMomVecComp_apply hbar Φ a ψ q m

/-- Hermitian vector momentum component:
`vec_p_a^H ψ(q) = -i ħ (u^a ∂_a ψ + (1 / (2 √g)) ∂_a(√g u^a) ψ)`. -/
noncomputable def hermitianMomVecComp (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  (-Complex.I * (hbar : ℂ)) •
    (TauCeti.coordinateDeriv [a] ψ q • toComplexVec (Curvilinear.contravariantBasis Φ a q) +
      (((2 * Curvilinear.volumeFactor Φ q)⁻¹ : ℝ) : ℂ) •
        (ψ q • toComplexVec (TauCeti.coordinateDeriv [a]
          (fun y ↦ Curvilinear.volumeFactor Φ y • Curvilinear.contravariantBasis Φ a y) q)))

theorem hermitianMomVecComp_def (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    hermitianMomVecComp hbar Φ a ψ q =
      (-Complex.I * (hbar : ℂ)) •
        (TauCeti.coordinateDeriv [a] ψ q • toComplexVec (Curvilinear.contravariantBasis Φ a q) +
          (((2 * Curvilinear.volumeFactor Φ q)⁻¹ : ℝ) : ℂ) •
            (ψ q • toComplexVec (TauCeti.coordinateDeriv [a]
              (fun y ↦ Curvilinear.volumeFactor Φ y • Curvilinear.contravariantBasis Φ a y) q))) :=
  (rfl)

@[simp]
theorem hermitianMomVecComp_apply (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (m : Fin D) :
    hermitianMomVecComp hbar Φ a ψ q m =
      (-Complex.I * (hbar : ℂ)) *
        (TauCeti.coordinateDeriv [a] ψ q * (Curvilinear.contravariantBasis Φ a q m : ℂ) +
          ((2 * Curvilinear.volumeFactor Φ q)⁻¹ : ℂ) * ψ q *
            (TauCeti.coordinateDeriv [a]
              (fun y ↦ Curvilinear.volumeFactor Φ y • Curvilinear.contravariantBasis Φ a y)
              q m : ℂ)) := by
  simp [hermitianMomVecComp_def, mul_add, mul_assoc, mul_left_comm]

/-- Symmetrized coordinate derivative operator `D_a ψ = ∂_a ψ + (1 / (2 √g)) (∂_a √g) ψ`. -/
noncomputable def symDeriv
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : ℂ :=
  TauCeti.coordinateDeriv [a] ψ q +
    (((2 * Curvilinear.volumeFactor Φ q)⁻¹ *
      Curvilinear.partialDeriv a (Curvilinear.volumeFactor Φ) q : ℝ) : ℂ) * ψ q

theorem symDeriv_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    symDeriv Φ a ψ q =
      TauCeti.coordinateDeriv [a] ψ q +
        (((2 * Curvilinear.volumeFactor Φ q)⁻¹ *
          Curvilinear.partialDeriv a (Curvilinear.volumeFactor Φ) q : ℝ) : ℂ) * ψ q := (rfl)

/-- Canonical Hermitian scalar momentum operator `p_a^H = -i ħ D_a`. -/
noncomputable def canonMom (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : ℂ :=
  (-Complex.I * (hbar : ℂ)) * symDeriv Φ a ψ q

theorem canonMom_def (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    canonMom hbar Φ a ψ q = (-Complex.I * (hbar : ℂ)) * symDeriv Φ a ψ q := (rfl)

/-- Naive scalar coordinate momentum operator `-i ħ ∂_a`. -/
noncomputable def naiveScalarMom (hbar : ℝ)
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : ℂ :=
  (-Complex.I * (hbar : ℂ)) * TauCeti.coordinateDeriv [a] ψ q

theorem naiveScalarMom_def (hbar : ℝ)
    (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    naiveScalarMom hbar a ψ q = (-Complex.I * (hbar : ℂ)) * TauCeti.coordinateDeriv [a] ψ q := (rfl)

/-- Laplace--Beltrami operator in curvilinear coordinates:
`Δ ψ(q) = (√g)⁻¹ ∑_i ∂_i (√g ∑_j g^{ij} ∂_j ψ)`. -/
noncomputable def laplaceBeltramiCoord
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : ℂ :=
  ((Curvilinear.volumeFactor Φ q)⁻¹ : ℂ) *
    ∑ i : Fin D, TauCeti.coordinateDeriv [i]
      (fun y ↦ (Curvilinear.volumeFactor Φ y : ℂ) *
        ∑ j : Fin D, (Curvilinear.invMetricMatrix Φ y i j : ℂ) *
          TauCeti.coordinateDeriv [j] ψ y) q

theorem laplaceBeltramiCoord_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    laplaceBeltramiCoord Φ ψ q =
      ((Curvilinear.volumeFactor Φ q)⁻¹ : ℂ) *
        ∑ i : Fin D, TauCeti.coordinateDeriv [i]
          (fun y ↦ (Curvilinear.volumeFactor Φ y : ℂ) *
            ∑ j : Fin D, (Curvilinear.invMetricMatrix Φ y i j : ℂ) *
              TauCeti.coordinateDeriv [j] ψ y) q := (rfl)

/-- Curvilinear quantum Hamiltonian `H ψ(q) = -(ħ² / (2m)) Δ ψ(q) + V(Φ(q)) ψ(q)`. -/
noncomputable def hamiltonian (hbar mass : ℝ)
    (V : EuclideanSpace ℝ (Fin D) → ℂ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : ℂ :=
  ((-(hbar ^ 2) / (2 * mass) : ℝ) : ℂ) * laplaceBeltramiCoord Φ ψ q + V (Φ q) * ψ q

theorem hamiltonian_def (hbar mass : ℝ)
    (V : EuclideanSpace ℝ (Fin D) → ℂ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    hamiltonian hbar mass V Φ ψ q =
      ((-(hbar ^ 2) / (2 * mass) : ℝ) : ℂ) * laplaceBeltramiCoord Φ ψ q +
        V (Φ q) * ψ q := (rfl)

/-- Lift a scalar operator `S` to act componentwise on vector fields. -/
noncomputable def liftScalarVec
    (S : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  WithLp.toLp 2 (fun m ↦ S (fun y ↦ F y m) q)

theorem liftScalarVec_def
    (S : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)) (q : EuclideanSpace ℝ (Fin D)) :
    liftScalarVec S F q = WithLp.toLp 2 (fun m ↦ S (fun y ↦ F y m) q) := (rfl)

@[simp]
theorem liftScalarVec_apply
    (S : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) (m : Fin D) :
    liftScalarVec S F q m = S (fun y ↦ F y m) q := (rfl)

/-- Position vector multiplication operator `vec_r ψ(q) = ψ(q) • toComplexVec (Φ(q))`. -/
noncomputable def posVecMul
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  ψ q • toComplexVec (Φ q)

theorem posVecMul_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    posVecMul Φ ψ q = ψ q • toComplexVec (Φ q) := (rfl)

@[simp]
theorem posVecMul_apply
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (m : Fin D) :
    posVecMul Φ ψ q m = ψ q * (Φ q m : ℂ) := by
  simp [posVecMul_def]

/-- Generalized coordinate multiplication operator `q^a ψ(q) = q_a * ψ(q)`. -/
noncomputable def coordMul (a : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : ℂ :=
  (q a : ℂ) * ψ q

theorem coordMul_def (a : Fin D) (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) :
    coordMul a ψ q = (q a : ℂ) * ψ q := (rfl)

/-- Symmetrized product `(1 / 2) (w S + S w) ψ` of a vector field `w` and a scalar operator `S`.
-/
noncomputable def symVecScalarOp
    (w : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D))
    (S : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  (2⁻¹ : ℂ) • (S ψ q • w q + liftScalarVec S (fun y ↦ ψ y • w y) q)

theorem symVecScalarOp_def
    (w : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D))
    (S : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    symVecScalarOp w S ψ q =
      (2⁻¹ : ℂ) • (S ψ q • w q + liftScalarVec S (fun y ↦ ψ y • w y) q) := (rfl)

@[simp]
theorem symVecScalarOp_apply
    (w : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D))
    (S : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (m : Fin D) :
    symVecScalarOp w S ψ q m =
      (2⁻¹ : ℂ) * (S ψ q * w q m + S (fun y ↦ ψ y * w y m) q) := by
  simp [symVecScalarOp_def, liftScalarVec_apply, mul_add]

/-- Symmetrized dot-product projection `(1 / 2) (v · P + P · v) ψ` for a vector field `v` and a
vector-valued operator `P`. -/
noncomputable def symDotProj
    (v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D))
    (P : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : ℂ :=
  (2⁻¹ : ℂ) * (complexDot (v q) (P ψ q) + ∑ m : Fin D, P (fun y ↦ v y m * ψ y) q m)

theorem symDotProj_def
    (v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D))
    (P : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    symDotProj v P ψ q =
      (2⁻¹ : ℂ) * (complexDot (v q) (P ψ q) + ∑ m : Fin D, P (fun y ↦ v y m * ψ y) q m) :=
  (rfl)

/-- Commutator `[A, B] ψ = A (B ψ) - B (A ψ)` of two scalar operators. -/
noncomputable def scalarComm
    (A B : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : ℂ :=
  A (B ψ) q - B (A ψ) q

theorem scalarComm_def
    (A B : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    scalarComm A B ψ q = A (B ψ) q - B (A ψ) q := (rfl)

/-- Commutator `[A, P] ψ = A (P ψ) - P (A ψ)` between a scalar operator `A` and a vector-valued
operator `P`. -/
noncomputable def scalarVecComm
    (A : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (P : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  liftScalarVec A (P ψ) q - P (A ψ) q

theorem scalarVecComm_def
    (A : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (P : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    scalarVecComm A P ψ q = liftScalarVec A (P ψ) q - P (A ψ) q := (rfl)

@[simp]
theorem scalarVecComm_apply
    (A : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (P : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (m : Fin D) :
    scalarVecComm A P ψ q m = A (fun y ↦ P ψ y m) q - P (A ψ) q m := by
  simp [scalarVecComm_def]

/-- Commutator `[R, H] ψ = R (H ψ) - H (R ψ)` between a vector multiplication/operator `R` and
a scalar operator `H`. -/
noncomputable def vecScalarComm
    (R : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)))
    (H : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  R (H ψ) q - liftScalarVec H (R ψ) q

theorem vecScalarComm_def
    (R : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)))
    (H : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) :
    vecScalarComm R H ψ q = R (H ψ) q - liftScalarVec H (R ψ) q := (rfl)

@[simp]
theorem vecScalarComm_apply
    (R : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → EuclideanSpace ℂ (Fin D)))
    (H : (EuclideanSpace ℝ (Fin D) → ℂ) → (EuclideanSpace ℝ (Fin D) → ℂ))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (m : Fin D) :
    vecScalarComm R H ψ q m = R (H ψ) q m - H (fun y ↦ R ψ y m) q := by
  simp [vecScalarComm_def]

end QuantumOperators

end Papers.arxiv_2606_24572

end
