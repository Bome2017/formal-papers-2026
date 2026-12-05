module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.LInfinity
public import Papers.arxiv_2604_28114.StarProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Standard and Braided $L_\infty$ Algebras, BV Pairing, and Classical Master Equation

Formalization of Section 2 of `arXiv:2604.28114v1` for scalar $\phi^3$-theory on
$\lambda$-Minkowski space, using standard Lean axioms:

1. **Klein--Gordon / d'Alembertian operators & integration by parts** (`boxOpCLM`, `kgOpCLM`,
   `minkFourierCLM_kgOpCLM`, `integral_mul_kgOpCLM_symm`) on `𝓢(Minkowski4, ℂ)`.
2. **Graded complex `V = V₁ ⊕ V₂`**, degree-`-3` cyclic pairing (`bvPairing`, `\label{Pairing}`),
   standard and braided $L_\infty$ brackets (`stdMu1`, `stdMu2`, `braidedMu1`, `braidedMu2`,
   `\label{LBracketsStandard}`, `\label{BraidedLBrackets}`), Maurer--Cartan action and equation
   of motion (`classicalActionBV`, `stdMCAction`, `braidedMCAction`, `stdMCEOM`,
   `\label{S_class}`, `\label{S_class_Standard}`, `\label{EoM_Standard}`), first variation, and
   finite-mode Classical Master Equation `{S_cl, S_cl}_BV = 0`.
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Set
open scoped Real InnerProductSpace SchwartzMap LineDeriv DirectSum BigOperators

namespace Papers.arxiv_2604_28114

/-! ### 1. Klein--Gordon operator on `𝓢(Minkowski4, ℂ)` and integration by parts -/

/-- Schwartz-space Minkowski d'Alembertian `□ = ∂_t² - ∂_x² - ∂_y² - ∂_z²`. -/
def boxOpCLM : 𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) :=
  derivMinkCLM 0 ∘L derivMinkCLM 0 - ∑ i : Fin 3, derivMinkCLM i.succ ∘L derivMinkCLM i.succ

theorem boxOpCLM_def : boxOpCLM =
    derivMinkCLM 0 ∘L derivMinkCLM 0 -
      ∑ i : Fin 3, derivMinkCLM i.succ ∘L derivMinkCLM i.succ := by rfl

@[simp] theorem boxOpCLM_apply_apply (f : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    boxOpCLM f x = boxOp f x := by
  have hd : ∀ μ : Fin 4,
      derivMinkCLM μ (derivMinkCLM μ f) x = derivMink μ (derivMink μ f) x := fun μ ↦ by
    rw [derivMinkCLM_apply_apply]; congr 1; ext y; exact derivMinkCLM_apply_apply μ f y
  rw [boxOpCLM_def, boxOp_def]; simp [ContinuousLinearMap.comp_apply, hd]

/-- Schwartz-space Klein--Gordon operator `-(□ + m²)` implementing `μ₁(φ)`
(`\label{S_class}`). -/
def kgOpCLM (m : ℝ) : 𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) :=
  -(boxOpCLM + ((m : ℂ) ^ 2) • ContinuousLinearMap.id ℂ 𝓢(Minkowski4, ℂ))

theorem kgOpCLM_def (m : ℝ) : kgOpCLM m =
    -(boxOpCLM + ((m : ℂ) ^ 2) • ContinuousLinearMap.id ℂ 𝓢(Minkowski4, ℂ)) := by rfl

@[simp] theorem kgOpCLM_apply_apply (m : ℝ) (f : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    kgOpCLM m f x = -(boxOp f x + (m : ℂ) ^ 2 * f x) := by
  rw [kgOpCLM_def]; simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.coe_id',
    id_eq, smul_eq_mul, boxOpCLM_apply_apply]

/-- Fourier symbol of `derivMinkCLM μ` under `minkFourierCLM`. -/
@[simp] theorem minkFourierCLM_derivMinkCLM (μ : Fin 4) (f : 𝓢(Minkowski4, ℂ))
    (k : Minkowski4) :
    minkFourierCLM (derivMinkCLM μ f) k =
      -Complex.I * (minkMetricOp k μ : ℂ) * minkFourierCLM f k := by
  have ht : Function.HasTemperateGrowth
      (fun x : Minkowski4 ↦ ⟪x, EuclideanSpace.single μ (1 : ℝ)⟫_ℝ) :=
    ((innerSL ℝ).flip (EuclideanSpace.single μ (1 : ℝ))).hasTemperateGrowth
  rw [minkFourierCLM_def, derivMinkCLM_def, LineDeriv.lineDerivOpCLM_apply,
    SchwartzMap.fourierInv_lineDerivOp_eq, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply ht, Complex.real_smul, EuclideanSpace.inner_single_right,
    one_mul, starRingEnd_apply, star_trivial, ← mul_assoc]
  simp only [PiLp.smul_apply, smul_eq_mul, minkFourierCLM_def]; push_cast
  field_simp [Real.pi_ne_zero]

/-- Fourier symbol of `□` on `𝓢(Minkowski4, ℂ)`:
`minkFourierCLM (boxOpCLM f) k = -k² f̂(k)`. -/
@[simp] theorem minkFourierCLM_boxOpCLM (f : 𝓢(Minkowski4, ℂ)) (k : Minkowski4) :
    minkFourierCLM (boxOpCLM f) k = -(minkSq k : ℂ) * minkFourierCLM f k := by
  have h2 : ∀ μ : Fin 4, minkFourierCLM (derivMinkCLM μ (derivMinkCLM μ f)) k =
      -((minkMetricOp k μ : ℂ) ^ 2) * minkFourierCLM f k := fun μ ↦ by
    rw [minkFourierCLM_derivMinkCLM, minkFourierCLM_derivMinkCLM]
    linear_combination ((minkMetricOp k μ : ℂ) ^ 2) * minkFourierCLM f k * Complex.I_sq
  rw [boxOpCLM_def, sub_apply, ContinuousLinearMap.comp_apply, sum_apply, map_sub, map_sum,
    sub_apply, sum_apply]
  simp only [ContinuousLinearMap.comp_apply, h2, Fin.sum_univ_three, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl,
    minkMetricOp_apply_zero, minkMetricOp_apply_one, minkMetricOp_apply_two,
    minkMetricOp_apply_three, minkSq_def]; push_cast; ring

/-- Fourier symbol of `-(□ + m²)` on `𝓢(Minkowski4, ℂ)`: `(k² - m²) f̂(k)`. -/
@[simp] theorem minkFourierCLM_kgOpCLM (m : ℝ) (f : 𝓢(Minkowski4, ℂ)) (k : Minkowski4) :
    minkFourierCLM (kgOpCLM m f) k = ((minkSq k : ℂ) - (m : ℂ) ^ 2) * minkFourierCLM f k := by
  rw [kgOpCLM_def]; simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.coe_id',
    id_eq, map_neg, map_add, map_smul, smul_eq_mul, minkFourierCLM_boxOpCLM]; ring

/-- Integrability of the pointwise product of two Schwartz functions on `Minkowski4`. -/
theorem integrable_schwartz_mul (f g : 𝓢(Minkowski4, ℂ)) :
    Integrable (fun x ↦ f x * g x) := by
  rw [show (fun x ↦ f x * g x) = ⇑(SchwartzMap.smulLeftCLM ℂ (⇑f) g) from
    funext fun x ↦ by rw [SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]]
  exact (SchwartzMap.smulLeftCLM ℂ (⇑f) g).integrable

/-- Integration by parts for `derivMinkCLM` on `𝓢(Minkowski4, ℂ)`. -/
theorem integral_mul_derivMinkCLM_eq_neg (μ : Fin 4) (f g : 𝓢(Minkowski4, ℂ)) :
    ∫ x, f x * derivMinkCLM μ g x = -∫ x, derivMinkCLM μ f x * g x := by
  simp_rw [derivMinkCLM_def, LineDeriv.lineDerivOpCLM_apply]
  exact SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left f g _

/-- Symmetry of `□` under the `L²` pairing on `𝓢(Minkowski4, ℂ)`. -/
theorem integral_mul_boxOpCLM_symm (f g : 𝓢(Minkowski4, ℂ)) :
    ∫ x, f x * boxOpCLM g x = ∫ x, boxOpCLM f x * g x := by
  have h2 : ∀ μ : Fin 4, ∫ x, f x * derivMinkCLM μ (derivMinkCLM μ g) x =
      ∫ x, derivMinkCLM μ (derivMinkCLM μ f) x * g x := fun μ ↦ by
    rw [integral_mul_derivMinkCLM_eq_neg, integral_mul_derivMinkCLM_eq_neg, neg_neg]
  have hi := fun a b ↦ integrable_schwartz_mul a b
  rw [show (fun x ↦ f x * boxOpCLM g x) =
        fun x ↦ f x * derivMinkCLM 0 (derivMinkCLM 0 g) x -
          ∑ i : Fin 3, f x * derivMinkCLM i.succ (derivMinkCLM i.succ g) x from
        funext fun x ↦ by
          simp [boxOpCLM_def, ContinuousLinearMap.comp_apply, mul_sub, Finset.mul_sum],
    show (fun x ↦ boxOpCLM f x * g x) =
        fun x ↦ derivMinkCLM 0 (derivMinkCLM 0 f) x * g x -
          ∑ i : Fin 3, derivMinkCLM i.succ (derivMinkCLM i.succ f) x * g x from
        funext fun x ↦ by
          simp [boxOpCLM_def, ContinuousLinearMap.comp_apply, sub_mul, Finset.sum_mul],
    integral_sub (hi _ _) (integrable_finsetSum _ fun _ _ ↦ hi _ _),
    integral_sub (hi _ _) (integrable_finsetSum _ fun _ _ ↦ hi _ _),
    integral_finsetSum _ fun _ _ ↦ hi _ _, integral_finsetSum _ fun _ _ ↦ hi _ _, h2 0]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ h2 i.succ

/-- Symmetry of `-(□ + m²)` under the `L²` pairing on `𝓢(Minkowski4, ℂ)`. -/
theorem integral_mul_kgOpCLM_symm (m : ℝ) (f g : 𝓢(Minkowski4, ℂ)) :
    ∫ x, f x * kgOpCLM m g x = ∫ x, kgOpCLM m f x * g x := by
  rw [show (fun x ↦ f x * kgOpCLM m g x) =
        fun x ↦ -(f x * boxOpCLM g x + (m : ℂ) ^ 2 * (f x * g x)) from funext fun x ↦ by
        rw [kgOpCLM_apply_apply, ← boxOpCLM_apply_apply]; ring,
    show (fun x ↦ kgOpCLM m f x * g x) =
        fun x ↦ -(boxOpCLM f x * g x + (m : ℂ) ^ 2 * (f x * g x)) from funext fun x ↦ by
        rw [kgOpCLM_apply_apply, ← boxOpCLM_apply_apply]; ring,
    integral_neg, integral_neg,
    integral_add (integrable_schwartz_mul _ _) ((integrable_schwartz_mul f g).const_mul _),
    integral_add (integrable_schwartz_mul _ _) ((integrable_schwartz_mul f g).const_mul _),
    integral_mul_boxOpCLM_symm]

/-! ### 2. Graded complex `V = V₁ ⊕ V₂`, cyclic pairing, and $L_\infty$ algebras -/

/-- Underlying graded vector space `V = V₁ ⊕ V₂` of Schwartz fields and antifields. -/
abbrev FieldAntifieldPair : Type := 𝓢(Minkowski4, ℂ) × 𝓢(Minkowski4, ℂ)

/-- Inclusion of fields `V₁ → V`. -/
def fieldEmbed : 𝓢(Minkowski4, ℂ) →ₗ[ℂ] FieldAntifieldPair :=
  LinearMap.inl ℂ 𝓢(Minkowski4, ℂ) 𝓢(Minkowski4, ℂ)

/-- Inclusion of antifields `V₂ → V`. -/
def antifieldEmbed : 𝓢(Minkowski4, ℂ) →ₗ[ℂ] FieldAntifieldPair :=
  LinearMap.inr ℂ 𝓢(Minkowski4, ℂ) 𝓢(Minkowski4, ℂ)

theorem fieldEmbed_def :
    fieldEmbed = LinearMap.inl ℂ 𝓢(Minkowski4, ℂ) 𝓢(Minkowski4, ℂ) := by rfl

theorem antifieldEmbed_def :
    antifieldEmbed = LinearMap.inr ℂ 𝓢(Minkowski4, ℂ) 𝓢(Minkowski4, ℂ) := by rfl

@[simp] theorem fieldEmbed_apply (φ : 𝓢(Minkowski4, ℂ)) : fieldEmbed φ = (φ, 0) := by rfl

@[simp] theorem antifieldEmbed_apply (ψ : 𝓢(Minkowski4, ℂ)) : antifieldEmbed ψ = (0, ψ) := by rfl

/-- `ℤ`-grading on `FieldAntifieldPair`: degree `1` = fields `V₁`, degree `2` = antifields `V₂`. -/
def fieldAntifieldGrading : ℤ → Submodule ℂ FieldAntifieldPair
  | 1 => LinearMap.range fieldEmbed
  | 2 => LinearMap.range antifieldEmbed
  | _ => ⊥

theorem fieldAntifieldGrading_one :
    fieldAntifieldGrading 1 = LinearMap.range fieldEmbed := by rfl

theorem fieldAntifieldGrading_two :
    fieldAntifieldGrading 2 = LinearMap.range antifieldEmbed := by rfl

theorem fieldAntifieldGrading_of_ne {p : ℤ} (hp1 : p ≠ 1) (hp2 : p ≠ 2) :
    fieldAntifieldGrading p = ⊥ := by
  rcases p with n | n
  · rcases n with _ | _ | _ | m <;> first | exact absurd rfl hp1 | exact absurd rfl hp2 | rfl
  · rfl

@[simp] theorem mem_fieldAntifieldGrading_one_iff (x : FieldAntifieldPair) :
    x ∈ fieldAntifieldGrading 1 ↔ x.2 = 0 := by
  rw [fieldAntifieldGrading_one, LinearMap.mem_range]
  exact ⟨fun ⟨φ, hφ⟩ ↦ by rw [← hφ]; rfl, fun hx ↦ ⟨x.1, Prod.ext rfl hx.symm⟩⟩

@[simp] theorem mem_fieldAntifieldGrading_two_iff (x : FieldAntifieldPair) :
    x ∈ fieldAntifieldGrading 2 ↔ x.1 = 0 := by
  rw [fieldAntifieldGrading_two, LinearMap.mem_range]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ by rw [← hψ]; rfl, fun hx ↦ ⟨x.2, Prod.ext hx.symm rfl⟩⟩

private lemma right_inv_fieldAntifieldGrading (d : ⨁ i : ℤ, fieldAntifieldGrading i) :
    (DirectSum.of _ 1 ⟨((DirectSum.coeAddMonoidHom fieldAntifieldGrading d).1, 0),
        (mem_fieldAntifieldGrading_one_iff _).mpr rfl⟩ +
      DirectSum.of _ 2 ⟨(0, (DirectSum.coeAddMonoidHom fieldAntifieldGrading d).2),
        (mem_fieldAntifieldGrading_two_iff _).mpr rfl⟩) = d := by
  let mk1 (φ : 𝓢(Minkowski4, ℂ)) : fieldAntifieldGrading 1 :=
    ⟨(φ, 0), (mem_fieldAntifieldGrading_one_iff _).mpr rfl⟩
  let mk2 (ψ : 𝓢(Minkowski4, ℂ)) : fieldAntifieldGrading 2 :=
    ⟨(0, ψ), (mem_fieldAntifieldGrading_two_iff _).mpr rfl⟩
  let F (u : FieldAntifieldPair) : ⨁ i : ℤ, fieldAntifieldGrading i :=
    DirectSum.of _ 1 (mk1 u.1) + DirectSum.of _ 2 (mk2 u.2)
  have hzero : F (0, 0) = 0 := by
    dsimp only [F]; rw [show mk1 0 = 0 from rfl, show mk2 0 = 0 from rfl]; simp
  change F (DirectSum.coeAddMonoidHom fieldAntifieldGrading d) = d
  induction d using DirectSum.induction_on with
  | zero => rw [map_zero]; exact hzero
  | of i y =>
    rw [DirectSum.coeAddMonoidHom_of]; dsimp only [F]
    by_cases hi1 : i = 1
    · subst hi1; have hy2 := (mem_fieldAntifieldGrading_one_iff _).mp y.2
      rw [hy2, show mk2 0 = 0 from rfl, map_zero, add_zero]
      exact congrArg (DirectSum.of _ 1) (Subtype.ext (Prod.ext rfl hy2.symm))
    · by_cases hi2 : i = 2
      · subst hi2; have hy1 := (mem_fieldAntifieldGrading_two_iff _).mp y.2
        rw [hy1, show mk1 0 = 0 from rfl, map_zero, zero_add]
        exact congrArg (DirectSum.of _ 2) (Subtype.ext (Prod.ext hy1.symm rfl))
      · have hy0 : y = 0 := Subtype.ext <| by
          simpa [fieldAntifieldGrading_of_ne hi1 hi2] using y.2
        subst hy0; rw [ZeroMemClass.coe_zero, map_zero]; exact hzero
  | add _ _ hx hy =>
    have hadd : ∀ u v, F (u + v) = F u + F v := fun u v ↦ by
      have h1 (a b) : mk1 (a + b) = mk1 a + mk1 b :=
        Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      have h2 (a b) : mk2 (a + b) = mk2 a + mk2 b :=
        Subtype.ext (Prod.ext (add_zero 0).symm rfl)
      simp only [F, Prod.fst_add, Prod.snd_add, h1, h2, map_add]; abel
    rw [map_add, hadd, hx, hy]

/-- Internal direct-sum decomposition `V = V₁ ⊕ V₂`. -/
scoped instance instDecompositionFieldAntifieldGrading :
    DirectSum.Decomposition fieldAntifieldGrading where
  decompose' x := DirectSum.of _ 1 ⟨(x.1, 0), (mem_fieldAntifieldGrading_one_iff _).mpr rfl⟩ +
    DirectSum.of _ 2 ⟨(0, x.2), (mem_fieldAntifieldGrading_two_iff _).mpr rfl⟩
  left_inv x := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    exact Prod.ext (add_zero x.1) (zero_add x.2)
  right_inv d := by exact right_inv_fieldAntifieldGrading d

/-- Bundled `TauCeti.InternalGrading` for `FieldAntifieldPair`. -/
def fieldAntifieldInternalGrading : TauCeti.InternalGrading ℂ FieldAntifieldPair ℤ :=
  TauCeti.InternalGrading.ofDecomposition fieldAntifieldGrading

theorem fieldAntifieldInternalGrading_def : fieldAntifieldInternalGrading =
    TauCeti.InternalGrading.ofDecomposition fieldAntifieldGrading := by rfl

@[simp] theorem fieldAntifieldInternalGrading_piece (p : ℤ) :
    fieldAntifieldInternalGrading.piece p = fieldAntifieldGrading p := by
  rw [fieldAntifieldInternalGrading_def, TauCeti.InternalGrading.ofDecomposition_piece]

/-- Degree-`+1` differential `d(φ, ψ) = (0, μ₁(φ))` on `FieldAntifieldPair`. -/
def bvDiff (m : ℝ) : FieldAntifieldPair →ₗ[ℂ] FieldAntifieldPair where
  toFun x := (0, kgOpCLM m x.1)
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]

theorem bvDiff_def (m : ℝ) (x : FieldAntifieldPair) : bvDiff m x = (0, kgOpCLM m x.1) := by rfl

@[simp] theorem bvDiff_apply (m : ℝ) (φ ψ : 𝓢(Minkowski4, ℂ)) :
    bvDiff m (φ, ψ) = (0, kgOpCLM m φ) := by rfl

@[simp] theorem bvDiff_sq_zero (m : ℝ) (x : FieldAntifieldPair) :
    bvDiff m (bvDiff m x) = 0 := by simp [bvDiff_def]

theorem bvDiff_mem_two (m : ℝ) (x : FieldAntifieldPair) :
    bvDiff m x ∈ fieldAntifieldGrading 2 := (mem_fieldAntifieldGrading_two_iff _).mpr rfl

/-- Cyclic degree-`-3` pairing `\label{Pairing}` (L217) defined via `starProd`. -/
def bvPairing (lam : ℝ) : FieldAntifieldPair →ₗ[ℂ] FieldAntifieldPair →ₗ[ℂ] ℂ where
  toFun a :=
    { toFun := fun b ↦ (∫ x, starProd lam a.1 b.2 x) + ∫ x, starProd lam a.2 b.1 x
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, starProd_add_right, add_apply]
        rw [integral_add (SchwartzMap.integrable _) (SchwartzMap.integrable _),
          integral_add (SchwartzMap.integrable _) (SchwartzMap.integrable _)]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, starProd_smul_right, smul_apply, smul_eq_mul,
          integral_const_mul, RingHom.id_apply]; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      starProd_add_left, add_apply]
    rw [integral_add (SchwartzMap.integrable _) (SchwartzMap.integrable _),
      integral_add (SchwartzMap.integrable _) (SchwartzMap.integrable _)]; ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      starProd_smul_left, smul_apply, smul_eq_mul, integral_const_mul, RingHom.id_apply]; ring

theorem bvPairing_def (lam : ℝ) (a b : FieldAntifieldPair) :
    bvPairing lam a b = (∫ x, starProd lam a.1 b.2 x) + ∫ x, starProd lam a.2 b.1 x := by rfl

/-- Cyclic pairing identity (`\label{Pairing}` L217): `⟨a, b⟩ = ∫ a₁ b₂ + ∫ a₂ b₁`. -/
theorem bvPairing_eq_integral_mul (lam : ℝ) (a b : FieldAntifieldPair) :
    bvPairing lam a b = (∫ x, a.1 x * b.2 x) + ∫ x, a.2 x * b.1 x := by
  rw [bvPairing_def, integral_starProd_eq_integral_mul, integral_starProd_eq_integral_mul]

theorem bvPairing_field_antifield (lam : ℝ) (φ ψ : 𝓢(Minkowski4, ℂ)) :
    bvPairing lam (fieldEmbed φ) (antifieldEmbed ψ) = ∫ x, starProd lam φ ψ x := by
  rw [bvPairing_def, fieldEmbed_apply, antifieldEmbed_apply]
  have hz : starProd lam (0 : 𝓢(Minkowski4, ℂ)) 0 = 0 := by
    simpa using starProd_smul_left lam (0 : ℂ) (0 : 𝓢(Minkowski4, ℂ)) 0
  simp [hz]

theorem bvPairing_field_antifield_eq_mul (lam : ℝ) (φ ψ : 𝓢(Minkowski4, ℂ)) :
    bvPairing lam (fieldEmbed φ) (antifieldEmbed ψ) = ∫ x, φ x * ψ x := by
  rw [bvPairing_field_antifield, integral_starProd_eq_integral_mul]

private lemma bvPairing_eq_zero_of_add_ne (lam : ℝ) {p q : ℤ} {x y : FieldAntifieldPair}
    (hx : x ∈ fieldAntifieldGrading p) (hy : y ∈ fieldAntifieldGrading q)
    (hne : p + q + (-3) ≠ 0) : bvPairing lam x y = 0 := by
  by_cases hp1 : p = 1
  · subst hp1; by_cases hq1 : q = 1
    · subst hq1; simp [(mem_fieldAntifieldGrading_one_iff x).mp hx,
        (mem_fieldAntifieldGrading_one_iff y).mp hy, bvPairing_eq_integral_mul]
    · rw [fieldAntifieldGrading_of_ne hq1 (by omega), Submodule.mem_bot] at hy; simp [hy]
  · by_cases hp2 : p = 2
    · subst hp2; by_cases hq2 : q = 2
      · subst hq2; simp [(mem_fieldAntifieldGrading_two_iff x).mp hx,
          (mem_fieldAntifieldGrading_two_iff y).mp hy, bvPairing_eq_integral_mul]
      · rw [fieldAntifieldGrading_of_ne (by omega) hq2, Submodule.mem_bot] at hy; simp [hy]
    · rw [fieldAntifieldGrading_of_ne hp1 hp2, Submodule.mem_bot] at hx; simp [hx]

/-- The pairing `bvPairing lam` is a graded symmetric pairing of degree `-3`
(`\label{Pairing}`). -/
theorem isGradedSymmetricPairing_bvPairing (lam : ℝ) :
    TauCeti.IsGradedSymmetricPairing fieldAntifieldInternalGrading (-3) (bvPairing lam) where
  apply_eq_zero_of_ne {p q x y} hx hy hne := by
    rw [fieldAntifieldInternalGrading_piece] at hx hy
    exact bvPairing_eq_zero_of_add_ne lam hx hy hne
  symm {p q x y} hx hy := by
    have hsym : bvPairing lam y x = bvPairing lam x y := by
      rw [bvPairing_eq_integral_mul, bvPairing_eq_integral_mul, add_comm]
      congr 1 <;> exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [fieldAntifieldInternalGrading_piece] at hx hy
    by_cases hsum : p + q + (-3) = 0
    · have hq : q = 3 - p := by omega
      have hev : Even (p * q) := by
        subst hq; rcases Int.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 - (k + k)), by ring⟩
        · exact ⟨(2 * k + 1) * (1 - k), by ring⟩
      rw [Int.negOnePow_even _ hev, one_smul, hsym]
    · have h0 := bvPairing_eq_zero_of_add_ne lam hx hy hsum; rw [h0, hsym, h0, smul_zero]

/-- Symmetry of the BV differential `bvDiff m` under `bvPairing lam`. -/
theorem bvPairing_kgOp_symm (lam m : ℝ) (a b : FieldAntifieldPair) :
    bvPairing lam (bvDiff m a) b = bvPairing lam a (bvDiff m b) := by
  rw [bvPairing_eq_integral_mul, bvPairing_eq_integral_mul, bvDiff_def, bvDiff_def]
  simp only [zero_apply, zero_mul, mul_zero, integral_zero, zero_add, add_zero]
  exact (integral_mul_kgOpCLM_symm m a.1 b.1).symm

/-- Standard $L_\infty$ unary bracket `μ₁(φ) = -(□ + m²) φ` (`\label{LBracketsStandard}`). -/
def stdMu1 (m : ℝ) : 𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) := kgOpCLM m

theorem stdMu1_def (m : ℝ) : stdMu1 m = kgOpCLM m := by rfl

@[simp] theorem stdMu1_apply (m : ℝ) (φ : 𝓢(Minkowski4, ℂ)) : stdMu1 m φ = kgOpCLM m φ := by rfl

/-- Standard $L_\infty$ binary bracket `μ₂(φ₁, φ₂) = (g/2)(φ₁ ⋆ φ₂ + φ₂ ⋆ φ₁)`
(`\label{LBracketsStandard}` L210). -/
def stdMu2 (lam g : ℝ) (φ₁ φ₂ : 𝓢(Minkowski4, ℂ)) : 𝓢(Minkowski4, ℂ) :=
  ((g / 2 : ℝ) : ℂ) • (starProd lam φ₁ φ₂ + starProd lam φ₂ φ₁)

theorem stdMu2_def (lam g : ℝ) (φ₁ φ₂ : 𝓢(Minkowski4, ℂ)) :
    stdMu2 lam g φ₁ φ₂ = ((g / 2 : ℝ) : ℂ) • (starProd lam φ₁ φ₂ + starProd lam φ₂ φ₁) := by
  rfl

@[simp] theorem stdMu2_apply (lam g : ℝ) (φ₁ φ₂ : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    stdMu2 lam g φ₁ φ₂ x =
      ((g / 2 : ℝ) : ℂ) * (starProd lam φ₁ φ₂ x + starProd lam φ₂ φ₁ x) := by
  rw [stdMu2_def, smul_apply, add_apply, smul_eq_mul]

/-- Strict graded symmetry `μ₂(φ₁, φ₂) = μ₂(φ₂, φ₁)` of the standard binary bracket. -/
theorem stdMu2_symm (lam g : ℝ) (φ₁ φ₂ : 𝓢(Minkowski4, ℂ)) :
    stdMu2 lam g φ₁ φ₂ = stdMu2 lam g φ₂ φ₁ := by simp only [stdMu2_def, add_comm]

/-- Braided $L_\infty$ unary bracket `μ₁^R(φ) = μ₁(φ)` (`\label{BraidedLBrackets}`). -/
def braidedMu1 (m : ℝ) : 𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) := kgOpCLM m

theorem braidedMu1_def (m : ℝ) : braidedMu1 m = kgOpCLM m := by rfl

@[simp] theorem braidedMu1_apply (m : ℝ) (φ : 𝓢(Minkowski4, ℂ)) :
    braidedMu1 m φ = kgOpCLM m φ := by rfl

theorem braidedMu1_eq_stdMu1 (m : ℝ) : braidedMu1 m = stdMu1 m := by rfl

/-- Braided $L_\infty$ binary bracket `μ₂^R(φ₁, φ₂) = g (φ₁ ⋆ φ₂)`
(`\label{BraidedLBrackets}` L327). -/
def braidedMu2 (lam g : ℝ) (φ₁ φ₂ : 𝓢(Minkowski4, ℂ)) : 𝓢(Minkowski4, ℂ) :=
  (g : ℂ) • starProd lam φ₁ φ₂

theorem braidedMu2_def (lam g : ℝ) (φ₁ φ₂ : 𝓢(Minkowski4, ℂ)) :
    braidedMu2 lam g φ₁ φ₂ = (g : ℂ) • starProd lam φ₁ φ₂ := by rfl

@[simp] theorem braidedMu2_apply (lam g : ℝ) (φ₁ φ₂ : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    braidedMu2 lam g φ₁ φ₂ x = (g : ℂ) * starProd lam φ₁ φ₂ x := by simp [braidedMu2_def]

/-- Braided commutativity of `braidedMu2` via `R⁻¹` (`\label{BraidedLBrackets}` L330). -/
theorem braidedMu2_braided_comm (lam g : ℝ) (φ₁ φ₂ : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    braidedMu2 lam g φ₁ φ₂ x = (g : ℂ) * (((2 * Real.pi : ℝ) ^ 8 : ℂ)⁻¹ *
      ∫ p, ∫ k, minkFourierCLM φ₂ p * minkFourierCLM φ₁ k *
        planeWave (starAdd lam (lambdaRot lam (-(2 * k 3)) p) (lambdaRot lam (2 * p 3) k)) x) :=
  by rw [braidedMu2_apply, starProd_braided_comm]

/-- Classical noncommutative $\phi^3$ action `S_cl` (`\label{S_class}` L196). -/
def classicalActionBV (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  ∫ x, ((2 : ℂ)⁻¹ * (φ x * kgOpCLM m φ x) -
    (g / 6 : ℂ) * starProd lam (starProd lam φ φ) φ x)

theorem classicalActionBV_def (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) :
    classicalActionBV lam m g φ = ∫ x, ((2 : ℂ)⁻¹ * (φ x * kgOpCLM m φ x) -
      (g / 6 : ℂ) * starProd lam (starProd lam φ φ) φ x) := by rfl

theorem classicalActionBV_eq_sub (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) :
    classicalActionBV lam m g φ = (2 : ℂ)⁻¹ * (∫ x, φ x * kgOpCLM m φ x) -
      (g / 6 : ℂ) * ∫ x, starProd lam (starProd lam φ φ) φ x := by
  rw [classicalActionBV_def, integral_sub ((integrable_schwartz_mul φ _).const_mul _)
    ((SchwartzMap.integrable _).const_mul _), integral_const_mul, integral_const_mul]

/-- Standard homotopy Maurer--Cartan action (`\label{S_class_Standard}` L223). -/
def stdMCAction (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  (2 : ℂ)⁻¹ * bvPairing lam (fieldEmbed φ) (antifieldEmbed (stdMu1 m φ)) -
    (6 : ℂ)⁻¹ * bvPairing lam (fieldEmbed φ) (antifieldEmbed (stdMu2 lam g φ φ))

theorem stdMCAction_def (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) :
    stdMCAction lam m g φ =
      (2 : ℂ)⁻¹ * bvPairing lam (fieldEmbed φ) (antifieldEmbed (stdMu1 m φ)) -
        (6 : ℂ)⁻¹ * bvPairing lam (fieldEmbed φ) (antifieldEmbed (stdMu2 lam g φ φ)) := by rfl

/-- Braided homotopy Maurer--Cartan action (`\label{S_class_Standard}` L332). -/
def braidedMCAction (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  (2 : ℂ)⁻¹ * bvPairing lam (fieldEmbed φ) (antifieldEmbed (braidedMu1 m φ)) -
    (6 : ℂ)⁻¹ * bvPairing lam (fieldEmbed φ) (antifieldEmbed (braidedMu2 lam g φ φ))

theorem braidedMCAction_def (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) :
    braidedMCAction lam m g φ =
      (2 : ℂ)⁻¹ * bvPairing lam (fieldEmbed φ) (antifieldEmbed (braidedMu1 m φ)) -
        (6 : ℂ)⁻¹ * bvPairing lam (fieldEmbed φ) (antifieldEmbed (braidedMu2 lam g φ φ)) := by
  rfl

/-- Both standard and braided MC actions reproduce `classicalActionBV`. -/
theorem stdMCAction_eq_classicalActionBV (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) :
    stdMCAction lam m g φ = classicalActionBV lam m g φ := by
  rw [stdMCAction_def, bvPairing_field_antifield_eq_mul, bvPairing_field_antifield, stdMu1_apply,
    stdMu2_def, ← two_smul ℂ (starProd lam φ φ), smul_smul, starProd_smul_right]
  simp_rw [smul_apply, smul_eq_mul, integral_const_mul, ← starProd_assoc]
  rw [classicalActionBV_eq_sub]; push_cast; ring

theorem braidedMCAction_eq_classicalActionBV (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) :
    braidedMCAction lam m g φ = classicalActionBV lam m g φ := by
  rw [braidedMCAction_def, bvPairing_field_antifield_eq_mul, bvPairing_field_antifield,
    braidedMu1_apply, braidedMu2_def, starProd_smul_right]
  simp_rw [smul_apply, smul_eq_mul, integral_const_mul, ← starProd_assoc]
  rw [classicalActionBV_eq_sub]; ring

/-- Maurer--Cartan equation of motion `F_φ = μ₁(φ) - (1/2) μ₂(φ, φ)`
(`\label{EoM_Standard}`). -/
def stdMCEOM (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) : 𝓢(Minkowski4, ℂ) :=
  stdMu1 m φ - (2 : ℂ)⁻¹ • stdMu2 lam g φ φ

theorem stdMCEOM_def (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) :
    stdMCEOM lam m g φ = stdMu1 m φ - (2 : ℂ)⁻¹ • stdMu2 lam g φ φ := by rfl

theorem stdMCEOM_eq_kgOp_sub (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) :
    stdMCEOM lam m g φ = kgOpCLM m φ - ((g / 2 : ℝ) : ℂ) • starProd lam φ φ := by
  rw [stdMCEOM_def, stdMu1_apply, stdMu2_def, ← two_smul ℂ (starProd lam φ φ), smul_smul,
    smul_smul]; congr 2; push_cast; ring

theorem braidedMCEOM_eq_stdMCEOM (lam m g : ℝ) (φ : 𝓢(Minkowski4, ℂ)) :
    braidedMu1 m φ - (2 : ℂ)⁻¹ • braidedMu2 lam g φ φ = stdMCEOM lam m g φ := by
  rw [stdMCEOM_eq_kgOp_sub, braidedMu1_apply, braidedMu2_def, smul_smul]; congr 2; push_cast; ring

private lemma hasDerivAt_cubic_poly (c₀ c₁ c₂ c₃ : ℂ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + (t : ℂ) * c₁ + (t : ℂ) ^ 2 * c₂ + (t : ℂ) ^ 3 * c₃) c₁ 0 :=
  (((((hasDerivAt_const (0 : ℝ) c₀).add (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const c₁)).add
    ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).pow 2).mul_const c₂)).add
    ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).pow 3).mul_const c₃)).congr_deriv
    (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- First-variation Euler--Lagrange theorem: the directional derivative of `classicalActionBV` at
`φ` along `η` equals `⟨η, F_φ⟩`. -/
theorem hasDerivAt_classicalActionBV (lam m g : ℝ) (φ η : 𝓢(Minkowski4, ℂ)) :
    HasDerivAt (fun t : ℝ ↦ classicalActionBV lam m g (φ + (t : ℂ) • η))
      (bvPairing lam (fieldEmbed η) (antifieldEmbed (stdMCEOM lam m g φ))) 0 := by
  let Q (a b : 𝓢(Minkowski4, ℂ)) : ℂ := bvPairing 0 (fieldEmbed a) (antifieldEmbed (kgOpCLM m b))
  let T (a b c : 𝓢(Minkowski4, ℂ)) : ℂ := ∫ x, starProd lam (starProd lam a b) c x
  have hQ_lin : ∀ t : ℝ, Q (φ + (t : ℂ) • η) (φ + (t : ℂ) • η) =
      Q φ φ + (t : ℂ) * (Q φ η + Q η φ) + (t : ℂ) ^ 2 * Q η η := fun t ↦ by
    simp only [Q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hQ_symm : Q φ η = Q η φ := by
    dsimp only [Q]; rw [bvPairing_field_antifield_eq_mul, bvPairing_field_antifield_eq_mul,
      integral_mul_kgOpCLM_symm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hT1 : T η φ φ = T φ φ η := by dsimp only [T]; rw [integral_starProd_cyclic]
  have hT2 : T φ η φ = T φ φ η := by
    dsimp only [T]; rw [integral_starProd_cyclic, integral_starProd_cyclic]
  have hTm : T φ φ η = ∫ x, η x * starProd lam φ φ x := by
    dsimp only [T]; rw [integral_starProd_eq_integral_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hpair : bvPairing lam (fieldEmbed η) (antifieldEmbed (stdMCEOM lam m g φ)) =
      (2 : ℂ)⁻¹ * (Q φ η + Q η φ) - (g / 6 : ℂ) * (T η φ φ + T φ η φ + T φ φ η) := by
    rw [bvPairing_field_antifield_eq_mul, stdMCEOM_eq_kgOp_sub, hQ_symm, hT1, hT2, hTm]
    simp_rw [sub_apply, smul_apply, smul_eq_mul, mul_sub, mul_left_comm (η _)]
    rw [integral_sub (integrable_schwartz_mul η _) ((integrable_schwartz_mul η _).const_mul _),
      integral_const_mul]; simp only [Q, bvPairing_field_antifield_eq_mul]; push_cast; ring
  have ha : ∀ a b : 𝓢(Minkowski4, ℂ), (∫ x, (a + b) x) = (∫ x, a x) + ∫ x, b x :=
    fun a b ↦ integral_add a.integrable b.integrable
  have hs : ∀ (c : ℂ) (a : 𝓢(Minkowski4, ℂ)), (∫ x, (c • a) x) = c * ∫ x, a x :=
    fun _ _ ↦ integral_const_mul _ _
  rw [show (fun t : ℝ ↦ classicalActionBV lam m g (φ + (t : ℂ) • η)) = fun t : ℝ ↦
      ((2 : ℂ)⁻¹ * Q φ φ - (g / 6 : ℂ) * T φ φ φ) +
      (t : ℂ) * bvPairing lam (fieldEmbed η) (antifieldEmbed (stdMCEOM lam m g φ)) +
      (t : ℂ) ^ 2 * ((2 : ℂ)⁻¹ * Q η η - (g / 6 : ℂ) * (T φ η η + T η φ η + T η η φ)) +
      (t : ℂ) ^ 3 * (-(g / 6 : ℂ) * T η η η) from funext fun t ↦ by
    let P := starProd lam
    have hstar : P (P (φ + (t : ℂ) • η) (φ + (t : ℂ) • η)) (φ + (t : ℂ) • η) =
        P (P φ φ) φ + (t : ℂ) • (P (P η φ) φ + P (P φ η) φ + P (P φ φ) η) +
        (t : ℂ) ^ 2 • (P (P φ η) η + P (P η φ) η + P (P η η) φ) +
        (t : ℂ) ^ 3 • P (P η η) η := by
      simp only [P, starProd_add_left, starProd_add_right, starProd_smul_left, starProd_smul_right,
        smul_add, smul_smul, sq, pow_three]; module
    rw [classicalActionBV_eq_sub, ← bvPairing_field_antifield_eq_mul 0]
    change (2 : ℂ)⁻¹ * Q (φ + (t : ℂ) • η) _ - (g / 6 : ℂ) * (∫ x, _) = _
    dsimp only [P] at hstar
    rw [hQ_lin, hstar]; simp only [ha, hs]; dsimp only [T]; rw [hpair]; ring]
  exact hasDerivAt_cubic_poly _ _ _ _

theorem firstVariation_classicalActionBV_eq_zero_of_stdMCEOM {lam m g : ℝ}
    {φ : 𝓢(Minkowski4, ℂ)} (heom : stdMCEOM lam m g φ = 0) (η : 𝓢(Minkowski4, ℂ)) :
    deriv (fun t : ℝ ↦ classicalActionBV lam m g (φ + (t : ℂ) • η)) 0 = 0 := by
  have hd := hasDerivAt_classicalActionBV lam m g φ η; rw [heom, map_zero, map_zero] at hd
  exact hd.deriv

/-- Finite-mode cubic scalar BV action in `DifferentialGraded.BVAlgebra ℂ (Fin N) Empty`
purely in even fields `bvEvenField`. -/
def finiteModeActionBV {N : ℕ} (K : Fin N → Fin N → ℂ)
    (C : Fin N → Fin N → Fin N → ℂ) (g : ℂ) : DifferentialGraded.BVAlgebra ℂ (Fin N) Empty :=
  (2 : ℂ)⁻¹ • (∑ i : Fin N, ∑ j : Fin N,
      K i j • (DifferentialGraded.bvEvenField i * DifferentialGraded.bvEvenField j)) -
    (g / 6) • (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      C i j k • (DifferentialGraded.bvEvenField i * DifferentialGraded.bvEvenField j *
        DifferentialGraded.bvEvenField k))

theorem finiteModeActionBV_def {N : ℕ} (K : Fin N → Fin N → ℂ)
    (C : Fin N → Fin N → Fin N → ℂ) (g : ℂ) :
    finiteModeActionBV K C g = (2 : ℂ)⁻¹ • (∑ i : Fin N, ∑ j : Fin N,
        K i j • (DifferentialGraded.bvEvenField i * DifferentialGraded.bvEvenField j)) -
      (g / 6) • (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        C i j k • (DifferentialGraded.bvEvenField i * DifferentialGraded.bvEvenField j *
          DifferentialGraded.bvEvenField k)) := by rfl

theorem finiteModeActionBV_mem_zero {N : ℕ} (K : Fin N → Fin N → ℂ)
    (C : Fin N → Fin N → Fin N → ℂ) (g : ℂ) :
    finiteModeActionBV K C g ∈ DifferentialGraded.bvGrading ℂ (Fin N) Empty 0 := by
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ ?_))
  · simpa using SetLike.mul_mem_graded (DifferentialGraded.bvEvenField_mem_zero i)
      (DifferentialGraded.bvEvenField_mem_zero j)
  · simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (DifferentialGraded.bvEvenField_mem_zero i) (DifferentialGraded.bvEvenField_mem_zero j))
      (DifferentialGraded.bvEvenField_mem_zero k)

/-- `finiteModeActionBV` satisfies the Classical Master Equation `{S_cl, S_cl}_BV = 0`. -/
theorem isClassicalMasterEquation_finiteModeActionBV {N : ℕ} (K : Fin N → Fin N → ℂ)
    (C : Fin N → Fin N → Fin N → ℂ) (g : ℂ) :
    DifferentialGraded.IsClassicalMasterEquation (finiteModeActionBV K C g) := by
  rw [DifferentialGraded.isClassicalMasterEquation_iff,
    DifferentialGraded.bvBracket_of_mem_zero_left (finiteModeActionBV_mem_zero K C g)]
  have hmem (i j : Fin N) : (DifferentialGraded.bvEvenField (R := ℂ) (ι₁ := Empty) i *
      DifferentialGraded.bvEvenField j) ∈ DifferentialGraded.bvGrading ℂ (Fin N) Empty 0 := by
    simpa using SetLike.mul_mem_graded
      (DifferentialGraded.bvEvenField_mem_zero i) (DifferentialGraded.bvEvenField_mem_zero j)
  have hanti (r : Fin N) : DifferentialGraded.bvDerivAntifieldEven (R := ℂ) (ι₁ := Empty) r
      (finiteModeActionBV K C g) = 0 := by
    have hsd := DifferentialGraded.isSuperderivation_bvDerivAntifieldEven (R := ℂ)
      (ι₀ := Fin N) (ι₁ := Empty) r
    have h2 (i j : Fin N) : DifferentialGraded.bvDerivAntifieldEven (R := ℂ) (ι₁ := Empty) r
        (DifferentialGraded.bvEvenField i * DifferentialGraded.bvEvenField j) = 0 := by
      rw [hsd.leibniz (DifferentialGraded.bvEvenField_mem_zero i)]; simp
    have h3 (i j k : Fin N) : DifferentialGraded.bvDerivAntifieldEven (R := ℂ) (ι₁ := Empty) r
        (DifferentialGraded.bvEvenField i * DifferentialGraded.bvEvenField j *
          DifferentialGraded.bvEvenField k) = 0 := by
      rw [hsd.leibniz (hmem i j), h2 i j]; simp
    simp only [finiteModeActionBV_def, map_sub, map_smul, map_sum, h2, h3, smul_zero,
      Finset.sum_const_zero, sub_self]
  simp only [hanti, mul_zero, zero_mul, add_zero, Finset.sum_const_zero,
    Fintype.sum_empty, sub_zero]

theorem finiteModeActionBV_nontrivial :
    finiteModeActionBV (N := 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) 1 ≠ 0 := by
  intro h
  let D := DifferentialGraded.bvDerivFieldEven (R := ℂ) (ι₀ := Fin 1) (ι₁ := Empty) 0
  let x := DifferentialGraded.bvEvenField (R := ℂ) (ι₀ := Fin 1) (ι₁ := Empty) 0
  have hsd := DifferentialGraded.isSuperderivation_bvDerivFieldEven (R := ℂ)
    (ι₀ := Fin 1) (ι₁ := Empty) 0
  have hx0 : x ∈ DifferentialGraded.bvGrading ℂ (Fin 1) Empty 0 :=
    DifferentialGraded.bvEvenField_mem_zero 0
  have hDx : D x = 1 := DifferentialGraded.bvDerivFieldEven_evenField_self 0
  have hd1 : D (x * x) = (2 : ℂ) • x := by
    rw [hsd.leibniz hx0, hDx, one_mul, mul_one,
      Superalgebra.koszulSign_zero_left, one_smul, two_smul]
  have hd2 : D (x * x * x) = (3 : ℂ) • (x * x) := by
    rw [hsd.leibniz (by simpa using SetLike.mul_mem_graded hx0 hx0), hd1, hDx, mul_one,
      Superalgebra.koszulSign_zero_left, one_smul, smul_mul_assoc,
      show (2 : ℂ) • (x * x) + x * x = (3 : ℂ) • (x * x) by
        nth_rw 2 [← one_smul ℂ (x * x)]; rw [← add_smul]; norm_num]
  have hD1 : D (finiteModeActionBV (N := 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) 1) =
      x - (2 : ℂ)⁻¹ • (x * x) := by
    rw [show finiteModeActionBV (N := 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) 1 =
        (2 : ℂ)⁻¹ • (x * x) - (1 / 6 : ℂ) • (x * x * x) by
      simp only [finiteModeActionBV_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, one_smul]; rfl]
    rw [map_sub, map_smul, map_smul, hd1, hd2, smul_smul, smul_smul,
      show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul,
      show (1 / 6 : ℂ) * 3 = (2 : ℂ)⁻¹ by norm_num]
  have hD2 : D (D (finiteModeActionBV (N := 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) 1)) =
      (1 : DifferentialGraded.BVAlgebra ℂ (Fin 1) Empty) - x := by
    rw [hD1, map_sub, hDx, map_smul, hd1, smul_smul,
      show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul]
  have hD3 : D (D (D (finiteModeActionBV (N := 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) 1))) =
      -(1 : DifferentialGraded.BVAlgebra ℂ (Fin 1) Empty) := by
    rw [hD2, map_sub, hsd.map_one, hDx, zero_sub]
  have hev := congrArg
    (Superalgebra.semiFreeEval (R := ℂ) (ι₀ := Fin 1 ⊕ Empty) (ι₁ := Empty ⊕ Fin 1) 0)
    (show -(1 : DifferentialGraded.BVAlgebra ℂ (Fin 1) Empty) = 0 by
      rw [← hD3, h, map_zero, map_zero, map_zero])
  simp only [map_neg, map_one, map_zero] at hev; norm_num at hev

end Papers.arxiv_2604_28114

end
