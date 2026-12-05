module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morten Jakobsen, Jakob Seierstad Stokke,
   Kundan Kumar, Florin Adrian Radu, "Frequency Domain Biot--Allard Equations for Isotropic and
   Anisotropic Poroelastic Media: Two-field formulations and iterative splitting",
   arXiv:2609.07388, https://arxiv.org/abs/2609.07388. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import PaperLib.Analysis.MagneticSchrodinger.ComplexSobolev
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev

import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex Sobolev Spaces, Sesquilinear Inner Products, and Weak Differential Operators

Foundational complex Hilbert/Sobolev carriers (`ComplexL2`, `ComplexH1`, `ComplexH10`, and vector/
matrix `PiLp 2` spaces), the physics/PDE sesquilinear inner product `sesqInner` (Section 3.1),
complex weak differential operators (`complexPartialDerivL`, `complexGradL`, `complexVecGradL`,
`complexDivL`, `complexSymmStrainL`), weak integration by parts, the complex Dirichlet Poincaré
inequality (`IsPoincareConstant`), and distributional matrix row-divergence (`HasWeakRowDivOn`)
for `arXiv:2609.07388`, proved under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_07388

open Bornology Filter MagneticSchrodinger MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Physics/PDE Sesquilinear Inner Product -/

section SesqInner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Sesquilinear inner product linear in the first argument and conjugate-linear in the second
argument (`sesqInner x y = ⟪y, x⟫_ℂ`), matching Section 3.1. -/
def sesqInner (x y : H) : ℂ := ⟪y, x⟫_ℂ
theorem sesqInner_def (x y : H) : sesqInner x y = ⟪y, x⟫_ℂ := by rfl
@[simp] theorem sesqInner_zero_left (y : H) : sesqInner 0 y = 0 := inner_zero_right y
@[simp] theorem sesqInner_zero_right (x : H) : sesqInner x 0 = 0 := inner_zero_left x
@[simp] theorem sesqInner_add_left (x₁ x₂ y : H) :
    sesqInner (x₁ + x₂) y = sesqInner x₁ y + sesqInner x₂ y := inner_add_right y x₁ x₂
@[simp] theorem sesqInner_add_right (x y₁ y₂ : H) :
    sesqInner x (y₁ + y₂) = sesqInner x y₁ + sesqInner x y₂ := inner_add_left y₁ y₂ x
@[simp] theorem sesqInner_neg_left (x y : H) : sesqInner (-x) y = -sesqInner x y :=
  inner_neg_right y x
@[simp] theorem sesqInner_neg_right (x y : H) : sesqInner x (-y) = -sesqInner x y :=
  inner_neg_left y x
@[simp] theorem sesqInner_sub_left (x₁ x₂ y : H) :
    sesqInner (x₁ - x₂) y = sesqInner x₁ y - sesqInner x₂ y := inner_sub_right y x₁ x₂
@[simp] theorem sesqInner_sub_right (x y₁ y₂ : H) :
    sesqInner x (y₁ - y₂) = sesqInner x y₁ - sesqInner x y₂ := inner_sub_left y₁ y₂ x
@[simp] theorem sesqInner_smul_left (c : ℂ) (x y : H) :
    sesqInner (c • x) y = c * sesqInner x y := inner_smul_right y x c
@[simp] theorem sesqInner_smul_right (c : ℂ) (x y : H) :
    sesqInner x (c • y) = star c * sesqInner x y := inner_smul_left y x c
@[simp] theorem sesqInner_real_smul_left (r : ℝ) (x y : H) :
    sesqInner (r • x) y = (r : ℂ) * sesqInner x y := by rw [← Complex.coe_smul, sesqInner_smul_left]
theorem sesqInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → H) (y : H) :
    sesqInner (∑ i ∈ s, f i) y = ∑ i ∈ s, sesqInner (f i) y := inner_sum s f y
theorem sesqInner_sum_right {ι : Type*} (s : Finset ι) (x : H) (g : ι → H) :
    sesqInner x (∑ i ∈ s, g i) = ∑ i ∈ s, sesqInner x (g i) := sum_inner s g x
@[simp] theorem sesqInner_self (x : H) : sesqInner x x = (‖x‖ : ℂ) ^ 2 :=
  inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
theorem re_sesqInner_self (x : H) : (sesqInner x x).re = ‖x‖ ^ 2 := by
  rw [sesqInner_self, ← Complex.ofReal_pow, Complex.ofReal_re]
theorem conj_sesqInner (x y : H) : star (sesqInner x y) = sesqInner y x := inner_conj_symm x y
theorem re_sesqInner_eq_re_inner (x y : H) : (sesqInner x y).re = (⟪x, y⟫_ℂ).re := by
  rw [← conj_sesqInner y x]; rfl
theorem re_sesqInner_comm (x y : H) : (sesqInner x y).re = (sesqInner y x).re := by
  rw [← conj_sesqInner x y]; rfl
theorem norm_sesqInner_le (x y : H) : ‖sesqInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [sesqInner_def, mul_comm]; exact norm_inner_le_norm y x
theorem abs_re_sesqInner_le (x y : H) : |(sesqInner x y).re| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_re_le_norm _).trans (norm_sesqInner_le x y)

private theorem sesqInner_add_I_smul (a₁ a₂ b₁ b₂ : H) :
    sesqInner (a₁ + Complex.I • a₂) (b₁ + Complex.I • b₂) =
      sesqInner a₁ b₁ - Complex.I * sesqInner a₁ b₂ +
        Complex.I * sesqInner a₂ b₁ + sesqInner a₂ b₂ := by
  simp only [sesqInner_add_left, sesqInner_add_right, sesqInner_smul_left, sesqInner_smul_right,
    Complex.star_def, Complex.conj_I]
  calc _ = sesqInner a₁ b₁ - Complex.I * sesqInner a₁ b₂ + Complex.I * sesqInner a₂ b₁ -
        (Complex.I * Complex.I) * sesqInner a₂ b₂ := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring
end SesqInner

theorem sesqInner_piLp {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] (x y : PiLp 2 E) :
    sesqInner x y = ∑ i, sesqInner (x i) (y i) := by simp only [sesqInner_def, PiLp.inner_apply]
/-- Integral formula for `sesqInner` on `Lp ℂ 2 μ`: `∫ x, f x * star (g x) ∂μ`. -/
theorem sesqInner_lp2_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℂ 2 μ) : sesqInner f g = ∫ x, f x * star (g x) ∂μ := by
  rw [sesqInner_def, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply])

/-! ### 2. Complex `L²` and Sobolev Function Spaces -/

/-- Euclidean coordinate space `ℝ^d`. -/
abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Complex scalar space `L²(Ω; ℂ)` on an open domain `Ω ⊆ ℝ^d`. -/
abbrev ComplexL2 {d : ℕ} (Ω : Opens (Euclid d)) := Lp ℂ 2 (volume.restrict (Ω : Set (Euclid d)))
/-- Complex vector space `L²(Ω; ℂ^d)` with the `ℓ²` product norm. -/
abbrev ComplexL2Vec (d : ℕ) (Ω : Opens (Euclid d)) := PiLp 2 (fun _ : Fin d ↦ ComplexL2 Ω)
/-- Complex matrix space `L²(Ω; ℂ^{d×d})` with the Frobenius-`L²` norm. -/
abbrev ComplexL2Mat (d : ℕ) (Ω : Opens (Euclid d)) := PiLp 2 (fun _ : Fin d ↦ ComplexL2Vec d Ω)
/-- Complex first-order Sobolev space `H¹(Ω; ℂ)`. -/
abbrev ComplexH1 {d : ℕ} (Ω : Opens (Euclid d)) := ComplexW12 volume Ω
/-- Complex vector Sobolev space `H¹(Ω; ℂ^d)`. -/
abbrev ComplexH1Vec (d : ℕ) (Ω : Opens (Euclid d)) := PiLp 2 (fun _ : Fin d ↦ ComplexH1 Ω)

section PiLpHelpers
private def complexPiLpMapL {d : ℕ} {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) : PiLp 2 (fun _ : Fin d ↦ X) →L[ℂ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun u := WithLp.toLp 2 (fun i ↦ T (u i))
      map_add' u v := PiLp.ext fun i ↦ map_add T (u i) (v i)
      map_smul' c u := PiLp.ext fun i ↦ map_smul T c (u i) }
    ‖T‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))
private theorem norm_complexPiLpMapL_le_of_le {d : ℕ} {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (u : PiLp 2 (fun _ : Fin d ↦ X)) :
    ‖complexPiLpMapL T u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ ↦ by gcongr; exact hT (u i)) (norm_nonneg u)
private def complexPiLpProjL {d : ℕ} {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] (i : Fin d) :
    PiLp 2 (fun _ : Fin d ↦ X) →L[ℂ] X :=
  LinearMap.mkContinuous { toFun u := u i, map_add' _ _ := rfl, map_smul' _ _ := rfl } 1 fun u ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]; exact PiLp.norm_apply_le u i
end PiLpHelpers

section SpacesAndEmbeddings
variable {d : ℕ} {Ω : Opens (Euclid d)}
/-- Homogeneous Dirichlet `ℂ`-submodule `H¹₀(Ω; ℂ) ⊆ H¹(Ω; ℂ)`. -/
def complexH10Submodule (Ω : Opens (Euclid d)) : Submodule ℂ (ComplexH1 Ω) where
  carrier := {u | u.re ∈ w1p0Submodule volume Ω 2 ∧ u.im ∈ w1p0Submodule volume Ω 2}
  zero_mem' := by
    let S := (w1p0Submodule volume Ω 2).toSubmodule
    change (0 : ComplexH1 Ω).re ∈ S ∧ (0 : ComplexH1 Ω).im ∈ S; simp [S.zero_mem]
  add_mem' {u v} hu hv := by
    let S := (w1p0Submodule volume Ω 2).toSubmodule
    change (u + v).re ∈ S ∧ (u + v).im ∈ S; rw [ComplexW12.re_add, ComplexW12.im_add]
    exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
  smul_mem' c {u} hu := by
    let S := (w1p0Submodule volume Ω 2).toSubmodule
    change (c • u).re ∈ S ∧ (c • u).im ∈ S; rw [ComplexW12.re_smul, ComplexW12.im_smul]
    exact ⟨sub_mem (S.smul_mem c.re hu.1) (S.smul_mem c.im hu.2),
      add_mem (S.smul_mem c.im hu.1) (S.smul_mem c.re hu.2)⟩
@[simp] theorem mem_complexH10Submodule_iff (u : ComplexH1 Ω) : u ∈ complexH10Submodule Ω ↔
    u.re ∈ w1p0Submodule volume Ω 2 ∧ u.im ∈ w1p0Submodule volume Ω 2 := by rfl
theorem isClosed_complexH10Submodule (Ω : Opens (Euclid d)) :
    IsClosed (complexH10Submodule Ω : Set (ComplexH1 Ω)) := by
  let W0 : Set (W1p volume Ω 2) := w1p0Submodule volume Ω 2
  have heq : (complexH10Submodule Ω : Set (ComplexH1 Ω)) =
      (ComplexW12.rePart ⁻¹' W0) ∩ (ComplexW12.imPart ⁻¹' W0) := by ext u; simp [W0]
  rw [heq]; exact ((w1p0Submodule volume Ω 2).isClosed.preimage ComplexW12.rePart.continuous).inter
    ((w1p0Submodule volume Ω 2).isClosed.preimage ComplexW12.imPart.continuous)
/-- Completeness of the closed homogeneous Dirichlet submodule `complexH10Submodule Ω`. -/
instance instCompleteSpaceComplexH10Submodule (Ω : Opens (Euclid d)) :
    CompleteSpace ↥(complexH10Submodule Ω) := (isClosed_complexH10Submodule Ω).completeSpace_coe

/-- Homogeneous Dirichlet complex Sobolev space `H¹₀(Ω; ℂ)` as a nominal Hilbert carrier
wrapping `u ∈ complexH10Submodule Ω`. -/
@[ext]
structure ComplexH10 {d : ℕ} (Ω : Opens (Euclid d)) where
  /-- Underlying `H¹(Ω; ℂ)` Sobolev function. -/
  val : ComplexH1 Ω
  /-- Membership witness that `Re val, Im val ∈ W¹'²₀(Ω)`. -/
  mem : val ∈ complexH10Submodule Ω

namespace ComplexH10
/-- Zero element of `ComplexH10 Ω`. -/
instance instZero : Zero (ComplexH10 Ω) := ⟨⟨0, (complexH10Submodule Ω).zero_mem⟩⟩
/-- Addition on `ComplexH10 Ω`. -/
instance instAdd : Add (ComplexH10 Ω) := ⟨fun u v ↦ ⟨u.val + v.val, add_mem u.mem v.mem⟩⟩
/-- Negation on `ComplexH10 Ω`. -/
instance instNeg : Neg (ComplexH10 Ω) := ⟨fun u ↦ ⟨-u.val, neg_mem u.mem⟩⟩
/-- Subtraction on `ComplexH10 Ω`. -/
instance instSub : Sub (ComplexH10 Ω) := ⟨fun u v ↦ ⟨u.val - v.val, sub_mem u.mem v.mem⟩⟩
/-- Natural-number scalar multiplication on `ComplexH10 Ω`. -/
instance instSMulNat : SMul ℕ (ComplexH10 Ω) := ⟨fun n u ↦ ⟨n • u.val, nsmul_mem u.mem n⟩⟩
/-- Integer scalar multiplication on `ComplexH10 Ω`. -/
instance instSMulInt : SMul ℤ (ComplexH10 Ω) := ⟨fun n u ↦ ⟨n • u.val, zsmul_mem u.mem n⟩⟩
/-- Complex scalar multiplication on `ComplexH10 Ω`. -/
instance instSMulComplex : SMul ℂ (ComplexH10 Ω) :=
  ⟨fun c u ↦ ⟨c • u.val, (complexH10Submodule Ω).smul_mem c u.mem⟩⟩
@[simp] theorem val_zero : (0 : ComplexH10 Ω).val = 0 := by rfl
@[simp] theorem val_add (u v : ComplexH10 Ω) : (u + v).val = u.val + v.val := by rfl
@[simp] theorem val_neg (u : ComplexH10 Ω) : (-u).val = -u.val := by rfl
@[simp] theorem val_sub (u v : ComplexH10 Ω) : (u - v).val = u.val - v.val := by rfl
@[simp] theorem val_smul (c : ℂ) (u : ComplexH10 Ω) : (c • u).val = c • u.val := by rfl
/-- Additive commutative group structure on `ComplexH10 Ω`. -/
instance instAddCommGroup : AddCommGroup (ComplexH10 Ω) :=
  Function.Injective.addCommGroup ComplexH10.val (fun _ _ h ↦ ComplexH10.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Normed additive commutative group structure induced from `ComplexH1 Ω`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ComplexH10 Ω) :=
  NormedAddCommGroup.induced (ComplexH10 Ω) (ComplexH1 Ω)
    ({ toFun := ComplexH10.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      ComplexH10 Ω →+ ComplexH1 Ω)
    (fun _ _ h ↦ ComplexH10.ext h)
theorem norm_eq_val (u : ComplexH10 Ω) : ‖u‖ = ‖u.val‖ := by rfl
private theorem edist_eq_val (u v : ComplexH10 Ω) : edist u v = edist u.val v.val := by rfl
/-- Complex vector space structure on `ComplexH10 Ω`. -/
instance instModuleComplex : Module ℂ (ComplexH10 Ω) where
  one_smul u := by apply ComplexH10.ext; simp [val_smul]
  mul_smul c d u := by apply ComplexH10.ext; simp [val_smul, mul_smul]
  smul_zero c := by apply ComplexH10.ext; simp [val_smul, val_zero]
  smul_add c u v := by apply ComplexH10.ext; simp [val_smul, val_add, smul_add]
  add_smul c d u := by apply ComplexH10.ext; simp [val_smul, val_add, add_smul]
  zero_smul u := by apply ComplexH10.ext; simp [val_smul, val_zero]
/-- Complex inner-product space structure inherited from `ComplexH1 Ω`. -/
instance instInnerProductSpaceComplex : InnerProductSpace ℂ (ComplexH10 Ω) where
  norm_smul_le c u := by simp only [norm_eq_val, val_smul]; exact norm_smul_le c u.val
  inner u v := ⟪u.val, v.val⟫_ℂ
  norm_sq_eq_re_inner u := by simp only [norm_eq_val]; exact norm_sq_eq_re_inner u.val
  conj_inner_symm u v := InnerProductSpace.conj_inner_symm u.val v.val
  add_left u v w := InnerProductSpace.add_left u.val v.val w.val
  smul_left u v c := by simp only [val_smul]; exact InnerProductSpace.smul_left u.val v.val c
/-- Completeness of `ComplexH10 Ω` via isometry onto `complexH10Submodule Ω`. -/
instance instCompleteSpace (Ω : Opens (Euclid d)) : CompleteSpace (ComplexH10 Ω) :=
  ({ toFun u := (⟨u.val, u.mem⟩ : ↥(complexH10Submodule Ω))
     invFun u := ⟨u.1, u.2⟩
     left_inv _ := rfl
     right_inv _ := rfl
     isometry_toFun u v := by
       dsimp only; rw [Subtype.edist_eq, edist_eq_val] } :
    ComplexH10 Ω ≃ᵢ ↥(complexH10Submodule Ω)).completeSpace
/-- Completeness of the full submodule `⊤ ≤ ComplexH10 Ω`. -/
instance instCompleteSpaceTop (Ω : Opens (Euclid d)) :
    CompleteSpace (⊤ : Submodule ℂ (ComplexH10 Ω)) :=
  isClosed_univ.completeSpace_coe
end ComplexH10

/-- Homogeneous Dirichlet complex vector Sobolev space `H¹₀(Ω; ℂ^d)`. -/
abbrev ComplexH10Vec (d : ℕ) (Ω : Opens (Euclid d)) := PiLp 2 (fun _ : Fin d ↦ ComplexH10 Ω)
/-- Completeness of the full submodule `⊤ ≤ ComplexH10Vec d Ω`. -/
instance instCompleteSpaceTopComplexH10Vec (d : ℕ) (Ω : Opens (Euclid d)) :
    CompleteSpace (⊤ : Submodule ℂ (ComplexH10Vec d Ω)) :=
  isClosed_univ.completeSpace_coe
/-- Isometric `ℂ`-linear inclusion `H¹₀(Ω; ℂ) →L[ℂ] H¹(Ω; ℂ)`. -/
def complexH10InclL : ComplexH10 Ω →L[ℂ] ComplexH1 Ω :=
  LinearMap.mkContinuous
    { toFun := ComplexH10.val
      map_add' := fun u v ↦ ComplexH10.val_add u v
      map_smul' := fun c u ↦ ComplexH10.val_smul c u }
    1 fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ComplexH10.norm_eq_val]
theorem complexH10InclL_def :
    complexH10InclL (Ω := Ω) = LinearMap.mkContinuous
      { toFun := ComplexH10.val
        map_add' := fun u v ↦ ComplexH10.val_add u v
        map_smul' := fun c u ↦ ComplexH10.val_smul c u }
      1 fun u ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, ComplexH10.norm_eq_val] := by rfl
theorem complexH10InclL_apply (u : ComplexH10 Ω) : complexH10InclL u = u.val := by rfl
@[simp] theorem norm_complexH10InclL (u : ComplexH10 Ω) : ‖complexH10InclL u‖ = ‖u‖ := by
  rw [complexH10InclL_apply, ComplexH10.norm_eq_val]
/-- Contractive `ℂ`-linear value embedding `H¹(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)`. -/
def complexH1ToL2L : ComplexH1 Ω →L[ℂ] ComplexL2 Ω := ComplexW12.toLp
theorem complexH1ToL2L_def : complexH1ToL2L (Ω := Ω) = ComplexW12.toLp := by rfl
theorem complexH1ToL2L_apply (u : ComplexH1 Ω) : complexH1ToL2L u = ComplexW12.toLp u := by rfl
theorem complexH1ToL2L_apply_ae (u : ComplexH1 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      complexH1ToL2L u x = (W1p.value u.re x : ℂ) + Complex.I * (W1p.value u.im x : ℂ) := by
  simpa only [complexH1ToL2L_apply, ComplexW12.rePart_apply, ComplexW12.imPart_apply] using
    ComplexW12.toLp_apply_ae u
theorem norm_complexH1ToL2L_sq (u : ComplexH1 Ω) :
    ‖complexH1ToL2L u‖ ^ 2 = ‖W1p.value u.re‖ ^ 2 + ‖W1p.value u.im‖ ^ 2 := by
  rw [complexH1ToL2L_apply]; exact ComplexW12.norm_toLp_sq u
theorem norm_complexH1ToL2L_le (u : ComplexH1 Ω) : ‖complexH1ToL2L u‖ ≤ ‖u‖ := by
  rw [complexH1ToL2L_apply]; exact ComplexW12.norm_toLp_le u
/-- Value embedding `H¹₀(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)`. -/
def complexH10ToL2L : ComplexH10 Ω →L[ℂ] ComplexL2 Ω := complexH1ToL2L.comp complexH10InclL
theorem complexH10ToL2L_def :
    complexH10ToL2L (Ω := Ω) = complexH1ToL2L.comp complexH10InclL := by rfl
theorem complexH10ToL2L_apply (u : ComplexH10 Ω) :
    complexH10ToL2L u = complexH1ToL2L (complexH10InclL u) := by rfl
theorem norm_complexH10ToL2L_le (u : ComplexH10 Ω) : ‖complexH10ToL2L u‖ ≤ ‖u‖ := by
  rw [complexH10ToL2L_apply, ← norm_complexH10InclL]; exact norm_complexH1ToL2L_le _
/-- Vector value embedding `H¹(Ω; ℂ^d) →L[ℂ] L²(Ω; ℂ^d)`. -/
def complexH1VecToL2L : ComplexH1Vec d Ω →L[ℂ] ComplexL2Vec d Ω := complexPiLpMapL complexH1ToL2L
@[simp] theorem complexH1VecToL2L_apply (v : ComplexH1Vec d Ω) (i : Fin d) :
    complexH1VecToL2L v i = complexH1ToL2L (v i) := by rfl
theorem norm_complexH1VecToL2L_le (v : ComplexH1Vec d Ω) : ‖complexH1VecToL2L v‖ ≤ ‖v‖ :=
  norm_complexPiLpMapL_le_of_le complexH1ToL2L norm_complexH1ToL2L_le v
/-- Isometric vector inclusion `H¹₀(Ω; ℂ^d) →L[ℂ] H¹(Ω; ℂ^d)`. -/
def complexH10VecInclL : ComplexH10Vec d Ω →L[ℂ] ComplexH1Vec d Ω :=
  complexPiLpMapL complexH10InclL
@[simp] theorem complexH10VecInclL_apply (v : ComplexH10Vec d Ω) (i : Fin d) :
    complexH10VecInclL v i = complexH10InclL (v i) := by rfl
@[simp] theorem norm_complexH10VecInclL (v : ComplexH10Vec d Ω) :
    ‖complexH10VecInclL v‖ = ‖v‖ := by
  have hsq : ‖complexH10VecInclL v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg v))
    (le_of_sq_le_sq hsq.ge (norm_nonneg (complexH10VecInclL v)))
/-- Vector value embedding `H¹₀(Ω; ℂ^d) →L[ℂ] L²(Ω; ℂ^d)`. -/
def complexH10VecToL2L : ComplexH10Vec d Ω →L[ℂ] ComplexL2Vec d Ω :=
  complexPiLpMapL complexH10ToL2L
@[simp] theorem complexH10VecToL2L_apply (v : ComplexH10Vec d Ω) (i : Fin d) :
    complexH10VecToL2L v i = complexH10ToL2L (v i) := by rfl
theorem norm_complexH10VecToL2L_le (v : ComplexH10Vec d Ω) : ‖complexH10VecToL2L v‖ ≤ ‖v‖ :=
  norm_complexPiLpMapL_le_of_le complexH10ToL2L norm_complexH10ToL2L_le v
/-- Embedding of a smooth compactly supported real test function `φ ∈ 𝓓(Ω, ℝ)` into `H¹₀(Ω; ℂ)`. -/
def ofRealTestFunctionH10 (φ : 𝓓(Ω, ℝ)) : ComplexH10 Ω :=
  ⟨ComplexW12.ofTestFunction volume Ω φ,
    (mem_complexH10Submodule_iff _).mpr ⟨by simp [W1p.ofTestFunctionₗ_mem_w1p0Submodule], by simp⟩⟩
@[simp] theorem val_ofRealTestFunctionH10 (φ : 𝓓(Ω, ℝ)) :
    (ofRealTestFunctionH10 φ).val = ComplexW12.ofTestFunction volume Ω φ := by rfl
@[simp] theorem complexH10InclL_ofRealTestFunctionH10 (φ : 𝓓(Ω, ℝ)) :
    complexH10InclL (ofRealTestFunctionH10 φ) = ComplexW12.ofTestFunction volume Ω φ := by rfl
theorem complexH10ToL2L_ofRealTestFunctionH10_ae (φ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      complexH10ToL2L (ofRealTestFunctionH10 φ) x = (φ x : ℂ) := by
  rw [complexH10ToL2L_apply, complexH10InclL_ofRealTestFunctionH10]
  have h0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  filter_upwards [complexH1ToL2L_apply_ae (ComplexW12.ofTestFunction volume Ω φ),
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Euclid d)))] with x hx hφ hz
  rw [hx, ComplexW12.re_ofTestFunction, ComplexW12.im_ofTestFunction, hφ, h0, hz]; simp
/-- Every nonempty open set `Ω ⊆ ℝ^d` admits an element of `H¹₀(Ω; ℂ)` with nonzero `L²` image. -/
theorem exists_complexH10_toL2_ne_zero (hΩ : (Ω : Set (Euclid d)).Nonempty) :
    ∃ p : ComplexH10 Ω, complexH10ToL2L p ≠ 0 := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2) hΩ
  let p : ComplexH10 Ω := ⟨ComplexW12.ofRealW1p (w : W1p volume Ω 2),
    (mem_complexH10Submodule_iff _).mpr ⟨by simp, by simp⟩⟩
  refine ⟨p, fun hp ↦ hw ?_⟩
  have h0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  have hsq : ‖complexH10ToL2L p‖ ^ 2 = ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 := by
    rw [complexH10ToL2L_apply, complexH10InclL_apply, norm_complexH1ToL2L_sq]; simp [p, h0]
  rw [hp, norm_zero, zero_pow two_ne_zero] at hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm)
end SpacesAndEmbeddings

/-! ### 3. Complex Weak Differential Operators & Norm Identities -/

section DiffOperators
private theorem complex_smul_split {X : Type*} [AddCommGroup X] [Module ℝ X] [Module ℂ X]
    (hR : ∀ (r : ℝ) (x : X), (r : ℂ) • x = r • x) (c : ℂ) (x₁ x₂ y₁ y₂ : X)
    (hx : x₁ = c.re • y₁ - c.im • y₂) (hy : x₂ = c.im • y₁ + c.re • y₂) :
    x₁ + Complex.I • x₂ = c • (y₁ + Complex.I • y₂) := by
  have hI (r : ℝ) (x : X) : Complex.I • (r • x) = ((r : ℂ) * Complex.I) • x := by
    rw [mul_comm, mul_smul, hR]
  rw [hx, hy]; conv_rhs => rw [← Complex.re_add_im c]
  rw [add_smul, smul_add, smul_add, smul_add, smul_smul, smul_smul, mul_assoc,
    Complex.I_mul_I, mul_neg_one, neg_smul, hR, hR, hI, hI]; abel
variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Real-linear isometric embedding `L²(Ω; ℝ) →L[ℝ] L²(Ω; ℂ)`. -/
def realToComplexL2L : Lp ℝ 2 (volume.restrict (Ω : Set (Euclid d))) →L[ℝ] ComplexL2 Ω :=
  Complex.ofRealCLM.compLpL 2 (volume.restrict (Ω : Set (Euclid d)))
theorem realToComplexL2L_def : realToComplexL2L (Ω := Ω) =
    Complex.ofRealCLM.compLpL 2 (volume.restrict (Ω : Set (Euclid d))) := by rfl
theorem realToComplexL2L_apply_ae (f : Lp ℝ 2 (volume.restrict (Ω : Set (Euclid d)))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), realToComplexL2L f x = (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f
theorem norm_realToComplexL2L_add_I_sq (f g : Lp ℝ 2 (volume.restrict (Ω : Set (Euclid d)))) :
    ‖realToComplexL2L f + Complex.I • realToComplexL2L g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
    ← Lp.integral_norm_sq_eq_norm_sq,
    ← integral_add (Lp.memLp f).norm.integrable_sq (Lp.memLp g).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (realToComplexL2L f) (Complex.I • realToComplexL2L g),
    Lp.coeFn_smul Complex.I (realToComplexL2L g), realToComplexL2L_apply_ae f,
    realToComplexL2L_apply_ae g] with x ha hs hf hg
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hf, hg, Complex.sq_norm,
    Complex.normSq_apply]; simp [Real.norm_eq_abs, pow_two]
@[simp] theorem norm_realToComplexL2L (f : Lp ℝ 2 (volume.restrict (Ω : Set (Euclid d)))) :
    ‖realToComplexL2L f‖ = ‖f‖ := by
  have h := norm_realToComplexL2L_add_I_sq (Ω := Ω) f 0
  simp only [map_zero, smul_zero, add_zero, norm_zero, zero_pow two_ne_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
private theorem complexH1ToL2L_eq_real_add_I (u : ComplexH1 Ω) : complexH1ToL2L u =
    realToComplexL2L (W1p.value u.re) + Complex.I • realToComplexL2L (W1p.value u.im) := by
  let reL2 := realToComplexL2L (W1p.value u.re); let imL2 := realToComplexL2L (W1p.value u.im)
  refine Lp.ext ?_; filter_upwards [complexH1ToL2L_apply_ae u, Lp.coeFn_add reL2 (Complex.I • imL2),
    Lp.coeFn_smul Complex.I imL2, realToComplexL2L_apply_ae (W1p.value u.re),
    realToComplexL2L_apply_ae (W1p.value u.im)] with x hu ha hs hr hi
  rw [hu, ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi]
private theorem sesqInner_realToComplexL2L (f g : Lp ℝ 2 (volume.restrict (Ω : Set (Euclid d)))) :
    sesqInner (realToComplexL2L f) (realToComplexL2L g) = (⟪f, g⟫_ℝ : ℂ) := by
  rw [sesqInner_lp2_eq_integral, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_; filter_upwards [realToComplexL2L_apply_ae f,
    realToComplexL2L_apply_ae g] with x hf hg
  rw [hf, hg, Complex.star_def, Complex.conj_ofReal]; simp [RCLike.inner_apply, mul_comm]

/-- Complex weak `j`-th partial derivative `∂_j : H¹(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)`. -/
def complexPartialDerivL (j : Fin d) : ComplexH1 Ω →L[ℂ] ComplexL2 Ω :=
  LinearMap.mkContinuous
    { toFun u := realToComplexL2L (w1pPartialDerivL j u.re) +
        Complex.I • realToComplexL2L (w1pPartialDerivL j u.im)
      map_add' u v := by simp only [ComplexW12.re_add, ComplexW12.im_add, map_add, smul_add]; abel
      map_smul' c u := by
        have hR (r : ℝ) (x : ComplexL2 Ω) : (r : ℂ) • x = r • x := Lp.ext <| by
          filter_upwards [Lp.coeFn_smul (r : ℂ) x, Lp.coeFn_smul r x] with y h1 h2
          rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]
        exact complex_smul_split hR c _ _ _ _
          (by simp [ComplexW12.re_smul]) (by simp [ComplexW12.im_smul]) }
    1 fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_realToComplexL2L_add_I_sq,
        ComplexW12.norm_sq_eq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.re,
        W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.im]
      have hre := pow_le_pow_left₀ (norm_nonneg _) (norm_w1pPartialDerivL_le j u.re) 2
      have him := pow_le_pow_left₀ (norm_nonneg _) (norm_w1pPartialDerivL_le j u.im) 2
      linarith [sq_nonneg ‖W1p.value u.re‖, sq_nonneg ‖W1p.value u.im‖]
theorem complexPartialDerivL_apply (j : Fin d) (u : ComplexH1 Ω) :
    complexPartialDerivL j u = realToComplexL2L (w1pPartialDerivL j u.re) +
      Complex.I • realToComplexL2L (w1pPartialDerivL j u.im) := by rfl
theorem complexPartialDerivL_apply_ae (j : Fin d) (u : ComplexH1 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), complexPartialDerivL j u x =
      (⟪W1p.gradient u.re x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ) +
        Complex.I * (⟪W1p.gradient u.im x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ) := by
  let dr := realToComplexL2L (w1pPartialDerivL j u.re)
  let di := realToComplexL2L (w1pPartialDerivL j u.im)
  filter_upwards [Lp.coeFn_add dr (Complex.I • di), Lp.coeFn_smul Complex.I di,
    realToComplexL2L_apply_ae (w1pPartialDerivL j u.re),
    realToComplexL2L_apply_ae (w1pPartialDerivL j u.im),
    w1pPartialDerivL_apply_ae j u.re, w1pPartialDerivL_apply_ae j u.im] with x ha hs hr hi hgr hgi
  rw [complexPartialDerivL_apply, ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi, hgr,
    hgi]
theorem complexPartialDerivL_ofTestFunction_ae (j : Fin d) (φ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      complexPartialDerivL j (ComplexW12.ofTestFunction volume Ω φ) x =
        (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single j 1) : ℂ) := by
  have h0 : W1p.gradient (0 : W1p volume Ω 2) = 0 := by rw [← W1p.gradientL_apply, map_zero]
  filter_upwards [complexPartialDerivL_apply_ae j (ComplexW12.ofTestFunction volume Ω φ),
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
    Lp.coeFn_zero (Euclid d) 2 (volume.restrict (Ω : Set (Euclid d)))] with x hx hφ hz
  rw [hx, ComplexW12.re_ofTestFunction, ComplexW12.im_ofTestFunction, W1p.gradient_ofTestFunctionₗ,
    hφ, h0, hz, inner_gradient_left]; simp
theorem sum_norm_complexPartialDerivL_sq (u : ComplexH1 Ω) :
    ∑ j : Fin d, ‖complexPartialDerivL j u‖ ^ 2 =
      ‖W1p.gradient u.re‖ ^ 2 + ‖W1p.gradient u.im‖ ^ 2 := by
  have h (j : Fin d) : ‖complexPartialDerivL j u‖ ^ 2 =
      ‖w1pPartialDerivL j u.re‖ ^ 2 + ‖w1pPartialDerivL j u.im‖ ^ 2 := by
    rw [complexPartialDerivL_apply]; exact norm_realToComplexL2L_add_I_sq _ _
  simp_rw [h]; rw [Finset.sum_add_distrib, sum_norm_sq_w1pPartialDerivL_eq,
    sum_norm_sq_w1pPartialDerivL_eq]

/-- Complex weak gradient `∇ : H¹(Ω; ℂ) →L[ℂ] L²(Ω; ℂ^d)`. -/
def complexGradL : ComplexH1 Ω →L[ℂ] ComplexL2Vec d Ω :=
  LinearMap.mkContinuous
    { toFun u := WithLp.toLp 2 (fun j ↦ complexPartialDerivL j u)
      map_add' u v := PiLp.ext fun j ↦ map_add (complexPartialDerivL j) u v
      map_smul' c u := PiLp.ext fun j ↦ map_smul (complexPartialDerivL j) c u }
    1 fun u ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      simpa only [WithLp.ofLp_toLp] using (sum_norm_complexPartialDerivL_sq u).trans_le (by
        rw [ComplexW12.norm_sq_eq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.re,
          W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.im]
        linarith [sq_nonneg ‖W1p.value u.re‖, sq_nonneg ‖W1p.value u.im‖])
@[simp] theorem complexGradL_apply (u : ComplexH1 Ω) (j : Fin d) :
    complexGradL u j = complexPartialDerivL j u := by rfl
theorem norm_complexGradL_sq (u : ComplexH1 Ω) :
    ‖complexGradL u‖ ^ 2 = ∑ j : Fin d, ‖complexPartialDerivL j u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp only [complexGradL_apply]
theorem norm_complexH1_sq_eq (u : ComplexH1 Ω) :
    ‖u‖ ^ 2 = ‖complexH1ToL2L u‖ ^ 2 + ‖complexGradL u‖ ^ 2 := by
  rw [ComplexW12.norm_sq_eq, norm_complexH1ToL2L_sq, norm_complexGradL_sq,
    sum_norm_complexPartialDerivL_sq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.re,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.im]; ring
theorem norm_complexGradL_le (u : ComplexH1 Ω) : ‖complexGradL u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [norm_complexH1_sq_eq]; linarith [sq_nonneg ‖complexH1ToL2L u‖])
    (norm_nonneg u)
/-- Complex Jacobian gradient `∇ : H¹(Ω; ℂ^d) →L[ℂ] L²(Ω; ℂ^{d×d})`, `(∇v)_{ij} = ∂_j v_i`. -/
def complexVecGradL : ComplexH1Vec d Ω →L[ℂ] ComplexL2Mat d Ω := complexPiLpMapL complexGradL
@[simp] theorem complexVecGradL_apply (v : ComplexH1Vec d Ω) (i j : Fin d) :
    complexVecGradL v i j = complexPartialDerivL j (v i) := by rfl
theorem norm_complexVecGradL_sq (v : ComplexH1Vec d Ω) :
    ‖complexVecGradL v‖ ^ 2 = ∑ i : Fin d, ‖complexGradL (v i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl
theorem norm_complexH1Vec_sq_eq (v : ComplexH1Vec d Ω) :
    ‖v‖ ^ 2 = ‖complexH1VecToL2L v‖ ^ 2 + ‖complexVecGradL v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, norm_complexVecGradL_sq,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ norm_complexH1_sq_eq (v i)
theorem norm_complexVecGradL_le (v : ComplexH1Vec d Ω) : ‖complexVecGradL v‖ ≤ ‖v‖ :=
  norm_complexPiLpMapL_le_of_le complexGradL norm_complexGradL_le v
/-- Complex weak divergence `∇· : H¹(Ω; ℂ^d) →L[ℂ] L²(Ω; ℂ)`. -/
def complexDivL : ComplexH1Vec d Ω →L[ℂ] ComplexL2 Ω :=
  ∑ i : Fin d, (complexPartialDerivL i).comp (complexPiLpProjL i)
@[simp] theorem complexDivL_apply (v : ComplexH1Vec d Ω) :
    complexDivL v = ∑ i : Fin d, complexPartialDerivL i (v i) := by simp [complexDivL]; rfl
private theorem norm_symm_toLp_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ H))) :
    ‖WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦ (2 : ℂ)⁻¹ • (A i j + A j i)))‖ ≤ ‖A‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg A); rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have h1 : (∑ i : Fin d, ‖WithLp.toLp 2 (fun j ↦ (2 : ℂ)⁻¹ • (A i j + A j i))‖ ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d, ((1 / 2 : ℝ) * (‖A i j‖ ^ 2 + ‖A j i‖ ^ 2)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have htri : ‖(2 : ℂ)⁻¹ • (A i j + A j i)‖ ≤ (1 / 2 : ℝ) * (‖A i j‖ + ‖A j i‖) := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat, inv_eq_one_div]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (by nlinarith [sq_nonneg (‖A i j‖ - ‖A j i‖)])
  refine h1.trans_eq ?_; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j : Fin d ↦ ‖A j i‖ ^ 2),
    show (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) = ∑ i : Fin d, ‖A i‖ ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ (PiLp.norm_sq_eq_of_L2 _ (A i)).symm]; ring
private def complexSymmPartL {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ H)) →L[ℂ]
      PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ H)) :=
  LinearMap.mkContinuous
    { toFun A := WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦ (2 : ℂ)⁻¹ • (A i j + A j i)))
      map_add' A B := PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
        simp only [PiLp.add_apply, smul_add]; abel
      map_smul' c A := PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_add, smul_comm c (2 : ℂ)⁻¹] }
    1 fun A ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]; exact norm_symm_toLp_le A
/-- Complex linearized symmetric strain `ε(v)_{ij} = 2⁻¹ • (∂_j v_i + ∂_i v_j)`. -/
def complexSymmStrainL : ComplexH1Vec d Ω →L[ℂ] ComplexL2Mat d Ω :=
  complexSymmPartL.comp complexVecGradL
@[simp] theorem complexSymmStrainL_apply (v : ComplexH1Vec d Ω) (i j : Fin d) :
    complexSymmStrainL v i j =
      (2 : ℂ)⁻¹ • (complexPartialDerivL j (v i) + complexPartialDerivL i (v j)) := by rfl
theorem complexSymmStrainL_symm (v : ComplexH1Vec d Ω) (i j : Fin d) :
    complexSymmStrainL v i j = complexSymmStrainL v j i := by
  rw [complexSymmStrainL_apply, complexSymmStrainL_apply, add_comm]
theorem norm_complexSymmStrainL_le (v : ComplexH1Vec d Ω) :
    ‖complexSymmStrainL v‖ ≤ ‖complexVecGradL v‖ := norm_symm_toLp_le (complexVecGradL v)
end DiffOperators

/-! ### 4. Weak Integration by Parts & Complex Dirichlet Poincaré Inequality -/

section IBPAndPoincare
private theorem subst4 {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : ℂ}
    (h1 : z₁ = w₁) (h2 : z₂ = w₂) (h3 : z₃ = w₃) (h4 : z₄ = w₄) :
    z₁ - Complex.I * z₂ + Complex.I * z₃ + z₄ = w₁ - Complex.I * w₂ + Complex.I * w₃ + w₄ := by
  rw [h1, h2, h3, h4]
private theorem complex_ibp_algebra {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (h1 : a₁ = -b₁) (h2 : a₂ = -b₂) (h3 : a₃ = -b₃) (h4 : a₄ = -b₄) :
    (a₁ : ℂ) - Complex.I * a₂ + Complex.I * a₃ + a₄ =
      -((b₁ : ℂ) - Complex.I * b₂ + Complex.I * b₃ + b₄) := by rw [h1, h2, h3, h4]; push_cast; ring
variable {d : ℕ} {Ω : Opens (Euclid d)}
private theorem sesqInner_real_add_I
    (f₁ f₂ g₁ g₂ : Lp ℝ 2 (volume.restrict (Ω : Set (Euclid d)))) :
    sesqInner (realToComplexL2L f₁ + Complex.I • realToComplexL2L f₂)
      (realToComplexL2L g₁ + Complex.I • realToComplexL2L g₂) =
      (⟪f₁, g₁⟫_ℝ : ℂ) - Complex.I * (⟪f₁, g₂⟫_ℝ : ℂ) +
        Complex.I * (⟪f₂, g₁⟫_ℝ : ℂ) + (⟪f₂, g₂⟫_ℝ : ℂ) :=
  (sesqInner_add_I_smul _ _ _ _).trans
    (subst4 (sesqInner_realToComplexL2L f₁ g₁) (sesqInner_realToComplexL2L f₁ g₂)
      (sesqInner_realToComplexL2L f₂ g₁) (sesqInner_realToComplexL2L f₂ g₂))
private theorem inner_w1pPartialDerivL_w1p0_right (j : Fin d) (u v : W1p volume Ω 2)
    (hv : v ∈ w1p0Submodule volume Ω 2) :
    ⟪w1pPartialDerivL j u, W1p.value v⟫_ℝ = -⟪W1p.value u, w1pPartialDerivL j v⟫_ℝ := by
  let s : Set (W1p volume Ω 2) :=
    {w | ⟪w1pPartialDerivL j u, W1p.value w⟫_ℝ = -⟪W1p.value u, w1pPartialDerivL j w⟫_ℝ}
  have hs : IsClosed s := by
    have hL : Continuous fun w : W1p volume Ω 2 ↦ ⟪w1pPartialDerivL j u, W1p.value w⟫_ℝ := by
      simpa only [W1p.valueL_apply] using
        (continuous_const (y := w1pPartialDerivL j u)).inner W1p.valueL.continuous
    have hR : Continuous fun w : W1p volume Ω 2 ↦ -⟪W1p.value u, w1pPartialDerivL j w⟫_ℝ :=
      ((continuous_const (y := W1p.value u)).inner (w1pPartialDerivL j).continuous).neg
    exact isClosed_eq hL hR
  refine w1p0Submodule_subset_of_isClosed hs (fun φ ↦ ?_) hv
  let ej : Euclid d := EuclideanSpace.single j (1 : ℝ)
  let w : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 φ
  change ⟪w1pPartialDerivL j u, W1p.value w⟫_ℝ = -⟪W1p.value u, w1pPartialDerivL j w⟫_ℝ
  have hLHS : ⟪w1pPartialDerivL j u, W1p.value w⟫_ℝ =
      ∫ x, (φ : Euclid d → ℝ) x • innerSL ℝ (W1p.gradient u x) ej := by
    rw [L2.inner_def, ← setIntegral_smul_eq_integral_smul φ]; refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_apply_ae j u,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ] with x hu hw
    rw [RCLike.inner_apply, conj_trivial, hu, hw, innerSL_apply_apply, smul_eq_mul]
  have hRHS : ⟪W1p.value u, w1pPartialDerivL j w⟫_ℝ =
      ∫ x, lineDeriv ℝ (φ : Euclid d → ℝ) x ej • W1p.value u x := by
    rw [L2.inner_def, ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ ej]
    refine integral_congr_ae ?_; filter_upwards [w1pPartialDerivL_apply_ae j w,
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hw hgrad
    have hdiff : DifferentiableAt ℝ (φ : Euclid d → ℝ) x :=
      (φ.contDiff.differentiable (by simp)).differentiableAt
    rw [RCLike.inner_apply, conj_trivial, hw,
      show W1p.gradient w = gradientTestFunctionLp 2 φ from W1p.gradient_ofTestFunctionₗ φ,
      hgrad, inner_gradient_left, ← hdiff.lineDeriv_eq_fderiv, smul_eq_mul]
  rw [hLHS, hRHS]
  have hibp := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn
    ej).integral_lineDeriv_smul_eq_neg_integral_smul φ
  linarith

/-- Weak integration by parts: `sesqInner (∂_j u) v = -sesqInner u (∂_j v)` for `u ∈ H¹(Ω; ℂ)`
and `v ∈ H¹₀(Ω; ℂ)`. -/
theorem sesqInner_complexPartialDerivL_h10_right (j : Fin d) (u : ComplexH1 Ω) (v : ComplexH10 Ω) :
    sesqInner (complexPartialDerivL j u) (complexH10ToL2L v) =
      -sesqInner (complexH1ToL2L u) (complexPartialDerivL j (complexH10InclL v)) := by
  have hv := (mem_complexH10Submodule_iff v.val).mp v.mem
  have hL := (congrArg₂ sesqInner (complexPartialDerivL_apply j u)
    (complexH1ToL2L_eq_real_add_I v.val)).trans (sesqInner_real_add_I _ _ _ _)
  have hR := (congrArg₂ sesqInner (complexH1ToL2L_eq_real_add_I u)
    (complexPartialDerivL_apply j v.val)).trans (sesqInner_real_add_I _ _ _ _)
  rw [complexH10ToL2L_apply, complexH10InclL_apply, hL, hR]
  exact complex_ibp_algebra (inner_w1pPartialDerivL_w1p0_right j u.re v.val.re hv.1)
    (inner_w1pPartialDerivL_w1p0_right j u.re v.val.im hv.2)
    (inner_w1pPartialDerivL_w1p0_right j u.im v.val.re hv.1)
    (inner_w1pPartialDerivL_w1p0_right j u.im v.val.im hv.2)
theorem sesqInner_complexPartialDerivL_h10_left (j : Fin d) (u : ComplexH10 Ω) (v : ComplexH1 Ω) :
    sesqInner (complexPartialDerivL j (complexH10InclL u)) (complexH1ToL2L v) =
      -sesqInner (complexH10ToL2L u) (complexPartialDerivL j v) := by
  have h := congrArg star (sesqInner_complexPartialDerivL_h10_right j v u)
  rw [conj_sesqInner, star_neg, conj_sesqInner] at h; exact neg_eq_iff_eq_neg.mp h.symm

/-- Predicate witnessing that `C_Ω > 0` is a Dirichlet Poincaré constant on `Ω`:
`‖p‖_{L²} ≤ C_Ω ‖∇p‖_{L²}` for all `p ∈ H¹₀(Ω; ℂ)`. -/
def IsPoincareConstant (Ω : Opens (Euclid d)) (C_Ω : ℝ) : Prop :=
  0 < C_Ω ∧ ∀ p : ComplexH10 Ω, ‖complexH10ToL2L p‖ ≤ C_Ω * ‖complexGradL (complexH10InclL p)‖
@[simp] theorem isPoincareConstant_iff {C_Ω : ℝ} : IsPoincareConstant Ω C_Ω ↔ 0 < C_Ω ∧
    ∀ p : ComplexH10 Ω, ‖complexH10ToL2L p‖ ≤ C_Ω * ‖complexGradL (complexH10InclL p)‖ := by rfl
theorem IsPoincareConstant.pos {C_Ω : ℝ} (hC : IsPoincareConstant Ω C_Ω) : 0 < C_Ω :=
  (isPoincareConstant_iff.mp hC).1
theorem IsPoincareConstant.norm_le {C_Ω : ℝ} (hC : IsPoincareConstant Ω C_Ω) (p : ComplexH10 Ω) :
    ‖complexH10ToL2L p‖ ≤ C_Ω * ‖complexGradL (complexH10InclL p)‖ :=
  (isPoincareConstant_iff.mp hC).2 p
theorem IsPoincareConstant.inv_sq_mul_norm_sq_le {C_Ω : ℝ} (hC : IsPoincareConstant Ω C_Ω)
    (p : ComplexH10 Ω) :
    C_Ω⁻¹ ^ 2 * ‖complexH10ToL2L p‖ ^ 2 ≤ ‖complexGradL (complexH10InclL p)‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hC.norm_le p) 2
  calc C_Ω⁻¹ ^ 2 * ‖complexH10ToL2L p‖ ^ 2
      ≤ C_Ω⁻¹ ^ 2 * (C_Ω * ‖complexGradL (complexH10InclL p)‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (C_Ω⁻¹ * C_Ω) ^ 2 * ‖complexGradL (complexH10InclL p)‖ ^ 2 := by ring
    _ = ‖complexGradL (complexH10InclL p)‖ ^ 2 := by rw [inv_mul_cancel₀ hC.pos.ne']; ring
theorem IsPoincareConstant.norm_vec_le {C_Ω : ℝ} (hC : IsPoincareConstant Ω C_Ω)
    (v : ComplexH10Vec d Ω) :
    ‖complexH10VecToL2L v‖ ≤ C_Ω * ‖complexVecGradL (complexH10VecInclL v)‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hC.pos.le (norm_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, norm_complexVecGradL_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [complexH10VecToL2L_apply, complexH10VecInclL_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC.norm_le (v i)) 2
theorem IsPoincareConstant.inv_sq_mul_norm_vec_sq_le {C_Ω : ℝ} (hC : IsPoincareConstant Ω C_Ω)
    (v : ComplexH10Vec d Ω) :
    C_Ω⁻¹ ^ 2 * ‖complexH10VecToL2L v‖ ^ 2 ≤ ‖complexVecGradL (complexH10VecInclL v)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, norm_complexVecGradL_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [complexH10VecToL2L_apply, complexH10VecInclL_apply]; exact hC.inv_sq_mul_norm_sq_le (v i)
end IBPAndPoincare

/-- Every open subset of a Euclidean ball `B(c, R) ⊆ ℝ^{n+1}` (`R > 0`) has Dirichlet Poincaré
constant `2 * R`. -/
theorem isPoincareConstant_of_subset_ball {n : ℕ} {Ω : Opens (Euclid (n + 1))}
    {c : Euclid (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : (Ω : Set (Euclid (n + 1))) ⊆ Metric.ball c R) : IsPoincareConstant Ω (2 * R) := by
  rw [isPoincareConstant_iff]; refine ⟨by positivity, fun p ↦ ?_⟩
  have hp := (mem_complexH10Submodule_iff p.val).mp p.mem
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg _))
  rw [complexH10ToL2L_apply, complexH10InclL_apply, norm_complexH1ToL2L_sq, mul_pow,
    norm_complexGradL_sq, sum_norm_complexPartialDerivL_sq, mul_add]
  have hre := pow_le_pow_left₀ (norm_nonneg _)
    (W1p.norm_value_le_mul_norm_gradient_of_subset_ball hsub hp.1) 2
  have him := pow_le_pow_left₀ (norm_nonneg _)
    (W1p.norm_value_le_mul_norm_gradient_of_subset_ball hsub hp.2) 2
  rw [mul_pow] at hre him; linarith
/-- Every bounded open domain `Ω ⊆ ℝ^{n+1}` admits a positive Dirichlet Poincaré constant. -/
theorem exists_isPoincareConstant_of_isBounded {n : ℕ} {Ω : Opens (Euclid (n + 1))}
    (hb : Bornology.IsBounded (Ω : Set (Euclid (n + 1)))) :
    ∃ C_Ω : ℝ, IsPoincareConstant Ω C_Ω := by
  obtain ⟨R, hsub⟩ := (Metric.isBounded_iff_subset_ball (0 : Euclid (n + 1))).mp hb
  exact ⟨2 * max R 1, isPoincareConstant_of_subset_ball (by positivity)
    (hsub.trans (Metric.ball_subset_ball (le_max_left R 1)))⟩

/-! ### 5. Weak Row-Divergence of Matrix Fields (`HasWeakRowDivOn`) -/

/-- Distributional row-divergence `(∇ · M)_i = g_i` on `Ω`: for each row `i` and smooth test
function `φ ∈ 𝓓(Ω, ℝ)`, `∫_Ω ∑_j M_{ij} ∂_j φ = -∫_Ω g_i φ`. -/
def HasWeakRowDivOn {d : ℕ} (Ω : Opens (Euclid d))
    (M : Euclid d → Matrix (Fin d) (Fin d) ℂ) (g : Euclid d → Fin d → ℂ) : Prop :=
  ∀ (i : Fin d) (φ : 𝓓(Ω, ℝ)), ∫ x in (Ω : Set (Euclid d)),
    (∑ j : Fin d, M x i j * (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single j 1) : ℂ)) =
    -∫ x in (Ω : Set (Euclid d)), g x i * (φ x : ℂ)
@[simp] theorem hasWeakRowDivOn_iff {d : ℕ} {Ω : Opens (Euclid d)}
    {M : Euclid d → Matrix (Fin d) (Fin d) ℂ} {g : Euclid d → Fin d → ℂ} :
    HasWeakRowDivOn Ω M g ↔ ∀ (i : Fin d) (φ : 𝓓(Ω, ℝ)), ∫ x in (Ω : Set (Euclid d)),
      (∑ j : Fin d, M x i j * (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single j 1) : ℂ)) =
      -∫ x in (Ω : Set (Euclid d)), g x i * (φ x : ℂ) := by rfl
/-- Every spatially constant complex matrix `M₀` has zero weak row-divergence on `Ω`. -/
theorem hasWeakRowDivOn_const {d : ℕ} (Ω : Opens (Euclid d))
    (M₀ : Matrix (Fin d) (Fin d) ℂ) : HasWeakRowDivOn Ω (fun _ ↦ M₀) 0 := by
  rw [hasWeakRowDivOn_iff]; intro i φ
  have hfderiv (j : Fin d) : ∀ x,
      lineDeriv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single j 1) • (1 : ℝ) =
        fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single j 1) := fun x ↦ by
    rw [((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv,
      smul_eq_mul, mul_one]
  have hint (j : Fin d) : IntegrableOn
      (fun x ↦ M₀ i j * (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single j 1) : ℂ))
      (Ω : Set (Euclid d)) volume := by
    let ej : Euclid d := EuclideanSpace.single j 1
    have hconst := hasWeakLineDerivOn_const (μ := volume) (Ω := Ω) (v := ej) (1 : ℝ)
    have hi := (integrable_lineDeriv_smul_of_locallyIntegrableOn
      hconst.locallyIntegrableOn φ ej).congr (Filter.Eventually.of_forall (hfderiv j))
    exact (Complex.ofRealCLM.integrable_comp hi).integrableOn.const_mul (M₀ i j)
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hint j)]
  simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let ej : Euclid d := EuclideanSpace.single j 1
  have hibp := (hasWeakLineDerivOn_const (μ := volume) (Ω := Ω) (v := ej)
    (1 : ℝ)).integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ ej,
    setIntegral_congr_fun Ω.isOpen.measurableSet (fun x _ ↦ hfderiv j x)] at hibp
  have hzero : ∫ x in (Ω : Set (Euclid d)), fderiv ℝ (φ : Euclid d → ℝ) x ej = 0 := by
    simpa using hibp
  rw [integral_const_mul, integral_complex_ofReal, hzero, Complex.ofReal_zero, mul_zero]

end Papers.arxiv_2609_07388
end
