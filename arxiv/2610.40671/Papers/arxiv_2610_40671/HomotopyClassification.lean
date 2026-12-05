module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atushi Tanaka, Taksu Cheon, "Which
   Adiabatic Cycles Alter an Action Variable?", arXiv:2610.40671 (v1),
   https://arxiv.org/abs/2610.40671. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RodriguesRotation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.RepresentationTheory.SU2.Adjoint

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Homotopy.Equiv
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Homotopy Classification of Adiabatic Cycles in `SO(3) \ {I₃}`

Formalization of the homotopy classification of adiabatic cycles in `SO(3) \ {I₃}` from Atushi
Tanaka and Taksu Cheon, *Which Adiabatic Cycles Alter an Action Variable?* (`arXiv:2610.40671v1`).

In the angle-vector parameterization of `SO(3)`, the parameter space of adiabatic cycles that avoid
the identity rotation `I₃` is `SO3Punctured = SO(3) \ {I₃}` (the punctured ball `B = B_π \ {0}`
with antipodal boundary points identified). We establish:

1. **Simple connectedness of `SU(2)` and `SU(2) \ {±1}`**:
   - `su2HomeomorphSphere3 : TauCeti.SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` and
     `simplyConnectedSpace_su2 : SimplyConnectedSpace TauCeti.SU2`.
   - `su2PuncturedHomeomorphSphere2ProdIoo` identifying `SU2Punctured` with
     `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ioo (0 : ℝ) Real.pi` via polar
     coordinates `(u, φ) ↦ (cos φ, sin φ • u)` on `S³ \ {±1}`, yielding
     `simplyConnectedSpace_su2Punctured : SimplyConnectedSpace SU2Punctured`.
2. **Double covers and fundamental groups `π₁(SO(3)) ≅ π₁(SO(3) \ {I₃}) ≅ ZMod 2`**:
   - The antipodal `ZMod 2`-action gives explicit group isomorphisms
     `pi1SO3EquivZMod2` and `pi1SO3PuncturedEquivZMod2`, showing both fundamental groups have
     cardinality `2` and that the inclusion `SO3Punctured ↪ SO(3)` induces an isomorphism on
     `FundamentalGroup`.
3. **Explicit `SU(2)` lift of angle-vectors and crossing parity = homotopy class**:
   - `su2OfAngleVector : (Fin 3 → ℝ) → TauCeti.SU2` satisfies `toSO3_su2OfAngleVector`,
     `continuous_su2OfAngleVector`, and the antipodal sign flip
     `su2OfAngleVector_neg_of_norm_eq_pi` on `∂B_π`.
   - For any closed cycle `CycleWithCrossings k v₀` consisting of `k + 1` continuous segments in
     `B_π \ {0}` with `k` antipodal boundary crossings on `∂B_π`, the lifted path in `SU2Punctured`
     ends at `(-1)^k • g₀`, giving the intrinsic homotopy classification
     (`homotopyClass_iff_odd_crossings`, `homotopyClass_eq_one_iff_even_crossings`,
     `crossings_cancel_in_pairs`) and the equivalence with action variable holonomy
     (`actionHolonomy_iff_nontrivial_homotopy`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped unitInterval Matrix ContinuousMap

namespace Papers.arxiv_2610_40671

/-! ### 1. Punctured parameter spaces and `SU(2)` coordinates -/

/-- The punctured rotation space `B = SO(3) \ {I₃}` of non-identity rotations, where the rotation
axis and action variable are defined. -/
abbrev SO3Punctured : Type :=
  {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ // R ≠ 1}

/-- The punctured spin group `SU(2) \ {±1}`, i.e., the preimage of `SO(3) \ {I₃}` under the double
cover `TauCeti.SU2.toSO3`. -/
abbrev SU2Punctured : Type :=
  {g : TauCeti.SU2 // TauCeti.SU2.toSO3 g ≠ 1}

/-- The restriction of the double cover `SU(2) → SO(3)` to `SU2Punctured → SO3Punctured`. -/
noncomputable def toSO3Punctured (g : SU2Punctured) : SO3Punctured :=
  ⟨TauCeti.SU2.toSO3 g.1, g.2⟩

/-- Underlying `SO(3)` element of `toSO3Punctured g`. -/
@[simp]
theorem toSO3Punctured_val (g : SU2Punctured) :
    (toSO3Punctured g).1 = TauCeti.SU2.toSO3 g.1 := by
  unfold toSO3Punctured
  rfl

/-- `SU2Punctured` consists precisely of those elements of `SU(2)` whose underlying matrix is
neither `1` nor `-1`. -/
theorem mem_su2Punctured_iff (g : TauCeti.SU2) :
    TauCeti.SU2.toSO3 g ≠ 1 ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 := by
  rw [ne_eq, TauCeti.SU2.toSO3_eq_one_iff, not_or]

/-- Continuous inclusion `SO(3) \ {I₃} → SO(3)`. -/
def so3PuncturedIncl : C(SO3Punctured, Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Evaluation of `so3PuncturedIncl` on a punctured rotation. -/
@[simp]
theorem so3PuncturedIncl_apply (R : SO3Punctured) :
    so3PuncturedIncl R = R.1 := by
  unfold so3PuncturedIncl
  rfl

/-- Negation of an `SU(2)` matrix remains in `SU(2)`. -/
def su2Neg (g : TauCeti.SU2) : TauCeti.SU2 :=
  ⟨-(g : Matrix (Fin 2) (Fin 2) ℂ), by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · rw [star_neg, neg_mul_neg]
      exact Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
    · rw [Matrix.det_neg, Fintype.card_fin]
      simpa using (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2⟩

/-- Matrix coercion of `su2Neg g`. -/
@[simp]
theorem coe_su2Neg (g : TauCeti.SU2) :
    ((su2Neg g : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = -(g : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold su2Neg
  rfl

/-- `su2Neg` is an involution on `SU(2)`. -/
@[simp]
theorem su2Neg_involutive (g : TauCeti.SU2) : su2Neg (su2Neg g) = g :=
  Subtype.ext (by simp [coe_su2Neg])

/-- `su2Neg` has no fixed points in `SU(2)`. -/
theorem su2Neg_ne_self (g : TauCeti.SU2) : su2Neg g ≠ g := by
  intro h
  have hm : -(g : Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ) :=
    congrArg Subtype.val h
  have hzero : (g : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext i j
    have hij := congrFun (congrFun hm i) j
    simp only [Matrix.neg_apply] at hij
    have h2 : (2 : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) i j = 0 := by linear_combination -hij
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    simpa [Matrix.zero_apply] using (mul_eq_zero.mp h2).resolve_left h2ne
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  rw [hzero, Matrix.det_zero] at hdet
  exact zero_ne_one hdet

/-- Antipodal `SU(2)` elements project to the same rotation in `SO(3)`. -/
theorem toSO3_su2Neg (g : TauCeti.SU2) :
    TauCeti.SU2.toSO3 (su2Neg g) = TauCeti.SU2.toSO3 g := by
  have hneg1 : su2Neg 1 ∈ TauCeti.SU2.toSO3.ker := by
    rw [MonoidHom.mem_ker, TauCeti.SU2.toSO3_eq_one_iff]
    exact Or.inr (by simp [coe_su2Neg])
  have hmul : su2Neg g = su2Neg 1 * g := by
    apply Subtype.ext
    simp [coe_su2Neg]
  rw [hmul, map_mul, MonoidHom.mem_ker.mp hneg1, one_mul]

/-- Continuity of `su2Neg`. -/
theorem continuous_su2Neg : Continuous su2Neg :=
  Continuous.subtype_mk continuous_subtype_val.neg _

/-- Antipodal negation on `SU2Punctured`. -/
def su2PuncturedNeg (g : SU2Punctured) : SU2Punctured :=
  ⟨su2Neg g.1, by rw [toSO3_su2Neg]; exact g.2⟩

/-- Underlying `SU(2)` element of `su2PuncturedNeg g`. -/
@[simp]
theorem coe_su2PuncturedNeg (g : SU2Punctured) :
    (su2PuncturedNeg g).1 = su2Neg g.1 := by
  unfold su2PuncturedNeg
  rfl

/-- `su2PuncturedNeg` is an involution on `SU2Punctured`. -/
@[simp]
theorem su2PuncturedNeg_involutive (g : SU2Punctured) :
    su2PuncturedNeg (su2PuncturedNeg g) = g :=
  Subtype.ext (by simp [coe_su2PuncturedNeg])

/-- `su2PuncturedNeg` is fixed-point-free on `SU2Punctured`. -/
theorem su2PuncturedNeg_ne_self (g : SU2Punctured) :
    su2PuncturedNeg g ≠ g :=
  fun h => su2Neg_ne_self g.1 (congrArg Subtype.val h)

/-- Antipodal elements of `SU2Punctured` map to the same punctured rotation. -/
theorem toSO3Punctured_su2PuncturedNeg (g : SU2Punctured) :
    toSO3Punctured (su2PuncturedNeg g) = toSO3Punctured g :=
  Subtype.ext (by simp [toSO3Punctured_val, coe_su2PuncturedNeg, toSO3_su2Neg])

/-- Continuity of `su2PuncturedNeg`. -/
theorem continuous_su2PuncturedNeg : Continuous su2PuncturedNeg :=
  Continuous.subtype_mk (continuous_su2Neg.comp continuous_subtype_val) _

/-! #### Coordinate decomposition of `SU(2)` and homeomorphism `SU(2) ≃ₜ S³` -/

/-- Continuity of forming `⟨f x, g x⟩ : ℂ` from continuous real and imaginary parts. -/
private lemma continuous_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (⟨f x, g x⟩ : ℂ)) := by
  have heq : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

/-- Any `g ∈ SU(2)` has the standard form `[[a, -conj b], [b, conj a]]` with `|a|² + |b|² = 1`. -/
private lemma su2_entries (g : TauCeti.SU2) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := g
    A 1 1 = star (A 0 0) ∧ A 0 1 = -star (A 1 0) ∧
      (A 0 0).re ^ 2 + (A 0 0).im ^ 2 + (A 1 0).re ^ 2 + (A 1 0).im ^ 2 = 1 := by
  intro A
  have hunit : A * star A = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  have h00 : A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1) = 1 := by
    simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hunit 0) 0
  have h01 : A 0 0 * star (A 1 0) + A 0 1 * star (A 1 1) = 0 := by
    simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hunit 0) 1
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [A, Matrix.det_fin_two] using hdet
  have h01_conj : star (A 0 0) * A 1 0 + star (A 0 1) * A 1 1 = 0 := by
    have hc := congrArg star h01
    simpa [mul_comm] using hc
  have ha11 : A 1 1 = star (A 0 0) := by
    calc A 1 1 = (A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1)) * A 1 1 := by rw [h00, one_mul]
      _ = star (A 0 0) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
            A 0 1 * (star (A 0 0) * A 1 0 + star (A 0 1) * A 1 1) := by ring
      _ = star (A 0 0) := by rw [hdet', h01_conj, mul_one, mul_zero, add_zero]
  have ha10 : A 1 0 = -star (A 0 1) := by
    calc A 1 0 = (A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1)) * A 1 0 := by rw [h00, one_mul]
      _ = A 0 0 * (star (A 0 0) * A 1 0 + star (A 0 1) * A 1 1) -
            star (A 0 1) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by ring
      _ = -star (A 0 1) := by rw [h01_conj, hdet', mul_zero, mul_one, zero_sub]
  have ha01 : A 0 1 = -star (A 1 0) := by
    have hc := congrArg star ha10
    simp only [star_neg, star_star] at hc
    exact neg_eq_iff_eq_neg.mp hc.symm
  have hnorm : (A 0 0).re ^ 2 + (A 0 0).im ^ 2 + (A 1 0).re ^ 2 + (A 1 0).im ^ 2 = 1 := by
    have hre := congrArg Complex.re h00
    rw [ha01] at hre
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re] at hre
    nlinarith
  exact ⟨ha11, ha01, hnorm⟩

/-- Build an element of `SU(2)` from four real coordinates `(q₀, q₁, q₂, q₃)` on `S³` via
`a₀₀ = q₀ + i q₁`, `a₁₀ = q₂ + i q₃`, `a₀₁ = -conj(a₁₀)`, `a₁₁ = conj(a₀₀)`. -/
private def su2OfCoords (q0 q1 q2 q3 : ℝ) (hq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) :
    TauCeti.SU2 :=
  ⟨Matrix.of fun
      | 0, 0 => ⟨q0, q1⟩
      | 0, 1 => ⟨-q2, q3⟩
      | 1, 0 => ⟨q2, q3⟩
      | 1, 1 => ⟨q0, -q1⟩, by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, reduceIte,
          RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.zero_re,
          Complex.zero_im] <;>
        nlinarith [hq]
    · apply Complex.ext <;>
        simp only [Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] <;>
        nlinarith [hq]⟩

private lemma sphere4_norm_sq_eq_one (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (x.1 0) ^ 2 + (x.1 1) ^ 2 + (x.1 2) ^ 2 + (x.1 3) ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.mp x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h
  linarith

private lemma sphere3_norm_sq_eq_one (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (u.1 0) ^ 2 + (u.1 1) ^ 2 + (u.1 2) ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.mp u.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
  linarith

/-- Explicit homeomorphism `SU(2) ≃ₜ S³` sending `g ↦ (a₀₀.re, a₀₀.im, a₁₀.re, a₁₀.im)`. -/
noncomputable def su2HomeomorphSphere3 :
    TauCeti.SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun g :=
    ⟨WithLp.toLp 2 ![(g.1 0 0).re, (g.1 0 0).im, (g.1 1 0).re, (g.1 1 0).im], by
      have hnorm := (su2_entries g).2.2
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      linarith⟩
  invFun x := su2OfCoords (x.1 0) (x.1 1) (x.1 2) (x.1 3) (sphere4_norm_sq_eq_one x)
  left_inv g := by
    obtain ⟨ha11, ha01, _⟩ := su2_entries g
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext
    · rfl
    · rfl
    · have h := congrArg Complex.re ha01
      simpa [su2OfCoords, Complex.star_def] using h.symm
    · have h := congrArg Complex.im ha01
      simpa [su2OfCoords, Complex.star_def] using h.symm
    · rfl
    · rfl
    · have h := congrArg Complex.re ha11
      simpa [su2OfCoords, Complex.star_def] using h.symm
    · have h := congrArg Complex.im ha11
      simpa [su2OfCoords, Complex.star_def] using h.symm
  right_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have hmat : Continuous (fun g : TauCeti.SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtype_val
    fin_cases i
    · exact Complex.continuous_re.comp
        ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hmat))
    · exact Complex.continuous_im.comp
        ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hmat))
    · exact Complex.continuous_re.comp
        ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (1 : Fin 2)).comp hmat))
    · exact Complex.continuous_im.comp
        ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (1 : Fin 2)).comp hmat))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have hcoord (k : Fin 4) :
        Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 k) :=
      (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
    fin_cases i <;> fin_cases j
    · exact continuous_complex_mk (hcoord 0) (hcoord 1)
    · exact continuous_complex_mk (hcoord 2).neg (hcoord 3)
    · exact continuous_complex_mk (hcoord 2) (hcoord 3)
    · exact continuous_complex_mk (hcoord 0) (hcoord 1).neg

/-- `SU(2) ≃ₜ S³` is simply connected. -/
theorem simplyConnectedSpace_su2 : SimplyConnectedSpace TauCeti.SU2 := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by decide)
  exact su2HomeomorphSphere3.toHomotopyEquiv.simplyConnectedSpace

/-! #### Polar coordinates on `SU(2) \ {±1}` and simple connectedness of `SU2Punctured` -/

private lemma su2_eq_one_iff_re_eq_one (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 ↔ (g.1 0 0).re = 1 := by
  obtain ⟨ha11, ha01, hnorm⟩ := su2_entries g
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
    simpa using congrArg Complex.re h00
  · intro hre
    have him0 : (g.1 0 0).im = 0 := by
      nlinarith [sq_nonneg (g.1 0 0).im, sq_nonneg (g.1 1 0).re, sq_nonneg (g.1 1 0).im]
    have h10re : (g.1 1 0).re = 0 := by
      nlinarith [sq_nonneg (g.1 0 0).im, sq_nonneg (g.1 1 0).re, sq_nonneg (g.1 1 0).im]
    have h10im : (g.1 1 0).im = 0 := by
      nlinarith [sq_nonneg (g.1 0 0).im, sq_nonneg (g.1 1 0).re, sq_nonneg (g.1 1 0).im]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext
    · simpa using hre
    · simpa using him0
    · have h := congrArg Complex.re ha01
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h
      simp [h, h10re]
    · have h := congrArg Complex.im ha01
      simp only [Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg] at h
      simp [h, h10im]
    · simpa using h10re
    · simpa using h10im
    · have h := congrArg Complex.re ha11
      simp only [Complex.star_def, Complex.conj_re] at h
      simp [h, hre]
    · have h := congrArg Complex.im ha11
      simp only [Complex.star_def, Complex.conj_im] at h
      simp [h, him0]

private lemma su2_eq_neg_one_iff_re_eq_neg_one (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) = -1 ↔ (g.1 0 0).re = -1 := by
  have h := su2_eq_one_iff_re_eq_one (su2Neg g)
  constructor
  · intro hg
    have h1 : ((su2Neg g : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simp [coe_su2Neg, hg]
    have hre := h.mp h1
    simp only [coe_su2Neg, Matrix.neg_apply, Complex.neg_re] at hre
    linarith
  · intro hre
    have hre' : ((su2Neg g : TauCeti.SU2).1 0 0).re = 1 := by
      simp only [coe_su2Neg, Matrix.neg_apply, Complex.neg_re]
      linarith
    have h1 := h.mpr hre'
    rw [coe_su2Neg] at h1
    exact neg_eq_iff_eq_neg.mp h1

private lemma su2Punctured_re_mem_Ioo (g : SU2Punctured) :
    (g.1.1 0 0).re ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hne := (mem_su2Punctured_iff g.1).mp g.2
  have hnorm := (su2_entries g.1).2.2
  have hle1 : (g.1.1 0 0).re ≤ 1 := by
    nlinarith [sq_nonneg (g.1.1 0 0).im, sq_nonneg (g.1.1 1 0).re, sq_nonneg (g.1.1 1 0).im]
  have hge_neg1 : -1 ≤ (g.1.1 0 0).re := by
    nlinarith [sq_nonneg (g.1.1 0 0).im, sq_nonneg (g.1.1 1 0).re, sq_nonneg (g.1.1 1 0).im]
  refine ⟨lt_of_le_of_ne hge_neg1 (Ne.symm ?_), lt_of_le_of_ne hle1 ?_⟩
  · exact (su2_eq_neg_one_iff_re_eq_neg_one g.1).not.mp hne.2
  · exact (su2_eq_one_iff_re_eq_one g.1).not.mp hne.1

/-- Polar-coordinate homeomorphism `SU(2) \ {±1} ≃ₜ S² × (0, π)` sending
`g` to `((a₀₀.im, a₁₀.re, a₁₀.im) / √(1 - a₀₀.re²), arccos(a₀₀.re))`. -/
noncomputable def su2PuncturedHomeomorphSphere2ProdIoo :
    SU2Punctured ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ioo (0 : ℝ) Real.pi where
  toFun g :=
    let w := (g.1.1 0 0).re
    let hw := su2Punctured_re_mem_Ioo g
    let s := Real.sqrt (1 - w ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [hw.1, hw.2])
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![(g.1.1 0 0).im / s, (g.1.1 1 0).re / s, (g.1.1 1 0).im / s], by
        have hnorm := (su2_entries g.1).2.2
        have hs_sq : s ^ 2 = 1 - w ^ 2 := Real.sq_sqrt (by nlinarith [hw.1, hw.2])
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hsum : (g.1.1 0 0).im ^ 2 + (g.1.1 1 0).re ^ 2 + (g.1.1 1 0).im ^ 2 = s ^ 2 := by
          linarith
        field_simp [hs_pos.ne']
        linarith⟩
    let φ : Set.Ioo (0 : ℝ) Real.pi :=
      ⟨Real.arccos w, ⟨Real.arccos_pos.mpr hw.2, Real.arccos_lt_pi.mpr hw.1⟩⟩
    (u, φ)
  invFun p :=
    let u := p.1
    let φ := p.2
    have hnorm : Real.cos φ.1 ^ 2 + (Real.sin φ.1 * u.1 0) ^ 2 +
        (Real.sin φ.1 * u.1 1) ^ 2 + (Real.sin φ.1 * u.1 2) ^ 2 = 1 := by
      have hu := sphere3_norm_sq_eq_one u
      have hsc := Real.sin_sq_add_cos_sq φ.1
      nlinarith
    ⟨su2OfCoords (Real.cos φ.1) (Real.sin φ.1 * u.1 0) (Real.sin φ.1 * u.1 1)
        (Real.sin φ.1 * u.1 2) hnorm, by
      rw [mem_su2Punctured_iff]
      have hcos_lt : Real.cos φ.1 < 1 := by
        simpa [Real.cos_zero] using
          Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl φ.2.2.le φ.2.1
      have hcos_gt : -1 < Real.cos φ.1 := by
        simpa [Real.cos_pi] using
          Real.cos_lt_cos_of_nonneg_of_le_pi φ.2.1.le le_rfl φ.2.2
      refine ⟨(su2_eq_one_iff_re_eq_one _).not.mpr hcos_lt.ne,
        (su2_eq_neg_one_iff_re_eq_neg_one _).not.mpr hcos_gt.ne'⟩⟩
  left_inv g := by
    obtain ⟨ha11, ha01, _⟩ := su2_entries g.1
    have hw := su2Punctured_re_mem_Ioo g
    have hs_pos : 0 < Real.sqrt (1 - (g.1.1 0 0).re ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [hw.1, hw.2])
    have hcos : Real.cos (Real.arccos (g.1.1 0 0).re) = (g.1.1 0 0).re :=
      Real.cos_arccos hw.1.le hw.2.le
    have hsin : Real.sin (Real.arccos (g.1.1 0 0).re) = Real.sqrt (1 - (g.1.1 0 0).re ^ 2) :=
      Real.sin_arccos _
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext
    · simpa [su2OfCoords] using hcos
    · simp only [su2OfCoords, Matrix.of_apply, hsin, Matrix.cons_val_zero]
      exact mul_div_cancel₀ _ hs_pos.ne'
    · have h := congrArg Complex.re ha01
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h
      change -(Real.sin (Real.arccos (g.1.1 0 0).re) *
          ((g.1.1 1 0).re / Real.sqrt (1 - (g.1.1 0 0).re ^ 2))) = (g.1.1 0 1).re
      rw [hsin, mul_div_cancel₀ _ hs_pos.ne', h]
    · have h := congrArg Complex.im ha01
      simp only [Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg] at h
      change Real.sin (Real.arccos (g.1.1 0 0).re) *
          ((g.1.1 1 0).im / Real.sqrt (1 - (g.1.1 0 0).re ^ 2)) = (g.1.1 0 1).im
      rw [hsin, mul_div_cancel₀ _ hs_pos.ne', h]
    · change Real.sin (Real.arccos (g.1.1 0 0).re) *
          ((g.1.1 1 0).re / Real.sqrt (1 - (g.1.1 0 0).re ^ 2)) = (g.1.1 1 0).re
      rw [hsin, mul_div_cancel₀ _ hs_pos.ne']
    · change Real.sin (Real.arccos (g.1.1 0 0).re) *
          ((g.1.1 1 0).im / Real.sqrt (1 - (g.1.1 0 0).re ^ 2)) = (g.1.1 1 0).im
      rw [hsin, mul_div_cancel₀ _ hs_pos.ne']
    · have h := congrArg Complex.re ha11
      simp only [Complex.star_def, Complex.conj_re] at h
      change Real.cos (Real.arccos (g.1.1 0 0).re) = (g.1.1 1 1).re
      rw [hcos, h]
    · have h := congrArg Complex.im ha11
      simp only [Complex.star_def, Complex.conj_im] at h
      change -(Real.sin (Real.arccos (g.1.1 0 0).re) *
          ((g.1.1 0 0).im / Real.sqrt (1 - (g.1.1 0 0).re ^ 2))) = (g.1.1 1 1).im
      rw [hsin, mul_div_cancel₀ _ hs_pos.ne', h]
  right_inv p := by
    rcases p with ⟨u, φ⟩
    have hsin_pos : 0 < Real.sin φ.1 := Real.sin_pos_of_pos_of_lt_pi φ.2.1 φ.2.2
    have hsqrt : Real.sqrt (1 - Real.cos φ.1 ^ 2) = Real.sin φ.1 := by
      have h1 : 1 - Real.cos φ.1 ^ 2 = Real.sin φ.1 ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq φ.1]
      rw [h1, Real.sqrt_sq hsin_pos.le]
    have harccos : Real.arccos (Real.cos φ.1) = φ.1 := Real.arccos_cos φ.2.1.le φ.2.2.le
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext i
      fin_cases i
      · change (Real.sin φ.1 * u.1 0) / Real.sqrt (1 - Real.cos φ.1 ^ 2) = u.1 0
        rw [hsqrt, mul_div_cancel_left₀ _ hsin_pos.ne']
      · change (Real.sin φ.1 * u.1 1) / Real.sqrt (1 - Real.cos φ.1 ^ 2) = u.1 1
        rw [hsqrt, mul_div_cancel_left₀ _ hsin_pos.ne']
      · change (Real.sin φ.1 * u.1 2) / Real.sqrt (1 - Real.cos φ.1 ^ 2) = u.1 2
        rw [hsqrt, mul_div_cancel_left₀ _ hsin_pos.ne']
    · simpa [su2OfCoords] using harccos
  continuous_toFun := by
    have hmat : Continuous (fun g : SU2Punctured => (g.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have ha00re : Continuous (fun g : SU2Punctured => (g.1.1 0 0).re) :=
      Complex.continuous_re.comp
        ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hmat))
    have ha00im : Continuous (fun g : SU2Punctured => (g.1.1 0 0).im) :=
      Complex.continuous_im.comp
        ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hmat))
    have ha10re : Continuous (fun g : SU2Punctured => (g.1.1 1 0).re) :=
      Complex.continuous_re.comp
        ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (1 : Fin 2)).comp hmat))
    have ha10im : Continuous (fun g : SU2Punctured => (g.1.1 1 0).im) :=
      Complex.continuous_im.comp
        ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (1 : Fin 2)).comp hmat))
    have hs : Continuous (fun g : SU2Punctured => Real.sqrt (1 - (g.1.1 0 0).re ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (ha00re.pow 2))
    have hs_ne : ∀ g : SU2Punctured, Real.sqrt (1 - (g.1.1 0 0).re ^ 2) ≠ 0 := fun g =>
      (Real.sqrt_pos.mpr (by
        have hw := su2Punctured_re_mem_Ioo g
        nlinarith [hw.1, hw.2])).ne'
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      fin_cases i
      · exact ha00im.div hs hs_ne
      · exact ha10re.div hs hs_ne
      · exact ha10im.div hs hs_ne
    · exact Continuous.subtype_mk (Real.continuous_arccos.comp ha00re) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _) _
    have hu (k : Fin 3) :
        Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Set.Ioo (0 : ℝ) Real.pi => p.1.1 k) :=
      ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val).comp continuous_fst
    have hφ :
        Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Set.Ioo (0 : ℝ) Real.pi => p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hcos : Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Set.Ioo (0 : ℝ) Real.pi => Real.cos p.2.1) := Real.continuous_cos.comp hφ
    have hsin : Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Set.Ioo (0 : ℝ) Real.pi => Real.sin p.2.1) := Real.continuous_sin.comp hφ
    fin_cases i <;> fin_cases j
    · exact continuous_complex_mk hcos (hsin.mul (hu 0))
    · exact continuous_complex_mk (hsin.mul (hu 1)).neg (hsin.mul (hu 2))
    · exact continuous_complex_mk (hsin.mul (hu 1)) (hsin.mul (hu 2))
    · exact continuous_complex_mk hcos (hsin.mul (hu 0)).neg

/-- `SU2Punctured = SU(2) \ {±1} ≃ₜ S² × (0, π)` is simply connected. -/
theorem simplyConnectedSpace_su2Punctured : SimplyConnectedSpace SU2Punctured := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  have : ContractibleSpace (Set.Ioo (0 : ℝ) Real.pi) :=
    (convex_Ioo (0 : ℝ) Real.pi).contractibleSpace
      ⟨Real.pi / 2, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  obtain ⟨eI⟩ := ContractibleSpace.hequiv_unit (Set.Ioo (0 : ℝ) Real.pi)
  let e1 : ContinuousMap.HomotopyEquiv
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ioo (0 : ℝ) Real.pi)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Unit) :=
    (ContinuousMap.HomotopyEquiv.refl _).prodCongr eI
  let e2 : ContinuousMap.HomotopyEquiv
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Unit)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (Homeomorph.prodPUnit (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toHomotopyEquiv
  exact (su2PuncturedHomeomorphSphere2ProdIoo.toHomotopyEquiv.trans
    (e1.trans e2)).simplyConnectedSpace

/-! ### 2. `ZMod 2`-quotient covering maps and `π₁(SO(3)) ≅ π₁(SO(3) \ {I₃}) ≅ ZMod 2` -/

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Antipodal action of `Multiplicative (ZMod 2)` on `SU(2)`: `0` acts trivially and `1` acts by
matrix negation. -/
@[instance_reducible]
scoped instance instMulActionZMod2SU2 :
    MulAction (Multiplicative (ZMod 2)) TauCeti.SU2 where
  smul a g := if Multiplicative.toAdd a = 0 then g else su2Neg g
  one_smul g := by
    change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then g else su2Neg g) = g
    simp
  mul_smul a b g := by
    change (if Multiplicative.toAdd (a * b) = 0 then g else su2Neg g) =
      if Multiplicative.toAdd a = 0 then
        (if Multiplicative.toAdd b = 0 then g else su2Neg g)
      else su2Neg (if Multiplicative.toAdd b = 0 then g else su2Neg g)
    rw [toAdd_mul]
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb <;>
      simp [ha, hb, zmod2_one_add_one]

/-- Antipodal action of `Multiplicative (ZMod 2)` on `SU2Punctured`. -/
@[instance_reducible]
scoped instance instMulActionZMod2SU2Punctured :
    MulAction (Multiplicative (ZMod 2)) SU2Punctured where
  smul a g := if Multiplicative.toAdd a = 0 then g else su2PuncturedNeg g
  one_smul g := by
    change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then g
      else su2PuncturedNeg g) = g
    simp
  mul_smul a b g := by
    change (if Multiplicative.toAdd (a * b) = 0 then g else su2PuncturedNeg g) =
      if Multiplicative.toAdd a = 0 then
        (if Multiplicative.toAdd b = 0 then g else su2PuncturedNeg g)
      else su2PuncturedNeg (if Multiplicative.toAdd b = 0 then g else su2PuncturedNeg g)
    rw [toAdd_mul]
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb <;>
      simp [ha, hb, zmod2_one_add_one]

private lemma su2_smul_ofAdd_one (g : TauCeti.SU2) :
    (Multiplicative.ofAdd (1 : ZMod 2)) • g = su2Neg g := by
  change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then g else su2Neg g) = _
  simp

private lemma su2Punctured_smul_ofAdd_one (g : SU2Punctured) :
    (Multiplicative.ofAdd (1 : ZMod 2)) • g = su2PuncturedNeg g := by
  change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then g
    else su2PuncturedNeg g) = _
  simp

private lemma toSO3_eq_iff_eq_or_neg (g₁ g₂ : TauCeti.SU2) :
    TauCeti.SU2.toSO3 g₁ = TauCeti.SU2.toSO3 g₂ ↔ g₁ = g₂ ∨ g₁ = su2Neg g₂ := by
  constructor
  · intro h
    have hker : g₁ * g₂⁻¹ ∈ TauCeti.SU2.toSO3.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    rcases (TauCeti.SU2.toSO3_eq_one_iff (g₁ * g₂⁻¹)).mp (MonoidHom.mem_ker.mp hker) with h1 | hm1
    · left
      have heq : g₁ * g₂⁻¹ = 1 := Subtype.ext h1
      exact mul_inv_eq_one.mp heq
    · right
      have hmul : (g₁ : Matrix (Fin 2) (Fin 2) ℂ) *
          ((g₂⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
        simpa [Submonoid.coe_mul] using hm1
      apply Subtype.ext
      rw [coe_su2Neg]
      calc (g₁ : Matrix (Fin 2) (Fin 2) ℂ)
          = (g₁ : Matrix (Fin 2) (Fin 2) ℂ) *
              (((g₂⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
                (g₂ : Matrix (Fin 2) (Fin 2) ℂ)) := by
                rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.mul_one]
        _ = ((g₁ : Matrix (Fin 2) (Fin 2) ℂ) *
              ((g₂⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) *
              (g₂ : Matrix (Fin 2) (Fin 2) ℂ) := by
                rw [Matrix.mul_assoc]
        _ = (-1) * (g₂ : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hmul]
        _ = -(g₂ : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  · rintro (rfl | rfl)
    · rfl
    · exact toSO3_su2Neg g₂

/-- `TauCeti.SU2.toSO3` is a `Multiplicative (ZMod 2)`-quotient covering map. -/
private theorem toSO3_isQuotientCoveringMap :
    IsQuotientCoveringMap TauCeti.SU2.toSO3 (Multiplicative (ZMod 2)) := by
  have hcont : ContinuousConstSMul (Multiplicative (ZMod 2)) TauCeti.SU2 :=
    ⟨fun a => by
      change Continuous fun g : TauCeti.SU2 => if Multiplicative.toAdd a = 0 then g else su2Neg g
      split_ifs
      · exact continuous_id
      · exact continuous_su2Neg⟩
  have hcancel : IsCancelSMul (Multiplicative (ZMod 2)) TauCeti.SU2 :=
    { left_cancel' := fun a g₁ g₂ h => by
        change (if Multiplicative.toAdd a = 0 then g₁ else su2Neg g₁) =
          (if Multiplicative.toAdd a = 0 then g₂ else su2Neg g₂) at h
        split_ifs at h
        · exact h
        · simpa using congrArg su2Neg h
      right_cancel' := fun a b g h => by
        have ha_eq : Multiplicative.ofAdd (Multiplicative.toAdd a) = a := ofAdd_toAdd a
        have hb_eq : Multiplicative.ofAdd (Multiplicative.toAdd b) = b := ofAdd_toAdd b
        rw [← ha_eq, ← hb_eq] at h ⊢
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha
        · rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb
          · rw [ha, hb]
          · exfalso
            rw [ha, hb, ofAdd_zero, one_smul, su2_smul_ofAdd_one] at h
            exact su2Neg_ne_self g h.symm
        · rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb
          · exfalso
            rw [ha, hb, su2_smul_ofAdd_one, ofAdd_zero, one_smul] at h
            exact su2Neg_ne_self g h
          · rw [ha, hb] }
  rw [isQuotientCoveringMap_iff_isCoveringMap_and]
  refine ⟨TauCeti.SU2.isCoveringMap_toSO3, TauCeti.SU2.toSO3_surjective, hcont, hcancel, ?_⟩
  intro g₁ g₂
  rw [toSO3_eq_iff_eq_or_neg, MulAction.mem_orbit_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨Multiplicative.ofAdd 1, su2_smul_ofAdd_one g₂⟩
  · rintro ⟨a, rfl⟩
    change (if Multiplicative.toAdd a = 0 then g₂ else su2Neg g₂) = g₂ ∨
      (if Multiplicative.toAdd a = 0 then g₂ else su2Neg g₂) = su2Neg g₂
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- `toSO3Punctured : SU2Punctured → SO3Punctured` is a covering map. -/
theorem isCoveringMap_toSO3Punctured : IsCoveringMap toSO3Punctured := by
  let S : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := {R | R ≠ 1}
  have hcov : IsCoveringMap (S.restrictPreimage TauCeti.SU2.toSO3) :=
    TauCeti.SU2.isCoveringMap_toSO3.restrictPreimage S
  have heq : S.restrictPreimage TauCeti.SU2.toSO3 = toSO3Punctured := by
    funext g
    apply Subtype.ext
    rfl
  rwa [heq] at hcov

/-- `toSO3Punctured` is surjective. -/
theorem toSO3Punctured_surjective : Function.Surjective toSO3Punctured := by
  rintro ⟨R, hR⟩
  obtain ⟨g, hg⟩ := TauCeti.SU2.toSO3_surjective R
  exact ⟨⟨g, by rw [hg]; exact hR⟩, Subtype.ext hg⟩

/-- `toSO3Punctured` is a `Multiplicative (ZMod 2)`-quotient covering map. -/
private theorem toSO3Punctured_isQuotientCoveringMap :
    IsQuotientCoveringMap toSO3Punctured (Multiplicative (ZMod 2)) := by
  have hcont : ContinuousConstSMul (Multiplicative (ZMod 2)) SU2Punctured :=
    ⟨fun a => by
      change Continuous fun g : SU2Punctured =>
        if Multiplicative.toAdd a = 0 then g else su2PuncturedNeg g
      split_ifs
      · exact continuous_id
      · exact continuous_su2PuncturedNeg⟩
  have hcancel : IsCancelSMul (Multiplicative (ZMod 2)) SU2Punctured :=
    { left_cancel' := fun a g₁ g₂ h => by
        change (if Multiplicative.toAdd a = 0 then g₁ else su2PuncturedNeg g₁) =
          (if Multiplicative.toAdd a = 0 then g₂ else su2PuncturedNeg g₂) at h
        split_ifs at h
        · exact h
        · simpa using congrArg su2PuncturedNeg h
      right_cancel' := fun a b g h => by
        have ha_eq : Multiplicative.ofAdd (Multiplicative.toAdd a) = a := ofAdd_toAdd a
        have hb_eq : Multiplicative.ofAdd (Multiplicative.toAdd b) = b := ofAdd_toAdd b
        rw [← ha_eq, ← hb_eq] at h ⊢
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha
        · rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb
          · rw [ha, hb]
          · exfalso
            rw [ha, hb, ofAdd_zero, one_smul, su2Punctured_smul_ofAdd_one] at h
            exact su2PuncturedNeg_ne_self g h.symm
        · rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb
          · exfalso
            rw [ha, hb, su2Punctured_smul_ofAdd_one, ofAdd_zero, one_smul] at h
            exact su2PuncturedNeg_ne_self g h
          · rw [ha, hb] }
  rw [isQuotientCoveringMap_iff_isCoveringMap_and]
  refine ⟨isCoveringMap_toSO3Punctured, toSO3Punctured_surjective, hcont, hcancel, ?_⟩
  intro g₁ g₂
  rw [Subtype.ext_iff, toSO3Punctured_val, toSO3Punctured_val, toSO3_eq_iff_eq_or_neg,
    MulAction.mem_orbit_iff]
  constructor
  · rintro (h | h)
    · exact ⟨1, by rw [one_smul]; exact Subtype.ext h.symm⟩
    · exact ⟨Multiplicative.ofAdd 1, by
        rw [su2Punctured_smul_ofAdd_one]
        exact Subtype.ext h.symm⟩
  · rintro ⟨a, rfl⟩
    change ((if Multiplicative.toAdd a = 0 then g₂ else su2PuncturedNeg g₂).1 = g₂.1) ∨
      ((if Multiplicative.toAdd a = 0 then g₂ else su2PuncturedNeg g₂).1 = su2Neg g₂.1)
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Fundamental group isomorphism `π₁(SO(3), I₃) ≃* Multiplicative (ZMod 2)`, corresponding to
`π₁(B') = {[e], [γ]}`. -/
noncomputable def pi1SO3EquivZMod2 :
    FundamentalGroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1 ≃* Multiplicative (ZMod 2) := by
  have : SimplyConnectedSpace TauCeti.SU2 := simplyConnectedSpace_su2
  exact (toSO3_isQuotientCoveringMap.fundamentalGroupEquiv ⟨1, map_one _⟩).trans
    MulOpposite.opMulEquiv.symm

/-- Fundamental group isomorphism `π₁(SO(3) \ {I₃}, R₀) ≃* Multiplicative (ZMod 2)` for any
basepoint `R₀ ∈ SO3Punctured`, corresponding to `π₁(B) = {[e], [γ]}`. -/
noncomputable def pi1SO3PuncturedEquivZMod2 (R₀ : SO3Punctured) :
    FundamentalGroup SO3Punctured R₀ ≃* Multiplicative (ZMod 2) := by
  have : SimplyConnectedSpace SU2Punctured := simplyConnectedSpace_su2Punctured
  let g₀ : toSO3Punctured ⁻¹' {R₀} :=
    ⟨(toSO3Punctured_surjective R₀).choose, (toSO3Punctured_surjective R₀).choose_spec⟩
  exact (toSO3Punctured_isQuotientCoveringMap.fundamentalGroupEquiv g₀).trans
    MulOpposite.opMulEquiv.symm

/-- Cardinality `Nat.card (π₁(SO(3))) = 2`. -/
theorem natCard_pi1SO3 :
    Nat.card (FundamentalGroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1) = 2 := by
  rw [Nat.card_congr pi1SO3EquivZMod2.toEquiv, Nat.card_congr Multiplicative.toAdd]
  exact Nat.card_zmod 2

/-- Cardinality `Nat.card (π₁(SO(3) \ {I₃}, R₀)) = 2`. -/
theorem natCard_pi1SO3Punctured (R₀ : SO3Punctured) :
    Nat.card (FundamentalGroup SO3Punctured R₀) = 2 := by
  rw [Nat.card_congr (pi1SO3PuncturedEquivZMod2 R₀).toEquiv,
    Nat.card_congr Multiplicative.toAdd]
  exact Nat.card_zmod 2

/-- Explicit formula evaluating `pi1SO3PuncturedEquivZMod2` on a loop `[γ]` via any continuous lift
`Γ` in `SU2Punctured`: the class is `1` (`0 : ZMod 2`) if `Γ 1 = Γ 0` and `ofAdd 1` if
`Γ 1 = su2PuncturedNeg (Γ 0)`. -/
theorem pi1SO3PuncturedEquivZMod2_eq_of_lift {R₀ : SO3Punctured} (γ : Path R₀ R₀)
    (Γ : C(I, SU2Punctured)) (hproj : toSO3Punctured ∘ Γ = γ) :
    (Γ 1 = Γ 0 → pi1SO3PuncturedEquivZMod2 R₀ (.of (.mk γ)) = 1) ∧
    (Γ 1 = su2PuncturedNeg (Γ 0) →
      pi1SO3PuncturedEquivZMod2 R₀ (.of (.mk γ)) = Multiplicative.ofAdd 1) := by
  have : SimplyConnectedSpace SU2Punctured := simplyConnectedSpace_su2Punctured
  let e : toSO3Punctured ⁻¹' {R₀} := ⟨Γ 0, (congrFun hproj 0).trans γ.source⟩
  let g₀ : toSO3Punctured ⁻¹' {R₀} :=
    ⟨(toSO3Punctured_surjective R₀).choose, (toSO3Punctured_surjective R₀).choose_spec⟩
  have hbase :
      toSO3Punctured_isQuotientCoveringMap.fundamentalGroupEquiv g₀ =
      toSO3Punctured_isQuotientCoveringMap.fundamentalGroupEquiv e :=
    toSO3Punctured_isQuotientCoveringMap.fundamentalGroupEquiv_eq g₀ e
  constructor
  · intro h1
    have hval := toSO3Punctured_isQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_mk_eq
      (e := e) (γ := γ) (g := (1 : Multiplicative (ZMod 2))) (Γ := Γ) hproj rfl
      (by rw [one_smul]; exact h1)
    change MulOpposite.opMulEquiv.symm
      (toSO3Punctured_isQuotientCoveringMap.fundamentalGroupEquiv g₀ (.of (.mk γ))) = 1
    rw [hbase]
    change MulOpposite.opMulEquiv.symm
      (toSO3Punctured_isQuotientCoveringMap.fundamentalGroupToMulOpposite e (.of (.mk γ))) = 1
    rw [hval]
    rfl
  · intro h1
    have hval := toSO3Punctured_isQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_mk_eq
      (e := e) (γ := γ) (g := Multiplicative.ofAdd (1 : ZMod 2)) (Γ := Γ) hproj rfl
      (by rw [su2Punctured_smul_ofAdd_one]; exact h1)
    change MulOpposite.opMulEquiv.symm
      (toSO3Punctured_isQuotientCoveringMap.fundamentalGroupEquiv g₀ (.of (.mk γ))) =
      Multiplicative.ofAdd 1
    rw [hbase]
    change MulOpposite.opMulEquiv.symm
      (toSO3Punctured_isQuotientCoveringMap.fundamentalGroupToMulOpposite e (.of (.mk γ))) =
      Multiplicative.ofAdd 1
    rw [hval]
    rfl

/-- The inclusion `SO(3) \ {I₃} ↪ SO(3)` induces an isomorphism on `FundamentalGroup`:
removing the identity rotation `I₃` from `SO(3)` preserves `π₁ = {[e], [γ]}`. -/
theorem bijective_fundamentalGroup_map_so3PuncturedIncl (R₀ : SO3Punctured) :
    Function.Bijective (FundamentalGroup.map so3PuncturedIncl R₀) := by
  have : SimplyConnectedSpace TauCeti.SU2 := simplyConnectedSpace_su2
  have : SimplyConnectedSpace SU2Punctured := simplyConnectedSpace_su2Punctured
  let g₀ : SU2Punctured := (toSO3Punctured_surjective R₀).choose
  have hg₀ : toSO3Punctured g₀ = R₀ := (toSO3Punctured_surjective R₀).choose_spec
  let eP : toSO3Punctured ⁻¹' {R₀} := ⟨g₀, hg₀⟩
  let eS : TauCeti.SU2.toSO3 ⁻¹' {R₀.1} := ⟨g₀.1, congrArg Subtype.val hg₀⟩
  let φP := toSO3Punctured_isQuotientCoveringMap.fundamentalGroupEquiv eP
  let φS := toSO3_isQuotientCoveringMap.fundamentalGroupEquiv eS
  have hcomp :
      ∀ α : FundamentalGroup SO3Punctured R₀,
        φS (FundamentalGroup.map so3PuncturedIncl R₀ α) = φP α := by
    intro α
    rcases α with ⟨q⟩
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    let Γ : C(I, SU2Punctured) :=
      isCoveringMap_toSO3Punctured.liftPath γ g₀ (γ.source.trans hg₀.symm)
    have hΓ0 : Γ 0 = g₀ := isCoveringMap_toSO3Punctured.liftPath_zero ..
    have hΓlifts : toSO3Punctured ∘ Γ = γ := isCoveringMap_toSO3Punctured.liftPath_lifts ..
    have hΓ1_proj : toSO3Punctured (Γ 1) = toSO3Punctured g₀ := by
      calc toSO3Punctured (Γ 1) = (toSO3Punctured ∘ Γ) 1 := rfl
        _ = γ 1 := congrFun hΓlifts 1
        _ = R₀ := γ.target
        _ = toSO3Punctured g₀ := hg₀.symm
    let Γ' : C(I, TauCeti.SU2) := ⟨fun t => (Γ t).1, continuous_subtype_val.comp Γ.continuous⟩
    have hΓ'lifts : TauCeti.SU2.toSO3 ∘ Γ' = (γ.map so3PuncturedIncl.continuous) := by
      funext t
      exact congrArg Subtype.val (congrFun hΓlifts t)
    have hmap_eq : FundamentalGroup.map so3PuncturedIncl R₀ (.of (.mk γ)) =
        .of (.mk (γ.map so3PuncturedIncl.continuous)) := by
      change FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk γ).map so3PuncturedIncl) =
        FundamentalGroup.fromPath (.mk (γ.map so3PuncturedIncl.continuous))
      rw [Path.Homotopic.Quotient.mk_map]
    rw [hmap_eq]
    rcases (toSO3_eq_iff_eq_or_neg (Γ 1).1 g₀.1).mp (congrArg Subtype.val hΓ1_proj) with h1 | h1
    · have h1P : Γ 1 = (1 : Multiplicative (ZMod 2)) • g₀ := by
        rw [one_smul]; exact Subtype.ext h1
      have h1S : Γ' 1 = (1 : Multiplicative (ZMod 2)) • g₀.1 := by
        rw [one_smul]; exact h1
      have hL := toSO3_isQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_mk_eq
        (e := eS) (γ := γ.map so3PuncturedIncl.continuous) (g := 1) (Γ := Γ')
        hΓ'lifts (congrArg Subtype.val hΓ0) h1S
      have hR := toSO3Punctured_isQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_mk_eq
        (e := eP) (γ := γ) (g := 1) (Γ := Γ) hΓlifts hΓ0 h1P
      exact hL.trans hR.symm
    · have h1P : Γ 1 = (Multiplicative.ofAdd (1 : ZMod 2)) • g₀ := by
        rw [su2Punctured_smul_ofAdd_one]; exact Subtype.ext h1
      have h1S : Γ' 1 = (Multiplicative.ofAdd (1 : ZMod 2)) • g₀.1 := by
        rw [su2_smul_ofAdd_one]; exact h1
      have hL := toSO3_isQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_mk_eq
        (e := eS) (γ := γ.map so3PuncturedIncl.continuous) (g := Multiplicative.ofAdd 1)
        (Γ := Γ') hΓ'lifts (congrArg Subtype.val hΓ0) h1S
      have hR := toSO3Punctured_isQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_mk_eq
        (e := eP) (γ := γ) (g := Multiplicative.ofAdd 1) (Γ := Γ) hΓlifts hΓ0 h1P
      exact hL.trans hR.symm
  have hfun : (φS : _ → _) ∘ FundamentalGroup.map so3PuncturedIncl R₀ = φP := funext hcomp
  exact (Function.Bijective.of_comp_iff' φS.bijective _).mp (hfun.symm ▸ φP.bijective)

/-! ### 3. Explicit `SU(2)` lift of angle-vectors and crossing parity -/

private lemma dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma dotProduct_self_eq_zero_iff (v : Fin 3 → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  simp only [dotProduct, Fin.sum_univ_three]
  constructor
  · intro h
    ext i
    fin_cases i <;> simp <;> nlinarith
  · rintro rfl
    simp

/-- Euclidean length `√(v ⬝ᵥ v)` of an angle-vector `v : Fin 3 → ℝ`. -/
private noncomputable def vecLen (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ v)

@[simp]
private lemma vecLen_zero : vecLen 0 = 0 := by
  simp [vecLen]

private lemma vecLen_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecLen v :=
  Real.sqrt_nonneg _

private lemma vecLen_sq (v : Fin 3 → ℝ) : vecLen v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dotProduct_self_nonneg v)

private lemma vecLen_pos_iff (v : Fin 3 → ℝ) : 0 < vecLen v ↔ v ≠ 0 := by
  rw [vecLen, Real.sqrt_pos]
  constructor
  · intro h hv
    subst hv
    simp at h
  · intro hv
    exact lt_of_le_of_ne (dotProduct_self_nonneg v)
      (Ne.symm ((dotProduct_self_eq_zero_iff v).not.mpr hv))

@[simp]
private lemma vecLen_neg (v : Fin 3 → ℝ) : vecLen (-v) = vecLen v := by
  simp [vecLen]

/-- Unit direction `v / ‖v‖` (taking `0` at `v = 0`). -/
private noncomputable def unitDir (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if v = 0 then 0 else (vecLen v)⁻¹ • v

private lemma unitDir_dot_self {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    unitDir v ⬝ᵥ unitDir v = 1 := by
  have hpos : 0 < vecLen v := (vecLen_pos_iff v).mpr hv
  simp only [unitDir, hv, reduceIte, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hsq : vecLen v * vecLen v = v ⬝ᵥ v := by rw [← sq, vecLen_sq]
  field_simp [hpos.ne']
  linarith

/-- Explicit `SU(2)` lift of an angle-vector `v : Fin 3 → ℝ`:
`a₀₀ = cos(‖v‖/2) - i sin(‖v‖/2) u₂`, `a₁₀ = sin(‖v‖/2) u₁ - i sin(‖v‖/2) u₀`,
where `u = v / ‖v‖` (and `a₀₀ = 1, a₁₀ = 0` at `v = 0`). -/
noncomputable def su2OfAngleVector (v : Fin 3 → ℝ) : TauCeti.SU2 :=
  let r := vecLen v
  let u := unitDir v
  su2OfCoords
    (Real.cos (r / 2))
    (-Real.sin (r / 2) * u 2)
    (Real.sin (r / 2) * u 1)
    (-Real.sin (r / 2) * u 0)
    (by
      by_cases hv : v = 0
      · subst hv
        simp [r, u, unitDir]
      · have hu := unitDir_dot_self hv
        simp only [dotProduct, Fin.sum_univ_three] at hu
        have hsc := Real.sin_sq_add_cos_sq (r / 2)
        have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by linarith
        nlinarith [sq_nonneg (Real.sin (r / 2))])

/-- `su2OfAngleVector 0 = 1`. -/
@[simp]
theorem su2OfAngleVector_zero : su2OfAngleVector 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2OfAngleVector, su2OfCoords, unitDir]

/-- `TauCeti.SU2.toSO3 (su2OfAngleVector v)` equals `Matrix.angleVectorRot v`. -/
theorem toSO3_su2OfAngleVector (v : Fin 3 → ℝ) :
    TauCeti.SU2.toSO3 (su2OfAngleVector v) =
      ⟨Matrix.angleVectorRot v, Matrix.angleVectorRot_mem_specialOrthogonalGroup v⟩ := by
  apply Subtype.ext
  change (TauCeti.SU2.toSO3 (su2OfAngleVector v) : Matrix (Fin 3) (Fin 3) ℝ) =
    Matrix.angleVectorRot v
  by_cases hv : v = 0
  · subst hv
    simp [Matrix.angleVectorRot_zero]
  · set r := vecLen v
    set u := unitDir v
    have hu : u ⬝ᵥ u = 1 := unitDir_dot_self hv
    have hr_nonneg : 0 ≤ r := vecLen_nonneg v
    have hv_eq : v = r • u := by
      have hr_pos : 0 < r := (vecLen_pos_iff v).mpr hv
      change v = r • (if v = 0 then 0 else (vecLen v)⁻¹ • v)
      rw [ite_eq_right_iff.mpr (fun h => (hv h).elim), smul_smul, mul_inv_cancel₀ hr_pos.ne',
        one_smul]
    have hrot : Matrix.angleVectorRot v = Matrix.rodrigues u r := by
      rw [hv_eq, Matrix.angleVectorRot_smul hu hr_nonneg]
    rw [hrot]
    set g := su2OfAngleVector v
    set w := Real.cos (r / 2)
    set s := Real.sin (r / 2)
    have hnorm : w ^ 2 + (s * u 0) ^ 2 + (s * u 1) ^ 2 + (s * u 2) ^ 2 = 1 := by
      simp only [dotProduct, Fin.sum_univ_three] at hu
      nlinarith [Real.sin_sq_add_cos_sq (r / 2)]
    have hsin_r : Real.sin r = 2 * w * s := by
      have : r = 2 * (r / 2) := by ring
      conv_lhs => rw [this, Real.sin_two_mul]
      ring
    have h1cos_r : 1 - Real.cos r = 2 * s ^ 2 := by
      have : r = 2 * (r / 2) := by ring
      conv_lhs => rw [this, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (r / 2)]
    rw [TauCeti.SU2.coe_toSO3, Matrix.rodrigues_def, hsin_r, h1cos_r]
    refine Matrix.ext_iff_mulVec.mpr fun y => ?_
    apply TauCeti.pauli_injective
    rw [TauCeti.pauli_pauliRotation_mulVec]
    have hg_coe : ((Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g :
        Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [hg_coe]
    have h00_re : ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = w := rfl
    have h00_im : ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im = -s * u 2 := rfl
    have h01_re : ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = -s * u 1 := by
      change -(s * u 1) = -s * u 1; ring
    have h01_im : ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im = -s * u 0 := rfl
    have h10_re : ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re = s * u 1 := rfl
    have h10_im : ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im = -s * u 0 := rfl
    have h11_re : ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re = w := rfl
    have h11_im : ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1).im = s * u 2 := by
      change -(-s * u 2) = s * u 2; ring
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp only [TauCeti.pauli_apply, TauCeti.crossProductMatrix_apply, Matrix.of_apply,
        Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.star_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Matrix.mulVec, dotProduct, smul_eq_mul, h00_re, h00_im, h01_re, h01_im, h10_re, h10_im,
        h11_re, h11_im, reduceIte] <;>
      first
      | linear_combination (y 2) * hnorm
      | linear_combination (-y 2) * hnorm
      | linear_combination (y 0) * hnorm
      | linear_combination (y 1) * hnorm
      | linear_combination (-y 1) * hnorm
      | ring

/-- `su2OfAngleVector` is continuous everywhere on `Fin 3 → ℝ`, including at `0`. -/
theorem continuous_su2OfAngleVector : Continuous su2OfAngleVector := by
  have hcont_len : Continuous vecLen := by
    unfold vecLen
    have hdot : Continuous (fun v : Fin 3 → ℝ => v ⬝ᵥ v) := by
      simp only [dotProduct, Fin.sum_univ_three]
      fun_prop
    exact Real.continuous_sqrt.comp hdot
  have hcont_sin_u (k : Fin 3) :
      Continuous (fun v : Fin 3 → ℝ => Real.sin (vecLen v / 2) * unitDir v k) := by
    refine continuous_iff_continuousAt.mpr fun v₀ => ?_
    by_cases hv₀ : v₀ = 0
    · subst hv₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun v hv => ?_⟩
      rw [dist_zero_right] at hv
      simp only [vecLen_zero, zero_div, Real.sin_zero, zero_mul, Real.dist_eq, sub_zero]
      by_cases hv0 : v = 0
      · simpa [hv0] using hε
      · have hr_pos : 0 < vecLen v := (vecLen_pos_iff v).mpr hv0
        have hu_le : |unitDir v k| ≤ 1 := by
          have hu := unitDir_dot_self hv0
          simp only [dotProduct, Fin.sum_univ_three] at hu
          have hsq : unitDir v k ^ 2 ≤ 1 := by
            fin_cases k
            · change unitDir v 0 ^ 2 ≤ 1
              nlinarith [sq_nonneg (unitDir v 1), sq_nonneg (unitDir v 2)]
            · change unitDir v 1 ^ 2 ≤ 1
              nlinarith [sq_nonneg (unitDir v 0), sq_nonneg (unitDir v 2)]
            · change unitDir v 2 ^ 2 ≤ 1
              nlinarith [sq_nonneg (unitDir v 0), sq_nonneg (unitDir v 1)]
          nlinarith [abs_nonneg (unitDir v k), sq_abs (unitDir v k)]
        have hsin_le : |Real.sin (vecLen v / 2)| ≤ vecLen v / 2 := by
          have hnonneg : 0 ≤ vecLen v / 2 := by linarith
          calc |Real.sin (vecLen v / 2)|
              ≤ |vecLen v / 2| := Real.abs_sin_le_abs
            _ = vecLen v / 2 := abs_of_nonneg hnonneg
        have hr_le : vecLen v ≤ 2 * ‖v‖ := by
          have hcoord : ∀ j : Fin 3, |v j| ≤ ‖v‖ := fun j => norm_le_pi_norm v j
          have hsum : v ⬝ᵥ v ≤ 3 * ‖v‖ ^ 2 := by
            simp only [dotProduct, Fin.sum_univ_three]
            have h0 : v 0 ^ 2 ≤ ‖v‖ ^ 2 := by
              nlinarith [hcoord 0, abs_nonneg (v 0), sq_abs (v 0), norm_nonneg v]
            have h1 : v 1 ^ 2 ≤ ‖v‖ ^ 2 := by
              nlinarith [hcoord 1, abs_nonneg (v 1), sq_abs (v 1), norm_nonneg v]
            have h2 : v 2 ^ 2 ≤ ‖v‖ ^ 2 := by
              nlinarith [hcoord 2, abs_nonneg (v 2), sq_abs (v 2), norm_nonneg v]
            nlinarith
          calc vecLen v ≤ Real.sqrt ((2 * ‖v‖) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = 2 * ‖v‖ := Real.sqrt_sq (by positivity)
        calc |Real.sin (vecLen v / 2) * unitDir v k|
            = |Real.sin (vecLen v / 2)| * |unitDir v k| := abs_mul _ _
          _ ≤ (vecLen v / 2) * 1 := by gcongr
          _ = vecLen v / 2 := mul_one _
          _ ≤ ‖v‖ := by linarith
          _ < ε := hv
    · have hr_ne : vecLen v₀ ≠ 0 := ((vecLen_pos_iff v₀).mpr hv₀).ne'
      have hcont_at : ContinuousAt
          (fun v : Fin 3 → ℝ => Real.sin (vecLen v / 2) * ((vecLen v)⁻¹ * v k)) v₀ :=
        ((Real.continuous_sin.comp (hcont_len.div_const 2)).continuousAt).mul
          ((hcont_len.continuousAt.inv₀ hr_ne).mul (continuous_apply k).continuousAt)
      refine hcont_at.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hv₀] with v hv
      simp [unitDir, hv]
  have hcos : Continuous (fun v : Fin 3 → ℝ => Real.cos (vecLen v / 2)) :=
    Real.continuous_cos.comp (hcont_len.div_const 2)
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j
  · exact continuous_complex_mk hcos (by simpa [neg_mul] using (hcont_sin_u 2).neg)
  · exact continuous_complex_mk (hcont_sin_u 1).neg (by simpa [neg_mul] using (hcont_sin_u 0).neg)
  · exact continuous_complex_mk (hcont_sin_u 1) (by simpa [neg_mul] using (hcont_sin_u 0).neg)
  · exact continuous_complex_mk hcos (by simpa [neg_mul] using (hcont_sin_u 2))

/-- **Antipodal sign flip on `∂B_π`**: when `v ⬝ᵥ v = π²` (so `‖v‖ = π`), `cos(π/2) = 0` and
`sin(π/2) = 1`, so `su2OfAngleVector (-v) = su2Neg (su2OfAngleVector v)` (i.e., matrix negation in
`SU(2)`). -/
theorem su2OfAngleVector_neg_of_norm_eq_pi {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = Real.pi ^ 2) :
    su2OfAngleVector (-v) = su2Neg (su2OfAngleVector v) := by
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hv
    nlinarith [Real.pi_pos]
  have hv_neg_ne : -v ≠ 0 := neg_ne_zero.mpr hv_ne
  have hlen : vecLen v = Real.pi := by
    rw [vecLen, hv, Real.sqrt_sq Real.pi_pos.le]
  have hlen_neg : vecLen (-v) = Real.pi := by rw [vecLen_neg, hlen]
  have hunit_neg : unitDir (-v) = -unitDir v := by
    simp [unitDir, hv_ne, hv_neg_ne, vecLen_neg]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2OfAngleVector, su2OfCoords, coe_su2Neg, hlen, hlen_neg, hunit_neg,
      Real.cos_pi_div_two]

/-- Every non-zero vector `v` in the closed ball `0 < v ⬝ᵥ v ≤ π²` lifts into `SU2Punctured`
(i.e. `angleVectorRot v ≠ 1`). -/
theorem su2OfAngleVector_mem_punctured {v : Fin 3 → ℝ}
    (hv0 : v ≠ 0) (hvpi : v ⬝ᵥ v ≤ Real.pi ^ 2) :
    TauCeti.SU2.toSO3 (su2OfAngleVector v) ≠ 1 := by
  rw [toSO3_su2OfAngleVector]
  intro h1
  have hmat : Matrix.angleVectorRot v = 1 := congrArg Subtype.val h1
  have hpos : 0 < vecLen v := (vecLen_pos_iff v).mpr hv0
  have hle : vecLen v ≤ Real.pi := by
    rw [← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_le_sqrt hvpi
  have hu : unitDir v ⬝ᵥ unitDir v = 1 := unitDir_dot_self hv0
  have hv_eq : v = vecLen v • unitDir v := by
    change v = vecLen v • (if v = 0 then 0 else (vecLen v)⁻¹ • v)
    rw [ite_eq_right_iff.mpr (fun h => (hv0 h).elim), smul_smul,
      mul_inv_cancel₀ hpos.ne', one_smul]
  rw [hv_eq, Matrix.angleVectorRot_smul hu hpos.le, Matrix.rodrigues_eq_one_iff hu] at hmat
  have hlt : Real.cos (vecLen v) < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hpos
  linarith

/-- The `SU2Punctured`-valued lift of a non-zero angle-vector in `B_π \ {0}`. -/
noncomputable def su2PuncturedOfAngleVector (v : Fin 3 → ℝ)
    (hv0 : v ≠ 0) (hvpi : v ⬝ᵥ v ≤ Real.pi ^ 2) : SU2Punctured :=
  ⟨su2OfAngleVector v, su2OfAngleVector_mem_punctured hv0 hvpi⟩

/-- The `SO3Punctured`-valued rotation of a non-zero angle-vector in `B_π \ {0}`. -/
noncomputable def so3PuncturedOfAngleVector (v : Fin 3 → ℝ)
    (hv0 : v ≠ 0) (hvpi : v ⬝ᵥ v ≤ Real.pi ^ 2) : SO3Punctured :=
  toSO3Punctured (su2PuncturedOfAngleVector v hv0 hvpi)

/-- Matrix coercion of `so3PuncturedOfAngleVector v`. -/
@[simp]
theorem so3PuncturedOfAngleVector_val (v : Fin 3 → ℝ)
    (hv0 : v ≠ 0) (hvpi : v ⬝ᵥ v ≤ Real.pi ^ 2) :
    ((so3PuncturedOfAngleVector v hv0 hvpi).1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.angleVectorRot v := by
  simp [so3PuncturedOfAngleVector, su2PuncturedOfAngleVector, toSO3_su2OfAngleVector]

/-! ### 4. Piecewise-ball cycles with `k` boundary crossings and homotopy classification -/

/-- A closed adiabatic cycle in `B = B_π \ {0}` with `k` antipodal surface crossings on `∂B_π`:
it consists of `k + 1` continuous segments `seg 0, ..., seg k : C(I, ℝ³)` lying in `B_π \ {0}`
such that the cycle starts and ends at `v₀`, and at each transition `i : Fin k` the endpoint
`seg i.castSucc 1` lies on the boundary sphere `∂B_π` (`v ⬝ᵥ v = π²`) and jumps to its antipode
`seg i.succ 0 = -seg i.castSucc 1`. -/
structure CycleWithCrossings (k : ℕ) (v₀ : Fin 3 → ℝ) where
  /-- Continuous angle-vector segments `seg 0, ..., seg k` in `B_π \ {0}`. -/
  seg : Fin (k + 1) → C(I, Fin 3 → ℝ)
  /-- Every point on every segment avoids the origin `0` (`R ≠ I₃`). -/
  ne_zero : ∀ (i : Fin (k + 1)) (t : I), seg i t ≠ 0
  /-- Every point on every segment lies in the closed ball `{v | v ⬝ᵥ v ≤ π²}`. -/
  le_pi_sq : ∀ (i : Fin (k + 1)) (t : I), seg i t ⬝ᵥ seg i t ≤ Real.pi ^ 2
  /-- Starting point of the cycle at `t = 0` on segment `0`. -/
  start_eq : seg 0 0 = v₀
  /-- Ending point of the cycle at `t = 1` on segment `k`. -/
  end_eq : seg (Fin.last k) 1 = v₀
  /-- Each interior transition endpoint lies on the boundary sphere `∂B_π`. -/
  crossing_on_sphere : ∀ (i : Fin k), seg i.castSucc 1 ⬝ᵥ seg i.castSucc 1 = Real.pi ^ 2
  /-- Consecutive segments jump antipodally across `∂B_π`. -/
  crossing_antipodal : ∀ (i : Fin k), seg i.succ 0 = -seg i.castSucc 1

/-- Starting rotation `R₀ ∈ SO3Punctured` of a cycle `C : CycleWithCrossings k v₀`. -/
noncomputable def CycleWithCrossings.basepoint {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) : SO3Punctured :=
  so3PuncturedOfAngleVector v₀
    (C.start_eq ▸ C.ne_zero 0 0) (C.start_eq ▸ C.le_pi_sq 0 0)

/-- Starting `SU2Punctured` lift `g₀ = su2OfAngleVector v₀` of a cycle `C`. -/
noncomputable def CycleWithCrossings.baseLift {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) : SU2Punctured :=
  su2PuncturedOfAngleVector v₀
    (C.start_eq ▸ C.ne_zero 0 0) (C.start_eq ▸ C.le_pi_sq 0 0)

/-- Apply `su2PuncturedNeg` `m` times (`id` for even `m`, `su2PuncturedNeg` for odd `m`). -/
def su2PuncturedSignPow (m : ℕ) (g : SU2Punctured) : SU2Punctured :=
  if Even m then g else su2PuncturedNeg g

/-- `su2PuncturedSignPow 0` is the identity. -/
@[simp]
theorem su2PuncturedSignPow_zero (g : SU2Punctured) :
    su2PuncturedSignPow 0 g = g := by simp [su2PuncturedSignPow]

/-- Incrementing `m` flips the antipodal sign on `SU2Punctured`. -/
theorem su2PuncturedSignPow_succ (m : ℕ) (g : SU2Punctured) :
    su2PuncturedSignPow (m + 1) g = su2PuncturedNeg (su2PuncturedSignPow m g) := by
  simp only [su2PuncturedSignPow, Nat.even_add_one]
  split_ifs <;> simp

/-- `su2PuncturedSignPow m g = g` for even `m`. -/
theorem su2PuncturedSignPow_of_even {m : ℕ} (hm : Even m) (g : SU2Punctured) :
    su2PuncturedSignPow m g = g := by simp [su2PuncturedSignPow, hm]

/-- `su2PuncturedSignPow m g = su2PuncturedNeg g` for odd `m`. -/
theorem su2PuncturedSignPow_of_odd {m : ℕ} (hm : Odd m) (g : SU2Punctured) :
    su2PuncturedSignPow m g = su2PuncturedNeg g := by
  simp [su2PuncturedSignPow, Nat.not_even_iff_odd.mpr hm]

/-- Projection to `SO3Punctured` is invariant under `su2PuncturedSignPow m`. -/
theorem toSO3Punctured_su2PuncturedSignPow (m : ℕ) (g : SU2Punctured) :
    toSO3Punctured (su2PuncturedSignPow m g) = toSO3Punctured g := by
  unfold su2PuncturedSignPow
  split_ifs
  · rfl
  · exact toSO3Punctured_su2PuncturedNeg g

/-- The `i`-th segment lifted continuously into `SU2Punctured`, with sign `(-1)^i`. -/
private noncomputable def CycleWithCrossings.segLift {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) (i : Fin (k + 1)) : C(I, SU2Punctured) where
  toFun t := su2PuncturedSignPow i.val
    (su2PuncturedOfAngleVector (C.seg i t) (C.ne_zero i t) (C.le_pi_sq i t))
  continuous_toFun := by
    have hbase : Continuous fun t : I =>
        su2PuncturedOfAngleVector (C.seg i t) (C.ne_zero i t) (C.le_pi_sq i t) :=
      Continuous.subtype_mk (continuous_su2OfAngleVector.comp (C.seg i).continuous) _
    unfold su2PuncturedSignPow
    split_ifs
    · exact hbase
    · exact continuous_su2PuncturedNeg.comp hbase

/-- Successive lifted segments match continuously at every antipodal crossing `i : Fin k` because
the sign flip `su2OfAngleVector (-v) = su2Neg (su2OfAngleVector v)` cancels the parity step
`(-1)^(i+1) = -(-1)^i`. -/
private lemma CycleWithCrossings.segLift_join {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) (i : Fin k) :
    C.segLift i.castSucc 1 = C.segLift i.succ 0 := by
  simp only [segLift, ContinuousMap.coe_mk, Fin.val_castSucc, Fin.val_succ,
    su2PuncturedSignPow_succ]
  have hflip :
      su2PuncturedOfAngleVector (C.seg i.succ 0) (C.ne_zero i.succ 0) (C.le_pi_sq i.succ 0) =
        su2PuncturedNeg (su2PuncturedOfAngleVector (C.seg i.castSucc 1)
          (C.ne_zero i.castSucc 1) (C.le_pi_sq i.castSucc 1)) := by
    apply Subtype.ext
    simpa [su2PuncturedOfAngleVector, C.crossing_antipodal i] using
      su2OfAngleVector_neg_of_norm_eq_pi (C.crossing_on_sphere i)
  rw [hflip]
  unfold su2PuncturedSignPow
  split_ifs <;> simp

/-- Concatenation of the first `m + 1` lifted segments into a single path in `SU2Punctured`,
constructed by recursion on `m`. -/
private noncomputable def CycleWithCrossings.prefixLift {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) :
    (m : ℕ) → (hm : m ≤ k) →
      Path (C.segLift 0 0) (C.segLift ⟨m, Nat.lt_succ_of_le hm⟩ 1)
  | 0, _ => ⟨C.segLift 0, rfl, rfl⟩
  | m + 1, hm =>
      (C.prefixLift m (Nat.le_of_succ_le hm)).trans
        ⟨C.segLift ⟨m + 1, Nat.lt_succ_of_le hm⟩, (C.segLift_join ⟨m, hm⟩).symm, rfl⟩

/-- The continuous lifted path `Γ` in `SU2Punctured` of a `k`-crossing cycle `C`, starting at
`C.baseLift` and ending at `su2PuncturedSignPow k C.baseLift` (`(-1)^k • g₀`). -/
noncomputable def CycleWithCrossings.liftedPath {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) :
    Path C.baseLift (su2PuncturedSignPow k C.baseLift) :=
  (C.prefixLift k le_rfl).cast
    (Subtype.ext (by simp [baseLift, segLift, su2PuncturedOfAngleVector, C.start_eq]))
    (by
      have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
      apply Subtype.ext
      simp only [segLift, ContinuousMap.coe_mk, hlast]
      have harg : su2PuncturedOfAngleVector (C.seg (Fin.last k) 1)
          (C.ne_zero (Fin.last k) 1) (C.le_pi_sq (Fin.last k) 1) = C.baseLift :=
        Subtype.ext (by simp [baseLift, su2PuncturedOfAngleVector, C.end_eq])
      rw [harg])

/-- The projected closed loop `C_SO3 : Path C.basepoint C.basepoint` in `SO3Punctured`. -/
noncomputable def CycleWithCrossings.toLoop {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) : Path C.basepoint C.basepoint :=
  (C.liftedPath.map isCoveringMap_toSO3Punctured.continuous).cast rfl
    (by rw [toSO3Punctured_su2PuncturedSignPow]; rfl)

/-- The endpoint of the lifted path `C.liftedPath` is `g₀` when `Even k` and `-g₀` when `Odd k`. -/
theorem CycleWithCrossings.liftedPath_endpoint {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) :
    (Even k → C.liftedPath 1 = C.baseLift) ∧
    (Odd k → C.liftedPath 1 = su2PuncturedNeg C.baseLift) :=
  ⟨fun hk => by rw [C.liftedPath.target, su2PuncturedSignPow_of_even hk],
   fun hk => by rw [C.liftedPath.target, su2PuncturedSignPow_of_odd hk]⟩

/-- The homotopy class `[C_SO3] ∈ π₁(SO(3) \ {I₃}, R₀)` represented by `C.toLoop`. -/
noncomputable def CycleWithCrossings.homotopyClass {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) : FundamentalGroup SO3Punctured C.basepoint :=
  .of (.mk C.toLoop)

/-- **Homotopy classification of adiabatic cycles**: the homotopy class `[C_SO3]` in
`π₁(SO(3) \ {I₃}, R₀) ≅ Multiplicative (ZMod 2)` equals the crossing count `k` modulo `2`. -/
theorem pi1SO3PuncturedEquivZMod2_cycle {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) :
    pi1SO3PuncturedEquivZMod2 C.basepoint C.homotopyClass =
      Multiplicative.ofAdd (k : ZMod 2) := by
  have hproj : toSO3Punctured ∘ C.liftedPath.toContinuousMap = C.toLoop := by ext t; rfl
  have hcrit := pi1SO3PuncturedEquivZMod2_eq_of_lift C.toLoop C.liftedPath.toContinuousMap hproj
  have h0 : C.liftedPath.toContinuousMap 0 = C.baseLift := C.liftedPath.source
  rcases Nat.even_or_odd k with hk | hk
  · rw [ZMod.natCast_eq_zero_iff_even.mpr hk]
    exact hcrit.1 (by rw [h0]; exact C.liftedPath_endpoint.1 hk)
  · have hk1 : (k : ZMod 2) = 1 := by
      rcases hk with ⟨m, rfl⟩
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    rw [hk1]
    exact hcrit.2 (by rw [h0]; exact C.liftedPath_endpoint.2 hk)

/-- **Contractibility criterion**: `[C_SO3] = 1` in `π₁(SO(3) \ {I₃}, R₀)` if and only if the
number of boundary crossings `k = ν(C)` is even. -/
theorem homotopyClass_eq_one_iff_even_crossings {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) :
    C.homotopyClass = 1 ↔ Even k := by
  rw [← (pi1SO3PuncturedEquivZMod2 C.basepoint).injective.eq_iff, map_one,
    pi1SO3PuncturedEquivZMod2_cycle]
  change Multiplicative.ofAdd (k : ZMod 2) = Multiplicative.ofAdd 0 ↔ Even k
  rw [Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_zero_iff_even]

/-- **Non-contractibility criterion**: `[C_SO3]` equals the unique nontrivial homotopy class `[γ]`
(corresponding to `1 : ZMod 2`) if and only if the number of boundary crossings `k = ν(C)` is
odd. -/
theorem homotopyClass_iff_odd_crossings {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) :
    pi1SO3PuncturedEquivZMod2 C.basepoint C.homotopyClass = Multiplicative.ofAdd 1 ↔ Odd k := by
  rw [pi1SO3PuncturedEquivZMod2_cycle, Multiplicative.ofAdd.injective.eq_iff]
  constructor
  · intro h
    refine Nat.not_even_iff_odd.mp fun heven => ?_
    rw [ZMod.natCast_eq_zero_iff_even.mpr heven] at h
    exact zero_ne_one h
  · rintro ⟨m, rfl⟩
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]

/-- Two cycles with the same base angle-vector `v₀` have the same basepoint in `SO3Punctured`. -/
theorem CycleWithCrossings.basepoint_eq {k₁ k₂ : ℕ} {v₀ : Fin 3 → ℝ}
    (C₁ : CycleWithCrossings k₁ v₀) (C₂ : CycleWithCrossings k₂ v₀) :
    C₁.basepoint = C₂.basepoint := by
  apply Subtype.ext
  apply Subtype.ext
  simp [CycleWithCrossings.basepoint]

/-- **Pairwise crossing cancellation**: any two cycles with the same base angle-vector `v₀` whose
crossing counts have the same parity determine the same element of `ZMod 2` (and hence are
homotopic in `SO(3) \ {I₃}` up to the canonical basepoint identification); in particular, surface
crossings cancel in pairs. -/
theorem crossings_cancel_in_pairs {k₁ k₂ : ℕ} {v₀ : Fin 3 → ℝ}
    (C₁ : CycleWithCrossings k₁ v₀) (C₂ : CycleWithCrossings k₂ v₀)
    (hpar : (k₁ : ZMod 2) = (k₂ : ZMod 2)) :
    pi1SO3PuncturedEquivZMod2 C₁.basepoint C₁.homotopyClass =
      pi1SO3PuncturedEquivZMod2 C₂.basepoint C₂.homotopyClass := by
  rw [pi1SO3PuncturedEquivZMod2_cycle C₁, pi1SO3PuncturedEquivZMod2_cycle C₂, hpar]

/-- Every cycle with `2` boundary crossings is contractible in `SO(3) \ {I₃}`. -/
theorem two_crossings_contractible {v₀ : Fin 3 → ℝ} (C : CycleWithCrossings 2 v₀) :
    C.homotopyClass = 1 :=
  (homotopyClass_eq_one_iff_even_crossings C).mpr ⟨1, rfl⟩

/-- **Action variable holonomy iff nontrivial homotopy class**: the axis sign factor `(-1 : ℝ) ^ k`
from `n₁ = (-1)^ν(C) n₀` and `I(n₁) = (-1)^ν(C) I(n₀)` reverses sign (`= -1`) if and only if
`[C_SO3]` is noncontractible (`≠ 1`, equivalently equals `[γ]`) in `π₁(SO(3) \ {I₃}, R₀)`. -/
theorem actionHolonomy_iff_nontrivial_homotopy {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) :
    ((-1 : ℝ) ^ k = -1 ↔ C.homotopyClass ≠ 1) ∧
    ((-1 : ℝ) ^ k = -1 ↔
      pi1SO3PuncturedEquivZMod2 C.basepoint C.homotopyClass = Multiplicative.ofAdd 1) := by
  have hpow : (-1 : ℝ) ^ k = -1 ↔ Odd k := by
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow]
      exact ⟨fun h => by norm_num at h, fun ho => (Nat.not_even_iff_odd.mpr ho hk).elim⟩
    · rw [hk.neg_one_pow]
      exact ⟨fun _ => hk, fun _ => rfl⟩
  exact ⟨by rw [hpow, ne_eq, homotopyClass_eq_one_iff_even_crossings, Nat.not_even_iff_odd],
    by rw [hpow, homotopyClass_iff_odd_crossings]⟩

/-- Explicit action-variable form of the homotopy criterion: for any rotation axis `n₀` and
phase-space angular momentum `S` with `n₀ ⬝ᵥ S ≠ 0`, the action variable `I(n) = n ⬝ᵥ S` reverses
sign under a cycle `C` (`((-1)^k • n₀) ⬝ᵥ S = -(n₀ ⬝ᵥ S)`) if and only if `[C_SO3] ≠ 1` in
`π₁(SO(3) \ {I₃}, R₀)`. -/
theorem actionVariable_reverses_iff_nontrivial_homotopy {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) {n₀ S : Fin 3 → ℝ} (hI : n₀ ⬝ᵥ S ≠ 0) :
    (((-1 : ℝ) ^ k • n₀) ⬝ᵥ S = -(n₀ ⬝ᵥ S)) ↔ C.homotopyClass ≠ 1 := by
  have hlhs : (((-1 : ℝ) ^ k • n₀) ⬝ᵥ S = -(n₀ ⬝ᵥ S)) ↔ (-1 : ℝ) ^ k = -1 := by
    rw [smul_dotProduct, smul_eq_mul]
    constructor
    · intro h
      have h1 : ((-1 : ℝ) ^ k - (-1)) * (n₀ ⬝ᵥ S) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hI)
    · intro h
      rw [h]
      ring
  rw [hlhs]
  exact (actionHolonomy_iff_nontrivial_homotopy C).1

end Papers.arxiv_2610_40671
