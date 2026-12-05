module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Richter-Gebert, "An almost trivial
   observation about the icosahedron", arXiv:2603.19827, https://arxiv.org/abs/2603.19827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2603_19827.Configuration

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Regular Icosahedron and Small Stellated Dodecahedron Realizations

Concrete realizations `stdIco` (`G`), `stellatedIco` (`G*`), and `goldenIco` (over `ℤ[φ]`), with
metric regularity, coplanarity of `D`, non-degeneracy (`ND`), and matroid-realization proofs for
`Kepler.tex` (`Kepler.tex:205-290`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2603_19827

/-! ### 1. Canonical Realizations `stdIco`, `stellatedIco`, and `goldenIco` -/

/-- Canonical unit-sphere regular icosahedron realization `I` (great dodecahedron `G`). -/
@[expose]
noncomputable def stdIco : IcoVertex → EuclideanSpace ℝ (Fin 3)
  | .o0 => !₂[0, 0, 1] | .u0 => !₂[0, 0, -1]
  | .o1 => !₂[(2 / √5) * Real.cos (2 * Real.pi * (0 : ℕ) / 5),
               (2 / √5) * Real.sin (2 * Real.pi * (0 : ℕ) / 5), 1 / √5]
  | .o2 => !₂[(2 / √5) * Real.cos (2 * Real.pi * (1 : ℕ) / 5),
               (2 / √5) * Real.sin (2 * Real.pi * (1 : ℕ) / 5), 1 / √5]
  | .o3 => !₂[(2 / √5) * Real.cos (2 * Real.pi * (2 : ℕ) / 5),
               (2 / √5) * Real.sin (2 * Real.pi * (2 : ℕ) / 5), 1 / √5]
  | .o4 => !₂[(2 / √5) * Real.cos (2 * Real.pi * (3 : ℕ) / 5),
               (2 / √5) * Real.sin (2 * Real.pi * (3 : ℕ) / 5), 1 / √5]
  | .o5 => !₂[(2 / √5) * Real.cos (2 * Real.pi * (4 : ℕ) / 5),
               (2 / √5) * Real.sin (2 * Real.pi * (4 : ℕ) / 5), 1 / √5]
  | .u1 => - !₂[(2 / √5) * Real.cos (2 * Real.pi * (0 : ℕ) / 5),
                 (2 / √5) * Real.sin (2 * Real.pi * (0 : ℕ) / 5), 1 / √5]
  | .u2 => - !₂[(2 / √5) * Real.cos (2 * Real.pi * (1 : ℕ) / 5),
                 (2 / √5) * Real.sin (2 * Real.pi * (1 : ℕ) / 5), 1 / √5]
  | .u3 => - !₂[(2 / √5) * Real.cos (2 * Real.pi * (2 : ℕ) / 5),
                 (2 / √5) * Real.sin (2 * Real.pi * (2 : ℕ) / 5), 1 / √5]
  | .u4 => - !₂[(2 / √5) * Real.cos (2 * Real.pi * (3 : ℕ) / 5),
                 (2 / √5) * Real.sin (2 * Real.pi * (3 : ℕ) / 5), 1 / √5]
  | .u5 => - !₂[(2 / √5) * Real.cos (2 * Real.pi * (4 : ℕ) / 5),
                 (2 / √5) * Real.sin (2 * Real.pi * (4 : ℕ) / 5), 1 / √5]

/-- `stdIco` sends antipodal vertices to negatives. -/
@[simp]
theorem stdIco_antipode (v : IcoVertex) : stdIco v.antipode = -stdIco v := by
  cases v with
  | o0 => change !₂[0, 0, (-1 : ℝ)] = -!₂[0, 0, 1]; ext i; fin_cases i <;> simp
  | u0 => change !₂[0, 0, (1 : ℝ)] = -!₂[0, 0, -1]; ext i; fin_cases i <;> simp
  | _ => first | rfl | exact (neg_neg _).symm

/-- `stdIco` on the upper ring. -/
theorem stdIco_overRing (k : Fin 5) :
    stdIco (IcoVertex.overRing k) = !₂[(2 / √5) * Real.cos (2 * Real.pi * (k : ℕ) / 5),
      (2 / √5) * Real.sin (2 * Real.pi * (k : ℕ) / 5), 1 / √5] := by fin_cases k <;> rfl

/-- `stdIco` on the lower ring. -/
theorem stdIco_underRing (k : Fin 5) :
    stdIco (IcoVertex.underRing k) = -stdIco (IcoVertex.overRing k) := by fin_cases k <;> rfl

/-- The permuted realization `G*` (small stellated dodecahedron), `stdIco ∘ IcoVertex.trans`. -/
@[expose]
noncomputable def stellatedIco : IcoVertex → EuclideanSpace ℝ (Fin 3) := stdIco ∘ IcoVertex.trans
theorem stellatedIco_def : stellatedIco = stdIco ∘ IcoVertex.trans := by rfl
theorem stellatedIco_apply (v : IcoVertex) : stellatedIco v = stdIco v.trans := by rfl

/-- `stellatedIco` sends antipodal vertices to negatives. -/
@[simp]
theorem stellatedIco_antipode (v : IcoVertex) : stellatedIco v.antipode = -stellatedIco v := by
  rw [stellatedIco_apply, stellatedIco_apply, IcoVertex.trans_antipode, stdIco_antipode]

/-- `stellatedIco` has the exact same vertex set in `ℝ³` as `stdIco`. -/
theorem range_stellatedIco : Set.range stellatedIco = Set.range stdIco := by
  rw [stellatedIco_def, Set.range_comp, ← IcoVertex.coe_transEquiv,
    IcoVertex.transEquiv.surjective.range_eq, Set.image_univ]

/-- Golden-rectangle icosahedron realization in `ℝ³` with coordinates in `ℤ[φ]`. -/
@[expose]
noncomputable def goldenIco : IcoVertex → EuclideanSpace ℝ (Fin 3)
  | .o0 => !₂[0, 1, Real.goldenRatio] | .u0 => - !₂[0, 1, Real.goldenRatio]
  | .o1 => !₂[0, -1, Real.goldenRatio] | .u1 => - !₂[0, -1, Real.goldenRatio]
  | .o2 => !₂[Real.goldenRatio, 0, 1] | .u2 => - !₂[Real.goldenRatio, 0, 1]
  | .o3 => !₂[1, Real.goldenRatio, 0] | .u3 => - !₂[1, Real.goldenRatio, 0]
  | .o4 => !₂[-1, Real.goldenRatio, 0] | .u4 => - !₂[-1, Real.goldenRatio, 0]
  | .o5 => !₂[-Real.goldenRatio, 0, 1] | .u5 => - !₂[-Real.goldenRatio, 0, 1]

/-- `goldenIco` sends antipodal vertices to negatives. -/
@[simp]
theorem goldenIco_antipode (v : IcoVertex) : goldenIco v.antipode = -goldenIco v := by
  cases v <;> first | rfl | exact (neg_neg _).symm

/-- Explicit linear equivalence of `ℝ³` sending `goldenIco` onto `stdIco`. -/
noncomputable def goldenToStdEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[(-Real.goldenRatio * x 1 + x 2) / (Real.goldenRatio + 2),
    x 0 / √(Real.goldenRatio + 2), (x 1 + Real.goldenRatio * x 2) / (Real.goldenRatio + 2)]
  map_add' x y := by
    ext i; fin_cases i
    · change (-Real.goldenRatio * (x 1 + y 1) + (x 2 + y 2)) / _ = _ / _ + _ / _; ring
    · change (x 0 + y 0) / _ = x 0 / _ + y 0 / _; ring
    · change ((x 1 + y 1) + Real.goldenRatio * (x 2 + y 2)) / _ = _ / _ + _ / _; ring
  map_smul' r x := by
    ext i; fin_cases i
    · change (-Real.goldenRatio * (r * x 1) + r * x 2) / _ = r * (_ / _); ring
    · change (r * x 0) / _ = r * (x 0 / _); ring
    · change (r * x 1 + Real.goldenRatio * (r * x 2)) / _ = r * (_ / _); ring
  invFun u := !₂[√(Real.goldenRatio + 2) * u 1, -Real.goldenRatio * u 0 + u 2,
    u 0 + Real.goldenRatio * u 2]
  left_inv x := by
    have hpos : 0 < Real.goldenRatio + 2 := by linarith [Real.goldenRatio_pos]
    ext i; fin_cases i
    · exact mul_div_cancel₀ (x 0) (Real.sqrt_pos.mpr hpos).ne'
    · change -Real.goldenRatio * ((-Real.goldenRatio * x 1 + x 2) / _) + _ / _ = x 1
      rw [← mul_div_assoc, ← add_div, div_eq_iff hpos.ne']
      linear_combination x 1 * Real.goldenRatio_sq
    · change (-Real.goldenRatio * x 1 + x 2) / _ + Real.goldenRatio * (_ / _) = x 2
      rw [← mul_div_assoc, ← add_div, div_eq_iff hpos.ne']
      linear_combination x 2 * Real.goldenRatio_sq
  right_inv u := by
    have hpos : 0 < Real.goldenRatio + 2 := by linarith [Real.goldenRatio_pos]
    ext i; fin_cases i
    · change (-Real.goldenRatio * (-Real.goldenRatio * u 0 + u 2) +
        (u 0 + Real.goldenRatio * u 2)) / (Real.goldenRatio + 2) = u 0
      rw [div_eq_iff hpos.ne']; linear_combination u 0 * Real.goldenRatio_sq
    · exact mul_div_cancel_left₀ (u 1) (Real.sqrt_pos.mpr hpos).ne'
    · change ((-Real.goldenRatio * u 0 + u 2) +
        Real.goldenRatio * (u 0 + Real.goldenRatio * u 2)) / (Real.goldenRatio + 2) = u 2
      rw [div_eq_iff hpos.ne']; linear_combination u 2 * Real.goldenRatio_sq
theorem goldenToStdEquiv_apply (x : EuclideanSpace ℝ (Fin 3)) :
    goldenToStdEquiv x = !₂[(-Real.goldenRatio * x 1 + x 2) / (Real.goldenRatio + 2),
      x 0 / √(Real.goldenRatio + 2),
      (x 1 + Real.goldenRatio * x 2) / (Real.goldenRatio + 2)] := by rfl
theorem goldenToStdEquiv_symm_apply (u : EuclideanSpace ℝ (Fin 3)) :
    goldenToStdEquiv.symm u = !₂[√(Real.goldenRatio + 2) * u 1, -Real.goldenRatio * u 0 + u 2,
      u 0 + Real.goldenRatio * u 2] := by rfl

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (√5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
private lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(√5 + 1) / 4 := by
  rw [show 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) by ring, Real.cos_two_mul, cos_two_pi_div_five]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
private lemma sin_two_pi_div_five_mul :
    √(Real.goldenRatio + 2) * ((2 / √5) * Real.sin (2 * Real.pi / 5)) = Real.goldenRatio := by
  have hsin : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [← sq_eq_sq₀ (by positivity) Real.goldenRatio_pos.le, mul_pow, mul_pow,
    Real.sq_sqrt (by linarith [Real.goldenRatio_pos]), Real.sin_sq, cos_two_pi_div_five,
    Real.goldenRatio]
  field_simp [show (√5 : ℝ) ≠ 0 by positivity]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
private lemma sin_four_pi_div_five_mul :
    √(Real.goldenRatio + 2) * ((2 / √5) * Real.sin (4 * Real.pi / 5)) = 1 := by
  have hsin : 0 < Real.sin (4 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [← sq_eq_sq₀ (by positivity) zero_le_one, mul_pow, mul_pow,
    Real.sq_sqrt (by linarith [Real.goldenRatio_pos]), Real.sin_sq, cos_four_pi_div_five,
    Real.goldenRatio]
  field_simp [show (√5 : ℝ) ≠ 0 by positivity]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
private lemma symm_ring_eq {c s x0 x1 x2 : ℝ}
    (h0 : √(Real.goldenRatio + 2) * ((2 / √5) * s) = x0)
    (h1 : -Real.goldenRatio * ((2 / √5) * c) + 1 / √5 = x1)
    (h2 : (2 / √5) * c + Real.goldenRatio * (1 / √5) = x2) :
    goldenToStdEquiv.symm !₂[(2 / √5) * c, (2 / √5) * s, 1 / √5] = !₂[x0, x1, x2] := by
  rw [goldenToStdEquiv_symm_apply]; ext i; fin_cases i; exacts [h0, h1, h2]
private lemma goldenToStdEquiv_symm_stdIco (v : IcoVertex) :
    goldenToStdEquiv.symm (stdIco v) = goldenIco v := by
  have h5ne : √5 ≠ 0 := by positivity
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc0 : -Real.goldenRatio * ((2 / √5) * 1) + 1 / √5 = -1 ∧
      (2 / √5) * 1 + Real.goldenRatio * (1 / √5) = Real.goldenRatio := by
    rw [Real.goldenRatio]; constructor <;> (field_simp [h5ne]; nlinarith)
  have hc1 : -Real.goldenRatio * ((2 / √5) * ((√5 - 1) / 4)) + 1 / √5 = 0 ∧
      (2 / √5) * ((√5 - 1) / 4) + Real.goldenRatio * (1 / √5) = 1 := by
    rw [Real.goldenRatio]; constructor <;> (field_simp [h5ne]; nlinarith)
  have hc2 : -Real.goldenRatio * ((2 / √5) * (-(√5 + 1) / 4)) + 1 / √5 = Real.goldenRatio ∧
      (2 / √5) * (-(√5 + 1) / 4) + Real.goldenRatio * (1 / √5) = 0 := by
    rw [Real.goldenRatio]; constructor <;> (field_simp [h5ne]; nlinarith)
  have ho0 : goldenToStdEquiv.symm (stdIco .o0) = goldenIco .o0 := by
    ext i; fin_cases i <;> simp [goldenIco, stdIco, goldenToStdEquiv_symm_apply]
  have ho1 : goldenToStdEquiv.symm (stdIco .o1) = goldenIco .o1 :=
    symm_ring_eq (by simp) (by simpa using hc0.1) (by simpa using hc0.2)
  have ho2 : goldenToStdEquiv.symm (stdIco .o2) = goldenIco .o2 :=
    symm_ring_eq (by simpa using sin_two_pi_div_five_mul)
      (by simpa [cos_two_pi_div_five] using hc1.1) (by simpa [cos_two_pi_div_five] using hc1.2)
  have ha3 : (2 * Real.pi * (2 : ℕ) / 5 : ℝ) = 4 * Real.pi / 5 := by push_cast; ring
  have ho3 : goldenToStdEquiv.symm (stdIco .o3) = goldenIco .o3 :=
    symm_ring_eq (by rw [ha3]; exact sin_four_pi_div_five_mul)
      (by rw [ha3, cos_four_pi_div_five]; exact hc2.1)
      (by rw [ha3, cos_four_pi_div_five]; exact hc2.2)
  have ha4 : (2 * Real.pi * (3 : ℕ) / 5 : ℝ) = 2 * Real.pi - 4 * Real.pi / 5 := by push_cast; ring
  have ho4 : goldenToStdEquiv.symm (stdIco .o4) = goldenIco .o4 :=
    symm_ring_eq (by rw [ha4, Real.sin_two_pi_sub]; linarith [sin_four_pi_div_five_mul])
      (by rw [ha4, Real.cos_two_pi_sub, cos_four_pi_div_five]; exact hc2.1)
      (by rw [ha4, Real.cos_two_pi_sub, cos_four_pi_div_five]; exact hc2.2)
  have ha5 : (2 * Real.pi * (4 : ℕ) / 5 : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 := by push_cast; ring
  have ho5 : goldenToStdEquiv.symm (stdIco .o5) = goldenIco .o5 :=
    symm_ring_eq (by rw [ha5, Real.sin_two_pi_sub]; linarith [sin_two_pi_div_five_mul])
      (by rw [ha5, Real.cos_two_pi_sub, cos_two_pi_div_five]; exact hc1.1)
      (by rw [ha5, Real.cos_two_pi_sub, cos_two_pi_div_five]; exact hc1.2)
  have hu (w : IcoVertex) (hw : goldenToStdEquiv.symm (stdIco w) = goldenIco w) :
      goldenToStdEquiv.symm (stdIco w.antipode) = goldenIco w.antipode := by
    rw [stdIco_antipode, goldenIco_antipode, map_neg, hw]
  cases v with
  | o0 => exact ho0 | o1 => exact ho1 | o2 => exact ho2
  | o3 => exact ho3 | o4 => exact ho4 | o5 => exact ho5
  | u0 => exact hu .o0 ho0 | u1 => exact hu .o1 ho1 | u2 => exact hu .o2 ho2
  | u3 => exact hu .o3 ho3 | u4 => exact hu .o4 ho4 | u5 => exact hu .o5 ho5

/-- `goldenToStdEquiv` maps each vertex of `goldenIco` to the corresponding vertex of `stdIco`. -/
@[simp]
theorem goldenToStdEquiv_goldenIco (v : IcoVertex) :
    goldenToStdEquiv (goldenIco v) = stdIco v := by
  rw [← goldenToStdEquiv_symm_stdIco v, goldenToStdEquiv.apply_symm_apply]

/-! ### 2. `ℤ[φ]` Arithmetic, Metric Regularity, and Coplanarity of `D` -/

private abbrev ZPhi := ℤ × ℤ
private noncomputable def evalZPhi (z : ZPhi) : ℝ := (z.1 : ℝ) + (z.2 : ℝ) * Real.goldenRatio
private def zphiSub (x y : ZPhi) : ZPhi := (x.1 - y.1, x.2 - y.2)
private def zphiAdd (x y : ZPhi) : ZPhi := (x.1 + y.1, x.2 + y.2)
private def zphiMul (x y : ZPhi) : ZPhi :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
private lemma evalZPhi_eq_zero_iff {z : ZPhi} : evalZPhi z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [evalZPhi] at h
    have hb : b = 0 := by
      by_contra hb; have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      exact Real.goldenRatio_irrational.ne_rational (-a) b
        (by rw [eq_div_iff hb']; push_cast; linear_combination h)
    subst hb; simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
    exact Prod.ext h rfl
  · rintro ⟨rfl, rfl⟩; simp [evalZPhi]
private lemma evalZPhi_sub (x y : ZPhi) : evalZPhi (zphiSub x y) = evalZPhi x - evalZPhi y := by
  simp only [evalZPhi, zphiSub, Int.cast_sub]; ring
private lemma evalZPhi_add (x y : ZPhi) : evalZPhi (zphiAdd x y) = evalZPhi x + evalZPhi y := by
  simp only [evalZPhi, zphiAdd, Int.cast_add]; ring
private lemma evalZPhi_mul (x y : ZPhi) : evalZPhi (zphiMul x y) = evalZPhi x * evalZPhi y := by
  simp only [evalZPhi, zphiMul, Int.cast_add, Int.cast_mul]
  linear_combination (x.2 * y.2 : ℝ) * Real.goldenRatio_sq.symm
private def goldenZPhi : IcoVertex → Fin 3 → ZPhi
  | .o0 => ![(0, 0), (1, 0), (0, 1)] | .u0 => ![(0, 0), (-1, 0), (0, -1)]
  | .o1 => ![(0, 0), (-1, 0), (0, 1)] | .u1 => ![(0, 0), (1, 0), (0, -1)]
  | .o2 => ![(0, 1), (0, 0), (1, 0)] | .u2 => ![(0, -1), (0, 0), (-1, 0)]
  | .o3 => ![(1, 0), (0, 1), (0, 0)] | .u3 => ![(-1, 0), (0, -1), (0, 0)]
  | .o4 => ![(-1, 0), (0, 1), (0, 0)] | .u4 => ![(1, 0), (0, -1), (0, 0)]
  | .o5 => ![(0, -1), (0, 0), (1, 0)] | .u5 => ![(0, 1), (0, 0), (-1, 0)]
private lemma evalZPhi_goldenZPhi (v : IcoVertex) (i : Fin 3) :
    evalZPhi (goldenZPhi v i) = goldenIco v i := by
  cases v <;> fin_cases i <;> simp [goldenZPhi, goldenIco, evalZPhi]
private def zphiDot (u v : IcoVertex) : ZPhi :=
  zphiAdd (zphiAdd (zphiMul (goldenZPhi u 0) (goldenZPhi v 0))
    (zphiMul (goldenZPhi u 1) (goldenZPhi v 1))) (zphiMul (goldenZPhi u 2) (goldenZPhi v 2))
private lemma evalZPhi_zphiDot (u v : IcoVertex) :
    evalZPhi (zphiDot u v) = ⟪goldenIco u, goldenIco v⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [zphiDot, evalZPhi_add, evalZPhi_mul, evalZPhi_goldenZPhi, RCLike.inner_apply,
    conj_trivial]; ring
private lemma inner_goldenIco_eq (u v : IcoVertex) :
    ⟪goldenIco u, goldenIco v⟫_ℝ = (Real.goldenRatio + 2) * ⟪stdIco u, stdIco v⟫_ℝ := by
  have hcoord (w : EuclideanSpace ℝ (Fin 3)) :
      goldenToStdEquiv.symm w 0 = √(Real.goldenRatio + 2) * w 1 ∧
      goldenToStdEquiv.symm w 1 = -Real.goldenRatio * w 0 + w 2 ∧
      goldenToStdEquiv.symm w 2 = w 0 + Real.goldenRatio * w 2 := ⟨rfl, rfl, rfl⟩
  rw [← goldenToStdEquiv_symm_stdIco u, ← goldenToStdEquiv_symm_stdIco v,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, (hcoord _).1, (hcoord _).2.1, (hcoord _).2.2]
  have hrt : √(Real.goldenRatio + 2) ^ 2 = Real.goldenRatio + 2 :=
    Real.sq_sqrt (by linarith [Real.goldenRatio_pos])
  linear_combination (stdIco v 1 * stdIco u 1) * hrt +
    (stdIco v 0 * stdIco u 0 + stdIco v 2 * stdIco u 2) * Real.goldenRatio_sq

/-- Every vertex of `stdIco` lies on the unit sphere `‖stdIco v‖ = 1`. -/
theorem norm_stdIco (v : IcoVertex) : ‖stdIco v‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq]
  have hself : zphiDot v v = (2, 1) := by cases v <;> rfl
  have h1 := (evalZPhi_zphiDot v v).trans (inner_goldenIco_eq v v)
  simp only [hself, evalZPhi, Int.cast_ofNat, Int.cast_one, one_mul] at h1
  nlinarith [Real.goldenRatio_pos]
private lemma inner_stdIco_of_adj {u v : IcoVertex}
    (huv : SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex u) (toIcoGraphVertex v)) :
    ⟪stdIco u, stdIco v⟫_ℝ = 1 / √5 := by
  have hadj : zphiDot u v = (0, 1) := by revert u v huv; decide
  have h1 := (evalZPhi_zphiDot u v).trans (inner_goldenIco_eq u v)
  simp only [hadj, evalZPhi, Int.cast_zero, Int.cast_one, zero_add, one_mul,
    Real.goldenRatio] at h1
  have h5pos : (0 : ℝ) < √5 := by positivity
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hmul : (1 + √5 + 4) * (⟪stdIco u, stdIco v⟫_ℝ * √5 - 1) = 0 := by
    linear_combination -2 * √5 * h1 + h5
  rw [eq_div_iff h5pos.ne']; linarith [(mul_eq_zero.mp hmul).resolve_left (by linarith)]

/-- Every edge of `stdIco` has squared Euclidean length `2 - 2 / √5`. -/
theorem dist_sq_stdIco_of_adj {u v : IcoVertex}
    (huv : SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex u) (toIcoGraphVertex v)) :
    dist (stdIco u) (stdIco v) ^ 2 = 2 - 2 / √5 := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_stdIco, norm_stdIco, inner_stdIco_of_adj huv]; ring

/-- `stdIco` maps distinct vertices of `IcoVertex` to distinct points of `ℝ³`. -/
theorem stdIco_injective : Function.Injective stdIco := by
  have hz_inj : ∀ u v : IcoVertex, goldenZPhi u = goldenZPhi v → u = v := by
    intro u v h; revert u v h; decide
  intro u v huv
  rw [← goldenToStdEquiv_goldenIco u, ← goldenToStdEquiv_goldenIco v,
    goldenToStdEquiv.injective.eq_iff] at huv
  refine hz_inj u v (funext fun i ↦ ?_)
  have hi := congrArg (fun x ↦ x i) huv
  rw [← evalZPhi_goldenZPhi, ← evalZPhi_goldenZPhi, ← sub_eq_zero, ← evalZPhi_sub,
    evalZPhi_eq_zero_iff, zphiSub, Prod.mk.injEq] at hi
  exact Prod.ext (by omega) (by omega)

/-- `stellatedIco` maps distinct vertices of `IcoVertex` to distinct points of `ℝ³`. -/
theorem stellatedIco_injective : Function.Injective stellatedIco :=
  stdIco_injective.comp IcoVertex.transEquiv.injective

/-- The regular icosahedron `stdIco` satisfies all 12 coplanarities in `pentagonTuple`. -/
theorem isCoplanarRealization_stdIco : IsCoplanarRealization stdIco := by
  rw [isCoplanarRealization_iff]; intro k
  obtain ⟨c, hc⟩ : ∃ c : IcoVertex, ∀ i : Fin 5, SimpleGraph.icosahedronGraph.Adj
      (toIcoGraphVertex c) (toIcoGraphVertex (pentagonTuple k i)) := by revert k; decide
  have hinner : ∀ x ∈ Set.range (stdIco ∘ pentagonTuple k), ⟪stdIco c, x⟫_ℝ = 1 / √5 := by
    rintro x ⟨i, rfl⟩; exact inner_stdIco_of_adj (hc i)
  let φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (innerSL ℝ (stdIco c)).toLinearMap
  have hsurj : Function.Surjective φ := fun r ↦ ⟨r • stdIco c, by simp [φ, norm_stdIco]⟩
  have hker_rank : Module.finrank ℝ (LinearMap.ker φ) = 2 := by
    have hdim := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin,
      Module.finrank_self] at hdim; omega
  rw [Coplanar]
  have hle : vectorSpan ℝ (Set.range (stdIco ∘ pentagonTuple k)) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero, φ,
      ContinuousLinearMap.coe_coe]
    exact (hinner x hx).trans (hinner y hy).symm
  have hker_finrank : Module.rank ℝ (LinearMap.ker φ) = 2 := by
    rw [← Submodule.finrank_eq_rank, hker_rank]; norm_cast
  exact (Submodule.rank_mono hle).trans_eq hker_finrank

/-- `stellatedIco` also satisfies all 12 coplanarities in `pentagonTuple`. -/
theorem isCoplanarRealization_stellatedIco : IsCoplanarRealization stellatedIco := by
  rw [isCoplanarRealization_iff]; intro k
  obtain ⟨k', hk'⟩ := trans_preserves_pentagonSets k
  have hset :
      Set.range (stellatedIco ∘ pentagonTuple k) = Set.range (stdIco ∘ pentagonTuple k') := by
    rw [stellatedIco_def, Function.comp_assoc,
      Set.range_comp stdIco (IcoVertex.trans ∘ pentagonTuple k), hk', ← Set.range_comp]
  rw [hset]; exact (isCoplanarRealization_iff stdIco).mp isCoplanarRealization_stdIco k'

/-! ### 3. Cross Products, Determinants, and the 27 Coplanar Planes of `stdIco` -/

private lemma vectorSpan_linearEquiv_image
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (s : Set (EuclideanSpace ℝ (Fin 3))) :
    vectorSpan ℝ (e '' s) = (vectorSpan ℝ s).map e.toLinearMap := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]; congr 1; ext v
  simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub]; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub e x y⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (map_sub e x y).symm⟩
private lemma rank_vectorSpan_stdIco_image (s : Set IcoVertex) :
    Module.rank ℝ (vectorSpan ℝ (stdIco '' s)) = Module.rank ℝ (vectorSpan ℝ (goldenIco '' s)) := by
  have himg : goldenToStdEquiv '' (goldenIco '' s) = stdIco '' s := by
    rw [← Set.image_comp]; ext x; simp
  rw [← himg, vectorSpan_linearEquiv_image,
    ((vectorSpan ℝ (goldenIco '' s)).equivMapOfInjective _ goldenToStdEquiv.injective).rank_eq]
private def zphiCross3 (a b c : IcoVertex) : Fin 3 → ZPhi :=
  let u := fun i ↦ zphiSub (goldenZPhi b i) (goldenZPhi a i)
  let v := fun i ↦ zphiSub (goldenZPhi c i) (goldenZPhi a i)
  ![zphiSub (zphiMul (u 1) (v 2)) (zphiMul (u 2) (v 1)),
    zphiSub (zphiMul (u 2) (v 0)) (zphiMul (u 0) (v 2)),
    zphiSub (zphiMul (u 0) (v 1)) (zphiMul (u 1) (v 0))]
private lemma evalZPhi_zphiCross3_zero (a b c : IcoVertex) :
    evalZPhi (zphiCross3 a b c 0) = (goldenIco b 1 - goldenIco a 1) *
      (goldenIco c 2 - goldenIco a 2) - (goldenIco b 2 - goldenIco a 2) *
      (goldenIco c 1 - goldenIco a 1) := by
  simp [zphiCross3, evalZPhi_sub, evalZPhi_mul, evalZPhi_goldenZPhi]
private lemma evalZPhi_zphiCross3_one (a b c : IcoVertex) :
    evalZPhi (zphiCross3 a b c 1) = (goldenIco b 2 - goldenIco a 2) *
      (goldenIco c 0 - goldenIco a 0) - (goldenIco b 0 - goldenIco a 0) *
      (goldenIco c 2 - goldenIco a 2) := by
  simp [zphiCross3, evalZPhi_sub, evalZPhi_mul, evalZPhi_goldenZPhi]
private lemma evalZPhi_zphiCross3_two (a b c : IcoVertex) :
    evalZPhi (zphiCross3 a b c 2) = (goldenIco b 0 - goldenIco a 0) *
      (goldenIco c 1 - goldenIco a 1) - (goldenIco b 1 - goldenIco a 1) *
      (goldenIco c 0 - goldenIco a 0) := by
  simp [zphiCross3, evalZPhi_sub, evalZPhi_mul, evalZPhi_goldenZPhi]
private lemma zphiCross3_ne_zero_bool :
    ∀ a b c : IcoVertex, ((a == b) || (a == c) || (b == c) || (zphiCross3 a b c 0 != (0, 0)) ||
      (zphiCross3 a b c 1 != (0, 0)) || (zphiCross3 a b c 2 != (0, 0))) = true := by
  intro a; cases a <;> decide
private lemma not_collinear_stdIco_triple {a b c : IcoVertex}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({stdIco a, stdIco b, stdIco c} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have himg : ({stdIco a, stdIco b, stdIco c} : Set _) = stdIco '' {a, b, c} := by ext x; simp
  have himg' : goldenIco '' ({a, b, c} : Set _) = {goldenIco a, goldenIco b, goldenIco c} := by
    ext x; simp
  rw [himg, collinear_iff_rank_le_one, rank_vectorSpan_stdIco_image, ← collinear_iff_rank_le_one,
    himg']; intro hcol
  rcases (collinear_iff_of_mem (Set.mem_insert (goldenIco a) _)).mp hcol with ⟨v, hv⟩
  obtain ⟨rb, hrb⟩ := hv (goldenIco b) (by simp); obtain ⟨rc, hrc⟩ := hv (goldenIco c) (by simp)
  have hb (i : Fin 3) : goldenIco b i - goldenIco a i = rb * v i := by
    rw [hrb, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hc (i : Fin 3) : goldenIco c i - goldenIco a i = rc * v i := by
    rw [hrc, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hz0 : zphiCross3 a b c 0 = (0, 0) := evalZPhi_eq_zero_iff.mp
    (by rw [evalZPhi_zphiCross3_zero, hb, hb, hc, hc]; ring)
  have hz1 : zphiCross3 a b c 1 = (0, 0) := evalZPhi_eq_zero_iff.mp
    (by rw [evalZPhi_zphiCross3_one, hb, hb, hc, hc]; ring)
  have hz2 : zphiCross3 a b c 2 = (0, 0) := evalZPhi_eq_zero_iff.mp
    (by rw [evalZPhi_zphiCross3_two, hb, hb, hc, hc]; ring)
  have hbool := zphiCross3_ne_zero_bool a b c; simp [hab, hac, hbc, hz0, hz1, hz2] at hbool
private def det3 (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u₁ 0 * (u₂ 1 * u₃ 2 - u₂ 2 * u₃ 1) - u₁ 1 * (u₂ 0 * u₃ 2 - u₂ 2 * u₃ 0) +
    u₁ 2 * (u₂ 0 * u₃ 1 - u₂ 1 * u₃ 0)
private def zphiDet4 (a b c d : IcoVertex) : ZPhi :=
  let u := fun i ↦ zphiSub (goldenZPhi b i) (goldenZPhi a i)
  let cr := zphiCross3 a c d
  zphiAdd (zphiAdd (zphiMul (u 0) (cr 0)) (zphiMul (u 1) (cr 1))) (zphiMul (u 2) (cr 2))
private lemma evalZPhi_zphiDet4 (a b c d : IcoVertex) :
    evalZPhi (zphiDet4 a b c d) =
      det3 (goldenIco b - goldenIco a) (goldenIco c - goldenIco a) (goldenIco d - goldenIco a) := by
  simp only [zphiDet4, det3, evalZPhi_add, evalZPhi_mul, evalZPhi_sub, evalZPhi_zphiCross3_zero,
    evalZPhi_zphiCross3_one, evalZPhi_zphiCross3_two, evalZPhi_goldenZPhi, PiLp.sub_apply]; ring
private lemma det3_eq_zero_of_coplanar_quadruple {x y z w : EuclideanSpace ℝ (Fin 3)}
    (hcop : Coplanar ℝ ({x, y, z, w} : Set (EuclideanSpace ℝ (Fin 3)))) :
    det3 (y - x) (z - x) (w - x) = 0 := by
  by_contra hd; set u₁ := y - x; set u₂ := z - x; set u₃ := w - x
  have hli : LinearIndependent ℝ ![u₁, u₂, u₃] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
    have hi (j : Fin 3) : g 0 * u₁ j + g 1 * u₂ j + g 2 * u₃ j = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) hg
    have h0 := hi 0; have h1 := hi 1; have h2 := hi 2
    have hg0 : g 0 = 0 := (mul_eq_zero.mp (show g 0 * det3 u₁ u₂ u₃ = 0 by
      dsimp only [det3]; linear_combination (u₂ 1 * u₃ 2 - u₂ 2 * u₃ 1) * h0 -
        (u₂ 0 * u₃ 2 - u₂ 2 * u₃ 0) * h1 + (u₂ 0 * u₃ 1 - u₂ 1 * u₃ 0) * h2)).resolve_right hd
    have hg1 : g 1 = 0 := (mul_eq_zero.mp (show g 1 * det3 u₁ u₂ u₃ = 0 by
      dsimp only [det3]; linear_combination -(u₁ 1 * u₃ 2 - u₁ 2 * u₃ 1) * h0 +
        (u₁ 0 * u₃ 2 - u₁ 2 * u₃ 0) * h1 - (u₁ 0 * u₃ 1 - u₁ 1 * u₃ 0) * h2)).resolve_right hd
    have hg2 : g 2 = 0 := (mul_eq_zero.mp (show g 2 * det3 u₁ u₂ u₃ = 0 by
      dsimp only [det3]; linear_combination (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) * h0 -
        (u₁ 0 * u₂ 2 - u₁ 2 * u₂ 0) * h1 + (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * h2)).resolve_right hd
    intro i; fin_cases i <;> assumption
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range ![u₁, u₂, u₃])) = 3 := by
    simpa using finrank_span_eq_card hli
  have hsub : Submodule.span ℝ (Set.range ![u₁, u₂, u₃]) ≤ vectorSpan ℝ {x, y, z, w} := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;>
      exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
  have := hcop.finiteDimensional_vectorSpan
  have hle := Submodule.finrank_mono hsub; have hle2 := hcop.finrank_le_two; omega
private def antipodalPair : Fin 15 → IcoVertex × IcoVertex
  | 0 => (.o0, .o1) | 1 => (.o0, .o2) | 2 => (.o0, .o3) | 3 => (.o0, .o4) | 4 => (.o0, .o5)
  | 5 => (.o1, .o2) | 6 => (.o1, .o3) | 7 => (.o1, .o4) | 8 => (.o1, .o5) | 9 => (.o2, .o3)
  | 10 => (.o2, .o4) | 11 => (.o2, .o5) | 12 => (.o3, .o4) | 13 => (.o3, .o5) | 14 => (.o4, .o5)
private def memPlaneBool (p : Fin 27) (v : IcoVertex) : Bool :=
  if h : p.1 < 12 then
    let k : Fin 12 := ⟨p.1, h⟩
    pentagonTuple k 0 == v || pentagonTuple k 1 == v || pentagonTuple k 2 == v ||
      pentagonTuple k 3 == v || pentagonTuple k 4 == v
  else
    let uv := antipodalPair ⟨p.1 - 12, by omega⟩
    uv.1 == v || uv.1.antipode == v || uv.2 == v || uv.2.antipode == v
private def isCoplanarQuadBool (a b c d : IcoVertex) : Bool :=
  (List.finRange 27).any fun p ↦
    memPlaneBool p a && memPlaneBool p b && memPlaneBool p c && memPlaneBool p d
private inductive SymGen | rot | f1 | anti deriving DecidableEq
private def symPerm : SymGen → IcoVertex → IcoVertex
  | .rot => fun
    | .o0 => .o3 | .o1 => .o4 | .o2 => .o0 | .o3 => .o2 | .o4 => .u5 | .o5 => .u1
    | .u0 => .u3 | .u1 => .u4 | .u2 => .u0 | .u3 => .u2 | .u4 => .o5 | .u5 => .o1
  | .f1 => fun
    | .o0 => .o1 | .o1 => .o0 | .o2 => .o2 | .o3 => .u4 | .o4 => .u3 | .o5 => .o5
    | .u0 => .u1 | .u1 => .u0 | .u2 => .u2 | .u3 => .o4 | .u4 => .o3 | .u5 => .u5
  | .anti => IcoVertex.antipode
private def symPlane27 : SymGen → Fin 27 → Fin 27
  | .rot => ![3, 4, 0, 2, 7, 8, 5, 1, 6, 11, 9, 10, 24, 14, 21, 25, 18, 15, 22, 26, 19, 13, 16,
              12, 23, 17, 20]
  | .f1 => ![1, 0, 2, 6, 10, 5, 3, 7, 11, 9, 4, 8, 12, 17, 19, 18, 20, 13, 15, 14, 16, 22, 21,
             23, 24, 26, 25]
  | .anti => ![11, 8, 9, 10, 6, 7, 4, 5, 1, 2, 3, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
               23, 24, 25, 26]
private lemma zphiDet4_symPerm_eq_zero_iff (s : SymGen) (a b c d : IcoVertex) :
    zphiDet4 (symPerm s a) (symPerm s b) (symPerm s c) (symPerm s d) = (0, 0) ↔
      zphiDet4 a b c d = (0, 0) := by
  rw [← evalZPhi_eq_zero_iff, ← evalZPhi_eq_zero_iff, evalZPhi_zphiDet4, evalZPhi_zphiDet4]
  simp only [det3, PiLp.sub_apply]; cases s with
  | rot =>
    have hc (v : IcoVertex) : goldenIco (symPerm .rot v) 0 = goldenIco v 1 ∧
        goldenIco (symPerm .rot v) 1 = goldenIco v 2 ∧
        goldenIco (symPerm .rot v) 2 = goldenIco v 0 := by cases v <;> simp [goldenIco, symPerm]
    simp only [(hc _).1, (hc _).2.1, (hc _).2.2]; constructor <;> (intro h; linear_combination h)
  | f1 =>
    have hc (v : IcoVertex) : goldenIco (symPerm .f1 v) 0 = goldenIco v 0 ∧
        goldenIco (symPerm .f1 v) 1 = -goldenIco v 1 ∧
        goldenIco (symPerm .f1 v) 2 = goldenIco v 2 := by cases v <;> simp [goldenIco, symPerm]
    simp only [(hc _).1, (hc _).2.1, (hc _).2.2]; constructor <;> (intro h; linear_combination -h)
  | anti =>
    simp only [symPerm, goldenIco_antipode, PiLp.neg_apply]
    constructor <;> (intro h; linear_combination -h)
private lemma isCoplanarQuadBool_symPerm (s : SymGen) (a b c d : IcoVertex) :
    isCoplanarQuadBool (symPerm s a) (symPerm s b) (symPerm s c) (symPerm s d) =
      isCoplanarQuadBool a b c d := by
  have hmem : ∀ (v : IcoVertex) (p : Fin 27),
      memPlaneBool (symPlane27 s p) (symPerm s v) = memPlaneBool p v := by
    cases s <;> (intro v; cases v <;> decide)
  have hsurj : Function.Surjective (symPlane27 s) := by cases s <;> (intro q; revert q; decide)
  apply Bool.eq_iff_iff.mpr
  simp only [isCoplanarQuadBool, List.any_eq_true, List.mem_finRange, true_and]
  exact ⟨fun ⟨q, hq⟩ ↦ let ⟨p, hp⟩ := hsurj q; ⟨p, by subst hp; rwa [hmem, hmem, hmem, hmem] at hq⟩,
    fun ⟨p, hp⟩ ↦ ⟨symPlane27 s p, by rwa [hmem, hmem, hmem, hmem]⟩⟩
private def applySeq : List SymGen → IcoVertex → IcoVertex
  | [], v => v | g :: gs, v => applySeq gs (symPerm g v)
private def seqToO0 : IcoVertex → List SymGen
  | .o0 => [] | .o1 => [.f1] | .o2 => [.rot] | .o3 => [.rot, .rot]
  | .o4 => [.rot, .rot, .f1] | .o5 => [.rot, .anti, .f1]
  | .u0 => [.anti] | .u1 => [.anti, .f1] | .u2 => [.anti, .rot]
  | .u3 => [.anti, .rot, .rot] | .u4 => [.anti, .rot, .rot, .f1]
  | .u5 => [.anti, .rot, .anti, .f1]
private lemma applySeq_seqToO0 (u : IcoVertex) : applySeq (seqToO0 u) u = .o0 := by cases u <;> rfl
private lemma zphiDet4_o0_bool (b₀ : IcoVertex) :
    ∀ c₀ d₀ : IcoVertex, ((IcoVertex.o0 == b₀) || (IcoVertex.o0 == c₀) || (IcoVertex.o0 == d₀) ||
      (b₀ == c₀) || (b₀ == d₀) || (c₀ == d₀) || isCoplanarQuadBool .o0 b₀ c₀ d₀ ||
      (zphiDet4 .o0 b₀ c₀ d₀ != (0, 0))) = true := by cases b₀ <;> decide
private lemma zphiDet4_ne_zero_of_isCoplanarQuadBool_eq_false {a b c d : IcoVertex}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnot : isCoplanarQuadBool a b c d = false) : zphiDet4 a b c d ≠ (0, 0) := by
  have hinj_g : ∀ g : SymGen, Function.Injective (symPerm g) := by
    intro g; cases g <;> (intro u v h; revert u v h; decide)
  have hseq : ∀ (L : List SymGen) (x y z w : IcoVertex), Function.Injective (applySeq L) ∧
      isCoplanarQuadBool (applySeq L x) (applySeq L y) (applySeq L z) (applySeq L w) =
        isCoplanarQuadBool x y z w ∧
      (zphiDet4 (applySeq L x) (applySeq L y) (applySeq L z) (applySeq L w) = (0, 0) ↔
        zphiDet4 x y z w = (0, 0)) := by
    intro L; induction L with
    | nil => exact fun _ _ _ _ ↦ ⟨Function.injective_id, rfl, Iff.rfl⟩
    | cons g gs ih =>
      intro x y z w
      obtain ⟨hi, hq, hd⟩ := ih (symPerm g x) (symPerm g y) (symPerm g z) (symPerm g w)
      exact ⟨hi.comp (hinj_g g), hq.trans (isCoplanarQuadBool_symPerm g x y z w),
        hd.trans (zphiDet4_symPerm_eq_zero_iff g x y z w)⟩
  let L := seqToO0 a; have ha0 : applySeq L a = .o0 := applySeq_seqToO0 a
  obtain ⟨hL_inj, hL_q, hL_d⟩ := hseq L a b c d; intro hz0
  have hb := zphiDet4_o0_bool (applySeq L b) (applySeq L c) (applySeq L d)
  have hab0 : .o0 ≠ applySeq L b := ha0 ▸ hL_inj.ne hab
  have hac0 : .o0 ≠ applySeq L c := ha0 ▸ hL_inj.ne hac
  have had0 : .o0 ≠ applySeq L d := ha0 ▸ hL_inj.ne had
  have hq0 : isCoplanarQuadBool .o0 (applySeq L b) (applySeq L c) (applySeq L d) = false :=
    ha0 ▸ hL_q.trans hnot
  have hd0 : zphiDet4 .o0 (applySeq L b) (applySeq L c) (applySeq L d) = (0, 0) :=
    ha0 ▸ hL_d.mpr hz0
  rw [beq_eq_false_iff_ne.mpr hab0, beq_eq_false_iff_ne.mpr hac0, beq_eq_false_iff_ne.mpr had0,
    beq_eq_false_iff_ne.mpr (hL_inj.ne hbc), beq_eq_false_iff_ne.mpr (hL_inj.ne hbd),
    beq_eq_false_iff_ne.mpr (hL_inj.ne hcd), hq0, bne_eq_false_iff_eq.mpr hd0] at hb
  exact Bool.false_ne_true hb
private lemma exists_plane_of_coplanar_stdIco {a b c d : IcoVertex}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcop : Coplanar ℝ ({stdIco a, stdIco b, stdIco c, stdIco d} : Set _)) :
    ∃ p : Fin 27, memPlaneBool p a = true ∧ memPlaneBool p b = true ∧
      memPlaneBool p c = true ∧ memPlaneBool p d = true := by
  have hbool : isCoplanarQuadBool a b c d = true := by
    by_contra hne; have hf : isCoplanarQuadBool a b c d = false := Bool.eq_false_iff.mpr hne
    have himg : ({stdIco a, stdIco b, stdIco c, stdIco d} : Set _) = stdIco '' {a, b, c, d} := by
      ext x; simp
    have himg' : goldenIco '' ({a, b, c, d} : Set _) =
        {goldenIco a, goldenIco b, goldenIco c, goldenIco d} := by ext x; simp
    rw [himg, Coplanar, rank_vectorSpan_stdIco_image, ← Coplanar, himg'] at hcop
    have hz0 : zphiDet4 a b c d = (0, 0) := evalZPhi_eq_zero_iff.mp
      ((evalZPhi_zphiDet4 a b c d).trans (det3_eq_zero_of_coplanar_quadruple hcop))
    exact zphiDet4_ne_zero_of_isCoplanarQuadBool_eq_false hab hac had hbc hbd hcd hf hz0
  simpa [isCoplanarQuadBool, List.any_eq_true, Bool.and_eq_true, and_assoc] using hbool
private lemma coplanar_stdIco_antipodal (u v : IcoVertex) :
    Coplanar ℝ ({stdIco u, stdIco u.antipode, stdIco v, stdIco v.antipode} : Set _) := by
  have hle : vectorSpan ℝ ({stdIco u, stdIco u.antipode, stdIco v, stdIco v.antipode} : Set _) ≤
      vectorSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 3)), stdIco u, stdIco v} : Set _) := by
    have hu : stdIco u ∈ vectorSpan ℝ ({0, stdIco u, stdIco v} : Set _) := by
      simpa using vsub_mem_vectorSpan ℝ (p₁ := stdIco u) (p₂ := 0) (by simp) (by simp)
    have hv : stdIco v ∈ vectorSpan ℝ ({0, stdIco u, stdIco v} : Set _) := by
      simpa using vsub_mem_vectorSpan ℝ (p₁ := stdIco v) (p₂ := 0) (by simp) (by simp)
    have hmem : ∀ x ∈ ({stdIco u, stdIco u.antipode, stdIco v, stdIco v.antipode} : Set _),
        x ∈ vectorSpan ℝ ({0, stdIco u, stdIco v} : Set _) := by
      rintro x (rfl | rfl | rfl | rfl)
      exacts [hu, (stdIco_antipode u).symm ▸ Submodule.neg_mem _ hu, hv,
        (stdIco_antipode v).symm ▸ Submodule.neg_mem _ hv]
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩; exact Submodule.sub_mem _ (hmem x hx) (hmem y hy)
  exact (Submodule.rank_mono hle).trans (coplanar_triple ℝ 0 (stdIco u) (stdIco v))
private lemma coplanar_stdIco_plane (p : Fin 27) :
    Coplanar ℝ (stdIco '' {v | memPlaneBool p v = true}) := by
  by_cases hp : p.1 < 12
  · let k : Fin 12 := ⟨p.1, hp⟩
    refine ((isCoplanarRealization_iff stdIco).mp isCoplanarRealization_stdIco k).subset ?_
    rintro _ ⟨v, hv, rfl⟩; change memPlaneBool p v = true at hv
    simp only [memPlaneBool, hp, dite_true, Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with (((rfl | rfl) | rfl) | rfl) | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  · let uv := antipodalPair ⟨p.1 - 12, by omega⟩
    refine (coplanar_stdIco_antipodal uv.1 uv.2).subset ?_
    rintro _ ⟨v, hv, rfl⟩; change memPlaneBool p v = true at hv
    simp only [memPlaneBool, hp, dite_false, Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with ((rfl | rfl) | rfl) | rfl <;> simp [uv]

/-! ### 4. Matroid Non-Degeneracy (`ND`) and Canonical Realizations -/

/-- Matroid non-degeneracy (`Kepler.tex:261`): every non-coplanar and non-collinear subset of
`stdIco` remains non-coplanar and non-collinear under `p`. -/
def IsMatroidRealization (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ s : Set IcoVertex, ¬ Coplanar ℝ (stdIco '' s) → ¬ Coplanar ℝ (p '' s)) ∧
    (∀ s : Set IcoVertex, ¬ Collinear ℝ (stdIco '' s) → ¬ Collinear ℝ (p '' s))
theorem isMatroidRealization_iff (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) :
    IsMatroidRealization p ↔
      (∀ s : Set IcoVertex, ¬ Coplanar ℝ (stdIco '' s) → ¬ Coplanar ℝ (p '' s)) ∧
        (∀ s : Set IcoVertex, ¬ Collinear ℝ (stdIco '' s) → ¬ Collinear ℝ (p '' s)) := by rfl
private def validNonCoplQuadBool (a b c d : IcoVertex) : Bool :=
  a != b && a != c && a != d && b != c && b != d && c != d && !isCoplanarQuadBool a b c d

/-- In any coplanar realization `p` of `D`, `IsMatroidRealization p` implies `IsNondegenerate p`
(`Kepler.tex:261-263`). -/
theorem IsMatroidRealization.isNondegenerate {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hm : IsMatroidRealization p) (hc : IsCoplanarRealization p) : IsNondegenerate p := by
  have hA_copl : Coplanar ℝ (p '' Set.range IcoVertex.overRing) :=
    ((isCoplanarRealization_iff p).mp hc 0).subset
      (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by fin_cases k <;> rfl⟩)
  have hB_copl : Coplanar ℝ (p '' Set.range IcoVertex.underRing) :=
    ((isCoplanarRealization_iff p).mp hc 11).subset
      (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨4 - k, by fin_cases k <;> rfl⟩)
  have hquad_nc {a b c d : IcoVertex} (hv : validNonCoplQuadBool a b c d = true) :
      ¬ Coplanar ℝ ({stdIco a, stdIco b, stdIco c, stdIco d} : Set _) := by
    simp only [validNonCoplQuadBool, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hf⟩; intro hc4
    obtain ⟨pl, hp1, hp2, hp3, hp4⟩ := exists_plane_of_coplanar_stdIco h1 h2 h3 h4 h5 h6 hc4
    have ht : isCoplanarQuadBool a b c d = true := by
      simp only [isCoplanarQuadBool, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true]; exact ⟨pl, ⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩
    exact Bool.false_ne_true (hf.symm.trans ht)
  have hnot_mem (v : IcoVertex) (ring : Fin 5 → IcoVertex)
      (hring : Coplanar ℝ (p '' Set.range ring))
      (hnc : ¬ Coplanar ℝ ({stdIco v, stdIco (ring 0), stdIco (ring 1), stdIco (ring 2)} : Set _)) :
      p v ∉ affineSpan ℝ (p '' Set.range ring) := by
    intro hmem
    have hcopl_ins : Coplanar ℝ (p '' insert v (Set.range ring)) := by
      rw [Set.image_insert_eq, coplanar_insert_iff_of_mem_affineSpan hmem]; exact hring
    refine hm.1 (insert v (Set.range ring)) (fun hc_std ↦ hnc (hc_std.subset ?_)) hcopl_ins
    rintro x (rfl | rfl | rfl | rfl)
    exacts [⟨v, Set.mem_insert _ _, rfl⟩, ⟨ring 0, Set.mem_insert_of_mem _ ⟨0, rfl⟩, rfl⟩,
      ⟨ring 1, Set.mem_insert_of_mem _ ⟨1, rfl⟩, rfl⟩,
      ⟨ring 2, Set.mem_insert_of_mem _ ⟨2, rfl⟩, rfl⟩]
  refine { planes_ne := ?_, o0_notMem_over := hnot_mem .o0 IcoVertex.overRing hA_copl (hquad_nc rfl)
           o0_notMem_under := hnot_mem .o0 IcoVertex.underRing hB_copl (hquad_nc rfl)
           u0_notMem_over := hnot_mem .u0 IcoVertex.overRing hA_copl (hquad_nc rfl)
           u0_notMem_under := hnot_mem .u0 IcoVertex.underRing hB_copl (hquad_nc rfl)
           not_collinear_triple := fun a b c hab hac hbc ↦ by
             have himg_p : ({p a, p b, p c} : Set _) = p '' {a, b, c} := by ext x; simp
             have himg_s : ({stdIco a, stdIco b, stdIco c} : Set _) = stdIco '' {a, b, c} := by
               ext x; simp
             rw [himg_p]; exact hm.2 {a, b, c} (himg_s ▸ not_collinear_stdIco_triple hab hac hbc) }
  intro heq; let S : Set IcoVertex := Set.range IcoVertex.overRing ∪ Set.range IcoVertex.underRing
  have hS_sub : p '' S ⊆ affineSpan ℝ (p '' Set.range IcoVertex.overRing) := by
    rintro _ ⟨v, hv | hv, rfl⟩
    · exact subset_affineSpan ℝ _ ⟨v, hv, rfl⟩
    · rw [heq]; exact subset_affineSpan ℝ _ ⟨v, hv, rfl⟩
  have hS_copl : Coplanar ℝ (p '' S) := by
    have hdir : vectorSpan ℝ (p '' S) ≤ vectorSpan ℝ (p '' Set.range IcoVertex.overRing) := by
      rw [← direction_affineSpan, ← direction_affineSpan]
      exact AffineSubspace.direction_le (affineSpan_le.mpr hS_sub)
    exact (Submodule.rank_mono hdir).trans hA_copl
  refine hm.1 S (fun hc_std ↦ hquad_nc (a := .o1) (b := .o2) (c := .o3) (d := .u1) rfl
    (hc_std.subset ?_)) hS_copl
  rintro x (rfl | rfl | rfl | rfl)
  exacts [⟨.o1, Or.inl ⟨0, rfl⟩, rfl⟩, ⟨.o2, Or.inl ⟨1, rfl⟩, rfl⟩,
    ⟨.o3, Or.inl ⟨2, rfl⟩, rfl⟩, ⟨.u1, Or.inr ⟨0, rfl⟩, rfl⟩]

/-- The canonical regular icosahedron `stdIco` tautologically satisfies `IsMatroidRealization`. -/
theorem isMatroidRealization_stdIco : IsMatroidRealization stdIco := by
  rw [isMatroidRealization_iff]; exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩

/-- The canonical regular icosahedron `stdIco` satisfies all non-degeneracy conditions `ND`. -/
theorem isNondegenerate_stdIco : IsNondegenerate stdIco :=
  isMatroidRealization_stdIco.isNondegenerate isCoplanarRealization_stdIco

private def transPlane27 : Fin 27 → Fin 27 :=
  ![11, 1, 3, 5, 2, 4, 9, 6, 8, 10, 7, 0, 12, 14, 16, 13, 15, 18, 20, 17, 19, 25, 21, 24,
    23, 26, 22]
private lemma plane_eq_of_three_common {p q : Fin 27} {a b c : IcoVertex}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : memPlaneBool p a = true) (hb : memPlaneBool p b = true) (hc : memPlaneBool p c = true)
    (qa : memPlaneBool q a = true) (qb : memPlaneBool q b = true) (qc : memPlaneBool q c = true) :
    p = q := by
  have hdec : ∀ p₀ q₀ : Fin 27, 3 ≤ (Finset.univ.filter fun v : IcoVertex ↦
      memPlaneBool p₀ v && memPlaneBool q₀ v).card → p₀ = q₀ := by intro p₀; fin_cases p₀ <;> decide
  refine hdec p q ?_
  have hsub : ({a, b, c} : Finset IcoVertex) ⊆
      Finset.univ.filter fun v ↦ memPlaneBool p v && memPlaneBool q v := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    rcases hv with rfl | rfl | rfl; exacts [⟨ha, qa⟩, ⟨hb, qb⟩, ⟨hc, qc⟩]
  have hcard : ({a, b, c} : Finset IcoVertex).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

/-- The permuted realization `stellatedIco` (`G*`) satisfies `IsMatroidRealization`. -/
theorem isMatroidRealization_stellatedIco : IsMatroidRealization stellatedIco := by
  have hti := IcoVertex.transEquiv.injective
  have htr : ∀ (pl : Fin 27) (v : IcoVertex), memPlaneBool pl v.trans = true →
      memPlaneBool (transPlane27 (transPlane27 (transPlane27 pl))) v = true := by
    intro pl; fin_cases pl <;> decide
  rw [isMatroidRealization_iff]; refine ⟨fun s hnc hc ↦ ?_, fun s hnc hc ↦ ?_⟩
  · have hsub3 {a b c : IcoVertex} (hs : ∀ x ∈ s, a = x ∨ b = x ∨ c = x) : False :=
      hnc ((coplanar_triple ℝ (stdIco a) (stdIco b) (stdIco c)).subset (by
        rintro _ ⟨x, hx, rfl⟩
        exact (hs x hx).imp (fun h ↦ congrArg stdIco h.symm)
          (Or.imp (fun h ↦ congrArg stdIco h.symm) fun h ↦ congrArg stdIco h.symm)))
    by_cases h1 : ∃ a, a ∈ s
    · obtain ⟨a, ha⟩ := h1
      by_cases h2 : ∃ b, b ∈ s ∧ a ≠ b
      · obtain ⟨b, hb, hab⟩ := h2
        by_cases h3 : ∃ c, c ∈ s ∧ a ≠ c ∧ b ≠ c
        · obtain ⟨c, hc_mem, hac, hbc⟩ := h3
          by_cases h4 : ∃ d, d ∈ s ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d
          · obtain ⟨d, hd, had, hbd, hcd⟩ := h4
            obtain ⟨p, hpa, hpb, hpc, _⟩ := exists_plane_of_coplanar_stdIco
              (hti.ne hab) (hti.ne hac) (hti.ne had) (hti.ne hbc) (hti.ne hbd) (hti.ne hcd)
              (hc.subset (by rintro _ (rfl | rfl | rfl | rfl); exacts
                [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc_mem, rfl⟩, ⟨d, hd, rfl⟩]))
            refine hnc ((coplanar_stdIco_plane
              (transPlane27 (transPlane27 (transPlane27 p)))).subset ?_)
            rintro _ ⟨x, hx, rfl⟩; refine ⟨x, htr p x ?_, rfl⟩
            by_cases hxa : x = a; · exact hxa ▸ hpa
            by_cases hxb : x = b; · exact hxb ▸ hpb
            by_cases hxc : x = c; · exact hxc ▸ hpc
            obtain ⟨q, qa, qb, qc, qx⟩ := exists_plane_of_coplanar_stdIco
              (hti.ne hab) (hti.ne hac) (hti.ne (Ne.symm hxa)) (hti.ne hbc)
              (hti.ne (Ne.symm hxb)) (hti.ne (Ne.symm hxc))
              (hc.subset (by rintro _ (rfl | rfl | rfl | rfl); exacts
                [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc_mem, rfl⟩, ⟨x, hx, rfl⟩]))
            exact plane_eq_of_three_common (hti.ne hab) (hti.ne hac) (hti.ne hbc)
              hpa hpb hpc qa qb qc ▸ qx
          · refine hsub3 (a := a) (b := b) (c := c) fun x hx ↦ ?_
            by_cases hax : a = x; · exact Or.inl hax
            by_cases hbx : b = x; · exact Or.inr (Or.inl hbx)
            exact Or.inr (Or.inr (by_contra fun hcx ↦ h4 ⟨x, hx, hax, hbx, hcx⟩))
        · refine hsub3 (a := a) (b := b) (c := b) fun x hx ↦ ?_
          by_cases hax : a = x; · exact Or.inl hax
          exact Or.inr (Or.inl (by_contra fun hbx ↦ h3 ⟨x, hx, hax, hbx⟩))
      · exact hsub3 (a := a) (b := a) (c := a) fun x hx ↦
          Or.inl (by_contra fun hax ↦ h2 ⟨x, hx, hax⟩)
    · exact hsub3 (a := .o0) (b := .o0) (c := .o0) fun x hx ↦ False.elim (h1 ⟨x, hx⟩)
  · have hsub2 {a b : IcoVertex} (hs : ∀ x ∈ s, a = x ∨ b = x) : False :=
      hnc ((collinear_pair ℝ (stdIco a) (stdIco b)).subset (by
        rintro _ ⟨x, hx, rfl⟩
        exact (hs x hx).imp (fun h ↦ congrArg stdIco h.symm) fun h ↦ congrArg stdIco h.symm))
    by_cases h1 : ∃ a, a ∈ s
    · obtain ⟨a, ha⟩ := h1
      by_cases h2 : ∃ b, b ∈ s ∧ a ≠ b
      · obtain ⟨b, hb, hab⟩ := h2
        by_cases h3 : ∃ c, c ∈ s ∧ a ≠ c ∧ b ≠ c
        · obtain ⟨c, hc_mem, hac, hbc⟩ := h3
          refine not_collinear_stdIco_triple (hti.ne hab) (hti.ne hac) (hti.ne hbc) (hc.subset ?_)
          rintro _ (rfl | rfl | rfl); exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc_mem, rfl⟩]
        · refine hsub2 (a := a) (b := b) fun x hx ↦ ?_; by_cases hax : a = x; · exact Or.inl hax
          exact Or.inr (by_contra fun hbx ↦ h3 ⟨x, hx, hax, hbx⟩)
      · exact hsub2 (a := a) (b := a) fun x hx ↦ Or.inl (by_contra fun hax ↦ h2 ⟨x, hx, hax⟩)
    · exact hsub2 (a := .o0) (b := .o0) fun x hx ↦ False.elim (h1 ⟨x, hx⟩)

/-- The permuted realization `stellatedIco` (`G*`) satisfies all non-degeneracy conditions `ND`. -/
theorem isNondegenerate_stellatedIco : IsNondegenerate stellatedIco :=
  isMatroidRealization_stellatedIco.isNondegenerate isCoplanarRealization_stellatedIco

/-- Literal Tuple 9 (`Kepler.tex:214`) is not coplanar in `stdIco`. -/
theorem not_coplanar_stdIco_literalTuple9 :
    ¬ Coplanar ℝ (Set.range (stdIco ∘ pentagonTupleLiteral 8)) := fun h8 ↦
  not_isNondegenerate_of_literalTuple9 stdIco
    ((isCoplanarRealization_iff stdIco).mp isCoplanarRealization_stdIco 0) h8 isNondegenerate_stdIco

end Papers.arxiv_2603_19827
end
