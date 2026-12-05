module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Bencheva, Velichka Milousheva,
   "Timelike meridian surfaces of hyperbolic type in the Minkowski 4-space", arXiv:2605.29037,
   https://arxiv.org/abs/2605.29037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29037.Invariants
public import Papers.arxiv_2605_29037.SecondKindInvariants

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Concrete Curve Curvatures and Surface Witnesses

Computes spherical/hyperbolic curvatures of `constCurvSphereCurve c`, `geodesicSphereCurve`,
`geodesicHypCurve`, and `horocycleHypCurve`, provides reusable surface builders with full
non-`@[expose]` projection lemmas, and constructs explicit non-vacuity and counterexample
witnesses used across Sections 4–9 and `README.md#formalization-notes`.
-/

public section

open Real Set

namespace Papers.arxiv_2605_29037

/-! ### 1. Curvatures of Concrete Spherical and Hyperbolic Curves -/

section CurveCurvatures

theorem kappa_constCurvSphereCurve (c v : ℝ) :
    e31Inner (deriv (deriv (constCurvSphereCurve c)) v)
      (e31Cross (constCurvSphereCurve c v) (deriv (constCurvSphereCurve c) v)) = c := by
  let ω := Real.sqrt (1 + c ^ 2)
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hfun : deriv (constCurvSphereCurve c) =
      fun t ↦ ![Real.sinh (ω * t), 0, Real.cosh (ω * t)] := by
    ext t i
    rw [deriv_constCurvSphereCurve]
  have hd2 : HasDerivAt (deriv (constCurvSphereCurve c))
      ![ω * Real.cosh (ω * v), 0, ω * Real.sinh (ω * v)] v := by
    rw [hfun, hasDerivAt_pi]
    intro i
    fin_cases i
    · have hd := (Real.hasDerivAt_sinh (ω * v)).comp v ((hasDerivAt_id v).const_mul ω)
      exact hd.congr_deriv (by simp [mul_comm])
    · exact hasDerivAt_const v 0
    · have hd := (Real.hasDerivAt_cosh (ω * v)).comp v ((hasDerivAt_id v).const_mul ω)
      exact hd.congr_deriv (by simp [mul_comm])
  rw [hd2.deriv, deriv_constCurvSphereCurve, e31Inner_apply]
  simp only [e31Cross_zero, e31Cross_one, e31Cross_two, constCurvSphereCurve_zero,
    constCurvSphereCurve_one, constCurvSphereCurve_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hch := Real.cosh_sq_sub_sinh_sq (ω * v)
  have hωmul : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hωpos.ne'
  linear_combination c * ω * ω⁻¹ * hch + c * hωmul

theorem kappa_geodesicHypCurve (v : ℝ) :
    e31Inner (deriv (deriv geodesicHypCurve) v)
      (e31Cross (geodesicHypCurve v) (deriv geodesicHypCurve v)) = 0 := by
  have hfun : deriv geodesicHypCurve = fun t ↦ ![Real.cosh t, 0, Real.sinh t] := by
    ext t i; rw [deriv_geodesicHypCurve]
  have hd2 : HasDerivAt (deriv geodesicHypCurve) ![Real.sinh v, 0, Real.cosh v] v := by
    rw [hfun, hasDerivAt_pi]
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cosh v
    · exact hasDerivAt_const v 0
    · exact Real.hasDerivAt_sinh v
  rw [hd2.deriv, deriv_geodesicHypCurve, e31Inner_apply]
  simp only [e31Cross_zero, e31Cross_one, e31Cross_two, geodesicHypCurve_zero,
    geodesicHypCurve_one, geodesicHypCurve_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem kappa_horocycleHypCurve (v : ℝ) :
    e31Inner (deriv (deriv horocycleHypCurve) v)
      (e31Cross (horocycleHypCurve v) (deriv horocycleHypCurve v)) = 1 := by
  have hfun : deriv horocycleHypCurve = fun t ↦ ![1, t, t] := by
    ext t i; rw [deriv_horocycleHypCurve]
  have hd2 : HasDerivAt (deriv horocycleHypCurve) ![0, 1, 1] v := by
    rw [hfun, hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_const v 1
    · exact hasDerivAt_id v
    · exact hasDerivAt_id v
  rw [hd2.deriv, deriv_horocycleHypCurve, e31Inner_apply]
  simp only [e31Cross_zero, e31Cross_one, e31Cross_two, horocycleHypCurve_zero,
    horocycleHypCurve_one, horocycleHypCurve_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

end CurveCurvatures

/-! ### 2. Reusable Meridian Surface Constructors -/

section SurfaceBuilders

/-- Build a `FirstKindMeridianSurface` on `I × univ` with constant spherical curvature `c`. -/
noncomputable def mkFirstKindOfConstSphere (I : Set ℝ) (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) (f g : ℝ → ℝ) (hf : ContDiffOn ℝ ⊤ f I) (hg : ContDiffOn ℝ ⊤ g I)
    (hpos : ∀ u ∈ I, 0 < f u) (hspd : ∀ u ∈ I, deriv f u ^ 2 + deriv g u ^ 2 = 1) (c : ℝ) :
    FirstKindMeridianSurface where
  I := I
  J := Set.univ
  f := f
  g := g
  l := constCurvSphereCurve c
  isOpen_I := hIo
  convex_I := hIc
  nonempty_I := hIn
  isOpen_J := isOpen_univ
  convex_J := convex_univ
  nonempty_J := ⟨0, mem_univ 0⟩
  smooth_f := hf
  smooth_g := hg
  pos_f := hpos
  unitSpeed_meridian := hspd
  smooth_l := (contDiff_constCurvSphereCurve c).contDiffOn
  on_deSitter2 := fun v _ ↦ constCurvSphereCurve_mem_deSitter2 c v
  unitTimelike_l := fun v _ ↦ unitTimelike_constCurvSphereCurve c v

@[simp] theorem mkFirstKindOfConstSphere_I {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 + deriv g u ^ 2 = 1} {c : ℝ} :
    (mkFirstKindOfConstSphere I hIo hIc hIn f g hf hg hpos hspd c).I = I := by rfl

@[simp] theorem mkFirstKindOfConstSphere_J {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 + deriv g u ^ 2 = 1} {c : ℝ} :
    (mkFirstKindOfConstSphere I hIo hIc hIn f g hf hg hpos hspd c).J = Set.univ := by rfl

@[simp] theorem mkFirstKindOfConstSphere_f {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 + deriv g u ^ 2 = 1} {c : ℝ} :
    (mkFirstKindOfConstSphere I hIo hIc hIn f g hf hg hpos hspd c).f = f := by rfl

@[simp] theorem mkFirstKindOfConstSphere_g {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 + deriv g u ^ 2 = 1} {c : ℝ} :
    (mkFirstKindOfConstSphere I hIo hIc hIn f g hf hg hpos hspd c).g = g := by rfl

@[simp] theorem kappa_mkFirstKindOfConstSphere {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 + deriv g u ^ 2 = 1} {c : ℝ}
    (v : ℝ) :
    (mkFirstKindOfConstSphere I hIo hIc hIn f g hf hg hpos hspd c).kappa v = c := by
  let S := mkFirstKindOfConstSphere I hIo hIc hIn f g hf hg hpos hspd c
  have hst : S.sphereTangent = deriv (constCurvSphereCurve c) :=
    funext fun t ↦ S.sphereTangent_def t
  rw [FirstKindMeridianSurface.kappa_def, FirstKindMeridianSurface.sphereNormal_def, hst]
  exact kappa_constCurvSphereCurve c v

/-- Build a `SecondKindMeridianSurface` on `I × univ` with `κ ≡ 0` (`geodesicHypCurve`). -/
noncomputable def mkSecondKindOfGeodesic (I : Set ℝ) (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) (f g : ℝ → ℝ) (hf : ContDiffOn ℝ ⊤ f I) (hg : ContDiffOn ℝ ⊤ g I)
    (hpos : ∀ u ∈ I, 0 < f u) (hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1) :
    SecondKindMeridianSurface where
  I := I
  J := Set.univ
  f := f
  g := g
  l := geodesicHypCurve
  isOpen_I := hIo
  convex_I := hIc
  nonempty_I := hIn
  isOpen_J := isOpen_univ
  convex_J := convex_univ
  nonempty_J := ⟨0, mem_univ 0⟩
  smooth_f := hf
  smooth_g := hg
  pos_f := hpos
  unitSpeed_meridian := hspd
  smooth_l := contDiff_geodesicHypCurve.contDiffOn
  on_hyperbolic2 := fun v _ ↦ geodesicHypCurve_mem_hyperbolic2 v
  unitSpacelike_l := fun v _ ↦ unitSpacelike_geodesicHypCurve v

@[simp] theorem mkSecondKindOfGeodesic_I {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1} :
    (mkSecondKindOfGeodesic I hIo hIc hIn f g hf hg hpos hspd).I = I := by rfl

@[simp] theorem mkSecondKindOfGeodesic_J {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1} :
    (mkSecondKindOfGeodesic I hIo hIc hIn f g hf hg hpos hspd).J = Set.univ := by rfl

@[simp] theorem mkSecondKindOfGeodesic_f {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1} :
    (mkSecondKindOfGeodesic I hIo hIc hIn f g hf hg hpos hspd).f = f := by rfl

@[simp] theorem mkSecondKindOfGeodesic_g {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1} :
    (mkSecondKindOfGeodesic I hIo hIc hIn f g hf hg hpos hspd).g = g := by rfl

@[simp] theorem kappa_mkSecondKindOfGeodesic {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1} (v : ℝ) :
    (mkSecondKindOfGeodesic I hIo hIc hIn f g hf hg hpos hspd).kappa v = 0 := by
  let S := mkSecondKindOfGeodesic I hIo hIc hIn f g hf hg hpos hspd
  have hst : S.sphereTangent = deriv geodesicHypCurve := funext fun t ↦ S.sphereTangent_def t
  rw [SecondKindMeridianSurface.kappa_def, SecondKindMeridianSurface.sphereNormal_def, hst]
  exact kappa_geodesicHypCurve v

/-- Build a `SecondKindMeridianSurface` on `I × univ` with `κ ≡ 1` (`horocycleHypCurve`). -/
noncomputable def mkSecondKindOfHorocycle (I : Set ℝ) (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) (f g : ℝ → ℝ) (hf : ContDiffOn ℝ ⊤ f I) (hg : ContDiffOn ℝ ⊤ g I)
    (hpos : ∀ u ∈ I, 0 < f u) (hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1) :
    SecondKindMeridianSurface where
  I := I
  J := Set.univ
  f := f
  g := g
  l := horocycleHypCurve
  isOpen_I := hIo
  convex_I := hIc
  nonempty_I := hIn
  isOpen_J := isOpen_univ
  convex_J := convex_univ
  nonempty_J := ⟨0, mem_univ 0⟩
  smooth_f := hf
  smooth_g := hg
  pos_f := hpos
  unitSpeed_meridian := hspd
  smooth_l := contDiff_horocycleHypCurve.contDiffOn
  on_hyperbolic2 := fun v _ ↦ horocycleHypCurve_mem_hyperbolic2 v
  unitSpacelike_l := fun v _ ↦ unitSpacelike_horocycleHypCurve v

@[simp] theorem mkSecondKindOfHorocycle_I {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1} :
    (mkSecondKindOfHorocycle I hIo hIc hIn f g hf hg hpos hspd).I = I := by rfl

@[simp] theorem mkSecondKindOfHorocycle_J {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1} :
    (mkSecondKindOfHorocycle I hIo hIc hIn f g hf hg hpos hspd).J = Set.univ := by rfl

@[simp] theorem mkSecondKindOfHorocycle_f {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1} :
    (mkSecondKindOfHorocycle I hIo hIc hIn f g hf hg hpos hspd).f = f := by rfl

@[simp] theorem mkSecondKindOfHorocycle_g {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1} :
    (mkSecondKindOfHorocycle I hIo hIc hIn f g hf hg hpos hspd).g = g := by rfl

@[simp] theorem kappa_mkSecondKindOfHorocycle {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {f g : ℝ → ℝ} {hf : ContDiffOn ℝ ⊤ f I} {hg : ContDiffOn ℝ ⊤ g I}
    {hpos : ∀ u ∈ I, 0 < f u} {hspd : ∀ u ∈ I, deriv f u ^ 2 - deriv g u ^ 2 = 1} (v : ℝ) :
    (mkSecondKindOfHorocycle I hIo hIc hIn f g hf hg hpos hspd).kappa v = 1 := by
  let S := mkSecondKindOfHorocycle I hIo hIc hIn f g hf hg hpos hspd
  have hst : S.sphereTangent = deriv horocycleHypCurve := funext fun t ↦ S.sphereTangent_def t
  rw [SecondKindMeridianSurface.kappa_def, SecondKindMeridianSurface.sphereNormal_def, hst]
  exact kappa_horocycleHypCurve v

/-- Linear meridian first kind surface `f(u) = a u + b`, `g(u) = sg √(1 - a²) u + d`, `κ ≡ c`. -/
noncomputable def firstKindLinearSurface (I : Set ℝ) (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) (a b sg d c : ℝ) (ha : a ^ 2 ≤ 1) (hs : sg ^ 2 = 1)
    (hpos : ∀ u ∈ I, 0 < a * u + b) : FirstKindMeridianSurface :=
  mkFirstKindOfConstSphere I hIo hIc hIn (fun u ↦ a * u + b)
    (fun u ↦ sg * Real.sqrt (1 - a ^ 2) * u + d)
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn hpos (fun u _ ↦ by
      have hdf : deriv (fun s ↦ a * s + b) u = a :=
        (((hasDerivAt_id u).const_mul a).add_const b).deriv.trans (by ring)
      have hdg : deriv (fun s ↦ sg * Real.sqrt (1 - a ^ 2) * s + d) u =
          sg * Real.sqrt (1 - a ^ 2) :=
        (((hasDerivAt_id u).const_mul (sg * Real.sqrt (1 - a ^ 2))).add_const d).deriv.trans
          (by ring)
      rw [hdf, hdg, mul_pow, hs, one_mul, Real.sq_sqrt (by linarith)]
      ring) c

theorem firstKindLinearSurface_I {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d c : ℝ} {ha : a ^ 2 ≤ 1} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} :
    (firstKindLinearSurface I hIo hIc hIn a b sg d c ha hs hpos).I = I := by rfl

theorem firstKindLinearSurface_J {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d c : ℝ} {ha : a ^ 2 ≤ 1} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} :
    (firstKindLinearSurface I hIo hIc hIn a b sg d c ha hs hpos).J = Set.univ := by rfl

theorem firstKindLinearSurface_f {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d c : ℝ} {ha : a ^ 2 ≤ 1} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    (firstKindLinearSurface I hIo hIc hIn a b sg d c ha hs hpos).f u = a * u + b := by rfl

theorem firstKindLinearSurface_g {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d c : ℝ} {ha : a ^ 2 ≤ 1} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    (firstKindLinearSurface I hIo hIc hIn a b sg d c ha hs hpos).g u =
      sg * Real.sqrt (1 - a ^ 2) * u + d := by rfl

theorem firstKindLinearSurface_kappa {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d c : ℝ} {ha : a ^ 2 ≤ 1} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (v : ℝ) :
    (firstKindLinearSurface I hIo hIc hIn a b sg d c ha hs hpos).kappa v = c :=
  kappa_mkFirstKindOfConstSphere v

theorem firstKindLinearSurface_deriv_f {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d c : ℝ} {ha : a ^ 2 ≤ 1} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    deriv (firstKindLinearSurface I hIo hIc hIn a b sg d c ha hs hpos).f u = a := by
  change deriv (fun s ↦ a * s + b) u = a
  exact (((hasDerivAt_id u).const_mul a).add_const b).deriv.trans (by ring)

theorem firstKindLinearSurface_deriv_g {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d c : ℝ} {ha : a ^ 2 ≤ 1} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    deriv (firstKindLinearSurface I hIo hIc hIn a b sg d c ha hs hpos).g u =
      sg * Real.sqrt (1 - a ^ 2) := by
  change deriv (fun s ↦ sg * Real.sqrt (1 - a ^ 2) * s + d) u = sg * Real.sqrt (1 - a ^ 2)
  exact (((hasDerivAt_id u).const_mul (sg * Real.sqrt (1 - a ^ 2))).add_const d).deriv.trans
    (by ring)

theorem firstKindLinearSurface_kappaM {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d c : ℝ} {ha : a ^ 2 ≤ 1} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    (firstKindLinearSurface I hIo hIc hIn a b sg d c ha hs hpos).kappaM u = 0 := by
  rw [FirstKindMeridianSurface.kappaM_def]
  have hdf : deriv (firstKindLinearSurface I hIo hIc hIn a b sg d c ha hs hpos).f =
      fun _ ↦ a := funext firstKindLinearSurface_deriv_f
  have hdg : deriv (firstKindLinearSurface I hIo hIc hIn a b sg d c ha hs hpos).g =
      fun _ ↦ sg * Real.sqrt (1 - a ^ 2) := funext firstKindLinearSurface_deriv_g
  rw [hdf, hdg, deriv_const, deriv_const]
  ring

theorem firstKindLinearSurface_isFlat {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d c : ℝ} {ha : a ^ 2 ≤ 1} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} :
    (firstKindLinearSurface I hIo hIc hIn a b sg d c ha hs hpos).IsFlat :=
  (FirstKindMeridianSurface.isFlat_of_kappaM_eq_zero _ fun u _ ↦
    firstKindLinearSurface_kappaM u).1

/-- Linear meridian second kind surface with `κ ≡ 0` (`geodesicHypCurve`). -/
noncomputable def secondKindLinearGeodesic (I : Set ℝ) (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) (a b sg d : ℝ) (ha : 1 ≤ a ^ 2) (hs : sg ^ 2 = 1)
    (hpos : ∀ u ∈ I, 0 < a * u + b) : SecondKindMeridianSurface :=
  mkSecondKindOfGeodesic I hIo hIc hIn (fun u ↦ a * u + b)
    (fun u ↦ sg * Real.sqrt (a ^ 2 - 1) * u + d)
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn hpos (fun u _ ↦ by
      have hdf : deriv (fun s ↦ a * s + b) u = a :=
        (((hasDerivAt_id u).const_mul a).add_const b).deriv.trans (by ring)
      have hdg : deriv (fun s ↦ sg * Real.sqrt (a ^ 2 - 1) * s + d) u =
          sg * Real.sqrt (a ^ 2 - 1) :=
        (((hasDerivAt_id u).const_mul (sg * Real.sqrt (a ^ 2 - 1))).add_const d).deriv.trans
          (by ring)
      rw [hdf, hdg, mul_pow, hs, one_mul, Real.sq_sqrt (by linarith)]
      ring)

/-- Linear meridian second kind surface with `κ ≡ 1` (`horocycleHypCurve`). -/
noncomputable def secondKindLinearHorocycle (I : Set ℝ) (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) (a b sg d : ℝ) (ha : 1 ≤ a ^ 2) (hs : sg ^ 2 = 1)
    (hpos : ∀ u ∈ I, 0 < a * u + b) : SecondKindMeridianSurface :=
  mkSecondKindOfHorocycle I hIo hIc hIn (fun u ↦ a * u + b)
    (fun u ↦ sg * Real.sqrt (a ^ 2 - 1) * u + d)
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn hpos (fun u _ ↦ by
      have hdf : deriv (fun s ↦ a * s + b) u = a :=
        (((hasDerivAt_id u).const_mul a).add_const b).deriv.trans (by ring)
      have hdg : deriv (fun s ↦ sg * Real.sqrt (a ^ 2 - 1) * s + d) u =
          sg * Real.sqrt (a ^ 2 - 1) :=
        (((hasDerivAt_id u).const_mul (sg * Real.sqrt (a ^ 2 - 1))).add_const d).deriv.trans
          (by ring)
      rw [hdf, hdg, mul_pow, hs, one_mul, Real.sq_sqrt (by linarith)]
      ring)

private theorem secondKind_deriv_const_line (a b sg d : ℝ) (u : ℝ) :
    deriv (fun s ↦ a * s + b) u = a ∧
      deriv (fun s ↦ sg * Real.sqrt (a ^ 2 - 1) * s + d) u = sg * Real.sqrt (a ^ 2 - 1) :=
  ⟨(((hasDerivAt_id u).const_mul a).add_const b).deriv.trans (by ring),
   (((hasDerivAt_id u).const_mul (sg * Real.sqrt (a ^ 2 - 1))).add_const d).deriv.trans (by ring)⟩

theorem secondKindLinearGeodesic_I {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} :
    (secondKindLinearGeodesic I hIo hIc hIn a b sg d ha hs hpos).I = I := by rfl

theorem secondKindLinearGeodesic_J {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} :
    (secondKindLinearGeodesic I hIo hIc hIn a b sg d ha hs hpos).J = Set.univ := by rfl

theorem secondKindLinearGeodesic_f {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    (secondKindLinearGeodesic I hIo hIc hIn a b sg d ha hs hpos).f u = a * u + b := by rfl

theorem secondKindLinearGeodesic_g {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    (secondKindLinearGeodesic I hIo hIc hIn a b sg d ha hs hpos).g u =
      sg * Real.sqrt (a ^ 2 - 1) * u + d := by rfl

theorem secondKindLinearGeodesic_kappa {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (v : ℝ) :
    (secondKindLinearGeodesic I hIo hIc hIn a b sg d ha hs hpos).kappa v = 0 :=
  kappa_mkSecondKindOfGeodesic v

theorem secondKindLinearGeodesic_deriv_f {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    deriv (secondKindLinearGeodesic I hIo hIc hIn a b sg d ha hs hpos).f u = a :=
  (secondKind_deriv_const_line a b sg d u).1

theorem secondKindLinearGeodesic_deriv_g {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    deriv (secondKindLinearGeodesic I hIo hIc hIn a b sg d ha hs hpos).g u =
      sg * Real.sqrt (a ^ 2 - 1) :=
  (secondKind_deriv_const_line a b sg d u).2

theorem secondKindLinearGeodesic_kappaM {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    (secondKindLinearGeodesic I hIo hIc hIn a b sg d ha hs hpos).kappaM u = 0 := by
  rw [SecondKindMeridianSurface.kappaM_def]
  have hdf : deriv (secondKindLinearGeodesic I hIo hIc hIn a b sg d ha hs hpos).f =
      fun _ ↦ a := funext secondKindLinearGeodesic_deriv_f
  have hdg : deriv (secondKindLinearGeodesic I hIo hIc hIn a b sg d ha hs hpos).g =
      fun _ ↦ sg * Real.sqrt (a ^ 2 - 1) := funext secondKindLinearGeodesic_deriv_g
  rw [hdf, hdg, deriv_const, deriv_const]
  ring

theorem secondKindLinearHorocycle_I {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} :
    (secondKindLinearHorocycle I hIo hIc hIn a b sg d ha hs hpos).I = I := by rfl

theorem secondKindLinearHorocycle_J {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} :
    (secondKindLinearHorocycle I hIo hIc hIn a b sg d ha hs hpos).J = Set.univ := by rfl

theorem secondKindLinearHorocycle_f {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    (secondKindLinearHorocycle I hIo hIc hIn a b sg d ha hs hpos).f u = a * u + b := by rfl

theorem secondKindLinearHorocycle_g {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    (secondKindLinearHorocycle I hIo hIc hIn a b sg d ha hs hpos).g u =
      sg * Real.sqrt (a ^ 2 - 1) * u + d := by rfl

theorem secondKindLinearHorocycle_kappa {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (v : ℝ) :
    (secondKindLinearHorocycle I hIo hIc hIn a b sg d ha hs hpos).kappa v = 1 :=
  kappa_mkSecondKindOfHorocycle v

theorem secondKindLinearHorocycle_deriv_f {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    deriv (secondKindLinearHorocycle I hIo hIc hIn a b sg d ha hs hpos).f u = a :=
  (secondKind_deriv_const_line a b sg d u).1

theorem secondKindLinearHorocycle_deriv_g {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    deriv (secondKindLinearHorocycle I hIo hIc hIn a b sg d ha hs hpos).g u =
      sg * Real.sqrt (a ^ 2 - 1) :=
  (secondKind_deriv_const_line a b sg d u).2

theorem secondKindLinearHorocycle_kappaM {I : Set ℝ} {hIo : IsOpen I} {hIc : Convex ℝ I}
    {hIn : I.Nonempty} {a b sg d : ℝ} {ha : 1 ≤ a ^ 2} {hs : sg ^ 2 = 1}
    {hpos : ∀ u ∈ I, 0 < a * u + b} (u : ℝ) :
    (secondKindLinearHorocycle I hIo hIc hIn a b sg d ha hs hpos).kappaM u = 0 := by
  rw [SecondKindMeridianSurface.kappaM_def]
  have hdf : deriv (secondKindLinearHorocycle I hIo hIc hIn a b sg d ha hs hpos).f =
      fun _ ↦ a := funext secondKindLinearHorocycle_deriv_f
  have hdg : deriv (secondKindLinearHorocycle I hIo hIc hIn a b sg d ha hs hpos).g =
      fun _ ↦ sg * Real.sqrt (a ^ 2 - 1) := funext secondKindLinearHorocycle_deriv_g
  rw [hdf, hdg, deriv_const, deriv_const]
  ring

end SurfaceBuilders

/-! ### 3. Concrete Non-Vacuity and Counterexample Witnesses -/

section ConcreteWitnesses

/-- Flat cylinder `M^I_m` (`f ≡ r > 0`, `g = id`, `κ ≡ c`): satisfies `IsFlat`,
`HasParallelMeanCurv`, `H ≠ 0`, and `HasConstMeanCurvNorm (√(c² + 1) / (2 r))`. -/
noncomputable def firstKindCylinderWitness (r c : ℝ) (hr : 0 < r) :
    FirstKindMeridianSurface :=
  firstKindLinearSurface Set.univ isOpen_univ convex_univ ⟨0, mem_univ 0⟩ 0 r 1 0 c
    (by norm_num) (by norm_num) (fun _ _ ↦ by linarith)

theorem firstKindCylinderWitness_I (r c : ℝ) (hr : 0 < r) :
    (firstKindCylinderWitness r c hr).I = Set.univ := by rfl
theorem firstKindCylinderWitness_J (r c : ℝ) (hr : 0 < r) :
    (firstKindCylinderWitness r c hr).J = Set.univ := by rfl
theorem firstKindCylinderWitness_f (r c : ℝ) (hr : 0 < r) (u : ℝ) :
    (firstKindCylinderWitness r c hr).f u = r := by
  change 0 * u + r = r; ring
theorem firstKindCylinderWitness_deriv_f (r c : ℝ) (hr : 0 < r) (u : ℝ) :
    deriv (firstKindCylinderWitness r c hr).f u = 0 :=
  firstKindLinearSurface_deriv_f u
theorem firstKindCylinderWitness_deriv_g (r c : ℝ) (hr : 0 < r) (u : ℝ) :
    deriv (firstKindCylinderWitness r c hr).g u = 1 :=
  (firstKindLinearSurface_deriv_g u).trans (by norm_num)
theorem firstKindCylinderWitness_kappa (r c : ℝ) (hr : 0 < r) (v : ℝ) :
    (firstKindCylinderWitness r c hr).kappa v = c :=
  firstKindLinearSurface_kappa v
theorem firstKindCylinderWitness_kappaM (r c : ℝ) (hr : 0 < r) (u : ℝ) :
    (firstKindCylinderWitness r c hr).kappaM u = 0 :=
  firstKindLinearSurface_kappaM u

theorem firstKindCylinderWitness_props {r c : ℝ} (hr : 0 < r) :
    (firstKindCylinderWitness r c hr).IsFlat ∧
      (firstKindCylinderWitness r c hr).HasParallelMeanCurv ∧
      (∀ u ∈ (firstKindCylinderWitness r c hr).I,
        ∀ v ∈ (firstKindCylinderWitness r c hr).J,
          (firstKindCylinderWitness r c hr).meanCurvVec u v ≠ 0) ∧
      (firstKindCylinderWitness r c hr).HasConstMeanCurvNorm
        (Real.sqrt (c ^ 2 + 1) / (2 * r)) := by
  let S := firstKindCylinderWitness r c hr
  have hf := firstKindCylinderWitness_f r c hr
  have hdg := firstKindCylinderWitness_deriv_g r c hr
  have hkm := firstKindCylinderWitness_kappaM r c hr
  have hk := firstKindCylinderWitness_kappa r c hr
  have hH_const : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v =
      (-(c / (2 * r))) • S.frameN1 u v + (-(1 / (2 * r))) • S.frameN2 u v := by
    intro u hu v hv
    rw [S.meanCurvVec_eq hu hv, hf u, hk v, hkm u, hdg u]
    simp [sub_eq_add_neg, neg_smul]
  refine ⟨firstKindLinearSurface_isFlat, ?_, ?_, ?_⟩
  · rw [FirstKindMeridianSurface.hasParallelMeanCurv_iff]
    intro u hu v hv
    have hfun : S.meanCurvVec = fun s t ↦
        (-(c / (2 * r))) • S.frameN1 s t + (-(1 / (2 * r))) • S.frameN2 s t := by
      ext s t i
      have := hH_const s (mem_univ s) t (mem_univ t)
      exact congrFun this i
    have hda : DifferentiableAt ℝ (fun _ : ℝ ↦ -(c / (2 * r))) u := differentiableAt_const _
    have hdb : DifferentiableAt ℝ (fun _ : ℝ ↦ -(1 / (2 * r))) u := differentiableAt_const _
    have hda' : DifferentiableAt ℝ (fun _ : ℝ ↦ -(c / (2 * r))) v := differentiableAt_const _
    have hdb' : DifferentiableAt ℝ (fun _ : ℝ ↦ -(1 / (2 * r))) v := differentiableAt_const _
    rw [hfun, S.normConnX_linear hu hv hda hdb, S.normConnY_linear hu hv hda' hdb']
    simp
  · intro u hu v hv h0
    rw [S.meanCurvVec_eq_zero_iff hu hv, hkm u, hdg u] at h0
    norm_num at h0
  · rw [FirstKindMeridianSurface.hasConstMeanCurvNorm_iff]
    intro u hu v hv
    rw [S.meanCurvNorm_eq hu hv, hf u, hk v, hkm u, hdg u]
    norm_num

/-- Planar minimal first kind surface (`f(u) = u`, `g(u) = 0`, `κ ≡ 0` on `(0, ∞)`): has
`b - a² = 0` in Theorem 6.1. -/
noncomputable def firstKindMinimalZeroDiscWitness : FirstKindMeridianSurface :=
  firstKindLinearSurface (Ioi 0) isOpen_Ioi (convex_Ioi 0) ⟨1, mem_Ioi.mpr one_pos⟩
    1 0 1 0 0 (by norm_num) (by norm_num) (fun _ hu ↦ by linarith [mem_Ioi.mp hu])

theorem firstKindMinimalZeroDiscWitness_I :
    firstKindMinimalZeroDiscWitness.I = Ioi 0 := by rfl
theorem firstKindMinimalZeroDiscWitness_J :
    firstKindMinimalZeroDiscWitness.J = Set.univ := by rfl
theorem firstKindMinimalZeroDiscWitness_f (u : ℝ) :
    firstKindMinimalZeroDiscWitness.f u = u := by change 1 * u + 0 = u; ring
theorem firstKindMinimalZeroDiscWitness_g (u : ℝ) :
    firstKindMinimalZeroDiscWitness.g u = 0 := by
  change 1 * Real.sqrt (1 - 1 ^ 2) * u + 0 = 0
  simp
theorem firstKindMinimalZeroDiscWitness_kappa (v : ℝ) :
    firstKindMinimalZeroDiscWitness.kappa v = 0 :=
  firstKindLinearSurface_kappa v
theorem firstKindMinimalZeroDiscWitness_deriv_f (u : ℝ) :
    deriv firstKindMinimalZeroDiscWitness.f u = 1 :=
  firstKindLinearSurface_deriv_f u
theorem firstKindMinimalZeroDiscWitness_deriv_g (u : ℝ) :
    deriv firstKindMinimalZeroDiscWitness.g u = 0 :=
  (firstKindLinearSurface_deriv_g u).trans (by norm_num)
theorem firstKindMinimalZeroDiscWitness_kappaM (u : ℝ) :
    firstKindMinimalZeroDiscWitness.kappaM u = 0 :=
  firstKindLinearSurface_kappaM u

theorem firstKindMinimalZeroDiscWitness_isMinimal :
    firstKindMinimalZeroDiscWitness.IsMinimal ∧ firstKindMinimalZeroDiscWitness.IsFlat := by
  rw [FirstKindMeridianSurface.isMinimal_iff]
  refine ⟨fun u hu v hv ↦ ?_, firstKindLinearSurface_isFlat⟩
  rw [firstKindMinimalZeroDiscWitness.meanCurvVec_eq_zero_iff hu hv,
    firstKindMinimalZeroDiscWitness_kappa v, firstKindMinimalZeroDiscWitness_kappaM u,
    firstKindMinimalZeroDiscWitness_deriv_g u]
  norm_num

/-- Planar minimal second kind surface (`f(u) = u`, `g(u) = 0`, `κ ≡ 0` on `(0, ∞)`): has
`a² - b = 0` in Theorem 6.2. -/
noncomputable def secondKindMinimalZeroDiscWitness : SecondKindMeridianSurface :=
  secondKindLinearGeodesic (Ioi 0) isOpen_Ioi (convex_Ioi 0) ⟨1, mem_Ioi.mpr one_pos⟩
    1 0 1 0 (by norm_num) (by norm_num) (fun _ hu ↦ by linarith [mem_Ioi.mp hu])

theorem secondKindMinimalZeroDiscWitness_I :
    secondKindMinimalZeroDiscWitness.I = Ioi 0 := by rfl
theorem secondKindMinimalZeroDiscWitness_J :
    secondKindMinimalZeroDiscWitness.J = Set.univ := by rfl
theorem secondKindMinimalZeroDiscWitness_f (u : ℝ) :
    secondKindMinimalZeroDiscWitness.f u = u := by change 1 * u + 0 = u; ring
theorem secondKindMinimalZeroDiscWitness_g (u : ℝ) :
    secondKindMinimalZeroDiscWitness.g u = 0 := by
  change 1 * Real.sqrt (1 ^ 2 - 1) * u + 0 = 0
  simp
theorem secondKindMinimalZeroDiscWitness_kappa (v : ℝ) :
    secondKindMinimalZeroDiscWitness.kappa v = 0 :=
  secondKindLinearGeodesic_kappa v
theorem secondKindMinimalZeroDiscWitness_deriv_f (u : ℝ) :
    deriv secondKindMinimalZeroDiscWitness.f u = 1 :=
  secondKindLinearGeodesic_deriv_f u
theorem secondKindMinimalZeroDiscWitness_deriv_g (u : ℝ) :
    deriv secondKindMinimalZeroDiscWitness.g u = 0 :=
  (secondKindLinearGeodesic_deriv_g u).trans (by norm_num)
theorem secondKindMinimalZeroDiscWitness_kappaM (u : ℝ) :
    secondKindMinimalZeroDiscWitness.kappaM u = 0 :=
  secondKindLinearGeodesic_kappaM u

theorem secondKindMinimalZeroDiscWitness_isMinimal :
    secondKindMinimalZeroDiscWitness.IsMinimal ∧ secondKindMinimalZeroDiscWitness.IsFlat := by
  rw [SecondKindMeridianSurface.isMinimal_iff]
  refine ⟨fun u hu v hv ↦ ?_, ?_⟩
  · rw [secondKindMinimalZeroDiscWitness.meanCurvVec_eq_zero_iff hu hv,
      secondKindMinimalZeroDiscWitness_kappa v, secondKindMinimalZeroDiscWitness_kappaM u,
      secondKindMinimalZeroDiscWitness_deriv_g u]
    norm_num
  · exact (SecondKindMeridianSurface.isFlat_of_kappaM_eq_zero _ fun u _ ↦
      secondKindMinimalZeroDiscWitness_kappaM u).1

/-- First kind circle-meridian surface (`f = sin`, `g = cos`, `κ ≡ 0` on `(0, π/2)`): non-minimal
CMC (`‖H‖ = 1`, `DH = 0`, `K = 1`) with `κ = 0`. -/
noncomputable def firstKindCircleWitness : FirstKindMeridianSurface :=
  mkFirstKindOfConstSphere (Ioo 0 (Real.pi / 2)) isOpen_Ioo (convex_Ioo 0 (Real.pi / 2))
    ⟨Real.pi / 4, by constructor <;> linarith [Real.pi_pos]⟩ Real.sin Real.cos
    Real.contDiff_sin.contDiffOn Real.contDiff_cos.contDiffOn
    (fun _ hu ↦ Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos]))
    (fun u _ ↦ by
      rw [Real.deriv_sin, Real.deriv_cos]
      linear_combination Real.sin_sq_add_cos_sq u) 0

theorem firstKindCircleWitness_I :
    firstKindCircleWitness.I = Ioo 0 (Real.pi / 2) := by rfl
theorem firstKindCircleWitness_J :
    firstKindCircleWitness.J = Set.univ := by rfl
theorem firstKindCircleWitness_f : firstKindCircleWitness.f = Real.sin := by rfl
theorem firstKindCircleWitness_g : firstKindCircleWitness.g = Real.cos := by rfl
theorem firstKindCircleWitness_kappa (v : ℝ) : firstKindCircleWitness.kappa v = 0 :=
  kappa_mkFirstKindOfConstSphere v

theorem firstKindCircleWitness_props :
    firstKindCircleWitness.HasConstGaussCurv 1 ∧
      firstKindCircleWitness.HasConstMeanCurvNorm 1 ∧
      firstKindCircleWitness.HasParallelMeanCurv ∧
      (∀ u ∈ firstKindCircleWitness.I, ∀ v ∈ firstKindCircleWitness.J,
        firstKindCircleWitness.meanCurvVec u v ≠ 0) ∧
      (∀ v ∈ firstKindCircleWitness.J, firstKindCircleWitness.kappa v = 0) := by
  let S := firstKindCircleWitness
  have hdf : ∀ u, deriv S.f u = Real.cos u := fun u ↦ by
    rw [firstKindCircleWitness_f]; exact (Real.hasDerivAt_sin u).deriv
  have hdg : ∀ u, deriv S.g u = -Real.sin u := fun u ↦ by
    rw [firstKindCircleWitness_g]; exact (Real.hasDerivAt_cos u).deriv
  have hd2f : ∀ u, deriv (deriv S.f) u = -Real.sin u := fun u ↦ by
    have : deriv S.f = Real.cos := funext hdf
    rw [this]; exact (Real.hasDerivAt_cos u).deriv
  have hd2g : ∀ u, deriv (deriv S.g) u = -Real.cos u := fun u ↦ by
    have : deriv S.g = fun s ↦ -Real.sin s := funext hdg
    rw [this]
    exact (Real.hasDerivAt_sin u).neg.deriv
  have hkm : ∀ u, S.kappaM u = -1 := fun u ↦ by
    rw [FirstKindMeridianSurface.kappaM_def, hdf u, hd2g u, hdg u, hd2f u]
    linear_combination -Real.cos_sq_add_sin_sq u
  have hk := firstKindCircleWitness_kappa
  have hP : ∀ u, S.f u * S.kappaM u + deriv S.g u = -2 * Real.sin u := fun u ↦ by
    rw [firstKindCircleWitness_f, hkm u, hdg u]
    ring
  have hH_const : ∀ u ∈ S.I, ∀ v ∈ S.J,
      S.meanCurvVec u v = (0 : ℝ) • S.frameN1 u v + (1 : ℝ) • S.frameN2 u v := by
    intro u hu v hv
    rw [S.meanCurvVec_eq hu hv, hk v, hP u, firstKindCircleWitness_f]
    have hsin0 : Real.sin u ≠ 0 := by rw [← firstKindCircleWitness_f]; exact S.f_ne_zero hu
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hsin0]
    ring
  refine ⟨?_, ?_, ?_, ?_, fun v _ ↦ hk v⟩
  · rw [FirstKindMeridianSurface.hasConstGaussCurv_iff]
    intro u hu v hv
    rw [S.gaussCurv_eq hu hv, hd2f u, firstKindCircleWitness_f]
    have hsin0 : Real.sin u ≠ 0 := by rw [← firstKindCircleWitness_f]; exact S.f_ne_zero hu
    rw [neg_neg, div_self hsin0]
  · rw [FirstKindMeridianSurface.hasConstMeanCurvNorm_iff]
    intro u hu v hv
    rw [S.meanCurvNorm_eq hu hv, hk v, hP u, firstKindCircleWitness_f]
    have hpos : 0 < Real.sin u := by rw [← firstKindCircleWitness_f]; exact S.pos_f u hu
    rw [zero_pow (by norm_num), zero_add, show (-2 * Real.sin u) ^ 2 = (2 * Real.sin u) ^ 2 by ring,
      Real.sqrt_sq (by linarith [hpos]), div_self (by linarith [hpos])]
  · rw [FirstKindMeridianSurface.hasParallelMeanCurv_iff]
    intro u hu v hv
    have hx : (fun s ↦ S.meanCurvVec s v) =ᶠ[nhds u]
        fun s ↦ (0 : ℝ) • S.frameN1 s v + (1 : ℝ) • S.frameN2 s v :=
      Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ hH_const s hs v hv
    have hy : (fun t ↦ S.meanCurvVec u t) =ᶠ[nhds v]
        fun t ↦ (0 : ℝ) • S.frameN1 u t + (1 : ℝ) • S.frameN2 u t :=
      Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) fun t ht ↦ hH_const u hu t ht
    have hz0 : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) u := differentiableAt_const _
    have hz1 : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) u := differentiableAt_const _
    have hw0 : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) v := differentiableAt_const _
    have hw1 : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) v := differentiableAt_const _
    constructor
    · rw [FirstKindMeridianSurface.normConnX_def, FirstKindMeridianSurface.covDerivX_def,
        partialU_def, hx.deriv_eq,
        ← partialU_def (fun s t ↦ (0 : ℝ) • S.frameN1 s t + (1 : ℝ) • S.frameN2 s t) u v,
        ← FirstKindMeridianSurface.covDerivX_def,
        ← FirstKindMeridianSurface.normConnX_def, S.normConnX_linear hu hv hz0 hz1]
      simp
    · rw [FirstKindMeridianSurface.normConnY_def, FirstKindMeridianSurface.covDerivY_def,
        partialV_def, hy.deriv_eq,
        ← partialV_def (fun s t ↦ (0 : ℝ) • S.frameN1 s t + (1 : ℝ) • S.frameN2 s t) u v,
        ← FirstKindMeridianSurface.covDerivY_def,
        ← FirstKindMeridianSurface.normConnY_def, S.normConnY_linear hu hv hw0 hw1]
      simp
  · intro u hu v hv h0
    rw [S.meanCurvVec_eq_zero_iff hu hv, hP u] at h0
    have hpos : 0 < Real.sin u := by rw [← firstKindCircleWitness_f]; exact S.pos_f u hu
    linarith [h0.2]

/-- Second kind hyperbola-meridian surface (`f = sinh`, `g = cosh`, `κ ≡ 0` on `(0, ∞)`):
non-minimal CMC (`‖H‖ = 1`, `DH = 0`, `K = 1`) with `κ = 0`. -/
noncomputable def secondKindSinhCoshWitness : SecondKindMeridianSurface :=
  mkSecondKindOfGeodesic (Ioi 0) isOpen_Ioi (convex_Ioi 0) ⟨1, mem_Ioi.mpr one_pos⟩
    Real.sinh Real.cosh Real.contDiff_sinh.contDiffOn Real.contDiff_cosh.contDiffOn
    (fun _ hu ↦ Real.sinh_pos_iff.mpr hu)
    (fun u _ ↦ by
      rw [Real.deriv_sinh, Real.deriv_cosh]
      exact Real.cosh_sq_sub_sinh_sq u)

theorem secondKindSinhCoshWitness_I :
    secondKindSinhCoshWitness.I = Ioi 0 := by rfl
theorem secondKindSinhCoshWitness_J :
    secondKindSinhCoshWitness.J = Set.univ := by rfl
theorem secondKindSinhCoshWitness_f : secondKindSinhCoshWitness.f = Real.sinh := by rfl
theorem secondKindSinhCoshWitness_g : secondKindSinhCoshWitness.g = Real.cosh := by rfl
theorem secondKindSinhCoshWitness_kappa (v : ℝ) : secondKindSinhCoshWitness.kappa v = 0 :=
  kappa_mkSecondKindOfGeodesic v

theorem secondKindSinhCoshWitness_props :
    secondKindSinhCoshWitness.HasConstGaussCurv 1 ∧
      secondKindSinhCoshWitness.HasConstMeanCurvNorm 1 ∧
      secondKindSinhCoshWitness.HasParallelMeanCurv ∧
      (∀ u ∈ secondKindSinhCoshWitness.I, ∀ v ∈ secondKindSinhCoshWitness.J,
        secondKindSinhCoshWitness.meanCurvVec u v ≠ 0) ∧
      (∀ v ∈ secondKindSinhCoshWitness.J, secondKindSinhCoshWitness.kappa v = 0) := by
  let S := secondKindSinhCoshWitness
  have hdf : ∀ u, deriv S.f u = Real.cosh u := fun u ↦ by
    rw [secondKindSinhCoshWitness_f]; exact (Real.hasDerivAt_sinh u).deriv
  have hdg : ∀ u, deriv S.g u = Real.sinh u := fun u ↦ by
    rw [secondKindSinhCoshWitness_g]; exact (Real.hasDerivAt_cosh u).deriv
  have hd2f : ∀ u, deriv (deriv S.f) u = Real.sinh u := fun u ↦ by
    have : deriv S.f = Real.cosh := funext hdf
    rw [this]; exact (Real.hasDerivAt_cosh u).deriv
  have hd2g : ∀ u, deriv (deriv S.g) u = Real.cosh u := fun u ↦ by
    have : deriv S.g = Real.sinh := funext hdg
    rw [this]; exact (Real.hasDerivAt_sinh u).deriv
  have hkm : ∀ u, S.kappaM u = 1 := fun u ↦ by
    rw [SecondKindMeridianSurface.kappaM_def, hdf u, hd2g u, hdg u, hd2f u]
    linear_combination Real.cosh_sq_sub_sinh_sq u
  have hk := secondKindSinhCoshWitness_kappa
  have hP : ∀ u, S.f u * S.kappaM u + deriv S.g u = 2 * Real.sinh u := fun u ↦ by
    rw [secondKindSinhCoshWitness_f, hkm u, hdg u]
    ring
  have hH_const : ∀ u ∈ S.I, ∀ v ∈ S.J,
      S.meanCurvVec u v = (0 : ℝ) • S.frameN1 u v + (-1 : ℝ) • S.frameN2 u v := by
    intro u hu v hv
    rw [S.meanCurvVec_eq hu hv, hk v, hP u, secondKindSinhCoshWitness_f]
    have hpos : 0 < Real.sinh u := by rw [← secondKindSinhCoshWitness_f]; exact S.pos_f u hu
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hpos.ne']
    ring
  refine ⟨?_, ?_, ?_, ?_, fun v _ ↦ hk v⟩
  · rw [SecondKindMeridianSurface.hasConstGaussCurv_iff]
    intro u hu v hv
    rw [S.gaussCurv_eq hu hv, hd2f u, secondKindSinhCoshWitness_f]
    exact div_self (by rw [← secondKindSinhCoshWitness_f]; exact S.f_ne_zero hu)
  · rw [SecondKindMeridianSurface.hasConstMeanCurvNorm_iff]
    intro u hu v hv
    rw [S.meanCurvNorm_eq hu hv, hk v, hP u, secondKindSinhCoshWitness_f]
    have hpos : 0 < Real.sinh u := by rw [← secondKindSinhCoshWitness_f]; exact S.pos_f u hu
    rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (by linarith), div_self (by linarith)]
  · rw [SecondKindMeridianSurface.hasParallelMeanCurv_iff]
    intro u hu v hv
    have hx : (fun s ↦ S.meanCurvVec s v) =ᶠ[nhds u]
        fun s ↦ (0 : ℝ) • S.frameN1 s v + (-1 : ℝ) • S.frameN2 s v :=
      Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ hH_const s hs v hv
    have hy : (fun t ↦ S.meanCurvVec u t) =ᶠ[nhds v]
        fun t ↦ (0 : ℝ) • S.frameN1 u t + (-1 : ℝ) • S.frameN2 u t :=
      Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) fun t ht ↦ hH_const u hu t ht
    have hz0 : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) u := differentiableAt_const _
    have hz1 : DifferentiableAt ℝ (fun _ : ℝ ↦ (-1 : ℝ)) u := differentiableAt_const _
    have hw0 : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) v := differentiableAt_const _
    have hw1 : DifferentiableAt ℝ (fun _ : ℝ ↦ (-1 : ℝ)) v := differentiableAt_const _
    constructor
    · rw [SecondKindMeridianSurface.normConnX_def, SecondKindMeridianSurface.covDerivX_def,
        partialU_def, hx.deriv_eq,
        ← partialU_def (fun s t ↦ (0 : ℝ) • S.frameN1 s t + (-1 : ℝ) • S.frameN2 s t) u v,
        ← SecondKindMeridianSurface.covDerivX_def,
        ← SecondKindMeridianSurface.normConnX_def, S.normConnX_linear hu hv hz0 hz1]
      simp
    · rw [SecondKindMeridianSurface.normConnY_def, SecondKindMeridianSurface.covDerivY_def,
        partialV_def, hy.deriv_eq,
        ← partialV_def (fun s t ↦ (0 : ℝ) • S.frameN1 s t + (-1 : ℝ) • S.frameN2 s t) u v,
        ← SecondKindMeridianSurface.covDerivY_def,
        ← SecondKindMeridianSurface.normConnY_def, S.normConnY_linear hu hv hw0 hw1]
      simp
  · intro u hu v hv h0
    rw [S.meanCurvVec_eq_zero_iff hu hv, hP u] at h0
    have hpos : 0 < Real.sinh u := by rw [← secondKindSinhCoshWitness_f]; exact S.pos_f u hu
    linarith [h0.2]

private lemma linear_firstKind_pnm_not_pmc (S : FirstKindMeridianSurface)
    (hI : S.I = Ioi 0) (hdf : ∀ u, deriv S.f u = deriv S.f 1)
    (hdg : ∀ u, deriv S.g u = deriv S.g 1) (hk : ∀ v, S.kappa v = S.kappa 0)
    (ha_pos : 0 < deriv S.f 1) (hne : S.kappa 0 ≠ 0 ∨ deriv S.g 1 ≠ 0) :
    S.HasParallelNormMeanCurv ∧ ¬ S.HasParallelMeanCurv := by
  have hkm : ∀ u, S.kappaM u = 0 := fun u ↦ by
    rw [FirstKindMeridianSurface.kappaM_def, show deriv S.f = fun _ ↦ deriv S.f 1 from funext hdf,
      show deriv S.g = fun _ ↦ deriv S.g 1 from funext hdg, deriv_const, deriv_const]
    ring
  let k₀ := S.kappa 0
  let g₀ := deriv S.g 1
  let d := Real.sqrt (k₀ ^ 2 + g₀ ^ 2)
  have hd_pos : 0 < d := by
    refine Real.sqrt_pos.mpr ?_
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hnorm : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvNorm u v = d / (2 * S.f u) := fun u hu v hv ↦ by
    rw [S.meanCurvNorm_eq hu hv, hk v, hkm u, hdg u]
    simp [d, k₀, g₀]
  have hH0 : ∀ u ∈ S.I, ∀ v ∈ S.J, S.normMeanCurvVec u v =
      (-(k₀ / d)) • S.frameN1 u v + (-(g₀ / d)) • S.frameN2 u v := fun u hu v hv ↦ by
    rw [FirstKindMeridianSurface.normMeanCurvVec_def, hnorm u hu v hv,
      S.meanCurvVec_eq hu hv, hk v, hkm u, hdg u]
    have hfu : S.f u ≠ 0 := S.f_ne_zero hu
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [k₀, g₀]
    field_simp [hd_pos.ne', hfu]
    ring
  have hnz : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0 := by
    intro u hu v hv h0
    rw [S.meanCurvVec_eq_zero_iff hu hv, hk v, hkm u, hdg u] at h0
    rcases hne with h | h
    · exact h h0.1
    · exact h (by linarith [h0.2])
  rw [FirstKindMeridianSurface.hasParallelNormMeanCurv_iff]
  refine ⟨⟨hnz, fun u hu v hv ↦ ?_⟩, fun hpmc ↦ ?_⟩
  · have hx : (fun s ↦ S.normMeanCurvVec s v) =ᶠ[nhds u]
        fun s ↦ (-(k₀ / d)) • S.frameN1 s v + (-(g₀ / d)) • S.frameN2 s v :=
      Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ hH0 s hs v hv
    have hy : (fun t ↦ S.normMeanCurvVec u t) =ᶠ[nhds v]
        fun t ↦ (-(k₀ / d)) • S.frameN1 u t + (-(g₀ / d)) • S.frameN2 u t :=
      Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) fun t ht ↦ hH0 u hu t ht
    have hda : DifferentiableAt ℝ (fun _ : ℝ ↦ -(k₀ / d)) u := differentiableAt_const _
    have hdb : DifferentiableAt ℝ (fun _ : ℝ ↦ -(g₀ / d)) u := differentiableAt_const _
    have hda' : DifferentiableAt ℝ (fun _ : ℝ ↦ -(k₀ / d)) v := differentiableAt_const _
    have hdb' : DifferentiableAt ℝ (fun _ : ℝ ↦ -(g₀ / d)) v := differentiableAt_const _
    constructor
    · rw [FirstKindMeridianSurface.normConnX_def, FirstKindMeridianSurface.covDerivX_def,
        partialU_def, hx.deriv_eq,
        ← partialU_def (fun s t ↦ (-(k₀ / d)) • S.frameN1 s t + (-(g₀ / d)) • S.frameN2 s t) u v,
        ← FirstKindMeridianSurface.covDerivX_def,
        ← FirstKindMeridianSurface.normConnX_def, S.normConnX_linear hu hv hda hdb]
      simp
    · rw [FirstKindMeridianSurface.normConnY_def, FirstKindMeridianSurface.covDerivY_def,
        partialV_def, hy.deriv_eq,
        ← partialV_def (fun s t ↦ (-(k₀ / d)) • S.frameN1 s t + (-(g₀ / d)) • S.frameN2 s t) u v,
        ← FirstKindMeridianSurface.covDerivY_def,
        ← FirstKindMeridianSurface.normConnY_def, S.normConnY_linear hu hv hda' hdb']
      simp
  · obtain ⟨v₀, hv₀⟩ := S.nonempty_J
    rw [FirstKindMeridianSurface.hasParallelMeanCurv_iff] at hpmc
    have h1 : (1 : ℝ) ∈ S.I := by rw [hI]; exact mem_Ioi.mpr one_pos
    have hx := (hpmc 1 h1 v₀ hv₀).1
    have hH_fun : (fun s ↦ S.meanCurvVec s v₀) =ᶠ[nhds 1]
        fun s ↦ (-(k₀ / (2 * S.f s))) • S.frameN1 s v₀ +
          (-(g₀ / (2 * S.f s))) • S.frameN2 s v₀ := by
      refine Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds h1) fun s hs ↦ ?_
      rw [S.meanCurvVec_eq hs hv₀, hk v₀, hkm s, hdg s]
      simp [k₀, g₀, sub_eq_add_neg, neg_smul]
    have hda : DifferentiableAt ℝ (fun s ↦ -(k₀ / (2 * S.f s))) 1 :=
      ((differentiableAt_const k₀).div ((S.differentiableAt_f h1).const_mul 2)
        (by linarith [S.pos_f 1 h1])).neg
    have hdb : DifferentiableAt ℝ (fun s ↦ -(g₀ / (2 * S.f s))) 1 :=
      ((differentiableAt_const g₀).div ((S.differentiableAt_f h1).const_mul 2)
        (by linarith [S.pos_f 1 h1])).neg
    rw [FirstKindMeridianSurface.normConnX_def, FirstKindMeridianSurface.covDerivX_def,
      partialU_def, hH_fun.deriv_eq,
      ← partialU_def (fun s t ↦
        (-(k₀ / (2 * S.f s))) • S.frameN1 s t + (-(g₀ / (2 * S.f s))) • S.frameN2 s t) 1 v₀,
      ← FirstKindMeridianSurface.covDerivX_def,
      ← FirstKindMeridianSurface.normConnX_def, S.normConnX_linear h1 hv₀ hda hdb,
      S.frameN_linear_eq_zero_iff h1 hv₀] at hx
    have hda_val : deriv (fun s ↦ -(k₀ / (2 * S.f s))) 1 =
        k₀ * deriv S.f 1 / (2 * S.f 1 ^ 2) := by
      have hsf1 : S.f 1 ≠ 0 := S.f_ne_zero h1
      have hd := (((hasDerivAt_const 1 k₀).fun_div
        ((S.differentiableAt_f h1).hasDerivAt.const_mul 2)
        (by positivity [S.pos_f 1 h1])).fun_neg).deriv
      rw [hd]
      field_simp [hsf1]
      ring
    have hdb_val : deriv (fun s ↦ -(g₀ / (2 * S.f s))) 1 =
        g₀ * deriv S.f 1 / (2 * S.f 1 ^ 2) := by
      have hsf1 : S.f 1 ≠ 0 := S.f_ne_zero h1
      have hd := (((hasDerivAt_const 1 g₀).fun_div
        ((S.differentiableAt_f h1).hasDerivAt.const_mul 2)
        (by positivity [S.pos_f 1 h1])).fun_neg).deriv
      rw [hd]
      field_simp [hsf1]
      ring
    rw [hda_val, hdb_val] at hx
    have hden : 2 * S.f 1 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (S.f_ne_zero h1))
    rcases hne with h | h
    · rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hx.1).resolve_right hden) with h0 | h0
      · exact h h0
      · exact ha_pos.ne' h0
    · rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hx.2).resolve_right hden) with h0 | h0
      · exact h h0
      · exact ha_pos.ne' h0

private lemma linear_secondKind_pnm_not_pmc (S : SecondKindMeridianSurface)
    (hdf : ∀ u, deriv S.f u = deriv S.f 1) (hdg : ∀ u, deriv S.g u = deriv S.g 1)
    (hk : ∀ v, S.kappa v = S.kappa 0) (hkm : ∀ u, S.kappaM u = 0)
    (ha_pos : 0 < deriv S.f 1) (hne : S.kappa 0 ≠ 0 ∨ deriv S.g 1 ≠ 0) :
    S.HasParallelNormMeanCurv ∧ ¬ S.HasParallelMeanCurv := by
  let k₀ := S.kappa 0
  let g₀ := deriv S.g 1
  let d := Real.sqrt (k₀ ^ 2 + g₀ ^ 2)
  have hd_pos : 0 < d := by
    refine Real.sqrt_pos.mpr ?_
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hnorm : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvNorm u v = d / (2 * S.f u) := fun u hu v hv ↦ by
    rw [S.meanCurvNorm_eq hu hv, hk v, hkm u, hdg u]
    simp [d, k₀, g₀]
  have hH0 : ∀ u ∈ S.I, ∀ v ∈ S.J, S.normMeanCurvVec u v =
      (k₀ / d) • S.frameN1 u v + (-(g₀ / d)) • S.frameN2 u v := fun u hu v hv ↦ by
    rw [SecondKindMeridianSurface.normMeanCurvVec_def, hnorm u hu v hv,
      S.meanCurvVec_eq hu hv, hk v, hkm u, hdg u]
    have hfu : S.f u ≠ 0 := S.f_ne_zero hu
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [k₀, g₀]
    field_simp [hd_pos.ne', hfu]
    ring
  have hnz : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0 := by
    intro u hu v hv h0
    rw [S.meanCurvVec_eq_zero_iff hu hv, hk v, hkm u, hdg u] at h0
    rcases hne with h | h
    · exact h h0.1
    · exact h (by linarith [h0.2])
  rw [SecondKindMeridianSurface.hasParallelNormMeanCurv_iff]
  refine ⟨⟨hnz, fun u hu v hv ↦ ?_⟩, fun hpmc ↦ ?_⟩
  · have hx : (fun s ↦ S.normMeanCurvVec s v) =ᶠ[nhds u]
        fun s ↦ (k₀ / d) • S.frameN1 s v + (-(g₀ / d)) • S.frameN2 s v :=
      Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ hH0 s hs v hv
    have hy : (fun t ↦ S.normMeanCurvVec u t) =ᶠ[nhds v]
        fun t ↦ (k₀ / d) • S.frameN1 u t + (-(g₀ / d)) • S.frameN2 u t :=
      Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) fun t ht ↦ hH0 u hu t ht
    have hda : DifferentiableAt ℝ (fun _ : ℝ ↦ k₀ / d) u := differentiableAt_const _
    have hdb : DifferentiableAt ℝ (fun _ : ℝ ↦ -(g₀ / d)) u := differentiableAt_const _
    have hda' : DifferentiableAt ℝ (fun _ : ℝ ↦ k₀ / d) v := differentiableAt_const _
    have hdb' : DifferentiableAt ℝ (fun _ : ℝ ↦ -(g₀ / d)) v := differentiableAt_const _
    constructor
    · rw [SecondKindMeridianSurface.normConnX_def, SecondKindMeridianSurface.covDerivX_def,
        partialU_def, hx.deriv_eq,
        ← partialU_def (fun s t ↦ (k₀ / d) • S.frameN1 s t + (-(g₀ / d)) • S.frameN2 s t) u v,
        ← SecondKindMeridianSurface.covDerivX_def,
        ← SecondKindMeridianSurface.normConnX_def, S.normConnX_linear hu hv hda hdb]
      simp
    · rw [SecondKindMeridianSurface.normConnY_def, SecondKindMeridianSurface.covDerivY_def,
        partialV_def, hy.deriv_eq,
        ← partialV_def (fun s t ↦ (k₀ / d) • S.frameN1 s t + (-(g₀ / d)) • S.frameN2 s t) u v,
        ← SecondKindMeridianSurface.covDerivY_def,
        ← SecondKindMeridianSurface.normConnY_def, S.normConnY_linear hu hv hda' hdb']
      simp
  · obtain ⟨u₁, hu₁⟩ := S.nonempty_I
    obtain ⟨v₀, hv₀⟩ := S.nonempty_J
    rw [SecondKindMeridianSurface.hasParallelMeanCurv_iff] at hpmc
    have hx := (hpmc u₁ hu₁ v₀ hv₀).1
    have hH_fun : (fun s ↦ S.meanCurvVec s v₀) =ᶠ[nhds u₁]
        fun s ↦ (k₀ / (2 * S.f s)) • S.frameN1 s v₀ +
          (-(g₀ / (2 * S.f s))) • S.frameN2 s v₀ := by
      refine Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu₁) fun s hs ↦ ?_
      rw [S.meanCurvVec_eq hs hv₀, hk v₀, hkm s, hdg s]
      simp [k₀, g₀, sub_eq_add_neg, neg_smul]
    have hda : DifferentiableAt ℝ (fun s ↦ k₀ / (2 * S.f s)) u₁ :=
      (differentiableAt_const k₀).fun_div ((S.differentiableAt_f hu₁).const_mul 2)
        (by linarith [S.pos_f u₁ hu₁])
    have hdb : DifferentiableAt ℝ (fun s ↦ -(g₀ / (2 * S.f s))) u₁ :=
      ((differentiableAt_const g₀).fun_div ((S.differentiableAt_f hu₁).const_mul 2)
        (by linarith [S.pos_f u₁ hu₁])).neg
    rw [SecondKindMeridianSurface.normConnX_def, SecondKindMeridianSurface.covDerivX_def,
      partialU_def, hH_fun.deriv_eq,
      ← partialU_def (fun s t ↦
        (k₀ / (2 * S.f s)) • S.frameN1 s t + (-(g₀ / (2 * S.f s))) • S.frameN2 s t) u₁ v₀,
      ← SecondKindMeridianSurface.covDerivX_def,
      ← SecondKindMeridianSurface.normConnX_def, S.normConnX_linear hu₁ hv₀ hda hdb,
      S.frameN_linear_eq_zero_iff hu₁ hv₀] at hx
    have hda_val : deriv (fun s ↦ k₀ / (2 * S.f s)) u₁ =
        -(k₀ * deriv S.f u₁) / (2 * S.f u₁ ^ 2) := by
      have hsf1 : S.f u₁ ≠ 0 := S.f_ne_zero hu₁
      have hd := ((hasDerivAt_const u₁ k₀).fun_div
        ((S.differentiableAt_f hu₁).hasDerivAt.const_mul 2)
        (by positivity [S.pos_f u₁ hu₁])).deriv
      rw [hd]
      field_simp [hsf1]
      ring
    have hdb_val : deriv (fun s ↦ -(g₀ / (2 * S.f s))) u₁ =
        g₀ * deriv S.f u₁ / (2 * S.f u₁ ^ 2) := by
      have hsf1 : S.f u₁ ≠ 0 := S.f_ne_zero hu₁
      have hd := (((hasDerivAt_const u₁ g₀).fun_div
        ((S.differentiableAt_f hu₁).hasDerivAt.const_mul 2)
        (by positivity [S.pos_f u₁ hu₁])).fun_neg).deriv
      rw [hd]
      field_simp [hsf1]
      ring
    rw [hda_val, hdb_val, hdf u₁] at hx
    have hden : 2 * S.f u₁ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (S.f_ne_zero hu₁))
    rcases hne with h | h
    · have h0 := (div_eq_zero_iff.mp hx.1).resolve_right hden
      have hmul : k₀ * deriv S.f 1 = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hz | hz
      · exact h hz
      · exact ha_pos.ne' hz
    · rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hx.2).resolve_right hden) with hz | hz
      · exact h hz
      · exact ha_pos.ne' hz

/-- First kind witness `f(u) = u`, `g(u) = 0`, `κ ≡ 1` with `b - a² = 0`. -/
noncomputable def firstKindPNMZeroDiscWitness : FirstKindMeridianSurface :=
  firstKindLinearSurface (Ioi 0) isOpen_Ioi (convex_Ioi 0) ⟨1, mem_Ioi.mpr one_pos⟩
    1 0 1 0 1 (by norm_num) (by norm_num) (fun _ hu ↦ by linarith [mem_Ioi.mp hu])

theorem firstKindPNMZeroDiscWitness_I : firstKindPNMZeroDiscWitness.I = Ioi 0 := by rfl
theorem firstKindPNMZeroDiscWitness_J : firstKindPNMZeroDiscWitness.J = Set.univ := by rfl
theorem firstKindPNMZeroDiscWitness_deriv_f (u : ℝ) :
    deriv firstKindPNMZeroDiscWitness.f u = 1 := firstKindLinearSurface_deriv_f u
theorem firstKindPNMZeroDiscWitness_deriv_g (u : ℝ) :
    deriv firstKindPNMZeroDiscWitness.g u = 0 :=
  (firstKindLinearSurface_deriv_g u).trans (by norm_num)
theorem firstKindPNMZeroDiscWitness_kappa (v : ℝ) :
    firstKindPNMZeroDiscWitness.kappa v = 1 := firstKindLinearSurface_kappa v

theorem firstKindPNMZeroDiscWitness_props :
    firstKindPNMZeroDiscWitness.HasParallelNormMeanCurv ∧
      ¬ firstKindPNMZeroDiscWitness.HasParallelMeanCurv :=
  linear_firstKind_pnm_not_pmc firstKindPNMZeroDiscWitness firstKindPNMZeroDiscWitness_I
    (fun u ↦ (firstKindPNMZeroDiscWitness_deriv_f u).trans
      (firstKindPNMZeroDiscWitness_deriv_f 1).symm)
    (fun u ↦ (firstKindPNMZeroDiscWitness_deriv_g u).trans
      (firstKindPNMZeroDiscWitness_deriv_g 1).symm)
    (fun v ↦ (firstKindPNMZeroDiscWitness_kappa v).trans
      (firstKindPNMZeroDiscWitness_kappa 0).symm)
    (by rw [firstKindPNMZeroDiscWitness_deriv_f]; norm_num)
    (Or.inl (by rw [firstKindPNMZeroDiscWitness_kappa]; norm_num))

/-- First kind linear witness `κ ≡ 0`, `f(u) = (1/2) u`, `g(u) = (√3 / 2) u`. -/
noncomputable def firstKindPNMKappaZeroWitness : FirstKindMeridianSurface :=
  firstKindLinearSurface (Ioi 0) isOpen_Ioi (convex_Ioi 0) ⟨1, mem_Ioi.mpr one_pos⟩
    (1 / 2) 0 1 0 0 (by norm_num) (by norm_num) (fun _ hu ↦ by linarith [mem_Ioi.mp hu])

theorem firstKindPNMKappaZeroWitness_I : firstKindPNMKappaZeroWitness.I = Ioi 0 := by rfl
theorem firstKindPNMKappaZeroWitness_J : firstKindPNMKappaZeroWitness.J = Set.univ := by rfl
theorem firstKindPNMKappaZeroWitness_deriv_f (u : ℝ) :
    deriv firstKindPNMKappaZeroWitness.f u = 1 / 2 := firstKindLinearSurface_deriv_f u
theorem firstKindPNMKappaZeroWitness_deriv_g (u : ℝ) :
    deriv firstKindPNMKappaZeroWitness.g u = Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) :=
  (firstKindLinearSurface_deriv_g u).trans (one_mul _)
theorem firstKindPNMKappaZeroWitness_kappa (v : ℝ) :
    firstKindPNMKappaZeroWitness.kappa v = 0 := firstKindLinearSurface_kappa v

theorem firstKindPNMKappaZeroWitness_props :
    firstKindPNMKappaZeroWitness.HasParallelNormMeanCurv ∧
      ¬ firstKindPNMKappaZeroWitness.HasParallelMeanCurv :=
  linear_firstKind_pnm_not_pmc firstKindPNMKappaZeroWitness firstKindPNMKappaZeroWitness_I
    (fun u ↦ (firstKindPNMKappaZeroWitness_deriv_f u).trans
      (firstKindPNMKappaZeroWitness_deriv_f 1).symm)
    (fun u ↦ (firstKindPNMKappaZeroWitness_deriv_g u).trans
      (firstKindPNMKappaZeroWitness_deriv_g 1).symm)
    (fun v ↦ (firstKindPNMKappaZeroWitness_kappa v).trans
      (firstKindPNMKappaZeroWitness_kappa 0).symm)
    (by rw [firstKindPNMKappaZeroWitness_deriv_f]; norm_num)
    (Or.inr (by
      rw [firstKindPNMKappaZeroWitness_deriv_g]
      exact (Real.sqrt_pos.mpr (by norm_num)).ne'))

/-- First kind linear witness `f(u) = (√3 / 2) u`, `g(u) = (1/2) u`, `κ ≡ 1/2` (`c² = κ²`). -/
noncomputable def firstKindPNMEqualSqWitness : FirstKindMeridianSurface :=
  firstKindLinearSurface (Ioi 0) isOpen_Ioi (convex_Ioi 0) ⟨1, mem_Ioi.mpr one_pos⟩
    (Real.sqrt 3 / 2) 0 1 0 (1 / 2)
    (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
    (fun (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) ↦ by
      have hp : 0 < Real.sqrt 3 / 2 * u :=
        mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)) (mem_Ioi.mp hu)
      linarith)

theorem firstKindPNMEqualSqWitness_I : firstKindPNMEqualSqWitness.I = Ioi 0 := by rfl
theorem firstKindPNMEqualSqWitness_J : firstKindPNMEqualSqWitness.J = Set.univ := by rfl
theorem firstKindPNMEqualSqWitness_deriv_f (u : ℝ) :
    deriv firstKindPNMEqualSqWitness.f u = Real.sqrt 3 / 2 := firstKindLinearSurface_deriv_f u
theorem firstKindPNMEqualSqWitness_deriv_g (u : ℝ) :
    deriv firstKindPNMEqualSqWitness.g u = Real.sqrt (1 - (Real.sqrt 3 / 2) ^ 2) :=
  (firstKindLinearSurface_deriv_g u).trans (one_mul _)
theorem firstKindPNMEqualSqWitness_kappa (v : ℝ) :
    firstKindPNMEqualSqWitness.kappa v = 1 / 2 := firstKindLinearSurface_kappa v

theorem firstKindPNMEqualSqWitness_props :
    firstKindPNMEqualSqWitness.HasParallelNormMeanCurv ∧
      ¬ firstKindPNMEqualSqWitness.HasParallelMeanCurv :=
  linear_firstKind_pnm_not_pmc firstKindPNMEqualSqWitness firstKindPNMEqualSqWitness_I
    (fun u ↦ (firstKindPNMEqualSqWitness_deriv_f u).trans
      (firstKindPNMEqualSqWitness_deriv_f 1).symm)
    (fun u ↦ (firstKindPNMEqualSqWitness_deriv_g u).trans
      (firstKindPNMEqualSqWitness_deriv_g 1).symm)
    (fun v ↦ (firstKindPNMEqualSqWitness_kappa v).trans
      (firstKindPNMEqualSqWitness_kappa 0).symm)
    (by
      rw [firstKindPNMEqualSqWitness_deriv_f]
      exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))
    (Or.inl (by rw [firstKindPNMEqualSqWitness_kappa]; norm_num))

/-- Second kind witness `f(u) = u`, `g(u) = 0`, `κ ≡ 1` with `a² - b = 0`. -/
noncomputable def secondKindPNMZeroDiscWitness : SecondKindMeridianSurface :=
  secondKindLinearHorocycle (Ioi 0) isOpen_Ioi (convex_Ioi 0) ⟨1, mem_Ioi.mpr one_pos⟩
    1 0 1 0 (by norm_num) (by norm_num) (fun _ hu ↦ by linarith [mem_Ioi.mp hu])

theorem secondKindPNMZeroDiscWitness_I : secondKindPNMZeroDiscWitness.I = Ioi 0 := by rfl
theorem secondKindPNMZeroDiscWitness_J : secondKindPNMZeroDiscWitness.J = Set.univ := by rfl
theorem secondKindPNMZeroDiscWitness_deriv_f (u : ℝ) :
    deriv secondKindPNMZeroDiscWitness.f u = 1 := secondKindLinearHorocycle_deriv_f u
theorem secondKindPNMZeroDiscWitness_deriv_g (u : ℝ) :
    deriv secondKindPNMZeroDiscWitness.g u = 0 :=
  (secondKindLinearHorocycle_deriv_g u).trans (by norm_num)
theorem secondKindPNMZeroDiscWitness_kappa (v : ℝ) :
    secondKindPNMZeroDiscWitness.kappa v = 1 := secondKindLinearHorocycle_kappa v
theorem secondKindPNMZeroDiscWitness_kappaM (u : ℝ) :
    secondKindPNMZeroDiscWitness.kappaM u = 0 := secondKindLinearHorocycle_kappaM u

theorem secondKindPNMZeroDiscWitness_props :
    secondKindPNMZeroDiscWitness.HasParallelNormMeanCurv ∧
      ¬ secondKindPNMZeroDiscWitness.HasParallelMeanCurv :=
  linear_secondKind_pnm_not_pmc secondKindPNMZeroDiscWitness
    (fun u ↦ (secondKindPNMZeroDiscWitness_deriv_f u).trans
      (secondKindPNMZeroDiscWitness_deriv_f 1).symm)
    (fun u ↦ (secondKindPNMZeroDiscWitness_deriv_g u).trans
      (secondKindPNMZeroDiscWitness_deriv_g 1).symm)
    (fun v ↦ (secondKindPNMZeroDiscWitness_kappa v).trans
      (secondKindPNMZeroDiscWitness_kappa 0).symm)
    secondKindPNMZeroDiscWitness_kappaM
    (by rw [secondKindPNMZeroDiscWitness_deriv_f]; norm_num)
    (Or.inl (by rw [secondKindPNMZeroDiscWitness_kappa]; norm_num))

/-- Second kind linear witness `κ ≡ 0`, `f(u) = 2 u`, `g(u) = √3 u`. -/
noncomputable def secondKindPNMKappaZeroWitness : SecondKindMeridianSurface :=
  secondKindLinearGeodesic (Ioi 0) isOpen_Ioi (convex_Ioi 0) ⟨1, mem_Ioi.mpr one_pos⟩
    2 0 1 0 (by norm_num) (by norm_num) (fun _ hu ↦ by linarith [mem_Ioi.mp hu])

theorem secondKindPNMKappaZeroWitness_I : secondKindPNMKappaZeroWitness.I = Ioi 0 := by rfl
theorem secondKindPNMKappaZeroWitness_J : secondKindPNMKappaZeroWitness.J = Set.univ := by rfl
theorem secondKindPNMKappaZeroWitness_deriv_f (u : ℝ) :
    deriv secondKindPNMKappaZeroWitness.f u = 2 := secondKindLinearGeodesic_deriv_f u
theorem secondKindPNMKappaZeroWitness_deriv_g (u : ℝ) :
    deriv secondKindPNMKappaZeroWitness.g u = Real.sqrt (2 ^ 2 - 1) :=
  (secondKindLinearGeodesic_deriv_g u).trans (one_mul _)
theorem secondKindPNMKappaZeroWitness_kappa (v : ℝ) :
    secondKindPNMKappaZeroWitness.kappa v = 0 := secondKindLinearGeodesic_kappa v
theorem secondKindPNMKappaZeroWitness_kappaM (u : ℝ) :
    secondKindPNMKappaZeroWitness.kappaM u = 0 := secondKindLinearGeodesic_kappaM u

theorem secondKindPNMKappaZeroWitness_props :
    secondKindPNMKappaZeroWitness.HasParallelNormMeanCurv ∧
      ¬ secondKindPNMKappaZeroWitness.HasParallelMeanCurv :=
  linear_secondKind_pnm_not_pmc secondKindPNMKappaZeroWitness
    (fun u ↦ (secondKindPNMKappaZeroWitness_deriv_f u).trans
      (secondKindPNMKappaZeroWitness_deriv_f 1).symm)
    (fun u ↦ (secondKindPNMKappaZeroWitness_deriv_g u).trans
      (secondKindPNMKappaZeroWitness_deriv_g 1).symm)
    (fun v ↦ (secondKindPNMKappaZeroWitness_kappa v).trans
      (secondKindPNMKappaZeroWitness_kappa 0).symm)
    secondKindPNMKappaZeroWitness_kappaM
    (by rw [secondKindPNMKappaZeroWitness_deriv_f]; norm_num)
    (Or.inr (by
      rw [secondKindPNMKappaZeroWitness_deriv_g]
      exact (Real.sqrt_pos.mpr (by norm_num)).ne'))

/-- Second kind linear witness `f(u) = √2 u`, `g(u) = u`, `κ ≡ 1` (`c² = κ²`). -/
noncomputable def secondKindPNMEqualSqWitness : SecondKindMeridianSurface :=
  secondKindLinearHorocycle (Ioi 0) isOpen_Ioi (convex_Ioi 0) ⟨1, mem_Ioi.mpr one_pos⟩
    (Real.sqrt 2) 0 1 0 (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
    (fun (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) ↦ by
      have hp : 0 < Real.sqrt 2 * u :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num)) (mem_Ioi.mp hu)
      linarith)

theorem secondKindPNMEqualSqWitness_I : secondKindPNMEqualSqWitness.I = Ioi 0 := by rfl
theorem secondKindPNMEqualSqWitness_J : secondKindPNMEqualSqWitness.J = Set.univ := by rfl
theorem secondKindPNMEqualSqWitness_deriv_f (u : ℝ) :
    deriv secondKindPNMEqualSqWitness.f u = Real.sqrt 2 := secondKindLinearHorocycle_deriv_f u
theorem secondKindPNMEqualSqWitness_deriv_g (u : ℝ) :
    deriv secondKindPNMEqualSqWitness.g u = Real.sqrt ((Real.sqrt 2) ^ 2 - 1) :=
  (secondKindLinearHorocycle_deriv_g u).trans (one_mul _)
theorem secondKindPNMEqualSqWitness_kappa (v : ℝ) :
    secondKindPNMEqualSqWitness.kappa v = 1 := secondKindLinearHorocycle_kappa v
theorem secondKindPNMEqualSqWitness_kappaM (u : ℝ) :
    secondKindPNMEqualSqWitness.kappaM u = 0 := secondKindLinearHorocycle_kappaM u

theorem secondKindPNMEqualSqWitness_props :
    secondKindPNMEqualSqWitness.HasParallelNormMeanCurv ∧
      ¬ secondKindPNMEqualSqWitness.HasParallelMeanCurv :=
  linear_secondKind_pnm_not_pmc secondKindPNMEqualSqWitness
    (fun u ↦ (secondKindPNMEqualSqWitness_deriv_f u).trans
      (secondKindPNMEqualSqWitness_deriv_f 1).symm)
    (fun u ↦ (secondKindPNMEqualSqWitness_deriv_g u).trans
      (secondKindPNMEqualSqWitness_deriv_g 1).symm)
    (fun v ↦ (secondKindPNMEqualSqWitness_kappa v).trans
      (secondKindPNMEqualSqWitness_kappa 0).symm)
    secondKindPNMEqualSqWitness_kappaM
    (by rw [secondKindPNMEqualSqWitness_deriv_f]; exact Real.sqrt_pos.mpr (by norm_num))
    (Or.inl (by rw [secondKindPNMEqualSqWitness_kappa]; norm_num))

/-- Paper Theorem 9.1(ii) formula counterexample (unit-speed failure): for `a = 1`, `b = 0`,
`c = 1/2`, `g(t) = t² / 2 - t / 2` and `f(t) = √(1 - (t - 1/2)²) * (2 t - 1/2) / 4 +
arcsin(t - 1/2) / 2` fail `f'² + g'² = 1` at `t = 1`. -/
theorem thm91_paper_case2_not_unitSpeed :
    let f : ℝ → ℝ := fun t ↦
      Real.sqrt (1 - (t - 1 / 2) ^ 2) * (2 * t - 1 / 2) / 4 +
        (1 / 2 : ℝ) * Real.arcsin (t - 1 / 2)
    let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (1 / 2 : ℝ) * t
    deriv f 1 ^ 2 + deriv g 1 ^ 2 ≠ 1 := by
  intro f g
  have h1 : (1 - (1 - 1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 - (t - 1 / 2) ^ 2) (-1) 1 := by
    have h := (hasDerivAt_const 1 (1 : ℝ)).fun_sub
      (((hasDerivAt_id 1).sub_const (1 / 2 : ℝ)).pow 2)
    exact h.congr_deriv (by norm_num)
  have hd_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - (t - 1 / 2) ^ 2))
      (-(1 / Real.sqrt 3)) 1 := by
    have h := hd_inner.sqrt (by norm_num)
    refine h.congr_deriv ?_
    rw [h1, Real.sqrt_div (by norm_num), hs4]
    field_simp
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * t - 1 / 2) 2 1 := by
    have h := ((hasDerivAt_id 1).const_mul (2 : ℝ)).sub_const (1 / 2 : ℝ)
    exact h.congr_deriv (by norm_num)
  have hd_asin : HasDerivAt (fun t : ℝ ↦ Real.arcsin (t - 1 / 2)) (2 / Real.sqrt 3) 1 := by
    have h := (Real.hasDerivAt_arcsin (by norm_num) (by norm_num)).comp 1
      ((hasDerivAt_id 1).sub_const (1 / 2 : ℝ))
    dsimp only [Function.comp_def, id_eq] at h
    refine h.congr_deriv ?_
    rw [h1, Real.sqrt_div (by norm_num), hs4]
    field_simp
  have hdf1 : deriv f 1 = 11 / (8 * Real.sqrt 3) := by
    have hd := (((hd_sqrt.fun_mul hd_lin).div_const 4).fun_add
      (hd_asin.const_mul (1 / 2 : ℝ))).deriv
    rw [hd, h1, Real.sqrt_div (by norm_num), hs4]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hdg1 : deriv g 1 = 1 / 2 := by
    have hd := (((hasDerivAt_pow 2 (1 : ℝ)).div_const 2).fun_sub
      ((hasDerivAt_id 1).const_mul (1 / 2 : ℝ))).deriv
    exact hd.trans (by norm_num)
  rw [hdf1, hdg1, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Counterexample refuting the printed minus signs in Eq. `(4.10)`
(`\eqref{E:Eq-mer-derivative-2}`) for `∇̃_Y Y` and `∇̃_X N₂` and the Section 4 line 252 prose remark
describing the curve on `H^2(-1)` as timelike: evaluated on `secondKindSinhCoshWitness` at
`(u, v) = (1, 0)`. -/
theorem secondKind_derivative_signs_counterexample :
    let S := secondKindSinhCoshWitness
    S.covDerivY S.frameY 1 0 ≠
        -(deriv S.f 1 / S.f 1) • S.frameX 1 0 + (S.kappa 0 / S.f 1) • S.frameN1 1 0 -
          (deriv S.g 1 / S.f 1) • S.frameN2 1 0 ∧
      S.covDerivX S.frameN2 1 0 ≠ (-S.kappaM 1) • S.frameX 1 0 ∧
      e31Inner (deriv S.l 0) (deriv S.l 0) ≠ -1 := by
  intro S
  have h1I : (1 : ℝ) ∈ S.I := by rw [secondKindSinhCoshWitness_I]; exact mem_Ioi.mpr one_pos
  have h0J : (0 : ℝ) ∈ S.J := by rw [secondKindSinhCoshWitness_J]; exact mem_univ 0
  have hfr := S.r41Inner_frame h1I h0J
  have hdf : deriv S.f 1 = Real.cosh 1 := by
    rw [secondKindSinhCoshWitness_f]; exact (Real.hasDerivAt_sinh 1).deriv
  have hdg : deriv S.g 1 = Real.sinh 1 := by
    rw [secondKindSinhCoshWitness_g]; exact (Real.hasDerivAt_cosh 1).deriv
  have hd2f : deriv (deriv S.f) 1 = Real.sinh 1 := by
    have h : deriv S.f = Real.cosh := funext fun u ↦ by
      rw [secondKindSinhCoshWitness_f]; exact (Real.hasDerivAt_sinh u).deriv
    rw [h]; exact (Real.hasDerivAt_cosh 1).deriv
  have hd2g : deriv (deriv S.g) 1 = Real.cosh 1 := by
    have h : deriv S.g = Real.sinh := funext fun u ↦ by
      rw [secondKindSinhCoshWitness_g]; exact (Real.hasDerivAt_cosh u).deriv
    rw [h]; exact (Real.hasDerivAt_sinh 1).deriv
  have hkm : S.kappaM 1 = 1 := by
    rw [SecondKindMeridianSurface.kappaM_def, hdf, hd2g, hdg, hd2f]
    linear_combination Real.cosh_sq_sub_sinh_sq 1
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hdot := congrArg (fun w ↦ r41Inner w (S.frameX 1 0)) heq
    rw [S.covDerivY_Y_eq h1I h0J] at hdot
    simp only [r41Inner_sub_left, r41Inner_add_left, r41Inner_smul_left, hfr.1,
      r41Inner_comm (S.frameN1 1 0), r41Inner_comm (S.frameN2 1 0),
      hfr.2.2.1, hfr.2.2.2.1] at hdot
    have hpos : 0 < deriv S.f 1 / S.f 1 := by
      rw [hdf, secondKindSinhCoshWitness_f]
      exact div_pos (Real.cosh_pos 1) (Real.sinh_pos_iff.mpr one_pos)
    linarith
  · intro heq
    have hdot := congrArg (fun w ↦ r41Inner w (S.frameX 1 0)) heq
    rw [S.covDerivX_N2_eq h1I, r41Inner_smul_left, r41Inner_smul_left, hfr.1, hkm] at hdot
    norm_num at hdot
  · rw [S.unitSpacelike_l 0 h0J]; norm_num

/-- Counterexample refuting `∇̃_X N₂ = 0` when `κ ≡ 0` printed in Remark 4.3(i) (line 406) and
Remark 4.6(i) (line 560): both `firstKindCircleWitness` and `secondKindSinhCoshWitness` have
`κ ≡ 0` yet `∇̃_X N₂ ≠ 0`. -/
theorem remark43_remark46_covDerivX_N2_counterexample :
    (∀ v ∈ firstKindCircleWitness.J, firstKindCircleWitness.kappa v = 0) ∧
      firstKindCircleWitness.covDerivX firstKindCircleWitness.frameN2 (Real.pi / 4) 0 ≠ 0 ∧
      (∀ v ∈ secondKindSinhCoshWitness.J, secondKindSinhCoshWitness.kappa v = 0) ∧
      secondKindSinhCoshWitness.covDerivX secondKindSinhCoshWitness.frameN2 1 0 ≠ 0 := by
  refine ⟨fun v _ ↦ firstKindCircleWitness_kappa v, ?_,
    fun v _ ↦ secondKindSinhCoshWitness_kappa v, ?_⟩
  · intro h0
    let S := firstKindCircleWitness
    have hu : Real.pi / 4 ∈ S.I := by
      rw [firstKindCircleWitness_I, mem_Ioo]; constructor <;> linarith [Real.pi_pos]
    have hv : (0 : ℝ) ∈ S.J := by rw [firstKindCircleWitness_J]; exact mem_univ 0
    have hdot := congrArg (fun w ↦ r41Inner w (S.frameX (Real.pi / 4) 0)) h0
    rw [S.covDerivX_N2_eq hu, r41Inner_smul_left, r41Inner_zero_left,
      (S.r41Inner_frame hu hv).1, mul_one] at hdot
    have hdf : deriv S.f = Real.cos := funext fun u ↦ by
      rw [firstKindCircleWitness_f]; exact (Real.hasDerivAt_sin u).deriv
    have hdg : deriv S.g = fun u ↦ -Real.sin u := funext fun u ↦ by
      rw [firstKindCircleWitness_g]; exact (Real.hasDerivAt_cos u).deriv
    have hkm : S.kappaM (Real.pi / 4) = -1 := by
      rw [FirstKindMeridianSurface.kappaM_def, hdf, hdg,
        (Real.hasDerivAt_cos (Real.pi / 4)).deriv,
        (Real.hasDerivAt_sin (Real.pi / 4)).fun_neg.deriv]
      linear_combination -Real.cos_sq_add_sin_sq (Real.pi / 4)
    rw [hkm] at hdot
    norm_num at hdot
  · intro h0
    let S := secondKindSinhCoshWitness
    have hu : (1 : ℝ) ∈ S.I := by rw [secondKindSinhCoshWitness_I]; exact mem_Ioi.mpr one_pos
    have hv : (0 : ℝ) ∈ S.J := by rw [secondKindSinhCoshWitness_J]; exact mem_univ 0
    have hdot := congrArg (fun w ↦ r41Inner w (S.frameX 1 0)) h0
    rw [S.covDerivX_N2_eq hu, r41Inner_smul_left, r41Inner_zero_left,
      (S.r41Inner_frame hu hv).1] at hdot
    have hdf : deriv S.f = Real.cosh := funext fun u ↦ by
      rw [secondKindSinhCoshWitness_f]; exact (Real.hasDerivAt_sinh u).deriv
    have hdg : deriv S.g = Real.sinh := funext fun u ↦ by
      rw [secondKindSinhCoshWitness_g]; exact (Real.hasDerivAt_cosh u).deriv
    have hkm : S.kappaM 1 = 1 := by
      rw [SecondKindMeridianSurface.kappaM_def, hdf, hdg,
        (Real.hasDerivAt_sinh 1).deriv, (Real.hasDerivAt_cosh 1).deriv]
      linear_combination Real.cosh_sq_sub_sinh_sq 1
    rw [hkm] at hdot
    norm_num at hdot

end ConcreteWitnesses

end Papers.arxiv_2605_29037
