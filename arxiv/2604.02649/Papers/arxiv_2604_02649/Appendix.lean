module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergi Burniol Clotet, Françoise Dal'Bo,
   Sergio Herrero Vila, "Bellis strong stable sets on infinite hyperbolic surfaces",
   arXiv:2604.02649, https://arxiv.org/abs/2604.02649. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Papers.arxiv_2604_02649.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
public import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
public import TauCeti.Geometry.Euclidean.Circle

import Mathlib.Analysis.Complex.Circle
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences

/-!
# Equivalence of Strong-Stable Sets for the Metrics $d_1$ and $d_2$ (Appendix A)

Formalizes Appendix A of Burniol Clotet, Dal'Bo, and Herrero Vila
(`arXiv:2604.02649`):

* Oriented angles `orientedAngle` between unit tangent vectors at the same basepoint via the
  homeomorphism `pslRotHomeomorph` identifying `Real.Angle` with the stabilizer of $i$ in
  $\mathrm{PSL}(2, \mathbb{R})$.
* The connecting unit tangent vector `connectingVector` ($C_{\tilde v, \tilde w}$), oriented
  angles `angleAlpha` ($\alpha_{\tilde v, \tilde w}$) and `angleBeta`
  ($\beta_{\tilde v, \tilde w}$), and the Sasaki-type metric `distTwo` ($d_2$) on
  $T^1\mathbb{H}^2$ together with its quotient `surfDistTwo` on
  $T^1 S = \Gamma \backslash T^1\mathbb{H}^2$ and strong-stable set `strongStableSetTwo`
  ($W_{d_2}^{ss}(u)$).
* **Proposition 15** (`tendsto_distOne_iff_tendsto_distTwo`):
  $\lim_{t \to +\infty} d_1(\tilde u_0, \tilde v_t) = 0 \iff
  \lim_{t \to +\infty} d_2(\tilde u_0, \tilde v_t) = 0$.
* **Theorem 14** (`strongStableSet_eq_strongStableSetTwo`):
  $W_{d_1}^{ss}(u) = W_{d_2}^{ss}(u)$ for every subgroup $\Gamma \le \mathrm{PSL}(2, \mathbb{R})$
  and every $u \in T^1 S$.

## Main declarations

* `Papers.arxiv_2604_02649.pslRot`, `Papers.arxiv_2604_02649.pslRotHomeomorph`,
  `Papers.arxiv_2604_02649.orientedAngle`
* `Papers.arxiv_2604_02649.connectingVector`, `Papers.arxiv_2604_02649.angleAlpha`,
  `Papers.arxiv_2604_02649.angleBeta`
* `Papers.arxiv_2604_02649.distTwo`, `Papers.arxiv_2604_02649.surfDistTwo`,
  `Papers.arxiv_2604_02649.strongStableSetTwo`
* `Papers.arxiv_2604_02649.tendsto_distOne_iff_tendsto_distTwo`
* `Papers.arxiv_2604_02649.strongStableSet_eq_strongStableSetTwo`

## Source correspondence

* `STRONG_STABLE_SETS.tex` (`arXiv:2604.02649`, Appendix A):
  - Connecting vector $C_{\tilde v, \tilde w}$, angles $\alpha_{\tilde v, \tilde w}$,
    $\beta_{\tilde v, \tilde w}$, distance $d_2$, quotient $d_2$, and $W_{d_2}^{ss}(u)$
    (`STRONG_STABLE_SETS.tex:1733-1774`): `connectingVector`, `angleAlpha`, `angleBeta`,
    `distTwo`, `surfDistTwo`, `strongStableSetTwo`.
  - Theorem 14 (`STRONG_STABLE_SETS.tex:1776-1780`, ):
    `strongStableSet_eq_strongStableSetTwo`.
  - Proposition 15 (`STRONG_STABLE_SETS.tex:1784-1798`, ):
    `tendsto_distOne_iff_tendsto_distTwo`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups Real

namespace Papers.arxiv_2604_02649

open Matrix.ProjectiveSpecialLinearGroup (eq_one_of_smul_eq_self_of_smul_eq_self
  exists_rotation_eq_of_smul_I_eq_I mk_eq_mk_iff)
open Matrix.SpecialLinearGroup (coe_rotation continuous_rotation dilation dilation_add dilation_inv
  dilation_zero rotation rotation_add rotation_inv rotation_zero)
open TauCeti.UpperHalfPlane (exists_geodesicLine_zero_eq_and_dist_eq
  geodesicLine geodesicLine_def geodesicLine_mul_pslS
  geodesicLine_one_apply geodesicLine_zero rotation_smul_I smul_geodesicLine)

/-- Homeomorphism between the unit circle and `Real.Angle`. -/
@[expose] def circleToAngleHomeomorph : Circle ≃ₜ Real.Angle :=
  (TauCeti.circleSphereHomeomorph.trans TauCeti.EuclideanSpace.sphereHomeomorphCircle).symm

/-! ### 1. Rotations Around `i` and Oriented Angles on `T¹ℍ²` -/

private lemma pslMk_rotation_zsmul_pi (n : ℤ) :
    ((rotation (n * Real.pi) : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
  rw [← QuotientGroup.mk_one, mk_eq_mk_iff]
  have hsin : Real.sin (n * Real.pi) = 0 := Real.sin_int_mul_pi n
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have hcast : ((k + k : ℤ) : ℝ) * Real.pi = ((k : ℝ) + (k : ℝ)) * Real.pi := by
      push_cast
      rfl
    have harg : ((k : ℝ) + (k : ℝ)) * Real.pi = k * (2 * Real.pi) := by ring
    have hcos : Real.cos (((k : ℝ) + (k : ℝ)) * Real.pi) = 1 := by
      rw [harg]
      exact Real.cos_int_mul_two_pi k
    have hsin' : Real.sin (((k : ℝ) + (k : ℝ)) * Real.pi) = 0 := by
      rw [← hcast]
      exact hsin
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_rotation, hcos, hsin']
  · right
    have hcast : ((2 * k + 1 : ℤ) : ℝ) * Real.pi = (2 * (k : ℝ) + 1) * Real.pi := by
      push_cast
      rfl
    have harg : (2 * (k : ℝ) + 1) * Real.pi = k * (2 * Real.pi) + Real.pi := by ring
    have hcos : Real.cos ((2 * (k : ℝ) + 1) * Real.pi) = -1 := by
      rw [harg]
      exact Real.cos_int_mul_two_pi_add_pi k
    have hsin' : Real.sin ((2 * (k : ℝ) + 1) * Real.pi) = 0 := by
      rw [← hcast]
      exact hsin
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_rotation, hcos, hsin']

/-- Rotation by $\theta \in \mathbb{R} / 2\pi\mathbb{Z}$ around $i \in \mathbb{H}^2$, realized as
the image of `Matrix.SpecialLinearGroup.rotation (θ / 2)` in $\mathrm{PSL}(2, \mathbb{R})$. -/
@[expose] def pslRot (θ : Real.Angle) : PSL(2, ℝ) :=
  Quotient.liftOn' θ (fun x : ℝ ↦ ((rotation (x / 2) : SL(2, ℝ)) : PSL(2, ℝ))) fun x y hxy ↦ by
    have h0 : ((x - y : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, sub_eq_zero]
      exact Quotient.sound hxy
    obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp h0
    have hsplit : x / 2 = y / 2 + n * Real.pi := by
      have : x - y = n * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hn.symm
      linarith
    simp only [hsplit, rotation_add, QuotientGroup.mk_mul, pslMk_rotation_zsmul_pi, mul_one]

@[simp]
theorem pslRot_coe (x : ℝ) :
    pslRot (x : Real.Angle) = ((rotation (x / 2) : SL(2, ℝ)) : PSL(2, ℝ)) := rfl

@[simp]
theorem pslRot_zero : pslRot 0 = 1 := by
  change pslRot ((0 : ℝ) : Real.Angle) = 1
  rw [pslRot_coe, zero_div, rotation_zero, QuotientGroup.mk_one]

theorem pslRot_add (θ₁ θ₂ : Real.Angle) : pslRot (θ₁ + θ₂) = pslRot θ₁ * pslRot θ₂ := by
  induction θ₁ using Real.Angle.induction_on
  induction θ₂ using Real.Angle.induction_on
  rw [← Real.Angle.coe_add, pslRot_coe, pslRot_coe, pslRot_coe, add_div, rotation_add,
    QuotientGroup.mk_mul]

theorem pslRot_neg (θ : Real.Angle) : pslRot (-θ) = (pslRot θ)⁻¹ := by
  induction θ using Real.Angle.induction_on with | h x =>
  rw [← Real.Angle.coe_neg, pslRot_coe, pslRot_coe, ← QuotientGroup.mk_inv, neg_div, rotation_inv]

theorem pslRot_sub (θ₁ θ₂ : Real.Angle) : pslRot (θ₁ - θ₂) = pslRot θ₁ * (pslRot θ₂)⁻¹ := by
  rw [sub_eq_add_neg, pslRot_add, pslRot_neg]

@[simp]
theorem pslRot_smul_I (θ : Real.Angle) : pslRot θ • UpperHalfPlane.I = UpperHalfPlane.I := by
  induction θ using Real.Angle.induction_on with | h x =>
  rw [pslRot_coe, UpperHalfPlane.pslMk_smul]
  exact rotation_smul_I (x / 2)

theorem pslRot_injective : Function.Injective pslRot := by
  intro θ₁ θ₂ h
  have h0 : pslRot (θ₁ - θ₂) = 1 := by
    rw [pslRot_sub, h, mul_inv_cancel]
  induction hdiff : θ₁ - θ₂ using Real.Angle.induction_on with | h x =>
  rw [hdiff, pslRot_coe, ← QuotientGroup.mk_one, mk_eq_mk_iff] at h0
  have hsin : Real.sin (x / 2) = 0 := by
    rcases h0 with h0 | h0
    · have := congrArg (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h0
      simpa [coe_rotation] using this.symm
    · have := congrArg (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h0
      simpa [coe_rotation] using this.symm
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hx0 : (x : Real.Angle) = 0 := by
    rw [Real.Angle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    linarith
  rw [hx0] at hdiff
  exact sub_eq_zero.mp hdiff

theorem continuous_pslRot : Continuous pslRot :=
  (continuous_quotient_mk'.comp
    (continuous_rotation.comp (continuous_id.div_const 2))).quotient_liftOn' _

theorem pslRot_surjective_stabilizer {q : PSL(2, ℝ)}
    (hq : q • UpperHalfPlane.I = UpperHalfPlane.I) :
    ∃ θ : Real.Angle, pslRot θ = q := by
  obtain ⟨φ, rfl⟩ := exists_rotation_eq_of_smul_I_eq_I hq
  refine ⟨((2 * φ : ℝ) : Real.Angle), ?_⟩
  rw [pslRot_coe]
  ring_nf

/-- Homeomorphism identifying `Real.Angle` with the stabilizer of $i$ in
$\mathrm{PSL}(2, \mathbb{R})$ via $\theta \mapsto \overline{\mathrm{rotation}(\theta / 2)}$. -/
@[expose] def pslRotHomeomorph :
    Real.Angle ≃ₜ {q : PSL(2, ℝ) | q • UpperHalfPlane.I = UpperHalfPlane.I} :=
  circleToAngleHomeomorph.symm.trans
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun z : Circle ↦ ⟨pslRot (circleToAngleHomeomorph z),
          pslRot_smul_I (circleToAngleHomeomorph z)⟩)
        ⟨fun z₁ z₂ h ↦ circleToAngleHomeomorph.injective
          (pslRot_injective (Subtype.ext_iff.mp h)),
         fun ⟨_, hq⟩ ↦
          let ⟨θ, hθ⟩ := pslRot_surjective_stabilizer hq
          ⟨circleToAngleHomeomorph.symm θ, Subtype.ext (by simp [hθ])⟩⟩)
      ((continuous_pslRot.comp circleToAngleHomeomorph.continuous).subtype_mk fun z ↦
        pslRot_smul_I (circleToAngleHomeomorph z)))

private lemma pslRot_eq_zero_of_smul_geodesicLine_one {θ : Real.Angle}
    (h : pslRot θ • geodesicLine (1 : PSL(2, ℝ)) 1 = geodesicLine (1 : PSL(2, ℝ)) 1) :
    θ = 0 := by
  have hne : geodesicLine (1 : PSL(2, ℝ)) 1 ≠ UpperHalfPlane.I := by
    intro heq
    have him := congrArg UpperHalfPlane.im heq
    simp only [geodesicLine_one_apply, UpperHalfPlane.mk_im, UpperHalfPlane.I_im] at him
    rw [Real.exp_eq_one_iff] at him
    exact one_ne_zero him
  have h1 : pslRot θ = 1 :=
    eq_one_of_smul_eq_self_of_smul_eq_self (pslRot_smul_I θ) h hne
  exact pslRot_injective (h1.trans pslRot_zero.symm)

private lemma pslRot_pi_eq_pslS : pslRot Real.pi = TauCeti.pslS := by
  rw [pslRot_coe]
  exact Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two

private lemma mul_pslRot_pi_mul_dilation (g : PSL(2, ℝ)) (s : ℝ) :
    g * pslRot Real.pi * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) =
      g * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) * pslRot Real.pi := by
  have hconj :
      pslRot Real.pi * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) =
        ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) * pslRot Real.pi := by
    have hmat : rotation (Real.pi / 2) * dilation s = dilation (-s) * rotation (Real.pi / 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [coe_rotation, Matrix.SpecialLinearGroup.coe_dilation, Real.cos_pi_div_two,
          Real.sin_pi_div_two, neg_div]
    rw [pslRot_pi_eq_pslS, ← Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two,
      ← QuotientGroup.mk_mul, hmat, QuotientGroup.mk_mul]
  simp only [mul_assoc, hconj]

/-- When `v` and `w` share the same basepoint, `v⁻¹ * w` fixes `UpperHalfPlane.I`. -/
theorem inv_mul_smul_I_of_basepoint_eq {v w : PSL(2, ℝ)} (h : basepoint v = basepoint w) :
    (v⁻¹ * w) • UpperHalfPlane.I = UpperHalfPlane.I := by
  rw [mul_smul, ← basepoint_eq_smul_I, ← h, basepoint_eq_smul_I, inv_smul_smul]

/-- The oriented angle $\widehat{(\tilde v, \tilde w)} \in \mathbb{R} / 2\pi\mathbb{Z}$ from
$\tilde v$ to $\tilde w$ when $\tilde v(0) = \tilde w(0)$ (defaulting to $0$ otherwise). -/
@[expose] def orientedAngle (v w : PSL(2, ℝ)) : Real.Angle :=
  @dite _ (basepoint v = basepoint w) (Classical.propDecidable _)
    (fun h ↦ (pslRot_surjective_stabilizer (inv_mul_smul_I_of_basepoint_eq h)).choose)
    (fun _ ↦ 0)

@[simp]
theorem pslRot_orientedAngle {v w : PSL(2, ℝ)} (h : basepoint v = basepoint w) :
    pslRot (orientedAngle v w) = v⁻¹ * w := by
  rw [orientedAngle, dite_eq_left h]
  exact (pslRot_surjective_stabilizer (inv_mul_smul_I_of_basepoint_eq h)).choose_spec

theorem mul_pslRot_orientedAngle {v w : PSL(2, ℝ)} (h : basepoint v = basepoint w) :
    v * pslRot (orientedAngle v w) = w := by
  rw [pslRot_orientedAngle h, mul_inv_cancel_left]

@[simp]
theorem orientedAngle_mul_pslRot (v : PSL(2, ℝ)) (θ : Real.Angle) :
    orientedAngle v (v * pslRot θ) = θ := by
  have hbase : basepoint v = basepoint (v * pslRot θ) := by
    rw [basepoint_mul, basepoint_eq_smul_I (pslRot θ), pslRot_smul_I, ← basepoint_eq_smul_I]
  apply pslRot_injective
  rw [pslRot_orientedAngle hbase, inv_mul_cancel_left]

@[simp]
theorem orientedAngle_self (v : PSL(2, ℝ)) : orientedAngle v v = 0 := by
  apply pslRot_injective
  rw [pslRot_orientedAngle rfl, inv_mul_cancel, pslRot_zero]

theorem orientedAngle_symm {v w : PSL(2, ℝ)} (h : basepoint v = basepoint w) :
    orientedAngle w v = -orientedAngle v w := by
  apply pslRot_injective
  rw [pslRot_orientedAngle h.symm, pslRot_neg, pslRot_orientedAngle h, mul_inv_rev, inv_inv]

theorem orientedAngle_add {u v w : PSL(2, ℝ)}
    (huv : basepoint u = basepoint v) (hvw : basepoint v = basepoint w) :
    orientedAngle u v + orientedAngle v w = orientedAngle u w := by
  apply pslRot_injective
  rw [pslRot_add, pslRot_orientedAngle huv, pslRot_orientedAngle hvw,
    pslRot_orientedAngle (huv.trans hvw), mul_assoc, mul_inv_cancel_left]

@[simp]
theorem orientedAngle_mul_left (g v w : PSL(2, ℝ)) :
    orientedAngle (g * v) (g * w) = orientedAngle v w := by
  by_cases h : basepoint v = basepoint w
  · have hg : basepoint (g * v) = basepoint (g * w) := by
      simp [basepoint_mul, h]
    apply pslRot_injective
    rw [pslRot_orientedAngle hg, pslRot_orientedAngle h, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]
  · have hg : basepoint (g * v) ≠ basepoint (g * w) := by
      simp only [basepoint_mul, ne_eq]
      intro heq
      exact h ((MulAction.injective g) heq)
    rw [orientedAngle, dite_eq_right hg, orientedAngle, dite_eq_right h]

/-! ### 2. Connecting Unit Tangent Vector `C_{v, w}` and Angles `α_{v, w}`, `β_{v, w}` -/

/-- The unit tangent vector $C_{\tilde v, \tilde w} \in T^1\mathbb{H}^2$ based at $\tilde v(0)$
pointing along the geodesic ray through $\tilde w(0)$ when $\tilde v(0) \neq \tilde w(0)$, and
equal to $\tilde v$ when $\tilde v(0) = \tilde w(0)$. -/
@[expose] def connectingVector (v w : PSL(2, ℝ)) : PSL(2, ℝ) :=
  @dite _ (basepoint v = basepoint w) (Classical.propDecidable _)
    (fun _ ↦ v)
    (fun _ ↦ (exists_geodesicLine_zero_eq_and_dist_eq (basepoint v) (basepoint w)).choose)

theorem connectingVector_of_basepoint_eq {v w : PSL(2, ℝ)} (h : basepoint v = basepoint w) :
    connectingVector v w = v :=
  dite_eq_left h

@[simp]
theorem basepoint_connectingVector (v w : PSL(2, ℝ)) :
    basepoint (connectingVector v w) = basepoint v := by
  by_cases h : basepoint v = basepoint w
  · rw [connectingVector_of_basepoint_eq h]
  · rw [connectingVector, dite_eq_right h, basepoint_def]
    exact (exists_geodesicLine_zero_eq_and_dist_eq (basepoint v) (basepoint w)).choose_spec.1

@[simp]
theorem geodesicLine_connectingVector_dist (v w : PSL(2, ℝ)) :
    geodesicLine (connectingVector v w) (dist (basepoint v) (basepoint w)) = basepoint w := by
  by_cases h : basepoint v = basepoint w
  · rw [connectingVector_of_basepoint_eq h]
    nth_rw 1 [h]
    rw [dist_self, ← basepoint_def]
    exact h
  · rw [connectingVector, dite_eq_right h]
    exact (exists_geodesicLine_zero_eq_and_dist_eq (basepoint v) (basepoint w)).choose_spec.2

theorem basepoint_geodesicFlow_dist_connectingVector (v w : PSL(2, ℝ)) :
    basepoint (geodesicFlow (dist (basepoint v) (basepoint w)) (connectingVector v w)) =
      basepoint w := by
  rw [basepoint_geodesicFlow, geodesicLine_connectingVector_dist]

/-- Uniqueness of the connecting unit tangent vector when $\tilde v(0) \neq \tilde w(0)$. -/
theorem eq_connectingVector {v w c : PSL(2, ℝ)} (hvw : basepoint v ≠ basepoint w)
    (hc0 : basepoint c = basepoint v)
    (hcs : geodesicLine c (dist (basepoint v) (basepoint w)) = basepoint w) :
    c = connectingVector v w := by
  set c₀ := connectingVector v w
  have hc₀0 : basepoint c₀ = basepoint v := basepoint_connectingVector v w
  have hc₀s : geodesicLine c₀ (dist (basepoint v) (basepoint w)) = basepoint w :=
    geodesicLine_connectingVector_dist v w
  set s := dist (basepoint v) (basepoint w)
  have hs : s ≠ 0 := dist_ne_zero.mpr hvw
  have hfixI : (c₀⁻¹ * c) • UpperHalfPlane.I = UpperHalfPlane.I :=
    inv_mul_smul_I_of_basepoint_eq (hc₀0.trans hc0.symm)
  set p := geodesicLine (1 : PSL(2, ℝ)) s
  have hpI : p ≠ UpperHalfPlane.I := by
    intro heq
    have him := congrArg UpperHalfPlane.im heq
    simp only [p, geodesicLine_one_apply, UpperHalfPlane.mk_im, UpperHalfPlane.I_im] at him
    rw [Real.exp_eq_one_iff] at him
    exact hs him
  have hfixp : (c₀⁻¹ * c) • p = p := by
    have hcp : c • p = geodesicLine c s := by
      rw [smul_geodesicLine, mul_one]
    have hc₀p : c₀ • p = geodesicLine c₀ s := by
      rw [smul_geodesicLine, mul_one]
    rw [mul_smul, hcp, hcs, ← hc₀s, ← hc₀p, inv_smul_smul]
  have h1 : c₀⁻¹ * c = 1 := eq_one_of_smul_eq_self_of_smul_eq_self hfixI hfixp hpI
  exact (inv_mul_eq_one.mp h1).symm

@[simp]
theorem connectingVector_mul_left (g v w : PSL(2, ℝ)) :
    connectingVector (g * v) (g * w) = g * connectingVector v w := by
  by_cases h : basepoint v = basepoint w
  · have hg : basepoint (g * v) = basepoint (g * w) := by
      simp [basepoint_mul, h]
    rw [connectingVector_of_basepoint_eq hg, connectingVector_of_basepoint_eq h]
  · have hg : basepoint (g * v) ≠ basepoint (g * w) := by
      simp only [basepoint_mul, ne_eq]
      intro heq
      exact h ((MulAction.injective g) heq)
    refine (eq_connectingVector hg ?_ ?_).symm
    · rw [basepoint_mul, basepoint_connectingVector, basepoint_mul]
    · rw [basepoint_mul, basepoint_mul, (isometry_smul ℍ g).dist_eq, ← smul_geodesicLine,
        geodesicLine_connectingVector_dist]

theorem connectingVector_symm {v w : PSL(2, ℝ)} (hvw : basepoint v ≠ basepoint w) :
    connectingVector w v =
      geodesicFlow (dist (basepoint v) (basepoint w)) (connectingVector v w) * pslRot Real.pi := by
  refine (eq_connectingVector hvw.symm ?_ ?_).symm
  · have hbase :
        basepoint (geodesicFlow (dist (basepoint v) (basepoint w)) (connectingVector v w)) =
          basepoint w :=
      basepoint_geodesicFlow_dist_connectingVector v w
    rw [basepoint_mul, basepoint_eq_smul_I (pslRot Real.pi), pslRot_smul_I,
      ← basepoint_eq_smul_I, hbase]
  · rw [pslRot_pi_eq_pslS, geodesicLine_mul_pslS, dist_comm, geodesicLine_geodesicFlow,
      add_neg_cancel, ← basepoint_def, basepoint_connectingVector]

/-- The oriented angle $\alpha_{\tilde v, \tilde w} = \widehat{(C_{\tilde v, \tilde w}, \tilde v)}
\in \mathbb{R} / 2\pi\mathbb{Z}$. -/
@[expose] def angleAlpha (v w : PSL(2, ℝ)) : Real.Angle :=
  orientedAngle (connectingVector v w) v

/-- Definitional unfolding of `angleAlpha`. -/
theorem angleAlpha_def (v w : PSL(2, ℝ)) :
    angleAlpha v w = orientedAngle (connectingVector v w) v := rfl

@[simp]
theorem angleAlpha_mul_left (g v w : PSL(2, ℝ)) :
    angleAlpha (g * v) (g * w) = angleAlpha v w := by
  simp [angleAlpha_def]

theorem angleAlpha_of_basepoint_eq {v w : PSL(2, ℝ)} (h : basepoint v = basepoint w) :
    angleAlpha v w = 0 := by
  simp [angleAlpha_def, connectingVector_of_basepoint_eq h]

/-- The oriented angle $\beta_{\tilde v, \tilde w} =
\widehat{(g_s(C_{\tilde v, \tilde w}), \tilde w)} \in \mathbb{R} / 2\pi\mathbb{Z}$, where
$s = d(\tilde v(0), \tilde w(0))$. -/
@[expose] def angleBeta (v w : PSL(2, ℝ)) : Real.Angle :=
  orientedAngle (geodesicFlow (dist (basepoint v) (basepoint w)) (connectingVector v w)) w

/-- Definitional unfolding of `angleBeta`. -/
theorem angleBeta_def (v w : PSL(2, ℝ)) :
    angleBeta v w =
      orientedAngle (geodesicFlow (dist (basepoint v) (basepoint w)) (connectingVector v w)) w :=
  rfl

@[simp]
theorem angleBeta_mul_left (g v w : PSL(2, ℝ)) :
    angleBeta (g * v) (g * w) = angleBeta v w := by
  simp [angleBeta_def, (isometry_smul ℍ g).dist_eq, ← mul_geodesicFlow]

theorem angleBeta_of_basepoint_eq {v w : PSL(2, ℝ)} (h : basepoint v = basepoint w) :
    angleBeta v w = orientedAngle v w := by
  simp [angleBeta_def, connectingVector_of_basepoint_eq h, h]

/-- Polar-Cartan factorization of any $\tilde v \in T^1\mathbb{H}^2$ relative to $\tilde u_0$:
$\tilde v = \mathrm{rot}(-\alpha_{\tilde u_0, \tilde v}) \cdot \mathrm{dilation}(s) \cdot
\mathrm{rot}(\beta_{\tilde u_0, \tilde v})$ with $s = d(\tilde u_0(0), \tilde v(0))$. -/
theorem eq_pslRot_mul_dilation_mul_pslRot (v : PSL(2, ℝ)) :
    v =
      pslRot (-angleAlpha tildeU0 v) *
        ((dilation (dist (basepoint tildeU0) (basepoint v)) : SL(2, ℝ)) : PSL(2, ℝ)) *
        pslRot (angleBeta tildeU0 v) := by
  set c := connectingVector tildeU0 v
  set s := dist (basepoint tildeU0) (basepoint v)
  have hc_base : basepoint c = basepoint tildeU0 := basepoint_connectingVector tildeU0 v
  have hc_eq : c = pslRot (-angleAlpha tildeU0 v) := by
    have h1 : c * pslRot (angleAlpha tildeU0 v) = tildeU0 :=
      mul_pslRot_orientedAngle hc_base
    rw [tildeU0_def] at h1
    rw [pslRot_neg]
    exact eq_inv_of_mul_eq_one_left h1
  have hgs_base : basepoint (geodesicFlow s c) = basepoint v :=
    basepoint_geodesicFlow_dist_connectingVector tildeU0 v
  have hv_eq : geodesicFlow s c * pslRot (angleBeta tildeU0 v) = v :=
    mul_pslRot_orientedAngle hgs_base
  conv_lhs => rw [← hv_eq]
  rw [geodesicFlow_def, hc_eq]

/-! ### 3. Distance `d₂` on `T¹ℍ²`, Quotient Distance on `T¹S`, and `W_{d₂}^{ss}(u)` -/

/-- The distance $d_2(\tilde v, \tilde w) := d(\tilde v(0), \tilde w(0)) +
d(\alpha_{\tilde v, \tilde w}, \beta_{\tilde v, \tilde w})$ on $T^1\mathbb{H}^2$. -/
@[expose] def distTwo (v w : PSL(2, ℝ)) : ℝ :=
  dist (basepoint v) (basepoint w) + dist (angleAlpha v w) (angleBeta v w)

/-- Definitional unfolding of `distTwo`. -/
theorem distTwo_def (v w : PSL(2, ℝ)) :
    distTwo v w = dist (basepoint v) (basepoint w) + dist (angleAlpha v w) (angleBeta v w) :=
  rfl

theorem distTwo_of_basepoint_eq {v w : PSL(2, ℝ)} (h : basepoint v = basepoint w) :
    distTwo v w = dist (0 : Real.Angle) (orientedAngle v w) := by
  rw [distTwo_def, h, dist_self, zero_add, angleAlpha_of_basepoint_eq h,
    angleBeta_of_basepoint_eq h]

theorem distTwo_nonneg (v w : PSL(2, ℝ)) : 0 ≤ distTwo v w :=
  add_nonneg dist_nonneg dist_nonneg

@[simp]
theorem distTwo_self (v : PSL(2, ℝ)) : distTwo v v = 0 := by
  simp [distTwo_of_basepoint_eq rfl]

/-- Left $\mathrm{PSL}(2, \mathbb{R})$-invariance of $d_2$. -/
@[simp]
theorem distTwo_mul_left (g v w : PSL(2, ℝ)) : distTwo (g * v) (g * w) = distTwo v w := by
  simp only [distTwo_def, basepoint_mul, (isometry_smul ℍ g).dist_eq, angleAlpha_mul_left,
    angleBeta_mul_left]

/-- Symmetry of $d_2$ on $T^1\mathbb{H}^2$. -/
theorem distTwo_comm (v w : PSL(2, ℝ)) : distTwo v w = distTwo w v := by
  by_cases hvw : basepoint v = basepoint w
  · rw [distTwo_of_basepoint_eq hvw, distTwo_of_basepoint_eq hvw.symm,
      orientedAngle_symm hvw, dist_zero_left, dist_zero_left, norm_neg]
  · set s := dist (basepoint v) (basepoint w)
    set c := connectingVector v w
    have hsymm : connectingVector w v = geodesicFlow s c * pslRot Real.pi :=
      connectingVector_symm hvw
    have hα_wv : angleAlpha w v = angleBeta v w - Real.pi := by
      have hbase : basepoint (geodesicFlow s c) = basepoint w :=
        basepoint_geodesicFlow_dist_connectingVector v w
      have h1 : geodesicFlow s c * pslRot Real.pi * pslRot (angleBeta v w - Real.pi) = w := by
        rw [mul_assoc, ← pslRot_add, add_sub_cancel]
        exact mul_pslRot_orientedAngle hbase
      apply pslRot_injective
      rw [angleAlpha_def, hsymm, pslRot_orientedAngle (by rw [← hsymm, basepoint_connectingVector]),
        inv_mul_eq_iff_eq_mul]
      exact h1.symm
    have hβ_wv : angleBeta w v = angleAlpha v w - Real.pi := by
      have hs_comm : dist (basepoint w) (basepoint v) = s := dist_comm _ _
      have hgs_wv : geodesicFlow (dist (basepoint w) (basepoint v)) (connectingVector w v) =
          c * pslRot Real.pi := by
        have hdil : ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) *
            ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
          rw [← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel, dilation_zero,
            QuotientGroup.mk_one]
        rw [hs_comm, hsymm, geodesicFlow_def, geodesicFlow_def, mul_pslRot_pi_mul_dilation,
          mul_assoc c, hdil, mul_one]
      have hbase : basepoint c = basepoint v := basepoint_connectingVector v w
      have h1 : c * pslRot Real.pi * pslRot (angleAlpha v w - Real.pi) = v := by
        rw [mul_assoc, ← pslRot_add, add_sub_cancel]
        exact mul_pslRot_orientedAngle hbase
      have hgs_base :
          basepoint (geodesicFlow (dist (basepoint w) (basepoint v)) (connectingVector w v)) =
            basepoint v :=
        basepoint_geodesicFlow_dist_connectingVector w v
      apply pslRot_injective
      rw [angleBeta_def, hgs_wv, pslRot_orientedAngle (by rw [← hgs_wv]; exact hgs_base),
        inv_mul_eq_iff_eq_mul]
      exact h1.symm
    rw [distTwo_def, distTwo_def, dist_comm (basepoint v), hα_wv, hβ_wv, dist_sub_right,
      dist_comm (angleBeta v w)]

private lemma bddBelow_range_distTwo_smul (Γ : Subgroup PSL(2, ℝ)) (v w : PSL(2, ℝ)) :
    BddBelow (Set.range fun γ : Γ ↦ distTwo v ((γ : PSL(2, ℝ)) * w)) :=
  ⟨0, by rintro _ ⟨γ, rfl⟩; exact distTwo_nonneg _ _⟩

/-- Invariance of the infimal `distTwo` over $\Gamma$-cosets under left $\Gamma$-multiplication. -/
theorem iInf_distTwo_smul_congr (Γ : Subgroup PSL(2, ℝ)) {v₁ v₂ w₁ w₂ : PSL(2, ℝ)}
    (hv : MulAction.orbitRel Γ PSL(2, ℝ) v₁ v₂)
    (hw : MulAction.orbitRel Γ PSL(2, ℝ) w₁ w₂) :
    (⨅ γ : Γ, distTwo v₁ ((γ : PSL(2, ℝ)) * w₁)) =
      (⨅ γ : Γ, distTwo v₂ ((γ : PSL(2, ℝ)) * w₂)) := by
  obtain ⟨γ₁, hγ₁⟩ := hv
  obtain ⟨γ₂, hγ₂⟩ := hw
  have hγ₁' : (γ₁ : PSL(2, ℝ)) * v₂ = v₁ := hγ₁
  have hγ₂' : (γ₂ : PSL(2, ℝ)) * w₂ = w₁ := hγ₂
  rw [← hγ₁', ← hγ₂']
  have hterm (γ : Γ) :
      distTwo ((γ₁ : PSL(2, ℝ)) * v₂) ((γ : PSL(2, ℝ)) * ((γ₂ : PSL(2, ℝ)) * w₂)) =
        distTwo v₂ (((γ₁⁻¹ * γ * γ₂ : Γ) : PSL(2, ℝ)) * w₂) := by
    have hmul : (γ : PSL(2, ℝ)) * ((γ₂ : PSL(2, ℝ)) * w₂) =
        (γ₁ : PSL(2, ℝ)) * (((γ₁⁻¹ * γ * γ₂ : Γ) : PSL(2, ℝ)) * w₂) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [hmul, distTwo_mul_left]
  simp_rw [hterm]
  exact ((Equiv.mulLeft γ₁⁻¹).trans (Equiv.mulRight γ₂)).iInf_comp
    (g := fun γ : Γ ↦ distTwo v₂ ((γ : PSL(2, ℝ)) * w₂))

/-- The quotient distance $d_2(u, v) := \inf_{\gamma \in \Gamma} d_2(\tilde u, \gamma \tilde v)$
on $T^1 S = \Gamma \backslash T^1\mathbb{H}^2$. -/
@[expose] def surfDistTwo (Γ : Subgroup PSL(2, ℝ)) :
    UnitTangentSurface Γ → UnitTangentSurface Γ → ℝ :=
  Quotient.lift₂ (fun v w ↦ ⨅ γ : Γ, distTwo v ((γ : PSL(2, ℝ)) * w))
    fun _ _ _ _ hv hw ↦ iInf_distTwo_smul_congr Γ hv hw

@[simp]
theorem surfDistTwo_surfProj (Γ : Subgroup PSL(2, ℝ)) (v w : PSL(2, ℝ)) :
    surfDistTwo Γ (surfProj Γ v) (surfProj Γ w) =
      ⨅ γ : Γ, distTwo v ((γ : PSL(2, ℝ)) * w) := rfl

theorem surfDistTwo_nonneg (Γ : Subgroup PSL(2, ℝ)) (u v : UnitTangentSurface Γ) :
    0 ≤ surfDistTwo Γ u v := by
  induction u using Quotient.inductionOn with | h u' =>
  induction v using Quotient.inductionOn with | h v' =>
  change 0 ≤ surfDistTwo Γ (surfProj Γ u') (surfProj Γ v')
  rw [surfDistTwo_surfProj]
  exact Real.iInf_nonneg fun _ ↦ distTwo_nonneg _ _

@[simp]
theorem surfDistTwo_self (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    surfDistTwo Γ u u = 0 := by
  refine le_antisymm ?_ (surfDistTwo_nonneg Γ u u)
  induction u using Quotient.inductionOn with | h u' =>
  change surfDistTwo Γ (surfProj Γ u') (surfProj Γ u') ≤ 0
  rw [surfDistTwo_surfProj]
  refine (ciInf_le (bddBelow_range_distTwo_smul Γ u' u') 1).trans_eq ?_
  simp

theorem surfDistTwo_le_distTwo_of_mem (Γ : Subgroup PSL(2, ℝ)) {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ)
    (v w : PSL(2, ℝ)) :
    surfDistTwo Γ (surfProj Γ v) (surfProj Γ w) ≤ distTwo v (γ * w) := by
  rw [surfDistTwo_surfProj]
  exact ciInf_le (bddBelow_range_distTwo_smul Γ v w) ⟨γ, hγ⟩

theorem surfDistTwo_le_distTwo (Γ : Subgroup PSL(2, ℝ)) (v w : PSL(2, ℝ)) :
    surfDistTwo Γ (surfProj Γ v) (surfProj Γ w) ≤ distTwo v w := by
  simpa using surfDistTwo_le_distTwo_of_mem Γ Γ.one_mem v w

theorem surfDistTwo_comm (Γ : Subgroup PSL(2, ℝ)) (u v : UnitTangentSurface Γ) :
    surfDistTwo Γ u v = surfDistTwo Γ v u := by
  induction u using Quotient.inductionOn with | h u' =>
  induction v using Quotient.inductionOn with | h v' =>
  change surfDistTwo Γ (surfProj Γ u') (surfProj Γ v') =
    surfDistTwo Γ (surfProj Γ v') (surfProj Γ u')
  simp only [surfDistTwo_surfProj]
  have hterm (γ : Γ) :
      distTwo u' ((γ : PSL(2, ℝ)) * v') = distTwo v' (((γ⁻¹ : Γ) : PSL(2, ℝ)) * u') := by
    rw [distTwo_comm, ← distTwo_mul_left (γ : PSL(2, ℝ))⁻¹]
    congr 1
    simp
  simp_rw [hterm]
  exact (Equiv.inv Γ).iInf_comp (g := fun γ : Γ ↦ distTwo v' ((γ : PSL(2, ℝ)) * u'))

/-- The strong-stable set
$W_{d_2}^{ss}(u) := \{v \in T^1 S : \lim_{t \to +\infty} d_2(g_t u, g_t v) = 0\}$
defined using $d_2$ (`STRONG_STABLE_SETS.tex:1770-1774`). -/
@[expose] def strongStableSetTwo (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    Set (UnitTangentSurface Γ) :=
  {v : UnitTangentSurface Γ |
    Tendsto (fun t : ℝ ↦ surfDistTwo Γ (surfGeodesicFlow Γ t u) (surfGeodesicFlow Γ t v))
      atTop (𝓝 0)}

/-- Definitional unfolding of `strongStableSetTwo`. -/
theorem strongStableSetTwo_def (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    strongStableSetTwo Γ u = {v : UnitTangentSurface Γ |
      Tendsto (fun t : ℝ ↦ surfDistTwo Γ (surfGeodesicFlow Γ t u) (surfGeodesicFlow Γ t v))
        atTop (𝓝 0)} := rfl

@[simp, grind =]
theorem mem_strongStableSetTwo_iff (Γ : Subgroup PSL(2, ℝ)) (u v : UnitTangentSurface Γ) :
    v ∈ strongStableSetTwo Γ u ↔
      Tendsto (fun t : ℝ ↦ surfDistTwo Γ (surfGeodesicFlow Γ t u) (surfGeodesicFlow Γ t v))
        atTop (𝓝 0) := Iff.rfl

/-! ### 4. Equivalence of `W_{d₁}^{ss}(u)` and `W_{d₂}^{ss}(u)` (Proposition 15 and Theorem 14) -/

private lemma continuous_dilation_psl :
    Continuous (fun s : ℝ ↦ ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))) := by
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
  · exact Real.continuous_exp.comp (continuous_id.div_const 2)
  · exact continuous_const
  · exact continuous_const
  · exact Real.continuous_exp.comp (continuous_id.div_const 2).neg

private lemma continuous_geodesicLine_one_apply :
    Continuous (fun w : PSL(2, ℝ) ↦ geodesicLine w 1) := by
  have h : (fun w : PSL(2, ℝ) ↦ geodesicLine w 1) =
      fun w : PSL(2, ℝ) ↦ w • UpperHalfPlane.mk ⟨0, Real.exp 1⟩ (Real.exp_pos 1) :=
    funext fun w ↦ geodesicLine_def w 1
  rw [h]
  exact continuous_id.smul continuous_const

private lemma tendsto_zero_parts_of_tendsto_add {f g : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t)
    (h : Tendsto (fun t ↦ f t + g t) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto g atTop (𝓝 0) :=
  ⟨squeeze_zero hf (fun t ↦ le_add_of_nonneg_right (hg t)) h,
   squeeze_zero hg (fun t ↦ le_add_of_nonneg_left (hf t)) h⟩

/-- **Proposition 15** ( of `arXiv:2604.02649`): for $\tilde u_0 = 1$ (with
$\tilde u_0(0) = i$ and $\tilde u_0(+\infty) = \infty$) and any family
$(\tilde v_t)_{t \in \mathbb{R}}$ in $T^1\mathbb{H}^2$, $d_1(\tilde u_0, \tilde v_t) \to 0$ as
$t \to +\infty$ if and only if $d_2(\tilde u_0, \tilde v_t) \to 0$ as $t \to +\infty$. -/
theorem tendsto_distOne_iff_tendsto_distTwo (v : ℝ → PSL(2, ℝ)) :
    Tendsto (fun t ↦ distOne tildeU0 (v t)) atTop (𝓝 0) ↔
      Tendsto (fun t ↦ distTwo tildeU0 (v t)) atTop (𝓝 0) := by
  have : CompactSpace Real.Angle := circleToAngleHomeomorph.compactSpace
  let s : ℝ → ℝ := fun t ↦ dist (basepoint tildeU0) (basepoint (v t))
  let α : ℝ → Real.Angle := fun t ↦ angleAlpha tildeU0 (v t)
  let β : ℝ → Real.Angle := fun t ↦ angleBeta tildeU0 (v t)
  have hdecomp (t : ℝ) :
      v t = pslRot (-α t) * ((dilation (s t) : SL(2, ℝ)) : PSL(2, ℝ)) * pslRot (β t) :=
    eq_pslRot_mul_dilation_mul_pslRot (v t)
  constructor
  · intro hd1
    have hparts := tendsto_zero_parts_of_tendsto_add
      (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg) hd1
    have hs : Tendsto s atTop (𝓝 0) := by simpa [s, basepoint_def] using hparts.1
    have hg1 :
        Tendsto (fun t ↦ dist (geodesicLine tildeU0 1) (geodesicLine (v t) 1)) atTop (𝓝 0) :=
      hparts.2
    have hαβ : Tendsto (fun t ↦ dist (α t) (β t)) atTop (𝓝 0) := by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      obtain ⟨⟨α₀, β₀⟩, _, ms, hms, hsub⟩ :=
        isCompact_univ.tendsto_subseq (x := fun n ↦ (α (ns n), β (ns n))) fun _ ↦ mem_univ _
      refine ⟨ms, ?_⟩
      have hα_sub : Tendsto (fun n ↦ α (ns (ms n))) atTop (𝓝 α₀) :=
        (continuous_fst.tendsto _).comp hsub
      have hβ_sub : Tendsto (fun n ↦ β (ns (ms n))) atTop (𝓝 β₀) :=
        (continuous_snd.tendsto _).comp hsub
      have hnsms : Tendsto (fun n ↦ ns (ms n)) atTop atTop := hns.comp hms.tendsto_atTop
      have hs_sub : Tendsto (fun n ↦ s (ns (ms n))) atTop (𝓝 0) := hs.comp hnsms
      have hv_sub : Tendsto (fun n ↦ v (ns (ms n))) atTop (𝓝 (pslRot (β₀ - α₀))) := by
        have hmul : Tendsto (fun n ↦
            pslRot (-α (ns (ms n))) *
              ((dilation (s (ns (ms n))) : SL(2, ℝ)) : PSL(2, ℝ)) *
              pslRot (β (ns (ms n)))) atTop
            (𝓝 (pslRot (-α₀) * ((dilation 0 : SL(2, ℝ)) : PSL(2, ℝ)) * pslRot β₀)) :=
          ((continuous_pslRot.tendsto _).comp hα_sub.neg).mul
            ((continuous_dilation_psl.tendsto 0).comp hs_sub) |>.mul
            ((continuous_pslRot.tendsto _).comp hβ_sub)
        have hlim : pslRot (-α₀) * ((dilation 0 : SL(2, ℝ)) : PSL(2, ℝ)) * pslRot β₀ =
            pslRot (β₀ - α₀) := by
          rw [dilation_zero, QuotientGroup.mk_one, mul_one, ← pslRot_add, neg_add_eq_sub]
        simpa only [← hdecomp, hlim] using hmul
      have hline1 : Tendsto (fun n ↦ geodesicLine (v (ns (ms n))) 1) atTop
          (𝓝 (geodesicLine (pslRot (β₀ - α₀)) 1)) :=
        (continuous_geodesicLine_one_apply.tendsto _).comp hv_sub
      have hg1_sub :
          Tendsto (fun n ↦ dist (geodesicLine tildeU0 1) (geodesicLine (v (ns (ms n))) 1))
            atTop (𝓝 0) :=
        hg1.comp hnsms
      have hline2 : Tendsto (fun n ↦ geodesicLine (v (ns (ms n))) 1) atTop
          (𝓝 (geodesicLine tildeU0 1)) :=
        tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm] using hg1_sub)
      have heq_line : geodesicLine (pslRot (β₀ - α₀)) 1 = geodesicLine (1 : PSL(2, ℝ)) 1 :=
        (tendsto_nhds_unique hline1 hline2).trans (by rw [tildeU0_def])
      have hrot_fix : pslRot (β₀ - α₀) • geodesicLine (1 : PSL(2, ℝ)) 1 =
          geodesicLine (1 : PSL(2, ℝ)) 1 := by
        rw [smul_geodesicLine, mul_one, heq_line]
      have hαβ_eq : α₀ = β₀ :=
        (sub_eq_zero.mp (pslRot_eq_zero_of_smul_geodesicLine_one hrot_fix)).symm
      simpa [hαβ_eq] using hα_sub.dist hβ_sub
    simpa [distTwo_def, s, α, β] using hs.add hαβ
  · intro hd2
    have hparts := tendsto_zero_parts_of_tendsto_add
      (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg) hd2
    have hs : Tendsto s atTop (𝓝 0) := hparts.1
    have hαβ : Tendsto (fun t ↦ dist (α t) (β t)) atTop (𝓝 0) := hparts.2
    have hg1 :
        Tendsto (fun t ↦ dist (geodesicLine tildeU0 1) (geodesicLine (v t) 1)) atTop (𝓝 0) := by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      obtain ⟨⟨α₀, β₀⟩, _, ms, hms, hsub⟩ :=
        isCompact_univ.tendsto_subseq (x := fun n ↦ (α (ns n), β (ns n))) fun _ ↦ mem_univ _
      refine ⟨ms, ?_⟩
      have hα_sub : Tendsto (fun n ↦ α (ns (ms n))) atTop (𝓝 α₀) :=
        (continuous_fst.tendsto _).comp hsub
      have hβ_sub : Tendsto (fun n ↦ β (ns (ms n))) atTop (𝓝 β₀) :=
        (continuous_snd.tendsto _).comp hsub
      have hnsms : Tendsto (fun n ↦ ns (ms n)) atTop atTop := hns.comp hms.tendsto_atTop
      have hs_sub : Tendsto (fun n ↦ s (ns (ms n))) atTop (𝓝 0) := hs.comp hnsms
      have hdist_sub : Tendsto (fun n ↦ dist (α (ns (ms n))) (β (ns (ms n)))) atTop (𝓝 0) :=
        hαβ.comp hnsms
      have hαβ_eq : α₀ = β₀ :=
        dist_eq_zero.mp (tendsto_nhds_unique (hα_sub.dist hβ_sub) hdist_sub)
      have hv_sub : Tendsto (fun n ↦ v (ns (ms n))) atTop (𝓝 tildeU0) := by
        have hmul : Tendsto (fun n ↦
            pslRot (-α (ns (ms n))) *
              ((dilation (s (ns (ms n))) : SL(2, ℝ)) : PSL(2, ℝ)) *
              pslRot (β (ns (ms n)))) atTop
            (𝓝 (pslRot (-α₀) * ((dilation 0 : SL(2, ℝ)) : PSL(2, ℝ)) * pslRot β₀)) :=
          ((continuous_pslRot.tendsto _).comp hα_sub.neg).mul
            ((continuous_dilation_psl.tendsto 0).comp hs_sub) |>.mul
            ((continuous_pslRot.tendsto _).comp hβ_sub)
        have hlim : pslRot (-α₀) * ((dilation 0 : SL(2, ℝ)) : PSL(2, ℝ)) * pslRot β₀ = tildeU0 := by
          rw [hαβ_eq, dilation_zero, QuotientGroup.mk_one, mul_one, ← pslRot_add, neg_add_cancel,
            pslRot_zero, tildeU0_def]
        simpa only [← hdecomp, hlim] using hmul
      have hline : Tendsto (fun n ↦ geodesicLine (v (ns (ms n))) 1) atTop
          (𝓝 (geodesicLine tildeU0 1)) :=
        (continuous_geodesicLine_one_apply.tendsto _).comp hv_sub
      simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hline
    simpa [distOne_def, s, basepoint_def] using hs.add hg1

private lemma tendsto_iInf_geodesicFlow_imp (Γ : Subgroup PSL(2, ℝ))
    {d₁ d₂ : PSL(2, ℝ) → PSL(2, ℝ) → ℝ}
    (hd₁_nonneg : ∀ a b, 0 ≤ d₁ a b)
    (hd₂_nonneg : ∀ a b, 0 ≤ d₂ a b)
    (hd₁_mul : ∀ g a b, d₁ (g * a) (g * b) = d₁ a b)
    (hd₂_mul : ∀ g a b, d₂ (g * a) (g * b) = d₂ a b)
    (hprop : ∀ w : ℝ → PSL(2, ℝ),
      Tendsto (fun t ↦ d₁ tildeU0 (w t)) atTop (𝓝 0) →
        Tendsto (fun t ↦ d₂ tildeU0 (w t)) atTop (𝓝 0))
    (u' v' : PSL(2, ℝ))
    (h1 : Tendsto
      (fun t : ℝ ↦ ⨅ γ : Γ, d₁ (geodesicFlow t u') ((γ : PSL(2, ℝ)) * geodesicFlow t v'))
      atTop (𝓝 0)) :
    Tendsto
      (fun t : ℝ ↦ ⨅ γ : Γ, d₂ (geodesicFlow t u') ((γ : PSL(2, ℝ)) * geodesicFlow t v'))
      atTop (𝓝 0) := by
  have hex (t : ℝ) : ∃ γ : Γ,
      d₁ (geodesicFlow t u') ((γ : PSL(2, ℝ)) * geodesicFlow t v') <
        (⨅ γ : Γ, d₁ (geodesicFlow t u') ((γ : PSL(2, ℝ)) * geodesicFlow t v')) +
          Real.exp (-t) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (Real.exp_pos (-t)))
  choose γ hγ using hex
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hseq1 : Tendsto (fun t : ℝ ↦
      d₁ (geodesicFlow t u') ((γ t : PSL(2, ℝ)) * geodesicFlow t v')) atTop (𝓝 0) :=
    squeeze_zero (fun t ↦ hd₁_nonneg _ _) (fun t ↦ (hγ t).le)
      (by simpa using h1.add hexp)
  let f : ℝ → PSL(2, ℝ) := fun t ↦ geodesicFlow t u'
  let w : ℝ → PSL(2, ℝ) := fun t ↦ (f t)⁻¹ * ((γ t : PSL(2, ℝ)) * geodesicFlow t v')
  have hrewrite1 (t : ℝ) :
      d₁ tildeU0 (w t) = d₁ (geodesicFlow t u') ((γ t : PSL(2, ℝ)) * geodesicFlow t v') := by
    rw [← hd₁_mul (f t) tildeU0 (w t), tildeU0_def, mul_one, mul_inv_cancel_left]
  have hw1 : Tendsto (fun t ↦ d₁ tildeU0 (w t)) atTop (𝓝 0) := by
    simpa only [hrewrite1] using hseq1
  have hw2 : Tendsto (fun t ↦ d₂ tildeU0 (w t)) atTop (𝓝 0) := hprop w hw1
  have hrewrite2 (t : ℝ) :
      d₂ tildeU0 (w t) = d₂ (geodesicFlow t u') ((γ t : PSL(2, ℝ)) * geodesicFlow t v') := by
    rw [← hd₂_mul (f t) tildeU0 (w t), tildeU0_def, mul_one, mul_inv_cancel_left]
  have hseq2 : Tendsto (fun t : ℝ ↦
      d₂ (geodesicFlow t u') ((γ t : PSL(2, ℝ)) * geodesicFlow t v')) atTop (𝓝 0) := by
    simpa only [hrewrite2] using hw2
  refine squeeze_zero
    (fun t ↦ Real.iInf_nonneg fun _ ↦ hd₂_nonneg _ _)
    (fun t ↦ ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact hd₂_nonneg _ _⟩ (γ t))
    hseq2

/-- **Theorem 14** ( of `arXiv:2604.02649`): for every subgroup
$\Gamma \le \mathrm{PSL}(2, \mathbb{R})$ and every
$u \in T^1 S = \Gamma \backslash T^1\mathbb{H}^2$, the strong-stable sets defined via $d_1$ and
$d_2$ coincide: $W_{d_1}^{ss}(u) = W_{d_2}^{ss}(u)$. -/
theorem strongStableSet_eq_strongStableSetTwo (Γ : Subgroup PSL(2, ℝ))
    (u : UnitTangentSurface Γ) :
    strongStableSet Γ u = strongStableSetTwo Γ u := by
  ext v
  induction u using Quotient.inductionOn with | h u' =>
  induction v using Quotient.inductionOn with | h v' =>
  change Tendsto (fun t : ℝ ↦
    surfDistOne Γ (surfGeodesicFlow Γ t (surfProj Γ u'))
      (surfGeodesicFlow Γ t (surfProj Γ v'))) atTop (𝓝 0) ↔
    Tendsto (fun t : ℝ ↦
      surfDistTwo Γ (surfGeodesicFlow Γ t (surfProj Γ u'))
        (surfGeodesicFlow Γ t (surfProj Γ v'))) atTop (𝓝 0)
  simp only [surfGeodesicFlow_surfProj, surfDistOne_surfProj, surfDistTwo_surfProj]
  exact ⟨tendsto_iInf_geodesicFlow_imp Γ distOne_nonneg distTwo_nonneg
      distOne_mul_left distTwo_mul_left
      (fun w ↦ (tendsto_distOne_iff_tendsto_distTwo w).mp) u' v',
    tendsto_iInf_geodesicFlow_imp Γ distTwo_nonneg distOne_nonneg
      distTwo_mul_left distOne_mul_left
      (fun w ↦ (tendsto_distOne_iff_tendsto_distTwo w).mpr) u' v'⟩

end Papers.arxiv_2604_02649
