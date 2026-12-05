module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Pointer Records and Spin-$S$ Coherent Record Kinematics (Example 2.1)

This module formalizes the pointer record family and spin-$S$ coherent vector kinematics of
Example 2.1 of Andrew Lesniewski, *"Consistent histories and the
ultrametric on infinite tensor products of Hilbert spaces"* (`arXiv:2609.37375v1`):

* **Example 2.1(i)** (`SpinOutcome`, `qubitPointerFamily`,
  `qubitPointerFamily_twoPointFidelity_up_down`, `qubitPointerFamily_isNondegenerate`):
  pointer record families and the binary qubit record family separated by Bloch angle $2\gamma$
  with $F(\uparrow, \downarrow) = |\cos\gamma|$.
* **Example 2.1(ii)** (`SphereLabel`, `SphereLabel.unitVec`, `sphereGeodesicDist`,
  `sphereGeodesicDist_eq_zero_iff`, `spinHalfVec`, `spinCoherentVec`, `spinCoherentFamily`,
  `spinCoherentFamily_twoPointFidelity`, `spinCoherentFamily_twoPointFidelity_eq_one_iff`,
  `spinCoherentFamily_twoPointFidelity_eq_zero_iff`):
  spin-$S$ coherent record states on $\mathbb{S}^2$ with geodesic distance
  $d(\omega, \omega') = \arccos(\hat n_\omega \cdot \hat n_{\omega'})$, overlap law
  $\langle \omega, \omega'\rangle = (\langle \omega, \omega'\rangle_{1/2})^{2S}$, two-point
  fidelity $F(\omega, \omega') = \cos^{2S}(d(\omega, \omega') / 2)$, nondegeneracy, and antipodal
  vanishing.
-/

@[expose] public section

namespace Papers.arxiv_2609_37375

open Set
open scoped Real ComplexInnerProductSpace

/-!
## Example 2.1(i): Pointer Records and Binary Qubit Bloch Sphere Family
-/

/-- The binary outcome space $X = \{\uparrow, \downarrow\}$ for a single spin/pointer branching
step. -/
inductive SpinOutcome : Type
  | up : SpinOutcome
  | down : SpinOutcome
  deriving DecidableEq

instance : Fintype SpinOutcome where
  elems := {.up, .down}
  complete x := by cases x <;> simp

/-- The binary qubit pointer record family on $\mathbb{C}^2$ separated by Bloch sphere angle
$2\gamma$: $r(\uparrow) = (1, 0)$ and $r(\downarrow) = (\cos\gamma, \sin\gamma)$. -/
noncomputable def qubitPointerFamily (γ : ℝ) :
    RecordFamily SpinOutcome (EuclideanSpace ℂ (Fin 2)) where
  vec
    | .up => !₂[(1 : ℂ), 0]
    | .down => !₂[(Real.cos γ : ℂ), (Real.sin γ : ℂ)]
  norm_vec ω := by
    cases ω
    · rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    · rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin,
        Complex.norm_real, sq_abs, Real.cos_sq_add_sin_sq]

/-- The two-point fidelity of the binary qubit pointer family separated by Bloch angle $2\gamma$
is $F(\uparrow, \downarrow) = |\cos\gamma|$. -/
@[simp]
theorem qubitPointerFamily_twoPointFidelity_up_down (γ : ℝ) :
    (qubitPointerFamily γ).twoPointFidelity .up .down = |Real.cos γ| := by
  change ‖⟪(qubitPointerFamily γ).vec .up, (qubitPointerFamily γ).vec .down⟫‖ = |Real.cos γ|
  simp [qubitPointerFamily, PiLp.inner_apply, Fin.sum_univ_two,
    -Complex.ofReal_cos, Complex.norm_real]

/-- The binary qubit pointer family is nondegenerate whenever $|\cos\gamma| < 1$
(equivalently, $\cos\gamma \neq \pm 1$). -/
theorem qubitPointerFamily_isNondegenerate {γ : ℝ}
    (hγ : Real.cos γ ≠ 1 ∧ Real.cos γ ≠ -1) :
    (qubitPointerFamily γ).IsNondegenerate := by
  intro ω ω' hne
  have habs : |Real.cos γ| < 1 := by
    apply lt_of_le_of_ne (Real.abs_cos_le_one γ)
    intro heq
    rcases abs_eq (zero_le_one' ℝ) |>.mp heq with h1 | h2
    · exact hγ.1 h1
    · exact hγ.2 h2
  cases ω <;> cases ω'
  · exact (hne rfl).elim
  · simpa using habs
  · rw [RecordFamily.twoPointFidelity_comm]
    simpa using habs
  · exact (hne rfl).elim

/-!
## Example 2.1(ii): Spin-Coherent Records on $\mathbb{S}^2$
-/

/-- Polar coordinates $\omega = (\theta, \varphi)$ parameterizing a spin-coherent label on the
unit sphere $\mathbb{S}^2$. -/
structure SphereLabel where
  /-- Polar colatitude angle $\theta \in \mathbb{R}$. -/
  θ : ℝ
  /-- Azimuthal angle $\varphi \in \mathbb{R}$. -/
  φ : ℝ

namespace SphereLabel

/-- The unit direction vector
$\hat n_\omega = (\sin\theta\cos\varphi, \sin\theta\sin\varphi, \cos\theta) \in \mathbb{S}^2
\subset \mathbb{R}^3$ associated with polar coordinates $\omega = (\theta, \varphi)$. -/
noncomputable def unitVec (ω : SphereLabel) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin ω.θ * Real.cos ω.φ, Real.sin ω.θ * Real.sin ω.φ, Real.cos ω.θ]

/-- Definitional formula for `SphereLabel.unitVec`. -/
theorem unitVec_def (ω : SphereLabel) :
    unitVec ω =
      !₂[Real.sin ω.θ * Real.cos ω.φ, Real.sin ω.θ * Real.sin ω.φ, Real.cos ω.θ] := by
  rfl

/-- The Euclidean inner product $\hat n_\omega \cdot \hat n_{\omega'}$ of two unit vectors on
$\mathbb{S}^2$ in polar coordinates. -/
theorem inner_unitVec (ω ω' : SphereLabel) :
    inner ℝ (unitVec ω) (unitVec ω') =
      Real.cos ω.θ * Real.cos ω'.θ +
        Real.sin ω.θ * Real.sin ω'.θ * Real.cos (ω.φ - ω'.φ) := by
  simp only [unitVec, PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, starRingEnd_apply,
    star_trivial, Real.cos_sub]
  ring

/-- Every direction vector $\hat n_\omega$ has unit Euclidean norm $\|\hat n_\omega\| = 1$. -/
@[simp]
theorem norm_unitVec (ω : SphereLabel) : ‖unitVec ω‖ = 1 := by
  have hsq : ‖unitVec ω‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_unitVec, sub_self, Real.cos_zero, mul_one]
    have := Real.sin_sq_add_cos_sq ω.θ
    linarith [sq (Real.sin ω.θ), sq (Real.cos ω.θ)]
  nlinarith [norm_nonneg (unitVec ω)]

theorem abs_inner_unitVec_le_one (ω ω' : SphereLabel) :
    |inner ℝ (unitVec ω) (unitVec ω')| ≤ 1 := by
  calc
    |inner ℝ (unitVec ω) (unitVec ω')| ≤ ‖unitVec ω‖ * ‖unitVec ω'‖ :=
      abs_real_inner_le_norm _ _
    _ = 1 := by simp

theorem inner_unitVec_mem_Icc (ω ω' : SphereLabel) :
    inner ℝ (unitVec ω) (unitVec ω') ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_inner_unitVec_le_one ω ω')

end SphereLabel

/-- The great-circle geodesic distance $d(\omega, \omega') = \arccos(\hat n_\omega \cdot
\hat n_{\omega'})$ on $\mathbb{S}^2$. -/
noncomputable def sphereGeodesicDist (ω ω' : SphereLabel) : ℝ :=
  Real.arccos (inner ℝ ω.unitVec ω'.unitVec)

/-- Definitional formula for `sphereGeodesicDist`. -/
theorem sphereGeodesicDist_def (ω ω' : SphereLabel) :
    sphereGeodesicDist ω ω' = Real.arccos (inner ℝ ω.unitVec ω'.unitVec) := by
  rfl

/-- Explicit polar coordinate formula for the geodesic distance on $\mathbb{S}^2$. -/
theorem sphereGeodesicDist_eq_arccos (ω ω' : SphereLabel) :
    sphereGeodesicDist ω ω' =
      Real.arccos (Real.cos ω.θ * Real.cos ω'.θ +
        Real.sin ω.θ * Real.sin ω'.θ * Real.cos (ω.φ - ω'.φ)) := by
  rw [sphereGeodesicDist, SphereLabel.inner_unitVec]

theorem sphereGeodesicDist_nonneg (ω ω' : SphereLabel) :
    0 ≤ sphereGeodesicDist ω ω' :=
  Real.arccos_nonneg _

theorem sphereGeodesicDist_le_pi (ω ω' : SphereLabel) :
    sphereGeodesicDist ω ω' ≤ Real.pi :=
  Real.arccos_le_pi _

theorem sphereGeodesicDist_mem_Icc (ω ω' : SphereLabel) :
    sphereGeodesicDist ω ω' ∈ Icc 0 Real.pi :=
  ⟨sphereGeodesicDist_nonneg ω ω', sphereGeodesicDist_le_pi ω ω'⟩

@[simp]
theorem sphereGeodesicDist_self (ω : SphereLabel) :
    sphereGeodesicDist ω ω = 0 := by
  rw [sphereGeodesicDist, real_inner_self_eq_norm_sq, ω.norm_unitVec, one_pow, Real.arccos_one]

theorem sphereGeodesicDist_comm (ω ω' : SphereLabel) :
    sphereGeodesicDist ω ω' = sphereGeodesicDist ω' ω := by
  rw [sphereGeodesicDist, sphereGeodesicDist, real_inner_comm]

@[simp]
theorem cos_sphereGeodesicDist (ω ω' : SphereLabel) :
    Real.cos (sphereGeodesicDist ω ω') = inner ℝ ω.unitVec ω'.unitVec := by
  have hmem := SphereLabel.inner_unitVec_mem_Icc ω ω'
  exact Real.cos_arccos hmem.1 hmem.2

theorem cos_half_sphereGeodesicDist_nonneg (ω ω' : SphereLabel) :
    0 ≤ Real.cos (sphereGeodesicDist ω ω' / 2) := by
  apply Real.cos_nonneg_of_mem_Icc
  have h0 := sphereGeodesicDist_nonneg ω ω'
  have hpi := sphereGeodesicDist_le_pi ω ω'
  constructor <;> linarith [Real.pi_pos]

/-- Chordal-geodesic distance identity on $\mathbb{S}^2$:
$\|\hat n_\omega - \hat n_{\omega'}\| = 2 \sin(d(\omega, \omega') / 2)$. -/
theorem norm_unitVec_sub_eq_two_sin_half_geodesicDist (ω ω' : SphereLabel) :
    ‖ω.unitVec - ω'.unitVec‖ = 2 * Real.sin (sphereGeodesicDist ω ω' / 2) := by
  have hsin_nn : 0 ≤ Real.sin (sphereGeodesicDist ω ω' / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · linarith [sphereGeodesicDist_nonneg ω ω']
    · linarith [sphereGeodesicDist_le_pi ω ω', Real.pi_pos]
  have hsq :
      ‖ω.unitVec - ω'.unitVec‖ ^ 2 = (2 * Real.sin (sphereGeodesicDist ω ω' / 2)) ^ 2 := by
    rw [norm_sub_sq_real, ω.norm_unitVec, ω'.norm_unitVec, ← cos_sphereGeodesicDist]
    have hhalf := Real.sin_sq_eq_half_sub (sphereGeodesicDist ω ω' / 2)
    have hmul : 2 * (sphereGeodesicDist ω ω' / 2) = sphereGeodesicDist ω ω' := by ring
    rw [hmul] at hhalf
    linarith
  nlinarith [norm_nonneg (ω.unitVec - ω'.unitVec)]

/-- Zero geodesic distance on $\mathbb{S}^2$ characterizes equality of unit direction vectors. -/
theorem sphereGeodesicDist_eq_zero_iff (ω ω' : SphereLabel) :
    sphereGeodesicDist ω ω' = 0 ↔ ω.unitVec = ω'.unitVec := by
  constructor
  · intro hd
    have hnorm : ‖ω.unitVec - ω'.unitVec‖ = 0 := by
      rw [norm_unitVec_sub_eq_two_sin_half_geodesicDist, hd]
      simp
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro heq
    rw [sphereGeodesicDist, heq, real_inner_self_eq_norm_sq, ω'.norm_unitVec, one_pow,
      Real.arccos_one]

/-- The spin-$1/2$ coherent state
$\ket{\omega}_{1/2} = \cos(\theta / 2)\ket{0} + e^{i\varphi}\sin(\theta / 2)\ket{1} \in
\mathbb{C}^2$. -/
noncomputable def spinHalfVec (ω : SphereLabel) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(Real.cos (ω.θ / 2) : ℂ),
    Complex.exp ((ω.φ : ℂ) * Complex.I) * (Real.sin (ω.θ / 2) : ℂ)]

/-- The spin-$1/2$ coherent state $\ket{\omega}_{1/2}$ is a unit vector in $\mathbb{C}^2$. -/
@[simp]
theorem norm_spinHalfVec (ω : SphereLabel) : ‖spinHalfVec ω‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [spinHalfVec, Fin.sum_univ_two, Complex.norm_exp_ofReal_mul_I,
    -Complex.ofReal_cos, -Complex.ofReal_sin,
    Complex.norm_real, sq_abs, Real.cos_sq_add_sin_sq]

/-- Explicit overlap of two spin-$1/2$ coherent states:
$\langle \omega, \omega'\rangle_{1/2} = \cos(\theta / 2)\cos(\theta' / 2) +
e^{i(\varphi' - \varphi)}\sin(\theta / 2)\sin(\theta' / 2)$. -/
theorem inner_spinHalfVec (ω ω' : SphereLabel) :
    ⟪spinHalfVec ω, spinHalfVec ω'⟫ =
      (Real.cos (ω.θ / 2) * Real.cos (ω'.θ / 2) : ℂ) +
        Complex.exp (((ω'.φ - ω.φ : ℝ) : ℂ) * Complex.I) *
          (Real.sin (ω.θ / 2) * Real.sin (ω'.θ / 2) : ℂ) := by
  simp only [spinHalfVec, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg]
  have hexp :
      Complex.exp ((ω'.φ : ℂ) * Complex.I) *
        (Real.sin (ω'.θ / 2) : ℂ) *
        (Complex.exp (-((ω.φ : ℂ) * Complex.I)) * (Real.sin (ω.θ / 2) : ℂ)) =
      Complex.exp (((ω'.φ - ω.φ : ℝ) : ℂ) * Complex.I) *
        (Real.sin (ω.θ / 2) * Real.sin (ω'.θ / 2) : ℂ) := by
    calc
      Complex.exp ((ω'.φ : ℂ) * Complex.I) *
          (Real.sin (ω'.θ / 2) : ℂ) *
          (Complex.exp (-((ω.φ : ℂ) * Complex.I)) * (Real.sin (ω.θ / 2) : ℂ))
        = (Complex.exp ((ω'.φ : ℂ) * Complex.I) *
            Complex.exp (-((ω.φ : ℂ) * Complex.I))) *
          ((Real.sin (ω.θ / 2) : ℂ) * (Real.sin (ω'.θ / 2) : ℂ)) := by ring
      _ = Complex.exp (((ω'.φ - ω.φ : ℝ) : ℂ) * Complex.I) *
            (Real.sin (ω.θ / 2) * Real.sin (ω'.θ / 2) : ℂ) := by
        rw [← Complex.exp_add]
        push_cast
        ring_nf
  rw [hexp]
  push_cast
  ring

/-- The squared modulus of the spin-$1/2$ coherent overlap equals
$\frac{1}{2}(1 + \hat n_\omega \cdot \hat n_{\omega'})$. -/
theorem norm_inner_spinHalfVec_sq (ω ω' : SphereLabel) :
    ‖⟪spinHalfVec ω, spinHalfVec ω'⟫‖ ^ 2 =
      (1 + inner ℝ ω.unitVec ω'.unitVec) / 2 := by
  rw [inner_spinHalfVec, SphereLabel.inner_unitVec, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq]
  let c₁ := Real.cos (ω.θ / 2)
  let s₁ := Real.sin (ω.θ / 2)
  let c₂ := Real.cos (ω'.θ / 2)
  let s₂ := Real.sin (ω'.θ / 2)
  let cd := Real.cos (ω'.φ - ω.φ)
  let sd := Real.sin (ω'.φ - ω.φ)
  have hre_im :
      ((c₁ * c₂ : ℂ) + ((cd : ℂ) + (sd : ℂ) * Complex.I) * (s₁ * s₂ : ℂ)) =
        ((c₁ * c₂ + cd * (s₁ * s₂) : ℝ) : ℂ) +
          ((sd * (s₁ * s₂) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hre_im, Complex.normSq_add_mul_I]
  have hd_sq : cd ^ 2 + sd ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω'.φ - ω.φ)
  have hcd_symm : Real.cos (ω.φ - ω'.φ) = cd := by
    dsimp [cd]
    rw [← Real.cos_neg (ω.φ - ω'.φ)]
    congr 1
    ring
  have h1 : c₁ ^ 2 + s₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω.θ / 2)
  have h2 : c₂ ^ 2 + s₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω'.θ / 2)
  have hcos₁ : Real.cos ω.θ = c₁ ^ 2 - s₁ ^ 2 := by
    have := Real.cos_two_mul (ω.θ / 2)
    have hmul : 2 * (ω.θ / 2) = ω.θ := by ring
    rw [hmul] at this
    dsimp [c₁, s₁]
    linarith
  have hcos₂ : Real.cos ω'.θ = c₂ ^ 2 - s₂ ^ 2 := by
    have := Real.cos_two_mul (ω'.θ / 2)
    have hmul : 2 * (ω'.θ / 2) = ω'.θ := by ring
    rw [hmul] at this
    dsimp [c₂, s₂]
    linarith
  have hsin₁ : Real.sin ω.θ = 2 * s₁ * c₁ := by
    have := Real.sin_two_mul (ω.θ / 2)
    have hmul : 2 * (ω.θ / 2) = ω.θ := by ring
    rw [hmul] at this
    dsimp [c₁, s₁]
    linarith
  have hsin₂ : Real.sin ω'.θ = 2 * s₂ * c₂ := by
    have := Real.sin_two_mul (ω'.θ / 2)
    have hmul : 2 * (ω'.θ / 2) = ω'.θ := by ring
    rw [hmul] at this
    dsimp [c₂, s₂]
    linarith
  rw [hcd_symm, hcos₁, hcos₂, hsin₁, hsin₂]
  calc
    (c₁ * c₂ + cd * (s₁ * s₂)) ^ 2 + (sd * (s₁ * s₂)) ^ 2
      = (c₁ * c₂) ^ 2 + 2 * c₁ * c₂ * s₁ * s₂ * cd +
          (s₁ * s₂) ^ 2 * (cd ^ 2 + sd ^ 2) := by ring
    _ = (c₁ * c₂) ^ 2 + 2 * c₁ * c₂ * s₁ * s₂ * cd + (s₁ * s₂) ^ 2 * 1 := by rw [hd_sq]
    _ = ((c₁ ^ 2 + s₁ ^ 2) * (c₂ ^ 2 + s₂ ^ 2) +
          (c₁ ^ 2 - s₁ ^ 2) * (c₂ ^ 2 - s₂ ^ 2) +
          (2 * s₁ * c₁) * (2 * s₂ * c₂) * cd) / 2 := by ring
    _ = (1 + ((c₁ ^ 2 - s₁ ^ 2) * (c₂ ^ 2 - s₂ ^ 2) +
          2 * s₁ * c₁ * (2 * s₂ * c₂) * cd)) / 2 := by
      rw [h1, h2]
      ring

/-- The spin-$1/2$ coherent fidelity is $\cos(d(\omega, \omega') / 2)$. -/
theorem norm_inner_spinHalfVec (ω ω' : SphereLabel) :
    ‖⟪spinHalfVec ω, spinHalfVec ω'⟫‖ =
      Real.cos (sphereGeodesicDist ω ω' / 2) := by
  have hsq :
      ‖⟪spinHalfVec ω, spinHalfVec ω'⟫‖ ^ 2 =
        (Real.cos (sphereGeodesicDist ω ω' / 2)) ^ 2 := by
    rw [norm_inner_spinHalfVec_sq, ← cos_sphereGeodesicDist]
    have hhalf := Real.cos_sq (sphereGeodesicDist ω ω' / 2)
    have hmul : 2 * (sphereGeodesicDist ω ω' / 2) = sphereGeodesicDist ω ω' := by ring
    rw [hmul] at hhalf
    linarith
  have h1 : 0 ≤ ‖⟪spinHalfVec ω, spinHalfVec ω'⟫‖ := norm_nonneg _
  have h2 : 0 ≤ Real.cos (sphereGeodesicDist ω ω' / 2) :=
    cos_half_sphereGeodesicDist_nonneg ω ω'
  nlinarith

/-- The spin-$S$ coherent state vector in $\mathbb{C}^{2S + 1}$ (where `twoS` represents
$2S \in \mathbb{N}$), defined by its normalized symmetric tensor power components
$$\ket{\omega}_k = \sqrt{\binom{2S}{k}} (\cos(\theta / 2))^{2S - k}
(e^{i\varphi}\sin(\theta / 2))^k,\qquad k \in \{0, \dots, 2S\}.$$ -/
noncomputable def spinCoherentVec (twoS : ℕ) (ω : SphereLabel) :
    EuclideanSpace ℂ (Fin (twoS + 1)) :=
  WithLp.toLp 2 fun k : Fin (twoS + 1) =>
    (Real.sqrt (Nat.choose twoS k.1) : ℂ) *
      ((Real.cos (ω.θ / 2) : ℂ) ^ (twoS - k.1)) *
      ((Complex.exp ((ω.φ : ℂ) * Complex.I) * (Real.sin (ω.θ / 2) : ℂ)) ^ k.1)

/-- The spin-$S$ coherent states satisfy the symmetric tensor power overlap law
$\langle \omega, \omega'\rangle = (\langle \omega, \omega'\rangle_{1/2})^{2S}$. -/
theorem inner_spinCoherentVec (twoS : ℕ) (ω ω' : SphereLabel) :
    ⟪spinCoherentVec twoS ω, spinCoherentVec twoS ω'⟫ =
      ⟪spinHalfVec ω, spinHalfVec ω'⟫ ^ twoS := by
  rw [PiLp.inner_apply (spinCoherentVec twoS ω) (spinCoherentVec twoS ω')]
  simp only [spinCoherentVec]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    inner ℂ ((Real.sqrt (Nat.choose twoS k) : ℂ) *
        ((Real.cos (ω.θ / 2) : ℂ) ^ (twoS - k)) *
        ((Complex.exp ((ω.φ : ℂ) * Complex.I) * (Real.sin (ω.θ / 2) : ℂ)) ^ k))
      ((Real.sqrt (Nat.choose twoS k) : ℂ) *
        ((Real.cos (ω'.θ / 2) : ℂ) ^ (twoS - k)) *
        ((Complex.exp ((ω'.φ : ℂ) * Complex.I) * (Real.sin (ω'.θ / 2) : ℂ)) ^ k)))]
  rw [inner_spinHalfVec,
    add_comm (Real.cos (ω.θ / 2) * Real.cos (ω'.θ / 2) : ℂ), add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.inner_apply, map_mul, map_pow, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg]
  have hchoose :
      (Real.sqrt (Nat.choose twoS k) : ℂ) * (Real.sqrt (Nat.choose twoS k) : ℂ) =
        (Nat.choose twoS k : ℂ) := by
    norm_cast
    rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hexp :
      (Complex.exp ((ω'.φ : ℂ) * Complex.I) * (Real.sin (ω'.θ / 2) : ℂ)) ^ k *
        (Complex.exp (-((ω.φ : ℂ) * Complex.I)) * (Real.sin (ω.θ / 2) : ℂ)) ^ k =
      (Complex.exp (((ω'.φ - ω.φ : ℝ) : ℂ) * Complex.I) *
        (Real.sin (ω.θ / 2) * Real.sin (ω'.θ / 2) : ℂ)) ^ k := by
    rw [← mul_pow]
    congr 1
    calc
      (Complex.exp ((ω'.φ : ℂ) * Complex.I) * (Real.sin (ω'.θ / 2) : ℂ)) *
          (Complex.exp (-((ω.φ : ℂ) * Complex.I)) * (Real.sin (ω.θ / 2) : ℂ))
        = (Complex.exp ((ω'.φ : ℂ) * Complex.I) *
            Complex.exp (-((ω.φ : ℂ) * Complex.I))) *
          ((Real.sin (ω.θ / 2) : ℂ) * (Real.sin (ω'.θ / 2) : ℂ)) := by ring
      _ = Complex.exp (((ω'.φ - ω.φ : ℝ) : ℂ) * Complex.I) *
            (Real.sin (ω.θ / 2) * Real.sin (ω'.θ / 2) : ℂ) := by
        rw [← Complex.exp_add]
        push_cast
        ring_nf
  have hcos :
      (Real.cos (ω'.θ / 2) : ℂ) ^ (twoS - k) * (Real.cos (ω.θ / 2) : ℂ) ^ (twoS - k) =
        (Real.cos (ω.θ / 2) * Real.cos (ω'.θ / 2) : ℂ) ^ (twoS - k) := by
    rw [← mul_pow]
    push_cast
    ring_nf
  calc
    (Real.sqrt (Nat.choose twoS k) : ℂ) * (Real.cos (ω'.θ / 2) : ℂ) ^ (twoS - k) *
        (Complex.exp ((ω'.φ : ℂ) * Complex.I) * (Real.sin (ω'.θ / 2) : ℂ)) ^ k *
        ((Real.sqrt (Nat.choose twoS k) : ℂ) * (Real.cos (ω.θ / 2) : ℂ) ^ (twoS - k) *
          (Complex.exp (-((ω.φ : ℂ) * Complex.I)) * (Real.sin (ω.θ / 2) : ℂ)) ^ k)
      = ((Real.sqrt (Nat.choose twoS k) : ℂ) * (Real.sqrt (Nat.choose twoS k) : ℂ)) *
          ((Real.cos (ω'.θ / 2) : ℂ) ^ (twoS - k) * (Real.cos (ω.θ / 2) : ℂ) ^ (twoS - k)) *
          ((Complex.exp ((ω'.φ : ℂ) * Complex.I) * (Real.sin (ω'.θ / 2) : ℂ)) ^ k *
            (Complex.exp (-((ω.φ : ℂ) * Complex.I)) * (Real.sin (ω.θ / 2) : ℂ)) ^ k) := by ring
    _ = (Complex.exp (((ω'.φ - ω.φ : ℝ) : ℂ) * Complex.I) *
          (Real.sin (ω.θ / 2) * Real.sin (ω'.θ / 2) : ℂ)) ^ k *
        (Real.cos (ω.θ / 2) * Real.cos (ω'.θ / 2) : ℂ) ^ (twoS - k) *
        (Nat.choose twoS k : ℂ) := by
      rw [hchoose, hcos, hexp]
      ring

/-- Every spin-$S$ coherent state vector has unit norm in $\mathbb{C}^{2S + 1}$. -/
@[simp]
theorem norm_spinCoherentVec (twoS : ℕ) (ω : SphereLabel) :
    ‖spinCoherentVec twoS ω‖ = 1 := by
  have hinner := inner_spinCoherentVec twoS ω ω
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_spinHalfVec] at hinner
  have hsq : ‖spinCoherentVec twoS ω‖ ^ 2 = 1 := by
    exact_mod_cast (by simpa using hinner : (‖spinCoherentVec twoS ω‖ : ℂ) ^ 2 = 1)
  nlinarith [norm_nonneg (spinCoherentVec twoS ω)]

/-- The spin-$S$ coherent record family on $\mathbb{S}^2$ with register space
$\mathcal{H}_{\mathrm{reg}} = \mathbb{C}^{2S + 1}$. -/
noncomputable def spinCoherentFamily (twoS : ℕ) :
    RecordFamily SphereLabel (EuclideanSpace ℂ (Fin (twoS + 1))) where
  vec := spinCoherentVec twoS
  norm_vec := norm_spinCoherentVec twoS

/-- The two-point fidelity of the spin-$S$ coherent record family is
$F(\omega, \omega') = \cos^{2S}(d(\omega, \omega') / 2)$. -/
@[simp]
theorem spinCoherentFamily_twoPointFidelity (twoS : ℕ) (ω ω' : SphereLabel) :
    (spinCoherentFamily twoS).twoPointFidelity ω ω' =
      (Real.cos (sphereGeodesicDist ω ω' / 2)) ^ twoS := by
  change ‖⟪(spinCoherentFamily twoS).vec ω, (spinCoherentFamily twoS).vec ω'⟫‖ = _
  simp only [spinCoherentFamily, inner_spinCoherentVec, norm_pow, norm_inner_spinHalfVec]

/-- Nondegeneracy of the spin-$S$ coherent record family for $2S \ge 1$:
whenever $d(\omega, \omega') \neq 0$, $F(\omega, \omega') < 1$. -/
theorem spinCoherentFamily_twoPointFidelity_lt_one {twoS : ℕ} (hS : 1 ≤ twoS)
    {ω ω' : SphereLabel} (hd : sphereGeodesicDist ω ω' ≠ 0) :
    (spinCoherentFamily twoS).twoPointFidelity ω ω' < 1 := by
  rw [spinCoherentFamily_twoPointFidelity]
  have hd_pos : 0 < sphereGeodesicDist ω ω' :=
    lt_of_le_of_ne (sphereGeodesicDist_nonneg ω ω') hd.symm
  have hd_le : sphereGeodesicDist ω ω' ≤ Real.pi := sphereGeodesicDist_le_pi ω ω'
  have hcos_nn : 0 ≤ Real.cos (sphereGeodesicDist ω ω' / 2) :=
    cos_half_sphereGeodesicDist_nonneg ω ω'
  have hcos_lt : Real.cos (sphereGeodesicDist ω ω' / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  exact pow_lt_one₀ hcos_nn hcos_lt (Nat.one_le_iff_ne_zero.mp hS)

/-- For $2S \ge 1$, the spin-$S$ coherent fidelity equals $1$ if and only if $\hat n_\omega =
\hat n_{\omega'}$ on $\mathbb{S}^2$. -/
theorem spinCoherentFamily_twoPointFidelity_eq_one_iff {twoS : ℕ} (hS : 1 ≤ twoS)
    (ω ω' : SphereLabel) :
    (spinCoherentFamily twoS).twoPointFidelity ω ω' = 1 ↔ ω.unitVec = ω'.unitVec := by
  rw [← sphereGeodesicDist_eq_zero_iff]
  refine ⟨fun h1 => ?_, fun hd0 => ?_⟩
  · by_contra hne
    exact (spinCoherentFamily_twoPointFidelity_lt_one hS hne).ne h1
  · simp [spinCoherentFamily_twoPointFidelity, hd0]

/-- For $2S \ge 1$, the spin-$S$ coherent record fidelity vanishes precisely at antipodal pairs
$d(\omega, \omega') = \pi$. -/
theorem spinCoherentFamily_twoPointFidelity_eq_zero_iff {twoS : ℕ} (hS : 1 ≤ twoS)
    (ω ω' : SphereLabel) :
    (spinCoherentFamily twoS).twoPointFidelity ω ω' = 0 ↔
      sphereGeodesicDist ω ω' = Real.pi := by
  rw [spinCoherentFamily_twoPointFidelity, pow_eq_zero_iff (Nat.one_le_iff_ne_zero.mp hS)]
  constructor
  · intro hcos
    have h0 := sphereGeodesicDist_nonneg ω ω'
    have hpi := sphereGeodesicDist_le_pi ω ω'
    by_contra hne
    have hlt : sphereGeodesicDist ω ω' / 2 < Real.pi / 2 := by
      have : sphereGeodesicDist ω ω' < Real.pi := lt_of_le_of_ne hpi hne
      linarith
    have hpos : 0 < Real.cos (sphereGeodesicDist ω ω' / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    linarith
  · intro hpi
    rw [hpi, Real.cos_pi_div_two]

end Papers.arxiv_2609_37375
