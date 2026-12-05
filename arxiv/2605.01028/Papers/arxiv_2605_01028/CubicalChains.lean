module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Hulak, Arthur F. Ramos, Ruy J. G.
   B. de Queiroz, "Stokes' Theorem for Smooth Singular Cubes in Lean 4: True Pullback, Bridges
   to mathlib4, and Chain-Level d^2=0", arXiv:2605.01028 (v1), https://arxiv.org/abs/2605.01028v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Papers.arxiv_2605_01028.BoxForms

import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubical Boxes, Formal Chains, Subdivision, and Codimension-2 Face Cancellation

Formalizes axis-aligned cubical boxes `CubicalBox`, formal $\mathbb{Z}$-linear combinations
`CubicalChain` via `Finsupp`, linear extensions `integrateExterior` and `integrateBdry` of box
and boundary integration, Stokes' theorem `stokes_cubicalChain` for cubical chains, two-box
subdivision additivity (`subdivision_stokes_equiv`, `stokes_two_boxes`), shared-face cancellation
for adjacent boxes (`Adjacent`, `shared_face_cancel`, `adjacent_boundary_simplifies`), and the
geometric and sign-arithmetic core of $\partial^2 = 0$ on codimension-2 box faces (`boxFace`,
`double_boundary_same_face`, `succAbove_predAbove_neg_one_pow`, `bdry_sq_sign_cancel`,
`double_boundary_cancels`, `bdry_sq_geometric`).

Verified in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no `sorry` or custom axioms.

## Main declarations

- **Cubical boxes and chains**: `Papers.arxiv_2605_01028.CubicalBox`,
  `Papers.arxiv_2605_01028.CubicalBox.ext`, `Papers.arxiv_2605_01028.CubicalChain`.
- **Chain integration and Stokes**: `Papers.arxiv_2605_01028.integrateExterior`,
  `Papers.arxiv_2605_01028.integrateExterior_def`,
  `Papers.arxiv_2605_01028.integrateExterior_single`,
  `Papers.arxiv_2605_01028.integrateExterior_add`,
  `Papers.arxiv_2605_01028.integrateExterior_smul`,
  `Papers.arxiv_2605_01028.integrateExterior_neg`,
  `Papers.arxiv_2605_01028.integrateExterior_zero`,
  `Papers.arxiv_2605_01028.integrateBdry`,
  `Papers.arxiv_2605_01028.integrateBdry_def`,
  `Papers.arxiv_2605_01028.integrateBdry_single`,
  `Papers.arxiv_2605_01028.integrateBdry_add`,
  `Papers.arxiv_2605_01028.integrateBdry_smul`,
  `Papers.arxiv_2605_01028.integrateBdry_neg`,
  `Papers.arxiv_2605_01028.integrateBdry_zero`,
  `Papers.arxiv_2605_01028.stokes_cubicalChain`.
- **Two-box subdivision and shared-face cancellation**:
  `Papers.arxiv_2605_01028.subdivision_stokes_equiv`,
  `Papers.arxiv_2605_01028.stokes_two_boxes`,
  `Papers.arxiv_2605_01028.Adjacent`,
  `Papers.arxiv_2605_01028.adjacent_def`,
  `Papers.arxiv_2605_01028.adjacent_iff`,
  `Papers.arxiv_2605_01028.boxFaceIntegral`,
  `Papers.arxiv_2605_01028.boxFaceIntegral_def`,
  `Papers.arxiv_2605_01028.bdryIntegral_eq_sum_boxFaceIntegral`,
  `Papers.arxiv_2605_01028.shared_face_cancel`,
  `Papers.arxiv_2605_01028.adjacent_boundary_simplifies`.
- **Codimension-2 face-of-face and sign cancellation ($\partial^2 = 0$ core)**:
  `Papers.arxiv_2605_01028.succAbove_predAbove_neg_one_pow`,
  `Papers.arxiv_2605_01028.bdry_sq_sign_cancel`,
  `Papers.arxiv_2605_01028.double_boundary_cancels`,
  `Papers.arxiv_2605_01028.boxFace`,
  `Papers.arxiv_2605_01028.boxFace_def`,
  `Papers.arxiv_2605_01028.boxFace_lo`,
  `Papers.arxiv_2605_01028.boxFace_hi`,
  `Papers.arxiv_2605_01028.double_boundary_same_face`,
  `Papers.arxiv_2605_01028.bdry_sq_geometric`.

## Source correspondence

Covers Section 7 and Subsection 10.1 of
`main.tex` (`arXiv:2605.01028v1`):
- Section 7: `CubicalBox`, `CubicalChain`, `integrateExterior`,
  `integrateBdry`, `stokes_cubicalChain`.
- Subsection 7.1: `subdivision_stokes_equiv`, `stokes_two_boxes`,
  `Adjacent`, `shared_face_cancel`, `adjacent_boundary_simplifies`.
- Subsection 7.2 & Subsection 10.1: `succAbove_predAbove_neg_one_pow`,
  `bdry_sq_sign_cancel`, `double_boundary_cancels`, `boxFace`,
  `double_boundary_same_face`, `bdry_sq_geometric`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_01028

/-! ### 1. Cubical Boxes and Formal Chains (Section 7) -/

/-- An axis-aligned cubical box $[a, b] \subseteq \mathbb{R}^n$ with $a \le b$ componentwise. -/
structure CubicalBox (n : ℕ) : Type where
  /-- Lower coordinate bounds of the box. -/
  lo : Fin n → ℝ
  /-- Upper coordinate bounds of the box. -/
  hi : Fin n → ℝ
  /-- Componentwise ordering `lo ≤ hi`. -/
  hle : lo ≤ hi

/-- Two cubical boxes are equal when their lower and upper bound functions agree. -/
@[ext]
theorem CubicalBox.ext {n : ℕ} {B₁ B₂ : CubicalBox n}
    (hlo : B₁.lo = B₂.lo) (hhi : B₁.hi = B₂.hi) : B₁ = B₂ := by
  cases B₁
  cases B₂
  subst hlo hhi
  rfl

/-- A cubical $n$-chain in $\mathbb{R}^n$, defined as a formal $\mathbb{Z}$-linear combination
of cubical $n$-boxes. -/
abbrev CubicalChain (n : ℕ) : Type :=
  CubicalBox n →₀ ℤ

/-! ### 2. Linear Extension of Integration and Stokes for Chains (Section 7) -/

/-- Integral of the exterior derivative $\mathrm{d}\omega$ over a cubical $(n+1)$-chain `c`,
extending `boxIntegral (extDerivCoord omega)` $\mathbb{Z}$-linearly. -/
noncomputable def integrateExterior {n : ℕ} (c : CubicalChain (n + 1))
    (omega : CoordNForm n) : ℝ :=
  c.sum fun B k ↦ (k : ℝ) * boxIntegral (extDerivCoord omega) B.lo B.hi

/-- Definitional unfolding of `integrateExterior`. -/
theorem integrateExterior_def {n : ℕ} (c : CubicalChain (n + 1)) (omega : CoordNForm n) :
    integrateExterior c omega =
      c.sum fun B k ↦ (k : ℝ) * boxIntegral (extDerivCoord omega) B.lo B.hi :=
  rfl

/-- Evaluation of `integrateExterior` on a single-box chain `Finsupp.single B k`. -/
@[simp]
theorem integrateExterior_single {n : ℕ} (B : CubicalBox (n + 1)) (k : ℤ)
    (omega : CoordNForm n) :
    integrateExterior (Finsupp.single B k) omega =
      (k : ℝ) * boxIntegral (extDerivCoord omega) B.lo B.hi := by
  rw [integrateExterior_def, Finsupp.sum_single_index]
  simp

/-- Additivity of `integrateExterior` in the cubical chain argument. -/
@[simp]
theorem integrateExterior_add {n : ℕ} (c₁ c₂ : CubicalChain (n + 1))
    (omega : CoordNForm n) :
    integrateExterior (c₁ + c₂) omega =
      integrateExterior c₁ omega + integrateExterior c₂ omega := by
  rw [integrateExterior_def, integrateExterior_def, integrateExterior_def]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun B k₁ k₂ ↦ ?_)
  push_cast
  ring

/-- Scalar compatibility of `integrateExterior` with $\mathbb{Z}$-scalar multiplication. -/
@[simp]
theorem integrateExterior_smul {n : ℕ} (m : ℤ) (c : CubicalChain (n + 1))
    (omega : CoordNForm n) :
    integrateExterior (m • c) omega = (m : ℝ) * integrateExterior c omega := by
  rw [integrateExterior_def, integrateExterior_def, Finsupp.sum_smul_index' (fun _ ↦ by simp),
    Finsupp.mul_sum]
  refine Finsupp.sum_congr fun B _ ↦ ?_
  simp only [smul_eq_mul, Int.cast_mul]
  ring

/-- Negation compatibility of `integrateExterior` in the cubical chain argument. -/
@[simp]
theorem integrateExterior_neg {n : ℕ} (c : CubicalChain (n + 1)) (omega : CoordNForm n) :
    integrateExterior (-c) omega = -integrateExterior c omega := by
  rw [← neg_one_smul ℤ c, integrateExterior_smul]
  simp

/-- Vanishing of `integrateExterior` on the zero cubical chain. -/
@[simp]
theorem integrateExterior_zero {n : ℕ} (omega : CoordNForm n) :
    integrateExterior (0 : CubicalChain (n + 1)) omega = 0 := by
  rw [integrateExterior_def, Finsupp.sum_zero_index]

/-- Integral of a coordinate $n$-form $\omega$ over the boundary of a cubical $(n+1)$-chain `c`,
extending `bdryIntegral omega` $\mathbb{Z}$-linearly. -/
noncomputable def integrateBdry {n : ℕ} (c : CubicalChain (n + 1))
    (omega : CoordNForm n) : ℝ :=
  c.sum fun B k ↦ (k : ℝ) * bdryIntegral omega B.lo B.hi

/-- Definitional unfolding of `integrateBdry`. -/
theorem integrateBdry_def {n : ℕ} (c : CubicalChain (n + 1)) (omega : CoordNForm n) :
    integrateBdry c omega =
      c.sum fun B k ↦ (k : ℝ) * bdryIntegral omega B.lo B.hi :=
  rfl

/-- Evaluation of `integrateBdry` on a single-box chain `Finsupp.single B k`. -/
@[simp]
theorem integrateBdry_single {n : ℕ} (B : CubicalBox (n + 1)) (k : ℤ)
    (omega : CoordNForm n) :
    integrateBdry (Finsupp.single B k) omega =
      (k : ℝ) * bdryIntegral omega B.lo B.hi := by
  rw [integrateBdry_def, Finsupp.sum_single_index]
  simp

/-- Additivity of `integrateBdry` in the cubical chain argument. -/
@[simp]
theorem integrateBdry_add {n : ℕ} (c₁ c₂ : CubicalChain (n + 1))
    (omega : CoordNForm n) :
    integrateBdry (c₁ + c₂) omega =
      integrateBdry c₁ omega + integrateBdry c₂ omega := by
  rw [integrateBdry_def, integrateBdry_def, integrateBdry_def]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun B k₁ k₂ ↦ ?_)
  push_cast
  ring

/-- Scalar compatibility of `integrateBdry` with $\mathbb{Z}$-scalar multiplication. -/
@[simp]
theorem integrateBdry_smul {n : ℕ} (m : ℤ) (c : CubicalChain (n + 1))
    (omega : CoordNForm n) :
    integrateBdry (m • c) omega = (m : ℝ) * integrateBdry c omega := by
  rw [integrateBdry_def, integrateBdry_def, Finsupp.sum_smul_index' (fun _ ↦ by simp),
    Finsupp.mul_sum]
  refine Finsupp.sum_congr fun B _ ↦ ?_
  simp only [smul_eq_mul, Int.cast_mul]
  ring

/-- Negation compatibility of `integrateBdry` in the cubical chain argument. -/
@[simp]
theorem integrateBdry_neg {n : ℕ} (c : CubicalChain (n + 1)) (omega : CoordNForm n) :
    integrateBdry (-c) omega = -integrateBdry c omega := by
  rw [← neg_one_smul ℤ c, integrateBdry_smul]
  simp

/-- Vanishing of `integrateBdry` on the zero cubical chain. -/
@[simp]
theorem integrateBdry_zero {n : ℕ} (omega : CoordNForm n) :
    integrateBdry (0 : CubicalChain (n + 1)) omega = 0 := by
  rw [integrateBdry_def, Finsupp.sum_zero_index]

/-- Stokes' theorem for cubical $(n+1)$-chains: for any smooth coordinate $n$-form $\omega$
and cubical chain $c$, $\int_c \mathrm{d}\omega = \int_{\partial c} \omega$. -/
theorem stokes_cubicalChain {n : ℕ} (c : CubicalChain (n + 1)) (omega : CoordNForm n)
    (homega : IsSmooth omega) :
    integrateExterior c omega = integrateBdry c omega := by
  rw [integrateExterior_def, integrateBdry_def]
  refine Finsupp.sum_congr fun B _ ↦ ?_
  rw [stokes_smooth B.lo B.hi B.hle omega homega]

/-! ### 3. Two-Box Additivity and Shared-Face Cancellation (Subsection 7.1) -/

/-- Two-box Stokes additivity: for any two cubical $(n+1)$-boxes $B_1, B_2$ and any smooth
coordinate $n$-form $\omega$, the sum of interior integrals equals the sum of boundary integrals. -/
theorem subdivision_stokes_equiv {n : ℕ} (B₁ B₂ : CubicalBox (n + 1))
    (omega : CoordNForm n) (homega : IsSmooth omega) :
    boxIntegral (extDerivCoord omega) B₁.lo B₁.hi +
        boxIntegral (extDerivCoord omega) B₂.lo B₂.hi =
      bdryIntegral omega B₁.lo B₁.hi + bdryIntegral omega B₂.lo B₂.hi := by
  have h₁ : boxIntegral (extDerivCoord omega) B₁.lo B₁.hi = bdryIntegral omega B₁.lo B₁.hi :=
    stokes_smooth B₁.lo B₁.hi B₁.hle omega homega
  have h₂ : boxIntegral (extDerivCoord omega) B₂.lo B₂.hi = bdryIntegral omega B₂.lo B₂.hi :=
    stokes_smooth B₂.lo B₂.hi B₂.hle omega homega
  linarith

/-- Chain-level two-box Stokes theorem: Stokes' theorem applied to the formal sum
`Finsupp.single B₁ 1 + Finsupp.single B₂ 1` of two cubical $(n+1)$-boxes. -/
theorem stokes_two_boxes {n : ℕ} (B₁ B₂ : CubicalBox (n + 1))
    (omega : CoordNForm n) (homega : IsSmooth omega) :
    integrateExterior (Finsupp.single B₁ (1 : ℤ) + Finsupp.single B₂ (1 : ℤ)) omega =
      integrateBdry (Finsupp.single B₁ (1 : ℤ) + Finsupp.single B₂ (1 : ℤ)) omega :=
  stokes_cubicalChain (Finsupp.single B₁ 1 + Finsupp.single B₂ 1) omega homega

/-- Two cubical $n$-boxes $B_1, B_2$ are adjacent in coordinate direction $i$ when
$B_1.\mathrm{hi}\;i = B_2.\mathrm{lo}\;i$ and all other coordinate bounds agree. -/
def Adjacent {n : ℕ} (B₁ B₂ : CubicalBox n) (i : Fin n) : Prop :=
  B₁.hi i = B₂.lo i ∧ ∀ j ≠ i, B₁.lo j = B₂.lo j ∧ B₁.hi j = B₂.hi j

/-- Definitional unfolding of `Adjacent`. -/
theorem adjacent_def {n : ℕ} (B₁ B₂ : CubicalBox n) (i : Fin n) :
    Adjacent B₁ B₂ i =
      (B₁.hi i = B₂.lo i ∧ ∀ j ≠ i, B₁.lo j = B₂.lo j ∧ B₁.hi j = B₂.hi j) :=
  rfl

/-- Characterization of `Adjacent`. -/
@[simp]
theorem adjacent_iff {n : ℕ} (B₁ B₂ : CubicalBox n) (i : Fin n) :
    Adjacent B₁ B₂ i ↔
      B₁.hi i = B₂.lo i ∧ ∀ j ≠ i, B₁.lo j = B₂.lo j ∧ B₁.hi j = B₂.hi j :=
  Iff.rfl

/-- Integral of the $i$-th signed coefficient of $\omega$ over the upper (`upper = true`) or lower
(`upper = false`) codimension-$1$ face of a cubical $(n+1)$-box $B$ in direction $i$. -/
noncomputable def boxFaceIntegral {n : ℕ} (omega : CoordNForm n) (B : CubicalBox (n + 1))
    (i : Fin (n + 1)) (upper : Bool) : ℝ :=
  ∫ x in Set.Icc (B.lo ∘ Fin.succAbove i) (B.hi ∘ Fin.succAbove i),
    signedCoeff omega i (Fin.insertNth i (if upper then B.hi i else B.lo i) x)

/-- Definitional unfolding of `boxFaceIntegral`. -/
theorem boxFaceIntegral_def {n : ℕ} (omega : CoordNForm n) (B : CubicalBox (n + 1))
    (i : Fin (n + 1)) (upper : Bool) :
    boxFaceIntegral omega B i upper =
      ∫ x in Set.Icc (B.lo ∘ Fin.succAbove i) (B.hi ∘ Fin.succAbove i),
        signedCoeff omega i (Fin.insertNth i (if upper then B.hi i else B.lo i) x) :=
  rfl

/-- Expresses `bdryIntegral omega B.lo B.hi` as the sum over all coordinate directions of the
upper minus lower `boxFaceIntegral`. -/
theorem bdryIntegral_eq_sum_boxFaceIntegral {n : ℕ} (omega : CoordNForm n)
    (B : CubicalBox (n + 1)) :
    bdryIntegral omega B.lo B.hi =
      ∑ i : Fin (n + 1), (boxFaceIntegral omega B i true - boxFaceIntegral omega B i false) :=
  rfl

/-- Shared-face cancellation: if $B_1$ and $B_2$ are adjacent in direction $i$, the integral
over the high face of $B_1$ at direction $i$ equals the integral over the low face of $B_2$
at direction $i$. -/
theorem shared_face_cancel {n : ℕ} (B₁ B₂ : CubicalBox (n + 1)) (i : Fin (n + 1))
    (hadj : Adjacent B₁ B₂ i) (omega : CoordNForm n) :
    (∫ x in Set.Icc (B₁.lo ∘ Fin.succAbove i) (B₁.hi ∘ Fin.succAbove i),
        signedCoeff omega i (Fin.insertNth i (B₁.hi i) x)) =
      ∫ x in Set.Icc (B₂.lo ∘ Fin.succAbove i) (B₂.hi ∘ Fin.succAbove i),
        signedCoeff omega i (Fin.insertNth i (B₂.lo i) x) := by
  rw [adjacent_iff] at hadj
  have hlo : B₁.lo ∘ Fin.succAbove i = B₂.lo ∘ Fin.succAbove i :=
    funext fun k ↦ (hadj.2 (i.succAbove k) (Fin.succAbove_ne i k)).1
  have hhi : B₁.hi ∘ Fin.succAbove i = B₂.hi ∘ Fin.succAbove i :=
    funext fun k ↦ (hadj.2 (i.succAbove k) (Fin.succAbove_ne i k)).2
  rw [hlo, hhi, hadj.1]

/-- For boxes $B_1, B_2$ adjacent in direction $i$, the shared face contribution cancels in the
combined direction-$i$ boundary sum. -/
theorem adjacent_boundary_simplifies {n : ℕ} (B₁ B₂ : CubicalBox (n + 1)) (i : Fin (n + 1))
    (hadj : Adjacent B₁ B₂ i) (omega : CoordNForm n) :
    (boxFaceIntegral omega B₁ i true - boxFaceIntegral omega B₁ i false) +
        (boxFaceIntegral omega B₂ i true - boxFaceIntegral omega B₂ i false) =
      boxFaceIntegral omega B₂ i true - boxFaceIntegral omega B₁ i false := by
  have hcancel : boxFaceIntegral omega B₁ i true = boxFaceIntegral omega B₂ i false := by
    rw [boxFaceIntegral_def, boxFaceIntegral_def]
    exact shared_face_cancel B₁ B₂ i hadj omega
  linarith

/-! ### 4. Paired Codimension-2 Face Cancellation (Subsection 7.2 & Subsection 10.1) -/

/-- Parity reversal between `(i, j)` and `(i.succAbove j, j.predAbove i)` expressed as an
identity of powers of $-1$ in $\mathbb{Z}$. -/
theorem succAbove_predAbove_neg_one_pow {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2)) :
    (-1 : ℤ) ^ ((i.succAbove j : ℕ) + (j.predAbove i : ℕ)) =
      -((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) := by
  by_cases hij : j.castSucc < i
  · have hs : (i.succAbove j : ℕ) = (j : ℕ) := by
      simp [Fin.succAbove_of_castSucc_lt i j hij]
    have hp : (j.predAbove i : ℕ) = (i : ℕ) - 1 := by
      simp [Fin.predAbove_of_castSucc_lt j i hij]
    have hlt : (j : ℕ) < (i : ℕ) := hij
    have hsum : (i.succAbove j : ℕ) + (j.predAbove i : ℕ) + 1 = (i : ℕ) + (j : ℕ) := by
      omega
    rw [← hsum, pow_succ]
    ring
  · have hle : i ≤ j.castSucc := le_of_not_gt hij
    have hs : (i.succAbove j : ℕ) = (j : ℕ) + 1 := by
      simp [Fin.succAbove_of_le_castSucc i j hle]
    have hp : (j.predAbove i : ℕ) = (i : ℕ) := by
      simp [Fin.predAbove_of_le_castSucc j i hle]
    have hsum : (i.succAbove j : ℕ) + (j.predAbove i : ℕ) = (i : ℕ) + (j : ℕ) + 1 := by
      omega
    rw [hsum, pow_succ]
    ring

/-- Sign cancellation for paired codimension-2 faces in the double boundary of a box. -/
theorem bdry_sq_sign_cancel {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2)) (eps eta : Bool) :
    (-1 : ℤ) ^ ((i : ℕ) + eps.toNat) * (-1 : ℤ) ^ ((j : ℕ) + eta.toNat) +
      (-1 : ℤ) ^ ((i.succAbove j : ℕ) + eta.toNat) *
        (-1 : ℤ) ^ ((j.predAbove i : ℕ) + eps.toNat) = 0 := by
  have hpow := succAbove_predAbove_neg_one_pow i j
  calc
    (-1 : ℤ) ^ ((i : ℕ) + eps.toNat) * (-1 : ℤ) ^ ((j : ℕ) + eta.toNat) +
        (-1 : ℤ) ^ ((i.succAbove j : ℕ) + eta.toNat) *
          (-1 : ℤ) ^ ((j.predAbove i : ℕ) + eps.toNat)
      = (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) *
          ((-1 : ℤ) ^ eps.toNat * (-1 : ℤ) ^ eta.toNat) +
        (-1 : ℤ) ^ ((i.succAbove j : ℕ) + (j.predAbove i : ℕ)) *
          ((-1 : ℤ) ^ eps.toNat * (-1 : ℤ) ^ eta.toNat) := by
          simp only [pow_add]
          ring
    _ = 0 := by
          rw [hpow]
          ring

/-- Sign cancellation for the two boundary paths to a codimension-2 face of a cubical box,
equating the sum of signed products $(-1)^{i+\varepsilon}(-1)^{j+\eta} +
(-1)^{\mathrm{succAbove}(i,j)+\eta}(-1)^{\mathrm{predAbove}(j,i)+\varepsilon}$ to $0$. -/
theorem double_boundary_cancels {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2))
    (eps eta : Bool) :
    (-1 : ℤ) ^ ((i : ℕ) + eps.toNat) * (-1 : ℤ) ^ ((j : ℕ) + eta.toNat) +
      (-1 : ℤ) ^ ((i.succAbove j : ℕ) + eta.toNat) *
        (-1 : ℤ) ^ ((j.predAbove i : ℕ) + eps.toNat) = 0 :=
  bdry_sq_sign_cancel i j eps eta

/-- Restriction of a cubical $(n+1)$-box $B$ to its $i$-th codimension-$1$ face (upper when
`upper = true`, lower when `upper = false`), viewed as a cubical $n$-box. -/
def boxFace {n : ℕ} (B : CubicalBox (n + 1)) (i : Fin (n + 1)) (_upper : Bool) :
    CubicalBox n where
  lo := B.lo ∘ Fin.succAbove i
  hi := B.hi ∘ Fin.succAbove i
  hle := fun k ↦ B.hle (i.succAbove k)

/-- Definitional unfolding of `boxFace`. -/
theorem boxFace_def {n : ℕ} (B : CubicalBox (n + 1)) (i : Fin (n + 1)) (upper : Bool) :
    boxFace B i upper =
      ⟨B.lo ∘ Fin.succAbove i, B.hi ∘ Fin.succAbove i, fun k ↦ B.hle (i.succAbove k)⟩ :=
  rfl

/-- Lower bounds of `boxFace B i upper`. -/
@[simp]
theorem boxFace_lo {n : ℕ} (B : CubicalBox (n + 1)) (i : Fin (n + 1)) (upper : Bool) :
    (boxFace B i upper).lo = B.lo ∘ Fin.succAbove i :=
  rfl

/-- Upper bounds of `boxFace B i upper`. -/
@[simp]
theorem boxFace_hi {n : ℕ} (B : CubicalBox (n + 1)) (i : Fin (n + 1)) (upper : Bool) :
    (boxFace B i upper).hi = B.hi ∘ Fin.succAbove i :=
  rfl

/-- Geometric face-of-face identity: the two paths `(i, j)` and
`(i.succAbove j, j.predAbove i)` reach the exact same codimension-2 face box. -/
theorem double_boundary_same_face {n : ℕ} (B : CubicalBox (n + 3))
    (i : Fin (n + 3)) (j : Fin (n + 2)) (eps eta : Bool) :
    boxFace (boxFace B i eps) j eta =
      boxFace (boxFace B (i.succAbove j) eta) (j.predAbove i) eps := by
  ext k
  · simp only [boxFace_lo, Function.comp_apply]
    exact congrArg B.lo (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
  · simp only [boxFace_hi, Function.comp_apply]
    exact congrArg B.hi (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm

/-- Geometric and algebraic codimension-2 face cancellation for a cubical $(n+3)$-box $B$:
the two boundary paths reach the same face box with opposite signs. -/
theorem bdry_sq_geometric {n : ℕ} (B : CubicalBox (n + 3))
    (i : Fin (n + 3)) (j : Fin (n + 2)) (eps eta : Bool) :
    boxFace (boxFace B i eps) j eta =
        boxFace (boxFace B (i.succAbove j) eta) (j.predAbove i) eps ∧
      (-1 : ℤ) ^ ((i : ℕ) + eps.toNat) * (-1 : ℤ) ^ ((j : ℕ) + eta.toNat) +
        (-1 : ℤ) ^ ((i.succAbove j : ℕ) + eta.toNat) *
          (-1 : ℤ) ^ ((j.predAbove i : ℕ) + eps.toNat) = 0 :=
  ⟨double_boundary_same_face B i j eps eta, bdry_sq_sign_cancel i j eps eta⟩

end Papers.arxiv_2605_01028
