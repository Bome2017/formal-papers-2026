module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 3: Loops for Kinematics", arXiv:2603.16488 (v1),
   https://arxiv.org/abs/2603.16488v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# 4D Exterior Algebra and Virtual Work for 3D Frames

Formalizes the 4-dimensional Euclidean exterior-algebra framework and the 4D Virtual Work
identity for rigid-jointed 3D frames from Allan McRobie's *A Complete Graphic Statics for
Rigid-Jointed 3D Frames. Part 3: Loops for Kinematics* (`arXiv:2603.16488v1`).

## Main declarations

- `E4`, `E3`, `Ext4`: canonical 4D and 3D real Euclidean spaces and the exterior algebra
  $\Lambda(\mathbb{R}^4)$.
- `b4`, `b3`, `e4`, `extBasis`, `extCoordEquiv`: standard orthonormal bases, exterior basis
  vectors, the induced basis on `Ext4` indexed by `Finset (Fin 4)`, and coordinate equivalence.
- `extIntegral`: Bochner interval integral on `Ext4` transported through `extCoordEquiv`, with
  linearity, multiplication, and Fundamental Theorem of Calculus lemmas.
- `spatialEmbed`, `spatialBivector`, `flagBivector`, `stressBivector`, `dispBivector`: 3D-to-4D
  spatial embedding and bivector representations of force, moment, rotation, and translation.
- `unitVol3`, `unitVol4`, `vol4Coeff`, `virtualWork4D_eq`, `vol4Coeff_virtualWork4D`: oriented
  3-volume and 4-volume elements and the 4D Virtual Work wedge-product theorem.
- `euclidQuad4`, `cl4`, `equivExterior_cl4_mul_general`, `equivExterior_cl4_mul`,
  `clifford_virtualWork4D_eq`: Clifford algebra shorthand bridge on $\mathbb{R}^4$.

## Source correspondence

- Section 1.1 (`euclidQuad4`, `cl4`, `equivExterior_cl4_mul_general`, `equivExterior_cl4_mul`,
  `clifford_virtualWork4D_eq`): general Clifford-to-exterior product decomposition
  $\mathbf{u}\mathbf{v} = \mathbf{u} \cdot \mathbf{v} + \mathbf{u} \wedge \mathbf{v}$ and
  Clifford product shorthand for orthogonal basis wedge products.
- Section 1.2, Equations (3)–(8) (`spatialBivector`, `flagBivector`, `stressBivector`,
  `dispBivector`): 6-component bivector representations of stress resultants and generalized
  infinitesimal displacements.
- Section 2, Equations (9)–(10) (`unitVol3`, `unitVol4`, `virtualWork4D_eq`,
  `vol4Coeff_virtualWork4D`): Virtual Work as an oriented 4-volume.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2603_16488

/-! ### 1. Canonical 4D and 3D Euclidean spaces and exterior algebra -/

/-- Canonical 4-dimensional real Euclidean space, with coordinate `0` carrying the stress function
and coordinates `1, 2, 3` carrying physical 3-space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Canonical 3-dimensional real Euclidean space representing physical space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Exterior algebra over canonical 4-dimensional real Euclidean space. -/
abbrev Ext4 := ExteriorAlgebra ℝ E4

/-- Standard orthonormal basis of `E4`. -/
noncomputable def b4 : OrthonormalBasis (Fin 4) ℝ E4 :=
  EuclideanSpace.basisFun (Fin 4) ℝ

theorem b4_def : b4 = EuclideanSpace.basisFun (Fin 4) ℝ :=
  rfl

/-- Standard orthonormal basis of `E3`. -/
noncomputable def b3 : OrthonormalBasis (Fin 3) ℝ E3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

theorem b3_def : b3 = EuclideanSpace.basisFun (Fin 3) ℝ :=
  rfl

/-- Standard basis 1-vectors in `Ext4`. -/
noncomputable def e4 (i : Fin 4) : Ext4 :=
  ExteriorAlgebra.ι ℝ (b4 i)

theorem e4_def (i : Fin 4) : e4 i = ExteriorAlgebra.ι ℝ (b4 i) :=
  rfl

@[simp]
theorem e4_mul_self (i : Fin 4) : e4 i * e4 i = 0 :=
  ExteriorAlgebra.ι_sq_zero (b4 i)

/-- Anticommutativity sum identity `e4 i * e4 j + e4 j * e4 i = 0` for basis 1-vectors. -/
theorem e4_mul_add_swap (i j : Fin 4) : e4 i * e4 j + e4 j * e4 i = 0 :=
  ExteriorAlgebra.ι_add_mul_swap (b4 i) (b4 j)

/-- Anticommutativity `e4 i * e4 j = -(e4 j * e4 i)` for standard basis 1-vectors in `Ext4`. -/
theorem e4_mul_comm (i j : Fin 4) : e4 i * e4 j = -(e4 j * e4 i) :=
  eq_neg_of_add_eq_zero_left (e4_mul_add_swap i j)

/-- Canonical basis of `Ext4` indexed by subsets of `Fin 4`. -/
noncomputable def extBasis : Module.Basis (Finset (Fin 4)) ℝ Ext4 :=
  b4.toBasis.ExteriorAlgebra

theorem extBasis_def : extBasis = b4.toBasis.ExteriorAlgebra :=
  rfl

/-- Coordinate equivalence between `Ext4` and `Finset (Fin 4) → ℝ`. -/
noncomputable def extCoordEquiv : Ext4 ≃ₗ[ℝ] (Finset (Fin 4) → ℝ) :=
  extBasis.equivFun

theorem extCoordEquiv_def : extCoordEquiv = extBasis.equivFun :=
  rfl

theorem extCoordEquiv_repr_apply (ω : Ext4) (s : Finset (Fin 4)) :
    extCoordEquiv ω s = extBasis.repr ω s :=
  rfl

@[simp]
theorem extCoordEquiv_apply (s : Finset (Fin 4)) :
    extCoordEquiv (extBasis s) = Pi.single s 1 := by
  ext t
  by_cases h : s = t <;> simp [extCoordEquiv_def, Module.Basis.equivFun_self, h, eq_comm]

@[simp]
theorem extCoordEquiv_symm_single (s : Finset (Fin 4)) (r : ℝ) :
    extCoordEquiv.symm (Pi.single s r) = r • extBasis s := by
  have h : Pi.single s r = r • extCoordEquiv (extBasis s) := by
    ext t
    rw [extCoordEquiv_apply, Pi.smul_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  rw [h, map_smul, extCoordEquiv.symm_apply_apply]

theorem extCoordEquiv_symm_single_one (s : Finset (Fin 4)) :
    extCoordEquiv.symm (Pi.single s 1) = extBasis s := by
  simp

private theorem extBasis_of_strictMono {n : ℕ} (s : Finset (Fin 4)) (hs : s.card = n)
    (f : Fin n → Fin 4) (hmem : ∀ k, f k ∈ s) (hmono : StrictMono f) :
    extBasis s = ExteriorAlgebra.ιMulti ℝ n (fun k ↦ b4 (f k)) := by
  rw [extBasis, ExteriorAlgebra.basis_apply_ofCard b4.toBasis hs]
  simp only [ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  have hord : ⇑((Set.powersetCard.ofCard hs).val.orderEmbOfFin
      (Set.powersetCard.ofCard hs).prop) = f := by
    symm
    apply Finset.orderEmbOfFin_unique
    · intro k
      simpa using hmem k
    · exact hmono
  change ExteriorAlgebra.ιMulti ℝ n (b4.toBasis ∘
    ⇑((Set.powersetCard.ofCard hs).val.orderEmbOfFin (Set.powersetCard.ofCard hs).prop)) = _
  rw [hord]
  rfl

private theorem extBasis_pair {i j : Fin 4} (hij : i < j) :
    extBasis {i, j} = e4 i * e4 j := by
  rw [extBasis_of_strictMono {i, j} (Finset.card_pair hij.ne) ![i, j]
    (fun k ↦ by fin_cases k <;> simp)
    (Fin.strictMono_iff_lt_succ.2 (fun k ↦ by fin_cases k; exact hij))]
  simp [ExteriorAlgebra.ιMulti_apply, e4, Matrix.vecTail]

private theorem extBasis_univ : extBasis Finset.univ = e4 0 * e4 1 * e4 2 * e4 3 := by
  rw [extBasis_of_strictMono Finset.univ (Finset.card_fin 4) id
    (fun k ↦ Finset.mem_univ k) strictMono_id]
  simp [ExteriorAlgebra.ιMulti_apply, e4, mul_assoc, Matrix.vecTail]

/-! ### 2. Bochner interval integral on `Ext4` -/

/-- Bochner interval integral of an `Ext4`-valued function transported via `extCoordEquiv`. -/
noncomputable def extIntegral (a b : ℝ) (f : ℝ → Ext4) : Ext4 :=
  extCoordEquiv.symm (∫ t in a..b, extCoordEquiv (f t))

theorem extIntegral_def (a b : ℝ) (f : ℝ → Ext4) :
    extIntegral a b f = extCoordEquiv.symm (∫ t in a..b, extCoordEquiv (f t)) :=
  rfl

@[simp]
theorem extCoordEquiv_extIntegral (a b : ℝ) (f : ℝ → Ext4) :
    extCoordEquiv (extIntegral a b f) = ∫ t in a..b, extCoordEquiv (f t) :=
  extCoordEquiv.apply_symm_apply _

@[simp]
theorem extIntegral_same (a : ℝ) (f : ℝ → Ext4) :
    extIntegral a a f = 0 := by
  simp [extIntegral]

/-- Reversing the limits of integration negates `extIntegral b a f` to `-extIntegral a b f`. -/
theorem extIntegral_symm (a b : ℝ) (f : ℝ → Ext4) :
    extIntegral b a f = -extIntegral a b f := by
  rw [extIntegral_def, intervalIntegral.integral_symm, map_neg, extIntegral_def]

/-- Interval integral of a constant `Ext4`-valued function `c` over `a..b` equals `(b - a) • c`. -/
theorem extIntegral_const (a b : ℝ) (c : Ext4) :
    extIntegral a b (fun _ ↦ c) = (b - a) • c := by
  simp [extIntegral]

/-- Interval integral of a scalar function `g` scaling a constant `c : Ext4` factors out `c`. -/
theorem extIntegral_smul_const (a b : ℝ) (g : ℝ → ℝ) (c : Ext4) :
    extIntegral a b (fun t ↦ g t • c) = (∫ t in a..b, g t) • c := by
  simp [extIntegral, intervalIntegral.integral_smul_const]

/-- Additivity of `extIntegral` for coordinatewise interval-integrable functions on `a..b`. -/
theorem extIntegral_add {a b : ℝ} {f g : ℝ → Ext4}
    (hf : IntervalIntegrable (extCoordEquiv ∘ f) volume a b)
    (hg : IntervalIntegrable (extCoordEquiv ∘ g) volume a b) :
    extIntegral a b (fun t ↦ f t + g t) = extIntegral a b f + extIntegral a b g := by
  simp only [extIntegral_def, map_add]
  exact (congrArg extCoordEquiv.symm (intervalIntegral.integral_add hf hg)).trans (map_add _ _ _)

/-- Linearity with respect to subtraction for coordinatewise interval-integrable functions. -/
theorem extIntegral_sub {a b : ℝ} {f g : ℝ → Ext4}
    (hf : IntervalIntegrable (extCoordEquiv ∘ f) volume a b)
    (hg : IntervalIntegrable (extCoordEquiv ∘ g) volume a b) :
    extIntegral a b (fun t ↦ f t - g t) = extIntegral a b f - extIntegral a b g := by
  simp only [extIntegral_def, map_sub]
  exact (congrArg extCoordEquiv.symm (intervalIntegral.integral_sub hf hg)).trans (map_sub _ _ _)

/-- Negating the integrand negates `extIntegral a b f`. -/
theorem extIntegral_neg (a b : ℝ) (f : ℝ → Ext4) :
    extIntegral a b (fun t ↦ -f t) = -extIntegral a b f := by
  simp [extIntegral]

/-- Constant real scalar multiplication commutes with `extIntegral a b`. -/
theorem extIntegral_smul (a b : ℝ) (r : ℝ) (f : ℝ → Ext4) :
    extIntegral a b (fun t ↦ r • f t) = r • extIntegral a b f := by
  simp [extIntegral]

/-- An ℝ-linear endomorphism `L : Ext4 →ₗ[ℝ] Ext4` commutes with `extIntegral a b` for
coordinatewise interval-integrable functions. -/
theorem extIntegral_linear_comp {a b : ℝ} (L : Ext4 →ₗ[ℝ] Ext4) {f : ℝ → Ext4}
    (hf : IntervalIntegrable (extCoordEquiv ∘ f) volume a b) :
    extIntegral a b (fun t ↦ L (f t)) = L (extIntegral a b f) := by
  let T : (Finset (Fin 4) → ℝ) →ₗ[ℝ] (Finset (Fin 4) → ℝ) :=
    (extCoordEquiv.toLinearMap.comp L).comp extCoordEquiv.symm.toLinearMap
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm
    (LinearMap.toContinuousLinearMap T) hf
  have hfun : (fun x ↦ (LinearMap.toContinuousLinearMap T) ((extCoordEquiv ∘ f) x)) =
      fun t ↦ extCoordEquiv (L (f t)) := by
    ext t s
    simp [T]
  rw [hfun] at hcomm
  rw [extIntegral_def, hcomm]
  change extCoordEquiv.symm (extCoordEquiv (L (extCoordEquiv.symm
    (∫ x in a..b, (extCoordEquiv ∘ f) x)))) = L (extIntegral a b f)
  rw [extCoordEquiv.symm_apply_apply]
  rfl

/-- Right multiplication by a constant `c : Ext4` commutes with `extIntegral a b` for
coordinatewise interval-integrable functions. -/
theorem extIntegral_mul_const {a b : ℝ} {f : ℝ → Ext4}
    (hf : IntervalIntegrable (extCoordEquiv ∘ f) volume a b) (c : Ext4) :
    extIntegral a b (fun t ↦ f t * c) = extIntegral a b f * c :=
  extIntegral_linear_comp (LinearMap.mulRight ℝ c) hf

/-- Left multiplication by a constant `c : Ext4` commutes with `extIntegral a b` for
coordinatewise interval-integrable functions. -/
theorem extIntegral_const_mul {a b : ℝ} (c : Ext4) {f : ℝ → Ext4}
    (hf : IntervalIntegrable (extCoordEquiv ∘ f) volume a b) :
    extIntegral a b (fun t ↦ c * f t) = c * extIntegral a b f :=
  extIntegral_linear_comp (LinearMap.mulLeft ℝ c) hf

/-- Interval additivity `extIntegral a b f + extIntegral b c f = extIntegral a c f` for
functions coordinatewise interval-integrable on `a..b` and `b..c`. -/
theorem extIntegral_add_adjacent_intervals {a b c : ℝ} {f : ℝ → Ext4}
    (hab : IntervalIntegrable (extCoordEquiv ∘ f) volume a b)
    (hbc : IntervalIntegrable (extCoordEquiv ∘ f) volume b c) :
    extIntegral a b f + extIntegral b c f = extIntegral a c f := by
  rw [extIntegral_def, extIntegral_def, ← map_add]
  exact congrArg extCoordEquiv.symm (intervalIntegral.integral_add_adjacent_intervals hab hbc)

/-- Functions agreeing on the unordered interval `Set.uIcc a b` have equal `extIntegral`. -/
theorem extIntegral_congr {a b : ℝ} {f g : ℝ → Ext4} (h : Set.EqOn f g (Set.uIcc a b)) :
    extIntegral a b f = extIntegral a b g := by
  rw [extIntegral_def, extIntegral_def]
  congr 1
  exact intervalIntegral.integral_congr fun t ht ↦ congrArg extCoordEquiv (h ht)

private def coordProj (s : Finset (Fin 4)) : (Finset (Fin 4) → ℝ) →L[ℝ] ℝ where
  toFun c := c s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply s

/-- Fundamental theorem of calculus for `extIntegral`. -/
theorem extIntegral_eq_sub_of_hasDerivAt {a b : ℝ} {F f : ℝ → Ext4}
    (hderiv : ∀ t ∈ Set.uIcc a b, ∀ s : Finset (Fin 4),
      HasDerivAt (fun x ↦ extCoordEquiv (F x) s) (extCoordEquiv (f t) s) t)
    (hcont : ContinuousOn (extCoordEquiv ∘ f) (Set.uIcc a b)) :
    extIntegral a b f = F b - F a := by
  apply extCoordEquiv.injective
  ext s
  rw [extCoordEquiv_extIntegral, map_sub, Pi.sub_apply]
  have hint : IntervalIntegrable (extCoordEquiv ∘ f) volume a b :=
    hcont.intervalIntegrable
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (coordProj s) hint
  have hfun : (fun x ↦ coordProj s ((extCoordEquiv ∘ f) x)) =
      fun t ↦ extCoordEquiv (f t) s := rfl
  rw [hfun] at hcomm
  change coordProj s (∫ x in a..b, (extCoordEquiv ∘ f) x) =
    extCoordEquiv (F b) s - extCoordEquiv (F a) s
  rw [← hcomm]
  have hcontS : ContinuousOn (fun t ↦ extCoordEquiv (f t) s) (Set.uIcc a b) :=
    (coordProj s).continuous.comp_continuousOn hcont
  have hintS : IntervalIntegrable (fun t ↦ extCoordEquiv (f t) s) volume a b :=
    hcontS.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hderiv t ht s) hintS

/-! ### 3. Stress resultant and generalized infinitesimal displacement bivectors -/

/-- Canonical embedding of physical 3-space `E3` into the spatial coordinates `1, 2, 3` of `E4`. -/
noncomputable def spatialEmbed : E3 →ₗ[ℝ] E4 where
  toFun v := ∑ i : Fin 3, v i • b4 i.succ
  map_add' u v := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

theorem spatialEmbed_def (v : E3) :
    spatialEmbed v = ∑ i : Fin 3, v i • b4 i.succ :=
  rfl

@[simp]
theorem spatialEmbed_apply_zero (v : E3) :
    spatialEmbed v 0 = 0 := by
  simp [spatialEmbed_def, b4, Fin.succ_ne_zero]

@[simp]
theorem spatialEmbed_apply_succ (v : E3) (i : Fin 3) :
    spatialEmbed v i.succ = v i := by
  rw [spatialEmbed_def]
  simp [b4, Pi.single_apply]

@[simp]
theorem spatialEmbed_b3 (i : Fin 3) :
    spatialEmbed (b3 i) = b4 i.succ := by
  rw [spatialEmbed_def]
  simp [b3]

@[simp]
theorem inner_spatialEmbed_spatialEmbed (u v : E3) :
    ⟪spatialEmbed u, spatialEmbed v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_succ]
  simp [mul_comm]

/-- Injectivity of the canonical spatial embedding `spatialEmbed : E3 →ₗ[ℝ] E4`. -/
theorem spatialEmbed_injective : Function.Injective spatialEmbed := by
  intro u v huv
  ext i
  have h := congrArg (fun w : E4 ↦ w i.succ) huv
  simpa using h

/-- Spatial bivector map sending `(v₀, v₁, v₂)` to
`v₀ • (e4 2 * e4 3) + v₁ • (e4 3 * e4 1) + v₂ • (e4 1 * e4 2)`. -/
noncomputable def spatialBivector : E3 →ₗ[ℝ] Ext4 where
  toFun v := v 0 • (e4 2 * e4 3) + v 1 • (e4 3 * e4 1) + v 2 • (e4 1 * e4 2)
  map_add' u v := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r v := by
    simp only [PiLp.smul_apply, smul_eq_mul, smul_add, mul_smul, RingHom.id_apply]

theorem spatialBivector_def (v : E3) :
    spatialBivector v = v 0 • (e4 2 * e4 3) + v 1 • (e4 3 * e4 1) + v 2 • (e4 1 * e4 2) :=
  rfl

private theorem spatialBivector_eq_basis (v : E3) :
    spatialBivector v =
      v 0 • extBasis {2, 3} + (-v 1) • extBasis {1, 3} + v 2 • extBasis {1, 2} := by
  rw [spatialBivector_def, ← extBasis_pair (by decide : (2 : Fin 4) < 3),
    ← extBasis_pair (by decide : (1 : Fin 4) < 2), e4_mul_comm 3 1,
    ← extBasis_pair (by decide : (1 : Fin 4) < 3), smul_neg, neg_smul]

@[simp]
theorem extCoordEquiv_spatialBivector_pair23 (v : E3) :
    extCoordEquiv (spatialBivector v) {2, 3} = v 0 := by
  rw [spatialBivector_eq_basis]
  simp [show ({2, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
    show ({2, 3} : Finset (Fin 4)) ≠ {1, 2} by decide]

@[simp]
theorem extCoordEquiv_spatialBivector_pair13 (v : E3) :
    extCoordEquiv (spatialBivector v) {1, 3} = -v 1 := by
  rw [spatialBivector_eq_basis]
  simp [show ({1, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
    show ({1, 3} : Finset (Fin 4)) ≠ {1, 2} by decide]

@[simp]
theorem extCoordEquiv_spatialBivector_pair12 (v : E3) :
    extCoordEquiv (spatialBivector v) {1, 2} = v 2 := by
  rw [spatialBivector_eq_basis]
  simp [show ({1, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
    show ({1, 2} : Finset (Fin 4)) ≠ {1, 3} by decide]

@[simp]
theorem extCoordEquiv_spatialBivector_pair01 (v : E3) :
    extCoordEquiv (spatialBivector v) {0, 1} = 0 := by
  rw [spatialBivector_eq_basis]
  simp [show ({0, 1} : Finset (Fin 4)) ≠ {2, 3} by decide,
    show ({0, 1} : Finset (Fin 4)) ≠ {1, 3} by decide,
    show ({0, 1} : Finset (Fin 4)) ≠ {1, 2} by decide]

@[simp]
theorem extCoordEquiv_spatialBivector_pair02 (v : E3) :
    extCoordEquiv (spatialBivector v) {0, 2} = 0 := by
  rw [spatialBivector_eq_basis]
  simp [show ({0, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
    show ({0, 2} : Finset (Fin 4)) ≠ {1, 3} by decide,
    show ({0, 2} : Finset (Fin 4)) ≠ {1, 2} by decide]

@[simp]
theorem extCoordEquiv_spatialBivector_pair03 (v : E3) :
    extCoordEquiv (spatialBivector v) {0, 3} = 0 := by
  rw [spatialBivector_eq_basis]
  simp [show ({0, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
    show ({0, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
    show ({0, 3} : Finset (Fin 4)) ≠ {1, 2} by decide]

@[simp]
theorem extCoordEquiv_spatialBivector_univ (v : E3) :
    extCoordEquiv (spatialBivector v) Finset.univ = 0 := by
  rw [spatialBivector_eq_basis]
  simp [show (Finset.univ : Finset (Fin 4)) ≠ {2, 3} by decide,
    show (Finset.univ : Finset (Fin 4)) ≠ {1, 3} by decide,
    show (Finset.univ : Finset (Fin 4)) ≠ {1, 2} by decide]

/-- Flag bivector map sending `v` to `e4 0 * ExteriorAlgebra.ι ℝ (spatialEmbed v)`. -/
noncomputable def flagBivector : E3 →ₗ[ℝ] Ext4 where
  toFun v := e4 0 * ExteriorAlgebra.ι ℝ (spatialEmbed v)
  map_add' u v := by
    simp only [map_add, mul_add]
  map_smul' r v := by
    simp only [map_smul, mul_smul_comm, RingHom.id_apply]

theorem flagBivector_def (v : E3) :
    flagBivector v = e4 0 * ExteriorAlgebra.ι ℝ (spatialEmbed v) :=
  rfl

/-- Expansion of `flagBivector v` as `∑ i : Fin 3, v i • (e4 0 * e4 i.succ)`. -/
theorem flagBivector_eq_sum (v : E3) :
    flagBivector v = ∑ i : Fin 3, v i • (e4 0 * e4 i.succ) := by
  rw [flagBivector_def, spatialEmbed_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, mul_smul_comm]
  rfl

private theorem flagBivector_eq_basis (v : E3) :
    flagBivector v =
      v 0 • extBasis {0, 1} + v 1 • extBasis {0, 2} + v 2 • extBasis {0, 3} := by
  rw [flagBivector_eq_sum, Fin.sum_univ_three]
  have h1 : e4 0 * e4 (Fin.succ 0) = extBasis {0, 1} := (extBasis_pair (by decide)).symm
  have h2 : e4 0 * e4 (Fin.succ 1) = extBasis {0, 2} := (extBasis_pair (by decide)).symm
  have h3 : e4 0 * e4 (Fin.succ 2) = extBasis {0, 3} := (extBasis_pair (by decide)).symm
  rw [h1, h2, h3]

@[simp]
theorem extCoordEquiv_flagBivector_pair01 (v : E3) :
    extCoordEquiv (flagBivector v) {0, 1} = v 0 := by
  rw [flagBivector_eq_basis]
  simp [show ({0, 1} : Finset (Fin 4)) ≠ {0, 2} by decide,
    show ({0, 1} : Finset (Fin 4)) ≠ {0, 3} by decide]

@[simp]
theorem extCoordEquiv_flagBivector_pair02 (v : E3) :
    extCoordEquiv (flagBivector v) {0, 2} = v 1 := by
  rw [flagBivector_eq_basis]
  simp [show ({0, 2} : Finset (Fin 4)) ≠ {0, 1} by decide,
    show ({0, 2} : Finset (Fin 4)) ≠ {0, 3} by decide]

@[simp]
theorem extCoordEquiv_flagBivector_pair03 (v : E3) :
    extCoordEquiv (flagBivector v) {0, 3} = v 2 := by
  rw [flagBivector_eq_basis]
  simp [show ({0, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
    show ({0, 3} : Finset (Fin 4)) ≠ {0, 2} by decide]

@[simp]
theorem extCoordEquiv_flagBivector_pair23 (v : E3) :
    extCoordEquiv (flagBivector v) {2, 3} = 0 := by
  rw [flagBivector_eq_basis]
  simp [show ({2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
    show ({2, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
    show ({2, 3} : Finset (Fin 4)) ≠ {0, 3} by decide]

@[simp]
theorem extCoordEquiv_flagBivector_pair13 (v : E3) :
    extCoordEquiv (flagBivector v) {1, 3} = 0 := by
  rw [flagBivector_eq_basis]
  simp [show ({1, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
    show ({1, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
    show ({1, 3} : Finset (Fin 4)) ≠ {0, 3} by decide]

@[simp]
theorem extCoordEquiv_flagBivector_pair12 (v : E3) :
    extCoordEquiv (flagBivector v) {1, 2} = 0 := by
  rw [flagBivector_eq_basis]
  simp [show ({1, 2} : Finset (Fin 4)) ≠ {0, 1} by decide,
    show ({1, 2} : Finset (Fin 4)) ≠ {0, 2} by decide,
    show ({1, 2} : Finset (Fin 4)) ≠ {0, 3} by decide]

@[simp]
theorem extCoordEquiv_flagBivector_univ (v : E3) :
    extCoordEquiv (flagBivector v) Finset.univ = 0 := by
  rw [flagBivector_eq_basis]
  simp [show (Finset.univ : Finset (Fin 4)) ≠ {0, 1} by decide,
    show (Finset.univ : Finset (Fin 4)) ≠ {0, 2} by decide,
    show (Finset.univ : Finset (Fin 4)) ≠ {0, 3} by decide]

/-- 4D stress resultant bivector `R = F + M` representing force `F` and moment `M`. -/
noncomputable def stressBivector (F M : E3) : Ext4 :=
  spatialBivector F + flagBivector M

theorem stressBivector_def (F M : E3) :
    stressBivector F M = spatialBivector F + flagBivector M :=
  rfl

@[simp]
theorem extCoordEquiv_stressBivector_pair23 (F M : E3) :
    extCoordEquiv (stressBivector F M) {2, 3} = F 0 := by
  simp [stressBivector_def]

@[simp]
theorem extCoordEquiv_stressBivector_pair13 (F M : E3) :
    extCoordEquiv (stressBivector F M) {1, 3} = -F 1 := by
  simp [stressBivector_def]

@[simp]
theorem extCoordEquiv_stressBivector_pair12 (F M : E3) :
    extCoordEquiv (stressBivector F M) {1, 2} = F 2 := by
  simp [stressBivector_def]

@[simp]
theorem extCoordEquiv_stressBivector_pair01 (F M : E3) :
    extCoordEquiv (stressBivector F M) {0, 1} = M 0 := by
  simp [stressBivector_def]

@[simp]
theorem extCoordEquiv_stressBivector_pair02 (F M : E3) :
    extCoordEquiv (stressBivector F M) {0, 2} = M 1 := by
  simp [stressBivector_def]

@[simp]
theorem extCoordEquiv_stressBivector_pair03 (F M : E3) :
    extCoordEquiv (stressBivector F M) {0, 3} = M 2 := by
  simp [stressBivector_def]

@[simp]
theorem extCoordEquiv_stressBivector_univ (F M : E3) :
    extCoordEquiv (stressBivector F M) Finset.univ = 0 := by
  simp [stressBivector_def]

/-- Generalized infinitesimal displacement bivector `Y = Θ + U` representing rotation `θ`
and translation `u`. -/
noncomputable def dispBivector (θ u : E3) : Ext4 :=
  spatialBivector θ + flagBivector u

theorem dispBivector_def (θ u : E3) :
    dispBivector θ u = spatialBivector θ + flagBivector u :=
  rfl

@[simp]
theorem extCoordEquiv_dispBivector_pair23 (θ u : E3) :
    extCoordEquiv (dispBivector θ u) {2, 3} = θ 0 := by
  simp [dispBivector_def]

@[simp]
theorem extCoordEquiv_dispBivector_pair13 (θ u : E3) :
    extCoordEquiv (dispBivector θ u) {1, 3} = -θ 1 := by
  simp [dispBivector_def]

@[simp]
theorem extCoordEquiv_dispBivector_pair12 (θ u : E3) :
    extCoordEquiv (dispBivector θ u) {1, 2} = θ 2 := by
  simp [dispBivector_def]

@[simp]
theorem extCoordEquiv_dispBivector_pair01 (θ u : E3) :
    extCoordEquiv (dispBivector θ u) {0, 1} = u 0 := by
  simp [dispBivector_def]

@[simp]
theorem extCoordEquiv_dispBivector_pair02 (θ u : E3) :
    extCoordEquiv (dispBivector θ u) {0, 2} = u 1 := by
  simp [dispBivector_def]

@[simp]
theorem extCoordEquiv_dispBivector_pair03 (θ u : E3) :
    extCoordEquiv (dispBivector θ u) {0, 3} = u 2 := by
  simp [dispBivector_def]

@[simp]
theorem extCoordEquiv_dispBivector_univ (θ u : E3) :
    extCoordEquiv (dispBivector θ u) Finset.univ = 0 := by
  simp [dispBivector_def]

theorem stressBivector_eq_iff (F₁ M₁ F₂ M₂ : E3) :
    stressBivector F₁ M₁ = stressBivector F₂ M₂ ↔ F₁ = F₂ ∧ M₁ = M₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · ext i
    fin_cases i
    · simpa using congrArg (fun ω ↦ extCoordEquiv ω {2, 3}) h
    · have h13 := congrArg (fun ω ↦ extCoordEquiv ω {1, 3}) h
      simp only [extCoordEquiv_stressBivector_pair13, neg_inj] at h13
      exact h13
    · simpa using congrArg (fun ω ↦ extCoordEquiv ω {1, 2}) h
  · ext i
    fin_cases i
    · simpa using congrArg (fun ω ↦ extCoordEquiv ω {0, 1}) h
    · simpa using congrArg (fun ω ↦ extCoordEquiv ω {0, 2}) h
    · simpa using congrArg (fun ω ↦ extCoordEquiv ω {0, 3}) h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Injectivity of the stress resultant bivector map `(F, M) ↦ stressBivector F M`. -/
theorem stressBivector_injective :
    Function.Injective (fun p : E3 × E3 ↦ stressBivector p.1 p.2) := by
  rintro ⟨F₁, M₁⟩ ⟨F₂, M₂⟩ h
  rw [stressBivector_eq_iff] at h
  exact Prod.ext h.1 h.2

theorem dispBivector_eq_iff (θ₁ u₁ θ₂ u₂ : E3) :
    dispBivector θ₁ u₁ = dispBivector θ₂ u₂ ↔ θ₁ = θ₂ ∧ u₁ = u₂ :=
  stressBivector_eq_iff θ₁ u₁ θ₂ u₂

/-- Injectivity of the displacement bivector map `(θ, u) ↦ dispBivector θ u`. -/
theorem dispBivector_injective :
    Function.Injective (fun p : E3 × E3 ↦ dispBivector p.1 p.2) :=
  stressBivector_injective

/-! ### 4. Top 3-volume and 4-volume elements and 4D Virtual Work -/

/-- Oriented unit 3-volume element `e4 1 * e4 2 * e4 3` in physical 3-space. -/
noncomputable def unitVol3 : Ext4 :=
  e4 1 * e4 2 * e4 3

theorem unitVol3_def : unitVol3 = e4 1 * e4 2 * e4 3 :=
  rfl

/-- Oriented unit 4-volume top form `e4 0 * e4 1 * e4 2 * e4 3` in 4D space. -/
noncomputable def unitVol4 : Ext4 :=
  e4 0 * e4 1 * e4 2 * e4 3

theorem unitVol4_def : unitVol4 = e4 0 * e4 1 * e4 2 * e4 3 :=
  rfl

/-- Wedge product of `e4 0` with the oriented unit 3-volume `unitVol3` equals `unitVol4`. -/
theorem e4_zero_mul_unitVol3 : e4 0 * unitVol3 = unitVol4 := by
  simp [unitVol3_def, unitVol4_def, mul_assoc]

@[simp]
theorem extCoordEquiv_unitVol4_univ :
    extCoordEquiv unitVol4 Finset.univ = 1 := by
  rw [unitVol4_def, ← extBasis_univ]
  simp

/-- Nonvanishing of the oriented unit 4-volume element `unitVol4` in `Ext4`. -/
theorem unitVol4_ne_zero : unitVol4 ≠ 0 := by
  intro h
  have h1 : extCoordEquiv unitVol4 Finset.univ = 1 := extCoordEquiv_unitVol4_univ
  rw [h, map_zero] at h1
  simp at h1

/-- Linear functional extracting the top 4-volume coefficient (`Finset.univ` coordinate) of `ω`. -/
noncomputable def vol4Coeff : Ext4 →ₗ[ℝ] ℝ where
  toFun ω := extCoordEquiv ω Finset.univ
  map_add' ω₁ ω₂ := by simp
  map_smul' r ω := by simp

theorem vol4Coeff_def (ω : Ext4) :
    vol4Coeff ω = extCoordEquiv ω Finset.univ :=
  rfl

/-- Top 4-volume coefficient of `r • unitVol4` equals `r`. -/
theorem vol4Coeff_smul_unitVol4 (r : ℝ) :
    vol4Coeff (r • unitVol4) = r := by
  simp [vol4Coeff_def]

@[simp]
theorem vol4Coeff_unitVol4 :
    vol4Coeff unitVol4 = 1 := by
  simpa using vol4Coeff_smul_unitVol4 1

private theorem e4_23_mul_01 : (e4 2 * e4 3) * (e4 0 * e4 1) = unitVol4 := by
  calc
    (e4 2 * e4 3) * (e4 0 * e4 1)
      = e4 2 * (e4 3 * e4 0) * e4 1 := by simp only [mul_assoc]
    _ = e4 2 * (-(e4 0 * e4 3)) * e4 1 := by rw [e4_mul_comm 3 0]
    _ = -((e4 2 * e4 0) * e4 3 * e4 1) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -((-(e4 0 * e4 2)) * e4 3 * e4 1) := by rw [e4_mul_comm 2 0]
    _ = e4 0 * e4 2 * (e4 3 * e4 1) := by simp only [neg_mul, neg_neg, mul_assoc]
    _ = e4 0 * e4 2 * (-(e4 1 * e4 3)) := by rw [e4_mul_comm 3 1]
    _ = -(e4 0 * (e4 2 * e4 1) * e4 3) := by simp only [mul_neg, mul_assoc]
    _ = -(e4 0 * (-(e4 1 * e4 2)) * e4 3) := by rw [e4_mul_comm 2 1]
    _ = unitVol4 := by simp only [mul_neg, neg_mul, neg_neg, unitVol4_def, mul_assoc]

private theorem e4_31_mul_02 : (e4 3 * e4 1) * (e4 0 * e4 2) = unitVol4 := by
  calc
    (e4 3 * e4 1) * (e4 0 * e4 2)
      = e4 3 * (e4 1 * e4 0) * e4 2 := by simp only [mul_assoc]
    _ = e4 3 * (-(e4 0 * e4 1)) * e4 2 := by rw [e4_mul_comm 1 0]
    _ = -((e4 3 * e4 0) * e4 1 * e4 2) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -((-(e4 0 * e4 3)) * e4 1 * e4 2) := by rw [e4_mul_comm 3 0]
    _ = e4 0 * (e4 3 * e4 1) * e4 2 := by simp only [neg_mul, neg_neg, mul_assoc]
    _ = e4 0 * (-(e4 1 * e4 3)) * e4 2 := by rw [e4_mul_comm 3 1]
    _ = -(e4 0 * e4 1 * (e4 3 * e4 2)) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(e4 0 * e4 1 * (-(e4 2 * e4 3))) := by rw [e4_mul_comm 3 2]
    _ = unitVol4 := by simp only [mul_neg, neg_neg, unitVol4_def, mul_assoc]

private theorem e4_12_mul_03 : (e4 1 * e4 2) * (e4 0 * e4 3) = unitVol4 := by
  calc
    (e4 1 * e4 2) * (e4 0 * e4 3)
      = e4 1 * (e4 2 * e4 0) * e4 3 := by simp only [mul_assoc]
    _ = e4 1 * (-(e4 0 * e4 2)) * e4 3 := by rw [e4_mul_comm 2 0]
    _ = -((e4 1 * e4 0) * e4 2 * e4 3) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -((-(e4 0 * e4 1)) * e4 2 * e4 3) := by rw [e4_mul_comm 1 0]
    _ = unitVol4 := by simp only [neg_mul, neg_neg, unitVol4_def, mul_assoc]

private theorem e4_02_mul_31 : (e4 0 * e4 2) * (e4 3 * e4 1) = unitVol4 := by
  calc
    (e4 0 * e4 2) * (e4 3 * e4 1)
      = e4 0 * e4 2 * (-(e4 1 * e4 3)) := by rw [e4_mul_comm 3 1]
    _ = -(e4 0 * (e4 2 * e4 1) * e4 3) := by simp only [mul_neg, mul_assoc]
    _ = -(e4 0 * (-(e4 1 * e4 2)) * e4 3) := by rw [e4_mul_comm 2 1]
    _ = unitVol4 := by simp only [mul_neg, neg_mul, neg_neg, unitVol4_def, mul_assoc]

private theorem e4_03_mul_12 : (e4 0 * e4 3) * (e4 1 * e4 2) = unitVol4 := by
  calc
    (e4 0 * e4 3) * (e4 1 * e4 2)
      = e4 0 * (e4 3 * e4 1) * e4 2 := by simp only [mul_assoc]
    _ = e4 0 * (-(e4 1 * e4 3)) * e4 2 := by rw [e4_mul_comm 3 1]
    _ = -(e4 0 * e4 1 * (e4 3 * e4 2)) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(e4 0 * e4 1 * (-(e4 2 * e4 3))) := by rw [e4_mul_comm 3 2]
    _ = unitVol4 := by simp only [mul_neg, neg_neg, unitVol4_def, mul_assoc]

private theorem e4_pair_mul_self_left (a b c : Fin 4) :
    (e4 a * e4 b) * (e4 a * e4 c) = 0 := by
  calc
    (e4 a * e4 b) * (e4 a * e4 c)
      = e4 a * (e4 b * e4 a) * e4 c := by simp only [mul_assoc]
    _ = e4 a * (-(e4 a * e4 b)) * e4 c := by rw [e4_mul_comm b a]
    _ = -((e4 a * e4 a) * e4 b * e4 c) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = 0 := by simp

private theorem e4_pair_mul_self_right (a b c : Fin 4) :
    (e4 a * e4 b) * (e4 c * e4 b) = 0 := by
  calc
    (e4 a * e4 b) * (e4 c * e4 b)
      = e4 a * (e4 b * e4 c) * e4 b := by simp only [mul_assoc]
    _ = e4 a * (-(e4 c * e4 b)) * e4 b := by rw [e4_mul_comm b c]
    _ = -(e4 a * e4 c * (e4 b * e4 b)) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = 0 := by simp

private theorem e4_pair_mul_self_mid (a b c : Fin 4) :
    (e4 a * e4 b) * (e4 b * e4 c) = 0 := by
  calc
    (e4 a * e4 b) * (e4 b * e4 c)
      = e4 a * (e4 b * e4 b) * e4 c := by simp only [mul_assoc]
    _ = 0 := by simp

private theorem e4_pair_mul_self_outer (a b c : Fin 4) :
    (e4 a * e4 b) * (e4 c * e4 a) = 0 := by
  calc
    (e4 a * e4 b) * (e4 c * e4 a)
      = (e4 a * e4 b) * (-(e4 a * e4 c)) := by rw [e4_mul_comm c a]
    _ = -((e4 a * e4 b) * (e4 a * e4 c)) := by rw [mul_neg]
    _ = 0 := by rw [e4_pair_mul_self_left, neg_zero]

/-- Wedge product of two purely spatial bivectors vanishes in `Ext4`. -/
theorem spatialBivector_mul_spatialBivector (F θ : E3) :
    spatialBivector F * spatialBivector θ = 0 := by
  simp only [spatialBivector_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [e4_pair_mul_self_left 2 3 3, e4_pair_mul_self_mid 2 3 1, e4_pair_mul_self_outer 2 3 1,
    e4_pair_mul_self_outer 3 1 2, e4_pair_mul_self_left 3 1 1, e4_pair_mul_self_mid 3 1 2,
    e4_pair_mul_self_mid 1 2 3, e4_pair_mul_self_outer 1 2 3, e4_pair_mul_self_left 1 2 2]
  simp

/-- Wedge product of two flag bivectors (each carrying `e4 0`) vanishes in `Ext4`. -/
theorem flagBivector_mul_flagBivector (M u : E3) :
    flagBivector M * flagBivector u = 0 := by
  simp only [flagBivector_def]
  calc
    e4 0 * ExteriorAlgebra.ι ℝ (spatialEmbed M) * (e4 0 * ExteriorAlgebra.ι ℝ (spatialEmbed u))
      = e4 0 * (ExteriorAlgebra.ι ℝ (spatialEmbed M) * e4 0) *
          ExteriorAlgebra.ι ℝ (spatialEmbed u) := by
        simp only [mul_assoc]
    _ = e4 0 * (-(e4 0 * ExteriorAlgebra.ι ℝ (spatialEmbed M))) *
          ExteriorAlgebra.ι ℝ (spatialEmbed u) := by
        rw [e4_def, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)]
    _ = -((e4 0 * e4 0) * ExteriorAlgebra.ι ℝ (spatialEmbed M) *
          ExteriorAlgebra.ι ℝ (spatialEmbed u)) := by
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = 0 := by simp

private theorem inner_e3_eq_sum (x y : E3) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, mul_comm]

/-- Wedge product of `spatialBivector F` and `flagBivector u` equals `⟪F, u⟫_ℝ • unitVol4`. -/
theorem spatialBivector_mul_flagBivector (F u : E3) :
    spatialBivector F * flagBivector u = (⟪F, u⟫_ℝ) • unitVol4 := by
  rw [spatialBivector_def, flagBivector_eq_sum, Fin.sum_univ_three]
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  rw [hs0, hs1, hs2]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [e4_23_mul_01, e4_pair_mul_self_outer 2 3 0, e4_pair_mul_self_right 2 3 0,
    e4_pair_mul_self_right 3 1 0, e4_31_mul_02, e4_pair_mul_self_outer 3 1 0,
    e4_pair_mul_self_outer 1 2 0, e4_pair_mul_self_right 1 2 0, e4_12_mul_03]
  simp only [smul_zero, add_zero, zero_add, smul_smul, mul_comm]
  rw [inner_e3_eq_sum, add_smul, add_smul]

/-- Wedge product of `flagBivector M` and `spatialBivector θ` equals `⟪M, θ⟫_ℝ • unitVol4`. -/
theorem flagBivector_mul_spatialBivector (M θ : E3) :
    flagBivector M * spatialBivector θ = (⟪M, θ⟫_ℝ) • unitVol4 := by
  rw [flagBivector_eq_sum, Fin.sum_univ_three, spatialBivector_def]
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  rw [hs0, hs1, hs2]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  have h0123 : (e4 0 * e4 1) * (e4 2 * e4 3) = unitVol4 := by
    simp only [unitVol4_def, mul_assoc]
  rw [h0123, e4_pair_mul_self_right 0 1 3, e4_pair_mul_self_mid 0 1 2,
    e4_pair_mul_self_mid 0 2 3, e4_02_mul_31, e4_pair_mul_self_right 0 2 1,
    e4_pair_mul_self_right 0 3 2, e4_pair_mul_self_mid 0 3 1, e4_03_mul_12]
  simp only [smul_zero, add_zero, zero_add, smul_smul, mul_comm]
  rw [inner_e3_eq_sum, add_smul, add_smul]

/-- 4D Virtual Work theorem: the wedge product of the stress resultant bivector `(F, M)` and the
generalized infinitesimal displacement bivector `(θ, u)` equals `(⟪F, u⟫ + ⟪M, θ⟫) • unitVol4`. -/
theorem virtualWork4D_eq (F M θ u : E3) :
    stressBivector F M * dispBivector θ u = (⟪F, u⟫_ℝ + ⟪M, θ⟫_ℝ) • unitVol4 := by
  rw [stressBivector_def, dispBivector_def, add_mul, mul_add, mul_add,
    spatialBivector_mul_spatialBivector, spatialBivector_mul_flagBivector,
    flagBivector_mul_spatialBivector, flagBivector_mul_flagBivector]
  rw [zero_add, add_zero, ← add_smul]

/-- Scalar 4-volume coefficient of the virtual work product `stressBivector F M * dispBivector θ u`
equals `⟪F, u⟫_ℝ + ⟪M, θ⟫_ℝ`. -/
theorem vol4Coeff_virtualWork4D (F M θ u : E3) :
    vol4Coeff (stressBivector F M * dispBivector θ u) = ⟪F, u⟫_ℝ + ⟪M, θ⟫_ℝ := by
  rw [virtualWork4D_eq, vol4Coeff_smul_unitVol4]

/-! ### 5. Clifford product shorthand bridge -/

/-- Standard positive-definite Euclidean quadratic form on `E4`. -/
noncomputable def euclidQuad4 : QuadraticForm ℝ E4 :=
  (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 4 ↦ (1 : ℝ))).comp
    b4.toBasis.equivFun.toLinearMap

theorem euclidQuad4_def :
    euclidQuad4 =
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 4 ↦ (1 : ℝ))).comp
        b4.toBasis.equivFun.toLinearMap :=
  rfl

theorem euclidQuad4_apply (x : E4) :
    euclidQuad4 x = ∑ i : Fin 4, x i * x i := by
  rw [euclidQuad4_def, QuadraticMap.comp_apply, QuadraticMap.weightedSumSquares_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [b4]

private theorem euclidQuad4_b4 (i : Fin 4) : euclidQuad4 (b4 i) = 1 := by
  rw [euclidQuad4_apply]
  simp [b4]

private theorem euclidQuad4_isOrtho {i j : Fin 4} (hij : i ≠ j) :
    euclidQuad4.IsOrtho (b4 i) (b4 j) := by
  rw [QuadraticMap.isOrtho_def, euclidQuad4_b4, euclidQuad4_b4, euclidQuad4_apply]
  have hterm : ∀ k : Fin 4,
      (b4 i k + b4 j k) * (b4 i k + b4 j k) =
        (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0) := fun k ↦ by
    simp only [b4, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    split_ifs with h1 h2
    · exact (hij (h1.symm.trans h2)).elim
    · ring
    · ring
    · ring
  simp [PiLp.add_apply, hterm, Finset.sum_add_distrib]

/-- Standard basis generators of the Clifford algebra of `euclidQuad4`. -/
noncomputable def cl4 (i : Fin 4) : CliffordAlgebra euclidQuad4 :=
  CliffordAlgebra.ι euclidQuad4 (b4 i)

theorem cl4_def (i : Fin 4) :
    cl4 i = CliffordAlgebra.ι euclidQuad4 (b4 i) :=
  rfl

@[simp]
theorem cl4_mul_self (i : Fin 4) : cl4 i * cl4 i = 1 := by
  rw [cl4_def, CliffordAlgebra.ι_sq_scalar, euclidQuad4_b4, map_one]

/-- Anticommutativity of distinct Clifford algebra basis generators `cl4 i` and `cl4 j`. -/
theorem cl4_mul_add_swap {i j : Fin 4} (hij : i ≠ j) :
    cl4 i * cl4 j + cl4 j * cl4 i = 0 :=
  CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho (euclidQuad4_isOrtho hij)

private theorem assoc_neg_euclidQuad4_b4 {i j : Fin 4} (hij : i ≠ j) :
    (QuadraticMap.associated (R := ℝ) (-euclidQuad4)) (b4 i) (b4 j) = 0 := by
  rw [QuadraticMap.associated_isOrtho, QuadraticMap.isOrtho_def]
  simp only [neg_apply]
  have h := euclidQuad4_isOrtho hij
  rw [QuadraticMap.isOrtho_def] at h
  rw [h]
  ring

private theorem assoc_neg_euclidQuad4 (u v : E4) :
    (QuadraticMap.associated (R := ℝ) (-euclidQuad4)) u v = -⟪u, v⟫_ℝ := by
  have h2 : (2 : ℕ) • (QuadraticMap.associated (R := ℝ) (-euclidQuad4)) u v =
      (-euclidQuad4).polarBilin u v :=
    congrArg (fun B ↦ B u v) (QuadraticMap.two_nsmul_associated ℝ (-euclidQuad4))
  have h2' : (2 : ℝ) * (QuadraticMap.associated (R := ℝ) (-euclidQuad4)) u v =
      (2 : ℝ) * (-⟪u, v⟫_ℝ) := by
    calc
      (2 : ℝ) * (QuadraticMap.associated (R := ℝ) (-euclidQuad4)) u v
        = (2 : ℕ) • (QuadraticMap.associated (R := ℝ) (-euclidQuad4)) u v := by
          rw [nsmul_eq_mul, Nat.cast_ofNat]
      _ = (-euclidQuad4).polarBilin u v := h2
      _ = (2 : ℝ) * (-⟪u, v⟫_ℝ) := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
          simp only [neg_apply, euclidQuad4_apply, PiLp.add_apply,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four]
          ring
  exact mul_left_cancel₀ two_ne_zero h2'

/-- Under `CliffordAlgebra.equivExterior euclidQuad4`, the Clifford product of any two 1-vectors
decomposes into inner product plus exterior product. -/
theorem equivExterior_cl4_mul_general (u v : E4) :
    CliffordAlgebra.equivExterior euclidQuad4
        (CliffordAlgebra.ι euclidQuad4 u * CliffordAlgebra.ι euclidQuad4 v) =
      ⟪u, v⟫_ℝ • (1 : Ext4) + ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v := by
  rw [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
    CliffordAlgebra.changeForm_ι_mul_ι, assoc_neg_euclidQuad4,
    Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add, add_comm]

/-- Under `CliffordAlgebra.equivExterior euclidQuad4`, the Clifford product `cl4 i * cl4 j` of
distinct generators maps to `e4 i * e4 j`. -/
theorem equivExterior_cl4_mul {i j : Fin 4} (hij : i ≠ j) :
    CliffordAlgebra.equivExterior euclidQuad4 (cl4 i * cl4 j) = e4 i * e4 j := by
  rw [cl4_def, cl4_def, CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
    CliffordAlgebra.changeForm_ι_mul_ι, assoc_neg_euclidQuad4_b4 hij, map_zero, sub_zero,
    e4_def, e4_def]

/-- Under `CliffordAlgebra.equivExterior euclidQuad4`, `cl4 1 * cl4 2 * cl4 3` maps to
`unitVol3`. -/
theorem equivExterior_cl4_unitVol3 :
    CliffordAlgebra.equivExterior euclidQuad4 (cl4 1 * cl4 2 * cl4 3) = unitVol3 := by
  rw [mul_assoc, cl4_def 1, CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
    CliffordAlgebra.changeForm_ι_mul]
  have h23 : CliffordAlgebra.changeForm
      (CliffordAlgebra.changeForm.associated_neg_proof (Q := euclidQuad4))
      (cl4 2 * cl4 3) = e4 2 * e4 3 := by
    simpa [CliffordAlgebra.equivExterior] using equivExterior_cl4_mul (by decide : (2 : Fin 4) ≠ 3)
  rw [h23, e4_def 2, e4_def 3, CliffordAlgebra.contractLeft_ι_mul,
    assoc_neg_euclidQuad4_b4 (by decide), CliffordAlgebra.contractLeft_ι,
    assoc_neg_euclidQuad4_b4 (by decide)]
  simp [unitVol3_def, e4_def, mul_assoc]

/-- Under `CliffordAlgebra.equivExterior euclidQuad4`, `cl4 0 * cl4 1 * cl4 2 * cl4 3` maps to
`unitVol4`. -/
theorem equivExterior_cl4_unitVol4 :
    CliffordAlgebra.equivExterior euclidQuad4 (cl4 0 * cl4 1 * cl4 2 * cl4 3) = unitVol4 := by
  rw [mul_assoc, mul_assoc, cl4_def 0, CliffordAlgebra.equivExterior,
    CliffordAlgebra.changeFormEquiv_apply, CliffordAlgebra.changeForm_ι_mul]
  have h123 : CliffordAlgebra.changeForm
      (CliffordAlgebra.changeForm.associated_neg_proof (Q := euclidQuad4))
      (cl4 1 * (cl4 2 * cl4 3)) = unitVol3 := by
    simpa [CliffordAlgebra.equivExterior, mul_assoc] using equivExterior_cl4_unitVol3
  rw [h123, unitVol3_def, mul_assoc, e4_def 1, e4_def 2, e4_def 3,
    CliffordAlgebra.contractLeft_ι_mul, assoc_neg_euclidQuad4_b4 (by decide),
    CliffordAlgebra.contractLeft_ι_mul, assoc_neg_euclidQuad4_b4 (by decide),
    CliffordAlgebra.contractLeft_ι, assoc_neg_euclidQuad4_b4 (by decide)]
  simp [unitVol4_def, e4_def, mul_assoc]

/-- Under `CliffordAlgebra.equivExterior euclidQuad4`, the 6-component Clifford stress bivector
maps to `stressBivector F M`. -/
theorem equivExterior_cl4_stressBivector (F M : E3) :
    CliffordAlgebra.equivExterior euclidQuad4
      (F 0 • (cl4 2 * cl4 3) + F 1 • (cl4 3 * cl4 1) + F 2 • (cl4 1 * cl4 2) +
        (M 0 • (cl4 0 * cl4 1) + M 1 • (cl4 0 * cl4 2) + M 2 • (cl4 0 * cl4 3))) =
      stressBivector F M := by
  simp only [map_add, map_smul]
  rw [equivExterior_cl4_mul (by decide), equivExterior_cl4_mul (by decide),
    equivExterior_cl4_mul (by decide), equivExterior_cl4_mul (by decide),
    equivExterior_cl4_mul (by decide), equivExterior_cl4_mul (by decide)]
  rw [stressBivector_def, spatialBivector_def, flagBivector_eq_sum, Fin.sum_univ_three]
  rfl

/-- Under `CliffordAlgebra.equivExterior euclidQuad4`, the 6-component Clifford displacement
bivector maps to `dispBivector θ u`. -/
theorem equivExterior_cl4_dispBivector (θ u : E3) :
    CliffordAlgebra.equivExterior euclidQuad4
      (θ 0 • (cl4 2 * cl4 3) + θ 1 • (cl4 3 * cl4 1) + θ 2 • (cl4 1 * cl4 2) +
        (u 0 • (cl4 0 * cl4 1) + u 1 • (cl4 0 * cl4 2) + u 2 • (cl4 0 * cl4 3))) =
      dispBivector θ u :=
  equivExterior_cl4_stressBivector θ u

/-- Virtual Work identity via Clifford product shorthand for orthogonal basis bivectors. -/
theorem clifford_virtualWork4D_eq (F M θ u : E3) :
    CliffordAlgebra.equivExterior euclidQuad4
      (F 0 • (cl4 2 * cl4 3) + F 1 • (cl4 3 * cl4 1) + F 2 • (cl4 1 * cl4 2) +
        (M 0 • (cl4 0 * cl4 1) + M 1 • (cl4 0 * cl4 2) + M 2 • (cl4 0 * cl4 3))) *
    CliffordAlgebra.equivExterior euclidQuad4
      (θ 0 • (cl4 2 * cl4 3) + θ 1 • (cl4 3 * cl4 1) + θ 2 • (cl4 1 * cl4 2) +
        (u 0 • (cl4 0 * cl4 1) + u 1 • (cl4 0 * cl4 2) + u 2 • (cl4 0 * cl4 3))) =
    (⟪F, u⟫_ℝ + ⟪M, θ⟫_ℝ) • unitVol4 := by
  rw [equivExterior_cl4_stressBivector, equivExterior_cl4_dispBivector, virtualWork4D_eq]

end Papers.arxiv_2603_16488
