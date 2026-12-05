module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Octonion.CompactG2
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Algebra.CayleyDickson.Imaginary
public import TauCeti.Algebra.CayleyDickson.Quaternion
public import TauCeti.Analysis.CayleyDickson.Quaternion

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# Octonion Conventions, Space $W$, Structure Operator $h$, and Two-Step Pencil

Octonion conventions, the $56$-dimensional space $W = \mathbb{O} \otimes V$ with its product
metric, diagonal $G_2$-action, and left/right multiplication operators, the basis-independent
structure operator $h$ with its self-adjointness and $G_2$-equivariance, the level-$0$/$1$/$2$
spectral problems, the two-step pencil $P_{\mathbf{a}}$, and the two-parameter family
$h_{\alpha,\beta} = \beta h + (\beta - \alpha) I$, proved under standard Lean axioms.

## Source correspondence

* `sections/02-one-step-spectrum.tex` (`arXiv:2610.26613v1`):
  `def:octonion-conventions`, `eq:associator-rearranged`, `def:space-w`, `def:operator-h`,
  `eq:h-definition`, `prop:equivariance`, `def:levels`, `rem:family`.
* `sections/03-two-step-pencil.tex` (`arXiv:2610.26613v1`):
  `def:two-step-pencil`, `eq:two-step-pencil`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace TensorProduct
open TauCeti

namespace Papers.arxiv_2610_26613

local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

/-! ### Octonion conventions, associator, and complex structure -/

/-- Real part $\mathrm{Re}(p)$ of an octonion $p \in \mathbb{O}$. -/
def octRe (p : 𝕆) : ℝ := p.fst.re
/-- Defining formula for `octRe`. -/
theorem octRe_def (p : 𝕆) : octRe p = p.fst.re := (rfl)
@[simp, grind =] theorem octRe_zero : octRe 0 = 0 := (rfl)
@[simp, grind =] theorem octRe_one : octRe 1 = 1 := (rfl)
@[simp, grind =] theorem octRe_add (p r) : octRe (p + r) = octRe p + octRe r := (rfl)
@[simp, grind =] theorem octRe_neg (p) : octRe (-p) = -octRe p := (rfl)
@[simp, grind =] theorem octRe_sub (p r) : octRe (p - r) = octRe p - octRe r := (rfl)
@[simp, grind =] theorem octRe_smul (c : ℝ) (p) : octRe (c • p) = c * octRe p := (rfl)
@[simp, grind =] theorem octRe_star (p) : octRe (star p) = octRe p := by simp [octRe_def]
/-- An octonion is purely imaginary iff its real part vanishes. -/
theorem octRe_eq_zero_iff {p} : octRe p = 0 ↔ p ∈ CayleyDickson.imaginary ℝ :=
  (CayleyDickson.mem_imaginary_iff_re (R := ℝ)).symm

/-- Purely imaginary part $\mathrm{Im}(p) = p - \mathrm{Re}(p)\,1$ of an octonion $p$. -/
def octIm (p : 𝕆) : 𝕆 := p - octRe p • (1 : 𝕆)
/-- Defining formula for `octIm`. -/
theorem octIm_def (p) : octIm p = p - octRe p • (1 : 𝕆) := (rfl)
/-- `octIm p` lies in $\mathrm{Im}\,\mathbb{O}$. -/
theorem octIm_mem_imaginary (p) : octIm p ∈ CayleyDickson.imaginary ℝ := by
  rw [← octRe_eq_zero_iff, octIm_def]; simp
/-- Decomposition $p = \mathrm{Re}(p)\,1 + \mathrm{Im}(p)$. -/
theorem eq_octRe_add_octIm (p) : p = octRe p • (1 : 𝕆) + octIm p := by
  rw [octIm_def, add_sub_cancel]
/-- A purely imaginary octonion equals its own imaginary part. -/
theorem octIm_of_mem_imaginary {p} (hp : p ∈ CayleyDickson.imaginary ℝ) : octIm p = p := by
  rw [octIm_def, octRe_eq_zero_iff.mpr hp, zero_smul, sub_zero]
/-- `octIm p` is orthogonal to $1$. -/
theorem inner_octIm_one (p) : ⟪octIm p, (1 : 𝕆)⟫_ℝ = 0 :=
  DivisionOctonionReal.mem_imaginary_iff_inner_one.mp (octIm_mem_imaginary p)

/-- Inner product formula $\langle p, r \rangle = \mathrm{Re}(p\bar{r})$ on $\mathbb{O}$. -/
theorem inner_oct_eq_re_mul_star (p r : 𝕆) : ⟪p, r⟫_ℝ = octRe (p * star r) :=
  CayleyDickson.real_inner_eq_re_mul_star p r
/-- Left multiplication adjoint: $\langle ap, q \rangle = \langle p, \bar{a} q \rangle$. -/
theorem inner_mul_left (a p q : 𝕆) : ⟪a * p, q⟫_ℝ = ⟪p, star a * q⟫_ℝ := by
  rw [inner_oct_eq_re_mul_star, inner_oct_eq_re_mul_star, octRe_def, octRe_def,
    CayleyDickson.re_mul_mul, CayleyDickson.re_mul_comm, CayleyDickson.re_mul_mul,
    star_mul, star_star]
/-- Right multiplication adjoint: $\langle pa, q \rangle = \langle p, q \bar{a} \rangle$. -/
theorem inner_mul_right (a p q : 𝕆) : ⟪p * a, q⟫_ℝ = ⟪p, q * star a⟫_ℝ := by
  rw [inner_oct_eq_re_mul_star, inner_oct_eq_re_mul_star, octRe_def, octRe_def,
    CayleyDickson.re_mul_mul, star_mul, star_star]
/-- Cross product $ab = -\langle a, b \rangle 1 + a \times b$ on $\mathrm{Im}\,\mathbb{O}$. -/
theorem mul_eq_neg_inner_smul_one_add_cross {a b : 𝕆}
    (ha : a ∈ CayleyDickson.imaginary ℝ) (hb : b ∈ CayleyDickson.imaginary ℝ) :
    a * b = -⟪a, b⟫_ℝ • (1 : 𝕆) + CayleyDickson.cross a b := by
  rw [CayleyDickson.inner_eq_imaginaryForm_of_mem hb]
  exact CayleyDickson.mul_eq_neg_smul_one_add_cross ha hb

/-- Associator $[a, b, c] = a(bc) - (ab)c$ matching $(ab)c = a(bc) - [a, b, c]$. -/
def octAssociator (a b c : 𝕆) : 𝕆 := a * (b * c) - (a * b) * c
/-- Defining formula for `octAssociator`. -/
theorem octAssociator_def (a b c) : octAssociator a b c = a * (b * c) - (a * b) * c := (rfl)
/-- Rearranged associator identity $(ab)c = a(bc) - [a, b, c]$. -/
theorem mul_mul_eq_mul_mul_sub_octAssociator (a b c) :
    (a * b) * c = a * (b * c) - octAssociator a b c := by rw [octAssociator_def, sub_sub_cancel]
/-- Sign relation `octAssociator a b c = -associator a b c`. -/
theorem octAssociator_eq_neg_associator (a b c) :
    octAssociator a b c = -associator a b c := by rw [octAssociator_def, associator_apply, neg_sub]
/-- Trilinearity of `octAssociator` as a real trilinear map. -/
def octAssociatorLinear : 𝕆 →ₗ[ℝ] 𝕆 →ₗ[ℝ] 𝕆 →ₗ[ℝ] 𝕆 :=
  LinearMap.mk₂ ℝ (fun a b ↦
    ⟨⟨octAssociator a b, fun _ _ ↦ by simp only [octAssociator_def, mul_add]; abel⟩,
      fun _ _ ↦ by simp only [octAssociator_def, mul_smul_comm, smul_sub]; rfl⟩)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [octAssociator_def, add_mul]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [octAssociator_def, smul_mul_assoc, smul_sub])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [octAssociator_def, add_mul, mul_add]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp [octAssociator_def, smul_mul_assoc, mul_smul_comm, smul_sub])
@[simp, grind =] theorem octAssociatorLinear_apply (a b c) :
    octAssociatorLinear a b c = octAssociator a b c := (rfl)
@[simp, grind =] theorem octAssociator_self_left (a b) : octAssociator a a b = 0 := by
  rw [octAssociator_eq_neg_associator, CayleyDickson.associator_self_left, neg_zero]
@[simp, grind =] theorem octAssociator_self_right (a b) : octAssociator a b b = 0 := by
  rw [octAssociator_eq_neg_associator, CayleyDickson.associator_self_right, neg_zero]
@[simp, grind =] theorem octAssociator_self_outer (a b) : octAssociator a b a = 0 := by
  rw [octAssociator_eq_neg_associator, CayleyDickson.associator_self_outer, neg_zero]
/-- Alternation of `octAssociator` in the first two slots. -/
theorem octAssociator_swap_left (a b c) : octAssociator b a c = -octAssociator a b c := by
  rw [octAssociator_eq_neg_associator, octAssociator_eq_neg_associator,
    CayleyDickson.associator_swap_left]
/-- Alternation of `octAssociator` in the last two slots. -/
theorem octAssociator_swap_right (a b c) : octAssociator a c b = -octAssociator a b c := by
  rw [octAssociator_eq_neg_associator, octAssociator_eq_neg_associator,
    CayleyDickson.associator_swap_right]

/-- Orthogonal complement $n^\perp \subset \mathrm{Im}\,\mathbb{O}$ of $n \in \mathbb{O}$. -/
noncomputable def octPerp (n : 𝕆) : Submodule ℝ 𝕆 :=
  CayleyDickson.imaginary ℝ ⊓ (Submodule.span ℝ {n})ᗮ
/-- Defining formula for `octPerp`. -/
theorem octPerp_def (n) : octPerp n = CayleyDickson.imaginary ℝ ⊓ (Submodule.span ℝ {n})ᗮ := (rfl)
@[simp, grind =] theorem mem_octPerp_iff {n p} :
    p ∈ octPerp n ↔ p ∈ CayleyDickson.imaginary ℝ ∧ ⟪n, p⟫_ℝ = 0 := by
  rw [octPerp_def, Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]

private lemma cross_mem_octPerp {n p : 𝕆}
    (hn : n ∈ CayleyDickson.imaginary ℝ) (hp : p ∈ octPerp n) :
    CayleyDickson.cross n p ∈ octPerp n := by
  rw [mem_octPerp_iff] at hp ⊢
  refine ⟨CayleyDickson.cross_mem_imaginary n p, ?_⟩
  rw [← CayleyDickson.mul_eq_cross_of_inner_eq_zero hn hp.1 hp.2]
  have h := CayleyDickson.inner_mul_mul_left n 1 p
  rw [mul_one, real_inner_comm p (1 : 𝕆),
    DivisionOctonionReal.mem_imaginary_iff_inner_one.mp hp.1, mul_zero] at h
  exact h

private lemma cross_cross_eq_neg {n p : 𝕆}
    (hn : n ∈ CayleyDickson.imaginary ℝ) (hnorm : ‖n‖ = 1) (hp : p ∈ octPerp n) :
    CayleyDickson.cross n (CayleyDickson.cross n p) = -p := by
  have h1 := mem_octPerp_iff.mp (cross_mem_octPerp hn hp); have h0 := mem_octPerp_iff.mp hp
  rw [← CayleyDickson.mul_eq_cross_of_inner_eq_zero hn h1.1 h1.2,
    ← CayleyDickson.mul_eq_cross_of_inner_eq_zero hn h0.1 h0.2,
    ← CayleyDickson.left_alternative, DivisionOctonionReal.mul_self_eq_neg_one hn hnorm,
    neg_one_mul]

section ComplexJ
variable {n : 𝕆} (hn : n ∈ CayleyDickson.imaginary ℝ) (hnorm : ‖n‖ = 1)

/-- Orthogonal complex structure $J_{\hat{n}}(p) = \hat{n} \times p = \hat{n} p$ on
$\hat{n}^\perp \subset \mathrm{Im}\,\mathbb{O}$ for a unit imaginary octonion $\hat{n}$. -/
noncomputable def complexStructJ : octPerp n ≃ₗᵢ[ℝ] octPerp n where
  toFun p := ⟨CayleyDickson.cross n p.1, cross_mem_octPerp hn p.2⟩
  map_add' p q := Subtype.ext (map_add (CayleyDickson.cross n) p.1 q.1)
  map_smul' r p := Subtype.ext (map_smul (CayleyDickson.cross n) r p.1)
  invFun p := -⟨CayleyDickson.cross n p.1, cross_mem_octPerp hn p.2⟩
  left_inv p := Subtype.ext <| by
    simp only [Submodule.coe_neg, cross_cross_eq_neg hn hnorm p.2, neg_neg]
  right_inv p := Subtype.ext <| by
    simp only [Submodule.coe_neg, map_neg, cross_cross_eq_neg hn hnorm p.2, neg_neg]
  norm_map' p := by
    have hp := mem_octPerp_iff.mp p.2; change ‖CayleyDickson.cross n p.1‖ = ‖p.1‖
    rw [← CayleyDickson.mul_eq_cross_of_inner_eq_zero hn hp.1 hp.2, norm_mul, hnorm, one_mul]
@[simp, grind =] theorem complexStructJ_apply_coe (p : octPerp n) :
    (complexStructJ hn hnorm p : 𝕆) = CayleyDickson.cross n p.1 := (rfl)
/-- On $\hat{n}^\perp$, $J_{\hat{n}}(p) = \hat{n} p$. -/
theorem complexStructJ_apply_eq_mul (p : octPerp n) :
    (complexStructJ hn hnorm p : 𝕆) = n * p.1 := by
  have hp := mem_octPerp_iff.mp p.2
  rw [complexStructJ_apply_coe, CayleyDickson.mul_eq_cross_of_inner_eq_zero hn hp.1 hp.2]
@[simp, grind =] theorem complexStructJ_comp_self (p : octPerp n) :
    complexStructJ hn hnorm (complexStructJ hn hnorm p) = -p :=
  Subtype.ext (cross_cross_eq_neg hn hnorm p.2)

end ComplexJ

/-! ### The space $W = \mathbb{O} \otimes_{\mathbb{R}} V$, $G_2$-action, and multiplication -/

/-- Left octonion multiplication $L_a(p \otimes v) = (ap) \otimes v$ on $W$. -/
noncomputable def octLeftMul (V : Type*) [AddCommGroup V] [Module ℝ V] (a : 𝕆) :
    Module.End ℝ (𝕆 ⊗[ℝ] V) :=
  LinearMap.rTensor V
    { toFun := (a * ·), map_add' := mul_add a, map_smul' := fun _ _ ↦ by simp [mul_smul_comm] }
/-- Right octonion multiplication $R_a(p \otimes v) = (pa) \otimes v$ on $W$. -/
noncomputable def octRightMul (V : Type*) [AddCommGroup V] [Module ℝ V] (a : 𝕆) :
    Module.End ℝ (𝕆 ⊗[ℝ] V) :=
  LinearMap.rTensor V
    { toFun := (· * a), map_add' := (add_mul · · a),
      map_smul' := fun _ _ ↦ by simp [smul_mul_assoc] }

section MulAlg
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

@[simp, grind =] theorem octLeftMul_tmul (a p) (v : V) :
    octLeftMul V a (p ⊗ₜ[ℝ] v) = (a * p) ⊗ₜ[ℝ] v := (rfl)
@[simp, grind =] theorem octRightMul_tmul (a p) (v : V) :
    octRightMul V a (p ⊗ₜ[ℝ] v) = (p * a) ⊗ₜ[ℝ] v := (rfl)
@[simp, grind =] theorem octLeftMul_zero : octLeftMul V 0 = 0 :=
  TensorProduct.ext' fun _ _ ↦ by simp
@[simp, grind =] theorem octLeftMul_one : octLeftMul V 1 = LinearMap.id :=
  TensorProduct.ext' fun _ _ ↦ by simp
/-- Additivity of `octLeftMul`. -/
theorem octLeftMul_add (a b) : octLeftMul V (a + b) = octLeftMul V a + octLeftMul V b :=
  TensorProduct.ext' fun _ _ ↦ by simp [add_mul, TensorProduct.add_tmul]
/-- Real homogeneity of `octLeftMul`. -/
theorem octLeftMul_smul (r : ℝ) (a) : octLeftMul V (r • a) = r • octLeftMul V a :=
  TensorProduct.ext' fun _ _ ↦ by simp [smul_mul_assoc, TensorProduct.smul_tmul']
@[simp, grind =] theorem octRightMul_zero : octRightMul V 0 = 0 :=
  TensorProduct.ext' fun _ _ ↦ by simp
@[simp, grind =] theorem octRightMul_one : octRightMul V 1 = LinearMap.id :=
  TensorProduct.ext' fun _ _ ↦ by simp
/-- Additivity of `octRightMul`. -/
theorem octRightMul_add (a b) : octRightMul V (a + b) = octRightMul V a + octRightMul V b :=
  TensorProduct.ext' fun _ _ ↦ by simp [mul_add, TensorProduct.add_tmul]
/-- Negation in `octRightMul`. -/
theorem octRightMul_neg (a) : octRightMul V (-a) = -octRightMul V a :=
  TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.neg_tmul]
/-- Subtraction in `octRightMul`. -/
theorem octRightMul_sub (a b) : octRightMul V (a - b) = octRightMul V a - octRightMul V b := by
  rw [sub_eq_add_neg, octRightMul_add, octRightMul_neg, sub_eq_add_neg]
/-- Real homogeneity of `octRightMul`. -/
theorem octRightMul_smul (r : ℝ) (a) : octRightMul V (r • a) = r • octRightMul V a :=
  TensorProduct.ext' fun _ _ ↦ by simp [mul_smul_comm, TensorProduct.smul_tmul']
/-- Right multiplication by $r \cdot 1$ acts as scalar multiplication by $r$. -/
theorem octRightMul_real (r : ℝ) : octRightMul V (r • (1 : 𝕆)) = r • LinearMap.id := by
  rw [octRightMul_smul, octRightMul_one]
/-- Action of $R_{\lambda_2} R_{\lambda_1}$ on pure tensors. -/
theorem octRightMul_comp_tmul (lam₁ lam₂ p) (v : V) :
    (octRightMul V lam₂ ∘ₗ octRightMul V lam₁) (p ⊗ₜ[ℝ] v) = ((p * lam₁) * lam₂) ⊗ₜ[ℝ] v := (rfl)
/-- Right alternativity on $W$: $R_{\bar{a}} \circ R_a = \|a\|^2 I$. -/
theorem octRightMul_star_comp_self (a) :
    octRightMul V (star a) ∘ₗ octRightMul V a = (‖a‖ ^ 2) • LinearMap.id :=
  TensorProduct.ext' fun _ _ ↦ by
    simp [CayleyDickson.mul_mul_star_right, CayleyDickson.norm_sq_eq_normSq,
      TensorProduct.smul_tmul']
/-- For a unit imaginary octonion $u$, $R_u^2 = -I$. -/
theorem octRightMul_comp_self_unit {u} (hu : u ∈ CayleyDickson.imaginary ℝ) (hnorm : ‖u‖ = 1) :
    octRightMul V u ∘ₗ octRightMul V u = -LinearMap.id :=
  TensorProduct.ext' fun _ _ ↦ by
    simp [CayleyDickson.right_alternative, DivisionOctonionReal.mul_self_eq_neg_one hu hnorm,
      TensorProduct.neg_tmul]
/-- Anticommutation $R_u R_v + R_v R_u = -2\langle u, v \rangle I$ on $\mathrm{Im}\,\mathbb{O}$. -/
theorem octRightMul_anticomm {u v : 𝕆}
    (hu : u ∈ CayleyDickson.imaginary ℝ) (hv : v ∈ CayleyDickson.imaginary ℝ) :
    octRightMul V u ∘ₗ octRightMul V v + octRightMul V v ∘ₗ octRightMul V u =
      (-2 * ⟪u, v⟫_ℝ) • LinearMap.id := TensorProduct.ext' fun p x ↦ by
  have h := CayleyDickson.associator_swap_right p u v; simp only [associator_apply] at h
  have halt : (p * v) * u + (p * u) * v = p * (u * v + v * u) := by
    rw [mul_add, ← sub_eq_zero]
    calc (p * v) * u + (p * u) * v - (p * (u * v) + p * (v * u))
      _ = ((p * u) * v - p * (u * v)) + ((p * v) * u - p * (v * u)) := by abel
      _ = 0 := by rw [h, add_neg_cancel]
  have hswap : u * v + v * u = (-2 * ⟪u, v⟫_ℝ) • (1 : 𝕆) := by
    rw [CayleyDickson.mul_add_mul_swap_of_mem hu hv,
      ← CayleyDickson.inner_eq_imaginaryForm_of_mem hv]; congr 1; ring
  change ((p * v) * u) ⊗ₜ[ℝ] x + ((p * u) * v) ⊗ₜ[ℝ] x = (-2 * ⟪u, v⟫_ℝ) • (p ⊗ₜ[ℝ] x)
  rw [← TensorProduct.add_tmul, halt, hswap, mul_smul_comm, mul_one, TensorProduct.smul_tmul']

end MulAlg

section InnerSpaceW
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Adjoint identity $\langle R_a w, w' \rangle_W = \langle w, R_{\bar{a}} w' \rangle_W$. -/
theorem inner_octRightMul_left (a) (w w' : 𝕆 ⊗[ℝ] V) :
    ⟪octRightMul V a w, w'⟫_ℝ = ⟪w, octRightMul V (star a) w'⟫_ℝ := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => induction w' using TensorProduct.inductionOn with
    | tmul _ _ => simp only [octRightMul_tmul, TensorProduct.inner_tmul, inner_mul_right]
    | add _ _ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
  | add _ _ h₁ h₂ => rw [map_add, inner_add_left, inner_add_left, h₁, h₂]

/-- Norm multiplicativity of right multiplication on $W$: $\|R_a w\| = \|a\|\,\|w\|$. -/
theorem norm_octRightMul (a) (w : 𝕆 ⊗[ℝ] V) : ‖octRightMul V a w‖ = ‖a‖ * ‖w‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp <| by
    rw [← real_inner_self_eq_norm_sq, inner_octRightMul_left, ← LinearMap.comp_apply,
      octRightMul_star_comp_self, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, mul_pow]

/-- Any Euclidean space isometric to $\mathrm{Im}\,\mathbb{O}$ is finite-dimensional. -/
theorem finiteDimensional_of_iso (ι : V ≃ₗᵢ[ℝ] Im𝕆) : FiniteDimensional ℝ V :=
  ι.toLinearEquiv.symm.finiteDimensional
/-- Any Euclidean space isometric to $\mathrm{Im}\,\mathbb{O}$ has real dimension $7$. -/
theorem finrank_eq_seven (ι : V ≃ₗᵢ[ℝ] Im𝕆) : Module.finrank ℝ V = 7 :=
  ι.toLinearEquiv.finrank_eq.trans (CayleyDickson.finrank_imaginary ℝ)
/-- The space $W = \mathbb{O} \otimes_{\mathbb{R}} V$ has real dimension $56$. -/
theorem finrank_spaceW (ι : V ≃ₗᵢ[ℝ] Im𝕆) : Module.finrank ℝ (𝕆 ⊗[ℝ] V) = 56 := by
  have := finiteDimensional_of_iso ι
  rw [Module.finrank_tensorProduct, DivisionOctonionReal.finrank_eq_eight, finrank_eq_seven ι]

variable (ι : V ≃ₗᵢ[ℝ] Im𝕆)

/-- Canonical linear isometry $W \simeq \mathbb{O} \otimes \mathrm{Im}\,\mathbb{O}$. -/
noncomputable def spaceWEquiv : (𝕆 ⊗[ℝ] V) ≃ₗᵢ[ℝ] (𝕆 ⊗[ℝ] Im𝕆) :=
  TensorProduct.congrIsometry (.refl ℝ 𝕆) ι
/-- Defining formula for `spaceWEquiv`. -/
theorem spaceWEquiv_def : spaceWEquiv ι = TensorProduct.congrIsometry (.refl ℝ 𝕆) ι := (rfl)
@[simp, grind =] theorem spaceWEquiv_tmul (p) (v : V) :
    spaceWEquiv ι (p ⊗ₜ[ℝ] v) = p ⊗ₜ[ℝ] ι v := (rfl)
@[simp, grind =] theorem spaceWEquiv_symm_tmul (p) (x : Im𝕆) :
    (spaceWEquiv ι).symm (p ⊗ₜ[ℝ] x) = p ⊗ₜ[ℝ] ι.symm x := (rfl)
/-- `spaceWEquiv` intertwines right octonion multiplication. -/
theorem spaceWEquiv_octRightMul (a) (w : 𝕆 ⊗[ℝ] V) :
    spaceWEquiv ι (octRightMul V a w) = octRightMul Im𝕆 a (spaceWEquiv ι w) := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Induced $G_2$-action on $V$ transported via $\iota : V \simeq \mathrm{Im}\,\mathbb{O}$. -/
noncomputable def g2ActV (γ : RingAut 𝕆) : V ≃ₗᵢ[ℝ] V :=
  ι.trans ((DivisionOctonionReal.imaginaryIsometry γ).trans ι.symm)
/-- Defining formula for `g2ActV`. -/
theorem g2ActV_def (γ) :
    g2ActV ι γ = ι.trans ((DivisionOctonionReal.imaginaryIsometry γ).trans ι.symm) := (rfl)
@[simp, grind =] theorem apply_g2ActV (γ) (v : V) :
    ι (g2ActV ι γ v) = DivisionOctonionReal.imaginaryIsometry γ (ι v) := by simp [g2ActV_def]
/-- Under $\iota$, `g2ActV ι γ` acts on $\mathrm{Im}\,\mathbb{O} \subset \mathbb{O}$ as $\gamma$. -/
theorem coe_apply_g2ActV (γ) (v : V) : (ι (g2ActV ι γ v) : 𝕆) = γ (ι v).1 := by
  rw [apply_g2ActV, DivisionOctonionReal.imaginaryIsometry_apply]
@[simp, grind =] theorem g2ActV_one : g2ActV ι 1 = LinearIsometryEquiv.refl ℝ V := by
  ext v; exact ι.injective (by simp [DivisionOctonionReal.imaginaryIsometry_one])
/-- Left action multiplicativity of `g2ActV`. -/
theorem g2ActV_mul (γ₁ γ₂) : g2ActV ι (γ₁ * γ₂) = (g2ActV ι γ₂).trans (g2ActV ι γ₁) := by
  ext v; exact ι.injective (by simp [DivisionOctonionReal.imaginaryIsometry_mul])
@[simp, grind =] theorem g2ActV_inv (γ) : g2ActV ι γ⁻¹ = (g2ActV ι γ).symm := by
  rw [g2ActV_def, g2ActV_def, DivisionOctonionReal.imaginaryIsometry_inv]; ext v; simp

/-- Diagonal $G_2$-action $\gamma \cdot (p \otimes v) = \gamma(p) \otimes \gamma(v)$ on $W$. -/
noncomputable def g2Act (γ : RingAut 𝕆) : (𝕆 ⊗[ℝ] V) ≃ₗᵢ[ℝ] (𝕆 ⊗[ℝ] V) :=
  TensorProduct.congrIsometry (DivisionOctonionReal.toLinearIsometryEquiv γ) (g2ActV ι γ)
/-- Defining formula for `g2Act`. -/
theorem g2Act_def (γ) : g2Act ι γ =
    TensorProduct.congrIsometry (DivisionOctonionReal.toLinearIsometryEquiv γ) (g2ActV ι γ) := (rfl)
@[simp, grind =] theorem g2Act_tmul (γ) (p : 𝕆) (v : V) :
    g2Act ι γ (p ⊗ₜ[ℝ] v) = γ p ⊗ₜ[ℝ] g2ActV ι γ v := by
  simp [g2Act_def, DivisionOctonionReal.toLinearIsometryEquiv_apply]
@[simp, grind =] theorem g2Act_one : g2Act ι 1 = LinearIsometryEquiv.refl ℝ (𝕆 ⊗[ℝ] V) := by
  rw [g2Act_def, DivisionOctonionReal.toLinearIsometryEquiv_one, g2ActV_one,
    TensorProduct.congrIsometry_refl_refl]
/-- Left action multiplicativity of `g2Act`. -/
theorem g2Act_mul (γ₁ γ₂) : g2Act ι (γ₁ * γ₂) = (g2Act ι γ₂).trans (g2Act ι γ₁) := by
  apply LinearIsometryEquiv.toLinearEquiv_injective; apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext' fun p v ↦ ?_
  change g2Act ι (γ₁ * γ₂) (p ⊗ₜ[ℝ] v) = g2Act ι γ₁ (g2Act ι γ₂ (p ⊗ₜ[ℝ] v)); simp [g2ActV_mul]
@[simp, grind =] theorem g2Act_inv (γ) : g2Act ι γ⁻¹ = (g2Act ι γ).symm := by
  rw [g2Act_def, g2Act_def, DivisionOctonionReal.toLinearIsometryEquiv_inv, g2ActV_inv,
    ← TensorProduct.congrIsometry_symm]
/-- Equivariance of right multiplication: $\gamma \cdot (R_a w) = R_{\gamma(a)}(\gamma \cdot w)$. -/
theorem g2Act_octRightMul (γ) (a) (w : 𝕆 ⊗[ℝ] V) :
    g2Act ι γ (octRightMul V a w) = octRightMul V (γ a) (g2Act ι γ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => simp [map_mul]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
/-- $G_2$-conjugation: $\gamma \circ R_a \circ \gamma^{-1} = R_{\gamma(a)}$. -/
theorem g2Act_conj_octRightMul (γ) (a) :
    (g2Act ι γ).toLinearMap ∘ₗ octRightMul V a ∘ₗ (g2Act ι γ⁻¹).toLinearMap =
      octRightMul V (γ a) := by ext w; simp [g2Act_octRightMul]

end InnerSpaceW

/-! ### Standard imaginary basis, structure operator $h$, and equivariance -/

section StructureOp
open DivisionOctonionReal

/-- Standard seven imaginary octonion units $(i, j, k, l, il, jl, kl)$. -/
def stdImagVec : Fin 7 → 𝕆 := ![stdI, stdJ, stdK, stdL, stdI * stdL, stdJ * stdL, stdK * stdL]
/-- Defining formula for `stdImagVec`. -/
theorem stdImagVec_def :
    stdImagVec = ![stdI, stdJ, stdK, stdL, stdI * stdL, stdJ * stdL, stdK * stdL] := (rfl)

private lemma stdImagVec_tuple (i : Fin 7) :
    linearIsometryEquivTuple (stdImagVec i) = EuclideanSpace.single i.succ (1 : ℝ) := by
  fin_cases i <;> ext m <;> fin_cases m <;>
    simp [stdImagVec, stdI_def, stdJ_def, stdK_def, stdL_def, CayleyDickson.inl_def,
      CayleyDickson.doublingUnit_def, linearIsometryEquivTuple_apply, CayleyDickson.mul_fst,
      CayleyDickson.mul_snd]

private lemma stdImagVec_mem_imaginary (i : Fin 7) : stdImagVec i ∈ CayleyDickson.imaginary ℝ := by
  rw [CayleyDickson.mem_imaginary_iff_re]
  simpa [linearIsometryEquivTuple_apply, PiLp.single_apply] using
    congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v 0) (stdImagVec_tuple i)

private lemma orthonormal_stdImagVec :
    Orthonormal ℝ (fun i : Fin 7 ↦ (⟨stdImagVec i, stdImagVec_mem_imaginary i⟩ : Im𝕆)) := by
  rw [orthonormal_iff_ite]; intro i j
  change ⟪stdImagVec i, stdImagVec j⟫_ℝ = if i = j then 1 else 0
  rw [← linearIsometryEquivTuple.inner_map_map, stdImagVec_tuple, stdImagVec_tuple,
    EuclideanSpace.inner_single_left, PiLp.single_apply]
  simp [Fin.succ_inj]

/-- Standard orthonormal basis $(i, j, k, l, il, jl, kl)$ of $\mathrm{Im}\,\mathbb{O}$. -/
noncomputable def stdImagBasis : OrthonormalBasis (Fin 7) ℝ Im𝕆 :=
  (basisOfOrthonormalOfCardEqFinrank orthonormal_stdImagVec
    (by simp [CayleyDickson.finrank_imaginary])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_stdImagVec)
@[simp, grind =] theorem stdImagBasis_apply_coe (i : Fin 7) :
    (stdImagBasis i : 𝕆) = stdImagVec i := by
  simp [stdImagBasis, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma sum_bilin_orthonormalBasis_eq
    {κ κ' E : Type*} [Fintype κ] [Fintype κ'] [AddCommGroup E] [Module ℝ E]
    (e : OrthonormalBasis κ ℝ V) (f : OrthonormalBasis κ' ℝ V) (Φ : V →ₗ[ℝ] V →ₗ[ℝ] E) :
    ∑ i : κ, Φ (e i) (e i) = ∑ k : κ', Φ (f k) (f k) := by
  classical
  have hexp (i : κ) : Φ (e i) (e i) =
      ∑ k : κ', ∑ l : κ', (⟪f k, e i⟫_ℝ * ⟪e i, f l⟫_ℝ) • Φ (f k) (f l) := by
    conv_lhs => rw [← f.sum_repr' (e i)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, real_inner_comm (e i)]
    rw [Finset.sum_comm]; simp only [mul_comm]
  calc ∑ i : κ, Φ (e i) (e i)
    _ = ∑ k, ∑ l, (∑ i, ⟪f k, e i⟫_ℝ * ⟪e i, f l⟫_ℝ) • Φ (f k) (f l) := by
      simp_rw [hexp]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
    _ = ∑ k, Φ (f k) (f k) := by
      simp_rw [e.sum_inner_mul_inner, orthonormal_iff_ite.mp f.orthonormal]; simp

variable (ι : V ≃ₗᵢ[ℝ] Im𝕆)

private noncomputable def structureOpBilin : 𝕆 →ₗ[ℝ] V →ₗ[ℝ] (𝕆 ⊗[ℝ] V) :=
  let e := stdImagBasis.map ι.symm
  LinearMap.mk₂ ℝ (fun p v ↦ ∑ i : Fin 7, (((ι (e i)).1 * (ι v).1) * p) ⊗ₜ[ℝ] e i)
    (fun _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.smul_tmul', Finset.smul_sum])
    (fun _ _ _ ↦ by simp [mul_add, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_smul_comm, smul_mul_assoc, TensorProduct.smul_tmul', Finset.smul_sum])

/-- Structure operator $h \in \mathrm{End}_{\mathbb{R}}(W)$,
$h(p \otimes v) = \sum_i ((\hat{e}_i \hat{v})\, p) \otimes e_i$ for any orthonormal basis $\{e_i\}$.
-/
noncomputable def structureOp : Module.End ℝ (𝕆 ⊗[ℝ] V) := TensorProduct.lift (structureOpBilin ι)

/-- Basis-independent formula for `structureOp` on pure tensors. -/
theorem structureOp_tmul_of_orthonormalBasis {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ V) (p : 𝕆) (v : V) :
    structureOp ι (p ⊗ₜ[ℝ] v) = ∑ i : κ, (((ι (e i)).1 * (ι v).1) * p) ⊗ₜ[ℝ] e i :=
  sum_bilin_orthonormalBasis_eq (stdImagBasis.map ι.symm) e <|
    LinearMap.mk₂ ℝ (fun x y ↦ (((ι x).1 * (ι v).1) * p) ⊗ₜ[ℝ] y)
      (fun _ _ _ ↦ by simp [add_mul, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [smul_mul_assoc, TensorProduct.smul_tmul'])
      (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _) (fun _ _ _ ↦ TensorProduct.tmul_smul _ _ _)

/-- Basis-independent expansion of `structureOp` on $w = \sum_j \hat{w}_j \otimes e_j$. -/
theorem structureOp_sum_of_orthonormalBasis {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ V) (w : κ → 𝕆) :
    structureOp ι (∑ j : κ, w j ⊗ₜ[ℝ] e j) =
      ∑ i : κ, ∑ j : κ, (((ι (e i)).1 * (ι (e j)).1) * w j) ⊗ₜ[ℝ] e i := by
  rw [map_sum]; simp_rw [structureOp_tmul_of_orthonormalBasis ι e]; exact Finset.sum_comm

/-- Intertwining of `structureOp` with `spaceWEquiv`. -/
theorem spaceWEquiv_comp_structureOp :
    (spaceWEquiv ι).toLinearMap ∘ₗ structureOp ι =
      structureOp (.refl ℝ Im𝕆) ∘ₗ (spaceWEquiv ι).toLinearMap :=
  TensorProduct.ext' fun p v ↦ by
    change spaceWEquiv ι (structureOp ι (p ⊗ₜ[ℝ] v)) = structureOp (.refl ℝ Im𝕆) (p ⊗ₜ[ℝ] ι v)
    rw [structureOp_tmul_of_orthonormalBasis ι (stdImagBasis.map ι.symm),
      structureOp_tmul_of_orthonormalBasis (.refl ℝ _) stdImagBasis, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [OrthonormalBasis.map_apply]

/-- Matrix element of $h$ on pure tensors: $\langle (\hat{u}\hat{v}) p, q \rangle$. -/
theorem inner_structureOp_tmul (p q : 𝕆) (v u : V) :
    ⟪structureOp ι (p ⊗ₜ[ℝ] v), q ⊗ₜ[ℝ] u⟫_ℝ = ⟪((ι u).1 * (ι v).1) * p, q⟫_ℝ := by
  let e := stdImagBasis.map ι.symm
  rw [structureOp_tmul_of_orthonormalBasis ι e, sum_inner]
  have hterm (i : Fin 7) : ⟪(((ι (e i)).1 * (ι v).1) * p) ⊗ₜ[ℝ] e i, q ⊗ₜ[ℝ] u⟫_ℝ =
      ⟪(((⟪e i, u⟫_ℝ • (ι (e i)).1) * (ι v).1) * p), q⟫_ℝ := by
    rw [TensorProduct.inner_tmul, mul_comm, ← real_inner_smul_left]; simp [smul_mul_assoc]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← sum_inner, ← Finset.sum_mul, ← Finset.sum_mul,
    show ∑ i : Fin 7, ⟪e i, u⟫_ℝ • (ι (e i)).1 = (ι u).1 by
      simpa [map_sum, map_smul] using congrArg (fun x : V ↦ (ι x).1) (e.sum_repr' u)]

/-- Self-adjointness of the structure operator $h$ with respect to $\langle\cdot,\cdot\rangle_W$. -/
theorem structureOp_isSymmetric : (structureOp ι).IsSymmetric := fun w w' ↦ by
  induction w using TensorProduct.inductionOn with
  | tmul p v => induction w' using TensorProduct.inductionOn with
    | tmul q u =>
      rw [inner_structureOp_tmul, inner_mul_left, star_mul,
        CayleyDickson.mem_imaginary_iff_star_eq_neg.mp (ι v).2,
        CayleyDickson.mem_imaginary_iff_star_eq_neg.mp (ι u).2, neg_mul_neg,
        real_inner_comm (structureOp ι (q ⊗ₜ[ℝ] u)) (p ⊗ₜ[ℝ] v), inner_structureOp_tmul,
        real_inner_comm]
    | add _ _ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
  | add _ _ h₁ h₂ => rw [map_add, inner_add_left, inner_add_left, h₁, h₂]

/-- $G_2$-equivariance of the structure operator $h$: $h(\gamma \cdot w) = \gamma \cdot h(w)$. -/
theorem structureOp_g2Act (γ : RingAut 𝕆) (w : 𝕆 ⊗[ℝ] V) :
    structureOp ι (g2Act ι γ w) = g2Act ι γ (structureOp ι w) := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ =>
    let e := stdImagBasis.map ι.symm
    rw [g2Act_tmul, structureOp_tmul_of_orthonormalBasis ι (e.map (g2ActV ι γ)),
      structureOp_tmul_of_orthonormalBasis ι e, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [OrthonormalBasis.map_apply, coe_apply_g2ActV, g2Act_tmul, map_mul]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

end StructureOp

/-! ### Spectral levels, two-step pencil, and two-parameter family -/

section SpectraAndFamily
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma ker_sub_ne_bot_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : Module.End ℝ E) : LinearMap.ker (A - B) ≠ ⊥ ↔ ∃ w : E, w ≠ 0 ∧ A w = B w := by
  simp only [ne_eq, Submodule.eq_bot_iff, not_forall, LinearMap.mem_ker, LinearMap.sub_apply,
    sub_eq_zero]
  exact ⟨fun ⟨w, hw, hne⟩ ↦ ⟨w, hne, hw⟩, fun ⟨w, hne, hw⟩ ↦ ⟨w, hw, hne⟩⟩

variable (ι : V ≃ₗᵢ[ℝ] Im𝕆)

/-- Level-$0$ real spectrum $\mathrm{Spec}_{\mathbb{R}}(h) = \{\mu : \ker(h - \mu I) \neq 0\}$. -/
def realSpectrum : Set ℝ := {μ : ℝ | LinearMap.ker (structureOp ι - μ • LinearMap.id) ≠ ⊥}
/-- Defining formula for `realSpectrum`. -/
theorem realSpectrum_def :
    realSpectrum ι = {μ : ℝ | LinearMap.ker (structureOp ι - μ • LinearMap.id) ≠ ⊥} := (rfl)
@[simp, grind =] theorem mem_realSpectrum_iff {μ} :
    μ ∈ realSpectrum ι ↔ ∃ w : 𝕆 ⊗[ℝ] V, w ≠ 0 ∧ structureOp ι w = μ • w :=
  ker_sub_ne_bot_iff (structureOp ι) (μ • LinearMap.id)

/-- Predicate that $\lambda \in \mathbb{O}$ is a level-$1$ right eigenvalue of $h$. -/
def IsRightEigenvalue (lam : 𝕆) : Prop := LinearMap.ker (structureOp ι - octRightMul V lam) ≠ ⊥
/-- Defining formula for `IsRightEigenvalue`. -/
theorem isRightEigenvalue_def (lam) :
    IsRightEigenvalue ι lam ↔ LinearMap.ker (structureOp ι - octRightMul V lam) ≠ ⊥ := Iff.rfl
@[simp, grind =] theorem isRightEigenvalue_iff {lam} :
    IsRightEigenvalue ι lam ↔ ∃ w : 𝕆 ⊗[ℝ] V, w ≠ 0 ∧ structureOp ι w = octRightMul V lam w :=
  ker_sub_ne_bot_iff (structureOp ι) (octRightMul V lam)

/-- Level-$1$ right spectrum $\{\lambda \in \mathbb{O} : \ker(h - R_\lambda) \neq 0\}$. -/
def rightSpectrum : Set 𝕆 := {lam : 𝕆 | LinearMap.ker (structureOp ι - octRightMul V lam) ≠ ⊥}
/-- Defining formula for `rightSpectrum`. -/
theorem rightSpectrum_def :
    rightSpectrum ι = {lam : 𝕆 | LinearMap.ker (structureOp ι - octRightMul V lam) ≠ ⊥} := (rfl)
@[simp, grind =] theorem mem_rightSpectrum_iff {lam} :
    lam ∈ rightSpectrum ι ↔ ∃ w : 𝕆 ⊗[ℝ] V, w ≠ 0 ∧ structureOp ι w = octRightMul V lam w :=
  isRightEigenvalue_iff ι
/-- Membership in `rightSpectrum` is equivalent to `IsRightEigenvalue`. -/
theorem mem_rightSpectrum_iff_isRightEigenvalue {lam} :
    lam ∈ rightSpectrum ι ↔ IsRightEigenvalue ι lam := Iff.rfl
/-- Real octonions in the right spectrum coincide with the level-$0$ real spectrum. -/
theorem real_mem_rightSpectrum_iff {μ : ℝ} :
    (μ • (1 : 𝕆)) ∈ rightSpectrum ι ↔ μ ∈ realSpectrum ι := by simp [octRightMul_real]
/-- $G_2$-invariance of the level-$1$ right spectrum of $h$. -/
theorem g2Act_mem_rightSpectrum_iff (γ : RingAut 𝕆) {lam} :
    γ lam ∈ rightSpectrum ι ↔ lam ∈ rightSpectrum ι := by
  have hdir (g : RingAut 𝕆) {x} : x ∈ rightSpectrum ι → g x ∈ rightSpectrum ι :=
    fun hx ↦ let ⟨w, hne, hw⟩ := (mem_rightSpectrum_iff ι).mp hx; (mem_rightSpectrum_iff ι).mpr
      ⟨g2Act ι g w, fun h0 ↦ hne (by simpa using congrArg (g2Act ι g⁻¹) h0), by
        rw [structureOp_g2Act, ← g2Act_octRightMul, hw]⟩
  exact ⟨fun h ↦ by simpa using hdir γ⁻¹ h, hdir γ⟩

/-- Two-step operator $h - R_{\lambda_2} R_{\lambda_1}$ on $W$. -/
noncomputable def twoStepOp (lam₁ lam₂ : 𝕆) : Module.End ℝ (𝕆 ⊗[ℝ] V) :=
  structureOp ι - octRightMul V lam₂ ∘ₗ octRightMul V lam₁
/-- Defining formula for `twoStepOp`. -/
theorem twoStepOp_def (lam₁ lam₂) :
    twoStepOp ι lam₁ lam₂ = structureOp ι - octRightMul V lam₂ ∘ₗ octRightMul V lam₁ := (rfl)
@[simp, grind =] theorem twoStepOp_apply (lam₁ lam₂) (w : 𝕆 ⊗[ℝ] V) :
    twoStepOp ι lam₁ lam₂ w = structureOp ι w - octRightMul V lam₂ (octRightMul V lam₁ w) := (rfl)

/-- Existence of a nonzero solution $w \in W$ to $h(w) = (w \lambda_1) \lambda_2$. -/
def HasTwoStepSolution (lam₁ lam₂ : 𝕆) : Prop :=
  ∃ w : 𝕆 ⊗[ℝ] V, w ≠ 0 ∧ structureOp ι w = octRightMul V lam₂ (octRightMul V lam₁ w)
/-- Defining formula for `HasTwoStepSolution`. -/
theorem hasTwoStepSolution_def (lam₁ lam₂) : HasTwoStepSolution ι lam₁ lam₂ ↔
    ∃ w : 𝕆 ⊗[ℝ] V, w ≠ 0 ∧ structureOp ι w = octRightMul V lam₂ (octRightMul V lam₁ w) := Iff.rfl
/-- `HasTwoStepSolution` holds iff $\ker(h - R_{\lambda_2} R_{\lambda_1}) \neq 0$. -/
theorem hasTwoStepSolution_iff_ker_ne_bot (lam₁ lam₂) :
    HasTwoStepSolution ι lam₁ lam₂ ↔ LinearMap.ker (twoStepOp ι lam₁ lam₂) ≠ ⊥ :=
  (ker_sub_ne_bot_iff (structureOp ι) (octRightMul V lam₂ ∘ₗ octRightMul V lam₁)).symm

/-- Two-step pencil $P_{\mathbf{a}} = h - a_0 I - a_1 R_u - a_2 R_v - a_3 R_v R_u$ on $W$. -/
noncomputable def twoStepPencil (u v : 𝕆) (a : Fin 4 → ℝ) : Module.End ℝ (𝕆 ⊗[ℝ] V) :=
  structureOp ι - a 0 • LinearMap.id - a 1 • octRightMul V u - a 2 • octRightMul V v -
    a 3 • (octRightMul V v ∘ₗ octRightMul V u)
/-- Defining formula for `twoStepPencil`. -/
theorem twoStepPencil_def (u v a) :
    twoStepPencil ι u v a = structureOp ι - a 0 • LinearMap.id - a 1 • octRightMul V u -
      a 2 • octRightMul V v - a 3 • (octRightMul V v ∘ₗ octRightMul V u) := (rfl)
@[simp, grind =] theorem twoStepPencil_apply (u v a) (w : 𝕆 ⊗[ℝ] V) :
    twoStepPencil ι u v a w = structureOp ι w - a 0 • w - a 1 • octRightMul V u w -
      a 2 • octRightMul V v w - a 3 • octRightMul V v (octRightMul V u w) := (rfl)
/-- $G_2$-covariance of `twoStepPencil`. -/
theorem g2Act_twoStepPencil (γ : RingAut 𝕆) (u v a) (w : 𝕆 ⊗[ℝ] V) :
    g2Act ι γ (twoStepPencil ι u v a w) = twoStepPencil ι (γ u) (γ v) a (g2Act ι γ w) := by
  simp only [twoStepPencil_apply, map_sub, map_smul, structureOp_g2Act, g2Act_octRightMul]
/-- `spaceWEquiv` intertwines `twoStepPencil` with that on the model space. -/
theorem spaceWEquiv_twoStepPencil (u v a) (w : 𝕆 ⊗[ℝ] V) :
    spaceWEquiv ι (twoStepPencil ι u v a w) =
      twoStepPencil (.refl ℝ Im𝕆) u v a (spaceWEquiv ι w) := by
  simp only [twoStepPencil_apply, map_sub, map_smul, spaceWEquiv_octRightMul,
    show spaceWEquiv ι (structureOp ι w) = structureOp (.refl ℝ Im𝕆) (spaceWEquiv ι w) from
      LinearMap.congr_fun (spaceWEquiv_comp_structureOp ι) w]

/-- Two-parameter family $h_{\alpha,\beta} = \beta h + (\beta - \alpha) I$. -/
noncomputable def structureOpFamily (α β : ℝ) : Module.End ℝ (𝕆 ⊗[ℝ] V) :=
  β • structureOp ι + (β - α) • LinearMap.id
/-- Affine decomposition $h_{\alpha,\beta} = \beta h + (\beta - \alpha) I$. -/
theorem structureOpFamily_eq (α β) :
    structureOpFamily ι α β = β • structureOp ι + (β - α) • LinearMap.id := (rfl)
/-- Basis-independent formula for `structureOpFamily` on pure tensors. -/
theorem structureOpFamily_tmul_of_orthonormalBasis {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ V) (α β : ℝ) (p : 𝕆) (v : V) :
    structureOpFamily ι α β (p ⊗ₜ[ℝ] v) =
      ∑ i : κ, (((-α * ⟪e i, v⟫_ℝ) • (1 : 𝕆) +
        β • CayleyDickson.cross (ι (e i)).1 (ι v).1) * p) ⊗ₜ[ℝ] e i := by
  rw [structureOpFamily_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, structureOp_tmul_of_orthonormalBasis ι e, Finset.smul_sum,
    show (β - α) • (p ⊗ₜ[ℝ] v) = ∑ i : κ, (((β - α) * ⟪e i, v⟫_ℝ) • p) ⊗ₜ[ℝ] e i by
      conv_lhs => rw [← e.sum_repr' v]
      simp [TensorProduct.tmul_sum, Finset.smul_sum, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_smul],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.smul_tmul', ← TensorProduct.add_tmul]; congr 1
  rw [mul_eq_neg_inner_smul_one_add_cross (ι (e i)).2 (ι v).2,
    show ⟪(ι (e i)).1, (ι v).1⟫_ℝ = ⟪e i, v⟫_ℝ from ι.inner_map_map (e i) v]
  simp only [add_mul, smul_mul_assoc, neg_mul, one_mul, smul_add, smul_smul]; module
@[simp, grind =] theorem structureOpFamily_one_one : structureOpFamily ι 1 1 = structureOp ι := by
  rw [structureOpFamily_eq]; simp
@[simp, grind =] theorem structureOpFamily_zero_right (α) :
    structureOpFamily ι α 0 = (-α) • LinearMap.id := by rw [structureOpFamily_eq]; simp
/-- Every operator $h_{\alpha,\beta}$ is self-adjoint. -/
theorem structureOpFamily_isSymmetric (α β) : (structureOpFamily ι α β).IsSymmetric := fun w w' ↦ by
  simp only [structureOpFamily_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    structureOp_isSymmetric ι w w']
/-- Every operator $h_{\alpha,\beta}$ is $G_2$-equivariant. -/
theorem structureOpFamily_g2Act (α β) (γ : RingAut 𝕆) (w : 𝕆 ⊗[ℝ] V) :
    structureOpFamily ι α β (g2Act ι γ w) = g2Act ι γ (structureOpFamily ι α β w) := by
  simp [structureOpFamily_eq, structureOp_g2Act]

/-- Level-$0$ real spectrum of $h_{\alpha,\beta}$. -/
def realSpectrumFamily (α β : ℝ) : Set ℝ :=
  {μ : ℝ | LinearMap.ker (structureOpFamily ι α β - μ • LinearMap.id) ≠ ⊥}
/-- Defining formula for `realSpectrumFamily`. -/
theorem realSpectrumFamily_def (α β) : realSpectrumFamily ι α β =
    {μ : ℝ | LinearMap.ker (structureOpFamily ι α β - μ • LinearMap.id) ≠ ⊥} := (rfl)
@[simp, grind =] theorem mem_realSpectrumFamily_iff (α β) {μ} :
    μ ∈ realSpectrumFamily ι α β ↔
      ∃ w : 𝕆 ⊗[ℝ] V, w ≠ 0 ∧ structureOpFamily ι α β w = μ • w :=
  ker_sub_ne_bot_iff (structureOpFamily ι α β) (μ • LinearMap.id)

/-- Level-$1$ right spectrum of $h_{\alpha,\beta}$. -/
def rightSpectrumFamily (α β : ℝ) : Set 𝕆 :=
  {lam : 𝕆 | LinearMap.ker (structureOpFamily ι α β - octRightMul V lam) ≠ ⊥}
/-- Defining formula for `rightSpectrumFamily`. -/
theorem rightSpectrumFamily_def (α β) : rightSpectrumFamily ι α β =
    {lam : 𝕆 | LinearMap.ker (structureOpFamily ι α β - octRightMul V lam) ≠ ⊥} := (rfl)
@[simp, grind =] theorem mem_rightSpectrumFamily_iff (α β) {lam} :
    lam ∈ rightSpectrumFamily ι α β ↔
      ∃ w : 𝕆 ⊗[ℝ] V, w ≠ 0 ∧ structureOpFamily ι α β w = octRightMul V lam w :=
  ker_sub_ne_bot_iff (structureOpFamily ι α β) (octRightMul V lam)

/-- For $\beta \neq 0$, real eigenspaces of $h_{\alpha,\beta}$ match those of $h$. -/
theorem ker_structureOpFamily_sub_smul (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (μ : ℝ) :
    LinearMap.ker (structureOpFamily ι α β - (β * μ + (β - α)) • LinearMap.id) =
      LinearMap.ker (structureOp ι - μ • LinearMap.id) := by
  rw [show structureOpFamily ι α β - (β * μ + (β - α)) • LinearMap.id =
    β • (structureOp ι - μ • LinearMap.id) by rw [structureOpFamily_eq]; module,
    LinearMap.ker_smul _ _ hβ]
/-- Affine transport of the level-$0$ real spectrum for $\beta \neq 0$. -/
theorem affine_mem_realSpectrumFamily_iff (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (μ : ℝ) :
    β * μ + (β - α) ∈ realSpectrumFamily ι α β ↔ μ ∈ realSpectrum ι := by
  rw [realSpectrumFamily_def, realSpectrum_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    ker_structureOpFamily_sub_smul ι α hβ μ]
/-- For $\beta \neq 0$, right eigenspaces of $h_{\alpha,\beta}$ match those of $h$. -/
theorem ker_structureOpFamily_sub_octRightMul (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (lam) :
    LinearMap.ker (structureOpFamily ι α β - octRightMul V (β • lam + (β - α) • (1 : 𝕆))) =
      LinearMap.ker (structureOp ι - octRightMul V lam) := by
  rw [show structureOpFamily ι α β - octRightMul V (β • lam + (β - α) • (1 : 𝕆)) =
      β • (structureOp ι - octRightMul V lam) by
    rw [structureOpFamily_eq, octRightMul_add, octRightMul_smul, octRightMul_real]; module,
    LinearMap.ker_smul _ _ hβ]
/-- Affine transport of the level-$1$ right spectrum for $\beta \neq 0$. -/
theorem affine_mem_rightSpectrumFamily_iff (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (lam) :
    β • lam + (β - α) • (1 : 𝕆) ∈ rightSpectrumFamily ι α β ↔ lam ∈ rightSpectrum ι := by
  rw [rightSpectrumFamily_def, rightSpectrum_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    ker_structureOpFamily_sub_octRightMul ι α hβ lam]
/-- Inverse form of the level-$1$ right-spectrum transport for $\beta \neq 0$. -/
theorem mem_rightSpectrumFamily_iff_of_ne_zero (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (lam) :
    lam ∈ rightSpectrumFamily ι α β ↔ β⁻¹ • (lam - (β - α) • (1 : 𝕆)) ∈ rightSpectrum ι := by
  rw [← affine_mem_rightSpectrumFamily_iff ι α hβ, smul_smul, mul_inv_cancel₀ hβ, one_smul,
    sub_add_cancel]

/-- Two-step pencil affine equivalence for $h_{\alpha,\beta}$ when $\beta \neq 0$. -/
theorem structureOpFamily_twoStepPencil_eq (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (u v : 𝕆) (a : Fin 4 → ℝ) :
    structureOpFamily ι α β - a 0 • LinearMap.id - a 1 • octRightMul V u -
        a 2 • octRightMul V v - a 3 • (octRightMul V v ∘ₗ octRightMul V u) =
      β • twoStepPencil ι u v ![(a 0 - (β - α)) / β, a 1 / β, a 2 / β, a 3 / β] := by
  rw [structureOpFamily_eq, twoStepPencil_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_sub, smul_smul,
    mul_div_cancel₀ _ hβ]; module
/-- For $\beta \neq 0$, the affine change of pencil coefficients preserves kernels. -/
theorem ker_structureOpFamily_twoStepPencil_eq (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (u v : 𝕆) (a : Fin 4 → ℝ) :
    LinearMap.ker (structureOpFamily ι α β - a 0 • LinearMap.id - a 1 • octRightMul V u -
        a 2 • octRightMul V v - a 3 • (octRightMul V v ∘ₗ octRightMul V u)) =
      LinearMap.ker (twoStepPencil ι u v ![(a 0 - (β - α)) / β, a 1 / β, a 2 / β, a 3 / β]) := by
  rw [structureOpFamily_twoStepPencil_eq ι α hβ u v a, LinearMap.ker_smul _ _ hβ]

private lemma nonempty_unit_spaceW : ((1 : 𝕆) ⊗ₜ[ℝ] ι.symm (stdImagBasis 0)) ≠ 0 := fun h0 ↦
  (one_ne_zero : (1 : ℝ) ≠ 0) <| by
    simpa [TensorProduct.norm_tmul, stdImagBasis.orthonormal.1 0] using congrArg (‖·‖) h0

/-- At $\beta = 0$, the real spectrum of $h_{\alpha,0} = -\alpha I$ is $\{-\alpha\}$. -/
theorem realSpectrumFamily_zero_right (α : ℝ) : realSpectrumFamily ι α 0 = {-α} := by
  ext μ; rw [mem_realSpectrumFamily_iff, Set.mem_singleton_iff, structureOpFamily_zero_right]
  refine ⟨fun ⟨w, hne, hw⟩ ↦ ?_, fun h ↦ h ▸ ⟨_, nonempty_unit_spaceW ι, by simp⟩⟩
  rcases smul_eq_zero.mp (show (μ - -α) • w = 0 by
    simp only [sub_smul, LinearMap.smul_apply, LinearMap.id_apply] at hw ⊢; rw [hw, sub_self]) with
    h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hne

/-- At $\beta = 0$, the right spectrum of $h_{\alpha,0} = -\alpha I$ is $\{-\alpha \cdot 1\}$. -/
theorem rightSpectrumFamily_zero_right (α : ℝ) :
    rightSpectrumFamily ι α 0 = {(-α) • (1 : 𝕆)} := by
  ext lam; rw [mem_rightSpectrumFamily_iff, Set.mem_singleton_iff, structureOpFamily_zero_right]
  refine ⟨fun ⟨w, hne, hw⟩ ↦ ?_, fun h ↦ h ▸ ⟨_, nonempty_unit_spaceW ι, by rw [octRightMul_real]⟩⟩
  have h0 : octRightMul V (lam - (-α) • (1 : 𝕆)) w = 0 := by
    simp only [octRightMul_sub, octRightMul_real, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hw ⊢; rw [← hw, sub_self]
  rcases mul_eq_zero.mp (show ‖lam - (-α) • (1 : 𝕆)‖ * ‖w‖ = 0 by
    rw [← norm_octRightMul, h0, norm_zero]) with h | h
  · exact sub_eq_zero.mp (norm_eq_zero.mp h)
  · exact absurd (norm_eq_zero.mp h) hne

end SpectraAndFamily

end Papers.arxiv_2610_26613
