module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "Octonionic structure
   operator and its right spectrum", arXiv:2606.08299, https://arxiv.org/abs/2606.08299v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08299.OctonionFano
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The Octonionic Extension $W = \mathbb{O} \otimes_{\mathbb{R}} V$ and Structure Operator $h$

Formalizes the octonionic extension $W = \mathbb{O} \otimes_{\mathbb{R}} V$, its left and right
octonionic multiplication operators $L_a, R_a$, the diagonal $G_2$-action, the basis-free tensor
identifications $W \cong V \oplus (\mathrm{Im}\,\mathbb{O} \otimes_{\mathbb{R}} V) \cong
V \oplus \mathrm{End}(V)$, the structure operator $h : W \to W$, its self-adjointness and
$G_2$-equivariance, and the two-dimensional $G_2$-invariant self-adjoint subspace of left
octonionic multiplication endomorphisms.

## Main declarations

- `Papers.arxiv_2606_08299.octW`: the octonionic extension `DivisionOctonionReal ⊗[ℝ] V`.
- `Papers.arxiv_2606_08299.leftMulW`, `Papers.arxiv_2606_08299.rightMulW`: left and right
  octonionic multiplication on `octW V`.
- `Papers.arxiv_2606_08299.diagAction`: diagonal $G_2$-action on `octW V`.
- `Papers.arxiv_2606_08299.tensorOfReal`, `Papers.arxiv_2606_08299.tensorOfEnd`: basis-free
  embeddings of `V` and `V →ₗ[ℝ] V` into `octW V`.
- `Papers.arxiv_2606_08299.structureOp`: the octonionic structure operator $h : W \to W$.
- `Papers.arxiv_2606_08299.structureOp_isSymmetric`,
  `Papers.arxiv_2606_08299.structureOp_comm_diagAction`: self-adjointness and
  $G_2$-equivariance of $h$.
- `Papers.arxiv_2606_08299.leftMultG2InvariantSA`,
  `Papers.arxiv_2606_08299.finrank_leftMultG2InvariantSA`: the $2$-dimensional $G_2$-invariant
  self-adjoint subspace $\mathcal{M}^{G_2}_{\mathrm{sa}}$ spanned by $h^{(a,b)}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08299

open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal
open scoped InnerProductSpace TensorProduct

private theorem norm_one_oct : ‖(1 : DivisionOctonionReal)‖ = 1 := by
  rw [norm_eq_sqrt_normSq, map_one, Real.sqrt_one]

private theorem inner_one_one_oct : ⟪(1 : DivisionOctonionReal), 1⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_one_oct, one_pow]

/-! ### Octonionic extension $W = \mathbb{O} \otimes_{\mathbb{R}} V$ and multiplication -/

/-- The octonionic extension $W = \mathbb{O} \otimes_{\mathbb{R}} V$. -/
abbrev octW (V : Type*) [AddCommGroup V] [Module ℝ V] : Type _ :=
  DivisionOctonionReal ⊗[ℝ] V

private theorem ext_tmul {V M : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup M]
    [Module ℝ M] {f g : octW V →ₗ[ℝ] M} (h : ∀ x v, f (x ⊗ₜ[ℝ] v) = g (x ⊗ₜ[ℝ] v)) :
    f = g :=
  LinearMap.ext fun w ↦ w.inductionOn h fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]

private theorem oct_inner_smul_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : ℝ) (x y : octW V) : ⟪r • x, y⟫_ℝ = r * ⟪x, y⟫_ℝ :=
  real_inner_smul_left x y r

private theorem oct_inner_smul_right {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : ℝ) (x y : octW V) : ⟪x, r • y⟫_ℝ = r * ⟪x, y⟫_ℝ :=
  real_inner_smul_right x y r

section MultiplicationW

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

variable (V) in
/-- Left octonionic multiplication $L_a(x \otimes v) = (a x) \otimes v$ on $W$. -/
def leftMulW (a : DivisionOctonionReal) : octW V →ₗ[ℝ] octW V :=
  (LinearMap.mul ℝ DivisionOctonionReal a).rTensor V

variable (V) in
/-- Right octonionic multiplication $R_a(x \otimes v) = (x a) \otimes v$ on $W$. -/
def rightMulW (a : DivisionOctonionReal) : octW V →ₗ[ℝ] octW V :=
  ((LinearMap.mul ℝ DivisionOctonionReal).flip a).rTensor V

@[simp] theorem leftMulW_tmul (a x : DivisionOctonionReal) (v : V) :
    leftMulW V a (x ⊗ₜ[ℝ] v) = (a * x) ⊗ₜ[ℝ] v := by rfl

@[simp] theorem rightMulW_tmul (a x : DivisionOctonionReal) (v : V) :
    rightMulW V a (x ⊗ₜ[ℝ] v) = (x * a) ⊗ₜ[ℝ] v := by rfl

@[simp] theorem leftMulW_zero : leftMulW V 0 = 0 := ext_tmul fun _ _ ↦ by simp
@[simp] theorem rightMulW_zero : rightMulW V 0 = 0 := ext_tmul fun _ _ ↦ by simp
@[simp] theorem leftMulW_one : leftMulW V 1 = LinearMap.id := ext_tmul fun _ _ ↦ by simp
@[simp] theorem rightMulW_one : rightMulW V 1 = LinearMap.id := ext_tmul fun _ _ ↦ by simp

@[simp] theorem leftMulW_neg (a : DivisionOctonionReal) : leftMulW V (-a) = -leftMulW V a :=
  ext_tmul fun _ _ ↦ by simp [TensorProduct.neg_tmul]
@[simp] theorem rightMulW_neg (a : DivisionOctonionReal) : rightMulW V (-a) = -rightMulW V a :=
  ext_tmul fun _ _ ↦ by simp [TensorProduct.neg_tmul]
@[simp] theorem leftMulW_add (a b : DivisionOctonionReal) :
    leftMulW V (a + b) = leftMulW V a + leftMulW V b :=
  ext_tmul fun _ _ ↦ by simp [add_mul, TensorProduct.add_tmul]
@[simp] theorem rightMulW_add (a b : DivisionOctonionReal) :
    rightMulW V (a + b) = rightMulW V a + rightMulW V b :=
  ext_tmul fun _ _ ↦ by simp [mul_add, TensorProduct.add_tmul]
@[simp] theorem leftMulW_sub (a b : DivisionOctonionReal) :
    leftMulW V (a - b) = leftMulW V a - leftMulW V b :=
  ext_tmul fun _ _ ↦ by simp [sub_mul, TensorProduct.sub_tmul]
@[simp] theorem rightMulW_sub (a b : DivisionOctonionReal) :
    rightMulW V (a - b) = rightMulW V a - rightMulW V b :=
  ext_tmul fun _ _ ↦ by simp [mul_sub, TensorProduct.sub_tmul]
@[simp] theorem leftMulW_smul (r : ℝ) (a : DivisionOctonionReal) :
    leftMulW V (r • a) = r • leftMulW V a :=
  ext_tmul fun _ _ ↦ by simp [smul_mul_assoc, TensorProduct.smul_tmul]
@[simp] theorem rightMulW_smul (r : ℝ) (a : DivisionOctonionReal) :
    rightMulW V (r • a) = r • rightMulW V a :=
  ext_tmul fun _ _ ↦ by simp [mul_smul_comm, TensorProduct.smul_tmul]

theorem rightMulW_comp_rightMulW_of_mem_imaginary {u : DivisionOctonionReal}
    (hu : u ∈ imaginary ℝ) :
    rightMulW V u ∘ₗ rightMulW V u = -(‖u‖ ^ 2) • LinearMap.id :=
  ext_tmul fun _ _ ↦ by
    simp [right_alternative, mul_self_of_mem_imaginary hu, mul_neg, mul_smul_comm,
      TensorProduct.neg_tmul, TensorProduct.smul_tmul]

theorem rightMulW_sq_eq_neg {u : DivisionOctonionReal} (hu : u ∈ imaginary ℝ) (hnu : ‖u‖ = 1) :
    rightMulW V u ∘ₗ rightMulW V u = -LinearMap.id := by
  rw [rightMulW_comp_rightMulW_of_mem_imaginary hu, hnu, one_pow, neg_smul, one_smul]

theorem rightMulW_rightMulW_of_unit {u : DivisionOctonionReal} (hu : u ∈ imaginary ℝ)
    (hnu : ‖u‖ = 1) (w : octW V) : rightMulW V u (rightMulW V u w) = -w :=
  DFunLike.congr_fun (rightMulW_sq_eq_neg hu hnu) w

theorem leftMulW_comp_leftMulW_of_mem_imaginary {u : DivisionOctonionReal}
    (hu : u ∈ imaginary ℝ) :
    leftMulW V u ∘ₗ leftMulW V u = -(‖u‖ ^ 2) • LinearMap.id :=
  ext_tmul fun _ _ ↦ by
    simp [← left_alternative, mul_self_of_mem_imaginary hu, neg_mul, smul_mul_assoc,
      TensorProduct.neg_tmul, TensorProduct.smul_tmul]

theorem leftMulW_sq_eq_neg {u : DivisionOctonionReal} (hu : u ∈ imaginary ℝ) (hnu : ‖u‖ = 1) :
    leftMulW V u ∘ₗ leftMulW V u = -LinearMap.id := by
  rw [leftMulW_comp_leftMulW_of_mem_imaginary hu, hnu, one_pow, neg_smul, one_smul]

/-- Clifford anticommutation relation $L_{\hat u} L_{\hat v} + L_{\hat v} L_{\hat u} =
-2\langle \hat u, \hat v\rangle \mathrm{id}$ for imaginary octonions. -/
theorem leftMulW_anticomm_of_mem_imaginary {u v : DivisionOctonionReal}
    (hu : u ∈ imaginary ℝ) (hv : v ∈ imaginary ℝ) :
    leftMulW V u ∘ₗ leftMulW V v + leftMulW V v ∘ₗ leftMulW V u =
      -(2 * ⟪u, v⟫_ℝ) • LinearMap.id := by
  refine ext_tmul fun x y ↦ ?_
  have hassoc : u * (v * x) + v * (u * x) = (u * v + v * u) * x := by
    have h0 := left_alternative (u + v) x
    simp only [add_mul, mul_add, left_alternative u x, left_alternative v x] at h0
    have h1 : u * (u * x) + (v * u * x + u * v * x) + v * (v * x) =
        u * (u * x) + (u * (v * x) + v * (u * x)) + v * (v * x) := by
      have h0' := h0; abel_nf at h0' ⊢; exact h0'
    rw [add_mul, add_comm (u * v * x)]
    exact (add_left_cancel (add_right_cancel h1)).symm
  have hanti : u * v + v * u = -(2 * ⟪u, v⟫_ℝ) • (1 : DivisionOctonionReal) := by
    rw [inner_eq_imaginaryForm_of_mem hv]
    exact mul_add_mul_swap_of_mem hu hv
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, leftMulW_tmul,
    leftMulW_tmul, leftMulW_tmul, leftMulW_tmul, ← TensorProduct.add_tmul, hassoc, hanti,
    neg_smul, neg_mul, smul_mul_assoc, one_mul, TensorProduct.neg_tmul,
    ← TensorProduct.smul_tmul', LinearMap.smul_apply, LinearMap.id_apply, neg_smul]

end MultiplicationW

section MultiplicationInner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Adjointness of left multiplication in `DivisionOctonionReal`: `⟪a * x, y⟫ = ⟪x, star a * y⟫`. -/
theorem inner_leftMul_adj (a x y : DivisionOctonionReal) :
    ⟪a * x, y⟫_ℝ = ⟪x, star a * y⟫_ℝ := by
  rw [real_inner_eq_re_mul_star, real_inner_eq_re_mul_star, star_mul, star_star, re_mul_mul,
    re_mul_comm a (x * star y), re_mul_mul]

private theorem inner_rightMul_adj (a x y : DivisionOctonionReal) :
    ⟪x * a, y⟫_ℝ = ⟪x, y * star a⟫_ℝ := by
  rw [real_inner_eq_re_mul_star, real_inner_eq_re_mul_star, star_mul, star_star, re_mul_mul]

theorem inner_leftMulW_adj (a : DivisionOctonionReal) (w₁ w₂ : octW V) :
    ⟪leftMulW V a w₁, w₂⟫_ℝ = ⟪w₁, leftMulW V (star a) w₂⟫_ℝ := by
  refine w₁.inductionOn (fun x v₁ ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, inner_add_left, h₁, h₂])
  refine w₂.inductionOn (fun y v₂ ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [inner_add_right, map_add, h₁, h₂])
  simp only [leftMulW_tmul, TensorProduct.inner_tmul, inner_leftMul_adj]

theorem inner_rightMulW_adj (a : DivisionOctonionReal) (w₁ w₂ : octW V) :
    ⟪rightMulW V a w₁, w₂⟫_ℝ = ⟪w₁, rightMulW V (star a) w₂⟫_ℝ := by
  refine w₁.inductionOn (fun x v₁ ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, inner_add_left, h₁, h₂])
  refine w₂.inductionOn (fun y v₂ ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [inner_add_right, map_add, h₁, h₂])
  simp only [rightMulW_tmul, TensorProduct.inner_tmul, inner_rightMul_adj]

theorem rightMulW_skew_of_mem_imaginary {a : DivisionOctonionReal} (ha : a ∈ imaginary ℝ)
    (w₁ w₂ : octW V) : ⟪rightMulW V a w₁, w₂⟫_ℝ = -⟪w₁, rightMulW V a w₂⟫_ℝ := by
  rw [inner_rightMulW_adj, mem_imaginary_iff_star_eq_neg.mp ha, rightMulW_neg,
    LinearMap.neg_apply, inner_neg_right]

theorem leftMulW_skew_of_mem_imaginary {a : DivisionOctonionReal} (ha : a ∈ imaginary ℝ)
    (w₁ w₂ : octW V) : ⟪leftMulW V a w₁, w₂⟫_ℝ = -⟪w₁, leftMulW V a w₂⟫_ℝ := by
  rw [inner_leftMulW_adj, mem_imaginary_iff_star_eq_neg.mp ha, leftMulW_neg,
    LinearMap.neg_apply, inner_neg_right]

end MultiplicationInner

/-! ### Diagonal $G_2$-action and splitting $W \cong V \oplus (\mathrm{Im}\,\mathbb{O} \otimes
V)$ -/

section DiagAction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The $G_2$-action on $V$ transported across `iso : V ≃ₗᵢ[ℝ] imaginary ℝ`. -/
def g2ActionV (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) : V ≃ₗᵢ[ℝ] V :=
  iso.trans (g.restrictImag.trans iso.symm)

@[simp] theorem g2ActionV_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (v : V) :
    g2ActionV iso g v = iso.symm (g.restrictImag (iso v)) := by rfl

@[simp] theorem g2ActionV_one (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : g2ActionV iso 1 = 1 :=
  LinearIsometryEquiv.ext fun v ↦ by simp

@[simp] theorem g2ActionV_mul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g₁ g₂ : AlgAut) :
    g2ActionV iso (g₁ * g₂) = g2ActionV iso g₁ * g2ActionV iso g₂ :=
  LinearIsometryEquiv.ext fun v ↦ by simp

@[simp] theorem g2ActionV_inv (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) :
    g2ActionV iso g⁻¹ = (g2ActionV iso g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← g2ActionV_mul, mul_inv_cancel, g2ActionV_one])

theorem g2ActionV_symm (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) :
    (g2ActionV iso g).symm = g2ActionV iso g⁻¹ := by rw [g2ActionV_inv]; rfl

/-- The diagonal $G_2$-action on $W = \mathbb{O} \otimes_{\mathbb{R}} V$. -/
def diagAction (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) : octW V ≃ₗᵢ[ℝ] octW V :=
  TensorProduct.congrIsometry g.toLinearIsometryEquiv (g2ActionV iso g)

@[simp] theorem diagAction_tmul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut)
    (x : DivisionOctonionReal) (v : V) :
    diagAction iso g (x ⊗ₜ[ℝ] v) = g x ⊗ₜ[ℝ] iso.symm (g.restrictImag (iso v)) := by rfl

private theorem diagAction_ext {f₁ f₂ : octW V ≃ₗᵢ[ℝ] octW V}
    (h : ∀ x v, f₁ (x ⊗ₜ[ℝ] v) = f₂ (x ⊗ₜ[ℝ] v)) : f₁ = f₂ :=
  LinearIsometryEquiv.toLinearEquiv_inj.mp <| LinearEquiv.toLinearMap_inj.mp <| ext_tmul h

@[simp] theorem diagAction_one (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : diagAction iso 1 = 1 :=
  diagAction_ext fun _ _ ↦ by simp

@[simp] theorem diagAction_mul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g₁ g₂ : AlgAut) :
    diagAction iso (g₁ * g₂) = diagAction iso g₁ * diagAction iso g₂ :=
  diagAction_ext fun _ _ ↦ by simp

@[simp] theorem diagAction_inv (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) :
    diagAction iso g⁻¹ = (diagAction iso g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← diagAction_mul, mul_inv_cancel, diagAction_one])

theorem diagAction_symm (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) :
    (diagAction iso g).symm = diagAction iso g⁻¹ := by rw [diagAction_inv]; rfl

theorem diagAction_leftMulW (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut)
    (a : DivisionOctonionReal) (w : octW V) :
    diagAction iso g (leftMulW V a w) = leftMulW V (g a) (diagAction iso g w) :=
  w.inductionOn (fun _ _ ↦ by simp [g.map_mul]) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]

theorem diagAction_comp_leftMulW (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut)
    (a : DivisionOctonionReal) :
    (diagAction iso g).toLinearMap ∘ₗ leftMulW V a =
      leftMulW V (g a) ∘ₗ (diagAction iso g).toLinearMap :=
  LinearMap.ext (diagAction_leftMulW iso g a)

theorem diagAction_rightMulW (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut)
    (a : DivisionOctonionReal) (w : octW V) :
    diagAction iso g (rightMulW V a w) = rightMulW V (g a) (diagAction iso g w) :=
  w.inductionOn (fun _ _ ↦ by simp [g.map_mul]) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]

theorem diagAction_comp_rightMulW (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut)
    (a : DivisionOctonionReal) :
    (diagAction iso g).toLinearMap ∘ₗ rightMulW V a =
      rightMulW V (g a) ∘ₗ (diagAction iso g).toLinearMap :=
  LinearMap.ext (diagAction_rightMulW iso g a)

/-- Dimension of `V` given an isometric identification with `imaginary ℝ`. -/
theorem finrank_eq_seven (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Module.finrank ℝ V = 7 := by
  rw [iso.toLinearEquiv.finrank_eq, finrank_imaginary ℝ]

/-- Dimension of `octW V` given an isometric identification `V ≃ₗᵢ[ℝ] imaginary ℝ`. -/
theorem finrank_octW (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Module.finrank ℝ (octW V) = 56 := by
  rw [Module.finrank_tensorProduct, DivisionOctonionReal.finrank_eq_eight, finrank_eq_seven iso]

private theorem sub_re_smul_one_mem_imaginary (x : DivisionOctonionReal) :
    x - x.fst.re • (1 : DivisionOctonionReal) ∈ imaginary ℝ := by
  rw [mem_imaginary_iff_re]; simp

/-- Projection of an octonion onto `imaginary ℝ`. -/
def octImagPart : DivisionOctonionReal →ₗ[ℝ] imaginary ℝ where
  toFun x := ⟨x - x.fst.re • (1 : DivisionOctonionReal), sub_re_smul_one_mem_imaginary x⟩
  map_add' x y := Subtype.ext (by simp [add_smul]; abel)
  map_smul' r x := Subtype.ext (by simp [smul_sub, smul_smul])

@[simp] theorem coe_octImagPart (x : DivisionOctonionReal) :
    (octImagPart x : DivisionOctonionReal) = x - x.fst.re • (1 : DivisionOctonionReal) := by rfl

@[simp] theorem octImagPart_one : octImagPart 1 = 0 := by ext1; simp

@[simp] theorem octImagPart_coe (a : imaginary ℝ) : octImagPart a.1 = a := by
  ext1; simp [mem_imaginary_iff_re.mp a.2]

private theorem lp_ext {A B : Type*} {p q : WithLp 2 (A × B)}
    (h1 : (WithLp.ofLp p).1 = (WithLp.ofLp q).1)
    (h2 : (WithLp.ofLp p).2 = (WithLp.ofLp q).2) : p = q :=
  congrArg (WithLp.toLp 2) (Prod.ext h1 h2)

/-- Orthogonal splitting $\mathbb{O} \simeq \mathbb{R} \oplus \mathrm{Im}\,\mathbb{O}$. -/
def octSplitEquiv : DivisionOctonionReal ≃ₗᵢ[ℝ] WithLp 2 (ℝ × imaginary ℝ) :=
  { toLinearEquiv :=
      { toFun := fun x ↦ .toLp 2 (x.fst.re, octImagPart x)
        invFun := fun p ↦ (WithLp.ofLp p).1 • (1 : DivisionOctonionReal) + (WithLp.ofLp p).2.1
        map_add' := fun _ _ ↦ lp_ext (by simp) (by simp)
        map_smul' := fun _ _ ↦ lp_ext (by simp) (by simp)
        left_inv := fun _ ↦ by simp
        right_inv := fun p ↦ lp_ext (by
          simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, add_fst, smul_fst, one_fst,
            QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, QuaternionAlgebra.re_one,
            smul_eq_mul, mul_one, add_eq_left]
          exact mem_imaginary_iff_re.mp (WithLp.ofLp p).2.2) (by simp) }
    norm_map' := fun x ↦ by
      have hre : x = x.fst.re • (1 : DivisionOctonionReal) + (octImagPart x).1 := by simp
      have horth : ⟪x.fst.re • (1 : DivisionOctonionReal), (octImagPart x).1⟫_ℝ = 0 := by
        rw [real_inner_smul_left, one_inner_of_mem_imaginary (octImagPart x).2, mul_zero]
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      change ⟪x.fst.re, x.fst.re⟫_ℝ + ⟪octImagPart x, octImagPart x⟫_ℝ = ⟪x, x⟫_ℝ
      calc ⟪x.fst.re, x.fst.re⟫_ℝ + ⟪octImagPart x, octImagPart x⟫_ℝ
          = ⟪x.fst.re • (1 : DivisionOctonionReal), x.fst.re • 1⟫_ℝ +
              ⟪(octImagPart x).1, (octImagPart x).1⟫_ℝ := by
                rw [RCLike.inner_apply, conj_trivial, Submodule.coe_inner, real_inner_smul_left,
                  real_inner_smul_right, inner_one_one_oct, mul_one, mul_comm]
        _ = ⟪x.fst.re • (1 : DivisionOctonionReal) + (octImagPart x).1,
              x.fst.re • (1 : DivisionOctonionReal) + (octImagPart x).1⟫_ℝ := by
                rw [inner_add_left, inner_add_right, inner_add_right, horth,
                  real_inner_comm (x.fst.re • 1) (octImagPart x).1, horth, add_zero, zero_add]
        _ = ⟪x, x⟫_ℝ := by rw [← hre] }

@[simp] theorem octSplitEquiv_apply (x : DivisionOctonionReal) :
    octSplitEquiv x = .toLp 2 (x.fst.re, octImagPart x) := by rfl

@[simp] theorem octSplitEquiv_symm_apply (p : WithLp 2 (ℝ × imaginary ℝ)) :
    octSplitEquiv.symm p =
      (WithLp.ofLp p).1 • (1 : DivisionOctonionReal) + (WithLp.ofLp p).2.1 := by rfl

end DiagAction

/-- Orthogonal splitting $W = \mathbb{O} \otimes V \simeq V \oplus
(\mathrm{Im}\,\mathbb{O} \otimes V)$. -/
def octWSplitEquiv (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    octW V ≃ₗᵢ[ℝ] WithLp 2 (V × (imaginary ℝ ⊗[ℝ] V)) :=
  let fwd : octW V →ₗ[ℝ] WithLp 2 (V × (imaginary ℝ ⊗[ℝ] V)) :=
    TensorProduct.lift
      { toFun := fun x ↦
          { toFun := fun v ↦ .toLp 2 (x.fst.re • v, octImagPart x ⊗ₜ[ℝ] v)
            map_add' := fun _ _ ↦ lp_ext (smul_add _ _ _) (TensorProduct.tmul_add _ _ _)
            map_smul' := fun _ _ ↦ lp_ext (smul_comm _ _ _) (TensorProduct.tmul_smul _ _ _) }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦
          lp_ext (by simp [add_smul]) (by simp [TensorProduct.add_tmul])
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦
          lp_ext (by simp [smul_smul]) (by simp [TensorProduct.smul_tmul']) }
  let bwd : WithLp 2 (V × (imaginary ℝ ⊗[ℝ] V)) →ₗ[ℝ] octW V :=
    { toFun := fun p ↦ (1 : DivisionOctonionReal) ⊗ₜ[ℝ] (WithLp.ofLp p).1 +
        (imaginary ℝ).subtype.rTensor V (WithLp.ofLp p).2
      map_add' := fun _ _ ↦ by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add, map_add]
        abel
      map_smul' := fun _ _ ↦ by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, TensorProduct.tmul_smul,
          map_smul, smul_add, RingHom.id_apply] }
  have hleft (w : octW V) : bwd (fwd w) = w := w.inductionOn
    (fun x v ↦ by
      change (1 : DivisionOctonionReal) ⊗ₜ[ℝ] (x.fst.re • v) +
          (x - x.fst.re • (1 : DivisionOctonionReal)) ⊗ₜ[ℝ] v = x ⊗ₜ[ℝ] v
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul,
        add_comm, sub_add_cancel])
    (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
  have hright (p : WithLp 2 (V × (imaginary ℝ ⊗[ℝ] V))) : fwd (bwd p) = p := by
    have ht : fwd ((imaginary ℝ).subtype.rTensor V (WithLp.ofLp p).2) =
        .toLp 2 (0, (WithLp.ofLp p).2) :=
      (WithLp.ofLp p).2.inductionOn
        (fun a u ↦ lp_ext (by simp [fwd, mem_imaginary_iff_re.mp a.2]) (by simp [fwd]))
        (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]; exact lp_ext (by simp) (by simp))
    change fwd ((1 : DivisionOctonionReal) ⊗ₜ[ℝ] (WithLp.ofLp p).1 +
        (imaginary ℝ).subtype.rTensor V (WithLp.ofLp p).2) = p
    rw [map_add, ht]; exact lp_ext (by simp [fwd]) (by simp [fwd])
  let invIso : WithLp 2 (V × (imaginary ℝ ⊗[ℝ] V)) ≃ₗᵢ[ℝ] octW V :=
    { toLinearEquiv := { __ := bwd, invFun := fwd, left_inv := hright, right_inv := hleft }
      norm_map' := fun p ↦ by
        have horth (v : V) (t : imaginary ℝ ⊗[ℝ] V) :
            ⟪(1 : DivisionOctonionReal) ⊗ₜ[ℝ] v, (imaginary ℝ).subtype.rTensor V t⟫_ℝ = 0 :=
          t.inductionOn
            (fun a u ↦ by
              change ⟪(1 : DivisionOctonionReal) ⊗ₜ[ℝ] v, a.1 ⊗ₜ[ℝ] u⟫_ℝ = 0
              simp [TensorProduct.inner_tmul, one_inner_of_mem_imaginary a.2])
            (fun _ _ h₁ h₂ ↦ by simp only [map_add, inner_add_right, h₁, h₂, add_zero])
        have hmap (t : imaginary ℝ ⊗[ℝ] V) :
            ⟪(imaginary ℝ).subtype.rTensor V t, (imaginary ℝ).subtype.rTensor V t⟫_ℝ = ⟪t, t⟫_ℝ :=
          TensorProduct.inner_map_map (imaginary ℝ).subtypeₗᵢ .id t t
        refine (sq_eq_sq₀ (norm_nonneg (bwd p)) (norm_nonneg p)).mp ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
        change ⟪(1 : DivisionOctonionReal) ⊗ₜ[ℝ] (WithLp.ofLp p).1 +
              (imaginary ℝ).subtype.rTensor V (WithLp.ofLp p).2,
            (1 : DivisionOctonionReal) ⊗ₜ[ℝ] (WithLp.ofLp p).1 +
              (imaginary ℝ).subtype.rTensor V (WithLp.ofLp p).2⟫_ℝ =
          ⟪(WithLp.ofLp p).1, (WithLp.ofLp p).1⟫_ℝ + ⟪(WithLp.ofLp p).2, (WithLp.ofLp p).2⟫_ℝ
        rw [inner_add_left, inner_add_right, inner_add_right, horth,
          real_inner_comm ((1 : DivisionOctonionReal) ⊗ₜ[ℝ] (WithLp.ofLp p).1)
            ((imaginary ℝ).subtype.rTensor V (WithLp.ofLp p).2),
          horth, add_zero, zero_add, hmap, TensorProduct.inner_tmul, inner_one_one_oct, one_mul] }
  invIso.symm

/-! ### Basis-free embeddings of $V$ and $\mathrm{End}(V)$ into $W$ -/

section Embeddings

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The cross-product endomorphism $J_u(v) = u \times v$ on $V$ induced by
`iso : V ≃ₗᵢ[ℝ] imaginary ℝ`. -/
def crossEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) : V →ₗ[ℝ] V where
  toFun v := iso.symm (imaginaryCross (iso u) (iso v))
  map_add' _ _ := by simp [imaginaryCross_add_right]
  map_smul' _ _ := by simp [imaginaryCross_smul_right]

@[simp] theorem crossEnd_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u v : V) :
    crossEnd iso u v = iso.symm (imaginaryCross (iso u) (iso v)) := by rfl

theorem crossEnd_self (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) : crossEnd iso u u = 0 := by simp

theorem crossEnd_swap (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u v : V) :
    crossEnd iso u v = -crossEnd iso v u := by
  rw [crossEnd_apply, crossEnd_apply, imaginaryCross_swap, map_neg]

theorem crossEnd_add_left (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u₁ u₂ : V) :
    crossEnd iso (u₁ + u₂) = crossEnd iso u₁ + crossEnd iso u₂ :=
  LinearMap.ext fun _ ↦ by simp [imaginaryCross_add_left]

theorem crossEnd_smul_left (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (r : ℝ) (u : V) :
    crossEnd iso (r • u) = r • crossEnd iso u :=
  LinearMap.ext fun _ ↦ by simp [imaginaryCross_smul_left]

theorem inner_crossEnd_self_left (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u v : V) :
    ⟪crossEnd iso u v, u⟫_ℝ = 0 := by
  rw [crossEnd_apply, ← iso.inner_map_map, iso.apply_symm_apply, inner_imaginaryCross_self_left]

theorem inner_crossEnd_self_right (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u v : V) :
    ⟪crossEnd iso u v, v⟫_ℝ = 0 := by
  rw [crossEnd_apply, ← iso.inner_map_map, iso.apply_symm_apply, inner_imaginaryCross_self_right]

theorem inner_crossEnd_skew (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u x y : V) :
    ⟪crossEnd iso u x, y⟫_ℝ = -⟪x, crossEnd iso u y⟫_ℝ := by
  rw [crossEnd_apply, crossEnd_apply, ← iso.inner_map_map, iso.apply_symm_apply,
    ← iso.inner_map_map x (iso.symm _), iso.apply_symm_apply, inner_eq_imaginaryForm,
    inner_eq_imaginaryForm, coe_imaginaryCross, coe_imaginaryCross, ← associativeForm_apply,
    imaginaryForm_comm (iso x).1, ← associativeForm_apply,
    ← associativeForm_rotate (iso u).1 (iso x).1 (iso y).1,
    associativeForm_swap (iso y).1 (iso x).1 (iso u).1,
    associativeForm_rotate (iso u).1 (iso y).1 (iso x).1]

theorem crossEnd_comp_crossEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u v : V) :
    crossEnd iso u (crossEnd iso u v) = ⟪u, v⟫_ℝ • u - ‖u‖ ^ 2 • v := by
  apply iso.injective
  simp only [crossEnd_apply, iso.apply_symm_apply, map_sub, map_smul]
  rw [imaginaryCross_imaginaryCross_eq_smul_sub_smul, iso.inner_map_map, iso.norm_map]

theorem g2ActionV_crossEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (u v : V) :
    g2ActionV iso g (crossEnd iso u v) = crossEnd iso (g2ActionV iso g u) (g2ActionV iso g v) := by
  simp

/-- Embedding of `V` into the real part $1 \otimes V \subset W$. -/
def tensorOfReal (v : V) : octW V := (1 : DivisionOctonionReal) ⊗ₜ[ℝ] v

theorem tensorOfReal_def (v : V) :
    tensorOfReal v = (1 : DivisionOctonionReal) ⊗ₜ[ℝ] v := by rfl

@[simp] theorem tensorOfReal_zero : tensorOfReal (0 : V) = 0 := by simp [tensorOfReal_def]
@[simp] theorem tensorOfReal_neg (v : V) : tensorOfReal (-v) = -tensorOfReal v := by
  simp [tensorOfReal_def, TensorProduct.tmul_neg]
@[simp] theorem tensorOfReal_add (u v : V) :
    tensorOfReal (u + v) = tensorOfReal u + tensorOfReal v := by
  simp [tensorOfReal_def, TensorProduct.tmul_add]
@[simp] theorem tensorOfReal_sub (u v : V) :
    tensorOfReal (u - v) = tensorOfReal u - tensorOfReal v := by
  simp [tensorOfReal_def, TensorProduct.tmul_sub]
@[simp] theorem tensorOfReal_smul (r : ℝ) (v : V) :
    tensorOfReal (r • v) = r • tensorOfReal v := by
  simp [tensorOfReal_def, TensorProduct.tmul_smul]

variable (V) in
/-- `ℝ`-linear map packaging `tensorOfReal`. -/
def tensorOfRealLM : V →ₗ[ℝ] octW V where
  toFun := tensorOfReal
  map_add' := tensorOfReal_add
  map_smul' := tensorOfReal_smul

@[simp] theorem tensorOfRealLM_apply (v : V) : tensorOfRealLM V v = tensorOfReal v := by rfl

@[simp] theorem inner_tensorOfReal_tensorOfReal (u v : V) :
    ⟪tensorOfReal u, tensorOfReal v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [tensorOfReal_def, tensorOfReal_def, TensorProduct.inner_tmul, inner_one_one_oct, one_mul]

theorem tensorOfReal_injective : Function.Injective (tensorOfReal : V → octW V) := by
  intro u v h
  have h0 : ‖tensorOfReal (u - v)‖ ^ 2 = 0 := by
    rw [tensorOfReal_sub, h, sub_self, norm_zero, sq, mul_zero]
  rw [← real_inner_self_eq_norm_sq, inner_tensorOfReal_tensorOfReal,
    real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  exact sub_eq_zero.mp h0

/-- Basis-free embedding $\mathrm{End}(V) \to W$ defined via `fanoBasis.map iso.symm`
(and shown independent of the choice of orthonormal basis in `tensorOfEnd_eq_sum_of_basis`). -/
def tensorOfEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) : octW V :=
  let e := fanoBasis.map iso.symm
  ∑ i : Fin 7, (iso (e i)).1 ⊗ₜ[ℝ] A (e i)

theorem tensorOfEnd_def (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    tensorOfEnd iso A =
      ∑ i : Fin 7, (iso (fanoBasis.map iso.symm i)).1 ⊗ₜ[ℝ]
        A (fanoBasis.map iso.symm i) := by rfl

/-- Basis independence of `tensorOfEnd`: the sum $\sum_i \hat f_i \otimes A f_i$ is the same
for every finite orthonormal basis `f` of `V`. -/
theorem tensorOfEnd_eq_sum_of_basis (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (A : V →ₗ[ℝ] V) :
    tensorOfEnd iso A = ∑ i : ι, (iso (f i)).1 ⊗ₜ[ℝ] A (f i) := by
  let e := fanoBasis.map iso.symm
  have h1 (i : ι) :
      (iso (f i)).1 ⊗ₜ[ℝ] A (f i) =
        ∑ j : Fin 7, ∑ k : Fin 7,
          (⟪e j, f i⟫_ℝ * ⟪f i, e k⟫_ℝ) • ((iso (e j)).1 ⊗ₜ[ℝ] A (e k)) := by
    have he1 : (iso (f i)).1 = ∑ j : Fin 7, ⟪e j, f i⟫_ℝ • (iso (e j)).1 := by
      nth_rw 1 [← e.sum_repr' (f i)]; simp
    have he2 : A (f i) = ∑ k : Fin 7, ⟪f i, e k⟫_ℝ • A (e k) := by
      nth_rw 1 [← e.sum_repr' (f i)]; simp [real_inner_comm (e _) (f i)]
    rw [he1, he2, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_smul,
        mul_comm]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm, tensorOfEnd_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hin (k : Fin 7) :
      ∑ i : ι, (⟪e j, f i⟫_ℝ * ⟪f i, e k⟫_ℝ) • ((iso (e j)).1 ⊗ₜ[ℝ] A (e k)) =
        (if j = k then (1 : ℝ) else 0) • ((iso (e j)).1 ⊗ₜ[ℝ] A (e k)) := by
    rw [← Finset.sum_smul, f.sum_inner_mul_inner, orthonormal_iff_ite.1 e.orthonormal]
  simp_rw [hin]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

@[simp] theorem tensorOfEnd_zero (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : tensorOfEnd iso 0 = 0 := by
  simp [tensorOfEnd_def]
@[simp] theorem tensorOfEnd_neg (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    tensorOfEnd iso (-A) = -tensorOfEnd iso A := by
  simp [tensorOfEnd_def, TensorProduct.tmul_neg]
@[simp] theorem tensorOfEnd_add (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A B : V →ₗ[ℝ] V) :
    tensorOfEnd iso (A + B) = tensorOfEnd iso A + tensorOfEnd iso B := by
  simp [tensorOfEnd_def, TensorProduct.tmul_add, Finset.sum_add_distrib]
@[simp] theorem tensorOfEnd_sub (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A B : V →ₗ[ℝ] V) :
    tensorOfEnd iso (A - B) = tensorOfEnd iso A - tensorOfEnd iso B := by
  simp [tensorOfEnd_def, TensorProduct.tmul_sub, Finset.sum_sub_distrib]
@[simp] theorem tensorOfEnd_smul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (r : ℝ) (A : V →ₗ[ℝ] V) :
    tensorOfEnd iso (r • A) = r • tensorOfEnd iso A := by
  simp [tensorOfEnd_def, TensorProduct.tmul_smul, Finset.smul_sum]

/-- `ℝ`-linear map packaging `tensorOfEnd iso`. -/
def tensorOfEndLM (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : (V →ₗ[ℝ] V) →ₗ[ℝ] octW V where
  toFun := tensorOfEnd iso
  map_add' := tensorOfEnd_add iso
  map_smul' := tensorOfEnd_smul iso

@[simp] theorem tensorOfEndLM_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    tensorOfEndLM iso A = tensorOfEnd iso A := by rfl

theorem tensorOfEnd_rankOne (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u v : V) :
    tensorOfEnd iso ((innerₛₗ ℝ u).smulRight v) = (iso u).1 ⊗ₜ[ℝ] v := by
  let e := fanoBasis.map iso.symm
  rw [tensorOfEnd_def]
  have hterm (i : Fin 7) :
      (iso (e i)).1 ⊗ₜ[ℝ] (((innerₛₗ ℝ u).smulRight v) (e i)) =
        (⟪e i, u⟫_ℝ • (iso (e i)).1) ⊗ₜ[ℝ] v := by
    simp only [LinearMap.smulRight_apply, innerₛₗ_apply_apply]
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', real_inner_comm u (e i)]
  have hexp : ∑ i : Fin 7, ⟪e i, u⟫_ℝ • (iso (e i)).1 = (iso u).1 := by
    nth_rw 2 [← e.sum_repr' u]; simp
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← TensorProduct.sum_tmul, hexp]

theorem tensorOfEnd_rankOne' (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u v : V) :
    tensorOfEnd iso (InnerProductSpace.rankOne ℝ v u).toLinearMap = (iso u).1 ⊗ₜ[ℝ] v :=
  tensorOfEnd_rankOne iso u v

@[simp] theorem inner_tensorOfReal_tensorOfEnd_eq_zero (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (v : V)
    (A : V →ₗ[ℝ] V) : ⟪tensorOfReal v, tensorOfEnd iso A⟫_ℝ = 0 := by
  rw [tensorOfReal_def, tensorOfEnd_def, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [TensorProduct.inner_tmul, one_inner_of_mem_imaginary (iso _).2, zero_mul]

@[simp] theorem inner_tensorOfEnd_tensorOfReal_eq_zero (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (A : V →ₗ[ℝ] V) (v : V) : ⟪tensorOfEnd iso A, tensorOfReal v⟫_ℝ = 0 := by
  rw [real_inner_comm (tensorOfReal v) (tensorOfEnd iso A),
    inner_tensorOfReal_tensorOfEnd_eq_zero]

theorem inner_tensorOfEnd_tensorOfEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (A B : V →ₗ[ℝ] V) :
    ⟪tensorOfEnd iso A, tensorOfEnd iso B⟫_ℝ = ∑ i : ι, ⟪A (f i), B (f i)⟫_ℝ := by
  classical
  rw [tensorOfEnd_eq_sum_of_basis iso f A, tensorOfEnd_eq_sum_of_basis iso f B, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  have hterm (j : ι) :
      ⟪(iso (f i)).1 ⊗ₜ[ℝ] A (f i), (iso (f j)).1 ⊗ₜ[ℝ] B (f j)⟫_ℝ =
        if i = j then ⟪A (f i), B (f j)⟫_ℝ else 0 := by
    rw [TensorProduct.inner_tmul, ← Submodule.coe_inner, iso.inner_map_map,
      orthonormal_iff_ite.1 f.orthonormal i j]
    split_ifs <;> simp
  simp [hterm]

theorem norm_sq_tensorOfEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (A : V →ₗ[ℝ] V) :
    ‖tensorOfEnd iso A‖ ^ 2 = ∑ i : ι, ‖A (f i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_tensorOfEnd_tensorOfEnd iso f A A]
  simp_rw [real_inner_self_eq_norm_sq]

theorem tensorOfEnd_injective (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Function.Injective (tensorOfEnd iso) := by
  intro A B h
  let e := fanoBasis.map iso.symm
  have h0 : ∑ i : Fin 7, ‖(A - B) (e i)‖ ^ 2 = 0 := by
    rw [← norm_sq_tensorOfEnd iso e (A - B), tensorOfEnd_sub, h, sub_self, norm_zero, sq,
      mul_zero]
  have hi (i : Fin 7) : (A - B) (e i) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖(A - B) (e j)‖).mp h0
        i (Finset.mem_univ i)))
  exact sub_eq_zero.mp (e.toBasis.ext fun i ↦ by simpa using hi i)

private theorem sum_crossEnd_tmul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) (B : V →ₗ[ℝ] V) :
    -∑ i : Fin 7, (iso (crossEnd iso u (fanoBasis.map iso.symm i))).1 ⊗ₜ[ℝ]
        B (fanoBasis.map iso.symm i) =
      tensorOfEnd iso (B ∘ₗ crossEnd iso u) := by
  let e := fanoBasis.map iso.symm
  have hterm (i : Fin 7) :
      -(iso (crossEnd iso u (e i))).1 ⊗ₜ[ℝ] B (e i) =
        ∑ k : Fin 7, (iso (e k)).1 ⊗ₜ[ℝ] (⟪e i, crossEnd iso u (e k)⟫_ℝ • B (e i)) := by
    have hexp :
        -(iso (crossEnd iso u (e i))).1 =
          ∑ k : Fin 7, ⟪e i, crossEnd iso u (e k)⟫_ℝ • (iso (e k)).1 := by
      nth_rw 1 [← e.sum_repr' (crossEnd iso u (e i))]
      simp only [map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← neg_smul, real_inner_comm (crossEnd iso u (e i)) (e k), inner_crossEnd_skew,
        neg_neg, real_inner_comm (crossEnd iso u (e k)) (e i)]
    rw [← TensorProduct.neg_tmul, hexp, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [TensorProduct.smul_tmul]
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_comm,
    tensorOfEnd_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← TensorProduct.tmul_sum, ← map_smul, ← map_sum, LinearMap.comp_apply]
  exact congrArg (fun z ↦ (iso (e k)).1 ⊗ₜ[ℝ] B z) (e.sum_repr' (crossEnd iso u (e k)))

@[simp] theorem rightMulW_tensorOfReal (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u v : V) :
    rightMulW V (iso u).1 (tensorOfReal v) = tensorOfEnd iso ((innerₛₗ ℝ u).smulRight v) := by
  rw [tensorOfReal_def, rightMulW_tmul, one_mul, tensorOfEnd_rankOne]

theorem rightMulW_tensorOfReal_tmul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u v : V) :
    rightMulW V (iso u).1 (tensorOfReal v) = (iso u).1 ⊗ₜ[ℝ] v := by
  rw [tensorOfReal_def, rightMulW_tmul, one_mul]

@[simp] theorem rightMulW_tensorOfEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) (A : V →ₗ[ℝ] V) :
    rightMulW V (iso u).1 (tensorOfEnd iso A) =
      -tensorOfReal (A u) + tensorOfEnd iso (A ∘ₗ crossEnd iso u) := by
  let e := fanoBasis.map iso.symm
  rw [tensorOfEnd_def, map_sum]
  have hmul (i : Fin 7) :
      rightMulW V (iso u).1 ((iso (e i)).1 ⊗ₜ[ℝ] A (e i)) =
        -((1 : DivisionOctonionReal) ⊗ₜ[ℝ] (⟪e i, u⟫_ℝ • A (e i))) +
          -((iso (crossEnd iso u (e i))).1 ⊗ₜ[ℝ] A (e i)) := by
    rw [rightMulW_tmul, mul_eq_neg_inner_smul_one_add_cross (iso (e i)).2 (iso u).2,
      ← Submodule.coe_inner, iso.inner_map_map, cross_swap, ← coe_imaginaryCross,
      ← iso.apply_symm_apply (imaginaryCross (iso u) (iso (e i))), ← crossEnd_apply,
      TensorProduct.add_tmul, neg_smul, TensorProduct.neg_tmul, TensorProduct.smul_tmul,
      TensorProduct.neg_tmul]
  rw [Finset.sum_congr rfl fun i _ ↦ hmul i, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin 7, -((1 : DivisionOctonionReal) ⊗ₜ[ℝ] (⟪e i, u⟫_ℝ • A (e i))) =
      -tensorOfReal (A u) := by
    rw [Finset.sum_neg_distrib]
    simp_rw [← TensorProduct.tmul_sum, ← map_smul, ← map_sum, e.sum_repr' u]; rfl
  have h2 := sum_crossEnd_tmul iso u A
  rw [← Finset.sum_neg_distrib] at h2; rw [h1, h2]

@[simp] theorem diagAction_tensorOfReal (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (v : V) :
    diagAction iso g (tensorOfReal v) = tensorOfReal (iso.symm (g.restrictImag (iso v))) := by
  rw [tensorOfReal_def, diagAction_tmul, g.map_one, tensorOfReal_def]

@[simp] theorem diagAction_tensorOfEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut)
    (A : V →ₗ[ℝ] V) :
    diagAction iso g (tensorOfEnd iso A) =
      tensorOfEnd iso
        ((g2ActionV iso g).toLinearMap ∘ₗ A ∘ₗ (g2ActionV iso g).symm.toLinearMap) := by
  let e := fanoBasis.map iso.symm
  let f := e.map (g2ActionV iso g)
  rw [tensorOfEnd_def, map_sum, tensorOfEnd_eq_sum_of_basis iso f]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf : f i = g2ActionV iso g (e i) := rfl
  simp only [diagAction_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, Function.comp_apply, hf,
    LinearIsometryEquiv.symm_apply_apply]
  congr 1
  rw [g2ActionV_apply, iso.apply_symm_apply, g.coe_restrictImag_apply]

end Embeddings

/-- Projection of $w \in W$ onto the real $V$-component. -/
def realPart (V : Type*) [AddCommGroup V] [Module ℝ V] : octW V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap ∘ₗ
    ({ toFun := fun x ↦ x.fst.re
       map_add' := fun x y ↦ by simp
       map_smul' := fun r x ↦ by simp } : DivisionOctonionReal →ₗ[ℝ] ℝ).rTensor V

@[simp] theorem realPart_tmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : DivisionOctonionReal) (v : V) :
    realPart V (x ⊗ₜ[ℝ] v) = x.fst.re • v := by rfl

section RealPart

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[simp] theorem realPart_tensorOfReal (v : V) : realPart V (tensorOfReal v) = v := by
  simp [tensorOfReal_def]

@[simp] theorem realPart_tensorOfEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    realPart V (tensorOfEnd iso A) = 0 := by
  rw [tensorOfEnd_def, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [realPart_tmul, mem_imaginary_iff_re.mp (iso _).2, zero_smul]

theorem realPart_diagAction (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (w : octW V) :
    realPart V (diagAction iso g w) = g2ActionV iso g (realPart V w) :=
  w.inductionOn (fun _ _ ↦ by simp [g.map_re]) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]

end RealPart

/-! ### The structure operator $h : W \to W$, self-adjointness, and $G_2$-equivariance -/

section StructureOperator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The octonionic structure operator $h : W \to W$ defined by
$h(x \otimes v) = \sum_{i, j} ((\hat e_i \hat e_j) x) \otimes \langle e_j, v\rangle e_i$. -/
def structureOp (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : octW V →ₗ[ℝ] octW V :=
  let e := fanoBasis.map iso.symm
  ∑ i : Fin 7, ∑ j : Fin 7,
    TensorProduct.map
      (LinearMap.mul ℝ DivisionOctonionReal ((iso (e i)).1 * (iso (e j)).1))
      ((innerₛₗ ℝ (e j)).smulRight (e i))

theorem structureOp_def (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    structureOp iso =
      ∑ i : Fin 7, ∑ j : Fin 7,
        TensorProduct.map
          (LinearMap.mul ℝ DivisionOctonionReal
            ((iso (fanoBasis.map iso.symm i)).1 * (iso (fanoBasis.map iso.symm j)).1))
          ((innerₛₗ ℝ (fanoBasis.map iso.symm j)).smulRight (fanoBasis.map iso.symm i)) := by rfl

theorem structureOp_tmul_double_sum (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (x : DivisionOctonionReal) (v : V) :
    structureOp iso (x ⊗ₜ[ℝ] v) =
      ∑ i : Fin 7, ∑ j : Fin 7,
        (((iso (fanoBasis.map iso.symm i)).1 * (iso (fanoBasis.map iso.symm j)).1) * x) ⊗ₜ[ℝ]
          (⟪fanoBasis.map iso.symm j, v⟫_ℝ • fanoBasis.map iso.symm i) := by
  rw [structureOp_def]
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.mul_apply',
    LinearMap.smulRight_apply, innerₛₗ_apply_apply]

private theorem sum_basis_mul_tmul {ι : Type*} [Fintype ι] (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (f : OrthonormalBasis ι ℝ V) (x : DivisionOctonionReal) (v : V) (i : ι) :
    ∑ j : ι, (((iso (f i)).1 * (iso (f j)).1) * x) ⊗ₜ[ℝ] (⟪f j, v⟫_ℝ • f i) =
      (((iso (f i)).1 * (iso v).1) * x) ⊗ₜ[ℝ] f i := by
  have hterm (j : ι) :
      (((iso (f i)).1 * (iso (f j)).1) * x) ⊗ₜ[ℝ] (⟪f j, v⟫_ℝ • f i) =
        (((iso (f i)).1 * (⟪f j, v⟫_ℝ • (iso (f j)).1)) * x) ⊗ₜ[ℝ] f i := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← smul_mul_assoc, ← mul_smul_comm]
  simp_rw [hterm, ← TensorProduct.sum_tmul, ← Finset.sum_mul, ← Finset.mul_sum,
    ← SetLike.val_smul, ← Submodule.coe_sum, ← map_smul, ← map_sum, f.sum_repr' v]

theorem structureOp_tmul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (x : DivisionOctonionReal) (v : V) :
    structureOp iso (x ⊗ₜ[ℝ] v) =
      ∑ i : Fin 7, (((iso (fanoBasis.map iso.symm i)).1 * (iso v).1) * x) ⊗ₜ[ℝ]
        fanoBasis.map iso.symm i := by
  rw [structureOp_tmul_double_sum]
  exact Finset.sum_congr rfl fun i _ ↦ sum_basis_mul_tmul iso (fanoBasis.map iso.symm) x v i

theorem structureOp_tmul_of_basis (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (x : DivisionOctonionReal) (v : V) :
    structureOp iso (x ⊗ₜ[ℝ] v) =
      ∑ k : ι, (((iso (f k)).1 * (iso v).1) * x) ⊗ₜ[ℝ] f k := by
  classical
  let e := fanoBasis.map iso.symm
  rw [structureOp_tmul]
  have hexp (i : Fin 7) :
      (((iso (e i)).1 * (iso v).1) * x) ⊗ₜ[ℝ] e i =
        ∑ k : ι, ∑ k' : ι, (⟪f k, e i⟫_ℝ * ⟪f k', e i⟫_ℝ) •
          ((((iso (f k')).1 * (iso v).1) * x) ⊗ₜ[ℝ] f k) := by
    have he1 : (iso (e i)).1 = ∑ k' : ι, ⟪f k', e i⟫_ℝ • (iso (f k')).1 := by
      nth_rw 1 [← f.sum_repr' (e i)]; simp
    have houter :
        (((iso (e i)).1 * (iso v).1) * x) ⊗ₜ[ℝ] e i =
          ∑ k : ι, ⟪f k, e i⟫_ℝ • ((((iso (e i)).1 * (iso v).1) * x) ⊗ₜ[ℝ] f k) := by
      nth_rw 2 [← f.sum_repr' (e i)]
      simp_rw [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    rw [houter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [he1, Finset.sum_mul, Finset.sum_mul, TensorProduct.sum_tmul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k' _ ↦ by
      rw [smul_mul_assoc, smul_mul_assoc, ← TensorProduct.smul_tmul', smul_smul]
  rw [Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hin (k' : ι) :
      ∑ i : Fin 7, (⟪f k, e i⟫_ℝ * ⟪f k', e i⟫_ℝ) •
          ((((iso (f k')).1 * (iso v).1) * x) ⊗ₜ[ℝ] f k) =
        (if k' = k then (1 : ℝ) else 0) •
          ((((iso (f k')).1 * (iso v).1) * x) ⊗ₜ[ℝ] f k) := by
    have hs : ∑ i : Fin 7, ⟪f k, e i⟫_ℝ * ⟪f k', e i⟫_ℝ = ⟪f k', f k⟫_ℝ := by
      simp_rw [mul_comm (⟪f k, e _⟫_ℝ), real_inner_comm (e _) (f k)]
      exact e.sum_inner_mul_inner (f k') (f k)
    rw [← Finset.sum_smul, hs, orthonormal_iff_ite.1 f.orthonormal]
  simp [hin]

/-- Basis independence of the structure operator $h$: the defining tensor expression is
independent of the choice of finite orthonormal basis `f` of `V`. -/
theorem structureOp_eq_sum_of_basis (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) :
    structureOp iso =
      ∑ i : ι, ∑ j : ι,
        TensorProduct.map
          (LinearMap.mul ℝ DivisionOctonionReal ((iso (f i)).1 * (iso (f j)).1))
          ((innerₛₗ ℝ (f j)).smulRight (f i)) := by
  refine ext_tmul fun x v ↦ ?_
  rw [structureOp_tmul_of_basis iso f x v]
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.mul_apply',
    LinearMap.smulRight_apply, innerₛₗ_apply_apply]
  exact (Finset.sum_congr rfl fun i _ ↦ sum_basis_mul_tmul iso f x v i).symm

theorem structureOp_tensorOfReal (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (v : V) :
    structureOp iso (tensorOfReal v) =
      -tensorOfReal v + tensorOfEnd iso (crossEnd iso v) := by
  let e := fanoBasis.map iso.symm
  nth_rw 1 [tensorOfReal_def]
  rw [structureOp_tmul]
  have hterm (i : Fin 7) :
      (((iso (e i)).1 * (iso v).1) * (1 : DivisionOctonionReal)) ⊗ₜ[ℝ] e i =
        -((1 : DivisionOctonionReal) ⊗ₜ[ℝ] (⟪e i, v⟫_ℝ • e i)) +
          -((iso (crossEnd iso v (e i))).1 ⊗ₜ[ℝ] e i) := by
    rw [mul_one, mul_eq_neg_inner_smul_one_add_cross (iso (e i)).2 (iso v).2,
      ← Submodule.coe_inner, iso.inner_map_map, cross_swap, ← coe_imaginaryCross,
      ← iso.apply_symm_apply (imaginaryCross (iso v) (iso (e i))), ← crossEnd_apply,
      TensorProduct.add_tmul, neg_smul, TensorProduct.neg_tmul, TensorProduct.smul_tmul,
      TensorProduct.neg_tmul]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
  have h1 :
      ∑ i : Fin 7, -((1 : DivisionOctonionReal) ⊗ₜ[ℝ] (⟪e i, v⟫_ℝ • e i)) = -tensorOfReal v := by
    rw [Finset.sum_neg_distrib]
    simp_rw [← TensorProduct.tmul_sum, e.sum_repr' v]; rfl
  have h2 := sum_crossEnd_tmul iso v LinearMap.id
  rw [LinearMap.id_comp, ← Finset.sum_neg_distrib] at h2
  simp only [LinearMap.id_apply] at h2
  rw [h1, h2]

/-- Slice-wise complex-structure identity $h(1 \otimes v) = -1 \otimes v - \sum_k \hat f_k \otimes
J_{f_k}(v)$. -/
theorem structureOp_tensorOfReal_eq_sum (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (v : V) :
    structureOp iso (tensorOfReal v) =
      -tensorOfReal v - ∑ k : ι, (iso (f k)).1 ⊗ₜ[ℝ] crossEnd iso (f k) v := by
  rw [structureOp_tensorOfReal, tensorOfEnd_eq_sum_of_basis iso f (crossEnd iso v),
    sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [crossEnd_swap, TensorProduct.tmul_neg]

theorem inner_structureOp_tmul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (x y : DivisionOctonionReal) (v₁ v₂ : V) :
    ⟪structureOp iso (x ⊗ₜ[ℝ] v₁), y ⊗ₜ[ℝ] v₂⟫_ℝ =
      ⟪((iso v₂).1 * (iso v₁).1) * x, y⟫_ℝ := by
  let e := fanoBasis.map iso.symm
  rw [structureOp_tmul, sum_inner]
  have hterm (i : Fin 7) :
      ⟪(((iso (e i)).1 * (iso v₁).1) * x) ⊗ₜ[ℝ] e i, y ⊗ₜ[ℝ] v₂⟫_ℝ =
        ⟪((⟪e i, v₂⟫_ℝ • (iso (e i)).1) * (iso v₁).1) * x, y⟫_ℝ := by
    rw [TensorProduct.inner_tmul, mul_comm, ← real_inner_smul_left, ← smul_mul_assoc,
      ← smul_mul_assoc]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← sum_inner]
  have hsum :
      ∑ i : Fin 7, ((⟪e i, v₂⟫_ℝ • (iso (e i)).1) * (iso v₁).1) * x =
        ((iso v₂).1 * (iso v₁).1) * x := by
    simp_rw [← Finset.sum_mul, ← SetLike.val_smul, ← Submodule.coe_sum, ← map_smul, ← map_sum,
      e.sum_repr' v₂]
  rw [hsum]

/-- Self-adjointness of $h$ with respect to the inner product on $W$. -/
theorem structureOp_isSymmetric (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    (structureOp iso).IsSymmetric := by
  intro w₁ w₂
  refine w₁.inductionOn (fun x v₁ ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, inner_add_left, h₁, h₂])
  refine w₂.inductionOn (fun y v₂ ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [inner_add_right, map_add, h₁, h₂])
  rw [inner_structureOp_tmul]
  nth_rw 2 [real_inner_comm]
  rw [inner_structureOp_tmul, inner_leftMul_adj, star_mul,
    mem_imaginary_iff_star_eq_neg.mp (iso v₁).2,
    mem_imaginary_iff_star_eq_neg.mp (iso v₂).2, neg_mul_neg, real_inner_comm]

/-- $G_2$-equivariance of $h$ on elements of $W$. -/
theorem structureOp_diagAction (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (w : octW V) :
    structureOp iso (diagAction iso g w) = diagAction iso g (structureOp iso w) :=
  w.inductionOn
    (fun x v ↦ by
      let e := fanoBasis.map iso.symm
      let f := e.map (g2ActionV iso g)
      rw [diagAction_tmul, structureOp_tmul_of_basis iso f, structureOp_tmul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hf : f i = g2ActionV iso g (e i) := rfl
      rw [hf, diagAction_tmul, g2ActionV_apply, iso.apply_symm_apply, g.coe_restrictImag_apply,
        g.map_mul, g.map_mul]
      congr 2
      rw [iso.apply_symm_apply, g.coe_restrictImag_apply])
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

/-- $G_2$-equivariance of $h$ as commutation of linear operators. -/
theorem structureOp_comm_diagAction (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) :
    structureOp iso ∘ₗ (diagAction iso g).toLinearMap =
      (diagAction iso g).toLinearMap ∘ₗ structureOp iso :=
  LinearMap.ext (structureOp_diagAction iso g)

end StructureOperator

/-! ### Left multiplication subspace $\mathcal{M}$ and its $G_2$-invariant plane
$\mathcal{M}^{G_2}_{\mathrm{sa}}$ -/

section LeftMultSpace

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

/-- The canonical map $\Phi : \mathbb{O} \otimes_{\mathbb{R}} \mathrm{End}(V) \to
\mathrm{End}_{\mathbb{R}}(W)$, $\Phi(a \otimes B) = L_a \otimes B$. -/
def leftMultPhi :
    (DivisionOctonionReal ⊗[ℝ] (V →ₗ[ℝ] V)) →ₗ[ℝ] (octW V →ₗ[ℝ] octW V) :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun B ↦ TensorProduct.map (LinearMap.mul ℝ DivisionOctonionReal a) B
          map_add' := fun _ _ ↦ ext_tmul fun _ _ ↦ by simp [TensorProduct.tmul_add]
          map_smul' := fun _ _ ↦ ext_tmul fun _ _ ↦ by simp [TensorProduct.tmul_smul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦
        ext_tmul fun _ _ ↦ by simp [TensorProduct.add_tmul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦
        ext_tmul fun _ _ ↦ by simp [TensorProduct.smul_tmul'] }

@[simp] theorem leftMultPhi_tmul (a x : DivisionOctonionReal) (B : V →ₗ[ℝ] V) (v : V) :
    leftMultPhi V (a ⊗ₜ[ℝ] B) (x ⊗ₜ[ℝ] v) = (a * x) ⊗ₜ[ℝ] B v := by rfl

private noncomputable def octBasis8 : Basis (Fin 8) ℝ DivisionOctonionReal :=
  ((EuclideanSpace.basisFun (Fin 8) ℝ).map
    DivisionOctonionReal.linearIsometryEquivTuple.symm).toBasis

private theorem leftMultPhi_eq_zero_of_apply_one_tmul {S : DivisionOctonionReal ⊗[ℝ] (V →ₗ[ℝ] V)}
    (h : ∀ v : V, leftMultPhi V S ((1 : DivisionOctonionReal) ⊗ₜ[ℝ] v) = 0) : S = 0 := by
  let extractEnd (i : Fin 8) : (DivisionOctonionReal ⊗[ℝ] (V →ₗ[ℝ] V)) →ₗ[ℝ] (V →ₗ[ℝ] V) :=
    (TensorProduct.lid ℝ (V →ₗ[ℝ] V)).toLinearMap ∘ₗ ((octBasis8.coord i).rTensor (V →ₗ[ℝ] V))
  let extractW (i : Fin 8) : octW V →ₗ[ℝ] V :=
    (TensorProduct.lid ℝ V).toLinearMap ∘ₗ ((octBasis8.coord i).rTensor V)
  have hrepr : ∀ T, T = ∑ i : Fin 8, octBasis8 i ⊗ₜ[ℝ] extractEnd i T := fun T ↦
    T.inductionOn
      (fun a B ↦ by
        simp only [extractEnd, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul, octBasis8.coord_apply]
        simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, octBasis8.sum_repr a])
      (fun _ _ h₁ h₂ ↦ by
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]; nth_rw 1 [h₁, h₂])
  have heval (T : DivisionOctonionReal ⊗[ℝ] (V →ₗ[ℝ] V)) (i : Fin 8) (v : V) :
      extractEnd i T v = extractW i (leftMultPhi V T ((1 : DivisionOctonionReal) ⊗ₜ[ℝ] v)) :=
    T.inductionOn
      (fun _ _ ↦ by simp [extractEnd, extractW, TensorProduct.lid_tmul])
      (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
  rw [hrepr S]
  exact Finset.sum_eq_zero fun i _ ↦ by
    have hi : extractEnd i S = 0 := by ext v; rw [heval S i v, h v, map_zero, LinearMap.zero_apply]
    rw [hi, TensorProduct.tmul_zero]

theorem leftMultPhi_injective : Function.Injective (leftMultPhi V) := by
  intro S₁ S₂ h
  refine sub_eq_zero.mp (leftMultPhi_eq_zero_of_apply_one_tmul V fun v ↦ ?_)
  rw [map_sub, h, sub_self, LinearMap.zero_apply]

/-- The subspace $\mathcal{M} \subset \mathrm{End}_{\mathbb{R}}(W)$ of endomorphisms of left
octonionic multiplication type. -/
def leftMultEndSpace : Submodule ℝ (octW V →ₗ[ℝ] octW V) :=
  LinearMap.range (leftMultPhi V)

theorem mem_leftMultEndSpace_iff {T : octW V →ₗ[ℝ] octW V} :
    T ∈ leftMultEndSpace V ↔ ∃ S : DivisionOctonionReal ⊗[ℝ] (V →ₗ[ℝ] V), leftMultPhi V S = T :=
  Iff.rfl

theorem id_mem_leftMultEndSpace :
    (LinearMap.id : octW V →ₗ[ℝ] octW V) ∈ leftMultEndSpace V :=
  ⟨(1 : DivisionOctonionReal) ⊗ₜ[ℝ] LinearMap.id, ext_tmul fun _ _ ↦ by simp⟩

end LeftMultSpace

section LeftMultG2Invariant

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem structureOp_mem_leftMultEndSpace (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    structureOp iso ∈ leftMultEndSpace V := by
  let e := fanoBasis.map iso.symm
  refine ⟨∑ i : Fin 7, ∑ j : Fin 7,
      ((iso (e i)).1 * (iso (e j)).1) ⊗ₜ[ℝ] ((innerₛₗ ℝ (e j)).smulRight (e i)), ?_⟩
  refine ext_tmul fun x v ↦ ?_
  simp_rw [map_sum, LinearMap.sum_apply, leftMultPhi_tmul]
  exact (structureOp_tmul_double_sum iso x v).symm

/-- The $G_2$-invariant self-adjoint subspace $\mathcal{M}^{G_2}_{\mathrm{sa}}$ of endomorphisms
of left octonionic multiplication type. -/
def leftMultG2InvariantSA (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Submodule ℝ (octW V →ₗ[ℝ] octW V) where
  carrier := {T | T ∈ leftMultEndSpace V ∧
    (∀ g : AlgAut, T ∘ₗ (diagAction iso g).toLinearMap =
      (diagAction iso g).toLinearMap ∘ₗ T) ∧ T.IsSymmetric}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ by simp, LinearMap.IsSymmetric.zero⟩
  add_mem' := fun {T₁ T₂} h₁ h₂ ↦ ⟨Submodule.add_mem _ h₁.1 h₂.1,
    fun g ↦ by simp [LinearMap.add_comp, LinearMap.comp_add, h₁.2.1 g, h₂.2.1 g],
    h₁.2.2.add h₂.2.2⟩
  smul_mem' := fun r {T} hT ↦ ⟨Submodule.smul_mem _ r hT.1,
    fun g ↦ by rw [LinearMap.smul_comp, hT.2.1 g, LinearMap.comp_smul],
    hT.2.2.smul (conj_trivial r)⟩

theorem mem_leftMultG2InvariantSA_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {T : octW V →ₗ[ℝ] octW V} :
    T ∈ leftMultG2InvariantSA iso ↔
      T ∈ leftMultEndSpace V ∧
        (∀ g : AlgAut, T ∘ₗ (diagAction iso g).toLinearMap =
          (diagAction iso g).toLinearMap ∘ₗ T) ∧ T.IsSymmetric := Iff.rfl

theorem id_mem_leftMultG2InvariantSA (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    (LinearMap.id : octW V →ₗ[ℝ] octW V) ∈ leftMultG2InvariantSA iso :=
  ⟨id_mem_leftMultEndSpace V, fun _ ↦ rfl, LinearMap.IsSymmetric.id⟩

theorem structureOp_mem_leftMultG2InvariantSA (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    structureOp iso ∈ leftMultG2InvariantSA iso :=
  ⟨structureOp_mem_leftMultEndSpace iso, structureOp_comm_diagAction iso,
    structureOp_isSymmetric iso⟩

/-- The opposite-multiplication operator $(\hat e_j \hat e_i) \hat w_j \otimes e_i$ spanning the
two-dimensional $G_2$-invariant plane together with `structureOp`. -/
def structureOpSwap (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : octW V →ₗ[ℝ] octW V :=
  let e := fanoBasis.map iso.symm
  ∑ i : Fin 7, ∑ j : Fin 7,
    TensorProduct.map
      (LinearMap.mul ℝ DivisionOctonionReal ((iso (e j)).1 * (iso (e i)).1))
      ((innerₛₗ ℝ (e j)).smulRight (e i))

theorem structureOpSwap_eq (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    structureOpSwap iso = (-2 : ℝ) • LinearMap.id - structureOp iso := by
  let e := fanoBasis.map iso.symm
  refine ext_tmul fun x v ↦ ?_
  have h1 :
      structureOpSwap iso (x ⊗ₜ[ℝ] v) + structureOp iso (x ⊗ₜ[ℝ] v) =
        (-2 : ℝ) • (x ⊗ₜ[ℝ] v) := by
    rw [structureOpSwap, structureOp_def]
    simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.mul_apply',
      LinearMap.smulRight_apply, innerₛₗ_apply_apply, ← Finset.sum_add_distrib]
    have hi (i : Fin 7) :
        ∑ j : Fin 7, ((((iso (e j)).1 * (iso (e i)).1) * x) ⊗ₜ[ℝ] (⟪e j, v⟫_ℝ • e i) +
            (((iso (e i)).1 * (iso (e j)).1) * x) ⊗ₜ[ℝ] (⟪e j, v⟫_ℝ • e i)) =
          (-2 : ℝ) • (x ⊗ₜ[ℝ] (⟪e i, v⟫_ℝ • e i)) := by
      have hterm (j : Fin 7) :
          (((iso (e j)).1 * (iso (e i)).1) * x) ⊗ₜ[ℝ] (⟪e j, v⟫_ℝ • e i) +
            (((iso (e i)).1 * (iso (e j)).1) * x) ⊗ₜ[ℝ] (⟪e j, v⟫_ℝ • e i) =
            (-(2 * ⟪e j, e i⟫_ℝ * ⟪e j, v⟫_ℝ)) • (x ⊗ₜ[ℝ] e i) := by
        rw [← TensorProduct.add_tmul, ← add_mul, add_comm ((iso (e j)).1 * _),
          mul_add_mul_swap_of_mem (iso (e i)).2 (iso (e j)).2,
          ← inner_eq_imaginaryForm_of_mem (iso (e j)).2, ← Submodule.coe_inner,
          iso.inner_map_map, real_inner_comm (e i), neg_smul, neg_mul, smul_mul_assoc, one_mul,
          TensorProduct.neg_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_smul, ← neg_smul]
      simp_rw [hterm, ← Finset.sum_smul, orthonormal_iff_ite.1 e.orthonormal]
      simp [TensorProduct.tmul_smul, ← mul_smul]
    change ∑ i : Fin 7, ∑ j : Fin 7,
        ((((iso (e j)).1 * (iso (e i)).1) * x) ⊗ₜ[ℝ] (⟪e j, v⟫_ℝ • e i) +
          (((iso (e i)).1 * (iso (e j)).1) * x) ⊗ₜ[ℝ] (⟪e j, v⟫_ℝ • e i)) = _
    rw [Finset.sum_congr rfl fun i _ ↦ hi i, ← Finset.smul_sum, ← TensorProduct.tmul_sum,
      e.sum_repr' v]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  exact eq_sub_of_add_eq h1

/-- The $2$-parameter family $h^{(a,b)}$ on $W$:
$-a\,\mathrm{id} + b\,(h + \mathrm{id}) = \frac{a+b}{2} h + \frac{a-b}{2} h_{\mathrm{swap}}$. -/
def structureOpFamily (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (a b : ℝ) : octW V →ₗ[ℝ] octW V :=
  (-a) • LinearMap.id + b • (structureOp iso + LinearMap.id)

theorem structureOpFamily_def (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (a b : ℝ) :
    structureOpFamily iso a b =
      (-a) • LinearMap.id + b • (structureOp iso + LinearMap.id) := by rfl

private theorem structureOpFamily_add (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    structureOpFamily iso (a₁ + a₂) (b₁ + b₂) =
      structureOpFamily iso a₁ b₁ + structureOpFamily iso a₂ b₂ := by
  ext w; simp [structureOpFamily_def]; module

private theorem structureOpFamily_smul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (r a b : ℝ) :
    structureOpFamily iso (r * a) (r * b) = r • structureOpFamily iso a b := by
  ext w; simp [structureOpFamily_def]; module

theorem structureOpFamily_eq_swap (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (a b : ℝ) :
    structureOpFamily iso a b =
      ((a + b) / 2) • structureOp iso + ((a - b) / 2) • structureOpSwap iso := by
  rw [structureOpFamily_def, structureOpSwap_eq]; ext w; simp; module

theorem structureOpFamily_mem_leftMultG2InvariantSA (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (a b : ℝ) :
    structureOpFamily iso a b ∈ leftMultG2InvariantSA iso :=
  (leftMultG2InvariantSA iso).add_mem
    ((leftMultG2InvariantSA iso).smul_mem _ (id_mem_leftMultG2InvariantSA iso))
    ((leftMultG2InvariantSA iso).smul_mem _
      ((leftMultG2InvariantSA iso).add_mem (structureOp_mem_leftMultG2InvariantSA iso)
        (id_mem_leftMultG2InvariantSA iso)))

theorem structureOpFamily_tensorOfReal (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (a b : ℝ) (v : V) :
    structureOpFamily iso a b (tensorOfReal v) =
      (-a) • tensorOfReal v + b • tensorOfEnd iso (crossEnd iso v) := by
  simp only [structureOpFamily_def, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, structureOp_tensorOfReal, smul_add, smul_neg]; abel

private theorem exists_unit_smul {x : imaginary ℝ} (hx : x ≠ 0) :
    ∃ u : imaginary ℝ, ‖u‖ = 1 ∧ x = ‖x‖ • u :=
  ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx, (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x).symm⟩

private theorem linearMap_eq_smul_id_of_comm_algAut {A : imaginary ℝ →ₗ[ℝ] imaginary ℝ}
    (hA : ∀ g : AlgAut, ∀ u : imaginary ℝ, A (g.restrictImag u) = g.restrictImag (A u)) :
    ∃ c : ℝ, A = c • LinearMap.id := by
  let u₀ := fanoBasis 0
  have hu₀ : ‖u₀‖ = 1 := fanoBasis.orthonormal.1 0
  let c : ℝ := ⟪A u₀, u₀⟫_ℝ
  have hunit (u : imaginary ℝ) (hu : ‖u‖ = 1) : A u = c • u := by
    have horth (w : imaginary ℝ) (hwu : ⟪u, w⟫_ℝ = 0) : ⟪A u, w⟫_ℝ = 0 := by
      obtain ⟨γ, hγu, hγw⟩ := exists_algAut_fix_neg_of_inner_zero hu hwu
      have hneg : ⟪A u, w⟫_ℝ = -⟪A u, w⟫_ℝ := by
        calc ⟪A u, w⟫_ℝ = ⟪γ.restrictImag (A u), γ.restrictImag w⟫_ℝ :=
              (LinearIsometryEquiv.inner_map_map γ.restrictImag (A u) w).symm
          _ = ⟪A (γ.restrictImag u), γ.restrictImag w⟫_ℝ := by rw [hA]
          _ = -⟪A u, w⟫_ℝ := by rw [hγu, hγw, inner_neg_right]
      linarith
    let r : imaginary ℝ := A u - ⟪A u, u⟫_ℝ • u
    have hur : ⟪u, r⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right u u ⟪A u, u⟫_ℝ, real_inner_self_eq_norm_sq, hu,
        one_pow, mul_one, real_inner_comm (A u) u, sub_self]
    have hrr : ⟪r, r⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left u r ⟪A u, u⟫_ℝ, horth r hur, hur, mul_zero,
        sub_zero]
    obtain ⟨γ, hγ⟩ := AlgAut.exists_map_eq_of_norm_eq (by rw [hu₀, hu] : ‖u₀‖ = ‖u‖)
    have hcoeff : ⟪A u, u⟫_ℝ = c := by
      calc ⟪A u, u⟫_ℝ = ⟪A (γ.restrictImag u₀), γ.restrictImag u₀⟫_ℝ := by rw [hγ]
        _ = ⟪γ.restrictImag (A u₀), γ.restrictImag u₀⟫_ℝ := by rw [hA]
        _ = ⟪A u₀, u₀⟫_ℝ := LinearIsometryEquiv.inner_map_map γ.restrictImag (A u₀) u₀
    rw [sub_eq_zero.mp (inner_self_eq_zero.mp hrr), hcoeff]
  refine ⟨c, LinearMap.ext fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨u, hu, hx_eq⟩ := exists_unit_smul hx
    rw [hx_eq, map_smul, hunit u hu, smul_comm, LinearMap.smul_apply, LinearMap.id_apply]

private theorem imag_inner_smul_left (r : ℝ) (x y : imaginary ℝ) :
    ⟪r • x, y⟫_ℝ = r * ⟪x, y⟫_ℝ := real_inner_smul_left x y r

private theorem imag_inner_smul_right (r : ℝ) (x y : imaginary ℝ) :
    ⟪x, r • y⟫_ℝ = r * ⟪x, y⟫_ℝ := real_inner_smul_right x y r

private theorem imag_inner_self_of_norm_one {u : imaginary ℝ} (hu : ‖u‖ = 1) :
    ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]

private theorem trilinear_eq_smul_associative_of_algAut
    {F : imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] ℝ}
    (hF : ∀ g : AlgAut, ∀ x y z : imaginary ℝ,
      F (g.restrictImag x) (g.restrictImag y) (g.restrictImag z) = F x y z) :
    ∃ b : ℝ, ∀ x y z : imaginary ℝ, F x y z = b * associativeForm x.1 y.1 z.1 := by
  have hdiag_unit (u w : imaginary ℝ) (hu : ‖u‖ = 1) (hwu : ⟪u, w⟫_ℝ = 0) :
      F u u u = 0 ∧ F u u w = 0 ∧ F u w u = 0 ∧ F w u u = 0 := by
    obtain ⟨γ₀, hγ₀⟩ := exists_algAut_neg u
    obtain ⟨γ, hγu, hγw⟩ := exists_algAut_fix_neg_of_inner_zero hu hwu
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hF γ₀ u u u; simp only [hγ₀, map_neg, LinearMap.neg_apply, neg_neg] at h; linarith
    · have h := hF γ u u w; simp only [hγu, hγw, map_neg] at h; linarith
    · have h := hF γ u w u; simp only [hγu, hγw, map_neg, LinearMap.neg_apply] at h; linarith
    · have h := hF γ w u u; simp only [hγu, hγw, map_neg, LinearMap.neg_apply] at h; linarith
  have hrep (x z : imaginary ℝ) : F x x z = 0 ∧ F x z x = 0 ∧ F z x x = 0 := by
    by_cases hx : x = 0
    · subst hx; simp
    · obtain ⟨u, hu, hx_eq⟩ := exists_unit_smul hx
      have huz₁ : ⟪u, z - ⟪u, z⟫_ℝ • u⟫_ℝ = 0 := by
        rw [inner_sub_right, imag_inner_smul_right, imag_inner_self_of_norm_one hu,
          mul_one, sub_self]
      have hz_eq : z = ⟪u, z⟫_ℝ • u + (z - ⟪u, z⟫_ℝ • u) := by abel
      obtain ⟨h0, h1, h2, h3⟩ := hdiag_unit u (z - ⟪u, z⟫_ℝ • u) hu huz₁
      rw [hx_eq, hz_eq]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h0, h1, h2, h3, mul_zero, add_zero, and_self]
  have horth_pair {u v : imaginary ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
      (z : imaginary ℝ) : F u v z = ⟪imaginaryCross u v, z⟫_ℝ * F u v (imaginaryCross u v) := by
    let c := imaginaryCross u v
    have hc : ‖c‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_imaginaryCross_sq, hu, hv, huv]
      ring
    have hcu : ⟪c, u⟫_ℝ = 0 := inner_imaginaryCross_self_left u v
    have hcv : ⟪c, v⟫_ℝ = 0 := inner_imaginaryCross_self_right u v
    let z₁ := z - ⟪u, z⟫_ℝ • u - ⟪v, z⟫_ℝ • v - ⟪c, z⟫_ℝ • c
    have hz₁_orth : z₁ ∈ (quatSubalgebraImag u v)ᗮ := by
      rw [mem_orthogonal_quatSubalgebraImag_iff]
      simp only [z₁, inner_sub_left, imag_inner_smul_left]
      refine ⟨?_, ?_, ?_⟩
      · rw [imag_inner_self_of_norm_one hu, real_inner_comm u v, huv, hcu,
          real_inner_comm z u]; ring
      · rw [imag_inner_self_of_norm_one hv, huv, hcv, real_inner_comm z v]; ring
      · have hcc : c = imaginaryCross u v := rfl
        rw [← hcc, imag_inner_self_of_norm_one hc, real_inner_comm c u, hcu,
          real_inner_comm c v, hcv, real_inner_comm z c]; ring
    have hz₁ : F u v z₁ = 0 := by
      by_cases hz : z₁ = 0
      · rw [hz, map_zero]
      · obtain ⟨ℓ, hℓ, hz₁_eq⟩ := exists_unit_smul hz
        have hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ := by
          have : ℓ = ‖z₁‖⁻¹ • z₁ := (eq_inv_smul_iff₀ (norm_ne_zero_iff.mpr hz)).mpr hz₁_eq.symm
          rw [this]; exact (quatSubalgebraImag u v)ᗮ.smul_mem _ hz₁_orth
        obtain ⟨γ, hγu, hγv, hγℓ⟩ := exists_algAut_fix_pair_neg_perp hu hv huv hℓ hℓ_orth
        have hFℓ : F u v ℓ = 0 := by
          have h := hF γ u v ℓ; rw [hγu, hγv, hγℓ, map_neg] at h; linarith
        rw [hz₁_eq, map_smul, hFℓ, smul_zero]
    have hz_eq : z = ⟪u, z⟫_ℝ • u + ⟪v, z⟫_ℝ • v + ⟪c, z⟫_ℝ • c + z₁ := by dsimp [z₁]; abel
    conv_lhs => rw [hz_eq]
    simp only [map_add, map_smul, (hrep u v).2.1, (hrep v u).2.2, hz₁, smul_eq_mul, mul_zero,
      zero_add, add_zero]; rfl
  let u₀ := fanoBasis 0; let v₀ := fanoBasis 1
  have hu₀ : ‖u₀‖ = 1 := fanoBasis.orthonormal.1 0
  have hv₀ : ‖v₀‖ = 1 := fanoBasis.orthonormal.1 1
  have hu₀v₀ : ⟪u₀, v₀⟫_ℝ = 0 := by rw [orthonormal_iff_ite.1 fanoBasis.orthonormal]; simp
  let b : ℝ := F u₀ v₀ (imaginaryCross u₀ v₀)
  have horth_b {u v : imaginary ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
      (z : imaginary ℝ) : F u v z = b * associativeForm u.1 v.1 z.1 := by
    obtain ⟨ℓ, hℓ, hℓ_orth⟩ := exists_cayleyTriple_of_orthonormal' hu hv huv
    obtain ⟨ℓ₀, hℓ₀, hℓ₀_orth⟩ := exists_cayleyTriple_of_orthonormal' hu₀ hv₀ hu₀v₀
    obtain ⟨γ, hγu, hγv, _⟩ :=
      AlgAut.exists_map_cayleyTriple hu₀ hv₀ hu₀v₀ hℓ₀ hℓ₀_orth hu hv huv hℓ hℓ_orth
    have hconst : F u v (imaginaryCross u v) = b := by
      have h := hF γ u₀ v₀ (imaginaryCross u₀ v₀)
      rw [hγu, hγv, γ.map_imaginaryCross, hγu, hγv] at h; exact h
    rw [horth_pair hu hv huv z, hconst, mul_comm _ b, Submodule.coe_inner, coe_imaginaryCross,
      inner_eq_imaginaryForm_of_mem z.2, ← associativeForm_apply]
  refine ⟨b, fun x y z ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨u, hu, hx_eq⟩ := exists_unit_smul hx
    let y₁ := y - ⟪u, y⟫_ℝ • u
    have huy₁ : ⟪u, y₁⟫_ℝ = 0 := by
      simp only [y₁, inner_sub_right, imag_inner_smul_right, imag_inner_self_of_norm_one hu,
        mul_one, sub_self]
    by_cases hy₁ : y₁ = 0
    · have hy_eq : y = ⟪u, y⟫_ℝ • u := sub_eq_zero.mp hy₁
      rw [hx_eq, hy_eq, SetLike.val_smul, SetLike.val_smul]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, (hrep u z).1,
        associativeForm_self_left, mul_zero]
    · obtain ⟨v, hv, hy₁_eq⟩ := exists_unit_smul hy₁
      have huv : ⟪u, v⟫_ℝ = 0 := by
        have h : ⟪u, ‖y₁‖ • v⟫_ℝ = 0 := hy₁_eq ▸ huy₁
        rw [imag_inner_smul_right] at h
        exact (mul_eq_zero.mp h).resolve_left (norm_ne_zero_iff.mpr hy₁)
      have hy_eq : y = ⟪u, y⟫_ℝ • u + ‖y₁‖ • v := by rw [← hy₁_eq]; dsimp [y₁]; abel
      rw [hx_eq, hy_eq, SetLike.val_smul, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        (hrep u z).1, associativeForm_self_left, mul_zero, zero_add, horth_b hu hv huv z]; ring

private theorem inner_tensorOfReal_eq_inner_realPart (u : V) (w : octW V) :
    ⟪tensorOfReal u, w⟫_ℝ = ⟪u, realPart V w⟫_ℝ :=
  w.inductionOn
    (fun x v ↦ by
      have hx : x = x.fst.re • (1 : DivisionOctonionReal) + (octImagPart x).1 := by simp
      nth_rw 1 [hx]
      rw [TensorProduct.add_tmul, inner_add_right, TensorProduct.smul_tmul, tensorOfReal_def,
        TensorProduct.inner_tmul, TensorProduct.inner_tmul, real_inner_smul_right,
        inner_one_one_oct, one_inner_of_mem_imaginary (octImagPart x).2, zero_mul, add_zero,
        realPart_tmul, real_inner_smul_right, one_mul])
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, inner_add_right, h₁, h₂])

private theorem inner_imag_tmul_tensorOfReal (u v : V) (z : imaginary ℝ) :
    ⟪z.1 ⊗ₜ[ℝ] u, tensorOfReal v⟫_ℝ = 0 := by
  rw [tensorOfReal_def, TensorProduct.inner_tmul, inner_one_of_mem_imaginary z.2, zero_mul]

private theorem inner_imag_tmul_tensorOfEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (u v : V) (z : imaginary ℝ) :
    ⟪z.1 ⊗ₜ[ℝ] u, tensorOfEnd iso (crossEnd iso v)⟫_ℝ =
      associativeForm (iso u).1 (iso v).1 z.1 := by
  let e := fanoBasis.map iso.symm
  rw [tensorOfEnd_def, inner_sum]
  simp_rw [TensorProduct.inner_tmul, ← real_inner_smul_right, ← inner_sum]
  have hsum : ∑ i : Fin 7, ⟪z.1, (iso (e i)).1⟫_ℝ • crossEnd iso v (e i) =
      crossEnd iso v (iso.symm z) := by
    have hcoeff (i : Fin 7) : ⟪z.1, (iso (e i)).1⟫_ℝ = ⟪e i, iso.symm z⟫_ℝ := by
      rw [← Submodule.coe_inner, ← iso.symm.inner_map_map, iso.symm_apply_apply, real_inner_comm]
    simp_rw [hcoeff, ← map_smul, ← map_sum, e.sum_repr' (iso.symm z)]
  rw [hsum, crossEnd_apply, ← iso.inner_map_map, iso.apply_symm_apply, iso.apply_symm_apply,
    inner_eq_imaginaryForm, coe_imaginaryCross, imaginaryForm_comm (iso u).1,
    ← associativeForm_apply, associativeForm_rotate]

private theorem exists_eq_structureOpFamily_of_comm (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    {T : octW V →ₗ[ℝ] octW V} (hM : T ∈ leftMultEndSpace V)
    (hG : ∀ g : AlgAut, T ∘ₗ (diagAction iso g).toLinearMap =
      (diagAction iso g).toLinearMap ∘ₗ T) : ∃ a b : ℝ, T = structureOpFamily iso a b := by
  have hcomm_apply (g : AlgAut) (w : octW V) : T (diagAction iso g w) = diagAction iso g (T w) :=
    DFunLike.congr_fun (hG g) w
  let A₀ : imaginary ℝ →ₗ[ℝ] imaginary ℝ :=
    iso.toLinearMap ∘ₗ realPart V ∘ₗ T ∘ₗ tensorOfRealLM V ∘ₗ iso.symm.toLinearMap
  have hA₀ : ∀ g : AlgAut, ∀ u : imaginary ℝ, A₀ (g.restrictImag u) = g.restrictImag (A₀ u) := by
    intro g u
    have harg : tensorOfReal (iso.symm (g.restrictImag u)) =
        diagAction iso g (tensorOfReal (iso.symm u)) := by simp
    simp only [A₀, LinearMap.coe_comp, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_coe, Function.comp_apply, tensorOfRealLM_apply, harg, hcomm_apply,
      realPart_diagAction, g2ActionV_apply, iso.apply_symm_apply]
  obtain ⟨a', ha'⟩ := linearMap_eq_smul_id_of_comm_algAut hA₀
  let a : ℝ := -a'
  have hreal (v : V) : realPart V (T (tensorOfReal v)) = (-a) • v := by
    simpa [A₀, a] using congrArg (fun x : imaginary ℝ ↦ iso.symm x)
      (LinearMap.congr_fun ha' (iso v))
  let F : imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun x y ↦
        { toFun := fun z ↦ ⟪z.1 ⊗ₜ[ℝ] iso.symm x, T (tensorOfReal (iso.symm y))⟫_ℝ
          map_add' := fun _ _ ↦ by simp [TensorProduct.add_tmul, inner_add_left]
          map_smul' := fun r z ↦ by
            rw [SetLike.val_smul, ← TensorProduct.smul_tmul', oct_inner_smul_left]; simp })
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [TensorProduct.tmul_add, inner_add_left])
      (fun r _ _ ↦ LinearMap.ext fun _ ↦ by simp [TensorProduct.tmul_smul, oct_inner_smul_left])
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [inner_add_right])
      (fun r _ _ ↦ LinearMap.ext fun _ ↦ by simp [oct_inner_smul_right])
  have hF : ∀ g : AlgAut, ∀ x y z : imaginary ℝ,
      F (g.restrictImag x) (g.restrictImag y) (g.restrictImag z) = F x y z := fun g x y z ↦ by
    change ⟪(g.restrictImag z).1 ⊗ₜ[ℝ] iso.symm (g.restrictImag x),
        T (tensorOfReal (iso.symm (g.restrictImag y)))⟫_ℝ =
      ⟪z.1 ⊗ₜ[ℝ] iso.symm x, T (tensorOfReal (iso.symm y))⟫_ℝ
    have hlhs : (g.restrictImag z).1 ⊗ₜ[ℝ] iso.symm (g.restrictImag x) =
        diagAction iso g (z.1 ⊗ₜ[ℝ] iso.symm x) := by simp
    have hrhs : tensorOfReal (iso.symm (g.restrictImag y)) =
        diagAction iso g (tensorOfReal (iso.symm y)) := by simp
    rw [hlhs, hrhs, hcomm_apply, LinearIsometryEquiv.inner_map_map]
  obtain ⟨b, hb⟩ := trilinear_eq_smul_associative_of_algAut hF
  have h_on_real (v : V) : T (tensorOfReal v) = structureOpFamily iso a b (tensorOfReal v) := by
    rw [TensorProduct.ext_iff_inner_left]; intro x u
    have hsplit (w : octW V) :
        ⟪x ⊗ₜ[ℝ] u, w⟫_ℝ = x.fst.re * ⟪(1 : DivisionOctonionReal) ⊗ₜ[ℝ] u, w⟫_ℝ +
          ⟪(octImagPart x).1 ⊗ₜ[ℝ] u, w⟫_ℝ := by
      have hx : x = x.fst.re • (1 : DivisionOctonionReal) + (octImagPart x).1 := by simp
      conv_lhs => rw [hx]
      rw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', inner_add_left, oct_inner_smul_left]
    have h1 : ⟪(1 : DivisionOctonionReal) ⊗ₜ[ℝ] u, T (tensorOfReal v)⟫_ℝ =
        ⟪(1 : DivisionOctonionReal) ⊗ₜ[ℝ] u, structureOpFamily iso a b (tensorOfReal v)⟫_ℝ := by
      change ⟪tensorOfReal u, T (tensorOfReal v)⟫_ℝ =
        ⟪tensorOfReal u, structureOpFamily iso a b (tensorOfReal v)⟫_ℝ
      rw [inner_tensorOfReal_eq_inner_realPart, inner_tensorOfReal_eq_inner_realPart, hreal v,
        structureOpFamily_tensorOfReal, map_add, map_smul, map_smul, realPart_tensorOfReal,
        realPart_tensorOfEnd, smul_zero, add_zero]
    have h2 : ⟪(octImagPart x).1 ⊗ₜ[ℝ] u, T (tensorOfReal v)⟫_ℝ =
        ⟪(octImagPart x).1 ⊗ₜ[ℝ] u, structureOpFamily iso a b (tensorOfReal v)⟫_ℝ := by
      have hFval : ⟪(octImagPart x).1 ⊗ₜ[ℝ] u, T (tensorOfReal v)⟫_ℝ =
          F (iso u) (iso v) (octImagPart x) := by simp [F]
      rw [hFval, hb, structureOpFamily_tensorOfReal, inner_add_right, oct_inner_smul_right,
        oct_inner_smul_right, inner_imag_tmul_tensorOfReal, mul_zero, zero_add,
        inner_imag_tmul_tensorOfEnd]
    rw [hsplit, hsplit, h1, h2]
  have hmem := (mem_leftMultG2InvariantSA_iff iso).mp
    (structureOpFamily_mem_leftMultG2InvariantSA iso a b)
  have hdiff : T - structureOpFamily iso a b ∈ leftMultEndSpace V :=
    (leftMultEndSpace V).sub_mem hM hmem.1
  obtain ⟨S, hS⟩ := (mem_leftMultEndSpace_iff V).mp hdiff
  have hS0 : S = 0 := leftMultPhi_eq_zero_of_apply_one_tmul V fun v ↦ by
    rw [← tensorOfReal_def, hS, LinearMap.sub_apply, sub_eq_zero.mpr (h_on_real v)]
  exact ⟨a, b, sub_eq_zero.mp (by rw [← hS, hS0, map_zero])⟩

theorem leftMultG2InvariantSA_eq_span (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    leftMultG2InvariantSA iso = Submodule.span ℝ {LinearMap.id, structureOp iso} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun T hT ↦ ?_)
  · intro T hT
    obtain ⟨a, b, rfl⟩ := exists_eq_structureOpFamily_of_comm iso hT.1 hT.2.1
    rw [structureOpFamily_def]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))))
  · rcases hT with rfl | rfl
    · exact id_mem_leftMultG2InvariantSA iso
    · exact structureOp_mem_leftMultG2InvariantSA iso

theorem structureOpFamily_injective (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Function.Injective (fun p : ℝ × ℝ ↦ structureOpFamily iso p.1 p.2) := by
  intro p q h; dsimp only at h
  have h0 : structureOpFamily iso (p.1 - q.1) (p.2 - q.2) = 0 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, structureOpFamily_add]
    have hneg : structureOpFamily iso (-q.1) (-q.2) = -structureOpFamily iso q.1 q.2 := by
      ext w; simp [structureOpFamily_def]; module
    rw [hneg, h]; exact add_neg_cancel _
  let e := fanoBasis.map iso.symm
  have hev := LinearMap.congr_fun h0 (tensorOfReal (e 0))
  rw [structureOpFamily_tensorOfReal, LinearMap.zero_apply] at hev
  have ha : p.1 - q.1 = 0 := by
    have hre := congrArg (realPart V) hev
    simp only [map_add, map_smul, realPart_tensorOfReal, realPart_tensorOfEnd, smul_zero,
      add_zero, map_zero] at hre
    have hin := congrArg (fun v ↦ ⟪v, e 0⟫_ℝ) hre
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 0, one_pow, mul_one,
      inner_zero_left] at hin
    linarith
  have hb : p.2 - q.2 = 0 := by
    rw [ha, neg_zero, zero_smul, zero_add] at hev
    refine (smul_eq_zero.mp hev).resolve_right fun hcz ↦ ?_
    have hcross : crossEnd iso (e 0) (e 1) = 0 :=
      LinearMap.congr_fun (tensorOfEnd_injective iso (hcz.trans (tensorOfEnd_zero iso).symm)) (e 1)
    have hnorm : ‖crossEnd iso (e 0) (e 1)‖ ^ 2 = 1 := by
      rw [crossEnd_apply, LinearIsometryEquiv.norm_map, norm_imaginaryCross_sq, iso.norm_map,
        iso.norm_map, iso.inner_map_map, e.orthonormal.1 0, e.orthonormal.1 1,
        orthonormal_iff_ite.1 e.orthonormal 0 1]; norm_num
    rw [hcross, norm_zero, zero_pow two_ne_zero] at hnorm; norm_num at hnorm
  ext <;> linarith

private def structureOpFamilyElem (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (a b : ℝ) :
    leftMultG2InvariantSA iso :=
  ⟨structureOpFamily iso a b, structureOpFamily_mem_leftMultG2InvariantSA iso a b⟩

private def leftMultG2InvariantSALM (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    (ℝ × ℝ) →ₗ[ℝ] leftMultG2InvariantSA iso where
  toFun p := structureOpFamilyElem iso p.1 p.2
  map_add' p q := Subtype.ext (structureOpFamily_add iso p.1 p.2 q.1 q.2)
  map_smul' r p := Subtype.ext (structureOpFamily_smul iso r p.1 p.2)

/-- Explicit linear equivalence $\mathbb{R} \times \mathbb{R} \simeq
\mathcal{M}^{G_2}_{\mathrm{sa}}$ mapping `(a, b)` to $h^{(a,b)}$. -/
def leftMultG2InvariantSAEquiv (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    (ℝ × ℝ) ≃ₗ[ℝ] leftMultG2InvariantSA iso :=
  LinearEquiv.ofBijective (leftMultG2InvariantSALM iso)
    ⟨fun p q h ↦ structureOpFamily_injective iso (congrArg Subtype.val h),
     fun ⟨T, hT⟩ ↦ by
       obtain ⟨a, b, rfl⟩ := exists_eq_structureOpFamily_of_comm iso hT.1 hT.2.1
       exact ⟨(a, b), rfl⟩⟩

/-- The $G_2$-invariant self-adjoint subspace $\mathcal{M}^{G_2}_{\mathrm{sa}}$ of endomorphisms
of left octonionic multiplication type is two-dimensional. -/
theorem finrank_leftMultG2InvariantSA (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (leftMultG2InvariantSA iso) = 2 := by
  rw [← (leftMultG2InvariantSAEquiv iso).finrank_eq, Module.finrank_prod, Module.finrank_self]

end LeftMultG2Invariant

end Papers.arxiv_2606_08299

end
