module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.SymmetricPower.Polarization
public import Papers.arxiv_2605_06854.MultiIndices

/-!
# Symmetric Tensors, Symmetrization Projection, Rank-One Expansion, and Symmetric Squares

Symmetric tensor spaces, normalized symmetrization, symmetric products, monomial and
multinomial-scaled bases, rank-one symmetric tensor expansion, symmetric-square matrix isomorphism,
and modular subspace intersection of Kang and Yang (`arXiv:2605.06854v1`, Sections 3 and 4) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06854».SymmTensor`, `Papers.«arxiv-2605.06854».symmProj`,
  `Papers.«arxiv-2605.06854».symmPowerEquivSymmTensor`, `Papers.«arxiv-2605.06854».symmProd`,
  `Papers.«arxiv-2605.06854».pureSymmTensor`, `Papers.«arxiv-2605.06854».symmSquareProd`,
  `Papers.«arxiv-2605.06854».symmMul`, `Papers.«arxiv-2605.06854».symmTupleProd`: symmetric tensor
  space $\mathcal{S}^d(\mathcal{V})$, symmetrization projection, and symmetric products.
- `Papers.«arxiv-2605.06854».symmBasisOfBasis`, `Papers.«arxiv-2605.06854».symmScaledBasisOfBasis`,
  `Papers.«arxiv-2605.06854».symmScaledStdBasis`, `Papers.«arxiv-2605.06854».finrank_symmTensor`,
  `Papers.«arxiv-2605.06854».pureSymmTensor_eq_sum_basis`,
  `Papers.«arxiv-2605.06854».pureSymmTensor_eq_sum_multinomial`: monomial and multinomial-scaled
  bases, exact dimension formula, and multinomial pure-tensor expansion.
- `Papers.«arxiv-2605.06854».symmSquareIso`, `Papers.«arxiv-2605.06854».existsUnique_symmSquareIso`,
  `Papers.«arxiv-2605.06854».existsUnique_symmSquareIso_fin`,
  `Papers.«arxiv-2605.06854».sup_inf_eq_right_of_disjoint`: unique symmetric-square matrix
  isomorphism and modular subspace intersection identity.

## Source correspondence

- `sections/preliminary.tex` (`\label{sec:pre}`,
  `\eqref{eq:pre:sym-proj}`).
- `sections/simplex.tex` (`\label{lem:sim:iso-sym-square}`,
  `\eqref{eq:sim:iso-sym-square}`, `\label{lem:sim:expansion-rank1-symtensor}`,
  `\eqref{eq:sim:expansion-rank1-symtensor}`, `\label{lem:sim:intersection-subspaces}`).
-/

@[expose] public section

namespace Papers.arxiv_2605_06854

open MvPolynomial
open scoped TensorProduct

/-! ### Symmetric tensor subspace, symmetrization projection, and coinvariant equivalence -/

section SymmProjAndEquiv

/-- Subspace $\mathcal{S}^d(\mathcal{V}) \subseteq \mathcal{V}^{\otimes d}$ of order-`d` symmetric
tensors over $\mathbb{R}$. -/
abbrev SymmTensor (V : Type*) [AddCommGroup V] [Module ℝ V] (d : ℕ) : Submodule ℝ (⨂[ℝ]^d V) :=
  TensorPower.symmetricTensors ℝ V d

private lemma factorial_ne_zero_real (d : ℕ) : (d.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Normalized permutation-average of any order-`d` tensor is symmetric. -/
theorem sum_reindex_mem_symmTensor (d : ℕ) (t : ⨂[ℝ]^d V) :
    (((d.factorial : ℝ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin d), (PiTensorProduct.reindex ℝ (fun _ ↦ V) σ).toLinearMap) t) ∈
      SymmTensor V d := by
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_coe]
  refine Submodule.smul_mem _ _ (TensorPower.mem_symmetricTensors.mpr fun τ ↦ ?_)
  rw [map_sum]
  refine Fintype.sum_bijective (τ * ·) (Group.mulLeft_bijective τ) _ _ fun σ ↦ ?_
  change ((PiTensorProduct.reindex ℝ (fun _ ↦ V) τ).toLinearMap ∘ₗ
      (PiTensorProduct.reindex ℝ (fun _ ↦ V) σ).toLinearMap) t =
    (PiTensorProduct.reindex ℝ (fun _ ↦ V) (τ * σ)).toLinearMap t
  congr 1; exact PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ by simp [Equiv.Perm.mul_def])

variable (V) in
/-- Normalized symmetrization projection
$\mathrm{Sym}_d(t) = \frac{1}{d!} \sum_{\sigma \in \mathfrak{S}_d} \sigma \cdot t$. -/
noncomputable def symmProj (d : ℕ) : (⨂[ℝ]^d V) →ₗ[ℝ] SymmTensor V d :=
  LinearMap.codRestrict (SymmTensor V d)
    ((d.factorial : ℝ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin d), (PiTensorProduct.reindex ℝ (fun _ ↦ V) σ).toLinearMap)
    (sum_reindex_mem_symmTensor d)

variable (V) in
/-- Definitional formula for `symmProj`. -/
theorem symmProj_def (d : ℕ) :
    symmProj V d = LinearMap.codRestrict (SymmTensor V d)
      ((d.factorial : ℝ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin d), (PiTensorProduct.reindex ℝ (fun _ ↦ V) σ).toLinearMap)
      (sum_reindex_mem_symmTensor d) := rfl

@[simp, grind =] theorem coe_symmProj_apply {d : ℕ} (t : ⨂[ℝ]^d V) :
    (symmProj V d t : ⨂[ℝ]^d V) =
      (d.factorial : ℝ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin d), PiTensorProduct.reindex ℝ (fun _ ↦ V) σ t := by simp [symmProj]

/-- Evaluating `symmProj V d` on a pure tensor averages all factor permutations. -/
theorem coe_symmProj_tprod {d : ℕ} (v : Fin d → V) :
    (symmProj V d (⨂ₜ[ℝ] i, v i) : ⨂[ℝ]^d V) =
      (d.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin d), ⨂ₜ[ℝ] i, v (σ i) := by
  rw [coe_symmProj_apply]; congr 1
  exact Fintype.sum_bijective Equiv.symm Equiv.symm_bijective _ _ fun σ ↦ by simp

@[simp, grind =] theorem symmProj_coe {d : ℕ} (x : SymmTensor V d) :
    symmProj V d (x : ⨂[ℝ]^d V) = x := by
  apply Subtype.ext; rw [coe_symmProj_apply]
  simp only [TensorPower.mem_symmetricTensors.mp x.2, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (factorial_ne_zero_real d), one_smul]

variable (V) in
/-- `symmProj V d` is surjective onto `SymmTensor V d`. -/
theorem symmProj_surjective (d : ℕ) : Function.Surjective (symmProj V d) :=
  fun x ↦ ⟨(x : ⨂[ℝ]^d V), symmProj_coe x⟩

variable (V) in
/-- Normalized linear isomorphism $\mathrm{Sym}_{\mathbb{R}}^d(\mathcal{V}) \simeq
\mathcal{S}^d(\mathcal{V})$ scaling `SymmetricPower.toSymmetricTensors` by $(d!)^{-1}$. -/
noncomputable def symmPowerEquivSymmTensor (d : ℕ) : Sym[ℝ]^d V ≃ₗ[ℝ] SymmTensor V d :=
  LinearEquiv.ofLinearMap ((d.factorial : ℝ)⁻¹ • SymmetricPower.toSymmetricTensors ℝ V d)
    (SymmetricPower.mkSymmetricTensors ℝ V d)
    (by rw [LinearMap.smul_comp, SymmetricPower.toSymmetricTensors_comp_mkSymmetricTensors,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (factorial_ne_zero_real d),
          one_smul])
    (by rw [LinearMap.comp_smul, SymmetricPower.mkSymmetricTensors_comp_toSymmetricTensors,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (factorial_ne_zero_real d),
          one_smul])

variable (V) in
/-- Definitional formula for `symmPowerEquivSymmTensor`. -/
theorem symmPowerEquivSymmTensor_def (d : ℕ) :
    (symmPowerEquivSymmTensor V d).toLinearMap =
      (d.factorial : ℝ)⁻¹ • SymmetricPower.toSymmetricTensors ℝ V d := rfl

/-- Forward application formula for `symmPowerEquivSymmTensor`. -/
theorem symmPowerEquivSymmTensor_apply {d : ℕ} (x : Sym[ℝ]^d V) :
    symmPowerEquivSymmTensor V d x =
      (d.factorial : ℝ)⁻¹ • SymmetricPower.toSymmetricTensors ℝ V d x := rfl

/-- `symmProj V d` factors through `SymmetricPower.mk` and `symmPowerEquivSymmTensor V d`. -/
theorem symmPowerEquivSymmTensor_mk {d : ℕ} (t : ⨂[ℝ]^d V) :
    symmPowerEquivSymmTensor V d (SymmetricPower.mk ℝ (Fin d) V t) = symmProj V d t := by
  refine PiTensorProduct.induction_on' t (fun r v ↦ ?_)
    (fun x y hx hy ↦ by rw [map_add, map_add, map_add, hx, hy])
  rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, map_smul, map_smul]; congr 1
  apply Subtype.ext
  have hmk : SymmetricPower.mk ℝ (Fin d) V (⨂ₜ[ℝ] i, v i) = ⨂ₛ[ℝ] i, v i := rfl
  rw [hmk, symmPowerEquivSymmTensor_apply, Submodule.coe_smul_of_tower,
    SymmetricPower.toSymmetricTensors_tprod, coe_symmProj_tprod]

/-- Linear equivalence between symmetric tensor spaces across equal degrees. -/
noncomputable def symmTensorCast {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    SymmTensor V d₁ ≃ₗ[ℝ] SymmTensor V d₂ := h ▸ LinearEquiv.refl ℝ (SymmTensor V d₁)

@[simp] theorem symmTensorCast_refl (d : ℕ) (z : SymmTensor V d) : symmTensorCast rfl z = z := rfl

end SymmProjAndEquiv

/-! ### Symmetric products, pure powers, symmetric squares, and graded algebra multiplication -/

section SymmetricProducts

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Normalized `d`-fold symmetric product
$v_1 \vee \cdots \vee v_d \in \mathcal{S}^d(\mathcal{V})$. -/
noncomputable def symmProd {d : ℕ} (v : Fin d → V) : SymmTensor V d := symmProj V d (⨂ₜ[ℝ] i, v i)
/-- Definitional formula for `symmProd`. -/
theorem symmProd_def {d : ℕ} (v : Fin d → V) : symmProd v = symmProj V d (⨂ₜ[ℝ] i, v i) := rfl
/-- Coercion of `symmProd v` to `⨂[ℝ]^d V` as the normalized sum over $\mathfrak{S}_d$. -/
theorem coe_symmProd {d : ℕ} (v : Fin d → V) :
    (symmProd v : ⨂[ℝ]^d V) =
      (d.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin d), ⨂ₜ[ℝ] i, v (σ i) := coe_symmProj_tprod v
@[simp, grind =] theorem symmPowerEquivSymmTensor_tprod {d : ℕ} (v : Fin d → V) :
    symmPowerEquivSymmTensor V d (⨂ₛ[ℝ] i, v i) = symmProd v :=
  symmPowerEquivSymmTensor_mk (⨂ₜ[ℝ] i, v i)
@[simp, grind =] theorem symmPowerEquivSymmTensor_symm_symmProd {d : ℕ} (v : Fin d → V) :
    (symmPowerEquivSymmTensor V d).symm (symmProd v) = ⨂ₛ[ℝ] i, v i := by
  rw [← symmPowerEquivSymmTensor_tprod, LinearEquiv.symm_apply_apply]
/-- Permutation invariance of `symmProd`. -/
theorem symmProd_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (v : Fin d → V) :
    symmProd (v ∘ σ) = symmProd v :=
  (symmPowerEquivSymmTensor V d).symm.injective <| by simp [SymmetricPower.tprod_equiv]

variable (V) in
/-- Bundled multilinear map underlying `symmProd`. -/
noncomputable def symmProdMultilinear (d : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ V) (SymmTensor V d) :=
  (symmProj V d).compMultilinearMap (PiTensorProduct.tprod ℝ)
@[simp, grind =] theorem symmProdMultilinear_apply {d : ℕ} (v : Fin d → V) :
    symmProdMultilinear V d v = symmProd v := rfl
/-- Additivity of `symmProd` in slot `i`. -/
theorem symmProd_update_add {d : ℕ} (v : Fin d → V) (i : Fin d) (x y : V) :
    symmProd (Function.update v i (x + y)) =
      symmProd (Function.update v i x) + symmProd (Function.update v i y) :=
  (symmProdMultilinear V d).map_update_add v i x y
/-- Scalar homogeneity of `symmProd` in slot `i`. -/
theorem symmProd_update_smul {d : ℕ} (v : Fin d → V) (i : Fin d) (c : ℝ) (x : V) :
    symmProd (Function.update v i (c • x)) = c • symmProd (Function.update v i x) :=
  (symmProdMultilinear V d).map_update_smul v i c x

/-- Pure symmetric tensor power $u^{\otimes d} = u^{\vee d} \in \mathcal{S}^d(\mathcal{V})$. -/
noncomputable def pureSymmTensor (d : ℕ) (u : V) : SymmTensor V d := symmProd (fun _ : Fin d ↦ u)
/-- Definitional formula for `pureSymmTensor`. -/
theorem pureSymmTensor_def (d : ℕ) (u : V) : pureSymmTensor d u = symmProd (fun _ : Fin d ↦ u) :=
  rfl
@[simp, grind =] theorem symmPowerEquivSymmTensor_purePower (d : ℕ) (u : V) :
    symmPowerEquivSymmTensor V d (SymmetricPower.purePower ℝ (Fin d) V u) = pureSymmTensor d u := by
  rw [SymmetricPower.purePower_def, symmPowerEquivSymmTensor_tprod, pureSymmTensor_def]
@[simp, grind =] theorem symmPowerEquivSymmTensor_symm_pureSymmTensor (d : ℕ) (u : V) :
    (symmPowerEquivSymmTensor V d).symm (pureSymmTensor d u) =
      SymmetricPower.purePower ℝ (Fin d) V u := by
  rw [← symmPowerEquivSymmTensor_purePower, LinearEquiv.symm_apply_apply]
@[simp, grind =] theorem coe_pureSymmTensor (d : ℕ) (u : V) :
    (pureSymmTensor d u : ⨂[ℝ]^d V) = ⨂ₜ[ℝ] (_ : Fin d), u := by
  rw [← symmPowerEquivSymmTensor_purePower, symmPowerEquivSymmTensor_apply,
    Submodule.coe_smul_of_tower, SymmetricPower.coe_toSymmetricTensors_apply,
    SymmetricPower.toTensorPower_purePower, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (factorial_ne_zero_real d), one_smul]
@[simp, grind =] theorem pureSymmTensor_smul (d : ℕ) (c : ℝ) (u : V) :
    pureSymmTensor d (c • u) = (c ^ d) • pureSymmTensor d u := by
  apply (symmPowerEquivSymmTensor V d).symm.injective
  rw [map_smul, symmPowerEquivSymmTensor_symm_pureSymmTensor,
    symmPowerEquivSymmTensor_symm_pureSymmTensor, SymmetricPower.purePower_smul, Fintype.card_fin]
@[simp, grind =] theorem pureSymmTensor_zero_of_pos {d : ℕ} (hd : 1 ≤ d) :
    pureSymmTensor d (0 : V) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact (symmPowerEquivSymmTensor V d).symm.injective <| by simp

variable (V) in
/-- Over $\mathbb{R}$, pure symmetric powers $\{u^{\otimes d} \mid u \in \mathcal{V}\}$ span
$\mathcal{S}^d(\mathcal{V})$. -/
theorem span_range_pureSymmTensor_eq_top (d : ℕ) :
    Submodule.span ℝ (Set.range (pureSymmTensor (V := V) d)) = ⊤ := by
  have himg : Set.range (pureSymmTensor (V := V) d) =
      (symmPowerEquivSymmTensor V d).toLinearMap ''
        Set.range (SymmetricPower.purePower ℝ (Fin d) V) := by ext z; simp [exists_exists_eq_and]
  rw [himg, ← Submodule.map_span, SymmetricPower.span_range_purePower_eq_top_of_charZero,
    Submodule.map_top, LinearMap.range_eq_top]
  exact (symmPowerEquivSymmTensor V d).surjective
/-- Two linear maps out of `SymmTensor V d` agree whenever they agree on all pure powers. -/
theorem ext_pureSymmTensor {W : Type*} [AddCommGroup W] [Module ℝ W] {d : ℕ}
    {f g : SymmTensor V d →ₗ[ℝ] W}
    (h : ∀ u : V, f (pureSymmTensor d u) = g (pureSymmTensor d u)) : f = g :=
  LinearMap.ext_on (span_range_pureSymmTensor_eq_top V d) <| by rintro _ ⟨u, rfl⟩; exact h u

/-- Canonical linear equivalence identifying `SymmTensor V d` with
`TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ V d` inside `SymmetricAlgebra ℝ V`. -/
noncomputable def symmToAlgebra (d : ℕ) :
    SymmTensor V d ≃ₗ[ℝ] TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ V d :=
  (symmPowerEquivSymmTensor V d).symm.trans
    (TauCeti.SymmetricPower.equivHomogeneous (R := ℝ) (M := V) d)
/-- Definitional formula for `symmToAlgebra`. -/
theorem symmToAlgebra_def (d : ℕ) :
    symmToAlgebra (V := V) d = (symmPowerEquivSymmTensor V d).symm.trans
      (TauCeti.SymmetricPower.equivHomogeneous (R := ℝ) (M := V) d) := rfl
/-- Injective linear embedding of `SymmTensor V d` into the ambient `SymmetricAlgebra ℝ V`. -/
noncomputable def symmToAlgLinear (d : ℕ) : SymmTensor V d →ₗ[ℝ] SymmetricAlgebra ℝ V :=
  (TauCeti.SymmetricPower.toSymmetricAlgebra ℝ V d).comp
    (symmPowerEquivSymmTensor V d).symm.toLinearMap
@[simp] theorem coe_symmToAlgebra_apply (d : ℕ) (z : SymmTensor V d) :
    (symmToAlgebra d z : SymmetricAlgebra ℝ V) = symmToAlgLinear d z := by
  simp [symmToAlgebra, symmToAlgLinear]
/-- Equality in `SymmTensor V d` via equality in `SymmetricAlgebra ℝ V`. -/
theorem ext_symmToAlgebra {d : ℕ} {x y : SymmTensor V d}
    (h : symmToAlgLinear d x = symmToAlgLinear d y) : x = y :=
  (symmToAlgebra d).injective <| Subtype.ext <|
    (coe_symmToAlgebra_apply d x).trans (h.trans (coe_symmToAlgebra_apply d y).symm)
@[simp, grind =] theorem symmToAlgLinear_symmProd {d : ℕ} (v : Fin d → V) :
    symmToAlgLinear d (symmProd v) = ∏ i : Fin d, SymmetricAlgebra.ι ℝ V (v i) := by
  simp [symmToAlgLinear]
@[simp, grind =] theorem symmToAlgLinear_pureSymmTensor (d : ℕ) (u : V) :
    symmToAlgLinear d (pureSymmTensor d u) = SymmetricAlgebra.ι ℝ V u ^ d := by
  rw [pureSymmTensor_def, symmToAlgLinear_symmProd, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
/-- Images of `symmToAlgLinear d` lie in the degree-`d` homogeneous submodule. -/
theorem symmToAlgLinear_mem_homogeneousSubmodule (d : ℕ) (z : SymmTensor V d) :
    symmToAlgLinear d z ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ V d :=
  coe_symmToAlgebra_apply d z ▸ (symmToAlgebra d z).2

/-- Binary symmetric square product $x \vee y \in \mathcal{S}^2(\mathcal{V})$. -/
noncomputable def symmSquareProd (x y : V) : SymmTensor V 2 := symmProd ![x, y]
/-- Definitional formula for `symmSquareProd`. -/
theorem symmSquareProd_def (x y : V) : symmSquareProd x y = symmProd ![x, y] := rfl
@[simp, grind =] theorem symmToAlgLinear_symmSquareProd (x y : V) :
    symmToAlgLinear 2 (symmSquareProd x y) =
      SymmetricAlgebra.ι ℝ V x * SymmetricAlgebra.ι ℝ V y := by
  rw [symmSquareProd_def, symmToAlgLinear_symmProd, Fin.prod_univ_two]; rfl
/-- Coercion of `symmSquareProd x y` to `⨂[ℝ]^2 V` equals
$\frac{1}{2}(x \otimes y + y \otimes x)$. -/
theorem coe_symmSquareProd (x y : V) :
    (symmSquareProd x y : ⨂[ℝ]^2 V) =
      (2⁻¹ : ℝ) • ((⨂ₜ[ℝ] i, ![x, y] i) + (⨂ₜ[ℝ] i, ![y, x] i)) := by
  rw [symmSquareProd_def, coe_symmProd]
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hswap : (fun i : Fin 2 ↦ (![x, y] : Fin 2 → V) (Equiv.swap 0 1 i)) = ![y, x] := by
    funext i; fin_cases i <;> rfl
  rw [hfac, huniv, Finset.sum_pair (by decide), hswap]; rfl
/-- Commutativity $x \vee y = y \vee x$. -/
theorem symmSquareProd_comm (x y : V) : symmSquareProd x y = symmSquareProd y x :=
  ext_symmToAlgebra <| by simp [mul_comm]
@[simp, grind =] theorem symmSquareProd_self (x : V) : symmSquareProd x x = pureSymmTensor 2 x :=
  ext_symmToAlgebra <| by simp [sq]
/-- Left additivity of `symmSquareProd`. -/
theorem symmSquareProd_add_left (x₁ x₂ y : V) :
    symmSquareProd (x₁ + x₂) y = symmSquareProd x₁ y + symmSquareProd x₂ y :=
  ext_symmToAlgebra <| by simp [add_mul]
/-- Right additivity of `symmSquareProd`. -/
theorem symmSquareProd_add_right (x y₁ y₂ : V) :
    symmSquareProd x (y₁ + y₂) = symmSquareProd x y₁ + symmSquareProd x y₂ :=
  ext_symmToAlgebra <| by simp [mul_add]
/-- Left scalar linearity of `symmSquareProd`. -/
theorem symmSquareProd_smul_left (c : ℝ) (x y : V) :
    symmSquareProd (c • x) y = c • symmSquareProd x y :=
  ext_symmToAlgebra <| by simp [Algebra.smul_def, mul_assoc]
/-- Right scalar linearity of `symmSquareProd`. -/
theorem symmSquareProd_smul_right (c : ℝ) (x y : V) :
    symmSquareProd x (c • y) = c • symmSquareProd x y :=
  ext_symmToAlgebra <| by simp [Algebra.smul_def, mul_left_comm]
@[simp, grind =] theorem symmSquareProd_zero_left (y : V) : symmSquareProd (0 : V) y = 0 :=
  ext_symmToAlgebra <| by simp
@[simp, grind =] theorem symmSquareProd_zero_right (x : V) : symmSquareProd x (0 : V) = 0 :=
  ext_symmToAlgebra <| by simp

private noncomputable def symmSquareProdBilin : V →ₗ[ℝ] V →ₗ[ℝ] SymmTensor V 2 :=
  LinearMap.mk₂ ℝ symmSquareProd symmSquareProd_add_left symmSquareProd_smul_left
    symmSquareProd_add_right symmSquareProd_smul_right
/-- Left finite-sum linearity of `symmSquareProd`. -/
theorem symmSquareProd_sum_left {ι : Type*} (s : Finset ι) (f : ι → V) (y : V) :
    symmSquareProd (∑ i ∈ s, f i) y = ∑ i ∈ s, symmSquareProd (f i) y :=
  LinearMap.map_sum₂ symmSquareProdBilin s f y
/-- Right finite-sum linearity of `symmSquareProd`. -/
theorem symmSquareProd_sum_right {ι : Type*} (s : Finset ι) (x : V) (f : ι → V) :
    symmSquareProd x (∑ i ∈ s, f i) = ∑ i ∈ s, symmSquareProd x (f i) :=
  map_sum (symmSquareProdBilin x) f s

/-- Graded symmetric multiplication $\mathcal{S}^{d_1}(\mathcal{V}) \times
\mathcal{S}^{d_2}(\mathcal{V}) \to \mathcal{S}^{d_1 + d_2}(\mathcal{V})$ via `SymmetricAlgebra`. -/
noncomputable def symmMul {d₁ d₂ : ℕ} :
    SymmTensor V d₁ →ₗ[ℝ] SymmTensor V d₂ →ₗ[ℝ] SymmTensor V (d₁ + d₂) :=
  LinearMap.mk₂ ℝ
    (fun z₁ z₂ ↦ (symmToAlgebra (d₁ + d₂)).symm
      ⟨symmToAlgLinear d₁ z₁ * symmToAlgLinear d₂ z₂,
        SetLike.mul_mem_graded (symmToAlgLinear_mem_homogeneousSubmodule d₁ z₁)
          (symmToAlgLinear_mem_homogeneousSubmodule d₂ z₂)⟩)
    (fun _ _ _ ↦ ext_symmToAlgebra <| by simp [← coe_symmToAlgebra_apply, add_mul])
    (fun _ _ _ ↦ ext_symmToAlgebra <| by simp [← coe_symmToAlgebra_apply, Algebra.smul_def,
      mul_assoc])
    (fun _ _ _ ↦ ext_symmToAlgebra <| by simp [← coe_symmToAlgebra_apply, mul_add])
    (fun _ _ _ ↦ ext_symmToAlgebra <| by simp [← coe_symmToAlgebra_apply, Algebra.smul_def,
      mul_left_comm])
@[simp, grind =] theorem symmToAlgLinear_symmMul {d₁ d₂ : ℕ} (z₁ : SymmTensor V d₁)
    (z₂ : SymmTensor V d₂) : symmToAlgLinear (d₁ + d₂) (symmMul z₁ z₂) =
      symmToAlgLinear d₁ z₁ * symmToAlgLinear d₂ z₂ := by simp [← coe_symmToAlgebra_apply, symmMul]
@[simp, grind =] theorem symmToAlgLinear_symmTensorCast {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (z : SymmTensor V d₁) : symmToAlgLinear d₂ (symmTensorCast h z) = symmToAlgLinear d₁ z := by
  subst h; rfl
/-- Graded commutativity of `symmMul` up to `symmTensorCast`. -/
theorem symmMul_comm {d₁ d₂ : ℕ} (z₁ : SymmTensor V d₁) (z₂ : SymmTensor V d₂) :
    symmMul z₁ z₂ = symmTensorCast (Nat.add_comm d₂ d₁) (symmMul z₂ z₁) :=
  ext_symmToAlgebra <| by simp [mul_comm]
@[simp, grind =] theorem symmMul_pureSymmTensor (d₁ d₂ : ℕ) (u : V) :
    symmMul (pureSymmTensor d₁ u) (pureSymmTensor d₂ u) = pureSymmTensor (d₁ + d₂) u :=
  ext_symmToAlgebra <| by simp [pow_add]
@[simp, grind =] theorem symmMul_one_one_eq_symmSquareProd (x y : V) :
    symmMul (pureSymmTensor 1 x) (pureSymmTensor 1 y) = symmSquareProd x y := by
  apply ext_symmToAlgebra; rw [symmToAlgLinear_symmMul (d₁ := 1) (d₂ := 1)]; simp
/-- Pairwise `symmMul` products of spanning sets of `SymmTensor V d₁` and `SymmTensor V d₂` span
`SymmTensor V (d₁ + d₂)`. -/
theorem span_image2_symmMul_eq_top {d₁ d₂ : ℕ} {S₁ : Set (SymmTensor V d₁)}
    {S₂ : Set (SymmTensor V d₂)} (hS₁ : Submodule.span ℝ S₁ = ⊤)
    (hS₂ : Submodule.span ℝ S₂ = ⊤) :
    Submodule.span ℝ (Set.image2 (fun x y ↦ symmMul x y) S₁ S₂) = ⊤ := by
  rw [← Submodule.map₂_span_span, hS₁, hS₂, eq_top_iff,
    ← span_range_pureSymmTensor_eq_top V (d₁ + d₂), Submodule.span_le]
  rintro _ ⟨u, rfl⟩; rw [← symmMul_pureSymmTensor d₁ d₂ u]
  exact Submodule.apply_mem_map₂ symmMul Submodule.mem_top Submodule.mem_top

/-- Products $\prod_{j=1}^r \iota(v_j)^{f_j}$ with $\sum_j f_j = \kappa$ have degree $\kappa$. -/
theorem prod_ι_pow_mem_homogeneousSubmodule {r κ : ℕ} (v : Fin r → V) (f : Fin r → ℕ)
    (hf : ∑ j : Fin r, f j = κ) :
    (∏ j : Fin r, SymmetricAlgebra.ι ℝ V (v j) ^ f j) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ V κ := by
  subst hf
  suffices ∀ s : Finset (Fin r), (∏ j ∈ s, SymmetricAlgebra.ι ℝ V (v j) ^ f j) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ V (∑ j ∈ s, f j) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_mem : SymmetricAlgebra.ι ℝ V (v a) ^ f a ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ V (f a) := by
      simpa only [smul_eq_mul, mul_one] using
        SetLike.pow_mem_graded (f a) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℝ V (v a))
    exact SetLike.mul_mem_graded ha_mem ih

/-- Multi-index symmetric tensor product
$v_1^{\vee \alpha_1} \vee \cdots \vee v_r^{\vee \alpha_r} \in \mathcal{S}^\kappa(\mathcal{V})$. -/
noncomputable def symmTupleProd {r κ : ℕ} (v : Fin r → V) (α : HomogeneousIndex r κ) :
    SymmTensor V κ :=
  (symmToAlgebra κ).symm
    ⟨∏ j : Fin r, SymmetricAlgebra.ι ℝ V (v j) ^ α.1 j,
      prod_ι_pow_mem_homogeneousSubmodule v α.1 α.2⟩
@[simp, grind =] theorem symmToAlgLinear_symmTupleProd {r κ : ℕ} (v : Fin r → V)
    (α : HomogeneousIndex r κ) :
    symmToAlgLinear κ (symmTupleProd v α) = ∏ j : Fin r, SymmetricAlgebra.ι ℝ V (v j) ^ α.1 j := by
  simp [← coe_symmToAlgebra_apply, symmTupleProd]
/-- Definitional formula for `symmTupleProd` via `symmToAlgLinear`. -/
theorem symmTupleProd_def {r κ : ℕ} (v : Fin r → V) (α : HomogeneousIndex r κ) :
    symmToAlgLinear κ (symmTupleProd v α) = ∏ j : Fin r, SymmetricAlgebra.ι ℝ V (v j) ^ α.1 j :=
  symmToAlgLinear_symmTupleProd v α

@[simp, grind =] theorem symmTupleProd_single {r : ℕ} (v : Fin r → V) (i : Fin r) (κ : ℕ) :
    symmTupleProd v (⟨Pi.single i κ, by simp⟩ : HomogeneousIndex r κ) =
      pureSymmTensor κ (v i) := by
  let idx : HomogeneousIndex r κ := ⟨Pi.single i κ, by simp⟩
  change symmTupleProd v idx = pureSymmTensor κ (v i); apply ext_symmToAlgebra
  rw [symmToAlgLinear_symmTupleProd v idx, symmToAlgLinear_pureSymmTensor, Finset.prod_eq_single i]
  · simp [idx]
  · intro j _ hji; simp [idx, Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Adding multi-indices multiplies `symmTupleProd` via `symmMul`. -/
theorem symmTupleProd_add {r κ₁ κ₂ : ℕ} (v : Fin r → V) (α : HomogeneousIndex r κ₁)
    (β : HomogeneousIndex r κ₂) :
    symmTupleProd v
        (⟨α.1 + β.1, by simp [Pi.add_apply, Finset.sum_add_distrib, α.2, β.2]⟩ :
          HomogeneousIndex r (κ₁ + κ₂)) =
      symmMul (symmTupleProd v α) (symmTupleProd v β) := by
  let γ : HomogeneousIndex r (κ₁ + κ₂) :=
    ⟨α.1 + β.1, by simp [Pi.add_apply, Finset.sum_add_distrib, α.2, β.2]⟩
  change symmTupleProd v γ = symmMul (symmTupleProd v α) (symmTupleProd v β)
  apply ext_symmToAlgebra
  rw [symmToAlgLinear_symmTupleProd v γ, symmToAlgLinear_symmMul,
    symmToAlgLinear_symmTupleProd v α, symmToAlgLinear_symmTupleProd v β, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ pow_add _ _ _

/-- At $e_i + e_j \in \mathbb{N}_2^r$, `symmTupleProd` evaluates to $v_i \vee v_j$. -/
theorem symmTupleProd_pair {r : ℕ} (v : Fin r → V) (i j : Fin r) :
    symmTupleProd v
        (⟨Pi.single i 1 + Pi.single j 1, by simp [Finset.sum_add_distrib]⟩ :
          HomogeneousIndex r 2) =
      symmSquareProd (v i) (v j) := by
  have h := symmTupleProd_add v (⟨Pi.single i 1, by simp⟩ : HomogeneousIndex r 1)
    (⟨Pi.single j 1, by simp⟩ : HomogeneousIndex r 1)
  rw [symmTupleProd_single, symmTupleProd_single, symmMul_one_one_eq_symmSquareProd] at h; exact h

/-- Componentwise scaling $v_j \mapsto c_j v_j$ scales `symmTupleProd v α` by $c^\alpha$. -/
theorem symmTupleProd_smul {r κ : ℕ} (c : Fin r → ℝ) (v : Fin r → V)
    (α : HomogeneousIndex r κ) :
    symmTupleProd (fun j ↦ c j • v j) α = multiPower c α.1 • symmTupleProd v α := by
  apply ext_symmToAlgebra
  rw [symmToAlgLinear_symmTupleProd, map_smul, symmToAlgLinear_symmTupleProd, multiPower_def,
    Algebra.smul_def, map_prod]
  simp only [map_smul, Algebra.smul_def, mul_pow, Finset.prod_mul_distrib, map_pow]

end SymmetricProducts

/-! ### Monomial bases, exact dimension, Lemma 4, and multinomial-scaled bases -/

section BasisAndRankOneExpansion

private lemma mvPoly_prod_X_pow_eq_monomial {n : ℕ} (f : Fin n → ℕ) :
    (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ f i) =
      monomial (Finsupp.equivFunOnFinite.symm f) (1 : ℝ) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl

section GeneralBasis

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- Monomial symmetric-tensor basis
$\{b_1^{\vee \alpha_1} \vee \cdots \vee b_n^{\vee \alpha_n}\}_{\alpha \in \mathbb{N}_d^n}$ of
`SymmTensor V d` induced by `b : Module.Basis (Fin n) ℝ V`. -/
noncomputable def symmBasisOfBasis (b : Module.Basis (Fin n) ℝ V) (d : ℕ) :
    Module.Basis (HomogeneousIndex n d) ℝ (SymmTensor V d) :=
  ((TauCeti.homogeneousMonomialBasis (σ := Fin n) (R := ℝ) d).map
    ((symmToAlgebra (V := V) d).trans
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleEquivMvPolynomial ℝ V b d)).symm).reindex
    (homogeneousIndexEquivFinsupp n d).symm

@[simp, grind =] theorem symmBasisOfBasis_apply (b : Module.Basis (Fin n) ℝ V) (d : ℕ)
    (α : HomogeneousIndex n d) : symmBasisOfBasis b d α = symmTupleProd b α := by
  let e := (symmToAlgebra (V := V) d).trans
    (TauCeti.SymmetricAlgebra.homogeneousSubmoduleEquivMvPolynomial ℝ V b d)
  apply e.injective; apply Subtype.ext
  have hlhs : (e (symmBasisOfBasis b d α) : MvPolynomial (Fin n) ℝ) =
      monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : ℝ) := by
    simp only [e, symmBasisOfBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
      Module.Basis.map_apply, LinearEquiv.apply_symm_apply, TauCeti.coe_homogeneousMonomialBasis]
    rfl
  have hrhs : (e (symmTupleProd b α) : MvPolynomial (Fin n) ℝ) =
      ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ α.1 i := by simp [e, map_prod]
  rw [hlhs, hrhs, mvPoly_prod_X_pow_eq_monomial]

/-- Multinomial expansion of $u^{\otimes d}$ in the symmetric-tensor basis induced by `b`. -/
theorem pureSymmTensor_eq_sum_basis (b : Module.Basis (Fin n) ℝ V) (d : ℕ) (u : V) :
    pureSymmTensor d u =
      ∑ α : HomogeneousIndex n d,
        (multiPower (b.repr u) α.1 * (multinomialCoeff α.1 : ℝ)) • symmTupleProd b α := by
  apply ext_symmToAlgebra; apply (SymmetricAlgebra.equivMvPolynomial b).injective
  have hlhs : SymmetricAlgebra.equivMvPolynomial b (symmToAlgLinear d (pureSymmTensor d u)) =
      (∑ i : Fin n, C (b.repr u i) * (X i : MvPolynomial (Fin n) ℝ)) ^ d := by
    rw [symmToAlgLinear_pureSymmTensor, map_pow, SymmetricAlgebra.equivMvPolynomial_ι]
    congr 1; conv_lhs => rw [← b.sum_repr u]
    simp [smul_eq_C_mul]
  rw [hlhs, Finset.sum_pow_eq_sum_piAntidiag, map_sum, map_sum]; symm
  refine Finset.sum_bij (fun (α : HomogeneousIndex n d) _ ↦ α.1)
    (fun α _ ↦ Finset.mem_piAntidiag.mpr ⟨α.2, fun _ _ ↦ Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ HomogeneousIndex.ext h)
    (fun f hf ↦ ⟨(⟨f, (Finset.mem_piAntidiag.mp hf).1⟩ : HomogeneousIndex n d),
      Finset.mem_univ _, rfl⟩)
    fun α _ ↦ ?_
  rw [map_smul, map_smul, symmToAlgLinear_symmTupleProd, smul_eq_C_mul, map_prod]
  simp only [map_pow, SymmetricAlgebra.equivMvPolynomial_ι_apply, mul_pow, Finset.prod_mul_distrib]
  have hcast : ((Nat.multinomial Finset.univ α.1 : ℕ) : MvPolynomial (Fin n) ℝ) =
      C (multinomialCoeff α.1 : ℝ) := by rw [← multinomialCoeff_eq_natMultinomial, map_natCast]
  have hpow : (∏ j : Fin n, (C (b.repr u j) : MvPolynomial (Fin n) ℝ) ^ α.1 j) =
      C (multiPower (b.repr u) α.1) := by
    rw [multiPower_def, map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ (map_pow C (b.repr u j) (α.1 j)).symm
  rw [hcast, hpow, ← mul_assoc, ← C_mul, mul_comm (multinomialCoeff α.1 : ℝ)]

/-- Multinomial-scaled symmetric-tensor basis
$\{b_\alpha := \binom{d}{\alpha} b_1^{\vee \alpha_1} \vee \cdots \vee b_n^{\vee \alpha_n}\}$
induced by `b : Module.Basis (Fin n) ℝ V`. -/
noncomputable def symmScaledBasisOfBasis (b : Module.Basis (Fin n) ℝ V) (d : ℕ) :
    Module.Basis (HomogeneousIndex n d) ℝ (SymmTensor V d) :=
  (symmBasisOfBasis b d).unitsSMul fun α ↦
    Units.mk0 (multinomialCoeff α.1 : ℝ) (Nat.cast_ne_zero.mpr (multinomialCoeff_pos α.1).ne')

@[simp, grind =] theorem symmScaledBasisOfBasis_apply (b : Module.Basis (Fin n) ℝ V) (d : ℕ)
    (α : HomogeneousIndex n d) :
    symmScaledBasisOfBasis b d α = (multinomialCoeff α.1 : ℝ) • symmTupleProd b α := by
  rw [symmScaledBasisOfBasis, Module.Basis.unitsSMul_apply, symmBasisOfBasis_apply, Units.smul_def]
  rfl

@[simp, grind =] theorem symmScaledBasisOfBasis_repr_pureSymmTensor (b : Module.Basis (Fin n) ℝ V)
    (d : ℕ) (u : V) (α : HomogeneousIndex n d) :
    (symmScaledBasisOfBasis b d).repr (pureSymmTensor d u) α = multiPower (b.repr u) α.1 := by
  have hexp : pureSymmTensor d u =
      ∑ β : HomogeneousIndex n d, multiPower (b.repr u) β.1 • symmScaledBasisOfBasis b d β := by
    rw [pureSymmTensor_eq_sum_basis b d u]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [symmScaledBasisOfBasis_apply, smul_smul]
  rw [hexp, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Coordinate vector of $u^{\otimes d}$ in `symmScaledBasisOfBasis b d` equals
`homogMonomialVec d (b.repr u)`. -/
theorem equivFun_symmScaledBasisOfBasis_pureSymmTensor
    (b : Module.Basis (Fin n) ℝ V) (d : ℕ) (u : V) :
    (symmScaledBasisOfBasis b d).equivFun (pureSymmTensor d u) = homogMonomialVec d (b.repr u) :=
  funext (symmScaledBasisOfBasis_repr_pureSymmTensor b d u)

end GeneralBasis

/-- When `V` is finite-dimensional over `ℝ`, `SymmTensor V d` is finite-dimensional. -/
scoped instance instFiniteDimensionalSymmTensor (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (d : ℕ) : FiniteDimensional ℝ (SymmTensor V d) :=
  Module.Finite.equiv (symmToAlgebra (V := V) d).symm

/-- For finite-dimensional `V` with `1 ≤ Module.finrank ℝ V`,
$\dim_{\mathbb{R}} \mathcal{S}^d(\mathcal{V}) = \binom{\dim \mathcal{V} + d - 1}{d}$. -/
theorem finrank_symmTensor {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hV : 1 ≤ Module.finrank ℝ V) (d : ℕ) :
    Module.finrank ℝ (SymmTensor V d) = Nat.choose (Module.finrank ℝ V + d - 1) d := by
  rw [Module.finrank_eq_card_basis (symmBasisOfBasis (Module.finBasis ℝ V) d),
    card_homogeneousIndex hV d]

/-- Exact dimension $\dim_{\mathbb{R}} \mathcal{S}^d(\mathbb{R}^{n+1}) = \binom{n + d}{d}$. -/
theorem finrank_symmTensor_fin_succ (n d : ℕ) :
    Module.finrank ℝ (SymmTensor (Fin (n + 1) → ℝ) d) = Nat.choose (n + d) d := by
  rw [Module.finrank_eq_card_basis (symmBasisOfBasis (Pi.basisFun ℝ (Fin (n + 1))) d),
    card_homogeneousIndex_succ]

/-- **Expansion of rank-one symmetric tensor**: for $u \in \mathbb{R}^n$, $\{e_i\}_{i=1}^n$ the
standard basis of $\mathbb{R}^n$, and any $d \in \mathbb{N}$ (in particular for $1 \le d$),
$u^{\otimes d} = \sum_{\alpha \in \mathbb{N}_d^n} u^\alpha \binom{d}{\alpha}
(e_1^{\vee \alpha_1} \vee \cdots \vee e_n^{\vee \alpha_n})$. -/
theorem pureSymmTensor_eq_sum_multinomial {n : ℕ} (d : ℕ) (u : Fin n → ℝ) :
    pureSymmTensor d u =
      ∑ α : HomogeneousIndex n d,
        (multiPower u α.1 * (multinomialCoeff α.1 : ℝ)) •
          symmTupleProd (fun i : Fin n ↦ Pi.single i (1 : ℝ)) α := by
  have h := pureSymmTensor_eq_sum_basis (Pi.basisFun ℝ (Fin n)) d u
  have hstd : (Pi.basisFun ℝ (Fin n) : Fin n → (Fin n → ℝ)) =
      fun i : Fin n ↦ Pi.single i (1 : ℝ) := funext (Pi.basisFun_apply ℝ (Fin n))
  have hrepr : ((Pi.basisFun ℝ (Fin n)).repr u : Fin n → ℝ) = u := rfl
  rwa [hstd, hrepr] at h

/-- Multinomial-scaled standard basis
$b_\alpha = \binom{d}{\alpha} e_1^{\vee \alpha_1} \vee \cdots \vee e_n^{\vee \alpha_n}$ of
$\mathcal{S}^d(\mathbb{R}^n)$, satisfying $u^{\otimes d} = \sum_{\alpha} u^\alpha b_\alpha$. -/
noncomputable def symmScaledStdBasis (n d : ℕ) :
    Module.Basis (HomogeneousIndex n d) ℝ (SymmTensor (Fin n → ℝ) d) :=
  symmScaledBasisOfBasis (Pi.basisFun ℝ (Fin n)) d

@[simp, grind =] theorem symmScaledStdBasis_apply (n d : ℕ) (α : HomogeneousIndex n d) :
    symmScaledStdBasis n d α =
      (multinomialCoeff α.1 : ℝ) • symmTupleProd (fun i : Fin n ↦ Pi.single i (1 : ℝ)) α := by
  have hstd : (Pi.basisFun ℝ (Fin n) : Fin n → (Fin n → ℝ)) =
      fun i : Fin n ↦ Pi.single i (1 : ℝ) := funext (Pi.basisFun_apply ℝ (Fin n))
  simp [symmScaledStdBasis, hstd]

@[simp, grind =] theorem symmScaledStdBasis_repr_pureSymmTensor (n d : ℕ) (u : Fin n → ℝ)
    (α : HomogeneousIndex n d) :
    (symmScaledStdBasis n d).repr (pureSymmTensor d u) α = multiPower u α.1 :=
  symmScaledBasisOfBasis_repr_pureSymmTensor (Pi.basisFun ℝ (Fin n)) d u α

/-- Coordinates of $u^{\otimes d}$ in `symmScaledStdBasis n d` equal `homogMonomialVec d u`. -/
theorem equivFun_symmScaledStdBasis_pureSymmTensor (n d : ℕ) (u : Fin n → ℝ) :
    (symmScaledStdBasis n d).equivFun (pureSymmTensor d u) = homogMonomialVec d u :=
  funext (symmScaledStdBasis_repr_pureSymmTensor n d u)

end BasisAndRankOneExpansion

/-! ### Universal property of symmetric square, Lemma 3, and Lemma 5 -/

section SymmSquareAndSubspaces

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Universal property of `SymmTensor V 2` for symmetric bilinear maps. -/
noncomputable def liftSymmSquare {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (hB : ∀ x y : V, B x y = B y x) : SymmTensor V 2 →ₗ[ℝ] W :=
  let m : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ V) W :=
    { toFun := fun v ↦ B (v 0) (v 1)
      map_update_add' := fun _ i _ _ ↦ by fin_cases i <;> simp [map_add]
      map_update_smul' := fun _ i _ _ ↦ by fin_cases i <;> simp [map_smul] }
  have hm : ∀ σ : Equiv.Perm (Fin 2), m.domDomCongr σ = m := fun σ ↦ by
    ext v
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ σ) with rfl | hswap
    · rfl
    · rcases Finset.mem_singleton.mp hswap with rfl; exact hB (v 1) (v 0)
  (SymmetricPower.lift m hm).comp (symmPowerEquivSymmTensor V 2).symm.toLinearMap

@[simp, grind =] theorem liftSymmSquare_symmSquareProd {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (hB : ∀ x y : V, B x y = B y x) (x y : V) :
    liftSymmSquare B hB (symmSquareProd x y) = B x y := by simp [liftSymmSquare, symmSquareProd_def]

/-- Two linear maps out of `SymmTensor V 2` agree whenever they agree on all `symmSquareProd`. -/
theorem ext_symmSquareProd {W : Type*} [AddCommGroup W] [Module ℝ W]
    {f g : SymmTensor V 2 →ₗ[ℝ] W}
    (h : ∀ x y : V, f (symmSquareProd x y) = g (symmSquareProd x y)) : f = g :=
  ext_pureSymmTensor fun u ↦ by simpa only [symmSquareProd_self] using h u u

/-- Symmetrized outer-product bilinear map sending $(x, y)$ to
$\frac{1}{2}(\phi(x)\phi(y)^\top + \phi(y)\phi(x)^\top) \in \mathbb{S}^\iota$. -/
noncomputable def symmOuterBilin {ι : Type*} (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) :
    V →ₗ[ℝ] V →ₗ[ℝ] Matrix.SymmFrobenius ι :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ Matrix.SymmFrobenius.ofIsSymm
      ((2⁻¹ : ℝ) • (Matrix.vecMulVec (ϕ x) (ϕ y) + Matrix.vecMulVec (ϕ y) (ϕ x)))
      (by ext i j; simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
            Matrix.vecMulVec_apply, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply]; ring)
    (fun _ _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply]; ring)
    (fun _ _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply]; ring)
    (fun _ _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply]; ring)

/-- Symmetry of `symmOuterBilin ϕ`. -/
theorem symmOuterBilin_comm {ι : Type*} (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) (x y : V) :
    symmOuterBilin ϕ x y = symmOuterBilin ϕ y x := by
  ext i j; simp [symmOuterBilin, Matrix.vecMulVec_apply]; ring

/-- Canonical linear map $\psi : \mathcal{S}^2(\mathcal{V}) \to \mathbb{S}^\iota$ induced by
$\phi : \mathcal{V} \simeq \mathbb{R}^\iota$. -/
noncomputable def symmSquareLinearMap {ι : Type*} (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) :
    SymmTensor V 2 →ₗ[ℝ] Matrix.SymmFrobenius ι :=
  liftSymmSquare (symmOuterBilin ϕ) (symmOuterBilin_comm ϕ)

@[simp, grind =] theorem toMatrix_symmSquareLinearMap_symmSquareProd {ι : Type*}
    (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) (x y : V) :
    (symmSquareLinearMap ϕ (symmSquareProd x y)).toMatrix =
      (2⁻¹ : ℝ) • (Matrix.vecMulVec (ϕ x) (ϕ y) + Matrix.vecMulVec (ϕ y) (ϕ x)) := by
  rw [symmSquareLinearMap, liftSymmSquare_symmSquareProd]; rfl

private lemma sum_single_matrix_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (a b : ι) :
    (∑ i : ι, ∑ j : ι, M i j *
      (Pi.single (M := fun _ : ι ↦ ℝ) i 1 a * Pi.single (M := fun _ : ι ↦ ℝ) j 1 b)) = M a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [Pi.single_eq_of_ne hjb.symm]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro i _ hia; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne hia.symm]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- `symmSquareLinearMap ϕ` is bijective whenever `ι` is finite. -/
theorem symmSquareLinearMap_bijective {ι : Type*} [Finite ι] (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) :
    Function.Bijective (symmSquareLinearMap ϕ) := by
  cases nonempty_fintype ι; classical
  let e : ι → V := fun i ↦ ϕ.symm (Pi.single (M := fun _ : ι ↦ ℝ) i 1)
  let inv : Matrix.SymmFrobenius ι →ₗ[ℝ] SymmTensor V 2 :=
    { toFun := fun X ↦ ∑ i : ι, ∑ j : ι, (X.toMatrix i j) • symmSquareProd (e i) (e j)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hright : Function.RightInverse inv (symmSquareLinearMap ϕ) := fun X ↦ by
    ext k l
    have hval : (symmSquareLinearMap ϕ (inv X)).toMatrix k l =
        (2⁻¹ : ℝ) * (∑ i : ι, ∑ j : ι, X.toMatrix i j *
            (Pi.single (M := fun _ : ι ↦ ℝ) i 1 k * Pi.single (M := fun _ : ι ↦ ℝ) j 1 l) +
          ∑ i : ι, ∑ j : ι, Matrix.transpose X.toMatrix i j *
            (Pi.single (M := fun _ : ι ↦ ℝ) i 1 k * Pi.single (M := fun _ : ι ↦ ℝ) j 1 l)) := by
      simp only [inv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        toMatrix_symmSquareLinearMap_symmSquareProd, e, LinearEquiv.apply_symm_apply,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      rw [Finset.sum_comm (f := fun i j ↦ Matrix.transpose X.toMatrix i j * _),
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.transpose_apply]; ring
    rw [hval, sum_single_matrix_entry, sum_single_matrix_entry, Matrix.transpose_apply,
      X.toMatrix_apply_comm l k]; ring
  have hleft : Function.LeftInverse inv (symmSquareLinearMap ϕ) := by
    suffices inv.comp (symmSquareLinearMap ϕ) = LinearMap.id from fun z ↦
      LinearMap.congr_fun this z
    refine ext_symmSquareProd fun x y ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    have hentry (i j : ι) : (symmSquareLinearMap ϕ (symmSquareProd x y)).toMatrix i j =
        (2⁻¹ : ℝ) * (ϕ x i * ϕ y j + ϕ y i * ϕ x j) := by
      rw [toMatrix_symmSquareLinearMap_symmSquareProd]; simp [Matrix.vecMulVec_apply]
    have hvec (v : V) : v = ∑ i : ι, (ϕ v i) • e i := by
      apply ϕ.injective; rw [map_sum]; ext k
      simp only [map_smul, e, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hbilin (u w : V) : symmSquareProd u w =
        ∑ i : ι, ∑ j : ι, (ϕ u i * ϕ w j) • symmSquareProd (e i) (e j) := by
      conv_lhs => rw [hvec u, hvec w]
      rw [symmSquareProd_sum_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [symmSquareProd_smul_left, symmSquareProd_sum_right, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [symmSquareProd_smul_right, smul_smul]
    change ∑ i : ι, ∑ j : ι, ((symmSquareLinearMap ϕ (symmSquareProd x y)).toMatrix i j) •
        symmSquareProd (e i) (e j) = symmSquareProd x y
    simp only [hentry]
    calc ∑ i : ι, ∑ j : ι, ((2⁻¹ : ℝ) * (ϕ x i * ϕ y j + ϕ y i * ϕ x j)) •
          symmSquareProd (e i) (e j)
      _ = (2⁻¹ : ℝ) • (∑ i : ι, ∑ j : ι, (ϕ x i * ϕ y j) • symmSquareProd (e i) (e j) +
            ∑ i : ι, ∑ j : ι, (ϕ y i * ϕ x j) • symmSquareProd (e i) (e j)) := by
          rw [← Finset.sum_add_distrib, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_smul, smul_smul]
      _ = (2⁻¹ : ℝ) • (symmSquareProd x y + symmSquareProd y x) := by
          rw [← hbilin x y, ← hbilin y x]
      _ = symmSquareProd x y := by
          rw [symmSquareProd_comm y x, ← two_smul ℝ (symmSquareProd x y), smul_smul]; norm_num
  exact ⟨hleft.injective, hright.surjective⟩

/-- Canonical linear isomorphism $\psi : \mathcal{S}^2(\mathcal{V}) \simeq \mathbb{S}^\iota$
associated with $\phi : \mathcal{V} \simeq \mathbb{R}^\iota$, sending $x \vee y$ to
$\frac{1}{2}(\phi(x)\phi(y)^\top + \phi(y)\phi(x)^\top)$. -/
noncomputable def symmSquareIso {ι : Type*} [Finite ι] (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) :
    SymmTensor V 2 ≃ₗ[ℝ] Matrix.SymmFrobenius ι :=
  LinearEquiv.ofBijective (symmSquareLinearMap ϕ) (symmSquareLinearMap_bijective ϕ)

@[simp, grind =] theorem toLinearMap_symmSquareIso {ι : Type*} [Finite ι] (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) :
    (symmSquareIso ϕ).toLinearMap = symmSquareLinearMap ϕ := rfl

@[simp, grind =] theorem toMatrix_symmSquareIso_symmSquareProd {ι : Type*} [Finite ι]
    (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) (x y : V) :
    (symmSquareIso ϕ (symmSquareProd x y)).toMatrix =
      (2⁻¹ : ℝ) • (Matrix.vecMulVec (ϕ x) (ϕ y) + Matrix.vecMulVec (ϕ y) (ϕ x)) :=
  toMatrix_symmSquareLinearMap_symmSquareProd ϕ x y

/-- Underlying symmetric matrix of `symmSquareIso ϕ (pureSymmTensor 2 x)`. -/
theorem toMatrix_symmSquareIso_pureSymmTensor {ι : Type*} [Finite ι]
    (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) (x : V) :
    (symmSquareIso ϕ (pureSymmTensor 2 x)).toMatrix = Matrix.vecMulVec (ϕ x) (ϕ x) := by
  rw [← symmSquareProd_self, toMatrix_symmSquareIso_symmSquareProd,
    ← two_smul ℝ (Matrix.vecMulVec (ϕ x) (ϕ x)), smul_smul]; norm_num

@[simp, grind =] theorem symmSquareIso_pureSymmTensor {ι : Type*} [Finite ι]
    (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) (x : V) :
    symmSquareIso ϕ (pureSymmTensor 2 x) = Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (ϕ x)) :=
  Matrix.SymmFrobenius.toMatrix_injective (toMatrix_symmSquareIso_pureSymmTensor ϕ x)

/-- Uniqueness and existence of the linear map $\psi : \mathcal{S}^2(\mathcal{V}) \to
\mathbb{S}^\iota$ sending $x \vee y$ to
$\frac{1}{2}(\phi(x)\phi(y)^\top + \phi(y)\phi(x)^\top)$. -/
theorem existsUnique_symmSquareLinearMap {ι : Type*} (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) :
    ∃! ψ : SymmTensor V 2 →ₗ[ℝ] Matrix.SymmFrobenius ι,
      ∀ x y : V, (ψ (symmSquareProd x y)).toMatrix =
        (2⁻¹ : ℝ) • (Matrix.vecMulVec (ϕ x) (ϕ y) + Matrix.vecMulVec (ϕ y) (ϕ x)) := by
  refine ⟨symmSquareLinearMap ϕ, toMatrix_symmSquareLinearMap_symmSquareProd ϕ,
    fun ψ hψ ↦ ext_symmSquareProd fun x y ↦ Matrix.SymmFrobenius.toMatrix_injective ?_⟩
  rw [hψ x y]; exact (toMatrix_symmSquareLinearMap_symmSquareProd ϕ x y).symm

/-- **Isomorphism of the symmetric square**: for any linear isomorphism
$\phi : \mathcal{V} \simeq \mathbb{R}^\iota$ with finite index type $\iota$, there exists a unique
linear isomorphism $\psi : \mathcal{S}^2(\mathcal{V}) \simeq \mathbb{S}^\iota$ satisfying
$\psi(x \vee y) = \frac{1}{2}\phi(x)\phi(y)^\top + \frac{1}{2}\phi(y)\phi(x)^\top$ for all
$x, y \in \mathcal{V}$. -/
theorem existsUnique_symmSquareIso {ι : Type*} [Finite ι] (ϕ : V ≃ₗ[ℝ] (ι → ℝ)) :
    ∃! ψ : SymmTensor V 2 ≃ₗ[ℝ] Matrix.SymmFrobenius ι,
      ∀ x y : V, (ψ (symmSquareProd x y)).toMatrix =
        (2⁻¹ : ℝ) • (Matrix.vecMulVec (ϕ x) (ϕ y) + Matrix.vecMulVec (ϕ y) (ϕ x)) := by
  refine ⟨symmSquareIso ϕ, toMatrix_symmSquareIso_symmSquareProd ϕ, fun ψ hψ ↦ ?_⟩
  apply LinearEquiv.toLinearMap_inj.mp
  exact (existsUnique_symmSquareLinearMap ϕ).unique hψ (toMatrix_symmSquareIso_symmSquareProd ϕ)

/-- `Fin N` specialization of `existsUnique_symmSquareIso` matching $\mathbb{R}^N$ and
$\mathbb{S}^N$. -/
theorem existsUnique_symmSquareIso_fin {N : ℕ} (ϕ : V ≃ₗ[ℝ] (Fin N → ℝ)) :
    ∃! ψ : SymmTensor V 2 ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin N),
      ∀ x y : V, (ψ (symmSquareProd x y)).toMatrix =
        (2⁻¹ : ℝ) • (Matrix.vecMulVec (ϕ x) (ϕ y) + Matrix.vecMulVec (ϕ y) (ϕ x)) :=
  existsUnique_symmSquareIso ϕ

/-- **Intersection between subspaces**: for subspaces
$\mathcal{L}_1, \mathcal{L}_2, \mathcal{K} \subseteq \mathcal{V}$, if
$\mathcal{L}_1 \cap \mathcal{K} = \{0\}$ and $\mathcal{L}_2 \subseteq \mathcal{K}$, then
$(\mathcal{L}_1 + \mathcal{L}_2) \cap \mathcal{K} = \mathcal{L}_2$. -/
theorem sup_inf_eq_right_of_disjoint {L₁ L₂ K : Submodule ℝ V}
    (hdisj : L₁ ⊓ K = ⊥) (hle : L₂ ≤ K) : (L₁ ⊔ L₂) ⊓ K = L₂ := by
  refine le_antisymm ?_ (le_inf le_sup_right hle)
  rintro x ⟨hx₁₂, hxK⟩
  obtain ⟨l₁, hl₁, l₂, hl₂, rfl⟩ := Submodule.mem_sup.mp hx₁₂
  have hl₁K : l₁ ∈ K := by
    have hsub : l₁ + l₂ - l₂ ∈ K := K.sub_mem hxK (hle hl₂)
    rwa [add_sub_cancel_right] at hsub
  have hl₁0 : l₁ = 0 := (Submodule.mem_bot ℝ).mp (hdisj ▸ ⟨hl₁, hl₁K⟩)
  simpa [hl₁0] using hl₂

end SymmSquareAndSubspaces

end Papers.arxiv_2605_06854
