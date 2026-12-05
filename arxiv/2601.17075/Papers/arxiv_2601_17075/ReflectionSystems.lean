module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayne Waldron, "The quaternionic systems
   of imprimitivity for the reflection groups of rank two", arXiv:2601.17075,
   https://arxiv.org/abs/2601.17075. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.GroupTheory.ComplexReflectionGroup.RootReflection
public import Papers.arxiv_2601_17075.Defs
public import TauCeti.Algebra.Quaternion.ComplexSubfield

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Embeddings, Reflection Systems, and Monomial Reflection Groups

Constructs the canonical embeddings $\mathrm{GL}_2(\mathbb{R}) \hookrightarrow
\mathrm{GL}_2(\mathbb{C}) \hookrightarrow \mathrm{GL}_2(\mathbb{H})$ and the bridge
`complexLinEquivToQuatUnit` from `PaperLib.GroupTheory.ComplexReflectionGroup` linear
equivalences into $\mathrm{GL}_2(\mathbb{H})$, together with reflection systems
($a \circ b = a b^{-1} a$), type-1 and type-2 monomial reflections $M_b$ and $D_h$, imprimitive
monomial reflection groups $\mathcal{G}(\mathcal{L}, \mathcal{H})$, and the imprimitive complex
reflection groups $G(n, p, 2)$.

## Main declarations

* `star_ofComplex`, `matRealToComplex`, `matRealToQuat`, `matComplexToQuat`, `realToComplexGL`,
  `realToQuatGL`, `complexToQuatGL`: canonical matrix and general-linear-group embeddings.
* `complexLinEquivToComplexGL`, `complexLinEquivToQuatUnit`,
  `isUnitarySubgroup_map_complexLinEquivToQuatUnit`: bridge from `ComplexReflectionGroup`.
* `reflOp`, `IsReflectionSystem`, `reflSystemClosure`, `isReflectionSystem_reflSystemClosure`:
  reflection systems under $a \circ b = a b^{-1} a$.
* `swapRefl`, `diagRefl`, `imprimitiveReflGroup`, `imprimitiveReflGroup_mono`,
  `isUnitarySubgroup_imprimitiveReflGroup`, `isIrreducible_imprimitiveReflGroup_of_mem`:
  monomial reflections and imprimitive reflection groups $\mathcal{G}(\mathcal{L}, \mathcal{H})$.
* `rootOfUnity`, `complexImprimitiveGroup`: roots of unity $\omega_n = e^{2\pi i / n}$ and
  $G(n, p, 2) = \mathcal{G}(\{1, \omega_n\}, \{\omega_n^p\})$.

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`):
  - Section 3:
    reflection systems and $\mathcal{G}(\mathcal{L}, \mathcal{H})$.
  - Section 4: $G(n, p, 2)$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix ComplexReflectionGroup

namespace Papers.arxiv_2601_17075

/-! ### 1. Canonical Embeddings $\mathrm{GL}_2(\mathbb{R})$ to $\mathrm{GL}_2(\mathbb{H})$ -/

section Embeddings

/-- `Quaternion.ofComplex` preserves star (conjugation). -/
theorem star_ofComplex (z : ℂ) :
    star (Quaternion.ofComplex z) = Quaternion.ofComplex (star z) := by
  ext <;> simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]

/-- Canonical ring homomorphism $M_2(\mathbb{R}) \to M_2(\mathbb{C})$. -/
noncomputable def matRealToComplex :
    Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ :=
  RingHom.mapMatrix (algebraMap ℝ ℂ)

/-- Canonical ring homomorphism $M_2(\mathbb{R}) \to M_2(\mathbb{H})$. -/
noncomputable def matRealToQuat :
    Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  RingHom.mapMatrix (algebraMap ℝ ℍ[ℝ])

/-- Canonical ring homomorphism $M_2(\mathbb{C}) \to M_2(\mathbb{H})$. -/
noncomputable def matComplexToQuat :
    Matrix (Fin 2) (Fin 2) ℂ →+* Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  RingHom.mapMatrix Quaternion.ofComplex.toRingHom

/-- Canonical group embedding $\mathrm{GL}_2(\mathbb{R}) \hookrightarrow
$\mathrm{GL}_2(\mathbb{C})$. -/
noncomputable def realToComplexGL :
    (Matrix (Fin 2) (Fin 2) ℝ)ˣ →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  Units.map matRealToComplex.toMonoidHom

/-- Canonical group embedding $\mathrm{GL}_2(\mathbb{R}) \hookrightarrow
$\mathrm{GL}_2(\mathbb{H})$. -/
noncomputable def realToQuatGL :
    (Matrix (Fin 2) (Fin 2) ℝ)ˣ →* (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  Units.map matRealToQuat.toMonoidHom

/-- Canonical group embedding $\mathrm{GL}_2(\mathbb{C}) \hookrightarrow
$\mathrm{GL}_2(\mathbb{H})$. -/
noncomputable def complexToQuatGL :
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ →* (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  Units.map matComplexToQuat.toMonoidHom

@[simp] theorem val_realToComplexGL (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    (realToComplexGL g : Matrix (Fin 2) (Fin 2) ℂ) = g.1.map (algebraMap ℝ ℂ) := by rfl

@[simp] theorem val_realToQuatGL (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    (realToQuatGL g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = g.1.map (algebraMap ℝ ℍ[ℝ]) := by rfl

@[simp] theorem val_complexToQuatGL (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
    (complexToQuatGL g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = g.1.map Quaternion.ofComplex := by rfl

/-- The embeddings satisfy `complexToQuatGL ∘ realToComplexGL = realToQuatGL`. -/
theorem complexToQuatGL_comp_realToComplexGL :
    complexToQuatGL.comp realToComplexGL = realToQuatGL := by
  apply MonoidHom.ext; intro g; apply Units.ext; apply Matrix.ext; intro i j
  simp

/-- Canonical group isomorphism $\mathrm{GL}(\mathbb{C}^2) \to \mathrm{GL}_2(\mathbb{C})$ via
standard coordinates (`LinearMap.toMatrix'`). -/
noncomputable def complexLinEquivToComplexGL :
    ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  toFun g :=
    { val := LinearMap.toMatrix' g.toLinearMap
      inv := LinearMap.toMatrix' g.symm.toLinearMap
      val_inv := by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe,
        LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
      inv_val := by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe,
        LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id] }
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by
    change LinearMap.toMatrix' (g.toLinearMap.comp h.toLinearMap) =
      LinearMap.toMatrix' g.toLinearMap * LinearMap.toMatrix' h.toLinearMap
    rw [LinearMap.toMatrix'_comp])

@[simp] theorem val_complexLinEquivToComplexGL (g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    (complexLinEquivToComplexGL g : Matrix (Fin 2) (Fin 2) ℂ) =
      LinearMap.toMatrix' g.toLinearMap := by rfl

/-- Canonical embedding of `PaperLib.GroupTheory.ComplexReflectionGroup` automorphisms
$\mathrm{GL}(\mathbb{C}^2)$ into $\mathrm{GL}_2(\mathbb{H})$. -/
noncomputable def complexLinEquivToQuatUnit :
    ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) →* (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  complexToQuatGL.comp complexLinEquivToComplexGL

@[simp] theorem val_complexLinEquivToQuatUnit (g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    (complexLinEquivToQuatUnit g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) =
      (LinearMap.toMatrix' g.toLinearMap).map Quaternion.ofComplex := by rfl

/-- `complexLinEquivToComplexGL` sends unitary linear equivalences on $\mathbb{C}^2$ to unitary
complex matrices. -/
theorem complexLinEquivToComplexGL_mem_unitary {g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hg : g.IsUnitary) :
    (complexLinEquivToComplexGL g).1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  have hinner : ∀ i j : Fin 2,
      ∑ k : Fin 2, star (LinearMap.toMatrix' g.toLinearMap k i) *
        LinearMap.toMatrix' g.toLinearMap k j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    intro i j
    have h := hg (Pi.single i 1) (Pi.single j 1)
    rw [ComplexReflectionGroup.inner_fin_apply, ComplexReflectionGroup.inner_fin_apply] at h
    have heval (m k : Fin 2) : g (Pi.single m 1) k = LinearMap.toMatrix' g.toLinearMap k m := by
      simp [LinearMap.toMatrix'_apply]
    simp_rw [heval] at h
    convert h using 1
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  have h1 : (LinearMap.toMatrix' g.toLinearMap)ᴴ * LinearMap.toMatrix' g.toLinearMap = 1 := by
    ext i j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hinner i j
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, val_complexLinEquivToComplexGL]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- `matComplexToQuat` preserves `unitary`. -/
theorem matComplexToQuat_mem_unitary {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    matComplexToQuat A ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hstar : (matComplexToQuat A)ᴴ = matComplexToQuat Aᴴ := by
    apply Matrix.ext; intro i j
    simp only [Matrix.conjTranspose_apply, matComplexToQuat, RingHom.mapMatrix_apply,
      Matrix.map_apply]
    exact star_ofComplex (A j i)
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hstar, ← map_mul, ← map_mul,
    unitary_conjTranspose_mul hA, unitary_mul_conjTranspose hA, map_one]
  exact ⟨rfl, rfl⟩

/-- `matRealToQuat` preserves `unitary`. -/
theorem matRealToQuat_mem_unitary {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ)) :
    matRealToQuat A ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hstar : (matRealToQuat A)ᴴ = matRealToQuat Aᴴ := by
    apply Matrix.ext; intro i j; simp [matRealToQuat]
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hstar, ← map_mul, ← map_mul,
    unitary_conjTranspose_mul hA, unitary_mul_conjTranspose hA, map_one]
  exact ⟨rfl, rfl⟩

/-- `complexLinEquivToQuatUnit` sends unitary `ComplexReflectionGroup` subgroups to unitary
quaternionic matrix subgroups. -/
theorem isUnitarySubgroup_map_complexLinEquivToQuatUnit
    {G : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))}
    (hG : ∀ g ∈ G, g.IsUnitary) :
    IsUnitarySubgroup (G.map complexLinEquivToQuatUnit) := by
  rintro _ ⟨g, hg, rfl⟩
  exact matComplexToQuat_mem_unitary (complexLinEquivToComplexGL_mem_unitary (hG g hg))

end Embeddings

/-! ### 2. Reflection Systems and Imprimitive Reflection Groups -/

section ReflectionSystems

/-- Binary reflection-system operation $a \circ b := a b^{-1} a$ on $\mathbb{H}$. -/
noncomputable def reflOp (a b : ℍ[ℝ]) : ℍ[ℝ] := a * b⁻¹ * a

theorem reflOp_def (a b : ℍ[ℝ]) : reflOp a b = a * b⁻¹ * a := by rfl

/-- On unit quaternions, `a ∘ b = a * star b * a`. -/
theorem reflOp_unitary (a b : unitary ℍ[ℝ]) :
    reflOp (a : ℍ[ℝ]) (b : ℍ[ℝ]) = (a : ℍ[ℝ]) * star (b : ℍ[ℝ]) * (a : ℍ[ℝ]) := by
  rw [reflOp_def]
  have hinv : (b : ℍ[ℝ])⁻¹ = star (b : ℍ[ℝ]) := inv_eq_of_mul_eq_one_right b.2.2
  rw [hinv]

/-- A **reflection system** is a subset of unit quaternions closed under `a ∘ b = a b⁻¹ a`. -/
def IsReflectionSystem (L : Set ℍ[ℝ]) : Prop :=
  (∀ b ∈ L, b ∈ unitary ℍ[ℝ]) ∧ ∀ a ∈ L, ∀ b ∈ L, reflOp a b ∈ L

/-- Inductive closure of a set `S` of quaternions under `reflOp`. -/
inductive reflSystemClosure (S : Set ℍ[ℝ]) : ℍ[ℝ] → Prop where
  | of {x : ℍ[ℝ]} : x ∈ S → reflSystemClosure S x
  | op {a b : ℍ[ℝ]} : reflSystemClosure S a → reflSystemClosure S b →
      reflSystemClosure S (reflOp a b)

theorem subset_reflSystemClosure (S : Set ℍ[ℝ]) : S ⊆ {x | reflSystemClosure S x} :=
  fun _ h ↦ reflSystemClosure.of h

theorem isReflectionSystem_reflSystemClosure {S : Set ℍ[ℝ]} (hS : ∀ b ∈ S, b ∈ unitary ℍ[ℝ]) :
    IsReflectionSystem {x | reflSystemClosure S x} := by
  refine ⟨fun b hb ↦ ?_, fun a ha b hb ↦ reflSystemClosure.op ha hb⟩
  induction hb with
  | of hx => exact hS _ hx
  | op _ _ iha ihb =>
    rw [reflOp_unitary ⟨_, iha⟩ ⟨_, ihb⟩]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ iha (Unitary.star_mem ihb)) iha

/-- Type-1 monomial reflection $M_b = \begin{pmatrix} 0 & b \\ \overline{b} & 0 \end{pmatrix}$
for a unit quaternion $b \in \mathrm{unitary}(\mathbb{H})$. -/
def swapRefl (b : unitary ℍ[ℝ]) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  unitOfUnitary (mat2 0 (b : ℍ[ℝ]) (star (b : ℍ[ℝ])) 0) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_conjTranspose, mat2_mul, mat2_one]
    simp [b.2.1, b.2.2])

@[simp] theorem val_swapRefl (b : unitary ℍ[ℝ]) :
    (swapRefl b : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = mat2 0 (b : ℍ[ℝ]) (star (b : ℍ[ℝ])) 0 := by rfl

@[simp] theorem swapRefl_mul_self (b : unitary ℍ[ℝ]) : swapRefl b * swapRefl b = 1 :=
  Units.ext (by simp [mat2_one, b.2.1, b.2.2])

@[simp] theorem swapRefl_inv (b : unitary ℍ[ℝ]) : (swapRefl b)⁻¹ = swapRefl b :=
  inv_eq_of_mul_eq_one_right (swapRefl_mul_self b)

theorem swapRefl_mem_unitary (b : unitary ℍ[ℝ]) :
    (swapRefl b).1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, val_swapRefl, mat2_conjTranspose, mat2_mul,
    mat2_one]
  simp [b.2.1, b.2.2]

/-- Conjugating `swapRefl b` by `swapRefl a` yields `swapRefl (a * b⁻¹ * a)`. -/
theorem swapRefl_conj_swapRefl (a b : unitary ℍ[ℝ]) :
    swapRefl a * swapRefl b * (swapRefl a)⁻¹ = swapRefl (a * b⁻¹ * a) := by
  apply Units.ext
  rw [swapRefl_inv]
  simp only [Units.val_mul, val_swapRefl, mat2_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
    Unitary.coe_star]
  refine mat2_ext (by simp) (by simp [mul_assoc]) (by simp [star_mul, mul_assoc]) (by simp)

/-- Type-2 diagonal monomial reflection $D_h = \begin{pmatrix} h & 0 \\ 0 & 1 \end{pmatrix}$
for a unit quaternion $h \in \mathrm{unitary}(\mathbb{H})$. -/
def diagRefl (h : unitary ℍ[ℝ]) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  unitOfUnitary (mat2 (h : ℍ[ℝ]) 0 0 1) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_conjTranspose, mat2_mul, mat2_one]
    simp [h.2.1, h.2.2])

@[simp] theorem val_diagRefl (h : unitary ℍ[ℝ]) :
    (diagRefl h : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = mat2 (h : ℍ[ℝ]) 0 0 1 := by rfl

@[simp] theorem diagRefl_one : diagRefl (1 : unitary ℍ[ℝ]) = 1 :=
  Units.ext (by simp [mat2_one])

theorem diagRefl_mul (h₁ h₂ : unitary ℍ[ℝ]) :
    diagRefl (h₁ * h₂) = diagRefl h₁ * diagRefl h₂ :=
  Units.ext (by simp)

theorem diagRefl_mem_unitary (h : unitary ℍ[ℝ]) :
    (diagRefl h).1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, val_diagRefl, mat2_conjTranspose, mat2_mul,
    mat2_one]
  simp [h.2.1, h.2.2]

/-- The imprimitive monomial reflection group $\mathcal{G}(\mathcal{L}, \mathcal{H})$ generated
by `swapRefl '' L` and `diagRefl '' H` (Eq. `G(K,L,H)defn`). -/
def imprimitiveReflGroup (L H : Set (unitary ℍ[ℝ])) :
    Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  Subgroup.closure ((swapRefl '' L) ∪ (diagRefl '' H))

theorem imprimitiveReflGroup_def (L H : Set (unitary ℍ[ℝ])) :
    imprimitiveReflGroup L H = Subgroup.closure ((swapRefl '' L) ∪ (diagRefl '' H)) := by rfl

/-- Monotonicity of $\mathcal{G}(\mathcal{L}, \mathcal{H})$ in $\mathcal{L}$ and $\mathcal{H}$
(Eq. `GKLHsinclusion`). -/
theorem imprimitiveReflGroup_mono {L₁ L₂ H₁ H₂ : Set (unitary ℍ[ℝ])}
    (hL : L₁ ⊆ L₂) (hH : H₁ ⊆ H₂) :
    imprimitiveReflGroup L₁ H₁ ≤ imprimitiveReflGroup L₂ H₂ :=
  Subgroup.closure_mono (Set.union_subset_union (Set.image_mono hL) (Set.image_mono hH))

/-- Every imprimitive reflection group $\mathcal{G}(\mathcal{L}, \mathcal{H})$ is unitary. -/
theorem isUnitarySubgroup_imprimitiveReflGroup (L H : Set (unitary ℍ[ℝ])) :
    IsUnitarySubgroup (imprimitiveReflGroup L H) := by
  rw [imprimitiveReflGroup_def, isUnitarySubgroup_closure_iff]
  rintro g (⟨b, _, rfl⟩ | ⟨h, _, rfl⟩)
  · exact swapRefl_mem_unitary b
  · exact diagRefl_mem_unitary h

/-- If $1 \in \mathcal{L}$ and there exists $\beta \in \mathcal{L}$ with $\beta \neq \pm 1$, then
$\mathcal{G}(\mathcal{L}, \mathcal{H})$ is irreducible over $\mathbb{H}$. -/
theorem isIrreducible_imprimitiveReflGroup_of_mem {L H : Set (unitary ℍ[ℝ])}
    (h1 : (1 : unitary ℍ[ℝ]) ∈ L) {b : unitary ℍ[ℝ]} (hb : b ∈ L)
    (hb1 : (b : ℍ[ℝ]) ≠ 1) (hbneg : (b : ℍ[ℝ]) ≠ -1) :
    IsIrreducible (imprimitiveReflGroup L H) := by
  intro V hV
  by_cases hbot : V = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hm1 : swapRefl (1 : unitary ℍ[ℝ]) ∈ imprimitiveReflGroup L H :=
    Subgroup.subset_closure (Or.inl ⟨1, h1, rfl⟩)
  have hmb : swapRefl b ∈ imprimitiveReflGroup L H :=
    Subgroup.subset_closure (Or.inl ⟨b, hb, rfl⟩)
  have hM1 : ∀ w ∈ V, ![w 1, w 0] ∈ V := fun w hw ↦ by
    have h := hV (swapRefl 1) hm1 ⟨w, hw, rfl⟩
    simpa [val_swapRefl] using h
  have hMb : ∀ w ∈ V, ![(b : ℍ[ℝ]) * w 1, star (b : ℍ[ℝ]) * w 0] ∈ V := fun w hw ↦ by
    have h := hV (swapRefl b) hmb ⟨w, hw, rfl⟩
    simpa [val_swapRefl] using h
  have he_mem : (![1, 0] : Fin 2 → ℍ[ℝ]) ∈ V → V = ⊤ := fun he0 ↦ by
    have he1 : (![0, 1] : Fin 2 → ℍ[ℝ]) ∈ V := hM1 _ he0
    rw [eq_top_iff]; intro x _
    have hx : x = MulOpposite.op (x 0) • (![1, 0] : Fin 2 → ℍ[ℝ]) +
        MulOpposite.op (x 1) • (![0, 1] : Fin 2 → ℍ[ℝ]) :=
      vec2_ext (by simp) (by simp)
    rw [hx]; exact V.add_mem (V.smul_mem _ he0) (V.smul_mem _ he1)
  by_cases hv1 : v 1 = 0
  · have hv0' : v 0 ≠ 0 := fun h ↦ hv0 (vec2_ext h hv1)
    apply he_mem
    have hsc : MulOpposite.op (v 0)⁻¹ • v = ![1, 0] :=
      vec2_ext (by simp [hv0']) (by simp [hv1])
    exact hsc ▸ V.smul_mem _ hv
  · by_cases hv0' : v 0 = 0
    · apply he_mem
      have hsc : MulOpposite.op (v 1)⁻¹ • (![v 1, v 0] : Fin 2 → ℍ[ℝ]) = ![1, 0] :=
        vec2_ext (by simp [hv1]) (by simp [hv0'])
      exact hsc ▸ V.smul_mem _ (hM1 v hv)
    · let q : ℍ[ℝ] := v 1 * (v 0)⁻¹
      have hw : (![1, q] : Fin 2 → ℍ[ℝ]) ∈ V := by
        have hsc : MulOpposite.op (v 0)⁻¹ • v = ![1, q] :=
          vec2_ext (by simp [hv0']) (by simp [q])
        exact hsc ▸ V.smul_mem _ hv
      have h1_mem : (![q, 1] : Fin 2 → ℍ[ℝ]) ∈ V := hM1 _ hw
      by_cases hqsq : q * q = 1
      · have hqpm : q = 1 ∨ q = -1 := by
          have : (q - 1) * (q + 1) = 0 := by rw [sub_mul, mul_add, one_mul, mul_one, hqsq]; abel
          rcases mul_eq_zero.mp this with h | h
          · exact Or.inl (sub_eq_zero.mp h)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h)
        have hmbw := hMb _ hw
        have hdiff : (![0, star (b : ℍ[ℝ]) - q * ((b : ℍ[ℝ]) * q)] : Fin 2 → ℍ[ℝ]) ∈ V := by
          have hsub := V.sub_mem hmbw (V.smul_mem (MulOpposite.op ((b : ℍ[ℝ]) * q)) hw)
          convert hsub using 1
          refine vec2_ext (by simp) (by simp)
        have hnz : star (b : ℍ[ℝ]) - q * ((b : ℍ[ℝ]) * q) ≠ 0 := by
          intro hzero
          have hsb : star (b : ℍ[ℝ]) = (b : ℍ[ℝ]) := by
            rcases hqpm with hq1 | hqm1
            · rw [hq1, mul_one, one_mul] at hzero; exact sub_eq_zero.mp hzero
            · simp only [hqm1, mul_neg, neg_mul, mul_one, one_mul, neg_neg] at hzero
              exact sub_eq_zero.mp hzero
          have hbsq : (b : ℍ[ℝ]) * (b : ℍ[ℝ]) = 1 := by
            have := b.2.1; rwa [hsb] at this
          have : ((b : ℍ[ℝ]) - 1) * ((b : ℍ[ℝ]) + 1) = 0 := by
            rw [sub_mul, mul_add, one_mul, mul_one, hbsq]; abel
          rcases mul_eq_zero.mp this with h | h
          · exact hb1 (sub_eq_zero.mp h)
          · exact hbneg (eq_neg_of_add_eq_zero_left h)
        apply he_mem
        have he1 : (![0, 1] : Fin 2 → ℍ[ℝ]) ∈ V := by
          have hsc : MulOpposite.op (star (b : ℍ[ℝ]) - q * ((b : ℍ[ℝ]) * q))⁻¹ •
              (![0, star (b : ℍ[ℝ]) - q * ((b : ℍ[ℝ]) * q)] : Fin 2 → ℍ[ℝ]) = ![0, 1] :=
            vec2_ext (by simp) (by simp [hnz])
          exact hsc ▸ V.smul_mem _ hdiff
        exact hM1 _ he1
      · have hdiff : (![0, q * q - 1] : Fin 2 → ℍ[ℝ]) ∈ V := by
          have hsub := V.sub_mem (V.smul_mem (MulOpposite.op q) hw) h1_mem
          convert hsub using 1
          refine vec2_ext (by simp) (by simp)
        have hnz : q * q - 1 ≠ 0 := sub_ne_zero.mpr hqsq
        apply he_mem
        have he1 : (![0, 1] : Fin 2 → ℍ[ℝ]) ∈ V := by
          have hsc : MulOpposite.op (q * q - 1)⁻¹ • (![0, q * q - 1] : Fin 2 → ℍ[ℝ]) =
              ![0, 1] :=
            vec2_ext (by simp) (by simp [hnz])
          exact hsc ▸ V.smul_mem _ hdiff
        exact hM1 _ he1

/-- The $n$-th root of unity
$\omega_n = \cos(2\pi/n) + \sin(2\pi/n) i \in \mathrm{unitary}(\mathbb{H})$. -/
noncomputable def rootOfUnity (n : ℕ) : unitary ℍ[ℝ] :=
  ⟨⟨Real.cos (2 * Real.pi / n), Real.sin (2 * Real.pi / n), 0, 0⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def']; linarith [Real.cos_sq_add_sin_sq (2 * Real.pi / n)])⟩

@[simp] theorem coe_rootOfUnity (n : ℕ) :
    (rootOfUnity n : ℍ[ℝ]) = ⟨Real.cos (2 * Real.pi / n), Real.sin (2 * Real.pi / n), 0, 0⟩ := by
  rfl

/-- `rootOfUnity n` equals the square of `Quaternion.binaryDihedralUnitaryRotation n`. -/
theorem rootOfUnity_eq_binaryDihedralUnitaryRotation_sq (n : ℕ) :
    rootOfUnity n = Quaternion.binaryDihedralUnitaryRotation n ^ 2 := by
  apply Subtype.ext
  rw [sq, Submonoid.coe_mul, Quaternion.coe_binaryDihedralUnitaryRotation, coe_rootOfUnity]
  have h2 : 2 * Real.pi / n = 2 * (Real.pi / n) := by ring
  ext <;> simp [h2, Real.cos_two_mul', Real.sin_two_mul] <;> ring

/-- `rootOfUnity (2 * n)` equals `Quaternion.binaryDihedralUnitaryRotation n`. -/
theorem rootOfUnity_two_mul (n : ℕ) :
    rootOfUnity (2 * n) = Quaternion.binaryDihedralUnitaryRotation n := by
  apply Subtype.ext
  rw [coe_rootOfUnity, Quaternion.coe_binaryDihedralUnitaryRotation]
  have h : 2 * Real.pi / ((2 * n : ℕ) : ℝ) = Real.pi / (n : ℝ) := by
    push_cast; field_simp
  rw [h]

/-- Power formula for `rootOfUnity n` in coordinates. -/
theorem coe_rootOfUnity_pow (n k : ℕ) :
    ((rootOfUnity n ^ k : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      ⟨Real.cos (k * (2 * Real.pi / n)), Real.sin (k * (2 * Real.pi / n)), 0, 0⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, Submonoid.coe_mul, ih, coe_rootOfUnity]
    ext <;> simp [Nat.cast_add, add_mul, Real.cos_add, Real.sin_add] <;> ring

/-- The imprimitive complex reflection group
$G(n, p, 2) = \mathcal{G}(\{1, \omega_n\}, \{\omega_n^p\})$ embedded in
$\mathrm{GL}_2(\mathbb{H})$ (Eq. `Gnp2defn`). -/
noncomputable def complexImprimitiveGroup (n p : ℕ) :
    Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, rootOfUnity n} {rootOfUnity n ^ p}

theorem complexImprimitiveGroup_def (n p : ℕ) :
    complexImprimitiveGroup n p = imprimitiveReflGroup {1, rootOfUnity n} {rootOfUnity n ^ p} := by
  rfl

end ReflectionSystems

end Papers.arxiv_2601_17075
end
