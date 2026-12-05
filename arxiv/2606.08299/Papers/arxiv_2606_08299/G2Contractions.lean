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

public import Papers.arxiv_2606_08299.StructureOperator
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# $G_2$-Equivariant Contractions on $\mathrm{End}(V)$

Defines the basis-free contraction operators $\varphi\lrcorner A$ (`crossContract`) and
$\psi\lrcorner A$ (`psiContract`) on $\mathrm{End}(V)$, the imaginary endomorphism projection
`imagEndPart`, the $G_2$-conjugation action `conjG2`, and proves the Bryant endomorphism identity
$J_{\varphi\lrcorner A} = A - A^* + \psi\lrcorner A$.

## Main declarations

- `Papers.arxiv_2606_08299.crossEndLM`: linear map `u ↦ crossEnd iso u`.
- `Papers.arxiv_2606_08299.crossContract`: basis-free contraction
  $A \mapsto \sum_i e_i \times A e_i$.
- `Papers.arxiv_2606_08299.psiContract`: basis-free coassociative contraction $\psi\lrcorner A$.
- `Papers.arxiv_2606_08299.crossEnd_crossContract`: Bryant contraction identity.
- `Papers.arxiv_2606_08299.imagEndPart`,
  `Papers.arxiv_2606_08299.eq_tensorOfReal_add_tensorOfEnd`:
  splitting $W = 1 \otimes V \oplus \mathrm{tensorOfEnd}(\mathrm{End}(V))$.
- `Papers.arxiv_2606_08299.conjG2`: $G_2$ conjugation action on $\mathrm{End}(V)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08299

open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal SpecialHolonomy
open scoped InnerProductSpace TensorProduct

section Contractions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `ℝ`-linear map packaging `crossEnd iso`. -/
def crossEndLM (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : V →ₗ[ℝ] (V →ₗ[ℝ] V) where
  toFun := crossEnd iso
  map_add' := crossEnd_add_left iso
  map_smul' := crossEnd_smul_left iso

@[simp] theorem crossEndLM_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) :
    crossEndLM iso u = crossEnd iso u := by rfl

@[simp] theorem crossEnd_zero_left (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    crossEnd iso 0 = 0 := by
  ext v; simp

private def imagCrossEval (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : octW V →ₗ[ℝ] V :=
  TensorProduct.lift
    { toFun := fun x ↦ crossEnd iso (iso.symm (octImagPart x))
      map_add' := fun x₁ x₂ ↦ by simp [crossEnd_add_left]
      map_smul' := fun r x ↦ by simp [crossEnd_smul_left] }

private theorem imagCrossEval_tmul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (x : DivisionOctonionReal)
    (v : V) :
    imagCrossEval iso (x ⊗ₜ[ℝ] v) = crossEnd iso (iso.symm (octImagPart x)) v := by rfl

/-- Cross-product contraction $A \mapsto \sum_i e_i \times A(e_i)$ on $\mathrm{End}(V)$, defined
via `fanoBasis.map iso.symm` and proved basis-independent in `crossContract_eq_sum_of_basis`. -/
def crossContract (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : (V →ₗ[ℝ] V) →ₗ[ℝ] V :=
  imagCrossEval iso ∘ₗ tensorOfEndLM iso

theorem crossContract_def (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    crossContract iso A =
      ∑ i : Fin 7, crossEnd iso (fanoBasis.map iso.symm i) (A (fanoBasis.map iso.symm i)) := by
  simp only [crossContract, LinearMap.comp_apply, tensorOfEndLM_apply, tensorOfEnd_def, map_sum,
    imagCrossEval_tmul, octImagPart_coe, iso.symm_apply_apply]

/-- Basis independence of `crossContract iso`: the sum $\sum_i f_i \times A(f_i)$ is the same
for every finite orthonormal basis `f` of `V`. -/
theorem crossContract_eq_sum_of_basis (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (A : V →ₗ[ℝ] V) :
    crossContract iso A = ∑ i : ι, crossEnd iso (f i) (A (f i)) := by
  simp only [crossContract, LinearMap.comp_apply, tensorOfEndLM_apply,
    tensorOfEnd_eq_sum_of_basis iso f A, map_sum, imagCrossEval_tmul, octImagPart_coe,
    iso.symm_apply_apply]

theorem inner_crossContract (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (A : V →ₗ[ℝ] V) (u : V) :
    ⟪crossContract iso A, u⟫_ℝ = ∑ i : ι, ⟪crossEnd iso u (f i), A (f i)⟫_ℝ := by
  rw [crossContract_eq_sum_of_basis iso f A, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [crossEnd_apply, ← iso.inner_map_map, iso.apply_symm_apply]
  exact inner_imaginaryCross_rotate (iso u) (iso (f i)) (iso (A (f i)))

private def imagPsiEval (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : octW V →ₗ[ℝ] (V →ₗ[ℝ] V) :=
  let e := fanoBasis.map iso.symm
  TensorProduct.lift <| LinearMap.mk₂ ℝ
    (fun x v ↦
      { toFun := fun y ↦
          ∑ j : Fin 7, coassociativeForm (iso y) (iso (e j)) (octImagPart x) (iso v) • e j
        map_add' := fun _ _ ↦ by
          simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.smul_sum, smul_smul] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, Finset.smul_sum, smul_smul])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, Finset.smul_sum, smul_smul])

private theorem inner_imagPsiEval_tmul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (x : DivisionOctonionReal) (v y z : V) :
    ⟪imagPsiEval iso (x ⊗ₜ[ℝ] v) y, z⟫_ℝ =
      coassociativeForm (iso y) (iso z) (octImagPart x) (iso v) := by
  let e := fanoBasis.map iso.symm
  change ⟪∑ j : Fin 7, coassociativeForm (iso y) (iso (e j)) (octImagPart x) (iso v) • e j,
    z⟫_ℝ = _
  rw [sum_inner]
  have hterm (j : Fin 7) :
      ⟪coassociativeForm (iso y) (iso (e j)) (octImagPart x) (iso v) • e j, z⟫_ℝ =
        coassociativeForm (iso y) (⟪e j, z⟫_ℝ • iso (e j)) (octImagPart x) (iso v) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; rw [real_inner_smul_left, mul_comm]
  simp_rw [hterm, ← LinearMap.sum_apply, ← map_sum, ← map_smul, ← map_sum, e.sum_repr' z]

/-- Coassociative contraction $\psi$-hook on $\mathrm{End}(V)$, characterized by
$\langle (\psi\lrcorner A)(x), y \rangle = \sum_i \psi(x, y, e_i, A e_i)$. -/
def psiContract (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : (V →ₗ[ℝ] V) →ₗ[ℝ] (V →ₗ[ℝ] V) :=
  imagPsiEval iso ∘ₗ tensorOfEndLM iso

/-- Basis-independent inner product formula for `psiContract`:
$\langle \psi\lrcorner A (x), y \rangle = \sum_i \psi(x, y, f_i, A f_i)$. -/
theorem inner_psiContract_eq_sum (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (A : V →ₗ[ℝ] V) (x y : V) :
    ⟪psiContract iso A x, y⟫_ℝ =
      ∑ i : ι, coassociativeForm (iso x) (iso y) (iso (f i)) (iso (A (f i))) := by
  simp only [psiContract, LinearMap.comp_apply, tensorOfEndLM_apply,
    tensorOfEnd_eq_sum_of_basis iso f A, map_sum, LinearMap.sum_apply, sum_inner,
    inner_imagPsiEval_tmul, octImagPart_coe]

theorem inner_psiContract_skew (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) (x y : V) :
    ⟪psiContract iso A x, y⟫_ℝ = -⟪x, psiContract iso A y⟫_ℝ := by
  let e := fanoBasis.map iso.symm
  nth_rw 2 [real_inner_comm]
  rw [inner_psiContract_eq_sum iso e, inner_psiContract_eq_sum iso e, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coassociativeForm_swap_first]

private theorem inner_crossEnd_eq_associative (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u x y : V) :
    ⟪crossEnd iso u x, y⟫_ℝ = associativeForm (iso u).1 (iso x).1 (iso y).1 := by
  rw [crossEnd_apply, ← iso.inner_map_map, iso.apply_symm_apply, inner_eq_imaginaryForm,
    coe_imaginaryCross, ← associativeForm_apply]

/-- Algebraic Bryant contraction identity on endomorphisms: for every $A : V \to_{\mathbb{R}} V$,
$J_{\varphi\lrcorner A} = A - A^* + \psi\lrcorner A$. -/
theorem crossEnd_crossContract (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
    crossEnd iso (crossContract iso A) = A - LinearMap.adjoint A + psiContract iso A := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  let e := fanoBasis.map iso.symm
  refine LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [LinearMap.add_apply, LinearMap.sub_apply, inner_add_left, inner_sub_left,
    LinearMap.adjoint_inner_left, inner_psiContract_eq_sum iso e, crossContract_def,
    ← crossEndLM_apply]
  change ⟪(crossEndLM iso (∑ i : Fin 7, crossEnd iso (e i) (A (e i)))) x, y⟫_ℝ = _
  rw [map_sum, LinearMap.sum_apply, sum_inner]
  have hterm (i : Fin 7) :
      ⟪crossEndLM iso (crossEnd iso (e i) (A (e i))) x, y⟫_ℝ =
        ⟪e i, x⟫_ℝ * ⟪A (e i), y⟫_ℝ - ⟪e i, y⟫_ℝ * ⟪A (e i), x⟫_ℝ +
          coassociativeForm (iso x) (iso y) (iso (e i)) (iso (A (e i))) := by
    rw [crossEndLM_apply, inner_crossEnd_eq_associative, crossEnd_apply, iso.apply_symm_apply,
      coe_imaginaryCross, associativeForm_rotate, associativeForm_rotate, associativeForm_apply,
      ← coe_imaginaryCross, ← coe_imaginaryCross,
      ← inner_eq_imaginaryForm_of_mem (imaginaryCross (iso (e i)) (iso (A (e i)))).2,
      ← Submodule.coe_inner, inner_imaginaryCross_imaginaryCross, iso.inner_map_map,
      iso.inner_map_map, iso.inner_map_map, iso.inner_map_map, real_inner_comm x (e i),
      real_inner_comm y (e i), real_inner_comm x (A (e i)), real_inner_comm y (A (e i)),
      mul_comm ⟪x, A (e i)⟫_ℝ ⟪y, e i⟫_ℝ]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ i : Fin 7, ⟪e i, x⟫_ℝ * ⟪A (e i), y⟫_ℝ = ⟪A x, y⟫_ℝ := by
    conv_rhs => rw [← e.sum_repr' x]
    simp_rw [map_sum, map_smul, sum_inner, real_inner_smul_left]
  have hs2 : ∑ i : Fin 7, ⟪e i, y⟫_ℝ * ⟪A (e i), x⟫_ℝ = ⟪x, A y⟫_ℝ := by
    conv_rhs => rw [← e.sum_repr' y]
    simp_rw [map_sum, map_smul, inner_sum, real_inner_smul_right, real_inner_comm x]
  rw [hs1, hs2]

@[simp] theorem crossContract_id (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    crossContract iso (LinearMap.id : V →ₗ[ℝ] V) = 0 := by rw [crossContract_def]; simp

@[simp] theorem psiContract_id (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    psiContract iso (LinearMap.id : V →ₗ[ℝ] V) = 0 := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  have h := crossEnd_crossContract iso (LinearMap.id : V →ₗ[ℝ] V); dsimp only at h
  rw [crossContract_id, crossEnd_zero_left, LinearMap.IsSymmetric.id.adjoint_eq, sub_self,
    zero_add] at h
  exact h.symm

@[simp] theorem crossContract_crossEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) :
    crossContract iso (crossEnd iso u) = (6 : ℝ) • u := by
  let e := fanoBasis.map iso.symm
  rw [crossContract_def]
  change ∑ i : Fin 7, crossEnd iso (e i) (crossEnd iso u (e i)) = (6 : ℝ) • u
  have hterm (i : Fin 7) :
      crossEnd iso (e i) (crossEnd iso u (e i)) = u - ⟪e i, u⟫_ℝ • e i := by
    rw [crossEnd_swap iso u (e i), map_neg, crossEnd_comp_crossEnd, e.orthonormal.1 i, one_pow,
      one_smul, neg_sub]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  change (7 : ℕ) • u - ∑ i : Fin 7, ⟪e i, u⟫_ℝ • e i = (6 : ℝ) • u
  rw [e.sum_repr' u]; module

@[simp] theorem psiContract_crossEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) :
    psiContract iso (crossEnd iso u) = (4 : ℝ) • crossEnd iso u := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  have hadj : -crossEnd iso u = LinearMap.adjoint (crossEnd iso u) :=
    (LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ by
      rw [LinearMap.neg_apply, inner_neg_left, inner_crossEnd_skew, neg_neg, real_inner_comm]
  have h := crossEnd_crossContract iso (crossEnd iso u); dsimp only at h
  rw [crossContract_crossEnd, crossEnd_smul_left, ← hadj, sub_neg_eq_add] at h
  ext v; have hv := LinearMap.congr_fun h v
  simp only [LinearMap.add_apply, LinearMap.smul_apply] at hv ⊢
  calc psiContract iso (crossEnd iso u) v
      = (crossEnd iso u v + crossEnd iso u v + psiContract iso (crossEnd iso u) v) -
          (2 : ℝ) • crossEnd iso u v := by module
    _ = (4 : ℝ) • crossEnd iso u v := by rw [← hv]; module

theorem crossContract_of_isSymmetric (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {A : V →ₗ[ℝ] V}
    (hA : A.IsSymmetric) : crossContract iso A = 0 := by
  let e := fanoBasis.map iso.symm
  have hdouble :
      crossContract iso A =
        ∑ i : Fin 7, ∑ j : Fin 7, ⟪e j, A (e i)⟫_ℝ • crossEnd iso (e i) (e j) := by
    rw [crossContract_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change crossEnd iso (e i) (A (e i)) = _
    nth_rw 1 [← e.sum_repr' (A (e i))]; simp only [map_sum, map_smul]
  have hneg : crossContract iso A = -crossContract iso A := by
    conv_lhs => rw [hdouble, Finset.sum_comm]
    rw [hdouble, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [crossEnd_swap iso (e i) (e j), smul_neg, real_inner_comm (A (e i)) (e j), hA (e i) (e j)]
  have h2 : (2 : ℝ) • crossContract iso A = 0 := by
    rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem psiContract_of_isSymmetric (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {A : V →ₗ[ℝ] V}
    (hA : A.IsSymmetric) : psiContract iso A = 0 := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  have h := crossEnd_crossContract iso A; dsimp only at h
  rw [crossContract_of_isSymmetric iso hA, crossEnd_zero_left, hA.adjoint_eq, sub_self,
    zero_add] at h
  exact h.symm

/-- Imaginary endomorphism part of $w \in W$ such that
$w = 1 \otimes \mathrm{re}(w) + \mathrm{tensorOfEnd}(A_{\mathrm{im}}(w))$. -/
def imagEndPart (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : octW V →ₗ[ℝ] (V →ₗ[ℝ] V) :=
  TensorProduct.lift <| LinearMap.mk₂ ℝ
    (fun x v ↦ (innerₛₗ ℝ (iso.symm (octImagPart x))).smulRight v)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_smul])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, smul_smul])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add])
    (fun r _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]
      exact smul_comm _ r _)

@[simp] theorem imagEndPart_tmul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (x : DivisionOctonionReal) (v : V) :
    imagEndPart iso (x ⊗ₜ[ℝ] v) = (innerₛₗ ℝ (iso.symm (octImagPart x))).smulRight v := by rfl

@[simp] theorem imagEndPart_tensorOfReal (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (v : V) :
    imagEndPart iso (tensorOfReal v) = 0 := by
  rw [tensorOfReal_def, imagEndPart_tmul, octImagPart_one, map_zero]; ext; simp

theorem eq_tensorOfReal_add_tensorOfEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    w = tensorOfReal (realPart V w) + tensorOfEnd iso (imagEndPart iso w) := by
  refine w.inductionOn (fun x v ↦ ?_) fun w₁ w₂ h₁ h₂ ↦ ?_
  · rw [realPart_tmul, imagEndPart_tmul, tensorOfEnd_rankOne, iso.apply_symm_apply,
      tensorOfReal_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      ← TensorProduct.add_tmul]
    simp
  · simp only [map_add, tensorOfReal_add, tensorOfEnd_add]; rw [add_add_add_comm, ← h₁, ← h₂]

@[simp] theorem imagEndPart_tensorOfEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    imagEndPart iso (tensorOfEnd iso A) = A := by
  have h := eq_tensorOfReal_add_tensorOfEnd iso (tensorOfEnd iso A)
  rw [realPart_tensorOfEnd, tensorOfReal_zero, zero_add] at h
  exact tensorOfEnd_injective iso h.symm

/-- Conjugation action of $G_2$ on $\mathrm{End}(V)$. -/
def conjG2 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (A : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  (g2ActionV iso g).toLinearMap ∘ₗ A ∘ₗ (g2ActionV iso g).symm.toLinearMap

theorem conjG2_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (A : V →ₗ[ℝ] V) (v : V) :
    conjG2 iso g A v = g2ActionV iso g (A ((g2ActionV iso g).symm v)) := by rfl

theorem conjG2_inner (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (A : V →ₗ[ℝ] V)
    (x y : V) :
    ⟪conjG2 iso g A x, y⟫_ℝ = ⟪A ((g2ActionV iso g).symm x), (g2ActionV iso g).symm y⟫_ℝ := by
  simp only [conjG2_apply]
  conv_lhs => rw [← (g2ActionV iso g).apply_symm_apply y, LinearIsometryEquiv.inner_map_map]

@[simp] theorem conjG2_one (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    conjG2 iso 1 A = A := by
  ext v; rw [conjG2_apply, g2ActionV_symm, inv_one, g2ActionV_one]; rfl

@[simp] theorem conjG2_mul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g₁ g₂ : AlgAut) (A : V →ₗ[ℝ] V) :
    conjG2 iso (g₁ * g₂) A = conjG2 iso g₁ (conjG2 iso g₂ A) := by
  ext v; rw [conjG2_apply, g2ActionV_symm, mul_inv_rev, g2ActionV_mul, g2ActionV_mul]
  simp only [conjG2_apply, g2ActionV_symm]; rfl

@[simp] theorem conjG2_zero (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) :
    conjG2 iso g 0 = 0 := by ext v; simp [conjG2_apply]

@[simp] theorem conjG2_add (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (A B : V →ₗ[ℝ] V) :
    conjG2 iso g (A + B) = conjG2 iso g A + conjG2 iso g B := by ext v; simp [conjG2_apply]

@[simp] theorem conjG2_sub (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (A B : V →ₗ[ℝ] V) :
    conjG2 iso g (A - B) = conjG2 iso g A - conjG2 iso g B := by ext v; simp [conjG2_apply]

@[simp] theorem conjG2_smul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (r : ℝ)
    (A : V →ₗ[ℝ] V) : conjG2 iso g (r • A) = r • conjG2 iso g A := by ext v; simp [conjG2_apply]

@[simp] theorem conjG2_id (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) :
    conjG2 iso g LinearMap.id = LinearMap.id := by ext v; simp [conjG2_apply]

@[simp] theorem conjG2_crossEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (u : V) :
    conjG2 iso g (crossEnd iso u) = crossEnd iso (g2ActionV iso g u) := by
  ext v; simp only [conjG2_apply, g2ActionV_crossEnd, LinearIsometryEquiv.apply_symm_apply]

theorem diagAction_tensorOfReal_eq (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (v : V) :
    diagAction iso g (tensorOfReal v) = tensorOfReal (g2ActionV iso g v) := by
  simp [g2ActionV_apply]

theorem diagAction_tensorOfEnd_eq_conjG2 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut)
    (A : V →ₗ[ℝ] V) :
    diagAction iso g (tensorOfEnd iso A) = tensorOfEnd iso (conjG2 iso g A) := by
  rw [diagAction_tensorOfEnd]; rfl

theorem conjG2_crossContract (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (A : V →ₗ[ℝ] V) :
    crossContract iso (conjG2 iso g A) = g2ActionV iso g (crossContract iso A) := by
  let e := fanoBasis.map iso.symm
  rw [crossContract_eq_sum_of_basis iso (e.map (g2ActionV iso g)), crossContract_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change crossEnd iso (g2ActionV iso g (e i)) (conjG2 iso g A (g2ActionV iso g (e i))) = _
    rw [conjG2_apply, LinearIsometryEquiv.symm_apply_apply, g2ActionV_crossEnd]

theorem conjG2_trace (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (A : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V (conjG2 iso g A) = LinearMap.trace ℝ V A := by
  let e := fanoBasis.map iso.symm
  rw [LinearMap.trace_eq_sum_inner _ (e.map (g2ActionV iso g)), LinearMap.trace_eq_sum_inner A e]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change ⟪g2ActionV iso g (e i), conjG2 iso g A (g2ActionV iso g (e i))⟫_ℝ = _
    rw [conjG2_apply, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]

theorem diagAction_imagEndPart (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (w : octW V) :
    imagEndPart iso (diagAction iso g w) = conjG2 iso g (imagEndPart iso w) := by
  conv_lhs => rw [eq_tensorOfReal_add_tensorOfEnd iso w]
  rw [map_add, diagAction_tensorOfReal, diagAction_tensorOfEnd_eq_conjG2]
  simp only [map_add, imagEndPart_tensorOfReal, imagEndPart_tensorOfEnd, zero_add]

end Contractions

end Papers.arxiv_2606_08299

end
