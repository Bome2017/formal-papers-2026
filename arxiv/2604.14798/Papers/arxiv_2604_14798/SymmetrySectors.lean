module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Amaro-Alcalá, Carlos Pineda,
   "Integrable, Mixed, and Chaotic Dynamics in a Single All-to-All Ising Spin Model",
   arXiv:2604.14798 (v1), https://arxiv.org/abs/2604.14798v1, DOI:
   https://doi.org/10.1088/1751-8121/ae5ff8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14798.Defs
public import PaperLib.RepresentationTheory.SU2.ClebschGordan
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition
public import TauCeti.RepresentationTheory.SU2.Differential

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Rep.DirectSum.Character

/-!
# Symmetry Sectors of the Multi-Qubit Hilbert Space under $\mathrm{SU}(2)$

Constructs the $N$-qubit representations of $\mathrm{GL}_2(\mathbb{C})$ and $\mathrm{SU}(2)$ on
`QuantumInformation.QubitSpace N`, establishes the Clebsch–Gordan character and orthogonal
irreducible decomposition into spin-$j$ symmetric-power sectors (`TauCeti.SU2.symPowerModel d`),
and identifies the infinitesimal generators of one-parameter Pauli rotations with $J_x, J_y, J_z$
and $J_x^{(d)}, J_y^{(d)}, J_z^{(d)}$.

## Main declarations

- `Papers.arxiv_2604_14798.singleSiteOp`, `qubitMatOp`, `qubitGLRep`, `qubitSU2Rep`,
  `continuous_qubitSU2Rep`, `isUnitary_qubitSU2Rep`: $N$-qubit representations of
  $\mathrm{GL}_2(\mathbb{C})$ and $\mathrm{SU}(2)$.
- `Papers.arxiv_2604_14798.character_qubitSU2Rep`,
  `nonempty_qubitSU2Rep_one_equiv_symPower_one`, `qubitSectorMult`,
  `character_qubitSU2Rep_eq_sum`, `exists_orthogonal_symPower_decomposition`: character formula,
  Clebsch–Gordan multiplicities, and orthogonal irreducible decomposition.
- `Papers.arxiv_2604_14798.su2RotX`, `su2RotY`, `su2RotZ`, `qubitSU2Rep_su2Rot{X,Y,Z}`,
  `hasDerivAt_qubitSU2Rep_su2Rot{X,Y,Z}`, `hasDerivAt_symPowerModel_su2Rot{X,Y,Z}`,
  `collectiveSpin{X,Y,Z}_mem_of_mem`, `intertwining_collectiveSpin{X,Y,Z}_of_intertwining`:
  Pauli subgroups, generators, subrepresentation invariance, and intertwining.

## Source correspondence

- `summary.tex` (`arXiv:2604.14798v1`):
  `\label{sec:symmetry-sectors}`, Eq., and
  `\label{sec:ata-is-kt-and-kt-is-ata}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2604_14798

open QuantumInformation TauCeti TauCeti.SU2

section QubitRepresentation

/-- Single-site operator embedding $A \in M_2(\mathbb{C})$ at site $i \in \mathrm{Fin}\,N$. -/
noncomputable def singleSiteOp {N : ℕ} (i : Fin N)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : QubitSpace N →ₗ[ℂ] QubitSpace N where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ∑ b : Bool,
    A (finTwoEquiv.symm (x i)) (finTwoEquiv.symm b) * ψ.ofLp (Function.update x i b))
  map_add' ψ φ := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Definitional expansion of `singleSiteOp`. -/
lemma singleSiteOp_def {N : ℕ} (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : QubitSpace N) :
    singleSiteOp i A ψ = WithLp.toLp 2 (fun x ↦ ∑ b : Bool,
      A (finTwoEquiv.symm (x i)) (finTwoEquiv.symm b) * ψ.ofLp (Function.update x i b)) := (rfl)

/-- Coordinate evaluation of `singleSiteOp`. -/
@[simp] lemma singleSiteOp_apply {N : ℕ} (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : QubitSpace N) (x : Fin N → Bool) : (singleSiteOp i A ψ).ofLp x = ∑ b : Bool,
      A (finTwoEquiv.symm (x i)) (finTwoEquiv.symm b) * ψ.ofLp (Function.update x i b) := (rfl)

/-- Embedding the $2 \times 2$ identity matrix at site $i$ yields the identity operator. -/
@[simp] lemma singleSiteOp_one {N : ℕ} (i : Fin N) :
    singleSiteOp i (1 : Matrix (Fin 2) (Fin 2) ℂ) = LinearMap.id := by
  ext ψ x; simp only [singleSiteOp_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.update_eq_self,
    LinearMap.id_apply]

/-- Single-site embedding at fixed site $i$ preserves matrix multiplication. -/
lemma singleSiteOp_mul {N : ℕ} (i : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleSiteOp i (A * B) = singleSiteOp i A ∘ₗ singleSiteOp i B := by
  ext ψ x; simp only [singleSiteOp_apply, LinearMap.comp_apply, Function.update_self,
    Function.update_idem, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← finTwoEquiv.symm.sum_comp fun k : Fin 2 ↦ (A (finTwoEquiv.symm (x i)) k *
    B k (finTwoEquiv.symm c)) * ψ.ofLp (Function.update x i c)]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Single-site embedding preserves matrix addition. -/
lemma singleSiteOp_add {N : ℕ} (i : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleSiteOp i (A + B) = singleSiteOp i A + singleSiteOp i B := by
  ext ψ x; simp [add_mul, Finset.sum_add_distrib]

/-- Single-site embedding preserves matrix subtraction. -/
lemma singleSiteOp_sub {N : ℕ} (i : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleSiteOp i (A - B) = singleSiteOp i A - singleSiteOp i B := by
  ext ψ x; simp [sub_mul, Finset.sum_sub_distrib]

/-- Single-site embedding preserves complex scalar multiplication. -/
lemma singleSiteOp_smul {N : ℕ} (i : Fin N) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    singleSiteOp i (c • A) = c • singleSiteOp i A := by
  ext ψ x; simp only [singleSiteOp_apply, Matrix.smul_apply, smul_eq_mul, LinearMap.smul_apply,
    PiLp.smul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Operators embedded at distinct qubit sites $i \ne j$ commute. -/
lemma singleSiteOp_comm_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleSiteOp i A ∘ₗ singleSiteOp j B = singleSiteOp j B ∘ₗ singleSiteOp i A := by
  ext ψ x; simp only [LinearMap.comp_apply, singleSiteOp_apply, Function.update_of_ne hij.symm,
    Function.update_of_ne hij, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Function.update_comm hij]; ring

/-- Embedding `pauliZMat` at site $i$ yields `pauliZOp i`. -/
lemma singleSiteOp_pauliZMat {N : ℕ} (i : Fin N) :
    singleSiteOp i (pauliZMat.map Complex.ofReal) = pauliZOp i := by
  ext ψ x; cases h : x i
  · have hu : Function.update x i false = x := by rw [← h, Function.update_eq_self]
    simp [finTwoEquiv, h, hu]
  · have hu : Function.update x i true = x := by rw [← h, Function.update_eq_self]
    simp [finTwoEquiv, h, hu]

/-- Embedding `pauliXMat` at site $i$ yields `pauliXOp i`. -/
lemma singleSiteOp_pauliXMat {N : ℕ} (i : Fin N) :
    singleSiteOp i (pauliXMat.map Complex.ofReal) = pauliXOp i := by
  ext ψ x; cases h : x i <;> simp [finTwoEquiv, bitFlip_apply, h]

/-- Embedding `pauliYMat` at site $i$ yields `pauliYOp i`. -/
lemma singleSiteOp_pauliYMat {N : ℕ} (i : Fin N) :
    singleSiteOp i pauliYMat = pauliYOp i := by
  ext ψ x; cases h : x i <;> simp [finTwoEquiv, bitFlip_apply, h]

/-- Diagonal $N$-qubit tensor-power action $g^{\otimes N}$ of $g \in M_2(\mathbb{C})$. -/
noncomputable def qubitMatOp (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ∑ y : Fin N → Bool,
    (∏ i : Fin N, g (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))) * ψ.ofLp y)
  map_add' ψ φ := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Definitional expansion of `qubitMatOp`. -/
lemma qubitMatOp_def (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ : QubitSpace N) :
    qubitMatOp N g ψ = WithLp.toLp 2 (fun x ↦ ∑ y : Fin N → Bool,
      (∏ i : Fin N, g (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))) * ψ.ofLp y) := (rfl)

/-- Coordinate evaluation of `qubitMatOp`. -/
@[simp] lemma qubitMatOp_apply (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (qubitMatOp N g ψ).ofLp x = ∑ y : Fin N → Bool,
      (∏ i : Fin N, g (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))) * ψ.ofLp y := (rfl)

/-- The $N$-qubit tensor-power action of $I_2$ is the identity operator. -/
@[simp] lemma qubitMatOp_one (N : ℕ) :
    qubitMatOp N (1 : Matrix (Fin 2) (Fin 2) ℂ) = LinearMap.id := by
  ext ψ x; suffices h : ∀ y : Fin N → Bool, (∏ i : Fin N, (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))) = if y = x then 1 else 0 by simp [h]
  intro y; split_ifs with hyx
  · subst hyx; simp
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by by_contra h; push Not at h; exact hyx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.symm])

/-- The $N$-qubit tensor-power map $g \mapsto g^{\otimes N}$ is multiplicative. -/
lemma qubitMatOp_mul (N : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitMatOp N (g * h) = qubitMatOp N g ∘ₗ qubitMatOp N h := by
  ext ψ x; simp only [qubitMatOp_apply, LinearMap.comp_apply, Matrix.mul_apply, Finset.mul_sum]
  have hprod (z : Fin N → Bool) : (∏ i : Fin N, ∑ k : Fin 2, g (finTwoEquiv.symm (x i)) k *
      h k (finTwoEquiv.symm (z i))) = ∑ y : Fin N → Bool,
      (∏ i : Fin N, g (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))) *
      (∏ i : Fin N, h (finTwoEquiv.symm (y i)) (finTwoEquiv.symm (z i))) := by
    simp_rw [fun i ↦ (finTwoEquiv.symm.sum_comp fun b ↦ g (finTwoEquiv.symm (x i)) b *
      h b (finTwoEquiv.symm (z i))).symm, Fintype.prod_sum, Finset.prod_mul_distrib]
  simp_rw [hprod, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring

/-- Moving `qubitMatOp N g` across the inner product replaces $g$ by $g^*$. -/
lemma inner_qubitMatOp_left (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ φ : QubitSpace N) :
    ⟪qubitMatOp N g ψ, φ⟫_ℂ = ⟪ψ, qubitMatOp N (star g) φ⟫_ℂ := by
  simp only [PiLp.inner_apply, qubitMatOp_apply, RCLike.inner_apply, map_sum, map_mul,
    map_prod, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_congr rfl (g := fun i ↦ (star g) (finTwoEquiv.symm (y i))
    (finTwoEquiv.symm (x i))) fun i _ ↦ by simp [Matrix.star_apply]]; ring

/-- The Hilbert-space adjoint of `qubitMatOp N g` is `qubitMatOp N (star g)`. -/
lemma adjoint_qubitMatOp (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.adjoint (qubitMatOp N g) = qubitMatOp N (star g) := by
  refine LinearMap.ext fun ψ ↦ ext_inner_right ℂ fun φ ↦ ?_
  rw [LinearMap.adjoint_inner_left, inner_qubitMatOp_left, star_star]

private lemma foldr_singleSiteOp_eq {N : ℕ} (l : List (Fin N)) (hl : l.Nodup)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ : QubitSpace N) (x : Fin N → Bool) :
    (((l.map (fun i ↦ singleSiteOp i g)).foldr LinearMap.comp LinearMap.id) ψ).ofLp x =
      ∑ y : Fin N → Bool, (if ∀ k : Fin N, k ∉ l → y k = x k then
        ∏ i ∈ l.toFinset, g (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i)) else 0) *
        ψ.ofLp y := by
  induction l generalizing x with
  | nil =>
    simp_rw [show ∀ y : Fin N → Bool, (∀ k : Fin N, k ∉ ([] : List (Fin N)) → y k = x k) ↔
      y = x from fun y ↦ ⟨fun h ↦ funext fun k ↦ h k (by simp), fun h _ _ ↦ h ▸ rfl⟩]; simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, singleSiteOp_apply]
    simp_rw [ih hl', Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcond (b : Bool) : (∀ k, k ∉ l → y k = Function.update x a b k) ↔
        (∀ k, k ∉ a :: l → y k = x k) ∧ y a = b := ⟨fun h ↦ ⟨fun k hk ↦ by
      have hka : k ≠ a := fun e ↦ hk (e ▸ List.mem_cons_self)
      simpa [Function.update_of_ne hka] using h k fun hm ↦ hk (List.mem_cons_of_mem a hm),
      by simpa [Function.update_self] using h a ha⟩, fun ⟨h1, h2⟩ k hk ↦ by
      by_cases hka : k = a
      · subst hka; rw [Function.update_self]; exact h2
      · rw [Function.update_of_ne hka]; exact h1 k fun hm ↦ (List.mem_cons.mp hm).elim hka hk⟩
    simp_rw [hcond]; by_cases hy : ∀ k, k ∉ a :: l → y k = x k
    · rw [Finset.sum_eq_single (y a) (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
      have hprod : (∏ i ∈ l.toFinset, g (finTwoEquiv.symm (Function.update x a (y a) i))
          (finTwoEquiv.symm (y i))) = ∏ i ∈ l.toFinset,
          g (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i)) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hia : i ≠ a := fun e ↦ ha (e ▸ List.mem_toFinset.mp hi)
          rw [Function.update_of_ne hia]
      have hnotmem : a ∉ l.toFinset := by simp [ha]
      simp only [eq_true hy, and_self, ↓reduceIte, hprod, List.toFinset_cons,
        Finset.prod_insert hnotmem]; ring
    · simp only [eq_false hy, false_and, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]

private lemma qubitMatOp_eq_foldr_singleSiteOp (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitMatOp N g =
      ((List.finRange N).map (fun i ↦ singleSiteOp i g)).foldr LinearMap.comp LinearMap.id := by
  ext ψ x; rw [foldr_singleSiteOp_eq (List.finRange N) (List.nodup_finRange N) g ψ x,
    qubitMatOp_apply]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hmem := List.mem_finRange (n := N); simp_rw [hmem]; simp [List.toFinset_finRange]

/-- The $N$-qubit representation $\gamma^{\otimes N}$ of $\mathrm{GL}_2(\mathbb{C})$. -/
noncomputable def qubitGLRep (N : ℕ) : Representation ℂ (GL (Fin 2) ℂ) (QubitSpace N) where
  toFun g := qubitMatOp N (g : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := by simp only [Units.val_one, qubitMatOp_one]; rfl
  map_mul' g h := by simp only [Units.val_mul, qubitMatOp_mul]; rfl

/-- Definitional expansion of `qubitGLRep`. -/
lemma qubitGLRep_def (N : ℕ) (g : GL (Fin 2) ℂ) :
    qubitGLRep N g = qubitMatOp N (g : Matrix (Fin 2) (Fin 2) ℂ) := (rfl)

/-- Action of `qubitGLRep` on a state vector. -/
@[simp] lemma qubitGLRep_apply (N : ℕ) (g : GL (Fin 2) ℂ) (ψ : QubitSpace N) :
    qubitGLRep N g ψ = qubitMatOp N (g : Matrix (Fin 2) (Fin 2) ℂ) ψ := (rfl)

/-- The $N$-qubit continuous representation $\gamma^{\otimes N}$ of $\mathrm{SU}(2)$. -/
noncomputable def qubitSU2Rep (N : ℕ) : ContRepresentation ℂ SU2 (QubitSpace N) :=
  .ofMonoidHom
    { toFun g := (qubitMatOp N (g : Matrix (Fin 2) (Fin 2) ℂ)).toContinuousLinearMap
      map_one' := by ext ψ x; simp [qubitMatOp_one]
      map_mul' g h := by ext ψ x; simp [qubitMatOp_mul] }

/-- Linear-map unfolding identity for `qubitSU2Rep`. -/
lemma qubitSU2Rep_def (N : ℕ) (g : SU2) :
    (qubitSU2Rep N g : QubitSpace N →ₗ[ℂ] QubitSpace N) =
      qubitMatOp N (g : Matrix (Fin 2) (Fin 2) ℂ) := by ext ψ x; rfl

/-- Action of `qubitSU2Rep` on a state vector. -/
@[simp] lemma qubitSU2Rep_apply (N : ℕ) (g : SU2) (ψ : QubitSpace N) :
    qubitSU2Rep N g ψ = qubitMatOp N (g : Matrix (Fin 2) (Fin 2) ℂ) ψ := (rfl)

/-- The $N$-qubit $\mathrm{SU}(2)$ representation `qubitSU2Rep N` is continuous. -/
theorem continuous_qubitSU2Rep (N : ℕ) : Continuous (qubitSU2Rep N) := by
  have hcoe : Continuous fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) := continuous_subtype_val
  refine continuous_clm_apply.2 fun ψ ↦ ((PiLp.continuous_toLp 2 (fun _ : Fin N → Bool ↦ ℂ)).comp
    (continuous_pi fun x ↦ continuous_finsetSum Finset.univ fun y _ ↦
      (continuous_finsetProd Finset.univ fun i _ ↦
        hcoe.matrix_elem (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))).mul
        continuous_const)).congr fun g ↦ rfl

/-- The $N$-qubit $\mathrm{SU}(2)$ representation `qubitSU2Rep N` is unitary. -/
theorem isUnitary_qubitSU2Rep (N : ℕ) : ContRepresentation.IsUnitary (qubitSU2Rep N) := by
  refine (ContRepresentation.isUnitary_iff_norm_map (qubitSU2Rep N)).mpr fun g v ↦ ?_; revert v
  refine (LinearMap.norm_map_iff_inner_map_map (qubitSU2Rep N g)).mpr fun u w ↦ ?_
  have hg : star (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  simp only [qubitSU2Rep_apply]; rw [inner_qubitMatOp_left, ← LinearMap.comp_apply,
    ← qubitMatOp_mul, hg, qubitMatOp_one, LinearMap.id_apply]

end QubitRepresentation

section CharacterAndDecomposition

/-- Character of `qubitSU2Rep N`: $\chi_{\gamma^{\otimes N}}(g) = (\mathrm{tr}\, g)^N$. -/
theorem character_qubitSU2Rep (N : ℕ) (g : SU2) :
    ContRepresentation.character (qubitSU2Rep N) (continuous_qubitSU2Rep N) g =
      (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) ^ N := by
  let e := EuclideanSpace.basisFun (Fin N → Bool) ℂ
  rw [ContRepresentation.character_apply_eq_sum_inner (qubitSU2Rep N)
    (continuous_qubitSU2Rep N) e]
  have hterm (x : Fin N → Bool) : ⟪e x, qubitSU2Rep N g (e x)⟫_ℂ = ∏ i : Fin N,
      (g : Matrix (Fin 2) (Fin 2) ℂ) (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (x i)) := by
    rw [show e x = ket x from (ket_eq_basisFun x).symm, inner_ket_left, qubitSU2Rep_apply,
      qubitMatOp_apply]; simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm, ← Fintype.prod_sum fun (_ : Fin N) (b : Bool) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)
    (finTwoEquiv.symm b) (finTwoEquiv.symm b), finTwoEquiv.symm.sum_comp
    (fun k : Fin 2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) k k), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]; rfl

private lemma character_symPower_one (g : SU2) :
    (symPower 1).character g = Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := congrArg (fun f : C(SU2, ℂ) ↦ f g) traceEvalAlgHom_X
  rw [traceEvalAlgHom_apply_apply, symPowerCharacter_apply] at h; simp [← h]

/-- For $N = 1$, `qubitSU2Rep 1` is equivalent to the fundamental irrep `symPower 1`. -/
theorem nonempty_qubitSU2Rep_one_equiv_symPower_one :
    Nonempty ((qubitSU2Rep 1).toRepresentation.Equiv (symPower 1)) := by
  obtain ⟨φ⟩ := (nonempty_equiv_iff_character_eq (qubitSU2Rep 1) (continuous_qubitSU2Rep 1)
    (symPowerModel 1) (continuous_symPowerModel 1)).mpr fun g ↦ by
      rw [character_qubitSU2Rep, pow_one, character_symPowerModel, symPowerCharacter_apply,
        character_symPower_one]
  exact ⟨φ.trans (symPowerModelEquiv 1).symm⟩

/-- Clebsch–Gordan multiplicity $m_{N, k}$ of $\mathrm{Sym}^k(\mathbb{C}^2)$ in
$\gamma^{\otimes N}$. -/
def qubitSectorMult : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | N + 1, 0 => qubitSectorMult N 1
  | N + 1, k + 1 => qubitSectorMult N k + qubitSectorMult N (k + 2)

/-- Base case $N = 0$ of `qubitSectorMult`. -/
@[simp] lemma qubitSectorMult_zero (k : ℕ) : qubitSectorMult 0 k = if k = 0 then 1 else 0 := (rfl)

/-- Recursive step of `qubitSectorMult` at $k = 0$. -/
@[simp] lemma qubitSectorMult_succ_zero (N : ℕ) :
    qubitSectorMult (N + 1) 0 = qubitSectorMult N 1 := (rfl)

/-- Recursive step of `qubitSectorMult` at $k + 1$. -/
@[simp] lemma qubitSectorMult_succ_succ (N k : ℕ) :
    qubitSectorMult (N + 1) (k + 1) = qubitSectorMult N k + qubitSectorMult N (k + 2) := (rfl)

/-- Multiplicity $m_{N,k}$ vanishes whenever $N < k$. -/
theorem qubitSectorMult_eq_zero_of_gt {N k : ℕ} (hk : N < k) : qubitSectorMult N k = 0 := by
  induction N generalizing k with
  | zero => simp [Nat.ne_of_gt hk]
  | succ N ih =>
    cases k with
    | zero => omega
    | succ k => rw [qubitSectorMult_succ_succ, ih (by omega), ih (by omega)]

/-- Multiplicity $m_{N,k}$ vanishes whenever $N - k$ is odd (for $k \le N$). -/
theorem qubitSectorMult_eq_zero_of_odd_sub {N k : ℕ} (hk : k ≤ N) (hodd : ¬ Even (N - k)) :
    qubitSectorMult N k = 0 := by
  induction N generalizing k with
  | zero => rcases Nat.eq_zero_of_le_zero hk with rfl; simp at hodd
  | succ N ih =>
    cases k with
    | zero =>
      rw [qubitSectorMult_succ_zero]; by_cases hN : N = 0
      · subst hN; simp
      · exact ih (by omega) fun ⟨m, hm⟩ ↦ hodd ⟨m + 1, by omega⟩
    | succ k =>
      rw [qubitSectorMult_succ_succ,
        ih (by omega) fun h ↦ hodd (by simpa [Nat.succ_sub_succ_eq_sub] using h)]
      by_cases hle : k + 2 ≤ N
      · rw [ih hle fun ⟨m, hm⟩ ↦ hodd ⟨m + 1, by omega⟩]
      · rw [qubitSectorMult_eq_zero_of_gt (by omega)]

/-- The highest-weight sector $k = N$ always occurs with multiplicity $1$. -/
theorem qubitSectorMult_self (N : ℕ) : qubitSectorMult N N = 1 := by
  induction N with
  | zero => simp
  | succ N ih => rw [qubitSectorMult_succ_succ, ih, qubitSectorMult_eq_zero_of_gt (by omega)]

/-- Every sector $k \le N$ with $N - k$ even occurs with strictly positive multiplicity. -/
theorem qubitSectorMult_pos {N k : ℕ} (hk : k ≤ N) (heven : Even (N - k)) :
    0 < qubitSectorMult N k := by
  induction N generalizing k with
  | zero => rcases Nat.eq_zero_of_le_zero hk with rfl; simp
  | succ N ih =>
    cases k with
    | zero =>
      rw [qubitSectorMult_succ_zero]; obtain ⟨m, hm⟩ := heven
      exact ih (k := 1) (by omega) ⟨m - 1, by omega⟩
    | succ k =>
      rw [qubitSectorMult_succ_succ]
      have hpos := ih (k := k) (by omega) (by simpa [Nat.succ_sub_succ_eq_sub] using heven)
      omega

private lemma character_symPower_one_mul (k : ℕ) (g : SU2) :
    (symPower 1).character g * (symPower k).character g =
      (symPower (k + 1)).character g + (if k = 0 then 0 else (symPower (k - 1)).character g) := by
  rw [character_symPower_mul 1 k g]; cases k with
  | zero => simp
  | succ k =>
    rw [show min 1 (k + 1) + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one,
      show 1 + (k + 1) - 2 * 0 = k + 2 by omega, show 1 + (k + 1) - 2 * 1 = k by omega,
      show k + 1 + 1 = k + 2 by omega, show k + 1 - 1 = k by omega]; simp

/-- Character decomposition of `qubitSU2Rep N` into `symPower k` characters. -/
theorem character_qubitSU2Rep_eq_sum (N : ℕ) (g : SU2) :
    ContRepresentation.character (qubitSU2Rep N) (continuous_qubitSU2Rep N) g =
      ∑ k ∈ Finset.range (N + 1), (qubitSectorMult N k : ℂ) * (symPower k).character g := by
  rw [character_qubitSU2Rep]; induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', ih, ← character_symPower_one g, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        (symPower 1).character g * ((qubitSectorMult N k : ℂ) * (symPower k).character g) =
          (qubitSectorMult N k : ℂ) * (symPower (k + 1)).character g +
          (if k = 0 then 0 else (qubitSectorMult N k : ℂ) * (symPower (k - 1)).character g) :=
      fun k _ ↦ by rw [mul_left_comm, character_symPower_one_mul]; cases k <;> simp [mul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hshift1 : (∑ k ∈ Finset.range (N + 1), (qubitSectorMult N k : ℂ) *
        (symPower (k + 1)).character g) = ∑ k ∈ Finset.range (N + 2),
          (if k = 0 then (0 : ℂ) else (qubitSectorMult N (k - 1) : ℂ)) *
            (symPower k).character g := by conv_rhs => rw [Finset.sum_range_succ']; simp
    have hshift2 : (∑ k ∈ Finset.range (N + 1), if k = 0 then (0 : ℂ) else
        (qubitSectorMult N k : ℂ) * (symPower (k - 1)).character g) = ∑ k ∈ Finset.range (N + 2),
          (qubitSectorMult N (k + 1) : ℂ) * (symPower k).character g := by
      conv_lhs => rw [Finset.sum_range_succ']
      rw [Finset.sum_range_succ (n := N + 1)]; simp only [Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, qubitSectorMult_eq_zero_of_gt (by omega : N < N + 2),
        Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ (n := N)]
      simp [qubitSectorMult_eq_zero_of_gt (Nat.lt_succ_self N)]
    rw [hshift1, hshift2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with | zero => simp | succ k => simp [qubitSectorMult_succ_succ, add_mul]

private noncomputable def equivDirectSumOfIsInternal
    {k G V ι : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V] [DecidableEq ι]
    (ρ : Representation k G V) (U : ι → Subrepresentation ρ)
    (hint : DirectSum.IsInternal fun i ↦ (U i).toSubmodule) :
    (Representation.directSum fun i ↦ (U i).toRepresentation).Equiv ρ :=
  Representation.Equiv.mk
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ (U i).toSubmodule) hint)
    fun g ↦ DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ by
      change DirectSum.coeLinearMap _ (Representation.directSum (fun j ↦ (U j).toRepresentation)
        g (DirectSum.lof k ι (fun j ↦ (U j).toSubmodule) i x)) = ρ g (DirectSum.coeLinearMap _
        (DirectSum.lof k ι (fun j ↦ (U j).toSubmodule) i x))
      simp [Representation.directSum_apply, Subrepresentation.toRepresentation_apply]

private lemma integral_sum_mul_symPower {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → ℕ)
    (k : ℕ) : ∫ g, (∑ i ∈ s, c i * (symPower (f i)).character g) * (symPower k).character g
      ∂haarProb SU2 = ∑ i ∈ s, if f i = k then c i else 0 := by
  have heq : (∫ g, (∑ i ∈ s, c i * (symPower (f i)).character g) *
      (symPower k).character g ∂haarProb SU2) = haarAverage SU2 (𝕜 := ℂ)
      ((∑ i ∈ s, c i • symPowerCharacter (f i)) * symPowerCharacter k) := by
    rw [haarAverage_apply]; exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall
      fun g ↦ by simp [ContinuousMap.mul_apply, ContinuousMap.sum_apply])
  rw [heq, Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, map_smul, haarAverage_apply]
  simp only [ContinuousMap.mul_apply, symPowerCharacter_apply, integral_character_symPower_mul]
  split_ifs <;> simp

/-- **Orthogonal Symmetry-Sector Decomposition (Eq. 201)**: the $N$-qubit Hilbert space decomposes
as an orthogonal internal direct sum of irreducible $\mathrm{SU}(2)$ subrepresentations $U_i$
isomorphic to `symPowerModel (d i)`, with multiplicity `qubitSectorMult N k`, parity constraint
$d_i \le N$ and $2 \mid (N - d_i)$, and a unique maximal-spin sector $d_i = N$. -/
theorem exists_orthogonal_symPower_decomposition (N : ℕ) :
    ∃ (r : ℕ) (U : Fin r → Subrepresentation (qubitSU2Rep N).toRepresentation) (d : Fin r → ℕ),
      (∀ i, (U i).toRepresentation.IsIrreducible) ∧
      OrthogonalFamily ℂ (fun i ↦ (U i).toSubmodule) (fun i ↦ ((U i).toSubmodule).subtypeₗᵢ) ∧
      DirectSum.IsInternal (fun i ↦ (U i).toSubmodule) ∧
      (∀ i, Nonempty ((U i).toRepresentation.Equiv (symPowerModel (d i)).toRepresentation)) ∧
      (∀ k : ℕ, (Finset.univ.filter fun i : Fin r ↦ d i = k).card = qubitSectorMult N k) ∧
      (∀ i, d i ≤ N ∧ Even (N - d i)) ∧ (∃! i : Fin r, d i = N) := by
  obtain ⟨r, U, hirr, horth, hint, _⟩ :=
    (isUnitary_qubitSU2Rep N).exists_orthogonal_irreducible_decomposition
  have hsub : ∀ i : Fin r, ∃ d : ℕ,
      Nonempty ((U i).toRepresentation.Equiv (symPowerModel d).toRepresentation) := fun i ↦ by
    obtain ⟨d, hd, _⟩ := existsUnique_nonempty_equiv_symPower
      (ContRepresentation.subrepresentation (qubitSU2Rep N) (U i).toSubmodule fun g _ hv ↦
        (U i).apply_mem_toSubmodule g hv) (ContRepresentation.continuous_subrepresentation
        (continuous_qubitSU2Rep N)) (by
        rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule]; exact hirr i)
    rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule] at hd
    exact ⟨d, ⟨hd.some.symm.trans (symPowerModelEquiv d)⟩⟩
  choose d hd using hsub
  have hchar_U (g : SU2) : ContRepresentation.character (qubitSU2Rep N)
      (continuous_qubitSU2Rep N) g = ∑ i : Fin r, 1 * (symPower (d i)).character g := by
    rw [ContRepresentation.coe_character, Representation.char_iso
        (equivDirectSumOfIsInternal (qubitSU2Rep N).toRepresentation U hint).symm,
      Representation.char_directSum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_mul, Representation.char_iso (hd i).some, ← ContRepresentation.coe_character
      (symPowerModel (d i)) (continuous_symPowerModel (d i)), character_symPowerModel,
      symPowerCharacter_apply]
  have hcard (k : ℕ) :
      (Finset.univ.filter fun i : Fin r ↦ d i = k).card = qubitSectorMult N k := by
    have hI1 := integral_sum_mul_symPower (Finset.univ : Finset (Fin r)) (fun _ ↦ (1 : ℂ)) d k
    have hI2 := integral_sum_mul_symPower (Finset.range (N + 1))
      (fun m ↦ (qubitSectorMult N m : ℂ)) (fun m ↦ m) k
    simp_rw [← hchar_U, Finset.sum_boole] at hI1
    simp_rw [← character_qubitSU2Rep_eq_sum] at hI2
    have hrhs : (∑ m ∈ Finset.range (N + 1), if m = k then (qubitSectorMult N m : ℂ) else 0) =
        (qubitSectorMult N k : ℂ) := by
      rw [Finset.sum_ite_eq']; split_ifs with hkN
      · rfl
      · exact (Nat.cast_eq_zero.mpr (qubitSectorMult_eq_zero_of_gt
          (by rw [Finset.mem_range] at hkN; omega))).symm
    exact Nat.cast_injective (hI1.symm.trans (hI2.trans hrhs))
  have hbound (i : Fin r) : d i ≤ N ∧ Even (N - d i) := by
    have hpos : 0 < qubitSectorMult N (d i) := by
      rw [← hcard (d i)]; exact Finset.card_pos.mpr ⟨i, by simp⟩
    have hle : d i ≤ N := by
      by_contra hgt; have := qubitSectorMult_eq_zero_of_gt (by omega : N < d i); omega
    exact ⟨hle, by by_contra hodd; have := qubitSectorMult_eq_zero_of_odd_sub hle hodd; omega⟩
  have huniq : ∃! i : Fin r, d i = N := by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by rw [hcard N, qubitSectorMult_self])
    have himem : i ∈ (Finset.univ.filter fun k : Fin r ↦ d k = N) := by rw [hi]; simp
    refine ⟨i, (Finset.mem_filter.mp himem).2, fun j hj ↦ Finset.mem_singleton.mp ?_⟩
    rw [← hi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  exact ⟨r, U, d, hirr, horth, hint, hd, hcard, hbound, huniq⟩

end CharacterAndDecomposition

section OneParameterRotations

private noncomputable def pauliRotMat (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := Complex.cos z • 1 - (Complex.I * Complex.sin z) • M

private lemma pauliRotMat_mul_neg {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M * M = 1) (z : ℂ) :
    pauliRotMat M z * pauliRotMat M (-z) = 1 := by
  rw [pauliRotMat, pauliRotMat, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_smul,
    sub_neg_eq_add, sub_mul, mul_add, mul_add]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, hM, smul_smul]
  have htrig : Complex.cos z * Complex.cos z -
      Complex.I * Complex.sin z * (Complex.I * Complex.sin z) = 1 := by
    linear_combination Complex.cos_sq_add_sin_sq z - (Complex.sin z ^ 2) * Complex.I_sq
  calc _ = (Complex.cos z * Complex.cos z - Complex.I * Complex.sin z *
        (Complex.I * Complex.sin z)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by module
    _ = 1 := by rw [htrig, one_smul]

private noncomputable def pauliRotGL (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M * M = 1) (z : ℂ) :
    GL (Fin 2) ℂ where
  val := pauliRotMat M z; inv := pauliRotMat M (-z); val_inv := pauliRotMat_mul_neg hM z
  inv_val := by simpa only [neg_neg] using pauliRotMat_mul_neg hM (-z)

private lemma pauliRotGL_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M * M = 1) :
    pauliRotGL M hM 0 = 1 := by ext i j; simp [pauliRotGL, pauliRotMat]

private lemma pauliXMat_map_sq :
    pauliXMat.map Complex.ofReal * pauliXMat.map Complex.ofReal = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZMat_map_sq :
    pauliZMat.map Complex.ofReal * pauliZMat.map Complex.ofReal = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def pauliRotSU2 (M : Matrix (Fin 2) (Fin 2) ℂ) (hHerm : M.IsHermitian)
    (hSq : M * M = 1) (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) (h01 : M 0 1 * M 1 0 = 1)
    (t : ℝ) : SU2 :=
  ⟨pauliRotMat M (t / 2 : ℝ), Matrix.mem_specialUnitaryGroup_iff.mpr ⟨by
    have hstar : star (pauliRotMat M ((t / 2 : ℝ) : ℂ)) =
        pauliRotMat M (-((t / 2 : ℝ) : ℂ)) := by
      simp_rw [pauliRotMat, star_sub, star_smul, star_one, Matrix.star_eq_conjTranspose,
        hHerm.eq, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.star_def, map_mul (starRingEnd ℂ), Complex.conj_ofReal, Complex.conj_I]
      simp [neg_smul]
    rw [Matrix.mem_unitaryGroup_iff, hstar, pauliRotMat_mul_neg hSq _], by
    have hd : (pauliRotMat M (t / 2 : ℝ)).det = Complex.cos (t / 2 : ℝ) ^ 2 - (Complex.I *
        Complex.sin (t / 2 : ℝ) * M 0 1) * (Complex.I * Complex.sin (t / 2 : ℝ) * M 1 0) := by
      simp [pauliRotMat, Matrix.det_fin_two, h00, h11, sq]
    calc (pauliRotMat M (t / 2 : ℝ)).det = Complex.cos (t / 2 : ℝ) ^ 2 - (Complex.I * Complex.I) *
          (Complex.sin (t / 2 : ℝ) ^ 2) * (M 0 1 * M 1 0) := by rw [hd]; ring
      _ = Complex.cos (t / 2 : ℝ) ^ 2 + Complex.sin (t / 2 : ℝ) ^ 2 := by
            rw [h01, Complex.I_mul_I]; ring
      _ = 1 := Complex.cos_sq_add_sin_sq _⟩⟩

/-- One-parameter Pauli-$x$ rotation subgroup $R_x(t) = \exp(-i \frac{t}{2} \sigma^x)$. -/
noncomputable def su2RotX (t : ℝ) : SU2 :=
  pauliRotSU2 (pauliXMat.map Complex.ofReal) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    pauliXMat_map_sq (by simp) (by simp) (by simp) t

/-- Matrix expansion of `su2RotX t`. -/
lemma coe_su2RotX (t : ℝ) : (su2RotX t : Matrix (Fin 2) (Fin 2) ℂ) = Complex.cos (t / 2 : ℝ) • 1 -
    (Complex.I * Complex.sin (t / 2 : ℝ)) • pauliXMat.map Complex.ofReal := (rfl)

/-- At $t = 0$, `su2RotX 0 = 1`. -/
@[simp] lemma su2RotX_zero : su2RotX 0 = 1 := by ext i j; simp [coe_su2RotX]

/-- One-parameter Pauli-$y$ rotation subgroup $R_y(t) = \exp(-i \frac{t}{2} \sigma^y)$. -/
noncomputable def su2RotY (t : ℝ) : SU2 :=
  pauliRotSU2 pauliYMat pauliYMat_isHermitian pauliYMat_mul_self pauliYMat_apply_zero_zero
    pauliYMat_apply_one_one (by simp) t

/-- Matrix expansion of `su2RotY t`. -/
lemma coe_su2RotY (t : ℝ) : (su2RotY t : Matrix (Fin 2) (Fin 2) ℂ) =
    Complex.cos (t / 2 : ℝ) • 1 - (Complex.I * Complex.sin (t / 2 : ℝ)) • pauliYMat := (rfl)

/-- At $t = 0$, `su2RotY 0 = 1`. -/
@[simp] lemma su2RotY_zero : su2RotY 0 = 1 := by ext i j; simp [coe_su2RotY]

/-- One-parameter Pauli-$z$ rotation subgroup $R_z(t) = \exp(-i \frac{t}{2} \sigma^z)$. -/
noncomputable def su2RotZ (t : ℝ) : SU2 := torusExp (-t / 2)

/-- Definitional expansion of `su2RotZ`. -/
lemma su2RotZ_def (t : ℝ) : su2RotZ t = torusExp (-t / 2) := (rfl)

/-- Matrix expansion of `su2RotZ t`. -/
lemma coe_su2RotZ (t : ℝ) : (su2RotZ t : Matrix (Fin 2) (Fin 2) ℂ) = Complex.cos (t / 2 : ℝ) • 1 -
    (Complex.I * Complex.sin (t / 2 : ℝ)) • pauliZMat.map Complex.ofReal := by
  have h0 : Complex.exp (((-t / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.cos (t / 2 : ℝ) - Complex.I * Complex.sin (t / 2 : ℝ) := by
    rw [show ((-t / 2 : ℝ) : ℂ) * Complex.I = (-((t / 2 : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have h1 : Complex.exp (-(((-t / 2 : ℝ) : ℂ) * Complex.I)) =
      Complex.cos (t / 2 : ℝ) + Complex.I * Complex.sin (t / 2 : ℝ) := by
    rw [show -(((-t / 2 : ℝ) : ℂ) * Complex.I) = ((t / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]; ring
  rw [su2RotZ_def, coe_torusExp, h0, h1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- At $t = 0$, `su2RotZ 0 = 1`. -/
@[simp] lemma su2RotZ_zero : su2RotZ 0 = 1 := by simp [su2RotZ_def]

private lemma hasDerivAt_opExp_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] E) (ψ : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ opExp ((u : ℂ) • A) ψ) (opExp ((t : ℂ) • A) (A ψ)) t := by
  let A_clm : E →L[ℂ] E := Module.End.toContinuousLinearMap E A
  have h1 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A_clm) ψ)
      (NormedSpace.exp ((t : ℂ) • A_clm) (A_clm ψ)) (t : ℂ) := by
    simpa [mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const A_clm (t : ℂ)).clm_apply (hasDerivAt_const (t : ℂ) ψ)
  have hmap (u : ℝ) : NormedSpace.exp ((u : ℂ) • A_clm) =
      Module.End.toContinuousLinearMap E (opExp ((u : ℂ) • A)) := by
    rw [toContinuousLinearMap_opExp, map_smul]
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, hmap,
    A_clm, Module.End.toContinuousLinearMap_apply] using h1.scomp t Complex.ofRealCLM.hasDerivAt

private lemma opExp_euler_of_sq_eq_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {A : E →ₗ[ℂ] E} (hA : A ∘ₗ A = LinearMap.id) (t : ℝ) :
    opExp ((-Complex.I * t) • A) =
      Complex.cos t • LinearMap.id - (Complex.I * Complex.sin t) • A := by
  let A_clm : E →L[ℂ] E := Module.End.toContinuousLinearMap E A
  have hAclm (w : E) : A_clm (A_clm w) = w := DFunLike.congr_fun hA w
  ext v; let B : E →L[ℂ] E := (-Complex.I * (t : ℂ)) • A_clm
  have hBp : B (v + A_clm v) = (-Complex.I * (t : ℂ)) • (v + A_clm v) := by
    simp only [B, smul_apply, map_add, hAclm, smul_add]; module
  have hBm : B (v - A_clm v) = (Complex.I * (t : ℂ)) • (v - A_clm v) := by
    simp only [B, smul_apply, map_sub, hAclm, smul_sub]; module
  have hep : NormedSpace.exp B (v + A_clm v) =
      (Complex.cos t - Complex.I * Complex.sin t) • (v + A_clm v) := by
    rw [B.exp_apply_of_apply_eq_smul (μ := -Complex.I * (t : ℂ)) hBp, ← Complex.exp_eq_exp_ℂ,
      show -Complex.I * (t : ℂ) = (-t : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    congr 1; ring
  have hem : NormedSpace.exp B (v - A_clm v) =
      (Complex.cos t + Complex.I * Complex.sin t) • (v - A_clm v) := by
    rw [B.exp_apply_of_apply_eq_smul (μ := Complex.I * (t : ℂ)) hBm, ← Complex.exp_eq_exp_ℂ,
      mul_comm, Complex.exp_mul_I]
    congr 1; ring
  have hsum := congrArg ((1 / 2 : ℂ) • ·) (congrArg₂ (· + ·) hep hem)
  rw [← map_add, ← map_smul, show (1 / 2 : ℂ) • (v + A_clm v + (v - A_clm v)) = v by module]
    at hsum
  calc opExp ((-Complex.I * t) • A) v
      = (Module.End.toContinuousLinearMap E (opExp ((-Complex.I * t) • A))) v := rfl
    _ = NormedSpace.exp B v := by rw [toContinuousLinearMap_opExp, map_smul]
    _ = (Complex.cos (t : ℂ) • (LinearMap.id : E →ₗ[ℂ] E) -
          (Complex.I * Complex.sin (t : ℂ)) • A) v := by
        rw [hsum]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          A_clm, Module.End.toContinuousLinearMap_apply]
        module

private lemma opExp_sum_list_of_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {N : ℕ} (B : Fin N → E →ₗ[ℂ] E)
    (hcomm : ∀ i j : Fin N, i ≠ j → Commute (B i) (B j)) (l : List (Fin N)) (hl : l.Nodup) :
    opExp (∑ i ∈ l.toFinset, B i) =
      (l.map (fun i ↦ opExp (B i))).foldr LinearMap.comp LinearMap.id := by
  induction l with
  | nil => simp [opExp_zero]
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩; have ha_fin : a ∉ l.toFinset := by simp [ha]
    rw [List.toFinset_cons, Finset.sum_insert ha_fin, List.map_cons, List.foldr_cons,
      opExp_add_of_commute (Commute.sum_right _ _ _ fun i hi ↦
        hcomm a i fun e ↦ ha_fin (e ▸ hi)), ih hl']

private lemma qubitSU2Rep_pauliRot_eq_opExp (N : ℕ) (t : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M * M = 1) (g : SU2) (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.cos (t / 2 : ℝ) • 1 - (Complex.I * Complex.sin (t / 2 : ℝ)) • M) :
    (qubitSU2Rep N g : QubitSpace N →ₗ[ℂ] QubitSpace N) =
      opExp ((-Complex.I * t) • (((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, singleSiteOp i M)) := by
  have hcomm : ∀ i j : Fin N, i ≠ j →
      Commute ((-Complex.I * ((t / 2 : ℝ) : ℂ)) • singleSiteOp i M)
        ((-Complex.I * ((t / 2 : ℝ) : ℂ)) • singleSiteOp j M) := fun i j hij ↦
    Commute.smul_right (Commute.smul_left (singleSiteOp_comm_of_ne hij M M) _) _
  have hsum : (-Complex.I * t) • (((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, singleSiteOp i M) =
      ∑ i ∈ (List.finRange N).toFinset, (-Complex.I * ((t / 2 : ℝ) : ℂ)) • singleSiteOp i M := by
    rw [List.toFinset_finRange, ← Finset.smul_sum, smul_smul]; congr 1; push_cast; ring
  rw [qubitSU2Rep_def, hg, qubitMatOp_eq_foldr_singleSiteOp, hsum,
    opExp_sum_list_of_commute _ hcomm (List.finRange N) (List.nodup_finRange N)]
  congr 1; refine List.map_congr_left fun i _ ↦ ?_
  rw [singleSiteOp_sub, singleSiteOp_smul, singleSiteOp_smul, singleSiteOp_one,
    opExp_euler_of_sq_eq_id (by rw [← singleSiteOp_mul, hM, singleSiteOp_one]) (t / 2)]

/-- $N$-qubit representation of `su2RotX t` equals $\exp(-i t J_x)$. -/
theorem qubitSU2Rep_su2RotX (N : ℕ) (t : ℝ) :
    (qubitSU2Rep N (su2RotX t) : QubitSpace N →ₗ[ℂ] QubitSpace N) =
      opExp ((-Complex.I * t) • collectiveSpinX N) := by
  rw [collectiveSpinX_def]; simp_rw [← singleSiteOp_pauliXMat]
  exact qubitSU2Rep_pauliRot_eq_opExp N t _ pauliXMat_map_sq (su2RotX t) (coe_su2RotX t)

/-- $N$-qubit representation of `su2RotY t` equals $\exp(-i t J_y)$. -/
theorem qubitSU2Rep_su2RotY (N : ℕ) (t : ℝ) :
    (qubitSU2Rep N (su2RotY t) : QubitSpace N →ₗ[ℂ] QubitSpace N) =
      opExp ((-Complex.I * t) • collectiveSpinY N) := by
  rw [collectiveSpinY_def]; simp_rw [← singleSiteOp_pauliYMat]
  exact qubitSU2Rep_pauliRot_eq_opExp N t _ pauliYMat_mul_self (su2RotY t) (coe_su2RotY t)

/-- $N$-qubit representation of `su2RotZ t` equals $\exp(-i t J_z)$. -/
theorem qubitSU2Rep_su2RotZ (N : ℕ) (t : ℝ) :
    (qubitSU2Rep N (su2RotZ t) : QubitSpace N →ₗ[ℂ] QubitSpace N) =
      opExp ((-Complex.I * t) • collectiveSpinZ N) := by
  rw [collectiveSpinZ_def]; simp_rw [← singleSiteOp_pauliZMat]
  exact qubitSU2Rep_pauliRot_eq_opExp N t _ pauliZMat_map_sq (su2RotZ t) (coe_su2RotZ t)

private lemma hasDerivAt_qubitSU2Rep_of_eq_opExp {N : ℕ} {γ : ℝ → SU2}
    {A : QubitSpace N →ₗ[ℂ] QubitSpace N} (ψ : QubitSpace N) (h : ∀ t : ℝ,
      (qubitSU2Rep N (γ t) : QubitSpace N →ₗ[ℂ] QubitSpace N) = opExp ((-Complex.I * t) • A)) :
    HasDerivAt (fun t : ℝ ↦ qubitSU2Rep N (γ t) ψ) (-Complex.I • A ψ) 0 := by
  have heq : (fun t : ℝ ↦ qubitSU2Rep N (γ t) ψ) =
      fun t : ℝ ↦ opExp ((t : ℂ) • (-Complex.I • A)) ψ := funext fun t ↦ by
    simpa [smul_smul, mul_comm] using DFunLike.congr_fun (h t) ψ
  rw [heq]; simpa using hasDerivAt_opExp_smul_apply (-Complex.I • A) ψ 0

/-- Infinitesimal generator derivative of `qubitSU2Rep N (su2RotX t) ψ` at $t = 0$. -/
theorem hasDerivAt_qubitSU2Rep_su2RotX (N : ℕ) (ψ : QubitSpace N) :
    HasDerivAt (fun t : ℝ ↦ qubitSU2Rep N (su2RotX t) ψ) (-Complex.I • collectiveSpinX N ψ) 0 :=
  hasDerivAt_qubitSU2Rep_of_eq_opExp ψ (qubitSU2Rep_su2RotX N)

/-- Infinitesimal generator derivative of `qubitSU2Rep N (su2RotY t) ψ` at $t = 0$. -/
theorem hasDerivAt_qubitSU2Rep_su2RotY (N : ℕ) (ψ : QubitSpace N) :
    HasDerivAt (fun t : ℝ ↦ qubitSU2Rep N (su2RotY t) ψ) (-Complex.I • collectiveSpinY N ψ) 0 :=
  hasDerivAt_qubitSU2Rep_of_eq_opExp ψ (qubitSU2Rep_su2RotY N)

/-- Infinitesimal generator derivative of `qubitSU2Rep N (su2RotZ t) ψ` at $t = 0$. -/
theorem hasDerivAt_qubitSU2Rep_su2RotZ (N : ℕ) (ψ : QubitSpace N) :
    HasDerivAt (fun t : ℝ ↦ qubitSU2Rep N (su2RotZ t) ψ) (-Complex.I • collectiveSpinZ N ψ) 0 :=
  hasDerivAt_qubitSU2Rep_of_eq_opExp ψ (qubitSU2Rep_su2RotZ N)

section SymPowerRotDeriv

open scoped ContDiff Manifold Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma hasDerivAt_symPowerModel_pauliRot (d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M * M = 1) (w : EuclideanSpace ℂ (Fin (d + 1))) :
    HasDerivAt (fun t : ℝ ↦ symPowerModelGL d (pauliRotGL M hM ((t / 2 : ℝ) : ℂ)) w)
      (-Complex.I • (((1 / 2 : ℝ) : ℂ) • spinGenOfMatrix d M w)) 0 := by
  let V := EuclideanSpace ℂ (Fin (d + 1)); let σ := symPowerModelGL d
  let hσ := (isPolynomialRep_symPowerModelGL d).isRationalRep
  let v₀ : TangentSpace 𝓘(ℂ, ℂ) (0 : ℂ) := (NormedSpace.fromTangentSpace (𝕜 := ℂ) 0).symm 1
  have hv₀ : NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ) v₀ = 1 :=
    (NormedSpace.fromTangentSpace (𝕜 := ℂ) 0).apply_symm_apply 1
  have hγ_diff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) (pauliRotGL M hM) 0 :=
    (ContMDiff.of_comp_isOpenEmbedding (n := ω) Units.isOpenEmbedding_val
      (((Complex.contDiff_cos.smul contDiff_const).sub ((contDiff_const.mul
        Complex.contDiff_sin).smul contDiff_const)).contMDiff : ContMDiff 𝓘(ℂ)
        𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) ω (Units.val ∘ pauliRotGL M hM))).mdifferentiable
      (by simp) 0
  have hact : MDifferentiableAt 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) 𝓘(ℂ, V)
      (fun g : GL (Fin 2) ℂ ↦ σ g w) 1 := (((ContinuousLinearMap.apply ℂ V
        w).contDiff.contMDiff.comp hσ.contMDiff_toContinuousLinearMap).congr fun g ↦
      Module.End.toContinuousLinearMap_apply _ _).mdifferentiable (by simp) 1
  have hmf : mfderiv 𝓘(ℂ) 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) (pauliRotGL M hM) 0 v₀ =
      (-Complex.I • M : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hu := mvfderiv_comp_apply_of_eq 0 ((Units.contMDiff_val (𝕜 := ℂ)
      (R := Matrix (Fin 2) (Fin 2) ℂ) (n := ω)).mdifferentiable (by simp) 1) hγ_diff
      (pauliRotGL_zero M hM) v₀
    have hfd : fderiv ℂ (Units.val ∘ pauliRotGL M hM) 0 =
        ContinuousLinearMap.toSpanSingleton ℂ (-Complex.I • M) := by
      have hsub : (Units.val ∘ pauliRotGL M hM) =
          (fun y ↦ Complex.cos y • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
            fun y ↦ (Complex.I * Complex.sin y) • M := rfl
      rw [hsub]
      simpa [Complex.cos_zero, Complex.sin_zero] using (((Complex.hasDerivAt_cos
        (0 : ℂ)).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).sub (((Complex.hasDerivAt_sin
          (0 : ℂ)).const_mul Complex.I).smul_const M)).hasFDerivAt.fderiv
    have hid : mvfderiv 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ)
        (Units.val : GL (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) 1
        (mfderiv 𝓘(ℂ) 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) (pauliRotGL M hM) 0 v₀) =
        mfderiv 𝓘(ℂ) 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) (pauliRotGL M hM) 0 v₀ := by
      rw [Units.mvfderiv_val]; exact ContinuousLinearMap.id_apply _
    rw [(hu.trans hid).symm, TauCeti.mvfderiv_eq_fderiv_apply]
    change fderiv ℂ (Units.val ∘ pauliRotGL M hM) 0
      (NormedSpace.fromTangentSpace (𝕜 := ℂ) 0 v₀) = -Complex.I • M
    rw [hfd, hv₀, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hf_hd : HasDerivAt (fun z : ℂ ↦ σ (pauliRotGL M hM z) w)
      (-Complex.I • spinGenOfMatrix d M w) 0 := by
    have hder : deriv (fun z : ℂ ↦ σ (pauliRotGL M hM z) w) 0 =
        -Complex.I • spinGenOfMatrix d M w := by
      trans mvfderiv 𝓘(ℂ) (fun z : ℂ ↦ σ (pauliRotGL M hM z) w) 0 v₀
      · rw [TauCeti.mvfderiv_eq_fderiv_apply]
        change _ = fderiv ℂ _ 0 (NormedSpace.fromTangentSpace 0 v₀); rw [hv₀]; rfl
      · exact (mvfderiv_comp_apply_of_eq (g := fun g : GL (Fin 2) ℂ ↦ σ g w) 0 hact hγ_diff
          (pauliRotGL_zero M hM) v₀).trans ((hσ.mvfderiv_apply_one w _).trans (by
          rw [hmf, map_smul, LinearMap.smul_apply, spinGenOfMatrix_def]))
    exact hder ▸ (mdifferentiableAt_iff_differentiableAt.mp
      (hact.comp_of_eq (0 : ℂ) hγ_diff (pauliRotGL_zero M hM))).hasDerivAt
  have hdiv : HasDerivAt (fun t : ℝ ↦ ((t / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) 0 := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one,
      Complex.real_smul, mul_one] using
      Complex.ofRealCLM.hasDerivAt.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).div_const 2)
  have hres := hf_hd.scomp_of_eq (0 : ℝ) hdiv (by simp)
  rw [smul_smul, mul_comm, ← smul_smul] at hres; exact hres

end SymPowerRotDeriv

private lemma hasDerivAt_symPowerModel_pauli (d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M * M = 1) (γ : ℝ → SU2)
    (hγ : ∀ t : ℝ, (γ t : Matrix (Fin 2) (Fin 2) ℂ) = pauliRotMat M (t / 2 : ℝ))
    (w : EuclideanSpace ℂ (Fin (d + 1))) :
    HasDerivAt (fun t : ℝ ↦ symPowerModel d (γ t) w)
      (-Complex.I • (((1 / 2 : ℝ) : ℂ) • spinGenOfMatrix d M w)) 0 := by
  have heq : (fun t : ℝ ↦ symPowerModel d (γ t) w) =
      fun t : ℝ ↦ symPowerModelGL d (pauliRotGL M hM (t / 2 : ℝ)) w := funext fun t ↦ by
    have hg : toGL (γ t) = pauliRotGL M hM (t / 2 : ℝ) := Units.ext (by simp [hγ t, pauliRotGL])
    simp [symPowerModel_apply, symPowerModelGL_apply, hg]
  rw [heq]; exact hasDerivAt_symPowerModel_pauliRot d M hM w

/-- Infinitesimal generator derivative of `symPowerModel d (su2RotX t) w` at $t = 0$. -/
theorem hasDerivAt_symPowerModel_su2RotX (d : ℕ) (w : EuclideanSpace ℂ (Fin (d + 1))) :
    HasDerivAt (fun t : ℝ ↦ symPowerModel d (su2RotX t) w) (-Complex.I • spinGenX d w) 0 := by
  rw [spinGenX_def]
  exact hasDerivAt_symPowerModel_pauli d _ pauliXMat_map_sq su2RotX coe_su2RotX w

/-- Infinitesimal generator derivative of `symPowerModel d (su2RotY t) w` at $t = 0$. -/
theorem hasDerivAt_symPowerModel_su2RotY (d : ℕ) (w : EuclideanSpace ℂ (Fin (d + 1))) :
    HasDerivAt (fun t : ℝ ↦ symPowerModel d (su2RotY t) w) (-Complex.I • spinGenY d w) 0 := by
  rw [spinGenY_def]
  exact hasDerivAt_symPowerModel_pauli d pauliYMat pauliYMat_mul_self su2RotY coe_su2RotY w

/-- Infinitesimal generator derivative of `symPowerModel d (su2RotZ t) w` at $t = 0$. -/
theorem hasDerivAt_symPowerModel_su2RotZ (d : ℕ) (w : EuclideanSpace ℂ (Fin (d + 1))) :
    HasDerivAt (fun t : ℝ ↦ symPowerModel d (su2RotZ t) w) (-Complex.I • spinGenZ d w) 0 := by
  rw [spinGenZ_def]
  exact hasDerivAt_symPowerModel_pauli d _ pauliZMat_map_sq su2RotZ coe_su2RotZ w

private lemma mem_of_hasDerivAt_qubitSU2Rep {N : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    {γ : ℝ → SU2} {A : QubitSpace N →ₗ[ℂ] QubitSpace N} (hγ0 : γ 0 = 1)
    (hderiv : ∀ v : QubitSpace N,
      HasDerivAt (fun t : ℝ ↦ qubitSU2Rep N (γ t) v) (-Complex.I • A v) 0)
    {v : QubitSpace N} (hv : v ∈ U.toSubmodule) : A v ∈ U.toSubmodule := by
  have hmem (t : ℝ) : slope (fun s : ℝ ↦ qubitSU2Rep N (γ s) v) 0 t ∈ U.toSubmodule := by
    by_cases ht : t = 0
    · subst ht; simp [slope]
    · rw [slope_def_module, sub_zero]
      have hv_t : qubitSU2Rep N (γ t) v ∈ U.toSubmodule := U.apply_mem_toSubmodule (γ t) hv
      simpa only [← Complex.ofReal_inv, ← Complex.coe_smul] using
        U.toSubmodule.smul_mem ((t : ℂ)⁻¹)
          (U.toSubmodule.sub_mem hv_t (by rw [hγ0, map_one]; exact hv))
  have hlim : -Complex.I • A v ∈ U.toSubmodule :=
    U.toSubmodule.isClosed_of_finiteDimensional.mem_of_tendsto
      ((hasDerivAt_iff_tendsto_slope).mp (hderiv v)) (Filter.Eventually.of_forall hmem)
  simpa [smul_smul] using U.toSubmodule.smul_mem Complex.I hlim

/-- Any $\mathrm{SU}(2)$ subrepresentation of `qubitSU2Rep N` is invariant under $J_x$. -/
theorem collectiveSpinX_mem_of_mem {N : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation) {v : QubitSpace N}
    (hv : v ∈ U.toSubmodule) : collectiveSpinX N v ∈ U.toSubmodule :=
  mem_of_hasDerivAt_qubitSU2Rep U su2RotX_zero (hasDerivAt_qubitSU2Rep_su2RotX N) hv

/-- Any $\mathrm{SU}(2)$ subrepresentation of `qubitSU2Rep N` is invariant under $J_y$. -/
theorem collectiveSpinY_mem_of_mem {N : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation) {v : QubitSpace N}
    (hv : v ∈ U.toSubmodule) : collectiveSpinY N v ∈ U.toSubmodule :=
  mem_of_hasDerivAt_qubitSU2Rep U su2RotY_zero (hasDerivAt_qubitSU2Rep_su2RotY N) hv

/-- Any $\mathrm{SU}(2)$ subrepresentation of `qubitSU2Rep N` is invariant under $J_z$. -/
theorem collectiveSpinZ_mem_of_mem {N : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation) {v : QubitSpace N}
    (hv : v ∈ U.toSubmodule) : collectiveSpinZ N v ∈ U.toSubmodule :=
  mem_of_hasDerivAt_qubitSU2Rep U su2RotZ_zero (hasDerivAt_qubitSU2Rep_su2RotZ N) hv

private lemma intertwining_gen_of_intertwining {N d : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (φ : U.toSubmodule →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)))
    (hφ : ∀ (g : SU2) (v : U.toSubmodule), φ (U.toRepresentation g v) = symPowerModel d g (φ v))
    {γ : ℝ → SU2} {A : QubitSpace N →ₗ[ℂ] QubitSpace N}
    {B : EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1))}
    (hA_mem : ∀ v : U.toSubmodule, A v.1 ∈ U.toSubmodule)
    (hderiv_Q : ∀ v : QubitSpace N,
      HasDerivAt (fun t : ℝ ↦ qubitSU2Rep N (γ t) v) (-Complex.I • A v) 0)
    (hderiv_M : ∀ w : EuclideanSpace ℂ (Fin (d + 1)),
      HasDerivAt (fun t : ℝ ↦ symPowerModel d (γ t) w) (-Complex.I • B w) 0)
    (v : U.toSubmodule) : φ ⟨A v.1, hA_mem v⟩ = B (φ v) := by
  let Av : U.toSubmodule := ⟨A v.1, hA_mem v⟩
  let f : ℝ → U.toSubmodule := fun t ↦ U.toRepresentation (γ t) v
  have hf_deriv : HasDerivAt f (-Complex.I • Av) 0 := by
    have hval := Asymptotics.isLittleO_iff.mp ((hasDerivAt_iff_isLittleO).mp (hderiv_Q v.1))
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; exact fun c hc ↦ hval hc
  let φCLM : U.toSubmodule →L[ℝ] EuclideanSpace ℂ (Fin (d + 1)) :=
    ⟨φ.restrictScalars ℝ, (φ.restrictScalars ℝ).continuous_of_finiteDimensional⟩
  have hL : HasDerivAt (fun t : ℝ ↦ φ (f t)) (-Complex.I • φ Av) 0 := by
    simpa only [Function.comp_def, map_smul, ContinuousLinearMap.coe_mk', φCLM,
      LinearMap.coe_restrictScalars] using φCLM.hasFDerivAt.comp_hasDerivAt 0 hf_deriv
  have hR : HasDerivAt (fun t : ℝ ↦ φ (f t)) (-Complex.I • B (φ v)) 0 := by
    rw [show (fun t : ℝ ↦ φ (f t)) = fun t : ℝ ↦ symPowerModel d (γ t) (φ v) from
      funext fun t ↦ hφ (γ t) v]; exact hderiv_M (φ v)
  exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) (hL.unique hR)

/-- Intertwiner from `U` to `symPowerModel d` intertwines $J_x$ with `spinGenX d`. -/
theorem intertwining_collectiveSpinX_of_intertwining {N d : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (φ : U.toSubmodule →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)))
    (hφ : ∀ g v, φ (U.toRepresentation g v) = symPowerModel d g (φ v)) (v : U.toSubmodule) :
    φ ⟨collectiveSpinX N v.1, collectiveSpinX_mem_of_mem U v.2⟩ = spinGenX d (φ v) :=
  intertwining_gen_of_intertwining U φ hφ (fun w ↦ collectiveSpinX_mem_of_mem U w.2)
    (hasDerivAt_qubitSU2Rep_su2RotX N) (hasDerivAt_symPowerModel_su2RotX d) v

/-- Intertwiner from `U` to `symPowerModel d` intertwines $J_y$ with `spinGenY d`. -/
theorem intertwining_collectiveSpinY_of_intertwining {N d : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (φ : U.toSubmodule →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)))
    (hφ : ∀ g v, φ (U.toRepresentation g v) = symPowerModel d g (φ v)) (v : U.toSubmodule) :
    φ ⟨collectiveSpinY N v.1, collectiveSpinY_mem_of_mem U v.2⟩ = spinGenY d (φ v) :=
  intertwining_gen_of_intertwining U φ hφ (fun w ↦ collectiveSpinY_mem_of_mem U w.2)
    (hasDerivAt_qubitSU2Rep_su2RotY N) (hasDerivAt_symPowerModel_su2RotY d) v

/-- Intertwiner from `U` to `symPowerModel d` intertwines $J_z$ with `spinGenZ d`. -/
theorem intertwining_collectiveSpinZ_of_intertwining {N d : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (φ : U.toSubmodule →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)))
    (hφ : ∀ g v, φ (U.toRepresentation g v) = symPowerModel d g (φ v)) (v : U.toSubmodule) :
    φ ⟨collectiveSpinZ N v.1, collectiveSpinZ_mem_of_mem U v.2⟩ = spinGenZ d (φ v) :=
  intertwining_gen_of_intertwining U φ hφ (fun w ↦ collectiveSpinZ_mem_of_mem U w.2)
    (hasDerivAt_qubitSU2Rep_su2RotZ N) (hasDerivAt_symPowerModel_su2RotZ d) v

end OneParameterRotations

end Papers.arxiv_2604_14798
