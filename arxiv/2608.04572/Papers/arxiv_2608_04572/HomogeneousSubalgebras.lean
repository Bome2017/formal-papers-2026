module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshab Chandra Bakshi, Indrajit Ghosh,
   Sumit Kumar, "A Complete Characterization of Regular Inclusions of Finite Dimensional
   $C^*$-algebras", arXiv:2608.04572, https://arxiv.org/abs/2608.04572. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Center
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Papers.arxiv_2608_04572.IrreducibleReps
public import Papers.arxiv_2608_04572.MatrixCharacterization

import Mathlib.Algebra.Star.Center
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# Regular MASAs and Homogeneous Subalgebras of $\mathrm{M}_n(\mathbb{C})$

Formalizes maximal abelian self-adjoint subalgebras (MASAs), regular abelian subalgebras of
$\mathrm{M}_n(\mathbb{C})$, homogeneous and $d$-homogeneous $C^*$-algebras, finite-dimensional and
spatial characterizations of homogeneity, and the equivalence of regularity, groupoid regularity,
and unitary regularity for homogeneous unital $C^*$-subalgebras of $\mathrm{M}_n(\mathbb{C})$ from
Bakshi, Ghosh, and Kumar (`arXiv:2608.04572`) under standard Lean axioms.

## Main declarations

- **Maximal abelian subalgebras and regular MASAs of $\mathrm{M}_n(\mathbb{C})$**:
  - `IsMASA`, `isMASA_def`, `isMASA_iff`, `isMASA_iff_centralizer_eq`,
    `isMASA_map_starAlgEquiv_iff`.
  - `abelianDeltaSubalgebra`, `abelianDeltaSubalgebra_def`,
    `isAbelianSubalgebra_abelianDeltaSubalgebra`, `isUnitaryRegular_abelianDeltaSubalgebra`,
    `isGroupoidRegular_abelianDeltaSubalgebra`, `isRegular_abelianDeltaSubalgebra`.
  - `isRegular_abelian_subalgebra_cstarMatrix_iff`, `isMASA_abelianDeltaSubalgebra_iff`,
    `isMASA_and_isRegular_abelianDeltaSubalgebra_iff`, `isMASA_and_isRegular_cstarMatrix_iff`.
- **Homogeneous $C^*$-algebras and matrix inclusions**:
  - `IsDHomogeneous`, `isDHomogeneous_def`, `isDHomogeneous_iff`, `IsHomogeneousCStarAlgebra`,
    `isHomogeneousCStarAlgebra_def`, `isHomogeneousCStarAlgebra_iff`.
  - `isDHomogeneous_of_starAlgEquiv`, `isHomogeneousCStarAlgebra_of_starAlgEquiv`,
    `isDHomogeneous_multiMatrixCStar_iff`, `isHomogeneousCStarAlgebra_multiMatrixCStar_iff`,
    `isDHomogeneous_cstarMatrix`, `isHomogeneousCStarAlgebra_cstarMatrix`.
  - `isHomogeneousCStarAlgebra_finiteDimensional_iff`,
    `isHomogeneousCStarAlgebra_finiteDimensional_nontrivial_iff`.
  - `isHomogeneousCStarAlgebra_blockDiagSubalgebra_iff`,
    `isHomogeneousCStarAlgebra_of_starAlgEquiv_blockDiagSubalgebra_iff`,
    `isHomogeneousCStarAlgebra_of_unitary_conj_blockDiagSubalgebra_iff`,
    `isHomogeneousCStarAlgebra_subalgebra_cstarMatrix_iff`.
- **Regularity coincidence and sharpness**:
  - `isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra`,
    `homogeneous_subalgebra_regularity_tfae`,
    `not_isHomogeneousCStarAlgebra_and_isRegular_and_not_isUnitaryRegular_example`.

## Source correspondence

- `sections/char_reg_sub_mn.tex`:
  - `\label{cor:reg_masa_mn}`: `IsMASA`, `abelianDeltaSubalgebra`,
    `isRegular_abelian_subalgebra_cstarMatrix_iff`, `isMASA_abelianDeltaSubalgebra_iff`,
    `isMASA_and_isRegular_abelianDeltaSubalgebra_iff`, `isMASA_and_isRegular_cstarMatrix_iff`.
  - Homogeneous $C^*$-algebra definition and finite-dimensional structure (`lines 336–382`):
    `IsDHomogeneous`, `IsHomogeneousCStarAlgebra`,
    `isHomogeneousCStarAlgebra_finiteDimensional_iff`,
    `isHomogeneousCStarAlgebra_finiteDimensional_nontrivial_iff`.
  - `\label{homogenity}`: `isHomogeneousCStarAlgebra_blockDiagSubalgebra_iff`,
    `isHomogeneousCStarAlgebra_of_starAlgEquiv_blockDiagSubalgebra_iff`,
    `isHomogeneousCStarAlgebra_of_unitary_conj_blockDiagSubalgebra_iff`,
    `isHomogeneousCStarAlgebra_subalgebra_cstarMatrix_iff`.
  - `\label{cor:hom-imply-reg-coincide}`:
    `isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra`,
    `homogeneous_subalgebra_regularity_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2608_04572

/-! ### Scoped Finite-Dimensionality and Norm-Closedness Instances -/

/-- Square matrix $C^*$-algebras over a finite index type are finite-dimensional over $\mathbb{C}$.
-/
scoped instance instFiniteDimensionalCStarMatrixOfFinite (m : Type*) [Finite m] :
    FiniteDimensional ℂ (CStarMatrix m m ℂ) :=
  Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ) (m := m) (n := m))

/-- Every unital $\ast$-subalgebra of a finite-dimensional normed $\ast$-algebra over $\mathbb{C}$
is norm-closed, equipping `StarSubalgebra ℂ A` with `StarSubalgebra.cstarAlgebra`. -/
scoped instance instIsClosedStarSubalgebraOfFiniteDimensional {A : Type*} [NormedRing A]
    [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A] [FiniteDimensional ℂ A]
    (B : StarSubalgebra ℂ A) :
    IsClosed (B : Set A) :=
  B.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional

/-! ### Part 1: Regular Abelian Subalgebras and MASAs -/

section RegularMASA

/-- A unital $\ast$-subalgebra $D \subseteq A$ of a complex $C^*$-algebra $A$ is a **maximal
abelian self-adjoint subalgebra** (**MASA**) if it is norm-closed, abelian, and maximal among
norm-closed abelian unital $\ast$-subalgebras of $A$. -/
def IsMASA {A : Type*} [CStarAlgebra A] (D : StarSubalgebra ℂ A) : Prop :=
  IsClosed (D : Set A) ∧ IsAbelianSubalgebra D ∧
    ∀ E : StarSubalgebra ℂ A, IsClosed (E : Set A) → IsAbelianSubalgebra E → D ≤ E → D = E

/-- Definitional unfolding of `IsMASA`. -/
theorem isMASA_def {A : Type*} [CStarAlgebra A] (D : StarSubalgebra ℂ A) :
    IsMASA D =
      (IsClosed (D : Set A) ∧ IsAbelianSubalgebra D ∧
        ∀ E : StarSubalgebra ℂ A,
          IsClosed (E : Set A) → IsAbelianSubalgebra E → D ≤ E → D = E) := rfl

/-- Logical characterization of `IsMASA`. -/
@[simp, grind =] theorem isMASA_iff {A : Type*} [CStarAlgebra A] {D : StarSubalgebra ℂ A} :
    IsMASA D ↔
      IsClosed (D : Set A) ∧ IsAbelianSubalgebra D ∧
        ∀ E : StarSubalgebra ℂ A,
          IsClosed (E : Set A) → IsAbelianSubalgebra E → D ≤ E → D = E := Iff.rfl

private lemma mem_of_isSelfAdjoint_of_commute_isMASA {A : Type*} [CStarAlgebra A]
    {D : StarSubalgebra ℂ A} (hM : IsMASA D) {a : A} (ha_sa : star a = a)
    (ha_comm : ∀ d ∈ D, d * a = a * d) : a ∈ D := by
  obtain ⟨_, hD_ab, hmax⟩ := hM
  let S : Set A := (D : Set A) ∪ {a}
  have hS_star : ∀ z ∈ S, star z ∈ S := by
    rintro z (hz | rfl)
    · exact Or.inl (star_mem hz)
    · exact Or.inr ha_sa
  have hS_comm : ∀ u ∈ S, ∀ v ∈ S, u * v = v * u := by
    rintro u (hu | rfl) v (hv | rfl)
    · exact hD_ab u hu v hv
    · exact ha_comm u hu
    · exact (ha_comm v hv).symm
    · rfl
  have _ : IsMulCommutative (StarAlgebra.adjoin ℂ S) :=
    StarAlgebra.isMulCommutative_adjoin ℂ
      (fun z hz ↦ ⟨hS_comm (star z) (hS_star z hz) z hz⟩)
      (fun u hu v hv _ ↦ hS_comm u hu v hv)
      (fun u hu v hv _ ↦ hS_comm u hu (star v) (hS_star v hv))
  let E : StarSubalgebra ℂ A := (StarAlgebra.adjoin ℂ S).topologicalClosure
  have hE_closed : IsClosed (E : Set A) := StarSubalgebra.isClosed_topologicalClosure _
  have _ : IsMulCommutative E := StarSubalgebra.isMulCommutative_topologicalClosure _
  have hE_ab : IsAbelianSubalgebra E := fun _ hx _ hy ↦ setLike_mul_comm hx hy
  have hDE : D ≤ E := fun d hd ↦
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ S (Or.inl hd))
  have hEq : D = E := hmax E hE_closed hE_ab hDE
  exact hEq.symm ▸ StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ S (Or.inr rfl))

/-- **Relative-commutant characterization of a MASA.** A norm-closed unital $\ast$-subalgebra
$D \subseteq A$ of a $C^*$-algebra $A$ is a MASA if and only if its centralizer
$(D : \mathrm{Set}\,A).\mathrm{centralizer} = \{x \in A \mid \forall d \in D,\, d x = x d\}$
coincides with $D$. -/
theorem isMASA_iff_centralizer_eq {A : Type*} [CStarAlgebra A] {D : StarSubalgebra ℂ A}
    (hD : IsClosed (D : Set A)) :
    IsMASA D ↔ (D : Set A).centralizer = (D : Set A) := by
  refine ⟨fun hM ↦ Set.Subset.antisymm (fun x hx ↦ ?_) (fun y hy d hd ↦ hM.2.1 d hd y hy),
    fun hc ↦ ⟨hD, fun x hx y hy ↦ ?_, fun E _ hE_ab hDE ↦ le_antisymm hDE fun x hxE ↦ ?_⟩⟩
  · have hx_comm : ∀ d ∈ D, d * x = x * d := fun d hd ↦ hx d hd
    have hsx_comm : ∀ d ∈ D, d * star x = star x * d := fun d hd ↦ by
      have h1 := hx (star d) (star_mem hd)
      simpa [star_mul, star_star] using (congrArg star h1).symm
    let b₁ : A := (2⁻¹ : ℂ) • (x + star x)
    let b₂ : A := (-(2⁻¹ : ℂ) * Complex.I) • (x - star x)
    have hb₁_sa : star b₁ = b₁ := by
      simp [b₁, star_smul, star_add, add_comm]
    have hb₂_sa : star b₂ = b₂ := by
      simp [b₂, star_smul, neg_mul, smul_sub, sub_eq_add_neg, add_comm]
    have hb₁_comm : ∀ d ∈ D, d * b₁ = b₁ * d := fun d hd ↦ by
      simp only [b₁, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hx_comm d hd, hsx_comm d hd]
    have hb₂_comm : ∀ d ∈ D, d * b₂ = b₂ * d := fun d hd ↦ by
      simp only [b₂, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hx_comm d hd, hsx_comm d hd]
    have hb₁_mem : b₁ ∈ D := mem_of_isSelfAdjoint_of_commute_isMASA hM hb₁_sa hb₁_comm
    have hb₂_mem : b₂ ∈ D := mem_of_isSelfAdjoint_of_commute_isMASA hM hb₂_sa hb₂_comm
    have hx_eq : x = b₁ + Complex.I • b₂ := by
      simp only [b₁, b₂, smul_smul, smul_add, smul_sub]
      rw [show Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) by
        rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring]
      module
    rw [hx_eq]
    exact D.add_mem hb₁_mem (SMulMemClass.smul_mem Complex.I hb₂_mem)
  · have hyc : y ∈ (D : Set A).centralizer := hc.symm ▸ hy
    exact hyc x hx
  · have hxc : x ∈ (D : Set A).centralizer := fun d hd ↦ hE_ab d (hDE hd) x hxE
    exact SetLike.mem_coe.mp (hc ▸ hxc)

/-- `IsMASA` is preserved under any $\ast$-isomorphism between unital $C^*$-algebras. -/
theorem isMASA_map_starAlgEquiv_iff {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (σ : A₁ ≃⋆ₐ[ℂ] A₂) (D : StarSubalgebra ℂ A₁) :
    IsMASA (D.map σ.toStarAlgHom) ↔ IsMASA D := by
  let h : A₁ ≃ₜ A₂ :=
    { toEquiv := σ.toEquiv
      continuous_toFun := (StarAlgEquiv.isometry σ).continuous
      continuous_invFun := (StarAlgEquiv.isometry σ.symm).continuous }
  have hclosed_iff : IsClosed ((D.map σ.toStarAlgHom : StarSubalgebra ℂ A₂) : Set A₂) ↔
      IsClosed (D : Set A₁) := by
    change IsClosed (σ '' (D : Set A₁)) ↔ IsClosed (D : Set A₁)
    refine ⟨fun hc ↦ ?_, fun hc ↦ h.isClosedMap _ hc⟩
    have hpre : h ⁻¹' (σ '' (D : Set A₁)) = (D : Set A₁) := Set.preimage_image_eq _ σ.injective
    exact hpre ▸ hc.preimage h.continuous
  by_cases hD : IsClosed (D : Set A₁)
  · have hD₂ : IsClosed ((D.map σ.toStarAlgHom : StarSubalgebra ℂ A₂) : Set A₂) :=
      hclosed_iff.mpr hD
    rw [isMASA_iff_centralizer_eq hD₂, isMASA_iff_centralizer_eq hD]
    refine ⟨fun hc ↦ Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx d hd ↦ ?_),
      fun hc ↦ Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
    · have hσx : σ x ∈ ((D.map σ.toStarAlgHom : StarSubalgebra ℂ A₂) : Set A₂).centralizer := by
        rintro _ ⟨d, hd, rfl⟩
        change σ d * σ x = σ x * σ d
        rw [← map_mul, ← map_mul, hx d hd]
      rw [hc] at hσx
      obtain ⟨d, hd, hdx⟩ := hσx
      exact σ.injective hdx ▸ hd
    · have hσx : σ x ∈ ((D.map σ.toStarAlgHom : StarSubalgebra ℂ A₂) : Set A₂).centralizer := by
        rw [hc]; exact ⟨x, hx, rfl⟩
      have hmul : σ (d * x) = σ (x * d) := by
        rw [map_mul, map_mul]
        exact hσx (σ d) ⟨d, hd, rfl⟩
      exact σ.injective hmul
    · have hsymm : σ.symm y ∈ (D : Set A₁).centralizer := fun d hd ↦ by
        have hmul : σ (d * σ.symm y) = σ (σ.symm y * d) := by
          rw [map_mul, map_mul, σ.apply_symm_apply]
          exact hy (σ d) ⟨d, hd, rfl⟩
        exact σ.injective hmul
      rw [hc] at hsymm
      exact ⟨σ.symm y, hsymm, σ.apply_symm_apply y⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      rintro _ ⟨d, hd, rfl⟩
      have hxc : x ∈ (D : Set A₁).centralizer := hc.symm ▸ hx
      change σ d * σ x = σ x * σ d
      rw [← map_mul, ← map_mul, hxc d hd]
  · exact ⟨fun hM ↦ (hD (hclosed_iff.mp hM.1)).elim, fun hM ↦ (hD hM.1).elim⟩

/-- The uniform block-scalar abelian $C^*$-subalgebra
$\Delta_p = \bigoplus_{j=1}^{n/p} (\mathbb{C} \otimes \mathbb{I}_p) \subseteq
\mathrm{M}_n(\mathbb{C})$ associated to a divisor $p \mid n$. -/
noncomputable def abelianDeltaSubalgebra (n p : ℕ) (hp : p ∣ n) :
    StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  deltaSubalgebra 1 p (n / p) n (by rw [one_mul]; exact Nat.mul_div_cancel' hp)

/-- Definitional unfolding of `abelianDeltaSubalgebra`. -/
theorem abelianDeltaSubalgebra_def (n p : ℕ) (hp : p ∣ n) :
    abelianDeltaSubalgebra n p hp =
      deltaSubalgebra 1 p (n / p) n (by rw [one_mul]; exact Nat.mul_div_cancel' hp) := rfl

private lemma cstarMatrix_fin_one_mul_comm (A B : CStarMatrix (Fin 1) (Fin 1) ℂ) :
    A * B = B * A := by
  ext i j
  fin_cases i; fin_cases j
  simp [CStarMatrix.mul_apply, mul_comm]

/-- For every divisor $p \mid n$, `abelianDeltaSubalgebra n p hp` is an abelian subalgebra of
$\mathrm{M}_n(\mathbb{C})$. -/
theorem isAbelianSubalgebra_abelianDeltaSubalgebra (n p : ℕ) (hp : p ∣ n) :
    IsAbelianSubalgebra (abelianDeltaSubalgebra n p hp) := by
  rw [abelianDeltaSubalgebra_def, deltaSubalgebra_def]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [← map_mul, ← map_mul]
  congr 1
  funext j
  exact cstarMatrix_fin_one_mul_comm (x j) (y j)

/-- For every divisor $p \mid n$, `abelianDeltaSubalgebra n p hp` is unitarily regular in
$\mathrm{M}_n(\mathbb{C})$. -/
theorem isUnitaryRegular_abelianDeltaSubalgebra {n p : ℕ} (hp : p ∣ n) :
    IsUnitaryRegular (abelianDeltaSubalgebra n p hp) := by
  rw [abelianDeltaSubalgebra_def]
  exact isUnitaryRegular_deltaSubalgebra _

/-- For every divisor $p \mid n$, `abelianDeltaSubalgebra n p hp` is groupoid regular in
$\mathrm{M}_n(\mathbb{C})$. -/
theorem isGroupoidRegular_abelianDeltaSubalgebra {n p : ℕ} (hp : p ∣ n) :
    IsGroupoidRegular (abelianDeltaSubalgebra n p hp) :=
  (isUnitaryRegular_abelianDeltaSubalgebra hp).isGroupoidRegular

/-- For every divisor $p \mid n$, `abelianDeltaSubalgebra n p hp` is regular in
$\mathrm{M}_n(\mathbb{C})$. -/
theorem isRegular_abelianDeltaSubalgebra {n p : ℕ} (hp : p ∣ n) :
    IsRegular (abelianDeltaSubalgebra n p hp) :=
  (isUnitaryRegular_abelianDeltaSubalgebra hp).isRegular

/-- **Characterization of regular abelian unital subalgebras of $\mathrm{M}_n(\mathbb{C})$.**
For $n > 0$, an abelian unital $\ast$-subalgebra $D \subseteq \mathrm{M}_n(\mathbb{C})$ is regular
if and only if it is unitarily conjugate to $\Delta_p = \bigoplus_{1}^{n/p}
(\mathbb{C} \otimes \mathbb{I}_p)$ for some divisor $p \mid n$. -/
theorem isRegular_abelian_subalgebra_cstarMatrix_iff {n : ℕ} (hn0 : 0 < n)
    {D : StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ)} (hD : IsAbelianSubalgebra D) :
    IsRegular D ↔
      ∃ (p : ℕ) (hp : p ∣ n) (u : unitary (CStarMatrix (Fin n) (Fin n) ℂ)),
        D.map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom = abelianDeltaSubalgebra n p hp := by
  refine ⟨fun hreg ↦ ?_, fun ⟨p, hp, u, hmap⟩ ↦ ?_⟩
  · obtain ⟨k, d, pVec, hn, u, hd, hpVec, hmap, hp_eq⟩ :=
      (isRegular_subalgebra_cstarMatrix_iff hn0 D).mp hreg
    have hbd_ab : IsAbelianSubalgebra (blockDiagSubalgebra d pVec hn) := by
      rw [← hmap]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul, hD x hx y hy]
    have hinj := injective_blockDiagHom hpVec hn
    have hmm_comm : ∀ x y : CStarMatrix.MultiMatrixCStar d, x * y = y * x := fun x y ↦
      hinj <| by
        rw [map_mul, map_mul]
        exact hbd_ab _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have hd1 : ∀ j : Fin k, d j = 1 := fun j ↦ by
      by_contra hne
      have hge2 : 2 ≤ d j := by have := hd j; omega
      let e₀ : Fin (d j) := ⟨0, by omega⟩
      let e₁ : Fin (d j) := ⟨1, by omega⟩
      have he01 : e₀ ≠ e₁ := fun h ↦ by simpa [e₀, e₁] using congrArg Fin.val h
      have hc := congrFun (hmm_comm
        (CStarMatrix.piSingleNonUnitalStarAlgHom d j (CStarMatrix.stdBasis e₀ e₁))
        (CStarMatrix.piSingleNonUnitalStarAlgHom d j (CStarMatrix.stdBasis e₁ e₀))) j
      simp only [Pi.mul_apply, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same,
        CStarMatrix.stdBasis_mul, ↓reduceIte] at hc
      have hval := congrFun (congrFun hc e₀) e₀
      simp [CStarMatrix.stdBasis_apply, he01.symm] at hval
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hn; omega
      · exact hk
    obtain ⟨p, hp_pos, hp_all⟩ : ∃ p : ℕ, 0 < p ∧ ∀ j : Fin k, pVec j = p :=
      ⟨pVec ⟨0, hk_pos⟩, hpVec ⟨0, hk_pos⟩, fun j ↦ hp_eq j ⟨0, hk_pos⟩⟩
    have hd_fun : d = fun _ : Fin k ↦ 1 := funext hd1
    subst hd_fun
    have hp_fun : pVec = fun _ : Fin k ↦ p := funext hp_all
    subst hp_fun
    have hkp : k * p = n := by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hn
    have hp_dvd : p ∣ n := ⟨k, by rw [Nat.mul_comm, hkp]⟩
    have hk_div : k = n / p := by rw [← hkp, Nat.mul_div_cancel _ hp_pos]
    subst hk_div
    exact ⟨p, hp_dvd, u, hmap⟩
  · have hreg := isRegular_abelianDeltaSubalgebra hp
    rwa [← hmap, isRegular_map_starAlgEquiv_iff] at hreg

private def diagCStarSubalgebra (α : Type*) [Fintype α] [DecidableEq α] :
    StarSubalgebra ℂ (CStarMatrix α α ℂ) where
  carrier := {M : CStarMatrix α α ℂ | ∀ i j : α, i ≠ j → M i j = 0}
  mul_mem' {M N} hM hN i j hij := by
    rw [CStarMatrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; rw [hN i j hij, mul_zero]
    · rw [hM i k hik, zero_mul]
  one_mem' _ _ hij := CStarMatrix.one_apply_ne hij
  add_mem' {M N} hM hN i j hij := by rw [CStarMatrix.add_apply, hM i j hij, hN i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  algebraMap_mem' c i j hij := by
    rw [Algebra.algebraMap_eq_smul_one, CStarMatrix.smul_apply, CStarMatrix.one_apply_ne hij,
      smul_zero]
  star_mem' {M} hM i j hij := by
    rw [CStarMatrix.star_apply, hM j i hij.symm, star_zero]

private lemma isMASA_diagCStarSubalgebra (α : Type*) [Fintype α] [DecidableEq α] :
    IsMASA (diagCStarSubalgebra α) := by
  rw [isMASA_iff_centralizer_eq
    (diagCStarSubalgebra α).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional]
  refine Set.Subset.antisymm (fun X hX i j hij ↦ ?_) (fun D₁ hD₁ D₂ hD₂ ↦ ?_)
  · have hstd : CStarMatrix.stdBasis j j ∈ diagCStarSubalgebra α := fun a b hab ↦ by
      rw [CStarMatrix.stdBasis_apply]
      by_cases hja : j = a
      · subst hja; simp [hab]
      · simp [hja]
    have hcomm := congrFun (congrFun (hX (CStarMatrix.stdBasis j j) hstd) i) j
    have hlhs : (CStarMatrix.stdBasis j j * X) i j = 0 := by
      rw [CStarMatrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [CStarMatrix.stdBasis_apply, hij.symm]
    have hrhs : (X * CStarMatrix.stdBasis j j) i j = X i j := by
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single j]
      · simp [CStarMatrix.stdBasis_apply]
      · intro k _ hkj; simp [CStarMatrix.stdBasis_apply, hkj.symm]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    exact hrhs.symm.trans (hcomm.symm.trans hlhs)
  · ext i j
    rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by rw [hD₂ i k hki.symm, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ i) h),
        Finset.sum_eq_single i (fun k _ hki ↦ by rw [hD₁ i k hki.symm, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ i) h), mul_comm]
    · rw [Finset.sum_eq_zero fun k _ ↦ by
          by_cases hik : i = k
          · subst hik; rw [hD₁ i j hij, mul_zero]
          · rw [hD₂ i k hik, zero_mul],
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hik : i = k
          · subst hik; rw [hD₂ i j hij, mul_zero]
          · rw [hD₁ i k hik, zero_mul]]

/-- **Characterization of when $\Delta_p$ is a MASA in $\mathrm{M}_n(\mathbb{C})$.**
For $n > 0$ and $p \mid n$, $\Delta_p = \bigoplus_{1}^{n/p} (\mathbb{C} \otimes \mathbb{I}_p)$
is a MASA of $\mathrm{M}_n(\mathbb{C})$ if and only if $p = 1$. -/
theorem isMASA_abelianDeltaSubalgebra_iff {n p : ℕ} (hn0 : 0 < n) (hp : p ∣ n) :
    IsMASA (abelianDeltaSubalgebra n p hp) ↔ p = 1 := by
  let k := n / p
  let d : Fin k → ℕ := fun _ ↦ 1
  let pVec : Fin k → ℕ := fun _ ↦ p
  have hsum : ∑ j : Fin k, pVec j * d j = n := by
    simp only [pVec, d, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' hp
  let Idx := Σ q : (Σ j : Fin k, Fin (pVec j)), Fin (d q.1)
  let e : Idx ≃ Fin n := CStarMatrix.bratteliBlockIndexEquiv pVec d hsum
  let rawHom : CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ] CStarMatrix Idx Idx ℂ :=
    { toFun := fun x ↦ CStarMatrix.ofMatrix
        (Matrix.blockDiagonal' (fun q : (Σ j : Fin k, Fin (pVec j)) ↦
          CStarMatrix.ofMatrix.symm (x q.1)))
      map_one' := congrArg CStarMatrix.ofMatrix Matrix.blockDiagonal'_one
      map_mul' := fun x y ↦ by
        change CStarMatrix.ofMatrix (Matrix.blockDiagonal'
          (fun q : (Σ j : Fin k, Fin (pVec j)) ↦
            CStarMatrix.ofMatrix.symm (x q.1) * CStarMatrix.ofMatrix.symm (y q.1))) = _
        rw [Matrix.blockDiagonal'_mul]; rfl
      map_zero' := congrArg CStarMatrix.ofMatrix Matrix.blockDiagonal'_zero
      map_add' := fun _ _ ↦ congrArg CStarMatrix.ofMatrix (Matrix.blockDiagonal'_add _ _)
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one]
        change CStarMatrix.ofMatrix (Matrix.blockDiagonal'
          (r • (1 : ∀ q : (Σ j : Fin k, Fin (pVec j)), Matrix (Fin (d q.1)) (Fin (d q.1)) ℂ))) = _
        rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]; rfl
      map_star' := fun _ ↦ congrArg CStarMatrix.ofMatrix
        (Matrix.blockDiagonal'_conjTranspose _).symm }
  have hraw_apply : ∀ (x : CStarMatrix.MultiMatrixCStar d) (s₁ s₂ : Idx),
      rawHom x s₁ s₂ =
        Matrix.blockDiagonal' (fun q : (Σ j : Fin k, Fin (pVec j)) ↦
          CStarMatrix.ofMatrix.symm (x q.1)) s₁ s₂ := fun _ _ _ ↦ rfl
  have hreindex_raw : ∀ x : CStarMatrix.MultiMatrixCStar d,
      (CStarMatrix.reindexₐ ℂ ℂ e) (rawHom x) =
        blockDiagHom d pVec (by simp_rw [Nat.mul_comm]; exact hsum) x := by
    intro x; rw [blockDiagHom_def]; rfl
  have hmap_eq : rawHom.range.map (CStarMatrix.reindexₐ ℂ ℂ e).toStarAlgHom =
      abelianDeltaSubalgebra n p hp := by
    rw [abelianDeltaSubalgebra_def, deltaSubalgebra_def]
    ext X
    simp only [StarSubalgebra.mem_map, mem_blockDiagSubalgebra_iff]
    refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨rawHom x, ⟨x, rfl⟩, (hreindex_raw x).trans hx⟩⟩
    rintro ⟨Y, hY, rfl⟩
    obtain ⟨x, rfl⟩ : ∃ x, rawHom x = Y := hY
    exact ⟨x, hreindex_raw x⟩
  have hle_diag : rawHom.range ≤ diagCStarSubalgebra Idx := by
    intro M hM s₁ s₂ hs
    obtain ⟨x, rfl⟩ : ∃ x, rawHom x = M := hM
    rw [hraw_apply]
    rcases s₁ with ⟨q₁, a₁⟩
    rcases s₂ with ⟨q₂, a₂⟩
    have hq : q₁ ≠ q₂ := fun h1 ↦ hs (Sigma.ext h1 (heq_of_eq (Subsingleton.elim _ _)))
    exact Matrix.blockDiagonal'_apply_ne _ _ _ hq
  rw [← hmap_eq, isMASA_map_starAlgEquiv_iff]
  refine ⟨fun hM ↦ ?_, fun hp1 ↦ ?_⟩
  · by_contra hp1
    have hp_pos : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hpos
      · simp at hp; omega
      · exact hpos
    have hp2 : 1 < p := by omega
    have hk_pos : 0 < k := by
      dsimp [k]
      exact Nat.div_pos (Nat.le_of_dvd hn0 hp) hp_pos
    have hdiag_ab : IsAbelianSubalgebra (diagCStarSubalgebra Idx) :=
      (isMASA_diagCStarSubalgebra Idx).2.1
    have hEq := hM.2.2 (diagCStarSubalgebra Idx) inferInstance hdiag_ab hle_diag
    let j₀ : Fin k := ⟨0, hk_pos⟩
    let s₀ : Idx := ⟨⟨j₀, ⟨0, hp_pos⟩⟩, 0⟩
    let s₁ : Idx := ⟨⟨j₀, ⟨1, hp2⟩⟩, 0⟩
    have hs01 : s₀ ≠ s₁ := fun h ↦ by
      have hr := eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Sigma.fst h)).2
      have hval : (0 : ℕ) = 1 := congrArg Fin.val hr
      omega
    have hstd_mem : CStarMatrix.stdBasis s₀ s₀ ∈ rawHom.range := by
      rw [hEq]
      intro a b hab
      rw [CStarMatrix.stdBasis_apply]
      by_cases ha : s₀ = a
      · subst ha; simp [hab]
      · simp [ha]
    obtain ⟨x, hx⟩ : ∃ x, rawHom x = CStarMatrix.stdBasis s₀ s₀ := hstd_mem
    have h0 : rawHom x s₀ s₀ = CStarMatrix.stdBasis s₀ s₀ s₀ s₀ := congrFun (congrFun hx s₀) s₀
    have h1 : rawHom x s₁ s₁ = CStarMatrix.stdBasis s₀ s₀ s₁ s₁ := congrFun (congrFun hx s₁) s₁
    have hl0 : rawHom x s₀ s₀ = x j₀ 0 0 := by
      rw [hraw_apply]; dsimp [s₀]; rw [Matrix.blockDiagonal'_apply_eq]; rfl
    have hl1 : rawHom x s₁ s₁ = x j₀ 0 0 := by
      rw [hraw_apply]; dsimp [s₁]; rw [Matrix.blockDiagonal'_apply_eq]; rfl
    rw [hl0, CStarMatrix.stdBasis_apply, ite_eq_left ⟨rfl, rfl⟩] at h0
    rw [hl1, CStarMatrix.stdBasis_apply, ite_eq_right (fun hc ↦ hs01 hc.1)] at h1
    exact one_ne_zero (h0.symm.trans h1)
  · subst hp1
    have hEq : rawHom.range = diagCStarSubalgebra Idx := by
      refine le_antisymm hle_diag fun M hM ↦ ?_
      let x : CStarMatrix.MultiMatrixCStar d := fun j ↦
        CStarMatrix.ofMatrix (fun _ _ ↦ M ⟨⟨j, ⟨0, Nat.one_pos⟩⟩, 0⟩ ⟨⟨j, ⟨0, Nat.one_pos⟩⟩, 0⟩)
      refine ⟨x, ?_⟩
      change rawHom x = M
      ext s₁ s₂
      rw [hraw_apply]
      rcases s₁ with ⟨⟨j₁, r₁⟩, a₁⟩
      rcases s₂ with ⟨⟨j₂, r₂⟩, a₂⟩
      have hr₁ : r₁ = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp r₁.2)
      have hr₂ : r₂ = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp r₂.2)
      have ha₁ : a₁ = 0 := Subsingleton.elim _ _
      have ha₂ : a₂ = 0 := Subsingleton.elim _ _
      subst hr₁; subst hr₂; subst ha₁; subst ha₂
      by_cases hj : j₁ = j₂
      · subst hj
        rw [Matrix.blockDiagonal'_apply_eq]; rfl
      · have hq : (⟨j₁, ⟨0, Nat.one_pos⟩⟩ : Σ j : Fin k, Fin (pVec j)) ≠ ⟨j₂, ⟨0, Nat.one_pos⟩⟩ :=
          fun h ↦ hj (congrArg Sigma.fst h)
        have hs : (⟨⟨j₁, ⟨0, Nat.one_pos⟩⟩, 0⟩ : Idx) ≠ ⟨⟨j₂, ⟨0, Nat.one_pos⟩⟩, 0⟩ :=
          fun h ↦ hq (congrArg Sigma.fst h)
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hq, hM _ _ hs]
    rw [hEq]
    exact isMASA_diagCStarSubalgebra Idx

/-- For $n > 0$ and $p \mid n$, $\Delta_p$ is a regular MASA of $\mathrm{M}_n(\mathbb{C})$ if and
only if $p = 1$. -/
theorem isMASA_and_isRegular_abelianDeltaSubalgebra_iff {n p : ℕ} (hn0 : 0 < n) (hp : p ∣ n) :
    (IsMASA (abelianDeltaSubalgebra n p hp) ∧ IsRegular (abelianDeltaSubalgebra n p hp)) ↔
      p = 1 :=
  ⟨fun h ↦ (isMASA_abelianDeltaSubalgebra_iff hn0 hp).mp h.1,
   fun hp1 ↦ ⟨(isMASA_abelianDeltaSubalgebra_iff hn0 hp).mpr hp1,
     isRegular_abelianDeltaSubalgebra hp⟩⟩

/-- **Classification of regular MASAs of $\mathrm{M}_n(\mathbb{C})$.** For $n > 0$, a unital
$\ast$-subalgebra $D \subseteq \mathrm{M}_n(\mathbb{C})$ is a regular MASA if and only if it is
unitarily conjugate to the diagonal subalgebra $\Delta_1 = \bigoplus_{1}^{n} \mathbb{C}$. -/
theorem isMASA_and_isRegular_cstarMatrix_iff {n : ℕ} (hn0 : 0 < n)
    (D : StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ)) :
    IsMASA D ∧ IsRegular D ↔
      ∃ u : unitary (CStarMatrix (Fin n) (Fin n) ℂ),
        D.map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom =
          abelianDeltaSubalgebra n 1 (one_dvd n) := by
  refine ⟨fun ⟨hM, hR⟩ ↦ ?_, fun ⟨u, hmap⟩ ↦ ?_⟩
  · obtain ⟨p, hp, u, hmap⟩ :=
      (isRegular_abelian_subalgebra_cstarMatrix_iff hn0 hM.2.1).mp hR
    have hM_delta : IsMASA (abelianDeltaSubalgebra n p hp) := by
      rwa [← hmap, isMASA_map_starAlgEquiv_iff]
    have hp1 : p = 1 := (isMASA_abelianDeltaSubalgebra_iff hn0 hp).mp hM_delta
    subst hp1
    exact ⟨u, hmap⟩
  · have hM1 : IsMASA (abelianDeltaSubalgebra n 1 (one_dvd n)) :=
      (isMASA_abelianDeltaSubalgebra_iff hn0 (one_dvd n)).mpr rfl
    have hR1 : IsRegular (abelianDeltaSubalgebra n 1 (one_dvd n)) :=
      isRegular_abelianDeltaSubalgebra (one_dvd n)
    rw [← hmap, isMASA_map_starAlgEquiv_iff] at hM1
    rw [← hmap, isRegular_map_starAlgEquiv_iff] at hR1
    exact ⟨hM1, hR1⟩

end RegularMASA

/-! ### Part 2: Homogeneous $C^*$-Algebras and Regularity Coincidence -/

section HomogeneousSubalgebras

universe u

/-- A (possibly non-unital) complex $C^*$-algebra $B$ is **$d$-homogeneous** if every
topologically irreducible $\ast$-representation $\pi : B \to \mathcal{B}(H)$ acts on a
finite-dimensional Hilbert space $H$ of complex dimension $d$. -/
def IsDHomogeneous (B : Type u) [NonUnitalCStarAlgebra B] (d : ℕ) : Prop :=
  ∀ ⦃H : Type u⦄ [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
    π.IsIrreducible → FiniteDimensional ℂ H ∧ Module.finrank ℂ H = d

/-- Definitional unfolding of `IsDHomogeneous`. -/
theorem isDHomogeneous_def (B : Type u) [NonUnitalCStarAlgebra B] (d : ℕ) :
    IsDHomogeneous B d =
      (∀ ⦃H : Type u⦄ [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
        π.IsIrreducible → FiniteDimensional ℂ H ∧ Module.finrank ℂ H = d) := rfl

/-- Logical characterization of `IsDHomogeneous`. -/
@[simp, grind =] theorem isDHomogeneous_iff {B : Type u} [NonUnitalCStarAlgebra B] {d : ℕ} :
    IsDHomogeneous B d ↔
      ∀ ⦃H : Type u⦄ [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
        π.IsIrreducible → FiniteDimensional ℂ H ∧ Module.finrank ℂ H = d := Iff.rfl

/-- A (possibly non-unital) complex $C^*$-algebra $B$ is **homogeneous** if it is $d$-homogeneous
for some positive integer $d > 0$. -/
def IsHomogeneousCStarAlgebra (B : Type u) [NonUnitalCStarAlgebra B] : Prop :=
  ∃ d : ℕ, 0 < d ∧ IsDHomogeneous B d

/-- Definitional unfolding of `IsHomogeneousCStarAlgebra`. -/
theorem isHomogeneousCStarAlgebra_def (B : Type u) [NonUnitalCStarAlgebra B] :
    IsHomogeneousCStarAlgebra B = (∃ d : ℕ, 0 < d ∧ IsDHomogeneous B d) := rfl

/-- Logical characterization of `IsHomogeneousCStarAlgebra`. -/
@[simp, grind =] theorem isHomogeneousCStarAlgebra_iff {B : Type u} [NonUnitalCStarAlgebra B] :
    IsHomogeneousCStarAlgebra B ↔ ∃ d : ℕ, 0 < d ∧ IsDHomogeneous B d := Iff.rfl

private lemma isIrreducible_comp_of_surjective {B₁ B₂ H : Type*} [NonUnitalCStarAlgebra B₁]
    [NonUnitalCStarAlgebra B₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {φ : B₁ →⋆ₙₐ[ℂ] B₂} (hφ : Function.Surjective φ) (π : B₂ →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    (π.comp φ).IsIrreducible ↔ π.IsIrreducible := by
  simp only [NonUnitalStarAlgHom.isIrreducible_iff, NonUnitalStarAlgHom.isInvariantSubspace_iff,
    NonUnitalStarAlgHom.comp_apply]
  have hzero : π.comp φ = 0 ↔ π = 0 :=
    ⟨fun h0 ↦ DFunLike.ext _ _ fun b₂ ↦ by
      obtain ⟨b₁, rfl⟩ := hφ b₂
      exact DFunLike.congr_fun h0 b₁,
     fun h0 ↦ by rw [h0]; ext; simp⟩
  refine ⟨fun ⟨hne, hinv⟩ ↦ ⟨mt hzero.mpr hne, fun K hK hK_inv ↦
    hinv K hK fun b₁ ξ hξ ↦ hK_inv (φ b₁) ξ hξ⟩,
    fun ⟨hne, hinv⟩ ↦ ⟨mt hzero.mp hne, fun K hK hK_inv ↦ hinv K hK fun b₂ ξ hξ ↦ ?_⟩⟩
  obtain ⟨b₁, rfl⟩ := hφ b₂
  exact hK_inv b₁ ξ hξ

private def conjCLMStarAlgEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (V : H₁ ≃ₗᵢ[ℂ] H₂) : (H₁ →L[ℂ] H₁) ≃⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun T := V.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    V.symm.toContinuousLinearEquiv.toContinuousLinearMap
  invFun S := V.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
    V.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv T := by ext v; simp
  right_inv S := by ext v; simp
  map_mul' T₁ T₂ := by ext v; simp
  map_add' T₁ T₂ := by ext v; simp
  map_smul' r T := by ext v; simp
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff
      (V.toContinuousLinearEquiv.toContinuousLinearMap ∘L T.adjoint ∘L
        V.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (V.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        V.symm.toContinuousLinearEquiv.toContinuousLinearMap)).mpr fun x y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    change ⟪V (T.adjoint (V.symm x)), y⟫_ℂ = ⟪x, V (T (V.symm y))⟫_ℂ
    rw [← V.apply_symm_apply y, V.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
      V.apply_symm_apply, ← V.apply_symm_apply x, V.inner_map_map, V.apply_symm_apply]

private lemma isIrreducible_conjCLMStarAlgEquiv_comp {B H₁ H₂ : Type*} [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (V : H₁ ≃ₗᵢ[ℂ] H₂) {π : B →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ : π.IsIrreducible) :
    ((conjCLMStarAlgEquiv V).toNonUnitalStarAlgHom.comp π).IsIrreducible := by
  let σ := conjCLMStarAlgEquiv V
  rw [NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot] at hπ ⊢
  refine ⟨fun h0 ↦ hπ.1 <| DFunLike.ext _ _ fun b ↦
    σ.injective (by simpa [σ] using DFunLike.congr_fun h0 b), eq_bot_iff.mpr fun T hT ↦ ?_⟩
  rw [NonUnitalStarAlgHom.mem_commutant_iff] at hT
  have hsymm : σ.symm T ∈ π.commutant := by
    rw [NonUnitalStarAlgHom.mem_commutant_iff]
    intro b
    have hb : σ (σ.symm T * π b) = σ (π b * σ.symm T) := by
      rw [map_mul, map_mul, σ.apply_symm_apply]
      exact hT b
    exact σ.injective hb
  rw [hπ.2, VonNeumannAlgebra.mem_bot] at hsymm
  obtain ⟨c, hc⟩ := hsymm
  rw [VonNeumannAlgebra.mem_bot]
  refine ⟨c, ?_⟩
  have h1 := congrArg σ hc
  rw [σ.apply_symm_apply, Algebra.algebraMap_eq_smul_one, map_smul] at h1
  have hone : σ 1 = 1 := by ext v; simp [σ, conjCLMStarAlgEquiv]
  rw [hone, ← Algebra.algebraMap_eq_smul_one] at h1
  exact h1

/-- Covariance of `IsDHomogeneous` under $\ast$-isomorphisms within the same universe. -/
theorem isDHomogeneous_of_starAlgEquiv {B₁ B₂ : Type u} [NonUnitalCStarAlgebra B₁]
    [NonUnitalCStarAlgebra B₂] (e : B₁ ≃⋆ₐ[ℂ] B₂) {d : ℕ} :
    IsDHomogeneous B₁ d ↔ IsDHomogeneous B₂ d := by
  refine ⟨fun h₁ H _ _ _ π hπ ↦ h₁ (π.comp e.toNonUnitalStarAlgHom)
      ((isIrreducible_comp_of_surjective e.surjective π).mpr hπ),
    fun h₂ H _ _ _ π hπ ↦ h₂ (π.comp e.symm.toNonUnitalStarAlgHom)
      ((isIrreducible_comp_of_surjective e.symm.surjective π).mpr hπ)⟩

/-- Covariance of `IsHomogeneousCStarAlgebra` under $\ast$-isomorphisms within the same universe. -/
theorem isHomogeneousCStarAlgebra_of_starAlgEquiv {B₁ B₂ : Type u} [NonUnitalCStarAlgebra B₁]
    [NonUnitalCStarAlgebra B₂] (e : B₁ ≃⋆ₐ[ℂ] B₂) :
    IsHomogeneousCStarAlgebra B₁ ↔ IsHomogeneousCStarAlgebra B₂ :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ isDHomogeneous_of_starAlgEquiv e

/-- For $d_j > 0$, the multi-matrix $C^*$-algebra $\bigoplus_{j=1}^k \mathrm{M}_{d_j}(\mathbb{C})$
is $m$-homogeneous if and only if $d_j = m$ for every $j \in \mathrm{Fin}\,k$. -/
theorem isDHomogeneous_multiMatrixCStar_iff {k : ℕ} {d : Fin k → ℕ} (hd : ∀ j, 0 < d j) {m : ℕ} :
    IsDHomogeneous (CStarMatrix.MultiMatrixCStar d) m ↔ ∀ j : Fin k, d j = m := by
  refine ⟨fun hm j ↦ ?_, fun hall H _ _ _ π hπ ↦ ?_⟩
  · have hirr : (coordIrredRep d j).toNonUnitalStarAlgHom.IsIrreducible :=
      (StarAlgHom.isIrreducible_iff.mp (isIrreducible_coordIrredRep d (hd j)))
    have hfin := (hm (coordIrredRep d j).toNonUnitalStarAlgHom hirr).2
    rwa [finrank_euclideanSpace_fin] at hfin
  · obtain ⟨j, hj, _⟩ := existsUnique_coordIrredRep_of_isIrreducible hd π hπ
    obtain ⟨U, _⟩ := hj
    have hfd : FiniteDimensional ℂ H := Module.Finite.equiv U.symm.toLinearEquiv
    refine ⟨hfd, ?_⟩
    rw [LinearEquiv.finrank_eq U.toLinearEquiv, finrank_euclideanSpace_fin, hall j]

/-- For $d_j > 0$, $\bigoplus_{j=1}^k \mathrm{M}_{d_j}(\mathbb{C})$ is homogeneous if and only if
$d_i = d_j$ for all $i, j \in \mathrm{Fin}\,k$. -/
theorem isHomogeneousCStarAlgebra_multiMatrixCStar_iff {k : ℕ} {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) :
    IsHomogeneousCStarAlgebra (CStarMatrix.MultiMatrixCStar d) ↔ ∀ i j : Fin k, d i = d j := by
  refine ⟨fun ⟨m, _, hm⟩ i j ↦ ?_, fun hall ↦ ?_⟩
  · have h := (isDHomogeneous_multiMatrixCStar_iff hd).mp hm
    exact (h i).trans (h j).symm
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨1, Nat.one_pos, (isDHomogeneous_multiMatrixCStar_iff hd).mpr fun j ↦ j.elim0⟩
    · let j₀ : Fin k := ⟨0, hk⟩
      exact ⟨d j₀, hd j₀, (isDHomogeneous_multiMatrixCStar_iff hd).mpr fun j ↦ hall j j₀⟩

/-- For $d > 0$, the matrix algebra $\mathrm{M}_d(\mathbb{C})$ is $d$-homogeneous. -/
theorem isDHomogeneous_cstarMatrix {d : ℕ} (hd : 0 < d) :
    IsDHomogeneous (CStarMatrix (Fin d) (Fin d) ℂ) d := by
  let e : CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ]
      CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ d) :=
    { toFun := fun A _ ↦ A
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun j ↦ by fin_cases j; rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  rw [isDHomogeneous_of_starAlgEquiv e, isDHomogeneous_multiMatrixCStar_iff (fun _ ↦ hd)]
  exact fun _ ↦ rfl

/-- For $d > 0$, the matrix algebra $\mathrm{M}_d(\mathbb{C})$ is a homogeneous $C^*$-algebra. -/
theorem isHomogeneousCStarAlgebra_cstarMatrix {d : ℕ} (hd : 0 < d) :
    IsHomogeneousCStarAlgebra (CStarMatrix (Fin d) (Fin d) ℂ) :=
  ⟨d, hd, isDHomogeneous_cstarMatrix hd⟩

/-- **Structure of finite-dimensional homogeneous $C^*$-algebras.** A finite-dimensional unital
complex $C^*$-algebra $A$ is homogeneous if and only if there exist $r, n \in \mathbb{N}$ with
$n > 0$ such that $A \simeq_{\star a} \bigoplus_{j=1}^r \mathrm{M}_n(\mathbb{C})$. -/
theorem isHomogeneousCStarAlgebra_finiteDimensional_iff (A : Type u) [CStarAlgebra A]
    [FiniteDimensional ℂ A] :
    IsHomogeneousCStarAlgebra A ↔
      ∃ r n : ℕ, 0 < n ∧
        Nonempty (A ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar (fun _ : Fin r ↦ n)) := by
  refine ⟨fun ⟨n₀, hn₀, hdh⟩ ↦ ?_, fun ⟨r, n, hn, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨k, d, hd, ⟨e⟩⟩ := artin_wedderburn_cstar A
    have hd_eq : ∀ j : Fin k, d j = n₀ := fun j ↦ by
      let H_j : Type u := EuclideanSpace ℂ (ULift.{u} (Fin (d j)))
      let V_j : EuclideanSpace ℂ (Fin (d j)) ≃ₗᵢ[ℂ] H_j :=
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.ulift (α := Fin (d j)))).symm
      let π_mm : CStarMatrix.MultiMatrixCStar d →⋆ₙₐ[ℂ] (H_j →L[ℂ] H_j) :=
        (conjCLMStarAlgEquiv V_j).toNonUnitalStarAlgHom.comp
          (coordIrredRep d j).toNonUnitalStarAlgHom
      have hπ_mm : π_mm.IsIrreducible :=
        isIrreducible_conjCLMStarAlgEquiv_comp V_j
          (StarAlgHom.isIrreducible_iff.mp (isIrreducible_coordIrredRep d (hd j)))
      let π_A : A →⋆ₙₐ[ℂ] (H_j →L[ℂ] H_j) := π_mm.comp e.toNonUnitalStarAlgHom
      have hπ_A : π_A.IsIrreducible :=
        (isIrreducible_comp_of_surjective e.surjective π_mm).mpr hπ_mm
      have hfin := (hdh π_A hπ_A).2
      simpa [H_j, finrank_euclideanSpace] using hfin
    have hd_fun : d = fun _ : Fin k ↦ n₀ := funext hd_eq
    subst hd_fun
    exact ⟨k, n₀, hn₀, ⟨e⟩⟩
  · refine ⟨n, hn, fun H _ _ _ π hπ ↦ ?_⟩
    let π' : CStarMatrix.MultiMatrixCStar (fun _ : Fin r ↦ n) →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
      π.comp e.symm.toNonUnitalStarAlgHom
    have hπ' : π'.IsIrreducible :=
      (isIrreducible_comp_of_surjective e.symm.surjective π).mpr hπ
    obtain ⟨j, hj, _⟩ := existsUnique_coordIrredRep_of_isIrreducible (fun _ ↦ hn) π' hπ'
    obtain ⟨U, _⟩ := hj
    exact ⟨Module.Finite.equiv U.symm.toLinearEquiv,
      by rw [LinearEquiv.finrank_eq U.toLinearEquiv, finrank_euclideanSpace_fin]⟩

/-- **Structure of nontrivial finite-dimensional homogeneous $C^*$-algebras.** A nontrivial
finite-dimensional unital complex $C^*$-algebra $A$ is homogeneous if and only if there exist
$r, n \in \mathbb{N}$ with $r > 0$ and $n > 0$ such that
$A \simeq_{\star a} \bigoplus_{j=1}^r \mathrm{M}_n(\mathbb{C})$. -/
theorem isHomogeneousCStarAlgebra_finiteDimensional_nontrivial_iff (A : Type u) [CStarAlgebra A]
    [FiniteDimensional ℂ A] [Nontrivial A] :
    IsHomogeneousCStarAlgebra A ↔
      ∃ r n : ℕ, 0 < r ∧ 0 < n ∧
        Nonempty (A ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar (fun _ : Fin r ↦ n)) := by
  rw [isHomogeneousCStarAlgebra_finiteDimensional_iff]
  refine ⟨fun ⟨r, n, hn, ⟨e⟩⟩ ↦ ⟨r, n, ?_, hn, ⟨e⟩⟩, fun ⟨r, n, _, hn, ⟨e⟩⟩ ↦ ⟨r, n, hn, ⟨e⟩⟩⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exfalso
    have hsub : Subsingleton (CStarMatrix.MultiMatrixCStar (fun _ : Fin 0 ↦ n)) :=
      ⟨fun x y ↦ funext fun j ↦ j.elim0⟩
    exact not_subsingleton A e.injective.subsingleton
  · exact hr

private noncomputable def starAlgEquivOfMapEq {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (σ : A₁ ≃⋆ₐ[ℂ] A₂) {B₁ : StarSubalgebra ℂ A₁} {B₂ : StarSubalgebra ℂ A₂}
    (hmap : B₁.map σ.toStarAlgHom = B₂) : B₁ ≃⋆ₐ[ℂ] B₂ :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨σ x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
       map_one' := Subtype.ext <| by
         change σ 1 = 1
         exact σ.toStarAlgHom.map_one
       map_mul' := fun _ _ ↦ Subtype.ext (map_mul σ _ _)
       map_zero' := Subtype.ext (map_zero σ)
       map_add' := fun _ _ ↦ Subtype.ext (map_add σ _ _)
       commutes' := fun r ↦ Subtype.ext (σ.toStarAlgHom.commutes r)
       map_star' := fun _ ↦ Subtype.ext (map_star σ _) } : B₁ →⋆ₐ[ℂ] B₂)
    ⟨fun x y h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h)),
     fun y ↦ by
       obtain ⟨x, hx, hxy⟩ : y.1 ∈ B₁.map σ.toStarAlgHom := hmap.symm ▸ y.2
       exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- **Homogeneity of block-diagonal subalgebras.** For $d_j > 0$ and $p_j > 0$ with
$\sum_{j=1}^k d_j p_j = n$, the block-diagonal subalgebra
$\bigoplus_{j=1}^k (\mathrm{M}_{d_j}(\mathbb{C}) \otimes \mathbb{I}_{p_j}) \subseteq
\mathrm{M}_n(\mathbb{C})$ is homogeneous if and only if $d_1 = \cdots = d_k$. -/
theorem isHomogeneousCStarAlgebra_blockDiagSubalgebra_iff {k n : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n) :
    IsHomogeneousCStarAlgebra (blockDiagSubalgebra d p hn) ↔ ∀ i j : Fin k, d i = d j := by
  rw [← isHomogeneousCStarAlgebra_of_starAlgEquiv (blockDiagEquiv d p hp hn),
    isHomogeneousCStarAlgebra_multiMatrixCStar_iff hd]

/-- **Homogeneity of unital subalgebras abstractly isomorphic to a block-diagonal model.**
If $B \subseteq \mathrm{M}_n(\mathbb{C})$ satisfies $B \simeq_{\star a}
\bigoplus_{j=1}^k (\mathrm{M}_{d_j}(\mathbb{C}) \otimes \mathbb{I}_{p_j})$ with $d_j, p_j > 0$,
then $B$ is homogeneous if and only if $d_1 = \cdots = d_k$. -/
theorem isHomogeneousCStarAlgebra_of_starAlgEquiv_blockDiagSubalgebra_iff {k n : ℕ}
    {d p : Fin k → ℕ} (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n)
    {B : StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ)}
    (e : B ≃⋆ₐ[ℂ] blockDiagSubalgebra d p hn) :
    IsHomogeneousCStarAlgebra B ↔ ∀ i j : Fin k, d i = d j := by
  rw [isHomogeneousCStarAlgebra_of_starAlgEquiv e,
    isHomogeneousCStarAlgebra_blockDiagSubalgebra_iff hd hp hn]

/-- **Homogeneity of unital subalgebras unitarily conjugate to a block-diagonal model.**
If $B \subseteq \mathrm{M}_n(\mathbb{C})$ is conjugate via
$u \in \mathcal{U}(\mathrm{M}_n(\mathbb{C}))$ to `blockDiagSubalgebra d p hn` ($d_j, p_j > 0$),
then $B$ is homogeneous iff $d_1 = \cdots = d_k$. -/
theorem isHomogeneousCStarAlgebra_of_unitary_conj_blockDiagSubalgebra_iff {k n : ℕ}
    {d p : Fin k → ℕ} (hd : ∀ j, 0 < d j) (hp : ∀ j, 0 < p j) (hn : ∑ j, d j * p j = n)
    {B : StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ)}
    {u : unitary (CStarMatrix (Fin n) (Fin n) ℂ)}
    (hu : B.map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom = blockDiagSubalgebra d p hn) :
    IsHomogeneousCStarAlgebra B ↔ ∀ i j : Fin k, d i = d j :=
  isHomogeneousCStarAlgebra_of_starAlgEquiv_blockDiagSubalgebra_iff hd hp hn
    (starAlgEquivOfMapEq (Unitary.conjStarAlgAut ℂ _ u) hu)

/-- **Spatial characterization of homogeneous unital subalgebras of $\mathrm{M}_n(\mathbb{C})$.**
For $n > 0$, a unital $\ast$-subalgebra $B \subseteq \mathrm{M}_n(\mathbb{C})$ is homogeneous if
and only if its spatial block-diagonal decomposition has equal block dimensions
$d_1 = \cdots = d_k$. -/
theorem isHomogeneousCStarAlgebra_subalgebra_cstarMatrix_iff {n : ℕ} (hn0 : 0 < n)
    (B : StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ)) :
    IsHomogeneousCStarAlgebra B ↔
      ∃ (k : ℕ) (d p : Fin k → ℕ) (hn : ∑ j, d j * p j = n)
        (u : unitary (CStarMatrix (Fin n) (Fin n) ℂ)),
        (∀ j, 0 < d j) ∧ (∀ j, 0 < p j) ∧
        B.map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom = blockDiagSubalgebra d p hn ∧
        (∀ i j : Fin k, d i = d j) := by
  refine ⟨fun hB ↦ ?_, fun ⟨_, d, p, hn, u, hd, hp, hmap, hd_eq⟩ ↦
    (isHomogeneousCStarAlgebra_of_unitary_conj_blockDiagSubalgebra_iff hd hp hn hmap).mpr hd_eq⟩
  obtain ⟨k, d, p, hn, u, hd, hp, hmap⟩ := spatial_inclusion_subalgebra hn0 B
  exact ⟨k, d, p, hn, u, hd, hp, hmap,
    (isHomogeneousCStarAlgebra_of_unitary_conj_blockDiagSubalgebra_iff hd hp hn hmap).mp hB⟩

/-- For any homogeneous unital $\ast$-subalgebra $B \subseteq \mathrm{M}_n(\mathbb{C})$,
regularity and unitary regularity coincide. -/
theorem isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra {n : ℕ}
    (B : StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ))
    (hB : IsHomogeneousCStarAlgebra B) :
    IsRegular B ↔ IsUnitaryRegular B := by
  refine ⟨fun hreg ↦ ?_, IsUnitaryRegular.isRegular⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [isUnitaryRegular_iff_span_unitaryNormalizer_eq_top, Submodule.eq_top_iff']
    intro M
    rw [show M = 0 from CStarMatrix.ext fun i _ ↦ i.elim0]
    exact Submodule.zero_mem _
  · obtain ⟨k, d, p, hn, u, hd, hp, hmap, hp_eq⟩ :=
      (isRegular_subalgebra_cstarMatrix_iff hn0 B).mp hreg
    have hd_eq : ∀ i j : Fin k, d i = d j :=
      (isHomogeneousCStarAlgebra_of_unitary_conj_blockDiagSubalgebra_iff hd hp hn hmap).mp hB
    exact (isUnitaryRegular_subalgebra_cstarMatrix_iff hn0 B).mpr
      ⟨k, d, p, hn, u, hd, hp, hmap, hp_eq, hd_eq⟩

/-- **Equivalence of all three regularity notions for homogeneous subalgebras.** For every
homogeneous unital $\ast$-subalgebra $B \subseteq \mathrm{M}_n(\mathbb{C})$, regularity, groupoid
regularity, and unitary regularity are equivalent. -/
theorem homogeneous_subalgebra_regularity_tfae {n : ℕ}
    (B : StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ))
    (hB : IsHomogeneousCStarAlgebra B) :
    List.TFAE [IsRegular B, IsGroupoidRegular B, IsUnitaryRegular B] := by
  tfae_have 1 → 3 := (isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra B hB).mp
  tfae_have 3 → 2 := IsUnitaryRegular.isGroupoidRegular
  tfae_have 2 → 1 := IsGroupoidRegular.isRegular
  tfae_finish

/-- **Sharpness of homogeneity in regularity coincidence.** The non-homogeneous unital subalgebra
$\mathbb{C} \oplus \mathrm{M}_2(\mathbb{C}) \subseteq \mathrm{M}_3(\mathbb{C})$ is regular and
groupoid regular, yet fails to be unitarily regular. -/
theorem not_isHomogeneousCStarAlgebra_and_isRegular_and_not_isUnitaryRegular_example :
    let B := blockDiagSubalgebra (n := 3) (![1, 2] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ) (by decide)
    ¬ IsHomogeneousCStarAlgebra B ∧ IsRegular B ∧ IsGroupoidRegular B ∧ ¬ IsUnitaryRegular B := by
  intro B
  refine ⟨?_, example_3_12_ii_three⟩
  dsimp only [B]
  rw [isHomogeneousCStarAlgebra_blockDiagSubalgebra_iff (by decide) (by decide) (by decide)]
  intro hall
  have h01 := hall 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  omega

end HomogeneousSubalgebras

end Papers.arxiv_2608_04572
