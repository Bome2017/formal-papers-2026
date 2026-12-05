module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.28083/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2608_28083.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor Product Additivity and Monomial Reduction for Binomial Edge Ideals

This module develops in Lean with standard axioms two structural tools for the diagonal
$F$-threshold $c_G(\mathfrak{m})$ of binomial edge ideals:
- Tensor product additivity for quotients of polynomial rings (`tensorQuotientAlgEquiv`), exact
  additivity of the degree-$k$ $v$-function (`idealDiagNu_sum_eq_add`), additivity of diagonal
  $F$-thresholds (`fThreshold_tensorProduct_eq_add`), and additivity of `diagNu` across disjoint
  sums of graphs (`diagNu_sum`).
- The $2 \times 2$ binomial exchange relation `BinomStep` and equivalence `BinomEquiv`, invariance
  of total degree, row degrees, column degrees, and vertex support, the exact monomial membership
  criterion `monomial_mem_sup_binomialEdgeIdeal_iff`, base-ring independence (`diagNu_ring_indep`,
  `diagFThreshold_ring_indep`), and the $2 \times 2$ edge reduction bound
  `monomial_mem_of_edge_sum_ge`.

## Main declarations

- `Papers.«arxiv-2608.28083».tensorQuotientAlgEquiv`,
  `Papers.«arxiv-2608.28083».idealDiagNu_sum_eq_add`,
  `Papers.«arxiv-2608.28083».fThreshold_tensorProduct_eq_add`,
  `Papers.«arxiv-2608.28083».binomialEdgeIdeal_sum`, `Papers.«arxiv-2608.28083».diagNu_sum`.
- `Papers.«arxiv-2608.28083».BinomStep`, `Papers.«arxiv-2608.28083».BinomEquiv`,
  `Papers.«arxiv-2608.28083».xDegree`, `Papers.«arxiv-2608.28083».yDegree`,
  `Papers.«arxiv-2608.28083».monomial_mem_sup_binomialEdgeIdeal_iff`,
  `Papers.«arxiv-2608.28083».diagNu_ring_indep`,
  `Papers.«arxiv-2608.28083».diagFThreshold_ring_indep`,
  `Papers.«arxiv-2608.28083».monomial_mem_of_edge_sum_ge`.

## Source correspondence

- `Preliminaries.tex` (lines 4–17): `tensorQuotientAlgEquiv`, `idealDiagNu_sum_eq_add`,
  `fThreshold_tensorProduct_eq_add`, `binomialEdgeIdeal_sum`, `diagNu_sum`.
- `Preliminaries.tex` (lines 20–40): `BinomStep`, `BinomEquiv`,
  `monomial_mem_sup_binomialEdgeIdeal_iff`.
- `Preliminaries.tex` (lines 43–73): `monomial_mem_of_edge_sum_ge`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_28083

open scoped TensorProduct

/-! ### 1. Tensor Product Additivity and Disjoint Sums of Graphs -/

section TensorProductAdditivity

private noncomputable def tensorQuotientLeft {σ₁ σ₂ : Type*} (K : Type*) [CommRing K]
    (I : Ideal (MvPolynomial σ₁ K)) (J : Ideal (MvPolynomial σ₂ K)) :
    MvPolynomial σ₁ K ⧸ I →ₐ[K]
      MvPolynomial (σ₁ ⊕ σ₂) K ⧸
        (I.map (MvPolynomial.rename Sum.inl) ⊔ J.map (MvPolynomial.rename Sum.inr)) :=
  Ideal.Quotient.liftₐ I
    ((Ideal.Quotient.mkₐ K
        (I.map (MvPolynomial.rename Sum.inl) ⊔ J.map (MvPolynomial.rename Sum.inr))).comp
      (MvPolynomial.rename Sum.inl))
    fun r hr ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hr)

private theorem tensorQuotientLeft_mk {σ₁ σ₂ : Type*} (K : Type*) [CommRing K]
    (I : Ideal (MvPolynomial σ₁ K)) (J : Ideal (MvPolynomial σ₂ K)) (r : MvPolynomial σ₁ K) :
    tensorQuotientLeft K I J (Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inl r) :=
  Ideal.Quotient.lift_mk _ _ _

private noncomputable def tensorQuotientRight {σ₁ σ₂ : Type*} (K : Type*) [CommRing K]
    (I : Ideal (MvPolynomial σ₁ K)) (J : Ideal (MvPolynomial σ₂ K)) :
    MvPolynomial σ₂ K ⧸ J →ₐ[K]
      MvPolynomial (σ₁ ⊕ σ₂) K ⧸
        (I.map (MvPolynomial.rename Sum.inl) ⊔ J.map (MvPolynomial.rename Sum.inr)) :=
  Ideal.Quotient.liftₐ J
    ((Ideal.Quotient.mkₐ K
        (I.map (MvPolynomial.rename Sum.inl) ⊔ J.map (MvPolynomial.rename Sum.inr))).comp
      (MvPolynomial.rename Sum.inr))
    fun s hs ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hs)

private theorem tensorQuotientRight_mk {σ₁ σ₂ : Type*} (K : Type*) [CommRing K]
    (I : Ideal (MvPolynomial σ₁ K)) (J : Ideal (MvPolynomial σ₂ K)) (s : MvPolynomial σ₂ K) :
    tensorQuotientRight K I J (Ideal.Quotient.mk J s) =
      Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inr s) :=
  Ideal.Quotient.lift_mk _ _ _

/-- Canonical `K`-algebra isomorphism
`(R ⧸ I) ⊗[K] (S ⧸ J) ≃ₐ[K] T ⧸ (I.map (rename Sum.inl) ⊔ J.map (rename Sum.inr))`. -/
noncomputable def tensorQuotientAlgEquiv {σ₁ σ₂ : Type*} (K : Type*) [CommRing K]
    (I : Ideal (MvPolynomial σ₁ K)) (J : Ideal (MvPolynomial σ₂ K)) :
    (MvPolynomial σ₁ K ⧸ I) ⊗[K] (MvPolynomial σ₂ K ⧸ J) ≃ₐ[K]
      MvPolynomial (σ₁ ⊕ σ₂) K ⧸
        (I.map (MvPolynomial.rename Sum.inl) ⊔ J.map (MvPolynomial.rename Sum.inr)) :=
  let fwd := Algebra.TensorProduct.lift
    (tensorQuotientLeft K I J) (tensorQuotientRight K I J) fun _ _ ↦ Commute.all _ _
  let ψ : MvPolynomial (σ₁ ⊕ σ₂) K →ₐ[K]
      (MvPolynomial σ₁ K ⧸ I) ⊗[K] (MvPolynomial σ₂ K ⧸ J) :=
    MvPolynomial.aeval (Sum.elim
      (fun i ↦ Ideal.Quotient.mk I (MvPolynomial.X i) ⊗ₜ[K] 1)
      (fun j ↦ 1 ⊗ₜ[K] Ideal.Quotient.mk J (MvPolynomial.X j)))
  have hL : ∀ t ∈ I.map (MvPolynomial.rename Sum.inl) ⊔ J.map (MvPolynomial.rename Sum.inr),
      ψ t = 0 := by
    have hle : I.map (MvPolynomial.rename Sum.inl) ⊔ J.map (MvPolynomial.rename Sum.inr) ≤
        RingHom.ker ψ.toRingHom := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]; intro r hr
        have hψ_inl : ψ.comp (MvPolynomial.rename Sum.inl) =
            Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ K I) := by ext i; simp [ψ]
        change (ψ.comp (MvPolynomial.rename Sum.inl)) r = 0
        rw [hψ_inl]; simp [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      · rw [Ideal.map_le_iff_le_comap]; intro s hs
        have hψ_inr : ψ.comp (MvPolynomial.rename Sum.inr) =
            Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ K J) := by ext j; simp [ψ]
        change (ψ.comp (MvPolynomial.rename Sum.inr)) s = 0
        rw [hψ_inr]; simp [Ideal.Quotient.eq_zero_iff_mem.mpr hs]
    exact fun t ht ↦ hle ht
  AlgEquiv.ofAlgHom fwd (Ideal.Quotient.liftₐ _ ψ hL)
    (by
      apply Ideal.Quotient.algHom_ext; ext (i | j)
      · change fwd (Ideal.Quotient.lift _ ψ.toRingHom hL
            (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl i)))) = _
        rw [Ideal.Quotient.lift_mk]; change fwd (ψ (MvPolynomial.X (Sum.inl i))) = _
        simp only [ψ, MvPolynomial.aeval_X, Sum.elim_inl]
        dsimp only [fwd]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, tensorQuotientLeft_mk]
        simp
      · change fwd (Ideal.Quotient.lift _ ψ.toRingHom hL
            (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr j)))) = _
        rw [Ideal.Quotient.lift_mk]; change fwd (ψ (MvPolynomial.X (Sum.inr j))) = _
        simp only [ψ, MvPolynomial.aeval_X, Sum.elim_inr]
        dsimp only [fwd]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, tensorQuotientRight_mk]
        simp)
    (by
      apply Algebra.TensorProduct.ext
      · apply Ideal.Quotient.algHom_ext; ext i
        change Ideal.Quotient.lift _ ψ.toRingHom hL
            (fwd (Ideal.Quotient.mk I (MvPolynomial.X i) ⊗ₜ[K] 1)) =
            Ideal.Quotient.mk I (MvPolynomial.X i) ⊗ₜ[K] 1
        dsimp only [fwd]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, tensorQuotientLeft_mk]
        change Ideal.Quotient.lift _ ψ.toRingHom hL
            (Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inl (MvPolynomial.X i))) = _
        rw [Ideal.Quotient.lift_mk]; simp [ψ]
      · apply Ideal.Quotient.algHom_ext; ext j
        change Ideal.Quotient.lift _ ψ.toRingHom hL
            (fwd (1 ⊗ₜ[K] Ideal.Quotient.mk J (MvPolynomial.X j))) =
            1 ⊗ₜ[K] Ideal.Quotient.mk J (MvPolynomial.X j)
        dsimp only [fwd]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, tensorQuotientRight_mk]
        change Ideal.Quotient.lift _ ψ.toRingHom hL
            (Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inr (MvPolynomial.X j))) = _
        rw [Ideal.Quotient.lift_mk]; simp [ψ])

/-- `tensorQuotientAlgEquiv` sends `[r] ⊗ₜ [s]` to `[rename Sum.inl r * rename Sum.inr s]`. -/
@[simp, grind =]
theorem tensorQuotientAlgEquiv_tmul_mk {σ₁ σ₂ : Type*} (K : Type*) [CommRing K]
    (I : Ideal (MvPolynomial σ₁ K)) (J : Ideal (MvPolynomial σ₂ K))
    (r : MvPolynomial σ₁ K) (s : MvPolynomial σ₂ K) :
    tensorQuotientAlgEquiv K I J (Ideal.Quotient.mk I r ⊗ₜ[K] Ideal.Quotient.mk J s) =
      Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inl r * MvPolynomial.rename Sum.inr s) := by
  dsimp only [tensorQuotientAlgEquiv]
  rw [AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul,
    tensorQuotientLeft_mk, tensorQuotientRight_mk, ← map_mul]

/-- Inverse of `tensorQuotientAlgEquiv` on `[rename Sum.inl r * rename Sum.inr s]`. -/
theorem tensorQuotientAlgEquiv_symm_mk_mul_rename {σ₁ σ₂ : Type*} (K : Type*) [CommRing K]
    (I : Ideal (MvPolynomial σ₁ K)) (J : Ideal (MvPolynomial σ₂ K))
    (r : MvPolynomial σ₁ K) (s : MvPolynomial σ₂ K) :
    (tensorQuotientAlgEquiv K I J).symm
        (Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inl r * MvPolynomial.rename Sum.inr s)) =
      Ideal.Quotient.mk I r ⊗ₜ[K] Ideal.Quotient.mk J s := by
  apply (tensorQuotientAlgEquiv K I J).injective; simp

private theorem tmul_ne_zero_of_field {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {u : M} {v : N} (hu : u ≠ 0) (hv : v ≠ 0) :
    (u ⊗ₜ[K] v : M ⊗[K] N) ≠ 0 := by
  obtain ⟨φ, -, hφu⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule K M) →ₗ[K] K)
    (by simpa using hu) (1 : K)
  obtain ⟨ψ, -, hψv⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule K N) →ₗ[K] K)
    (by simpa using hv) (1 : K)
  intro hzero
  have h1 : (TensorProduct.lid K K) (TensorProduct.map φ ψ (u ⊗ₜ[K] v)) = 0 := by
    rw [hzero, map_zero, map_zero]
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, hφu, hψv, one_smul] at h1
  exact one_ne_zero h1

private theorem varsBracketPow_sum_eq_sup {σ₁ σ₂ R : Type*} [CommSemiring R] (k : ℕ) :
    varsBracketPow (σ₁ ⊕ σ₂) R k =
      (varsBracketPow σ₁ R k).map (MvPolynomial.rename Sum.inl) ⊔
        (varsBracketPow σ₂ R k).map (MvPolynomial.rename Sum.inr) := by
  rw [varsBracketPow_def, varsBracketPow_def, varsBracketPow_def, Ideal.map_span, Ideal.map_span,
    ← Ideal.span_union]
  congr 1; ext f; simp only [Set.mem_range, Set.mem_union, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨i | j, rfl⟩
    · exact Or.inl ⟨MvPolynomial.X i ^ k, ⟨i, rfl⟩, by simp⟩
    · exact Or.inr ⟨MvPolynomial.X j ^ k, ⟨j, rfl⟩, by simp⟩
  · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl i, by simp⟩
    · exact ⟨Sum.inr j, by simp⟩

/-- Exact degree-$k$ $v$-function additivity for tensor products of polynomial quotient algebras
over a field `K`. -/
theorem idealDiagNu_sum_eq_add {σ₁ σ₂ : Type*} [Finite σ₁] [Finite σ₂] (K : Type*) [Field K]
    {I : Ideal (MvPolynomial σ₁ K)} {J : Ideal (MvPolynomial σ₂ K)}
    (hI : I ≤ varsMaximalIdeal σ₁ K) (hJ : J ≤ varsMaximalIdeal σ₂ K) {k : ℕ} (hk : 1 ≤ k) :
    idealDiagNu K (I.map (MvPolynomial.rename Sum.inl) ⊔ J.map (MvPolynomial.rename Sum.inr)) k =
      idealDiagNu K I k + idealDiagNu K J k := by
  have _ : Fintype σ₁ := Fintype.ofFinite σ₁
  have _ : Fintype σ₂ := Fintype.ofFinite σ₂
  let I_T : Ideal (MvPolynomial (σ₁ ⊕ σ₂) K) := I.map (MvPolynomial.rename Sum.inl)
  let J_T : Ideal (MvPolynomial (σ₁ ⊕ σ₂) K) := J.map (MvPolynomial.rename Sum.inr)
  have hI_T : I_T ≤ varsMaximalIdeal (σ₁ ⊕ σ₂) K := by
    rw [Ideal.map_le_iff_le_comap]
    refine hI.trans ?_
    rw [varsMaximalIdeal_def, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change MvPolynomial.rename Sum.inl (MvPolynomial.X i) ∈ varsMaximalIdeal (σ₁ ⊕ σ₂) K
    rw [MvPolynomial.rename_X]
    exact X_mem_varsMaximalIdeal (Sum.inl i)
  have hJ_T : J_T ≤ varsMaximalIdeal (σ₁ ⊕ σ₂) K := by
    rw [Ideal.map_le_iff_le_comap]
    refine hJ.trans ?_
    rw [varsMaximalIdeal_def, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change MvPolynomial.rename Sum.inr (MvPolynomial.X j) ∈ varsMaximalIdeal (σ₁ ⊕ σ₂) K
    rw [MvPolynomial.rename_X]
    exact X_mem_varsMaximalIdeal (Sum.inr j)
  have hIJ_T : I_T ⊔ J_T ≤ varsMaximalIdeal (σ₁ ⊕ σ₂) K := sup_le hI_T hJ_T
  let r₁ := idealDiagNu K I k
  let r₂ := idealDiagNu K J k
  let I' := varsBracketPow σ₁ K k ⊔ I
  let J' := varsBracketPow σ₂ K k ⊔ J
  have hsup_eq : varsBracketPow (σ₁ ⊕ σ₂) K k ⊔ (I_T ⊔ J_T) =
      I'.map (MvPolynomial.rename Sum.inl) ⊔ J'.map (MvPolynomial.rename Sum.inr) := by
    rw [varsBracketPow_sum_eq_sup, Ideal.map_sup, Ideal.map_sup]
    change (varsBracketPow σ₁ K k).map (MvPolynomial.rename Sum.inl) ⊔
        (varsBracketPow σ₂ K k).map (MvPolynomial.rename Sum.inr) ⊔ (I_T ⊔ J_T) =
      (varsBracketPow σ₁ K k).map (MvPolynomial.rename Sum.inl) ⊔ I_T ⊔
        ((varsBracketPow σ₂ K k).map (MvPolynomial.rename Sum.inr) ⊔ J_T)
    ac_rfl
  refine le_antisymm ?_ ?_
  · rw [idealDiagNu_le_iff K hIJ_T hk, varsMaximalIdeal_pow_le_iff]; intro d hd
    let d₁ : σ₁ →₀ ℕ := d.comapDomain Sum.inl Sum.inl_injective.injOn
    let d₂ : σ₂ →₀ ℕ := d.comapDomain Sum.inr Sum.inr_injective.injOn
    have hd_split : d = d₁.mapDomain Sum.inl + d₂.mapDomain Sum.inr := by
      ext (i | j)
      · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          Finsupp.mapDomain_of_notMem_range, add_zero, Finsupp.comapDomain_apply]
        rintro ⟨j, hj⟩; cases hj
      · rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range,
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add,
          Finsupp.comapDomain_apply]
        rintro ⟨i, hi⟩; cases hi
    have hdeg_split : d.degree = d₁.degree + d₂.degree := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum,
        Fintype.sum_sum_type]; rfl
    have hmon_split : MvPolynomial.monomial d (1 : K) =
        MvPolynomial.rename Sum.inl (MvPolynomial.monomial d₁ 1) *
          MvPolynomial.rename Sum.inr (MvPolynomial.monomial d₂ 1) := by
      rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, ← hd_split]
    rw [hmon_split, hsup_eq]
    by_cases h1 : r₁ + 1 ≤ d₁.degree
    · exact Ideal.mul_mem_right _ _ <| Ideal.mem_sup_left <| Ideal.mem_map_of_mem _ <|
        (idealDiagNu_le_iff K hI hk).mp le_rfl
          ((monomial_mem_varsMaximalIdeal_pow_iff d₁ (r₁ + 1)).mpr h1)
    · exact Ideal.mul_mem_left _ _ <| Ideal.mem_sup_right <| Ideal.mem_map_of_mem _ <|
        (idealDiagNu_le_iff K hJ hk).mp le_rfl
          ((monomial_mem_varsMaximalIdeal_pow_iff d₂ (r₂ + 1)).mpr (by omega))
  · rw [le_idealDiagNu_iff K hIJ_T hk]
    have hr₁ := (le_idealDiagNu_iff K hI hk).mp le_rfl
    have hr₂ := (le_idealDiagNu_iff K hJ hk).mp le_rfl
    rw [varsMaximalIdeal_pow_le_iff] at hr₁ hr₂; push Not at hr₁ hr₂
    obtain ⟨d₁, hd₁_deg, hd₁_notMem⟩ := hr₁
    obtain ⟨d₂, hd₂_deg, hd₂_notMem⟩ := hr₂
    intro hle
    let u := MvPolynomial.monomial d₁ (1 : K)
    let u' := MvPolynomial.monomial d₂ (1 : K)
    let w : MvPolynomial (σ₁ ⊕ σ₂) K :=
      MvPolynomial.rename Sum.inl u * MvPolynomial.rename Sum.inr u'
    have hw_deg : w ∈ (varsMaximalIdeal (σ₁ ⊕ σ₂) K) ^ (r₁ + r₂) := by
      have hw_eq : w = MvPolynomial.monomial
          (d₁.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂) +
            d₂.mapDomain (Sum.inr : σ₂ → σ₁ ⊕ σ₂)) (1 : K) := by
        simp [w, u, u', MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial]
      have hdeg₁ : (d₁.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂)).degree = d₁.degree :=
        Finsupp.degree_mapDomain Sum.inl d₁
      have hdeg₂ : (d₂.mapDomain (Sum.inr : σ₂ → σ₁ ⊕ σ₂)).degree = d₂.degree :=
        Finsupp.degree_mapDomain Sum.inr d₂
      rw [hw_eq, monomial_mem_varsMaximalIdeal_pow_iff, map_add, hdeg₁, hdeg₂]; omega
    have hmk_zero : Ideal.Quotient.mk
        (I'.map (MvPolynomial.rename Sum.inl) ⊔ J'.map (MvPolynomial.rename Sum.inr)) w = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hsup_eq ▸ hle hw_deg)
    have htmul_zero : Ideal.Quotient.mk I' u ⊗ₜ[K] Ideal.Quotient.mk J' u' = 0 := by
      have harg := congrArg (tensorQuotientAlgEquiv K I' J').symm hmk_zero
      simpa only [w, tensorQuotientAlgEquiv_symm_mk_mul_rename, map_zero] using harg
    exact tmul_ne_zero_of_field (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem])
      (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]) htmul_zero

private theorem quotient_varsMaximalIdeal_props {σ K : Type*} [Finite σ] [CommRing K]
    [Nontrivial K] {I : Ideal (MvPolynomial σ K)} (hI : I ≤ varsMaximalIdeal σ K) :
    ((varsMaximalIdeal σ K).map (Ideal.Quotient.mk I)).FG ∧
      (varsMaximalIdeal σ K).map (Ideal.Quotient.mk I) ≤
        ((varsMaximalIdeal σ K).map (Ideal.Quotient.mk I)).radical ∧
      (varsMaximalIdeal σ K).map (Ideal.Quotient.mk I) ≠ ⊤ := by
  classical
  have _ : Fintype σ := Fintype.ofFinite σ
  refine ⟨⟨Finset.univ.image (fun z : σ ↦ Ideal.Quotient.mk I (MvPolynomial.X z)), ?_⟩,
    Ideal.le_radical, fun htop ↦ ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, varsMaximalIdeal_def, Ideal.map_span]
    congr 1; ext x; simp
  · have h1 := Ideal.comap_mono (f := Ideal.Quotient.mk I) htop.ge
    rw [Ideal.comap_top, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hI] at h1
    exact varsMaximalIdeal_ne_top σ K (top_unique h1)

/-- Additivity of the characteristic-$p$ diagonal $F$-threshold across tensor products of graded
quotients of polynomial rings over a field `K`. -/
theorem fThreshold_tensorProduct_eq_add {σ₁ σ₂ : Type*} [Finite σ₁] [Finite σ₂]
    (K : Type*) [Field K] (p : ℕ) [CharP K p] [hp : Fact p.Prime]
    {I : Ideal (MvPolynomial σ₁ K)} {J : Ideal (MvPolynomial σ₂ K)}
    (hI : I ≤ varsMaximalIdeal σ₁ K) (hJ : J ≤ varsMaximalIdeal σ₂ K) :
    let IJ : Ideal (MvPolynomial (σ₁ ⊕ σ₂) K) :=
      I.map (MvPolynomial.rename Sum.inl) ⊔ J.map (MvPolynomial.rename Sum.inr)
    let _ : CharP (MvPolynomial σ₁ K ⧸ I) p :=
      charP_of_injective_ringHom (algebraMap_quotient_injective_of_le_varsMaximalIdeal hI) p
    let _ : CharP (MvPolynomial σ₂ K ⧸ J) p :=
      charP_of_injective_ringHom (algebraMap_quotient_injective_of_le_varsMaximalIdeal hJ) p
    let _ : CharP (MvPolynomial (σ₁ ⊕ σ₂) K ⧸ IJ) p :=
      charP_of_injective_ringHom (algebraMap_quotient_injective_of_le_varsMaximalIdeal
        (sup_le
          (Ideal.map_le_iff_le_comap.mpr (hI.trans (by
            rw [varsMaximalIdeal_def, Ideal.span_le]; rintro _ ⟨i, rfl⟩
            change MvPolynomial.rename Sum.inl (MvPolynomial.X i) ∈ varsMaximalIdeal (σ₁ ⊕ σ₂) K
            rw [MvPolynomial.rename_X]; exact X_mem_varsMaximalIdeal (Sum.inl i))))
          (Ideal.map_le_iff_le_comap.mpr (hJ.trans (by
            rw [varsMaximalIdeal_def, Ideal.span_le]; rintro _ ⟨j, rfl⟩
            change MvPolynomial.rename Sum.inr (MvPolynomial.X j) ∈ varsMaximalIdeal (σ₁ ⊕ σ₂) K
            rw [MvPolynomial.rename_X]; exact X_mem_varsMaximalIdeal (Sum.inr j)))))) p
    fThreshold ((varsMaximalIdeal (σ₁ ⊕ σ₂) K).map (Ideal.Quotient.mk IJ))
        ((varsMaximalIdeal (σ₁ ⊕ σ₂) K).map (Ideal.Quotient.mk IJ)) p =
      fThreshold ((varsMaximalIdeal σ₁ K).map (Ideal.Quotient.mk I))
          ((varsMaximalIdeal σ₁ K).map (Ideal.Quotient.mk I)) p +
        fThreshold ((varsMaximalIdeal σ₂ K).map (Ideal.Quotient.mk J))
          ((varsMaximalIdeal σ₂ K).map (Ideal.Quotient.mk J)) p := by
  intro IJ _ _ _
  have hI_p := quotient_varsMaximalIdeal_props hI
  have hJ_p := quotient_varsMaximalIdeal_props hJ
  have hsum := (tendsto_fThreshold p hI_p.1 hI_p.2.1 hI_p.2.2).add
    (tendsto_fThreshold p hJ_p.1 hJ_p.2.1 hJ_p.2.2)
  have hseq : (fun e : ℕ ↦
      (fThresholdNu ((varsMaximalIdeal (σ₁ ⊕ σ₂) K).map (Ideal.Quotient.mk IJ))
          ((varsMaximalIdeal (σ₁ ⊕ σ₂) K).map (Ideal.Quotient.mk IJ)) p e : ℝ) / ((p : ℝ) ^ e)) =
      fun e : ℕ ↦
        (fThresholdNu ((varsMaximalIdeal σ₁ K).map (Ideal.Quotient.mk I))
            ((varsMaximalIdeal σ₁ K).map (Ideal.Quotient.mk I)) p e : ℝ) / ((p : ℝ) ^ e) +
          (fThresholdNu ((varsMaximalIdeal σ₂ K).map (Ideal.Quotient.mk J))
            ((varsMaximalIdeal σ₂ K).map (Ideal.Quotient.mk J)) p e : ℝ) / ((p : ℝ) ^ e) := by
    ext e
    rw [← idealDiagNu_eq_fThresholdNu_quotient K IJ p e,
      ← idealDiagNu_eq_fThresholdNu_quotient K I p e,
      ← idealDiagNu_eq_fThresholdNu_quotient K J p e,
      idealDiagNu_sum_eq_add K hI hJ (Nat.one_le_pow e p hp.out.pos)]
    push_cast; ring
  rw [fThreshold_def, hseq, hsum.limUnder_eq]

/-- Decomposition of `binomialEdgeIdeal (G₁ ⊕g G₂) K` under `Equiv.sumSumSumComm`. -/
theorem binomialEdgeIdeal_sum {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (K : Type*) [CommRing K] :
    binomialEdgeIdeal (G₁ ⊕g G₂) K =
      ((binomialEdgeIdeal G₁ K).map (MvPolynomial.rename Sum.inl) ⊔
          (binomialEdgeIdeal G₂ K).map (MvPolynomial.rename Sum.inr)).map
        (MvPolynomial.renameEquiv K (Equiv.sumSumSumComm V₁ V₁ V₂ V₂)).toRingHom := by
  have happ : ∀ p : MvPolynomial ((V₁ ⊕ V₁) ⊕ (V₂ ⊕ V₂)) K,
      (MvPolynomial.renameEquiv K (Equiv.sumSumSumComm V₁ V₁ V₂ V₂)).toRingHom p =
        MvPolynomial.rename (Equiv.sumSumSumComm V₁ V₁ V₂ V₂) p := fun _ ↦ rfl
  rw [Ideal.map_sup, binomialEdgeIdeal_def, binomialEdgeIdeal_def, binomialEdgeIdeal_def,
    Ideal.map_span, Ideal.map_span, Ideal.map_span, Ideal.map_span, ← Ideal.span_union]
  congr 1; ext f
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, happ]
  refine ⟨?_, ?_⟩
  · rintro ⟨i₁ | i₂, j₁ | j₂, hadj, rfl⟩
    · refine Or.inl ⟨_, ⟨binomEdgeGen K i₁ j₁, ⟨i₁, j₁, SimpleGraph.sum_adj_inl.mp hadj, rfl⟩,
        rfl⟩, ?_⟩
      simp [binomEdgeGen_def, xVar_def, yVar_def]
    · simp at hadj
    · simp at hadj
    · refine Or.inr ⟨_, ⟨binomEdgeGen K i₂ j₂, ⟨i₂, j₂, SimpleGraph.sum_adj_inr.mp hadj, rfl⟩,
        rfl⟩, ?_⟩
      simp [binomEdgeGen_def, xVar_def, yVar_def]
  · rintro (⟨_, ⟨_, ⟨i₁, j₁, hadj, rfl⟩, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨i₂, j₂, hadj, rfl⟩, rfl⟩, rfl⟩)
    · refine ⟨Sum.inl i₁, Sum.inl j₁, SimpleGraph.sum_adj_inl.mpr hadj, ?_⟩
      simp [binomEdgeGen_def, xVar_def, yVar_def]
    · refine ⟨Sum.inr i₂, Sum.inr j₂, SimpleGraph.sum_adj_inr.mpr hadj, ?_⟩
      simp [binomEdgeGen_def, xVar_def, yVar_def]

private theorem diagNu_sum_of_field {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu (G₁ ⊕g G₂) K k = diagNu G₁ K k + diagNu G₂ K k := by
  let e := Equiv.sumSumSumComm V₁ V₁ V₂ V₂
  let τ := (MvPolynomial.renameEquiv K e).toRingHom
  have hbij : Function.Bijective τ := (MvPolynomial.renameEquiv K e).bijective
  let IJ := (binomialEdgeIdeal G₁ K).map (MvPolynomial.rename Sum.inl) ⊔
    (binomialEdgeIdeal G₂ K).map (MvPolynomial.rename Sum.inr)
  have heq : diagNu (G₁ ⊕g G₂) K k = idealDiagNu K IJ k := by
    rw [diagNu_def, idealDiagNu_def, binomialEdgeIdeal_sum G₁ G₂ K]; congr 1; ext r
    simp only [Set.mem_ofPred_eq, not_iff_not]
    rw [← map_renameEquiv_varsMaximalIdeal e, ← map_renameEquiv_varsBracketPow e k,
      ← Ideal.map_pow, ← Ideal.map_sup]
    exact ⟨fun h ↦ by
        have h1 := Ideal.comap_mono (f := τ) h
        rwa [Ideal.comap_map_of_bijective τ hbij, Ideal.comap_map_of_bijective τ hbij] at h1,
      Ideal.map_mono⟩
  rw [heq, idealDiagNu_sum_eq_add K (binomialEdgeIdeal_le_varsMaximalIdeal G₁ K)
    (binomialEdgeIdeal_le_varsMaximalIdeal G₂ K) hk, ← diagNu_eq_idealDiagNu,
    ← diagNu_eq_idealDiagNu]

end TensorProductAdditivity

/-! ### 2. Monomial Reduction Relation, Exact Monomial Membership, and $2 \times 2$ Reduction -/

section MonomialReduction

/-- Single $2 \times 2$ binomial exchange step along an edge `G.Adj i j`, replacing $x_i y_j$ by
$x_j y_i$ in `d`. -/
@[expose] def BinomStep {V : Type*} (G : SimpleGraph V) (d d' : (V ⊕ V) →₀ ℕ) : Prop :=
  ∃ (i j : V) (m : (V ⊕ V) →₀ ℕ), G.Adj i j ∧
    d = m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 ∧
    d' = m + Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1

/-- Definitional formula for `BinomStep`. -/
theorem binomStep_def {V : Type*} (G : SimpleGraph V) (d d' : (V ⊕ V) →₀ ℕ) :
    BinomStep G d d' ↔
      ∃ (i j : V) (m : (V ⊕ V) →₀ ℕ), G.Adj i j ∧
        d = m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 ∧
        d' = m + Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1 := Iff.rfl

/-- Symmetry of `BinomStep`. -/
theorem BinomStep.symm {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomStep G d d') : BinomStep G d' d := by
  rcases h with ⟨i, j, m, hadj, hd, hd'⟩; exact ⟨j, i, m, hadj.symm, hd', hd⟩

/-- Equivalence relation $\sim_G$ on multidegrees generated by `BinomStep G`. -/
@[expose] def BinomEquiv {V : Type*} (G : SimpleGraph V) :
    ((V ⊕ V) →₀ ℕ) → ((V ⊕ V) →₀ ℕ) → Prop :=
  Relation.EqvGen (BinomStep G)

/-- Definitional formula for `BinomEquiv`. -/
theorem binomEquiv_def {V : Type*} (G : SimpleGraph V) :
    BinomEquiv G = Relation.EqvGen (BinomStep G) := rfl

/-- Reflexivity of `BinomEquiv`. -/
@[refl]
theorem BinomEquiv.refl {V : Type*} (G : SimpleGraph V) (d : (V ⊕ V) →₀ ℕ) :
    BinomEquiv G d d := Relation.EqvGen.refl d

/-- Symmetry of `BinomEquiv`. -/
theorem BinomEquiv.symm {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') : BinomEquiv G d' d := Relation.EqvGen.symm d d' h

/-- Transitivity of `BinomEquiv`. -/
theorem BinomEquiv.trans {V : Type*} {G : SimpleGraph V} {d₁ d₂ d₃ : (V ⊕ V) →₀ ℕ}
    (h₁₂ : BinomEquiv G d₁ d₂) (h₂₃ : BinomEquiv G d₂ d₃) : BinomEquiv G d₁ d₃ :=
  Relation.EqvGen.trans d₁ d₂ d₃ h₁₂ h₂₃

/-- Every single step `BinomStep G d d'` implies `BinomEquiv G d d'`. -/
theorem BinomStep.binomEquiv {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomStep G d d') : BinomEquiv G d d' := Relation.EqvGen.rel d d' h

/-- Subgraph monotonicity of `BinomEquiv`. -/
theorem BinomEquiv.mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H)
    {d d' : (V ⊕ V) →₀ ℕ} (h : BinomEquiv G d d') : BinomEquiv H d d' := by
  induction h with
  | rel a b hab =>
    rcases hab with ⟨i, j, m, hadj, ha, hb⟩
    exact Relation.EqvGen.rel a b ⟨i, j, m, hGH hadj, ha, hb⟩
  | refl a => exact Relation.EqvGen.refl a
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Total $x$-degree of a multidegree `d : (V ⊕ V) →₀ ℕ`. -/
@[expose] def xDegree {V : Type*} (d : (V ⊕ V) →₀ ℕ) : ℕ :=
  d.sum fun z n ↦ Sum.casesOn z (fun _ ↦ n) (fun _ ↦ 0)

/-- Definitional formula for `xDegree`. -/
theorem xDegree_def {V : Type*} (d : (V ⊕ V) →₀ ℕ) :
    xDegree d = d.sum fun z n ↦ Sum.casesOn z (fun _ ↦ n) (fun _ ↦ 0) := rfl

/-- Total $y$-degree of a multidegree `d : (V ⊕ V) →₀ ℕ`. -/
@[expose] def yDegree {V : Type*} (d : (V ⊕ V) →₀ ℕ) : ℕ :=
  d.sum fun z n ↦ Sum.casesOn z (fun _ ↦ 0) (fun _ ↦ n)

/-- Definitional formula for `yDegree`. -/
theorem yDegree_def {V : Type*} (d : (V ⊕ V) →₀ ℕ) :
    yDegree d = d.sum fun z n ↦ Sum.casesOn z (fun _ ↦ 0) (fun _ ↦ n) := rfl

/-- `xDegree` is additive in `d`. -/
@[simp, grind =]
theorem xDegree_add {V : Type*} (d₁ d₂ : (V ⊕ V) →₀ ℕ) :
    xDegree (d₁ + d₂) = xDegree d₁ + xDegree d₂ :=
  Finsupp.sum_add_index' (fun z ↦ by cases z <;> rfl) (fun z _ _ ↦ by cases z <;> rfl)

/-- `yDegree` is additive in `d`. -/
@[simp, grind =]
theorem yDegree_add {V : Type*} (d₁ d₂ : (V ⊕ V) →₀ ℕ) :
    yDegree (d₁ + d₂) = yDegree d₁ + yDegree d₂ :=
  Finsupp.sum_add_index' (fun z ↦ by cases z <;> rfl) (fun z _ _ ↦ by cases z <;> rfl)

/-- `BinomEquiv` preserves total degree `d.degree`. -/
theorem BinomEquiv.degree_eq {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') : d.degree = d'.degree := by
  induction h with
  | rel _ _ hab => rcases hab with ⟨_, _, _, -, rfl, rfl⟩; simp [Finsupp.degree_single]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `BinomEquiv` preserves `d.sum fun _ n ↦ n`. -/
theorem BinomEquiv.sum_eq {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') : (d.sum fun _ n ↦ n) = (d'.sum fun _ n ↦ n) := h.degree_eq

/-- `BinomEquiv` preserves `xDegree`. -/
theorem BinomEquiv.xDegree_eq {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') : xDegree d = xDegree d' := by
  induction h with
  | rel _ _ hab =>
    rcases hab with ⟨i, j, m, -, rfl, rfl⟩
    rw [xDegree_add, xDegree_add, xDegree_add, xDegree_add]
    simp [xDegree_def]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `BinomEquiv` preserves `yDegree`. -/
theorem BinomEquiv.yDegree_eq {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') : yDegree d = yDegree d' := by
  induction h with
  | rel _ _ hab =>
    rcases hab with ⟨i, j, m, -, rfl, rfl⟩
    rw [yDegree_add, yDegree_add, yDegree_add, yDegree_add]
    simp [yDegree_def]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `BinomEquiv` preserves every column sum `d (Sum.inl v) + d (Sum.inr v)`. -/
theorem BinomEquiv.colSum_eq {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') (v : V) :
    d (Sum.inl v) + d (Sum.inr v) = d' (Sum.inl v) + d' (Sum.inr v) := by
  classical
  induction h with
  | rel _ _ hab =>
    rcases hab with ⟨i, j, m, -, rfl, rfl⟩
    simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      ↓reduceIte]; omega
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `BinomEquiv` preserves the vertex support `monomialVerts`. -/
theorem BinomEquiv.monomialVerts_eq {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') : monomialVerts d = monomialVerts d' := by
  ext v; simp only [mem_monomialVerts_iff_add_pos, h.colSum_eq v]

/-- If `BinomEquiv G d d'`, then `monomial d 1 - monomial d' 1 ∈ binomialEdgeIdeal G K`. -/
theorem BinomEquiv.sub_mem_binomialEdgeIdeal {V : Type*} {G : SimpleGraph V} (K : Type*)
    [CommRing K] {d d' : (V ⊕ V) →₀ ℕ} (h : BinomEquiv G d d') :
    MvPolynomial.monomial d (1 : K) - MvPolynomial.monomial d' 1 ∈ binomialEdgeIdeal G K := by
  induction h with
  | rel _ _ hab =>
    rcases hab with ⟨i, j, m, hadj, rfl, rfl⟩
    have heq : MvPolynomial.monomial
          (m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) (1 : K) -
        MvPolynomial.monomial
          (m + Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1) (1 : K) =
        MvPolynomial.monomial m (1 : K) * binomEdgeGen K i j := by
      simp only [binomEdgeGen_def, xVar_def, yVar_def]
      change _ = MvPolynomial.monomial m (1 : K) *
        (MvPolynomial.monomial (Finsupp.single (Sum.inl i) 1) 1 *
          MvPolynomial.monomial (Finsupp.single (Sum.inr j) 1) 1 -
         MvPolynomial.monomial (Finsupp.single (Sum.inl j) 1) 1 *
          MvPolynomial.monomial (Finsupp.single (Sum.inr i) 1) 1)
      rw [mul_sub]
      simp only [MvPolynomial.monomial_mul_monomial, mul_one, ← add_assoc]
    exact heq ▸ Ideal.mul_mem_left _ _ (binomEdgeGen_mem_binomialEdgeIdeal K hadj)
  | refl _ => rw [sub_self]; exact zero_mem _
  | symm _ _ _ ih => rw [← neg_sub]; exact neg_mem ih
  | trans a b c _ _ ih₁ ih₂ =>
    have hadd : MvPolynomial.monomial a (1 : K) - MvPolynomial.monomial c 1 =
        (MvPolynomial.monomial a 1 - MvPolynomial.monomial b 1) +
          (MvPolynomial.monomial b 1 - MvPolynomial.monomial c 1) := by ring
    exact hadd ▸ add_mem ih₁ ih₂

/-- **Exact Monomial Membership Criterion**: over `[Nontrivial K]`, `monomial d 1` belongs to
`varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K` iff `d` is `BinomEquiv`-equivalent to some
`d'` having an entry `k ≤ d' z`. -/
theorem monomial_mem_sup_binomialEdgeIdeal_iff {V : Type*} (G : SimpleGraph V) (K : Type*)
    [CommRing K] [Nontrivial K] (k : ℕ) (d : (V ⊕ V) →₀ ℕ) :
    MvPolynomial.monomial d (1 : K) ∈ varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K ↔
      ∃ d' : (V ⊕ V) →₀ ℕ, BinomEquiv G d d' ∧ ∃ z : V ⊕ V, k ≤ d' z := by
  classical
  refine ⟨fun hmem ↦ ?_, fun ⟨d', hdd', z, hz⟩ ↦ ?_⟩
  · by_contra hno
    let φ : MvPolynomial (V ⊕ V) K →ₗ[K] K :=
      (MvPolynomial.basisMonomials (V ⊕ V) K).constr K fun c ↦
        if BinomEquiv G d c then (1 : K) else 0
    have hφ_mon : ∀ (c : (V ⊕ V) →₀ ℕ) (a : K),
        φ (MvPolynomial.monomial c a) = if BinomEquiv G d c then a else 0 := fun c a ↦ by
      have hsmul : MvPolynomial.monomial c a = a • MvPolynomial.basisMonomials (V ⊕ V) K c := by
        rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, Module.Basis.constr_basis]; split_ifs <;> simp
    have hφ_bp : ∀ f ∈ varsBracketPow (V ⊕ V) K k, φ f = 0 := fun f hf ↦ by
      rw [MvPolynomial.as_sum f, map_sum]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      obtain ⟨z, hz⟩ := mem_varsBracketPow_iff.mp hf c (MvPolynomial.mem_support_iff.mp hc)
      rw [hφ_mon, ite_eq_right_iff]; exact fun hdc ↦ False.elim (hno ⟨c, hdc, z, hz⟩)
    have hφ_JG : ∀ f ∈ binomialEdgeIdeal G K, ∀ g : MvPolynomial (V ⊕ V) K, φ (g * f) = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        rcases hf with ⟨i, j, hadj, rfl⟩; intro g
        rw [MvPolynomial.as_sum g, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        let d₁ := m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1
        let d₂ := m + Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1
        have hmul : MvPolynomial.monomial m (g.coeff m) * binomEdgeGen K i j =
            MvPolynomial.monomial d₁ (g.coeff m) - MvPolynomial.monomial d₂ (g.coeff m) := by
          simp only [binomEdgeGen_def, xVar_def, yVar_def]
          change MvPolynomial.monomial m (g.coeff m) *
            (MvPolynomial.monomial (Finsupp.single (Sum.inl i) 1) 1 *
              MvPolynomial.monomial (Finsupp.single (Sum.inr j) 1) 1 -
             MvPolynomial.monomial (Finsupp.single (Sum.inl j) 1) 1 *
              MvPolynomial.monomial (Finsupp.single (Sum.inr i) 1) 1) = _
          rw [mul_sub]
          simp only [MvPolynomial.monomial_mul_monomial, mul_one, d₁, d₂, ← add_assoc]
        have hstep : BinomStep G d₁ d₂ := ⟨i, j, m, hadj, rfl, rfl⟩
        have heqv : BinomEquiv G d d₁ ↔ BinomEquiv G d d₂ :=
          ⟨fun h ↦ h.trans hstep.binomEquiv, fun h ↦ h.trans hstep.symm.binomEquiv⟩
        rw [hmul, map_sub, hφ_mon, hφ_mon]
        by_cases h₁ : BinomEquiv G d d₁
        · have h₂ : BinomEquiv G d d₂ := heqv.mp h₁
          simp [h₁, h₂]
        · have h₂ : ¬ BinomEquiv G d d₂ := fun h ↦ h₁ (heqv.mpr h)
          simp [h₁, h₂]
      | zero => intro g; simp
      | add f₁ f₂ _ _ ih₁ ih₂ => intro g; rw [mul_add, map_add, ih₁ g, ih₂ g, add_zero]
      | smul h f _ ih =>
        intro g
        have hassoc : g * (h • f) = (g * h) * f := by rw [smul_eq_mul]; ring
        rw [hassoc, ih (g * h)]
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
    have h1 : φ (MvPolynomial.monomial d 1) = 1 := by simp [hφ_mon, BinomEquiv.refl]
    have h0 : φ (MvPolynomial.monomial d 1) = 0 := by
      rw [← huv, map_add, hφ_bp u hu, ← one_mul v, hφ_JG v hv 1, add_zero]
    exact one_ne_zero (h1.symm.trans h0)
  · have hsum : MvPolynomial.monomial d (1 : K) =
        MvPolynomial.monomial d' 1 + (MvPolynomial.monomial d 1 - MvPolynomial.monomial d' 1) := by
      ring
    exact hsum ▸ add_mem (Ideal.mem_sup_left (monomial_mem_varsBracketPow_of_le hz))
      (Ideal.mem_sup_right (hdd'.sub_mem_binomialEdgeIdeal K))

/-- Base-ring independence of `diagNu` over nontrivial commutative rings. -/
theorem diagNu_ring_indep {V : Type*} (G : SimpleGraph V) (K₁ K₂ : Type*) [CommRing K₁]
    [Nontrivial K₁] [CommRing K₂] [Nontrivial K₂] (k : ℕ) :
    diagNu G K₁ k = diagNu G K₂ k := by
  simp only [diagNu_def, varsMaximalIdeal_pow_le_iff, monomial_mem_sup_binomialEdgeIdeal_iff]

/-- Base-ring independence of `diagFThreshold` over nontrivial commutative rings. -/
theorem diagFThreshold_ring_indep {V : Type*} (G : SimpleGraph V) (K₁ K₂ : Type*) [CommRing K₁]
    [Nontrivial K₁] [CommRing K₂] [Nontrivial K₂] :
    diagFThreshold G K₁ = diagFThreshold G K₂ := by
  simp only [diagFThreshold_def, diagNu_ring_indep G K₁ K₂]

/-- Additivity of `diagNu` across disjoint sums of graphs `G₁ ⊕g G₂` over any nontrivial
commutative ring `K`. -/
theorem diagNu_sum {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu (G₁ ⊕g G₂) K k = diagNu G₁ K k + diagNu G₂ K k := by
  rw [diagNu_ring_indep (G₁ ⊕g G₂) K ℝ, diagNu_ring_indep G₁ K ℝ, diagNu_ring_indep G₂ K ℝ]
  exact diagNu_sum_of_field G₁ G₂ ℝ hk

private theorem binomEquiv_iter_step {V : Type*} {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j)
    (m : (V ⊕ V) →₀ ℕ) (t : ℕ) :
    BinomEquiv G
      (m + Finsupp.single (Sum.inl i) t + Finsupp.single (Sum.inr j) t)
      (m + Finsupp.single (Sum.inl j) t + Finsupp.single (Sum.inr i) t) := by
  induction t generalizing m with
  | zero => simp [BinomEquiv.refl]
  | succ t ih =>
    let m' := m + Finsupp.single (Sum.inl i) t + Finsupp.single (Sum.inr j) t
    have h1 : m + Finsupp.single (Sum.inl i) (t + 1) + Finsupp.single (Sum.inr j) (t + 1) =
        m' + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 := by
      simp only [m', Finsupp.single_add]; ac_rfl
    have h2 : m' + Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1 =
        (m + Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1) +
          Finsupp.single (Sum.inl i) t + Finsupp.single (Sum.inr j) t := by dsimp only [m']; ac_rfl
    have h3 : (m + Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1) +
          Finsupp.single (Sum.inl j) t + Finsupp.single (Sum.inr i) t =
        m + Finsupp.single (Sum.inl j) (t + 1) + Finsupp.single (Sum.inr i) (t + 1) := by
      rw [Nat.add_comm t 1, Finsupp.single_add, Finsupp.single_add]; ac_rfl
    rw [h1]
    exact (BinomStep.binomEquiv ⟨i, j, m', hadj, rfl, rfl⟩).trans (h2 ▸ h3 ▸ ih _)

/-- **$2 \times 2$ Edge Reduction Bound**: if `G.Adj i j` and
`2 * (k - 1) + 1 ≤ d (Sum.inl i) + d (Sum.inl j) + d (Sum.inr i) + d (Sum.inr j)`, then
`monomial d 1 ∈ varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K`. -/
theorem monomial_mem_of_edge_sum_ge {V : Type*} {G : SimpleGraph V} (K : Type*) [CommRing K]
    {i j : V} (hadj : G.Adj i j) (d : (V ⊕ V) →₀ ℕ) (k : ℕ)
    (hsum : 2 * (k - 1) + 1 ≤ d (Sum.inl i) + d (Sum.inl j) + d (Sum.inr i) + d (Sum.inr j)) :
    MvPolynomial.monomial d (1 : K) ∈ varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K := by
  classical
  have hij : i ≠ j := G.ne_of_adj hadj
  suffices hex : ∃ d' : (V ⊕ V) →₀ ℕ, BinomEquiv G d d' ∧ ∃ z : V ⊕ V, k ≤ d' z by
    rcases hex with ⟨d', hdd', z, hz⟩
    have heq : MvPolynomial.monomial d (1 : K) =
        MvPolynomial.monomial d' 1 + (MvPolynomial.monomial d 1 - MvPolynomial.monomial d' 1) := by
      ring
    exact heq ▸ add_mem (Ideal.mem_sup_left (monomial_mem_varsBracketPow_of_le hz))
      (Ideal.mem_sup_right (hdd'.sub_mem_binomialEdgeIdeal K))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨d, BinomEquiv.refl G d, Sum.inl i, Nat.zero_le _⟩
  · let ai := d (Sum.inl i); let aj := d (Sum.inl j)
    let bi := d (Sum.inr i); let bj := d (Sum.inr j)
    let m₀ : (V ⊕ V) →₀ ℕ := d - (Finsupp.single (Sum.inl i) ai + Finsupp.single (Sum.inl j) aj +
      Finsupp.single (Sum.inr i) bi + Finsupp.single (Sum.inr j) bj)
    have hd_eq : d = m₀ + Finsupp.single (Sum.inl i) ai + Finsupp.single (Sum.inl j) aj +
        Finsupp.single (Sum.inr i) bi + Finsupp.single (Sum.inr j) bj := by
      ext (v | v)
      · simp only [m₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero]
        split_ifs with h1 h2 <;> simp_all [ai, aj]
      · simp only [m₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add]
        split_ifs with h1 h2 <;> simp_all [bi, bj]
    let t₁ := min ai bj
    let ai' := ai - t₁; let aj' := aj + t₁; let bi' := bi + t₁; let bj' := bj - t₁
    let d₁ := m₀ + Finsupp.single (Sum.inl i) ai' + Finsupp.single (Sum.inl j) aj' +
      Finsupp.single (Sum.inr i) bi' + Finsupp.single (Sum.inr j) bj'
    have hd₁ : BinomEquiv G d d₁ := by
      let base₁ := m₀ + Finsupp.single (Sum.inl i) ai' + Finsupp.single (Sum.inl j) aj +
        Finsupp.single (Sum.inr i) bi + Finsupp.single (Sum.inr j) bj'
      have hstart : d = base₁ + Finsupp.single (Sum.inl i) t₁ + Finsupp.single (Sum.inr j) t₁ := by
        rw [hd_eq]; dsimp only [base₁, ai', bj']
        have hai : Finsupp.single (Sum.inl i : V ⊕ V) (ai - t₁) +
            Finsupp.single (Sum.inl i : V ⊕ V) t₁ =
            Finsupp.single (Sum.inl i : V ⊕ V) ai := by
          rw [← Finsupp.single_add, Nat.sub_add_cancel (Nat.min_le_left ai bj)]
        have hbj : Finsupp.single (Sum.inr j : V ⊕ V) (bj - t₁) +
            Finsupp.single (Sum.inr j : V ⊕ V) t₁ =
            Finsupp.single (Sum.inr j : V ⊕ V) bj := by
          rw [← Finsupp.single_add, Nat.sub_add_cancel (Nat.min_le_right ai bj)]
        rw [← hai, ← hbj]; ac_rfl
      have hend : base₁ + Finsupp.single (Sum.inl j) t₁ + Finsupp.single (Sum.inr i) t₁ = d₁ := by
        dsimp only [base₁, d₁, aj', bi']; simp only [Finsupp.single_add]; abel
      rw [hstart, ← hend]; exact binomEquiv_iter_step hadj base₁ t₁
    let t₂ := min aj' bi'
    let ai'' := ai' + t₂; let aj'' := aj' - t₂; let bi'' := bi' - t₂; let bj'' := bj' + t₂
    let d₂ := m₀ + Finsupp.single (Sum.inl i) ai'' + Finsupp.single (Sum.inl j) aj'' +
      Finsupp.single (Sum.inr i) bi'' + Finsupp.single (Sum.inr j) bj''
    have hd₂ : BinomEquiv G d₁ d₂ := by
      let base₂ := m₀ + Finsupp.single (Sum.inl i) ai' + Finsupp.single (Sum.inl j) aj'' +
        Finsupp.single (Sum.inr i) bi'' + Finsupp.single (Sum.inr j) bj'
      have hstart : d₁ = base₂ + Finsupp.single (Sum.inl j) t₂ + Finsupp.single (Sum.inr i) t₂ := by
        dsimp only [d₁, base₂, aj'', bi'']
        have haj : Finsupp.single (Sum.inl j : V ⊕ V) (aj' - t₂) +
            Finsupp.single (Sum.inl j : V ⊕ V) t₂ =
            Finsupp.single (Sum.inl j : V ⊕ V) aj' := by
          rw [← Finsupp.single_add, Nat.sub_add_cancel (Nat.min_le_left aj' bi')]
        have hbi : Finsupp.single (Sum.inr i : V ⊕ V) (bi' - t₂) +
            Finsupp.single (Sum.inr i : V ⊕ V) t₂ =
            Finsupp.single (Sum.inr i : V ⊕ V) bi' := by
          rw [← Finsupp.single_add, Nat.sub_add_cancel (Nat.min_le_right aj' bi')]
        rw [← haj, ← hbi]; abel
      have hend : base₂ + Finsupp.single (Sum.inl i) t₂ + Finsupp.single (Sum.inr j) t₂ = d₂ := by
        dsimp only [base₂, d₂, ai'', bj'']; simp only [Finsupp.single_add]; abel
      rw [hstart, ← hend]; exact binomEquiv_iter_step hadj.symm base₂ t₂
    have hm₀_zero : m₀ (Sum.inl i) = 0 ∧ m₀ (Sum.inl j) = 0 ∧
        m₀ (Sum.inr i) = 0 ∧ m₀ (Sum.inr j) = 0 := by
      dsimp only [m₀, ai, aj, bi, bj]; simp [hij, hij.symm]
    have hd₁_vals : d₁ (Sum.inl j) = aj' ∧ d₁ (Sum.inr i) = bi' := by
      dsimp only [d₁]; simp [hm₀_zero.2.1, hm₀_zero.2.2.1, hij, hij.symm]
    have hd₂_vals : d₂ (Sum.inl i) = ai'' ∧ d₂ (Sum.inr j) = bj'' := by
      dsimp only [d₂]; simp [hm₀_zero.1, hm₀_zero.2.2.2, hij, hij.symm]
    have hbig : k ≤ aj' ∨ k ≤ bi' ∨ k ≤ ai'' ∨ k ≤ bj'' := by
      dsimp only [ai'', bj'', t₂, ai', aj', bi', bj', t₁]
      change 2 * (k - 1) + 1 ≤ ai + aj + bi + bj at hsum; omega
    rcases hbig with h | h | h | h
    · exact ⟨d₁, hd₁, Sum.inl j, hd₁_vals.1 ▸ h⟩
    · exact ⟨d₁, hd₁, Sum.inr i, hd₁_vals.2 ▸ h⟩
    · exact ⟨d₂, hd₁.trans hd₂, Sum.inl i, hd₂_vals.1 ▸ h⟩
    · exact ⟨d₂, hd₁.trans hd₂, Sum.inr j, hd₂_vals.2 ▸ h⟩

end MonomialReduction

end Papers.arxiv_2608_28083
