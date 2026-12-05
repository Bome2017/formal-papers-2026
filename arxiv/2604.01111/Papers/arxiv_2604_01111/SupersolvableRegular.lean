module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez,
   "Further results on modularity in evolution algebras", arXiv:2604.01111,
   https://arxiv.org/abs/2604.01111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01111.Defs
public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.ModularLattice

import Papers.arxiv_2604_01111.FlagModularity
import PaperLib.Algebra.EvolutionAlgebra.Support
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Modularity in Supersolvable Regular Evolution Algebras

Formalization of the subalgebra-theory prerequisites for regular evolution algebras and Section 4
of *Further results on modularity in evolution algebras* (`arXiv:2604.01111`):
- 1D subalgebra bijection `(xᵢ²) = (ωᵀ)⁻¹ x` (`oneDimSubalgebraEquivOfMatrixSolutions`),
  subalgebra heredity (`isEvolutionAlgebra_subalgebra_of_isPerfect`), and 3D 2D-subalgebra
  criterion (`exists_twoDimSubalgebra_span_basis_iff_of_isAlgClosed`).
- Non-solvable diagonal family (`isSupersolvable_ofMatrix_diagMatrix`,
  `not_isSolvable_ofMatrix_diagMatrix`), lower-triangular `1`s-diagonal characterization
  (`isSupersolvable_iff_exists_lowerTriangular_ones`), and quasi-ideal equivalence
  (`isModularLattice_iff_forall_isQuasiIdeal_of_isSupersolvable`).
- 1D-subalgebra quadratic system (`mem_idempotents_regSupersolvableAlg_iff`), necessary conditions
  (`cond_mod_regSupersolvableAlg`), modularity of the 3D model
  (`isModularLattice_regSupersolvableAlg_model`), and complete 3D and arbitrary-dimension
  classifications (`isModularLattice_iff_nonempty_algEquiv_regSupersolvableAlg`,
  `isModularLattice_iff_finrank_le_two_or_algEquiv_regSupersolvableAlg`) with `ℂ` witnesses.

## Source correspondence

- `modularity_evolution.tex` (`arXiv:2604.01111`):
  - Section 2 (lines 189–206): `oneDimSubalgebraEquivOfMatrixSolutions`,
    `isEvolutionAlgebra_subalgebra_of_isPerfect`,
    `exists_twoDimSubalgebra_span_basis_iff_of_isAlgClosed`.
  - Section 4 (`\label{sec:4}`, lines 381–550): `isSupersolvable_ofMatrix_diagMatrix`,
    `not_isSolvable_ofMatrix_diagMatrix`, `isSupersolvable_iff_exists_lowerTriangular_ones`
    (`\label{prop:super_triangular}`), `mem_idempotents_regSupersolvableAlg_iff`
    (`\eqref{eq:sist_supersoluble}`), `isModularLattice_iff_forall_isQuasiIdeal_of_isSupersolvable`
    (`\label{rem:qi_super}`), `cond_mod_regSupersolvableAlg` (`\label{prop:cond_mod}`),
    `regSupersolvableModel_oneDim_classification`, `regSupersolvableModel_twoDim_classification`,
    `isModularLattice_regSupersolvableAlg_model` (`Figure \label{example:reg_sup}`),
    `isModularLattice_iff_nonempty_algEquiv_regSupersolvableAlg` (`\label{th:char_mod}`),
    `isModularLattice_iff_finrank_le_two_or_algEquiv_regSupersolvableAlg`
    (`\label{th:char_sup_reg}` and Remark 4.6).
-/

namespace Papers.arxiv_2604_01111

open EvolutionAlgebra NonAssocAlgebra

public section

/-! ### 1. Subalgebras of regular evolution algebras -/

section RegularSubalgebras

private lemma mem_nonzeroIdempotents_ofMatrix_iff_sq {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (ω : Matrix ι ι K) (hdet : ω.det ≠ 0) (u : OfMatrix ω) :
    u ∈ nonzeroIdempotents (OfMatrix ω) ↔
      ofMatrixEquiv ω u ≠ 0 ∧
        ∀ i : ι, (ofMatrixEquiv ω u i) ^ 2 = (ω.transpose⁻¹).mulVec (ofMatrixEquiv ω u) i := by
  have hunit : IsUnit ω.transpose.det := Matrix.det_transpose ω ▸ isUnit_iff_ne_zero.mpr hdet
  rw [mem_nonzeroIdempotents_iff, isNonzeroIdempotent_iff, (ofMatrixEquiv ω).map_ne_zero_iff.symm,
    and_congr_right_iff]
  have hsq : ω.transpose.mulVec (fun k ↦ ofMatrixEquiv ω u k ^ 2) = ofMatrixEquiv ω (u * u) :=
    funext fun j ↦ by
      change _ = (u * u) j; rw [ofMatrix_mul_apply]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sq]
  refine fun _ ↦ ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hvec := congrArg (fun v ↦ (ω.transpose⁻¹).mulVec v i) (hsq.trans (congrArg _ h))
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at hvec
    exact hvec
  · have hvec := congrArg ω.transpose.mulVec (funext h)
    rw [hsq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] at hvec
    exact (ofMatrixEquiv ω).injective hvec

private lemma span_singleton_mul_closed {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] {u : E} (c : K) (hu : u * u = c • u) :
    ∀ x y : E, x ∈ Submodule.span K {u} → y ∈ Submodule.span K {u} →
      x * y ∈ Submodule.span K {u} := by
  rintro x y hx hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [smul_mul_assoc, mul_smul_comm, hu, smul_smul, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))

private lemma existsUnique_nonzeroIdempotent_span_eq {ι K E : Type*} [Finite ι] [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) (hperf : IsPerfect K E)
    (U : NonUnitalSubalgebra K E) (hU : Module.finrank K U.toSubmodule = 1) :
    ∃! u : E, u ∈ nonzeroIdempotents E ∧ U.toSubmodule = Submodule.span K {u} := by
  have : FiniteDimensional K E := Module.Finite.of_basis b
  have : FiniteDimensional K U.toSubmodule := Submodule.finiteDimensional_of_le le_top
  obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ one_ne_zero (by rw [← hU, hbot, finrank_bot]) : U.toSubmodule ≠ ⊥)
  have hspanV : Submodule.span K {v} = U.toSubmodule := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hvU) (by rw [finrank_span_singleton hv0, hU])
  have hvv_mem : v * v ∈ U.toSubmodule := U.mul_mem hvU hvU
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspanV ▸ hvv_mem)
  have hc0 : c ≠ 0 := fun h0 ↦
    hv0 ((mul_self_eq_zero_iff b hb hperf).mp (by subst h0; simpa using hc.symm))
  let u : E := c⁻¹ • v
  have hu0 : u ≠ 0 := smul_ne_zero (inv_ne_zero hc0) hv0
  have huu : u * u = u := by
    rw [show u = c⁻¹ • v from rfl, smul_mul_assoc, mul_smul_comm, ← hc, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  have hspanU : U.toSubmodule = Submodule.span K {u} :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (U.smul_mem c⁻¹ hvU)) (by rw [finrank_span_singleton hu0, hU])).symm
  refine ⟨u, ⟨(mem_nonzeroIdempotents_iff u).mpr ⟨hu0, huu⟩, hspanU⟩, fun w ⟨hw, hwspan⟩ ↦ ?_⟩
  obtain ⟨hw0, hww⟩ := (mem_nonzeroIdempotents_iff w).mp hw
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp
    (hspanU ▸ hwspan.symm ▸ Submodule.subset_span (Set.mem_singleton w))
  have hd : (d * d - d) • u = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, huu, smul_smul] at hww; rw [sub_smul, hww, sub_self]
  rcases mul_eq_zero.mp (by linear_combination (smul_eq_zero.mp hd).resolve_right hu0 :
      d * (d - 1) = 0) with rfl | h1
  exacts [absurd (zero_smul K u) hw0, by rw [sub_eq_zero.mp h1, one_smul]]

/-- In a finite-dimensional regular evolution algebra, one-dimensional subalgebras correspond
bijectively to nonzero idempotents. -/
noncomputable def oneDimSubalgebraEquivNonzeroIdempotent {ι K E : Type*} [Finite ι] [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) (hperf : IsPerfect K E) :
    {U : NonUnitalSubalgebra K E // Module.finrank K U.toSubmodule = 1} ≃
      nonzeroIdempotents E where
  toFun U :=
    let hex := existsUnique_nonzeroIdempotent_span_eq b hb hperf U.1 U.2
    ⟨Classical.choose hex.exists, (Classical.choose_spec hex.exists).1⟩
  invFun u := ⟨Submodule.toNonUnitalSubalgebra (Submodule.span K {u.1})
    (span_singleton_mul_closed 1 (by simpa using ((mem_nonzeroIdempotents_iff u.1).mp u.2).2)),
    finrank_span_singleton ((mem_nonzeroIdempotents_iff u.1).mp u.2).1⟩
  left_inv U := Subtype.ext (NonUnitalSubalgebra.toSubmodule_injective (Classical.choose_spec
    (existsUnique_nonzeroIdempotent_span_eq b hb hperf U.1 U.2).exists).2.symm)
  right_inv u := by
    ext; have hex := existsUnique_nonzeroIdempotent_span_eq b hb hperf
      (Submodule.toNonUnitalSubalgebra (Submodule.span K {u.1}) (span_singleton_mul_closed 1
        (by simpa using ((mem_nonzeroIdempotents_iff u.1).mp u.2).2)))
      (finrank_span_singleton ((mem_nonzeroIdempotents_iff u.1).mp u.2).1)
    exact hex.unique (Classical.choose_spec hex.exists) ⟨u.2, rfl⟩

/-- Bijection between one-dimensional subalgebras of a regular evolution algebra `OfMatrix ω`
(`ω.det ≠ 0`) and nontrivial solutions of the quadratic system `xᵢ² = ((ωᵀ)⁻¹ x)ᵢ`. -/
noncomputable def oneDimSubalgebraEquivOfMatrixSolutions {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (ω : Matrix ι ι K) (hdet : ω.det ≠ 0) :
    {U : NonUnitalSubalgebra K (OfMatrix ω) // Module.finrank K U.toSubmodule = 1} ≃
      {x : ι → K // x ≠ 0 ∧ ∀ i : ι, x i ^ 2 = (ω.transpose⁻¹).mulVec x i} :=
  let hperf : IsPerfect K (OfMatrix ω) := (isPerfect_ofMatrix_iff_det_ne_zero ω).mpr hdet
  (oneDimSubalgebraEquivNonzeroIdempotent (stdBasis ω) (isNaturalBasis_stdBasis ω) hperf).trans
    (Equiv.subtypeEquiv (ofMatrixEquiv ω).toEquiv fun u ↦
      mem_nonzeroIdempotents_ofMatrix_iff_sq ω hdet u)

/-- Every subalgebra of a finite-dimensional regular evolution algebra over a field admits a
natural basis (hence is itself an evolution algebra). -/
theorem isEvolutionAlgebra_subalgebra_of_isPerfect {ι K E : Type*} [Finite ι] [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) (hperf : IsPerfect K E)
    (U : NonUnitalSubalgebra K E) : IsEvolutionAlgebra K U := by
  classical
  have := Fintype.ofFinite ι; have : FiniteDimensional K E := Module.Finite.of_basis b
  let IsSep (S : Finset ι) : Prop := ∀ u : U, (∀ i ∈ S, b.repr u.1 i = 0) → u = 0
  have huniv : Finset.univ ∈ Finset.univ.powerset.filter IsSep := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact fun u hu ↦ Subtype.ext <| b.repr.injective <| Finsupp.ext fun i ↦ by
      simpa using hu i (Finset.mem_univ i)
  obtain ⟨P, hPmem, hPmin⟩ :=
    (Finset.univ.powerset.filter IsSep).exists_min_image Finset.card ⟨Finset.univ, huniv⟩
  have hPsep : IsSep P := (Finset.mem_filter.mp hPmem).2
  let res : U →ₗ[K] (P → K) := ⟨⟨fun u p ↦ b.repr u.1 p.1, fun _ _ ↦ funext fun _ ↦ by simp⟩,
    fun _ _ ↦ funext fun _ ↦ by simp⟩
  have hres_inj : Function.Injective res :=
    (injective_iff_map_eq_zero res).mpr fun u hu ↦ hPsep u fun i hi ↦ congrFun hu ⟨i, hi⟩
  have hres_surj : Function.Surjective res := by
    rw [← LinearMap.range_eq_top]; by_contra hne
    let R := LinearMap.range res
    have : Nontrivial ((P → K) ⧸ R) := Submodule.Quotient.nontrivial_iff.mpr hne
    have hdimQ : 0 < Module.finrank K ((P → K) ⧸ R) := Module.finrank_pos
    let bQ := Module.finBasis K ((P → K) ⧸ R)
    let φ : (P → K) →ₗ[K] K := (bQ.coord ⟨0, hdimQ⟩).comp R.mkQ
    let c : P → K := fun p ↦ φ (Pi.single p 1)
    have hφ_sum (v : P → K) : φ v = ∑ p : P, v p * c p := by
      have hv : v = ∑ p : P, v p • Pi.single p (1 : K) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      (conv_lhs => rw [hv, map_sum]); simp [c, map_smul, smul_eq_mul]
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : P, c p₀ ≠ 0 := by
      by_contra hall; push Not at hall
      obtain ⟨v, hv⟩ := R.mkQ_surjective (bQ ⟨0, hdimQ⟩)
      have h1 : φ v = 1 := by
        change bQ.coord ⟨0, hdimQ⟩ (R.mkQ v) = 1
        rw [hv, bQ.coord_apply, bQ.repr_self, Finsupp.single_eq_same]
      exact one_ne_zero (h1.symm.trans
        (by rw [hφ_sum]; exact Finset.sum_eq_zero fun p _ ↦ by rw [hall p, mul_zero]))
    have hP' : P.erase p₀.1 ∈ Finset.univ.powerset.filter IsSep := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      intro u hu
      have hsum : ∑ p : P, res u p * c p = 0 := by
        rw [← hφ_sum]; change bQ.coord ⟨0, hdimQ⟩ (R.mkQ (res u)) = 0
        rw [show R.mkQ (res u) = 0 from (Submodule.Quotient.mk_eq_zero R).mpr ⟨u, rfl⟩, map_zero]
      rw [Finset.sum_eq_single p₀ (fun p _ hpne ↦ by
        rw [show res u p = 0 from hu p.1 (Finset.mem_erase.mpr ⟨fun h ↦ hpne (Subtype.ext h),
          p.2⟩), zero_mul]) (by simp)] at hsum
      exact hPsep u fun i hi ↦ if hip : i = p₀.1
        then hip ▸ (mul_eq_zero.mp hsum).resolve_right hp₀
        else hu i (Finset.mem_erase.mpr ⟨hip, hi⟩)
    exact absurd (hPmin _ hP') (not_le_of_gt (Finset.card_erase_lt_of_mem p₀.2))
  let eRes := LinearEquiv.ofBijective res ⟨hres_inj, hres_surj⟩
  let uBasis : Module.Basis P K U := (Pi.basisFun K P).map eRes.symm
  have hu_coord (p q : P) : b.repr (uBasis p).1 q.1 = if q = p then 1 else 0 := by
    rw [show uBasis p = eRes.symm (Pi.single p (1 : K)) by simp [uBasis, Pi.basisFun_apply]]
    change eRes (eRes.symm (Pi.single p (1 : K))) q = _
    rw [eRes.apply_symm_apply, Pi.single_apply, eq_comm]
  let Φ : E →ₗ[K] E := evolutionOp b
  have hΦ_surj : Function.Surjective Φ :=
    LinearMap.range_eq_top.mp ((range_evolutionOp_eq_squareSubmodule b hb).trans hperf)
  let eΦ := LinearEquiv.ofBijective Φ ⟨LinearMap.injective_iff_surjective.mpr hΦ_surj, hΦ_surj⟩
  let hadamard (x y : E) : E := ∑ i : ι, (b.repr x i * b.repr y i) • b i
  have hΦ_had (x y : E) : Φ (hadamard x y) = x * y := by
    rw [hb.mul_eq_sum_repr]; dsimp only [hadamard, Φ]
    rw [map_sum]; simp_rw [map_smul, evolutionOp_basis]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦ ?_).symm
    rw [show b.repr x i = 0 by simpa [Finsupp.mem_support_iff] using hni, zero_mul, zero_smul]
  have hrepr_had (x y : E) (i : ι) : b.repr (hadamard x y) i = b.repr x i * b.repr y i := by
    dsimp only [hadamard]; rw [← b.coord_apply, map_sum, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [b.coord_apply, b.repr_self, hji])
      (fun hni ↦ (hni (Finset.mem_univ i)).elim)]; simp [b.coord_apply, b.repr_self]
  let W : Submodule K E := U.toSubmodule.comap Φ
  let eWU : W ≃ₗ[K] U.toSubmodule := ⟨⟨⟨fun x ↦ ⟨Φ x.1, x.2⟩,
    fun _ _ ↦ Subtype.ext (map_add Φ _ _)⟩, fun _ _ ↦ Subtype.ext (map_smul Φ _ _)⟩,
    fun y ↦ ⟨eΦ.symm y.1, by
      change eΦ (eΦ.symm y.1) ∈ U.toSubmodule; rw [eΦ.apply_symm_apply]; exact y.2⟩,
    fun _ ↦ Subtype.ext (eΦ.symm_apply_apply _), fun _ ↦ Subtype.ext (eΦ.apply_symm_apply _)⟩
  have hdimW : Module.finrank K W = Fintype.card P :=
    (eWU.finrank_eq.trans eRes.finrank_eq).trans (Module.finrank_fintype_fun_eq_card K)
  let hadW (x y : U) : W := ⟨hadamard x.1 y.1, by
    change Φ (hadamard x.1 y.1) ∈ U.toSubmodule; rw [hΦ_had]; exact U.mul_mem x.2 y.2⟩
  let hW : P → W := fun p ↦ hadW (uBasis p) (uBasis p)
  have hdiag (r q : P) : b.coord q.1 (hW r).1 = if q = r then 1 else 0 := by
    rw [b.coord_apply]; dsimp only [hW, hadW]; rw [hrepr_had, hu_coord]; split_ifs <;> simp
  have hsum_diag (g : P → K) (q : P) : b.coord q.1 (∑ r : P, g r • (hW r).1) = g q := by
    simp only [map_sum, map_smul, smul_eq_mul, hdiag]
    rw [Finset.sum_eq_single q (fun x _ hxq ↦ by simp [Ne.symm hxq]) (by simp)]; simp
  have hliW : LinearIndependent K hW := Fintype.linearIndependent_iff.mpr fun g hg q ↦ by
    have hq := congrArg (fun z : W ↦ b.coord q.1 z.1) hg
    simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, map_zero] at hq
    rwa [hsum_diag] at hq
  refine IsEvolutionAlgebra.of_basis uBasis fun p q hpq ↦ ?_
  let zW : W := hadW (uBasis p) (uBasis q)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    ((hliW.span_eq_top_of_card_eq_finrank' hdimW.symm) ▸ Submodule.mem_top :
      zW ∈ Submodule.span K (Set.range hW))
  have hc0 (r : P) : c r = 0 := by
    have hr := congrArg (fun w : W ↦ b.coord r.1 w.1) hc
    simp only [Submodule.coe_sum, SetLike.val_smul, hsum_diag] at hr
    rw [hr, b.coord_apply]; dsimp only [zW, hadW]; rw [hrepr_had, hu_coord, hu_coord]
    by_cases hrp : r = p <;> simp [hrp, hpq]
  exact Subtype.ext (by
    change (uBasis p).1 * (uBasis q).1 = 0; rw [← hΦ_had]
    simpa using congrArg (Φ ∘ Subtype.val)
      (hc ▸ Finset.sum_eq_zero fun r _ ↦ by rw [hc0 r, zero_smul] : zW = 0))

private lemma span_pair_mul_closed_iff {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] (hcomm : ∀ x y : E, x * y = y * x)
    (u v : E) :
    (∀ x y : E, x ∈ Submodule.span K {u, v} → y ∈ Submodule.span K {u, v} →
      x * y ∈ Submodule.span K {u, v}) ↔
      u * u ∈ Submodule.span K {u, v} ∧ u * v ∈ Submodule.span K {u, v} ∧
        v * v ∈ Submodule.span K {u, v} := by
  have hu : u ∈ Submodule.span K {u, v} := Submodule.subset_span (Set.mem_insert _ _)
  have hv : v ∈ Submodule.span K {u, v} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨fun h ↦ ⟨h u u hu hu, h u v hu hv, h v v hv hv⟩, fun ⟨huu, huv, hvv⟩ x y hx hy ↦ ?_⟩
  obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hy
  rw [show (a₁ • u + b₁ • v) * (a₂ • u + b₂ • v) =
      (a₁ * a₂) • (u * u) + (a₁ * b₂ + b₁ * a₂) • (u * v) + (b₁ * b₂) • (v * v) by
    simp_rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hcomm v u, add_smul]; abel]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ huu)
    (Submodule.smul_mem _ _ huv)) (Submodule.smul_mem _ _ hvv)

private lemma mem_span_basis_pair_fin3 {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin 3) K E) {i p q : Fin 3} (hip : i ≠ p) (hiq : i ≠ q) (hpq : p ≠ q)
    {c_p c_q : K} (hcpq : c_p ≠ 0 ∨ c_q ≠ 0) (w : E) :
    w ∈ Submodule.span K {b i, c_p • b p + c_q • b q} ↔ b.repr w p * c_q = b.repr w q * c_p := by
  refine ⟨fun hw ↦ ?_, fun hdet ↦ ?_⟩
  · obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hw
    have hp := congrArg (fun z ↦ b.repr z p) hrs; have hq := congrArg (fun z ↦ b.repr z q) hrs
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
      Finsupp.single_apply, hip, hiq, hpq, hpq.symm, ↓reduceIte, mul_zero, mul_one, zero_add,
      add_zero] at hp hq
    rw [← hp, ← hq]; ring
  · have hcov (k : Fin 3) : k = i ∨ k = p ∨ k = q := by omega
    by_cases hcp : c_p = 0
    · have hcq : c_q ≠ 0 := hcpq.resolve_left (not_not.mpr hcp)
      have hp0 : b.repr w p = 0 := (mul_eq_zero.mp (by simpa [hcp] using hdet)).resolve_right hcq
      refine Submodule.mem_span_pair.mpr ⟨b.repr w i, b.repr w q * c_q⁻¹, b.repr.injective ?_⟩
      ext k; simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        b.repr_self, Finsupp.single_apply]
      rcases hcov k with rfl | rfl | rfl <;>
        simp [hcp, hip, hip.symm, hiq, hiq.symm, hpq, hpq.symm, hp0, mul_assoc, inv_mul_cancel₀ hcq]
    · refine Submodule.mem_span_pair.mpr ⟨b.repr w i, b.repr w p * c_p⁻¹, b.repr.injective ?_⟩
      ext k; simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        b.repr_self, Finsupp.single_apply]
      rcases hcov k with rfl | rfl | rfl
      · simp [hip.symm, hiq.symm]
      · simp [hip, hpq.symm, mul_assoc, inv_mul_cancel₀ hcp]
      · simp only [hiq, hpq, ↓reduceIte, mul_zero, mul_one, zero_add]
        rw [show b.repr w p * c_p⁻¹ * c_q = (b.repr w p * c_q) * c_p⁻¹ by ring, hdet, mul_assoc,
          mul_inv_cancel₀ hcp, mul_one]

private lemma span_pair_isSubalgebra_iff_fin3 {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin 3) K E) (hb : IsNaturalBasis b)
    {i p q : Fin 3} (hip : i ≠ p) (hiq : i ≠ q) (hpq : p ≠ q)
    {c_p c_q : K} (hcpq : c_p ≠ 0 ∨ c_q ≠ 0) :
    (∃ W : NonUnitalSubalgebra K E,
        W.toSubmodule = Submodule.span K {b i, c_p • b p + c_q • b q}) ↔
      structureMatrix b i p * c_q = structureMatrix b i q * c_p ∧
        (c_p ^ 2 * structureMatrix b p p + c_q ^ 2 * structureMatrix b q p) * c_q =
          (c_p ^ 2 * structureMatrix b p q + c_q ^ 2 * structureMatrix b q q) * c_p := by
  let v : E := c_p • b p + c_q • b q
  have hiv : b i * v = 0 := by simp [v, mul_add, mul_smul_comm, hb i p hip, hb i q hiq]
  have hvv : v * v = c_p ^ 2 • (b p * b p) + c_q ^ 2 • (b q * b q) := by
    simp only [v, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hb p q hpq,
      hb q p hpq.symm, smul_zero, add_zero, zero_add, sq]
  have hmem := mem_span_basis_pair_fin3 b hip hiq hpq hcpq
  refine ⟨fun ⟨W, hW⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨Submodule.toNonUnitalSubalgebra _
      ((span_pair_mul_closed_iff hb.comm (b i) v).mpr ⟨(hmem (b i * b i)).mpr h1,
        by rw [hiv]; exact Submodule.zero_mem _,
        (hmem (v * v)).mpr (by simpa [hvv, structureMatrix_apply] using h2)⟩), rfl⟩⟩
  have hcl := (span_pair_mul_closed_iff hb.comm (b i) v).mp fun x y hx hy ↦
    by rw [← hW] at hx hy ⊢; exact W.mul_mem hx hy
  exact ⟨by simpa [← structureMatrix_apply] using (hmem (b i * b i)).mp hcl.1,
    by simpa [hvv, structureMatrix_apply] using (hmem (v * v)).mp hcl.2.2⟩

/-- **Three-dimensional 2D-subalgebra criterion**: over an algebraically closed field `K`, in a
3-dimensional evolution algebra with natural basis `b : Module.Basis (Fin 3) K E`, there exists
a nonzero `v ∈ span {b p, b q}` such that `span {b i, v}` (`i, p, q` pairwise distinct) is a
subalgebra if and only if `aᵢₚ² aᵢ_q aₚₚ + aᵢ_q³ a_qp = aᵢₚ³ aₚ_q + aᵢₚ aᵢ_q² a_qq`. -/
theorem exists_twoDimSubalgebra_span_basis_iff_of_isAlgClosed {K E : Type*} [Field K]
    [IsAlgClosed K] [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E]
    [SMulCommClass K E E] (b : Module.Basis (Fin 3) K E) (hb : IsNaturalBasis b)
    {i p q : Fin 3} (hip : i ≠ p) (hiq : i ≠ q) (hpq : p ≠ q) :
    (∃ v ∈ Submodule.span K {b p, b q}, v ≠ 0 ∧
        ∃ W : NonUnitalSubalgebra K E, W.toSubmodule = Submodule.span K {b i, v}) ↔
      structureMatrix b i p ^ 2 * structureMatrix b i q * structureMatrix b p p +
          structureMatrix b i q ^ 3 * structureMatrix b q p =
        structureMatrix b i p ^ 3 * structureMatrix b p q +
          structureMatrix b i p * structureMatrix b i q ^ 2 * structureMatrix b q q := by
  let a := structureMatrix b
  refine ⟨fun ⟨v, hv_mem, hv0, W, hW⟩ ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨c_p, c_q, rfl⟩ := Submodule.mem_span_pair.mp hv_mem
    have hcpq : c_p ≠ 0 ∨ c_q ≠ 0 := not_and_or.mp fun ⟨h0, h1⟩ ↦ hv0 (by simp [h0, h1])
    obtain ⟨h1, h2⟩ := (span_pair_isSubalgebra_iff_fin3 b hb hip hiq hpq hcpq).mp ⟨W, hW⟩
    change a i p * c_q = a i q * c_p at h1
    change (c_p ^ 2 * a p p + c_q ^ 2 * a q p) * c_q =
      (c_p ^ 2 * a p q + c_q ^ 2 * a q q) * c_p at h2
    change a i p ^ 2 * a i q * a p p + a i q ^ 3 * a q p =
      a i p ^ 3 * a p q + a i p * a i q ^ 2 * a q q
    by_cases hcp : c_p = 0
    · have hcq : c_q ≠ 0 := hcpq.resolve_left (not_not.mpr hcp)
      have haip : a i p = 0 := (mul_eq_zero.mp (by simpa [hcp] using h1)).resolve_right hcq
      have haqp : a q p = 0 := (mul_eq_zero.mp (by
        linear_combination (by simpa [hcp] using h2 : c_q ^ 2 * a q p * c_q = 0) :
          c_q ^ 3 * a q p = 0)).resolve_left (pow_ne_zero 3 hcq)
      rw [haip, haqp]; ring
    · refine mul_right_cancel₀ (pow_ne_zero 3 hcp) <| calc
        (a i p ^ 2 * a i q * a p p + a i q ^ 3 * a q p) * c_p ^ 3
          = a i p ^ 2 * c_p ^ 2 * a p p * (a i q * c_p) + a q p * (a i q * c_p) ^ 3 := by ring
        _ = a i p ^ 3 * ((c_p ^ 2 * a p p + c_q ^ 2 * a q p) * c_q) := by rw [← h1]; ring
        _ = a i p ^ 3 * ((c_p ^ 2 * a p q + c_q ^ 2 * a q q) * c_p) := by rw [h2]
        _ = (a i p ^ 3 * a p q + a i p * a i q ^ 2 * a q q) * c_p ^ 3 := by
            have ha := congrArg (· ^ 2) h1; linear_combination a i p * a q q * c_p * ha
  · by_cases hai : a i p ≠ 0 ∨ a i q ≠ 0
    · refine ⟨a i p • b p + a i q • b q, Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩, fun hv0 ↦ ?_,
          (span_pair_isSubalgebra_iff_fin3 b hb hip hiq hpq hai).mpr
            ⟨by ring, by linear_combination heq⟩⟩
      rcases hai with hp0 | hq0
      · exact hp0 (by simpa [b.repr_self, hpq] using congrArg (fun z ↦ b.repr z p) hv0)
      · exact hq0 (by simpa [b.repr_self, hpq.symm] using congrArg (fun z ↦ b.repr z q) hv0)
    · rcases not_or.mp hai with ⟨haip, haiq⟩; rw [not_ne_iff] at haip haiq
      by_cases hapq : a p q = 0
      · obtain ⟨W, hW⟩ := (span_pair_isSubalgebra_iff_fin3 b hb hip hiq hpq (c_p := 1) (c_q := 0)
            (Or.inl one_ne_zero)).mpr ⟨by rw [show structureMatrix b i q = 0 from haiq]; ring,
              by rw [show structureMatrix b p q = 0 from hapq]; ring⟩
        exact ⟨b p, Submodule.subset_span (Set.mem_insert _ _), b.ne_zero p, W, by simpa using hW⟩
      · let P : Polynomial K := Polynomial.C (a p q) * Polynomial.X ^ 3 - Polynomial.C (a p p) *
          Polynomial.X ^ 2 + Polynomial.C (a q q) * Polynomial.X - Polynomial.C (a q p)
        have hPdeg : P.degree ≠ 0 := fun h0 ↦ hapq
          ((by simp [P] : P.coeff 3 = a p q) ▸ Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [Polynomial.natDegree_eq_of_degree_eq_some h0]; decide))
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hPdeg
        refine ⟨r • b p + (1 : K) • b q, Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩, fun hv0 ↦ ?_,
          (span_pair_isSubalgebra_iff_fin3 b hb hip hiq hpq (Or.inr one_ne_zero)).mpr
            ⟨by rw [show structureMatrix b i p = 0 from haip,
                  show structureMatrix b i q = 0 from haiq]; ring,
             by linear_combination -(by simpa [P, Polynomial.IsRoot.def] using hr :
                  a p q * r ^ 3 - a p p * r ^ 2 + a q q * r - a q p = 0)⟩⟩
        have h := congrArg (fun z ↦ b.repr z q) hv0; simp [b.repr_self, hpq.symm] at h

end RegularSubalgebras

/-! ### 2. Supersolvability and triangular structure matrices -/

section SupersolvableTriangular

private lemma finrank_span_lt_prefix {n : ℕ} {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] (b : Module.Basis (Fin n) K E) (k : Fin (n + 1)) :
    Module.finrank K (Submodule.span K (b '' {j : Fin n | j.val < k.val})) = k.val := by
  let ιₖ := {j : Fin n // j.val < k.val}
  have he : ιₖ ≃ Fin k.val := ⟨fun j ↦ ⟨j.1.val, j.2⟩, fun m ↦ ⟨⟨m.val, by omega⟩, m.isLt⟩,
    fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  rw [show b '' {j : Fin n | j.val < k.val} = Set.range (⇑b ∘ fun j : ιₖ ↦ j.1) from
      by ext x; simp [ιₖ],
    Module.finrank_eq_card_basis (Module.Basis.span
      (b.linearIndependent.comp (fun j : ιₖ ↦ j.1) Subtype.val_injective)),
    Fintype.card_congr he, Fintype.card_fin]

private lemma isSupersolvable_of_lowerTriangular {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin (Module.finrank K E)) K E)
    (hb : IsNaturalBasis b) (hlt : ∀ i j, i < j → structureMatrix b i j = 0) :
    IsSupersolvable K E := by
  have hfin : Module.Finite K E := Module.Finite.of_basis b
  let n := Module.finrank K E
  let Isub (k : Fin (n + 1)) : Submodule K E := Submodule.span K (b '' {j : Fin n | j.val < k.val})
  have hideal : ∀ k : Fin (n + 1), IsTwoSidedIdealSubmodule K (Isub k) := fun k ↦ by
    rw [hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule]
    intro x hx y; rw [mem_span_image_iff_support_subset] at hx ⊢; rw [hb.mul_eq_sum_support]
    intro l hl; rw [Finset.mem_coe, mem_support_iff] at hl; by_contra hni
    exact hl ((b.coord_apply l _).symm.trans <| (map_sum (b.coord l) _ _).trans <|
      Finset.sum_eq_zero fun i hi ↦ by
        rw [map_smul, b.coord_apply, ← structureMatrix_apply,
          hlt i l (lt_of_not_ge fun hle ↦ hni (Nat.lt_of_le_of_lt hle (hx hi))), smul_zero])
  let f : Fin (n + 1) → NonUnitalSubalgebra K E := fun k ↦
    Submodule.toNonUnitalSubalgebra (Isub k) fun x y hx hy ↦ (hideal k).2 x hx y
  refine (isSupersolvable_iff K E).mpr ⟨hfin, f, fun k₁ k₂ hk ↦ lt_of_le_of_ne
    (Submodule.span_mono fun _ ⟨j, hj, hjb⟩ ↦ ⟨j, lt_trans hj (Fin.lt_def.mp hk), hjb⟩)
    fun heq ↦ Nat.lt_irrefl _ (((mem_span_image_iff_support_subset b _ _).mp
      (by rw [heq]; exact Submodule.subset_span ⟨⟨k₁.val, by omega⟩, hk, rfl⟩ :
        b ⟨k₁.val, by omega⟩ ∈ (f k₁).toSubmodule))
      (a := ⟨k₁.val, by omega⟩) (by simp [support_basis])),
    fun k ↦ finrank_span_lt_prefix b k, hideal⟩

/-- **Supersolvability characterization in the regular setting**: a finite-dimensional regular
evolution algebra over any field is supersolvable if and only if it admits a natural basis whose
structure matrix is lower triangular with `1`s on the diagonal. -/
theorem isSupersolvable_iff_exists_lowerTriangular_ones {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hevo : IsEvolutionAlgebra K E) (hperf : IsPerfect K E) :
    IsSupersolvable K E ↔
      ∃ b : Module.Basis (Fin (Module.finrank K E)) K E,
        IsNaturalBasis b ∧ (∀ i j, i < j → structureMatrix b i j = 0) ∧
          (∀ i, structureMatrix b i i = 1) := by
  refine ⟨fun hsup ↦ ?_, fun ⟨b, hb, hlt, _⟩ ↦ isSupersolvable_of_lowerTriangular b hb hlt⟩
  classical
  obtain ⟨f, hmono, hdim, hideal⟩ := ((isSupersolvable_iff K E).mp hsup).2
  obtain ⟨s, b₀, hb₀⟩ := hevo
  have : Finite s := Module.Finite.finite_basis b₀; let _ : Fintype s := Fintype.ofFinite s
  let n := Module.finrank K E
  choose S hS_eq using fun k : Fin (n + 1) ↦
    (existsUnique_finset_eq_span_of_isTwoSidedIdealSubmodule b₀ hb₀ hperf (hideal k)).exists
  have hS_card (k : Fin (n + 1)) : (S k).card = k.val := by
    have hfr := Module.finrank_eq_card_basis
      (Module.Basis.span (b₀.linearIndependent.comp (fun j : S k ↦ j.1) Subtype.val_injective))
    rw [show Set.range (⇑b₀ ∘ fun j : S k ↦ j.1) = b₀ '' (S k : Set s) from by ext x; simp,
      ← hS_eq k, hdim k, Fintype.card_coe] at hfr; exact hfr.symm
  have hS_mono : ∀ {k₁ k₂ : Fin (n + 1)}, k₁ ≤ k₂ → S k₁ ⊆ S k₂ := @fun k₁ k₂ hle x hx ↦ by
    have hmem : b₀ x ∈ (f k₂).toSubmodule := hmono.monotone hle
      (show b₀ x ∈ (f k₁).toSubmodule from hS_eq k₁ ▸ Submodule.subset_span ⟨x, hx, rfl⟩)
    rw [hS_eq k₂, mem_span_coe_finset_iff_support_subset] at hmem
    exact hmem (by simp [support_basis])
  have hdiff_ne (i : Fin n) : (S i.succ \ S i.castSucc).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (hS_mono (Fin.castSucc_le_succ i)),
      hS_card i.succ, hS_card i.castSucc]; simp
  let g : Fin n → s := fun i ↦ (hdiff_ne i).choose
  have hg_mem (i : Fin n) : g i ∈ S i.succ := (Finset.mem_sdiff.mp (hdiff_ne i).choose_spec).1
  have hg_nmem (i : Fin n) : g i ∉ S i.castSucc := (Finset.mem_sdiff.mp (hdiff_ne i).choose_spec).2
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · exact hg_nmem j (hij ▸ hS_mono (Fin.succ_le_castSucc_iff.mpr h) (hg_mem i))
    · exact hg_nmem i (hij.symm ▸ hS_mono (Fin.succ_le_castSucc_iff.mpr h) (hg_mem j))
  let e : Fin n ≃ s := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by rw [Fintype.card_fin, (Module.finrank_eq_card_basis b₀).symm]⟩)
  let b₁ : Module.Basis (Fin n) K E := b₀.reindex e.symm
  have hb₁ : IsNaturalBasis b₁ := fun i j hij ↦ by
    simp only [b₁, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hb₀ (e i) (e j) (e.injective.ne hij)
  have hf_eq (k : Fin (n + 1)) :
      (f k).toSubmodule = Submodule.span K (b₁ '' {j : Fin n | j.val < k.val}) := by
    refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
      (by rw [finrank_span_lt_prefix b₁ k, hdim k])).symm
    rintro _ ⟨j, hj, rfl⟩
    refine hmono.monotone hj (by
      change b₁ j ∈ (f j.succ).toSubmodule
      rw [show b₁ j = b₀ (g j) from by simp [b₁, e], hS_eq j.succ]
      exact Submodule.subset_span ⟨g j, hg_mem j, rfl⟩)
  have hlt₁ (i j : Fin n) (hij : i < j) : structureMatrix b₁ i j = 0 := by
    have hsq := (hideal i.succ).2 (b₁ i)
      (hf_eq i.succ ▸ Submodule.subset_span ⟨i, Nat.lt_succ_self i.val, rfl⟩) (b₁ i)
    by_contra hne; exact Nat.not_lt_of_ge (Nat.succ_le_of_lt hij)
      ((mem_span_image_iff_support_subset b₁ _ _).mp (hf_eq i.succ ▸ hsq)
        (Finset.mem_coe.mpr (mem_support_iff.mpr hne)))
  have hdiag_ne : ∀ i : Fin n, structureMatrix b₁ i i ≠ 0 :=
    (show (structureMatrix b₁).IsLowerTriangular from fun i j h ↦ hlt₁ i j h).det_ne_zero_iff.mp
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
        ((isPerfect_iff_isUnit_structureMatrix b₁ hb₁).mp hperf)))
  refine ⟨b₁.unitsSMul fun i ↦ (Units.mk0 (structureMatrix b₁ i i) (hdiag_ne i))⁻¹,
    fun i j hij ↦ by
      simp [Module.Basis.unitsSMul_apply, smul_mul_assoc, mul_smul_comm, hb₁ i j hij],
    fun i j hij ↦ by
      simp only [structureMatrix_apply, Module.Basis.unitsSMul_apply, Module.Basis.repr_unitsSMul,
        Units.smul_def, smul_mul_assoc, mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [show (b₁.repr (b₁ i * b₁ i)) j = 0 from hlt₁ i j hij, mul_zero, mul_zero, mul_zero],
    fun i ↦ by
      simp only [structureMatrix_apply, Module.Basis.unitsSMul_apply, Module.Basis.repr_unitsSMul,
        Units.smul_def, smul_mul_assoc, mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul,
        Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [← structureMatrix_apply, inv_inv, ← mul_assoc _ (structureMatrix b₁ i i),
        inv_mul_cancel₀ (hdiag_ne i), one_mul, inv_mul_cancel₀ (hdiag_ne i)]⟩

private lemma isSupersolvable_ofMatrix_of_lowerTriangular {n : ℕ} {K : Type*} [Field K]
    (ω : Matrix (Fin n) (Fin n) K) (hω : ∀ i j : Fin n, i < j → ω i j = 0) :
    IsSupersolvable K (OfMatrix ω) := by
  have : FiniteDimensional K (OfMatrix ω) := Module.Finite.of_basis (stdBasis ω)
  let e : Fin (Module.finrank K (OfMatrix ω)) ≃ Fin n :=
    finCongr (by rw [finrank_ofMatrix, Fintype.card_fin])
  let b := (stdBasis ω).reindex e.symm
  refine isSupersolvable_of_lowerTriangular b (fun i j hij ↦ by
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact isNaturalBasis_stdBasis _ _ _ (e.injective.ne hij)) fun i j hij ↦ by
    simp only [b, structureMatrix_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      Module.Basis.repr_reindex_apply]
    change structureMatrix (stdBasis ω) (e i) (e j) = 0; rw [structureMatrix_stdBasis]
    exact hω (e i) (e j) hij

/-- For every `n : ℕ`, the diagonal evolution algebra `OfMatrix (diagMatrix (Fin n) K)` is
supersolvable. -/
theorem isSupersolvable_ofMatrix_diagMatrix (n : ℕ) (K : Type*) [Field K] :
    IsSupersolvable K (OfMatrix (diagMatrix (Fin n) K)) :=
  isSupersolvable_ofMatrix_of_lowerTriangular _ fun i j hij ↦ by simp [diagMatrix_apply, hij.ne]

/-- For `1 ≤ n`, `OfMatrix (diagMatrix (Fin n) K)` is not solvable (hence supersolvability does
not imply solvability for evolution algebras). -/
theorem not_isSolvable_ofMatrix_diagMatrix {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] :
    ¬ IsSolvable K (OfMatrix (diagMatrix (Fin n) K)) := by
  refine not_isSolvable_of_isNonzeroIdempotent ⟨(stdBasis _).ne_zero ⟨0, hn⟩, funext fun j ↦ ?_⟩
  rw [stdBasis_mul_self, diagMatrix_apply, stdBasis_apply]
  by_cases hj : j = ⟨0, hn⟩ <;> simp [hj, eq_comm]

/-- `RegSupersolvableAlg K lam mu rho` has `K`-dimension `3`. -/
theorem finrank_regSupersolvableAlg (K : Type*) [Field K] (lam mu rho : K) :
    Module.finrank K (RegSupersolvableAlg K lam mu rho) = 3 := by
  rw [finrank_ofMatrix, Fintype.card_fin]

/-- `RegSupersolvableAlg K lam mu rho` is an evolution algebra. -/
theorem isEvolutionAlgebra_regSupersolvableAlg (K : Type*) [Field K] (lam mu rho : K) :
    IsEvolutionAlgebra K (RegSupersolvableAlg K lam mu rho) := isEvolutionAlgebra_ofMatrix _

/-- `RegSupersolvableAlg K lam mu rho` is regular (perfect). -/
theorem isPerfect_regSupersolvableAlg (K : Type*) [Field K] (lam mu rho : K) :
    IsPerfect K (RegSupersolvableAlg K lam mu rho) := by
  rw [isPerfect_ofMatrix_iff_det_ne_zero, Matrix.det_fin_three]; simp [regSupersolvableMatrix_apply]

/-- `RegSupersolvableAlg K lam mu rho` is supersolvable. -/
theorem isSupersolvable_regSupersolvableAlg (K : Type*) [Field K] (lam mu rho : K) :
    IsSupersolvable K (RegSupersolvableAlg K lam mu rho) :=
  isSupersolvable_ofMatrix_of_lowerTriangular (regSupersolvableMatrix K lam mu rho)
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [regSupersolvableMatrix_apply]

/-- **Modularity vs. quasi-ideals for supersolvable algebras**: every finite-dimensional
supersolvable algebra admits a complete flag of subalgebras, so its subalgebra lattice is modular
if and only if every subalgebra is a quasi-ideal. -/
theorem isModularLattice_iff_forall_isQuasiIdeal_of_isSupersolvable {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hsup : IsSupersolvable K E) :
    IsModularLattice (NonUnitalSubalgebra K E) ↔
      ∀ U : NonUnitalSubalgebra K E, IsQuasiIdeal K E U :=
  isModularLattice_iff_forall_isQuasiIdeal_of_hasCompleteSubalgebraFlag
    hsup.hasCompleteSubalgebraFlag

end SupersolvableTriangular

/-! ### 3. Quadratic system and necessary conditions for modularity -/

section NecessaryConditions

private lemma regAlg_ext {K : Type*} [Zero K] [One K] {lam mu rho : K}
    {u v : RegSupersolvableAlg K lam mu rho} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by funext j; fin_cases j <;> first | exact h0 | exact h1 | exact h2

/-- Coordinate characterization of idempotents in `RegSupersolvableAlg K lam mu rho`:
`x² = x - λy + (λρ - μ)z`, `y² = y - ρz`, `z² = z`. -/
theorem mem_idempotents_regSupersolvableAlg_iff {K : Type*} [Field K] (lam mu rho : K)
    (u : RegSupersolvableAlg K lam mu rho) :
    u ∈ idempotents (RegSupersolvableAlg K lam mu rho) ↔
      u 0 ^ 2 = u 0 - lam * u 1 + (lam * rho - mu) * u 2 ∧
        u 1 ^ 2 = u 1 - rho * u 2 ∧ u 2 ^ 2 = u 2 := by
  rw [mem_idempotents_iff]; refine ⟨fun hu ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ regAlg_ext
      (by rw [regSupersolvableAlg_mul_zero]; linear_combination h0 + lam * h1 + mu * h2)
      (by rw [regSupersolvableAlg_mul_one]; linear_combination h1 + rho * h2)
      (by rw [regSupersolvableAlg_mul_two]; linear_combination h2)⟩
  have h0 := congrFun hu 0; rw [regSupersolvableAlg_mul_zero] at h0
  have h1 := congrFun hu 1; rw [regSupersolvableAlg_mul_one] at h1
  have h2 := congrFun hu 2; rw [regSupersolvableAlg_mul_two] at h2
  exact ⟨by linear_combination h0 - lam * h1 + (lam * rho - mu) * h2,
    by linear_combination h1 - rho * h2, by linear_combination h2⟩

private lemma span_subalg_of_idempotent {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] {u : E} (hu0 : u ≠ 0)
    (huu : u * u = u) :
    ∃ U : NonUnitalSubalgebra K E,
      U.toSubmodule = Submodule.span K {u} ∧ Module.finrank K U.toSubmodule = 1 :=
  ⟨Submodule.toNonUnitalSubalgebra (Submodule.span K {u})
      (span_singleton_mul_closed 1 (by simp [huu])), rfl, finrank_span_singleton hu0⟩

private lemma finrank_span_pair_of_li {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {u v : E} (hli : LinearIndependent K ![u, v]) :
    Module.finrank K (Submodule.span K {u, v}) = 2 := by
  have hrange : Set.range ![u, v] = {u, v} := by ext x; simp [or_comm]
  rw [← hrange, Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin]

private lemma li_pair_of_det_ne_zero {ι K : Type*} [Finite ι] [Field K]
    {ω : Matrix ι ι K} (u v : OfMatrix ω) (p q : ι) (hdet : u p * v q - u q * v p ≠ 0) :
    LinearIndependent K ![u, v] := by
  have := Fintype.ofFinite ι; rw [Fintype.linearIndependent_iff]; intro g hg i
  have hAt (k : ι) : g 0 * u k + g 1 * v k = 0 := by
    simpa [Fin.sum_univ_two, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply] using
      congrFun hg k
  fin_cases i
  · exact (mul_eq_zero.mp (by linear_combination v q * hAt p - v p * hAt q :
      (u p * v q - u q * v p) * g 0 = 0)).resolve_left hdet
  · exact (mul_eq_zero.mp (by linear_combination u p * hAt q - u q * hAt p :
      (u p * v q - u q * v p) * g 1 = 0)).resolve_left hdet

private lemma toSubmodule_sup_eq_of_lt_lt_top {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] [FiniteDimensional K E]
    (hdim : Module.finrank K E = 3) (hmod : IsModularLattice (NonUnitalSubalgebra K E))
    {U V M : NonUnitalSubalgebra K E} (hU : Module.finrank K U.toSubmodule = 1)
    (hV : Module.finrank K V.toSubmodule = 1) (hUV : U ≠ V) (hUM : U < M) (hMT : M < ⊤) :
    (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule := by
  have hbot_sub : (⊥ : NonUnitalSubalgebra K E).toSubmodule = ⊥ := by
    ext x; exact NonUnitalAlgebra.mem_bot
  have hcovV : (⊥ : NonUnitalSubalgebra K E) ⋖ V :=
    ⟨lt_of_le_of_ne bot_le fun h ↦ zero_ne_one (by rw [← h, hbot_sub, finrank_bot] at hV; exact hV),
      fun X hbotX hXV ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hV ▸
          Submodule.finrank_mono (show X.toSubmodule ≤ V.toSubmodule from hXV.le)) with h0 | h1
        · exact absurd (NonUnitalSubalgebra.toSubmodule_injective
            ((Submodule.finrank_eq_zero.mp h0).trans hbot_sub.symm)) hbotX.ne'
        · exact hXV.ne (NonUnitalSubalgebra.toSubmodule_injective
            (Submodule.eq_of_le_of_finrank_eq hXV.le (h1.trans hV.symm)))⟩
  have hinf : U ⊓ V = ⊥ := by
    by_contra hne
    let hle1 : (U ⊓ V).toSubmodule ≤ U.toSubmodule := fun _ hx ↦ (inf_le_left : U ⊓ V ≤ U) hx
    let hle2 : (U ⊓ V).toSubmodule ≤ V.toSubmodule := fun _ hx ↦ (inf_le_right : U ⊓ V ≤ V) hx
    have := Submodule.one_le_finrank_iff.mpr fun h0 ↦
      hne (NonUnitalSubalgebra.toSubmodule_injective (h0.trans hbot_sub.symm))
    have := (Submodule.finrank_mono hle1).trans_eq hU
    have hfin : Module.finrank K (U ⊓ V).toSubmodule = 1 := by omega
    exact hUV ((NonUnitalSubalgebra.toSubmodule_injective
        (Submodule.eq_of_le_of_finrank_eq hle1 (hfin.trans hU.symm))).symm.trans
      (NonUnitalSubalgebra.toSubmodule_injective
        (Submodule.eq_of_le_of_finrank_eq hle2 (hfin.trans hV.symm))))
  have hsup_lt : Module.finrank K (U ⊔ V).toSubmodule < 3 := by
    simpa [hdim] using Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (le_top : (U ⊔ V).toSubmodule ≤ ⊤) fun htop ↦ (NonUnitalSubalgebra.toSubmodule_injective
        (htop.trans NonUnitalAlgebra.top_toSubmodule.symm) ▸
        covBy_sup_of_inf_covBy_right (hinf ▸ hcovV)).2 hUM hMT)
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule V.toSubmodule
  rw [show U.toSubmodule ⊓ V.toSubmodule = ⊥ from by
    change (U ⊓ V).toSubmodule = ⊥; rw [hinf, hbot_sub], finrank_bot, add_zero, hU, hV] at hgr
  have hle_sup : U.toSubmodule ⊔ V.toSubmodule ≤ (U ⊔ V).toSubmodule :=
    sup_le (fun _ hx ↦ (le_sup_left : U ≤ U ⊔ V) hx) (fun _ hx ↦ (le_sup_right : V ≤ U ⊔ V) hx)
  have := Submodule.finrank_mono hle_sup
  exact (Submodule.eq_of_le_of_finrank_eq hle_sup (by omega)).symm

private lemma regSubalg_pair01_lt_ideal01 {K : Type*} [Field K] (lam mu rho γ : K)
    (hγ : γ ^ 2 - γ + lam = 0) :
    let b := stdBasis (regSupersolvableMatrix K lam mu rho)
    ∃ V M : NonUnitalSubalgebra K (RegSupersolvableAlg K lam mu rho),
      V.toSubmodule = Submodule.span K {γ • b 0 + b 1} ∧ Module.finrank K V.toSubmodule = 1 ∧
      M.toSubmodule = Submodule.span K {b 0, b 1} ∧ V < M ∧ M < ⊤ := by
  let b := stdBasis (regSupersolvableMatrix K lam mu rho)
  have hb := isNaturalBasis_stdBasis (regSupersolvableMatrix K lam mu rho)
  have : FiniteDimensional K (RegSupersolvableAlg K lam mu rho) := Module.Finite.of_basis b
  let M : NonUnitalSubalgebra K (RegSupersolvableAlg K lam mu rho) :=
    Submodule.toNonUnitalSubalgebra (Submodule.span K {b 0, b 1})
      ((span_pair_mul_closed_iff hb.comm (b 0) (b 1)).mpr
        ⟨Submodule.mem_span_pair.mpr ⟨1, 0, by funext j; fin_cases j <;> simp [b]⟩,
         by rw [hb 0 1 (by decide)]; exact Submodule.zero_mem _,
         Submodule.mem_span_pair.mpr ⟨lam, 1, by
           funext j; fin_cases j <;> simp [b, ofMatrix_add_apply, ofMatrix_smul_apply]⟩⟩)
  have hMT : M < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    obtain ⟨_, _, hrs⟩ := Submodule.mem_span_pair.mp (show b 2 ∈ M.toSubmodule from by
      rw [htop, NonUnitalAlgebra.top_toSubmodule]; exact Submodule.mem_top)
    simpa [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] using congrFun hrs 2
  let v := γ • b 0 + b 1
  obtain ⟨V, hV, hVdim⟩ := span_subalg_of_idempotent (K := K) (u := v)
    (fun h0 ↦ by simpa [v, b, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply,
      stdBasis_apply] using congrFun h0 1)
    ((mem_idempotents_regSupersolvableAlg_iff lam mu rho v).mpr <| by
      simp [v, b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]; linear_combination hγ)
  refine ⟨V, M, hV, hVdim, rfl, lt_of_le_of_ne (show V.toSubmodule ≤ M.toSubmodule from by
      rw [hV, Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_span_pair.mpr ⟨γ, 1, by simp [v]⟩) fun heq ↦ by
    have h0 := congrArg (fun A : NonUnitalSubalgebra K _ ↦ Module.finrank K A.toSubmodule) heq
    have hMdim : Module.finrank K M.toSubmodule = 2 :=
      finrank_span_pair_of_li (li_pair_of_det_ne_zero (b 0) (b 1) 0 1 (by simp [b, stdBasis_apply]))
    rw [hVdim, hMdim] at h0; omega, hMT⟩

private lemma four_ne_zero (K : Type*) [Field K] [NeZero (2 : K)] : (4 : K) ≠ 0 :=
  (show (4 : K) = 2 * 2 by ring) ▸ mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)

private lemma quad_root_of_sq {K : Type*} [Field K] {c d : K} (h2 : (2 : K) ≠ 0)
    (hd : 1 - 4 * c = d * d) : ((1 + d) / 2) ^ 2 - (1 + d) / 2 + c = 0 := by
  have h4 : (4 : K) ≠ 0 := (show (4 : K) = 2 * 2 by ring) ▸ mul_ne_zero h2 h2
  refine mul_left_cancel₀ h4 ?_; rw [mul_zero]
  linear_combination -hd + (2 * ((1 + d) / 2) + d - 1) * (mul_div_cancel₀ (1 + d) h2)

private lemma exists_nonzero_quad_root {K : Type*} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (c : K) : ∃ r : K, r ≠ 0 ∧ r ^ 2 - r + c = 0 := by
  by_cases hc : c = 0; · exact ⟨1, one_ne_zero, by simp [hc]⟩
  obtain ⟨d, hd⟩ := IsAlgClosed.isSquare (1 - 4 * c)
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  refine ⟨(1 + d) / 2, fun h0 ↦ hc ?_, quad_root_of_sq h2 hd⟩
  have h1d : 1 + d = 0 := by rw [← mul_div_cancel₀ (1 + d) h2, h0, mul_zero]
  exact (mul_eq_zero.mp (by linear_combination -hd - (d - 1) * h1d :
    4 * c = 0)).resolve_left (four_ne_zero K)

private lemma regSupersolvable_pair01_triple_join {K : Type*} [Field K] {lam mu rho : K}
    (hmod : IsModularLattice (NonUnitalSubalgebra K (RegSupersolvableAlg K lam mu rho)))
    {γ : K} (hγ : γ ^ 2 - γ + lam = 0)
    {α β : K} (hα : α ^ 2 = α - lam * β + (lam * rho - mu)) (hβ : β ^ 2 = β - rho) :
    let b := stdBasis (regSupersolvableMatrix K lam mu rho)
    ∃ V U : NonUnitalSubalgebra K (RegSupersolvableAlg K lam mu rho),
      V.toSubmodule = Submodule.span K {γ • b 0 + b 1} ∧
      U.toSubmodule = Submodule.span K {α • b 0 + β • b 1 + b 2} ∧
      (V ⊔ U).toSubmodule = V.toSubmodule ⊔ U.toSubmodule := by
  let b := stdBasis (regSupersolvableMatrix K lam mu rho)
  have : FiniteDimensional K (RegSupersolvableAlg K lam mu rho) := Module.Finite.of_basis b
  let u : RegSupersolvableAlg K lam mu rho := α • b 0 + β • b 1 + b 2
  obtain ⟨V, _, hV, hVdim, _, hVM, hMT⟩ := regSubalg_pair01_lt_ideal01 lam mu rho γ hγ
  obtain ⟨U, hU, hUdim⟩ := span_subalg_of_idempotent (K := K) (u := u)
    (fun h0 ↦ by simpa [u, b, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply,
      stdBasis_apply] using congrFun h0 2)
    ((mem_idempotents_regSupersolvableAlg_iff lam mu rho u).mpr <| by
      have hu0 : u 0 = α := by
        simp [u, b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
      have hu1 : u 1 = β := by
        simp [u, b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
      have hu2 : u 2 = 1 := by
        simp [u, b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
      rw [hu0, hu1, hu2]
      exact ⟨by linear_combination hα, by linear_combination hβ, by ring⟩)
  exact ⟨V, U, hV, hU, toSubmodule_sup_eq_of_lt_lt_top (finrank_regSupersolvableAlg K lam mu rho)
    hmod hVdim hUdim (fun heq ↦ by
      obtain ⟨_, hc⟩ := Submodule.mem_span_singleton.mp (hV ▸ heq ▸ hU ▸ Submodule.subset_span rfl)
      simpa [u, b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] using congrFun hc 2)
    hVM hMT⟩

private lemma regSupersolvable_pair01_mul_triple_relation {K : Type*} [Field K] {lam mu rho : K}
    (hmod : IsModularLattice (NonUnitalSubalgebra K (RegSupersolvableAlg K lam mu rho)))
    {γ : K} (hγ : γ ^ 2 - γ + lam = 0)
    {α β : K} (hα : α ^ 2 = α - lam * β + (lam * rho - mu)) (hβ : β ^ 2 = β - rho) :
    γ * α + lam * β = β * γ := by
  let b := stdBasis (regSupersolvableMatrix K lam mu rho)
  let v := γ • b 0 + b 1; let u := α • b 0 + β • b 1 + b 2
  obtain ⟨V, U, hV, hU, hsup⟩ := regSupersolvable_pair01_triple_join hmod hγ hα hβ
  have hmul : v * u ∈ V.toSubmodule ⊔ U.toSubmodule := hsup ▸ (V ⊔ U).mul_mem
    ((le_sup_left : V ≤ V ⊔ U) (show v ∈ V.toSubmodule from hV ▸ Submodule.subset_span rfl))
    ((le_sup_right : U ≤ V ⊔ U) (show u ∈ U.toSubmodule from hU ▸ Submodule.subset_span rfl))
  rw [hV, hU, Submodule.mem_sup] at hmul; rcases hmul with ⟨_, hx, _, hy, hxy⟩
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hc2 : c₂ = 0 := by
    simpa [v, u, b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] using
      (congrFun hxy 2).trans (regSupersolvableAlg_mul_two _ _ _ v u)
  have hc1 : c₁ = β := by
    simpa [v, u, b, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply,
      stdBasis_apply, hc2] using (congrFun hxy 1).trans (regSupersolvableAlg_mul_one _ _ _ v u)
  simpa [v, u, b, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply,
    stdBasis_apply, hc2, hc1] using
    ((congrFun hxy 0).trans (regSupersolvableAlg_mul_zero _ _ _ v u)).symm

private lemma cond_mod_gamma_eq {K : Type*} [Field K] {lam mu rho : K}
    (hmod : IsModularLattice (NonUnitalSubalgebra K (RegSupersolvableAlg K lam mu rho)))
    {α β γ : K} (hα : α ^ 2 = α - lam * β + (lam * rho - mu)) (hβ : β ^ 2 = β - rho)
    (hγ : γ ^ 2 - γ + lam = 0) (hγ0 : γ ≠ 0) : mu = rho * γ := by
  let b := stdBasis (regSupersolvableMatrix K lam mu rho)
  let v := γ • b 0 + b 1; let u := α • b 0 + β • b 1 + b 2
  have hα_eq : α = β * γ := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination regSupersolvable_pair01_mul_triple_relation hmod hγ hα hβ - β * hγ :
      γ * (α - β * γ) = 0)).resolve_left hγ0)
  obtain ⟨V, U, hV, hU, hsup⟩ := regSupersolvable_pair01_triple_join hmod hγ hα hβ
  have hb2_mem : b 2 ∈ (V ⊔ U).toSubmodule := by
    rw [show b 2 = u - β • v from by funext j; fin_cases j <;> simp [u, v, b, ofMatrix_sub_apply,
      ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, hα_eq, mul_comm β γ]]
    exact (V ⊔ U).sub_mem ((le_sup_right : U ≤ V ⊔ U)
      (show u ∈ U.toSubmodule from hU ▸ Submodule.subset_span rfl)) ((V ⊔ U).smul_mem β
      ((le_sup_left : V ≤ V ⊔ U) (show v ∈ V.toSubmodule from hV ▸ Submodule.subset_span rfl)))
  have hb2_sq : b 2 * b 2 ∈ V.toSubmodule ⊔ U.toSubmodule := hsup ▸ (V ⊔ U).mul_mem hb2_mem hb2_mem
  rw [hV, hU, Submodule.mem_sup] at hb2_sq; rcases hb2_sq with ⟨_, hx, _, hy, hxy⟩
  obtain ⟨d₁, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨d₂, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hd2 : d₂ = 1 := by
    simpa [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] using
      (congrFun hxy 2).trans (regSupersolvableAlg_mul_two _ _ _ (b 2) (b 2))
  have hd1 : d₁ + β = rho := by
    simpa [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, hd2] using
      (congrFun hxy 1).trans (regSupersolvableAlg_mul_one _ _ _ (b 2) (b 2))
  have h0 : d₁ * γ + β * γ = mu := by
    simpa [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, hd2, hα_eq] using
      (congrFun hxy 0).trans (regSupersolvableAlg_mul_zero _ _ _ (b 2) (b 2))
  rw [← h0, ← hd1]; ring

/-- **Necessary conditions for modularity**: if `RegSupersolvableAlg K lam mu rho` has modular
subalgebra lattice over an algebraically closed field `K` with `2 ≠ 0`, then `rho ≠ 0`,
`rho ^ 2 * lam - rho * mu + mu ^ 2 = 0`, and `lam = 0`. -/
theorem cond_mod_regSupersolvableAlg {K : Type*} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {lam mu rho : K}
    (hmod : IsModularLattice (NonUnitalSubalgebra K (RegSupersolvableAlg K lam mu rho))) :
    rho ≠ 0 ∧ rho ^ 2 * lam - rho * mu + mu ^ 2 = 0 ∧ lam = 0 := by
  obtain ⟨β, _, hβeq⟩ := exists_nonzero_quad_root rho
  obtain ⟨α, _, hαeq⟩ := exists_nonzero_quad_root (lam * β - lam * rho + mu)
  have hβ' : β ^ 2 = β - rho := by linear_combination hβeq
  have hα' : α ^ 2 = α - lam * β + (lam * rho - mu) := by linear_combination hαeq
  obtain ⟨γ, hγ0, hγeq⟩ := exists_nonzero_quad_root lam
  have hrho : rho ≠ 0 := fun hrho0 ↦ by
    subst hrho0; obtain ⟨δ, hδ0, hδeq⟩ := exists_nonzero_quad_root mu
    exact mul_ne_zero hγ0 hδ0 (by
      linear_combination regSupersolvable_pair01_mul_triple_relation hmod hγeq
        (by linear_combination hδeq : δ ^ 2 = δ - lam * 0 + (lam * 0 - mu)) (by ring))
  have hrel : rho ^ 2 * lam - rho * mu + mu ^ 2 = 0 := by
    rw [show rho ^ 2 * lam - rho * mu + mu ^ 2 = rho ^ 2 * (γ ^ 2 - γ + lam) by
      rw [cond_mod_gamma_eq hmod hα' hβ' hγeq hγ0]; ring, hγeq, mul_zero]
  refine ⟨hrho, hrel, ?_⟩
  have huniq {γ₁ γ₂ : K} (h10 : γ₁ ≠ 0) (h1 : γ₁ ^ 2 - γ₁ + lam = 0)
      (h20 : γ₂ ≠ 0) (h2 : γ₂ ^ 2 - γ₂ + lam = 0) : γ₁ = γ₂ := mul_left_cancel₀ hrho
    ((cond_mod_gamma_eq hmod hα' hβ' h1 h10).symm.trans (cond_mod_gamma_eq hmod hα' hβ' h2 h20))
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2; have h4 := four_ne_zero K
  have h2inv : (2 : K) * (1 / 2 : K) = 1 := mul_one_div_cancel h2
  have h4inv : (4 : K) * (1 / 4 : K) = 1 := mul_one_div_cancel h4
  have hlam04 : lam = 0 ∨ lam = 1 / 4 := by
    by_cases hl : lam = 0; · exact Or.inl hl
    right; obtain ⟨d, hd⟩ := IsAlgClosed.isSquare (1 - 4 * lam)
    let r₁ := (1 + d) / 2; let r₂ := (1 - d) / 2
    have hr1 : r₁ ^ 2 - r₁ + lam = 0 := quad_root_of_sq h2 hd
    have hr2 : r₂ ^ 2 - r₂ + lam = 0 := by
      simpa [r₂, sub_eq_add_neg] using
        quad_root_of_sq h2 (by linear_combination hd : 1 - 4 * lam = (-d) * (-d))
    have hd0 : d = 0 := mul_left_cancel₀ h2 <| by
      have hsub : 2 * (r₁ - r₂) = 2 * d := by
        dsimp [r₁, r₂]; rw [mul_sub, mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2]; ring
      rw [huniq (fun h0 ↦ hl (by rw [h0] at hr1; linear_combination hr1)) hr1
        (fun h0 ↦ hl (by rw [h0] at hr2; linear_combination hr2)) hr2, sub_self, mul_zero] at hsub
      exact (mul_zero (2 : K) ▸ hsub).symm
    rw [hd0, zero_mul] at hd; exact eq_div_of_mul_eq h4 (by linear_combination -hd)
  rcases hlam04 with rfl | rfl; · rfl
  exfalso
  have h2mu : 2 * mu = rho :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination 4 * hrel - rho ^ 2 * h4inv))
  let α' : K := 1 - β / 2; have hβ2 : 2 * (β / 2) = β := mul_div_cancel₀ β h2
  have hα'eq : α' ^ 2 = α' - (1 / 4) * β + ((1 / 4) * rho - mu) := sub_eq_zero.mp <|
    mul_left_cancel₀ h4 <| by
      dsimp [α']; rw [mul_zero]
      linear_combination hβ' + (β - rho) * h4inv + 2 * h2mu + (2 * (β / 2) + β - 2) * hβ2
  have hγ'eq : (1 / 2 : K) ^ 2 - (1 / 2 : K) + 1 / 4 = 0 := mul_left_cancel₀ h4 <| by
    rw [mul_zero]; linear_combination (2 * (1 / 2 : K) - 1) * h2inv + h4inv
  have h2β := regSupersolvable_pair01_mul_triple_relation hmod hγ'eq hα'eq hβ'
  dsimp [α'] at h2β
  have hβ1 : β = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -4 * h2β +
    (2 * (1 - β / 2) - 2 * β) * h2inv + β * h4inv - hβ2 : 2 * (β - 1) = 0)).resolve_left h2)
  exact hrho (by linear_combination hβ' - (by rw [hβ1]; ring : β ^ 2 - β = 0))

private lemma eq_zero_quarter_quarter_of_isModularLattice_regSupersolvableAlg {K : Type*} [Field K]
    [IsAlgClosed K] [NeZero (2 : K)] {lam mu rho : K}
    (hmod : IsModularLattice (NonUnitalSubalgebra K (RegSupersolvableAlg K lam mu rho))) :
    lam = 0 ∧ mu = 1 / 4 ∧ rho = 1 / 4 := by
  obtain ⟨_, _, hlam⟩ := cond_mod_regSupersolvableAlg hmod; subst hlam
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2; have h4 := four_ne_zero K
  obtain ⟨dα, hdα⟩ := IsAlgClosed.isSquare (1 - 4 * mu)
  obtain ⟨dβ, hdβ⟩ := IsAlgClosed.isSquare (1 - 4 * rho)
  let α : K := (1 + dα) / 2; let β : K := (1 + dβ) / 2
  have hα_eq : α ^ 2 = α - mu := by linear_combination quad_root_of_sq h2 hdα
  have hβ_eq : β ^ 2 = β - rho := by linear_combination quad_root_of_sq h2 hdβ
  have hcheck (x : K) (hx : x ^ 2 = x - mu) : x = β := by
    simpa using regSupersolvable_pair01_mul_triple_relation hmod
      (by ring : (1 : K) ^ 2 - 1 + 0 = 0) (by linear_combination hx) hβ_eq
  have h1 := hcheck α hα_eq; have h2' := hcheck (1 - α) (by linear_combination hα_eq)
  have h2inv : (2 : K) * (1 / 2 : K) = 1 := mul_one_div_cancel h2
  have hq (t c : K) (ht : t = 1 / 2) (htc : t ^ 2 = t - c) : c = 1 / 4 := eq_div_of_mul_eq h4 <| by
    rw [ht] at htc; linear_combination 4 * htc - (2 * (1 / 2 : K) - 1) * h2inv
  exact ⟨rfl, hq α mu (eq_div_of_mul_eq h2 (by linear_combination h1 - h2')) hα_eq,
    hq β rho (h1 ▸ eq_div_of_mul_eq h2 (by linear_combination h1 - h2')) hβ_eq⟩

end NecessaryConditions

/-! ### 4. Classification of modular supersolvable regular evolution algebras -/

section Classification

private lemma span_pair_subalg_of_li {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] (hcomm : ∀ x y : E, x * y = y * x)
    {u v : E} (huu : u * u ∈ Submodule.span K {u, v}) (huv : u * v ∈ Submodule.span K {u, v})
    (hvv : v * v ∈ Submodule.span K {u, v}) (hli : LinearIndependent K ![u, v]) :
    ∃ W : NonUnitalSubalgebra K E,
      W.toSubmodule = Submodule.span K {u, v} ∧ Module.finrank K W.toSubmodule = 2 :=
  ⟨Submodule.toNonUnitalSubalgebra _ ((span_pair_mul_closed_iff hcomm u v).mpr ⟨huu, huv, hvv⟩),
    rfl, finrank_span_pair_of_li hli⟩

private lemma regModel_twoDim_subalg_closed {K : Type*} [Field K] [NeZero (2 : K)] :
    let b := stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
    (∃ W : NonUnitalSubalgebra K (RegSupersolvableAlg K 0 (1 / 4) (1 / 4)),
        W.toSubmodule = Submodule.span K {b 0, b 1} ∧ Module.finrank K W.toSubmodule = 2) ∧
      (∃ W : NonUnitalSubalgebra K (RegSupersolvableAlg K 0 (1 / 4) (1 / 4)),
        W.toSubmodule = Submodule.span K {b 0, b 1 + (2 : K) • b 2} ∧
          Module.finrank K W.toSubmodule = 2) ∧
      (∃ W : NonUnitalSubalgebra K (RegSupersolvableAlg K 0 (1 / 4) (1 / 4)),
        W.toSubmodule = Submodule.span K {b 1, b 0 + (2 : K) • b 2} ∧
          Module.finrank K W.toSubmodule = 2) ∧
      (∃ W : NonUnitalSubalgebra K (RegSupersolvableAlg K 0 (1 / 4) (1 / 4)),
        W.toSubmodule = Submodule.span K {b 2, b 0 + b 1} ∧
          Module.finrank K W.toSubmodule = 2) := by
  let E := RegSupersolvableAlg K 0 (1 / 4) (1 / 4)
  let b := stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
  have hb := isNaturalBasis_stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
  have h4inv : (4 : K) * 4⁻¹ = 1 := mul_inv_cancel₀ (four_ne_zero K)
  have h00 : b 0 * b 0 = b 0 := by funext j; fin_cases j <;> simp [b]
  have h11 : b 1 * b 1 = b 1 := by funext j; fin_cases j <;> simp [b]
  have hpair {p q : Fin 3} (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) (hpq : p ≠ q) :
      ∃ W : NonUnitalSubalgebra K E,
        W.toSubmodule = Submodule.span K {b p, b q + (2 : K) • b 2} ∧
          Module.finrank K W.toSubmodule = 2 := by
    have hp2 : p ≠ 2 := by rcases hp with rfl | rfl <;> decide
    have hq2 : q ≠ 2 := by rcases hq with rfl | rfl <;> decide
    have hbp : b p * b p = b p := by rcases hp with rfl | rfl <;> [exact h00; exact h11]
    have hvv : (b q + (2 : K) • b 2) * (b q + (2 : K) • b 2) =
        b p + (2 : K) • (b q + (2 : K) • b 2) := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | exact (hpq rfl).elim |
        (funext j; fin_cases j <;> simp [b, Fin.sum_univ_three, ofMatrix_add_apply,
          ofMatrix_smul_apply] <;> linear_combination h4inv)
    exact span_pair_subalg_of_li hb.comm
      (by rw [hbp]; exact Submodule.subset_span (Set.mem_insert _ _))
      (by rw [mul_add, mul_smul_comm, hb p q hpq, hb p 2 hp2]; simp)
      (by rw [hvv, Submodule.mem_span_pair]; exact ⟨1, 2, by rw [one_smul]⟩)
      (li_pair_of_det_ne_zero (b p) (b q + (2 : K) • b 2) p q
        (by simp [b, ofMatrix_add_apply, ofMatrix_smul_apply, hpq.symm, hq2]))
  refine ⟨span_pair_subalg_of_li hb.comm
      (by rw [h00]; exact Submodule.subset_span (Set.mem_insert _ _))
      (by rw [hb 0 1 (by decide)]; exact Submodule.zero_mem _)
      (by rw [h11]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (li_pair_of_det_ne_zero (b 0) (b 1) 0 1 (by simp [b])),
    hpair (Or.inl rfl) (Or.inr rfl) (by decide), hpair (Or.inr rfl) (Or.inl rfl) (by decide),
    span_pair_subalg_of_li hb.comm
      (by rw [show b 2 * b 2 = (1 / 4 : K) • (b 0 + b 1) + b 2 from by
              funext j; fin_cases j <;> simp [b, ofMatrix_add_apply, ofMatrix_smul_apply],
            Submodule.mem_span_pair]; exact ⟨1, (1 / 4 : K), by rw [one_smul, add_comm]⟩)
      (by rw [mul_add, hb 2 0 (by decide), hb 2 1 (by decide)]; simp)
      (by rw [add_mul, mul_add, mul_add, h00, h11, hb 0 1 (by decide), hb 1 0 (by decide),
            add_zero, zero_add]
          exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (li_pair_of_det_ne_zero (b 2) (b 0 + b 1) 2 0 (by simp [b, ofMatrix_add_apply]))⟩

/-- Classification of the four one-dimensional subalgebras of `RegSupersolvableAlg K 0 (1 / 4)
(1 / 4)`. -/
theorem regSupersolvableModel_oneDim_classification {K : Type*} [Field K] [NeZero (2 : K)]
    (U : NonUnitalSubalgebra K (RegSupersolvableAlg K 0 (1 / 4) (1 / 4))) :
    let b := stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
    Module.finrank K U.toSubmodule = 1 ↔
      U.toSubmodule = Submodule.span K {b 0} ∨
        U.toSubmodule = Submodule.span K {b 1} ∨
        U.toSubmodule = Submodule.span K {b 0 + b 1} ∨
        U.toSubmodule = Submodule.span K {b 0 + b 1 + (2 : K) • b 2} := by
  let b := stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
  have hb := isNaturalBasis_stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  refine ⟨fun hdim ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, ⟨hu_idem, hspan⟩, _⟩ := existsUnique_nonzeroIdempotent_span_eq b hb
      (isPerfect_regSupersolvableAlg K 0 (1 / 4) (1 / 4)) U hdim
    obtain ⟨hu0, huu⟩ := (mem_nonzeroIdempotents_iff u).mp hu_idem
    have hmem := (mem_idempotents_regSupersolvableAlg_iff 0 (1 / 4) (1 / 4) u).mp huu
    have h01 (t : K) (ht : t ^ 2 = t) : t = 0 ∨ t = 1 :=
      (mul_eq_zero.mp (by linear_combination ht : t * (t - 1) = 0)).imp id sub_eq_zero.mp
    have hsp (x : RegSupersolvableAlg K 0 (1 / 4) (1 / 4)) (hx : u = x) :
        U.toSubmodule = Submodule.span K {x} := hx ▸ hspan
    rcases h01 (u 2) hmem.2.2 with hz0 | hz1
    · rcases h01 (u 0) (by rw [hz0] at hmem; linear_combination hmem.1) with hx0 | hx1 <;>
        rcases h01 (u 1) (by rw [hz0] at hmem; linear_combination hmem.2.1) with hy0 | hy1
      · exact absurd (regAlg_ext hx0 hy0 hz0) hu0
      · exact Or.inr <| Or.inl <| hsp _ (regAlg_ext (by simp [hx0]) (by simp [hy1]) (by simp [hz0]))
      · exact Or.inl <| hsp _ (regAlg_ext (by simp [hx1]) (by simp [hy0]) (by simp [hz0]))
      · exact Or.inr <| Or.inr <| Or.inl <| hsp _ (regAlg_ext (by simp [ofMatrix_add_apply, hx1])
          (by simp [ofMatrix_add_apply, hy1]) (by simp [ofMatrix_add_apply, hz0]))
    · right; right; right
      have hhalf (t : K) (ht : t ^ 2 = t - 1 / 4) : t = 1 / 2 := eq_div_of_mul_eq h2 <| by
        have h4inv : (4 : K) * (1 / 4 : K) = 1 := mul_one_div_cancel (four_ne_zero K)
        linear_combination sub_eq_zero.mp (sq_eq_zero_iff.mp
          (by linear_combination 4 * ht - h4inv : (2 * t - 1) ^ 2 = 0))
      have hsmul : (2 : K) • u = b 0 + b 1 + (2 : K) • b 2 := regAlg_ext
        (by simp [b, ofMatrix_add_apply, ofMatrix_smul_apply, mul_inv_cancel₀ h2,
            hhalf (u 0) (by have h := hmem.1; rw [hz1] at h; linear_combination h)])
        (by simp [b, ofMatrix_add_apply, ofMatrix_smul_apply, mul_inv_cancel₀ h2,
            hhalf (u 1) (by have h := hmem.2.1; rw [hz1] at h; linear_combination h)])
        (by simp [b, ofMatrix_add_apply, ofMatrix_smul_apply, hz1])
      rw [hspan, ← hsmul, Submodule.span_singleton_smul_eq (IsUnit.mk0 2 h2)]
  · rcases h with h | h | h | h <;> rw [h, finrank_span_singleton]
    exacts [b.ne_zero 0, b.ne_zero 1,
      fun h0 ↦ by simpa [ofMatrix_add_apply, ofMatrix_zero_apply] using congrFun h0 0,
      fun h0 ↦ (by
        simpa [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, h2] using
          congrFun h0 2)]

private lemma regModel_twoDim_elim {K : Type*} [Field K] [NeZero (2 : K)]
    {a c s : K} (h1 : a ^ 2 + (1 / 4 : K) * c ^ 2 = s * a) (h2 : c ^ 2 = s * c) :
    c = 0 ∨ c = 2 * a := by
  have h4 : (4 : K) * (1 / 4 : K) = 1 := mul_one_div_cancel (four_ne_zero K)
  exact (mul_eq_zero.mp (by linear_combination 4 * c * h1 - 4 * a * h2 - c ^ 3 * h4 :
    c * (2 * a - c) ^ 2 = 0)).imp id fun hlin ↦ by linear_combination -sq_eq_zero_iff.mp hlin

private lemma regModel_twoDim_axis_case {K : Type*} [Field K] [NeZero (2 : K)]
    (W : NonUnitalSubalgebra K (RegSupersolvableAlg K 0 (1 / 4) (1 / 4)))
    (hdim : Module.finrank K W.toSubmodule = 2)
    (p q : Fin 3) (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) (hpq : p ≠ q)
    (hpW : stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4)) p ∈ W.toSubmodule)
    {y : RegSupersolvableAlg K 0 (1 / 4) (1 / 4)} (hyW : y ∈ W.toSubmodule)
    (hy_nmem : y ∉ Submodule.span K {stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4)) p})
    (hyp : y p = 0)
    (hspan : W.toSubmodule =
      Submodule.span K {stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4)) p, y}) :
    let b := stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
    W.toSubmodule = Submodule.span K {b p, b q} ∨
      W.toSubmodule = Submodule.span K {b p, b q + (2 : K) • b 2} := by
  let b := stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
  have : FiniteDimensional K (RegSupersolvableAlg K 0 (1 / 4) (1 / 4)) := Module.Finite.of_basis b
  obtain ⟨_, s, hrs⟩ := Submodule.mem_span_pair.mp
    (show y * y ∈ Submodule.span K {b p, y} from hspan ▸ W.mul_mem hyW hyW)
  have hq_eq : y q ^ 2 + (1 / 4 : K) * y 2 ^ 2 = s * y q := by
    suffices h1 : y q * y q + (1 / 4 : K) * (y 2 * y 2) = s * y q by linear_combination h1
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (hpq rfl).elim
    · have hc := congrFun hrs 1
      rw [regSupersolvableAlg_mul_one] at hc
      simpa [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] using hc.symm
    · have hc := congrFun hrs 0
      rw [regSupersolvableAlg_mul_zero] at hc
      simpa [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] using hc.symm
    · exact (hpq rfl).elim
  have hp2 : p ≠ 2 := by rcases hp with rfl | rfl <;> decide
  have hq2 : q ≠ 2 := by rcases hq with rfl | rfl <;> decide
  have h2_eq : y 2 ^ 2 = s * y 2 := by
    have hc := (congrFun hrs 2).trans (regSupersolvableAlg_mul_two _ _ _ y y)
    simp only [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, hp2.symm, mul_zero,
      zero_add, ↓reduceIte] at hc; rw [sq, ← hc]
  have hcov (j : Fin 3) : j = p ∨ j = q ∨ j = 2 := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | exact absurd rfl hpq | (fin_cases j <;> simp)
  have hcase (c : K) (hc : y 2 = c * y q) :
      W.toSubmodule = Submodule.span K {b p, b q + c • b 2} := by
    have hyq : y q ≠ 0 := fun h0 ↦ hy_nmem <| (show y = 0 from funext fun j ↦ by
      rcases hcov j with rfl | rfl | rfl <;> simp [ofMatrix_zero_apply, hyp, h0, hc]) ▸
      Submodule.zero_mem _
    have hsub : b q + c • b 2 ∈ W.toSubmodule :=
      (show (y q)⁻¹ • y = b q + c • b 2 from funext fun j ↦ by
        rcases hcov j with rfl | rfl | rfl
        · simp [b, ofMatrix_add_apply, ofMatrix_smul_apply, hyp, hpq, hp2]
        · simp [b, ofMatrix_add_apply, ofMatrix_smul_apply, hq2, inv_mul_cancel₀ hyq]
        · simp [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, hq2.symm, hc,
            mul_left_comm, inv_mul_cancel₀ hyq]) ▸ W.smul_mem _ hyW
    exact (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hpW, hsub⟩))
      (by rw [hdim]; exact finrank_span_pair_of_li (li_pair_of_det_ne_zero (b p) (b q + c • b 2)
        p q (by simp [b, ofMatrix_add_apply, ofMatrix_smul_apply, hpq.symm, hq2])))).symm
  rcases regModel_twoDim_elim hq_eq h2_eq with hz | hlin
  exacts [Or.inl (by simpa using hcase 0 (by simp [hz])), Or.inr (hcase 2 hlin)]

/-- Classification of the four two-dimensional subalgebras of `RegSupersolvableAlg K 0 (1 / 4)
(1 / 4)`. -/
theorem regSupersolvableModel_twoDim_classification {K : Type*} [Field K] [NeZero (2 : K)]
    (W : NonUnitalSubalgebra K (RegSupersolvableAlg K 0 (1 / 4) (1 / 4))) :
    let b := stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
    Module.finrank K W.toSubmodule = 2 ↔
      W.toSubmodule = Submodule.span K {b 0, b 1} ∨
        W.toSubmodule = Submodule.span K {b 0, b 1 + (2 : K) • b 2} ∨
        W.toSubmodule = Submodule.span K {b 1, b 0 + (2 : K) • b 2} ∨
        W.toSubmodule = Submodule.span K {b 2, b 0 + b 1} := by
  let b := stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
  have hb := isNaturalBasis_stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
  have : FiniteDimensional K (RegSupersolvableAlg K 0 (1 / 4) (1 / 4)) := Module.Finite.of_basis b
  have : FiniteDimensional K W := Submodule.finiteDimensional_of_le (le_top : W.toSubmodule ≤ ⊤)
  have hperf := isPerfect_regSupersolvableAlg K 0 (1 / 4) (1 / 4)
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  obtain ⟨⟨W₀, hW₀, hdim₀⟩, ⟨W₁, hW₁, hdim₁⟩, ⟨W₂, hW₂, hdim₂⟩, ⟨W₃, hW₃, hdim₃⟩⟩ :=
    regModel_twoDim_subalg_closed (K := K)
  refine ⟨fun hdim ↦ ?_, fun hcases ↦ by rcases hcases with h | h | h | h <;> first
      | rw [h, ← hW₀, hdim₀] | rw [h, ← hW₁, hdim₁] | rw [h, ← hW₂, hdim₂] | rw [h, ← hW₃, hdim₃]⟩
  obtain ⟨s, c, hc⟩ := isEvolutionAlgebra_subalgebra_of_isPerfect b hb hperf W
  have : Finite s := Module.Finite.finite_basis c; let _ : Fintype s := Fintype.ofFinite s
  let e : s ≃ Fin 2 := (Fintype.equivFin s).trans (finCongr
    ((Module.finrank_eq_card_basis c).symm.trans hdim))
  let c' := c.reindex e
  have hc' : IsNaturalBasis c' := fun i j hij ↦ by
    simp only [c', Module.Basis.reindex_apply]; exact hc _ _ (e.symm.injective.ne hij)
  have hsum_le : (support b (c' 0).1).card + (support b (c' 1).1).card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint ((mul_eq_zero_iff_disjoint_support b hb hperf).mp
      (congrArg Subtype.val (hc' 0 1 (by decide))))]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
  have hpos (k : Fin 2) : 1 ≤ (support b (c' k).1).card :=
    Finset.card_pos.mpr (support_nonempty_iff.mpr fun h0 ↦ c'.ne_zero k (Subtype.ext h0))
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin 2, (support b (c' k).1).card = 1 :=
    have := hpos 0; have := hpos 1
    if h : (support b (c' 0).1).card = 1 then ⟨0, h⟩ else ⟨1, by omega⟩
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hk₀
  have hiW : b i ∈ W.toSubmodule := (show (b.repr (c' k₀).1 i)⁻¹ • (c' k₀).1 = b i by
    conv_lhs => rhs; rw [← sum_support_smul_basis b (c' k₀).1, hi_eq, Finset.sum_singleton]
    rw [smul_smul, inv_mul_cancel₀ (mem_support_iff.mp (hi_eq ▸ Finset.mem_singleton_self i)),
      one_smul]) ▸ W.toSubmodule.smul_mem _ (c' k₀).2
  obtain ⟨w, hwW, hw_nmem⟩ : ∃ w ∈ W.toSubmodule, w ∉ Submodule.span K {b i} := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show W.toSubmodule ≤ Submodule.span K {b i} from hall)
    rw [hdim, finrank_span_singleton (b.ne_zero i)] at this; omega
  let y : RegSupersolvableAlg K 0 (1 / 4) (1 / 4) := w - w i • b i
  have hyW : y ∈ W.toSubmodule := W.sub_mem hwW (W.smul_mem (w i) hiW)
  have hy_nmem : y ∉ Submodule.span K {b i} := fun hmem ↦ hw_nmem <| by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    exact Submodule.mem_span_singleton.mpr ⟨r + w i, by rw [add_smul, hr]; exact sub_add_cancel _ _⟩
  have hyi : y i = 0 := by simp [y, b, ofMatrix_sub_apply, ofMatrix_smul_apply]
  obtain ⟨k, hyk⟩ : ∃ k : Fin 3, y k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hy_nmem (by rw [show y = 0 from funext hall]; exact Submodule.zero_mem _)
  have hspan_by : W.toSubmodule = Submodule.span K {b i, y} := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hiW, hyW⟩))
    (by rw [hdim]; exact finrank_span_pair_of_li (li_pair_of_det_ne_zero (b i) y i k
      (by have hki : k ≠ i := fun h ↦ hyk (h ▸ hyi); simp [b, hki, hyi, hyk])))).symm
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact (regModel_twoDim_axis_case W hdim 0 1 (Or.inl rfl) (Or.inr rfl) (by decide) hiW hyW
      hy_nmem hyi hspan_by).imp id Or.inl
  · exact (regModel_twoDim_axis_case W hdim 1 0 (Or.inr rfl) (Or.inl rfl) (by decide) hiW hyW
      hy_nmem hyi hspan_by).imp (fun h ↦ h.trans (by rw [Set.pair_comm]))
      (fun h ↦ Or.inr (Or.inl h))
  · have h4inv : (4 : K) * 4⁻¹ = 1 := mul_inv_cancel₀ (four_ne_zero K)
    have h01 : b 0 + b 1 ∈ W.toSubmodule := (show (4 : K) • (b 2 * b 2 - b 2) = b 0 + b 1
      from by funext j; fin_cases j <;> simp [b, ofMatrix_smul_apply, ofMatrix_sub_apply,
        ofMatrix_add_apply, h4inv]) ▸ W.smul_mem 4 (W.sub_mem (W.mul_mem hiW hiW) hiW)
    exact Or.inr <| Or.inr <| Or.inr (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hiW, h01⟩))
      (by rw [hdim]; exact finrank_span_pair_of_li (li_pair_of_det_ne_zero (b 2) (b 0 + b 1) 2 0
        (by simp [b, ofMatrix_add_apply])))).symm

private lemma toSubmodule_sup_eq_of_le_twoDim {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] [FiniteDimensional K E]
    {U V W : NonUnitalSubalgebra K E} (hU : Module.finrank K U.toSubmodule = 1)
    (hV : Module.finrank K V.toSubmodule = 1) (hW : Module.finrank K W.toSubmodule = 2)
    (hUV : U ≠ V) (hUW : U.toSubmodule ≤ W.toSubmodule) (hVW : V.toSubmodule ≤ W.toSubmodule) :
    (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule := by
  have hnle : ¬ V.toSubmodule ≤ U.toSubmodule := fun hVU ↦ hUV
    (NonUnitalSubalgebra.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_eq hVU (by omega)).symm)
  have hlt : U.toSubmodule < U.toSubmodule ⊔ V.toSubmodule := lt_of_le_of_ne le_sup_left fun heq ↦
    hnle fun x hx ↦ by rw [heq]; exact Submodule.mem_sup_right hx
  have hsup_eq_W := Submodule.eq_of_le_of_finrank_eq (sup_le hUW hVW) (by
    have := hU ▸ Submodule.finrank_lt_finrank_of_lt hlt
    have := hW ▸ Submodule.finrank_mono (sup_le hUW hVW); omega)
  exact le_antisymm ((show (U ⊔ V).toSubmodule ≤ W.toSubmodule from sup_le (show U ≤ W from hUW)
      (show V ≤ W from hVW)).trans hsup_eq_W.symm.le)
    (sup_le (fun _ hx ↦ (le_sup_left : U ≤ U ⊔ V) hx) (fun _ hx ↦ (le_sup_right : V ≤ U ⊔ V) hx))

/-- **Modularity of the 3D model**: over any field `K` with `2 ≠ 0`,
`RegSupersolvableAlg K 0 (1 / 4) (1 / 4)` has a modular subalgebra lattice. -/
theorem isModularLattice_regSupersolvableAlg_model (K : Type*) [Field K] [NeZero (2 : K)] :
    IsModularLattice (NonUnitalSubalgebra K (RegSupersolvableAlg K 0 (1 / 4) (1 / 4))) := by
  let M := RegSupersolvableAlg K 0 (1 / 4) (1 / 4)
  have : FiniteDimensional K M := Module.Finite.of_basis (stdBasis _)
  refine isModularLattice_of_forall_isQuasiIdeal fun U ↦ (isQuasiIdeal_iff K _ U).mpr fun V ↦ ?_
  have hdim_cases (A : NonUnitalSubalgebra K M) : Module.finrank K A.toSubmodule = 0 ∨
      Module.finrank K A.toSubmodule = 1 ∨ Module.finrank K A.toSubmodule = 2 ∨
      Module.finrank K A.toSubmodule = 3 :=
    have := (Submodule.finrank_le A.toSubmodule).trans_eq (finrank_regSupersolvableAlg K 0 _ _); by
      omega
  have hbot_sub : (⊥ : NonUnitalSubalgebra K M).toSubmodule = ⊥ := by
    ext x; exact NonUnitalAlgebra.mem_bot
  have hbot_0 {A : NonUnitalSubalgebra K M} (h0 : Module.finrank K A.toSubmodule = 0) : A = ⊥ :=
    NonUnitalSubalgebra.toSubmodule_injective
      ((Submodule.finrank_eq_zero.mp h0).trans hbot_sub.symm)
  have htop_3 {A : NonUnitalSubalgebra K M} (h3 : Module.finrank K A.toSubmodule = 3) : A = ⊤ :=
    NonUnitalSubalgebra.toSubmodule_injective ((Submodule.eq_top_of_finrank_eq
      (h3.trans (finrank_regSupersolvableAlg K 0 _ _).symm)).trans
      NonUnitalAlgebra.top_toSubmodule.symm)
  have hqi_2 (A : NonUnitalSubalgebra K M) (h2 : Module.finrank K A.toSubmodule = 2) (B) :
      (A ⊔ B).toSubmodule = A.toSubmodule ⊔ B.toSubmodule := ((isQuasiIdeal_iff K _ A).mp
    (isQuasiIdeal_of_finrank_eq_pred (by rw [h2, finrank_regSupersolvableAlg]))) B
  rcases hdim_cases U with hU0 | hU1 | hU2 | hU3
  · rw [hbot_0 hU0, bot_sup_eq, hbot_sub, bot_sup_eq]
  · rcases hdim_cases V with hV0 | hV1 | hV2 | hV3
    · rw [hbot_0 hV0, sup_bot_eq, hbot_sub, sup_bot_eq]
    · by_cases hUV : U = V; · subst hUV; simp
      let b := stdBasis (regSupersolvableMatrix K 0 (1 / 4) (1 / 4))
      let L : Fin 4 → M := ![b 0, b 1, b 0 + b 1, b 0 + b 1 + (2 : K) • b 2]
      have hidx (A : NonUnitalSubalgebra K M) (hA : Module.finrank K A.toSubmodule = 1) :
          ∃ i : Fin 4, A.toSubmodule = Submodule.span K {L i} := by
        rcases (regSupersolvableModel_oneDim_classification A).mp hA with h | h | h | h
        exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
      obtain ⟨i, hi⟩ := hidx U hU1; obtain ⟨j, hj⟩ := hidx V hV1
      have hij : i ≠ j := fun h ↦
        hUV (NonUnitalSubalgebra.toSubmodule_injective (hi.trans (h ▸ hj.symm)))
      obtain ⟨⟨W₀, hW₀, hdim₀⟩, ⟨W₁, hW₁, hdim₁⟩, ⟨W₂, hW₂, hdim₂⟩, ⟨W₃, hW₃, hdim₃⟩⟩ :=
        regModel_twoDim_subalg_closed (K := K)
      have hL_W0 (k : Fin 3) : L k.castSucc ∈ W₀.toSubmodule := by
        rw [hW₀, Submodule.mem_span_pair]; fin_cases k
        exacts [⟨1, 0, by simp [L, b]⟩, ⟨0, 1, by simp [L, b]⟩, ⟨1, 1, by simp [L, b]⟩]
      have hL_pair (k : Fin 3) : ∃ W : NonUnitalSubalgebra K M, Module.finrank K W.toSubmodule = 2 ∧
          L k.castSucc ∈ W.toSubmodule ∧ L 3 ∈ W.toSubmodule := by
        fin_cases k
        exacts [⟨W₁, hdim₁, hW₁ ▸ Submodule.mem_span_pair.mpr ⟨1, 0, by simp [L, b]⟩,
            hW₁ ▸ Submodule.mem_span_pair.mpr ⟨1, 1, by simp [L, b]; abel⟩⟩,
          ⟨W₂, hdim₂, hW₂ ▸ Submodule.mem_span_pair.mpr ⟨1, 0, by simp [L, b]⟩,
            hW₂ ▸ Submodule.mem_span_pair.mpr ⟨1, 1, by simp [L, b]; abel⟩⟩,
          ⟨W₃, hdim₃, hW₃ ▸ Submodule.mem_span_pair.mpr ⟨0, 1, by simp [L, b]⟩,
            hW₃ ▸ Submodule.mem_span_pair.mpr ⟨2, 1, by simp [L, b]; abel⟩⟩]
      obtain ⟨W, hWdim, hiW, hjW⟩ : ∃ W : NonUnitalSubalgebra K M,
          Module.finrank K W.toSubmodule = 2 ∧ L i ∈ W.toSubmodule ∧ L j ∈ W.toSubmodule := by
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          exacts [⟨W₀, hdim₀, hL_W0 i', hL_W0 j'⟩, hL_pair i']
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          exacts [(hL_pair j').imp fun W h ↦ ⟨h.1, h.2.2, h.2.1⟩, (hij rfl).elim]
      exact toSubmodule_sup_eq_of_le_twoDim hU1 hV1 hWdim hUV
        (hi ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr hiW)
        (hj ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr hjW)
    · rw [sup_comm, sup_comm U.toSubmodule V.toSubmodule]; exact hqi_2 V hV2 U
    · rw [htop_3 hV3, sup_top_eq, NonUnitalAlgebra.top_toSubmodule, sup_top_eq]
  · exact hqi_2 U hU2 V
  · rw [htop_3 hU3, top_sup_eq, NonUnitalAlgebra.top_toSubmodule, top_sup_eq]

/-- **3D classification of modular supersolvable regular evolution algebras**: over an
algebraically closed field `K` with `2 ≠ 0`, a three-dimensional supersolvable regular evolution
algebra `E` has a modular subalgebra lattice if and only if
`E ≃ₙₐ[K] RegSupersolvableAlg K 0 (1 / 4) (1 / 4)`. -/
theorem isModularLattice_iff_nonempty_algEquiv_regSupersolvableAlg {K E : Type*} [Field K]
    [IsAlgClosed K] [NeZero (2 : K)] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] [FiniteDimensional K E]
    (hevo : IsEvolutionAlgebra K E) (hsup : IsSupersolvable K E) (hperf : IsPerfect K E)
    (hdim : Module.finrank K E = 3) :
    IsModularLattice (NonUnitalSubalgebra K E) ↔
      Nonempty (E ≃ₙₐ[K] RegSupersolvableAlg K 0 (1 / 4) (1 / 4)) := by
  refine ⟨fun hmod ↦ ?_, fun ⟨e⟩ ↦
    (isModularLattice_subalgebra_congr e).mpr (isModularLattice_regSupersolvableAlg_model K)⟩
  obtain ⟨b, hb, hlt, hdiag⟩ := (isSupersolvable_iff_exists_lowerTriangular_ones hevo hperf).mp hsup
  let b' : Module.Basis (Fin 3) K E := b.reindex (finCongr hdim)
  have hb' : IsNaturalBasis b' := fun i j hij ↦ by
    simp only [b', Module.Basis.reindex_apply]; exact hb _ _ ((finCongr hdim).symm.injective.ne hij)
  have hsm : structureMatrix b' = regSupersolvableMatrix K
      (structureMatrix b' 1 0) (structureMatrix b' 2 0) (structureMatrix b' 2 1) := by
    ext i j
    have hlt' {i j : Fin 3} (hij : i < j) : structureMatrix b' i j = 0 := by
      simpa [b', structureMatrix_apply] using
        hlt ((finCongr hdim).symm i) ((finCongr hdim).symm j) hij
    have hdiag' (i : Fin 3) : structureMatrix b' i i = 1 := by
      simpa [b', structureMatrix_apply] using hdiag ((finCongr hdim).symm i)
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Fin.reduceFinMk, regSupersolvableMatrix_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
    exacts [hdiag' 0, hlt' (by decide), hlt' (by decide), hdiag' 1, hlt' (by decide), hdiag' 2]
  let φ := equivOfMatrix b' hb'
  have hmod' := (isModularLattice_subalgebra_congr φ).mp hmod
  rw [hsm] at hmod'
  obtain ⟨hlam, hmu, hrho⟩ := eq_zero_quarter_quarter_of_isModularLattice_regSupersolvableAlg hmod'
  exact ⟨by rw [← (show structureMatrix b' = regSupersolvableMatrix K 0 (1 / 4) (1 / 4) by
    rw [hsm, hlam, hmu, hrho])]; exact φ⟩

private lemma regTriple_eq_zero_quarter_quarter {K A : Type*} [Field K] [IsAlgClosed K]
    [NeZero (2 : K)] [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] (hmod : IsModularLattice (NonUnitalSubalgebra K A))
    (e : Fin 3 → A) (hli : LinearIndependent K e) (horth : ∀ i j : Fin 3, i ≠ j → e i * e j = 0)
    {lam mu rho : K} (h0 : e 0 * e 0 = e 0) (h1 : e 1 * e 1 = lam • e 0 + e 1)
    (h2 : e 2 * e 2 = mu • e 0 + rho • e 1 + e 2) :
    lam = 0 ∧ mu = 1 / 4 ∧ rho = 1 / 4 := by
  have hmem_e (i : Fin 3) : e i ∈ Submodule.span K (Set.range e) := Submodule.subset_span ⟨i, rfl⟩
  have hmul_closed (x y : A) (hx : x ∈ Submodule.span K (Set.range e))
      (hy : y ∈ Submodule.span K (Set.range e)) : x * y ∈ Submodule.span K (Set.range e) := by
    obtain ⟨cx, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    obtain ⟨cy, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy
    rw [Finset.sum_mul]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm]; refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    rcases eq_or_ne i j with rfl | hij
    · fin_cases i
      exacts [h0.symm ▸ hmem_e 0,
        h1.symm ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem_e 0)) (hmem_e 1),
        h2.symm ▸ Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hmem_e 0)) (Submodule.smul_mem _ _ (hmem_e 1))) (hmem_e 2)]
    · rw [horth i j hij]; exact Submodule.zero_mem _
  let S := Submodule.toNonUnitalSubalgebra (Submodule.span K (Set.range e)) hmul_closed
  let eS : Fin 3 → S := fun i ↦ ⟨e i, hmem_e i⟩
  have hliS : LinearIndependent K eS := Fintype.linearIndependent_iff.mpr fun g hg ↦
    Fintype.linearIndependent_iff.mp hli g (congrArg Subtype.val hg)
  have hspS : ⊤ ≤ Submodule.span K (Set.range eS) := fun ⟨x, hx⟩ _ ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    rw [show (⟨x, hx⟩ : S) = ∑ i : Fin 3, c i • eS i from Subtype.ext hc.symm]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bS : Module.Basis (Fin 3) K S := Module.Basis.mk hliS hspS
  have hbS_apply (i : Fin 3) : bS i = eS i := by simp [bS]
  have hbS : IsNaturalBasis bS := fun i j hij ↦ by
    simp only [hbS_apply]; exact Subtype.ext (horth i j hij)
  have hsm : structureMatrix bS = regSupersolvableMatrix K lam mu rho := by
    ext i j; rw [structureMatrix_apply]
    have hmulS : bS 0 * bS 0 = bS 0 ∧ bS 1 * bS 1 = lam • bS 0 + bS 1 ∧
        bS 2 * bS 2 = mu • bS 0 + rho • bS 1 + bS 2 := by
      simp only [hbS_apply]; exact ⟨Subtype.ext h0, Subtype.ext h1, Subtype.ext h2⟩
    fin_cases i
    · change bS.repr (bS 0 * bS 0) j = _; rw [hmulS.1]; fin_cases j <;> simp [bS.repr_self]
    · change bS.repr (bS 1 * bS 1) j = _; rw [hmulS.2.1]; fin_cases j <;> simp [bS.repr_self]
    · change bS.repr (bS 2 * bS 2) j = _; rw [hmulS.2.2]; fin_cases j <;> simp [bS.repr_self]
  exact eq_zero_quarter_quarter_of_isModularLattice_regSupersolvableAlg <| hsm ▸
    (isModularLattice_subalgebra_congr (equivOfMatrix bS hbS)).mp
      (isModularLattice_subalgebra_of_subalgebra hmod S)

/-- **Arbitrary-dimension classification of modular supersolvable regular evolution algebras**:
over an algebraically closed field `K` with `2 ≠ 0`, a finite-dimensional supersolvable regular
evolution algebra `E` has a modular subalgebra lattice if and only if `dim E ≤ 2` or
`E ≃ₙₐ[K] RegSupersolvableAlg K 0 (1 / 4) (1 / 4)`. -/
theorem isModularLattice_iff_finrank_le_two_or_algEquiv_regSupersolvableAlg {K E : Type*}
    [Field K] [IsAlgClosed K] [NeZero (2 : K)] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] [FiniteDimensional K E]
    (hevo : IsEvolutionAlgebra K E) (hsup : IsSupersolvable K E) (hperf : IsPerfect K E) :
    IsModularLattice (NonUnitalSubalgebra K E) ↔
      Module.finrank K E ≤ 2 ∨ Nonempty (E ≃ₙₐ[K] RegSupersolvableAlg K 0 (1 / 4) (1 / 4)) := by
  refine ⟨fun hmod ↦ ?_, fun h ↦ h.elim isModularLattice_subalgebra_of_finrank_le_two fun ⟨e⟩ ↦
    (isModularLattice_subalgebra_congr e).mpr (isModularLattice_regSupersolvableAlg_model K)⟩
  by_cases hle2 : Module.finrank K E ≤ 2; · exact Or.inl hle2
  by_cases h3 : Module.finrank K E = 3
  · exact Or.inr
      ((isModularLattice_iff_nonempty_algEquiv_regSupersolvableAlg hevo hsup hperf h3).mp hmod)
  exfalso
  let n := Module.finrank K E; have hgt3 : 3 < n := by omega
  obtain ⟨b, hb, hlt, hdiag⟩ := (isSupersolvable_iff_exists_lowerTriangular_ones hevo hperf).mp hsup
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩; let i3 : Fin n := ⟨3, by omega⟩
  have hne {x y : ℕ} (hx : x < n) (hy : y < n) (hxy : x ≠ y) :
      (⟨x, hx⟩ : Fin n) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg (fun z : Fin n ↦ z.val) h)
  have hsum_split (k : Fin n) (s : Finset (Fin n)) (hs : ∀ j : Fin n, j ≤ k → j ∈ s) :
      b k * b k = ∑ j ∈ s, structureMatrix b k j • b j := by
    rw [mul_self_eq_sum_structureMatrix b k]
    refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ ?_).symm
    rw [hlt k j (lt_of_not_ge fun hle ↦ hjs (hs j hle)), zero_smul]
  have hb0 : b i0 * b i0 = b i0 := by
    rw [hsum_split i0 {i0} (fun j (hj : j.1 ≤ 0) ↦ by
        simp only [Finset.mem_singleton, Fin.ext_iff, i0]; omega),
      Finset.sum_singleton, hdiag i0, one_smul]
  have hb1 : b i1 * b i1 = structureMatrix b i1 i0 • b i0 + b i1 := by
    rw [hsum_split i1 {i0, i1} (fun j (hj : j.1 ≤ 1) ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1]; omega),
      Finset.sum_pair (hne _ _ (by decide)), hdiag i1, one_smul]
  have hb2 : b i2 * b i2 =
      structureMatrix b i2 i0 • b i0 + structureMatrix b i2 i1 • b i1 + b i2 := by
    rw [hsum_split i2 {i0, i1, i2} (fun j (hj : j.1 ≤ 2) ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2]; omega),
      Finset.sum_insert (by simp [Fin.ext_iff, i0, i1, i2]), Finset.sum_pair (hne _ _ (by decide)),
      hdiag i2, one_smul]; abel
  have hb3 : b i3 * b i3 = structureMatrix b i3 i0 • b i0 + structureMatrix b i3 i1 • b i1 +
      structureMatrix b i3 i2 • b i2 + b i3 := by
    rw [hsum_split i3 {i0, i1, i2, i3} (fun j (hj : j.1 ≤ 3) ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2, i3]; omega),
      Finset.sum_insert (by simp [Fin.ext_iff, i0, i1, i2, i3]),
      Finset.sum_insert (by simp [Fin.ext_iff, i1, i2, i3]), Finset.sum_pair (hne _ _ (by decide)),
      hdiag i3, one_smul]; abel
  let f₀ : Fin 3 → Fin n := fun r ↦ ⟨r.1, by omega⟩
  have hf₀_inj : Function.Injective f₀ := fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin n ↦ x.val) h)
  have htop_tri := regTriple_eq_zero_quarter_quarter hmod (fun r ↦ b (f₀ r))
    (b.linearIndependent.comp f₀ hf₀_inj)
    (fun r s hrs ↦ hb (f₀ r) (f₀ s) (hf₀_inj.ne hrs)) hb0 hb1 hb2
  have hI_closed (x : E) (hx : x ∈ Submodule.span K {b i0}) (a : E) :
      a * x ∈ Submodule.span K {b i0} := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [← b.sum_repr a, Finset.sum_mul]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm]
    by_cases hj : j = i0
    · subst hj; rw [hb0]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · rw [hb j i0 hj, smul_zero, smul_zero]; exact Submodule.zero_mem _
  let I : NonAssocAlgebra.Ideal K E := NonAssocAlgebra.Ideal.ofMulMem (Submodule.span K {b i0})
    (fun a x hx ↦ hI_closed x hx a) (fun x hx a ↦ by rw [hb.comm]; exact hI_closed x hx a)
  have hI_eq : I.toSubmodule = Submodule.span K (b '' ({i0} : Set (Fin n))) :=
    Set.image_singleton ▸ rfl
  let q := basicIdealQuotientBasis b {i0} I hI_eq
  have hmk0 : I.mkQ (b i0) = 0 := NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr
    (NonAssocAlgebra.Ideal.mem_toSubmodule.mp (hI_eq ▸ Submodule.subset_span ⟨i0, rfl, rfl⟩))
  let f₁ : Fin 3 → {i : Fin n // i ∉ ({i0} : Set (Fin n))} := fun r ↦
    ⟨⟨r.1 + 1, by omega⟩, fun h ↦ absurd (congrArg (fun x : Fin n ↦ x.val) h) (Nat.succ_ne_zero _)⟩
  have hf₁_inj : Function.Injective f₁ := fun r s hrs ↦ Fin.ext (by
    have := congrArg (fun x : {i : Fin n // i ∉ ({i0} : Set (Fin n))} ↦ x.1.val) hrs
    change r.1 + 1 = s.1 + 1 at this; omega)
  have hq_mul (k : {i : Fin n // i ∉ ({i0} : Set (Fin n))}) :
      q k * q k = I.mkQ (b k.1 * b k.1) := by rw [basicIdealQuotientBasis_apply, ← map_mul]
  let hq_app := basicIdealQuotientBasis_apply b {i0} I hI_eq
  have hqb1 : I.mkQ (b i1) = q (f₁ 0) := (hq_app (f₁ 0)).symm
  have hqb2 : I.mkQ (b i2) = q (f₁ 1) := (hq_app (f₁ 1)).symm
  have hqb3 : I.mkQ (b i3) = q (f₁ 2) := (hq_app (f₁ 2)).symm
  have hq1 : q (f₁ 0) * q (f₁ 0) = q (f₁ 0) := by
    rw [hq_mul, show (f₁ 0).1 = i1 from rfl, hb1, map_add, map_smul, hmk0, smul_zero, zero_add]
    exact hqb1
  have hq2 : q (f₁ 1) * q (f₁ 1) = structureMatrix b i2 i1 • q (f₁ 0) + q (f₁ 1) := by
    rw [hq_mul, show (f₁ 1).1 = i2 from rfl, hb2, map_add, map_add, map_smul, map_smul, hmk0,
      smul_zero, zero_add, hqb1, hqb2]
  have hq3 : q (f₁ 2) * q (f₁ 2) = structureMatrix b i3 i1 • q (f₁ 0) +
      structureMatrix b i3 i2 • q (f₁ 1) + q (f₁ 2) := by
    rw [hq_mul, show (f₁ 2).1 = i3 from rfl, hb3, map_add, map_add, map_add, map_smul,
      map_smul, map_smul, hmk0, smul_zero, zero_add, hqb1, hqb2, hqb3]
  have hbot_tri := regTriple_eq_zero_quarter_quarter
    (isModularLattice_subalgebra_map_surjective (NonAssocAlgebra.Ideal.mkQ_surjective I) hmod)
    (fun r ↦ q (f₁ r)) (q.linearIndependent.comp f₁ hf₁_inj)
    (fun r s hrs ↦ (isNaturalBasis_basicIdealQuotientBasis b hb {i0} I hI_eq)
      (f₁ r) (f₁ s) (hf₁_inj.ne hrs)) hq1 hq2 hq3
  exact div_ne_zero one_ne_zero (four_ne_zero K) (htop_tri.2.2.symm.trans hbot_tri.1)

/-- Joint non-vacuity witness over `ℂ`: `RegSupersolvableAlg ℂ 0 (1 / 4) (1 / 4)` is a
3-dimensional supersolvable regular evolution algebra with modular subalgebra lattice. -/
theorem joint_nonvacuity_regSupersolvableAlg_complex :
    IsEvolutionAlgebra ℂ (RegSupersolvableAlg ℂ 0 (1 / 4) (1 / 4)) ∧
      IsSupersolvable ℂ (RegSupersolvableAlg ℂ 0 (1 / 4) (1 / 4)) ∧
      IsPerfect ℂ (RegSupersolvableAlg ℂ 0 (1 / 4) (1 / 4)) ∧
      Module.finrank ℂ (RegSupersolvableAlg ℂ 0 (1 / 4) (1 / 4)) = 3 ∧
      IsModularLattice (NonUnitalSubalgebra ℂ (RegSupersolvableAlg ℂ 0 (1 / 4) (1 / 4))) :=
  ⟨isEvolutionAlgebra_regSupersolvableAlg ℂ 0 (1 / 4) (1 / 4),
    isSupersolvable_regSupersolvableAlg ℂ 0 (1 / 4) (1 / 4),
    isPerfect_regSupersolvableAlg ℂ 0 (1 / 4) (1 / 4),
    finrank_regSupersolvableAlg ℂ 0 (1 / 4) (1 / 4), isModularLattice_regSupersolvableAlg_model ℂ⟩

/-- Non-modularity witness over `ℂ`: `RegSupersolvableAlg ℂ 0 0 0` is a 3-dimensional
supersolvable regular evolution algebra whose subalgebra lattice is not modular. -/
theorem not_isModularLattice_regSupersolvableAlg_zero_complex :
    ¬ IsModularLattice (NonUnitalSubalgebra ℂ (RegSupersolvableAlg ℂ 0 0 0)) := fun hmod ↦
  (cond_mod_regSupersolvableAlg hmod).1 rfl

end Classification

end

end Papers.arxiv_2604_01111
