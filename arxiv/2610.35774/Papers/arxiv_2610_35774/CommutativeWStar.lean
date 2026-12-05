module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Ikhan Choi, "A solution
   to Haagerup's problem: Normality of weights is commutatively determined", arXiv:2610.35774,
   https://arxiv.org/abs/2610.35774. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35774.Defs

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.VonNeumannAlgebra.PredualExt
import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity
import PaperLib.Analysis.VonNeumannAlgebra.Weights
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2610_35774.CommutativeCStar
import Papers.arxiv_2610_35774.WStarStructure
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

/-!
# Commutative Detection for Normal Weights on Von Neumann Algebras

Formalization of the von Neumann algebraic characterizations of normal weights, the affirmative
solution to Haagerup's second problem, and `Theorem: W*` from Blecher and Choi (*A solution to
Haagerup's problem: Normality of weights is commutatively determined*, `arXiv:2610.35774`):

* `Papers.«arxiv-2610.35774».wstar_normal_tfae_of_completelyAdditive`: equivalence of directed
  supremum preservation, complete additivity on projections with norm lower semicontinuity, and
  complete additivity on projections with spectral finite-spectrum recovery `(FS_c)`
  (`cnw.tex:389-401`).
* `Papers.«arxiv-2610.35774».cor_haagerup_second_problem`: a weight on a concrete von Neumann
  algebra `M` that is normal on every abelian von Neumann subalgebra `C ≤ M` is normal on `M`
  (`cnw.tex:551-555`).
* `Papers.«arxiv-2610.35774».theorem_wstar_tfae`: `Theorem: W*` establishing the equivalence of
  commutative $\sigma$-weak positive-sum preservation, global $\sigma$-weak positive-sum
  preservation, normality (directed supremum preservation), $\sigma$-weak lower semicontinuity,
  and being a pointwise supremum of dominated normal positive linear functionals (`cnw.tex:55-65`).
* `Papers.«arxiv-2610.35774».nonAbelian_vectorWeight_witness` and
  `Papers.«arxiv-2610.35774».nonAbelian_haagerup_hypotheses_witness`: non-vacuity witnesses on the
  non-abelian algebra `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`.

## Source correspondence

* `cnw.tex` (`arXiv:2610.35774`):
  * Section 1 (`Theorem: W*`, lines 55–65): `theorem_wstar_tfae`.
  * Section 2 (lines 389–401): `wstar_normal_tfae_of_completelyAdditive`.
  * Section 2 (`Haagerup's second problem`, lines 551–555): `cor_haagerup_second_problem`.
-/

public section

universe u

open Filter Set Topology VonNeumannAlgebra
open scoped ComplexOrder ComplexStarModule CStarAlgebra ENNReal InnerProduct InnerProductSpace
  NNReal

namespace Papers.arxiv_2610_35774

/-! ### Projection Suprema via Vigier Convergence and Abelian Subalgebra Lifting -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma projLe_of_le_of_isStarProjection {M : VonNeumannAlgebra H} {e f : M}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e ≤ f) :
    StarProjection.ProjLe e f := by
  have h1f := hf.one_sub
  have hconj_nn : 0 ≤ (1 - f) * e * (1 - f) := by
    simpa [h1f.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg he.nonneg (1 - f)
  have hconj_le : (1 - f) * e * (1 - f) ≤ (1 - f) * f * (1 - f) := by
    simpa [h1f.isSelfAdjoint.star_eq] using star_left_conjugate_le_conjugate hef (1 - f)
  have h1ff : (1 - f) * f * (1 - f) = 0 := by
    rw [sub_mul, one_mul, hf.isIdempotentElem.eq, sub_self, zero_mul]
  have hzero : (1 - f) * e * (1 - f) = 0 := le_antisymm (hconj_le.trans_eq h1ff) hconj_nn
  have h1fe : (1 - f) * e = 0 := mul_star_self_eq_zero.mp <| by
    calc ((1 - f) * e) * star ((1 - f) * e)
        = (1 - f) * (e * e) * (1 - f) := by
          rw [star_mul, he.isSelfAdjoint.star_eq, h1f.isSelfAdjoint.star_eq]
          simp only [mul_assoc]
      _ = 0 := by rw [he.isIdempotentElem.eq, hzero]
  rw [StarProjection.projLe_iff]
  have hfe : f * e = e := by rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h1fe
  simpa [star_mul, he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] using congrArg star hfe

private lemma directedOn_finset_sum {M : VonNeumannAlgebra H} {ι : Type*} (f : ι → M)
    (hf : ∀ i, 0 ≤ f i) :
    DirectedOn (· ≤ ·) (Set.range fun F : Finset ι ↦ ∑ i ∈ F, f i) := by
  classical
  rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
  refine ⟨∑ i ∈ F₁ ∪ F₂, f i, ⟨F₁ ∪ F₂, rfl⟩, ?_, ?_⟩
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun i _ _ ↦ hf i
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun i _ _ ↦ hf i

private lemma isLUB_finset_sum_projSupFamily {M : VonNeumannAlgebra H} {ι : Type*} (p : ι → M)
    (hp : ∀ i, IsStarProjection (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    IsLUB (Set.range fun F : Finset ι ↦ ∑ i ∈ F, p i) (projSupFamily p) := by
  classical
  let q : Finset ι → M := fun F ↦ ∑ i ∈ F, p i
  let S : Set M := Set.range q
  have hq_proj (F : Finset ι) : IsStarProjection (q F) :=
    isStarProjection_finset_sum F p (fun i _ ↦ hp i) (fun i _ j _ hij ↦ horth i j hij)
  have hS_ne : S.Nonempty := ⟨q ∅, ∅, rfl⟩
  have hS_pos : ∀ s ∈ S, 0 ≤ s := by rintro _ ⟨F, rfl⟩; exact (hq_proj F).nonneg
  have hS_dir : DirectedOn (· ≤ ·) S := directedOn_finset_sum p fun i ↦ (hp i).nonneg
  have hS_bdd : BddAbove S := ⟨1, by
    rintro _ ⟨F, rfl⟩
    exact sub_nonneg.mp (hq_proj F).one_sub.nonneg⟩
  obtain ⟨Q, hQ_lub, _⟩ :=
    VonNeumannAlgebra.exists_isLUB_of_directedOn_of_bddAbove_nonneg hS_ne hS_pos hS_dir hS_bdd
  have hQ_sot := VonNeumannAlgebra.tendsto_sot_of_isLUB_directedOn hS_ne
    (fun s hs ↦ (hS_pos s hs).isSelfAdjoint) hS_dir hQ_lub
  have : Nonempty ↥S := hS_ne.coe_sort
  have : IsDirected ↥S (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hc, ha, hb⟩ := hS_dir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hc⟩, ha, hb⟩⟩
  have hQ_apply (ξ : H) :
      Tendsto (fun s : ↥S ↦ (s.1 : H →L[ℂ] H) ξ) atTop (𝓝 ((Q : H →L[ℂ] H) ξ)) := by
    have hcomp := (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℂ) H H).tendsto_nhds_iff.mp
      hQ_sot
    exact (tendsto_pi_nhds.mp hcomp) ξ
  let U : Submodule ℂ H := (⨆ i, (p i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
  have : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : U.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace U
  let E : Submodule ℂ H := LinearMap.eqLocus (Q : H →L[ℂ] H).toLinearMap LinearMap.id
  have hE_closed : IsClosed (E : Set H) := isClosed_eq (Q : H →L[ℂ] H).continuous continuous_id
  have hU_le_E : U ≤ E := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦
      Submodule.topologicalClosure_minimal _ ?_ hE_closed) hE_closed
    rintro _ ⟨w, rfl⟩
    let u : H := (p i : H →L[ℂ] H) w
    have hev : ∀ᶠ s : ↥S in atTop, (s.1 : H →L[ℂ] H) u = u := by
      let s₀ : ↥S := ⟨q {i}, {i}, rfl⟩
      refine eventually_atTop.mpr ⟨s₀, fun s hs ↦ ?_⟩
      rcases s.2 with ⟨F, hF⟩
      have hpi_s : p i ≤ s.1 := (show p i = q {i} by simp [q]).trans_le hs
      have hle := projLe_of_le_of_isStarProjection (hp i) (hF ▸ hq_proj F) hpi_s
      have hmul : s.1 * p i = p i := hle.mul_eq_right (hp i) (hF ▸ hq_proj F)
      change (s.1 : H →L[ℂ] H) ((p i : H →L[ℂ] H) w) = u
      rw [← mul_apply_eq_comp, show (s.1 : H →L[ℂ] H) * (p i : H →L[ℂ] H) = ((s.1 * p i : M) :
        H →L[ℂ] H) from rfl, hmul]
    exact tendsto_nhds_unique (hQ_apply u) (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hU_orth (v : H) (hv : v ∈ Uᗮ) : (Q : H →L[ℂ] H) v = 0 := by
    have hpv (i : ι) : (p i : H →L[ℂ] H) v = 0 := by
      have hmem : (p i : H →L[ℂ] H) v ∈ U := Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem i (Submodule.le_topologicalClosure _ ⟨v, rfl⟩))
      have h0 : ⟪(p i : H →L[ℂ] H) v, v⟫_ℂ = 0 :=
        inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal' _ _).mp hv _ hmem)
      have hadj : (p i : H →L[ℂ] H).adjoint = (p i : H →L[ℂ] H) :=
        (ContinuousLinearMap.star_eq_adjoint _).symm.trans
          (congrArg Subtype.val (hp i).isSelfAdjoint.star_eq)
      have hsq : ‖(p i : H →L[ℂ] H) v‖ ^ 2 = 0 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left, hadj,
          ← mul_apply_eq_comp, show (p i : H →L[ℂ] H) * (p i : H →L[ℂ] H) =
            ((p i * p i : M) : H →L[ℂ] H) from rfl,
          (hp i).isIdempotentElem.eq, h0, map_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hconst : (fun s : ↥S ↦ (s.1 : H →L[ℂ] H) v) = fun _ ↦ 0 := by
      ext s
      rcases s.2 with ⟨F, hF⟩
      rw [← hF]
      have hcoe : ((∑ i ∈ F, p i : M) : H →L[ℂ] H) = ∑ i ∈ F, (p i : H →L[ℂ] H) :=
        map_sum M.toStarSubalgebra.subtype _ _
      change ((∑ i ∈ F, p i : M) : H →L[ℂ] H) v = 0
      rw [hcoe, sum_apply, Finset.sum_eq_zero fun i _ ↦ hpv i]
    exact tendsto_nhds_unique (hQ_apply v) (hconst ▸ tendsto_const_nhds)
  have hQP : Q = projSupFamily p := by
    apply Subtype.ext
    ext ξ
    let u : H := U.starProjection ξ
    let v : H := ξ - u
    have hu : u ∈ U := Submodule.starProjection_apply_mem U ξ
    have hv : v ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
    have hdecomp : ξ = u + v := (add_sub_cancel u ξ).symm
    have hQu : (Q : H →L[ℂ] H) u = u := hU_le_E hu
    have hQv : (Q : H →L[ℂ] H) v = 0 := hU_orth v hv
    calc (Q : H →L[ℂ] H) ξ = (Q : H →L[ℂ] H) (u + v) := by rw [← hdecomp]
      _ = (Q : H →L[ℂ] H) u + (Q : H →L[ℂ] H) v := map_add _ _ _
      _ = u := by rw [hQu, hQv, add_zero]
      _ = (projSupFamily p : H →L[ℂ] H) ξ := by rw [projSupFamily_def]
  exact hQP ▸ hQ_lub

private lemma isLUB_finset_sum_of_hasSum {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {ι : Type*} {f : ι → A} {s : A} (hf : ∀ i, 0 ≤ f i) (hsum : HasSum f s) :
    IsLUB (Set.range fun F : Finset ι ↦ ∑ i ∈ F, f i) s := by
  classical
  have hsum_t : Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, f i) atTop (𝓝 s) := hsum
  refine ⟨?_, ?_⟩
  · rintro _ ⟨F, rfl⟩
    rw [← sub_nonneg]
    have htend : Tendsto (fun G : Finset ι ↦ ∑ i ∈ G, f i - ∑ i ∈ F, f i) atTop
        (𝓝 (s - ∑ i ∈ F, f i)) := hsum_t.sub tendsto_const_nhds
    refine CStarAlgebra.isClosed_nonneg.mem_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop F] with G hFG
    rw [← Finset.sum_sdiff hFG, add_sub_cancel_right]
    exact Finset.sum_nonneg fun i _ ↦ hf i
  · intro u hu
    rw [← sub_nonneg]
    have htend : Tendsto (fun F : Finset ι ↦ u - ∑ i ∈ F, f i) atTop (𝓝 (u - s)) :=
      (tendsto_const_nhds (x := u)).sub hsum_t
    refine CStarAlgebra.isClosed_nonneg.mem_of_tendsto htend ?_
    filter_upwards with F
    exact sub_nonneg.mpr (hu ⟨F, rfl⟩)

private lemma exists_abelian_vna_of_commutative_subalgebra {M : VonNeumannAlgebra H}
    (B : NonUnitalStarSubalgebra ℂ M) [IsMulCommutative B] :
    ∃ (C : VonNeumannAlgebra H) (hCM : C ≤ M) (liftC : B →⋆ₙₐ[ℂ] C),
      C.IsAbelian ∧ Isometry liftC ∧ ∀ b : B, VonNeumannAlgebra.inclusion hCM (liftC b) = b := by
  let S : Set (H →L[ℂ] H) := Set.range fun b : B ↦ ((b : M) : H →L[ℂ] H)
  let C : VonNeumannAlgebra H := VonNeumannAlgebra.adjoin S
  have hCM : C ≤ M := VonNeumannAlgebra.adjoin_le_iff.mpr <| by
    rintro _ ⟨b, rfl⟩; exact b.1.2
  have hC_ab : C.IsAbelian := by
    rw [VonNeumannAlgebra.isAbelian_iff, VonNeumannAlgebra.adjoin_le_iff]
    rintro _ ⟨b₁, rfl⟩
    rw [VonNeumannAlgebra.coe_commutant_adjoin, Set.mem_centralizer_iff]
    rintro y (⟨b₂, rfl⟩ | hy)
    · have hcomm : b₂ * b₁ = b₁ * b₂ := IsMulCommutative.is_comm.comm b₂ b₁
      simpa using congrArg (fun z : B ↦ ((z : M) : H →L[ℂ] H)) hcomm
    · rw [Set.mem_star] at hy
      rcases hy with ⟨b₂, hb₂⟩
      have hcomm : star b₂ * b₁ = b₁ * star b₂ := IsMulCommutative.is_comm.comm (star b₂) b₁
      have hcoe := congrArg (fun z : B ↦ ((z : M) : H →L[ℂ] H)) hcomm
      have hy_eq : y = ((star b₂ : B) : M) := (star_star y).symm.trans (congrArg star hb₂).symm
      simpa [hy_eq] using hcoe
  let liftC : B →⋆ₙₐ[ℂ] C :=
    { toFun := fun b ↦ ⟨((b : M) : H →L[ℂ] H), VonNeumannAlgebra.subset_adjoin S ⟨b, rfl⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  have hiso : Isometry liftC := Isometry.of_dist_eq fun _ _ ↦ rfl
  exact ⟨C, hCM, liftC, hC_ab, hiso, fun _ ↦ Subtype.ext rfl⟩

private lemma exists_abelian_vna_of_orth_proj {M : VonNeumannAlgebra H} {ι : Type*}
    (p : ι → M) (hp : ∀ i, IsStarProjection (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    ∃ (C : VonNeumannAlgebra H) (hCM : C ≤ M) (pC : ι → C),
      C.IsAbelian ∧ (∀ i, IsStarProjection (pC i)) ∧ (∀ i j, i ≠ j → pC i * pC j = 0) ∧
      (∀ i, VonNeumannAlgebra.inclusion hCM (pC i) = p i) ∧
      VonNeumannAlgebra.inclusion hCM (projSupFamily pC) = projSupFamily p := by
  let S : Set (H →L[ℂ] H) := Set.range fun i ↦ (p i : H →L[ℂ] H)
  let C : VonNeumannAlgebra H := VonNeumannAlgebra.adjoin S
  have hCM : C ≤ M := VonNeumannAlgebra.adjoin_le_iff.mpr <| by
    rintro _ ⟨i, rfl⟩; exact (p i).2
  have hC_ab : C.IsAbelian := by
    rw [VonNeumannAlgebra.isAbelian_iff, VonNeumannAlgebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [VonNeumannAlgebra.coe_commutant_adjoin, Set.mem_centralizer_iff]
    rintro y (⟨j, rfl⟩ | hy)
    · by_cases hij : j = i
      · subst hij; rfl
      · have h1 := congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (horth j i hij)
        have h2 := congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (horth i j (Ne.symm hij))
        exact h1.trans h2.symm
    · rw [Set.mem_star] at hy
      rcases hy with ⟨j, hj⟩
      have hy_eq : y = (p j : H →L[ℂ] H) :=
        ((star_star y).symm.trans (congrArg star hj).symm).trans
          (congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (hp j).isSelfAdjoint.star_eq)
      rw [hy_eq]
      by_cases hij : j = i
      · subst hij; rfl
      · have h1 := congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (horth j i hij)
        have h2 := congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (horth i j (Ne.symm hij))
        exact h1.trans h2.symm
  let pC : ι → C := fun i ↦ ⟨(p i : H →L[ℂ] H), VonNeumannAlgebra.subset_adjoin S ⟨i, rfl⟩⟩
  have hpC (i : ι) : IsStarProjection (pC i) :=
    ⟨Subtype.ext (congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (hp i).isIdempotentElem.eq),
     Subtype.ext (congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (hp i).isSelfAdjoint.star_eq)⟩
  have horthC (i j : ι) (hij : i ≠ j) : pC i * pC j = 0 :=
    Subtype.ext (congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (horth i j hij))
  have hsup : VonNeumannAlgebra.inclusion hCM (projSupFamily pC) = projSupFamily p := by
    apply Subtype.ext
    change ((projSupFamily pC : C) : H →L[ℂ] H) = (projSupFamily p : H →L[ℂ] H)
    rw [projSupFamily_def, projSupFamily_def]
  exact ⟨C, hCM, pC, hC_ab, hpC, horthC, fun _ ↦ Subtype.ext rfl, hsup⟩

end Helpers

/-! ### Normality via Complete Additivity and Spectral Recovery -/

section WStarNormality

/-- **Normality vs. complete additivity and spectral recovery (`cnw.tex:389-401`)**: for a weight
`φ` on a concrete von Neumann algebra `M : VonNeumannAlgebra H`, the following are equivalent:
1. `φ` is normal (preserves directed suprema of bounded monotone nets in `M₊`);
2. `φ` is completely additive on projections and norm lower semicontinuous on `M₊`;
3. `φ` is completely additive on projections and satisfies the spectral finite-spectrum recovery
   property `(FS_c)`. -/
theorem wstar_normal_tfae_of_completelyAdditive {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    {φ : M → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight M φ) :
    [ M.PreservesDirectedSuprema φ,
      IsCompletelyAdditiveOnProjections M φ ∧ CStarAlgebra.IsNormLowerSemicontinuous M φ,
      IsCompletelyAdditiveOnProjections M φ ∧ HasSpectralFiniteRecovery M φ ].TFAE := by
  tfae_have 1 → 2 := by
    intro hnorm
    refine ⟨?_, ?_⟩
    · intro ι p hp horth
      classical
      let q : Finset ι → M := fun F ↦ ∑ i ∈ F, p i
      have hpos : ∀ s ∈ Set.range q, 0 ≤ s := by
        rintro _ ⟨F, rfl⟩
        exact (isStarProjection_finset_sum F p (fun i _ ↦ hp i)
          (fun i _ j _ hij ↦ horth i j hij)).nonneg
      have hdir := directedOn_finset_sum p fun i ↦ (hp i).nonneg
      have hlub := isLUB_finset_sum_projSupFamily p hp horth
      have hsup := hnorm (Set.range q) (projSupFamily p) ⟨q ∅, ∅, rfl⟩ hpos hdir hlub
      rw [hsup, iSup_range', tsum_eq_iSup_sum]
      refine iSup_congr fun F ↦ ?_
      exact hφ.map_sum F p fun i _ ↦ (hp i).nonneg
    · refine (cor_spectral_recovery_lsc_cstar hφ).mpr fun a ha ↦ le_antisymm ?_ (iSup_le fun ε ↦ ?_)
      · let x : ℕ → M := fun n ↦ cfcₙ (fun t : ℝ ↦ (t - ((n : ℝ) + 1)⁻¹)⁺) a
        have hx_pos (n : ℕ) : 0 ≤ x n := cfcₙ_nonneg fun _ _ ↦ posPart_nonneg _
        have hx_le (n : ℕ) : x n ≤ a := by
          dsimp only [x]
          nth_rw 2 [← cfcₙ_id ℝ a ha.isSelfAdjoint]
          refine cfcₙ_mono (fun t ht ↦ ?_) (continuous_posPart.comp
            (continuous_sub_right _)).continuousOn continuousOn_id
            (by simp [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]) rfl
          rw [posPart_def]
          exact max_le (sub_le_self t (by positivity)) (quasispectrum_nonneg_of_nonneg a ha t ht)
        have hx_mono : Monotone x := fun m n hmn ↦ by
          refine cfcₙ_mono (fun t _ ↦ ?_)
            (continuous_posPart.comp (continuous_sub_right _)).continuousOn
            (continuous_posPart.comp (continuous_sub_right _)).continuousOn
            (by simp [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)])
            (by simp [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)])
          refine max_le_max (sub_le_sub_left ?_ t) le_rfl
          exact inv_anti₀ (by positivity) (by gcongr)
        have hx_lim : Tendsto x atTop (𝓝 a) := by
          have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
          have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
              (Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity))
          exact (CStarAlgebra.tendsto_posPart_sub ha).comp hinv
        have hlub : IsLUB (Set.range x) a := by
          refine ⟨by rintro _ ⟨n, rfl⟩; exact hx_le n, fun u hu ↦ ?_⟩
          rw [← sub_nonneg]
          have hcl : IsClosed {z : M | 0 ≤ z} := CStarAlgebra.isClosed_nonneg
          exact hcl.mem_of_tendsto ((tendsto_const_nhds (x := u)).sub hx_lim)
            (Eventually.of_forall fun n ↦ sub_nonneg.mpr (hu ⟨n, rfl⟩))
        rw [hnorm.map_isLUB_range x a hx_pos hx_mono hlub]
        exact iSup_le fun n ↦ le_iSup (fun ε : {ε : ℝ // 0 < ε} ↦
          φ (cfcₙ (fun t : ℝ ↦ (t - ε.1)⁺) a)) ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
      · have hnn : 0 ≤ cfcₙ (fun t : ℝ ↦ (t - ε.1)⁺) a := cfcₙ_nonneg fun _ _ ↦ posPart_nonneg _
        have hle : cfcₙ (fun t : ℝ ↦ (t - ε.1)⁺) a ≤ a := by
          nth_rw 2 [← cfcₙ_id ℝ a ha.isSelfAdjoint]
          refine cfcₙ_mono (fun t ht ↦ ?_) (continuous_posPart.comp
            (continuous_sub_right ε.1)).continuousOn continuousOn_id (by simp [ε.2.le]) rfl
          rw [posPart_def]
          exact max_le (sub_le_self t ε.2.le) (quasispectrum_nonneg_of_nonneg a ha t ht)
        exact hφ.mono hnn hle
  tfae_have 2 ↔ 3 := and_congr_right' ((cor_spectral_recovery_lsc_vna M hφ).out 1 3)
  tfae_have 2 → 1 := fun ⟨hadd, hlsc⟩ ↦
    preservesDirectedSuprema_of_completelyAdditive_of_lsc hφ hadd hlsc
  tfae_finish

/-! ### Solution to Haagerup's Second Problem and Theorem W* -/

/-- **Haagerup's second problem (`cnw.tex:551-555`)**: a weight `φ` on a concrete von Neumann
algebra `M : VonNeumannAlgebra H` whose restriction to every abelian von Neumann subalgebra
`C ≤ M` preserves directed suprema is globally normal on `M`. -/
theorem cor_haagerup_second_problem {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    {φ : M → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight M φ)
    (hcomm : ∀ (C : VonNeumannAlgebra H) (hCM : C ≤ M), C.IsAbelian →
      C.PreservesDirectedSuprema (fun c : C ↦ φ (VonNeumannAlgebra.inclusion hCM c))) :
    M.PreservesDirectedSuprema φ := by
  have hiff := (wstar_normal_tfae_of_completelyAdditive M hφ).out 2 1
  refine hiff.mp ⟨?_, ?_⟩
  · intro ι p hp horth
    classical
    obtain ⟨C, hCM, pC, hC_ab, hpC, horthC, hpC_eq, hsup_eq⟩ :=
      exists_abelian_vna_of_orth_proj p hp horth
    let q : Finset ι → C := fun F ↦ ∑ i ∈ F, pC i
    have hpos : ∀ s ∈ Set.range q, 0 ≤ s := by
      rintro _ ⟨F, rfl⟩
      exact (isStarProjection_finset_sum F pC (fun i _ ↦ hpC i)
        (fun i _ j _ hij ↦ horthC i j hij)).nonneg
    have hdir := directedOn_finset_sum pC fun i ↦ (hpC i).nonneg
    have hlub := isLUB_finset_sum_projSupFamily pC hpC horthC
    have hpres := hcomm C hCM hC_ab (Set.range q) (projSupFamily pC) ⟨q ∅, ∅, rfl⟩ hpos hdir hlub
    dsimp only at hpres
    rw [hsup_eq] at hpres
    rw [hpres, iSup_range' (fun c : C ↦ φ (VonNeumannAlgebra.inclusion hCM c)) q, tsum_eq_iSup_sum]
    refine iSup_congr fun F ↦ ?_
    have hcoe : VonNeumannAlgebra.inclusion hCM (q F) = ∑ i ∈ F, p i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hpC_eq i
    rw [hcoe]
    exact hφ.map_sum F p fun i _ ↦ (hp i).nonneg
  · have hiff_cs := (theorem_cstar_tfae hφ).out 1 3
    refine hiff_cs.mp ?_
    intro B _ _ ι f s hf hs hsum
    classical
    obtain ⟨C, hCM, liftC, hC_ab, hiso, hinc⟩ := exists_abelian_vna_of_commutative_subalgebra B
    have hfC (i : ι) : 0 ≤ liftC (f i) := Subtype.coe_le_coe.mp <| by
      have heq : ((liftC (f i) : C) : H →L[ℂ] H) = ((f i : M) : H →L[ℂ] H) :=
        congrArg (fun z : M ↦ (z : H →L[ℂ] H)) (hinc (f i))
      rw [ZeroMemClass.coe_zero, heq]
      exact Subtype.coe_le_coe.mpr (Subtype.coe_le_coe.mpr (hf i))
    have hsumC : HasSum (fun i ↦ liftC (f i)) (liftC s) :=
      hsum.map liftC.toAddMonoidHom hiso.continuous
    let q : Finset ι → C := fun F ↦ ∑ i ∈ F, liftC (f i)
    have hpos : ∀ c ∈ Set.range q, 0 ≤ c := by
      rintro _ ⟨F, rfl⟩
      exact Finset.sum_nonneg fun i _ ↦ hfC i
    have hdir := directedOn_finset_sum (fun i ↦ liftC (f i)) hfC
    have hlub := isLUB_finset_sum_of_hasSum hfC hsumC
    have hpres := hcomm C hCM hC_ab (Set.range q) (liftC s) ⟨q ∅, ∅, rfl⟩ hpos hdir hlub
    dsimp only at hpres ⊢
    rw [hinc s] at hpres
    rw [hpres, iSup_range' (fun c : C ↦ φ (VonNeumannAlgebra.inclusion hCM c)) q, tsum_eq_iSup_sum]
    refine iSup_congr fun F ↦ ?_
    have hcoe : VonNeumannAlgebra.inclusion hCM (q F) = ∑ i ∈ F, (f i : M) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hinc (f i)
    rw [hcoe]
    exact hφ.map_sum F (fun i ↦ (f i : M)) fun i _ ↦ Subtype.coe_le_coe.mpr (hf i)

/-- **`Theorem: W*` (`cnw.tex:55-65`)**: for any weight `φ` on a concrete von Neumann algebra
`M : VonNeumannAlgebra H`, the following are equivalent:
1. `φ` preserves $\sigma$-weakly convergent positive sums on commutative von Neumann subalgebras;
2. `φ` preserves $\sigma$-weakly convergent positive sums globally;
3. `φ` is normal (preserves directed suprema in `M₊`);
4. `φ` is $\sigma$-weakly lower semicontinuous on `M₊`;
5. `φ` is the pointwise supremum on `M₊` of dominated normal positive linear functionals. -/
theorem theorem_wstar_tfae {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    {φ : M → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight M φ) :
    [ PreservesCommutativeUltraweakSums M φ,
      PreservesUltraweakSums M φ,
      M.PreservesDirectedSuprema φ,
      M.IsSigmaWeaklyLowerSemicontinuous φ,
      IsSupOfNormalPositiveFunctionals M φ ].TFAE := by
  tfae_have 5 → 4 := by
    intro hsup
    rw [VonNeumannAlgebra.isSigmaWeaklyLowerSemicontinuous_iff]
    have heq : (fun x : {y : Ultraweak M // 0 ≤ y.toElem} ↦ φ x.1.toElem) =
        fun x : {y : Ultraweak M // 0 ≤ y.toElem} ↦
          ⨆ (ω : {ω : NormalPositiveFunctional M //
            ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}),
            ENNReal.ofReal (ω.1 x.1.toElem).re := by
      ext ⟨x, hx⟩
      exact hsup x.toElem hx
    rw [heq]
    refine lowerSemicontinuous_iSup fun ω ↦ Continuous.lowerSemicontinuous ?_
    exact ENNReal.continuous_ofReal.comp
      (Complex.continuous_re.comp (ω.1.isUltraweakContinuous.comp continuous_subtype_val))
  tfae_have 4 → 2 := by
    classical
    intro hlsc ι f s hf hs hsum
    let g : Finset ι → M := fun F ↦ ∑ i ∈ F, f i
    have hofElem_sum (F : Finset ι) :
        Ultraweak.ofElem (g F) = ∑ i ∈ F, Ultraweak.ofElem (f i) := by
      induction F using Finset.induction_on with
      | empty => rfl
      | @insert i F hi ih =>
        dsimp [g] at ih ⊢
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
        rfl
    have hsum_t : Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, Ultraweak.ofElem (f i)) atTop
        (𝓝 (Ultraweak.ofElem s)) := hsum
    have htend : Tendsto (fun F : Finset ι ↦ Ultraweak.ofElem (g F)) atTop
        (𝓝 (Ultraweak.ofElem s)) := hsum_t.congr fun F ↦ (hofElem_sum F).symm
    have hlim := hlsc.le_liminf g s (fun F ↦ Finset.sum_nonneg fun i _ ↦ hf i) hs htend
    refine le_antisymm ?_ ?_
    · refine hlim.trans (liminf_le_of_frequently_le (Frequently.of_forall fun F ↦ ?_))
      rw [show φ (g F) = ∑ i ∈ F, φ (f i) from hφ.map_sum F f fun i _ ↦ hf i]
      exact sum_le_tsum F
    · rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      rw [← hφ.map_sum F f fun i _ ↦ hf i]
      exact hφ.mono (Finset.sum_nonneg fun i _ ↦ hf i) (finset_sum_le_of_hasSum_ultraweak hf hsum F)
  tfae_have 2 → 1 := PreservesUltraweakSums.preservesCommutativeUltraweakSums
  tfae_have 1 → 3 := by
    intro hcomm_uw
    have hiff := (wstar_normal_tfae_of_completelyAdditive M hφ).out 2 1
    refine hiff.mp ⟨?_, ?_⟩
    · intro ι p hp horth
      classical
      obtain ⟨C, hCM, pC, hC_ab, hpC, horthC, hpC_eq, hsup_eq⟩ :=
        exists_abelian_vna_of_orth_proj p hp horth
      let q : Finset ι → C := fun F ↦ ∑ i ∈ F, pC i
      have hpos : ∀ c ∈ Set.range q, 0 ≤ c := by
        rintro _ ⟨F, rfl⟩
        exact (isStarProjection_finset_sum F pC (fun i _ ↦ hpC i)
          (fun i _ j _ hij ↦ horthC i j hij)).nonneg
      have hdir := directedOn_finset_sum pC fun i ↦ (hpC i).nonneg
      have hlub := isLUB_finset_sum_projSupFamily pC hpC horthC
      have hne : (Set.range q).Nonempty := ⟨q ∅, ∅, rfl⟩
      have huw := VonNeumannAlgebra.tendsto_ultraweak_of_isLUB_directedOn hne
        (fun c hc ↦ (hpos c hc).isSelfAdjoint) hdir hlub
      have : Nonempty ↥(Set.range q) := hne.coe_sort
      have : IsDirected ↥(Set.range q) (· ≤ ·) := ⟨fun a b ↦ by
        obtain ⟨c, hc, ha, hb⟩ := hdir a.1 a.2 b.1 b.2
        exact ⟨⟨c, hc⟩, ha, hb⟩⟩
      let idx : Finset ι → ↥(Set.range q) := fun F ↦ ⟨q F, F, rfl⟩
      have hidx : Tendsto idx atTop atTop := by
        rw [tendsto_atTop_atTop]
        rintro ⟨_, F₀, rfl⟩
        refine ⟨F₀, fun F hF ↦ ?_⟩
        exact Finset.sum_le_sum_of_subset_of_nonneg hF fun i _ _ ↦ (hpC i).nonneg
      have hsumC :
          HasSum (fun i ↦ Ultraweak.ofElem (pC i)) (Ultraweak.ofElem (projSupFamily pC)) := by
        change Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, Ultraweak.ofElem (pC i)) atTop
          (𝓝 (Ultraweak.ofElem (projSupFamily pC)))
        refine (huw.comp hidx).congr fun F ↦ ?_
        induction F using Finset.induction_on with
        | empty => rfl
        | @insert i F hi ih =>
          dsimp [idx, q] at ih ⊢
          rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
          rfl
      have heq := hcomm_uw C hCM hC_ab pC (projSupFamily pC)
        (fun i ↦ (hpC i).nonneg) (isStarProjection_projSupFamily pC).nonneg hsumC
      dsimp only at heq
      rw [hsup_eq] at heq
      simpa only [hpC_eq] using heq
    · have hiff_cs := (theorem_cstar_tfae hφ).out 1 3
      refine hiff_cs.mp ?_
      intro B _ _ ι f s hf hs hsum
      obtain ⟨C, hCM, liftC, hC_ab, hiso, hinc⟩ := exists_abelian_vna_of_commutative_subalgebra B
      have hsumC : HasSum (fun i ↦ liftC (f i)) (liftC s) :=
        hsum.map liftC.toAddMonoidHom hiso.continuous
      let toUW : C →+ Ultraweak C :=
        { toFun := Ultraweak.ofElem
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      have hsum_uw :
          HasSum (fun i ↦ Ultraweak.ofElem (liftC (f i))) (Ultraweak.ofElem (liftC s)) :=
        hsumC.map toUW (continuous_ultraweak_ofElem C)
      have hfC (i : ι) : 0 ≤ liftC (f i) := Subtype.coe_le_coe.mp <| by
        have heq : ((liftC (f i) : C) : H →L[ℂ] H) = ((f i : M) : H →L[ℂ] H) :=
          congrArg (fun z : M ↦ (z : H →L[ℂ] H)) (hinc (f i))
        rw [ZeroMemClass.coe_zero, heq]
        exact Subtype.coe_le_coe.mpr (Subtype.coe_le_coe.mpr (hf i))
      have hsC : 0 ≤ liftC s := Subtype.coe_le_coe.mp <| by
        have heq : ((liftC s : C) : H →L[ℂ] H) = ((s : M) : H →L[ℂ] H) :=
          congrArg (fun z : M ↦ (z : H →L[ℂ] H)) (hinc s)
        rw [ZeroMemClass.coe_zero, heq]
        exact Subtype.coe_le_coe.mpr (Subtype.coe_le_coe.mpr hs)
      have heq := hcomm_uw C hCM hC_ab (fun i ↦ liftC (f i)) (liftC s) hfC hsC hsum_uw
      dsimp only at heq
      simpa only [hinc] using heq
  tfae_have 3 → 5 := by
    intro hnorm
    obtain ⟨hadd, hlsc⟩ := ((wstar_normal_tfae_of_completelyAdditive M hφ).out 1 2).mp hnorm
    exact isSupOfNormalPositiveFunctionals_of_completelyAdditive_of_lsc hφ hadd hlsc
  tfae_finish

end WStarNormality

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity witness on the non-abelian algebra
`M := (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))`: the vector weight
`φ := vectorWeight M (EuclideanSpace.single 0 (1 : ℂ))` is a nontrivial weight (`φ 1 = 1`)
satisfying all equivalent conditions of `wstar_normal_tfae_of_completelyAdditive` and
`theorem_wstar_tfae`. -/
theorem nonAbelian_vectorWeight_witness :
    let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
    let φ : M → ℝ≥0∞ := VonNeumannAlgebra.vectorWeight M (EuclideanSpace.single 0 (1 : ℂ))
    ¬ M.IsAbelian ∧ CStarAlgebra.IsWeight M φ ∧ φ 1 = 1 ∧
      PreservesCommutativeUltraweakSums M φ ∧ PreservesUltraweakSums M φ ∧
      M.PreservesDirectedSuprema φ ∧ M.IsSigmaWeaklyLowerSemicontinuous φ ∧
      IsSupOfNormalPositiveFunctionals M φ ∧ IsCompletelyAdditiveOnProjections M φ ∧
      CStarAlgebra.IsNormLowerSemicontinuous M φ ∧ HasSpectralFiniteRecovery M φ := by
  intro M φ
  have hM : ¬ M.IsAbelian := VonNeumannAlgebra.not_isAbelian_top_fin_two
  have hφ_vn : M.IsWeight φ :=
    VonNeumannAlgebra.isWeight_vectorWeight M (EuclideanSpace.single 0 (1 : ℂ))
  have hφ : CStarAlgebra.IsWeight M φ := by
    rw [CStarAlgebra.isWeight_iff]
    exact (VonNeumannAlgebra.isWeight_iff.mp hφ_vn)
  have hφ1 : φ 1 = 1 := by
    dsimp [φ]
    rw [VonNeumannAlgebra.vectorWeight_apply_of_nonneg (zero_le_one : (0 : M) ≤ 1)]
    simp
  have hnorm : M.PreservesDirectedSuprema φ :=
    VonNeumannAlgebra.preservesDirectedSuprema_vectorWeight M (EuclideanSpace.single 0 (1 : ℂ))
  have htfae1 := wstar_normal_tfae_of_completelyAdditive M hφ
  have htfae2 := theorem_wstar_tfae M hφ
  have hadd_lsc := (htfae1.out 1 2).mp hnorm
  have hfs := (htfae1.out 1 3).mp hnorm
  have hcomm_uw := (htfae2.out 3 1).mp hnorm
  have huw := (htfae2.out 3 2).mp hnorm
  have hlsc_uw := (htfae2.out 3 4).mp hnorm
  have hsup := (htfae2.out 3 5).mp hnorm
  exact ⟨hM, hφ, hφ1, hcomm_uw, huw, hnorm, hlsc_uw, hsup, hadd_lsc.1, hadd_lsc.2, hfs.2⟩

/-- Non-vacuity witness for `cor_haagerup_second_problem`: on the non-abelian von Neumann algebra
`M := (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))`, the vector weight
`φ := vectorWeight M (EuclideanSpace.single 0 (1 : ℂ))` satisfies `CStarAlgebra.IsWeight M φ`,
`φ 1 = 1`, and the commutative normality hypothesis of `cor_haagerup_second_problem`. -/
theorem nonAbelian_haagerup_hypotheses_witness :
    let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
    let φ : M → ℝ≥0∞ := VonNeumannAlgebra.vectorWeight M (EuclideanSpace.single 0 (1 : ℂ))
    ¬ M.IsAbelian ∧ CStarAlgebra.IsWeight M φ ∧ φ 1 = 1 ∧
      ∀ (C : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) (hCM : C ≤ M), C.IsAbelian →
        C.PreservesDirectedSuprema (fun c : C ↦ φ (VonNeumannAlgebra.inclusion hCM c)) := by
  intro M φ
  obtain ⟨hM, hφ, hφ1, _, _, _, _, _, _, _, _⟩ := nonAbelian_vectorWeight_witness
  refine ⟨hM, hφ, hφ1, fun C hCM _ S x hne hpos hdir hlub ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := id hne
  have hx0 : 0 ≤ x := (hpos s₀ hs₀).trans (hlub.1 hs₀)
  have h1 := VonNeumannAlgebra.preservesDirectedSuprema_vectorWeight C
    (EuclideanSpace.single 0 (1 : ℂ)) S x hne hpos hdir hlub
  have heq_on {y : C} (hy : 0 ≤ y) :
      φ (VonNeumannAlgebra.inclusion hCM y) =
        VonNeumannAlgebra.vectorWeight C (EuclideanSpace.single 0 (1 : ℂ)) y := by
    have hym : 0 ≤ VonNeumannAlgebra.inclusion hCM y :=
      Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hy)
    dsimp [φ]
    rw [VonNeumannAlgebra.vectorWeight_apply_of_nonneg hym,
      VonNeumannAlgebra.vectorWeight_apply_of_nonneg hy]
    rfl
  dsimp only
  rw [heq_on hx0, h1]
  exact iSup_congr fun s ↦ (heq_on (hpos s.1 s.2)).symm

end NonVacuity

end Papers.arxiv_2610_35774
