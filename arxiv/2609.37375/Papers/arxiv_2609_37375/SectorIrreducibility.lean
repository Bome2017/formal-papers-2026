module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import Papers.arxiv_2609_37375.QuasiLocalAlgebra

/-!
# Sector Representations, Cyclicity, and Topological Irreducibility

This module defines the sector representation `sectorRep R` of the quasi-local $C^*$-algebra
`quasiLocalAlgebra H` on the incomplete tensor product sector `sectorSubspace R` and proves that
every nonzero vector in $\mathcal{H}_R$ is cyclic, establishing topological irreducibility of
`sectorRep R` for Section 4.1 (`\label{subsec:KvN}`, Theorem 4.2 `\label{thm:KvN}`) of Andrew
Lesniewski, *"Consistent histories and the ultrametric on infinite tensor products of Hilbert
spaces"* (`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `sectorRep`, `coe_sectorRep_apply`, `sectorVec`, `coe_sectorVec`, `norm_sectorVec`: restriction
  of $\mathfrak{A}$ to $\mathcal{H}_R$ and its canonical product-vector generator.
* `sectorProductEl`, `dense_span_sectorProductVec`, `tendsto_spliceRecordSeq_infiniteProductVec`:
  density of strong-equivalence product vectors inside `sectorSubspace R` and convergence of
  spliced product sequences.
* `sectorRep_denseRange_sectorVec`, `sectorRep_denseRange_of_ne_zero`, `sectorRep_isIrreducible`:
  cyclicity of every nonzero vector and topological irreducibility of `sectorRep R`.

## Source correspondence

* Section 4.1, Definition 4.1, and Theorem 4.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter
open scoped Real NNReal ENNReal ComplexInnerProductSpace BigOperators Topology TensorProduct lp

universe u

section SectorIrreducibility

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section SectorGNS

variable [CompleteSpace H]

private noncomputable def sectorRepMap (R : RecordSeq H) (A : quasiLocalAlgebra H) :
    sectorSubspace R →L[ℂ] sectorSubspace R :=
  ContinuousLinearMap.codRestrict (A.1.comp (sectorSubspace R).subtypeL) (sectorSubspace R)
    fun ⟨_, hΦ⟩ => quasiLocalAlgebra_mapsTo_sectorSubspace R A.2 hΦ

@[simp] private theorem coe_sectorRepMap_apply (R : RecordSeq H) (A : quasiLocalAlgebra H)
    (Φ : sectorSubspace R) :
    ((sectorRepMap R A Φ : InfiniteTensorSpace H)) = A.1 (Φ : InfiniteTensorSpace H) := rfl

/-- Restriction of the quasi-local $C^*$-algebra $\mathfrak{A}$ to an invariant sector subspace
$\mathcal{H}_R$, yielding a unital $*$-representation on `sectorSubspace R`. -/
noncomputable def sectorRep (R : RecordSeq H) :
    quasiLocalAlgebra H →⋆ₐ[ℂ] (sectorSubspace R →L[ℂ] sectorSubspace R) where
  toFun := sectorRepMap R
  map_one' := by ext ⟨Φ, hΦ⟩; rfl
  map_mul' A₁ A₂ := by ext ⟨Φ, hΦ⟩; rfl
  map_zero' := by ext ⟨Φ, hΦ⟩; rfl
  map_add' A₁ A₂ := by ext ⟨Φ, hΦ⟩; rfl
  commutes' z := by
    refine ContinuousLinearMap.ext fun ⟨Φ, hΦ⟩ => Subtype.ext ?_
    change ((algebraMap ℂ (quasiLocalAlgebra H) z : quasiLocalAlgebra H).1 Φ) =
      ((algebraMap ℂ (sectorSubspace R →L[ℂ] sectorSubspace R) z) ⟨Φ, hΦ⟩ : InfiniteTensorSpace H)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' A := by
    refine ContinuousLinearMap.ext fun ⟨Φ, hΦ⟩ => ext_inner_left ℂ fun Ψ => ?_
    have hL :
        ⟪Ψ, sectorRepMap R (star A) ⟨Φ, hΦ⟩⟫ = ⟪(Ψ : InfiniteTensorSpace H), (star A.1) Φ⟫ :=
      rfl
    have hR : ⟪Ψ, (star (sectorRepMap R A)) ⟨Φ, hΦ⟩⟫ = ⟪sectorRepMap R A Ψ, ⟨Φ, hΦ⟩⟫ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hR' : ⟪sectorRepMap R A Ψ, (⟨Φ, hΦ⟩ : sectorSubspace R)⟫ =
        ⟪A.1 (Ψ : InfiniteTensorSpace H), Φ⟫ := rfl
    have hA : ⟪(Ψ : InfiniteTensorSpace H), (star A.1) Φ⟫ =
        ⟪A.1 (Ψ : InfiniteTensorSpace H), Φ⟫ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact hL.trans (hA.trans (hR'.symm.trans hR.symm))

@[simp] theorem coe_sectorRep_apply (R : RecordSeq H) (A : quasiLocalAlgebra H)
    (Φ : sectorSubspace R) :
    ((sectorRep R A Φ : InfiniteTensorSpace H)) = A.1 (Φ : InfiniteTensorSpace H) := by
  rfl

/-- The canonical unit vector representative $\bigotimes_m r_m \in \mathcal{H}_R$. -/
noncomputable def sectorVec (R : RecordSeq H) : sectorSubspace R :=
  ⟨infiniteProductVec R, infiniteProductVec_mem_sectorSubspace R⟩

omit [CompleteSpace H] in
@[simp] theorem coe_sectorVec (R : RecordSeq H) :
    (sectorVec R : InfiniteTensorSpace H) = infiniteProductVec R := by
  unfold sectorVec; rfl

omit [CompleteSpace H] in
theorem norm_sectorVec (R : RecordSeq H) : ‖sectorVec R‖ = 1 :=
  norm_infiniteProductVec R

/-- The product vector $\bigotimes_m r'_m$ viewed inside `sectorSubspace R` when $R' \sim R$. -/
noncomputable def sectorProductEl (R : RecordSeq H) {R' : RecordSeq H}
    (hR' : StrongEquiv R' R) : sectorSubspace R :=
  ⟨infiniteProductVec R', infiniteProductVec_mem_sectorSubspace_of_strongEquiv hR'⟩

omit [CompleteSpace H] in
@[simp] theorem coe_sectorProductEl (R : RecordSeq H) {R' : RecordSeq H}
    (hR' : StrongEquiv R' R) :
    (sectorProductEl R hR' : InfiniteTensorSpace H) = infiniteProductVec R' := by
  unfold sectorProductEl; rfl

omit [CompleteSpace H] in
/-- The linear span of product vectors $\bigotimes_m r'_m$ with $R' \sim R$ is dense in
`sectorSubspace R`. -/
theorem dense_span_sectorProductVec (R : RecordSeq H) :
    Dense (Submodule.span ℂ {x : sectorSubspace R |
      ∃ (R' : RecordSeq H) (hR' : StrongEquiv R' R),
        sectorProductEl R hR' = x} : Set (sectorSubspace R)) := by
  classical
  let T : Submodule ℂ (sectorSubspace R) :=
    Submodule.span ℂ {x : sectorSubspace R |
      ∃ (R' : RecordSeq H) (hR' : StrongEquiv R' R), sectorProductEl R hR' = x}
  rw [Metric.dense_iff]; intro x ε hε
  let S : Submodule ℂ (InfiniteTensorSpace H) :=
    Submodule.span ℂ {Φ | ∃ R', StrongEquiv R' R ∧ infiniteProductVec R' = Φ}
  have hxS : (x : InfiniteTensorSpace H) ∈ S.topologicalClosure := by
    have hmem := x.2
    rwa [← sectorSubspace_def]
  have hxcl : (x : InfiniteTensorSpace H) ∈ closure (S : Set (InfiniteTensorSpace H)) := by
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hxS
  rcases Metric.mem_closure_iff.mp hxcl ε hε with ⟨y, hyS, hxy⟩
  have hind : ∀ (z : InfiniteTensorSpace H), z ∈ S →
      ∃ hzm : z ∈ sectorSubspace R, (⟨z, hzm⟩ : sectorSubspace R) ∈ T := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨R', hR', rfl⟩
      exact ⟨infiniteProductVec_mem_sectorSubspace_of_strongEquiv hR',
        Submodule.subset_span ⟨R', hR', rfl⟩⟩
    | zero => exact ⟨(sectorSubspace R).zero_mem, T.zero_mem⟩
    | add a b _ _ iha ihb =>
      rcases iha with ⟨haM, haT⟩; rcases ihb with ⟨hbM, hbT⟩
      exact ⟨(sectorSubspace R).add_mem haM hbM, T.add_mem haT hbT⟩
    | smul c a _ iha =>
      rcases iha with ⟨haM, haT⟩
      exact ⟨(sectorSubspace R).smul_mem c haM, T.smul_mem c haT⟩
  rcases hind y hyS with ⟨hyM, hyT⟩
  refine ⟨⟨y, hyM⟩, ?_, hyT⟩
  rw [Metric.mem_ball, dist_comm]
  exact hxy

omit [CompleteSpace H] in
/-- For $R_2 \sim R_1$, the spliced product vectors `infiniteProductVec (spliceRecordSeq R₁ R₂ N)`
converge in norm to `infiniteProductVec R₁` as $N \to \infty$. -/
theorem tendsto_spliceRecordSeq_infiniteProductVec {R₁ R₂ : RecordSeq H}
    (h : StrongEquiv R₂ R₁) :
    Tendsto (fun N => infiniteProductVec (spliceRecordSeq R₁ R₂ N)) atTop
      (𝓝 (infiniteProductVec R₁)) := by
  have hbound : ∀ N,
      ‖infiniteProductVec (spliceRecordSeq R₁ R₂ N) - infiniteProductVec R₁‖ ^ 2 ≤
        2 * ∑' k : ℕ, ‖(1 : ℂ) - ⟪R₂.vec (k + N), R₁.vec (k + N)⟫‖ := by
    intro N
    let S := spliceRecordSeq R₁ R₂ N
    have hSR₁ : StrongEquiv S R₁ := strongEquiv_trans (strongEquiv_spliceRecordSeq R₁ R₂ N) h
    have hsq : ‖infiniteProductVec S - infiniteProductVec R₁‖ ^ 2 =
        2 * (1 - (⟪infiniteProductVec S, infiniteProductVec R₁⟫).re) := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_infiniteProductVec, norm_infiniteProductVec]
      simp only [one_pow, RCLike.re_to_complex]; ring
    have hsum_tail : Summable fun k : ℕ => ‖(1 : ℂ) - ⟪R₂.vec (k + N), R₁.vec (k + N)⟫‖ :=
      (summable_nat_add_iff N).mpr ((strongEquiv_iff R₂ R₁).mp h)
    have hre_bound : ∀ K, 1 - (∏ m ∈ Finset.range K, ⟪S.vec m, R₁.vec m⟫).re ≤
        ∑' k : ℕ, ‖(1 : ℂ) - ⟪R₂.vec (k + N), R₁.vec (k + N)⟫‖ := by
      intro K
      have hre : 1 - (∏ m ∈ Finset.range K, ⟪S.vec m, R₁.vec m⟫).re ≤
          ‖(1 : ℂ) - ∏ m ∈ Finset.range K, ⟪S.vec m, R₁.vec m⟫‖ := by
        simpa using Complex.re_le_norm ((1 : ℂ) - ∏ m ∈ Finset.range K, ⟪S.vec m, R₁.vec m⟫)
      have hprod : ‖(1 : ℂ) - ∏ m ∈ Finset.range K, ⟪S.vec m, R₁.vec m⟫‖ ≤
          ∑ m ∈ Finset.range K, ‖(1 : ℂ) - ⟪S.vec m, R₁.vec m⟫‖ :=
        norm_one_sub_prod_le_sum _ _ fun m _ =>
          pureFidelity_le_one (S.norm_vec m) (R₁.norm_vec m)
      have hsplit : ∑ m ∈ Finset.range K, ‖(1 : ℂ) - ⟪S.vec m, R₁.vec m⟫‖ ≤
          ∑' k : ℕ, ‖(1 : ℂ) - ⟪R₂.vec (k + N), R₁.vec (k + N)⟫‖ := by
        by_cases hKN : K ≤ N
        · have hzero : ∀ m ∈ Finset.range K, ‖(1 : ℂ) - ⟪S.vec m, R₁.vec m⟫‖ = 0 := by
            intro m hm
            have hmN : m < N := lt_of_lt_of_le (Finset.mem_range.mp hm) hKN
            simp [S, hmN, inner_self_eq_norm_sq_to_K, R₁.norm_vec m]
          rw [Finset.sum_eq_zero hzero]
          exact tsum_nonneg fun _ => norm_nonneg _
        · have hNK : N ≤ K := le_of_not_ge hKN
          rw [← Finset.sum_range_add_sum_Ico _ hNK]
          have hzero : ∑ m ∈ Finset.range N, ‖(1 : ℂ) - ⟪S.vec m, R₁.vec m⟫‖ = 0 :=
            Finset.sum_eq_zero fun m hm => by
              simp [S, Finset.mem_range.mp hm, inner_self_eq_norm_sq_to_K, R₁.norm_vec m]
          rw [hzero, zero_add]
          have hIco : ∑ m ∈ Finset.Ico N K, ‖(1 : ℂ) - ⟪S.vec m, R₁.vec m⟫‖ =
              ∑ k ∈ Finset.range (K - N), ‖(1 : ℂ) - ⟪R₂.vec (k + N), R₁.vec (k + N)⟫‖ := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk : N ≤ N + k := Nat.le_add_right N k
            simp [S, hk, add_comm]
          rw [hIco]
          exact hsum_tail.sum_le_tsum (Finset.range (K - N)) fun _ _ => norm_nonneg _
      exact hre.trans (hprod.trans hsplit)
    have hre_lim : 1 - (⟪infiniteProductVec S, infiniteProductVec R₁⟫).re ≤
        ∑' k : ℕ, ‖(1 : ℂ) - ⟪R₂.vec (k + N), R₁.vec (k + N)⟫‖ := by
      refine le_of_tendsto
        (tendsto_const_nhds.sub (Complex.continuous_re.continuousAt.tendsto.comp
          (tendsto_inner_infiniteProductVec_of_strongEquiv hSR₁)))
        (Filter.Eventually.of_forall hre_bound)
    linarith
  have htail_zero :
      Tendsto (fun N => 2 * ∑' k : ℕ, ‖(1 : ℂ) - ⟪R₂.vec (k + N), R₁.vec (k + N)⟫‖)
        atTop (𝓝 0) := by
    simpa using (tendsto_sum_nat_add fun m => ‖(1 : ℂ) - ⟪R₂.vec m, R₁.vec m⟫‖).const_mul 2
  have hsq_zero :
      Tendsto (fun N => ‖infiniteProductVec (spliceRecordSeq R₁ R₂ N) - infiniteProductVec R₁‖ ^ 2)
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_zero
      (fun _ => sq_nonneg _) hbound
  have hnorm_zero :
      Tendsto (fun N => ‖infiniteProductVec (spliceRecordSeq R₁ R₂ N) - infiniteProductVec R₁‖)
        atTop (𝓝 0) := by
    have hsqrt :
        Tendsto (fun N =>
          Real.sqrt (‖infiniteProductVec (spliceRecordSeq R₁ R₂ N) - infiniteProductVec R₁‖ ^ 2))
          atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
    exact hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero

private theorem denseRange_sectorRep_iff_topologicalClosure_eq_top (R : RecordSeq H)
    (Φ : sectorSubspace R) :
    DenseRange (fun A : quasiLocalAlgebra H => sectorRep R A Φ) ↔
      (Submodule.span ℂ
        (Set.range fun A : quasiLocalAlgebra H => sectorRep R A Φ)).topologicalClosure = ⊤ := by
  have hspan :
      (Submodule.span ℂ
        (Set.range fun A : quasiLocalAlgebra H => sectorRep R A Φ) : Set (sectorSubspace R)) =
        Set.range fun A : quasiLocalAlgebra H => sectorRep R A Φ := by
    refine le_antisymm ?_ Submodule.subset_span
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ha hb =>
      rcases ha with ⟨A₁, rfl⟩; rcases hb with ⟨A₂, rfl⟩
      exact ⟨A₁ + A₂, by simp [map_add]⟩
    | smul z _ _ ha =>
      rcases ha with ⟨A, rfl⟩
      exact ⟨z • A, by simp [map_smul]⟩
  rw [← SetLike.coe_set_eq, Submodule.topologicalClosure_coe, Submodule.top_coe, hspan,
    DenseRange, dense_iff_closure_eq]

/-- The canonical product vector `sectorVec R` is cyclic for the sector representation
`sectorRep R`. -/
theorem sectorRep_denseRange_sectorVec (R : RecordSeq H) :
    DenseRange (fun A : quasiLocalAlgebra H => sectorRep R A (sectorVec R)) := by
  rw [denseRange_sectorRep_iff_topologicalClosure_eq_top]
  let K : Submodule ℂ (sectorSubspace R) :=
    (Submodule.span ℂ
      (Set.range fun A : quasiLocalAlgebra H => sectorRep R A (sectorVec R))).topologicalClosure
  have hgen : ∀ (R' : RecordSeq H) (hR' : StrongEquiv R' R), sectorProductEl R hR' ∈ K := by
    intro R' hR'
    let A : ℕ → quasiLocalAlgebra H :=
      fun N => ⟨prefixTransferProd R' R N, prefixTransferProd_mem_quasiLocalAlgebra R' R N⟩
    have htend_coe : Tendsto (fun N => (sectorRep R (A N) (sectorVec R) : InfiniteTensorSpace H))
        atTop (𝓝 (sectorProductEl R hR' : InfiniteTensorSpace H)) := by
      have hseq : (fun N => (sectorRep R (A N) (sectorVec R) : InfiniteTensorSpace H)) =
          fun N => infiniteProductVec (spliceRecordSeq R' R N) := by
        funext N
        rw [coe_sectorRep_apply, coe_sectorVec]
        exact prefixTransferProd_infiniteProductVec_self R' R N
      rw [hseq, coe_sectorProductEl]
      exact tendsto_spliceRecordSeq_infiniteProductVec (strongEquiv_symm hR')
    have htend : Tendsto (fun N => sectorRep R (A N) (sectorVec R)) atTop
        (𝓝 (sectorProductEl R hR')) := tendsto_subtype_rng.mpr htend_coe
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto htend
      (Filter.Eventually.of_forall fun N => Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨A N, rfl⟩))
  have hle : Submodule.span ℂ {x : sectorSubspace R |
      ∃ (R' : RecordSeq H) (hR' : StrongEquiv R' R), sectorProductEl R hR' = x} ≤ K := by
    rw [Submodule.span_le]; rintro _ ⟨R', hR', rfl⟩; exact hgen R' hR'
  exact eq_top_iff.mpr fun x _ =>
    closure_minimal hle (Submodule.isClosed_topologicalClosure _)
      ((dense_span_sectorProductVec R).closure_eq.symm ▸ Set.mem_univ x)

/-- Every nonzero vector $\Phi \in \mathcal{H}_R$ is cyclic for the sector representation
`sectorRep R`. -/
theorem sectorRep_denseRange_of_ne_zero (R : RecordSeq H) {Φ : sectorSubspace R} (hΦ : Φ ≠ 0) :
    DenseRange (fun A : quasiLocalAlgebra H => sectorRep R A Φ) := by
  rw [denseRange_sectorRep_iff_topologicalClosure_eq_top]
  let K : Submodule ℂ (sectorSubspace R) :=
    (Submodule.span ℂ
      (Set.range fun A : quasiLocalAlgebra H => sectorRep R A Φ)).topologicalClosure
  have hex : ∃ (R' : RecordSeq H) (hR' : StrongEquiv R' R),
      ⟪sectorProductEl R hR', Φ⟫ ≠ 0 := by
    by_contra hnone; push Not at hnone
    let W : Submodule ℂ (sectorSubspace R) := Submodule.span ℂ
      {x : sectorSubspace R | ∃ (R' : RecordSeq H) (hR' : StrongEquiv R' R),
        sectorProductEl R hR' = x}
    have hW_orth : (W : Set (sectorSubspace R)) ⊆ {x : sectorSubspace R | ⟪x, Φ⟫ = 0} := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ h => rcases h with ⟨R', hR', rfl⟩; exact hnone R' hR'
      | zero => exact inner_zero_left Φ
      | add _ _ _ _ ha hb => change ⟪_ + _, Φ⟫ = 0; rw [inner_add_left, ha, hb, add_zero]
      | smul z _ _ ha => change ⟪z • _, Φ⟫ = 0; rw [inner_smul_left, ha, mul_zero]
    have hself : ⟪Φ, Φ⟫ = 0 :=
      closure_minimal hW_orth
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
        ((dense_span_sectorProductVec R).closure_eq.symm ▸ Set.mem_univ Φ)
    exact hΦ (inner_self_eq_zero.mp hself)
  rcases hex with ⟨R', hR', hc⟩
  let c : ℂ := ⟪sectorProductEl R hR', Φ⟫
  let L : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H :=
    InnerProductSpace.rankOne ℂ (infiniteProductVec R') (infiniteProductVec R')
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [InnerProductSpace.rankOne_apply, norm_smul, norm_infiniteProductVec, mul_one, one_mul]
    exact (norm_inner_le_norm _ x).trans (by rw [norm_infiniteProductVec, one_mul])
  let S₀ : Submodule ℂ (InfiniteTensorSpace H) :=
    Submodule.span ℂ {Ψ | ∃ S, StrongEquiv S R ∧ infiniteProductVec S = Ψ}
  have htend_span : ∀ x ∈ S₀,
      Tendsto (fun N => prefixRankOneProd R' N x) atTop (𝓝 (L x)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨S, hS, rfl⟩
      have hSR' : StrongEquiv S R' := strongEquiv_trans hS (strongEquiv_symm hR')
      have hseq : (fun N => prefixRankOneProd R' N (infiniteProductVec S)) = fun N =>
          (∏ m ∈ Finset.range N, ⟪R'.vec m, S.vec m⟫) •
            infiniteProductVec (spliceRecordSeq R' S N) := by
        funext N
        rw [prefixRankOneProd_eq]
        exact prefixTransferProd_infiniteProductVec R' R' S N
      rw [hseq]
      have hscal := tendsto_inner_infiniteProductVec_of_strongEquiv (strongEquiv_symm hSR')
      have hvec := tendsto_spliceRecordSeq_infiniteProductVec hSR'
      simpa [L, InnerProductSpace.rankOne_apply] using hscal.smul hvec
    | zero => simp
    | add x y _ _ hx hy => simpa [map_add] using hx.add hy
    | smul z x _ hx => simpa [map_smul] using hx.const_smul z
  have htend_coe : Tendsto (fun N => prefixRankOneProd R' N (Φ : InfiniteTensorSpace H))
      atTop (𝓝 (L (Φ : InfiniteTensorSpace H))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let vΦ : InfiniteTensorSpace H := Φ
    have hvΦ : vΦ ∈ sectorSubspace R := Φ.2
    rw [sectorSubspace_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hvΦ
    rcases Metric.mem_closure_iff.mp hvΦ (ε / 3) (by positivity) with ⟨y, hyS, hΦy⟩
    rcases Metric.tendsto_atTop.mp (htend_span y hyS) (ε / 3) (by positivity) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm] at hΦy ⊢
    have hdiff : prefixRankOneProd R' N (Φ : InfiniteTensorSpace H) -
          L (Φ : InfiniteTensorSpace H) =
        prefixRankOneProd R' N ((Φ : InfiniteTensorSpace H) - y) +
          (prefixRankOneProd R' N y - L y) + L (y - (Φ : InfiniteTensorSpace H)) := by
      rw [map_sub, map_sub]; abel
    have h1 : ‖prefixRankOneProd R' N ((Φ : InfiniteTensorSpace H) - y)‖ < ε / 3 := by
      refine lt_of_le_of_lt ((prefixRankOneProd R' N).le_opNorm _) ?_
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left (norm_nonneg _) (norm_prefixRankOneProd_le_one R' N)) hΦy
    have h2 : ‖prefixRankOneProd R' N y - L y‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN₀ N hN
    have h3 : ‖L (y - (Φ : InfiniteTensorSpace H))‖ < ε / 3 := by
      refine lt_of_le_of_lt (L.le_opNorm _) ?_
      rw [norm_sub_rev]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hL_norm) hΦy
    calc
      ‖prefixRankOneProd R' N (Φ : InfiniteTensorSpace H) - L (Φ : InfiniteTensorSpace H)‖
        ≤ ‖prefixRankOneProd R' N ((Φ : InfiniteTensorSpace H) - y) +
            (prefixRankOneProd R' N y - L y)‖ + ‖L (y - (Φ : InfiniteTensorSpace H))‖ := by
            rw [hdiff]; exact norm_add_le _ _
      _ ≤ ‖prefixRankOneProd R' N ((Φ : InfiniteTensorSpace H) - y)‖ +
            ‖prefixRankOneProd R' N y - L y‖ + ‖L (y - (Φ : InfiniteTensorSpace H))‖ := by
            gcongr; exact norm_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
      _ = ε := by ring
  have hLΦ_coe :
      L (Φ : InfiniteTensorSpace H) = ((c • sectorProductEl R hR' : sectorSubspace R) :
        InfiniteTensorSpace H) :=
    rfl
  have htend : Tendsto (fun N => sectorRep R
      ⟨prefixRankOneProd R' N, prefixRankOneProd_mem_quasiLocalAlgebra R' N⟩ Φ)
      atTop (𝓝 (c • sectorProductEl R hR')) := by
    refine tendsto_subtype_rng.mpr ?_
    simpa only [coe_sectorRep_apply] using hLΦ_coe ▸ htend_coe
  have hcmem : c • sectorProductEl R hR' ∈ K :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto htend
      (Filter.Eventually.of_forall fun N => Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨⟨prefixRankOneProd R' N,
          prefixRankOneProd_mem_quasiLocalAlgebra R' N⟩, rfl⟩))
  have hmemR' : sectorProductEl R hR' ∈ K := by
    have h1 := K.smul_mem c⁻¹ hcmem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
  have hK_inv : ∀ (A : quasiLocalAlgebra H) {Ψ : sectorSubspace R},
      Ψ ∈ K → sectorRep R A Ψ ∈ K := by
    intro A Ψ hΨ
    have hpre : K ≤ K.comap (sectorRep R A).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        ((Submodule.isClosed_topologicalClosure _).preimage (sectorRep R A).continuous)
      rw [Submodule.span_le]
      rintro _ ⟨B, rfl⟩
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨A * B, by simp [map_mul]⟩)
    exact hpre hΨ
  have hgen : ∀ (S : RecordSeq H) (hS : StrongEquiv S R), sectorProductEl R hS ∈ K := by
    intro S hS
    let A : ℕ → quasiLocalAlgebra H :=
      fun N => ⟨prefixTransferProd S R' N, prefixTransferProd_mem_quasiLocalAlgebra S R' N⟩
    have htendS_coe : Tendsto
        (fun N => (sectorRep R (A N) (sectorProductEl R hR') : InfiniteTensorSpace H))
        atTop (𝓝 (sectorProductEl R hS : InfiniteTensorSpace H)) := by
      have hseq :
          (fun N => (sectorRep R (A N) (sectorProductEl R hR') : InfiniteTensorSpace H)) =
          fun N => infiniteProductVec (spliceRecordSeq S R' N) := by
        funext N
        rw [coe_sectorRep_apply, coe_sectorProductEl]
        exact prefixTransferProd_infiniteProductVec_self S R' N
      rw [hseq, coe_sectorProductEl]
      exact tendsto_spliceRecordSeq_infiniteProductVec (strongEquiv_trans hR' (strongEquiv_symm hS))
    have htendS : Tendsto (fun N => sectorRep R (A N) (sectorProductEl R hR')) atTop
        (𝓝 (sectorProductEl R hS)) := tendsto_subtype_rng.mpr htendS_coe
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto htendS
      (Filter.Eventually.of_forall fun N => hK_inv (A N) hmemR')
  have hle : Submodule.span ℂ {x : sectorSubspace R |
      ∃ (S : RecordSeq H) (hS : StrongEquiv S R), sectorProductEl R hS = x} ≤ K := by
    rw [Submodule.span_le]; rintro _ ⟨S, hS, rfl⟩; exact hgen S hS
  exact eq_top_iff.mpr fun x _ =>
    closure_minimal hle (Submodule.isClosed_topologicalClosure _)
      ((dense_span_sectorProductVec R).closure_eq.symm ▸ Set.mem_univ x)

/-- The sector representation `sectorRep R` of the quasi-local $C^*$-algebra $\mathfrak{A}$ on
$\mathcal{H}_R$ is topologically irreducible. -/
theorem sectorRep_isIrreducible (R : RecordSeq H) : (sectorRep R).IsIrreducible := by
  have hnt : Nontrivial (sectorSubspace R) :=
    ⟨sectorVec R, 0, fun h => by
      have hn := norm_sectorVec R
      rw [h, norm_zero] at hn
      exact zero_ne_one hn⟩
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange]
  exact ⟨hnt, fun Φ hΦ => sectorRep_denseRange_of_ne_zero R hΦ⟩

end SectorGNS

end SectorIrreducibility
end Papers.arxiv_2609_37375
