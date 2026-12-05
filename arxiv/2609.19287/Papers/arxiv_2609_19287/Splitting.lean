module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Md. Ramiz Reza, Shanola S.
   Sequeira, "Sum of self-commutators of commuting operators", arXiv:2609.19287,
   https://arxiv.org/abs/2609.19287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.TaylorSpectrum
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Papers.arxiv_2609_19287.Defs
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness
import PaperLib.Analysis.NormaloidOperator.Basic
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.Analysis.Spectral.JointApproxSpectrum
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace

/-!
# Splitting, Compact Decomposition, and Nilpotency for Sum-Hyponormal Tuples

Formalization of the definitions of quasinilpotent and normaloid tuples from Section 1, along with
Theorem 2.1, Remark `\label{restriction-reducing}`,
Lemma `\label{eigen-adjoint}`, Remark on joint point spectra, Theorem 2.2,
Remark on chain decompositions and spectral peeling (plus a bilateral-shift counterexample showing
the necessity of sum-normality of subspace restrictions), Lemma `\label{prod-lem}`, Theorem 2.3,
Proposition `\label{main-1}`, and Remark `\label{cyclicity-trace}` from
`arXiv:2609.19287v1`, proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_19287

open Filter Topology
open ContinuousLinearMap (IsCommutingTuple tupleShift jointKer tupleRestrict tupleAdjoint)
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace

/-! ### 1. Quasinilpotent tuples, normaloid tuples, and bridge lemmas -/

section TupleSpectrumDefs

section WithoutComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A commuting `d`-tuple `T` is *quasinilpotent* if its Taylor joint spectrum equals `{0}`. -/
def IsQuasinilpotentTuple {d : ℕ} (T : Fin d → H →L[ℂ] H) : Prop :=
  ContinuousLinearMap.IsCommutingTuple T ∧ ContinuousLinearMap.taylorSpectrum T = {0}

/-- Unfolding of `IsQuasinilpotentTuple`. -/
theorem isQuasinilpotentTuple_def {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    IsQuasinilpotentTuple T =
      (ContinuousLinearMap.IsCommutingTuple T ∧ ContinuousLinearMap.taylorSpectrum T = {0}) := by
  rfl

/-- Characterization of `IsQuasinilpotentTuple`. -/
@[simp, grind =] theorem isQuasinilpotentTuple_iff {d : ℕ} {T : Fin d → H →L[ℂ] H} :
    IsQuasinilpotentTuple T ↔
      ContinuousLinearMap.IsCommutingTuple T ∧ ContinuousLinearMap.taylorSpectrum T = {0} := by
  rfl

/-- A quasinilpotent tuple has Taylor joint spectrum `{0}`. -/
theorem IsQuasinilpotentTuple.taylorSpectrum_eq_singleton_zero {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : IsQuasinilpotentTuple T) : ContinuousLinearMap.taylorSpectrum T = {0} := hT.2

/-- A quasinilpotent tuple is commuting. -/
theorem IsQuasinilpotentTuple.isCommutingTuple {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : IsQuasinilpotentTuple T) : ContinuousLinearMap.IsCommutingTuple T := hT.1

end WithoutComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Characterization of `IsQuasinilpotentTuple` via vanishing joint spectral radius on a nonzero
complex Hilbert space. -/
theorem isQuasinilpotentTuple_iff_jointSpectralRadius_eq_zero [Nontrivial H] {d : ℕ}
    {T : Fin d → H →L[ℂ] H} :
    IsQuasinilpotentTuple T ↔
      ContinuousLinearMap.IsCommutingTuple T ∧ ContinuousLinearMap.jointSpectralRadius T = 0 := by
  rw [isQuasinilpotentTuple_iff]
  refine and_congr_right fun hT ↦ ?_
  exact (ContinuousLinearMap.jointSpectralRadius_eq_zero_iff hT.apply).symm

/-- A commuting `d`-tuple `T` is *normaloid* if `jointSpectralRadius T = √‖tupleCPMap T 1‖`. -/
def IsNormaloidTuple {d : ℕ} (T : Fin d → H →L[ℂ] H) : Prop :=
  ContinuousLinearMap.IsCommutingTuple T ∧
    ContinuousLinearMap.jointSpectralRadius T =
      √‖(tupleCPMap T (1 : H →L[ℂ] H) : H →L[ℂ] H)‖

/-- Unfolding of `IsNormaloidTuple`. -/
theorem isNormaloidTuple_def {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    IsNormaloidTuple T =
      (ContinuousLinearMap.IsCommutingTuple T ∧
        ContinuousLinearMap.jointSpectralRadius T =
          √‖(tupleCPMap T (1 : H →L[ℂ] H) : H →L[ℂ] H)‖) := by rfl

/-- Characterization of `IsNormaloidTuple`. -/
@[simp, grind =] theorem isNormaloidTuple_iff {d : ℕ} {T : Fin d → H →L[ℂ] H} :
    IsNormaloidTuple T ↔
      ContinuousLinearMap.IsCommutingTuple T ∧
        ContinuousLinearMap.jointSpectralRadius T =
          √‖(tupleCPMap T (1 : H →L[ℂ] H) : H →L[ℂ] H)‖ := by rfl

/-- For a single operator (`d = 1`) on a nonzero complex Hilbert space, `IsNormaloidTuple`
coincides with `ContinuousLinearMap.IsNormaloid`. -/
theorem isNormaloidTuple_fin_one_iff [Nontrivial H] (T : Fin 1 → H →L[ℂ] H) :
    IsNormaloidTuple T ↔ (T 0).IsNormaloid := by
  have hcomm : ContinuousLinearMap.IsCommutingTuple T :=
    (ContinuousLinearMap.isCommutingTuple_iff T).mpr fun j k ↦ by fin_cases j; fin_cases k; rfl
  rw [isNormaloidTuple_iff, and_iff_right hcomm,
    ContinuousLinearMap.jointSpectralRadius_fin_one T,
    ContinuousLinearMap.isNormaloid_iff_spectralRadius_toReal_eq_norm (T 0)]
  have hcp : (tupleCPMap T (1 : H →L[ℂ] H) : H →L[ℂ] H) = (T 0).adjoint * T 0 := by
    rw [tupleCPMap_one, Fin.sum_univ_one]
  have hnorm : ‖(T 0).adjoint * T 0‖ = ‖T 0‖ * ‖T 0‖ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, CStarRing.norm_star_mul_self]
  rw [hcp, hnorm, Real.sqrt_mul_self (norm_nonneg (T 0))]

end TupleSpectrumDefs

/-! ### 2. Remark `\label{restriction-reducing}` and Theorem 2.1 -/

section SplittingFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma orthogonalProjectionOnto_adjoint_coe_eq_adjoint_restrict
    {A : H →L[ℂ] H} {M : Submodule ℂ H} [CompleteSpace M] (hM : ∀ x ∈ M, A x ∈ M) (x : M) :
    M.orthogonalProjectionOnto (A.adjoint (x : H)) = (A.restrict hM).adjoint x := by
  apply ext_inner_right ℂ; intro y
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    Submodule.coe_inner, ContinuousLinearMap.restrict_apply]

/-- **Remark `\label{restriction-reducing}`** (`sum-hyponormality.tex:322–326`): if `T` is
sum-hyponormal and `M` is a closed `T`-invariant subspace such that `tupleRestrict hM` is
sum-normal, then `M` reduces `T`. -/
theorem IsSumHyponormal.isTupleReducing_of_isSumNormal_tupleRestrict {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T) {M : Submodule ℂ H} [CompleteSpace M]
    (hM : IsTupleInvariant T M) (hA : IsSumNormal (ContinuousLinearMap.tupleRestrict hM)) :
    IsTupleReducing T M := by
  rw [isTupleReducing_iff_invariant_and_tupleAdjoint]
  refine ⟨hM, fun j x hx ↦ ?_⟩
  rw [ContinuousLinearMap.tupleAdjoint_apply]
  let xm : M := ⟨x, hx⟩
  have hpyth (k : ι) :
      ‖(T k).adjoint x‖ ^ 2 =
        ‖(ContinuousLinearMap.tupleRestrict hM k).adjoint xm‖ ^ 2 +
          ‖Mᗮ.orthogonalProjectionOnto ((T k).adjoint x)‖ ^ 2 := by
    have hp := Submodule.norm_sq_eq_add_norm_sq_projection ((T k).adjoint x) M
    rwa [orthogonalProjectionOnto_adjoint_coe_eq_adjoint_restrict (hM k) xm,
      ← ContinuousLinearMap.tupleRestrict_apply hM k] at hp
  have hsum_pyth :
      ∑ k : ι, ‖(T k).adjoint x‖ ^ 2 =
        (∑ k : ι, ‖(ContinuousLinearMap.tupleRestrict hM k).adjoint xm‖ ^ 2) +
          ∑ k : ι, ‖Mᗮ.orthogonalProjectionOnto ((T k).adjoint x)‖ ^ 2 := by
    simp_rw [hpyth, Finset.sum_add_distrib]
  have hA_eq :
      ∑ k : ι, ‖(ContinuousLinearMap.tupleRestrict hM k).adjoint xm‖ ^ 2 =
        ∑ k : ι, ‖T k x‖ ^ 2 := by
    rw [← (isSumNormal_iff_forall_sum_norm_sq_eq.mp hA).2 xm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Submodule.norm_coe, ContinuousLinearMap.coe_tupleRestrict_apply]
  have hle0 : ∑ k : ι, ‖Mᗮ.orthogonalProjectionOnto ((T k).adjoint x)‖ ^ 2 ≤ 0 := by
    have hsh := (isSumHyponormal_iff_forall_sum_norm_sq_le.mp hT).2 x
    linarith [hsum_pyth, hA_eq]
  have heq0 : ∀ k : ι, ‖Mᗮ.orthogonalProjectionOnto ((T k).adjoint x)‖ ^ 2 = 0 :=
    fun k ↦ le_antisymm
      ((Finset.single_le_sum
        (fun m _ ↦ sq_nonneg ‖Mᗮ.orthogonalProjectionOnto ((T m).adjoint x)‖)
        (Finset.mem_univ k)).trans hle0)
      (sq_nonneg _)
  have hproj0 : Mᗮ.orthogonalProjectionOnto ((T j).adjoint x) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (heq0 j))
  have hmem : (T j).adjoint x ∈ Mᗮᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hproj0
  simpa [Submodule.orthogonal_orthogonal] using hmem

private lemma finDim_compression_splitting :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] {K E : Type*}
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (B : ι → K →L[ℂ] K) (X : ι → K →L[ℂ] E),
      Module.finrank ℂ K = n → ContinuousLinearMap.IsCommutingTuple B →
      (∀ w : K, ∑ j, ‖B j w‖ ^ 2 + ∑ j, ‖X j w‖ ^ 2 = ∑ j, ‖(B j).adjoint w‖ ^ 2) →
      IsNormalTuple B ∧ ∀ j, X j = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ K E _ _ _ _ _ _ B X hn hB_comm hid
    have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
    by_cases hn0 : n = 0
    · have : Subsingleton K := Module.finrank_zero_iff.mp (hn.trans hn0)
      refine ⟨isNormalTuple_iff.mpr ⟨hB_comm, fun j ↦ ?_⟩,
        fun j ↦ ContinuousLinearMap.ext fun w ↦ by
          rw [Subsingleton.elim w 0, map_zero, zero_apply]⟩
      rw [isStarNormal_iff_selfCommutator_eq_zero]
      exact ContinuousLinearMap.ext fun w ↦ by
        rw [Subsingleton.elim w 0, map_zero, zero_apply]
    · have : Nontrivial K := Module.nontrivial_of_finrank_pos (hn.symm ▸ Nat.pos_of_ne_zero hn0)
      have hB_adj_comm :
          ContinuousLinearMap.IsCommutingTuple (ContinuousLinearMap.tupleAdjoint B) :=
        (ContinuousLinearMap.isCommutingTuple_tupleAdjoint_iff B).mpr hB_comm
      obtain ⟨lam, v, hv_norm, hv_eig⟩ :=
        ContinuousLinearMap.exists_common_unit_eigenvector_of_finiteDimensional hB_adj_comm
      have hv_eig' (j : ι) : (B j).adjoint v = lam j • v := by
        simpa [ContinuousLinearMap.tupleAdjoint_apply] using hv_eig j
      have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
      have hv_inner : ⟪v, v⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_cast
      have hid_v := hid v
      have hsum_lam : ∑ j : ι, ‖(B j).adjoint v‖ ^ 2 = ∑ j : ι, ‖lam j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hv_eig' j, norm_smul, hv_norm, mul_one]
      have hinner_Bv (j : ι) : ⟪B j v, v⟫_ℂ = lam j := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hv_eig' j, inner_smul_right, hv_inner,
          mul_one]
      have hle_Bv (j : ι) : ‖lam j‖ ^ 2 ≤ ‖B j v‖ ^ 2 := by
        have h1 : ‖lam j‖ ≤ ‖B j v‖ := by
          calc ‖lam j‖ = ‖⟪B j v, v⟫_ℂ‖ := by rw [hinner_Bv j]
            _ ≤ ‖B j v‖ * ‖v‖ := norm_inner_le_norm _ _
            _ = ‖B j v‖ := by rw [hv_norm, mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hdiff_nonneg (j : ι) : 0 ≤ ‖B j v‖ ^ 2 - ‖lam j‖ ^ 2 := sub_nonneg.mpr (hle_Bv j)
      have hsum_zero :
          ∑ j : ι, (‖B j v‖ ^ 2 - ‖lam j‖ ^ 2) + ∑ j : ι, ‖X j v‖ ^ 2 = 0 := by
        rw [Finset.sum_sub_distrib, ← hsum_lam]
        linarith [hid_v]
      have hX_v_zero (j : ι) : X j v = 0 := by
        have h1 : 0 ≤ ∑ j : ι, (‖B j v‖ ^ 2 - ‖lam j‖ ^ 2) :=
          Finset.sum_nonneg fun k _ ↦ hdiff_nonneg k
        have h2 : ∑ j : ι, ‖X j v‖ ^ 2 ≤ 0 := by linarith [hsum_zero, h1]
        have h3 : ‖X j v‖ ^ 2 ≤ 0 :=
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖X k v‖) (Finset.mem_univ j)).trans h2
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h3 (sq_nonneg _)))
      have hnorm_Bv (j : ι) : ‖B j v‖ ^ 2 = ‖lam j‖ ^ 2 := by
        have h2 : 0 ≤ ∑ j : ι, ‖X j v‖ ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
        have h3 : ∑ j : ι, (‖B j v‖ ^ 2 - ‖lam j‖ ^ 2) ≤ 0 := by linarith [hsum_zero, h2]
        have h4 : ‖B j v‖ ^ 2 - ‖lam j‖ ^ 2 ≤ 0 :=
          (Finset.single_le_sum (fun k _ ↦ hdiff_nonneg k) (Finset.mem_univ j)).trans h3
        exact sub_eq_zero.mp (le_antisymm h4 (hdiff_nonneg j))
      have hBv_eig (j : ι) : B j v = star (lam j) • v := by
        have hsq : ‖B j v - star (lam j) • v‖ ^ 2 = 0 := by
          rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hv_norm, mul_one, norm_star, inner_smul_right,
            hinner_Bv j, RCLike.re_to_complex, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, Complex.ofReal_re, hnorm_Bv j]
          ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      let L : Submodule ℂ K := ℂ ∙ v
      let W : Submodule ℂ K := Lᗮ
      have : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
      have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
      have hL_red (j : ι) : L.IsReducing (B j : Module.End ℂ K) := by
        rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
          change B j (a • v) ∈ L
          rw [map_smul, hBv_eig j, smul_smul]
          exact Submodule.smul_mem L _ (Submodule.mem_span_singleton_self v)
        · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
          change (B j).adjoint (a • v) ∈ L
          rw [map_smul, hv_eig' j, smul_smul]
          exact Submodule.smul_mem L _ (Submodule.mem_span_singleton_self v)
      have hW_inv : IsTupleInvariant B W := fun j _ hx ↦ (hL_red j).orthogonal_mem_invtSubmodule hx
      have hW_adj (j : ι) : ∀ x ∈ W, (B j).adjoint x ∈ W := fun x hx ↦
        (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp
          ((Submodule.isReducing_orthogonal_iff L _).mpr (hL_red j))).2 hx
      let B' : ι → W →L[ℂ] W := ContinuousLinearMap.tupleRestrict hW_inv
      let X' : ι → W →L[ℂ] E := fun j ↦ X j ∘L W.subtypeL
      have hW_dim : Module.finrank ℂ W < n := by
        have hsum := L.finrank_add_finrank_orthogonal
        have hL1 : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
        change Module.finrank ℂ Lᗮ < n
        omega
      have hid' :
          ∀ w : W, ∑ j, ‖B' j w‖ ^ 2 + ∑ j, ‖X' j w‖ ^ 2 = ∑ j, ‖(B' j).adjoint w‖ ^ 2 :=
        fun w ↦ by
          have hB' (j : ι) : ‖B' j w‖ = ‖B j (w : K)‖ := by
            rw [← Submodule.norm_coe, ContinuousLinearMap.coe_tupleRestrict_apply]
          have hX' (j : ι) : ‖X' j w‖ = ‖X j (w : K)‖ := rfl
          have hadj' (j : ι) : ‖(B' j).adjoint w‖ = ‖(B j).adjoint (w : K)‖ := by
            change ‖(ContinuousLinearMap.tupleRestrict hW_inv j).adjoint w‖ =
              ‖(B j).adjoint (w : K)‖
            rw [ContinuousLinearMap.tupleRestrict_apply,
              ContinuousLinearMap.adjoint_restrict (hW_inv j) (hW_adj j),
              ← Submodule.norm_coe, ContinuousLinearMap.restrict_apply]
          simp_rw [hB', hX', hadj']
          exact hid (w : K)
      obtain ⟨hB'_norm, hX'_zero⟩ :=
        ih (Module.finrank ℂ W) hW_dim B' X' rfl
          (ContinuousLinearMap.isCommutingTuple_tupleRestrict hW_inv hB_comm) hid'
      refine ⟨isNormalTuple_iff.mpr ⟨hB_comm, fun j ↦ ?_⟩,
        fun j ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
      · have hres_L : (B j).restrict (hL_red j).mapsTo = star (lam j) • (1 : L →L[ℂ] L) := by
          ext ⟨y, hy⟩
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [ContinuousLinearMap.restrict_apply, smul_apply, one_apply_eq_self, Submodule.coe_smul]
          dsimp only
          rw [map_smul, hBv_eig j, smul_smul, smul_smul, mul_comm]
        have hnorm_L : IsStarNormal ((B j).restrict (hL_red j).mapsTo) := by
          rw [hres_L, isStarNormal_iff, commute_iff_eq, star_smul, star_one]
          simp only [mul_smul_comm, mul_one, smul_smul]
          rw [mul_comm]
        refine (ContinuousLinearMap.isStarNormal_iff_restrict_of_isReducing (hL_red j)).mpr
          ⟨hnorm_L, ?_⟩
        simpa [B', ContinuousLinearMap.tupleRestrict_apply] using
          (isNormalTuple_iff.mp hB'_norm).2 j
      · have hsplit := L.starProjection_add_starProjection_orthogonal w
        rw [← hsplit, map_add]
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (L.starProjection_apply_mem w)
        have hXL : X j (L.starProjection w) = 0 := by
          rw [← ha, map_smul, hX_v_zero j, smul_zero]
        have hXW : X j (Lᗮ.starProjection w) = 0 := by
          simpa [X'] using DFunLike.congr_fun (hX'_zero j) (Lᗮ.orthogonalProjectionOnto w)
        rw [hXL, hXW, add_zero, zero_apply]

/-- **Theorem 2.1** of `arXiv:2609.19287v1`: if `T` is a sum-normal finite
tuple on `H` and `M` is a closed `T`-invariant subspace with `FiniteDimensional ℂ Mᗮ`, then `M`
reduces `T`, `tupleRestrict hM` is sum-normal, and `tupleRestrict hM_orth` on `Mᗮ` is normal. -/
theorem IsSumNormal.splitting_finiteDimensional_orthogonal {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumNormal T) {M : Submodule ℂ H} [CompleteSpace M]
    (hM : IsTupleInvariant T M) [FiniteDimensional ℂ Mᗮ] :
    IsTupleReducing T M ∧ IsSumNormal (ContinuousLinearMap.tupleRestrict hM) ∧
      ∀ (hM_orth : IsTupleInvariant T Mᗮ),
        IsNormalTuple (ContinuousLinearMap.tupleRestrict hM_orth) := by
  let B : ι → Mᗮ →L[ℂ] Mᗮ := fun j ↦ Mᗮ.orthogonalProjectionOnto ∘L T j ∘L Mᗮ.subtypeL
  let X : ι → Mᗮ →L[ℂ] M := fun j ↦ M.orthogonalProjectionOnto ∘L T j ∘L Mᗮ.subtypeL
  have hB_proj (j : ι) (x : H) :
      Mᗮ.orthogonalProjectionOnto (T j x) = B j (Mᗮ.orthogonalProjectionOnto x) := by
    have hsplit := M.starProjection_add_starProjection_orthogonal x
    conv_lhs => rw [← hsplit, map_add, map_add]
    have hM0 : Mᗮ.orthogonalProjectionOnto (T j (M.starProjection x)) = 0 := by
      rw [Mᗮ.orthogonalProjectionOnto_eq_zero_iff]
      exact Submodule.le_orthogonal_orthogonal M (hM j _ (M.starProjection_apply_mem x))
    rw [hM0, zero_add]; rfl
  have hB_comm : ContinuousLinearMap.IsCommutingTuple B := by
    rw [ContinuousLinearMap.isCommutingTuple_iff]; intro j k; rw [commute_iff_eq]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    change B j (B k w) = B k (B j w)
    have h1 : B j (B k w) = Mᗮ.orthogonalProjectionOnto (T j (T k (w : H))) :=
      (hB_proj j (T k (w : H))).symm
    have h2 : B k (B j w) = Mᗮ.orthogonalProjectionOnto (T k (T j (w : H))) :=
      (hB_proj k (T j (w : H))).symm
    rw [h1, h2, show T j (T k (w : H)) = T k (T j (w : H)) from
      DFunLike.congr_fun ((isSumNormal_iff.mp hT).1.apply j k).eq (w : H)]
  have hBadj_eq (j : ι) (w : Mᗮ) :
      ((B j).adjoint w : H) = (T j).adjoint (w : H) := by
    have hadj_mem : (T j).adjoint (w : H) ∈ Mᗮ := by
      intro y hy
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact w.2 _ (hM j y hy)
    have heq : (B j).adjoint w = ⟨(T j).adjoint (w : H), hadj_mem⟩ := by
      apply ext_inner_right ℂ; intro u
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪w, Mᗮ.orthogonalProjectionOnto (T j (u : H))⟫_ℂ =
        ⟪⟨(T j).adjoint (w : H), hadj_mem⟩, u⟫_ℂ
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.coe_inner,
        ← ContinuousLinearMap.adjoint_inner_left]
    exact congrArg Subtype.val heq
  have hid :
      ∀ w : Mᗮ, ∑ j, ‖B j w‖ ^ 2 + ∑ j, ‖X j w‖ ^ 2 = ∑ j, ‖(B j).adjoint w‖ ^ 2 := by
    intro w
    have hnorm_T (j : ι) : ‖T j (w : H)‖ ^ 2 = ‖X j w‖ ^ 2 + ‖B j w‖ ^ 2 :=
      Submodule.norm_sq_eq_add_norm_sq_projection (T j (w : H)) M
    have hnorm_adj (j : ι) : ‖(T j).adjoint (w : H)‖ ^ 2 = ‖(B j).adjoint w‖ ^ 2 := by
      rw [← hBadj_eq j w, Submodule.norm_coe]
    have hsn := (isSumNormal_iff_forall_sum_norm_sq_eq.mp hT).2 (w : H)
    simp_rw [hnorm_T, Finset.sum_add_distrib] at hsn
    simp_rw [← hnorm_adj]
    linarith [hsn]
  obtain ⟨hB_norm, hX_zero⟩ :=
    finDim_compression_splitting (Module.finrank ℂ Mᗮ) B X rfl hB_comm hid
  have hM_orth_inv : IsTupleInvariant T Mᗮ := by
    intro j w hw
    have hX0 : X j ⟨w, hw⟩ = 0 := by rw [hX_zero j]; rfl
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hX0
  have hM_red : IsTupleReducing T M := by
    rw [isTupleReducing_iff]
    intro j
    rw [Submodule.isReducing_iff]
    exact ⟨hM j, hM_orth_inv j⟩
  refine ⟨hM_red, hT.tupleRestrict_of_reducing hM_red, fun hM_orth ↦ ?_⟩
  have heq : ContinuousLinearMap.tupleRestrict hM_orth = B := by
    ext j w
    rw [ContinuousLinearMap.coe_tupleRestrict_apply]
    have hmem : T j (w : H) ∈ Mᗮ := hM_orth j (w : H) w.2
    have heq' : Mᗮ.orthogonalProjectionOnto (T j (w : H)) = ⟨T j (w : H), hmem⟩ :=
      Subtype.ext (Mᗮ.starProjection_eq_self_iff.mpr hmem)
    change T j (w : H) = (Mᗮ.orthogonalProjectionOnto (T j (w : H)) : H)
    rw [heq']
  rwa [heq]

end SplittingFiniteDim

/-! ### 3. Lemma `\label{eigen-adjoint}` and Joint Point Spectrum Remarks -/

section EigenAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma `\label{eigen-adjoint}` (i)** (`sum-hyponormality.tex:329–337`): for any sum-hyponormal
tuple `T` and any `μ : ι → ℂ`, `ker (T - μ) ≤ ker (T† - star μ)`. -/
theorem IsSumHyponormal.jointKer_tupleShift_le_tupleAdjoint {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T) (μ : ι → ℂ) :
    ContinuousLinearMap.jointKer (ContinuousLinearMap.tupleShift T μ) ≤
      ContinuousLinearMap.jointKer
        (ContinuousLinearMap.tupleShift (ContinuousLinearMap.tupleAdjoint T) (star μ)) := by
  intro x hx
  rw [ContinuousLinearMap.mem_jointKer_iff] at hx ⊢
  have hsub : IsSumHyponormal (ContinuousLinearMap.tupleShift T μ) :=
    (isSumHyponormal_tupleShift_iff T μ).mpr hT
  have hle := (isSumHyponormal_iff_forall_sum_norm_sq_le.mp hsub).2 x
  have hrhs : ∑ j : ι, ‖ContinuousLinearMap.tupleShift T μ j x‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hx j, norm_zero, sq, mul_zero]
  rw [hrhs] at hle
  intro j
  have hj_sq : ‖(ContinuousLinearMap.tupleShift T μ j).adjoint x‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖(ContinuousLinearMap.tupleShift T μ k).adjoint x‖)
      (Finset.mem_univ j)).trans hle
  have hj0 : (ContinuousLinearMap.tupleShift T μ j).adjoint x = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj_sq (sq_nonneg _)))
  have hadj :
      ContinuousLinearMap.tupleShift (ContinuousLinearMap.tupleAdjoint T) (star μ) j =
        (ContinuousLinearMap.tupleShift T μ j).adjoint := by
    rw [← ContinuousLinearMap.tupleAdjoint_tupleShift, ContinuousLinearMap.tupleAdjoint_apply]
  rwa [hadj]

/-- **Lemma `\label{eigen-adjoint}` (ii)** (`sum-hyponormality.tex:335`): for any sum-normal tuple
`T` and any `μ : ι → ℂ`, `ker (T - μ) = ker (T† - star μ)`. -/
theorem IsSumNormal.jointKer_tupleShift_eq_tupleAdjoint {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumNormal T) (μ : ι → ℂ) :
    ContinuousLinearMap.jointKer (ContinuousLinearMap.tupleShift T μ) =
      ContinuousLinearMap.jointKer
        (ContinuousLinearMap.tupleShift (ContinuousLinearMap.tupleAdjoint T) (star μ)) := by
  obtain ⟨hsh, hsh_adj⟩ := (isSumNormal_iff_and_tupleAdjoint T).mp hT
  refine le_antisymm (hsh.jointKer_tupleShift_le_tupleAdjoint μ) ?_
  have h2 := hsh_adj.jointKer_tupleShift_le_tupleAdjoint (star μ)
  rwa [ContinuousLinearMap.tupleAdjoint_tupleAdjoint, star_star] at h2

/-- **Remark (`sum-hyponormality.tex:346–349`, part 1)**: for a sum-hyponormal tuple `T`, if
`μ ∈ σ_p(T)`, then `star μ ∈ σ_p(T†)`. -/
theorem IsSumHyponormal.star_mem_jointPointSpectrum_tupleAdjoint {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T) :
    ∀ μ ∈ ContinuousLinearMap.jointPointSpectrum ℂ T,
      star μ ∈ ContinuousLinearMap.jointPointSpectrum ℂ (ContinuousLinearMap.tupleAdjoint T) := by
  intro μ hμ
  rw [ContinuousLinearMap.mem_jointPointSpectrum_iff] at hμ ⊢
  exact fun hbot ↦
    hμ (eq_bot_iff.mpr ((hT.jointKer_tupleShift_le_tupleAdjoint μ).trans (eq_bot_iff.mp hbot)))

/-- Every joint eigenspace `jointKer (tupleShift T μ)` of a sum-hyponormal tuple `T` reduces `T` to
a normal (scalar) tuple. -/
theorem IsSumHyponormal.isTupleReducing_jointKer_tupleShift {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T) (μ : ι → ℂ) :
    IsTupleReducing T (ContinuousLinearMap.jointKer (ContinuousLinearMap.tupleShift T μ)) := by
  have : CompleteSpace (ContinuousLinearMap.jointKer (ContinuousLinearMap.tupleShift T μ)) :=
    (ContinuousLinearMap.isClosed_jointKer _).completeSpace_coe
  rw [isTupleReducing_iff_invariant_and_tupleAdjoint]
  refine ⟨isTupleInvariant_jointKer_tupleShift (isSumHyponormal_iff.mp hT).1 μ, fun j x hx ↦ ?_⟩
  have hadj := hT.jointKer_tupleShift_le_tupleAdjoint μ hx
  rw [ContinuousLinearMap.mem_jointKer_iff] at hadj
  have hsub := hadj j
  simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
    ContinuousLinearMap.tupleAdjoint_apply, sub_eq_zero] at hsub
  rw [ContinuousLinearMap.tupleAdjoint_apply, hsub]
  exact (ContinuousLinearMap.jointKer (ContinuousLinearMap.tupleShift T μ)).smul_mem
    (star (μ j)) hx

/-- **Remark (`sum-hyponormality.tex:346–349`, part 2)**: a completely nonnormal sum-hyponormal
tuple has empty joint point spectrum. -/
theorem IsSumHyponormal.jointPointSpectrum_eq_empty_of_isCompletelyNonnormalTuple
    {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hCN : IsCompletelyNonnormalTuple T) :
    ContinuousLinearMap.jointPointSpectrum ℂ T = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro μ hμ
  rw [ContinuousLinearMap.mem_jointPointSpectrum_iff] at hμ
  let K := ContinuousLinearMap.jointKer (ContinuousLinearMap.tupleShift T μ)
  have hK_ne : K ≠ ⊥ := hμ
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_jointKer _).completeSpace_coe
  have hK_red : IsTupleReducing T K := hT.isTupleReducing_jointKer_tupleShift μ
  have hK_norm :
      IsNormalTuple (ContinuousLinearMap.tupleRestrict hK_red.isTupleInvariant) := by
    refine isNormalTuple_iff.mpr
      ⟨ContinuousLinearMap.isCommutingTuple_tupleRestrict hK_red.isTupleInvariant
        (isSumHyponormal_iff.mp hT).1, fun j ↦ ?_⟩
    have hscalar :
        ContinuousLinearMap.tupleRestrict hK_red.isTupleInvariant j = μ j • (1 : K →L[ℂ] K) := by
      ext ⟨x, hx⟩
      rw [ContinuousLinearMap.coe_tupleRestrict_apply, smul_apply, one_apply_eq_self,
        Submodule.coe_smul]
      have hx' := (ContinuousLinearMap.mem_jointKer_iff.mp hx) j
      simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
        sub_eq_zero] at hx'
      exact hx'
    rw [hscalar, isStarNormal_iff, commute_iff_eq, star_smul, star_one]
    simp only [mul_smul_comm, mul_one, smul_smul]
    rw [mul_comm]
  exact isCompletelyNonnormalTuple_iff.mp hCN K hK_ne hK_red hK_norm

end EigenAdjoint

/-! ### 4. Theorem 2.2: Compact Decomposition -/

section CompactDecomposition

section JointEigenspaceClosureDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The closed span `⋁_{λ ∈ σ_p(T)} ker (T - λ)` of all joint eigenspaces of `T`. -/
def jointEigenspaceClosure {ι : Type*} (T : ι → H →L[ℂ] H) : Submodule ℂ H :=
  Submodule.topologicalClosure (⨆ lam : ι → ℂ, jointKer (tupleShift T lam))

/-- Unfolding of `jointEigenspaceClosure`. -/
theorem jointEigenspaceClosure_def {ι : Type*} (T : ι → H →L[ℂ] H) :
    jointEigenspaceClosure T =
      Submodule.topologicalClosure (⨆ lam : ι → ℂ, jointKer (tupleShift T lam)) := by rfl

/-- `jointEigenspaceClosure T` is a closed subspace of `H`. -/
theorem isClosed_jointEigenspaceClosure {ι : Type*} (T : ι → H →L[ℂ] H) :
    IsClosed (jointEigenspaceClosure T : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Equivalence between indexing over all `λ : ι → ℂ` and over `λ ∈ jointPointSpectrum ℂ T`. -/
theorem iSup_jointKer_tupleShift_eq_biSup_jointPointSpectrum {ι : Type*} (T : ι → H →L[ℂ] H) :
    (⨆ lam : ι → ℂ, jointKer (tupleShift T lam)) =
      ⨆ lam ∈ ContinuousLinearMap.jointPointSpectrum ℂ T, jointKer (tupleShift T lam) := by
  refine le_antisymm (iSup_le fun lam ↦ ?_)
    (iSup₂_le fun lam _ ↦ le_iSup (fun μ ↦ jointKer (tupleShift T μ)) lam)
  by_cases hbot : jointKer (tupleShift T lam) = ⊥
  · rw [hbot]; exact bot_le
  · have hmem : lam ∈ ContinuousLinearMap.jointPointSpectrum ℂ T :=
      (ContinuousLinearMap.mem_jointPointSpectrum_iff (𝕜 := ℂ)).mpr hbot
    exact le_iSup₂ (f := fun μ _ ↦ jointKer (tupleShift T μ)) lam hmem

/-- `jointEigenspaceClosure T` equals the topological closure of
`⨆ λ ∈ jointPointSpectrum ℂ T, jointKer (tupleShift T λ)`. -/
theorem jointEigenspaceClosure_eq_biSup_jointPointSpectrum {ι : Type*} (T : ι → H →L[ℂ] H) :
    jointEigenspaceClosure T =
      Submodule.topologicalClosure
        (⨆ lam ∈ ContinuousLinearMap.jointPointSpectrum ℂ T, jointKer (tupleShift T lam)) := by
  rw [jointEigenspaceClosure_def, iSup_jointKer_tupleShift_eq_biSup_jointPointSpectrum]

end JointEigenspaceClosureDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance instCompleteSpaceJointEigenspaceClosure {ι : Type*} (T : ι → H →L[ℂ] H) :
    CompleteSpace (jointEigenspaceClosure T) :=
  (isClosed_jointEigenspaceClosure T).completeSpace_coe

/-- Distinct joint eigenspaces of a sum-hyponormal tuple are mutually orthogonal. -/
theorem IsSumHyponormal.inner_eq_zero_of_mem_jointKer_tupleShift {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T) {lam μ : ι → ℂ} (hne : lam ≠ μ)
    {x y : H} (hx : x ∈ jointKer (tupleShift T lam)) (hy : y ∈ jointKer (tupleShift T μ)) :
    ⟪x, y⟫_ℂ = 0 := by
  have hex : ∃ j : ι, lam j ≠ μ j := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j, hj⟩ := hex
  have hx' := (ContinuousLinearMap.mem_jointKer_iff.mp hx) j
  simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
    sub_eq_zero] at hx'
  have hy_adj :=
    ContinuousLinearMap.mem_jointKer_iff.mp (hT.jointKer_tupleShift_le_tupleAdjoint μ hy) j
  simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
    ContinuousLinearMap.tupleAdjoint_apply, sub_eq_zero] at hy_adj
  have hinner : star (lam j) * ⟪x, y⟫_ℂ = star (μ j) * ⟪x, y⟫_ℂ := by
    calc star (lam j) * ⟪x, y⟫_ℂ = ⟪lam j • x, y⟫_ℂ := (inner_smul_left _ _ _).symm
      _ = ⟪T j x, y⟫_ℂ := by rw [hx']
      _ = ⟪x, (T j).adjoint y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right (T j) x y).symm
      _ = ⟪x, star (μ j) • y⟫_ℂ := by rw [hy_adj, Pi.star_apply]
      _ = star (μ j) * ⟪x, y⟫_ℂ := inner_smul_right _ _ _
  have hsub : (star (lam j) - star (μ j)) * ⟪x, y⟫_ℂ = 0 := by
    rw [sub_mul, hinner, sub_self]
  rcases mul_eq_zero.mp hsub with hcoef | h0
  · exact absurd (star_injective (sub_eq_zero.mp hcoef)) hj
  · exact h0

omit [CompleteSpace H] in
private lemma topologicalClosure_iSup_invt {ι_idx : Type*} (E : ι_idx → Submodule ℂ H)
    (A : H →L[ℂ] H) (hE : ∀ lam, ∀ x ∈ E lam, A x ∈ E lam) :
    ∀ x ∈ (⨆ lam, E lam).topologicalClosure, A x ∈ (⨆ lam, E lam).topologicalClosure := by
  intro x hx
  change x ∈ ((⨆ lam, E lam).topologicalClosure.comap (A : H →ₗ[ℂ] H))
  refine (Submodule.topologicalClosure_minimal (⨆ lam, E lam) (iSup_le fun lam y hy ↦ ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage A.continuous)) hx
  exact Submodule.le_topologicalClosure _ (le_iSup E lam (hE lam y hy))

/-- For any sum-hyponormal tuple `T`, `jointEigenspaceClosure T` reduces `T`. -/
theorem IsSumHyponormal.isTupleReducing_jointEigenspaceClosure {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T) :
    IsTupleReducing T (jointEigenspaceClosure T) := by
  rw [isTupleReducing_iff_invariant_and_tupleAdjoint]
  refine ⟨fun j x hx ↦ topologicalClosure_iSup_invt (fun lam ↦ jointKer (tupleShift T lam))
      (T j) (fun lam ↦ isTupleInvariant_jointKer_tupleShift (isSumHyponormal_iff.mp hT).1 lam j)
      x hx,
    fun j x hx ↦ ?_⟩
  rw [ContinuousLinearMap.tupleAdjoint_apply]
  refine topologicalClosure_iSup_invt (fun lam ↦ jointKer (tupleShift T lam)) ((T j).adjoint)
    (fun lam y hy ↦ ?_) x hx
  have hadj :=
    ContinuousLinearMap.mem_jointKer_iff.mp (hT.jointKer_tupleShift_le_tupleAdjoint lam hy) j
  simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
    ContinuousLinearMap.tupleAdjoint_apply, sub_eq_zero] at hadj
  rw [hadj]
  exact (jointKer (tupleShift T lam)).smul_mem (star (lam j)) hy

/-- For any sum-hyponormal tuple `T`, the restriction of `T` to `jointEigenspaceClosure T` is a
normal tuple. -/
theorem IsSumHyponormal.isNormalTuple_tupleRestrict_jointEigenspaceClosure {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hM_red : IsTupleReducing T (jointEigenspaceClosure T)) :
    IsNormalTuple (ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant) := by
  have hM_adj : IsTupleInvariant (tupleAdjoint T) (jointEigenspaceClosure T) :=
    ((isTupleReducing_iff_invariant_and_tupleAdjoint T _).mp hM_red).2
  refine isNormalTuple_iff.mpr
    ⟨ContinuousLinearMap.isCommutingTuple_tupleRestrict hM_red.isTupleInvariant
      (isSumHyponormal_iff.mp hT).1, fun j ↦ ?_⟩
  rw [isStarNormal_iff_selfCommutator_eq_zero]
  have hker : jointEigenspaceClosure T ≤ LinearMap.ker ((selfCommutator (T j) : H →L[ℂ] H) :
      H →ₗ[ℂ] H) := by
    rw [jointEigenspaceClosure_def]
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun lam x hx ↦ ?_)
      (selfCommutator (T j)).isClosed_ker
    rw [LinearMap.mem_ker]
    have hx' := (ContinuousLinearMap.mem_jointKer_iff.mp hx) j
    simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
      sub_eq_zero] at hx'
    have hadj :=
      ContinuousLinearMap.mem_jointKer_iff.mp (hT.jointKer_tupleShift_le_tupleAdjoint lam hx) j
    simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
      ContinuousLinearMap.tupleAdjoint_apply, sub_eq_zero] at hadj
    rw [ContinuousLinearMap.coe_coe, selfCommutator_apply, hx', hadj, map_smul, map_smul, hx',
      hadj, smul_smul, smul_smul, mul_comm, sub_self]
  ext x
  have hadj_r :
      (ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant j).adjoint =
        (T j).adjoint.restrict
          (fun y hy ↦ by simpa [ContinuousLinearMap.tupleAdjoint_apply] using hM_adj j y hy) := by
    rw [ContinuousLinearMap.tupleRestrict_apply]
    exact ContinuousLinearMap.adjoint_restrict (hM_red.isTupleInvariant j)
      (fun y hy ↦ by simpa [ContinuousLinearMap.tupleAdjoint_apply] using hM_adj j y hy)
  simp only [selfCommutator_apply, zero_apply, ZeroMemClass.coe_zero, Submodule.coe_sub, hadj_r,
    ContinuousLinearMap.restrict_apply, ContinuousLinearMap.coe_tupleRestrict_apply]
  rw [← selfCommutator_apply (T j) (x : H)]
  exact LinearMap.mem_ker.mp (hker x.2)

/-- **Theorem 2.2** of `arXiv:2609.19287v1`: every sum-hyponormal `d`-tuple of
compact operators decomposes along `M = jointEigenspaceClosure T` into a normal `d`-tuple on `M`
and a completely nonnormal, sum-hyponormal `d`-tuple on `Mᗮ` with Taylor spectrum contained in `{0}`
(hence quasinilpotent whenever `Nontrivial Mᗮ`). -/
theorem IsSumHyponormal.compact_decomposition {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : IsSumHyponormal T) (hcpt : ∀ j, IsCompactOperator (T j)) :
    IsTupleReducing T (jointEigenspaceClosure T) ∧
      ∀ hM_red : IsTupleReducing T (jointEigenspaceClosure T),
        let S := ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal
        IsNormalTuple (ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant) ∧
          IsSumHyponormal S ∧ IsCompletelyNonnormalTuple S ∧
            ContinuousLinearMap.taylorSpectrum S ⊆ {0} ∧
              (Nontrivial (jointEigenspaceClosure T)ᗮ → IsQuasinilpotentTuple S) := by
  let M := jointEigenspaceClosure T
  have hM_red0 : IsTupleReducing T M := hT.isTupleReducing_jointEigenspaceClosure
  refine ⟨hM_red0, fun hM_red ↦ ?_⟩
  let S : Fin d → Mᗮ →L[ℂ] Mᗮ :=
    ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal
  have hS_sh : IsSumHyponormal S := hT.tupleRestrict hM_red.isTupleInvariant_orthogonal
  have hS_comm : IsCommutingTuple S := (isSumHyponormal_iff.mp hS_sh).1
  have hS_cpt : ∀ j, IsCompactOperator (S j) := fun j ↦ by
    change IsCompactOperator
      (ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal j)
    rw [ContinuousLinearMap.tupleRestrict_apply]
    exact (hcpt j).restrict' (hM_red.isTupleInvariant_orthogonal j)
  have hspec_sub : ContinuousLinearMap.taylorSpectrum S ⊆ {0} := by
    intro μ hμ
    by_contra hμ0
    obtain ⟨v, hv_ne, hv_eig⟩ :=
      ContinuousLinearMap.exists_jointEigenvector_of_mem_taylorSpectrum_of_isCompactOperator
        hS_comm.apply hS_cpt hμ hμ0
    have hv_ker : (v : H) ∈ jointKer (tupleShift T μ) := by
      rw [ContinuousLinearMap.mem_jointKer_iff]
      intro j
      simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
        sub_eq_zero]
      rw [← ContinuousLinearMap.coe_tupleRestrict_apply hM_red.isTupleInvariant_orthogonal j v]
      exact congrArg Subtype.val (hv_eig j)
    have hv_M : (v : H) ∈ M :=
      Submodule.le_topologicalClosure _ (le_iSup (fun lam ↦ jointKer (tupleShift T lam)) μ hv_ker)
    have hv_bot : (v : H) ∈ M ⊓ Mᗮ := ⟨hv_M, v.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hv_bot
    exact hv_ne (Subtype.ext hv_bot)
  have hS_cn : IsCompletelyNonnormalTuple S := by
    rw [isCompletelyNonnormalTuple_iff]
    intro L _ hL_ne hL_red hL_norm
    let S_L : Fin d → L →L[ℂ] L := ContinuousLinearMap.tupleRestrict hL_red.isTupleInvariant
    by_cases hall0 : ∀ j : Fin d, S_L j = 0
    · obtain ⟨w, hwL, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_ne
      have hw_ker : (w : H) ∈ jointKer (tupleShift T 0) := by
        rw [ContinuousLinearMap.mem_jointKer_iff]
        intro j
        simp only [ContinuousLinearMap.tupleShift_apply, Pi.zero_apply, zero_smul, sub_zero]
        have hj : S_L j ⟨w, hwL⟩ = 0 := by rw [hall0 j]; rfl
        have hj1 : ((S_L j ⟨w, hwL⟩ : L) : H) = 0 := congrArg Subtype.val (congrArg Subtype.val hj)
        simpa [S_L, S, ContinuousLinearMap.coe_tupleRestrict_apply] using hj1
      have hw_M : (w : H) ∈ M :=
        Submodule.le_topologicalClosure _ (le_iSup (fun lam ↦ jointKer (tupleShift T lam)) 0 hw_ker)
      have hw_bot : (w : H) ∈ M ⊓ Mᗮ := ⟨hw_M, w.2⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hw_bot
      exact hw_ne (Subtype.ext hw_bot)
    · have hex : ∃ j₀ : Fin d, S_L j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hall0 h
      obtain ⟨j₀, hj₀⟩ := hex
      have hSL_cpt : IsCompactOperator (S_L j₀) := by
        change IsCompactOperator (ContinuousLinearMap.tupleRestrict hL_red.isTupleInvariant j₀)
        rw [ContinuousLinearMap.tupleRestrict_apply]
        exact (hS_cpt j₀).restrict' (hL_red.isTupleInvariant j₀)
      have hSL_comm : IsCommutingTuple S_L := (isNormalTuple_iff.mp hL_norm).1
      have hSL_norm : (S_L j₀).IsNormaloid :=
        (((isNormalTuple_iff.mp hL_norm).2 j₀).isQuasinormal.isHyponormal.isParanormal.isKParanormal
          le_rfl).isNormaloid
      obtain ⟨c, v, hc_norm, hv_norm, hv_eig⟩ :=
        hSL_cpt.exists_unit_eigenvector_of_isNormaloid hSL_norm hj₀
      have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (hc_norm.symm ▸ norm_ne_zero_iff.mpr hj₀)
      let E : Submodule ℂ L := Module.End.eigenspace (S_L j₀ : L →ₗ[ℂ] L) c
      have hE_inv : IsTupleInvariant S_L E := fun k x hx ↦ by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        change S_L j₀ (S_L k x) = c • S_L k x
        rw [show S_L j₀ (S_L k x) = S_L k (S_L j₀ x) from
            DFunLike.congr_fun (hSL_comm.apply j₀ k).eq x,
          show S_L j₀ x = c • x from hx, map_smul]
      have : FiniteDimensional ℂ E := hSL_cpt.finiteDimensional_eigenspace hc_ne
      have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
      have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
      have hv_mem : v ∈ E := Module.End.mem_eigenspace_iff.mpr hv_eig
      have : Nontrivial E := ⟨⟨⟨v, hv_mem⟩, 0, fun h0 ↦ hv_ne (congrArg Subtype.val h0)⟩⟩
      let S_E : Fin d → E →L[ℂ] E := ContinuousLinearMap.tupleRestrict hE_inv
      have hSE_comm : IsCommutingTuple S_E :=
        ContinuousLinearMap.isCommutingTuple_tupleRestrict hE_inv hSL_comm
      obtain ⟨μ, u, hu_norm, hu_eig⟩ :=
        ContinuousLinearMap.exists_common_unit_eigenvector_of_finiteDimensional hSE_comm
      have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
      have hu_ker : (((u : L) : Mᗮ) : H) ∈ jointKer (tupleShift T μ) := by
        rw [ContinuousLinearMap.mem_jointKer_iff]
        intro j
        simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
          sub_eq_zero]
        have hj1 : ((((S_E j u : E) : L) : Mᗮ) : H) = ((((μ j • u : E) : L) : Mᗮ) : H) :=
          congrArg Subtype.val (congrArg Subtype.val (congrArg Subtype.val (hu_eig j)))
        simpa [S_E, S_L, S, ContinuousLinearMap.coe_tupleRestrict_apply] using hj1
      have hu_M : (((u : L) : Mᗮ) : H) ∈ M :=
        Submodule.le_topologicalClosure _ (le_iSup (fun lam ↦ jointKer (tupleShift T lam)) μ hu_ker)
      have hu_bot : (((u : L) : Mᗮ) : H) ∈ M ⊓ Mᗮ := ⟨hu_M, ((u : L) : Mᗮ).2⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hu_bot
      exact hu_ne (Subtype.ext (Subtype.ext (Subtype.ext hu_bot)))
  refine ⟨hT.isNormalTuple_tupleRestrict_jointEigenspaceClosure hM_red, hS_sh, hS_cn, hspec_sub,
    fun hnt ↦ ⟨hS_comm, ?_⟩⟩
  obtain ⟨μ, hμ⟩ := ContinuousLinearMap.nonempty_taylorSpectrum hS_comm.apply
  have hμ0 : μ = 0 := hspec_sub hμ
  exact Set.Subset.antisymm hspec_sub (Set.singleton_subset_iff.mpr (hμ0 ▸ hμ))

end CompactDecomposition

/-! ### 5. Remark on Chain Decompositions and Spectral Peeling -/

section ChainDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma conj_comm_and_adj_of_linearIsometryEquiv {ι : Type*}
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) {A : ι → E →L[ℂ] E} {B : ι → F →L[ℂ] F}
    (hconj : ∀ j x, B j (e x) = e (A j x)) :
    (IsCommutingTuple A ↔ IsCommutingTuple B) ∧
      ∀ j x, (B j).adjoint (e x) = e ((A j).adjoint x) := by
  refine ⟨?_, fun j x ↦ ?_⟩
  · simp only [ContinuousLinearMap.isCommutingTuple_iff, commute_iff_eq]
    refine ⟨fun h j k ↦ ContinuousLinearMap.ext fun y ↦ ?_,
      fun h j k ↦ ContinuousLinearMap.ext fun x ↦ ?_⟩
    · have h1 : A j (A k (e.symm y)) = A k (A j (e.symm y)) :=
        DFunLike.congr_fun (h j k) (e.symm y)
      change B j (B k y) = B k (B j y)
      rw [← e.apply_symm_apply y, hconj k, hconj j, hconj j, hconj k, h1]
    · apply e.injective
      have h1 : B j (B k (e x)) = B k (B j (e x)) := DFunLike.congr_fun (h j k) (e x)
      rw [hconj k, hconj j, hconj j, hconj k] at h1
      exact h1
  · apply ext_inner_right ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left, ← e.apply_symm_apply y, hconj j,
      e.inner_map_map, e.inner_map_map, ContinuousLinearMap.adjoint_inner_left]

private lemma isSumNormal_iff_of_linearIsometryEquiv {ι : Type*} [Fintype ι]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) {A : ι → E →L[ℂ] E} {B : ι → F →L[ℂ] F}
    (hconj : ∀ j x, B j (e x) = e (A j x)) :
    IsSumNormal A ↔ IsSumNormal B := by
  obtain ⟨hcomm, hadj⟩ := conj_comm_and_adj_of_linearIsometryEquiv e hconj
  rw [isSumNormal_iff_forall_sum_norm_sq_eq, isSumNormal_iff_forall_sum_norm_sq_eq]
  refine and_congr hcomm ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · have hxy := h (e.symm y)
    have h1 (j : ι) : ‖B j y‖ = ‖A j (e.symm y)‖ := by
      conv_lhs => rw [← e.apply_symm_apply y, hconj j, e.norm_map]
    have h2 (j : ι) : ‖(B j).adjoint y‖ = ‖(A j).adjoint (e.symm y)‖ := by
      conv_lhs => rw [← e.apply_symm_apply y, hadj j, e.norm_map]
    simp_rw [h1, h2]; exact hxy
  · have hxy := h (e x)
    have h1 (j : ι) : ‖B j (e x)‖ = ‖A j x‖ := by rw [hconj j, e.norm_map]
    have h2 (j : ι) : ‖(B j).adjoint (e x)‖ = ‖(A j).adjoint x‖ := by rw [hadj j, e.norm_map]
    simp_rw [h1, h2] at hxy; exact hxy

private lemma isNormalTuple_iff_of_linearIsometryEquiv {ι : Type*}
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) {A : ι → E →L[ℂ] E} {B : ι → F →L[ℂ] F}
    (hconj : ∀ j x, B j (e x) = e (A j x)) :
    IsNormalTuple A ↔ IsNormalTuple B := by
  obtain ⟨hcomm, hadj⟩ := conj_comm_and_adj_of_linearIsometryEquiv e hconj
  simp only [isNormalTuple_iff, isStarNormal_iff_selfCommutator_eq_zero]
  refine and_congr hcomm ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · ext y
    have h1 := DFunLike.congr_fun (h j) (e.symm y)
    simp only [selfCommutator_apply, zero_apply] at h1 ⊢
    rw [← e.apply_symm_apply y, hconj j, hadj j, hadj j, hconj j, ← map_sub, h1, map_zero]
  · ext x; apply e.injective
    have h1 := DFunLike.congr_fun (h j) (e x)
    simp only [selfCommutator_apply, zero_apply] at h1 ⊢
    rw [hconj j, hadj j, hadj j, hconj j, ← map_sub] at h1
    exact h1.trans (map_zero e).symm

/-- Non-compact witness showing `sum-hyponormality.tex:382` relies on the false `rem-1`(b)
parenthetical without using compactness: `IsSumNormal T` alone does not pass to `T|_{M_j}` even
along a dense chain with 1-dim gaps (`M_{j+1} ⊓ M_jᗮ`). Notice `L372` assumes compactness. -/
theorem exists_isSumNormal_denseChain_not_isSumNormal_restrict :
    ∃ (T : Fin 1 → WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
          WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2))
      (M : ℕ → Submodule ℂ (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)))
      (_ : ∀ j, CompleteSpace (M j)) (hM_inv : ∀ j, IsTupleInvariant T (M j)),
      IsSumNormal T ∧ Monotone M ∧
        (∀ j, IsClosed (M j : Set (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)))) ∧
        (∀ j, FiniteDimensional ℂ ((M (j + 1) ⊓ (M j)ᗮ : Submodule ℂ _))) ∧
        (⨆ j, M j).topologicalClosure = ⊤ ∧ ¬ IsSumNormal (tupleRestrict (hM_inv 0)) := by
  let H₀ := WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)
  let U : H₀ →L[ℂ] H₀ := lp.bilateralShiftProd
  let T : Fin 1 → H₀ →L[ℂ] H₀ := fun _ ↦ U
  let M : ℕ → Submodule ℂ H₀ := fun j ↦
    { carrier := {z : H₀ | ∀ n : ℕ, j ≤ n → (z.snd : ℕ → ℂ) n = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {a b} ha hb n hn ↦ by
        change (a.snd : ℕ → ℂ) n + (b.snd : ℕ → ℂ) n = 0
        rw [ha n hn, hb n hn, add_zero]
      smul_mem' := fun c x hx n hn ↦ by
        change c * (x.snd : ℕ → ℂ) n = 0
        rw [hx n hn, mul_zero] }
  have hM_cl (j : ℕ) : IsClosed (M j : Set H₀) := by
    have hset : (M j : Set H₀) = ⋂ (n : ℕ) (_ : j ≤ n),
        (fun z : H₀ ↦ (z.snd : ℕ → ℂ) n) ⁻¹' {0} := by
      ext z
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      rfl
    rw [hset]
    refine isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage ?_
    refine continuous_iff_continuousAt.mpr fun z ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {y} hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hdiff : ‖(y.snd : ℕ → ℂ) n - (z.snd : ℕ → ℂ) n‖ ≤ ‖y - z‖ := by
      calc ‖(y.snd : ℕ → ℂ) n - (z.snd : ℕ → ℂ) n‖
          = ‖((y - z).snd : ℕ → ℂ) n‖ := rfl
        _ ≤ ‖(y - z).snd‖ := lp.norm_apply_le_norm (by norm_num) (y - z).snd n
        _ ≤ ‖y - z‖ := WithLp.norm_snd_le _ (y - z)
    exact hdiff.trans_lt hy
  have hM_cs (j : ℕ) : CompleteSpace (M j) := (hM_cl j).completeSpace_coe
  have hM_mono : Monotone M := fun i j hij z hz n hn ↦ hz n (hij.trans hn)
  have hM_inv (j : ℕ) : IsTupleInvariant T (M j) := fun k z hz n hn ↦ by
    fin_cases k
    change ((lp.bilateralShiftProd z).snd : ℕ → ℂ) n = 0
    rw [lp.bilateralShiftProd_apply, WithLp.toLp_snd, lp.unilateralLeftShift_apply]
    exact hz (n + 1) (Nat.le_trans hn (Nat.le_succ n))
  have hT_sn : IsSumNormal T := by
    rw [isSumNormal_fin_one_iff, isStarNormal_iff, commute_iff_eq]
    exact lp.star_mul_bilateralShiftProd.trans lp.bilateralShiftProd_mul_star.symm
  have hgap_fd (j : ℕ) : FiniteDimensional ℂ ((M (j + 1) ⊓ (M j)ᗮ : Submodule ℂ H₀)) := by
    let v : H₀ := WithLp.toLp 2 (0, lp.single 2 j (1 : ℂ))
    have hle : M (j + 1) ⊓ (M j)ᗮ ≤ Submodule.span ℂ {v} := by
      intro z ⟨hz1, hz2⟩
      have hfst : z.fst = 0 := by
        let w : H₀ := WithLp.toLp 2 (z.fst, 0)
        have h0 := hz2 w (fun _ _ ↦ rfl)
        dsimp only [w] at h0
        rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp] at h0
        change ⟪z.fst, z.fst⟫_ℂ + ⟪(0 : lp (fun _ : ℕ ↦ ℂ) 2), z.snd⟫_ℂ = 0 at h0
        rw [inner_zero_left, add_zero, inner_self_eq_zero] at h0; exact h0
      have hsnd_lt (n : ℕ) (hn : n < j) : (z.snd : ℕ → ℂ) n = 0 := by
        let w : H₀ := WithLp.toLp 2 (0, lp.single 2 n ((z.snd : ℕ → ℂ) n))
        have hw : w ∈ M j := fun m hm ↦ by
          change (lp.single 2 n ((z.snd : ℕ → ℂ) n) : ℕ → ℂ) m = 0; simp [show m ≠ n by omega]
        have h0 := hz2 w hw; dsimp only [w] at h0
        rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, zero_add,
          lp.inner_single_left] at h0; simpa using h0
      have hz_eq : z = ((z.snd : ℕ → ℂ) j) • v := by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (hfst.trans (by
          change (0 : lp (fun _ : ℕ ↦ ℂ) 2) = ((((z.snd : ℕ → ℂ) j) • v).ofLp).1
          rw [WithLp.ofLp_smul]; simp [v])) (Subtype.ext (funext fun n ↦ ?_))
        change (z.snd : ℕ → ℂ) n = ((z.snd : ℕ → ℂ) j) * (lp.single 2 j (1 : ℂ) : ℕ → ℂ) n
        rcases lt_trichotomy n j with hlt | rfl | hgt
        · simp [hsnd_lt n hlt, hlt.ne]
        · simp
        · simp [hz1 n hgt, hgt.ne']
      rw [hz_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    exact Submodule.finiteDimensional_of_le hle
  have hdense : (⨆ j, M j).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro z hz
    have hfst : z.fst = 0 := by
      let w : H₀ := WithLp.toLp 2 (z.fst, 0)
      have h0 := hz w (Submodule.mem_iSup_of_mem 0 (fun _ _ ↦ rfl)); dsimp only [w] at h0
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp] at h0
      change ⟪z.fst, z.fst⟫_ℂ + ⟪(0 : lp (fun _ : ℕ ↦ ℂ) 2), z.snd⟫_ℂ = 0 at h0
      rw [inner_zero_left, add_zero, inner_self_eq_zero] at h0; exact h0
    have hsnd (n : ℕ) : (z.snd : ℕ → ℂ) n = 0 := by
      let w : H₀ := WithLp.toLp 2 (0, lp.single 2 n ((z.snd : ℕ → ℂ) n))
      have hw : w ∈ ⨆ j, M j := Submodule.mem_iSup_of_mem (n + 1) fun m hm ↦ by
        change (lp.single 2 n ((z.snd : ℕ → ℂ) n) : ℕ → ℂ) m = 0; simp [show m ≠ n by omega]
      have h0 := hz w hw; dsimp only [w] at h0
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, zero_add,
        lp.inner_single_left] at h0; simpa using h0
    rw [Submodule.mem_bot]
    exact WithLp.ofLp_injective 2 (Prod.ext hfst (Subtype.ext (funext hsnd)))
  have hnot : ¬ IsSumNormal (tupleRestrict (hM_inv 0)) := by
    rw [isSumNormal_iff_forall_sum_norm_sq_eq]
    rintro ⟨_, hsq⟩
    let f₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
    let z₀ : H₀ := WithLp.toLp 2 (f₀, 0)
    let e₀ : M 0 := ⟨z₀, fun _ _ ↦ rfl⟩
    have heq := hsq e₀
    have hadj0 : (tupleRestrict (hM_inv 0) 0).adjoint e₀ = 0 := by
      apply ext_inner_right ℂ; intro y
      rw [inner_zero_left, ContinuousLinearMap.adjoint_inner_left, Submodule.coe_inner,
        ContinuousLinearMap.coe_tupleRestrict_apply]
      have hy : y.1.snd = 0 := Subtype.ext (funext fun n ↦ y.2 n (Nat.zero_le n))
      change ⟪z₀, lp.bilateralShiftProd y.1⟫_ℂ = 0
      rw [lp.bilateralShiftProd_apply, hy, map_zero, add_zero, map_zero, WithLp.prod_inner_apply]
      simp [z₀, f₀, lp.inner_single_left, lp.unilateralShift_apply_zero]
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hadj0, norm_zero, zero_pow two_ne_zero,
      sq_eq_zero_iff, norm_eq_zero] at heq
    have h1 : (((tupleRestrict (hM_inv 0) 0 e₀ : M 0) : H₀).fst : ℕ → ℂ) 1 = 1 := by
      rw [ContinuousLinearMap.coe_tupleRestrict_apply]
      change ((lp.bilateralShiftProd z₀).fst : ℕ → ℂ) 1 = 1
      rw [lp.bilateralShiftProd_apply, WithLp.toLp_fst]
      simp [z₀, lp.unilateralShift_apply_succ, f₀]
    have h0 : (((tupleRestrict (hM_inv 0) 0 e₀ : M 0) : H₀).fst : ℕ → ℂ) 1 = 0 := by rw [heq]; rfl
    exact one_ne_zero (h1.symm.trans h0)
  exact ⟨T, M, hM_cs, hM_inv, hT_sn, hM_mono, hM_cl, hgap_fd, hdense, hnot⟩

omit [CompleteSpace H] in
/-- Pure Hilbert-space chain decomposition (`sum-hyponormality.tex:384–387`): for any monotone
sequence of closed subspaces `M : ℕ → Submodule ℂ H`, the initial subspace `M 0` and the gaps
`M (j + 1) ⊓ (M j)ᗮ` are pairwise orthogonal, and density of `⋃ j, M j` gives density of their
orthogonal sum. -/
theorem chain_pairwise_orthogonal_and_topologicalClosure {M : ℕ → Submodule ℂ H}
    (hM_mono : Monotone M) [∀ j, CompleteSpace (M j)] :
    (∀ j, M 0 ⟂ (M (j + 1) ⊓ (M j)ᗮ)) ∧
      (∀ i j, i ≠ j → (M (i + 1) ⊓ (M i)ᗮ) ⟂ (M (j + 1) ⊓ (M j)ᗮ)) ∧
      ((⨆ j, M j).topologicalClosure = ⊤ →
        (M 0 ⊔ ⨆ j, (M (j + 1) ⊓ (M j)ᗮ)).topologicalClosure = ⊤) := by
  refine ⟨fun j x hx y hy ↦
      inner_eq_zero_symm.mp ((M j).mem_orthogonal _ |>.mp hy.2 x (hM_mono (Nat.zero_le j) hx)),
    fun i j hij x hx y hy ↦ ?_, fun htop ↦ ?_⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact inner_eq_zero_symm.mp ((M j).mem_orthogonal _ |>.mp hy.2 x (hM_mono hlt hx.1))
    · exact absurd rfl hij
    · exact (M i).mem_orthogonal _ |>.mp hx.2 y (hM_mono hgt hy.1)
  · have hle : ∀ n : ℕ, M n ≤ M 0 ⊔ ⨆ j, (M (j + 1) ⊓ (M j)ᗮ) := by
      intro n
      induction n with
      | zero => exact le_sup_left
      | succ n ih =>
        have hstep : M (n + 1) = M n ⊔ ((M n)ᗮ ⊓ M (n + 1)) :=
          (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hM_mono (Nat.le_succ n))).symm
        rw [hstep, inf_comm]
        exact sup_le ih (le_trans (le_iSup (fun j ↦ M (j + 1) ⊓ (M j)ᗮ) n) le_sup_right)
    exact top_unique (htop ▸ Submodule.topologicalClosure_mono (iSup_le hle))

omit [CompleteSpace H] in
/-- **Repaired chain decomposition (`Remark \ref{sect2}` / `sum-hyponormality.tex:371–398`)**:
given a monotone sequence `M : ℕ → Submodule ℂ H` of closed `T`-invariant subspaces with
finite-dimensional gaps `M (j + 1) ⊓ (M j)ᗮ` such that each `tupleRestrict (hM_inv (j + 1))` is
sum-normal, every `M_j_in := (M j).comap (M (j + 1)).subtype` reduces
`tupleRestrict (hM_inv (j + 1))`, each `tupleRestrict (hM_inv j)` is sum-normal, each gap
restriction is normal, and the orthogonal direct-sum decomposition holds. -/
theorem IsSumNormal.chain_decomposition {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    {M : ℕ → Submodule ℂ H} (hM_mono : Monotone M) [∀ j, CompleteSpace (M j)]
    (hM_inv : ∀ j, IsTupleInvariant T (M j))
    (hgap_fd : ∀ j, FiniteDimensional ℂ ((M (j + 1) ⊓ (M j)ᗮ : Submodule ℂ H)))
    (hM_sn : ∀ j, IsSumNormal (tupleRestrict (hM_inv (j + 1)))) :
    (∀ j,
      let M_j_in : Submodule ℂ (M (j + 1)) := (M j).comap (M (j + 1)).subtype
      IsTupleReducing (tupleRestrict (hM_inv (j + 1))) M_j_in ∧
        IsSumNormal (tupleRestrict (hM_inv j)) ∧
        ∀ hgap_inv : IsTupleInvariant T (M (j + 1) ⊓ (M j)ᗮ),
          IsNormalTuple (tupleRestrict hgap_inv)) ∧
      (∀ j, M 0 ⟂ (M (j + 1) ⊓ (M j)ᗮ)) ∧
      (∀ i j, i ≠ j → (M (i + 1) ⊓ (M i)ᗮ) ⟂ (M (j + 1) ⊓ (M j)ᗮ)) ∧
      ((⨆ j, M j).topologicalClosure = ⊤ →
        (M 0 ⊔ ⨆ j, (M (j + 1) ⊓ (M j)ᗮ)).topologicalClosure = ⊤) := by
  refine ⟨fun j ↦ ?_, chain_pairwise_orthogonal_and_topologicalClosure hM_mono⟩
  intro M_j_in
  have hcl_in : IsClosed (M_j_in : Set (M (j + 1))) :=
    (M j).isClosed_of_hasOrthogonalProjection.preimage continuous_subtype_val
  have : CompleteSpace M_j_in := hcl_in.completeSpace_coe
  have hM_in_inv : IsTupleInvariant (tupleRestrict (hM_inv (j + 1))) M_j_in := fun k x hx ↦ by
    change ((tupleRestrict (hM_inv (j + 1)) k x : M (j + 1)) : H) ∈ M j
    rw [ContinuousLinearMap.coe_tupleRestrict_apply]
    exact hM_inv j k (x : H) hx
  let e_gap : M_j_inᗮ ≃ₗᵢ[ℂ] (M (j + 1) ⊓ (M j)ᗮ : Submodule ℂ H) :=
    { toFun := fun x ↦ ⟨(x.1 : H), x.1.2, fun y hy ↦ by
        let y' : M (j + 1) := ⟨y, hM_mono (Nat.le_succ j) hy⟩
        have hy' : y' ∈ M_j_in := hy
        exact x.2 y' hy'⟩
      invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, fun y hy ↦ z.2.2 (y : H) hy⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have : FiniteDimensional ℂ M_j_inᗮ :=
    let _ := hgap_fd j
    e_gap.symm.toLinearEquiv.finiteDimensional
  obtain ⟨hred_in, hsn_in, hnorm_orth_in⟩ :=
    (hM_sn j).splitting_finiteDimensional_orthogonal hM_in_inv
  have hM_in_orth_inv : IsTupleInvariant (tupleRestrict (hM_inv (j + 1))) M_j_inᗮ :=
    hred_in.isTupleInvariant_orthogonal
  let e_sub : M_j_in ≃ₗᵢ[ℂ] M j :=
    { toFun := fun x ↦ ⟨(x.1 : H), x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hM_mono (Nat.le_succ j) y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have hsn_j : IsSumNormal (tupleRestrict (hM_inv j)) :=
    (isSumNormal_iff_of_linearIsometryEquiv e_sub fun k x ↦ by
      apply Subtype.ext
      rw [ContinuousLinearMap.coe_tupleRestrict_apply]
      change T k (x.1 : H) = ((tupleRestrict hM_in_inv k x : M (j + 1)) : H)
      rw [ContinuousLinearMap.coe_tupleRestrict_apply,
        ContinuousLinearMap.coe_tupleRestrict_apply]).mp hsn_in
  refine ⟨hred_in, hsn_j, fun hgap_inv ↦ ?_⟩
  have : CompleteSpace (M (j + 1) ⊓ (M j)ᗮ : Submodule ℂ H) :=
    let _ := hgap_fd j
    FiniteDimensional.completeSpace ℂ _
  exact (isNormalTuple_iff_of_linearIsometryEquiv e_gap fun k x ↦ by
      apply Subtype.ext
      rw [ContinuousLinearMap.coe_tupleRestrict_apply]
      change T k (x.1 : H) = ((tupleRestrict hM_in_orth_inv k x : M (j + 1)) : H)
      rw [ContinuousLinearMap.coe_tupleRestrict_apply,
        ContinuousLinearMap.coe_tupleRestrict_apply]).mp
    (hnorm_orth_in hM_in_orth_inv)

/-- **Spectral peeling for sum-hyponormal compact tuples (`sum-hyponormality.tex:397`)**: any
nonzero point `μ` in the Taylor spectrum of a compact sum-hyponormal tuple `A` yields a nonzero
joint eigenspace `K = jointKer (tupleShift A μ)` that reduces `A`, leaves `A|_{Kᗮ}` sum-hyponormal,
and satisfies `μ ∉ taylorSpectrum (A|_{Kᗮ})`. -/
theorem IsSumHyponormal.peel_nonzero_taylorSpectrum_of_isCompactOperator {d : ℕ}
    {A : Fin d → H →L[ℂ] H} (hA : IsSumHyponormal A) (hcpt : ∀ j, IsCompactOperator (A j))
    {μ : Fin d → ℂ} (hμ : μ ∈ ContinuousLinearMap.taylorSpectrum A) (hμ0 : μ ≠ 0) :
    let K := jointKer (tupleShift A μ)
    K ≠ ⊥ ∧ IsTupleReducing A K ∧
      ∀ hK_red : IsTupleReducing A K,
        IsSumHyponormal (ContinuousLinearMap.tupleRestrict hK_red.isTupleInvariant_orthogonal) ∧
          μ ∉ ContinuousLinearMap.taylorSpectrum
            (ContinuousLinearMap.tupleRestrict hK_red.isTupleInvariant_orthogonal) := by
  intro K
  have hA_comm : IsCommutingTuple A := (isSumHyponormal_iff.mp hA).1
  obtain ⟨v, hv_ne, hv_eig⟩ :=
    ContinuousLinearMap.exists_jointEigenvector_of_mem_taylorSpectrum_of_isCompactOperator
      hA_comm.apply hcpt hμ hμ0
  have hvK : v ∈ K := by
    rw [ContinuousLinearMap.mem_jointKer_iff]; intro j
    simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
      sub_eq_zero]; exact hv_eig j
  have hK_ne : K ≠ ⊥ := fun hbot ↦ hv_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hvK))
  have hK_red0 : IsTupleReducing A K := hA.isTupleReducing_jointKer_tupleShift μ
  refine ⟨hK_ne, hK_red0, fun hK_red ↦ ?_⟩
  let B := ContinuousLinearMap.tupleRestrict hK_red.isTupleInvariant_orthogonal
  have hB_sh : IsSumHyponormal B := hA.tupleRestrict hK_red.isTupleInvariant_orthogonal
  have hB_comm : IsCommutingTuple B := (isSumHyponormal_iff.mp hB_sh).1
  refine ⟨hB_sh, fun hμB ↦ ?_⟩
  have hB_cpt : ∀ j, IsCompactOperator (B j) := fun j ↦ by
    change IsCompactOperator
      (ContinuousLinearMap.tupleRestrict hK_red.isTupleInvariant_orthogonal j)
    rw [ContinuousLinearMap.tupleRestrict_apply]
    exact (hcpt j).restrict' (hK_red.isTupleInvariant_orthogonal j)
  obtain ⟨w, hw_ne, hw_eig⟩ :=
    ContinuousLinearMap.exists_jointEigenvector_of_mem_taylorSpectrum_of_isCompactOperator
      hB_comm.apply hB_cpt hμB hμ0
  have hwK : (w : H) ∈ K := by
    rw [ContinuousLinearMap.mem_jointKer_iff]; intro j
    simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
      sub_eq_zero]
    rw [← ContinuousLinearMap.coe_tupleRestrict_apply hK_red.isTupleInvariant_orthogonal j w]
    exact congrArg Subtype.val (hw_eig j)
  have hw_bot : (w : H) ∈ K ⊓ Kᗮ := ⟨hwK, w.2⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hw_bot
  exact hw_ne (Subtype.ext hw_bot)

omit [CompleteSpace H] in
/-- **Spectral peeling for sum-normal compact tuples (`sum-hyponormality.tex:397`)**: peeling a
nonzero Taylor spectral point `μ` from a compact sum-normal restriction `tupleRestrict hM₀` yields a
nonzero reducing eigenspace `K = jointKer (tupleShift (tupleRestrict hM₀) μ)` whose orthogonal
complement `Kᗮ ≤ M₀` remains sum-normal with `μ ∉ taylorSpectrum (tupleRestrict hK_orth)`. -/
theorem IsSumNormal.peel_nonzero_taylorSpectrum_of_isCompactOperator {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hcpt : ∀ j, IsCompactOperator (T j)) {M₀ : Submodule ℂ H}
    [CompleteSpace M₀] (hM₀ : IsTupleInvariant T M₀)
    (hM₀_sn : IsSumNormal (tupleRestrict hM₀)) {μ : Fin d → ℂ}
    (hμ : μ ∈ ContinuousLinearMap.taylorSpectrum (tupleRestrict hM₀)) (hμ0 : μ ≠ 0) :
    let A := tupleRestrict hM₀
    let K := jointKer (tupleShift A μ)
    K ≠ ⊥ ∧ IsTupleReducing A K ∧
      ∀ hK_red : IsTupleReducing A K,
        IsSumNormal (tupleRestrict hK_red.isTupleInvariant_orthogonal) ∧
          μ ∉ ContinuousLinearMap.taylorSpectrum
            (tupleRestrict hK_red.isTupleInvariant_orthogonal) := by
  intro A K
  have hA_cpt : ∀ j, IsCompactOperator (A j) := fun j ↦ by
    change IsCompactOperator (tupleRestrict hM₀ j)
    rw [ContinuousLinearMap.tupleRestrict_apply]
    exact (hcpt j).restrict' (hM₀ j)
  obtain ⟨hK_ne, hK_red0, hrest⟩ :=
    hM₀_sn.isSumHyponormal.peel_nonzero_taylorSpectrum_of_isCompactOperator hA_cpt hμ hμ0
  refine ⟨hK_ne, hK_red0, fun hK_red ↦ ⟨hM₀_sn.tupleRestrict_of_reducing ?_, (hrest hK_red).2⟩⟩
  have hK_cl : IsClosed (K : Set M₀) := ContinuousLinearMap.isClosed_jointKer _
  have : CompleteSpace K := hK_cl.completeSpace_coe
  rw [isTupleReducing_iff]; intro j
  exact (Submodule.isReducing_orthogonal_iff K _).mpr ((isTupleReducing_iff.mp hK_red) j)

end ChainDecomposition

/-! ### 6. Lemma `\label{prod-lem}` and Theorem 2.3 -/

section NilpotentTuples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma `\label{prod-lem}`** (`sum-hyponormality.tex:401–417`): if `T` is sum-hyponormal,
`α ≠ 0`, and `tuplePow T (α + Pi.single l 1) = 0` for every `l : Fin d`, then `tuplePow T α = 0`. -/
theorem IsSumHyponormal.tuplePow_eq_zero_of_succ {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : IsSumHyponormal T) {α : Fin d → ℕ} (hα : α ≠ 0)
    (hstep : ∀ l : Fin d, tuplePow T (α + Pi.single l 1) = 0) :
    tuplePow T α = 0 := by
  let P : H →L[ℂ] H := tuplePow T α
  have hT_comm : IsCommutingTuple T := (isSumHyponormal_iff.mp hT).1
  have hTP (l : Fin d) (x : H) : T l (P x) = 0 := by
    have hmul : T l * P = tuplePow T (α + Pi.single l 1) := by
      rw [add_comm, tuplePow_add_of_isCommutingTuple hT_comm, tuplePow_single, pow_one]
    change (T l * P) x = 0; rw [hmul, hstep l, zero_apply]
  have hTadjP (l : Fin d) (x : H) : (T l).adjoint (P x) = 0 := by
    have hle := (isSumHyponormal_iff_forall_sum_norm_sq_le.mp hT).2 (P x)
    have hrhs : ∑ k : Fin d, ‖T k (P x)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hTP k x, norm_zero, sq, mul_zero]
    rw [hrhs] at hle
    have hsq : ‖(T l).adjoint (P x)‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖(T k).adjoint (P x)‖)
        (Finset.mem_univ l)).trans hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hex : ∃ l₀ : Fin d, 1 ≤ α l₀ := by
    by_contra h; push Not at h; exact hα (funext fun l ↦ Nat.lt_one_iff.mp (h l))
  obtain ⟨l₀, hl₀⟩ := hex
  let β : Fin d → ℕ := α - Pi.single l₀ 1
  have hα_split : α = Pi.single l₀ 1 + β := by
    ext l; by_cases hl : l = l₀
    · subst hl; simp [β]; omega
    · simp [β, hl]
  have hP_fact : P = T l₀ * tuplePow T β := by
    change tuplePow T α = _
    rw [hα_split, tuplePow_add_of_isCommutingTuple hT_comm, tuplePow_single, pow_one]
  ext x; apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  calc ⟪P x, P x⟫_ℂ = ⟪T l₀ (tuplePow T β x), P x⟫_ℂ := by rw [hP_fact]; rfl
    _ = ⟪tuplePow T β x, (T l₀).adjoint (P x)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right (T l₀) _ _).symm
    _ = ⟪tuplePow T β x, 0⟫_ℂ := by rw [hTadjP l₀ x]
    _ = 0 := inner_zero_right _

/-- **Theorem 2.3** of `arXiv:2609.19287v1`: any sum-hyponormal `d`-tuple
consisting of nilpotent operators is the zero `d`-tuple. -/
theorem IsSumHyponormal.eq_zero_of_forall_isNilpotent {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : IsSumHyponormal T) (hnil : ∀ j : Fin d, IsNilpotent (T j)) :
    ∀ j : Fin d, T j = 0 := by
  classical
  by_contra hne; push Not at hne; obtain ⟨j₀, hj₀⟩ := hne
  have hex_pos : ∀ j : Fin d, ∃ n : ℕ, 1 ≤ n ∧ T j ^ n = 0 := fun j ↦ by
    obtain ⟨n, hn⟩ := hnil j; refine ⟨max n 1, le_max_right _ _, ?_⟩
    rcases le_total n 1 with hn1 | hn1
    · rw [max_eq_right hn1]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · rw [pow_one, show T j = T j * 1 from (mul_one _).symm, ← pow_zero (T j), hn, mul_zero]
      · exact hn
    · rwa [max_eq_left hn1]
  let k : Fin d → ℕ := fun j ↦ Nat.find (hex_pos j)
  have hk_pos (j : Fin d) : 1 ≤ k j := (Nat.find_spec (hex_pos j)).1
  have hk_pow (j : Fin d) : T j ^ k j = 0 := (Nat.find_spec (hex_pos j)).2
  have hk_j₀ : 1 ≤ k j₀ - 1 := by
    have hk1 : k j₀ ≠ 1 := fun h1 ↦ by
      have hp := hk_pow j₀; rw [h1, pow_one] at hp; exact hj₀ hp
    have := hk_pos j₀; omega
  let B : Finset (Fin d → ℕ) := Fintype.piFinset fun j ↦ Finset.Icc 0 (k j - 1)
  let F : Finset (Fin d → ℕ) := B.filter fun α ↦ α ≠ 0 ∧ tuplePow T α ≠ 0
  let α₀ : Fin d → ℕ := Pi.single j₀ 1
  have hα₀_B : α₀ ∈ B := Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
    by_cases hj : j = j₀
    · subst hj; simpa [α₀] using hk_j₀
    · simp [α₀, hj]⟩
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 j₀; simp [α₀] at this
  have hα₀_pow : tuplePow T α₀ ≠ 0 := by rwa [tuplePow_single, pow_one]
  have hF_ne : F.Nonempty := ⟨α₀, Finset.mem_filter.mpr ⟨hα₀_B, hα₀_ne, hα₀_pow⟩⟩
  obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_max_image F (fun α ↦ ∑ j : Fin d, α j) hF_ne
  obtain ⟨hα_B, hα_ne, hα_pow⟩ := Finset.mem_filter.mp hα_mem
  have hα_le (j : Fin d) : α j ≤ k j - 1 :=
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα_B j)).2
  have hstep : ∀ l : Fin d, tuplePow T (α + Pi.single l 1) = 0 := fun l ↦ by
    by_cases hl : α l = k l - 1
    · have hk_eq : (α + (Pi.single l 1 : Fin d → ℕ)) l = k l := by
        rw [Pi.add_apply, Pi.single_eq_same, hl]; have := hk_pos l; omega
      rw [tuplePow_def]
      refine List.prod_eq_zero (List.mem_map.mpr ⟨l, List.mem_finRange l, ?_⟩); rw [hk_eq, hk_pow l]
    · have hlt : α l < k l - 1 := lt_of_le_of_ne (hα_le l) hl
      let β : Fin d → ℕ := α + Pi.single l 1
      have hβ_B : β ∈ B := Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
        by_cases hj : j = l
        · subst hj; simp [β]; omega
        · simp [β, hj, hα_le j]⟩
      have hβ_ne : β ≠ 0 := fun h0 ↦ by have := congrFun h0 l; simp [β] at this
      have hsum_lt : (∑ j : Fin d, α j) < ∑ j : Fin d, β j := by
        have hβ_sum : ∑ j : Fin d, β j = (∑ j : Fin d, α j) + 1 := by
          simp [β, Finset.sum_add_distrib]
        omega
      by_contra hβ_pow
      exact not_lt_of_ge (hα_max β (Finset.mem_filter.mpr ⟨hβ_B, hβ_ne, hβ_pow⟩)) hsum_lt
  exact hα_pow (hT.tuplePow_eq_zero_of_succ hα_ne hstep)

end NilpotentTuples

/-! ### 7. Proposition `\label{main-1}` and Remark `\label{cyclicity-trace}` -/

section FiniteDimAndTraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isNormalTuple_of_finiteDimensional_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] {E : Type*}
      [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (T : ι → E →L[ℂ] E), Module.finrank ℂ E = n → IsSumHyponormal T → IsNormalTuple T := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ E _ _ _ T hn hT
    have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
    have hT_comm : IsCommutingTuple T := (isSumHyponormal_iff.mp hT).1
    by_cases hn0 : n = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp (hn.trans hn0)
      refine isNormalTuple_iff.mpr ⟨hT_comm, fun j ↦ ?_⟩
      rw [isStarNormal_iff_selfCommutator_eq_zero]
      exact ContinuousLinearMap.ext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero, zero_apply]
    · have : Nontrivial E := Module.nontrivial_of_finrank_pos (hn.symm ▸ Nat.pos_of_ne_zero hn0)
      obtain ⟨lam, v, hv_norm, hv_eig⟩ :=
        ContinuousLinearMap.exists_common_unit_eigenvector_of_finiteDimensional hT_comm
      have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
      have hv_ker : v ∈ jointKer (tupleShift T lam) := by
        rw [ContinuousLinearMap.mem_jointKer_iff]; intro j
        simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
          sub_eq_zero]; exact hv_eig j
      have hv_adj :=
        ContinuousLinearMap.mem_jointKer_iff.mp (hT.jointKer_tupleShift_le_tupleAdjoint lam hv_ker)
      let L : Submodule ℂ E := ℂ ∙ v
      let W : Submodule ℂ E := Lᗮ
      have : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
      have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
      have hL_red (j : ι) : L.IsReducing (T j : Module.End ℂ E) := by
        rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
          change T j (a • v) ∈ L; rw [map_smul, hv_eig j, smul_smul]
          exact Submodule.smul_mem L _ (Submodule.mem_span_singleton_self v)
        · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
          change (T j).adjoint (a • v) ∈ L
          have hadj_j := hv_adj j
          simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
            ContinuousLinearMap.tupleAdjoint_apply, sub_eq_zero] at hadj_j
          rw [map_smul, hadj_j, smul_smul]
          exact Submodule.smul_mem L _ (Submodule.mem_span_singleton_self v)
      have hW_inv : IsTupleInvariant T W := fun j _ hx ↦ (hL_red j).orthogonal_mem_invtSubmodule hx
      have hW_dim : Module.finrank ℂ W < n := by
        have hsum := L.finrank_add_finrank_orthogonal
        have hL1 : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
        change Module.finrank ℂ Lᗮ < n; omega
      have hW_norm : IsNormalTuple (tupleRestrict hW_inv) :=
        ih (Module.finrank ℂ W) hW_dim (tupleRestrict hW_inv) rfl (hT.tupleRestrict hW_inv)
      refine isNormalTuple_iff.mpr ⟨hT_comm, fun j ↦ ?_⟩
      refine (ContinuousLinearMap.isStarNormal_iff_restrict_of_isReducing (hL_red j)).mpr
        ⟨?_, by simpa [ContinuousLinearMap.tupleRestrict_apply] using
          (isNormalTuple_iff.mp hW_norm).2 j⟩
      have hadj_L : ∀ x ∈ L, (T j).adjoint x ∈ L := fun x hx ↦
        (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp (hL_red j)).2 hx
      rw [isStarNormal_iff_selfCommutator_eq_zero]; ext ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hadj_j := hv_adj j
      simp only [ContinuousLinearMap.tupleShift_apply, sub_apply, smul_apply, one_apply_eq_self,
        ContinuousLinearMap.tupleAdjoint_apply, sub_eq_zero] at hadj_j
      rw [selfCommutator_apply, zero_apply, ZeroMemClass.coe_zero, Submodule.coe_sub,
        ContinuousLinearMap.restrict_apply,
        ContinuousLinearMap.adjoint_restrict (hL_red j).mapsTo hadj_L,
        ContinuousLinearMap.restrict_apply, ContinuousLinearMap.restrict_apply]
      change (T j).adjoint (T j (a • v)) - T j ((T j).adjoint (a • v)) = 0
      simp only [map_smul, hv_eig j, hadj_j, smul_smul]
      rw [mul_right_comm a (lam j) (star lam j), sub_self]

/-- **Proposition `\label{main-1}`** (`sum-hyponormality.tex:694–701`): every sum-hyponormal
finite tuple on a finite-dimensional complex Hilbert space is normal. -/
theorem IsSumHyponormal.isNormalTuple_of_finiteDimensional [FiniteDimensional ℂ H]
    {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T) :
    IsNormalTuple T :=
  isNormalTuple_of_finiteDimensional_aux (Module.finrank ℂ H) T rfl hT

private lemma operatorTrace_sum_of_mem_traceClass {ι : Type*} (s : Finset ι)
    (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s,
      f i ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    (∑ i ∈ s, f i).operatorTrace = ∑ i ∈ s, (f i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [ContinuousLinearMap.operatorTrace_def]; simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hfa (Submodule.sum_mem _ hfs),
      ih hfs]

/-- **Remark `\label{cyclicity-trace}`** (`sum-hyponormality.tex:702–705`): if `T` is a
sum-hyponormal finite tuple of trace-class operators, then `tupleCommutator T` is trace-class with
`operatorTrace = 0`, and consequently `T` is sum-normal. -/
theorem IsSumHyponormal.operatorTrace_tupleCommutator_eq_zero {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (htr : ∀ j,
      T j ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    tupleCommutator T ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ∧
      (tupleCommutator T).operatorTrace = 0 ∧ IsSumNormal T := by
  let I := ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule
  have h_nuc (j : ι) : (T j).nuclearENorm < ∞ :=
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top).mp
      ((TauCeti.mem_nuclearOperators_iff_mem_traceClass).mpr (htr j))
  have h_left (j : ι) : (T j).adjoint * T j ∈ I :=
    ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top (h_nuc j) (T j).adjoint
  have h_right (j : ι) : T j * (T j).adjoint ∈ I :=
    ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top (h_nuc j) (T j).adjoint
  have h_self (j : ι) : selfCommutator (T j) ∈ I := by
    rw [selfCommutator_eq_sub]
    exact I.sub_mem (h_left j) (h_right j)
  have h_tc : tupleCommutator T ∈ I := by
    rw [tupleCommutator_def]
    exact I.sum_mem fun j _ ↦ h_self j
  have h_tr_self (j : ι) : (selfCommutator (T j)).operatorTrace = 0 := by
    have hadd : (selfCommutator (T j) + T j * (T j).adjoint).operatorTrace =
        (selfCommutator (T j)).operatorTrace + (T j * (T j).adjoint).operatorTrace :=
      ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (h_self j) (h_right j)
    have hcancel : selfCommutator (T j) + T j * (T j).adjoint = (T j).adjoint * T j := by
      rw [selfCommutator_eq_sub, sub_add_cancel]
    have hcomm : ((T j).adjoint * T j).operatorTrace = (T j * (T j).adjoint).operatorTrace :=
      ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass (htr j) (T j).adjoint
    rw [hcancel, hcomm] at hadd
    exact (eq_sub_of_add_eq hadd.symm).trans (sub_self _)
  have h_tr : (tupleCommutator T).operatorTrace = 0 := by
    rw [tupleCommutator_def, operatorTrace_sum_of_mem_traceClass Finset.univ _ fun j _ ↦ h_self j]
    exact Finset.sum_eq_zero fun j _ ↦ h_tr_self j
  have h_sn : IsSumNormal T := by
    refine isSumNormal_iff.mpr ⟨(isSumHyponormal_iff.mp hT).1, ?_⟩
    set P : H →L[ℂ] H := tupleCommutator T
    have hP_pos : P.IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (isSumHyponormal_iff.mp hT).2
    have hP_unit : ∀ x : H, ‖x‖ = 1 → ⟪x, P x⟫_ℂ = 0 := fun x hx ↦ by
      have hs : Orthonormal ℂ ((↑) : ({x} : Set H) → H) := by
        rw [orthonormal_iff_ite]
        intro ⟨a, ha⟩ ⟨b, hb⟩
        have ha' : a = x := Set.mem_singleton_iff.mp ha
        have hb' : b = x := Set.mem_singleton_iff.mp hb
        simp only [↓reduceIte, ha', hb', inner_self_eq_norm_sq_to_K, hx]
        norm_cast
      obtain ⟨w, b, hsw, hb⟩ := hs.exists_hilbertBasis_extension
      have hsumm_norm : Summable fun i : w ↦ ‖⟪b i, P (b i)⟫_ℂ‖ :=
        ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass h_tc b
      have hsumm_C : Summable fun i : w ↦ ⟪b i, P (b i)⟫_ℂ := hsumm_norm.of_norm
      have hsumm_re := Complex.reCLM.summable hsumm_C
      have htsum_re : (∑' i : w, (⟪b i, P (b i)⟫_ℂ).re) = 0 := by
        simp_rw [← Complex.reCLM_apply]
        rw [← Complex.reCLM.map_tsum hsumm_C,
          ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass h_tc b, h_tr,
          Complex.reCLM_apply, Complex.zero_re]
      have hnonneg (i : w) : 0 ≤ (⟪b i, P (b i)⟫_ℂ).re := by
        have hpos := (Complex.nonneg_iff.mp (hP_pos.inner_nonneg_left (b i))).1
        rwa [← inner_conj_symm, Complex.conj_re] at hpos
      let i₀ : w := ⟨x, hsw (Set.mem_singleton x)⟩
      have hle0 : (⟪b i₀, P (b i₀)⟫_ℂ).re ≤ 0 :=
        htsum_re ▸ hsumm_re.le_tsum i₀ fun i _ ↦ hnonneg i
      have hre0 : (⟪x, P x⟫_ℂ).re = 0 := by
        have hb0 : b i₀ = x := congrFun hb i₀
        rw [← hb0]; exact le_antisymm hle0 (hnonneg i₀)
      have him0 : (⟪x, P x⟫_ℂ).im = 0 := by
        have hconj : star ⟪x, P x⟫_ℂ = ⟪x, P x⟫_ℂ := by
          rw [Complex.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
            hP_pos.isSelfAdjoint.adjoint_eq]
        exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
      exact Complex.ext hre0 him0
    have hP_all : ∀ y : H, ⟪P y, y⟫_ℂ = 0 := fun y ↦ by
      by_cases hy : y = 0
      · subst hy; simp
      · let u : H := (‖y‖ : ℂ)⁻¹ • y
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
        have hy_eq : y = (‖y‖ : ℂ) • u := by
          rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)),
            one_smul]
        rw [hy_eq, map_smul, inner_smul_left, inner_smul_right,
          ← inner_conj_symm (P u) u, hP_unit u hu, map_zero, mul_zero, mul_zero]
    exact ContinuousLinearMap.ext fun y ↦
      DFunLike.congr_fun ((inner_map_self_eq_zero (P : H →ₗ[ℂ] H)).mp hP_all) y
  exact ⟨h_tc, h_tr, h_sn⟩

end FiniteDimAndTraceClass

end Papers.arxiv_2609_19287
