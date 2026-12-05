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

public import PaperLib.Analysis.OperatorDilation.HardyMultidisk
public import Papers.arxiv_2609_19287.Defs

import PaperLib.Algebra.Ring.CommutatorLadder
import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.Fredholm.CalkinAlgebra
import PaperLib.Analysis.Spectral.JointApproxSpectrum
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# Doubly Commuting Tuples, Spectral Commutator Bounds, and Hardy Polydisk Counterexamples

Complete formalization of Lemma 3.9, Remark 3.10 with its finite-dimensional counterexample and
infinite-dimensional repair, Lemma 3.11, Theorem 2.5, Proposition 4.8, Remark 4.9
(Kleinecke–Shirokov and Putnam's commutator corollary), and the Hardy polydisk counterexample
(Section 4) from `arXiv:2609.19287v1`, proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_19287

open Filter Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace

/-! ### 1. Lemma 3.9: `[T†, T]` is never bounded below by `μ I` (`μ > 0`) -/

section ComNotBoundedBelow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Quantitative form of Lemma 3.9: on a nonzero complex Hilbert space `H`,
if `T` is a commuting finite tuple satisfying `(μ : ℂ) • 1 ≤ tupleCommutator T` for `μ : ℝ`, then
`μ ≤ 0`. -/
theorem nonpos_of_smul_one_le_tupleCommutator [Nontrivial H] {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : ContinuousLinearMap.IsCommutingTuple T) {μ : ℝ}
    (hμ : (μ : ℂ) • (1 : H →L[ℂ] H) ≤ tupleCommutator T) : μ ≤ 0 := by
  obtain ⟨lam, hlam⟩ := ContinuousLinearMap.nonempty_jointApproxPointSpectrum hT
  obtain ⟨u, hu_norm, hu_lim⟩ := ContinuousLinearMap.mem_jointApproxPointSpectrum_iff.mp hlam
  have hshift :
      (μ : ℂ) • (1 : H →L[ℂ] H) ≤ tupleCommutator (ContinuousLinearMap.tupleShift T lam) := by
    rwa [tupleCommutator_tupleShift]
  have hpos_re := (ContinuousLinearMap.isPositive_def'.mp
    (ContinuousLinearMap.le_def.mp hshift)).2
  have hbound : ∀ n : ℕ, μ ≤ ∑ j : ι, ‖(T j - lam j • 1) (u n)‖ ^ 2 := fun n ↦ by
    have hre : 0 ≤ (⟪(tupleCommutator (ContinuousLinearMap.tupleShift T lam) -
        (μ : ℂ) • (1 : H →L[ℂ] H)) (u n), u n⟫_ℂ).re := by
      simpa [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex] using hpos_re (u n)
    have hu_inner : ⟪u n, u n⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu_norm n]; norm_cast
    rw [sub_apply, inner_sub_left, smul_apply, one_apply_eq_self, inner_smul_left, hu_inner,
      mul_one, Complex.sub_re, re_inner_tupleCommutator_eq, Complex.conj_ofReal,
      Complex.ofReal_re] at hre
    have hsum_adj :
        0 ≤ ∑ j : ι, ‖(ContinuousLinearMap.tupleShift T lam j).adjoint (u n)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsplit : (∑ j : ι, (‖ContinuousLinearMap.tupleShift T lam j (u n)‖ ^ 2 -
        ‖(ContinuousLinearMap.tupleShift T lam j).adjoint (u n)‖ ^ 2)) =
        (∑ j : ι, ‖(T j - lam j • 1) (u n)‖ ^ 2) -
          ∑ j : ι, ‖(ContinuousLinearMap.tupleShift T lam j).adjoint (u n)‖ ^ 2 := by
      rw [Finset.sum_sub_distrib]; simp [ContinuousLinearMap.tupleShift_apply]
    linarith
  exact ge_of_tendsto' hu_lim hbound

/-- **Lemma 3.9** of `arXiv:2609.19287v1`: for any commuting finite operator
tuple `T` on a nonzero complex Hilbert space `H`, there is no `μ : ℝ` with `0 < μ` and
`(μ : ℂ) • 1 ≤ tupleCommutator T`. -/
theorem not_pos_smul_one_le_tupleCommutator [Nontrivial H] {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : ContinuousLinearMap.IsCommutingTuple T) :
    ¬ ∃ μ : ℝ, 0 < μ ∧ (μ : ℂ) • (1 : H →L[ℂ] H) ≤ tupleCommutator T := fun ⟨_, hμ_pos, hle⟩ ↦
  not_lt_of_ge (nonpos_of_smul_one_le_tupleCommutator hT hle) hμ_pos

/-- Real-scalar form of Lemma 3.9: on a nonzero complex Hilbert space `H`,
there is no `μ : ℝ` with `0 < μ` and `μ • (1 : H →L[ℂ] H) ≤ tupleCommutator T`. -/
theorem not_pos_real_smul_one_le_tupleCommutator [Nontrivial H] {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : ContinuousLinearMap.IsCommutingTuple T) :
    ¬ ∃ μ : ℝ, 0 < μ ∧ μ • (1 : H →L[ℂ] H) ≤ tupleCommutator T := fun ⟨μ, hμ_pos, hle⟩ ↦
  not_pos_smul_one_le_tupleCommutator hT ⟨μ, hμ_pos, by rwa [Complex.coe_smul]⟩

end ComNotBoundedBelow

/-! ### 2. Remark 3.10: scalar + compact commutator & finite-dimensional counterexample -/

section ScalarPlusCompact

/-- Finite-dimensional counterexample to the literal statement of Remark 3.10:
on any finite-dimensional complex Hilbert space `H`, `1 : H →L[ℂ] H` is compact, so `T = 0`,
`μ = 1 ≠ 0`, and `K = -1` satisfy `tupleCommutator T = (μ : ℂ) • 1 + K`. -/
theorem exists_tupleCommutator_eq_smul_add_compact_of_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] (d : ℕ) :
    ∃ (T : Fin d → H →L[ℂ] H) (μ : ℝ) (K : H →L[ℂ] H),
      ContinuousLinearMap.IsCommutingTuple T ∧ μ ≠ 0 ∧ IsCompactOperator K ∧
        tupleCommutator T = (μ : ℂ) • (1 : H →L[ℂ] H) + K := by
  have hid : IsCompactOperator (1 : H →L[ℂ] H) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := H)).mpr inferInstance
  refine ⟨0, 1, -(1 : H →L[ℂ] H),
    (ContinuousLinearMap.isCommutingTuple_iff _).mpr fun _ _ ↦ Commute.zero_left _,
    one_ne_zero, hid.neg, ?_⟩
  rw [tupleCommutator_def]; simp

/-- Concrete `H = ℂ` counterexample to Remark 3.10 for every `d : ℕ`. -/
theorem exists_finiteDimensional_tupleCommutator_eq_smul_add_compact (d : ℕ) :
    ∃ (T : Fin d → ℂ →L[ℂ] ℂ) (μ : ℝ) (K : ℂ →L[ℂ] ℂ),
      ContinuousLinearMap.IsCommutingTuple T ∧ μ ≠ 0 ∧ IsCompactOperator K ∧
        tupleCommutator T = (μ : ℂ) • (1 : ℂ →L[ℂ] ℂ) + K :=
  exists_tupleCommutator_eq_smul_add_compact_of_finiteDimensional d

private lemma tupleCommutator_starAlgHom
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} [Fintype ι] (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K)) (T : ι → H →L[ℂ] H) :
    tupleCommutator (fun j ↦ φ (T j)) = φ (tupleCommutator T) := by
  simp only [tupleCommutator_def, selfCommutator_eq_sub, map_sum, map_sub, map_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [← ContinuousLinearMap.star_eq_adjoint, map_star]

/-- **Repaired Remark 3.10** of `arXiv:2609.19287v1`: on an
*infinite-dimensional* complex Hilbert space `H` (`¬ FiniteDimensional ℂ H`), `tupleCommutator T`
of a commuting finite tuple `T` cannot equal `(μ : ℂ) • 1 + K` for `μ ≠ 0` and compact `K`. -/
theorem not_tupleCommutator_eq_smul_add_compact_of_infiniteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T) :
    ¬ ∃ (μ : ℝ) (K : H →L[ℂ] H),
      μ ≠ 0 ∧ IsCompactOperator K ∧ tupleCommutator T = (μ : ℂ) • (1 : H →L[ℂ] H) + K := by
  rintro ⟨μ, K, hμ_ne, hK, heq⟩
  have : Nontrivial (ContinuousLinearMap.CalkinAlgebra ℂ H) :=
    ContinuousLinearMap.nontrivial_calkinAlgebra_of_not_finiteDimensional hH
  obtain ⟨K₀, _, _, _, π, hπ⟩ :=
    CStarAlgebra.exists_unital_isometric_starAlgHom (ContinuousLinearMap.CalkinAlgebra ℂ H)
  let φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀) :=
    π.comp (ContinuousLinearMap.calkinStarAlgHom H)
  have h1_ne : (1 : K₀ →L[ℂ] K₀) ≠ 0 := fun h10 ↦
    one_ne_zero (hπ.injective (by rw [map_one, map_zero, h10]))
  have : Nontrivial K₀ := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact h1_ne (Subsingleton.elim _ _)
  let A : ι → K₀ →L[ℂ] K₀ := fun j ↦ φ (T j)
  have hA_comm : ContinuousLinearMap.IsCommutingTuple A :=
    (ContinuousLinearMap.isCommutingTuple_iff _).mpr fun j k ↦ (hT.apply j k).map φ
  have hφK : φ K = 0 := by
    change π (ContinuousLinearMap.calkinStarAlgHom H K) = 0
    rw [ContinuousLinearMap.calkinStarAlgHom_apply,
      ContinuousLinearMap.calkinMk_eq_zero_iff.mpr hK, map_zero]
  have hcomm_A : tupleCommutator A = (μ : ℂ) • (1 : K₀ →L[ℂ] K₀) := by
    rw [tupleCommutator_starAlgHom φ T, heq, map_add, map_smul, map_one, hφK, add_zero]
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · have hA_adj_comm : ContinuousLinearMap.IsCommutingTuple (ContinuousLinearMap.tupleAdjoint A) :=
      (ContinuousLinearMap.isCommutingTuple_tupleAdjoint_iff A).mpr hA_comm
    have hcomm_adj :
        tupleCommutator (ContinuousLinearMap.tupleAdjoint A) =
          ((-μ : ℝ) : ℂ) • (1 : K₀ →L[ℂ] K₀) := by
      rw [tupleCommutator_tupleAdjoint, hcomm_A, Complex.ofReal_neg, neg_smul]
    exact not_pos_smul_one_le_tupleCommutator hA_adj_comm ⟨-μ, neg_pos.mpr hμ_neg, hcomm_adj.ge⟩
  · exact hμ_ne rfl
  · exact not_pos_smul_one_le_tupleCommutator hA_comm ⟨μ, hμ_pos, hcomm_A.ge⟩

/-- Real-scalar form of repaired Remark 3.10. -/
theorem not_tupleCommutator_eq_real_smul_add_compact_of_infiniteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T) :
    ¬ ∃ (μ : ℝ) (K : H →L[ℂ] H),
      μ ≠ 0 ∧ IsCompactOperator K ∧ tupleCommutator T = μ • (1 : H →L[ℂ] H) + K := by
  rintro ⟨μ, K, hμ_ne, hK, heq⟩
  rw [← Complex.coe_smul] at heq
  exact not_tupleCommutator_eq_smul_add_compact_of_infiniteDimensional hH hT
    ⟨μ, K, hμ_ne, hK, heq⟩

end ScalarPlusCompact

/-! ### 3. Lemma 3.11: positivity of commuting upper bounds on `[T, T†]` -/

section GenFact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The *anti-tuple commutator* `[T, T†] = ∑ j, [T_j, T_j†] = -tupleCommutator T` (Lemma 3.11). -/
def antiTupleCommutator {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ j, opCommutator (T j) (T j).adjoint

/-- Operator-level unfolding of `antiTupleCommutator`. -/
theorem antiTupleCommutator_def {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    antiTupleCommutator T = ∑ j, opCommutator (T j) (T j).adjoint := by rfl

/-- Pointwise evaluation of `antiTupleCommutator`. -/
@[simp, grind =] theorem antiTupleCommutator_apply {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H)
    (x : H) : antiTupleCommutator T x = ∑ j, opCommutator (T j) (T j).adjoint x := by
  simp [antiTupleCommutator_def]

/-- `[T, T†]` is the negation of `[T†, T] = tupleCommutator T`. -/
theorem antiTupleCommutator_eq_neg_tupleCommutator {ι : Type*} [Fintype ι]
    (T : ι → H →L[ℂ] H) : antiTupleCommutator T = -tupleCommutator T := by
  simp only [antiTupleCommutator_def, tupleCommutator_def, selfCommutator_def,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ opCommutator_swap (T j).adjoint (T j)

/-- `[T, T†]` agrees with the tuple commutator of `ContinuousLinearMap.tupleAdjoint T`. -/
theorem antiTupleCommutator_eq_tupleCommutator_tupleAdjoint {ι : Type*} [Fintype ι]
    (T : ι → H →L[ℂ] H) :
    antiTupleCommutator T = tupleCommutator (ContinuousLinearMap.tupleAdjoint T) := by
  rw [antiTupleCommutator_eq_neg_tupleCommutator, tupleCommutator_tupleAdjoint]

private lemma inner_tupleCommutator_tupleRestrict_of_reducing {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} {M : Submodule ℂ H} [CompleteSpace M] (hM : IsTupleReducing T M) (x : M) :
    ⟪tupleCommutator (ContinuousLinearMap.tupleRestrict hM.isTupleInvariant) x, x⟫_ℂ =
      ⟪tupleCommutator T (x : H), (x : H)⟫_ℂ := by
  have hM' : IsTupleInvariant (ContinuousLinearMap.tupleAdjoint T) M :=
    ((isTupleReducing_iff_invariant_and_tupleAdjoint T M).mp hM).2
  rw [inner_tupleCommutator_eq, inner_tupleCommutator_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval : ‖ContinuousLinearMap.tupleRestrict hM.isTupleInvariant j x‖ = ‖T j (x : H)‖ := by
    rw [← Submodule.norm_coe, ContinuousLinearMap.coe_tupleRestrict_apply]
  have hj : ∀ y ∈ M, (T j).adjoint y ∈ M := by
    simpa [ContinuousLinearMap.tupleAdjoint_apply] using hM' j
  have hadj :
      ‖(ContinuousLinearMap.tupleRestrict hM.isTupleInvariant j).adjoint x‖ =
        ‖(T j).adjoint (x : H)‖ := by
    rw [ContinuousLinearMap.tupleRestrict_apply,
      ContinuousLinearMap.adjoint_restrict (hM.isTupleInvariant j) hj,
      ← Submodule.norm_coe, ContinuousLinearMap.restrict_apply]
  rw [hval, hadj]

private lemma starAlgHom_sub_mul_eq_star_mul {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (Φ : A →⋆ₐ[ℂ] B) {f χ g : A} (c : ℂ)
    (hsq : star g * g = c • χ - f * χ) :
    c • Φ χ - Φ f * Φ χ = star (Φ g) * Φ g := by
  have hm := congrArg Φ hsq
  rw [map_mul, map_star, map_sub, map_smul, map_mul] at hm; exact hm.symm

/-- **Lemma 3.11** of `arXiv:2609.19287v1`: if `T` is a commuting finite tuple
on a complex Hilbert space `H` and `C : H →L[ℂ] H` is self-adjoint, commutes with every coordinate
`T j`, and satisfies `[T, T†] ≤ C` (`antiTupleCommutator T ≤ C`), then `0 ≤ C`. -/
theorem nonneg_of_commute_of_antiTupleCommutator_le {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : ContinuousLinearMap.IsCommutingTuple T) {C : H →L[ℂ] H}
    (hC : IsSelfAdjoint C) (hcomm : ∀ j, Commute C (T j)) (hle : antiTupleCommutator T ≤ C) :
    0 ≤ C := by
  by_cases hsub : Subsingleton H
  · rw [Subsingleton.elim C 0]
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  have : IsStarNormal C := hC.isStarNormal
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) C hC]
  intro r₀ hr₀
  by_contra hlt_not
  have hr₀_neg : r₀ < 0 := lt_of_not_ge hlt_not
  have hr₀_mem : (r₀ : ℂ) ∈ spectrum ℂ C :=
    (spectrum.algebraMap_mem_iff ℂ).mpr hr₀
  let U : Set (spectrum ℂ C) := {z | z.1.re < r₀ / 2}
  have hU_open : IsOpen U :=
    isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  have hU_ne : U.Nonempty := ⟨⟨(r₀ : ℂ), hr₀_mem⟩, by simp [U]; linarith⟩
  let P : H →L[ℂ] H := C.spectralPVM.proj U hU_open.measurableSet
  have hP_ne : P ≠ 0 := C.spectralPVM_proj_ne_zero hU_open hU_ne
  have hP_idem : P * P = P := C.spectralPVM.proj_idem U hU_open.measurableSet
  have hP_sa : IsSelfAdjoint P := C.spectralPVM.isSelfAdjoint_proj U hU_open.measurableSet
  have hTP_comm : ∀ j, Commute (T j) P := fun j ↦
    ((C.forall_commute_spectralPVM_proj_iff (T j)).mpr (hcomm j).symm) U hU_open.measurableSet
  -- Spectral upper bound `C * P ≤ ((r₀ / 2 : ℝ) : ℂ) • P` via the Borel functional calculus.
  have hCP_le : C * P ≤ ((r₀ / 2 : ℝ) : ℂ) • P := by
    let f_id : TauCeti.BoundedBorelFunction (spectrum ℂ C) :=
      TauCeti.BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ C))
    let χ_U : TauCeti.BoundedBorelFunction (spectrum ℂ C) :=
      TauCeti.BoundedBorelFunction.indicator U hU_open.measurableSet 1
    have hf_id : C.borelCalculus f_id = C := C.borelCalculus_restrict_id
    have hχ_U : C.borelCalculus χ_U = P := C.borelCalculus_indicator hU_open.measurableSet
    let g_cont : C(spectrum ℂ C, ℂ) :=
      ⟨fun z ↦ (Real.sqrt (max 0 (r₀ / 2 - z.1.re)) : ℂ), by fun_prop⟩
    let g : TauCeti.BoundedBorelFunction (spectrum ℂ C) :=
      TauCeti.BoundedBorelFunction.indicator U hU_open.measurableSet
        (TauCeti.BoundedBorelFunction.ofContinuousMap g_cont)
    have hsq : star g * g = ((r₀ / 2 : ℝ) : ℂ) • χ_U - f_id * χ_U := by
      ext z
      have hz_re : ((z.1.re : ℝ) : ℂ) = z.1 := (hC.mem_spectrum_eq_re z.2).symm
      by_cases hzU : z ∈ U
      · have hpos_sub : 0 ≤ r₀ / 2 - z.1.re := sub_nonneg.mpr (le_of_lt hzU)
        simp only [TauCeti.BoundedBorelFunction.mul_apply,
          TauCeti.BoundedBorelFunction.star_apply, TauCeti.BoundedBorelFunction.sub_apply,
          TauCeti.BoundedBorelFunction.smul_apply, TauCeti.BoundedBorelFunction.indicator_apply,
          TauCeti.BoundedBorelFunction.one_apply,
          TauCeti.BoundedBorelFunction.ofContinuousMap_apply, Set.indicator_of_mem hzU, g, g_cont,
          f_id, χ_U, ContinuousMap.coe_mk, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
          max_eq_right hpos_sub, Complex.star_def, Complex.conj_ofReal, mul_one]
        norm_cast
        rw [← sq, Real.sq_sqrt hpos_sub, Complex.ofReal_sub, hz_re]
      · simp [g, χ_U, hzU]
    have hcalc : ((r₀ / 2 : ℝ) : ℂ) • P - C * P =
        star (C.borelCalculus g) * C.borelCalculus g := by
      have h0 := starAlgHom_sub_mul_eq_star_mul C.borelCalculus ((r₀ / 2 : ℝ) : ℂ) hsq
      rwa [hf_id, hχ_U] at h0
    rw [← sub_nonneg, hcalc]
    exact star_mul_self_nonneg (C.borelCalculus g)
  -- Define the closed, nontrivial, `T`-reducing subspace `M = ker (1 - P) = range P`.
  let M : Submodule ℂ H := LinearMap.ker ((1 - P : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hM_cl : IsClosed (M : Set H) := (1 - P : H →L[ℂ] H).isClosed_ker
  let _ : CompleteSpace M := hM_cl.completeSpace_coe
  have hmem_M : ∀ x : H, x ∈ M ↔ P x = x := fun x ↦ by
    change (1 - P) x = 0 ↔ P x = x
    rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]
  have hM_nontriv : Nontrivial M := by
    have hex : ∃ v : H, P v ≠ 0 := by
      by_contra hzero; push Not at hzero; exact hP_ne (ContinuousLinearMap.ext hzero)
    obtain ⟨v, hv⟩ := hex
    have hvM : P v ∈ M := (hmem_M (P v)).mpr (DFunLike.congr_fun hP_idem v)
    exact ⟨⟨⟨P v, hvM⟩, 0, fun h0 ↦ hv (congrArg Subtype.val h0)⟩⟩
  have hM_inv : IsTupleInvariant T M := fun j x hx ↦ by
    rw [hmem_M] at hx ⊢
    calc P (T j x) = T j (P x) := DFunLike.congr_fun (hTP_comm j).symm.eq x
      _ = T j x := by rw [hx]
  have hM_adj_inv : IsTupleInvariant (ContinuousLinearMap.tupleAdjoint T) M := fun j x hx ↦ by
    rw [hmem_M] at hx ⊢
    have hadj_comm : P * (T j).adjoint = (T j).adjoint * P := by
      simpa [← ContinuousLinearMap.star_eq_adjoint, hP_sa.star_eq] using
        congrArg star (hTP_comm j).eq
    rw [ContinuousLinearMap.tupleAdjoint_apply]
    calc P ((T j).adjoint x) = (T j).adjoint (P x) := DFunLike.congr_fun hadj_comm x
      _ = (T j).adjoint x := by rw [hx]
  have hM_red : IsTupleReducing T M :=
    (isTupleReducing_iff_invariant_and_tupleAdjoint T M).mpr ⟨hM_inv, hM_adj_inv⟩
  -- Restrict `T` to `M` and derive `[T|_M†, T|_M] ≥ (-r₀ / 2) • 1` with `-r₀ / 2 > 0`.
  have hlow : ((-r₀ / 2 : ℝ) : ℂ) • (1 : M →L[ℂ] M) ≤
      tupleCommutator (ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant) := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    have hsa_rhs :
        IsSelfAdjoint
          (tupleCommutator (ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant)) :=
      isSelfAdjoint_tupleCommutator _
    have hsa_lhs : IsSelfAdjoint (((-r₀ / 2 : ℝ) : ℂ) • (1 : M →L[ℂ] M)) := by
      rw [isSelfAdjoint_iff, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
    refine ⟨hsa_rhs.sub hsa_lhs, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
      sub_apply, inner_sub_left, Complex.sub_re,
      inner_tupleCommutator_tupleRestrict_of_reducing hM_red x]
    have hxP : P (x : H) = (x : H) := (hmem_M (x : H)).mp x.2
    have h1_re : 0 ≤ (⟪(C + tupleCommutator T) (x : H), (x : H)⟫_ℂ).re := by
      have h0 := (ContinuousLinearMap.isPositive_def'.mp
        (ContinuousLinearMap.le_def.mp hle)).2 (x : H)
      rwa [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
        antiTupleCommutator_eq_neg_tupleCommutator, sub_neg_eq_add] at h0
    have h2_re : 0 ≤ (⟪(((r₀ / 2 : ℝ) : ℂ) • P - C * P) (x : H), (x : H)⟫_ℂ).re := by
      have h0 := (ContinuousLinearMap.isPositive_def'.mp
        (ContinuousLinearMap.le_def.mp hCP_le)).2 (x : H)
      rwa [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex] at h0
    have hx_inner : ⟪(x : H), (x : H)⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Submodule.norm_coe]; norm_cast
    have hxM_inner : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [add_apply, inner_add_left, Complex.add_re] at h1_re
    rw [sub_apply, smul_apply, mul_apply_eq_comp, hxP, inner_sub_left,
      inner_smul_left, hx_inner, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.sub_re,
      Complex.ofReal_re] at h2_re
    rw [smul_apply, one_apply_eq_self, inner_smul_left, hxM_inner, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  exact not_pos_smul_one_le_tupleCommutator
    (ContinuousLinearMap.isCommutingTuple_tupleRestrict hM_red.isTupleInvariant hT)
    ⟨-r₀ / 2, by linarith, hlow⟩

/-- Equivalent `-tupleCommutator T ≤ C` form of Lemma 3.11. -/
theorem nonneg_of_commute_of_neg_tupleCommutator_le {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : ContinuousLinearMap.IsCommutingTuple T) {C : H →L[ℂ] H}
    (hC : IsSelfAdjoint C) (hcomm : ∀ j, Commute C (T j)) (hle : -tupleCommutator T ≤ C) :
    0 ≤ C :=
  nonneg_of_commute_of_antiTupleCommutator_le hT hC hcomm
    (antiTupleCommutator_eq_neg_tupleCommutator T ▸ hle)

end GenFact

/-! ### 4. Theorem 2.5: hyponormality under `[T_j, [T_k†, T_k]] = 0` -/

section MainTheorem3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 2.5 (coordinate part)** of `arXiv:2609.19287v1`: if `T` is a
sum-hyponormal finite tuple satisfying `[T_j, [T_k†, T_k]] = 0` for all `j ≠ k`, then every
coordinate operator `T j` is hyponormal. -/
theorem IsSumHyponormal.isHyponormal_of_commute_selfCommutator {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hcomm : ∀ j k, j ≠ k → Commute (T j) (selfCommutator (T k))) (j : ι) :
    (T j).IsHyponormal := by
  classical
  rcases isSumHyponormal_iff.mp hT with ⟨hT_comm, hT_pos⟩
  let T_hat : {k : ι // k ≠ j} → H →L[ℂ] H := fun k ↦ T k.1
  have hT_hat_comm : ContinuousLinearMap.IsCommutingTuple T_hat :=
    (ContinuousLinearMap.isCommutingTuple_iff _).mpr fun k₁ k₂ ↦ hT_comm.apply k₁.1 k₂.1
  have hC_sa : IsSelfAdjoint (selfCommutator (T j)) := isSelfAdjoint_selfCommutator (T j)
  have hC_comm : ∀ k : {k : ι // k ≠ j}, Commute (selfCommutator (T j)) (T_hat k) :=
    fun k ↦ (hcomm k.1 j k.2).symm
  have hsum_split : tupleCommutator T = selfCommutator (T j) + tupleCommutator T_hat := by
    rw [tupleCommutator_def, tupleCommutator_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    exact Finset.sum_subtype (Finset.univ.erase j) (fun _ ↦ by simp)
      (fun k ↦ selfCommutator (T k))
  have hanti_le : antiTupleCommutator T_hat ≤ selfCommutator (T j) := by
    rw [antiTupleCommutator_eq_neg_tupleCommutator, neg_le_iff_add_nonneg, ← hsum_split]
    exact hT_pos
  rw [isHyponormal_iff_selfCommutator_nonneg]
  exact nonneg_of_commute_of_antiTupleCommutator_le hT_hat_comm hC_sa hC_comm hanti_le

/-- Commutator-form variant of Theorem 2.5:
`opCommutator (T j) [T_k†, T_k] = 0` for `j ≠ k` implies coordinatewise hyponormality of any
sum-hyponormal tuple `T`. -/
theorem IsSumHyponormal.isHyponormal_of_opCommutator_selfCommutator_eq_zero {ι : Type*}
    [Fintype ι] {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hcomm : ∀ j k, j ≠ k → opCommutator (T j) (selfCommutator (T k)) = 0) (j : ι) :
    (T j).IsHyponormal :=
  hT.isHyponormal_of_commute_selfCommutator
    (fun m k hmk ↦ (opCommutator_eq_zero_iff_commute _ _).mp (hcomm m k hmk)) j

/-- Equation (3.27): in any doubly commuting tuple `T`,
`[T_j, [T_k†, T_k]] = 0` for all `j ≠ k`. -/
theorem commute_selfCommutator_of_isDoublyCommuting {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : OperatorDilation.IsDoublyCommuting T) {j k : ι} (hjk : j ≠ k) :
    Commute (T j) (selfCommutator (T k)) := by
  rcases isDoublyCommuting_iff_commute.mp hT with ⟨hT_comm, hT_adj⟩
  rw [← opCommutator_eq_zero_iff_commute,
    opCommutator_selfCommutator_eq_of_isCommutingTuple hT_comm]
  have hadj : opCommutator (T j) (T k).adjoint = 0 :=
    (opCommutator_eq_zero_iff_commute _ _).mpr (hT_adj k j hjk.symm).symm
  rw [hadj, opCommutator_zero_left]

/-- For a doubly commuting finite tuple `T`, Athavale's commutator block operator
`commutatorBlockOp T` is diagonal with entries `selfCommutator (T j)`, so `T` is jointly
hyponormal if and only if each coordinate `T j` is hyponormal (proof of Theorem 2.5). -/
theorem isHyponormalTuple_iff_of_isDoublyCommuting {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : OperatorDilation.IsDoublyCommuting T) :
    IsHyponormalTuple T ↔ ∀ j, (T j).IsHyponormal := by
  rcases isDoublyCommuting_iff_commute.mp hT with ⟨hT_comm, hT_adj⟩
  refine ⟨fun h ↦ h.isHyponormal, fun h ↦ ?_⟩
  rw [isHyponormalTuple_iff_forall_sum_inner_nonneg]
  refine ⟨hT_comm, fun x ↦ Finset.sum_nonneg fun j _ ↦ ?_⟩
  rw [Finset.sum_eq_single j]
  · rw [← selfCommutator_def]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      ((isHyponormal_iff_selfCommutator_nonneg (T j)).mp (h j))).inner_nonneg_left (x j)
  · intro k _ hkj
    rw [(opCommutator_eq_zero_iff_commute _ _).mpr (hT_adj k j hkj), zero_apply, inner_zero_left]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Theorem 2.5 (doubly commuting consequence)** of `arXiv:2609.19287v1`:
every doubly commuting sum-hyponormal finite tuple on a complex Hilbert space is jointly
hyponormal (and coordinatewise hyponormal). -/
theorem isHyponormalTuple_of_isSumHyponormal_of_isDoublyCommuting {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT_dc : OperatorDilation.IsDoublyCommuting T)
    (hT_sh : IsSumHyponormal T) : IsHyponormalTuple T :=
  (isHyponormalTuple_iff_of_isDoublyCommuting hT_dc).mpr fun j ↦
    hT_sh.isHyponormal_of_commute_selfCommutator
      (fun _ _ hne ↦ commute_selfCommutator_of_isDoublyCommuting hT_dc hne) j

/-- For any doubly commuting finite tuple `T`, sum-hyponormality and Athavale joint hyponormality
are equivalent. -/
theorem isSumHyponormal_iff_isHyponormalTuple_of_isDoublyCommuting {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : OperatorDilation.IsDoublyCommuting T) :
    IsSumHyponormal T ↔ IsHyponormalTuple T :=
  ⟨isHyponormalTuple_of_isSumHyponormal_of_isDoublyCommuting hT, IsHyponormalTuple.isSumHyponormal⟩

end MainTheorem3

/-! ### 5. Proposition 4.8 & Remark 4.9 (Kleinecke–Shirokov) -/

section SumNormalToNormal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Proposition 4.8** of `arXiv:2609.19287v1`: every sum-normal
finite tuple `T` satisfying `[T_j, [T_k†, T_k]] = 0` for all `j ≠ k` is normal, proved via
Theorem 2.5 and Remark 1.2(a) (`isSumNormal_iff_and_tupleAdjoint`). -/
theorem IsSumNormal.isNormalTuple_of_commute_selfCommutator {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumNormal T)
    (hcomm : ∀ j k, j ≠ k → Commute (T j) (selfCommutator (T k))) :
    IsNormalTuple T := by
  obtain ⟨hsh, hsh_adj⟩ := (isSumNormal_iff_and_tupleAdjoint T).mp hT
  rcases isSumNormal_iff.mp hT with ⟨hT_comm, -⟩
  have hcomm_adj :
      ∀ j k, j ≠ k →
        Commute (ContinuousLinearMap.tupleAdjoint T j)
          (selfCommutator (ContinuousLinearMap.tupleAdjoint T k)) :=
    fun j k hjk ↦ by
      rw [ContinuousLinearMap.tupleAdjoint_apply, ContinuousLinearMap.tupleAdjoint_apply,
        selfCommutator_adjoint]
      have hstar : Commute (selfCommutator (T k)) (T j).adjoint := by
        rw [commute_iff_eq]
        simpa [← ContinuousLinearMap.star_eq_adjoint,
          (isSelfAdjoint_selfCommutator (T k)).star_eq] using congrArg star (hcomm j k hjk).eq
      exact hstar.symm.neg_right
  rw [isNormalTuple_iff_selfCommutator_eq_zero]
  refine ⟨hT_comm, fun j ↦ ?_⟩
  have h1 : 0 ≤ selfCommutator (T j) :=
    (isHyponormal_iff_selfCommutator_nonneg (T j)).mp
      (hsh.isHyponormal_of_commute_selfCommutator hcomm j)
  have h2 : selfCommutator (T j) ≤ 0 := by
    have hadj := (isHyponormal_iff_selfCommutator_nonneg (ContinuousLinearMap.tupleAdjoint T j)).mp
      (hsh_adj.isHyponormal_of_commute_selfCommutator hcomm_adj j)
    rwa [ContinuousLinearMap.tupleAdjoint_apply, selfCommutator_adjoint, neg_nonneg] at hadj
  exact le_antisymm h2 h1

/-- Every doubly commuting sum-normal finite tuple on a complex Hilbert space is normal. -/
theorem isNormalTuple_of_isSumNormal_of_isDoublyCommuting {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT_dc : OperatorDilation.IsDoublyCommuting T)
    (hT_sn : IsSumNormal T) : IsNormalTuple T :=
  hT_sn.isNormalTuple_of_commute_selfCommutator fun _ _ hne ↦
    commute_selfCommutator_of_isDoublyCommuting hT_dc hne

private lemma norm_iterate_commutator_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) :
    ∀ (k : ℕ) (X : E →L[ℂ] E), ‖(fun Y : E →L[ℂ] E ↦ A * Y - Y * A)^[k] X‖ ≤ (2 * ‖A‖) ^ k * ‖X‖
  | 0, X => by simp
  | k + 1, X => by
      rw [Function.iterate_succ_apply']
      set Y : E →L[ℂ] E := (fun Z : E →L[ℂ] E ↦ A * Z - Z * A)^[k] X
      have hstep : ‖A * Y - Y * A‖ ≤ 2 * ‖A‖ * ‖Y‖ := by
        calc ‖A * Y - Y * A‖ ≤ ‖A * Y‖ + ‖Y * A‖ := norm_sub_le _ _
          _ ≤ ‖A‖ * ‖Y‖ + ‖Y‖ * ‖A‖ := add_le_add (norm_mul_le A Y) (norm_mul_le Y A)
          _ = 2 * ‖A‖ * ‖Y‖ := by ring
      calc ‖A * Y - Y * A‖ ≤ 2 * ‖A‖ * ‖Y‖ := hstep
        _ ≤ 2 * ‖A‖ * ((2 * ‖A‖) ^ k * ‖X‖) :=
            mul_le_mul_of_nonneg_left (norm_iterate_commutator_le A k X) (by positivity)
        _ = (2 * ‖A‖) ^ (k + 1) * ‖X‖ := by rw [pow_succ']; ring

/-- **Kleinecke–Shirokov theorem** (Remark 4.9): for bounded linear
operators `A, B` on a complex Banach space `E`, if `A` commutes with `A * B - B * A`, then
`A * B - B * A` is quasinilpotent (`spectralRadius ℂ (A * B - B * A) = 0`). -/
theorem spectralRadius_sub_mul_eq_zero_of_commute
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A B : E →L[ℂ] E} (hcomm : Commute A (A * B - B * A)) :
    spectralRadius ℂ (A * B - B * A) = 0 := by
  let δ : (E →L[ℂ] E) →+ (E →L[ℂ] E) :=
    { toFun X := A * X - X * A, map_zero' := by simp
      map_add' X Y := by simp only [mul_add, add_mul]; abel }
  have hLeib : ∀ X Y : E →L[ℂ] E, δ (X * Y) = δ X * Y + X * δ Y := fun X Y ↦ by
    change A * (X * Y) - X * Y * A = (A * X - X * A) * Y + X * (A * Y - Y * A)
    simp only [sub_mul, mul_sub, mul_assoc]; abel
  have hδB : δ (δ B) = 0 := sub_eq_zero.mpr hcomm.eq
  set D : E →L[ℂ] E := A * B - B * A
  have hDB : δ B = D := rfl
  have hfin : spectralRadius ℂ D ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm D)
  set r : ℝ := (spectralRadius ℂ D).toReal
  have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
  have hr_eq_zero : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
    let M : ℝ := 2 * ‖A‖ * ‖B‖ / r
    have h1_le : ∀ n : ℕ, 1 ≤ n → 1 ≤ M ^ n / (n.factorial : ℝ) := fun n hn ↦ by
      have hid := AddMonoidHom.iterate_pow_self_eq_factorial_nsmul δ hLeib hδB n
      rw [hDB] at hid
      have hnsmul : ‖n.factorial • D ^ n‖ = (n.factorial : ℝ) * ‖D ^ n‖ := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast]
      have hpowB : ‖B ^ n‖ ≤ ‖B‖ ^ n := norm_pow_le' B (by omega)
      have hd_bound : (n.factorial : ℝ) * ‖D ^ n‖ ≤ (2 * ‖A‖ * ‖B‖) ^ n := by
        calc (n.factorial : ℝ) * ‖D ^ n‖ = ‖(δ : (E →L[ℂ] E) → (E →L[ℂ] E))^[n] (B ^ n)‖ := by
              rw [hid, hnsmul]
          _ ≤ (2 * ‖A‖) ^ n * ‖B ^ n‖ := norm_iterate_commutator_le A n (B ^ n)
          _ ≤ (2 * ‖A‖) ^ n * ‖B‖ ^ n := mul_le_mul_of_nonneg_left hpowB (by positivity)
          _ = (2 * ‖A‖ * ‖B‖) ^ n := by ring
      have hsr_pow : r ^ n ≤ ‖D ^ n‖ := by
        have hle : (spectralRadius ℂ D) ^ n ≤ (‖D ^ n‖₊ : ℝ≥0∞) :=
          (spectrum.spectralRadius_pow_le D n (by omega)).trans (spectralRadius_le_nnNorm (D ^ n))
        have htr := ENNReal.toReal_mono ENNReal.coe_ne_top hle
        rwa [ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnNorm] at htr
      have hfac_r : (n.factorial : ℝ) * r ^ n ≤ M ^ n * r ^ n := by
        have hMr : M * r = 2 * ‖A‖ * ‖B‖ := div_mul_cancel₀ _ hr_pos.ne'
        calc (n.factorial : ℝ) * r ^ n ≤ (n.factorial : ℝ) * ‖D ^ n‖ :=
              mul_le_mul_of_nonneg_left hsr_pow (Nat.cast_nonneg _)
          _ ≤ (2 * ‖A‖ * ‖B‖) ^ n := hd_bound
          _ = (M * r) ^ n := by rw [hMr]
          _ = M ^ n * r ^ n := mul_pow M r n
      have hfac_le : (n.factorial : ℝ) ≤ M ^ n :=
        le_of_mul_le_mul_right hfac_r (pow_pos hr_pos n)
      exact (one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos n))).mpr hfac_le
    have htend : Tendsto (fun n : ℕ ↦ M ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial M).tendsto_atTop_zero
    have hev : ∀ᶠ n : ℕ in atTop, M ^ n / (n.factorial : ℝ) < 1 :=
      (tendsto_order.mp htend).2 1 zero_lt_one
    obtain ⟨n, hn1, hn_lt⟩ := ((eventually_ge_atTop 1).and hev).exists
    exact not_lt_of_ge (h1_le n hn1) hn_lt
  have htr_zero : (spectralRadius ℂ D).toReal = 0 := hr_eq_zero
  rw [← ENNReal.ofReal_toReal hfin, htr_zero, ENNReal.ofReal_zero]

/-- Hilbert-space `opCommutator` form of the Kleinecke–Shirokov theorem: if `A` commutes with
`opCommutator A B`, then `spectralRadius ℂ (opCommutator A B) = 0`. -/
theorem spectralRadius_opCommutator_eq_zero_of_commute {A B : H →L[ℂ] H}
    (hcomm : Commute A (opCommutator A B)) :
    spectralRadius ℂ (opCommutator A B) = 0 := by
  rw [opCommutator_def] at hcomm ⊢; exact spectralRadius_sub_mul_eq_zero_of_commute hcomm

/-- **Putnam's commutator corollary** (C. R. Putnam, 1951/1954; Remark 4.9):
if a bounded Hilbert-space operator `A` commutes with its self-commutator `[A†, A]`, then `A` is
normal. -/
theorem isStarNormal_of_commute_selfCommutator {A : H →L[ℂ] H}
    (hcomm : Commute A (selfCommutator A)) : IsStarNormal A := by
  have hanti : Commute A (opCommutator A A.adjoint) := by
    rw [opCommutator_swap, ← selfCommutator_def]; exact hcomm.neg_right
  have hsa : IsSelfAdjoint (opCommutator A A.adjoint) := by
    rw [opCommutator_swap, ← selfCommutator_def]; exact (isSelfAdjoint_selfCommutator A).neg
  have hnorm : (‖opCommutator A A.adjoint‖₊ : ℝ≥0∞) = 0 := by
    rw [← hsa.spectralRadius_eq_nnNorm, spectralRadius_opCommutator_eq_zero_of_commute hanti]
  have h0 : opCommutator A A.adjoint = 0 := nnNorm_eq_zero.mp (ENNReal.coe_eq_zero.mp hnorm)
  rw [opCommutator_swap, ← selfCommutator_def, neg_eq_zero] at h0
  exact (isStarNormal_iff_selfCommutator_eq_zero A).mpr h0

/-- **Remark 4.9**: alternative proof of Proposition 4.8 via
Putnam–Kleinecke–Shirokov (`isStarNormal_of_commute_selfCommutator`), expressing `[T_j†, T_j]` as
`- ∑_{k ≠ j} [T_k†, T_k]` using sum-normality so each `T j` commutes with `[T_j†, T_j]`. -/
theorem IsSumNormal.isNormalTuple_of_commute_selfCommutator_via_putnam {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumNormal T)
    (hcomm : ∀ j k, j ≠ k → Commute (T j) (selfCommutator (T k))) :
    IsNormalTuple T := by
  classical
  rcases isSumNormal_iff.mp hT with ⟨hT_comm, hT_zero⟩
  refine isNormalTuple_iff.mpr ⟨hT_comm, fun j ↦ isStarNormal_of_commute_selfCommutator ?_⟩
  have hsum : selfCommutator (T j) + ∑ k ∈ Finset.univ.erase j, selfCommutator (T k) = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun k ↦ selfCommutator (T k)) (Finset.mem_univ j),
      ← tupleCommutator_def, hT_zero]
  rw [eq_neg_of_add_eq_zero_left hsum]
  exact (Commute.sum_right (Finset.univ.erase j) (fun k ↦ selfCommutator (T k)) (T j) fun k hk ↦
    hcomm j k (Finset.ne_of_mem_erase hk).symm).neg_right

end SumNormalToNormal

/-! ### 6. Hardy Polydisk Counterexample (Section 4) -/

section HardyPolydiskCounterexample

/-- The coordinate multiplication `d`-tuple `M_z = (M_{z_1}, ..., M_{z_d})` on the scalar Hardy
space `H²(𝔻^d) = HardyMultidisk.HardySpace (Fin d) ℂ`. -/
def hardyPolydiskTuple (d : ℕ) :
    Fin d → HardyMultidisk.HardySpace (Fin d) ℂ →L[ℂ] HardyMultidisk.HardySpace (Fin d) ℂ :=
  fun j ↦ HardyMultidisk.coordShift (Fin d) ℂ j

/-- Function-level unfolding of `hardyPolydiskTuple`. -/
theorem hardyPolydiskTuple_def (d : ℕ) :
    hardyPolydiskTuple d = fun j ↦ HardyMultidisk.coordShift (Fin d) ℂ j := by rfl

/-- Coordinate evaluation of `hardyPolydiskTuple`. -/
@[simp, grind =] theorem hardyPolydiskTuple_apply (d : ℕ) (j : Fin d) :
    hardyPolydiskTuple d j = HardyMultidisk.coordShift (Fin d) ℂ j := by rfl

/-- Action of `[M_{z_j}†, M_{z_j}]` on a monomial vector `z^α`: fixes `z^α` when `α_j = 0` and
annihilates `z^α` when `α_j ≥ 1`. -/
theorem selfCommutator_hardyPolydiskTuple_monomialVec {d : ℕ} (j : Fin d)
    (α : Fin d →₀ ℕ) (c : ℂ) :
    selfCommutator (hardyPolydiskTuple d j) (HardyMultidisk.monomialVec (Fin d) α c) =
      if α j = 0 then HardyMultidisk.monomialVec (Fin d) α c else 0 := by
  rw [selfCommutator_apply, hardyPolydiskTuple_apply, HardyMultidisk.coordShift_monomialVec,
    HardyMultidisk.coordShift_adjoint_monomialVec, HardyMultidisk.coordShift_adjoint_monomialVec]
  have h1 : 1 ≤ (α + Finsupp.single j 1 : Fin d →₀ ℕ) j := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega
  rw [ite_eq_left h1, add_tsub_cancel_right]
  by_cases hα : α j = 0
  · have hnot : ¬ (1 ≤ α j) := by omega
    rw [ite_eq_right hnot, ite_eq_left hα, map_zero, sub_zero]
  · have hge : 1 ≤ α j := by omega
    rw [ite_eq_left hge, ite_eq_right hα, HardyMultidisk.coordShift_monomialVec,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hge), sub_self]

private lemma hardySpace_ext {ι : Type*} {f g : HardyMultidisk.HardySpace ι ℂ}
    (h : ∀ α : ι →₀ ℕ, f α = g α) : f = g := by
  have hf := HardyMultidisk.hasSum_monomialVec f
  have hcongr : (fun α ↦ HardyMultidisk.monomialVec ι α (f α)) =
      fun α ↦ HardyMultidisk.monomialVec ι α (g α) := funext fun α ↦ by rw [h α]
  rw [hcongr] at hf; exact hf.unique (HardyMultidisk.hasSum_monomialVec g)

/-- Explicit Taylor-coefficient action of `[M_{z_j}†, M_{z_j}]`: orthogonal projection onto the
subspace `{f ∈ H²(𝔻^d) | α_j = 0}` of functions independent of `z_j`. -/
theorem selfCommutator_hardyPolydiskTuple_apply_coe {d : ℕ} (j : Fin d)
    (f : HardyMultidisk.HardySpace (Fin d) ℂ) (α : Fin d →₀ ℕ) :
    (selfCommutator (hardyPolydiskTuple d j) f) α = if α j = 0 then f α else 0 := by
  have h1 : ⟪HardyMultidisk.monomialVec (Fin d) α (1 : ℂ),
      selfCommutator (hardyPolydiskTuple d j) f⟫_ℂ =
      (selfCommutator (hardyPolydiskTuple d j) f) α := by
    rw [HardyMultidisk.inner_monomialVec_left]; simp
  rw [← h1, ← ContinuousLinearMap.adjoint_inner_left,
    (isSelfAdjoint_selfCommutator (hardyPolydiskTuple d j)).adjoint_eq,
    selfCommutator_hardyPolydiskTuple_monomialVec]
  by_cases hα : α j = 0
  · rw [ite_eq_left hα, ite_eq_left hα, HardyMultidisk.inner_monomialVec_left]; simp
  · rw [ite_eq_right hα, ite_eq_right hα, inner_zero_left]

/-- Every coordinate shift `hardyPolydiskTuple d j` is hyponormal (indeed an isometry). -/
theorem isHyponormal_hardyPolydiskTuple {d : ℕ} (j : Fin d) :
    (hardyPolydiskTuple d j).IsHyponormal := by
  rw [isHyponormal_iff_selfCommutator_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_selfCommutator _, fun f ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
    re_inner_selfCommutator_eq, sub_nonneg, hardyPolydiskTuple_apply,
    HardyMultidisk.norm_coordShift_apply]
  have hop : ‖(hardyPolydiskTuple d j).adjoint‖ ≤ 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, norm_star]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
    rw [one_mul, hardyPolydiskTuple_apply, HardyMultidisk.norm_coordShift_apply]
  have hadj : ‖(hardyPolydiskTuple d j).adjoint f‖ ≤ ‖f‖ :=
    ((hardyPolydiskTuple d j).adjoint.le_opNorm f).trans
      ((mul_le_mul_of_nonneg_right hop (norm_nonneg f)).trans_eq (one_mul _))
  exact pow_le_pow_left₀ (norm_nonneg _) hadj 2

/-- `hardyPolydiskTuple d` is a doubly commuting `d`-tuple on `H²(𝔻^d)`. -/
theorem isDoublyCommuting_hardyPolydiskTuple (d : ℕ) :
    OperatorDilation.IsDoublyCommuting (hardyPolydiskTuple d) := by
  rw [isDoublyCommuting_iff_commute, ContinuousLinearMap.isCommutingTuple_iff]
  refine ⟨fun j k ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [commute_iff_eq]; exact HardyMultidisk.coordShift_comm j k
  · rw [commute_iff_eq]; exact HardyMultidisk.coordShift_doublyCommuting hjk.symm

/-- `hardyPolydiskTuple d` is jointly hyponormal in the sense of Athavale. -/
theorem isHyponormalTuple_hardyPolydiskTuple (d : ℕ) :
    IsHyponormalTuple (hardyPolydiskTuple d) :=
  (isHyponormalTuple_iff_of_isDoublyCommuting (isDoublyCommuting_hardyPolydiskTuple d)).mpr
    isHyponormal_hardyPolydiskTuple

/-- `hardyPolydiskTuple d` is sum-hyponormal. -/
theorem isSumHyponormal_hardyPolydiskTuple (d : ℕ) :
    IsSumHyponormal (hardyPolydiskTuple d) :=
  (isHyponormalTuple_hardyPolydiskTuple d).isSumHyponormal

private lemma not_isCompactOperator_of_orthonormal_fixed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {P : H →L[ℂ] H} (e : ℕ → H)
    (he_norm : ∀ n, ‖e n‖ = 1) (he_orth : ∀ {m n : ℕ}, m ≠ n → ⟪e m, e n⟫_ℂ = 0)
    (he_fix : ∀ n, P (e n) = e n) : ¬ IsCompactOperator P := by
  intro hK
  have he_dist : ∀ {m n : ℕ}, m ≠ n → 1 ≤ dist (e m) (e n) := fun {m n} hmn ↦ by
    have hself : ⟪e m, e m⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he_norm m]; norm_cast
    have hinner : ⟪e m, e m - e n⟫_ℂ = 1 := by rw [inner_sub_right, hself, he_orth hmn, sub_zero]
    calc (1 : ℝ) = ‖⟪e m, e m - e n⟫_ℂ‖ := by rw [hinner, norm_one]
      _ ≤ ‖e m‖ * ‖e m - e n‖ := norm_inner_le_norm _ _
      _ = dist (e m) (e n) := by rw [he_norm m, one_mul, dist_eq_norm]
  have hK' : IsCompactOperator (P : H →ₗ[ℂ] H) := hK
  obtain ⟨K, hK_comp, hK_sub⟩ := hK'.image_closedBall_subset_compact 1
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hK_comp.totallyBounded (1 / 2) (by positivity)
  have he_cov : ∀ n, ∃ y : t, dist (e n) y.1 < 1 / 2 := fun n ↦ by
    rcases Set.mem_iUnion₂.mp
        (ht_cov (hK_sub ⟨e n, mem_closedBall_zero_iff.mpr (he_norm n).le, he_fix n⟩)) with
      ⟨y, hy, hball⟩
    exact ⟨⟨y, hy⟩, Metric.mem_ball.mp hball⟩
  let _ : Finite t := ht_fin.to_subtype
  obtain ⟨m, n, hmn, hchoose⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ Classical.choose (he_cov n))
  have hm : dist (e m) (Classical.choose (he_cov m)).1 < 1 / 2 := Classical.choose_spec (he_cov m)
  have hn : dist (e n) (Classical.choose (he_cov m)).1 < 1 / 2 := by
    rw [hchoose]; exact Classical.choose_spec (he_cov n)
  exact not_lt_of_ge (he_dist hmn)
    ((dist_triangle_right _ _ _).trans_lt ((add_lt_add hm hn).trans_eq (add_halves 1)))

/-- For `d ≥ 2`, none of the self-commutators `[M_{z_j}†, M_{z_j}]` on `H²(𝔻^d)` is compact, since
each fixes the infinite orthonormal sequence `{z_k^n : n ∈ ℕ}` along a variable `k ≠ j`. -/
theorem not_isCompactOperator_selfCommutator_hardyPolydiskTuple {d : ℕ} (hd : 2 ≤ d)
    (j : Fin d) : ¬ IsCompactOperator (selfCommutator (hardyPolydiskTuple d j)) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨k, hkj⟩ := exists_ne j
  refine not_isCompactOperator_of_orthonormal_fixed
    (fun n ↦ HardyMultidisk.monomialVec (Fin d) (Finsupp.single k n) (1 : ℂ))
    (fun n ↦ by rw [HardyMultidisk.norm_monomialVec, norm_one]) (fun {m n} hmn ↦ ?_) (fun n ↦ ?_)
  · have hα_ne : Finsupp.single k m ≠ Finsupp.single k n := fun h ↦
      hmn (by simpa using DFunLike.congr_fun h k)
    rw [HardyMultidisk.inner_monomialVec_left, HardyMultidisk.monomialVec_apply_ne hα_ne (1 : ℂ),
      inner_zero_right]
  · rw [selfCommutator_hardyPolydiskTuple_monomialVec,
      ite_eq_left (Finsupp.single_eq_of_ne hkj.symm)]

/-- For `d ≥ 2`, `hardyPolydiskTuple d` is **not** essentially normal. -/
theorem not_isEssentiallyNormalTuple_hardyPolydiskTuple {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsEssentiallyNormalTuple (hardyPolydiskTuple d) := fun h ↦
  not_isCompactOperator_selfCommutator_hardyPolydiskTuple hd ⟨0, by omega⟩
    ((isEssentiallyNormalTuple_iff_isCompactOperator_selfCommutator.mp h).2 ⟨0, by omega⟩)

/-- **Concluding Hardy polydisk counterexample (Section 4)**: for every `d ≥ 2`,
the coordinate shift tuple `M_z = hardyPolydiskTuple d` on `H²(𝔻^d)` is doubly commuting, jointly
hyponormal, and sum-hyponormal, and satisfies conditions `(ii)` (`[M_{z_j}†, M_{z_k}] ∈ C(H)` for
`j ≠ k`) and `(iii)` (`[M_{z_j}, [M_{z_k}†, M_{z_k}]] ∈ C(H)` for `j ≠ k`) of Corollary 4.10, yet
fails `(i)` (`¬ IsEssentiallyNormalTuple (hardyPolydiskTuple d)`), showing that sum-normality
modulo compact operators in Corollary 4.10 cannot be weakened to sum-hyponormality. -/
theorem hardyPolydiskTuple_counterexample {d : ℕ} (hd : 2 ≤ d) :
    OperatorDilation.IsDoublyCommuting (hardyPolydiskTuple d) ∧
      IsHyponormalTuple (hardyPolydiskTuple d) ∧
      IsSumHyponormal (hardyPolydiskTuple d) ∧
      (∀ j k, j ≠ k →
        IsCompactOperator
          (opCommutator (hardyPolydiskTuple d j).adjoint (hardyPolydiskTuple d k))) ∧
      (∀ j k, j ≠ k →
        IsCompactOperator
          (opCommutator (hardyPolydiskTuple d j) (selfCommutator (hardyPolydiskTuple d k)))) ∧
      ¬ IsEssentiallyNormalTuple (hardyPolydiskTuple d) := by
  have hdc := isDoublyCommuting_hardyPolydiskTuple d
  rcases isDoublyCommuting_iff_commute.mp hdc with ⟨-, hdc_adj⟩
  refine ⟨hdc, isHyponormalTuple_hardyPolydiskTuple d, isSumHyponormal_hardyPolydiskTuple d,
    fun j k hjk ↦ ?_, fun j k hjk ↦ ?_, not_isEssentiallyNormalTuple_hardyPolydiskTuple hd⟩
  · rw [(opCommutator_eq_zero_iff_commute _ _).mpr (hdc_adj j k hjk)]
    exact isCompactOperator_zero
  · rw [(opCommutator_eq_zero_iff_commute _ _).mpr
      (commute_selfCommutator_of_isDoublyCommuting hdc hjk)]
    exact isCompactOperator_zero

/-- Sharpness of `d ≥ 2` in `not_isEssentiallyNormalTuple_hardyPolydiskTuple`: for `d = 1`,
`hardyPolydiskTuple 1` *is* essentially normal because `[M_z†, M_z]` is the rank-one projection
onto constant functions. -/
theorem isEssentiallyNormalTuple_hardyPolydiskTuple_one :
    IsEssentiallyNormalTuple (hardyPolydiskTuple 1) := by
  have hdc := isDoublyCommuting_hardyPolydiskTuple 1
  refine isEssentiallyNormalTuple_iff_isCompactOperator_selfCommutator.mpr
    ⟨(isDoublyCommuting_iff_commute.mp hdc).1, fun j ↦ ?_⟩
  fin_cases j; dsimp only
  let ev0 : HardyMultidisk.HardySpace (Fin 1) ℂ →L[ℂ] ℂ :=
    HardyMultidisk.evalAt (0 : HardyMultidisk.MultidiskAmbient (Fin 1))
      HardyMultidisk.zero_mem_multidisk
  let S₁ : ℂ →L[ℂ] HardyMultidisk.HardySpace (Fin 1) ℂ :=
    (1 : ℂ →L[ℂ] ℂ).smulRight (HardyMultidisk.constVec (Fin 1) (1 : ℂ))
  have heq : selfCommutator (hardyPolydiskTuple 1 0) = S₁.comp ev0 := by
    apply ContinuousLinearMap.ext; intro f; apply hardySpace_ext; intro α
    rw [selfCommutator_hardyPolydiskTuple_apply_coe]
    have heval0 : ev0 f = f 0 := by
      rw [HardyMultidisk.evalAt_def, tsum_eq_single 0]
      · rw [HardyMultidisk.monomialEval_zero, one_smul]
      · intro β hβ
        have hβ0 : β 0 ≠ 0 := fun h0 ↦ hβ (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
        have hval0 : HardyMultidisk.monomialEval (0 : HardyMultidisk.MultidiskAmbient (Fin 1)) β =
            0 := by
          rw [HardyMultidisk.monomialEval_def]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hβ0) (zero_pow hβ0)
        rw [hval0, zero_smul]
    have hP₁ : (S₁.comp ev0 f) α = ev0 f • (HardyMultidisk.constVec (Fin 1) (1 : ℂ)) α := by
      have hin : ⟪HardyMultidisk.monomialVec (Fin 1) α (1 : ℂ), S₁.comp ev0 f⟫_ℂ =
          ⟪HardyMultidisk.monomialVec (Fin 1) α (1 : ℂ),
            ev0 f • HardyMultidisk.constVec (Fin 1) (1 : ℂ)⟫_ℂ := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self]
      rw [HardyMultidisk.inner_monomialVec_left, inner_smul_right,
        HardyMultidisk.inner_monomialVec_left] at hin
      simpa using hin
    rw [hP₁, heval0, HardyMultidisk.constVec_apply]
    by_cases hα : α 0 = 0
    · have hα0 : α = 0 := Finsupp.ext fun i ↦ by fin_cases i; exact hα
      subst hα0; simp
    · have hα0 : α ≠ 0 := fun h0 ↦ hα (by rw [h0]; rfl)
      simp [hα, hα0]
  change IsCompactOperator (selfCommutator (hardyPolydiskTuple 1 0))
  rw [heq]
  exact (isCompactOperator_of_locallyCompactSpace_dom ev0).clm_comp S₁

end HardyPolydiskCounterexample

end Papers.arxiv_2609_19287
