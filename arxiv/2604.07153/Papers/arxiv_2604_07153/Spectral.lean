module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Bertrand Michel, Franck
   Picard, Vincent Rivoirard, "Non-asymptotic two-sample kernel testing with the spectrally
   truncated normalized MMD", arXiv:2604.07153, https://arxiv.org/abs/2604.07153. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07153.Defs
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Canonical Spectral Decomposition and the `st-nMMD` Test Statistic

Constructs the canonical nonincreasing orthonormal eigenfunction sequence `opEigenvec` of any
symmetric positive semidefinite Hilbert–Schmidt operator, proves population covariance symmetry,
positivity, and eigenvalue upper bounds under a bounded reproducing kernel, defines the spectrally
truncated operators `truncatedSpectralOp` (`Σ_T`, `Σ̂_T`) and spectral powers
`truncatedSpectralPower` (`Σ̂_T^r`), defines the spectrally truncated normalized MMD statistic
`stNormalizedMMD` (`D̂_T^2`) and empirical plug-in quantile `empiricalQuantile` (`Q̂_{1-α}(T)`), and
establishes the direction-wise spectral decomposition under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_07153.opEigenvec`, `Papers.arxiv_2604_07153.opEigenvec_spec`
* `Papers.arxiv_2604_07153.exists_eigenbasis_of_isSymmNonnegHS`
* `Papers.arxiv_2604_07153.inner_opEigenvec_eq_zero`,
  `Papers.arxiv_2604_07153.inner_opEigenvec_apply_self`
* `Papers.arxiv_2604_07153.isSymmNonnegHS_covOp`,
  `Papers.arxiv_2604_07153.isSymmNonnegHS_withinGroupCovOp`,
  `Papers.arxiv_2604_07153.isSymmNonnegHS_covOp_of_integrable_diag`,
  `Papers.arxiv_2604_07153.isSymmNonnegHS_withinGroupCovOp_of_integrable_diag`,
  `Papers.arxiv_2604_07153.opEigenvalue_covOp_le`,
  `Papers.arxiv_2604_07153.summable_and_tsum_opEigenvalue_covOp_le`,
  `Papers.arxiv_2604_07153.summable_and_tsum_opEigenvalue_withinGroupCovOp_le`
* `Papers.arxiv_2604_07153.truncatedSpectralOp`,
  `Papers.arxiv_2604_07153.truncatedSpectralPower`
* `Papers.arxiv_2604_07153.stNormalizedMMD`,
  `Papers.arxiv_2604_07153.stNormalizedMMD_eq_sum_div`,
  `Papers.arxiv_2604_07153.stNormalizedMMD_balanced`
* `Papers.arxiv_2604_07153.empiricalQuantile`, `Papers.arxiv_2604_07153.dataDrivenRejects`

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), Section 2.1
  (lines 230–234), Section 2.2 (`\label{Hotelling_test_stat}`, lines 250–263), Section 3.1
  (line 296), and Section 4.2 (`\label{eq:quantile-estimated}`, lines 468–500).

## Formalization notes

* None.
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace InnerProductSpace
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

/-! ### 1. Hilbert–Schmidt Operator Norm Bounds and Greedy Spectral Ordering -/

section GreedySpectralOrdering

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every operator in `TauCeti.HilbertSchmidtOp ℝ H H` is compact. -/
theorem isCompactOperator_toContinuousLinearMap (C : TauCeti.HilbertSchmidtOp ℝ H H) :
    IsCompactOperator C.toContinuousLinearMap := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (C.isHilbertSchmidt_toContinuousLinearMap.hilbertSchmidtEnergy_ne_top b)

/-- Operator norm is bounded by Hilbert–Schmidt norm on `TauCeti.HilbertSchmidtOp ℝ H H`. -/
theorem norm_toContinuousLinearMap_le (C : TauCeti.HilbertSchmidtOp ℝ H H) :
    ‖C.toContinuousLinearMap‖ ≤ ‖C‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [C.norm_eq_hilbertSchmidtNorm]
  exact C.toContinuousLinearMap.norm_le_hilbertSchmidtNorm b
    (C.isHilbertSchmidt_toContinuousLinearMap.hilbertSchmidtEnergy_ne_top b)

/-- Pointwise bound `‖C h‖ ≤ ‖C‖_{HS} ‖h‖` for `C : TauCeti.HilbertSchmidtOp ℝ H H`. -/
theorem norm_toContinuousLinearMap_apply_le (C : TauCeti.HilbertSchmidtOp ℝ H H) (h : H) :
    ‖C.toContinuousLinearMap h‖ ≤ ‖C‖ * ‖h‖ :=
  (C.toContinuousLinearMap.le_opNorm h).trans
    (mul_le_mul_of_nonneg_right (norm_toContinuousLinearMap_le C) (norm_nonneg h))

private lemma finite_unused_ge_of_summable {ι : Type*} {ν : ι → ℝ}
    (hsum : Summable fun i ↦ ν i ^ 2) (used : Finset ι) {i₀ : ι} (hi₀ : 0 < ν i₀) :
    {i : ι | i ∉ used ∧ ν i₀ ≤ ν i}.Finite := by
  have hcof := hsum.tendsto_cofinite_zero
  have hpos : 0 < ν i₀ ^ 2 := sq_pos_of_pos hi₀
  have hfin' : {i : ι | ν i₀ ^ 2 ≤ ν i ^ 2}.Finite := by
    have := hcof.eventually (Iio_mem_nhds hpos)
    simpa [Filter.eventually_cofinite, not_lt] using this
  refine hfin'.subset fun i hi ↦ ?_
  change ν i₀ ^ 2 ≤ ν i ^ 2
  nlinarith [hi.2, hi₀]

private lemma exists_max_unused {ι : Type*} {ν : ι → ℝ} (hsum : Summable fun i ↦ ν i ^ 2)
    (used : Finset ι) (h : ∃ i : ι, i ∉ used ∧ 0 < ν i) :
    ∃ j : ι, j ∉ used ∧ 0 < ν j ∧ ∀ k : ι, k ∉ used → ν k ≤ ν j := by
  classical
  obtain ⟨i₀, hi₀u, hi₀pos⟩ := h
  have hfin := finite_unused_ge_of_summable hsum used hi₀pos
  have hSne : hfin.toFinset.Nonempty := ⟨i₀, hfin.mem_toFinset.mpr ⟨hi₀u, le_rfl⟩⟩
  obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image hfin.toFinset ν hSne
  obtain ⟨hju, hi₀j⟩ := hfin.mem_toFinset.mp hjS
  refine ⟨j, hju, lt_of_lt_of_le hi₀pos hi₀j, fun k hku ↦ ?_⟩
  by_cases hki₀ : ν i₀ ≤ ν k
  · exact hjmax k (hfin.mem_toFinset.mpr ⟨hku, hki₀⟩)
  · exact le_trans (le_of_not_ge hki₀) hi₀j

private noncomputable def greedyPickMax {ι : Type*} (ν : ι → ℝ)
    (hsum : Summable fun i ↦ ν i ^ 2) (used : Finset ι) : Option ι := by
  classical
  exact if h : ∃ i : ι, i ∉ used ∧ 0 < ν i then
    some (Classical.choose (exists_max_unused hsum used h))
  else
    none

private lemma greedyPickMax_eq_some {ι : Type*} {ν : ι → ℝ} (hsum : Summable fun i ↦ ν i ^ 2)
    (used : Finset ι) {j : ι} (hj : greedyPickMax ν hsum used = some j) :
    j ∉ used ∧ 0 < ν j ∧ ∀ k : ι, k ∉ used → ν k ≤ ν j := by
  dsimp [greedyPickMax] at hj
  split_ifs at hj with h
  injection hj with hj'
  subst hj'
  exact Classical.choose_spec (exists_max_unused hsum used h)

private lemma greedyPickMax_eq_none {ι : Type*} {ν : ι → ℝ} (hsum : Summable fun i ↦ ν i ^ 2)
    (used : Finset ι) (hn : greedyPickMax ν hsum used = none) :
    ∀ k : ι, k ∉ used → ν k ≤ 0 := by
  dsimp [greedyPickMax] at hn
  split_ifs at hn with h
  intro k hk
  by_contra hpos
  exact h ⟨k, hk, lt_of_not_ge hpos⟩

private noncomputable def greedyState {ι : Type*} (ν : ι → ℝ)
    (hsum : Summable fun i ↦ ν i ^ 2) : ℕ → Finset ι × Option ι
  | 0 => (∅, greedyPickMax ν hsum ∅)
  | t + 1 => by
      classical
      let st := greedyState ν hsum t
      let used' := match st.2 with
        | some j => insert j st.1
        | none => st.1
      exact (used', greedyPickMax ν hsum used')

private lemma greedyState_snd {ι : Type*} (ν : ι → ℝ)
    (hsum : Summable fun i ↦ ν i ^ 2) (t : ℕ) :
    (greedyState ν hsum t).2 = greedyPickMax ν hsum (greedyState ν hsum t).1 := by
  cases t <;> rfl

private lemma greedyState_fst_mono {ι : Type*} (ν : ι → ℝ)
    (hsum : Summable fun i ↦ ν i ^ 2) {s t : ℕ} (hst : s ≤ t) :
    (greedyState ν hsum s).1 ⊆ (greedyState ν hsum t).1 := by
  classical
  induction hst with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
      refine ih.trans ?_
      dsimp [greedyState]
      cases (greedyState ν hsum m).2 with
      | none => exact Finset.Subset.refl _
      | some j => exact Finset.subset_insert j _

private lemma greedyState_card_le {ι : Type*} (ν : ι → ℝ)
    (hsum : Summable fun i ↦ ν i ^ 2) (t : ℕ) :
    (greedyState ν hsum t).1.card ≤ t := by
  classical
  induction t with
  | zero => simp [greedyState]
  | succ m ih =>
      dsimp [greedyState]
      cases (greedyState ν hsum m).2 with
      | none => exact ih.trans (Nat.le_succ m)
      | some j => exact (Finset.card_insert_le j _).trans (Nat.succ_le_succ ih)

private lemma greedyState_none_succ {ι : Type*} (ν : ι → ℝ)
    (hsum : Summable fun i ↦ ν i ^ 2) {t : ℕ} (hn : (greedyState ν hsum t).2 = none) :
    (greedyState ν hsum (t + 1)).2 = none := by
  dsimp [greedyState]
  rw [hn]
  dsimp
  rwa [← greedyState_snd]

private lemma greedyState_card_eq_of_some {ι : Type*} (ν : ι → ℝ)
    (hsum : Summable fun i ↦ ν i ^ 2) :
    ∀ {t : ℕ} {j : ι}, (greedyState ν hsum t).2 = some j →
      (greedyState ν hsum t).1.card = t ∧
        (∀ x ∈ (greedyState ν hsum t).1, ν j ≤ ν x)
  | 0, j, hj => ⟨by simp [greedyState], fun _ hx ↦ by simp [greedyState] at hx⟩
  | m + 1, j, hj => by
      classical
      cases hm : (greedyState ν hsum m).2 with
      | none =>
          have := greedyState_none_succ ν hsum hm
          rw [hj] at this
          cases this
      | some jm =>
          obtain ⟨hcard, hle⟩ := greedyState_card_eq_of_some ν hsum hm
          have hjm_spec := greedyPickMax_eq_some hsum _ (greedyState_snd ν hsum m ▸ hm)
          have hj_spec := greedyPickMax_eq_some hsum _ (greedyState_snd ν hsum (m + 1) ▸ hj)
          have hfst : (greedyState ν hsum (m + 1)).1 = insert jm (greedyState ν hsum m).1 := by
            simp [greedyState, hm]
          have hj_not_m : j ∉ (greedyState ν hsum m).1 := fun hmem ↦
            hj_spec.1 (hfst ▸ Finset.mem_insert_of_mem hmem)
          have hjjm : ν j ≤ ν jm := hjm_spec.2.2 j hj_not_m
          refine ⟨?_, ?_⟩
          · rw [hfst, Finset.card_insert_of_notMem hjm_spec.1, hcard]
          · intro x hx
            rw [hfst] at hx
            rcases Finset.mem_insert.mp hx with rfl | hxm
            · exact hjjm
            · exact hjjm.trans (hle x hxm)

omit [CompleteSpace H] in
private lemma greedyState_singularValue {ι : Type*} (T : H →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) {ν : ι → ℝ} (hν_nonneg : ∀ i, 0 ≤ ν i)
    (hTb : ∀ i, T (b i) = ν i • b i) (hsum : Summable fun i ↦ ν i ^ 2) (t : ℕ) :
    match (greedyState ν hsum t).2 with
    | some j => (T.singularValue t : ℝ) = ν j
    | none => (T.singularValue t : ℝ) = 0 := by
  classical
  have hnorm : ∀ i, ‖T (b i)‖ = ν i := fun i ↦ by
    rw [hTb i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_of_nonneg (hν_nonneg i)]
  have hpair : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp
    rw [hTb i, hTb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij]
    simp
  cases hpick : (greedyState ν hsum t).2 with
  | none =>
      have hnone := greedyPickMax_eq_none hsum _ (greedyState_snd ν hsum t ▸ hpick)
      have hle : T.singularValue t ≤ 0 := by
        refine b.singularValue_le_of_pairwise_inner_eq_zero hpair (greedyState_card_le ν hsum t)
          fun i hi ↦ ?_
        rw [hnorm i]
        exact le_antisymm (hnone i hi) (hν_nonneg i) |> le_of_eq
      exact NNReal.coe_eq_zero.mpr (nonpos_iff_eq_zero.mp hle)
  | some j =>
      have hj_spec := greedyPickMax_eq_some hsum _ (greedyState_snd ν hsum t ▸ hpick)
      obtain ⟨hcard, hprev⟩ := greedyState_card_eq_of_some ν hsum hpick
      have hupper : (T.singularValue t : ℝ) ≤ ν j := by
        have h1 : T.singularValue t ≤ ⟨ν j, hj_spec.2.1.le⟩ := by
          refine b.singularValue_le_of_pairwise_inner_eq_zero hpair (greedyState_card_le ν hsum t)
            fun i hi ↦ ?_
          rw [hnorm i]
          exact hj_spec.2.2 i hi
        exact_mod_cast h1
      have hlower : ν j ≤ (T.singularValue t : ℝ) := by
        let S : Finset ι := insert j (greedyState ν hsum t).1
        have hScard : t < S.card := by
          rw [Finset.card_insert_of_notMem hj_spec.1, hcard]
          exact Nat.lt_succ_self t
        refine b.le_singularValue_of_pairwise_inner_eq_zero hpair hScard fun i hi ↦ ?_
        rw [hnorm i]
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact le_rfl
        · exact hprev i hi'
      exact le_antisymm hupper hlower

private noncomputable def symmNonnegBasisData {C : TauCeti.HilbertSchmidtOp ℝ H H}
    (hC : IsSymmNonnegHS C) :
    Σ (s : Set H), HilbertBasis s ℝ H × (s → ℝ) :=
  let hspec := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_toContinuousLinearMap C) (isSymmNonnegHS_iff.mp hC).1
  let s := Classical.choose hspec
  let b := Classical.choose (Classical.choose_spec hspec)
  let ν := Classical.choose (Classical.choose_spec (Classical.choose_spec hspec))
  ⟨s, b, ν⟩

private lemma symmNonnegBasisData_spec {C : TauCeti.HilbertSchmidtOp ℝ H H}
    (hC : IsSymmNonnegHS C) :
    let d := symmNonnegBasisData hC
    (∀ x : d.1, 0 ≤ d.2.2 x) ∧
      (∀ x : d.1, C.toContinuousLinearMap (d.2.1 x) = d.2.2 x • d.2.1 x) ∧
      Summable (fun x : d.1 ↦ d.2.2 x ^ 2) := by
  dsimp [symmNonnegBasisData]
  set hspec := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_toContinuousLinearMap C) (isSymmNonnegHS_iff.mp hC).1
  set s := Classical.choose hspec
  set b := Classical.choose (Classical.choose_spec hspec)
  set ν := Classical.choose (Classical.choose_spec (Classical.choose_spec hspec))
  obtain ⟨hbcoe, heig⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec))
  have hb_apply : ∀ x : s, b x = (x : H) := congr_fun hbcoe
  have happly : ∀ x : s, C.toContinuousLinearMap (b x) = ν x • b x := fun x ↦ by
    rw [hb_apply x]
    exact (heig x).apply_eq_smul
  have hnonneg : ∀ x : s, 0 ≤ ν x := fun x ↦ by
    have hpos := (isSymmNonnegHS_iff.mp hC).2 (b x)
    rw [happly x, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 x, one_pow,
      mul_one] at hpos
    exact hpos
  have hsum : Summable (fun x : s ↦ ν x ^ 2) := by
    refine (C.summable_norm_sq_apply b).congr fun x ↦ ?_
    rw [happly x, norm_smul, b.orthonormal.1 x, mul_one, Real.norm_of_nonneg (hnonneg x)]
  exact ⟨hnonneg, happly, hsum⟩

/-- Canonical `t`-th eigenfunction `f_t` of a symmetric positive semidefinite Hilbert–Schmidt
operator `C` (0-indexed: `opEigenvec C 0` corresponds to `f_1` in source notation), equal to `0`
when `¬ IsSymmNonnegHS C` or `opEigenvalue C t = 0`. -/
noncomputable def opEigenvec (C : TauCeti.HilbertSchmidtOp ℝ H H) (t : ℕ) : H := by
  classical
  exact if hC : IsSymmNonnegHS C then
    let d := symmNonnegBasisData hC
    match (greedyState d.2.2 (symmNonnegBasisData_spec hC).2.2 t).2 with
    | some x => d.2.1 x
    | none => 0
  else 0

/-- Full spectral basis and gap-separation witness for any symmetric positive semidefinite
Hilbert–Schmidt operator `C`, linked directly to `opEigenvec C` and `opEigenvalue C`. -/
theorem exists_eigenbasis_of_isSymmNonnegHS {C : TauCeti.HilbertSchmidtOp ℝ H H}
    (hC : IsSymmNonnegHS C) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (ν : s → ℝ),
      (∀ x : s, 0 ≤ ν x) ∧
      (∀ x : s, C.toContinuousLinearMap (b x) = ν x • b x) ∧
      (∀ t : ℕ, 0 < opEigenvalue C t →
        ∃ x : s, b x = opEigenvec C t ∧ ν x = opEigenvalue C t ∧
          ∀ y : s, y ≠ x → 2 * spectralHalfGap C t ≤ |ν y - opEigenvalue C t|) := by
  classical
  let d := symmNonnegBasisData hC
  have hnonneg := (symmNonnegBasisData_spec hC).1
  have happly := (symmNonnegBasisData_spec hC).2.1
  have hsum := (symmNonnegBasisData_spec hC).2.2
  refine ⟨d.1, d.2.1, d.2.2, hnonneg, happly, fun t ht ↦ ?_⟩
  have hsing := greedyState_singularValue C.toContinuousLinearMap d.2.1 hnonneg happly hsum t
  have hvec : opEigenvec C t =
      match (greedyState d.2.2 hsum t).2 with
      | some x => d.2.1 x
      | none => 0 := by
    dsimp [opEigenvec]
    split_ifs
    rfl
  cases hpick : (greedyState d.2.2 hsum t).2 with
  | none =>
      rw [hpick] at hsing
      rw [opEigenvalue_def, hsing] at ht
      exact absurd ht (lt_irrefl 0)
  | some x =>
      rw [hpick] at hsing hvec
      have hνx : d.2.2 x = opEigenvalue C t := by rw [opEigenvalue_def, hsing]
      refine ⟨x, hvec.symm, hνx, fun y hyx ↦ ?_⟩
      by_cases hy_mem : y ∈ (greedyState d.2.2 hsum t).1
      · cases t with
        | zero => simp [greedyState] at hy_mem
        | succ k =>
            cases hpick_k : (greedyState d.2.2 hsum k).2 with
            | none =>
                have := greedyState_none_succ d.2.2 hsum hpick_k
                rw [hpick] at this
                cases this
            | some xk =>
                have hsing_k :=
                  greedyState_singularValue C.toContinuousLinearMap d.2.1 hnonneg happly hsum k
                rw [hpick_k] at hsing_k
                obtain ⟨_, hprev_k⟩ := greedyState_card_eq_of_some d.2.2 hsum hpick_k
                have hfst : (greedyState d.2.2 hsum (k + 1)).1 =
                    insert xk (greedyState d.2.2 hsum k).1 := by
                  ext z
                  simp [greedyState, hpick_k]
                have hxk_le_y : opEigenvalue C k ≤ d.2.2 y := by
                  rw [opEigenvalue_def, hsing_k]
                  rw [hfst] at hy_mem
                  rcases Finset.mem_insert.mp hy_mem with rfl | hym
                  · exact le_rfl
                  · exact hprev_k y hym
                have hgap : 2 * spectralHalfGap C (k + 1) ≤
                    opEigenvalue C k - opEigenvalue C (k + 1) := by
                  rw [spectralHalfGap_def, spectralHalfGapFromSeq_succ]
                  linarith [min_le_right (opEigenvalue C (k + 1) - opEigenvalue C (k + 2))
                    (opEigenvalue C k - opEigenvalue C (k + 1))]
                have hdiff : 0 ≤ d.2.2 y - opEigenvalue C (k + 1) := by
                  linarith [antitone_opEigenvalue C (Nat.le_succ k)]
                rw [abs_of_nonneg hdiff]
                linarith
      · have hy_not_succ : y ∉ (greedyState d.2.2 hsum (t + 1)).1 := by
          simp [greedyState, hpick, Finset.mem_insert, hyx, hy_mem]
        have hy_le_succ : d.2.2 y ≤ opEigenvalue C (t + 1) := by
          have hsing_succ :=
            greedyState_singularValue C.toContinuousLinearMap d.2.1 hnonneg happly hsum (t + 1)
          cases hpick_succ : (greedyState d.2.2 hsum (t + 1)).2 with
          | none =>
              rw [hpick_succ] at hsing_succ
              have hnone :=
                greedyPickMax_eq_none hsum _ (greedyState_snd d.2.2 hsum (t + 1) ▸ hpick_succ)
              rw [opEigenvalue_def, hsing_succ]
              exact hnone y hy_not_succ
          | some x' =>
              rw [hpick_succ] at hsing_succ
              have hx'_spec :=
                greedyPickMax_eq_some hsum _ (greedyState_snd d.2.2 hsum (t + 1) ▸ hpick_succ)
              rw [opEigenvalue_def, hsing_succ]
              exact hx'_spec.2.2 y hy_not_succ
        have hgap : 2 * spectralHalfGap C t ≤ opEigenvalue C t - opEigenvalue C (t + 1) := by
          cases t with
          | zero =>
              rw [spectralHalfGap_def, spectralHalfGapFromSeq_zero]
              linarith
          | succ k =>
              rw [spectralHalfGap_def, spectralHalfGapFromSeq_succ]
              linarith [min_le_left (opEigenvalue C (k + 1) - opEigenvalue C (k + 2))
                (opEigenvalue C k - opEigenvalue C (k + 1))]
        have hdiff : d.2.2 y - opEigenvalue C t ≤ 0 := by
          linarith [antitone_opEigenvalue C (Nat.le_succ t)]
        rw [abs_of_nonpos hdiff]
        linarith

/-- For every positive eigenvalue `0 < opEigenvalue C t` of a symmetric positive semidefinite
Hilbert–Schmidt operator `C`, `opEigenvec C t` is a unit eigenvector with eigenvalue
`opEigenvalue C t`. -/
theorem opEigenvec_spec {C : TauCeti.HilbertSchmidtOp ℝ H H} (hC : IsSymmNonnegHS C) {t : ℕ}
    (ht : 0 < opEigenvalue C t) :
    ‖opEigenvec C t‖ = 1 ∧
      C.toContinuousLinearMap (opEigenvec C t) = opEigenvalue C t • opEigenvec C t := by
  obtain ⟨s, b, ν, -, happly, hex⟩ := exists_eigenbasis_of_isSymmNonnegHS hC
  obtain ⟨x, hbx, hνx, -⟩ := hex t ht
  rw [← hbx, ← hνx]
  exact ⟨b.orthonormal.1 x, happly x⟩

/-- When `opEigenvalue C t = 0`, `opEigenvec C t = 0`. -/
theorem opEigenvec_eq_zero_of_opEigenvalue_eq_zero {C : TauCeti.HilbertSchmidtOp ℝ H H} {t : ℕ}
    (ht : opEigenvalue C t = 0) : opEigenvec C t = 0 := by
  dsimp [opEigenvec]
  split_ifs with hC
  · have hnonneg := (symmNonnegBasisData_spec hC).1
    have happly := (symmNonnegBasisData_spec hC).2.1
    have hsum := (symmNonnegBasisData_spec hC).2.2
    have hsing := greedyState_singularValue C.toContinuousLinearMap (symmNonnegBasisData hC).2.1
      hnonneg happly hsum t
    cases hpick : (greedyState (symmNonnegBasisData hC).2.2 hsum t).2 with
    | none => rfl
    | some x =>
        rw [hpick] at hsing
        have hx_spec := greedyPickMax_eq_some hsum _
          (greedyState_snd (symmNonnegBasisData hC).2.2 hsum t ▸ hpick)
        rw [opEigenvalue_def, hsing] at ht
        linarith [hx_spec.2.1]
  · rfl

/-- `‖opEigenvec C t‖ ≤ 1` for every Hilbert–Schmidt operator `C` and index `t`. -/
theorem norm_opEigenvec_le_one (C : TauCeti.HilbertSchmidtOp ℝ H H) (t : ℕ) :
    ‖opEigenvec C t‖ ≤ 1 := by
  by_cases hC : IsSymmNonnegHS C
  · rcases eq_or_lt_of_le (opEigenvalue_nonneg C t) with ht0 | htpos
    · rw [opEigenvec_eq_zero_of_opEigenvalue_eq_zero ht0.symm, norm_zero]
      exact zero_le_one
    · rw [(opEigenvec_spec hC htpos).1]
  · have h0 : opEigenvec C t = 0 := by
      dsimp [opEigenvec]
      split_ifs
      rfl
    rw [h0, norm_zero]
    exact zero_le_one

/-- Distinct canonical eigenfunctions of `C` are orthogonal: `⟪f_t, f_s⟫_ℝ = 0` for `t ≠ s`. -/
theorem inner_opEigenvec_eq_zero (C : TauCeti.HilbertSchmidtOp ℝ H H) {t s : ℕ} (hts : t ≠ s) :
    ⟪opEigenvec C t, opEigenvec C s⟫_ℝ = 0 := by
  classical
  dsimp [opEigenvec]
  split_ifs with hC
  · have hsum := (symmNonnegBasisData_spec hC).2.2
    cases ht : (greedyState (symmNonnegBasisData hC).2.2 hsum t).2 with
    | none =>
        change ⟪(0 : H), _⟫_ℝ = 0
        simp
    | some xt =>
        cases hs : (greedyState (symmNonnegBasisData hC).2.2 hsum s).2 with
        | none =>
            change ⟪_, (0 : H)⟫_ℝ = 0
            simp
        | some xs =>
            have hneq : xt ≠ xs := by
              rcases lt_trichotomy t s with hlt | rfl | hgt
              · intro heq
                subst heq
                have hmem : xt ∈ (greedyState (symmNonnegBasisData hC).2.2 hsum s).1 := by
                  refine greedyState_fst_mono (symmNonnegBasisData hC).2.2 hsum
                    (Nat.succ_le_of_lt hlt) ?_
                  simp [greedyState, ht]
                exact (greedyPickMax_eq_some hsum _
                  (greedyState_snd (symmNonnegBasisData hC).2.2 hsum s ▸ hs)).1 hmem
              · exact absurd rfl hts
              · intro heq
                subst heq
                have hmem : xt ∈ (greedyState (symmNonnegBasisData hC).2.2 hsum t).1 := by
                  refine greedyState_fst_mono (symmNonnegBasisData hC).2.2 hsum
                    (Nat.succ_le_of_lt hgt) ?_
                  simp [greedyState, hs]
                exact (greedyPickMax_eq_some hsum _
                  (greedyState_snd (symmNonnegBasisData hC).2.2 hsum t ▸ ht)).1 hmem
            exact (symmNonnegBasisData hC).2.1.orthonormal.2 hneq
  · simp

/-- For every `t : ℕ` and symmetric positive semidefinite `C`, `⟪f_t, C f_t⟫_ℝ = λ_t`. -/
theorem inner_opEigenvec_apply_self {C : TauCeti.HilbertSchmidtOp ℝ H H} (hC : IsSymmNonnegHS C)
    (t : ℕ) : ⟪opEigenvec C t, C.toContinuousLinearMap (opEigenvec C t)⟫_ℝ = opEigenvalue C t := by
  rcases eq_or_lt_of_le (opEigenvalue_nonneg C t) with ht0 | htpos
  · rw [← ht0, opEigenvec_eq_zero_of_opEigenvalue_eq_zero ht0.symm]
    simp
  · obtain ⟨hnorm, heig⟩ := opEigenvec_spec hC htpos
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]

/-- Positive spectral half-gap implies positive eigenvalue: `0 < Δ_t → 0 < λ_t`. -/
theorem opEigenvalue_pos_of_spectralHalfGap_pos {C : TauCeti.HilbertSchmidtOp ℝ H H} {t : ℕ}
    (hΔ : 0 < spectralHalfGap C t) : 0 < opEigenvalue C t := by
  have h1 := opEigenvalue_nonneg C (t + 1)
  cases t with
  | zero =>
      rw [spectralHalfGap_def, spectralHalfGapFromSeq_zero] at hΔ
      linarith
  | succ k =>
      rw [spectralHalfGap_def, spectralHalfGapFromSeq_succ] at hΔ
      have hmin : 0 < min (opEigenvalue C (k + 1) - opEigenvalue C (k + 2))
          (opEigenvalue C k - opEigenvalue C (k + 1)) := by linarith
      linarith [lt_min_iff.mp hmin]

end GreedySpectralOrdering

/-! ### 2. Population Covariance Integrability, Symmetry, and Eigenvalue Upper Bounds -/

section PopulationCovariance

variable {Z : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Z ℝ]

/-- On a separable topological domain with Borel-measurable opens, a continuous reproducing kernel
induces a strongly measurable feature map `featureMap H`. -/
theorem stronglyMeasurable_featureMap_of_continuous_scalarKernel [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [SeparableSpace Z]
    (hk : Continuous fun p : Z × Z ↦ scalarKernel H p.1 p.2) :
    StronglyMeasurable (featureMap H) := by
  have : SeparableSpace H := separableSpace_of_continuous_scalarKernel H hk
  exact ((continuous_scalarKernel_iff_continuous_featureMap H).mp hk).stronglyMeasurable

/-- Under `IsBoundedKernel H Mk`, `‖featureMap H z‖ ≤ √Mk` for all `z : Z`. -/
theorem norm_featureMap_le_sqrt {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (z : Z) :
    ‖featureMap H z‖ ≤ √Mk := by
  rw [norm_featureMap_eq_sqrt]
  exact Real.sqrt_le_sqrt (((isBoundedKernel_iff H).mp hMk).2 z)

/-- Under a bounded strongly measurable feature map and finite measure `P`, `featureMap H` is
Bochner integrable. -/
theorem integrable_featureMap [MeasurableSpace Z] (P : Measure Z) [IsFiniteMeasure P]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) :
    Integrable (featureMap H) P :=
  Integrable.of_bound hφ.aestronglyMeasurable √Mk
    (Eventually.of_forall fun z ↦ norm_featureMap_le_sqrt H hMk z)

/-- Under a probability measure and `IsBoundedKernel H Mk`, `‖meanEmbedding H P‖ ≤ √Mk`. -/
theorem norm_meanEmbedding_le_sqrt [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) :
    ‖meanEmbedding H P‖ ≤ √Mk := by
  rw [meanEmbedding_def]
  refine (norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun z ↦ norm_featureMap_le_sqrt H hMk z)).trans ?_
  simp

/-- Integrability of `z ↦ outerSq (featureMap H z - meanEmbedding H P)` under a bounded strongly
measurable feature map. -/
theorem integrable_outerSq_sub_meanEmbedding [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) :
    Integrable (fun z ↦ outerSq (featureMap H z - meanEmbedding H P)) P := by
  have hmeas : StronglyMeasurable (fun z ↦ outerSq (featureMap H z - meanEmbedding H P)) :=
    continuous_outerSq.comp_stronglyMeasurable (hφ.sub stronglyMeasurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((2 * √Mk) ^ 2)
    (Eventually.of_forall fun z ↦ ?_)
  rw [norm_outerSq]
  have hle : ‖featureMap H z - meanEmbedding H P‖ ≤ 2 * √Mk := by
    calc
      ‖featureMap H z - meanEmbedding H P‖ ≤ ‖featureMap H z‖ + ‖meanEmbedding H P‖ :=
        norm_sub_le _ _
      _ ≤ √Mk + √Mk := add_le_add (norm_featureMap_le_sqrt H hMk z)
          (norm_meanEmbedding_le_sqrt H P hMk)
      _ = 2 * √Mk := by ring
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private noncomputable def hsEvalLinear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E) :
    TauCeti.HilbertSchmidtOp ℝ E E →ₗ[ℝ] E where
  toFun T := T.toContinuousLinearMap v
  map_add' S T := by simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
  map_smul' c T := by simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul]

private noncomputable def hsMatrixEntryCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u v : E) :
    TauCeti.HilbertSchmidtOp ℝ E E →L[ℝ] ℝ :=
  (innerSL ℝ u).comp
    ((hsEvalLinear v).mkContinuous ‖v‖ fun T ↦ by
      simpa [hsEvalLinear, mul_comm] using norm_toContinuousLinearMap_apply_le T v)

private lemma hsMatrixEntryCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u v : E) (T : TauCeti.HilbertSchmidtOp ℝ E E) :
    hsMatrixEntryCLM u v T = ⟪u, T.toContinuousLinearMap v⟫_ℝ := by
  simp [hsMatrixEntryCLM, hsEvalLinear]

/-- Integral formula for matrix elements `⟪u, Σ_P v⟫_ℝ` of the population covariance operator. -/
theorem inner_covOp_apply [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) (u v : H) :
    ⟪u, (covOp H P).toContinuousLinearMap v⟫_ℝ =
      ∫ z, ⟪u, featureMap H z - meanEmbedding H P⟫_ℝ *
        ⟪v, featureMap H z - meanEmbedding H P⟫_ℝ ∂P := by
  have hint := integrable_outerSq_sub_meanEmbedding H P hMk hφ
  have hcomm := (hsMatrixEntryCLM u v).integral_comp_comm hint
  rw [covOp_def, ← hsMatrixEntryCLM_apply, ← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [hsMatrixEntryCLM_apply, toContinuousLinearMap_outerSq_apply, inner_smul_right,
    real_inner_comm, mul_comm]

/-- Quadratic form `⟪h, Σ_P h⟫_ℝ = ∫ z, ⟪h, φ(z) - μ_P⟫_ℝ^2 ∂P` of the population covariance
operator. -/
theorem inner_covOp_self [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) (h : H) :
    ⟪h, (covOp H P).toContinuousLinearMap h⟫_ℝ =
      ∫ z, ⟪h, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2 ∂P := by
  rw [inner_covOp_apply H P hMk hφ h h]
  simp [sq]

/-- The population covariance operator `covOp H P` is symmetric and positive semidefinite. -/
theorem isSymmNonnegHS_covOp [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) :
    IsSymmNonnegHS (covOp H P) := by
  rw [isSymmNonnegHS_iff]
  refine ⟨fun u v ↦ ?_, fun h ↦ ?_⟩
  · change ⟪(covOp H P).toContinuousLinearMap u, v⟫_ℝ =
      ⟪u, (covOp H P).toContinuousLinearMap v⟫_ℝ
    rw [real_inner_comm, inner_covOp_apply H P hMk hφ v u, inner_covOp_apply H P hMk hφ u v]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    ring
  · rw [inner_covOp_self H P hMk hφ h]
    exact integral_nonneg fun z ↦ sq_nonneg _

/-- For `0 ≤ p ≤ 1`, the population within-group covariance operator `withinGroupCovOp H p P_X P_Y`
is symmetric and positive semidefinite. -/
theorem isSymmNonnegHS_withinGroupCovOp [MeasurableSpace Z] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) :
    IsSymmNonnegHS (withinGroupCovOp H p P_X P_Y) := by
  have hX := isSymmNonnegHS_iff.mp (isSymmNonnegHS_covOp H P_X hMk hφ)
  have hY := isSymmNonnegHS_iff.mp (isSymmNonnegHS_covOp H P_Y hMk hφ)
  rw [isSymmNonnegHS_iff]
  refine ⟨fun u v ↦ ?_, fun h ↦ ?_⟩
  · change ⟪(withinGroupCovOp H p P_X P_Y).toContinuousLinearMap u, v⟫_ℝ =
      ⟪u, (withinGroupCovOp H p P_X P_Y).toContinuousLinearMap v⟫_ℝ
    rw [withinGroupCovOp_def]
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, add_apply, smul_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have h1 : ⟪(covOp H P_X).toContinuousLinearMap u, v⟫_ℝ =
        ⟪u, (covOp H P_X).toContinuousLinearMap v⟫_ℝ := hX.1 u v
    have h2 : ⟪(covOp H P_Y).toContinuousLinearMap u, v⟫_ℝ =
        ⟪u, (covOp H P_Y).toContinuousLinearMap v⟫_ℝ := hY.1 u v
    rw [h1, h2]
  · rw [withinGroupCovOp_def]
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, add_apply, smul_apply,
      inner_add_right, inner_smul_right]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (hX.2 h)) (mul_nonneg hp0 (hY.2 h))

/-- Every eigenvalue of `covOp H P` is bounded above by `M_k` under `IsBoundedKernel H Mk`. -/
theorem opEigenvalue_covOp_le [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) (t : ℕ) :
    opEigenvalue (covOp H P) t ≤ Mk := by
  obtain ⟨hMk0, hMk_diag⟩ := (isBoundedKernel_iff H).mp hMk
  have hsymm := isSymmNonnegHS_covOp H P hMk hφ
  rcases eq_or_lt_of_le (opEigenvalue_nonneg (covOp H P) t) with ht0 | htpos
  · linarith
  · obtain ⟨hnorm, -⟩ := opEigenvec_spec hsymm htpos
    rw [← inner_opEigenvec_apply_self hsymm t, inner_covOp_self H P hMk hφ]
    set f := opEigenvec (covOp H P) t
    have hint_φ : Integrable (featureMap H) P := integrable_featureMap H P hMk hφ
    have hint_inner : Integrable (fun z ↦ ⟪f, featureMap H z⟫_ℝ) P :=
      (innerSL ℝ f).integrable_comp hint_φ
    have hint_sq : Integrable (fun z ↦ ⟪f, featureMap H z⟫_ℝ ^ 2) P := by
      refine Integrable.of_bound (hint_inner.aestronglyMeasurable.pow 2) Mk
        (Eventually.of_forall fun z ↦ ?_)
      have hcs : |⟪f, featureMap H z⟫_ℝ| ≤ ‖featureMap H z‖ := by
        simpa [hnorm, one_mul] using abs_real_inner_le_norm f (featureMap H z)
      have hsq : ⟪f, featureMap H z⟫_ℝ ^ 2 ≤ ‖featureMap H z‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq.trans ((norm_featureMap_sq H z).le.trans (hMk_diag z))
    have hexp_mean : ∫ z, ⟪f, featureMap H z⟫_ℝ ∂P = ⟪f, meanEmbedding H P⟫_ℝ := by
      simpa [meanEmbedding_def] using ((innerSL ℝ f).integral_comp_comm hint_φ)
    have hvar : ∫ z, ⟪f, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2 ∂P =
        (∫ z, ⟪f, featureMap H z⟫_ℝ ^ 2 ∂P) - ⟪f, meanEmbedding H P⟫_ℝ ^ 2 := by
      let c := ⟪f, meanEmbedding H P⟫_ℝ
      have h1 : Integrable (fun z ↦ ⟪f, featureMap H z⟫_ℝ ^ 2 -
          (2 * c) * ⟪f, featureMap H z⟫_ℝ) P :=
        hint_sq.sub (hint_inner.const_mul (2 * c))
      have hexpand : ∀ z, ⟪f, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2 =
          (⟪f, featureMap H z⟫_ℝ ^ 2 - (2 * c) * ⟪f, featureMap H z⟫_ℝ) + c ^ 2 := fun z ↦ by
        rw [inner_sub_right]
        ring
      rw [integral_congr_ae (Eventually.of_forall hexpand), integral_add h1 (integrable_const _),
        integral_sub hint_sq (hint_inner.const_mul (2 * c)), integral_const_mul, hexp_mean,
        integral_const]
      simp [c]
      ring
    rw [hvar]
    have hbound : ∫ z, ⟪f, featureMap H z⟫_ℝ ^ 2 ∂P ≤ Mk := by
      refine (integral_mono hint_sq (integrable_const Mk) fun z ↦ ?_).trans ?_
      · have hcs : |⟪f, featureMap H z⟫_ℝ| ≤ ‖featureMap H z‖ := by
          simpa [hnorm, one_mul] using abs_real_inner_le_norm f (featureMap H z)
        calc
          ⟪f, featureMap H z⟫_ℝ ^ 2 = |⟪f, featureMap H z⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ ‖featureMap H z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
          _ = scalarKernel H z z := norm_featureMap_sq H z
          _ ≤ Mk := hMk_diag z
      · simp
    nlinarith [sq_nonneg ⟪f, meanEmbedding H P⟫_ℝ]

/-- Every eigenvalue of `withinGroupCovOp H p P_X P_Y` (`0 ≤ p ≤ 1`) is bounded above by `M_k`. -/
theorem opEigenvalue_withinGroupCovOp_le [MeasurableSpace Z] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) (t : ℕ) :
    opEigenvalue (withinGroupCovOp H p P_X P_Y) t ≤ Mk := by
  obtain ⟨hMk0, -⟩ := (isBoundedKernel_iff H).mp hMk
  have hsymm := isSymmNonnegHS_withinGroupCovOp H hp0 hp1 P_X P_Y hMk hφ
  rcases eq_or_lt_of_le (opEigenvalue_nonneg (withinGroupCovOp H p P_X P_Y) t) with ht0 | htpos
  · linarith
  · obtain ⟨hnorm, -⟩ := opEigenvec_spec hsymm htpos
    rw [← inner_opEigenvec_apply_self hsymm t]
    set f := opEigenvec (withinGroupCovOp H p P_X P_Y) t
    rw [withinGroupCovOp_def]
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, add_apply, smul_apply,
      inner_add_right, inner_smul_right]
    have hle_op : ∀ (Q : Measure Z) [IsProbabilityMeasure Q],
        ⟪f, (covOp H Q).toContinuousLinearMap f⟫_ℝ ≤ Mk := fun Q _ ↦ by
      have h0 : (covOp H Q).toContinuousLinearMap.singularValue 0 =
          ‖(covOp H Q).toContinuousLinearMap‖₊ := ContinuousLinearMap.singularValue_zero _
      have hop0 : ‖(covOp H Q).toContinuousLinearMap‖ ≤ Mk := by
        have := opEigenvalue_covOp_le H Q hMk hφ 0
        rwa [opEigenvalue_def, h0] at this
      have hfnorm : ‖(covOp H Q).toContinuousLinearMap f‖ ≤ Mk := by
        calc
          ‖(covOp H Q).toContinuousLinearMap f‖ ≤
              ‖(covOp H Q).toContinuousLinearMap‖ * ‖f‖ :=
            (covOp H Q).toContinuousLinearMap.le_opNorm f
          _ ≤ Mk * 1 := by rw [hnorm]; linarith
          _ = Mk := mul_one Mk
      calc
        ⟪f, (covOp H Q).toContinuousLinearMap f⟫_ℝ ≤
            ‖f‖ * ‖(covOp H Q).toContinuousLinearMap f‖ := real_inner_le_norm _ _
        _ ≤ Mk := by rw [hnorm, one_mul]; exact hfnorm
    have hX := hle_op P_X
    have hY := hle_op P_Y
    nlinarith

/-- Under a probability measure `P` with finite expected kernel diagonal
`∫ z, k(z, z) ∂P < ∞` (`Integrable (fun z ↦ scalarKernel H z z) P`) and strongly measurable
`featureMap H`, `featureMap H` is Bochner integrable (Section 2.1, line 229). -/
theorem integrable_featureMap_of_integrable_diag [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] (hdiag : Integrable (fun z ↦ scalarKernel H z z) P)
    (hφ : StronglyMeasurable (featureMap H)) :
    Integrable (featureMap H) P := by
  have hdom : Integrable (fun z ↦ 1 + scalarKernel H z z) P :=
    (integrable_const (1 : ℝ)).add hdiag
  refine hdom.mono' hφ.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  have hsq : ‖featureMap H z‖ ^ 2 = scalarKernel H z z := norm_featureMap_sq H z
  nlinarith [norm_nonneg (featureMap H z), sq_nonneg (‖featureMap H z‖ - 1)]

/-- Under `Integrable (fun z ↦ scalarKernel H z z) P` and strongly measurable `featureMap H`,
the centered rank-one outer product `z ↦ (φ(z) - μ_P)^{\otimes 2}` is Bochner integrable in
`TauCeti.HilbertSchmidtOp ℝ H H` (Section 2.1, line 229). -/
theorem integrable_outerSq_sub_meanEmbedding_of_integrable_diag [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P]
    (hdiag : Integrable (fun z ↦ scalarKernel H z z) P)
    (hφ : StronglyMeasurable (featureMap H)) :
    Integrable (fun z ↦ outerSq (featureMap H z - meanEmbedding H P)) P := by
  have hmeas : StronglyMeasurable (fun z ↦ outerSq (featureMap H z - meanEmbedding H P)) :=
    continuous_outerSq.comp_stronglyMeasurable (hφ.sub stronglyMeasurable_const)
  have hdom : Integrable (fun z ↦ 2 * scalarKernel H z z + 2 * ‖meanEmbedding H P‖ ^ 2) P :=
    (hdiag.const_mul 2).add (integrable_const _)
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [norm_outerSq, ← norm_featureMap_sq H z]
  have htri : ‖featureMap H z - meanEmbedding H P‖ ≤ ‖featureMap H z‖ + ‖meanEmbedding H P‖ :=
    norm_sub_le _ _
  nlinarith [norm_nonneg (featureMap H z - meanEmbedding H P),
    norm_nonneg (featureMap H z), norm_nonneg (meanEmbedding H P),
    sq_nonneg (‖featureMap H z‖ - ‖meanEmbedding H P‖)]

/-- Integral formula for matrix elements `⟪u, Σ_P v⟫_ℝ` under mere diagonal integrability
`Integrable (fun z ↦ scalarKernel H z z) P` (Section 2.1). -/
theorem inner_covOp_apply_of_integrable_diag [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] (hdiag : Integrable (fun z ↦ scalarKernel H z z) P)
    (hφ : StronglyMeasurable (featureMap H)) (u v : H) :
    ⟪u, (covOp H P).toContinuousLinearMap v⟫_ℝ =
      ∫ z, ⟪u, featureMap H z - meanEmbedding H P⟫_ℝ *
        ⟪v, featureMap H z - meanEmbedding H P⟫_ℝ ∂P := by
  have hint := integrable_outerSq_sub_meanEmbedding_of_integrable_diag H P hdiag hφ
  have hcomm := (hsMatrixEntryCLM u v).integral_comp_comm hint
  rw [covOp_def, ← hsMatrixEntryCLM_apply, ← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [hsMatrixEntryCLM_apply, toContinuousLinearMap_outerSq_apply, inner_smul_right,
    real_inner_comm, mul_comm]

/-- Quadratic form `⟪h, Σ_P h⟫_ℝ = ∫ z, ⟪h, φ(z) - μ_P⟫_ℝ^2 ∂P` under diagonal integrability. -/
theorem inner_covOp_self_of_integrable_diag [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] (hdiag : Integrable (fun z ↦ scalarKernel H z z) P)
    (hφ : StronglyMeasurable (featureMap H)) (h : H) :
    ⟪h, (covOp H P).toContinuousLinearMap h⟫_ℝ =
      ∫ z, ⟪h, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2 ∂P := by
  rw [inner_covOp_apply_of_integrable_diag H P hdiag hφ h h]
  simp [sq]

/-- Symmetry and positive semidefiniteness of `covOp H P` under diagonal integrability
`Integrable (fun z ↦ scalarKernel H z z) P` (Section 2.1, line 230). -/
theorem isSymmNonnegHS_covOp_of_integrable_diag [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] (hdiag : Integrable (fun z ↦ scalarKernel H z z) P)
    (hφ : StronglyMeasurable (featureMap H)) :
    IsSymmNonnegHS (covOp H P) := by
  rw [isSymmNonnegHS_iff]
  refine ⟨fun u v ↦ ?_, fun h ↦ ?_⟩
  · change ⟪(covOp H P).toContinuousLinearMap u, v⟫_ℝ =
      ⟪u, (covOp H P).toContinuousLinearMap v⟫_ℝ
    rw [real_inner_comm, inner_covOp_apply_of_integrable_diag H P hdiag hφ v u,
      inner_covOp_apply_of_integrable_diag H P hdiag hφ u v]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    ring
  · rw [inner_covOp_self_of_integrable_diag H P hdiag hφ h]
    exact integral_nonneg fun z ↦ sq_nonneg _

private lemma summable_and_tsum_opEigenvalue_of_sum_inner_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : TauCeti.HilbertSchmidtOp ℝ E E) (hC : IsSymmNonnegHS C) {M : ℝ}
    (hbound : ∀ (s : Set E) (b : HilbertBasis s ℝ E) (u : Finset s),
      ∑ x ∈ u, ⟪b x, C.toContinuousLinearMap (b x)⟫_ℝ ≤ M) :
    Summable (opEigenvalue C) ∧ ∑' t : ℕ, opEigenvalue C t ≤ M := by
  classical
  obtain ⟨s, b, ν, hν_nn, hCb, hex⟩ := exists_eigenbasis_of_isSymmNonnegHS hC
  have hν_eq : ∀ x : s, ν x = ⟪b x, C.toContinuousLinearMap (b x)⟫_ℝ := fun x ↦ by
    rw [hCb x, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 x, one_pow, mul_one]
  have hsum_ν : Summable ν := by
    refine summable_of_sum_le hν_nn (c := M) fun u ↦ ?_
    simp_rw [hν_eq]
    exact hbound s b u
  let posS_set : Set s := {x | 0 < ν x}
  let posN_set : Set ℕ := {t | 0 < opEigenvalue C t}
  let posS := ↥posS_set
  let posN := ↥posN_set
  have hpickN : ∀ t : posN, ∃ x : posS, b x.1 = opEigenvec C t.1 ∧ ν x.1 = opEigenvalue C t.1 :=
    fun t ↦ by
      obtain ⟨x, hbx, hνx, -⟩ := hex t.1 t.2
      exact ⟨⟨x, Set.mem_ofPred.mpr (hνx ▸ t.2)⟩, hbx, hνx⟩
  let toFun : posN → posS := fun t ↦ Classical.choose (hpickN t)
  have htoFun_vec : ∀ t : posN, b (toFun t).1 = opEigenvec C t.1 := fun t ↦
    (Classical.choose_spec (hpickN t)).1
  have htoFun_val : ∀ t : posN, ν (toFun t).1 = opEigenvalue C t.1 := fun t ↦
    (Classical.choose_spec (hpickN t)).2
  have htoFun_inj : Function.Injective toFun := fun t₁ t₂ h ↦ by
    by_contra hne
    have hne' : t₁.1 ≠ t₂.1 := fun heq ↦ hne (Subtype.ext heq)
    have h0 : ⟪opEigenvec C t₁.1, opEigenvec C t₂.1⟫_ℝ = 0 := inner_opEigenvec_eq_zero C hne'
    have h1 : ⟪b (toFun t₁).1, b (toFun t₂).1⟫_ℝ = 1 := by
      rw [congrArg Subtype.val h, real_inner_self_eq_norm_sq, b.orthonormal.1 _, one_pow]
    rw [htoFun_vec t₁, htoFun_vec t₂] at h1
    linarith
  have htoFun_surj : Function.Surjective toFun := fun x ↦ by
    by_contra hnone
    push Not at hnone
    have h_ex : ∃ t : ℕ, opEigenvalue C t < ν x.1 :=
      ((tendsto_opEigenvalue_atTop C).eventually (Iio_mem_nhds x.2)).exists
    let T₀ : ℕ := Nat.find h_ex
    have hT₀_lt : opEigenvalue C T₀ < ν x.1 := Nat.find_spec h_ex
    have hprev : ∀ t < T₀, ν x.1 ≤ opEigenvalue C t := fun t ht ↦
      le_of_not_gt (Nat.find_min h_ex ht)
    have hpick : ∀ t < T₀, ∃ y : s, b y = opEigenvec C t ∧ ν y = opEigenvalue C t := fun t ht ↦ by
      obtain ⟨y, hby, hνy, -⟩ := hex t (lt_of_lt_of_le x.2 (hprev t ht))
      exact ⟨y, hby, hνy⟩
    let fidx : Fin T₀ → s := fun i ↦ Classical.choose (hpick i.1 i.2)
    have hfidx_vec : ∀ i : Fin T₀, b (fidx i) = opEigenvec C i.1 := fun i ↦
      (Classical.choose_spec (hpick i.1 i.2)).1
    have hfidx_val : ∀ i : Fin T₀, ν (fidx i) = opEigenvalue C i.1 := fun i ↦
      (Classical.choose_spec (hpick i.1 i.2)).2
    have hfidx_inj : Function.Injective fidx := fun i j hij ↦ by
      by_contra hne
      have hne' : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
      have h0 : ⟪opEigenvec C i.1, opEigenvec C j.1⟫_ℝ = 0 := inner_opEigenvec_eq_zero C hne'
      have h1 : ⟪b (fidx i), b (fidx j)⟫_ℝ = 1 := by
        rw [hij, real_inner_self_eq_norm_sq, b.orthonormal.1 (fidx j), one_pow]
      rw [hfidx_vec i, hfidx_vec j] at h1
      linarith
    have hx_not_mem : x.1 ∉ Finset.univ.image fidx := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨i, hi⟩
      have hpos_i : 0 < opEigenvalue C i.1 := lt_of_lt_of_le x.2 (hprev i.1 i.2)
      apply hnone ⟨i.1, hpos_i⟩
      apply Subtype.ext
      by_contra hne_s
      have h0 : ⟪b (toFun ⟨i.1, hpos_i⟩).1, b x.1⟫_ℝ = 0 := b.orthonormal.2 hne_s
      rw [htoFun_vec ⟨i.1, hpos_i⟩, ← hi, hfidx_vec i, real_inner_self_eq_norm_sq,
        (opEigenvec_spec hC hpos_i).1, one_pow] at h0
      norm_num at h0
    let S : Finset s := insert x.1 (Finset.univ.image fidx)
    have hScard : T₀ < S.card := by
      rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_image_of_injective _ hfidx_inj,
        Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_self T₀
    have hpair : Pairwise fun y₁ y₂ : s ↦
        ⟪C.toContinuousLinearMap (b y₁), C.toContinuousLinearMap (b y₂)⟫_ℝ = 0 := by
      intro y₁ y₂ hy
      rw [hCb y₁, hCb y₂, inner_smul_left, inner_smul_right, b.orthonormal.2 hy]
      simp
    have hle_sing := b.le_singularValue_of_pairwise_inner_eq_zero hpair hScard (c := ν x.1)
      fun y hy ↦ by
        rw [hCb y, norm_smul, b.orthonormal.1 y, mul_one, Real.norm_of_nonneg (hν_nn y)]
        rcases Finset.mem_insert.mp hy with rfl | hyimg
        · exact le_rfl
        · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hyimg
          obtain ⟨i, rfl⟩ := hyimg
          rw [hfidx_val i]; exact hprev i.1 i.2
    rw [← opEigenvalue_def C T₀] at hle_sing
    linarith
  let e : posN ≃ posS := Equiv.ofBijective toFun ⟨htoFun_inj, htoFun_surj⟩
  have hsum_posS : Summable (fun x : posS ↦ ν x.1) := hsum_ν.subtype (fun x ↦ 0 < ν x)
  have hsum_posN : Summable (fun t : posN ↦ opEigenvalue C t.1) :=
    (e.summable_iff.mpr hsum_posS).congr fun t ↦ htoFun_val t
  have hsum_nat : Summable (opEigenvalue C) := by
    rw [← (Subtype.coe_injective (p := fun t : ℕ ↦ 0 < opEigenvalue C t)).summable_iff
      (f := opEigenvalue C)]
    · exact hsum_posN
    · intro t ht
      have hnot : ¬ (0 < opEigenvalue C t) := fun h ↦ ht ⟨⟨t, h⟩, rfl⟩
      exact le_antisymm (not_lt.mp hnot) (opEigenvalue_nonneg C t)
  have htsum_le : ∑' t : ℕ, opEigenvalue C t ≤ M := by
    have hN_sub : ∑' t : ℕ, opEigenvalue C t = ∑' t : posN, opEigenvalue C t.1 := by
      refine (tsum_subtype_eq_of_support_subset (s := posN_set) ?_).symm
      intro t ht
      rw [Function.mem_support, ne_eq] at ht
      exact lt_of_le_of_ne (opEigenvalue_nonneg C t) (Ne.symm ht)
    have hS_sub : ∑' x : s, ν x = ∑' x : posS, ν x.1 := by
      refine (tsum_subtype_eq_of_support_subset (s := posS_set) ?_).symm
      intro x hx
      rw [Function.mem_support, ne_eq] at hx
      exact lt_of_le_of_ne (hν_nn x) (Ne.symm hx)
    have heq_pos : ∑' t : posN, opEigenvalue C t.1 = ∑' x : posS, ν x.1 := by
      rw [← Equiv.tsum_eq e (fun x : posS ↦ ν x.1)]
      exact tsum_congr fun t ↦ (htoFun_val t).symm
    rw [hN_sub, heq_pos, ← hS_sub]
    exact hsum_ν.tsum_le_of_sum_le fun u ↦ by
      simp_rw [hν_eq]
      exact hbound s b u
  exact ⟨hsum_nat, htsum_le⟩

private lemma finset_sum_inner_covOp_le [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] (hdiag : Integrable (fun z ↦ scalarKernel H z z) P)
    (hφ : StronglyMeasurable (featureMap H)) (s : Set H) (b : HilbertBasis s ℝ H)
    (u : Finset s) :
    ∑ x ∈ u, ⟪b x, (covOp H P).toContinuousLinearMap (b x)⟫_ℝ ≤
      (∫ z, scalarKernel H z z ∂P) - ‖meanEmbedding H P‖ ^ 2 := by
  classical
  have hint_φ : Integrable (featureMap H) P :=
    integrable_featureMap_of_integrable_diag H P hdiag hφ
  have hint_cent_sq : Integrable (fun z ↦ ‖featureMap H z - meanEmbedding H P‖ ^ 2) P := by
    have hmeas : StronglyMeasurable (fun z ↦ ‖featureMap H z - meanEmbedding H P‖ ^ 2) :=
      ((hφ.sub stronglyMeasurable_const).norm).pow 2
    have hdom : Integrable (fun z ↦ 2 * scalarKernel H z z + 2 * ‖meanEmbedding H P‖ ^ 2) P :=
      (hdiag.const_mul 2).add (integrable_const _)
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← norm_featureMap_sq H z]
    have htri : ‖featureMap H z - meanEmbedding H P‖ ≤ ‖featureMap H z‖ + ‖meanEmbedding H P‖ :=
      norm_sub_le _ _
    nlinarith [norm_nonneg (featureMap H z - meanEmbedding H P),
      norm_nonneg (featureMap H z), norm_nonneg (meanEmbedding H P),
      sq_nonneg (‖featureMap H z‖ - ‖meanEmbedding H P‖)]
  have hint_proj : ∀ x : s,
      Integrable (fun z ↦ ⟪b x, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2) P :=
    fun x ↦ hint_cent_sq.mono'
      (((innerSL ℝ (b x)).continuous.comp_stronglyMeasurable
        (hφ.sub stronglyMeasurable_const)).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [b.orthonormal.1 x] using
            abs_real_inner_le_norm (b x) (featureMap H z - meanEmbedding H P)) 2)
  have hint_finset_sum : ∀ v : Finset s,
      Integrable (fun z ↦ ∑ x ∈ v, ⟪b x, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2) P := by
    intro v
    induction v using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
        have heq : (fun z ↦ ∑ x ∈ insert a s', ⟪b x, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2) =
            fun z ↦ ⟪b a, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2 +
              ∑ x ∈ s', ⟪b x, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2 :=
          funext fun z ↦ Finset.sum_insert ha
        rw [heq]
        exact (hint_proj a).add ih
  have hfinset_sum_int :
      (∑ x ∈ u, ∫ z, ⟪b x, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2 ∂P) =
        ∫ z, (∑ x ∈ u, ⟪b x, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2) ∂P := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, ih, ← integral_add (hint_proj a) (hint_finset_sum s')]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        simp_rw [Finset.sum_insert ha]
  have hint_expand : ∫ z, ‖featureMap H z - meanEmbedding H P‖ ^ 2 ∂P =
      (∫ z, scalarKernel H z z ∂P) - ‖meanEmbedding H P‖ ^ 2 := by
    have hint_inner : Integrable (fun z ↦ ⟪featureMap H z, meanEmbedding H P⟫_ℝ) P :=
      ((innerSL ℝ (meanEmbedding H P)).integrable_comp hint_φ).congr
        (Eventually.of_forall fun z ↦ by simp [real_inner_comm])
    have hexp_inner : ∫ z, ⟪featureMap H z, meanEmbedding H P⟫_ℝ ∂P =
        ‖meanEmbedding H P‖ ^ 2 := by
      have hc := (innerSL ℝ (meanEmbedding H P)).integral_comp_comm hint_φ
      simp only [innerSL_apply_apply, ← meanEmbedding_def, real_inner_self_eq_norm_sq] at hc
      have hcomm : (∫ z, ⟪featureMap H z, meanEmbedding H P⟫_ℝ ∂P) =
          ∫ z, ⟪meanEmbedding H P, featureMap H z⟫_ℝ ∂P :=
        integral_congr_ae (Eventually.of_forall fun z ↦ real_inner_comm _ _)
      linarith
    have hpt_sq : ∀ z : Z, ‖featureMap H z - meanEmbedding H P‖ ^ 2 =
        (scalarKernel H z z - 2 * ⟪featureMap H z, meanEmbedding H P⟫_ℝ) +
          ‖meanEmbedding H P‖ ^ 2 := fun z ↦ by
      rw [norm_sub_sq_real, norm_featureMap_sq H z]
    have h1 : ∫ z, ((scalarKernel H z z - 2 * ⟪featureMap H z, meanEmbedding H P⟫_ℝ) +
          ‖meanEmbedding H P‖ ^ 2) ∂P =
        (∫ z, (scalarKernel H z z - 2 * ⟪featureMap H z, meanEmbedding H P⟫_ℝ) ∂P) +
          ∫ _ : Z, ‖meanEmbedding H P‖ ^ 2 ∂P :=
      integral_add (hdiag.sub (hint_inner.const_mul 2)) (integrable_const _)
    have h2 : ∫ z, (scalarKernel H z z - 2 * ⟪featureMap H z, meanEmbedding H P⟫_ℝ) ∂P =
        (∫ z, scalarKernel H z z ∂P) - 2 * ∫ z, ⟪featureMap H z, meanEmbedding H P⟫_ℝ ∂P := by
      rw [integral_sub hdiag (hint_inner.const_mul 2), integral_const_mul]
    have h3 : ∫ _ : Z, ‖meanEmbedding H P‖ ^ 2 ∂P = ‖meanEmbedding H P‖ ^ 2 := by simp
    rw [integral_congr_ae (Eventually.of_forall hpt_sq), h1, h2, h3, hexp_inner]
    ring
  calc
    ∑ x ∈ u, ⟪b x, (covOp H P).toContinuousLinearMap (b x)⟫_ℝ
        = ∑ x ∈ u, ∫ z, ⟪b x, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2 ∂P :=
          Finset.sum_congr rfl fun x _ ↦ inner_covOp_self_of_integrable_diag H P hdiag hφ (b x)
    _ = ∫ z, (∑ x ∈ u, ⟪b x, featureMap H z - meanEmbedding H P⟫_ℝ ^ 2) ∂P := hfinset_sum_int
    _ ≤ ∫ z, ‖featureMap H z - meanEmbedding H P‖ ^ 2 ∂P := by
          refine integral_mono (hint_finset_sum u) hint_cent_sq fun z ↦ ?_
          simpa [Real.norm_eq_abs, sq_abs] using
            b.orthonormal.sum_inner_products_le (s := u) (featureMap H z - meanEmbedding H P)
    _ = (∫ z, scalarKernel H z z ∂P) - ‖meanEmbedding H P‖ ^ 2 := hint_expand

/-- Trace-class summability `∑' t, λ_t < ∞` and trace bound
`∑' t, λ_t ≤ ∫ z, ‖φ(z) - μ_P‖^2 ∂P = (∫ z, k(z, z) ∂P) - ‖μ_P‖^2` for `covOp H P` under
`Integrable (fun z ↦ scalarKernel H z z) P` (Section 2.1, line 230, and Appendix A, lines
674–677). -/
theorem summable_and_tsum_opEigenvalue_covOp_le [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] (hdiag : Integrable (fun z ↦ scalarKernel H z z) P)
    (hφ : StronglyMeasurable (featureMap H)) :
    Summable (opEigenvalue (covOp H P)) ∧
      ∑' t : ℕ, opEigenvalue (covOp H P) t ≤
        (∫ z, scalarKernel H z z ∂P) - ‖meanEmbedding H P‖ ^ 2 :=
  summable_and_tsum_opEigenvalue_of_sum_inner_le (covOp H P)
    (isSymmNonnegHS_covOp_of_integrable_diag H P hdiag hφ)
    (finset_sum_inner_covOp_le H P hdiag hφ)

/-- For `0 ≤ p ≤ 1` and probability measures `P_X, P_Y` with integrable kernel diagonals
`Integrable (fun z ↦ scalarKernel H z z) P_X` and `Integrable (fun z ↦ scalarKernel H z z) P_Y`,
the population within-group covariance operator `withinGroupCovOp H p P_X P_Y` is symmetric and
positive semidefinite (Section 2.1, line 230). -/
theorem isSymmNonnegHS_withinGroupCovOp_of_integrable_diag [MeasurableSpace Z] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P_X P_Y : Measure Z)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    (hdiagX : Integrable (fun z ↦ scalarKernel H z z) P_X)
    (hdiagY : Integrable (fun z ↦ scalarKernel H z z) P_Y)
    (hφ : StronglyMeasurable (featureMap H)) :
    IsSymmNonnegHS (withinGroupCovOp H p P_X P_Y) := by
  have hX := isSymmNonnegHS_iff.mp (isSymmNonnegHS_covOp_of_integrable_diag H P_X hdiagX hφ)
  have hY := isSymmNonnegHS_iff.mp (isSymmNonnegHS_covOp_of_integrable_diag H P_Y hdiagY hφ)
  rw [isSymmNonnegHS_iff]
  refine ⟨fun u v ↦ ?_, fun h ↦ ?_⟩
  · change ⟪(withinGroupCovOp H p P_X P_Y).toContinuousLinearMap u, v⟫_ℝ =
      ⟪u, (withinGroupCovOp H p P_X P_Y).toContinuousLinearMap v⟫_ℝ
    rw [withinGroupCovOp_def]
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, add_apply, smul_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have h1 : ⟪(covOp H P_X).toContinuousLinearMap u, v⟫_ℝ =
        ⟪u, (covOp H P_X).toContinuousLinearMap v⟫_ℝ := hX.1 u v
    have h2 : ⟪(covOp H P_Y).toContinuousLinearMap u, v⟫_ℝ =
        ⟪u, (covOp H P_Y).toContinuousLinearMap v⟫_ℝ := hY.1 u v
    rw [h1, h2]
  · rw [withinGroupCovOp_def]
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, add_apply, smul_apply,
      inner_add_right, inner_smul_right]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (hX.2 h)) (mul_nonneg hp0 (hY.2 h))

/-- Trace-class summability and explicit trace bound for `withinGroupCovOp H p P_X P_Y`
(`0 ≤ p ≤ 1`) under diagonal integrability `Integrable (fun z ↦ scalarKernel H z z) P_X` and
`Integrable (fun z ↦ scalarKernel H z z) P_Y` (Section 2.1, line 230). -/
theorem summable_and_tsum_opEigenvalue_withinGroupCovOp_le [MeasurableSpace Z] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P_X P_Y : Measure Z)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    (hdiagX : Integrable (fun z ↦ scalarKernel H z z) P_X)
    (hdiagY : Integrable (fun z ↦ scalarKernel H z z) P_Y)
    (hφ : StronglyMeasurable (featureMap H)) :
    Summable (opEigenvalue (withinGroupCovOp H p P_X P_Y)) ∧
      ∑' t : ℕ, opEigenvalue (withinGroupCovOp H p P_X P_Y) t ≤
        (1 - p) * ((∫ z, scalarKernel H z z ∂P_X) - ‖meanEmbedding H P_X‖ ^ 2) +
          p * ((∫ z, scalarKernel H z z ∂P_Y) - ‖meanEmbedding H P_Y‖ ^ 2) := by
  refine summable_and_tsum_opEigenvalue_of_sum_inner_le (withinGroupCovOp H p P_X P_Y)
    (isSymmNonnegHS_withinGroupCovOp_of_integrable_diag H hp0 hp1 P_X P_Y hdiagX hdiagY hφ)
    fun s b u ↦ ?_
  have hterm : ∀ x : s,
      ⟪b x, (withinGroupCovOp H p P_X P_Y).toContinuousLinearMap (b x)⟫_ℝ =
        (1 - p) * ⟪b x, (covOp H P_X).toContinuousLinearMap (b x)⟫_ℝ +
          p * ⟪b x, (covOp H P_Y).toContinuousLinearMap (b x)⟫_ℝ := fun x ↦ by
    rw [withinGroupCovOp_def]
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, add_apply, smul_apply,
      inner_add_right, inner_smul_right]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (finset_sum_inner_covOp_le H P_X hdiagX hφ s b u)
      (sub_nonneg.mpr hp1))
    (mul_le_mul_of_nonneg_left (finset_sum_inner_covOp_le H P_Y hdiagY hφ s b u) hp0)

/-- Under `IsBoundedKernel H Mk`, the trace `∑' t, opEigenvalue (covOp H P) t` is bounded above by
`M_k` (Section 2.1, line 230). -/
theorem tsum_opEigenvalue_covOp_le [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) :
    ∑' t : ℕ, opEigenvalue (covOp H P) t ≤ Mk := by
  obtain ⟨_, hMk_diag⟩ := (isBoundedKernel_iff H).mp hMk
  have hdiag : Integrable (fun z ↦ scalarKernel H z z) P := by
    have heq : (fun z ↦ scalarKernel H z z) = fun z ↦ ‖featureMap H z‖ ^ 2 :=
      funext fun z ↦ (norm_featureMap_sq H z).symm
    rw [heq]
    exact Integrable.of_bound (hφ.norm.pow 2).aestronglyMeasurable Mk
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_featureMap_sq]; exact hMk_diag z)
  have hle := (summable_and_tsum_opEigenvalue_covOp_le H P hdiag hφ).2
  have hint_le : ∫ z, scalarKernel H z z ∂P ≤ Mk := by
    refine (integral_mono hdiag (integrable_const Mk) fun z ↦ hMk_diag z).trans ?_
    simp
  linarith [sq_nonneg ‖meanEmbedding H P‖]

end PopulationCovariance

/-! ### 3. Spectrally Truncated Operators, `st-nMMD`, and Data-Driven Quantile Test -/

section TruncatedMMD

/-- Spectrally truncated operator `C_T = ∑_{t < T} λ_t (f_t ⊗ f_t)` (Section 2.2, line 253). -/
noncomputable def truncatedSpectralOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (C : TauCeti.HilbertSchmidtOp ℝ H H) (T : ℕ) :
    TauCeti.HilbertSchmidtOp ℝ H H :=
  ∑ t ∈ Finset.range T, opEigenvalue C t • outerSq (opEigenvec C t)

/-- Definitional unfolding of `truncatedSpectralOp`. -/
theorem truncatedSpectralOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (C : TauCeti.HilbertSchmidtOp ℝ H H) (T : ℕ) :
    truncatedSpectralOp C T =
      ∑ t ∈ Finset.range T, opEigenvalue C t • outerSq (opEigenvec C t) := by rfl

/-- Spectrally truncated functional power `C_T^r = ∑_{t < T} λ_t^r (f_t ⊗ f_t)` (in particular
`C_T^{-1/2}` for `r = -1 / 2`, Section 2.2, line 255). -/
noncomputable def truncatedSpectralPower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (r : ℝ) (C : TauCeti.HilbertSchmidtOp ℝ H H) (T : ℕ) :
    TauCeti.HilbertSchmidtOp ℝ H H :=
  ∑ t ∈ Finset.range T, (opEigenvalue C t ^ r) • outerSq (opEigenvec C t)

/-- Definitional unfolding of `truncatedSpectralPower`. -/
theorem truncatedSpectralPower_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (r : ℝ) (C : TauCeti.HilbertSchmidtOp ℝ H H) (T : ℕ) :
    truncatedSpectralPower r C T =
      ∑ t ∈ Finset.range T, (opEigenvalue C t ^ r) • outerSq (opEigenvec C t) := by rfl

/-- When all eigenvalues of `C` vanish for `t ≥ N` (in particular, `N = n_X + n_Y` for the
empirical within-group covariance operator `Σ̂`, Section 2.2 line 255), the infinite spectral
power series `∑_{t=0}^∞ λ_t^r (f_t ⊗ f_t)` (with `0^r • 0 = 0`) converges to
`truncatedSpectralPower r C N` and stabilizes for all `T ≥ N`. -/
theorem hasSum_truncatedSpectralPower_of_opEigenvalue_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (r : ℝ) {C : TauCeti.HilbertSchmidtOp ℝ H H}
    {N : ℕ} (hzero : ∀ t, N ≤ t → opEigenvalue C t = 0) :
    HasSum (fun t : ℕ ↦ (opEigenvalue C t ^ r) • outerSq (opEigenvec C t))
        (truncatedSpectralPower r C N) ∧
      ∀ T, N ≤ T → truncatedSpectralPower r C T = truncatedSpectralPower r C N := by
  have hterm0 : ∀ t ∉ Finset.range N,
      (opEigenvalue C t ^ r) • outerSq (opEigenvec C t) = 0 := by
    intro t ht
    rw [Finset.mem_range, not_lt] at ht
    rw [opEigenvec_eq_zero_of_opEigenvalue_eq_zero (hzero t ht), outerSq_zero, smul_zero]
  refine ⟨?_, fun T hT ↦ ?_⟩
  · rw [truncatedSpectralPower_def]
    exact hasSum_sum_of_ne_finset_zero hterm0
  · rw [truncatedSpectralPower_def, truncatedSpectralPower_def]
    exact (Finset.sum_subset (Finset.range_mono hT) fun t _ ht ↦ hterm0 t ht).symm

private lemma norm_sum_sq_of_pairwise_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ℕ) (g : ℕ → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪g i, g j⟫_ℝ = 0) :
    ‖∑ i ∈ s, g i‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have horth_a : ⟪g a, ∑ i ∈ s, g i⟫_ℝ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s) i
          (Finset.mem_insert_of_mem hi) ?_
        rintro rfl
        exact ha hi
      have horth_a' : ⟪∑ i ∈ s, g i, g a⟫_ℝ = 0 := by
        rw [real_inner_comm, horth_a]
      have hpyth : ‖g a + ∑ i ∈ s, g i‖ ^ 2 = ‖g a‖ ^ 2 + ‖∑ i ∈ s, g i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          horth_a, horth_a', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      rw [hpyth, ih (fun i hi j hj hij ↦
        horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- Spectral Pythagoras identity `‖C_T^{-1/2} v‖^2 = ∑_{t < T} ⟪f_t, v⟫_ℝ^2 / λ_t` for any
symmetric positive semidefinite Hilbert–Schmidt operator `C`. -/
theorem norm_truncatedSpectralPower_neg_half_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : TauCeti.HilbertSchmidtOp ℝ H H}
    (hC : IsSymmNonnegHS C) (T : ℕ) (v : H) :
    ‖(truncatedSpectralPower (-(1 / 2 : ℝ)) C T).toContinuousLinearMap v‖ ^ 2 =
      ∑ t ∈ Finset.range T, ⟪opEigenvec C t, v⟫_ℝ ^ 2 / opEigenvalue C t := by
  have happly : (truncatedSpectralPower (-(1 / 2 : ℝ)) C T).toContinuousLinearMap v =
      ∑ t ∈ Finset.range T,
        (opEigenvalue C t ^ (-(1 / 2 : ℝ)) * ⟪opEigenvec C t, v⟫_ℝ) • opEigenvec C t := by
    rw [truncatedSpectralPower_def, toContinuousLinearMap_sum, sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
      toContinuousLinearMap_outerSq_apply, smul_smul]
  rw [happly, norm_sum_sq_of_pairwise_orthogonal]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases eq_or_lt_of_le (opEigenvalue_nonneg C t) with ht0 | htpos
    · rw [← ht0, opEigenvec_eq_zero_of_opEigenvalue_eq_zero ht0.symm]
      simp
    · rw [norm_smul, (opEigenvec_spec hC htpos).1, mul_one, Real.norm_eq_abs, sq_abs, mul_pow,
        ← Real.rpow_natCast (opEigenvalue C t ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul htpos.le]
      norm_num
      rw [Real.rpow_neg_one, div_eq_inv_mul]
  · intro i _ j _ hij
    rw [inner_smul_left, inner_smul_right, inner_opEigenvec_eq_zero C hij]
    simp

variable {Z : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Z ℝ]

/-- Spectrally truncated normalized MMD statistic
`D̂_T^2 = ((n_X * n_Y) / (n_X + n_Y)) * ‖Σ̂_T^{-1/2} (μ̂_X - μ̂_Y)‖_H^2`
(`\label{Hotelling_test_stat}`, Section 2.2, line 257). -/
noncomputable def stNormalizedMMD {n_X n_Y : ℕ} (T : ℕ) (X : Fin n_X → Z) (Y : Fin n_Y → Z) :
    ℝ :=
  (((n_X : ℝ) * (n_Y : ℝ)) / ((n_X : ℝ) + (n_Y : ℝ))) *
    ‖(truncatedSpectralPower (-(1 / 2 : ℝ)) (empiricalWithinGroupCovOp H X Y) T
        ).toContinuousLinearMap (empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y)‖ ^ 2

/-- Definitional unfolding of `stNormalizedMMD`. -/
theorem stNormalizedMMD_def {n_X n_Y : ℕ} (T : ℕ) (X : Fin n_X → Z) (Y : Fin n_Y → Z) :
    stNormalizedMMD H T X Y =
      (((n_X : ℝ) * (n_Y : ℝ)) / ((n_X : ℝ) + (n_Y : ℝ))) *
        ‖(truncatedSpectralPower (-(1 / 2 : ℝ)) (empiricalWithinGroupCovOp H X Y) T
            ).toContinuousLinearMap
          (empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y)‖ ^ 2 := by rfl

/-- Direction-wise spectral decomposition of `stNormalizedMMD` (`\label{Hotelling_test_stat}`,
lines 257–258):
`D̂_T^2 = ((n_X * n_Y) / (n_X + n_Y)) * ∑_{t < T} ⟪f̂_t, μ̂_X - μ̂_Y⟫_H^2 / λ̂_t`. -/
theorem stNormalizedMMD_eq_sum_div {n_X n_Y : ℕ} (T : ℕ) (X : Fin n_X → Z) (Y : Fin n_Y → Z) :
    stNormalizedMMD H T X Y =
      (((n_X : ℝ) * (n_Y : ℝ)) / ((n_X : ℝ) + (n_Y : ℝ))) *
        ∑ t ∈ Finset.range T,
          ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
            empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
            opEigenvalue (empiricalWithinGroupCovOp H X Y) t := by
  rw [stNormalizedMMD_def,
    norm_truncatedSpectralPower_neg_half_sq (isSymmNonnegHS_empiricalWithinGroupCovOp H X Y)]

/-- Balanced-sample identity (`n_X = n_Y = n > 0`, `A₁`, Section 3.1 line 296 & line 353):
`D̂_T^2 = (n / 2) * ∑_{t < T} ⟪f̂_t, μ̂_X - μ̂_Y⟫_H^2 / λ̂_t`. -/
theorem stNormalizedMMD_balanced {n : ℕ} (hn : 0 < n) (T : ℕ) (X Y : Fin n → Z) :
    stNormalizedMMD H T X Y =
      ((n : ℝ) / 2) *
        ∑ t ∈ Finset.range T,
          ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
            empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
            opEigenvalue (empiricalWithinGroupCovOp H X Y) t := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [stNormalizedMMD_eq_sum_div]
  congr 1
  rw [← two_mul]
  field_simp [hn']

/-- Nonnegativity of `stNormalizedMMD`. -/
theorem stNormalizedMMD_nonneg {n_X n_Y : ℕ} (T : ℕ) (X : Fin n_X → Z) (Y : Fin n_Y → Z) :
    0 ≤ stNormalizedMMD H T X Y := by
  rw [stNormalizedMMD_def]
  positivity

/-- Estimated plug-in quantile `Q̂_{1-α}(T)` (`\label{eq:quantile-estimated}`, line 468), obtained
by substituting empirical eigenvalues `λ̂_t` and empirical spectral half-gaps `Δ̂_t` into
`averagedQuantile`. -/
noncomputable def empiricalQuantile {n : ℕ} (T : ℕ) (α : ℝ) (ρ : ℕ → ℝ) (X Y : Fin n → Z) : ℝ :=
  averagedQuantile n T α ρ
    (opEigenvalue (empiricalWithinGroupCovOp H X Y))
    (spectralHalfGap (empiricalWithinGroupCovOp H X Y))

/-- Definitional unfolding of `empiricalQuantile`. -/
theorem empiricalQuantile_def {n : ℕ} (T : ℕ) (α : ℝ) (ρ : ℕ → ℝ) (X Y : Fin n → Z) :
    empiricalQuantile H T α ρ X Y =
      averagedQuantile n T α ρ
        (opEigenvalue (empiricalWithinGroupCovOp H X Y))
        (spectralHalfGap (empiricalWithinGroupCovOp H X Y)) := by rfl

/-- Fully data-driven calibrated rejection rule of Section 4.2 (lines 477–500): selects `T̂` via
`selectedTruncation`, sets `ρ_t = calibratedRho η n T̂ λ̂ Δ̂`, retains `H₀` when `T̂ = 0`, and
otherwise rejects `H₀` iff `Q̂_{1-α}(T̂) < D̂_{T̂}^2`. -/
def dataDrivenRejects {n : ℕ} (α η : ℝ) (X Y : Fin n → Z) : Prop :=
  let C := empiricalWithinGroupCovOp H X Y
  let T := selectedTruncation n (opEigenvalue C) (spectralHalfGap C)
  0 < T ∧
    empiricalQuantile H T α
      (fun _ ↦ calibratedRho η n T (opEigenvalue C) (spectralHalfGap C)) X Y <
      stNormalizedMMD H T X Y

/-- Definitional characterization of `dataDrivenRejects`. -/
theorem dataDrivenRejects_iff {n : ℕ} (α η : ℝ) (X Y : Fin n → Z) :
    dataDrivenRejects H α η X Y ↔
      let C := empiricalWithinGroupCovOp H X Y
      let T := selectedTruncation n (opEigenvalue C) (spectralHalfGap C)
      0 < T ∧
        empiricalQuantile H T α
          (fun _ ↦ calibratedRho η n T (opEigenvalue C) (spectralHalfGap C)) X Y <
          stNormalizedMMD H T X Y := by rfl

end TruncatedMMD

end Papers.arxiv_2604_07153
