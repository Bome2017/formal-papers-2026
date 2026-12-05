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

public import Papers.arxiv_2604_07153.PreliminaryConcentration
public import Papers.arxiv_2604_07153.CalibratedQuantiles
public import Papers.arxiv_2604_07153.NonVacuityWitness
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

/-!
# Spectral Convergence and Non-Asymptotic Exponential Bounds for the `st-nMMD`

Formalizes under standard Lean axioms:

1. **Section 2 spectral decomposition and finite-rank vanishing**:
   * `opEigenvalue_empiricalWithinGroupCovOp_eq_zero_of_le`: `λ̂_t = 0` for `t ≥ n_X + n_Y`
     (line 254).
   * `hasSum_opEigenvalue_outerSq_of_isSymmNonnegHS` and `tendsto_truncatedSpectralOp`:
     `∑_{t = 0}^{∞} λ_t (f_t ⊗ f_t) = C` in Hilbert–Schmidt norm (lines 231, 252).
2. **Main non-asymptotic concentration results (Section 3)**:
   * `the_theorem` (`\label{the_theorem}`, lines 298–328): under `(A₁)–(A₃)`, `(SP1)`, and `(SP2)`,
     `ℙ(D̂_T^2 > 𝒬(n, δ, M_k, λ_{1:T}, Δ_{1:T})) ≤ 9 T exp (-δ)`.
   * `bound_simple` (`\label{bound_simple}`, lines 330–346): under additional `(SP3)`,
     `ℙ(D̂_T^2 > 𝒬_s(n, δ, M_k, λ_{1:T}, Δ_{1:T})) ≤ 9 T exp (-δ)`.
   * `typeI_error_nonAsymptoticQuantile` and `typeI_error_simplifiedQuantile`
     (`\label{les_deux_tests}`, lines 376–383): calibrated level-`α` tests at `δ = log (9 T / α)`.
   * `the_theorem_kernelDiagSup` and `bound_simple_kernelDiagSup`: exact `M_k = kernelDiagSup H`
     formulations.
   * `the_theorem_of_continuous_scalarKernel` and `bound_simple_of_continuous_scalarKernel`:
     continuous-kernel corollaries on separable topological spaces deriving strong measurability
     of `featureMap H`.
   * `the_theorem_of_iIndepFun` and `bound_simple_of_iIndepFun`: ambient probability-space
     `(Ω, μ)` law-transport versions for jointly independent samples.
3. **Joint non-vacuity witness bounds**: `witness_the_theorem_bound` and `witness_bound_simple`.

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), Sections
  2.1–2.2 (lines 231, 252–255), Section 3.1,
  Section 3.3, and Appendix B.1–B.2.
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open TauCeti.OperatorGauge (Carrier)
open scoped RealInnerProductSpace BigOperators Cardinal

/-! ### 1. Finite-Rank Empirical Vanishing and Spectral Decomposition Convergence -/

section SpectralDecomposition

/-- The empirical within-group covariance operator `Σ̂` has rank at most `n_X + n_Y`, so its
singular-value eigenvalues vanish for all `t ≥ n_X + n_Y` (Section 2.2, line 254). -/
theorem opEigenvalue_empiricalWithinGroupCovOp_eq_zero_of_le {Z : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    {n_X n_Y : ℕ} (X : Fin n_X → Z) (Y : Fin n_Y → Z) {t : ℕ} (ht : n_X + n_Y ≤ t) :
    opEigenvalue (empiricalWithinGroupCovOp H X Y) t = 0 := by
  let C := empiricalWithinGroupCovOp H X Y
  let w : Fin n_X ⊕ Fin n_Y → H := Sum.elim
    (fun i ↦ featureMap H (X i) - empiricalMeanEmbedding H X)
    (fun j ↦ featureMap H (Y j) - empiricalMeanEmbedding H Y)
  have hrange : LinearMap.range (C.toContinuousLinearMap : H →ₗ[ℝ] H) ≤
      Submodule.span ℝ (Set.range w) := by
    rintro _ ⟨h, rfl⟩
    change C.toContinuousLinearMap h ∈ Submodule.span ℝ (Set.range w)
    dsimp only [C]
    rw [empiricalWithinGroupCovOp_def, Carrier.toContinuousLinearMap_add,
      Carrier.toContinuousLinearMap_smul, Carrier.toContinuousLinearMap_smul,
      add_apply, smul_apply, smul_apply]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [empiricalCovOp_def, Carrier.toContinuousLinearMap_smul, toContinuousLinearMap_sum,
        smul_apply, sum_apply]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
      rw [toContinuousLinearMap_outerSq_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩)
    · rw [empiricalCovOp_def, Carrier.toContinuousLinearMap_smul, toContinuousLinearMap_sum,
        smul_apply, sum_apply]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
      rw [toContinuousLinearMap_outerSq_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr j, rfl⟩)
  have hrank : C.toContinuousLinearMap.rank ≤ t := by
    have h1 : C.toContinuousLinearMap.rank ≤ Module.rank ℝ (Submodule.span ℝ (Set.range w)) :=
      Submodule.rank_mono hrange
    have h2 : Module.rank ℝ (Submodule.span ℝ (Set.range w)) ≤ #↑(Set.range w) :=
      rank_span_le (Set.range w)
    have h3 : #↑(Set.range w) ≤ ((n_X + n_Y : ℕ) : Cardinal) := by
      simpa using Cardinal.mk_range_le_lift (f := w)
    exact (h1.trans (h2.trans h3)).trans (Nat.cast_le.mpr ht)
  rw [opEigenvalue_def, ContinuousLinearMap.singularValue_eq_zero_of_rank_le hrank,
    NNReal.coe_zero]

private lemma opEigenvec_covers_pos_eigenbasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : TauCeti.HilbertSchmidtOp ℝ H H}
    (hC : IsSymmNonnegHS C) {s : Set H} (b : HilbertBasis s ℝ H) {ν : s → ℝ}
    (hCb : ∀ x : s, C.toContinuousLinearMap (b x) = ν x • b x)
    (hex : ∀ t : ℕ, 0 < opEigenvalue C t → ∃ x : s, b x = opEigenvec C t ∧
      ν x = opEigenvalue C t ∧ ∀ y : s, y ≠ x → 2 * spectralHalfGap C t ≤ |ν y - opEigenvalue C t|)
    {x₀ : s} (hx₀ : 0 < ν x₀) :
    ∃ t : ℕ, 0 < opEigenvalue C t ∧ b x₀ = opEigenvec C t := by
  classical
  by_contra hnone
  push Not at hnone
  have h_ex : ∃ t : ℕ, opEigenvalue C t < ν x₀ :=
    ((tendsto_opEigenvalue_atTop C).eventually (Iio_mem_nhds hx₀)).exists
  let T₀ : ℕ := Nat.find h_ex
  have hT₀_lt : opEigenvalue C T₀ < ν x₀ := Nat.find_spec h_ex
  have hprev : ∀ t < T₀, ν x₀ ≤ opEigenvalue C t := fun t ht ↦
    le_of_not_gt (Nat.find_min h_ex ht)
  have hpick : ∀ t < T₀, ∃ x : s, b x = opEigenvec C t ∧ ν x = opEigenvalue C t := fun t ht ↦ by
    obtain ⟨x, hbx, hνx, -⟩ := hex t (lt_of_lt_of_le hx₀ (hprev t ht))
    exact ⟨x, hbx, hνx⟩
  let fidx : Fin T₀ → s := fun i ↦ Classical.choose (hpick i.1 i.2)
  have hfidx_vec : ∀ i : Fin T₀, b (fidx i) = opEigenvec C i.1 := fun i ↦
    (Classical.choose_spec (hpick i.1 i.2)).1
  have hfidx_val : ∀ i : Fin T₀, ν (fidx i) = opEigenvalue C i.1 := fun i ↦
    (Classical.choose_spec (hpick i.1 i.2)).2
  have hfidx_inj : Function.Injective fidx := by
    intro i j hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
    have h0 : ⟪opEigenvec C i.1, opEigenvec C j.1⟫_ℝ = 0 := inner_opEigenvec_eq_zero C hne'
    have h1 : ⟪b (fidx i), b (fidx j)⟫_ℝ = 1 := by
      rw [hij, real_inner_self_eq_norm_sq, b.orthonormal.1 (fidx j), one_pow]
    rw [hfidx_vec i, hfidx_vec j] at h1
    linarith
  have hx₀_not_mem : x₀ ∉ Finset.univ.image fidx := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩
    have hpos_i : 0 < opEigenvalue C i.1 := lt_of_lt_of_le hx₀ (hprev i.1 i.2)
    have hbeq : b x₀ = opEigenvec C i.1 := by rw [← hi, hfidx_vec i]
    exact hnone i.1 hpos_i hbeq
  let S : Finset s := insert x₀ (Finset.univ.image fidx)
  have hScard : T₀ < S.card := by
    rw [Finset.card_insert_of_notMem hx₀_not_mem, Finset.card_image_of_injective _ hfidx_inj,
      Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_self T₀
  have hpair : Pairwise fun y₁ y₂ : s ↦
      ⟪C.toContinuousLinearMap (b y₁), C.toContinuousLinearMap (b y₂)⟫_ℝ = 0 := by
    intro y₁ y₂ hy
    rw [hCb y₁, hCb y₂, inner_smul_left, inner_smul_right, b.orthonormal.2 hy]
    simp
  have hle_sing :=
    b.le_singularValue_of_pairwise_inner_eq_zero hpair hScard (c := ν x₀) fun y hy ↦ by
      have hν_nonneg : 0 ≤ ν y := by
        have hpos := (isSymmNonnegHS_iff.mp hC).2 (b y)
        rw [hCb y, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 y, one_pow,
          mul_one] at hpos
        exact hpos
      rw [hCb y, norm_smul, b.orthonormal.1 y, mul_one, Real.norm_of_nonneg hν_nonneg]
      rcases Finset.mem_insert.mp hy with rfl | hyimg
      · exact le_rfl
      · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hyimg
        obtain ⟨i, rfl⟩ := hyimg
        rw [hfidx_val i]
        exact hprev i.1 i.2
  rw [← opEigenvalue_def C T₀] at hle_sing
  linarith

/-- Full Hilbert–Schmidt spectral series representation
`C = ∑_{t = 0}^{∞} λ_t (f_t ⊗ f_t)` for every symmetric positive semidefinite
Hilbert–Schmidt operator `C` (Sections 2.1–2.2, lines 231, 252). -/
theorem hasSum_opEigenvalue_outerSq_of_isSymmNonnegHS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : TauCeti.HilbertSchmidtOp ℝ H H}
    (hC : IsSymmNonnegHS C) :
    HasSum (fun t : ℕ ↦ opEigenvalue C t • outerSq (opEigenvec C t)) C := by
  classical
  obtain ⟨s, b, ν, hν_nn, hCb, hex⟩ := exists_eigenbasis_of_isSymmNonnegHS hC
  let term : ℕ → TauCeti.HilbertSchmidtOp ℝ H H :=
    fun t ↦ opEigenvalue C t • outerSq (opEigenvec C t)
  have hinner_C : ∀ t : ℕ, ⟪C, term t⟫_ℝ = opEigenvalue C t ^ 2 := fun t ↦ by
    rcases eq_or_lt_of_le (opEigenvalue_nonneg C t) with ht0 | htpos
    · simp [term, ← ht0]
    · obtain ⟨x, hbx, hνx, -⟩ := hex t htpos
      dsimp only [term]
      rw [inner_smul_right, TauCeti.HilbertSchmidtOp.inner_eq_tsum _ _ b]
      have hpt : ∀ y : s, ⟪C.toContinuousLinearMap (b y),
            (outerSq (opEigenvec C t)).toContinuousLinearMap (b y)⟫_ℝ =
          if y = x then opEigenvalue C t else 0 := fun y ↦ by
        rw [toContinuousLinearMap_outerSq_apply, ← hbx, hCb y]
        by_cases hyx : y = x
        · subst hyx
          simp [inner_smul_left, b.orthonormal.1 y, hνx]
        · simp [hyx, b.orthonormal.2 (Ne.symm hyx)]
      simp_rw [hpt, tsum_ite_eq, sq]
  have hinner_term : ∀ i j : ℕ, ⟪term i, term j⟫_ℝ =
      if i = j then opEigenvalue C i ^ 2 else 0 := fun i j ↦ by
    dsimp only [term]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_outerSq]
    by_cases hij : i = j
    · subst hij
      rcases eq_or_lt_of_le (opEigenvalue_nonneg C i) with hi0 | hipos
      · simp [← hi0]
      · simp [(opEigenvec_spec hC hipos).1, sq]
    · simp [hij, inner_opEigenvec_eq_zero C hij]
  have hnorm_C_sq : ‖C‖ ^ 2 = ∑' x : s, ν x ^ 2 := by
    rw [TauCeti.HilbertSchmidtOp.sq_norm_eq_tsum C b]
    refine tsum_congr fun x ↦ ?_
    rw [hCb x, norm_smul, b.orthonormal.1 x, mul_one, Real.norm_of_nonneg (hν_nn x)]
  have hsum_ν : Summable (fun x : s ↦ ν x ^ 2) := by
    refine (C.summable_norm_sq_apply b).congr fun x ↦ ?_
    rw [hCb x, norm_smul, b.orthonormal.1 x, mul_one, Real.norm_of_nonneg (hν_nn x)]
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
    obtain ⟨t, ht_pos, hbt⟩ := opEigenvec_covers_pos_eigenbasis hC b hCb hex x.2
    refine ⟨⟨t, ht_pos⟩, Subtype.ext ?_⟩
    by_contra hne
    have h0 : ⟪b (toFun ⟨t, ht_pos⟩).1, b x.1⟫_ℝ = 0 := b.orthonormal.2 hne
    rw [htoFun_vec ⟨t, ht_pos⟩, hbt, real_inner_self_eq_norm_sq,
      (opEigenvec_spec hC ht_pos).1, one_pow] at h0
    norm_num at h0
  let e : posN ≃ posS := Equiv.ofBijective toFun ⟨htoFun_inj, htoFun_surj⟩
  have hsum_posS : Summable (fun x : posS ↦ ν x.1 ^ 2) := hsum_ν.subtype (fun x ↦ 0 < ν x)
  have hsum_posN : Summable (fun t : posN ↦ opEigenvalue C t.1 ^ 2) :=
    (e.summable_iff.mpr hsum_posS).congr fun t ↦ by
      change ν (toFun t).1 ^ 2 = opEigenvalue C t.1 ^ 2
      rw [htoFun_val t]
  have htsum_eq : ∑' t : ℕ, opEigenvalue C t ^ 2 = ‖C‖ ^ 2 := by
    have hN_sub : ∑' t : ℕ, opEigenvalue C t ^ 2 = ∑' t : posN, opEigenvalue C t.1 ^ 2 := by
      refine (tsum_subtype_eq_of_support_subset (s := posN_set) ?_).symm
      intro t ht
      rw [Function.mem_support, ne_eq, sq_eq_zero_iff] at ht
      exact lt_of_le_of_ne (opEigenvalue_nonneg C t) (Ne.symm ht)
    have hS_sub : ∑' x : s, ν x ^ 2 = ∑' x : posS, ν x.1 ^ 2 := by
      refine (tsum_subtype_eq_of_support_subset (s := posS_set) ?_).symm
      intro x hx
      rw [Function.mem_support, ne_eq, sq_eq_zero_iff] at hx
      exact lt_of_le_of_ne (hν_nn x) (Ne.symm hx)
    have heq_pos : ∑' t : posN, opEigenvalue C t.1 ^ 2 = ∑' x : posS, ν x.1 ^ 2 := by
      rw [← Equiv.tsum_eq e (fun x : posS ↦ ν x.1 ^ 2)]
      refine tsum_congr fun t ↦ ?_
      change opEigenvalue C t.1 ^ 2 = ν (toFun t).1 ^ 2
      rw [htoFun_val t]
    rw [hN_sub, heq_pos, ← hS_sub, hnorm_C_sq]
  have hsum_nat : Summable (fun t : ℕ ↦ opEigenvalue C t ^ 2) := by
    rw [← (Subtype.coe_injective (p := fun t : ℕ ↦ 0 < opEigenvalue C t)).summable_iff
      (f := fun t ↦ opEigenvalue C t ^ 2)]
    · exact hsum_posN
    · intro t ht
      have hnot : ¬ (0 < opEigenvalue C t) := fun h ↦ ht ⟨⟨t, h⟩, rfl⟩
      have h0 : opEigenvalue C t = 0 := le_antisymm (not_lt.mp hnot) (opEigenvalue_nonneg C t)
      simp [h0]
  have hhasSum_sq : HasSum (fun t : ℕ ↦ opEigenvalue C t ^ 2) (‖C‖ ^ 2) :=
    htsum_eq ▸ hsum_nat.hasSum
  have hdiff_sq : ∀ u : Finset ℕ,
      ‖(∑ t ∈ u, term t) - C‖ ^ 2 = ‖C‖ ^ 2 - ∑ t ∈ u, opEigenvalue C t ^ 2 := fun u ↦ by
    rw [norm_sub_sq_real, sum_inner, ← real_inner_self_eq_norm_sq, sum_inner]
    have hsum1 : ∑ i ∈ u, ⟪term i, C⟫_ℝ = ∑ i ∈ u, opEigenvalue C i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, hinner_C i]
    have hsum2 : ∑ i ∈ u, ⟪term i, ∑ j ∈ u, term j⟫_ℝ = ∑ i ∈ u, opEigenvalue C i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum]
      simp [hinner_term i, Finset.sum_ite_eq, hi]
    rw [hsum1, hsum2]
    ring
  rw [HasSum]
  have htend_diff_sq : Tendsto (fun u : Finset ℕ ↦ ‖(∑ t ∈ u, term t) - C‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    have hsub : Tendsto (fun u : Finset ℕ ↦ ‖C‖ ^ 2 - ∑ t ∈ u, opEigenvalue C t ^ 2)
        atTop (𝓝 (‖C‖ ^ 2 - ‖C‖ ^ 2)) := tendsto_const_nhds.sub hhasSum_sq
    rw [sub_self] at hsub
    exact hsub.congr fun u ↦ (hdiff_sq u).symm
  have htend_norm : Tendsto (fun u : Finset ℕ ↦ ‖(∑ t ∈ u, term t) - C‖)
      atTop (𝓝 (0 : ℝ)) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_diff_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun u ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm

/-- Partial-sum convergence of `truncatedSpectralOp C T` to `C` in Hilbert–Schmidt norm
(Sections 2.1–2.2, lines 231–233, 252). -/
theorem tendsto_truncatedSpectralOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : TauCeti.HilbertSchmidtOp ℝ H H} (hC : IsSymmNonnegHS C) :
    Tendsto (truncatedSpectralOp C) atTop (𝓝 C) := by
  have htr : truncatedSpectralOp C =
      fun N : ℕ ↦ ∑ i ∈ Finset.range N, opEigenvalue C i • outerSq (opEigenvec C i) :=
    funext (truncatedSpectralOp_def C)
  rw [htr]
  exact (hasSum_opEigenvalue_outerSq_of_isSymmNonnegHS hC).tendsto_sum_nat

end SpectralDecomposition

/-! ### 2. Main Non-Asymptotic Concentration Bound -/

section MainTheoremAndCorollary

private lemma measureReal_biUnion_range_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℕ) (S : ℕ → Set Ω) :
    μ.real (⋃ t ∈ Finset.range T, S t) ≤ ∑ t ∈ Finset.range T, μ.real (S t) := by
  induction T with
  | zero => simp
  | succ k ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert,
        Finset.sum_insert Finset.notMem_range_self]
      refine (measureReal_union_le (S k) (⋃ t ∈ Finset.range k, S t)).trans ?_
      linarith

/-- **Main concentration theorem** (Theorem `\label{the_theorem}`, lines 298–328):
under balanced sample sizes (`A₁`), bounded kernel (`A₂`), spectral gap condition `(SP1)`, and
eigenvalue condition `(SP2)` (strictly generalizing `(A₃)` since `(SP1)` already implies `0 < Δ_t`
and simplicity of the first `T` eigenvalues without constraining tail indices `t ≥ T`), for
every `δ > 0`, `ℙ(D̂_T^2 > 𝒬(n, δ, M_k, λ_{1:T}, Δ_{1:T})) ≤ 9 T e^{-δ}`. -/
theorem the_theorem {Z : Type*} (H : Type*) [MeasurableSpace Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] (P : Measure Z)
    [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {δ : ℝ} (hδ : 0 < δ)
    (hsp1 : SpectralGapCondition n T Mk δ (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T Mk δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P))) :
    (twoSampleMeasure P P n n).real
        {p | nonAsymptoticQuantile n T δ Mk (opEigenvalue (covOp H P))
            (spectralHalfGap (covOp H P)) <
          stNormalizedMMD H T p.1 p.2} ≤
      9 * (T : ℝ) * Real.exp (-δ) := by
  let SigmaOp : TauCeti.HilbertSchmidtOp ℝ H H := covOp H P
  let lam : ℕ → ℝ := opEigenvalue SigmaOp
  let Δ : ℕ → ℝ := spectralHalfGap SigmaOp
  let f : ℕ → H := opEigenvec SigmaOp
  let x : ℝ := nonAsymptoticQuantile n T δ Mk lam Δ
  have hMk_nn : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hΔ_le_half_Mk : Δ 0 ≤ Mk / 2 :=
    (spectralHalfGap_le_opEigenvalue_div_two SigmaOp 0).trans
      (div_le_div_of_nonneg_right (opEigenvalue_covOp_le H P hMk hφ 0) zero_le_two)
  have hMk_pos : 0 < Mk := by
    rcases eq_or_lt_of_le hMk_nn with h0 | hpos
    · have hgap0 := (spectralGapCondition_iff.mp hsp1) 0 hT
      rw [← h0] at hgap0 hΔ_le_half_Mk
      simp only [mul_zero, zero_div, zero_mul] at hgap0
      linarith
    · exact hpos
  have hn2 : 2 ≤ n :=
    n_ge_two_of_spectralGapCondition hMk_pos hδ hn hΔ_le_half_Mk
      ((spectralGapCondition_iff.mp hsp1) 0 hT)
  have hΔ_pos : ∀ t < T, 0 < Δ t := fun t ht ↦
    lt_of_le_of_lt (by positivity) ((spectralGapCondition_iff.mp hsp1) t ht)
  have hlam_pos : ∀ t < T, 0 < lam t := fun t ht ↦
    opEigenvalue_pos_of_spectralHalfGap_pos (hΔ_pos t ht)
  have hhp := hp_positivity hn hT hMk_nn hδ hΔ_pos hsp2
  have hx_pos : 0 < x := hhp.2.2.1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let B1 : Set ((Fin n → Z) × (Fin n → Z)) :=
    {p | 2 * (2 * √(Mk / (n : ℝ)) + √(Mk * δ / (n : ℝ))) <
      ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖}
  let B2 : Set ((Fin n → Z) × (Fin n → Z)) :=
    {p | (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) <
      ‖empiricalWithinGroupCovOp H p.1 p.2 - SigmaOp‖}
  let B5 : Set ((Fin n → Z) × (Fin n → Z)) :=
    {p | √(2 * Mk / (n : ℝ)) * (1 + √(2 * δ)) <
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (featureMap H (p.1 i) - featureMap H (p.2 i))‖}
  let B3 : ℕ → Set ((Fin n → Z) × (Fin n → Z)) := fun t ↦
    {p | 8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) <
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ⟪f t, empiricalMeanEmbedding H p.1 - featureMap H (p.1 i)⟫_ℝ *
          ⟪f t, featureMap H (p.2 i) - empiricalMeanEmbedding H p.2⟫_ℝ}
  let B4 : ℕ → Set ((Fin n → Z) × (Fin n → Z)) := fun t ↦
    {p | (n : ℝ)⁻¹ * ∑ i : Fin n,
          ⟪f t, featureMap H (p.1 i) - featureMap H (p.2 i)⟫_ℝ ^ 2 - 2 * lam t <
        -(8 * Mk * √(δ / (n : ℝ)))}
  let F : ℕ → Set ((Fin n → Z) × (Fin n → Z)) := fun t ↦
    {p | 0 < ∑ i : Fin n, (⟪f t, featureMap H (p.1 i)⟫_ℝ - ⟪f t, featureMap H (p.2 i)⟫_ℝ) ^ 2 ∧
      √(2 * δ / (n : ℝ)) <
        |(n : ℝ)⁻¹ * ∑ i : Fin n,
            (⟪f t, featureMap H (p.1 i)⟫_ℝ - ⟪f t, featureMap H (p.2 i)⟫_ℝ)| /
          √((n : ℝ)⁻¹ * ∑ i : Fin n,
            (⟪f t, featureMap H (p.1 i)⟫_ℝ - ⟪f t, featureMap H (p.2 i)⟫_ℝ) ^ 2)}
  let Bad : Set ((Fin n → Z) × (Fin n → Z)) :=
    B1 ∪ B2 ∪ B5 ∪ ⋃ t ∈ Finset.range T, (B3 t ∪ B4 t ∪ F t)
  have hsub : {p : (Fin n → Z) × (Fin n → Z) | x < stNormalizedMMD H T p.1 p.2} ⊆ Bad := by
    intro ⟨X, Y⟩ hmem
    by_contra hnot
    have hnot_B1 : (X, Y) ∉ B1 := fun h ↦ hnot (Or.inl (Or.inl (Or.inl h)))
    have hnot_B2 : (X, Y) ∉ B2 := fun h ↦ hnot (Or.inl (Or.inl (Or.inr h)))
    have hnot_B5 : (X, Y) ∉ B5 := fun h ↦ hnot (Or.inl (Or.inr h))
    have hnot_t : ∀ t < T, (X, Y) ∉ B3 t ∧ (X, Y) ∉ B4 t ∧ (X, Y) ∉ F t := fun t ht ↦ by
      have hu : (X, Y) ∉ B3 t ∪ B4 t ∪ F t := fun h ↦
        hnot (Or.inr (Set.mem_biUnion (Finset.mem_range.mpr ht) h))
      exact ⟨fun h ↦ hu (Or.inl (Or.inl h)), fun h ↦ hu (Or.inl (Or.inr h)),
        fun h ↦ hu (Or.inr h)⟩
    have h1 : ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖ ≤
        2 * (2 * √(Mk / (n : ℝ)) + √(Mk * δ / (n : ℝ))) := not_lt.mp hnot_B1
    have h2 : ‖empiricalWithinGroupCovOp H X Y - SigmaOp‖ ≤
        (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) := not_lt.mp hnot_B2
    have h5 : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (featureMap H (X i) - featureMap H (Y i))‖ ≤
        √(2 * Mk / (n : ℝ)) * (1 + √(2 * δ)) := not_lt.mp hnot_B5
    have hdir : ∃ t < T, x / (T : ℝ) <
        ((n : ℝ) / 2) *
          ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
            empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
          opEigenvalue (empiricalWithinGroupCovOp H X Y) t := by
      by_contra hle_all
      push Not at hle_all
      have hsum_le : ∑ t ∈ Finset.range T,
            ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
              empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
            opEigenvalue (empiricalWithinGroupCovOp H X Y) t ≤
          ∑ _t ∈ Finset.range T, (2 / (n : ℝ)) * (x / (T : ℝ)) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hti := hle_all t (Finset.mem_range.mp ht)
        have hm := mul_le_mul_of_nonneg_left hti (by positivity : 0 ≤ (2 / (n : ℝ)))
        have hrew : (2 / (n : ℝ)) * (((n : ℝ) / 2) *
            ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
              empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
            opEigenvalue (empiricalWithinGroupCovOp H X Y) t) =
            ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
              empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
            opEigenvalue (empiricalWithinGroupCovOp H X Y) t := by
          field_simp [hnR.ne']
        rwa [hrew] at hm
      have hst : stNormalizedMMD H T X Y ≤ x := by
        rw [stNormalizedMMD_balanced H hn T X Y]
        have hconst : ∑ _t ∈ Finset.range T, (2 / (n : ℝ)) * (x / (T : ℝ)) =
            (T : ℝ) * ((2 / (n : ℝ)) * (x / (T : ℝ))) := by
          simp [Finset.sum_const, Finset.card_range]
        calc ((n : ℝ) / 2) * ∑ t ∈ Finset.range T,
              ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
                empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
              opEigenvalue (empiricalWithinGroupCovOp H X Y) t
            ≤ ((n : ℝ) / 2) * ((T : ℝ) * ((2 / (n : ℝ)) * (x / (T : ℝ)))) := by
                rw [← hconst]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = x := by field_simp [hnR.ne', hTR.ne']
      exact absurd hmem (not_lt.mpr hst)
    obtain ⟨t, htT, hdir_t⟩ := hdir
    obtain ⟨h3_not, h4_not, hF_not⟩ := hnot_t t htT
    have h3 : (n : ℝ)⁻¹ * ∑ i : Fin n,
          ⟪f t, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
            ⟪f t, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ ≤
        8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) := not_lt.mp h3_not
    have h4 : 2 * lam t - 8 * Mk * √(δ / (n : ℝ)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪f t, featureMap H (X i) - featureMap H (Y i)⟫_ℝ ^ 2 := by
      have h4_le : -(8 * Mk * √(δ / (n : ℝ))) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪f t, featureMap H (X i) - featureMap H (Y i)⟫_ℝ ^ 2 -
            2 * lam t :=
        not_lt.mp (by simpa [B4] using h4_not)
      linarith
    let SigmaHat := empiricalWithinGroupCovOp H X Y
    let fHat := opEigenvec SigmaHat t
    let lamHat := opEigenvalue SigmaHat t
    let s : ℝ := unitSign ⟪f t, fHat⟫_ℝ
    let u : H := s • f t
    have hgap_t : ‖SigmaHat - SigmaOp‖ < Δ t / 2 := by
      have hsp1_t := (spectralGapCondition_iff.mp hsp1) t htT
      have hrew : (12 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) =
          2 * ((6 * Mk / √(n : ℝ)) * (1 + √(δ / 2))) := by ring
      linarith
    have hlamHat_pos : 0 < lamHat := opEigenvalue_empiricalWithinGroupCovOp_pos H P X Y t hgap_t
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_unitSign,
        (opEigenvec_spec (isSymmNonnegHS_covOp H P hMk hφ) (hlam_pos t htT)).1, mul_one]
    have hu_diff_lt1 : ‖u - fHat‖ < 1 := by
      have hpert := eigenvec_perturbation_withinGroupCovOp H P hMk hφ X Y t hgap_t
      have h2lt : 2 * ‖SigmaHat - SigmaOp‖ / Δ t < 1 := by
        rw [div_lt_one (hΔ_pos t htT)]; linarith
      exact hpert.trans_lt h2lt
    have hu_diff_le : ‖u - fHat‖ ≤ (12 * Mk / (Δ t * √(n : ℝ))) * (1 + √(δ / 2)) := by
      have hpert := eigenvec_perturbation_withinGroupCovOp H P hMk hφ X Y t hgap_t
      have hmul :
          2 * ‖SigmaHat - SigmaOp‖ / Δ t ≤ 2 * ((6 * Mk / √(n : ℝ)) * (1 + √(δ / 2))) / Δ t :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 zero_le_two) (hΔ_pos t htT).le
      exact hpert.trans (hmul.trans_eq (by ring))
    have hquad_le : Mk * ‖u - fHat‖ ^ 2 ≤ (12 * Mk ^ 2 / (Δ t * √(n : ℝ))) * (1 + √(δ / 2)) := by
      have hsq : ‖u - fHat‖ ^ 2 ≤ ‖u - fHat‖ := by
        nlinarith [norm_nonneg (u - fHat), hu_diff_lt1]
      calc Mk * ‖u - fHat‖ ^ 2 ≤ Mk * ‖u - fHat‖ := mul_le_mul_of_nonneg_left hsq hMk_nn
        _ ≤ Mk * ((12 * Mk / (Δ t * √(n : ℝ))) * (1 + √(δ / 2))) :=
            mul_le_mul_of_nonneg_left hu_diff_le hMk_nn
        _ = (12 * Mk ^ 2 / (Δ t * √(n : ℝ))) * (1 + √(δ / 2)) := by ring
    have hmean_sq_le :
        (1 / 2 : ℝ) * ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖ ^ 2 ≤
          (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2 := by
      have hrew_rhs : 2 * (2 * √(Mk / (n : ℝ)) + √(Mk * δ / (n : ℝ))) =
          (2 * √Mk / √(n : ℝ)) * (2 + √δ) := by
        rw [Real.sqrt_div hMk_nn, Real.sqrt_div (by positivity), Real.sqrt_mul hMk_nn]
        ring
      have h1' : ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖ ≤
          (2 * √Mk / √(n : ℝ)) * (2 + √δ) := h1.trans_eq hrew_rhs
      have hsq : ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖ ^ 2 ≤
          ((2 * √Mk / √(n : ℝ)) * (2 + √δ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1' 2
      have hsq_eq : (1 / 2 : ℝ) * ((2 * √Mk / √(n : ℝ)) * (2 + √δ)) ^ 2 =
          (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hMk_nn, Real.sq_sqrt hnR.le]
        ring
      linarith
    have hcross_u : (n : ℝ)⁻¹ * ∑ i : Fin n,
          ⟪u, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
            ⟪u, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ ≤
        8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) := by
      have heq_sum : ∑ i : Fin n, ⟪u, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
            ⟪u, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ =
          ∑ i : Fin n, ⟪f t, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
            ⟪f t, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [u]
        rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]
        calc (s * ⟪f t, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ) *
              (s * ⟪f t, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ)
            = s ^ 2 * (⟪f t, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
                ⟪f t, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ) := by ring
          _ = ⟪f t, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
                ⟪f t, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ := by
              rw [unitSign_sq, one_mul]
      rwa [heq_sum]
    let S₂ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪f t, featureMap H (X i) - featureMap H (Y i)⟫_ℝ ^ 2
    have hS₂_u : ∑ i : Fin n, ⟪u, featureMap H (X i) - featureMap H (Y i)⟫_ℝ ^ 2 =
        ∑ i : Fin n, ⟪f t, featureMap H (X i) - featureMap H (Y i)⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [u]
      rw [inner_smul_left, RCLike.conj_to_real, mul_pow, unitSign_sq, one_mul]
    have hlamHat_lb1 :
        (1 / 2 : ℝ) * S₂ -
            (8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) +
              (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2 +
              (12 * Mk ^ 2 / (Δ t * √(n : ℝ))) * (1 + √(δ / 2))) ≤ lamHat := by
      have hge := empiricalEigenvalue_ge_target_decomp H hn hMk X Y hlamHat_pos hu_norm
      have hrw : (1 / (2 * (n : ℝ))) *
          ∑ i : Fin n, ⟪u, featureMap H (X i) - featureMap H (Y i)⟫_ℝ ^ 2 = (1 / 2 : ℝ) * S₂ := by
        rw [hS₂_u]; dsimp only [S₂]; ring
      linarith
    have ha_pos : 0 < lam t - 4 * Mk * √(δ / (n : ℝ)) := (hhp.1 t htT).1
    have hb_pos : 0 < lam t - quantileTermK1 n Mk δ (Δ t) :=
      sub_pos.mpr ((eigenvalueCondition_iff.mp hsp2) t htT)
    let ratio : ℝ := (lam t - quantileTermK1 n Mk δ (Δ t)) / (lam t - 4 * Mk * √(δ / (n : ℝ)))
    have hratio_pos : 0 < ratio := (hhp.2.2.2 t htT).1
    have hS₂_lb : 2 * (lam t - 4 * Mk * √(δ / (n : ℝ))) ≤ S₂ := by
      dsimp only [S₂]; linarith
    have hS₂_pos : 0 < S₂ := by linarith
    let err₁ : ℝ := 8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) +
      (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2 + (12 * Mk ^ 2 / (Δ t * √(n : ℝ))) * (1 + √(δ / 2))
    have herr₁_le : err₁ ≤ quantileTermK1 n Mk δ (Δ t) - 4 * Mk * √(δ / (n : ℝ)) := by
      linarith [denom_perturbation_le_quantileTermK1 hn2 (Mk := Mk) (δ := δ)
        (hΔ_pos t htT) hMk_nn hδ.le]
    have hratio_eq : 1 - (quantileTermK1 n Mk δ (Δ t) - 4 * Mk * √(δ / (n : ℝ))) /
        (lam t - 4 * Mk * √(δ / (n : ℝ))) = ratio := by
      dsimp only [ratio]; field_simp [ha_pos.ne']; ring
    have hlamHat_ratio : (1 / 2 : ℝ) * S₂ * ratio ≤ lamHat := by
      have hden_le : 2 * err₁ / S₂ ≤
          (quantileTermK1 n Mk δ (Δ t) - 4 * Mk * √(δ / (n : ℝ))) /
            (lam t - 4 * Mk * √(δ / (n : ℝ))) := by
        have h2err : 2 * err₁ ≤ 2 * (quantileTermK1 n Mk δ (Δ t) - 4 * Mk * √(δ / (n : ℝ))) := by
          linarith
        have hk1_sub_nn : 0 ≤ quantileTermK1 n Mk δ (Δ t) - 4 * Mk * √(δ / (n : ℝ)) := by
          linarith [four_mul_sqrt_le_quantileTermK1 hn (δ := δ) hMk_nn (hΔ_pos t htT)]
        calc 2 * err₁ / S₂
            ≤ (2 * (quantileTermK1 n Mk δ (Δ t) - 4 * Mk * √(δ / (n : ℝ)))) / S₂ :=
              div_le_div_of_nonneg_right h2err hS₂_pos.le
          _ ≤ (2 * (quantileTermK1 n Mk δ (Δ t) - 4 * Mk * √(δ / (n : ℝ)))) /
                (2 * (lam t - 4 * Mk * √(δ / (n : ℝ)))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hS₂_lb
          _ = (quantileTermK1 n Mk δ (Δ t) - 4 * Mk * √(δ / (n : ℝ))) /
                (lam t - 4 * Mk * √(δ / (n : ℝ))) := by field_simp [ha_pos.ne']
      have hfactor : S₂ * ratio ≤ S₂ - 2 * err₁ := by
        have hid : S₂ * (1 - 2 * err₁ / S₂) = S₂ - 2 * err₁ := by
          field_simp [hS₂_pos.ne']
        rw [← hid]
        exact mul_le_mul_of_nonneg_left (by linarith [hratio_eq]) hS₂_pos.le
      have hhalf : (1 / 2 : ℝ) * S₂ * ratio ≤ (1 / 2 : ℝ) * S₂ - err₁ := by linarith
      exact hhalf.trans hlamHat_lb1
    have hnum_lt : x * ratio / ((n : ℝ) * (T : ℝ)) <
        ⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 / S₂ := by
      have hprod_lt : (x / (T : ℝ)) * lamHat <
          ((n : ℝ) / 2) * ⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 :=
        (lt_div_iff₀ hlamHat_pos).mp hdir_t
      have hlow : (x / (T : ℝ)) * ((1 / 2 : ℝ) * S₂ * ratio) ≤ (x / (T : ℝ)) * lamHat :=
        mul_le_mul_of_nonneg_left hlamHat_ratio (div_nonneg hx_pos.le hTR.le)
      have hstrict : (x / (T : ℝ)) * ((1 / 2 : ℝ) * S₂ * ratio) <
          ((n : ℝ) / 2) * ⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 :=
        lt_of_le_of_lt hlow hprod_lt
      rw [lt_div_iff₀ hS₂_pos]
      have hl : (x * ratio / ((n : ℝ) * (T : ℝ))) * S₂ =
          (2 / (n : ℝ)) * ((x / (T : ℝ)) * ((1 / 2 : ℝ) * S₂ * ratio)) := by
        field_simp [hnR.ne', hTR.ne']
      have hr : ⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 =
          (2 / (n : ℝ)) * (((n : ℝ) / 2) *
            ⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2) := by
        field_simp [hnR.ne']
      rw [hl, hr]
      exact mul_lt_mul_of_pos_left hstrict (by positivity)
    have hsqrt_lt : √(x / (2 * (T : ℝ))) * √ratio * √(2 / (n : ℝ)) <
        |⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ| / √S₂ := by
      have h1_eq : (√(x / (2 * (T : ℝ))) * √ratio * √(2 / (n : ℝ))) ^ 2 =
          x * ratio / ((n : ℝ) * (T : ℝ)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hratio_pos.le,
          Real.sq_sqrt (by positivity)]
        field_simp [hnR.ne', hTR.ne']
      have h2_eq :
          (|⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ| / √S₂) ^ 2 =
            ⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 / S₂ := by
        rw [div_pow, sq_abs, Real.sq_sqrt hS₂_pos.le]
      have hlt_sq : (√(x / (2 * (T : ℝ))) * √ratio * √(2 / (n : ℝ))) ^ 2 <
          (|⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ| / √S₂) ^ 2 := by
        rwa [h1_eq, h2_eq]
      exact (sq_lt_sq₀ (by positivity) (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp hlt_sq
    have hmean_eq : empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y =
        (n : ℝ)⁻¹ • ∑ i : Fin n, (featureMap H (X i) - featureMap H (Y i)) := by
      rw [empiricalMeanEmbedding_def, empiricalMeanEmbedding_def, Finset.sum_sub_distrib, smul_sub]
    have htri_num : |⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ| ≤
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (⟪f t, featureMap H (X i)⟫_ℝ - ⟪f t, featureMap H (Y i)⟫_ℝ)| +
          ‖fHat - u‖ * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (featureMap H (X i) - featureMap H (Y i))‖ := by
      rw [hmean_eq]
      set Zbar := (n : ℝ)⁻¹ • ∑ i : Fin n, (featureMap H (X i) - featureMap H (Y i))
      have hsplit : ⟪fHat, Zbar⟫_ℝ = ⟪u, Zbar⟫_ℝ + ⟪fHat - u, Zbar⟫_ℝ := by
        rw [inner_sub_left]; ring
      have hu_abs : |⟪u, Zbar⟫_ℝ| =
          |(n : ℝ)⁻¹ * ∑ i : Fin n,
            (⟪f t, featureMap H (X i)⟫_ℝ - ⟪f t, featureMap H (Y i)⟫_ℝ)| := by
        have hrew : ⟪u, Zbar⟫_ℝ = s * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (⟪f t, featureMap H (X i)⟫_ℝ - ⟪f t, featureMap H (Y i)⟫_ℝ)) := by
          dsimp only [u, Zbar]
          rw [inner_smul_left, RCLike.conj_to_real, inner_smul_right, inner_sum]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sub_right]
        rw [hrew, abs_mul, abs_unitSign, one_mul]
      calc |⟪fHat, Zbar⟫_ℝ| = |⟪u, Zbar⟫_ℝ + ⟪fHat - u, Zbar⟫_ℝ| := by rw [hsplit]
        _ ≤ |⟪u, Zbar⟫_ℝ| + |⟪fHat - u, Zbar⟫_ℝ| := abs_add_le _ _
        _ ≤ |⟪u, Zbar⟫_ℝ| + ‖fHat - u‖ * ‖Zbar‖ :=
            add_le_add le_rfl (abs_real_inner_le_norm _ _)
        _ = _ := by rw [hu_abs]
    have herr_div : ‖fHat - u‖ *
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (featureMap H (X i) - featureMap H (Y i))‖ / √S₂ ≤
        (quantileTermK2 n Mk δ / (Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ))))) *
          √(2 / (n : ℝ)) := by
      have hfHu : ‖fHat - u‖ ≤ (12 * Mk / (Δ t * √(n : ℝ))) * (1 + √(δ / 2)) := by
        rw [norm_sub_rev]; exact hu_diff_le
      have hΔ_nn : 0 ≤ Δ t := (hΔ_pos t htT).le
      have hnum_le : ‖fHat - u‖ *
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (featureMap H (X i) - featureMap H (Y i))‖ ≤
          ((12 * Mk / (Δ t * √(n : ℝ))) * (1 + √(δ / 2))) *
            (√(2 * Mk / (n : ℝ)) * (1 + √(2 * δ))) :=
        mul_le_mul hfHu h5 (norm_nonneg _) (by positivity)
      have hden_ge : √2 * √(lam t - 4 * Mk * √(δ / (n : ℝ))) ≤ √S₂ := by
        rw [← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt hS₂_lb
      have hden_pos : 0 < √2 * √(lam t - 4 * Mk * √(δ / (n : ℝ))) :=
        mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr ha_pos)
      have hdiv_le := div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      refine hdiv_le.trans_eq ?_
      have hMk3 : Mk ^ ((3 : ℝ) / 2) = Mk * √Mk := by
        have h3 : ((3 : ℝ) / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
        rw [h3, Real.rpow_add hMk_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [quantileTermK2_def, hMk3, Real.sqrt_mul zero_le_two (n : ℝ),
        Real.sqrt_div (by positivity : 0 ≤ 2 * Mk), Real.sqrt_mul zero_le_two Mk,
        Real.sqrt_div zero_le_two (n : ℝ)]
      have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
      have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hΔne : Δ t ≠ 0 := (hΔ_pos t htT).ne'
      have hane : √(lam t - 4 * Mk * √(δ / (n : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
      field_simp [hsn, hs2, hΔne, hane]
    have hhoeff := mul_le_mul_of_nonneg_right
      (condition_hoeffding_ge_sqrt_delta hn hT hMk_nn hδ hΔ_pos hsp2 htT)
      (Real.sqrt_nonneg (2 / (n : ℝ)))
    have hsqrt_prod : √δ * √(2 / (n : ℝ)) = √(2 * δ / (n : ℝ)) := by
      rw [← Real.sqrt_mul hδ.le]; congr 1; ring
    have hS₂_sum_pos : 0 < ∑ i : Fin n,
        (⟪f t, featureMap H (X i)⟫_ℝ - ⟪f t, featureMap H (Y i)⟫_ℝ) ^ 2 := by
      have heq : ∑ i : Fin n, (⟪f t, featureMap H (X i)⟫_ℝ - ⟪f t, featureMap H (Y i)⟫_ℝ) ^ 2 =
          (n : ℝ) * S₂ := by
        dsimp only [S₂]
        rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sub_right]
      rw [heq]; exact mul_pos hnR hS₂_pos
    have hF_ratio : √(2 * δ / (n : ℝ)) <
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (⟪f t, featureMap H (X i)⟫_ℝ - ⟪f t, featureMap H (Y i)⟫_ℝ)| /
          √((n : ℝ)⁻¹ * ∑ i : Fin n,
            (⟪f t, featureMap H (X i)⟫_ℝ - ⟪f t, featureMap H (Y i)⟫_ℝ) ^ 2) := by
      have hden_eq : √((n : ℝ)⁻¹ * ∑ i : Fin n,
            (⟪f t, featureMap H (X i)⟫_ℝ - ⟪f t, featureMap H (Y i)⟫_ℝ) ^ 2) = √S₂ := by
        congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sub_right]
      have hdiv_tri : |⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ| / √S₂ ≤
          |(n : ℝ)⁻¹ * ∑ i : Fin n,
              (⟪f t, featureMap H (X i)⟫_ℝ - ⟪f t, featureMap H (Y i)⟫_ℝ)| / √S₂ +
            ‖fHat - u‖ * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (featureMap H (X i) - featureMap H (Y i))‖ /
              √S₂ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right htri_num (Real.sqrt_nonneg _)
      rw [hden_eq]
      rw [sub_mul, hsqrt_prod] at hhoeff
      linarith
    exact hF_not ⟨hS₂_sum_pos, hF_ratio⟩
  have hm1 : (twoSampleMeasure P P n n).real B1 ≤ 2 * Real.exp (-δ) :=
    gretton_mmd_balanced_tail H P hMk hφ hn hδ
  have hm2 : (twoSampleMeasure P P n n).real B2 ≤ 2 * Real.exp (-δ) :=
    blanchard_withinGroupCovOp_balanced_tail H P hMk hφ hn hδ
  have hm5 : (twoSampleMeasure P P n n).real B5 ≤ Real.exp (-δ) :=
    lemma_norm_Z_bar H P hMk hφ hn hδ
  have hm_t : ∀ t ∈ Finset.range T,
      (twoSampleMeasure P P n n).real (B3 t ∪ B4 t ∪ F t) ≤ 4 * Real.exp (-δ) := by
    intro t _
    have hft_norm : ‖f t‖ ≤ 1 := norm_opEigenvec_le_one SigmaOp t
    have hm3 : (twoSampleMeasure P P n n).real (B3 t) ≤ Real.exp (-δ) :=
      covariance_term_sharp_eight H P P hMk hφ hn hδ (f t) hft_norm
    have hm4 : (twoSampleMeasure P P n n).real (B4 t) ≤ Real.exp (-δ) :=
      num_den_term H P hMk hφ hn hδ t
    have hg_meas : Measurable (fun z ↦ ⟪f t, featureMap H z⟫_ℝ) :=
      ((innerSL ℝ (f t)).continuous.comp_stronglyMeasurable hφ).measurable
    have hmF : (twoSampleMeasure P P n n).real (F t) ≤ 2 * Real.exp (-δ) := by
      have htail := balanced_selfNormalized_abs_tail (n := n) P hg_meas
        (a := √(2 * δ / (n : ℝ))) (Real.sqrt_nonneg _)
      have hexp : -(n : ℝ) * (√(2 * δ / (n : ℝ))) ^ 2 / 2 = -δ := by
        rw [Real.sq_sqrt (by positivity)]; field_simp [hnR.ne']
      rwa [hexp] at htail
    calc (twoSampleMeasure P P n n).real (B3 t ∪ B4 t ∪ F t)
        ≤ (twoSampleMeasure P P n n).real (B3 t ∪ B4 t) +
            (twoSampleMeasure P P n n).real (F t) := measureReal_union_le _ _
      _ ≤ ((twoSampleMeasure P P n n).real (B3 t) + (twoSampleMeasure P P n n).real (B4 t)) +
            (twoSampleMeasure P P n n).real (F t) := add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (Real.exp (-δ) + Real.exp (-δ)) + 2 * Real.exp (-δ) :=
          add_le_add (add_le_add hm3 hm4) hmF
      _ = 4 * Real.exp (-δ) := by ring
  have hsum_t : (twoSampleMeasure P P n n).real (⋃ t ∈ Finset.range T, (B3 t ∪ B4 t ∪ F t)) ≤
      4 * (T : ℝ) * Real.exp (-δ) := by
    refine (measureReal_biUnion_range_le _ T _).trans ?_
    calc ∑ t ∈ Finset.range T, (twoSampleMeasure P P n n).real (B3 t ∪ B4 t ∪ F t)
        ≤ ∑ _t ∈ Finset.range T, (4 * Real.exp (-δ)) := Finset.sum_le_sum hm_t
      _ = 4 * (T : ℝ) * Real.exp (-δ) := by simp [Finset.sum_const, Finset.card_range]; ring
  have hBad : (twoSampleMeasure P P n n).real Bad ≤ (5 + 4 * (T : ℝ)) * Real.exp (-δ) := by
    have h12 : (twoSampleMeasure P P n n).real (B1 ∪ B2) ≤ 4 * Real.exp (-δ) :=
      (measureReal_union_le B1 B2).trans (by linarith)
    have h125 : (twoSampleMeasure P P n n).real (B1 ∪ B2 ∪ B5) ≤ 5 * Real.exp (-δ) :=
      (measureReal_union_le (B1 ∪ B2) B5).trans (by linarith)
    calc (twoSampleMeasure P P n n).real Bad
        ≤ (twoSampleMeasure P P n n).real (B1 ∪ B2 ∪ B5) +
            (twoSampleMeasure P P n n).real (⋃ t ∈ Finset.range T, (B3 t ∪ B4 t ∪ F t)) :=
          measureReal_union_le _ _
      _ ≤ 5 * Real.exp (-δ) + 4 * (T : ℝ) * Real.exp (-δ) := add_le_add h125 hsum_t
      _ = (5 + 4 * (T : ℝ)) * Real.exp (-δ) := by ring
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h9T : (5 + 4 * (T : ℝ)) * Real.exp (-δ) ≤ 9 * (T : ℝ) * Real.exp (-δ) := by
    have hexp_nn : 0 ≤ Real.exp (-δ) := Real.exp_nonneg _
    nlinarith
  exact (measureReal_mono hsub).trans (hBad.trans h9T)

/-- **Simplified non-asymptotic concentration bound** (Corollary `\label{bound_simple}`,
lines 330–346): under `(A₁)–(A₂)`, `(SP1)`, `(SP2)`, and `(SP3)` with `0 < c` (generalizing `(A₃)`
on `t ≥ T`), `ℙ(D̂_T^2 > 𝒬_s(c, n, δ, M_k, λ_{1:T}, Δ_{1:T})) ≤ 9 T e^{-δ}`. -/
theorem bound_simple {Z : Type*} (H : Type*) [MeasurableSpace Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] (P : Measure Z)
    [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hsp1 : SpectralGapCondition n T Mk δ (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T Mk δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P)))
    (hsp3 : SimplifiedQuantileCondition c n T Mk δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P))) :
    (twoSampleMeasure P P n n).real
        {p | simplifiedQuantile c n T δ Mk (opEigenvalue (covOp H P))
            (spectralHalfGap (covOp H P)) <
          stNormalizedMMD H T p.1 p.2} ≤
      9 * (T : ℝ) * Real.exp (-δ) := by
  have hMk_nn : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hΔ_pos : ∀ t < T, 0 < spectralHalfGap (covOp H P) t := fun t ht ↦
    lt_of_le_of_lt (by positivity) ((spectralGapCondition_iff.mp hsp1) t ht)
  have hq_le := nonAsymptoticQuantile_le_simplifiedQuantile hn hT hMk_nn hδ hc hΔ_pos hsp2 hsp3
  have hsub : {p : (Fin n → Z) × (Fin n → Z) |
      simplifiedQuantile c n T δ Mk (opEigenvalue (covOp H P))
          (spectralHalfGap (covOp H P)) <
        stNormalizedMMD H T p.1 p.2} ⊆
      {p | nonAsymptoticQuantile n T δ Mk (opEigenvalue (covOp H P))
          (spectralHalfGap (covOp H P)) <
        stNormalizedMMD H T p.1 p.2} := fun p hp ↦ lt_of_le_of_lt hq_le hp
  exact (measureReal_mono hsub).trans (the_theorem H P hMk hφ hn hT hδ hsp1 hsp2)

/-- Non-asymptotic Type-I error calibration for `nonAsymptoticQuantile` at level `α ∈ (0, 1)`
with `δ = log (9 T / α)` (Section 3.3, lines 376–383). -/
theorem typeI_error_nonAsymptoticQuantile {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsp1 : SpectralGapCondition n T Mk (Real.log (9 * (T : ℝ) / α))
      (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T Mk (Real.log (9 * (T : ℝ) / α))
      (opEigenvalue (covOp H P)) (spectralHalfGap (covOp H P))) :
    (twoSampleMeasure P P n n).real
        {p | nonAsymptoticQuantile n T (Real.log (9 * (T : ℝ) / α)) Mk (opEigenvalue (covOp H P))
            (spectralHalfGap (covOp H P)) <
          stNormalizedMMD H T p.1 p.2} ≤ α := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have harg : 1 < 9 * (T : ℝ) / α := by
    rw [one_lt_div hα0]; linarith
  have hδ : 0 < Real.log (9 * (T : ℝ) / α) := Real.log_pos harg
  have hbound := the_theorem H P hMk hφ hn hT hδ hsp1 hsp2
  have h9T_pos : 0 < 9 * (T : ℝ) / α := by positivity
  rw [Real.exp_neg, Real.exp_log h9T_pos] at hbound
  refine hbound.trans_eq ?_
  have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  field_simp [hTne]

/-- Non-asymptotic Type-I error calibration for `simplifiedQuantile` at level `α ∈ (0, 1)`
with `δ = log (9 T / α)` (Section 3.3, lines 376–383). -/
theorem typeI_error_simplifiedQuantile {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hsp1 : SpectralGapCondition n T Mk (Real.log (9 * (T : ℝ) / α))
      (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T Mk (Real.log (9 * (T : ℝ) / α))
      (opEigenvalue (covOp H P)) (spectralHalfGap (covOp H P)))
    (hsp3 : SimplifiedQuantileCondition c n T Mk (Real.log (9 * (T : ℝ) / α))
      (opEigenvalue (covOp H P)) (spectralHalfGap (covOp H P))) :
    (twoSampleMeasure P P n n).real
        {p | simplifiedQuantile c n T (Real.log (9 * (T : ℝ) / α)) Mk (opEigenvalue (covOp H P))
            (spectralHalfGap (covOp H P)) <
          stNormalizedMMD H T p.1 p.2} ≤ α := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have harg : 1 < 9 * (T : ℝ) / α := by
    rw [one_lt_div hα0]; linarith
  have hδ : 0 < Real.log (9 * (T : ℝ) / α) := Real.log_pos harg
  have hbound := bound_simple H P hMk hφ hn hT hδ hc hsp1 hsp2 hsp3
  have h9T_pos : 0 < 9 * (T : ℝ) / α := by positivity
  rw [Real.exp_neg, Real.exp_log h9T_pos] at hbound
  refine hbound.trans_eq ?_
  have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  field_simp [hTne]

/-- Exact `M_k = kernelDiagSup H = sSup (Set.range fun z ↦ scalarKernel H z z)` formulation of
Theorem `the_theorem` (`\label{the_theorem}`, Assumption `(A₂)` at line 285). -/
theorem the_theorem_kernelDiagSup {Z : Type*} (H : Type*) [Nonempty Z] [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P]
    (hbdd : BddAbove (Set.range fun z : Z ↦ scalarKernel H z z))
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {δ : ℝ} (hδ : 0 < δ)
    (hsp1 : SpectralGapCondition n T (kernelDiagSup H) δ (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T (kernelDiagSup H) δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P))) :
    (twoSampleMeasure P P n n).real
        {p | nonAsymptoticQuantile n T δ (kernelDiagSup H) (opEigenvalue (covOp H P))
            (spectralHalfGap (covOp H P)) <
          stNormalizedMMD H T p.1 p.2} ≤
      9 * (T : ℝ) * Real.exp (-δ) :=
  the_theorem H P (isBoundedKernel_kernelDiagSup H hbdd) hφ hn hT hδ hsp1 hsp2

/-- Exact `M_k = kernelDiagSup H = sSup (Set.range fun z ↦ scalarKernel H z z)` formulation of
Corollary `bound_simple` (`\label{bound_simple}`, Assumption `(A₂)` at line 285). -/
theorem bound_simple_kernelDiagSup {Z : Type*} (H : Type*) [Nonempty Z] [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P]
    (hbdd : BddAbove (Set.range fun z : Z ↦ scalarKernel H z z))
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hsp1 : SpectralGapCondition n T (kernelDiagSup H) δ (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T (kernelDiagSup H) δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P)))
    (hsp3 : SimplifiedQuantileCondition c n T (kernelDiagSup H) δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P))) :
    (twoSampleMeasure P P n n).real
        {p | simplifiedQuantile c n T δ (kernelDiagSup H) (opEigenvalue (covOp H P))
            (spectralHalfGap (covOp H P)) <
          stNormalizedMMD H T p.1 p.2} ≤
      9 * (T : ℝ) * Real.exp (-δ) :=
  bound_simple H P (isBoundedKernel_kernelDiagSup H hbdd) hφ hn hT hδ hc hsp1 hsp2 hsp3

/-- Continuous-kernel formulation of Theorem `the_theorem` on a nonempty separable topological
space with Borel-measurable opens, deriving `StronglyMeasurable (featureMap H)` from continuity of
`scalarKernel H` and using the exact diagonal supremum `M_k = kernelDiagSup H`. -/
theorem the_theorem_of_continuous_scalarKernel {Z : Type*} (H : Type*) [Nonempty Z]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [TopologicalSpace.SeparableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P]
    (hk : Continuous fun p : Z × Z ↦ scalarKernel H p.1 p.2)
    (hbdd : BddAbove (Set.range fun z : Z ↦ scalarKernel H z z))
    {n T : ℕ} (hn : 0 < n) (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    (hsp1 : SpectralGapCondition n T (kernelDiagSup H) δ (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T (kernelDiagSup H) δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P))) :
    (twoSampleMeasure P P n n).real
        {p | nonAsymptoticQuantile n T δ (kernelDiagSup H) (opEigenvalue (covOp H P))
            (spectralHalfGap (covOp H P)) <
          stNormalizedMMD H T p.1 p.2} ≤
      9 * (T : ℝ) * Real.exp (-δ) :=
  the_theorem_kernelDiagSup H P hbdd
    (stronglyMeasurable_featureMap_of_continuous_scalarKernel H hk) hn hT hδ hsp1 hsp2

/-- Continuous-kernel formulation of Corollary `bound_simple` on a nonempty separable topological
space with Borel-measurable opens, deriving `StronglyMeasurable (featureMap H)` from continuity of
`scalarKernel H` and using the exact diagonal supremum `M_k = kernelDiagSup H`. -/
theorem bound_simple_of_continuous_scalarKernel {Z : Type*} (H : Type*) [Nonempty Z]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [TopologicalSpace.SeparableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P]
    (hk : Continuous fun p : Z × Z ↦ scalarKernel H p.1 p.2)
    (hbdd : BddAbove (Set.range fun z : Z ↦ scalarKernel H z z))
    {n T : ℕ} (hn : 0 < n) (hT : 0 < T) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hsp1 : SpectralGapCondition n T (kernelDiagSup H) δ (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T (kernelDiagSup H) δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P)))
    (hsp3 : SimplifiedQuantileCondition c n T (kernelDiagSup H) δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P))) :
    (twoSampleMeasure P P n n).real
        {p | simplifiedQuantile c n T δ (kernelDiagSup H) (opEigenvalue (covOp H P))
            (spectralHalfGap (covOp H P)) <
          stNormalizedMMD H T p.1 p.2} ≤
      9 * (T : ℝ) * Real.exp (-δ) :=
  bound_simple_kernelDiagSup H P hbdd
    (stronglyMeasurable_featureMap_of_continuous_scalarKernel H hk) hn hT hδ hc hsp1 hsp2 hsp3

/-- Ambient probability-space `(Ω, μ)` law transport for Theorem `the_theorem`: given jointly
independent measurable sample families `X, Y : Fin n → Ω → Z` each having law `P` under `μ`,
`μ.real {ω | nonAsymptoticQuantile ... < stNormalizedMMD H T (fun i ↦ X i ω) (fun j ↦ Y j ω)} ≤
  9 T exp (-δ)`. -/
theorem the_theorem_of_iIndepFun {Ω Z : Type*} (H : Type*) [MeasurableSpace Ω]
    [MeasurableSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H Z ℝ] (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure Z)
    [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {δ : ℝ} (hδ : 0 < δ)
    (hsp1 : SpectralGapCondition n T Mk δ (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T Mk δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P)))
    {X Y : Fin n → Ω → Z}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_law : ∀ i : Fin n, HasLaw (X i) P μ) (hY_law : ∀ j : Fin n, HasLaw (Y j) P μ)
    (hindep : iIndepFun (Sum.elim X Y) μ) :
    μ.real
        {ω | nonAsymptoticQuantile n T δ Mk (opEigenvalue (covOp H P))
            (spectralHalfGap (covOp H P)) <
          stNormalizedMMD H T (fun i ↦ X i ω) (fun j ↦ Y j ω)} ≤
      9 * (T : ℝ) * Real.exp (-δ) := by
  let f : Ω → (Fin n → Z) × (Fin n → Z) := fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)
  have hf_meas : Measurable f :=
    (measurable_pi_iff.mpr hX_meas).prodMk (measurable_pi_iff.mpr hY_meas)
  have hmap : Measure.map f μ = twoSampleMeasure P P n n :=
    twoSampleMeasure_map_eq hX_meas hY_meas
      (fun i ↦ (hX_law i).map_eq) (fun j ↦ (hY_law j).map_eq) hindep
  let S : Set ((Fin n → Z) × (Fin n → Z)) :=
    {p | nonAsymptoticQuantile n T δ Mk (opEigenvalue (covOp H P))
        (spectralHalfGap (covOp H P)) <
      stNormalizedMMD H T p.1 p.2}
  have hle : μ.real (f ⁻¹' S) ≤ (twoSampleMeasure P P n n).real S := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top (twoSampleMeasure P P n n) S)
      (hmap ▸ Measure.le_map_apply hf_meas.aemeasurable S)
  exact hle.trans (the_theorem H P hMk hφ hn hT hδ hsp1 hsp2)

/-- Ambient probability-space `(Ω, μ)` law transport for Corollary `bound_simple`: given jointly
independent measurable sample families `X, Y : Fin n → Ω → Z` each having law `P` under `μ`,
`μ.real {ω | simplifiedQuantile ... < stNormalizedMMD H T (fun i ↦ X i ω) (fun j ↦ Y j ω)} ≤
  9 T exp (-δ)`. -/
theorem bound_simple_of_iIndepFun {Ω Z : Type*} (H : Type*) [MeasurableSpace Ω]
    [MeasurableSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H Z ℝ] (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure Z)
    [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hsp1 : SpectralGapCondition n T Mk δ (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T Mk δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P)))
    (hsp3 : SimplifiedQuantileCondition c n T Mk δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P)))
    {X Y : Fin n → Ω → Z}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_law : ∀ i : Fin n, HasLaw (X i) P μ) (hY_law : ∀ j : Fin n, HasLaw (Y j) P μ)
    (hindep : iIndepFun (Sum.elim X Y) μ) :
    μ.real
        {ω | simplifiedQuantile c n T δ Mk (opEigenvalue (covOp H P))
            (spectralHalfGap (covOp H P)) <
          stNormalizedMMD H T (fun i ↦ X i ω) (fun j ↦ Y j ω)} ≤
      9 * (T : ℝ) * Real.exp (-δ) := by
  let f : Ω → (Fin n → Z) × (Fin n → Z) := fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)
  have hf_meas : Measurable f :=
    (measurable_pi_iff.mpr hX_meas).prodMk (measurable_pi_iff.mpr hY_meas)
  have hmap : Measure.map f μ = twoSampleMeasure P P n n :=
    twoSampleMeasure_map_eq hX_meas hY_meas
      (fun i ↦ (hX_law i).map_eq) (fun j ↦ (hY_law j).map_eq) hindep
  let S : Set ((Fin n → Z) × (Fin n → Z)) :=
    {p | simplifiedQuantile c n T δ Mk (opEigenvalue (covOp H P))
        (spectralHalfGap (covOp H P)) <
      stNormalizedMMD H T p.1 p.2}
  have hle : μ.real (f ⁻¹' S) ≤ (twoSampleMeasure P P n n).real S := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top (twoSampleMeasure P P n n) S)
      (hmap ▸ Measure.le_map_apply hf_meas.aemeasurable S)
  exact hle.trans (bound_simple H P hMk hφ hn hT hδ hc hsp1 hsp2 hsp3)

end MainTheoremAndCorollary

/-! ### 3. Concrete Non-Vacuity Witness Instantiations of `the_theorem` and `bound_simple` -/

section WitnessInstantiations

open scoped Witness

/-- Concrete instantiation of `the_theorem` on `EuclideanSpace ℝ (Fin 3)` with `witnessRKHS` and
`witnessMeasure` at `n = 10 ^ 10`, `T = 2`, `Mk = 3`, `δ = 1`. -/
theorem witness_the_theorem_bound :
    let H := EuclideanSpace ℝ (Fin 3)
    (twoSampleMeasure witnessMeasure witnessMeasure (10 ^ 10) (10 ^ 10)).real
        {p | nonAsymptoticQuantile (10 ^ 10) 2 1 3 (opEigenvalue (covOp H witnessMeasure))
            (spectralHalfGap (covOp H witnessMeasure)) <
          stNormalizedMMD H 2 p.1 p.2} ≤
      18 * Real.exp (-1) := by
  obtain ⟨_, hφ, hMk, _, _, _, hsp1, hsp2, _⟩ := witness_the_theorem_hypotheses
  exact (the_theorem (EuclideanSpace ℝ (Fin 3)) witnessMeasure hMk hφ
    (by decide : 0 < 10 ^ 10) (by decide : 0 < 2) one_pos hsp1 hsp2).trans_eq
    (by norm_num)

/-- Concrete instantiation of `bound_simple` on `EuclideanSpace ℝ (Fin 3)` with `witnessRKHS` and
`witnessMeasure` at `n = 10 ^ 10`, `T = 2`, `Mk = 3`, `δ = 1`, `c = 1`. -/
theorem witness_bound_simple :
    let H := EuclideanSpace ℝ (Fin 3)
    (twoSampleMeasure witnessMeasure witnessMeasure (10 ^ 10) (10 ^ 10)).real
        {p | simplifiedQuantile 1 (10 ^ 10) 2 1 3 (opEigenvalue (covOp H witnessMeasure))
            (spectralHalfGap (covOp H witnessMeasure)) <
          stNormalizedMMD H 2 p.1 p.2} ≤
      18 * Real.exp (-1) := by
  obtain ⟨_, hφ, hMk, _, _, _, hsp1, hsp2, hsp3⟩ := witness_the_theorem_hypotheses
  exact (bound_simple (EuclideanSpace ℝ (Fin 3)) witnessMeasure hMk hφ
    (by decide : 0 < 10 ^ 10) (by decide : 0 < 2) one_pos one_pos hsp1 hsp2 hsp3).trans_eq
    (by norm_num)

end WitnessInstantiations

end Papers.arxiv_2604_07153
