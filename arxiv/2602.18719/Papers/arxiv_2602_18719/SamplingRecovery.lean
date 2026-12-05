module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Chkifa, Matthieu Dolbeault, David
   Krieg, Mario Ullrich, "Constructive discretization and approximation in reproducing kernel
   Hilbert spaces", arXiv:2602.18719, https://arxiv.org/abs/2602.18719. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18719.NormDiscretization

/-!
# Sampling Recovery in Reproducing Kernel Hilbert Spaces and Uniform Norms

This module formalizes Section 3 ("Sampling Recovery", `CDKU.tex`, lines 441–744) of
`arXiv:2602.18719v1` (`arXiv:2602.18719`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.18719».rkhsCoeLinearMap`: canonical linear injection `H →ₗ[ℂ] (D → ℂ)`
  sending an RKHS element to its underlying function on `D`.
* `Papers.«arxiv-2602.18719».rkhs_weightedLeastSquares_recovery` and
  `Papers.«arxiv-2602.18719».rkhs_weightedLeastSquares_recovery_zero`: noise-free weighted
  least-squares $L_2$ recovery bounds on general finite-dimensional subspaces $V_m \subset H$.
* `Papers.«arxiv-2602.18719».rkhs_noisy_weightedLeastSquares_recovery`,
  `Papers.«arxiv-2602.18719».rkhs_noisy_weightedLeastSquares_recovery_augmented`, and
  `Papers.«arxiv-2602.18719».rkhs_noisy_weightedLeastSquares_recovery_augmented_succ`: noisy
  weighted least-squares $L_2$ recovery bounds when $V_m$ contains the Riesz integral representer
  and for the augmented approximation space $\widetilde V_m = V_m \oplus \mathrm{span}\{h\}$.
* `Papers.«arxiv-2602.18719».linearSamplingNumberL2_rkhs_le`,
  `Papers.«arxiv-2602.18719».linearSamplingNumberL2_rkhs_self_le`,
  `Papers.«arxiv-2602.18719».linearSamplingNumberL2_rkhs_two_mul_le`, and
  `Papers.«arxiv-2602.18719».linearSamplingNumberL2_rkhs_exp_decay`: upper bounds on linear $L_2$
  sampling numbers $g_n^{\mathrm{lin}}(B_H, L_2)$ in terms of singular values, including $n = m$,
  $n = 2 m$, and exponential singular-value decay.
* `Papers.«arxiv-2602.18719».plainLeastSquares_recovery_mixedLp`,
  `Papers.«arxiv-2602.18719».plainLeastSquares_recovery_lp`,
  `Papers.«arxiv-2602.18719».plainLeastSquares_recovery_l2`, and
  `Papers.«arxiv-2602.18719».plainLeastSquares_recovery_supNorm`: plain least-squares recovery
  error bounds in $L_p$ and uniform norms for $2 \le p \le \infty$ with $2 n$ samples and
  $n$-sample refinements for $p \in \{2, \infty\}$.

## Source correspondence

* Section 3 (`CDKU.tex`, Corollary 10 (`\label{cor:recovery}`), lines 464–502):
  `rkhs_weightedLeastSquares_recovery`, `rkhs_weightedLeastSquares_recovery_zero`.
* Section 3 (`CDKU.tex`, Corollary 11 (`\label{coro:noisy-recovery}`) and augmented space,
  lines 507–565): `rkhs_noisy_weightedLeastSquares_recovery`,
  `rkhs_noisy_weightedLeastSquares_recovery_augmented`,
  `rkhs_noisy_weightedLeastSquares_recovery_augmented_succ`.
* Section 3 (`CDKU.tex`, Corollary 12 (`\label{cor:sampling-numbers-H}`), `\eqref{eq:n-is-m}`,
  `\eqref{eq:n-is-2m}`, and Remark 14, lines 584–666): `linearSamplingNumberL2_rkhs_le`,
  `linearSamplingNumberL2_rkhs_self_le`, `linearSamplingNumberL2_rkhs_two_mul_le`,
  `linearSamplingNumberL2_rkhs_exp_decay`.
* Section 3 (`CDKU.tex`, Corollary 16 (`\label{cor:recovery-unif}`), lines 701–740):
  `plainLeastSquares_recovery_mixedLp`, `plainLeastSquares_recovery_lp`,
  `plainLeastSquares_recovery_l2`, `plainLeastSquares_recovery_supNorm`.

-/

public section

namespace Papers.arxiv_2602_18719

open Filter Finset Function MeasureTheory Metric InnerProductSpace
open scoped BigOperators ComplexConjugate ENNReal NNReal Topology

/-! ### Canonical function-space embedding of an RKHS -/

/-- Canonical linear embedding `H →ₗ[ℂ] (D → ℂ)` viewing each element of a scalar RKHS `H` as a
complex-valued function on `D`. -/
@[expose] noncomputable def rkhsCoeLinearMap (D H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [RKHS ℂ H D ℂ] : H →ₗ[ℂ] (D → ℂ) where
  toFun f := (⇑f : D → ℂ)
  map_add' := RKHS.coe_add
  map_smul' c f := RKHS.coe_smul f c

/-- Unfolding formula for `rkhsCoeLinearMap`. -/
@[simp, grind =]
theorem rkhsCoeLinearMap_apply {D H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [RKHS ℂ H D ℂ] (f : H) :
    rkhsCoeLinearMap D H f = (⇑f : D → ℂ) := rfl

/-- Injectivity of `rkhsCoeLinearMap`. -/
theorem rkhsCoeLinearMap_injective (D H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [RKHS ℂ H D ℂ] :
    Function.Injective (rkhsCoeLinearMap D H) :=
  fun _ _ h ↦ RKHS.ext (congrFun h)

/-! ### Internal helpers -/

section Helpers

private lemma subspaceFun_finrank_and_l2 {D H : Type*} [MeasurableSpace D] {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    (V : Submodule ℂ H) {m : ℕ} (hdim : Module.finrank ℂ V = m) :
    let V_fun := V.map (rkhsCoeLinearMap D H)
    Module.finrank ℂ V_fun = m ∧ (∀ u ∈ V_fun, MemLp u 2 μ) ∧
      (∀ u ∈ V_fun, u ≠ 0 → eLpNorm u 2 μ ≠ 0) := by
  intro V_fun
  have hfin : Module.finrank ℂ V_fun = m :=
    (V.equivMapOfInjective (rkhsCoeLinearMap D H)
      (rkhsCoeLinearMap_injective D H)).finrank_eq.symm.trans hdim
  refine ⟨hfin, ?_, ?_⟩
  · rintro _ ⟨f, -, rfl⟩
    exact IsTraceClassEmbeddedRKHS.memLp_two f
  · rintro _ ⟨f, -, rfl⟩ hu0
    exact IsTraceClassEmbeddedRKHS.injective_l2 f fun h ↦ hu0 (by rw [h]; exact RKHS.coe_zero)

private lemma sample_injective_of_lower_bound {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {V : Submodule ℂ (D → ℂ)} {n : ℕ} {x : Fin n → D} {w : Fin n → ℝ} {r : ℝ} (hr : r < 1)
    (hlow : ∀ u ∈ V, (1 - r) * lpNorm u 2 μ ≤ √(∑ i : Fin n, w i * ‖u (x i)‖ ^ 2))
    (hV_l2 : ∀ u ∈ V, MemLp u 2 μ) (hV_inj : ∀ u ∈ V, u ≠ 0 → eLpNorm u 2 μ ≠ 0) :
    ∀ u ∈ V, (∀ i : Fin n, u (x i) = 0) → u = 0 := by
  intro u hu hux
  by_contra hu0
  have hle0 : (1 - r) * lpNorm u 2 μ ≤ 0 := (hlow u hu).trans_eq (by simp [hux])
  have hlp0 : lpNorm u 2 μ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle0 (sub_pos.mpr hr)) lpNorm_nonneg
  rw [← toReal_eLpNorm, ENNReal.toReal_eq_zero_iff] at hlp0
  exact hlp0.elim (hV_inj u hu hu0) (hV_l2 u hu).eLpNorm_ne_top

private lemma lpNorm_sub_le_of_bdd {D : Type*} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u v : D → ℂ} (hu : Memℓp u ∞) (hmv : AEStronglyMeasurable v μ) :
    lpNorm (u - v) p μ ≤ lpNorm u p μ + lpNorm v p μ := by
  by_cases hmu : AEStronglyMeasurable u μ
  · exact lpNorm_sub_le ((memLp_top_of_memℓp_infty μ hmu hu).mono_exponent le_top) hp
  · have hmuv : ¬AEStronglyMeasurable (u - v) μ := fun h ↦
      hmu ((h.add hmv).congr (.of_forall fun d ↦ by simp))
    rw [lpNorm_of_not_aestronglyMeasurable hmuv]
    exact add_nonneg lpNorm_nonneg lpNorm_nonneg

private lemma mixedLpNorm_sub_le {D : Type*} [MeasurableSpace D] [Nonempty D]
    (μ : Measure D) [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u v : D → ℂ} (hu : Memℓp u ∞) (hv : Memℓp v ∞) (hmv : AEStronglyMeasurable v μ) :
    mixedLpNorm μ p (u - v) ≤ mixedLpNorm μ p u + mixedLpNorm μ p v := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · simpa only [mixedLpNorm_top] using supNorm_sub_le hu hv
  · simpa only [mixedLpNorm_of_ne_top μ hptop] using lpNorm_sub_le_of_bdd μ hp hu hmv

private lemma sum_sup_add_noise_sq_le {D : Type*} [Nonempty D] {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) {h : D → ℂ} (hh : Memℓp h ∞)
    (x : Fin k → D) (e : Fin k → ℂ) :
    √(((1 : ℝ) / n) * ∑ i : Fin k, ‖h (x i) + e i‖ ^ 2) ≤
      √((k : ℝ) / n) * (supNorm h + ⨆ i : Fin k, ‖e i‖) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbdd : BddAbove (Set.range fun i : Fin k ↦ ‖e i‖) := (Set.finite_range _).bddAbove
  set M_e : ℝ := ⨆ i : Fin k, ‖e i‖
  have hMe_nn : 0 ≤ M_e :=
    (norm_nonneg (e (Classical.arbitrary (Fin k)))).trans (le_ciSup hbdd _)
  have hsum : ∑ i : Fin k, ‖h (x i) + e i‖ ^ 2 ≤ (k : ℝ) * (supNorm h + M_e) ^ 2 := by
    calc ∑ i : Fin k, ‖h (x i) + e i‖ ^ 2
        ≤ ∑ _i : Fin k, (supNorm h + M_e) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
            (add_le_add (norm_apply_le_supNorm hh (x i)) (le_ciSup hbdd i))) 2
      _ = (k : ℝ) * (supNorm h + M_e) ^ 2 := by simp
  have hprod : ((1 : ℝ) / n) * ∑ i : Fin k, ‖h (x i) + e i‖ ^ 2 ≤
      (√((k : ℝ) / n) * (supNorm h + M_e)) ^ 2 :=
    (mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hn_pos).le).trans_eq <| by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k) hn_pos.le)]; ring
  exact (Real.sqrt_le_sqrt hprod).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (supNorm_nonneg hh) hMe_nn)))

private lemma exists_greedy_top_finset {ι : Type*} (r : ι → ℝ)
    (hr_pos : ∀ i : ι, 0 < r i) (hr_bdd : BddAbove (Set.range r))
    (hr_tendsto : Filter.Tendsto r Filter.cofinite (nhds 0)) :
    ∀ (m : ℕ), (m : ℕ∞) ≤ ENat.card ι →
      ∃ (idx : Fin m → ι), Function.Injective idx ∧
        (∀ k : Fin m, r (idx k) = TauCeti.decreasingRearrangement r k) ∧
        (∀ j, (∀ k : Fin m, j ≠ idx k) → r j ≤ TauCeti.decreasingRearrangement r m)
  | 0, _ => by
      refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun j _ ↦ ?_⟩
      classical
      exact TauCeti.le_decreasingRearrangement hr_bdd (s := {j}) (a := r j) (by simp) (by simp)
  | m + 1, hm1 => by
      classical
      have hm_lt : (m : ℕ∞) < ENat.card ι :=
        lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self m)) hm1
      obtain ⟨idx₀, hinj₀, hk₀, hbound₀⟩ :=
        exists_greedy_top_finset r hr_pos hr_bdd hr_tendsto m hm_lt.le
      set F_m : Finset ι := Finset.univ.image idx₀
      have hFm_card : F_m.card = m := by
        rw [Finset.card_image_of_injective _ hinj₀, Finset.card_univ, Fintype.card_fin]
      let r' : ι → ℝ := fun i ↦ if i ∈ F_m then 0 else r i
      have hr'_bdd : BddAbove (Set.range r') := by
        obtain ⟨B, hB⟩ := hr_bdd
        refine ⟨max 0 B, ?_⟩
        rintro _ ⟨i, rfl⟩
        by_cases hi : i ∈ F_m
        · simp [r', hi]
        · simp only [r', hi, ↓reduceIte]; exact (hB ⟨i, rfl⟩).trans (le_max_right 0 B)
      have hr'_tendsto : Filter.Tendsto r' Filter.cofinite (nhds 0) := by
        refine hr_tendsto.congr' (Filter.mem_cofinite.mpr (F_m.finite_toSet.subset fun i hi ↦ ?_))
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hi
        by_contra hnot
        exact hi (ite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, j₀ ∉ F_m := by
        by_contra! hall
        have hle : ENat.card ι ≤ F_m.card := by
          have hinj_set : Function.Injective (fun i : ι ↦ (⟨i, hall i⟩ : (F_m : Set ι))) :=
            fun a b hab ↦ congrArg Subtype.val hab
          simpa [ENat.card_coe_set_eq, Set.ncard_coe_finset] using
            ENat.card_le_card_of_injective hinj_set
        rw [hFm_card] at hle; exact not_lt_of_ge hle hm_lt
      have hpos' : 0 < TauCeti.decreasingRearrangement r' 0 := by
        have hle0 := TauCeti.le_decreasingRearrangement hr'_bdd (s := {j₀}) (a := r j₀)
          (Finset.card_singleton j₀) fun i hi ↦ by
            simp only [Finset.mem_singleton] at hi; subst hi; simp [r', hj₀]
        exact (hr_pos j₀).trans_le hle0
      obtain ⟨i_m, him_eq⟩ := TauCeti.exists_eq_decreasingRearrangement hr'_tendsto hpos'
      have him_notMem : i_m ∉ F_m := fun h ↦ by
        have : r' i_m = 0 := by simp [r', h]
        linarith
      have hrim_eq : r i_m = r' i_m := by simp [r', him_notMem]
      have hj_le_rim : ∀ j ∉ F_m, r j ≤ r i_m := fun j hj ↦ by
        have h1 := TauCeti.le_decreasingRearrangement hr'_bdd (s := {j}) (a := r j)
          (Finset.card_singleton j) fun i hi ↦ by
            simp only [Finset.mem_singleton] at hi; subst hi; simp [r', hj]
        linarith
      have hrim_ge_dr : TauCeti.decreasingRearrangement r m ≤ r i_m :=
        TauCeti.decreasingRearrangement_le_of_card_le (hr_pos i_m).le
          (s := F_m) (by simp [hFm_card]) hj_le_rim
      have hrim_le_dr : r i_m ≤ TauCeti.decreasingRearrangement r m :=
        hbound₀ i_m fun k heq ↦
          him_notMem (heq ▸ Finset.mem_image_of_mem idx₀ (Finset.mem_univ k))
      have hrim_dr : r i_m = TauCeti.decreasingRearrangement r m :=
        le_antisymm hrim_le_dr hrim_ge_dr
      set F_m1 : Finset ι := insert i_m F_m
      have hFm1_card : F_m1.card = m + 1 := by
        rw [Finset.card_insert_of_notMem him_notMem, hFm_card]
      have hFm1_ge : ∀ u ∈ F_m1, r i_m ≤ r u := fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu_Fm
        · exact le_rfl
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hu_Fm
          rw [hk₀ k]
          exact hrim_le_dr.trans
            (TauCeti.antitone_decreasingRearrangement (Nat.le_of_lt k.2))
      let idx : Fin (m + 1) → ι := Fin.snoc idx₀ i_m
      have hinj : Function.Injective idx := by
        intro a b hab
        rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
        · simp only [idx, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hinj₀ hab)
        · simp only [idx, Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact (him_notMem (hab ▸ Finset.mem_image_of_mem idx₀ (Finset.mem_univ a'))).elim
        · simp only [idx, Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact (him_notMem (hab.symm ▸ Finset.mem_image_of_mem idx₀ (Finset.mem_univ b'))).elim
        · rfl
      refine ⟨idx, hinj, fun k ↦ ?_, fun j hj ↦ ?_⟩
      · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
        · simp [idx, hk₀ k']
        · simp [idx, hrim_dr]
      · have hj_not_Fm1 : j ∉ F_m1 := fun hmem ↦ by
          rcases Finset.mem_insert.mp hmem with rfl | hmem0
          · exact hj (Fin.last m) (by simp [idx])
          · obtain ⟨k', -, rfl⟩ := Finset.mem_image.mp hmem0
            exact hj k'.castSucc (by simp [idx])
        have hj_not_Fm : j ∉ F_m := fun h ↦ hj_not_Fm1 (Finset.mem_insert_of_mem h)
        by_contra! hlt
        set F_m2 : Finset ι := insert j F_m1
        have hFm2_card : F_m2.card = m + 2 := by
          rw [Finset.card_insert_of_notMem hj_not_Fm1, hFm1_card]
        have hFm2_ge : ∀ u ∈ F_m2, r j ≤ r u := fun u hu ↦ by
          rcases Finset.mem_insert.mp hu with rfl | hu1
          · exact le_rfl
          · exact (hj_le_rim j hj_not_Fm).trans (hFm1_ge u hu1)
        exact not_lt_of_ge (TauCeti.le_decreasingRearrangement hr_bdd hFm2_card hFm2_ge) hlt

private lemma singularSubspace_eigenvalue_and_trace {D H : Type*} [MeasurableSpace D]
    {μ : Measure D} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    {s : Set H} (b : HilbertBasis s ℂ H)
    (horth : Pairwise fun i j : s ↦
      ⟪rkhsEmbeddingCLM μ H (b i), rkhsEmbeddingCLM μ H (b j)⟫_ℂ = 0)
    (hpos : ∀ i : s, 0 < ∫ x, ‖b i x‖ ^ 2 ∂μ)
    (hsing : ∀ k : ℕ, ((rkhsEmbeddingCLM μ H).singularValue k : ℝ) =
      TauCeti.decreasingRearrangement (fun i : s ↦ √(∫ x, ‖b i x‖ ^ 2 ∂μ)) k)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_lt : (m : ℕ∞) < ENat.card s) :
    ∃ V : Submodule ℂ H,
      Module.finrank ℂ V = m ∧
      rkhsMaxEigenvalue μ ↥(Vᗮ) = ((rkhsEmbeddingCLM μ H).singularValue m : ℝ) ^ 2 ∧
      rkhsKernelTrace μ ↥(Vᗮ) - rkhsMaxEigenvalue μ ↥(Vᗮ) =
        ∑' k : {k : ℕ // m < k}, ((rkhsEmbeddingCLM μ H).singularValue k : ℝ) ^ 2 := by
  classical
  set T := rkhsEmbeddingCLM μ H
  let r : s → ℝ := fun i ↦ √(∫ x, ‖b i x‖ ^ 2 ∂μ)
  have hr_eq_norm (i : s) : r i = ‖T (b i)‖ := by
    dsimp [r]; rw [← norm_rkhsEmbeddingCLM_sq μ H (b i), Real.sqrt_sq (norm_nonneg _)]
  have hr_pos : ∀ i : s, 0 < r i := fun i ↦ Real.sqrt_pos.mpr (hpos i)
  have hr_bdd : BddAbove (Set.range r) := ⟨‖T‖, by
    rintro _ ⟨i, rfl⟩; rw [hr_eq_norm]
    simpa [b.orthonormal.1 i] using T.le_opNorm (b i)⟩
  have hsum_sq : Summable fun i : s ↦ (r i) ^ 2 := by
    have h1 := ((T.hilbertSchmidtEnergy_ne_top_iff_summable b)).mp
      (hilbertSchmidtEnergy_rkhsEmbeddingCLM_ne_top μ H b)
    exact h1.congr fun i ↦ by rw [hr_eq_norm]
  have hr_tendsto : Filter.Tendsto r Filter.cofinite (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum_sq.tendsto_cofinite_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun i ↦ Real.sqrt_sq (hr_pos i).le
  obtain ⟨idx, hinj, hidx_sv, htail_sv⟩ :=
    exists_greedy_top_finset r hr_pos hr_bdd hr_tendsto (m + 1) (Order.add_one_le_of_lt hm_lt)
  let idx_m : Fin m → s := fun k ↦ idx k.castSucc
  have hinj_m : Function.Injective idx_m := hinj.comp (Fin.castSucc_injective m)
  set F_m : Finset s := Finset.univ.image idx_m
  let V : Submodule ℂ H := Submodule.span ℂ (Set.range fun k : Fin m ↦ b (idx_m k))
  have horth_m : Orthonormal ℂ (fun k : Fin m ↦ b (idx_m k)) :=
    b.orthonormal.comp idx_m hinj_m
  have hdimV : Module.finrank ℂ V = m := by
    rw [finrank_span_eq_card horth_m.linearIndependent, Fintype.card_fin]
  have hfdV : FiniteDimensional ℂ V :=
    FiniteDimensional.of_finrank_pos (K := ℂ) (V := V) (by lia)
  have hlmax_le : rkhsMaxEigenvalue μ ↥(Vᗮ) ≤ (T.singularValue m : ℝ) ^ 2 := by
    have hop_le : ‖rkhsEmbeddingCLM μ ↥(Vᗮ)‖ ≤ (T.singularValue m : ℝ) := by
      refine (rkhsEmbeddingCLM μ ↥(Vᗮ)).opNorm_le_bound (T.singularValue m).2 fun g ↦ ?_
      refine (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (T.singularValue m).2 (norm_nonneg g)) two_ne_zero).mp ?_
      have hg_orth : ∀ i ∈ F_m, ⟪b i, (g : H)⟫_ℂ = 0 := fun i hi ↦ by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self k)) g.2
      have hnorm_g : ∑' i : s, ‖⟪b i, (g : H)⟫_ℂ‖ ^ 2 = ‖g‖ ^ 2 := by
        simpa only [Submodule.norm_coe] using b.tsum_norm_sq_inner (g : H)
      have hTg_hasSum : HasSum (fun i : s ↦ ⟪b i, (g : H)⟫_ℂ • T (b i)) (T (g : H)) :=
        ((b.hasSum_repr (g : H)).mapL T).congr_fun fun i ↦ by
          rw [b.repr_apply_apply]
          exact (T.map_smul _ _).symm
      have hTg_sq : ‖rkhsEmbeddingCLM μ ↥(Vᗮ) g‖ ^ 2 =
          ∑' i : s, ‖⟪b i, (g : H)⟫_ℂ‖ ^ 2 * (r i) ^ 2 := by
        have hcoe_eq : rkhsEmbeddingCLM μ ↥(Vᗮ) g = T (g : H) :=
          Lp.ext (rkhsEmbeddingCLM_coeFn_ae μ ↥(Vᗮ) g |>.trans
            (rkhsEmbeddingCLM_coeFn_ae μ H (g : H)).symm)
        rw [hcoe_eq]
        have hinner_sum := hTg_hasSum.mapL (innerSL ℂ (T (g : H)))
        have hterm (i : s) : ⟪T (g : H), ⟪b i, (g : H)⟫_ℂ • T (b i)⟫_ℂ =
            ((‖⟪b i, (g : H)⟫_ℂ‖ ^ 2 * (r i) ^ 2 : ℝ) : ℂ) := by
          have hbi_Tg : ⟪T (b i), T (g : H)⟫_ℂ = ⟪b i, (g : H)⟫_ℂ * ((r i : ℝ) ^ 2 : ℂ) := by
            have h2 := (hTg_hasSum.mapL (innerSL ℂ (T (b i)))).tsum_eq.symm
            rw [tsum_eq_single i] at h2
            · simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, hr_eq_norm] using h2
            · intro j hji
              simp [horth hji.symm]
          rw [inner_smul_right, ← inner_conj_symm (T (g : H)) (T (b i)), hbi_Tg,
            map_mul, map_pow, Complex.conj_ofReal, ← mul_assoc,
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
        have hre_sum : HasSum (fun i : s ↦ ‖⟪b i, (g : H)⟫_ℂ‖ ^ 2 * (r i) ^ 2)
            (‖T (g : H)‖ ^ 2) := by
          have h1 := hinner_sum.map Complex.reCLM Complex.reCLM.continuous
          change HasSum (fun i : s ↦ (⟪T (g : H), ⟪b i, (g : H)⟫_ℂ • T (b i)⟫_ℂ).re)
            (⟪T (g : H), T (g : H)⟫_ℂ).re at h1
          simp_rw [hterm, Complex.ofReal_re] at h1
          convert h1 using 1
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
        exact hre_sum.tsum_eq.symm
      have hterm_le (i : s) : ‖⟪b i, (g : H)⟫_ℂ‖ ^ 2 * (r i) ^ 2 ≤
          ‖⟪b i, (g : H)⟫_ℂ‖ ^ 2 * (T.singularValue m : ℝ) ^ 2 := by
        by_cases hi : i ∈ F_m
        · simp [hg_orth i hi]
        · have hri_le : r i ≤ (T.singularValue m : ℝ) := by
            by_cases hlast : i = idx (Fin.last m)
            · subst hlast; have h1 := hidx_sv (Fin.last m); rw [Fin.val_last, ← hsing m] at h1
              exact h1.le
            · have h2 := htail_sv i fun k hk ↦ by
                rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
                · exact hi (Finset.mem_image.mpr ⟨k', Finset.mem_univ _, hk.symm⟩)
                · exact hlast hk
              rw [← hsing (m + 1)] at h2
              exact h2.trans (by exact_mod_cast T.antitone_singularValue (Nat.le_succ m))
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hr_pos i).le hri_le 2) (sq_nonneg _)
      have hsum_coeff : Summable fun i : s ↦ ‖⟪b i, (g : H)⟫_ℂ‖ ^ 2 :=
        (b.hasSum_norm_sq_inner (g : H)).summable
      have hsum_prod : Summable fun i : s ↦ ‖⟪b i, (g : H)⟫_ℂ‖ ^ 2 * (r i) ^ 2 :=
        (hsum_coeff.mul_right (‖T‖ ^ 2)).of_nonneg_of_le
          (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun i ↦ by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr_pos i).le ?_ 2) (sq_nonneg _)
          rw [hr_eq_norm]; simpa [b.orthonormal.1 i] using T.le_opNorm (b i)
      rw [hTg_sq, mul_pow, ← hnorm_g, ← tsum_mul_left]
      exact hsum_prod.tsum_le_tsum (fun i ↦ (hterm_le i).trans_eq (mul_comm _ _))
        (hsum_coeff.mul_left _)
    rw [rkhsMaxEigenvalue_def]; exact pow_le_pow_left₀ (norm_nonneg _) hop_le 2
  have hlmax_ge : (T.singularValue m : ℝ) ^ 2 ≤ rkhsMaxEigenvalue μ ↥(Vᗮ) := by
    have him_orth : b (idx (Fin.last m)) ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
      obtain ⟨k, rfl⟩ := hv
      exact b.orthonormal.2 fun heq ↦ Fin.castSucc_ne_last k (hinj heq)
    let g_m : ↥(Vᗮ) := ⟨b (idx (Fin.last m)), him_orth⟩
    have hgm_norm : ‖g_m‖ = 1 := by
      change ‖(g_m : H)‖ = 1; exact b.orthonormal.1 _
    have h1 := integral_norm_sq_le_rkhsMaxEigenvalue_mul μ ↥(Vᗮ) g_m
    rw [hgm_norm, one_pow, mul_one] at h1
    have h2 : ∫ x, ‖g_m x‖ ^ 2 ∂μ = (T.singularValue m : ℝ) ^ 2 := by
      change ∫ x, ‖b (idx (Fin.last m)) x‖ ^ 2 ∂μ = (T.singularValue m : ℝ) ^ 2
      have h3 := hidx_sv (Fin.last m); rw [Fin.val_last, ← hsing m] at h3
      rw [← h3]; exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
    exact h2.symm.trans_le h1
  have hlmax_eq : rkhsMaxEigenvalue μ ↥(Vᗮ) = (T.singularValue m : ℝ) ^ 2 :=
    le_antisymm hlmax_le hlmax_ge
  let bV_fn : Fin m → ↥V := fun k ↦ ⟨b (idx_m k), Submodule.subset_span (Set.mem_range_self k)⟩
  have hon_bV : Orthonormal ℂ bV_fn := horth_m
  have hbV_span : ⊤ ≤ Submodule.span ℂ (Set.range bV_fn) := by
    intro v _
    suffices h : ∀ u : H, u ∈ Submodule.span ℂ (Set.range fun k : Fin m ↦ b (idx_m k)) →
        ∀ hu : u ∈ V, (⟨u, hu⟩ : ↥V) ∈ Submodule.span ℂ (Set.range bV_fn) from h v.1 v.2 v.2
    intro u hu
    refine Submodule.span_induction (fun w hw _ ↦ ?_) (fun _ ↦ Submodule.zero_mem _)
      (fun x y hx hy ihx ihy hxy ↦ Submodule.add_mem _ (ihx hx) (ihy hy))
      (fun c x hx ihx hcx ↦ Submodule.smul_mem _ c (ihx hx)) hu
    obtain ⟨k, rfl⟩ := hw; exact Submodule.subset_span (Set.mem_range_self k)
  let bV : HilbertBasis (Fin m) ℂ ↥V :=
    (OrthonormalBasis.mk (𝕜 := ℂ) (v := bV_fn) hon_bV hbV_span).toHilbertBasis
  have htr_V : rkhsKernelTrace μ ↥V = ∑ k ∈ Finset.range m, (T.singularValue k : ℝ) ^ 2 := by
    rw [← tsum_integral_norm_sq_eq_rkhsKernelTrace μ ↥V bV, tsum_fintype,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ (T.singularValue k : ℝ) ^ 2) m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbVk : bV k = bV_fn k :=
      congrFun ((OrthonormalBasis.coe_toHilbertBasis _).trans
        (OrthonormalBasis.coe_mk hon_bV hbV_span)) k
    have h1 : ∫ x, ‖bV k x‖ ^ 2 ∂μ = (r (idx_m k)) ^ 2 := by
      change ∫ x, ‖(bV k : ↥V) x‖ ^ 2 ∂μ = (r (idx k.castSucc)) ^ 2
      rw [hbVk]; exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
    have h2 := hidx_sv k.castSucc
    rw [Fin.val_castSucc, ← hsing k.1] at h2
    rw [h1, h2]
  have htr_split : rkhsKernelTrace μ H =
      (∑ k ∈ Finset.range m, (T.singularValue k : ℝ) ^ 2) +
        (T.singularValue m : ℝ) ^ 2 +
        ∑' k : {k : ℕ // m < k}, (T.singularValue k : ℝ) ^ 2 := by
    have hts := (tsum_singularValue_sq_rkhsEmbeddingCLM μ H).symm
    rw [← (summable_singularValue_sq_rkhsEmbeddingCLM μ H).sum_add_tsum_nat_add (m + 1),
      Finset.sum_range_succ, add_assoc] at hts
    let e_tail : ℕ ≃ {k : ℕ // m < k} :=
      { toFun := fun j ↦ ⟨j + (m + 1), by omega⟩
        invFun := fun k ↦ k.1 - (m + 1)
        left_inv := fun j ↦ by simp
        right_inv := fun k ↦ Subtype.ext (by dsimp only; have := k.2; omega) }
    have htail : (∑' j : ℕ, ((rkhsEmbeddingCLM μ H).singularValue (j + (m + 1)) : ℝ) ^ 2) =
        ∑' k : {k : ℕ // m < k}, (T.singularValue k.1 : ℝ) ^ 2 :=
      e_tail.tsum_eq fun k : {k : ℕ // m < k} ↦ (T.singularValue k.1 : ℝ) ^ 2
    change rkhsKernelTrace μ H = _ at hts
    rw [hts, htail]; dsimp only [T]; ring
  have hadd := rkhsKernelTrace_orthogonal_add μ H V
  refine ⟨V, hdimV, hlmax_eq, ?_⟩
  linarith [htr_V, htr_split, hadd]

private lemma norm_rkhsEmbeddingCLM_sub_wls {D H : Type*} [MeasurableSpace D] {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    (V : Submodule ℂ H) {m n : ℕ} (hdim : Module.finrank ℂ V = m)
    (x : Fin n → D) (w : Fin n → ℝ) :
    let V_fun := V.map (rkhsCoeLinearMap D H)
    ∃ φ : Fin n → Lp ℂ 2 μ, ∀ f : H,
      let fTilde := weightedLeastSquares V_fun x w (fun i ↦ f (x i))
      ‖rkhsEmbeddingCLM μ H f - ∑ i : Fin n, f (x i) • φ i‖ =
        lpNorm (fun d ↦ f d - fTilde d) 2 μ := by
  intro V_fun
  obtain ⟨_, hV_l2, _⟩ := subspaceFun_finrank_and_l2 (μ := μ) V hdim
  obtain ⟨φ_fn, hφ_mem, hφ_exp⟩ := exists_basis_weightedLeastSquares V_fun x w
  let φ : Fin n → Lp ℂ 2 μ := fun i ↦ (hV_l2 (φ_fn i) (hφ_mem i)).toLp (φ_fn i)
  refine ⟨φ, fun f ↦ ?_⟩
  intro fTilde
  have hae : (⇑(rkhsEmbeddingCLM μ H f - ∑ i : Fin n, f (x i) • φ i) : D → ℂ) =ᵐ[μ]
      fun d ↦ f d - fTilde d := by
    have hsum_ae : (⇑(∑ i : Fin n, f (x i) • φ i) : D → ℂ) =ᵐ[μ] ∑ i : Fin n, f (x i) • φ_fn i := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 μ
      | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (f (x a) • φ a) (∑ i ∈ S, f (x i) • φ i),
            Lp.coeFn_smul (f (x a)) (φ a),
            (hV_l2 (φ_fn a) (hφ_mem a)).coeFn_toLp, ih] with d hd1 hd2 hd3 hd4
          simp only [Pi.add_apply, Pi.smul_apply, hd1, hd2, hd3, hd4, φ]
    filter_upwards [Lp.coeFn_sub (rkhsEmbeddingCLM μ H f) (∑ i : Fin n, f (x i) • φ i),
      rkhsEmbeddingCLM_coeFn_ae μ H f, hsum_ae] with d hd1 hd2 hd3
    have hexp := congrFun (hφ_exp (fun i ↦ f (x i))) d
    simp only [Pi.sub_apply, hd1, hd2, hd3, fTilde, hexp]
  rw [Lp.norm_def, eLpNorm_congr_ae hae, toReal_eLpNorm]

private lemma sqrt_div_lt_one_of_lt {m n : ℕ} (hmn : m < n) : √((m : ℝ) / n) < 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc √((m : ℝ) / n) < √1 :=
        Real.sqrt_lt_sqrt (div_nonneg (Nat.cast_nonneg m) hn_pos.le)
          ((div_lt_one hn_pos).mpr (by exact_mod_cast hmn))
    _ = 1 := Real.sqrt_one

private lemma plainLeastSquares_error_of_discretization {D : Type*} [Nonempty D]
    {V : Submodule ℂ (D → ℂ)} {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n)
    {x : Fin k → D} {r A : ℝ} (hr : r < 1) (hA : 0 ≤ A)
    (hinj : ∀ u ∈ V, (∀ i : Fin k, u (x i) = 0) → u = 0)
    (N : (D → ℂ) → ℝ)
    (hN_tri : ∀ {u v : D → ℂ}, Memℓp u ∞ → v ∈ V → N (u - v) ≤ N u + N v)
    (hN_sup : ∀ {u : D → ℂ}, Memℓp u ∞ → N u ≤ supNorm u)
    (hN_disc : ∀ u ∈ V, (1 - r) * N u ≤ A * √(((1 : ℝ) / n) * ∑ i : Fin k, ‖u (x i)‖ ^ 2))
    {f : D → ℂ} (hf : Memℓp f ∞) (e : Fin k → ℂ)
    {g : D → ℂ} (hgV : g ∈ V) (hg_bdd : Memℓp g ∞) [FiniteDimensional ℂ V] :
    let fTilde := weightedLeastSquares V x (fun _ ↦ 1) (fun i ↦ f (x i) + e i)
    N (fun d ↦ f d - fTilde d) ≤
      (1 + √((k : ℝ) / n) * (A / (1 - r))) * (supNorm (f - g) + ⨆ i : Fin k, ‖e i‖) := by
  intro fTilde
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr_sub_pos : 0 < 1 - r := sub_pos.mpr hr
  have hw_pos : ∀ _ : Fin k, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have hbdd_e : BddAbove (Set.range fun i : Fin k ↦ ‖e i‖) := (Set.finite_range _).bddAbove
  set M_e : ℝ := ⨆ i : Fin k, ‖e i‖
  have hMe_nn : 0 ≤ M_e :=
    (norm_nonneg (e (Classical.arbitrary (Fin k)))).trans (le_ciSup hbdd_e _)
  let h : D → ℂ := f - g
  have hh_bdd : Memℓp h ∞ := hf.sub hg_bdd
  let hTilde := weightedLeastSquares V x (fun _ ↦ 1) (fun i ↦ h (x i) + e i)
  have hTilde_mem : hTilde ∈ V := weightedLeastSquares_mem V x _ _
  have hy_split : (fun i : Fin k ↦ f (x i) + e i) =
      (fun i : Fin k ↦ g (x i)) + fun i : Fin k ↦ h (x i) + e i := by
    ext i; dsimp [h]; ring
  have hfTilde_eq : fTilde = g + hTilde := by
    dsimp only [fTilde, hTilde]
    rw [hy_split, weightedLeastSquares_add, weightedLeastSquares_eval_self hw_pos hinj hgV]
  have hdiff_eq : (fun d : D ↦ f d - fTilde d) = h - hTilde := by
    ext d; dsimp [h]; rw [hfTilde_eq]; simp; ring
  have hTilde_wls : ∑ i : Fin k, ‖hTilde (x i)‖ ^ 2 ≤ ∑ i : Fin k, ‖h (x i) + e i‖ ^ 2 := by
    simpa only [one_mul] using sum_weighted_sq_weightedLeastSquares_le (V := V) (x := x)
      (w := fun _ ↦ (1 : ℝ)) hw_pos hinj (fun i ↦ h (x i) + e i)
  have hsqrt_bound : √(((1 : ℝ) / n) * ∑ i : Fin k, ‖hTilde (x i)‖ ^ 2) ≤
      √((k : ℝ) / n) * (supNorm h + M_e) :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hTilde_wls (one_div_pos.mpr hn_pos).le)).trans
      (sum_sup_add_noise_sq_le hk hn hh_bdd x e)
  have hTilde_norm : N hTilde ≤ √((k : ℝ) / n) * (A / (1 - r)) * (supNorm h + M_e) := by
    have hprod : (1 - r) * N hTilde ≤
        (1 - r) * (√((k : ℝ) / n) * (A / (1 - r)) * (supNorm h + M_e)) :=
      ((hN_disc hTilde hTilde_mem).trans
        (mul_le_mul_of_nonneg_left hsqrt_bound hA)).trans_eq (by field_simp [hr_sub_pos.ne'])
    exact le_of_mul_le_mul_left hprod hr_sub_pos
  calc N (fun d ↦ f d - fTilde d)
      ≤ N h + N hTilde := by rw [hdiff_eq]; exact hN_tri hh_bdd hTilde_mem
    _ ≤ supNorm h + √((k : ℝ) / n) * (A / (1 - r)) * (supNorm h + M_e) :=
        add_le_add (hN_sup hh_bdd) hTilde_norm
    _ ≤ (supNorm h + M_e) + √((k : ℝ) / n) * (A / (1 - r)) * (supNorm h + M_e) := by linarith
    _ = (1 + √((k : ℝ) / n) * (A / (1 - r))) * (supNorm (f - g) + M_e) := by ring

private lemma ciInf_add_le_of_forall {ι : Type*} [Nonempty ι] {f : ι → ℝ} {a C M : ℝ}
    (hC : 0 < C) (h : ∀ i : ι, a ≤ C * (f i + M)) :
    a ≤ C * ((⨅ i : ι, f i) + M) := by
  have hinf : a / C - M ≤ ⨅ i : ι, f i := le_ciInf fun i ↦ by
    have hi := (div_le_iff₀ hC).mpr ((h i).trans_eq (mul_comm C _))
    linarith
  exact ((div_le_iff₀ hC).mp (sub_le_iff_le_add.mp hinf)).trans_eq (mul_comm _ _)

private lemma rkhs_wls_exact_bound {D H : Type*} [MeasurableSpace D] {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] {n : ℕ}
    {x : Fin n → D} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {r s : ℝ} (hr : r < 1)
    (hlow : ∀ u ∈ V.map (rkhsCoeLinearMap D H),
      (1 - r) * lpNorm u 2 μ ≤ √(∑ i : Fin n, w i * ‖u (x i)‖ ^ 2))
    (hup : ∀ g : ↥(Vᗮ),
      √(∑ i : Fin n, w i * ‖g (x i)‖ ^ 2) ≤ (1 + s) * √(rkhsMaxEigenvalue μ ↥(Vᗮ)) * ‖g‖)
    (hinj : ∀ u ∈ V.map (rkhsCoeLinearMap D H), (∀ i : Fin n, u (x i) = 0) → u = 0)
    (f : H) :
    let V_fun := V.map (rkhsCoeLinearMap D H)
    let lam_m := rkhsMaxEigenvalue μ ↥(Vᗮ)
    let fHat := weightedLeastSquares V_fun x w (fun i ↦ f (x i))
    lpNorm (fun d ↦ f d - fHat d) 2 μ ≤
      (1 + (1 + s) / (1 - r)) * √lam_m * ‖f - (V.orthogonalProjectionOnto f : H)‖ := by
  intro V_fun lam_m fHat
  have hr_sub_pos : 0 < 1 - r := sub_pos.mpr hr
  let p_f : V := V.orthogonalProjectionOnto f
  let g : H := f - (p_f : H)
  let g_sub : ↥(Vᗮ) := ⟨g, V.sub_starProjection_mem_orthogonal f⟩
  let gTilde := weightedLeastSquares V_fun x w (fun i ↦ g (x i))
  have hpf_mem : (⇑(p_f : H) : D → ℂ) ∈ V_fun := ⟨p_f, p_f.2, rfl⟩
  have hfg_samples : (fun i : Fin n ↦ f (x i)) =
      (fun i : Fin n ↦ (p_f : H) (x i)) + fun i : Fin n ↦ g (x i) := by
    ext i; have hsplit : f = (p_f : H) + g := by simp [g]
    rw [Pi.add_apply, hsplit, RKHS.coe_add, Pi.add_apply]
  have hfHat_eq : fHat = (⇑(p_f : H) : D → ℂ) + gTilde := by
    dsimp only [fHat, gTilde]
    rw [hfg_samples, weightedLeastSquares_add, weightedLeastSquares_eval_self hw hinj hpf_mem]
  have hdiff_eq : (fun d : D ↦ f d - fHat d) = (⇑g : D → ℂ) - gTilde := by
    ext d; have hsplit : f = (p_f : H) + g := by simp [g]
    rw [hfHat_eq, hsplit, RKHS.coe_add, Pi.add_apply, Pi.add_apply, Pi.sub_apply]; ring
  have hg_norm_le : lpNorm (⇑g) 2 μ ≤ √lam_m * ‖g‖ := by
    have h1 : lpNorm (⇑g) 2 μ = ‖rkhsEmbeddingCLM μ ↥(Vᗮ) g_sub‖ := by
      rw [rkhsEmbeddingCLM_apply, Lp.norm_toLp, toReal_eLpNorm]; rfl
    have hcoe_norm : ‖g_sub‖ = ‖g‖ := rfl
    calc lpNorm (⇑g) 2 μ = ‖rkhsEmbeddingCLM μ ↥(Vᗮ) g_sub‖ := h1
      _ ≤ ‖rkhsEmbeddingCLM μ ↥(Vᗮ)‖ * ‖g_sub‖ := (rkhsEmbeddingCLM μ ↥(Vᗮ)).le_opNorm g_sub
      _ = √lam_m * ‖g‖ := by
          dsimp only [lam_m]
          rw [rkhsMaxEigenvalue_def, Real.sqrt_sq (norm_nonneg _), hcoe_norm]
  have hgTilde_norm_le : lpNorm gTilde 2 μ ≤ ((1 + s) / (1 - r)) * √lam_m * ‖g‖ := by
    have h1 := hlow gTilde (weightedLeastSquares_mem V_fun x w _)
    have h2 : √(∑ i : Fin n, w i * ‖gTilde (x i)‖ ^ 2) ≤ √(∑ i : Fin n, w i * ‖g (x i)‖ ^ 2) :=
      Real.sqrt_le_sqrt (sum_weighted_sq_weightedLeastSquares_le hw hinj _)
    have h3 : √(∑ i : Fin n, w i * ‖g (x i)‖ ^ 2) ≤ (1 + s) * √lam_m * ‖g‖ := hup g_sub
    have hprod : (1 - r) * lpNorm gTilde 2 μ ≤ (1 - r) * (((1 + s) / (1 - r)) * √lam_m * ‖g‖) :=
      (h1.trans (h2.trans h3)).trans_eq (by field_simp [hr_sub_pos.ne'])
    exact le_of_mul_le_mul_left hprod hr_sub_pos
  calc lpNorm (fun d ↦ f d - fHat d) 2 μ
      ≤ lpNorm (⇑g) 2 μ + lpNorm gTilde 2 μ := by
        rw [hdiff_eq]; exact lpNorm_sub_le (IsTraceClassEmbeddedRKHS.memLp_two g) one_le_two
    _ ≤ √lam_m * ‖g‖ + ((1 + s) / (1 - r)) * √lam_m * ‖g‖ := add_le_add hg_norm_le hgTilde_norm_le
    _ = (1 + (1 + s) / (1 - r)) * √lam_m * ‖f - (V.orthogonalProjectionOnto f : H)‖ := by
        dsimp only [g, p_f]; ring

end Helpers

/-! ### Noise-free weighted least-squares recovery (`Corollary 10`) -/

section NoiseFreeRecovery

/-- Noise-free weighted least-squares recovery bound (`CDKU.tex`, Corollary 10) for an
$m$-dimensional subspace $V \subset H$ with $1 \le m \le n$: there exist sample points
$x_1, \dots, x_n \in D$ and positive weights $w_1, \dots, w_n > 0$ such that for all $f \in H$,
the weighted least-squares approximant $\tilde f \in V$ satisfies
$\|f - \tilde f\|_{L_2(\mu)} \le \left(1 + \frac{1 + s}{1 - r}\right) \sqrt{\lambda_m}
\|f - P_V f\|_H$. -/
theorem rkhs_weightedLeastSquares_recovery {D H : Type*} [MeasurableSpace D] {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    (V : Submodule ℂ H) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdim : Module.finrank ℂ V = m) :
    have : FiniteDimensional ℂ V :=
      FiniteDimensional.of_finrank_pos (K := ℂ) (V := V) (by lia)
    let V_fun := V.map (rkhsCoeLinearMap D H)
    let lam_m := rkhsMaxEigenvalue μ ↥(Vᗮ)
    let r := √(((m : ℝ) - 1) / n)
    let s := √((rkhsKernelTrace μ ↥(Vᗮ) - lam_m) / ((n : ℝ) * lam_m))
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧
      ∀ f : H,
        let fTilde := weightedLeastSquares V_fun x w (fun i ↦ f (x i))
        lpNorm (fun d ↦ f d - fTilde d) 2 μ ≤
          (1 + (1 + s) / (1 - r)) * √lam_m * ‖f - (V.orthogonalProjectionOnto f : H)‖ := by
  intro hfdV V_fun lam_m r s
  obtain ⟨hdim_fun, hV_l2, hV_inj⟩ := subspaceFun_finrank_and_l2 (μ := μ) V hdim
  obtain ⟨x, w, hw, hlow, hup⟩ :=
    rkhs_norm_discretization (μ := μ) (H := ↥(Vᗮ)) hm hmn hdim_fun hV_l2 hV_inj
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hm.trans hmn)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn_r : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hr_lt_one : r < 1 :=
    (Real.sqrt_lt_sqrt (div_nonneg (by linarith) hn_pos.le)
      ((div_lt_one hn_pos).mpr (by linarith))).trans_eq Real.sqrt_one
  have hinj_sample : ∀ u ∈ V_fun, (∀ i : Fin n, u (x i) = 0) → u = 0 :=
    sample_injective_of_lower_bound hr_lt_one hlow hV_l2 hV_inj
  have hs_eq : √((rkhsEffectiveDim μ ↥(Vᗮ) - 1) / n) = s := by
    by_cases hnt : Nontrivial ↥(Vᗮ)
    · have hlpos : 0 < lam_m := @rkhsMaxEigenvalue_pos D _ μ ↥(Vᗮ) _ _ _ _ _ hnt
      dsimp only [s, lam_m]
      rw [@rkhsEffectiveDim_of_nontrivial D _ μ ↥(Vᗮ) _ _ _ _ _ hnt]
      have hlpos' : 0 < rkhsMaxEigenvalue μ ↥(Vᗮ) := hlpos
      congr 1
      calc (rkhsKernelTrace μ ↥(Vᗮ) / rkhsMaxEigenvalue μ ↥(Vᗮ) - 1) / (n : ℝ)
          = ((rkhsKernelTrace μ ↥(Vᗮ) - rkhsMaxEigenvalue μ ↥(Vᗮ)) /
              rkhsMaxEigenvalue μ ↥(Vᗮ)) / (n : ℝ) := by
            field_simp [hlpos'.ne']
        _ = (rkhsKernelTrace μ ↥(Vᗮ) - rkhsMaxEigenvalue μ ↥(Vᗮ)) /
              ((n : ℝ) * rkhsMaxEigenvalue μ ↥(Vᗮ)) := by
            rw [div_div, mul_comm (rkhsMaxEigenvalue μ ↥(Vᗮ)) (n : ℝ)]
    · have hsub : Subsingleton ↥(Vᗮ) := not_nontrivial_iff_subsingleton.mp hnt
      have hl0 : lam_m = 0 :=
        @rkhsMaxEigenvalue_eq_zero_of_subsingleton D _ μ ↥(Vᗮ) _ _ _ _ _ hsub
      dsimp only [s]
      rw [@rkhsEffectiveDim_of_subsingleton D _ μ ↥(Vᗮ) _ _ _ _ _ hsub, hl0,
        zero_sub, mul_zero, div_zero, Real.sqrt_zero]
      exact Real.sqrt_eq_zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn_pos.le)
  refine ⟨x, w, hw, fun f ↦ ?_⟩
  exact rkhs_wls_exact_bound V hw hr_lt_one hlow (fun g ↦ (hup g).trans_eq (by rw [hs_eq]))
    hinj_sample f

/-- Zero-dimensional case ($m = 0$, $V = \bot$) of noise-free weighted least-squares recovery. -/
theorem rkhs_weightedLeastSquares_recovery_zero {D H : Type*} [MeasurableSpace D] {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    (n : ℕ) (x : Fin n → D) (w : Fin n → ℝ) (f : H) :
    let fTilde := weightedLeastSquares (⊥ : Submodule ℂ (D → ℂ)) x w (fun i ↦ f (x i))
    lpNorm (fun d ↦ f d - fTilde d) 2 μ ≤ √(rkhsMaxEigenvalue μ H) * ‖f‖ := by
  intro fTilde
  have hfTilde0 : fTilde = 0 := by
    have hm := weightedLeastSquares_mem (⊥ : Submodule ℂ (D → ℂ)) x w (fun i ↦ f (x i))
    rwa [Submodule.mem_bot] at hm
  have hdiff : (fun d : D ↦ f d - fTilde d) = ⇑f := by ext d; simp [hfTilde0]
  rw [hdiff]
  have h1 : lpNorm (⇑f) 2 μ = ‖rkhsEmbeddingCLM μ H f‖ := by
    rw [rkhsEmbeddingCLM_apply, Lp.norm_toLp, toReal_eLpNorm]
  rw [h1, rkhsMaxEigenvalue_def, Real.sqrt_sq (norm_nonneg _)]
  exact (rkhsEmbeddingCLM μ H).le_opNorm f

end NoiseFreeRecovery

/-! ### Noisy weighted least-squares recovery & augmented space (`Corollary 11`) -/

section NoisyRecovery

/-- If a closed subspace $V \subset H$ contains the Riesz representer of integration against $\mu$,
then every function in the orthogonal complement $V^\perp$ has zero integral. -/
theorem integral_eq_zero_of_rieszIntegralRep_mem {D H : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    {V : Submodule ℂ H} (hh : rieszIntegralRep μ H ∈ V) (g : ↥(Vᗮ)) :
    ∫ x, (g x : ℂ) ∂μ = 0 := by
  change ∫ x, (g : H) x ∂μ = 0
  rw [← inner_rieszIntegralRep_left μ H (g : H)]
  exact Submodule.inner_right_of_mem_orthogonal hh g.2

/-- Noisy weighted least-squares recovery bound (`CDKU.tex`, Corollary 11) on a probability space
$(D, \mu)$: when $V \subset H$ has dimension $m$ ($1 \le m \le n$) and contains the Riesz
representer $\int_D K(x, \cdot)\,d\mu(x)$, there exist sample points $x_1, \dots, x_n \in D$ and
positive weights $w_1, \dots, w_n > 0$ such that for all $f \in H$ and noise $e \in \mathbb{C}^n$,
$\|f - \tilde f\|_{L_2(\mu)} \le \frac{1 + \tilde s}{1 - r}\left(2 \sqrt{\lambda_m}
\|f - P_V f\|_H + \sup_i |e_i|\right)$. -/
theorem rkhs_noisy_weightedLeastSquares_recovery {D H : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    (V : Submodule ℂ H) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdim : Module.finrank ℂ V = m) (hh_mem : rieszIntegralRep μ H ∈ V) :
    have : FiniteDimensional ℂ V :=
      FiniteDimensional.of_finrank_pos (K := ℂ) (V := V) (by lia)
    let V_fun := V.map (rkhsCoeLinearMap D H)
    let lam_m := rkhsMaxEigenvalue μ ↥(Vᗮ)
    let r := √(((m : ℝ) - 1) / n)
    let sTilde := √(rkhsKernelTrace μ ↥(Vᗮ) / ((n : ℝ) * lam_m))
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧
      ∀ (f : H) (e : Fin n → ℂ),
        let fTilde := weightedLeastSquares V_fun x w (fun i ↦ f (x i) + e i)
        lpNorm (fun d ↦ f d - fTilde d) 2 μ ≤
          ((1 + sTilde) / (1 - r)) *
            (2 * √lam_m * ‖f - (V.orthogonalProjectionOnto f : H)‖ + ⨆ i : Fin n, ‖e i‖) := by
  intro hfdV V_fun lam_m r sTilde
  obtain ⟨hdim_fun, hV_l2, hV_inj⟩ := subspaceFun_finrank_and_l2 (μ := μ) V hdim
  obtain ⟨x, w, hw, hlow, hup, hw_sum⟩ :=
    rkhs_norm_discretization_weight_control (μ := μ) (H := ↥(Vᗮ))
      (integral_eq_zero_of_rieszIntegralRep_mem hh_mem) hm hmn hdim_fun hV_l2 hV_inj
  have hn_pos_nat : 1 ≤ n := hm.trans hmn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos_nat
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn_r : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hr_lt_one : r < 1 :=
    (Real.sqrt_lt_sqrt (div_nonneg (by linarith) hn_pos.le)
      ((div_lt_one hn_pos).mpr (by linarith))).trans_eq Real.sqrt_one
  have hr_sub_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hinj_sample : ∀ u ∈ V_fun, (∀ i : Fin n, u (x i) = 0) → u = 0 :=
    sample_injective_of_lower_bound hr_lt_one hlow hV_l2 hV_inj
  have hs_eq : √(rkhsEffectiveDim μ ↥(Vᗮ) / n) = sTilde := by
    by_cases hnt : Nontrivial ↥(Vᗮ)
    · have hlpos : 0 < lam_m := @rkhsMaxEigenvalue_pos D _ μ ↥(Vᗮ) _ _ _ _ _ hnt
      dsimp only [sTilde, lam_m]
      rw [@rkhsEffectiveDim_of_nontrivial D _ μ ↥(Vᗮ) _ _ _ _ _ hnt, div_div, mul_comm]
    · have hsub : Subsingleton ↥(Vᗮ) := not_nontrivial_iff_subsingleton.mp hnt
      have hl0 : lam_m = 0 :=
        @rkhsMaxEigenvalue_eq_zero_of_subsingleton D _ μ ↥(Vᗮ) _ _ _ _ _ hsub
      dsimp only [sTilde]
      rw [@rkhsEffectiveDim_of_subsingleton D _ μ ↥(Vᗮ) _ _ _ _ _ hsub, hl0]; simp
  refine ⟨x, w, hw, fun f e ↦ ?_⟩
  intro fTilde
  let fHat := weightedLeastSquares V_fun x w (fun i ↦ f (x i))
  let eHat := weightedLeastSquares V_fun x w e
  have hfTilde_eq : fTilde = fHat + eHat := by
    have hy : (fun i : Fin n ↦ f (x i) + e i) = (fun i : Fin n ↦ f (x i)) + e := rfl
    dsimp only [fTilde, fHat, eHat]; rw [hy, weightedLeastSquares_add]
  have hdiff_total : (fun d : D ↦ f d - fTilde d) = (fun d : D ↦ f d - fHat d) - eHat := by
    ext d; rw [hfTilde_eq, Pi.add_apply, Pi.sub_apply]; ring
  have hfg_l2 : MemLp (fun d : D ↦ f d - fHat d) 2 μ :=
    (IsTraceClassEmbeddedRKHS.memLp_two f).sub (hV_l2 fHat (weightedLeastSquares_mem V_fun x w _))
  have hfHat_base := rkhs_wls_exact_bound V hw hr_lt_one hlow
    (fun g ↦ (hup g).trans_eq (by rw [hs_eq])) hinj_sample f
  dsimp only at hfHat_base
  have hsTilde_nn : 0 ≤ sTilde := Real.sqrt_nonneg _
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hconst : 1 + (1 + sTilde) / (1 - r) ≤ 2 * ((1 + sTilde) / (1 - r)) := by
    have h1_le : 1 ≤ (1 + sTilde) / (1 - r) := by rw [one_le_div hr_sub_pos]; linarith
    linarith [hsTilde_nn, hr_nn]
  have hfHat_err : lpNorm (fun d ↦ f d - fHat d) 2 μ ≤
      ((1 + sTilde) / (1 - r)) * (2 * √lam_m * ‖f - (V.orthogonalProjectionOnto f : H)‖) := by
    calc lpNorm (fun d ↦ f d - fHat d) 2 μ
        ≤ (1 + (1 + sTilde) / (1 - r)) * √lam_m * ‖f - (V.orthogonalProjectionOnto f : H)‖ :=
          hfHat_base
      _ ≤ (2 * ((1 + sTilde) / (1 - r))) * (√lam_m * ‖f - (V.orthogonalProjectionOnto f : H)‖) :=
        by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hconst
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = ((1 + sTilde) / (1 - r)) * (2 * √lam_m * ‖f - (V.orthogonalProjectionOnto f : H)‖) :=
        by ring
  have heHat_err : lpNorm eHat 2 μ ≤ ((1 + sTilde) / (1 - r)) * ⨆ i : Fin n, ‖e i‖ := by
    have hbdd : BddAbove (Set.range fun i : Fin n ↦ ‖e i‖) := (Set.finite_range _).bddAbove
    set M_e : ℝ := ⨆ i : Fin n, ‖e i‖
    have hMe_nn : 0 ≤ M_e :=
      (norm_nonneg (e (Classical.arbitrary (Fin n)))).trans (le_ciSup hbdd _)
    have hsum_e : ∑ i : Fin n, w i * ‖e i‖ ^ 2 ≤ (1 + sTilde) ^ 2 * M_e ^ 2 := by
      calc ∑ i : Fin n, w i * ‖e i‖ ^ 2
          ≤ ∑ i : Fin n, w i * M_e ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (le_ciSup hbdd i) 2) (hw i).le
        _ = (∑ i : Fin n, w i) * M_e ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 + sTilde) ^ 2 * M_e ^ 2 := by
            rw [← hs_eq]; exact mul_le_mul_of_nonneg_right hw_sum (sq_nonneg _)
    have h2 : √(∑ i : Fin n, w i * ‖eHat (x i)‖ ^ 2) ≤ (1 + sTilde) * M_e :=
      ((Real.sqrt_le_sqrt (sum_weighted_sq_weightedLeastSquares_le hw hinj_sample e)).trans
        (Real.sqrt_le_sqrt hsum_e)).trans_eq
          (by rw [← mul_pow]; exact Real.sqrt_sq (mul_nonneg (by positivity) hMe_nn))
    have hprod : (1 - r) * lpNorm eHat 2 μ ≤ (1 - r) * (((1 + sTilde) / (1 - r)) * M_e) :=
      ((hlow eHat (weightedLeastSquares_mem V_fun x w _)).trans h2).trans_eq
        (by field_simp [hr_sub_pos.ne'])
    exact le_of_mul_le_mul_left hprod hr_sub_pos
  calc lpNorm (fun d ↦ f d - fTilde d) 2 μ
      ≤ lpNorm (fun d ↦ f d - fHat d) 2 μ + lpNorm eHat 2 μ := by
        rw [hdiff_total]; exact lpNorm_sub_le hfg_l2 one_le_two
    _ ≤ ((1 + sTilde) / (1 - r)) * (2 * √lam_m * ‖f - (V.orthogonalProjectionOnto f : H)‖) +
          ((1 + sTilde) / (1 - r)) * ⨆ i : Fin n, ‖e i‖ := add_le_add hfHat_err heHat_err
    _ = ((1 + sTilde) / (1 - r)) *
          (2 * √lam_m * ‖f - (V.orthogonalProjectionOnto f : H)‖ + ⨆ i : Fin n, ‖e i‖) := by ring

private lemma finrank_sup_span_singleton_le {H : Type*} [AddCommGroup H] [Module ℂ H]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (h : H) :
    Module.finrank ℂ ↥(V ⊔ Submodule.span ℂ {h}) ≤ Module.finrank ℂ ↥V + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℂ {h})
  have h2 : Module.finrank ℂ ↥(Submodule.span ℂ {h}) ≤ 1 := by
    by_cases hh0 : h = 0
    · subst hh0; rw [Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · rw [finrank_span_singleton hh0]
  omega

/-- Augmented-space noisy weighted least-squares recovery (`CDKU.tex`, lines 558–565): for any
finite-dimensional subspace $V \subset H$ of dimension $m$, forming
$\widetilde V := V \sqcup \mathrm{span}\{h\}$ with $h = \int_D K(x, \cdot)\,d\mu(x)$ yields
$m' := \dim \widetilde V \le m + 1$ and $r' = \sqrt{(m' - 1) / n} \le \sqrt{m / n}$, so
noisy least squares on $\widetilde V$ succeeds for all $n \ge m'$ (when $1 \le m'$). -/
theorem rkhs_noisy_weightedLeastSquares_recovery_augmented {D H : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] {m n : ℕ}
    (hdim : Module.finrank ℂ V = m)
    (hm'_pos : 1 ≤ Module.finrank ℂ ↥(V ⊔ Submodule.span ℂ {rieszIntegralRep μ H}))
    (hmn' : Module.finrank ℂ ↥(V ⊔ Submodule.span ℂ {rieszIntegralRep μ H}) ≤ n) :
    let Vtilde := V ⊔ Submodule.span ℂ {rieszIntegralRep μ H}
    let m' := Module.finrank ℂ Vtilde
    let Vtilde_fun := Vtilde.map (rkhsCoeLinearMap D H)
    let lam_m' := rkhsMaxEigenvalue μ ↥(Vtildeᗮ)
    let r' := √(((m' : ℝ) - 1) / n)
    let sTilde' := √(rkhsKernelTrace μ ↥(Vtildeᗮ) / ((n : ℝ) * lam_m'))
    m' ≤ m + 1 ∧
      r' ≤ √((m : ℝ) / n) ∧
      ∃ (x : Fin n → D) (w : Fin n → ℝ),
        (∀ i, 0 < w i) ∧
        ∀ (f : H) (e : Fin n → ℂ),
          let fTilde := weightedLeastSquares Vtilde_fun x w (fun i ↦ f (x i) + e i)
          lpNorm (fun d ↦ f d - fTilde d) 2 μ ≤
            ((1 + sTilde') / (1 - r')) *
              (2 * √lam_m' * ‖f - (Vtilde.orthogonalProjectionOnto f : H)‖ +
                ⨆ i : Fin n, ‖e i‖) := by
  intro Vtilde m' Vtilde_fun lam_m' r' sTilde'
  have hm'_le : m' ≤ m + 1 := hdim ▸ finrank_sup_span_singleton_le V (rieszIntegralRep μ H)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hm'_pos.trans hmn')
  have hr'_le : r' ≤ √((m : ℝ) / n) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hn_pos.le)
    have hm'_real : (m' : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hm'_le
    linarith
  have hh_mem : rieszIntegralRep μ H ∈ Vtilde :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  refine ⟨hm'_le, hr'_le, ?_⟩
  exact rkhs_noisy_weightedLeastSquares_recovery Vtilde hm'_pos hmn' rfl hh_mem

/-- Unconditional augmented-space noisy recovery for all $n \ge m + 1$ (including the degenerate
case $V = \bot$ and $\int_D K(x, \cdot)\,d\mu(x) = 0$). -/
theorem rkhs_noisy_weightedLeastSquares_recovery_augmented_succ {D H : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] {m n : ℕ}
    (hdim : Module.finrank ℂ V = m) (hmn : m + 1 ≤ n) :
    let Vtilde := V ⊔ Submodule.span ℂ {rieszIntegralRep μ H}
    let Vtilde_fun := Vtilde.map (rkhsCoeLinearMap D H)
    let lam_m' := rkhsMaxEigenvalue μ ↥(Vtildeᗮ)
    let r := √((m : ℝ) / n)
    let sTilde' := √(rkhsKernelTrace μ ↥(Vtildeᗮ) / ((n : ℝ) * lam_m'))
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧
      ∀ (f : H) (e : Fin n → ℂ),
        let fTilde := weightedLeastSquares Vtilde_fun x w (fun i ↦ f (x i) + e i)
        lpNorm (fun d ↦ f d - fTilde d) 2 μ ≤
          ((1 + sTilde') / (1 - r)) *
            (2 * √lam_m' * ‖f - (Vtilde.orthogonalProjectionOnto f : H)‖ +
              ⨆ i : Fin n, ‖e i‖) := by
  intro Vtilde Vtilde_fun lam_m' r sTilde'
  have hm'_le : Module.finrank ℂ Vtilde ≤ m + 1 :=
    hdim ▸ finrank_sup_span_singleton_le V (rieszIntegralRep μ H)
  have hr_lt_one : r < 1 := sqrt_div_lt_one_of_lt (by omega)
  have hr_sub_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ Vtilde) with hm'0 | hm'_pos
  · have hVtilde_bot : Vtilde = ⊥ := Submodule.finrank_eq_zero.mp hm'0
    have hfun_bot : Vtilde_fun = ⊥ := by
      dsimp only [Vtilde_fun]; rw [hVtilde_bot, Submodule.map_bot]
    have : Nonempty D := nonempty_of_isProbabilityMeasure μ
    refine ⟨fun _ ↦ Classical.arbitrary D, fun _ ↦ 1, fun _ ↦ one_pos, fun f e ↦ ?_⟩
    intro fTilde
    have hfTilde0 : fTilde = 0 := by
      have hm := weightedLeastSquares_mem Vtilde_fun (fun _ ↦ Classical.arbitrary D)
        (fun _ ↦ 1) (fun i ↦ f (Classical.arbitrary D) + e i)
      change fTilde ∈ Vtilde_fun at hm
      rwa [hfun_bot, Submodule.mem_bot] at hm
    have hdiff : (fun d : D ↦ f d - fTilde d) = ⇑f := by ext d; simp [hfTilde0]
    have hproj0 : (Vtilde.orthogonalProjectionOnto f : H) = 0 :=
      (Submodule.mem_bot ℂ).mp (hVtilde_bot ▸ Submodule.coe_mem _)
    have hperp_top : Vtildeᗮ = ⊤ := by rw [hVtilde_bot, Submodule.bot_orthogonal_eq_top]
    have hlam_eq : lam_m' = rkhsMaxEigenvalue μ H := by
      dsimp only [lam_m']; rw [rkhsMaxEigenvalue_def, rkhsMaxEigenvalue_def]
      congr 1
      refine le_antisymm
        ((rkhsEmbeddingCLM μ ↥(Vtildeᗮ)).opNorm_le_bound (norm_nonneg _) fun g ↦ ?_)
        ((rkhsEmbeddingCLM μ H).opNorm_le_bound (norm_nonneg _) fun g ↦ ?_)
      · have h1 : rkhsEmbeddingCLM μ ↥(Vtildeᗮ) g = rkhsEmbeddingCLM μ H (g : H) :=
          Lp.ext (rkhsEmbeddingCLM_coeFn_ae μ ↥(Vtildeᗮ) g |>.trans
            (rkhsEmbeddingCLM_coeFn_ae μ H (g : H)).symm)
        rw [h1]; exact (rkhsEmbeddingCLM μ H).le_opNorm (g : H)
      · let g' : ↥(Vtildeᗮ) := ⟨g, hperp_top ▸ Submodule.mem_top⟩
        have h1 : rkhsEmbeddingCLM μ H g = rkhsEmbeddingCLM μ ↥(Vtildeᗮ) g' :=
          Lp.ext (rkhsEmbeddingCLM_coeFn_ae μ H g |>.trans
            (rkhsEmbeddingCLM_coeFn_ae μ ↥(Vtildeᗮ) g').symm)
        rw [h1]; exact (rkhsEmbeddingCLM μ ↥(Vtildeᗮ)).le_opNorm g'
    have hs_nn : 0 ≤ sTilde' := Real.sqrt_nonneg _
    have h1_le : 1 ≤ (1 + sTilde') / (1 - r) := by
      rw [one_le_div hr_sub_pos]; linarith [Real.sqrt_nonneg ((m : ℝ) / n)]
    have hMe_nn : 0 ≤ ⨆ i : Fin n, ‖e i‖ :=
      (norm_nonneg (e (Classical.arbitrary (Fin n)))).trans
        (le_ciSup (Set.finite_range fun i : Fin n ↦ ‖e i‖).bddAbove _)
    rw [hdiff, hproj0, sub_zero, hlam_eq]
    have hbase : lpNorm (⇑f) 2 μ ≤ √(rkhsMaxEigenvalue μ H) * ‖f‖ := by
      have h1 : lpNorm (⇑f) 2 μ = ‖rkhsEmbeddingCLM μ H f‖ := by
        rw [rkhsEmbeddingCLM_apply, Lp.norm_toLp, toReal_eLpNorm]
      rw [h1, rkhsMaxEigenvalue_def, Real.sqrt_sq (norm_nonneg _)]
      exact (rkhsEmbeddingCLM μ H).le_opNorm f
    calc lpNorm (⇑f) 2 μ ≤ 1 * (√(rkhsMaxEigenvalue μ H) * ‖f‖) := by linarith
      _ ≤ ((1 + sTilde') / (1 - r)) * (√(rkhsMaxEigenvalue μ H) * ‖f‖) :=
          mul_le_mul_of_nonneg_right h1_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ ≤ ((1 + sTilde') / (1 - r)) *
            (2 * √(rkhsMaxEigenvalue μ H) * ‖f‖ + ⨆ i : Fin n, ‖e i‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h1_le)
          nlinarith [Real.sqrt_nonneg (rkhsMaxEigenvalue μ H), norm_nonneg f]
  · obtain ⟨_, hr'_le, x, w, hw, hrec⟩ :=
      rkhs_noisy_weightedLeastSquares_recovery_augmented V hdim hm'_pos (hm'_le.trans hmn)
    refine ⟨x, w, hw, fun f e ↦ ?_⟩
    intro fTilde
    refine (hrec f e).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact div_le_div_of_nonneg_left (by positivity) hr_sub_pos (sub_le_sub_left hr'_le 1)
    · have hMe_nn : 0 ≤ ⨆ i : Fin n, ‖e i‖ :=
        (norm_nonneg (e (Classical.arbitrary (Fin n)))).trans
          (le_ciSup (Set.finite_range fun i : Fin n ↦ ‖e i‖).bddAbove _)
      exact add_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hMe_nn

end NoisyRecovery

/-! ### Linear $L_2$ sampling numbers and exponential decay (`Corollary 12`) -/

section SamplingNumbers

/-- Upper bound on the linear $L_2$ sampling number $g_n^{\mathrm{lin}}(B_H, L_2)$
(`CDKU.tex`, Corollary 12): for all $m \in \mathbb{N}$ and $n \ge m$,
$g_n^{\mathrm{lin}}(B_H, L_2) \le \left(1 + \frac{1}{1 - r}\right)
\left(\sigma_m + \sqrt{\frac{1}{n} \sum_{k > m} \sigma_k^2}\right)$, where
$r = \sqrt{(m - 1) / n}$ and $\sigma_0 \ge \sigma_1 \ge \cdots$ are the singular values of
$H \hookrightarrow L_2(D, \mu)$. -/
theorem linearSamplingNumberL2_rkhs_le {D H : Type*} [MeasurableSpace D] {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    {m n : ℕ} (hmn : m ≤ n) :
    let σ : ℕ → ℝ := fun k ↦ ((rkhsEmbeddingCLM μ H).singularValue k : ℝ)
    let r := √(((m : ℝ) - 1) / n)
    linearSamplingNumberL2 μ H n ≤
      (1 + 1 / (1 - r)) * (σ m + √(((1 : ℝ) / n) * ∑' k : {k : ℕ // m < k}, σ k ^ 2)) := by
  intro σ r
  have hσ_nn (k : ℕ) : 0 ≤ σ k := ((rkhsEmbeddingCLM μ H).singularValue k).2
  have htail_nn : 0 ≤ √(((1 : ℝ) / n) * ∑' k : {k : ℕ // m < k}, σ k ^ 2) :=
    Real.sqrt_nonneg _
  have hfac_nn : 0 ≤ σ m + √(((1 : ℝ) / n) * ∑' k : {k : ℕ // m < k}, σ k ^ 2) :=
    add_nonneg (hσ_nn m) htail_nn
  have hr_sub_pos : 0 < 1 - r := by
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have hr0 : r = 0 := Real.sqrt_eq_zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg n))
      rw [hr0]; norm_num
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hm1.trans_le hmn)
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hmn_r : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have hr_lt : r < 1 :=
        (Real.sqrt_lt_sqrt (div_nonneg (by linarith) hn_pos.le)
          ((div_lt_one hn_pos).mpr (by linarith))).trans_eq Real.sqrt_one
      exact sub_pos.mpr hr_lt
  have hcoeff_ge_one : 1 ≤ 1 + 1 / (1 - r) := by linarith [one_div_nonneg.mpr hr_sub_pos.le]
  have hzero_algo (x : Fin n → D) (hm0 : m = 0) :
      linearSamplingNumberL2 μ H n ≤
        (1 + 1 / (1 - r)) * (σ m + √(((1 : ℝ) / n) * ∑' k : {k : ℕ // m < k}, σ k ^ 2)) := by
    subst hm0
    refine linearSamplingNumberL2_le_of_exists μ H x 0 fun f hf1 ↦ ?_
    simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero]
    have h0 : ‖rkhsEmbeddingCLM μ H f‖ ≤ σ 0 := by
      calc ‖rkhsEmbeddingCLM μ H f‖
          ≤ ‖rkhsEmbeddingCLM μ H‖ * ‖f‖ := (rkhsEmbeddingCLM μ H).le_opNorm f
        _ ≤ ‖rkhsEmbeddingCLM μ H‖ * 1 := mul_le_mul_of_nonneg_left hf1 (norm_nonneg _)
        _ = σ 0 := by
            dsimp only [σ]
            rw [mul_one, (rkhsEmbeddingCLM μ H).singularValue_zero, coe_nnNorm]
    exact (h0.trans (le_add_of_nonneg_right htail_nn)).trans
      (le_mul_of_one_le_left hfac_nn hcoeff_ge_one)
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · exact hzero_algo Fin.elim0 (Nat.eq_zero_of_le_zero hmn)
  · by_cases hD : Nonempty D
    · rcases Nat.eq_zero_or_pos m with rfl | hm1
      · exact hzero_algo (fun _ ↦ Classical.arbitrary D) rfl
      · by_cases hH : Nontrivial H
        · obtain ⟨s, b, _, hne, horth, hpos, -, -, hsing, -, -⟩ := exists_singularHilbertBasis μ H
          have : Nonempty s := hne hH
          by_cases hm_lt : (m : ℕ∞) < ENat.card s
          · obtain ⟨V, hdimV, hlam_eq, htr_eq⟩ :=
              singularSubspace_eigenvalue_and_trace b horth hpos hsing hm1 hm_lt
            have : FiniteDimensional ℂ V :=
              FiniteDimensional.of_finrank_pos (K := ℂ) (V := V) (by lia)
            obtain ⟨x, w, hw, hrec⟩ := rkhs_weightedLeastSquares_recovery (μ := μ) V hm1 hmn hdimV
            obtain ⟨φ, hφ_eq⟩ := norm_rkhsEmbeddingCLM_sub_wls (μ := μ) V hdimV x w
            refine linearSamplingNumberL2_le_of_exists μ H x φ fun f hf1 ↦ ?_
            rw [hφ_eq f]
            have hproj_le : ‖f - (V.orthogonalProjectionOnto f : H)‖ ≤ 1 := by
              rw [Submodule.coe_orthogonalProjectionOnto_apply]
              have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection f V
              rw [Submodule.starProjection_orthogonal, sub_apply,
                ContinuousLinearMap.id_apply] at hpyth
              have hsq_le : ‖f - V.starProjection f‖ ^ 2 ≤ 1 := by
                nlinarith [sq_nonneg ‖V.starProjection f‖, pow_le_pow_left₀ (norm_nonneg f) hf1 2]
              nlinarith [norm_nonneg (f - V.starProjection f)]
            have hsqrt_lam : √(rkhsMaxEigenvalue μ ↥(Vᗮ)) = σ m := by
              rw [hlam_eq, Real.sqrt_sq (hσ_nn m)]
            have hs_mul : √((rkhsKernelTrace μ ↥(Vᗮ) - rkhsMaxEigenvalue μ ↥(Vᗮ)) /
                ((n : ℝ) * rkhsMaxEigenvalue μ ↥(Vᗮ))) * √(rkhsMaxEigenvalue μ ↥(Vᗮ)) =
                √(((1 : ℝ) / n) * ∑' k : {k : ℕ // m < k}, σ k ^ 2) := by
              rcases eq_or_lt_of_le (hσ_nn m) with hσ0 | hσ_pos
              · rw [hsqrt_lam, ← hσ0, mul_zero]
                have hzero (k : {k : ℕ // m < k}) : σ k.1 ^ 2 = 0 := by
                  have hkle : σ k.1 ≤ σ m := by
                    dsimp only [σ]
                    exact_mod_cast (rkhsEmbeddingCLM μ H).antitone_singularValue k.2.le
                  rw [le_antisymm (hkle.trans_eq hσ0.symm) (hσ_nn k.1), zero_pow two_ne_zero]
                simp [hzero]
              · rw [hsqrt_lam, htr_eq, hlam_eq]
                have hdiv_eq : (∑' k : {k : ℕ // m < k}, σ k ^ 2) / ((n : ℝ) * σ m ^ 2) =
                    (((1 : ℝ) / n) * ∑' k : {k : ℕ // m < k}, σ k ^ 2) / σ m ^ 2 := by ring
                rw [hdiv_eq, Real.sqrt_div
                  (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)),
                  Real.sqrt_sq hσ_pos.le, div_mul_cancel₀ _ hσ_pos.ne']
            have hbound1 := (hrec f).trans (mul_le_mul_of_nonneg_left hproj_le (by positivity))
            rw [mul_one] at hbound1
            have hexp_alg : (1 + (1 + √((rkhsKernelTrace μ ↥(Vᗮ) - rkhsMaxEigenvalue μ ↥(Vᗮ)) /
                ((n : ℝ) * rkhsMaxEigenvalue μ ↥(Vᗮ)))) / (1 - r)) *
                √(rkhsMaxEigenvalue μ ↥(Vᗮ)) =
                (1 + 1 / (1 - r)) * √(rkhsMaxEigenvalue μ ↥(Vᗮ)) +
                  (1 / (1 - r)) * (√((rkhsKernelTrace μ ↥(Vᗮ) - rkhsMaxEigenvalue μ ↥(Vᗮ)) /
                    ((n : ℝ) * rkhsMaxEigenvalue μ ↥(Vᗮ))) *
                    √(rkhsMaxEigenvalue μ ↥(Vᗮ))) := by ring
            rw [hexp_alg, hs_mul, hsqrt_lam] at hbound1
            calc lpNorm (fun d ↦ f d -
                weightedLeastSquares (V.map (rkhsCoeLinearMap D H)) x w (fun i ↦ f (x i)) d) 2 μ
                ≤ (1 + 1 / (1 - r)) * σ m +
                    (1 / (1 - r)) * √(((1 : ℝ) / n) * ∑' k : {k : ℕ // m < k}, σ k ^ 2) := hbound1
              _ ≤ (1 + 1 / (1 - r)) * σ m +
                    (1 + 1 / (1 - r)) * √(((1 : ℝ) / n) * ∑' k : {k : ℕ // m < k}, σ k ^ 2) := by
                  gcongr; exact le_add_of_nonneg_left zero_le_one
              _ = (1 + 1 / (1 - r)) *
                    (σ m + √(((1 : ℝ) / n) * ∑' k : {k : ℕ // m < k}, σ k ^ 2)) := by ring
          · have hcard_le : ENat.card s ≤ m := not_lt.mp hm_lt
            have hfin_s : Finite s :=
              ENat.card_lt_top.mp (lt_of_le_of_lt hcard_le (ENat.natCast_lt_top m))
            have := Fintype.ofFinite s
            have hcard_fin_le : Fintype.card s ≤ m := by
              rw [ENat.card_eq_coe_fintype_card] at hcard_le
              exact ENat.natCast_le_natCast.mp hcard_le
            have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
              FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
            have hspan_top : Submodule.span ℂ (Set.range b) = ⊤ :=
              (Submodule.isClosed_of_finiteDimensional
                (Submodule.span ℂ (Set.range b))).submodule_topologicalClosure_eq.symm.trans
                b.dense_span
            have hdim_top : Module.finrank ℂ (⊤ : Submodule ℂ H) = Fintype.card s := by
              have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range b)) = Fintype.card s :=
                finrank_span_eq_card b.orthonormal.linearIndependent
              rwa [hspan_top] at h1
            have hcard_pos : 1 ≤ Fintype.card s := Fintype.card_pos
            obtain ⟨x, w, hw, hrec⟩ :=
              rkhs_weightedLeastSquares_recovery (μ := μ) (⊤ : Submodule ℂ H) hcard_pos
                (hcard_fin_le.trans hmn) hdim_top
            obtain ⟨φ, hφ_eq⟩ :=
              norm_rkhsEmbeddingCLM_sub_wls (μ := μ) (⊤ : Submodule ℂ H) hdim_top x w
            refine linearSamplingNumberL2_le_of_exists μ H x φ fun f _ ↦ ?_
            rw [hφ_eq f]
            have hmain := hrec f
            dsimp only at hmain
            have hproj_f : ((⊤ : Submodule ℂ H).orthogonalProjectionOnto f : H) = f := by
              rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_top,
                ContinuousLinearMap.id_apply]
            rw [hproj_f, sub_self, norm_zero, mul_zero] at hmain
            exact hmain.trans (mul_nonneg (by positivity) hfac_nn)
        · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
          refine linearSamplingNumberL2_le_of_exists μ H (fun _ ↦ Classical.arbitrary D) 0
            fun f _ ↦ ?_
          rw [Subsingleton.elim f 0]
          simp only [map_zero, RKHS.coe_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
            sub_zero, norm_zero]
          exact mul_nonneg (by positivity) hfac_nn
    · have hemp : IsEmpty D := not_nonempty_iff.mp hD
      have hset_empty : {err : ℝ | ∃ (x : Fin n → D) (φ : Fin n → Lp ℂ 2 μ),
          err = sSup ((fun f : H ↦ ‖rkhsEmbeddingCLM μ H f - ∑ i : Fin n, f (x i) • φ i‖) ''
            Metric.closedBall 0 1)} = ∅ := by
        ext err
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro x _ _; exact hemp.false (x ⟨0, hn1⟩)
      rw [linearSamplingNumberL2_def, hset_empty, Real.sInf_empty]
      exact mul_nonneg (by positivity) hfac_nn

/-- Special case $n = m \ge 1$ of Corollary 12 (`CDKU.tex`, `\eqref{eq:n-is-m}`):
$g_m^{\mathrm{lin}}(B_H, L_2) \le (2 m + 1)
\left(\sigma_m + \sqrt{\frac{1}{m} \sum_{k > m} \sigma_k^2}\right)$. -/
theorem linearSamplingNumberL2_rkhs_self_le {D H : Type*} [MeasurableSpace D] {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    {m : ℕ} (hm : 1 ≤ m) :
    let σ : ℕ → ℝ := fun k ↦ ((rkhsEmbeddingCLM μ H).singularValue k : ℝ)
    linearSamplingNumberL2 μ H m ≤
      (2 * (m : ℝ) + 1) * (σ m + √(((1 : ℝ) / m) * ∑' k : {k : ℕ // m < k}, σ k ^ 2)) := by
  intro σ
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set r := √(((m : ℝ) - 1) / m)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_lt_one : r < 1 :=
    (Real.sqrt_lt_sqrt (div_nonneg (by linarith) hm_pos.le)
      ((div_lt_one hm_pos).mpr (by linarith))).trans_eq Real.sqrt_one
  have hr_sub_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hprod : (1 - r) * (1 + r) = 1 / (m : ℝ) := by
    have hsq : r ^ 2 = ((m : ℝ) - 1) / m := Real.sq_sqrt (div_nonneg (by linarith) hm_pos.le)
    calc (1 - r) * (1 + r) = 1 - r ^ 2 := by ring
      _ = 1 - ((m : ℝ) - 1) / m := by rw [hsq]
      _ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
  have hfac : 1 + 1 / (1 - r) ≤ 2 * (m : ℝ) + 1 := by
    have h2 : 1 / (m : ℝ) ≤ (1 - r) * 2 := by
      rw [← hprod]; exact mul_le_mul_of_nonneg_left (by linarith) hr_sub_pos.le
    have h1 : 1 ≤ 2 * (m : ℝ) * (1 - r) := by
      calc (1 : ℝ) = (m : ℝ) * (1 / (m : ℝ)) := by field_simp [hm_pos.ne']
        _ ≤ (m : ℝ) * ((1 - r) * 2) := mul_le_mul_of_nonneg_left h2 hm_pos.le
        _ = 2 * (m : ℝ) * (1 - r) := by ring
    have hdiv : 1 / (1 - r) ≤ 2 * (m : ℝ) := (div_le_iff₀ hr_sub_pos).mpr h1
    linarith
  have htail_nn : 0 ≤ σ m + √(((1 : ℝ) / m) * ∑' k : {k : ℕ // m < k}, σ k ^ 2) :=
    add_nonneg ((rkhsEmbeddingCLM μ H).singularValue m).2 (Real.sqrt_nonneg _)
  exact (linearSamplingNumberL2_rkhs_le (μ := μ) (H := H) le_rfl).trans
    (mul_le_mul_of_nonneg_right hfac htail_nn)

/-- Special case $n = 2 m$ of Corollary 12 (`CDKU.tex`, `\eqref{eq:n-is-2m}`):
$g_{2 m}^{\mathrm{lin}}(B_H, L_2) \le 5
\left(\sigma_m + \sqrt{\frac{1}{2 m} \sum_{k > m} \sigma_k^2}\right)$. -/
theorem linearSamplingNumberL2_rkhs_two_mul_le {D H : Type*} [MeasurableSpace D] {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    (m : ℕ) :
    let σ : ℕ → ℝ := fun k ↦ ((rkhsEmbeddingCLM μ H).singularValue k : ℝ)
    linearSamplingNumberL2 μ H (2 * m) ≤
      5 * (σ m + √(((1 : ℝ) / (2 * m : ℕ)) * ∑' k : {k : ℕ // m < k}, σ k ^ 2)) := by
  intro σ
  set r := √(((m : ℝ) - 1) / (2 * m : ℕ))
  have hfac : 1 + 1 / (1 - r) ≤ 5 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have hr0 : r = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
      rw [hr0]; norm_num
    · have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hdiv_le : ((m : ℝ) - 1) / (2 * m : ℕ) ≤ 1 / 2 := by
        push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hr_le : r ≤ 3 / 4 := by
        have hsqrt_half : √((1 : ℝ) / 2) = √2 / 2 := by
          rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
          ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
        have hsqrt2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have h1 : r ≤ √2 / 2 := (Real.sqrt_le_sqrt hdiv_le).trans_eq hsqrt_half
        linarith
      have hr_sub_pos : 0 < 1 - r := by linarith
      have hdiv_le4 : 1 / (1 - r) ≤ 4 := by rw [div_le_iff₀ hr_sub_pos]; linarith
      linarith
  have htail_nn : 0 ≤ σ m + √(((1 : ℝ) / (2 * m : ℕ)) * ∑' k : {k : ℕ // m < k}, σ k ^ 2) :=
    add_nonneg ((rkhsEmbeddingCLM μ H).singularValue m).2 (Real.sqrt_nonneg _)
  exact (linearSamplingNumberL2_rkhs_le (μ := μ) (H := H) (by omega : m ≤ 2 * m)).trans
    (mul_le_mul_of_nonneg_right hfac htail_nn)

/-- Exponential singular-value decay (`CDKU.tex`, Remark 14): if $\sigma_k \le C \alpha^k$ for all
$k \in \mathbb{N}$ with $0 \le C$ and $0 < \alpha < 1$, then for every $m \ge 1$,
$g_m^{\mathrm{lin}}(B_H, L_2) \le
3 C \left(1 + \frac{\alpha}{\sqrt{1 - \alpha^2}}\right) m \alpha^m$. -/
theorem linearSamplingNumberL2_rkhs_exp_decay {D H : Type*} [MeasurableSpace D] {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    {C α : ℝ} (hC : 0 ≤ C) (hα0 : 0 < α) (hα1 : α < 1)
    (hdecay : ∀ k : ℕ, ((rkhsEmbeddingCLM μ H).singularValue k : ℝ) ≤ C * α ^ k)
    {m : ℕ} (hm : 1 ≤ m) :
    linearSamplingNumberL2 μ H m ≤
      (3 * C * (1 + α / √(1 - α ^ 2))) * (m : ℝ) * α ^ m := by
  set σ : ℕ → ℝ := fun k ↦ ((rkhsEmbeddingCLM μ H).singularValue k : ℝ)
  have hσ_nn (k : ℕ) : 0 ≤ σ k := ((rkhsEmbeddingCLM μ H).singularValue k).2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hα2_nn : 0 ≤ α ^ 2 := sq_nonneg α
  have hα2_lt : α ^ 2 < 1 := by nlinarith
  have h1α2_pos : 0 < 1 - α ^ 2 := sub_pos.mpr hα2_lt
  have htail_le : ∑' k : {k : ℕ // m < k}, σ k ^ 2 ≤
      C ^ 2 * α ^ (2 * m + 2) / (1 - α ^ 2) := by
    let e_tail : ℕ ≃ {k : ℕ // m < k} :=
      { toFun := fun j ↦ ⟨j + (m + 1), by omega⟩
        invFun := fun k ↦ k.1 - (m + 1)
        left_inv := fun j ↦ by simp
        right_inv := fun k ↦ Subtype.ext (by dsimp only; have := k.2; omega) }
    rw [← e_tail.tsum_eq fun k : {k : ℕ // m < k} ↦ σ k.1 ^ 2]
    have hterm (j : ℕ) : σ (j + (m + 1)) ^ 2 ≤
        (C ^ 2 * α ^ (2 * m + 2)) * (α ^ 2) ^ j :=
      (pow_le_pow_left₀ (hσ_nn _) (hdecay _) 2).trans_eq <| by
        rw [mul_pow, ← pow_mul, pow_add, pow_mul]; ring
    have hgeom : Summable fun j : ℕ ↦ (C ^ 2 * α ^ (2 * m + 2)) * (α ^ 2) ^ j :=
      (summable_geometric_of_lt_one hα2_nn hα2_lt).mul_left _
    have hsum_j : Summable fun j : ℕ ↦ σ (j + (m + 1)) ^ 2 :=
      hgeom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm
    calc ∑' j : ℕ, σ (j + (m + 1)) ^ 2
        ≤ ∑' j : ℕ, (C ^ 2 * α ^ (2 * m + 2)) * (α ^ 2) ^ j :=
          hsum_j.tsum_le_tsum hterm hgeom
      _ = (C ^ 2 * α ^ (2 * m + 2)) * ∑' j : ℕ, (α ^ 2) ^ j := tsum_mul_left
      _ = (C ^ 2 * α ^ (2 * m + 2)) * (1 - α ^ 2)⁻¹ := by
          rw [tsum_geometric_of_lt_one hα2_nn hα2_lt]
      _ = C ^ 2 * α ^ (2 * m + 2) / (1 - α ^ 2) := div_eq_mul_inv _ _
  have hsqrt_tail : √(((1 : ℝ) / m) * ∑' k : {k : ℕ // m < k}, σ k ^ 2) ≤
      (C * α / √(1 - α ^ 2)) * α ^ m := by
    have h1 : ((1 : ℝ) / m) * ∑' k : {k : ℕ // m < k}, σ k ^ 2 ≤
        ((C * α * α ^ m) / √(1 - α ^ 2)) ^ 2 := by
      calc ((1 : ℝ) / m) * ∑' k : {k : ℕ // m < k}, σ k ^ 2
          ≤ 1 * ∑' k : {k : ℕ // m < k}, σ k ^ 2 :=
            mul_le_mul_of_nonneg_right ((div_le_one hm_pos).mpr hm_ge1)
              (tsum_nonneg fun _ ↦ sq_nonneg _)
        _ ≤ C ^ 2 * α ^ (2 * m + 2) / (1 - α ^ 2) := by linarith
        _ = ((C * α * α ^ m) / √(1 - α ^ 2)) ^ 2 := by
            rw [div_pow, Real.sq_sqrt h1α2_pos.le, mul_pow, mul_pow, ← pow_mul]
            congr 1; rw [pow_add, pow_two]; ring
    exact ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))).trans_eq (by ring)
  have hsum_terms : σ m + √(((1 : ℝ) / m) * ∑' k : {k : ℕ // m < k}, σ k ^ 2) ≤
      (C * (1 + α / √(1 - α ^ 2))) * α ^ m :=
    (add_le_add (hdecay m) hsqrt_tail).trans_eq (by ring)
  calc linearSamplingNumberL2 μ H m
      ≤ (2 * (m : ℝ) + 1) * (σ m + √(((1 : ℝ) / m) * ∑' k : {k : ℕ // m < k}, σ k ^ 2)) :=
        linearSamplingNumberL2_rkhs_self_le hm
    _ ≤ (3 * (m : ℝ)) * ((C * (1 + α / √(1 - α ^ 2))) * α ^ m) :=
        mul_le_mul (by linarith) hsum_terms (add_nonneg (hσ_nn m) (Real.sqrt_nonneg _))
          (by positivity)
    _ = (3 * C * (1 + α / √(1 - α ^ 2))) * (m : ℝ) * α ^ m := by ring

end SamplingNumbers

/-! ### Plain least-squares recovery in $L_p$ and uniform norms (`Corollary 16`) -/

section UniformPlainLeastSquares

private lemma plainLeastSquares_rate_facts {m n : ℕ} (hmn : m < n) :
    (0 : ℝ) < n ∧ √((m : ℝ) / n) < 1 ∧ 0 < 1 - √((m : ℝ) / n) ∧
      1 - √((m : ℝ) / n) ≤ max (1 - √((m : ℝ) / n)) (1 / (2 * (m : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hr_lt_one : √((m : ℝ) / n) < 1 := sqrt_div_lt_one_of_lt hmn
  exact ⟨hn_pos, hr_lt_one, sub_pos.mpr hr_lt_one, le_max_left _ _⟩

/-- Plain least-squares recovery bound (`CDKU.tex`, Corollary 16) in `mixedLpNorm` (covering both
$L_p(D, \mu)$ for $2 \le p < \infty$ and the uniform norm $\|\cdot\|_\infty$ for $p = \infty$):
for any $m$-dimensional subspace $V \subset L_2(D, \mu) \cap B(D)$ and $n > m$, there exist $2 n$
points $x_1, \dots, x_{2 n} \in D$ such that the unweighted least-squares approximant
$\tilde f = \arg\min_{g \in V} \sum_{i=1}^{2 n} |f(x_i) + e_i - g(x_i)|^2$ satisfies
$\|f - \tilde f\|_p \le \left(1 + \sqrt{2} \frac{m^{1/2 - 1/p}}{1 - \sqrt{m / n}}\right)
\left(\inf_{g \in V} \|f - g\|_\infty + \sup_i |e_i|\right)$ for all $f \in B(D)$,
$e \in \mathbb{C}^{2 n}$, and $2 \le p \le \infty$. -/
theorem plainLeastSquares_recovery_mixedLp {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ]
    {V : Submodule ℂ (D → ℂ)} {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hdim : Module.finrank ℂ V = m) (hV_l2 : ∀ g ∈ V, MemLp g 2 μ)
    (hV_inj : ∀ g ∈ V, g ≠ 0 → eLpNorm g 2 μ ≠ 0) (hV_bdd : ∀ g ∈ V, Memℓp g ∞) :
    ∃ x : Fin (2 * n) → D,
      ∀ {f : D → ℂ}, Memℓp f ∞ → ∀ (e : Fin (2 * n) → ℂ) {p : ℝ≥0∞}, 2 ≤ p →
        let fTilde := weightedLeastSquares V x (fun _ ↦ 1) (fun i ↦ f (x i) + e i)
        mixedLpNorm μ p (fun d ↦ f d - fTilde d) ≤
          (1 + √2 * ((m : ℝ) ^ ((1 : ℝ) / 2 - (p⁻¹).toReal) / (1 - √((m : ℝ) / n)))) *
            ((⨅ g : V, supNorm (f - g.1)) + ⨆ i : Fin (2 * n), ‖e i‖) := by
  have : Nonempty D := nonempty_of_isProbabilityMeasure μ
  have hfdV : FiniteDimensional ℂ V :=
    FiniteDimensional.of_finrank_pos (K := ℂ) (V := V) (by lia)
  obtain ⟨x, hx⟩ := equal_weight_discretization_lp hm hmn.le hdim hV_l2 hV_inj hV_bdd
  obtain ⟨hn_pos, hr_lt_one, hr_sub_pos, hc_le_max⟩ := plainLeastSquares_rate_facts (m := m) hmn
  have hinj_sample : ∀ u ∈ V, (∀ i : Fin (2 * n), u (x i) = 0) → u = 0 := by
    refine sample_injective_of_lower_bound (μ := μ) (w := fun _ ↦ (1 : ℝ) / n) hr_lt_one
      (fun u hu ↦ ?_) hV_l2 hV_inj
    have h2 := hx u hu 2 le_rfl
    have hexp0 : (1 : ℝ) / 2 - ((2 : ℝ≥0∞)⁻¹).toReal = 0 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    rw [mixedLpNorm_two, hexp0, Real.rpow_zero, one_mul, Finset.mul_sum] at h2
    exact (mul_le_mul_of_nonneg_right hc_le_max lpNorm_nonneg).trans h2
  refine ⟨x, fun {f} hf e {p} hp ↦ ?_⟩
  intro fTilde
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have : Nonempty (Fin (2 * n)) := Fin.pos_iff_nonempty.mp (by omega)
  set C_p : ℝ := 1 + √2 * ((m : ℝ) ^ ((1 : ℝ) / 2 - (p⁻¹).toReal) / (1 - √((m : ℝ) / n)))
  have hCp_pos : 0 < C_p := by
    have : 0 ≤ √2 * ((m : ℝ) ^ ((1 : ℝ) / 2 - (p⁻¹).toReal) / (1 - √((m : ℝ) / n))) :=
      mul_nonneg (Real.sqrt_nonneg _)
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) hr_sub_pos.le)
    linarith
  refine ciInf_add_le_of_forall hCp_pos fun g ↦ ?_
  have hstep := plainLeastSquares_error_of_discretization (k := 2 * n) (n := n)
    (by omega) (by omega) (x := x) (r := √((m : ℝ) / n))
    (A := (m : ℝ) ^ ((1 : ℝ) / 2 - (p⁻¹).toReal)) hr_lt_one
    (Real.rpow_nonneg (Nat.cast_nonneg m) _) hinj_sample
    (mixedLpNorm μ p)
    (fun {u v} hu hv_mem ↦
      mixedLpNorm_sub_le μ hp1 hu (hV_bdd v hv_mem) (hV_l2 v hv_mem).aestronglyMeasurable)
    (fun hu ↦ by
      rcases eq_or_ne p ∞ with rfl | hptop
      · simp
      · rw [mixedLpNorm_of_ne_top μ hptop]; exact lpNorm_le_supNorm μ p hu)
    (fun u hu ↦ (mul_le_mul_of_nonneg_right hc_le_max (by
      rcases eq_or_ne p ∞ with rfl | hptop
      · simpa using supNorm_nonneg (hV_bdd u hu)
      · rw [mixedLpNorm_of_ne_top μ hptop]; exact lpNorm_nonneg)).trans (hx u hu p hp))
    hf e g.2 (hV_bdd g.1 g.2)
  have hsqrt_2n : √(((2 * n : ℕ) : ℝ) / n) = √2 := by
    congr 1; push_cast; field_simp [hn_pos.ne']
  rwa [hsqrt_2n] at hstep

/-- Measure-theoretic `lpNorm` form of Corollary 16 (`CDKU.tex`, Corollary 16) for all
$2 \le p \le \infty$. -/
theorem plainLeastSquares_recovery_lp {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ]
    {V : Submodule ℂ (D → ℂ)} {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hdim : Module.finrank ℂ V = m) (hV_l2 : ∀ g ∈ V, MemLp g 2 μ)
    (hV_inj : ∀ g ∈ V, g ≠ 0 → eLpNorm g 2 μ ≠ 0) (hV_bdd : ∀ g ∈ V, Memℓp g ∞) :
    ∃ x : Fin (2 * n) → D,
      ∀ {f : D → ℂ}, Memℓp f ∞ → ∀ (e : Fin (2 * n) → ℂ) {p : ℝ≥0∞}, 2 ≤ p →
        let fTilde := weightedLeastSquares V x (fun _ ↦ 1) (fun i ↦ f (x i) + e i)
        lpNorm (fun d ↦ f d - fTilde d) p μ ≤
          (1 + √2 * ((m : ℝ) ^ ((1 : ℝ) / 2 - (p⁻¹).toReal) / (1 - √((m : ℝ) / n)))) *
            ((⨅ g : V, supNorm (f - g.1)) + ⨆ i : Fin (2 * n), ‖e i‖) := by
  have : Nonempty D := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x, hx⟩ := plainLeastSquares_recovery_mixedLp hm hmn hdim hV_l2 hV_inj hV_bdd
  refine ⟨x, fun {f} hf e {p} hp ↦ ?_⟩
  intro fTilde
  have hfTilde_bdd : Memℓp fTilde ∞ := hV_bdd fTilde (weightedLeastSquares_mem V x _ _)
  exact (lpNorm_le_mixedLpNorm μ p (hf.sub hfTilde_bdd)).trans (hx hf e hp)

/-- $n$-point refinement of Corollary 16 for $p = 2$ (`CDKU.tex`, lines 715–716): requires only
$V \subset L_2(D, \mu)$ and removes the $\sqrt{2}$ factor. -/
theorem plainLeastSquares_recovery_l2 {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ]
    {V : Submodule ℂ (D → ℂ)} {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hdim : Module.finrank ℂ V = m) (hV_l2 : ∀ g ∈ V, MemLp g 2 μ)
    (hV_inj : ∀ g ∈ V, g ≠ 0 → eLpNorm g 2 μ ≠ 0) :
    ∃ x : Fin n → D,
      ∀ {f : D → ℂ}, Memℓp f ∞ → ∀ (e : Fin n → ℂ),
        let fTilde := weightedLeastSquares V x (fun _ ↦ 1) (fun i ↦ f (x i) + e i)
        lpNorm (fun d ↦ f d - fTilde d) 2 μ ≤
          (1 + 1 / (1 - √((m : ℝ) / n))) *
            ((⨅ g : {g : V // Memℓp g.1 ∞}, supNorm (f - g.1.1)) + ⨆ i : Fin n, ‖e i‖) := by
  have : Nonempty D := nonempty_of_isProbabilityMeasure μ
  have hfdV : FiniteDimensional ℂ V :=
    FiniteDimensional.of_finrank_pos (K := ℂ) (V := V) (by lia)
  obtain ⟨x, hx⟩ := equal_weight_discretization_l2 hm hmn.le hdim hV_l2 hV_inj
  obtain ⟨hn_pos, hr_lt_one, hr_sub_pos, hc_le_max⟩ := plainLeastSquares_rate_facts (m := m) hmn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hinj_sample : ∀ u ∈ V, (∀ i : Fin n, u (x i) = 0) → u = 0 := by
    refine sample_injective_of_lower_bound (μ := μ) (w := fun _ ↦ (1 : ℝ) / n) hr_lt_one
      (fun u hu ↦ ?_) hV_l2 hV_inj
    have h2 := hx u hu
    rw [Finset.mul_sum] at h2
    exact (mul_le_mul_of_nonneg_right hc_le_max lpNorm_nonneg).trans h2
  refine ⟨x, fun {f} hf e ↦ ?_⟩
  intro fTilde
  have hmem0 : Memℓp ((0 : V) : D → ℂ) ∞ :=
    memℓp_infty_iff.mpr ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩
  have : Nonempty {g : V // Memℓp g.1 ∞} := ⟨⟨0, hmem0⟩⟩
  set C₂ : ℝ := 1 + 1 / (1 - √((m : ℝ) / n))
  have hC₂_pos : 0 < C₂ := by
    have : 0 ≤ 1 / (1 - √((m : ℝ) / n)) := div_nonneg zero_le_one hr_sub_pos.le; linarith
  refine ciInf_add_le_of_forall hC₂_pos fun g ↦ ?_
  have hstep := plainLeastSquares_error_of_discretization (V := V) (k := n) (n := n)
    (by omega) (by omega) (x := x) (r := √((m : ℝ) / n)) (A := 1)
    hr_lt_one zero_le_one hinj_sample (fun u ↦ lpNorm u 2 μ)
    (fun {u v} hu hv_mem ↦
      lpNorm_sub_le_of_bdd μ one_le_two hu (hV_l2 v hv_mem).aestronglyMeasurable)
    (fun hu ↦ lpNorm_le_supNorm μ 2 hu)
    (fun u hu ↦ by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right hc_le_max lpNorm_nonneg).trans (hx u hu))
    hf e g.1.2 g.2
  have hnn : √((n : ℝ) / n) = 1 := by rw [div_self hn_pos.ne', Real.sqrt_one]
  rwa [hnn, one_mul] at hstep

/-- $n$-point refinement of Corollary 16 for $p = \infty$ (`CDKU.tex`, lines 715–716): requires
only $V \subset B(D)$ and removes the $\sqrt{2}$ factor. -/
theorem plainLeastSquares_recovery_supNorm {D : Type*}
    {V : Submodule ℂ (D → ℂ)} {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hdim : Module.finrank ℂ V = m) (hV_bdd : ∀ g ∈ V, Memℓp g ∞) :
    ∃ x : Fin n → D,
      ∀ {f : D → ℂ}, Memℓp f ∞ → ∀ (e : Fin n → ℂ),
        let fTilde := weightedLeastSquares V x (fun _ ↦ 1) (fun i ↦ f (x i) + e i)
        supNorm (fun d ↦ f d - fTilde d) ≤
          (1 + √(m : ℝ) / (1 - √((m : ℝ) / n))) *
            ((⨅ g : V, supNorm (f - g.1)) + ⨆ i : Fin n, ‖e i‖) := by
  have hfdV : FiniteDimensional ℂ V :=
    FiniteDimensional.of_finrank_pos (K := ℂ) (V := V) (by lia)
  have hntV : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (M := V) (by lia)
  have : Nonempty D := by
    by_contra hemp; have : IsEmpty D := not_nonempty_iff.mp hemp
    exact not_subsingleton V inferInstance
  obtain ⟨x, hx⟩ := equal_weight_discretization_supNorm hm hmn.le hdim hV_bdd
  obtain ⟨hn_pos, hr_lt_one, hr_sub_pos, hc_le_max⟩ := plainLeastSquares_rate_facts (m := m) hmn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hinj_sample : ∀ u ∈ V, (∀ i : Fin n, u (x i) = 0) → u = 0 := by
    intro u hu hux
    by_contra hu0
    have h1 := (mul_le_mul_of_nonneg_right hc_le_max (supNorm_nonneg (hV_bdd u hu))).trans (hx u hu)
    simp only [hux, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, Real.sqrt_zero] at h1
    have hsup0 : supNorm u = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hr_sub_pos) (supNorm_nonneg (hV_bdd u hu))
    refine hu0 (funext fun d ↦ norm_eq_zero.mp ?_)
    exact le_antisymm ((norm_apply_le_supNorm (hV_bdd u hu) d).trans_eq hsup0) (norm_nonneg _)
  refine ⟨x, fun {f} hf e ↦ ?_⟩
  intro fTilde
  set C_inf : ℝ := 1 + √(m : ℝ) / (1 - √((m : ℝ) / n))
  have hCinf_pos : 0 < C_inf := by
    have : 0 ≤ √(m : ℝ) / (1 - √((m : ℝ) / n)) :=
      div_nonneg (Real.sqrt_nonneg _) hr_sub_pos.le; linarith
  refine ciInf_add_le_of_forall hCinf_pos fun g ↦ ?_
  have hstep := plainLeastSquares_error_of_discretization (V := V) (k := n) (n := n)
    (by omega) (by omega) (x := x) (r := √((m : ℝ) / n)) (A := √(m : ℝ))
    hr_lt_one (Real.sqrt_nonneg _) hinj_sample supNorm
    (fun {u v} hu hv_mem ↦ supNorm_sub_le hu (hV_bdd v hv_mem)) (fun _ ↦ le_rfl)
    (fun u hu ↦ (mul_le_mul_of_nonneg_right hc_le_max
      (supNorm_nonneg (hV_bdd u hu))).trans (hx u hu))
    hf e g.2 (hV_bdd g.1 g.2)
  have hnn : √((n : ℝ) / n) = 1 := by rw [div_self hn_pos.ne', Real.sqrt_one]
  rwa [hnn, one_mul] at hstep

end UniformPlainLeastSquares

end Papers.arxiv_2602_18719
