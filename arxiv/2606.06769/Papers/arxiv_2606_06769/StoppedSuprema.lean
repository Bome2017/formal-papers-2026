module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769, https://arxiv.org/abs/2606.06769v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06769.CoarsenedSuprema

/-!
# Infinite-Horizon Stopped-Process Suprema Equivalence (`cor:supsup`)

This module lifts the finite-horizon supremum equivalence (`lemma:supsup`) to bounded stopping
times on the infinite sequence space `ℕ → X`, proving both `cor_supsup_shift` (`cor:supsup`) and
its finite-tree stopped evaluation reduction `iSup_condHyp_evalProcessAt_eq_finCoarse` used for
the upper semi-analyticity proof.

## Main declarations

- `Papers.arxiv_2606_06769.exists_infTreeParam_extension`,
  `Papers.arxiv_2606_06769.finTreeMeasure_eq_map_seqCoarseMeasure`: extension of finite
  tree parameters to `Θ_∞`.
- `Papers.arxiv_2606_06769.map_seqPrefix_mem_finCondHyp_of_mem_condHyp`: finite-prefix
  marginals of `ℋ_{Φ, S}^∞` lie in `ℋ_{Φ, S}^T`.
- `Papers.arxiv_2606_06769.finStoppedEval`, `Papers.arxiv_2606_06769.measurable_finStoppedEval`,
  `Papers.arxiv_2606_06769.evalProcessAt_eq_finStoppedEval_seqPrefix`: finite-horizon
  stopped evaluation for stopping times bounded by `T + 1`.
- `Papers.arxiv_2606_06769.iSup_condHyp_evalProcessAt_eq_finCoarse`,
  `Papers.arxiv_2606_06769.cor_supsup_shift`: stopped-process supremum equivalence
  (`cor:supsup`).

## Source correspondence

Read against `main.tex` (`arXiv:2606.06769v2`):
- Appendix F.2 (`Equivalence of suprema`): `cor_supsup_shift`,
  `iSup_condHyp_evalProcessAt_eq_finCoarse` (`cor:supsup`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2606_06769

/-! ### Infinite-Horizon Lifting (`cor:supsup`) and Stopped-Process Bridge -/

section InfiniteSupremumBridge

variable {X : Type*} {m : ℕ}

theorem exists_infTreeParam_extension [MeasurableSpace X] {Phi : X → Fin m → ℝ}
    {S : Set (Fin m → ℝ)} {T : ℕ} {θ : FinTreeNonRoot (coarseDim Phi S) (T + 1) → X × ℝ}
    (hθ : θ ∈ finTreeParamSet Phi S (T + 1)) :
    ∃ θ' ∈ InfTreeParam Phi S, infTreeRestrict (T + 1) θ' = θ := by
  let u₀ : FinTreeInternal (coarseDim Phi S) (T + 1) := ⟨0, Fin.elim0⟩
  let θ' : InfTreeNonRoot (coarseDim Phi S) → X × ℝ := fun v ↦
    if h : v.1 ≤ T then θ ⟨⟨v.1, Nat.lt_succ_of_le h⟩, v.2⟩
    else θ (finTreeChild u₀ (v.2 (Fin.last v.1)))
  have hmem := mem_finTreeParamSet_iff.mp hθ
  refine ⟨θ', mem_InfTreeParam_iff.mpr ⟨fun v ↦ ?_, fun v ↦ ?_, fun ⟨s, q⟩ ↦ ?_⟩, ?_⟩
  · dsimp only [θ']; split_ifs <;> exact hmem.1 _
  · dsimp only [θ']; split_ifs <;> exact hmem.2.1 _
  · by_cases hs : s ≤ T
    · have hch (j : Fin (coarseDim Phi S)) :
          θ' (infTreeChild ⟨s, q⟩ j) = θ (finTreeChild ⟨⟨s, Nat.lt_succ_of_le hs⟩, q⟩ j) := by
        simp [θ', infTreeChild_def, finTreeChild_def, hs]
      simp_rw [hch]; exact hmem.2.2 ⟨⟨s, Nat.lt_succ_of_le hs⟩, q⟩
    · have hch (j : Fin (coarseDim Phi S)) :
          θ' (infTreeChild ⟨s, q⟩ j) = θ (finTreeChild u₀ j) := by
        simp [θ', infTreeChild_def, hs, Fin.snoc_last]
      simp_rw [hch]; exact hmem.2.2 u₀
  · funext ⟨s, p⟩; simp [θ', infTreeRestrict_apply, Nat.le_of_lt_succ s.isLt]

theorem finTreeMeasure_eq_map_seqCoarseMeasure [MeasurableSpace X] [MeasurableSingletonClass X]
    {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {T : ℕ}
    {θ : FinTreeNonRoot (coarseDim Phi S) (T + 1) → X × ℝ}
    (hθ : θ ∈ finTreeParamSet Phi S (T + 1)) :
    ∃ (θ' : InfTreeNonRoot (coarseDim Phi S) → X × ℝ) (hθ' : θ' ∈ InfTreeParam Phi S),
      (seqCoarseMeasure Phi S θ' hθ').map (seqPrefix (T + 1)) =
        finTreeMeasure Phi S (T + 1) θ := by
  obtain ⟨θ', hθ', hres⟩ := exists_infTreeParam_extension hθ
  exact ⟨θ', hθ', (seqCoarseMeasure_map_seqPrefix Phi S θ' hθ' (T + 1)).trans (by rw [hres])⟩

theorem map_seqPrefix_mem_finCondHyp_of_mem_condHyp [MeasurableSpace X] [StandardBorelSpace X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    {Q : Measure (ℕ → X)} (hQ : Q ∈ condHyp Phi S) (T : ℕ) :
    Q.map (seqPrefix T) ∈ finCondHyp Phi S T := by
  obtain ⟨hQ_prob, hQ_t⟩ := mem_condHyp_iff.mp hQ
  let Q' := Q.map (seqPrefix T)
  have hQ'_prob : IsProbabilityMeasure Q' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_seqPrefix T).aemeasurable).mpr hQ_prob
  refine mem_finCondHyp_iff.mpr ⟨hQ'_prob, fun t ↦ ?_⟩
  have hPhi_comp : (fun y : Fin T → X ↦ Phi (y t)) ∘ seqPrefix T = fun ω ↦ Phi (ω t.1) := by
    ext ω; simp [seqPrefix_apply]
  have hPhi_int : Integrable (fun y : Fin T → X ↦ Phi (y t)) Q' :=
    (integrable_map_measure (hPhi.comp (measurable_pi_apply t)).aestronglyMeasurable
      (measurable_seqPrefix T).aemeasurable).mpr (hPhi_comp ▸ (hQ_t t.1).1)
  refine ⟨hPhi_int, ?_⟩
  have hne_seq : Nonempty (ℕ → X) := by
    by_contra h; rw [not_nonempty_iff] at h
    exact one_ne_zero (hQ_prob.measure_univ.symm.trans (by simp [Set.univ_eq_empty_iff.mpr h]))
  let E' : (Fin T → X) → Fin m → ℝ := Q'[fun y ↦ Phi (y t) | finFiltration X T t.1]
  have hω_S : ∀ᵐ ω ∂Q, E' (seqPrefix T ω) ∈ S := by
    filter_upwards [condExp_seqPrefix_ae_eq hPhi t (hQ_t t.1).1, (hQ_t t.1).2] with ω h1 h2
    change Q'[fun y ↦ Phi (y t) | finFiltration X T t.1] (seqPrefix T ω) ∈ S
    rwa [← Function.comp_apply (f := Q'[fun y ↦ Phi (y t) | finFiltration X T t.1])
      (g := seqPrefix T), ← h1]
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hω_S)
  let πpair : (ℕ → X) → (Fin T → X) × (ℕ → X) := fun ω ↦ (seqPrefix T ω, ω)
  have hπpair : Measurable πpair := (measurable_seqPrefix T).prodMk measurable_id
  let κ : Kernel (Fin T → X) (ℕ → X) := condDistrib id (seqPrefix T) Q
  have hcp : Q' ⊗ₘ κ = Q.map πpair :=
    ProbabilityTheory.compProd_map_condDistrib (measurable_seqPrefix T).aemeasurable
      aemeasurable_id
  let D : Set ((Fin T → X) × (ℕ → X)) := {p | p.1 ≠ seqPrefix T p.2}
  have hD_meas : MeasurableSet D :=
    (MeasurableEq.measurableSet_diagonal (α := Fin T → X)).compl.preimage
      (measurable_fst.prodMk ((measurable_seqPrefix T).comp measurable_snd))
  have hD_null : (Q' ⊗ₘ κ) D = 0 := by
    rw [hcp, Measure.map_apply hπpair hD_meas]
    convert measure_empty (μ := Q); ext ω; simp [πpair, D]
  have hN_cp_null : (Q' ⊗ₘ κ) (Set.univ ×ˢ N) = 0 := by
    rw [hcp, Measure.map_apply hπpair (MeasurableSet.univ.prod hN_meas)]
    convert hN_null; ext ω; simp [πpair]
  rw [Measure.compProd_apply hD_meas,
    lintegral_eq_zero_iff' (Kernel.measurable_kernel_prodMk_left hD_meas).aemeasurable] at hD_null
  rw [Measure.compProd_apply (MeasurableSet.univ.prod hN_meas),
    lintegral_eq_zero_iff'
      (Kernel.measurable_kernel_prodMk_left (MeasurableSet.univ.prod hN_meas)).aemeasurable]
    at hN_cp_null
  filter_upwards [hD_null, hN_cp_null] with y hyD hyN
  rw [show (Prod.mk y ⁻¹' (Set.univ ×ˢ N) : Set (ℕ → X)) = N from by ext ω; simp] at hyN
  have hunion : (κ y) (N ∪ Prod.mk y ⁻¹' D) = 0 :=
    le_antisymm ((measure_union_le _ _).trans (by simp [hyN, hyD])) bot_le
  have hne : (N ∪ Prod.mk y ⁻¹' D)ᶜ.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    exact one_ne_zero (measure_univ.symm.trans (hemp ▸ hunion))
  obtain ⟨ω, hω⟩ := hne
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, D, Set.mem_ofPred_eq,
    not_or, not_not] at hω
  by_contra hy_notS; exact hω.1 (hN_sub (show E' (seqPrefix T ω) ∉ S from hω.2 ▸ hy_notS))

theorem stoppingTime_eq_of_le_of_seqPrefix_eq [MeasurableSpace X] {T s : ℕ} (hs : s ≤ T)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (seqFiltration X) τ)
    {ω₁ ω₂ : ℕ → X} (hpre : seqPrefix T ω₁ = seqPrefix T ω₂) (hω₁ : τ ω₁ = (s : WithTop ℕ)) :
    τ ω₂ = (s : WithTop ℕ) := by
  have hs_meas : MeasurableSet[seqFiltration X s] {ω | τ ω = (s : WithTop ℕ)} :=
    hτ.measurableSet_eq_of_countable s
  rw [seqFiltration_apply] at hs_meas; obtain ⟨C, -, hC_eq⟩ := hs_meas
  have hpre_s : seqPrefix s ω₁ = seqPrefix s ω₂ := by
    ext i; simpa [seqPrefix_apply] using congrFun hpre (Fin.castLE hs i)
  have hmem₁ : ω₁ ∈ seqPrefix s ⁻¹' C := by rw [hC_eq]; exact hω₁
  have hmem₂ : ω₂ ∈ seqPrefix s ⁻¹' C := by rwa [Set.mem_preimage, ← hpre_s]
  rwa [hC_eq] at hmem₂

theorem stoppingTime_eq_seqPrefix_eq [MeasurableSpace X] {T : ℕ}
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (seqFiltration X) τ)
    {ω₁ ω₂ : ℕ → X} (hω₁ : τ ω₁ ≤ (T : WithTop ℕ)) (hpre : seqPrefix T ω₁ = seqPrefix T ω₂) :
    τ ω₁ = τ ω₂ := by
  cases h : τ ω₁ with
  | top => simp [h] at hω₁
  | coe s => exact (stoppingTime_eq_of_le_of_seqPrefix_eq
      (Nat.cast_le.mp (h ▸ hω₁)) hτ hpre h).symm

/-- Evaluate a nonnegative process `E` at stopping time `τ` on a finite prefix
`y : Fin (T + 1) → X` by padding with `y 0`. -/
def finStoppedEval {T : ℕ} (E : (s : ℕ) → (Fin s → X) → ℝ≥0∞) (τ : (ℕ → X) → WithTop ℕ)
    (y : Fin (T + 1) → X) : ℝ≥0∞ :=
  evalProcessAt E τ (seqPrepend (T + 1) y (fun _ ↦ y 0))

theorem finStoppedEval_def {T : ℕ} (E : (s : ℕ) → (Fin s → X) → ℝ≥0∞)
    (τ : (ℕ → X) → WithTop ℕ) :
    finStoppedEval (T := T) E τ =
      fun y ↦ evalProcessAt E τ (seqPrepend (T + 1) y (fun _ ↦ y 0)) := by rfl

@[simp] theorem finStoppedEval_apply {T : ℕ} (E : (s : ℕ) → (Fin s → X) → ℝ≥0∞)
    (τ : (ℕ → X) → WithTop ℕ) (y : Fin (T + 1) → X) :
    finStoppedEval E τ y = evalProcessAt E τ (seqPrepend (T + 1) y (fun _ ↦ y 0)) := by rfl

theorem measurable_finStoppedEval [MeasurableSpace X] {T : ℕ}
    {E : (s : ℕ) → (Fin s → X) → ℝ≥0∞} (hE : IsNonnegProcess E)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (seqFiltration X) τ) :
    Measurable (finStoppedEval (T := T) E τ) := by
  refine (measurable_evalProcessAt hE hτ).comp (Measurable.of_eval fun n ↦ ?_)
  by_cases h : n < T + 1
  · simp only [seqPrepend_lt h]; exact measurable_pi_apply _
  · simp only [seqPrepend_ge (le_of_not_gt h)]; exact measurable_pi_apply 0

theorem evalProcessAt_eq_finStoppedEval_seqPrefix [MeasurableSpace X] {T : ℕ}
    (E : (s : ℕ) → (Fin s → X) → ℝ≥0∞) {τ : (ℕ → X) → WithTop ℕ}
    (hτ : IsStoppingTime (seqFiltration X) τ) (hb : ∀ ω, τ ω ≤ ((T + 1 : ℕ) : WithTop ℕ))
    (ω : ℕ → X) :
    evalProcessAt E τ ω = finStoppedEval E τ (seqPrefix (T + 1) ω) := by
  let ω' := seqPrepend (T + 1) (seqPrefix (T + 1) ω) (fun _ ↦ seqPrefix (T + 1) ω 0)
  have hpre : seqPrefix (T + 1) ω = seqPrefix (T + 1) ω' := (seqPrefix_seqPrepend _ _ _).symm
  have hτeq : τ ω' = τ ω := (stoppingTime_eq_seqPrefix_eq hτ (hb ω) hpre).symm
  cases h : τ ω with
  | top => exfalso; exact absurd (h ▸ hb ω) (by simp)
  | coe s =>
    have hs : s ≤ T + 1 := Nat.cast_le.mp (h ▸ hb ω)
    have hpre_s : seqPrefix s ω' = seqPrefix s ω := by
      ext i; simpa [seqPrefix_apply] using (congrFun hpre (Fin.castLE hs i)).symm
    change evalProcessAt E τ ω = evalProcessAt E τ ω'
    rw [evalProcessAt_coe h, evalProcessAt_coe (hτeq.trans h), hpre_s]

private lemma iSup_condHyp_and_finCoarse_eq [MeasurableSpace X] [StandardBorelSpace X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    {E : (s : ℕ) → (Fin s → X) → ℝ≥0∞} (hE : IsNonnegProcess E) :
    let lhs := ⨆ Q ∈ condHyp Phi S, ⨆ τ : {τ // IsBoundedStoppingTime τ},
      ∫⁻ ω, evalProcessAt E τ.1 ω ∂Q
    let mid := ⨆ Q ∈ seqCoarseHyp Phi S, ⨆ τ : {τ // IsBoundedStoppingTime τ},
      ∫⁻ ω, evalProcessAt E τ.1 ω ∂Q
    let rhs := ⨆ T : ℕ, ⨆ τ : {τ : (ℕ → X) → WithTop ℕ //
        IsStoppingTime (seqFiltration X) τ ∧ ∀ ω, τ ω ≤ ((T + 1 : ℕ) : WithTop ℕ)},
      ⨆ θ : {θ // θ ∈ finTreeParamSet Phi S (T + 1)},
        ∫⁻ y, finStoppedEval E τ.1 y ∂(finTreeMeasure Phi S (T + 1) θ.1)
    lhs = mid ∧ lhs = rhs := by
  intro lhs mid rhs
  have h1 : lhs ≤ rhs := by
    refine iSup₂_le fun Q hQ ↦ iSup_le fun ⟨τ, hτ_bd⟩ ↦ ?_
    obtain ⟨hτ, T, hb⟩ := isBoundedStoppingTime_iff.mp hτ_bd
    have hb1 : ∀ ω, τ ω ≤ ((T + 1 : ℕ) : WithTop ℕ) :=
      fun ω ↦ (hb ω).trans (Nat.cast_le.mpr (Nat.le_succ T))
    calc ∫⁻ ω, evalProcessAt E τ ω ∂Q
        = ∫⁻ ω, finStoppedEval E τ (seqPrefix (T + 1) ω) ∂Q :=
          lintegral_congr fun ω ↦ evalProcessAt_eq_finStoppedEval_seqPrefix E hτ hb1 ω
      _ = ∫⁻ y, finStoppedEval E τ y ∂(Q.map (seqPrefix (T + 1))) :=
          (lintegral_map (measurable_finStoppedEval hE hτ) (measurable_seqPrefix (T + 1))).symm
      _ ≤ ⨆ P ∈ finCondHyp Phi S (T + 1), ∫⁻ y, finStoppedEval E τ y ∂P :=
          le_biSup (fun P ↦ ∫⁻ y, finStoppedEval E τ y ∂P)
            (map_seqPrefix_mem_finCondHyp_of_mem_condHyp hPhi hQ (T + 1))
      _ = ⨆ P ∈ finCoarseHyp Phi S (T + 1), ∫⁻ y, finStoppedEval E τ y ∂P :=
          iSup_finCondHyp_lintegral_eq_finCoarseHyp hPhi hS_conv (T + 1)
            (measurable_finStoppedEval hE hτ)
      _ ≤ rhs := iSup₂_le fun P hP ↦ by
          obtain ⟨θ, hθ, hP_eq⟩ := mem_finCoarseHyp_iff.mp hP
          exact hP_eq ▸ le_iSup_of_le T
            (le_iSup_of_le ⟨τ, hτ, hb1⟩ (le_iSup_of_le ⟨θ, hθ⟩ le_rfl))
  have h2 : rhs ≤ mid := by
    refine iSup_le fun T ↦ iSup_le fun ⟨τ, hτ, hb⟩ ↦ iSup_le fun ⟨θ, hθ⟩ ↦ ?_
    obtain ⟨θ', hθ', hmap⟩ := finTreeMeasure_eq_map_seqCoarseMeasure hθ
    calc ∫⁻ y, finStoppedEval E τ y ∂(finTreeMeasure Phi S (T + 1) θ)
        = ∫⁻ y, finStoppedEval E τ y ∂((seqCoarseMeasure Phi S θ' hθ').map (seqPrefix (T + 1))) :=
          by rw [hmap]
      _ = ∫⁻ ω, finStoppedEval E τ (seqPrefix (T + 1) ω) ∂(seqCoarseMeasure Phi S θ' hθ') :=
          lintegral_map (measurable_finStoppedEval hE hτ) (measurable_seqPrefix (T + 1))
      _ = ∫⁻ ω, evalProcessAt E τ ω ∂(seqCoarseMeasure Phi S θ' hθ') :=
          lintegral_congr fun ω ↦ (evalProcessAt_eq_finStoppedEval_seqPrefix E hτ hb ω).symm
      _ ≤ mid := le_iSup_of_le (seqCoarseMeasure Phi S θ' hθ')
          (le_iSup_of_le (mem_seqCoarseHyp_iff.mpr ⟨θ', hθ', rfl⟩)
            (le_iSup_of_le ⟨τ, isBoundedStoppingTime_iff.mpr ⟨hτ, T + 1, hb⟩⟩ le_rfl))
  have h3 : mid ≤ lhs := biSup_mono (seqCoarseHyp_subset_condHyp hPhi S)
  exact ⟨le_antisymm (h1.trans h2) h3, le_antisymm h1 (h2.trans h3)⟩

/-- Finite-tree envelope equivalence (`cor:supsup` bridge for semianalyticity). -/
theorem iSup_condHyp_evalProcessAt_eq_finCoarse [MeasurableSpace X] [StandardBorelSpace X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    {E : (s : ℕ) → (Fin s → X) → ℝ≥0∞} (hE : IsNonnegProcess E) :
    (⨆ Q ∈ condHyp Phi S, ⨆ τ : {τ // IsBoundedStoppingTime τ},
      ∫⁻ ω, evalProcessAt E τ.1 ω ∂Q) =
    ⨆ T : ℕ, ⨆ τ : {τ : (ℕ → X) → WithTop ℕ //
        IsStoppingTime (seqFiltration X) τ ∧ ∀ ω, τ ω ≤ ((T + 1 : ℕ) : WithTop ℕ)},
      ⨆ θ : {θ // θ ∈ finTreeParamSet Phi S (T + 1)},
        ∫⁻ y, finStoppedEval E τ.1 y ∂(finTreeMeasure Phi S (T + 1) θ.1) :=
  (iSup_condHyp_and_finCoarse_eq hPhi hS_conv hE).2

/-- Equivalence of stopped-process suprema over `ℋ_{Φ, S}^∞` and `bar ℋ_{Φ, S}^∞`
(`cor:supsup`). -/
theorem cor_supsup_shift [MeasurableSpace X] [StandardBorelSpace X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    {E : (s : ℕ) → (Fin s → X) → ℝ≥0∞} (hE : IsNonnegProcess E) {t : ℕ} (x : Fin t → X) :
    (⨆ Q ∈ condHyp Phi S, ⨆ τ : {τ // IsBoundedStoppingTime τ},
      ∫⁻ ω, evalProcessAt (shiftProcess E x) τ.1 ω ∂Q) =
    ⨆ Q ∈ seqCoarseHyp Phi S, ⨆ τ : {τ // IsBoundedStoppingTime τ},
      ∫⁻ ω, evalProcessAt (shiftProcess E x) τ.1 ω ∂Q :=
  (iSup_condHyp_and_finCoarse_eq hPhi hS_conv (hE.shift x)).1

end InfiniteSupremumBridge

end Papers.arxiv_2606_06769
