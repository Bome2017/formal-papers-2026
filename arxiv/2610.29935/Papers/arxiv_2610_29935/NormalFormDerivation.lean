module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.NormalFormStoppedDerivation

/-!
# Section 5.1 Localization Glueing and Unstopped Lemma 5.1 (`LEM:deri`)

This module glues the stopped second-order stochastic normal-form derivation from
`NormalFormStoppedDerivation.lean` along exhausting hitting times `τ_k = τ_{R_k}^u ↑ T` to prove
the global-on-`[0, T]` second-order stochastic normal-form equation (**Lemma 5.1**,
`lemma_deri`) with localized cylindrical Hilbert–Schmidt Wiener integrals
(`IsLocalCylindricalHSWienerIntegral`).

## Main declarations

* `Papers.arxiv_2610_29935.exists_isLocalCylindricalHSWienerIntegral_of_mono_stop`: glueing
  compatible stopped cylindrical Wiener integrals along `τ k ↑ T`.
* `Papers.arxiv_2610_29935.IsGlobalStochNFOn`: unstopped second-order stochastic normal-form
  identity on `[0, T]`.
* `Papers.arxiv_2610_29935.lemma_deri_general`, `Papers.arxiv_2610_29935.lemma_deri`
  (**Lemma 5.1**).

## Source correspondence

* Section 3 and Section 5.1, Lemma 5.1 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Section 2: Localization Glueing and Unstopped Lemma 5.1 (`LEM:deri`) -/

section GlobalDerivation

/-- Glueing compatible stopped square-integrable cylindrical Wiener integrals along an increasing
exhausting sequence of `ℱ`-stopping times `τ k ↑ T` into a global
`IsLocalCylindricalHSWienerIntegral` on `[0, T]`. -/
theorem exists_isLocalCylindricalHSWienerIntegral_of_mono_stop
    {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] H)}
    {τ : ℕ → Ω → ℝ≥0} (hτ_le : ∀ k ω, τ k ω ≤ T)
    (hτ_mono : ∀ k ω, τ k ω ≤ τ (k + 1) ω)
    (hτ_stop : ∀ k, ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ k ω ≤ t})
    (hτ_T : ∀ ω, ∃ k, τ k ω = T)
    {I_seq : ℕ → ℝ≥0 → Ω → H}
    (hI_seq : ∀ k, IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun s ω ↦ if s ≤ τ k ω then Φ s ω else 0) (I_seq k)) :
    ∃ I : ℝ≥0 → Ω → H,
      IsLocalCylindricalHSWienerIntegral ℱ P β T Φ I ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ t ≤ T, I (min t (τ k ω)) ω = I_seq k t ω) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hmono_ω : ∀ ω, Monotone (fun k ↦ τ k ω) :=
    fun ω ↦ monotone_nat_of_le_succ fun k ↦ hτ_mono k ω
  have hcompat : ∀ p : ℕ × ℕ, ∀ᵐ ω ∂P, p.1 ≤ p.2 → ∀ t ≤ T,
      I_seq p.2 (min t (τ p.1 ω)) ω = I_seq p.1 t ω := by
    intro p
    by_cases hle : p.1 ≤ p.2
    · have hstop := (hI_seq p.2).stopped hβ (hτ_le p.1) (hτ_stop p.1)
      have hae := hstop.ae_forall_eq_of_ae_eq hβ (hI_seq p.1) (Eventually.of_forall fun ω ↦ ?_)
      · exact hae.mono fun ω hω _ ↦ hω
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
        by_cases hs : s.toNNReal ≤ τ p.1 ω
        · simp [hs, hs.trans (hmono_ω ω hle)]
        · simp [hs]
    · exact Eventually.of_forall fun _ h ↦ absurd h hle
  let G_set : Set Ω :=
    {ω | ∀ p : ℕ × ℕ, p.1 ≤ p.2 → ∀ t ≤ T, I_seq p.2 (min t (τ p.1 ω)) ω = I_seq p.1 t ω}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G_set := ae_all_iff.2 hcompat
  have hPGc : P G_setᶜ = 0 := ae_iff.1 hG_ae
  let N : Set Ω := toMeasurable P G_setᶜ
  have hN_meas : MeasurableSet[mΩ] N := measurableSet_toMeasurable P G_setᶜ
  have hPN : P N = 0 := (measure_toMeasurable G_setᶜ).trans hPGc
  have hN_0 : MeasurableSet[ℱ 0] N := hβ.measurableSet_zero_of_null hN_meas hPN
  have hN_sub : ∀ ω, ω ∉ N → ω ∈ G_set :=
    fun ω hω ↦ by_contra fun hnot ↦ hω (subset_toMeasurable P G_setᶜ hnot)
  let I_m : ℕ → ℝ≥0 → Ω → H := fun m t ω ↦ if ω ∈ N then 0 else I_seq m (min t T) ω
  let I : ℝ≥0 → Ω → H := fun t ω ↦ limUnder atTop (fun m ↦ I_m m t ω)
  have hI_eq_of_T : ∀ (t : ℝ≥0) (ω : Ω) (k₀ : ℕ), τ k₀ ω = T →
      Tendsto (fun m ↦ I_m m t ω) atTop (𝓝 (if ω ∈ N then 0 else I_seq k₀ (min t T) ω)) ∧
      I t ω = (if ω ∈ N then 0 else I_seq k₀ (min t T) ω) := by
    intro t ω k₀ hk₀
    have htend : Tendsto (fun m ↦ I_m m t ω) atTop
        (𝓝 (if ω ∈ N then 0 else I_seq k₀ (min t T) ω)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k₀] with m hm
      dsimp only [I_m]
      by_cases hωN : ω ∈ N
      · simp [hωN]
      · simp only [hωN, ↓reduceIte]
        have hωG := hN_sub ω hωN (k₀, m) hm (min t T) (min_le_right t T)
        rw [hk₀, min_eq_left (min_le_right t T)] at hωG
        exact hωG.symm
    exact ⟨htend, htend.limUnder_eq⟩
  have hI_stop_eq : ∀ (k : ℕ) (t : ℝ≥0), t ≤ T → ∀ ω,
      I (min t (τ k ω)) ω = (if ω ∈ N then 0 else I_seq k t ω) := by
    intro k t ht ω
    obtain ⟨k₀, hk₀⟩ := hτ_T ω
    let m := max k k₀
    have hmT : τ m ω = T := le_antisymm (hτ_le m ω) (hk₀ ▸ hmono_ω ω (le_max_right k k₀))
    rw [(hI_eq_of_T (min t (τ k ω)) ω m hmT).2,
      min_eq_left ((min_le_right t (τ k ω)).trans (hτ_le k ω))]
    by_cases hωN : ω ∈ N
    · simp [hωN]
    · simp only [hωN, ↓reduceIte]
      exact hN_sub ω hωN (k, m) (le_max_left k k₀) t ht
  have hI_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (I t) := by
    intro t ht
    refine stronglyMeasurable_of_tendsto (f := fun m : ℕ ↦ I_m m t) (atTop : Filter ℕ)
      (fun m ↦ ?_) ?_
    · have heq : I_m m t = N.piecewise (fun _ : Ω ↦ (0 : H)) (I_seq m t) := by
        funext ω; dsimp only [I_m, Set.piecewise]; rw [min_eq_left ht]
      rw [heq]
      exact StronglyMeasurable.piecewise (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) N hN_0)
        stronglyMeasurable_const ((hI_seq m).hasContinuousSupMoment.stronglyAdapted ht)
    · rw [tendsto_pi_nhds]; intro ω
      obtain ⟨k₀, hk₀⟩ := hτ_T ω
      obtain ⟨h1, h2⟩ := hI_eq_of_T t ω k₀ hk₀
      rwa [← h2] at h1
  have hI_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ I t ω) (Iic T) := by
    intro ω
    obtain ⟨k₀, hk₀⟩ := hτ_T ω
    refine (?_ : ContinuousOn (fun t : ℝ≥0 ↦ if ω ∈ N then 0 else I_seq k₀ t ω) (Iic T)).congr
      fun t ht ↦ ?_
    · by_cases hωN : ω ∈ N
      · simpa [hωN] using continuousOn_const
      · simpa [hωN] using (hI_seq k₀).hasContinuousSupMoment.continuousOn_path ω
    · have ht' : t ≤ T := ht
      rw [(hI_eq_of_T t ω k₀ hk₀).2, min_eq_left ht']
  have hI0 : ∀ ω, I 0 ω = 0 := by
    intro ω
    obtain ⟨k₀, hk₀⟩ := hτ_T ω
    rw [(hI_eq_of_T 0 ω k₀ hk₀).2, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T),
      (hI_seq k₀).eval_zero ω, ite_self]
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N := by rw [ae_iff]; simpa using hPN
  have hI_cyl : ∀ k, IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun s ω ↦ if s ≤ τ k ω then Φ s ω else 0)
      (fun t ω ↦ I (min t (τ k ω)) ω) := by
    intro k
    have had_k : ∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ I (min t (τ k ω)) ω) := by
      intro t ht
      have heq : (fun ω ↦ I (min t (τ k ω)) ω) = N.piecewise (fun _ : Ω ↦ (0 : H)) (I_seq k t) :=
        funext fun ω ↦ hI_stop_eq k t ht ω
      rw [heq]
      exact StronglyMeasurable.piecewise (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) N hN_0)
        stronglyMeasurable_const ((hI_seq k).hasContinuousSupMoment.stronglyAdapted ht)
    have hcont_k : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ I (min t (τ k ω)) ω) (Iic T) := fun ω ↦
      (hI_cont ω).comp (continuous_id.min continuous_const).continuousOn
        fun t _ ↦ (min_le_right t (τ k ω)).trans (hτ_le k ω)
    have hmem_k :
        eLpNorm (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I (min t (τ k ω)) ω‖) '' Iic T)) 2 P < ⊤ := by
      have hae_eq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I (min t (τ k ω)) ω‖) '' Iic T)) =ᵐ[P]
          fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I_seq k t ω‖) '' Iic T) := by
        filter_upwards [hN_ae] with ω hωN
        congr 1; ext y; simp only [mem_image, mem_Iic]
        constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩
        · rw [hI_stop_eq k t ht ω]; simp [hωN]
        · rw [hI_stop_eq k t ht ω]; simp [hωN]
      rw [eLpNorm_congr_ae hae_eq]
      exact (hI_seq k).hasContinuousSupMoment.memLp_sSup_norm
    refine (hI_seq k).of_ae_eq ⟨had_k, hcont_k, hmem_k⟩
      (fun ω ↦ by simp [hI0 ω]) (fun t ht ↦ ?_)
    filter_upwards [hN_ae] with ω hωN
    rw [hI_stop_eq k t ht ω]; simp [hωN]
  refine ⟨I, ⟨hI_adapt, hI_cont, hI0, τ, hτ_le, hτ_stop,
    Eventually.of_forall hτ_T, hI_cyl⟩, fun k ↦ ?_⟩
  filter_upwards [hN_ae] with ω hωN t ht
  rw [hI_stop_eq k t ht ω]; simp [hωN]

/-- **Unstopped second-order stochastic normal-form equation (`eq. (3.21)` / `\label{NF2f}`)** on
`[0, T]` in $L^2_0(\mathbb{T})$, with localized cylindrical Wiener integrals for
$\mathcal{I}^{(2)}$, $\mathcal{I}^{(3), 1}$, and $\mathcal{I}^{(3), 2}$. -/
def IsGlobalStochNFOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℤ → ℝ≥0 → Ω → ℝ)
    (K : ℝ) (M : Option ℕ) (T : ℝ≥0)
    (u₀ : RealHSpaceZero 0) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0)
    (Ψinter v : ℝ≥0 → Ω → RealHSpaceZero 0) : Prop :=
  let Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0 := (zeroMeanInclusion 0).comp Φ
  ∃ I2 I31 I32 : ℝ≥0 → Ω → RealHSpaceZero 0,
    IsLocalCylindricalHSWienerIntegral ℱ P β T
      (fun r ω ↦ opGamma2 K M (r : ℝ) (v r ω) Φ0) I2 ∧
    IsLocalCylindricalHSWienerIntegral ℱ P β T
      (fun r ω ↦ opGamma31 K M (r : ℝ) (v r ω) (v r ω) Φ0) I31 ∧
    IsLocalCylindricalHSWienerIntegral ℱ P β T
      (fun r ω ↦ opGamma32 K M (r : ℝ) (v r ω) (v r ω) Φ0) I32 ∧
    (∀ᵐ ω ∂P, ∀ t ≤ T,
      v t ω =
        u₀ +
          (nfBoundary K M (t : ℝ) (v t ω) - nfBoundary K M 0 u₀) +
          (∫ r in Icc (0 : ℝ) (t : ℝ), nfDrift K M r Φ0 (v r.toNNReal ω)) +
          Ψinter t ω +
          I2 t ω + I31 t ω + I32 t ω)

/-- **Unstopped Lemma 5.1 for general cutoff `M : Option ℕ` (`lemma_deri_general`)**: Any adapted
process $u$ with paths in $C([0, T]; L^2_0(\mathbb{T}))$ solving `IsSKdVMildSolOn M T` a.s. has
interaction representation $\bm{u}(t) = S(-t) u(t)$ satisfying the unstopped second-order
stochastic normal-form equation (`IsGlobalStochNFOn`) on `[0, T]`. -/
theorem lemma_deri_general {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {K : ℝ} (hK : 1 ≤ K) (M : Option ℕ)
    {T : ℝ≥0} (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter)
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hu_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hu_sol : ∀ᵐ ω ∂P, IsSKdVMildSolOn M T u₀ (stochConvZeroOfInter 0 Ψinter) u ω) :
    IsGlobalStochNFOn ℱ P β K M T u₀ Φ Ψinter (interactionRep u) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0 := (zeroMeanInclusion 0).comp Φ
  -- Modify `u` on the `ℱ 0`-measurable null set where `‖u 0 ω‖ > ‖u₀‖` so `‖u' 0 ω‖ ≤ ‖u₀‖`
  -- everywhere, ensuring strictly positive hitting times `τ_k > 0` for all `ω` when `T > 0`.
  let A₀ : Set Ω := {ω | ‖u 0 ω‖ ≤ ‖u₀‖}
  have hA₀_meas : MeasurableSet[ℱ 0] A₀ := by
    have hsm : @Measurable Ω ℝ (ℱ 0) _ (fun ω ↦ ‖u 0 ω‖) :=
      (hu_adapt 0 (zero_le : (0 : ℝ≥0) ≤ T)).norm.measurable
    exact hsm measurableSet_Iic
  have hu0_ae : ∀ᵐ ω ∂P, u 0 ω = u₀ := by
    filter_upwards [hu_sol] with ω hsol
    have hiv : interactionRep u 0 ω = u₀ := by
      refine ext_realHSpaceZero fun k ↦ ?_
      have hk := (isSKdVMildSolOn_iff_interaction_coeff M le_rfl u₀
        (stochConvZeroOfInter 0 Ψinter) u ω (hu_cont ω)).1 hsol k 0 (zero_le : (0 : ℝ≥0) ≤ T)
      have hp0 : (interactionRep (stochConvZeroOfInter 0 Ψinter) 0 ω).coeff k = 0 := by
        have hz : Ψinter 0 ω = 0 := (isStochConvInterZero_iff.1 hΨ).eval_zero ω
        simp [interactionRep_apply, stochConvZeroOfInter_apply, hz]
      have hi0 : (∫ r in Icc (0 : ℝ) (0 : ℝ≥0),
          opN1Coeff M (r.toNNReal : ℝ) (interactionRep u r.toNNReal ω).coeff
            (interactionRep u r.toNNReal ω).coeff k) = 0 := by simp
      rw [hk, hi0, hp0, add_zero, add_zero]
    simpa [interactionRep_apply] using hiv
  let u' : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ↦ A₀.piecewise (u t) 0
  have hu'_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u' t) := fun t ht ↦
    StronglyMeasurable.piecewise (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) A₀ hA₀_meas)
      (hu_adapt t ht) stronglyMeasurable_const
  have hu'_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u' t ω) (Iic T) := fun ω ↦ by
    by_cases hω : ω ∈ A₀
    · simpa [u', hω] using hu_cont ω
    · simpa [u', hω] using continuousOn_const
  have hu'_zero_le : ∀ ω, ‖u' 0 ω‖ ≤ ‖u₀‖ := fun ω ↦ by
    dsimp only [u', Set.piecewise]
    split_ifs with hω
    · exact hω
    · simp
  have hu'_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, u' t ω = u t ω := by
    filter_upwards [hu0_ae] with ω hω0 t
    have hω : ω ∈ A₀ := by change ‖u 0 ω‖ ≤ ‖u₀‖; rw [hω0]
    simp [u', hω]
  let Rseq : ℕ → ℝ := fun k ↦ ‖u₀‖ + (k : ℝ) + 1
  let τ : ℕ → Ω → ℝ≥0 := fun k ω ↦ hitTime T (Rseq k) u' ω
  have hτ_le : ∀ k ω, τ k ω ≤ T := fun k ω ↦ hitTime_le T (Rseq k) u' ω
  have hτ_stop : ∀ k, ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ k ω ≤ t} :=
    fun k t ht ↦ measurableSet_hitTime_le ht (Rseq k) hu'_adapt hu'_cont
  have hτ_mono : ∀ k ω, τ k ω ≤ τ (k + 1) ω := by
    intro k ω
    simp only [τ, hitTime_def, firstHitTime]
    refine csInf_le_csInf (OrderBot.bddBelow _) ⟨T, Or.inr rfl⟩ ?_
    rintro s (⟨hsT, hge⟩ | rfl)
    · exact Or.inl ⟨hsT, le_trans (by dsimp [Rseq]; push_cast; linarith) hge⟩
    · exact Or.inr rfl
  have hτ_T : ∀ ω, ∃ k, τ k ω = T := by
    intro ω
    obtain ⟨k, hk⟩ := exists_nat_gt (runningSupNorm (fun s ↦ u' s ω) T)
    refine ⟨k, hitTime_eq_T_of_sSup_lt (hu'_cont ω) ?_⟩
    dsimp only [Rseq]
    linarith [hk, norm_nonneg u₀]
  have hu'_bd : ∀ k, ∀ t ≤ T, ∀ ω, ‖u' (min t (τ k ω)) ω‖ ≤ Rseq k := by
    intro k t ht ω
    have hRlt : ‖u' 0 ω‖ < Rseq k := by
      dsimp only [Rseq]; linarith [hu'_zero_le ω, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rcases eq_zero_or_pos (τ k ω) with h0 | hpos
    · rw [h0, min_zero]; exact hRlt.le
    · exact norm_le_of_le_hitTime_of_pos (hu'_cont ω) hpos (min_le_right t (τ k ω))
  have hu'_sol : ∀ k, ∀ᵐ ω ∂P,
      IsSKdVMildSolOn M (τ k ω) u₀ (stochConvZeroOfInter 0 Ψinter) u' ω := by
    intro k
    filter_upwards [hu_sol, hu'_ae] with ω hsol hω ε hε t ht
    have h1 := hsol ε hε t (ht.trans (hτ_le k ω))
    rw [hω t]
    refine h1.trans ?_
    congr 2
    refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
    rw [hω r.toNNReal]
  have hstop_all (k : ℕ) := stopped_skdv_implies_stochNF hβ hK M u₀ hΦ hΨ
    hu'_adapt hu'_cont (hτ_le k) (hτ_stop k) (hu'_bd k) (hu'_sol k)
  choose I2_s I31_s I32_s hnf_s using hstop_all
  obtain ⟨I2', hI2'_loc, hI2'_eq⟩ := exists_isLocalCylindricalHSWienerIntegral_of_mono_stop hβ
    hτ_le hτ_mono hτ_stop hτ_T (fun k ↦ (hnf_s k).1)
  obtain ⟨I31', hI31'_loc, hI31'_eq⟩ := exists_isLocalCylindricalHSWienerIntegral_of_mono_stop hβ
    hτ_le hτ_mono hτ_stop hτ_T (fun k ↦ (hnf_s k).2.1)
  obtain ⟨I32', hI32'_loc, hI32'_eq⟩ := exists_isLocalCylindricalHSWienerIntegral_of_mono_stop hβ
    hτ_le hτ_mono hτ_stop hτ_T (fun k ↦ (hnf_s k).2.2.1)
  have hv'_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, interactionRep u' t ω = interactionRep u t ω := by
    filter_upwards [hu'_ae] with ω hω t
    simp [interactionRep_apply, hω t]
  have hΦ0 : Φ0.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ).2 hΦ
  have hv_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (interactionRep u t) := fun t ht ↦ by
    have heq : interactionRep u t = airyGroupRealZero 0 (-(t : ℝ)) ∘ u t :=
      funext fun ω ↦ interactionRep_apply u t ω
    rw [heq]
    exact (airyGroupRealZero 0 (-(t : ℝ))).continuous.comp_stronglyMeasurable (hu_adapt t ht)
  have hv_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ interactionRep u t ω) (Iic T) := fun ω ↦
    ((continuous_airyGroupRealZero_uncurry 0).comp_continuousOn
      ((NNReal.continuous_coe.neg.continuousOn).prodMk (hu_cont ω))).congr
      fun t _ ↦ interactionRep_apply u t ω
  have hloc_congr {G' G : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] RealHSpaceZero 0)}
      {J : ℝ≥0 → Ω → RealHSpaceZero 0}
      (hJ : IsLocalCylindricalHSWienerIntegral ℱ P β T G' J)
      (hG_prog : IsStronglyProgressiveOn ℱ T G)
      (hG_hs : ∀ t ≤ T, ∀ ω, (G t ω).IsHilbertSchmidt)
      (hG_ae : ∀ᵐ ω ∂P, ∀ t ≤ T, G' t ω = G t ω) :
      IsLocalCylindricalHSWienerIntegral ℱ P β T G J := by
    rcases hJ with ⟨h1, h2, h3, σ, hσ_le, hσ_stop, hσ_T, hσ_cyl⟩
    refine ⟨h1, h2, h3, σ, hσ_le, hσ_stop, hσ_T, fun k ↦ ?_⟩
    refine (hσ_cyl k).congr_integrand_ae
      (isStronglyProgressiveOn_indicator_le_stop hG_prog (hσ_stop k))
      (fun t ht ω ↦ by
        split_ifs
        · exact hG_hs t ht ω
        · exact ContinuousLinearMap.isHilbertSchmidt_zero) ?_
    filter_upwards [hG_ae] with ω hω
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
    by_cases hle : s.toNNReal ≤ σ k ω <;> simp [hle, hω s.toNNReal hsT]
  have hI2_loc : IsLocalCylindricalHSWienerIntegral ℱ P β T
      (fun r ω ↦ opGamma2 K M (r : ℝ) (interactionRep u r ω) Φ0) I2' :=
    hloc_congr hI2'_loc (isStronglyProgressiveOn_opGamma2 P K M hΦ0 hv_adapt hv_cont)
      (fun r _ ω ↦ isHilbertSchmidt_opGamma2 K M (r : ℝ) (interactionRep u r ω) hΦ0)
      (hv'_ae.mono fun ω hω t _ ↦ by dsimp only [Φ0]; rw [hω t])
  have hI31_loc : IsLocalCylindricalHSWienerIntegral ℱ P β T
      (fun r ω ↦ opGamma31 K M (r : ℝ) (interactionRep u r ω) (interactionRep u r ω) Φ0) I31' :=
    hloc_congr hI31'_loc
      (isStronglyProgressiveOn_opGamma31_diag P K M hΦ0 hv_adapt hv_cont)
      (fun r _ ω ↦
        isHilbertSchmidt_opGamma31 K M (r : ℝ) (interactionRep u r ω) (interactionRep u r ω) hΦ0)
      (hv'_ae.mono fun ω hω t _ ↦ by dsimp only [Φ0]; rw [hω t])
  have hI32_loc : IsLocalCylindricalHSWienerIntegral ℱ P β T
      (fun r ω ↦ opGamma32 K M (r : ℝ) (interactionRep u r ω) (interactionRep u r ω) Φ0) I32' :=
    hloc_congr hI32'_loc
      (isStronglyProgressiveOn_opGamma32_diag P K M hΦ0 hv_adapt hv_cont)
      (fun r _ ω ↦
        isHilbertSchmidt_opGamma32 K M (r : ℝ) (interactionRep u r ω) (interactionRep u r ω) hΦ0)
      (hv'_ae.mono fun ω hω t _ ↦ by dsimp only [Φ0]; rw [hω t])
  refine ⟨I2', I31', I32', hI2_loc, hI31_loc, hI32_loc, ?_⟩
  filter_upwards [hv'_ae, ae_all_iff.2 (fun k ↦ (hnf_s k).2.2.2),
    ae_all_iff.2 hI2'_eq, ae_all_iff.2 hI31'_eq, ae_all_iff.2 hI32'_eq] with
    ω hvω hnfω h2ω h31ω h32ω t ht
  obtain ⟨k, hk⟩ := hτ_T ω
  have heq := hnfω k t ht
  rw [← h2ω k t ht, ← h31ω k t ht, ← h32ω k t ht, hk, min_eq_left ht] at heq
  have hint_eq : (∫ r in Icc (0 : ℝ) t,
        nfDrift K M r ((zeroMeanInclusion 0).comp Φ) (interactionRep u' r.toNNReal ω)) =
      ∫ r in Icc (0 : ℝ) t,
        nfDrift K M r ((zeroMeanInclusion 0).comp Φ) (interactionRep u r.toNNReal ω) :=
    setIntegral_congr_fun measurableSet_Icc fun r _ ↦ by rw [hvω r.toNNReal]
  rw [hvω t, hint_eq] at heq
  exact heq

/-- **Lemma 5.1 (`LEM:deri`)**: Let $T \ge 0$,
$\Phi \in \mathrm{HS}(L^2(\mathbb{T}); L^2_0(\mathbb{T}))$, and $u_0 \in L^2_0(\mathbb{T})$. For any
adapted solution $u$ of the periodic stochastic KdV equation (`IsSKdVAdaptedSolOn`) on $[0, T]$
with paths in $C([0, T]; L^2_0(\mathbb{T}))$, its interaction representation
$\bm{u}(t) = S(-t) u(t)$ almost surely satisfies the second-order stochastic normal-form equation
(`IsGlobalStochNFOn`) on $[0, T]$ for every $K \ge 1$. -/
theorem lemma_deri {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {K : ℝ} (hK : 1 ≤ K)
    {T : ℝ≥0} (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter)
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu : IsSKdVAdaptedSolOn ℱ P T u₀ (stochConvZeroOfInter 0 Ψinter) u) :
    IsGlobalStochNFOn ℱ P β K none T u₀ Φ Ψinter (interactionRep u) :=
  lemma_deri_general hβ hK none u₀ hΦ hΨ hu.1 hu.2.1 hu.2.2

end GlobalDerivation

end Papers.arxiv_2610_29935
