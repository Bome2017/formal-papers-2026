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

public import Papers.arxiv_2610_29935.Section53Identification

/-!
# Proposition 5.2 (`PROP:GWP`), Lemma 2.2 (`LEM:sto2`), and Main Theorem 1.2 (`THM:main`)

This module completes the formalization of `arXiv:2610.29935` under standard Lean axioms:

1. **Lemma 5.3 (`\label{LEM:trun1}`, `lemma_trun1_min`)**: exact $\min(R, \|u\|_{C_T L^2_x})$
   uniform bound and Lipschitz estimate for $\Theta_R$.
2. **Proposition 5.2 (`\label{PROP:GWP}`, `prop_GWP_on_interval`)**: unconditional global
   well-posedness of the periodic SKdV equation on any compact interval $[0, T]$ in
   $C([0, T]; L^2_0(\mathbb{T}))$, together with $L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$
   regularity and the energy bound `skdvEnergyBound u₀ T Φ`.
3. **Lemma 2.2 (`\label{LEM:sto2}`, `lemma_sto2`)**: uniform stopped $L^2$ a priori bound
   $\mathbb{E}[\sup_{0 \le t \le \tau} \|u(t)\|_{L^2}^2] \le C_1$ for every stopped continuous
   adapted solution `IsSKdVAdaptedSolStopped`.
4. **Global stochastic convolution on $\mathbb{R}_+$ (`exists_global_stochConvInterZero`)**,
   **Theorem 1.2 (`\label{THM:main}`, `theorem_main_unconditional_gwp`)**,
   **Remark 1.3 (`\label{REM:uniq}`, `remark_uniq_global`)**, and **Definition 1.1 local
   well-posedness (`\label{DEF:UU}`, `skdv_unconditionally_well_posed_local`)**.
5. **General producers and concrete non-zero realizations** (`exists_skdv_adapted_sol_stopped`,
   `exists_global_stochNF_sol`, `exists_stopped_stochNF_sol`, `exists_truncNF_stopped_sol`,
   `exists_nontrivial_skdv_global_sol`, `exists_nontrivial_skdv_adapted_sol`,
   `exists_nontrivial_skdv_stopped_sol`, `exists_nontrivial_truncNF_sol`) witnessing non-vacuity
   with `u₀ ≠ 0`, `Φ ≠ 0`, and `u ≠ 0`.

## Main declarations

* `Papers.arxiv_2610_29935.lemma_trun1_min` (Lemma 5.3 `\label{LEM:trun1}`).
* `Papers.arxiv_2610_29935.prop_GWP_on_interval` (Proposition 5.2 `\label{PROP:GWP}`).
* `Papers.arxiv_2610_29935.lemma_sto2` (Lemma 2.2 `\label{LEM:sto2}`).
* `Papers.arxiv_2610_29935.exists_global_stochConvInterZero`.
* `Papers.arxiv_2610_29935.theorem_main_unconditional_gwp` (Theorem 1.2 `\label{THM:main}`).
* `Papers.arxiv_2610_29935.remark_uniq_global` (Remark 1.3 `\label{REM:uniq}`).
* `Papers.arxiv_2610_29935.skdv_unconditionally_well_posed_local`
  (Definition 1.1 `\label{DEF:UU}`).

## Source correspondence

* Section 1, Section 2.2, and Section 5 of `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Exact $\min(R, \|u\|_{C_T L^2_x})$ Form of Lemma 5.3 (`LEM:trun1`) -/

/-- **Lemma 5.3 (`\label{LEM:trun1}`, exact $\min$ bound)**: there exists a universal constant
$C > 0$ independent of $T \ge 0$ and $R > 0$ such that for all $u, u_1, u_2 \in C([0, T];
L^2_0(\mathbb{T}))$,
$\|\Theta_R(u)\|_{C_T L^2_x} \le C \min(R, \|u\|_{C_T L^2_x})$ and
$\|\Theta_R(u_1) - \Theta_R(u_2)\|_{C_T L^2_x} \le C \|u_1 - u_2\|_{C_T L^2_x}$. -/
theorem lemma_trun1_min :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ} (_ : 0 < R) (T : ℝ≥0)
      {u u₁ u₂ : ℝ≥0 → RealHSpaceZero 0}
      (_ : ContinuousOn u (Iic T))
      (_ : ContinuousOn u₁ (Iic T)) (_ : ContinuousOn u₂ (Iic T)),
      runningSupNorm (truncOp R u) T ≤ C * min R (runningSupNorm u T) ∧
      runningSupNorm (truncOp R u₁ - truncOp R u₂) T ≤ C * runningSupNorm (u₁ - u₂) T := by
  refine ⟨max 2 truncOpLipConst, lt_of_lt_of_le two_pos (le_max_left _ _),
    fun {R} hR T {u u₁ u₂} hu hu₁ hu₂ ↦ ⟨?_, ?_⟩⟩
  · have hm_nn : 0 ≤ min R (runningSupNorm u T) := le_min hR.le (runningSupNorm_nonneg u T)
    exact (runningSupNorm_truncOp_le hR hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left 2 truncOpLipConst) hm_nn)
  · exact (runningSupNorm_truncOp_sub_le hR hu₁ hu₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right 2 truncOpLipConst)
        (runningSupNorm_nonneg (u₁ - u₂) T))

/-! ### Section 2: Proposition 5.2 (`PROP:GWP`) and Lemma 2.2 (`LEM:sto2`) on `[0, T]` -/

section IntervalWellPosedness

/-- Downward monotonicity of `IsSKdVMildSolOn` with respect to the time horizon `σ ≤ τ`, and
congruence under pathwise agreement on `Iic σ`. -/
theorem IsSKdVMildSolOn.congr_mono {Ω : Type*} {M : Option ℕ} {σ τ : ℝ≥0} (hστ : σ ≤ τ)
    {u₀ : RealHSpaceZero 0} {Ψ₁ Ψ₂ u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (hsol : IsSKdVMildSolOn M τ u₀ Ψ₁ u₁ ω)
    (hΨ : ∀ t ≤ σ, Ψ₁ t ω = Ψ₂ t ω)
    (hu : ∀ t ≤ σ, u₁ t ω = u₂ t ω) :
    IsSKdVMildSolOn M σ u₀ Ψ₂ u₂ ω := by
  intro ε hε t ht
  have heq := hsol ε hε t (ht.trans hστ)
  rw [hu t ht, hΨ t ht] at heq
  refine heq.trans ?_
  congr 1; congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
  have hr_σ : r.toNNReal ≤ σ := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht
  rw [hu r.toNNReal hr_σ]

/-- **Proposition 5.2 (`PROP:GWP`, `prop_GWP_on_interval`)**:
Given $T \ge 0$, $u_0 \in L^2_0(\mathbb{T})$, and $\Phi \in \mathrm{HS}(L^2(\mathbb{T});
L^2_0(\mathbb{T}))$ with interaction-picture stochastic convolution $\bm{\Psi}$ on $[0, T]$, there
exists an adapted process $u$ with paths in $C([0, T]; L^2_0(\mathbb{T}))$ almost surely solving
the mild SKdV equation `IsSKdVMildSolOn none T u₀ (stochConvZeroOfInter 0 Ψinter) u`, obeying
`HasContinuousSupMoment ℱ P T 2 u` and
$\mathbb{E}[\sup_{t \in [0, T]} \|u(t)\|_{L^2}^2] \le \mathrm{skdvEnergyBound}\ u_0\ T\ \Phi$,
and unique in the entire class $C([0, T]; L^2_0(\mathbb{T}))$ (`IsSKdVAdaptedSolOn`). -/
theorem prop_GWP_on_interval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    (T : ℝ≥0) (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter) :
    ∃ u : ℝ≥0 → Ω → RealHSpaceZero 0,
      IsSKdVAdaptedSolOn ℱ P T u₀ (stochConvZeroOfInter 0 Ψinter) u ∧
      HasContinuousSupMoment ℱ P T 2 u ∧
      (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ) ∧
      (∀ v : ℝ≥0 → Ω → RealHSpaceZero 0,
        IsSKdVAdaptedSolOn ℱ P T u₀ (stochConvZeroOfInter 0 Ψinter) v →
        ∀ᵐ ω ∂P, ∀ t ≤ T, u t ω = v t ω) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  set Ψ := stochConvZeroOfInter 0 Ψinter
  -- Sequence of truncation radii `Rj j = ‖u₀‖ + 2^j + 2` and thresholds `Kj j`
  let Rj : ℕ → ℝ := fun j ↦ ‖u₀‖ + (2 : ℝ) ^ j + 2
  have hRj_ge (j : ℕ) : ‖u₀‖ + 2 ≤ Rj j := by
    dsimp only [Rj]; linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) j]
  have hRj_pos (j : ℕ) : 0 < Rj j := by linarith [norm_nonneg u₀, hRj_ge j]
  have hRj_strict (j : ℕ) : Rj j - 1 < Rj (j + 1) - 1 := by
    dsimp only [Rj]
    have hp : (2 : ℝ) ^ j < (2 : ℝ) ^ (j + 1) := pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self j)
    linarith
  have hRj_pow (j : ℕ) : (2 : ℝ) ^ j ≤ Rj j - 1 := by
    dsimp only [Rj]; linarith [norm_nonneg u₀]
  let Kj : ℕ → ℝ := fun j ↦ truncNFModThreshold (Rj j)
  have hex_bm : ∀ j : ℕ, ∃ v : ℝ≥0 → Ω → RealHSpaceZero 0,
      HasContinuousSupMoment ℱ P T 2 v ∧
      IsTruncStochNFSolOn ℱ P β (Kj j) none (Rj j) T u₀ Φ Ψinter v :=
    fun j ↦ exists_truncNF_sol hβ (hRj_pos j) le_rfl none T u₀ hΦ hΨ
  choose bm_uj hbm_sup hbm_sol using hex_bm
  let uj : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0 :=
    fun j t ω ↦ airyGroupRealZero 0 (t : ℝ) (bm_uj j t ω)
  have hid_j (j : ℕ) := lemma_id_truncated_sol hβ (hRj_ge j) le_rfl T hΦ hΨ (hbm_sup j) (hbm_sol j)
  have huj_sup (j : ℕ) : HasContinuousSupMoment ℱ P T 2 (uj j) := (hid_j j).1
  have huj_mild (j : ℕ) : ∀ᵐ ω ∂P,
      IsSKdVMildSolOn none (hitTime T (Rj j - 1) (uj j) ω) u₀ Ψ (uj j) ω := (hid_j j).2.2.2.1
  have huj_en (j : ℕ) :
      ∫ ω, stoppedSupNorm (uj j) (hitTime T (Rj j - 1) (uj j)) ω ^ 2 ∂P ≤
        skdvEnergyBound u₀ T Φ := (hid_j j).2.2.2.2
  let τj : ℕ → Ω → ℝ≥0 := fun j ↦ hitTime T (Rj j - 1) (uj j)
  have hτj_le (j : ℕ) (ω : Ω) : τj j ω ≤ T := hitTime_le T (Rj j - 1) (uj j) ω
  have hτj_stop (j : ℕ) : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τj j ω ≤ t} :=
    fun t ht ↦ measurableSet_hitTime_le ht (Rj j - 1)
      (fun s hs ↦ (huj_sup j).stronglyAdapted hs) (huj_sup j).continuousOn_path
  -- Step 1: Consistency `uj j = uj (j + 1)` on `[0, τj j ω]` and `τj j ω ≤ τj (j + 1) ω` a.s.
  have hstep_cons (j : ℕ) : ∀ᵐ ω ∂P,
      τj j ω ≤ τj (j + 1) ω ∧ ∀ t ≤ τj j ω, uj j t ω = uj (j + 1) t ω := by
    let σ : Ω → ℝ≥0 := fun ω ↦ min (τj j ω) (τj (j + 1) ω)
    have hσ_le : ∀ ω, σ ω ≤ T := fun ω ↦ (min_le_left _ _).trans (hτj_le j ω)
    have hσ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | σ ω ≤ t} :=
      fun t ht ↦ measurableSet_min_stop_le ht (hτj_stop j) (hτj_stop (j + 1))
    have hsol1 : ∀ᵐ ω ∂P, IsSKdVMildSolOn none (σ ω) u₀ Ψ (uj j) ω :=
      (huj_mild j).mono fun ω hω ↦
        hω.congr_mono (min_le_left _ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hsol2 : ∀ᵐ ω ∂P, IsSKdVMildSolOn none (σ ω) u₀ Ψ (uj (j + 1)) ω :=
      (huj_mild (j + 1)).mono fun ω hω ↦
        hω.congr_mono (min_le_right _ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have heq_min := skdv_unconditional_unique_stopped hβ hσ_le hσ_stop u₀ hΦ hΨ
      (fun s hs ↦ (huj_sup j).stronglyAdapted hs) (huj_sup j).continuousOn_path
      (fun s hs ↦ (huj_sup (j + 1)).stronglyAdapted hs) (huj_sup (j + 1)).continuousOn_path
      hsol1 hsol2
    filter_upwards [heq_min] with ω hω
    have hle : τj j ω ≤ τj (j + 1) ω :=
      hitTime_le_hitTime_of_eq_on_min (hRj_strict j) ((huj_sup j).continuousOn_path ω)
        ((huj_sup (j + 1)).continuousOn_path ω) hω
    exact ⟨hle, fun t ht ↦ hω t (le_min ht (ht.trans hle))⟩
  -- Step 2: Borel–Cantelli (`τj j ω = T` for all sufficiently large `j`, a.s., eq. (5.31))
  let Eset : ℕ → Set Ω := fun j ↦ {ω | τj j ω < T}
  have hsum_P : ∑' j : ℕ, P (Eset j) ≠ ⊤ := by
    let C_en := skdvEnergyBound u₀ T Φ
    have hC_nn : 0 ≤ C_en := skdvEnergyBound_nonneg u₀ T Φ
    have hstop_int (j : ℕ) : Integrable (fun ω ↦ stoppedSupNorm (uj j) (τj j) ω ^ 2) P := by
      have hm := measurable_stoppedSupNorm P (fun s hs ↦ (huj_sup j).stronglyAdapted hs)
        (huj_sup j).continuousOn_path (hτj_le j) (hτj_stop j)
      refine (huj_sup j).memLp_sSup_norm.integrable_sq.mono'
        (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (stoppedSupNorm_nonneg _ _ ω) ?_ 2
      unfold stoppedSupNorm
      refine csSup_le ⟨‖uj j 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ τj j ω), rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact norm_le_sSup_image_Iic (hs.trans (hτj_le j ω)) ((huj_sup j).continuousOn_path ω)
    have hle_j (j : ℕ) : P (Eset j) ≤ ENNReal.ofReal (C_en * (1 / 4 : ℝ) ^ j) := by
      have hsub : Eset j ⊆ {ω | (4 : ℝ) ^ j ≤ stoppedSupNorm (uj j) (τj j) ω ^ 2} := fun ω hω ↦ by
        have hge := (hRj_pow j).trans
          (norm_ge_of_hitTime_lt_T ((huj_sup j).continuousOn_path ω) hω)
        have hle_sup : ‖uj j (τj j ω) ω‖ ≤ stoppedSupNorm (uj j) (τj j) ω :=
          norm_le_stoppedSupNorm (huj_sup j).continuousOn_path (hτj_le j) le_rfl
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j) (hge.trans hle_sup) 2
        have hp : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
          rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
        rwa [hp] at hsq
      have hmark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hstop_int j) ((4 : ℝ) ^ j)
      have hpos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      have hreal : P.real (Eset j) ≤ C_en * (1 / 4 : ℝ) ^ j := by
        refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
        refine ((le_div_iff₀' hpos).2 (hmark.trans (huj_en j))).trans_eq ?_
        dsimp only [C_en]; rw [div_eq_mul_inv, ← inv_pow]; norm_num
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Eset j))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsumR : Summable (fun j : ℕ ↦ C_en * (1 / 4 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_en
    have hne : ∑' j : ℕ, ENNReal.ofReal (C_en * (1 / 4 : ℝ) ^ j) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg hC_nn (by positivity)) hsumR]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne (tsum_le_tsum hle_j)
  have hbc : ∀ᵐ ω ∂P, ∃ J : ℕ, ∀ j ≥ J, τj j ω = T := by
    filter_upwards [ae_eventually_notMem hsum_P] with ω hω
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hω
    exact ⟨J, fun j hj ↦ le_antisymm (hτj_le j ω) (le_of_not_gt (hJ j hj))⟩
  -- Step 3: Glue `(uj j)` on the `ℱ 0`-complete good event
  let good : Set Ω := {ω |
    (∀ j : ℕ, IsSKdVMildSolOn none (τj j ω) u₀ Ψ (uj j) ω) ∧
    (∀ j : ℕ, τj j ω ≤ τj (j + 1) ω ∧ ∀ t ≤ τj j ω, uj j t ω = uj (j + 1) t ω) ∧
    (∃ J : ℕ, ∀ j ≥ J, τj j ω = T)}
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ good := by
    filter_upwards [ae_all_iff.2 huj_mild, ae_all_iff.2 hstep_cons, hbc] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let bad : Set Ω := toMeasurable P goodᶜ
  have hPbad : P bad = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hgood_ae
  have hbad_F0 : MeasurableSet[ℱ 0] bad :=
    hβ.measurableSet_zero_of_null (measurableSet_toMeasurable P goodᶜ) hPbad
  have hgood_of_nbad {ω : Ω} (hω : ω ∉ bad) : ω ∈ good :=
    not_not.1 fun hng ↦ hω (subset_toMeasurable P goodᶜ hng)
  have hconsist {ω : Ω} (hg : ω ∈ good) {j m : ℕ} (hjm : j ≤ m) :
      τj j ω ≤ τj m ω ∧ ∀ t ≤ τj j ω, uj j t ω = uj m t ω := by
    induction m with
    | zero =>
      have hj0 : j = 0 := Nat.le_zero.1 hjm
      subst hj0; exact ⟨le_rfl, fun _ _ ↦ rfl⟩
    | succ m ihm =>
      rcases Nat.of_le_succ hjm with hle | rfl
      · obtain ⟨hτ_jm, heq_jm⟩ := ihm hle
        obtain ⟨hτ_m1, heq_m1⟩ := hg.2.1 m
        exact ⟨hτ_jm.trans hτ_m1, fun t ht ↦ (heq_jm t ht).trans (heq_m1 t (ht.trans hτ_jm))⟩
      · exact ⟨le_rfl, fun _ _ ↦ rfl⟩
  let u : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦
    if ω ∈ bad then u₀ else limUnder atTop (fun j ↦ uj j (min t T) ω)
  have hev_eq {ω : Ω} (hω : ω ∉ bad) :
      ∃ J : ℕ, (∀ j ≥ J, τj j ω = T) ∧ ∀ t ≤ T, u t ω = uj J t ω := by
    obtain ⟨J, hJT⟩ := (hgood_of_nbad hω).2.2
    refine ⟨J, hJT, fun t ht ↦ ?_⟩
    have hev : ∀ᶠ j in atTop, uj J t ω = uj j (min t T) ω :=
      eventually_atTop.2 ⟨J, fun j hj ↦ by
        rw [min_eq_left ht]
        exact (hconsist (hgood_of_nbad hω) hj).2 t ((hJT J le_rfl).symm ▸ ht)⟩
    have hlim : Tendsto (fun j ↦ uj j (min t T) ω) atTop (𝓝 (uj J t ω)) :=
      tendsto_const_nhds.congr' hev
    simp only [u, hω, ↓reduceIte, hlim.limUnder_eq]
  have hu_cont (ω : Ω) : ContinuousOn (fun t ↦ u t ω) (Iic T) := by
    by_cases hω : ω ∈ bad
    · have hz : (fun t : ℝ≥0 ↦ u t ω) = fun _ ↦ u₀ := funext fun t ↦ by simp [u, hω]
      rw [hz]; exact continuousOn_const
    · obtain ⟨J, _, huJ⟩ := hev_eq hω
      exact ((huj_sup J).continuousOn_path ω).congr fun t ht ↦ huJ t ht
  have hu_adapt (t : ℝ≥0) (ht : t ≤ T) : StronglyMeasurable[ℱ t] (u t) := by
    let Yj : ℕ → Ω → RealHSpaceZero 0 := fun j ω ↦ if ω ∈ bad then u₀ else uj j t ω
    have hYj_sm (j : ℕ) : StronglyMeasurable[ℱ t] (Yj j) := by
      have heq : Yj j = bad.piecewise (fun _ ↦ u₀) (uj j t) :=
        funext fun ω ↦ by simp [Yj, Set.piecewise]
      rw [heq]
      exact stronglyMeasurable_const.piecewise
        (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hbad_F0) ((huj_sup j).stronglyAdapted ht)
    refine @stronglyMeasurable_of_tendsto Ω (RealHSpaceZero 0) ℕ (ℱ t) _ _ atTop _ _ Yj (u t)
      hYj_sm ?_
    rw [tendsto_pi_nhds]; intro ω
    by_cases hω : ω ∈ bad
    · simp only [Yj, u, hω, ↓reduceIte]; exact tendsto_const_nhds
    · obtain ⟨J, hJT, huJ⟩ := hev_eq hω
      simp only [Yj, hω, ↓reduceIte, huJ t ht]
      exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨J, fun j hj ↦
        (hconsist (hgood_of_nbad hω) hj).2 t ((hJT J le_rfl).symm ▸ ht)⟩)
  have hu_mild : ∀ᵐ ω ∂P, IsSKdVMildSolOn none T u₀ Ψ u ω := by
    have hnbad : ∀ᵐ ω ∂P, ω ∉ bad := by rw [ae_iff]; simpa using hPbad
    filter_upwards [hnbad] with ω hω
    obtain ⟨J, hJT, huJ⟩ := hev_eq hω
    have hsolJ := (hgood_of_nbad hω).1 J
    rw [hJT J le_rfl] at hsolJ
    exact hsolJ.congr_mono le_rfl (fun _ _ ↦ rfl) (fun t ht ↦ (huJ t ht).symm)
  -- Step 4: Fatou bound `E[sup_{t ≤ T} ‖u t‖^2] ≤ skdvEnergyBound u₀ T Φ`
  have hnbad_ae : ∀ᵐ ω ∂P, ω ∉ bad := by rw [ae_iff]; simpa using hPbad
  have hae_liminf : ∀ᵐ ω ∂P,
      ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) ^ 2) ≤
        liminf (fun j : ℕ ↦ ENNReal.ofReal (stoppedSupNorm (uj j) (τj j) ω ^ 2)) atTop := by
    filter_upwards [hnbad_ae] with ω hω
    obtain ⟨J, hJT, huJ⟩ := hev_eq hω
    have hev : ∀ᶠ j in atTop,
        ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) ^ 2) =
          ENNReal.ofReal (stoppedSupNorm (uj j) (τj j) ω ^ 2) :=
      eventually_atTop.2 ⟨J, fun j hj ↦ by
        congr 2
        unfold stoppedSupNorm
        rw [hJT j hj]
        congr 1; ext x; simp only [mem_image, mem_Iic]
        constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩
        · rw [huJ t ht, (hconsist (hgood_of_nbad hω) hj).2 t ((hJT J le_rfl).symm ▸ ht)]
        · rw [huJ t ht, (hconsist (hgood_of_nbad hω) hj).2 t ((hJT J le_rfl).symm ▸ ht)]⟩
    exact (Tendsto.liminf_eq (tendsto_const_nhds.congr' hev)).ge
  have hmeas_j (j : ℕ) : AEMeasurable
      (fun ω ↦ ENNReal.ofReal (stoppedSupNorm (uj j) (τj j) ω ^ 2)) P :=
    ((measurable_stoppedSupNorm P (fun s hs ↦ (huj_sup j).stronglyAdapted hs)
      (huj_sup j).continuousOn_path (hτj_le j) (hτj_stop j)).pow_const 2
      ).ennreal_ofReal.aemeasurable
  have hstop_int (j : ℕ) : Integrable (fun ω ↦ stoppedSupNorm (uj j) (τj j) ω ^ 2) P := by
    have hm := measurable_stoppedSupNorm P (fun s hs ↦ (huj_sup j).stronglyAdapted hs)
      (huj_sup j).continuousOn_path (hτj_le j) (hτj_stop j)
    refine (huj_sup j).memLp_sSup_norm.integrable_sq.mono'
      (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (stoppedSupNorm_nonneg _ _ ω) ?_ 2
    unfold stoppedSupNorm
    refine csSup_le ⟨‖uj j 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ τj j ω), rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact norm_le_sSup_image_Iic (hs.trans (hτj_le j ω)) ((huj_sup j).continuousOn_path ω)
  have hu_linf : ∫⁻ ω, ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) ^ 2) ∂P ≤
      ENNReal.ofReal (skdvEnergyBound u₀ T Φ) := by
    calc ∫⁻ ω, ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) ^ 2) ∂P
        ≤ ∫⁻ ω, liminf (fun j ↦ ENNReal.ofReal
            (stoppedSupNorm (uj j) (τj j) ω ^ 2)) atTop ∂P :=
          lintegral_mono_ae hae_liminf
      _ ≤ liminf (fun j ↦ ∫⁻ ω, ENNReal.ofReal
            (stoppedSupNorm (uj j) (τj j) ω ^ 2) ∂P) atTop :=
          lintegral_liminf_le' hmeas_j
      _ ≤ ENNReal.ofReal (skdvEnergyBound u₀ T Φ) := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun j ↦ ?_).frequently
          rw [← ofReal_integral_eq_lintegral_ofReal (hstop_int j)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (huj_en j)
  have hu_sup : HasContinuousSupMoment ℱ P T 2 u := by
    refine ⟨hu_adapt, hu_cont, ?_⟩
    have hm : AEStronglyMeasurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T)) P :=
      (measurable_sSup_norm_image_Iic
        (fun t ht ↦ (hu_adapt t ht).mono (ℱ.le t)) hu_cont).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    refine ⟨hm.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_congr fun ω ↦ ?_).trans_lt (hu_linf.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  have hu_en : ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) ^ 2 ∂P ≤
      skdvEnergyBound u₀ T Φ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hu_sup.memLp_sSup_norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hu_linf
    exact (ENNReal.ofReal_le_ofReal_iff (skdvEnergyBound_nonneg u₀ T Φ)).1 hu_linf
  have hu_sol_on : IsSKdVAdaptedSolOn ℱ P T u₀ Ψ u := ⟨hu_adapt, hu_cont, hu_mild⟩
  exact ⟨u, hu_sol_on, hu_sup, hu_en,
    fun v hv ↦ skdv_unconditional_unique_on_interval hβ u₀ hΦ hΨ hu_sol_on hv⟩

/-- **Lemma 2.2 (`LEM:sto2`, eq. (2.11) `\label{app1}`)**:
Given $u_0 \in L^2_0(\mathbb{T})$, $\Phi \in \mathrm{HS}(L^2(\mathbb{T}); L^2_0(\mathbb{T}))$, and
target horizon $T \ge 0$, there exists $C_1 = C_1(\|u_0\|_{L^2}, T, \|\Phi\|_{\mathrm{HS}}) > 0$
(`skdvEnergyBound u₀ T Φ + 1`) such that for every bounded stopping time $\tau \le T$ and every
stopped adapted continuous mild solution `IsSKdVAdaptedSolStopped`, the stopped supremum square is
integrable and satisfies $\mathbb{E}[\sup_{0 \le t \le \tau} \|v(t)\|_{L^2}^2] \le
\mathrm{skdvEnergyBound}\ u_0\ T\ \Phi < C_1$. -/
theorem lemma_sto2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    (T : ℝ≥0) (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ = skdvEnergyBound u₀ T Φ + 1 ∧
      ∀ (τ : Ω → ℝ≥0) (v : ℝ≥0 → Ω → RealHSpaceZero 0),
        IsSKdVAdaptedSolStopped ℱ P T τ u₀ (stochConvZeroOfInter 0 Ψinter) v →
        Integrable (fun ω ↦ stoppedSupNorm v τ ω ^ 2) P ∧
        ∫ ω, stoppedSupNorm v τ ω ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ ∧
        ∫ ω, stoppedSupNorm v τ ω ^ 2 ∂P ≤ C₁ := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨u, hu_sol, hu_sup, hu_en, _⟩ := prop_GWP_on_interval hβ T u₀ hΦ hΨ
  refine ⟨skdvEnergyBound u₀ T Φ + 1, by linarith [skdvEnergyBound_nonneg u₀ T Φ], rfl, ?_⟩
  rintro τ v ⟨hτ_le, hτ_stop, hv_a, hv_c, hv_mild⟩
  have hu_mild_τ : ∀ᵐ ω ∂P,
      IsSKdVMildSolOn none (τ ω) u₀ (stochConvZeroOfInter 0 Ψinter) u ω :=
    hu_sol.2.2.mono fun ω hω ↦ hω.congr_mono (hτ_le ω) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have heq := skdv_unconditional_unique_stopped hβ hτ_le hτ_stop u₀ hΦ hΨ
    hv_a hv_c hu_sol.1 hu_sol.2.1 hv_mild hu_mild_τ
  have hae_le : ∀ᵐ ω ∂P, stoppedSupNorm v τ ω ≤ sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) := by
    filter_upwards [heq] with ω hω
    unfold stoppedSupNorm
    refine csSup_le ⟨‖v 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ τ ω), rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [hω s hs]
    exact norm_le_sSup_image_Iic (hs.trans (hτ_le ω)) (hu_sup.continuousOn_path ω)
  have hm_v := measurable_stoppedSupNorm P hv_a hv_c hτ_le hτ_stop
  have hv_int : Integrable (fun ω ↦ stoppedSupNorm v τ ω ^ 2) P :=
    hu_sup.memLp_sSup_norm.integrable_sq.mono' (hm_v.pow_const 2).aestronglyMeasurable
      (hae_le.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (stoppedSupNorm_nonneg v τ ω) hω 2)
  have hv_le : ∫ ω, stoppedSupNorm v τ ω ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ :=
    (integral_mono_ae hv_int hu_sup.memLp_sSup_norm.integrable_sq
      (hae_le.mono fun ω hω ↦ pow_le_pow_left₀ (stoppedSupNorm_nonneg v τ ω) hω 2)).trans hu_en
  exact ⟨hv_int, hv_le, hv_le.trans (by linarith)⟩

end IntervalWellPosedness

/-! ### Section 3: Global Stochastic Convolution on $\mathbb{R}_+$ and Theorem 1.2 (`THM:main`) -/

section GlobalWellPosedness

/-- Restriction of `IsStochConvInterZero` from `[0, T₂]` to `[0, T₁]` for `T₁ ≤ T₂`. -/
theorem IsStochConvInterZero.restrict {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℤ → ℝ≥0 → Ω → ℝ} {s : ℝ}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s} {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero s}
    (h₂ : IsStochConvInterZero ℱ P β s Φ T₂ Ψinter) :
    IsStochConvInterZero ℱ P β s Φ T₁ Ψinter := by
  rw [isStochConvInterZero_iff] at h₂ ⊢
  have hsup₁ : HasContinuousSupMoment ℱ P T₁ 2 Ψinter := by
    refine ⟨fun t ht ↦ h₂.hasContinuousSupMoment.stronglyAdapted (ht.trans hT),
      fun ω ↦ (h₂.hasContinuousSupMoment.continuousOn_path ω).mono (Iic_subset_Iic.2 hT), ?_⟩
    have hm : AEStronglyMeasurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Ψinter t ω‖) '' Iic T₁)) P :=
      (measurable_sSup_norm_image_Iic
        (fun t ht ↦ (h₂.hasContinuousSupMoment.stronglyAdapted (ht.trans hT)).mono (ℱ.le t))
        (fun ω ↦ (h₂.hasContinuousSupMoment.continuousOn_path ω).mono
          (Iic_subset_Iic.2 hT))).aestronglyMeasurable
    refine h₂.hasContinuousSupMoment.memLp_sSup_norm.mono' hm (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖Ψinter t ω‖) '' Iic T₁) :=
      Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    refine csSup_le ⟨‖Ψinter 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ T₁), rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact norm_le_sSup_image_Iic (ht.trans hT) (h₂.hasContinuousSupMoment.continuousOn_path ω)
  exact ⟨fun t ht ↦ h₂.isStronglyProgressiveOn t (ht.trans hT),
    fun _ ht ω ↦ h₂.isHilbertSchmidt (ht.trans hT) ω,
    h₂.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun _ hω ↦
      hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hT)),
    by
      have heq_int : (fun ω : Ω ↦ ∫ r in Icc (0 : ℝ) T₁,
          (airyNoiseIntegrandZero s Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) =
          fun _ ↦ ∫ _ in Icc (0 : ℝ) T₁, Φ.hilbertSchmidtNorm ^ 2 := by
        funext ω; refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
        have h1 : airyNoiseIntegrandZero s Φ r.toNNReal ω =
            (airyGroupRealZero s (-(r.toNNReal : ℝ))).comp Φ :=
          ContinuousLinearMap.ext fun f ↦ airyNoiseIntegrandZero_apply s Φ r.toNNReal ω f
        rw [h1, hilbertSchmidtNorm_airyGroupRealZero_comp]
      rw [heq_int]
      exact integrable_const (_ : ℝ),
    hsup₁,
    h₂.eval_zero,
    fun _ ht ↦ h₂.integral_eq_zero (ht.trans hT),
    fun _ ht ↦ h₂.integral_norm_sq_eq (ht.trans hT),
    fun _ ht n F τ Ψ' hτ hΨm hΨ₂ hlim ↦
      h₂.tendsto_elemIntegral (ht.trans hT) hτ hΨm hΨ₂ hlim⟩

/-- Existence of a single global continuous adapted interaction-picture stochastic convolution
$\bm{\Psi} : \mathbb{R}_+ \to \Omega \to H^s_0(\mathbb{T})$ restricting on every horizon $T \ge 0$
to `IsStochConvInterZero ℱ P β s Φ T Ψinter`. -/
theorem exists_global_stochConvInterZero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (s : ℝ)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s} (hΦ : Φ.IsHilbertSchmidt) :
    ∃ Ψinter : ℝ≥0 → Ω → RealHSpaceZero s,
      (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (Ψinter t)) ∧
      (∀ ω, Continuous (fun t : ℝ≥0 ↦ Ψinter t ω)) ∧
      (∀ ω, Ψinter 0 ω = 0) ∧
      (∀ T : ℝ≥0, IsStochConvInterZero ℱ P β s Φ T Ψinter) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hex_k : ∀ k : ℕ, ∃ Ψk, IsStochConvInterZero ℱ P β s Φ ((k : ℝ≥0) + 1) Ψk :=
    fun k ↦ exists_isStochConvInterZero hβ s hΦ ((k : ℝ≥0) + 1)
  choose Ψk hΨk using hex_k
  have hstep_eq (k : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (k : ℝ≥0) + 1, Ψk k t ω = Ψk (k + 1) t ω := by
    have hk_le : (k : ℝ≥0) + 1 ≤ ((k + 1 : ℕ) : ℝ≥0) + 1 := by gcongr; omega
    have h2_res := (hΨk (k + 1)).restrict hk_le
    exact (isStochConvInterZero_iff.1 (hΨk k)).ae_forall_eq_of_ae_eq hβ
      (isStochConvInterZero_iff.1 h2_res)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  let good : Set Ω := {ω | ∀ k : ℕ, ∀ t ≤ (k : ℝ≥0) + 1, Ψk k t ω = Ψk (k + 1) t ω}
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ good := ae_all_iff.2 hstep_eq
  let bad : Set Ω := toMeasurable P goodᶜ
  have hPbad : P bad = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hgood_ae
  have hbad_F0 : MeasurableSet[ℱ 0] bad :=
    hβ.measurableSet_zero_of_null (measurableSet_toMeasurable P goodᶜ) hPbad
  have hgood_of_nbad {ω : Ω} (hω : ω ∉ bad) : ω ∈ good :=
    not_not.1 fun hng ↦ hω (subset_toMeasurable P goodᶜ hng)
  have hconsist {ω : Ω} (hg : ω ∈ good) {k m : ℕ} (hkm : k ≤ m) :
      ∀ t ≤ (k : ℝ≥0) + 1, Ψk k t ω = Ψk m t ω := by
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.le_zero.1 hkm
      subst hk0; exact fun _ _ ↦ rfl
    | succ m ihm =>
      rcases Nat.of_le_succ hkm with hle | rfl
      · intro t ht
        have htm : t ≤ (m : ℝ≥0) + 1 := ht.trans (by exact_mod_cast Nat.succ_le_succ hle)
        exact (ihm hle t ht).trans (hg m t htm)
      · exact fun _ _ ↦ rfl
  let Ψinter : ℝ≥0 → Ω → RealHSpaceZero s := fun t ω ↦
    if ω ∈ bad then 0 else Ψk (Nat.floor (t : ℝ)) t ω
  have ht_le_floor_succ (t : ℝ≥0) : t ≤ (Nat.floor (t : ℝ) : ℝ≥0) + 1 := by
    rw [← NNReal.coe_le_coe]; push_cast
    exact (Nat.lt_floor_add_one (t : ℝ)).le
  have hΨ_eq_on {ω : Ω} (hω : ω ∉ bad) (M : ℕ) {t : ℝ≥0} (ht : t ≤ (M : ℝ≥0) + 1) :
      Ψinter t ω = Ψk M t ω := by
    simp only [Ψinter, hω, ↓reduceIte]
    rcases le_total (Nat.floor (t : ℝ)) M with hle | hge
    · exact hconsist (hgood_of_nbad hω) hle t (ht_le_floor_succ t)
    · exact (hconsist (hgood_of_nbad hω) hge t ht).symm
  have hΨ_adapt (t : ℝ≥0) : StronglyMeasurable[ℱ t] (Ψinter t) := by
    let k := Nat.floor (t : ℝ)
    have heq : Ψinter t = bad.piecewise (fun _ ↦ 0) (Ψk k t) :=
      funext fun ω ↦ by simp [Ψinter, k, Set.piecewise]
    rw [heq]
    exact stronglyMeasurable_const.piecewise (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hbad_F0)
      ((isStochConvInterZero_iff.1 (hΨk k)).hasContinuousSupMoment.stronglyAdapted
        (ht_le_floor_succ t))
  have hΨ_cont (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ Ψinter t ω) := by
    by_cases hω : ω ∈ bad
    · have hz : (fun t : ℝ≥0 ↦ Ψinter t ω) = fun _ ↦ 0 := funext fun t ↦ by simp [Ψinter, hω]
      rw [hz]; exact continuous_const
    · rw [continuous_iff_continuousAt]; intro t₀
      let M := Nat.floor (t₀ : ℝ)
      have ht₀_lt : t₀ < (M : ℝ≥0) + 1 := by
        rw [← NNReal.coe_lt_coe]; push_cast; exact Nat.lt_floor_add_one (t₀ : ℝ)
      have hc_M : ContinuousOn (fun t ↦ Ψinter t ω) (Iic ((M : ℝ≥0) + 1)) :=
        ((isStochConvInterZero_iff.1 (hΨk M)).hasContinuousSupMoment.continuousOn_path ω).congr
          fun t ht ↦ hΨ_eq_on hω M ht
      exact hc_M.continuousAt (Iic_mem_nhds ht₀_lt)
  have hΨ0 (ω : Ω) : Ψinter 0 ω = 0 := by
    by_cases hω : ω ∈ bad
    · simp [Ψinter, hω]
    · simp [Ψinter, hω, (isStochConvInterZero_iff.1 (hΨk 0)).eval_zero ω]
  have hΨ_all (T : ℝ≥0) : IsStochConvInterZero ℱ P β s Φ T Ψinter := by
    let M := Nat.floor (T : ℝ)
    have hT_le : T ≤ (M : ℝ≥0) + 1 := ht_le_floor_succ T
    have hM_T := (hΨk M).restrict hT_le
    rw [isStochConvInterZero_iff] at hM_T ⊢
    have hnbad : ∀ᵐ ω ∂P, ω ∉ bad := by rw [ae_iff]; simpa using hPbad
    have hsup_T : HasContinuousSupMoment ℱ P T 2 Ψinter := by
      refine ⟨fun t _ ↦ hΨ_adapt t, fun ω ↦ (hΨ_cont ω).continuousOn, ?_⟩
      have hae_s : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Ψk M t ω‖) '' Iic T)) =ᵐ[P]
          fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Ψinter t ω‖) '' Iic T) := by
        filter_upwards [hnbad] with ω hω
        congr 1; ext x; simp only [mem_image, mem_Iic]
        constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩
        · rw [hΨ_eq_on hω M (ht.trans hT_le)]
        · rw [hΨ_eq_on hω M (ht.trans hT_le)]
      exact hM_T.hasContinuousSupMoment.memLp_sSup_norm.ae_eq hae_s
    exact hM_T.of_ae_eq hsup_T hΨ0
      (fun t ht ↦ hnbad.mono fun ω hω ↦ hΨ_eq_on hω M (ht.trans hT_le))
  exact ⟨Ψinter, hΨ_adapt, hΨ_cont, hΨ0, hΨ_all⟩

/-- Global-in-time existence and unconditional pathwise uniqueness on $\mathbb{R}_+$ for a given
global stochastic convolution (`exists_skdv_adapted_global_sol`). -/
theorem exists_skdv_adapted_global_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : ∀ T : ℝ≥0, IsStochConvInterZero ℱ P β 0 Φ T Ψinter) :
    ∃ u : ℝ≥0 → Ω → RealHSpaceZero 0,
      IsSKdVAdaptedGlobalSol ℱ P u₀ (stochConvZeroOfInter 0 Ψinter) u ∧
      (∀ T : ℝ≥0, HasContinuousSupMoment ℱ P T 2 u ∧
        ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ) ∧
      (∀ v : ℝ≥0 → Ω → RealHSpaceZero 0,
        IsSKdVAdaptedGlobalSol ℱ P u₀ (stochConvZeroOfInter 0 Ψinter) v →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, u t ω = v t ω) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  set Ψ := stochConvZeroOfInter 0 Ψinter
  have hex_k : ∀ k : ℕ, ∃ uk : ℝ≥0 → Ω → RealHSpaceZero 0,
      IsSKdVAdaptedSolOn ℱ P ((k : ℝ≥0) + 1) u₀ Ψ uk ∧
      HasContinuousSupMoment ℱ P ((k : ℝ≥0) + 1) 2 uk ∧
      (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖uk t ω‖) '' Iic ((k : ℝ≥0) + 1)) ^ 2 ∂P ≤
        skdvEnergyBound u₀ ((k : ℝ≥0) + 1) Φ) ∧
      (∀ v, IsSKdVAdaptedSolOn ℱ P ((k : ℝ≥0) + 1) u₀ Ψ v →
        ∀ᵐ ω ∂P, ∀ t ≤ (k : ℝ≥0) + 1, uk t ω = v t ω) :=
    fun k ↦ prop_GWP_on_interval hβ ((k : ℝ≥0) + 1) u₀ hΦ (hΨ ((k : ℝ≥0) + 1))
  choose uk huk_sol huk_sup huk_en huk_uniq using hex_k
  have hstep_eq (k : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (k : ℝ≥0) + 1, uk k t ω = uk (k + 1) t ω := by
    have hk_le : (k : ℝ≥0) + 1 ≤ ((k + 1 : ℕ) : ℝ≥0) + 1 := by gcongr; omega
    have hres : IsSKdVAdaptedSolOn ℱ P ((k : ℝ≥0) + 1) u₀ Ψ (uk (k + 1)) :=
      ⟨fun t ht ↦ (huk_sol (k + 1)).1 t (ht.trans hk_le),
        fun ω ↦ ((huk_sol (k + 1)).2.1 ω).mono (Iic_subset_Iic.2 hk_le),
        (huk_sol (k + 1)).2.2.mono fun ω hω ↦
          hω.congr_mono hk_le (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩
    exact huk_uniq k (uk (k + 1)) hres
  let good : Set Ω := {ω |
    (∀ k : ℕ, IsSKdVMildSolOn none ((k : ℝ≥0) + 1) u₀ Ψ (uk k) ω) ∧
    (∀ k : ℕ, ∀ t ≤ (k : ℝ≥0) + 1, uk k t ω = uk (k + 1) t ω)}
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ good := by
    filter_upwards [ae_all_iff.2 (fun k ↦ (huk_sol k).2.2), ae_all_iff.2 hstep_eq] with ω h1 h2
    exact ⟨h1, h2⟩
  let bad : Set Ω := toMeasurable P goodᶜ
  have hPbad : P bad = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hgood_ae
  have hbad_F0 : MeasurableSet[ℱ 0] bad :=
    hβ.measurableSet_zero_of_null (measurableSet_toMeasurable P goodᶜ) hPbad
  have hgood_of_nbad {ω : Ω} (hω : ω ∉ bad) : ω ∈ good :=
    not_not.1 fun hng ↦ hω (subset_toMeasurable P goodᶜ hng)
  have hconsist {ω : Ω} (hg : ω ∈ good) {k m : ℕ} (hkm : k ≤ m) :
      ∀ t ≤ (k : ℝ≥0) + 1, uk k t ω = uk m t ω := by
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.le_zero.1 hkm
      subst hk0; exact fun _ _ ↦ rfl
    | succ m ihm =>
      rcases Nat.of_le_succ hkm with hle | rfl
      · intro t ht
        have htm : t ≤ (m : ℝ≥0) + 1 := ht.trans (by exact_mod_cast Nat.succ_le_succ hle)
        exact (ihm hle t ht).trans (hg.2 m t htm)
      · exact fun _ _ ↦ rfl
  let u : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦
    if ω ∈ bad then u₀ else uk (Nat.floor (t : ℝ)) t ω
  have ht_le_floor_succ (t : ℝ≥0) : t ≤ (Nat.floor (t : ℝ) : ℝ≥0) + 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; exact (Nat.lt_floor_add_one (t : ℝ)).le
  have hu_eq_on {ω : Ω} (hω : ω ∉ bad) (M : ℕ) {t : ℝ≥0} (ht : t ≤ (M : ℝ≥0) + 1) :
      u t ω = uk M t ω := by
    simp only [u, hω, ↓reduceIte]
    rcases le_total (Nat.floor (t : ℝ)) M with hle | hge
    · exact hconsist (hgood_of_nbad hω) hle t (ht_le_floor_succ t)
    · exact (hconsist (hgood_of_nbad hω) hge t ht).symm
  have hu_adapt (t : ℝ≥0) : StronglyMeasurable[ℱ t] (u t) := by
    let k := Nat.floor (t : ℝ)
    have heq : u t = bad.piecewise (fun _ ↦ u₀) (uk k t) :=
      funext fun ω ↦ by simp [u, k, Set.piecewise]
    rw [heq]
    exact stronglyMeasurable_const.piecewise (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hbad_F0)
      ((huk_sol k).1 t (ht_le_floor_succ t))
  have hu_cont (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ u t ω) := by
    by_cases hω : ω ∈ bad
    · have hz : (fun t : ℝ≥0 ↦ u t ω) = fun _ ↦ u₀ := funext fun t ↦ by simp [u, hω]
      rw [hz]; exact continuous_const
    · rw [continuous_iff_continuousAt]; intro t₀
      let M := Nat.floor (t₀ : ℝ)
      have ht₀_lt : t₀ < (M : ℝ≥0) + 1 := by
        rw [← NNReal.coe_lt_coe]; push_cast; exact Nat.lt_floor_add_one (t₀ : ℝ)
      have hc_M : ContinuousOn (fun t ↦ u t ω) (Iic ((M : ℝ≥0) + 1)) :=
        ((huk_sol M).2.1 ω).congr fun t ht ↦ hu_eq_on hω M ht
      exact hc_M.continuousAt (Iic_mem_nhds ht₀_lt)
  have hnbad : ∀ᵐ ω ∂P, ω ∉ bad := by rw [ae_iff]; simpa using hPbad
  have hu_glob_mild : ∀ᵐ ω ∂P, IsSKdVGlobalMildSol u₀ Ψ u ω := by
    filter_upwards [hnbad] with ω hω T
    let M := Nat.floor (T : ℝ)
    exact ((hgood_of_nbad hω).1 M).congr_mono (ht_le_floor_succ T)
      (fun _ _ ↦ rfl) (fun t ht ↦ (hu_eq_on hω M (ht.trans (ht_le_floor_succ T))).symm)
  have hu_glob_sol : IsSKdVAdaptedGlobalSol ℱ P u₀ Ψ u := ⟨hu_adapt, hu_cont, hu_glob_mild⟩
  have hu_mom_all (T : ℝ≥0) : HasContinuousSupMoment ℱ P T 2 u ∧
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ := by
    obtain ⟨uT, huT_sol, huT_sup, huT_en, huT_uniq⟩ := prop_GWP_on_interval hβ T u₀ hΦ (hΨ T)
    have hu_res : IsSKdVAdaptedSolOn ℱ P T u₀ Ψ u :=
      ⟨fun t _ ↦ hu_adapt t, fun ω ↦ (hu_cont ω).continuousOn,
        hu_glob_mild.mono fun _ hω ↦ hω T⟩
    have hae_eq := huT_uniq u hu_res
    have hae_sup : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T)) =ᵐ[P]
        fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖uT t ω‖) '' Iic T) := by
      filter_upwards [hae_eq] with ω hω
      congr 1; ext x; simp only [mem_image, mem_Iic]
      constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩
      · rw [hω t ht]
      · rw [hω t ht]
    have hu_sup_T : HasContinuousSupMoment ℱ P T 2 u :=
      ⟨fun t _ ↦ hu_adapt t, fun ω ↦ (hu_cont ω).continuousOn,
        huT_sup.memLp_sSup_norm.ae_eq hae_sup.symm⟩
    have hu_en_T : ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) ^ 2 ∂P ≤
        skdvEnergyBound u₀ T Φ := by
      have hsq_eq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) ^ 2) =ᵐ[P]
          fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖uT t ω‖) '' Iic T) ^ 2 :=
        hae_sup.mono fun _ h ↦ by dsimp only at h ⊢; rw [h]
      rw [integral_congr_ae hsq_eq]
      exact huT_en
    exact ⟨hu_sup_T, hu_en_T⟩
  have hu_uniq_all : ∀ v : ℝ≥0 → Ω → RealHSpaceZero 0,
      IsSKdVAdaptedGlobalSol ℱ P u₀ Ψ v → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, u t ω = v t ω := by
    intro v hv
    have hk_eq (k : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (k : ℝ≥0) + 1, u t ω = v t ω := by
      have hu_on : IsSKdVAdaptedSolOn ℱ P ((k : ℝ≥0) + 1) u₀ Ψ u :=
        ⟨fun t _ ↦ hu_adapt t, fun ω ↦ (hu_cont ω).continuousOn,
          hu_glob_mild.mono fun _ hω ↦ hω ((k : ℝ≥0) + 1)⟩
      have hv_on : IsSKdVAdaptedSolOn ℱ P ((k : ℝ≥0) + 1) u₀ Ψ v :=
        ⟨fun t _ ↦ hv.1 t, fun ω ↦ (hv.2.1 ω).continuousOn,
          hv.2.2.mono fun _ hω ↦ hω ((k : ℝ≥0) + 1)⟩
      exact skdv_unconditional_unique_on_interval hβ u₀ hΦ (hΨ ((k : ℝ≥0) + 1)) hu_on hv_on
    filter_upwards [ae_all_iff.2 hk_eq] with ω hω t
    exact hω (Nat.floor (t : ℝ)) t (ht_le_floor_succ t)
  exact ⟨u, hu_glob_sol, hu_mom_all, hu_uniq_all⟩

/-- **Theorem 1.2 (`THM:main`, `theorem_main_unconditional_gwp`)**:
Given a normal cylindrical Wiener process $(\mathcal{F}, \beta, P)$ on $L^2(\mathbb{T})$ and a
Hilbert–Schmidt operator $\Phi \in \mathrm{HS}(L^2(\mathbb{T}); L^2_0(\mathbb{T}))$, the periodic
stochastic Korteweg–de Vries equation (1.1) is unconditionally globally well-posed in
$L^2_0(\mathbb{T})$ (`IsUnconditionallyGloballyWellPosed`): there exists a global adapted
continuous stochastic convolution $\Psi = S(\cdot)\bm{\Psi}$ on $\mathbb{R}_+$ such that for every
initial datum $u_0 \in L^2_0(\mathbb{T})$, there exists an adapted process $u$ with paths in
$C(\mathbb{R}_+; L^2_0(\mathbb{T}))$ almost surely satisfying the global Duhamel formulation
`IsSKdVGlobalMildSol`, obeying finite second supremum moments on every compact $[0, T]$, and
pathwise unique in the entire class $C(\mathbb{R}_+; L^2_0(\mathbb{T}))$. -/
theorem theorem_main_unconditional_gwp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt) :
    ∃ Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0,
      (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (Ψinter t)) ∧
      (∀ ω, Continuous (fun t : ℝ≥0 ↦ Ψinter t ω)) ∧
      (∀ T : ℝ≥0, IsStochConvInterZero ℱ P β 0 Φ T Ψinter) ∧
      IsUnconditionallyGloballyWellPosed ℱ P 0
        (fun u₀ u ω ↦ IsSKdVGlobalMildSol u₀ (stochConvZeroOfInter 0 Ψinter) u ω) ∧
      (∀ u₀ : RealHSpaceZero 0,
        ∃ u : ℝ≥0 → Ω → RealHSpaceZero 0,
          IsSKdVAdaptedGlobalSol ℱ P u₀ (stochConvZeroOfInter 0 Ψinter) u ∧
          (∀ T : ℝ≥0, HasContinuousSupMoment ℱ P T 2 u ∧
            ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ) ∧
          (∀ v : ℝ≥0 → Ω → RealHSpaceZero 0,
            IsSKdVAdaptedGlobalSol ℱ P u₀ (stochConvZeroOfInter 0 Ψinter) v →
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0, u t ω = v t ω)) := by
  obtain ⟨Ψinter, hΨ_a, hΨ_c, _, hΨ_all⟩ := exists_global_stochConvInterZero hβ 0 hΦ
  refine ⟨Ψinter, hΨ_a, hΨ_c, hΨ_all, ?_, fun u₀ ↦ exists_skdv_adapted_global_sol hβ u₀ hΦ hΨ_all⟩
  intro u₀
  obtain ⟨u, hu_sol, _, hu_uniq⟩ := exists_skdv_adapted_global_sol hβ u₀ hΦ hΨ_all
  exact ⟨u, hu_sol.1, hu_sol.2.1, hu_sol.2.2,
    fun v hv_a hv_c hv_sol ↦ hu_uniq v ⟨hv_a, hv_c, hv_sol⟩⟩

/-- **Remark 1.3 (`REM:uniq`, `remark_uniq_global`)**:
Given any two global adapted solutions $u, v$ in $C(\mathbb{R}_+; L^2_0(\mathbb{T}))$ with the same
data $(u_0, \Phi)$ and full-probability solution events $\Sigma_u, \Sigma_v$, there exists a
measurable event $\Sigma \subseteq \Sigma_u \cap \Sigma_v$ of full probability $P(\Sigma) = 1$ on
which both $u(\omega)$ and $v(\omega)$ satisfy (1.2) globally and $u(t, \omega) = v(t, \omega)$ for
all $t \in \mathbb{R}_+$. -/
theorem remark_uniq_global {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : ∀ T : ℝ≥0, IsStochConvInterZero ℱ P β 0 Φ T Ψinter)
    {u v : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu : IsSKdVAdaptedGlobalSol ℱ P u₀ (stochConvZeroOfInter 0 Ψinter) u)
    (hv : IsSKdVAdaptedGlobalSol ℱ P u₀ (stochConvZeroOfInter 0 Ψinter) v)
    {Su Sv : Set Ω} (hSu : ∀ᵐ ω ∂P, ω ∈ Su) (hSv : ∀ᵐ ω ∂P, ω ∈ Sv) :
    ∃ S_uv : Set Ω, MeasurableSet S_uv ∧ P S_uv = 1 ∧ S_uv ⊆ Su ∩ Sv ∧
      ∀ ω ∈ S_uv,
        IsSKdVGlobalMildSol u₀ (stochConvZeroOfInter 0 Ψinter) u ω ∧
        IsSKdVGlobalMildSol u₀ (stochConvZeroOfInter 0 Ψinter) v ω ∧
        ∀ t : ℝ≥0, u t ω = v t ω := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨w, _, _, hw_uniq⟩ := exists_skdv_adapted_global_sol hβ u₀ hΦ hΨ
  have heq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, u t ω = v t ω := by
    filter_upwards [hw_uniq u hu, hw_uniq v hv] with ω huw hvw t
    exact (huw t).symm.trans (hvw t)
  let raw : Set Ω := {ω | ω ∈ Su ∧ ω ∈ Sv ∧
    IsSKdVGlobalMildSol u₀ (stochConvZeroOfInter 0 Ψinter) u ω ∧
    IsSKdVGlobalMildSol u₀ (stochConvZeroOfInter 0 Ψinter) v ω ∧
    ∀ t : ℝ≥0, u t ω = v t ω}
  have hraw_ae : ∀ᵐ ω ∂P, ω ∈ raw := by
    filter_upwards [hSu, hSv, hu.2.2, hv.2.2, heq] with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  let S_uv : Set Ω := (toMeasurable P rawᶜ)ᶜ
  have hmeas : MeasurableSet S_uv := (measurableSet_toMeasurable P rawᶜ).compl
  have hP1 : P S_uv = 1 :=
    (prob_compl_eq_one_iff (measurableSet_toMeasurable P rawᶜ)).2
      (by rw [measure_toMeasurable]; exact ae_iff.1 hraw_ae)
  have hsub_raw : S_uv ⊆ raw := fun ω hω ↦
    not_not.1 fun hn ↦ hω (subset_toMeasurable P rawᶜ hn)
  exact ⟨S_uv, hmeas, hP1, fun ω hω ↦ ⟨(hsub_raw hω).1, (hsub_raw hω).2.1⟩,
    fun ω hω ↦ (hsub_raw hω).2.2⟩

/-- **Unconditional local well-posedness (`skdv_unconditionally_well_posed_local`,
Definition 1.1 `\label{DEF:UU}`)**: periodic SKdV in $L^2_0(\mathbb{T})$ satisfies
`IsUnconditionallyWellPosedLocal`. -/
theorem skdv_unconditionally_well_posed_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : ∀ T : ℝ≥0, IsStochConvInterZero ℱ P β 0 Φ T Ψinter) :
    IsUnconditionallyWellPosedLocal ℱ P 0
      (fun u₀ τ u ω ↦ IsSKdVMildSolOn none τ u₀ (stochConvZeroOfInter 0 Ψinter) u ω) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro u₀
  obtain ⟨u, hu_sol, _, _⟩ := exists_skdv_adapted_global_sol hβ u₀ hΦ hΨ
  refine ⟨fun _ ↦ (1 : ℝ≥0), u, Eventually.of_forall fun _ ↦ one_pos, hu_sol.1, hu_sol.2.1,
    hu_sol.2.2.mono fun _ hω ↦ hω 1, ?_⟩
  intro v hv_a hv_c hv_sol
  have hu_on : IsSKdVAdaptedSolOn ℱ P 1 u₀ (stochConvZeroOfInter 0 Ψinter) u :=
    ⟨fun t _ ↦ hu_sol.1 t, fun ω ↦ (hu_sol.2.1 ω).continuousOn,
      hu_sol.2.2.mono fun _ hω ↦ hω 1⟩
  have hv_on : IsSKdVAdaptedSolOn ℱ P 1 u₀ (stochConvZeroOfInter 0 Ψinter) v :=
    ⟨fun t _ ↦ hv_a t, fun ω ↦ (hv_c ω).continuousOn, hv_sol⟩
  exact skdv_unconditional_unique_on_interval hβ u₀ hΦ (hΨ 1) hu_on hv_on

end GlobalWellPosedness

/-! ### Section 4: General Stopped/NF Producers and Non-Zero Concrete Solution Realizations -/

section ProducersAndRealizations

/-- General existence producer for `IsSKdVAdaptedSolStopped` on any bounded `ℱ`-stopping time
`τ ≤ T`. -/
theorem exists_skdv_adapted_sol_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {T : ℝ≥0} {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    (u₀ : RealHSpaceZero 0) {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter) :
    ∃ u : ℝ≥0 → Ω → RealHSpaceZero 0,
      IsSKdVAdaptedSolStopped ℱ P T τ u₀ (stochConvZeroOfInter 0 Ψinter) u ∧
      HasContinuousSupMoment ℱ P T 2 u := by
  obtain ⟨u, hu_sol, hu_sup, _, _⟩ := prop_GWP_on_interval hβ T u₀ hΦ hΨ
  exact ⟨u, ⟨hτ_le, hτ_stop, hu_sol.1, hu_sol.2.1,
    hu_sol.2.2.mono fun _ hω ↦ hω.congr_mono (hτ_le _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩, hu_sup⟩

/-- General existence producer for the global second-order stochastic normal-form equation
`IsGlobalStochNFOn` (eq. (3.22)) on $[0, T]$ via Proposition 5.2 and Lemma 5.1. -/
theorem exists_global_stochNF_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K : ℝ} (hK : 1 ≤ K) (T : ℝ≥0) (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter) :
    ∃ u : ℝ≥0 → Ω → RealHSpaceZero 0,
      IsSKdVAdaptedSolOn ℱ P T u₀ (stochConvZeroOfInter 0 Ψinter) u ∧
      IsGlobalStochNFOn ℱ P β K none T u₀ Φ Ψinter (interactionRep u) := by
  obtain ⟨u, hu_sol, _, _, _⟩ := prop_GWP_on_interval hβ T u₀ hΦ hΨ
  exact ⟨u, hu_sol, lemma_deri hβ hK u₀ hΦ hΨ hu_sol⟩

/-- General existence producer for the stopped second-order stochastic normal-form equation
`IsStoppedStochNFOn` up to `hitTime T R u`. -/
theorem exists_stopped_stochNF_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K R : ℝ} (hK : 1 ≤ K) (T : ℝ≥0) (u₀ : RealHSpaceZero 0) (hu₀ : ‖u₀‖ + 1 ≤ R)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter) :
    ∃ (u : ℝ≥0 → Ω → RealHSpaceZero 0) (τ : Ω → ℝ≥0),
      (∀ ω, τ ω ≤ T) ∧
      (∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) ∧
      IsStoppedStochNFOn ℱ P β K none T τ u₀ Φ Ψinter (interactionRep u) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨u, hu_sol, _, _, _⟩ := prop_GWP_on_interval hβ T u₀ hΦ hΨ
  have hΨ0 : ∀ ω, stochConvZeroOfInter 0 Ψinter 0 ω = 0 := fun ω ↦ by
    rw [stochConvZeroOfInter_apply, (isStochConvInterZero_iff.1 hΨ).eval_zero ω, map_zero]
  let A : Set Ω := (fun ω ↦ ‖u 0 ω - u₀‖) ⁻¹' Ioi (0 : ℝ)
  have hA_F0 : MeasurableSet[ℱ 0] A :=
    isOpen_Ioi.measurableSet.preimage
      ((continuous_norm.comp (continuous_id.sub continuous_const)).comp_stronglyMeasurable
        (hu_sol.1 0 (zero_le : (0 : ℝ≥0) ≤ T))).measurable
  have hA_ae : ∀ᵐ ω ∂P, ω ∉ A := by
    filter_upwards [hu_sol.2.2] with ω hω
    simp [A, skdv_mild_eval_zero le_rfl (hu_sol.2.1 ω) (hΨ0 ω) hω]
  let u' : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦ if ω ∈ A then u₀ else u t ω
  have hu'_0 : ∀ ω, u' 0 ω = u₀ := fun ω ↦ by
    by_cases h : ω ∈ A
    · simp [u', h]
    · simp only [u', h, ↓reduceIte]; exact sub_eq_zero.1 (norm_le_zero_iff.1 (not_lt.1 h))
  have hu'_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u' t) := fun t ht ↦ by
    have heq : u' t = A.piecewise (fun _ ↦ u₀) (u t) := funext fun ω ↦ by simp [u', Set.piecewise]
    rw [heq]
    exact stronglyMeasurable_const.piecewise
      (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hA_F0) (hu_sol.1 t ht)
  have hu'_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u' t ω) (Iic T) := fun ω ↦ by
    by_cases h : ω ∈ A
    · simpa [u', h] using (continuousOn_const : ContinuousOn (fun _ : ℝ≥0 ↦ u₀) (Iic T))
    · simpa [u', h] using hu_sol.2.1 ω
  let τ : Ω → ℝ≥0 := hitTime T R u'
  have hτ_le : ∀ ω, τ ω ≤ T := hitTime_le T R u'
  have hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t} :=
    fun t ht ↦ measurableSet_hitTime_le ht R hu'_a hu'_c
  have hbd : ∀ t ≤ T, ∀ ω, ‖u' (min t (τ ω)) ω‖ ≤ R := fun t _ ω ↦
    norm_le_of_le_hitTime_of_init_le (hu'_c ω) (by rw [hu'_0 ω]; linarith) (min_le_right t (τ ω))
  have hsol' : ∀ᵐ ω ∂P, IsSKdVMildSolOn none (τ ω) u₀ (stochConvZeroOfInter 0 Ψinter) u' ω := by
    filter_upwards [hu_sol.2.2, hA_ae] with ω hω hnA
    exact hω.congr_mono (hτ_le ω) (fun _ _ ↦ rfl) (fun s _ ↦ by simp [u', hnA])
  exact ⟨u', τ, hτ_le, hτ_stop,
    stopped_skdv_implies_stochNF hβ hK none u₀ hΦ hΨ hu'_a hu'_c hτ_le hτ_stop hbd hsol'⟩

/-- General existence producer for `IsTruncStochNFSolStopped` on any bounded `ℱ`-stopping time
`τ ≤ T`. -/
theorem exists_truncNF_stopped_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K R : ℝ} (hR : 0 < R) (hK : truncNFModThreshold R ≤ K) (M : Option ℕ)
    {T : ℝ≥0} {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    (u₀ : RealHSpaceZero 0) {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter) :
    ∃ u : ℝ≥0 → Ω → RealHSpaceZero 0,
      HasContinuousSupMoment ℱ P T 2 u ∧
      IsTruncStochNFSolStopped ℱ P β K M R T τ u₀ Φ Ψinter u := by
  obtain ⟨u, hu_sup, hu_sol⟩ := exists_truncNF_sol hβ hR hK M T u₀ hΦ hΨ
  exact ⟨u, hu_sup, hu_sol.toStopped hβ hτ_le hτ_stop⟩

/-- Canonical non-zero cosine mode $\mathbf{P}_{\ne 0}(e_1^{\mathbb{R}}) = \sqrt{2} \cos x
\in L^2_0(\mathbb{T})$. -/
def cosineModeOne : RealHSpaceZero 0 :=
  projNonzeroReal 0 (realFourierBasis 1)

theorem cosineModeOne_coeff_one_ne_zero : cosineModeOne.coeff 1 ≠ 0 := by
  unfold cosineModeOne
  simp only [coeff_projNonzeroReal, one_ne_zero, ↓reduceIte,
    coeff_realFourierBasis_pos zero_lt_one 1]
  exact inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 zero_lt_two))

theorem cosineModeOne_ne_zero : cosineModeOne ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : RealHSpaceZero 0 ↦ f.coeff 1) h0
  rw [RealHSpaceZero.coeff_zero] at hc
  exact cosineModeOne_coeff_one_ne_zero hc

/-- Canonical non-zero Hilbert–Schmidt noise operator $\Phi_1 = \mathbf{P}_1 \mathbf{P}_{\ne 0}
\in \mathrm{HS}(L^2(\mathbb{T}); L^2_0(\mathbb{T}))$. -/
def nonzeroHSNoiseOp : RealHSpace 0 →L[ℝ] RealHSpaceZero 0 :=
  hsTruncZero 0 1 (projNonzeroReal 0)

theorem nonzeroHSNoiseOp_isHilbertSchmidt : nonzeroHSNoiseOp.IsHilbertSchmidt :=
  hsTruncZero_isHilbertSchmidt 0 1 (projNonzeroReal 0)

theorem nonzeroHSNoiseOp_ne_zero : nonzeroHSNoiseOp ≠ 0 := by
  intro h0
  have happ := congrArg (fun L : RealHSpace 0 →L[ℝ] RealHSpaceZero 0 ↦
    (L (realFourierBasis 1)).coeff 1) h0
  have hlhs : (nonzeroHSNoiseOp (realFourierBasis 1)).coeff 1 = cosineModeOne.coeff 1 := by
    unfold nonzeroHSNoiseOp cosineModeOne
    simp [hsTruncZero_realFourierBasis]
  rw [hlhs, zero_apply, RealHSpaceZero.coeff_zero] at happ
  exact cosineModeOne_coeff_one_ne_zero happ

/-- Unconditional concrete non-zero global SKdV solution realization (`u₀ ≠ 0`, `Φ ≠ 0`,
`¬ (u 0 =ᵐ[P] 0)`, `u ≠ 0`) under standard Lean axioms. -/
theorem exists_nontrivial_skdv_global_sol :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : ℤ → ℝ≥0 → Ω → ℝ)
      (u₀ : RealHSpaceZero 0) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0)
      (Ψ u : ℝ≥0 → Ω → RealHSpaceZero 0),
      @IsNormalCylindricalBrownian Ω ℤ mΩ ℱ β P ∧
      u₀ ≠ 0 ∧ Φ ≠ 0 ∧ Φ.IsHilbertSchmidt ∧
      @IsSKdVAdaptedGlobalSol Ω mΩ ℱ P u₀ Ψ u ∧
      ¬ (u 0 =ᵐ[P] 0) ∧ u ≠ 0 := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian ℤ
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨Ψinter, _, _, hΨ_all, _, hex_u⟩ :=
    theorem_main_unconditional_gwp hβ nonzeroHSNoiseOp_isHilbertSchmidt
  obtain ⟨u, hu_glob, _, _⟩ := hex_u cosineModeOne
  have hΨ0 : ∀ ω, stochConvZeroOfInter 0 Ψinter 0 ω = 0 := fun ω ↦ by
    rw [stochConvZeroOfInter_apply, (isStochConvInterZero_iff.1 (hΨ_all 1)).eval_zero ω, map_zero]
  have hu0_ae : ∀ᵐ ω ∂P, u 0 ω = cosineModeOne :=
    hu_glob.2.2.mono fun ω hω ↦
      skdv_mild_eval_zero le_rfl (hu_glob.2.1 ω).continuousOn (hΨ0 ω) (hω 1)
  have hnot_ae0 : ¬ (u 0 =ᵐ[P] 0) := fun hae0 ↦ by
    obtain ⟨ω, h1, h2⟩ := (hu0_ae.and hae0).exists
    exact cosineModeOne_ne_zero (h1.symm.trans h2)
  have hu_ne0 : u ≠ 0 := fun h0 ↦ hnot_ae0 (by simp [h0])
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, β, cosineModeOne, nonzeroHSNoiseOp,
    stochConvZeroOfInter 0 Ψinter, u, hβ, cosineModeOne_ne_zero, nonzeroHSNoiseOp_ne_zero,
    nonzeroHSNoiseOp_isHilbertSchmidt, hu_glob, hnot_ae0, hu_ne0⟩

/-- Unconditional concrete non-zero interval SKdV solution realization (`IsSKdVAdaptedSolOn` and
`IsSKdVMildSolOn` with `u₀ ≠ 0`, `Φ ≠ 0`, `u ≠ 0`). -/
theorem exists_nontrivial_skdv_adapted_sol :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : ℤ → ℝ≥0 → Ω → ℝ)
      (u₀ : RealHSpaceZero 0) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0)
      (Ψ u : ℝ≥0 → Ω → RealHSpaceZero 0),
      @IsNormalCylindricalBrownian Ω ℤ mΩ ℱ β P ∧
      u₀ ≠ 0 ∧ Φ ≠ 0 ∧ Φ.IsHilbertSchmidt ∧
      @IsSKdVAdaptedSolOn Ω mΩ ℱ P 1 u₀ Ψ u ∧
      (∀ᵐ ω ∂P, IsSKdVMildSolOn none 1 u₀ Ψ u ω) ∧
      ¬ (u 0 =ᵐ[P] 0) ∧ u ≠ 0 := by
  obtain ⟨Ω, mΩ, hN, P, ℱ, β, u₀, Φ, Ψ, u, hβ, hu0, hΦ0, hΦ, hu_glob, hnae, hne⟩ :=
    exists_nontrivial_skdv_global_sol
  let _ : MeasurableSpace Ω := mΩ
  have hon : IsSKdVAdaptedSolOn ℱ P 1 u₀ Ψ u :=
    ⟨fun t _ ↦ hu_glob.1 t, fun ω ↦ (hu_glob.2.1 ω).continuousOn,
      hu_glob.2.2.mono fun _ hω ↦ hω 1⟩
  exact ⟨Ω, mΩ, hN, P, ℱ, β, u₀, Φ, Ψ, u, hβ, hu0, hΦ0, hΦ, hon, hon.2.2, hnae, hne⟩

/-- Unconditional concrete non-zero stopped SKdV solution realization (`IsSKdVAdaptedSolStopped`
with `u₀ ≠ 0`, `Φ ≠ 0`, `u ≠ 0`). -/
theorem exists_nontrivial_skdv_stopped_sol :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : ℤ → ℝ≥0 → Ω → ℝ)
      (τ : Ω → ℝ≥0) (u₀ : RealHSpaceZero 0) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0)
      (Ψ u : ℝ≥0 → Ω → RealHSpaceZero 0),
      @IsNormalCylindricalBrownian Ω ℤ mΩ ℱ β P ∧
      (∀ ω, 0 < τ ω) ∧ u₀ ≠ 0 ∧ Φ ≠ 0 ∧ Φ.IsHilbertSchmidt ∧
      @IsSKdVAdaptedSolStopped Ω mΩ ℱ P 1 τ u₀ Ψ u ∧ u ≠ 0 := by
  obtain ⟨Ω, mΩ, hN, P, ℱ, β, u₀, Φ, Ψ, u, hβ, hu0, hΦ0, hΦ, hon, _, _, hne⟩ :=
    exists_nontrivial_skdv_adapted_sol
  let _ : MeasurableSpace Ω := mΩ
  exact ⟨Ω, mΩ, hN, P, ℱ, β, fun _ ↦ 1, u₀, Φ, Ψ, u, hβ, fun _ ↦ one_pos, hu0, hΦ0, hΦ,
    ⟨fun _ ↦ le_rfl, fun _ ht ↦ measurableSet_det_stop_le 1 ht, hon.1, hon.2.1, hon.2.2⟩, hne⟩

/-- Unconditional concrete non-zero truncated normal-form solution realization
(`IsTruncStochNFSolOn` and `IsTruncStochNFSolStopped` with `u₀ ≠ 0`, `Φ ≠ 0`, `u ≠ 0`). -/
theorem exists_nontrivial_truncNF_sol :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : ℤ → ℝ≥0 → Ω → ℝ)
      (K R : ℝ) (u₀ : RealHSpaceZero 0) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0)
      (Ψinter u : ℝ≥0 → Ω → RealHSpaceZero 0),
      @IsNormalCylindricalBrownian Ω ℤ mΩ ℱ β P ∧
      0 < R ∧ truncNFModThreshold R ≤ K ∧ u₀ ≠ 0 ∧ Φ ≠ 0 ∧ Φ.IsHilbertSchmidt ∧
      @IsTruncStochNFSolOn Ω mΩ ℱ P β K none R 1 u₀ Φ Ψinter u ∧
      @IsTruncStochNFSolStopped Ω mΩ ℱ P β K none R 1 (fun _ ↦ 1) u₀ Φ Ψinter u ∧
      u ≠ 0 := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian ℤ
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨Ψinter, hΨ⟩ := exists_isStochConvInterZero hβ 0 nonzeroHSNoiseOp_isHilbertSchmidt 1
  let R : ℝ := ‖cosineModeOne‖ + 2
  have hR_pos : 0 < R := by dsimp only [R]; positivity [norm_nonneg cosineModeOne]
  let K : ℝ := truncNFModThreshold R
  obtain ⟨u, _, hsol⟩ := exists_truncNF_sol hβ hR_pos (le_rfl : truncNFModThreshold R ≤ K)
    none 1 cosineModeOne nonzeroHSNoiseOp_isHilbertSchmidt hΨ
  have hu_ne : u ≠ 0 := by
    intro h0
    rcases hsol with ⟨I2, I31, I32, hI2, hI31, hI32, heq⟩
    obtain ⟨ω, hω⟩ := heq.exists
    have he0 := hω 0 (zero_le : (0 : ℝ≥0) ≤ 1)
    rw [truncNFRhs_zero K none R cosineModeOne ((zeroMeanInclusion 0).comp nonzeroHSNoiseOp)
      ((isStochConvInterZero_iff.1 hΨ).eval_zero ω) (hI2.eval_zero ω) (hI31.eval_zero ω)
      (hI32.eval_zero ω)] at he0
    rw [h0] at he0
    exact cosineModeOne_ne_zero he0.symm
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, β, K, R, cosineModeOne, nonzeroHSNoiseOp, Ψinter, u, hβ,
    hR_pos, le_rfl, cosineModeOne_ne_zero, nonzeroHSNoiseOp_ne_zero,
    nonzeroHSNoiseOp_isHilbertSchmidt, hsol,
    hsol.toStopped hβ (fun _ ↦ le_rfl) (fun _ ht ↦ measurableSet_det_stop_le 1 ht), hu_ne⟩

end ProducersAndRealizations

end Papers.arxiv_2610_29935
