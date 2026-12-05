module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.ActorObjectiveConvexity

/-!
# Constrained Minimizers, Optimality, and Projected Gradient Contraction

Constrained parameter minimizers $w_*^n$, $w_{\mathrm{G},*}^n$ on $\mathfrak{B}(\mathrm{R})$,
their existence/uniqueness/variational optimality properties, quadratic growth, projected-gradient
fixed-point characterization, one-step contraction, and $L$-smoothness suboptimality bound for
*An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`):

* `actorObjMinimizer`, `actorMinimizer`, `gibbsMinimizer`: constrained minimizers on
  $\mathfrak{B}(\mathrm{R})$ and attainment `actorApproxError_eq_actorObjective_actorMinimizer`.
* `firstOrderOpt_of_isMinOn_convex`, `half_mul_norm_sub_sq_le_of_strongConvexOn_isMinOn`,
  `projClosedBall_sub_smul_grad_eq_of_isMinOn`, `eq_of_isMinOn_strongConvexOn`.
* `sq_norm_projClosedBall_grad_step_sub_le`, `sub_le_gradBound_add_mul_norm_of_hasLipschitzGrad`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Section 9 (Eq. (934)–(981)).
  * Appendix E & F (Eq. (1331)–(1337), Eq. (1559)–(1716), Eq. (1814)–(1840)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology

/-! ### Constrained minimizers $w_*^n$, $w_{\mathrm{G},*}^n$ on $\mathfrak{B}(\mathrm{R})$ -/

/-- Canonical constrained minimizer of `f` over $\mathfrak{B}(\mathrm{R})$, defaulting to `0` when
no minimizer exists. Under `0 ≤ R` and `ContinuousOn f (paramBall d R)`, compactness of
`paramBall d R` yields a genuine constrained minimizer. -/
def actorObjMinimizer {d : ℕ} (R : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  let _ : Decidable (∃ w ∈ paramBall d R, IsMinOn f (paramBall d R) w) :=
    Classical.propDecidable _
  if h : ∃ w ∈ paramBall d R, IsMinOn f (paramBall d R) w then h.choose else 0

theorem actorObjMinimizer_mem {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (paramBall d R)) :
    actorObjMinimizer R f ∈ paramBall d R := by
  have hex : ∃ w ∈ paramBall d R, IsMinOn f (paramBall d R) w :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hR) hf
  dsimp only [actorObjMinimizer]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.1

theorem isMinOn_actorObjMinimizer {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (paramBall d R)) :
    IsMinOn f (paramBall d R) (actorObjMinimizer R f) := by
  have hex : ∃ w ∈ paramBall d R, IsMinOn f (paramBall d R) w :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hR) hf
  dsimp only [actorObjMinimizer]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2

/-- Constrained mirror-target minimizer
$w_*^n \in \arg\min_{w \in \mathfrak{B}(\mathrm{R})} J_n(w, \pi^n)$. -/
def actorMinimizer {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  actorObjMinimizer R fun w ↦
    actorObjective x hx σ (replayIter mdp x hx σ R χ lam h ρ w₀ QHat n) w
      (mirrorTarget mdp lam QHat n)

theorem actorMinimizer_def {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    actorMinimizer mdp x hx σ R χ lam h ρ w₀ QHat n =
      actorObjMinimizer R (fun w ↦
        actorObjective x hx σ (replayIter mdp x hx σ R χ lam h ρ w₀ QHat n) w
          (mirrorTarget mdp lam QHat n)) := by rfl

/-- Constrained Gibbs-target minimizer
$w_{\mathrm{G},*}^n \in \arg\min_{w \in \mathfrak{B}(\mathrm{R})} J_n(w, \pi_{\mathrm{G}}^n)$. -/
def gibbsMinimizer {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  actorObjMinimizer R fun w ↦
    actorObjective x hx σ (gibbsReplayIter mdp x hx σ R χ lam h ρ w₀ QHat n) w
      (gibbsTarget mdp QHat n)

theorem gibbsMinimizer_def {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    gibbsMinimizer mdp x hx σ R χ lam h ρ w₀ QHat n =
      actorObjMinimizer R (fun w ↦
        actorObjective x hx σ (gibbsReplayIter mdp x hx σ R χ lam h ρ w₀ QHat n) w
          (gibbsTarget mdp QHat n)) := by rfl

theorem actorMinimizer_mem_and_isMinOn {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} (hR : 0 ≤ R)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let wStar := actorMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    let ρn := replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    wStar ∈ paramBall d R ∧
      IsMinOn (fun w ↦ actorObjective x hx_meas σ ρn w (mirrorTarget mdp lam QHat n))
        (paramBall d R) wStar := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have : IsProbabilityMeasure (replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n) :=
    isProbabilityMeasure_replayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n
  have hcont : Continuous fun w ↦
      actorObjective x hx_meas σ (replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n) w
        (mirrorTarget mdp lam QHat n) := by
    rw [mirrorTarget_eq_gibbsKernel]
    exact (differentiable_actorObjective_gibbsKernel hx hσ _ _).continuous
  rw [actorMinimizer_def]
  exact ⟨actorObjMinimizer_mem hR hcont.continuousOn,
    isMinOn_actorObjMinimizer hR hcont.continuousOn⟩

theorem gibbsMinimizer_mem_and_isMinOn {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} (hR : 0 ≤ R)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let wStar := gibbsMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    let ρn := gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    wStar ∈ paramBall d R ∧
      IsMinOn (fun w ↦ actorObjective x hx_meas σ ρn w (gibbsTarget mdp QHat n))
        (paramBall d R) wStar := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have : IsProbabilityMeasure (gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n) :=
    isProbabilityMeasure_gibbsReplayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n
  have hcont : Continuous fun w ↦
      actorObjective x hx_meas σ (gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n) w
        (gibbsTarget mdp QHat n) := by
    rw [gibbsTarget_eq_gibbsKernel]
    exact (differentiable_actorObjective_gibbsKernel hx hσ _ _).continuous
  rw [gibbsMinimizer_def]
  exact ⟨actorObjMinimizer_mem hR hcont.continuousOn,
    isMinOn_actorObjMinimizer hR hcont.continuousOn⟩

/-- Attainment of the Gaussian approximation error
(`main_arxiv.tex` L981): $\varepsilon_{\mathrm{act}}^n = J_n(w_*^n, \pi^n)$. -/
theorem actorApproxError_eq_actorObjective_actorMinimizer {S : Type*} [MeasurableSpace S]
    {M d : ℕ} (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} (hR : 0 ≤ R)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let ρn := replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    let wStar := actorMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    actorApproxError x hx_meas σ R ρn (mirrorTarget mdp lam QHat n) =
      actorObjective x hx_meas σ ρn wStar (mirrorTarget mdp lam QHat n) := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  obtain ⟨hw_mem, hw_min⟩ := actorMinimizer_mem_and_isMinOn mdp hx hσ hR hχ₀ hχ₁ h ρ w₀ QHat n
  have : Nonempty (paramBall d R) := ⟨⟨_, hw_mem⟩⟩
  rw [actorApproxError_def]
  exact le_antisymm
    (ciInf_le ⟨_, Set.forall_mem_range.mpr fun w : paramBall d R ↦ hw_min w.2⟩ ⟨_, hw_mem⟩)
    (le_ciInf fun w ↦ hw_min w.2)

/-! ### Constrained optimality, quadratic growth, and one-step contraction -/

/-- First-order optimality condition (`\label{eq:actor_projected_optimality}`, Eq. (1561)):
if $w_* \in s$ minimizes a differentiable $f$ over a convex set $s$, then
$\langle \nabla f(w_*), w - w_* \rangle \ge 0$ for every $w \in s$. -/
theorem firstOrderOpt_of_isMinOn_convex {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : Convex ℝ s) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ s) (hmin : IsMinOn f s wStar)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ s) :
    0 ≤ ⟪gradient f wStar, w - wStar⟫ := by
  let φ : ℝ → ℝ := fun t ↦ f (wStar + t • (w - wStar))
  have hderiv : HasDerivAt φ ⟪gradient f wStar, w - wStar⟫ 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ wStar + t • (w - wStar)) (w - wStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - wStar)).const_add wStar
    have hgrad : HasFDerivAt f
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f wStar))
        (wStar + (0 : ℝ) • (w - wStar)) := by
      simpa using (hf wStar).hasGradientAt.hasFDerivAt
    have hc := hgrad.comp_hasDerivAt 0 hl
    rw [InnerProductSpace.toDual_apply_apply] at hc
    exact hc
  have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : wStar + t • (w - wStar) ∈ s := by
      rw [show wStar + t • (w - wStar) = (1 - t) • wStar + t • w by module]
      exact hs hwStar hw (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hdiff : 0 ≤ φ t - φ 0 := sub_nonneg.mpr (by simpa [φ] using hmin hmem)
    simp only [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) hdiff
  exact ge_of_tendsto hderiv.tendsto_slope_zero_right hnonneg

/-- Constrained quadratic growth from `StrongConvexOn` and `IsMinOn` on a convex set
(`\label{eq:quadratic_growth_actor_minimiser}`, Eq. (1332)). -/
theorem half_mul_norm_sub_sq_le_of_strongConvexOn_isMinOn {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_sc : StrongConvexOn s κ f) (hf_diff : Differentiable ℝ f)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ s) (hmin : IsMinOn f s wStar)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ s) :
    (κ / 2) * ‖w - wStar‖ ^ 2 ≤ f w - f wStar := by
  have hopt := firstOrderOpt_of_isMinOn_convex hf_sc.1 hf_diff hwStar hmin hw
  have hineq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (f (wStar + t • (w - wStar)) - f wStar) / t ≤
        (f w - f wStar) - (κ / 2) * (1 - t) * ‖w - wStar‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb := hf_sc.2 hwStar hw (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hpt : (1 - t) • wStar + t • w = wStar + t • (w - wStar) := by module
    rw [hpt, norm_sub_rev] at hcomb
    have hsub : f (wStar + t • (w - wStar)) - f wStar ≤
        t * (f w - f wStar) - (κ / 2) * (1 - t) * t * ‖w - wStar‖ ^ 2 := by
      simp only [smul_eq_mul] at hcomb
      linarith
    have hdiv := div_le_div_of_nonneg_right hsub ht.1.le
    have ht_ne := ht.1.ne'
    calc (f (wStar + t • (w - wStar)) - f wStar) / t
        ≤ (t * (f w - f wStar) - (κ / 2) * (1 - t) * t * ‖w - wStar‖ ^ 2) / t := hdiv
      _ = (f w - f wStar) - (κ / 2) * (1 - t) * ‖w - wStar‖ ^ 2 := by field_simp
  have hlhs : Tendsto (fun t : ℝ ↦ (f (wStar + t • (w - wStar)) - f wStar) / t) (𝓝[>] 0)
      (𝓝 ⟪gradient f wStar, w - wStar⟫) := by
    have hl : HasDerivAt (fun t : ℝ ↦ wStar + t • (w - wStar)) (w - wStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - wStar)).const_add wStar
    have hgrad : HasFDerivAt f
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f wStar))
        (wStar + (0 : ℝ) • (w - wStar)) := by
      simpa using (hf_diff wStar).hasGradientAt.hasFDerivAt
    have hc := hgrad.comp_hasDerivAt 0 hl
    refine hc.tendsto_slope_zero_right.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [zero_add, smul_eq_mul, inv_mul_eq_div]
  have hrhs : Tendsto (fun t : ℝ ↦ (f w - f wStar) - (κ / 2) * (1 - t) * ‖w - wStar‖ ^ 2)
      (𝓝[>] 0) (𝓝 ((f w - f wStar) - (κ / 2) * (1 - 0) * ‖w - wStar‖ ^ 2)) :=
    ((tendsto_const_nhds.sub ((tendsto_const_nhds.mul
      (tendsto_const_nhds.sub tendsto_id)).mul tendsto_const_nhds))).mono_left
      nhdsWithin_le_nhds
  have hlim := le_of_tendsto_of_tendsto hlhs hrhs hineq
  simp only [sub_zero, mul_one] at hlim
  linarith

/-- Projected gradient fixed-point characterization (`main_arxiv.tex` Eq. (1570)): if $w_* \in
\mathfrak{B}(\mathrm{R})$ minimizes a differentiable $f$ over $\mathfrak{B}(\mathrm{R})$ and
$h \ge 0$, then $\mathcal{P}_{\mathfrak{B}(\mathrm{R})}(w_* - h \nabla f(w_*)) = w_*$. -/
theorem projClosedBall_sub_smul_grad_eq_of_isMinOn {d : ℕ} {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ paramBall d R)
    (hmin : IsMinOn f (paramBall d R) wStar) :
    TauCeti.projClosedBall 0 R (wStar - h • gradient f wStar) = wStar := by
  let z := TauCeti.projClosedBall 0 R (wStar - h • gradient f wStar)
  have hz_mem : z ∈ paramBall d R := TauCeti.mem_closedBall_projClosedBall hR _
  have hproj := TauCeti.inner_sub_projClosedBall_nonpos 0 R (wStar - h • gradient f wStar) hwStar
  have hopt := firstOrderOpt_of_isMinOn_convex (convex_closedBall 0 R) hf hwStar hmin hz_mem
  have hre : (wStar - h • gradient f wStar) - z = (wStar - z) - h • gradient f wStar := by abel
  change ⟪(wStar - h • gradient f wStar) - z, wStar - z⟫ ≤ 0 at hproj
  rw [hre, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
    ← neg_sub z wStar, inner_neg_right] at hproj
  have hnw : ‖-(z - wStar)‖ = ‖wStar - z‖ := by rw [neg_sub]
  rw [hnw] at hproj
  have hsq_le : ‖wStar - z‖ ^ 2 ≤ 0 := by nlinarith
  have h0 : wStar - z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
  exact (sub_eq_zero.mp h0).symm

/-- Uniqueness of constrained minimizer on $\mathfrak{B}(\mathrm{R})$ under $\kappa > 0$. -/
theorem eq_of_isMinOn_strongConvexOn {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (hκ : 0 < κ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_sc : StrongConvexOn s κ f) (hf_diff : Differentiable ℝ f)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw₁ : w₁ ∈ s) (hmin₁ : IsMinOn f s w₁)
    (hw₂ : w₂ ∈ s) (hmin₂ : IsMinOn f s w₂) : w₁ = w₂ := by
  have hle := half_mul_norm_sub_sq_le_of_strongConvexOn_isMinOn hf_sc hf_diff hw₂ hmin₂ hw₁
  have hfn : f w₁ - f w₂ ≤ 0 := sub_nonpos.mpr (hmin₁ hw₂)
  have hκ2 : 0 < κ / 2 := half_pos hκ
  have hsq : ‖w₁ - w₂‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- **One-step projected gradient contraction** (`main_arxiv.tex` Eq. (1580)–(1716)):
under $\kappa$-cocoercive $L$-smoothness with $0 < \kappa \le L$ and $0 < h$, $h L < 1$,
$\|\mathcal{P}_{\mathfrak{B}(\mathrm{R})}(w - h \nabla f(w)) - w_*\|^2 \le
(1 - h\kappa) \|w - w_*\|^2$. -/
theorem sq_norm_projClosedBall_grad_step_sub_le {d : ℕ} {R κ L h : ℝ}
    (hR : 0 ≤ R) (hκ : 0 < κ) (hκL : κ ≤ L) (hh₀ : 0 < h) (hhL : h * L < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    {wPrev wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ paramBall d R)
    (hmin : IsMinOn f (paramBall d R) wStar)
    (hcoco : (κ * L / (κ + L)) * ‖wPrev - wStar‖ ^ 2 +
        (1 / (κ + L)) * ‖gradient f wPrev - gradient f wStar‖ ^ 2 ≤
      ⟪gradient f wPrev - gradient f wStar, wPrev - wStar⟫) :
    ‖TauCeti.projClosedBall 0 R (wPrev - h • gradient f wPrev) - wStar‖ ^ 2 ≤
      (1 - h * κ) * ‖wPrev - wStar‖ ^ 2 := by
  have hL : 0 < L := lt_of_lt_of_le hκ hκL
  have hκL_pos : 0 < κ + L := add_pos hκ hL
  set g := gradient f wPrev - gradient f wStar
  have hfix : wStar = TauCeti.projClosedBall 0 R (wStar - h • gradient f wStar) :=
    (projClosedBall_sub_smul_grad_eq_of_isMinOn hR hh₀.le hf_diff hwStar hmin).symm
  have hnonexp : ‖TauCeti.projClosedBall 0 R (wPrev - h • gradient f wPrev) - wStar‖ ≤
      ‖(wPrev - wStar) - h • g‖ := by
    conv_lhs => rw [hfix]
    calc ‖TauCeti.projClosedBall 0 R (wPrev - h • gradient f wPrev) -
            TauCeti.projClosedBall 0 R (wStar - h • gradient f wStar)‖
        ≤ ‖(wPrev - h • gradient f wPrev) - (wStar - h • gradient f wStar)‖ :=
          TauCeti.norm_projClosedBall_sub_projClosedBall_le 0 hR _ _
      _ = ‖(wPrev - wStar) - h • g‖ := by congr 1; dsimp only [g]; rw [smul_sub]; abel
  have hsq : ‖TauCeti.projClosedBall 0 R (wPrev - h • gradient f wPrev) - wStar‖ ^ 2 ≤
      ‖wPrev - wStar‖ ^ 2 - 2 * h * ⟪g, wPrev - wStar⟫ + h ^ 2 * ‖g‖ ^ 2 := by
    calc ‖TauCeti.projClosedBall 0 R (wPrev - h • gradient f wPrev) - wStar‖ ^ 2
        ≤ ‖(wPrev - wStar) - h • g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
      _ = ‖wPrev - wStar‖ ^ 2 - 2 * ⟪wPrev - wStar, h • g⟫ + ‖h • g‖ ^ 2 :=
          norm_sub_sq_real _ _
      _ = ‖wPrev - wStar‖ ^ 2 - 2 * h * ⟪g, wPrev - wStar⟫ + h ^ 2 * ‖g‖ ^ 2 := by
          rw [real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_of_nonneg hh₀.le,
            mul_pow]
          ring
  have hcoco2 : (2 * h * κ * L / (κ + L)) * ‖wPrev - wStar‖ ^ 2 +
      (2 * h / (κ + L)) * ‖g‖ ^ 2 ≤ 2 * h * ⟪g, wPrev - wStar⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hcoco (by positivity : 0 ≤ 2 * h)
    nlinarith [show 2 * h * (κ * L / (κ + L)) = 2 * h * κ * L / (κ + L) by ring,
      show 2 * h * (1 / (κ + L)) = 2 * h / (κ + L) by ring]
  have hgrad_coef : h ^ 2 - 2 * h / (κ + L) ≤ 0 := by
    refine nonpos_of_mul_nonpos_left ?_ hκL_pos
    have h1 : (h ^ 2 - 2 * h / (κ + L)) * (κ + L) = h * (h * (κ + L) - 2) := by
      field_simp [hκL_pos.ne']
    rw [h1]
    have h2 : h * (κ + L) ≤ 2 * (h * L) := by nlinarith [hh₀.le]
    nlinarith [hh₀.le]
  have hcontract_coef : 1 - 2 * h * κ * L / (κ + L) ≤ 1 - h * κ := by
    have hle : h * κ * (κ + L) ≤ 2 * h * κ * L := by nlinarith [mul_pos hh₀ hκ]
    have hdiv : h * κ ≤ 2 * h * κ * L / (κ + L) :=
      (le_div_iff₀ hκL_pos).mpr hle
    linarith
  have hnorm_g : 0 ≤ ‖g‖ ^ 2 := sq_nonneg _
  have hnorm_w : 0 ≤ ‖wPrev - wStar‖ ^ 2 := sq_nonneg _
  calc ‖TauCeti.projClosedBall 0 R (wPrev - h • gradient f wPrev) - wStar‖ ^ 2
      ≤ ‖wPrev - wStar‖ ^ 2 - 2 * h * ⟪g, wPrev - wStar⟫ + h ^ 2 * ‖g‖ ^ 2 := hsq
    _ ≤ (1 - 2 * h * κ * L / (κ + L)) * ‖wPrev - wStar‖ ^ 2 +
          (h ^ 2 - 2 * h / (κ + L)) * ‖g‖ ^ 2 := by linarith
    _ ≤ (1 - h * κ) * ‖wPrev - wStar‖ ^ 2 + 0 :=
        add_le_add (mul_le_mul_of_nonneg_right hcontract_coef hnorm_w)
          (mul_nonpos_of_nonpos_of_nonneg hgrad_coef hnorm_g)
    _ = (1 - h * κ) * ‖wPrev - wStar‖ ^ 2 := add_zero _

/-- $L$-smoothness suboptimality bound in parameter distance
(`main_arxiv.tex` Eq. (1814)–(1840)): if $f$ has $L$-Lipschitz gradient,
$\|\nabla f(w_*)\| \le C_{\mathrm{grad}}$, and $w, w_* \in \mathfrak{B}(\mathrm{R})$, then
$f(w) - f(w_*) \le (C_{\mathrm{grad}} + L \mathrm{R}) \|w - w_*\|$. -/
theorem sub_le_gradBound_add_mul_norm_of_hasLipschitzGrad {d : ℕ} {R L Cgrad : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L f (gradient f))
    {w wStar : EuclideanSpace ℝ (Fin d)} (hw : w ∈ paramBall d R) (hwStar : wStar ∈ paramBall d R)
    (hgrad : ‖gradient f wStar‖ ≤ Cgrad) :
    f w - f wStar ≤ (Cgrad + L * R) * ‖w - wStar‖ := by
  have hupper := hf_smooth.apply_le_add_inner_add_div_norm_sq wStar w
  have hw_n : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hw
  have hwStar_n : ‖wStar‖ ≤ R := mem_closedBall_zero_iff.mp hwStar
  have hdiam : ‖w - wStar‖ ≤ 2 * R := by
    calc ‖w - wStar‖ ≤ ‖w‖ + ‖wStar‖ := norm_sub_le w wStar
      _ ≤ R + R := add_le_add hw_n hwStar_n
      _ = 2 * R := by ring
  have hL_nn : 0 ≤ L := hf_smooth.nonneg
  have hinner : ⟪gradient f wStar, w - wStar⟫ ≤ Cgrad * ‖w - wStar‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg _))
  have hquad : L / 2 * ‖w - wStar‖ ^ 2 ≤ L * R * ‖w - wStar‖ := by
    calc L / 2 * ‖w - wStar‖ ^ 2
        = L / 2 * ‖w - wStar‖ * ‖w - wStar‖ := by ring
      _ ≤ L / 2 * (2 * R) * ‖w - wStar‖ := by
          gcongr
      _ = L * R * ‖w - wStar‖ := by ring
  linarith

end Papers.arxiv_2609_35466
