module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Geremew, V. S. T. Long,
   N. M. Nam, and A. Solano-Herrera, "Solving Regularized Multifacility Location
   Problems with Unknown Number of Centers via Difference-of-Convex Optimization",
   arXiv:2601.16576 (v1), https://arxiv.org/abs/2601.16576. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2601_16576/README.md. -/

public import Papers.arxiv_2601_16576.Defs

/-!
# DC Decomposition, Nesterov Gauge Smoothing, Subgradients, and DCA Subproblem

Exact DC decomposition of the regularized gauge multifacility objective, Nesterov smoothing on
`polarSet F`, smoothed DC decomposition and `O(\mu)` approximation bounds, active-index subgradients
with a 1D counterexample to Subsection 4.2's unsmoothed `h^{(2)}` formula, and the closed-form DCA
subproblem solution (`arXiv:2601.16576v1`, Section 4).

## Main declarations

* `Papers.arxiv_2601_16576.inf'_eq_sum_sub_sup'_erase`, `Papers.arxiv_2601_16576.dcConvexPart`,
  `Papers.arxiv_2601_16576.dcConcavePart`, `Papers.arxiv_2601_16576.smoothedGauge`,
  `Papers.arxiv_2601_16576.smoothedObjective`, `Papers.arxiv_2601_16576.dcaConcavePart`,
  `Papers.arxiv_2601_16576.dcaConcaveSubgrad`, `Papers.arxiv_2601_16576.dcaSubproblemSol`,
  `Papers.arxiv_2601_16576.erratum3_compY_subgradient_counterexample`.

## Source correspondence

* `\label{DC_identity}`,
  `\label{eq:closed-form-update}`: Section 4 of `arXiv:2601.16576v1`.

## Formalization Notes

* Subsection 4.2 (`\label{compY}`, `arXiv:2601.16576v1`) writes `h_μ = h_μ^{(1)} + h^{(2)}` with
  unsmoothed `ρ` instead of `ρ_μ` from `\eqref{hmu}`, so `Y^1 + Y^2` with `Y^2 ∈ ∂h^{(2)}(X)` need
  not lie in `∂h_μ(X)`; witnessed by `erratum3_compY_subgradient_counterexample` and repaired in
  `dcaConcaveSubgrad_mem_hilbertSubdiff`.
-/

public section
namespace Papers.arxiv_2601_16576
open Set Filter Optimization
open scoped InnerProductSpace Pointwise Topology NNReal
local notation:max "Euc" => EuclideanSpace ℝ
local notation:max "EMat" => EuclideanMatrix
variable {n k d : ℕ}

private lemma norm_combo_sq_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hdiff : (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, show b = 1 - a by linarith]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖u - v‖)]
private lemma convexOn_univ_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul] using
      Finset.sum_le_sum fun i hi ↦ (hf i hi).2 trivial trivial ha hb hab⟩
private lemma convexOn_univ_finset_sup' {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ s.sup' hs (fun i ↦ f i x)) :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb hab ↦ Finset.sup'_le hs _ fun i hi ↦
    ((hf i hi).2 trivial trivial ha hb hab).trans <| add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ f j x) hi) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ f j y) hi) hb)⟩
private lemma convexOn_univ_row_sub {φ : Euc (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (ℓ : Fin k) (v : Euc (Fin d)) : ConvexOn ℝ Set.univ (fun X : EMat k d ↦ φ (X ℓ - v)) :=
  ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ by
    have hlin : (a • X + b • Y) ℓ - v = a • (X ℓ - v) + b • (Y ℓ - v) := by
      change a • X ℓ + b • Y ℓ - v = _
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    simpa only [hlin, smul_eq_mul] using hφ.2 trivial trivial ha hb hab⟩
private lemma hasGradientAt_of_quad_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {g x : E} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ h : E, |φ (x + h) - φ x - ⟪g, h⟫_ℝ| ≤ C * ‖h‖ ^ 2) : HasGradientAt φ g x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hC1 : 0 < C + 1 := by linarith
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ Metric.eventually_nhds_iff.mpr
    ⟨c / (C + 1), div_pos hc hC1, fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh; simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
  have hCh : C * ‖h‖ ≤ c := by nlinarith [(lt_div_iff₀' hC1).mp hh, norm_nonneg h]
  exact (hbd h).trans <| (by ring : C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖) ▸
    mul_le_mul_of_nonneg_right hCh (norm_nonneg h)
private lemma tendsto_nhdsWithin_zero_of_bounds {L C : ℝ} {g : ℝ → ℝ}
    (hlo : ∀ {mu : ℝ}, 0 < mu → L - mu * C ≤ g mu) (hhi : ∀ {mu : ℝ}, 0 < mu → g mu ≤ L) :
    Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hcont : Continuous (fun mu : ℝ ↦ L - mu * C) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0)) tendsto_const_nhds
    (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ ↦ hlo)
    (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ ↦ hhi)

/-! ### 1. Exact unsmoothed DC decomposition -/

/-- Minimum-as-sum-minus-leave-one-out-maximum identity. -/
theorem inf'_eq_sum_sub_sup'_erase [NeZero k] (u : Fin k → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty u = (∑ ℓ : Fin k, u ℓ) -
      Finset.univ.sup' Finset.univ_nonempty (fun r : Fin k ↦ ∑ ℓ ∈ Finset.univ.erase r, u ℓ) := by
  have herase (r : Fin k) : (∑ ℓ ∈ Finset.univ.erase r, u ℓ) = (∑ ℓ : Fin k, u ℓ) - u r :=
    eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ u (Finset.mem_univ r))
  suffices Finset.univ.sup' Finset.univ_nonempty (fun r : Fin k ↦ ∑ ℓ ∈ Finset.univ.erase r, u ℓ) =
      (∑ ℓ : Fin k, u ℓ) - Finset.univ.inf' Finset.univ_nonempty u by linarith
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦
    by linarith [herase r, Finset.inf'_le u (Finset.mem_univ r)]) ?_
  obtain ⟨r₀, hr₀, _⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
  linarith [herase r₀, Finset.le_sup' (fun r : Fin k ↦ ∑ ℓ ∈ Finset.univ.erase r, u ℓ) hr₀]
/-- Convex component `g(X) = ∑ i, ∑ ℓ, gauge F (X ℓ - A i) + fusionPenalty lam n X`. -/
noncomputable def dcConvexPart (F : Set (Euc (Fin d))) (lam : ℝ) (A : EMat n d)
    (X : EMat k d) : ℝ := (∑ i : Fin n, ∑ ℓ : Fin k, gauge F (X ℓ - A i)) + fusionPenalty lam n X
theorem dcConvexPart_def (F : Set (Euc (Fin d))) (lam : ℝ) (A : EMat n d) (X : EMat k d) :
    dcConvexPart F lam A X =
      (∑ i : Fin n, ∑ ℓ : Fin k, gauge F (X ℓ - A i)) + fusionPenalty lam n X := by rfl
/-- Subtracted convex component `h(X) = ∑ i, max_r ∑_{ℓ ≠ r} gauge F (X ℓ - A i)`. -/
noncomputable def dcConcavePart [NeZero k] (F : Set (Euc (Fin d))) (A : EMat n d)
    (X : EMat k d) : ℝ := ∑ i : Fin n, Finset.univ.sup' Finset.univ_nonempty
    (fun r : Fin k ↦ ∑ ℓ ∈ Finset.univ.erase r, gauge F (X ℓ - A i))
theorem dcConcavePart_def [NeZero k] (F : Set (Euc (Fin d))) (A : EMat n d) (X : EMat k d) :
    dcConcavePart F A X = ∑ i : Fin n, Finset.univ.sup' Finset.univ_nonempty
      (fun r : Fin k ↦ ∑ ℓ ∈ Finset.univ.erase r, gauge F (X ℓ - A i)) := by rfl
/-- Exact unsmoothed DC decomposition `objective F lam A X = dcConvexPart - dcConcavePart`. -/
theorem objective_eq_dcConvexPart_sub_dcConcavePart [NeZero k] (F : Set (Euc (Fin d))) (lam : ℝ)
    (A : EMat n d) (X : EMat k d) :
    objective F lam A X = dcConvexPart F lam A X - dcConcavePart F A X := by
  rw [objective_def, dataFidelity_def, dcConvexPart_def, dcConcavePart_def]
  simp_rw [inf'_eq_sum_sub_sup'_erase]; rw [Finset.sum_sub_distrib]; ring
private lemma convexOn_univ_fusionPenalty {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    ConvexOn ℝ Set.univ (fusionPenalty lam n (k := k) (d := d)) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩; simp only [fusionPenalty_def, smul_eq_mul]
  have hsum : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
      ‖(a • X + b • Y) p.1 - (a • X + b • Y) p.2‖ ^ 2 ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (a * ‖X p.1 - X p.2‖ ^ 2 + b * ‖Y p.1 - Y p.2‖ ^ 2) := Finset.sum_le_sum fun p _ ↦ by
    rw [show (a • X + b • Y) p.1 - (a • X + b • Y) p.2 =
      a • (X p.1 - X p.2) + b • (Y p.1 - Y p.2) by
      change (a • X p.1 + b • Y p.1) - (a • X p.2 + b • Y p.2) = _; rw [smul_sub, smul_sub]; abel]
    exact norm_combo_sq_le _ _ ha hb hab
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ lam * (n : ℝ) / 2)).trans_eq (by ring)
/-- Convexity of the unsmoothed first DC component `dcConvexPart F lam A` on `Set.univ`. -/
theorem convexOn_univ_dcConvexPart {F : Set (Euc (Fin d))} (hFconv : Convex ℝ F)
    (hF0 : (0 : _) ∈ interior F) {lam : ℝ} (hlam : 0 ≤ lam) (A : EMat n d) :
    ConvexOn ℝ Set.univ (dcConvexPart F lam A (k := k)) :=
  (convexOn_univ_finset_sum _ fun i _ ↦ convexOn_univ_finset_sum _ fun ℓ _ ↦
    convexOn_univ_row_sub (convexOn_univ_gauge hFconv hF0) ℓ (A i)).add
    (convexOn_univ_fusionPenalty hlam n)
/-- Convexity of the unsmoothed second DC component `dcConcavePart F A` on `Set.univ`. -/
theorem convexOn_univ_dcConcavePart [NeZero k] {F : Set (Euc (Fin d))} (hFconv : Convex ℝ F)
    (hF0 : (0 : _) ∈ interior F) (A : EMat n d) :
    ConvexOn ℝ Set.univ (dcConcavePart F A (k := k)) :=
  convexOn_univ_finset_sum _ fun i _ ↦ convexOn_univ_finset_sup' Finset.univ_nonempty fun _ _ ↦
    convexOn_univ_finset_sum _ fun ℓ _ ↦
      convexOn_univ_row_sub (convexOn_univ_gauge hFconv hF0) ℓ (A i)

/-! ### 2. Squared distance calculus, Nesterov-smoothed gauge, and smoothed DC decomposition -/

private lemma half_infDist_sq_sub_bounds {Ω : Set (Euc (Fin d))} (hne : Ω.Nonempty)
    (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) (u h : Euc (Fin d)) :
    0 ≤ (1 / 2 : ℝ) * Metric.infDist (u + h) Ω ^ 2 - (1 / 2 : ℝ) * Metric.infDist u Ω ^ 2 -
        ⟪u - euclideanProj u Ω, h⟫_ℝ ∧
      (1 / 2 : ℝ) * Metric.infDist (u + h) Ω ^ 2 - (1 / 2 : ℝ) * Metric.infDist u Ω ^ 2 -
        ⟪u - euclideanProj u Ω, h⟫_ℝ ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
  let pu := euclideanProj u Ω; let pv := euclideanProj (u + h) Ω
  rw [← norm_sub_euclideanProj_eq_infDist hne hcl hconv u,
    ← norm_sub_euclideanProj_eq_infDist hne hcl hconv (u + h)]; refine ⟨?_, ?_⟩
  · have hob : ⟪u - pu, pv - pu⟫_ℝ ≤ 0 := ((mem_euclideanProjSet_iff_inner_le hconv).mp
      (euclideanProj_mem_euclideanProjSet hne hcl hconv u)).2 pv (euclideanProj_mem hne hcl hconv _)
    have hexp : ‖u + h - pv‖ ^ 2 = ‖u - pu‖ ^ 2 + 2 * ⟪u - pu, h⟫_ℝ -
        2 * ⟪u - pu, pv - pu⟫_ℝ + ‖h + (pu - pv)‖ ^ 2 := by
      rw [show u + h - pv = (u - pu) + (h + (pu - pv)) by abel, norm_add_sq_real, inner_add_right,
        ← neg_sub pv pu, inner_neg_right]; ring
    nlinarith [sq_nonneg ‖h + (pu - pv)‖]
  · have hle : ‖u + h - pv‖ ≤ ‖u + h - pu‖ :=
      norm_sub_euclideanProj_eq_infDist hne hcl hconv (u + h) ▸
        dist_eq_norm (u + h) pu ▸ Metric.infDist_le_dist_of_mem (euclideanProj_mem hne hcl hconv u)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [show u + h - pu = (u - pu) + h by abel, norm_add_sq_real] at hsq; linarith
/-- Convexity on `Set.univ` of `(1 / 2) * Metric.infDist · Ω ^ 2` for nonempty closed convex `Ω`. -/
theorem convexOn_univ_half_infDist_sq {Ω : Set (Euc (Fin d))} (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) : ConvexOn ℝ Set.univ (fun u ↦ (1 / 2 : ℝ) * Metric.infDist u Ω ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩; let w := a • u + b • v
  have hu := (half_infDist_sq_sub_bounds hne hcl hconv w (u - w)).1
  have hv := (half_infDist_sq_sub_bounds hne hcl hconv w (v - w)).1; rw [add_sub_cancel] at hu hv
  have h0 : a * ⟪w - euclideanProj w Ω, u - w⟫_ℝ + b * ⟪w - euclideanProj w Ω, v - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (u - w) + b • (v - w) = w - (a + b) • w by
        dsimp only [w]; rw [smul_sub, smul_sub, add_smul]; abel, hab, one_smul, sub_self]
    exact inner_zero_right _
  dsimp only [smul_eq_mul]; nlinarith
/-- Gradient formula `∇((1 / 2) d(·; Ω)^2)(u) = u - euclideanProj u Ω` for closed convex `Ω`. -/
theorem hasGradientAt_half_infDist_sq {Ω : Set (Euc (Fin d))} (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) (u : Euc (Fin d)) :
    HasGradientAt (fun x ↦ (1 / 2 : ℝ) * Metric.infDist x Ω ^ 2) (u - euclideanProj u Ω) u :=
  hasGradientAt_of_quad_bound (by norm_num : (0 : ℝ) ≤ 1 / 2) fun h ↦
    (abs_of_nonneg (half_infDist_sq_sub_bounds hne hcl hconv u h).1).trans_le
      (half_infDist_sq_sub_bounds hne hcl hconv u h).2
/-- Nesterov-smoothed Minkowski gauge `ρ_μ(z) = sup_{y ∈ F°} (⟪z, y⟫ - (μ / 2) ‖y‖^2)`. -/
noncomputable def smoothedGauge (F : Set (Euc (Fin d))) (mu : ℝ) (z : Euc (Fin d)) : ℝ :=
  sSup ((fun y ↦ ⟪z, y⟫_ℝ - (mu / 2) * ‖y‖ ^ 2) '' polarSet F)
theorem smoothedGauge_def (F : Set (Euc (Fin d))) (mu : ℝ) (z : Euc (Fin d)) :
    smoothedGauge F mu z = sSup ((fun y ↦ ⟪z, y⟫_ℝ - (mu / 2) * ‖y‖ ^ 2) '' polarSet F) := by rfl
private lemma inner_sub_half_norm_sq_eq {mu : ℝ} (hmu : mu ≠ 0) (z y : Euc (Fin d)) :
    ⟪z, y⟫_ℝ - (mu / 2) * ‖y‖ ^ 2 = (1 / (2 * mu)) * ‖z‖ ^ 2 - (mu / 2) * ‖mu⁻¹ • z - y‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
  field_simp [hmu]; ring
private lemma polarProj_mem (F : Set (Euc (Fin d))) (u : Euc (Fin d)) :
    euclideanProj u (polarSet F) ∈ polarSet F :=
  euclideanProj_mem (nonempty_polarSet F) (isClosed_polarSet F) (convex_polarSet F) u
/-- Attainment of the polar supremum in `\eqref{eq:rho-smooth-general}` at the polar projection. -/
theorem isGreatest_polarSet_smoothedGauge (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu)
    (z : Euc (Fin d)) : IsGreatest ((fun y ↦ ⟪z, y⟫_ℝ - (mu / 2) * ‖y‖ ^ 2) '' polarSet F)
      ((1 / (2 * mu)) * ‖z‖ ^ 2 - (mu / 2) * Metric.infDist (mu⁻¹ • z) (polarSet F) ^ 2) := by
  refine ⟨⟨euclideanProj (mu⁻¹ • z) (polarSet F), polarProj_mem F _, ?_⟩, fun _ ⟨y, hy, heq⟩ ↦ ?_⟩
  · dsimp only; rw [inner_sub_half_norm_sq_eq hmu.ne', norm_sub_euclideanProj_eq_infDist
      (nonempty_polarSet F) (isClosed_polarSet F) (convex_polarSet F) _]
  · rw [← heq]; dsimp only; rw [inner_sub_half_norm_sq_eq hmu.ne']
    have hdist : Metric.infDist (mu⁻¹ • z) (polarSet F) ≤ ‖mu⁻¹ • z - y‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := mu⁻¹ • z) hy
    nlinarith [pow_le_pow_left₀ Metric.infDist_nonneg hdist 2]
/-- Closed-form squared-distance identity `\eqref{eq:rho-smooth-general}` for `smoothedGauge`. -/
theorem smoothedGauge_eq_norm_sq_sub_infDist_sq (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu)
    (z : Euc (Fin d)) : smoothedGauge F mu z =
      (1 / (2 * mu)) * ‖z‖ ^ 2 - (mu / 2) * Metric.infDist (mu⁻¹ • z) (polarSet F) ^ 2 :=
  (isGreatest_polarSet_smoothedGauge F hmu z).csSup_eq
/-- Evaluation of `smoothedGauge F mu z` at `euclideanProj (mu⁻¹ • z) (polarSet F)`. -/
theorem smoothedGauge_eq_proj (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu) (z : Euc (Fin d)) :
    smoothedGauge F mu z = ⟪z, euclideanProj (mu⁻¹ • z) (polarSet F)⟫_ℝ -
      (mu / 2) * ‖euclideanProj (mu⁻¹ • z) (polarSet F)‖ ^ 2 := by
  rw [smoothedGauge_eq_norm_sq_sub_infDist_sq F hmu z, ← norm_sub_euclideanProj_eq_infDist
    (nonempty_polarSet F) (isClosed_polarSet F) (convex_polarSet F) _,
    inner_sub_half_norm_sq_eq hmu.ne']
private lemma le_smoothedGauge_of_mem_polarSet {F : Set (Euc (Fin d))} {mu : ℝ} (hmu : 0 < mu)
    (z : Euc (Fin d)) {y : Euc (Fin d)} (hy : y ∈ polarSet F) :
    ⟪z, y⟫_ℝ - (mu / 2) * ‖y‖ ^ 2 ≤ smoothedGauge F mu z :=
  smoothedGauge_eq_norm_sq_sub_infDist_sq F hmu z ▸
    (isGreatest_polarSet_smoothedGauge F hmu z).2 ⟨y, hy, rfl⟩
/-- Nonnegativity of `smoothedGauge F mu z` for `0 < mu`. -/
theorem smoothedGauge_nonneg (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu) (z : Euc (Fin d)) :
    0 ≤ smoothedGauge F mu z := by
  simpa using le_smoothedGauge_of_mem_polarSet hmu z (zero_mem_polarSet F)
/-- Global convexity of `smoothedGauge F mu` on `Set.univ` for `0 < mu`. -/
theorem convexOn_univ_smoothedGauge (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu) :
    ConvexOn ℝ Set.univ (smoothedGauge F mu) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let p := euclideanProj (mu⁻¹ • (a • x + b • y)) (polarSet F)
  rw [smoothedGauge_eq_proj F hmu (a • x + b • y), show ⟪a • x + b • y, p⟫_ℝ - (mu / 2) * ‖p‖ ^ 2 =
    a * (⟪x, p⟫_ℝ - (mu / 2) * ‖p‖ ^ 2) + b * (⟪y, p⟫_ℝ - (mu / 2) * ‖p‖ ^ 2) by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, show b = 1 - a by linarith]
    ring, smul_eq_mul, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_smoothedGauge_of_mem_polarSet hmu x (polarProj_mem F _)) ha)
    (mul_le_mul_of_nonneg_left (le_smoothedGauge_of_mem_polarSet hmu y (polarProj_mem F _)) hb)
/-- Exact gradient `∇(smoothedGauge F mu)(z) = euclideanProj (mu⁻¹ • z) (polarSet F)`. -/
theorem hasGradientAt_smoothedGauge (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu)
    (z : Euc (Fin d)) :
    HasGradientAt (smoothedGauge F mu) (euclideanProj (mu⁻¹ • z) (polarSet F)) z := by
  refine hasGradientAt_of_quad_bound (inv_nonneg.mpr hmu.le) fun h ↦ ?_
  let p := euclideanProj (mu⁻¹ • z) (polarSet F)
  let q := euclideanProj (mu⁻¹ • (z + h)) (polarSet F)
  have hlo : 0 ≤ smoothedGauge F mu (z + h) - smoothedGauge F mu z - ⟪p, h⟫_ℝ := by
    linarith [le_smoothedGauge_of_mem_polarSet hmu (z + h) (polarProj_mem F (mu⁻¹ • z)),
      smoothedGauge_eq_proj F hmu z, inner_add_left (𝕜 := ℝ) z h p, real_inner_comm p h]
  have hdiff : smoothedGauge F mu (z + h) - smoothedGauge F mu z - ⟪p, h⟫_ℝ ≤ ⟪q - p, h⟫_ℝ := by
    linarith [le_smoothedGauge_of_mem_polarSet hmu z (polarProj_mem F (mu⁻¹ • (z + h))),
      smoothedGauge_eq_proj F hmu (z + h), inner_add_left (𝕜 := ℝ) z h q,
      inner_sub_left (𝕜 := ℝ) q p h, real_inner_comm q h]
  have hproj : ‖q - p‖ ≤ mu⁻¹ * ‖h‖ := (norm_euclideanProj_sub_le (nonempty_polarSet F)
    (isClosed_polarSet F) (convex_polarSet F) _ _).trans_eq <| by
      rw [← smul_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hmu)]
  exact (abs_of_nonneg hlo).trans_le <| (hdiff.trans (real_inner_le_norm _ _)).trans <|
    (mul_le_mul_of_nonneg_right hproj (norm_nonneg h)).trans_eq (by ring)
/-- Gradient evaluation `gradient (smoothedGauge F mu) z` for `0 < mu`. -/
@[simp, grind =] theorem gradient_smoothedGauge (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu)
    (z : Euc (Fin d)) : gradient (smoothedGauge F mu) z = euclideanProj (mu⁻¹ • z) (polarSet F) :=
  (hasGradientAt_smoothedGauge F hmu z).gradient
/-- `(1 / mu)`-Lipschitz continuity of the gradient of `smoothedGauge F mu` for `0 < mu`. -/
theorem lipschitzWith_gradient_smoothedGauge (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu) :
    LipschitzWith (Real.toNNReal mu⁻¹) (fun z ↦ euclideanProj (mu⁻¹ • z) (polarSet F)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hmu.le), dist_eq_norm, dist_eq_norm]
    exact (norm_euclideanProj_sub_le (nonempty_polarSet F) (isClosed_polarSet F)
      (convex_polarSet F) _ _).trans_eq <| by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmu)]
/-- Global Lipschitz continuity of `smoothedGauge F mu` with constant `setMaxNorm (polarSet F)`. -/
theorem lipschitzWith_smoothedGauge {F : Set (Euc (Fin d))} (hF0 : (0 : _) ∈ interior F) {mu : ℝ}
    (hmu : 0 < mu) :
    LipschitzWith (Real.toNNReal (setMaxNorm (polarSet F))) (smoothedGauge F mu) := by
  have hstep (u v) : smoothedGauge F mu u - smoothedGauge F mu v ≤
      setMaxNorm (polarSet F) * ‖u - v‖ := by
    let pu := euclideanProj (mu⁻¹ • u) (polarSet F)
    have hdiff : smoothedGauge F mu u - smoothedGauge F mu v ≤ ⟪pu, u - v⟫_ℝ := by
      linarith [le_smoothedGauge_of_mem_polarSet hmu v (polarProj_mem F (mu⁻¹ • u)),
        smoothedGauge_eq_proj F hmu u, inner_sub_right (𝕜 := ℝ) pu u v, real_inner_comm pu u,
        real_inner_comm pu v]
    exact hdiff.trans <| (real_inner_le_norm pu (u - v)).trans <| mul_le_mul_of_nonneg_right
      (norm_le_setMaxNorm (isBounded_polarSet hF0) (polarProj_mem F _)) (norm_nonneg _)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (setMaxNorm_nonneg (nonempty_polarSet F)), Real.dist_eq, dist_eq_norm]
  exact abs_sub_le_iff.mpr ⟨hstep x y, by simpa only [norm_sub_rev] using hstep y x⟩
/-- Upper sandwich bound `smoothedGauge F mu z ≤ gauge F z` for convex `F`, `0 ∈ interior F`. -/
theorem smoothedGauge_le_gauge {F : Set (Euc (Fin d))} (hFconv : Convex ℝ F)
    (hF0 : (0 : _) ∈ interior F) {mu : ℝ} (hmu : 0 < mu) (z : Euc (Fin d)) :
    smoothedGauge F mu z ≤ gauge F z := by
  let p := euclideanProj (mu⁻¹ • z) (polarSet F)
  nlinarith [(isGreatest_inner_polarSet_gauge hFconv hF0 z).2 ⟨p, polarProj_mem F _, rfl⟩,
    smoothedGauge_eq_proj F hmu z, real_inner_comm p z, sq_nonneg ‖p‖]
/-- Uniform lower approximation `gauge F z - (mu / 2) * setMaxNorm (polarSet F) ^ 2 ≤ ρ_μ(z)`. -/
theorem gauge_sub_le_smoothedGauge {F : Set (Euc (Fin d))} (hFconv : Convex ℝ F)
    (hF0 : (0 : _) ∈ interior F) {mu : ℝ} (hmu : 0 < mu) (z : Euc (Fin d)) :
    gauge F z - (mu / 2) * setMaxNorm (polarSet F) ^ 2 ≤ smoothedGauge F mu z := by
  obtain ⟨⟨v, hv, hvz⟩, _⟩ := isGreatest_inner_polarSet_gauge hFconv hF0 z; dsimp only at hvz
  nlinarith [le_smoothedGauge_of_mem_polarSet hmu z hv, real_inner_comm v z,
    pow_le_pow_left₀ (norm_nonneg v) (norm_le_setMaxNorm (isBounded_polarSet hF0) hv) 2]
/-- Pointwise convergence `smoothedGauge F mu z → gauge F z` as `mu → 0⁺`. -/
theorem tendsto_smoothedGauge_nhdsWithin_zero {F : Set (Euc (Fin d))} (hFconv : Convex ℝ F)
    (hF0 : (0 : _) ∈ interior F) (z : Euc (Fin d)) :
    Tendsto (fun mu ↦ smoothedGauge F mu z) (𝓝[>] 0) (𝓝 (gauge F z)) :=
  tendsto_nhdsWithin_zero_of_bounds (C := setMaxNorm (polarSet F) ^ 2 / 2)
    (fun hmu ↦ by linarith [gauge_sub_le_smoothedGauge hFconv hF0 hmu z])
    (fun hmu ↦ smoothedGauge_le_gauge hFconv hF0 hmu z)
/-- Smoothed multifacility objective `f_μ(X)` defined verbatim by `\eqref{eq:fkmu}`. -/
noncomputable def smoothedObjective [NeZero k] (F : Set (Euc (Fin d))) (lam mu : ℝ)
    (A : EMat n d) (X : EMat k d) : ℝ :=
  (∑ i : Fin n, ∑ ℓ : Fin k, smoothedGauge F mu (X ℓ - A i)) + fusionPenalty lam n X -
    ∑ i : Fin n, Finset.univ.sup' Finset.univ_nonempty
      (fun r : Fin k ↦ ∑ ℓ ∈ Finset.univ.erase r, smoothedGauge F mu (X ℓ - A i))
theorem smoothedObjective_def [NeZero k] (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d)
    (X : EMat k d) : smoothedObjective F lam mu A X =
    (∑ i : Fin n, ∑ ℓ : Fin k, smoothedGauge F mu (X ℓ - A i)) + fusionPenalty lam n X -
      ∑ i : Fin n, Finset.univ.sup' Finset.univ_nonempty
        (fun r : Fin k ↦ ∑ ℓ ∈ Finset.univ.erase r, smoothedGauge F mu (X ℓ - A i)) := by rfl
/-- Minimum-assignment presentation of `smoothedObjective F lam mu A X`. -/
theorem smoothedObjective_eq_min_add_fusionPenalty [NeZero k] (F : Set (Euc (Fin d))) (lam mu : ℝ)
    (A : EMat n d) (X : EMat k d) : smoothedObjective F lam mu A X =
    (∑ i : Fin n, Finset.univ.inf' Finset.univ_nonempty
      (fun ℓ : Fin k ↦ smoothedGauge F mu (X ℓ - A i))) + fusionPenalty lam n X := by
  simp_rw [smoothedObjective_def, inf'_eq_sum_sub_sup'_erase, Finset.sum_sub_distrib]; ring
/-- Nonnegativity of `smoothedObjective F lam mu A X` for `0 ≤ lam` and `0 < mu`. -/
theorem smoothedObjective_nonneg [NeZero k] (F : Set (Euc (Fin d))) {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (A : EMat n d) (X : EMat k d) : 0 ≤ smoothedObjective F lam mu A X := by
  rw [smoothedObjective_eq_min_add_fusionPenalty]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦
    smoothedGauge_nonneg F hmu _) (fusionPenalty_nonneg hlam n X)
/-- First subtracted smoothed DC component `h_μ^{(1)}(X)` in `\eqref{hmu}`. -/
noncomputable def dcaConcavePart1 (F : Set (Euc (Fin d))) (mu : ℝ) (A : EMat n d)
    (X : EMat k d) : ℝ :=
  (mu / 2) * ∑ i : Fin n, ∑ ℓ : Fin k, Metric.infDist (mu⁻¹ • (X ℓ - A i)) (polarSet F) ^ 2
/-- Second subtracted smoothed DC component `h_μ^{(2)}(X)` in `\eqref{hmu}`. -/
noncomputable def dcaConcavePart2 [NeZero k] (F : Set (Euc (Fin d))) (mu : ℝ) (A : EMat n d)
    (X : EMat k d) : ℝ := ∑ i : Fin n, Finset.univ.sup' Finset.univ_nonempty
    (fun r : Fin k ↦ ∑ ℓ ∈ Finset.univ.erase r, smoothedGauge F mu (X ℓ - A i))
/-- Total subtracted smoothed DC component `h_μ(X) = h_μ^{(1)} + h_μ^{(2)}` (`\eqref{hmu}`). -/
noncomputable def dcaConcavePart [NeZero k] (F : Set (Euc (Fin d))) (mu : ℝ) (A : EMat n d)
    (X : EMat k d) : ℝ := dcaConcavePart1 F mu A X + dcaConcavePart2 F mu A X
theorem dcaConcavePart_def [NeZero k] (F : Set (Euc (Fin d))) (mu : ℝ) (A : EMat n d)
    (X : EMat k d) :
    dcaConcavePart F mu A X = dcaConcavePart1 F mu A X + dcaConcavePart2 F mu A X := by rfl
/-- Exact smoothed DC decomposition `f_μ(X) = g_μ(X) - h_μ(X)` for `0 < mu`. -/
theorem smoothedObjective_eq_dcaConvexPart_sub_dcaConcavePart [NeZero k] (F : Set (Euc (Fin d)))
    (lam : ℝ) {mu : ℝ} (hmu : 0 < mu) (A : EMat n d) (X : EMat k d) :
    smoothedObjective F lam mu A X = dcaConvexPart lam mu A X - dcaConcavePart F mu A X := by
  rw [smoothedObjective_def, dcaConvexPart_def, dcaConcavePart, dcaConcavePart1, dcaConcavePart2]
  simp_rw [smoothedGauge_eq_norm_sq_sub_infDist_sq F hmu, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring
/-- Upper sandwich bound `smoothedObjective F lam mu A X ≤ objective F lam A X`. -/
theorem smoothedObjective_le_objective [NeZero k] {F : Set (Euc (Fin d))} (hFconv : Convex ℝ F)
    (hF0 : (0 : _) ∈ interior F) (lam : ℝ) {mu : ℝ} (hmu : 0 < mu) (A : EMat n d) (X : EMat k d) :
    smoothedObjective F lam mu A X ≤ objective F lam A X := by
  rw [smoothedObjective_eq_min_add_fusionPenalty, objective_def, dataFidelity_def]
  exact add_le_add (Finset.sum_le_sum fun i _ ↦ Finset.le_inf' Finset.univ_nonempty _ fun ℓ _ ↦
    (Finset.inf'_le _ (Finset.mem_univ ℓ)).trans (smoothedGauge_le_gauge hFconv hF0 hmu _)) le_rfl
/-- Uniform lower approximation `f(X) - (n * μ / 2) ‖F°‖^2 ≤ f_μ(X)`. -/
theorem objective_sub_le_smoothedObjective [NeZero k] {F : Set (Euc (Fin d))} (hFconv : Convex ℝ F)
    (hF0 : (0 : _) ∈ interior F) (lam : ℝ) {mu : ℝ} (hmu : 0 < mu) (A : EMat n d) (X : EMat k d) :
    objective F lam A X - ((n : ℝ) * mu / 2) * setMaxNorm (polarSet F) ^ 2 ≤
      smoothedObjective F lam mu A X := by
  rw [smoothedObjective_eq_min_add_fusionPenalty, objective_def, dataFidelity_def]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
    Finset.le_inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ smoothedGauge F mu (X ℓ - A i)) fun ℓ _ ↦
      show Finset.univ.inf' Finset.univ_nonempty (fun r : Fin k ↦ gauge F (X r - A i)) -
          (mu / 2) * setMaxNorm (polarSet F) ^ 2 ≤ smoothedGauge F mu (X ℓ - A i) by
        linarith [Finset.inf'_le (fun r : Fin k ↦ gauge F (X r - A i)) (Finset.mem_univ ℓ),
          gauge_sub_le_smoothedGauge hFconv hF0 hmu (X ℓ - A i)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hsum; linarith
/-- Pointwise convergence `smoothedObjective F lam mu A X → objective F lam A X` as `mu → 0⁺`. -/
theorem tendsto_smoothedObjective_nhdsWithin_zero [NeZero k] {F : Set (Euc (Fin d))}
    (hFconv : Convex ℝ F) (hF0 : (0 : _) ∈ interior F) (lam : ℝ) (A : EMat n d) (X : EMat k d) :
    Tendsto (fun mu ↦ smoothedObjective F lam mu A X) (𝓝[>] 0) (𝓝 (objective F lam A X)) :=
  tendsto_nhdsWithin_zero_of_bounds (C := (n : ℝ) * setMaxNorm (polarSet F) ^ 2 / 2)
    (fun hmu ↦ by linarith [objective_sub_le_smoothedObjective hFconv hF0 lam hmu A X])
    (fun hmu ↦ smoothedObjective_le_objective hFconv hF0 lam hmu A X)

/-! ### 3. Subgradient of the concave part and Erratum 3 counterexample -/

/-- Row-wise gradient vector field `∇h_μ^{(1)}(X)` on `EuclideanMatrix k d`. -/
noncomputable def dcaConcavePart1Grad (F : Set (Euc (Fin d))) (mu : ℝ) (A : EMat n d)
    (X : EMat k d) : EMat k d :=
  WithLp.toLp 2 fun p : Fin k ↦
    ∑ i : Fin n, (mu⁻¹ • (X p - A i) - euclideanProj (mu⁻¹ • (X p - A i)) (polarSet F))
@[simp, grind =] theorem dcaConcavePart1Grad_apply (F : Set (Euc (Fin d))) (mu : ℝ) (A : EMat n d)
    (X : EMat k d) (p : Fin k) : dcaConcavePart1Grad F mu A X p =
      ∑ i : Fin n, (mu⁻¹ • (X p - A i) - euclideanProj (mu⁻¹ • (X p - A i)) (polarSet F)) := by rfl
/-- Convexity of `dcaConcavePart1 F mu A` on `Set.univ` for `0 < mu`. -/
theorem convexOn_univ_dcaConcavePart1 (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu)
    (A : EMat n d) : ConvexOn ℝ Set.univ (dcaConcavePart1 F mu A (k := k)) := by
  have hd : ConvexOn ℝ Set.univ (fun z : Euc (Fin d) ↦
      (1 / 2 : ℝ) * Metric.infDist (mu⁻¹ • z) (polarSet F) ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      dsimp only; rw [smul_add, smul_comm mu⁻¹ a, smul_comm mu⁻¹ b]
      exact (convexOn_univ_half_infDist_sq (nonempty_polarSet F) (isClosed_polarSet F)
        (convex_polarSet F)).2 trivial trivial ha hb hab⟩
  have heq : dcaConcavePart1 F mu A (k := k) = fun X ↦ mu • ∑ i : Fin n, ∑ ℓ : Fin k,
      (1 / 2 : ℝ) * Metric.infDist (mu⁻¹ • (X ℓ - A i)) (polarSet F) ^ 2 := by
    ext X; simp only [dcaConcavePart1, smul_eq_mul, ← Finset.mul_sum]; ring
  exact heq ▸ (convexOn_univ_finset_sum Finset.univ fun i _ ↦
    convexOn_univ_finset_sum Finset.univ fun ℓ _ ↦ convexOn_univ_row_sub hd ℓ (A i)).smul hmu.le
/-- Convexity of `dcaConcavePart F mu A` on `Set.univ` for `0 < mu`. -/
theorem convexOn_univ_dcaConcavePart [NeZero k] (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu)
    (A : EMat n d) : ConvexOn ℝ Set.univ (dcaConcavePart F mu A (k := k)) :=
  (convexOn_univ_dcaConcavePart1 F hmu A).add <| convexOn_univ_finset_sum _ fun i _ ↦
    convexOn_univ_finset_sup' Finset.univ_nonempty fun _ _ ↦ convexOn_univ_finset_sum _ fun ℓ _ ↦
      convexOn_univ_row_sub (convexOn_univ_smoothedGauge F hmu) ℓ (A i)
/-- Exact gradient formula `HasGradientAt (dcaConcavePart1 F mu A) (dcaConcavePart1Grad ...) X`. -/
theorem hasGradientAt_dcaConcavePart1 (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu)
    (A : EMat n d) (X : EMat k d) :
    HasGradientAt (dcaConcavePart1 F mu A) (dcaConcavePart1Grad F mu A X) X := by
  refine hasGradientAt_of_quad_bound (by positivity : 0 ≤ (n : ℝ) / (2 * mu)) fun H ↦ ?_
  let δ (i : Fin n) (ℓ : Fin k) : ℝ :=
    (1 / 2 : ℝ) * Metric.infDist (mu⁻¹ • (X ℓ - A i) + mu⁻¹ • H ℓ) (polarSet F) ^ 2 -
      (1 / 2 : ℝ) * Metric.infDist (mu⁻¹ • (X ℓ - A i)) (polarSet F) ^ 2 -
      ⟪mu⁻¹ • (X ℓ - A i) - euclideanProj (mu⁻¹ • (X ℓ - A i)) (polarSet F), mu⁻¹ • H ℓ⟫_ℝ
  have hcell : ∀ i ℓ, 0 ≤ δ i ℓ ∧ δ i ℓ ≤ (1 / 2 : ℝ) * ‖mu⁻¹ • H ℓ‖ ^ 2 := fun i ℓ ↦
    half_infDist_sq_sub_bounds (nonempty_polarSet F) (isClosed_polarSet F) (convex_polarSet F) _ _
  have hrew : dcaConcavePart1 F mu A (X + H) - dcaConcavePart1 F mu A X -
      ⟪dcaConcavePart1Grad F mu A X, H⟫_ℝ = mu * ∑ i : Fin n, ∑ ℓ : Fin k, δ i ℓ := by
    have hshift : ∀ i ℓ, mu⁻¹ • ((X + H) ℓ - A i) = mu⁻¹ • (X ℓ - A i) + mu⁻¹ • H ℓ := fun i ℓ ↦ by
      rw [← smul_add]; congr 1; change X ℓ + H ℓ - A i = _; abel
    rw [dcaConcavePart1, dcaConcavePart1, inner_euclideanMatrix]
    simp_rw [hshift, dcaConcavePart1Grad_apply, sum_inner]
    rw [Finset.sum_comm (f := fun ℓ i ↦ ⟪_, H ℓ⟫_ℝ)]; simp_rw [Finset.mul_sum,
      ← Finset.sum_sub_distrib, δ, real_inner_smul_right]; field_simp [hmu.ne']
  rw [hrew, abs_of_nonneg (mul_nonneg hmu.le <|
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun ℓ _ ↦ (hcell i ℓ).1)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun ℓ _ ↦ (hcell i ℓ).2) hmu.le).trans_eq ?_
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc, ← Finset.mul_sum,
    ← norm_sq_euclideanMatrix, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hmu.ne']
/-- Gradient evaluation `gradient (dcaConcavePart1 F mu A) X = dcaConcavePart1Grad F mu A X`. -/
@[simp, grind =] theorem gradient_dcaConcavePart1 (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu)
    (A : EMat n d) (X : EMat k d) :
    gradient (dcaConcavePart1 F mu A) X = dcaConcavePart1Grad F mu A X :=
  (hasGradientAt_dcaConcavePart1 F hmu A X).gradient
/-- Subdifferential inclusion `dcaConcavePart1Grad F mu A X ∈ ∂(dcaConcavePart1 F mu A)(X)`. -/
theorem dcaConcavePart1Grad_mem_hilbertSubdiff (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu)
    (A : EMat n d) (X : EMat k d) :
    dcaConcavePart1Grad F mu A X ∈ hilbertSubdiff (dcaConcavePart1 F mu A) X :=
  mem_hilbertSubdiff_of_hasGradientAt (hasGradientAt_dcaConcavePart1 F hmu A X)
    (convexOn_univ_dcaConcavePart1 F hmu A)
private lemma toLp_mem_hilbertSubdiff_sup'_erase [NeZero k] {ψ : Euc (Fin d) → ℝ} {a : Euc (Fin d)}
    {r : Fin k} {X : EMat k d} {v : Fin k → Euc (Fin d)}
    (hr : ∑ ℓ ∈ Finset.univ.erase r, ψ (X ℓ - a) = Finset.univ.sup' Finset.univ_nonempty
      (fun s : Fin k ↦ ∑ ℓ ∈ Finset.univ.erase s, ψ (X ℓ - a)))
    (hvr : v r = 0) (hv : ∀ ℓ : Fin k, ℓ ≠ r → v ℓ ∈ hilbertSubdiff ψ (X ℓ - a)) :
    WithLp.toLp 2 v ∈ hilbertSubdiff (fun Z : EMat k d ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun s : Fin k ↦ ∑ ℓ ∈ Finset.univ.erase s, ψ (Z ℓ - a))) X := by
  rw [mem_hilbertSubdiff_iff]; intro Z
  have hinner : ⟪WithLp.toLp 2 v, Z - X⟫_ℝ = ∑ ℓ ∈ Finset.univ.erase r, ⟪v ℓ, Z ℓ - X ℓ⟫_ℝ := by
    rw [inner_euclideanMatrix, ← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
    change (∑ ℓ ∈ Finset.univ.erase r, ⟪v ℓ, Z ℓ - X ℓ⟫_ℝ) + ⟪v r, Z r - X r⟫_ℝ = _
    rw [hvr, inner_zero_left, add_zero]
  rw [← hr, hinner, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun ℓ hℓ ↦ ?_).trans
    (Finset.le_sup' (fun s : Fin k ↦ ∑ j ∈ Finset.univ.erase s, ψ (Z j - a)) (Finset.mem_univ r))
  simpa only [show (Z ℓ - a) - (X ℓ - a) = Z ℓ - X ℓ by abel] using
    mem_hilbertSubdiff_iff.mp (hv ℓ (Finset.ne_of_mem_erase hℓ)) (Z ℓ - a)
/-- Leave-one-out gauge sum `Q_{i,r}(X) = ∑_{ℓ ≠ r} gauge F (X ℓ - A i)` in Subsection 4.2. -/
noncomputable def omitCenterGaugeSum (F : Set (Euc (Fin d))) (A : EMat n d) (i : Fin n) (r : Fin k)
    (X : EMat k d) : ℝ := ∑ ℓ ∈ Finset.univ.erase r, gauge F (X ℓ - A i)
/-- Pointwise maximum `Q_i(X) = max_r Q_{i,r}(X)` in Subsection 4.2. -/
noncomputable def maxOmitCenterGaugeSum [NeZero k] (F : Set (Euc (Fin d))) (A : EMat n d)
    (i : Fin n) (X : EMat k d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun r : Fin k ↦ omitCenterGaugeSum F A i r X)
/-- Active-index subgradient inclusion `V_i ∈ ∂Q_i(X)` for Subsection 4.2's unsmoothed `Q_i`. -/
theorem mem_hilbertSubdiff_maxOmitCenterGaugeSum [NeZero k] {F : Set (Euc (Fin d))} {A : EMat n d}
    {i : Fin n} {r : Fin k} {X : EMat k d} {v : Fin k → Euc (Fin d)}
    (hr : omitCenterGaugeSum F A i r X = maxOmitCenterGaugeSum F A i X)
    (hvr : v r = 0) (hv : ∀ ℓ : Fin k, ℓ ≠ r → v ℓ ∈ hilbertSubdiff (gauge F) (X ℓ - A i)) :
    WithLp.toLp 2 v ∈ hilbertSubdiff (maxOmitCenterGaugeSum F A i) X :=
  toLp_mem_hilbertSubdiff_sup'_erase hr hvr hv
/-- Active-index subgradient inclusion `∑ i, V_i ∈ ∂h^{(2)}(X)` for `dcConcavePart`. -/
theorem sum_mem_hilbertSubdiff_dcConcavePart [NeZero k] {F : Set (Euc (Fin d))} {A : EMat n d}
    {X : EMat k d} {r : Fin n → Fin k} {v : Fin n → Fin k → Euc (Fin d)}
    (hr : ∀ i : Fin n, omitCenterGaugeSum F A i (r i) X = maxOmitCenterGaugeSum F A i X)
    (hvr : ∀ i : Fin n, v i (r i) = 0)
    (hv : ∀ (i : Fin n) (ℓ : Fin k), ℓ ≠ r i → v i ℓ ∈ hilbertSubdiff (gauge F) (X ℓ - A i)) :
    (∑ i : Fin n, WithLp.toLp 2 (v i)) ∈ hilbertSubdiff (dcConcavePart F A) X :=
  sum_mem_hilbertSubdiff Finset.univ fun i _ ↦
    mem_hilbertSubdiff_maxOmitCenterGaugeSum (hr i) (hvr i) (hv i)
/-- Repaired leave-one-out smoothed-gauge sum `Q_{i,r}^μ(X) = ∑_{ℓ ≠ r} ρ_μ(X ℓ - A i)`. -/
noncomputable def omitCenterSmoothedSum (F : Set (Euc (Fin d))) (mu : ℝ) (A : EMat n d) (i : Fin n)
    (r : Fin k) (X : EMat k d) : ℝ := ∑ ℓ ∈ Finset.univ.erase r, smoothedGauge F mu (X ℓ - A i)
/-- Repaired pointwise maximum `Q_i^μ(X) = max_r Q_{i,r}^μ(X)` for `dcaConcavePart2`. -/
noncomputable def maxOmitCenterSmoothedSum [NeZero k] (F : Set (Euc (Fin d))) (mu : ℝ)
    (A : EMat n d) (i : Fin n) (X : EMat k d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun r : Fin k ↦ omitCenterSmoothedSum F mu A i r X)
/-- Repaired active-index subgradient inclusion in `∂h_μ(X)` (`dcaConcavePart F mu A`). -/
theorem mem_hilbertSubdiff_dcaConcavePart [NeZero k] (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu)
    (A : EMat n d) (X : EMat k d) {r : Fin n → Fin k}
    (hr : ∀ i, omitCenterSmoothedSum F mu A i (r i) X = maxOmitCenterSmoothedSum F mu A i X) :
    dcaConcavePart1Grad F mu A X + (∑ i : Fin n, WithLp.toLp 2 fun ℓ : Fin k ↦
      if ℓ = r i then 0 else euclideanProj (mu⁻¹ • (X ℓ - A i)) (polarSet F)) ∈
      hilbertSubdiff (dcaConcavePart F mu A) X :=
  add_mem_hilbertSubdiff (dcaConcavePart1Grad_mem_hilbertSubdiff F hmu A X) <|
    sum_mem_hilbertSubdiff Finset.univ fun i _ ↦
      toLp_mem_hilbertSubdiff_sup'_erase (hr i) (by simp) fun ℓ hℓ ↦ by
        simp only [hℓ, ↓reduceIte]
        exact mem_hilbertSubdiff_of_hasGradientAt (hasGradientAt_smoothedGauge F hmu (X ℓ - A i))
          (convexOn_univ_smoothedGauge F hmu)
private noncomputable def activeSmoothedIndex [NeZero k] (F : Set (Euc (Fin d))) (mu : ℝ)
    (A : EMat n d) (X : EMat k d) (i : Fin n) : Fin k := by
  classical
  refine (Finset.univ.filter (fun r : Fin k ↦
    omitCenterSmoothedSum F mu A i r X = maxOmitCenterSmoothedSum F mu A i X)).min' ?_
  obtain ⟨r, hr, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun r : Fin k ↦ omitCenterSmoothedSum F mu A i r X)
  exact ⟨r, Finset.mem_filter.mpr ⟨hr, heq.symm⟩⟩
/-- Canonical tie-broken subgradient selector `Y(X) ∈ ∂h_μ(X)` choosing the least active index. -/
noncomputable def dcaConcaveSubgrad [NeZero k] (F : Set (Euc (Fin d))) (mu : ℝ) (A : EMat n d)
    (X : EMat k d) : EMat k d :=
  dcaConcavePart1Grad F mu A X + ∑ i : Fin n, WithLp.toLp 2 fun ℓ : Fin k ↦
    if ℓ = activeSmoothedIndex F mu A X i then 0
    else euclideanProj (mu⁻¹ • (X ℓ - A i)) (polarSet F)
/-- Inclusion `dcaConcaveSubgrad F mu A X ∈ ∂(dcaConcavePart F mu A)(X)` for `0 < mu`. -/
theorem dcaConcaveSubgrad_mem_hilbertSubdiff [NeZero k] (F : Set (Euc (Fin d))) {mu : ℝ}
    (hmu : 0 < mu) (A : EMat n d) (X : EMat k d) :
    dcaConcaveSubgrad F mu A X ∈ hilbertSubdiff (dcaConcavePart F mu A) X := by
  classical
  exact mem_hilbertSubdiff_dcaConcavePart F hmu A X fun i ↦
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun r : Fin k ↦
      omitCenterSmoothedSum F mu A i r X = maxOmitCenterSmoothedSum F mu A i X) _)).2
/-- One-dimensional two-point dataset `A = [0, 1 / 8]ᵀ` witnessing Subsection 4.2's mismatch. -/
noncomputable def erratum3Data : EMat 2 1 := mat1 ![0, 1 / 8]
/-- Two-center configuration `X = [1 / 4, 1 / 2]ᵀ` for the Subsection 4.2 counterexample. -/
noncomputable def erratum3Centers : EMat 2 1 := mat1 ![1 / 4, 1 / 2]
/-- Vector `Y = [0, 2]ᵀ` produced by Subsection 4.2's unsmoothed `h^{(2)}` subgradient recipe. -/
noncomputable def erratum3Subgrad : EMat 2 1 := mat1 ![0, 2]
private lemma sup'_univ_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]
private lemma dcaConcavePart_unitInterval1D_pair {x₀ x₁ : ℝ} (h0 : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : x₁ ∈ Set.Icc (0 : ℝ) 1) :
    dcaConcavePart1 unitInterval1D 1 erratum3Data (mat1 ![x₀, x₁]) = 0 ∧
      dcaConcavePart unitInterval1D 1 erratum3Data (mat1 ![x₀, x₁]) =
        max (x₁ ^ 2 / 2) (x₀ ^ 2 / 2) + max ((x₁ - 1 / 8) ^ 2 / 2) ((x₀ - 1 / 8) ^ 2 / 2) := by
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hd0 {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      Metric.infDist (vec1Equiv t) (polarSet unitInterval1D) = 0 := by
    rw [polarSet_unitInterval1D, ← norm_sub_euclideanProj_eq_infDist
      ⟨0, interior_subset zero_mem_interior_unitInterval1D⟩
      isCompact_unitInterval1D.isClosed convex_unitInterval1D, euclideanProj_unitInterval1D_vec1,
      min_eq_right ht.2, max_eq_right ht.1, sub_self, norm_zero]
  have hsg {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      smoothedGauge unitInterval1D 1 (vec1Equiv t) = t ^ 2 / 2 := by
    rw [smoothedGauge_eq_norm_sq_sub_infDist_sq unitInterval1D zero_lt_one, inv_one, one_smul,
      hd0 ht, norm_vec1Equiv, sq_abs]; ring
  have hI {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      t ∈ Set.Icc (-1 : ℝ) 1 ∧ t - 1 / 8 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨⟨by linarith [ht.1], ht.2⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hc1 : dcaConcavePart1 unitInterval1D 1 erratum3Data (mat1 ![x₀, x₁]) = 0 := by
    rw [dcaConcavePart1, Fin.sum_univ_two]; simp only [Fin.sum_univ_two, erratum3Data, mat1_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, one_smul, ← map_sub, sub_zero,
      hd0 (hI h0).1, hd0 (hI h1).1, hd0 (hI h0).2, hd0 (hI h1).2]; ring
  refine ⟨hc1, ?_⟩; rw [dcaConcavePart, hc1, zero_add, dcaConcavePart2, Fin.sum_univ_two,
    sup'_univ_fin2, sup'_univ_fin2]
  simp only [herase0, herase1, Finset.sum_singleton, erratum3Data, mat1_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← map_sub, sub_zero, hsg (hI h0).1, hsg (hI h1).1,
    hsg (hI h0).2, hsg (hI h1).2]
private lemma hilbertSubdiff_gauge_unitInterval1D_pos {x : ℝ} (hx : 0 < x) :
    hilbertSubdiff (gauge unitInterval1D) (vec1Equiv x) = {vec1Equiv 1} := by
  refine Subset.antisymm (fun w hw ↦ mem_singleton_iff.mpr ?_) (singleton_subset_iff.mpr ?_)
  · rw [mem_hilbertSubdiff_iff] at hw
    have hw_eq : vec1Equiv (w 0) = w := by simpa using vec1Equiv.apply_symm_apply w
    have h1 := hw (vec1Equiv (x + x / 2)); have h2 := hw (vec1Equiv (x - x / 2))
    rw [← hw_eq, ← map_sub, inner_vec1Equiv, gauge_unitInterval1D_vec1, gauge_unitInterval1D_vec1,
      abs_of_pos hx, abs_of_pos (by linarith)] at h1 h2; rw [← hw_eq, show w 0 = 1 by nlinarith]
  · rw [mem_hilbertSubdiff_iff]; intro y
    have hy_eq : vec1Equiv (y 0) = y := by simpa using vec1Equiv.apply_symm_apply y
    rw [← hy_eq, ← map_sub, inner_vec1Equiv, gauge_unitInterval1D_vec1, gauge_unitInterval1D_vec1,
      abs_of_pos hx]; linarith [le_abs_self (y 0)]
/-- Counterexample on `unitInterval1D` showing Subsection 4.2's unsmoothed `h^{(2)}` formula
differs from `h_μ` and yields `Y = [0, 2]ᵀ ∉ ∂h_μ(X)`. -/
theorem erratum3_compY_subgradient_counterexample :
    Function.Injective erratum3Data ∧
    dcaConcavePart unitInterval1D 1 erratum3Data erratum3Centers ≠
      dcaConcavePart1 unitInterval1D 1 erratum3Data erratum3Centers +
        dcConcavePart unitInterval1D erratum3Data erratum3Centers ∧
    (∀ i : Fin 2, omitCenterGaugeSum unitInterval1D erratum3Data i 0 erratum3Centers =
        maxOmitCenterGaugeSum unitInterval1D erratum3Data i erratum3Centers ∧
      hilbertSubdiff (gauge unitInterval1D) (erratum3Centers 1 - erratum3Data i) = {vec1Equiv 1}) ∧
    erratum3Subgrad ∈ hilbertSubdiff (fun X ↦ dcaConcavePart1 unitInterval1D 1 erratum3Data X +
      dcConcavePart unitInterval1D erratum3Data X) erratum3Centers ∧
    erratum3Subgrad ∉ hilbertSubdiff
      (dcaConcavePart unitInterval1D 1 erratum3Data) erratum3Centers := by
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hinj : Function.Injective erratum3Data := fun i j hij ↦ by
    have h0 := congrArg (fun v ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp [erratum3Data] at h0 ⊢
  obtain ⟨hc1X, hXraw⟩ := dcaConcavePart_unitInterval1D_pair (x₀ := 1 / 4) (x₁ := 1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hc1X' : dcaConcavePart1 unitInterval1D 1 erratum3Data erratum3Centers = 0 := hc1X
  have hXval : dcaConcavePart unitInterval1D 1 erratum3Data erratum3Centers = 25 / 128 := by
    rw [erratum3Centers, hXraw]; norm_num
  have hQ (i : Fin 2) : omitCenterGaugeSum unitInterval1D erratum3Data i 0 erratum3Centers =
        maxOmitCenterGaugeSum unitInterval1D erratum3Data i erratum3Centers ∧
      maxOmitCenterGaugeSum unitInterval1D erratum3Data i erratum3Centers =
        if i = 0 then 1 / 2 else 3 / 8 := by
    fin_cases i <;> simp only [maxOmitCenterGaugeSum, sup'_univ_fin2, omitCenterGaugeSum, herase0,
      herase1, Finset.sum_singleton, erratum3Data, erratum3Centers, mat1_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← map_sub, gauge_unitInterval1D_vec1] <;> norm_num
  have hdcX : dcConcavePart unitInterval1D erratum3Data erratum3Centers = 7 / 8 :=
    (Fin.sum_univ_two _).trans <| (congrArg₂ (· + ·) (hQ 0).2 (hQ 1).2).trans (by norm_num)
  have hact : ∀ i : Fin 2, omitCenterGaugeSum unitInterval1D erratum3Data i 0 erratum3Centers =
        maxOmitCenterGaugeSum unitInterval1D erratum3Data i erratum3Centers ∧
      hilbertSubdiff (gauge unitInterval1D) (erratum3Centers 1 - erratum3Data i) = {vec1Equiv 1} :=
    Fin.forall_fin_two.mpr ⟨⟨(hQ 0).1, by
      rw [show erratum3Centers 1 - erratum3Data 0 = vec1Equiv (1 / 2) by
        simp [erratum3Centers, erratum3Data]]
      exact hilbertSubdiff_gauge_unitInterval1D_pos (by norm_num)⟩, ⟨(hQ 1).1, by
      rw [show erratum3Centers 1 - erratum3Data 1 = vec1Equiv (3 / 8) by
        simp only [erratum3Centers, erratum3Data, mat1_apply, Matrix.cons_val_one, ← map_sub]
        congr 1; norm_num]
      exact hilbertSubdiff_gauge_unitInterval1D_pos (by norm_num)⟩⟩
  have hY_mem : erratum3Subgrad ∈ hilbertSubdiff (fun X ↦
      dcaConcavePart1 unitInterval1D 1 erratum3Data X +
        dcConcavePart unitInterval1D erratum3Data X) erratum3Centers := by
    let v : Fin 2 → Fin 2 → Euc (Fin 1) := fun _ ℓ ↦ if ℓ = 0 then 0 else vec1Equiv 1
    have hY_eq : erratum3Subgrad = dcaConcavePart1Grad unitInterval1D 1 erratum3Data
        erratum3Centers + ∑ i : Fin 2, WithLp.toLp 2 (v i) := by
      ext p j; fin_cases j; fin_cases p <;>
      · simp only [erratum3Subgrad, v, PiLp.add_apply, dcaConcavePart1Grad_apply, Fin.sum_univ_two,
          erratum3Centers, erratum3Data, mat1_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          inv_one, one_smul, ← map_sub, polarSet_unitInterval1D, euclideanProj_unitInterval1D_vec1]
        simp; norm_num
    rw [hY_eq]; refine add_mem_hilbertSubdiff
      (dcaConcavePart1Grad_mem_hilbertSubdiff unitInterval1D zero_lt_one _ _)
      (sum_mem_hilbertSubdiff_dcConcavePart (r := fun _ ↦ 0) (fun i ↦ (hact i).1)
        (fun _ ↦ rfl) fun i ℓ hℓ ↦ ?_)
    have hℓ1 : ℓ = 1 := by omega
    subst hℓ1; simp only [v, one_ne_zero, ↓reduceIte, (hact i).2, mem_singleton_iff]
  have hY_not_mem : erratum3Subgrad ∉ hilbertSubdiff
      (dcaConcavePart unitInterval1D 1 erratum3Data) erratum3Centers := fun hmem ↦ by
    have hZ := mem_hilbertSubdiff_iff.mp hmem (mat1 ![1 / 4, 3 / 4])
    have hZval : dcaConcavePart unitInterval1D 1 erratum3Data (mat1 ![1 / 4, 3 / 4]) = 61 / 128 :=
      (dcaConcavePart_unitInterval1D_pair ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩).2.trans (by norm_num)
    have hinner : ⟪erratum3Subgrad, mat1 ![1 / 4, 3 / 4] - erratum3Centers⟫_ℝ = 1 / 2 := by
      simp only [inner_euclideanMatrix, Fin.sum_univ_two, erratum3Subgrad, erratum3Centers,
        PiLp.sub_apply, mat1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_sub,
        inner_vec1Equiv]; norm_num
    linarith
  exact ⟨hinj, by linarith, hact, hY_mem, hY_not_mem⟩

/-! ### 4. Closed-form DCA subproblem solution -/

/-- Right-hand side vector `B_p = Y_p + (n / μ) • Ā` in `\eqref{eq:linear-system}`. -/
noncomputable def dcaSubproblemRhs (mu : ℝ) (A : EMat n d) (Y : EMat k d) (p : Fin k) :
    Euc (Fin d) := Y p + ((n : ℝ) / mu) • dataCentroid A
/-- Total row sum `σ = (μ / n) • ∑_p B_p` of the DCA subproblem solution. -/
noncomputable def dcaSubproblemSum (mu : ℝ) (A : EMat n d) (Y : EMat k d) : Euc (Fin d) :=
  (mu / (n : ℝ)) • ∑ p : Fin k, dcaSubproblemRhs mu A Y p
/-- Closed-form DCA subproblem solution `\eqref{eq:closed-form-update}`. -/
noncomputable def dcaSubproblemSol (lam mu : ℝ) (A : EMat n d) (Y : EMat k d) : EMat k d :=
  WithLp.toLp 2 fun p : Fin k ↦ ((n : ℝ) * (mu⁻¹ + lam * (k : ℝ)))⁻¹ •
    (dcaSubproblemRhs mu A Y p + (lam * (n : ℝ)) • dcaSubproblemSum mu A Y)
theorem dcaSubproblemSol_def (lam mu : ℝ) (A : EMat n d) (Y : EMat k d) :
    dcaSubproblemSol lam mu A Y = WithLp.toLp 2 fun p : Fin k ↦
      ((n : ℝ) * (mu⁻¹ + lam * (k : ℝ)))⁻¹ •
        (dcaSubproblemRhs mu A Y p + (lam * (n : ℝ)) • dcaSubproblemSum mu A Y) := by rfl
@[simp, grind =] theorem dcaSubproblemSol_apply (lam mu : ℝ) (A : EMat n d) (Y : EMat k d)
    (p : Fin k) : dcaSubproblemSol lam mu A Y p = ((n : ℝ) * (mu⁻¹ + lam * (k : ℝ)))⁻¹ •
      (dcaSubproblemRhs mu A Y p + (lam * (n : ℝ)) • dcaSubproblemSum mu A Y) := by rfl
private lemma dcaConvexGrad_row_add_centroid (lam mu : ℝ) (A : EMat n d) (X : EMat k d)
    (p : Fin k) : dcaConvexGrad lam mu A X p + ((n : ℝ) / mu) • dataCentroid A =
      ((mu⁻¹ + lam * ((k : ℝ) - 1)) * (n : ℝ)) • X p -
        (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, X j := by
  have hk1 : 1 ≤ k := by have := p.isLt; omega
  have herase : ∑ j ∈ Finset.univ.erase p, (X p - X j) =
      ((k : ℝ) - 1) • X p - ∑ j ∈ Finset.univ.erase p, X j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hk1, Nat.cast_one]
  rw [dcaConvexGrad_apply, herase, smul_sub, smul_sub, smul_smul, ← show
    ((n : ℝ) / mu) • X p + (lam * (n : ℝ) * ((k : ℝ) - 1)) • X p =
      ((mu⁻¹ + lam * ((k : ℝ) - 1)) * (n : ℝ)) • X p by
    rw [← add_smul]; congr 1; rw [div_eq_inv_mul]; ring]; abel
private lemma dcaConvexGrad_row_total_sum (lam mu : ℝ) (A : EMat n d) (X : EMat k d) (p : Fin k) :
    dcaConvexGrad lam mu A X p + ((n : ℝ) / mu) • dataCentroid A =
      ((n : ℝ) * (mu⁻¹ + lam * (k : ℝ))) • X p - (lam * (n : ℝ)) • ∑ j : Fin k, X j := by
  rw [dcaConvexGrad_row_add_centroid,
    eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ X (Finset.mem_univ p)), smul_sub, ← show
    ((mu⁻¹ + lam * ((k : ℝ) - 1)) * (n : ℝ)) • X p + (lam * (n : ℝ)) • X p =
      ((n : ℝ) * (mu⁻¹ + lam * (k : ℝ))) • X p by rw [← add_smul]; congr 1; ring]; abel
/-- Equivalence between `∇g_μ(X) = Y` (`\eqref{condition}`) and `\eqref{eq:linear-system}`. -/
theorem dcaConvexGrad_eq_iff_linear_system (lam mu : ℝ) (A : EMat n d) (X Y : EMat k d) :
    dcaConvexGrad lam mu A X = Y ↔ ∀ p : Fin k,
      ((mu⁻¹ + lam * ((k : ℝ) - 1)) * (n : ℝ)) • X p -
        (lam * (n : ℝ)) • (∑ j ∈ Finset.univ.erase p, X j) = dcaSubproblemRhs mu A Y p := by
  refine ⟨fun h p ↦ by rw [← dcaConvexGrad_row_add_centroid, h]; rfl, fun h ↦ ?_⟩
  ext p j; have hp := h p
  rw [← dcaConvexGrad_row_add_centroid, dcaSubproblemRhs, add_left_inj] at hp
  exact congrArg (fun v ↦ v j) hp
/-- Total-sum identity `∑_j X_j = dcaSubproblemSum mu A Y` whenever `∇g_μ(X) = Y`. -/
theorem sum_eq_dcaSubproblemSum_of_dcaConvexGrad_eq [NeZero n] (lam : ℝ) {mu : ℝ} (hmu : 0 < mu)
    (A : EMat n d) {X Y : EMat k d} (hgrad : dcaConvexGrad lam mu A X = Y) :
    (∑ j : Fin k, X j) = dcaSubproblemSum mu A Y := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum : ∑ p : Fin k, dcaSubproblemRhs mu A Y p = ((n : ℝ) / mu) • ∑ j : Fin k, X j := by
    simp_rw [dcaSubproblemRhs, ← hgrad, dcaConvexGrad_row_total_sum, Finset.sum_sub_distrib,
      ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← sub_smul]; congr 1; rw [div_eq_mul_inv]; ring
  rw [dcaSubproblemSum, hsum, smul_smul,
    show mu / (n : ℝ) * ((n : ℝ) / mu) = 1 by field_simp [hn, hmu.ne'], one_smul]
/-- Exact solution verification `dcaConvexGrad lam mu A (dcaSubproblemSol lam mu A Y) = Y`. -/
@[simp, grind =] theorem dcaConvexGrad_dcaSubproblemSol [NeZero n] {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (A : EMat n d) (Y : EMat k d) :
    dcaConvexGrad lam mu A (dcaSubproblemSol lam mu A Y) = Y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  let c : ℝ := (n : ℝ) * (mu⁻¹ + lam * (k : ℝ))
  have hc_pos : 0 < c := mul_pos hn_pos (add_pos_of_pos_of_nonneg (inv_pos.mpr hmu) (by positivity))
  let S : Euc (Fin d) := ∑ p : Fin k, dcaSubproblemRhs mu A Y p
  have hsum_sol : (∑ j : Fin k, dcaSubproblemSol lam mu A Y j) = dcaSubproblemSum mu A Y := by
    simp_rw [dcaSubproblemSol_apply, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, dcaSubproblemSum]
    change c⁻¹ • (S + (k : ℝ) • ((lam * (n : ℝ)) • ((mu / (n : ℝ)) • S))) = (mu / (n : ℝ)) • S
    rw [show S + (k : ℝ) • ((lam * (n : ℝ)) • ((mu / (n : ℝ)) • S)) =
      (1 + (k : ℝ) * (lam * (n : ℝ)) * (mu / (n : ℝ))) • S by
      rw [add_smul, one_smul, smul_smul, smul_smul], smul_smul]
    congr 1; dsimp only [c]; field_simp [hn_pos.ne', hmu.ne', hc_pos.ne']
  ext p j; have hrow := dcaConvexGrad_row_total_sum lam mu A (dcaSubproblemSol lam mu A Y) p
  rw [hsum_sol, dcaSubproblemSol_apply, smul_inv_smul₀ hc_pos.ne', add_sub_cancel_right,
    dcaSubproblemRhs, add_left_inj] at hrow
  exact congrArg (fun v ↦ v j) hrow
/-- Gradient evaluation `gradient (dcaConvexPart lam mu A) (dcaSubproblemSol ...) = Y`. -/
theorem gradient_dcaConvexPart_dcaSubproblemSol [NeZero n] {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (A : EMat n d) (Y : EMat k d) :
    gradient (dcaConvexPart lam mu A) (dcaSubproblemSol lam mu A Y) = Y := by
  rw [gradient_dcaConvexPart, dcaConvexGrad_dcaSubproblemSol hlam hmu A Y]
/-- Unique closed-form characterization `dcaConvexGrad lam mu A X = Y ↔ X = dcaSubproblemSol`. -/
theorem dcaConvexGrad_eq_iff_eq_dcaSubproblemSol [NeZero n] {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (A : EMat n d) (X Y : EMat k d) :
    dcaConvexGrad lam mu A X = Y ↔ X = dcaSubproblemSol lam mu A Y := by
  refine ⟨fun hgrad ↦ ?_, fun hX ↦ hX ▸ dcaConvexGrad_dcaSubproblemSol hlam hmu A Y⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have hc_pos : 0 < (n : ℝ) * (mu⁻¹ + lam * (k : ℝ)) :=
    mul_pos hn_pos (add_pos_of_pos_of_nonneg (inv_pos.mpr hmu) (by positivity))
  ext p j; have hrow := dcaConvexGrad_row_total_sum lam mu A X p
  rw [hgrad, sum_eq_dcaSubproblemSum_of_dcaConvexGrad_eq lam hmu A hgrad, ← dcaSubproblemRhs]
    at hrow
  exact congrArg (fun v ↦ v j) <| show X p = dcaSubproblemSol lam mu A Y p by
    rw [dcaSubproblemSol_apply, ← eq_add_of_sub_eq hrow.symm, inv_smul_smul₀ hc_pos.ne']
/-- Variational optimality characterization of `\eqref{eq:dca-step}` (`X = dcaSubproblemSol`). -/
theorem isMinOn_dcaSubproblem_iff [NeZero n] {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (A : EMat n d) (X Y : EMat k d) :
    IsMinOn (fun Z : EMat k d ↦ dcaConvexPart lam mu A Z - ⟪Y, Z⟫_ℝ) Set.univ X ↔
      X = dcaSubproblemSol lam mu A Y := by
  let Xsol := dcaSubproblemSol lam mu A Y
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have hquad (Z : EMat k d) :
      (dcaConvexPart lam mu A Z - ⟪Y, Z⟫_ℝ) - (dcaConvexPart lam mu A Xsol - ⟪Y, Xsol⟫_ℝ) =
        ((n : ℝ) / (2 * mu)) * ‖Z - Xsol‖ ^ 2 + fusionPenalty lam n (Z - Xsol) := by
    have hadd := dcaConvexPart_add_sub lam mu A Xsol (Z - Xsol)
    rw [add_sub_cancel, dcaConvexGrad_dcaSubproblemSol hlam hmu A Y, inner_sub_right] at hadd
    linarith
  rw [isMinOn_univ_iff]; refine ⟨fun hmin ↦ ?_, fun hX Z ↦ ?_⟩
  · have hcoef : 0 < (n : ℝ) / (2 * mu) := by positivity
    have hsq : ‖X - Xsol‖ ^ 2 ≤ 0 := by
      nlinarith [hmin Xsol, hquad X, fusionPenalty_nonneg hlam n (X - Xsol)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · subst hX; have hterm : 0 ≤ ((n : ℝ) / (2 * mu)) * ‖Z - Xsol‖ ^ 2 := by positivity
    linarith [hquad Z, fusionPenalty_nonneg hlam n (Z - Xsol)]

end Papers.arxiv_2601_16576
