module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijeth Hebbar, Spencer Hutchinson,
   Mahnoosh Alizadeh, and Cédric Langbort, "Steady-state Based Approach to Online Non-stochastic
   Control", arXiv:2604.17686v1, https://arxiv.org/abs/2604.17686. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_17686.FTPLBase

/-!
# Suggala–Netrapalli FTPL Stability and Batched Static Regret Bounds

This module formalizes the generalized Follow-the-Perturbed-Leader (FTPL) $\ell_1$ stability bound
under $\mathrm{Exp}(\eta)^N$ perturbations with an $\varepsilon$-approximate minimization oracle
(`arXiv:2604.17686v1`, Appendix B, Lemma 11), together with its specialization to batched stage
costs and the expected static FTPL batch-regret bound (`arXiv:2604.17686v1`, Appendix C,
Term $(A)$).

## Main declarations

* `expected_l1Norm_sub_approxMin_le`, `expected_l1Norm_sub_approxMin_le_fifty`:
  Suggala–Netrapalli expected $\ell_1$ stability bounds for $\varepsilon$-approximate minimizers
  perturbed by $\mathrm{Exp}(\eta)^N$.
* `batchCost`, `sum_batchCost_eq_sum_range`, `abs_batchCost_sub_le_norm`: batched cumulative cost
  $F_n(z) = \sum_{r=0}^{H-1} f_{n H + r}(z)$, horizon decomposition, and $(H L)$-Lipschitz bound.
* `expected_batched_ftpl_stability_le`, `expected_batched_ftpl_stability_le_fifty`,
  `expected_batched_ftpl_norm_stability_le`, `expected_batched_ftpl_norm_stability_le_fifty`:
  expected $\ell_1$ and Euclidean $\ell_2$ iterate stability bounds across $h > 0$ batches of
  size $H > 0$.
* `expected_batched_ftpl_regret_le`, `expected_batched_ftpl_regret_le_fifty`: expected static
  FTPL batch-regret bounds across $N_H$ batches of size $H$.

## Source correspondence

* `\label{eq:batched-costs}` (`arXiv:2604.17686v1`, Section IV): `batchCost`,
  `sum_batchCost_eq_sum_range`.
* `\label{lem:generalized-stability-bd}` and `\label{eq:stab_bound}` (`arXiv:2604.17686v1`,
  Appendix B, Lemma 11): `expected_l1Norm_sub_approxMin_le`,
  `expected_batched_ftpl_stability_le`, `expected_batched_ftpl_stability_le_fifty`,
  `expected_batched_ftpl_norm_stability_le`, `expected_batched_ftpl_norm_stability_le_fifty`.
* Appendix C, Term $(A)$ bound (`arXiv:2604.17686v1`, Section C):
  `expected_batched_ftpl_regret_le`, `expected_batched_ftpl_regret_le_fifty`.

## Formalization Notes

* Statement discrepancy in `\label{lem:generalized-stability-bd}` (`\eqref{eq:stab_bound}`,
  `arXiv:2604.17686v1`): each batch objective $F_n$ sums $H$ stage costs of Lipschitz constant $L$,
  so the perturbation across $h$ batches has Lipschitz constant $h H L$ rather than $h L$. The
  first term on the right-hand side of `\eqref{eq:stab_bound}` omits the factor $H$ (which is
  restored when the bound is invoked later in Appendix C); the repaired bounds include $H$
  explicitly in `expected_batched_ftpl_stability_le` and
  `expected_batched_ftpl_stability_le_fifty`.
* Statement discrepancy in Appendix C, Term $(A)$ display (`arXiv:2604.17686v1`): when the feasible
  set satisfies the $\ell_\infty$ radius bound $\|z\|_\infty \le \bar D$, the coordinatewise
  diameter is $2 \bar D$, so $\mathbb{E}[\langle \sigma, z^\star - z^1 \rangle]$ is bounded by
  $2 \bar D N / \eta$ rather than $\bar D N / \eta$; accordingly, the middle term in
  `expected_batched_ftpl_regret_le` and `expected_batched_ftpl_regret_le_fifty` is
  $2 \bar D N / \eta$.
-/

@[expose] public section

namespace Papers.arxiv_2604_17686

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Suggala–Netrapalli generalized FTPL stability bound -/

section GeneralizedStability

/-- Step A (single-coordinate 5-inequality cancellation): on the nonnegative orthant, when
$c \le \sigma_j$ ($0 < c$), comparing $\varepsilon$-approximate minimizers at $\sigma$,
$\sigma - c e_j$, and $\sigma + c e_j$ bounds $c |\tilde w(\sigma)_j - w(\sigma)_j|$ in terms of
$c (w(\sigma - c e_j)_j - w(\sigma + c e_j)_j)$, $M \|\tilde w(\sigma) - w(\sigma)\|_1$, and
$5 \varepsilon$. -/
private lemma coord_sub_approxMin_le_of_le {N : ℕ} {M ε c : ℝ} (hc : 0 < c)
    {Z : Set (EuclideanSpace ℝ (Fin N))} {S_base Δ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΔ : ∀ x ∈ Z, ∀ y ∈ Z, |Δ x - Δ y| ≤ M * l1Norm (x - y))
    {w wTilde : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw_mem : ∀ σ, w σ ∈ Z ∧ wTilde σ ∈ Z)
    (hw_opt : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + S_base x) Z ε (w σ))
    (hwTilde_opt : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + S_base x + Δ x) Z ε (wTilde σ))
    {σ : EuclideanSpace ℝ (Fin N)} (hσ : ∀ i, 0 ≤ σ i) (j : Fin N) (hcσ : c ≤ σ j) :
    let ej := EuclideanSpace.single j (1 : ℝ)
    c * |wTilde σ j - w σ j| ≤
      c * (w (σ - c • ej) j - w (σ + c • ej) j) +
        M * l1Norm (wTilde σ - w σ) + 5 * ε := by
  intro ej
  have hσm : ∀ i : Fin N, 0 ≤ (σ - c • ej) i := fun i ↦ by
    simp only [PiLp.sub_apply, PiLp.smul_apply, ej, PiLp.single_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij; linarith
    · linarith [hσ i]
  have hσp : ∀ i : Fin N, 0 ≤ (σ + c • ej) i := fun i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, ej, PiLp.single_apply, smul_eq_mul]
    split_ifs with hij
    · linarith [hσ i]
    · linarith [hσ i]
  have hin_m : ∀ x : EuclideanSpace ℝ (Fin N),
      inner ℝ (σ - c • ej) x = inner ℝ σ x - c * x j := fun x ↦ by
    rw [inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hin_p : ∀ x : EuclideanSpace ℝ (Fin N),
      inner ℝ (σ + c • ej) x = inner ℝ σ x + c * x j := fun x ↦ by
    rw [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  set z := w σ
  set zt := wTilde σ
  set zm := w (σ - c • ej)
  set zp := w (σ + c • ej)
  have hz : z ∈ Z := (hw_mem σ).1
  have hzt : zt ∈ Z := (hw_mem σ).2
  have hzm : zm ∈ Z := (hw_mem (σ - c • ej)).1
  have hzp : zp ∈ Z := (hw_mem (σ + c • ej)).1
  have h_opt_z := (hw_opt σ hσ).2
  have h_opt_zt := (hwTilde_opt σ hσ).2
  have h_opt_zm := (hw_opt (σ - c • ej) hσm).2
  have h_opt_zp := (hw_opt (σ + c • ej) hσp).2
  have hΔ_bound : Δ z - Δ zt ≤ M * l1Norm (zt - z) := by
    calc
      Δ z - Δ zt ≤ |Δ z - Δ zt| := le_abs_self _
      _ = |Δ zt - Δ z| := abs_sub_comm _ _
      _ ≤ M * l1Norm (zt - z) := hΔ zt hzt z hz
  have h1 := h_opt_z zm hzm
  have h4 := h_opt_z zp hzp
  have h3 := h_opt_zt z hz
  rcases le_or_gt (z j) (zt j) with hle | hgt
  · have h2 := h_opt_zm zt hzt
    have h5 := h_opt_zp z hz
    simp only [hin_m, hin_p] at h2 h5
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · have h2 := h_opt_zm z hz
    have h5 := h_opt_zp zt hzt
    simp only [hin_m, hin_p] at h2 h5
    rw [abs_of_neg (sub_neg.mpr hgt)]
    linarith

/-- Step A (vector $\ell_1$ bound): summing the coordinatewise 5-inequality estimate over
`j : Fin (n + 1)` with shift $c = 2 (n + 1) M$ yields
$((n + 1) M) \|\tilde w(\sigma) - w(\sigma)\|_1 \le c \sum_j H_j(\sigma) + 5 (n + 1) \varepsilon$
for every $\sigma$ in the nonnegative orthant. -/
private lemma l1Norm_sub_approxMin_le_sum_pointwise {n : ℕ} {M ε D_inf : ℝ}
    (hM : 0 < M) (hε : 0 ≤ ε)
    {Z : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hDiam : ∀ x ∈ Z, ∀ y ∈ Z, ∀ i, |x i - y i| ≤ D_inf)
    {S_base Δ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hΔ : ∀ x ∈ Z, ∀ y ∈ Z, |Δ x - Δ y| ≤ M * l1Norm (x - y))
    {w wTilde : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hw_mem : ∀ σ, w σ ∈ Z ∧ wTilde σ ∈ Z)
    (hw_opt : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + S_base x) Z ε (w σ))
    (hwTilde_opt : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + S_base x + Δ x) Z ε (wTilde σ))
    {σ : EuclideanSpace ℝ (Fin (n + 1))} (hσ : ∀ i, 0 ≤ σ i) :
    let c : ℝ := 2 * ((n + 1 : ℕ) : ℝ) * M
    (((n + 1 : ℕ) : ℝ) * M) * l1Norm (wTilde σ - w σ) ≤
      c * (∑ j : Fin (n + 1),
          if c ≤ σ j then
            w (σ - c • EuclideanSpace.single j (1 : ℝ)) j -
              w (σ + c • EuclideanSpace.single j (1 : ℝ)) j
          else D_inf) +
        5 * ((n + 1 : ℕ) : ℝ) * ε := by
  intro c
  have hc : 0 < c := by positivity
  have hcoord : ∀ j : Fin (n + 1),
      c * |wTilde σ j - w σ j| ≤
        c * (if c ≤ σ j then
              w (σ - c • EuclideanSpace.single j (1 : ℝ)) j -
                w (σ + c • EuclideanSpace.single j (1 : ℝ)) j
            else D_inf) +
          M * l1Norm (wTilde σ - w σ) + 5 * ε := fun j ↦ by
    split_ifs with hcσ
    · exact coord_sub_approxMin_le_of_le hc hΔ hw_mem hw_opt hwTilde_opt hσ j hcσ
    · have hdiam_j : |wTilde σ j - w σ j| ≤ D_inf :=
        hDiam (wTilde σ) (hw_mem σ).2 (w σ) (hw_mem σ).1 j
      have hnonneg : 0 ≤ M * l1Norm (wTilde σ - w σ) + 5 * ε :=
        add_nonneg (mul_nonneg hM.le (l1Norm_nonneg _)) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hdiam_j hc.le]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
  have hlhs : ∑ j : Fin (n + 1), c * |wTilde σ j - w σ j| =
      c * l1Norm (wTilde σ - w σ) := by
    rw [← Finset.mul_sum, l1Norm_def]
    rfl
  rw [hlhs] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hc_def : c = 2 * ((n + 1 : ℕ) : ℝ) * M := rfl
  linarith

/-- Step B (1D exponential shift lemma): for any measurable $\varphi : \mathbb{R} \to [0, D_\infty]$
and parameters $0 < \eta$, $0 < c$,
$\int (1_{\{s \ge c\}} (\varphi(s - c) - \varphi(s + c)) + 1_{\{s < c\}} D_\infty) \,
\mathrm{d}\mathrm{Exp}(\eta)(s) \le 3 \eta c D_\infty$. -/
private lemma integral_shift_diff_expMeasure_le {η c D_inf : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hD : 0 ≤ D_inf) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_bounds : ∀ s, 0 ≤ φ s ∧ φ s ≤ D_inf) :
    ∫ s, (if c ≤ s then φ (s - c) - φ (s + c) else D_inf) ∂(expMeasure η) ≤
      3 * η * c * D_inf := by
  have hpdf_eq : gammaPDF 1 η = exponentialPDF η := rfl
  have hpdf_meas : Measurable (exponentialPDF η) := (measurable_exponentialPDFReal η).ennreal_ofReal
  rw [expMeasure, gammaMeasure, hpdf_eq,
    integral_withDensity_eq_integral_toReal_smul hpdf_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  set ρ : ℝ → ℝ := fun s ↦ η * Real.exp (-(η * s))
  have hρ_nonneg : ∀ s, 0 ≤ ρ s := fun s ↦ by dsimp [ρ]; positivity
  have hρ_meas : Measurable ρ := measurable_const.mul (measurable_id.const_mul η).neg.exp
  have hρ_int_Ici : IntegrableOn ρ (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have h_eq : ρ = fun s ↦ η * Real.exp (-η * s) := by ext s; dsimp [ρ]; ring_nf
    rw [h_eq]
    exact (exp_neg_integrableOn_Ioi 0 hη).const_mul η
  have hφρ_int_Ici : ∀ a : ℝ, 0 ≤ a →
      Integrable (fun u ↦ (Ici a).indicator (fun u ↦ φ u * ρ u) u) volume := fun a ha ↦ by
    rw [integrable_indicator_iff measurableSet_Ici]
    have hdom_a : IntegrableOn (fun u ↦ D_inf * ρ u) (Ici a) volume :=
      IntegrableOn.mono_set (hρ_int_Ici.const_mul D_inf) (Ici_subset_Ici.mpr ha)
    refine hdom_a.mono' (hφ_meas.mul hρ_meas).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ici]
    refine ae_of_all _ fun u _ ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_bounds u).1 (hρ_nonneg u))]
    exact mul_le_mul_of_nonneg_right (hφ_bounds u).2 (hρ_nonneg u)
  set f₁ : ℝ → ℝ := (Ico 0 c).indicator (fun s ↦ D_inf * ρ s)
  set f₂ : ℝ → ℝ := (Ici c).indicator (fun s ↦ φ (s - c) * ρ s)
  set f₃ : ℝ → ℝ := (Ici c).indicator (fun s ↦ φ (s + c) * ρ s)
  have hf_decomp : (fun s : ℝ ↦
      (exponentialPDF η s).toReal • (if c ≤ s then φ (s - c) - φ (s + c) else D_inf)) =
      fun s ↦ f₁ s + (f₂ s - f₃ s) := by
    ext s
    simp only [toReal_exponentialPDF_eq hη, smul_eq_mul, f₁, f₂, f₃, indicator, mem_Ico, mem_Ici]
    by_cases hs0 : 0 ≤ s
    · by_cases hsc : c ≤ s
      · have hlt : ¬ s < c := not_lt_of_ge hsc
        simp only [hs0, hsc, hlt, and_false, ite_true, ite_false, ρ]
        ring
      · have hlt : s < c := lt_of_not_ge hsc
        simp only [hs0, hsc, hlt, and_self, ite_true, ite_false, ρ]
        ring
    · have hnot_c : ¬ c ≤ s := fun h ↦ hs0 (hc.le.trans h)
      simp [hs0, hnot_c]
  have hf₁_int : Integrable f₁ volume := by
    rw [integrable_indicator_iff measurableSet_Ico]
    exact IntegrableOn.mono_set (hρ_int_Ici.const_mul D_inf) Ico_subset_Ici_self
  have hf₂_shift : ∀ u : ℝ, f₂ (u + c) =
      Real.exp (-(η * c)) * (Ici 0).indicator (fun v ↦ φ v * ρ v) u := fun u ↦ by
    simp only [f₂, ρ, indicator, mem_Ici]
    by_cases hu : 0 ≤ u
    · have huc : c ≤ u + c := by linarith
      simp only [hu, huc, ite_true, add_sub_cancel_right]
      rw [show -(η * (u + c)) = -(η * c) + -(η * u) by ring, Real.exp_add]
      ring
    · have huc : ¬ c ≤ u + c := by linarith
      simp [hu, huc]
  have hf₃_shift : ∀ u : ℝ, f₃ (u + (-c)) =
      Real.exp (η * c) * (Ici (2 * c)).indicator (fun v ↦ φ v * ρ v) u := fun u ↦ by
    simp only [f₃, ρ, indicator, mem_Ici]
    by_cases hu : 2 * c ≤ u
    · have huc : c ≤ u + -c := by linarith
      have harg : u + -c + c = u := by ring
      simp only [hu, huc, ite_true, harg]
      rw [show -(η * (u + -c)) = η * c + -(η * u) by ring, Real.exp_add]
      ring
    · have huc : ¬ c ≤ u + -c := by linarith
      simp [hu, huc]
  have hf₂_int : Integrable f₂ volume := by
    have hcomp : Integrable (fun u ↦ f₂ (u + c)) volume := by
      simp_rw [hf₂_shift]
      exact (hφρ_int_Ici 0 le_rfl).const_mul _
    simpa using hcomp.comp_add_right (-c)
  have hf₃_int : Integrable f₃ volume := by
    have hcomp : Integrable (fun u ↦ f₃ (u + -c)) volume := by
      simp_rw [hf₃_shift]
      exact (hφρ_int_Ici (2 * c) (by positivity)).const_mul _
    simpa using hcomp.comp_add_right c
  have hf₂₃_int : Integrable (fun s ↦ f₂ s - f₃ s) volume := hf₂_int.sub hf₃_int
  rw [hf_decomp, integral_add hf₁_int hf₂₃_int, integral_sub hf₂_int hf₃_int]
  have hI₁ : ∫ s, f₁ s ∂volume ≤ η * c * D_inf := by
    have hconst_int : Integrable ((Ico 0 c).indicator (fun _ : ℝ ↦ D_inf * η)) volume :=
      (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Ico
    calc
      ∫ s, f₁ s ∂volume ≤ ∫ s, (Ico 0 c).indicator (fun _ : ℝ ↦ D_inf * η) s ∂volume := by
        refine integral_mono hf₁_int hconst_int fun s ↦ ?_
        simp only [f₁, ρ, indicator, mem_Ico]
        split_ifs with hs
        · have hexp : Real.exp (-(η * s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη.le hs.1))
          have hηexp : η * Real.exp (-(η * s)) ≤ η :=
            mul_le_of_le_one_right hη.le hexp
          exact mul_le_mul_of_nonneg_left hηexp hD
        · exact le_rfl
      _ = η * c * D_inf := by
        rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ico_of_le hc.le]
        ring
  have hI₂ : ∫ s, f₂ s ∂volume =
      Real.exp (-(η * c)) * ∫ u, (Ici 0).indicator (fun v ↦ φ v * ρ v) u ∂volume := by
    rw [← integral_add_right_eq_self f₂ c]
    simp_rw [hf₂_shift]
    exact integral_const_mul _ _
  have hI₃ : ∫ s, f₃ s ∂volume =
      Real.exp (η * c) * ∫ u, (Ici (2 * c)).indicator (fun v ↦ φ v * ρ v) u ∂volume := by
    rw [← integral_add_right_eq_self f₃ (-c)]
    simp_rw [hf₃_shift]
    exact integral_const_mul _ _
  have hI₂₃ : ∫ s, f₂ s ∂volume - ∫ s, f₃ s ∂volume ≤ 2 * η * c * D_inf := by
    rw [hI₂, hI₃]
    set J₀ := ∫ u, (Ici 0).indicator (fun v ↦ φ v * ρ v) u ∂volume
    set J₂ := ∫ u, (Ici (2 * c)).indicator (fun v ↦ φ v * ρ v) u ∂volume
    have hJ₂_nonneg : 0 ≤ J₂ := by
      refine integral_nonneg fun u ↦ ?_
      simp only [indicator, mem_Ici]
      split_ifs
      · exact mul_nonneg (hφ_bounds u).1 (hρ_nonneg u)
      · exact le_rfl
    have hexp_le : Real.exp (-(η * c)) ≤ Real.exp (η * c) :=
      Real.exp_le_exp.mpr (by linarith [mul_pos hη hc])
    have hsub_le : Real.exp (-(η * c)) * J₀ - Real.exp (η * c) * J₂ ≤
        Real.exp (-(η * c)) * (J₀ - J₂) := by
      have hm := mul_le_mul_of_nonneg_right hexp_le hJ₂_nonneg
      linarith
    have hJ_diff : J₀ - J₂ = ∫ u, (Ico 0 (2 * c)).indicator (fun v ↦ φ v * ρ v) u ∂volume := by
      rw [← integral_sub (hφρ_int_Ici 0 le_rfl) (hφρ_int_Ici (2 * c) (by positivity))]
      congr 1 with u
      simp only [indicator, mem_Ici, mem_Ico]
      by_cases hu0 : 0 ≤ u
      · by_cases hu2 : 2 * c ≤ u
        · have hlt : ¬ u < 2 * c := not_lt_of_ge hu2
          simp [hu0, hu2, hlt]
        · have hlt : u < 2 * c := lt_of_not_ge hu2
          simp [hu0, hu2, hlt]
      · have hnot2 : ¬ 2 * c ≤ u := fun h ↦ hu0 ((by positivity : (0 : ℝ) ≤ 2 * c).trans h)
        simp [hu0, hnot2]
    have hJ_diff_nonneg : 0 ≤ J₀ - J₂ := by
      rw [hJ_diff]
      refine integral_nonneg fun u ↦ ?_
      simp only [indicator, mem_Ico]
      split_ifs
      · exact mul_nonneg (hφ_bounds u).1 (hρ_nonneg u)
      · exact le_rfl
    have hexp_le_one : Real.exp (-(η * c)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hη hc).le)
    have hJ_diff_le : J₀ - J₂ ≤ 2 * η * c * D_inf := by
      rw [hJ_diff]
      have hIco_int : Integrable ((Ico 0 (2 * c)).indicator (fun v ↦ φ v * ρ v)) volume := by
        rw [integrable_indicator_iff measurableSet_Ico]
        exact IntegrableOn.mono_set
          ((integrable_indicator_iff measurableSet_Ici).mp (hφρ_int_Ici 0 le_rfl))
          Ico_subset_Ici_self
      have hconst2_int : Integrable ((Ico 0 (2 * c)).indicator (fun _ : ℝ ↦ D_inf * η)) volume :=
        (integrableOn_const (hs := by
          simp [ENNReal.mul_eq_top])).integrable_indicator measurableSet_Ico
      calc
        ∫ u, (Ico 0 (2 * c)).indicator (fun v ↦ φ v * ρ v) u ∂volume
            ≤ ∫ u, (Ico 0 (2 * c)).indicator (fun _ : ℝ ↦ D_inf * η) u ∂volume := by
              refine integral_mono hIco_int hconst2_int fun u ↦ ?_
              simp only [ρ, indicator, mem_Ico]
              split_ifs with hu
              · have hexp_u : Real.exp (-(η * u)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη.le hu.1))
                have hηexp : η * Real.exp (-(η * u)) ≤ η :=
                  mul_le_of_le_one_right hη.le hexp_u
                exact (mul_le_mul_of_nonneg_left hηexp (hφ_bounds u).1).trans
                  (mul_le_mul_of_nonneg_right (hφ_bounds u).2 hη.le)
              · exact le_rfl
        _ = 2 * η * c * D_inf := by
              rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
                Real.volume_real_Ico_of_le (by positivity)]
              ring
    exact hsub_le.trans ((mul_le_of_le_one_left hJ_diff_nonneg hexp_le_one).trans hJ_diff_le)
  linarith

/-- Step C (Fubini over `Measure.pi` via `measurePreserving_piFinSuccAbove`): for each coordinate
`j : Fin (n + 1)`, the shifted-perturbation discrepancy $H_j(\sigma)$ is integrable under
`expVecMeasure (n + 1) η` and has expectation at most $3 \eta c D_\infty$. -/
private lemma integral_shift_coord_expVecMeasure_le {n : ℕ} {η c D_inf : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hD : 0 ≤ D_inf)
    {Z : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hZ : Z.Nonempty)
    (hDiam : ∀ x ∈ Z, ∀ y ∈ Z, ∀ i, |x i - y i| ≤ D_inf)
    {w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hw_meas : Measurable w) (hw_mem : ∀ σ, w σ ∈ Z) (j : Fin (n + 1)) :
    let H_j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun σ ↦
      if c ≤ σ j then
        w (σ - c • EuclideanSpace.single j (1 : ℝ)) j -
          w (σ + c • EuclideanSpace.single j (1 : ℝ)) j
      else D_inf
    Integrable H_j (expVecMeasure (n + 1) η) ∧
      ∫ σ, H_j σ ∂(expVecMeasure (n + 1) η) ≤ 3 * η * c * D_inf := by
  intro H_j
  have : IsProbabilityMeasure (expMeasure η) := isProbabilityMeasure_expMeasure hη
  have : IsProbabilityMeasure (expVecMeasure (n + 1) η) :=
    isProbabilityMeasure_expVecMeasure (n + 1) hη
  have hw_j_meas : Measurable fun σ : EuclideanSpace ℝ (Fin (n + 1)) ↦ w σ j :=
    (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hw_meas)
  have hσ_j_meas : Measurable fun σ : EuclideanSpace ℝ (Fin (n + 1)) ↦ σ j :=
    (measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)
  have hH_meas : Measurable H_j :=
    Measurable.ite (measurableSet_Ici.preimage hσ_j_meas)
      ((hw_j_meas.comp (measurable_id.sub_const _)).sub
        (hw_j_meas.comp (measurable_id.add_const _)))
      measurable_const
  have hH_bound : ∀ σ, |H_j σ| ≤ D_inf := fun σ ↦ by
    dsimp [H_j]
    split_ifs
    · exact hDiam _ (hw_mem _) _ (hw_mem _) j
    · exact (abs_of_nonneg hD).le
  have hH_int : Integrable H_j (expVecMeasure (n + 1) η) :=
    Integrable.of_bound hH_meas.aestronglyMeasurable D_inf
      (ae_of_all _ fun σ ↦ (Real.norm_eq_abs _).trans_le (hH_bound σ))
  refine ⟨hH_int, ?_⟩
  obtain ⟨z₀, hz₀⟩ := hZ
  have hBdd_j : BddBelow ((fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j) '' Z) := by
    refine ⟨z₀ j - D_inf, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h := hDiam z₀ hz₀ x hx j
    linarith [(abs_le.mp h).2]
  set m_j : ℝ := sInf ((fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j) '' Z)
  have hm_bounds : ∀ x ∈ Z, 0 ≤ x j - m_j ∧ x j - m_j ≤ D_inf := fun x hx ↦ by
    refine ⟨sub_nonneg.mpr (csInf_le hBdd_j ⟨x, hx, rfl⟩), ?_⟩
    have hle : x j - D_inf ≤ m_j := by
      refine le_csInf ⟨z₀ j, z₀, hz₀, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have h := hDiam x hx y hy j
      linarith [(abs_le.mp h).2]
    linarith
  set toE := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  set splitE := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have hmp_total : MeasurePreserving (splitE.symm.trans toE)
      ((expMeasure η).prod (Measure.pi fun _ : Fin n ↦ expMeasure η))
      (expVecMeasure (n + 1) η) :=
    (measurePreserving_toLp_expVecMeasure (n + 1) η).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ expMeasure η) j).symm
  have hint_eq : ∫ σ, H_j σ ∂(expVecMeasure (n + 1) η) =
      ∫ p : ℝ × (Fin n → ℝ), H_j (toE (splitE.symm p))
        ∂((expMeasure η).prod (Measure.pi fun _ : Fin n ↦ expMeasure η)) := by
    rw [← hmp_total.map_eq,
      integral_map (splitE.symm.trans toE).measurable.aemeasurable hH_meas.aestronglyMeasurable]
    rfl
  have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ H_j (toE (splitE.symm p)))
      ((expMeasure η).prod (Measure.pi fun _ : Fin n ↦ expMeasure η)) :=
    hmp_total.integrable_comp_of_integrable hH_int
  rw [hint_eq, integral_prod_symm _ hprod_int]
  have hslice : ∀ y : Fin n → ℝ,
      ∫ s : ℝ, H_j (toE (splitE.symm (s, y))) ∂(expMeasure η) ≤ 3 * η * c * D_inf := fun y ↦ by
    set ins : ℝ → (Fin (n + 1) → ℝ) := fun s ↦ splitE.symm (s, y)
    set φ : ℝ → ℝ := fun s ↦ w (toE (ins s)) j - m_j
    have hins_meas : Measurable ins :=
      splitE.symm.measurable.comp (measurable_id.prodMk measurable_const)
    have hφ_meas : Measurable φ := (hw_j_meas.comp (toE.measurable.comp hins_meas)).sub_const m_j
    have hφ_bounds : ∀ s : ℝ, 0 ≤ φ s ∧ φ s ≤ D_inf := fun s ↦ hm_bounds _ (hw_mem _)
    have hsplit_apply :
        ∀ v : Fin (n + 1) → ℝ, splitE v = (v j, fun k : Fin n ↦ v (j.succAbove k)) :=
      fun _ ↦ rfl
    have hins_j : ∀ t : ℝ, ins t j = t := fun t ↦ by
      have h := splitE.apply_symm_apply (t, y)
      exact congrArg Prod.fst (hsplit_apply (ins t) ▸ h)
    have hins_succ : ∀ (t : ℝ) (k : Fin n), ins t (j.succAbove k) = y k := fun t k ↦ by
      have h := splitE.apply_symm_apply (t, y)
      exact congrFun (congrArg Prod.snd (hsplit_apply (ins t) ▸ h)) k
    have hpt : ∀ s : ℝ, H_j (toE (splitE.symm (s, y))) =
        if c ≤ s then φ (s - c) - φ (s + c) else D_inf := fun s ↦ by
      have hcoord_s : (toE (ins s)) j = s := hins_j s
      have hshift_eq : ∀ a : ℝ,
          toE (ins s) + a • EuclideanSpace.single j (1 : ℝ) = toE (ins (s + a)) := fun a ↦ by
        apply toE.symm.injective
        apply splitE.injective
        rw [hsplit_apply, toE.symm_apply_apply, splitE.apply_symm_apply]
        ext
        · simp [toE, hins_j s]
        · rename_i k
          simp [toE, Fin.succAbove_ne j k, hins_succ s k]
      have hsub_eq : toE (ins s) - c • EuclideanSpace.single j (1 : ℝ) = toE (ins (s - c)) := by
        rw [sub_eq_add_neg, ← neg_smul, hshift_eq (-c), ← sub_eq_add_neg]
      dsimp [H_j, φ]
      change (if c ≤ (toE (ins s)) j then
          w (toE (ins s) - c • EuclideanSpace.single j (1 : ℝ)) j -
            w (toE (ins s) + c • EuclideanSpace.single j (1 : ℝ)) j
        else D_inf) = _
      rw [hcoord_s, hsub_eq, hshift_eq c]
      split_ifs <;> ring
    simp_rw [hpt]
    exact integral_shift_diff_expMeasure_le hη hc hD hφ_meas hφ_bounds
  calc
    ∫ y : Fin n → ℝ, (∫ s : ℝ, H_j (toE (splitE.symm (s, y))) ∂(expMeasure η))
        ∂(Measure.pi fun _ : Fin n ↦ expMeasure η)
        ≤ ∫ _y : Fin n → ℝ, (3 * η * c * D_inf)
            ∂(Measure.pi fun _ : Fin n ↦ expMeasure η) :=
          integral_mono hprod_int.integral_prod_right (integrable_const _) hslice
    _ = 3 * η * c * D_inf := by simp

/-- Suggala–Netrapalli generalized FTPL stability bound: if `Z` is nonempty with coordinatewise
$\ell_\infty$ diameter `D_inf`, `Δ` is `M`-Lipschitz on `Z` with respect to `l1Norm` (`0 < M`),
and `w`, `wTilde` are measurable selectors into `Z` that are $\varepsilon$-approximate minimizers
(`0 ≤ ε`) of $x \mapsto \langle \sigma, x \rangle + S_{\mathrm{base}}(x)$ and
$x \mapsto \langle \sigma, x \rangle + S_{\mathrm{base}}(x) + \Delta(x)$ on `Z` whenever
$\sigma \ge 0$, then $\|\tilde w(\sigma) - w(\sigma)\|_1$ is integrable under
`expVecMeasure N η` (`0 < η`) and satisfies
$\mathbb{E}[\|\tilde w(\sigma) - w(\sigma)\|_1] \le 12 \eta M N^2 D_\infty + 5 \varepsilon / M$. -/
theorem expected_l1Norm_sub_approxMin_le {N : ℕ} {η M ε D_inf : ℝ}
    (hη : 0 < η) (hM : 0 < M) (hε : 0 ≤ ε) (hD : 0 ≤ D_inf)
    {Z : Set (EuclideanSpace ℝ (Fin N))} (hZ : Z.Nonempty)
    (hDiam : ∀ x ∈ Z, ∀ y ∈ Z, ∀ i, |x i - y i| ≤ D_inf)
    {S_base Δ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΔ : ∀ x ∈ Z, ∀ y ∈ Z, |Δ x - Δ y| ≤ M * l1Norm (x - y))
    {w wTilde : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw_meas : Measurable w) (hwTilde_meas : Measurable wTilde)
    (hw_mem : ∀ σ, w σ ∈ Z ∧ wTilde σ ∈ Z)
    (hw_opt : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + S_base x) Z ε (w σ))
    (hwTilde_opt : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + S_base x + Δ x) Z ε (wTilde σ)) :
    Integrable (fun σ ↦ l1Norm (wTilde σ - w σ)) (expVecMeasure N η) ∧
      ∫ σ, l1Norm (wTilde σ - w σ) ∂(expVecMeasure N η) ≤
        12 * η * M * (N : ℝ) ^ 2 * D_inf + 5 * ε / M := by
  have : IsProbabilityMeasure (expVecMeasure N η) := isProbabilityMeasure_expVecMeasure N hη
  have hl1_meas : Measurable fun σ ↦ l1Norm (wTilde σ - w σ) :=
    measurable_l1Norm.comp (hwTilde_meas.sub hw_meas)
  have hl1_int : Integrable (fun σ ↦ l1Norm (wTilde σ - w σ))
      (expVecMeasure N η) := by
    refine Integrable.of_bound hl1_meas.aestronglyMeasurable ((N : ℝ) * D_inf)
      (ae_of_all _ fun σ ↦ ?_)
    rw [Real.norm_of_nonneg (l1Norm_nonneg _)]
    exact l1Norm_le_card_mul_of_abs_le fun i ↦
      hDiam (wTilde σ) (hw_mem σ).2 (w σ) (hw_mem σ).1 i
  refine ⟨hl1_int, ?_⟩
  rcases N with _ | n
  · have hzero : (fun σ : EuclideanSpace ℝ (Fin 0) ↦ l1Norm (wTilde σ - w σ)) =
        fun _ ↦ 0 := by
      ext σ; simp [l1Norm_def]
    rw [hzero, integral_zero]
    positivity
  · set c : ℝ := 2 * ((n + 1 : ℕ) : ℝ) * M
    have hc : 0 < c := by positivity
    have hNM : 0 < ((n + 1 : ℕ) : ℝ) * M := by positivity
    set H_coord : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun j σ ↦
      if c ≤ σ j then
        w (σ - c • EuclideanSpace.single j (1 : ℝ)) j -
          w (σ + c • EuclideanSpace.single j (1 : ℝ)) j
      else D_inf
    have hstepC := fun j : Fin (n + 1) ↦
      integral_shift_coord_expVecMeasure_le hη hc hD hZ hDiam hw_meas (fun σ ↦ (hw_mem σ).1) j
    have hH_int : ∀ j : Fin (n + 1), Integrable (H_coord j) (expVecMeasure (n + 1) η) :=
      fun j ↦ (hstepC j).1
    have hH_le : ∀ j : Fin (n + 1),
        ∫ σ, H_coord j σ ∂(expVecMeasure (n + 1) η) ≤ 3 * η * c * D_inf :=
      fun j ↦ (hstepC j).2
    have hlhs_int : Integrable
        (fun σ ↦ (((n + 1 : ℕ) : ℝ) * M) * l1Norm (wTilde σ - w σ))
        (expVecMeasure (n + 1) η) := hl1_int.const_mul _
    have hrhs_int : Integrable
        (fun σ ↦ c * (∑ j : Fin (n + 1), H_coord j σ) + 5 * ((n + 1 : ℕ) : ℝ) * ε)
        (expVecMeasure (n + 1) η) :=
      ((integrable_finsetSum _ fun j _ ↦ hH_int j).const_mul c).add (integrable_const _)
    have hae : (fun σ ↦ (((n + 1 : ℕ) : ℝ) * M) * l1Norm (wTilde σ - w σ))
        ≤ᵐ[expVecMeasure (n + 1) η]
        fun σ ↦ c * (∑ j : Fin (n + 1), H_coord j σ) + 5 * ((n + 1 : ℕ) : ℝ) * ε := by
      filter_upwards [ae_nonneg_expVecMeasure (n + 1) hη] with σ hσ
      exact l1Norm_sub_approxMin_le_sum_pointwise hM hε hDiam hΔ hw_mem hw_opt hwTilde_opt hσ
    have hmul_le : (((n + 1 : ℕ) : ℝ) * M) *
        (∫ σ, l1Norm (wTilde σ - w σ) ∂(expVecMeasure (n + 1) η)) ≤
        (((n + 1 : ℕ) : ℝ) * M) *
          (12 * η * M * ((n + 1 : ℕ) : ℝ) ^ 2 * D_inf + 5 * ε / M) := by
      calc
        (((n + 1 : ℕ) : ℝ) * M) *
            (∫ σ, l1Norm (wTilde σ - w σ) ∂(expVecMeasure (n + 1) η))
            = ∫ σ, (((n + 1 : ℕ) : ℝ) * M) * l1Norm (wTilde σ - w σ)
                ∂(expVecMeasure (n + 1) η) := (integral_const_mul _ _).symm
        _ ≤ ∫ σ, (c * (∑ j : Fin (n + 1), H_coord j σ) + 5 * ((n + 1 : ℕ) : ℝ) * ε)
              ∂(expVecMeasure (n + 1) η) := integral_mono_ae hlhs_int hrhs_int hae
        _ = c * (∑ j : Fin (n + 1), ∫ σ, H_coord j σ ∂(expVecMeasure (n + 1) η)) +
              5 * ((n + 1 : ℕ) : ℝ) * ε := by
              rw [integral_add ((integrable_finsetSum _ fun j _ ↦ hH_int j).const_mul c)
                (integrable_const _), integral_const_mul,
                integral_finsetSum _ fun j _ ↦ hH_int j, integral_const]
              simp
        _ ≤ c * (∑ _j : Fin (n + 1), (3 * η * c * D_inf)) + 5 * ((n + 1 : ℕ) : ℝ) * ε := by
              gcongr
              exact hH_le _
        _ = (((n + 1 : ℕ) : ℝ) * M) *
              (12 * η * M * ((n + 1 : ℕ) : ℝ) ^ 2 * D_inf + 5 * ε / M) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
              field_simp [hM.ne']
              ring
    exact le_of_mul_le_mul_left hmul_le hNM

/-- Relaxed-constant corollary of `expected_l1Norm_sub_approxMin_le` with numerical
coefficients $50$ and $6$:
$\mathbb{E}[\|\tilde w(\sigma) - w(\sigma)\|_1] \le 50 \eta M N^2 D_\infty + 6 \varepsilon / M$. -/
theorem expected_l1Norm_sub_approxMin_le_fifty {N : ℕ} {η M ε D_inf : ℝ}
    (hη : 0 < η) (hM : 0 < M) (hε : 0 ≤ ε) (hD : 0 ≤ D_inf)
    {Z : Set (EuclideanSpace ℝ (Fin N))} (hZ : Z.Nonempty)
    (hDiam : ∀ x ∈ Z, ∀ y ∈ Z, ∀ i, |x i - y i| ≤ D_inf)
    {S_base Δ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΔ : ∀ x ∈ Z, ∀ y ∈ Z, |Δ x - Δ y| ≤ M * l1Norm (x - y))
    {w wTilde : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw_meas : Measurable w) (hwTilde_meas : Measurable wTilde)
    (hw_mem : ∀ σ, w σ ∈ Z ∧ wTilde σ ∈ Z)
    (hw_opt : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + S_base x) Z ε (w σ))
    (hwTilde_opt : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + S_base x + Δ x) Z ε (wTilde σ)) :
    Integrable (fun σ ↦ l1Norm (wTilde σ - w σ)) (expVecMeasure N η) ∧
      ∫ σ, l1Norm (wTilde σ - w σ) ∂(expVecMeasure N η) ≤
        50 * η * M * (N : ℝ) ^ 2 * D_inf + 6 * ε / M := by
  obtain ⟨hint, hle⟩ := expected_l1Norm_sub_approxMin_le hη hM hε hD hZ hDiam hΔ hw_meas
    hwTilde_meas hw_mem hw_opt hwTilde_opt
  refine ⟨hint, hle.trans ?_⟩
  have hnonneg : 0 ≤ η * M * (N : ℝ) ^ 2 * D_inf := by positivity
  have hdiv : 5 * ε / M ≤ 6 * ε / M := div_le_div_of_nonneg_right (by linarith) hM.le
  linarith

end GeneralizedStability

/-! ### Batched FTPL stability and static batch-regret bounds -/

section BatchedFTPL

/-- Cumulative stage cost over the $n$-th batch of length $H$:
$F_n(z) = \sum_{r=0}^{H-1} f_{n H + r}(z)$. -/
def batchCost {N : ℕ} (H : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ r ∈ Finset.range H, f (n * H + r) z

/-- Definitional unfolding of `batchCost`. -/
lemma batchCost_def {N : ℕ} (H : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin N)) :
    batchCost H f n z = ∑ r ∈ Finset.range H, f (n * H + r) z :=
  rfl

@[simp, grind =]
lemma batchCost_zero {N : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin N)) :
    batchCost 0 f n z = 0 := by
  simp [batchCost_def]

/-- Summing `batchCost H f n z` over `n < N_H` recovers the total stage cost over `t < N_H * H`. -/
theorem sum_batchCost_eq_sum_range {N : ℕ} (H N_H : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    ∑ n ∈ Finset.range N_H, batchCost H f n z = ∑ t ∈ Finset.range (N_H * H), f t z := by
  induction N_H with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add, batchCost_def]

/-- If every stage cost $f_t$ is $L$-Lipschitz on `Z` with respect to the Euclidean 2-norm, then
`batchCost H f n` is $(H L)$-Lipschitz on `Z` with respect to the Euclidean 2-norm. -/
theorem abs_batchCost_sub_le_norm {N : ℕ} (H : ℕ) {L : ℝ}
    {Z : Set (EuclideanSpace ℝ (Fin N))} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Z, ∀ y ∈ Z, |f t x - f t y| ≤ L * ‖x - y‖) (n : ℕ)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Z) (hy : y ∈ Z) :
    |batchCost H f n x - batchCost H f n y| ≤ (H : ℝ) * L * ‖x - y‖ := by
  rw [batchCost_def, batchCost_def, ← Finset.sum_sub_distrib]
  calc
    |∑ r ∈ Finset.range H, (f (n * H + r) x - f (n * H + r) y)|
        ≤ ∑ r ∈ Finset.range H, |f (n * H + r) x - f (n * H + r) y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range H, L * ‖x - y‖ :=
          Finset.sum_le_sum fun r _ ↦ hf_lip (n * H + r) x hx y hy
    _ = (H : ℝ) * L * ‖x - y‖ := by simp [mul_assoc]

/-- Expected $\ell_1$ stability of batched $\varepsilon$-approximate FTPL iterates separated by
$h > 0$ batches of size $H > 0$: when `Z` is nonempty with coordinatewise $\ell_\infty$ radius
`barD` and each stage cost is $L$-Lipschitz in the Euclidean 2-norm on `Z` (`0 < L`),
$\mathbb{E}[\|z_{n+h}(\sigma) - z_n(\sigma)\|_1] \le
24 \eta h H L N^2 \bar D + 5 \varepsilon / (h H L)$. -/
theorem expected_batched_ftpl_stability_le {N : ℕ} {η L ε barD : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hε : 0 ≤ ε) (hbarD : 0 ≤ barD)
    {H n h : ℕ} (hH : 0 < H) (hh : 0 < h)
    {Z : Set (EuclideanSpace ℝ (Fin N))} (hZ : Z.Nonempty)
    (hZ_bound : ∀ x ∈ Z, ∀ i, |x i| ≤ barD)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Z, ∀ y ∈ Z, |f t x - f t y| ≤ L * ‖x - y‖)
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hz_meas_n : Measurable (z n)) (hz_meas_nh : Measurable (z (n + h)))
    (hz_mem_n : ∀ σ, z n σ ∈ Z) (hz_mem_nh : ∀ σ, z (n + h) σ ∈ Z)
    (hz_opt_n : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost H f m x) Z ε (z n σ))
    (hz_opt_nh : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range (n + h), batchCost H f m x)
        Z ε (z (n + h) σ)) :
    Integrable (fun σ ↦ l1Norm (z (n + h) σ - z n σ)) (expVecMeasure N η) ∧
      ∫ σ, l1Norm (z (n + h) σ - z n σ) ∂(expVecMeasure N η) ≤
        24 * η * (h : ℝ) * (H : ℝ) * L * (N : ℝ) ^ 2 * barD +
          5 * ε / ((h : ℝ) * (H : ℝ) * L) := by
  set M : ℝ := (h : ℝ) * (H : ℝ) * L
  have hM : 0 < M := by positivity
  have hD : 0 ≤ 2 * barD := by positivity
  have hDiam : ∀ x ∈ Z, ∀ y ∈ Z, ∀ i, |x i - y i| ≤ 2 * barD := fun x hx y hy i ↦ by
    calc
      |x i - y i| ≤ |x i| + |y i| := abs_sub _ _
      _ ≤ barD + barD := add_le_add (hZ_bound x hx i) (hZ_bound y hy i)
      _ = 2 * barD := by ring
  set S_base : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∑ m ∈ Finset.range n, batchCost H f m x
  set Δ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∑ k ∈ Finset.range h, batchCost H f (n + k) x
  have hΔ : ∀ x ∈ Z, ∀ y ∈ Z, |Δ x - Δ y| ≤ M * l1Norm (x - y) :=
      fun x hx y hy ↦ by
    dsimp [Δ, M]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.range h, (batchCost H f (n + k) x - batchCost H f (n + k) y)|
          ≤ ∑ k ∈ Finset.range h, |batchCost H f (n + k) x - batchCost H f (n + k) y| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range h, (H : ℝ) * L * ‖x - y‖ :=
            Finset.sum_le_sum fun k _ ↦ abs_batchCost_sub_le_norm H hf_lip (n + k) hx hy
      _ = (h : ℝ) * (H : ℝ) * L * ‖x - y‖ := by simp [mul_assoc]
      _ ≤ (h : ℝ) * (H : ℝ) * L * l1Norm (x - y) :=
            mul_le_mul_of_nonneg_left (norm_le_l1Norm _) (by positivity)
  have hz_opt_nh' : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + S_base x + Δ x) Z ε (z (n + h) σ) := fun σ hσ ↦ by
    have h_eq : (fun x ↦ inner ℝ σ x + S_base x + Δ x) =
        fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range (n + h), batchCost H f m x := by
      ext x
      dsimp [S_base, Δ]
      rw [Finset.sum_range_add, add_assoc]
    rw [h_eq]
    exact hz_opt_nh σ hσ
  obtain ⟨hint, hle⟩ := expected_l1Norm_sub_approxMin_le hη hM hε hD hZ hDiam hΔ hz_meas_n
    hz_meas_nh (fun σ ↦ ⟨hz_mem_n σ, hz_mem_nh σ⟩) hz_opt_n hz_opt_nh'
  refine ⟨hint, hle.trans_eq ?_⟩
  dsimp [M]
  ring

/-- Relaxed-constant batched $\ell_1$ FTPL stability corollary with coefficients $50$ and $6$:
$\mathbb{E}[\|z_{n+h}(\sigma) - z_n(\sigma)\|_1] \le
50 \eta h H L N^2 \bar D + 6 \varepsilon / (h H L)$. -/
theorem expected_batched_ftpl_stability_le_fifty {N : ℕ} {η L ε barD : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hε : 0 ≤ ε) (hbarD : 0 ≤ barD) {H n h : ℕ} (hH : 0 < H) (hh : 0 < h)
    {Z : Set (EuclideanSpace ℝ (Fin N))} (hZ : Z.Nonempty) (hZ_bound : ∀ x ∈ Z, ∀ i, |x i| ≤ barD)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Z, ∀ y ∈ Z, |f t x - f t y| ≤ L * ‖x - y‖)
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hz_meas_n : Measurable (z n)) (hz_meas_nh : Measurable (z (n + h)))
    (hz_mem_n : ∀ σ, z n σ ∈ Z) (hz_mem_nh : ∀ σ, z (n + h) σ ∈ Z)
    (hz_opt_n : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost H f m x) Z ε (z n σ))
    (hz_opt_nh : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range (n + h), batchCost H f m x)
        Z ε (z (n + h) σ)) :
    Integrable (fun σ ↦ l1Norm (z (n + h) σ - z n σ)) (expVecMeasure N η) ∧
      ∫ σ, l1Norm (z (n + h) σ - z n σ) ∂(expVecMeasure N η) ≤
        50 * η * (h : ℝ) * (H : ℝ) * L * (N : ℝ) ^ 2 * barD +
          6 * ε / ((h : ℝ) * (H : ℝ) * L) := by
  obtain ⟨hint, hle⟩ := expected_batched_ftpl_stability_le hη hL hε hbarD hH hh hZ hZ_bound
    hf_lip hz_meas_n hz_meas_nh hz_mem_n hz_mem_nh hz_opt_n hz_opt_nh
  refine ⟨hint, hle.trans ?_⟩
  have hnonneg : 0 ≤ η * (h : ℝ) * (H : ℝ) * L * (N : ℝ) ^ 2 * barD := by positivity
  have hdiv : 5 * ε / ((h : ℝ) * (H : ℝ) * L) ≤ 6 * ε / ((h : ℝ) * (H : ℝ) * L) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Euclidean 2-norm expected stability of batched $\varepsilon$-approximate FTPL iterates:
$\mathbb{E}[\|z_{n+h}(\sigma) - z_n(\sigma)\|_2] \le
24 \eta h H L N^2 \bar D + 5 \varepsilon / (h H L)$. -/
theorem expected_batched_ftpl_norm_stability_le {N : ℕ} {η L ε barD : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hε : 0 ≤ ε) (hbarD : 0 ≤ barD) {H n h : ℕ} (hH : 0 < H) (hh : 0 < h)
    {Z : Set (EuclideanSpace ℝ (Fin N))} (hZ : Z.Nonempty) (hZ_bound : ∀ x ∈ Z, ∀ i, |x i| ≤ barD)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Z, ∀ y ∈ Z, |f t x - f t y| ≤ L * ‖x - y‖)
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hz_meas_n : Measurable (z n)) (hz_meas_nh : Measurable (z (n + h)))
    (hz_mem_n : ∀ σ, z n σ ∈ Z) (hz_mem_nh : ∀ σ, z (n + h) σ ∈ Z)
    (hz_opt_n : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost H f m x) Z ε (z n σ))
    (hz_opt_nh : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range (n + h), batchCost H f m x)
        Z ε (z (n + h) σ)) :
    Integrable (fun σ ↦ ‖z (n + h) σ - z n σ‖) (expVecMeasure N η) ∧
      ∫ σ, ‖z (n + h) σ - z n σ‖ ∂(expVecMeasure N η) ≤
        24 * η * (h : ℝ) * (H : ℝ) * L * (N : ℝ) ^ 2 * barD +
          5 * ε / ((h : ℝ) * (H : ℝ) * L) := by
  obtain ⟨hl1_int, hl1_le⟩ := expected_batched_ftpl_stability_le hη hL hε hbarD hH hh hZ hZ_bound
    hf_lip hz_meas_n hz_meas_nh hz_mem_n hz_mem_nh hz_opt_n hz_opt_nh
  have hnorm_meas : Measurable fun σ ↦ ‖z (n + h) σ - z n σ‖ :=
    continuous_norm.measurable.comp (hz_meas_nh.sub hz_meas_n)
  have hnorm_int : Integrable (fun σ ↦ ‖z (n + h) σ - z n σ‖) (expVecMeasure N η) :=
    hl1_int.mono' hnorm_meas.aestronglyMeasurable (ae_of_all _ fun σ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_le_l1Norm _)
  exact ⟨hnorm_int,
    (integral_mono hnorm_int hl1_int fun _ ↦ norm_le_l1Norm _).trans hl1_le⟩

/-- Relaxed-constant Euclidean 2-norm expected stability corollary for batched FTPL iterates:
$\mathbb{E}[\|z_{n+h}(\sigma) - z_n(\sigma)\|_2] \le
50 \eta h H L N^2 \bar D + 6 \varepsilon / (h H L)$. -/
theorem expected_batched_ftpl_norm_stability_le_fifty {N : ℕ} {η L ε barD : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hε : 0 ≤ ε) (hbarD : 0 ≤ barD) {H n h : ℕ} (hH : 0 < H) (hh : 0 < h)
    {Z : Set (EuclideanSpace ℝ (Fin N))} (hZ : Z.Nonempty) (hZ_bound : ∀ x ∈ Z, ∀ i, |x i| ≤ barD)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Z, ∀ y ∈ Z, |f t x - f t y| ≤ L * ‖x - y‖)
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hz_meas_n : Measurable (z n)) (hz_meas_nh : Measurable (z (n + h)))
    (hz_mem_n : ∀ σ, z n σ ∈ Z) (hz_mem_nh : ∀ σ, z (n + h) σ ∈ Z)
    (hz_opt_n : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost H f m x) Z ε (z n σ))
    (hz_opt_nh : ∀ σ, (∀ i, 0 ≤ σ i) →
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range (n + h), batchCost H f m x)
        Z ε (z (n + h) σ)) :
    Integrable (fun σ ↦ ‖z (n + h) σ - z n σ‖) (expVecMeasure N η) ∧
      ∫ σ, ‖z (n + h) σ - z n σ‖ ∂(expVecMeasure N η) ≤
        50 * η * (h : ℝ) * (H : ℝ) * L * (N : ℝ) ^ 2 * barD +
          6 * ε / ((h : ℝ) * (H : ℝ) * L) := by
  obtain ⟨hnorm_int, hnorm_le⟩ := expected_batched_ftpl_norm_stability_le hη hL hε hbarD hH hh hZ
    hZ_bound hf_lip hz_meas_n hz_meas_nh hz_mem_n hz_mem_nh hz_opt_n hz_opt_nh
  refine ⟨hnorm_int, hnorm_le.trans ?_⟩
  have hnonneg : 0 ≤ η * (h : ℝ) * (H : ℝ) * L * (N : ℝ) ^ 2 * barD := by positivity
  have hdiv : 5 * ε / ((h : ℝ) * (H : ℝ) * L) ≤ 6 * ε / ((h : ℝ) * (H : ℝ) * L) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Expected static FTPL regret bound across `N_H` batches of length `H` (`T = N_H * H`) against
any benchmark `zStar ∈ Z`:
$\mathbb{E}[\sum_{n < N_H} (F_n(z_n(\sigma)) - F_n(z^\star))] \le
24 \eta H T L^2 N^2 \bar D + 2 \bar D N / \eta + \varepsilon (6 N_H + 1)$. -/
theorem expected_batched_ftpl_regret_le {N : ℕ} {η L ε barD : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hε : 0 ≤ ε) (hbarD : 0 ≤ barD) {H N_H T : ℕ} (hH : 0 < H)
    (hT : T = N_H * H) {Z : Set (EuclideanSpace ℝ (Fin N))} (hZ_bound : ∀ x ∈ Z, ∀ i, |x i| ≤ barD)
    {zStar : EuclideanSpace ℝ (Fin N)} (hzStar : zStar ∈ Z) {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Z, ∀ y ∈ Z, |f t x - f t y| ≤ L * ‖x - y‖)
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hz_meas : ∀ n ≤ N_H, Measurable (z n)) (hz_mem : ∀ n ≤ N_H, ∀ σ, z n σ ∈ Z)
    (hz_opt : ∀ σ, (∀ i, 0 ≤ σ i) → ∀ n ≤ N_H,
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost H f m x) Z ε (z n σ)) :
    Integrable (fun σ ↦ ∑ n ∈ Finset.range N_H, (batchCost H f n (z n σ) - batchCost H f n zStar))
      (expVecMeasure N η) ∧
      ∫ σ, (∑ n ∈ Finset.range N_H, (batchCost H f n (z n σ) - batchCost H f n zStar))
          ∂(expVecMeasure N η) ≤
        24 * η * (H : ℝ) * (T : ℝ) * L ^ 2 * (N : ℝ) ^ 2 * barD +
          2 * barD * (N : ℝ) / η + ε * (6 * (N_H : ℝ) + 1) := by
  have hbatch_lip : ∀ n < N_H, ∀ x ∈ Z, ∀ y ∈ Z,
      |batchCost H f n x - batchCost H f n y| ≤ ((H : ℝ) * L) * ‖x - y‖ :=
    fun n _ x hx y hy ↦ abs_batchCost_sub_le_norm H hf_lip n hx hy
  obtain ⟨_, hint_reg, hint_stab_term, _, hftpl⟩ :=
    expected_ftpl_regret_le N_H hη hZ_bound hbatch_lip hzStar hz_meas hz_mem hz_opt
  refine ⟨hint_reg, ?_⟩
  have hinner_le : ∫ σ, inner ℝ σ (zStar - z 0 σ) ∂(expVecMeasure N η) ≤
      2 * barD * (N : ℝ) / η :=
    integral_inner_sub_expVecMeasure_le_of_abs_le hη hzStar (hz_meas 0 (Nat.zero_le N_H))
      (hz_mem 0 (Nat.zero_le N_H)) hZ_bound
  have hHL_pos : 0 < (H : ℝ) * L := by positivity
  have hterm_le : ∀ n ∈ Finset.range N_H,
      ∫ σ, (batchCost H f n (z n σ) - batchCost H f n (z (n + 1) σ)) ∂(expVecMeasure N η) ≤
        24 * η * (H : ℝ) ^ 2 * L ^ 2 * (N : ℝ) ^ 2 * barD + 5 * ε := by
    intro n hn
    have hn_lt : n < N_H := Finset.mem_range.mp hn
    obtain ⟨hnorm_int, hnorm_le⟩ := expected_batched_ftpl_norm_stability_le hη hL hε hbarD hH
      Nat.one_pos ⟨zStar, hzStar⟩ hZ_bound hf_lip (hz_meas n hn_lt.le) (hz_meas (n + 1) hn_lt)
      (hz_mem n hn_lt.le) (hz_mem (n + 1) hn_lt) (fun σ hσ ↦ hz_opt σ hσ n hn_lt.le)
      (fun σ hσ ↦ hz_opt σ hσ (n + 1) hn_lt)
    have hpt : ∀ σ, batchCost H f n (z n σ) - batchCost H f n (z (n + 1) σ) ≤
        ((H : ℝ) * L) * ‖z (n + 1) σ - z n σ‖ := fun σ ↦ by
      calc
        batchCost H f n (z n σ) - batchCost H f n (z (n + 1) σ)
            ≤ |batchCost H f n (z n σ) - batchCost H f n (z (n + 1) σ)| := le_abs_self _
        _ ≤ ((H : ℝ) * L) * ‖z n σ - z (n + 1) σ‖ :=
              abs_batchCost_sub_le_norm H hf_lip n (hz_mem n hn_lt.le σ) (hz_mem (n + 1) hn_lt σ)
        _ = ((H : ℝ) * L) * ‖z (n + 1) σ - z n σ‖ := by rw [norm_sub_rev]
    calc
      ∫ σ, (batchCost H f n (z n σ) - batchCost H f n (z (n + 1) σ)) ∂(expVecMeasure N η)
          ≤ ∫ σ, ((H : ℝ) * L) * ‖z (n + 1) σ - z n σ‖ ∂(expVecMeasure N η) :=
            integral_mono (hint_stab_term n hn_lt) (hnorm_int.const_mul _) hpt
      _ = ((H : ℝ) * L) * ∫ σ, ‖z (n + 1) σ - z n σ‖ ∂(expVecMeasure N η) :=
            integral_const_mul _ _
      _ ≤ ((H : ℝ) * L) *
            (24 * η * ((1 : ℕ) : ℝ) * (H : ℝ) * L * (N : ℝ) ^ 2 * barD +
              5 * ε / (((1 : ℕ) : ℝ) * (H : ℝ) * L)) :=
            mul_le_mul_of_nonneg_left hnorm_le hHL_pos.le
      _ = 24 * η * (H : ℝ) ^ 2 * L ^ 2 * (N : ℝ) ^ 2 * barD + 5 * ε := by
            simp only [Nat.cast_one, one_mul]; field_simp [hHL_pos.ne']
  have hsum_le : ∑ n ∈ Finset.range N_H,
      (∫ σ, (batchCost H f n (z n σ) - batchCost H f n (z (n + 1) σ)) ∂(expVecMeasure N η)) ≤
        24 * η * (H : ℝ) * (T : ℝ) * L ^ 2 * (N : ℝ) ^ 2 * barD + 5 * (N_H : ℝ) * ε := by
    calc
      ∑ n ∈ Finset.range N_H,
          (∫ σ, (batchCost H f n (z n σ) - batchCost H f n (z (n + 1) σ)) ∂(expVecMeasure N η))
          ≤ ∑ _n ∈ Finset.range N_H,
              (24 * η * (H : ℝ) ^ 2 * L ^ 2 * (N : ℝ) ^ 2 * barD + 5 * ε) :=
            Finset.sum_le_sum hterm_le
      _ = (N_H : ℝ) * (24 * η * (H : ℝ) ^ 2 * L ^ 2 * (N : ℝ) ^ 2 * barD + 5 * ε) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 24 * η * (H : ℝ) * (T : ℝ) * L ^ 2 * (N : ℝ) ^ 2 * barD + 5 * (N_H : ℝ) * ε := by
            subst hT; push_cast; ring
  linarith

/-- Relaxed-constant expected static FTPL batch-regret corollary with coefficients $50$, $2$, and
$7 N_H + 1$:
$\mathbb{E}[\sum_{n < N_H} (F_n(z_n(\sigma)) - F_n(z^\star))] \le
50 \eta H T L^2 N^2 \bar D + 2 \bar D N / \eta + \varepsilon (7 N_H + 1)$. -/
theorem expected_batched_ftpl_regret_le_fifty {N : ℕ} {η L ε barD : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hε : 0 ≤ ε) (hbarD : 0 ≤ barD) {H N_H T : ℕ} (hH : 0 < H)
    (hT : T = N_H * H) {Z : Set (EuclideanSpace ℝ (Fin N))} (hZ_bound : ∀ x ∈ Z, ∀ i, |x i| ≤ barD)
    {zStar : EuclideanSpace ℝ (Fin N)} (hzStar : zStar ∈ Z) {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Z, ∀ y ∈ Z, |f t x - f t y| ≤ L * ‖x - y‖)
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hz_meas : ∀ n ≤ N_H, Measurable (z n)) (hz_mem : ∀ n ≤ N_H, ∀ σ, z n σ ∈ Z)
    (hz_opt : ∀ σ, (∀ i, 0 ≤ σ i) → ∀ n ≤ N_H,
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost H f m x) Z ε (z n σ)) :
    Integrable (fun σ ↦ ∑ n ∈ Finset.range N_H, (batchCost H f n (z n σ) - batchCost H f n zStar))
      (expVecMeasure N η) ∧
      ∫ σ, (∑ n ∈ Finset.range N_H, (batchCost H f n (z n σ) - batchCost H f n zStar))
          ∂(expVecMeasure N η) ≤
        50 * η * (H : ℝ) * (T : ℝ) * L ^ 2 * (N : ℝ) ^ 2 * barD +
          2 * barD * (N : ℝ) / η + ε * (7 * (N_H : ℝ) + 1) := by
  obtain ⟨hint, hle⟩ := expected_batched_ftpl_regret_le hη hL hε hbarD hH hT hZ_bound hzStar
    hf_lip hz_meas hz_mem hz_opt
  refine ⟨hint, hle.trans ?_⟩
  have hnonneg : 0 ≤ η * (H : ℝ) * (T : ℝ) * L ^ 2 * (N : ℝ) ^ 2 * barD := by positivity
  have h2 : ε * (6 * (N_H : ℝ) + 1) ≤ ε * (7 * (N_H : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) N_H]) hε
  linarith

end BatchedFTPL

end Papers.arxiv_2604_17686

end
