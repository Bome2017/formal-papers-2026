module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxiao Chen, Jiashuo Jiang, Stefanus Jasin,
   "Decentralized Multi-product Pricing: Diagonal Dominance, Nash Equilibrium, and Price of
   Anarchy", arXiv:2601.18117 (v2), https://arxiv.org/abs/2601.18117. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18117.NonlinearEquilibrium

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Best-Response Contraction and Equilibrium Uniqueness for Nonlinear Demand

Formalizes Section 6.3 (`prop:nl-uniqueness`) and Appendix F.4 (`lines 3775–3869`) of
`paper.tex` (`arXiv:2601.18117v2`, Chen–Jiang–Jasin):
- `ℓ_∞` Lipschitz contraction of the simultaneous best-response operator `nlBestResponse` under
  `eq:nl-own-revenue-concavity` and `eq:nl-marginal-dominance` (`nlBestResponse_lipschitz`);
- Existence, uniqueness, and geometric convergence of best-response iterates from every initial
  price vector in `priceBox pBar` (`existsUnique_isNLPricingNashEquilibrium_of_marginalDom`,
  `prop_nl_uniqueness`).

## Formalization Notes

None.
-/

public section

open scoped MatrixOrder Topology

namespace Papers.arxiv_2601_18117

section Helpers

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

private lemma hasDerivAt_line {ι : Type*} [Finite ι] (x Δ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • Δ) Δ t := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa using ((hasDerivAt_id t).smul_const Δ).const_add x

private lemma convex_line_mem_priceBox {ι : Type*} {pBar : ι → ℝ} {x p : ι → ℝ}
    (hx : x ∈ priceBox pBar) (hp : p ∈ priceBox pBar) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • (p - x) ∈ priceBox pBar := by
  rw [show x + t • (p - x) = (1 - t) • x + t • p by module]
  exact convex_priceBox pBar hx hp (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end Helpers

/-! ### Uniqueness and Best-Response Contraction (`prop:nl-uniqueness`) -/

section UniquenessAndContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma update_mem_box {pBar p : ι → ℝ} (hp : p ∈ priceBox pBar) {i : ι} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (pBar i)) : Function.update p i q ∈ priceBox pBar :=
  mem_priceBox_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa only [Function.update_self, Set.mem_Icc] using hq
    · simpa only [Function.update_of_ne hj] using mem_priceBox_iff.mp hp j

private lemma hasDerivAt_bestResponse_slice {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U) {p : ι → ℝ} (hp : p ∈ priceBox pBar) (i : ι) :
    let u := nlBestResponse pBar F p i
    u ∈ Set.Icc (0 : ℝ) (pBar i) ∧
      IsMaxOn (fun r ↦ nlPricingPayoff F i (Function.update p i r)) (Set.Icc 0 (pBar i)) u ∧
      HasDerivAt (fun r ↦ nlPricingPayoff F i (Function.update p i r))
        (nlMarginalRevenue F (Function.update p i u) i) u := by
  have hpBar : ∀ j, 0 ≤ pBar j := fun j ↦ (mem_priceBox_iff.mp hp j).1.trans
    (mem_priceBox_iff.mp hp j).2
  have hFc : ∀ j, ContinuousOn (F j) U := fun j ↦ (hF_smooth j).continuousOn
  have hum := nlBestResponse_mem_Icc hpBar hPU hFc hp i
  exact ⟨hum, nlBestResponse_isMaxOn hpBar hPU hFc hp i, hasDerivAt_nlPricingPayoff_update
    (((hF_smooth i).contDiffAt (hU.mem_nhds (hPU (update_mem_box hp hum)))).differentiableAt
      two_ne_zero)⟩

private lemma marginalRevenue_nonneg_of_bestResponse_pos {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U) {p : ι → ℝ} (hp : p ∈ priceBox pBar) {i : ι}
    (hu_pos : 0 < nlBestResponse pBar F p i) :
    0 ≤ nlMarginalRevenue F (Function.update p i (nlBestResponse pBar F p i)) i := by
  obtain ⟨hu_mem, hu_max, hd⟩ := hasDerivAt_bestResponse_slice hU hPU hF_smooth hp i
  refine ge_of_tendsto
    (hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ h ↦ (Set.mem_Iio.mp h).ne)) ?_
  filter_upwards [Ioo_mem_nhdsLT hu_pos] with r hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos
    (sub_nonpos.mpr (hu_max ⟨hr.1.le, hr.2.le.trans hu_mem.2⟩)) (sub_neg.mpr hr.2).le

private lemma marginalRevenue_nonpos_of_bestResponse_lt {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U) {p : ι → ℝ} (hp : p ∈ priceBox pBar) {i : ι}
    (hv_lt : nlBestResponse pBar F p i < pBar i) :
    nlMarginalRevenue F (Function.update p i (nlBestResponse pBar F p i)) i ≤ 0 := by
  obtain ⟨hv_mem, hv_max, hd⟩ := hasDerivAt_bestResponse_slice hU hPU hF_smooth hp i
  refine le_of_tendsto
    (hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ h ↦ (Set.mem_Ioi.mp h).ne')) ?_
  filter_upwards [Ioo_mem_nhdsGT hv_lt] with r hr
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hv_max ⟨hv_mem.1.trans hr.1.le, hr.2.le⟩)) (sub_pos.mpr hr.1).le

private lemma hasDerivAt_nlMarginalRevenue_line {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U) {i : ι} {p₀ Δ : ι → ℝ} {t : ℝ}
    (ht : p₀ + t • Δ ∈ U) :
    HasDerivAt (fun s : ℝ ↦ nlMarginalRevenue F (p₀ + s • Δ) i)
      ((2 * nlJacobian F (p₀ + t • Δ) i i +
        (p₀ + t • Δ) i * fderiv ℝ (fun q ↦ nlJacobian F q i i) (p₀ + t • Δ) (Pi.single i 1)) *
        Δ i +
        ∑ j ∈ Finset.univ.erase i,
          (nlJacobian F (p₀ + t • Δ) i j +
            (p₀ + t • Δ) i *
              fderiv ℝ (fun q ↦ nlJacobian F q i j) (p₀ + t • Δ) (Pi.single i 1)) * Δ j) t := by
  set y := p₀ + t • Δ
  have hct : ContDiffAt ℝ 2 (F i) y := (hF_smooth i).contDiffAt (hU.mem_nhds ht)
  have hf2 : DifferentiableAt ℝ (fderiv ℝ (F i)) y :=
    (hct.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hd_F : HasDerivAt (fun s : ℝ ↦ F i (p₀ + s • Δ)) (∑ j, nlJacobian F y i j * Δ j) t := by
    simpa only [Function.comp_def, fderiv_eq_sum_nlJacobian] using
      (hct.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line p₀ Δ t)
  have hd_yi : HasDerivAt (fun s : ℝ ↦ (p₀ + s • Δ) i) (Δ i) t := by
    simpa using ((hasDerivAt_id t).mul_const (Δ i)).const_add (p₀ i)
  have hj_deriv : ∀ j : ι, fderiv ℝ (fun q ↦ nlJacobian F q i j) y (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ (F i)) y (Pi.single i 1) (Pi.single j 1) := fun j ↦ by
    simp_rw [nlJacobian_apply]
    have ha := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp y hf2.hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ (F i)) y
      (Pi.single i 1) = _
    rw [ha.fderiv]; rfl
  have hsymm_sum : fderiv ℝ (fderiv ℝ (F i)) y Δ (Pi.single i 1) =
      ∑ j, Δ j * fderiv ℝ (fun q ↦ nlJacobian F q i j) y (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_single Δ]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_apply, smul_eq_mul, hj_deriv,
        hct.isSymmSndFDerivAt (by simp) (Pi.single j 1) (Pi.single i 1)]
  have hd_jac : HasDerivAt (fun s : ℝ ↦ nlJacobian F (p₀ + s • Δ) i i)
      (∑ j, Δ j * fderiv ℝ (fun q ↦ nlJacobian F q i j) y (Pi.single i 1)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, nlJacobian_apply, hsymm_sum] using
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).hasFDerivAt.comp y
        hf2.hasFDerivAt).comp_hasDerivAt t (hasDerivAt_line p₀ Δ t)
  simp_rw [nlMarginalRevenue_def]; refine (hd_F.fun_add (hd_yi.fun_mul hd_jac)).congr_deriv ?_
  rw [show p₀ + t • Δ = y from rfl, Finset.mul_sum, add_comm (Δ i * nlJacobian F y i i),
    ← add_assoc, ← Finset.sum_add_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_right_comm]
  rw [show nlJacobian F y i i * Δ i + y i * (Δ i * fderiv ℝ (fun q ↦ nlJacobian F q i i) y
      (Pi.single i 1)) + Δ i * nlJacobian F y i i =
      (2 * nlJacobian F y i i + y i * fderiv ℝ (fun q ↦ nlJacobian F q i i) y (Pi.single i 1)) *
        Δ i from by ring]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma nlBestResponse_coord_sub_le {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hPU : priceBox pBar ⊆ U) (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hOwnRev : ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0)
    {κ : ℝ}
    (hMargDom : ∀ p ∈ priceBox pBar, ∀ i,
      ∑ j ∈ Finset.univ.erase i,
        |nlJacobian F p i j + p i * fderiv ℝ (fun q ↦ nlJacobian F q i j) p (Pi.single i 1)| ≤
      κ * (-2 * nlJacobian F p i i - p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1)))
    {p q : ι → ℝ} (hp : p ∈ priceBox pBar) (hq : q ∈ priceBox pBar) {i : ι}
    (hvu : nlBestResponse pBar F q i < nlBestResponse pBar F p i) :
    nlBestResponse pBar F p i - nlBestResponse pBar F q i ≤ κ * ‖p - q‖ := by
  set u := nlBestResponse pBar F p i; set v := nlBestResponse pBar F q i
  have hu_mem := (hasDerivAt_bestResponse_slice hU hPU hF_smooth hp i).1
  have hv_mem := (hasDerivAt_bestResponse_slice hU hPU hF_smooth hq i).1
  have hg_diff : 0 ≤ nlMarginalRevenue F (Function.update p i u) i -
      nlMarginalRevenue F (Function.update q i v) i :=
    sub_nonneg.mpr ((marginalRevenue_nonpos_of_bestResponse_lt hU hPU hF_smooth hq
      (hvu.trans_le hu_mem.2)).trans
      (marginalRevenue_nonneg_of_bestResponse_pos hU hPU hF_smooth hp
        (hv_mem.1.trans_lt hvu)))
  set p₀ := Function.update q i v; set p₁ := Function.update p i u; set Δ := p₁ - p₀
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, p₀ + t • Δ ∈ priceBox pBar := fun t ht ↦
    convex_line_mem_priceBox (update_mem_box hq hv_mem) (update_mem_box hp hu_mem) ht
  let φ : ℝ → ℝ := fun t ↦ nlMarginalRevenue F (p₀ + t • Δ) i
  let φ' : ℝ → ℝ := fun t ↦
    (2 * nlJacobian F (p₀ + t • Δ) i i + (p₀ + t • Δ) i *
      fderiv ℝ (fun r ↦ nlJacobian F r i i) (p₀ + t • Δ) (Pi.single i 1)) * Δ i +
    ∑ j ∈ Finset.univ.erase i, (nlJacobian F (p₀ + t • Δ) i j + (p₀ + t • Δ) i *
      fderiv ℝ (fun r ↦ nlJacobian F r i j) (p₀ + t • Δ) (Pi.single i 1)) * Δ j
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t :=
    fun t ht ↦ hasDerivAt_nlMarginalRevenue_line hU hF_smooth (hPU (hseg t ht))
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hφ_deriv t (Set.Ioo_subset_Icc_self ht)
  rw [sub_zero, div_one, show φ 1 = nlMarginalRevenue F (Function.update p i u) i by
    simp only [φ, one_smul, Δ, add_sub_cancel]; rfl,
    show φ 0 = nlMarginalRevenue F (Function.update q i v) i by
    simp only [φ, zero_smul, add_zero]; rfl] at hc_eq
  have hc_box := hseg c (Set.Ioo_subset_Icc_self hc_mem)
  set y := p₀ + c • Δ
  set a : ℝ := -2 * nlJacobian F y i i -
    y i * fderiv ℝ (fun r ↦ nlJacobian F r i i) y (Pi.single i 1)
  have ha_pos : 0 < a := by have := hOwnRev y hc_box i; dsimp only [a]; linarith
  have hΔi : Δ i = u - v := by simp only [Δ, p₁, p₀, Pi.sub_apply, Function.update_self]
  have hsum_le : ∑ j ∈ Finset.univ.erase i, (nlJacobian F y i j +
      y i * fderiv ℝ (fun r ↦ nlJacobian F r i j) y (Pi.single i 1)) * Δ j ≤ κ * a * ‖p - q‖ := by
    have hterm : ∀ j ∈ Finset.univ.erase i, (nlJacobian F y i j +
        y i * fderiv ℝ (fun r ↦ nlJacobian F r i j) y (Pi.single i 1)) * Δ j ≤
        |nlJacobian F y i j + y i * fderiv ℝ (fun r ↦ nlJacobian F r i j) y (Pi.single i 1)| *
          ‖p - q‖ := fun j hj ↦ (le_abs_self _).trans <| by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa only [Δ, p₁, p₀, Pi.sub_apply, Function.update_of_ne (Finset.ne_of_mem_erase hj),
        Real.norm_eq_abs] using norm_le_pi_norm (p - q) j
    exact (Finset.sum_le_sum hterm).trans (by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hMargDom y hc_box i) (norm_nonneg _))
  have hφc_le : φ' c ≤ a * (κ * ‖p - q‖ - (u - v)) := by
    have h1 : (2 * nlJacobian F y i i + y i * fderiv ℝ (fun r ↦ nlJacobian F r i i) y
        (Pi.single i 1)) * Δ i = -a * (u - v) := by rw [hΔi]; dsimp only [a]; ring
    dsimp only [φ']; change (2 * nlJacobian F y i i + y i * fderiv ℝ (fun r ↦ nlJacobian F r i i)
      y (Pi.single i 1)) * Δ i + _ ≤ _; rw [h1]; linarith
  have hsub_nn : 0 ≤ κ * ‖p - q‖ - (u - v) :=
    (mul_nonneg_iff_of_pos_left ha_pos).mp ((hg_diff.trans_eq hc_eq.symm).trans hφc_le)
  linarith

/-- **Best-response `ℓ_∞` contraction** (`prop:nl-uniqueness`): under `eq:nl-own-revenue-concavity`
and `eq:nl-marginal-dominance`, `‖T(p) - T(q)‖_∞ ≤ κ ‖p - q‖_∞` on `priceBox pBar` (both for
`N ≤ 1` and `N ≥ 2`). -/
theorem nlBestResponse_lipschitz {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hPU : priceBox pBar ⊆ U) (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hOwnRev : ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0)
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hMargDom : ∀ p ∈ priceBox pBar, ∀ i,
      ∑ j ∈ Finset.univ.erase i,
        |nlJacobian F p i j + p i * fderiv ℝ (fun q ↦ nlJacobian F q i j) p (Pi.single i 1)| ≤
      κ * (-2 * nlJacobian F p i i - p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1)))
    {p q : ι → ℝ} (hp : p ∈ priceBox pBar) (hq : q ∈ priceBox pBar) :
    ‖nlBestResponse pBar F p - nlBestResponse pBar F q‖ ≤ κ * ‖p - q‖ := by
  rcases subsingleton_or_nontrivial ι with _ | _
  · have heq : nlBestResponse pBar F p = nlBestResponse pBar F q := funext fun i ↦
      nlBestResponse_congr_of_eq_ne pBar F fun j hji ↦ absurd (Subsingleton.elim j i) hji
    rw [heq, sub_self, norm_zero]; exact mul_nonneg hκ0 (norm_nonneg _)
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hκ0 (norm_nonneg _))]; intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases lt_trichotomy (nlBestResponse pBar F q i) (nlBestResponse pBar F p i) with
        hvu | heq | huv
    · rw [abs_of_pos (sub_pos.mpr hvu)]
      exact nlBestResponse_coord_sub_le hU hPU hF_smooth hOwnRev hMargDom hp hq hvu
    · rw [heq, sub_self, abs_zero]; exact mul_nonneg hκ0 (norm_nonneg _)
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr huv), norm_sub_rev]
      exact nlBestResponse_coord_sub_le hU hPU hF_smooth hOwnRev hMargDom hq hp huv

/-- **Existence, uniqueness, and geometric convergence of best-response iterates**
(`prop:nl-uniqueness`) under `eq:nl-own-revenue-concavity` and `eq:nl-marginal-dominance`. -/
theorem existsUnique_isNLPricingNashEquilibrium_of_marginalDom {pBar : ι → ℝ}
    (hpBar : ∀ i, 0 ≤ pBar i) {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hPU : priceBox pBar ⊆ U) (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hOwnRev : ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hMargDom : ∀ p ∈ priceBox pBar, ∀ i,
      ∑ j ∈ Finset.univ.erase i,
        |nlJacobian F p i j + p i * fderiv ℝ (fun q ↦ nlJacobian F q i j) p (Pi.single i 1)| ≤
      κ * (-2 * nlJacobian F p i i -
        p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1))) :
    (∃! x : ι → ℝ, IsNLPricingNashEquilibrium pBar F x) ∧
      ∀ x : ι → ℝ, IsNLPricingNashEquilibrium pBar F x →
        ∀ p₀ ∈ priceBox pBar,
          Filter.Tendsto (fun t : ℕ ↦ (nlBestResponse pBar F)^[t] p₀) Filter.atTop (𝓝 x) ∧
          ∀ t : ℕ, ‖(nlBestResponse pBar F)^[t] p₀ - x‖ ≤ κ ^ t * ‖p₀ - x‖ := by
  let P := {p : ι → ℝ // p ∈ priceBox pBar}
  let _ : Nonempty P := ⟨⟨0, zero_mem_priceBox hpBar⟩⟩
  let _ : CompleteSpace P := (isCompact_priceBox pBar).isClosed.completeSpace_coe
  have hFc : ∀ i, ContinuousOn (F i) U := fun i ↦ (hF_smooth i).continuousOn
  let T : P → P :=
    fun p ↦ ⟨nlBestResponse pBar F p.1, nlBestResponse_mem_priceBox hpBar hPU hFc p.2⟩
  have hT_lip : LipschitzWith ⟨κ, hκ0⟩ T := LipschitzWith.of_dist_le_mul fun p q ↦ by
    dsimp only [T, NNReal.coe_mk]
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact nlBestResponse_lipschitz hU hPU hF_smooth hOwnRev hκ0 hMargDom p.2 q.2
  have hT : ContractingWith ⟨κ, hκ0⟩ T := ⟨by exact_mod_cast hκ1, hT_lip⟩
  set xSub := hT.fixedPoint T
  have hx_fix : nlBestResponse pBar F xSub.1 = xSub.1 :=
    congrArg Subtype.val hT.fixedPoint_isFixedPt
  have hx_eq : IsNLPricingNashEquilibrium pBar F xSub.1 :=
    (isNLPricingNashEquilibrium_iff_nlBestResponse hU hPU hF_smooth hOwnRev).mpr ⟨xSub.2, hx_fix⟩
  have hx_uniq : ∀ y : ι → ℝ, IsNLPricingNashEquilibrium pBar F y → y = xSub.1 := fun y hy ↦ by
    obtain ⟨hy_box, hy_fix⟩ :=
      (isNLPricingNashEquilibrium_iff_nlBestResponse hU hPU hF_smooth hOwnRev).mp hy
    exact congrArg Subtype.val (hT.fixedPoint_unique (Subtype.ext hy_fix : T ⟨y, hy_box⟩ =
      ⟨y, hy_box⟩))
  have h_iter : ∀ p₀ (hp₀ : p₀ ∈ priceBox pBar) (t : ℕ),
      (T^[t] ⟨p₀, hp₀⟩).1 = (nlBestResponse pBar F)^[t] p₀ := fun p₀ hp₀ t ↦ by
    induction t generalizing p₀ with
    | zero => rfl
    | succ t ih => simp only [Function.iterate_succ, Function.comp_apply]; exact ih _ _
  refine ⟨⟨xSub.1, hx_eq, hx_uniq⟩, fun x hx p₀ hp₀ ↦ ?_⟩
  obtain rfl : x = xSub.1 := hx_uniq x hx
  refine ⟨?_, fun t ↦ ?_⟩
  · have htend := continuous_subtype_val.continuousAt.tendsto.comp
      (hT.tendsto_iterate_fixedPoint ⟨p₀, hp₀⟩)
    simpa only [Function.comp_def, h_iter p₀ hp₀] using htend
  · induction t with
    | zero => simp
    | succ t ih =>
      have ht_mem : (nlBestResponse pBar F)^[t] p₀ ∈ priceBox pBar := by
        rw [← h_iter p₀ hp₀ t]; exact (T^[t] ⟨p₀, hp₀⟩).2
      rw [Function.iterate_succ', Function.comp_apply, pow_succ']
      calc ‖nlBestResponse pBar F ((nlBestResponse pBar F)^[t] p₀) - xSub.1‖
          = ‖nlBestResponse pBar F ((nlBestResponse pBar F)^[t] p₀) -
              nlBestResponse pBar F xSub.1‖ := by rw [hx_fix]
        _ ≤ κ * ‖(nlBestResponse pBar F)^[t] p₀ - xSub.1‖ :=
            nlBestResponse_lipschitz hU hPU hF_smooth hOwnRev hκ0 hMargDom ht_mem xSub.2
        _ ≤ κ * (κ ^ t * ‖p₀ - xSub.1‖) := mul_le_mul_of_nonneg_left ih hκ0
        _ = κ * κ ^ t * ‖p₀ - xSub.1‖ := by ring

/-- **Proposition (`prop:nl-uniqueness`) under joint demand concavity**: uniqueness of the
pure-strategy Nash equilibrium and geometric convergence of simultaneous best-response iterates
from every initial vector in `priceBox pBar`. -/
theorem prop_nl_uniqueness {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) p ≤ 0)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hMargDom : ∀ p ∈ priceBox pBar, ∀ i,
      ∑ j ∈ Finset.univ.erase i,
        |nlJacobian F p i j + p i * fderiv ℝ (fun q ↦ nlJacobian F q i j) p (Pi.single i 1)| ≤
      κ * (-2 * nlJacobian F p i i -
        p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1))) :
    (∃! x : ι → ℝ, IsNLPricingNashEquilibrium pBar F x) ∧
      ∀ x : ι → ℝ, IsNLPricingNashEquilibrium pBar F x →
        ∀ p₀ ∈ priceBox pBar,
          Filter.Tendsto (fun t : ℕ ↦ (nlBestResponse pBar F)^[t] p₀) Filter.atTop (𝓝 x) ∧
          ∀ t : ℕ, ‖(nlBestResponse pBar F)^[t] p₀ - x‖ ≤ κ ^ t * ‖p₀ - x‖ :=
  existsUnique_isNLPricingNashEquilibrium_of_marginalDom hpBar hU hPU hF_smooth
    (ownRevenueConcavity_of_nlConcavity hB_neg hHess) hκ0 hκ1 hMargDom

end UniquenessAndContraction

end Papers.arxiv_2601_18117
