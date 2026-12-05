module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05366.ThreeStreamUrn

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Almost-Sure Strict Positivity of $M_\infty$ on $(-\infty, 1)$ for Uniform Recursive Trees

Using the three-stream Pólya-urn decomposition from `ThreeStreamUrn.lean`, this module proves under
standard Lean axioms that for every `IsDepthWeightedTreeProcess unitWeight P T`, the limiting
profile martingale `profileMartingaleLimit unitWeight 1 T ω (x : ℂ)` is simultaneously nonzero for
all real $x < 1$ almost surely ($\mathcal{Z} = \emptyset$ a.s.):

1. Law invariance of the zero-free event on every compact interval $[a, b] \subset (-\infty, 1)$
   across any two realizations of `IsDepthWeightedTreeProcess unitWeight`;
2. $L^1$ martingale convergence (`proposition_cv_unif_martingale`) ensuring
   $\mathbb{P}(M_\infty(x) = 0) < 1$, combined with $p(x) \le p(x)^2$ from
   `ae_exists_frequently_threeStream_profileLaplace` to obtain $\mathbb{P}(M_\infty(x) = 0) = 0$
   for each fixed $x < 1$;
3. Countability of real zeros (`ae_countable_isolated_zeros_limit`) and Tonelli's theorem on the
   independent subtree pair to rule out simultaneous zeros across all $x < 1$ almost surely.

This also supplies the full-measure non-vacuity witness for the conditioning event in Item 3 of
`README.md#formalization-notes` (`ErrataCounterexamples.lean`).

## Main declarations

* `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_forall_lt_one_unit_ne_zero`:
  almost surely, `∀ x < 1, profileMartingaleLimit unitWeight 1 T ω (x : ℂ) ≠ 0`.
* `Papers.arxiv_2607_05366.ae_forall_lt_one_canonical_unit_ne_zero`: specialization to
  `canonicalTree unitWeight` under `canonicalTreeMeasure`.
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

section UnitZeroFreeProof

private noncomputable def unitDetNormProd (n : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.Ico (baseStep 1) n, (1 + Complex.exp z / ((k : ℂ) + 1))

private lemma normProd_unitWeight_eq {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k)
    (n : ℕ) (ω : Ω) (z : ℂ) :
    normProd unitWeight 1 T n ω z = unitDetNormProd n z := by
  rw [normProd_def, unitDetNormProd]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [totalWeight_unitWeight (T k ω)]
  push_cast; rfl

private noncomputable def unitGridPt (a b : ℝ) (r : ℕ) (j : Fin (2 ^ r + 1)) : ℝ :=
  a + ((j : ℝ) / ((2 : ℝ) ^ r)) * (b - a)

private lemma unitGridPt_mem_Icc {a b : ℝ} (hab : a ≤ b) (r : ℕ) (j : Fin (2 ^ r + 1)) :
    unitGridPt a b r j ∈ Set.Icc a b := by
  dsimp only [unitGridPt]
  have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ r := by
    have : j.val ≤ 2 ^ r := Nat.lt_succ_iff.mp j.isLt
    exact_mod_cast this
  have hdiv0 : 0 ≤ (j : ℝ) / ((2 : ℝ) ^ r) := by positivity
  have hdiv1 : (j : ℝ) / ((2 : ℝ) ^ r) ≤ 1 := (div_le_one (by positivity)).mpr hj_le
  exact ⟨by nlinarith, by nlinarith⟩

private lemma exists_unitGridPt_abs_sub_le {a b x : ℝ} (hx : x ∈ Set.Icc a b) (r : ℕ) :
    ∃ j : Fin (2 ^ r + 1), |x - unitGridPt a b r j| ≤ (b - a) / ((2 : ℝ) ^ r) := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hlt
  · refine ⟨0, ?_⟩
    have hxe : x = a := le_antisymm hx.2 hx.1
    subst hxe
    simp [unitGridPt]
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    let t_scaled : ℝ := ((x - a) / (b - a)) * ((2 : ℝ) ^ r)
    have ht_nn : 0 ≤ t_scaled :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hba_pos.le) hpow_pos.le
    have ht_ub : t_scaled ≤ (2 ^ r : ℕ) := by
      dsimp only [t_scaled]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_left hpow_pos.le ((div_le_one hba_pos).mpr (by linarith [hx.2]))
    let j_nat : ℕ := ⌊t_scaled⌋₊
    have hj_le : j_nat ≤ 2 ^ r := Nat.floor_le_of_le ht_ub
    let j : Fin (2 ^ r + 1) := ⟨j_nat, Nat.lt_succ_of_le hj_le⟩
    refine ⟨j, ?_⟩
    have hfl1 : (j_nat : ℝ) ≤ t_scaled := Nat.floor_le ht_nn
    have hfl2 : t_scaled < (j_nat : ℝ) + 1 := Nat.lt_floor_add_one t_scaled
    have hrew : x - unitGridPt a b r j =
        (t_scaled - (j_nat : ℝ)) * ((b - a) / ((2 : ℝ) ^ r)) := by
      dsimp only [unitGridPt, j, t_scaled]
      field_simp [hba_pos.ne', hpow_pos.ne']
      ring
    rw [hrew, abs_mul, abs_of_pos (div_pos hba_pos hpow_pos)]
    exact mul_le_of_le_one_left (div_pos hba_pos hpow_pos).le
      (abs_le.mpr ⟨by linarith, by linarith⟩)

private noncomputable def evalUnitMartNorm (x : ℝ) (target : ℕ) :
    {m : ℕ} → RecursiveTree m → ℝ
  | 0, t => ‖t.profileLaplace unitWeight (x : ℂ) / unitDetNormProd 0 (x : ℂ)‖
  | m + 1, t =>
    if m + 1 ≤ target then
      ‖t.profileLaplace unitWeight (x : ℂ) / unitDetNormProd (m + 1) (x : ℂ)‖
    else
      evalUnitMartNorm x target t.init

private lemma evalUnitMartNorm_eq {Ω : Type*} {T : (k : ℕ) → Ω → RecursiveTree k}
    (hinit : ∀ k ω, (T (k + 1) ω).init = T k ω) (x : ℝ) {n M : ℕ} (hnM : n ≤ M) (ω : Ω) :
    evalUnitMartNorm x n (T M ω) = ‖profileMartingale unitWeight 1 T n ω (x : ℂ)‖ := by
  induction M with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnM
    rw [profileMartingale_def, normProd_unitWeight_eq]
    rfl
  | succ m ih =>
    by_cases hle : m + 1 ≤ n
    · obtain rfl : n = m + 1 := le_antisymm hnM hle
      simp only [evalUnitMartNorm, hle, ↓reduceIte]
      rw [profileMartingale_def, normProd_unitWeight_eq]
    · have hnm : n ≤ m := by omega
      simp only [evalUnitMartNorm, hle, ↓reduceIte, hinit m ω, ih hnm]

private lemma forall_mem_Icc_ne_zero_iff_grid {a b : ℝ} (hab : a ≤ b) {f_lim : ℂ → ℂ}
    {f_seq : ℕ → ℂ → ℂ}
    (hcont : ContinuousOn (fun x : ℝ ↦ f_lim (x : ℂ)) (Set.Icc a b))
    (hunif : TendstoUniformlyOn f_seq f_lim atTop ((Complex.ofReal) '' Set.Icc a b)) :
    (∀ x ∈ Set.Icc a b, f_lim (x : ℂ) ≠ 0) ↔
      ∃ k : ℕ, ∃ N : ℕ, ∀ M : ℕ, ∀ n ∈ Finset.Ico N M, ∀ r ≤ M, ∀ j : Fin (2 ^ r + 1),
        1 / ((k : ℝ) + 1) ≤ ‖f_seq n (unitGridPt a b r j : ℂ)‖ := by
  refine ⟨fun hne ↦ ?_, fun ⟨k, N, hgrid⟩ x hx ↦ ?_⟩
  · have hKne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
    obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn hKne
      (continuous_norm.comp_continuousOn hcont)
    have hm_pos : 0 < ‖f_lim (x_min : ℂ)‖ := norm_pos_iff.mpr (hne x_min hx_min)
    obtain ⟨k, hk_lt⟩ := exists_nat_one_div_lt (half_pos hm_pos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (‖f_lim (x_min : ℂ)‖ / 2) (half_pos hm_pos))
    refine ⟨k, N, fun M n hn r _ j ↦ ?_⟩
    have hpt_mem : (unitGridPt a b r j : ℂ) ∈ (Complex.ofReal) '' Set.Icc a b :=
      ⟨unitGridPt a b r j, unitGridPt_mem_Icc hab r j, rfl⟩
    have hdist := hN n (Finset.mem_Ico.mp hn).1 _ hpt_mem
    rw [dist_eq_norm_sub] at hdist
    have hlim_lb : ‖f_lim (x_min : ℂ)‖ ≤ ‖f_lim (unitGridPt a b r j : ℂ)‖ :=
      hmin (unitGridPt_mem_Icc hab r j)
    have htri := norm_sub_norm_le (f_lim (unitGridPt a b r j : ℂ))
      (f_seq n (unitGridPt a b r j : ℂ))
    linarith
  · have hlim_grid : ∀ r : ℕ, ∀ j : Fin (2 ^ r + 1),
        1 / ((k : ℝ) + 1) ≤ ‖f_lim (unitGridPt a b r j : ℂ)‖ := fun r j ↦ by
      have hpt_mem : (unitGridPt a b r j : ℂ) ∈ (Complex.ofReal) '' Set.Icc a b :=
        ⟨unitGridPt a b r j, unitGridPt_mem_Icc hab r j, rfl⟩
      have ht_pt : Tendsto (fun n ↦ ‖f_seq n (unitGridPt a b r j : ℂ)‖) atTop
          (nhds ‖f_lim (unitGridPt a b r j : ℂ)‖) :=
        (continuous_norm.tendsto _).comp (hunif.tendsto_at hpt_mem)
      refine ge_of_tendsto ht_pt ?_
      filter_upwards [eventually_ge_atTop (max N r)] with n hn
      exact hgrid (n + 1) n
        (Finset.mem_Ico.mpr ⟨(le_max_left N r).trans hn, Nat.lt_succ_self n⟩)
        r ((le_max_right N r).trans (hn.trans (Nat.le_succ n))) j
    choose j_r hj_r using fun r : ℕ ↦ exists_unitGridPt_abs_sub_le hx r
    have ht_x : Tendsto (fun r : ℕ ↦ unitGridPt a b r (j_r r)) atTop (nhds x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht0 : Tendsto (fun r : ℕ ↦ (b - a) * ((1 / 2 : ℝ) ^ r)) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (b - a)
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht0).2 ε hε)
      refine ⟨R, fun r hr ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      refine (hj_r r).trans_lt (lt_of_eq_of_lt ?_ (hR r hr))
      rw [div_eq_mul_inv, ← inv_pow, one_div]
    have ht_norm : Tendsto (fun r : ℕ ↦ ‖f_lim (unitGridPt a b r (j_r r) : ℂ)‖) atTop
        (nhds ‖f_lim (x : ℂ)‖) := by
      have hc_within := (continuous_norm.comp_continuousOn hcont x hx).tendsto
      exact hc_within.comp (tendsto_nhdsWithin_iff.mpr
        ⟨ht_x, Eventually.of_forall fun r ↦ unitGridPt_mem_Icc hab r (j_r r)⟩)
    have hlb_x : 1 / ((k : ℝ) + 1) ≤ ‖f_lim (x : ℂ)‖ :=
      ge_of_tendsto ht_norm (Eventually.of_forall fun r ↦ hlim_grid r (j_r r))
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    exact norm_pos_iff.mp (hpos.trans_le hlb_x)

private def unitGridTreeSet (a b : ℝ) (k N M : ℕ) : Set (RecursiveTree M) :=
  {t : RecursiveTree M | ∀ n ∈ Finset.Ico N M, ∀ r ≤ M, ∀ j : Fin (2 ^ r + 1),
    1 / ((k : ℝ) + 1) ≤ evalUnitMartNorm (unitGridPt a b r j) n t}

private lemma ae_eq_unitGridTreeSet {a b : ℝ} (hab : a ≤ b) (hb1 : b < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess unitWeight P T) :
    ({ω : Ω | ∀ x ∈ Set.Icc a b,
        profileMartingaleLimit unitWeight 1 T ω (x : ℂ) ≠ 0} : Set Ω) =ᵐ[P]
      ⋃ k : ℕ, ⋃ N : ℕ, ⋂ M : ℕ, T M ⁻¹' unitGridTreeSet a b k N M := by
  have hKc : IsCompact ((Complex.ofReal) '' Set.Icc a b) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hK_dom : (Complex.ofReal) '' Set.Icc a b ⊆ martingaleDomain := by
    rintro _ ⟨x, hx, rfl⟩
    exact ofReal_mem_martingaleDomain (hx.2.trans_lt hb1)
  filter_upwards [hT.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain
    isBoundedWeight_unitWeight hasErgodicLogWeight_unitWeight] with ω ⟨hdiff, hunif⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ profileMartingaleLimit unitWeight 1 T ω (x : ℂ))
      (Set.Icc a b) :=
    (hdiff.continuousOn.mono hK_dom).comp Complex.continuous_ofReal.continuousOn
      fun x hx ↦ ⟨x, hx, rfl⟩
  have hiff := forall_mem_Icc_ne_zero_iff_grid hab hcont (hunif _ hK_dom hKc)
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
    unitGridTreeSet]
  rw [hiff]
  refine exists_congr fun k ↦ exists_congr fun N ↦ forall_congr' fun M ↦
    forall₂_congr fun n hn ↦ forall₂_congr fun r _ ↦ forall_congr' fun j ↦ ?_
  rw [evalUnitMartNorm_eq hT.init_succ _ (Finset.mem_Ico.mp hn).2.le ω]

private lemma antitone_preimage_unitGridTreeSet (a b : ℝ) {Ω : Type*}
    {T : (k : ℕ) → Ω → RecursiveTree k} (hinit : ∀ m ω, (T (m + 1) ω).init = T m ω) (k N : ℕ) :
    Antitone (fun M : ℕ ↦ T M ⁻¹' unitGridTreeSet a b k N M) := by
  intro M₁ M₂ hM ω hω
  simp only [Set.mem_preimage, unitGridTreeSet, Set.mem_ofPred_eq] at hω ⊢
  intro n hn r hr j
  have h1 := hω n (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hn).1,
    (Finset.mem_Ico.mp hn).2.trans_le hM⟩) r (hr.trans hM) j
  rwa [evalUnitMartNorm_eq hinit _ ((Finset.mem_Ico.mp hn).2.trans_le hM).le ω,
    ← evalUnitMartNorm_eq hinit _ (Finset.mem_Ico.mp hn).2.le ω] at h1

private lemma monotone_N_unitGridTreeSet (a b : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (k : ℕ) :
    Monotone (fun N : ℕ ↦ ⋂ M : ℕ, T M ⁻¹' unitGridTreeSet a b k N M) := by
  intro N₁ N₂ hN ω hω
  simp only [Set.mem_iInter, Set.mem_preimage, unitGridTreeSet, Set.mem_ofPred_eq] at hω ⊢
  exact fun M n hn r hr j ↦ hω M n
    (Finset.mem_Ico.mpr ⟨hN.trans (Finset.mem_Ico.mp hn).1, (Finset.mem_Ico.mp hn).2⟩) r hr j

private lemma monotone_k_unitGridTreeSet (a b : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) :
    Monotone (fun k : ℕ ↦ ⋃ N : ℕ, ⋂ M : ℕ, T M ⁻¹' unitGridTreeSet a b k N M) := by
  intro k₁ k₂ hk ω hω
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, unitGridTreeSet,
    Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨N, hN⟩ := hω
  refine ⟨N, fun M n hn r hr j ↦ (one_div_le_one_div_of_le (by positivity) ?_).trans
    (hN M n hn r hr j)⟩
  exact_mod_cast Nat.add_le_add_right hk 1

private lemma measure_unitGridBorel_eq (a b : ℝ)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {T₁ : (k : ℕ) → Ω₁ → RecursiveTree k} {T₂ : (k : ℕ) → Ω₂ → RecursiveTree k}
    (hT₁ : IsDepthWeightedTreeProcess unitWeight P₁ T₁)
    (hT₂ : IsDepthWeightedTreeProcess unitWeight P₂ T₂) :
    P₁ (⋃ k : ℕ, ⋃ N : ℕ, ⋂ M : ℕ, T₁ M ⁻¹' unitGridTreeSet a b k N M) =
      P₂ (⋃ k : ℕ, ⋃ N : ℕ, ⋂ M : ℕ, T₂ M ⁻¹' unitGridTreeSet a b k N M) := by
  have hstepM : ∀ k N M : ℕ,
      P₁ (T₁ M ⁻¹' unitGridTreeSet a b k N M) = P₂ (T₂ M ⁻¹' unitGridTreeSet a b k N M) :=
    fun k N M ↦ by
      have hmap := hT₁.map_eq_of_eqOn hT₂ (n := M) fun _ _ ↦ rfl
      have hm1 := Measure.map_apply (μ := P₁) (hT₁.measurable_tree M)
        (s := unitGridTreeSet a b k N M) trivial
      have hm2 := Measure.map_apply (μ := P₂) (hT₂.measurable_tree M)
        (s := unitGridTreeSet a b k N M) trivial
      exact hm1.symm.trans ((congrArg (fun μ ↦ μ (unitGridTreeSet a b k N M)) hmap).trans hm2)
  have hstepN : ∀ k N : ℕ,
      P₁ (⋂ M : ℕ, T₁ M ⁻¹' unitGridTreeSet a b k N M) =
        P₂ (⋂ M : ℕ, T₂ M ⁻¹' unitGridTreeSet a b k N M) :=
    fun k N ↦ by
      have ht1 := tendsto_measure_iInter_atTop (μ := P₁)
        (fun M ↦ ((hT₁.measurable_tree M) trivial).nullMeasurableSet)
        (antitone_preimage_unitGridTreeSet a b hT₁.init_succ k N) ⟨0, measure_ne_top _ _⟩
      have ht2 := tendsto_measure_iInter_atTop (μ := P₂)
        (fun M ↦ ((hT₂.measurable_tree M) trivial).nullMeasurableSet)
        (antitone_preimage_unitGridTreeSet a b hT₂.init_succ k N) ⟨0, measure_ne_top _ _⟩
      exact tendsto_nhds_unique ht1 (by simpa only [Function.comp_def, hstepM k N] using ht2)
  have hstepK : ∀ k : ℕ,
      P₁ (⋃ N : ℕ, ⋂ M : ℕ, T₁ M ⁻¹' unitGridTreeSet a b k N M) =
        P₂ (⋃ N : ℕ, ⋂ M : ℕ, T₂ M ⁻¹' unitGridTreeSet a b k N M) := fun k ↦ by
    have ht1 := tendsto_measure_iUnion_atTop (μ := P₁) (monotone_N_unitGridTreeSet a b T₁ k)
    have ht2 := tendsto_measure_iUnion_atTop (μ := P₂) (monotone_N_unitGridTreeSet a b T₂ k)
    exact tendsto_nhds_unique ht1 (by simpa only [Function.comp_def, hstepN k] using ht2)
  have ht1 := tendsto_measure_iUnion_atTop (μ := P₁) (monotone_k_unitGridTreeSet a b T₁)
  have ht2 := tendsto_measure_iUnion_atTop (μ := P₂) (monotone_k_unitGridTreeSet a b T₂)
  exact tendsto_nhds_unique ht1 (by simpa only [Function.comp_def, hstepK] using ht2)

private lemma measure_forall_mem_Icc_unit_ne_zero_eq
    {a b : ℝ} (hab : a ≤ b) (hb1 : b < 1)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {T₁ : (k : ℕ) → Ω₁ → RecursiveTree k} {T₂ : (k : ℕ) → Ω₂ → RecursiveTree k}
    (hT₁ : IsDepthWeightedTreeProcess unitWeight P₁ T₁)
    (hT₂ : IsDepthWeightedTreeProcess unitWeight P₂ T₂) :
    P₁ {ω | ∀ x ∈ Set.Icc a b, profileMartingaleLimit unitWeight 1 T₁ ω (x : ℂ) ≠ 0} =
      P₂ {ω | ∀ x ∈ Set.Icc a b, profileMartingaleLimit unitWeight 1 T₂ ω (x : ℂ) ≠ 0} := by
  rw [measure_congr (ae_eq_unitGridTreeSet hab hb1 hT₁),
    measure_congr (ae_eq_unitGridTreeSet hab hb1 hT₂)]
  exact measure_unitGridBorel_eq a b hT₁ hT₂

private lemma ae_forall_mem_Icc_unit_ne_zero_of_other
    {a b : ℝ} (hab : a ≤ b) (hb1 : b < 1)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {T₁ : (k : ℕ) → Ω₁ → RecursiveTree k} {T₂ : (k : ℕ) → Ω₂ → RecursiveTree k}
    (hT₁ : IsDepthWeightedTreeProcess unitWeight P₁ T₁)
    (hT₂ : IsDepthWeightedTreeProcess unitWeight P₂ T₂)
    (hae₂ : ∀ᵐ ω ∂P₂, ∀ x ∈ Set.Icc a b,
      profileMartingaleLimit unitWeight 1 T₂ ω (x : ℂ) ≠ 0) :
    ∀ᵐ ω ∂P₁, ∀ x ∈ Set.Icc a b,
      profileMartingaleLimit unitWeight 1 T₁ ω (x : ℂ) ≠ 0 := by
  let B₁ : Set Ω₁ := ⋃ k : ℕ, ⋃ N : ℕ, ⋂ M : ℕ, T₁ M ⁻¹' unitGridTreeSet a b k N M
  let B₂ : Set Ω₂ := ⋃ k : ℕ, ⋃ N : ℕ, ⋂ M : ℕ, T₂ M ⁻¹' unitGridTreeSet a b k N M
  have hm₁ : MeasurableSet B₁ :=
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun M ↦ (hT₁.measurable_tree M) trivial
  have hB₂_ae : ∀ᵐ ω ∂P₂, ω ∈ B₂ := by
    filter_upwards [hae₂, ae_eq_unitGridTreeSet hab hb1 hT₂] with ω hω heq
    exact heq.mp hω
  have hB₂_one : P₂ B₂ = 1 := by
    have h0 : P₂ B₂ᶜ = 0 := ae_iff.mp hB₂_ae
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = P₂ Set.univ := measure_univ.symm
      _ ≤ P₂ B₂ + P₂ B₂ᶜ := (measure_mono (Set.univ_subset_iff.mpr (Set.union_compl_self B₂))).trans
          (measure_union_le B₂ B₂ᶜ)
      _ = P₂ B₂ := by rw [h0, add_zero]
  have hB₁_one : P₁ B₁ = 1 := (measure_unitGridBorel_eq a b hT₁ hT₂).trans hB₂_one
  have hB₁_ae : ∀ᵐ ω ∂P₁, ω ∈ B₁ := by
    rw [ae_iff]
    change P₁ B₁ᶜ = 0
    rw [prob_compl_eq_one_sub hm₁, hB₁_one, tsub_self]
  filter_upwards [hB₁_ae, ae_eq_unitGridTreeSet hab hb1 hT₁] with ω hω heq
  exact heq.mpr hω

private lemma unitDetNormProd_re_pos (n : ℕ) (x : ℝ) :
    0 < (unitDetNormProd n (x : ℂ)).re ∧ (unitDetNormProd n (x : ℂ)).im = 0 := by
  have hc : unitDetNormProd n (x : ℂ) =
      ((∏ j ∈ Finset.Ico (baseStep 1) n, (1 + Real.exp x / ((j : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [unitDetNormProd, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast [Complex.ofReal_exp]; rfl
  rw [hc, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.prod_pos fun j _ ↦ by positivity, rfl⟩

private lemma unitDetNormProd_ratio_lb {a m K : ℕ} (hK2 : 2 ≤ K) (ha_ge : m / K ≤ a)
    (ha_le : a ≤ m) (h_bs : baseStep 1 ≤ a) (x : ℝ) :
    Real.exp (-(2 * (K : ℝ) * Real.exp x)) ≤
      (unitDetNormProd a (x : ℂ)).re / (unitDetNormProd (m + 1) (x : ℂ)).re := by
  have hre_eq : ∀ n : ℕ, (unitDetNormProd n (x : ℂ)).re =
      ∏ j ∈ Finset.Ico (baseStep 1) n, (1 + Real.exp x / ((j : ℝ) + 1)) := fun n ↦ by
    have hc : unitDetNormProd n (x : ℂ) =
        ((∏ j ∈ Finset.Ico (baseStep 1) n, (1 + Real.exp x / ((j : ℝ) + 1)) : ℝ) : ℂ) := by
      rw [unitDetNormProd, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast [Complex.ofReal_exp]; rfl
    rw [hc, Complex.ofReal_re]
  rw [hre_eq a, hre_eq (m + 1),
    ← Finset.prod_Ico_consecutive _ h_bs (Nat.le_succ_of_le ha_le)]
  have hpos_a : 0 < ∏ j ∈ Finset.Ico (baseStep 1) a, (1 + Real.exp x / ((j : ℝ) + 1)) :=
    Finset.prod_pos fun j _ ↦ by positivity
  let tail_prod : ℝ := ∏ j ∈ Finset.Ico a (m + 1), (1 + Real.exp x / ((j : ℝ) + 1))
  have htail_pos : 0 < tail_prod := Finset.prod_pos fun j _ ↦ by positivity
  rw [div_mul_eq_div_div, div_self hpos_a.ne']
  have htail_ub : tail_prod ≤ Real.exp (2 * (K : ℝ) * Real.exp x) := by
    calc ∏ j ∈ Finset.Ico a (m + 1), (1 + Real.exp x / ((j : ℝ) + 1))
        ≤ ∏ j ∈ Finset.Ico a (m + 1), Real.exp (Real.exp x / ((j : ℝ) + 1)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ by
            linarith [Real.add_one_le_exp (Real.exp x / ((j : ℝ) + 1))]
      _ = Real.exp (∑ j ∈ Finset.Ico a (m + 1), Real.exp x / ((j : ℝ) + 1)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (2 * (K : ℝ) * Real.exp x) := by
          refine Real.exp_le_exp.mpr ?_
          have hterm : ∀ j ∈ Finset.Ico a (m + 1),
              Real.exp x / ((j : ℝ) + 1) ≤ Real.exp x / ((a : ℝ) + 1) := fun j hj ↦ by
            have haj : (a : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
            exact div_le_div_of_nonneg_left (Real.exp_pos x).le (by positivity) (by linarith)
          calc ∑ j ∈ Finset.Ico a (m + 1), Real.exp x / ((j : ℝ) + 1)
              ≤ ∑ _j ∈ Finset.Ico a (m + 1), Real.exp x / ((a : ℝ) + 1) :=
                Finset.sum_le_sum hterm
            _ = (((m + 1 - a : ℕ) : ℝ) / ((a : ℝ) + 1)) * Real.exp x := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
            _ ≤ (2 * (K : ℝ)) * Real.exp x := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos x).le
                rw [div_le_iff₀ (by positivity)]
                have hm_ub : m + 1 ≤ 2 * K * (a + 1) :=
                  calc m + 1 = K * (m / K) + m % K + 1 := by rw [Nat.div_add_mod]
                    _ ≤ K * a + K := by
                        have := Nat.mod_lt m (by omega : 0 < K)
                        have := Nat.mul_le_mul_left K ha_ge
                        omega
                    _ = K * (a + 1) := by ring
                    _ ≤ 2 * K * (a + 1) := Nat.mul_le_mul_right (a + 1) (by omega : K ≤ 2 * K)
                have hsub_ub : m + 1 - a ≤ 2 * K * (a + 1) := by omega
                have hr : ((m + 1 - a : ℕ) : ℝ) ≤ ((2 * K * (a + 1) : ℕ) : ℝ) :=
                  Nat.cast_le.mpr hsub_ub
                push_cast at hr
                linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le htail_pos htail_ub

private lemma measure_canonical_unit_eq_zero_lt_one (x : ℝ) (hx : x < 1) :
    canonicalTreeMeasure {ω |
      profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω (x : ℂ) = 0} < 1 := by
  have hT := canonicalTree_isDepthWeightedTreeProcess isBoundedWeight_unitWeight.pos
  obtain ⟨β₀, hβ₀_pos, hprop⟩ := hT.proposition_cv_unif_martingale isBoundedWeight_unitWeight
    hasErgodicLogWeight_unitWeight
  let β : ℝ := min (β₀ / 2) ((1 - x) / 4)
  have hβ : β ∈ Set.Ioo (0 : ℝ) β₀ :=
    ⟨lt_min (half_pos hβ₀_pos) (by linarith),
      (min_le_left _ _).trans_lt (half_lt_self hβ₀_pos)⟩
  have hx_mem : (x : ℂ) ∈ stripE β := mem_stripE.mpr
    ⟨by rw [Complex.ofReal_re]; linarith [min_le_right (β₀ / 2) ((1 - x) / 4)],
     by rw [Complex.ofReal_im, abs_zero]; exact half_pos hβ.1⟩
  have hint_lim : Integrable
      (fun ω ↦ profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω (x : ℂ))
      canonicalTreeMeasure :=
    (hprop β hβ).1 (x : ℂ) hx_mem
  have hL1 := ((hprop β hβ).2.2 {(x : ℂ)} (fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hx_mem)
    isCompact_singleton).1.tendsto_at (Set.mem_singleton (x : ℂ))
  let n₀ := baseStep 1
  have hre_ge1 : ∀ n ≥ n₀,
      1 ≤ (∫ ω, profileMartingale unitWeight 1 (canonicalTree unitWeight) n ω (x : ℂ)
        ∂canonicalTreeMeasure).re := fun n hn ↦ by
    have hz_E' : (x : ℂ) ∈ halfPlaneEPrime := by
      rw [mem_halfPlaneEPrime, Complex.ofReal_re]; linarith
    have heq := congrArg Complex.re
      (hT.integral_profileMartingale isBoundedWeight_unitWeight hz_E' hn)
    rw [heq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      (hT.integrable_profileMartingale isBoundedWeight_unitWeight n₀ hz_E')]
    have hpt : ∀ ω,
        1 ≤ (profileMartingale unitWeight 1 (canonicalTree unitWeight) n₀ ω (x : ℂ)).re :=
      fun ω ↦ by
        rw [profileMartingale_baseStep, RecursiveTree.profileLaplace_ofReal_re]
        have h0 := Finset.single_le_sum
          (f := fun v : Fin (n₀ + 1) ↦
            Real.exp (x * ((canonicalTree unitWeight n₀ ω).depth v : ℝ) -
              logWeightSum unitWeight ((canonicalTree unitWeight n₀ ω).depth v)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (0 : Fin (n₀ + 1)))
        simpa using h0
    have hm := integral_mono (integrable_const (1 : ℝ))
      (Complex.reCLM.integrable_comp
        (hT.integrable_profileMartingale isBoundedWeight_unitWeight n₀ hz_E')) hpt
    simpa [Complex.reCLM_apply] using hm
  have ht_int : Tendsto (fun n ↦
      (∫ ω, profileMartingale unitWeight 1 (canonicalTree unitWeight) n ω (x : ℂ)
        ∂canonicalTreeMeasure).re) atTop
      (nhds (∫ ω, profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω (x : ℂ)
        ∂canonicalTreeMeasure).re) := by
    refine (Complex.continuous_re.tendsto _).comp (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    filter_upwards [(tendsto_order.mp hL1).2 ε hε, eventually_ge_atTop n₀] with n hlt _
    have hz_E' : (x : ℂ) ∈ halfPlaneEPrime := by
      rw [mem_halfPlaneEPrime, Complex.ofReal_re]; linarith
    rw [dist_eq_norm, ← integral_sub
      (hT.integrable_profileMartingale isBoundedWeight_unitWeight n hz_E') hint_lim]
    exact (norm_integral_le_integral_norm _).trans_lt hlt
  have hlim_ge1 : 1 ≤
      (∫ ω, profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω (x : ℂ)
        ∂canonicalTreeMeasure).re :=
    ge_of_tendsto ht_int (eventually_ge_atTop n₀ |>.mono fun n hn ↦ hre_ge1 n hn)
  by_contra hnot_lt
  push Not at hnot_lt
  have hp_eq1 : canonicalTreeMeasure {ω |
      profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω (x : ℂ) = 0} = 1 :=
    le_antisymm prob_le_one hnot_lt
  have hae_zero : (fun ω ↦ profileMartingaleLimit unitWeight 1
      (canonicalTree unitWeight) ω (x : ℂ)) =ᵐ[canonicalTreeMeasure] fun _ ↦ (0 : ℂ) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hcompl : {ω | ¬ profileMartingaleLimit unitWeight 1
        (canonicalTree unitWeight) ω (x : ℂ) = 0} =
        {ω | profileMartingaleLimit unitWeight 1
          (canonicalTree unitWeight) ω (x : ℂ) = 0}ᶜ := rfl
    have hm_set : MeasurableSet {ω | profileMartingaleLimit unitWeight 1
        (canonicalTree unitWeight) ω (x : ℂ) = 0} :=
      (hT.measurable_profileMartingaleLimit 1 (x : ℂ)) (measurableSet_singleton 0)
    rw [hcompl, prob_compl_eq_one_sub hm_set, hp_eq1, tsub_self]
  rw [integral_congr_ae hae_zero, integral_const, smul_zero, Complex.zero_re] at hlim_ge1
  linarith

private lemma ae_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (ν : Measure β) [SFinite ν] {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ z ∂(μ.prod ν), p z.1 := by
  rw [ae_iff] at hp ⊢
  have heq : {z : α × β | ¬ p z.1} = {x : α | ¬ p x} ×ˢ Set.univ := by ext ⟨_, _⟩; simp
  rw [heq, Measure.prod_prod, hp, zero_mul]

private lemma ae_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {ν : Measure β} [SFinite ν] {p : β → Prop} (hp : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ z ∂(μ.prod ν), p z.2 := by
  rw [ae_iff] at hp ⊢
  have heq : {z : α × β | ¬ p z.2} = Set.univ ×ˢ {y : β | ¬ p y} := by ext ⟨_, _⟩; simp
  rw [heq, Measure.prod_prod, hp, mul_zero]

private lemma threeStream_zero_imp_subtrees_zero :
    ∀ᵐ ω ∂threeStreamMeasure, ∀ (x : ℝ), x < 1 →
      profileMartingaleLimit unitWeight 1 threeStreamTree ω (x : ℂ) = 0 →
        profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.1 (x : ℂ) = 0 ∧
        profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.2.1 (x : ℂ) = 0 := by
  have hT₁ := canonicalTree_isDepthWeightedTreeProcess isBoundedWeight_unitWeight.pos
  have hT₃ := threeStreamTree_isDepthWeightedTreeProcess
  have hae_single := hT₁.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain
    isBoundedWeight_unitWeight hasErgodicLogWeight_unitWeight
  have hae₁ : ∀ᵐ ω ∂threeStreamMeasure,
      DifferentiableOn ℂ (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.1)
        martingaleDomain ∧
      ∀ K ⊆ martingaleDomain, IsCompact K →
        TendstoUniformlyOn
          (fun n z ↦ profileMartingale unitWeight 1 (canonicalTree unitWeight) n ω.1 z)
          (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.1) atTop K := by
    rw [threeStreamMeasure_def]
    exact ae_prod_fst (canonicalTreeMeasure.prod canonicalTreeMeasure) hae_single
  have hae₂ : ∀ᵐ ω ∂threeStreamMeasure,
      DifferentiableOn ℂ (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.2.1)
        martingaleDomain ∧
      ∀ K ⊆ martingaleDomain, IsCompact K →
        TendstoUniformlyOn
          (fun n z ↦ profileMartingale unitWeight 1 (canonicalTree unitWeight) n ω.2.1 z)
          (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.2.1) atTop K := by
    rw [threeStreamMeasure_def]
    exact ae_prod_snd canonicalTreeMeasure (ae_prod_fst canonicalTreeMeasure hae_single)
  have hae₃ := hT₃.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain
    isBoundedWeight_unitWeight hasErgodicLogWeight_unitWeight
  filter_upwards [hae₁, hae₂, hae₃, ae_exists_frequently_threeStream_profileLaplace] with
    ω ⟨_, hunif₁⟩ ⟨_, hunif₂⟩ ⟨_, hunif₃⟩ ⟨K, hK2, hfreq⟩ x hx hzero₃
  have hx_dom : {(x : ℂ)} ⊆ martingaleDomain :=
    fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ ofReal_mem_martingaleDomain hx
  have ht₁ : Tendsto
      (fun k ↦ (profileMartingale unitWeight 1 (canonicalTree unitWeight) k ω.1 (x : ℂ)).re)
      atTop
      (nhds (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.1 (x : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp
      ((hunif₁ {(x : ℂ)} hx_dom isCompact_singleton).tendsto_at (Set.mem_singleton _))
  have ht₂ : Tendsto
      (fun k ↦ (profileMartingale unitWeight 1 (canonicalTree unitWeight) k ω.2.1 (x : ℂ)).re)
      atTop
      (nhds (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.2.1 (x : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp
      ((hunif₂ {(x : ℂ)} hx_dom isCompact_singleton).tendsto_at (Set.mem_singleton _))
  have ht₃_raw : Tendsto
      (fun n ↦ (profileMartingale unitWeight 1 threeStreamTree n ω (x : ℂ)).re)
      atTop (nhds 0) := by
    have h := (Complex.continuous_re.tendsto _).comp
      ((hunif₃ {(x : ℂ)} hx_dom isCompact_singleton).tendsto_at (Set.mem_singleton _))
    rwa [hzero₃, Complex.zero_re] at h
  have ht₃ : Tendsto
      (fun m ↦ (profileMartingale unitWeight 1 threeStreamTree (m + 1) ω (x : ℂ)).re)
      atTop (nhds 0) :=
    ht₃_raw.comp (tendsto_add_atTop_nat 1)
  have hdecomp : ∀ {m a b : ℕ},
      (∀ z : ℂ, (threeStreamTree (m + 1) ω).profileLaplace unitWeight z =
        (canonicalTree unitWeight a ω.1).profileLaplace unitWeight z +
          Complex.exp z * (canonicalTree unitWeight b ω.2.1).profileLaplace unitWeight z) →
      (profileMartingale unitWeight 1 threeStreamTree (m + 1) ω (x : ℂ)).re =
        ((unitDetNormProd a (x : ℂ)).re / (unitDetNormProd (m + 1) (x : ℂ)).re) *
          (profileMartingale unitWeight 1 (canonicalTree unitWeight) a ω.1 (x : ℂ)).re +
        Real.exp x * ((unitDetNormProd b (x : ℂ)).re / (unitDetNormProd (m + 1) (x : ℂ)).re) *
          (profileMartingale unitWeight 1 (canonicalTree unitWeight) b ω.2.1 (x : ℂ)).re :=
    fun {m a b} hLap ↦ by
      have hre_div : ∀ (z : ℂ) (n : ℕ),
          (z / unitDetNormProd n (x : ℂ)).re = z.re / (unitDetNormProd n (x : ℂ)).re :=
        fun z n ↦ by
          obtain ⟨_, hi⟩ := unitDetNormProd_re_pos n x
          have hce : unitDetNormProd n (x : ℂ) = ((unitDetNormProd n (x : ℂ)).re : ℂ) :=
            Complex.ext rfl hi
          conv_lhs => rw [hce, div_eq_mul_inv, ← Complex.ofReal_inv]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            ← div_eq_mul_inv]
      rw [profileMartingale_def, normProd_unitWeight_eq, hre_div,
        profileMartingale_def, normProd_unitWeight_eq, hre_div,
        profileMartingale_def, normProd_unitWeight_eq, hre_div,
        hLap (x : ℂ), Complex.add_re, ← Complex.ofReal_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have ha_ne : (unitDetNormProd a (x : ℂ)).re ≠ 0 := (unitDetNormProd_re_pos a x).1.ne'
      have hb_ne : (unitDetNormProd b (x : ℂ)).re ≠ 0 := (unitDetNormProd_re_pos b x).1.ne'
      have hm_ne : (unitDetNormProd (m + 1) (x : ℂ)).re ≠ 0 :=
        (unitDetNormProd_re_pos (m + 1) x).1.ne'
      field_simp [ha_ne, hb_ne, hm_ne]
  obtain ⟨him₁, hnn₁⟩ := profileMartingaleLimit_ofReal_im_and_re_nonneg
    isBoundedWeight_unitWeight.pos 1 (canonicalTree unitWeight) ω.1 x
  obtain ⟨him₂, hnn₂⟩ := profileMartingaleLimit_ofReal_im_and_re_nonneg
    isBoundedWeight_unitWeight.pos 1 (canonicalTree unitWeight) ω.2.1 x
  let c_lb : ℝ := Real.exp (-(2 * (K : ℝ) * Real.exp x))
  have hc_lb_pos : 0 < c_lb := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · have hre_le :
        (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.1 (x : ℂ)).re ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp ht₁).1
          ((profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.1 (x : ℂ)).re -
            ε / 2) (by linarith))
      obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp ht₃).2 (c_lb * (ε / 2)) (by positivity))
      let M₀ : ℕ := max N₃ (K * max N₁ (baseStep 1))
      obtain ⟨m, hm_ge, a, b, ha_ge, ha_le, _, _, hLap⟩ :=
        (Filter.frequently_atTop.mp hfreq) M₀
      have hdiv_ge : max N₁ (baseStep 1) ≤ m / K :=
        (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr
          (by rw [mul_comm]; exact (le_max_right _ _).trans hm_ge)
      have ha_N1 : N₁ ≤ a := ((le_max_left _ _).trans hdiv_ge).trans ha_ge
      have ha_bs : baseStep 1 ≤ a := ((le_max_right _ _).trans hdiv_ge).trans ha_ge
      have hterm2_nn : 0 ≤ Real.exp x *
          ((unitDetNormProd b (x : ℂ)).re / (unitDetNormProd (m + 1) (x : ℂ)).re) *
          (profileMartingale unitWeight 1 (canonicalTree unitWeight) b ω.2.1 (x : ℂ)).re :=
        mul_nonneg (mul_nonneg (Real.exp_pos x).le
          (div_nonneg (unitDetNormProd_re_pos _ x).1.le (unitDetNormProd_re_pos _ x).1.le))
          (profileMartingale_real_pos isBoundedWeight_unitWeight.pos 1 _ _ _ x).le
      have hrat_lb : c_lb ≤
          (unitDetNormProd a (x : ℂ)).re / (unitDetNormProd (m + 1) (x : ℂ)).re :=
        unitDetNormProd_ratio_lb hK2 ha_ge ha_le ha_bs x
      have hM1_pos := (profileMartingale_real_pos isBoundedWeight_unitWeight.pos 1
        (canonicalTree unitWeight) a ω.1 x).le
      have h1 : c_lb *
          (profileMartingale unitWeight 1 (canonicalTree unitWeight) a ω.1 (x : ℂ)).re <
          c_lb * (ε / 2) :=
        calc c_lb * (profileMartingale unitWeight 1 (canonicalTree unitWeight) a ω.1 (x : ℂ)).re
            ≤ ((unitDetNormProd a (x : ℂ)).re / (unitDetNormProd (m + 1) (x : ℂ)).re) *
              (profileMartingale unitWeight 1 (canonicalTree unitWeight) a ω.1 (x : ℂ)).re :=
              mul_le_mul_of_nonneg_right hrat_lb hM1_pos
          _ ≤ (profileMartingale unitWeight 1 threeStreamTree (m + 1) ω (x : ℂ)).re := by
              rw [hdecomp hLap]; linarith
          _ < c_lb * (ε / 2) := hN₃ m ((le_max_left _ _).trans hm_ge)
      have h2 := lt_of_mul_lt_mul_left h1 hc_lb_pos.le
      have h3 := hN₁ a ha_N1
      linarith
    exact Complex.ext (le_antisymm hre_le hnn₁) him₁
  · have hre_le :
        (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.2.1 (x : ℂ)).re ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp ht₂).1
          ((profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.2.1 (x : ℂ)).re -
            ε / 2) (by linarith))
      obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp ht₃).2 (Real.exp x * c_lb * (ε / 2)) (by positivity))
      let M₀ : ℕ := max N₃ (K * max N₂ (baseStep 1))
      obtain ⟨m, hm_ge, a, b, _, _, hb_ge, hb_le, hLap⟩ :=
        (Filter.frequently_atTop.mp hfreq) M₀
      have hdiv_ge : max N₂ (baseStep 1) ≤ m / K :=
        (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr
          (by rw [mul_comm]; exact (le_max_right _ _).trans hm_ge)
      have hb_N2 : N₂ ≤ b := ((le_max_left _ _).trans hdiv_ge).trans hb_ge
      have hb_bs : baseStep 1 ≤ b := ((le_max_right _ _).trans hdiv_ge).trans hb_ge
      have hterm1_nn : 0 ≤
          ((unitDetNormProd a (x : ℂ)).re / (unitDetNormProd (m + 1) (x : ℂ)).re) *
          (profileMartingale unitWeight 1 (canonicalTree unitWeight) a ω.1 (x : ℂ)).re :=
        mul_nonneg
          (div_nonneg (unitDetNormProd_re_pos _ x).1.le (unitDetNormProd_re_pos _ x).1.le)
          (profileMartingale_real_pos isBoundedWeight_unitWeight.pos 1 _ _ _ x).le
      have hrat_lb : c_lb ≤
          (unitDetNormProd b (x : ℂ)).re / (unitDetNormProd (m + 1) (x : ℂ)).re :=
        unitDetNormProd_ratio_lb hK2 hb_ge hb_le hb_bs x
      have hM2_pos := (profileMartingale_real_pos isBoundedWeight_unitWeight.pos 1
        (canonicalTree unitWeight) b ω.2.1 x).le
      have h1 : (Real.exp x * c_lb) *
          (profileMartingale unitWeight 1 (canonicalTree unitWeight) b ω.2.1 (x : ℂ)).re <
          (Real.exp x * c_lb) * (ε / 2) :=
        calc (Real.exp x * c_lb) *
              (profileMartingale unitWeight 1 (canonicalTree unitWeight) b ω.2.1 (x : ℂ)).re
            ≤ Real.exp x *
                ((unitDetNormProd b (x : ℂ)).re / (unitDetNormProd (m + 1) (x : ℂ)).re) *
              (profileMartingale unitWeight 1 (canonicalTree unitWeight) b ω.2.1 (x : ℂ)).re :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrat_lb (Real.exp_pos x).le) hM2_pos
          _ ≤ (profileMartingale unitWeight 1 threeStreamTree (m + 1) ω (x : ℂ)).re := by
              rw [hdecomp hLap]; linarith
          _ < (Real.exp x * c_lb) * (ε / 2) := hN₃ m ((le_max_left _ _).trans hm_ge)
      have h2 := lt_of_mul_lt_mul_left h1 (mul_pos (Real.exp_pos x) hc_lb_pos).le
      have h3 := hN₂ b hb_N2
      linarith
    exact Complex.ext (le_antisymm hre_le hnn₂) him₂

private lemma measure_canonical_unit_eq_zero (x : ℝ) (hx : x < 1) :
    canonicalTreeMeasure {ω |
      profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω (x : ℂ) = 0} = 0 := by
  have hT₁ := canonicalTree_isDepthWeightedTreeProcess isBoundedWeight_unitWeight.pos
  have hT₃ := threeStreamTree_isDepthWeightedTreeProcess
  let Z₁ : Set CanonicalTreeSample := {ω |
    profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω (x : ℂ) = 0}
  let Z₃ : Set ThreeStreamSample := {ω |
    profileMartingaleLimit unitWeight 1 threeStreamTree ω (x : ℂ) = 0}
  have hm₁ : MeasurableSet Z₁ :=
    (hT₁.measurable_profileMartingaleLimit 1 (x : ℂ)) (measurableSet_singleton 0)
  have hm₃ : MeasurableSet Z₃ :=
    (hT₃.measurable_profileMartingaleLimit 1 (x : ℂ)) (measurableSet_singleton 0)
  have hcompl_eq : canonicalTreeMeasure Z₁ᶜ = threeStreamMeasure Z₃ᶜ := by
    have h := measure_forall_mem_Icc_unit_ne_zero_eq (le_refl x) hx hT₁ hT₃
    simp only [Set.Icc_self, Set.mem_singleton_iff, forall_eq] at h
    exact h
  have hZ_eq : canonicalTreeMeasure Z₁ = threeStreamMeasure Z₃ := by
    have h1 := prob_compl_eq_one_sub (μ := canonicalTreeMeasure) hm₁
    have h3 := prob_compl_eq_one_sub (μ := threeStreamMeasure) hm₃
    have h1' : canonicalTreeMeasure Z₁ = 1 - canonicalTreeMeasure Z₁ᶜ := by
      rw [h1]; exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
    have h3' : threeStreamMeasure Z₃ = 1 - threeStreamMeasure Z₃ᶜ := by
      rw [h3]; exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
    rw [h1', h3', hcompl_eq]
  let G : Set ThreeStreamSample := {ω |
    profileMartingaleLimit unitWeight 1 threeStreamTree ω (x : ℂ) = 0 →
      profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.1 (x : ℂ) = 0 ∧
      profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.2.1 (x : ℂ) = 0}
  have hG_null : threeStreamMeasure Gᶜ = 0 :=
    ae_iff.mp (threeStream_zero_imp_subtrees_zero.mono fun _ hω ↦ hω x hx)
  have hZ₃_sub : Z₃ ⊆ (Z₁ ×ˢ (Z₁ ×ˢ Set.univ)) ∪ Gᶜ := fun ω hω ↦ by
    by_cases hg : ω ∈ G
    · exact Or.inl ⟨(hg hω).1, (hg hω).2, trivial⟩
    · exact Or.inr hg
  have hsq_enn : canonicalTreeMeasure Z₁ ≤ canonicalTreeMeasure Z₁ * canonicalTreeMeasure Z₁ := by
    calc canonicalTreeMeasure Z₁ = threeStreamMeasure Z₃ := hZ_eq
      _ ≤ threeStreamMeasure ((Z₁ ×ˢ (Z₁ ×ˢ Set.univ)) ∪ Gᶜ) := measure_mono hZ₃_sub
      _ ≤ threeStreamMeasure (Z₁ ×ˢ (Z₁ ×ˢ Set.univ)) + threeStreamMeasure Gᶜ :=
          measure_union_le _ _
      _ = canonicalTreeMeasure Z₁ * canonicalTreeMeasure Z₁ := by
          rw [hG_null, add_zero, threeStreamMeasure_def, Measure.prod_prod, Measure.prod_prod,
            measure_univ, mul_one]
  let p : ℝ := (canonicalTreeMeasure Z₁).toReal
  have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg
  have hp_lt1 : p < 1 := by
    have hlt := measure_canonical_unit_eq_zero_lt_one x hx
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt
  have hp_sq : p ≤ p * p := by
    have h := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mpr hsq_enn
    rwa [ENNReal.toReal_mul] at h
  have hp0 : p = 0 := by nlinarith
  exact (ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (measure_ne_top _ _)

/-- **Almost-sure simultaneous nonvanishing of $M_\infty$ on $(-\infty, 1)$ for uniform random
recursive trees** ($f \equiv 1$, $c = 1$): for every realization `(Ω, P, T)` of
`IsDepthWeightedTreeProcess unitWeight P T`, almost surely $M_\infty(x) \neq 0$ for all $x < 1$. -/
theorem IsDepthWeightedTreeProcess.ae_forall_lt_one_unit_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess unitWeight P T) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ), x < 1 → profileMartingaleLimit unitWeight 1 T ω (x : ℂ) ≠ 0 := by
  have hT₁ := canonicalTree_isDepthWeightedTreeProcess isBoundedWeight_unitWeight.pos
  have hT₃ := threeStreamTree_isDepthWeightedTreeProcess
  have hseg : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ x ∈ Set.Icc (-((m : ℝ) + 1)) (1 - 1 / ((m : ℝ) + 2)),
      profileMartingaleLimit unitWeight 1 T ω (x : ℂ) ≠ 0 := fun m ↦ by
    let a : ℝ := -((m : ℝ) + 1)
    let b : ℝ := 1 - 1 / ((m : ℝ) + 2)
    have hab : a ≤ b := by
      dsimp only [a, b]
      have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have hb1 : b < 1 := by
      dsimp only [b]
      have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    let S_pair : Set ThreeStreamSample := {ω |
      ∀ k : ℕ, ∃ r : ℕ, ∃ j : Fin (2 ^ r + 1),
        ‖profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.1
            (unitGridPt a b r j : ℂ)‖ +
          ‖profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.2.1
            (unitGridPt a b r j : ℂ)‖ < 1 / ((k : ℝ) + 1)}
    have hm_pair : MeasurableSet S_pair := by
      have heq : S_pair = ⋂ k : ℕ, ⋃ r : ℕ, ⋃ j : Fin (2 ^ r + 1),
          {ω : ThreeStreamSample |
            ‖profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.1
                (unitGridPt a b r j : ℂ)‖ +
              ‖profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.2.1
                (unitGridPt a b r j : ℂ)‖ < 1 / ((k : ℝ) + 1)} := by
        ext ω; simp [S_pair]
      rw [heq]
      refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun r ↦
        MeasurableSet.iUnion fun j ↦ measurableSet_lt ?_ measurable_const
      exact ((continuous_norm.measurable.comp
          ((hT₁.measurable_profileMartingaleLimit 1
            (unitGridPt a b r j : ℂ)).comp measurable_fst)).add
        (continuous_norm.measurable.comp
          ((hT₁.measurable_profileMartingaleLimit 1
            (unitGridPt a b r j : ℂ)).comp (measurable_fst.comp measurable_snd))))
    have hK_dom : (Complex.ofReal) '' Set.Icc a b ⊆ martingaleDomain := by
      rintro _ ⟨x, hx, rfl⟩
      exact ofReal_mem_martingaleDomain (hx.2.trans_lt hb1)
    have hS_null : threeStreamMeasure S_pair = 0 := by
      rw [threeStreamMeasure_def]
      refine Measure.measure_prod_null_of_ae_null hm_pair ?_
      filter_upwards [hT₁.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain
          isBoundedWeight_unitWeight hasErgodicLogWeight_unitWeight,
        hT₁.ae_countable_isolated_zeros_limit isBoundedWeight_unitWeight
          hasErgodicLogWeight_unitWeight] with ω₁ ⟨hdiff₁, _⟩ ⟨_, _, hZ_cnt, _⟩
      refine Measure.measure_prod_null_of_ae_null (hm_pair.preimage (measurable_prodMk_left)) ?_
      let Z₁ : Set ℝ := {x : ℝ | x < 1 ∧
        profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω₁ (x : ℂ) = 0}
      have hU_null : canonicalTreeMeasure
          (⋃ x ∈ Z₁, {ω₂ | profileMartingaleLimit unitWeight 1
            (canonicalTree unitWeight) ω₂ (x : ℂ) = 0}) = 0 :=
        (measure_biUnion_null_iff hZ_cnt).mpr fun x hx ↦ measure_canonical_unit_eq_zero x hx.1
      filter_upwards [hT₁.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain
          isBoundedWeight_unitWeight hasErgodicLogWeight_unitWeight,
        compl_mem_ae_iff.mpr hU_null] with ω₂ ⟨hdiff₂, _⟩ hnot_U
      have hempty_slice : Prod.mk ω₂ ⁻¹' (Prod.mk ω₁ ⁻¹' S_pair) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun ω₃ hmem ↦ ?_
        let g : ℝ → ℝ := fun y ↦
          ‖profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω₁ (y : ℂ)‖ +
            ‖profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω₂ (y : ℂ)‖
        have hg_cont : ContinuousOn g (Set.Icc a b) :=
          (continuous_norm.comp_continuousOn
              ((hdiff₁.continuousOn.mono hK_dom).comp Complex.continuous_ofReal.continuousOn
                fun x hx ↦ ⟨x, hx, rfl⟩)).add
            (continuous_norm.comp_continuousOn
              ((hdiff₂.continuousOn.mono hK_dom).comp Complex.continuous_ofReal.continuousOn
                fun x hx ↦ ⟨x, hx, rfl⟩))
        obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hg_cont
        have hg_le : ∀ k : ℕ, g x₀ ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
          obtain ⟨r, j, hlt⟩ := hmem k
          exact (hmin (unitGridPt_mem_Icc hab r j)).trans hlt.le
        have hg_zero : g x₀ = 0 := le_antisymm
          (le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall hg_le))
          (by dsimp only [g]; positivity)
        have hn₁ := norm_nonneg
          (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω₁ (x₀ : ℂ))
        have hn₂ := norm_nonneg
          (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω₂ (x₀ : ℂ))
        have h1_zero :
            profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω₁ (x₀ : ℂ) = 0 :=
          norm_eq_zero.mp (le_antisymm (by dsimp only [g] at hg_zero; linarith) hn₁)
        have h2_zero :
            profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω₂ (x₀ : ℂ) = 0 :=
          norm_eq_zero.mp (le_antisymm (by dsimp only [g] at hg_zero; linarith) hn₂)
        exact hnot_U (Set.mem_iUnion₂.mpr ⟨x₀, ⟨hx₀.2.trans_lt hb1, h1_zero⟩, h2_zero⟩)
      simp [hempty_slice]
    have hae_T₃ : ∀ᵐ ω ∂threeStreamMeasure, ∀ x ∈ Set.Icc a b,
        profileMartingaleLimit unitWeight 1 threeStreamTree ω (x : ℂ) ≠ 0 := by
      have hae_single := hT₁.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain
        isBoundedWeight_unitWeight hasErgodicLogWeight_unitWeight
      have hae₁ : ∀ᵐ ω ∂threeStreamMeasure,
          DifferentiableOn ℂ (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.1)
            martingaleDomain := by
        rw [threeStreamMeasure_def]
        exact ae_prod_fst (canonicalTreeMeasure.prod canonicalTreeMeasure)
          (hae_single.mono fun _ h ↦ h.1)
      have hae₂ : ∀ᵐ ω ∂threeStreamMeasure,
          DifferentiableOn ℂ (profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.2.1)
            martingaleDomain := by
        rw [threeStreamMeasure_def]
        exact ae_prod_snd canonicalTreeMeasure
          (ae_prod_fst canonicalTreeMeasure (hae_single.mono fun _ h ↦ h.1))
      filter_upwards [hae₁, hae₂, threeStream_zero_imp_subtrees_zero,
        compl_mem_ae_iff.mpr hS_null] with ω hdiff₁ hdiff₂ himp hnot_S x hx hzero
      obtain ⟨hz₁, hz₂⟩ := himp x (hx.2.trans_lt hb1) hzero
      apply hnot_S
      intro k
      let g : ℝ → ℝ := fun y ↦
        ‖profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.1 (y : ℂ)‖ +
          ‖profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω.2.1 (y : ℂ)‖
      have hg_cont : ContinuousOn g (Set.Icc a b) :=
        (continuous_norm.comp_continuousOn
            ((hdiff₁.continuousOn.mono hK_dom).comp Complex.continuous_ofReal.continuousOn
              fun y hy ↦ ⟨y, hy, rfl⟩)).add
          (continuous_norm.comp_continuousOn
            ((hdiff₂.continuousOn.mono hK_dom).comp Complex.continuous_ofReal.continuousOn
              fun y hy ↦ ⟨y, hy, rfl⟩))
      have hgx : g x = 0 := by simp [g, hz₁, hz₂]
      choose j_r hj_r using fun r : ℕ ↦ exists_unitGridPt_abs_sub_le hx r
      have ht_x : Tendsto (fun r : ℕ ↦ unitGridPt a b r (j_r r)) atTop (nhds x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have ht0 : Tendsto (fun r : ℕ ↦ (b - a) * ((1 / 2 : ℝ) ^ r)) atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (b - a)
        obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht0).2 ε hε)
        refine ⟨R, fun r hr ↦ ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        refine (hj_r r).trans_lt (lt_of_eq_of_lt ?_ (hR r hr))
        rw [div_eq_mul_inv, ← inv_pow, one_div]
      have ht_g : Tendsto (fun r : ℕ ↦ g (unitGridPt a b r (j_r r))) atTop (nhds 0) := by
        rw [← hgx]
        exact (hg_cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨ht_x, Eventually.of_forall fun r ↦ unitGridPt_mem_Icc hab r (j_r r)⟩)
      obtain ⟨r, hr⟩ := ((tendsto_order.mp ht_g).2 (1 / ((k : ℝ) + 1)) (by positivity)).exists
      exact ⟨r, j_r r, hr⟩
    exact ae_forall_mem_Icc_unit_ne_zero_of_other hab hb1 hT hT₃ hae_T₃
  filter_upwards [ae_all_iff.mpr hseg] with ω hω x hx
  have hex : ∃ m : ℕ, -((m : ℝ) + 1) ≤ x ∧ x ≤ 1 - 1 / ((m : ℝ) + 2) := by
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (-x)
    obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    let m : ℕ := max m₁ m₂
    have h1 : -((m : ℝ) + 1) ≤ x := by
      have : (m₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left m₁ m₂)
      linarith
    have h2 : x ≤ 1 - 1 / ((m : ℝ) + 2) := by
      have hle : 1 / ((m : ℝ) + 2) ≤ 1 / ((m₂ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by linarith [show (m₂ : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr (le_max_right m₁ m₂)])
      linarith
    exact ⟨m, h1, h2⟩
  obtain ⟨m, hm1, hm2⟩ := hex
  exact hω m x ⟨hm1, hm2⟩

/-- Specialization of `ae_forall_lt_one_unit_ne_zero` to `canonicalTree unitWeight` under
`canonicalTreeMeasure`. -/
theorem ae_forall_lt_one_canonical_unit_ne_zero :
    ∀ᵐ ω ∂canonicalTreeMeasure, ∀ (x : ℝ), x < 1 →
      profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω (x : ℂ) ≠ 0 :=
  (canonicalTree_isDepthWeightedTreeProcess
    isBoundedWeight_unitWeight.pos).ae_forall_lt_one_unit_ne_zero

end UnitZeroFreeProof

end Papers.arxiv_2607_05366
