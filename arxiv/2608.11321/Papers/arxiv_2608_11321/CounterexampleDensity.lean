module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.CounterexampleMeasure
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Uniform CDF Grid Transfer and Neighborhood Bounds for `propRowsCounterModel`

Quantitative good-event construction and uniform `ε`-neighborhood density sandwiches for the
proportional-rows counterexample `propRowsCounterModel` (`arXiv:2608.11321v1`, Appendix A), proved
under standard Lean axioms:

* `measurableSet_isSymm_and_eigCountIn_eq`: measurability of symmetric eigenvalue-count events.
* `IsGoodCounterSample`, `exists_measurable_goodEvent_counterexample`, and
  `aas_counterexample_goodEvent`: measurable asymptotically almost sure good events combining
  eigenvalue-count matching, uniform CDF grid density transfer across all intervals
  simultaneously, cluster-label balance, and 1D coordinate alignment of any spectral embedding.
* `counterScaledCoord`, `coord_norm_sub_iff`, `card_epsNeighborhood_ge`,
  `card_epsNeighborhood_good_ge`, and `card_epsNeighborhood_le`: exact equivalence between
  `ε`-neighborhood membership and 1D `r`-intervals plus upper/lower neighborhood cardinality
  sandwiches.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_11321

/-! ### 1. Eigenvalue-Count Measurability, CDF Grid Transfer, and Good Event -/

lemma measurableSet_isSymm_and_eigCountIn_eq (n m : ℕ) {Λ : Set ℝ} (hΛ : MeasurableSet Λ) :
    MeasurableSet {M : Matrix (Fin n) (Fin n) ℝ | M.IsSymm ∧ eigCountIn M Λ = m} := by
  let H : Set (Matrix (Fin n) (Fin n) ℝ) := {M | M.IsHermitian}
  have hH_meas : MeasurableSet H := by
    have hEq : H = ⋂ v : Fin n, ⋂ w : Fin n, {M : Matrix (Fin n) (Fin n) ℝ | M w v = M v w} := by
      ext M
      simp only [H, Set.mem_ofPred_eq, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm,
        Set.mem_iInter]
      exact ⟨fun h v w ↦ congrFun (congrFun h v) w, fun h ↦ Matrix.ext h⟩
    rw [hEq]
    refine MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun w ↦ ?_
    exact measurableSet_eq_fun (Measurable.eval_matrix measurable_id)
      (Measurable.eval_matrix measurable_id)
  have hemb : MeasurableEmbedding (Subtype.val : H → Matrix (Fin n) (Fin n) ℝ) :=
    MeasurableEmbedding.subtype_coe hH_meas
  let ind : Fin n → H → ℕ := fun j M ↦ by
    classical
    exact if M.2.eigenvalues j ∈ Λ then 1 else 0
  have hind : ∀ j : Fin n, Measurable (ind j) := fun j ↦ by
    classical
    have hSj : MeasurableSet {M : H | M.2.eigenvalues j ∈ Λ} :=
      hΛ.preimage ((measurable_pi_apply j).comp (Matrix.measurable_eigenvalues (n := Fin n)
        (𝕜 := ℝ)))
    have heq : ind j = Set.indicator {M : H | M.2.eigenvalues j ∈ Λ} (fun _ ↦ 1) := by
      ext M; simp [ind, Set.indicator_apply]
    rw [heq]
    exact measurable_const.indicator hSj
  let f : H → ℕ := fun M ↦ ∑ j : Fin n, ind j M
  have hf : Measurable f := Finset.measurable_sum Finset.univ fun j _ ↦ hind j
  have hf_meas : MeasurableSet {M : H | f M = m} := (measurableSet_singleton m).preimage hf
  have himg : Subtype.val '' {M : H | f M = m} =
      {M : Matrix (Fin n) (Fin n) ℝ | M.IsSymm ∧ eigCountIn M Λ = m} := by
    ext M
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨M', hM'_H, hfM', rfl⟩
      have hM'_symm : M'.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM'_H
      refine ⟨hM'_symm, ?_⟩
      classical
      rw [eigCountIn_of_isSymm hM'_symm]
      have hcard : (Finset.univ.filter fun j : Fin n ↦
            (Matrix.isHermitian_iff_isSymm.mpr hM'_symm).eigenvalues j ∈ Λ).card =
          f ⟨M', hM'_H⟩ := by
        rw [Finset.card_filter]
      exact hcard.trans hfM'
    · rintro ⟨hM_symm, hcnt⟩
      have hM_H : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM_symm
      refine ⟨M, hM_H, ?_, rfl⟩
      classical
      rw [eigCountIn_of_isSymm hM_symm] at hcnt
      have hcard : f ⟨M, hM_H⟩ = (Finset.univ.filter fun j : Fin n ↦
          (Matrix.isHermitian_iff_isSymm.mpr hM_symm).eigenvalues j ∈ Λ).card := by
        rw [Finset.card_filter]
      exact hcard.trans hcnt
  rw [← himg]
  exact hemb.measurableSet_image.mpr hf_meas

private noncomputable def cdfGridPt (N k : ℕ) : ℝ :=
  2 / 3 + (k : ℝ) * ((4 / 3 : ℝ) / N)

private lemma cdf_grid_transfer {n N : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (Y : Fin n → ℝ) (hY : ∀ v, Y v ∈ Set.Icc (2 / 3 : ℝ) 2) {η_grid : ℝ} (hηg : 0 < η_grid)
    (hle : ∀ k : Fin (N + 1),
      |(empiricalCount Y (Set.Iic (cdfGridPt N k)) : ℝ) / n -
        rawIntervalMass (2 / 3) (cdfGridPt N k)| ≤ η_grid / 4)
    (hlt : ∀ k : Fin (N + 1),
      |(empiricalCount Y (Set.Iio (cdfGridPt N k)) : ℝ) / n -
        rawIntervalMass (2 / 3) (cdfGridPt N k)| ≤ η_grid / 4)
    (a b : ℝ) :
    rawIntervalMass (a + (4 / 3 : ℝ) / N) (b - (4 / 3 : ℝ) / N) - η_grid ≤
        (empiricalCount Y (Set.Icc a b) : ℝ) / n ∧
      (empiricalCount Y (Set.Icc a b) : ℝ) / n ≤
        rawIntervalMass (a - (4 / 3 : ℝ) / N) (b + (4 / 3 : ℝ) / N) + η_grid := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hN_pos : (0 : ℝ) < N := by positivity
  let w : ℝ := (4 / 3 : ℝ) / N
  have hw_pos : 0 < w := by positivity
  have hmass_two : rawIntervalMass (2 / 3) 2 = 1 := by
    rw [rawIntervalMass_def]; norm_num
  have hgridN : cdfGridPt N N = 2 := by
    dsimp only [cdfGridPt]; field_simp [hN_pos.ne']; norm_num
  have hbracket : ∀ {x : ℝ}, x ∈ Set.Icc (2 / 3 : ℝ) 2 →
      ∃ k : ℕ, k < N ∧ cdfGridPt N k ≤ x ∧ x ≤ cdfGridPt N (k + 1) := fun {x} hx ↦ by
    by_cases hx2 : x = 2
    · refine ⟨N - 1, by omega, ?_, ?_⟩
      · have hleN : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        dsimp only [cdfGridPt]
        have : ((N - 1 : ℕ) : ℝ) * ((4 / 3 : ℝ) / N) ≤ 4 / 3 := by
          calc ((N - 1 : ℕ) : ℝ) * ((4 / 3 : ℝ) / N)
              ≤ (N : ℝ) * ((4 / 3 : ℝ) / N) := mul_le_mul_of_nonneg_right hleN (by positivity)
            _ = 4 / 3 := by field_simp [hN_pos.ne']
        linarith
      · have hN1 : N - 1 + 1 = N := by omega
        rw [hN1, hgridN, hx2]
    · have hx_lt : x < 2 := lt_of_le_of_ne hx.2 hx2
      let k : ℕ := Nat.floor ((x - 2 / 3) / w)
      have harg_nn : 0 ≤ (x - 2 / 3) / w := div_nonneg (by linarith [hx.1]) hw_pos.le
      have harg_lt : (x - 2 / 3) / w < (N : ℝ) := by
        rw [div_lt_iff₀ hw_pos]
        have : (N : ℝ) * w = 4 / 3 := by dsimp only [w]; field_simp [hN_pos.ne']
        linarith [hx_lt]
      have hk_lt : k < N := by
        by_contra hle_k
        have h1 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hle_k
        linarith [Nat.floor_le harg_nn]
      refine ⟨k, hk_lt, ?_, ?_⟩
      · dsimp only [cdfGridPt]
        have := (le_div_iff₀ hw_pos).mp (Nat.floor_le harg_nn)
        linarith
      · dsimp only [cdfGridPt]
        have := (div_lt_iff₀ hw_pos).mp (Nat.lt_floor_add_one ((x - 2 / 3) / w))
        push_cast; linarith
  have hstep : ∀ k : ℕ, cdfGridPt N (k + 1) - cdfGridPt N k = w := fun k ↦ by
    dsimp only [cdfGridPt, w]; push_cast; ring
  have hle_sand : ∀ x : ℝ,
      rawIntervalMass (2 / 3) (x - w) - η_grid / 4 ≤ (empiricalCount Y (Set.Iic x) : ℝ) / n ∧
        (empiricalCount Y (Set.Iic x) : ℝ) / n ≤
          rawIntervalMass (2 / 3) (x + w) + η_grid / 4 := fun x ↦ by
    rcases lt_or_ge x (2 / 3 : ℝ) with hx_lo | hx_lo
    · have h0 : empiricalCount Y (Set.Iic x) = 0 := by
        classical rw [empiricalCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _; simp only [Set.mem_Iic, not_le]; linarith [(hY v).1]
      rw [h0, Nat.cast_zero, zero_div, rawIntervalMass_eq_zero_of_le (by linarith)]
      exact ⟨by linarith, add_nonneg (rawIntervalMass_nonneg _ _) (by positivity)⟩
    · rcases lt_or_ge 2 x with hx_hi | hx_hi
      · have h1 : empiricalCount Y (Set.Iic x) = n := by
          classical rw [empiricalCount_eq_card]
          have : (Finset.univ.filter fun v : Fin n ↦ Y v ∈ Set.Iic x) = Finset.univ := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iic, iff_true]
            exact (hY v).2.trans hx_hi.le
          rw [this, Finset.card_fin]
        rw [h1, div_self hn_pos.ne']
        have hmass_ge : 1 ≤ rawIntervalMass (2 / 3) (x + w) :=
          hmass_two ▸ rawIntervalMass_mono le_rfl (by linarith)
        exact ⟨by linarith [rawIntervalMass_le_one (2 / 3) (x - w)], by linarith⟩
      · obtain ⟨k, hk_lt, hkx, hxk1⟩ := hbracket ⟨hx_lo, hx_hi⟩
        have hlo_e : (empiricalCount Y (Set.Iic (cdfGridPt N k)) : ℝ) / n ≤
            (empiricalCount Y (Set.Iic x) : ℝ) / n := by
          gcongr; exact empiricalCount_mono Y (Set.Iic_subset_Iic.mpr hkx)
        have hhi_e : (empiricalCount Y (Set.Iic x) : ℝ) / n ≤
            (empiricalCount Y (Set.Iic (cdfGridPt N (k + 1))) : ℝ) / n := by
          gcongr; exact empiricalCount_mono Y (Set.Iic_subset_Iic.mpr hxk1)
        have hm1 : rawIntervalMass (2 / 3) (x - w) ≤ rawIntervalMass (2 / 3) (cdfGridPt N k) :=
          rawIntervalMass_mono le_rfl (by linarith [hstep k])
        have hm2 : rawIntervalMass (2 / 3) (cdfGridPt N (k + 1)) ≤
            rawIntervalMass (2 / 3) (x + w) :=
          rawIntervalMass_mono le_rfl (by linarith [hstep k])
        have b1 := abs_le.mp (hle ⟨k, by omega⟩)
        have b2 := abs_le.mp (hle ⟨k + 1, by omega⟩)
        exact ⟨by linarith, by linarith⟩
  have hlt_sand : ∀ x : ℝ,
      rawIntervalMass (2 / 3) (x - w) - η_grid / 4 ≤ (empiricalCount Y (Set.Iio x) : ℝ) / n ∧
        (empiricalCount Y (Set.Iio x) : ℝ) / n ≤
          rawIntervalMass (2 / 3) (x + w) + η_grid / 4 := fun x ↦ by
    rcases le_or_gt x (2 / 3 : ℝ) with hx_lo | hx_lo
    · have h0 : empiricalCount Y (Set.Iio x) = 0 := by
        classical rw [empiricalCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _; simp only [Set.mem_Iio, not_lt]; linarith [(hY v).1]
      rw [h0, Nat.cast_zero, zero_div, rawIntervalMass_eq_zero_of_le (by linarith)]
      exact ⟨by linarith, add_nonneg (rawIntervalMass_nonneg _ _) (by positivity)⟩
    · rcases lt_or_ge 2 x with hx_hi | hx_hi
      · have h1 : empiricalCount Y (Set.Iio x) = n := by
          classical rw [empiricalCount_eq_card]
          have : (Finset.univ.filter fun v : Fin n ↦ Y v ∈ Set.Iio x) = Finset.univ := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iio, iff_true]
            exact (hY v).2.trans_lt hx_hi
          rw [this, Finset.card_fin]
        rw [h1, div_self hn_pos.ne']
        have hmass_ge : 1 ≤ rawIntervalMass (2 / 3) (x + w) :=
          hmass_two ▸ rawIntervalMass_mono le_rfl (by linarith)
        exact ⟨by linarith [rawIntervalMass_le_one (2 / 3) (x - w)], by linarith⟩
      · obtain ⟨k, hk_lt, hkx, hxk1⟩ := hbracket ⟨hx_lo.le, hx_hi⟩
        have hlo_e : (empiricalCount Y (Set.Iio (cdfGridPt N k)) : ℝ) / n ≤
            (empiricalCount Y (Set.Iio x) : ℝ) / n := by
          gcongr; exact empiricalCount_mono Y (Set.Iio_subset_Iio hkx)
        have hhi_e : (empiricalCount Y (Set.Iio x) : ℝ) / n ≤
            (empiricalCount Y (Set.Iio (cdfGridPt N (k + 1))) : ℝ) / n := by
          gcongr; exact empiricalCount_mono Y (Set.Iio_subset_Iio hxk1)
        have hm1 : rawIntervalMass (2 / 3) (x - w) ≤ rawIntervalMass (2 / 3) (cdfGridPt N k) :=
          rawIntervalMass_mono le_rfl (by linarith [hstep k])
        have hm2 : rawIntervalMass (2 / 3) (cdfGridPt N (k + 1)) ≤
            rawIntervalMass (2 / 3) (x + w) :=
          rawIntervalMass_mono le_rfl (by linarith [hstep k])
        have b1 := abs_le.mp (hlt ⟨k, by omega⟩)
        have b2 := abs_le.mp (hlt ⟨k + 1, by omega⟩)
        exact ⟨by linarith, by linarith⟩
  rcases lt_or_ge b a with hba | hab
  · have h0 : empiricalCount Y (Set.Icc a b) = 0 := by
      classical rw [empiricalCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; simp only [Set.mem_Icc, not_and, not_le]; intro h; linarith
    rw [h0, Nat.cast_zero, zero_div, rawIntervalMass_eq_zero_of_le (by linarith)]
    exact ⟨by linarith, add_nonneg (rawIntervalMass_nonneg _ _) hηg.le⟩
  · have hsub : Set.Iio a ⊆ Set.Iic b := fun _ hx ↦ (Set.mem_Iio.mp hx).le.trans hab
    have hsdiff : Set.Icc a b = Set.Iic b \ Set.Iio a := by
      ext y; simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt]; tauto
    have hcnt : empiricalCount Y (Set.Icc a b) =
        empiricalCount Y (Set.Iic b) - empiricalCount Y (Set.Iio a) := by
      rw [hsdiff, empiricalCount_sdiff Y hsub]
    have hcnt_le : empiricalCount Y (Set.Iio a) ≤ empiricalCount Y (Set.Iic b) :=
      empiricalCount_mono Y hsub
    have hdiv : (empiricalCount Y (Set.Icc a b) : ℝ) / n =
        (empiricalCount Y (Set.Iic b) : ℝ) / n - (empiricalCount Y (Set.Iio a) : ℝ) / n := by
      rw [hcnt, Nat.cast_sub hcnt_le, sub_div]
    rw [hdiv]
    have hb_s := hle_sand b
    have ha_s := hlt_sand a
    constructor
    · rcases lt_or_ge (b - w) (a + w) with hgap | hgap
      · rw [rawIntervalMass_eq_zero_of_le hgap.le, ← hdiv]
        have hnn : 0 ≤ (empiricalCount Y (Set.Icc a b) : ℝ) / n := by positivity
        linarith
      · have hsub_m := rawIntervalMass_twoThirds_sub hgap
        change rawIntervalMass (a + w) (b - w) - η_grid ≤ _
        linarith
    · have hsub_m := rawIntervalMass_twoThirds_sub (by linarith : a - w ≤ b + w)
      change _ ≤ rawIntervalMass (a - w) (b + w) + η_grid
      linarith

/-- Good sample event on `propRowsCounterModel` combining spectral embedding alignment,
eigenvalue count `1`, cluster label balance, and uniform grid density transfer. -/
def IsGoodCounterSample {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    (N : ℕ) (η_coord η_grid η_bad : ℝ) (n : ℕ) (ω : Ω n) : Prop :=
  1 ≤ n ∧
  (S.A n ω).IsSymm ∧
  eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B_counter) = 1 ∧
  (∀ s : Fin 2, (((Finset.univ.filter fun v : Fin n ↦ S.label n v ω = s).card : ℝ) ≤
    (1 / 2 + η_grid) * n)) ∧
  (∀ a b : ℝ,
    rawIntervalMass (a + (4 / 3 : ℝ) / N) (b - (4 / 3 : ℝ) / N) - η_grid ≤
        (empiricalCount (fun v ↦ counterRawCoord (S.Z n ω v)) (Set.Icc a b) : ℝ) / n ∧
      (empiricalCount (fun v ↦ counterRawCoord (S.Z n ω v)) (Set.Icc a b) : ℝ) / n ≤
        rawIntervalMass (a - (4 / 3 : ℝ) / N) (b + (4 / 3 : ℝ) / N) + η_grid) ∧
  (∀ (hA : (S.A n ω).IsSymm) (V_hat : Fin n → EuclideanSpace ℝ (Fin 1)),
    IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B_counter) 1 V_hat →
    ∃ (s_sign : ℝ) (I_good : Finset (Fin n)),
      (s_sign = 1 ∨ s_sign = -1) ∧
      ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n ∧
      ∀ v ∈ I_good,
        |(√(n : ℝ) / alpha0) * s_sign * V_hat v 0 - counterRawCoord (S.Z n ω v)| ≤ η_coord)

lemma isGoodCounterSample_iff {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    (N : ℕ) (η_coord η_grid η_bad : ℝ) (n : ℕ) (ω : Ω n) :
    IsGoodCounterSample S N η_coord η_grid η_bad n ω ↔
      1 ≤ n ∧
      (S.A n ω).IsSymm ∧
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B_counter) = 1 ∧
      (∀ s : Fin 2, (((Finset.univ.filter fun v : Fin n ↦ S.label n v ω = s).card : ℝ) ≤
        (1 / 2 + η_grid) * n)) ∧
      (∀ a b : ℝ,
        rawIntervalMass (a + (4 / 3 : ℝ) / N) (b - (4 / 3 : ℝ) / N) - η_grid ≤
            (empiricalCount (fun v ↦ counterRawCoord (S.Z n ω v)) (Set.Icc a b) : ℝ) / n ∧
          (empiricalCount (fun v ↦ counterRawCoord (S.Z n ω v)) (Set.Icc a b) : ℝ) / n ≤
            rawIntervalMass (a - (4 / 3 : ℝ) / N) (b + (4 / 3 : ℝ) / N) + η_grid) ∧
      (∀ (hA : (S.A n ω).IsSymm) (V_hat : Fin n → EuclideanSpace ℝ (Fin 1)),
        IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B_counter) 1 V_hat →
        ∃ (s_sign : ℝ) (I_good : Finset (Fin n)),
          (s_sign = 1 ∨ s_sign = -1) ∧
          ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n ∧
          ∀ v ∈ I_good,
            |(√(n : ℝ) / alpha0) * s_sign * V_hat v 0 - counterRawCoord (S.Z n ω v)| ≤
              η_coord) := by
  rfl

private lemma measurableSet_scaleSet (c : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (scaleSet c B) := by
  by_cases hc : c = 0
  · subst hc
    rcases B.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · have : scaleSet 0 ∅ = ∅ := by ext x; simp
      rw [this]; exact MeasurableSet.empty
    · have : scaleSet 0 B = {0} := by
        ext x; simp only [mem_scaleSet_iff, zero_mul, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨y, hy, h.symm⟩⟩
      rw [this]; exact measurableSet_singleton 0
  · have : scaleSet c B = (fun x : ℝ ↦ c⁻¹ * x) ⁻¹' B := by
      ext x; simp only [mem_scaleSet_iff, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, h⟩ ↦ by rwa [← h, inv_mul_cancel_left₀ hc],
        fun hx ↦ ⟨c⁻¹ * x, hx, mul_inv_cancel_left₀ hc x⟩⟩
    rw [this]; exact hB.preimage (measurable_const.mul measurable_id)

private lemma aas_finset_iInter_meas {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ n, IsProbabilityMeasure (P n))
    (s : Finset ι) (E : ι → ∀ n, Set (Ω n))
    (hE_meas : ∀ i ∈ s, ∀ n, MeasurableSet (E i n))
    (hE_aas : ∀ i ∈ s, Aas P (E i)) :
    Aas P (fun n ↦ ⋂ i ∈ s, E i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      rw [aas_iff]
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      have := hP n; exact probReal_univ.symm
  | @insert a t ha ih =>
      have h_eq : (fun n ↦ ⋂ i ∈ insert a t, E i n) = fun n ↦ E a n ∩ ⋂ i ∈ t, E i n := by
        ext n ω; simp [Set.mem_iInter]
      rw [h_eq]
      have hEa := hE_aas a (Finset.mem_insert_self a t)
      have hEt := ih (fun i hi n ↦ hE_meas i (Finset.mem_insert_of_mem hi) n)
        (fun i hi ↦ hE_aas i (Finset.mem_insert_of_mem hi))
      have hmeas : ∀ n, MeasurableSet (⋂ i ∈ t, E i n) := fun n ↦
        MeasurableSet.biInter (Finset.countable_toSet t)
          fun i hi ↦ hE_meas i (Finset.mem_insert_of_mem hi) n
      exact @Aas.inter Ω _ P hP _ _ hEa hEt hmeas

private lemma measurable_empiricalCount_div {n : ℕ} {Ω : ℕ → Type*} [MeasurableSpace (Ω n)]
    {Z : Ω n → Fin n → propRowsCounterModel.X × Fin 2} (hZ : Measurable Z)
    {E : Set (propRowsCounterModel.X × Fin 2)} (hEm : MeasurableSet E) :
    Measurable fun ω : Ω n ↦ (empiricalCount (Z ω) E : ℝ) / n := by
  have hsum : (fun ω : Ω n ↦ (empiricalCount (Z ω) E : ℝ) / n) =
      fun ω ↦ (∑ v : Fin n, E.indicator (fun _ ↦ (1 : ℝ)) (Z ω v)) / n := by
    ext ω; rw [empiricalCount_eq_sum_indicator]
  rw [hsum]
  exact (Finset.measurable_sum Finset.univ fun v _ ↦
    (measurable_const.indicator hEm).comp ((measurable_pi_apply v).comp hZ)).div_const (n : ℝ)

lemma aas_empirical_ge {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    {E : Set (propRowsCounterModel.X × Fin 2)} (hEm : MeasurableSet E)
    {η : ℝ} (hη : 0 < η) :
    Aas S.prob fun n ↦ {ω : Ω n | propRowsCounterModel.latentClusterMeasure.real E - η ≤
      (empiricalCount (S.Z n ω) E : ℝ) / n} := by
  have : ∀ n, IsProbabilityMeasure (S.prob n) := S.instProb
  have htend := tendstoInProb_empiricalSet propRowsCounterModel S hEm
  rw [tendstoInProb_iff] at htend
  refine Aas.of_compl_tendsto_zero (fun n ↦
    measurableSet_Ici.preimage (measurable_empiricalCount_div (S.measurable_Z n) hEm)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htend η hη)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  refine Filter.Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
  exact le_abs.mpr (Or.inr (by linarith))

private lemma aas_of_abs_le_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ n, IsProbabilityMeasure (P n))
    {f : ∀ n, Ω n → ℝ} {L η : ℝ} (hη : 0 < η) (ht : TendstoInProb P f L)
    (hmeas : ∀ n, MeasurableSet {ω : Ω n | |f n ω - L| ≤ η}) :
    Aas P fun n ↦ {ω : Ω n | |f n ω - L| ≤ η} := by
  refine Aas.of_compl_tendsto_zero hmeas ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInProb_iff.mp ht η hη) (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  refine Filter.Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
  exact hω.le

theorem exists_measurable_goodEvent_counterexample {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (h_sparsity : IsSuperLogSparsity ρ)
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    (N : ℕ) (hN : 1 ≤ N) {η_coord η_grid η_bad η : ℝ}
    (hηc : 0 < η_coord) (hηg : 0 < η_grid) (hηb : 0 < η_bad) (hη : 0 < η) :
    ∃ G : ∀ n : ℕ, Set (Ω n),
      (∀ n : ℕ, MeasurableSet (G n)) ∧
      (∀ᶠ n : ℕ in atTop, 1 - η ≤ (S.prob n).real (G n)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ ω ∈ G n, IsGoodCounterSample S N η_coord η_grid η_bad n ω) := by
  have : ∀ n, IsProbabilityMeasure (S.prob n) := S.instProb
  let γ : ℝ := (alpha0 * η_coord / 2) * √η_bad
  have hγ : 0 < γ := mul_pos (by positivity [alpha0_pos]) (Real.sqrt_pos.mpr hηb)
  let η_scale : ℝ := (alpha0 * η_coord) / 4
  have hηs : 0 < η_scale := by positivity [alpha0_pos]
  let D := propRowsCounterModel.blockEigenData
  obtain ⟨Δ, hΔ, _, hgap⟩ := propRowsCounterModel.exists_spectral_gap
    zero_notMem_closure_B_counter propRowsCounterModel_spectralMeasure_frontier_B_counter
  let C_op : ℝ :=
    Real.sqrt 2 * Real.sqrt (propRowsCounterModel.spectralCount B_counter : ℝ) / Δ + 1
  have hC_op : 0 < C_op := by positivity
  let δ_op : ℝ := min Δ (γ / (3 * C_op))
  let δ_col : ℝ := γ / 3
  obtain ⟨r, f, G_spec, hf_range, _, hG_spec_meas, hG_spec_prob, hG_spec_ev⟩ :=
    D.eventually_prob_spectral_approx h_sparsity S zero_notMem_closure_B_counter
      (by positivity : 0 < δ_op) (by positivity : 0 < δ_col) (half_pos hη)
  let E_scale : ∀ n, Set (Ω n) := fun n ↦ {ω : Ω n |
    |√(n : ℝ) / ‖WithLp.toLp 2 (fun v ↦ counterRawCoord (S.Z n ω v))‖ - alpha0| ≤ η_scale}
  have hE_scale_meas : ∀ n, MeasurableSet (E_scale n) := fun n ↦ by
    have hnorm_eq : (fun ω : Ω n ↦
          ‖WithLp.toLp 2 (fun v : Fin n ↦ counterRawCoord (S.Z n ω v))‖) =
        fun ω ↦ Real.sqrt (∑ v : Fin n, (counterRawCoord (S.Z n ω v)) ^ 2) := by
      ext ω; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hmeas_norm : Measurable fun ω : Ω n ↦
        ‖WithLp.toLp 2 (fun v : Fin n ↦ counterRawCoord (S.Z n ω v))‖ := by
      rw [hnorm_eq]
      exact (Finset.measurable_sum Finset.univ fun v _ ↦
        (measurable_counterRawCoord.comp
          ((measurable_pi_apply v).comp (S.measurable_Z n))).pow_const 2).sqrt
    exact measurableSet_Iic.preimage
      (continuous_abs.measurable.comp ((measurable_const.div hmeas_norm).sub measurable_const))
  have hE_scale : Aas S.prob E_scale :=
    aas_of_abs_le_tendstoInProb this hηs (tendstoInProb_sqrt_n_inv_norm_counterRawCoord S)
      hE_scale_meas
  let L_s : Fin 2 → Set (propRowsCounterModel.X × Fin 2) := fun s ↦ {z | z.2 = s}
  have hL_meas : ∀ s : Fin 2, MeasurableSet (L_s s) := fun _ ↦
    measurableSet_eq_fun measurable_snd measurable_const
  let E_lab : Fin 2 → ∀ n, Set (Ω n) := fun s n ↦ {ω : Ω n |
    |(empiricalCount (S.Z n ω) (L_s s) : ℝ) / n - 1 / 2| ≤ η_grid}
  have hE_lab_meas : ∀ s ∈ (Finset.univ : Finset (Fin 2)), ∀ n, MeasurableSet (E_lab s n) :=
    fun s _ n ↦ measurableSet_Iic.preimage (continuous_abs.measurable.comp
      ((measurable_empiricalCount_div (S.measurable_Z n) (hL_meas s)).sub measurable_const))
  have hE_lab : ∀ s ∈ (Finset.univ : Finset (Fin 2)), Aas S.prob (E_lab s) := fun s _ ↦ by
    have ht := tendstoInProb_empiricalSet propRowsCounterModel S (hL_meas s)
    rw [tendstoInProb_iff, propRowsCounterModel_latentClusterMeasure_label s] at ht
    exact aas_of_abs_le_tendstoInProb this hηg (tendstoInProb_iff.mpr ht)
      (hE_lab_meas s (Finset.mem_univ s))
  let A_lab : ∀ n, Set (Ω n) := fun n ↦ ⋂ s ∈ (Finset.univ : Finset (Fin 2)), E_lab s n
  have hA_lab : Aas S.prob A_lab := aas_finset_iInter_meas this _ E_lab hE_lab_meas hE_lab
  have hA_lab_meas : ∀ n, MeasurableSet (A_lab n) := fun n ↦
    MeasurableSet.biInter (Finset.countable_toSet (Finset.univ : Finset (Fin 2)))
      fun s hs ↦ hE_lab_meas s hs n
  let G_set : Fin (N + 1) × Bool → Set (propRowsCounterModel.X × Fin 2) := fun p ↦
    if p.2 then {z | counterRawCoord z ≤ cdfGridPt N p.1}
    else {z | counterRawCoord z < cdfGridPt N p.1}
  have hG_meas : ∀ p : Fin (N + 1) × Bool, MeasurableSet (G_set p) := fun ⟨k, b⟩ ↦ by
    cases b
    · exact measurableSet_Iio.preimage measurable_counterRawCoord
    · exact measurableSet_Iic.preimage measurable_counterRawCoord
  let E_cdf : Fin (N + 1) × Bool → ∀ n, Set (Ω n) := fun p n ↦ {ω : Ω n |
    |(empiricalCount (S.Z n ω) (G_set p) : ℝ) / n -
      rawIntervalMass (2 / 3) (cdfGridPt N p.1)| ≤ η_grid / 4}
  have hE_cdf_meas : ∀ p ∈ (Finset.univ : Finset (Fin (N + 1) × Bool)),
      ∀ n, MeasurableSet (E_cdf p n) := fun p _ n ↦
    measurableSet_Iic.preimage (continuous_abs.measurable.comp
      ((measurable_empiricalCount_div (S.measurable_Z n) (hG_meas p)).sub measurable_const))
  have hE_cdf : ∀ p ∈ (Finset.univ : Finset (Fin (N + 1) × Bool)), Aas S.prob (E_cdf p) :=
    fun ⟨k, b⟩ _ ↦ by
      have ht := tendstoInProb_empiricalSet propRowsCounterModel S (hG_meas (k, b))
      have hreal : propRowsCounterModel.latentClusterMeasure.real (G_set (k, b)) =
          rawIntervalMass (2 / 3) (cdfGridPt N k) := by
        cases b
        · exact propRowsCounterModel_latentClusterMeasure_preimage_Iio _
        · exact propRowsCounterModel_latentClusterMeasure_preimage_Iic _
      rw [tendstoInProb_iff, hreal] at ht
      exact aas_of_abs_le_tendstoInProb this (by positivity) (tendstoInProb_iff.mpr ht)
        (hE_cdf_meas (k, b) (Finset.mem_univ _))
  let A_cdf : ∀ n, Set (Ω n) := fun n ↦
    ⋂ p ∈ (Finset.univ : Finset (Fin (N + 1) × Bool)), E_cdf p n
  have hA_cdf : Aas S.prob A_cdf := aas_finset_iInter_meas this _ E_cdf hE_cdf_meas hE_cdf
  have hA_cdf_meas : ∀ n, MeasurableSet (A_cdf n) := fun n ↦
    MeasurableSet.biInter (Finset.countable_toSet (Finset.univ : Finset (Fin (N + 1) × Bool)))
      fun p hp ↦ hE_cdf_meas p hp n
  let G : ∀ n, Set (Ω n) := fun n ↦ G_spec n ∩ E_scale n ∩ A_lab n ∩ A_cdf n
  have hG_meas_all : ∀ n, MeasurableSet (G n) := fun n ↦
    (((hG_spec_meas n).inter (hE_scale_meas n)).inter (hA_lab_meas n)).inter (hA_cdf_meas n)
  have hG_prob : ∀ᶠ n : ℕ in atTop, 1 - η ≤ (S.prob n).real (G n) := by
    have h1 := (hE_scale.compl_tendsto_zero hE_scale_meas).eventually
      (ge_mem_nhds (by positivity : 0 < η / 6))
    have h2 := (hA_lab.compl_tendsto_zero hA_lab_meas).eventually
      (ge_mem_nhds (by positivity : 0 < η / 6))
    have h3 := (hA_cdf.compl_tendsto_zero hA_cdf_meas).eventually
      (ge_mem_nhds (by positivity : 0 < η / 6))
    filter_upwards [hG_spec_prob, h1, h2, h3] with n hGs hEs hLa hCd
    have hc_spec : (S.prob n).real (G_spec n)ᶜ ≤ η / 2 := by
      rw [probReal_compl_eq_one_sub (hG_spec_meas n)]; linarith
    have hc_tot : (S.prob n).real (G n)ᶜ ≤ η := by
      have hset : (G n)ᶜ = (G_spec n)ᶜ ∪ (E_scale n)ᶜ ∪ (A_lab n)ᶜ ∪ (A_cdf n)ᶜ := by
        ext ω; simp [G, or_assoc]
      have hu1 := measureReal_union_le (μ := S.prob n)
        ((G_spec n)ᶜ ∪ (E_scale n)ᶜ ∪ (A_lab n)ᶜ) (A_cdf n)ᶜ
      have hu2 := measureReal_union_le (μ := S.prob n) ((G_spec n)ᶜ ∪ (E_scale n)ᶜ) (A_lab n)ᶜ
      have hu3 := measureReal_union_le (μ := S.prob n) (G_spec n)ᶜ (E_scale n)ᶜ
      rw [hset]; linarith
    rw [probReal_compl_eq_one_sub (hG_meas_all n)] at hc_tot; linarith
  refine ⟨G, hG_meas_all, hG_prob, ?_⟩
  filter_upwards [hG_spec_ev] with n ⟨hn1, hρn, _, hω_spec⟩ ω ⟨⟨⟨hωs, hScale⟩, hLab⟩, hCdf⟩
  obtain ⟨hAs, hfrob_half, hfrob_col, horth_col, hop_lt⟩ := hω_spec ω hωs
  have hnr_pos : 0 < (n : ℝ) * ρ n := mul_pos (by exact_mod_cast hn1) hρn
  have hsc_symm : (((n : ℝ) * ρ n)⁻¹ • S.A n ω).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      ((Matrix.isHermitian_iff_isSymm.mpr hAs).smul (IsSelfAdjoint.all ((n : ℝ) * ρ n)⁻¹))
  have hgram : ‖gramMatrix (D.evalMat f n (S.Z n ω)) - 1‖ ≤ 1 / 2 := by
    rw [← BlockEigenData.evalGramMat_def]; exact (l2_opNorm_le_frobeniusNorm _).trans hfrob_half
  have hop_Δ : ‖((n : ℝ) * ρ n)⁻¹ • S.A n ω -
      finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (S.Z n ω)))
        (fun i ↦ D.eigPair (f i))‖ < Δ :=
    lt_of_lt_of_le hop_lt (min_le_left _ _)
  have hCnt_B := D.deterministic_eigCountIn_eq f measurableSet_B_counter
    zero_notMem_closure_B_counter hf_range hgap (S.Z n ω) hsc_symm hgram hop_Δ
  have hCnt : eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B_counter) = 1 := by
    rw [← eigCountIn_smul_inv_eq_scaleSet hAs hnr_pos B_counter, hCnt_B,
      propRowsCounterModel_spectralCount_B_counter]
  have hn_pos : (0 : ℝ) < n := by positivity
  simp only [A_lab, A_cdf, Set.mem_iInter, Finset.mem_univ, true_implies, Set.mem_ofPred_eq,
    E_lab, E_cdf, E_scale] at hLab hCdf hScale
  refine ⟨hn1, hAs, hCnt, fun s ↦ ?_, fun a b ↦ ?_, fun hA V_hat hV ↦ ?_⟩
  · have hbd := (abs_le.mp (hLab s)).2
    have heq : (Finset.univ.filter fun v : Fin n ↦ S.label n v ω = s).card =
        empiricalCount (S.Z n ω) {z | z.2 = s} := by
      classical rw [empiricalCount_eq_card]; simp [BlockLatentSpaceSample.Z_apply]
    rw [heq]; exact (div_le_iff₀ hn_pos).mp (by linarith)
  · have hle_g : ∀ k : Fin (N + 1),
        |(empiricalCount (fun v ↦ counterRawCoord (S.Z n ω v))
            (Set.Iic (cdfGridPt N k)) : ℝ) / n -
          rawIntervalMass (2 / 3) (cdfGridPt N k)| ≤ η_grid / 4 := fun k ↦ by
      have heq : empiricalCount (fun v ↦ counterRawCoord (S.Z n ω v)) (Set.Iic (cdfGridPt N k)) =
          empiricalCount (S.Z n ω) (G_set (k, true)) := by
        classical simp only [empiricalCount_eq_card, G_set, ↓reduceIte]; rfl
      rw [heq]; exact hCdf (k, true)
    have hlt_g : ∀ k : Fin (N + 1),
        |(empiricalCount (fun v ↦ counterRawCoord (S.Z n ω v))
            (Set.Iio (cdfGridPt N k)) : ℝ) / n -
          rawIntervalMass (2 / 3) (cdfGridPt N k)| ≤ η_grid / 4 := fun k ↦ by
      have heq : empiricalCount (fun v ↦ counterRawCoord (S.Z n ω v)) (Set.Iio (cdfGridPt N k)) =
          empiricalCount (S.Z n ω) (G_set (k, false)) := by
        classical simp only [empiricalCount_eq_card, G_set, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [heq]; exact hCdf (k, false)
    exact cdf_grid_transfer hN hn1 (fun v ↦ counterRawCoord (S.Z n ω v))
      (fun v ↦ counterRawCoord_mem _) hηg hle_g hlt_g a b
  · obtain ⟨sgn, hsgn, hcol⟩ := propRowsCounterModel_sampleEigenMat_col
    let e_dim : Fin (propRowsCounterModel.spectralCount B_counter) ≃ Fin 1 :=
      finCongr propRowsCounterModel_spectralCount_B_counter
    let V_hat' : Fin n → EuclideanSpace ℝ (Fin (propRowsCounterModel.spectralCount B_counter)) :=
      fun v ↦ WithLp.toLp 2 fun j ↦ V_hat v (e_dim j)
    have he0 : e_dim counterIdx0 = 0 := Subsingleton.elim _ _
    have hV' := isSpectralEmbedding_congr hV e_dim
    obtain ⟨_, _, hmat, hrange, hframe⟩ := isSpectralEmbedding_to_orderedEigenframe hnr_pos hV'
    have hdist := D.deterministic_procrustes_le hn1 f measurableSet_B_counter
      zero_notMem_closure_B_counter hf_range hΔ hgap (S.Z n ω) hsc_symm hgram hop_Δ hrange
      hframe
    have hterm1 :
        (Real.sqrt 2 * Real.sqrt (propRowsCounterModel.spectralCount B_counter : ℝ) / Δ) *
          ‖((n : ℝ) * ρ n)⁻¹ • S.A n ω -
            finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (S.Z n ω)))
              (fun i ↦ D.eigPair (f i))‖ < γ / 3 := by
      have h1 : Real.sqrt 2 * Real.sqrt (propRowsCounterModel.spectralCount B_counter : ℝ) / Δ ≤
          C_op := by simp [C_op]
      have h2 : ‖((n : ℝ) * ρ n)⁻¹ • S.A n ω -
            finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (S.Z n ω)))
              (fun i ↦ D.eigPair (f i))‖ < γ / (3 * C_op) :=
        lt_of_lt_of_le hop_lt (min_le_right _ _)
      calc _ ≤ C_op * ‖((n : ℝ) * ρ n)⁻¹ • S.A n ω -
              finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (S.Z n ω)))
                (fun i ↦ D.eigPair (f i))‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < C_op * (γ / (3 * C_op)) := mul_lt_mul_of_pos_left h2 hC_op
        _ = γ / 3 := by field_simp [hC_op.ne']
    have hproc_lt : procrustesDist (hatPsiMat V_hat')
        (propRowsCounterModel.sampleEigenMat measurableSet_B_counter
          zero_notMem_closure_B_counter n (S.Z n ω)) < γ := by
      rw [hmat, MultiClusterModel.sampleEigenMat_def]
      dsimp only [D, δ_col] at hdist hfrob_col horth_col
      linarith
    obtain ⟨O, hO, hFrob⟩ := procrustesDist_lt_iff.mp hproc_lt
    have huniq : ∀ j : Fin (propRowsCounterModel.spectralCount B_counter), j = counterIdx0 :=
      fun j ↦ e_dim.injective (Subsingleton.elim _ _)
    let o : ℝ := O counterIdx0 counterIdx0
    have ho_sq : o ^ 2 = 1 := by
      have hOO := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ ℝ).mp hO) counterIdx0)
        counterIdx0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hOO
      rw [Finset.sum_eq_single counterIdx0 (fun j _ hj ↦ absurd (huniq j) hj)
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at hOO
      simpa only [sq] using hOO
    have ho : o = 1 ∨ o = -1 := sq_eq_one_iff.mp ho_sq
    let s_sign : ℝ := sgn * o
    have hs_sign : s_sign = 1 ∨ s_sign = -1 := by
      rcases hsgn with hs1 | hs1 <;> rcases ho with ho1 | ho1 <;> simp [s_sign, hs1, ho1]
    let I_good : Finset (Fin n) := by
      classical
      exact Finset.univ.filter fun v : Fin n ↦
        (√(n : ℝ) / alpha0) * |s_sign * V_hat v 0 - counterNormVec (S.Z n ω) v 0| ≤ η_coord / 2
    have hentry : ∀ v : Fin n,
        (hatPsiMat V_hat' * O - propRowsCounterModel.sampleEigenMat measurableSet_B_counter
          zero_notMem_closure_B_counter n (S.Z n ω)) v counterIdx0 =
        sgn * (s_sign * V_hat v 0 - counterNormVec (S.Z n ω) v 0) := fun v ↦ by
      simp only [Matrix.sub_apply, Matrix.mul_apply, hatPsiMat_apply, hcol hn1]
      rw [Finset.sum_eq_single counterIdx0 (fun j _ hj ↦ absurd (huniq j) hj)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      have hV'0 : V_hat' v counterIdx0 = V_hat v 0 := by simp [V_hat', he0]
      have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      dsimp only [s_sign, o]; rw [hV'0]
      linear_combination (o * V_hat v 0) * hsgn2.symm
    have hsum_sq_lt :
        ∑ v : Fin n, (s_sign * V_hat v 0 - counterNormVec (S.Z n ω) v 0) ^ 2 < γ ^ 2 := by
      have hsq_eq : ∀ v : Fin n,
          (s_sign * V_hat v 0 - counterNormVec (S.Z n ω) v 0) ^ 2 =
            ((hatPsiMat V_hat' * O - propRowsCounterModel.sampleEigenMat measurableSet_B_counter
              zero_notMem_closure_B_counter n (S.Z n ω)) v counterIdx0) ^ 2 := fun v ↦ by
        rw [hentry v, mul_pow]
        rcases hsgn with rfl | rfl <;> norm_num
      simp_rw [hsq_eq]
      have hle_frob :
          ∑ v : Fin n, ((hatPsiMat V_hat' * O - propRowsCounterModel.sampleEigenMat
              measurableSet_B_counter zero_notMem_closure_B_counter n (S.Z n ω))
              v counterIdx0) ^ 2 ≤
            frobeniusNormSq (hatPsiMat V_hat' * O - propRowsCounterModel.sampleEigenMat
              measurableSet_B_counter zero_notMem_closure_B_counter n (S.Z n ω)) := by
        rw [frobeniusNormSq_apply]
        exact Finset.sum_le_sum fun v _ ↦
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ counterIdx0)
      rw [← frobeniusNorm_sq] at hle_frob
      exact hle_frob.trans_lt (pow_lt_pow_left₀ hFrob (frobeniusNorm_nonneg _) (by decide))
    have hbad_le : ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n := by
      have hcoeff_pos : 0 < (alpha0 * η_coord / 2) ^ 2 / n := by positivity [alpha0_pos]
      have hterm : ∀ v ∈ Finset.univ \ I_good,
          (alpha0 * η_coord / 2) ^ 2 / n ≤
            (s_sign * V_hat v 0 - counterNormVec (S.Z n ω) v 0) ^ 2 := fun v hv ↦ by
        classical
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le,
          I_good] at hv
        have h1 : (alpha0 * η_coord / 2) / √(n : ℝ) <
            |s_sign * V_hat v 0 - counterNormVec (S.Z n ω) v 0| := by
          have hpos : 0 < √(n : ℝ) / alpha0 := by positivity [alpha0_pos]
          rw [mul_comm, ← div_lt_iff₀ hpos] at hv
          convert hv using 1
          field_simp [alpha0_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        have hsq := pow_lt_pow_left₀ h1 (by positivity [alpha0_pos]) (by decide : 2 ≠ 0)
        rw [div_pow, Real.sq_sqrt hn_pos.le, sq_abs] at hsq; exact hsq.le
      have hsum_bad : ((Finset.univ \ I_good).card : ℝ) * ((alpha0 * η_coord / 2) ^ 2 / n) ≤
          ∑ v ∈ Finset.univ \ I_good,
            (s_sign * V_hat v 0 - counterNormVec (S.Z n ω) v 0) ^ 2 := by
        simpa [nsmul_eq_mul] using Finset.sum_le_sum hterm
      have hsub_sum : ∑ v ∈ Finset.univ \ I_good,
            (s_sign * V_hat v 0 - counterNormVec (S.Z n ω) v 0) ^ 2 ≤
          ∑ v : Fin n, (s_sign * V_hat v 0 - counterNormVec (S.Z n ω) v 0) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun _ _ _ ↦ sq_nonneg _
      have hmul_lt : ((Finset.univ \ I_good).card : ℝ) * ((alpha0 * η_coord / 2) ^ 2 / n) <
          (η_bad * n) * ((alpha0 * η_coord / 2) ^ 2 / n) := by
        have hγ_eq : γ ^ 2 = (η_bad * n) * ((alpha0 * η_coord / 2) ^ 2 / n) := by
          dsimp only [γ]; rw [mul_pow, Real.sq_sqrt hηb.le]; field_simp [hn_pos.ne']
        exact ((hsum_bad.trans hsub_sum).trans_lt hsum_sq_lt).trans_eq hγ_eq
      exact (lt_of_mul_lt_mul_right hmul_lt hcoeff_pos.le).le
    refine ⟨s_sign, I_good, hs_sign, hbad_le, fun v hv ↦ ?_⟩
    classical
    have hv1 : (√(n : ℝ) / alpha0) * |s_sign * V_hat v 0 - counterNormVec (S.Z n ω) v 0| ≤
        η_coord / 2 := (Finset.mem_filter.mp hv).2
    have hnorm_pos : 0 < ‖WithLp.toLp 2 (fun w ↦ counterRawCoord (S.Z n ω w))‖ := by
      have hsq : 0 < ‖WithLp.toLp 2 (fun w ↦ counterRawCoord (S.Z n ω w))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine lt_of_lt_of_le (by simp [hn_pos] : (0 : ℝ) < ∑ _ : Fin n, (2 / 3 : ℝ) ^ 2)
          (Finset.sum_le_sum fun w _ ↦ ?_)
        rw [Real.norm_eq_abs, sq_abs]; nlinarith [(counterRawCoord_mem (S.Z n ω w)).1]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun w ↦ counterRawCoord (S.Z n ω w)))]
    have h2 : |(√(n : ℝ) / alpha0) * counterNormVec (S.Z n ω) v 0 - counterRawCoord (S.Z n ω v)| ≤
        η_coord / 2 := by
      have hraw_le : |counterRawCoord (S.Z n ω v)| ≤ 2 := by
        have hm := counterRawCoord_mem (S.Z n ω v)
        rw [abs_of_nonneg (by linarith [hm.1])]; exact hm.2
      have hfac : (√(n : ℝ) / alpha0) * counterNormVec (S.Z n ω) v 0 -
            counterRawCoord (S.Z n ω v) =
          ((√(n : ℝ) / ‖WithLp.toLp 2 (fun w ↦ counterRawCoord (S.Z n ω w))‖ - alpha0) /
            alpha0) * counterRawCoord (S.Z n ω v) := by
        simp only [counterNormVec_apply, normalizedCol_apply]
        field_simp [alpha0_pos.ne', hnorm_pos.ne']
      rw [hfac, abs_mul, abs_div, abs_of_pos alpha0_pos]
      calc (|√(n : ℝ) / ‖WithLp.toLp 2 (fun w ↦ counterRawCoord (S.Z n ω w))‖ - alpha0| /
              alpha0) * |counterRawCoord (S.Z n ω v)|
          ≤ (η_scale / alpha0) * 2 :=
            mul_le_mul (div_le_div_of_nonneg_right hScale alpha0_pos.le) hraw_le
              (abs_nonneg _) (div_nonneg hηs.le alpha0_pos.le)
        _ = η_coord / 2 := by dsimp only [η_scale]; field_simp [alpha0_pos.ne']; ring
    have htri : |(√(n : ℝ) / alpha0) * s_sign * V_hat v 0 - counterRawCoord (S.Z n ω v)| ≤
        |(√(n : ℝ) / alpha0) * s_sign * V_hat v 0 -
            (√(n : ℝ) / alpha0) * counterNormVec (S.Z n ω) v 0| +
          |(√(n : ℝ) / alpha0) * counterNormVec (S.Z n ω) v 0 -
            counterRawCoord (S.Z n ω v)| := abs_sub_le _ _ _
    have h1' : |(√(n : ℝ) / alpha0) * s_sign * V_hat v 0 -
        (√(n : ℝ) / alpha0) * counterNormVec (S.Z n ω) v 0| ≤ η_coord / 2 := by
      have hfac : (√(n : ℝ) / alpha0) * s_sign * V_hat v 0 -
            (√(n : ℝ) / alpha0) * counterNormVec (S.Z n ω) v 0 =
          (√(n : ℝ) / alpha0) * (s_sign * V_hat v 0 - counterNormVec (S.Z n ω) v 0) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity [alpha0_pos])]; exact hv1
    linarith

theorem aas_counterexample_goodEvent {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (h_sparsity : IsSuperLogSparsity ρ)
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    (N : ℕ) (hN : 1 ≤ N) {η_coord η_grid η_bad : ℝ}
    (hηc : 0 < η_coord) (hηg : 0 < η_grid) (hηb : 0 < η_bad) :
    Aas S.prob fun n ↦ {ω : Ω n | IsGoodCounterSample S N η_coord η_grid η_bad n ω} := by
  have : ∀ n, IsProbabilityMeasure (S.prob n) := S.instProb
  rw [aas_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨G, _, hGp, hGe⟩ := exists_measurable_goodEvent_counterexample h_sparsity S N hN
    hηc hηg hηb (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hGp.and hGe)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hGn, hsub⟩ := hN₀ n hn
  have hle : (S.prob n).real (G n) ≤
      (S.prob n).real {ω : Ω n | IsGoodCounterSample S N η_coord η_grid η_bad n ω} :=
    measureReal_mono fun ω hω ↦ hsub ω hω
  have hone :
      (S.prob n).real {ω : Ω n | IsGoodCounterSample S N η_coord η_grid η_bad n ω} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hone)]
  linarith

/-! ### 2. Scaled 1D Coordinate and `ε`-Neighborhood Cardinality Sandwiches -/

/-- Rescaled 1D coordinate `(√n / α₀) · s_sign · (V_hat v 0)` matching `counterRawCoord`. -/
noncomputable def counterScaledCoord (n : ℕ) (s_sign : ℝ)
    (V_hat : Fin n → EuclideanSpace ℝ (Fin 1)) (v : Fin n) : ℝ :=
  (√(n : ℝ) / alpha0) * s_sign * V_hat v 0

lemma counterScaledCoord_def (n : ℕ) (s_sign : ℝ)
    (V_hat : Fin n → EuclideanSpace ℝ (Fin 1)) :
    counterScaledCoord n s_sign V_hat =
      fun v ↦ (√(n : ℝ) / alpha0) * s_sign * V_hat v 0 := by rfl

@[simp]
lemma counterScaledCoord_apply (n : ℕ) (s_sign : ℝ)
    (V_hat : Fin n → EuclideanSpace ℝ (Fin 1)) (v : Fin n) :
    counterScaledCoord n s_sign V_hat v = (√(n : ℝ) / alpha0) * s_sign * V_hat v 0 := by rfl

lemma coord_norm_sub_iff {n : ℕ} (hn : 1 ≤ n) {s_sign : ℝ} (hs : s_sign = 1 ∨ s_sign = -1)
    (V_hat : Fin n → EuclideanSpace ℝ (Fin 1)) (c₁ : ℝ) (v w : Fin n) :
    ‖V_hat v - V_hat w‖ ≤ c₁ / √(n : ℝ) ↔
      |counterScaledCoord n s_sign V_hat v - counterScaledCoord n s_sign V_hat w| ≤
        c₁ / alpha0 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hnorm : ‖V_hat v - V_hat w‖ = |V_hat v 0 - V_hat w 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hs_abs : |s_sign| = 1 := by rcases hs with rfl | rfl <;> simp
  have hdiff : |counterScaledCoord n s_sign V_hat v - counterScaledCoord n s_sign V_hat w| =
      (√(n : ℝ) / alpha0) * |V_hat v 0 - V_hat w 0| := by
    simp only [counterScaledCoord_apply]
    rw [show (√(n : ℝ) / alpha0) * s_sign * V_hat v 0 -
        (√(n : ℝ) / alpha0) * s_sign * V_hat w 0 =
        ((√(n : ℝ) / alpha0) * s_sign) * (V_hat v 0 - V_hat w 0) by ring,
      abs_mul, abs_mul, abs_of_pos (div_pos hsqrt_pos alpha0_pos), hs_abs, mul_one]
  rw [hnorm, hdiff]
  have hscale_pos : 0 < √(n : ℝ) / alpha0 := div_pos hsqrt_pos alpha0_pos
  constructor <;> intro h
  · exact (mul_le_mul_of_nonneg_left h hscale_pos.le).trans_eq
      (by field_simp [hsqrt_pos.ne', alpha0_pos.ne'])
  · have hm := mul_le_mul_of_nonneg_left h (inv_pos.mpr hscale_pos).le
    rw [show (√(n : ℝ) / alpha0)⁻¹ * ((√(n : ℝ) / alpha0) * |V_hat v 0 - V_hat w 0|) =
          |V_hat v 0 - V_hat w 0| by field_simp [hsqrt_pos.ne', alpha0_pos.ne'],
        show (√(n : ℝ) / alpha0)⁻¹ * (c₁ / alpha0) = c₁ / √(n : ℝ) by
          field_simp [hsqrt_pos.ne', alpha0_pos.ne']] at hm
    exact hm

lemma card_epsNeighborhood_ge {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω}
    {N : ℕ} {η_coord η_grid η_bad : ℝ} {n : ℕ} {ω : Ω n}
    (hGood : IsGoodCounterSample S N η_coord η_grid η_bad n ω)
    {V_hat : Fin n → EuclideanSpace ℝ (Fin 1)}
    {s_sign : ℝ} (hs : s_sign = 1 ∨ s_sign = -1)
    {I_good : Finset (Fin n)} (hbad : ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n)
    (hcoord : ∀ v ∈ I_good, |counterScaledCoord n s_sign V_hat v -
      counterRawCoord (S.Z n ω v)| ≤ η_coord)
    (c₁ : ℝ) (c : Fin n) :
    (rawIntervalMass (counterScaledCoord n s_sign V_hat c - (c₁ / alpha0 - η_coord) +
        (4 / 3 : ℝ) / N)
      (counterScaledCoord n s_sign V_hat c + (c₁ / alpha0 - η_coord) - (4 / 3 : ℝ) / N) -
      η_grid - η_bad) * n ≤
      ((epsNeighborhood V_hat (c₁ / √(n : ℝ)) c).card : ℝ) := by
  classical
  have hn1 : 1 ≤ n := hGood.1
  have hn_pos : (0 : ℝ) < n := by positivity
  let u : ℝ := counterScaledCoord n s_sign V_hat c
  let ρ' : ℝ := c₁ / alpha0 - η_coord
  let A : Finset (Fin n) := Finset.univ.filter fun w ↦
    counterRawCoord (S.Z n ω w) ∈ Set.Icc (u - ρ') (u + ρ')
  have hsub : A ∩ I_good ⊆ epsNeighborhood V_hat (c₁ / √(n : ℝ)) c := by
    intro w hw
    rw [mem_epsNeighborhood, coord_norm_sub_iff hn1 hs]
    have hwA := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
    have h1 := abs_le.mp (hcoord w (Finset.mem_inter.mp hw).2)
    have h2 := Set.mem_Icc.mp hwA
    rw [abs_le]; constructor <;> linarith
  have hcard_AI : (A.card : ℝ) - ((Finset.univ \ I_good).card : ℝ) ≤ ((A ∩ I_good).card : ℝ) := by
    have h1 : A ⊆ (A ∩ I_good) ∪ (Finset.univ \ I_good) := fun w hw ↦ by
      by_cases hI : w ∈ I_good
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hI⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hI⟩)
    have hleR : (A.card : ℝ) ≤ ((A ∩ I_good).card : ℝ) + ((Finset.univ \ I_good).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    linarith
  have hgrid := (hGood.2.2.2.2.1 (u - ρ') (u + ρ')).1
  simp only [empiricalCount_eq_card] at hgrid
  have hA_ge : (rawIntervalMass (u - ρ' + (4 / 3 : ℝ) / N) (u + ρ' - (4 / 3 : ℝ) / N) - η_grid) *
      n ≤ (A.card : ℝ) := (le_div_iff₀ hn_pos).mp hgrid
  have hnb_ge :
      ((A ∩ I_good).card : ℝ) ≤ ((epsNeighborhood V_hat (c₁ / √(n : ℝ)) c).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

lemma card_epsNeighborhood_good_ge {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω}
    {N : ℕ} {η_coord η_grid η_bad : ℝ} {n : ℕ} {ω : Ω n}
    (hGood : IsGoodCounterSample S N η_coord η_grid η_bad n ω)
    {V_hat : Fin n → EuclideanSpace ℝ (Fin 1)}
    {s_sign : ℝ} (hs : s_sign = 1 ∨ s_sign = -1)
    {I_good : Finset (Fin n)} (hbad : ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n)
    (hcoord : ∀ v ∈ I_good, |counterScaledCoord n s_sign V_hat v -
      counterRawCoord (S.Z n ω v)| ≤ η_coord)
    (c₁ : ℝ) {v : Fin n} (hv : v ∈ I_good) :
    (rawIntervalMass (counterRawCoord (S.Z n ω v) - (c₁ / alpha0 - 2 * η_coord) +
        (4 / 3 : ℝ) / N)
      (counterRawCoord (S.Z n ω v) + (c₁ / alpha0 - 2 * η_coord) - (4 / 3 : ℝ) / N) -
      η_grid - η_bad) * n ≤
      ((epsNeighborhood V_hat (c₁ / √(n : ℝ)) v).card : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity [hGood.1]
  have hv_abs := abs_le.mp (hcoord v hv)
  have hmono : rawIntervalMass
        (counterRawCoord (S.Z n ω v) - (c₁ / alpha0 - 2 * η_coord) + (4 / 3 : ℝ) / N)
        (counterRawCoord (S.Z n ω v) + (c₁ / alpha0 - 2 * η_coord) - (4 / 3 : ℝ) / N) ≤
      rawIntervalMass
        (counterScaledCoord n s_sign V_hat v - (c₁ / alpha0 - η_coord) + (4 / 3 : ℝ) / N)
        (counterScaledCoord n s_sign V_hat v + (c₁ / alpha0 - η_coord) - (4 / 3 : ℝ) / N) :=
    rawIntervalMass_mono (by linarith) (by linarith)
  have hbase := card_epsNeighborhood_ge hGood hs hbad hcoord c₁ v
  nlinarith

lemma card_epsNeighborhood_le {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω}
    {N : ℕ} {η_coord η_grid η_bad : ℝ} {n : ℕ} {ω : Ω n}
    (hGood : IsGoodCounterSample S N η_coord η_grid η_bad n ω)
    {V_hat : Fin n → EuclideanSpace ℝ (Fin 1)}
    {s_sign : ℝ} (hs : s_sign = 1 ∨ s_sign = -1)
    {I_good : Finset (Fin n)} (hbad : ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n)
    (hcoord : ∀ v ∈ I_good, |counterScaledCoord n s_sign V_hat v -
      counterRawCoord (S.Z n ω v)| ≤ η_coord)
    (c₁ : ℝ) (c : Fin n) :
    ((epsNeighborhood V_hat (c₁ / √(n : ℝ)) c).card : ℝ) ≤
      (rawIntervalMass (counterScaledCoord n s_sign V_hat c - (c₁ / alpha0 + η_coord) -
          (4 / 3 : ℝ) / N)
        (counterScaledCoord n s_sign V_hat c + (c₁ / alpha0 + η_coord) + (4 / 3 : ℝ) / N) +
        η_grid + η_bad) * n := by
  classical
  have hn1 : 1 ≤ n := hGood.1
  have hn_pos : (0 : ℝ) < n := by positivity
  let u : ℝ := counterScaledCoord n s_sign V_hat c
  let ρ'' : ℝ := c₁ / alpha0 + η_coord
  let A : Finset (Fin n) := Finset.univ.filter fun w ↦
    counterRawCoord (S.Z n ω w) ∈ Set.Icc (u - ρ'') (u + ρ'')
  have hsub : epsNeighborhood V_hat (c₁ / √(n : ℝ)) c ⊆ A ∪ (Finset.univ \ I_good) := by
    intro w hw
    by_cases hwI : w ∈ I_good
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩)
      rw [mem_epsNeighborhood, coord_norm_sub_iff hn1 hs] at hw
      have h1 := abs_le.mp hw; have h2 := abs_le.mp (hcoord w hwI)
      exact ⟨by linarith, by linarith⟩
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwI⟩)
  have hcard_le : ((epsNeighborhood V_hat (c₁ / √(n : ℝ)) c).card : ℝ) ≤
      (A.card : ℝ) + ((Finset.univ \ I_good).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hgrid := (hGood.2.2.2.2.1 (u - ρ'') (u + ρ'')).2
  simp only [empiricalCount_eq_card] at hgrid
  have hA_le : (A.card : ℝ) ≤
      (rawIntervalMass (u - ρ'' - (4 / 3 : ℝ) / N) (u + ρ'' + (4 / 3 : ℝ) / N) + η_grid) * n :=
    (div_le_iff₀ hn_pos).mp hgrid
  linarith

end Papers.arxiv_2608_11321
