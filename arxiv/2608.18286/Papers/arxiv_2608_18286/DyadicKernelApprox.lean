module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Nik Stopar,
   Wolfgang Trutschnig, "How far are $d$-dimensional copulas with uniform $(d-1)$-marginals from
   (total) independence?", arXiv:2608.18286, https://arxiv.org/abs/2608.18286, DOI:
   https://doi.org/10.1016/j.spl.2026.110948. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18286.MarkovKernel

/-!
# Dyadic Grid Discretization and Piecewise-Constant Conditional Densities

This module constructs the dyadic cube partition of `[0, 1]^m`, hyperrectangle volume telescoping
identities along the last coordinate, and the piecewise-constant dyadic conditional density
approximations `approxDensity C v n` used in the existence proof for `(d - 1)`-Markov kernels of
linkage copulas in `arXiv:2608.18286`.

## Main declarations

* `Papers.arxiv_2608_18286.dyadicGridPt`, `Papers.arxiv_2608_18286.dyadicIvl`,
  `Papers.arxiv_2608_18286.dyadicBox`: dyadic rational grid points, half-open dyadic intervals,
  and `m`-dimensional dyadic boxes.
* `Papers.arxiv_2608_18286.hyperrectVol_snoc_add_coord`,
  `Papers.arxiv_2608_18286.hyperrectVol_snoc_mono_last`,
  `Papers.arxiv_2608_18286.hyperrectVol_snoc_zero_zero_eq`,
  `Papers.arxiv_2608_18286.sum_range_hyperrectVol_snoc`,
  `Papers.arxiv_2608_18286.sum_hyperrectVol_dyadicBox`: hyperrectangle volume additivity,
  monotonicity, and grid summation identities.
* `Papers.arxiv_2608_18286.approxDensity`, `Papers.arxiv_2608_18286.measurable_approxDensity`,
  `Papers.arxiv_2608_18286.approxDensity_mono`, `Papers.arxiv_2608_18286.approxDensity_bounds`,
  `Papers.arxiv_2608_18286.setIntegral_approxDensity_dyadic`: piecewise-constant dyadic
  approximations and their measurability, monotonicity, `[0, 1]`-bounds, and box integrals.

## Source correspondence

* Section 2 (`\label{sec:2}`, `manuscript.tex`): prerequisite
  dyadic disintegration estimates for existence of `(d - 1)`-Markov kernels.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_18286

/-! ### 1. Dyadic Rational Grid Points, Intervals, and Boxes -/

/-- The dyadic grid point `d / 2^n` in `unitInterval` for `d ≤ 2^n`. -/
def dyadicGridPt (n d : ℕ) (hd : d ≤ 2 ^ n) : unitInterval :=
  ⟨(d : ℝ) / (2 ^ n : ℝ), by positivity,
    (div_le_one (by positivity)).mpr (by exact_mod_cast hd)⟩

/-- Definitional unfolding of `dyadicGridPt`. -/
theorem dyadicGridPt_def (n d : ℕ) (hd : d ≤ 2 ^ n) :
    dyadicGridPt n d hd =
      ⟨(d : ℝ) / (2 ^ n : ℝ), by positivity,
        (div_le_one (by positivity)).mpr (by exact_mod_cast hd)⟩ :=
  (rfl)

/-- Real coercion of `dyadicGridPt n d hd`. -/
@[simp]
theorem coe_dyadicGridPt (n d : ℕ) (hd : d ≤ 2 ^ n) :
    (dyadicGridPt n d hd : ℝ) = (d : ℝ) / (2 ^ n : ℝ) :=
  (rfl)

/-- The `d`-th dyadic subinterval of `[0, 1]` at level `n`: `[0, 1 / 2^n]` for `d = 0` and
`(d / 2^n, (d + 1) / 2^n]` for `d > 0`. -/
def dyadicIvl (n d : ℕ) : Set ℝ :=
  if d = 0 then Set.Icc (0 : ℝ) (1 / (2 ^ n : ℝ))
  else Set.Ioc ((d : ℝ) / (2 ^ n : ℝ)) (((d + 1 : ℕ) : ℝ) / (2 ^ n : ℝ))

/-- Every dyadic subinterval `dyadicIvl n d` is measurable. -/
theorem measurableSet_dyadicIvl (n d : ℕ) : MeasurableSet (dyadicIvl n d) := by
  dsimp only [dyadicIvl]
  split_ifs <;> measurability

/-- Every point of `dyadicIvl n d` lies in `[d / 2^n, (d + 1) / 2^n]`. -/
theorem mem_dyadicIvl_bounds {n d : ℕ} {x : ℝ} (hx : x ∈ dyadicIvl n d) :
    (d : ℝ) / (2 ^ n : ℝ) ≤ x ∧ x ≤ ((d + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by
  dsimp only [dyadicIvl] at hx
  split_ifs at hx with hd0
  · subst hd0
    simpa using hx
  · exact ⟨hx.1.le, hx.2⟩

/-- Distinct dyadic subintervals at level `n` are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicIvl (n : ℕ) : Pairwise (Disjoint on dyadicIvl n) := by
  intro d₁ d₂ hne
  wlog hlt : d₁ < d₂ with H
  · exact (H n hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hb₁ := (mem_dyadicIvl_bounds hx₁).2
  have hd₂ : d₂ ≠ 0 := by omega
  dsimp only [dyadicIvl] at hx₂
  simp only [hd₂, ↓reduceIte] at hx₂
  have hle : ((d₁ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ (d₂ : ℝ) / (2 ^ n : ℝ) := by
    gcongr
    exact_mod_cast hlt
  linarith [hx₂.1]

/-- For `1 ≤ r ≤ 2^n`, the union of the first `r` dyadic subintervals at level `n` equals
`[0, r / 2^n]`. -/
theorem biUnion_dyadicIvl_Iic (n r : ℕ) (hr1 : 1 ≤ r) (_hr2 : r ≤ 2 ^ n) :
    (⋃ d ∈ Finset.range r, dyadicIvl n d) = Set.Icc (0 : ℝ) ((r : ℝ) / (2 ^ n : ℝ)) := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hdr, hx⟩
    have hb := mem_dyadicIvl_bounds hx
    refine ⟨le_trans (by positivity) hb.1, hb.2.trans ?_⟩
    gcongr
    exact_mod_cast hdr
  · rintro ⟨hx0, hxr⟩
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · refine ⟨0, by omega, ?_⟩
      simp [dyadicIvl]
    · have h2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hceil_pos : 1 ≤ Nat.ceil (x * (2 ^ n : ℝ)) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hxpos h2n)).ne'
      let d := Nat.ceil (x * (2 ^ n : ℝ)) - 1
      have hd_succ : d + 1 = Nat.ceil (x * (2 ^ n : ℝ)) := Nat.sub_add_cancel hceil_pos
      have hd_lt : d < r := by
        have hceil_le : Nat.ceil (x * (2 ^ n : ℝ)) ≤ r :=
          Nat.ceil_le.mpr ((le_div_iff₀ h2n).mp hxr)
        omega
      have hd_lo : (d : ℝ) / (2 ^ n : ℝ) < x := by
        rw [div_lt_iff₀ h2n]
        have hlt_ceil : (d : ℝ) < x * (2 ^ n : ℝ) := by
          by_contra hle; push Not at hle
          have := Nat.ceil_le.mpr hle
          omega
        exact hlt_ceil
      have hd_hi : x ≤ ((d + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by
        rw [le_div_iff₀ h2n, hd_succ]
        exact Nat.le_ceil _
      refine ⟨d, hd_lt, ?_⟩
      dsimp only [dyadicIvl]
      split_ifs with hd0
      · rw [hd0] at hd_hi
        exact ⟨hx0, by simpa using hd_hi⟩
      · exact ⟨hd_lo, hd_hi⟩

/-- Each dyadic subinterval inside `[0, 1]` has `unitUniformMeasure` length `(1 / 2) ^ n`. -/
theorem measureReal_dyadicIvl (n d : ℕ) (hd : d + 1 ≤ 2 ^ n) :
    unitUniformMeasure.real (dyadicIvl n d) = (1 / (2 : ℝ)) ^ n := by
  have h2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hi_le : ((d + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ 1 :=
    (div_le_one h2n).mpr (by exact_mod_cast hd)
  dsimp only [dyadicIvl]
  split_ifs with hd0
  · subst hd0
    have hmem : (1 / (2 ^ n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by simpa using hi_le⟩
    have hae : Set.Icc (0 : ℝ) (1 / (2 ^ n : ℝ)) =ᵐ[unitUniformMeasure]
        Set.Iic (1 / (2 ^ n : ℝ)) := by
      filter_upwards [ae_mem_Icc_unitUniformMeasure] with t ht
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht.1, h⟩⟩
    rw [measureReal_congr hae, measureReal_Iic_unitUniformMeasure_of_mem_Icc hmem]
    simp [one_div, inv_pow]
  · rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioc]
    have hinter : Set.Ioc ((d : ℝ) / (2 ^ n : ℝ)) (((d + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) ∩
        Set.Icc (0 : ℝ) 1 =
        Set.Ioc ((d : ℝ) / (2 ^ n : ℝ)) (((d + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) := by
      refine Set.inter_eq_left.mpr fun x hx ↦
        ⟨(by positivity : (0 : ℝ) ≤ (d : ℝ) / 2 ^ n).trans hx.1.le, hx.2.trans hi_le⟩
    rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal]
    · push_cast
      field_simp
      rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      ring
    · rw [sub_nonneg]
      gcongr
      norm_num

/-- The `m`-dimensional dyadic box `∏ i, dyadicIvl n (k i)`. -/
def dyadicBox (m n : ℕ) (k : Fin m → ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ (fun i ↦ dyadicIvl n (k i))

/-- Every `m`-dimensional dyadic box is measurable. -/
theorem measurableSet_dyadicBox (m n : ℕ) (k : Fin m → ℕ) :
    MeasurableSet (dyadicBox m n k) :=
  MeasurableSet.univ_pi fun i ↦ measurableSet_dyadicIvl n (k i)

/-- Every `m`-dimensional dyadic box inside `[0, 1]^m` has `unitCubeMeasure m` volume
`((1 / 2) ^ n) ^ m`. -/
theorem measureReal_dyadicBox (m n : ℕ) (k : Fin m → ℕ) (hk : ∀ i, k i < 2 ^ n) :
    (unitCubeMeasure m).real (dyadicBox m n k) = ((1 / (2 : ℝ)) ^ n) ^ m := by
  rw [measureReal_def, unitCubeMeasure_def, dyadicBox, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, measureReal_dyadicIvl n (k _) (hk _), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-! ### 2. Hyperrectangle Volume Additivity and Dyadic Grid Summation -/

private lemma sum_finset_split_last {m : ℕ} {G : Type*} [AddCommMonoid G]
    (k : Fin (m + 1)) (f : Finset (Fin (m + 1)) → G) :
    ∑ S : Finset (Fin (m + 1)), f S =
      ∑ T ∈ (Finset.univ.erase k).powerset, (f T + f (insert k T)) := by
  conv_lhs =>
    rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ k),
      Finset.sum_powerset_insert (Finset.notMem_erase k _), ← Finset.sum_add_distrib]

/-- Adjacent-box additivity of `hyperrectVol C` along coordinate `j.castSucc`. -/
theorem hyperrectVol_snoc_add_coord {m : ℕ} (C : MultivariateCopula (m + 1))
    (a b : Fin m → unitInterval) (j : Fin m) (t₀ t₁ t₂ v : unitInterval) :
    hyperrectVol C (Fin.snoc (Function.update a j t₀) 0) (Fin.snoc (Function.update b j t₁) v) +
      hyperrectVol C (Fin.snoc (Function.update a j t₁) 0) (Fin.snoc (Function.update b j t₂) v) =
      hyperrectVol C (Fin.snoc (Function.update a j t₀) 0)
        (Fin.snoc (Function.update b j t₂) v) := by
  rw [hyperrectVol_def, hyperrectVol_def, hyperrectVol_def,
    sum_finset_split_last j.castSucc, sum_finset_split_last j.castSucc,
    sum_finset_split_last j.castSucc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hjT : j.castSucc ∉ T := Finset.notMem_of_mem_powerset_of_notMem hT (Finset.notMem_erase _ _)
  have hne_last : j.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
  have hcard : (insert j.castSucc T).card = T.card + 1 := Finset.card_insert_of_notMem hjT
  have hv_same (x₁ x₂ y : unitInterval) :
      boxVertex (Fin.snoc (Function.update a j x₁) 0) (Fin.snoc (Function.update b j y) v) T =
        boxVertex (Fin.snoc (Function.update a j x₂) 0) (Fin.snoc (Function.update b j y) v) T := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · simp [boxVertex_apply, hne_last.symm]
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simp [boxVertex_apply, hjT]
      · simp [boxVertex_apply, hij]
  have hv_ins (x y₁ y₂ : unitInterval) :
      boxVertex (Fin.snoc (Function.update a j x) 0)
          (Fin.snoc (Function.update b j y₁) v) (insert j.castSucc T) =
        boxVertex (Fin.snoc (Function.update a j x) 0)
          (Fin.snoc (Function.update b j y₂) v) (insert j.castSucc T) := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · simp [boxVertex_apply, hne_last.symm]
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simp [boxVertex_apply]
      · simp [boxVertex_apply, hij]
  have hv_bridge :
      boxVertex (Fin.snoc (Function.update a j t₀) 0) (Fin.snoc (Function.update b j t₁) v) T =
        boxVertex (Fin.snoc (Function.update a j t₁) 0)
          (Fin.snoc (Function.update b j t₂) v) (insert j.castSucc T) := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · by_cases hl : Fin.last m ∈ T <;> simp [boxVertex_apply, hl, hne_last.symm]
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simp [boxVertex_apply, hjT]
      · by_cases hi : i.castSucc ∈ T <;> simp [boxVertex_apply, hij, hi]
  rw [hcard, pow_succ, hv_same t₁ t₀ t₂, hv_ins t₀ t₁ t₂, ← hv_bridge]
  ring

/-- Monotonicity of `hyperrectVol C (Fin.snoc a 0) (Fin.snoc b v)` in the last coordinate `v`. -/
theorem hyperrectVol_snoc_mono_last {m : ℕ} (C : MultivariateCopula (m + 1))
    (a b : Fin m → unitInterval) (hab : a ≤ b) {v₁ v₂ : unitInterval} (hv : v₁ ≤ v₂) :
    hyperrectVol C (Fin.snoc a 0) (Fin.snoc b v₁) ≤
      hyperrectVol C (Fin.snoc a 0) (Fin.snoc b v₂) := by
  have hdiff :
      hyperrectVol C (Fin.snoc a 0) (Fin.snoc b v₁) +
        hyperrectVol C (Fin.snoc a v₁) (Fin.snoc b v₂) =
        hyperrectVol C (Fin.snoc a 0) (Fin.snoc b v₂) := by
    rw [hyperrectVol_def, hyperrectVol_def, hyperrectVol_def,
      sum_finset_split_last (Fin.last m), sum_finset_split_last (Fin.last m),
      sum_finset_split_last (Fin.last m), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hlT : Fin.last m ∉ T :=
      Finset.notMem_of_mem_powerset_of_notMem hT (Finset.notMem_erase _ _)
    have hcard : (insert (Fin.last m) T).card = T.card + 1 := Finset.card_insert_of_notMem hlT
    have hv_same (x₁ x₂ y : unitInterval) :
        boxVertex (Fin.snoc a x₁) (Fin.snoc b y) T =
          boxVertex (Fin.snoc a x₂) (Fin.snoc b y) T := by
      ext k
      refine Fin.lastCases ?_ ?_ k
      · simp [boxVertex_apply, hlT]
      · intro i
        simp [boxVertex_apply]
    have hv_ins (x y₁ y₂ : unitInterval) :
        boxVertex (Fin.snoc a x) (Fin.snoc b y₁) (insert (Fin.last m) T) =
          boxVertex (Fin.snoc a x) (Fin.snoc b y₂) (insert (Fin.last m) T) := by
      ext k
      refine Fin.lastCases ?_ ?_ k
      · simp [boxVertex_apply]
      · intro i
        simp [boxVertex_apply]
    have hv_bridge :
        boxVertex (Fin.snoc a 0) (Fin.snoc b v₁) T =
          boxVertex (Fin.snoc a v₁) (Fin.snoc b v₂) (insert (Fin.last m) T) := by
      ext k
      refine Fin.lastCases ?_ ?_ k
      · simp [boxVertex_apply, hlT]
      · intro i
        by_cases hi : i.castSucc ∈ T <;> simp [boxVertex_apply, hi]
    rw [hcard, pow_succ, hv_same v₁ 0 v₂, hv_ins 0 v₁ v₂, ← hv_bridge]
    ring
  have hnonneg : 0 ≤ hyperrectVol C (Fin.snoc a v₁) (Fin.snoc b v₂) := by
    refine C.hyperrectVol_nonneg fun k ↦ ?_
    refine Fin.lastCases ?_ ?_ k
    · simpa using hv
    · intro i
      simpa using hab i
  linarith

/-- Hyperrectangle volume from `0` to `Fin.snoc u v` equals `C (Fin.snoc u v)`. -/
theorem hyperrectVol_snoc_zero_zero_eq {m : ℕ} (C : MultivariateCopula (m + 1))
    (u : Fin m → unitInterval) (v : unitInterval) :
    hyperrectVol C (Fin.snoc 0 0) (Fin.snoc u v) = C (Fin.snoc u v) := by
  rw [hyperrectVol_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin (m + 1))))]
  have h0 : (-1 : ℝ) ^ (∅ : Finset (Fin (m + 1))).card *
      C (boxVertex (Fin.snoc 0 0) (Fin.snoc u v) ∅) = C (Fin.snoc u v) := by
    simp
  rw [h0]
  have hrest : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin (m + 1))),
      (-1 : ℝ) ^ S.card * C (boxVertex (Fin.snoc 0 0) (Fin.snoc u v) S) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    obtain ⟨k, hkS⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
    have hzero : boxVertex (Fin.snoc 0 0) (Fin.snoc u v) S k = 0 := by
      simp only [boxVertex_apply, hkS, ↓reduceIte]
      refine Fin.lastCases ?_ ?_ k
      · simp
      · intro i
        simp
    rw [C.map_eq_zero_of_apply_eq_zero hzero, mul_zero]
  rw [hrest, add_zero]

/-- Telescoping sum of `hyperrectVol` across `d` dyadic slices along coordinate `j`. -/
theorem sum_range_hyperrectVol_snoc {m n : ℕ} (C : MultivariateCopula (m + 1))
    (a b : Fin m → unitInterval) (j : Fin m) (d : ℕ) (hd : d ≤ 2 ^ n) (v : unitInterval) :
    ∑ i ∈ Finset.range d,
      hyperrectVol C
        (Fin.snoc (Function.update a j (dyadicGridPt n (min i (2 ^ n)) (min_le_right _ _))) 0)
        (Fin.snoc
          (Function.update b j (dyadicGridPt n (min (i + 1) (2 ^ n)) (min_le_right _ _))) v) =
      hyperrectVol C
        (Fin.snoc (Function.update a j (0 : unitInterval)) (0 : unitInterval))
        (Fin.snoc (Function.update b j (dyadicGridPt n d hd)) v) := by
  induction d with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have h0 : dyadicGridPt n 0 hd = 0 := by ext; simp [dyadicGridPt]
    rw [h0]
    have hzero_coord :
        (Fin.snoc (α := fun _ ↦ unitInterval) (Function.update a j 0) 0) j.castSucc =
          (Fin.snoc (α := fun _ ↦ unitInterval) (Function.update b j 0) v) j.castSucc := by simp
    exact (hyperrectVol_eq_zero_of_eq
      (fun w : Fin (m + 1) → unitInterval ↦ (C w : ℝ)) hzero_coord).symm
  | succ d ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hd)]
    have hmin1 : min d (2 ^ n) = d := Nat.min_eq_left (Nat.le_of_succ_le hd)
    have hmin2 : min (d + 1) (2 ^ n) = d + 1 := Nat.min_eq_left hd
    simp only [hmin1, hmin2]
    have hadd := hyperrectVol_snoc_add_coord C a b j 0
      (dyadicGridPt n d (Nat.le_of_succ_le hd)) (dyadicGridPt n (d + 1) hd) v
    exact hadd

/-- Summing `hyperrectVol` over all dyadic subboxes in `∏ i, [0, r i / 2^n]` recovers
`C (Fin.snoc (fun i ↦ r i / 2^n) v)`. -/
theorem sum_hyperrectVol_dyadicBox {m n : ℕ} (C : MultivariateCopula (m + 1))
    (r : Fin m → ℕ) (hr : ∀ i, r i ≤ 2 ^ n) (v : unitInterval) :
    ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (r i)),
      hyperrectVol C
        (Fin.snoc (fun i ↦ if hk : k i < 2 ^ n then dyadicGridPt n (k i) hk.le else 0) 0)
        (Fin.snoc (fun i ↦ if hk : k i < 2 ^ n then dyadicGridPt n (k i + 1) hk else 1) v) =
      C (Fin.snoc (fun i ↦ dyadicGridPt n (r i) (hr i)) v) := by
  let cellLo (k : Fin m → ℕ) : Fin m → unitInterval :=
    fun i ↦ if hk : k i < 2 ^ n then dyadicGridPt n (k i) hk.le else 0
  let cellHi (k : Fin m → ℕ) : Fin m → unitInterval :=
    fun i ↦ if hk : k i < 2 ^ n then dyadicGridPt n (k i + 1) hk else 1
  suffices hstep : ∀ s : ℕ, s ≤ m →
      ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ if i.val < s then Finset.range (r i) else {0}),
        hyperrectVol C
          (Fin.snoc (fun i ↦ if i.val < s then cellLo k i else 0) 0)
          (Fin.snoc (fun i ↦ if i.val < s then cellHi k i else dyadicGridPt n (r i) (hr i)) v) =
        C (Fin.snoc (fun i ↦ dyadicGridPt n (r i) (hr i)) v) by
    have hm := hstep m le_rfl
    have hset : Fintype.piFinset (fun i : Fin m ↦ if i.val < m then Finset.range (r i) else {0}) =
        Fintype.piFinset (fun i : Fin m ↦ Finset.range (r i)) := by
      ext k
      simp
    rw [hset] at hm
    convert hm using 2 with k
    simp only [Fin.isLt, ↓reduceIte, cellLo, cellHi]
  intro s hs
  induction s with
  | zero =>
    have huniv : Fintype.piFinset
        (fun i : Fin m ↦ if i.val < 0 then Finset.range (r i) else {0}) = {0} := by
      ext k
      simp only [Fintype.mem_piFinset, Nat.not_lt_zero, ↓reduceIte, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ h i, fun h i ↦ by simp [h]⟩
    rw [huniv, Finset.sum_singleton]
    have hlo0 : (fun _ : Fin m ↦ if False then cellLo 0 ‹_› else (0 : unitInterval)) = 0 := rfl
    have hhi0 :
        (fun i : Fin m ↦ if False then cellHi 0 i else dyadicGridPt n (r i) (hr i)) =
          fun i ↦ dyadicGridPt n (r i) (hr i) := rfl
    simp only [Nat.not_lt_zero, hlo0, hhi0]
    exact hyperrectVol_snoc_zero_zero_eq C (fun i ↦ dyadicGridPt n (r i) (hr i)) v
  | succ s ih =>
    let j : Fin m := ⟨s, hs⟩
    let S_prev := Fintype.piFinset (fun i : Fin m ↦ if i.val < s then Finset.range (r i) else {0})
    let S_curr := Fintype.piFinset
      (fun i : Fin m ↦ if i.val < s + 1 then Finset.range (r i) else {0})
    have hbij : ∑ k ∈ S_curr,
        hyperrectVol C
          (Fin.snoc (fun i ↦ if i.val < s + 1 then cellLo k i else 0) 0)
          (Fin.snoc (fun i ↦ if i.val < s + 1 then cellHi k i
            else dyadicGridPt n (r i) (hr i)) v) =
        ∑ p ∈ S_prev ×ˢ Finset.range (r j),
          hyperrectVol C
            (Fin.snoc (fun i ↦ if i.val < s + 1 then cellLo (Function.update p.1 j p.2) i else 0) 0)
            (Fin.snoc (fun i ↦ if i.val < s + 1 then cellHi (Function.update p.1 j p.2) i
              else dyadicGridPt n (r i) (hr i)) v) := by
      refine (Finset.sum_bij (fun (p : (Fin m → ℕ) × ℕ) _ ↦ Function.update p.1 j p.2)
        ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Fintype.mem_piFinset] at hp1 ⊢
        intro i
        rcases eq_or_ne i j with rfl | hij
        · simpa [j] using hp2
        · have hlt_iff : i.val < s ↔ i.val < s + 1 := by
            have : i.val ≠ s := fun h ↦ hij (Fin.ext h)
            omega
          simpa [hij, hlt_iff] using hp1 i
      · intro p₁ hp₁ p₂ hp₂ hupd
        ext i
        · rcases eq_or_ne i j with rfl | hij
          · have h1 := Fintype.mem_piFinset.mp (Finset.mem_product.mp hp₁).1 j
            have h2 := Fintype.mem_piFinset.mp (Finset.mem_product.mp hp₂).1 j
            simp only [j, lt_self_iff_false, ↓reduceIte, Finset.mem_singleton] at h1 h2
            rw [h1, h2]
          · simpa [hij] using congrFun hupd i
        · simpa using congrFun hupd j
      · intro k hk
        refine ⟨(Function.update k j 0, k j), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Fintype.mem_piFinset] at hk ⊢
          intro i
          rcases eq_or_ne i j with rfl | hij
          · simp [j]
          · have hlt_iff : i.val < s ↔ i.val < s + 1 := by
              have : i.val ≠ s := fun h ↦ hij (Fin.ext h)
              omega
            simpa [hij, hlt_iff] using hk i
        · have hkj := Fintype.mem_piFinset.mp hk j
          simpa [j] using hkj
        · simp
    rw [hbij, Finset.sum_product, ← ih (Nat.le_of_succ_le hs)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let a : Fin m → unitInterval := fun i ↦ if i.val < s then cellLo k i else 0
    let b : Fin m → unitInterval :=
      fun i ↦ if i.val < s then cellHi k i else dyadicGridPt n (r i) (hr i)
    have hinner : ∀ (d : ℕ) (hd : d ∈ Finset.range (r j)),
        hyperrectVol C
          (Fin.snoc (fun i ↦ if i.val < s + 1 then cellLo (Function.update k j d) i else 0) 0)
          (Fin.snoc (fun i ↦ if i.val < s + 1 then cellHi (Function.update k j d) i
            else dyadicGridPt n (r i) (hr i)) v) =
        hyperrectVol C
          (Fin.snoc (Function.update a j
            (dyadicGridPt n (min d (2 ^ n)) (min_le_right _ _))) 0)
          (Fin.snoc (Function.update b j
            (dyadicGridPt n (min (d + 1) (2 ^ n)) (min_le_right _ _))) v) := by
      intro d hd
      have hd_lt : d < 2 ^ n := (Finset.mem_range.mp hd).trans_le (hr j)
      have hmin1 : min d (2 ^ n) = d := Nat.min_eq_left hd_lt.le
      have hmin2 : min (d + 1) (2 ^ n) = d + 1 := Nat.min_eq_left hd_lt
      simp only [hmin1, hmin2]
      congr 2
      · ext i
        rcases eq_or_ne i j with rfl | hij
        · simp [j, cellLo, hd_lt]
        · have hlt_iff : i.val < s + 1 ↔ i.val < s := by
            have : i.val ≠ s := fun h ↦ hij (Fin.ext h)
            omega
          simp [a, hij, hlt_iff, cellLo]
      · ext i
        rcases eq_or_ne i j with rfl | hij
        · simp [j, cellHi, hd_lt]
        · have hlt_iff : i.val < s + 1 ↔ i.val < s := by
            have : i.val ≠ s := fun h ↦ hij (Fin.ext h)
            omega
          simp [b, hij, hlt_iff, cellHi]
    rw [Finset.sum_congr rfl hinner, sum_range_hyperrectVol_snoc C a b j (r j) (hr j) v]
    congr 2
    · ext i
      rcases eq_or_ne i j with rfl | hij
      · simp [a, j]
      · simp [a, hij]
    · ext i
      rcases eq_or_ne i j with rfl | hij
      · simp [b, j]
      · simp [b, hij]

/-! ### 3. Dyadic Piecewise-Constant Conditional Density Approximations -/

/-- Level-`n` dyadic piecewise-constant conditional density approximation for `C` at slice `v`. -/
def approxDensity {m : ℕ} (C : MultivariateCopula (m + 1)) (v : unitInterval)
    (n : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m → Fin (2 ^ n),
    (dyadicBox m n (fun i ↦ (k i).1)).indicator
      (fun _ ↦ ((2 : ℝ) ^ n) ^ m *
        hyperrectVol C
          (Fin.snoc (fun i ↦ dyadicGridPt n (k i).1 (k i).2.le) 0)
          (Fin.snoc (fun i ↦ dyadicGridPt n ((k i).1 + 1) (k i).2) v)) x

/-- Definitional unfolding of `approxDensity`. -/
theorem approxDensity_def {m : ℕ} (C : MultivariateCopula (m + 1)) (v : unitInterval)
    (n : ℕ) (x : Fin m → ℝ) :
    approxDensity C v n x =
      ∑ k : Fin m → Fin (2 ^ n),
        (dyadicBox m n (fun i ↦ (k i).1)).indicator
          (fun _ ↦ ((2 : ℝ) ^ n) ^ m *
            hyperrectVol C
              (Fin.snoc (fun i ↦ dyadicGridPt n (k i).1 (k i).2.le) 0)
              (Fin.snoc (fun i ↦ dyadicGridPt n ((k i).1 + 1) (k i).2) v)) x :=
  (rfl)

/-- Every dyadic approximation `approxDensity C v n` is measurable. -/
theorem measurable_approxDensity {m : ℕ} (C : MultivariateCopula (m + 1))
    (v : unitInterval) (n : ℕ) : Measurable (approxDensity C v n) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦
    measurable_const.indicator (measurableSet_dyadicBox m n _)

/-- `approxDensity C v n x` is monotone nondecreasing in `v : unitInterval`. -/
theorem approxDensity_mono {m : ℕ} (C : MultivariateCopula (m + 1))
    {v₁ v₂ : unitInterval} (hv : v₁ ≤ v₂) (n : ℕ) (x : Fin m → ℝ) :
    approxDensity C v₁ n x ≤ approxDensity C v₂ n x := by
  dsimp only [approxDensity]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine Set.indicator_le_indicator' fun _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine hyperrectVol_snoc_mono_last C _ _ (fun i ↦ ?_) hv
  change (dyadicGridPt n (k i).1 (k i).2.le : ℝ) ≤
    (dyadicGridPt n ((k i).1 + 1) (k i).2 : ℝ)
  rw [coe_dyadicGridPt, coe_dyadicGridPt]
  gcongr
  omega

/-- For any linkage copula `C`, `approxDensity C v n x` takes values in `[0, 1]`. -/
theorem approxDensity_bounds {m : ℕ} {C : MultivariateCopula (m + 1)} (hC : IsLinkageCopula C)
    (v : unitInterval) (n : ℕ) (x : Fin m → ℝ) :
    0 ≤ approxDensity C v n x ∧ approxDensity C v n x ≤ 1 := by
  by_cases hex : ∃ k : Fin m → Fin (2 ^ n), x ∈ dyadicBox m n (fun i ↦ (k i).1)
  · obtain ⟨k₀, hk₀⟩ := hex
    have hsum : approxDensity C v n x =
        ((2 : ℝ) ^ n) ^ m *
          hyperrectVol C
            (Fin.snoc (fun i ↦ dyadicGridPt n (k₀ i).1 (k₀ i).2.le) 0)
            (Fin.snoc (fun i ↦ dyadicGridPt n ((k₀ i).1 + 1) (k₀ i).2) v) := by
      dsimp only [approxDensity]
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hkne
        have hnot : x ∉ dyadicBox m n (fun i ↦ (k i).1) := by
          intro hxk
          apply hkne
          ext i
          by_contra hne
          exact Set.disjoint_left.mp (pairwiseDisjoint_dyadicIvl n (hne : (k i).1 ≠ (k₀ i).1))
            (hxk i trivial) (hk₀ i trivial)
        simp [hnot]
      · intro hnot; exact (hnot (Finset.mem_univ k₀)).elim
    rw [hsum]
    let a : Fin m → unitInterval := fun i ↦ dyadicGridPt n (k₀ i).1 (k₀ i).2.le
    let b : Fin m → unitInterval := fun i ↦ dyadicGridPt n ((k₀ i).1 + 1) (k₀ i).2
    have hab : a ≤ b := fun i ↦ by
      change (dyadicGridPt n (k₀ i).1 (k₀ i).2.le : ℝ) ≤
        (dyadicGridPt n ((k₀ i).1 + 1) (k₀ i).2 : ℝ)
      rw [coe_dyadicGridPt, coe_dyadicGridPt]
      gcongr
      omega
    have hnonneg : 0 ≤ hyperrectVol C (Fin.snoc a 0) (Fin.snoc b v) := by
      refine C.hyperrectVol_nonneg fun l ↦ ?_
      refine Fin.lastCases ?_ ?_ l
      · simp
      · intro i; simpa using hab i
    have hle1 : hyperrectVol C (Fin.snoc a 0) (Fin.snoc b v) ≤
        hyperrectVol C (Fin.snoc a 0) (Fin.snoc b 1) :=
      hyperrectVol_snoc_mono_last C a b hab v.2.2
    have hindep : hyperrectVol C (Fin.snoc a 0) (Fin.snoc b 1) = ((1 / (2 : ℝ)) ^ n) ^ m := by
      rw [isLinkageCopula_def] at hC
      have hfun : (fun u : Fin m → unitInterval ↦ (C (Fin.snoc u 1) : ℝ)) =
          fun u ↦ ((MultivariateCopula.indep m) u : ℝ) := by
        ext u
        rw [← MultivariateCopula.marginalLast_apply, hC]
      rw [C.hyperrectVol_snoc_zero_one a b, hfun, MultivariateCopula.hyperrectVol_indep]
      have hdiff (i : Fin m) : (b i : ℝ) - (a i : ℝ) = (1 / (2 : ℝ)) ^ n := by
        dsimp only [a, b, dyadicGridPt]
        push_cast
        field_simp
        rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
        ring
      simp [hdiff]
    refine ⟨mul_nonneg (by positivity) hnonneg, ?_⟩
    calc ((2 : ℝ) ^ n) ^ m * hyperrectVol C (Fin.snoc a 0) (Fin.snoc b v)
        ≤ ((2 : ℝ) ^ n) ^ m * (((1 / (2 : ℝ)) ^ n) ^ m) :=
          mul_le_mul_of_nonneg_left (hle1.trans_eq hindep) (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          have : (2 : ℝ) ^ n * ((1 / (2 : ℝ)) ^ n) = 1 := by
            rw [← mul_pow]
            norm_num
          rw [this, one_pow]
  · push Not at hex
    have hzero : approxDensity C v n x = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hex k]
    rw [hzero]
    exact ⟨le_rfl, zero_le_one⟩

/-- For `n₀ ≤ n`, integrating `approxDensity C v n` over any level-`n₀` dyadic sublevel box
`∏ i, (-∞, r₀ i / 2^{n₀}]` recovers `C (Fin.snoc (fun i ↦ r₀ i / 2^{n₀}) v)`. -/
theorem setIntegral_approxDensity_dyadic {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : IsLinkageCopula C) (v : unitInterval) {n₀ n : ℕ} (hn : n₀ ≤ n) (r₀ : Fin m → ℕ)
    (hr₀1 : ∀ i, 1 ≤ r₀ i) (hr₀2 : ∀ i, r₀ i ≤ 2 ^ n₀) :
    (∫ x in Set.pi Set.univ
        (fun i ↦ Set.Iic (dyadicGridPt n₀ (r₀ i) (hr₀2 i) : ℝ)),
      approxDensity C v n x ∂(unitCubeMeasure m)) =
      C (Fin.snoc (fun i ↦ dyadicGridPt n₀ (r₀ i) (hr₀2 i)) v) := by
  let r : Fin m → ℕ := fun i ↦ r₀ i * 2 ^ (n - n₀)
  have hr_le : ∀ i, r i ≤ 2 ^ n := fun i ↦ by
    calc r₀ i * 2 ^ (n - n₀) ≤ 2 ^ n₀ * 2 ^ (n - n₀) := Nat.mul_le_mul_right _ (hr₀2 i)
      _ = 2 ^ (n₀ + (n - n₀)) := (pow_add 2 n₀ (n - n₀)).symm
      _ = 2 ^ n := by rw [Nat.add_sub_of_le hn]
  have hr_pos : ∀ i, 1 ≤ r i := fun i ↦ Nat.mul_pos (hr₀1 i) (Nat.two_pow_pos _)
  have hgrid_eq : (fun i ↦ dyadicGridPt n (r i) (hr_le i)) =
      (fun i ↦ dyadicGridPt n₀ (r₀ i) (hr₀2 i)) := by
    ext i
    dsimp only [dyadicGridPt, r]
    push_cast
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ n₀ * (2 : ℝ) ^ (n - n₀) := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    rw [hpow]
    field_simp
  let B := Set.pi Set.univ (fun i : Fin m ↦ Set.Iic (dyadicGridPt n₀ (r₀ i) (hr₀2 i) : ℝ))
  have hB_ae : B =ᵐ[unitCubeMeasure m]
      ⋃ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (r i)),
        dyadicBox m n k := by
    have h_icc : Set.pi Set.univ (fun i : Fin m ↦
        Set.Icc (0 : ℝ) ((r i : ℝ) / (2 ^ n : ℝ))) =
        ⋃ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (r i)),
          dyadicBox m n k := by
      ext x
      dsimp only [dyadicBox]
      simp only [Set.mem_univ_pi, ← biUnion_dyadicIvl_Iic n (r _) (hr_pos _) (hr_le _),
        Set.mem_iUnion, Finset.mem_range, exists_prop, Fintype.mem_piFinset]
      exact ⟨fun h ↦ ⟨fun i ↦ Classical.choose (h i),
        fun i ↦ (Classical.choose_spec (h i)).1,
        fun i ↦ (Classical.choose_spec (h i)).2⟩,
        fun ⟨k, hk1, hk2⟩ i ↦ ⟨k i, hk1 i, hk2 i⟩⟩
    rw [← h_icc]
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [ae_mem_Icc_unitCubeMeasure m] with x hx
    simp only [B, Set.mem_univ_pi, Set.mem_Iic, Set.mem_Icc]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h i
      have hval : (dyadicGridPt n₀ (r₀ i) (hr₀2 i) : ℝ) = (r i : ℝ) / (2 ^ n : ℝ) :=
        congrArg Subtype.val (congrFun hgrid_eq.symm i)
      exact ⟨(hx i).1, hi.trans_eq hval⟩
    · have hval : (r i : ℝ) / (2 ^ n : ℝ) = (dyadicGridPt n₀ (r₀ i) (hr₀2 i) : ℝ) :=
        congrArg Subtype.val (congrFun hgrid_eq i)
      exact (h i).2.trans_eq hval
  rw [setIntegral_congr_set hB_ae]
  let S := Fintype.piFinset (fun i : Fin m ↦ Finset.range (r i))
  have hdisj : (S : Set (Fin m → ℕ)).PairwiseDisjoint (dyadicBox m n) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Set.disjoint_left.mp (pairwiseDisjoint_dyadicIvl n hi) (hx₁ i trivial) (hx₂ i trivial)
  rw [integral_biUnion_finset S (fun k _ ↦ measurableSet_dyadicBox m n k) hdisj
    (fun k _ ↦ Integrable.integrableOn (Integrable.of_bound
      (measurable_approxDensity C v n).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (approxDensity_bounds hC v n z).1]
        exact (approxDensity_bounds hC v n z).2)))]
  have hterm : ∀ k ∈ S,
      (∫ x in dyadicBox m n k, approxDensity C v n x ∂(unitCubeMeasure m)) =
        hyperrectVol C
          (Fin.snoc (fun i ↦ if hk : k i < 2 ^ n then dyadicGridPt n (k i) hk.le else 0) 0)
          (Fin.snoc (fun i ↦ if hk : k i < 2 ^ n then dyadicGridPt n (k i + 1) hk else 1) v) := by
    intro k hk
    have hk_lt : ∀ i, k i < 2 ^ n :=
      fun i ↦ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i)).trans_le (hr_le i)
    let k' : Fin m → Fin (2 ^ n) := fun i ↦ ⟨k i, hk_lt i⟩
    have hcongr : EqOn (approxDensity C v n)
        (fun _ ↦ ((2 : ℝ) ^ n) ^ m *
          hyperrectVol C
            (Fin.snoc (fun i ↦ dyadicGridPt n (k i) (hk_lt i).le) 0)
            (Fin.snoc (fun i ↦ dyadicGridPt n (k i + 1) (hk_lt i)) v))
        (dyadicBox m n k) := by
      intro x hx
      dsimp only [approxDensity]
      rw [Finset.sum_eq_single k']
      · simp [k', hx]
      · intro l _ hlk
        have hnot : x ∉ dyadicBox m n (fun i ↦ (l i).1) := by
          intro hxl
          apply hlk
          ext i
          by_contra hne
          exact Set.disjoint_left.mp (pairwiseDisjoint_dyadicIvl n (hne : (l i).1 ≠ (k' i).1))
            (hxl i trivial) (hx i trivial)
        simp [hnot]
      · intro hnot; exact (hnot (Finset.mem_univ k')).elim
    rw [setIntegral_congr_fun (measurableSet_dyadicBox m n k) hcongr,
      setIntegral_const, smul_eq_mul, measureReal_dyadicBox m n k hk_lt]
    have hcancel : ((1 / (2 : ℝ)) ^ n) ^ m * ((2 : ℝ) ^ n) ^ m = 1 := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    rw [← mul_assoc, hcancel, one_mul]
    congr 2
    · ext i; simp [hk_lt i]
    · ext i; simp [hk_lt i]
  rw [Finset.sum_congr rfl hterm, sum_hyperrectVol_dyadicBox C r hr_le v, hgrid_eq]

end Papers.arxiv_2608_18286
