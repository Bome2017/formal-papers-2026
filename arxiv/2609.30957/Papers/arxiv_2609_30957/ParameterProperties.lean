module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30957.MatrixStability

import Mathlib.Algebra.Ring.GeomSum

/-!
# Parameter Regime Bounds, Sequence Estimates, and Auxiliary Inequalities

Formalizes parameter bounds, $\mathcal{I}_1$ estimates, `prop: useful properties`, step-$k$
sequence recurrences, `lem: auxiliary inequality 1`, `lem: uniform momentum bound`, and
$\mathcal{I}_4(\beta)$ quadratic bounds in arXiv:2609.30957v1 (`tex/appendix/momentum_lemmas.tex`
lines 352-531, 734-755, 2478-2538, 2789-2798).
-/

public section

namespace Papers.arxiv_2609_30957

/-! ### 1. Basic Parameter Positivity and Interval `I₁` Bounds -/

private lemma paramC_ge_six_of_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : 6 ≤ paramC β := by
  have h5 : 5 ≤ 5 * (1 + β) / (1 - β) := (le_div_iff₀ (sub_pos.mpr hβ1)).mpr (by linarith)
  rw [paramC_def]; linarith

/-- Lower bound `6 ≤ paramC β` for `0 < β < 1`. -/
theorem paramC_ge_six {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 6 ≤ paramC β :=
  paramC_ge_six_of_nonneg hβ0.le hβ1

/-- Strict positivity `0 < paramC β` for `0 < β < 1`. -/
theorem paramC_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < paramC β :=
  lt_of_lt_of_le (by norm_num) (paramC_ge_six hβ0 hβ1)

/-- Strict positivity `0 < paramB β` for `β < 1`. -/
theorem paramB_pos {β : ℝ} (hβ1 : β < 1) : 0 < paramB β := by
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1; rw [paramB_def]; positivity

/-- Strict positivity `0 < paramA β` for `0 < β < 1`. -/
theorem paramA_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < paramA β := by
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1; have h1pb : 0 < 1 + β := by linarith
  rw [paramA_def]; positivity

/-- Lower bound `2 ≤ paramD1 β` for `0 < β < 1`. -/
theorem paramD1_ge_two {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 2 ≤ paramD1 β := by
  have hA := paramA_pos hβ0 hβ1; have hB := paramB_pos hβ1; rw [paramD1_def]; linarith

/-- Strict positivity `0 < paramD2 β` for `0 < β < 1`. -/
theorem paramD2_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < paramD2 β := by
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1; have h1pb : 0 < 1 + β := by linarith
  have hC := paramC_pos hβ0 hβ1; rw [paramD2_def]; positivity

/-- Strict positivity `0 < paramS β R.κ R.γ_flat R.γ_max` on any nonempty `R.U`. -/
theorem paramS_pos {d : ℕ} (R : RiverValleyLandscape d) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ R.U) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < paramS β R.κ R.γ_flat R.γ_max := by
  obtain ⟨hgf, hgmax, hκ⟩ := R.pos_of_mem_U hw
  have hD1 := lt_of_lt_of_le two_pos (paramD1_ge_two hβ0 hβ1); have hD2 := paramD2_pos hβ0 hβ1
  have hrpow := Real.rpow_pos_of_pos hκ (3 / 16 : ℝ); rw [paramS_def]; positivity

/-- Comparison `paramB β * R.κ ^ (3 / 16 : ℝ) ≤ paramS β R.κ R.γ_flat R.γ_max`. -/
theorem paramB_mul_rpow_le_paramS {d : ℕ} (R : RiverValleyLandscape d) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    paramB β * R.κ ^ (3 / 16 : ℝ) ≤ paramS β R.κ R.γ_flat R.γ_max := by
  have hBD1 : paramB β ≤ paramD1 β := by
    have hA := paramA_pos hβ0 hβ1; have hB := paramB_pos hβ1; rw [paramD1_def]; linarith
  rw [paramS_def]; linarith [mul_le_mul_of_nonneg_right hBD1 (Real.rpow_nonneg R.κ_nonneg
    (3 / 16 : ℝ)), mul_nonneg (paramD2_pos hβ0 hβ1).le (div_nonneg R.γ_flat_nonneg R.γ_max_nonneg)]

/-- Under `paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β`, we obtain `R.κ ^ (9 / 16 : ℝ) ≤ 1 / 8`. -/
theorem κ_rpow_nine_sixteenths_le {d : ℕ} (R : RiverValleyLandscape d) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hβS : paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β) :
    R.κ ^ (9 / 16 : ℝ) ≤ 1 / 8 := by
  have hD1 := paramD1_ge_two hβ0 hβ1; have hD2 := paramD2_pos hβ0 hβ1
  have hr := Real.rpow_nonneg R.κ_nonneg (3 / 16 : ℝ)
  have hD2_nn := mul_nonneg hD2.le (div_nonneg R.γ_flat_nonneg R.γ_max_nonneg)
  have hpow := pow_le_pow_left₀ hr (by rw [paramS_def] at hβS; nlinarith :
    R.κ ^ (3 / 16 : ℝ) ≤ 1 / 2) 3
  rwa [← Real.rpow_natCast, ← Real.rpow_mul R.κ_nonneg,
    show (3 / 16 : ℝ) * ((3 : ℕ) : ℝ) = 9 / 16 by norm_num,
    show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num] at hpow

/-- Step-size consequences of `η ∈ intervalI1 β R.γ_max R.κ` (`tex/appendix/momentum_lemmas.tex:26`,
`1024-1026`). -/
theorem intervalI_eta_γmax_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) {β η : ℝ} (hβ1 : β < 1)
    (hη : η ∈ intervalI1 β R.γ_max R.κ) :
    0 < η ∧ η * R.γ_max < 2 * (1 + β) / (1 - β) ∧
      η * R.γ ≤ 2 * (1 + β) / (1 - β) ∧ R.κ ^ (1 / 32 : ℝ) < η * R.γ_max ∧
      ∀ lam : ℝ, R.γ ≤ lam → lam ≤ R.γ_max →
        R.κ ^ (1 / 16 : ℝ) ≤ η * lam ∧
          η * lam ≤ (2 * (1 + β) - R.κ ^ (1 / 16 : ℝ)) / (1 - β) := by
  obtain ⟨_, hgmax, hκ⟩ := R.pos_of_mem_U hw; have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  rw [intervalI1_def, Set.mem_Ioo] at hη
  have hk32 := Real.rpow_pos_of_pos hκ (1 / 32 : ℝ)
  have hk16 := Real.rpow_pos_of_pos hκ (1 / 16 : ℝ)
  have hη_pos : 0 < η := lt_trans (div_pos hk32 hgmax) hη.1
  have hhigh16 : η * R.γ_max < (2 * (1 + β) - R.κ ^ (1 / 16 : ℝ)) / (1 - β) :=
    (lt_div_iff₀ h1mb).mpr (by linarith [(lt_div_iff₀ (mul_pos h1mb hgmax)).mp hη.2])
  have hhigh : η * R.γ_max < 2 * (1 + β) / (1 - β) :=
    lt_trans hhigh16 (div_lt_div_of_pos_right (sub_lt_self _ hk16) h1mb)
  refine ⟨hη_pos, hhigh, (mul_le_mul_of_nonneg_left (by linarith [R.item2_scales.2.2.2] :
    R.γ ≤ R.γ_max) hη_pos.le).trans hhigh.le, (div_lt_iff₀ hgmax).mp hη.1,
    fun lam hlo hhi ↦ ⟨?_, (mul_le_mul_of_nonneg_left hhi hη_pos.le).trans hhigh16.le⟩⟩
  rw [show R.κ ^ (1 / 16 : ℝ) = (R.κ ^ (1 / 32 : ℝ) / R.γ_max) * (R.κ ^ (1 / 32 : ℝ) * R.γ_max)
    by rw [show R.κ ^ (1 / 16 : ℝ) = R.κ ^ (1 / 32 : ℝ) * R.κ ^ (1 / 32 : ℝ) by
      rw [← Real.rpow_add hκ]; norm_num]; field_simp [hgmax.ne']]
  exact mul_le_mul hη.1.le (R.item2_scales.2.2.1.trans hlo) (mul_pos hk32 hgmax).le hη_pos.le

/-! ### 2. `prop: useful properties` and Sequence Estimates -/

/-- Initial value `bSeq β η γ_flat 0 = 8 * β * paramC β * η * γ_flat`. -/
theorem bSeq_zero (β η γ_flat : ℝ) : bSeq β η γ_flat 0 = 8 * β * paramC β * η * γ_flat := by
  rw [bSeq_def]; simp

/-- Nonnegativity `0 ≤ bSeq β η γ_flat k` for `0 ≤ β < 1`, `0 ≤ η`, and `0 ≤ γ_flat`. -/
theorem bSeq_nonneg {β η γ_flat : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 ≤ η)
    (hγf : 0 ≤ γ_flat) (k : ℕ) : 0 ≤ bSeq β η γ_flat k := by
  have hC : 0 ≤ paramC β := le_trans (by norm_num) (paramC_ge_six_of_nonneg hβ0 hβ1)
  rw [bSeq_def]; exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hβ0 j) (pow_nonneg (by positivity) j))

/-- Nonnegativity `0 ≤ qUnderSeq β η γ_flat k` for `0 ≤ β < 1`, `0 ≤ η`, and `0 ≤ γ_flat`. -/
theorem qUnderSeq_nonneg {β η γ_flat : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 ≤ η)
    (hγf : 0 ≤ γ_flat) (k : ℕ) : 0 ≤ qUnderSeq β η γ_flat k := by
  have hC : 0 ≤ paramC β := le_trans (by norm_num) (paramC_ge_six_of_nonneg hβ0 hβ1)
  have h1mb : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
  rw [qUnderSeq_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ pow_nonneg hβ0 j)

private lemma geom_sum_one_sub_eq {β : ℝ} (k : ℕ) :
    (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j = 1 - β ^ (k + 1) :=
  (mul_comm _ _).trans (geom_sum_mul_neg β (k + 1))

private lemma geom_sum_one_sub_le_one {β : ℝ} (hβ0 : 0 ≤ β) (k : ℕ) :
    (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j ≤ 1 := by
  rw [geom_sum_one_sub_eq]; linarith [pow_nonneg hβ0 (k + 1)]

private lemma gamma_flat_pos_of_mem_intervalI2 {β η γ_flat : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI2 β γ_flat) : 0 < γ_flat := by
  rw [intervalI2_def, Set.mem_Ioo] at hη
  have hden : 0 < 16 * (1 + 6 * paramC β) * γ_flat := one_div_pos.mp (lt_trans hη.1 hη.2)
  exact (mul_pos_iff_of_pos_left (by linarith [paramC_ge_six hβ0 hβ1])).mp hden

private lemma intervalI3_key_ineq {β η γ_flat : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : η ∈ intervalI3 β γ_flat) :
    0 < γ_flat ∧ 0 < η ∧
      8 * β * paramC β * η * γ_flat + β * (2 * η * γ_flat * (1 + 6 * paramC β)) < 1 - β := by
  rw [intervalI3_def, Set.mem_Ioo] at hη
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1; have hC := paramC_ge_six hβ0 hβ1
  have hden : 0 < (8 * β * paramC β + 2 * β * (1 + 6 * paramC β)) * γ_flat :=
    (div_pos_iff_of_pos_left h1mb).mp (lt_trans hη.1 hη.2)
  refine ⟨(mul_pos_iff_of_pos_left (by positivity)).mp hden, hη.1, ?_⟩
  linarith [(lt_div_iff₀ hden).mp hη.2,
    show 8 * β * paramC β * η * γ_flat + β * (2 * η * γ_flat * (1 + 6 * paramC β)) =
      η * ((8 * β * paramC β + 2 * β * (1 + 6 * paramC β)) * γ_flat) by ring]

/-- Item 1 of `prop: useful properties` (`eq: c 3`, `tex/appendix/momentum_lemmas.tex:357`):
for `η ∈ intervalI1 β R.γ_max R.κ`, `1 + 2 * η * R.γ_max + η * R.γ / 2 ≤ paramC β`. -/
theorem prop_useful_properties_item1 {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : η ∈ intervalI1 β R.γ_max R.κ) :
    1 + 2 * η * R.γ_max + η * R.γ / 2 ≤ paramC β := by
  obtain ⟨hη_pos, hmax, _, _⟩ := intervalI_eta_γmax_le R hw hβ1 hη
  have hstep1 : η * R.γ / 2 ≤ (1 / 400 : ℝ) * (η * R.γ_max) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left R.item2_scales.2.2.2 hη_pos.le)
      zero_le_two).trans_eq (by ring)
  rw [paramC_def]
  linarith [hmax.le.trans_eq (by ring : 2 * (1 + β) / (1 - β) = 2 * ((1 + β) / (1 - β))),
    show 5 * (1 + β) / (1 - β) = 5 * ((1 + β) / (1 - β)) by ring,
    div_nonneg (by linarith : 0 ≤ 1 + β) (sub_pos.mpr hβ1).le]

/-- Item 2 of `prop: useful properties` (`eq: eta condition 2`,
`tex/appendix/momentum_lemmas.tex:365`): `η ∈ intervalI2 β γ_flat` implies
`2 * η * γ_flat * (1 + 6 * paramC β) ≤ 1 / 8`. -/
theorem prop_useful_properties_item2 {β η γ_flat : ℝ} (hη : η ∈ intervalI2 β γ_flat) :
    2 * η * γ_flat * (1 + 6 * paramC β) ≤ 1 / 8 := by
  rw [intervalI2_def, Set.mem_Ioo] at hη
  have hden : 0 < 16 * (1 + 6 * paramC β) * γ_flat := one_div_pos.mp (lt_trans hη.1 hη.2)
  have hmul := (lt_div_iff₀ hden).mp hη.2
  linarith [show 2 * η * γ_flat * (1 + 6 * paramC β) =
    η * (16 * (1 + 6 * paramC β) * γ_flat) / 8 by ring]

/-- Item 4 of `prop: useful properties` (`eq: b k weighted sum bound`,
`tex/appendix/momentum_lemmas.tex:373`): `bSeq β η γ_flat k ≤ (1 - β) * ∑ j ∈ range (k + 1), β ^ j`
for `η ∈ intervalI3 β γ_flat`. -/
theorem prop_useful_properties_item4 {β η γ_flat : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : η ∈ intervalI3 β γ_flat) (k : ℕ) :
    bSeq β η γ_flat k ≤ (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j := by
  obtain ⟨hγf, hη0, hineq⟩ := intervalI3_key_ineq hβ0 hβ1 hη
  have hC := paramC_ge_six hβ0 hβ1
  set q : ℝ := 2 * η * γ_flat * (1 + 6 * paramC β); set r : ℝ := β * (1 + q)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hr_ge : β ≤ r := by dsimp [r]; nlinarith
  rw [bSeq_def, show 2 * η * γ_flat * (1 + 6 * paramC β) = q from rfl,
    Finset.sum_congr rfl fun j _ ↦ show β ^ j * (1 + q) ^ j = r ^ j by dsimp [r]; rw [mul_pow]]
  calc 8 * β * paramC β * η * γ_flat * ∑ j ∈ Finset.range (k + 1), r ^ j
      ≤ (1 - r) * ∑ j ∈ Finset.range (k + 1), r ^ j := mul_le_mul_of_nonneg_right
        (by dsimp [r]; linarith) (Finset.sum_nonneg fun j _ ↦ pow_nonneg (hβ0.le.trans hr_ge) j)
    _ = 1 - r ^ (k + 1) := geom_sum_one_sub_eq k
    _ ≤ 1 - β ^ (k + 1) := by linarith [pow_le_pow_left₀ hβ0.le hr_ge (k + 1)]
    _ = (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j := (geom_sum_one_sub_eq k).symm

/-- Item 3 of `prop: useful properties` (`eq: eta condition 3`,
`tex/appendix/momentum_lemmas.tex:369`): `bSeq β η γ_flat k ≤ 1` for `η ∈ intervalI3 β γ_flat`. -/
theorem prop_useful_properties_item3 {β η γ_flat : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : η ∈ intervalI3 β γ_flat) (k : ℕ) : bSeq β η γ_flat k ≤ 1 :=
  (prop_useful_properties_item4 hβ0 hβ1 hη k).trans (geom_sum_one_sub_le_one hβ0.le k)

/-- Item 5 of `prop: useful properties` (`eq: b k refined bound`,
`tex/appendix/momentum_lemmas.tex:377`): `bSeq β η γ_flat k ≤ (24 * β * paramC β / (1 - β)) * η *
γ_flat` for `η ∈ intervalI3 β γ_flat`. -/
theorem prop_useful_properties_item5 {β η γ_flat : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : η ∈ intervalI3 β γ_flat) (k : ℕ) :
    bSeq β η γ_flat k ≤ (24 * β * paramC β / (1 - β)) * η * γ_flat := by
  obtain ⟨hγf, hη0, hineq⟩ := intervalI3_key_ineq hβ0 hβ1 hη
  have hC := paramC_ge_six hβ0 hβ1; have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  set q : ℝ := 2 * η * γ_flat * (1 + 6 * paramC β); set r : ℝ := β * (1 + q)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hr_pos : 0 ≤ r := by dsimp [r]; positivity
  have hbq_ratio : β * q ≤ (2 / 3 : ℝ) * (1 - β) := by
    have hmul : (8 * β * paramC β + 2 * β * (1 + 6 * paramC β)) * (η * γ_flat) ≤ 1 - β := by
      linarith [show (8 * β * paramC β + 2 * β * (1 + 6 * paramC β)) * (η * γ_flat) =
        8 * β * paramC β * η * γ_flat + β * q by dsimp [q]; ring]
    linarith [mul_le_mul_of_nonneg_right (by nlinarith : 3 * (2 * β * (1 + 6 * paramC β)) ≤
        2 * (8 * β * paramC β + 2 * β * (1 + 6 * paramC β))) (mul_pos hη0 hγf).le,
      show 3 * (β * q) = (3 * (2 * β * (1 + 6 * paramC β))) * (η * γ_flat) by dsimp [q]; ring]
  have hsum_le : ∑ j ∈ Finset.range (k + 1), r ^ j ≤ 3 / (1 - β) := by
    have hdiv := (le_div_iff₀' (by positivity : 0 < (1 / 3 : ℝ) * (1 - β))).mpr (
      calc ((1 / 3 : ℝ) * (1 - β)) * ∑ j ∈ Finset.range (k + 1), r ^ j
          ≤ (1 - r) * ∑ j ∈ Finset.range (k + 1), r ^ j := mul_le_mul_of_nonneg_right
            (by dsimp [r]; linarith) (Finset.sum_nonneg fun j _ ↦ pow_nonneg hr_pos j)
        _ = 1 - r ^ (k + 1) := geom_sum_one_sub_eq k
        _ ≤ 1 := by linarith [pow_nonneg hr_pos (k + 1)])
    rwa [show (1 : ℝ) / ((1 / 3 : ℝ) * (1 - β)) = 3 / (1 - β) by field_simp [h1mb.ne']] at hdiv
  rw [bSeq_def, show 2 * η * γ_flat * (1 + 6 * paramC β) = q from rfl,
    Finset.sum_congr rfl fun j _ ↦ show β ^ j * (1 + q) ^ j = r ^ j by dsimp [r]; rw [mul_pow]]
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

/-- Item 6 of `prop: useful properties` (`eq: c small bound`,
`tex/appendix/momentum_lemmas.tex:381`): `cEnd β R.κ ≤ (3 / 8) * (1 - β) < min (1 - β) (1 / 2)`. -/
theorem prop_useful_properties_item6 {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβS : paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β) :
    cEnd β R.κ ≤ (3 / 8) * (1 - β) ∧ cEnd β R.κ < min (1 - β) (1 / 2) := by
  have hκ := (R.pos_of_mem_U hw).2.2
  have hle : cEnd β R.κ ≤ (3 / 8) * (1 - β) := by
    rw [cEnd_def, show R.κ ^ (3 / 4 : ℝ) = R.κ ^ (3 / 16 : ℝ) * R.κ ^ (9 / 16 : ℝ) by
      rw [← Real.rpow_add hκ]; norm_num,
      show 3 * paramB β * (R.κ ^ (3 / 16 : ℝ) * R.κ ^ (9 / 16 : ℝ)) =
        3 * (paramB β * R.κ ^ (3 / 16 : ℝ)) * R.κ ^ (9 / 16 : ℝ) by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((paramB_mul_rpow_le_paramS R hβ0 hβ1).trans hβS)
      (by norm_num)) (κ_rpow_nine_sixteenths_le R hβ0 hβ1 hβS)
      (Real.rpow_nonneg R.κ_nonneg _) (by linarith)).trans_eq (by ring)
  exact ⟨hle, lt_of_le_of_lt hle (lt_min (by linarith) (by linarith))⟩

/-- Sharper form of Item 7 depending only on `η ∈ intervalI2 β γ_flat`. -/
theorem qUnderSeq_le_of_mem_intervalI2 {β η γ_flat : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : η ∈ intervalI2 β γ_flat) (k : ℕ) :
    qUnderSeq β η γ_flat k ≤ (2 * η * γ_flat * (1 + 6 * paramC β)) / 2 := by
  have hγf := gamma_flat_pos_of_mem_intervalI2 hβ0 hβ1 hη; have hC := paramC_ge_six hβ0 hβ1
  have hq := prop_useful_properties_item2 hη; rw [intervalI2_def, Set.mem_Ioo] at hη
  have hη0 := hη.1
  have hinner : 2 * (1 + 2 * paramC β * (1 + 4 * η * γ_flat * (1 + 6 * paramC β))) ≤
      1 + 6 * paramC β := by nlinarith
  rw [qUnderSeq_def, mul_assoc (2 * η * γ_flat * _)]
  exact ((mul_le_mul_of_nonneg_left (geom_sum_one_sub_le_one hβ0.le k) (by positivity)).trans_eq
    (by ring)).trans ((mul_le_mul_of_nonneg_left hinner (mul_pos hη0 hγf).le).trans_eq (by ring))

/-- Explicit numerical bound `qUnderSeq β η γ_flat k ≤ 1 / 16` from `η ∈ intervalI2 β γ_flat`. -/
theorem qUnderSeq_le_one_div_sixteen {β η γ_flat : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : η ∈ intervalI2 β γ_flat) (k : ℕ) : qUnderSeq β η γ_flat k ≤ 1 / 16 := by
  linarith [qUnderSeq_le_of_mem_intervalI2 hβ0 hβ1 hη k, prop_useful_properties_item2 hη]

/-- Item 7 of `prop: useful properties` (`eq: q k bound`,
`tex/appendix/momentum_lemmas.tex:385`): `qUnderSeq β η R.γ_flat k ≤ q(β) / 2`. -/
theorem prop_useful_properties_item7 {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : η ∈ intervalI1 β R.γ_max R.κ ∩ intervalI2 β R.γ_flat ∩ intervalI3 β R.γ_flat) (k : ℕ) :
    qUnderSeq β η R.γ_flat k ≤ (2 * η * R.γ_flat * (1 + 6 * paramC β)) / 2 :=
  qUnderSeq_le_of_mem_intervalI2 hβ0 hβ1 hη.1.2 k

/-- Combined statement of `prop: useful properties` (`tex/appendix/momentum_lemmas.tex:352-388`). -/
theorem prop_useful_properties {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβS : paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI1 β R.γ_max R.κ ∩ intervalI2 β R.γ_flat ∩ intervalI3 β R.γ_flat) :
    (1 + 2 * η * R.γ_max + η * R.γ / 2 ≤ paramC β) ∧
    (2 * η * R.γ_flat * (1 + 6 * paramC β) ≤ 1 / 8) ∧
    (∀ k : ℕ, bSeq β η R.γ_flat k ≤ 1) ∧
    (∀ k : ℕ, bSeq β η R.γ_flat k ≤ (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j) ∧
    (∀ k : ℕ, bSeq β η R.γ_flat k ≤ (24 * β * paramC β / (1 - β)) * η * R.γ_flat) ∧
    (cEnd β R.κ ≤ (3 / 8) * (1 - β) ∧ cEnd β R.κ < min (1 - β) (1 / 2)) ∧
    (∀ k : ℕ, qUnderSeq β η R.γ_flat k ≤ (2 * η * R.γ_flat * (1 + 6 * paramC β)) / 2) :=
  ⟨prop_useful_properties_item1 R hw hβ0 hβ1 hη.1.1, prop_useful_properties_item2 hη.1.2,
    prop_useful_properties_item3 hβ0 hβ1 hη.2, prop_useful_properties_item4 hβ0 hβ1 hη.2,
    prop_useful_properties_item5 hβ0 hβ1 hη.2, prop_useful_properties_item6 R hw hβ0 hβ1 hβS,
    prop_useful_properties_item7 R hβ0 hβ1 hη⟩

private lemma bSeq_succ_eq (β η γ_flat : ℝ) (k : ℕ) :
    bSeq β η γ_flat (k + 1) = 8 * β * paramC β * η * γ_flat +
      β * (1 + 2 * η * γ_flat * (1 + 6 * paramC β)) * bSeq β η γ_flat k := by
  set q : ℝ := 2 * η * γ_flat * (1 + 6 * paramC β)
  rw [bSeq_def, bSeq_def, Finset.sum_range_succ']; simp only [pow_zero, mul_one, pow_succ']
  have hshift : ∑ x ∈ Finset.range (k + 1), (β * β ^ x) * ((1 + q) * (1 + q) ^ x) =
      (β * (1 + q)) * ∑ x ∈ Finset.range (k + 1), β ^ x * (1 + q) ^ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show 2 * η * γ_flat * (1 + 6 * paramC β) = q from rfl, hshift]; ring

/-- Inductive step bound `widetilde{b}_{k+1} ≤ b_{k+1}` needed to advance condition `(I3)` at
step `k + 1` (`tex/appendix/momentum_lemmas.tex:472-486`). -/
theorem bSeq_succ_le {β η γ_flat κ γ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (hκγ : κ * γ ≤ γ_flat)
    (hη2 : η ∈ intervalI2 β γ_flat) (hη3 : η ∈ intervalI3 β γ_flat) (k : ℕ) :
    (1 + 2 * qUnderSeq β η γ_flat k) *
        (β * bSeq β η γ_flat k +
          β * (1 - β) * (∑ j ∈ Finset.range (k + 1), β ^ j) * qUnderSeq β η γ_flat k +
          κ * η * γ * β * (1 + (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j + bSeq β η γ_flat k)) ≤
      bSeq β η γ_flat (k + 1) := by
  set q : ℝ := 2 * η * γ_flat * (1 + 6 * paramC β)
  have hC := paramC_ge_six hβ0 hβ1; have hq_le : q ≤ 1 / 8 := prop_useful_properties_item2 hη2
  have hqU_le := qUnderSeq_le_of_mem_intervalI2 hβ0 hβ1 hη2 k
  have hbk_le := prop_useful_properties_item3 hβ0 hβ1 hη3 k
  have hγf := gamma_flat_pos_of_mem_intervalI2 hβ0 hβ1 hη2
  have hη0 : 0 < η := by rw [intervalI2_def, Set.mem_Ioo] at hη2; exact hη2.1
  have hqU_nn := qUnderSeq_nonneg hβ0.le hβ1 hη0.le hγf.le k
  have hbk_nn := bSeq_nonneg hβ0.le hβ1 hη0.le hγf.le k
  have hsum_le := geom_sum_one_sub_le_one hβ0.le k
  have hsum_nn : 0 ≤ (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j :=
    mul_nonneg (sub_pos.mpr hβ1).le (Finset.sum_nonneg fun j _ ↦ pow_nonneg hβ0.le j)
  have hterm1 : β * (1 - β) * (∑ j ∈ Finset.range (k + 1), β ^ j) * qUnderSeq β η γ_flat k ≤
      β * η * γ_flat * (1 + 6 * paramC β) := by
    have h1 := mul_le_mul hsum_le hqU_le hqU_nn zero_le_one
    rw [one_mul] at h1
    linarith [mul_le_mul_of_nonneg_left h1 hβ0.le,
      show β * (q / 2) = β * η * γ_flat * (1 + 6 * paramC β) by dsimp [q]; ring]
  have hterm2 : κ * η * γ * β *
      (1 + (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j + bSeq β η γ_flat k) ≤
      3 * β * η * γ_flat :=
    (mul_le_mul_of_nonneg_left (by linarith :
      1 + (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j + bSeq β η γ_flat k ≤ 3)
      (by positivity)).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hκγ (mul_nonneg hη0.le hβ0.le)])
  have hcomb : (1 + q) * (β * η * γ_flat * (4 + 6 * paramC β)) ≤
      8 * β * paramC β * η * γ_flat := by
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (1 + q) * (4 + 6 * paramC β) ≤
      8 * paramC β) (by positivity : 0 ≤ β * η * γ_flat)]
  have hfac1 : 1 + 2 * qUnderSeq β η γ_flat k ≤ 1 + q := by linarith
  have hfac2 : β * bSeq β η γ_flat k +
      β * (1 - β) * (∑ j ∈ Finset.range (k + 1), β ^ j) * qUnderSeq β η γ_flat k +
      κ * η * γ * β * (1 + (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j + bSeq β η γ_flat k) ≤
      β * η * γ_flat * (4 + 6 * paramC β) + β * bSeq β η γ_flat k := by linarith
  have hmul := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
  rw [bSeq_succ_eq]
  linarith [show (1 + q) * (β * η * γ_flat * (4 + 6 * paramC β) + β * bSeq β η γ_flat k) =
    (1 + q) * (β * η * γ_flat * (4 + 6 * paramC β)) + β * (1 + q) * bSeq β η γ_flat k by ring]

/-! ### 3. Auxiliary Inequality 1 (`lem: auxiliary inequality 1`) -/

/-- Scalar form of `lem: auxiliary inequality 1` (`tex/appendix/momentum_lemmas.tex:2789-2798`):
for `0 ≤ q ≤ 1 / 2`, `0 ≤ b`, and `(1 - q) * a ≤ b`, we have `a ≤ (1 + 2 * q) * b`. -/
theorem lem_auxiliary_inequality_1_scalar {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (hb : 0 ≤ b) (h : (1 - q) * a ≤ b) : a ≤ (1 + 2 * q) * b := by
  by_cases ha : a ≤ 0
  · exact ha.trans (mul_nonneg (by linarith) hb)
  · have ha0 : 0 ≤ a := (not_le.mp ha).le
    have hmul := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 + 2 * q)
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ (1 + 2 * q) * (1 - q)) ha0]

/-- Flat-gradient adjacent-step comparison (`lem: auxiliary inequality 1`,
`tex/appendix/momentum_lemmas.tex:2789-2798`). -/
theorem lem_auxiliary_inequality_1 {d : ℕ} (R : RiverValleyLandscape d)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (hstep : (1 - q) * ‖flatProj R.v_d w₁ (gradient R.L w₁)‖ ≤
      ‖flatProj R.v_d w₂ (gradient R.L w₂)‖) :
    ‖flatProj R.v_d w₁ (gradient R.L w₁)‖ ≤
      (1 + 2 * q) * ‖flatProj R.v_d w₂ (gradient R.L w₂)‖ :=
  lem_auxiliary_inequality_1_scalar hq0 hq1 (norm_nonneg _) hstep

/-! ### 4. Uniform Momentum Bound (`lem: uniform momentum bound`) -/

/-- Generic uniform momentum norm bound along GD-M iterations initialized with `m₀ = 0`. -/
theorem lem_uniform_momentum_bound_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} {η β B : ℝ} {w₀ : E} {k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hB : 0 ≤ B)
    (hgrad : ∀ j ≤ k, ‖gradient L (gdmW L η β w₀ 0 j)‖ ≤ B) :
    ‖gdmM L η β w₀ 0 (k + 1)‖ ≤ B := by
  induction k with
  | zero =>
    rw [gdmM_succ, gdmM_zero, smul_zero, zero_add, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_pos.mpr hβ1).le]
    nlinarith [mul_le_mul_of_nonneg_left (hgrad 0 (le_refl 0)) (sub_pos.mpr hβ1).le]
  | succ k ih =>
    have ihk := ih fun j hj ↦ hgrad j (hj.trans (Nat.le_succ k))
    have hgk := hgrad (k + 1) (le_refl (k + 1))
    have hnorm := norm_add_le (β • gdmM L η β w₀ 0 (k + 1))
      ((1 - β) • gradient L (gdmW L η β w₀ 0 (k + 1)))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hβ0, abs_of_nonneg (sub_pos.mpr hβ1).le] at hnorm
    rw [gdmM_succ]; nlinarith

/-- Uniform momentum norm bound `‖m_{k+1}‖ ≤ R.g_max` (`lem: uniform momentum bound`,
`tex/appendix/momentum_lemmas.tex:734-755`). -/
theorem lem_uniform_momentum_bound {d : ℕ} (R : RiverValleyLandscape d) {η β : ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hgrad : ∀ j ≤ k, ‖gradient R.L (gdmW R.L η β w₀ 0 j)‖ ≤ R.g_max) :
    ‖gdmM R.L η β w₀ 0 (k + 1)‖ ≤ R.g_max :=
  lem_uniform_momentum_bound_of_le hβ0 hβ1 R.g_max_pos.le hgrad

/-! ### 5. `polyR`, `intervalI4`, and `qBarTerm` Bounds -/

private noncomputable def i4QuadC2 (a β : ℝ) : ℝ :=
  a * (1 - β) ^ 3 + (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1)
private noncomputable def i4QuadC1 (a β : ℝ) : ℝ := 2 * (1 + β) * (1 - β) * (1 - a * (1 - β))
private noncomputable def i4QuadC0 (β : ℝ) : ℝ := 2 * (1 + β) * (1 - β) ^ 2
private noncomputable def i4Quad (a β x : ℝ) : ℝ :=
  i4QuadC2 a β * x ^ 2 + i4QuadC1 a β * x + i4QuadC0 β

private lemma i4QuadC2_pos {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 < s)
    (hs4 : 4 * s ≤ 1 - β) : 0 < i4QuadC2 (1 / s) β := by
  have hu : 4 ≤ (1 / s) * (1 - β) := by rw [one_div_mul_eq_div, le_div_iff₀ hs0]; exact hs4
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  rw [show i4QuadC2 (1 / s) β = ((1 / s) * (1 - β) - 4) * (1 - β) ^ 2 +
    (2 * (1 - β) ^ 2 + (1 - β) + 2 * β ^ 3) by dsimp [i4QuadC2]; ring]
  nlinarith [sq_nonneg (1 - β), pow_pos hβ0 3]

private lemma i4Quad_eq_sub (a β x : ℝ) :
    i4Quad a β x = ((2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * x ^ 2 +
        2 * (1 - β ^ 2) * x + 2 * (1 - β) ^ 2 * (1 + β)) -
      a * (x * (1 - β) ^ 2 * (2 * (1 + β) - (1 - β) * x)) := by
  dsimp [i4Quad, i4QuadC2, i4QuadC1, i4QuadC0]; ring

private lemma four_mul_c2_mul_i4Quad (a β x : ℝ) :
    4 * i4QuadC2 a β * i4Quad a β x =
      (2 * i4QuadC2 a β * x + i4QuadC1 a β) ^ 2 - 4 * (1 + β) * (1 - β) ^ 2 * polyR a β := by
  dsimp [i4Quad, i4QuadC2, i4QuadC1, i4QuadC0]; rw [polyR_def]; ring

private lemma i4UpperFactor_linear_eq {β s : ℝ} (hc2 : i4QuadC2 (1 / s) β ≠ 0) :
    2 * i4QuadC2 (1 / s) β * i4UpperFactor β s + i4QuadC1 (1 / s) β =
      2 * (1 - β) * Real.sqrt ((1 + β) * polyR (1 / s) β) := by
  have heq : i4UpperFactor β s = (1 - β) * ((1 + β) * (1 / s * (1 - β) - 1) +
      Real.sqrt ((1 + β) * polyR (1 / s) β)) / i4QuadC2 (1 / s) β := by rw [i4UpperFactor_def]; rfl
  rw [heq, mul_assoc, mul_div_cancel₀ _ hc2]; dsimp [i4QuadC1]; ring

/-- Lower bound `1 + β ≤ polyR (1 / s) β` whenever `0 < β < 1` and `0 < 4 * s ≤ 1 - β`
(`tex/appendix/momentum_lemmas.tex:2508-2509`). -/
theorem polyR_ge_one_add_of_four_mul_le {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 < s)
    (hs4 : 4 * s ≤ 1 - β) : 1 + β ≤ polyR (1 / s) β := by
  set t : ℝ := (1 / s) * (1 - β) - 4
  have ht : 0 ≤ t := by dsimp [t]; rw [one_div_mul_eq_div, sub_nonneg, le_div_iff₀ hs0]; exact hs4
  have h1mb : 0 ≤ 1 - β := (sub_pos.mpr hβ1).le; have h1mb2 : 0 ≤ 1 - β ^ 2 := by nlinarith
  linarith [show polyR (1 / s) β - (1 + β) = (1 + β) * t ^ 2 + (4 + 8 * β + 2 * β * (1 - β)) * t +
      (2 + 10 * β + 4 * β * (1 - β) + 4 * β * (1 - β ^ 2)) by rw [polyR_def]; dsimp [t]; ring,
    show 0 ≤ (1 + β) * t ^ 2 + (4 + 8 * β + 2 * β * (1 - β)) * t +
      (2 + 10 * β + 4 * β * (1 - β) + 4 * β * (1 - β ^ 2)) by positivity]

private lemma i4Rlin_sq {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 < s)
    (hs4 : 4 * s ≤ 1 - β) :
    (2 * (1 - β) * Real.sqrt ((1 + β) * polyR (1 / s) β)) ^ 2 =
      4 * (1 + β) * (1 - β) ^ 2 * polyR (1 / s) β := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (by linarith)
    (by linarith [polyR_ge_one_add_of_four_mul_le hβ0 hβ1 hs0 hs4]))]; ring

/-- Positivity and strict stability upper bound `0 < i4UpperFactor β s < 2 * (1 + β) / (1 - β)`
whenever `0 < β < 1` and `0 < 4 * s ≤ 1 - β` (`tex/appendix/momentum_lemmas.tex:2520-2522`). -/
theorem i4UpperFactor_bounds {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 < s)
    (hs4 : 4 * s ≤ 1 - β) :
    0 < i4UpperFactor β s ∧ i4UpperFactor β s < 2 * (1 + β) / (1 - β) := by
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1; have h1pb : 0 < 1 + β := by linarith
  have hc2 := i4QuadC2_pos hβ0 hβ1 hs0 hs4
  have hrad : 0 < (1 + β) * polyR (1 / s) β :=
    mul_pos h1pb (lt_of_lt_of_le h1pb (polyR_ge_one_add_of_four_mul_le hβ0 hβ1 hs0 hs4))
  have hu : 4 ≤ (1 / s) * (1 - β) := by rw [one_div_mul_eq_div, le_div_iff₀ hs0]; exact hs4
  set B : ℝ := 2 * (1 + β) / (1 - β)
  have hQB : 0 < i4Quad (1 / s) β B := by
    rw [i4Quad_eq_sub, show 2 * (1 + β) - (1 - β) * B = 0 by
      dsimp [B]; field_simp [h1mb.ne']; ring, mul_zero, mul_zero, sub_zero,
      show (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * B ^ 2 + 2 * (1 - β ^ 2) * B +
          2 * (1 - β) ^ 2 * (1 + β) = 2 * (1 + β) / (1 - β) ^ 2 *
        (2 * (1 + β) * β * ((1 - β) + 2 * β ^ 2) + (1 - β) ^ 4) by
          dsimp [B]; field_simp [h1mb.ne']; ring]; positivity
  have hlin : 0 < 2 * i4QuadC2 (1 / s) β * B + i4QuadC1 (1 / s) β := by
    rw [show 2 * i4QuadC2 (1 / s) β * B + i4QuadC1 (1 / s) β = 2 * (1 + β) / (1 - β) *
        (((1 / s) * (1 - β) - 4) * (1 - β) ^ 2 + (3 * (1 - β) ^ 2 + 4 * β ^ 3 + 2 * β * (1 - β)))
      by dsimp [B, i4QuadC2, i4QuadC1]; field_simp [h1mb.ne']; ring]
    exact mul_pos (div_pos (by linarith) h1mb)
      (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)) (by positivity))
  have hsqrt := lt_of_pow_lt_pow_left₀ 2 hlin.le (by
    linarith [i4Rlin_sq hβ0 hβ1 hs0 hs4, four_mul_c2_mul_i4Quad (1 / s) β B,
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hc2) hQB] :
    (2 * (1 - β) * Real.sqrt ((1 + β) * polyR (1 / s) β)) ^ 2 <
      (2 * i4QuadC2 (1 / s) β * B + i4QuadC1 (1 / s) β) ^ 2)
  rw [← i4UpperFactor_linear_eq hc2.ne'] at hsqrt
  refine ⟨?_, lt_of_mul_lt_mul_left (by linarith) (by positivity : 0 ≤ 2 * i4QuadC2 (1 / s) β)⟩
  rw [i4UpperFactor_def]
  exact div_pos (mul_pos h1mb (add_pos (mul_pos h1pb (by linarith)) (Real.sqrt_pos.mpr hrad))) hc2

private lemma abs_i4Lin_lt_of_i4Quad_neg {β s x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs0 : 0 < s) (hs4 : 4 * s ≤ 1 - β) (hx : i4Quad (1 / s) β x < 0) :
    |2 * i4QuadC2 (1 / s) β * x + i4QuadC1 (1 / s) β| <
      2 * (1 - β) * Real.sqrt ((1 + β) * polyR (1 / s) β) := by
  have hc2 := i4QuadC2_pos hβ0 hβ1 hs0 hs4
  set Rlin : ℝ := 2 * (1 - β) * Real.sqrt ((1 + β) * polyR (1 / s) β)
  have hR_nn : 0 ≤ Rlin := by dsimp [Rlin]; positivity
  simpa only [abs_of_nonneg hR_nn] using sq_lt_sq.mp (by
    linarith [i4Rlin_sq hβ0 hβ1 hs0 hs4, four_mul_c2_mul_i4Quad (1 / s) β x,
      mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 4) hc2) hx] :
    (2 * i4QuadC2 (1 / s) β * x + i4QuadC1 (1 / s) β) ^ 2 < Rlin ^ 2)

private lemma i4Quad_lt_zero_of_bounds {β s x_lo x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs0 : 0 < s) (hs4 : 4 * s ≤ 1 - β) (hlo : i4Quad (1 / s) β x_lo < 0)
    (hx_lo : x_lo ≤ x) (hx_hi : x < i4UpperFactor β s) : i4Quad (1 / s) β x < 0 := by
  have hc2 := i4QuadC2_pos hβ0 hβ1 hs0 hs4
  set Rlin : ℝ := 2 * (1 - β) * Real.sqrt ((1 + β) * polyR (1 / s) β)
  have hR_nn : 0 ≤ Rlin := by dsimp [Rlin]; positivity
  have hleft := (abs_lt.mp (abs_i4Lin_lt_of_i4Quad_neg hβ0 hβ1 hs0 hs4 hlo)).1
  have hright : 2 * i4QuadC2 (1 / s) β * x + i4QuadC1 (1 / s) β < Rlin := by
    have hlin := i4UpperFactor_linear_eq hc2.ne'; nlinarith
  have hx_sq : (2 * i4QuadC2 (1 / s) β * x + i4QuadC1 (1 / s) β) ^ 2 < Rlin ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hR_nn]; exact abs_lt.mpr ⟨by nlinarith, hright⟩)
  have hneg : 4 * i4QuadC2 (1 / s) β * i4Quad (1 / s) β x < 0 := by
    have hsq := i4Rlin_sq hβ0 hβ1 hs0 hs4
    have h4 := four_mul_c2_mul_i4Quad (1 / s) β x
    dsimp [Rlin] at hx_sq; linarith
  exact ((mul_neg_iff.mp hneg).resolve_right (fun h ↦ by linarith)).2

private lemma i4Quad_two_mul_lt_zero {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs0 : 0 < s) (hs4 : 4 * s ≤ 1 - β) : i4Quad (1 / s) β (2 * s) < 0 := by
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hcub : 2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1 ≤ 2 * β := by
    linarith [show 0 ≤ (1 - β) * (1 + 2 * β ^ 2) by positivity,
      show 2 * β - (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) = (1 - β) * (1 + 2 * β ^ 2) by ring]
  have hid : i4Quad (1 / s) β (2 * s) = -2 * (1 + β) * (1 - β) ^ 2 + 8 * (1 - β) * s -
      4 * s * β * (1 - β) ^ 2 + 4 * s ^ 2 * (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) := by
    rw [i4Quad_eq_sub]; field_simp [hs0.ne']; ring
  have hterm3 : 4 * s ^ 2 * (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) ≤ (1 - β) ^ 2 * (β / 2) :=
    (mul_le_mul_of_nonneg_left hcub (by positivity)).trans ((mul_le_mul_of_nonneg_right
      (by nlinarith : 4 * s ^ 2 ≤ (1 - β) ^ 2 / 4) (by linarith)).trans_eq (by ring))
  linarith [show -(3 / 2 : ℝ) * β * (1 - β) ^ 2 < 0 by nlinarith [sq_pos_of_pos h1mb],
    show 0 ≤ 4 * s * β * (1 - β) ^ 2 by positivity,
    show 8 * (1 - β) * s ≤ 2 * (1 - β) ^ 2 by nlinarith]

private lemma eta_pos_of_mem_intervalI4 {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : η ∈ intervalI4 β R.γ_max R.γ_flat R.κ) : 0 < η := by
  obtain ⟨_, hgmax, hκ⟩ := R.pos_of_mem_U hw
  have hD1 := paramD1_ge_two hβ0 hβ1; have hD2 := paramD2_pos hβ0 hβ1
  rw [intervalI4_def, Set.mem_Ioo] at hη; exact lt_trans (by positivity) hη.1

/-- Sharp-direction Lyapunov trace bound `qBarTerm β η lam ≤ 1 / paramS β R.κ R.γ_flat R.γ_max`
for `η ∈ intervalI4 β R.γ_max R.γ_flat R.κ` (`tex/appendix/momentum_lemmas.tex:2478-2538`). -/
theorem qBarTerm_le_inv_of_mem_intervalI4 {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) {β η lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI4 β R.γ_max R.γ_flat R.κ)
    (hlam_lo : R.γ ≤ lam) (hlam_hi : lam ≤ R.γ_max) :
    qBarTerm β η lam ≤ 1 / paramS β R.κ R.γ_flat R.γ_max := by
  set s : ℝ := paramS β R.κ R.γ_flat R.γ_max; obtain ⟨_, hgmax, hκ⟩ := R.pos_of_mem_U hw
  have hs0 := paramS_pos R hw hβ0 hβ1; have hi4 := i4UpperFactor_bounds hβ0 hβ1 hs0 hs4
  have hη_pos := eta_pos_of_mem_intervalI4 R hw hβ0 hβ1 hη
  rw [intervalI4_def, Set.mem_Ioo] at hη
  have h2s_lt : 2 * s < η * R.γ := by
    have hgf : R.γ_flat / R.γ_max ≤ R.κ ^ (1 / 2 : ℝ) := (div_le_iff₀ hgmax).mpr R.item2_scales.2.1
    have hD1 := paramD1_ge_two hβ0 hβ1; have hD2 := paramD2_pos hβ0 hβ1
    have h2s_le : 2 * s ≤ (paramD1 β * R.κ ^ (5 / 32 : ℝ) + paramD2 β * R.κ ^ (15 / 32 : ℝ)) *
        (2 / R.γ_max) * (R.κ ^ (1 / 32 : ℝ) * R.γ_max) :=
      calc 2 * s = 2 * (paramD1 β * R.κ ^ (3 / 16 : ℝ) + paramD2 β * (R.γ_flat / R.γ_max)) := by
            dsimp [s]; rw [paramS_def]
        _ ≤ 2 * (paramD1 β * R.κ ^ (3 / 16 : ℝ) + paramD2 β * R.κ ^ (1 / 2 : ℝ)) := by gcongr
        _ = _ := by
            rw [show R.κ ^ (3 / 16 : ℝ) = R.κ ^ (5 / 32 : ℝ) * R.κ ^ (1 / 32 : ℝ) by
              rw [← Real.rpow_add hκ]; norm_num,
              show R.κ ^ (1 / 2 : ℝ) = R.κ ^ (15 / 32 : ℝ) * R.κ ^ (1 / 32 : ℝ) by
              rw [← Real.rpow_add hκ]; norm_num]; field_simp [hgmax.ne']
    linarith [mul_lt_mul_of_pos_right hη.1 (mul_pos (Real.rpow_pos_of_pos hκ (1 / 32 : ℝ)) hgmax),
      mul_le_mul_of_nonneg_left R.item2_scales.2.2.1 hη_pos.le]
  have hx_lo : 2 * s ≤ η * lam := h2s_lt.le.trans (mul_le_mul_of_nonneg_left hlam_lo hη_pos.le)
  have hx_hi : η * lam < i4UpperFactor β s :=
    (mul_le_mul_of_nonneg_left hlam_hi hη_pos.le).trans_lt ((lt_div_iff₀ hgmax).mp hη.2)
  have hQ := i4Quad_lt_zero_of_bounds hβ0 hβ1 hs0 hs4
    (i4Quad_two_mul_lt_zero hβ0 hβ1 hs0 hs4) hx_lo hx_hi
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hmul : (1 - β) * (η * lam) < 2 * (1 + β) := by
    simpa only [mul_div_cancel₀ _ h1mb.ne'] using mul_lt_mul_of_pos_left (hx_hi.trans hi4.2) h1mb
  have hx_pos : 0 < η * lam := lt_of_lt_of_le (by positivity) hx_lo
  rw [i4Quad_eq_sub] at hQ; rw [qBarTerm_def]; exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Positivity `0 < qBar hd β η lam` on the stable eigenvalue range. -/
theorem qBar_pos {d : ℕ} (hd : 2 ≤ d) {β η : ℝ} {lam : Fin (d - 1) → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hx0 : ∀ i, 0 < η * lam i)
    (hx1 : ∀ i, η * lam i < 2 * (1 + β) / (1 - β)) : 0 < qBar hd β η lam := by
  rw [qBar_def, inv_pos, Finset.lt_sup'_iff]
  exact ⟨⟨0, by omega⟩, Finset.mem_univ _, qBarTerm_pos hβ0 hβ1 (hx0 _) (hx1 _)⟩

/-- Upper bound `qBar hd β η lam ≤ 1 / 2` on the stable eigenvalue range. -/
theorem qBar_le_half {d : ℕ} (hd : 2 ≤ d) {β η : ℝ} {lam : Fin (d - 1) → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hx0 : ∀ i, 0 < η * lam i)
    (hx1 : ∀ i, η * lam i < 2 * (1 + β) / (1 - β)) : qBar hd β η lam ≤ 1 / 2 := by
  have h2 := (two_le_qBarTerm hβ0 hβ1 (hx0 ⟨0, by omega⟩) (hx1 ⟨0, by omega⟩)).trans
    (Finset.le_sup' (fun i ↦ qBarTerm β η (lam i)) (Finset.mem_univ ⟨0, by omega⟩))
  rw [qBar_def, one_div]; exact inv_anti₀ two_pos h2

/-- Lower bound `paramS β R.κ R.γ_flat R.γ_max ≤ qBar R.hd β η lam` for `η ∈ intervalI4`
(`eq: inequality for I 5`, `tex/appendix/momentum_lemmas.tex:2460`). -/
theorem paramS_le_qBar_of_mem_intervalI4 {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) {β η : ℝ} {lam : Fin (d - 1) → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI4 β R.γ_max R.γ_flat R.κ)
    (hlam : ∀ i, R.γ ≤ lam i ∧ lam i ≤ R.γ_max) :
    paramS β R.κ R.γ_flat R.γ_max ≤ qBar R.hd β η lam := by
  set s : ℝ := paramS β R.κ R.γ_flat R.γ_max
  have hs0 := paramS_pos R hw hβ0 hβ1; have hi4 := i4UpperFactor_bounds hβ0 hβ1 hs0 hs4
  have hgmax := (R.pos_of_mem_U hw).2.1; have hη_pos := eta_pos_of_mem_intervalI4 R hw hβ0 hβ1 hη
  rw [intervalI4_def, Set.mem_Ioo] at hη
  have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by have := R.hd; omega⟩⟩
  have hsup_le := Finset.sup'_le hne (fun i ↦ qBarTerm β η (lam i)) fun i _ ↦
    qBarTerm_le_inv_of_mem_intervalI4 R hw hβ0 hβ1 hs4
      (by rw [intervalI4_def, Set.mem_Ioo]; exact hη) (hlam i).1 (hlam i).2
  have hsup_pos : 0 < Finset.univ.sup' hne (fun i ↦ qBarTerm β η (lam i)) := by
    let i0 : Fin (d - 1) := ⟨0, by have := R.hd; omega⟩
    exact lt_of_lt_of_le (qBarTerm_pos hβ0 hβ1 (mul_pos hη_pos (R.γ_pos.trans_le (hlam i0).1))
      ((mul_le_mul_of_nonneg_left (hlam i0).2 hη_pos.le).trans_lt
        (((lt_div_iff₀ hgmax).mp hη.2).trans hi4.2)))
      (Finset.le_sup' (fun i ↦ qBarTerm β η (lam i)) (Finset.mem_univ i0))
  rw [qBar_def, ← one_div_one_div s, one_div]; exact inv_anti₀ hsup_pos hsup_le

/-- Under `4 * s ≤ (1 - β) ^ 2`, we have `1 < i4UpperFactor β s`. -/
theorem one_lt_i4UpperFactor_of_four_mul_le {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs0 : 0 < s) (hs4 : 4 * s ≤ (1 - β) ^ 2) : 1 < i4UpperFactor β s := by
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1; have hs4' : 4 * s ≤ 1 - β := hs4.trans (by nlinarith)
  have hc2 := i4QuadC2_pos hβ0 hβ1 hs0 hs4'
  have hQ1 : i4Quad (1 / s) β 1 < 0 := by
    have hu2 : 4 ≤ (1 / s) * (1 - β) ^ 2 := by rw [one_div_mul_eq_div, le_div_iff₀ hs0]; exact hs4
    rw [i4Quad_eq_sub]
    linarith [show 0 < 1 + 11 * β + 2 * β ^ 2 + 4 * β ^ 2 * (1 - β) by positivity,
      show 4 * (1 + 3 * β) ≤ 1 / s * (1 * (1 - β) ^ 2 * (2 * (1 + β) - (1 - β) * 1)) by
        nlinarith,
      show 4 * (1 + 3 * β) - ((2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * 1 ^ 2 +
          2 * (1 - β ^ 2) * 1 + 2 * (1 - β) ^ 2 * (1 + β)) =
        1 + 11 * β + 2 * β ^ 2 + 4 * β ^ 2 * (1 - β) by ring]
  have hlin_lt := (abs_lt.mp (abs_i4Lin_lt_of_i4Quad_neg hβ0 hβ1 hs0 hs4' hQ1)).2
  rw [← i4UpperFactor_linear_eq hc2.ne'] at hlin_lt
  exact lt_of_mul_lt_mul_left (by linarith) (by positivity : 0 ≤ 2 * i4QuadC2 (1 / s) β)

/-- Explicit membership `1 / R.γ_max ∈ intervalI` and nonemptiness of `intervalI` under smallness
hypotheses. -/
theorem mem_intervalI_nonempty_of_small {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ (1 - β) ^ 2)
    (hsmall1 : 2 * (paramD1 β * R.κ ^ (5 / 32 : ℝ) + paramD2 β * R.κ ^ (15 / 32 : ℝ)) < 1)
    (hsmall2 : 16 * (1 + 6 * paramC β) * R.γ_flat < R.γ_max)
    (hsmall3 : (8 * β * paramC β + 2 * β * (1 + 6 * paramC β)) * R.γ_flat < (1 - β) * R.γ_max) :
    1 / R.γ_max ∈ intervalI β R.γ_max R.γ_flat R.κ ∧
      (intervalI β R.γ_max R.γ_flat R.κ).Nonempty := by
  obtain ⟨hgf, hgmax, hκ⟩ := R.pos_of_mem_U hw
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1; have hC := paramC_ge_six hβ0 hβ1
  have hη_pos : 0 < 1 / R.γ_max := one_div_pos.mpr hgmax
  have hk32 : R.κ ^ (1 / 32 : ℝ) ≤ (200 : ℝ)⁻¹ :=
    le_of_mul_le_mul_right (by linarith [R.item2_scales.2.2.1, R.item2_scales.2.2.2]) hgmax
  have hk16 : R.κ ^ (1 / 16 : ℝ) ≤ (200 : ℝ)⁻¹ ^ 2 := by
    rw [← show (R.κ ^ (1 / 32 : ℝ)) ^ 2 = R.κ ^ (1 / 16 : ℝ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul R.κ_nonneg]; norm_num]
    exact pow_le_pow_left₀ (Real.rpow_nonneg R.κ_nonneg _) hk32 2
  have hmem : 1 / R.γ_max ∈ intervalI β R.γ_max R.γ_flat R.κ := by
    rw [intervalI_def, intervalI1_def, intervalI2_def, intervalI3_def, intervalI4_def]
    refine ⟨⟨⟨⟨div_lt_div_of_pos_right (by linarith) hgmax,
        (div_lt_div_iff₀ hgmax (mul_pos h1mb hgmax)).mpr (by nlinarith)⟩,
      ⟨hη_pos, one_div_lt_one_div_of_lt (by positivity) hsmall2⟩⟩,
      ⟨hη_pos, (div_lt_div_iff₀ hgmax (by positivity)).mpr (by linarith)⟩⟩, ⟨?_,
      div_lt_div_of_pos_right
        (one_lt_i4UpperFactor_of_four_mul_le hβ0 hβ1 (paramS_pos R hw hβ0 hβ1) hs4) hgmax⟩⟩
    exact (div_lt_div_of_pos_right hsmall1 hgmax).trans_eq' (by ring)
  exact ⟨hmem, ⟨1 / R.γ_max, hmem⟩⟩

end Papers.arxiv_2609_30957
