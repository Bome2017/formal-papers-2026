module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nahidul Hasan Sabit, Faija Anjum,
   "Stability of Partitions Induced by Nearest-Center Assignment Under Perturbations",
   arXiv:2604.15578, https://arxiv.org/abs/2604.15578. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15578.DeterministicStability

/-!
# Instability Constructions and Counterexamples

Planar instability constructions and counterexamples for nearest-center assignment with fixed
centers `c₁ = (-1, 0)` and `c₂ = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`, proved both for arbitrary
deterministic tie-breaking rules (`IsNearestCenterRule`) and for the canonical smallest-index and
two-center specializations (`nearestCenterAssign`, `twoCenterAssign`), together with exact
many-point switching and disagreement counts, near-boundary margin and stability-radius sharpness,
and simultaneous group reassignment preserving the induced partition. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_15578.vec2`, `Papers.arxiv_2604_15578.planarCenter1`,
  `Papers.arxiv_2604_15578.planarCenter2`, `Papers.arxiv_2604_15578.planarCenters`: planar
  point constructor and fixed centers `(-1, 0)` and `(1, 0)` with vertical decision boundary
  `x = 0` (`assign_planar_vec2_of_neg`, `assign_planar_vec2_of_pos`).
- `Papers.arxiv_2604_15578.singleSwitchConfig`,
  `Papers.arxiv_2604_15578.exists_single_switch_instability_rule`,
  `Papers.arxiv_2604_15578.exists_single_switch_instability_nearestCenter`,
  `Papers.arxiv_2604_15578.exists_single_switch_instability_twoCenter`: single-point instability
  with anchored clusters.
- `Papers.arxiv_2604_15578.manySwitchConfig`,
  `Papers.arxiv_2604_15578.card_switchedIndexSet_manySwitchConfig`,
  `Papers.arxiv_2604_15578.card_disagreeingPairs_manySwitchConfig`,
  `Papers.arxiv_2604_15578.partitionDist_manySwitchConfig`,
  `Papers.arxiv_2604_15578.exists_many_switch_instability_rule`,
  `Papers.arxiv_2604_15578.exists_many_switch_instability_nearestCenter`,
  `Papers.arxiv_2604_15578.exists_many_switch_instability_twoCenter`: many-point switching
  configuration and arbitrary-multiplicity instability with anchored clusters.
- `Papers.arxiv_2604_15578.ruleMinMargin_singleSwitchConfig`,
  `Papers.arxiv_2604_15578.stabilityRadius_singleSwitchConfig`,
  `Papers.arxiv_2604_15578.exists_small_margin_instability_rule`,
  `Papers.arxiv_2604_15578.exists_small_margin_instability_nearestCenter`,
  `Papers.arxiv_2604_15578.exists_small_margin_instability_twoCenter`: instability from
  arbitrarily small positive margins under arbitrarily small perturbations and exact attainment of
  the half-minimum-margin stability radius bound.
- `Papers.arxiv_2604_15578.exists_assign_switch_all_with_partition_eq_rule`,
  `Papers.arxiv_2604_15578.exists_assign_switch_all_with_partition_eq`,
  `Papers.arxiv_2604_15578.exists_assign_switch_all_with_partition_eq_twoCenter`: simultaneous
  reassignment of all indices across distinct centers while preserving a two-block induced
  partition.

## Source correspondence

From `main.tex` (`arXiv:2604.15578`, Section 6, Section 9.4, and
Sections 1 & 10):
- Section 6 planar setup (`c₁ = (-1, 0)`, `c₂ = (1, 0)`, vertical boundary `x = 0`):
  `vec2`, `planarCenter1`, `planarCenter2`, `planarCenters`, `assign_planar_vec2_of_neg`,
  `assign_planar_vec2_of_pos`.
- Section 6.1 Proposition (Single-point instability with anchored clusters):
  `singleSwitchConfig`, `norm_singleSwitchConfig_sub_neg`,
  `rulePartition_singleSwitchConfig_neg_ne`, `exists_single_switch_instability_rule`,
  `exists_single_switch_instability_nearestCenter`, `exists_single_switch_instability_twoCenter`.
- Section 6.2 Proposition & Section 9.4 (Many-point instability and many-point switching
  configuration): `manySwitchConfig`, `norm_manySwitchConfig_sub_neg`,
  `card_switchedIndexSet_manySwitchConfig`, `rulePartition_manySwitchConfig_neg_ne`,
  `card_disagreeingPairs_manySwitchConfig`, `partitionDist_manySwitchConfig`,
  `exists_many_switch_instability_rule`, `exists_many_switch_instability_nearestCenter`,
  `exists_many_switch_instability_twoCenter`.
- Section 6.3 Proposition (Instability from near-boundary configurations):
  `ruleMinMargin_singleSwitchConfig`, `minMargin_singleSwitchConfig`,
  `twoCenterMinMargin_singleSwitchConfig`, `stabilityRadius_singleSwitchConfig`,
  `exists_small_margin_instability_rule`, `exists_small_margin_instability_nearestCenter`,
  `exists_small_margin_instability_twoCenter`.
- Section 1 (`main.tex:46`), Section 6 (`main.tex:425`), and Section 10 (`main.tex:814`)
  (Simultaneous group reassignment preserving the induced partition):
  `exists_assign_switch_all_with_partition_eq_rule`,
  `exists_assign_switch_all_with_partition_eq`,
  `exists_assign_switch_all_with_partition_eq_twoCenter`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2604_15578

/-! ### Planar Coordinates, Fixed Centers, and Vertical Decision Boundary -/

/-- Planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
/-- Defining equation for `vec2`. -/
lemma vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := by rfl
/-- First coordinate of `vec2 x y`. -/
@[simp] lemma vec2_ofLp_zero (x y : ℝ) : (vec2 x y).ofLp 0 = x := by rfl
/-- Second coordinate of `vec2 x y`. -/
@[simp] lemma vec2_ofLp_one (x y : ℝ) : (vec2 x y).ofLp 1 = y := by rfl

/-- Coordinatewise subtraction of planar points constructed via `vec2`. -/
lemma vec2_sub_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl

/-- Squared Euclidean norm of `vec2 x y`. -/
lemma norm_vec2_sq (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

/-- Euclidean norm of `vec2 x y`. -/
@[simp]
lemma norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_vec2_sq]

/-- Euclidean distance between two planar points `vec2 x₁ y₁` and `vec2 x₂ y₂`. -/
@[simp]
lemma norm_vec2_sub_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ‖vec2 x₁ y₁ - vec2 x₂ y₂‖ = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [vec2_sub_vec2, norm_vec2]

/-- Distance between two planar points sharing the same second coordinate equals `|x₁ - x₂|`. -/
lemma norm_vec2_sub_vec2_same_snd (x₁ x₂ y : ℝ) :
    ‖vec2 x₁ y - vec2 x₂ y‖ = |x₁ - x₂| := by
  rw [norm_vec2_sub_vec2, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

/-- Left fixed planar center `c₁ = (-1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCenter1 : EuclideanSpace ℝ (Fin 2) := vec2 (-1) 0
/-- Defining equation for `planarCenter1`. -/
lemma planarCenter1_def : planarCenter1 = vec2 (-1) 0 := by rfl

/-- Right fixed planar center `c₂ = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCenter2 : EuclideanSpace ℝ (Fin 2) := vec2 1 0
/-- Defining equation for `planarCenter2`. -/
lemma planarCenter2_def : planarCenter2 = vec2 1 0 := by rfl

/-- The two-center family `![(-1, 0), (1, 0)]` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCenters : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![planarCenter1, planarCenter2]
/-- Defining equation for `planarCenters`. -/
lemma planarCenters_def : planarCenters = ![planarCenter1, planarCenter2] := by rfl
/-- Evaluation of `planarCenters` at index `0`. -/
@[simp] lemma planarCenters_zero : planarCenters 0 = planarCenter1 := by rfl
/-- Evaluation of `planarCenters` at index `1`. -/
@[simp] lemma planarCenters_one : planarCenters 1 = planarCenter2 := by rfl

/-- The two centers in `planarCenters` are distinct. -/
lemma injective_planarCenters : Function.Injective planarCenters := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl |
    (have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hij
     simp [planarCenter1_def, planarCenter2_def] at h; norm_num at h)

private lemma norm_sub_planarCenter1_lt_of_neg {x y : ℝ} (hx : x < 0) :
    ‖vec2 x y - planarCenter1‖ < ‖vec2 x y - planarCenter2‖ := by
  rw [planarCenter1_def, planarCenter2_def, norm_vec2_sub_vec2, norm_vec2_sub_vec2]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

private lemma norm_sub_planarCenter2_lt_of_pos {x y : ℝ} (hx : 0 < x) :
    ‖vec2 x y - planarCenter2‖ < ‖vec2 x y - planarCenter1‖ := by
  rw [planarCenter1_def, planarCenter2_def, norm_vec2_sub_vec2, norm_vec2_sub_vec2]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- Every deterministic nearest-center rule for `planarCenters` assigns points in the open left
half-plane `x < 0` to center `0`. -/
theorem assign_planar_vec2_of_neg {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {x y : ℝ} (hx : x < 0) :
    assign (vec2 x y) = 0 := by
  refine assign_eq_of_strict hassign fun j hj ↦ ?_
  fin_cases j
  · exact absurd rfl hj
  · simpa using norm_sub_planarCenter1_lt_of_neg hx

/-- Every deterministic nearest-center rule for `planarCenters` assigns points in the open right
half-plane `0 < x` to center `1`. -/
theorem assign_planar_vec2_of_pos {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {x y : ℝ} (hx : 0 < x) :
    assign (vec2 x y) = 1 := by
  refine assign_eq_of_strict hassign fun j hj ↦ ?_
  fin_cases j
  · simpa using norm_sub_planarCenter2_lt_of_pos hx
  · exact absurd rfl hj

/-- Canonical `nearestCenterAssign planarCenters` assigns `vec2 x y` to `0` when `x < 0`. -/
lemma nearestCenterAssign_planarCenters_vec2_of_neg {x y : ℝ} (hx : x < 0) :
    nearestCenterAssign planarCenters (vec2 x y) = 0 :=
  assign_planar_vec2_of_neg (isNearestCenterRule_nearestCenterAssign planarCenters) hx

/-- Canonical `nearestCenterAssign planarCenters` assigns `vec2 x y` to `1` when `0 < x`. -/
lemma nearestCenterAssign_planarCenters_vec2_of_pos {x y : ℝ} (hx : 0 < x) :
    nearestCenterAssign planarCenters (vec2 x y) = 1 :=
  assign_planar_vec2_of_pos (isNearestCenterRule_nearestCenterAssign planarCenters) hx

/-! ### Single-Point Instability with Anchored Clusters -/

/-- Three-point planar configuration `((-2, 0), (2, 0), (δ, 0))` consisting of two fixed anchor
points and one boundary-probing point at horizontal offset `δ`. -/
noncomputable def singleSwitchConfig (δ : ℝ) : PointConfig 2 3 :=
  ![vec2 (-2) 0, vec2 2 0, vec2 δ 0]
/-- Defining equation for `singleSwitchConfig`. -/
lemma singleSwitchConfig_def (δ : ℝ) :
    singleSwitchConfig δ = ![vec2 (-2) 0, vec2 2 0, vec2 δ 0] := by rfl
/-- First anchor point of `singleSwitchConfig δ`. -/
@[simp] lemma singleSwitchConfig_zero (δ : ℝ) : singleSwitchConfig δ 0 = vec2 (-2) 0 := by rfl
/-- Second anchor point of `singleSwitchConfig δ`. -/
@[simp] lemma singleSwitchConfig_one (δ : ℝ) : singleSwitchConfig δ 1 = vec2 2 0 := by rfl
/-- Boundary-probing third point of `singleSwitchConfig δ`. -/
@[simp] lemma singleSwitchConfig_two (δ : ℝ) : singleSwitchConfig δ 2 = vec2 δ 0 := by rfl

/-- For `0 ≤ δ`, reflecting the third point from `(δ, 0)` to `(-δ, 0)` produces sup-norm
perturbation distance `2 * δ`. -/
theorem norm_singleSwitchConfig_sub_neg {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖singleSwitchConfig δ - singleSwitchConfig (-δ)‖ = 2 * δ := by
  apply le_antisymm
  · rw [norm_sub_le_iff _ _ (by linarith)]
    intro i; fin_cases i
    · simp; linarith
    · simp; linarith
    · change ‖singleSwitchConfig δ 2 - singleSwitchConfig (-δ) 2‖ ≤ 2 * δ
      rw [singleSwitchConfig_two, singleSwitchConfig_two, norm_vec2_sub_vec2_same_snd,
        sub_neg_eq_add, abs_of_nonneg (by linarith)]
      linarith
  · have h2 := norm_apply_sub_le (singleSwitchConfig δ) (singleSwitchConfig (-δ)) 2
    simp only [singleSwitchConfig_two, norm_vec2_sub_vec2_same_snd, sub_neg_eq_add] at h2
    rw [abs_of_nonneg (by linarith)] at h2; linarith

/-- For `0 < δ`, reflecting `(δ, 0)` to `(-δ, 0)` changes the partition induced by any
deterministic nearest-center rule for `planarCenters`. -/
theorem rulePartition_singleSwitchConfig_neg_ne {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {δ : ℝ} (hδ : 0 < δ) :
    rulePartition assign (singleSwitchConfig (-δ)) ≠
      rulePartition assign (singleSwitchConfig δ) := by
  intro heq
  have h12_pos : (rulePartition assign (singleSwitchConfig δ)).part 1 =
      (rulePartition assign (singleSwitchConfig δ)).part 2 := by
    rw [rulePartition_part_eq_iff, singleSwitchConfig_one, singleSwitchConfig_two,
      assign_planar_vec2_of_pos hassign two_pos, assign_planar_vec2_of_pos hassign hδ]
  have h12_neg : (rulePartition assign (singleSwitchConfig (-δ))).part 1 =
      (rulePartition assign (singleSwitchConfig (-δ))).part 2 :=
    (congr_arg (fun P : IndexPartition 3 ↦ P.part 1 = P.part 2) heq.symm).mp h12_pos
  rw [rulePartition_part_eq_iff, singleSwitchConfig_one, singleSwitchConfig_two,
    assign_planar_vec2_of_pos hassign two_pos,
    assign_planar_vec2_of_neg hassign (neg_lt_zero.mpr hδ)] at h12_neg
  simp at h12_neg

/-- Single-point instability with anchored clusters for any deterministic nearest-center rule: for
every `ε > 0`, there exist `n ≥ 3` and configurations `X, X'` within `ε` such that at least one
index switches its assigned center and `rulePartition assign X' ≠ rulePartition assign X`. -/
theorem exists_single_switch_instability_rule {ε : ℝ} (hε : 0 < ε)
    {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) :
    ∃ (n : ℕ) (_ : 3 ≤ n) (X X' : PointConfig 2 n),
      ‖X - X'‖ ≤ ε ∧ (∃ i : Fin n, assign (X' i) ≠ assign (X i)) ∧
        rulePartition assign X' ≠ rulePartition assign X := by
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  refine ⟨3, le_rfl, singleSwitchConfig δ, singleSwitchConfig (-δ), ?_, ⟨2, ?_⟩,
    rulePartition_singleSwitchConfig_neg_ne hassign hδ_pos⟩
  · rw [norm_singleSwitchConfig_sub_neg hδ_pos.le]; linarith
  · rw [singleSwitchConfig_two, singleSwitchConfig_two,
      assign_planar_vec2_of_neg hassign (neg_lt_zero.mpr hδ_pos),
      assign_planar_vec2_of_pos hassign hδ_pos]
    decide

/-- Single-point instability with anchored clusters for canonical `nearestCenterAssign` and
`nearestCenterPartition`. -/
theorem exists_single_switch_instability_nearestCenter {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 3 ≤ n) (X X' : PointConfig 2 n),
      ‖X - X'‖ ≤ ε ∧
        (∃ i : Fin n,
          nearestCenterAssign planarCenters (X' i) ≠ nearestCenterAssign planarCenters (X i)) ∧
        nearestCenterPartition planarCenters X' ≠ nearestCenterPartition planarCenters X := by
  simpa only [rulePartition_nearestCenterAssign] using
    exists_single_switch_instability_rule hε
      (isNearestCenterRule_nearestCenterAssign planarCenters)

/-- Single-point instability with anchored clusters for `twoCenterAssign` and `twoCenterPartition`.
-/
theorem exists_single_switch_instability_twoCenter {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 3 ≤ n) (X X' : PointConfig 2 n),
      ‖X - X'‖ ≤ ε ∧
        (∃ i : Fin n,
          twoCenterAssign planarCenter1 planarCenter2 (X' i) ≠
            twoCenterAssign planarCenter1 planarCenter2 (X i)) ∧
        twoCenterPartition planarCenter1 planarCenter2 X' ≠
          twoCenterPartition planarCenter1 planarCenter2 X := by
  obtain ⟨n, hn, X, X', hnorm, hsw, hpart⟩ := exists_single_switch_instability_nearestCenter hε
  refine ⟨n, hn, X, X', hnorm, ?_, ?_⟩
  · simpa only [twoCenterAssign_eq_nearestCenterAssign, planarCenters_def] using hsw
  · simpa only [twoCenterPartition_eq_nearestCenterPartition, planarCenters_def] using hpart

/-! ### Many-Point Instability and Many-Point Switching Configuration -/

/-- Anchored `(m + 2)`-point planar configuration with anchors `(-2, 0)` at `0` and `(2, 0)` at `1`,
and `m` vertical-column points `(δ, i + 1)` at indices `2 + i` (`i : Fin m`). -/
noncomputable def manySwitchConfig (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if (i : ℕ) = 0 then vec2 (-2) 0
  else if (i : ℕ) = 1 then vec2 2 0
  else vec2 δ (((i : ℕ) - 2 : ℕ) + 1)
/-- Defining equation for `manySwitchConfig`. -/
lemma manySwitchConfig_def (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) :
    manySwitchConfig m δ i =
      if (i : ℕ) = 0 then vec2 (-2) 0
      else if (i : ℕ) = 1 then vec2 2 0
      else vec2 δ (((i : ℕ) - 2 : ℕ) + 1) := by rfl
/-- Evaluation of `manySwitchConfig m δ` at anchor index `0`. -/
@[simp] lemma manySwitchConfig_zero (m : ℕ) (δ : ℝ) :
    manySwitchConfig m δ 0 = vec2 (-2) 0 := by simp [manySwitchConfig]
/-- Evaluation of `manySwitchConfig m δ` at anchor index `1`. -/
@[simp] lemma manySwitchConfig_one (m : ℕ) (δ : ℝ) :
    manySwitchConfig m δ 1 = vec2 2 0 := by simp [manySwitchConfig]
/-- Evaluation of `manySwitchConfig m δ` at switching index `i + 2` (`i : Fin m`). -/
@[simp] lemma manySwitchConfig_add_two (m : ℕ) (δ : ℝ) (i : Fin m) :
    manySwitchConfig m δ ⟨(i : ℕ) + 2, by omega⟩ = vec2 δ ((i : ℝ) + 1) := by
  simp [manySwitchConfig]

/-- For `1 ≤ m` and `0 ≤ δ`, reflecting all `m` switching points of `manySwitchConfig m δ` across
`x = 0` yields sup-norm perturbation distance `2 * δ`. -/
theorem norm_manySwitchConfig_sub_neg {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖manySwitchConfig m δ - manySwitchConfig m (-δ)‖ = 2 * δ := by
  apply le_antisymm
  · rw [norm_sub_le_iff _ _ (by linarith)]
    intro i; rw [manySwitchConfig_def, manySwitchConfig_def]
    split_ifs
    · simp; linarith
    · simp; linarith
    · rw [norm_vec2_sub_vec2_same_snd, sub_neg_eq_add, abs_of_nonneg (by linarith)]; linarith
  · let idx₂ : Fin (m + 2) := ⟨(0 : ℕ) + 2, by omega⟩
    have h2 := norm_apply_sub_le (manySwitchConfig m δ) (manySwitchConfig m (-δ)) idx₂
    have heval : manySwitchConfig m δ idx₂ = vec2 δ 1 ∧
        manySwitchConfig m (-δ) idx₂ = vec2 (-δ) 1 := by simp [idx₂, manySwitchConfig_def]
    rw [heval.1, heval.2, norm_vec2_sub_vec2_same_snd, sub_neg_eq_add,
      abs_of_nonneg (by linarith)] at h2
    linarith

private lemma assign_manySwitchConfig_of_two_le {m : ℕ}
    {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {δ : ℝ} (hδ : 0 < δ)
    {i : Fin (m + 2)} (hi : 2 ≤ (i : ℕ)) :
    assign (manySwitchConfig m δ i) = 1 ∧ assign (manySwitchConfig m (-δ) i) = 0 := by
  have h0 : (i : ℕ) ≠ 0 := by omega
  have h1 : (i : ℕ) ≠ 1 := by omega
  simp only [manySwitchConfig_def, h0, h1, ↓reduceIte]
  exact ⟨assign_planar_vec2_of_pos hassign hδ,
    assign_planar_vec2_of_neg hassign (neg_lt_zero.mpr hδ)⟩

/-- Exactly `m` indices change their assigned center between `manySwitchConfig m δ` and
`manySwitchConfig m (-δ)` for `0 < δ` under any deterministic nearest-center rule. -/
theorem card_switchedIndexSet_manySwitchConfig (m : ℕ)
    {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {δ : ℝ} (hδ : 0 < δ) :
    (switchedIndexSet (fun i ↦ assign (manySwitchConfig m δ i))
      (fun i ↦ assign (manySwitchConfig m (-δ) i))).card = m := by
  let f (k : Fin m) : Fin (m + 2) := ⟨(k : ℕ) + 2, by omega⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Fin.ext (Nat.add_right_cancel (congr_arg Fin.val hab))
  have hset : switchedIndexSet (fun i ↦ assign (manySwitchConfig m δ i))
      (fun i ↦ assign (manySwitchConfig m (-δ) i)) = Finset.univ.image f := by
    ext i; rw [mem_switchedIndexSet_iff, Finset.mem_image]
    constructor
    · intro hne
      by_cases hi0 : (i : ℕ) = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        rw [hi_eq, manySwitchConfig_zero, manySwitchConfig_zero] at hne
        exact absurd rfl hne
      · by_cases hi1 : (i : ℕ) = 1
        · have hi_eq : i = 1 := Fin.ext hi1
          rw [hi_eq, manySwitchConfig_one, manySwitchConfig_one] at hne
          exact absurd rfl hne
        · refine ⟨⟨(i : ℕ) - 2, by omega⟩, Finset.mem_univ _,
            Fin.ext (by change ((i : ℕ) - 2) + 2 = (i : ℕ); omega)⟩
    · rintro ⟨k, _, rfl⟩
      have hsw := assign_manySwitchConfig_of_two_le hassign hδ
        (i := f k) (by change 2 ≤ (k : ℕ) + 2; omega)
      rw [hsw.1, hsw.2]; decide
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ m` and `0 < δ`, reflecting the `m` column points of `manySwitchConfig m δ` across
`x = 0` alters the partition induced by any deterministic nearest-center rule. -/
theorem rulePartition_manySwitchConfig_neg_ne {m : ℕ} (hm : 1 ≤ m)
    {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {δ : ℝ} (hδ : 0 < δ) :
    rulePartition assign (manySwitchConfig m (-δ)) ≠
      rulePartition assign (manySwitchConfig m δ) := by
  intro heq
  let idx₂ : Fin (m + 2) := ⟨2, by omega⟩
  have hsw := assign_manySwitchConfig_of_two_le hassign hδ (i := idx₂) (by dsimp [idx₂]; omega)
  have hpos : (rulePartition assign (manySwitchConfig m δ)).part 1 =
      (rulePartition assign (manySwitchConfig m δ)).part idx₂ := by
    rw [rulePartition_part_eq_iff, manySwitchConfig_one,
      assign_planar_vec2_of_pos hassign two_pos, hsw.1]
  have hneg : (rulePartition assign (manySwitchConfig m (-δ))).part 1 =
      (rulePartition assign (manySwitchConfig m (-δ))).part idx₂ :=
    (congr_arg (fun P : IndexPartition (m + 2) ↦ P.part 1 = P.part idx₂) heq.symm).mp hpos
  rw [rulePartition_part_eq_iff, manySwitchConfig_one,
    assign_planar_vec2_of_pos hassign two_pos, hsw.2] at hneg
  simp at hneg

/-- Exact count of disagreeing index pairs between `manySwitchConfig m δ` (`P = {{0}, {1, ≥2}}`)
and `manySwitchConfig m (-δ)` (`P' = {{0, ≥2}, {1}}`): exactly `2 * m` ordered pairs disagree. -/
theorem card_disagreeingPairs_manySwitchConfig (m : ℕ)
    {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {δ : ℝ} (hδ : 0 < δ) :
    (disagreeingPairs (rulePartition assign (manySwitchConfig m δ))
      (rulePartition assign (manySwitchConfig m (-δ)))).card = 2 * m := by
  let f₀ (k : Fin m) : Fin (m + 2) × Fin (m + 2) := (0, ⟨(k : ℕ) + 2, by omega⟩)
  let f₁ (k : Fin m) : Fin (m + 2) × Fin (m + 2) := (1, ⟨(k : ℕ) + 2, by omega⟩)
  have hf₀_inj : Function.Injective f₀ := fun a b hab ↦
    Fin.ext (Nat.add_right_cancel (congr_arg (fun p ↦ (p.2 : ℕ)) hab))
  have hf₁_inj : Function.Injective f₁ := fun a b hab ↦
    Fin.ext (Nat.add_right_cancel (congr_arg (fun p ↦ (p.2 : ℕ)) hab))
  have h0_pos : assign (manySwitchConfig m δ 0) = 0 := by
    rw [manySwitchConfig_zero]; exact assign_planar_vec2_of_neg hassign (by norm_num)
  have h0_neg : assign (manySwitchConfig m (-δ) 0) = 0 := by
    rw [manySwitchConfig_zero]; exact assign_planar_vec2_of_neg hassign (by norm_num)
  have h1_pos : assign (manySwitchConfig m δ 1) = 1 := by
    rw [manySwitchConfig_one]; exact assign_planar_vec2_of_pos hassign two_pos
  have h1_neg : assign (manySwitchConfig m (-δ) 1) = 1 := by
    rw [manySwitchConfig_one]; exact assign_planar_vec2_of_pos hassign two_pos
  have hset : disagreeingPairs (rulePartition assign (manySwitchConfig m δ))
      (rulePartition assign (manySwitchConfig m (-δ))) =
        Finset.univ.image f₀ ∪ Finset.univ.image f₁ := by
    ext ⟨i, j⟩
    rw [mem_disagreeingPairs_iff_part, rulePartition_part_eq_iff, rulePartition_part_eq_iff,
      Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨hij, hdis⟩
      have hilt : (i : ℕ) < (j : ℕ) := hij
      by_cases hj2 : 2 ≤ (j : ℕ)
      · have hj := assign_manySwitchConfig_of_two_le hassign hδ (i := j) hj2
        by_cases hi0 : (i : ℕ) = 0
        · left; refine ⟨⟨(j : ℕ) - 2, by omega⟩, Finset.mem_univ _, Prod.ext
            (Fin.ext (by change 0 = (i : ℕ); omega))
            (Fin.ext (by change ((j : ℕ) - 2) + 2 = (j : ℕ); omega))⟩
        · by_cases hi1 : (i : ℕ) = 1
          · right; refine ⟨⟨(j : ℕ) - 2, by omega⟩, Finset.mem_univ _, Prod.ext
              (Fin.ext (by change 1 = (i : ℕ); omega))
              (Fin.ext (by change ((j : ℕ) - 2) + 2 = (j : ℕ); omega))⟩
          · have hi := assign_manySwitchConfig_of_two_le hassign hδ (i := i) (by omega)
            rw [hi.1, hj.1, hi.2, hj.2] at hdis; simp at hdis
      · have hi0 : i = 0 := Fin.ext (by change (i : ℕ) = 0; omega)
        have hj1 : j = 1 := Fin.ext (by change (j : ℕ) = 1; omega)
        rw [hi0, hj1, h0_pos, h1_pos, h0_neg, h1_neg] at hdis; simp at hdis
    · rintro (⟨k, _, heq⟩ | ⟨k, _, heq⟩)
      · injection heq with hi hj; subst hi hj
        let idxk : Fin (m + 2) := ⟨(k : ℕ) + 2, by omega⟩
        have hk := assign_manySwitchConfig_of_two_le hassign hδ
          (i := idxk) (by change 2 ≤ (k : ℕ) + 2; omega)
        refine ⟨by change 0 < (k : ℕ) + 2; omega, ?_⟩
        rw [h0_pos, hk.1, h0_neg, hk.2]; decide
      · injection heq with hi hj; subst hi hj
        let idxk : Fin (m + 2) := ⟨(k : ℕ) + 2, by omega⟩
        have hk := assign_manySwitchConfig_of_two_le hassign hδ
          (i := idxk) (by change 2 ≤ (k : ℕ) + 2; omega)
        refine ⟨by change 1 < (k : ℕ) + 2; omega, ?_⟩
        rw [h1_pos, hk.1, h1_neg, hk.2]; decide
  have hdisj : Disjoint (Finset.univ.image f₀) (Finset.univ.image f₁) := by
    rw [Finset.disjoint_left]; rintro p hp₀ hp₁
    rcases Finset.mem_image.mp hp₀ with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp₁ with ⟨b, _, hb⟩
    have hfst : (1 : ℕ) = 0 := congr_arg (fun q : Fin (m + 2) × Fin (m + 2) ↦ (q.1 : ℕ)) hb
    omega
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₀_inj,
    Finset.card_image_of_injective _ hf₁_inj, Finset.card_univ, Fintype.card_fin]
  omega

/-- Normalized partition distance between `manySwitchConfig m δ` and `manySwitchConfig m (-δ)`
equals `(2 * m) / (m + 2).choose 2` for `0 < δ`. -/
theorem partitionDist_manySwitchConfig (m : ℕ)
    {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {δ : ℝ} (hδ : 0 < δ) :
    partitionDist (rulePartition assign (manySwitchConfig m δ))
      (rulePartition assign (manySwitchConfig m (-δ))) =
      (2 * (m : ℝ)) / (((m + 2).choose 2 : ℕ) : ℝ) := by
  rw [partitionDist_def, card_disagreeingPairs_manySwitchConfig m hassign hδ]
  push_cast; rfl

/-- Many-point instability with anchored clusters for any deterministic nearest-center rule: for
every `ε > 0` and `m ≥ 1`, there exist `n ≥ 3` and configurations `X, X'` within `ε` such that at
least `m` indices change their assigned center and `rulePartition assign X' ≠
rulePartition assign X`. -/
theorem exists_many_switch_instability_rule {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
    {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) :
    ∃ (n : ℕ) (_ : 3 ≤ n) (X X' : PointConfig 2 n),
      ‖X - X'‖ ≤ ε ∧
        m ≤ (switchedIndexSet (fun i ↦ assign (X i)) (fun i ↦ assign (X' i))).card ∧
        rulePartition assign X' ≠ rulePartition assign X := by
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  refine ⟨m + 2, by omega, manySwitchConfig m δ, manySwitchConfig m (-δ), ?_, ?_,
    rulePartition_manySwitchConfig_neg_ne hm hassign hδ_pos⟩
  · rw [norm_manySwitchConfig_sub_neg hm hδ_pos.le]; linarith
  · rw [card_switchedIndexSet_manySwitchConfig m hassign hδ_pos]

/-- Many-point instability with anchored clusters for canonical `nearestCenterAssign` and
`nearestCenterPartition`. -/
theorem exists_many_switch_instability_nearestCenter {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (n : ℕ) (_ : 3 ≤ n) (X X' : PointConfig 2 n),
      ‖X - X'‖ ≤ ε ∧
        m ≤ (switchedIndexSet (fun i ↦ nearestCenterAssign planarCenters (X i))
          (fun i ↦ nearestCenterAssign planarCenters (X' i))).card ∧
        nearestCenterPartition planarCenters X' ≠ nearestCenterPartition planarCenters X := by
  simpa only [rulePartition_nearestCenterAssign] using
    exists_many_switch_instability_rule hε hm
      (isNearestCenterRule_nearestCenterAssign planarCenters)

/-- Many-point instability with anchored clusters for `twoCenterAssign` and `twoCenterPartition`. -/
theorem exists_many_switch_instability_twoCenter {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (n : ℕ) (_ : 3 ≤ n) (X X' : PointConfig 2 n),
      ‖X - X'‖ ≤ ε ∧
        m ≤ (switchedIndexSet (fun i ↦ twoCenterAssign planarCenter1 planarCenter2 (X i))
          (fun i ↦ twoCenterAssign planarCenter1 planarCenter2 (X' i))).card ∧
        twoCenterPartition planarCenter1 planarCenter2 X' ≠
          twoCenterPartition planarCenter1 planarCenter2 X := by
  obtain ⟨n, hn, X, X', hnorm, hsw, hpart⟩ := exists_many_switch_instability_nearestCenter hε hm
  refine ⟨n, hn, X, X', hnorm, ?_, ?_⟩
  · simpa only [twoCenterAssign_eq_nearestCenterAssign, planarCenters_def] using hsw
  · simpa only [twoCenterPartition_eq_nearestCenterPartition, planarCenters_def] using hpart

/-! ### Instability from Near-Boundary Configurations and Stability Radius Sharpness -/

private lemma inf'_erase_fin2_zero (f : Fin 2 → ℝ) :
    (Finset.univ.erase (0 : Fin 2)).inf'
      (erase_univ_nonempty_of_two_le (by omega : 2 ≤ 2) 0) f = f 1 := by
  have heq : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  simp [heq]

private lemma inf'_erase_fin2_one (f : Fin 2 → ℝ) :
    (Finset.univ.erase (1 : Fin 2)).inf'
      (erase_univ_nonempty_of_two_le (by omega : 2 ≤ 2) 1) f = f 0 := by
  have heq : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp [heq]

private lemma rulePointMargin_planar_horiz_of_neg {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {x : ℝ} (hx : x < 0) :
    rulePointMargin (by omega : 2 ≤ 2) planarCenters assign (vec2 x 0) =
      |x - 1| - |x + 1| := by
  rw [rulePointMargin_def]
  have hass : assign (vec2 x 0) = 0 := assign_planar_vec2_of_neg hassign hx
  simp only [hass, inf'_erase_fin2_zero, planarCenters_zero, planarCenters_one,
    planarCenter1_def, planarCenter2_def, norm_vec2_sub_vec2_same_snd, sub_neg_eq_add]

private lemma rulePointMargin_planar_horiz_of_pos {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {x : ℝ} (hx : 0 < x) :
    rulePointMargin (by omega : 2 ≤ 2) planarCenters assign (vec2 x 0) =
      |x + 1| - |x - 1| := by
  rw [rulePointMargin_def]
  have hass : assign (vec2 x 0) = 1 := assign_planar_vec2_of_pos hassign hx
  simp only [hass, inf'_erase_fin2_one, planarCenters_zero, planarCenters_one,
    planarCenter1_def, planarCenter2_def, norm_vec2_sub_vec2_same_snd, sub_neg_eq_add]

/-- For `0 < δ < 1`, the minimum margin of `singleSwitchConfig δ` with respect to `planarCenters`
equals `2 * δ` under any deterministic nearest-center rule. -/
theorem ruleMinMargin_singleSwitchConfig {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ruleMinMargin (by omega : 2 ≤ 2) (by omega : 1 ≤ 3) planarCenters assign
      (singleSwitchConfig δ) = 2 * δ := by
  have hm2 : rulePointMargin (by omega : 2 ≤ 2) planarCenters assign
      (singleSwitchConfig δ 2) = 2 * δ := by
    rw [singleSwitchConfig_two, rulePointMargin_planar_horiz_of_pos hassign hδ,
      abs_of_pos (by linarith), abs_of_neg (by linarith)]
    ring
  apply le_antisymm
  · exact (ruleMinMargin_le_rulePointMargin (by omega : 2 ≤ 2) (by omega : 1 ≤ 3)
      planarCenters assign (singleSwitchConfig δ) 2).trans_eq hm2
  · rw [ruleMinMargin_def, Finset.le_inf'_iff]
    intro i _; fin_cases i
    · change 2 * δ ≤ rulePointMargin _ planarCenters assign (singleSwitchConfig δ 0)
      rw [singleSwitchConfig_zero,
        rulePointMargin_planar_horiz_of_neg hassign (by norm_num : (-2 : ℝ) < 0)]
      norm_num; linarith
    · change 2 * δ ≤ rulePointMargin _ planarCenters assign (singleSwitchConfig δ 1)
      rw [singleSwitchConfig_one, rulePointMargin_planar_horiz_of_pos hassign two_pos]
      norm_num; linarith
    · exact hm2.ge

/-- Canonical `minMargin` of `singleSwitchConfig δ` equals `2 * δ` for `0 < δ < 1`. -/
lemma minMargin_singleSwitchConfig {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    minMargin (by omega : 2 ≤ 2) (by omega : 1 ≤ 3) planarCenters (singleSwitchConfig δ) =
      2 * δ := by
  rw [← ruleMinMargin_nearestCenterAssign]
  exact ruleMinMargin_singleSwitchConfig (isNearestCenterRule_nearestCenterAssign planarCenters)
    hδ hδ1

/-- Two-center minimum margin `twoCenterMinMargin` of `singleSwitchConfig δ` equals `2 * δ` for
`0 < δ < 1`. -/
lemma twoCenterMinMargin_singleSwitchConfig {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    twoCenterMinMargin (by omega : 1 ≤ 3) planarCenter1 planarCenter2 (singleSwitchConfig δ) =
      2 * δ := by
  rw [twoCenterMinMargin_eq_minMargin, ← planarCenters_def]
  exact minMargin_singleSwitchConfig hδ hδ1

/-- Exact attainment of the half-minimum-margin stability radius lower bound on
`singleSwitchConfig δ` (`0 < δ < 1`):
`stabilityRadius (rulePartition assign) (singleSwitchConfig δ)` equals
`ENNReal.ofReal δ = ENNReal.ofReal (ruleMinMargin ... / 2)`. -/
theorem stabilityRadius_singleSwitchConfig {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    stabilityRadius (rulePartition assign) (singleSwitchConfig δ) = ENNReal.ofReal δ := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    obtain ⟨r, hδr, hr_lt⟩ := exists_between hgt
    have hr_top : r ≠ ⊤ := ne_top_of_lt hr_lt
    have hδ_lt_r : δ < r.toReal := by
      have h1 := ENNReal.toReal_strict_mono hr_top hδr
      rwa [ENNReal.toReal_ofReal hδ.le] at h1
    let η : ℝ := r.toReal - δ
    have hη_eq : η = r.toReal - δ := rfl
    have hη : 0 < η := sub_pos.mpr hδ_lt_r
    let X' : PointConfig 2 3 := ![vec2 (-2) 0, vec2 2 0, vec2 (-η) 0]
    have hnorm : ‖singleSwitchConfig δ - X'‖ ≤ r.toReal := by
      rw [norm_sub_le_iff _ _ ENNReal.toReal_nonneg]
      intro i; fin_cases i
      · simp [X']
      · simp [X']
      · change ‖singleSwitchConfig δ 2 - vec2 (-η) 0‖ ≤ r.toReal
        rw [singleSwitchConfig_two, norm_vec2_sub_vec2_same_snd, sub_neg_eq_add,
          abs_of_pos (by linarith)]
        linarith
    have hlt_rad : ENNReal.ofReal ‖singleSwitchConfig δ - X'‖ <
        stabilityRadius (rulePartition assign) (singleSwitchConfig δ) :=
      (ENNReal.ofReal_le_ofReal hnorm).trans_lt (by rwa [ENNReal.ofReal_toReal hr_top])
    have heq := eq_of_ofReal_norm_sub_lt_stabilityRadius hlt_rad
    have h12_pos : (rulePartition assign (singleSwitchConfig δ)).part 1 =
        (rulePartition assign (singleSwitchConfig δ)).part 2 := by
      rw [rulePartition_part_eq_iff, singleSwitchConfig_one, singleSwitchConfig_two,
        assign_planar_vec2_of_pos hassign two_pos, assign_planar_vec2_of_pos hassign hδ]
    have h12_neg : (rulePartition assign X').part 1 = (rulePartition assign X').part 2 :=
      (congr_arg (fun P : IndexPartition 3 ↦ P.part 1 = P.part 2) heq.symm).mp h12_pos
    rw [rulePartition_part_eq_iff] at h12_neg
    change assign (vec2 2 0) = assign (vec2 (-η) 0) at h12_neg
    rw [assign_planar_vec2_of_pos hassign two_pos,
      assign_planar_vec2_of_neg hassign (neg_lt_zero.mpr hη)] at h12_neg
    simp at h12_neg
  · have hlb := half_ruleMinMargin_le_stabilityRadius (by omega : 2 ≤ 2) (by omega : 1 ≤ 3)
      hassign (singleSwitchConfig δ)
    rw [ruleMinMargin_singleSwitchConfig hassign hδ hδ1] at hlb
    have hdiv : 2 * δ / 2 = δ := by ring
    rwa [hdiv] at hlb

/-- Instability from near-boundary configurations for any deterministic nearest-center rule: for
every margin threshold `μ > 0` and perturbation budget `ε > 0`, there exist
`X, X' : PointConfig 2 3` with strictly positive margin `0 < ruleMinMargin ... X < μ` and
`‖X - X'‖ ≤ ε` whose induced partitions differ. -/
theorem exists_small_margin_instability_rule {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) :
    ∃ X X' : PointConfig 2 3,
      0 < ruleMinMargin (by omega : 2 ≤ 2) (by omega : 1 ≤ 3) planarCenters assign X ∧
        ruleMinMargin (by omega : 2 ≤ 2) (by omega : 1 ≤ 3) planarCenters assign X < μ ∧
        ‖X - X'‖ ≤ ε ∧ rulePartition assign X' ≠ rulePartition assign X := by
  let δ : ℝ := min (ε / 4) (min (μ / 4) (1 / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hδ_le_ε : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_μ : δ ≤ μ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_lt_1 : δ < 1 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  refine ⟨singleSwitchConfig δ, singleSwitchConfig (-δ), ?_, ?_, ?_,
    rulePartition_singleSwitchConfig_neg_ne hassign hδ_pos⟩
  · rw [ruleMinMargin_singleSwitchConfig hassign hδ_pos hδ_lt_1]; linarith
  · rw [ruleMinMargin_singleSwitchConfig hassign hδ_pos hδ_lt_1]; linarith
  · rw [norm_singleSwitchConfig_sub_neg hδ_pos.le]; linarith

/-- Instability from near-boundary configurations for canonical `minMargin` and
`nearestCenterPartition`. -/
theorem exists_small_margin_instability_nearestCenter {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∃ X X' : PointConfig 2 3,
      0 < minMargin (by omega : 2 ≤ 2) (by omega : 1 ≤ 3) planarCenters X ∧
        minMargin (by omega : 2 ≤ 2) (by omega : 1 ≤ 3) planarCenters X < μ ∧
        ‖X - X'‖ ≤ ε ∧
        nearestCenterPartition planarCenters X' ≠ nearestCenterPartition planarCenters X := by
  simpa only [ruleMinMargin_nearestCenterAssign, rulePartition_nearestCenterAssign] using
    exists_small_margin_instability_rule hμ hε
      (isNearestCenterRule_nearestCenterAssign planarCenters)

/-- Instability from near-boundary configurations for `twoCenterMinMargin` and
`twoCenterPartition`. -/
theorem exists_small_margin_instability_twoCenter {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∃ X X' : PointConfig 2 3,
      0 < twoCenterMinMargin (by omega : 1 ≤ 3) planarCenter1 planarCenter2 X ∧
        twoCenterMinMargin (by omega : 1 ≤ 3) planarCenter1 planarCenter2 X < μ ∧
        ‖X - X'‖ ≤ ε ∧
        twoCenterPartition planarCenter1 planarCenter2 X' ≠
          twoCenterPartition planarCenter1 planarCenter2 X := by
  obtain ⟨X, X', hpos, hlt, hnorm, hpart⟩ := exists_small_margin_instability_nearestCenter hμ hε
  refine ⟨X, X', ?_, ?_, hnorm, ?_⟩
  · rwa [twoCenterMinMargin_eq_minMargin, ← planarCenters_def]
  · rwa [twoCenterMinMargin_eq_minMargin, ← planarCenters_def]
  · simpa only [twoCenterPartition_eq_nearestCenterPartition, planarCenters_def] using hpart

/-! ### Simultaneous Group Reassignment Preserving the Induced Partition -/

/-- Simultaneous reassignment of entire clusters without changing the induced partition: for every
`ε > 0` and every deterministic nearest-center rule for `planarCenters`, there exist four-point
configurations `X, X' : PointConfig 2 4` with `‖X - X'‖ ≤ ε` such that every index changes its
assigned center, yet `rulePartition assign X' = rulePartition assign X` (with zero partition
distance and two distinct blocks). -/
theorem exists_assign_switch_all_with_partition_eq_rule {ε : ℝ} (hε : 0 < ε)
    {assign : EuclideanSpace ℝ (Fin 2) → Fin 2}
    (hassign : IsNearestCenterRule planarCenters assign) :
    ∃ X X' : PointConfig 2 4,
      ‖X - X'‖ ≤ ε ∧
        (∀ i : Fin 4, assign (X' i) ≠ assign (X i)) ∧
        rulePartition assign X' = rulePartition assign X ∧
        partitionDist (rulePartition assign X) (rulePartition assign X') = 0 ∧
        (rulePartition assign X).parts.card = 2 := by
  let δ : ℝ := ε / 2
  have hδ_eq : δ = ε / 2 := rfl
  have hδ : 0 < δ := half_pos hε
  let X : PointConfig 2 4 := ![vec2 (-δ) 0, vec2 (-δ) 1, vec2 δ 0, vec2 δ 1]
  let X' : PointConfig 2 4 := ![vec2 δ 0, vec2 δ 1, vec2 (-δ) 0, vec2 (-δ) 1]
  have hX0 : assign (X 0) = 0 := assign_planar_vec2_of_neg hassign (neg_lt_zero.mpr hδ)
  have hX1 : assign (X 1) = 0 := assign_planar_vec2_of_neg hassign (neg_lt_zero.mpr hδ)
  have hX2 : assign (X 2) = 1 := assign_planar_vec2_of_pos hassign hδ
  have hX3 : assign (X 3) = 1 := assign_planar_vec2_of_pos hassign hδ
  have hX'0 : assign (X' 0) = 1 := assign_planar_vec2_of_pos hassign hδ
  have hX'1 : assign (X' 1) = 1 := assign_planar_vec2_of_pos hassign hδ
  have hX'2 : assign (X' 2) = 0 := assign_planar_vec2_of_neg hassign (neg_lt_zero.mpr hδ)
  have hX'3 : assign (X' 3) = 0 := assign_planar_vec2_of_neg hassign (neg_lt_zero.mpr hδ)
  have hnorm : ‖X - X'‖ ≤ ε := by
    rw [norm_sub_le_iff _ _ hε.le]
    intro i; fin_cases i
    · change ‖vec2 (-δ) 0 - vec2 δ 0‖ ≤ ε
      rw [norm_vec2_sub_vec2_same_snd, show -δ - δ = -(2 * δ) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    · change ‖vec2 (-δ) 1 - vec2 δ 1‖ ≤ ε
      rw [norm_vec2_sub_vec2_same_snd, show -δ - δ = -(2 * δ) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    · change ‖vec2 δ 0 - vec2 (-δ) 0‖ ≤ ε
      rw [norm_vec2_sub_vec2_same_snd, sub_neg_eq_add, abs_of_pos (by linarith)]; linarith
    · change ‖vec2 δ 1 - vec2 (-δ) 1‖ ≤ ε
      rw [norm_vec2_sub_vec2_same_snd, sub_neg_eq_add, abs_of_pos (by linarith)]; linarith
  have hsw : ∀ i : Fin 4, assign (X' i) ≠ assign (X i) := by
    intro i; fin_cases i <;> simp [hX0, hX1, hX2, hX3, hX'0, hX'1, hX'2, hX'3]
  have hpart : rulePartition assign X' = rulePartition assign X := by
    rw [rulePartition_apply, rulePartition_apply, partitionOfAssign_eq_iff]
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [hX0, hX1, hX2, hX3, hX'0, hX'1, hX'2, hX'3]
  have hdist : partitionDist (rulePartition assign X) (rulePartition assign X') = 0 := by
    rw [hpart, partitionDist_self]
  have hblocks : (rulePartition assign X).parts.card = 2 := by
    set P := rulePartition assign X
    have hparts : P.parts = {P.part 0, P.part 2} := by
      ext C; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hC
        obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hC
        rw [← P.part_eq_of_mem hC hi]; fin_cases i
        · exact Or.inl rfl
        · exact Or.inl ((rulePartition_part_eq_iff assign X 1 0).mpr (hX1.trans hX0.symm))
        · exact Or.inr rfl
        · exact Or.inr ((rulePartition_part_eq_iff assign X 3 2).mpr (hX3.trans hX2.symm))
      · rintro (rfl | rfl)
        · exact P.part_mem.mpr (Finset.mem_univ 0)
        · exact P.part_mem.mpr (Finset.mem_univ 2)
    have hne02 : P.part 0 ≠ P.part 2 := by
      rw [ne_eq, rulePartition_part_eq_iff, hX0, hX2]; decide
    rw [hparts, Finset.card_pair hne02]
  exact ⟨X, X', hnorm, hsw, hpart, hdist, hblocks⟩

/-- Simultaneous reassignment of all four points between the two centers of `planarCenters` under
canonical `nearestCenterAssign` while preserving a two-block `nearestCenterPartition`. -/
theorem exists_assign_switch_all_with_partition_eq :
    ∃ X X' : PointConfig 2 4,
      (∀ i : Fin 4,
        nearestCenterAssign planarCenters (X' i) ≠ nearestCenterAssign planarCenters (X i)) ∧
        nearestCenterPartition planarCenters X' = nearestCenterPartition planarCenters X ∧
        partitionDist (nearestCenterPartition planarCenters X)
          (nearestCenterPartition planarCenters X') = 0 ∧
        (nearestCenterPartition planarCenters X).parts.card = 2 := by
  obtain ⟨X, X', _, hsw, hpart, hdist, hblocks⟩ :=
    exists_assign_switch_all_with_partition_eq_rule zero_lt_one
      (isNearestCenterRule_nearestCenterAssign planarCenters)
  refine ⟨X, X', hsw, ?_, ?_, ?_⟩
  · simpa only [rulePartition_nearestCenterAssign] using hpart
  · simpa only [rulePartition_nearestCenterAssign] using hdist
  · simpa only [rulePartition_nearestCenterAssign] using hblocks

/-- Simultaneous reassignment of all four points between `planarCenter1` and `planarCenter2` under
`twoCenterAssign` while preserving a two-block `twoCenterPartition`. -/
theorem exists_assign_switch_all_with_partition_eq_twoCenter :
    ∃ X X' : PointConfig 2 4,
      (∀ i : Fin 4,
        twoCenterAssign planarCenter1 planarCenter2 (X' i) ≠
          twoCenterAssign planarCenter1 planarCenter2 (X i)) ∧
        twoCenterPartition planarCenter1 planarCenter2 X' =
          twoCenterPartition planarCenter1 planarCenter2 X ∧
        partitionDist (twoCenterPartition planarCenter1 planarCenter2 X)
          (twoCenterPartition planarCenter1 planarCenter2 X') = 0 ∧
        (twoCenterPartition planarCenter1 planarCenter2 X).parts.card = 2 := by
  obtain ⟨X, X', hsw, hpart, hdist, hblocks⟩ := exists_assign_switch_all_with_partition_eq
  refine ⟨X, X', ?_, ?_, ?_, ?_⟩
  · simpa only [twoCenterAssign_eq_nearestCenterAssign, planarCenters_def] using hsw
  · simpa only [twoCenterPartition_eq_nearestCenterPartition, planarCenters_def] using hpart
  · simpa only [twoCenterPartition_eq_nearestCenterPartition, planarCenters_def] using hdist
  · simpa only [twoCenterPartition_eq_nearestCenterPartition, planarCenters_def] using hblocks

end Papers.arxiv_2604_15578
