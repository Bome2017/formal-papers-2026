module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "A $(\log n)^{1/4}$ Bound for
   the Komlós Problem", arXiv:2609.08885, https://arxiv.org/abs/2609.08885. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08885.Defs

/-!
# Successive Restrictions, Lifetime Discrepancy, and the Affine Row Identity

This module formalizes the geometric and inductive row-restriction machinery for
`arXiv:2609.08885` under standard Lean axioms: column-norm control of alive row sizes and
large-row counts, coordinate peeling, finite multi-class row normalization, increasing class
labels, regularized discrepancy increments and spectral-independence drift, single-lifetime
discrepancy bounds, affine cube-section monotonicity and retirement splitting, preservation of
`RowStateInv` across initialization and complete-event steps, and the endpoint $\ell_\infty$ row
discrepancy estimate from history.

## Main declarations

* `Papers.arxiv_2609_08885.sum_aliveSize_rows_le`,
  `Papers.arxiv_2609_08885.card_largeRows_le_div`,
  `Papers.arxiv_2609_08885.card_largeRows_lt_div`: column-norm bound and large-row count.
* `Papers.arxiv_2609_08885.peel_decomposition_and_bounds`,
  `Papers.arxiv_2609_08885.abs_dotProduct_peelRemoved_sub_le`,
  `Papers.arxiv_2609_08885.normalizeFrom_spec`,
  `Papers.arxiv_2609_08885.increasing_class_labels`: coordinate peeling, multi-class finite row
  normalization, and increasing class labels with original-row coefficient retention.
* `Papers.arxiv_2609_08885.regDiscrepancy_step_nonpos_of_orth`,
  `Papers.arxiv_2609_08885.regDiscrepancy_step_le_two_mul_sqrt`,
  `Papers.arxiv_2609_08885.expect_regDiscrepancy_step_le`,
  `Papers.arxiv_2609_08885.abs_dotProduct_sub_le_of_regDiscrepancy_le`,
  `Papers.arxiv_2609_08885.lifetime_discrepancy_bound`: regularized increments, expected drift,
  and single-lifetime discrepancy control.
* `Papers.arxiv_2609_08885.affineSection_self_mem`,
  `Papers.arxiv_2609_08885.affineSection_mono`,
  `Papers.arxiv_2609_08885.retirement_splitting`,
  `Papers.arxiv_2609_08885.worked_retirement_identity`,
  `Papers.arxiv_2609_08885.rowStateInv_initState`,
  `Papers.arxiv_2609_08885.rowStateInv_completeStep`,
  `Papers.arxiv_2609_08885.affine_row_identity`,
  `Papers.arxiv_2609_08885.row_bound_from_history`: frozen-coordinate section monotonicity,
  retirement splitting, invariant preservation, affine row identity, and endpoint row bound.

## Source correspondence

Anchored to `arXiv:2609.08885`:
* `sections/restrictions.tex` and `figures/restriction-history.tex`.
* `sections/trajectory.tex`.

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2609_08885

/-! ### Column-size identity and large-row count -/

/-- Under the column Euclidean norm hypothesis $\sum_i A_{i,j}^2 \le 1$, the total alive squared
mass across all rows is at most the number of alive coordinates. -/
theorem sum_aliveSize_rows_le {M J : Type*} [Fintype M] [Fintype J] (γ : ℝ) (x : J → ℝ)
    (A : Matrix M J ℝ) (hA : ∀ j : J, ∑ i : M, A i j ^ 2 ≤ 1) :
    ∑ i : M, aliveSize γ x (A i) ≤ ((aliveSet γ x).card : ℝ) := by
  simp only [aliveSize_def]; rw [Finset.sum_comm]
  calc ∑ j ∈ aliveSet γ x, ∑ i : M, A i j ^ 2
      ≤ ∑ _j ∈ aliveSet γ x, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hA j
    _ = ((aliveSet γ x).card : ℝ) := by simp

private lemma largeRowCutoff_lt_aliveSize_of_mem_largeRows {M J : Type*} [Fintype M] [Fintype J]
    {K : ℕ} {R γ : ℝ} {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hinv : ∀ i : M, RowStateInv K R γ A b S i) {i : M} (hi : i ∈ S.largeRows) :
    largeRowCutoff < aliveSize γ S.point (A i) := by
  have hisLarge : (S.rows i).mode.isLarge := S.mem_largeRows_iff.mp hi
  have hmode := (hinv i).mode_inv
  cases hm : (S.rows i).mode with
  | large => rw [hm, RowModeInv_large] at hmode; exact hmode.1
  | active k c u => rw [hm] at hisLarge; exact absurd hisLarge (RowMode.not_isLarge_active k c u)
  | terminal r u => rw [hm] at hisLarge; exact absurd hisLarge (RowMode.not_isLarge_terminal r u)

/-- When `S.largeRows` is nonempty, its cardinality is strictly less than $|V| / M$. -/
theorem card_largeRows_lt_div {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hinv : ∀ i : M, RowStateInv K R γ A b S i) (hA : ∀ j : J, ∑ i : M, A i j ^ 2 ≤ 1)
    (hne : S.largeRows.Nonempty) :
    ((S.largeRows).card : ℝ) < ((aliveSet γ S.point).card : ℝ) / largeRowCutoff := by
  rw [lt_div_iff₀ largeRowCutoff_pos]
  calc ((S.largeRows).card : ℝ) * largeRowCutoff
      = ∑ _i ∈ S.largeRows, largeRowCutoff := by simp
    _ < ∑ i ∈ S.largeRows, aliveSize γ S.point (A i) :=
        Finset.sum_lt_sum_of_nonempty hne fun i hi ↦
          largeRowCutoff_lt_aliveSize_of_mem_largeRows hinv hi
    _ ≤ ∑ i : M, aliveSize γ S.point (A i) := by
        classical
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
          aliveSize_nonneg γ S.point (A i)
    _ ≤ ((aliveSet γ S.point).card : ℝ) := sum_aliveSize_rows_le γ S.point A hA

/-- Under the per-row invariant and column Euclidean norm bound, there are at most $|V| / M$ large
rows. -/
theorem card_largeRows_le_div {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hinv : ∀ i : M, RowStateInv K R γ A b S i) (hA : ∀ j : J, ∑ i : M, A i j ^ 2 ≤ 1) :
    ((S.largeRows).card : ℝ) ≤ ((aliveSet γ S.point).card : ℝ) / largeRowCutoff := by
  by_cases hne : S.largeRows.Nonempty
  · exact (card_largeRows_lt_div hinv hA hne).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg _) largeRowCutoff_pos.le

/-! ### Coordinate peeling and cube inner-product bounds -/

private lemma sum_abs_peelRemoved_le {J : Type*} [Fintype J] {s B : ℝ} (hs : 0 < s) (hB : 0 < B)
    (V : Finset J) {v : J → ℝ} (hv_sq : ∑ j : J, v j ^ 2 ≤ s) :
    ∑ j : J, |peelRemoved s B V v j| ≤ B := by
  have hterm : ∀ j : J, |peelRemoved s B V v j| ≤ (B / s) * v j ^ 2 := fun j ↦ by
    rw [peelRemoved_def]
    by_cases hj : j ∈ peelSet s B V v
    · rw [restrictVec_apply_mem v hj]
      have hgt : s / B < |v j| := (mem_peelSet_iff.mp hj).2
      have hs_lt : s < |v j| * B := (div_lt_iff₀ hB).mp hgt
      have hmul : |v j| * s ≤ B * v j ^ 2 := by
        nlinarith [abs_nonneg (v j), sq_abs (v j)]
      calc |v j| ≤ (B * v j ^ 2) / s := (le_div_iff₀ hs).mpr hmul
        _ = (B / s) * v j ^ 2 := by ring
    · rw [restrictVec_apply_notMem v hj, abs_zero]
      exact mul_nonneg (div_nonneg hB.le hs.le) (sq_nonneg _)
  calc ∑ j : J, |peelRemoved s B V v j|
      ≤ ∑ j : J, (B / s) * v j ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (B / s) * ∑ j : J, v j ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (B / s) * s := mul_le_mul_of_nonneg_left hv_sq (div_nonneg hB.le hs.le)
    _ = B := div_mul_cancel₀ B hs.ne'

private lemma abs_dotProduct_sub_le_two_mul_sum_abs {J : Type*} [Fintype J] {u y : J → ℝ}
    (hu : u ∈ Set.Icc (-1 : J → ℝ) 1) (hy : y ∈ Set.Icc (-1 : J → ℝ) 1) (t : J → ℝ) :
    |t ⬝ᵥ (y - u)| ≤ 2 * ∑ j : J, |t j| := by
  calc |t ⬝ᵥ (y - u)|
      = |∑ j : J, t j * (y j - u j)| := rfl
    _ ≤ ∑ j : J, |t j * (y j - u j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : J, 2 * |t j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hu1 : -1 ≤ u j := by simpa using (Set.mem_Icc.mp hu).1 j
        have hu2 : u j ≤ 1 := by simpa using (Set.mem_Icc.mp hu).2 j
        have hy1 : -1 ≤ y j := by simpa using (Set.mem_Icc.mp hy).1 j
        have hy2 : y j ≤ 1 := by simpa using (Set.mem_Icc.mp hy).2 j
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = 2 * ∑ j : J, |t j| := (Finset.mul_sum _ _ _).symm

/-- **Peeling decomposition and norm bounds**: for $s, B > 0$ and $v$ supported on $V$ with
$\sum_j v(j)^2 \le s$, decomposing $v$ into $t = v \mathbf{1}_T$ and
$c = v \mathbf{1}_{V \setminus T}$ at cutoff $s / B$ satisfies $v = t + c$, coordinate retention,
support on $V$, $\sum_j |t(j)| \le B$, $|c(j)| \le s / B$, and $\sum_j c(j)^2 \le s$. -/
theorem peel_decomposition_and_bounds {J : Type*} [Fintype J] {s B : ℝ} (hs : 0 < s) (hB : 0 < B)
    (V : Finset J) {v : J → ℝ} (hv_supp : ∀ j ∉ V, v j = 0) (hv_sq : ∑ j : J, v j ^ 2 ≤ s) :
    let t := peelRemoved s B V v
    let c := peelRetained s B V v
    v = t + c ∧
      ((∀ j : J, t j = 0 ∨ t j = v j) ∧ (∀ j : J, c j = 0 ∨ c j = v j)) ∧
      ((∀ j ∉ V, t j = 0) ∧ (∀ j ∉ V, c j = 0)) ∧
      ∑ j : J, |t j| ≤ B ∧
      (∀ j : J, |c j| ≤ s / B) ∧
      ∑ j : J, c j ^ 2 ≤ s := by
  intro t c
  have hsplit : v = t + c := by
    ext j
    dsimp only [Pi.add_apply, t, c]
    rw [peelRemoved_def]
    by_cases hjV : j ∈ V
    · by_cases hjT : s / B < |v j|
      · have hm : j ∈ peelSet s B V v := mem_peelSet_iff.mpr ⟨hjV, hjT⟩
        rw [restrictVec_apply_mem v hm, peelRetained_apply_of_gt hjT, add_zero]
      · have hm : j ∉ peelSet s B V v := fun h ↦ hjT (mem_peelSet_iff.mp h).2
        rw [restrictVec_apply_notMem v hm, peelRetained_apply_mem hjV hjT, zero_add]
    · have hm : j ∉ peelSet s B V v := fun h ↦ hjV (mem_peelSet_iff.mp h).1
      rw [restrictVec_apply_notMem v hm, peelRetained_apply_notMem hjV, hv_supp j hjV, add_zero]
  have ht_coeff : ∀ j : J, t j = 0 ∨ t j = v j := fun j ↦ by
    dsimp only [t]; rw [peelRemoved_def]; exact restrictVec_eq_zero_or_self _ v j
  have hc_coeff : ∀ j : J, c j = 0 ∨ c j = v j := fun j ↦ by
    classical
    dsimp only [c]; rw [peelRetained_def]; exact restrictVec_eq_zero_or_self _ v j
  have ht_supp : ∀ j ∉ V, t j = 0 := fun j hjV ↦ by
    dsimp only [t]; rw [peelRemoved_def]
    exact restrictVec_apply_notMem v fun h ↦ hjV (mem_peelSet_iff.mp h).1
  have hc_supp : ∀ j ∉ V, c j = 0 := fun j hjV ↦ peelRetained_apply_notMem hjV
  have ht_l1 : ∑ j : J, |t j| ≤ B := sum_abs_peelRemoved_le hs hB V hv_sq
  have hc_inf : ∀ j : J, |c j| ≤ s / B := fun j ↦ by
    dsimp only [c]
    by_cases hjV : j ∈ V
    · by_cases hjT : s / B < |v j|
      · rw [peelRetained_apply_of_gt hjT, abs_zero]
        exact div_nonneg hs.le hB.le
      · rw [peelRetained_apply_mem hjV hjT]
        exact not_lt.mp hjT
    · rw [peelRetained_apply_notMem hjV, abs_zero]
      exact div_nonneg hs.le hB.le
  have hc_sq : ∑ j : J, c j ^ 2 ≤ s := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hv_sq
    rcases hc_coeff j with h0 | heq
    · rw [h0]; simp [sq_nonneg]
    · rw [heq]
  exact ⟨hsplit, ⟨ht_coeff, hc_coeff⟩, ⟨ht_supp, hc_supp⟩, ht_l1, hc_inf, hc_sq⟩

/-- For any peel performed at $u \in [-1, 1]^J$ and any $y \in [-1, 1]^J$, the removed vector
satisfies $|\langle t, y - u \rangle| \le 2 B$. -/
theorem abs_dotProduct_peelRemoved_sub_le {J : Type*} [Fintype J] {s B : ℝ} (hs : 0 < s)
    (hB : 0 < B) (V : Finset J) {v u y : J → ℝ} (hv_sq : ∑ j : J, v j ^ 2 ≤ s)
    (hu : u ∈ Set.Icc (-1 : J → ℝ) 1) (hy : y ∈ Set.Icc (-1 : J → ℝ) 1) :
    |peelRemoved s B V v ⬝ᵥ (y - u)| ≤ 2 * B :=
  (abs_dotProduct_sub_le_two_mul_sum_abs hu hy _).trans
    (mul_le_mul_of_nonneg_left (sum_abs_peelRemoved_le hs hB V hv_sq) (by norm_num))

/-! ### Finite multi-class row normalization -/

private lemma zero_or_eq_trans {α : Type*} [Zero α] {a b c : α} (hab : a = 0 ∨ a = b)
    (hbc : b = 0 ∨ b = c) : a = 0 ∨ a = c := by
  rcases hab with rfl | rfl
  · exact Or.inl rfl
  · exact hbc

private theorem normalizeAux_spec {J : Type*} [Fintype J] {K : ℕ} {B : ℕ → ℝ}
    (hB : ∀ r : ℕ, 0 < B r) (V : Finset J) :
    ∀ (rem k : ℕ) {v : J → ℝ},
      k + rem = K + 1 →
      (∀ j ∉ V, v j = 0) →
      ∑ j : J, v j ^ 2 ≤ classSize k →
      let nr := normalizeAux B V rem k v
      nr.classesExamined ≤ rem ∧
        v = (nr.peels.map Prod.snd).sum + nr.outcome.vec ∧
        ((∀ q ∈ nr.peels, ∀ j : J, q.2 j = 0 ∨ q.2 j = v j) ∧
          (∀ j : J, nr.outcome.vec j = 0 ∨ nr.outcome.vec j = v j)) ∧
        ((∀ q ∈ nr.peels, k ≤ q.1 ∧ q.1 ≤ K ∧ ∑ j : J, |q.2 j| ≤ B q.1) ∧
          (nr.peels.map Prod.fst).Pairwise (· < ·)) ∧
        match nr.outcome with
        | .active k_act c =>
          k ≤ k_act ∧ k_act ≤ K ∧ (∀ q ∈ nr.peels, q.1 ≤ k_act) ∧ (∀ j ∉ V, c j = 0) ∧
            classSize k_act / 2 < ∑ j : J, c j ^ 2 ∧ ∑ j : J, c j ^ 2 ≤ classSize k_act ∧
            ∀ j : J, |c j| ≤ classSize k_act / B k_act
        | .terminal r =>
          (∀ j ∉ V, r j = 0) ∧ ∑ j : J, r j ^ 2 ≤ classSize (K + 1)
  | 0, k, v, hk, hv_supp, hv_sq => by
      have hk_eq : k = K + 1 := by omega
      subst hk_eq
      simp only [normalizeAux_zero, List.map_nil, List.sum_nil, zero_add,
        NormOutcome.vec_terminal, le_refl, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        or_true, List.Pairwise.nil, and_self, true_and]
      exact ⟨hv_supp, hv_sq⟩
  | rem + 1, k, v, hk, hv_supp, hv_sq => by
      have hk_le : k ≤ K := by omega
      have hk_succ : (k + 1) + rem = K + 1 := by omega
      by_cases hle : ∑ j : J, v j ^ 2 ≤ classSize (k + 1)
      · rw [normalizeAux_succ_of_le B V rem k hle]
        obtain ⟨hexam, hsum, ⟨hp_coeff, ho_coeff⟩, ⟨hp_bounds, hp_sort⟩, hout⟩ :=
          normalizeAux_spec hB V rem (k + 1) hk_succ hv_supp hle
        refine ⟨Nat.add_le_add_right hexam 1, hsum, ⟨hp_coeff, ho_coeff⟩,
          ⟨fun q hq ↦ ?_, hp_sort⟩, ?_⟩
        · obtain ⟨hq1, hq2, hq3⟩ := hp_bounds q hq; exact ⟨by omega, hq2, hq3⟩
        · cases hres : (normalizeAux B V rem (k + 1) v).outcome with
          | active k_act c => rw [hres] at hout; exact ⟨by omega, hout.2⟩
          | terminal r => rw [hres] at hout; exact hout
      · obtain ⟨hsplit, ⟨ht_coeff, hc_coeff⟩, ⟨_, hc_supp⟩, ht_l1, hc_inf, hc_sq⟩ :=
          peel_decomposition_and_bounds (classSize_pos k) (hB k) V hv_supp hv_sq
        by_cases hc_gt :
            classSize (k + 1) < ∑ j : J, (peelRetained (classSize k) (B k) V v j) ^ 2
        · rw [normalizeAux_succ_of_gt_active B V rem k hle hc_gt]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            NormOutcome.vec_active]
          refine ⟨by omega, hsplit, ⟨?_, hc_coeff⟩, ⟨?_, List.pairwise_singleton _ _⟩, ?_⟩
          · intro q hq j; rcases List.mem_singleton.mp hq with rfl; exact ht_coeff j
          · intro q hq; rcases List.mem_singleton.mp hq with rfl; exact ⟨le_rfl, hk_le, ht_l1⟩
          · refine ⟨le_rfl, hk_le, ?_, hc_supp, classSize_succ k ▸ hc_gt, hc_sq, hc_inf⟩
            intro q hq; rcases List.mem_singleton.mp hq with rfl; exact le_rfl
        · rw [normalizeAux_succ_of_gt_cont B V rem k hle hc_gt]
          have hc_le : ∑ j : J, (peelRetained (classSize k) (B k) V v j) ^ 2 ≤
              classSize (k + 1) := not_lt.mp hc_gt
          obtain ⟨hexam, hsum, ⟨hp_coeff, ho_coeff⟩, ⟨hp_bounds, hp_sort⟩, hout⟩ :=
            normalizeAux_spec hB V rem (k + 1) hk_succ hc_supp hc_le
          refine ⟨Nat.add_le_add_right hexam 1, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
          · simp only [List.map_cons, List.sum_cons]; rw [add_assoc, ← hsum]; exact hsplit
          · intro q hq j
            rcases List.mem_cons.mp hq with rfl | hmem
            · exact ht_coeff j
            · exact zero_or_eq_trans (hp_coeff q hmem j) (hc_coeff j)
          · exact fun j ↦ zero_or_eq_trans (ho_coeff j) (hc_coeff j)
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hmem
            · exact ⟨le_rfl, hk_le, ht_l1⟩
            · obtain ⟨hq1, hq2, hq3⟩ := hp_bounds q hmem; exact ⟨by omega, hq2, hq3⟩
          · simp only [List.map_cons, List.pairwise_cons]
            refine ⟨fun a ha ↦ ?_, hp_sort⟩
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
            have hq1 := (hp_bounds q hq).1; omega
          · cases hres :
                (normalizeAux B V rem (k + 1) (peelRetained (classSize k) (B k) V v)).outcome with
            | active k_act c =>
              rw [hres] at hout
              obtain ⟨hk1, hk2, hpeels_le, hc_rest⟩ := hout
              refine ⟨by omega, hk2, fun q hq ↦ ?_, hc_rest⟩
              rcases List.mem_cons.mp hq with rfl | hmem
              · omega
              · exact hpeels_le q hmem
            | terminal r => rw [hres] at hout; exact hout

/-- **Finite normalization specification**: normalizing a vector $v$ supported on $V$ with
$\sum_j v(j)^2 \le s_p$ from class $p \le K + 1$ examines at most $K + 1 - p$ classes, decomposes
$v$ into strictly increasing-class peels plus an active or terminal residual retaining input
coefficients, and guarantees $s_k / 2 < \lVert c \rVert_2^2 \le s_k$ and
$\lVert c \rVert_\infty \le s_k / B_k$ for an active class-$k$ output or
$\lVert r \rVert_2^2 \le s_{K+1}$ for a terminal output. -/
theorem normalizeFrom_spec {J : Type*} [Fintype J] {K : ℕ} {B : ℕ → ℝ} {p : ℕ}
    (hp : p ≤ K + 1) (hB : ∀ r : ℕ, 0 < B r) (V : Finset J) {v : J → ℝ}
    (hv_supp : ∀ j ∉ V, v j = 0) (hv_sq : ∑ j : J, v j ^ 2 ≤ classSize p) :
    let nr := normalizeFrom K B p V v
    nr.classesExamined ≤ K + 1 - p ∧
      v = (nr.peels.map Prod.snd).sum + nr.outcome.vec ∧
      ((∀ q ∈ nr.peels, ∀ j : J, q.2 j = 0 ∨ q.2 j = v j) ∧
        (∀ j : J, nr.outcome.vec j = 0 ∨ nr.outcome.vec j = v j)) ∧
      ((∀ q ∈ nr.peels, p ≤ q.1 ∧ q.1 ≤ K ∧ ∑ j : J, |q.2 j| ≤ B q.1) ∧
        (nr.peels.map Prod.fst).Pairwise (· < ·)) ∧
      match nr.outcome with
      | .active k c =>
        p ≤ k ∧ k ≤ K ∧ (∀ q ∈ nr.peels, q.1 ≤ k) ∧ (∀ j ∉ V, c j = 0) ∧
          classSize k / 2 < ∑ j : J, c j ^ 2 ∧ ∑ j : J, c j ^ 2 ≤ classSize k ∧
          ∀ j : J, |c j| ≤ classSize k / B k
      | .terminal r =>
        (∀ j ∉ V, r j = 0) ∧ ∑ j : J, r j ^ 2 ≤ classSize (K + 1) := by
  rw [normalizeFrom_def]
  exact normalizeAux_spec hB V (K + 1 - p) p (by omega) hv_supp hv_sq

/-! ### Increasing class labels and coefficient retention -/

/-- Decidability of `RowMode.isActiveIn` by comparing class indices in `.active`. -/
instance RowMode.instDecidableIsActiveIn {J : Type*} (k : ℕ) :
    DecidablePred (RowMode.isActiveIn (J := J) k)
  | .large => isFalse (RowMode.not_isActiveIn_large k)
  | .active k' c u => decidable_of_iff (k' = k) (RowMode.isActiveIn_active_iff k k' c u).symm
  | .terminal r u => isFalse (RowMode.not_isActiveIn_terminal k r u)

private lemma filter_length_le_one_of_nodup_map {α : Type*} (f : α → ℕ) (k : ℕ) :
    ∀ {l : List α}, (l.map f).Nodup → (l.filter (fun x ↦ f x = k)).length ≤ 1
  | [], _ => by simp
  | x :: xs, hnodup => by
      rw [List.map_cons, List.nodup_cons] at hnodup
      obtain ⟨hx_notMem, hxs_nodup⟩ := hnodup
      rw [List.filter_cons]
      by_cases hxk : f x = k
      · have hempty : xs.filter (fun y ↦ f y = k) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; simp only [decide_eq_true_eq]; intro hyk
          exact hx_notMem (hxk.trans hyk.symm ▸ List.mem_map_of_mem hy)
        simp [hxk, hempty]
      · simp only [hxk, decide_false, Bool.false_eq_true, ite_false]
        exact filter_length_le_one_of_nodup_map f k hxs_nodup

/-- **Increasing class labels and coefficient retention**: in any state satisfying `RowStateInv`
for row $i$, peel class indices have no duplicates (at most one peel per class), each class has at
most one completed or currently active restriction, every stored peel, completed restriction, or
born signed slot retains zero-or-original entries of $A_i$, and row $i$ has at most one active
class. -/
theorem increasing_class_labels {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} {i : M}
    (hinv : RowStateInv K R γ A b S i) :
    (((S.rows i).peels.map PeelRecord.classIdx).Nodup ∧
      ∀ k : ℕ, ((S.rows i).peels.filter (fun p ↦ p.classIdx = k)).length ≤ 1) ∧
    (∀ k : ℕ,
      ((S.rows i).completed.filter (fun q ↦ q.classIdx = k)).length +
        (if (S.rows i).mode.isActiveIn k then 1 else 0) ≤ 1) ∧
    ((∀ p ∈ (S.rows i).peels, ∀ j : J, p.vec j = 0 ∨ p.vec j = A i j) ∧
      (∀ q ∈ (S.rows i).completed, ∀ j : J, q.vec j = 0 ∨ q.vec j = A i j) ∧
      (∀ k : ℕ, ∀ ε : Sign, (i, ε) ∈ S.bornSlots k →
        ∀ j : J, (S.slots k (i, ε)).coeff j = 0 ∨ (S.slots k (i, ε)).coeff j = A i j)) ∧
    (∀ k₁ k₂ : ℕ, (S.rows i).mode.isActiveIn k₁ → (S.rows i).mode.isActiveIn k₂ → k₁ = k₂) := by
  have hp_nodup : ((S.rows i).peels.map PeelRecord.classIdx).Nodup :=
    hinv.peels_sorted.imp ne_of_lt
  have hc_nodup : ((S.rows i).completed.map CompletedRecord.classIdx).Nodup :=
    hinv.completed_sorted.imp ne_of_lt
  refine ⟨⟨hp_nodup, fun k ↦ filter_length_le_one_of_nodup_map PeelRecord.classIdx k hp_nodup⟩,
    ?_, ⟨fun p hp j ↦ (hinv.peels_valid p hp).2.2.1 j,
      fun q hq j ↦ (hinv.completed_valid q hq).2.2.2.1 j, ?_⟩, ?_⟩
  · intro k
    have hc_le := filter_length_le_one_of_nodup_map CompletedRecord.classIdx k hc_nodup
    have hmode := hinv.mode_inv
    cases hm : (S.rows i).mode with
    | large => simp only [RowMode.not_isActiveIn_large, ite_false, add_zero]; exact hc_le
    | terminal _ _ =>
      simp only [RowMode.not_isActiveIn_terminal, ite_false, add_zero]; exact hc_le
    | active k_act c_act u_act =>
      rw [hm, RowModeInv_active] at hmode
      have hcomp_lt := hmode.2.2.2.2.2.2.2.1
      by_cases hkk : k_act = k
      · subst hkk
        simp only [RowMode.isActiveIn_active_iff, ite_true]
        have hempty : (S.rows i).completed.filter (fun q ↦ q.classIdx = k_act) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq; simp only [decide_eq_true_eq]; exact (hcomp_lt q hq).ne
        rw [hempty, List.length_nil]
      · simp only [RowMode.isActiveIn_active_iff, hkk, ite_false, add_zero]; exact hc_le
  · intro k ε hborn j
    have hne_unborn : (S.slots k (i, ε)).status ≠ .unborn := S.mem_bornSlots_iff.mp hborn
    have hmode := hinv.mode_inv
    cases hm : (S.rows i).mode with
    | large => rw [hm, RowModeInv_large] at hmode; exact absurd (hmode.2.2.2.2 k ε) hne_unborn
    | active k_act c_act u_act =>
      rw [hm, RowModeInv_active] at hmode
      obtain ⟨_, _, hc_coeff, _, _, _, _, _, _, hsl_eq, hsl_gt, hsl_lt⟩ := hmode
      rcases lt_trichotomy k k_act with hlt | rfl | hgt
      · rcases hsl_lt k hlt ε with hunb | ⟨_, hcoeff, _, _⟩
        · exact absurd hunb hne_unborn
        · exact hcoeff j
      · rw [(hsl_eq ε).1]; exact hc_coeff j
      · exact absurd (hsl_gt k hgt ε) hne_unborn
    | terminal r_term u_term =>
      rw [hm, RowModeInv_terminal] at hmode
      obtain ⟨_, _, _, _, hsl_le, hsl_gt⟩ := hmode
      by_cases hk : k ≤ K
      · rcases hsl_le k hk ε with hunb | ⟨_, hcoeff, _, _⟩
        · exact absurd hunb hne_unborn
        · exact hcoeff j
      · exact absurd (hsl_gt k (not_le.mp hk) ε) hne_unborn
  · intro k₁ k₂ h₁ h₂
    cases hm : (S.rows i).mode with
    | large => rw [hm] at h₁; exact absurd h₁ (RowMode.not_isActiveIn_large k₁)
    | active k' _ _ => rw [hm, RowMode.isActiveIn_active_iff] at h₁ h₂; exact h₁.symm.trans h₂
    | terminal r u => rw [hm] at h₁; exact absurd h₁ (RowMode.not_isActiveIn_terminal k₁ r u)

/-! ### Regularized discrepancy increment, drift, and orthogonal step -/

private lemma two_mul_classBeta_mul_abs_le_one {J : Type*} {R : ℝ} (hR : 0 ≤ R) {k : ℕ}
    {c : J → ℝ} (hcap : ∀ j : J, |c j| ≤ classSize k / classThreshold R k) (j : J) :
    2 * classBeta R k * |c j| ≤ 1 := by
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  have hs : 0 < classSize k := classSize_pos k
  calc 2 * classBeta R k * |c j|
      ≤ 2 * (classThreshold R k / (2 * classSize k)) * (classSize k / classThreshold R k) := by
        rw [← classBeta_def R k]
        exact mul_le_mul_of_nonneg_left (hcap j)
          (mul_nonneg (by norm_num) (classBeta_pos hR k).le)
    _ = 1 := by field_simp [hB.ne', hs.ne']

/-- If the moving gradient $e_c^\varepsilon(x)$ is orthogonal to $v$ and $\beta \ge 0$, the
regularized discrepancy increment along $v$ is nonpositive for every step scalar $t$. -/
theorem regDiscrepancy_step_nonpos_of_orth {J : Type*} [Fintype J] {β : ℝ} (hβ : 0 ≤ β)
    {c x v : J → ℝ} (u : J → ℝ) (ε : Sign) (t : ℝ) (horth : movingGrad β c ε x ⬝ᵥ v = 0) :
    regDiscrepancy β c u ε (x + t • v) - regDiscrepancy β c u ε x ≤ 0 := by
  rw [regDiscrepancy_add_smul_sub, horth, mul_zero, zero_sub, neg_nonpos]
  exact mul_nonneg (mul_nonneg hβ (sq_nonneg t))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Along any Euclidean unit vector $v$ at mesh $\gamma \ge 0$ from $x \in [-1, 1]^J$, a class-$k$
restriction increases its regularized discrepancy by at most $2 \gamma \sqrt{s_k}$. -/
theorem regDiscrepancy_step_le_two_mul_sqrt {J : Type*} [Fintype J] {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 ≤ γ) {k : ℕ} {c x v : J → ℝ} (u : J → ℝ) (ε : Sign)
    (hx : x ∈ Set.Icc (-1 : J → ℝ) 1) (hcsq : ∑ j : J, c j ^ 2 ≤ classSize k)
    (hcap : ∀ j : J, |c j| ≤ classSize k / classThreshold R k) (hv : ∑ j : J, v j ^ 2 = 1) :
    regDiscrepancy (classBeta R k) c u ε (x + γ • v) -
      regDiscrepancy (classBeta R k) c u ε x ≤ 2 * γ * √(classSize k) := by
  have hβ : 0 ≤ classBeta R k := (classBeta_pos hR k).le
  have he_sq : ∑ j : J, (movingGrad (classBeta R k) c ε x j) ^ 2 ≤ 4 * classSize k :=
    sum_sq_movingGrad_le_four_mul ε hβ (two_mul_classBeta_mul_abs_le_one hR hcap) hx hcsq
  have hs_pos : 0 < classSize k := classSize_pos k
  set A : ℝ := 2 * √(classSize k)
  have hA_pos : 0 < A := mul_pos (by norm_num) (Real.sqrt_pos.mpr hs_pos)
  have hA_sq : A ^ 2 = 4 * classSize k := by
    dsimp only [A]
    calc (2 * √(classSize k)) ^ 2 = 4 * (√(classSize k)) ^ 2 := by ring
      _ = 4 * classSize k := by rw [Real.sq_sqrt hs_pos.le]
  have hdot_le : movingGrad (classBeta R k) c ε x ⬝ᵥ v ≤ A := by
    have hsum : 2 * A * (movingGrad (classBeta R k) c ε x ⬝ᵥ v) ≤
        ∑ j : J, (movingGrad (classBeta R k) c ε x j) ^ 2 + A ^ 2 * ∑ j : J, v j ^ 2 := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ by
        nlinarith [sq_nonneg (movingGrad (classBeta R k) c ε x j - A * v j)]
    rw [hv, mul_one, hA_sq] at hsum
    have hsum' : 2 * A * (movingGrad (classBeta R k) c ε x ⬝ᵥ v) ≤ 2 * A * A := by
      linarith [he_sq, hA_sq]
    nlinarith [hA_pos]
  rw [regDiscrepancy_add_smul_sub]
  have hquad_nonneg : 0 ≤ classBeta R k * γ ^ 2 * ∑ j : J, c j ^ 2 * v j ^ 2 :=
    mul_nonneg (mul_nonneg hβ (sq_nonneg γ))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hlin_le : γ * (movingGrad (classBeta R k) c ε x ⬝ᵥ v) ≤ 2 * γ * √(classSize k) := by
    calc γ * (movingGrad (classBeta R k) c ε x ⬝ᵥ v)
        ≤ γ * A := mul_le_mul_of_nonneg_left hdot_le hγ
      _ = 2 * γ * √(classSize k) := by dsimp only [A]; ring
  linarith

/-- **Expected regularized drift under coordinate spectral independence**: for a centered unit
direction law $L$ with covariance $Q \succeq 0$ satisfying $Q \preceq \eta \mathrm{diag}(Q)$, a
class-$k$ restriction experiences expected drift at most
$-\theta_k \gamma^2 (e_c^\varepsilon(x))^{\mathsf T} Q e_c^\varepsilon(x)$. -/
theorem expect_regDiscrepancy_step_le {J : Type*} [Fintype J] [DecidableEq J]
    {L : DirectionLaw J} {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q) (hQ : Q.PosSemidef)
    (hQ_si : Q ≤ coordSI • diagMat Q) {R : ℝ} (hR : 0 ≤ R) {k : ℕ} {c x : J → ℝ}
    (u : J → ℝ) (ε : Sign) (γ : ℝ) (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    (hcap : ∀ j : J, |c j| ≤ classSize k / classThreshold R k) :
    L.expect (fun v ↦ regDiscrepancy (classBeta R k) c u ε (x + γ • v) -
        regDiscrepancy (classBeta R k) c u ε x) ≤
      -classTheta R k * γ ^ 2 *
        (movingGrad (classBeta R k) c ε x ⬝ᵥ (Q *ᵥ movingGrad (classBeta R k) c ε x)) := by
  set β := classBeta R k
  set e := movingGrad β c ε x
  have hexp_lin : L.expect (fun v ↦ γ * (e ⬝ᵥ v)) = 0 := by
    have hsym := hL.expect_neg_comp_eq (fun v ↦ γ * (e ⬝ᵥ v))
    have hneg : (fun v : J → ℝ ↦ γ * (e ⬝ᵥ (-v))) = fun v ↦ -(γ * (e ⬝ᵥ v)) := by
      ext v; simp [dotProduct_neg]
    rw [hneg] at hsym
    have hsmul : L.expect (fun v ↦ -(γ * (e ⬝ᵥ v))) = -L.expect (fun v ↦ γ * (e ⬝ᵥ v)) := by
      simpa using L.expect_smul (-1 : ℝ) (fun v ↦ γ * (e ⬝ᵥ v))
    linarith
  have hexp_quad : L.expect (fun v ↦ ∑ j : J, c j ^ 2 * v j ^ 2) = ∑ j : J, c j ^ 2 * Q j j := by
    rw [DirectionLaw.expect_def]; simp only [smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hL.cov_eq, DirectionLaw.cov_apply, DirectionLaw.expect_def]
    calc ∑ v ∈ L.atoms, L.prob v * (c j ^ 2 * v j ^ 2)
        = ∑ v ∈ L.atoms, c j ^ 2 * (L.prob v * (v j * v j)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c j ^ 2 * ∑ v ∈ L.atoms, L.prob v * (v j * v j) := (Finset.mul_sum _ _ _).symm
      _ = c j ^ 2 * ∑ v ∈ L.atoms, L.prob v • (v j * v j) := rfl
  have hexp_inc : L.expect (fun v ↦ regDiscrepancy β c u ε (x + γ • v) -
        regDiscrepancy β c u ε x) =
      -β * γ ^ 2 * ∑ j : J, c j ^ 2 * Q j j := by
    have hfun : (fun v : J → ℝ ↦ regDiscrepancy β c u ε (x + γ • v) - regDiscrepancy β c u ε x) =
        fun v ↦ γ * (e ⬝ᵥ v) + (-β * γ ^ 2) • ∑ j : J, c j ^ 2 * v j ^ 2 := by
      ext v; rw [regDiscrepancy_add_smul_sub]; simp only [smul_eq_mul]; ring
    rw [hfun, DirectionLaw.expect_add, DirectionLaw.expect_smul, hexp_lin, hexp_quad]
    simp only [smul_eq_mul, zero_add]
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hsi := (le_smul_diagMat_iff hQ_symm).mp hQ_si e
  have he_le_four : ∑ j : J, e j ^ 2 * Q j j ≤ 4 * ∑ j : J, c j ^ 2 * Q j j := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hxj : |x j| ≤ 1 := abs_le.mpr ⟨by simpa using (Set.mem_Icc.mp hx).1 j,
      by simpa using (Set.mem_Icc.mp hx).2 j⟩
    have habs := abs_movingGrad_le_two_mul_abs ε (classBeta_pos hR k).le
      (two_mul_classBeta_mul_abs_le_one hR hcap j) hxj
    have hsq : e j ^ 2 ≤ 4 * c j ^ 2 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 2
      nlinarith [sq_abs (e j), sq_abs (c j)]
    calc e j ^ 2 * Q j j ≤ (4 * c j ^ 2) * Q j j :=
          mul_le_mul_of_nonneg_right hsq hQ.diag_nonneg
      _ = 4 * (c j ^ 2 * Q j j) := by ring
  have hquad_bound : e ⬝ᵥ (Q *ᵥ e) ≤ 4 * coordSI * ∑ j : J, c j ^ 2 * Q j j :=
    calc e ⬝ᵥ (Q *ᵥ e) ≤ coordSI * ∑ j : J, e j ^ 2 * Q j j := hsi
      _ ≤ coordSI * (4 * ∑ j : J, c j ^ 2 * Q j j) :=
          mul_le_mul_of_nonneg_left he_le_four coordSI_pos.le
      _ = 4 * coordSI * ∑ j : J, c j ^ 2 * Q j j := by ring
  have hβ_eq : β = 4 * coordSI * classTheta R k := by
    dsimp only [β]; rw [classBeta_def, classTheta_def]
    have hη : coordSI ≠ 0 := coordSI_pos.ne'
    have hs : classSize k ≠ 0 := (classSize_pos k).ne'
    field_simp [hη, hs]; ring
  have hmul := mul_le_mul_of_nonneg_left hquad_bound
    (mul_nonneg (classTheta_pos hR k).le (sq_nonneg γ))
  rw [hexp_inc, hβ_eq]; linarith

/-! ### Discrepancy during one lifetime -/

/-- If both signed regularized discrepancies at $z \in [-1, 1]^J$ of a class-$k$ restriction born
at $u \in [-1, 1]^J$ are bounded by $B_k + 2 \gamma \sqrt{s_k}$, then
$|\langle c, z - u \rangle| \le \frac{3}{2} B_k + 2 \gamma \sqrt{s_k}$. -/
theorem abs_dotProduct_sub_le_of_regDiscrepancy_le {J : Type*} [Fintype J] {R : ℝ} (hR : 0 ≤ R)
    {k : ℕ} {γ : ℝ} {c u z : J → ℝ} (hu : u ∈ Set.Icc (-1 : J → ℝ) 1)
    (hz : z ∈ Set.Icc (-1 : J → ℝ) 1) (hcsq : ∑ j : J, c j ^ 2 ≤ classSize k)
    (hreg : ∀ ε : Sign,
      regDiscrepancy (classBeta R k) c u ε z ≤ classThreshold R k + 2 * γ * √(classSize k)) :
    |c ⬝ᵥ (z - u)| ≤ (3 / 2 : ℝ) * classThreshold R k + 2 * γ * √(classSize k) := by
  have henergy : |classBeta R k * (vecEnergy z c - vecEnergy u c)| ≤
      classThreshold R k / 2 := by
    rw [abs_mul, abs_of_pos (classBeta_pos hR k)]
    calc classBeta R k * |vecEnergy z c - vecEnergy u c|
        ≤ classBeta R k * ∑ j : J, c j ^ 2 :=
          mul_le_mul_of_nonneg_left (abs_vecEnergy_sub_le_sum_sq hz hu c) (classBeta_pos hR k).le
      _ ≤ classBeta R k * classSize k :=
          mul_le_mul_of_nonneg_left hcsq (classBeta_pos hR k).le
      _ = classThreshold R k / 2 := by
          rw [classBeta_def]; have hs : classSize k ≠ 0 := (classSize_pos k).ne'; field_simp [hs]
  have he_bounds := abs_le.mp henergy
  have hpos := hreg .pos; have hneg := hreg .neg
  rw [regDiscrepancy_def, Sign.toReal_pos, one_mul] at hpos
  rw [regDiscrepancy_def, Sign.toReal_neg, neg_one_mul] at hneg
  exact abs_le.mpr ⟨by linarith [he_bounds.1], by linarith [he_bounds.1]⟩

/-- **Discrepancy during one lifetime**: along any multi-step trajectory $x_0, \dots, x_T \in
[-1, 1]^J$ starting at $x_0 = u$ with unit Euclidean directions $v_t$ ($x_{t+1} = x_t + \gamma
v_t$, $\gamma \ge 0$) where each sign's moving gradient is orthogonal to all subsequent directions
once $Z_c^\varepsilon(x_s) \ge B_k$, one has
$|\langle c, x_t - u \rangle| \le \frac{3}{2} B_k + 2 \gamma \sqrt{s_k}$ for all $t \le T$. -/
theorem lifetime_discrepancy_bound {J : Type*} [Fintype J] {R γ : ℝ} (hR : 0 ≤ R) (hγ : 0 ≤ γ)
    {k T : ℕ} {c u : J → ℝ} {x v : ℕ → J → ℝ}
    (hcsq : ∑ j : J, c j ^ 2 ≤ classSize k)
    (hcap : ∀ j : J, |c j| ≤ classSize k / classThreshold R k)
    (hx_cube : ∀ t ≤ T, x t ∈ Set.Icc (-1 : J → ℝ) 1) (hx0 : x 0 = u)
    (hstep : ∀ t < T, x (t + 1) = x t + γ • v t) (hv_norm : ∀ t < T, ∑ j : J, v t j ^ 2 = 1)
    (hblock : ∀ ε : Sign, ∀ s ≤ T,
      classThreshold R k ≤ regDiscrepancy (classBeta R k) c u ε (x s) →
        ∀ r, s ≤ r → r < T → movingGrad (classBeta R k) c ε (x r) ⬝ᵥ v r = 0) :
    ∀ t ≤ T, |c ⬝ᵥ (x t - u)| ≤ (3 / 2 : ℝ) * classThreshold R k + 2 * γ * √(classSize k) := by
  have hreg_le : ∀ ε : Sign, ∀ t ≤ T,
      regDiscrepancy (classBeta R k) c u ε (x t) ≤
        classThreshold R k + 2 * γ * √(classSize k) := by
    intro ε t
    induction t with
    | zero =>
      intro _; rw [hx0, regDiscrepancy_self]
      have hB := (classThreshold_pos hR k).le
      have hrad : 0 ≤ 2 * γ * √(classSize k) :=
        mul_nonneg (mul_nonneg (by norm_num) hγ) (Real.sqrt_nonneg _)
      linarith
    | succ t ih =>
      intro ht1
      have ht : t < T := Nat.lt_of_succ_le ht1
      rw [hstep t ht]
      by_cases hcross : ∃ s ≤ t,
          classThreshold R k ≤ regDiscrepancy (classBeta R k) c u ε (x s)
      · obtain ⟨s, hst, hs_ge⟩ := hcross
        have horth := hblock ε s (hst.trans ht.le) hs_ge t hst ht
        have hnonpos := regDiscrepancy_step_nonpos_of_orth (classBeta_pos hR k).le u ε γ horth
        linarith [ih ht.le]
      · have hnot_cross : regDiscrepancy (classBeta R k) c u ε (x t) < classThreshold R k := by
          by_contra hge; exact hcross ⟨t, le_rfl, not_lt.mp hge⟩
        have hinc := regDiscrepancy_step_le_two_mul_sqrt hR hγ u ε (hx_cube t ht.le) hcsq hcap
          (hv_norm t ht)
        linarith
  have hu_cube : u ∈ Set.Icc (-1 : J → ℝ) 1 := hx0 ▸ hx_cube 0 (Nat.zero_le T)
  exact fun t ht ↦ abs_dotProduct_sub_le_of_regDiscrepancy_le hR hu_cube (hx_cube t ht) hcsq
    fun ε ↦ hreg_le ε t ht

/-! ### Affine sections, retirement splitting, and worked retirement example -/

/-- Every cube point $x \in [-1, 1]^J$ belongs to its own frozen-coordinate affine section
$\mathcal{F}(x, V)$. -/
theorem affineSection_self_mem {J : Type*} (V : Finset J) {x : J → ℝ}
    (hx : x ∈ Set.Icc (-1 : J → ℝ) 1) : x ∈ affineSection V x :=
  mem_affineSection_iff.mpr ⟨hx, fun _ _ ↦ rfl⟩

/-- Monotonicity of frozen-coordinate affine sections under permanent coordinate freezing: if
$V' \subseteq V$ and $x'$ agrees with $x$ outside $V$, then $\mathcal{F}(x', V') \subseteq
\mathcal{F}(x, V)$. -/
theorem affineSection_mono {J : Type*} {V' V : Finset J} {x' x : J → ℝ} (hsub : V' ⊆ V)
    (hagree : ∀ j ∉ V, x' j = x j) : affineSection V' x' ⊆ affineSection V x := by
  intro y hy
  obtain ⟨hy_cube, hy_eq⟩ := mem_affineSection_iff.mp hy
  exact mem_affineSection_iff.mpr ⟨hy_cube, fun j hj ↦
    (hy_eq j fun h ↦ hj (hsub h)).trans (hagree j hj)⟩

/-- **Retirement splitting identity**: on the frozen-coordinate affine section
$\mathcal{F}(z, V')$, any restriction $c$ born at $u$ splits into its completed interval plus its
surviving restriction anchored at $z$: $\langle c, y - u \rangle = \langle c, z - u \rangle +
\langle c \mathbf{1}_{V'}, y - z \rangle$. -/
theorem retirement_splitting {J : Type*} [Fintype J] {V' : Finset J} (c u z : J → ℝ)
    {y : J → ℝ} (hy : y ∈ affineSection V' z) :
    c ⬝ᵥ (y - u) = c ⬝ᵥ (z - u) + restrictVec V' c ⬝ᵥ (y - z) := by
  have hsupp : ∀ j ∉ V', (y - z) j = 0 := fun j hj ↦ by
    simp [(mem_affineSection_iff.mp hy).2 j hj]
  rw [dotProduct_restrictVec_of_supp c hsupp]; simp only [dotProduct_sub]; ring

/-- **Worked retirement row identity**: when a row $a_i$ enters normalization at $u$ with zero
accumulated discrepancy ($a_i \cdot (u - b) = 0$) and initial decomposition
$a_i \mathbf{1}_{V_u} = t_0 + c_0$, and $c_0$ later retires at $z$ (with $V_z \subseteq V_u$ and
$z = u$ outside $V_u$) under normalization $c_0 \mathbf{1}_{V_z} = t_1 + c_1$, every
$y \in \mathcal{F}(z, V_z)$ satisfies
$\langle a_i, y - b \rangle = \langle t_0, y - u \rangle + \langle c_0, z - u \rangle +
\langle t_1, y - z \rangle + \langle c_1, y - z \rangle$. -/
theorem worked_retirement_identity {J : Type*} [Fintype J] {V_u V_z : Finset J}
    {ai b u z t₀ c₀ t₁ c₁ : J → ℝ} (hsub : V_z ⊆ V_u) (hz_agree : ∀ j ∉ V_u, z j = u j)
    (hentry : ai ⬝ᵥ (u - b) = 0) (hnorm₀ : restrictVec V_u ai = t₀ + c₀)
    (hnorm₁ : restrictVec V_z c₀ = t₁ + c₁) {y : J → ℝ} (hy : y ∈ affineSection V_z z) :
    ai ⬝ᵥ (y - b) =
      t₀ ⬝ᵥ (y - u) + c₀ ⬝ᵥ (z - u) + t₁ ⬝ᵥ (y - z) + c₁ ⬝ᵥ (y - z) := by
  have hy_u : y ∈ affineSection V_u u := affineSection_mono hsub hz_agree hy
  have hsupp_u : ∀ j ∉ V_u, (y - u) j = 0 := fun j hj ↦ by
    simp [(mem_affineSection_iff.mp hy_u).2 j hj]
  have hai_split : ai ⬝ᵥ (y - b) = ai ⬝ᵥ (u - b) + ai ⬝ᵥ (y - u) := by
    simp only [dotProduct_sub]; ring
  rw [hai_split, hentry, zero_add, ← dotProduct_restrictVec_of_supp ai hsupp_u, hnorm₀,
    add_dotProduct, retirement_splitting c₀ u z hy, hnorm₁, add_dotProduct]
  ring

/-! ### Invariant initialization, step preservation, and the affine row identity -/

private lemma ite_of_true {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma ite_of_false {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma sum_dotProduct_peels_eq {J : Type*} [Fintype J] (u y : J → ℝ) :
    ∀ l : List (ℕ × (J → ℝ)),
      (l.map Prod.snd).sum ⬝ᵥ (y - u) =
        ((l.map (fun p ↦ (⟨p.1, p.2, u⟩ : PeelRecord J))).map
          fun p ↦ p.vec ⬝ᵥ (y - p.anchor)).sum
  | [] => by simp
  | hd :: tl => by
      simp only [List.map_cons, List.sum_cons, add_dotProduct, sum_dotProduct_peels_eq u y tl]

private theorem rowStateInv_of_normalized {M J : Type*} [Fintype J] {K : ℕ} {R γ : ℝ}
    (hR : 0 ≤ R) {A : Matrix M J ℝ} {b : J → ℝ} {S' : CompleteState M J} {i : M}
    {p : ℕ} (hp : p ≤ K + 1) {u : J → ℝ} (hpt' : S'.point = u)
    (hu_cube : u ∈ Set.Icc (-1 : J → ℝ) 1) {v_in : J → ℝ}
    (hv_supp : ∀ j ∉ aliveSet γ u, v_in j = 0)
    (hv_sq : ∑ j : J, v_in j ^ 2 ≤ classSize p)
    (hv_coeff : ∀ j : J, v_in j = 0 ∨ v_in j = A i j)
    {old_peels : List (PeelRecord J)}
    (hold_peels_valid : ∀ q ∈ old_peels,
      q.classIdx ≤ K ∧ q.anchor ∈ Set.Icc (-1 : J → ℝ) 1 ∧
      (∀ j : J, q.vec j = 0 ∨ q.vec j = A i j) ∧
      ∑ j : J, |q.vec j| ≤ classThreshold R q.classIdx)
    (hold_peels_sorted : (old_peels.map PeelRecord.classIdx).Pairwise (· < ·))
    (hold_peels_lt : ∀ q ∈ old_peels, q.classIdx < p)
    {old_comp : List (CompletedRecord J)}
    (hold_comp_valid : ∀ q ∈ old_comp,
      q.classIdx ≤ K ∧ q.birth ∈ Set.Icc (-1 : J → ℝ) 1 ∧
      q.retire ∈ Set.Icc (-1 : J → ℝ) 1 ∧
      (∀ j : J, q.vec j = 0 ∨ q.vec j = A i j) ∧
      |q.vec ⬝ᵥ (q.retire - q.birth)| ≤
        (3 / 2 : ℝ) * classThreshold R q.classIdx + 2 * γ * √(classSize q.classIdx))
    (hold_comp_sorted : (old_comp.map CompletedRecord.classIdx).Pairwise (· < ·))
    (hold_comp_lt : ∀ q ∈ old_comp, q.classIdx < p)
    {base_slots : ℕ → Sign → ClassSlot J}
    (hbase_lt : ∀ k < p, ∀ ε : Sign,
      (base_slots k ε).status = .unborn ∨
        ((base_slots k ε).status = .retired ∧
          (∀ j : J, (base_slots k ε).coeff j = 0 ∨ (base_slots k ε).coeff j = A i j) ∧
          0 < (base_slots k ε).capVal ∧
          (base_slots k ε).capVal ≤ Real.exp (classLogParam k)))
    (hbase_ge : ∀ k : ℕ, p ≤ k → ∀ ε : Sign, (base_slots k ε).status = .unborn)
    {nr : NormResult J} (hnr_eq : nr = normalizeFrom K (classThreshold R) p (aliveSet γ u) v_in)
    (hrow_eq : S'.rows i =
      { peels := old_peels ++ nr.peels.map (fun q ↦ ⟨q.1, q.2, u⟩)
        completed := old_comp
        mode := match nr.outcome with
          | .active k_new c_new => .active k_new c_new u
          | .terminal r_new => .terminal r_new u })
    (hslot_eq : ∀ k : ℕ, ∀ ε : Sign, S'.slots k (i, ε) =
      match nr.outcome with
      | .active k_new c_new => if k = k_new then bornLiveSlot c_new u else base_slots k ε
      | .terminal _ => base_slots k ε)
    (hid_in : ∀ y ∈ affineSection (aliveSet γ u) u,
      A i ⬝ᵥ (y - b) =
        (old_peels.map fun q ↦ q.vec ⬝ᵥ (y - q.anchor)).sum +
          (old_comp.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum +
          v_in ⬝ᵥ (y - u)) :
    RowStateInv K R γ A b S' i := by
  have hspec := normalizeFrom_spec hp (classThreshold_pos hR) (aliveSet γ u) hv_supp hv_sq
  rw [← hnr_eq] at hspec
  obtain ⟨_, hsplit, ⟨hp_coeff, ho_coeff⟩, ⟨hp_bounds, hp_sort⟩, hout⟩ := hspec
  have hpeels_eq : (S'.rows i).peels = old_peels ++ nr.peels.map (fun q ↦ ⟨q.1, q.2, u⟩) := by
    rw [hrow_eq]
  have hcomp_eq : (S'.rows i).completed = old_comp := by rw [hrow_eq]
  have hp_valid : ∀ q ∈ (S'.rows i).peels,
      q.classIdx ≤ K ∧ q.anchor ∈ Set.Icc (-1 : J → ℝ) 1 ∧
      (∀ j : J, q.vec j = 0 ∨ q.vec j = A i j) ∧
      ∑ j : J, |q.vec j| ≤ classThreshold R q.classIdx := by
    rw [hpeels_eq]; intro q hq
    rcases List.mem_append.mp hq with hold | hnew
    · exact hold_peels_valid q hold
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hnew
      obtain ⟨_, hrK, hrl1⟩ := hp_bounds r hr
      exact ⟨hrK, hu_cube, fun j ↦ zero_or_eq_trans (hp_coeff r hr j) (hv_coeff j), hrl1⟩
  have hp_sorted : ((S'.rows i).peels.map PeelRecord.classIdx).Pairwise (· < ·) := by
    rw [hpeels_eq, List.map_append, List.map_map, List.pairwise_append]
    refine ⟨hold_peels_sorted, hp_sort, fun a ha d hd ↦ ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
    exact (hold_peels_lt q hq).trans_le (hp_bounds r hr).1
  have hid_out : ∀ y ∈ affineSection (aliveSet γ u) u,
      A i ⬝ᵥ (y - b) =
        ((S'.rows i).peels.map fun q ↦ q.vec ⬝ᵥ (y - q.anchor)).sum +
          ((S'.rows i).completed.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum +
          nr.outcome.vec ⬝ᵥ (y - u) := by
    intro y hy
    rw [hpeels_eq, hcomp_eq, hid_in y hy, hsplit, add_dotProduct, sum_dotProduct_peels_eq,
      List.map_append, List.sum_append]
    ring
  refine ⟨hp_valid, hp_sorted, hcomp_eq ▸ hold_comp_valid, hcomp_eq ▸ hold_comp_sorted, ?_⟩
  cases hnr : nr.outcome with
  | active k_new c_new =>
    rw [hnr] at hout
    rw [hnr, NormOutcome.vec_active] at ho_coeff hid_out
    obtain ⟨hp_le_k, hkK, hpeels_new_le, hc_supp, hc_gt, hc_sq, hc_inf⟩ := hout
    have hmode_eq : (S'.rows i).mode = .active k_new c_new u := by rw [hrow_eq, hnr]
    rw [hmode_eq, RowModeInv_active, hpt']
    refine ⟨hkK, hu_cube, fun j ↦ zero_or_eq_trans (ho_coeff j) (hv_coeff j),
      (aliveSize_eq_sum_sq_of_supp hc_supp).symm ▸ hc_gt, hc_sq, hc_inf, ?_,
      hcomp_eq ▸ fun q hq ↦ (hold_comp_lt q hq).trans_le hp_le_k, hid_out, ?_, ?_, ?_⟩
    · rw [hpeels_eq]; intro q hq
      rcases List.mem_append.mp hq with hold | hnew
      · exact (hold_peels_lt q hold).le.trans hp_le_k
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hnew; exact hpeels_new_le r hr
    · intro ε
      have hsl : S'.slots k_new (i, ε) = bornLiveSlot c_new u := by
        rw [hslot_eq k_new ε, hnr]; exact ite_of_true rfl _ _
      refine ⟨by simp [hsl], by simp [hsl],
        Or.inl ⟨by simp [hsl], ?_, by simp [hsl, regDiscrepancy_self]⟩⟩
      rw [regDiscrepancy_self]; exact classThreshold_pos hR k_new
    · intro k hk ε
      have hsl : S'.slots k (i, ε) = base_slots k ε := by
        rw [hslot_eq k ε, hnr]; exact ite_of_false hk.ne' _ _
      rw [hsl]; exact hbase_ge k (hp_le_k.trans hk.le) ε
    · intro k hk ε
      have hsl : S'.slots k (i, ε) = base_slots k ε := by
        rw [hslot_eq k ε, hnr]; exact ite_of_false hk.ne _ _
      rw [hsl]
      by_cases hkp : k < p
      · exact hbase_lt k hkp ε
      · exact Or.inl (hbase_ge k (not_lt.mp hkp) ε)
  | terminal r_new =>
    rw [hnr] at hout
    rw [hnr, NormOutcome.vec_terminal] at ho_coeff hid_out
    obtain ⟨_, hr_sq⟩ := hout
    have hmode_eq : (S'.rows i).mode = .terminal r_new u := by rw [hrow_eq, hnr]
    rw [hmode_eq, RowModeInv_terminal, hpt']
    refine ⟨hu_cube, fun j ↦ zero_or_eq_trans (ho_coeff j) (hv_coeff j), hr_sq, hid_out, ?_, ?_⟩
    · intro k _ ε; rw [hslot_eq k ε, hnr]
      by_cases hkp : k < p
      · exact hbase_lt k hkp ε
      · exact Or.inl (hbase_ge k (not_lt.mp hkp) ε)
    · intro k hk ε; rw [hslot_eq k ε, hnr]; exact hbase_ge k (by omega) ε

/-- **Row-invariant initialization**: if $R \ge 0$, $b \in [-1, 1]^J$, and $|b(j)| < 1 - \gamma$
for all $j \in J$, then `initState K R γ A b` satisfies `RowStateInv` for every row $i \in M$ and
has zero centered exponential sums $G^{(j,k)} = 0$ for all $k$ and $j$. -/
theorem rowStateInv_initState {M J : Type*} [Fintype M] [Fintype J] (K : ℕ) {R γ : ℝ}
    (hR : 0 ≤ R) (A : Matrix M J ℝ) {b : J → ℝ} (hb : b ∈ Set.Icc (-1 : J → ℝ) 1)
    (hb_alive : ∀ j : J, |b j| < 1 - γ) :
    (∀ i : M, RowStateInv K R γ A b (initState K R γ A b) i) ∧
      ∀ k : ℕ, ∀ j : J, (initState K R γ A b).centeredExpSum k j = 0 := by
  have halive_univ : aliveSet γ b = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun j ↦ mem_aliveSet_iff.mpr (hb_alive j)
  refine ⟨fun i ↦ ?_, fun k j ↦ ?_⟩
  · by_cases hlarge : largeRowCutoff < aliveSize γ b (A i)
    · have hrow := initState_rows_of_large K R γ A b hlarge
      refine ⟨by rw [hrow]; simp, by rw [hrow]; simp, by rw [hrow]; simp, by rw [hrow]; simp, ?_⟩
      rw [hrow, RowModeInv_large, hrow, initState_point]
      refine ⟨hlarge, rfl, rfl, by simp, fun k ε ↦ ?_⟩
      rw [initState_slots_of_large K R γ A b k ε hlarge, unbornSlot_status]
    · have hrest_eq : restrictVec (aliveSet γ b) (A i) = A i := by
        ext j; exact restrictVec_apply_mem (A i) (halive_univ ▸ Finset.mem_univ j)
      refine rowStateInv_of_normalized hR (Nat.zero_le (K + 1)) (initState_point K R γ A b) hb
        (v_in := restrictVec (aliveSet γ b) (A i)) (fun j hj ↦ restrictVec_apply_notMem (A i) hj)
        (by rw [sum_sq_restrictVec_aliveSet, classSize_zero]; exact not_lt.mp hlarge)
        (fun j ↦ restrictVec_eq_zero_or_self _ (A i) j)
        (old_peels := []) (by simp) (by simp) (by simp)
        (old_comp := []) (by simp) (by simp) (by simp)
        (base_slots := fun _ _ ↦ unbornSlot b) (fun k hk _ ↦ by omega)
        (fun _ _ _ ↦ unbornSlot_status b) rfl
        (by rw [List.nil_append]; exact initState_rows_of_small K R γ A b hlarge)
        (fun k ε ↦ initState_slots_of_small K R γ A b k ε hlarge) (fun y _ ↦ by simp [hrest_eq])
  · rw [CompleteState.centeredExpSum_eq_sum]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨i, ε⟩ := a
    have hne : ((initState K R γ A b).slots k (i, ε)).status ≠ .unborn :=
      (initState K R γ A b).mem_bornSlots_iff.mp ha
    have hcap1 : ((initState K R γ A b).slots k (i, ε)).capVal = 1 := by
      by_cases hlarge : largeRowCutoff < aliveSize γ b (A i)
      · rw [initState_slots_of_large K R γ A b k ε hlarge, unbornSlot_status] at hne
        exact absurd rfl hne
      · have hsl : (initState K R γ A b).slots k (i, ε) =
            match (normalizeFrom K (classThreshold R) 0 (aliveSet γ b)
              (restrictVec (aliveSet γ b) (A i))).outcome with
            | .active k_act c_act => if k = k_act then bornLiveSlot c_act b else unbornSlot b
            | .terminal _ => unbornSlot b :=
          initState_slots_of_small K R γ A b k ε hlarge
        rw [hsl] at hne ⊢
        cases hnr : (normalizeFrom K (classThreshold R) 0 (aliveSet γ b)
            (restrictVec (aliveSet γ b) (A i))).outcome with
        | active k_act c_act =>
          rw [hnr] at hne
          by_cases hkk : k = k_act
          · exact (congrArg ClassSlot.capVal (ite_of_true hkk _ _)).trans
              (bornLiveSlot_capVal c_act b)
          · exact absurd ((congrArg ClassSlot.status (ite_of_false hkk _ _)).trans
              (unbornSlot_status b)) hne
        | terminal _ =>
          rw [hnr] at hne; exact absurd (unbornSlot_status b) hne
    rw [hcap1, sub_self, mul_zero]

/-- **Preservation of `RowStateInv` under `completeStep`**: along any unit direction $v$ supported
on `aliveSet γ S.point`, orthogonal to `S.point`, and orthogonal to the alive restriction of `A i`
(if row `i` is large) and to every alive dangerous moving gradient of row `i`, `completeStep`
preserves `RowStateInv K R γ A b · i`. -/
theorem rowStateInv_completeStep {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    (hR : 0 ≤ R) (hγ_pos : 0 < γ) (hγ_lt : γ < 1) {A : Matrix M J ℝ} {b : J → ℝ}
    {S : CompleteState M J} {i : M} {v : J → ℝ}
    (hx : S.point ∈ Set.Icc (-1 : J → ℝ) 1) (hinv : RowStateInv K R γ A b S i)
    (hsupp : ∀ j ∉ aliveSet γ S.point, v j = 0) (hnorm : ∑ j : J, v j ^ 2 = 1)
    (horth : S.point ⬝ᵥ v = 0)
    (hlarge_orth : i ∈ S.largeRows → restrictVec (aliveSet γ S.point) (A i) ⬝ᵥ v = 0)
    (hdang_orth : ∀ k ≤ K, ∀ ε : Sign, (i, ε) ∈ S.dangerousSlots k →
      restrictVec (aliveSet γ S.point)
        (movingGrad (classBeta R k) (S.slots k (i, ε)).coeff ε S.point) ⬝ᵥ v = 0) :
    RowStateInv K R γ A b (completeStep K R γ A S v) i := by
  obtain ⟨hx'_cube, hagree, _, _, halive_sub⟩ :=
    step_mem_cube_and_norm_sq hγ_pos hγ_lt hx hsupp hnorm horth
  set x := S.point; set x' := x + γ • v; set V := aliveSet γ x; set V' := aliveSet γ x'
  have hpt' : (completeStep K R γ A S v).point = x' := completeStep_point K R γ A S v
  have hsec_sub : affineSection V' x' ⊆ affineSection V x := affineSection_mono halive_sub hagree
  have hmode := hinv.mode_inv
  cases hm : (S.rows i).mode with
  | large =>
    rw [hm, RowModeInv_large] at hmode
    obtain ⟨_, hpeels_nil, hcomp_nil, hdisc0, hslots_unb⟩ := hmode
    have hi_large : i ∈ S.largeRows := S.mem_largeRows_iff.mpr (hm ▸ RowMode.isLarge_large)
    have hai_orth : A i ⬝ᵥ v = 0 := by
      rw [← dotProduct_restrictVec_of_supp (A i) hsupp]; exact hlarge_orth hi_large
    have hdisc0' : A i ⬝ᵥ (x' - b) = 0 := by
      have hexp : x' - b = (x - b) + γ • v := by
        ext j; dsimp only [x', Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
      rw [hexp, dotProduct_add, dotProduct_smul, smul_eq_mul, hdisc0, hai_orth, mul_zero,
        add_zero]
    by_cases hstay : largeRowCutoff < aliveSize γ x' (A i)
    · have hrow := completeStep_rows_large_stay K R γ A S v hm hstay
      refine ⟨hrow ▸ hinv.peels_valid, hrow ▸ hinv.peels_sorted,
        hrow ▸ hinv.completed_valid, hrow ▸ hinv.completed_sorted, ?_⟩
      rw [hrow, hm, RowModeInv_large, hrow, hpt']
      refine ⟨hstay, hpeels_nil, hcomp_nil, hdisc0', fun k ε ↦ ?_⟩
      rw [completeStep_slots_large_stay K R γ A S v k ε hm hstay]; exact hslots_unb k ε
    · refine rowStateInv_of_normalized hR (Nat.zero_le (K + 1)) hpt' hx'_cube
        (v_in := restrictVec V' (A i)) (fun j hj ↦ restrictVec_apply_notMem (A i) hj)
        (by rw [sum_sq_restrictVec_aliveSet, classSize_zero]; exact not_lt.mp hstay)
        (fun j ↦ restrictVec_eq_zero_or_self _ (A i) j)
        (old_peels := (S.rows i).peels) hinv.peels_valid hinv.peels_sorted
        (by rw [hpeels_nil]; simp)
        (old_comp := (S.rows i).completed) hinv.completed_valid hinv.completed_sorted
        (by rw [hcomp_nil]; simp)
        (base_slots := fun k ε ↦ S.slots k (i, ε)) (fun k hk _ ↦ by omega)
        (fun k _ ε ↦ hslots_unb k ε) rfl
        (completeStep_rows_large_enter K R γ A S v hm hstay)
        (fun k ε ↦ completeStep_slots_large_enter K R γ A S v k ε hm hstay) (fun y hy ↦ ?_)
      have hsupp_y : ∀ j ∉ V', (y - x') j = 0 := fun j hj ↦ by
        simp [(mem_affineSection_iff.mp hy).2 j hj]
      have hai_split : A i ⬝ᵥ (y - b) = A i ⬝ᵥ (x' - b) + A i ⬝ᵥ (y - x') := by
        simp only [dotProduct_sub]; ring
      rw [hpeels_nil, hcomp_nil, List.map_nil, List.sum_nil, List.map_nil, List.sum_nil,
        add_zero, zero_add, hai_split, hdisc0', zero_add,
        dotProduct_restrictVec_of_supp (A i) hsupp_y]
  | active k_old c_old u_old =>
    rw [hm, RowModeInv_active] at hmode
    obtain ⟨hk_old, hu_old, hc_coeff, _, hcsq_old, hcap_old, hpeels_le, hcomp_lt, hrow_id,
      hsl_act, hsl_gt, hsl_lt⟩ := hmode
    have hZ'_step : ∀ ε : Sign,
        let sl := S.slots k_old (i, ε)
        let Z' := regDiscrepancy (classBeta R k_old) c_old u_old ε x'
        let X' := if sl.status = .live then updatedLiveCapVal R k_old sl x x' ε else sl.capVal
        Z' ≤ classThreshold R k_old + 2 * γ * √(classSize k_old) ∧
        0 < X' ∧ X' ≤ Real.exp (classLogParam k_old) ∧
        ((sl.status = .live →
          (classThreshold R k_old ≤ Z' → X' = Real.exp (classLogParam k_old)) ∧
          (¬ classThreshold R k_old ≤ Z' → X' = Real.exp (classLambda R k_old * Z'))) ∧
         (sl.status = .dangerous → X' = Real.exp (classLogParam k_old))) := by
      intro ε sl Z' X'
      obtain ⟨hsl_c, hsl_b, hsl_st⟩ := hsl_act ε
      have hlam_pos : 0 < classLambda R k_old := classLambda_pos hR k_old
      have hB_pos : 0 < classThreshold R k_old := classThreshold_pos hR k_old
      have hlamB : classLambda R k_old * classThreshold R k_old = classLogParam k_old := by
        rw [classLambda_def]; exact div_mul_cancel₀ _ hB_pos.ne'
      rcases hsl_st with ⟨hst_live, hZ_lt, hcap_eq⟩ | ⟨hst_dang, hcap_eq, hZ_le⟩
      · have hX'_eq : X' = min (Real.exp (classLogParam k_old))
            (Real.exp (classLambda R k_old * Z')) := by
          dsimp only [X', Z']
          rw [ite_of_true hst_live, updatedLiveCapVal_def, hsl_c, hsl_b, hcap_eq, ← Real.exp_add]
          congr 2; ring
        have hinc := regDiscrepancy_step_le_two_mul_sqrt hR hγ_pos.le u_old ε hx hcsq_old
          hcap_old hnorm
        have hZ'_le : Z' ≤ classThreshold R k_old + 2 * γ * √(classSize k_old) := by
          dsimp only [Z', x']; linarith [hZ_lt, hinc]
        refine ⟨hZ'_le, hX'_eq ▸ lt_min (Real.exp_pos _) (Real.exp_pos _),
          hX'_eq ▸ min_le_left _ _,
          ⟨fun _ ↦ ⟨?_, ?_⟩, fun hd ↦ by rw [hst_live] at hd; cases hd⟩⟩
        · intro hcross; rw [hX'_eq]; refine min_eq_left (Real.exp_le_exp.mpr ?_)
          calc classLogParam k_old
              = classLambda R k_old * classThreshold R k_old := hlamB.symm
            _ ≤ classLambda R k_old * Z' := mul_le_mul_of_nonneg_left hcross hlam_pos.le
        · intro hnot_cross; rw [hX'_eq]; refine min_eq_right (Real.exp_le_exp.mpr ?_)
          calc classLambda R k_old * Z'
              ≤ classLambda R k_old * classThreshold R k_old :=
                mul_le_mul_of_nonneg_left (not_le.mp hnot_cross).le hlam_pos.le
            _ = classLogParam k_old := hlamB
      · have hdang_ne_live : sl.status ≠ .live := by rw [hst_dang]; decide
        have hX'_eq : X' = Real.exp (classLogParam k_old) := by
          dsimp only [X']; rw [ite_of_false hdang_ne_live, hcap_eq]
        have horth_g : movingGrad (classBeta R k_old) c_old ε x ⬝ᵥ v = 0 := by
          rw [← hsl_c, ← dotProduct_restrictVec_of_supp _ hsupp]
          exact hdang_orth k_old hk_old ε (S.mem_dangerousSlots_iff.mpr hst_dang)
        have hnonpos := regDiscrepancy_step_nonpos_of_orth (classBeta_pos hR k_old).le
          u_old ε γ horth_g
        have hZ'_le : Z' ≤ classThreshold R k_old + 2 * γ * √(classSize k_old) := by
          dsimp only [Z', x']; linarith [hZ_le, hnonpos]
        exact ⟨hZ'_le, hX'_eq ▸ Real.exp_pos _, hX'_eq.le,
          ⟨fun hl ↦ absurd hl hdang_ne_live, fun _ ↦ hX'_eq⟩⟩
    by_cases hsurv : classSize k_old / 2 < aliveSize γ x' c_old
    · have hrow := completeStep_rows_active_survive K R γ A S v hm hsurv
      refine ⟨hrow ▸ hinv.peels_valid, hrow ▸ hinv.peels_sorted,
        hrow ▸ hinv.completed_valid, hrow ▸ hinv.completed_sorted, ?_⟩
      rw [hrow, hm, RowModeInv_active, hrow, hpt']
      refine ⟨hk_old, hu_old, hc_coeff, hsurv, hcsq_old, hcap_old, hpeels_le, hcomp_lt,
        fun y hy ↦ hrow_id y (hsec_sub hy), ?_, ?_, ?_⟩
      · intro ε
        let sl := S.slots k_old (i, ε)
        let X' := if sl.status = .live then updatedLiveCapVal R k_old sl x x' ε else sl.capVal
        have hsl : (completeStep K R γ A S v).slots k_old (i, ε) =
            if sl.status = .live then
              if classThreshold R k_old ≤
                  regDiscrepancy (classBeta R k_old) c_old u_old ε x' then
                { sl with status := .dangerous, capVal := X' }
              else { sl with status := .live, capVal := X' }
            else { sl with capVal := X' } := by
          simpa only [ite_true] using
            completeStep_slots_active_survive K R γ A S v k_old ε hm hsurv
        rw [hsl]
        obtain ⟨hsl_c, hsl_b, hsl_st⟩ := hsl_act ε
        obtain ⟨hZ'_le, _, _, hcases⟩ := hZ'_step ε
        rcases hsl_st with ⟨hst_live, _, _⟩ | ⟨hst_dang, _, _⟩
        · rw [ite_of_true hst_live]
          by_cases hcross : classThreshold R k_old ≤
              regDiscrepancy (classBeta R k_old) c_old u_old ε x'
          · rw [ite_of_true hcross]
            exact ⟨hsl_c, hsl_b, Or.inr ⟨rfl, (hcases.1 hst_live).1 hcross, hZ'_le⟩⟩
          · rw [ite_of_false hcross]
            exact ⟨hsl_c, hsl_b, Or.inl ⟨rfl, not_le.mp hcross, (hcases.1 hst_live).2 hcross⟩⟩
        · have hdang_ne_live : sl.status ≠ .live := by rw [hst_dang]; decide
          rw [ite_of_false hdang_ne_live]
          exact ⟨hsl_c, hsl_b, Or.inr ⟨hst_dang, hcases.2 hst_dang, hZ'_le⟩⟩
      · intro k hk ε
        have hsl : (completeStep K R γ A S v).slots k (i, ε) = S.slots k (i, ε) := by
          simpa only [hk.ne', ite_false] using
            completeStep_slots_active_survive K R γ A S v k ε hm hsurv
        rw [hsl]; exact hsl_gt k hk ε
      · intro k hk ε
        have hsl : (completeStep K R γ A S v).slots k (i, ε) = S.slots k (i, ε) := by
          simpa only [hk.ne, ite_false] using
            completeStep_slots_active_survive K R γ A S v k ε hm hsurv
        rw [hsl]; exact hsl_lt k hk ε
    · have hlife_ret : |c_old ⬝ᵥ (x' - u_old)| ≤
          (3 / 2 : ℝ) * classThreshold R k_old + 2 * γ * √(classSize k_old) :=
        abs_dotProduct_sub_le_of_regDiscrepancy_le hR hu_old hx'_cube hcsq_old
          fun ε ↦ (hZ'_step ε).1
      set base_sl : ℕ → Sign → ClassSlot J := fun k ε ↦
        if k = k_old then
          let sl := S.slots k_old (i, ε)
          let X' := if sl.status = .live then updatedLiveCapVal R k_old sl x x' ε else sl.capVal
          { sl with status := .retired, capVal := X' }
        else S.slots k (i, ε)
      set nr := normalizeFrom K (classThreshold R) (k_old + 1) V' (restrictVec V' c_old)
      have hv'_supp : ∀ j ∉ V', restrictVec V' c_old j = 0 :=
        fun j hj ↦ restrictVec_apply_notMem c_old hj
      have hv'_sq : ∑ j : J, (restrictVec V' c_old j) ^ 2 ≤ classSize (k_old + 1) := by
        rw [sum_sq_restrictVec_aliveSet, classSize_succ]; exact not_lt.mp hsurv
      have hspec_nr := normalizeFrom_spec (Nat.add_le_add_right hk_old 1) (classThreshold_pos hR)
        V' hv'_supp hv'_sq
      refine rowStateInv_of_normalized hR (Nat.add_le_add_right hk_old 1) hpt' hx'_cube
        (v_in := restrictVec V' c_old) hv'_supp hv'_sq
        (fun j ↦ zero_or_eq_trans (restrictVec_eq_zero_or_self V' c_old j) (hc_coeff j))
        (old_peels := (S.rows i).peels) hinv.peels_valid hinv.peels_sorted
        (fun q hq ↦ Nat.lt_succ_of_le (hpeels_le q hq))
        (old_comp := (S.rows i).completed ++ [⟨k_old, c_old, u_old, x'⟩])
        (fun q hq ↦ by
          rcases List.mem_append.mp hq with hold | hnew
          · exact hinv.completed_valid q hold
          · rcases List.mem_singleton.mp hnew with rfl
            exact ⟨hk_old, hu_old, hx'_cube, hc_coeff, hlife_ret⟩)
        (by
          rw [List.map_append, List.map_singleton, List.pairwise_append]
          refine ⟨hinv.completed_sorted, List.pairwise_singleton _ _, fun a ha d hd ↦ ?_⟩
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
          rcases List.mem_singleton.mp hd with rfl; exact hcomp_lt q hq)
        (fun q hq ↦ by
          rcases List.mem_append.mp hq with hold | hnew
          · exact (hcomp_lt q hold).trans (Nat.lt_succ_self k_old)
          · rcases List.mem_singleton.mp hnew with rfl; exact Nat.lt_succ_self k_old)
        (base_slots := base_sl)
        (fun k hk ε ↦ by
          dsimp only [base_sl]
          by_cases hkk : k = k_old
          · subst hkk; rw [ite_of_true rfl]
            obtain ⟨hsl_c, _, _⟩ := hsl_act ε
            obtain ⟨_, hX'_pos, hX'_le, _⟩ := hZ'_step ε
            exact Or.inr ⟨rfl, fun j ↦ hsl_c ▸ hc_coeff j, hX'_pos, hX'_le⟩
          · rw [ite_of_false hkk]; exact hsl_lt k (by omega) ε)
        (fun k hk ε ↦ by
          dsimp only [base_sl]; rw [ite_of_false (by omega)]; exact hsl_gt k (by omega) ε)
        (nr := nr) rfl
        (completeStep_rows_active_retire K R γ A S v hm hsurv)
        (fun k ε ↦ by
          have hsl : (completeStep K R γ A S v).slots k (i, ε) =
              if k = k_old then
                let sl := S.slots k_old (i, ε)
                let X' :=
                  if sl.status = .live then updatedLiveCapVal R k_old sl x x' ε else sl.capVal
                { sl with status := .retired, capVal := X' }
              else
                match nr.outcome with
                | .active k_new c_new =>
                  if k = k_new then bornLiveSlot c_new x' else S.slots k (i, ε)
                | .terminal _ => S.slots k (i, ε) :=
            completeStep_slots_active_retire K R γ A S v k ε hm hsurv
          rw [hsl]
          by_cases hkk : k = k_old
          · rw [ite_of_true hkk]
            have hbase_eq : base_sl k ε =
                (let sl := S.slots k_old (i, ε)
                 let X' :=
                   if sl.status = .live then updatedLiveCapVal R k_old sl x x' ε else sl.capVal
                 { sl with status := .retired, capVal := X' }) := ite_of_true hkk _ _
            rw [← hbase_eq]
            have hout := hspec_nr.2.2.2.2
            cases hnr : nr.outcome with
            | active k_new c_new =>
              rw [hnr] at hout
              have hk_lt : k_old + 1 ≤ k_new := hout.1
              have hne_new : k ≠ k_new := by omega
              exact (ite_of_false hne_new (bornLiveSlot c_new x') (base_sl k ε)).symm
            | terminal _ => rfl
          · rw [ite_of_false hkk]
            have hbase_eq : S.slots k (i, ε) = base_sl k ε := (ite_of_false hkk _ _).symm
            cases nr.outcome with
            | active k_new c_new =>
              change (if k = k_new then bornLiveSlot c_new x' else S.slots k (i, ε)) =
                if k = k_new then bornLiveSlot c_new x' else base_sl k ε
              rw [hbase_eq]
            | terminal _ => exact hbase_eq)
        (fun y hy ↦ by
          rw [hrow_id y (hsec_sub hy), retirement_splitting c_old u_old x' hy,
            List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          ring)
  | terminal r_old u_old =>
    rw [hm, RowModeInv_terminal] at hmode
    obtain ⟨hu_old, hr_coeff, hr_sq, hrow_id, hsl_le, hsl_gt⟩ := hmode
    have hrow := completeStep_rows_terminal K R γ A S v hm
    refine ⟨hrow ▸ hinv.peels_valid, hrow ▸ hinv.peels_sorted,
      hrow ▸ hinv.completed_valid, hrow ▸ hinv.completed_sorted, ?_⟩
    rw [hrow, hm, RowModeInv_terminal, hrow, hpt']
    refine ⟨hu_old, hr_coeff, hr_sq, fun y hy ↦ hrow_id y (hsec_sub hy),
      fun k hk ε ↦ ?_, fun k hk ε ↦ ?_⟩
    · rw [completeStep_slots_terminal K R γ A S v k ε hm]; exact hsl_le k hk ε
    · rw [completeStep_slots_terminal K R γ A S v k ε hm]; exact hsl_gt k hk ε

/-- **Affine row identity**: in any state satisfying `RowStateInv` for row $i$, if row $i$ is
still large then $\langle a_i, x - b \rangle = 0$, and once row $i$ has entered normalization
every $y \in \mathcal{F}(x, V)$ satisfies
$\langle a_i, y - b \rangle = \sum_{(t,u) \in \mathcal{P}_i} \langle t, y - u \rangle +
\sum_{(c,u,z) \in \mathcal{C}_i} \langle c, z - u \rangle + \mathcal{R}_i(y)$. -/
theorem affine_row_identity {M J : Type*} [Fintype J] {K : ℕ} {R γ : ℝ} {A : Matrix M J ℝ}
    {b : J → ℝ} {S : CompleteState M J} {i : M} (hinv : RowStateInv K R γ A b S i) :
    ((S.rows i).mode = .large → A i ⬝ᵥ (S.point - b) = 0) ∧
    ((S.rows i).mode ≠ .large →
      ∀ y ∈ affineSection (aliveSet γ S.point) S.point,
        A i ⬝ᵥ (y - b) =
          ((S.rows i).peels.map fun p ↦ p.vec ⬝ᵥ (y - p.anchor)).sum +
            ((S.rows i).completed.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum +
            (S.rows i).mode.residualTerm y) := by
  have hmode := hinv.mode_inv
  cases hm : (S.rows i).mode with
  | large =>
    rw [hm, RowModeInv_large] at hmode
    exact ⟨fun _ ↦ hmode.2.2.2.1, fun hne ↦ absurd rfl hne⟩
  | active k_act c_act u_act =>
    rw [hm, RowModeInv_active] at hmode
    refine ⟨fun hl ↦ (nomatch hl), fun _ y hy ↦ ?_⟩
    rw [RowMode.residualTerm_active]; exact hmode.2.2.2.2.2.2.2.2.1 y hy
  | terminal r_term u_term =>
    rw [hm, RowModeInv_terminal] at hmode
    refine ⟨fun hl ↦ (nomatch hl), fun _ y hy ↦ ?_⟩
    rw [RowMode.residualTerm_terminal]; exact hmode.2.2.2.1 y hy

/-! ### Row discrepancy estimate from history -/

private lemma abs_list_sum_le {α : Type*} (g : α → ℝ) :
    ∀ l : List α, |(l.map g).sum| ≤ (l.map (fun a ↦ |g a|)).sum
  | [] => by simp
  | hd :: tl => by
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_list_sum_le g tl))

private lemma list_sum_map_le_of_nodup_subset {f : ℕ → ℝ} :
    ∀ {ks : List ℕ} {s : Finset ℕ},
      ks.Nodup → (∀ k ∈ ks, k ∈ s) → (∀ k ∈ s, 0 ≤ f k) → (ks.map f).sum ≤ ∑ k ∈ s, f k
  | [], s, _, _, hf => by simp only [List.map_nil, List.sum_nil]; exact Finset.sum_nonneg hf
  | k :: rest, s, hnodup, hmem, hf => by
      rw [List.nodup_cons] at hnodup
      obtain ⟨hk_notMem, hrest_nodup⟩ := hnodup
      have hrest_mem : ∀ m ∈ rest, m ∈ s.erase k := fun m hm ↦
        Finset.mem_erase.mpr ⟨fun hmk ↦ hk_notMem (hmk ▸ hm), hmem m (List.mem_cons_of_mem k hm)⟩
      have hrec := list_sum_map_le_of_nodup_subset hrest_nodup hrest_mem
        fun m hm ↦ hf m (Finset.mem_of_mem_erase hm)
      simp only [List.map_cons, List.sum_cons]
      exact (add_le_add le_rfl hrec).trans_eq
        (Finset.add_sum_erase s f (hmem k List.mem_cons_self))

private lemma list_sum_map_le_map {α : Type*} (idx : α → ℕ) (val : α → ℝ) (f : ℕ → ℝ) :
    ∀ {l : List α}, (∀ a ∈ l, val a ≤ f (idx a)) → (l.map val).sum ≤ ((l.map idx).map f).sum
  | [], _ => by simp
  | hd :: tl, hval => by
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hval hd List.mem_cons_self)
        (list_sum_map_le_map idx val f fun a ha ↦ hval a (List.mem_cons_of_mem hd ha))

private lemma list_sum_le_sum_range_of_pairwise_lt {α : Type*} (idx : α → ℕ) (val : α → ℝ)
    (f : ℕ → ℝ) (K : ℕ) (hf_nonneg : ∀ k ∈ Finset.range (K + 1), 0 ≤ f k) {l : List α}
    (hsort : (l.map idx).Pairwise (· < ·)) (hle : ∀ a ∈ l, idx a ≤ K)
    (hval : ∀ a ∈ l, val a ≤ f (idx a)) :
    (l.map val).sum ≤ ∑ k ∈ Finset.range (K + 1), f k := by
  refine (list_sum_map_le_map idx val f hval).trans
    (list_sum_map_le_of_nodup_subset (hsort.imp ne_of_lt) ?_ hf_nonneg)
  intro k hk; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle a ha))

private lemma sum_abs_le_one_of_sum_sq_le {J : Type*} [Fintype J] {s : ℝ} {r : J → ℝ}
    (hr_sq : ∑ j : J, r j ^ 2 ≤ s) (hs_card : s * (Fintype.card J : ℝ) ≤ 1) :
    ∑ j : J, |r j| ≤ 1 := by
  have hdouble : 2 * (∑ j : J, |r j|) ^ 2 ≤ 2 * ((Fintype.card J : ℝ) * ∑ j : J, r j ^ 2) := by
    have lhs_eq : 2 * (∑ j : J, |r j|) ^ 2 = ∑ i : J, ∑ j : J, 2 * (|r i| * |r j|) := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have rhs_eq : 2 * ((Fintype.card J : ℝ) * ∑ j : J, r j ^ 2) =
        ∑ i : J, ∑ j : J, (r i ^ 2 + r j ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [lhs_eq, rhs_eq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [sq_nonneg (|r i| - |r j|), sq_abs (r i), sq_abs (r j)]
  have hprod_le : (Fintype.card J : ℝ) * ∑ j : J, r j ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hr_sq (Nat.cast_nonneg _)).trans (mul_comm s _ ▸ hs_card)
  have hsum_nonneg : 0 ≤ ∑ j : J, |r j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith

/-- **Row discrepancy estimate from history**: in any cube state satisfying `RowStateInv` across
all rows under the cutoff condition $s_{K+1} |J| \le 1$, every row satisfies
$|(A(x - b))_i| \le \frac{7}{2} \sum_{k=0}^K B_k(R) + 2 + 21 \gamma$, and hence
$\lVert A(x - b) \rVert_\infty \le \frac{7}{2} \sum_{k=0}^K B_k(R) + 2 + 21 \gamma$. -/
theorem row_bound_from_history {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    (hR : 0 ≤ R) (hγ : 0 ≤ γ) {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hx : S.point ∈ Set.Icc (-1 : J → ℝ) 1) (hinv : ∀ i : M, RowStateInv K R γ A b S i)
    (hcutoff : classSize (K + 1) * (Fintype.card J : ℝ) ≤ 1) :
    (∀ i : M, |(A *ᵥ (S.point - b)) i| ≤
        (7 / 2 : ℝ) * (∑ k ∈ Finset.range (K + 1), classThreshold R k) + 2 + 21 * γ) ∧
      ‖A *ᵥ (S.point - b)‖ ≤
        (7 / 2 : ℝ) * (∑ k ∈ Finset.range (K + 1), classThreshold R k) + 2 + 21 * γ := by
  set Bsum : ℝ := ∑ k ∈ Finset.range (K + 1), classThreshold R k
  set C : ℝ := (7 / 2 : ℝ) * Bsum + 2 + 21 * γ
  have hBsum_nonneg : 0 ≤ Bsum := Finset.sum_nonneg fun k _ ↦ (classThreshold_pos hR k).le
  have hC_nonneg : 0 ≤ C := by dsimp only [C]; linarith
  have hsqrt_sum : γ * (2 * ∑ k ∈ Finset.range (K + 1), √(classSize k)) ≤ 21 * γ := by
    have hlt := (two_mul_sum_sqrt_classSize_lt K).le; nlinarith
  have hrow_bound : ∀ i : M, |(A *ᵥ (S.point - b)) i| ≤ C := by
    intro i
    change |A i ⬝ᵥ (S.point - b)| ≤ C
    have hx_sec : S.point ∈ affineSection (aliveSet γ S.point) S.point :=
      affineSection_self_mem (aliveSet γ S.point) hx
    have hpeel_sum : |((S.rows i).peels.map fun p ↦ p.vec ⬝ᵥ (S.point - p.anchor)).sum| ≤
        2 * Bsum := by
      calc |((S.rows i).peels.map fun p ↦ p.vec ⬝ᵥ (S.point - p.anchor)).sum|
          ≤ ((S.rows i).peels.map fun p ↦ |p.vec ⬝ᵥ (S.point - p.anchor)|).sum :=
            abs_list_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (K + 1), 2 * classThreshold R k := by
            refine list_sum_le_sum_range_of_pairwise_lt PeelRecord.classIdx
              (fun p ↦ |p.vec ⬝ᵥ (S.point - p.anchor)|) (fun k ↦ 2 * classThreshold R k) K
              (fun k _ ↦ mul_nonneg (by norm_num) (classThreshold_pos hR k).le)
              (hinv i).peels_sorted (fun p hp ↦ ((hinv i).peels_valid p hp).1) (fun p hp ↦ ?_)
            obtain ⟨_, hp_cube, _, hp_l1⟩ := (hinv i).peels_valid p hp
            exact (abs_dotProduct_sub_le_two_mul_sum_abs hp_cube hx p.vec).trans
              (mul_le_mul_of_nonneg_left hp_l1 (by norm_num))
        _ = 2 * Bsum := (Finset.mul_sum _ _ _).symm
    set f_life : ℕ → ℝ := fun k ↦ (3 / 2 : ℝ) * classThreshold R k + 2 * γ * √(classSize k)
    have hf_life_nonneg : ∀ k ∈ Finset.range (K + 1), 0 ≤ f_life k := fun k _ ↦ by
      dsimp only [f_life]
      have hB := (classThreshold_pos hR k).le
      have hrad : 0 ≤ 2 * γ * √(classSize k) :=
        mul_nonneg (mul_nonneg (by norm_num) hγ) (Real.sqrt_nonneg _)
      linarith
    have hf_life_sum : ∑ k ∈ Finset.range (K + 1), f_life k ≤ (3 / 2 : ℝ) * Bsum + 21 * γ := by
      have hexp : ∑ k ∈ Finset.range (K + 1), f_life k =
          (3 / 2 : ℝ) * Bsum + γ * (2 * ∑ k ∈ Finset.range (K + 1), √(classSize k)) := by
        dsimp only [f_life, Bsum]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [hexp, hsqrt_sum]
    obtain ⟨hlarge_zero, hnonlarge_id⟩ := affine_row_identity (hinv i)
    have hmode := (hinv i).mode_inv
    cases hm : (S.rows i).mode with
    | large => rw [hlarge_zero hm, abs_zero]; exact hC_nonneg
    | active k_act c_act u_act =>
      have hne : (S.rows i).mode ≠ .large := by rw [hm]; intro h; cases h
      rw [hnonlarge_id hne S.point hx_sec, hm, RowMode.residualTerm_active]
      rw [hm, RowModeInv_active] at hmode
      obtain ⟨hk_act, hu_act, _, _, hcsq_act, _, _, hcomp_lt, _, hsl_act, _, _⟩ := hmode
      have hact_life : |c_act ⬝ᵥ (S.point - u_act)| ≤ f_life k_act := by
        refine abs_dotProduct_sub_le_of_regDiscrepancy_le hR hu_act hx hcsq_act fun ε ↦ ?_
        rcases (hsl_act ε).2.2 with ⟨_, hlt, _⟩ | ⟨_, _, hle⟩
        · have hrad : 0 ≤ 2 * γ * √(classSize k_act) :=
            mul_nonneg (mul_nonneg (by norm_num) hγ) (Real.sqrt_nonneg _)
          linarith
        · exact hle
      set comp' : List (CompletedRecord J) :=
        (S.rows i).completed ++ [⟨k_act, c_act, u_act, S.point⟩]
      have hcomp'_sort : (comp'.map CompletedRecord.classIdx).Pairwise (· < ·) := by
        dsimp only [comp']; rw [List.map_append, List.map_singleton, List.pairwise_append]
        refine ⟨(hinv i).completed_sorted, List.pairwise_singleton _ _, fun a ha d hd ↦ ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        rcases List.mem_singleton.mp hd with rfl; exact hcomp_lt q hq
      have hcomp'_sum : (comp'.map fun q ↦ |q.vec ⬝ᵥ (q.retire - q.birth)|).sum ≤
          ∑ k ∈ Finset.range (K + 1), f_life k := by
        refine list_sum_le_sum_range_of_pairwise_lt CompletedRecord.classIdx
          (fun q ↦ |q.vec ⬝ᵥ (q.retire - q.birth)|) f_life K hf_life_nonneg hcomp'_sort ?_ ?_
        · intro q hq
          rcases List.mem_append.mp hq with hold | hnew
          · exact ((hinv i).completed_valid q hold).1
          · rcases List.mem_singleton.mp hnew with rfl; exact hk_act
        · intro q hq
          rcases List.mem_append.mp hq with hold | hnew
          · exact ((hinv i).completed_valid q hold).2.2.2.2
          · rcases List.mem_singleton.mp hnew with rfl; exact hact_life
      have hcomp'_expand : (comp'.map fun q ↦ |q.vec ⬝ᵥ (q.retire - q.birth)|).sum =
          ((S.rows i).completed.map fun q ↦ |q.vec ⬝ᵥ (q.retire - q.birth)|).sum +
            |c_act ⬝ᵥ (S.point - u_act)| := by
        dsimp only [comp']
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have htri1 := abs_add_le
        (((S.rows i).peels.map fun p ↦ p.vec ⬝ᵥ (S.point - p.anchor)).sum +
          ((S.rows i).completed.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum)
        (c_act ⬝ᵥ (S.point - u_act))
      have htri2 := abs_add_le
        (((S.rows i).peels.map fun p ↦ p.vec ⬝ᵥ (S.point - p.anchor)).sum)
        (((S.rows i).completed.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum)
      have hcomp_abs := abs_list_sum_le
        (fun q : CompletedRecord J ↦ q.vec ⬝ᵥ (q.retire - q.birth)) (S.rows i).completed
      dsimp only [C]
      linarith [htri1, htri2, hpeel_sum, hcomp_abs, hcomp'_expand, hcomp'_sum, hf_life_sum]
    | terminal r_term u_term =>
      have hne : (S.rows i).mode ≠ .large := by rw [hm]; intro h; cases h
      rw [hnonlarge_id hne S.point hx_sec, hm, RowMode.residualTerm_terminal]
      rw [hm, RowModeInv_terminal] at hmode
      obtain ⟨hu_term, _, hr_sq, _, _, _⟩ := hmode
      have hcomp_sum : |((S.rows i).completed.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum| ≤
          ∑ k ∈ Finset.range (K + 1), f_life k :=
        (abs_list_sum_le _ _).trans
          (list_sum_le_sum_range_of_pairwise_lt CompletedRecord.classIdx
            (fun q ↦ |q.vec ⬝ᵥ (q.retire - q.birth)|) f_life K hf_life_nonneg
            (hinv i).completed_sorted (fun q hq ↦ ((hinv i).completed_valid q hq).1)
            (fun q hq ↦ ((hinv i).completed_valid q hq).2.2.2.2))
      have hterm_abs : |r_term ⬝ᵥ (S.point - u_term)| ≤ 2 := by
        have hl1 := sum_abs_le_one_of_sum_sq_le hr_sq hcutoff
        exact (abs_dotProduct_sub_le_two_mul_sum_abs hu_term hx r_term).trans (by linarith [hl1])
      have htri1 := abs_add_le
        (((S.rows i).peels.map fun p ↦ p.vec ⬝ᵥ (S.point - p.anchor)).sum +
          ((S.rows i).completed.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum)
        (r_term ⬝ᵥ (S.point - u_term))
      have htri2 := abs_add_le
        (((S.rows i).peels.map fun p ↦ p.vec ⬝ᵥ (S.point - p.anchor)).sum)
        (((S.rows i).completed.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum)
      dsimp only [C]
      linarith [htri1, htri2, hpeel_sum, hcomp_sum, hf_life_sum, hterm_abs]
  refine ⟨hrow_bound, (pi_norm_le_iff_of_nonneg hC_nonneg).mpr fun i ↦ ?_⟩
  rw [Real.norm_eq_abs]; exact hrow_bound i

end Papers.arxiv_2609_08885
