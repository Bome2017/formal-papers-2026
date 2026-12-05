module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bardia Zadeh, George A. Constantinides,
   "Direction-Preserving Number Representations", arXiv:2605.07662 (v1),
   https://arxiv.org/abs/2605.07662v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2605_07662.DimTwoClassification

import Mathlib.Algebra.Order.Rearrangement

/-!
# Direction-Preserving Number Representations: Harmonic Witness Lower Bound

Formalization of the harmonic witness lower bound on the product code covering objective `F_n(A)`
(Section V and Appendix B of `arXiv:2605.07662v1`).

Starting from the Hardy–Littlewood–Pólya rearrangement inequality for nonincreasing tuples and the
telescoping upper bound `∑_{i=1}^m 1 / √i ≤ 2√m` on partial sums of the harmonic witness `u^(n)`,
every nonnegative nonincreasing step vector `z ∈ [0, ∞)^n` taking at most `r` distinct positive
values satisfies `⟪u^(n), z⟫ ≤ 2√(r / H_n) ‖z‖`. Choosing the sign-matched harmonic witness
`±u^(n)` yields the sign-count lower bound
`arccos (min 1 (2√(m(A) / H_n))) ≤ F_n(A)` (and `π / 2 ≤ F_n(A)` for single-sign alphabets), as well
as the uniform `q`-element bound `arccos (min 1 (2√(⌊q / 2⌋ / H_n))) ≤ F_n(A)` and `≤ w_{n,q}`.

## Main declarations

* `Papers.arxiv_2605_07662.sortDescVec` (`sortDescVec_def`, `sortDescVec_apply`,
  `sortDescVec_antitone`, `norm_sortDescVec`): nonincreasing rearrangement `x^↓` of a real tuple.
* `Papers.arxiv_2605_07662.rearrangement_antitone_le`: Hardy–Littlewood–Pólya rearrangement
  inequality `∑ i, y i * x i ≤ ∑ i, y i * sortDescVec x i` for `Antitone y`.
* `Papers.arxiv_2605_07662.sum_inv_sqrt_le` and
  `Papers.arxiv_2605_07662.harmonicWitness_partial_sum_le`: partial-sum bounds
  `∑_{i=1}^m 1 / √i ≤ 2√m` and `∑_{i=1}^m u^(n)_i ≤ 2√(m / H_n)`.
* `Papers.arxiv_2605_07662.harmonicWitness_step_vector_le`: step-vector inner-product bound
  `⟪u^(n), z⟫ ≤ 2√(r / H_n) ‖z‖`.
* `Papers.arxiv_2605_07662.sign_count_bound`,
  `Papers.arxiv_2605_07662.single_sign_prodCovObj_ge_pi_div_two`,
  `Papers.arxiv_2605_07662.q_uniform_harmonic_bound`, and
  `Papers.arxiv_2605_07662.q_uniform_harmonic_bestProdCovObj`: sign-count and uniform
  `q`-element lower bounds on `prodCovObj n A` and `bestProdCovObj n q`.

## Source correspondence

* `arXiv:2605.07662v1`:
  - Appendix B: `sortDescVec`, `rearrangement_antitone_le`.
  - Appendix B: `sum_inv_sqrt_le`, `harmonicWitness_partial_sum_le`.
  - Appendix B: `harmonicWitness_step_vector_le`.
  - Section V: `sign_count_bound`,
    `single_sign_prodCovObj_ge_pi_div_two`.
  - Section V: `q_uniform_harmonic_bound`,
    `q_uniform_harmonic_bestProdCovObj`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2605_07662

/-! ### 1. Nonincreasing Rearrangement and Hardy–Littlewood–Pólya Inequality -/

section Rearrangement

/-- The nonincreasing rearrangement `x^↓` of a finite tuple `x : Fin n → ℝ`. -/
noncomputable def sortDescVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sortDesc x

/-- Definitional unfolding of `sortDescVec`. -/
theorem sortDescVec_def {n : ℕ} (x : Fin n → ℝ) :
    sortDescVec x = x ∘ Tuple.sortDesc x :=
  rfl

/-- Coordinate evaluation of `sortDescVec`. -/
@[simp, grind =]
theorem sortDescVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    sortDescVec x i = x (Tuple.sortDesc x i) :=
  rfl

/-- The rearranged tuple `sortDescVec x` is nonincreasing (`Antitone`). -/
theorem sortDescVec_antitone {n : ℕ} (x : Fin n → ℝ) :
    Antitone (sortDescVec x) :=
  Tuple.antitone_sortDesc x

/-- Rearranging coordinates preserves the Euclidean norm of `WithLp.toLp 2 x`. -/
theorem norm_sortDescVec {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (sortDescVec x)‖ = ‖WithLp.toLp 2 x‖ := by
  have hsq : ‖WithLp.toLp 2 (sortDescVec x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa [sortDescVec_apply, Real.norm_eq_abs, sq_abs] using
      Equiv.sum_comp (Tuple.sortDesc x) (fun i : Fin n ↦ (x i) ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Rearrangement inequality** (Hardy–Littlewood–Pólya): if `y : Fin n → ℝ` is nonincreasing
(`Antitone y`), then for every `x : Fin n → ℝ`,
`∑ i : Fin n, y i * x i ≤ ∑ i : Fin n, y i * sortDescVec x i`. -/
theorem rearrangement_antitone_le {n : ℕ} {y : Fin n → ℝ} (hy : Antitone y)
    (x : Fin n → ℝ) :
    ∑ i : Fin n, y i * x i ≤ ∑ i : Fin n, y i * sortDescVec x i := by
  have hmono : Monovary y (sortDescVec x) := by
    intro i j hij
    have hji : j ≤ i := by
      by_contra! hij'
      exact absurd ((sortDescVec_antitone x) hij'.le) (not_le_of_gt hij)
    exact hy hji
  have h := Monovary.sum_mul_comp_perm_le_sum_mul hmono (σ := (Tuple.sortDesc x)⁻¹)
  simpa [sortDescVec_apply] using h

end Rearrangement

/-! ### 2. Partial Sums of the Harmonic Witness -/

section PartialSums

/-- Elementary single-step bound `1 / √(m + 1) ≤ 2 * (√(m + 1) - √m)` for `m : ℕ`. -/
private lemma inv_sqrt_succ_le_two_mul_sub (m : ℕ) :
    1 / Real.sqrt ((m : ℝ) + 1) ≤ 2 * (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm1_pos
  rw [div_le_iff₀ hsqrt_pos]
  have hsq_eq : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
    Real.mul_self_sqrt hm1_pos.le
  have hprod_le : 2 * (Real.sqrt m * Real.sqrt ((m : ℝ) + 1)) ≤ 2 * (m : ℝ) + 1 := by
    have hprod_eq : Real.sqrt m * Real.sqrt ((m : ℝ) + 1) =
        Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) :=
      (Real.sqrt_mul (Nat.cast_nonneg m) ((m : ℝ) + 1)).symm
    have htwo_eq : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    conv_lhs => rw [hprod_eq, htwo_eq, ← Real.sqrt_mul (by norm_num)]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  nlinarith

/-- For every integer `m ≥ 0`, `∑_{i=1}^m 1 / √i ≤ 2√m`. -/
theorem sum_inv_sqrt_le (m : ℕ) :
    ∑ i ∈ Finset.range m, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [inv_sqrt_succ_le_two_mul_sub m]

/-- Partial sums of the harmonic witness `u^(n)`: for `1 ≤ m ≤ n`,
`∑_{i=1}^m u^(n)_i ≤ 2√(m / H_n)`. -/
theorem harmonicWitness_partial_sum_le {n m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    ∑ i : Fin m, (harmonicWitness n hn : EuclideanSpace ℝ (Fin n))
        ⟨(i : ℕ), lt_of_lt_of_le i.isLt hmn⟩ ≤
      2 * Real.sqrt ((m : ℝ) / harmonicNum n) := by
  have hH : 0 < harmonicNum n := harmonicNum_pos hn
  have hterm : ∀ i : Fin m,
      (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) ⟨(i : ℕ), lt_of_lt_of_le i.isLt hmn⟩ =
        (1 / Real.sqrt ((i : ℝ) + 1)) / Real.sqrt (harmonicNum n) := by
    intro i
    rw [harmonicWitness_apply, Real.sqrt_mul (by positivity)]
    ring
  have hsum_eq :
      (∑ i : Fin m, (harmonicWitness n hn : EuclideanSpace ℝ (Fin n))
        ⟨(i : ℕ), lt_of_lt_of_le i.isLt hmn⟩) =
      (∑ i ∈ Finset.range m, 1 / Real.sqrt ((i : ℝ) + 1)) / Real.sqrt (harmonicNum n) := by
    simp_rw [hterm, ← Finset.sum_div, Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ 1 / Real.sqrt ((k : ℝ) + 1)) m]
  rw [hsum_eq]
  calc
    (∑ i ∈ Finset.range m, 1 / Real.sqrt ((i : ℝ) + 1)) / Real.sqrt (harmonicNum n)
      ≤ (2 * Real.sqrt m) / Real.sqrt (harmonicNum n) :=
        div_le_div_of_nonneg_right (sum_inv_sqrt_le m) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt ((m : ℝ) / harmonicNum n) := by
        rw [Real.sqrt_div (Nat.cast_nonneg m), mul_div_assoc]

end PartialSums

/-! ### 3. Step-Vector Inner Product Estimate -/

section StepVector

private lemma orderEmbOfFin_val_ge {n m : ℕ} (e : Fin m ↪o Fin n) (t : Fin m) :
    (t : ℕ) ≤ (e t : ℕ) := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hlt : e ⟨k, hk'⟩ < e ⟨k + 1, hk⟩ := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hle : k ≤ (e ⟨k, hk'⟩ : ℕ) := ih hk'
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hle hlt)

private lemma sum_harmonicWitness_subset_le {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin n)) :
    ∑ i ∈ I, (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i ≤
      2 * Real.sqrt ((I.card : ℝ) / harmonicNum n) := by
  let m := I.card
  let e : Fin m ↪o Fin n := I.orderEmbOfFin rfl
  have hm_le : m ≤ n := by
    simpa [m] using Finset.card_le_univ I
  have hsum_emb :
      ∑ i ∈ I, (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i =
        ∑ t : Fin m, (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) (e t) := by
    have hmap : I = (Finset.univ : Finset (Fin m)).map e.toEmbedding := by
      ext i
      rw [Finset.mem_map]
      constructor
      · intro hi
        obtain ⟨t, ht⟩ := (Finset.mem_coe.symm.trans
          (Finset.range_orderEmbOfFin I rfl ▸ Set.mem_range)).mp hi
        exact ⟨t, Finset.mem_univ t, ht⟩
      · rintro ⟨t, _, rfl⟩
        exact Finset.orderEmbOfFin_mem I rfl t
    conv_lhs => rw [hmap, Finset.sum_map]
    rfl
  rw [hsum_emb]
  have hle_init :
      ∑ t : Fin m, (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) (e t) ≤
        ∑ t : Fin m, (harmonicWitness n hn : EuclideanSpace ℝ (Fin n))
          ⟨(t : ℕ), lt_of_lt_of_le t.isLt hm_le⟩ := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    exact harmonicWitness_antitone n hn (Fin.mk_le_mk.mpr (orderEmbOfFin_val_ge e t))
  exact hle_init.trans (harmonicWitness_partial_sum_le hn hm_le)

/-- **Step-vector estimate**: for `n ≥ 1` and a nonnegative vector `z : EuclideanSpace ℝ (Fin n)`
taking at most `r` distinct positive values, `⟪u^(n), z⟫ ≤ 2√(r / H_n) ‖z‖`. -/
theorem harmonicWitness_step_vector_le {n : ℕ} (hn : 1 ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) (hz0 : ∀ i : Fin n, 0 ≤ z i)
    {r : ℕ} (hr : ((Finset.univ.image z).filter (0 < ·)).card ≤ r) :
    ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), z⟫_ℝ ≤
      2 * Real.sqrt ((r : ℝ) / harmonicNum n) * ‖z‖ := by
  let S : Finset ℝ := (Finset.univ.image z).filter (0 < ·)
  let s : ℕ := S.card
  have hH : 0 < harmonicNum n := harmonicNum_pos hn
  have hrhs_nn : 0 ≤ 2 * Real.sqrt ((r : ℝ) / harmonicNum n) * ‖z‖ := by positivity
  by_cases hs0 : s = 0
  · have hz_zero : ∀ i : Fin n, z i = 0 := by
      intro i
      by_contra hne
      have hpos : 0 < z i := lt_of_le_of_ne (hz0 i) (Ne.symm hne)
      have hmem : z i ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem z (Finset.mem_univ i), hpos⟩
      have hcard_pos : 0 < s := Finset.card_pos.mpr ⟨z i, hmem⟩
      omega
    have hinner0 : ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), z⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [hz_zero]
    rw [hinner0]
    exact hrhs_nn
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    let emb : Fin s ↪o ℝ := S.orderEmbOfFin rfl
    let c : Fin s → ℝ := fun j ↦ emb j
    have hc_pos : ∀ j : Fin s, 0 < c j := fun j ↦
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl j)).2
    have hc_inj : Function.Injective c := emb.injective
    let I : Fin s → Finset (Fin n) := fun j ↦ Finset.univ.filter (fun i ↦ z i = c j)
    let m : Fin s → ℕ := fun j ↦ (I j).card
    let d : Fin s → ℝ := fun j ↦
      ∑ i ∈ I j, (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i
    have hm_pos : ∀ j : Fin s, 0 < m j := by
      intro j
      have hmemS : c j ∈ S := Finset.orderEmbOfFin_mem S rfl j
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hmemS).1
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) I := by
      intro j _ k _ hjk
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hij hik
      rw [Finset.mem_filter] at hij hik
      exact hjk (hc_inj (hij.2.symm.trans hik.2))
    have hpart : ∀ i : Fin n, z i = 0 ∨ ∃ j : Fin s, i ∈ I j := by
      intro i
      by_cases hzi : z i = 0
      · exact Or.inl hzi
      · have hpos : 0 < z i := lt_of_le_of_ne (hz0 i) (Ne.symm hzi)
        have hmemS : z i ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem z (Finset.mem_univ i), hpos⟩
        obtain ⟨j, hj⟩ := (Finset.mem_coe.symm.trans
          (Finset.range_orderEmbOfFin S rfl ▸ Set.mem_range)).mp hmemS
        exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj.symm⟩⟩
    have hinner_eq :
        ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), z⟫_ℝ =
          ∑ j : Fin s, c j * d j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial]
      let posIdx : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < z i)
      have hposIdx_eq : posIdx = (Finset.univ : Finset (Fin s)).biUnion I := by
        ext i
        rw [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨_, hpos⟩
          rcases hpart i with h0 | ⟨j, hj⟩
          · linarith
          · exact ⟨j, Finset.mem_univ j, hj⟩
        · rintro ⟨j, _, hj⟩
          rw [Finset.mem_filter] at hj
          exact ⟨Finset.mem_univ i, hj.2 ▸ hc_pos j⟩
      have hsum_posIdx :
          (∑ i : Fin n, z i * (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i) =
            ∑ i ∈ posIdx, z i * (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun i ↦ 0 < z i)]
        have hzero_sum :
            ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < z i),
              z i * (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_filter] at hi
          have hzi : z i = 0 := le_antisymm (not_lt.mp hi.2) (hz0 i)
          simp [hzi]
        rw [hzero_sum, add_zero]
      rw [hsum_posIdx, hposIdx_eq, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm :
          ∑ i ∈ I j, z i * (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i =
            ∑ i ∈ I j, c j * (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hterm, ← Finset.mul_sum]
    have hnorm_eq : ‖z‖ ^ 2 = ∑ j : Fin s, (c j) ^ 2 * (m j : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      let posIdx : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < z i)
      have hposIdx_eq : posIdx = (Finset.univ : Finset (Fin s)).biUnion I := by
        ext i
        rw [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨_, hpos⟩
          rcases hpart i with h0 | ⟨j, hj⟩
          · linarith
          · exact ⟨j, Finset.mem_univ j, hj⟩
        · rintro ⟨j, _, hj⟩
          rw [Finset.mem_filter] at hj
          exact ⟨Finset.mem_univ i, hj.2 ▸ hc_pos j⟩
      have hsum_posIdx :
          (∑ i : Fin n, ‖z i‖ ^ 2) = ∑ i ∈ posIdx, ‖z i‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun i ↦ 0 < z i)]
        have hzero_sum :
            ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < z i), ‖z i‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_filter] at hi
          have hzi : z i = 0 := le_antisymm (not_lt.mp hi.2) (hz0 i)
          simp [hzi]
        rw [hzero_sum, add_zero]
      rw [hsum_posIdx, hposIdx_eq, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : ∑ i ∈ I j, ‖z i‖ ^ 2 = ∑ _i ∈ I j, (c j) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2, Real.norm_of_nonneg (hc_pos j).le]
      rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hd_nonneg : ∀ j : Fin s, 0 ≤ d j := fun j ↦
      Finset.sum_nonneg fun i _ ↦ (harmonicWitness_pos n hn i).le
    have hd_sq_div : ∀ j : Fin s, d j ^ 2 / (m j : ℝ) ≤ 4 / harmonicNum n := by
      intro j
      have hm_gt : (0 : ℝ) < (m j : ℝ) := Nat.cast_pos.mpr (hm_pos j)
      have hd_le : d j ≤ 2 * Real.sqrt ((m j : ℝ) / harmonicNum n) :=
        sum_harmonicWitness_subset_le hn (I j)
      have hsq_le : d j ^ 2 ≤ (2 * Real.sqrt ((m j : ℝ) / harmonicNum n)) ^ 2 :=
        sq_le_sq' (by linarith [hd_nonneg j]) hd_le
      have hrhs_eq : (2 * Real.sqrt ((m j : ℝ) / harmonicNum n)) ^ 2 =
          (4 / harmonicNum n) * (m j : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rw [hrhs_eq] at hsq_le
      exact (div_le_iff₀ hm_gt).mpr hsq_le
    have hcs :
        (∑ j : Fin s, c j * d j) ^ 2 ≤
          (∑ j : Fin s, (c j) ^ 2 * (m j : ℝ)) * (∑ j : Fin s, d j ^ 2 / (m j : ℝ)) := by
      let f : Fin s → ℝ := fun j ↦ c j * Real.sqrt (m j)
      let g : Fin s → ℝ := fun j ↦ d j / Real.sqrt (m j)
      have hfg : ∑ j : Fin s, c j * d j = ∑ j : Fin s, f j * g j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsq_ne : Real.sqrt (m j) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hm_pos j))).ne'
        dsimp only [f, g]
        field_simp [hsq_ne]
      have hf2 : ∑ j : Fin s, f j ^ 2 = ∑ j : Fin s, (c j) ^ 2 * (m j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f]
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hg2 : ∑ j : Fin s, g j ^ 2 = ∑ j : Fin s, d j ^ 2 / (m j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [g]
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hfg, ← hf2, ← hg2]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hsum_div :
        ∑ j : Fin s, d j ^ 2 / (m j : ℝ) ≤ 4 * (r : ℝ) / harmonicNum n := by
      calc
        ∑ j : Fin s, d j ^ 2 / (m j : ℝ)
          ≤ ∑ _j : Fin s, (4 / harmonicNum n) := Finset.sum_le_sum fun j _ ↦ hd_sq_div j
        _ = (s : ℝ) * (4 / harmonicNum n) := by simp
        _ ≤ (r : ℝ) * (4 / harmonicNum n) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)
        _ = 4 * (r : ℝ) / harmonicNum n := by ring
    have hsq_final :
        ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), z⟫_ℝ ^ 2 ≤
          (2 * Real.sqrt ((r : ℝ) / harmonicNum n) * ‖z‖) ^ 2 := by
      rw [hinner_eq]
      calc
        (∑ j : Fin s, c j * d j) ^ 2
          ≤ (∑ j : Fin s, (c j) ^ 2 * (m j : ℝ)) * (∑ j : Fin s, d j ^ 2 / (m j : ℝ)) := hcs
        _ = ‖z‖ ^ 2 * (∑ j : Fin s, d j ^ 2 / (m j : ℝ)) := by rw [← hnorm_eq]
        _ ≤ ‖z‖ ^ 2 * (4 * (r : ℝ) / harmonicNum n) :=
            mul_le_mul_of_nonneg_left hsum_div (sq_nonneg _)
        _ = (2 * Real.sqrt ((r : ℝ) / harmonicNum n) * ‖z‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            ring
    exact le_of_sq_le_sq hsq_final hrhs_nn

end StepVector

/-! ### 4. Sign-Count and Uniform `q`-Element Lower Bounds -/

section HarmonicLowerBounds

/-- **Sign-count lower bound**: for every finite scalar alphabet `A : Finset ℝ` and every
dimension `n ≥ 2`,
`Real.arccos (min 1 (2 * √(minSignCount A / harmonicNum n))) ≤ prodCovObj n A`. -/
theorem sign_count_bound (A : Finset ℝ) {n : ℕ} (hn : 2 ≤ n) :
    Real.arccos (min 1 (2 * Real.sqrt ((minSignCount A : ℝ) / harmonicNum n))) ≤
      prodCovObj n A := by
  have hn1 : 1 ≤ n := by omega
  have hH : 0 < harmonicNum n := harmonicNum_pos hn1
  let τ : ℝ := if posSignCount A ≤ negSignCount A then 1 else -1
  have hτ_ne : τ ≠ 0 := by
    dsimp only [τ]
    split_ifs <;> norm_num
  have hτ_abs : |τ| = 1 := by
    dsimp only [τ]
    split_ifs <;> norm_num
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨τ • (harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, hτ_abs, one_mul,
        norm_eq_of_mem_sphere (harmonicWitness n hn1)])⟩
  have hv_le : InnerProductGeometry.sphericalAngleDist (prodDirSet n A) v ≤ prodCovObj n A := by
    rw [prodCovObj_def]
    exact InnerProductGeometry.sphericalAngleDist_le_sphericalCovRad (prodDirSet n A) v
  refine le_trans ?_ hv_le
  by_cases hne : (prodDirCode n A).Nonempty
  · rw [prodDirSet_def,
      InnerProductGeometry.sphericalAngleDist_eq_finset_inf' (prodDirCode n A) hne v]
    refine Finset.le_inf' hne _ fun c hc ↦ ?_
    rw [mem_prodDirCode] at hc
    obtain ⟨x, hxA, hx0, hxc⟩ := hc
    let y : Fin n → ℝ := fun i ↦ max (τ * x i) 0
    have hy0 : ∀ i : Fin n, 0 ≤ y i := fun i ↦ le_max_right _ _
    have hy_le_abs : ∀ i : Fin n, y i ≤ |x i| := by
      intro i
      dsimp only [y]
      refine max_le ?_ (abs_nonneg _)
      rw [← one_mul |x i|, ← hτ_abs, ← abs_mul]
      exact le_abs_self _
    let yVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
    have hyVec_norm : ‖yVec‖ ≤ ‖x‖ := by
      have hsq : ‖yVec‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_of_nonneg (hy0 i), Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [hy0 i, abs_nonneg (x i)]) (hy_le_abs i)
      exact le_of_sq_le_sq hsq (norm_nonneg x)
    let zVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sortDescVec y)
    have hz0 : ∀ i : Fin n, 0 ≤ zVec i := fun i ↦ hy0 (Tuple.sortDesc y i)
    have hzVec_norm : ‖zVec‖ ≤ ‖x‖ := by
      have heq : ‖zVec‖ = ‖yVec‖ := norm_sortDescVec y
      linarith
    have hcard_le : ((Finset.univ.image (zVec : Fin n → ℝ)).filter (0 < ·)).card ≤
        minSignCount A := by
      let rawPosA : Finset ℝ := A.filter (fun b ↦ 0 < τ * b)
      let posA : Finset ℝ := rawPosA.image (τ * ·)
      have hposA_card : posA.card = minSignCount A := by
        rw [Finset.card_image_of_injective rawPosA (mul_right_injective₀ hτ_ne)]
        dsimp only [rawPosA, τ]
        split_ifs with hle
        · simp only [one_mul]
          rw [minSignCount_def, min_eq_left hle, posSignCount_def]
        · have hlt : negSignCount A < posSignCount A := not_le.mp hle
          rw [minSignCount_def, min_eq_right hlt.le, negSignCount_def]
          congr 1
          ext a
          simp only [Finset.mem_filter, neg_mul, one_mul, neg_pos]
      rw [← hposA_card]
      refine Finset.card_le_card fun a ha ↦ ?_
      rw [Finset.mem_filter, Finset.mem_image] at ha
      obtain ⟨⟨i, _, hzi⟩, ha_pos⟩ := ha
      rw [← hzi] at ha_pos ⊢
      have hz_eq : (zVec : Fin n → ℝ) i = y (Tuple.sortDesc y i) := rfl
      rw [hz_eq] at ha_pos ⊢
      set j := Tuple.sortDesc y i
      have hj_eq : y j = τ * x j := by
        dsimp only [y] at ha_pos ⊢
        exact max_eq_left
          ((lt_max_iff.mp ha_pos).elim le_of_lt (fun h ↦ False.elim (lt_irrefl 0 h)))
      rw [hj_eq] at ha_pos ⊢
      exact Finset.mem_image.mpr ⟨x j, Finset.mem_filter.mpr ⟨hxA j, ha_pos⟩, rfl⟩
    have hstep := harmonicWitness_step_vector_le hn1 zVec hz0 hcard_le
    have hrearr :
        ⟪(harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)), yVec⟫_ℝ ≤
          ⟪(harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)), zVec⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      simp only [star_trivial]
      have h1 : ∑ i : Fin n, (yVec : Fin n → ℝ) i *
          (harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)) i =
          ∑ i : Fin n, (harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)) i * y i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have h2 : ∑ i : Fin n, (zVec : Fin n → ℝ) i *
          (harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)) i =
          ∑ i : Fin n, (harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)) i * sortDescVec y i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [h1, h2]
      exact rearrangement_antitone_le (harmonicWitness_antitone n hn1) y
    have hinner_vy :
        ⟪(v : EuclideanSpace ℝ (Fin n)), x⟫_ℝ ≤
          ⟪(harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)), yVec⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      simp only [star_trivial]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hvi : (v : EuclideanSpace ℝ (Fin n)) i =
          τ * (harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)) i := rfl
      have hyi : (yVec : Fin n → ℝ) i = y i := rfl
      rw [hvi, hyi]
      have hle : τ * x i ≤ y i := le_max_left _ _
      have hu_nn : 0 ≤ (harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)) i :=
        (harmonicWitness_pos n hn1 i).le
      calc
        x i * (τ * (harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)) i)
          = (harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)) i * (τ * x i) := by ring
        _ ≤ (harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)) i * y i :=
            mul_le_mul_of_nonneg_left hle hu_nn
        _ = y i * (harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)) i := mul_comm _ _
    have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hbound_x :
        ⟪(v : EuclideanSpace ℝ (Fin n)), x⟫_ℝ ≤
          2 * Real.sqrt ((minSignCount A : ℝ) / harmonicNum n) * ‖x‖ := by
      calc
        ⟪(v : EuclideanSpace ℝ (Fin n)), x⟫_ℝ
          ≤ ⟪(harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)), yVec⟫_ℝ := hinner_vy
        _ ≤ ⟪(harmonicWitness n hn1 : EuclideanSpace ℝ (Fin n)), zVec⟫_ℝ := hrearr
        _ ≤ 2 * Real.sqrt ((minSignCount A : ℝ) / harmonicNum n) * ‖zVec‖ := hstep
        _ ≤ 2 * Real.sqrt ((minSignCount A : ℝ) / harmonicNum n) * ‖x‖ :=
            mul_le_mul_of_nonneg_left hzVec_norm (by positivity)
    have hinner_vc :
        ⟪(v : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤
          min 1 (2 * Real.sqrt ((minSignCount A : ℝ) / harmonicNum n)) := by
      refine le_min ?_ ?_
      · have hle := abs_real_inner_le_norm (v : EuclideanSpace ℝ (Fin n))
          (c : EuclideanSpace ℝ (Fin n))
        rw [norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere c, mul_one] at hle
        exact le_trans (le_abs_self _) hle
      · rw [← hxc, real_inner_smul_right, ← div_eq_inv_mul]
        exact (div_le_iff₀ hx_norm_pos).mpr hbound_x
    have hang_eq :
        Real.arccos ⟪(v : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          InnerProductGeometry.angle
            (v : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) := by
      rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere c),
        Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
          (InnerProductGeometry.angle_le_pi _ _)]
    rw [← hang_eq]
    exact Real.arccos_le_arccos hinner_vc
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [prodDirSet_def, hne, Finset.coe_empty, InnerProductGeometry.sphericalAngleDist_empty]
    exact Real.arccos_le_pi _

/-- If `minSignCount A = 0` (in particular, if all nonzero elements of `A` have the same sign),
then `π / 2 ≤ prodCovObj n A` for every `n ≥ 2`. -/
theorem single_sign_prodCovObj_ge_pi_div_two {A : Finset ℝ} (hA : minSignCount A = 0)
    {n : ℕ} (hn : 2 ≤ n) :
    Real.pi / 2 ≤ prodCovObj n A := by
  have h := sign_count_bound A hn
  simpa [hA] using h

/-- **Uniform `q`-element harmonic lower bound**: for every `q`-element scalar alphabet `A` and
every `n ≥ 2`,
`Real.arccos (min 1 (2 * √((q / 2 : ℕ) / harmonicNum n))) ≤ prodCovObj n A`. -/
theorem q_uniform_harmonic_bound {q : ℕ} {A : Finset ℝ}
    (hA : IsScalarAlphabet q A) {n : ℕ} (hn : 2 ≤ n) :
    Real.arccos (min 1 (2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n))) ≤
      prodCovObj n A := by
  have hmin : minSignCount A ≤ q / 2 := by
    rw [← (isScalarAlphabet_iff q A).mp hA]
    exact minSignCount_le_div_two A
  have hsqrt :
      2 * Real.sqrt ((minSignCount A : ℝ) / harmonicNum n) ≤
        2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n) := by
    have hH : 0 ≤ harmonicNum n := (harmonicNum_pos (by omega)).le
    gcongr
  have harccos :
      Real.arccos (min 1 (2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n))) ≤
        Real.arccos (min 1 (2 * Real.sqrt ((minSignCount A : ℝ) / harmonicNum n))) :=
    Real.arccos_le_arccos (min_le_min_left 1 hsqrt)
  exact harccos.trans (sign_count_bound A hn)

/-- **Uniform `q`-element harmonic lower bound for `bestProdCovObj`**: for every `q ≥ 2` and
`n ≥ 2`, `Real.arccos (min 1 (2 * √((q / 2 : ℕ) / harmonicNum n))) ≤ bestProdCovObj n q`. -/
theorem q_uniform_harmonic_bestProdCovObj {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 2 ≤ n) :
    Real.arccos (min 1 (2 * Real.sqrt (((q / 2 : ℕ) : ℝ) / harmonicNum n))) ≤
      bestProdCovObj n q :=
  le_bestProdCovObj (by omega : 1 ≤ q) fun _ hA ↦ q_uniform_harmonic_bound hA hn

end HarmonicLowerBounds

end Papers.arxiv_2605_07662
