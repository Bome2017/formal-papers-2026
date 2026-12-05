module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "North-East Lattice Paths
   with Few Collinear Vertices", arXiv:2607.02832 (v1), https://arxiv.org/abs/2607.02832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2607_02832.DyadicProcess
import Mathlib.MeasureTheory.Measure.Real

/-!
# Fixed-Direction Binomial Moment Estimate

This module formalizes the level-count random variables `N_L(q)`, the combinatorial equal-level
subset identity, the dyadic harmonic gap and active-block product estimates, the coarse-increment
union bound, and the fixed-direction binomial moment estimate from
Samuel Korsky, *North-East Lattice Paths with Few Collinear Vertices* (`arXiv:2607.02832v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_02832.levelCount`: level-count random variable
  `N_L(q) = #{0 ≤ t < T : a * t + b * D_t = q}` for `L(t, D) = a * t + b * D`.
- `Papers.arxiv_2607_02832.summable_choose_levelCount`,
  `Papers.arxiv_2607_02832.tsum_choose_levelCount_eq_sum`: finite-support summability of
  `q ↦ (N_L(q)).choose m` for `1 ≤ m`.
- `Papers.arxiv_2607_02832.sum_choose_levelCount_eq_card_filter`,
  `Papers.arxiv_2607_02832.integral_tsum_choose_levelCount_eq`: equal-level `m`-subset
  combinatorial identity and expectation decomposition.
- `Papers.arxiv_2607_02832.sum_min_one_div_Icc_two_pow_le`,
  `Papers.arxiv_2607_02832.sum_prod_gap_powersetCard_le`: dyadic harmonic gap sum and
  active-block gap product sum bounds.
- `Papers.arxiv_2607_02832.dyadicMomentConst`,
  `Papers.arxiv_2607_02832.expect_tsum_choose_levelCount_le`,
  `Papers.arxiv_2607_02832.exists_const_expect_tsum_choose_levelCount_le`: explicit-constant
  and existential forms of .

## Source correspondence

- `Gerver.tex` (`arXiv:2607.02832v1`),
  (lines 662–795) and .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02832

open MeasureTheory ProbabilityTheory

/-! ### Level-count random variable and finite-support summability -/

/-- Level-count random variable `N_L(q) = #{0 ≤ t < T : a * t + b * D_t = q}` associated to the
integer affine functional `L(t, D) = a * t + b * D` along the half-open global diagonal walk. -/
noncomputable def levelCount (J : ℕ) (a b : ℤ) (ω : DyadicSample J) (q : ℤ) : ℕ :=
  (Finset.univ.filter fun t : Fin (totalPathLen J) ↦
    a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc = q).card

lemma levelCount_def (J : ℕ) (a b : ℤ) (ω : DyadicSample J) (q : ℤ) :
    levelCount J a b ω q =
      (Finset.univ.filter fun t : Fin (totalPathLen J) ↦
        a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc = q).card := by
  rfl

lemma levelCount_eq_zero_of_notMem_image {J : ℕ} {a b : ℤ} {ω : DyadicSample J} {q : ℤ}
    (hq : q ∉ Finset.univ.image fun t : Fin (totalPathLen J) ↦
      a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc) :
    levelCount J a b ω q = 0 := by
  rw [levelCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ ht
  exact hq (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)

private lemma choose_levelCount_eq_zero_of_notMem {J m : ℕ} (hm : 1 ≤ m) {a b : ℤ}
    {ω : DyadicSample J} {q : ℤ}
    (hq : q ∉ Finset.univ.image fun t : Fin (totalPathLen J) ↦
      a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc) :
    ((levelCount J a b ω q).choose m : ℝ) = 0 := by
  rw [levelCount_eq_zero_of_notMem_image hq, Nat.choose_eq_zero_of_lt hm, Nat.cast_zero]

/-- Finite-support summability of `q ↦ (N_L(q)).choose m` over `q : ℤ` when `1 ≤ m`. -/
theorem summable_choose_levelCount {J m : ℕ} (hm : 1 ≤ m) (a b : ℤ) (ω : DyadicSample J) :
    Summable (fun q : ℤ ↦ ((levelCount J a b ω q).choose m : ℝ)) :=
  summable_of_ne_finset_zero (s := Finset.univ.image fun t : Fin (totalPathLen J) ↦
    a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc) fun _ hq ↦
      choose_levelCount_eq_zero_of_notMem hm hq

/-- Evaluation of `∑' q : ℤ, (N_L(q)).choose m` as a finite sum over the achieved level values
when `1 ≤ m`. -/
theorem tsum_choose_levelCount_eq_sum {J m : ℕ} (hm : 1 ≤ m) (a b : ℤ) (ω : DyadicSample J) :
    (∑' q : ℤ, ((levelCount J a b ω q).choose m : ℝ)) =
      ∑ q ∈ Finset.univ.image (fun t : Fin (totalPathLen J) ↦
          a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc),
        ((levelCount J a b ω q).choose m : ℝ) :=
  tsum_eq_sum fun _ hq ↦ choose_levelCount_eq_zero_of_notMem hm hq

/-! ### Combinatorial binomial moment identity and linearity of expectation -/

/-- Combinatorial identity equating `∑_q (N_L(q)).choose m` for `1 ≤ m` to the number of
`m`-element vertex subsets on which `L(t, D_t)` is constant. -/
theorem sum_choose_levelCount_eq_card_filter {J m : ℕ} (hm : 1 ≤ m) (a b : ℤ)
    (ω : DyadicSample J)
    [DecidablePred fun A : Finset (Fin (totalPathLen J)) ↦
      ∃ q : ℤ, ∀ t ∈ A, a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc = q] :
    ∑ q ∈ Finset.univ.image (fun t : Fin (totalPathLen J) ↦
        a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc),
      (levelCount J a b ω q).choose m =
    ((Finset.powersetCard m (Finset.univ : Finset (Fin (totalPathLen J)))).filter
      (fun A ↦ ∃ q : ℤ, ∀ t ∈ A,
        a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc = q)).card := by
  let f : Fin (totalPathLen J) → ℤ := fun t ↦ a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc
  let Im : Finset ℤ := Finset.univ.image f
  let S : ℤ → Finset (Fin (totalPathLen J)) := fun q ↦ Finset.univ.filter (fun t ↦ f t = q)
  have hdisj : (Im : Set ℤ).PairwiseDisjoint (fun q ↦ Finset.powersetCard m (S q)) := by
    intro q₁ _ q₂ _ hne; refine Finset.disjoint_left.mpr fun A hA₁ hA₂ ↦ hne ?_
    rcases Finset.mem_powersetCard.mp hA₁ with ⟨hsub₁, hcard⟩
    rcases Finset.mem_powersetCard.mp hA₂ with ⟨hsub₂, _⟩
    rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨t, ht⟩
    exact (Finset.mem_filter.mp (hsub₁ ht)).2.symm.trans (Finset.mem_filter.mp (hsub₂ ht)).2
  have hbiUnion : Im.biUnion (fun q ↦ Finset.powersetCard m (S q)) =
      (Finset.powersetCard m (Finset.univ : Finset (Fin (totalPathLen J)))).filter
        (fun A ↦ ∃ q : ℤ, ∀ t ∈ A, f t = q) := by
    ext A; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.subset_univ, true_and]
    refine ⟨fun ⟨q, _, hsub, hcard⟩ ↦ ⟨hcard, q, fun t ht ↦ (Finset.mem_filter.mp (hsub ht)).2⟩,
      fun ⟨hcard, q, hq⟩ ↦ ?_⟩
    rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨t₀, ht₀⟩
    exact ⟨q, Finset.mem_image.mpr ⟨t₀, Finset.mem_univ t₀, hq t₀ ht₀⟩,
      fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, hq t ht⟩, hcard⟩
  calc ∑ q ∈ Im, (levelCount J a b ω q).choose m
      = ∑ q ∈ Im, (Finset.powersetCard m (S q)).card := Finset.sum_congr rfl fun q _ ↦ by
        rw [Finset.card_powersetCard, levelCount_def]
    _ = (Im.biUnion (fun q ↦ Finset.powersetCard m (S q))).card := (Finset.card_biUnion hdisj).symm
    _ = _ := congrArg Finset.card hbiUnion

/-- Expectation of `∑' q, (N_L(q)).choose m` decomposed as the sum of equal-level probabilities
over all `m`-subsets of `[0, T)`. -/
theorem integral_tsum_choose_levelCount_eq {J m : ℕ} (hm : 1 ≤ m) (a b : ℤ) :
    ∫ ω, (∑' q : ℤ, ((levelCount J a b ω q).choose m : ℝ)) ∂(dyadicMeasure J) =
      ∑ A ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (totalPathLen J))),
        (dyadicMeasure J).real
          {ω : DyadicSample J | ∃ q : ℤ, ∀ t ∈ A,
            a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc = q} := by
  classical
  let P := Finset.powersetCard m (Finset.univ : Finset (Fin (totalPathLen J)))
  let E : Finset (Fin (totalPathLen J)) → Set (DyadicSample J) := fun A ↦
    {ω | ∃ q : ℤ, ∀ t ∈ A, a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc = q}
  have hpt : ∀ ω : DyadicSample J, (∑' q : ℤ, ((levelCount J a b ω q).choose m : ℝ)) =
      ∑ A ∈ P, if ω ∈ E A then (1 : ℝ) else 0 := fun ω ↦ by
    rw [tsum_choose_levelCount_eq_sum hm a b ω, ← Nat.cast_sum,
      sum_choose_levelCount_eq_card_filter hm a b ω, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by
      simp only [E, Set.mem_ofPred]
      split_ifs <;> simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_dyadicMeasure,
    Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [dyadicMeasure_real_apply J (E A), Finset.card_filter, Nat.cast_sum]
  exact congrArg (· / (Fintype.card (DyadicSample J) : ℝ))
    (Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp)

/-! ### Dyadic harmonic gap sum and active-block product sum -/

private lemma sum_one_div_Icc_two_pow_le (J : ℕ) :
    ∑ g ∈ Finset.Icc (1 : ℕ) (2 ^ J), (1 : ℝ) / (g : ℝ) ≤ (J : ℝ) + 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hunion : Finset.Icc (1 : ℕ) (2 ^ (J + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ J) ∪ Finset.Ioc (2 ^ J : ℕ) (2 ^ (J + 1)) := by
      ext g; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ J)) (Finset.Ioc (2 ^ J : ℕ) (2 ^ (J + 1))) :=
      Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ by
        rw [Finset.mem_Icc] at hg₁; rw [Finset.mem_Ioc] at hg₂; omega
    have htail : ∑ g ∈ Finset.Ioc (2 ^ J : ℕ) (2 ^ (J + 1)), (1 : ℝ) / (g : ℝ) ≤ 1 := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      calc ∑ g ∈ Finset.Ioc (2 ^ J : ℕ) (2 ^ (J + 1)), (1 : ℝ) / (g : ℝ)
          ≤ ∑ _g ∈ Finset.Ioc (2 ^ J : ℕ) (2 ^ (J + 1)), (1 : ℝ) / (2 : ℝ) ^ J :=
            Finset.sum_le_sum fun g hg ↦ one_div_le_one_div_of_le hpow_pos
              (by exact_mod_cast (Finset.mem_Ioc.mp hg).1.le)
        _ = ((Finset.Ioc (2 ^ J : ℕ) (2 ^ (J + 1))).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ J) := by simp
        _ = 1 := by
            rw [Nat.card_Ioc, show 2 ^ (J + 1) - 2 ^ J = 2 ^ J by rw [pow_succ]; omega,
              Nat.cast_pow, Nat.cast_ofNat, mul_one_div, div_self hpow_pos.ne']
    rw [hunion, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_one]
    linarith

/-- Dyadic harmonic bound `∑_{g=1}^{2^J} min(1, J / g) ≤ 2 * J^2` for `1 ≤ J`. -/
theorem sum_min_one_div_Icc_two_pow_le {J : ℕ} (hJ : 1 ≤ J) :
    ∑ g ∈ Finset.Icc (1 : ℕ) (2 ^ J), min (1 : ℝ) ((J : ℝ) / (g : ℝ)) ≤ 2 * (J : ℝ) ^ 2 := by
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  calc ∑ g ∈ Finset.Icc (1 : ℕ) (2 ^ J), min (1 : ℝ) ((J : ℝ) / (g : ℝ))
      ≤ ∑ g ∈ Finset.Icc (1 : ℕ) (2 ^ J), (J : ℝ) / (g : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = (J : ℝ) * ∑ g ∈ Finset.Icc (1 : ℕ) (2 ^ J), (1 : ℝ) / (g : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by ring
    _ ≤ (J : ℝ) * ((J : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_one_div_Icc_two_pow_le J) (by positivity)
    _ ≤ 2 * (J : ℝ) ^ 2 := by nlinarith

private noncomputable def blockGapWeight (J : ℕ)
    (B : Finset (Fin (coarseBlockCount J))) : ℝ :=
  let r := B.card
  let e := B.orderEmbOfFin rfl
  ∏ α : Fin (r - 1),
    10 * min (1 : ℝ)
      ((J : ℝ) / (((e ⟨α.1 + 1, by omega⟩).1 - (e ⟨α.1, by omega⟩).1 : ℕ) : ℝ))

private lemma blockGapWeight_def (J : ℕ) (B : Finset (Fin (coarseBlockCount J))) :
    blockGapWeight J B =
      ∏ α : Fin (B.card - 1),
        10 * min (1 : ℝ) ((J : ℝ) /
          (((B.orderEmbOfFin rfl ⟨α.1 + 1, by omega⟩).1 -
            (B.orderEmbOfFin rfl ⟨α.1, by omega⟩).1 : ℕ) : ℝ)) := by
  rfl

private lemma blockGapWeight_eq_of_card (J : ℕ)
    {B : Finset (Fin (coarseBlockCount J))} {r : ℕ} (hcard : B.card = r) :
    blockGapWeight J B =
      ∏ α : Fin (r - 1),
        10 * min (1 : ℝ) ((J : ℝ) /
          (((B.orderEmbOfFin hcard ⟨α.1 + 1, by omega⟩).1 -
            (B.orderEmbOfFin hcard ⟨α.1, by omega⟩).1 : ℕ) : ℝ)) := by
  subst hcard
  rw [blockGapWeight_def]

private lemma blockGapWeight_nonneg (J : ℕ) (B : Finset (Fin (coarseBlockCount J))) :
    0 ≤ blockGapWeight J B := by
  rw [blockGapWeight_def]
  refine Finset.prod_nonneg fun α _ ↦ ?_
  exact mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity))

private lemma blockGapWeight_insert_gt (J : ℕ) {B : Finset (Fin (coarseBlockCount J))}
    {k : ℕ} (hcard : B.card = k + 1) {m : Fin (coarseBlockCount J)} (hm : ∀ x ∈ B, x < m) :
    blockGapWeight J (insert m B) =
      blockGapWeight J B * (10 * min (1 : ℝ)
        ((J : ℝ) / ((m.1 - (B.orderEmbOfFin hcard ⟨k, Nat.lt_succ_self k⟩).1 : ℕ) : ℝ))) := by
  have hm_not : m ∉ B := fun h ↦ lt_irrefl m (hm m h)
  have hcard' : (insert m B).card = k + 2 := by
    rw [Finset.card_insert_of_notMem hm_not, hcard]
  let f : Fin (k + 2) → Fin (coarseBlockCount J) := fun j ↦
    if hj : j.1 < k + 1 then B.orderEmbOfFin hcard ⟨j.1, hj⟩ else m
  have hf_mem : ∀ j, f j ∈ insert m B := fun j ↦ by
    dsimp [f]
    split_ifs with hj
    · exact Finset.mem_insert_of_mem (B.orderEmbOfFin_mem hcard ⟨j.1, hj⟩)
    · exact Finset.mem_insert_self m B
  have hf_mono : StrictMono f := fun j₁ j₂ hlt ↦ by
    dsimp [f]
    split_ifs with h₁ h₂ h₂
    · exact (B.orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.mpr hlt)
    · exact hm _ (B.orderEmbOfFin_mem hcard ⟨j₁.1, h₁⟩)
    · exfalso; omega
    · exfalso; omega
  have hemb : ∀ j, (insert m B).orderEmbOfFin hcard' j = f j :=
    fun j ↦ (congrFun (Finset.orderEmbOfFin_unique hcard' hf_mem hf_mono) j).symm
  rw [blockGapWeight_eq_of_card J hcard', blockGapWeight_eq_of_card J hcard]
  change (∏ α : Fin (k + 1), _) = (∏ α : Fin k, _) * _
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun α _ ↦ ?_
    have h₁ : α.1 < k + 1 := by omega
    have h₂ : α.1 + 1 < k + 1 := by omega
    simp only [Fin.val_castSucc, hemb, f, h₁, h₂, ↓reduceDIte]
  · have h₁ : k < k + 1 := Nat.lt_succ_self k
    have h₂ : ¬ (k + 1 < k + 1) := lt_irrefl (k + 1)
    simp only [Fin.val_last, hemb, f, h₁, h₂, ↓reduceDIte]

private lemma sum_blockGapWeight_powersetCard_succ_le {J : ℕ} (hJ : 1 ≤ J) (k : ℕ) :
    ∑ B ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (coarseBlockCount J))),
      blockGapWeight J B ≤
      (coarseBlockCount J : ℝ) * (20 * (J : ℝ) ^ 2) ^ k := by
  let U : Finset (Fin (coarseBlockCount J)) := Finset.univ
  induction k with
  | zero =>
    have hone : ∀ B ∈ Finset.powersetCard 1 U, blockGapWeight J B = 1 := fun B hB ↦ by
      rw [blockGapWeight_eq_of_card J (Finset.mem_powersetCard.mp hB).2]
      simp
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right,
      pow_zero, mul_one]
  | succ k ih =>
    let P₁ := Finset.powersetCard (k + 1) U
    let P₂ := Finset.powersetCard (k + 2) U
    let M : Finset (Fin (coarseBlockCount J)) → Finset (Fin (coarseBlockCount J)) :=
      fun B ↦ U.filter (fun m ↦ ∀ x ∈ B, x < m)
    have hdisj : (P₁ : Set (Finset (Fin (coarseBlockCount J)))).PairwiseDisjoint
        (fun B ↦ (M B).image (fun m ↦ insert m B)) := by
      intro B₁ _ B₂ _ hne
      refine Finset.disjoint_left.mpr fun C hC₁ hC₂ ↦ hne ?_
      rcases Finset.mem_image.mp hC₁ with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨m₂, hm₂, heq⟩
      have hm₁_gt : ∀ x ∈ B₁, x < m₁ := (Finset.mem_filter.mp hm₁).2
      have hm₂_gt : ∀ x ∈ B₂, x < m₂ := (Finset.mem_filter.mp hm₂).2
      have hm_eq : m₁ = m₂ := by
        rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
        · have hm₂_in : m₂ ∈ insert m₁ B₁ := heq ▸ Finset.mem_insert_self m₂ B₂
          rcases Finset.mem_insert.mp hm₂_in with rfl | hm₂B₁
          · exact absurd hlt (lt_irrefl _)
          · exact absurd hlt (not_lt_of_gt (hm₁_gt m₂ hm₂B₁))
        · rfl
        · have hm₁_in : m₁ ∈ insert m₂ B₂ := heq.symm ▸ Finset.mem_insert_self m₁ B₁
          rcases Finset.mem_insert.mp hm₁_in with rfl | hm₁B₂
          · exact absurd hgt (lt_irrefl _)
          · exact absurd hgt (not_lt_of_gt (hm₂_gt m₁ hm₁B₂))
      subst hm_eq
      have hnot₁ : m₁ ∉ B₁ := fun h ↦ lt_irrefl m₁ (hm₁_gt m₁ h)
      have hnot₂ : m₁ ∉ B₂ := fun h ↦ lt_irrefl m₁ (hm₂_gt m₁ h)
      simpa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] using
        congrArg (fun S ↦ S.erase m₁) heq.symm
    have hcover : P₂ = P₁.biUnion (fun B ↦ (M B).image (fun m ↦ insert m B)) := by
      ext C
      simp only [P₁, P₂, U, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image]
      refine ⟨fun hC ↦ ?_, ?_⟩
      · have hne : C.Nonempty := Finset.card_pos.mp (by omega)
        let m := C.max' hne
        have hmC : m ∈ C := Finset.max'_mem C hne
        refine ⟨C.erase m, by rw [Finset.card_erase_of_mem hmC, hC]; omega, m, ?_,
          Finset.insert_erase hmC⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun x hx ↦ ?_⟩
        rcases Finset.mem_erase.mp hx with ⟨hxne, hxC⟩
        exact lt_of_le_of_ne (Finset.le_max' C x hxC) hxne
      · rintro ⟨B, hB, m, hm, rfl⟩
        have hm_not : m ∉ B := fun h ↦ lt_irrefl m ((Finset.mem_filter.mp hm).2 m h)
        rw [Finset.card_insert_of_notMem hm_not, hB]
    have hinner : ∀ B ∈ P₁,
        ∑ C ∈ (M B).image (fun m ↦ insert m B), blockGapWeight J C ≤
          blockGapWeight J B * (20 * (J : ℝ) ^ 2) := by
      intro B hB
      have hBcard : B.card = k + 1 := (Finset.mem_powersetCard.mp hB).2
      have hinj : Set.InjOn (fun m ↦ insert m B) (M B) := by
        intro m₁ hm₁ m₂ _ heq; dsimp at heq
        have hnot₁ : m₁ ∉ B := fun h ↦ lt_irrefl m₁ ((Finset.mem_filter.mp hm₁).2 m₁ h)
        by_contra hne
        rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self m₁ B) with h | h
        · exact hne h
        · exact hnot₁ h
      rw [Finset.sum_image hinj]
      let bLast := B.orderEmbOfFin hBcard ⟨k, Nat.lt_succ_self k⟩
      have hbLast_mem : bLast ∈ B := B.orderEmbOfFin_mem hBcard ⟨k, Nat.lt_succ_self k⟩
      have hstep : ∀ m ∈ M B, blockGapWeight J (insert m B) =
          blockGapWeight J B * (10 * min (1 : ℝ)
            ((J : ℝ) / ((m.1 - bLast.1 : ℕ) : ℝ))) := fun m hm ↦
        blockGapWeight_insert_gt J hBcard (Finset.mem_filter.mp hm).2
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (blockGapWeight_nonneg J B)
      let gapOf : Fin (coarseBlockCount J) → ℕ := fun m ↦ m.1 - bLast.1
      have hgap_inj : Set.InjOn gapOf (M B) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
        have hgt₁ : bLast.1 < m₁.1 := (Finset.mem_filter.mp hm₁).2 bLast hbLast_mem
        have hgt₂ : bLast.1 < m₂.1 := (Finset.mem_filter.mp hm₂).2 bLast hbLast_mem
        dsimp [gapOf] at heq; exact Fin.ext (by omega)
      have hgap_sub : (M B).image gapOf ⊆ Finset.Icc (1 : ℕ) (2 ^ J) := fun g hg ↦ by
        rcases Finset.mem_image.mp hg with ⟨m, hm, rfl⟩
        have hgt : bLast.1 < m.1 := (Finset.mem_filter.mp hm).2 bLast hbLast_mem
        have hm_lt : m.1 < 2 ^ J := by simpa [coarseBlockCount_apply] using m.2
        rw [Finset.mem_Icc]; dsimp [gapOf]; omega
      calc ∑ m ∈ M B, 10 * min (1 : ℝ) ((J : ℝ) / ((gapOf m : ℕ) : ℝ))
          = ∑ g ∈ (M B).image gapOf, 10 * min (1 : ℝ) ((J : ℝ) / (g : ℝ)) :=
            (Finset.sum_image (f := fun g : ℕ ↦ 10 * min (1 : ℝ) ((J : ℝ) / (g : ℝ)))
              hgap_inj).symm
        _ ≤ ∑ g ∈ Finset.Icc (1 : ℕ) (2 ^ J), 10 * min (1 : ℝ) ((J : ℝ) / (g : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hgap_sub fun g _ _ ↦
              mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity))
        _ = 10 * ∑ g ∈ Finset.Icc (1 : ℕ) (2 ^ J), min (1 : ℝ) ((J : ℝ) / (g : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ 20 * (J : ℝ) ^ 2 := by linarith [sum_min_one_div_Icc_two_pow_le hJ]
    calc ∑ C ∈ P₂, blockGapWeight J C
        = ∑ B ∈ P₁, ∑ C ∈ (M B).image (fun m ↦ insert m B), blockGapWeight J C := by
          rw [hcover, Finset.sum_biUnion hdisj]
      _ ≤ ∑ B ∈ P₁, blockGapWeight J B * (20 * (J : ℝ) ^ 2) := Finset.sum_le_sum hinner
      _ = (∑ B ∈ P₁, blockGapWeight J B) * (20 * (J : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ (coarseBlockCount J : ℝ) * (20 * (J : ℝ) ^ 2) ^ (k + 1) := by
          dsimp only [P₁, U]
          exact (mul_le_mul_of_nonneg_right ih
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) (sq_nonneg (J : ℝ)))).trans_eq
            (by rw [pow_succ _ k]; ring)

private lemma sum_blockGapWeight_powersetCard_le {J r : ℕ} (hJ : 1 ≤ J) (hr : 1 ≤ r) :
    ∑ B ∈ Finset.powersetCard r (Finset.univ : Finset (Fin (coarseBlockCount J))),
      blockGapWeight J B ≤
      (coarseBlockCount J : ℝ) * (20 * (J : ℝ) ^ 2) ^ (r - 1) := by
  have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  simpa only [hr_eq] using sum_blockGapWeight_powersetCard_succ_le hJ (r - 1)

/-- Sum of consecutive active-block gap products over all `r`-element coarse-block subsets of
`[0, 2^J)` for `1 ≤ J` and `1 ≤ r`. -/
theorem sum_prod_gap_powersetCard_le {J r : ℕ} (hJ : 1 ≤ J) (hr : 1 ≤ r) :
    ∑ B ∈ (Finset.powersetCard r (Finset.univ : Finset (Fin (coarseBlockCount J)))).attach,
      (∏ α : Fin (r - 1),
        10 * min (1 : ℝ) ((J : ℝ) /
          (((B.1.orderEmbOfFin (Finset.mem_powersetCard.mp B.2).2 ⟨α.1 + 1, by omega⟩).1 -
            (B.1.orderEmbOfFin (Finset.mem_powersetCard.mp B.2).2 ⟨α.1, by omega⟩).1 : ℕ) : ℝ))) ≤
      (coarseBlockCount J : ℝ) * (20 * (J : ℝ) ^ 2) ^ (r - 1) := by
  have heq : ∀ B : {B // B ∈ Finset.powersetCard r
      (Finset.univ : Finset (Fin (coarseBlockCount J)))},
      (∏ α : Fin (r - 1),
        10 * min (1 : ℝ) ((J : ℝ) /
          (((B.1.orderEmbOfFin (Finset.mem_powersetCard.mp B.2).2 ⟨α.1 + 1, by omega⟩).1 -
            (B.1.orderEmbOfFin (Finset.mem_powersetCard.mp B.2).2 ⟨α.1, by omega⟩).1 : ℕ) : ℝ))) =
        blockGapWeight J B.1 := fun B ↦
    (blockGapWeight_eq_of_card J (Finset.mem_powersetCard.mp B.2).2).symm
  rw [Finset.sum_congr rfl fun B _ ↦ heq B, Finset.sum_attach]
  exact sum_blockGapWeight_powersetCard_le hJ hr

/-! ### Counting local vertices and union bound over coarse increments -/

private def blockOfTime {J : ℕ} (t : Fin (totalPathLen J)) : Fin (coarseBlockCount J) :=
  ⟨t.1 / coarseBlockLen,
    Nat.div_lt_of_lt_mul (by simpa [totalPathLen_apply, mul_comm] using t.2)⟩

private lemma blockOfTime_val {J : ℕ} (t : Fin (totalPathLen J)) :
    (blockOfTime t).1 = t.1 / coarseBlockLen := by
  rfl

private def verticesInBlocks {J : ℕ} (B : Finset (Fin (coarseBlockCount J))) :
    Finset (Fin (totalPathLen J)) :=
  Finset.univ.filter (fun t ↦ blockOfTime t ∈ B)

private lemma verticesInBlocks_def {J : ℕ} (B : Finset (Fin (coarseBlockCount J))) :
    verticesInBlocks B = Finset.univ.filter (fun t ↦ blockOfTime t ∈ B) := by
  rfl

private lemma mem_verticesInBlocks_iff {J : ℕ} {B : Finset (Fin (coarseBlockCount J))}
    {t : Fin (totalPathLen J)} :
    t ∈ verticesInBlocks B ↔ blockOfTime t ∈ B := by
  rw [verticesInBlocks_def, Finset.mem_filter]
  simp

private lemma card_verticesInBlocks {J : ℕ} (B : Finset (Fin (coarseBlockCount J))) :
    (verticesInBlocks B).card = coarseBlockLen * B.card := by
  have hlen_pos : 0 < coarseBlockLen := by rw [coarseBlockLen_def]; norm_num
  rw [mul_comm, ← Finset.card_range coarseBlockLen, ← Finset.card_product]
  refine (Finset.card_bij (fun (p : Fin (coarseBlockCount J) × ℕ) hp ↦
      (⟨p.1.1 * coarseBlockLen + p.2, by
        have hp2 : p.2 < coarseBlockLen := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        rw [totalPathLen_apply]
        calc p.1.1 * coarseBlockLen + p.2 < (p.1.1 + 1) * coarseBlockLen := by
              rw [add_one_mul]; omega
          _ ≤ coarseBlockCount J * coarseBlockLen := Nat.mul_le_mul_right _ p.1.2⟩ :
        Fin (totalPathLen J))) ?_ ?_ ?_).symm
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hu : p.2 < coarseBlockLen := Finset.mem_range.mp hp2
    rw [mem_verticesInBlocks_iff]
    have hdiv : (p.1.1 * coarseBlockLen + p.2) / coarseBlockLen = p.1.1 := by
      rw [mul_comm, Nat.mul_add_div hlen_pos, Nat.div_eq_of_lt hu, add_zero]
    convert hp1
    exact Fin.ext hdiv
  · intro p₁ hp₁ p₂ hp₂ heq
    have hu₁ : p₁.2 < coarseBlockLen := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
    have hu₂ : p₂.2 < coarseBlockLen := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
    have hval : p₁.1.1 * coarseBlockLen + p₁.2 = p₂.1.1 * coarseBlockLen + p₂.2 :=
      congrArg Fin.val heq
    have hdiv₁ : (p₁.1.1 * coarseBlockLen + p₁.2) / coarseBlockLen = p₁.1.1 := by
      rw [mul_comm, Nat.mul_add_div hlen_pos, Nat.div_eq_of_lt hu₁, add_zero]
    have hdiv₂ : (p₂.1.1 * coarseBlockLen + p₂.2) / coarseBlockLen = p₂.1.1 := by
      rw [mul_comm, Nat.mul_add_div hlen_pos, Nat.div_eq_of_lt hu₂, add_zero]
    have hi : p₁.1.1 = p₂.1.1 := by rw [← hdiv₁, hval, hdiv₂]
    exact Prod.ext (Fin.ext hi) (by rw [hi] at hval; omega)
  · intro t ht
    let i := blockOfTime t
    let u := t.1 % coarseBlockLen
    have hi : i ∈ B := mem_verticesInBlocks_iff.mp ht
    have hu : u < coarseBlockLen := Nat.mod_lt t.1 hlen_pos
    refine ⟨(i, u), Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr hu⟩, ?_⟩
    refine Fin.ext ?_
    dsimp [u]
    rw [blockOfTime_val, mul_comm]
    exact Nat.div_add_mod t.1 coarseBlockLen

private lemma card_filter_activeBlocks_le {J m : ℕ}
    (B : Finset (Fin (coarseBlockCount J))) :
    (((Finset.powersetCard m (Finset.univ : Finset (Fin (totalPathLen J)))).filter
      (fun A ↦ A.image blockOfTime = B)).card : ℝ) ≤ ((2 : ℝ) ^ 100) ^ B.card := by
  have hsub : (Finset.powersetCard m (Finset.univ : Finset (Fin (totalPathLen J)))).filter
      (fun A ↦ A.image blockOfTime = B) ⊆ Finset.powerset (verticesInBlocks B) := by
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAm, hAB⟩
    rw [Finset.mem_powerset]
    intro t ht
    rw [mem_verticesInBlocks_iff, ← hAB]
    exact Finset.mem_image_of_mem blockOfTime ht
  have hcard_le : ((Finset.powersetCard m (Finset.univ : Finset (Fin (totalPathLen J)))).filter
      (fun A ↦ A.image blockOfTime = B)).card ≤ 2 ^ (100 * B.card) := by
    calc _ ≤ (Finset.powerset (verticesInBlocks B)).card := Finset.card_le_card hsub
      _ = 2 ^ (verticesInBlocks B).card := Finset.card_powerset _
      _ = 2 ^ (100 * B.card) := by rw [card_verticesInBlocks, coarseBlockLen_def]
  calc (((Finset.powersetCard m (Finset.univ : Finset (Fin (totalPathLen J)))).filter
        (fun A ↦ A.image blockOfTime = B)).card : ℝ)
      ≤ ((2 ^ (100 * B.card) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = ((2 : ℝ) ^ 100) ^ B.card := by rw [pow_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

private lemma prob_equalLevel_le {J : ℕ} (hJ : 1 ≤ J) {a b : ℤ} (hb : b ≠ 0)
    (A : Finset (Fin (totalPathLen J))) :
    (dyadicMeasure J).real
      {ω : DyadicSample J | ∃ q : ℤ, ∀ t ∈ A,
        a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc = q} ≤
      (17 : ℝ) ^ (A.image blockOfTime).card * blockGapWeight J (A.image blockOfTime) := by
  let B := A.image blockOfTime
  let r := B.card
  let e := B.orderEmbOfFin rfl
  have hlen_pos : 0 < coarseBlockLen := by rw [coarseBlockLen_def]; norm_num
  have hfib_ne : ∀ α : Fin r, (A.filter (fun t ↦ blockOfTime t = e α)).Nonempty := fun α ↦ by
    rcases Finset.mem_image.mp (B.orderEmbOfFin_mem rfl α) with ⟨t, htA, htb⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨htA, htb⟩⟩
  let rep : Fin r → Fin (totalPathLen J) := fun α ↦
    (A.filter (fun t ↦ blockOfTime t = e α)).min' (hfib_ne α)
  have hrep_mem : ∀ α : Fin r, rep α ∈ A := fun α ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ (hfib_ne α))).1
  have hrep_block : ∀ α : Fin r, (rep α).1 / coarseBlockLen = (e α).1 := fun α ↦ by
    rw [← blockOfTime_val]
    exact congrArg Fin.val (Finset.mem_filter.mp (Finset.min'_mem _ (hfib_ne α))).2
  let u : Fin r → ℕ := fun α ↦ (rep α).1 % coarseBlockLen
  have hu_lt : ∀ α : Fin r, u α < coarseBlockLen := fun α ↦ Nat.mod_lt _ hlen_pos
  have hwalk_rep : ∀ (ω : DyadicSample J) (α : Fin r),
      globalDiagWalk J ω (rep α).castSucc =
        roundedHeight J ω (e α).1 + bridgeWalk (coarseIncrement J ω (e α).1) (u α) := by
    intro ω α
    have hdecomp : (e α).1 * coarseBlockLen + u α = (rep α).1 := by
      dsimp [u]
      rw [← hrep_block α, mul_comm]
      exact Nat.div_add_mod (rep α).1 coarseBlockLen
    have hcast : (rep α).castSucc = ⟨(e α).1 * coarseBlockLen + u α, by omega⟩ :=
      Fin.ext (by simpa using hdecomp.symm)
    rw [hcast]
    exact globalDiagWalk_block_add hJ (e α).2 (hu_lt α).le ω _
  let val17 : Fin 17 → ℤ := fun x ↦ (x.1 : ℤ) - 8
  let c : (Fin r → Fin 17) → Fin (r - 1) → ℝ := fun d α ↦
    -(a : ℝ) * (((rep ⟨α.1 + 1, by omega⟩).1 : ℝ) - ((rep ⟨α.1, by omega⟩).1 : ℝ)) / (b : ℝ) -
      ((bridgeWalk (val17 (d ⟨α.1 + 1, by omega⟩)) (u ⟨α.1 + 1, by omega⟩) -
        bridgeWalk (val17 (d ⟨α.1, by omega⟩)) (u ⟨α.1, by omega⟩) : ℤ) : ℝ)
  have hcov : {ω : DyadicSample J | ∃ q : ℤ, ∀ t ∈ A,
        a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc = q} ⊆
      ⋃ d : Fin r → Fin 17, {ω : DyadicSample J | ∀ α : Fin (r - 1),
        ((roundedHeight J ω (e ⟨α.1 + 1, by omega⟩).1 -
          roundedHeight J ω (e ⟨α.1, by omega⟩).1 : ℤ) : ℝ) = c d α} := by
    intro ω ⟨q, hq⟩
    have hinc : ∀ α : Fin r, |coarseIncrement J ω (e α).1| ≤ 8 :=
      fun α ↦ abs_coarseIncrement_le_eight hJ (e α).2 ω
    let d : Fin r → Fin 17 := fun α ↦
      ⟨(coarseIncrement J ω (e α).1 + 8).toNat,
        by rcases abs_le.mp (hinc α) with ⟨h₁, h₂⟩; omega⟩
    have hd_val : ∀ α : Fin r, val17 (d α) = coarseIncrement J ω (e α).1 := fun α ↦ by
      rcases abs_le.mp (hinc α) with ⟨h₁, h₂⟩
      dsimp [val17, d]
      omega
    refine Set.mem_iUnion.mpr ⟨d, fun α ↦ ?_⟩
    let α₀ : Fin r := ⟨α.1, by omega⟩
    let α₁ : Fin r := ⟨α.1 + 1, by omega⟩
    have hq₀ : a * ((rep α₀).1 : ℤ) + b * globalDiagWalk J ω (rep α₀).castSucc = q :=
      hq (rep α₀) (hrep_mem α₀)
    have hq₁ : a * ((rep α₁).1 : ℤ) + b * globalDiagWalk J ω (rep α₁).castSucc = q :=
      hq (rep α₁) (hrep_mem α₁)
    rw [hwalk_rep ω α₀, ← hd_val α₀] at hq₀
    rw [hwalk_rep ω α₁, ← hd_val α₁] at hq₁
    have hsubR : (a : ℝ) * (((rep α₁).1 : ℝ) - ((rep α₀).1 : ℝ)) +
        (b : ℝ) * (((roundedHeight J ω (e α₁).1 - roundedHeight J ω (e α₀).1 : ℤ) : ℝ) +
          ((bridgeWalk (val17 (d α₁)) (u α₁) - bridgeWalk (val17 (d α₀)) (u α₀) : ℤ) : ℝ)) = 0 := by
      have hsubZ : a * (((rep α₁).1 : ℤ) - ((rep α₀).1 : ℤ)) +
          b * ((roundedHeight J ω (e α₁).1 - roundedHeight J ω (e α₀).1) +
            (bridgeWalk (val17 (d α₁)) (u α₁) - bridgeWalk (val17 (d α₀)) (u α₀))) = 0 := by
        linarith
      exact_mod_cast hsubZ
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    dsimp [c]
    change ((roundedHeight J ω (e α₁).1 - roundedHeight J ω (e α₀).1 : ℤ) : ℝ) =
      -(a : ℝ) * (((rep α₁).1 : ℝ) - ((rep α₀).1 : ℝ)) / (b : ℝ) -
        ((bridgeWalk (val17 (d α₁)) (u α₁) - bridgeWalk (val17 (d α₀)) (u α₀) : ℤ) : ℝ)
    field_simp [hbR]; linarith
  have hi_mono : StrictMono (fun α : Fin r ↦ (e α).1) := fun α₁ α₂ hlt ↦ e.strictMono hlt
  have hi_bound : ∀ α : Fin r, (e α).1 < coarseBlockCount J := fun α ↦ (e α).2
  calc (dyadicMeasure J).real
        {ω : DyadicSample J | ∃ q : ℤ, ∀ t ∈ A,
          a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc = q}
      ≤ (dyadicMeasure J).real (⋃ d : Fin r → Fin 17, {ω : DyadicSample J | ∀ α : Fin (r - 1),
          ((roundedHeight J ω (e ⟨α.1 + 1, by omega⟩).1 -
            roundedHeight J ω (e ⟨α.1, by omega⟩).1 : ℤ) : ℝ) = c d α}) :=
        measureReal_mono hcov
    _ ≤ ∑ d : Fin r → Fin 17, (dyadicMeasure J).real {ω : DyadicSample J | ∀ α : Fin (r - 1),
          ((roundedHeight J ω (e ⟨α.1 + 1, by omega⟩).1 -
            roundedHeight J ω (e ⟨α.1, by omega⟩).1 : ℤ) : ℝ) = c d α} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _d : Fin r → Fin 17, blockGapWeight J B := Finset.sum_le_sum fun d _ ↦ by
        rw [blockGapWeight_def]
        exact prob_roundedHeight_gap_eq_le J r (fun α ↦ (e α).1) hi_mono hi_bound (c d)
    _ = (17 : ℝ) ^ r * blockGapWeight J B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ### Fixed-direction binomial moment estimate -/

/-- Explicit absolute constant `C = 340 * 2^100` in the fixed-direction binomial moment estimate
. -/
noncomputable def dyadicMomentConst : ℝ := ((340 * 2 ^ 100 : ℕ) : ℝ)
lemma dyadicMomentConst_def : dyadicMomentConst = 340 * (2 : ℝ) ^ 100 := by
  dsimp only [dyadicMomentConst]; norm_num
lemma dyadicMomentConst_pos : 0 < dyadicMomentConst := by rw [dyadicMomentConst_def]; positivity

/-- Fixed-direction binomial moment estimate with explicit constant
`dyadicMomentConst`: for `1 ≤ m ≤ J` and `a, b ∈ ℤ` with `b ≠ 0`,
`𝔼[∑_q (N_L(q)).choose m] ≤ T * (dyadicMomentConst * J^2)^m`. -/
theorem expect_tsum_choose_levelCount_le {J m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ J)
    (a b : ℤ) (hb : b ≠ 0) :
    ∫ ω, (∑' q : ℤ, ((levelCount J a b ω q).choose m : ℝ)) ∂(dyadicMeasure J) ≤
      (totalPathLen J : ℝ) * (dyadicMomentConst * (J : ℝ) ^ 2) ^ m := by
  have hJ : 1 ≤ J := le_trans hm hmJ
  let P := Finset.powersetCard m (Finset.univ : Finset (Fin (totalPathLen J)))
  let E : Finset (Fin (totalPathLen J)) → Set (DyadicSample J) := fun A ↦
    {ω | ∃ q : ℤ, ∀ t ∈ A, a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc = q}
  let PB : ℕ → Finset (Finset (Fin (coarseBlockCount J))) := fun r ↦
    Finset.powersetCard r (Finset.univ : Finset (Fin (coarseBlockCount J)))
  let AllB := (Finset.Icc 1 m).biUnion PB
  have hPB_disj : (Finset.Icc 1 m : Set ℕ).PairwiseDisjoint PB := fun r₁ _ r₂ _ hne ↦
    Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ hne
      ((Finset.mem_powersetCard.mp hB₁).2.symm.trans (Finset.mem_powersetCard.mp hB₂).2)
  have hmaps : ∀ A ∈ P, A.image blockOfTime ∈ AllB := fun A hA ↦ by
    have hcard : A.card = m := (Finset.mem_powersetCard.mp hA).2
    have hne : (A.image blockOfTime).Nonempty :=
      (Finset.card_pos.mp (by omega : 0 < A.card)).image blockOfTime
    exact Finset.mem_biUnion.mpr ⟨(A.image blockOfTime).card,
      Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hne, hcard ▸ Finset.card_image_le⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  have hN_le_T : (coarseBlockCount J : ℝ) ≤ (totalPathLen J : ℝ) := by
    exact_mod_cast (show coarseBlockCount J ≤ totalPathLen J by
      rw [totalPathLen_apply, coarseBlockLen_def]; omega)
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have h20J_ge1 : (1 : ℝ) ≤ 20 * (J : ℝ) ^ 2 := by nlinarith
  have hm_le_20J : (m : ℝ) ≤ 20 * (J : ℝ) ^ 2 := by
    linarith [show (m : ℝ) ≤ (J : ℝ) by exact_mod_cast hmJ, show (J : ℝ) ≤ (J : ℝ) ^ 2 by nlinarith]
  have hbase_ge1 : (1 : ℝ) ≤ 17 * (2 : ℝ) ^ 100 := by
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 100)]
  have hfiber : ∀ r ∈ Finset.Icc 1 m,
      ∑ B ∈ PB r, ∑ A ∈ P with A.image blockOfTime = B, (dyadicMeasure J).real (E A) ≤
        (17 * (2 : ℝ) ^ 100) ^ m * ((totalPathLen J : ℝ) * (20 * (J : ℝ) ^ 2) ^ (m - 1)) := by
    intro r hr; rcases Finset.mem_Icc.mp hr with ⟨hr1, hrm⟩
    have hB_bound : ∀ B ∈ PB r,
        ∑ A ∈ P with A.image blockOfTime = B, (dyadicMeasure J).real (E A) ≤
          (17 * (2 : ℝ) ^ 100) ^ r * blockGapWeight J B := fun B hB ↦ by
      have hBcard : B.card = r := (Finset.mem_powersetCard.mp hB).2
      calc ∑ A ∈ P with A.image blockOfTime = B, (dyadicMeasure J).real (E A)
          ≤ ∑ A ∈ P with A.image blockOfTime = B, (17 : ℝ) ^ r * blockGapWeight J B :=
            Finset.sum_le_sum fun A hA ↦ by
              simpa only [(Finset.mem_filter.mp hA).2, hBcard] using prob_equalLevel_le hJ hb A
        _ = ((P.filter (fun A ↦ A.image blockOfTime = B)).card : ℝ) *
              ((17 : ℝ) ^ r * blockGapWeight J B) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ 100) ^ r * ((17 : ℝ) ^ r * blockGapWeight J B) :=
            mul_le_mul_of_nonneg_right
              (by simpa only [hBcard] using card_filter_activeBlocks_le (m := m) B)
              (mul_nonneg (by positivity) (blockGapWeight_nonneg J B))
        _ = (17 * (2 : ℝ) ^ 100) ^ r * blockGapWeight J B := by rw [mul_pow]; ring
    calc ∑ B ∈ PB r, ∑ A ∈ P with A.image blockOfTime = B, (dyadicMeasure J).real (E A)
        ≤ ∑ B ∈ PB r, (17 * (2 : ℝ) ^ 100) ^ r * blockGapWeight J B := Finset.sum_le_sum hB_bound
      _ = (17 * (2 : ℝ) ^ 100) ^ r * ∑ B ∈ PB r, blockGapWeight J B := (Finset.mul_sum _ _ _).symm
      _ ≤ (17 * (2 : ℝ) ^ 100) ^ m *
            ((coarseBlockCount J : ℝ) * (20 * (J : ℝ) ^ 2) ^ (r - 1)) :=
          mul_le_mul (pow_le_pow_right₀ hbase_ge1 hrm)
            (sum_blockGapWeight_powersetCard_le hJ hr1)
            (Finset.sum_nonneg fun B _ ↦ blockGapWeight_nonneg J B) (by positivity)
      _ ≤ (17 * (2 : ℝ) ^ 100) ^ m *
            ((totalPathLen J : ℝ) * (20 * (J : ℝ) ^ 2) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hN_le_T
            (pow_le_pow_right₀ h20J_ge1 (Nat.sub_le_sub_right hrm 1))
            (by positivity) (by positivity)) (by positivity)
  rw [integral_tsum_choose_levelCount_eq hm a b]
  calc ∑ A ∈ P, (dyadicMeasure J).real (E A)
      = ∑ B ∈ AllB, ∑ A ∈ P with A.image blockOfTime = B, (dyadicMeasure J).real (E A) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ r ∈ Finset.Icc 1 m, ∑ B ∈ PB r,
          ∑ A ∈ P with A.image blockOfTime = B, (dyadicMeasure J).real (E A) :=
        Finset.sum_biUnion hPB_disj
    _ ≤ ∑ _r ∈ Finset.Icc 1 m,
          (17 * (2 : ℝ) ^ 100) ^ m * ((totalPathLen J : ℝ) * (20 * (J : ℝ) ^ 2) ^ (m - 1)) :=
        Finset.sum_le_sum hfiber
    _ = (totalPathLen J : ℝ) * (17 * (2 : ℝ) ^ 100) ^ m *
          ((m : ℝ) * (20 * (J : ℝ) ^ 2) ^ (m - 1)) := by
        rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]; ring
    _ ≤ (totalPathLen J : ℝ) * (17 * (2 : ℝ) ^ 100) ^ m *
          ((20 * (J : ℝ) ^ 2) * (20 * (J : ℝ) ^ 2) ^ (m - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_le_20J (by positivity))
          (by positivity)
    _ = (totalPathLen J : ℝ) * (dyadicMomentConst * (J : ℝ) ^ 2) ^ m := by
        have hpow_m : (20 * (J : ℝ) ^ 2) * (20 * (J : ℝ) ^ 2) ^ (m - 1) =
            (20 * (J : ℝ) ^ 2) ^ m := by conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
        rw [hpow_m, mul_assoc, ← mul_pow, dyadicMomentConst_def]; ring

/-- Existential-constant form of the fixed-direction binomial moment estimate. -/
theorem exists_const_expect_tsum_choose_levelCount_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {J m : ℕ}, 1 ≤ m → m ≤ J → ∀ (a b : ℤ), b ≠ 0 →
        ∫ ω, (∑' q : ℤ, ((levelCount J a b ω q).choose m : ℝ)) ∂(dyadicMeasure J) ≤
          (totalPathLen J : ℝ) * (C * (J : ℝ) ^ 2) ^ m :=
  ⟨dyadicMomentConst, dyadicMomentConst_pos,
    fun hm hmJ a b hb ↦ expect_tsum_choose_levelCount_le hm hmJ a b hb⟩

end Papers.arxiv_2607_02832
