module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliasghar Sarizadeh, "Equicontinuity of the
   Hutchinson operator $F$ and sensitivity of $F_-$", arXiv:2601.18530,
   https://arxiv.org/abs/2601.18530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18530.GapMobius
public import Papers.arxiv_2601_18530.Equicontinuity
public import Mathlib.Topology.Instances.AddCircle.Real
public import PaperLib.Dynamics.Circle.OrderCocycle

/-!
# Proof of Theorem A: North–South Dynamics and Minimality

Completes the dynamical analysis of `fullTheoremA_IFS`
($\mathcal{F} = \{a, a^{-1}, b, b^{-1}, c_2, c_2^{-1}, c_3, c_3^{-1}, h\}$ from `GapMobius.lean`):
- `plH_locally_contracts_seven_eighths`: `plH` locally contracts distance to `7/8`;
- `plH_north_south_attracting`: every $z \in S^1 \setminus \{1/4\}$ converges to $7/8$ under $h^m$;
- `plH_symm_tendsto_one_fourth`: every $z \in S^1 \setminus \{7/8\}$ converges to $1/4$ under
  $h^{-m}$;
- `fullTheoremA_IFS_isMinimal`: `fullTheoremA_IFS` is minimal on $S^1$.
-/

public section

namespace Papers.arxiv_2601_18530

open TopologicalSpace Metric Filter Dynamics

noncomputable section

section MetricAndIntervalHelpers

private lemma addCircle_coe_rep {z : UnitAddCircle} :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, (t : UnitAddCircle) = z := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have ht_mem := (AddCircle.equivIco (1 : ℝ) 0 z).2
  exact ⟨t, ⟨ht_mem.1, by linarith [ht_mem.2]⟩, AddCircle.coe_equivIco⟩

private lemma addCircle_coe_rep_quarter {z : UnitAddCircle} :
    ∃ t ∈ Set.Ico (1 / 4 : ℝ) (5 / 4), (t : UnitAddCircle) = z := by
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := addCircle_coe_rep (z := z)
  by_cases hs : s < 1 / 4
  · refine ⟨s + 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [AddCircle.coe_add, AddCircle.coe_period 1, add_zero]
  · exact ⟨s, ⟨by linarith, by linarith⟩, rfl⟩

private lemma addCircle_dist_coe_le {a b : ℝ} :
    dist (a : UnitAddCircle) (b : UnitAddCircle) ≤ |a - b| := by
  simpa using UnitAddCircle.dist_coe_le_abs_add_int_sub a b 0

private lemma coe_sub_one_eq {t : ℝ} : ((t - 1 : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  have h : t = (t - 1) + 1 := by ring
  nth_rw 2 [h]
  rw [AddCircle.coe_add, AddCircle.coe_period 1, add_zero]

private lemma coe_add_one_eq {t : ℝ} : ((t + 1 : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  rw [AddCircle.coe_add, AddCircle.coe_period 1, add_zero]

end MetricAndIntervalHelpers

section NorthSouthDynamics

/-- Piecewise-linear real lift `plHLift` of `plH` on $[1/4, 5/4]$ fixing $1/4, 7/8, 5/4$. -/
private def plHLift (t : ℝ) : ℝ :=
  if t ≤ 5 / 12 then 3 * t - 1 / 2
  else if t ≤ 7 / 8 then 3 / 4 + 3 / 11 * (t - 5 / 12)
  else if t ≤ 1 then 7 / 8 + 1 / 2 * (t - 7 / 8)
  else 15 / 16 + 5 / 4 * (t - 1)

private lemma plHLift_of_le {t : ℝ} (h : t ≤ 5 / 12) : plHLift t = 3 * t - 1 / 2 := by
  unfold plHLift; split_ifs <;> [rfl; linarith]

private lemma plHLift_of_mid1 {t : ℝ} (h1 : 5 / 12 < t) (h2 : t ≤ 7 / 8) :
    plHLift t = 3 / 4 + 3 / 11 * (t - 5 / 12) := by
  unfold plHLift; split_ifs <;> linarith

private lemma plHLift_of_mid2 {t : ℝ} (h1 : 7 / 8 < t) (h2 : t ≤ 1) :
    plHLift t = 7 / 8 + 1 / 2 * (t - 7 / 8) := by
  unfold plHLift; split_ifs <;> linarith

private lemma plHLift_of_gt_one {t : ℝ} (h1 : 1 < t) :
    plHLift t = 15 / 16 + 5 / 4 * (t - 1) := by
  unfold plHLift; split_ifs <;> linarith

private lemma plHLift_coe {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 5 / 4) :
    plH (t : UnitAddCircle) = (plHLift t : UnitAddCircle) := by
  rcases le_or_gt t (5 / 12) with h1 | h1
  · rw [plHLift_of_le h1]; exact plH_coe_of_mem_Icc_1 ht1 h1
  · rcases le_or_gt t (7 / 8) with h2 | h2
    · rw [plHLift_of_mid1 h1 h2]; exact plH_coe_of_mem_Icc_2 h1.le h2
    · rcases le_or_gt t 1 with h3 | h3
      · rw [plHLift_of_mid2 h2 h3]; exact plH_coe_of_mem_Icc_3 h2.le h3
      · rw [plHLift_of_gt_one h3, ← coe_sub_one_eq (t := t),
          plH_coe_of_mem_Icc_0 (by linarith) (by linarith)]
        have heq : 15 / 16 + 5 / 4 * (t - 1) = (5 / 4 * (t - 1) - 1 / 16) + 1 := by ring
        rw [heq, coe_add_one_eq]

private lemma plHLift_bounds {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 5 / 4) :
    1 / 4 ≤ plHLift t ∧ plHLift t ≤ 5 / 4 := by
  unfold plHLift
  split_ifs <;> constructor <;> linarith

private lemma plHLift_iter_coe (n : ℕ) {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 5 / 4) :
    plH^[n] (t : UnitAddCircle) = (plHLift^[n] t : UnitAddCircle) ∧
      1 / 4 ≤ plHLift^[n] t ∧ plHLift^[n] t ≤ 5 / 4 := by
  induction n with
  | zero => exact ⟨rfl, ht1, ht2⟩
  | succ n ih =>
      obtain ⟨hcoe, h1, h2⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcoe, plHLift_coe h1 h2]
      exact ⟨rfl, plHLift_bounds h1 h2⟩

private lemma plHLift_dist_seven_eighths_le {t : ℝ} (ht1 : 3 / 4 ≤ t) (ht2 : t ≤ 1) :
    |plHLift t - 7 / 8| ≤ |t - 7 / 8| := by
  rcases le_or_gt t (7 / 8) with h2 | h2
  · rw [plHLift_of_mid1 (by linarith) h2]
    have hdiff : (3 / 4 + 3 / 11 * (t - 5 / 12)) - 7 / 8 = 3 / 11 * (t - 7 / 8) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 11)]
    nlinarith [abs_nonneg (t - 7 / 8)]
  · rw [plHLift_of_mid2 h2 ht2]
    have hdiff : (7 / 8 + 1 / 2 * (t - 7 / 8)) - 7 / 8 = 1 / 2 * (t - 7 / 8) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [abs_nonneg (t - 7 / 8)]

private lemma plHLift_contracts_right {t : ℝ} (ht1 : 7 / 8 ≤ t) (ht2 : t ≤ 1) :
    |plHLift t - 7 / 8| = 1 / 2 * |t - 7 / 8| := by
  rcases eq_or_lt_of_le ht1 with rfl | hgt
  · rw [plHLift_of_mid1 (by norm_num) le_rfl]; norm_num
  · rw [plHLift_of_mid2 hgt ht2]
    have hdiff : (7 / 8 + 1 / 2 * (t - 7 / 8)) - 7 / 8 = 1 / 2 * (t - 7 / 8) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- `plH` locally contracts distance to the attracting fixed point `7 / 8` on `ball (7/8) (1/8)`. -/
lemma plH_locally_contracts_seven_eighths :
    ∀ y : UnitAddCircle, dist y ((7 / 8 : ℝ) : UnitAddCircle) < 1 / 8 →
      dist (plH y) ((7 / 8 : ℝ) : UnitAddCircle) ≤ dist y ((7 / 8 : ℝ) : UnitAddCircle) := by
  intro y hy
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := addCircle_coe_rep (z := y)
  have hmem0 : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hmem78 : (7 / 8 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdist_eq : dist (t : UnitAddCircle) ((7 / 8 : ℝ) : UnitAddCircle) = |t - 7 / 8| := by
    have hmin := UnitAddCircle.dist_coe_eq_min hmem0 hmem78
    rcases lt_or_ge |t - 7 / 8| (1 / 2) with h | h
    · rw [hmin, min_eq_left (by linarith)]
    · exfalso
      rw [hmin, min_eq_right (by linarith)] at hy
      have : |t - 7 / 8| ≤ 7 / 8 := by rw [abs_le]; constructor <;> linarith
      linarith
  have ht_band : 3 / 4 ≤ t ∧ t ≤ 1 := by
    rw [hdist_eq, abs_lt] at hy
    constructor <;> linarith
  rw [plHLift_coe (by linarith) (by linarith), hdist_eq]
  exact le_trans addCircle_dist_coe_le (plHLift_dist_seven_eighths_le ht_band.1 ht_band.2)

private lemma plHLift_tendsto_seven_eighths_left {t : ℝ} (ht1 : 1 / 4 < t) (ht2 : t ≤ 7 / 8) :
    Tendsto (fun m : ℕ ↦ plHLift^[m] t) atTop (nhds (7 / 8)) := by
  have h_enter : ∃ N : ℕ, 5 / 12 ≤ plHLift^[N] t ∧ plHLift^[N] t ≤ 7 / 8 := by
    by_contra hnone
    push Not at hnone
    have hlt_512 : ∀ n : ℕ, 1 / 4 < plHLift^[n] t ∧ plHLift^[n] t < 5 / 12 := by
      intro n
      induction n with
      | zero =>
          refine ⟨ht1, ?_⟩
          by_contra hge
          push Not at hge
          exact absurd ht2 (not_le_of_gt (hnone 0 hge))
      | succ n ihn =>
          have hn1 : 1 / 4 < plHLift^[n] t := ihn.1
          have hn2 : plHLift^[n] t < 5 / 12 := ihn.2
          have hstep : plHLift^[n + 1] t = 3 * plHLift^[n] t - 1 / 2 := by
            rw [Function.iterate_succ_apply', plHLift_of_le hn2.le]
          rw [hstep]
          refine ⟨by linarith, ?_⟩
          by_contra hge
          push Not at hge
          have hge' : 5 / 12 ≤ plHLift^[n + 1] t := by rw [hstep]; exact hge
          have hgt := hnone (n + 1) hge'
          rw [hstep] at hgt
          linarith
    have hpow : ∀ n : ℕ, plHLift^[n] t - 1 / 4 = 3 ^ n * (t - 1 / 4) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
          rw [Function.iterate_succ_apply', plHLift_of_le (hlt_512 n).2.le]
          linear_combination 3 * ihn
    have hgrow : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ n * (t - 1 / 4)) atTop atTop :=
      Tendsto.atTop_mul_const (by linarith) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hgrow 2
    have hle1 : plHLift^[N] t - 1 / 4 < 1 := by linarith [(hlt_512 N).2]
    linarith [hN N le_rfl, hpow N]
  obtain ⟨N, hN1, hN2⟩ := h_enter
  have hband : ∀ k : ℕ, 5 / 12 ≤ plHLift^[N + k] t ∧ plHLift^[N + k] t ≤ 7 / 8 := by
    intro k
    induction k with
    | zero => exact ⟨hN1, hN2⟩
    | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        rcases eq_or_lt_of_le ihk.1 with heq | hgt
        · rw [plHLift_of_le heq.ge]; constructor <;> linarith [ihk.1, ihk.2]
        · rw [plHLift_of_mid1 hgt ihk.2]; constructor <;> linarith [ihk.1, ihk.2]
  have hgeom : ∀ k : ℕ, |plHLift^[N + k] t - 7 / 8| ≤ (3 / 11 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        simp only [Nat.add_zero, pow_zero]
        rw [abs_le]; constructor <;> linarith
    | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        have hk1 := (hband k).1
        have hk2 := (hband k).2
        rcases eq_or_lt_of_le hk1 with heq | hgt
        · rw [plHLift_of_le heq.ge, ← heq]
          have hpow : |3 * (5 / 12 : ℝ) - 1 / 2 - 7 / 8| = 1 / 8 := by norm_num
          have h512_dist : |plHLift^[N + k] t - 7 / 8| = 11 / 24 := by rw [← heq]; norm_num
          rw [hpow, pow_succ']; rw [h512_dist] at ihk; linarith
        · rw [plHLift_of_mid1 hgt hk2]
          have hdiff : (3 / 4 + 3 / 11 * (plHLift^[N + k] t - 5 / 12)) - 7 / 8 =
              3 / 11 * (plHLift^[N + k] t - 7 / 8) := by ring
          rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 11), pow_succ']
          nlinarith [ihk]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 11) (by norm_num))) ε hε
  refine ⟨N + K, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Real.dist_eq, add_assoc]
  have hk_lt : (3 / 11 : ℝ) ^ (K + k) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 11) (K + k))]
      using hK (K + k) (Nat.le_add_right K k)
  exact lt_of_le_of_lt (hgeom (K + k)) hk_lt

private lemma plHLift_tendsto_seven_eighths_right {t : ℝ} (ht1 : 7 / 8 ≤ t) (ht2 : t < 5 / 4) :
    Tendsto (fun m : ℕ ↦ plHLift^[m] t) atTop (nhds (7 / 8)) := by
  rcases le_or_gt t 1 with hle1 | hgt1
  · have hband : ∀ m : ℕ, 7 / 8 ≤ plHLift^[m] t ∧ plHLift^[m] t ≤ 1 := by
      intro m
      induction m with
      | zero => exact ⟨ht1, hle1⟩
      | succ m ihm =>
          rw [Function.iterate_succ_apply']
          rcases eq_or_lt_of_le ihm.1 with heq | hgt
          · rw [← heq, plHLift_of_mid1 (by norm_num) le_rfl]; norm_num
          · rw [plHLift_of_mid2 hgt ihm.2]; constructor <;> linarith [ihm.1, ihm.2]
    have hgeom : ∀ m : ℕ, |plHLift^[m] t - 7 / 8| ≤ (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero =>
          simp only [Function.iterate_zero_apply, pow_zero]
          rw [abs_le]; constructor <;> linarith
      | succ m ihm =>
          rw [Function.iterate_succ_apply',
            plHLift_contracts_right (hband m).1 (hband m).2, pow_succ']
          nlinarith [ihm]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))) ε hε
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq]
    have hm_lt : (1 / 2 : ℝ) ^ m < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m)]
        using hM m hm
    exact lt_of_le_of_lt (hgeom m) hm_lt
  · have h_enter : ∃ N : ℕ, 7 / 8 ≤ plHLift^[N] t ∧ plHLift^[N] t ≤ 1 := by
      by_contra hnone
      push Not at hnone
      have hgt1_all : ∀ n : ℕ, 1 < plHLift^[n] t ∧ plHLift^[n] t < 5 / 4 := by
        intro n
        induction n with
        | zero => exact ⟨hgt1, ht2⟩
        | succ n ihn =>
            have hn1 : 1 < plHLift^[n] t := ihn.1
            have hn2 : plHLift^[n] t < 5 / 4 := ihn.2
            have hstep : plHLift^[n + 1] t = 15 / 16 + 5 / 4 * (plHLift^[n] t - 1) := by
              rw [Function.iterate_succ_apply', plHLift_of_gt_one hn1]
            rw [hstep]
            refine ⟨?_, by linarith⟩
            by_contra hle
            push Not at hle
            have hge' : 7 / 8 ≤ plHLift^[n + 1] t := by rw [hstep]; linarith
            have hgt := hnone (n + 1) hge'
            rw [hstep] at hgt
            linarith
      have hpow : ∀ n : ℕ, 5 / 4 - plHLift^[n] t = (5 / 4 : ℝ) ^ n * (5 / 4 - t) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
            rw [Function.iterate_succ_apply', plHLift_of_gt_one (hgt1_all n).1]
            linear_combination (5 / 4 : ℝ) * ihn
      have hgrow : Tendsto (fun n : ℕ ↦ (5 / 4 : ℝ) ^ n * (5 / 4 - t)) atTop atTop :=
        Tendsto.atTop_mul_const (by linarith) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hgrow 2
      have hle1 : 5 / 4 - plHLift^[N] t < 1 := by linarith [(hgt1_all N).1]
      linarith [hN N le_rfl, hpow N]
    obtain ⟨N, hN1, hN2⟩ := h_enter
    have hband : ∀ k : ℕ, 7 / 8 ≤ plHLift^[N + k] t ∧ plHLift^[N + k] t ≤ 1 := by
      intro k
      induction k with
      | zero => exact ⟨hN1, hN2⟩
      | succ k ihk =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
          rcases eq_or_lt_of_le ihk.1 with heq | hgt
          · rw [← heq, plHLift_of_mid1 (by norm_num) le_rfl]; norm_num
          · rw [plHLift_of_mid2 hgt ihk.2]; constructor <;> linarith [ihk.1, ihk.2]
    have hgeom : ∀ k : ℕ, |plHLift^[N + k] t - 7 / 8| ≤ (1 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero =>
          simp only [Nat.add_zero, pow_zero]
          rw [abs_le]; constructor <;> linarith
      | succ k ihk =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply',
            plHLift_contracts_right (hband k).1 (hband k).2, pow_succ']
          nlinarith [ihk]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))) ε hε
    refine ⟨N + K, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Real.dist_eq, add_assoc]
    have hk_lt : (1 / 2 : ℝ) ^ (K + k) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (K + k))]
        using hK (K + k) (Nat.le_add_right K k)
    exact lt_of_le_of_lt (hgeom (K + k)) hk_lt

/-- Forward North–South dynamics of `plH`: every `z ≠ 1 / 4` satisfies `plH^[m] z → 7 / 8`. -/
lemma plH_north_south_attracting {z : UnitAddCircle} (hz : z ≠ ((1 / 4 : ℝ) : UnitAddCircle)) :
    Tendsto (fun m : ℕ ↦ plH^[m] z) atTop (nhds ((7 / 8 : ℝ) : UnitAddCircle)) := by
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := addCircle_coe_rep_quarter (z := z)
  have ht_gt : 1 / 4 < t := lt_of_le_of_ne ht1 fun heq ↦ hz (by rw [← heq])
  have hreal : Tendsto (fun m : ℕ ↦ plHLift^[m] t) atTop (nhds (7 / 8)) := by
    rcases le_or_gt t (7 / 8) with hle | hgt
    · exact plHLift_tendsto_seven_eighths_left ht_gt hle
    · exact plHLift_tendsto_seven_eighths_right hgt.le ht2
  have hcont : Continuous ((↑) : ℝ → UnitAddCircle) := continuous_quotient_mk'
  have hcoe := hcont.continuousAt.tendsto.comp hreal
  have hfun : ((↑) : ℝ → UnitAddCircle) ∘ (fun m : ℕ ↦ plHLift^[m] t) =
      (fun m : ℕ ↦ plH^[m] (t : UnitAddCircle)) := by
    ext m
    exact (plHLift_iter_coe m ht1 ht2.le).1.symm
  rwa [hfun] at hcoe

/-- Explicit real inverse lift `plHSymmLift` of `plH.symm` on `[1/4, 5/4]`. -/
private def plHSymmLift (u : ℝ) : ℝ :=
  if u ≤ 3 / 4 then (u + 1 / 2) / 3
  else if u ≤ 7 / 8 then 5 / 12 + 11 / 3 * (u - 3 / 4)
  else if u ≤ 15 / 16 then 7 / 8 + 2 * (u - 7 / 8)
  else 1 + 4 / 5 * (u - 15 / 16)

private lemma plHSymmLift_of_le {u : ℝ} (h : u ≤ 3 / 4) : plHSymmLift u = (u + 1 / 2) / 3 := by
  unfold plHSymmLift; split_ifs <;> linarith

private lemma plHSymmLift_of_mid1 {u : ℝ} (h1 : 3 / 4 < u) (h2 : u ≤ 7 / 8) :
    plHSymmLift u = 5 / 12 + 11 / 3 * (u - 3 / 4) := by
  unfold plHSymmLift; split_ifs <;> linarith

private lemma plHSymmLift_of_mid2 {u : ℝ} (h1 : 7 / 8 < u) (h2 : u ≤ 15 / 16) :
    plHSymmLift u = 7 / 8 + 2 * (u - 7 / 8) := by
  unfold plHSymmLift; split_ifs <;> linarith

private lemma plHSymmLift_of_gt {u : ℝ} (h1 : 15 / 16 < u) :
    plHSymmLift u = 1 + 4 / 5 * (u - 15 / 16) := by
  unfold plHSymmLift; split_ifs <;> linarith

private lemma plHLift_plHSymmLift {u : ℝ} (hu1 : 1 / 4 ≤ u) (hu2 : u ≤ 5 / 4) :
    plHLift (plHSymmLift u) = u ∧ 1 / 4 ≤ plHSymmLift u ∧ plHSymmLift u ≤ 5 / 4 := by
  rcases le_or_gt u (3 / 4) with h1 | h1
  · rw [plHSymmLift_of_le h1]
    have hb1 : 1 / 4 ≤ (u + 1 / 2) / 3 := by linarith
    have hb2 : (u + 1 / 2) / 3 ≤ 5 / 12 := by linarith
    rw [plHLift_of_le hb2]
    refine ⟨by ring, hb1, by linarith⟩
  · rcases le_or_gt u (7 / 8) with h2 | h2
    · rw [plHSymmLift_of_mid1 h1 h2]
      have hb1 : 5 / 12 < 5 / 12 + 11 / 3 * (u - 3 / 4) := by linarith
      have hb2 : 5 / 12 + 11 / 3 * (u - 3 / 4) ≤ 7 / 8 := by linarith
      rw [plHLift_of_mid1 hb1 hb2]
      refine ⟨by ring, by linarith, by linarith⟩
    · rcases le_or_gt u (15 / 16) with h3 | h3
      · rw [plHSymmLift_of_mid2 h2 h3]
        have hb1 : 7 / 8 < 7 / 8 + 2 * (u - 7 / 8) := by linarith
        have hb2 : 7 / 8 + 2 * (u - 7 / 8) ≤ 1 := by linarith
        rw [plHLift_of_mid2 hb1 hb2]
        refine ⟨by ring, by linarith, by linarith⟩
      · rw [plHSymmLift_of_gt h3]
        have hb1 : 1 < 1 + 4 / 5 * (u - 15 / 16) := by linarith
        have hb2 : 1 + 4 / 5 * (u - 15 / 16) ≤ 5 / 4 := by linarith
        rw [plHLift_of_gt_one hb1]
        refine ⟨by ring, by linarith, hb2⟩

private lemma plHSymmLift_coe {u : ℝ} (hu1 : 1 / 4 ≤ u) (hu2 : u ≤ 5 / 4) :
    plH.symm (u : UnitAddCircle) = (plHSymmLift u : UnitAddCircle) := by
  obtain ⟨hinv, hs1, hs2⟩ := plHLift_plHSymmLift hu1 hu2
  refine (plH.symm_apply_eq).mpr ?_
  rw [plHLift_coe hs1 hs2, hinv]

private lemma plHSymmLift_iter_coe (n : ℕ) {u : ℝ} (hu1 : 1 / 4 ≤ u) (hu2 : u ≤ 5 / 4) :
    (plH.symm)^[n] (u : UnitAddCircle) = (plHSymmLift^[n] u : UnitAddCircle) ∧
      1 / 4 ≤ plHSymmLift^[n] u ∧ plHSymmLift^[n] u ≤ 5 / 4 := by
  induction n with
  | zero => exact ⟨rfl, hu1, hu2⟩
  | succ n ih =>
      obtain ⟨hcoe, h1, h2⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcoe, plHSymmLift_coe h1 h2]
      exact ⟨rfl, (plHLift_plHSymmLift h1 h2).2⟩

private lemma plHSymmLift_tendsto_one_fourth_left {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t < 7 / 8) :
    Tendsto (fun m : ℕ ↦ plHSymmLift^[m] t) atTop (nhds (1 / 4)) := by
  have h_enter : ∃ N : ℕ, 1 / 4 ≤ plHSymmLift^[N] t ∧ plHSymmLift^[N] t ≤ 3 / 4 := by
    by_contra hnone
    push Not at hnone
    have hband : ∀ n : ℕ, 3 / 4 < plHSymmLift^[n] t ∧ plHSymmLift^[n] t < 7 / 8 := by
      intro n
      induction n with
      | zero =>
          refine ⟨?_, ht2⟩
          by_contra hle
          push Not at hle
          have hgt := hnone 0 ht1
          linarith
      | succ n ihn =>
          have hn1 : 3 / 4 < plHSymmLift^[n] t := ihn.1
          have hn2 : plHSymmLift^[n] t < 7 / 8 := ihn.2
          have hstep : plHSymmLift^[n + 1] t =
              5 / 12 + 11 / 3 * (plHSymmLift^[n] t - 3 / 4) := by
            rw [Function.iterate_succ_apply', plHSymmLift_of_mid1 hn1 hn2.le]
          rw [hstep]
          refine ⟨?_, by linarith⟩
          by_contra hle
          push Not at hle
          have hle' : plHSymmLift^[n + 1] t ≤ 3 / 4 := by rw [hstep]; exact hle
          have hgt := hnone (n + 1) (by rw [hstep]; linarith)
          rw [hstep] at hgt
          linarith
    have hpow : ∀ n : ℕ, 7 / 8 - plHSymmLift^[n] t = (11 / 3 : ℝ) ^ n * (7 / 8 - t) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
          rw [Function.iterate_succ_apply',
            plHSymmLift_of_mid1 (hband n).1 (hband n).2.le]
          linear_combination (11 / 3 : ℝ) * ihn
    have hgrow : Tendsto (fun n : ℕ ↦ (11 / 3 : ℝ) ^ n * (7 / 8 - t)) atTop atTop :=
      Tendsto.atTop_mul_const (by linarith) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hgrow 2
    have hle1 : 7 / 8 - plHSymmLift^[N] t < 1 := by linarith [(hband N).1]
    linarith [hN N le_rfl, hpow N]
  obtain ⟨N, hN1, hN2⟩ := h_enter
  have hband : ∀ k : ℕ, 1 / 4 ≤ plHSymmLift^[N + k] t ∧ plHSymmLift^[N + k] t ≤ 3 / 4 := by
    intro k
    induction k with
    | zero => exact ⟨hN1, hN2⟩
    | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', plHSymmLift_of_le ihk.2]
        constructor <;> linarith [ihk.1, ihk.2]
  have hgeom : ∀ k : ℕ, |plHSymmLift^[N + k] t - 1 / 4| ≤ (1 / 3 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        simp only [Nat.add_zero, pow_zero]
        rw [abs_le]; constructor <;> linarith
    | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', plHSymmLift_of_le (hband k).2]
        have hdiff : (plHSymmLift^[N + k] t + 1 / 2) / 3 - 1 / 4 =
            1 / 3 * (plHSymmLift^[N + k] t - 1 / 4) := by ring
        rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), pow_succ']
        nlinarith [ihk]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num))) ε hε
  refine ⟨N + K, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Real.dist_eq, add_assoc]
  have hk_lt : (1 / 3 : ℝ) ^ (K + k) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (K + k))]
      using hK (K + k) (Nat.le_add_right K k)
  exact lt_of_le_of_lt (hgeom (K + k)) hk_lt

private lemma plHSymmLift_tendsto_five_quarters_right {t : ℝ} (ht1 : 7 / 8 < t) (ht2 : t ≤ 5 / 4) :
    Tendsto (fun m : ℕ ↦ plHSymmLift^[m] t) atTop (nhds (5 / 4)) := by
  have h_enter : ∃ N : ℕ, 15 / 16 ≤ plHSymmLift^[N] t ∧ plHSymmLift^[N] t ≤ 5 / 4 := by
    by_contra hnone
    push Not at hnone
    have hband : ∀ n : ℕ, 7 / 8 < plHSymmLift^[n] t ∧ plHSymmLift^[n] t < 15 / 16 := by
      intro n
      induction n with
      | zero =>
          refine ⟨ht1, ?_⟩
          by_contra hge
          push Not at hge
          exact absurd ht2 (not_le_of_gt (hnone 0 hge))
      | succ n ihn =>
          have hn1 : 7 / 8 < plHSymmLift^[n] t := ihn.1
          have hn2 : plHSymmLift^[n] t < 15 / 16 := ihn.2
          have hstep : plHSymmLift^[n + 1] t =
              7 / 8 + 2 * (plHSymmLift^[n] t - 7 / 8) := by
            rw [Function.iterate_succ_apply', plHSymmLift_of_mid2 hn1 hn2.le]
          rw [hstep]
          refine ⟨by linarith, ?_⟩
          by_contra hge
          push Not at hge
          have hge' : 15 / 16 ≤ plHSymmLift^[n + 1] t := by rw [hstep]; exact hge
          have hgt := hnone (n + 1) hge'
          rw [hstep] at hgt
          linarith
    have hpow : ∀ n : ℕ, plHSymmLift^[n] t - 7 / 8 = (2 : ℝ) ^ n * (t - 7 / 8) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
          rw [Function.iterate_succ_apply',
            plHSymmLift_of_mid2 (hband n).1 (hband n).2.le]
          linear_combination 2 * ihn
    have hgrow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * (t - 7 / 8)) atTop atTop :=
      Tendsto.atTop_mul_const (by linarith) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hgrow 2
    have hle1 : plHSymmLift^[N] t - 7 / 8 < 1 := by linarith [(hband N).2]
    linarith [hN N le_rfl, hpow N]
  obtain ⟨N, hN1, hN2⟩ := h_enter
  have hband : ∀ k : ℕ, 15 / 16 ≤ plHSymmLift^[N + k] t ∧ plHSymmLift^[N + k] t ≤ 5 / 4 := by
    intro k
    induction k with
    | zero => exact ⟨hN1, hN2⟩
    | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        rcases eq_or_lt_of_le ihk.1 with heq | hgt
        · rw [← heq, plHSymmLift_of_mid2 (by norm_num) le_rfl]; norm_num
        · rw [plHSymmLift_of_gt hgt]; constructor <;> linarith [ihk.1, ihk.2]
  have hgeom : ∀ k : ℕ, |plHSymmLift^[N + k] t - 5 / 4| ≤ (4 / 5 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        simp only [Nat.add_zero, pow_zero]
        rw [abs_le]; constructor <;> linarith
    | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        rcases eq_or_lt_of_le (hband k).1 with heq | hgt
        · rw [← heq, plHSymmLift_of_mid2 (by norm_num) le_rfl]
          have h16 : |7 / 8 + 2 * (15 / 16 - 7 / 8 : ℝ) - 5 / 4| = 1 / 4 := by norm_num
          have h15 : |(15 / 16 : ℝ) - 5 / 4| = 5 / 16 := by norm_num
          rw [← heq, h15] at ihk
          rw [h16, pow_succ']; linarith
        · rw [plHSymmLift_of_gt hgt]
          have hdiff : (1 + 4 / 5 * (plHSymmLift^[N + k] t - 15 / 16)) - 5 / 4 =
              4 / 5 * (plHSymmLift^[N + k] t - 5 / 4) := by ring
          rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5), pow_succ']
          nlinarith [ihk]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num))) ε hε
  refine ⟨N + K, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Real.dist_eq, add_assoc]
  have hk_lt : (4 / 5 : ℝ) ^ (K + k) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) (K + k))]
      using hK (K + k) (Nat.le_add_right K k)
  exact lt_of_le_of_lt (hgeom (K + k)) hk_lt

/-- Backward North–South dynamics of `plH`: every `z ≠ 7 / 8` satisfies `(plH.symm)^[m] z → 1 / 4`.
-/
lemma plH_symm_tendsto_one_fourth {z : UnitAddCircle}
    (hz : z ≠ ((7 / 8 : ℝ) : UnitAddCircle)) :
    Tendsto (fun m : ℕ ↦ (plH.symm)^[m] z) atTop (nhds ((1 / 4 : ℝ) : UnitAddCircle)) := by
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := addCircle_coe_rep_quarter (z := z)
  have ht_ne : t ≠ 7 / 8 := fun heq ↦ hz (by rw [heq])
  have hcont : Continuous ((↑) : ℝ → UnitAddCircle) := continuous_quotient_mk'
  have hfun : ((↑) : ℝ → UnitAddCircle) ∘ (fun m : ℕ ↦ plHSymmLift^[m] t) =
      (fun m : ℕ ↦ (plH.symm)^[m] (t : UnitAddCircle)) := by
    ext m
    exact (plHSymmLift_iter_coe m ht1 ht2.le).1.symm
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · have hcoe := hcont.continuousAt.tendsto.comp (plHSymmLift_tendsto_one_fourth_left ht1 hlt)
    rwa [hfun] at hcoe
  · have hcoe := hcont.continuousAt.tendsto.comp
      (plHSymmLift_tendsto_five_quarters_right hgt ht2.le)
    have h54 : ((5 / 4 : ℝ) : UnitAddCircle) = ((1 / 4 : ℝ) : UnitAddCircle) := by
      have h : (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 := by norm_num
      rw [h, coe_add_one_eq]
    rw [h54] at hcoe
    rwa [hfun] at hcoe

end NorthSouthDynamics

section MinimalityOfTheoremA

private lemma fullTheoremA_wordMap_of_symm (ω : ℕ → Fin 8) (n : ℕ) (x : UnitAddCircle) :
    ∃ ω' : ℕ → Fin 9, wordMap fullTheoremA_IFS ω' n x = wordMap fullCantorSymmIFS ω n x := by
  let hmap : Fin 8 → Fin 9 := fun i ↦ ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  refine ⟨fun k ↦ hmap (ω k), ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [wordMap_succ, wordMap_succ, ih]
      have hgen : fullTheoremA_IFS (hmap (ω n)) = fullCantorSymmIFS (ω n) := by
        have h : ∀ i : Fin 8, fullTheoremA_IFS (hmap i) = fullCantorSymmIFS i := by
          intro i; fin_cases i <;> rfl
        exact h (ω n)
      rw [hgen]

private lemma mem_fullTheoremA_orbit_comp {x y : UnitAddCircle}
    (h1 : ∃ (n₁ : ℕ) (ω₁ : ℕ → Fin 9), wordMap fullTheoremA_IFS ω₁ n₁ x = y)
    {z : UnitAddCircle}
    (h2 : ∃ (n₂ : ℕ) (ω₂ : ℕ → Fin 9), wordMap fullTheoremA_IFS ω₂ n₂ y = z) :
    ∃ (n : ℕ) (ω : ℕ → Fin 9), wordMap fullTheoremA_IFS ω n x = z := by
  rcases h1 with ⟨n₁, ω₁, rfl⟩
  rcases h2 with ⟨n₂, ω₂, rfl⟩
  refine ⟨n₁ + n₂, fun j ↦ if j < n₁ then ω₁ j else ω₂ (j - n₁), ?_⟩
  rw [wordMap_append]

private lemma mem_symm_orbit_comp {x y : UnitAddCircle}
    (h1 : ∃ (n₁ : ℕ) (ω₁ : ℕ → Fin 8), wordMap fullCantorSymmIFS ω₁ n₁ x = y)
    {z : UnitAddCircle}
    (h2 : ∃ (n₂ : ℕ) (ω₂ : ℕ → Fin 8), wordMap fullCantorSymmIFS ω₂ n₂ y = z) :
    ∃ (n : ℕ) (ω : ℕ → Fin 8), wordMap fullCantorSymmIFS ω n x = z := by
  rcases h1 with ⟨n₁, ω₁, rfl⟩
  rcases h2 with ⟨n₂, ω₂, rfl⟩
  refine ⟨n₁ + n₂, fun j ↦ if j < n₁ then ω₁ j else ω₂ (j - n₁), ?_⟩
  rw [wordMap_append]

private lemma plB_symm_coe_of_mem_Icc_1 {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 5 / 12) :
    plB.symm ((t + 1 / 3 : ℝ) : UnitAddCircle) = (t : UnitAddCircle) :=
  plB.symm_apply_eq.mpr (plB_coe_of_mem_Icc_1 ht1 ht2).symm

private lemma plB_zero_eq_half : plB (0 : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  have h0 : ((0 : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) := @AddCircle.coe_zero ℝ _ (1 : ℝ)
  rw [← h0, plB_coe_of_mem_Icc_0 (by norm_num) (by norm_num)]
  congr 1; ring

private lemma exists_symm_word_cantorT0 {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 4) :
    ∃ (n : ℕ) (ω : ℕ → Fin 8),
      wordMap fullCantorSymmIFS ω n (t : UnitAddCircle) = (cantorT0 t : UnitAddCircle) := by
  rcases le_or_gt t (7 / 12) with hle | hgt
  · refine ⟨1, fun _ ↦ 0, ?_⟩
    rw [wordMap_succ, wordMap_zero]
    exact plA_coe_of_mem_Icc_1 ht1 hle
  · refine ⟨4, fun j ↦ match j with | 0 => 3 | 1 => 0 | 2 => 2 | _ => 0, ?_⟩
    rw [wordMap_succ, wordMap_succ, wordMap_succ, wordMap_succ, wordMap_zero]
    change plA (plB (plA (plB.symm (t : UnitAddCircle)))) = (cantorT0 t : UnitAddCircle)
    have h1 : plB.symm (t : UnitAddCircle) = ((t - 1 / 3 : ℝ) : UnitAddCircle) := by
      have heq : (t : ℝ) = (t - 1 / 3) + 1 / 3 := by ring
      conv_lhs => rw [heq]
      exact plB_symm_coe_of_mem_Icc_1 (t := t - 1 / 3) (by linarith) (by linarith)
    have h2 : plA ((t - 1 / 3 : ℝ) : UnitAddCircle) =
        (cantorT0 (t - 1 / 3) : UnitAddCircle) :=
      plA_coe_of_mem_Icc_1 (by linarith) (by linarith)
    have h3 : plB (cantorT0 (t - 1 / 3) : UnitAddCircle) =
        ((cantorT0 (t - 1 / 3) + 1 / 3 : ℝ) : UnitAddCircle) := by
      apply plB_coe_of_mem_Icc_1
      · rw [cantorT0_def]; linarith
      · rw [cantorT0_def]; linarith
    have h4 : plA ((cantorT0 (t - 1 / 3) + 1 / 3 : ℝ) : UnitAddCircle) =
        ((cantorT0 (t - 1 / 3) + 1 / 3 - 2 / 9 : ℝ) : UnitAddCircle) := by
      apply plA_coe_of_mem_Icc_2
      · rw [cantorT0_def]; linarith
      · rw [cantorT0_def]; linarith
    rw [h1, h2, h3, h4]
    congr 1
    rw [cantorT0_def, cantorT0_def]
    ring

private lemma exists_symm_word_cantorT1 {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 4) :
    ∃ (n : ℕ) (ω : ℕ → Fin 8),
      wordMap fullCantorSymmIFS ω n (t : UnitAddCircle) = (cantorT1 t : UnitAddCircle) := by
  refine mem_symm_orbit_comp (exists_symm_word_cantorT0 ht1 ht2) ?_
  refine ⟨1, fun _ ↦ 2, ?_⟩
  rw [wordMap_succ, wordMap_zero, fullCantorSymmIFS_2]
  have hB : plB (cantorT0 t : UnitAddCircle) =
      ((cantorT0 t + 1 / 3 : ℝ) : UnitAddCircle) := by
    apply plB_coe_of_mem_Icc_1
    · rw [cantorT0_def]; linarith
    · rw [cantorT0_def]; linarith
  rw [hB]
  congr 1
  rw [cantorT0_def, cantorT1_def]
  ring

private def cantorWord : List Bool → ℝ → ℝ
  | [], t => t
  | false :: bs, t => cantorT0 (cantorWord bs t)
  | true :: bs, t => cantorT1 (cantorWord bs t)

private lemma cantorWord_mapsTo_Icc (bs : List Bool) :
    Set.MapsTo (cantorWord bs) (Set.Icc (1 / 4) (3 / 4)) (Set.Icc (1 / 4) (3 / 4)) := by
  induction bs with
  | nil => intro t ht; exact ht
  | cons b bs ih =>
      intro t ht
      cases b with
      | false => exact cantorT0_mapsTo_Icc (ih ht)
      | true => exact cantorT1_mapsTo_Icc (ih ht)

private lemma cantorWord_dist (bs : List Bool) (s₁ s₂ : ℝ) :
    |cantorWord bs s₁ - cantorWord bs s₂| = (1 / 3 : ℝ) ^ bs.length * |s₁ - s₂| := by
  induction bs with
  | nil => simp [cantorWord]
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [cantorWord, List.length_cons, pow_succ']
          have halg : cantorT0 (cantorWord bs s₁) - cantorT0 (cantorWord bs s₂) =
              (1 / 3 : ℝ) * (cantorWord bs s₁ - cantorWord bs s₂) := by
            rw [cantorT0_def, cantorT0_def]; ring
          rw [halg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), ih, mul_assoc]
      | true =>
          simp only [cantorWord, List.length_cons, pow_succ']
          have halg : cantorT1 (cantorWord bs s₁) - cantorT1 (cantorWord bs s₂) =
              (1 / 3 : ℝ) * (cantorWord bs s₁ - cantorWord bs s₂) := by
            rw [cantorT1_def, cantorT1_def]; ring
          rw [halg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), ih, mul_assoc]

private lemma mem_cantorApprox_iff_exists_word (n : ℕ) (t : ℝ) :
    t ∈ cantorApprox n ↔
      ∃ (bs : List Bool) (s : ℝ),
        bs.length = n ∧ s ∈ Set.Icc (1 / 4) (3 / 4) ∧ cantorWord bs s = t := by
  induction n generalizing t with
  | zero =>
      constructor
      · intro ht
        exact ⟨[], t, rfl, ht, rfl⟩
      · rintro ⟨bs, s, hlen, hs, rfl⟩
        cases bs with
        | nil => exact hs
        | cons _ _ => simp at hlen
  | succ n ih =>
      constructor
      · intro ht
        rw [cantorApprox_succ, Set.mem_union, Set.mem_image, Set.mem_image] at ht
        rcases ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · obtain ⟨bs, s, hlen, hs, rfl⟩ := (ih u).mp hu
          exact ⟨false :: bs, s, by simp [hlen], hs, rfl⟩
        · obtain ⟨bs, s, hlen, hs, rfl⟩ := (ih u).mp hu
          exact ⟨true :: bs, s, by simp [hlen], hs, rfl⟩
      · rintro ⟨bs, s, hlen, hs, rfl⟩
        cases bs with
        | nil => simp at hlen
        | cons b bs =>
            have hlen' : bs.length = n := by simpa using hlen
            have hu : cantorWord bs s ∈ cantorApprox n := (ih _).mpr ⟨bs, s, hlen', hs, rfl⟩
            cases b with
            | false =>
                simp only [cantorWord]
                exact Or.inl ⟨cantorWord bs s, hu, rfl⟩
            | true =>
                simp only [cantorWord]
                exact Or.inr ⟨cantorWord bs s, hu, rfl⟩

private lemma exists_symm_word_cantorWord (bs : List Bool) {s : ℝ}
    (hs1 : 1 / 4 ≤ s) (hs2 : s ≤ 3 / 4) :
    ∃ (n : ℕ) (ω : ℕ → Fin 8),
      wordMap fullCantorSymmIFS ω n (s : UnitAddCircle) = (cantorWord bs s : UnitAddCircle) := by
  induction bs with
  | nil => exact ⟨0, fun _ ↦ 0, rfl⟩
  | cons b bs ih =>
      have hmem := cantorWord_mapsTo_Icc bs ⟨hs1, hs2⟩
      cases b with
      | false =>
          exact mem_symm_orbit_comp ih (exists_symm_word_cantorT0 hmem.1 hmem.2)
      | true =>
          exact mem_symm_orbit_comp ih (exists_symm_word_cantorT1 hmem.1 hmem.2)

lemma exists_symm_word_from_gap_to_open {U : Set UnitAddCircle}
    (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∃ (s₁ : ℝ) (n : ℕ) (ω : ℕ → Fin 8),
      0 < s₁ ∧ s₁ < 1 ∧ wordMap fullCantorSymmIFS ω n (gapParam s₁) ∈ U := by
  rcases hUne with ⟨u₀, hu₀U⟩
  obtain ⟨t₀, ⟨ht₀1, ht₀2⟩, rfl⟩ := addCircle_coe_rep_quarter (z := u₀)
  rcases lt_or_ge (3 / 4) t₀ with hgap | hcantor
  · refine ⟨2 * (t₀ - 3 / 4), 0, fun _ ↦ 0, by linarith, by linarith, ?_⟩
    rw [wordMap_zero, gapParam_def]
    convert hu₀U using 2
    ring
  · by_cases ht₀K : t₀ ∈ cantorRealSet
    · obtain ⟨r, hr, hball⟩ :=
        Metric.mem_nhds_iff.mp ((hUopen.preimage continuous_quotient_mk').mem_nhds hu₀U)
      obtain ⟨k, hk⟩ :=
        exists_pow_lt_of_lt_one (mul_pos (by norm_num : (0 : ℝ) < 2) hr)
          (by norm_num : (1 / 3 : ℝ) < 1)
      have ht₀_approx : t₀ ∈ cantorApprox k := Set.mem_iInter.mp ht₀K k
      obtain ⟨bs, s, hlen, hs, rfl⟩ := (mem_cantorApprox_iff_exists_word k t₀).mp ht₀_approx
      have hmid_in_U : (cantorWord bs (1 / 2) : UnitAddCircle) ∈ U := by
        change cantorWord bs (1 / 2) ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' U
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, cantorWord_dist, hlen]
        have hhalf_dist : |(1 / 2 : ℝ) - s| ≤ 1 / 4 := by
          rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        have hpow_nonneg : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
        have hmul : (1 / 3 : ℝ) ^ k * |(1 / 2 : ℝ) - s| ≤ (1 / 3 : ℝ) ^ k * (1 / 4) :=
          mul_le_mul_of_nonneg_left hhalf_dist hpow_nonneg
        linarith
      have hgap_half : gapParam (1 / 2) = (0 : UnitAddCircle) := by
        rw [gapParam_def]
        have h1 : (3 / 4 + (1 / 2) / 2 : ℝ) = (1 : ℝ) := by norm_num
        rw [h1, AddCircle.coe_period 1]
      have horb1 : ∃ (n₁ : ℕ) (ω₁ : ℕ → Fin 8),
          wordMap fullCantorSymmIFS ω₁ n₁ (gapParam (1 / 2)) = ((1 / 2 : ℝ) : UnitAddCircle) := by
        refine ⟨1, fun _ ↦ 2, ?_⟩
        rw [wordMap_succ, wordMap_zero, hgap_half, fullCantorSymmIFS_2]
        exact plB_zero_eq_half
      obtain ⟨n, ω, hω⟩ := mem_symm_orbit_comp horb1
        (exists_symm_word_cantorWord bs (by norm_num) (by norm_num))
      refine ⟨1 / 2, n, ω, by norm_num, by norm_num, ?_⟩
      rwa [hω]
    · have happend_false : ∀ (w : List Bool) (u : ℝ),
          cantorWord (w ++ [false]) u = cantorWord w (cantorT0 u) := by
        intro w u
        induction w with
        | nil => rfl
        | cons b w ihw => cases b <;> simp [cantorWord, ihw]
      have happend_true : ∀ (w : List Bool) (u : ℝ),
          cantorWord (w ++ [true]) u = cantorWord w (cantorT1 u) := by
        intro w u
        induction w with
        | nil => rfl
        | cons b w ihw => cases b <;> simp [cantorWord, ihw]
      have hex : ∃ k : ℕ, t₀ ∉ cantorApprox k := by
        by_contra hall
        push Not at hall
        exact ht₀K (Set.mem_iInter.mpr hall)
      classical
      set k := Nat.find hex
      have hk_not : t₀ ∉ cantorApprox k := Nat.find_spec hex
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq] at hk_not
        exact hk_not ⟨ht₀1, hcantor⟩
      have hk_prev : t₀ ∈ cantorApprox (k - 1) := by
        by_contra hnot
        exact Nat.find_min hex (Nat.sub_lt hk_pos Nat.zero_lt_one) hnot
      obtain ⟨bs, s, hlen, hs, rfl⟩ := (mem_cantorApprox_iff_exists_word (k - 1) t₀).mp hk_prev
      have hs_not_T0 : ¬ ∃ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), cantorT0 u = s := by
        rintro ⟨u, hu, rfl⟩
        apply hk_not
        have hk_succ : k = (k - 1) + 1 := by omega
        rw [hk_succ]
        refine (mem_cantorApprox_iff_exists_word ((k - 1) + 1) _).mpr
          ⟨bs ++ [false], u, by simp [hlen], hu, happend_false bs u⟩
      have hs_not_T1 : ¬ ∃ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), cantorT1 u = s := by
        rintro ⟨u, hu, rfl⟩
        apply hk_not
        have hk_succ : k = (k - 1) + 1 := by omega
        rw [hk_succ]
        refine (mem_cantorApprox_iff_exists_word ((k - 1) + 1) _).mpr
          ⟨bs ++ [true], u, by simp [hlen], hu, happend_true bs u⟩
      have hs_gt : 5 / 12 < s := by
        by_contra hle
        apply hs_not_T0
        refine ⟨3 * s - 1 / 2, ⟨by linarith [hs.1], by linarith⟩, ?_⟩
        rw [cantorT0_def]; ring
      have hs_lt : s < 7 / 12 := by
        by_contra hge
        apply hs_not_T1
        refine ⟨3 * s - 3 / 2, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
        rw [cantorT1_def]; ring
      let s₁ : ℝ := 6 * s - 5 / 2
      have hs₁0 : 0 < s₁ := by dsimp [s₁]; linarith
      have hs₁1 : s₁ < 1 := by dsimp [s₁]; linarith
      have hB_gap : plB (s : UnitAddCircle) = gapParam s₁ := by
        rw [plB_coe_of_mem_Icc_2 hs_gt.le hs_lt.le, gapParam_def]
        congr 1; dsimp [s₁]; ring
      have horb1 : ∃ (n₁ : ℕ) (ω₁ : ℕ → Fin 8),
          wordMap fullCantorSymmIFS ω₁ n₁ (gapParam s₁) = (s : UnitAddCircle) := by
        refine ⟨1, fun _ ↦ 3, ?_⟩
        rw [wordMap_succ, wordMap_zero, fullCantorSymmIFS_3]
        exact plB.symm_apply_eq.mpr hB_gap.symm
      obtain ⟨n, ω, hω⟩ := mem_symm_orbit_comp horb1
        (exists_symm_word_cantorWord bs hs.1 hs.2)
      refine ⟨s₁, n, ω, hs₁0, hs₁1, ?_⟩
      rwa [hω]

private lemma exists_fullTheoremA_word_to_gap (z : UnitAddCircle) :
    ∃ (s₀ : ℝ) (n : ℕ) (ω : ℕ → Fin 9),
      0 < s₀ ∧ s₀ < 1 ∧ wordMap fullTheoremA_IFS ω n z = gapParam s₀ := by
  have h78_mem : ((7 / 8 : ℝ) : UnitAddCircle) ∈ gapParam '' Set.Ioo (1 / 8 : ℝ) (3 / 8 : ℝ) := by
    refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [gapParam_def]; congr 1; norm_num
  have hopen_gap : IsOpen (gapParam '' Set.Ioo (1 / 8 : ℝ) (3 / 8 : ℝ)) := by
    have heq : gapParam '' Set.Ioo (1 / 8 : ℝ) (3 / 8 : ℝ) =
        ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (13 / 16 : ℝ) (15 / 16 : ℝ) := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioo, gapParam_def]
      constructor
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
        exact ⟨3 / 4 + s / 2, ⟨by linarith, by linarith⟩, rfl⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        refine ⟨2 * (t - 3 / 4), ⟨by linarith, by linarith⟩, ?_⟩
        congr 1; ring
    rw [heq]
    have hmap : IsOpenMap ((↑) : ℝ → UnitAddCircle) :=
      (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isOpenMap
    exact hmap _ isOpen_Ioo
  have h_of_ne : ∀ w : UnitAddCircle, w ≠ ((1 / 4 : ℝ) : UnitAddCircle) →
      ∃ (s₀ : ℝ) (n : ℕ) (ω : ℕ → Fin 9),
        0 < s₀ ∧ s₀ < 1 ∧ wordMap fullTheoremA_IFS ω n w = gapParam s₀ := by
    intro w hw
    have ht := plH_north_south_attracting hw
    obtain ⟨m, hm⟩ := (ht.eventually (hopen_gap.mem_nhds h78_mem)).exists
    rcases hm with ⟨s₀, ⟨hs₀1, hs₀2⟩, hgap_eq⟩
    refine ⟨s₀, m, fun _ ↦ 8, by linarith, by linarith, ?_⟩
    rw [wordMap_const, hgap_eq]
    rfl
  by_cases hz : z = ((1 / 4 : ℝ) : UnitAddCircle)
  · subst hz
    have hB : plB ((1 / 4 : ℝ) : UnitAddCircle) = ((7 / 12 : ℝ) : UnitAddCircle) := by
      rw [plB_coe_of_mem_Icc_1 (by norm_num) (by norm_num)]
      congr 1; norm_num
    have hne : ((7 / 12 : ℝ) : UnitAddCircle) ≠ ((1 / 4 : ℝ) : UnitAddCircle) := by
      intro heq
      have h1 := UnitAddCircle.injOn_coe_Ico (a := 0) (x₁ := 7 / 12) (x₂ := 1 / 4)
        (by norm_num) (by norm_num) heq
      norm_num at h1
    obtain ⟨s₀, n, ω, hs₀0, hs₀1, hω⟩ := h_of_ne ((7 / 12 : ℝ) : UnitAddCircle) hne
    have hstep1 : ∃ (n₁ : ℕ) (ω₁ : ℕ → Fin 9),
        wordMap fullTheoremA_IFS ω₁ n₁ ((1 / 4 : ℝ) : UnitAddCircle) =
          ((7 / 12 : ℝ) : UnitAddCircle) := by
      refine ⟨1, fun _ ↦ 2, ?_⟩
      rw [wordMap_succ, wordMap_zero]
      exact hB
    obtain ⟨n', ω', hω'⟩ := mem_fullTheoremA_orbit_comp hstep1 ⟨n, ω, hω⟩
    exact ⟨s₀, n', ω', hs₀0, hs₀1, hω'⟩
  · exact h_of_ne z hz

/-- Minimality of the 9-generator circle IFS `fullTheoremA_IFS`: every point of $S^1$ has a dense
forward orbit under `fullTheoremA_IFS`. -/
theorem fullTheoremA_IFS_isMinimal : IsMinimalIFS fullTheoremA_IFS := by
  intro z
  rw [dense_iff_inter_open]
  intro U hUopen hUne
  obtain ⟨s₀, n₁, ω₁, hs₀0, hs₀1, hω₁⟩ := exists_fullTheoremA_word_to_gap z
  obtain ⟨s₁, n₃, ω₃, hs₁0, hs₁1, hω₃⟩ := exists_symm_word_from_gap_to_open hUopen hUne
  let V : Set UnitAddCircle := {x : UnitAddCircle | wordMap fullCantorSymmIFS ω₃ n₃ x ∈ U}
  have hVopen : IsOpen V := hUopen.preimage (continuous_wordMap fullCantorSymmIFS ω₃ n₃)
  have hVne : (V ∩ (gapParam '' Set.Ioo (0 : ℝ) 1)).Nonempty :=
    ⟨gapParam s₁, hω₃, ⟨s₁, ⟨hs₁0, hs₁1⟩, rfl⟩⟩
  obtain ⟨n₂, ω₂, hω₂⟩ := gapMobius_dense_in_gap hs₀0 hs₀1 hVopen hVne
  obtain ⟨ω₂', hω₂'⟩ := fullTheoremA_wordMap_of_symm ω₂ n₂ (gapParam s₀)
  obtain ⟨ω₃', hω₃'⟩ := fullTheoremA_wordMap_of_symm ω₃ n₃
    (wordMap fullCantorSymmIFS ω₂ n₂ (gapParam s₀))
  have h12 : ∃ (n12 : ℕ) (ω12 : ℕ → Fin 9),
      wordMap fullTheoremA_IFS ω12 n12 z = wordMap fullCantorSymmIFS ω₂ n₂ (gapParam s₀) := by
    refine mem_fullTheoremA_orbit_comp ⟨n₁, ω₁, hω₁⟩ ⟨n₂, ω₂', ?_⟩
    exact hω₂'
  obtain ⟨n, ω, hω⟩ := mem_fullTheoremA_orbit_comp h12 ⟨n₃, ω₃', hω₃'⟩
  refine ⟨wordMap fullTheoremA_IFS ω n z, ?_, ⟨n, ω, rfl⟩⟩
  rw [hω]
  exact hω₂

end MinimalityOfTheoremA

end

end Papers.arxiv_2601_18530
