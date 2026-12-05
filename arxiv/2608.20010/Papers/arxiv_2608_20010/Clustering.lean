module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Lepsveridze, Sam Zhang, "Graphs with
   connectivity $3/4 - \varepsilon$ are globally synchronizing", arXiv:2608.20010,
   https://arxiv.org/abs/2608.20010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20010.Defs
public import Papers.arxiv_2608_20010.OrderParameters

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Four-Cluster Structure for Kuramoto Local Minima

Quantitative clustering of nontrivial Kuramoto local minima near connectivity $3 / 4$, the
canonical bulk/exceptional partition and centered-offset definitions, and the main clustering
theorem.

## Main declarations

- `Papers.arxiv_2608_20010.clustering_part_1`: quantitative clustering of local minima with
  $\mu(G) \ge 3/4 - \eta$ and small $\lvert \rho_1 \rvert, \lvert \rho_2 \rvert$ into four
  disjoint quarter-turn sets.
- `Papers.arxiv_2608_20010.clusterSet`, `Papers.arxiv_2608_20010.bulkSet`,
  `Papers.arxiv_2608_20010.exceptionalSet`: quarter-turn cluster sets $B_j$, bulk $B$, and
  exceptional set $E$.
- `Papers.arxiv_2608_20010.clusterOffset`, `Papers.arxiv_2608_20010.bulkMeanOffset`,
  `Papers.arxiv_2608_20010.centeredOffset`: local offsets $x_v$, bulk mean $\bar{t}$, and
  centered offsets $t_v$.
- `Papers.arxiv_2608_20010.IsClustered`: the $(h, \rho, \alpha, \beta)$-clustering predicate.
- `Papers.arxiv_2608_20010.clustering_main`: every nontrivial local minimum at connectivity
  $\mu(G) \ge 3/4 - \eta$ is $(h, \rho, \alpha, \beta)$-clustered after a global rotation.

## Source correspondence

Corresponds to Section 3 (`\label{sec:four-clusters}`, lines 397--563) of
`main.tex` (`arXiv:2608.20010`):
- `\label{lem:clustering-part-1}`: `clustering_part_1`.
- `\label{def:clustering-definition}`: `clusterSet`, `bulkSet`, `exceptionalSet`,
  `clusterOffset`, `bulkMeanOffset`, `centeredOffset`, `IsClustered`.
- `\label{thm:clustering-main}`: `clustering_main`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2608_20010

/-! ### Elementary trigonometric and angle inequalities -/

private lemma norm_angle_eq_abs_toReal (θ : Real.Angle) : ‖θ‖ = |θ.toReal| := by
  nth_rw 1 [← Real.Angle.coe_toReal θ]
  exact (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr
    (by simpa [abs_of_pos Real.two_pi_pos] using Real.Angle.abs_toReal_le_pi θ)

private lemma norm_coe_angle_eq_abs {x : ℝ} (hx : |x| ≤ Real.pi) :
    ‖(x : Real.Angle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr
    (by simpa [abs_of_pos Real.two_pi_pos] using hx)

private lemma cos_two_nsmul_eq (x : Real.Angle) :
    Real.Angle.cos ((2 : ℕ) • x) = 2 * Real.Angle.cos x ^ 2 - 1 := by
  have hre : (phaseVec ((2 : ℕ) • x)).re = Real.Angle.cos ((2 : ℕ) • x) := by
    rw [phaseVec_def]
    simp
  have hsq : (phaseVec x ^ 2).re = Real.Angle.cos x ^ 2 - Real.Angle.sin x ^ 2 := by
    rw [sq, phaseVec_def]
    simp [Complex.mul_re]
    ring
  rw [← hre, phaseVec_two_nsmul, hsq]
  linarith [Real.Angle.cos_sq_add_sin_sq x]

private lemma cFunc_add_two_ge_sq (x : Real.Angle) :
    (2 / Real.pi ^ 2) * ‖x - (Real.pi : Real.Angle)‖ ^ 2 ≤ cFunc x + 2 := by
  let t : ℝ := (x - (Real.pi : Real.Angle)).toReal
  have ht_le : |t| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have hnorm : ‖x - (Real.pi : Real.Angle)‖ = |t| := norm_angle_eq_abs_toReal _
  have hcos : Real.Angle.cos x = -Real.cos t := by
    calc Real.Angle.cos x
        = Real.Angle.cos ((x - (Real.pi : Real.Angle)) + (Real.pi : Real.Angle)) := by
          congr 1; abel
      _ = -Real.Angle.cos (x - (Real.pi : Real.Angle)) := Real.Angle.cos_add_pi _
      _ = -Real.cos t := by rw [← Real.Angle.cos_toReal]
  have h1cos : 1 + Real.Angle.cos x = 2 * Real.sin (t / 2) ^ 2 := by
    rw [hcos, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
    ring
  have hhalf_le : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hjordan : (2 / Real.pi) * |t / 2| ≤ |Real.sin (t / 2)| :=
    Real.mul_abs_le_abs_sin hhalf_le
  have hsq : (2 / Real.pi ^ 2) * |t| ^ 2 ≤ 1 + Real.Angle.cos x := by
    have hpow := pow_le_pow_left₀ (by positivity) hjordan 2
    rw [sq_abs] at hpow
    have hid : ((2 / Real.pi) * |t / 2|) ^ 2 = (1 / Real.pi ^ 2) * |t| ^ 2 := by
      rw [mul_pow, div_pow, sq_abs, sq_abs]
      ring
    rw [hid] at hpow
    have h2pow : (2 / Real.pi ^ 2) * |t| ^ 2 ≤ 2 * Real.sin (t / 2) ^ 2 := by
      calc (2 / Real.pi ^ 2) * |t| ^ 2
          = 2 * ((1 / Real.pi ^ 2) * |t| ^ 2) := by ring
        _ ≤ 2 * Real.sin (t / 2) ^ 2 := by gcongr
    linarith [h1cos]
  have hcos_le : Real.Angle.cos x ≤ 1 := by
    rw [← Real.Angle.cos_toReal]
    exact Real.cos_le_one _
  have h1cos_nonneg : 0 ≤ 1 + Real.Angle.cos x := by
    rw [h1cos]
    positivity
  have h2sub : 1 ≤ 2 - Real.Angle.cos x := by linarith
  calc (2 / Real.pi ^ 2) * ‖x - (Real.pi : Real.Angle)‖ ^ 2
      = (2 / Real.pi ^ 2) * |t| ^ 2 := by rw [hnorm]
    _ ≤ 1 + Real.Angle.cos x := hsq
    _ = (1 + Real.Angle.cos x) * 1 := (mul_one _).symm
    _ ≤ (1 + Real.Angle.cos x) * (2 - Real.Angle.cos x) :=
        mul_le_mul_of_nonneg_left h2sub h1cos_nonneg
    _ = cFunc x + 2 := (cFunc_add_two_eq x).symm

private lemma one_add_cos_two_nsmul_ge_sq (x : Real.Angle) :
    (8 / Real.pi ^ 2) * min (‖x - quarterTurn 1‖ ^ 2) (‖x - quarterTurn 3‖ ^ 2) ≤
      1 + Real.Angle.cos ((2 : ℕ) • x) := by
  let t : ℝ := x.toReal
  have ht_le : |t| ≤ Real.pi := Real.Angle.abs_toReal_le_pi x
  have hcos2 : 1 + Real.Angle.cos ((2 : ℕ) • x) = 2 * Real.cos t ^ 2 := by
    rw [cos_two_nsmul_eq, ← Real.Angle.cos_toReal]
    ring
  rw [hcos2]
  rcases le_or_gt 0 t with ht0 | ht0
  · have ht_pi : t ≤ Real.pi := (abs_le.mp ht_le).2
    have hdiff_le : |t - Real.pi / 2| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnorm : ‖x - quarterTurn 1‖ = |t - Real.pi / 2| := by
      have hx : x - quarterTurn 1 = ((t - Real.pi / 2 : ℝ) : Real.Angle) := by
        rw [quarterTurn_one, Real.Angle.coe_sub, Real.Angle.coe_toReal]
      rw [hx]
      exact norm_coe_angle_eq_abs (hdiff_le.trans (by linarith [Real.pi_pos]))
    have hjordan : (2 / Real.pi) * |Real.pi / 2 - t| ≤ |Real.sin (Real.pi / 2 - t)| :=
      Real.mul_abs_le_abs_sin (by rw [abs_sub_comm]; exact hdiff_le)
    rw [Real.sin_pi_div_two_sub, abs_sub_comm] at hjordan
    have hpow := pow_le_pow_left₀ (by positivity) hjordan 2
    rw [sq_abs] at hpow
    have hbound : (8 / Real.pi ^ 2) * ‖x - quarterTurn 1‖ ^ 2 ≤ 2 * Real.cos t ^ 2 := by
      rw [hnorm]
      have hid : ((2 / Real.pi) * |t - Real.pi / 2|) ^ 2 =
          (4 / Real.pi ^ 2) * |t - Real.pi / 2| ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
      rw [hid] at hpow
      calc (8 / Real.pi ^ 2) * |t - Real.pi / 2| ^ 2
          = 2 * ((4 / Real.pi ^ 2) * |t - Real.pi / 2| ^ 2) := by ring
        _ ≤ 2 * Real.cos t ^ 2 := by gcongr
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hbound
  · have ht_neg_pi : -Real.pi ≤ t := (abs_le.mp ht_le).1
    have hsum_le : |t + Real.pi / 2| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnorm : ‖x - quarterTurn 3‖ = |t + Real.pi / 2| := by
      have hx : x - quarterTurn 3 = ((t + Real.pi / 2 : ℝ) : Real.Angle) := by
        rw [quarterTurn_three, ← Real.Angle.coe_toReal x, ← Real.Angle.coe_sub]
        congr 1
        ring
      rw [hx]
      exact norm_coe_angle_eq_abs (hsum_le.trans (by linarith [Real.pi_pos]))
    have hjordan : (2 / Real.pi) * |t + Real.pi / 2| ≤ |Real.sin (t + Real.pi / 2)| :=
      Real.mul_abs_le_abs_sin hsum_le
    rw [Real.sin_add_pi_div_two] at hjordan
    have hpow := pow_le_pow_left₀ (by positivity) hjordan 2
    rw [sq_abs] at hpow
    have hbound : (8 / Real.pi ^ 2) * ‖x - quarterTurn 3‖ ^ 2 ≤ 2 * Real.cos t ^ 2 := by
      rw [hnorm]
      have hid : ((2 / Real.pi) * |t + Real.pi / 2|) ^ 2 =
          (4 / Real.pi ^ 2) * |t + Real.pi / 2| ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
      rw [hid] at hpow
      calc (8 / Real.pi ^ 2) * |t + Real.pi / 2| ^ 2
          = 2 * ((4 / Real.pi ^ 2) * |t + Real.pi / 2| ^ 2) := by ring
        _ ≤ 2 * Real.cos t ^ 2 := by gcongr
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hbound

private lemma one_add_cos_two_nsmul_ge_of_norm_le (y : Real.Angle) {r : ℝ}
    (hr : ‖y‖ ≤ r) (hr1 : r ≤ 1) :
    2 * (1 - r ^ 2) ≤ 1 + Real.Angle.cos ((2 : ℕ) • y) := by
  let t : ℝ := y.toReal
  have ht_le : |t| ≤ r := by simpa [norm_angle_eq_abs_toReal] using hr
  have hsin_sq : 1 - Real.cos t ≤ t ^ 2 / 2 := by
    have h1 : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
      ring
    have h2 : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := Real.sin_sq_le_sq
    linarith
  have ht_sq : t ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) ht_le 2
  have hcos_lb : 1 - r ^ 2 / 2 ≤ Real.cos t := by linarith
  have hnonneg : 0 ≤ 1 - r ^ 2 / 2 := by nlinarith [norm_nonneg y]
  have hpow : (1 - r ^ 2 / 2) ^ 2 ≤ Real.cos t ^ 2 :=
    pow_le_pow_left₀ hnonneg hcos_lb 2
  have hcos2 : 1 + Real.Angle.cos ((2 : ℕ) • y) = 2 * Real.cos t ^ 2 := by
    rw [cos_two_nsmul_eq, ← Real.Angle.cos_toReal]
    ring
  rw [hcos2]
  nlinarith [sq_nonneg (r ^ 2)]

/-! ### First clustering lemma -/

private lemma angle_dist_pi_le_of_cFunc_add_two_le {x y : Real.Angle} {r : ℝ} (hr : 0 ≤ r)
    (h : cFunc (x - y) + 2 ≤ (2 / Real.pi ^ 2) * r ^ 2) :
    ‖y - (x + quarterTurn 2)‖ ≤ r := by
  have h1 := (cFunc_add_two_ge_sq (x - y)).trans h
  have hpos : 0 < (2 / Real.pi ^ 2 : ℝ) := by positivity
  have hsq : ‖x - y - (Real.pi : Real.Angle)‖ ^ 2 ≤ r ^ 2 :=
    le_of_mul_le_mul_left h1 hpos
  have hnorm : ‖x - y - (Real.pi : Real.Angle)‖ ≤ r := by
    nlinarith [norm_nonneg (x - y - (Real.pi : Real.Angle))]
  have heq : y - (x + quarterTurn 2) = -(x - y - (Real.pi : Real.Angle)) := by
    rw [quarterTurn_two]
    calc y - (x + (Real.pi : Real.Angle))
        = -(x - y + (Real.pi : Real.Angle)) := by abel
      _ = -(x - y - -(Real.pi : Real.Angle)) := by rw [sub_neg_eq_add]
      _ = -(x - y - (Real.pi : Real.Angle)) := by rw [Real.Angle.neg_coe_pi]
  rwa [heq, norm_neg]

private lemma sum_one_add_cos_two_nsmul_le {V : Type*} [Fintype V] [Nonempty V]
    (θ : V → Real.Angle) (θ₀ : Real.Angle) {η : ℝ} (hη : ‖orderParam2 θ‖ ≤ η) :
    ∑ x : V, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) ≤
      (1 + η) * (Fintype.card V : ℝ) := by
  let θ' : V → Real.Angle := rotateConfig θ (-θ₀)
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm' : ‖orderParam2 θ'‖ ≤ η := by
    simpa [θ', norm_orderParam2_rotateConfig] using hη
  have hre_eq : (orderParam2 θ').re =
      (Fintype.card V : ℝ)⁻¹ * ∑ x : V, Real.Angle.cos ((2 : ℕ) • (θ x - θ₀)) := by
    rw [orderParam2_def]
    have hof : (((Fintype.card V : ℝ)⁻¹ : ℂ) * ∑ x : V, phaseVec ((2 : ℕ) • θ' x)).re =
        (Fintype.card V : ℝ)⁻¹ * (∑ x : V, phaseVec ((2 : ℕ) • θ' x)).re := by
      simp
    rw [hof, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [phaseVec_def]
    simp [θ', rotateConfig_apply, sub_eq_add_neg]
  have hre_le : (orderParam2 θ').re ≤ η := (Complex.re_le_norm _).trans hnorm'
  rw [hre_eq] at hre_le
  have hsum_cos : ∑ x : V, Real.Angle.cos ((2 : ℕ) • (θ x - θ₀)) ≤ η * (Fintype.card V : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hre_le hcard_pos.le
    have hinv : (Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹ = 1 :=
      mul_inv_cancel₀ hcard_pos.ne'
    calc ∑ x : V, Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))
        = (Fintype.card V : ℝ) *
            ((Fintype.card V : ℝ)⁻¹ * ∑ x : V, Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ (Fintype.card V : ℝ) * η := hmul
      _ = η * (Fintype.card V : ℝ) := mul_comm _ _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

private lemma complement_pair_counts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → Real.Angle) :
    let D : Finset (V × V) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
    ((D.card : ℝ) = ∑ u : V, ∑ v : V, (1 - loopAdjWeight G u v)) ∧
      (∀ u : V, ((Finset.univ.filter (fun v : V ↦ (u, v) ∈ D)).card : ℝ) =
        ∑ v : V, (1 - loopAdjWeight G u v)) ∧
      (∑ p ∈ D, cFunc (θ p.1 - θ p.2) =
        ∑ u : V, ∑ v : V, (1 - adjWeight G u v) * cFunc (θ u - θ v)) := by
  intro D
  have hpt_loop : ∀ u v : V,
      (if u ≠ v ∧ ¬ G.Adj u v then (1 : ℝ) else 0) = 1 - loopAdjWeight G u v := by
    intro u v
    rw [loopAdjWeight_def]
    by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;> simp [huv, hadj]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hpt_loop u v
  · intro u
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hpt_loop u v
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · rw [adjWeight_def]
      by_cases hadj : G.Adj u v <;> simp [huv, hadj]

private lemma sum_card_filter_snd {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (V × V)) :
    ∑ u : V, ((Finset.univ.filter (fun v : V ↦ (u, v) ∈ S)).card : ℝ) = (S.card : ℝ) := by
  have hnat : ∑ u : V, (Finset.univ.filter (fun v : V ↦ (u, v) ∈ S)).card = S.card := by
    let f : V × V → ℕ := fun p ↦ if p ∈ S then 1 else 0
    have h1 : ∀ u : V,
        (Finset.univ.filter (fun v : V ↦ (u, v) ∈ S)).card = ∑ v : V, f (u, v) :=
      fun u ↦ by rw [Finset.card_filter]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type f]
    have h2 : ∑ p : V × V, f p = ∑ _p ∈ S, 1 := by
      dsimp [f]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h2, Finset.sum_const, smul_eq_mul, mul_one]
  exact_mod_cast hnat

private lemma exists_mem_sdiff_of_card_lt {V : Type*} [DecidableEq V] {A B : Finset V}
    (h : B.card < A.card) : (A \ B).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  exact absurd (Finset.card_le_card hemp) (not_le.mpr h)

private lemma exists_antipodal_subpairs {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → Real.Angle)
    {σ r_H δ_H η : ℝ} [Nonempty V] (hr_H_pos : 0 < r_H)
    (hδ_H_pos : 0 < δ_H) (hδ_H_def : δ_H = (2 / Real.pi ^ 2) * r_H ^ 2)
    (hη_pos : 0 < η) (hη_le_12 : η ≤ 1 / 12) (hη_le_σδH : η ≤ σ * δ_H / 128)
    (hμ : 3 / 4 - η ≤ connectivity G) (hmin : IsLocalMin (kuramotoEnergy G) θ)
    (hρ₁ : ‖orderParam1 θ‖ < η) :
    ∃ N_H : V → Finset V,
      (∀ u : V, ((N_H u).card : ℝ) ≤ (1 / 4 + η) * (Fintype.card V : ℝ)) ∧
      (1 / 4 - η ^ 2 / 2 - 3 * σ / 128) * (Fintype.card V : ℝ) ^ 2 ≤
        ∑ u : V, ((N_H u).card : ℝ) ∧
      (∀ a b : V, b ∈ N_H a → ‖θ b - (θ a + quarterTurn 2)‖ ≤ r_H) := by
  classical
  let n : ℝ := Fintype.card V
  let D : Finset (V × V) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
  obtain ⟨hD_card, hDu_card, hD_cFunc⟩ := complement_pair_counts G θ
  change (D.card : ℝ) = ∑ u : V, ∑ v : V, (1 - loopAdjWeight G u v) at hD_card
  change ∀ u : V, ((Finset.univ.filter (fun v : V ↦ (u, v) ∈ D)).card : ℝ) =
      ∑ v : V, (1 - loopAdjWeight G u v) at hDu_card
  change ∑ p ∈ D, cFunc (θ p.1 - θ p.2) =
      ∑ u : V, ∑ v : V, (1 - adjWeight G u v) * cFunc (θ u - θ v) at hD_cFunc
  have hDu_ub : ∀ u : V,
      ((Finset.univ.filter (fun v : V ↦ (u, v) ∈ D)).card : ℝ) ≤ (1 / 4 + η) * n := by
    intro u
    rw [hDu_card u]
    have hle := sum_one_sub_loopAdjWeight_le G hμ u
    linarith only [hle]
  have hD_ub : (D.card : ℝ) ≤ (1 / 4 + η) * n ^ 2 := by
    rw [hD_card]
    have hrow : ∀ u : V, ∑ v : V, (1 - loopAdjWeight G u v) ≤ (1 / 4 + η) * n := by
      intro u
      rw [← hDu_card u]
      exact hDu_ub u
    calc ∑ u : V, ∑ v : V, (1 - loopAdjWeight G u v)
        ≤ ∑ _u : V, (1 / 4 + η) * n := Finset.sum_le_sum fun u _ ↦ hrow u
      _ = (1 / 4 + η) * n ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp [n]
          ring
  have hD_sum_ub : ∑ p ∈ D, cFunc (θ p.1 - θ p.2) ≤ (-1 / 2 + η ^ 2) * n ^ 2 := by
    rw [hD_cFunc]
    have hglob := global_complement_c_sum_ub hmin
    have hρ₁_sq : ‖orderParam1 θ‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hρ₁.le 2
    have hρ₂_sq : 0 ≤ ‖orderParam2 θ‖ ^ 2 := sq_nonneg _
    have hcoef : -1 + 2 * ‖orderParam1 θ‖ ^ 2 - ‖orderParam2 θ‖ ^ 2 ≤ -1 + 2 * η ^ 2 := by
      linarith only [hρ₁_sq, hρ₂_sq]
    have hhalf_nonneg : 0 ≤ (n ^ 2 / 2 : ℝ) := by positivity
    calc ∑ u : V, ∑ v : V, (1 - adjWeight G u v) * cFunc (θ u - θ v)
        ≤ (n ^ 2 / 2) * (-1 + 2 * ‖orderParam1 θ‖ ^ 2 - ‖orderParam2 θ‖ ^ 2) := hglob
      _ ≤ (n ^ 2 / 2) * (-1 + 2 * η ^ 2) := mul_le_mul_of_nonneg_left hcoef hhalf_nonneg
      _ = (-1 / 2 + η ^ 2) * n ^ 2 := by ring
  have hD_lb : (1 / 4 - η ^ 2 / 2) * n ^ 2 ≤ (D.card : ℝ) := by
    have hge : -(2 : ℝ) * (D.card : ℝ) ≤ ∑ p ∈ D, cFunc (θ p.1 - θ p.2) := by
      calc -(2 : ℝ) * (D.card : ℝ)
          = ∑ _p ∈ D, (-2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ D, cFunc (θ p.1 - θ p.2) :=
            Finset.sum_le_sum fun p _ ↦ cFunc_ge_neg_two _
    linarith only [hge, hD_sum_ub]
  have hD_add_two_ub : ∑ p ∈ D, (cFunc (θ p.1 - θ p.2) + 2) ≤ 3 * η * n ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hη_sq : η ^ 2 ≤ η := by nlinarith only [hη_pos, hη_le_12]
    have hmul_sq : η ^ 2 * n ^ 2 ≤ η * n ^ 2 :=
      mul_le_mul_of_nonneg_right hη_sq (sq_nonneg n)
    linarith only [hD_sum_ub, hD_ub, hmul_sq]
  let H_pairs : Finset (V × V) := D.filter (fun p ↦ cFunc (θ p.1 - θ p.2) + 2 ≤ δ_H)
  have hH_sub : H_pairs ⊆ D := Finset.filter_subset _ _
  have hDsdiff_ub : ((D \ H_pairs).card : ℝ) ≤ (3 * σ / 128) * n ^ 2 := by
    have hmarkov : δ_H * ((D \ H_pairs).card : ℝ) ≤
        ∑ p ∈ D \ H_pairs, (cFunc (θ p.1 - θ p.2) + 2) := by
      calc δ_H * ((D \ H_pairs).card : ℝ)
          = ∑ _p ∈ D \ H_pairs, δ_H := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ D \ H_pairs, (cFunc (θ p.1 - θ p.2) + 2) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [Finset.mem_sdiff] at hp
            by_contra hlt
            push Not at hlt
            exact hp.2 (Finset.mem_filter.mpr ⟨hp.1, hlt.le⟩)
    have hle_D : ∑ p ∈ D \ H_pairs, (cFunc (θ p.1 - θ p.2) + 2) ≤
        ∑ p ∈ D, (cFunc (θ p.1 - θ p.2) + 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ ↦
        by linarith only [cFunc_ge_neg_two (θ p.1 - θ p.2)]
    have hη_bound : 3 * η * n ^ 2 ≤ δ_H * ((3 * σ / 128) * n ^ 2) := by
      have h3 : 3 * η ≤ δ_H * (3 * σ / 128) := by
        calc 3 * η ≤ 3 * (σ * δ_H / 128) := by linarith only [hη_le_σδH]
          _ = δ_H * (3 * σ / 128) := by ring
      calc 3 * η * n ^ 2 ≤ δ_H * (3 * σ / 128) * n ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (sq_nonneg n)
        _ = δ_H * ((3 * σ / 128) * n ^ 2) := by ring
    exact le_of_mul_le_mul_left (hmarkov.trans (hle_D.trans (hD_add_two_ub.trans hη_bound)))
      hδ_H_pos
  have hH_lb : (1 / 4 - η ^ 2 / 2 - 3 * σ / 128) * n ^ 2 ≤ (H_pairs.card : ℝ) := by
    have hcard_eq : ((D \ H_pairs).card : ℝ) + (H_pairs.card : ℝ) = (D.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hH_sub
    have h1 : (1 / 4 - η ^ 2 / 2) * n ^ 2 - (3 * σ / 128) * n ^ 2 ≤
        (D.card : ℝ) - ((D \ H_pairs).card : ℝ) := sub_le_sub hD_lb hDsdiff_ub
    linarith only [hcard_eq, h1]
  refine ⟨fun u ↦ Finset.univ.filter (fun v ↦ (u, v) ∈ H_pairs), ?_, ?_, ?_⟩
  · intro u
    have hsub : Finset.univ.filter (fun v : V ↦ (u, v) ∈ H_pairs) ⊆
        Finset.univ.filter (fun v : V ↦ (u, v) ∈ D) := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, hH_sub hv.2⟩
    have hcard_le : ((Finset.univ.filter (fun v : V ↦ (u, v) ∈ H_pairs)).card : ℝ) ≤
        ((Finset.univ.filter (fun v : V ↦ (u, v) ∈ D)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard_le.trans (hDu_ub u)
  · rw [sum_card_filter_snd H_pairs]
    exact hH_lb
  · intro a b hb
    have hpair : (a, b) ∈ H_pairs := (Finset.mem_filter.mp hb).2
    have hcf : cFunc (θ a - θ b) + 2 ≤ (2 / Real.pi ^ 2) * r_H ^ 2 := by
      rw [← hδ_H_def]
      exact (Finset.mem_filter.mp hpair).2
    exact angle_dist_pi_le_of_cFunc_add_two_le hr_H_pos.le hcf

private lemma exists_good_antipodal_pair {V : Type*} [Fintype V] [Nonempty V]
    (N_H : V → Finset V) {σ η : ℝ}
    (hσ_pos : 0 < σ) (hσ_le_32 : σ ≤ 1 / 32)
    (hη_pos : 0 < η) (hη_le_12 : η ≤ 1 / 12) (hη_le_σ : η ≤ σ / 32)
    (hNH_ub : ∀ u : V, ((N_H u).card : ℝ) ≤ (1 / 4 + η) * (Fintype.card V : ℝ))
    (hNH_sum : (1 / 4 - η ^ 2 / 2 - 3 * σ / 128) * (Fintype.card V : ℝ) ^ 2 ≤
      ∑ u : V, ((N_H u).card : ℝ)) :
    ∃ (Bad : Finset V) (u v : V),
      (Bad.card : ℝ) ≤ (3 / 32) * (Fintype.card V : ℝ) ∧
      (Bad.card : ℝ) < (1 / 4 - σ) * (Fintype.card V : ℝ) ∧
      (∀ x : V, x ∉ Bad → (1 / 4 - σ) * (Fintype.card V : ℝ) ≤ ((N_H x).card : ℝ)) ∧
      u ∉ Bad ∧ v ∉ Bad ∧ v ∈ N_H u := by
  classical
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let Bad : Finset V := Finset.univ.filter (fun u ↦ ((N_H u).card : ℝ) < (1 / 4 - σ) * n)
  have hBad_ub : (Bad.card : ℝ) ≤ (3 / 32) * n := by
    have hsplit : ∑ u ∈ Finset.univ \ Bad, ((N_H u).card : ℝ) +
        ∑ u ∈ Bad, ((N_H u).card : ℝ) = ∑ u : V, ((N_H u).card : ℝ) :=
      Finset.sum_sdiff (Finset.subset_univ Bad)
    have hbad_sum : ∑ u ∈ Bad, ((N_H u).card : ℝ) ≤ (Bad.card : ℝ) * ((1 / 4 - σ) * n) := by
      calc ∑ u ∈ Bad, ((N_H u).card : ℝ)
          ≤ ∑ _u ∈ Bad, ((1 / 4 - σ) * n) :=
            Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2.le
        _ = (Bad.card : ℝ) * ((1 / 4 - σ) * n) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hgood_sum : ∑ u ∈ Finset.univ \ Bad, ((N_H u).card : ℝ) ≤
        (n - (Bad.card : ℝ)) * ((1 / 4 + η) * n) := by
      have hcard_sdiff : ((Finset.univ \ Bad).card : ℝ) = n - (Bad.card : ℝ) := by
        have hnat : ((Finset.univ \ Bad).card : ℝ) + (Bad.card : ℝ) = n := by
          dsimp [n]
          exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bad)
        linarith only [hnat]
      calc ∑ u ∈ Finset.univ \ Bad, ((N_H u).card : ℝ)
          ≤ ∑ _u ∈ Finset.univ \ Bad, ((1 / 4 + η) * n) :=
            Finset.sum_le_sum fun u _ ↦ hNH_ub u
        _ = ((Finset.univ \ Bad).card : ℝ) * ((1 / 4 + η) * n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (n - (Bad.card : ℝ)) * ((1 / 4 + η) * n) := by rw [hcard_sdiff]
    have hsum_ub : ∑ u : V, ((N_H u).card : ℝ) ≤
        (1 / 4 + η) * n ^ 2 - (σ + η) * n * (Bad.card : ℝ) := by
      have hlin : (n - (Bad.card : ℝ)) * ((1 / 4 + η) * n) +
          (Bad.card : ℝ) * ((1 / 4 - σ) * n) =
          (1 / 4 + η) * n ^ 2 - (σ + η) * n * (Bad.card : ℝ) := by ring
      linarith only [hsplit, hbad_sum, hgood_sum, hlin]
    have hmul_le : (σ + η) * n * (Bad.card : ℝ) ≤ (η + η ^ 2 / 2 + 3 * σ / 128) * n ^ 2 := by
      have hsub := le_trans hNH_sum hsum_ub
      have h1 : (1 / 4 - η ^ 2 / 2 - 3 * σ / 128) * n ^ 2 =
          (1 / 4) * n ^ 2 - (η ^ 2 / 2 + 3 * σ / 128) * n ^ 2 := by ring
      have h2 : (1 / 4 + η) * n ^ 2 = (1 / 4) * n ^ 2 + η * n ^ 2 := by ring
      linarith only [hsub, h1, h2]
    have hη_small : η + η ^ 2 / 2 + 3 * σ / 128 ≤ (3 / 32) * (σ + η) := by
      have hη2 : η ^ 2 / 2 ≤ η / 2 := by nlinarith only [hη_pos, hη_le_12]
      have h32 : (3 / 2 : ℝ) * η ≤ (3 / 64 : ℝ) * σ := by linarith only [hη_le_σ]
      linarith only [hη2, h32, hη_pos, hσ_pos]
    have hprod_le : (σ + η) * n * (Bad.card : ℝ) ≤ (σ + η) * n * ((3 / 32) * n) := by
      calc (σ + η) * n * (Bad.card : ℝ)
          ≤ (η + η ^ 2 / 2 + 3 * σ / 128) * n ^ 2 := hmul_le
        _ ≤ ((3 / 32) * (σ + η)) * n ^ 2 :=
            mul_le_mul_of_nonneg_right hη_small (sq_nonneg n)
        _ = (σ + η) * n * ((3 / 32) * n) := by ring
    exact le_of_mul_le_mul_left hprod_le (by positivity)
  have hBad_lt_good : (Bad.card : ℝ) < (1 / 4 - σ) * n := by
    have h1 : (3 / 32 : ℝ) * n < (7 / 32 : ℝ) * n := by nlinarith only [hn_pos]
    have h2 : (7 / 32 : ℝ) * n ≤ (1 / 4 - σ) * n :=
      mul_le_mul_of_nonneg_right (by linarith only [hσ_le_32]) hn_pos.le
    linarith only [hBad_ub, h1, h2]
  have hnot_bad_lb : ∀ x : V, x ∉ Bad → (1 / 4 - σ) * n ≤ ((N_H x).card : ℝ) := by
    intro x hx
    by_contra hlt
    push Not at hlt
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
  have hGood_nonempty : (Finset.univ \ Bad).Nonempty := by
    apply exists_mem_sdiff_of_card_lt
    have hlt_r : (Bad.card : ℝ) < ((Finset.univ : Finset V).card : ℝ) := by
      rw [Finset.card_univ]
      change (Bad.card : ℝ) < n
      linarith only [hBad_ub, hn_pos]
    exact_mod_cast hlt_r
  obtain ⟨u, hu_mem⟩ := hGood_nonempty
  have hu_good : u ∉ Bad := (Finset.mem_sdiff.mp hu_mem).2
  have hNu_lb : (1 / 4 - σ) * n ≤ ((N_H u).card : ℝ) := hnot_bad_lb u hu_good
  have hNu_good_nonempty : (N_H u \ Bad).Nonempty := by
    apply exists_mem_sdiff_of_card_lt
    exact_mod_cast hBad_lt_good.trans_le hNu_lb
  obtain ⟨v, hv_mem⟩ := hNu_good_nonempty
  exact ⟨Bad, u, v, hBad_ub, hBad_lt_good, hnot_bad_lb, hu_good,
    (Finset.mem_sdiff.mp hv_mem).2, (Finset.mem_sdiff.mp hv_mem).1⟩

private lemma zmod4_cases (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

private lemma clustering_part_1_core {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (θ : V → Real.Angle)
    {ε ε₀ r_R δ_R σ r_H δ_H η : ℝ}
    (hε₀_le_ε : ε₀ ≤ ε) (hε₀_le_pi : ε₀ ≤ Real.pi / 16)
    (hr_R_def : r_R = ε₀ / 2) (hδ_R_pos : 0 < δ_R) (hδ_R_def : δ_R = (2 / Real.pi ^ 2) * r_R ^ 2)
    (hσ_pos : 0 < σ) (hσ_le_ε₀ : σ ≤ ε₀ / 4) (hσ_le_32 : σ ≤ 1 / 32) (hσ_le_δR : σ ≤ δ_R / 64)
    (hr_H_pos : 0 < r_H) (hr_H_le_ε₀ : r_H ≤ ε₀ / 4) (hr_H_sq : r_H ^ 2 ≤ δ_R / 256)
    (hδ_H_pos : 0 < δ_H) (hδ_H_def : δ_H = (2 / Real.pi ^ 2) * r_H ^ 2)
    (hη_pos : 0 < η) (hη_le_12 : η ≤ 1 / 12) (hη_le_σ : η ≤ σ / 32)
    (hη_le_δR : η ≤ δ_R / 64) (hη_le_σδH : η ≤ σ * δ_H / 128)
    (hμ : 3 / 4 - η ≤ connectivity G) (hmin : IsLocalMin (kuramotoEnergy G) θ)
    (hρ₁ : ‖orderParam1 θ‖ < η) (hρ₂ : ‖orderParam2 θ‖ < η) :
    ∃ (θ₀ : Real.Angle) (S : ZMod 4 → Finset V),
      (∀ j k : ZMod 4, j ≠ k → Disjoint (S j) (S k)) ∧
      (∀ j : ZMod 4, (1 / 4 - ε) * (Fintype.card V : ℝ) ≤ (S j).card ∧
        ∀ v ∈ S j, ‖θ v - (θ₀ + quarterTurn j)‖ ≤ ε) := by
  classical
  have hconn_pos : 0 < connectivity G := by linarith only [hη_le_12, hμ]
  have : Nonempty V := nonempty_of_connectivity_pos G hconn_pos
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨N_H, hNH_ub, hNH_sum, hH_close⟩ := exists_antipodal_subpairs G θ hr_H_pos
    hδ_H_pos hδ_H_def hη_pos hη_le_12 hη_le_σδH hμ hmin hρ₁
  obtain ⟨Bad, u, v, hBad_ub, hBad_lt_good, hnot_bad_lb, hu_good, hv_good, hv_NH⟩ :=
    exists_good_antipodal_pair N_H hσ_pos hσ_le_32 hη_pos hη_le_12 hη_le_σ hNH_ub hNH_sum
  change (Bad.card : ℝ) ≤ (3 / 32) * n at hBad_ub
  change (Bad.card : ℝ) < (1 / 4 - σ) * n at hBad_lt_good
  have hNu_lb : (1 / 4 - σ) * n ≤ ((N_H u).card : ℝ) := hnot_bad_lb u hu_good
  have hNv_lb : (1 / 4 - σ) * n ≤ ((N_H v).card : ℝ) := hnot_bad_lb v hv_good
  let θ₀ : Real.Angle := θ u
  let S₀ : Finset V := N_H v
  let S₂ : Finset V := N_H u
  have hS₀_card_lb : (1 / 4 - σ) * n ≤ (S₀.card : ℝ) := hNv_lb
  have hS₂_card_lb : (1 / 4 - σ) * n ≤ (S₂.card : ℝ) := hNu_lb
  have hS₀_card_ub : (S₀.card : ℝ) ≤ (1 / 4 + η) * n := hNH_ub v
  have hS₂_card_ub : (S₂.card : ℝ) ≤ (1 / 4 + η) * n := hNH_ub u
  have hS₂_close : ∀ x ∈ S₂, ‖θ x - (θ₀ + quarterTurn 2)‖ ≤ r_H :=
    fun x hx ↦ hH_close u x hx
  have hv_close : ‖θ v - (θ₀ + quarterTurn 2)‖ ≤ r_H := hS₂_close v hv_NH
  have hS₀_close : ∀ x ∈ S₀, ‖θ x - (θ₀ + quarterTurn 0)‖ ≤ 2 * r_H := by
    intro x hx
    have hx1 : ‖θ x - (θ v + quarterTurn 2)‖ ≤ r_H := hH_close v x hx
    have h22 : quarterTurn 2 + quarterTurn 2 = quarterTurn 0 := by
      rw [← map_add]
      congr 1
    have hdecomp : θ x - (θ₀ + quarterTurn 0) =
        (θ x - (θ v + quarterTurn 2)) + (θ v - (θ₀ + quarterTurn 2)) := by
      rw [← h22]
      abel
    rw [hdecomp]
    exact (norm_add_le _ _).trans (by linarith only [hx1, hv_close])
  have hS₀₂_disj : Disjoint S₀ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₂
    have h0 := hS₀_close x hx₀
    have h2 := hS₂_close x hx₂
    have hsep := norm_quarterTurn_sub (by decide : (0 : ZMod 4) ≠ 2)
    have htri : ‖quarterTurn 0 - quarterTurn 2‖ ≤
        ‖θ x - (θ₀ + quarterTurn 0)‖ + ‖θ x - (θ₀ + quarterTurn 2)‖ := by
      have hrew : quarterTurn 0 - quarterTurn 2 =
          (θ x - (θ₀ + quarterTurn 2)) - (θ x - (θ₀ + quarterTurn 0)) := by abel
      rw [hrew]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    have h3r : 3 * r_H < Real.pi / 2 := by linarith only [hr_H_le_ε₀, hε₀_le_pi, Real.pi_pos]
    linarith only [h0, h2, hsep, htri, h3r]
  let R : Finset V := Finset.univ \ (S₀ ∪ S₂)
  have hS₀₂_card : ((S₀ ∪ S₂).card : ℝ) = (S₀.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hS₀₂_disj
  have hS₀₂_lb : (1 / 2 - 2 * σ) * n ≤ ((S₀ ∪ S₂).card : ℝ) := by
    linarith only [hS₀₂_card, hS₀_card_lb, hS₂_card_lb]
  have hS₀₂_ub : ((S₀ ∪ S₂).card : ℝ) ≤ (1 / 2 + 2 * η) * n := by
    linarith only [hS₀₂_card, hS₀_card_ub, hS₂_card_ub]
  have hR_card : (R.card : ℝ) = n - ((S₀ ∪ S₂).card : ℝ) := by
    have hnat : (R.card : ℝ) + ((S₀ ∪ S₂).card : ℝ) = n := by
      dsimp [n]
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S₀ ∪ S₂))
    linarith only [hnat]
  have hR_lb : (1 / 2 - 2 * η) * n ≤ (R.card : ℝ) := by linarith only [hR_card, hS₀₂_ub]
  have hrH_le_one : 2 * r_H ≤ 1 := by
    have h1 : 2 * r_H ≤ 2 * (Real.pi / 16 / 4) := by linarith only [hr_H_le_ε₀, hε₀_le_pi]
    linarith only [h1, Real.pi_lt_four]
  have hS₀₂_cos_lb : (1 - 4 * σ - 4 * r_H ^ 2) * n ≤
      ∑ x ∈ S₀ ∪ S₂, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) := by
    have hpt : ∀ x ∈ S₀ ∪ S₂,
        2 * (1 - 4 * r_H ^ 2) ≤ 1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀)) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx₀ | hx₂
      · have hdist : ‖θ x - θ₀‖ ≤ 2 * r_H := by
          have h0 := hS₀_close x hx₀
          rwa [quarterTurn_zero, add_zero] at h0
        have hlow := one_add_cos_two_nsmul_ge_of_norm_le (θ x - θ₀) hdist hrH_le_one
        linarith only [hlow]
      · have hdist : ‖θ x - (θ₀ + quarterTurn 2)‖ ≤ 2 * r_H :=
          (hS₂_close x hx₂).trans (by linarith only [hr_H_pos])
        have hlow := one_add_cos_two_nsmul_ge_of_norm_le (θ x - (θ₀ + quarterTurn 2))
          hdist hrH_le_one
        have h2eq : (2 : ℕ) • (θ x - (θ₀ + quarterTurn 2)) = (2 : ℕ) • (θ x - θ₀) := by
          rw [show θ x - (θ₀ + quarterTurn 2) = (θ x - θ₀) - quarterTurn 2 by abel,
            smul_sub, quarterTurn_two, Real.Angle.two_nsmul_coe_pi, sub_zero]
        rw [h2eq] at hlow
        linarith only [hlow]
    have hsum : ((S₀ ∪ S₂).card : ℝ) * (2 * (1 - 4 * r_H ^ 2)) ≤
        ∑ x ∈ S₀ ∪ S₂, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) := by
      calc ((S₀ ∪ S₂).card : ℝ) * (2 * (1 - 4 * r_H ^ 2))
          = ∑ _x ∈ S₀ ∪ S₂, (2 * (1 - 4 * r_H ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S₀ ∪ S₂, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) :=
            Finset.sum_le_sum hpt
    have hnonneg_fac : 0 ≤ 1 - 4 * r_H ^ 2 := by nlinarith only [hrH_le_one, hr_H_pos]
    have hprod : (1 - 4 * σ - 4 * r_H ^ 2) * n ≤
        ((S₀ ∪ S₂).card : ℝ) * (2 * (1 - 4 * r_H ^ 2)) := by
      calc (1 - 4 * σ - 4 * r_H ^ 2) * n
          ≤ (1 - 4 * σ - 4 * r_H ^ 2 + 16 * σ * r_H ^ 2) * n := by
            have h16 : 0 ≤ 16 * σ * r_H ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_right (by linarith only [h16]) hn_pos.le
        _ = ((1 / 2 - 2 * σ) * n) * (2 * (1 - 4 * r_H ^ 2)) := by ring
        _ ≤ ((S₀ ∪ S₂).card : ℝ) * (2 * (1 - 4 * r_H ^ 2)) :=
            mul_le_mul_of_nonneg_right hS₀₂_lb (by linarith only [hnonneg_fac])
    exact hprod.trans hsum
  have hR_sum_ub : ∑ x ∈ R, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) ≤
      (3 / 32) * δ_R * n := by
    have hsplit : ∑ x ∈ R, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) +
        ∑ x ∈ S₀ ∪ S₂, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) =
        ∑ x : V, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) :=
      Finset.sum_sdiff (Finset.subset_univ (S₀ ∪ S₂))
    have htot := sum_one_add_cos_two_nsmul_le θ θ₀ hρ₂.le
    change ∑ x : V, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) ≤ (1 + η) * n at htot
    have hdiff : ∑ x ∈ R, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) ≤
        (η + 4 * σ + 4 * r_H ^ 2) * n := by
      linarith only [hsplit, htot, hS₀₂_cos_lb]
    have hcoef : η + 4 * σ + 4 * r_H ^ 2 ≤ (3 / 32) * δ_R := by
      linarith only [hη_le_δR, hσ_le_δR, hr_H_sq]
    exact hdiff.trans (mul_le_mul_of_nonneg_right hcoef hn_pos.le)
  let BadR : Finset V :=
    R.filter (fun x ↦ δ_R < 1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀)))
  have hBadR_ub : (BadR.card : ℝ) ≤ (3 / 32) * n := by
    have hmarkov : δ_R * (BadR.card : ℝ) ≤
        ∑ x ∈ BadR, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) := by
      calc δ_R * (BadR.card : ℝ)
          = ∑ _x ∈ BadR, δ_R := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ x ∈ BadR, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) :=
            Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.le
    have hsub : ∑ x ∈ BadR, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) ≤
        ∑ x ∈ R, (1 + Real.Angle.cos ((2 : ℕ) • (θ x - θ₀))) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦ ?_
      have hcos_lb : -1 ≤ Real.Angle.cos ((2 : ℕ) • (θ x - θ₀)) := by
        rw [← Real.Angle.cos_toReal]
        exact Real.neg_one_le_cos _
      linarith only [hcos_lb]
    have hprod : δ_R * (BadR.card : ℝ) ≤ δ_R * ((3 / 32) * n) := by
      calc δ_R * (BadR.card : ℝ)
          ≤ (3 / 32) * δ_R * n := hmarkov.trans (hsub.trans hR_sum_ub)
        _ = δ_R * ((3 / 32) * n) := by ring
    exact le_of_mul_le_mul_left hprod hδ_R_pos
  have hR_good_nonempty : (R \ (Bad ∪ BadR)).Nonempty := by
    apply exists_mem_sdiff_of_card_lt
    have hunion : ((Bad ∪ BadR).card : ℝ) ≤ (Bad.card : ℝ) + (BadR.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Bad BadR
    have hηn : η * n ≤ (1 / 12) * n := mul_le_mul_of_nonneg_right hη_le_12 hn_pos.le
    have hlt_r : ((Bad ∪ BadR).card : ℝ) < (R.card : ℝ) := by
      linarith only [hunion, hBad_ub, hBadR_ub, hR_lb, hηn, hn_pos]
    exact_mod_cast hlt_r
  obtain ⟨u', hu'_mem⟩ := hR_good_nonempty
  have hu'_R : u' ∈ R := (Finset.mem_sdiff.mp hu'_mem).1
  have hu'_not_union : u' ∉ Bad ∪ BadR := (Finset.mem_sdiff.mp hu'_mem).2
  have hu'_not_Bad : u' ∉ Bad := fun h ↦ hu'_not_union (Finset.mem_union_left _ h)
  have hu'_not_BadR : u' ∉ BadR := fun h ↦ hu'_not_union (Finset.mem_union_right _ h)
  have hNu'_lb : (1 / 4 - σ) * n ≤ ((N_H u').card : ℝ) := hnot_bad_lb u' hu'_not_Bad
  have hNu'_good_nonempty : (N_H u' \ Bad).Nonempty := by
    apply exists_mem_sdiff_of_card_lt
    exact_mod_cast hBad_lt_good.trans_le hNu'_lb
  obtain ⟨v', hv'_mem⟩ := hNu'_good_nonempty
  have hv'_NH : v' ∈ N_H u' := (Finset.mem_sdiff.mp hv'_mem).1
  have hv'_not_Bad : v' ∉ Bad := (Finset.mem_sdiff.mp hv'_mem).2
  have hNv'_lb : (1 / 4 - σ) * n ≤ ((N_H v').card : ℝ) := hnot_bad_lb v' hv'_not_Bad
  have hu'_cos_le : 1 + Real.Angle.cos ((2 : ℕ) • (θ u' - θ₀)) ≤ δ_R := by
    by_contra hlt
    push Not at hlt
    exact hu'_not_BadR (Finset.mem_filter.mpr ⟨hu'_R, hlt⟩)
  have hu'_min_sq :
      min (‖θ u' - θ₀ - quarterTurn 1‖ ^ 2) (‖θ u' - θ₀ - quarterTurn 3‖ ^ 2) ≤ (r_R / 2) ^ 2 := by
    have h1 := (one_add_cos_two_nsmul_ge_sq (θ u' - θ₀)).trans hu'_cos_le
    have h2 : (8 / Real.pi ^ 2) *
        min (‖θ u' - θ₀ - quarterTurn 1‖ ^ 2) (‖θ u' - θ₀ - quarterTurn 3‖ ^ 2) ≤
        (8 / Real.pi ^ 2) * (r_R / 2) ^ 2 := by
      calc (8 / Real.pi ^ 2) *
            min (‖θ u' - θ₀ - quarterTurn 1‖ ^ 2) (‖θ u' - θ₀ - quarterTurn 3‖ ^ 2)
          ≤ δ_R := h1
        _ = (8 / Real.pi ^ 2) * (r_R / 2) ^ 2 := by rw [hδ_R_def]; ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hrR_nonneg : 0 ≤ r_R / 2 := by linarith only [hr_R_def, hr_H_pos, hr_H_le_ε₀]
  have hu'_cases : ‖θ u' - (θ₀ + quarterTurn 1)‖ ≤ r_R / 2 ∨
      ‖θ u' - (θ₀ + quarterTurn 3)‖ ≤ r_R / 2 := by
    rcases le_total (‖θ u' - θ₀ - quarterTurn 1‖ ^ 2) (‖θ u' - θ₀ - quarterTurn 3‖ ^ 2) with
        h | h
    · left
      rw [min_eq_left h] at hu'_min_sq
      have heq : θ u' - (θ₀ + quarterTurn 1) = θ u' - θ₀ - quarterTurn 1 := by abel
      rw [heq]
      nlinarith only [hu'_min_sq, hrR_nonneg, norm_nonneg (θ u' - θ₀ - quarterTurn 1)]
    · right
      rw [min_eq_right h] at hu'_min_sq
      have heq : θ u' - (θ₀ + quarterTurn 3) = θ u' - θ₀ - quarterTurn 3 := by abel
      rw [heq]
      nlinarith only [hu'_min_sq, hrR_nonneg, norm_nonneg (θ u' - θ₀ - quarterTurn 3)]
  let S₁ : Finset V :=
    if ‖θ u' - (θ₀ + quarterTurn 1)‖ ≤ r_R / 2 then N_H v' else N_H u'
  let S₃ : Finset V :=
    if ‖θ u' - (θ₀ + quarterTurn 1)‖ ≤ r_R / 2 then N_H u' else N_H v'
  let S : ZMod 4 → Finset V := fun j ↦
    if j = 0 then S₀ else if j = 1 then S₁ else if j = 2 then S₂ else S₃
  have hS0 : S 0 = S₀ := rfl
  have hS1 : S 1 = S₁ := by
    dsimp [S]
    rw [ite_eq_right (by decide : (1 : ZMod 4) ≠ 0)]
  have hS2 : S 2 = S₂ := by
    dsimp [S]
    rw [ite_eq_right (by decide : (2 : ZMod 4) ≠ 0),
      ite_eq_right (by decide : (2 : ZMod 4) ≠ 1)]
  have hS3 : S 3 = S₃ := by
    dsimp [S]
    rw [ite_eq_right (by decide : (3 : ZMod 4) ≠ 0),
      ite_eq_right (by decide : (3 : ZMod 4) ≠ 1),
      ite_eq_right (by decide : (3 : ZMod 4) ≠ 2)]
  have hS_close_eps0 : ∀ j : ZMod 4, ∀ w ∈ S j, ‖θ w - (θ₀ + quarterTurn j)‖ ≤ (3 / 4) * ε₀ := by
    have hstep : ∀ {j₀ : ZMod 4}, ‖θ u' - (θ₀ + quarterTurn j₀)‖ ≤ r_R / 2 →
        (∀ w ∈ N_H u', ‖θ w - (θ₀ + quarterTurn (j₀ + 2))‖ ≤ r_R / 2 + r_H) ∧
        (∀ w ∈ N_H v', ‖θ w - (θ₀ + quarterTurn j₀)‖ ≤ r_R / 2 + 2 * r_H) := by
      intro j₀ hu'_dist
      have hNu'_c : ∀ w ∈ N_H u', ‖θ w - (θ₀ + quarterTurn (j₀ + 2))‖ ≤ r_R / 2 + r_H := by
        intro w hw
        have hw1 := hH_close u' w hw
        have hdec : θ w - (θ₀ + quarterTurn (j₀ + 2)) =
            (θ w - (θ u' + quarterTurn 2)) + (θ u' - (θ₀ + quarterTurn j₀)) := by
          rw [map_add]
          abel
        rw [hdec]
        exact (norm_add_le _ _).trans (by linarith only [hw1, hu'_dist])
      have hv'_c := hNu'_c v' hv'_NH
      have hNv'_c : ∀ w ∈ N_H v', ‖θ w - (θ₀ + quarterTurn j₀)‖ ≤ r_R / 2 + 2 * r_H := by
        intro w hw
        have hw1 := hH_close v' w hw
        have h22 : quarterTurn j₀ = quarterTurn (j₀ + 2) + quarterTurn 2 := by
          rw [← map_add]
          congr 1
          have h4 : (4 : ZMod 4) = 0 := rfl
          calc j₀ = j₀ + 4 := by rw [h4, add_zero]
            _ = j₀ + 2 + 2 := by ring
        have hdec : θ w - (θ₀ + quarterTurn j₀) =
            (θ w - (θ v' + quarterTurn 2)) + (θ v' - (θ₀ + quarterTurn (j₀ + 2))) := by
          nth_rw 1 [h22]
          abel
        rw [hdec]
        exact (norm_add_le _ _).trans (by linarith only [hw1, hv'_c])
      exact ⟨hNu'_c, hNv'_c⟩
    intro j w hw
    rcases zmod4_cases j with rfl | rfl | rfl | rfl
    · rw [hS0] at hw
      exact (hS₀_close w hw).trans (by linarith only [hr_H_le_ε₀, hr_H_pos])
    · rw [hS1] at hw
      by_cases h1 : ‖θ u' - (θ₀ + quarterTurn 1)‖ ≤ r_R / 2
      · rw [show S₁ = N_H v' from ite_eq_left h1] at hw
        have hres := (hstep h1).2 w hw
        linarith only [hres, hr_R_def, hr_H_le_ε₀]
      · rw [show S₁ = N_H u' from ite_eq_right h1] at hw
        have h3 : ‖θ u' - (θ₀ + quarterTurn 3)‖ ≤ r_R / 2 := hu'_cases.resolve_left h1
        have h32 : (3 : ZMod 4) + 2 = 1 := by decide
        have hres := (hstep h3).1 w hw
        rw [h32] at hres
        linarith only [hres, hr_R_def, hr_H_le_ε₀, hr_H_pos]
    · rw [hS2] at hw
      exact (hS₂_close w hw).trans (by linarith only [hr_H_le_ε₀, hr_H_pos])
    · rw [hS3] at hw
      by_cases h1 : ‖θ u' - (θ₀ + quarterTurn 1)‖ ≤ r_R / 2
      · rw [show S₃ = N_H u' from ite_eq_left h1] at hw
        have h12 : (1 : ZMod 4) + 2 = 3 := by decide
        have hres := (hstep h1).1 w hw
        rw [h12] at hres
        linarith only [hres, hr_R_def, hr_H_le_ε₀, hr_H_pos]
      · rw [show S₃ = N_H v' from ite_eq_right h1] at hw
        have h3 : ‖θ u' - (θ₀ + quarterTurn 3)‖ ≤ r_R / 2 := hu'_cases.resolve_left h1
        have hres := (hstep h3).2 w hw
        linarith only [hres, hr_R_def, hr_H_le_ε₀]
  refine ⟨θ₀, S, ?_, ?_⟩
  · intro j k hjk
    rw [Finset.disjoint_left]
    intro w hwj hwk
    have hdj := hS_close_eps0 j w hwj
    have hdk := hS_close_eps0 k w hwk
    have hsep := norm_quarterTurn_sub hjk
    have htri : ‖quarterTurn j - quarterTurn k‖ ≤
        ‖θ w - (θ₀ + quarterTurn j)‖ + ‖θ w - (θ₀ + quarterTurn k)‖ := by
      have hrew : quarterTurn j - quarterTurn k =
          (θ w - (θ₀ + quarterTurn k)) - (θ w - (θ₀ + quarterTurn j)) := by abel
      rw [hrew]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    have hsmall : (3 / 2 : ℝ) * ε₀ < Real.pi / 2 := by
      linarith only [hε₀_le_pi, Real.pi_pos]
    linarith only [hdj, hdk, hsep, htri, hsmall]
  · intro j
    constructor
    · have hσ_eps : (1 / 4 - ε) * n ≤ (1 / 4 - σ) * n :=
        mul_le_mul_of_nonneg_right (by linarith only [hσ_pos, hσ_le_ε₀, hε₀_le_ε]) hn_pos.le
      rcases zmod4_cases j with rfl | rfl | rfl | rfl
      · rw [hS0]
        exact hσ_eps.trans hS₀_card_lb
      · rw [hS1]
        by_cases h1 : ‖θ u' - (θ₀ + quarterTurn 1)‖ ≤ r_R / 2
        · rw [show S₁ = N_H v' from ite_eq_left h1]
          exact hσ_eps.trans hNv'_lb
        · rw [show S₁ = N_H u' from ite_eq_right h1]
          exact hσ_eps.trans hNu'_lb
      · rw [hS2]
        exact hσ_eps.trans hS₂_card_lb
      · rw [hS3]
        by_cases h1 : ‖θ u' - (θ₀ + quarterTurn 1)‖ ≤ r_R / 2
        · rw [show S₃ = N_H u' from ite_eq_left h1]
          exact hσ_eps.trans hNu'_lb
        · rw [show S₃ = N_H v' from ite_eq_right h1]
          exact hσ_eps.trans hNv'_lb
    · intro w hw
      have hε₀_nonneg : 0 ≤ ε₀ := by linarith only [hr_H_pos, hr_H_le_ε₀]
      exact (hS_close_eps0 j w hw).trans (by linarith only [hε₀_nonneg, hε₀_le_ε])

/-- Quantitative clustering lemma: local minima with connectivity near `3 / 4` and sufficiently
small order parameters `‖ρ₁‖`, `‖ρ₂‖` concentrate onto four disjoint quarter-turn clusters. -/
theorem clustering_part_1.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (θ : V → Real.Angle), 3 / 4 - η ≤ connectivity G → IsLocalMin (kuramotoEnergy G) θ →
        ‖orderParam1 θ‖ < η → ‖orderParam2 θ‖ < η →
        ∃ (θ₀ : Real.Angle) (S : ZMod 4 → Finset V),
          (∀ j k : ZMod 4, j ≠ k → Disjoint (S j) (S k)) ∧
          (∀ j : ZMod 4, (1 / 4 - ε) * (Fintype.card V : ℝ) ≤ (S j).card ∧
            ∀ v ∈ S j, ‖θ v - (θ₀ + quarterTurn j)‖ ≤ ε) := by
  let ε₀ : ℝ := min ε (Real.pi / 16)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by positivity)
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le_pi : ε₀ ≤ Real.pi / 16 := min_le_right _ _
  let r_R : ℝ := ε₀ / 2
  have hr_R_pos : 0 < r_R := half_pos hε₀_pos
  let δ_R : ℝ := (2 / Real.pi ^ 2) * r_R ^ 2
  have hδ_R_pos : 0 < δ_R := by positivity
  let σ : ℝ := min (ε₀ / 4) (min (1 / 32) (δ_R / 64))
  have hσ_pos : 0 < σ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hσ_le_ε₀ : σ ≤ ε₀ / 4 := min_le_left _ _
  have hσ_le_32 : σ ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ_le_δR : σ ≤ δ_R / 64 := (min_le_right _ _).trans (min_le_right _ _)
  let r_H : ℝ := min (ε₀ / 4) (Real.sqrt δ_R / 16)
  have hr_H_pos : 0 < r_H := lt_min (by positivity) (by positivity)
  have hr_H_le_ε₀ : r_H ≤ ε₀ / 4 := min_le_left _ _
  have hr_H_le_sqrt : r_H ≤ Real.sqrt δ_R / 16 := min_le_right _ _
  have hr_H_sq : r_H ^ 2 ≤ δ_R / 256 := by
    have h := pow_le_pow_left₀ hr_H_pos.le hr_H_le_sqrt 2
    rw [div_pow, Real.sq_sqrt hδ_R_pos.le] at h
    linarith
  let δ_H : ℝ := (2 / Real.pi ^ 2) * r_H ^ 2
  have hδ_H_pos : 0 < δ_H := by positivity
  let η : ℝ := min (1 / 12) (min (σ / 32) (min (δ_R / 64) (σ * δ_H / 128)))
  have hη_pos : 0 < η :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hη_le_12 : η ≤ 1 / 12 := min_le_left _ _
  have hη_le_σ : η ≤ σ / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_δR : η ≤ δ_R / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_le_σδH : η ≤ σ * δ_H / 128 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η, hη_pos, ?_⟩
  intro V _ G _ θ hμ hmin hρ₁ hρ₂
  exact clustering_part_1_core G θ hε₀_le_ε hε₀_le_pi rfl hδ_R_pos rfl hσ_pos hσ_le_ε₀
    hσ_le_32 hσ_le_δR hr_H_pos hr_H_le_ε₀ hr_H_sq hδ_H_pos rfl hη_pos hη_le_12 hη_le_σ
    hη_le_δR hη_le_σδH hμ hmin hρ₁ hρ₂

/-! ### Clustering definitions and API -/

section ClusteringDefs

variable {V : Type*} [Fintype V]

/-- The `j`-th quarter-turn cluster `B_j = {v : V | ‖θ v - quarterTurn j‖ ≤ h}`. -/
noncomputable def clusterSet (θ : V → Real.Angle) (h : ℝ) (j : ZMod 4) : Finset V :=
  @Finset.filter _ (fun v : V ↦ ‖θ v - quarterTurn j‖ ≤ h) (Classical.decPred _) Finset.univ

/-- The bulk set `B = ⋃ j, B_j` of vertices within distance `h` of some quarter turn. -/
noncomputable def bulkSet (θ : V → Real.Angle) (h : ℝ) : Finset V :=
  @Finset.filter _ (fun v : V ↦ ∃ j : ZMod 4, v ∈ clusterSet θ h j)
    (Classical.decPred _) Finset.univ

/-- The exceptional set `E = V \ B` of vertices outside all four clusters. -/
noncomputable def exceptionalSet (θ : V → Real.Angle) (h : ℝ) : Finset V :=
  @Finset.filter _ (fun v : V ↦ v ∉ bulkSet θ h) (Classical.decPred _) Finset.univ

theorem clusterSet_def (θ : V → Real.Angle) (h : ℝ) (j : ZMod 4) :
    clusterSet θ h j =
      @Finset.filter _ (fun v : V ↦ ‖θ v - quarterTurn j‖ ≤ h)
        (Classical.decPred _) Finset.univ :=
  rfl

theorem bulkSet_def (θ : V → Real.Angle) (h : ℝ) :
    bulkSet θ h =
      @Finset.filter _ (fun v : V ↦ ∃ j : ZMod 4, v ∈ clusterSet θ h j)
        (Classical.decPred _) Finset.univ :=
  rfl

theorem exceptionalSet_def (θ : V → Real.Angle) (h : ℝ) :
    exceptionalSet θ h =
      @Finset.filter _ (fun v : V ↦ v ∉ bulkSet θ h) (Classical.decPred _) Finset.univ :=
  rfl

@[simp]
theorem mem_clusterSet {θ : V → Real.Angle} {h : ℝ} {j : ZMod 4} {v : V} :
    v ∈ clusterSet θ h j ↔ ‖θ v - quarterTurn j‖ ≤ h := by
  classical
  rw [clusterSet_def]
  simp

@[simp]
theorem mem_bulkSet {θ : V → Real.Angle} {h : ℝ} {v : V} :
    v ∈ bulkSet θ h ↔ ∃ j : ZMod 4, ‖θ v - quarterTurn j‖ ≤ h := by
  classical
  rw [bulkSet_def]
  simp

theorem mem_bulkSet_iff_exists {θ : V → Real.Angle} {h : ℝ} {v : V} :
    v ∈ bulkSet θ h ↔ ∃ j : ZMod 4, v ∈ clusterSet θ h j := by
  simp

@[simp]
theorem mem_exceptionalSet {θ : V → Real.Angle} {h : ℝ} {v : V} :
    v ∈ exceptionalSet θ h ↔ ∀ j : ZMod 4, h < ‖θ v - quarterTurn j‖ := by
  classical
  rw [exceptionalSet_def]
  simp

theorem mem_exceptionalSet_iff_not_mem_bulkSet {θ : V → Real.Angle} {h : ℝ} {v : V} :
    v ∈ exceptionalSet θ h ↔ v ∉ bulkSet θ h := by
  simp

theorem clusterSet_subset_bulkSet (θ : V → Real.Angle) (h : ℝ) (j : ZMod 4) :
    clusterSet θ h j ⊆ bulkSet θ h := by
  intro v hv
  rw [mem_bulkSet_iff_exists]
  exact ⟨j, hv⟩

theorem disjoint_clusterSet {θ : V → Real.Angle} {h : ℝ} (hh : h < Real.pi / 4)
    {j k : ZMod 4} (hjk : j ≠ k) :
    Disjoint (clusterSet θ h j) (clusterSet θ h k) := by
  rw [Finset.disjoint_left]
  intro v hvj hvk
  rw [mem_clusterSet] at hvj hvk
  have hsep := norm_quarterTurn_sub hjk
  have htri : ‖quarterTurn j - quarterTurn k‖ ≤
      ‖θ v - quarterTurn j‖ + ‖θ v - quarterTurn k‖ := by
    have hrew : quarterTurn j - quarterTurn k =
        (θ v - quarterTurn k) - (θ v - quarterTurn j) := by abel
    rw [hrew, add_comm]
    exact norm_sub_le _ _
  linarith

theorem disjoint_bulkSet_exceptionalSet (θ : V → Real.Angle) (h : ℝ) :
    Disjoint (bulkSet θ h) (exceptionalSet θ h) := by
  rw [Finset.disjoint_left]
  intro v hvB hvE
  exact (mem_exceptionalSet_iff_not_mem_bulkSet.mp hvE) hvB

private lemma bulkSet_eq_biUnion [DecidableEq V] (θ : V → Real.Angle) (h : ℝ) :
    bulkSet θ h = (Finset.univ : Finset (ZMod 4)).biUnion (clusterSet θ h) := by
  ext v
  simp

theorem sum_clusterSet_card_eq_bulkSet_card {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) :
    ∑ j : ZMod 4, (clusterSet θ h j).card = (bulkSet θ h).card := by
  classical
  rw [bulkSet_eq_biUnion θ h, Finset.card_biUnion]
  intro j _ k _ hjk
  exact disjoint_clusterSet hh hjk

theorem bulkSet_card_add_exceptionalSet_card (θ : V → Real.Angle) (h : ℝ) :
    (bulkSet θ h).card + (exceptionalSet θ h).card = Fintype.card V := by
  classical
  have hunion : bulkSet θ h ∪ exceptionalSet θ h = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hv : v ∈ bulkSet θ h
    · exact Or.inl hv
    · exact Or.inr (mem_exceptionalSet_iff_not_mem_bulkSet.mpr hv)
  rw [← Finset.card_union_of_disjoint (disjoint_bulkSet_exceptionalSet θ h), hunion,
    Finset.card_univ]

theorem sum_over_bulkSet {M : Type*} [AddCommMonoid M] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) (f : V → M) :
    ∑ v ∈ bulkSet θ h, f v = ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j, f v := by
  classical
  rw [bulkSet_eq_biUnion θ h, Finset.sum_biUnion]
  intro j _ k _ hjk
  exact disjoint_clusterSet hh hjk

theorem sum_univ_eq_bulkSet_add_exceptionalSet {M : Type*} [AddCommMonoid M]
    (θ : V → Real.Angle) (h : ℝ) (f : V → M) :
    ∑ v : V, f v = ∑ v ∈ bulkSet θ h, f v + ∑ v ∈ exceptionalSet θ h, f v := by
  classical
  have hunion : bulkSet θ h ∪ exceptionalSet θ h = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hv : v ∈ bulkSet θ h
    · exact Or.inl hv
    · exact Or.inr (mem_exceptionalSet_iff_not_mem_bulkSet.mpr hv)
  rw [← hunion, Finset.sum_union (disjoint_bulkSet_exceptionalSet θ h)]

/-- Local cluster phase offset `x_v` for `v ∈ B_j`, and `0` on exceptional vertices. -/
noncomputable def clusterOffset (θ : V → Real.Angle) (h : ℝ) (v : V) : ℝ :=
  @dite ℝ (∃ j : ZMod 4, v ∈ clusterSet θ h j) (Classical.propDecidable _)
    (fun hv ↦ (θ v - quarterTurn hv.choose).toReal)
    (fun _ ↦ 0)

theorem clusterOffset_def (θ : V → Real.Angle) (h : ℝ) (v : V) :
    clusterOffset θ h v =
      @dite ℝ (∃ j : ZMod 4, v ∈ clusterSet θ h j) (Classical.propDecidable _)
        (fun hv ↦ (θ v - quarterTurn hv.choose).toReal)
        (fun _ ↦ 0) :=
  rfl

theorem clusterOffset_eq_toReal_sub {θ : V → Real.Angle} {h : ℝ} (hh : h < Real.pi / 4)
    {j : ZMod 4} {v : V} (hv : v ∈ clusterSet θ h j) :
    clusterOffset θ h v = (θ v - quarterTurn j).toReal := by
  rw [clusterOffset_def]
  have hex : ∃ k : ZMod 4, v ∈ clusterSet θ h k := ⟨j, hv⟩
  rw [dite_eq_left hex]
  have huniq : hex.choose = j := by
    by_contra hne
    have hdisj := disjoint_clusterSet (θ := θ) hh hne
    exact Finset.disjoint_left.mp hdisj hex.choose_spec hv
  rw [huniq]

theorem quarterTurn_add_clusterOffset {θ : V → Real.Angle} {h : ℝ} (hh : h < Real.pi / 4)
    {j : ZMod 4} {v : V} (hv : v ∈ clusterSet θ h j) :
    quarterTurn j + ((clusterOffset θ h v : ℝ) : Real.Angle) = θ v := by
  rw [clusterOffset_eq_toReal_sub hh hv, Real.Angle.coe_toReal]
  abel

theorem abs_clusterOffset_le_of_mem_bulkSet {θ : V → Real.Angle} {h : ℝ} {v : V}
    (hv : v ∈ bulkSet θ h) :
    |clusterOffset θ h v| ≤ h := by
  rw [clusterOffset_def]
  have hex : ∃ j : ZMod 4, v ∈ clusterSet θ h j := mem_bulkSet_iff_exists.mp hv
  rw [dite_eq_left hex, ← norm_angle_eq_abs_toReal _]
  exact mem_clusterSet.mp hex.choose_spec

theorem abs_clusterOffset_le (θ : V → Real.Angle) {h : ℝ} (hh : 0 ≤ h) (v : V) :
    |clusterOffset θ h v| ≤ h := by
  by_cases hv : v ∈ bulkSet θ h
  · exact abs_clusterOffset_le_of_mem_bulkSet hv
  · rw [clusterOffset_def]
    have hnex : ¬ ∃ j : ZMod 4, v ∈ clusterSet θ h j := by
      rwa [← mem_bulkSet_iff_exists]
    rw [dite_eq_right hnex, abs_zero]
    exact hh

/-- Mean cluster offset `\bar{t} = |B|⁻¹ \sum_{v \in B} x_v`. -/
noncomputable def bulkMeanOffset (θ : V → Real.Angle) (h : ℝ) : ℝ :=
  ((bulkSet θ h).card : ℝ)⁻¹ * ∑ v ∈ bulkSet θ h, clusterOffset θ h v

theorem bulkMeanOffset_def (θ : V → Real.Angle) (h : ℝ) :
    bulkMeanOffset θ h =
      ((bulkSet θ h).card : ℝ)⁻¹ * ∑ v ∈ bulkSet θ h, clusterOffset θ h v :=
  rfl

theorem abs_bulkMeanOffset_le (θ : V → Real.Angle) {h : ℝ} (hh : 0 ≤ h) :
    |bulkMeanOffset θ h| ≤ h := by
  rw [bulkMeanOffset_def, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
  by_cases hcard : (bulkSet θ h).card = 0
  · simp [hcard, hh]
  · have hpos : (0 : ℝ) < (bulkSet θ h).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    calc ((bulkSet θ h).card : ℝ)⁻¹ * |∑ v ∈ bulkSet θ h, clusterOffset θ h v|
        ≤ ((bulkSet θ h).card : ℝ)⁻¹ * ∑ v ∈ bulkSet θ h, |clusterOffset θ h v| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((bulkSet θ h).card : ℝ)⁻¹ * ∑ _v ∈ bulkSet θ h, h := by
          gcongr with v _
          exact abs_clusterOffset_le θ hh v
      _ = ((bulkSet θ h).card : ℝ)⁻¹ * ((bulkSet θ h).card * h) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = h := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Centered cluster offset `t_v = x_v - \bar{t}`. -/
noncomputable def centeredOffset (θ : V → Real.Angle) (h : ℝ) (v : V) : ℝ :=
  clusterOffset θ h v - bulkMeanOffset θ h

theorem centeredOffset_def (θ : V → Real.Angle) (h : ℝ) (v : V) :
    centeredOffset θ h v = clusterOffset θ h v - bulkMeanOffset θ h :=
  rfl

theorem abs_centeredOffset_le_two_mul (θ : V → Real.Angle) {h : ℝ} (hh : 0 ≤ h) (v : V) :
    |centeredOffset θ h v| ≤ 2 * h := by
  rw [centeredOffset_def]
  have h1 := abs_clusterOffset_le θ hh v
  have h2 := abs_bulkMeanOffset_le θ hh
  calc |clusterOffset θ h v - bulkMeanOffset θ h|
      ≤ |clusterOffset θ h v| + |bulkMeanOffset θ h| := abs_sub _ _
    _ ≤ h + h := add_le_add h1 h2
    _ = 2 * h := by ring

theorem sum_centeredOffset_eq_zero (θ : V → Real.Angle) (h : ℝ) :
    ∑ v ∈ bulkSet θ h, centeredOffset θ h v = 0 := by
  simp_rw [centeredOffset_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    bulkMeanOffset_def]
  by_cases hcard : (bulkSet θ h).card = 0
  · rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    simp
  · have hne : ((bulkSet θ h).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]

theorem theta_eq_quarterTurn_add_centeredOffset {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {j : ZMod 4} {v : V} (hv : v ∈ clusterSet θ h j) :
    θ v = quarterTurn j + ((bulkMeanOffset θ h : ℝ) : Real.Angle) +
      ((centeredOffset θ h v : ℝ) : Real.Angle) := by
  have h1 := (quarterTurn_add_clusterOffset hh hv).symm
  have h2 : clusterOffset θ h v = bulkMeanOffset θ h + centeredOffset θ h v := by
    rw [centeredOffset_def]
    ring
  rw [h2, Real.Angle.coe_add, ← add_assoc] at h1
  exact h1

/-- A phase configuration `θ` is `(h, ρ, α, β)`-clustered if its four clusters, centered offsets,
mean offset, and exceptional set satisfy the quantitative tolerances `(h, ρ, α, β)`. -/
def IsClustered (θ : V → Real.Angle) (h ρ α β : ℝ) : Prop :=
  h ∈ Set.Ico 0 (Real.pi / 4) ∧
  0 ≤ ρ ∧
  0 ≤ α ∧
  0 ≤ β ∧
  (∀ j : ZMod 4,
    (1 / 4 - ρ) * (Fintype.card V : ℝ) ≤ (clusterSet θ h j).card ∧
    ((clusterSet θ h j).card : ℝ) ≤ (1 / 4 + ρ) * (Fintype.card V : ℝ)) ∧
  (∑ v ∈ bulkSet θ h, |centeredOffset θ h v| ≤ α * (bulkSet θ h).card ∧
    |bulkMeanOffset θ h| ≤ α) ∧
  ((exceptionalSet θ h).card : ℝ) ≤ β * (Fintype.card V : ℝ)

theorem isClustered_def (θ : V → Real.Angle) (h ρ α β : ℝ) :
    IsClustered θ h ρ α β ↔
      h ∈ Set.Ico 0 (Real.pi / 4) ∧ 0 ≤ ρ ∧ 0 ≤ α ∧ 0 ≤ β ∧
        (∀ j : ZMod 4,
          (1 / 4 - ρ) * (Fintype.card V : ℝ) ≤ (clusterSet θ h j).card ∧
          ((clusterSet θ h j).card : ℝ) ≤ (1 / 4 + ρ) * (Fintype.card V : ℝ)) ∧
        (∑ v ∈ bulkSet θ h, |centeredOffset θ h v| ≤ α * (bulkSet θ h).card ∧
          |bulkMeanOffset θ h| ≤ α) ∧
        ((exceptionalSet θ h).card : ℝ) ≤ β * (Fintype.card V : ℝ) :=
  Iff.rfl

theorem isClustered_iff (θ : V → Real.Angle) (h ρ α β : ℝ) :
    IsClustered θ h ρ α β ↔
      h ∈ Set.Ico 0 (Real.pi / 4) ∧ 0 ≤ ρ ∧ 0 ≤ α ∧ 0 ≤ β ∧
        (∀ j : ZMod 4,
          (1 / 4 - ρ) * (Fintype.card V : ℝ) ≤ (clusterSet θ h j).card ∧
          ((clusterSet θ h j).card : ℝ) ≤ (1 / 4 + ρ) * (Fintype.card V : ℝ)) ∧
        (∑ v ∈ bulkSet θ h, |centeredOffset θ h v| ≤ α * (bulkSet θ h).card ∧
          |bulkMeanOffset θ h| ≤ α) ∧
        ((exceptionalSet θ h).card : ℝ) ≤ β * (Fintype.card V : ℝ) :=
  Iff.rfl

theorem isClustered_h_mem {θ : V → Real.Angle} {h ρ α β : ℝ}
    (hc : IsClustered θ h ρ α β) : h ∈ Set.Ico 0 (Real.pi / 4) :=
  hc.1

theorem isClustered_rho_nonneg {θ : V → Real.Angle} {h ρ α β : ℝ}
    (hc : IsClustered θ h ρ α β) : 0 ≤ ρ :=
  hc.2.1

theorem isClustered_alpha_nonneg {θ : V → Real.Angle} {h ρ α β : ℝ}
    (hc : IsClustered θ h ρ α β) : 0 ≤ α :=
  hc.2.2.1

theorem isClustered_beta_nonneg {θ : V → Real.Angle} {h ρ α β : ℝ}
    (hc : IsClustered θ h ρ α β) : 0 ≤ β :=
  hc.2.2.2.1

theorem isClustered_clusterSet_card_ge {θ : V → Real.Angle} {h ρ α β : ℝ}
    (hc : IsClustered θ h ρ α β) (j : ZMod 4) :
    (1 / 4 - ρ) * (Fintype.card V : ℝ) ≤ (clusterSet θ h j).card :=
  (hc.2.2.2.2.1 j).1

theorem isClustered_clusterSet_card_le {θ : V → Real.Angle} {h ρ α β : ℝ}
    (hc : IsClustered θ h ρ α β) (j : ZMod 4) :
    ((clusterSet θ h j).card : ℝ) ≤ (1 / 4 + ρ) * (Fintype.card V : ℝ) :=
  (hc.2.2.2.2.1 j).2

theorem isClustered_sum_abs_centeredOffset_le {θ : V → Real.Angle} {h ρ α β : ℝ}
    (hc : IsClustered θ h ρ α β) :
    ∑ v ∈ bulkSet θ h, |centeredOffset θ h v| ≤ α * (bulkSet θ h).card :=
  hc.2.2.2.2.2.1.1

theorem isClustered_abs_bulkMeanOffset_le {θ : V → Real.Angle} {h ρ α β : ℝ}
    (hc : IsClustered θ h ρ α β) :
    |bulkMeanOffset θ h| ≤ α :=
  hc.2.2.2.2.2.1.2

theorem isClustered_exceptionalSet_card_le {θ : V → Real.Angle} {h ρ α β : ℝ}
    (hc : IsClustered θ h ρ α β) :
    ((exceptionalSet θ h).card : ℝ) ≤ β * (Fintype.card V : ℝ) :=
  hc.2.2.2.2.2.2

end ClusteringDefs

/-! ### Main clustering theorem -/

/-- For any positive clustering tolerances `(h, ρ, α, β)` with `0 < h < π / 4`, there exists
`η > 0` such that every nontrivial local minimum with connectivity `μ(G) ≥ 3 / 4 - η` becomes
`(h, ρ, α, β)`-clustered after a global phase rotation. -/
theorem clustering_main.{u} {h ρ α β : ℝ} (hh : h ∈ Set.Ioo 0 (Real.pi / 4))
    (hρ : 0 < ρ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ η : ℝ, 0 < η ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (θ : V → Real.Angle), 3 / 4 - η ≤ connectivity G → IsLocalMin (kuramotoEnergy G) θ →
        ¬ IsSynchronized θ → ∃ θ₀ : Real.Angle, IsClustered (rotateConfig θ θ₀) h ρ α β := by
  have hh0 : 0 < h := hh.1
  have hhpi : h < Real.pi / 4 := hh.2
  let ε : ℝ := min h (min (ρ / 3) (min (β / 4) (min (1 / 8) (α / (2 * (1 + 8 * h))))))
  have hε_pos : 0 < ε :=
    lt_min hh0 (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by norm_num) (by positivity))))
  have hε_le_h : ε ≤ h := min_le_left _ _
  have hε_le_ρ : ε ≤ ρ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_β : ε ≤ β / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_8 : ε ≤ 1 / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hε_le_α : ε ≤ α / (2 * (1 + 8 * h)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  obtain ⟨γ, hγ_pos, hγ_spec⟩ := clustering_part_1.{u} hε_pos
  obtain ⟨η₁, hη₁_pos, hη₁_spec⟩ := rho1_rho2_ub_main.{u} (γ / 2) (half_pos hγ_pos)
  let η : ℝ := min (1 / 12) (min γ η₁)
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min hγ_pos hη₁_pos)
  have hη_le_12 : η ≤ 1 / 12 := min_le_left _ _
  have hη_le_γ : η ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_η₁ : η ≤ η₁ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη_pos, ?_⟩
  intro V _ G _ θ hμ hmin hnonsync
  classical
  have hconn_pos : 0 < connectivity G := by linarith
  have : Nonempty V := nonempty_of_connectivity_pos G hconn_pos
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_ub := hη₁_spec G θ (by linarith) hmin hnonsync
  have hρ₁ : ‖orderParam1 θ‖ < γ := hρ_ub.1.trans_lt (half_lt_self hγ_pos)
  have hρ₂ : ‖orderParam2 θ‖ < γ := hρ_ub.2.trans_lt (half_lt_self hγ_pos)
  obtain ⟨θ_star, S, hS_disj, hS_props⟩ := hγ_spec G θ (by linarith) hmin hρ₁ hρ₂
  let ψ : V → Real.Angle := rotateConfig θ (-θ_star)
  refine ⟨-θ_star, ?_⟩
  have hS_sub : ∀ j : ZMod 4, S j ⊆ clusterSet ψ h j := by
    intro j v hv
    rw [mem_clusterSet]
    have hv_dist := (hS_props j).2 v hv
    have heq : ψ v - quarterTurn j = θ v - (θ_star + quarterTurn j) := by
      simp only [ψ, rotateConfig_apply]
      abel
    rw [heq]
    exact hv_dist.trans hε_le_h
  have hS_card_lb : ∀ j : ZMod 4, (1 / 4 - ε) * n ≤ ((S j).card : ℝ) :=
    fun j ↦ (hS_props j).1
  have hcard_bounds : ∀ j : ZMod 4,
      (1 / 4 - ρ) * n ≤ ((clusterSet ψ h j).card : ℝ) ∧
      ((clusterSet ψ h j).card : ℝ) ≤ (1 / 4 + ρ) * n := by
    intro j
    have hlb : (1 / 4 - ρ) * n ≤ ((clusterSet ψ h j).card : ℝ) := by
      have hsub : ((S j).card : ℝ) ≤ ((clusterSet ψ h j).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (hS_sub j))
      have h1 : (1 / 4 - ρ) * n ≤ (1 / 4 - ε) * n :=
        mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
      exact h1.trans ((hS_card_lb j).trans hsub)
    have hub : ((clusterSet ψ h j).card : ℝ) ≤ (1 / 4 + ρ) * n := by
      let T : Finset V := (Finset.univ.erase j).biUnion S
      have hT_disj : Disjoint (clusterSet ψ h j) T := by
        rw [Finset.disjoint_biUnion_right]
        intro k hk
        have hkj : j ≠ k := (Finset.ne_of_mem_erase hk).symm
        exact (disjoint_clusterSet hhpi hkj).mono_right (hS_sub k)
      have hT_card : (T.card : ℝ) = ∑ k ∈ Finset.univ.erase j, ((S k).card : ℝ) := by
        have hnat : T.card = ∑ k ∈ Finset.univ.erase j, (S k).card := by
          rw [Finset.card_biUnion]
          intro a _ b _ hab
          exact hS_disj a b hab
        exact_mod_cast hnat
      have hsum_le : ((clusterSet ψ h j).card : ℝ) + (T.card : ℝ) ≤ n := by
        have hnat : (clusterSet ψ h j).card + T.card ≤ Fintype.card V := by
          rw [← Finset.card_union_of_disjoint hT_disj]
          exact Finset.card_le_univ _
        dsimp [n]
        exact_mod_cast hnat
      have hT_lb : 3 * ((1 / 4 - ε) * n) ≤ (T.card : ℝ) := by
        rw [hT_card]
        calc 3 * ((1 / 4 - ε) * n)
            = ∑ _k ∈ Finset.univ.erase j, (1 / 4 - ε) * n := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_univ, ZMod.card, nsmul_eq_mul]
              norm_num
          _ ≤ ∑ k ∈ Finset.univ.erase j, ((S k).card : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ hS_card_lb k
      have h3eps : (1 / 4 + 3 * ε) * n ≤ (1 / 4 + ρ) * n :=
        mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
      linarith
    exact ⟨hlb, hub⟩
  let S_all : Finset V := Finset.univ.biUnion S
  have hS_all_sub : S_all ⊆ bulkSet ψ h := by
    rw [Finset.biUnion_subset]
    intro j _
    exact (hS_sub j).trans (clusterSet_subset_bulkSet ψ h j)
  have hS_all_card : (1 - 4 * ε) * n ≤ (S_all.card : ℝ) := by
    have hnat : S_all.card = ∑ j : ZMod 4, (S j).card := by
      rw [Finset.card_biUnion]
      intro j _ k _ hjk
      exact hS_disj j k hjk
    have hcast : (S_all.card : ℝ) = ∑ j : ZMod 4, ((S j).card : ℝ) := by exact_mod_cast hnat
    rw [hcast]
    calc (1 - 4 * ε) * n
        = ∑ _j : ZMod 4, (1 / 4 - ε) * n := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          ring
      _ ≤ ∑ j : ZMod 4, ((S j).card : ℝ) := Finset.sum_le_sum fun j _ ↦ hS_card_lb j
  have hB_lb : (1 - 4 * ε) * n ≤ ((bulkSet ψ h).card : ℝ) := by
    have hle : (S_all.card : ℝ) ≤ ((bulkSet ψ h).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hS_all_sub)
    exact hS_all_card.trans hle
  have hB_half : (1 / 2) * n ≤ ((bulkSet ψ h).card : ℝ) := by
    have h1 : (1 / 2 : ℝ) * n ≤ (1 - 4 * ε) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    exact h1.trans hB_lb
  have hB_pos : (0 : ℝ) < (bulkSet ψ h).card := by linarith
  have hE_ub : ((exceptionalSet ψ h).card : ℝ) ≤ β * n := by
    have htot : ((bulkSet ψ h).card : ℝ) + ((exceptionalSet ψ h).card : ℝ) = n := by
      dsimp [n]
      exact_mod_cast bulkSet_card_add_exceptionalSet_card ψ h
    have h4 : 4 * ε * n ≤ β * n := mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    linarith
  have hsum_x_ub : ∑ v ∈ bulkSet ψ h, |clusterOffset ψ h v| ≤
      (α / 2) * ((bulkSet ψ h).card : ℝ) := by
    have hsplit : ∑ v ∈ bulkSet ψ h, |clusterOffset ψ h v| =
        ∑ v ∈ bulkSet ψ h \ S_all, |clusterOffset ψ h v| +
          ∑ v ∈ S_all, |clusterOffset ψ h v| :=
      (Finset.sum_sdiff hS_all_sub).symm
    have hS_all_sum : ∑ v ∈ S_all, |clusterOffset ψ h v| ≤ ((bulkSet ψ h).card : ℝ) * ε := by
      have hpt : ∀ v ∈ S_all, |clusterOffset ψ h v| ≤ ε := by
        intro v hv
        obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
        rw [clusterOffset_eq_toReal_sub hhpi (hS_sub j hvj), ← norm_angle_eq_abs_toReal _]
        have hv_dist := (hS_props j).2 v hvj
        have heq : ψ v - quarterTurn j = θ v - (θ_star + quarterTurn j) := by
          simp only [ψ, rotateConfig_apply]
          abel
        rw [heq]
        exact hv_dist
      have hcard_le : (S_all.card : ℝ) ≤ ((bulkSet ψ h).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hS_all_sub
      calc ∑ v ∈ S_all, |clusterOffset ψ h v|
          ≤ ∑ _v ∈ S_all, ε := Finset.sum_le_sum hpt
        _ = (S_all.card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((bulkSet ψ h).card : ℝ) * ε := mul_le_mul_of_nonneg_right hcard_le hε_pos.le
    have hsdiff_sum : ∑ v ∈ bulkSet ψ h \ S_all, |clusterOffset ψ h v| ≤
        (4 * ε * n) * h := by
      have hsdiff_card : ((bulkSet ψ h \ S_all).card : ℝ) ≤ 4 * ε * n := by
        have h1 : ((bulkSet ψ h \ S_all).card : ℝ) + (S_all.card : ℝ) =
            ((bulkSet ψ h).card : ℝ) := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card hS_all_sub
        have h2 : ((bulkSet ψ h).card : ℝ) ≤ n := by
          dsimp [n]
          exact_mod_cast Finset.card_le_univ (bulkSet ψ h)
        linarith
      calc ∑ v ∈ bulkSet ψ h \ S_all, |clusterOffset ψ h v|
          ≤ ∑ _v ∈ bulkSet ψ h \ S_all, h :=
            Finset.sum_le_sum fun v _ ↦ abs_clusterOffset_le ψ hh0.le v
        _ = ((bulkSet ψ h \ S_all).card : ℝ) * h := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * ε * n) * h := mul_le_mul_of_nonneg_right hsdiff_card hh0.le
    have hn_le_2B : n ≤ 2 * ((bulkSet ψ h).card : ℝ) := by linarith
    have h4εnh : (4 * ε * n) * h ≤ (8 * h * ε) * ((bulkSet ψ h).card : ℝ) := by
      calc (4 * ε * n) * h = (4 * ε * h) * n := by ring
        _ ≤ (4 * ε * h) * (2 * ((bulkSet ψ h).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hn_le_2B (by positivity)
        _ = (8 * h * ε) * ((bulkSet ψ h).card : ℝ) := by ring
    have hα_prod : (1 + 8 * h) * ε ≤ α / 2 := by
      have hpos_18 : 0 < 1 + 8 * h := by positivity
      calc (1 + 8 * h) * ε
          ≤ (1 + 8 * h) * (α / (2 * (1 + 8 * h))) :=
            mul_le_mul_of_nonneg_left hε_le_α hpos_18.le
        _ = α / 2 := by field_simp [hpos_18.ne']
    calc ∑ v ∈ bulkSet ψ h, |clusterOffset ψ h v|
        ≤ ((bulkSet ψ h).card : ℝ) * ε + (8 * h * ε) * ((bulkSet ψ h).card : ℝ) := by
          linarith
      _ = ((1 + 8 * h) * ε) * ((bulkSet ψ h).card : ℝ) := by ring
      _ ≤ (α / 2) * ((bulkSet ψ h).card : ℝ) :=
          mul_le_mul_of_nonneg_right hα_prod hB_pos.le
  have htbar_ub : |bulkMeanOffset ψ h| ≤ α / 2 := by
    rw [bulkMeanOffset_def, abs_mul, abs_inv, abs_of_nonneg hB_pos.le]
    calc ((bulkSet ψ h).card : ℝ)⁻¹ * |∑ v ∈ bulkSet ψ h, clusterOffset ψ h v|
        ≤ ((bulkSet ψ h).card : ℝ)⁻¹ * ∑ v ∈ bulkSet ψ h, |clusterOffset ψ h v| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((bulkSet ψ h).card : ℝ)⁻¹ * ((α / 2) * ((bulkSet ψ h).card : ℝ)) := by
          gcongr
      _ = α / 2 := by
          rw [← mul_assoc, mul_comm ((bulkSet ψ h).card : ℝ)⁻¹ (α / 2), mul_assoc,
            inv_mul_cancel₀ hB_pos.ne', mul_one]
  have hsum_t_ub : ∑ v ∈ bulkSet ψ h, |centeredOffset ψ h v| ≤
      α * ((bulkSet ψ h).card : ℝ) := by
    have hpt : ∀ v ∈ bulkSet ψ h,
        |centeredOffset ψ h v| ≤ |clusterOffset ψ h v| + |bulkMeanOffset ψ h| := fun v _ ↦ by
      rw [centeredOffset_def]
      exact abs_sub _ _
    calc ∑ v ∈ bulkSet ψ h, |centeredOffset ψ h v|
        ≤ ∑ v ∈ bulkSet ψ h, (|clusterOffset ψ h v| + |bulkMeanOffset ψ h|) :=
          Finset.sum_le_sum hpt
      _ = ∑ v ∈ bulkSet ψ h, |clusterOffset ψ h v| +
            ((bulkSet ψ h).card : ℝ) * |bulkMeanOffset ψ h| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (α / 2) * ((bulkSet ψ h).card : ℝ) + ((bulkSet ψ h).card : ℝ) * (α / 2) := by
          gcongr
      _ = α * ((bulkSet ψ h).card : ℝ) := by ring
  exact ⟨⟨hh0.le, hhpi⟩, hρ.le, hα.le, hβ.le, hcard_bounds, ⟨hsum_t_ub, by linarith⟩, hE_ub⟩

end Papers.arxiv_2608_20010
