module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23351.UpperThresholdSplit
public import Papers.arxiv_2606_23351.UpperThresholdCappedSimplex
public import Papers.arxiv_2606_23351.UpperThresholdFourClass

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Threshold Branch (Lemma 3.3)

Formalization of Lemma 3.3 in Section 3.3 of `arXiv:2606.23351` (*Fixed-density profiles for the
semi-induced 4-vertex star* by Jinghua Deng and Jianfeng Hou) under standard Lean axioms,
combining the canonical threshold split-partition (`UpperThresholdSplit`), the extreme-point
characterization of the monotone capped simplex (`UpperThresholdCappedSimplex`), and the
four-class threshold bound (`UpperThresholdFourClass`).

## Main declarations

* `Papers.arxiv_2606_23351.thresholdTailObj`: discrete threshold tail objective
  $\frac{1}{n} \sum_{i=0}^{s-1} (\psi(u_i) + u_i (z + i / n)(2 - 3(z + i / n)))$.
* `Papers.arxiv_2606_23351.psi_le_linear_add_sq`: high-$z$ linear-plus-quadratic upper bound
  $\psi(u) \le u z (1 - z) + u \max(0, z - 1/2)^2$ for $0 \le u \le z$ (`\eqref{eq:u2-bound-z}`).
* `Papers.arxiv_2606_23351.threshold_s21Density_le_splitProfile_add_err`: finite-$n$ threshold
  bound $p(S_{2,1}, G) \le s(\gamma) + \max(0, z - 1/2)^2 + 15 / n$ with
  $|\gamma - 2 e(G) / n^2| \le 3 / n$ and $z^2 - z / n \le 2 e(G) / n^2$.
* `Papers.arxiv_2606_23351.upper_threshold_branch_limsup_le`,
  `upper_threshold_branch_limit_le`,
  `upper_threshold_branch_limsup_le_of_edgeDensityNormalized`,
  `upper_threshold_branch_limit_le_of_edgeDensityNormalized`: Lemma 3.3 asymptotic upper bound
  $\limsup_{n \to \infty} p(S_{2,1}, G_n) \le s(\beta)$ for threshold graph sequences at density
  $\beta \in [0, 1/4]$.

## Source correspondence

* `main.tex`:
  * Section 3.3:
    * Discrete threshold approximation, high-$z$ greedy bound (`\eqref{eq:u2-bound-z}`), low-$z$
      convex maximization on $P_{s, A}(z)$ via Claim 3.7 and four-class optimization, and the
      asymptotic Lemma 3.3 limit bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

open Filter Topology

/-! ### 1. Discrete Threshold Objective and Approximation Bounds -/

/-- Discrete threshold tail objective
$\frac{1}{n} \sum_{i=0}^{s-1} (\psi(u_i) + u_i (z + i / n)(2 - 3(z + i / n)))$. -/
noncomputable def thresholdTailObj (n : ℕ) (z : ℝ) {s : ℕ} (u : Fin s → ℝ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ i : Fin s,
      (psi (u i) +
        u i * ((z + (i.1 : ℝ) / (n : ℝ)) * (2 - 3 * (z + (i.1 : ℝ) / (n : ℝ)))))

theorem thresholdTailObj_def (n : ℕ) (z : ℝ) {s : ℕ} :
    thresholdTailObj n z (s := s) = fun u ↦
      (1 / (n : ℝ)) *
        ∑ i : Fin s,
          (psi (u i) +
            u i * ((z + (i.1 : ℝ) / (n : ℝ)) * (2 - 3 * (z + (i.1 : ℝ) / (n : ℝ))))) := by
  rfl

@[simp, grind =]
theorem thresholdTailObj_apply (n : ℕ) (z : ℝ) {s : ℕ} (u : Fin s → ℝ) :
    thresholdTailObj n z u =
      (1 / (n : ℝ)) *
        ∑ i : Fin s,
          (psi (u i) +
            u i * ((z + (i.1 : ℝ) / (n : ℝ)) * (2 - 3 * (z + (i.1 : ℝ) / (n : ℝ))))) := by
  rfl

private lemma card_filter_lt (s k : ℕ) (hk : k ≤ s) :
    (Finset.univ.filter (fun i : Fin s ↦ i.1 < k)).card = k := by
  have heq : (Finset.univ.filter (fun i : Fin s ↦ i.1 < k)).image Fin.val = Finset.range k := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hj⟩ ↦ hj ▸ hi, fun hj ↦ ⟨⟨j, lt_of_lt_of_le hj hk⟩, hj, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

private lemma card_filter_Ico (s a b : ℕ) (hb : b ≤ s) :
    (Finset.univ.filter (fun i : Fin s ↦ a ≤ i.1 ∧ i.1 < b)).card = b - a := by
  have heq : (Finset.univ.filter (fun i : Fin s ↦ a ≤ i.1 ∧ i.1 < b)).image Fin.val =
      Finset.Ico a b := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨i, hi, hj⟩ ↦ hj ▸ hi, fun hj ↦ ⟨⟨j, lt_of_lt_of_le hj.2 hb⟩, hj, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]

private lemma threshold_tail_vec_mem_cappedSimplex {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (hn : 0 < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let z : ℝ := (thresholdCliqueSize G : ℝ) / n
    let u : Fin (thresholdTailSize G) → ℝ := fun i ↦ (thresholdTailDeg G i : ℝ) / n
    u ∈ cappedSimplex (thresholdTailSize G) z (∑ i : Fin (thresholdTailSize G), u i) := by
  intro n z u
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht1 : 1 ≤ thresholdCliqueSize G := thresholdCliqueSize_pos G hn
  rw [mem_cappedSimplex_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, rfl⟩
  · have hbi_le : thresholdTailDeg G i ≤ thresholdCliqueSize G :=
      (adj_thresholdTailVert_thresholdCliqueVert_iff hG i ⟨0, ht1⟩).2
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hbi_le) hn_pos.le⟩
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (thresholdTailDeg_antitone G hij)) hn_pos.le

private lemma threshold_edgeDensity_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (hn : 0 < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let z : ℝ := (thresholdCliqueSize G : ℝ) / n
    let u : Fin (thresholdTailSize G) → ℝ := fun i ↦ (thresholdTailDeg G i : ℝ) / n
    2 * (G.edgeFinset.card : ℝ) / n ^ 2 =
      z ^ 2 + (2 / n) * (∑ i : Fin (thresholdTailSize G), u i) - z / n := by
  intro n z u
  have hn_ne : n ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have ht1 : 1 ≤ thresholdCliqueSize G := thresholdCliqueSize_pos G hn
  have hedge_real : 2 * (G.edgeFinset.card : ℝ) =
      (thresholdCliqueSize G : ℝ) * ((thresholdCliqueSize G : ℝ) - 1) +
        2 * ∑ i : Fin (thresholdTailSize G), (thresholdTailDeg G i : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (threshold_twice_edge_card hG hn)
    push_cast [Nat.cast_sub ht1] at h
    exact h
  have hsum_u : ∑ i : Fin (thresholdTailSize G), u i =
      (∑ i : Fin (thresholdTailSize G), (thresholdTailDeg G i : ℝ)) / n := by
    simp only [u, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hedge_real, hsum_u]
  dsimp only [z]
  field_simp
  ring

private lemma abs_s21Density_sub_thresholdTailObj_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (hn : 0 < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let z : ℝ := (thresholdCliqueSize G : ℝ) / n
    let u : Fin (thresholdTailSize G) → ℝ := fun i ↦ (thresholdTailDeg G i : ℝ) / n
    |s21Density G - (z ^ 3 * (1 - z) + thresholdTailObj (Fintype.card V) z u)| ≤ 5 / n := by
  intro n z u
  let N := Fintype.card V
  let t := thresholdCliqueSize G
  let s := thresholdTailSize G
  let b := thresholdTailDeg G
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hδ_pos : 0 < 1 / n := one_div_pos.mpr hn_pos
  have hδ_le1 : 1 / n ≤ 1 := by rw [div_le_one hn_pos]; exact Nat.one_le_cast.mpr hn
  have ht1 : 1 ≤ t := thresholdCliqueSize_pos G hn
  have ht_le : t ≤ N := thresholdCliqueSize_le_card G
  have hts : t + s = N := by dsimp [t, s, N]; rw [thresholdTailSize_def]; omega
  have hz0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hz1 : z ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr ht_le)
  have hexact_real : (s21Count G : ℝ) =
      (t : ℝ) * (((t : ℝ) - 1) * (((t : ℝ) - 1) - 1) * (n - 1 - ((t : ℝ) - 1))) +
        ∑ i : Fin s,
          ((b i : ℝ) * ((b i : ℝ) - 1) * (n - 1 - (b i : ℝ)) +
            (b i : ℝ) *
              (-3 * ((t : ℝ) + (i.1 : ℝ) - 1) ^ 2 +
                (2 * n - 3) * ((t : ℝ) + (i.1 : ℝ) - 1))) := by
    have h := congrArg (Int.cast (R := ℝ)) (threshold_exact_s21Count hG hn)
    simp only [phiInt_apply, mInt_apply] at h
    push_cast at h
    exact h
  have hdens : s21Density G =
      z * (z - 1 / n) * (z - 2 / n) * (1 - z) +
        (1 / n) * ∑ i : Fin s,
          (u i * (u i - 1 / n) * (1 - 1 / n - u i) +
            u i * ((z + (i.1 : ℝ) / n - 1 / n) * (2 - 3 * (z + (i.1 : ℝ) / n)))) := by
    rw [s21Density_eq_div, show (Fintype.card V : ℝ) = n from rfl, hexact_real, add_div]
    congr 1
    · dsimp only [z, t]; field_simp; ring
    · rw [div_eq_mul_inv, Finset.sum_mul, one_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [u, z, t, b]; field_simp; ring
  have hdiff : s21Density G - (z ^ 3 * (1 - z) + thresholdTailObj N z u) =
      (z * (z - 1 / n) * (z - 2 / n) * (1 - z) - z ^ 3 * (1 - z)) +
        (1 / n) * ∑ i : Fin s,
          ((u i * (u i - 1 / n) * (1 - 1 / n - u i) - psi (u i)) +
            (u i * ((z + (i.1 : ℝ) / n - 1 / n) * (2 - 3 * (z + (i.1 : ℝ) / n))) -
              u i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))))) := by
    rw [hdens, thresholdTailObj_apply]
    have hsub : (1 / n) * ∑ i : Fin s,
        (u i * (u i - 1 / n) * (1 - 1 / n - u i) +
          u i * ((z + (i.1 : ℝ) / n - 1 / n) * (2 - 3 * (z + (i.1 : ℝ) / n)))) -
        (1 / n) * ∑ i : Fin s,
          (psi (u i) + u i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n)))) =
        (1 / n) * ∑ i : Fin s,
          ((u i * (u i - 1 / n) * (1 - 1 / n - u i) - psi (u i)) +
            (u i * ((z + (i.1 : ℝ) / n - 1 / n) * (2 - 3 * (z + (i.1 : ℝ) / n))) -
              u i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))))) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((1 / n) * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    change _ - (_ + (1 / n) * _) = _
    linarith
  have hclique_err : |z * (z - 1 / n) * (z - 2 / n) * (1 - z) - z ^ 3 * (1 - z)| ≤ 1 / n := by
    rw [show z * (z - 1 / n) * (z - 2 / n) * (1 - z) - z ^ 3 * (1 - z) =
        (1 / n) * (z * (1 - z) * (-3 * z + 2 * (1 / n))) by ring, abs_mul, abs_of_pos hδ_pos]
    have hz1z_nn : 0 ≤ z * (1 - z) := mul_nonneg hz0 (by linarith)
    have hz1z_le : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
    have hfac : |z * (1 - z) * (-3 * z + 2 * (1 / n))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hz1z_nn]
      have hlin : |-3 * z + 2 * (1 / n)| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    nlinarith
  have hterm_err : ∀ i : Fin s,
      |(u i * (u i - 1 / n) * (1 - 1 / n - u i) - psi (u i)) +
        (u i * ((z + (i.1 : ℝ) / n - 1 / n) * (2 - 3 * (z + (i.1 : ℝ) / n))) -
          u i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))))| ≤ 3 * (1 / n) := by
    intro i
    have hbi_le : b i ≤ t := (adj_thresholdTailVert_thresholdCliqueVert_iff hG i ⟨0, ht1⟩).2
    have hui0 : 0 ≤ u i := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hui1 : u i ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (hbi_le.trans ht_le))
    have hw0 : 0 ≤ z + (i.1 : ℝ) / n := add_nonneg hz0 (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    have hw1 : z + (i.1 : ℝ) / n ≤ 1 := by
      rw [show z + (i.1 : ℝ) / n = ((t + i.1 : ℕ) : ℝ) / n by dsimp only [z]; push_cast; ring,
        div_le_one hn_pos]
      exact Nat.cast_le.mpr (thresholdTail_idx_lt G i).le
    have he1 : |u i * (u i - 1 / n) * (1 - 1 / n - u i) - psi (u i)| ≤ 1 / n := by
      rw [show u i * (u i - 1 / n) * (1 - 1 / n - u i) - psi (u i) =
          -(u i * (1 - 1 / n) * (1 / n)) by rw [psi_apply]; ring,
        abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hui0 (by linarith)) hδ_pos.le)]
      nlinarith [mul_le_of_le_one_left (show 0 ≤ 1 - 1 / n by linarith) hui1]
    have he2 : |u i * ((z + (i.1 : ℝ) / n - 1 / n) * (2 - 3 * (z + (i.1 : ℝ) / n))) -
        u i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n)))| ≤ 2 * (1 / n) := by
      rw [show u i * ((z + (i.1 : ℝ) / n - 1 / n) * (2 - 3 * (z + (i.1 : ℝ) / n))) -
          u i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))) =
          -(u i * (2 - 3 * (z + (i.1 : ℝ) / n)) * (1 / n)) by ring,
        abs_neg, abs_mul, abs_mul, abs_of_nonneg hui0, abs_of_pos hδ_pos]
      have h23 : |2 - 3 * (z + (i.1 : ℝ) / n)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [abs_nonneg (2 - 3 * (z + (i.1 : ℝ) / n))]) hδ_pos.le
    have htri := abs_add_le
      (u i * (u i - 1 / n) * (1 - 1 / n - u i) - psi (u i))
      (u i * ((z + (i.1 : ℝ) / n - 1 / n) * (2 - 3 * (z + (i.1 : ℝ) / n))) -
        u i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))))
    linarith
  have hsum_err : |(1 / n) * ∑ i : Fin s,
      ((u i * (u i - 1 / n) * (1 - 1 / n - u i) - psi (u i)) +
        (u i * ((z + (i.1 : ℝ) / n - 1 / n) * (2 - 3 * (z + (i.1 : ℝ) / n))) -
          u i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n)))))| ≤ 3 * (1 / n) := by
    rw [abs_mul, abs_of_pos hδ_pos]
    have hfin := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum fun i _ ↦ hterm_err i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hfin
    have hs_le : (s : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
    have h1 : (1 / n) * ((s : ℝ) * (3 * (1 / n))) ≤ 3 * (1 / n) := by
      rw [show (1 / n) * ((s : ℝ) * (3 * (1 / n))) = ((s : ℝ) / n) * (3 * (1 / n)) by ring]
      exact mul_le_of_le_one_left (by positivity) hs_le
    exact (mul_le_mul_of_nonneg_left hfin hδ_pos.le).trans h1
  rw [hdiff]
  have htri := abs_add_le
    (z * (z - 1 / n) * (z - 2 / n) * (1 - z) - z ^ 3 * (1 - z))
    ((1 / n) * ∑ i : Fin s,
      ((u i * (u i - 1 / n) * (1 - 1 / n - u i) - psi (u i)) +
        (u i * ((z + (i.1 : ℝ) / n - 1 / n) * (2 - 3 * (z + (i.1 : ℝ) / n))) -
          u i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))))))
  linarith [show 5 / n = 5 * (1 / n) by ring]

private lemma sum_Ico_psi_step (f : ℕ → ℝ) :
    ∀ {l r : ℕ}, l ≤ r → ∑ k ∈ Finset.Ico l r, (f (k + 1) - f k) = f r - f l := by
  intro l r hlr
  induction r with
  | zero =>
    have hl : l = 0 := Nat.eq_zero_of_le_zero hlr
    subst hl; simp
  | succ r ih =>
    rcases eq_or_lt_of_le hlr with rfl | hlt
    · simp
    · have hle : l ≤ r := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ico_succ_top hle, ih hle]; ring

private lemma abs_riemann_sum_sub_psi_le {n s l r : ℕ} {z : ℝ}
    (hn : 0 < n) (hz0 : 0 ≤ z) (hzs : z + (s : ℝ) / (n : ℝ) ≤ 1)
    (hlr : l ≤ r) (hrs : r ≤ s) :
    |(1 / (n : ℝ)) *
        (∑ i : Fin s,
          if l ≤ i.1 ∧ i.1 < r then
            (z + (i.1 : ℝ) / (n : ℝ)) * (2 - 3 * (z + (i.1 : ℝ) / (n : ℝ)))
          else 0) -
      (psi (z + (r : ℝ) / (n : ℝ)) - psi (z + (l : ℝ) / (n : ℝ)))| ≤ 3 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_le1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact Nat.one_le_cast.mpr hn
  let w : ℕ → ℝ := fun k ↦ z + (k : ℝ) / (n : ℝ)
  have hbij : (Finset.univ.filter (fun i : Fin s ↦ l ≤ i.1 ∧ i.1 < r)).image Fin.val =
      Finset.Ico l r := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨i, hi, hk⟩ ↦ hk ▸ hi, fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk.2 hrs⟩, hk, rfl⟩⟩
  have hsum_eq : (∑ i : Fin s,
      if l ≤ i.1 ∧ i.1 < r then w i.1 * (2 - 3 * w i.1) else 0) =
      ∑ k ∈ Finset.Ico l r, w k * (2 - 3 * w k) := by
    rw [← Finset.sum_filter, ← hbij, Finset.sum_image (fun _ _ _ _ h ↦ Fin.val_injective h)]
  have htel : psi (w r) - psi (w l) =
      ∑ k ∈ Finset.Ico l r, (psi (w (k + 1)) - psi (w k)) :=
    (sum_Ico_psi_step (fun k ↦ psi (w k)) hlr).symm
  change |(1 / (n : ℝ)) * (∑ i : Fin s,
      if l ≤ i.1 ∧ i.1 < r then w i.1 * (2 - 3 * w i.1) else 0) - (psi (w r) - psi (w l))| ≤ _
  rw [hsum_eq, htel, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.Ico l r,
      |(1 / (n : ℝ)) * (w k * (2 - 3 * w k)) - (psi (w (k + 1)) - psi (w k))| ≤
        3 * (1 / (n : ℝ) ^ 2) := by
    intro k hk
    have hks : k ≤ s := ((Finset.mem_Ico.mp hk).2.le).trans hrs
    have hwk0 : 0 ≤ w k := add_nonneg hz0 (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    have hwk1 : w k ≤ 1 := by
      have := div_le_div_of_nonneg_right (Nat.cast_le.mpr hks) hn_pos.le
      dsimp only [w]; linarith
    have hw_succ : w (k + 1) = w k + 1 / (n : ℝ) := by dsimp only [w]; push_cast; ring
    have hid : (1 / (n : ℝ)) * (w k * (2 - 3 * w k)) - (psi (w (k + 1)) - psi (w k)) =
        (1 / (n : ℝ)) ^ 2 * (3 * w k - 1 + 1 / (n : ℝ)) := by
      rw [hw_succ, psi_apply, psi_apply]; ring
    rw [hid, abs_mul, abs_of_nonneg (sq_nonneg _), show (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 2 by ring]
    have hfac : |3 * w k - 1 + 1 / (n : ℝ)| ≤ 3 :=
      abs_le.mpr ⟨by linarith [one_div_nonneg.mpr hn_pos.le], by linarith⟩
    have hmul := mul_le_mul_of_nonneg_left hfac (show 0 ≤ 1 / (n : ℝ) ^ 2 by positivity)
    linarith
  have hle := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hle
  have hcard_le : ((r - l : ℕ) : ℝ) ≤ (n : ℝ) :=
    (Nat.cast_le.mpr (by omega : r - l ≤ s)).trans ((div_le_one hn_pos).mp (by linarith))
  refine hle.trans ?_
  calc ((r - l : ℕ) : ℝ) * (3 * (1 / (n : ℝ) ^ 2))
    _ ≤ (n : ℝ) * (3 * (1 / (n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 3 / (n : ℝ) := by field_simp

/-! ### 2. High-$z$ Branch ($z \ge 1/3$): Linear-Quadratic Bound and Greedy Rearrangement -/

/-- Upper bound `\eqref{eq:u2-bound-z}`: for $0 \le u \le z$,
$\psi(u) \le u z(1 - z) + u \max(0, z - 1/2)^2$. -/
theorem psi_le_linear_add_sq {u z : ℝ} (hu0 : 0 ≤ u) (huz : u ≤ z) :
    psi u ≤ u * z * (1 - z) + u * max 0 (z - 1 / 2) ^ 2 := by
  rw [psi_apply]
  by_cases hz : z ≤ 1 / 2
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg hu0 (mul_nonneg (sub_nonneg.mpr huz) (show 0 ≤ 1 - z - u by linarith))]
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_nonneg hu0 (sq_nonneg (u - 1 / 2))]

private lemma sum_antitone_mul_ge_of_prefix_nonneg :
    ∀ (s : ℕ) (ω d : Fin s → ℝ), Antitone ω →
      (∀ m : ℕ, m ≤ s → 0 ≤ ∑ i : Fin s, if i.1 < m then d i else 0) →
      ∀ hs : 0 < s, ω ⟨s - 1, by omega⟩ * (∑ i : Fin s, d i) ≤ ∑ i : Fin s, ω i * d i
  | 0, _, _, _, _, hs => absurd hs (lt_irrefl 0)
  | s + 1, ω, d, hω, hpre, _ => by
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · simp
    · have hih := sum_antitone_mul_ge_of_prefix_nonneg s
        (fun i ↦ ω i.castSucc) (fun i ↦ d i.castSucc)
        (fun i j hij ↦ hω (Fin.castSucc_le_castSucc_iff.mpr hij))
        (fun m hm ↦ by
          have hpm := hpre m (by omega)
          rw [Fin.sum_univ_castSucc] at hpm
          have hlast : ¬ (Fin.last s).1 < m := by simp; omega
          simp only [Fin.val_castSucc, hlast, ↓reduceIte, add_zero] at hpm
          exact hpm)
        hs_pos
      have hpre_s : 0 ≤ ∑ i : Fin s, d i.castSucc := by
        have hps := hpre s (by omega)
        rw [Fin.sum_univ_castSucc] at hps
        have hlast : ¬ (Fin.last s).1 < s := by simp
        simp only [Fin.val_castSucc, hlast, ↓reduceIte, add_zero] at hps
        have hall : (∑ i : Fin s, if i.1 < s then d i.castSucc else 0) =
            ∑ i : Fin s, d i.castSucc :=
          Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
        rwa [hall] at hps
      have hω_le : ω (Fin.last s) ≤ ω (⟨s - 1, by omega⟩ : Fin s).castSucc :=
        hω (Fin.mk_le_mk.mpr (by simp))
      have hlast_eq : (⟨s + 1 - 1, by omega⟩ : Fin (s + 1)) = Fin.last s := by ext; simp
      rw [hlast_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, mul_add]
      have hmul := mul_le_mul_of_nonneg_right hω_le hpre_s
      linarith

private lemma sum_antitone_mul_le_of_prefix_le {s : ℕ} {ω u v : Fin s → ℝ}
    (hω : Antitone ω) (hsum : ∑ i : Fin s, u i = ∑ i : Fin s, v i)
    (hpre : ∀ m : ℕ, m ≤ s →
      (∑ i : Fin s, if i.1 < m then u i else 0) ≤
        ∑ i : Fin s, if i.1 < m then v i else 0) :
    ∑ i : Fin s, ω i * u i ≤ ∑ i : Fin s, ω i * v i := by
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
  · simp
  · have hge := sum_antitone_mul_ge_of_prefix_nonneg s ω (fun i ↦ v i - u i) hω
      (fun m hm ↦ by
        have hdiff : (∑ i : Fin s, if i.1 < m then v i - u i else 0) =
            (∑ i : Fin s, if i.1 < m then v i else 0) -
              ∑ i : Fin s, if i.1 < m then u i else 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        rw [hdiff]; linarith [hpre m hm])
      hs_pos
    rw [Finset.sum_sub_distrib, hsum, sub_self, mul_zero] at hge
    have hsplit : ∑ i : Fin s, ω i * (v i - u i) =
        (∑ i : Fin s, ω i * v i) - ∑ i : Fin s, ω i * u i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith

private lemma threshold_high_z_tail_le {N s : ℕ} {z A : ℝ} {u : Fin s → ℝ}
    (hn : 0 < N) (hz_ge : (1 : ℝ) / 3 ≤ z) (hzs : z + (s : ℝ) / (N : ℝ) = 1)
    (hu_mem : u ∈ cappedSimplex s z A) :
    let n : ℝ := (N : ℝ)
    let βG : ℝ := z ^ 2 + (2 / n) * A - z / n
    ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      |γ - βG| ≤ 3 / n ∧
      z ^ 3 * (1 - z) + thresholdTailObj N z u ≤
        splitProfile γ + max 0 (z - 1 / 2) ^ 2 + 10 / n := by
  intro n βG
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_nn : 0 ≤ 1 / n := one_div_nonneg.mpr hn_pos.le
  have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num) hz_ge
  have hz1 : z ≤ 1 := by linarith [div_nonneg (Nat.cast_nonneg s) hn_pos.le]
  obtain ⟨hu_bds, _, hu_sum⟩ := mem_cappedSimplex_iff.mp hu_mem
  have hA0 : 0 ≤ A := hu_sum ▸ Finset.sum_nonneg fun i _ ↦ (hu_bds i).1
  have hA_le : A ≤ (s : ℝ) * z := by
    calc A = ∑ i : Fin s, u i := hu_sum.symm
      _ ≤ ∑ _i : Fin s, z := Finset.sum_le_sum fun i _ ↦ (hu_bds i).2
      _ = (s : ℝ) * z := by simp
  have hβG_eq : βG = z ^ 2 + (2 / n) * A - z / n := rfl
  let ω : Fin s → ℝ := fun i ↦
    z * (1 - z) + (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
  have hω_anti : Antitone ω := by
    intro i j hij
    dsimp only [ω]
    have hwi : (1 : ℝ) / 3 ≤ z + (i.1 : ℝ) / n := by
      linarith [div_nonneg (Nat.cast_nonneg i.1) hn_pos.le]
    have hwij : z + (i.1 : ℝ) / n ≤ z + (j.1 : ℝ) / n :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hn_pos.le)
    have hdiff : (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n)) -
        (z + (j.1 : ℝ) / n) * (2 - 3 * (z + (j.1 : ℝ) / n)) =
        ((z + (j.1 : ℝ) / n) - (z + (i.1 : ℝ) / n)) *
          (3 * ((z + (i.1 : ℝ) / n) + (z + (j.1 : ℝ) / n)) - 2) := by ring
    nlinarith
  have hobj_le_ω : thresholdTailObj N z u ≤
      (1 / n) * (∑ i : Fin s, ω i * u i) + max 0 (z - 1 / 2) ^ 2 := by
    rw [thresholdTailObj_apply]
    change (1 / n) * ∑ i : Fin s,
      (psi (u i) + u i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n)))) ≤ _
    have hsum_le : ∑ i : Fin s,
        (psi (u i) + u i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n)))) ≤
        (∑ i : Fin s, ω i * u i) + A * max 0 (z - 1 / 2) ^ 2 := by
      rw [← hu_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [ω]; linarith [psi_le_linear_add_sq (hu_bds i).1 (hu_bds i).2]
    have hAn_le1 : (1 / n) * A ≤ 1 := by
      calc (1 / n) * A ≤ (1 / n) * ((s : ℝ) * z) := mul_le_mul_of_nonneg_left hA_le hδ_nn
        _ = ((s : ℝ) / n) * z := by ring
        _ ≤ 1 * 1 := mul_le_mul (by linarith) hz1 hz_pos.le zero_le_one
        _ = 1 := one_mul 1
    have hmul := mul_le_mul_of_nonneg_left hsum_le hδ_nn
    rw [mul_add, ← mul_assoc] at hmul
    linarith [mul_le_of_le_one_left (sq_nonneg (max (0 : ℝ) (z - 1 / 2))) hAn_le1]
  let k : ℕ := min s (Nat.floor (A / z))
  let θ : ℝ := A - (k : ℝ) * z
  have hk_le_s : k ≤ s := min_le_left _ _
  have hθ0 : 0 ≤ θ := by
    have hk_le : (k : ℝ) ≤ A / z :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (div_nonneg hA0 hz_pos.le))
    have := (le_div_iff₀ hz_pos).mp hk_le
    dsimp only [θ]; linarith
  have hθ_eq0_of_eq : k = s → θ = 0 := fun hks ↦ by
    dsimp only [θ] at hθ0 ⊢; rw [hks] at hθ0 ⊢; linarith
  have hθ_le_z : θ ≤ z := by
    rcases eq_or_lt_of_le hk_le_s with hks | hks
    · rw [hθ_eq0_of_eq hks]; exact hz_pos.le
    · have hk_eq : k = Nat.floor (A / z) := by dsimp only [k] at hks ⊢; omega
      have hlt : A / z < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one (A / z)
      have := (div_lt_iff₀ hz_pos).mp hlt
      dsimp only [θ]; linarith
  let uStar : Fin s → ℝ := fun i ↦ if i.1 < k then z else if i.1 = k then θ else 0
  have huStar_sum : ∑ i : Fin s, uStar i = A := by
    have hpt : ∀ i : Fin s,
        uStar i = (if i.1 < k then z else 0) + (if i.1 = k then θ else 0) := fun i ↦ by
      dsimp only [uStar]; split_ifs <;> try omega
      all_goals ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_lt s k hk_le_s]
    rcases eq_or_lt_of_le hk_le_s with hks | hks
    · have hempty : Finset.univ.filter (fun i : Fin s ↦ i.1 = k) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; have := i.isLt; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
      linarith [hθ_eq0_of_eq hks]
    · have hsing : Finset.univ.filter (fun i : Fin s ↦ i.1 = k) = {⟨k, hks⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hsing, Finset.card_singleton, Nat.cast_one, one_mul]; dsimp only [θ]; ring
  have hpre : ∀ m : ℕ, m ≤ s →
      (∑ i : Fin s, if i.1 < m then u i else 0) ≤
        ∑ i : Fin s, if i.1 < m then uStar i else 0 := by
    intro m hm
    by_cases hmk : m ≤ k
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with him
      · simp only [uStar, lt_of_lt_of_le him hmk, ↓reduceIte]; exact (hu_bds i).2
      · exact le_rfl
    · have hfull : (∑ i : Fin s, if i.1 < m then uStar i else 0) = A := by
        rw [← huStar_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with him
        · rfl
        · have h1 : ¬ i.1 < k := by omega
          have h2 : i.1 ≠ k := by omega
          simp [uStar, h1, h2]
      rw [hfull, ← hu_sum]
      exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact (hu_bds i).1]
  have habel := sum_antitone_mul_le_of_prefix_le hω_anti (hu_sum.trans huStar_sum.symm) hpre
  let x : ℝ := (k : ℝ) / n
  let γ : ℝ := 2 * x * z + z ^ 2
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hxz1 : x + z ≤ 1 := by
    linarith [div_le_div_of_nonneg_right (Nat.cast_le.mpr hk_le_s) hn_pos.le]
  have hγ_mem : γ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by nlinarith [sq_nonneg (1 - z)]⟩
  have hγ_dist : |γ - βG| ≤ 3 / n := by
    have hA_eq : (2 / n) * A = 2 * x * z + 2 * θ / n := by
      rw [show A = (k : ℝ) * z + θ by dsimp only [θ]; ring]; dsimp only [x]; ring
    rw [show γ - βG = (z - 2 * θ) / n by rw [hβG_eq, hA_eq]; dsimp only [γ]; ring,
      abs_div, abs_of_pos hn_pos, div_le_div_iff_of_pos_right hn_pos, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsplit_le : splitObj x z ≤ splitProfile γ :=
    le_splitProfile_of_mem (p := (x, z))
      (mem_splitFeasibleSet_iff.mpr ⟨hx0, hz_pos.le, hxz1, rfl⟩)
  have hgreedy_eval : z ^ 3 * (1 - z) + (1 / n) * ∑ i : Fin s, ω i * uStar i ≤
      splitObj x z + 4 * (1 / n) := by
    have hpt : ∀ i : Fin s,
        ω i * uStar i = (if i.1 < k then z * ω i else 0) + (if i.1 = k then θ * ω i else 0) :=
      fun i ↦ by dsimp only [uStar]; split_ifs <;> first | omega | ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [mul_add]
    have hpart1 : (1 / n) * (∑ i : Fin s, if i.1 < k then z * ω i else 0) =
        x * z ^ 2 * (1 - z) +
          z * ((1 / n) * ∑ i : Fin s,
            if 0 ≤ i.1 ∧ i.1 < k then
              (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
            else 0) := by
      have hsplit_ω : ∀ i : Fin s,
          (if i.1 < k then z * ω i else 0) =
            (if i.1 < k then z ^ 2 * (1 - z) else 0) +
              z * (if 0 ≤ i.1 ∧ i.1 < k then
                (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
              else 0) := fun i ↦ by dsimp only [ω]; split_ifs <;> first | omega | ring
      simp_rw [hsplit_ω, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, card_filter_lt s k hk_le_s, Finset.sum_filter]
      dsimp only [x]; ring
    have hriem := (abs_le.mp (abs_riemann_sum_sub_psi_le (n := N) (s := s) (l := 0) (r := k)
      (z := z) hn hz_pos.le hzs.le (Nat.zero_le k) hk_le_s)).2
    simp only [Nat.cast_zero, zero_div, add_zero] at hriem
    have hriem_ub : (1 / n) * (∑ i : Fin s,
        if 0 ≤ i.1 ∧ i.1 < k then
          (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
        else 0) ≤ psi (z + x) - psi z + 3 * (1 / n) := by
      change (1 / n) * (∑ i : Fin s,
          if 0 ≤ i.1 ∧ i.1 < k then
            (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
          else 0) - (psi (z + x) - psi z) ≤ 3 / n at hriem
      linarith [show 3 / n = 3 * (1 / n) by ring]
    have hzm : z * ((1 / n) * ∑ i : Fin s,
        if 0 ≤ i.1 ∧ i.1 < k then
          (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
        else 0) ≤ z * (psi (z + x) - psi z) + 3 * (1 / n) := by
      have hmul := mul_le_mul_of_nonneg_left hriem_ub hz_pos.le
      linarith [mul_le_of_le_one_left (show 0 ≤ 3 * (1 / n) by positivity) hz1]
    have hpart2 : (1 / n) * (∑ i : Fin s, if i.1 = k then θ * ω i else 0) ≤ 1 / n := by
      have hω_le1 : ∀ i : Fin s, ω i ≤ 1 := fun i ↦ by
        dsimp only [ω]
        nlinarith [sq_nonneg (z - 1 / 2), sq_nonneg ((z + (i.1 : ℝ) / n) - 1 / 3)]
      rcases eq_or_lt_of_le hk_le_s with hks | hks
      · have h0 : (∑ i : Fin s, if i.1 = k then θ * ω i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := i.isLt; omega
        rw [h0, mul_zero]; exact hδ_nn
      · have hsing : (∑ i : Fin s, if i.1 = k then θ * ω i else 0) = θ * ω ⟨k, hks⟩ := by
          rw [← Finset.sum_filter]
          have hflt : Finset.univ.filter (fun i : Fin s ↦ i.1 = k) = {⟨k, hks⟩} := by
            ext i; simp [Fin.ext_iff]
          rw [hflt, Finset.sum_singleton]
        rw [hsing]
        have hθω : θ * ω ⟨k, hks⟩ ≤ 1 := by
          linarith [mul_le_mul_of_nonneg_left (hω_le1 ⟨k, hks⟩) hθ0]
        linarith [mul_le_mul_of_nonneg_left hθω hδ_nn]
    have hsplit_id : z ^ 3 * (1 - z) + x * z ^ 2 * (1 - z) + z * (psi (z + x) - psi z) =
        splitObj x z := by rw [psi_apply, psi_apply, splitObj_apply]; ring
    rw [hpart1]; linarith
  have habel_div := mul_le_mul_of_nonneg_left habel hδ_nn
  refine ⟨γ, hγ_mem, hγ_dist, ?_⟩
  linarith [show 4 * (1 / n) = 4 / n by ring, show 10 / n = 10 * (1 / n) by ring]

/-! ### 3. Low-$z$ Branch ($z < 1/3$): Convex Maximization on $P_{s, A}(z)$ -/

private lemma convex_cappedSimplex (s : ℕ) (z A : ℝ) : Convex ℝ (cappedSimplex s z A) := by
  intro u hu v hv a b ha hb hab
  rw [mem_cappedSimplex_iff] at hu hv ⊢
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha (hu.1 i).1) (mul_nonneg hb (hv.1 i).1), ?_⟩
    calc a * u i + b * v i
      _ ≤ a * z + b * z :=
          add_le_add (mul_le_mul_of_nonneg_left (hu.1 i).2 ha)
            (mul_le_mul_of_nonneg_left (hv.1 i).2 hb)
      _ = (a + b) * z := by ring
      _ = z := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.2.1 hij) ha)
      (mul_le_mul_of_nonneg_left (hv.2.1 hij) hb)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu.2.2, hv.2.2]
    calc a * A + b * A = (a + b) * A := by ring
      _ = A := by rw [hab, one_mul]

private lemma psi_convex_step {x y a b : ℝ}
    (hx3 : x ≤ 1 / 3) (hy3 : y ≤ 1 / 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    psi (a * x + b * y) ≤ a * psi x + b * psi y := by
  rw [show a = 1 - b by linarith]
  have hid : (1 - b) * psi x + b * psi y - psi ((1 - b) * x + b * y) =
      b * (1 - b) * (x - y) ^ 2 * (1 - (2 - b) * x - (1 + b) * y) := by
    simp only [psi_apply]; ring
  have hnn : 0 ≤ b * (1 - b) * (x - y) ^ 2 * (1 - (2 - b) * x - (1 + b) * y) :=
    mul_nonneg (mul_nonneg (mul_nonneg hb (by linarith)) (sq_nonneg (x - y))) (by nlinarith)
  linarith

private lemma convexOn_thresholdTailObj {n s : ℕ} {z A : ℝ} (hz3 : z ≤ 1 / 3) :
    ConvexOn ℝ (cappedSimplex s z A) (thresholdTailObj n z) := by
  refine ⟨convex_cappedSimplex s z A, fun u hu v hv a b ha hb hab ↦ ?_⟩
  rw [mem_cappedSimplex_iff] at hu hv
  simp only [thresholdTailObj_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hsum_le : ∑ i : Fin s,
      (psi (a * u i + b * v i) +
        (a * u i + b * v i) *
          ((z + (i.1 : ℝ) / (n : ℝ)) * (2 - 3 * (z + (i.1 : ℝ) / (n : ℝ))))) ≤
      a * ∑ i : Fin s,
        (psi (u i) +
          u i * ((z + (i.1 : ℝ) / (n : ℝ)) * (2 - 3 * (z + (i.1 : ℝ) / (n : ℝ))))) +
      b * ∑ i : Fin s,
        (psi (v i) +
          v i * ((z + (i.1 : ℝ) / (n : ℝ)) * (2 - 3 * (z + (i.1 : ℝ) / (n : ℝ))))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    linarith [psi_convex_step ((hu.1 i).2.trans hz3) ((hv.1 i).2.trans hz3) ha hb hab]
  linarith [mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr (Nat.cast_nonneg n))]

private lemma continuous_thresholdTailObj (n s : ℕ) (z : ℝ) :
    Continuous (thresholdTailObj n z (s := s)) := by
  have heq : thresholdTailObj n z (s := s) = fun u : Fin s → ℝ ↦
      (1 / (n : ℝ)) * ∑ i : Fin s,
        (u i ^ 2 * (1 - u i) +
          u i * ((z + (i.1 : ℝ) / (n : ℝ)) * (2 - 3 * (z + (i.1 : ℝ) / (n : ℝ))))) := by
    funext u; simp only [thresholdTailObj_apply, psi_apply]
  rw [heq]; fun_prop

private lemma threshold_low_z_tail_le {N s : ℕ} {z A : ℝ} {u : Fin s → ℝ}
    (hn : 0 < N) (hz0 : 0 ≤ z) (hz_lt : z < 1 / 3) (hzs : z + (s : ℝ) / (N : ℝ) = 1)
    (hu_mem : u ∈ cappedSimplex s z A) :
    ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      |γ - (z ^ 2 + (2 / (N : ℝ)) * A - z / (N : ℝ))| ≤ 3 / (N : ℝ) ∧
      z ^ 3 * (1 - z) + thresholdTailObj N z u ≤ splitProfile γ + 10 / (N : ℝ) := by
  let n : ℝ := (N : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz1 : z ≤ 1 := by linarith [div_nonneg (Nat.cast_nonneg s) hn_pos.le]
  obtain ⟨hu_bds, _, hu_sum⟩ := mem_cappedSimplex_iff.mp hu_mem
  have hA0 : 0 ≤ A := hu_sum ▸ Finset.sum_nonneg fun i _ ↦ (hu_bds i).1
  have hA_le : A ≤ (s : ℝ) * z := by
    simpa [hu_sum] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s)))
      fun i _ ↦ (hu_bds i).2
  obtain ⟨uStar, huStar_mem, huStar_ext, huStar_max⟩ :=
    exists_isThreeBlockExtreme_maximizer hz0 ⟨u, hu_mem⟩
      (continuous_thresholdTailObj N s z) (convexOn_thresholdTailObj hz_lt.le)
  have hobj_le : thresholdTailObj N z u ≤ thresholdTailObj N z uStar := huStar_max u hu_mem
  obtain ⟨a, b, h, hab, hbs, hh0, hhz, hblocks⟩ := isThreeBlockExtreme_iff.mp huStar_ext
  have huStar_sum : A = (a : ℝ) * z + ((b - a : ℕ) : ℝ) * h := by
    linarith [(mem_cappedSimplex_iff.mp huStar_mem).2.2,
      sum_of_isThreeBlockExtreme hab hbs hblocks]
  let p : ℝ := z + (a : ℝ) / n
  let q : ℝ := z + (b : ℝ) / n
  let γ : ℝ := z ^ 2 + (2 / n) * A
  have hzp : z ≤ p := by dsimp only [p]; linarith [div_nonneg (Nat.cast_nonneg a) hn_pos.le]
  have hpq : p ≤ q :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hn_pos.le)
  have hq1 : q ≤ 1 := by
    have := div_le_div_of_nonneg_right (Nat.cast_le.mpr hbs) hn_pos.le
    dsimp only [q]; linarith
  have hγ_mem : γ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨add_nonneg (sq_nonneg z) (mul_nonneg (by positivity) hA0), ?_⟩
    have h2A : (2 / n) * A ≤ 2 * (1 - z) * z := by
      have hle := mul_le_mul_of_nonneg_left hA_le (show 0 ≤ 2 / n by positivity)
      rw [show (2 / n) * ((s : ℝ) * z) = 2 * ((s : ℝ) / n) * z by ring,
        show (s : ℝ) / n = 1 - z by linarith] at hle
      exact hle
    dsimp only [γ]; nlinarith [sq_nonneg (1 - z)]
  have hγ_dist : |γ - (z ^ 2 + (2 / n) * A - z / n)| ≤ 3 / n := by
    rw [show γ - (z ^ 2 + (2 / n) * A - z / n) = z / n by dsimp only [γ]; ring,
      abs_of_nonneg (div_nonneg hz0 hn_pos.le)]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hγ_quad : 2 * z * p - z ^ 2 + 2 * h * (q - p) = γ := by
    dsimp only [p, q, γ]; rw [huStar_sum, Nat.cast_sub hab]; ring
  have hfour_le : upperFourClassF p q h z ≤ splitProfile γ :=
    upperFourClassF_le_splitProfile hh0 hhz hz_lt.le hzp hpq hq1 hγ_quad
  have hobj_uStar_eq : thresholdTailObj N z uStar =
      (p - z) * psi z + (q - p) * psi h +
        z * ((1 / n) * ∑ i : Fin s,
          if 0 ≤ i.1 ∧ i.1 < a then
            (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
          else 0) +
        h * ((1 / n) * ∑ i : Fin s,
          if a ≤ i.1 ∧ i.1 < b then
            (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
          else 0) := by
    rw [thresholdTailObj_apply]
    change (1 / n) * ∑ i : Fin s,
      (psi (uStar i) + uStar i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n)))) = _
    have hpt : ∀ i : Fin s,
        psi (uStar i) + uStar i * ((z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))) =
          ((if i.1 < a then psi z else 0) + (if a ≤ i.1 ∧ i.1 < b then psi h else 0)) +
            (z * (if 0 ≤ i.1 ∧ i.1 < a then
                (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
              else 0) +
              h * (if a ≤ i.1 ∧ i.1 < b then
                (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
              else 0)) := by
      intro i
      obtain ⟨h1, h2, h3⟩ := hblocks i
      by_cases hia : i.1 < a
      · have hnot : ¬ (a ≤ i.1 ∧ i.1 < b) := by omega
        simp [hia, hnot, h1 hia]
      · by_cases hib : i.1 < b
        · have hge : a ≤ i.1 := by omega
          simp [hia, hge, hib, h2 hge hib]
        · simp [hia, hib, h3 (by omega), psi_apply]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, card_filter_lt s a (hab.trans hbs),
      card_filter_Ico s a b hbs, Nat.cast_sub hab, Finset.sum_filter]
    dsimp only [p, q]; ring
  have hriem1 := (abs_le.mp (abs_riemann_sum_sub_psi_le (n := N) (s := s) (l := 0) (r := a)
    (z := z) hn hz0 hzs.le (Nat.zero_le a) (hab.trans hbs))).2
  simp only [Nat.cast_zero, zero_div, add_zero] at hriem1
  have hriem2 := (abs_le.mp (abs_riemann_sum_sub_psi_le (n := N) (s := s) (l := a) (r := b)
    (z := z) hn hz0 hzs.le hab hbs)).2
  have h1_le : z * ((1 / n) * ∑ i : Fin s,
      if 0 ≤ i.1 ∧ i.1 < a then
        (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
      else 0) ≤ z * (psi p - psi z) + 3 * (1 / n) := by
    have hmul := mul_le_mul_of_nonneg_left (show (1 / n) * (∑ i : Fin s,
        if 0 ≤ i.1 ∧ i.1 < a then
          (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
        else 0) ≤ psi p - psi z + 3 * (1 / n) by linarith [show 3 / n = 3 * (1 / n) by ring]) hz0
    linarith [mul_le_of_le_one_left (show 0 ≤ 3 * (1 / n) by positivity) hz1]
  have h2_le : h * ((1 / n) * ∑ i : Fin s,
      if a ≤ i.1 ∧ i.1 < b then
        (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
      else 0) ≤ h * (psi q - psi p) + 3 * (1 / n) := by
    have hmul := mul_le_mul_of_nonneg_left (show (1 / n) * (∑ i : Fin s,
        if a ≤ i.1 ∧ i.1 < b then
          (z + (i.1 : ℝ) / n) * (2 - 3 * (z + (i.1 : ℝ) / n))
        else 0) ≤ psi q - psi p + 3 * (1 / n) by linarith [show 3 / n = 3 * (1 / n) by ring]) hh0
    linarith [mul_le_of_le_one_left (show 0 ≤ 3 * (1 / n) by positivity) (hhz.trans hz1)]
  have hfour_id : z ^ 3 * (1 - z) + ((p - z) * psi z + (q - p) * psi h +
      z * (psi p - psi z) + h * (psi q - psi p)) = upperFourClassF p q h z := by
    simp only [psi_apply, upperFourClassF_apply]; ring
  refine ⟨γ, hγ_mem, hγ_dist, ?_⟩
  have hδ_nn : 0 ≤ 1 / n := one_div_nonneg.mpr hn_pos.le
  linarith [show 10 / n = 10 * (1 / n) by ring]

/-! ### 4. Finite-$n$ Threshold Bound and Lemma 3.3 ($\limsup \le s(\beta)$) -/

/-- Quantitative finite-$n$ threshold upper bound: for any
nonempty finite threshold graph $G$ with $n = |V|$, $\beta_G = 2 e(G) / n^2$, and
$z = t / n$, there exists $\gamma \in [0, 1]$ with $|\gamma - \beta_G| \le 3 / n$ such that
$z^2 - z / n \le \beta_G$ and
$p(S_{2,1}, G) \le s(\gamma) + \max(0, z - 1/2)^2 + 15 / n$. -/
theorem threshold_s21Density_le_splitProfile_add_err {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsThresholdGraph)
    (hn : 0 < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
    let z : ℝ := (thresholdCliqueSize G : ℝ) / n
    ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      |γ - βG| ≤ 3 / n ∧
      z ^ 2 - z / n ≤ βG ∧
      s21Density G ≤ splitProfile γ + max 0 (z - 1 / 2) ^ 2 + 15 / n := by
  intro n βG z
  let N := Fintype.card V
  let t := thresholdCliqueSize G
  let s := thresholdTailSize G
  let u : Fin s → ℝ := fun i ↦ (thresholdTailDeg G i : ℝ) / n
  let A : ℝ := ∑ i : Fin s, u i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_le : t ≤ N := thresholdCliqueSize_le_card G
  have hts : t + s = N := by dsimp [t, s, N]; rw [thresholdTailSize_def]; omega
  have hz0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hzs : z + (s : ℝ) / n = 1 := by
    rw [show z + (s : ℝ) / n = ((t + s : ℕ) : ℝ) / n by dsimp only [z]; push_cast; ring,
      hts, div_self hn_pos.ne']
  have hu_mem : u ∈ cappedSimplex s z A := threshold_tail_vec_mem_cappedSimplex hG hn
  obtain ⟨hu_bds, _, _⟩ := mem_cappedSimplex_iff.mp hu_mem
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ (hu_bds i).1
  have hβG_eq : βG = z ^ 2 + (2 / n) * A - z / n := threshold_edgeDensity_eq hG hn
  have hz2_le : z ^ 2 - z / n ≤ βG := by linarith [mul_nonneg (show 0 ≤ 2 / n by positivity) hA0]
  have happrox := (abs_le.mp (abs_s21Density_sub_thresholdTailObj_le hG hn)).2
  change s21Density G - (z ^ 3 * (1 - z) + thresholdTailObj N z u) ≤ 5 / n at happrox
  by_cases hz : (1 : ℝ) / 3 ≤ z
  · obtain ⟨γ, hγ_mem, hγ_dist, htail⟩ := threshold_high_z_tail_le hn hz hzs hu_mem
    change _ ≤ _ at htail
    change z ^ 3 * (1 - z) + thresholdTailObj N z u ≤
        splitProfile γ + max 0 (z - 1 / 2) ^ 2 + 10 / n at htail
    rw [← hβG_eq] at hγ_dist
    exact ⟨γ, hγ_mem, hγ_dist, hz2_le, by linarith [show 5 / n + 10 / n = 15 / n by ring]⟩
  · obtain ⟨γ, hγ_mem, hγ_dist, htail⟩ :=
      threshold_low_z_tail_le hn hz0 (not_le.mp hz) hzs hu_mem
    change z ^ 3 * (1 - z) + thresholdTailObj N z u ≤ splitProfile γ + 10 / n at htail
    rw [← hβG_eq] at hγ_dist
    have hmax_nn : 0 ≤ max (0 : ℝ) (z - 1 / 2) ^ 2 := sq_nonneg _
    exact ⟨γ, hγ_mem, hγ_dist, hz2_le, by linarith [show 5 / n + 10 / n = 15 / n by ring]⟩

/-- **Lemma 3.3**: for $\beta \in [0, 1/4]$ and any sequence
$(G_n)$ of finite threshold graphs on `Fin n` with $2 e(G_n) / n^2 \to \beta$,
$\limsup_{n \to \infty} p(S_{2,1}, G_n) \le s(\beta)$. -/
theorem upper_threshold_branch_limsup_le {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4))
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hG : ∀ n : ℕ, (G n).IsThresholdGraph)
    (hedges : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β)) :
    Filter.limsup (fun n : ℕ ↦ s21Density (G n)) atTop ≤ splitProfile β := by
  classical
  let βn : ℕ → ℝ := fun n ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  let zn : ℕ → ℝ := fun n ↦ (thresholdCliqueSize (G n) : ℝ) / (n : ℝ)
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ.1, hβ.2.trans (by norm_num)⟩
  have hex : ∀ n : ℕ, ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ n →
        |γ - βn n| ≤ 3 / (n : ℝ) ∧
        zn n ^ 2 - zn n / (n : ℝ) ≤ βn n ∧
        s21Density (G n) ≤ splitProfile γ + max 0 (zn n - 1 / 2) ^ 2 + 15 / (n : ℝ) := by
    intro n
    by_cases hn : 1 ≤ n
    · have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
      obtain ⟨γ, hγ_mem, hγ_dist, hz2, hbd⟩ :=
        threshold_s21Density_le_splitProfile_add_err (hG n) (by omega : 0 < Fintype.card (Fin n))
      rw [hcard] at hγ_dist hz2 hbd
      exact ⟨γ, hγ_mem, fun _ ↦ ⟨hγ_dist, hz2, hbd⟩⟩
    · exact ⟨β, hβ_Icc, fun h ↦ absurd h hn⟩
  let γ : ℕ → ℝ := fun n ↦ Classical.choose (hex n)
  have hγ_spec : ∀ n : ℕ, γ n ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 ≤ n →
        |γ n - βn n| ≤ 3 / (n : ℝ) ∧
        zn n ^ 2 - zn n / (n : ℝ) ≤ βn n ∧
        s21Density (G n) ≤ splitProfile (γ n) + max 0 (zn n - 1 / 2) ^ 2 + 15 / (n : ℝ)) :=
    fun n ↦ Classical.choose_spec (hex n)
  let rhs : ℕ → ℝ := fun n ↦
    splitProfile (γ n) + max (0 : ℝ) (βn n - 1 / 4 + 1 / (n : ℝ)) ^ 2 + 15 / (n : ℝ)
  have hev : (fun n : ℕ ↦ s21Density (G n)) ≤ᶠ[atTop] rhs := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨_, hz2, hbd⟩ := (hγ_spec n).2 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hzn1 : zn n ≤ 1 := by
      dsimp only [zn]; rw [div_le_one hn_pos]
      exact Nat.cast_le.mpr ((thresholdCliqueSize_le_card (G n)).trans_eq (Fintype.card_fin n))
    have hmax_le : max (0 : ℝ) (zn n - 1 / 2) ≤ max (0 : ℝ) (βn n - 1 / 4 + 1 / (n : ℝ)) := by
      refine max_le (le_max_left _ _) ?_
      by_cases hzh : zn n ≤ 1 / 2
      · exact (show zn n - 1 / 2 ≤ 0 by linarith).trans (le_max_left _ _)
      · have hgt : 1 / 2 < zn n := not_le.mp hzh
        have hsq : zn n - 1 / 2 ≤ zn n ^ 2 - 1 / 4 := by nlinarith
        have hzn_div := div_le_div_of_nonneg_right hzn1 hn_pos.le
        exact (show zn n - 1 / 2 ≤ βn n - 1 / 4 + 1 / (n : ℝ) by linarith).trans
          (le_max_right _ _)
    have hsq_le := pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
    dsimp only [rhs]; linarith
  have hlim_inv : ∀ c : ℝ, Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := fun c ↦
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hγ_tendsto : Tendsto γ atTop (𝓝 β) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hedges.sub (hlim_inv 3))
      (by simpa only [add_zero] using hedges.add (hlim_inv 3)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      linarith [(abs_le.mp ((hγ_spec n).2 hn).1).1]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      linarith [(abs_le.mp ((hγ_spec n).2 hn).1).2]
  have hγ_within : Tendsto γ atTop (𝓝[Set.Icc (0 : ℝ) 1] β) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_tendsto
      (Filter.Eventually.of_forall fun n ↦ (hγ_spec n).1)
  have hlim_split : Tendsto (fun n : ℕ ↦ splitProfile (γ n)) atTop (𝓝 (splitProfile β)) :=
    (continuousOn_splitProfile β hβ_Icc).tendsto.comp hγ_within
  have hlim_pen : Tendsto (fun n : ℕ ↦ max (0 : ℝ) (βn n - 1 / 4 + 1 / (n : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦ βn n - 1 / 4 + 1 / (n : ℝ)) atTop (𝓝 (β - 1 / 4)) := by
      simpa only [add_zero] using (hedges.sub tendsto_const_nhds).add (hlim_inv 1)
    have hcont : Continuous (fun x : ℝ ↦ max (0 : ℝ) x ^ 2) := by fun_prop
    have hzero : max (0 : ℝ) (β - 1 / 4) ^ 2 = 0 := by
      rw [max_eq_left (by linarith [hβ.2])]; norm_num
    simpa only [Function.comp_def, hzero] using (hcont.tendsto (β - 1 / 4)).comp harg
  have hrhs : Tendsto rhs atTop (𝓝 (splitProfile β)) := by
    simpa only [add_zero, rhs] using (hlim_split.add hlim_pen).add (hlim_inv 15)
  have hcobu : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ s21Density (G n)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) <|
      Filter.Eventually.of_forall fun n ↦ by
        rw [s21Density_def]; exact SimpleGraph.semiInducedDensity_nonneg s21Star (G n)
  exact (Filter.limsup_le_limsup hev hcobu hrhs.isBoundedUnder_le).trans_eq hrhs.limsup_eq

/-- Convergent-limit corollary of `upper_threshold_branch_limsup_le`: if $p(S_{2,1}, G_n) \to L$
and $2 e(G_n) / n^2 \to \beta \in [0, 1/4]$ for a sequence of threshold graphs, then
$L \le s(\beta)$. -/
theorem upper_threshold_branch_limit_le {β L : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4))
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hG : ∀ n : ℕ, (G n).IsThresholdGraph)
    (hedges : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hlim : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L)) :
    L ≤ splitProfile β :=
  hlim.limsup_eq ▸ upper_threshold_branch_limsup_le hβ G hG hedges

/-- Normalized edge-density form of `upper_threshold_branch_limsup_le` when
`SimpleGraph.edgeDensityNormalized (G n)` converges to $\beta \in [0, 1/4]$. -/
theorem upper_threshold_branch_limsup_le_of_edgeDensityNormalized {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4))
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hG : ∀ n : ℕ, (G n).IsThresholdGraph)
    (hedges : Tendsto (fun n : ℕ ↦ SimpleGraph.edgeDensityNormalized (G n)) atTop (𝓝 β)) :
    Filter.limsup (fun n : ℕ ↦ s21Density (G n)) atTop ≤ splitProfile β := by
  have hcard : Tendsto (fun n : ℕ ↦ Fintype.card (Fin n)) atTop atTop := by
    rw [show (fun n : ℕ ↦ Fintype.card (Fin n)) = id from funext Fintype.card_fin]
    exact tendsto_id
  have hedges' :=
    (SimpleGraph.tendsto_edgeDensityNormalized_iff_two_mul_div_sq G hcard).mp hedges
  exact upper_threshold_branch_limsup_le hβ G hG (by simpa only [Fintype.card_fin] using hedges')

/-- Normalized edge-density form of `upper_threshold_branch_limit_le` when
`SimpleGraph.edgeDensityNormalized (G n)` converges to $\beta \in [0, 1/4]$ and
$p(S_{2,1}, G_n) \to L$. -/
theorem upper_threshold_branch_limit_le_of_edgeDensityNormalized {β L : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4))
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hG : ∀ n : ℕ, (G n).IsThresholdGraph)
    (hedges : Tendsto (fun n : ℕ ↦ SimpleGraph.edgeDensityNormalized (G n)) atTop (𝓝 β))
    (hlim : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L)) :
    L ≤ splitProfile β :=
  hlim.limsup_eq ▸ upper_threshold_branch_limsup_le_of_edgeDensityNormalized hβ G hG hedges

end Papers.arxiv_2606_23351

end
