module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Nguyen Hong Phuc, "An
   Epidemic Threshold Set for Networks", arXiv:2607.14048 (v1),
   https://arxiv.org/abs/2607.14048v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2607_14048.SISThreshold

/-!
# Positive Endemic Equilibrium, Remark 2 Propagation, and Global Convergence

This module formalizes positive infection propagation (Remark 2, Section 4.3) and global
asymptotic convergence to the unique positive endemic equilibrium `p* ∈ (0, 1]^V` in the
supercritical regime `τ < β / δ` with `0 < β ≤ 1` and `0 < δ < 1`:

1. **Graph-distance positivity propagation (Remark 2, line 530)**:
   one-step neighbor transmission `sisStep_pos_of_adj`, self-persistence `sisStep_pos_of_pos`
   (`δ < 1`), propagation to vertex `v` at time `G.dist s v` and all `t ≥ G.dist s v`, and
   eventual global positivity `sisTrajectory_pos_of_connected` from any nonzero seed.
2. **Strict subhomogeneity and uniqueness of positive fixed points**:
   on any nontrivial connected graph with `0 < β ≤ 1` and `0 ≤ δ < 1`, `sisStep G β δ` is
   strictly subhomogeneous on `(0, 1]^V` and therefore admits at most one nonzero fixed point in
   `[0, 1]^V`.
3. **Endemic equilibrium and global convergence**:
   `sisEndemicEquilibrium G β δ := fun i ↦ ⨅ t, sisTrajectory G β δ (fun _ ↦ 1) t i` defines a
   positive fixed point in `(0, 1]^V` whenever `τ < β / δ` (`0 < δ ≤ 1`), and for `0 < δ < 1`
   every trajectory with a nonzero initial seed converges globally to `sisEndemicEquilibrium`.

## Main declarations

- **Remark 2 propagation**: `sisStep_pos_of_adj`, `sisStep_pos_of_pos`,
  `sisTrajectory_pos_at_dist`, `sisTrajectory_pos_of_dist_le`, `sisTrajectory_pos_of_connected`.
- **Strict subhomogeneity & fixed-point uniqueness**: `sisStep_strict_subhomogeneous`,
  `sisStep_eq_fixedPt_of_pos`.
- **Endemic equilibrium & global convergence**: `sisEndemicEquilibrium`,
  `sisEndemicEquilibrium_def`, `sisEndemicEquilibrium_mem_Ioc`,
  `tendsto_sisTrajectory_ones_endemicEquilibrium`, `sisEndemicEquilibrium_fixedPt`,
  `sisEndemicEquilibrium_unique`, `sisEndemicEquilibrium_unique_of_nonzero`,
  `Connected.tendsto_sisTrajectory_endemicEquilibrium`.

## Source correspondence

Corresponds to `Dung-Phuc-Eidt2026.tex`:
- Section 2.2 (`\label{threshold}` (ii), lines 254–260) and Section 4.3 Case 2 (`p*`, lines
  505–528): `sisEndemicEquilibrium`, `sisEndemicEquilibrium_fixedPt`,
  `sisEndemicEquilibrium_unique`, `Connected.tendsto_sisTrajectory_endemicEquilibrium`.
- Section 4.3 Remark 2 (lines 529–531): `sisStep_pos_of_adj`, `sisStep_pos_of_pos`,
  `sisTrajectory_pos_at_dist`, `sisTrajectory_pos_of_dist_le`, `sisTrajectory_pos_of_connected`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14048

open SimpleGraph Matrix Filter
open scoped Matrix

/-! ### 1. Graph-Distance Positivity Propagation (Remark 2) -/

section PositivityPropagation

variable {V : Type*} [Fintype V]

/-- One-step neighbor transmission positivity: if `G.Adj u v`, `0 < β ≤ 1`, `0 ≤ δ ≤ 1`,
`p ∈ [0, 1]^V`, and `0 < p u`, then `0 < sisStep G β δ p v`. -/
theorem sisStep_pos_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) {u v : V} (huv : G.Adj u v) (hu : 0 < p u) :
    0 < sisStep G β δ p v := by
  rw [sisStep_def]
  have hpv := hp v
  have hcoeff₀ : 0 ≤ (1 - p v) + δ * p v := by
    have : 0 ≤ δ * p v := mul_nonneg hδ₀ hpv.1
    linarith [hpv.2]
  have hcoeff₁ : (1 - p v) + δ * p v ≤ 1 := by nlinarith [hpv.1, hδ₁]
  have hzeta₀ : 0 ≤ uninfectedAdjMatrixProb G β p v :=
    uninfectedAdjMatrixProb_nonneg G hβ₀.le hβ₁ hp v
  have hzeta_le : uninfectedAdjMatrixProb G β p v ≤ 1 - β * p u :=
    uninfectedAdjMatrixProb_le_one_sub_of_adj G hβ₀.le hβ₁ hp huv.symm
  have hβu_pos : 0 < β * p u := mul_pos hβ₀ hu
  have hzeta_lt : uninfectedAdjMatrixProb G β p v < 1 := by linarith
  nlinarith

/-- One-step self-persistence positivity when `δ < 1`: if `0 ≤ β ≤ 1`, `0 ≤ δ < 1`,
`p ∈ [0, 1]^V`, and `0 < p i`, then `0 < sisStep G β δ p i`. -/
theorem sisStep_pos_of_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) {i : V} (hi : 0 < p i) :
    0 < sisStep G β δ p i := by
  rw [sisStep_def]
  have hpi := hp i
  have hcoeff₀ : 0 ≤ (1 - p i) + δ * p i := by
    have : 0 ≤ δ * p i := mul_nonneg hδ₀ hpi.1
    linarith [hpi.2]
  have hcoeff_lt : (1 - p i) + δ * p i < 1 := by nlinarith [hδ₁, hi]
  have hzeta₀ : 0 ≤ uninfectedAdjMatrixProb G β p i :=
    uninfectedAdjMatrixProb_nonneg G hβ₀ hβ₁ hp i
  have hzeta₁ : uninfectedAdjMatrixProb G β p i ≤ 1 :=
    uninfectedAdjMatrixProb_le_one G hβ₀ hβ₁ hp i
  nlinarith

/-- Graph-distance positivity propagation: if `0 < β ≤ 1`, `0 ≤ δ ≤ 1`, `p₀ ∈ [0, 1]^V`,
`0 < p₀ s`, and `v` is reachable from `s`, then at exact graph-distance time `t = G.dist s v`
node `v` satisfies `0 < sisTrajectory G β δ p₀ (G.dist s v) v`. -/
theorem sisTrajectory_pos_at_dist (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) {s v : V} (hs : 0 < p₀ s)
    (hr : G.Reachable s v) :
    0 < sisTrajectory G β δ p₀ (G.dist s v) v := by
  suffices h : ∀ (d : ℕ) (w : V), G.Reachable s w → G.dist s w = d →
      0 < sisTrajectory G β δ p₀ d w from h (G.dist s v) v hr rfl
  intro d
  induction d with
  | zero =>
    intro w hrw hdist
    obtain rfl := hrw.dist_eq_zero_iff.mp hdist
    simpa using hs
  | succ d ih =>
    intro w hrw hdist
    obtain ⟨p, hp_len⟩ := hrw.exists_walk_length_eq_dist
    rw [hdist] at hp_len
    have hrev_len : p.reverse.length = d + 1 := by simpa using hp_len
    cases hrev : p.reverse with
    | nil =>
      rw [hrev] at hrev_len
      simp at hrev_len
    | @cons _ u _ hwu q =>
      have hq_len : q.length = d := by
        rw [hrev, Walk.length_cons] at hrev_len
        omega
      have hru : G.Reachable s u := q.reverse.reachable
      have hdu_le : G.dist s u ≤ d := by simpa [hq_len] using G.dist_le q.reverse
      have hduv : G.dist u w = 1 := G.dist_eq_one_iff_adj.mpr hwu.symm
      have htri : G.dist s w ≤ G.dist s u + G.dist u w := hru.dist_triangle_left w
      have hdu : G.dist s u = d := by omega
      rw [sisTrajectory_succ]
      exact sisStep_pos_of_adj G hβ₀ hβ₁ hδ₀ hδ₁
        (sisTrajectory_mem_Icc G hβ₀.le hβ₁ hδ₀ hδ₁ hp₀ d) hwu.symm (ih u hru hdu)

/-- Persistent graph-distance positivity: if `0 < β ≤ 1`, `0 ≤ δ < 1`, `p₀ ∈ [0, 1]^V`,
`0 < p₀ s`, `G.Reachable s v`, and `G.dist s v ≤ t`, then
`0 < sisTrajectory G β δ p₀ t v`. -/
theorem sisTrajectory_pos_of_dist_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) {s v : V} (hs : 0 < p₀ s)
    (hr : G.Reachable s v) {t : ℕ} (ht : G.dist s v ≤ t) :
    0 < sisTrajectory G β δ p₀ t v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => simpa using sisTrajectory_pos_at_dist G hβ₀ hβ₁ hδ₀ hδ₁.le hp₀ hs hr
  | succ k ih =>
    rw [← Nat.add_assoc, sisTrajectory_succ]
    exact sisStep_pos_of_pos G hβ₀.le hβ₁ hδ₀ hδ₁
      (sisTrajectory_mem_Icc G hβ₀.le hβ₁ hδ₀ hδ₁.le hp₀ (G.dist s v + k)) ih

/-- Eventual strict positivity across the entire connected graph from any nonzero initial seed
when `0 < β ≤ 1` and `0 ≤ δ < 1`. -/
theorem sisTrajectory_pos_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) (hseed : ∃ s, 0 < p₀ s) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ v : V, 0 < sisTrajectory G β δ p₀ t v := by
  classical
  obtain ⟨s, hs⟩ := hseed
  refine ⟨Finset.univ.sup (fun v : V ↦ G.dist s v), fun t ht v ↦ ?_⟩
  have hdv : G.dist s v ≤ t :=
    (Finset.le_sup (f := fun v : V ↦ G.dist s v) (Finset.mem_univ v)).trans ht
  exact sisTrajectory_pos_of_dist_le G hβ₀ hβ₁ hδ₀ hδ₁ hp₀ hs (hG s v) hdv

end PositivityPropagation

/-! ### 2. Strict Subhomogeneity and Fixed-Point Uniqueness -/

section StrictSubhomogeneity

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma exists_adj_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (i : V) : ∃ k : V, G.Adj i k := by
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨w⟩ := hG i j
  cases w with
  | nil => exact absurd rfl hij
  | cons hadj _ => exact ⟨_, hadj⟩

omit [Fintype V] in
private lemma adjMatrix_nonneg_entry_eq (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ G.adjMatrix ℝ i j := by
  simp only [adjMatrix_apply]
  split_ifs <;> norm_num

omit [Fintype V] in
private lemma adjMatrix_le_one_entry_eq (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    G.adjMatrix ℝ i j ≤ 1 := by
  simp only [adjMatrix_apply]
  split_ifs <;> norm_num

private lemma prod_one_sub_le_one {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    (hy₀ : ∀ j ∈ s, 0 ≤ y j) (hy₁ : ∀ j ∈ s, y j ≤ 1) :
    ∏ j ∈ s, (1 - y j) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hx₀ : 0 ≤ y x := hy₀ x (Finset.mem_insert_self x s)
    have hx₁ : y x ≤ 1 := hy₁ x (Finset.mem_insert_self x s)
    have hs₀ : ∀ j ∈ s, 0 ≤ y j := fun j hj ↦ hy₀ j (Finset.mem_insert_of_mem hj)
    have hs₁ : ∀ j ∈ s, y j ≤ 1 := fun j hj ↦ hy₁ j (Finset.mem_insert_of_mem hj)
    have hnn : 0 ≤ ∏ j ∈ s, (1 - y j) :=
      Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hs₁ j hj)
    have hle := ih hs₀ hs₁
    nlinarith

private lemma prod_one_sub_scaled_le {ι : Type*} (s : Finset ι) (y : ι → ℝ) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hy₀ : ∀ j ∈ s, 0 ≤ y j) (hy₁ : ∀ j ∈ s, y j ≤ 1) :
    ∏ j ∈ s, (1 - c * y j) ≤ (1 - c) + c * ∏ j ∈ s, (1 - y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx₀ : 0 ≤ y x := hy₀ x (Finset.mem_insert_self x s)
    have hs₀ : ∀ j ∈ s, 0 ≤ y j := fun j hj ↦ hy₀ j (Finset.mem_insert_of_mem hj)
    have hs₁ : ∀ j ∈ s, y j ≤ 1 := fun j hj ↦ hy₁ j (Finset.mem_insert_of_mem hj)
    have hprod_le : ∏ j ∈ s, (1 - y j) ≤ 1 := prod_one_sub_le_one s y hs₀ hs₁
    have hcx₀ : 0 ≤ 1 - c * y x := by
      have hx₁ : y x ≤ 1 := hy₁ x (Finset.mem_insert_self x s)
      nlinarith
    have hrec := ih hs₀ hs₁
    have hgap :
        (1 - c * y x) * ((1 - c) + c * ∏ j ∈ s, (1 - y j)) ≤
          (1 - c) + c * ((1 - y x) * ∏ j ∈ s, (1 - y j)) := by
      have hid :
          ((1 - c) + c * ((1 - y x) * ∏ j ∈ s, (1 - y j))) -
            (1 - c * y x) * ((1 - c) + c * ∏ j ∈ s, (1 - y j)) =
          c * (1 - c) * y x * (1 - ∏ j ∈ s, (1 - y j)) := by ring
      have hterm : 0 ≤ c * (1 - c) * y x * (1 - ∏ j ∈ s, (1 - y j)) :=
        mul_nonneg (mul_nonneg (mul_nonneg hc₀ (sub_nonneg.mpr hc₁)) hx₀) (sub_nonneg.mpr hprod_le)
      linarith
    exact (mul_le_mul_of_nonneg_left hrec hcx₀).trans hgap

/-- Strict subhomogeneity of `sisStep G β δ` on `(0, 1]^V` whenever `G` is connected on a
nontrivial vertex type, `0 < β ≤ 1`, `0 ≤ δ < 1`, and `c ∈ (0, 1)`. -/
theorem sisStep_strict_subhomogeneous [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Ioc 0 1) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) (i : V) :
    c * sisStep G β δ p i < sisStep G β δ (c • p) i := by
  have hp_Icc : ∀ j, p j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hp j).1.le, (hp j).2⟩
  obtain ⟨k, hik⟩ := exists_adj_of_connected hG i
  have hB_lt : uninfectedAdjMatrixProb G β p i < 1 := by
    have hk_le := uninfectedAdjMatrixProb_le_one_sub_of_adj G hβ₀.le hβ₁ hp_Icc hik
    have hpos : 0 < β * p k := mul_pos hβ₀ (hp k).1
    linarith
  rw [sisStep_def, sisStep_def, uninfectedAdjMatrixProb_def]
  have hzeta_smul :
      uninfectedAdjMatrixProb G β (c • p) i =
        ∏ j : V, (1 - c * (β * G.adjMatrix ℝ i j * p j)) := by
    rw [uninfectedAdjMatrixProb_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hzeta_smul]
  have hprod_le :
      (∏ j : V, (1 - c * (β * G.adjMatrix ℝ i j * p j))) ≤
        (1 - c) + c * ∏ j : V, (1 - β * G.adjMatrix ℝ i j * p j) := by
    refine prod_one_sub_scaled_le Finset.univ (fun j ↦ β * G.adjMatrix ℝ i j * p j)
      hc₀.le hc₁.le (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · exact mul_nonneg (mul_nonneg hβ₀.le (adjMatrix_nonneg_entry_eq G i j)) (hp_Icc j).1
    · have hAnn := adjMatrix_nonneg_entry_eq G i j
      have hA := adjMatrix_le_one_entry_eq G i j
      have hβA : β * G.adjMatrix ℝ i j ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hβ₀.le hAnn, (hp_Icc j).1, (hp_Icc j).2]
  set B : ℝ := ∏ j : V, (1 - β * G.adjMatrix ℝ i j * p j)
  have hB_lt' : B < 1 := by simpa [B, uninfectedAdjMatrixProb_def] using hB_lt
  have hy_pos : 0 < (1 - δ) * p i := mul_pos (sub_pos.mpr hδ₁) (hp i).1
  have hy_le : (1 - δ) * p i ≤ 1 := by nlinarith [(hp_Icc i).1, (hp_Icc i).2, hδ₀]
  have hcoeff_eq : (1 - (c • p) i) + δ * (c • p) i = 1 - c * ((1 - δ) * p i) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hcoeff_p : (1 - p i) + δ * p i = 1 - (1 - δ) * p i := by ring
  have hcoeff_nonneg : 0 ≤ 1 - c * ((1 - δ) * p i) := by nlinarith
  have hmul :
      (1 - c * ((1 - δ) * p i)) * (∏ j : V, (1 - c * (β * G.adjMatrix ℝ i j * p j))) ≤
        (1 - c * ((1 - δ) * p i)) * ((1 - c) + c * B) :=
    mul_le_mul_of_nonneg_left hprod_le hcoeff_nonneg
  have hgap :
      (1 - c * ((1 - δ) * p i)) * ((1 - c) + c * B) <
        (1 - c) + c * ((1 - (1 - δ) * p i) * B) := by
    have hid :
        ((1 - c) + c * ((1 - (1 - δ) * p i) * B)) -
          (1 - c * ((1 - δ) * p i)) * ((1 - c) + c * B) =
        c * (1 - c) * ((1 - δ) * p i) * (1 - B) := by ring
    have hstrict : 0 < c * (1 - c) * ((1 - δ) * p i) * (1 - B) :=
      mul_pos (mul_pos (mul_pos hc₀ (sub_pos.mpr hc₁)) hy_pos) (sub_pos.mpr hB_lt')
    linarith
  rw [hcoeff_eq, hcoeff_p]
  linarith [hmul.trans_lt hgap]

private lemma fixedPt_le_of_pos [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {p q : V → ℝ} (hp : ∀ j, p j ∈ Set.Ioc 0 1) (hq : ∀ j, q j ∈ Set.Ioc 0 1)
    (hp_fix : sisStep G β δ p = p) (hq_fix : sisStep G β δ q = q) :
    ∀ i, p i ≤ q i := by
  classical
  have : Nonempty V := hG.nonempty
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  let f : V → ℝ := fun i ↦ q i / p i
  obtain ⟨i₁, _, hi₁_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  set α : ℝ := Finset.univ.inf' Finset.univ_nonempty f
  have hα_pos : 0 < α :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ div_pos (hq j).1 (hp j).1
  have hα_lt : α < 1 := by
    have hle : α ≤ q i₀ / p i₀ := Finset.inf'_le f (Finset.mem_univ i₀)
    have hdiv_lt : q i₀ / p i₀ < 1 := (div_lt_one (hp i₀).1).mpr hi₀
    exact hle.trans_lt hdiv_lt
  have hαp_le_q : ∀ j, (α • p) j ≤ q j := by
    intro j
    have hle : α ≤ q j / p j := Finset.inf'_le f (Finset.mem_univ j)
    have hmul := (le_div_iff₀ (hp j).1).mp hle
    simpa [Pi.smul_apply, smul_eq_mul] using hmul
  have hαp_eq : α * p i₁ = q i₁ := by
    have h_eq : α = q i₁ / p i₁ := hi₁_eq
    rw [h_eq, div_mul_cancel₀ _ (hp i₁).1.ne']
  have hstrict :=
    sisStep_strict_subhomogeneous hG hβ₀ hβ₁ hδ₀ hδ₁ hp hα_pos hα_lt i₁
  have hmono :=
    sisStep_mono G hβ₀.le hβ₁ hδ₀ hδ₁.le (fun j ↦ ⟨(hq j).1.le, (hq j).2⟩) hαp_le_q i₁
  have hp_i₁ : sisStep G β δ p i₁ = p i₁ := congrFun hp_fix i₁
  have hq_i₁ : sisStep G β δ q i₁ = q i₁ := congrFun hq_fix i₁
  rw [hp_i₁] at hstrict
  rw [hq_i₁] at hmono
  linarith [hstrict.trans_le hmono]

/-- Uniqueness of positive fixed points of `sisStep G β δ` in `(0, 1]^V` whenever `G` is
connected on a nontrivial vertex type, `0 < β ≤ 1`, and `0 ≤ δ < 1`. -/
theorem sisStep_eq_fixedPt_of_pos [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {p q : V → ℝ} (hp : ∀ j, p j ∈ Set.Ioc 0 1) (hq : ∀ j, q j ∈ Set.Ioc 0 1)
    (hp_fix : sisStep G β δ p = p) (hq_fix : sisStep G β δ q = q) :
    p = q := by
  ext i
  exact le_antisymm
    (fixedPt_le_of_pos hG hβ₀ hβ₁ hδ₀ hδ₁ hp hq hp_fix hq_fix i)
    (fixedPt_le_of_pos hG hβ₀ hβ₁ hδ₀ hδ₁ hq hp hq_fix hp_fix i)

end StrictSubhomogeneity

/-! ### 3. Positive Endemic Equilibrium and Global Convergence -/

section EndemicEquilibrium

variable {V : Type*} [Fintype V]

/-- The canonical positive endemic equilibrium `p*` of the discrete-time SIS model, constructed as
the coordinatewise infimum `⨅ t, sisTrajectory G β δ (fun _ ↦ 1) t i` of the descending
trajectory initialized at `p₀ ≡ 1`. -/
noncomputable def sisEndemicEquilibrium (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) : V → ℝ :=
  fun i ↦ ⨅ t : ℕ, sisTrajectory G β δ (fun _ ↦ 1) t i

/-- Definitional expansion of `sisEndemicEquilibrium`. -/
theorem sisEndemicEquilibrium_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (i : V) :
    sisEndemicEquilibrium G β δ i = ⨅ t : ℕ, sisTrajectory G β δ (fun _ ↦ 1) t i := by
  rfl

omit [Fintype V] in
private lemma ones_mem_Icc (_ : V) : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨zero_le_one, le_rfl⟩

/-- When `β / δ > τ` on a nontrivial connected graph (`0 ≤ β ≤ 1`, `0 < δ ≤ 1`),
`sisEndemicEquilibrium G β δ` lies strictly in `(0, 1]^V`. -/
theorem sisEndemicEquilibrium_mem_Ioc [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hgt : globalEpidemicThreshold G < effectiveSpreadingRate β δ) (i : V) :
    sisEndemicEquilibrium G β δ i ∈ Set.Ioc 0 1 := by
  obtain ⟨u₀, hu₀_Ioc, hu₀_step⟩ :=
    Connected.exists_pos_subsolution_sisStep hG hβ₀ hβ₁ hδ₀ hδ₁ hgt
  have hu₀_Icc : ∀ j, u₀ j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hu₀_Ioc j).1.le, (hu₀_Ioc j).2⟩
  have hmono_u := sisTrajectory_mono_of_le_step G hβ₀ hβ₁ hδ₀.le hδ₁ hu₀_Icc hu₀_step i
  have hle_traj : ∀ t : ℕ, u₀ i ≤ sisTrajectory G β δ (fun _ ↦ 1) t i := by
    intro t
    have h1 : u₀ i ≤ sisTrajectory G β δ u₀ t i := by
      have h0 := hmono_u (Nat.zero_le t)
      dsimp only at h0
      rwa [sisTrajectory_zero] at h0
    have h2 : sisTrajectory G β δ u₀ t i ≤ sisTrajectory G β δ (fun _ ↦ 1) t i :=
      sisTrajectory_mono_init G hβ₀ hβ₁ hδ₀.le hδ₁ ones_mem_Icc (fun j ↦ (hu₀_Ioc j).2) t i
    exact h1.trans h2
  rw [sisEndemicEquilibrium_def]
  refine ⟨(hu₀_Ioc i).1.trans_le (le_ciInf hle_traj), ?_⟩
  have h0 : sisTrajectory G β δ (fun _ ↦ 1) 0 i = 1 := by rw [sisTrajectory_zero]
  have hbdd : BddBelow (Set.range fun t : ℕ ↦ sisTrajectory G β δ (fun _ ↦ 1) t i) :=
    ⟨0, fun _ ⟨t, ht⟩ ↦ ht ▸ (sisTrajectory_mem_Icc G hβ₀ hβ₁ hδ₀.le hδ₁ ones_mem_Icc t i).1⟩
  exact (ciInf_le hbdd 0).trans_eq h0

/-- The descending trajectory initialized at `p₀ ≡ 1` converges to `sisEndemicEquilibrium G β δ`
when `β, δ ∈ [0, 1]`. -/
theorem tendsto_sisTrajectory_ones_endemicEquilibrium (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    Tendsto (fun t ↦ sisTrajectory G β δ (fun _ ↦ 1) t)
      atTop (nhds (sisEndemicEquilibrium G β δ)) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [sisEndemicEquilibrium_def]
  have hant : Antitone (fun t ↦ sisTrajectory G β δ (fun _ ↦ 1) t i) :=
    sisTrajectory_antitone_of_step_le G hβ₀ hβ₁ hδ₀ hδ₁ ones_mem_Icc
      (fun j ↦ sisStep_le_one G hβ₀ hβ₁ hδ₀ ones_mem_Icc j) i
  have hbdd : BddBelow (Set.range fun t ↦ sisTrajectory G β δ (fun _ ↦ 1) t i) :=
    ⟨0, fun _ ⟨t, ht⟩ ↦ ht ▸ (sisTrajectory_mem_Icc G hβ₀ hβ₁ hδ₀ hδ₁ ones_mem_Icc t i).1⟩
  exact tendsto_atTop_ciInf hant hbdd

/-- `sisEndemicEquilibrium G β δ` is a fixed point of `sisStep G β δ`. -/
theorem sisEndemicEquilibrium_fixedPt (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    sisStep G β δ (sisEndemicEquilibrium G β δ) = sisEndemicEquilibrium G β δ := by
  have hlim : Tendsto (fun t ↦ sisTrajectory G β δ (fun _ ↦ 1) t)
      atTop (nhds (sisEndemicEquilibrium G β δ)) :=
    tendsto_sisTrajectory_ones_endemicEquilibrium G hβ₀ hβ₁ hδ₀ hδ₁
  have hshift : Tendsto (fun t ↦ sisTrajectory G β δ (fun _ ↦ 1) (t + 1))
      atTop (nhds (sisEndemicEquilibrium G β δ)) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hstep : Tendsto (fun t ↦ sisTrajectory G β δ (fun _ ↦ 1) (t + 1))
      atTop (nhds (sisStep G β δ (sisEndemicEquilibrium G β δ))) := by
    simpa only [sisTrajectory_succ, Function.comp_def] using
      (sisStep_continuous G β δ).continuousAt.tendsto.comp hlim
  exact tendsto_nhds_unique hstep hshift

/-- Uniqueness of `sisEndemicEquilibrium`: every fixed point `q ∈ (0, 1]^V` of `sisStep G β δ`
equals `sisEndemicEquilibrium G β δ` when `G` is connected on a nontrivial vertex type,
`0 < β ≤ 1`, `0 < δ < 1`, and `τ < β / δ`. -/
theorem sisEndemicEquilibrium_unique [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hgt : globalEpidemicThreshold G < effectiveSpreadingRate β δ)
    {q : V → ℝ} (hq : ∀ j, q j ∈ Set.Ioc 0 1) (hq_fix : sisStep G β δ q = q) :
    q = sisEndemicEquilibrium G β δ :=
  sisStep_eq_fixedPt_of_pos hG hβ₀ hβ₁ hδ₀.le hδ₁ hq
    (sisEndemicEquilibrium_mem_Ioc hG hβ₀.le hβ₁ hδ₀ hδ₁.le hgt)
    hq_fix (sisEndemicEquilibrium_fixedPt G hβ₀.le hβ₁ hδ₀.le hδ₁.le)

/-- Any nonzero fixed point `q ∈ [0, 1]^V` (`∃ s, 0 < q s`) of `sisStep G β δ` automatically
satisfies `q > 0` everywhere and hence equals `sisEndemicEquilibrium G β δ`. -/
theorem sisEndemicEquilibrium_unique_of_nonzero [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hgt : globalEpidemicThreshold G < effectiveSpreadingRate β δ)
    {q : V → ℝ} (hq : ∀ j, q j ∈ Set.Icc 0 1) (hseed : ∃ s, 0 < q s)
    (hq_fix : sisStep G β δ q = q) :
    q = sisEndemicEquilibrium G β δ := by
  have htraj_eq : ∀ t : ℕ, sisTrajectory G β δ q t = q := by
    intro t
    induction t with
    | zero => rw [sisTrajectory_zero]
    | succ t ih => rw [sisTrajectory_succ, ih, hq_fix]
  obtain ⟨T, hT⟩ := sisTrajectory_pos_of_connected G hG hβ₀ hβ₁ hδ₀.le hδ₁ hq hseed
  have hq_Ioc : ∀ j, q j ∈ Set.Ioc 0 1 := fun j ↦
    ⟨by simpa [htraj_eq T] using hT T le_rfl j, (hq j).2⟩
  exact sisEndemicEquilibrium_unique hG hβ₀ hβ₁ hδ₀ hδ₁ hgt hq_Ioc hq_fix

private lemma sisTrajectory_add_left (G : SimpleGraph V) [DecidableRel G.Adj] (β δ : ℝ)
    (p₀ : V → ℝ) (T k : ℕ) :
    sisTrajectory G β δ p₀ (k + T) =
      sisTrajectory G β δ (sisTrajectory G β δ p₀ T) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, sisTrajectory_succ, sisTrajectory_succ, ih]

/-- Global asymptotic convergence to the unique positive endemic equilibrium
`sisEndemicEquilibrium G β δ`: on any connected finite graph with `|V| ≥ 2`, when `0 < β ≤ 1`,
`0 < δ < 1`, and `τ < β / δ`, every trajectory starting from `p₀ ∈ [0, 1]^V` with at least one
initially positive node (`∃ s, 0 < p₀ s`) converges to `sisEndemicEquilibrium G β δ`. -/
theorem Connected.tendsto_sisTrajectory_endemicEquilibrium [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hgt : globalEpidemicThreshold G < effectiveSpreadingRate β δ)
    {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) (hseed : ∃ s, 0 < p₀ s) :
    Tendsto (fun t ↦ sisTrajectory G β δ p₀ t) atTop (nhds (sisEndemicEquilibrium G β δ)) := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨T, hT⟩ := sisTrajectory_pos_of_connected G hG hβ₀ hβ₁ hδ₀.le hδ₁ hp₀ hseed
  let pT : V → ℝ := sisTrajectory G β δ p₀ T
  have hpT_Ioc : ∀ j, pT j ∈ Set.Ioc 0 1 := fun j ↦
    ⟨hT T le_rfl j, (sisTrajectory_mem_Icc G hβ₀.le hβ₁ hδ₀.le hδ₁.le hp₀ T j).2⟩
  let pStar : V → ℝ := sisEndemicEquilibrium G β δ
  have hpStar_Ioc : ∀ j, pStar j ∈ Set.Ioc 0 1 :=
    sisEndemicEquilibrium_mem_Ioc hG hβ₀.le hβ₁ hδ₀ hδ₁.le hgt
  let r : V → ℝ := fun j ↦ pT j / pStar j
  set c : ℝ := min (1 / 2) (Finset.univ.inf' Finset.univ_nonempty r)
  have hr_pos : 0 < Finset.univ.inf' Finset.univ_nonempty r :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
      div_pos (hpT_Ioc j).1 (hpStar_Ioc j).1
  have hc₀ : 0 < c := lt_min (by norm_num) hr_pos
  have hc₁ : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hcp_le_pT : ∀ j, (c • pStar) j ≤ pT j := by
    intro j
    have hle : c ≤ pT j / pStar j :=
      (min_le_right _ _).trans (Finset.inf'_le r (Finset.mem_univ j))
    have hmul := (le_div_iff₀ (hpStar_Ioc j).1).mp hle
    simpa [Pi.smul_apply, smul_eq_mul] using hmul
  have hcp_Icc : ∀ j, (c • pStar) j ∈ Set.Icc 0 1 := fun j ↦
    ⟨mul_nonneg hc₀.le (hpStar_Ioc j).1.le, (hcp_le_pT j).trans (hpT_Ioc j).2⟩
  have hcp_step : ∀ j, (c • pStar) j ≤ sisStep G β δ (c • pStar) j := by
    intro j
    have hfix : sisStep G β δ pStar j = pStar j :=
      congrFun (sisEndemicEquilibrium_fixedPt G hβ₀.le hβ₁ hδ₀.le hδ₁.le) j
    have hsub := sisStep_subhomogeneous G hβ₀.le hβ₁ hδ₀.le hδ₁.le
      (fun l ↦ ⟨(hpStar_Ioc l).1.le, (hpStar_Ioc l).2⟩) hc₀.le hc₁.le j
    simpa [Pi.smul_apply, smul_eq_mul, hfix] using hsub
  have hcp_mono : ∀ i, Monotone (fun k ↦ sisTrajectory G β δ (c • pStar) k i) :=
    sisTrajectory_mono_of_le_step G hβ₀.le hβ₁ hδ₀.le hδ₁.le hcp_Icc hcp_step
  let limLow : V → ℝ := fun i ↦ ⨆ k : ℕ, sisTrajectory G β δ (c • pStar) k i
  have hlow_tendsto : Tendsto (fun k ↦ sisTrajectory G β δ (c • pStar) k) atTop (nhds limLow) := by
    rw [tendsto_pi_nhds]
    intro i
    have hbdd : BddAbove (Set.range fun k ↦ sisTrajectory G β δ (c • pStar) k i) :=
      ⟨1, fun _ ⟨k, hk⟩ ↦
        hk ▸ (sisTrajectory_mem_Icc G hβ₀.le hβ₁ hδ₀.le hδ₁.le hcp_Icc k i).2⟩
    exact tendsto_atTop_ciSup (hcp_mono i) hbdd
  have hlow_fix : sisStep G β δ limLow = limLow := by
    have hshift : Tendsto (fun k ↦ sisTrajectory G β δ (c • pStar) (k + 1)) atTop (nhds limLow) :=
      hlow_tendsto.comp (tendsto_add_atTop_nat 1)
    have hstep : Tendsto (fun k ↦ sisTrajectory G β δ (c • pStar) (k + 1))
        atTop (nhds (sisStep G β δ limLow)) := by
      simpa only [sisTrajectory_succ, Function.comp_def] using
        (sisStep_continuous G β δ).continuousAt.tendsto.comp hlow_tendsto
    exact tendsto_nhds_unique hstep hshift
  have hlow_Ioc : ∀ i, limLow i ∈ Set.Ioc 0 1 := by
    intro i
    have h0_le : c * pStar i ≤ limLow i := by
      have hbdd : BddAbove (Set.range fun k ↦ sisTrajectory G β δ (c • pStar) k i) :=
        ⟨1, fun _ ⟨k, hk⟩ ↦
          hk ▸ (sisTrajectory_mem_Icc G hβ₀.le hβ₁ hδ₀.le hδ₁.le hcp_Icc k i).2⟩
      have h0 : sisTrajectory G β δ (c • pStar) 0 i = c * pStar i := by
        rw [sisTrajectory_zero]
        rfl
      exact h0 ▸ le_ciSup hbdd 0
    have hle_1 : limLow i ≤ 1 := by
      exact ciSup_le fun k ↦
        (sisTrajectory_mem_Icc G hβ₀.le hβ₁ hδ₀.le hδ₁.le hcp_Icc k i).2
    exact ⟨(mul_pos hc₀ (hpStar_Ioc i).1).trans_le h0_le, hle_1⟩
  have hlow_eq : limLow = pStar :=
    sisEndemicEquilibrium_unique hG hβ₀ hβ₁ hδ₀ hδ₁ hgt hlow_Ioc hlow_fix
  rw [hlow_eq] at hlow_tendsto
  have hhi_tendsto : Tendsto (fun k ↦ sisTrajectory G β δ (fun _ ↦ 1) k) atTop (nhds pStar) :=
    tendsto_sisTrajectory_ones_endemicEquilibrium G hβ₀.le hβ₁ hδ₀.le hδ₁.le
  have hpT_tendsto : Tendsto (fun k ↦ sisTrajectory G β δ pT k) atTop (nhds pStar) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((tendsto_pi_nhds.mp hlow_tendsto) i) ((tendsto_pi_nhds.mp hhi_tendsto) i) ?_ ?_
    · intro k
      exact sisTrajectory_mono_init G hβ₀.le hβ₁ hδ₀.le hδ₁.le
        (fun j ↦ ⟨(hpT_Ioc j).1.le, (hpT_Ioc j).2⟩) hcp_le_pT k i
    · intro k
      exact sisTrajectory_mono_init G hβ₀.le hβ₁ hδ₀.le hδ₁.le ones_mem_Icc
        (fun j ↦ (hpT_Ioc j).2) k i
  rw [← tendsto_add_atTop_iff_nat T]
  simpa only [sisTrajectory_add_left] using hpT_tendsto

end EndemicEquilibrium

end Papers.arxiv_2607_14048
