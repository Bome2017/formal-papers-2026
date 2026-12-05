module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Deng, Kenneth W. Shum, "From Lecture
   Notes to Lean: Formalizing a Textbook on Probability Theory", arXiv:2607.27298,
   https://arxiv.org/abs/2607.27298. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Partition-Based Riemann–Stieltjes Integration, Counterexample, and Reductions

Formalizes the classical partition-based Riemann–Stieltjes integral, the Section 3.3
counterexample to textbook Theorem 1.2 (local-to-global additivity), and the Section 2
reduction of Lebesgue–Stieltjes integrals to Riemann–Stieltjes and ordinary Riemann/interval
integrals in `main.tex` (`main.tex:192-195`, `main.tex:305-332`,
`arXiv:2607.27298`). The valid whole-to-subinterval and repaired standing-hypothesis additivity
theorems live in `Papers.arxiv_2607_27298.RiemannStieltjesAdditivity`.

## Main definitions

* `Papers.arxiv_2607_27298.IntervalPartition`: strictly increasing partition
  `a = x₀ < x₁ < … < xₙ = b` (`0 < n`) of `[a, b]`.
* `Papers.arxiv_2607_27298.IntervalPartition.mesh`: maximum subinterval length of a partition.
* `Papers.arxiv_2607_27298.IntervalPartition.IsTagFor`: valid tag selection
  `t i ∈ [xᵢ, xᵢ₊₁]`.
* `Papers.arxiv_2607_27298.riemannStieltjesSum`: tagged Riemann–Stieltjes sum
  `∑ i, f (t i) * (α (xᵢ₊₁) - α (xᵢ))`.
* `Papers.arxiv_2607_27298.HasRiemannStieltjesIntegral`: mesh-limit Riemann–Stieltjes integral.
* `Papers.arxiv_2607_27298.RiemannStieltjesIntegrable`: existence of a Riemann–Stieltjes
  integral.
* `Papers.arxiv_2607_27298.riemannStieltjesIntegral`: value of the Riemann–Stieltjes integral.

## Main results

* `Papers.arxiv_2607_27298.HasRiemannStieltjesIntegral.unique`: uniqueness of the
  Riemann–Stieltjes integral.
* `Papers.arxiv_2607_27298.exists_counterexample_riemannStieltjes_local_to_global`:
  counterexample to textbook Theorem 1.2 (`main.tex:307-326`) with `a = 0 < c = 1 < b = 2`,
  `f = 1_{(1, 2]}`, and right-continuous Dirac CDF `α = 1_{[1, ∞)}`.
* `Papers.arxiv_2607_27298.hasRiemannStieltjesIntegral_stieltjes_eq_setIntegral`:
  Riemann–Stieltjes agrees with the Lebesgue–Stieltjes integral for continuous `f` and
  `α : StieltjesFunction ℝ` (`main.tex:192-195`).
* `Papers.arxiv_2607_27298.hasRiemannStieltjesIntegral_eq_intervalIntegral_mul_deriv` and
  `Papers.arxiv_2607_27298.setIntegral_stieltjes_eq_intervalIntegral_mul_deriv`:
  reduction of Riemann–Stieltjes and Lebesgue–Stieltjes integrals to ordinary interval integrals
  for `C¹` integrators (`main.tex:194-195`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2607_27298

section PartitionDefinitions

/-- A finite partition `a = x₀ < x₁ < … < xₙ = b` (`0 < n`) of a real interval `[a, b]`. -/
structure IntervalPartition (a b : ℝ) where
  /-- Number of subintervals (strictly positive). -/
  n : ℕ
  /-- Positivity of the number of subintervals. -/
  hn : 0 < n
  /-- Strictly increasing partition nodes `x₀ < x₁ < … < xₙ`. -/
  points : Fin (n + 1) → ℝ
  /-- Nodes are strictly increasing. -/
  strictMono : StrictMono points
  /-- Left endpoint equals `a`. -/
  left_eq : points 0 = a
  /-- Right endpoint equals `b`. -/
  right_eq : points (Fin.last n) = b

namespace IntervalPartition

variable {a b : ℝ}

/-- Every `IntervalPartition a b` witnesses `a < b`. -/
theorem left_lt_right (P : IntervalPartition a b) : a < b := by
  have hlt : P.points 0 < P.points (Fin.last P.n) := P.strictMono (by exact P.hn)
  linarith [P.left_eq, P.right_eq]

/-- Every partition node lies in `[a, b]`. -/
theorem points_mem_Icc (P : IntervalPartition a b) (k : Fin (P.n + 1)) :
    P.points k ∈ Icc a b := by
  have h0 : P.points 0 ≤ P.points k := P.strictMono.monotone (Fin.zero_le k)
  have h1 : P.points k ≤ P.points (Fin.last P.n) := P.strictMono.monotone (Fin.le_last k)
  exact ⟨by linarith [P.left_eq], by linarith [P.right_eq]⟩

/-- Congruence on partition nodes by natural-number index equality. -/
theorem points_congr (P : IntervalPartition a b) {i j : Fin (P.n + 1)} (h : i.1 = j.1) :
    P.points i = P.points j :=
  congrArg P.points (Fin.ext h)

/-- Each subinterval `[xᵢ, xᵢ₊₁]` has strictly positive length. -/
theorem subinterval_lt (P : IntervalPartition a b) (i : Fin P.n) :
    P.points i.castSucc < P.points i.succ :=
  P.strictMono i.castSucc_lt_succ

/-- The mesh (maximum subinterval length) of an `IntervalPartition`. -/
def mesh (P : IntervalPartition a b) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩
    (fun i : Fin P.n ↦ P.points i.succ - P.points i.castSucc)

/-- Every subinterval length is bounded above by the mesh. -/
theorem subinterval_length_le_mesh (P : IntervalPartition a b) (i : Fin P.n) :
    P.points i.succ - P.points i.castSucc ≤ P.mesh :=
  Finset.le_sup' (fun j : Fin P.n ↦ P.points j.succ - P.points j.castSucc) (Finset.mem_univ i)

/-- The mesh of a partition is at most `r` iff every subinterval length is at most `r`. -/
theorem mesh_le_iff (P : IntervalPartition a b) {r : ℝ} :
    P.mesh ≤ r ↔ ∀ i : Fin P.n, P.points i.succ - P.points i.castSucc ≤ r :=
  ⟨fun h i ↦ le_trans (P.subinterval_length_le_mesh i) h,
    fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

/-- The mesh of every partition is strictly positive. -/
theorem mesh_pos (P : IntervalPartition a b) : 0 < P.mesh := by
  have h0 : 0 < P.points (⟨0, P.hn⟩ : Fin P.n).succ - P.points (⟨0, P.hn⟩ : Fin P.n).castSucc :=
    sub_pos.mpr (P.subinterval_lt ⟨0, P.hn⟩)
  exact lt_of_lt_of_le h0 (P.subinterval_length_le_mesh ⟨0, P.hn⟩)

/-- A family `t : Fin P.n → ℝ` is a valid tag selection for `P` if `t i ∈ [xᵢ, xᵢ₊₁]` for every
subinterval `i`. -/
def IsTagFor (P : IntervalPartition a b) (t : Fin P.n → ℝ) : Prop :=
  ∀ i : Fin P.n, t i ∈ Icc (P.points i.castSucc) (P.points i.succ)

/-- Characterization of `IntervalPartition.IsTagFor`. -/
theorem isTagFor_iff (P : IntervalPartition a b) (t : Fin P.n → ℝ) :
    P.IsTagFor t ↔ ∀ i : Fin P.n, t i ∈ Icc (P.points i.castSucc) (P.points i.succ) := by
  exact Iff.rfl

/-- Left-endpoint tag selection `t i = xᵢ`. -/
def leftTag (P : IntervalPartition a b) : Fin P.n → ℝ :=
  fun i ↦ P.points i.castSucc

/-- Right-endpoint tag selection `t i = xᵢ₊₁`. -/
def rightTag (P : IntervalPartition a b) : Fin P.n → ℝ :=
  fun i ↦ P.points i.succ

/-- Left endpoints form a valid tag selection. -/
theorem isTagFor_leftTag (P : IntervalPartition a b) : P.IsTagFor P.leftTag :=
  fun i ↦ ⟨le_rfl, (P.subinterval_lt i).le⟩

/-- Right endpoints form a valid tag selection. -/
theorem isTagFor_rightTag (P : IntervalPartition a b) : P.IsTagFor P.rightTag :=
  fun i ↦ ⟨(P.subinterval_lt i).le, le_rfl⟩

/-- Uniform partition of `[a, b]` into `n` equal subintervals (`0 < n`, `a < b`). -/
@[expose] noncomputable def uniform (hab : a < b) (n : ℕ) (hn : 0 < n) :
    IntervalPartition a b where
  n := n
  hn := hn
  points k := a + (k.1 : ℝ) * (b - a) / n
  strictMono := by
    intro i j hij
    have hpos : (0 : ℝ) < (b - a) / n := div_pos (sub_pos.mpr hab) (by exact_mod_cast hn)
    have hlt : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
    have hmul : (i.1 : ℝ) * ((b - a) / n) < (j.1 : ℝ) * ((b - a) / n) :=
      mul_lt_mul_of_pos_right hlt hpos
    have h1 : (i.1 : ℝ) * (b - a) / n = (i.1 : ℝ) * ((b - a) / n) := mul_div_assoc _ _ _
    have h2 : (j.1 : ℝ) * (b - a) / n = (j.1 : ℝ) * ((b - a) / n) := mul_div_assoc _ _ _
    linarith
  left_eq := by simp
  right_eq := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Fin.val_last]
    field_simp [hn0]
    ring

/-- The mesh of `IntervalPartition.uniform hab n hn` equals `(b - a) / n`. -/
theorem mesh_uniform (hab : a < b) (n : ℕ) (hn : 0 < n) :
    (uniform hab n hn).mesh = (b - a) / n := by
  let P := uniform hab n hn
  have hsub : ∀ i : Fin P.n, P.points i.succ - P.points i.castSucc = (b - a) / n := fun i ↦ by
    change (a + ((i.1 + 1 : ℕ) : ℝ) * (b - a) / n) - (a + (i.1 : ℝ) * (b - a) / n) = (b - a) / n
    push_cast
    ring
  apply le_antisymm
  · rw [mesh]
    exact Finset.sup'_le _ _ fun i _ ↦ (hsub i).le
  · calc (b - a) / n
        = P.points (⟨0, P.hn⟩ : Fin P.n).succ - P.points (⟨0, P.hn⟩ : Fin P.n).castSucc :=
          (hsub ⟨0, P.hn⟩).symm
      _ ≤ P.mesh := P.subinterval_length_le_mesh ⟨0, P.hn⟩

/-- For any `a < b` and `δ > 0`, there exists a partition of `[a, b]` with mesh `< δ`. -/
theorem exists_mesh_lt (hab : a < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : IntervalPartition a b, P.mesh < δ := by
  let n : ℕ := Nat.floor ((b - a) / δ) + 1
  have hn : 0 < n := Nat.succ_pos _
  refine ⟨uniform hab n hn, ?_⟩
  rw [mesh_uniform]
  have hgt : (b - a) / δ < (n : ℝ) := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((b - a) / δ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_lt_iff₀ hn_pos]
  rw [div_lt_iff₀ hδ] at hgt
  linarith

/-- For any `x ∈ (a, b]`, locate the smallest node index `k` (`0 < k ≤ P.n`) with
`P.points (k - 1) < x ≤ P.points k`. -/
theorem findFirstNodeGe (P : IntervalPartition a b) {x : ℝ} (hax : a < x) (hxb : x ≤ b) :
    ∃ (k : ℕ) (_ : 0 < k) (_ : k ≤ P.n),
      P.points ⟨k - 1, by omega⟩ < x ∧ x ≤ P.points ⟨k, by omega⟩ := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < P.n + 1, x ≤ P.points ⟨k, hk⟩ :=
    ⟨P.n, Nat.lt_succ_self P.n, by
      have : (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n := rfl
      rw [this, P.right_eq]
      exact hxb⟩
  let k : ℕ := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk_lt : k < P.n + 1 := hk_spec.1
  have hk_ge : x ≤ P.points ⟨k, hk_lt⟩ := hk_spec.2
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have h0 : P.points ⟨k, hk_lt⟩ = a := by
      have hfin : (⟨k, hk_lt⟩ : Fin (P.n + 1)) = 0 := Fin.ext hk_eq
      rw [hfin, P.left_eq]
    linarith
  have hk_prev : P.points ⟨k - 1, by omega⟩ < x := by
    by_contra hge
    push Not at hge
    exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hge⟩
  exact ⟨k, hk_pos, by omega, hk_prev, hk_ge⟩

/-- Concatenate adjacent partitions `P₁` of `[a, c]` and `P₂` of `[c, b]` into a partition of
`[a, b]`. -/
@[expose] def append {c : ℝ} (P₁ : IntervalPartition a c) (P₂ : IntervalPartition c b) :
    IntervalPartition a b where
  n := P₁.n + P₂.n
  hn := Nat.add_pos_left P₁.hn P₂.n
  points k :=
    if h : k.1 ≤ P₁.n then P₁.points ⟨k.1, Nat.lt_succ_of_le h⟩
    else P₂.points ⟨k.1 - P₁.n, by omega⟩
  strictMono := by
    intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact P₁.strictMono (by exact hij)
    · have h1 : P₁.points ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ c :=
        (P₁.points_mem_Icc ⟨i.1, Nat.lt_succ_of_le hi⟩).2
      have h2lt : P₂.points 0 < P₂.points ⟨j.1 - P₁.n, by omega⟩ :=
        P₂.strictMono (show (0 : Fin (P₂.n + 1)) < ⟨j.1 - P₁.n, by omega⟩ by
          change 0 < j.1 - P₁.n; omega)
      linarith [P₂.left_eq]
    · omega
    · exact P₂.strictMono (show (⟨i.1 - P₁.n, by omega⟩ : Fin (P₂.n + 1)) <
        ⟨j.1 - P₁.n, by omega⟩ by change i.1 - P₁.n < j.1 - P₁.n; omega)
  left_eq := by
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact P₁.left_eq
  right_eq := by
    have hnot : ¬ P₁.n + P₂.n ≤ P₁.n := by
      have := P₂.hn
      omega
    simp only [Fin.val_last, hnot, ↓reduceDIte]
    have hidx : (⟨P₁.n + P₂.n - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = Fin.last P₂.n := by
      ext
      simp
    rw [hidx]
    exact P₂.right_eq

/-- Left-half nodes of `P₁.append P₂` agree with `P₁`. -/
theorem append_points_left {c : ℝ} (P₁ : IntervalPartition a c) (P₂ : IntervalPartition c b)
    (k : Fin ((P₁.append P₂).n + 1)) (hk : k.1 ≤ P₁.n) :
    (P₁.append P₂).points k = P₁.points ⟨k.1, Nat.lt_succ_of_le hk⟩ := by
  simp [append, hk]

/-- Right-half nodes of `P₁.append P₂` agree with `P₂`. -/
theorem append_points_right {c : ℝ} (P₁ : IntervalPartition a c) (P₂ : IntervalPartition c b)
    (k : Fin ((P₁.append P₂).n + 1)) (hk : P₁.n ≤ k.1) :
    (P₁.append P₂).points k =
      P₂.points ⟨k.1 - P₁.n, by have := k.2; change k.1 < P₁.n + P₂.n + 1 at this; omega⟩ := by
  by_cases hkeq : k.1 = P₁.n
  · have hle : k.1 ≤ P₁.n := hkeq.le
    simp only [append, hle, ↓reduceDIte]
    have hlast : (⟨k.1, Nat.lt_succ_of_le hle⟩ : Fin (P₁.n + 1)) = Fin.last P₁.n :=
      Fin.ext (by simpa [Fin.last] using hkeq)
    have hzero : (⟨k.1 - P₁.n, by have := k.2; change k.1 < P₁.n + P₂.n + 1 at this; omega⟩ :
        Fin (P₂.n + 1)) = 0 :=
      Fin.ext (by simp [hkeq])
    rw [hlast, hzero, P₁.right_eq, P₂.left_eq]
  · have hnot : ¬ k.1 ≤ P₁.n := by omega
    simp only [append, hnot, ↓reduceDIte]

/-- The mesh of a concatenated partition is at most the maximum of the two meshes. -/
theorem mesh_append_le {c : ℝ} (P₁ : IntervalPartition a c) (P₂ : IntervalPartition c b) :
    (P₁.append P₂).mesh ≤ max P₁.mesh P₂.mesh := by
  rw [mesh]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  by_cases hi : i.1 < P₁.n
  · have h1 : (P₁.append P₂).points i.castSucc = P₁.points (⟨i.1, hi⟩ : Fin P₁.n).castSucc :=
      (append_points_left P₁ P₂ i.castSucc (by simp; omega)).trans (P₁.points_congr rfl)
    have h2 : (P₁.append P₂).points i.succ = P₁.points (⟨i.1, hi⟩ : Fin P₁.n).succ :=
      (append_points_left P₁ P₂ i.succ (by simp; omega)).trans (P₁.points_congr rfl)
    rw [h1, h2]
    exact le_trans (P₁.subinterval_length_le_mesh ⟨i.1, hi⟩) (le_max_left _ _)
  · have hi_lt : i.1 < P₁.n + P₂.n := i.2
    have hk : i.1 - P₁.n < P₂.n := by omega
    have h1 : (P₁.append P₂).points i.castSucc =
        P₂.points (⟨i.1 - P₁.n, hk⟩ : Fin P₂.n).castSucc :=
      (append_points_right P₁ P₂ i.castSucc (by simp; omega)).trans (P₂.points_congr rfl)
    have h2 : (P₁.append P₂).points i.succ = P₂.points (⟨i.1 - P₁.n, hk⟩ : Fin P₂.n).succ :=
      (append_points_right P₁ P₂ i.succ (by simp; omega)).trans
        (P₂.points_congr (by simp [Fin.succ]; omega))
    rw [h1, h2]
    exact le_trans (P₂.subinterval_length_le_mesh ⟨i.1 - P₁.n, hk⟩) (le_max_right _ _)

/-- Concatenate tag selections for `P₁` and `P₂` to tag `P₁.append P₂`. -/
def appendTag {c : ℝ} {P₁ : IntervalPartition a c} {P₂ : IntervalPartition c b}
    (t₁ : Fin P₁.n → ℝ) (t₂ : Fin P₂.n → ℝ) : Fin (P₁.append P₂).n → ℝ :=
  fun i ↦ if h : i.1 < P₁.n then t₁ ⟨i.1, h⟩ else t₂ ⟨i.1 - P₁.n, by
    have hi : i.1 < P₁.n + P₂.n := i.2
    omega⟩

/-- Concatenated valid tags form a valid tag selection for `P₁.append P₂`. -/
theorem isTagFor_append {c : ℝ} {P₁ : IntervalPartition a c} {P₂ : IntervalPartition c b}
    {t₁ : Fin P₁.n → ℝ} {t₂ : Fin P₂.n → ℝ}
    (ht₁ : P₁.IsTagFor t₁) (ht₂ : P₂.IsTagFor t₂) :
    (P₁.append P₂).IsTagFor (appendTag t₁ t₂) := by
  intro i
  dsimp only [appendTag]
  split_ifs with hi
  · have h1 : (P₁.append P₂).points i.castSucc = P₁.points (⟨i.1, hi⟩ : Fin P₁.n).castSucc :=
      (append_points_left P₁ P₂ i.castSucc (by simp; omega)).trans (P₁.points_congr rfl)
    have h2 : (P₁.append P₂).points i.succ = P₁.points (⟨i.1, hi⟩ : Fin P₁.n).succ :=
      (append_points_left P₁ P₂ i.succ (by simp; omega)).trans (P₁.points_congr rfl)
    rw [h1, h2]
    exact ht₁ ⟨i.1, hi⟩
  · have hi_lt : i.1 < P₁.n + P₂.n := i.2
    have hk : i.1 - P₁.n < P₂.n := by omega
    have h1 : (P₁.append P₂).points i.castSucc =
        P₂.points (⟨i.1 - P₁.n, hk⟩ : Fin P₂.n).castSucc :=
      (append_points_right P₁ P₂ i.castSucc (by simp; omega)).trans (P₂.points_congr rfl)
    have h2 : (P₁.append P₂).points i.succ = P₂.points (⟨i.1 - P₁.n, hk⟩ : Fin P₂.n).succ :=
      (append_points_right P₁ P₂ i.succ (by simp; omega)).trans
        (P₂.points_congr (by simp [Fin.succ]; omega))
    rw [h1, h2]
    exact ht₂ ⟨i.1 - P₁.n, hk⟩

end IntervalPartition

/-- The tagged Riemann–Stieltjes sum `∑ i, f (t i) * (α (xᵢ₊₁) - α (xᵢ))`
(`main.tex:192-195`, `main.tex:307-319`). -/
def riemannStieltjesSum {a b : ℝ} (f α : ℝ → ℝ) (P : IntervalPartition a b)
    (t : Fin P.n → ℝ) : ℝ :=
  ∑ i : Fin P.n, f (t i) * (α (P.points i.succ) - α (P.points i.castSucc))

/-- Explicit finite-sum formula for `riemannStieltjesSum`. -/
theorem riemannStieltjesSum_eq_sum {a b : ℝ} (f α : ℝ → ℝ) (P : IntervalPartition a b)
    (t : Fin P.n → ℝ) :
    riemannStieltjesSum f α P t =
      ∑ i : Fin P.n, f (t i) * (α (P.points i.succ) - α (P.points i.castSucc)) := by
  rfl

/-- Riemann–Stieltjes sums are additive under partition concatenation. -/
theorem riemannStieltjesSum_append {a c b : ℝ} (f α : ℝ → ℝ)
    (P₁ : IntervalPartition a c) (P₂ : IntervalPartition c b)
    (t₁ : Fin P₁.n → ℝ) (t₂ : Fin P₂.n → ℝ) :
    riemannStieltjesSum f α (P₁.append P₂) (IntervalPartition.appendTag t₁ t₂) =
      riemannStieltjesSum f α P₁ t₁ + riemannStieltjesSum f α P₂ t₂ := by
  dsimp only [riemannStieltjesSum]
  change (∑ i : Fin (P₁.n + P₂.n), _) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htag : IntervalPartition.appendTag t₁ t₂ (Fin.castAdd P₂.n i) = t₁ i := by
      simp [IntervalPartition.appendTag]
    have h1 : (P₁.append P₂).points (Fin.castAdd P₂.n i : Fin (P₁.n + P₂.n)).castSucc =
        P₁.points i.castSucc :=
      (IntervalPartition.append_points_left P₁ P₂
        ((Fin.castAdd P₂.n i : Fin (P₁.n + P₂.n)).castSucc)
        (by simp)).trans (P₁.points_congr (by simp))
    have h2 : (P₁.append P₂).points (Fin.castAdd P₂.n i : Fin (P₁.n + P₂.n)).succ =
        P₁.points i.succ :=
      (IntervalPartition.append_points_left P₁ P₂
        ((Fin.castAdd P₂.n i : Fin (P₁.n + P₂.n)).succ)
        (by simp)).trans (P₁.points_congr (by simp))
    congr 1
    · exact congrArg f htag
    · exact congrArg₂ (· - ·) (congrArg α h2) (congrArg α h1)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htag : IntervalPartition.appendTag t₁ t₂ (Fin.natAdd P₁.n j) = t₂ j := by
      simp [IntervalPartition.appendTag]
    have h1 : (P₁.append P₂).points (Fin.natAdd P₁.n j : Fin (P₁.n + P₂.n)).castSucc =
        P₂.points j.castSucc :=
      (IntervalPartition.append_points_right P₁ P₂
        ((Fin.natAdd P₁.n j : Fin (P₁.n + P₂.n)).castSucc)
        (by simp)).trans (P₂.points_congr (by simp))
    have h2 : (P₁.append P₂).points (Fin.natAdd P₁.n j : Fin (P₁.n + P₂.n)).succ =
        P₂.points j.succ :=
      (IntervalPartition.append_points_right P₁ P₂
        ((Fin.natAdd P₁.n j : Fin (P₁.n + P₂.n)).succ)
        (by simp; omega)).trans (P₂.points_congr (by simp; omega))
    congr 1
    · exact congrArg f htag
    · exact congrArg₂ (· - ·) (congrArg α h2) (congrArg α h1)

/-- Partition-mesh definition of the Riemann–Stieltjes integral `∫_a^b f dα = I` (`a < b`):
for every `ε > 0` there exists `δ > 0` such that every tagged Riemann–Stieltjes sum on a
partition of `[a, b]` with mesh `< δ` lies within `ε` of `I` (`main.tex:192-195`,
`main.tex:307-326`). -/
def HasRiemannStieltjesIntegral (f α : ℝ → ℝ) (a b I : ℝ) : Prop :=
  a < b ∧ ∀ ε > 0, ∃ δ > 0, ∀ (P : IntervalPartition a b) (t : Fin P.n → ℝ),
    P.mesh < δ → P.IsTagFor t → |riemannStieltjesSum f α P t - I| < ε

/-- Characterization of `HasRiemannStieltjesIntegral`. -/
theorem hasRiemannStieltjesIntegral_iff {f α : ℝ → ℝ} {a b I : ℝ} :
    HasRiemannStieltjesIntegral f α a b I ↔
      a < b ∧ ∀ ε > 0, ∃ δ > 0, ∀ (P : IntervalPartition a b) (t : Fin P.n → ℝ),
        P.mesh < δ → P.IsTagFor t → |riemannStieltjesSum f α P t - I| < ε := by
  exact Iff.rfl

/-- `f` is Riemann–Stieltjes integrable with respect to `α` on `[a, b]`. -/
def RiemannStieltjesIntegrable (f α : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I : ℝ, HasRiemannStieltjesIntegral f α a b I

/-- Characterization of `RiemannStieltjesIntegrable`. -/
theorem riemannStieltjesIntegrable_iff {f α : ℝ → ℝ} {a b : ℝ} :
    RiemannStieltjesIntegrable f α a b ↔ ∃ I : ℝ, HasRiemannStieltjesIntegral f α a b I := by
  exact Iff.rfl

/-- The value of the Riemann–Stieltjes integral `∫_a^b f dα` (defaulting to `0` if not
integrable). -/
noncomputable def riemannStieltjesIntegral (f α : ℝ → ℝ) (a b : ℝ) : ℝ :=
  by
    classical
    exact if h : RiemannStieltjesIntegrable f α a b then Classical.choose h else 0

/-- Uniqueness of the Riemann–Stieltjes integral. -/
theorem HasRiemannStieltjesIntegral.unique {f α : ℝ → ℝ} {a b I₁ I₂ : ℝ}
    (h₁ : HasRiemannStieltjesIntegral f α a b I₁)
    (h₂ : HasRiemannStieltjesIntegral f α a b I₂) :
    I₁ = I₂ := by
  by_contra hne
  have hpos : 0 < |I₁ - I₂| / 2 := by positivity
  obtain ⟨δ₁, hδ₁, hε₁⟩ := h₁.2 _ hpos
  obtain ⟨δ₂, hδ₂, hε₂⟩ := h₂.2 _ hpos
  obtain ⟨P, hP⟩ := IntervalPartition.exists_mesh_lt h₁.1 (lt_min hδ₁ hδ₂)
  have e1 := hε₁ P P.leftTag (lt_of_lt_of_le hP (min_le_left _ _)) P.isTagFor_leftTag
  have e2 := hε₂ P P.leftTag (lt_of_lt_of_le hP (min_le_right _ _)) P.isTagFor_leftTag
  have htri : |I₁ - I₂| ≤ |riemannStieltjesSum f α P P.leftTag - I₁| +
      |riemannStieltjesSum f α P P.leftTag - I₂| := by
    have hsub : I₁ - I₂ = -(riemannStieltjesSum f α P P.leftTag - I₁) +
        (riemannStieltjesSum f α P P.leftTag - I₂) := by ring
    calc |I₁ - I₂|
        = |-(riemannStieltjesSum f α P P.leftTag - I₁) +
            (riemannStieltjesSum f α P P.leftTag - I₂)| := by rw [hsub]
      _ ≤ |-(riemannStieltjesSum f α P P.leftTag - I₁)| +
            |riemannStieltjesSum f α P P.leftTag - I₂| := abs_add_le _ _
      _ = |riemannStieltjesSum f α P P.leftTag - I₁| +
            |riemannStieltjesSum f α P P.leftTag - I₂| := by rw [abs_neg]
  linarith

/-- If `HasRiemannStieltjesIntegral f α a b I`, then `riemannStieltjesIntegral f α a b = I`. -/
theorem HasRiemannStieltjesIntegral.integral_eq {f α : ℝ → ℝ} {a b I : ℝ}
    (h : HasRiemannStieltjesIntegral f α a b I) :
    riemannStieltjesIntegral f α a b = I := by
  classical
  have hint : RiemannStieltjesIntegrable f α a b := ⟨I, h⟩
  simp only [riemannStieltjesIntegral, dite_eq_left hint]
  exact (Classical.choose_spec hint).unique h

/-- If `RiemannStieltjesIntegrable f α a b`, then `riemannStieltjesIntegral f α a b` satisfies
`HasRiemannStieltjesIntegral`. -/
theorem RiemannStieltjesIntegrable.hasIntegral {f α : ℝ → ℝ} {a b : ℝ}
    (h : RiemannStieltjesIntegrable f α a b) :
    HasRiemannStieltjesIntegral f α a b (riemannStieltjesIntegral f α a b) := by
  obtain ⟨I, hI⟩ := h
  rwa [hI.integral_eq]

end PartitionDefinitions

section TextbookTheorem1_2Counterexample

/-- Counterexample integrand `f = 1_{(1, 2]}` for Section 3.3 (`main.tex:305-332`). -/
noncomputable def counterexampleF (x : ℝ) : ℝ :=
  if 1 < x then 1 else 0

/-- Counterexample right-continuous monotone integrator `α = 1_{[1, ∞)}` (the CDF of the Dirac
point mass `δ₁`) for Section 3.3 (`main.tex:305-332`). -/
noncomputable def counterexampleAlpha : StieltjesFunction ℝ where
  toFun x := if 1 ≤ x then 1 else 0
  mono' := by
    intro x y hxy
    dsimp only
    split_ifs <;> linarith
  right_continuous' x := by
    by_cases hx : 1 ≤ x
    · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
      have hy1 : 1 ≤ y := hx.trans hy
      simp [hx, hy1, hε]
    · push Not at hx
      refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦
        ⟨1 - x, sub_pos.mpr hx, fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hy1 : ¬ 1 ≤ y := by linarith
      have hx1 : ¬ 1 ≤ x := by linarith
      simp [hx1, hy1, hε]

/-- On `[0, 1]`, `counterexampleF` vanishes identically, so its Riemann–Stieltjes integral with
respect to `counterexampleAlpha` exists and equals `0`. -/
theorem hasRiemannStieltjesIntegral_counterexample_left :
    HasRiemannStieltjesIntegral counterexampleF counterexampleAlpha 0 1 0 := by
  refine ⟨by norm_num, fun ε hε ↦ ⟨1, zero_lt_one, fun P t _ ht ↦ ?_⟩⟩
  have hsum : riemannStieltjesSum counterexampleF counterexampleAlpha P t = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hle : t i ≤ 1 := (ht i).2.trans (P.points_mem_Icc i.succ).2
    have hf0 : counterexampleF (t i) = 0 := by
      simp [counterexampleF, not_lt.mpr hle]
    simp [hf0]
  simpa [hsum] using hε

/-- On `[1, 2]`, `counterexampleAlpha` is identically `1`, so every Riemann–Stieltjes sum is `0`
and the integral exists and equals `0`. -/
theorem hasRiemannStieltjesIntegral_counterexample_right :
    HasRiemannStieltjesIntegral counterexampleF counterexampleAlpha 1 2 0 := by
  refine ⟨by norm_num, fun ε hε ↦ ⟨1, zero_lt_one, fun P t _ _ ↦ ?_⟩⟩
  have hsum : riemannStieltjesSum counterexampleF counterexampleAlpha P t = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : 1 ≤ P.points i.castSucc := (P.points_mem_Icc i.castSucc).1
    have h2 : 1 ≤ P.points i.succ := (P.points_mem_Icc i.succ).1
    have ha : counterexampleAlpha (P.points i.succ) -
        counterexampleAlpha (P.points i.castSucc) = 0 := by
      change (if 1 ≤ P.points i.succ then (1 : ℝ) else 0) -
        (if 1 ≤ P.points i.castSucc then 1 else 0) = 0
      simp [h1, h2]
    simp [ha]
  simpa [hsum] using hε

/-- On `[0, 2]`, `counterexampleF` is NOT Riemann–Stieltjes integrable with respect to
`counterexampleAlpha`, refuting the local-to-global additivity claim of textbook Theorem 1.2
(`main.tex:307-326`). -/
theorem not_riemannStieltjesIntegrable_counterexample_whole :
    ¬ RiemannStieltjesIntegrable counterexampleF counterexampleAlpha 0 2 := by
  rintro ⟨I, _, hlim⟩
  obtain ⟨δ, hδ, hclose⟩ := hlim (1 / 2) (by norm_num)
  let k : ℕ := Nat.floor (1 / δ) + 1
  let m : ℕ := 2 * k + 1
  have hm : 0 < m := by omega
  let P : IntervalPartition 0 2 := IntervalPartition.uniform (by norm_num : (0 : ℝ) < 2) m hm
  have hm_cast : (m : ℝ) = 2 * (k : ℝ) + 1 := by
    dsimp only [m]
    push_cast
    ring
  have hmesh : P.mesh < δ := by
    rw [IntervalPartition.mesh_uniform]
    have hk_gt : 1 / δ < (k : ℝ) := by
      simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / δ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h2d : 2 / δ = 2 * (1 / δ) := by ring
    have hm_gt : 2 / δ < (m : ℝ) := by linarith
    rw [div_lt_iff₀ hm_pos]
    rw [div_lt_iff₀ hδ] at hm_gt
    linarith
  let i₀ : Fin P.n := ⟨k, by change k < 2 * k + 1; omega⟩
  have hpt : ∀ j : Fin (m + 1), P.points j = (j.1 : ℝ) * 2 / (m : ℝ) := fun j ↦ by
    simp [P, IntervalPartition.uniform]
  have hi₀_left : P.points i₀.castSucc < 1 := by
    have hval : P.points i₀.castSucc = (k : ℝ) * 2 / (m : ℝ) := by
      simpa [i₀] using hpt i₀.castSucc
    rw [hval]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [div_lt_iff₀ hm_pos]
    linarith
  have hi₀_right : 1 < P.points i₀.succ := by
    have hval : P.points i₀.succ = ((k + 1 : ℕ) : ℝ) * 2 / (m : ℝ) := by
      simpa [i₀] using hpt i₀.succ
    rw [hval]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [lt_div_iff₀ hm_pos]
    push_cast
    linarith
  have hda_zero : ∀ i : Fin P.n, i ≠ i₀ →
      counterexampleAlpha (P.points i.succ) - counterexampleAlpha (P.points i.castSucc) = 0 := by
    intro i hi
    change (if 1 ≤ P.points i.succ then (1 : ℝ) else 0) -
      (if 1 ≤ P.points i.castSucc then 1 else 0) = 0
    have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : P.points i.succ ≤ P.points i₀.castSucc :=
        P.strictMono.monotone (show i.succ ≤ i₀.castSucc by
          change i.1 + 1 ≤ k; omega)
      have h1 : ¬ 1 ≤ P.points i.succ := not_le.mpr (lt_of_le_of_lt hle hi₀_left)
      have h2 : ¬ 1 ≤ P.points i.castSucc :=
        not_le.mpr (lt_trans (P.subinterval_lt i) (lt_of_le_of_lt hle hi₀_left))
      simp [h1, h2]
    · have hge : P.points i₀.succ ≤ P.points i.castSucc :=
        P.strictMono.monotone (show i₀.succ ≤ i.castSucc by
          change k + 1 ≤ i.1; omega)
      have h1 : 1 ≤ P.points i.castSucc := le_trans hi₀_right.le hge
      have h2 : 1 ≤ P.points i.succ := le_trans h1 (P.subinterval_lt i).le
      simp [h1, h2]
  have hda_one : counterexampleAlpha (P.points i₀.succ) -
      counterexampleAlpha (P.points i₀.castSucc) = 1 := by
    change (if 1 ≤ P.points i₀.succ then (1 : ℝ) else 0) -
      (if 1 ≤ P.points i₀.castSucc then 1 else 0) = 1
    simp [hi₀_right.le, not_le.mpr hi₀_left]
  have hsum_left : riemannStieltjesSum counterexampleF counterexampleAlpha P P.leftTag = 0 := by
    rw [riemannStieltjesSum, Finset.sum_eq_single i₀]
    · have hf0 : counterexampleF (P.leftTag i₀) = 0 := by
        simp [counterexampleF, IntervalPartition.leftTag, not_lt.mpr hi₀_left.le]
      simp [hf0]
    · intro i _ hi
      simp [hda_zero i hi]
    · intro habs
      exact absurd (Finset.mem_univ i₀) habs
  have hsum_right : riemannStieltjesSum counterexampleF counterexampleAlpha P P.rightTag = 1 := by
    rw [riemannStieltjesSum, Finset.sum_eq_single i₀]
    · have hf1 : counterexampleF (P.rightTag i₀) = 1 := by
        simp [counterexampleF, IntervalPartition.rightTag, hi₀_right]
      rw [hf1, hda_one, mul_one]
    · intro i _ hi
      simp [hda_zero i hi]
    · intro habs
      exact absurd (Finset.mem_univ i₀) habs
  have e1 := hclose P P.leftTag hmesh P.isTagFor_leftTag
  have e2 := hclose P P.rightTag hmesh P.isTagFor_rightTag
  rw [hsum_left] at e1
  rw [hsum_right] at e2
  rw [abs_lt] at e1 e2
  linarith

/-- **Refutation of Textbook Theorem 1.2 (`main.tex:307-326`)**: there exist `a < c < b`, a
bounded integrand `f`, and a monotone right-continuous `StieltjesFunction` `α` such that `f`
is Riemann–Stieltjes integrable on `[a, c]` and `[c, b]`, yet not Riemann–Stieltjes integrable
on `[a, b]`. -/
theorem exists_counterexample_riemannStieltjes_local_to_global :
    ∃ (a c b : ℝ) (f : ℝ → ℝ) (α : StieltjesFunction ℝ),
      a < c ∧ c < b ∧
      RiemannStieltjesIntegrable f α a c ∧
      RiemannStieltjesIntegrable f α c b ∧
      ¬ RiemannStieltjesIntegrable f α a b :=
  ⟨0, 1, 2, counterexampleF, counterexampleAlpha, by norm_num, by norm_num,
    ⟨0, hasRiemannStieltjesIntegral_counterexample_left⟩,
    ⟨0, hasRiemannStieltjesIntegral_counterexample_right⟩,
    not_riemannStieltjesIntegrable_counterexample_whole⟩

end TextbookTheorem1_2Counterexample

section LebesgueStieltjesAndRiemannReductions

private theorem sum_fin_sub {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m, (i.castSucc : Fin (m + 1)).succ = i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hcast]
    rw [ih (fun k ↦ g k.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    ring

private theorem biUnion_Ioc_partition {a b : ℝ} (P : IntervalPartition a b) :
    (⋃ i : Fin P.n, Ioc (P.points i.castSucc) (P.points i.succ)) = Ioc a b := by
  ext x
  simp only [mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨i, hlo, hhi⟩
    exact ⟨lt_of_le_of_lt (P.points_mem_Icc i.castSucc).1 hlo,
      le_trans hhi (P.points_mem_Icc i.succ).2⟩
  · rintro ⟨hax, hxb⟩
    obtain ⟨k, hk_pos, hk_le, hk_prev, hk_ge⟩ := P.findFirstNodeGe hax hxb
    refine ⟨⟨k - 1, by omega⟩, hk_prev, ?_⟩
    have hfin : (⟨k - 1, by omega⟩ : Fin P.n).succ = ⟨k, by omega⟩ := by
      ext; simp [Fin.succ]; omega
    rwa [hfin]

private theorem pairwise_disjoint_Ioc_partition {a b : ℝ} (P : IntervalPartition a b) :
    Set.Pairwise (↑(Finset.univ : Finset (Fin P.n)) : Set (Fin P.n))
      (fun i j ↦ Disjoint (Ioc (P.points i.castSucc) (P.points i.succ))
        (Ioc (P.points j.castSucc) (P.points j.succ))) := by
  intro i _ j _ hij
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : P.points i.succ ≤ P.points j.castSucc :=
      P.strictMono.monotone (show i.succ ≤ j.castSucc by
        change i.1 + 1 ≤ j.1; exact hlt)
    linarith [hi.2, hj.1]
  · have hle : P.points j.succ ≤ P.points i.castSucc :=
      P.strictMono.monotone (show j.succ ≤ i.castSucc by
        change j.1 + 1 ≤ i.1; exact hgt)
    linarith [hj.2, hi.1]

/-- **Riemann–Stieltjes equals Lebesgue–Stieltjes (`main.tex:192-195`)**: for any continuous
function `f` on `[a, b]` (`a < b`) and any `StieltjesFunction ℝ` `α`, the classical
partition-based Riemann–Stieltjes integral `∫_a^b f dα` exists and equals Mathlib's
Lebesgue–Stieltjes set integral `∫ x in Ioc a b, f x ∂α.measure`. -/
theorem hasRiemannStieltjesIntegral_stieltjes_eq_setIntegral {a b : ℝ} (hab : a < b)
    (α : StieltjesFunction ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    HasRiemannStieltjesIntegral f α a b (∫ x in Ioc a b, f x ∂α.measure) := by
  have hint_Icc : IntegrableOn f (Icc a b) α.measure := hf.integrableOn_Icc
  have hvar_nonneg : 0 ≤ α b - α a := sub_nonneg.mpr (α.mono hab.le)
  have hden_pos : 0 < α b - α a + 1 := by linarith
  refine ⟨hab, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf)
    (ε / (α b - α a + 1)) (by positivity)
  refine ⟨δ, hδ, fun P t hmesh ht ↦ ?_⟩
  have hcover : (⋃ i ∈ (Finset.univ : Finset (Fin P.n)),
      Ioc (P.points i.castSucc) (P.points i.succ)) = Ioc a b := by
    simp [biUnion_Ioc_partition]
  have hcell_int : ∀ i ∈ (Finset.univ : Finset (Fin P.n)),
      IntegrableOn f (Ioc (P.points i.castSucc) (P.points i.succ)) α.measure := fun i _ ↦
    hint_Icc.mono_set fun x hx ↦
      ⟨(P.points_mem_Icc i.castSucc).1.trans hx.1.le,
        hx.2.trans (P.points_mem_Icc i.succ).2⟩
  have hsplit_int : ∫ x in Ioc a b, f x ∂α.measure =
      ∑ i : Fin P.n, ∫ x in Ioc (P.points i.castSucc) (P.points i.succ), f x ∂α.measure := by
    rw [← hcover, integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc)
      (pairwise_disjoint_Ioc_partition P) hcell_int]
  have hmeasure_real : ∀ i : Fin P.n,
      α.measure.real (Ioc (P.points i.castSucc) (P.points i.succ)) =
        α (P.points i.succ) - α (P.points i.castSucc) := fun i ↦ by
    rw [measureReal_def, α.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (α.mono (P.subinterval_lt i).le))]
  have hdiff_eq : riemannStieltjesSum f α P t - ∫ x in Ioc a b, f x ∂α.measure =
      ∑ i : Fin P.n,
        ∫ x in Ioc (P.points i.castSucc) (P.points i.succ), (f (t i) - f x) ∂α.measure := by
    rw [riemannStieltjesSum, hsplit_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : f (t i) * (α (P.points i.succ) - α (P.points i.castSucc)) =
        ∫ _ in Ioc (P.points i.castSucc) (P.points i.succ), f (t i) ∂α.measure := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, hmeasure_real i]
    have hfin : α.measure (Ioc (P.points i.castSucc) (P.points i.succ)) < ⊤ := by
      rw [α.measure_Ioc]
      exact ENNReal.ofReal_lt_top
    rw [hconst, ← integral_sub (integrableOn_const (hs := hfin.ne))
      (hcell_int i (Finset.mem_univ i))]
  have hcell_bound : ∀ i : Fin P.n,
      |∫ x in Ioc (P.points i.castSucc) (P.points i.succ), (f (t i) - f x) ∂α.measure| ≤
        (ε / (α b - α a + 1)) * (α (P.points i.succ) - α (P.points i.castSucc)) := by
    intro i
    have hpt_bound : ∀ x ∈ Ioc (P.points i.castSucc) (P.points i.succ),
        ‖f (t i) - f x‖ ≤ ε / (α b - α a + 1) := by
      intro x hx
      have ht_mem : t i ∈ Icc a b :=
        ⟨(P.points_mem_Icc i.castSucc).1.trans (ht i).1,
          (ht i).2.trans (P.points_mem_Icc i.succ).2⟩
      have hx_mem : x ∈ Icc a b :=
        ⟨(P.points_mem_Icc i.castSucc).1.trans hx.1.le,
          hx.2.trans (P.points_mem_Icc i.succ).2⟩
      have hdist : dist (t i) x < δ := by
        rw [Real.dist_eq, abs_lt]
        have hlen : P.points i.succ - P.points i.castSucc < δ :=
          lt_of_le_of_lt (P.subinterval_length_le_mesh i) hmesh
        constructor <;> linarith [(ht i).1, (ht i).2, hx.1, hx.2]
      simpa [Real.dist_eq] using (hunif (t i) ht_mem x hx_mem hdist).le
    calc |∫ x in Ioc (P.points i.castSucc) (P.points i.succ), (f (t i) - f x) ∂α.measure|
        = ‖∫ x in Ioc (P.points i.castSucc) (P.points i.succ), (f (t i) - f x) ∂α.measure‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ (ε / (α b - α a + 1)) *
            α.measure.real (Ioc (P.points i.castSucc) (P.points i.succ)) :=
          norm_setIntegral_le_of_norm_le_const (by rw [α.measure_Ioc]; exact ENNReal.ofReal_lt_top)
            hpt_bound
      _ = (ε / (α b - α a + 1)) * (α (P.points i.succ) - α (P.points i.castSucc)) := by
          rw [hmeasure_real i]
  have htelescope :
      ∑ i : Fin P.n, (α (P.points i.succ) - α (P.points i.castSucc)) = α b - α a := by
    simpa [P.left_eq, P.right_eq] using sum_fin_sub (fun k : Fin (P.n + 1) ↦ α (P.points k))
  calc |riemannStieltjesSum f α P t - ∫ x in Ioc a b, f x ∂α.measure|
      = |∑ i : Fin P.n,
          ∫ x in Ioc (P.points i.castSucc) (P.points i.succ), (f (t i) - f x) ∂α.measure| := by
        rw [hdiff_eq]
    _ ≤ ∑ i : Fin P.n,
          |∫ x in Ioc (P.points i.castSucc) (P.points i.succ), (f (t i) - f x) ∂α.measure| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin P.n,
          (ε / (α b - α a + 1)) * (α (P.points i.succ) - α (P.points i.castSucc)) :=
        Finset.sum_le_sum fun i _ ↦ hcell_bound i
    _ = (ε / (α b - α a + 1)) * (α b - α a) := by
        rw [← Finset.mul_sum, htelescope]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
        nlinarith

/-- **Reduction of Riemann–Stieltjes integral to ordinary interval integral (`main.tex:194-195`)**:
for continuous `f` on `[a, b]` (`a < b`) and continuously differentiable `α` with derivative `α'`
on `[a, b]`, the partition-based Riemann–Stieltjes integral `∫_a^b f dα` equals the ordinary
interval integral `∫ x in a..b, f x * α' x`. -/
theorem hasRiemannStieltjesIntegral_eq_intervalIntegral_mul_deriv {a b : ℝ} (hab : a < b)
    {f α α' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt α (α' x) x)
    (hα' : ContinuousOn α' (Icc a b)) :
    HasRiemannStieltjesIntegral f α a b (∫ x in a..b, f x * α' x) := by
  obtain ⟨M, hM_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hα'
  let K : ℝ := max M 0 + 1
  have hK_pos : 0 < K := by positivity
  have hα'_le : ∀ x ∈ Icc a b, |α' x| ≤ K := fun x hx ↦ by
    have h1 : |α' x| ≤ M := by simpa [Real.norm_eq_abs] using hM_bound x hx
    exact h1.trans (le_trans (le_max_left M 0) (by linarith))
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  refine ⟨hab, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf)
    (ε / (K * (b - a) + 1)) (by positivity)
  refine ⟨δ, hδ, fun P t hmesh ht ↦ ?_⟩
  have hcell_int_fα' : ∀ i : Fin P.n,
      IntervalIntegrable (fun x ↦ f x * α' x) volume (P.points i.castSucc) (P.points i.succ) := by
    intro i
    have hsub : uIcc (P.points i.castSucc) (P.points i.succ) ⊆ Icc a b := by
      rw [uIcc_of_le (P.subinterval_lt i).le]
      exact fun x hx ↦ ⟨(P.points_mem_Icc i.castSucc).1.trans hx.1,
        hx.2.trans (P.points_mem_Icc i.succ).2⟩
    exact ((hf.mul hα').mono hsub).intervalIntegrable
  have hcell_int_α' : ∀ i : Fin P.n,
      IntervalIntegrable α' volume (P.points i.castSucc) (P.points i.succ) := by
    intro i
    have hsub : uIcc (P.points i.castSucc) (P.points i.succ) ⊆ Icc a b := by
      rw [uIcc_of_le (P.subinterval_lt i).le]
      exact fun x hx ↦ ⟨(P.points_mem_Icc i.castSucc).1.trans hx.1,
        hx.2.trans (P.points_mem_Icc i.succ).2⟩
    exact (hα'.mono hsub).intervalIntegrable
  have hsplit_int : ∫ x in a..b, f x * α' x =
      ∑ i : Fin P.n, ∫ x in (P.points i.castSucc)..(P.points i.succ), f x * α' x := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦
      if hk : k < P.n + 1 then P.points ⟨k, hk⟩ else b) (f := fun x ↦ f x * α' x) (n := P.n)
      (fun k hk ↦ by
        simp only [show k < P.n + 1 by omega, show k + 1 < P.n + 1 by omega, ↓reduceDIte]
        exact hcell_int_fα' ⟨k, hk⟩)
    have h0 : (if hk : 0 < P.n + 1 then P.points ⟨0, hk⟩ else b) = a := by
      simp [P.left_eq]
    have hn : (if hk : P.n < P.n + 1 then P.points ⟨P.n, hk⟩ else b) = b := by
      have hlast : (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n := rfl
      simp [hlast, P.right_eq]
    rw [h0, hn] at hsum
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [show i.1 < P.n + 1 by omega, show i.1 + 1 < P.n + 1 by omega, ↓reduceDIte]
    rfl
  have hftc : ∀ i : Fin P.n,
      α (P.points i.succ) - α (P.points i.castSucc) =
        ∫ x in (P.points i.castSucc)..(P.points i.succ), α' x := fun i ↦ by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_) (hcell_int_α' i)
    rw [uIcc_of_le (P.subinterval_lt i).le] at hx
    exact hderiv x ⟨(P.points_mem_Icc i.castSucc).1.trans hx.1,
      hx.2.trans (P.points_mem_Icc i.succ).2⟩
  have hdiff_eq : riemannStieltjesSum f α P t - ∫ x in a..b, f x * α' x =
      ∑ i : Fin P.n,
        ∫ x in (P.points i.castSucc)..(P.points i.succ), (f (t i) - f x) * α' x := by
    rw [riemannStieltjesSum, hsplit_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hftc i, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hcell_int_α' i).const_mul (f (t i))) (hcell_int_fα' i)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  have hcell_bound : ∀ i : Fin P.n,
      |∫ x in (P.points i.castSucc)..(P.points i.succ), (f (t i) - f x) * α' x| ≤
        (ε / (K * (b - a) + 1) * K) * (P.points i.succ - P.points i.castSucc) := by
    intro i
    have hpt_bound : ∀ x ∈ uIoc (P.points i.castSucc) (P.points i.succ),
        ‖(f (t i) - f x) * α' x‖ ≤ ε / (K * (b - a) + 1) * K := by
      intro x hx
      rw [uIoc_of_le (P.subinterval_lt i).le] at hx
      have ht_mem : t i ∈ Icc a b :=
        ⟨(P.points_mem_Icc i.castSucc).1.trans (ht i).1,
          (ht i).2.trans (P.points_mem_Icc i.succ).2⟩
      have hx_mem : x ∈ Icc a b :=
        ⟨(P.points_mem_Icc i.castSucc).1.trans hx.1.le,
          hx.2.trans (P.points_mem_Icc i.succ).2⟩
      have hdist : dist (t i) x < δ := by
        rw [Real.dist_eq, abs_lt]
        have hlen : P.points i.succ - P.points i.castSucc < δ :=
          lt_of_le_of_lt (P.subinterval_length_le_mesh i) hmesh
        constructor <;> linarith [(ht i).1, (ht i).2, hx.1, hx.2]
      have hf_err : |f (t i) - f x| ≤ ε / (K * (b - a) + 1) := by
        simpa [Real.dist_eq] using (hunif (t i) ht_mem x hx_mem hdist).le
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hf_err (hα'_le x hx_mem) (abs_nonneg _) (by positivity)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bound
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (P.subinterval_lt i).le)] at hnorm
    exact hnorm
  have htelescope : ∑ i : Fin P.n, (P.points i.succ - P.points i.castSucc) = b - a := by
    simpa [P.left_eq, P.right_eq] using sum_fin_sub P.points
  calc |riemannStieltjesSum f α P t - ∫ x in a..b, f x * α' x|
      = |∑ i : Fin P.n,
          ∫ x in (P.points i.castSucc)..(P.points i.succ), (f (t i) - f x) * α' x| := by
        rw [hdiff_eq]
    _ ≤ ∑ i : Fin P.n,
          |∫ x in (P.points i.castSucc)..(P.points i.succ), (f (t i) - f x) * α' x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin P.n,
          (ε / (K * (b - a) + 1) * K) * (P.points i.succ - P.points i.castSucc) :=
        Finset.sum_le_sum fun i _ ↦ hcell_bound i
    _ = (ε / (K * (b - a) + 1) * K) * (b - a) := by
        rw [← Finset.mul_sum, htelescope]
    _ < ε := by
        have hden : 0 < K * (b - a) + 1 := by positivity
        calc (ε / (K * (b - a) + 1) * K) * (b - a)
            = ε * (K * (b - a)) / (K * (b - a) + 1) := by ring
          _ < ε := by
              rw [div_lt_iff₀ hden]
              nlinarith

/-- **Reduction of Lebesgue–Stieltjes integral to ordinary Riemann/interval integral
(`main.tex:194-195`)**: if `α : StieltjesFunction ℝ` is continuously differentiable with derivative
`α'` on `[a, b]` (`a < b`) and `f` is continuous on `[a, b]`, then
`∫ x in Ioc a b, f x ∂α.measure = ∫ x in a..b, f x * α' x`. -/
theorem setIntegral_stieltjes_eq_intervalIntegral_mul_deriv {a b : ℝ} (hab : a < b)
    (α : StieltjesFunction ℝ) {f α' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt α (α' x) x)
    (hα' : ContinuousOn α' (Icc a b)) :
    ∫ x in Ioc a b, f x ∂α.measure = ∫ x in a..b, f x * α' x :=
  (hasRiemannStieltjesIntegral_stieltjes_eq_setIntegral hab α hf).unique
    (hasRiemannStieltjesIntegral_eq_intervalIntegral_mul_deriv hab hf hderiv hα')

/-- **Classical Riemann integral equals Mathlib `intervalIntegral` (`main.tex:194`)**: for any
continuous `f` on `[a, b]` (`a < b`), the partition-based Riemann sum limit with `α = id` equals
`∫ x in a..b, f x`. -/
theorem hasRiemannStieltjesIntegral_id_eq_intervalIntegral {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    HasRiemannStieltjesIntegral f id a b (∫ x in a..b, f x) := by
  have h := hasRiemannStieltjesIntegral_eq_intervalIntegral_mul_deriv hab (α := id)
    (α' := fun _ ↦ 1) hf (fun x _ ↦ hasDerivAt_id x) continuousOn_const
  simpa only [mul_one] using h

end LebesgueStieltjesAndRiemannReductions

end Papers.arxiv_2607_27298
