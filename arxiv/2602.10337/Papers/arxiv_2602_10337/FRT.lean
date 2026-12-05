module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski, Guy
   Even, Agnieszka Tatarczuk, "Online Bisection with Ring Demands", arXiv:2602.10337,
   https://arxiv.org/abs/2602.10337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10337.HST
public import Cslib.Probability.PMF
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Discrete-Grid FRT Probabilistic Tree Embedding

Self-contained discrete-time formalization of the Fakcharoenphol–Rao–Talwar (FRT) probabilistic
embedding of any finite metric space $(S, d)$ ($|S| \ge 2$) into $\tau$-separated hierarchically
well-separated trees ($\tau$-HSTs), specialized to $\tau = 8$ for downstream use in the
randomized $O(\log^2 |S|)$-competitive Metrical Task Systems (MTS) algorithm (`HstMts.lean`).

By discretizing the random radial shift onto a fine uniform grid `Fin M`, the entire FRT
distribution is represented as a pure finite `PMF (HST S)` (zero measure theory), while achieving
expected stretch at most $20 (1 + \ln |S|)$ on $\tau = 8$-HSTs.

## Main definitions

* `Papers.arxiv_2602_10337.FRTParams`, `mkFRTParams`: scale, level, and grid parameters for a
  finite metric space.
* `Papers.arxiv_2602_10337.frtPMF`: discrete-grid FRT distribution over $8$-HSTs of a finite
  metric space $(S, d)$ with $2 \le |S|$.

## Main results

* `Papers.arxiv_2602_10337.frtPMF_valid`: every tree in the support of `frtPMF` is well-formed,
  $8$-separated, covers `Finset.univ`, and dominates `dist`.
* `Papers.arxiv_2602_10337.frtPMF_expected_stretch`: for every `u v : S`,
  $\mathbb{E}_{T \sim \mathrm{frtPMF}}[d_T(u, v)] \le 20 (1 + \ln |S|) \cdot d(u, v)$.
-/

open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2602_10337

/-! ### Elementary Analytic & Combinatorial Lemmas for FRT -/

section FRTHelpers

private lemma harmonic_sum_le_one_add_log :
    ∀ N : ℕ, 1 ≤ N →
      (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1)) ≤ 1 + Real.log (N : ℝ) := by
  intro N hN
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have ih' := ih hk
      rw [Finset.sum_range_succ]
      have hpos1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hdiv_pos : (0 : ℝ) < ((k + 2 : ℝ) / (k + 1 : ℝ)) := div_pos hpos2 hpos1
      have hlog := Real.one_sub_inv_le_log_of_pos hdiv_pos
      rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog
      have halg : 1 - ((k + 2 : ℝ) / (k + 1 : ℝ))⁻¹ = 1 / (k + 2 : ℝ) := by
        field_simp
        ring
      rw [halg] at hlog
      push_cast at ih' ⊢
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      linarith

private lemma grid_count_mul_step_le {M : ℕ} (L₀ h a b : ℝ) (hh : 0 < h) :
    ((Finset.univ.filter (fun m : Fin M ↦ a ≤ L₀ + h * (m : ℝ) ∧ L₀ + h * (m : ℝ) < b)).card : ℝ) *
        h ≤
      max 0 (min (L₀ + h * (M : ℝ)) b - max L₀ a) + h := by
  set A := Finset.univ.filter (fun m : Fin M ↦ a ≤ L₀ + h * (m : ℝ) ∧ L₀ + h * (m : ℝ) < b)
  by_cases hne : A.Nonempty
  · set m₁ := A.min' hne
    set m₂ := A.max' hne
    have hm1 : m₁ ∈ A := Finset.min'_mem A hne
    have hm2 : m₂ ∈ A := Finset.max'_mem A hne
    have hle12 : m₁.val ≤ m₂.val := Finset.min'_le A m₂ hm2
    have hcard_le : A.card ≤ m₂.val - m₁.val + 1 := by
      have himg : A.image Fin.val ⊆ Finset.Icc m₁.val m₂.val := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le A m hm, Finset.le_max' A m hm⟩
      have hc := Finset.card_le_card himg
      rw [Finset.card_image_of_injective A Fin.val_injective, Nat.card_Icc] at hc
      omega
    have h1 : (A.card : ℝ) ≤ (m₂.val : ℝ) - (m₁.val : ℝ) + 1 := by
      have : (A.card : ℝ) ≤ ((m₂.val - m₁.val + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
      rw [Nat.cast_add, Nat.cast_sub hle12, Nat.cast_one] at this
      exact this
    have hmul : (A.card : ℝ) * h ≤ (L₀ + h * (m₂.val : ℝ)) - (L₀ + h * (m₁.val : ℝ)) + h := by
      have := mul_le_mul_of_nonneg_right h1 hh.le
      linarith
    have ha1 : a ≤ L₀ + h * (m₁.val : ℝ) := (Finset.mem_filter.mp hm1).2.1
    have hb2 : L₀ + h * (m₂.val : ℝ) < b := (Finset.mem_filter.mp hm2).2.2
    have hL1 : L₀ ≤ L₀ + h * (m₁.val : ℝ) := by
      have : (0 : ℝ) ≤ h * (m₁.val : ℝ) := by positivity
      linarith
    have hL2 : L₀ + h * (m₂.val : ℝ) ≤ L₀ + h * (M : ℝ) := by
      have : (m₂.val : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr m₂.isLt.le
      nlinarith
    have hmin : L₀ + h * (m₂.val : ℝ) ≤ min (L₀ + h * (M : ℝ)) b := le_min hL2 hb2.le
    have hmax : max L₀ a ≤ L₀ + h * (m₁.val : ℝ) := max_le hL1 ha1
    have hgap : (L₀ + h * (m₂.val : ℝ)) - (L₀ + h * (m₁.val : ℝ)) ≤
        max 0 (min (L₀ + h * (M : ℝ)) b - max L₀ a) :=
      le_trans (by linarith) (le_max_right _ _)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    linarith [le_max_left (0 : ℝ) (min (L₀ + h * (M : ℝ)) b - max L₀ a)]

private lemma sum_interval_overlap_le (c : ℕ → ℝ) (hmono : ∀ i, c i ≤ c (i + 1))
    (a b : ℝ) :
    ∀ L : ℕ,
      (∑ i ∈ Finset.range L, max 0 (min (c (i + 1)) b - max (c i) a)) ≤
        max 0 (min (c L) b - max (c 0) a) := by
  intro L
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hc0k : c 0 ≤ c k := by
      clear ih
      induction k with
      | zero => exact le_rfl
      | succ j ihj => exact le_trans ihj (hmono j)
    have hck1 : c k ≤ c (k + 1) := hmono k
    have hstep :
        max 0 (min (c k) b - max (c 0) a) + max 0 (min (c (k + 1)) b - max (c k) a) ≤
          max 0 (min (c (k + 1)) b - max (c 0) a) := by
      by_cases h1 : c k ≤ a
      · have hzero : max 0 (min (c k) b - max (c 0) a) = 0 :=
          max_eq_left (by linarith [min_le_left (c k) b, le_max_right (c 0) a])
        have hmax1 : max (c k) a = a := max_eq_right h1
        have hmax0 : max (c 0) a = a := max_eq_right (le_trans hc0k h1)
        rw [hzero, zero_add, hmax1, hmax0]
      · push Not at h1
        by_cases h2 : b ≤ c k
        · have hzero : max 0 (min (c (k + 1)) b - max (c k) a) = 0 :=
            max_eq_left (by linarith [min_le_right (c (k + 1)) b, le_max_left (c k) a])
          have hmin1 : min (c k) b = b := min_eq_right h2
          have hmin2 : min (c (k + 1)) b = b := min_eq_right (le_trans h2 hck1)
          rw [hzero, add_zero, hmin1, hmin2]
        · push Not at h2
          have hmink : min (c k) b = c k := min_eq_left h2.le
          have hmaxk : max (c k) a = c k := max_eq_left h1.le
          have hnn1 : 0 ≤ c k - max (c 0) a := by
            linarith [max_le hc0k h1.le]
          have hnn2 : 0 ≤ min (c (k + 1)) b - c k := by
            linarith [le_min hck1 h2.le]
          rw [hmink, hmaxk, max_eq_right hnn1, max_eq_right hnn2]
          exact le_trans (by linarith) (le_max_right 0 _)
    linarith

private lemma perm_min_rank_card {S : Type} [Fintype S] [DecidableEq S]
    (e : Fin (Fintype.card S) ≃ S) {A : Finset S} {w : S} (hw : w ∈ A) :
    (Finset.univ.filter (fun π : Equiv.Perm S ↦
        ∀ x ∈ A, (e.symm (π.symm w)).val ≤ (e.symm (π.symm x)).val)).card * A.card =
      Fintype.card (Equiv.Perm S) := by
  let rank : Equiv.Perm S → S → ℕ := fun π x ↦ (e.symm (π.symm x)).val
  let P : S → Finset (Equiv.Perm S) := fun a ↦
    Finset.univ.filter (fun π : Equiv.Perm S ↦ ∀ x ∈ A, rank π a ≤ rank π x)
  have hrank_inj : ∀ π : Equiv.Perm S, Function.Injective (rank π) := by
    intro π x y hxy
    exact π.symm.injective (e.symm.injective (Fin.ext hxy))
  have hcard_eq : ∀ a ∈ A, (P a).card = (P w).card := by
    intro a ha
    refine Finset.card_nbij (fun π ↦ Equiv.swap w a * π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_coe, Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      dsimp only
      have hswap_w : rank (Equiv.swap w a * π) w = rank π a := by
        simp [rank, Equiv.Perm.mul_def]
      have hswap_x : rank (Equiv.swap w a * π) x = rank π (Equiv.swap w a x) := by
        simp [rank, Equiv.Perm.mul_def]
      rw [hswap_w, hswap_x]
      have hx' : Equiv.swap w a x ∈ A := by
        by_cases hxw : x = w
        · subst hxw; simpa using ha
        · by_cases hxa : x = a
          · subst hxa; simpa using hw
          · simpa [Equiv.swap_apply_of_ne_of_ne hxw hxa] using hx
      exact hπ.2 _ hx'
    · intro π₁ _ π₂ _ heq
      exact mul_left_cancel heq
    · intro σ hσ
      refine ⟨Equiv.swap w a * σ, ?_, by simp [← mul_assoc]⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      have hswap_a : rank (Equiv.swap w a * σ) a = rank σ w := by
        simp [rank, Equiv.Perm.mul_def]
      have hswap_x : rank (Equiv.swap w a * σ) x = rank σ (Equiv.swap w a x) := by
        simp [rank, Equiv.Perm.mul_def]
      rw [hswap_a, hswap_x]
      have hx' : Equiv.swap w a x ∈ A := by
        by_cases hxw : x = w
        · subst hxw; simpa using ha
        · by_cases hxa : x = a
          · subst hxa; simpa using hw
          · simpa [Equiv.swap_apply_of_ne_of_ne hxw hxa] using hx
      exact hσ.2 _ hx'
  have hdisj : Set.PairwiseDisjoint (↑A : Set S) P := by
    intro a _ b _ hab
    change Disjoint (P a) (P b)
    rw [Finset.disjoint_left]
    intro π hπa hπb
    have h1 := (Finset.mem_filter.mp hπa).2 b (by assumption)
    have h2 := (Finset.mem_filter.mp hπb).2 a (by assumption)
    exact hab (hrank_inj π (le_antisymm h1 h2))
  have hunion : A.biUnion P = Finset.univ := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image A (rank π) ⟨w, hw⟩
    exact ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin⟩⟩
  have hsum := Finset.card_biUnion hdisj
  rw [hunion, Finset.card_univ] at hsum
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum.symm

end FRTHelpers

/-! ### Discrete-Grid FRT Construction -/

/-- Positive parameters `(s, L, M)` for the discrete-grid $\tau$-HST FRT embedding on a finite
metric space `(S, d)` with `2 ≤ Fintype.card S`. -/
structure FRTParams (S : Type) [Fintype S] [DecidableEq S] [MetricSpace S] (τ : ℝ) where
  /-- Separation factor strictly exceeds `1`. -/
  tau_gt_one : 1 < τ
  /-- Minimum nonzero pairwise distance in `S`. -/
  minDist : ℝ
  /-- Maximum pairwise distance in `S`. -/
  maxDist : ℝ
  /-- Base scale $s = \delta_{\min} / (2 \tau)$. -/
  scale : ℝ
  /-- Number of hierarchical levels $L$. -/
  levels : ℕ
  /-- Grid resolution $M \ge 1$. -/
  gridSize : ℕ
  /-- Positivity of `minDist`. -/
  minDist_pos : 0 < minDist
  /-- Lower bound on distinct pairwise distances. -/
  minDist_le : ∀ u v : S, u ≠ v → minDist ≤ dist u v
  /-- Upper bound on all pairwise distances. -/
  le_maxDist : ∀ u v : S, dist u v ≤ maxDist
  /-- Scale identity. -/
  scale_eq : scale = minDist / (2 * τ)
  /-- Top level exceeds `maxDist`. -/
  maxDist_lt : maxDist < scale * τ ^ levels
  /-- Grid size is positive. -/
  gridSize_pos : 0 < gridSize
  /-- Discretization error across all levels is at most `minDist`. -/
  grid_err_le : (∑ i ∈ Finset.range levels, 2 * scale * τ ^ (i + 2)) / (gridSize : ℝ) ≤ minDist

section FRTConstruction

variable {S : Type} [Fintype S] [DecidableEq S] [MetricSpace S]

/-- Construct valid `FRTParams` for any finite metric space `(S, d)` with `2 ≤ |S|` and `τ > 1`. -/
noncomputable def mkFRTParams (hcard : 2 ≤ Fintype.card S) {τ : ℝ} (hτ : 1 < τ) :
    FRTParams S τ := by
  classical
  let offDiag : Finset (S × S) := Finset.univ.filter (fun p : S × S ↦ p.1 ≠ p.2)
  have hoff_ne : offDiag.Nonempty := by
    have h1 : 1 < Fintype.card S := by omega
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card h1
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  let dists : Finset ℝ := offDiag.image (fun p ↦ dist p.1 p.2)
  have hd_ne : dists.Nonempty := hoff_ne.image _
  let δ := dists.min' hd_ne
  let Δ := dists.max' hd_ne
  have hδ_pos : 0 < δ := by
    obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hd_ne)
    dsimp only [δ]
    rw [← hp_eq]
    exact dist_pos.mpr (Finset.mem_filter.mp hp).2
  have hδ_le : ∀ u v : S, u ≠ v → δ ≤ dist u v := by
    intro u v huv
    exact Finset.min'_le dists _ (Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩)
  have hΔ_ge : ∀ u v : S, dist u v ≤ Δ := by
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [dist_self]
      have hδΔ : δ ≤ Δ := Finset.min'_le dists Δ (Finset.max'_mem dists hd_ne)
      linarith
    · exact Finset.le_max' dists _ (Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩)
  let s := δ / (2 * τ)
  have hs_pos : 0 < s := div_pos hδ_pos (by linarith)
  have hexL : ∃ L : ℕ, Δ < s * τ ^ L := by
    have hbern : ∀ k : ℕ, 1 + (k : ℝ) * (τ - 1) ≤ τ ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Nat.cast_succ]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) * (τ - 1) := by
          have : 0 < τ - 1 := by linarith
          positivity
        nlinarith
    refine ⟨Nat.ceil (Δ / (s * (τ - 1))) + 1, ?_⟩
    have hτ1 : 0 < τ - 1 := by linarith
    have hceil : Δ / (s * (τ - 1)) ≤ (Nat.ceil (Δ / (s * (τ - 1))) : ℝ) := Nat.le_ceil _
    have hlt : Δ / (s * (τ - 1)) < ((Nat.ceil (Δ / (s * (τ - 1))) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hmul := (div_lt_iff₀ (mul_pos hs_pos hτ1)).mp hlt
    have hb := hbern (Nat.ceil (Δ / (s * (τ - 1))) + 1)
    nlinarith
  let L := Classical.choose hexL
  have hL : Δ < s * τ ^ L := Classical.choose_spec hexL
  let errNum : ℝ := ∑ i ∈ Finset.range L, 2 * s * τ ^ (i + 2)
  let M : ℕ := Nat.ceil (errNum / δ) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_err : errNum / (M : ℝ) ≤ δ := by
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    rw [div_le_iff₀ hM_real]
    have hceil : errNum / δ ≤ (M : ℝ) := by
      have hc : errNum / δ ≤ (Nat.ceil (errNum / δ) : ℝ) := Nat.le_ceil _
      have h1 : (Nat.ceil (errNum / δ) : ℝ) ≤ (M : ℝ) := by
        simp only [M, Nat.cast_add, Nat.cast_one]; linarith
      linarith
    have := (div_le_iff₀ hδ_pos).mp hceil
    linarith
  exact {
    tau_gt_one := hτ
    minDist := δ
    maxDist := Δ
    scale := s
    levels := L
    gridSize := M
    minDist_pos := hδ_pos
    minDist_le := hδ_le
    le_maxDist := hΔ_ge
    scale_eq := rfl
    maxDist_lt := hL
    gridSize_pos := hM_pos
    grid_err_le := hM_err
  }

/-- Grid radius at level `i` for grid shift `m : Fin P.gridSize`. -/
noncomputable def frtRadius {τ : ℝ} (P : FRTParams S τ) (m : Fin P.gridSize) (i : ℕ) : ℝ :=
  P.scale * τ ^ i * (1 + (τ - 1) * (m : ℝ) / (P.gridSize : ℝ))

private lemma frtParams_scale_pos {τ : ℝ} (P : FRTParams S τ) : 0 < P.scale := by
  rw [P.scale_eq]
  exact div_pos P.minDist_pos (by linarith [P.tau_gt_one])

private lemma frtRadius_bounds {τ : ℝ} (P : FRTParams S τ) (m : Fin P.gridSize) (i : ℕ) :
    P.scale * τ ^ i ≤ frtRadius P m i ∧ frtRadius P m i < P.scale * τ ^ (i + 1) := by
  have hτ := P.tau_gt_one
  have hs := frtParams_scale_pos P
  have hM : (0 : ℝ) < (P.gridSize : ℝ) := Nat.cast_pos.mpr P.gridSize_pos
  have hpow : 0 < τ ^ i := pow_pos (by linarith) i
  have hsp : 0 < P.scale * τ ^ i := mul_pos hs hpow
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hmM : (m : ℝ) < (P.gridSize : ℝ) := Nat.cast_lt.mpr m.isLt
  have hfrac0 : 0 ≤ (τ - 1) * (m : ℝ) / (P.gridSize : ℝ) := by positivity
  have hfrac1 : (τ - 1) * (m : ℝ) / (P.gridSize : ℝ) < τ - 1 := by
    rw [div_lt_iff₀ hM]; nlinarith
  unfold frtRadius
  constructor
  · nlinarith
  · rw [pow_succ, ← mul_assoc]; nlinarith

private lemma frtRadius_pos {τ : ℝ} (P : FRTParams S τ) (m : Fin P.gridSize) (i : ℕ) :
    0 < frtRadius P m i := by
  have hs := frtParams_scale_pos P
  have hpow : 0 < τ ^ i := pow_pos (by linarith [P.tau_gt_one]) i
  exact lt_of_lt_of_le (mul_pos hs hpow) (frtRadius_bounds P m i).1

/-- Level-`i` FRT cluster center of `z`: the minimum-rank element of `S` (under `π` and fixed
enumeration `e`) within distance `frtRadius P m i` of `z`. -/
noncomputable def frtCenter {τ : ℝ} (P : FRTParams S τ) (e : Fin (Fintype.card S) ≃ S)
    (π : Equiv.Perm S) (m : Fin P.gridSize) (i : ℕ) (z : S) : S := by
  classical
  let ball := Finset.univ.filter (fun w : S ↦ dist z w ≤ frtRadius P m i)
  have hball : ball.Nonempty :=
    ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [dist_self]; exact (frtRadius_pos P m i).le⟩⟩
  exact Classical.choose (Finset.exists_min_image ball (fun w ↦ (e.symm (π.symm w)).val) hball)

private lemma frtCenter_dist_le {τ : ℝ} (P : FRTParams S τ) (e : Fin (Fintype.card S) ≃ S)
    (π : Equiv.Perm S) (m : Fin P.gridSize) (i : ℕ) (z : S) :
    dist z (frtCenter P e π m i z) ≤ frtRadius P m i := by
  classical
  unfold frtCenter
  have hspec := Classical.choose_spec
    (Finset.exists_min_image
      (Finset.univ.filter (fun w : S ↦ dist z w ≤ frtRadius P m i))
      (fun w ↦ (e.symm (π.symm w)).val)
      ⟨z, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [dist_self]; exact (frtRadius_pos P m i).le⟩⟩)
  exact (Finset.mem_filter.mp hspec.1).2

private lemma frtCenter_rank_le {τ : ℝ} (P : FRTParams S τ) (e : Fin (Fintype.card S) ≃ S)
    (π : Equiv.Perm S) (m : Fin P.gridSize) (i : ℕ) {z w : S}
    (hw : dist z w ≤ frtRadius P m i) :
    (e.symm (π.symm (frtCenter P e π m i z))).val ≤ (e.symm (π.symm w)).val := by
  classical
  unfold frtCenter
  have hspec := Classical.choose_spec
    (Finset.exists_min_image
      (Finset.univ.filter (fun w : S ↦ dist z w ≤ frtRadius P m i))
      (fun w ↦ (e.symm (π.symm w)).val)
      ⟨z, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [dist_self]; exact (frtRadius_pos P m i).le⟩⟩)
  exact hspec.2 w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)

private lemma frtCenter_zero {τ : ℝ} (P : FRTParams S τ) (e : Fin (Fintype.card S) ≃ S)
    (π : Equiv.Perm S) (m : Fin P.gridSize) (z : S) :
    frtCenter P e π m 0 z = z := by
  have hd := frtCenter_dist_le P e π m 0 z
  have hlt : frtRadius P m 0 < P.minDist := by
    have hb := (frtRadius_bounds P m 0).2
    rw [zero_add, pow_one] at hb
    have hτ := P.tau_gt_one
    have hs : P.scale * τ = P.minDist / 2 := by
      rw [P.scale_eq]
      field_simp [show (τ : ℝ) ≠ 0 by linarith]
    linarith [P.minDist_pos, hb, hs]
  by_contra hne
  have hge := P.minDist_le z (frtCenter P e π m 0 z) (Ne.symm hne)
  linarith

private lemma frtCenter_top {τ : ℝ} (P : FRTParams S τ) (e : Fin (Fintype.card S) ≃ S)
    (π : Equiv.Perm S) (m : Fin P.gridSize) (u v : S) :
    frtCenter P e π m P.levels u = frtCenter P e π m P.levels v := by
  have hball : ∀ z w : S, dist z w ≤ frtRadius P m P.levels := by
    intro z w
    have h1 := P.le_maxDist z w
    have h2 := P.maxDist_lt
    have h3 := (frtRadius_bounds P m P.levels).1
    linarith
  have h1 := frtCenter_rank_le P e π m P.levels (hball u (frtCenter P e π m P.levels v))
  have h2 := frtCenter_rank_le P e π m P.levels (hball v (frtCenter P e π m P.levels u))
  exact π.symm.injective (e.symm.injective (Fin.ext (le_antisymm h1 h2)))

/-- Recursively construct a compressed $\tau$-HST from the level-`i` cluster `U`. Degree-1
internal nodes are compressed directly into their unique child. -/
noncomputable def buildHST {τ : ℝ} (P : FRTParams S τ) (e : Fin (Fintype.card S) ≃ S)
    (π : Equiv.Perm S) (m : Fin P.gridSize) :
    ∀ (_i : ℕ) (U : Finset S), U.Nonempty → HST S
  | 0, U, hU => HST.leaf hU.choose
  | k + 1, U, hU =>
    if h1 : U.card = 1 then
      HST.leaf (Finset.card_eq_one.mp h1).choose
    else
      let keys := (U.image (frtCenter P e π m k)).toList
      if keys.length ≤ 1 then
        buildHST P e π m k U hU
      else
        HST.node (P.scale * τ ^ (k + 2))
          (keys.attach.map fun ⟨c, hc⟩ ↦
            let Uc := U.filter (fun z ↦ frtCenter P e π m k z = c)
            have hUc : Uc.Nonempty := by
              have hmem : c ∈ U.image (frtCenter P e π m k) := Finset.mem_toList.mp hc
              rcases Finset.mem_image.mp hmem with ⟨z, hz, rfl⟩
              exact ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
            buildHST P e π m k Uc hUc)

private lemma buildHST_spec {τ : ℝ} (P : FRTParams S τ) (e : Fin (Fintype.card S) ≃ S)
    (π : Equiv.Perm S) (m : Fin P.gridSize) :
    ∀ (i : ℕ) (U : Finset S) (hU : U.Nonempty),
      (∀ u ∈ U, ∀ v ∈ U, frtCenter P e π m i u = frtCenter P e π m i v) →
      let T := buildHST P e π m i U hU
      T.leaves = U ∧
      T.IsWellFormed ∧
      T.IsTauSeparated τ ∧
      (∀ w cs, T = HST.node w cs → w ≤ P.scale * τ ^ (i + 1)) ∧
      (∀ u ∈ U, ∀ v ∈ U, dist u v ≤ T.hstDist u v) ∧
      (∀ u ∈ U, ∀ v ∈ U,
        T.hstDist u v ≤
          ∑ j ∈ Finset.range i,
            if frtCenter P e π m j u ≠ frtCenter P e π m j v then
              2 * P.scale * τ ^ (j + 2)
            else 0) := by
  intro i
  induction i with
  | zero =>
    intro U hU hinv
    have hsing : U = {hU.choose} := by
      ext z
      simp only [Finset.mem_singleton]
      refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hU.choose_spec⟩
      have heq := hinv z hz hU.choose hU.choose_spec
      rwa [frtCenter_zero, frtCenter_zero] at heq
    refine ⟨?_, HST.isWellFormed_leaf _, HST.isTauSeparated_leaf _ _, ?_, ?_, ?_⟩
    · rw [buildHST, HST.leaves_leaf, ← hsing]
    · intro w cs h; simp [buildHST] at h
    · intro u hu v hv
      have hu' : u = hU.choose := Finset.mem_singleton.mp (hsing ▸ hu)
      have hv' : v = hU.choose := Finset.mem_singleton.mp (hsing ▸ hv)
      subst hu'; subst hv'
      simp [buildHST]
    · intro u _ v _
      simp [buildHST]
  | succ k ih =>
    intro U hU hinv
    have hτ := P.tau_gt_one
    have hs := frtParams_scale_pos P
    unfold buildHST
    dsimp only
    split_ifs with h1 hk1
    · -- Singleton cluster U = {x}
      set x := (Finset.card_eq_one.mp h1).choose
      have hx : U = {x} := (Finset.card_eq_one.mp h1).choose_spec
      refine ⟨?_, HST.isWellFormed_leaf _, HST.isTauSeparated_leaf _ _, ?_, ?_, ?_⟩
      · rw [HST.leaves_leaf, ← hx]
      · intro w cs h; cases h
      · intro u hu v hv
        rw [hx, Finset.mem_singleton] at hu hv
        subst hu; subst hv; simp
      · intro u _ v _
        simp only [HST.hstDist_leaf]
        exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
    · -- Degree-1 compression: all elements of U share the same level-k center
      have hinv_k : ∀ u ∈ U, ∀ v ∈ U, frtCenter P e π m k u = frtCenter P e π m k v := by
        have hcard_img : (U.image (frtCenter P e π m k)).card ≤ 1 := by
          simpa [Finset.length_toList] using hk1
        intro u hu v hv
        exact Finset.card_le_one.mp hcard_img _
          (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv)
      obtain ⟨hleaves, hwf, hsep, hwle, hdom, hub⟩ := ih U hU hinv_k
      refine ⟨hleaves, hwf, hsep, ?_, hdom, ?_⟩
      · intro w cs hT
        have hle1 := hwle w cs hT
        have hpow_le : P.scale * τ ^ (k + 1) ≤ P.scale * τ ^ (k + 1 + 1) := by
          rw [pow_succ (a := τ) (k + 1), ← mul_assoc]
          have : 0 < P.scale * τ ^ (k + 1) := mul_pos hs (pow_pos (by linarith) _)
          nlinarith
        exact le_trans hle1 hpow_le
      · intro u hu v hv
        rw [Finset.sum_range_succ]
        have hnn : 0 ≤ (if frtCenter P e π m k u ≠ frtCenter P e π m k v then
            2 * P.scale * τ ^ (k + 2) else 0) := by split_ifs <;> positivity
        linarith [hub u hu v hv]
    · -- Split into ≥ 2 children
      set keys := (U.image (frtCenter P e π m k)).toList
      let childOf : {c // c ∈ keys} → HST S := fun ⟨c, hc⟩ ↦
        buildHST P e π m k (U.filter (fun z ↦ frtCenter P e π m k z = c))
          (by
            rcases Finset.mem_image.mp (Finset.mem_toList.mp hc) with ⟨z, hz, rfl⟩
            exact ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩)
      let cs := keys.attach.map childOf
      have hchild_spec : ∀ (p : {c // c ∈ keys}),
          let Uc := U.filter (fun z ↦ frtCenter P e π m k z = p.1)
          (childOf p).leaves = Uc ∧
          (childOf p).IsWellFormed ∧
          (childOf p).IsTauSeparated τ ∧
          (∀ w' cs', childOf p = HST.node w' cs' → w' ≤ P.scale * τ ^ (k + 1)) ∧
          (∀ u ∈ Uc, ∀ v ∈ Uc, dist u v ≤ (childOf p).hstDist u v) ∧
          (∀ u ∈ Uc, ∀ v ∈ Uc,
            (childOf p).hstDist u v ≤
              ∑ j ∈ Finset.range k,
                if frtCenter P e π m j u ≠ frtCenter P e π m j v then
                  2 * P.scale * τ ^ (j + 2)
                else 0) := by
        intro ⟨c, hc⟩
        refine ih _ _ fun u hu v hv ↦ ?_
        rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
      have hleaves : (HST.node (P.scale * τ ^ (k + 2)) cs).leaves = U := by
        ext z
        rw [HST.mem_leaves_node]
        constructor
        · rintro ⟨d, hd, hzd⟩
          rcases List.mem_map.mp hd with ⟨p, _, rfl⟩
          rw [(hchild_spec p).1] at hzd
          exact (Finset.mem_filter.mp hzd).1
        · intro hz
          have hc : frtCenter P e π m k z ∈ keys :=
            Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hz)
          refine ⟨childOf ⟨frtCenter P e π m k z, hc⟩,
            List.mem_map.mpr ⟨⟨frtCenter P e π m k z, hc⟩, List.mem_attach _ _, rfl⟩, ?_⟩
          rw [(hchild_spec ⟨frtCenter P e π m k z, hc⟩).1]
          exact Finset.mem_filter.mpr ⟨hz, rfl⟩
      have hpw : cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.leaves c₂.leaves) := by
        have hnd : keys.Nodup := Finset.nodup_toList _
        have hnd_att : keys.attach.Pairwise (fun p q ↦ p.1 ≠ q.1) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          have ha' : a < keys.length := by simpa using ha
          have hb' : b < keys.length := by simpa using hb
          have hne : keys[a] ≠ keys[b] :=
            fun h ↦ absurd ((hnd.getElem_inj_iff (hi := ha') (hj := hb')).mp h) (ne_of_lt hab)
          simpa using hne
        rw [List.pairwise_map]
        refine hnd_att.imp fun {p q} hpq ↦ ?_
        rw [(hchild_spec p).1, (hchild_spec q).1, Finset.disjoint_left]
        intro z hzp hzq
        exact hpq ((Finset.mem_filter.mp hzp).2.symm.trans (Finset.mem_filter.mp hzq).2)
      have hwf : (HST.node (P.scale * τ ^ (k + 2)) cs).IsWellFormed := by
        rw [HST.isWellFormed_node_iff]
        refine ⟨mul_pos hs (pow_pos (by linarith) _), ?_, ?_, hpw⟩
        · simp only [cs, List.length_map, List.length_attach]; omega
        · intro d hd
          rcases List.mem_map.mp hd with ⟨p, _, rfl⟩
          exact (hchild_spec p).2.1
      have hsep : (HST.node (P.scale * τ ^ (k + 2)) cs).IsTauSeparated τ := by
        rw [HST.isTauSeparated_node_iff]
        intro d hd
        rcases List.mem_map.mp hd with ⟨p, _, rfl⟩
        refine ⟨(hchild_spec p).2.2.1, fun w' cs' heq ↦ ?_⟩
        have hle := (hchild_spec p).2.2.2.1 w' cs' heq
        have hdiv : P.scale * τ ^ (k + 2) / τ = P.scale * τ ^ (k + 1) := by
          rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]
          field_simp [show (τ : ℝ) ≠ 0 by linarith]
        linarith
      refine ⟨hleaves, hwf, hsep, ?_, ?_, ?_⟩
      · intro w' cs' h
        injection h with hw' _
        rw [← hw']
      · intro u hu v hv
        have hcu : frtCenter P e π m k u ∈ keys :=
          Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hu)
        have hcv : frtCenter P e π m k v ∈ keys :=
          Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hv)
        by_cases hceq : frtCenter P e π m k u = frtCenter P e π m k v
        · let p : {c // c ∈ keys} := ⟨frtCenter P e π m k u, hcu⟩
          have hp_mem : childOf p ∈ cs := List.mem_map.mpr ⟨p, List.mem_attach _ _, rfl⟩
          have hup : u ∈ (childOf p).leaves := by
            rw [(hchild_spec p).1]; exact Finset.mem_filter.mpr ⟨hu, rfl⟩
          have hvp : v ∈ (childOf p).leaves := by
            rw [(hchild_spec p).1]; exact Finset.mem_filter.mpr ⟨hv, hceq.symm⟩
          rw [HST.hstDist_node_of_same_child hwf hp_mem hup hvp]
          exact (hchild_spec p).2.2.2.2.1 u (by rwa [(hchild_spec p).1] at hup)
            v (by rwa [(hchild_spec p).1] at hvp)
        · let pu : {c // c ∈ keys} := ⟨frtCenter P e π m k u, hcu⟩
          let pv : {c // c ∈ keys} := ⟨frtCenter P e π m k v, hcv⟩
          have hpu_mem : childOf pu ∈ cs := List.mem_map.mpr ⟨pu, List.mem_attach _ _, rfl⟩
          have hpv_mem : childOf pv ∈ cs := List.mem_map.mpr ⟨pv, List.mem_attach _ _, rfl⟩
          have hdisj : Disjoint (childOf pu).leaves (childOf pv).leaves := by
            rw [(hchild_spec pu).1, (hchild_spec pv).1, Finset.disjoint_left]
            intro z h1 h2
            exact hceq ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hup : u ∈ (childOf pu).leaves := by
            rw [(hchild_spec pu).1]; exact Finset.mem_filter.mpr ⟨hu, rfl⟩
          have hvp : v ∈ (childOf pv).leaves := by
            rw [(hchild_spec pv).1]; exact Finset.mem_filter.mpr ⟨hv, rfl⟩
          rw [HST.hstDist_node_of_diff_child hwf hpu_mem hpv_mem hdisj hup hvp]
          have hsame_top := hinv u hu v hv
          have hdu := frtCenter_dist_le P e π m (k + 1) u
          have hdv := frtCenter_dist_le P e π m (k + 1) v
          rw [← hsame_top] at hdv
          have hrb := (frtRadius_bounds P m (k + 1)).2
          have htri := dist_triangle_right u v (frtCenter P e π m (k + 1) u)
          linarith
      · intro u hu v hv
        have hcu : frtCenter P e π m k u ∈ keys :=
          Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hu)
        have hcv : frtCenter P e π m k v ∈ keys :=
          Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hv)
        rw [Finset.sum_range_succ]
        by_cases hceq : frtCenter P e π m k u = frtCenter P e π m k v
        · let p : {c // c ∈ keys} := ⟨frtCenter P e π m k u, hcu⟩
          have hp_mem : childOf p ∈ cs := List.mem_map.mpr ⟨p, List.mem_attach _ _, rfl⟩
          have hup : u ∈ (childOf p).leaves := by
            rw [(hchild_spec p).1]; exact Finset.mem_filter.mpr ⟨hu, rfl⟩
          have hvp : v ∈ (childOf p).leaves := by
            rw [(hchild_spec p).1]; exact Finset.mem_filter.mpr ⟨hv, hceq.symm⟩
          rw [HST.hstDist_node_of_same_child hwf hp_mem hup hvp]
          have hsub_ub := (hchild_spec p).2.2.2.2.2 u (by rwa [(hchild_spec p).1] at hup)
            v (by rwa [(hchild_spec p).1] at hvp)
          simp only [hceq, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
          exact hsub_ub
        · let pu : {c // c ∈ keys} := ⟨frtCenter P e π m k u, hcu⟩
          let pv : {c // c ∈ keys} := ⟨frtCenter P e π m k v, hcv⟩
          have hpu_mem : childOf pu ∈ cs := List.mem_map.mpr ⟨pu, List.mem_attach _ _, rfl⟩
          have hpv_mem : childOf pv ∈ cs := List.mem_map.mpr ⟨pv, List.mem_attach _ _, rfl⟩
          have hdisj : Disjoint (childOf pu).leaves (childOf pv).leaves := by
            rw [(hchild_spec pu).1, (hchild_spec pv).1, Finset.disjoint_left]
            intro z h1 h2
            exact hceq ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hup : u ∈ (childOf pu).leaves := by
            rw [(hchild_spec pu).1]; exact Finset.mem_filter.mpr ⟨hu, rfl⟩
          have hvp : v ∈ (childOf pv).leaves := by
            rw [(hchild_spec pv).1]; exact Finset.mem_filter.mpr ⟨hv, rfl⟩
          rw [HST.hstDist_node_of_diff_child hwf hpu_mem hpv_mem hdisj hup hvp]
          simp only [hceq, ne_eq, not_false_eq_true, ↓reduceIte]
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k,
              if frtCenter P e π m j u ≠ frtCenter P e π m j v then
                2 * P.scale * τ ^ (j + 2)
              else 0 := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
          linarith

private noncomputable def frtParams8 (hcard : 2 ≤ Fintype.card S) : FRTParams S 8 :=
  mkFRTParams (S := S) hcard (by norm_num : (1 : ℝ) < 8)

/-- Discrete-grid FRT probabilistic $8$-HST distribution on any finite metric space `(S, d)` with
`2 ≤ Fintype.card S`. -/
noncomputable def frtPMF (hcard : 2 ≤ Fintype.card S) : PMF (HST S) :=
  let P := frtParams8 (S := S) hcard
  let e := (Fintype.equivFin S).symm
  have _ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have _ : Nonempty (Fin P.gridSize) := ⟨⟨0, P.gridSize_pos⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm S × Fin P.gridSize)).map
    (fun p ↦ buildHST P e p.1 p.2 P.levels Finset.univ Finset.univ_nonempty)

/-- Every tree in the support of `frtPMF` is a well-formed $8$-separated HST whose leaves cover
`S` and whose ultrametric distance dominates `dist`. -/
theorem frtPMF_valid (hcard : 2 ≤ Fintype.card S) {T : HST S} (hT : T ∈ (frtPMF hcard).support) :
    T.IsWellFormed ∧ T.IsTauSeparated 8 ∧ T.leaves = Finset.univ ∧
      ∀ u v : S, dist u v ≤ T.hstDist u v := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  unfold frtPMF at hT
  rw [PMF.mem_support_map_iff] at hT
  rcases hT with ⟨⟨π, m⟩, _, rfl⟩
  obtain ⟨hleaves, hwf, hsep, _, hdom, _⟩ :=
    buildHST_spec (frtParams8 hcard) (Fintype.equivFin S).symm π m
      (frtParams8 hcard).levels Finset.univ Finset.univ_nonempty
      (fun u _ v _ ↦ frtCenter_top (frtParams8 hcard) (Fintype.equivFin S).symm π m u v)
  exact ⟨hwf, hsep, hleaves, fun u v ↦ hdom u (Finset.mem_univ u) v (Finset.mem_univ v)⟩

/-- Every tree in the support of `frtPMF` has root weight bounded by a finite constant depending
only on the metric space `(S, d)`. -/
theorem frtPMF_rootWeight_bounded (hcard : 2 ≤ Fintype.card S) :
    ∃ Wmax : ℝ, 0 ≤ Wmax ∧ ∀ T ∈ (frtPMF hcard).support, T.rootWeight ≤ Wmax := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let P := frtParams8 (S := S) hcard
  have hWmax : 0 ≤ P.scale * (8 : ℝ) ^ (P.levels + 1) := by
    have := frtParams_scale_pos P; positivity
  refine ⟨P.scale * (8 : ℝ) ^ (P.levels + 1), hWmax, fun T hT ↦ ?_⟩
  unfold frtPMF at hT
  rw [PMF.mem_support_map_iff] at hT
  rcases hT with ⟨⟨π, m⟩, _, rfl⟩
  obtain ⟨_, _, _, htop, _, _⟩ :=
    buildHST_spec P (Fintype.equivFin S).symm π m P.levels Finset.univ Finset.univ_nonempty
      (fun u _ v _ ↦ frtCenter_top P (Fintype.equivFin S).symm π m u v)
  cases hbuild :
      buildHST P (Fintype.equivFin S).symm π m P.levels Finset.univ Finset.univ_nonempty with
  | leaf _ => rw [HST.rootWeight_leaf]; exact hWmax
  | node w cs => rw [HST.rootWeight_node]; exact htop w cs hbuild

/-- Core expected-stretch bound over the finite product space `Equiv.Perm S × Fin P.gridSize`. -/
private theorem frt_expected_stretch_avg [Nonempty S] {τ : ℝ} (P : FRTParams S τ)
    (e : Fin (Fintype.card S) ≃ S) (hcard : 2 ≤ Fintype.card S) (u v : S) :
    (∑ p : Equiv.Perm S × Fin P.gridSize,
        (buildHST P e p.1 p.2 P.levels Finset.univ Finset.univ_nonempty).hstDist u v) /
        ((Fintype.card (Equiv.Perm S) : ℝ) * (P.gridSize : ℝ)) ≤
      (2 * τ ^ 2 / (τ - 1) + 1) * (1 + Real.log (Fintype.card S : ℝ)) * dist u v := by
  let T : Equiv.Perm S × Fin P.gridSize → HST S :=
    fun p ↦ buildHST P e p.1 p.2 P.levels Finset.univ Finset.univ_nonempty
  change (∑ p : Equiv.Perm S × Fin P.gridSize, (T p).hstDist u v) / _ ≤ _
  have hτ := P.tau_gt_one
  have hs := frtParams_scale_pos P
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm S) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : (0 : ℝ) < (P.gridSize : ℝ) := Nat.cast_pos.mpr P.gridSize_pos
  have hdenom_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm S) : ℝ) * (P.gridSize : ℝ) :=
    mul_pos hperm_pos hM_pos
  by_cases huv : u = v
  · subst huv
    simp only [HST.hstDist_self, Finset.sum_const_zero, zero_div, dist_self, mul_zero, le_rfl]
  -- Sort elements of S by nondecreasing min(dist u x, dist v x)
  let N := Fintype.card S
  let f : Fin N → ℝ := fun j ↦ min (dist u (e j)) (dist v (e j))
  let σ : Equiv.Perm (Fin N) := Tuple.sort f
  let w : Fin N ≃ S := σ.trans e
  have hw_mono : Monotone (fun j : Fin N ↦ min (dist u (w j)) (dist v (w j))) :=
    Tuple.monotone_sort f
  let a : Fin N → ℝ := fun j ↦ min (dist u (w j)) (dist v (w j))
  let b : Fin N → ℝ := fun j ↦ max (dist u (w j)) (dist v (w j))
  have hab_le : ∀ j : Fin N, a j ≤ b j := fun j ↦ le_trans (min_le_left _ _) (le_max_left _ _)
  have hgap_le : ∀ j : Fin N, b j - a j ≤ dist u v := by
    intro j
    have hdiff := abs_dist_sub_le u v (w j)
    rw [abs_le] at hdiff
    dsimp only [a, b]
    by_cases h : dist u (w j) ≤ dist v (w j)
    · rw [min_eq_left h, max_eq_right h]; linarith
    · push Not at h
      rw [min_eq_right h.le, max_eq_left h.le]; linarith
  -- Key separation implication: if frtCenter i u ≠ frtCenter i v, some w j cuts between u and v
  -- and precedes all w j' with j' ≤ j in π
  have hsep_imp : ∀ (π : Equiv.Perm S) (m : Fin P.gridSize) (i : ℕ),
      frtCenter P e π m i u ≠ frtCenter P e π m i v →
      ∃ j : Fin N,
        (a j ≤ frtRadius P m i ∧ frtRadius P m i < b j) ∧
        ∀ j' : Fin N, j' ≤ j →
          (e.symm (π.symm (w j))).val ≤ (e.symm (π.symm (w j'))).val := by
    intro π m i hne
    let cu := frtCenter P e π m i u
    let cv := frtCenter P e π m i v
    have hrank_ne : (e.symm (π.symm cu)).val ≠ (e.symm (π.symm cv)).val :=
      fun heq ↦ hne (π.symm.injective (e.symm.injective (Fin.ext heq)))
    rcases lt_or_gt_of_ne hrank_ne with hlt | hgt
    · -- cu has strictly smaller rank than cv
      let j := w.symm cu
      have hwj : w j = cu := w.apply_symm_apply cu
      refine ⟨j, ⟨?_, ?_⟩, ?_⟩
      · exact le_trans (min_le_left _ _) (hwj ▸ frtCenter_dist_le P e π m i u)
      · have hnotv : ¬dist v cu ≤ frtRadius P m i := fun hle ↦
          not_le_of_gt hlt (frtCenter_rank_le P e π m i hle)
        push Not at hnotv
        exact lt_of_lt_of_le hnotv (hwj ▸ le_max_right _ _)
      · intro j' hj'
        have ha' : a j' ≤ frtRadius P m i :=
          le_trans (hw_mono hj') (le_trans (min_le_left _ _) (hwj ▸ frtCenter_dist_le P e π m i u))
        rw [hwj]
        rcases min_le_iff.mp ha' with hu' | hv'
        · exact frtCenter_rank_le P e π m i hu'
        · exact le_of_lt (lt_of_lt_of_le hlt (frtCenter_rank_le P e π m i hv'))
    · -- cv has strictly smaller rank than cu
      let j := w.symm cv
      have hwj : w j = cv := w.apply_symm_apply cv
      refine ⟨j, ⟨?_, ?_⟩, ?_⟩
      · exact le_trans (min_le_right _ _) (hwj ▸ frtCenter_dist_le P e π m i v)
      · have hnotu : ¬dist u cv ≤ frtRadius P m i := fun hle ↦
          not_le_of_gt hgt (frtCenter_rank_le P e π m i hle)
        push Not at hnotu
        exact lt_of_lt_of_le hnotu (hwj ▸ le_max_left _ _)
      · intro j' hj'
        have ha' : a j' ≤ frtRadius P m i :=
          le_trans (hw_mono hj') (le_trans (min_le_right _ _) (hwj ▸ frtCenter_dist_le P e π m i v))
        rw [hwj]
        rcases min_le_iff.mp ha' with hu' | hv'
        · exact le_of_lt (lt_of_lt_of_le hgt (frtCenter_rank_le P e π m i hu'))
        · exact frtCenter_rank_le P e π m i hv'
  -- Pointwise indicator upper bound on (T (π, m)).hstDist u v
  let indRad : Fin N → Fin P.gridSize → ℕ → ℝ := fun j m i ↦
    if a j ≤ frtRadius P m i ∧ frtRadius P m i < b j then 2 * P.scale * τ ^ (i + 2) else 0
  let indPerm : Fin N → Equiv.Perm S → ℝ := fun j π ↦
    if ∀ j' : Fin N, j' ≤ j → (e.symm (π.symm (w j))).val ≤ (e.symm (π.symm (w j'))).val then
      1
    else 0
  have hpt : ∀ (π : Equiv.Perm S) (m : Fin P.gridSize),
      (T (π, m)).hstDist u v ≤
        ∑ j : Fin N, indPerm j π * ∑ i ∈ Finset.range P.levels, indRad j m i := by
    intro π m
    have hub := (buildHST_spec P e π m P.levels Finset.univ Finset.univ_nonempty
      (fun x _ y _ ↦ frtCenter_top P e π m x y)).2.2.2.2.2 u (Finset.mem_univ u) v
      (Finset.mem_univ v)
    calc (T (π, m)).hstDist u v
        ≤ ∑ i ∈ Finset.range P.levels,
            if frtCenter P e π m i u ≠ frtCenter P e π m i v then
              2 * P.scale * τ ^ (i + 2)
            else 0 := hub
      _ ≤ ∑ i ∈ Finset.range P.levels, ∑ j : Fin N, indPerm j π * indRad j m i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hne : frtCenter P e π m i u ≠ frtCenter P e π m i v
          · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
            obtain ⟨j₀, hrad, hperm⟩ := hsep_imp π m i hne
            have hterm : indPerm j₀ π * indRad j₀ m i = 2 * P.scale * τ ^ (i + 2) := by
              have h1 : indPerm j₀ π = 1 := by
                dsimp only [indPerm]; exact ite_eq_left_iff.mpr fun h ↦ absurd hperm h
              have h2 : indRad j₀ m i = 2 * P.scale * τ ^ (i + 2) := by
                dsimp only [indRad]; exact ite_eq_left_iff.mpr fun h ↦ absurd hrad h
              rw [h1, h2, one_mul]
            rw [← hterm]
            exact Finset.single_le_sum (f := fun j ↦ indPerm j π * indRad j m i)
              (fun j _ ↦ mul_nonneg (by dsimp only [indPerm]; split_ifs <;> positivity)
                (by dsimp only [indRad]; split_ifs <;> positivity))
              (Finset.mem_univ j₀)
          · simp only [hne, ↓reduceIte]
            exact Finset.sum_nonneg fun j _ ↦
              mul_nonneg (by dsimp only [indPerm]; split_ifs <;> positivity)
                (by dsimp only [indRad]; split_ifs <;> positivity)
      _ = ∑ j : Fin N, indPerm j π * ∑ i ∈ Finset.range P.levels, indRad j m i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
  -- Exact permutation average for each j : Fin N
  have hperm_avg : ∀ j : Fin N,
      (∑ π : Equiv.Perm S, indPerm j π) / (Fintype.card (Equiv.Perm S) : ℝ) =
        (1 : ℝ) / ((j.val : ℝ) + 1) := by
    intro j
    let A : Finset S := (Finset.univ.filter (fun j' : Fin N ↦ j' ≤ j)).image w
    have hwA : w j ∈ A :=
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
    have hA_card : A.card = j.val + 1 := by
      rw [Finset.card_image_of_injective _ w.injective]
      have hbij : (Finset.univ.filter (fun j' : Fin N ↦ j' ≤ j)).card =
          (Finset.range (j.val + 1)).card := by
        refine Finset.card_bij (fun j' _ ↦ j'.val) ?_ ?_ ?_
        · intro j' hj'
          rw [Finset.mem_range]
          have := (Finset.mem_filter.mp hj').2
          exact Nat.lt_succ_of_le this
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, lt_of_lt_of_le hk (Nat.succ_le_of_lt j.isLt)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hk⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hsum_card : ∑ π : Equiv.Perm S, indPerm j π =
        ((Finset.univ.filter (fun π : Equiv.Perm S ↦
          ∀ x ∈ A, (e.symm (π.symm (w j))).val ≤ (e.symm (π.symm x)).val)).card : ℝ) := by
      have hfilt : (Finset.univ.filter (fun π : Equiv.Perm S ↦
          ∀ j' : Fin N, j' ≤ j → (e.symm (π.symm (w j))).val ≤ (e.symm (π.symm (w j'))).val)) =
          (Finset.univ.filter (fun π : Equiv.Perm S ↦
            ∀ x ∈ A, (e.symm (π.symm (w j))).val ≤ (e.symm (π.symm x)).val)) := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_image]
        constructor
        · rintro h x ⟨j', hj', rfl⟩; exact h j' hj'
        · intro h j' hj'; exact h (w j') ⟨j', hj', rfl⟩
      rw [← hfilt]
      simp only [indPerm, Finset.sum_boole]
    have hmul := perm_min_rank_card e hwA
    rw [hA_card] at hmul
    have hmul_r : ((Finset.univ.filter (fun π : Equiv.Perm S ↦
        ∀ x ∈ A, (e.symm (π.symm (w j))).val ≤ (e.symm (π.symm x)).val)).card : ℝ) *
        ((j.val : ℝ) + 1) = (Fintype.card (Equiv.Perm S) : ℝ) := by
      exact_mod_cast hmul
    rw [hsum_card]
    have hjpos : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hperm_pos.ne' hjpos.ne', one_mul]
    exact hmul_r
  -- Radial grid average bound for each j : Fin N
  have hrad_avg : ∀ j : Fin N,
      (∑ m : Fin P.gridSize, ∑ i ∈ Finset.range P.levels, indRad j m i) / (P.gridSize : ℝ) ≤
        (2 * τ ^ 2 / (τ - 1) + 1) * dist u v := by
    intro j
    rw [Finset.sum_comm, Finset.sum_div]
    have hlevel : ∀ i ∈ Finset.range P.levels,
        (∑ m : Fin P.gridSize, indRad j m i) / (P.gridSize : ℝ) ≤
          (2 * τ ^ 2 / (τ - 1)) *
            max 0 (min (P.scale * τ ^ (i + 1)) (b j) - max (P.scale * τ ^ i) (a j)) +
          2 * P.scale * τ ^ (i + 2) / (P.gridSize : ℝ) := by
      intro i _
      let h_i : ℝ := P.scale * τ ^ i * (τ - 1) / (P.gridSize : ℝ)
      have hh_pos : 0 < h_i := by
        dsimp only [h_i]
        have : 0 < τ - 1 := by linarith
        positivity
      have hrad_eq : ∀ m : Fin P.gridSize, frtRadius P m i = P.scale * τ ^ i + h_i * (m : ℝ) := by
        intro m
        dsimp only [frtRadius, h_i]
        ring
      have htop_eq : P.scale * τ ^ i + h_i * (P.gridSize : ℝ) = P.scale * τ ^ (i + 1) := by
        dsimp only [h_i]
        rw [pow_succ]
        field_simp [hM_pos.ne']
        ring
      have hcoef : 2 * P.scale * τ ^ (i + 2) / (P.gridSize : ℝ) =
          (2 * τ ^ 2 / (τ - 1)) * h_i := by
        dsimp only [h_i]
        rw [pow_add]
        field_simp [hM_pos.ne', show (τ - 1 : ℝ) ≠ 0 by linarith]
      have hsum_eq : (∑ m : Fin P.gridSize, indRad j m i) / (P.gridSize : ℝ) =
          ((Finset.univ.filter (fun m : Fin P.gridSize ↦
            a j ≤ P.scale * τ ^ i + h_i * (m : ℝ) ∧
              P.scale * τ ^ i + h_i * (m : ℝ) < b j)).card : ℝ) *
            (2 * P.scale * τ ^ (i + 2) / (P.gridSize : ℝ)) := by
        have hs1 : ∑ m : Fin P.gridSize, indRad j m i =
            ((Finset.univ.filter (fun m : Fin P.gridSize ↦
              a j ≤ P.scale * τ ^ i + h_i * (m : ℝ) ∧
                P.scale * τ ^ i + h_i * (m : ℝ) < b j)).card : ℝ) *
              (2 * P.scale * τ ^ (i + 2)) := by
          simp only [indRad, hrad_eq, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero,
            add_zero]
        rw [hs1, mul_div_assoc]
      conv_lhs => rw [hsum_eq, hcoef]
      have hgrid := grid_count_mul_step_le (M := P.gridSize) (P.scale * τ ^ i) h_i (a j) (b j)
        hh_pos
      rw [htop_eq] at hgrid
      have hc_nn : 0 ≤ 2 * τ ^ 2 / (τ - 1) := by
        have : 0 < τ - 1 := by linarith
        positivity
      calc ((Finset.univ.filter _).card : ℝ) * ((2 * τ ^ 2 / (τ - 1)) * h_i)
          = (2 * τ ^ 2 / (τ - 1)) * (((Finset.univ.filter _).card : ℝ) * h_i) := by ring
        _ ≤ (2 * τ ^ 2 / (τ - 1)) *
              (max 0 (min (P.scale * τ ^ (i + 1)) (b j) - max (P.scale * τ ^ i) (a j)) + h_i) :=
            mul_le_mul_of_nonneg_left hgrid hc_nn
        _ = (2 * τ ^ 2 / (τ - 1)) *
              max 0 (min (P.scale * τ ^ (i + 1)) (b j) - max (P.scale * τ ^ i) (a j)) +
            2 * P.scale * τ ^ (i + 2) / (P.gridSize : ℝ) := by rw [mul_add, hcoef]
    have hmono_c : ∀ i : ℕ, P.scale * τ ^ i ≤ P.scale * τ ^ (i + 1) := fun i ↦ by
      rw [pow_succ]
      have : 0 < P.scale * τ ^ i := mul_pos hs (pow_pos (by linarith) i)
      nlinarith
    have hoverlap := sum_interval_overlap_le (fun i ↦ P.scale * τ ^ i) hmono_c (a j) (b j) P.levels
    have hmax_le : max 0 (min (P.scale * τ ^ P.levels) (b j) - max (P.scale * τ ^ 0) (a j)) ≤
        b j - a j := by
      apply max_le (sub_nonneg.mpr (hab_le j))
      linarith [min_le_right (P.scale * τ ^ P.levels) (b j), le_max_right (P.scale * τ ^ 0) (a j)]
    have hc_nn : 0 ≤ 2 * τ ^ 2 / (τ - 1) := by
      have : 0 < τ - 1 := by linarith
      positivity
    have hsum_err : (∑ i ∈ Finset.range P.levels, 2 * P.scale * τ ^ (i + 2) / (P.gridSize : ℝ)) ≤
        dist u v := by
      rw [← Finset.sum_div]
      exact le_trans P.grid_err_le (P.minDist_le u v huv)
    calc ∑ i ∈ Finset.range P.levels, (∑ m : Fin P.gridSize, indRad j m i) / (P.gridSize : ℝ)
        ≤ ∑ i ∈ Finset.range P.levels,
            ((2 * τ ^ 2 / (τ - 1)) *
                max 0 (min (P.scale * τ ^ (i + 1)) (b j) - max (P.scale * τ ^ i) (a j)) +
              2 * P.scale * τ ^ (i + 2) / (P.gridSize : ℝ)) := Finset.sum_le_sum hlevel
      _ = (2 * τ ^ 2 / (τ - 1)) *
            (∑ i ∈ Finset.range P.levels,
              max 0 (min (P.scale * τ ^ (i + 1)) (b j) - max (P.scale * τ ^ i) (a j))) +
          ∑ i ∈ Finset.range P.levels, 2 * P.scale * τ ^ (i + 2) / (P.gridSize : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (2 * τ ^ 2 / (τ - 1)) * dist u v + dist u v := by
          refine add_le_add ?_ hsum_err
          exact mul_le_mul_of_nonneg_left (le_trans hoverlap (le_trans hmax_le (hgap_le j))) hc_nn
      _ = (2 * τ ^ 2 / (τ - 1) + 1) * dist u v := by ring
  -- Combine permutation and radial averages and bound the harmonic sum
  have hsum_prod : (∑ p : Equiv.Perm S × Fin P.gridSize, (T p).hstDist u v) /
      ((Fintype.card (Equiv.Perm S) : ℝ) * (P.gridSize : ℝ)) ≤
      ∑ j : Fin N,
        ((∑ π : Equiv.Perm S, indPerm j π) / (Fintype.card (Equiv.Perm S) : ℝ)) *
          ((∑ m : Fin P.gridSize, ∑ i ∈ Finset.range P.levels, indRad j m i) /
            (P.gridSize : ℝ)) := by
    have h1 : ∑ p : Equiv.Perm S × Fin P.gridSize, (T p).hstDist u v ≤
        ∑ j : Fin N, (∑ π : Equiv.Perm S, indPerm j π) *
          (∑ m : Fin P.gridSize, ∑ i ∈ Finset.range P.levels, indRad j m i) := by
      calc ∑ p : Equiv.Perm S × Fin P.gridSize, (T p).hstDist u v
          = ∑ π : Equiv.Perm S, ∑ m : Fin P.gridSize, (T (π, m)).hstDist u v :=
            Fintype.sum_prod_type _
        _ ≤ ∑ π : Equiv.Perm S, ∑ m : Fin P.gridSize,
              ∑ j : Fin N, indPerm j π * ∑ i ∈ Finset.range P.levels, indRad j m i :=
            Finset.sum_le_sum fun π _ ↦ Finset.sum_le_sum fun m _ ↦ hpt π m
        _ = ∑ j : Fin N, (∑ π : Equiv.Perm S, indPerm j π) *
              (∑ m : Fin P.gridSize, ∑ i ∈ Finset.range P.levels, indRad j m i) := by
            trans (∑ π : Equiv.Perm S, ∑ j : Fin N,
              ∑ m : Fin P.gridSize, indPerm j π * ∑ i ∈ Finset.range P.levels, indRad j m i)
            · exact Finset.sum_congr rfl fun π _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun π _ ↦ (Finset.mul_sum ..).symm
    calc (∑ p : Equiv.Perm S × Fin P.gridSize, (T p).hstDist u v) /
          ((Fintype.card (Equiv.Perm S) : ℝ) * (P.gridSize : ℝ))
        ≤ (∑ j : Fin N, (∑ π : Equiv.Perm S, indPerm j π) *
            (∑ m : Fin P.gridSize, ∑ i ∈ Finset.range P.levels, indRad j m i)) /
          ((Fintype.card (Equiv.Perm S) : ℝ) * (P.gridSize : ℝ)) :=
          div_le_div_of_nonneg_right h1 hdenom_pos.le
      _ = ∑ j : Fin N,
            ((∑ π : Equiv.Perm S, indPerm j π) / (Fintype.card (Equiv.Perm S) : ℝ)) *
              ((∑ m : Fin P.gridSize, ∑ i ∈ Finset.range P.levels, indRad j m i) /
                (P.gridSize : ℝ)) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hharm : (∑ j : Fin N, (1 : ℝ) / ((j.val : ℝ) + 1)) ≤ 1 + Real.log (N : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1))]
    exact harmonic_sum_le_one_add_log N (by omega)
  have hfactor_nn : 0 ≤ (2 * τ ^ 2 / (τ - 1) + 1) * dist u v := by
    have : 0 < τ - 1 := by linarith
    have : 0 ≤ dist u v := dist_nonneg
    positivity
  calc (∑ p : Equiv.Perm S × Fin P.gridSize, (T p).hstDist u v) /
        ((Fintype.card (Equiv.Perm S) : ℝ) * (P.gridSize : ℝ))
      ≤ ∑ j : Fin N, ((1 : ℝ) / ((j.val : ℝ) + 1)) *
          ((2 * τ ^ 2 / (τ - 1) + 1) * dist u v) := by
        refine le_trans hsum_prod (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [hperm_avg j]
        exact mul_le_mul_of_nonneg_left (hrad_avg j) (by positivity)
    _ = (∑ j : Fin N, (1 : ℝ) / ((j.val : ℝ) + 1)) * ((2 * τ ^ 2 / (τ - 1) + 1) * dist u v) :=
        (Finset.sum_mul ..).symm
    _ ≤ (1 + Real.log (N : ℝ)) * ((2 * τ ^ 2 / (τ - 1) + 1) * dist u v) :=
        mul_le_mul_of_nonneg_right hharm hfactor_nn
    _ = (2 * τ ^ 2 / (τ - 1) + 1) * (1 + Real.log (Fintype.card S : ℝ)) * dist u v := by ring

/-- **FRT Expected Stretch Bound**: for any finite metric space `(S, d)` with `2 ≤ |S|` and any
`u v : S`, the expected $8$-HST distance under `frtPMF` satisfies
$$\mathbb{E}_{T \sim \mathrm{frtPMF}}[d_T(u, v)] \le 20 (1 + \ln |S|) \cdot d(u, v).$$ -/
theorem frtPMF_expected_stretch (hcard : 2 ≤ Fintype.card S) (u v : S) :
    (∑' T : HST S, frtPMF hcard T * ENNReal.ofReal (T.hstDist u v)) ≤
      ENNReal.ofReal (20 * (1 + Real.log (Fintype.card S : ℝ)) * dist u v) := by
  unfold frtPMF
  set P := frtParams8 (S := S) hcard
  set e := (Fintype.equivFin S).symm
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (Fin P.gridSize) := ⟨⟨0, P.gridSize_pos⟩⟩
  let Tfn : Equiv.Perm S × Fin P.gridSize → HST S :=
    fun p ↦ buildHST P e p.1 p.2 P.levels Finset.univ Finset.univ_nonempty
  rw [Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
  have hunif : ∀ p : Equiv.Perm S × Fin P.gridSize,
      Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm S × Fin P.gridSize) p =
        ENNReal.ofReal (1 / ((Fintype.card (Equiv.Perm S) : ℝ) * (P.gridSize : ℝ))) := by
    intro p
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
    have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm S) : ℝ) * (P.gridSize : ℝ) :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr P.gridSize_pos)
    rw [one_div, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_mul]
  have hnonneg : ∀ p : Equiv.Perm S × Fin P.gridSize, 0 ≤ (Tfn p).hstDist u v := fun p ↦
    HST.hstDist_nonneg (buildHST_spec P e p.1 p.2 P.levels Finset.univ Finset.univ_nonempty
      (fun x _ y _ ↦ frtCenter_top P e p.1 p.2 x y)).2.1 u v
  have hsum_eq :
      (∑ p : Equiv.Perm S × Fin P.gridSize,
        Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm S × Fin P.gridSize) p *
          ENNReal.ofReal ((Tfn p).hstDist u v)) =
      ENNReal.ofReal ((∑ p : Equiv.Perm S × Fin P.gridSize, (Tfn p).hstDist u v) /
        ((Fintype.card (Equiv.Perm S) : ℝ) * (P.gridSize : ℝ))) := by
    have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm S) : ℝ) * (P.gridSize : ℝ) :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr P.gridSize_pos)
    simp_rw [hunif, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ mul_nonneg (by positivity) (hnonneg p)),
      ← Finset.mul_sum, one_div_mul_eq_div]
  rw [hsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have havg := frt_expected_stretch_avg P e hcard u v
  have h20 : (2 * (8 : ℝ) ^ 2 / (8 - 1) + 1) ≤ 20 := by norm_num
  have hlog_nn : 0 ≤ 1 + Real.log (Fintype.card S : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card S)
    linarith [Real.log_nonneg h1]
  have hd_nn : 0 ≤ dist u v := dist_nonneg
  calc (∑ p : Equiv.Perm S × Fin P.gridSize, (Tfn p).hstDist u v) /
        ((Fintype.card (Equiv.Perm S) : ℝ) * (P.gridSize : ℝ))
      ≤ (2 * (8 : ℝ) ^ 2 / (8 - 1) + 1) * (1 + Real.log (Fintype.card S : ℝ)) * dist u v := havg
    _ ≤ 20 * (1 + Real.log (Fintype.card S : ℝ)) * dist u v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h20 hlog_nn) hd_nn

end FRTConstruction

end Papers.arxiv_2602_10337

end
