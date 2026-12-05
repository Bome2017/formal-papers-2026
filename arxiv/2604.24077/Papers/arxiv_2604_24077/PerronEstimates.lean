module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongzhang Chen, Jianxi Li, Yongtao Li, Lele
   Liu, Bo Ning, "An exponentially small gap of the Perron vector on independent sets",
   arXiv:2604.24077, https://arxiv.org/abs/2604.24077. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24077.Construction
public import Papers.arxiv_2604_24077.GapIdentities

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral Estimates on the Barbell-Path Graph and Exponential Gap Theorem

This module formalizes Sections 4.1 and 4.2 of Chen–Li–Li–Liu–Ning (`arXiv:2604.24077`) under
standard Lean axioms, establishing sharp Perron-vector estimates and the exponentially small
Perron-mass gap on `barbellPathGraph m t k` (`3 ≤ k`, `2 ≤ t`, `2 * k ≤ m`) and its even-path
specialization `barbellGraph m ℓ k` (`t = 2 * ℓ`, `2 ≤ ℓ`):

1. **Path ratio decay and clique sum (`lemma_2_i`, `lemma_2_ii`)**: reverse induction from the
   bridge vertex `path (t - 1)` down to `path 0` yields `x (path i) < x (prev) / (λ - 1)` and
   iterated exponential decay `x (path i) < x (ya 0) / (λ - 1) ^ (i + 1)`, together with the
   exact clique sum `x (path (t - 1)) / (λ - k + 1)` and individual clique bounds.
2. **Bipartite core estimates and tail decay (`lemma_2_iii`, `lemma_2_iv`)**: exact eigenvector
   relations for `α`, `β`, and `β*`, quadratic tail bounds on the path and clique, two-sided
   `m ^ (-1/2)` bounds on `(α, β, β*)`, and `(m - 1) ^ (-t - 1/2)` / `(m - 1) ^ (-t - 3/2)` tail
   estimates at the clique end.
3. **Weak half-mass gap bound (`proposition_weak_path`, `proposition_weak`)**: direct bound
   `1 / 2 - G.perronMass S < 6 / m`.
4. **Complement edge-sum bound and main gap theorem (`claim_shang_path`, `claim_shang`,
   `theorem_main_2_path`, `theorem_main_2`, `theorem_main_2_exists`)**: bounding
   `G.perronComplEdgeSum S ≤ 30 * k * (m - 1) ^ (-(2 * t + 2))` and combining with
   `theorem_sum_uv` to obtain `1 / 2 - G.perronMass S < 30 * k / (m - 1) ^ (2 * t + 3)` and the
   existential theorem on `Fin (2 * m + 2 * ℓ + k)`.
-/

public section

namespace Papers.arxiv_2604_24077

open SimpleGraph

private lemma barbellPath_conn {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    (barbellPathGraph m t k).Connected :=
  barbellPathGraph_connected (by omega) (by omega) (by omega)

private lemma barbellPath_bounds {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    (m : ℝ) < (barbellPathGraph m t k).adjSpectralRadius ∧
      (barbellPathGraph m t k).adjSpectralRadius < (m : ℝ) + 1 :=
  barbellPathGraph_adjSpectralRadius_bounds (by omega) (by omega) (by omega) (by omega)

/-! ### 1. Path Ratio Decay and Clique Sum -/

section PathDecayAndCliqueSum

private lemma clique_sum_erase_zero {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ∑ j' ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
        (barbellPathGraph m t k).perronVector (.clique j') =
      ((k : ℝ) - 1) * (barbellPathGraph m t k).perronVector (.clique ⟨1, by omega⟩) := by
  have h1 : (1 : ℕ) ≤ m := by omega
  have h2 : (1 : ℕ) ≤ t := by omega
  have h3 : (1 : ℕ) ≤ k := by omega
  have hcongr : ∑ j' ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
        (barbellPathGraph m t k).perronVector (.clique j') =
      ∑ _j' ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
        (barbellPathGraph m t k).perronVector (.clique ⟨1, by omega⟩) := by
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hne : j' ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj').1
    exact perronVector_clique_eq h1 h2 h3 (fun h0 ↦ hne (Fin.ext h0)) (by simp)
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]

private lemma clique_sum_erase_one {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ∑ j' ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin k),
        (barbellPathGraph m t k).perronVector (.clique j') =
      (barbellPathGraph m t k).perronVector (.clique ⟨0, by omega⟩) +
        ((k : ℝ) - 2) * (barbellPathGraph m t k).perronVector (.clique ⟨1, by omega⟩) := by
  have h1 : (1 : ℕ) ≤ m := by omega
  have h2 : (1 : ℕ) ≤ t := by omega
  have h3 : (1 : ℕ) ≤ k := by omega
  let c0 : Fin k := ⟨0, by omega⟩
  let c1 : Fin k := ⟨1, by omega⟩
  have hc0_mem : c0 ∈ Finset.univ.erase c1 :=
    Finset.mem_erase.mpr ⟨by simp [c0, c1, Fin.ext_iff], Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hc0_mem]
  have hcongr : ∑ j' ∈ (Finset.univ.erase c1).erase c0,
        (barbellPathGraph m t k).perronVector (.clique j') =
      ∑ _j' ∈ (Finset.univ.erase c1).erase c0,
        (barbellPathGraph m t k).perronVector (.clique c1) := by
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hne0 : j' ≠ c0 := (Finset.mem_erase.mp hj').1
    exact perronVector_clique_eq h1 h2 h3 (fun h0 ↦ hne0 (Fin.ext h0)) (by simp [c1])
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hc0_mem,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_two]

private lemma clique_zero_eq_gamma_mul_path_last {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t)
    (hm : 2 * k ≤ m) :
    let G := barbellPathGraph m t k
    let lam := G.adjSpectralRadius
    let γ := (lam - (k : ℝ) + 2) / ((lam + 1) * (lam - (k : ℝ) + 1))
    G.perronVector (.clique ⟨0, by omega⟩) = γ * G.perronVector (.path ⟨t - 1, by omega⟩) ∧
      0 < γ ∧ γ < 1 / (lam - 1) := by
  intro G lam γ
  have hconn := barbellPath_conn hk ht hm
  have hbds := barbellPath_bounds hk ht hm
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have h2k_le : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlam_gt_m : (m : ℝ) < lam := hbds.1
  have hlam_gt_2k : 2 * (k : ℝ) < lam := lt_of_le_of_lt h2k_le hlam_gt_m
  have hlam_gt_6 : (6 : ℝ) < lam := lt_of_le_of_lt hm_ge hlam_gt_m
  have hc1_eq : lam * G.perronVector (.clique ⟨1, by omega⟩) =
      G.perronVector (.clique ⟨0, by omega⟩) +
        ((k : ℝ) - 2) * G.perronVector (.clique ⟨1, by omega⟩) := by
    have hns := hconn.perronVector_neighbor_sum (.clique ⟨1, by omega⟩)
    rw [sum_neighborFinset_clique_ne_zero (f := G.perronVector) (by simp),
      clique_sum_erase_one hk ht hm] at hns
    exact hns.symm
  have hc0_eq : lam * G.perronVector (.clique ⟨0, by omega⟩) =
      G.perronVector (.path ⟨t - 1, by omega⟩) +
        ((k : ℝ) - 1) * G.perronVector (.clique ⟨1, by omega⟩) := by
    have hns := hconn.perronVector_neighbor_sum (.clique ⟨0, by omega⟩)
    rw [sum_neighborFinset_clique_zero (by omega : 1 ≤ t) (f := G.perronVector) rfl,
      clique_sum_erase_zero hk ht hm] at hns
    exact hns.symm
  have hden1 : 0 < lam - (k : ℝ) + 2 := by linarith
  have hden2 : 0 < lam - (k : ℝ) + 1 := by linarith
  have hden3 : 0 < (lam + 1) * (lam - (k : ℝ) + 1) := mul_pos (by linarith) hden2
  have hlam1 : 0 < lam - 1 := by linarith
  have hc1_div : G.perronVector (.clique ⟨1, by omega⟩) =
      G.perronVector (.clique ⟨0, by omega⟩) / (lam - (k : ℝ) + 2) :=
    eq_div_of_mul_eq hden1.ne' (by linarith)
  have hrel : (lam + 1) * (lam - (k : ℝ) + 1) * G.perronVector (.clique ⟨0, by omega⟩) =
      (lam - (k : ℝ) + 2) * G.perronVector (.path ⟨t - 1, by omega⟩) := by
    rw [hc1_div] at hc0_eq
    have hmul : lam * G.perronVector (.clique ⟨0, by omega⟩) * (lam - (k : ℝ) + 2) =
        (G.perronVector (.path ⟨t - 1, by omega⟩) +
          ((k : ℝ) - 1) * (G.perronVector (.clique ⟨0, by omega⟩) / (lam - (k : ℝ) + 2))) *
          (lam - (k : ℝ) + 2) := by rw [hc0_eq]
    field_simp [hden1.ne'] at hmul
    linarith
  have hc0_gamma : G.perronVector (.clique ⟨0, by omega⟩) =
      γ * G.perronVector (.path ⟨t - 1, by omega⟩) := by
    dsimp only [γ]
    rw [div_mul_eq_mul_div, eq_div_iff hden3.ne']
    linarith
  have hγ_lt : γ < 1 / (lam - 1) := by
    dsimp only [γ]
    rw [div_lt_div_iff₀ hden3 hlam1]
    nlinarith
  exact ⟨hc0_gamma, div_pos hden1 hden3, hγ_lt⟩

private lemma path_ratio_step_down {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ∀ d : ℕ, d ≤ t - 1 →
      let G := barbellPathGraph m t k
      let lam := G.adjSpectralRadius
      let n := t - 1 - d
      if hn : 0 < n then
        G.perronVector (.path ⟨n, by omega⟩) <
          G.perronVector (.path ⟨n - 1, by omega⟩) / (lam - 1)
      else
        G.perronVector (.path ⟨0, by omega⟩) <
          G.perronVector (.ya ⟨0, by omega⟩) / (lam - 1) := by
  have hconn := barbellPath_conn hk ht hm
  have hbds := barbellPath_bounds hk ht hm
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have hlam_gt_6 : (6 : ℝ) < (barbellPathGraph m t k).adjSpectralRadius :=
    lt_of_le_of_lt hm_ge hbds.1
  have hlam1_pos : 0 < (barbellPathGraph m t k).adjSpectralRadius - 1 := by linarith
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    have ht_sub : 0 < t - 1 := by omega
    simp only [ht_sub, ↓reduceDIte]
    obtain ⟨hc0_eq, _, hγ_lt⟩ := clique_zero_eq_gamma_mul_path_last hk ht hm
    let G := barbellPathGraph m t k
    let lam := G.adjSpectralRadius
    have hp_last : lam * G.perronVector (.path ⟨t - 1, by omega⟩) =
        G.perronVector (.path ⟨t - 2, by omega⟩) + G.perronVector (.clique ⟨0, by omega⟩) := by
      have hns := hconn.perronVector_neighbor_sum (.path ⟨t - 1, by omega⟩)
      rw [sum_neighborFinset_path_last ht (by omega : 1 ≤ k) G.perronVector (by simp; omega)]
        at hns
      exact hns.symm
    have hγ_lt_one :
        (lam - (k : ℝ) + 2) / ((lam + 1) * (lam - (k : ℝ) + 1)) < 1 :=
      hγ_lt.trans ((div_lt_one hlam1_pos).mpr (by linarith))
    have hxp_pos : 0 < G.perronVector (.path ⟨t - 1, by omega⟩) :=
      hconn.perronVector_pos (.path ⟨t - 1, by omega⟩)
    have hlt_prev : (lam - 1) * G.perronVector (.path ⟨t - 1, by omega⟩) <
        G.perronVector (.path ⟨t - 2, by omega⟩) := by
      have hc0_lt : G.perronVector (.clique ⟨0, by omega⟩) <
          1 * G.perronVector (.path ⟨t - 1, by omega⟩) := by
        rw [hc0_eq]
        exact mul_lt_mul_of_pos_right hγ_lt_one hxp_pos
      have hidx : (⟨t - 1 - 1, by omega⟩ : Fin t) = ⟨t - 2, by omega⟩ := Fin.ext (by simp; omega)
      linarith
    have hidx : (⟨t - 1 - 1, by omega⟩ : Fin t) = ⟨t - 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx]
    exact (lt_div_iff₀ hlam1_pos).mpr (by linarith)
  | succ d ih =>
    intro hd
    have hih := ih (by omega)
    let G := barbellPathGraph m t k
    let lam := G.adjSpectralRadius
    let n := t - 1 - (d + 1)
    have hn_lt : n + 1 < t := by omega
    have hn1_eq : t - 1 - d = n + 1 := by omega
    have ih_lt : G.perronVector (.path ⟨n + 1, hn_lt⟩) <
        G.perronVector (.path ⟨n, by omega⟩) / (lam - 1) := by
      have hpos_n1 : 0 < t - 1 - d := by omega
      dsimp only at hih
      simp only [hpos_n1, ↓reduceDIte] at hih
      have hidx1 : (⟨t - 1 - d, by omega⟩ : Fin t) = ⟨n + 1, hn_lt⟩ := Fin.ext hn1_eq
      have hidx0 : (⟨t - 1 - d - 1, by omega⟩ : Fin t) = ⟨n, by omega⟩ :=
        Fin.ext (by simp [hn1_eq])
      simpa [hidx1, hidx0] using hih
    have hxp_pos : 0 < G.perronVector (.path ⟨n, by omega⟩) :=
      hconn.perronVector_pos (.path ⟨n, by omega⟩)
    have hinv_lt : 1 / (lam - 1) < 1 := (div_lt_one hlam1_pos).mpr (by linarith)
    have hfrac_lt : G.perronVector (.path ⟨n, by omega⟩) / (lam - 1) <
        G.perronVector (.path ⟨n, by omega⟩) := by
      simpa [div_eq_mul_inv, mul_comm] using mul_lt_mul_of_pos_right hinv_lt hxp_pos
    dsimp only
    split_ifs with hn
    · have hns := hconn.perronVector_neighbor_sum (.path ⟨n, by omega⟩)
      rw [sum_neighborFinset_path_mid (f := G.perronVector) hn hn_lt] at hns
      dsimp only at hns
      rw [lt_div_iff₀ hlam1_pos]
      linarith
    · have hn0 : n = 0 := by omega
      have hidx0 : (⟨n, by omega⟩ : Fin t) = ⟨0, by omega⟩ := Fin.ext hn0
      have hidx1 : (⟨n + 1, hn_lt⟩ : Fin t) = ⟨1, ht⟩ := Fin.ext (by simp [hn0])
      rw [hidx0] at ih_lt hxp_pos hfrac_lt
      rw [hidx1] at ih_lt
      have hns := hconn.perronVector_neighbor_sum (.path ⟨0, by omega⟩)
      rw [sum_neighborFinset_path_zero (by omega : 1 ≤ m) ht (f := G.perronVector) rfl] at hns
      rw [lt_div_iff₀ hlam1_pos]
      linarith

/-- First path-decay bound: `x (path 0) < x (ya 0) / (λ - 1)`. -/
theorem lemma_2_i_zero {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    (barbellPathGraph m t k).perronVector (.path ⟨0, by omega⟩) <
      (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) /
        ((barbellPathGraph m t k).adjSpectralRadius - 1) := by
  have h := path_ratio_step_down hk ht hm (t - 1) le_rfl
  have hn0 : t - 1 - (t - 1) = 0 := Nat.sub_self (t - 1)
  simpa [hn0] using h

/-- Stepwise path-decay bound: for `0 < i.val`, `x (path i) < x (path (i - 1)) / (λ - 1)`. -/
theorem lemma_2_i_succ {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m)
    (i : Fin t) (hi : 0 < i.val) :
    (barbellPathGraph m t k).perronVector (.path i) <
      (barbellPathGraph m t k).perronVector (.path ⟨i.val - 1, by omega⟩) /
        ((barbellPathGraph m t k).adjSpectralRadius - 1) := by
  have h := path_ratio_step_down hk ht hm (t - 1 - i.val) (by omega)
  have hni : t - 1 - (t - 1 - i.val) = i.val := by omega
  simp only [hni, hi, ↓reduceDIte] at h
  have hi_eq : (⟨i.val, by omega⟩ : Fin t) = i := Fin.ext rfl
  simpa [hi_eq] using h

/-- Combined path-decay inequalities along the connecting path starting at `ya 0`. -/
theorem lemma_2_i {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    (barbellPathGraph m t k).perronVector (.path ⟨0, by omega⟩) <
      (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) /
        ((barbellPathGraph m t k).adjSpectralRadius - 1) ∧
      ∀ (i : Fin t), 0 < i.val →
        (barbellPathGraph m t k).perronVector (.path i) <
          (barbellPathGraph m t k).perronVector (.path ⟨i.val - 1, by omega⟩) /
            ((barbellPathGraph m t k).adjSpectralRadius - 1) :=
  ⟨lemma_2_i_zero hk ht hm, lemma_2_i_succ hk ht hm⟩

/-- Iterated path-decay bound: `x (path i) < x (ya 0) / (λ - 1) ^ (i.val + 1)`. -/
theorem perronVector_path_lt_div_pow {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m)
    (i : Fin t) :
    (barbellPathGraph m t k).perronVector (.path i) <
      (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) /
        ((barbellPathGraph m t k).adjSpectralRadius - 1) ^ (i.val + 1) := by
  have hbds := barbellPathGraph_adjSpectralRadius_bounds (m := m) (t := t) (k := k)
    (by omega) (by omega) (by omega) (by omega)
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have hlam1_pos : 0 < (barbellPathGraph m t k).adjSpectralRadius - 1 := by linarith [hbds.1]
  suffices h : ∀ (n : ℕ) (j : Fin t), j.val = n →
      (barbellPathGraph m t k).perronVector (.path j) <
        (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) /
          ((barbellPathGraph m t k).adjSpectralRadius - 1) ^ (n + 1) from
    h i.val i rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj0, zero_add, pow_one]
    exact lemma_2_i_zero hk ht hm
  | succ n ih =>
    intro j hj
    have hstep := lemma_2_i_succ hk ht hm j (by omega)
    have hih := ih ⟨n, by omega⟩ rfl
    have hprev : (⟨j.val - 1, by omega⟩ : Fin t) = ⟨n, by omega⟩ := Fin.ext (by simp [hj])
    rw [hprev] at hstep
    calc (barbellPathGraph m t k).perronVector (.path j)
        < (barbellPathGraph m t k).perronVector (.path ⟨n, by omega⟩) /
            ((barbellPathGraph m t k).adjSpectralRadius - 1) := hstep
      _ < ((barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) /
            ((barbellPathGraph m t k).adjSpectralRadius - 1) ^ (n + 1)) /
            ((barbellPathGraph m t k).adjSpectralRadius - 1) :=
          div_lt_div_of_pos_right hih hlam1_pos
      _ = (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) /
            ((barbellPathGraph m t k).adjSpectralRadius - 1) ^ (n + 1 + 1) := by
          rw [div_div, ← pow_succ]

/-- Exact sum of the Perron vector over the clique `K_k`:
`∑ j, x (clique j) = x (path (t - 1)) / (λ - k + 1)`. -/
theorem perronVector_clique_sum {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ∑ j : Fin k, (barbellPathGraph m t k).perronVector (.clique j) =
      (barbellPathGraph m t k).perronVector (.path ⟨t - 1, by omega⟩) /
        ((barbellPathGraph m t k).adjSpectralRadius - (k : ℝ) + 1) := by
  let G := barbellPathGraph m t k
  let lam := G.adjSpectralRadius
  have hconn := barbellPath_conn hk ht hm
  have hbds := barbellPath_bounds hk ht hm
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k_le : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < lam - (k : ℝ) + 1 := by linarith [hbds.1]
  let S : ℝ := ∑ j : Fin k, G.perronVector (.clique j)
  have hrow : ∀ j : Fin k,
      lam * G.perronVector (.clique j) =
        (if j.val = 0 then G.perronVector (.path ⟨t - 1, by omega⟩) else 0) +
          (S - G.perronVector (.clique j)) := fun j ↦ by
    have hns := hconn.perronVector_neighbor_sum (.clique j)
    have herase : ∑ j' ∈ Finset.univ.erase j, G.perronVector (.clique j') =
        S - G.perronVector (.clique j) := by
      have := Finset.add_sum_erase Finset.univ (fun j' : Fin k ↦ G.perronVector (.clique j'))
        (Finset.mem_univ j)
      linarith
    by_cases hj : j.val = 0
    · rw [sum_neighborFinset_clique_zero (by omega : 1 ≤ t) G.perronVector hj] at hns
      simp only [hj, ↓reduceIte]
      linarith
    · rw [sum_neighborFinset_clique_ne_zero G.perronVector hj] at hns
      simp only [hj, ↓reduceIte, zero_add]
      linarith
  have hsum_eq : lam * S = G.perronVector (.path ⟨t - 1, by omega⟩) + ((k : ℝ) - 1) * S := by
    have hleft : (∑ j : Fin k,
        if j.val = 0 then G.perronVector (.path ⟨t - 1, by omega⟩) else 0) =
        G.perronVector (.path ⟨t - 1, by omega⟩) := by
      have hcongr : (∑ j : Fin k,
          if j.val = 0 then G.perronVector (.path ⟨t - 1, by omega⟩) else 0) =
          ∑ j : Fin k, if j = (⟨0, by omega⟩ : Fin k) then
            G.perronVector (.path ⟨t - 1, by omega⟩) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Fin.ext_iff]
      rw [hcongr, Finset.sum_ite_eq' Finset.univ (⟨0, by omega⟩ : Fin k)]
      simp
    calc lam * S
        = ∑ j : Fin k, lam * G.perronVector (.clique j) := by rw [Finset.mul_sum]
      _ = ∑ j : Fin k, ((if j.val = 0 then G.perronVector (.path ⟨t - 1, by omega⟩) else 0) +
            (S - G.perronVector (.clique j))) := Finset.sum_congr rfl fun j _ ↦ hrow j
      _ = (∑ j : Fin k, if j.val = 0 then G.perronVector (.path ⟨t - 1, by omega⟩) else 0) +
            ∑ j : Fin k, (S - G.perronVector (.clique j)) := Finset.sum_add_distrib
      _ = G.perronVector (.path ⟨t - 1, by omega⟩) + ((k : ℝ) - 1) * S := by
            rw [hleft, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            ring
  exact eq_div_of_mul_eq hden_pos.ne' (by linarith)

/-- Individual clique vertex bound: `x (clique j) < x (path (t - 1)) / (λ - k + 1)`. -/
theorem lemma_2_ii {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) (j : Fin k) :
    (barbellPathGraph m t k).perronVector (.clique j) <
      (barbellPathGraph m t k).perronVector (.path ⟨t - 1, by omega⟩) /
        ((barbellPathGraph m t k).adjSpectralRadius - (k : ℝ) + 1) := by
  have hconn := barbellPathGraph_connected (m := m) (t := t) (k := k)
    (by omega) (by omega) (by omega)
  rw [← perronVector_clique_sum hk ht hm,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ (barbellPathGraph m t k).perronVector (.clique i))
      (Finset.mem_univ j)]
  have hne : (Finset.univ.erase j).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega)
  have hpos : 0 < ∑ i ∈ Finset.univ.erase j,
      (barbellPathGraph m t k).perronVector (.clique i) :=
    Finset.sum_pos (fun i _ ↦ hconn.perronVector_pos (.clique i)) hne
  linarith

end PathDecayAndCliqueSum

/-! ### 2. Bipartite Core Estimates and Exponential Tail Decay -/

section CoreAndTailEstimates

private lemma rpow_neg_half_sq {a : ℝ} (ha : 0 < a) :
    (a ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num
  rw [Real.rpow_neg_one, ← one_div]

private lemma sum_sa_sq_eq {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ∑ i : Fin m, (barbellPathGraph m t k).perronVector (.sa i) ^ 2 =
      (m : ℝ) * (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) ^ 2 := by
  have h1 : (1 : ℕ) ≤ m := by omega
  have h2 : (1 : ℕ) ≤ t := by omega
  have h3 : (1 : ℕ) ≤ k := by omega
  calc ∑ i : Fin m, (barbellPathGraph m t k).perronVector (.sa i) ^ 2
      = ∑ _i : Fin m, (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [perronVector_sa_eq h1 h2 h3 i ⟨0, by omega⟩]
    _ = (m : ℝ) * (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_ya_sq_eq {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ∑ j : Fin m, (barbellPathGraph m t k).perronVector (.ya j) ^ 2 =
      ((m : ℝ) - 1) * (barbellPathGraph m t k).perronVector (.ya ⟨1, by omega⟩) ^ 2 +
        (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) ^ 2 := by
  have h1 : (1 : ℕ) ≤ m := by omega
  have h2 : (1 : ℕ) ≤ t := by omega
  have h3 : (1 : ℕ) ≤ k := by omega
  rw [← Finset.add_sum_erase Finset.univ
    (fun j : Fin m ↦ (barbellPathGraph m t k).perronVector (.ya j) ^ 2)
    (Finset.mem_univ ⟨0, by omega⟩)]
  have hcongr : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
        (barbellPathGraph m t k).perronVector (.ya j) ^ 2 =
      ∑ _j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
        (barbellPathGraph m t k).perronVector (.ya ⟨1, by omega⟩) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
    rw [perronVector_ya_eq h1 h2 h3 (i₁ := j) (i₂ := ⟨1, by omega⟩)
      (fun h0 ↦ hne (Fin.ext h0)) (by simp)]
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub h1, Nat.cast_one]
  ring

private lemma sum_sa_eq {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ∑ j : Fin m, (barbellPathGraph m t k).perronVector (.sa j) =
      (m : ℝ) * (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) := by
  have h1 : (1 : ℕ) ≤ m := by omega
  have h2 : (1 : ℕ) ≤ t := by omega
  have h3 : (1 : ℕ) ≤ k := by omega
  calc ∑ j : Fin m, (barbellPathGraph m t k).perronVector (.sa j)
      = ∑ _j : Fin m, (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) :=
        Finset.sum_congr rfl fun j _ ↦ perronVector_sa_eq h1 h2 h3 j ⟨0, by omega⟩
    _ = (m : ℝ) * (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Exact eigenvector relation between `ya 1` and `sa 0`: `β = m * α / λ`. -/
theorem perronVector_ya_one_eq {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    (barbellPathGraph m t k).perronVector (.ya ⟨1, by omega⟩) =
      (m : ℝ) * (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) /
        (barbellPathGraph m t k).adjSpectralRadius := by
  have hconn := barbellPath_conn hk ht hm
  have hbds := barbellPath_bounds hk ht hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlam_pos : 0 < (barbellPathGraph m t k).adjSpectralRadius := hm_pos.trans hbds.1
  have hns := hconn.perronVector_neighbor_sum (.ya ⟨1, by omega⟩)
  rw [sum_neighborFinset_ya_ne_zero (barbellPathGraph m t k).perronVector (by simp),
    sum_sa_eq hk ht hm] at hns
  exact eq_div_of_mul_eq hlam_pos.ne' (by linarith)

/-- Exact eigenvector relation at `ya 0`: `β* = β + x (path 0) / λ`. -/
theorem perronVector_ya_zero_eq {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) =
      (barbellPathGraph m t k).perronVector (.ya ⟨1, by omega⟩) +
        (barbellPathGraph m t k).perronVector (.path ⟨0, by omega⟩) /
          (barbellPathGraph m t k).adjSpectralRadius := by
  have hconn := barbellPath_conn hk ht hm
  have hbds := barbellPath_bounds hk ht hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlam_pos : 0 < (barbellPathGraph m t k).adjSpectralRadius := hm_pos.trans hbds.1
  have hns := hconn.perronVector_neighbor_sum (.ya ⟨0, by omega⟩)
  rw [sum_neighborFinset_ya_zero (by omega : 1 ≤ t) (barbellPathGraph m t k).perronVector rfl,
    sum_sa_eq hk ht hm] at hns
  have hmulβ : (barbellPathGraph m t k).adjSpectralRadius *
      (barbellPathGraph m t k).perronVector (.ya ⟨1, by omega⟩) =
      (m : ℝ) * (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) := by
    rw [perronVector_ya_one_eq hk ht hm, mul_div_cancel₀ _ hlam_pos.ne']
  have hmul : ((barbellPathGraph m t k).perronVector (.ya ⟨1, by omega⟩) +
        (barbellPathGraph m t k).perronVector (.path ⟨0, by omega⟩) /
          (barbellPathGraph m t k).adjSpectralRadius) *
        (barbellPathGraph m t k).adjSpectralRadius =
      (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) *
        (barbellPathGraph m t k).adjSpectralRadius := by
    rw [add_mul, div_mul_cancel₀ _ hlam_pos.ne']
    linarith
  exact mul_right_cancel₀ hlam_pos.ne' hmul.symm

/-- Exact eigenvector relation linking `α` and `x (path 0)`:
`(λ ^ 2 - m ^ 2) * α = x (path 0)`. -/
theorem perronVector_path_zero_eq {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ((barbellPathGraph m t k).adjSpectralRadius ^ 2 - (m : ℝ) ^ 2) *
        (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) =
      (barbellPathGraph m t k).perronVector (.path ⟨0, by omega⟩) := by
  have h1 : (1 : ℕ) ≤ m := by omega
  have h2 : (1 : ℕ) ≤ t := by omega
  have h3 : (1 : ℕ) ≤ k := by omega
  have hconn := barbellPath_conn hk ht hm
  have hbds := barbellPath_bounds hk ht hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast h1
  have hlam_pos : 0 < (barbellPathGraph m t k).adjSpectralRadius := hm_pos.trans hbds.1
  let G := barbellPathGraph m t k
  have hns := hconn.perronVector_neighbor_sum (.sa ⟨0, by omega⟩)
  rw [sum_neighborFinset_sa G.perronVector] at hns
  have hy_sum : ∑ j : Fin m, G.perronVector (.ya j) =
      G.perronVector (.ya ⟨0, by omega⟩) +
        ((m : ℝ) - 1) * G.perronVector (.ya ⟨1, by omega⟩) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ G.perronVector (.ya j))
      (Finset.mem_univ ⟨0, by omega⟩)]
    have hcongr : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), G.perronVector (.ya j) =
        ∑ _j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), G.perronVector (.ya ⟨1, by omega⟩) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
      exact perronVector_ya_eq h1 h2 h3 (i₁ := j) (i₂ := ⟨1, by omega⟩)
        (fun h0 ↦ hne (Fin.ext h0)) (by simp)
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub h1, Nat.cast_one]
  have hβ_mul : G.adjSpectralRadius * G.perronVector (.ya ⟨1, by omega⟩) =
      (m : ℝ) * G.perronVector (.sa ⟨0, by omega⟩) := by
    have h := perronVector_ya_one_eq hk ht hm
    dsimp only [G]
    rw [h, mul_div_cancel₀ _ hlam_pos.ne']
  have hβs_mul : G.adjSpectralRadius * G.perronVector (.ya ⟨0, by omega⟩) =
      (m : ℝ) * G.perronVector (.sa ⟨0, by omega⟩) + G.perronVector (.path ⟨0, by omega⟩) := by
    have h := perronVector_ya_zero_eq hk ht hm
    dsimp only [G]
    rw [h, mul_add, mul_div_cancel₀ _ hlam_pos.ne']
    linarith [hβ_mul]
  have hmul : G.adjSpectralRadius ^ 2 * G.perronVector (.sa ⟨0, by omega⟩) =
      G.adjSpectralRadius * G.perronVector (.ya ⟨0, by omega⟩) +
        ((m : ℝ) - 1) * (G.adjSpectralRadius * G.perronVector (.ya ⟨1, by omega⟩)) := by
    calc G.adjSpectralRadius ^ 2 * G.perronVector (.sa ⟨0, by omega⟩)
        = G.adjSpectralRadius * (G.adjSpectralRadius * G.perronVector (.sa ⟨0, by omega⟩)) := by
          ring
      _ = G.adjSpectralRadius * (G.perronVector (.ya ⟨0, by omega⟩) +
            ((m : ℝ) - 1) * G.perronVector (.ya ⟨1, by omega⟩)) := by rw [← hns, hy_sum]
      _ = G.adjSpectralRadius * G.perronVector (.ya ⟨0, by omega⟩) +
            ((m : ℝ) - 1) * (G.adjSpectralRadius * G.perronVector (.ya ⟨1, by omega⟩)) := by ring
  rw [hβs_mul, hβ_mul] at hmul
  linear_combination hmul

/-- Comparison inequalities between `α`, `β`, and `β*` in the bipartite core:
`3 / 4 * α < β < α` and `β < β* < 4 * α`. -/
theorem perronVector_core_ratios {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    let G := barbellPathGraph m t k
    let α := G.perronVector (.sa ⟨0, by omega⟩)
    let β := G.perronVector (.ya ⟨1, by omega⟩)
    let βs := G.perronVector (.ya ⟨0, by omega⟩)
    (3 / 4 : ℝ) * α < β ∧ β < α ∧ β < βs ∧ βs < 4 * α := by
  intro G α β βs
  have hconn := barbellPath_conn hk ht hm
  have hbds := barbellPath_bounds hk ht hm
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have hlam_gt_m : (m : ℝ) < G.adjSpectralRadius := hbds.1
  have hlam_lt_m1 : G.adjSpectralRadius < (m : ℝ) + 1 := hbds.2
  have hlam_pos : 0 < G.adjSpectralRadius := lt_of_le_of_lt (by linarith) hlam_gt_m
  have hα_pos : 0 < α := hconn.perronVector_pos (.sa ⟨0, by omega⟩)
  have hxp_pos : 0 < G.perronVector (.path ⟨0, by omega⟩) :=
    hconn.perronVector_pos (.path ⟨0, by omega⟩)
  have hβ_eq := perronVector_ya_one_eq hk ht hm
  have hβs_eq := perronVector_ya_zero_eq hk ht hm
  have hxp_eq := perronVector_path_zero_eq hk ht hm
  have hβ_lt : β < α := by
    dsimp only [β, α]
    rw [hβ_eq, div_lt_iff₀ hlam_pos]
    have hmul := mul_lt_mul_of_pos_right hlam_gt_m hα_pos
    linarith
  have hβ_gt : (3 / 4 : ℝ) * α < β := by
    dsimp only [β, α]
    rw [hβ_eq, lt_div_iff₀ hlam_pos]
    nlinarith
  have hβ_lt_βs : β < βs := by
    dsimp only [β, βs]
    rw [hβs_eq]
    linarith [div_pos hxp_pos hlam_pos]
  have hβs_lt : βs < 4 * α := by
    dsimp only [βs, α]
    have hlam_sq : G.adjSpectralRadius ^ 2 - (m : ℝ) ^ 2 < 2 * (m : ℝ) + 1 := by nlinarith
    have hxp_lt : G.perronVector (.path ⟨0, by omega⟩) < (2 * (m : ℝ) + 1) * α := by
      rw [← hxp_eq]
      exact mul_lt_mul_of_pos_right hlam_sq hα_pos
    rw [hβs_eq, hβ_eq, ← add_div, div_lt_iff₀ hlam_pos]
    nlinarith
  exact ⟨hβ_gt, hβ_lt, hβ_lt_βs, hβs_lt⟩

/-- Quadratic sum bound on the connecting path: `∑ i, x (path i) ^ 2 < 2 / m ^ 2`. -/
theorem sum_sq_path_lt {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ∑ i : Fin t, (barbellPathGraph m t k).perronVector (.path i) ^ 2 < 2 / (m : ℝ) ^ 2 := by
  let G := barbellPathGraph m t k
  have hconn := barbellPath_conn hk ht hm
  have hbds := barbellPath_bounds hk ht hm
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hm1_lt : (m : ℝ) - 1 < G.adjSpectralRadius - 1 := by linarith [hbds.1]
  have hya0_le : G.perronVector (.ya ⟨0, by omega⟩) ≤ 1 :=
    hconn.perronVector_le_one (.ya ⟨0, by omega⟩)
  let r : ℝ := 1 / ((m : ℝ) - 1) ^ 2
  have hr_pos : 0 < r := by positivity
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (sq_pos_of_pos hm1_pos)]
    nlinarith
  have hterm_lt : ∀ i : Fin t, G.perronVector (.path i) ^ 2 < r ^ (i.val + 1) := fun i ↦ by
    have hp_pos : 0 < G.perronVector (.path i) := hconn.perronVector_pos (.path i)
    have hpow := perronVector_path_lt_div_pow hk ht hm i
    have hpow_mono : ((m : ℝ) - 1) ^ (i.val + 1) ≤ (G.adjSpectralRadius - 1) ^ (i.val + 1) :=
      pow_le_pow_left₀ hm1_pos.le hm1_lt.le _
    have hp_lt : G.perronVector (.path i) < 1 / ((m : ℝ) - 1) ^ (i.val + 1) :=
      calc G.perronVector (.path i)
          < G.perronVector (.ya ⟨0, by omega⟩) / (G.adjSpectralRadius - 1) ^ (i.val + 1) := hpow
        _ ≤ 1 / (G.adjSpectralRadius - 1) ^ (i.val + 1) :=
            div_le_div_of_nonneg_right hya0_le (pow_nonneg (by linarith) _)
        _ ≤ 1 / ((m : ℝ) - 1) ^ (i.val + 1) :=
            one_div_le_one_div_of_le (pow_pos hm1_pos _) hpow_mono
    have hsq_eq : (1 / ((m : ℝ) - 1) ^ (i.val + 1)) ^ 2 = r ^ (i.val + 1) := by
      dsimp only [r]
      rw [div_pow, one_pow, div_pow, one_pow, ← pow_mul, mul_comm (i.val + 1) 2, pow_mul]
    rw [← hsq_eq]
    exact pow_lt_pow_left₀ hp_lt hp_pos.le (by norm_num)
  have hsum_lt : ∑ i : Fin t, G.perronVector (.path i) ^ 2 < ∑ i : Fin t, r ^ (i.val + 1) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ hterm_lt i
  have hgeom : ∑ i : Fin t, r ^ (i.val + 1) = r * ((1 - r ^ t) / (1 - r)) := by
    calc ∑ i : Fin t, r ^ (i.val + 1)
        = ∑ n ∈ Finset.range t, r ^ (n + 1) := Fin.sum_univ_eq_sum_range (fun n ↦ r ^ (n + 1)) t
      _ = r * ∑ n ∈ Finset.range t, r ^ n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [pow_succ']
      _ = r * ((1 - r ^ t) / (1 - r)) := by
          rw [geom_sum_eq hr_lt_one.ne]
          have : (r ^ t - 1) / (r - 1) = (1 - r ^ t) / (1 - r) := by
            field_simp [sub_ne_zero.mpr hr_lt_one.ne, sub_ne_zero.mpr hr_lt_one.ne.symm]
            ring
          rw [this]
  have hgeom_lt : r * ((1 - r ^ t) / (1 - r)) < 1 / (((m : ℝ) - 1) ^ 2 - 1) := by
    have hden : 0 < ((m : ℝ) - 1) ^ 2 - 1 := by nlinarith
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt_one
    have hrt : 0 < r ^ t := pow_pos hr_pos t
    have hstep1 : r * ((1 - r ^ t) / (1 - r)) < r * (1 / (1 - r)) :=
      mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right h1r).mpr (by linarith)) hr_pos
    have hstep2 : r * (1 / (1 - r)) = 1 / (((m : ℝ) - 1) ^ 2 - 1) := by
      dsimp only [r]
      field_simp [hm1_pos.ne', h1r.ne', hden.ne']
    exact hstep1.trans_eq hstep2
  have hfinal : 1 / (((m : ℝ) - 1) ^ 2 - 1) < 2 / (m : ℝ) ^ 2 := by
    rw [div_lt_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  exact hsum_lt.trans (hgeom.symm ▸ hgeom_lt.trans hfinal)

/-- Quadratic sum bound on the clique: `∑ j, x (clique j) ^ 2 < 4 * k / m ^ 2`. -/
theorem sum_sq_clique_lt {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ∑ j : Fin k, (barbellPathGraph m t k).perronVector (.clique j) ^ 2 <
      4 * (k : ℝ) / (m : ℝ) ^ 2 := by
  let G := barbellPathGraph m t k
  have hconn := barbellPath_conn hk ht hm
  have hbds := barbellPath_bounds hk ht hm
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have h2k_le : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmk_pos : 0 < (m : ℝ) - (k : ℝ) + 1 := by linarith
  have hxp_le : G.perronVector (.path ⟨t - 1, by omega⟩) ≤ 1 :=
    hconn.perronVector_le_one (.path ⟨t - 1, by omega⟩)
  have hterm_lt : ∀ j : Fin k,
      G.perronVector (.clique j) ^ 2 < (1 / ((m : ℝ) - (k : ℝ) + 1)) ^ 2 := fun j ↦ by
    have hj_pos : 0 < G.perronVector (.clique j) := hconn.perronVector_pos (.clique j)
    have hden_le : (m : ℝ) - (k : ℝ) + 1 ≤ G.adjSpectralRadius - (k : ℝ) + 1 := by
      linarith [hbds.1]
    have hj_lt : G.perronVector (.clique j) < 1 / ((m : ℝ) - (k : ℝ) + 1) :=
      calc G.perronVector (.clique j)
          < G.perronVector (.path ⟨t - 1, by omega⟩) /
              (G.adjSpectralRadius - (k : ℝ) + 1) := lemma_2_ii hk ht hm j
        _ ≤ 1 / (G.adjSpectralRadius - (k : ℝ) + 1) :=
            div_le_div_of_nonneg_right hxp_le (by linarith)
        _ ≤ 1 / ((m : ℝ) - (k : ℝ) + 1) := one_div_le_one_div_of_le hmk_pos hden_le
    exact pow_lt_pow_left₀ hj_lt hj_pos.le (by norm_num)
  have hsum_lt : ∑ j : Fin k, G.perronVector (.clique j) ^ 2 <
      (k : ℝ) / ((m : ℝ) - (k : ℝ) + 1) ^ 2 := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    calc ∑ j : Fin k, G.perronVector (.clique j) ^ 2
        < ∑ _j : Fin k, (1 / ((m : ℝ) - (k : ℝ) + 1)) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hterm_lt j
      _ = (k : ℝ) / ((m : ℝ) - (k : ℝ) + 1) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            div_pow, one_pow, mul_one_div]
  have hfinal : (k : ℝ) / ((m : ℝ) - (k : ℝ) + 1) ^ 2 < 4 * (k : ℝ) / (m : ℝ) ^ 2 := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h2mk : (m : ℝ) < 2 * ((m : ℝ) - (k : ℝ) + 1) := by linarith
    have hsq : (m : ℝ) ^ 2 < 4 * ((m : ℝ) - (k : ℝ) + 1) ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ (sq_pos_of_pos hmk_pos) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hsq hk_pos]
  exact hsum_lt.trans hfinal

/-- Combined quadratic tail bound on the path and clique: `R < 5 * k / m ^ 2`. -/
theorem sum_sq_tail_lt {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    (∑ i : Fin t, (barbellPathGraph m t k).perronVector (.path i) ^ 2) +
        (∑ j : Fin k, (barbellPathGraph m t k).perronVector (.clique j) ^ 2) <
      5 * (k : ℝ) / (m : ℝ) ^ 2 := by
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_sq : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hp := sum_sq_path_lt hk ht hm
  have hc := sum_sq_clique_lt hk ht hm
  have hcomb : 2 / (m : ℝ) ^ 2 + 4 * (k : ℝ) / (m : ℝ) ^ 2 ≤ 5 * (k : ℝ) / (m : ℝ) ^ 2 := by
    rw [← add_div, div_le_div_iff_of_pos_right hm_sq]
    linarith
  linarith

/-- Two-sided `m ^ (-1/2)` estimates for the bipartite core coordinates `α`, `β`, and `β*`. -/
theorem lemma_2_iii {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ((1 / 3 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) <
        (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) ∧
      (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) <
        (m : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    ((1 / 4 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) <
        (barbellPathGraph m t k).perronVector (.ya ⟨1, by omega⟩) ∧
      (barbellPathGraph m t k).perronVector (.ya ⟨1, by omega⟩) <
        (m : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    ((1 / 4 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) <
        (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) ∧
      (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) <
        4 * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let G := barbellPathGraph m t k
  let α := G.perronVector (.sa ⟨0, by omega⟩)
  let β := G.perronVector (.ya ⟨1, by omega⟩)
  let βs := G.perronVector (.ya ⟨0, by omega⟩)
  have hconn := barbellPathGraph_connected (m := m) (t := t) (k := k)
    (by omega) (by omega) (by omega)
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have hm_pos : (0 : ℝ) < m := by linarith
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k_le : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα_pos : 0 < α := hconn.perronVector_pos (.sa ⟨0, by omega⟩)
  have hβ_pos : 0 < β := hconn.perronVector_pos (.ya ⟨1, by omega⟩)
  have hβs_pos : 0 < βs := hconn.perronVector_pos (.ya ⟨0, by omega⟩)
  obtain ⟨hβ_gt, hβ_lt, hβ_lt_βs, hβs_lt⟩ := perronVector_core_ratios hk ht hm
  have hrpow_pos : 0 < (m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hm_pos _
  have hrpow_sq : ((m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (m : ℝ) := rpow_neg_half_sq hm_pos
  have hnorm : (m : ℝ) * α ^ 2 + ((m : ℝ) - 1) * β ^ 2 + βs ^ 2 +
      ((∑ i : Fin t, G.perronVector (.path i) ^ 2) +
        (∑ j : Fin k, G.perronVector (.clique j) ^ 2)) = 1 := by
    have hsum1 := hconn.sum_sq_perronVector_eq_one
    rw [sum_barbellVert, sum_sa_sq_eq hk ht hm, sum_ya_sq_eq hk ht hm] at hsum1
    linarith
  have hR_pos : 0 < (∑ i : Fin t, G.perronVector (.path i) ^ 2) +
      (∑ j : Fin k, G.perronVector (.clique j) ^ 2) :=
    add_pos (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hconn.perronVector_pos (.path i)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
      (Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (hconn.perronVector_pos (.clique j)))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  have hm1_nn : 0 ≤ (m : ℝ) - 1 := by linarith
  have hmα_lt : (m : ℝ) * α ^ 2 < 1 := by
    have : 0 < ((m : ℝ) - 1) * β ^ 2 + βs ^ 2 := by positivity
    linarith
  have hα_sq_lt : α ^ 2 < ((m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [hrpow_sq]
    exact (lt_div_iff₀' hm_pos).mpr hmα_lt
  have hα_lt : α < (m : ℝ) ^ (-(1 / 2 : ℝ)) := by nlinarith
  have hR_lt := sum_sq_tail_lt hk ht hm
  have hβ_sq_lt : β ^ 2 < α ^ 2 := by nlinarith
  have hβs_sq_lt : βs ^ 2 < 16 * α ^ 2 := by nlinarith
  have h1_lt : 1 < (2 * (m : ℝ) + 15) * α ^ 2 + 5 * (k : ℝ) / (m : ℝ) ^ 2 := by nlinarith
  have hα_sq_gt : 1 / (9 * (m : ℝ)) < α ^ 2 := by
    have h2m15_pos : 0 < 2 * (m : ℝ) + 15 := by linarith
    have hnum : (1 : ℝ) - 5 * (k : ℝ) / (m : ℝ) ^ 2 < (2 * (m : ℝ) + 15) * α ^ 2 := by linarith
    have hge : 1 / (9 * (m : ℝ)) ≤ (1 - 5 * (k : ℝ) / (m : ℝ) ^ 2) / (2 * (m : ℝ) + 15) := by
      rw [div_le_div_iff₀ (by linarith) h2m15_pos]
      have hpoly : 9 * (m : ℝ) * ((m : ℝ) ^ 2 - 5 * (k : ℝ)) ≥
          (m : ℝ) ^ 2 * (2 * (m : ℝ) + 15) := by
        have : 7 * (m : ℝ) ^ 2 - 15 * (m : ℝ) - 45 * (k : ℝ) ≥ 0 := by nlinarith
        nlinarith
      field_simp [hm_pos.ne']
      nlinarith
    exact lt_of_le_of_lt hge ((div_lt_iff₀' h2m15_pos).mpr hnum)
  have hα_gt : (1 / 3 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) < α := by
    have hsq : ((1 / 3 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (9 * (m : ℝ)) := by
      rw [mul_pow, hrpow_sq]
      ring
    nlinarith
  refine ⟨⟨hα_gt, hα_lt⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Tail bound at the last path vertex:
`x (path (t - 1)) < 4 * (m - 1) ^ (-t - 1 / 2)`. -/
theorem perronVector_path_last_lt {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    (barbellPathGraph m t k).perronVector (.path ⟨t - 1, by omega⟩) <
      4 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 1 / 2)) := by
  let G := barbellPathGraph m t k
  have hbds := barbellPath_bounds hk ht hm
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hpow_pos : 0 < ((m : ℝ) - 1) ^ t := pow_pos hm1_pos t
  have hpow_lt : ((m : ℝ) - 1) ^ t ≤ (G.adjSpectralRadius - 1) ^ t :=
    pow_le_pow_left₀ hm1_pos.le (by linarith [hbds.1]) t
  have hdecay := perronVector_path_lt_div_pow hk ht hm ⟨t - 1, by omega⟩
  have ht_idx : ((⟨t - 1, by omega⟩ : Fin t).val + 1) = t := by simp; omega
  rw [ht_idx] at hdecay
  have hβs_lt := (lemma_2_iii hk ht hm).2.2.2
  have hrpow_lt : (m : ℝ) ^ (-(1 / 2 : ℝ)) < ((m : ℝ) - 1) ^ (-(1 / 2 : ℝ)) := by
    have hm_rpow_pos : 0 < (m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hm_pos _
    have hm1_rpow_pos : 0 < ((m : ℝ) - 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hm1_pos _
    have hsq1 := rpow_neg_half_sq hm_pos
    have hsq2 := rpow_neg_half_sq hm1_pos
    have h1_lt : 1 / (m : ℝ) < 1 / ((m : ℝ) - 1) := one_div_lt_one_div_of_lt hm1_pos (by linarith)
    nlinarith
  have hrpow_eq : ((m : ℝ) - 1) ^ (-(1 / 2 : ℝ)) / ((m : ℝ) - 1) ^ t =
      ((m : ℝ) - 1) ^ (-(t : ℝ) - 1 / 2) := by
    rw [← Real.rpow_natCast ((m : ℝ) - 1) t, ← Real.rpow_sub hm1_pos]
    congr 1
    ring
  calc G.perronVector (.path ⟨t - 1, by omega⟩)
      < G.perronVector (.ya ⟨0, by omega⟩) / (G.adjSpectralRadius - 1) ^ t := hdecay
    _ < (4 * (m : ℝ) ^ (-(1 / 2 : ℝ))) / (G.adjSpectralRadius - 1) ^ t :=
        div_lt_div_of_pos_right hβs_lt (pow_pos (by linarith [hbds.1]) t)
    _ ≤ (4 * (m : ℝ) ^ (-(1 / 2 : ℝ))) / ((m : ℝ) - 1) ^ t :=
        div_le_div_of_nonneg_left (by positivity) hpow_pos hpow_lt
    _ < (4 * ((m : ℝ) - 1) ^ (-(1 / 2 : ℝ))) / ((m : ℝ) - 1) ^ t :=
        div_lt_div_of_pos_right (by linarith) hpow_pos
    _ = 4 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 1 / 2)) := by
        rw [mul_div_assoc, hrpow_eq]

/-- Tail bound on every clique vertex:
`x (clique j) < 8 * (m - 1) ^ (-t - 3 / 2)`. -/
theorem perronVector_clique_lt {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m)
    (j : Fin k) :
    (barbellPathGraph m t k).perronVector (.clique j) <
      8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2)) := by
  let G := barbellPathGraph m t k
  have hbds := barbellPath_bounds hk ht hm
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have h2k_le : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hhalf_pos : 0 < ((m : ℝ) - 1) / 2 := by linarith
  have hden_gt : ((m : ℝ) - 1) / 2 < G.adjSpectralRadius - (k : ℝ) + 1 := by linarith [hbds.1]
  have hrpow_eq : ((m : ℝ) - 1) ^ (-(t : ℝ) - 1 / 2) / ((m : ℝ) - 1) =
      ((m : ℝ) - 1) ^ (-(t : ℝ) - 3 / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one ((m : ℝ) - 1)]
    rw [← Real.rpow_sub hm1_pos]
    congr 1
    ring
  calc G.perronVector (.clique j)
      < G.perronVector (.path ⟨t - 1, by omega⟩) /
          (G.adjSpectralRadius - (k : ℝ) + 1) := lemma_2_ii hk ht hm j
    _ < (4 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 1 / 2))) /
          (G.adjSpectralRadius - (k : ℝ) + 1) :=
        div_lt_div_of_pos_right (perronVector_path_last_lt hk ht hm) (by linarith)
    _ ≤ (4 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 1 / 2))) / (((m : ℝ) - 1) / 2) :=
        div_le_div_of_nonneg_left (by positivity) hhalf_pos hden_gt.le
    _ = 8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2)) := by
        rw [← hrpow_eq]
        field_simp [hm1_pos.ne']
        ring

/-- Combined tail estimates at the last path vertex and all clique vertices. -/
theorem lemma_2_iv {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    (barbellPathGraph m t k).perronVector (.path ⟨t - 1, by omega⟩) <
        4 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 1 / 2)) ∧
      ∀ j : Fin k, (barbellPathGraph m t k).perronVector (.clique j) <
        8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2)) :=
  ⟨perronVector_path_last_lt hk ht hm, perronVector_clique_lt hk ht hm⟩

/-- Path-decay specialization for the even-path barbell graph `barbellGraph m ℓ k`. -/
theorem lemma_2_i_barbellGraph {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hm : 2 * k ≤ m) :
    (barbellGraph m ℓ k).perronVector (.path ⟨0, by omega⟩) <
      (barbellGraph m ℓ k).perronVector (.ya ⟨0, by omega⟩) /
        ((barbellGraph m ℓ k).adjSpectralRadius - 1) ∧
      ∀ (i : Fin (2 * ℓ)), 0 < i.val →
        (barbellGraph m ℓ k).perronVector (.path i) <
          (barbellGraph m ℓ k).perronVector (.path ⟨i.val - 1, by omega⟩) /
            ((barbellGraph m ℓ k).adjSpectralRadius - 1) :=
  lemma_2_i hk (by omega) hm

/-- Clique-bound specialization for `barbellGraph m ℓ k`. -/
theorem lemma_2_ii_barbellGraph {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hm : 2 * k ≤ m)
    (j : Fin k) :
    (barbellGraph m ℓ k).perronVector (.clique j) <
      (barbellGraph m ℓ k).perronVector (.path ⟨2 * ℓ - 1, by omega⟩) /
        ((barbellGraph m ℓ k).adjSpectralRadius - (k : ℝ) + 1) :=
  lemma_2_ii hk (by omega) hm j

/-- Bipartite-core specialization for `barbellGraph m ℓ k`. -/
theorem lemma_2_iii_barbellGraph {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hm : 2 * k ≤ m) :
    ((1 / 3 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) <
        (barbellGraph m ℓ k).perronVector (.sa ⟨0, by omega⟩) ∧
      (barbellGraph m ℓ k).perronVector (.sa ⟨0, by omega⟩) <
        (m : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    ((1 / 4 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) <
        (barbellGraph m ℓ k).perronVector (.ya ⟨1, by omega⟩) ∧
      (barbellGraph m ℓ k).perronVector (.ya ⟨1, by omega⟩) <
        (m : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    ((1 / 4 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) <
        (barbellGraph m ℓ k).perronVector (.ya ⟨0, by omega⟩) ∧
      (barbellGraph m ℓ k).perronVector (.ya ⟨0, by omega⟩) <
        4 * (m : ℝ) ^ (-(1 / 2 : ℝ))) :=
  lemma_2_iii hk (by omega) hm

/-- Last-path-vertex tail bound for `barbellGraph m ℓ k`. -/
theorem perronVector_path_last_lt_barbellGraph {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ)
    (hm : 2 * k ≤ m) :
    (barbellGraph m ℓ k).perronVector (.path ⟨2 * ℓ - 1, by omega⟩) <
      4 * ((m - 1 : ℝ) ^ (-(2 * (ℓ : ℝ)) - 1 / 2)) := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    perronVector_path_last_lt hk (by omega : 2 ≤ 2 * ℓ) hm

/-- Clique-vertex tail bound for `barbellGraph m ℓ k`. -/
theorem perronVector_clique_lt_barbellGraph {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ)
    (hm : 2 * k ≤ m) (j : Fin k) :
    (barbellGraph m ℓ k).perronVector (.clique j) <
      8 * ((m - 1 : ℝ) ^ (-(2 * (ℓ : ℝ)) - 3 / 2)) := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using perronVector_clique_lt hk (by omega : 2 ≤ 2 * ℓ) hm j

/-- Combined tail estimates for `barbellGraph m ℓ k`. -/
theorem lemma_2_iv_barbellGraph {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hm : 2 * k ≤ m) :
    (barbellGraph m ℓ k).perronVector (.path ⟨2 * ℓ - 1, by omega⟩) <
        4 * ((m - 1 : ℝ) ^ (-(2 * (ℓ : ℝ)) - 1 / 2)) ∧
      ∀ j : Fin k, (barbellGraph m ℓ k).perronVector (.clique j) <
        8 * ((m - 1 : ℝ) ^ (-(2 * (ℓ : ℝ)) - 3 / 2)) :=
  ⟨perronVector_path_last_lt_barbellGraph hk hℓ hm,
    perronVector_clique_lt_barbellGraph hk hℓ hm⟩

end CoreAndTailEstimates

/-! ### 3. Weak Half-Mass Gap Bound -/

section WeakGapBound

private lemma core_quad_diff_lt {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    ((m : ℝ) - 1) * (barbellPathGraph m t k).perronVector (.ya ⟨1, by omega⟩) ^ 2 +
        (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) ^ 2 -
        (m : ℝ) * (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩) ^ 2 <
      7 / (m : ℝ) := by
  have hconn := barbellPath_conn hk ht hm
  have hbds := barbellPath_bounds hk ht hm
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have hm_pos : (0 : ℝ) < m := by linarith
  let lam := (barbellPathGraph m t k).adjSpectralRadius
  let α := (barbellPathGraph m t k).perronVector (.sa ⟨0, by omega⟩)
  have hlam_pos : 0 < lam := hm_pos.trans hbds.1
  have hα_pos : 0 < α := hconn.perronVector_pos (.sa ⟨0, by omega⟩)
  have hα_lt : α < (m : ℝ) ^ (-(1 / 2 : ℝ)) := (lemma_2_iii hk ht hm).1.2
  have hα_sq_lt : α ^ 2 < 1 / (m : ℝ) := by
    rw [← rpow_neg_half_sq hm_pos]
    exact pow_lt_pow_left₀ hα_lt hα_pos.le (by norm_num)
  have hβ := perronVector_ya_one_eq hk ht hm
  have hβs := perronVector_ya_zero_eq hk ht hm
  have hxp := perronVector_path_zero_eq hk ht hm
  have hid : ((m : ℝ) - 1) * (barbellPathGraph m t k).perronVector (.ya ⟨1, by omega⟩) ^ 2 +
        (barbellPathGraph m t k).perronVector (.ya ⟨0, by omega⟩) ^ 2 - (m : ℝ) * α ^ 2 =
      α ^ 2 * (lam ^ 2 - (m : ℝ) ^ 2) * ((m : ℝ) + (lam ^ 2 - (m : ℝ) ^ 2)) / lam ^ 2 := by
    have hlam_ne : (barbellPathGraph m t k).adjSpectralRadius ≠ 0 := hlam_pos.ne'
    dsimp only [α, lam]
    rw [hβs, hβ, ← hxp]
    field_simp [hlam_ne]
    ring
  rw [hid]
  have h1_lt : 0 < lam ^ 2 - (m : ℝ) ^ 2 := by nlinarith [hbds.1]
  have h1_ub : lam ^ 2 - (m : ℝ) ^ 2 < 2 * (m : ℝ) + 1 := by nlinarith [hbds.1, hbds.2]
  have h2_ub : (m : ℝ) + (lam ^ 2 - (m : ℝ) ^ 2) < 3 * (m : ℝ) + 1 := by linarith
  have hnum_lt : α ^ 2 * (lam ^ 2 - (m : ℝ) ^ 2) * ((m : ℝ) + (lam ^ 2 - (m : ℝ) ^ 2)) <
      (1 / (m : ℝ)) * (2 * (m : ℝ) + 1) * (3 * (m : ℝ) + 1) := by
    have hm1 : α ^ 2 * (lam ^ 2 - (m : ℝ) ^ 2) < (1 / (m : ℝ)) * (2 * (m : ℝ) + 1) :=
      mul_lt_mul' hα_sq_lt.le h1_ub h1_lt.le (by positivity)
    exact mul_lt_mul' hm1.le h2_ub (by linarith) (by positivity)
  have hden_lt : (m : ℝ) ^ 2 < lam ^ 2 := by nlinarith [hbds.1]
  have hquot : α ^ 2 * (lam ^ 2 - (m : ℝ) ^ 2) * ((m : ℝ) + (lam ^ 2 - (m : ℝ) ^ 2)) / lam ^ 2 <
      ((1 / (m : ℝ)) * (2 * (m : ℝ) + 1) * (3 * (m : ℝ) + 1)) / (m : ℝ) ^ 2 :=
    calc α ^ 2 * (lam ^ 2 - (m : ℝ) ^ 2) * ((m : ℝ) + (lam ^ 2 - (m : ℝ) ^ 2)) / lam ^ 2
        < ((1 / (m : ℝ)) * (2 * (m : ℝ) + 1) * (3 * (m : ℝ) + 1)) / lam ^ 2 :=
          div_lt_div_of_pos_right hnum_lt (sq_pos_of_pos hlam_pos)
      _ < ((1 / (m : ℝ)) * (2 * (m : ℝ) + 1) * (3 * (m : ℝ) + 1)) / (m : ℝ) ^ 2 :=
          div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos hm_pos) hden_lt
  have h7 : ((1 / (m : ℝ)) * (2 * (m : ℝ) + 1) * (3 * (m : ℝ) + 1)) / (m : ℝ) ^ 2 <
      7 / (m : ℝ) := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
    field_simp [hm_pos.ne']
    nlinarith
  exact hquot.trans h7

/-- Weak upper bound `1 / 2 - G.perronMass S < 6 / m` on `barbellPathGraph m t k`. -/
theorem proposition_weak_path {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    1 / 2 - (barbellPathGraph m t k).perronMass (barbellIndepSet m t k) < 6 / (m : ℝ) := by
  let G := barbellPathGraph m t k
  let S := barbellIndepSet m t k
  let α := G.perronVector (.sa ⟨0, by omega⟩)
  let β := G.perronVector (.ya ⟨1, by omega⟩)
  let βs := G.perronVector (.ya ⟨0, by omega⟩)
  have hconn := barbellPathGraph_connected (m := m) (t := t) (k := k)
    (by omega) (by omega) (by omega)
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have hm_pos : (0 : ℝ) < m := by linarith
  have h2k_le : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hσ_eq : G.perronMass S = (m : ℝ) * α ^ 2 +
      ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ Even i.val), G.perronVector (.path i) ^ 2 := by
    dsimp only [S]
    rw [perronMass_barbellIndepSet, sum_sa_sq_eq hk ht hm]
  have hp_even_pos : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ Even i.val),
      G.perronVector (.path i) ^ 2 :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hconn.perronVector_pos (.path i)))
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hp_even_le : ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ Even i.val),
      G.perronVector (.path i) ^ 2 ≤ ∑ i : Fin t, G.perronVector (.path i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hp_sq_lt := sum_sq_path_lt hk ht hm
  have hσ_gt : (m : ℝ) * α ^ 2 < G.perronMass S := by linarith
  have hσ_lt : G.perronMass S < (m : ℝ) * α ^ 2 + 2 / (m : ℝ) ^ 2 := by linarith
  have hsum_all : (m : ℝ) * α ^ 2 + (((m : ℝ) - 1) * β ^ 2 + βs ^ 2) +
      ((∑ i : Fin t, G.perronVector (.path i) ^ 2) +
        (∑ j : Fin k, G.perronVector (.clique j) ^ 2)) = 1 := by
    have hsum1 := hconn.sum_sq_perronVector_eq_one
    rw [sum_barbellVert, sum_sa_sq_eq hk ht hm, sum_ya_sq_eq hk ht hm] at hsum1
    linarith
  have hdiff_lt := core_quad_diff_lt hk ht hm
  have hR_lt := sum_sq_tail_lt hk ht hm
  have h1mσ_lt : 1 - G.perronMass S < (m : ℝ) * α ^ 2 + 7 / (m : ℝ) + 5 * (k : ℝ) / (m : ℝ) ^ 2 :=
    by linarith
  have hcomb : 2 / (m : ℝ) ^ 2 + 7 / (m : ℝ) + 5 * (k : ℝ) / (m : ℝ) ^ 2 < 12 / (m : ℝ) := by
    have hm_sq : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
    rw [show 2 / (m : ℝ) ^ 2 + 7 / (m : ℝ) + 5 * (k : ℝ) / (m : ℝ) ^ 2 =
        (7 * (m : ℝ) + 5 * (k : ℝ) + 2) / (m : ℝ) ^ 2 by field_simp [hm_pos.ne']; ring]
    rw [div_lt_div_iff₀ hm_sq hm_pos]
    nlinarith
  have h1_lt : 1 < 2 * ((m : ℝ) * α ^ 2) + 12 / (m : ℝ) := by linarith
  rw [show (12 : ℝ) / (m : ℝ) = 2 * (6 / (m : ℝ)) by ring] at h1_lt
  have h2_lt : 1 / 2 - 6 / (m : ℝ) < (m : ℝ) * α ^ 2 := by linarith [h1_lt]
  dsimp only [G, S] at hσ_gt
  linarith [hσ_gt, h2_lt]

/-- Weak upper bound `1 / 2 - G.perronMass S < 6 / m` on `barbellGraph m ℓ k`. -/
theorem proposition_weak {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hm : 2 * k ≤ m) :
    1 / 2 - (barbellGraph m ℓ k).perronMass (barbellIndepSet m (2 * ℓ) k) < 6 / (m : ℝ) :=
  proposition_weak_path hk (by omega) hm

end WeakGapBound

/-! ### 4. Complement Edge-Sum Bound and Main Exponential Gap Theorem -/

section ComplementEdgeSumAndMainTheorem

private lemma twice_card_edgeFinset_top_le (k : ℕ) :
    2 * (⊤ : SimpleGraph (Fin k)).edgeFinset.card ≤ k * (k - 1) := by
  let H : SimpleGraph (Fin k) := ⊤
  have hdeg : ∀ v : Fin k, H.degree v ≤ k - 1 := fun v ↦ by
    have hsub : H.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦ by
      rw [mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.ne.symm, Finset.mem_univ _⟩
    calc H.degree v
        = (H.neighborFinset v).card := (card_neighborFinset_eq_degree H v).symm
      _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  calc 2 * H.edgeFinset.card
      = ∑ v : Fin k, H.degree v := H.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : Fin k, (k - 1) := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = k * (k - 1) := by simp [Finset.sum_const]

private lemma perronComplEdgeSum_barbellPathGraph_le {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t)
    (hm : 2 * k ≤ m) :
    let G := barbellPathGraph m t k
    let S := barbellIndepSet m t k
    G.perronComplEdgeSum S ≤
      (∑ _e ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset,
          (8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2))) ^ 2) +
        if Even t then
          G.perronVector (.path ⟨t - 1, by omega⟩) * G.perronVector (.clique ⟨0, by omega⟩)
        else 0 := by
  classical
  intro G S
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have hm1_nn : 0 ≤ (m : ℝ) - 1 := by linarith
  let x := G.perronVector
  let wCompl : Sym2 (Sᶜ : Set (BarbellVert m t k)) → ℝ :=
    Sym2.lift ⟨fun u v ↦ x u.1 * x v.1, fun _ _ ↦ mul_comm _ _⟩
  let toComplClique : Fin k → (Sᶜ : Set (BarbellVert m t k)) :=
    fun j ↦ ⟨.clique j, not_mem_barbellIndepSet_clique j⟩
  have htoCompl_inj : Function.Injective toComplClique := fun j₁ j₂ h ↦ by
    have : BarbellVert.clique (m := m) (t := t) j₁ = .clique j₂ := congrArg Subtype.val h
    cases this
    rfl
  let fClique : Sym2 (Fin k) → Sym2 (Sᶜ : Set (BarbellVert m t k)) := Sym2.map toComplClique
  let cliqueEdges : Finset (Sym2 (Sᶜ : Set (BarbellVert m t k))) :=
    ((⊤ : SimpleGraph (Fin k)).edgeFinset).map ⟨fClique, Sym2.map.injective htoCompl_inj⟩
  let bridgeFinset : Finset (Sym2 (Sᶜ : Set (BarbellVert m t k))) :=
    if hte : Even t then
      have hnp : BarbellVert.path (m := m) (k := k) ⟨t - 1, by omega⟩ ∈
          (Sᶜ : Set (BarbellVert m t k)) := by
        dsimp only [S]
        simp only [Set.mem_compl_iff, mem_barbellIndepSet_path]
        rw [Nat.even_sub (by omega : 1 ≤ t)]
        simp [hte]
      {s((⟨.path ⟨t - 1, by omega⟩, hnp⟩ : (Sᶜ : Set (BarbellVert m t k))),
        toComplClique ⟨0, by omega⟩)}
    else ∅
  have hsub : (G.induce (Sᶜ : Set (BarbellVert m t k))).edgeFinset ⊆
      cliqueEdges ∪ bridgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (barbellPathGraph m t k).Adj u.1 v.1 :=
        (G.induce (Sᶜ : Set (BarbellVert m t k))).mem_edgeFinset.mp he
      have hu : u.1 ∉ S := u.2
      have hv : v.1 ∉ S := v.2
      rcases u with ⟨u0, hu0⟩
      rcases v with ⟨v0, hv0⟩
      dsimp only at hadj hu hv
      cases u0 with
      | sa i => exact absurd (mem_barbellIndepSet_sa i) hu
      | ya i =>
        cases v0 with
        | sa _ => exact absurd (mem_barbellIndepSet_sa _) hv
        | ya _ => exact absurd hadj (barbellPathGraph_adj_ya_ya _ _)
        | path j =>
          rw [barbellPathGraph_adj_ya_path] at hadj
          have hj_even : Even j.val := by rw [hadj.2]; exact Even.zero
          exact absurd ((mem_barbellIndepSet_path j).mpr hj_even) hv
        | clique _ => exact absurd hadj (barbellPathGraph_adj_ya_clique _ _)
      | path i =>
        have hi_odd : ¬ Even i.val := fun hev ↦ hu ((mem_barbellIndepSet_path i).mpr hev)
        cases v0 with
        | sa _ => exact absurd (mem_barbellIndepSet_sa _) hv
        | ya _ =>
          rw [barbellPathGraph_adj_path_ya] at hadj
          have hi_even : Even i.val := by rw [hadj.1]; exact Even.zero
          exact absurd hi_even hi_odd
        | path j =>
          have hj_odd : ¬ Even j.val := fun hev ↦ hv ((mem_barbellIndepSet_path j).mpr hev)
          rw [barbellPathGraph_adj_path_path] at hadj
          rcases hadj with hij | hji
          · rw [← hij, Nat.even_add_one] at hj_odd
            exact absurd (not_not.mp hj_odd) hi_odd
          · rw [← hji, Nat.even_add_one] at hi_odd
            exact absurd (not_not.mp hi_odd) hj_odd
        | clique j =>
          rw [barbellPathGraph_adj_path_clique] at hadj
          have hte : Even t := by
            rw [← hadj.1, Nat.even_add_one]
            exact hi_odd
          have hnp : BarbellVert.path (m := m) (k := k) ⟨t - 1, by omega⟩ ∈
              (Sᶜ : Set (BarbellVert m t k)) := by
            dsimp only [S]
            simp only [Set.mem_compl_iff, mem_barbellIndepSet_path]
            rw [Nat.even_sub (by omega : 1 ≤ t)]
            simp [hte]
          have hsu : (⟨.path i, hu0⟩ : (Sᶜ : Set (BarbellVert m t k))) =
              ⟨.path ⟨t - 1, by omega⟩, hnp⟩ :=
            Subtype.ext (congrArg BarbellVert.path (Fin.ext (by simp; omega)))
          have hsv : (⟨.clique j, hv0⟩ : (Sᶜ : Set (BarbellVert m t k))) =
              toComplClique ⟨0, by omega⟩ :=
            Subtype.ext (congrArg BarbellVert.clique (Fin.ext hadj.2))
          rw [hsu, hsv]
          refine Finset.mem_union_right _ ?_
          simp [bridgeFinset, hte]
      | clique i =>
        cases v0 with
        | sa _ => exact absurd (mem_barbellIndepSet_sa _) hv
        | ya _ => exact absurd hadj (barbellPathGraph_adj_clique_ya _ _)
        | path j =>
          have hj_odd : ¬ Even j.val := fun hev ↦ hv ((mem_barbellIndepSet_path j).mpr hev)
          rw [barbellPathGraph_adj_clique_path] at hadj
          have hte : Even t := by
            rw [← hadj.2, Nat.even_add_one]
            exact hj_odd
          have hnp : BarbellVert.path (m := m) (k := k) ⟨t - 1, by omega⟩ ∈
              (Sᶜ : Set (BarbellVert m t k)) := by
            dsimp only [S]
            simp only [Set.mem_compl_iff, mem_barbellIndepSet_path]
            rw [Nat.even_sub (by omega : 1 ≤ t)]
            simp [hte]
          have hsu : (⟨.clique i, hu0⟩ : (Sᶜ : Set (BarbellVert m t k))) =
              toComplClique ⟨0, by omega⟩ :=
            Subtype.ext (congrArg BarbellVert.clique (Fin.ext hadj.1))
          have hsv : (⟨.path j, hv0⟩ : (Sᶜ : Set (BarbellVert m t k))) =
              ⟨.path ⟨t - 1, by omega⟩, hnp⟩ :=
            Subtype.ext (congrArg BarbellVert.path (Fin.ext (by simp; omega)))
          rw [hsu, hsv]
          refine Finset.mem_union_right _ ?_
          simp only [bridgeFinset, hte, ↓reduceDIte, Finset.mem_singleton]
          exact Sym2.eq_swap
        | clique j =>
          rw [barbellPathGraph_adj_clique_clique] at hadj
          refine Finset.mem_union_left _ (Finset.mem_map.mpr ?_)
          exact ⟨s(i, j), (⊤ : SimpleGraph (Fin k)).mem_edgeFinset.mpr (by simpa using hadj), rfl⟩
  have hw_nn : ∀ e : Sym2 (Sᶜ : Set (BarbellVert m t k)), 0 ≤ wCompl e := fun e ↦ by
    induction e using Sym2.ind with
    | _ u v => exact mul_nonneg (perronVector_nonneg G u.1) (perronVector_nonneg G v.1)
  have hsum_le : G.perronComplEdgeSum S ≤
      (∑ e ∈ cliqueEdges, wCompl e) + ∑ e ∈ bridgeFinset, wCompl e := by
    rw [G.perronComplEdgeSum_eq_sum_edgeFinset S]
    have h1 : ∑ e ∈ (G.induce (Sᶜ : Set (BarbellVert m t k))).edgeFinset, wCompl e ≤
        ∑ e ∈ cliqueEdges ∪ bridgeFinset, wCompl e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hw_nn e
    have h2 : ∑ e ∈ cliqueEdges ∪ bridgeFinset, wCompl e +
        ∑ e ∈ cliqueEdges ∩ bridgeFinset, wCompl e =
        (∑ e ∈ cliqueEdges, wCompl e) + ∑ e ∈ bridgeFinset, wCompl e :=
      Finset.sum_union_inter
    have h3 : 0 ≤ ∑ e ∈ cliqueEdges ∩ bridgeFinset, wCompl e :=
      Finset.sum_nonneg fun e _ ↦ hw_nn e
    linarith
  have hclique_le : ∑ e ∈ cliqueEdges, wCompl e ≤
      ∑ _e ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset,
        (8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2))) ^ 2 := by
    dsimp only [cliqueEdges]
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ j₁ j₂ =>
      simp only [Function.Embedding.coeFn_mk, fClique, Sym2.map_mk, wCompl, Sym2.lift_mk,
        toComplClique]
      have hj₁ := perronVector_clique_lt hk ht hm j₁
      have hj₂ := perronVector_clique_lt hk ht hm j₂
      have h2_pos : 0 ≤ x (.clique j₂) := perronVector_nonneg G (.clique j₂)
      have hb_pos : 0 ≤ 8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hm1_nn _)
      calc x (.clique j₁) * x (.clique j₂)
          ≤ (8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2))) *
              (8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2))) :=
            mul_le_mul hj₁.le hj₂.le h2_pos hb_pos
        _ = (8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2))) ^ 2 := (sq _).symm
  have hbridge_eq : ∑ e ∈ bridgeFinset, wCompl e =
      if Even t then
        G.perronVector (.path ⟨t - 1, by omega⟩) * G.perronVector (.clique ⟨0, by omega⟩)
      else 0 := by
    by_cases hte : Even t
    · simp [bridgeFinset, hte, wCompl, toComplClique, x]
    · simp [bridgeFinset, hte]
  linarith

/-- Complement edge-sum bound in division form on `barbellPathGraph m t k`:
`G.perronComplEdgeSum S ≤ 30 * k / (m - 1) ^ (2 * t + 2)`. -/
theorem claim_shang_path_div {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    (barbellPathGraph m t k).perronComplEdgeSum (barbellIndepSet m t k) ≤
      30 * (k : ℝ) / ((m - 1 : ℝ) ^ (2 * t + 2)) := by
  let G := barbellPathGraph m t k
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k_le : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hbase := perronComplEdgeSum_barbellPathGraph_le hk ht hm
  have hclique_sq : (8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2))) ^ 2 =
      64 / ((m : ℝ) - 1) ^ (2 * t + 3) := by
    have hrpow : ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2)) ^ 2 = 1 / ((m : ℝ) - 1) ^ (2 * t + 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm1_pos.le]
      have hexp : (-(t : ℝ) - 3 / 2) * (2 : ℕ) = -((2 * t + 3 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_neg hm1_pos.le, Real.rpow_natCast, inv_eq_one_div]
    rw [mul_pow, hrpow]
    ring
  have hcard : 2 * ((⊤ : SimpleGraph (Fin k)).edgeFinset.card : ℝ) ≤
      (k : ℝ) * ((k : ℝ) - 1) := by
    have hcast : (2 * ((⊤ : SimpleGraph (Fin k)).edgeFinset.card : ℝ)) ≤
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast twice_card_edgeFinset_top_le k
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
  have hclique_bound : ∑ _e ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset,
      (8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2))) ^ 2 ≤
      16 * (k : ℝ) / ((m : ℝ) - 1) ^ (2 * t + 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, hclique_sq, pow_succ]
    have hpow_pos : 0 < ((m : ℝ) - 1) ^ (2 * t + 2) := pow_pos hm1_pos _
    have hk1_lt : (k : ℝ) - 1 < ((m : ℝ) - 1) / 2 := by linarith
    have hkm : 32 * (k : ℝ) * ((k : ℝ) - 1) ≤ 16 * (k : ℝ) * ((m : ℝ) - 1) := by nlinarith
    have hnum_le : ((⊤ : SimpleGraph (Fin k)).edgeFinset.card : ℝ) * 64 ≤
        32 * (k : ℝ) * ((k : ℝ) - 1) := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hpow_pos hm1_pos) hpow_pos]
    nlinarith
  have hbridge_bound : (if Even t then
        G.perronVector (.path ⟨t - 1, by omega⟩) * G.perronVector (.clique ⟨0, by omega⟩)
      else 0) ≤ 32 / ((m : ℝ) - 1) ^ (2 * t + 2) := by
    by_cases hte : Even t
    · simp only [hte, ↓reduceIte]
      have hp := perronVector_path_last_lt hk ht hm
      have hc := perronVector_clique_lt hk ht hm ⟨0, by omega⟩
      have hconn := barbellPathGraph_connected (m := m) (t := t) (k := k)
        (by omega) (by omega) (by omega)
      have hc_pos : 0 < G.perronVector (.clique ⟨0, by omega⟩) :=
        hconn.perronVector_pos (.clique ⟨0, by omega⟩)
      have hmul : G.perronVector (.path ⟨t - 1, by omega⟩) *
            G.perronVector (.clique ⟨0, by omega⟩) <
          (4 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 1 / 2))) *
            (8 * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2))) :=
        mul_lt_mul' hp.le hc hc_pos.le (by positivity)
      have hrpow : ((m - 1 : ℝ) ^ (-(t : ℝ) - 1 / 2)) * ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2)) =
          1 / ((m : ℝ) - 1) ^ (2 * t + 2) := by
        rw [← Real.rpow_add hm1_pos]
        have hexp : (-(t : ℝ) - 1 / 2) + (-(t : ℝ) - 3 / 2) = -((2 * t + 2 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_neg hm1_pos.le, Real.rpow_natCast, inv_eq_one_div]
      calc G.perronVector (.path ⟨t - 1, by omega⟩) * G.perronVector (.clique ⟨0, by omega⟩)
          ≤ 32 * (((m - 1 : ℝ) ^ (-(t : ℝ) - 1 / 2)) *
              ((m - 1 : ℝ) ^ (-(t : ℝ) - 3 / 2))) := by linarith
        _ = 32 / ((m : ℝ) - 1) ^ (2 * t + 2) := by rw [hrpow]; ring
    · simp only [hte, ↓reduceIte]
      exact div_nonneg (by norm_num) (pow_nonneg hm1_pos.le _)
  have hfinal : 16 * (k : ℝ) / ((m : ℝ) - 1) ^ (2 * t + 2) +
      32 / ((m : ℝ) - 1) ^ (2 * t + 2) ≤ 30 * (k : ℝ) / ((m : ℝ) - 1) ^ (2 * t + 2) := by
    rw [← add_div, div_le_div_iff_of_pos_right (pow_pos hm1_pos _)]
    linarith
  exact hbase.trans ((add_le_add hclique_bound hbridge_bound).trans hfinal)

/-- Complement edge-sum bound on `barbellPathGraph m t k`:
`G.perronComplEdgeSum S ≤ 30 * k * (m - 1) ^ (-(2 * t + 2))`. -/
theorem claim_shang_path {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    (barbellPathGraph m t k).perronComplEdgeSum (barbellIndepSet m t k) ≤
      30 * (k : ℝ) * ((m - 1 : ℝ) ^ (-(2 * (t : ℤ) + 2))) := by
  have h := claim_shang_path_div hk ht hm
  have hz : ((m - 1 : ℝ) ^ (-(2 * (t : ℤ) + 2))) = (((m - 1 : ℝ) ^ (2 * t + 2))⁻¹) := by
    have hexp : -(2 * (t : ℤ) + 2) = -((2 * t + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast]
  rwa [hz, ← div_eq_mul_inv]

/-- Complement edge-sum bound in division form on `barbellGraph m ℓ k`. -/
theorem claim_shang_div {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hm : 2 * k ≤ m) :
    (barbellGraph m ℓ k).perronComplEdgeSum (barbellIndepSet m (2 * ℓ) k) ≤
      30 * (k : ℝ) / ((m - 1 : ℝ) ^ (4 * ℓ + 2)) := by
  have h := claim_shang_path_div hk (by omega : 2 ≤ 2 * ℓ) hm
  rwa [show 2 * (2 * ℓ) + 2 = 4 * ℓ + 2 by ring] at h

/-- Complement edge-sum bound on `barbellGraph m ℓ k`:
`G.perronComplEdgeSum S ≤ 30 * k * (m - 1) ^ (-(4 * ℓ + 2))`. -/
theorem claim_shang {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hm : 2 * k ≤ m) :
    (barbellGraph m ℓ k).perronComplEdgeSum (barbellIndepSet m (2 * ℓ) k) ≤
      30 * (k : ℝ) * ((m - 1 : ℝ) ^ (-(4 * (ℓ : ℤ) + 2))) := by
  have h := claim_shang_path hk (by omega : 2 ≤ 2 * ℓ) hm
  rwa [show -(2 * ((2 * ℓ : ℕ) : ℤ) + 2) = -(4 * (ℓ : ℤ) + 2) by push_cast; ring] at h

/-- Exponential half-mass gap upper bound on `barbellPathGraph m t k`:
`1 / 2 - G.perronMass S < 30 * k / (m - 1) ^ (2 * t + 3)`. -/
theorem theorem_main_2_path {m t k : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hm : 2 * k ≤ m) :
    1 / 2 - (barbellPathGraph m t k).perronMass (barbellIndepSet m t k) <
      30 * (k : ℝ) / ((m - 1 : ℝ) ^ (2 * t + 3)) := by
  have hconn := barbellPath_conn hk ht hm
  have hbds := barbellPath_bounds hk ht hm
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hm1_lt_lam : (m : ℝ) - 1 < (barbellPathGraph m t k).adjSpectralRadius := by
    linarith [hbds.1]
  have : Nontrivial (BarbellVert m t k) := barbellVert_nontrivial (by omega)
  have hid := theorem_sum_uv hconn (barbellIndepSet_isIndepSet m t k)
  have he := claim_shang_path_div hk ht hm
  have hlam_pos : 0 < (barbellPathGraph m t k).adjSpectralRadius := by linarith
  have hinv_lt : 1 / (barbellPathGraph m t k).adjSpectralRadius < 1 / ((m : ℝ) - 1) :=
    one_div_lt_one_div_of_lt hm1_pos hm1_lt_lam
  calc 1 / 2 - (barbellPathGraph m t k).perronMass (barbellIndepSet m t k)
      = (1 / (barbellPathGraph m t k).adjSpectralRadius) *
          (barbellPathGraph m t k).perronComplEdgeSum (barbellIndepSet m t k) := hid
    _ ≤ (1 / (barbellPathGraph m t k).adjSpectralRadius) *
          (30 * (k : ℝ) / ((m - 1 : ℝ) ^ (2 * t + 2))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ < (1 / ((m : ℝ) - 1)) * (30 * (k : ℝ) / ((m - 1 : ℝ) ^ (2 * t + 2))) :=
        mul_lt_mul_of_pos_right hinv_lt (div_pos (mul_pos (by norm_num) hk_pos)
          (pow_pos hm1_pos _))
    _ = 30 * (k : ℝ) / ((m - 1 : ℝ) ^ (2 * t + 3)) := by
        rw [div_mul_div_comm, one_mul, mul_comm ((m : ℝ) - 1) _, ← pow_succ]

/-- Strict exponential half-mass gap upper bound on `barbellGraph m ℓ k`:
`1 / 2 - G.perronMass S < 30 * k / (m - 1) ^ (4 * ℓ + 3)`. -/
theorem theorem_main_2_lt {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hm : 2 * k ≤ m) :
    1 / 2 - (barbellGraph m ℓ k).perronMass (barbellIndepSet m (2 * ℓ) k) <
      30 * (k : ℝ) / ((m - 1 : ℝ) ^ (4 * ℓ + 3)) := by
  have h := theorem_main_2_path hk (by omega : 2 ≤ 2 * ℓ) hm
  rwa [show 2 * (2 * ℓ) + 3 = 4 * ℓ + 3 by ring] at h

/-- Exponential half-mass gap upper bound on `barbellGraph m ℓ k`:
`1 / 2 - G.perronMass S ≤ 30 * k / (m - 1) ^ (4 * ℓ + 3)`. -/
theorem theorem_main_2 {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hm : 2 * k ≤ m) :
    1 / 2 - (barbellGraph m ℓ k).perronMass (barbellIndepSet m (2 * ℓ) k) ≤
      30 * (k : ℝ) / ((m - 1 : ℝ) ^ (4 * ℓ + 3)) :=
  (theorem_main_2_lt hk hℓ hm).le

/-- Existential formulation on `Fin (2 * m + 2 * ℓ + k)`: for `3 ≤ k`, `2 ≤ ℓ`, `2 * k ≤ m`,
there exist a connected graph `G` of order `2 * m + 2 * ℓ + k` with `G.chromaticNumber = k` and an
independent set `S` satisfying `1 / 2 - G.perronMass S ≤ 30 * k / (m - 1) ^ (4 * ℓ + 3)`. -/
theorem theorem_main_2_exists {m ℓ k : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) (hm : 2 * k ≤ m) :
    ∃ (G : SimpleGraph (Fin (2 * m + 2 * ℓ + k))) (_ : DecidableRel G.Adj)
      (S : Set (Fin (2 * m + 2 * ℓ + k))),
      G.Connected ∧ G.chromaticNumber = k ∧ G.IsIndepSet S ∧
        1 / 2 - G.perronMass S ≤ 30 * (k : ℝ) / ((m - 1 : ℝ) ^ (4 * ℓ + 3)) := by
  classical
  let G0 := barbellGraph m ℓ k
  let S0 := barbellIndepSet m (2 * ℓ) k
  have hconn0 : G0.Connected :=
    barbellPathGraph_connected (m := m) (t := 2 * ℓ) (k := k) (by omega) (by omega) (by omega)
  have hchi0 : G0.chromaticNumber = k := barbellPathGraph_chromaticNumber_eq hk
  have hind0 : G0.IsIndepSet S0 := barbellIndepSet_isIndepSet m (2 * ℓ) k
  have hgap0 : 1 / 2 - G0.perronMass S0 ≤ 30 * (k : ℝ) / ((m - 1 : ℝ) ^ (4 * ℓ + 3)) :=
    theorem_main_2 hk hℓ hm
  let e : BarbellVert m (2 * ℓ) k ≃ Fin (2 * m + 2 * ℓ + k) :=
    Fintype.equivFinOfCardEq (card_barbellVert m (2 * ℓ) k)
  let G : SimpleGraph (Fin (2 * m + 2 * ℓ + k)) :=
    { Adj := fun u v ↦ G0.Adj (e.symm u) (e.symm v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ G0.ne_of_adj h rfl⟩ }
  let d : DecidableRel G.Adj := Classical.decRel G.Adj
  let iso : G0 ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by simp [G] }
  let S : Set (Fin (2 * m + 2 * ℓ + k)) := iso '' S0
  have : Nonempty (Fin (2 * m + 2 * ℓ + k)) := ⟨⟨0, by omega⟩⟩
  have hconn : G.Connected := Connected.mk fun u v ↦ by
    obtain ⟨w⟩ := hconn0 (e.symm u) (e.symm v)
    exact ⟨by simpa [iso] using w.map iso.toHom⟩
  have hchi : G.chromaticNumber = k := by
    have h1 : G0.chromaticNumber ≤ G.chromaticNumber := chromaticNumber_mono_of_hom iso.toHom
    have h2 : G.chromaticNumber ≤ G0.chromaticNumber := chromaticNumber_mono_of_hom iso.symm.toHom
    exact (le_antisymm h2 h1).trans hchi0
  have hind : G.IsIndepSet S := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv hadj
    exact hind0 hu hv (fun h ↦ huv (congrArg iso h)) (iso.map_rel_iff.mp hadj)
  have hmass : G.perronMass S = G0.perronMass S0 :=
    Connected.Iso.perronMass_image hconn0 iso S0
  refine ⟨G, d, S, hconn, hchi, hind, ?_⟩
  rwa [hmass]

end ComplementEdgeSumAndMainTheorem

end Papers.arxiv_2604_24077
