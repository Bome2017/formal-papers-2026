module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16445.Basic

import Mathlib.Topology.Connected.Basic

/-!
# Escape Times and Escape-Time Partition Sets in the Central Strip

This module formalizes Subsection 3.1 of `arXiv:2608.16445`:

* Escape target $E_0(M) = B(0, e^M) \cap H_M^+$ (`escapeTarget`) and escape time
  $\tau_M(z) = \min\{k \ge 0 : \exp^{[k]}(z) \in H_M^+\}$ (`escapeTime`), with its
  characterization via $E_0(M)$ on $\tilde{H}_M^-$.
* Escape-time level sets $E_k(M) = \{z \in \tilde{H}_M^- : \tau_M(z) = k\}$ (`escapeLevelSet`)
  and itinerary-block escape sets $E_k^{a_0, \ldots, a_{k-1}}(M)$ (`escapeBlockSet`), with their
  inductive pullback relations.
* `\label{lem:E_split_only_once}` (`escapeBlockSet_inter_negReal_at_most_once`): along the
  orbit $0 \le p \le k$ of any $E_k^{a_0,\ldots,a_{k-1}}(M)$ ($M = \exp^{[N_M]}(0)$), at most
  one iterate meets the negative real axis $\mathbb{R}_-$.
* `\label{lem:inter}` (`escapeBlockSet_inter_negReal_segment`): when
  $E_k^{a_0,\ldots,a_{k-1}}(M) \cap \mathbb{R}_- \neq \emptyset$, it is disjoint from
  $\mathbb{R}_{\ge 0}$, its intersection with $\mathbb{R}_-$ is a real interval, and every
  non-endpoint of that interval lies in $\mathrm{interior}(E_k^{a_0,\ldots,a_{k-1}}(M))$.
* Sign partition `escapeBlockSign` (direct $\mathrm{Im}(\exp^{[p]}(z)) \ge 0$ vs $< 0$
  partition repairing Definition 3; see `escapeBlockSignConnected` and `Errata.lean`).

## Source correspondence

In `final.tex` (`arXiv:2608.16445`, Subsection 3.1):

* Lines 199--225: `escapeTarget`, `escapeTime`, `escapeLevelSet` (Definition 1),
  `escapeBlockSet` (Definition 2).
* `\label{lem:E_split_only_once}`: `escapeBlockSet_inter_negReal_at_most_once`.
* `\label{lem:inter}`: `escapeBlockSet_inter_negReal_segment`.
* Definition 3 (lines 291--303): `escapeBlockSign` (repaired sign partition) and
  `escapeBlockSignConnected` (verbatim connected-component formula).
-/

@[expose] public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology

/-- The escape target $E_0(M) = B(0, e^M) \cap H_M^+$. -/
noncomputable def escapeTarget (M : ℝ) : Set ℂ :=
  Metric.ball 0 (Real.exp M) ∩ closedRightHalfPlane M

lemma escapeTarget_def (M : ℝ) :
    escapeTarget M = Metric.ball 0 (Real.exp M) ∩ closedRightHalfPlane M :=
  rfl

@[simp]
lemma mem_escapeTarget_iff (M : ℝ) (z : ℂ) :
    z ∈ escapeTarget M ↔ ‖z‖ < Real.exp M ∧ M ≤ z.re := by
  simp [escapeTarget, dist_zero_right]

lemma escapeTarget_subset_closedRightHalfPlane (M : ℝ) :
    escapeTarget M ⊆ closedRightHalfPlane M :=
  fun _ hz ↦ hz.2

/-- The escape time $\tau_M(z) = \min\{k \ge 0 : \exp^{[k]}(z) \in H_M^+\}$ (returning `0` via
`Nat.sInf` if the orbit never enters $H_M^+$). -/
noncomputable def escapeTime (M : ℝ) (z : ℂ) : ℕ :=
  sInf {k : ℕ | iterExp k z ∈ closedRightHalfPlane M}

lemma escapeTime_def (M : ℝ) (z : ℂ) :
    escapeTime M z = sInf {k : ℕ | iterExp k z ∈ closedRightHalfPlane M} :=
  rfl

lemma escapeTime_eq_zero_of_mem {M : ℝ} {z : ℂ} (hz : z ∈ closedRightHalfPlane M) :
    escapeTime M z = 0 := by
  rw [escapeTime_def]
  exact Nat.sInf_eq_zero.mpr (Or.inl (by simpa using hz))

lemma iterExp_escapeTime_mem {M : ℝ} {z : ℂ}
    (hesc : ∃ k : ℕ, iterExp k z ∈ closedRightHalfPlane M) :
    iterExp (escapeTime M z) z ∈ closedRightHalfPlane M :=
  Nat.sInf_mem (s := {k : ℕ | iterExp k z ∈ closedRightHalfPlane M}) hesc

lemma not_mem_closedRightHalfPlane_of_lt_escapeTime {M : ℝ} {z : ℂ} {j : ℕ}
    (hj : j < escapeTime M z) :
    iterExp j z ∉ closedRightHalfPlane M :=
  Nat.notMem_of_lt_sInf hj

lemma escapeTime_pos_of_mem_openLeftHalfPlane {M : ℝ} {z : ℂ}
    (hz : z ∈ openLeftHalfPlane M) (hesc : ∃ k : ℕ, iterExp k z ∈ closedRightHalfPlane M) :
    0 < escapeTime M z := by
  by_contra h0
  have h0' : escapeTime M z = 0 := Nat.eq_zero_of_not_pos h0
  have hmem := iterExp_escapeTime_mem hesc
  rw [h0', iterExp_zero, mem_closedRightHalfPlane_iff] at hmem
  rw [mem_openLeftHalfPlane_iff] at hz
  linarith

lemma iterExp_escapeTime_mem_escapeTarget {M : ℝ} {z : ℂ}
    (hz : z ∈ openLeftHalfPlane M) (hesc : ∃ k : ℕ, iterExp k z ∈ closedRightHalfPlane M) :
    iterExp (escapeTime M z) z ∈ escapeTarget M := by
  have hpos : 0 < escapeTime M z := escapeTime_pos_of_mem_openLeftHalfPlane hz hesc
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlt : m < escapeTime M z := by omega
  have hnot := not_mem_closedRightHalfPlane_of_lt_escapeTime hlt
  rw [mem_closedRightHalfPlane_iff, not_le] at hnot
  rw [mem_escapeTarget_iff]
  refine ⟨?_, iterExp_escapeTime_mem hesc⟩
  rw [hm, iterExp_succ, Complex.norm_exp]
  exact Real.exp_lt_exp.mpr hnot

lemma escapeTime_eq_sInf_escapeTarget {M : ℝ} {z : ℂ} (hz : z ∈ openLeftHalfPlane M) :
    escapeTime M z = sInf {k : ℕ | 1 ≤ k ∧ iterExp k z ∈ escapeTarget M} := by
  by_cases hesc : ∃ k : ℕ, iterExp k z ∈ closedRightHalfPlane M
  · have hpos : 0 < escapeTime M z := escapeTime_pos_of_mem_openLeftHalfPlane hz hesc
    have hmem : escapeTime M z ∈ {k : ℕ | 1 ≤ k ∧ iterExp k z ∈ escapeTarget M} :=
      ⟨hpos, iterExp_escapeTime_mem_escapeTarget hz hesc⟩
    refine le_antisymm ?_ (Nat.sInf_le hmem)
    refine le_csInf ⟨escapeTime M z, hmem⟩ fun k hk ↦ ?_
    rw [escapeTime_def]
    exact Nat.sInf_le hk.2.2
  · have hemp1 : {k : ℕ | iterExp k z ∈ closedRightHalfPlane M} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hk
      exact hesc ⟨k, hk⟩
    have hemp2 : {k : ℕ | 1 ≤ k ∧ iterExp k z ∈ escapeTarget M} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hk⟩
      exact hesc ⟨k, hk.2⟩
    rw [escapeTime_def, hemp1, hemp2]

/-- Escape-time level set $E_k(M) = \{z \in \tilde{H}_M^- : \tau_M(z) = k\}$ for $k > 0$. -/
def escapeLevelSet (M : ℝ) (k : ℕ) : Set ℂ :=
  {z ∈ openLeftHalfPlane M | escapeTime M z = k}

lemma escapeLevelSet_def (M : ℝ) (k : ℕ) :
    escapeLevelSet M k = {z ∈ openLeftHalfPlane M | escapeTime M z = k} :=
  rfl

@[simp]
lemma mem_escapeLevelSet_iff (M : ℝ) (k : ℕ) (z : ℂ) :
    z ∈ escapeLevelSet M k ↔ z ∈ openLeftHalfPlane M ∧ escapeTime M z = k :=
  Iff.rfl

lemma escapeTime_exp_of_mem_openLeftHalfPlane {M : ℝ} {z : ℂ}
    (hz : z ∈ openLeftHalfPlane M) (hesc : ∃ k : ℕ, iterExp k z ∈ closedRightHalfPlane M) :
    escapeTime M (Complex.exp z) = escapeTime M z - 1 := by
  have hpos : 0 < escapeTime M z := escapeTime_pos_of_mem_openLeftHalfPlane hz hesc
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hm' : escapeTime M z = m + 1 := hm
  have hm_mem : iterExp m (Complex.exp z) ∈ closedRightHalfPlane M := by
    rw [← iterExp_succ', ← hm']
    exact iterExp_escapeTime_mem hesc
  have hle : escapeTime M (Complex.exp z) ≤ m := Nat.sInf_le hm_mem
  have hge : m ≤ escapeTime M (Complex.exp z) := by
    refine le_csInf ⟨m, hm_mem⟩ fun j hj ↦ ?_
    have hj' : iterExp (j + 1) z ∈ closedRightHalfPlane M := by
      rwa [iterExp_succ']
    have htau : escapeTime M z ≤ j + 1 := Nat.sInf_le hj'
    omega
  omega

lemma exp_mapsTo_escapeLevelSet (M : ℝ) (k : ℕ) :
    Set.MapsTo Complex.exp (escapeLevelSet M (k + 2)) (escapeLevelSet M (k + 1)) := by
  intro z hz
  rcases hz with ⟨hz_left, htau⟩
  have hesc : ∃ n : ℕ, iterExp n z ∈ closedRightHalfPlane M := by
    by_contra hnot
    have hemp : {n : ℕ | iterExp n z ∈ closedRightHalfPlane M} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hn
      exact hnot ⟨n, hn⟩
    rw [escapeTime_def, hemp, Nat.sInf_empty] at htau
    omega
  have htau_exp : escapeTime M (Complex.exp z) = k + 1 := by
    rw [escapeTime_exp_of_mem_openLeftHalfPlane hz_left hesc, htau]
    omega
  refine ⟨?_, htau_exp⟩
  rw [mem_openLeftHalfPlane_iff, ← not_le]
  intro hre
  have h0 := escapeTime_eq_zero_of_mem (M := M) (z := Complex.exp z) hre
  omega

lemma exp_mapsTo_escapeTarget (M : ℝ) :
    Set.MapsTo Complex.exp (escapeLevelSet M 1) (escapeTarget M) := by
  intro z hz
  rcases hz with ⟨hz_left, htau⟩
  have hesc : ∃ n : ℕ, iterExp n z ∈ closedRightHalfPlane M := by
    by_contra hnot
    have hemp : {n : ℕ | iterExp n z ∈ closedRightHalfPlane M} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hn
      exact hnot ⟨n, hn⟩
    rw [escapeTime_def, hemp, Nat.sInf_empty] at htau
    omega
  have hmem := iterExp_escapeTime_mem_escapeTarget hz_left hesc
  simpa [htau] using hmem

/-- Itinerary-block escape set $E_k^{a_0, \ldots, a_{k-1}}(M)$ for $k \ge 1$ and
$a : \mathbb{N} \to \mathbb{Z}$. -/
def escapeBlockSet (M : ℝ) (k : ℕ) (a : ℕ → ℤ) : Set ℂ :=
  {z ∈ openLeftHalfPlane M |
    (∀ j < k, iterExp j z ∈ strip (a j) ∩ openLeftHalfPlane M) ∧
    iterExp k z ∈ closedRightHalfPlane M}

lemma escapeBlockSet_def (M : ℝ) (k : ℕ) (a : ℕ → ℤ) :
    escapeBlockSet M k a =
      {z ∈ openLeftHalfPlane M |
        (∀ j < k, iterExp j z ∈ strip (a j) ∩ openLeftHalfPlane M) ∧
        iterExp k z ∈ closedRightHalfPlane M} :=
  rfl

@[simp]
lemma mem_escapeBlockSet_iff (M : ℝ) (k : ℕ) (a : ℕ → ℤ) (z : ℂ) :
    z ∈ escapeBlockSet M k a ↔
      z ∈ openLeftHalfPlane M ∧
      (∀ j < k, iterExp j z ∈ strip (a j) ∩ openLeftHalfPlane M) ∧
      iterExp k z ∈ closedRightHalfPlane M :=
  Iff.rfl

lemma escapeTime_eq_of_mem_escapeBlockSet {M : ℝ} {k : ℕ} {a : ℕ → ℤ} {z : ℂ}
    (hz : z ∈ escapeBlockSet M k a) :
    escapeTime M z = k := by
  refine le_antisymm (Nat.sInf_le hz.2.2) ?_
  refine le_csInf ⟨k, hz.2.2⟩ fun j hj ↦ ?_
  by_contra hlt
  push Not at hlt
  have hnot := (hz.2.1 j hlt).2
  change j ∈ {k | iterExp k z ∈ closedRightHalfPlane M} at hj
  rw [Set.mem_ofPred_eq, mem_closedRightHalfPlane_iff] at hj
  rw [mem_openLeftHalfPlane_iff] at hnot
  linarith

lemma escapeBlockSet_subset_escapeLevelSet (M : ℝ) (k : ℕ) (a : ℕ → ℤ) :
    escapeBlockSet M k a ⊆ escapeLevelSet M k :=
  fun _ hz ↦ ⟨hz.1, escapeTime_eq_of_mem_escapeBlockSet hz⟩

lemma iterExp_mem_escapeTarget_of_mem_escapeBlockSet {M : ℝ} {k : ℕ}
    {a : ℕ → ℤ} {z : ℂ} (hz : z ∈ escapeBlockSet M k a) :
    iterExp k z ∈ escapeTarget M := by
  have htau := escapeTime_eq_of_mem_escapeBlockSet hz
  rw [← htau]
  exact iterExp_escapeTime_mem_escapeTarget hz.1 ⟨k, hz.2.2⟩

lemma exp_mapsTo_escapeBlockSet (M : ℝ) (k : ℕ) (a : ℕ → ℤ) :
    Set.MapsTo Complex.exp (escapeBlockSet M (k + 2) a)
      (escapeBlockSet M (k + 1) (fun j ↦ a (j + 1))) := by
  intro z hz
  refine ⟨(hz.2.1 1 (by omega)).2, fun j hj ↦ ?_, ?_⟩
  · rw [← iterExp_succ']
    exact hz.2.1 (j + 1) (by omega)
  · rw [← iterExp_succ']
    exact hz.2.2

lemma exp_image_escapeBlockSet_one {M : ℝ} (hM : 0 < M) (a : ℕ → ℤ) :
    Complex.exp '' escapeBlockSet M 1 a = escapeTarget M := by
  ext w
  simp only [Set.mem_image, mem_escapeBlockSet_iff, mem_escapeTarget_iff]
  constructor
  · rintro ⟨z, ⟨hz_left, _, hre1⟩, rfl⟩
    rw [iterExp_succ, iterExp_zero] at hre1
    rw [mem_openLeftHalfPlane_iff] at hz_left
    exact ⟨by rw [Complex.norm_exp]; exact Real.exp_lt_exp.mpr hz_left, hre1⟩
  · rintro ⟨hnorm, hre⟩
    have hw_ne : w ≠ 0 := by
      intro h0
      subst h0
      simp only [Complex.zero_re] at hre
      linarith
    obtain ⟨z, hz_strip, rfl⟩ := (exp_bijOn_strip (a 0)).surjOn hw_ne
    have hz_left : z ∈ openLeftHalfPlane M := by
      rw [mem_openLeftHalfPlane_iff, ← Real.exp_lt_exp, ← Complex.norm_exp]
      exact hnorm
    refine ⟨z, ⟨hz_left, fun j hj ↦ ?_, by simpa using hre⟩, rfl⟩
    obtain rfl : j = 0 := by omega
    exact ⟨hz_strip, hz_left⟩

private lemma iterRealExp_pos_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < iterRealExp n x := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterRealExp_succ]; exact Real.exp_pos _

lemma escapeTime_pos_real_lt_neg_real {M : ℝ} {N_M : ℕ} (hM : M = iterRealExp N_M 0)
    {x y : ℝ} (hx : 0 ≤ x) (hy : y < 0) :
    escapeTime M (x : ℂ) < escapeTime M (y : ℂ) := by
  have hx_mem : iterExp N_M (x : ℂ) ∈ closedRightHalfPlane M := by
    rw [iterExp_ofReal, mem_closedRightHalfPlane_iff, Complex.ofReal_re, hM]
    exact iterRealExp_mono N_M hx
  have hx_tau : escapeTime M (x : ℂ) ≤ N_M := Nat.sInf_le hx_mem
  have hy_tau : N_M < escapeTime M (y : ℂ) := by
    by_contra hle
    push Not at hle
    have hy_mem : iterExp (escapeTime M (y : ℂ)) (y : ℂ) ∈ closedRightHalfPlane M := by
      refine iterExp_escapeTime_mem ⟨N_M + 1, ?_⟩
      rw [iterExp_ofReal, mem_closedRightHalfPlane_iff, Complex.ofReal_re, hM]
      have h1 : 0 < iterRealExp 1 y := by
        rw [iterRealExp_succ, iterRealExp_zero]
        exact Real.exp_pos y
      have h2 : iterRealExp N_M 0 < iterRealExp N_M (iterRealExp 1 y) :=
        iterRealExp_strictMono N_M h1
      exact (iterRealExp_add N_M 1 y).symm ▸ h2.le
    rw [iterExp_ofReal, mem_closedRightHalfPlane_iff, Complex.ofReal_re] at hy_mem
    have hM_le : iterRealExp N_M 0 ≤ iterRealExp (escapeTime M (y : ℂ)) y := hM ▸ hy_mem
    have hy_lt : iterRealExp (escapeTime M (y : ℂ)) y < iterRealExp (escapeTime M (y : ℂ)) 0 :=
      iterRealExp_strictMono _ hy
    have h0_le : iterRealExp (escapeTime M (y : ℂ)) 0 ≤ iterRealExp N_M 0 := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact (iterRealExp_zero_strictMono hlt).le
    linarith
  omega

/-- **Lemma `\label{lem:E_split_only_once}`**: for $M = \exp^{[N_M]}(0)$, $k \ge 1$, and any
sequence $a_0, \ldots, a_{k-1}$, there exists at most one $p \in \{0, \ldots, k\}$ such that
$\exp^{[p]}(E_k^{a_0, \ldots, a_{k-1}}(M)) \cap \mathbb{R}_{< 0} \neq \emptyset$. -/
theorem escapeBlockSet_inter_negReal_at_most_once {M : ℝ} {N_M : ℕ}
    (hM : M = iterRealExp N_M 0) (k : ℕ) (a : ℕ → ℤ) :
    ∀ p₁ ≤ k, ∀ p₂ ≤ k,
      (∃ z₁ ∈ escapeBlockSet M k a, (iterExp p₁ z₁).im = 0 ∧ (iterExp p₁ z₁).re < 0) →
      (∃ z₂ ∈ escapeBlockSet M k a, (iterExp p₂ z₂).im = 0 ∧ (iterExp p₂ z₂).re < 0) →
      p₁ = p₂ := by
  intro p₁ hp₁ p₂ hp₂ ⟨z₁, hz₁, him₁, hre₁⟩ ⟨z₂, hz₂, him₂, hre₂⟩
  by_contra hne
  wlog hlt : p₁ < p₂ generalizing p₁ p₂ z₁ z₂
  · exact this p₂ hp₂ p₁ hp₁ z₂ hz₂ him₂ hre₂ z₁ hz₁ him₁ hre₁ (fun h ↦ hne h.symm) (by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  have hz₁_real : iterExp p₁ z₁ = ((iterExp p₁ z₁).re : ℂ) :=
    Complex.ext rfl him₁
  have hz₁_p₂ : iterExp p₂ z₁ = (iterRealExp (d + 1) (iterExp p₁ z₁).re : ℂ) := by
    rw [hd, add_assoc, add_comm p₁ (d + 1), iterExp_add, hz₁_real]
    exact iterExp_ofReal (d + 1) (iterExp p₁ z₁).re
  have hpos_re : 0 < iterRealExp (d + 1) (iterExp p₁ z₁).re := by
    rw [iterRealExp_add, iterRealExp_succ, iterRealExp_zero]
    exact iterRealExp_pos_of_pos (Real.exp_pos _) d
  have hz₂_real : iterExp p₂ z₂ = ((iterExp p₂ z₂).re : ℂ) :=
    Complex.ext rfl him₂
  have htau_lt : escapeTime M (iterExp p₂ z₁) < escapeTime M (iterExp p₂ z₂) := by
    rw [hz₁_p₂, hz₂_real]
    exact escapeTime_pos_real_lt_neg_real hM hpos_re.le hre₂
  have htau1 : escapeTime M (iterExp p₂ z₁) = k - p₂ := by
    have hmem : iterExp (k - p₂) (iterExp p₂ z₁) ∈ closedRightHalfPlane M := by
      rw [← iterExp_add, Nat.sub_add_cancel hp₂]
      exact hz₁.2.2
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨k - p₂, hmem⟩ fun j hj ↦ ?_)
    by_contra hj_lt
    push Not at hj_lt
    have hlt_k : j + p₂ < k := by omega
    have hnot := (hz₁.2.1 (j + p₂) hlt_k).2
    rw [iterExp_add, mem_openLeftHalfPlane_iff] at hnot
    change M ≤ (iterExp j (iterExp p₂ z₁)).re at hj
    linarith
  have htau2 : escapeTime M (iterExp p₂ z₂) = k - p₂ := by
    have hmem : iterExp (k - p₂) (iterExp p₂ z₂) ∈ closedRightHalfPlane M := by
      rw [← iterExp_add, Nat.sub_add_cancel hp₂]
      exact hz₂.2.2
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨k - p₂, hmem⟩ fun j hj ↦ ?_)
    by_contra hj_lt
    push Not at hj_lt
    have hlt_k : j + p₂ < k := by omega
    have hnot := (hz₂.2.1 (j + p₂) hlt_k).2
    rw [iterExp_add, mem_openLeftHalfPlane_iff] at hnot
    change M ≤ (iterExp j (iterExp p₂ z₂)).re at hj
    linarith
  omega

/-- **Lemma `\label{lem:inter}`**: for $M = \exp^{[N_M]}(0)$ and $k \in \mathbb{N}$, if
$A = E_k^{a_0, \ldots, a_{k-1}}(M)$ intersects $\mathbb{R}_{< 0}$, then:
1. $A \cap \mathbb{R}_{\ge 0} = \emptyset$;
2. $A \cap \mathbb{R}_{< 0}$ is a real interval (order-connected along $\mathbb{R}$);
3. every point $x \in \mathbb{R}$ that is not an endpoint of that segment lies in
   $\mathrm{interior}(A)$. -/
theorem escapeBlockSet_inter_negReal_segment {M : ℝ} {N_M : ℕ}
    (hM : M = iterRealExp N_M 0) (k : ℕ) (a : ℕ → ℤ)
    (hne : ∃ z ∈ escapeBlockSet M k a, z.im = 0 ∧ z.re < 0) :
    (∀ z ∈ escapeBlockSet M k a, z.im = 0 → z.re < 0) ∧
    (∀ x₁ x₂ x₃ : ℝ, x₁ < x₂ → x₂ < x₃ →
      (x₁ : ℂ) ∈ escapeBlockSet M k a → (x₃ : ℂ) ∈ escapeBlockSet M k a →
      (x₂ : ℂ) ∈ escapeBlockSet M k a) ∧
    (∀ x₁ x₂ x₃ : ℝ, x₁ < x₂ → x₂ < x₃ → x₃ < 0 →
      (x₁ : ℂ) ∈ escapeBlockSet M k a → (x₃ : ℂ) ∈ escapeBlockSet M k a →
      (x₂ : ℂ) ∈ interior (escapeBlockSet M k a)) := by
  obtain ⟨z₀, hz₀, hz₀_im, hz₀_re⟩ := hne
  have htau₀ : escapeTime M z₀ = k := escapeTime_eq_of_mem_escapeBlockSet hz₀
  have hdisj : ∀ z ∈ escapeBlockSet M k a, z.im = 0 → z.re < 0 := by
    intro z hz hzim
    by_contra hge
    push Not at hge
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl hzim
    have hz₀_real : z₀ = (z₀.re : ℂ) := Complex.ext rfl hz₀_im
    have hlt : escapeTime M z < escapeTime M z₀ := by
      rw [hz_real, hz₀_real]
      exact escapeTime_pos_real_lt_neg_real hM hge hz₀_re
    have htau_z : escapeTime M z = k := escapeTime_eq_of_mem_escapeBlockSet hz
    omega
  have hconv : ∀ x₁ x₂ x₃ : ℝ, x₁ < x₂ → x₂ < x₃ →
      (x₁ : ℂ) ∈ escapeBlockSet M k a → (x₃ : ℂ) ∈ escapeBlockSet M k a →
      (x₂ : ℂ) ∈ escapeBlockSet M k a := by
    intro x₁ x₂ x₃ h12 h23 hx₁ hx₃
    have hx₃_lt_M : x₃ < M := by simpa using hx₃.1
    refine ⟨by simp; linarith, fun j hj ↦ ?_, ?_⟩
    · have hj3 := hx₃.2.1 j hj
      have haj : a j = 0 := by
        have hs := hj3.1
        rw [iterExp_ofReal, mem_strip_iff, Complex.ofReal_im] at hs
        have hi1 : (2 * a j - 1 : ℤ) < 0 := by
          by_contra hge
          push Not at hge
          have hle : (0 : ℝ) ≤ ((2 * a j - 1 : ℤ) : ℝ) := by exact_mod_cast hge
          have : (0 : ℝ) ≤ (((2 * a j - 1 : ℤ) : ℝ)) * Real.pi :=
            mul_nonneg hle Real.pi_pos.le
          linarith [hs.1]
        have hi2 : (0 : ℤ) ≤ 2 * a j + 1 := by
          by_contra hlt
          push Not at hlt
          have hle : (((2 * a j + 1 : ℤ) : ℝ)) ≤ -1 := by
            exact_mod_cast (by omega : 2 * a j + 1 ≤ -1)
          have : (((2 * a j + 1 : ℤ) : ℝ)) * Real.pi ≤ (-1 : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right hle Real.pi_pos.le
          linarith [hs.2, Real.pi_pos]
        omega
      refine ⟨?_, ?_⟩
      · rw [haj, iterExp_ofReal, mem_strip_iff, Complex.ofReal_im]
        push_cast
        constructor <;> linarith [Real.pi_pos]
      · rw [iterExp_ofReal, mem_openLeftHalfPlane_iff, Complex.ofReal_re]
        have hlt_exp : iterRealExp j x₂ < iterRealExp j x₃ := iterRealExp_strictMono j h23
        have h3_lt : iterRealExp j x₃ < M := by
          simpa [iterExp_ofReal] using hj3.2
        linarith
    · rw [iterExp_ofReal, mem_closedRightHalfPlane_iff, Complex.ofReal_re]
      have h1_ge : M ≤ iterRealExp k x₁ := by
        simpa [iterExp_ofReal] using hx₁.2.2
      exact h1_ge.trans (iterRealExp_mono k h12.le)
  refine ⟨hdisj, hconv, fun x₁ x₂ x₃ h12 h23 _hx₃_neg hx₁ hx₃ ↦ ?_⟩
  let U : Set ℂ :=
    openLeftHalfPlane M ∩
    (⋂ j ∈ Finset.range k, (iterExp j) ⁻¹' (interior (strip (a j)) ∩ openLeftHalfPlane M)) ∩
    (iterExp k) ⁻¹' openRightHalfPlane M
  have hU_open : IsOpen U := by
    refine ((isOpen_Iio.preimage Complex.continuous_re).inter ?_).inter
      ((isOpen_Ioi.preimage Complex.continuous_re).preimage (differentiable_iterExp k).continuous)
    exact isOpen_biInter_finset fun j _ ↦
      (isOpen_interior.inter (isOpen_Iio.preimage Complex.continuous_re)).preimage
        (differentiable_iterExp j).continuous
  have hU_sub : U ⊆ escapeBlockSet M k a := by
    intro z hz
    simp only [U, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_preimage] at hz
    refine ⟨hz.1.1, fun j hj ↦ ?_, ?_⟩
    · exact ⟨interior_subset (hz.1.2 j hj).1, (hz.1.2 j hj).2⟩
    · exact le_of_lt (by simpa using hz.2)
  have hx₂_in_U : (x₂ : ℂ) ∈ U := by
    have hx₂_mem := hconv x₁ x₂ x₃ h12 h23 hx₁ hx₃
    simp only [U, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
    refine ⟨⟨hx₂_mem.1, fun j hj ↦ ?_⟩, ?_⟩
    · have hj2 := hx₂_mem.2.1 j hj
      have haj : a j = 0 := by
        have hs := hj2.1
        rw [iterExp_ofReal, mem_strip_iff, Complex.ofReal_im] at hs
        have hi1 : (2 * a j - 1 : ℤ) < 0 := by
          by_contra hge
          push Not at hge
          have hle : (0 : ℝ) ≤ ((2 * a j - 1 : ℤ) : ℝ) := by exact_mod_cast hge
          have : (0 : ℝ) ≤ (((2 * a j - 1 : ℤ) : ℝ)) * Real.pi :=
            mul_nonneg hle Real.pi_pos.le
          linarith [hs.1]
        have hi2 : (0 : ℤ) ≤ 2 * a j + 1 := by
          by_contra hlt
          push Not at hlt
          have hle : (((2 * a j + 1 : ℤ) : ℝ)) ≤ -1 := by
            exact_mod_cast (by omega : 2 * a j + 1 ≤ -1)
          have : (((2 * a j + 1 : ℤ) : ℝ)) * Real.pi ≤ (-1 : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right hle Real.pi_pos.le
          linarith [hs.2, Real.pi_pos]
        omega
      refine ⟨?_, hj2.2⟩
      have hopen_strip : {w : ℂ | -Real.pi < w.im ∧ w.im < Real.pi} ⊆ strip (a j) := by
        intro w hw
        rw [haj, mem_strip_iff]
        push_cast
        exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have hopen_isOpen : IsOpen {w : ℂ | -Real.pi < w.im ∧ w.im < Real.pi} :=
        (isOpen_Ioi.preimage Complex.continuous_im).inter
          (isOpen_Iio.preimage Complex.continuous_im)
      refine interior_maximal hopen_strip hopen_isOpen ?_
      rw [iterExp_ofReal, Set.mem_ofPred_eq, Complex.ofReal_im]
      constructor <;> linarith [Real.pi_pos]
    · rw [iterExp_ofReal, mem_openRightHalfPlane_iff, Complex.ofReal_re]
      have h1_ge : M ≤ iterRealExp k x₁ := by
        simpa [iterExp_ofReal] using hx₁.2.2
      exact lt_of_le_of_lt h1_ge (iterRealExp_strictMono k h12)
  exact interior_maximal hU_sub hU_open hx₂_in_U

/-- Repaired sign-partition $E_k^{a_0,\ldots,a_{k-1}}(\pm)$ (Definition 3): if some $p < k$
satisfies $\exp^{[p]}(E_k^{a_0,\ldots,a_{k-1}}(M)) \cap \mathbb{R}_{<0} \neq \emptyset$,
partition according to $\mathrm{Im}(\exp^{[p]}(z)) \ge 0$ (`upper = true`) vs $< 0$
(`upper = false`); otherwise assign the whole set to `upper = true` and `∅` to `false`. -/
noncomputable def escapeBlockSign (M : ℝ) (k : ℕ) (a : ℕ → ℤ) (upper : Bool) : Set ℂ :=
  by
    classical
    exact if h : ∃ p < k, ∃ z ∈ escapeBlockSet M k a,
        (iterExp p z).im = 0 ∧ (iterExp p z).re < 0
      then match upper with
        | true => {z ∈ escapeBlockSet M k a | 0 ≤ (iterExp h.choose z).im}
        | false => {z ∈ escapeBlockSet M k a | (iterExp h.choose z).im < 0}
      else match upper with
        | true => escapeBlockSet M k a
        | false => ∅

lemma escapeBlockSign_subset_escapeBlockSet (M : ℝ) (k : ℕ) (a : ℕ → ℤ) (upper : Bool) :
    escapeBlockSign M k a upper ⊆ escapeBlockSet M k a := by
  classical
  intro z hz
  rw [escapeBlockSign.eq_def] at hz
  split_ifs at hz
  · cases upper <;> exact hz.1
  · cases upper
    · exact False.elim hz
    · exact hz

lemma escapeBlockSign_union (M : ℝ) (k : ℕ) (a : ℕ → ℤ) :
    escapeBlockSign M k a true ∪ escapeBlockSign M k a false = escapeBlockSet M k a := by
  classical
  ext z
  rw [Set.mem_union, escapeBlockSign.eq_def, escapeBlockSign.eq_def]
  split_ifs with h
  · simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases le_or_gt 0 (iterExp h.choose z).im with him | him
      · exact Or.inl ⟨hz, him⟩
      · exact Or.inr ⟨hz, him⟩
  · simp

lemma escapeBlockSign_disjoint (M : ℝ) (k : ℕ) (a : ℕ → ℤ) :
    Disjoint (escapeBlockSign M k a true) (escapeBlockSign M k a false) := by
  classical
  rw [Set.disjoint_left]
  intro z h1 h2
  rw [escapeBlockSign.eq_def] at h1 h2
  split_ifs at h1 h2
  · simp only [Set.mem_ofPred_eq] at h1 h2
    linarith [h1.2, h2.2]
  · exact h2

/-- Verbatim connected-component definition from Definition 3 of `arXiv:2608.16445` (shown in
`Errata.lean` to fail to partition $E_5^{0,0,0,0,0}$ at $z = -1$). -/
noncomputable def escapeBlockSignConnected (M : ℝ) (k : ℕ) (a : ℕ → ℤ) (upper : Bool) : Set ℂ :=
  by
    classical
    exact if h : ∃ p < k, ∃ z ∈ escapeBlockSet M k a,
        (iterExp p z).im = 0 ∧ (iterExp p z).re < 0
      then {z ∈ escapeBlockSet M k a |
        connectedComponentIn (escapeBlockSet M k a) z ⊆
          {w | if upper then 0 ≤ (iterExp h.choose w).im else (iterExp h.choose w).im < 0}}
      else if upper then escapeBlockSet M k a else ∅

lemma escapeBlockSignConnected_def (M : ℝ) (k : ℕ) (a : ℕ → ℤ) (upper : Bool) :
    escapeBlockSignConnected M k a upper =
      by
        classical
        exact if h : ∃ p < k, ∃ z ∈ escapeBlockSet M k a,
            (iterExp p z).im = 0 ∧ (iterExp p z).re < 0
          then {z ∈ escapeBlockSet M k a |
            connectedComponentIn (escapeBlockSet M k a) z ⊆
              {w | if upper then 0 ≤ (iterExp h.choose w).im else (iterExp h.choose w).im < 0}}
          else if upper then escapeBlockSet M k a else ∅ :=
  rfl

end Papers.arxiv_2608_16445
