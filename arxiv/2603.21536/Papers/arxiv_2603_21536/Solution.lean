module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Singularity for
   graph-directed conjugate equations indexed by a two-vertex digraph", arXiv:2603.21536,
   https://arxiv.org/abs/2603.21536v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21536.Framework

import Mathlib.Topology.MetricSpace.Basic

/-!
# Canonical Solution Pair and Single-Indexed Reduction (Section 2)

This module constructs the canonical continuous monotone solution pair $(\varphi_0, \varphi_1)$
of the graph-directed conjugate functional equation system `\eqref{eq:gd-dR-fe-def-alt}` from
Section 2 of Kazuki Okamura, *Singularity for graph-directed conjugate
equations indexed by a two-vertex digraph* (`arXiv:2603.21536v1`), proves uniqueness of continuous
solutions, and establishes the reduction to single-indexed conjugate equations
`\eqref{eq:ordinal-dR}`.

## Main declarations

* `clampUnit`: projection of $\mathbb{R}$ onto $[0, 1]$.
* `conjSol`, `tendsto_cylinderLeft_conjSol`, `tendsto_cylinderRight_conjSol`,
  `conjSol_wordComp_endpoint`, `conjSol_zero`, `conjSol_one`, `conjSol_monotone`,
  `conjSol_monotoneOn`, `conjSol_mapsTo`, `conjSol_continuousOn`, `conjSol_eq`, `conjSol_unique`:
  canonical continuous monotone solution pair $(\varphi_0, \varphi_1)$ of
  $g_{i,j}(\varphi_j(x)) = \varphi_i(f_{i,j}(x))$ on $[0, 1]$ and its uniqueness.
* `conjSol_eq_of_singleIndexed`: reduction to the single-indexed conjugate equation.

## Source correspondence

* `singu-gdR-arXiv-v1.tex`:
  * `\label{eq:conjugate-1st}`, `\label{eq:gd-dR-fe-def-alt}` — `conjSol`, `conjSol_eq`,
    `conjSol_unique`
  * `\label{eq:ordinal-dR}` — `conjSol_eq_of_singleIndexed`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2603_21536

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  omega

/-! ### Canonical solution pair $(\varphi_0, \varphi_1)$ of `\eqref{eq:gd-dR-fe-def-alt}` -/

section CanonicalSolution

/-- Clamping map $x \mapsto \max(0, \min(1, x))$ projecting $\mathbb{R}$ onto $[0, 1]$. -/
def clampUnit (x : ℝ) : ℝ :=
  max 0 (min 1 x)

/-- Unfolding identity for `clampUnit`. -/
theorem clampUnit_def : clampUnit = fun x : ℝ ↦ max 0 (min 1 x) :=
  rfl

/-- Evaluation formula for `clampUnit`. -/
@[simp]
theorem clampUnit_apply (x : ℝ) : clampUnit x = max 0 (min 1 x) :=
  rfl

/-- `clampUnit` maps every real number into $[0, 1]$. -/
theorem clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

/-- `clampUnit` fixes $[0, 1]$ pointwise. -/
theorem clampUnit_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clampUnit x = x := by
  simp [clampUnit_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- `clampUnit` is monotone on $\mathbb{R}$. -/
theorem monotone_clampUnit : Monotone clampUnit := fun _ _ hxy ↦
  max_le_max_left 0 (min_le_min_left 1 hxy)

private def wordToNat (w : List (Fin 2)) : ℕ :=
  w.foldl (fun acc b ↦ 2 * acc + (b : ℕ)) 0

private lemma wordToNat_append_singleton (w : List (Fin 2)) (b : Fin 2) :
    wordToNat (w ++ [b]) = 2 * wordToNat w + (b : ℕ) := by
  simp [wordToNat]

private lemma wordToNat_lt (w : List (Fin 2)) : wordToNat w < 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [wordToNat]
  | append_singleton w b ih =>
    rw [wordToNat_append_singleton, List.length_append, List.length_singleton, pow_succ]
    have hb : (b : ℕ) < 2 := b.isLt
    omega

private def natToWord : ∀ (_n : ℕ), ℕ → List (Fin 2)
  | 0, _ => []
  | n + 1, k => natToWord n (k / 2) ++ [⟨k % 2, Nat.mod_lt k (by decide)⟩]

private lemma natToWord_length (n k : ℕ) : (natToWord n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [natToWord, ih]

private lemma wordToNat_natToWord : ∀ (n k : ℕ), k < 2 ^ n → wordToNat (natToWord n k) = k
  | 0, k, hk => by
    simp at hk
    simp [natToWord, wordToNat, hk]
  | n + 1, k, hk => by
    rw [natToWord, wordToNat_append_singleton]
    have hq : k / 2 < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hk
    have hrec := wordToNat_natToWord n (k / 2) hq
    rw [hrec]
    dsimp
    omega

private lemma natToWord_wordToNat (w : List (Fin 2)) : natToWord w.length (wordToNat w) = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [List.length_append, List.length_singleton, natToWord, wordToNat_append_singleton]
    have hb : (b : ℕ) < 2 := b.isLt
    have hdiv : (2 * wordToNat w + (b : ℕ)) / 2 = wordToNat w := by omega
    have hmod : (⟨(2 * wordToNat w + (b : ℕ)) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b := by
      ext
      dsimp
      omega
    rw [hdiv, hmod, ih]

private lemma wordToNat_injective_of_length_eq {w₁ w₂ : List (Fin 2)}
    (hlen : w₁.length = w₂.length) (heq : wordToNat w₁ = wordToNat w₂) : w₁ = w₂ := by
  rw [← natToWord_wordToNat w₁, ← natToWord_wordToNat w₂, hlen, heq]

private lemma cylinderRight_eq_cylinderLeft_of_wordToNat_add_one {φ : ℝ → ℝ}
    {h : Fin 2 → Fin 2 → ℝ → ℝ} (hh : IsCompatibleSystem φ h) (i : Fin 2) :
    ∀ {w₁ w₂ : List (Fin 2)}, w₁.length = w₂.length → wordToNat w₁ + 1 = wordToNat w₂ →
      cylinderRight h i w₁ = cylinderLeft h i w₂ := by
  intro w₁
  induction w₁ using List.reverseRecOn with
  | nil =>
    intro w₂ hlen _
    cases w₂ with
    | nil => simp [wordToNat] at *
    | cons _ _ => simp at hlen
  | append_singleton u₁ b₁ ih =>
    intro w₂ hlen hadj
    induction w₂ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton u₂ b₂ _ =>
      simp only [List.length_append, List.length_singleton, Nat.succ.injEq] at hlen
      rw [wordToNat_append_singleton, wordToNat_append_singleton] at hadj
      rcases fin_two_cases b₁ with rfl | rfl <;>
          rcases fin_two_cases b₂ with rfl | rfl
      · simp at hadj; omega
      · simp only [Fin.val_zero, Fin.val_one] at hadj
        have hu : u₁ = u₂ := wordToNat_injective_of_length_eq hlen (by omega)
        subst hu
        exact hh.cylinderRight_append_zero_eq_left_one i u₁
      · simp only [Fin.val_zero, Fin.val_one] at hadj
        have hrec := ih hlen (by omega)
        rw [hh.cylinderRight_append_one, hh.cylinderLeft_append_zero]
        exact hrec
      · simp at hadj; omega

private lemma cylinder_endpoints_mono_of_wordToNat_le {φ : ℝ → ℝ}
    {h : Fin 2 → Fin 2 → ℝ → ℝ} (hh : IsCompatibleSystem φ h) (i : Fin 2)
    {n k₁ k₂ : ℕ} (hk2 : k₂ < 2 ^ n) (hle : k₁ ≤ k₂) :
    cylinderLeft h i (natToWord n k₁) ≤ cylinderLeft h i (natToWord n k₂) ∧
      cylinderRight h i (natToWord n k₁) ≤ cylinderRight h i (natToWord n k₂) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ d ih =>
    have hmid : k₁ + d < 2 ^ n := by omega
    obtain ⟨ihL, ihR⟩ := ih hmid (by omega)
    have hadj := cylinderRight_eq_cylinderLeft_of_wordToNat_add_one hh i
      (w₁ := natToWord n (k₁ + d)) (w₂ := natToWord n (k₁ + d + 1))
      (by simp [natToWord_length])
      (by rw [wordToNat_natToWord n (k₁ + d) hmid, wordToNat_natToWord n (k₁ + d + 1) hk2])
    have hlt1 := hh.cylinderLeft_lt_cylinderRight i (natToWord n (k₁ + d))
    have hlt2 := hh.cylinderLeft_lt_cylinderRight i (natToWord n (k₁ + d + 1))
    refine ⟨ihL.trans (hlt1.le.trans hadj.le), ihR.trans (hadj.le.trans hlt2.le)⟩

private lemma cylinderLength_le_sub_of_wordToNat_add_one_lt {φ : ℝ → ℝ}
    {f : Fin 2 → Fin 2 → ℝ → ℝ} (hf : IsCompatibleSystem φ f) (i : Fin 2)
    {n : ℕ} {w₁ w₂ : List (Fin 2)} (hw1 : w₁.length = n) (hw2 : w₂.length = n)
    (hlt : wordToNat w₁ + 1 < wordToNat w₂) {x y : ℝ}
    (hx : x ∈ cylinderInterval f i w₁) (hy : y ∈ cylinderInterval f i w₂) :
    cylinderLength f i (natToWord n (wordToNat w₁ + 1)) ≤ y - x := by
  set k₁ : ℕ := wordToNat w₁
  set k₂ : ℕ := wordToNat w₂
  have hk1 : k₁ < 2 ^ n := hw1 ▸ wordToNat_lt w₁
  have hk2 : k₂ < 2 ^ n := hw2 ▸ wordToNat_lt w₂
  have hmid : k₁ + 1 < 2 ^ n := by omega
  have hw1_eq : w₁ = natToWord n k₁ := hw1 ▸ (natToWord_wordToNat w₁).symm
  have hw2_eq : w₂ = natToWord n k₂ := hw2 ▸ (natToWord_wordToNat w₂).symm
  have hadj := cylinderRight_eq_cylinderLeft_of_wordToNat_add_one hf i
    (w₁ := natToWord n k₁) (w₂ := natToWord n (k₁ + 1))
    (by simp [natToWord_length])
    (by rw [wordToNat_natToWord n k₁ hk1, wordToNat_natToWord n (k₁ + 1) hmid])
  rw [← hw1_eq] at hadj
  have hright_le : cylinderRight f i (natToWord n (k₁ + 1)) ≤ cylinderLeft f i w₂ := by
    rcases eq_or_lt_of_le (show k₁ + 2 ≤ k₂ by omega) with heq2 | hlt2
    · have hadj2 := cylinderRight_eq_cylinderLeft_of_wordToNat_add_one hf i
        (w₁ := natToWord n (k₁ + 1)) (w₂ := natToWord n k₂)
        (by simp [natToWord_length])
        (by rw [wordToNat_natToWord n _ hmid, wordToNat_natToWord n _ hk2, heq2])
      rw [← hw2_eq] at hadj2
      exact hadj2.le
    · have hsucc_lt : k₁ + 2 < 2 ^ n := by omega
      have hadj2 := cylinderRight_eq_cylinderLeft_of_wordToNat_add_one hf i
        (w₁ := natToWord n (k₁ + 1)) (w₂ := natToWord n (k₁ + 2))
        (by simp [natToWord_length])
        (by rw [wordToNat_natToWord n _ hmid, wordToNat_natToWord n _ hsucc_lt])
      have hmono2 := (cylinder_endpoints_mono_of_wordToNat_le hf i hk2 hlt2.le).1
      change cylinderLeft f i (natToWord n (k₁ + 2)) ≤
          cylinderLeft f i (natToWord n k₂) at hmono2
      rw [← hw2_eq] at hmono2
      exact hadj2.le.trans hmono2
  have hxR : x ≤ cylinderRight f i w₁ := (mem_cylinderInterval_iff.mp hx).2
  have hyL : cylinderLeft f i w₂ ≤ y := (mem_cylinderInterval_iff.mp hy).1
  rw [cylinderLength_apply, ← hadj]
  linarith

private lemma cylinder_close_of_mem_both {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2)
    {w₁ w₂ : List (Fin 2)} (hlen : w₁.length = w₂.length) {x : ℝ}
    (hx1 : x ∈ cylinderInterval f i w₁) (hx2 : x ∈ cylinderInterval f i w₂) :
    |cylinderLeft g i w₁ - cylinderLeft g i w₂| ≤ 2 * (φ^[w₁.length]) 1 := by
  set n : ℕ := w₁.length
  set k₁ : ℕ := wordToNat w₁
  set k₂ : ℕ := wordToNat w₂
  have hadj_k : k₁ ≤ k₂ + 1 ∧ k₂ ≤ k₁ + 1 := by
    constructor <;> by_contra hgt <;> push Not at hgt
    · have hgap := cylinderLength_le_sub_of_wordToNat_add_one_lt hf i hlen.symm rfl hgt hx2 hx1
      have hpos := hf.cylinderLength_pos i (natToWord n (k₂ + 1))
      linarith
    · have hgap := cylinderLength_le_sub_of_wordToNat_add_one_lt hf i rfl hlen.symm hgt hx1 hx2
      have hpos := hf.cylinderLength_pos i (natToWord n (k₁ + 1))
      linarith
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have hsucc : k₁ + 1 = k₂ := by omega
    have hadj := cylinderRight_eq_cylinderLeft_of_wordToNat_add_one hg i
      (w₁ := w₁) (w₂ := w₂) hlen hsucc
    have hlen1 := hg.cylinderLength_le_iterate i w₁
    have hpos1 := hg.cylinderLength_pos i w₁
    rw [cylinderLength_apply] at hlen1 hpos1
    have hnonneg : 0 ≤ cylinderLeft g i w₂ - cylinderLeft g i w₁ := by linarith
    rw [abs_sub_comm, abs_of_nonneg hnonneg]
    linarith [hg.isComparisonFunction.iterate_nonneg n zero_le_one]
  · have hw_eq : w₁ = w₂ := wordToNat_injective_of_length_eq hlen heq
    subst hw_eq
    simp only [sub_self, abs_zero]
    exact mul_nonneg (by positivity) (hg.isComparisonFunction.iterate_nonneg _ zero_le_one)
  · have hsucc : k₂ + 1 = k₁ := by omega
    have hadj := cylinderRight_eq_cylinderLeft_of_wordToNat_add_one hg i
      (w₁ := w₂) (w₂ := w₁) hlen.symm hsucc
    have hlen2 := hg.cylinderLength_le_iterate i w₂
    have hpos2 := hg.cylinderLength_pos i w₂
    rw [cylinderLength_apply, ← hlen] at hlen2
    rw [cylinderLength_apply] at hpos2
    have hnonneg : 0 ≤ cylinderLeft g i w₁ - cylinderLeft g i w₂ := by linarith
    rw [abs_of_nonneg hnonneg]
    linarith [hg.isComparisonFunction.iterate_nonneg n zero_le_one]

private lemma list_ofFn_succ_append {α : Type*} (c : ℕ → α) (n : ℕ) :
    (List.ofFn fun k : Fin (n + 1) ↦ c k) = (List.ofFn fun k : Fin n ↦ c k) ++ [c n] := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  by_cases hjn : j < n
  · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hjn), List.getElem_ofFn]
  · have hjeq : j = n := by simp at hj1; omega
    subst hjeq
    rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
    simp

private lemma list_ofFn_add_eq_append {α : Type*} (c : ℕ → α) (N d : ℕ) :
    (List.ofFn fun k : Fin (N + d) ↦ c k) =
      (List.ofFn fun k : Fin N ↦ c k) ++ (List.ofFn fun k : Fin d ↦ c (N + k)) := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  rw [List.getElem_ofFn]
  by_cases hjN : j < N
  · rw [List.getElem_append_left (by simpa using hjN), List.getElem_ofFn]
  · have hge : N ≤ j := Nat.not_lt.mp hjN
    rw [List.getElem_append_right (by simpa using hge), List.getElem_ofFn]
    simp only [List.length_ofFn]
    rw [Nat.add_sub_cancel' hge]

private lemma tendsto_cylinder_of_coding {φ : ℝ → ℝ} {g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hg : IsCompatibleSystem φ g) (i : Fin 2) (c : ℕ → Fin 2) :
    ∃ y ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ cylinderLeft g i (List.ofFn fun k : Fin n ↦ c k)) atTop (nhds y) ∧
      Tendsto (fun n : ℕ ↦ cylinderRight g i (List.ofFn fun k : Fin n ↦ c k)) atTop (nhds y) := by
  let L : ℕ → ℝ := fun n ↦ cylinderLeft g i (List.ofFn fun k : Fin n ↦ c k)
  have hL_mono : Monotone L := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have hsub : cylinderInterval g i (List.ofFn fun k : Fin (n + 1) ↦ c k) ⊆
        cylinderInterval g i (List.ofFn fun k : Fin n ↦ c k) := by
      rw [list_ofFn_succ_append]
      exact hg.cylinderInterval_append_subset i _ _
    exact (mem_cylinderInterval_iff.mp (hsub ⟨le_rfl, (hg.cylinderLeft_lt_cylinderRight i _).le⟩)).1
  have hL_bdd : BddAbove (Set.range L) :=
    ⟨1, by
      rintro _ ⟨n, rfl⟩
      exact (hg.cylinderInterval_subset_Icc i _
        ⟨le_rfl, (hg.cylinderLeft_lt_cylinderRight i _).le⟩).2⟩
  refine ⟨⨆ n, L n, ?_, tendsto_atTop_ciSup hL_mono hL_bdd, ?_⟩
  · refine ⟨?_, ciSup_le fun n ↦ (hg.cylinderInterval_subset_Icc i _
        ⟨le_rfl, (hg.cylinderLeft_lt_cylinderRight i _).le⟩).2⟩
    exact (hg.cylinderInterval_subset_Icc i _
      ⟨le_rfl, (hg.cylinderLeft_lt_cylinderRight i _).le⟩).1.trans (le_ciSup hL_bdd 0)
  · have hR_eq : (fun n : ℕ ↦ cylinderRight g i (List.ofFn fun k : Fin n ↦ c k)) =
        fun n ↦ L n + cylinderLength g i (List.ofFn fun k : Fin n ↦ c k) := by
      ext n
      simp [L]
    rw [hR_eq]
    have hlim := (tendsto_atTop_ciSup hL_mono hL_bdd).add (hg.tendsto_cylinderLength i c)
    simpa only [add_zero] using hlim

/-- Canonical solution component $\varphi_i : \mathbb{R} \to \mathbb{R}$ ($i \in \{0, 1\}$) of
the graph-directed conjugate functional equation system `\eqref{eq:gd-dR-fe-def-alt}` for two
compatible systems $\{f_{i,j}\}$ and $\{g_{i,j}\}$ with common comparison function $\phi$
(extended constantly outside $[0, 1]$ via `clampUnit`). -/
noncomputable def conjSol (φ : ℝ → ℝ) (f g : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (x : ℝ) : ℝ := by
  classical
  exact if h : IsCompatibleSystem φ f ∧ IsCompatibleSystem φ g then
    let c := Classical.choose (h.1.exists_coding i (clampUnit_mem_Icc x))
    limUnder atTop (fun n : ℕ ↦ cylinderLeft g i (List.ofFn fun k : Fin n ↦ c k))
  else 0

/-- For any symbolic coding `c` of `x ∈ [0, 1]` under `f`, `cylinderLeft g i (prefix n c)`
converges to `conjSol φ f g i x`. -/
theorem tendsto_cylinderLeft_conjSol {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℕ → Fin 2}
    (hc : ∀ n : ℕ, x ∈ cylinderInterval f i (List.ofFn fun k : Fin n ↦ c k)) :
    Tendsto (fun n : ℕ ↦ cylinderLeft g i (List.ofFn fun k : Fin n ↦ c k)) atTop
      (nhds (conjSol φ f g i x)) := by
  classical
  let c₀ := Classical.choose (hf.exists_coding i (clampUnit_mem_Icc x))
  have hc₀ : ∀ n : ℕ, x ∈ cylinderInterval f i (List.ofFn fun k : Fin n ↦ c₀ k) := by
    intro n
    have hspec := Classical.choose_spec (hf.exists_coding i (clampUnit_mem_Icc x)) n
    have hcl : clampUnit x = x := clampUnit_of_mem_Icc hx
    exact hcl ▸ hspec
  obtain ⟨y₀, _, hy₀L, _⟩ := tendsto_cylinder_of_coding hg i c₀
  obtain ⟨y, _, hyL, _⟩ := tendsto_cylinder_of_coding hg i c
  have hval : conjSol φ f g i x = y₀ := by
    unfold conjSol
    split_ifs with h
    · exact hy₀L.limUnder_eq
    · exact absurd ⟨hf, hg⟩ h
  have hy_eq : y = y₀ := by
    have hdiff : Tendsto (fun n : ℕ ↦
        cylinderLeft g i (List.ofFn fun k : Fin n ↦ c k) -
          cylinderLeft g i (List.ofFn fun k : Fin n ↦ c₀ k)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
        ((hf.isComparisonFunction.tendsto_iterate_of_pos zero_lt_one).const_mul 2) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hbound := cylinder_close_of_mem_both hf hg i (by simp) (hc n) (hc₀ n)
      simp only [List.length_ofFn] at hbound
      have hN' := hN n hn
      have hnn := hf.isComparisonFunction.iterate_nonneg n zero_le_one
      rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hN'
      rw [Real.dist_eq, sub_zero]
      exact hbound.trans_lt hN'
    have hsub := hyL.sub hy₀L
    have heq0 := tendsto_nhds_unique hsub hdiff
    linarith
  rwa [hval, ← hy_eq]

/-- For any symbolic coding `c` of `x ∈ [0, 1]` under `f`, `cylinderRight g i (prefix n c)`
converges to `conjSol φ f g i x`. -/
theorem tendsto_cylinderRight_conjSol {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℕ → Fin 2}
    (hc : ∀ n : ℕ, x ∈ cylinderInterval f i (List.ofFn fun k : Fin n ↦ c k)) :
    Tendsto (fun n : ℕ ↦ cylinderRight g i (List.ofFn fun k : Fin n ↦ c k)) atTop
      (nhds (conjSol φ f g i x)) := by
  have hL := tendsto_cylinderLeft_conjSol hf hg i hx hc
  have hlen := hg.tendsto_cylinderLength i c
  have hsum : Tendsto (fun n : ℕ ↦
      cylinderLeft g i (List.ofFn fun k : Fin n ↦ c k) +
        cylinderLength g i (List.ofFn fun k : Fin n ↦ c k)) atTop
      (nhds (conjSol φ f g i x)) := by
    simpa only [add_zero] using hL.add hlen
  refine hsum.congr' ?_
  filter_upwards with n
  simp

/-- On endpoint sets $D^f_i$, $\varphi_i$ maps $f_{i,i_1} \circ \cdots \circ f_{i_{n-1},i_n}(x_n)$
to $g_{i,i_1} \circ \cdots \circ g_{i_{n-1},i_n}(x_n)$ (`\label{sec:frame}`, line 161). -/
theorem conjSol_wordComp_endpoint {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2)
    (w : List (Fin 2)) (b : Fin 2) :
    conjSol φ f g i (wordComp f i w ((b : ℕ) : ℝ)) = wordComp g i w ((b : ℕ) : ℝ) := by
  let c : ℕ → Fin 2 := fun k ↦ if hk : k < w.length then w.get ⟨k, hk⟩ else b
  have hpref : ∀ m : ℕ, (List.ofFn fun k : Fin (w.length + m) ↦ c k) =
      w ++ List.replicate m b := by
    intro m
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    rw [List.getElem_ofFn]
    dsimp only [c]
    split_ifs with hjw
    · rw [List.getElem_append_left hjw]
      rfl
    · rw [List.getElem_append_right (Nat.not_lt.mp hjw), List.getElem_replicate]
  have hc : ∀ n : ℕ, wordComp f i w ((b : ℕ) : ℝ) ∈
      cylinderInterval f i (List.ofFn fun k : Fin n ↦ c k) := by
    intro n
    rcases le_or_gt n w.length with hle | hgt
    · have hw_take : (List.ofFn fun k : Fin n ↦ c k) ++ w.drop n = w := by
        refine List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ ?_
        by_cases hjn : j < n
        · rw [List.getElem_append_left (by simp [hjn]), List.getElem_ofFn]
          simp [c, hjn.trans_le hle]
        · have hge : n ≤ j := Nat.not_lt.mp hjn
          rw [List.getElem_append_right (by simpa using hge), List.getElem_drop]
          simp only [List.length_ofFn]
          congr 1
          omega
      have hmemw : wordComp f i w ((b : ℕ) : ℝ) ∈ cylinderInterval f i w := by
        rcases fin_two_cases b with rfl | rfl
        · rw [mem_cylinderInterval_iff, cylinderLeft_apply, cylinderRight_apply]
          exact ⟨by simp, by simpa using (hf.cylinderLeft_lt_cylinderRight i w).le⟩
        · rw [mem_cylinderInterval_iff, cylinderLeft_apply, cylinderRight_apply]
          exact ⟨by simpa using (hf.cylinderLeft_lt_cylinderRight i w).le, by simp⟩
      have hsub := hf.cylinderInterval_append_subset i (List.ofFn fun k : Fin n ↦ c k) (w.drop n)
      rw [hw_take] at hsub
      exact hsub hmemw
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hgt.le
      have hpref_n : (List.ofFn fun k : Fin n ↦ c k) = w ++ List.replicate m b := by
        simpa [← hm] using hpref m
      rw [hpref_n]
      rcases fin_two_cases b with rfl | rfl
      · have hleft : cylinderLeft f i (w ++ List.replicate m 0) = wordComp f i w 0 := by
          clear hgt hm hpref_n
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.replicate_succ', ← List.append_assoc, hf.cylinderLeft_append_zero, ih]
        have hlt_c := hf.cylinderLeft_lt_cylinderRight i (w ++ List.replicate m 0)
        rw [hleft] at hlt_c
        rw [mem_cylinderInterval_iff, hleft]
        exact ⟨by simp, by simpa using hlt_c.le⟩
      · have hright : cylinderRight f i (w ++ List.replicate m 1) = wordComp f i w 1 := by
          clear hgt hm hpref_n
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.replicate_succ', ← List.append_assoc, hf.cylinderRight_append_one, ih]
        have hlt_c := hf.cylinderLeft_lt_cylinderRight i (w ++ List.replicate m 1)
        rw [hright] at hlt_c
        rw [mem_cylinderInterval_iff, hright]
        exact ⟨by simpa using hlt_c.le, by simp⟩
  have hxIcc : wordComp f i w ((b : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rcases fin_two_cases b with rfl | rfl
    · exact hf.wordComp_mapsTo i w (by simp)
    · exact hf.wordComp_mapsTo i w (by simp)
  rcases fin_two_cases b with rfl | rfl
  · have hlim := tendsto_cylinderLeft_conjSol hf hg i hxIcc hc
    have hsub := hlim.comp (tendsto_add_atTop_nat w.length)
    have hconst : (fun m : ℕ ↦
        cylinderLeft g i (List.ofFn fun k : Fin (m + w.length) ↦ c k)) =
        fun _ ↦ wordComp g i w 0 := by
      ext m
      rw [Nat.add_comm m w.length, hpref]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.replicate_succ', ← List.append_assoc, hg.cylinderLeft_append_zero, ih]
    change Tendsto (fun m : ℕ ↦
        cylinderLeft g i (List.ofFn fun k : Fin (m + w.length) ↦ c k)) atTop _ at hsub
    rw [hconst] at hsub
    simpa using tendsto_nhds_unique hsub tendsto_const_nhds
  · have hlim := tendsto_cylinderRight_conjSol hf hg i hxIcc hc
    have hsub := hlim.comp (tendsto_add_atTop_nat w.length)
    have hconst : (fun m : ℕ ↦
        cylinderRight g i (List.ofFn fun k : Fin (m + w.length) ↦ c k)) =
        fun _ ↦ wordComp g i w 1 := by
      ext m
      rw [Nat.add_comm m w.length, hpref]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.replicate_succ', ← List.append_assoc, hg.cylinderRight_append_one, ih]
    change Tendsto (fun m : ℕ ↦
        cylinderRight g i (List.ofFn fun k : Fin (m + w.length) ↦ c k)) atTop _ at hsub
    rw [hconst] at hsub
    simpa using tendsto_nhds_unique hsub tendsto_const_nhds

/-- Boundary value $\varphi_i(0) = 0$. -/
theorem conjSol_zero {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2) :
    conjSol φ f g i 0 = 0 := by
  simpa using conjSol_wordComp_endpoint hf hg i [] 0

/-- Boundary value $\varphi_i(1) = 1$. -/
theorem conjSol_one {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2) :
    conjSol φ f g i 1 = 1 := by
  simpa using conjSol_wordComp_endpoint hf hg i [] 1

private lemma conjSol_clampUnit {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ} (i : Fin 2) (z : ℝ) :
    conjSol φ f g i (clampUnit z) = conjSol φ f g i z := by
  classical
  have hcc : clampUnit (clampUnit z) = clampUnit z :=
    clampUnit_of_mem_Icc (clampUnit_mem_Icc z)
  dsimp only [conjSol]
  split_ifs with h
  · let pick : Set.Icc (0 : ℝ) 1 → ℕ → Fin 2 := fun u ↦ Classical.choose (h.1.exists_coding i u.2)
    have hu : (⟨clampUnit (clampUnit z), clampUnit_mem_Icc (clampUnit z)⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨clampUnit z, clampUnit_mem_Icc z⟩ := Subtype.ext hcc
    have hfn : (fun n : ℕ ↦ cylinderLeft g i
          (List.ofFn fun k : Fin n ↦ pick ⟨clampUnit (clampUnit z), clampUnit_mem_Icc _⟩ k)) =
        fun n : ℕ ↦ cylinderLeft g i
          (List.ofFn fun k : Fin n ↦ pick ⟨clampUnit z, clampUnit_mem_Icc z⟩ k) := by
      rw [hu]
    simpa only [pick] using congrArg (limUnder atTop) hfn
  · rfl

/-- Each solution $\varphi_i$ is monotone on $\mathbb{R}$. -/
theorem conjSol_monotone {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2) :
    Monotone (conjSol φ f g i) := by
  intro x y hxy
  have hcl : clampUnit x ≤ clampUnit y := monotone_clampUnit hxy
  have hxIcc := clampUnit_mem_Icc x
  have hyIcc := clampUnit_mem_Icc y
  rw [← conjSol_clampUnit i x, ← conjSol_clampUnit i y]
  obtain ⟨cx, hcx⟩ := hf.exists_coding i hxIcc
  obtain ⟨cy, hcy⟩ := hf.exists_coding i hyIcc
  have hLx := tendsto_cylinderLeft_conjSol hf hg i hxIcc hcx
  have hLy := tendsto_cylinderLeft_conjSol hf hg i hyIcc hcy
  have hle_n : ∀ n : ℕ,
      cylinderLeft g i (List.ofFn fun k : Fin n ↦ cx k) ≤
        cylinderLeft g i (List.ofFn fun k : Fin n ↦ cy k) + 2 * (φ^[n]) 1 := by
    intro n
    let wx : List (Fin 2) := List.ofFn fun k : Fin n ↦ cx k
    let wy : List (Fin 2) := List.ofFn fun k : Fin n ↦ cy k
    have hkx : wordToNat wx < 2 ^ n := by simpa [wx] using wordToNat_lt wx
    have hky : wordToNat wy < 2 ^ n := by simpa [wy] using wordToNat_lt wy
    rcases le_or_gt (wordToNat wx) (wordToNat wy) with hle_w | hgt_w
    · have hwx_eq : wx = natToWord n (wordToNat wx) := by
        simpa [wx] using (natToWord_wordToNat wx).symm
      have hwy_eq : wy = natToWord n (wordToNat wy) := by
        simpa [wy] using (natToWord_wordToNat wy).symm
      have hmono := (cylinder_endpoints_mono_of_wordToNat_le hg i hky hle_w).1
      rw [← hwx_eq, ← hwy_eq] at hmono
      linarith [hg.isComparisonFunction.iterate_nonneg n zero_le_one]
    · have heq_xy : clampUnit x = clampUnit y := by
        by_contra hlt_ne
        have hlt_xy : clampUnit x < clampUnit y := lt_of_le_of_ne hcl hlt_ne
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt_w) with hadj_eq | hlt_gap
        · have hadj := cylinderRight_eq_cylinderLeft_of_wordToNat_add_one hf i
            (w₁ := wy) (w₂ := wx) (by simp [wx, wy]) hadj_eq
          have h1 : cylinderLeft f i wx ≤ clampUnit x := (mem_cylinderInterval_iff.mp (hcx n)).1
          have h2 : clampUnit y ≤ cylinderRight f i wy := (mem_cylinderInterval_iff.mp (hcy n)).2
          linarith
        · have hgap := cylinderLength_le_sub_of_wordToNat_add_one_lt hf i (n := n)
            (List.length_ofFn (f := fun k : Fin n ↦ cy k))
            (List.length_ofFn (f := fun k : Fin n ↦ cx k)) hlt_gap (hcy n) (hcx n)
          have hpos := hf.cylinderLength_pos i (natToWord n (wordToNat wy + 1))
          linarith
      have hclose := cylinder_close_of_mem_both hf hg i (by simp)
        (heq_xy ▸ hcx n) (hcy n)
      simp only [List.length_ofFn] at hclose
      linarith [(abs_le.mp hclose).2]
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      cylinderLeft g i (List.ofFn fun k : Fin n ↦ cy k) + 2 * (φ^[n]) 1) atTop
      (nhds (conjSol φ f g i (clampUnit y))) := by
    simpa using hLy.add ((hf.isComparisonFunction.tendsto_iterate_of_pos zero_lt_one).const_mul 2)
  exact le_of_tendsto_of_tendsto' hLx hlim_rhs hle_n

/-- Each solution $\varphi_i$ is monotone on $[0, 1]$. -/
theorem conjSol_monotoneOn {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2) :
    MonotoneOn (conjSol φ f g i) (Set.Icc (0 : ℝ) 1) :=
  (conjSol_monotone hf hg i).monotoneOn (Set.Icc (0 : ℝ) 1)

/-- Each solution $\varphi_i$ maps $[0, 1]$ into $[0, 1]$. -/
theorem conjSol_mapsTo {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2) :
    Set.MapsTo (conjSol φ f g i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  refine ⟨?_, ?_⟩
  · simpa [conjSol_zero hf hg i] using conjSol_monotone hf hg i hx.1
  · simpa [conjSol_one hf hg i] using conjSol_monotone hf hg i hx.2

private lemma conjSol_mem_cylinderInterval_of_coding {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c : ℕ → Fin 2}
    (hc : ∀ n : ℕ, x ∈ cylinderInterval f i (List.ofFn fun k : Fin n ↦ c k)) (N : ℕ) :
    conjSol φ f g i x ∈ cylinderInterval g i (List.ofFn fun k : Fin N ↦ c k) := by
  let w : List (Fin 2) := List.ofFn fun k : Fin N ↦ c k
  have hLx := tendsto_cylinderLeft_conjSol hf hg i hx hc
  have hRx := tendsto_cylinderRight_conjSol hf hg i hx hc
  have hmonoL : ∀ m ≥ N, cylinderLeft g i w ≤
      cylinderLeft g i (List.ofFn fun k : Fin m ↦ c k) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [list_ofFn_add_eq_append]
    exact (mem_cylinderInterval_iff.mp (hg.cylinderInterval_append_subset i w _
      ⟨le_rfl, (hg.cylinderLeft_lt_cylinderRight i _).le⟩)).1
  have hantiR : ∀ m ≥ N,
      cylinderRight g i (List.ofFn fun k : Fin m ↦ c k) ≤ cylinderRight g i w := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [list_ofFn_add_eq_append]
    exact (mem_cylinderInterval_iff.mp (hg.cylinderInterval_append_subset i w _
      ⟨(hg.cylinderLeft_lt_cylinderRight i _).le, le_rfl⟩)).2
  exact ⟨ge_of_tendsto hLx (eventually_atTop.mpr ⟨N, hmonoL⟩),
    le_of_tendsto hRx (eventually_atTop.mpr ⟨N, hantiR⟩)⟩

/-- Each solution $\varphi_i$ is continuous on $[0, 1]$. -/
theorem conjSol_continuousOn {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2) :
    ContinuousOn (conjSol φ f g i) (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (hg.isComparisonFunction.tendsto_iterate_of_pos zero_lt_one) (ε / 2) (half_pos hε)
  have hφN : 2 * (φ^[N]) 1 < ε := by
    have h := hN N le_rfl
    have hnn := hg.isComparisonFunction.iterate_nonneg N zero_le_one
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    linarith
  have hpos_len : ∀ k : Fin (2 ^ N), 0 < cylinderLength f i (natToWord N k) := fun k ↦
    hf.cylinderLength_pos i (natToWord N k)
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun k : Fin (2 ^ N) ↦ cylinderLength f i (natToWord N k)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    rw [Finset.lt_inf'_iff]
    exact fun k _ ↦ hpos_len k
  refine ⟨δ, hδ_pos, fun y hy hxy ↦ ?_⟩
  obtain ⟨cx, hcx⟩ := hf.exists_coding i hx
  obtain ⟨cy, hcy⟩ := hf.exists_coding i hy
  let wx : List (Fin 2) := List.ofFn fun k : Fin N ↦ cx k
  let wy : List (Fin 2) := List.ofFn fun k : Fin N ↦ cy k
  have hmem_x : conjSol φ f g i x ∈ cylinderInterval g i wx :=
    conjSol_mem_cylinderInterval_of_coding hf hg i hx hcx N
  have hmem_y : conjSol φ f g i y ∈ cylinderInterval g i wy :=
    conjSol_mem_cylinderInterval_of_coding hf hg i hy hcy N
  set kx : ℕ := wordToNat wx
  set ky : ℕ := wordToNat wy
  have hkx : kx < 2 ^ N := by simpa [wx] using wordToNat_lt wx
  have hky : ky < 2 ^ N := by simpa [wy] using wordToNat_lt wy
  have hadj_k : kx ≤ ky + 1 ∧ ky ≤ kx + 1 := by
    rw [Real.dist_eq, abs_lt] at hxy
    constructor <;> by_contra hgt <;> push Not at hgt
    · have hgap := cylinderLength_le_sub_of_wordToNat_add_one_lt hf i (n := N)
        (List.length_ofFn (f := fun k : Fin N ↦ cy k))
        (List.length_ofFn (f := fun k : Fin N ↦ cx k)) hgt (hcy N) (hcx N)
      have hmid : ky + 1 < 2 ^ N := by omega
      have hδ_le : δ ≤ cylinderLength f i (natToWord N (⟨ky + 1, hmid⟩ : Fin (2 ^ N))) :=
        Finset.inf'_le _ (Finset.mem_univ _)
      change δ ≤ cylinderLength f i (natToWord N (ky + 1)) at hδ_le
      linarith
    · have hgap := cylinderLength_le_sub_of_wordToNat_add_one_lt hf i (n := N)
        (List.length_ofFn (f := fun k : Fin N ↦ cx k))
        (List.length_ofFn (f := fun k : Fin N ↦ cy k)) hgt (hcx N) (hcy N)
      have hmid : kx + 1 < 2 ^ N := by omega
      have hδ_le : δ ≤ cylinderLength f i (natToWord N (⟨kx + 1, hmid⟩ : Fin (2 ^ N))) :=
        Finset.inf'_le _ (Finset.mem_univ _)
      change δ ≤ cylinderLength f i (natToWord N (kx + 1)) at hδ_le
      linarith
  have hlen_x : cylinderLength g i wx ≤ (φ^[N]) 1 := by
    simpa [wx] using hg.cylinderLength_le_iterate i wx
  have hlen_y : cylinderLength g i wy ≤ (φ^[N]) 1 := by
    simpa [wy] using hg.cylinderLength_le_iterate i wy
  rw [cylinderLength_apply] at hlen_x hlen_y
  rw [mem_cylinderInterval_iff] at hmem_x hmem_y
  rw [Real.dist_eq, abs_lt]
  rcases Nat.lt_trichotomy kx ky with hlt | heq | hgt
  · have hadj := cylinderRight_eq_cylinderLeft_of_wordToNat_add_one hg i
      (w₁ := wx) (w₂ := wy) (by simp [wx, wy]) (by omega)
    constructor <;> linarith [hmem_x.1, hmem_x.2, hmem_y.1, hmem_y.2]
  · have hw_eq : wx = wy := wordToNat_injective_of_length_eq (by simp [wx, wy]) heq
    rw [hw_eq] at hmem_x
    constructor <;> linarith [hmem_x.1, hmem_x.2, hmem_y.1, hmem_y.2]
  · have hadj := cylinderRight_eq_cylinderLeft_of_wordToNat_add_one hg i
      (w₁ := wy) (w₂ := wx) (by simp [wx, wy]) (by omega)
    constructor <;> linarith [hmem_x.1, hmem_x.2, hmem_y.1, hmem_y.2]

/-- The pair $(\varphi_0, \varphi_1)$ solves the graph-directed conjugate functional equation
system `\eqref{eq:gd-dR-fe-def-alt}`: $g_{i,j}(\varphi_j(x)) = \varphi_i(f_{i,j}(x))$ for all
$i, j \in \{0, 1\}$ and $x \in [0, 1]$. -/
theorem conjSol_eq {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i j : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    g i j (conjSol φ f g j x) = conjSol φ f g i (f i j x) := by
  have hcont_lhs : ContinuousOn (fun z ↦ g i j (conjSol φ f g j z)) (Set.Icc (0 : ℝ) 1) :=
    (hg.continuousOn i j).comp (conjSol_continuousOn hf hg j) (conjSol_mapsTo hf hg j)
  have hcont_rhs : ContinuousOn (fun z ↦ conjSol φ f g i (f i j z)) (Set.Icc (0 : ℝ) 1) :=
    (conjSol_continuousOn hf hg i).comp (hf.continuousOn i j) (hf.mapsTo i j)
  have heq_dense : Set.EqOn (fun z ↦ g i j (conjSol φ f g j z))
      (fun z ↦ conjSol φ f g i (f i j z)) (endpointSet f j) := by
    rintro z hz
    obtain ⟨n, _, w, b, rfl, rfl⟩ := Set.mem_iUnion₂.mp hz
    dsimp only
    rw [conjSol_wordComp_endpoint hf hg j w b]
    have hcomp_f : f i j (wordComp f j w ((b : ℕ) : ℝ)) =
        wordComp f i (j :: w) ((b : ℕ) : ℝ) := rfl
    have hcomp_g : g i j (wordComp g j w ((b : ℕ) : ℝ)) =
        wordComp g i (j :: w) ((b : ℕ) : ℝ) := rfl
    rw [hcomp_f, hcomp_g, conjSol_wordComp_endpoint hf hg i (j :: w) b]
  exact heq_dense.of_subset_closure hcont_lhs hcont_rhs (hf.endpointSet_subset_Icc j)
    (hf.dense_endpointSet j) hx

/-- Uniqueness of continuous solutions on $[0, 1]$: any continuous pair $(\psi_0, \psi_1)$ on
$[0, 1]$ satisfying $\psi_i(0) = 0$, $\psi_i(1) = 1$, and
$g_{i,j}(\psi_j(x)) = \psi_i(f_{i,j}(x))$ on $[0, 1]$ agrees with $(\varphi_0, \varphi_1)$ on
$[0, 1]$. -/
theorem conjSol_unique {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (ψ : Fin 2 → ℝ → ℝ)
    (hcont : ∀ i : Fin 2, ContinuousOn (ψ i) (Set.Icc (0 : ℝ) 1))
    (h0 : ∀ i : Fin 2, ψ i 0 = 0) (h1 : ∀ i : Fin 2, ψ i 1 = 1)
    (heq : ∀ (i j : Fin 2), ∀ x ∈ Set.Icc (0 : ℝ) 1, g i j (ψ j x) = ψ i (f i j x))
    (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ψ i x = conjSol φ f g i x := by
  have hend : ∀ (w : List (Fin 2)) (i : Fin 2) (b : Fin 2),
      ψ i (wordComp f i w ((b : ℕ) : ℝ)) = wordComp g i w ((b : ℕ) : ℝ) := by
    intro w
    induction w with
    | nil =>
      intro i b
      rcases fin_two_cases b with rfl | rfl
      · simpa using h0 i
      · simpa using h1 i
    | cons j w ih =>
      intro i b
      have hx_mem : wordComp f j w ((b : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        rcases fin_two_cases b with rfl | rfl
        · exact hf.wordComp_mapsTo j w (by simp)
        · exact hf.wordComp_mapsTo j w (by simp)
      simp only [wordComp_cons]
      rw [← heq i j _ hx_mem, ih j b]
  have heq_dense : Set.EqOn (ψ i) (conjSol φ f g i) (endpointSet f i) := by
    rintro z hz
    obtain ⟨n, _, w, b, rfl, rfl⟩ := Set.mem_iUnion₂.mp hz
    rw [hend w i b, conjSol_wordComp_endpoint hf hg i w b]
  exact heq_dense.of_subset_closure (hcont i) (conjSol_continuousOn hf hg i)
    (hf.endpointSet_subset_Icc i) (hf.dense_endpointSet i) hx

end CanonicalSolution

/-! ### Single-indexed reduction `\eqref{eq:ordinal-dR}` -/

section SingleIndexed

/-- When $f_{i,j} = f_j$ and $g_{i,j} = g_j$ are independent of the source vertex $i$, the two
solution components coincide ($\varphi_0 = \varphi_1$) and satisfy the single-indexed conjugate
functional equation `\eqref{eq:ordinal-dR}`: $g_j(\varphi(x)) = \varphi(f_j(x))$. -/
theorem conjSol_eq_of_singleIndexed {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g)
    {f₀ g₀ : Fin 2 → ℝ → ℝ} (hf₀ : ∀ i j : Fin 2, f i j = f₀ j)
    (hg₀ : ∀ i j : Fin 2, g i j = g₀ j) :
    conjSol φ f g 0 = conjSol φ f g 1 ∧
      ∀ (j : Fin 2), ∀ x ∈ Set.Icc (0 : ℝ) 1,
        g₀ j (conjSol φ f g 0 x) = conjSol φ f g 0 (f₀ j x) := by
  have hword_f : ∀ (i₁ i₂ : Fin 2) (w : List (Fin 2)) (x : ℝ),
      wordComp f i₁ w x = wordComp f i₂ w x := by
    intro i₁ i₂ w
    induction w generalizing i₁ i₂ with
    | nil => intro _; rfl
    | cons j w ih =>
      intro x
      simp only [wordComp_cons, hf₀]
  have hword_g : ∀ (i₁ i₂ : Fin 2) (w : List (Fin 2)) (x : ℝ),
      wordComp g i₁ w x = wordComp g i₂ w x := by
    intro i₁ i₂ w
    induction w generalizing i₁ i₂ with
    | nil => intro _; rfl
    | cons j w ih =>
      intro x
      simp only [wordComp_cons, hg₀]
  have hsol : conjSol φ f g 0 = conjSol φ f g 1 := by
    ext x
    have hxIcc := clampUnit_mem_Icc x
    obtain ⟨c, hc⟩ := hf.exists_coding 0 hxIcc
    have hc1 : ∀ n : ℕ, clampUnit x ∈ cylinderInterval f 1 (List.ofFn fun k : Fin n ↦ c k) := by
      intro n
      have h0n := hc n
      simpa only [cylinderInterval_eq_Icc, cylinderLeft_apply, cylinderRight_apply,
        hword_f 0 1] using h0n
    have hlim0 := tendsto_cylinderLeft_conjSol hf hg 0 hxIcc hc
    have hlim1 := tendsto_cylinderLeft_conjSol hf hg 1 hxIcc hc1
    have hconst : (fun n : ℕ ↦ cylinderLeft g 0 (List.ofFn fun k : Fin n ↦ c k)) =
        fun n : ℕ ↦ cylinderLeft g 1 (List.ofFn fun k : Fin n ↦ c k) := by
      ext n
      simp only [cylinderLeft_apply, hword_g 0 1]
    rw [← conjSol_clampUnit 0 x, ← conjSol_clampUnit 1 x]
    rw [hconst] at hlim0
    exact tendsto_nhds_unique hlim0 hlim1
  refine ⟨hsol, fun j x hx ↦ ?_⟩
  have h := conjSol_eq hf hg 0 j hx
  rw [hf₀ 0 j, hg₀ 0 j] at h
  rcases fin_two_cases j with rfl | rfl
  · exact h
  · rw [← hsol] at h
    exact h

end SingleIndexed

end Papers.arxiv_2603_21536
