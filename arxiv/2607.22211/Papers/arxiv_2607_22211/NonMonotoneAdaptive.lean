module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles",
   arXiv:2607.22211v1, https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22211.NonMonotone

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Strict Learning Profiles and Level-Adaptive Memory

Repaired within-level learning-profile and level-adaptive memory theory for Section 5
(`\label{sec:nonmonotone}`, `\S 5.1`–`\S 5.2`, lines 1544–1856) of Konstantin Fackeldey and
Christof Schütte, *Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles*
(`arXiv:2607.22211v1`), resolving Erratum 8 in `NonMonotone.lean`. Proved under standard Lean
axioms.

## Main declarations

- **Strict reachable windows (`\label{def:profile}`, repaired)**: `strictProfileWindowSet_def`,
  `mem_strictProfileWindowSet_iff`, `disjoint_strictProfileWindowSet`,
  `strictProfileWindowSet_nonempty_of_lt`, `const_mem_strictProfileWindowSet_self`,
  `level_lastPool_of_mem_strictProfileWindowSet`, `paddedWindow_mem_strictProfileWindowSet_of_lt`,
  `paddedWindow_mem_strictProfileWindowSet_init`.
- **Strict profile & sojourn targets**:
  `strictLearningProfile`, `strictLearningProfileLift`, `effectiveLearningProfile`,
  `levelSojournTarget`, `profileExitTime_const_eq_inv_profileLift`,
  `profileExitTime_effectiveLearningProfile_eq`,
  `windowSingleEscapeProb_le_strictLearningProfile`,
  `windowBatchEscapeProb_le_strictLearningProfileLift`,
  `learningProfile_le_strictLearningProfile`.
- **Sharp non-monotone sojourn and exit-time bounds**: `strict_nm_sojourn_adaptive`,
  `strict_nm_sojourn`,
  `strict_nm_sojourn_init`, `strict_nm_exit`, `strict_nm_exit_le_windowLayeredBound`,
  `profileExitTime_strictLearningProfile_lt_inv_windowBatchEscapeProb`.
- **Strict composition-homogeneous exactness**:
  `IsStrictCompositionHomogeneous`, `strict_nm_exact_sojourn`, `strict_nm_exact`.
- **Strict shared profiles, realization, marginal depth, and level-adaptive dominance**:
  `HasStrictSharedProfile`,
  `profileExitTime_strictLearningProfile_eq_of_hasStrictSharedProfile`,
  `exists_strictSharedProfile_realizing`, `nm_margin_shared`, `levelAdaptiveKernel`,
  `levelAdaptivePathLaw`, `levelAdaptive_conv`, `levelAdaptive_nm_exit`,
  `levelAdaptive_dominates_fixed`, `levelAdaptive_strict_dominates_fixed`.
-/

public section

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2607_22211

/-! ### 1. Strict reachable window compositions and trajectory padding -/

section StrictProfileWindowSetAPI

variable {X : Type*} [Fintype X] [Nonempty X] {N : ℕ} [NeZero N]

lemma strictProfileWindowSet_def {m : ℕ} (φ : X → ℝ) (ε : ℝ) (k : Fin (numLevels φ))
    (j : ℕ) : strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j =
      {S : Fin m → Population X N | (∀ i : Fin m, m - j ≤ i.1 → level φ ε (S i) = k) ∧
        (∀ i : Fin m, i.1 < m - j → level φ ε (S i) < k)} := (rfl)

@[simp, grind =] lemma mem_strictProfileWindowSet_iff {m : ℕ} {φ : X → ℝ} {ε : ℝ}
    {k : Fin (numLevels φ)} {j : ℕ} {S : Fin m → Population X N} :
    S ∈ strictProfileWindowSet φ ε k j ↔ (∀ i : Fin m, m - j ≤ i.1 → level φ ε (S i) = k) ∧
      (∀ i : Fin m, i.1 < m - j → level φ ε (S i) < k) := Iff.rfl

/-- Distinct current-level counts `1 ≤ j₁, j₂ ≤ m` give disjoint `strictProfileWindowSet`s. -/
theorem disjoint_strictProfileWindowSet {m : ℕ} (φ : X → ℝ) (ε : ℝ) (k : Fin (numLevels φ))
    {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₁m : j₁ ≤ m) (hj₂ : 1 ≤ j₂) (hj₂m : j₂ ≤ m)
    (hne : j₁ ≠ j₂) : Disjoint (strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j₁)
      (strictProfileWindowSet φ ε k j₂) := by
  rw [Set.disjoint_left]; intro S hS₁ hS₂; rw [mem_strictProfileWindowSet_iff] at hS₁ hS₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · let idx : Fin m := ⟨m - j₂, Nat.sub_lt (lt_of_lt_of_le hj₂ hj₂m) hj₂⟩
    exact (hS₁.2 idx (by dsimp [idx]; omega)).ne (hS₂.1 idx (by dsimp [idx]; omega))
  · exact hne rfl
  · let idx : Fin m := ⟨m - j₁, Nat.sub_lt (lt_of_lt_of_le hj₁ hj₁m) hj₁⟩
    exact (hS₂.2 idx (by dsimp [idx]; omega)).ne (hS₁.1 idx (by dsimp [idx]; omega))

/-- Whenever level `k` is inhabited and some population has level strictly below `k`,
`strictProfileWindowSet φ ε k j` is nonempty for every `j`. -/
theorem strictProfileWindowSet_nonempty_of_lt {m : ℕ} (φ : X → ℝ) (ε : ℝ)
    (k : Fin (numLevels φ)) (j : ℕ) (hlt : ∃ P_lt : Population X N, level φ ε P_lt < k)
    (heq : ∃ P_eq : Population X N, level φ ε P_eq = k) :
    (strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j).Nonempty := by
  obtain ⟨P_lt, hP_lt⟩ := hlt; obtain ⟨P_eq, hP_eq⟩ := heq
  exact ⟨fun i : Fin m ↦ if m - j ≤ i.1 then P_eq else P_lt, mem_strictProfileWindowSet_iff.mpr
    ⟨fun i hi ↦ by simp [hi, hP_eq], fun i hi ↦ by simp [not_le.mpr hi, hP_lt]⟩⟩

/-- At `j = m`, any constant window `(fun _ ↦ P)` at level `k` belongs to
`strictProfileWindowSet φ ε k m`. -/
lemma const_mem_strictProfileWindowSet_self {m : ℕ} (φ : X → ℝ) (ε : ℝ) {k : Fin (numLevels φ)}
    {P : Population X N} (hP : level φ ε P = k) :
    (fun _ : Fin m ↦ P) ∈ strictProfileWindowSet φ ε k m :=
  mem_strictProfileWindowSet_iff.mpr ⟨fun _ _ ↦ hP, fun i hi ↦ absurd hi (by omega)⟩

/-- Every window in `strictProfileWindowSet φ ε k j` with `1 ≤ m` and `1 ≤ j` satisfies
`level φ ε (lastPool hm S) = k`. -/
lemma level_lastPool_of_mem_strictProfileWindowSet {m : ℕ} (hm : 1 ≤ m) {φ : X → ℝ} {ε : ℝ}
    {k : Fin (numLevels φ)} {j : ℕ} (hj : 1 ≤ j) {S : Fin m → Population X N}
    (hS : S ∈ strictProfileWindowSet φ ε k j) : level φ ε (lastPool hm S) = k :=
  level_lastPool_of_mem_profileWindowSet hm hj
    (strictProfileWindowSet_subset_profileWindowSet φ ε k j hS)

/-- Under monotone levels starting strictly below `k`, first entering `≥ k` at `t₀`, and remaining
at `k` at `t₀ + s`, the padded `m`-step window lies in
`strictProfileWindowSet φ ε k (min (s + 1) m)`. -/
theorem paddedWindow_mem_strictProfileWindowSet_of_lt {m : ℕ} (φ : X → ℝ) (ε : ℝ)
    (k : Fin (numLevels φ)) {p : ℕ → Population X N} {t₀ s : ℕ}
    (hmono : ∀ j ≤ t₀ + s, ∀ j' ≤ j, levelNat φ ε (p j') ≤ levelNat φ ε (p j))
    (h0 : levelNat φ ε (p 0) < k.1) (hfirst : ∀ u < t₀, levelNat φ ε (p u) < k.1)
    (ht₀ : k.1 ≤ levelNat φ ε (p t₀)) (hs : levelNat φ ε (p (t₀ + s)) = k.1) :
    paddedWindow m (fun i : Fin (t₀ + s + 1) ↦ p i.1) ∈
      strictProfileWindowSet φ ε k (min (s + 1) m) := by
  have ht0_pos : 0 < t₀ :=
    Nat.pos_of_ne_zero fun h ↦ by subst h; exact absurd ht₀ (not_le_of_gt h0)
  have hmem := (mem_profileWindowSet_iff.mp
    (paddedWindow_mem_profileWindowSet (m := m) φ ε k hmono ht₀ hs)).1
  refine mem_strictProfileWindowSet_iff.mpr ⟨hmem, fun i hi ↦ ?_⟩
  have his : s + 1 + i.1 < m := by
    rcases le_total (s + 1) m with hsm | hms
    · rw [min_eq_left hsm] at hi; omega
    · rw [min_eq_right hms] at hi; omega
  rw [paddedWindow_apply]; exact Fin.lt_def.mpr (hfirst ((t₀ + s + 1 + i.1) - m) (by omega))

/-- Under monotone levels starting at level `k` and remaining at `k` at time `s`, every entry of
`paddedWindow m (fun i : Fin (s + 1) ↦ p i.1)` has level `k`, so the window lies in
`strictProfileWindowSet φ ε k m`. -/
theorem paddedWindow_mem_strictProfileWindowSet_init {m : ℕ} (φ : X → ℝ) (ε : ℝ)
    (k : Fin (numLevels φ)) {p : ℕ → Population X N} {s : ℕ}
    (hmono : ∀ j ≤ s, ∀ j' ≤ j, levelNat φ ε (p j') ≤ levelNat φ ε (p j))
    (h0 : levelNat φ ε (p 0) = k.1) (hs : levelNat φ ε (p s) = k.1) :
    paddedWindow m (fun i : Fin (s + 1) ↦ p i.1) ∈ strictProfileWindowSet φ ε k m := by
  refine mem_strictProfileWindowSet_iff.mpr ⟨fun i _ ↦ Fin.ext ?_, fun i hi ↦ absurd hi (by omega)⟩
  have hhi_idx : (s + 1 + i.1) - m ≤ s := by omega
  rw [paddedWindow_apply]
  exact le_antisymm (hs ▸ hmono s le_rfl _ hhi_idx) (h0 ▸ hmono _ hhi_idx 0 (Nat.zero_le _))

end StrictProfileWindowSetAPI

/-! ### 2. Strict learning profile, effective level profile, and basic bounds -/

section LevelSojournTarget

variable {X : Type*} [Fintype X]

/-- Level-dependent sojourn target relative to initial level `k₀`: `1 / profileLift M (ρ k) m` at
the initial level `k = k₀`, and `profileExitTime (ρ k) M m` at levels `k ≠ k₀`. -/
noncomputable def levelSojournTarget {φ : X → ℝ} (k₀ : Fin (numLevels φ))
    (ρ : Fin (numLevels φ) → ℕ → ℝ) (M m : ℕ) (k : Fin (numLevels φ)) : ℝ :=
  if k = k₀ then 1 / profileLift M (ρ k) m else profileExitTime (ρ k) M m

lemma levelSojournTarget_def {φ : X → ℝ} (k₀ : Fin (numLevels φ)) (ρ : Fin (numLevels φ) → ℕ → ℝ)
    (M m : ℕ) (k : Fin (numLevels φ)) : levelSojournTarget k₀ ρ M m k =
      if k = k₀ then 1 / profileLift M (ρ k) m else profileExitTime (ρ k) M m := (rfl)

@[simp] lemma levelSojournTarget_apply {φ : X → ℝ} (k₀ : Fin (numLevels φ))
    (ρ : Fin (numLevels φ) → ℕ → ℝ) (M m : ℕ) (k : Fin (numLevels φ)) :
    levelSojournTarget k₀ ρ M m k =
      if k = k₀ then 1 / profileLift M (ρ k) m else profileExitTime (ρ k) M m := (rfl)

end LevelSojournTarget

/-- For a constant profile `fun _ ↦ c` with nonzero `M`-fold lift, `profileExitTime` equals
`1 / profileLift M (fun _ ↦ c) m`. -/
theorem profileExitTime_const_eq_inv_profileLift (c : ℝ) {M m : ℕ}
    (hb : profileLift M (fun _ ↦ c) m ≠ 0) :
    profileExitTime (fun _ ↦ c) M m = 1 / profileLift M (fun _ ↦ c) m := by
  let b : ℝ := profileLift M (fun _ ↦ c) m
  have hb' : b ≠ 0 := hb
  have hsurv : ∀ s : ℕ, profileSurvProd (fun _ ↦ c) M s = (1 - b) ^ s := fun s ↦ by
    rw [profileSurvProd_def]
    simp only [b, profileLift_def, Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right]
  have hgeom : (∑ s ∈ Finset.range (m - 1), (1 - b) ^ s) * (-b) = (1 - b) ^ (m - 1) - 1 := by
    simpa [sub_sub_cancel_left] using geom_sum_mul (1 - b) (m - 1)
  rw [profileExitTime_def]; simp_rw [hsurv]
  change (∑ s ∈ Finset.range (m - 1), (1 - b) ^ s) + (1 - b) ^ (m - 1) / b = 1 / b
  field_simp; linarith [hgeom]

section StrictLearningProfile

variable {X : Type*} [Fintype X] [Nonempty X] {N : ℕ} [NeZero N]

private lemma profileLift_bounds_of_pos {ρ : ℕ → ℝ} {M m : ℕ} (hM : 1 ≤ M)
    (hpos : 0 < ρ m) (hle : ρ m ≤ 1) : 0 < profileLift M ρ m ∧ profileLift M ρ m ≤ 1 := by
  rw [profileLift_def]
  exact ⟨sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hle) (sub_lt_self 1 hpos) (Nat.ne_of_gt hM)),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hle) M)⟩

private lemma one_sub_profileLift_nonneg {ρ : ℕ → ℝ} {M j : ℕ} (hle : ρ j ≤ 1) :
    0 ≤ 1 - profileLift M ρ j := by
  rw [profileLift_def, sub_sub_cancel]; exact pow_nonneg (sub_nonneg.mpr hle) M

private lemma summable_profileSurvProd_min {ρ : ℕ → ℝ} {M m : ℕ} (hm : 1 ≤ m)
    (hpos : 0 < profileLift M ρ m) (hle : profileLift M ρ m ≤ 1) :
    Summable (fun s : ℕ ↦ ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) := by
  have heq : (fun s : ℕ ↦ ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) =
      fun s ↦ ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min i (m - 1) + 1)) := by
    ext s; exact Finset.prod_congr rfl fun i _ ↦ by congr 2; omega
  rw [heq]
  exact summable_satSojournSeries (p := fun j ↦ profileLift M ρ (j + 1)) (m := m - 1)
    (by simpa [Nat.sub_add_cancel hm] using hpos) (by simpa [Nat.sub_add_cancel hm] using hle)

/-- Strict level-$k$ learning profile
$\rho_k^{\mathrm{strict}}(j) = \inf_{S \in \mathcal{W}_k^{\mathrm{strict}}(j)}
G(S)(A_k^+ \mid Q_m)$. -/
noncomputable def strictLearningProfile {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) (j : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ S ∈ strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j,
    r = pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k)}

lemma strictLearningProfile_def {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) (j : ℕ) :
    strictLearningProfile hm φ ε G k j = sInf {r : ℝ | ∃ S ∈ strictProfileWindowSet (X := X)
      (N := N) (m := m) φ ε k j, r = pmfSetProb (genKernelToPMF (G S) (lastPool hm S))
      (escapeSet φ k)} := (rfl)

/-- $M$-fold batch escape lift of `strictLearningProfile`. -/
noncomputable def strictLearningProfileLift {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ) (k : Fin (numLevels φ))
    (j : ℕ) : ℝ := profileLift M (strictLearningProfile hm φ ε G k) j

lemma strictLearningProfileLift_def {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ) (k : Fin (numLevels φ)) (j : ℕ) :
    strictLearningProfileLift hm φ ε G M k j = profileLift M (strictLearningProfile hm φ ε G k) j :=
  (rfl)

/-- Effective level-$k$ profile starting from `P₀`: constant `strictLearningProfile ... k m` at
the initial level `k = level φ ε P₀`, and `strictLearningProfile ... k j` at `k > level φ ε P₀`.
-/
noncomputable def effectiveLearningProfile {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (k : Fin (numLevels φ)) (j : ℕ) : ℝ :=
  if k = level φ ε P₀ then strictLearningProfile hm φ ε G k m
  else strictLearningProfile hm φ ε G k j

lemma effectiveLearningProfile_def {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) :
    effectiveLearningProfile hm φ ε P₀ G k = fun j ↦
      if k = level φ ε P₀ then strictLearningProfile hm φ ε G k m
      else strictLearningProfile hm φ ε G k j := (rfl)

@[simp] lemma effectiveLearningProfile_apply {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (k : Fin (numLevels φ)) (j : ℕ) :
    effectiveLearningProfile hm φ ε P₀ G k j = if k = level φ ε P₀ then
      strictLearningProfile hm φ ε G k m else strictLearningProfile hm φ ε G k j := (rfl)

lemma strictLearningProfile_nonneg {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) (j : ℕ) :
    0 ≤ strictLearningProfile hm φ ε G k j :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ pmfSetProb_nonneg _ _

lemma strictLearningProfile_le_pmfSetProb {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) {j : ℕ}
    {S : Fin m → Population X N} (hS : S ∈ strictProfileWindowSet φ ε k j) :
    strictLearningProfile hm φ ε G k j ≤
      pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k) :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ pmfSetProb_nonneg _ _⟩ ⟨S, hS, rfl⟩

lemma strictLearningProfile_le_one {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) (j : ℕ) :
    strictLearningProfile hm φ ε G k j ≤ 1 := by
  by_cases hne : (strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j).Nonempty
  · obtain ⟨S, hS⟩ := hne
    exact (strictLearningProfile_le_pmfSetProb hm φ ε G k hS).trans (pmfSetProb_le_one _ _)
  · have hEmpty : {r : ℝ | ∃ S ∈ strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j,
        r = pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k)} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun S hS _ ↦ hne ⟨S, hS⟩
    rw [strictLearningProfile_def, hEmpty, Real.sInf_empty]; norm_num

/-- For every inhabited `strictProfileWindowSet`, uniform positivity `α` gives
`α * |A_k^+| ≤ strictLearningProfile hm φ ε G k j`. -/
theorem mul_ncard_le_strictLearningProfile {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) {α : ℝ}
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)} {j : ℕ}
    (hne : (strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j).Nonempty) :
    α * (Set.ncard (escapeSet φ k) : ℝ) ≤ strictLearningProfile hm φ ε G k j := by
  obtain ⟨S₀, hS₀⟩ := hne; rw [strictLearningProfile_def]
  refine le_csInf ⟨pmfSetProb (genKernelToPMF (G S₀) (lastPool hm S₀)) (escapeSet φ k),
    S₀, hS₀, rfl⟩ fun _ ⟨S, _, hr⟩ ↦ hr ▸
      mul_ncard_le_pmfSetProb ((hasWindowUniformPositivity_iff hm).mp hpos S) (escapeSet φ k)

/-- Strict positivity `0 < strictLearningProfile hm φ ε G k j` for transient `k < K(ε)` with
nonempty `strictProfileWindowSet`. -/
theorem strictLearningProfile_pos {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (G : (Fin m → Population X N) → GenKernelSpace X N) {α : ℝ}
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    {j : ℕ} (hne : (strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j).Nonempty) :
    0 < strictLearningProfile hm φ ε G k j := by
  obtain ⟨x, hx⟩ := targetSet_nonempty φ hε; rw [mem_targetSet_iff] at hx
  have hncard : 0 < Set.ncard (escapeSet φ k) := (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨x, by rw [mem_escapeSet_iff]; exact ((lt_targetLevel_iff φ hε).mp hkt).trans_le hx⟩
  obtain ⟨S₀, hS₀⟩ := hne
  exact (mul_pos ((hasWindowUniformPositivity_iff hm).mp hpos S₀).pos
    (Nat.cast_pos.mpr hncard)).trans_le (mul_ncard_le_strictLearningProfile hm φ ε G hpos ⟨S₀, hS₀⟩)

/-- Worst-case `windowSingleEscapeProb hm φ ε G k` bounds `strictLearningProfile hm φ ε G k j`
from below whenever `1 ≤ j` and `strictProfileWindowSet` is nonempty. -/
theorem windowSingleEscapeProb_le_strictLearningProfile {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) {k : Fin (numLevels φ)} {j : ℕ}
    (hj : 1 ≤ j) (hne : (strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j).Nonempty) :
    windowSingleEscapeProb hm φ ε G k ≤ strictLearningProfile hm φ ε G k j := by
  obtain ⟨S₀, hS₀⟩ := hne; rw [strictLearningProfile_def]
  refine le_csInf ⟨pmfSetProb (genKernelToPMF (G S₀) (lastPool hm S₀)) (escapeSet φ k),
    S₀, hS₀, rfl⟩ fun _ ⟨S, hS, hr⟩ ↦ hr ▸ windowSingleEscapeProb_le_pmfSetProb hm φ ε G k
      (level_lastPool_of_mem_strictProfileWindowSet hm hj hS)

/-- Batch escape comparison `windowBatchEscapeProb ≤ strictLearningProfileLift`. -/
theorem windowBatchEscapeProb_le_strictLearningProfileLift {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ)
    (ε : ℝ) (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ) {k : Fin (numLevels φ)}
    {j : ℕ} (hj : 1 ≤ j)
    (hne : (strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j).Nonempty) :
    windowBatchEscapeProb hm φ ε G M k ≤ strictLearningProfileLift hm φ ε G M k j := by
  rw [windowBatchEscapeProb_def, strictLearningProfileLift_def, profileLift_def,
    ← batchEscapeProb_def]
  exact batchEscapeProb_mono (windowSingleEscapeProb_le_strictLearningProfile hm φ ε G hj hne)
    (strictLearningProfile_le_one hm φ ε G k j) M

/-- The strict profile is never smaller than the literal profile whenever `strictProfileWindowSet`
is nonempty. -/
theorem learningProfile_le_strictLearningProfile {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) (j : ℕ)
    (hne : (strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j).Nonempty) :
    learningProfile hm φ ε G k j ≤ strictLearningProfile hm φ ε G k j := by
  obtain ⟨S₀, hS₀⟩ := hne; rw [strictLearningProfile_def]
  refine le_csInf ⟨pmfSetProb (genKernelToPMF (G S₀) (lastPool hm S₀)) (escapeSet φ k),
    S₀, hS₀, rfl⟩ fun _ ⟨S, hS, hr⟩ ↦ hr ▸ learningProfile_le_pmfSetProb hm φ ε G k
      (strictProfileWindowSet_subset_profileWindowSet φ ε k j hS)

/-- When `0 < strictLearningProfile hm φ ε G k m`, `1 ≤ m`, and `1 ≤ M`, `profileExitTime` of
`effectiveLearningProfile hm φ ε P₀ G k` equals `levelSojournTarget`. -/
theorem profileExitTime_effectiveLearningProfile_eq {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N) {M : ℕ}
    (hM : 1 ≤ M) (k : Fin (numLevels φ)) (hk_pos : 0 < strictLearningProfile hm φ ε G k m) :
    profileExitTime (effectiveLearningProfile hm φ ε P₀ G k) M m =
      levelSojournTarget (level φ ε P₀) (strictLearningProfile hm φ ε G) M m k := by
  by_cases hk0 : k = level φ ε P₀
  · subst hk0; simp only [levelSojournTarget_apply, ↓reduceIte]
    have heff : effectiveLearningProfile hm φ ε P₀ G (level φ ε P₀) =
        fun _ ↦ strictLearningProfile hm φ ε G (level φ ε P₀) m := by ext j; simp
    have hlift := (profileLift_bounds_of_pos hM hk_pos
      (strictLearningProfile_le_one hm φ ε G (level φ ε P₀) m)).1
    rw [heff, profileExitTime_const_eq_inv_profileLift _ hlift.ne']; rfl
  · simp only [levelSojournTarget_apply, hk0, ↓reduceIte]
    rw [show effectiveLearningProfile hm φ ε P₀ G k = strictLearningProfile hm φ ε G k by
      ext j; simp [hk0]]

end StrictLearningProfile

/-! ### 3. Sharp non-monotone sojourn and exit-time bounds -/

section StrictNonMonotoneExitTime

variable {X : Type*} [Fintype X] [Nonempty X] {N M : ℕ} [NeZero N]

private lemma paddedWindow_mem_effective_strictProfileWindowSet {m : ℕ} (φ : X → ℝ) (ε : ℝ)
    (P₀ : Population X N) {k : Fin (numLevels φ)} (hk0 : level φ ε P₀ ≤ k)
    {t₀ s : ℕ} {ω : ℕ → Population X N} (h0 : ω 0 = P₀)
    (hpre : ∀ j ≤ t₀ + s, ∀ j' ≤ j, levelNat φ ε (ω j') ≤ levelNat φ ε (ω j))
    (hhit : levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω = (t₀ : WithTop ℕ))
    (hs : levelNat φ ε (ω (t₀ + s)) = k.1) :
    paddedWindow m (fun i : Fin (t₀ + s + 1) ↦ ω i.1) ∈
      strictProfileWindowSet φ ε k (if k = level φ ε P₀ then m else min (s + 1) m) := by
  have hlt₀ : k.1 ≤ levelNat φ ε (ω t₀) := by
    have hle : levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω ≤ WithTop.some t₀ :=
      hhit ▸ (WithTop.coe_natCast t₀).le
    rw [levelHittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
    obtain ⟨j, ⟨_, hjt⟩, hj⟩ := hle
    exact (Set.mem_Ici.mp hj).trans (hpre t₀ (Nat.le_add_right t₀ s) j hjt)
  by_cases hk_eq : k = level φ ε P₀
  · subst hk_eq; simp only [↓reduceIte]
    have h0_eq : levelNat φ ε (ω 0) = (level φ ε P₀).1 := by rw [h0, levelNat_def]
    have ht0_le : levelHittingTime φ ε (fun t ω ↦ ω t) (level φ ε P₀).1 ω ≤ (0 : WithTop ℕ) := by
      rw [levelHittingTime_apply]
      exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le 0) (Set.mem_Ici.mpr h0_eq.symm.le)
    rw [hhit] at ht0_le
    obtain rfl : t₀ = 0 := Nat.eq_zero_of_le_zero (WithTop.coe_le_coe.mp ht0_le)
    exact paddedWindow_mem_strictProfileWindowSet_init (m := m) φ ε (level φ ε P₀) (p := ω)
      (by simpa using hpre) h0_eq (by simpa using hs)
  · simp only [hk_eq, ↓reduceIte]
    have h0_lt : levelNat φ ε (ω 0) < k.1 := by
      rw [h0, levelNat_def]; exact Fin.lt_def.mp (lt_of_le_of_ne hk0 (Ne.symm hk_eq))
    have hfirst : ∀ u < t₀, levelNat φ ε (ω u) < k.1 := fun u hu ↦ by
      have hlt_wt : (u : WithTop ℕ) < levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω := by
        rw [hhit, ← WithTop.coe_natCast u]; exact WithTop.coe_lt_coe.mpr hu
      simpa [Set.mem_Ici, not_le] using
        MeasureTheory.notMem_of_lt_hittingAfter hlt_wt (Nat.zero_le u)
    exact paddedWindow_mem_strictProfileWindowSet_of_lt (m := m) φ ε k (p := ω)
      hpre h0_lt hfirst hlt₀ hs

private lemma ae_prefix_mono_and_init (φ : X → ℝ) (ε : ℝ) (P₀ : Population X N)
    {μ : Measure (ℕ → Population X N)} (hae_init : ∀ᵐ ω ∂μ, ω 0 = P₀)
    (hae_mono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (ω t))) (t : ℕ) :
    MeasurableSet[Filtration.piLE t] ({ω : ℕ → Population X N | ∀ j ≤ t, ∀ j' ≤ j,
        levelNat φ ε (ω j') ≤ levelNat φ ε (ω j)} ∩
        (fun ω : ℕ → Population X N ↦ ω 0) ⁻¹' {P₀}) ∧
    ∀ᵐ ω ∂μ, ω ∈ ({ω : ℕ → Population X N | ∀ j ≤ t, ∀ j' ≤ j,
        levelNat φ ε (ω j') ≤ levelNat φ ε (ω j)} ∩
        (fun ω : ℕ → Population X N ↦ ω 0) ⁻¹' {P₀}) := by
  have hPinit : MeasurableSet[Filtration.piLE t] ((fun ω : ℕ → Population X N ↦ ω 0) ⁻¹' {P₀}) :=
    ((Filtration.adapted_piLE 0).mono (Filtration.piLE.mono (Nat.zero_le _)) le_rfl)
      (MeasurableSet.of_discrete (s := {P₀}))
  refine ⟨(prefix_mono_set_measurable (t := t) φ ε).inter hPinit, ?_⟩
  filter_upwards [hae_mono, hae_init] with ω hω h0; exact ⟨fun j _ j' hj' ↦ hω hj', h0⟩

private lemma effectiveLearningProfile_lift_bounds_and_summable {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ)
    (ε : ℝ) {M : ℕ} (hM : 1 ≤ M) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ))
    (hk_pos : 0 < strictLearningProfile hm φ ε G k m) :
    let ρ := effectiveLearningProfile hm φ ε P₀ G k
    (∀ s : ℕ, 0 ≤ profileLift M ρ (min (s + 1) m) ∧ profileLift M ρ (min (s + 1) m) ≤ 1) ∧
      0 < profileLift M ρ m ∧ profileLift M ρ m ≤ 1 ∧
      Summable (fun s : ℕ ↦ ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) := by
  intro ρ
  have hb : ∀ j : ℕ, 0 ≤ ρ j ∧ ρ j ≤ 1 := fun j ↦ by
    dsimp [ρ, effectiveLearningProfile]; split_ifs
    · exact ⟨strictLearningProfile_nonneg .., strictLearningProfile_le_one ..⟩
    · exact ⟨strictLearningProfile_nonneg .., strictLearningProfile_le_one ..⟩
  have hρm : ρ m = strictLearningProfile hm φ ε G k m := by
    dsimp [ρ, effectiveLearningProfile]; split_ifs <;> rfl
  obtain ⟨hrm_pos, hrm_le⟩ := profileLift_bounds_of_pos hM (hρm ▸ hk_pos) (hb m).2
  refine ⟨fun s ↦ ?_, hrm_pos, hrm_le, summable_profileSurvProd_min hm hrm_pos hrm_le⟩
  rw [profileLift_def]; obtain ⟨h0, h1⟩ := hb (min (s + 1) m)
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h1) (by linarith)),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr h1) M)⟩

private def StrictWindowSojournDomination (μ : Measure (ℕ → Population X N)) (φ : X → ℝ) (ε : ℝ)
    (k : ℕ) (ρ : ℕ → ℝ) (M m : ℕ) : Prop :=
  (∀ s : ℕ, μ.real {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k ω} ≤
      ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) ∧
    (∀ᵐ ω ∂μ, levelSojourn φ ε (fun t ω ↦ ω t) k ω < ⊤) ∧
    Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k ω).toNat : ℝ)) μ ∧
    (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k ω).toNat : ℝ) ∂μ ≤ profileExitTime ρ M m)

private theorem adaptivePathLaw_strict_window_sojourn_le [DecidableEq X] (φ : X → ℝ) (ε : ℝ)
    (hM : 1 ≤ M) (P₀ : Population X N)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    {m : ℕ} (hm : 1 ≤ m) (G : (Fin m → Population X N) → GenKernelSpace X N)
    {k : Fin (numLevels φ)} (hk0 : level φ ε P₀ ≤ k) (hkt : k < targetLevel φ ε)
    (hk_pos : 0 < strictLearningProfile hm φ ε G k m)
    (hF_k : ∀ (t : ℕ) (h : Fin (t + 1) → Population X N), level φ ε (h (Fin.last t)) = k →
      F t h (h (Fin.last t)) = genKernelToPMF (G (paddedWindow m h)) (h (Fin.last t))) :
    StrictWindowSojournDomination (adaptivePathLaw (Measure.dirac P₀) F M sel) φ ε k.1
      (effectiveLearningProfile hm φ ε P₀ G k) M m := by
  let μ := adaptivePathLaw (Measure.dirac P₀) F M sel
  let ρ := effectiveLearningProfile hm φ ε P₀ G k
  have hae_init := ae_init_of_adaptivePathLaw P₀ F sel
  have hae_mono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (ω t)) :=
    (monotone_level_and_absorbing_adaptivePathLaw φ ε (Measure.dirac P₀) F sel hsel).mono
      fun _ h ↦ h.1
  obtain ⟨hr_bnds, hrm_pos, hrm_le, hsum⟩ :=
    effectiveLearningProfile_lift_bounds_and_summable hm φ ε hM P₀ G k hk_pos
  have hstep : ∀ (t₀ s : ℕ) (B : Set (ℕ → Population X N)),
      MeasurableSet[Filtration.piLE (t₀ + s)] B →
      B ⊆ {ω | levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω = (t₀ : WithTop ℕ) ∧
        levelNat φ ε (ω (t₀ + s)) = k.1} →
      μ.real (B ∩ {ω | levelNat φ ε (ω (t₀ + s + 1)) ≤ k.1}) ≤
        (1 - profileLift M ρ (min (s + 1) m)) * μ.real B := by
    intro t₀ s B hB hBsub
    obtain ⟨hPI, hae_pre⟩ := ae_prefix_mono_and_init φ ε P₀ hae_init hae_mono (t₀ + s)
    let Pre := {ω : ℕ → Population X N | ∀ j ≤ t₀ + s, ∀ j' ≤ j,
      levelNat φ ε (ω j') ≤ levelNat φ ε (ω j)} ∩ (fun ω : ℕ → Population X N ↦ ω 0) ⁻¹' {P₀}
    let B' := B ∩ Pre
    have hB_eq : μ.real B = μ.real B' := congrArg ENNReal.toReal <| measure_congr <|
      hae_pre.mono fun ω hω ↦ ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
    have hinter_eq : μ.real (B ∩ {ω | levelNat φ ε (ω (t₀ + s + 1)) ≤ k.1}) =
        μ.real (B' ∩ (fun ω : ℕ → Population X N ↦ ω (t₀ + s + 1)) ⁻¹'
          {P' : Population X N | levelNat φ ε P' ≤ k.1}) :=
      congrArg ENNReal.toReal <| measure_congr <| hae_pre.mono fun ω hω ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hω⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩⟩
    rw [hinter_eq, hB_eq]
    refine adaptivePathLaw_inter_succ_le_real (Measure.dirac P₀) F sel (t₀ + s) (hB.inter hPI)
      {P' : Population X N | levelNat φ ε P' ≤ k.1} (sub_nonneg.mpr (hr_bnds s).2) fun ω hω ↦ ?_
    have hBω := hBsub hω.1
    have hmemW := paddedWindow_mem_effective_strictProfileWindowSet (m := m) φ ε P₀ hk0
      hω.2.2 hω.2.1 hBω.1 hBω.2
    have hlast : lastPool hm (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ ω i.1) = ω (t₀ + s) := by
      simpa [Fin.last] using lastPool_paddedWindow hm (fun i : Fin (t₀ + s + 1) ↦ ω i.1)
    have hρ_le : ρ (min (s + 1) m) ≤ pmfSetProb (genKernelToPMF
        (G (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ ω i.1)) (ω (t₀ + s))) (escapeSet φ k) := by
      have hle := strictLearningProfile_le_pmfSetProb hm φ ε G k hmemW; rw [hlast] at hle
      by_cases hk_eq : k = level φ ε P₀ <;> simpa [ρ, effectiveLearningProfile, hk_eq] using hle
    have hF_eq : F (t₀ + s) (fun i ↦ ω i.1) (ω (t₀ + s)) = genKernelToPMF
        (G (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ ω i.1)) (ω (t₀ + s)) := by
      simpa [Fin.last] using hF_k (t₀ + s) (fun i ↦ ω i.1) (Fin.ext hBω.2)
    have hc : {P' : Population X N | levelNat φ ε P' ≤ k.1} =
        {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'}ᶜ := by ext P'; simp
    have hstep_ge := stepPMF_toMeasure_level_ge_succ φ ε M sel (ω (t₀ + s))
      (hsel (ω (t₀ + s))) (F (t₀ + s) (fun i ↦ ω i.1) (ω (t₀ + s))) hkt
    have hbatch_le : profileLift M ρ (min (s + 1) m) ≤
        batchEscapeProb (pmfSetProb (F (t₀ + s) (fun i ↦ ω i.1) (ω (t₀ + s))) (escapeSet φ k))
          M := by
      rw [profileLift_def, ← batchEscapeProb_def, hF_eq]
      exact batchEscapeProb_mono hρ_le (pmfSetProb_le_one _ _) M
    rw [hc, measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ,
      ENNReal.ofReal_sub 1 (hr_bnds s).1, ENNReal.ofReal_one]
    exact tsub_le_tsub_left ((ENNReal.ofReal_le_ofReal hbatch_le).trans hstep_ge) 1
  obtain ⟨htail, hae, hint, hint_le⟩ := inhomogeneous_sojourn_le μ Filtration.piLE φ ε
    (fun t ω ↦ ω t) Filtration.adapted_piLE k.1 hae_mono
    (fun s ↦ profileLift M ρ (min (s + 1) m)) hr_bnds hsum hstep
  rw [← profileExitTime_eq_tsum hm hrm_pos hrm_le] at hint_le
  exact ⟨htail, hae, hint, hint_le⟩

private lemma strictLearningProfile_pos_m_of_uniformFloor {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ)
    {ε α : ℝ} (hε : 0 ≤ ε) (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)} (hk0 : level φ ε P₀ ≤ k)
    (hkt : k < targetLevel φ ε) : 0 < strictLearningProfile hm φ ε G k m := by
  obtain ⟨P, hP⟩ := exists_population_at_level_of_le φ ε hk0 hkt.le
  exact strictLearningProfile_pos hm φ hε G hpos hkt
    ⟨fun _ ↦ P, const_mem_strictProfileWindowSet_self φ ε hP⟩

/-- Sharp levelwise inhomogeneous sojourn domination for any `m`-step adaptive law starting from
`P₀`, matching `effectiveLearningProfile hm φ ε P₀ G k`. -/
theorem strict_nm_sojourn_adaptive [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ}
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)} (hk0 : level φ ε P₀ ≤ k)
    (hkt : k < targetLevel φ ε) :
    let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
      fun _ h ↦ genKernelToPMF (G (paddedWindow m h))
    let μ := adaptivePathLaw (Measure.dirac P₀) F M sel
    let ρ := effectiveLearningProfile hm φ ε P₀ G k
    (∀ s : ℕ, μ.real {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} ≤
        ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) ∧
      (∀ᵐ ω ∂μ, levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω < ⊤) ∧
      Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)) μ ∧
      (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ) ∂μ ≤ profileExitTime ρ M m) :=
  adaptivePathLaw_strict_window_sojourn_le φ ε hM P₀ _ sel hsel hm G hk0 hkt
    (strictLearningProfile_pos_m_of_uniformFloor hm φ hε P₀ G hpos hk0 hkt) fun _ _ _ ↦ rfl

/-- Sharp inhomogeneous sojourn domination on `windowPathLaw hm (Measure.dirac P₀) G M sel`. -/
theorem strict_nm_sojourn [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ}
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)} (hk0 : level φ ε P₀ ≤ k)
    (hkt : k < targetLevel φ ε) :
    let μ := windowPathLaw hm (Measure.dirac P₀) G M sel
    let ρ := effectiveLearningProfile hm φ ε P₀ G k
    (∀ s : ℕ, μ.real {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} ≤
        ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) ∧
      (∀ᵐ ω ∂μ, levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω < ⊤) ∧
      Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)) μ ∧
      (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ) ∂μ ≤ profileExitTime ρ M m) := by
  dsimp only; rw [windowPathLaw_def]
  exact strict_nm_sojourn_adaptive hm φ hε hM P₀ G sel hsel hpos hk0 hkt

/-- Specialization of `strict_nm_sojourn` at the initial level `k = level φ ε P₀`: constant
rate `strictLearningProfile hm φ ε G k m` and geometric expectation bound
`1 / profileLift M (strictLearningProfile hm φ ε G k) m`. -/
theorem strict_nm_sojourn_init [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ}
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : HasWindowUniformPositivity hm α G) (hkt : level φ ε P₀ < targetLevel φ ε) :
    let μ := windowPathLaw hm (Measure.dirac P₀) G M sel
    let ρ := strictLearningProfile hm φ ε G (level φ ε P₀)
    (∀ s : ℕ, μ.real {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) (levelNat φ ε P₀) ω} ≤
        (1 - profileLift M ρ m) ^ s) ∧
      (∀ᵐ ω ∂μ, levelSojourn φ ε (fun t ω ↦ ω t) (levelNat φ ε P₀) ω < ⊤) ∧
      Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) (levelNat φ ε P₀) ω).toNat : ℝ)) μ ∧
      (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) (levelNat φ ε P₀) ω).toNat : ℝ) ∂μ ≤
        1 / profileLift M ρ m) := by
  obtain ⟨htail, hae, hint, hle⟩ := strict_nm_sojourn hm φ hε hM P₀ G sel hsel hpos le_rfl hkt
  have heq : effectiveLearningProfile hm φ ε P₀ G (level φ ε P₀) =
      fun _ ↦ strictLearningProfile hm φ ε G (level φ ε P₀) m := by ext j; simp
  have hTarget := profileExitTime_effectiveLearningProfile_eq hm φ ε P₀ G hM (level φ ε P₀)
    (strictLearningProfile_pos_m_of_uniformFloor hm φ hε P₀ G hpos le_rfl hkt)
  simp only [levelSojournTarget_apply, ↓reduceIte] at hTarget
  refine ⟨fun s ↦ ?_, hae, hint, hle.trans_eq hTarget⟩
  simpa [← levelNat_def, heq, profileLift_def] using htail s

/-- Sharp non-monotone layered exit-time theorem (`\label{thm:nm-exit}`, repaired strict
profile): under elitism and uniform positivity,
$\mathbb{E}[\tau_\varepsilon \mid P_0] \le \sum_{k=\ell(P_0)}^{K(\varepsilon)-1}
\mathrm{levelSojournTarget}(k_0, \rho^{\mathrm{strict}}, M, m, k)$. -/
theorem strict_nm_exit [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : HasWindowUniformPositivity hm α G) :
    let μ := windowPathLaw hm (Measure.dirac P₀) G M sel
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ) ∂μ ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        levelSojournTarget (level φ ε P₀) (strictLearningProfile hm φ ε G) M m k := by
  dsimp only
  have hae_fin := (window_conv hm φ hε hM (Measure.dirac P₀) G sel hsel hpos).2.2.2.1
  have hper : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ))
        (windowPathLaw hm (Measure.dirac P₀) G M sel) ∧
      (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)
          ∂(windowPathLaw hm (Measure.dirac P₀) G M sel) ≤
        levelSojournTarget (level φ ε P₀) (strictLearningProfile hm φ ε G) M m k) := by
    intro k hk; rw [Finset.mem_Ico] at hk
    obtain ⟨_, _, hint_k, hle_k⟩ := strict_nm_sojourn hm φ hε hM P₀ G sel hsel hpos hk.1 hk.2
    exact ⟨hint_k, hle_k.trans_eq (profileExitTime_effectiveLearningProfile_eq hm φ ε P₀ G hM k
      (strictLearningProfile_pos_m_of_uniformFloor hm φ hε P₀ G hpos hk.1 hk.2))⟩
  rw [windowPathLaw_def, adaptivePathLaw_hittingTime_integral_eq_sum_sojourn φ ε P₀ _ sel hsel
    (by simpa [windowPathLaw_def] using hae_fin) fun k hk ↦ by
      simpa [windowPathLaw_def] using (hper k hk).1]
  exact Finset.sum_le_sum fun k hk ↦ by simpa [windowPathLaw_def] using (hper k hk).2

/-- The sharp strict-profile bound is at least as tight as the literal `learningProfile` bound
at every transient level. -/
theorem strict_nm_exit_le_learningProfile_sum {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ}
    (hε : 0 ≤ ε) {M : ℕ} (hM : 1 ≤ M) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (hpos : HasWindowUniformPositivity hm α G) :
    ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        levelSojournTarget (level φ ε P₀) (strictLearningProfile hm φ ε G) M m k ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        profileExitTime (learningProfile hm φ ε G k) M m := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  obtain ⟨P, hP⟩ := exists_population_at_level_of_le φ ε hk.1 hk.2.le
  have hρ_le1 : ∀ j : ℕ, learningProfile hm φ ε G k j ≤ 1 :=
    fun j ↦ learningProfile_le_one hm φ ε G k j ⟨P, hP⟩
  obtain ⟨hrm_pos, hrm_le⟩ := profileLift_bounds_of_pos hM
    (learningProfile_pos hm φ hε G hpos hk.2 ⟨P, hP⟩ m) (hρ_le1 m)
  have hsum_L := summable_profileSurvProd_min hm hrm_pos hrm_le
  by_cases hk0 : k = level φ ε P₀
  · subst hk0; simp only [levelSojournTarget_apply, ↓reduceIte]
    have hle_lift : profileLift M (learningProfile hm φ ε G (level φ ε P₀)) m ≤
        profileLift M (strictLearningProfile hm φ ε G (level φ ε P₀)) m := by
      rw [profileLift_def, profileLift_def, ← batchEscapeProb_def, ← batchEscapeProb_def]
      exact batchEscapeProb_mono (learningProfile_le_strictLearningProfile hm φ ε G _ m
        ⟨fun _ ↦ P, const_mem_strictProfileWindowSet_self φ ε hP⟩)
        (strictLearningProfile_le_one hm φ ε G _ m) M
    have hsum_G : Summable (fun s : ℕ ↦
        (1 - profileLift M (learningProfile hm φ ε G (level φ ε P₀)) m) ^ s) :=
      summable_geometric_of_lt_one (sub_nonneg.mpr hrm_le) (by linarith)
    refine (one_div_le_one_div_of_le hrm_pos hle_lift).trans ?_
    rw [profileExitTime_eq_tsum hm hrm_pos hrm_le, ← (by
      rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hrm_le) (by linarith), sub_sub_cancel, one_div] :
      (∑' s : ℕ, (1 - profileLift M (learningProfile hm φ ε G (level φ ε P₀)) m) ^ s) =
        1 / profileLift M (learningProfile hm φ ε G (level φ ε P₀)) m)]
    refine hsum_G.tsum_le_tsum (fun s ↦ ?_) hsum_L
    rw [show (1 - profileLift M (learningProfile hm φ ε G (level φ ε P₀)) m) ^ s =
        ∏ _i ∈ Finset.range s,
          (1 - profileLift M (learningProfile hm φ ε G (level φ ε P₀)) m) by simp]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hrm_le) fun i _ ↦ sub_le_sub_left ?_ 1
    rw [profileLift_def, profileLift_def, ← batchEscapeProb_def, ← batchEscapeProb_def]
    exact batchEscapeProb_mono (learningProfile_mono_in_j hm φ ε G ⟨P, hP⟩ (Nat.min_le_right _ _))
      (hρ_le1 m) M
  · simp only [levelSojournTarget_apply, hk0, ↓reduceIte]
    have hlt : ∃ P_lt : Population X N, level φ ε P_lt < k :=
      ⟨P₀, lt_of_le_of_ne hk.1 (Ne.symm hk0)⟩
    obtain ⟨hsm_pos, hsm_le⟩ := profileLift_bounds_of_pos hM
      (strictLearningProfile_pos hm φ hε G hpos hk.2
        ⟨fun _ ↦ P, const_mem_strictProfileWindowSet_self φ ε hP⟩)
      (strictLearningProfile_le_one hm φ ε G k m)
    rw [profileExitTime_eq_tsum hm hsm_pos hsm_le, profileExitTime_eq_tsum hm hrm_pos hrm_le]
    refine (summable_profileSurvProd_min hm hsm_pos hsm_le).tsum_le_tsum (fun s ↦
      Finset.prod_le_prod₀
        (fun i _ ↦ one_sub_profileLift_nonneg (strictLearningProfile_le_one hm φ ε G k _))
        fun i _ ↦ sub_le_sub_left ?_ 1) hsum_L
    rw [profileLift_def, profileLift_def, ← batchEscapeProb_def, ← batchEscapeProb_def]
    exact batchEscapeProb_mono (learningProfile_le_strictLearningProfile hm φ ε G k _
      (strictProfileWindowSet_nonempty_of_lt φ ε k _ hlt ⟨P, hP⟩))
      (strictLearningProfile_le_one hm φ ε G k _) M

/-- The sharp strict-profile layered bound is never weaker than the worst-case window layered
bound. -/
theorem strict_nm_exit_le_windowLayeredBound {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ}
    (hε : 0 ≤ ε) {M : ℕ} (hM : 1 ≤ M) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (hpos : HasWindowUniformPositivity hm α G) :
    ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        levelSojournTarget (level φ ε P₀) (strictLearningProfile hm φ ε G) M m k ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb hm φ ε G M k :=
  (strict_nm_exit_le_learningProfile_sum hm φ hε hM P₀ G hpos).trans
    (nm_exit_le_windowLayeredBound hm φ hε hM P₀ G hpos)

/-- Strict tightness: whenever `1 ≤ M`, level `k < K(ε)` is reachable
from a strictly lower level (`∃ P_lt, level φ ε P_lt < k`), and `strictLearningProfile hm φ ε G k`
is non-constant on `1 ≤ j ≤ m`, we have strict inequality `T_k^{\mathrm{strict}}(m) < 1 / p_k^m`.
-/
theorem profileExitTime_strictLearningProfile_lt_inv_windowBatchEscapeProb {m : ℕ} (hm : 1 ≤ m)
    (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 1 ≤ M)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (hpos : HasWindowUniformPositivity hm α G)
    {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk_lt : ∃ P_lt : Population X N, level φ ε P_lt < k)
    (hk_inh : ∃ P : Population X N, level φ ε P = k)
    (hnc : ∃ j₁ ∈ Finset.Icc 1 m, ∃ j₂ ∈ Finset.Icc 1 m,
      strictLearningProfile hm φ ε G k j₁ ≠ strictLearningProfile hm φ ε G k j₂) :
    profileExitTime (strictLearningProfile hm φ ε G k) M m <
      1 / windowBatchEscapeProb hm φ ε G M k := by
  let ρ := strictLearningProfile hm φ ε G k; let p := windowBatchEscapeProb hm φ ε G M k
  have hne : ∀ j : ℕ, (strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j).Nonempty :=
    fun j ↦ strictProfileWindowSet_nonempty_of_lt φ ε k j hk_lt hk_inh
  obtain ⟨j₁, hj₁, j₂, hj₂, hne_val⟩ := hnc
  have hq_le₁ := windowSingleEscapeProb_le_strictLearningProfile hm φ ε G
    (Finset.mem_Icc.mp hj₁).1 (hne j₁)
  have hq_le₂ := windowSingleEscapeProb_le_strictLearningProfile hm φ ε G
    (Finset.mem_Icc.mp hj₂).1 (hne j₂)
  obtain ⟨j₀, hj₀_mem, hj₀_lt⟩ : ∃ j₀ ∈ Finset.Icc 1 m, windowSingleEscapeProb hm φ ε G k < ρ j₀ :=
    by rcases eq_or_lt_of_le hq_le₁ with h1 | h1
       · exact ⟨j₂, hj₂, lt_of_le_of_ne hq_le₂ (fun heq ↦ hne_val (h1.symm.trans heq))⟩
       · exact ⟨j₁, hj₁, h1⟩
  have hj₀_bnds := Finset.mem_Icc.mp hj₀_mem
  have hq_lt1 : windowSingleEscapeProb hm φ ε G k < 1 :=
    hj₀_lt.trans_le (strictLearningProfile_le_one hm φ ε G k j₀)
  have hp_pos : 0 < p := by
    rw [show p = batchEscapeProb (windowSingleEscapeProb hm φ ε G k) M from
      windowBatchEscapeProb_def ..]
    exact batchEscapeProb_pos (windowSingleEscapeProb_pos hm φ hε G hpos hkt hk_inh) hq_lt1.le hM
  have hp_lt1 : p < 1 := by
    rw [show p = batchEscapeProb (windowSingleEscapeProb hm φ ε G k) M from
      windowBatchEscapeProb_def .., batchEscapeProb_def, sub_lt_self_iff]
    exact pow_pos (sub_pos.mpr hq_lt1) M
  have hp_lift_lt : p < profileLift M ρ j₀ := by
    rw [show p = batchEscapeProb (windowSingleEscapeProb hm φ ε G k) M from
      windowBatchEscapeProb_def .., batchEscapeProb_def, profileLift_def, sub_lt_sub_iff_left]
    exact pow_lt_pow_left₀ (sub_lt_sub_left hj₀_lt 1)
      (sub_nonneg.mpr (strictLearningProfile_le_one hm φ ε G k j₀)) (Nat.ne_of_gt hM)
  obtain ⟨hrm_pos, hrm_le⟩ := profileLift_bounds_of_pos hM
    (strictLearningProfile_pos hm φ hε G hpos hkt (hne m))
    (strictLearningProfile_le_one hm φ ε G k m)
  have hsum_R : Summable (fun s : ℕ ↦ (1 - p) ^ s) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hp_lt1.le) (by linarith)
  have hterm_le : ∀ s : ℕ,
      (∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) ≤ (1 - p) ^ s := fun s ↦ by
    rw [show (1 - p) ^ s = ∏ _i ∈ Finset.range s, (1 - p) by simp]
    refine Finset.prod_le_prod₀
      (fun i _ ↦ one_sub_profileLift_nonneg (strictLearningProfile_le_one hm φ ε G k _))
      fun i _ ↦ ?_
    have hle := windowBatchEscapeProb_le_strictLearningProfileLift hm φ ε G M
      (Nat.le_min.mpr ⟨Nat.succ_pos i, hm⟩) (hne (min (i + 1) m))
    rw [strictLearningProfileLift_def] at hle; exact sub_le_sub_left hle 1
  have hterm_strict :
      (∏ i ∈ Finset.range j₀, (1 - profileLift M ρ (min (i + 1) m))) < (1 - p) ^ j₀ := by
    obtain ⟨jpred, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₀ ≠ 0)
    rw [Finset.prod_range_succ, pow_succ, Nat.min_eq_left hj₀_bnds.2]
    have hfac_lt : 1 - profileLift M ρ (jpred + 1) < 1 - p := sub_lt_sub_left hp_lift_lt 1
    have hfac_nn := one_sub_profileLift_nonneg (M := M)
      (strictLearningProfile_le_one hm φ ε G k (jpred + 1))
    have hp1_pos : 0 < (1 - p) ^ jpred := pow_pos (sub_pos.mpr hp_lt1) jpred
    rcases eq_or_lt_of_le (Finset.prod_nonneg fun i _ ↦ one_sub_profileLift_nonneg (M := M)
        (strictLearningProfile_le_one hm φ ε G k (min (i + 1) m))) with hzero | _
    · rw [← hzero, zero_mul]; exact mul_pos hp1_pos (sub_pos.mpr hp_lt1)
    · exact (mul_le_mul_of_nonneg_right (hterm_le jpred) hfac_nn).trans_lt
        (mul_lt_mul_of_pos_left hfac_lt hp1_pos)
  rw [profileExitTime_eq_tsum hm hrm_pos hrm_le, ← (by
    rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hp_lt1.le) (by linarith), sub_sub_cancel,
      one_div] : (∑' s : ℕ, (1 - p) ^ s) = 1 / p)]
  exact (summable_profileSurvProd_min hm hrm_pos hrm_le).tsum_lt_tsum hterm_le hterm_strict hsum_R

end StrictNonMonotoneExitTime

/-! ### 4. Strict composition-homogeneity and exact hitting times -/

section StrictCompositionHomogeneousExactness

variable {X : Type*} [Fintype X] [Nonempty X] {N M : ℕ} [NeZero N]

/-- Repaired strict composition-homogeneity: for every `1 ≤ j ≤ m`,
every window in `strictProfileWindowSet φ ε k j` has single-proposal escape probability equal
to `strictLearningProfile hm φ ε G k j`. -/
def IsStrictCompositionHomogeneous {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ m →
    ∀ S ∈ strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j,
      pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k) =
        strictLearningProfile hm φ ε G k j

lemma isStrictCompositionHomogeneous_iff {m : ℕ} {hm : 1 ≤ m} {φ : X → ℝ} {ε : ℝ}
    {G : (Fin m → Population X N) → GenKernelSpace X N} {k : Fin (numLevels φ)} :
    IsStrictCompositionHomogeneous hm φ ε G k ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        ∀ S ∈ strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j,
          pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k) =
            strictLearningProfile hm φ ε G k j := (Iff.rfl)

private lemma strictLearningProfile_pos_m_of_windowEscape {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ)
    (ε : ℝ) (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    {k : Fin (numLevels φ)} (hk0 : level φ ε P₀ ≤ k) (hkt : k < targetLevel φ ε)
    (hk_pos : 0 < windowSingleEscapeProb hm φ ε G k) :
    0 < strictLearningProfile hm φ ε G k m := by
  obtain ⟨P, hP⟩ := exists_population_at_level_of_le φ ε hk0 hkt.le
  exact hk_pos.trans_le (windowSingleEscapeProb_le_strictLearningProfile hm φ ε G hm
    ⟨fun _ ↦ P, const_mem_strictProfileWindowSet_self φ ε hP⟩)

private lemma ae_hittingTime_lt_top_of_pos_escape [DecidableEq X] {m : ℕ} (hm : 1 ≤ m)
    (φ : X → ℝ) (ε : ℝ) (hM : 1 ≤ M) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos_esc : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      0 < windowSingleEscapeProb hm φ ε G k) :
    let μ := windowPathLaw hm (Measure.dirac P₀) G M sel
    (∀ᵐ ω ∂μ, hittingTime φ ε (fun t ω ↦ ω t) ω < ⊤) ∧
      (∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)) μ) := by
  intro μ
  let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
    fun _ h ↦ genKernelToPMF (G (paddedWindow m h))
  have hμ_eq : μ = adaptivePathLaw (Measure.dirac P₀) F M sel := windowPathLaw_def ..
  have hsoj : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      (∀ᵐ ω ∂μ, levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω < ⊤) ∧
      Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)) μ := fun k hk ↦ by
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨_, hae, hint, _⟩ := adaptivePathLaw_strict_window_sojourn_le φ ε hM P₀ F sel hsel hm G
      hk'.1 hk'.2 (strictLearningProfile_pos_m_of_windowEscape hm φ ε P₀ G hk'.1 hk'.2
        (hpos_esc k hk)) fun _ _ _ ↦ rfl
    rw [← hμ_eq] at hae hint; exact ⟨hae, hint⟩
  have hae_all : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω < ⊤ :=
    (ae_ball_iff (Finset.Ico (level φ ε P₀) (targetLevel φ ε)).countable_toSet).mpr
      fun k hk ↦ (hsoj k hk).1
  have hae_init : ∀ᵐ ω ∂μ, ω 0 = P₀ := hμ_eq ▸ ae_init_of_adaptivePathLaw P₀ F sel
  have hae_mono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (ω t)) := by
    rw [hμ_eq]
    exact (monotone_level_and_absorbing_adaptivePathLaw φ ε (Measure.dirac P₀) F sel hsel).mono
      fun _ h ↦ h.1
  refine ⟨?_, fun k hk ↦ (hsoj k hk).2⟩
  filter_upwards [hae_init, hae_mono, hae_all] with ω h0 hmo hsoj_all
  by_contra hnot
  have htop : hittingTime φ ε (fun t ω ↦ ω t) ω = ⊤ := top_unique (not_lt.mp hnot)
  have hcov : (Set.univ : Set ℕ) ⊆
      ⋃ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), {t : ℕ | levelNat φ ε (ω t) = k.1} :=
    fun t _ ↦ Set.mem_biUnion (Finset.mem_Ico.mpr
      ⟨Fin.le_def.mpr (by rw [← h0]; exact hmo (Nat.zero_le t)),
       (mem_OmegaTrans_iff_level_lt (ω t)).mp (by
         simpa using MeasureTheory.hittingAfter_eq_top_iff.mp htop t (Nat.zero_le t))⟩) rfl
  exact Set.infinite_univ (((Finset.Ico (level φ ε P₀) (targetLevel φ ε)).finite_toSet.biUnion
    fun k hk ↦ Set.encard_lt_top_iff.mp (by simpa [levelSojourn_apply] using hsoj_all k hk)).subset
    hcov)

/-- Exact sojourn distribution and expectation under `IsStrictCompositionHomogeneous`,
`NoLevelSkipping`, and per-level positive escape `hpos_esc`. -/
theorem strict_nm_exact_sojourn [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (hM : 1 ≤ M) (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos_esc : ∀ j ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      0 < windowSingleEscapeProb hm φ ε G j)
    {k : Fin (numLevels φ)} (hk0 : level φ ε P₀ ≤ k) (hkt : k < targetLevel φ ε)
    (hcomp : IsStrictCompositionHomogeneous hm φ ε G k)
    (hnonskip : NoLevelSkipping φ ε (fun t ω ↦ ω t) (windowPathLaw hm (Measure.dirac P₀) G M sel)) :
    let μ := windowPathLaw hm (Measure.dirac P₀) G M sel
    let ρ := effectiveLearningProfile hm φ ε P₀ G k
    (∀ s : ℕ, μ.real {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =
        ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) ∧
      (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ) ∂μ =
        profileExitTime ρ M m) := by
  intro μ ρ
  let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
    fun _ h ↦ genKernelToPMF (G (paddedWindow m h))
  have hμ_eq : μ = adaptivePathLaw (Measure.dirac P₀) F M sel := windowPathLaw_def ..
  have hk_pos_m := strictLearningProfile_pos_m_of_windowEscape hm φ ε P₀ G hk0 hkt
    (hpos_esc k (Finset.mem_Ico.mpr ⟨hk0, hkt⟩))
  have hae_init : ∀ᵐ ω ∂μ, ω 0 = P₀ := hμ_eq ▸ ae_init_of_adaptivePathLaw P₀ F sel
  have hae_mono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (ω t)) := by
    rw [hμ_eq]
    exact (monotone_level_and_absorbing_adaptivePathLaw φ ε (Measure.dirac P₀) F sel hsel).mono
      fun _ h ↦ h.1
  obtain ⟨hae_fin, _⟩ := ae_hittingTime_lt_top_of_pos_escape hm φ ε hM P₀ G sel hsel hpos_esc
  let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
  let L : ℕ → (ℕ → Population X N) → ℕ := fun t ω ↦ levelNat φ ε (Pseq t ω)
  have hL_adapt : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ Population X N)) L :=
    fun t ↦ (measurable_of_countable (levelNat φ ε)).comp (Filtration.adapted_piLE t)
  have hstop : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Population X N))
      (levelHittingTime φ ε Pseq k.1) := by
    rw [levelHittingTime_def]; exact hL_adapt.isStoppingTime_hittingAfter MeasurableSet.of_discrete
  let B : ℕ → ℕ → Set (ℕ → Population X N) := fun s t₀ ↦
    {ω | levelHittingTime φ ε Pseq k.1 ω = (t₀ : WithTop ℕ) ∧ L (t₀ + s) ω = k.1}
  have hB_meas : ∀ s t₀ : ℕ, MeasurableSet[Filtration.piLE (t₀ + s)] (B s t₀) := fun s t₀ ↦
    ((Filtration.piLE (X := fun _ : ℕ ↦ Population X N)).mono (Nat.le_add_right t₀ s) _
      (hstop.measurableSet_eq t₀)).inter
      (hL_adapt (t₀ + s) (MeasurableSet.of_discrete (s := {k.1})))
  have hB_disj : ∀ s : ℕ, Pairwise (fun t₁ t₂ ↦ Disjoint (B s t₁) (B s t₂)) := fun s _ _ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro ω h1 h2
    exact hne (Nat.cast_injective (R := WithTop ℕ) (h1.1.symm.trans h2.1))
  have hLt₀_ge : ∀ {ω : ℕ → Population X N} {t₀ : ℕ}, Monotone (fun t ↦ levelNat φ ε (ω t)) →
      levelHittingTime φ ε Pseq k.1 ω = (t₀ : WithTop ℕ) → k.1 ≤ L t₀ ω :=
    fun {ω t₀} hω ht₀ ↦ by
    have hle : levelHittingTime φ ε Pseq k.1 ω ≤ WithTop.some t₀ :=
      ht₀ ▸ (WithTop.coe_natCast t₀).le
    rw [levelHittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
    obtain ⟨j, ⟨_, hjt⟩, hj⟩ := hle; exact (Set.mem_Ici.mp hj).trans (hω hjt)
  have hA_ae : ∀ s : ℕ,
      {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =ᵐ[μ] ⋃ t₀ : ℕ, B s t₀ := fun s ↦ by
    filter_upwards [hae_mono] with ω hω
    simp only [Set.mem_iUnion, B, Set.mem_ofPred_eq, levelSojourn_apply]
    constructor
    · intro hs
      obtain ⟨t_hit, ht_hit⟩ := Set.encard_pos.mp (lt_of_le_of_lt zero_le hs)
      have hle : levelHittingTime φ ε Pseq k.1 ω ≤ WithTop.some t_hit := by
        rw [levelHittingTime_apply]
        exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le _) (Set.mem_Ici.mpr ht_hit.symm.le)
      obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
      have ht₀' : levelHittingTime φ ε Pseq k.1 ω = (t₀ : WithTop ℕ) :=
        ht₀.symm.trans (WithTop.coe_natCast t₀).symm
      refine ⟨t₀, ht₀', ?_⟩; have hLt₀ := hLt₀_ge hω ht₀'; by_contra hne_k
      have hgt_k : k.1 + 1 ≤ L (t₀ + s) ω := by
        have := hω (Nat.le_add_right t₀ s); dsimp [L, Pseq] at *; omega
      have hsub_ico : {t : ℕ | L t ω = k.1} ⊆ Set.Ico t₀ (t₀ + s) := fun t ht ↦ ⟨by
        have hle' : levelHittingTime φ ε Pseq k.1 ω ≤ WithTop.some t := by
          rw [levelHittingTime_apply]
          exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le t)
            (Set.mem_Ici.mpr (le_of_eq (Set.mem_ofPred_eq.mp ht).symm))
        rwa [← ht₀, WithTop.coe_le_coe] at hle', by
        by_contra! hts; have := hgt_k.trans (hω hts); dsimp [L, Pseq] at *; omega⟩
      exact (not_le_of_gt hs) <| (Set.encard_le_encard hsub_ico).trans_eq
        (by rw [← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]; simp)
    · rintro ⟨t₀, ht₀, hLs⟩; have hLt₀ := hLt₀_ge hω ht₀
      have hsub_icc : (Finset.Icc t₀ (t₀ + s) : Set ℕ) ⊆ {t : ℕ | L t ω = k.1} := fun t ht ↦
        le_antisymm (hLs ▸ hω (Finset.mem_Icc.mp ht).2) (hLt₀.trans (hω (Finset.mem_Icc.mp ht).1))
      have hcard : (s : ℕ∞) < ((Finset.Icc t₀ (t₀ + s)).card : ℕ∞) := by
        rw [Nat.card_Icc]; norm_cast; omega
      exact hcard.trans_le
        ((Set.encard_coe_eq_coe_finsetCard _).symm ▸ Set.encard_le_encard hsub_icc)
  have hmeas_union : ∀ s : ℕ, μ {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =
      ∑' t₀ : ℕ, μ (B s t₀) := fun s ↦ by
    rw [measure_congr (hA_ae s),
      measure_iUnion (hB_disj s) (fun t₀ ↦ Filtration.piLE.le (t₀ + s) _ (hB_meas s t₀))]
  have htail_zero : μ.real {ω | ((0 : ℕ) : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} = 1 := by
    have hfull : {ω : ℕ → Population X N |
        ((0 : ℕ) : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =ᵐ[μ] Set.univ := by
      filter_upwards [hae_init, hae_mono, hae_fin,
        ae_all_iff.mpr (noLevelSkipping_iff.mp hnonskip)] with ω h0 hmo hf hns
      simp only [Set.mem_univ, iff_true, levelSojourn_apply]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hf.ne
      have hle : hittingTime φ ε Pseq ω ≤ WithTop.some n := le_of_eq hn.symm
      rw [hittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
      obtain ⟨j, ⟨_, hjn⟩, hj⟩ := hle
      have hreach : ∃ T : ℕ, (targetLevel φ ε).1 ≤ L T ω := ⟨n, (show (targetLevel φ ε).1 = L j ω
        by rw [mem_OmegaStar_iff] at hj; exact congrArg Fin.val hj.symm).trans_le (hmo hjn)⟩
      exact Set.encard_pos.mpr (visited_level_of_noLevelSkipping
        (by dsimp [L, Pseq]; rw [h0, levelNat_def]) hns hreach hk0 hkt)
    rw [Measure.real, measure_congr hfull, measure_univ, ENNReal.toReal_one]
  have hstep_eq : ∀ (t₀ s : ℕ), μ (B (s + 1) t₀) =
      ENNReal.ofReal (1 - profileLift M ρ (min (s + 1) m)) * μ (B s t₀) := fun t₀ s ↦ by
    obtain ⟨hPI, hae_pre⟩ := ae_prefix_mono_and_init φ ε P₀ hae_init hae_mono (t₀ + s)
    let Pre := {ω : ℕ → Population X N | ∀ j ≤ t₀ + s, ∀ j' ≤ j,
      levelNat φ ε (ω j') ≤ levelNat φ ε (ω j)} ∩ (fun ω : ℕ → Population X N ↦ ω 0) ⁻¹' {P₀}
    let B' := B s t₀ ∩ Pre
    have hB_ae : B s t₀ =ᵐ[μ] B' := hae_pre.mono fun ω hω ↦ ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
    have hsucc_ae : B (s + 1) t₀ =ᵐ[μ] B' ∩ (fun ω : ℕ → Population X N ↦ ω (t₀ + s + 1)) ⁻¹'
        {P' : Population X N | levelNat φ ε P' ≤ k.1} := by
      filter_upwards [hae_mono, hae_pre] with ω hω hpre
      simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, L]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨⟨h1, le_antisymm (h2 ▸ hω (by omega))
          ((hLt₀_ge hω h1).trans (hω (Nat.le_add_right t₀ s)))⟩, hpre⟩,
          le_of_eq (by simpa [Nat.add_assoc] using h2)⟩,
        fun ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ ↦ ⟨h1, (by
          rw [← Nat.add_assoc]; exact le_antisymm h3 (h2 ▸ hω (Nat.le_succ (t₀ + s))))⟩⟩
    have hinter_eq : adaptivePathLaw (Measure.dirac P₀) F M sel (B' ∩
          (fun ω : ℕ → Population X N ↦ ω (t₀ + s + 1)) ⁻¹'
            {P' : Population X N | levelNat φ ε P' ≤ k.1}) =
        ENNReal.ofReal (1 - profileLift M ρ (min (s + 1) m)) *
          adaptivePathLaw (Measure.dirac P₀) F M sel B' := by
      rw [adaptivePathLaw_inter_succ (Measure.dirac P₀) F sel (t₀ + s) ((hB_meas s t₀).inter hPI)
        {P' : Population X N | levelNat φ ε P' ≤ k.1},
        setLIntegral_congr_fun (Filtration.piLE.le (t₀ + s) _ ((hB_meas s t₀).inter hPI))
          fun ω hω ↦ ?_, setLIntegral_const]
      have hmemW := paddedWindow_mem_effective_strictProfileWindowSet (m := m) φ ε P₀ hk0
        hω.2.2 hω.2.1 hω.1.1 hω.1.2
      have hlast : lastPool hm (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ ω i.1) = ω (t₀ + s) :=
        by simpa [Fin.last] using lastPool_paddedWindow hm (fun i : Fin (t₀ + s + 1) ↦ ω i.1)
      have hcomp_val : pmfSetProb (genKernelToPMF
          (G (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ ω i.1)) (ω (t₀ + s))) (escapeSet φ k) =
          ρ (min (s + 1) m) := by
        have hc := hcomp (if k = level φ ε P₀ then m else min (s + 1) m)
          (by split_ifs <;> omega) (by split_ifs <;> omega) _ hmemW
        rw [hlast] at hc
        by_cases hk_eq : k = level φ ε P₀ <;> simpa [ρ, effectiveLearningProfile, hk_eq] using hc
      rw [stepPMF_toMeasure_level_le_eq φ ε M sel (hsel (ω (t₀ + s)))
        (F (t₀ + s) (fun i ↦ ω i.1)) hkt (Fin.ext hω.1.2)]
      change ENNReal.ofReal ((1 - pmfSetProb (genKernelToPMF
        (G (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ ω i.1)) (ω (t₀ + s)))
          (escapeSet φ k)) ^ M) = ENNReal.ofReal (1 - profileLift M ρ (min (s + 1) m))
      rw [hcomp_val, profileLift_def, sub_sub_cancel]
    rw [measure_congr hsucc_ae, measure_congr hB_ae, hμ_eq]; exact hinter_eq
  have hρ_le1 : ∀ j : ℕ, ρ j ≤ 1 := fun j ↦ by
    dsimp [ρ, effectiveLearningProfile]
    split_ifs <;> exact strictLearningProfile_le_one hm φ ε G k _
  have htail_eq : ∀ s : ℕ, μ.real {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =
      ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m)) := fun s ↦ by
    induction s with
    | zero => simpa using htail_zero
    | succ s ih =>
      have h1sub := one_sub_profileLift_nonneg (M := M) (hρ_le1 (min (s + 1) m))
      have henn : μ {ω | ((s + 1 : ℕ) : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =
          ENNReal.ofReal (1 - profileLift M ρ (min (s + 1) m)) *
            μ {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} := by
        rw [hmeas_union (s + 1), hmeas_union s, ← ENNReal.tsum_mul_left]
        exact tsum_congr (hstep_eq · s)
      rw [Measure.real, henn, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1sub, ← Measure.real,
        ih, Finset.prod_range_succ, mul_comm]
  obtain ⟨_, hρm_pos, hρm_le, hsum⟩ :=
    effectiveLearningProfile_lift_bounds_and_summable hm φ ε hM P₀ G k hk_pos_m
  refine ⟨htail_eq, ?_⟩
  rw [expectation_enat_sojourn_eq_tsum μ _ (fun s ↦
      measurableSet_lt_levelSojourn φ ε Pseq measurable_pi_apply k.1 s) (hμ_eq ▸
        (adaptivePathLaw_strict_window_sojourn_le φ ε hM P₀ F sel hsel hm G hk0 hkt hk_pos_m
          fun _ _ _ ↦ rfl).2.1) _
      (fun s ↦ Finset.prod_nonneg fun i _ ↦ one_sub_profileLift_nonneg (hρ_le1 _)) hsum htail_eq,
    profileExitTime_eq_tsum hm hρm_pos hρm_le]

/-- Exact hitting-time expectation under `IsStrictCompositionHomogeneous`, `NoLevelSkipping`, and
per-level positive single-proposal escape `hpos_esc`. -/
theorem strict_nm_exact [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ) (hM : 1 ≤ M)
    (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos_esc : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      0 < windowSingleEscapeProb hm φ ε G k)
    (hcomp : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      IsStrictCompositionHomogeneous hm φ ε G k)
    (hnonskip : NoLevelSkipping φ ε (fun t ω ↦ ω t) (windowPathLaw hm (Measure.dirac P₀) G M sel)) :
    let μ := windowPathLaw hm (Measure.dirac P₀) G M sel
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ) ∂μ =
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        levelSojournTarget (level φ ε P₀) (strictLearningProfile hm φ ε G) M m k := by
  dsimp only
  obtain ⟨hae_fin, hint_all⟩ := ae_hittingTime_lt_top_of_pos_escape hm φ ε hM P₀ G sel hsel hpos_esc
  rw [windowPathLaw_def, adaptivePathLaw_hittingTime_integral_eq_sum_sojourn φ ε P₀ _ sel hsel
    (by simpa [windowPathLaw_def] using hae_fin) fun k hk ↦ by
      simpa [windowPathLaw_def] using hint_all k hk]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_Ico.mp hk
  simpa [windowPathLaw_def] using (strict_nm_exact_sojourn hm φ ε hM P₀ G sel hsel hpos_esc hk'.1
    hk'.2 (hcomp k hk) hnonskip).2.trans (profileExitTime_effectiveLearningProfile_eq hm φ ε P₀ G
      hM k (strictLearningProfile_pos_m_of_windowEscape hm φ ε P₀ G hk'.1 hk'.2 (hpos_esc k hk)))

end StrictCompositionHomogeneousExactness

/-! ### 5. Strict shared profiles, realization, marginal value, and level-adaptive memory -/

section StrictSharedAndAdaptive

variable {X : Type*} [Fintype X] [Nonempty X] {N M : ℕ} [NeZero N]

/-- Repaired shared-profile condition (`\S 5.2`): at every transient level `k < K(ε)` and every
depth `m ≥ 1` and `1 ≤ j ≤ m` for which `strictProfileWindowSet φ ε k j` is nonempty,
`strictLearningProfile hm φ ε (Gfam m) k j` equals `ρ k j`. -/
def HasStrictSharedProfile (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (ρ : Fin (numLevels φ) → ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) (hm : 1 ≤ m) (k : Fin (numLevels φ)), k < targetLevel φ ε →
    ∀ j : ℕ, 1 ≤ j → j ≤ m →
      (strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j).Nonempty →
      strictLearningProfile hm φ ε (Gfam m) k j = ρ k j

lemma hasStrictSharedProfile_iff {φ : X → ℝ} {ε : ℝ}
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    {ρ : Fin (numLevels φ) → ℕ → ℝ} :
    HasStrictSharedProfile φ ε Gfam ρ ↔
      ∀ (m : ℕ) (hm : 1 ≤ m) (k : Fin (numLevels φ)), k < targetLevel φ ε → ∀ j : ℕ, 1 ≤ j →
        j ≤ m → (strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j).Nonempty →
        strictLearningProfile hm φ ε (Gfam m) k j = ρ k j := Iff.rfl

/-- Under `HasStrictSharedProfile`, at any inhabited transient level `k < K(ε)` reachable from
below (`∃ P_lt, level φ ε P_lt < k`), `profileExitTime (strictLearningProfile ... k)` equals
`profileExitTime (ρ k)`. -/
lemma profileExitTime_strictLearningProfile_eq_of_hasStrictSharedProfile {φ : X → ℝ} {ε : ℝ}
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    {ρ : Fin (numLevels φ) → ℕ → ℝ} (hsh : HasStrictSharedProfile φ ε Gfam ρ)
    {M m : ℕ} (hm : 1 ≤ m) {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk_lt : ∃ P_lt : Population X N, level φ ε P_lt < k)
    (hk_inh : ∃ P : Population X N, level φ ε P = k) :
    profileExitTime (strictLearningProfile hm φ ε (Gfam m) k) M m = profileExitTime (ρ k) M m :=
  profileExitTime_congr hm fun j hj1 hjm ↦
    hsh m hm k hkt j hj1 hjm (strictProfileWindowSet_nonempty_of_lt φ ε k j hk_lt hk_inh)

/-- Under `HasStrictSharedProfile`, `levelSojournTarget` of `strictLearningProfile` agrees with
`levelSojournTarget` of `ρ` at every `k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε)`. -/
lemma levelSojournTarget_strictLearningProfile_eq_of_hasStrictSharedProfile {φ : X → ℝ} {ε : ℝ}
    (P₀ : Population X N) {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    {ρ : Fin (numLevels φ) → ℕ → ℝ} (hsh : HasStrictSharedProfile φ ε Gfam ρ)
    {M m : ℕ} (hm : 1 ≤ m) {k : Fin (numLevels φ)} (hk0 : level φ ε P₀ ≤ k)
    (hkt : k < targetLevel φ ε) :
    levelSojournTarget (level φ ε P₀) (strictLearningProfile hm φ ε (Gfam m)) M m k =
      levelSojournTarget (level φ ε P₀) ρ M m k := by
  obtain ⟨P, hP⟩ := exists_population_at_level_of_le φ ε hk0 hkt.le
  by_cases hk_eq : k = level φ ε P₀
  · subst hk_eq; simp only [levelSojournTarget_apply, ↓reduceIte]
    have hsm := hsh m hm (level φ ε P₀) hkt m hm le_rfl
      ⟨fun _ ↦ P, const_mem_strictProfileWindowSet_self φ ε hP⟩
    rw [profileLift_def, profileLift_def, hsm]
  · simp only [levelSojournTarget_apply, hk_eq, ↓reduceIte]
    exact profileExitTime_strictLearningProfile_eq_of_hasStrictSharedProfile hsh hm hkt
      ⟨P₀, lt_of_le_of_ne hk0 (Ne.symm hk_eq)⟩ ⟨P, hP⟩

/-- Constructive realization of any profile `ρ` satisfying `α * |X| ≤ ρ k j ≤ 1 - α * |X|` across
all transient levels `k < K(ε)` and `j ≥ 1`: builds a window learner family `Gfam` simultaneously
satisfying uniform positivity `α` at every depth `m ≥ 1`, `HasStrictSharedProfile φ ε Gfam ρ`, and
`IsStrictCompositionHomogeneous hm φ ε (Gfam m) k` at every transient level `k < K(ε)`. -/
theorem exists_strictSharedProfile_realizing (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (ρ : Fin (numLevels φ) → ℕ → ℝ) {α : ℝ} (hα : 0 < α) (hα_card : α * (Fintype.card X : ℝ) ≤ 1)
    (hρ : ∀ k : Fin (numLevels φ), k < targetLevel φ ε → ∀ j : ℕ, 1 ≤ j →
      α * (Fintype.card X : ℝ) ≤ ρ k j ∧ α * (Fintype.card X : ℝ) ≤ 1 - ρ k j) :
    ∃ Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N,
      (∀ (m : ℕ) (hm : 1 ≤ m), HasWindowUniformPositivity hm α (Gfam m)) ∧
      HasStrictSharedProfile φ ε Gfam ρ ∧
      (∀ (m : ℕ) (hm : 1 ≤ m) (k : Fin (numLevels φ)), k < targetLevel φ ε →
        IsStrictCompositionHomogeneous hm φ ε (Gfam m) k) := by
  classical
  let sA : Fin (numLevels φ) → Finset X := fun k ↦ Finset.univ.filter (fun y ↦ y ∈ escapeSet φ k)
  let sC : Fin (numLevels φ) → Finset X := fun k ↦ Finset.univ.filter (fun y ↦ y ∉ escapeSet φ k)
  let escVec : Fin (numLevels φ) → ℝ → X → ℝ := fun k r x ↦
    if x ∈ escapeSet φ k then r / ((sA k).card : ℝ) else (1 - r) / ((sC k).card : ℝ)
  have hsA_ne : ∀ k < targetLevel φ ε, (sA k).Nonempty := fun k hkt ↦ by
    obtain ⟨x, hx⟩ := targetSet_nonempty φ hε; rw [mem_targetSet_iff] at hx
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x,
      mem_escapeSet_iff.mpr (((lt_targetLevel_iff φ hε).mp hkt).trans_le hx)⟩⟩
  have hsC_ne : ∀ k : Fin (numLevels φ), (sC k).Nonempty := fun k ↦ by
    obtain ⟨y, hy⟩ := levelSet_nonempty φ k; rw [mem_levelSet_iff] at hy
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by simp [mem_escapeSet_iff, hy]⟩⟩
  have hsA_sum : ∀ k (hkt : k < targetLevel φ ε) (r : ℝ), ∑ x ∈ sA k, escVec k r x = r :=
    fun k hkt r ↦ by
      rw [Finset.sum_congr rfl fun x hx ↦
          show escVec k r x = r / ((sA k).card : ℝ) by
            simp only [escVec, (Finset.mem_filter.mp hx).2, ↓reduceIte],
        Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hsA_ne k hkt).card_pos.ne')]
  have hsC_sum : ∀ k (r : ℝ), ∑ x ∈ sC k, escVec k r x = 1 - r := fun k r ↦ by
    rw [Finset.sum_congr rfl fun x hx ↦
        show escVec k r x = (1 - r) / ((sC k).card : ℝ) by
          simp only [escVec, (Finset.mem_filter.mp hx).2, ↓reduceIte],
      Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hsC_ne k).card_pos.ne')]
  have h_dist : ∀ (k : Fin (numLevels φ)), k < targetLevel φ ε → ∀ {r : ℝ},
      α * (Fintype.card X : ℝ) ≤ r → α * (Fintype.card X : ℝ) ≤ 1 - r →
      ProbabilityTheory.IsProbDist (escVec k r) := fun k hkt r hr_lo hr_hi ↦ by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
    · by_cases hx : x ∈ escapeSet φ k <;> simp only [escVec, hx, ↓reduceIte]
      · exact div_nonneg ((mul_nonneg hα.le (Nat.cast_nonneg _)).trans hr_lo) (Nat.cast_nonneg _)
      · exact div_nonneg ((mul_nonneg hα.le (Nat.cast_nonneg _)).trans hr_hi) (Nat.cast_nonneg _)
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ∈ escapeSet φ k)]
      change (∑ x ∈ sA k, escVec k r x) + (∑ x ∈ sC k, escVec k r x) = 1
      rw [hsA_sum k hkt r, hsC_sum k r]; ring
  let escKer (k : Fin (numLevels φ)) (r : ℝ) (hp : ProbabilityTheory.IsProbDist (escVec k r)) :
      GenKernelSpace X N := fun _ ↦ ⟨escVec k r, hp⟩
  have h_floor : ∀ (k : Fin (numLevels φ)) (hkt : k < targetLevel φ ε) {r : ℝ}
      (_ : α * (Fintype.card X : ℝ) ≤ r) (_ : α * (Fintype.card X : ℝ) ≤ 1 - r)
      (hp : ProbabilityTheory.IsProbDist (escVec k r)) (P : Population X N),
      HasUniformFloor α (genKernelToPMF (escKer k r hp) P) :=
    fun k hkt r hr_lo hr_hi _ _ ↦ hasUniformFloor_iff.mpr ⟨hα, fun x ↦ by
      rw [toReal_genKernelToPMF_apply]; change α ≤ escVec k r x
      by_cases hx : x ∈ escapeSet φ k <;> simp only [escVec, hx, ↓reduceIte]
      · exact (le_div_iff₀ (Nat.cast_pos.mpr (hsA_ne k hkt).card_pos)).mpr
          ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ _)) hα.le).trans hr_lo)
      · exact (le_div_iff₀ (Nat.cast_pos.mpr (hsC_ne k).card_pos)).mpr
          ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ _)) hα.le).trans hr_hi)⟩
  have h_prob : ∀ (k : Fin (numLevels φ)) (hkt : k < targetLevel φ ε) (r : ℝ)
      (hp : ProbabilityTheory.IsProbDist (escVec k r)) (P : Population X N),
      pmfSetProb (genKernelToPMF (escKer k r hp) P) (escapeSet φ k) = r := fun k hkt r hp P ↦ by
    rw [pmfSetProb_eq_sum]; simp_rw [toReal_genKernelToPMF_apply]
    change ∑ x : X, (escapeSet φ k).indicator (escVec k r) x = r
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ∈ escapeSet φ k)]
    change (∑ x ∈ sA k, (escapeSet φ k).indicator (escVec k r) x) +
      (∑ x ∈ sC k, (escapeSet φ k).indicator (escVec k r) x) = r
    rw [Finset.sum_congr rfl (fun x hx ↦
        Set.indicator_of_mem (Finset.mem_filter.mp hx).2 (escVec k r)),
      Finset.sum_eq_zero (fun x hx ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hx).2 _),
      hsA_sum k hkt r, add_zero]
  let unifKer : GenKernelSpace X N :=
    fun _ ↦ ⟨(uniformPMF X).toProbDist, (uniformPMF X).isProbDist_toProbDist⟩
  have h_unif_floor : ∀ P : Population X N, HasUniformFloor α (genKernelToPMF unifKer P) :=
    fun P ↦ hasUniformFloor_iff.mpr ⟨hα, fun x ↦ by
      rw [toReal_genKernelToPMF_apply]; change α ≤ (uniformPMF X).toProbDist x
      rw [PMF.toProbDist_apply, toReal_uniformPMF_apply, inv_eq_one_div,
        le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      exact hα_card⟩
  let Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N := fun m S ↦
    if hm : 1 ≤ m then
      let k := level φ ε (lastPool hm S)
      if hkt : k < targetLevel φ ε then
        if hj : ∃ j ∈ Finset.Icc 1 m, S ∈ strictProfileWindowSet φ ε k j then
          let j := Classical.choose hj
          have hj_mem := Finset.mem_Icc.mp (Classical.choose_spec hj).1
          escKer k (ρ k j) (h_dist k hkt (hρ k hkt j hj_mem.1).1 (hρ k hkt j hj_mem.1).2)
        else unifKer
      else unifKer
    else unifKer
  have hG_esc : ∀ {m : ℕ} (hm : 1 ≤ m) {k : Fin (numLevels φ)}, k < targetLevel φ ε →
      ∀ {j : ℕ}, 1 ≤ j → j ≤ m → ∀ {S : Fin m → Population X N},
      S ∈ strictProfileWindowSet φ ε k j →
      pmfSetProb (genKernelToPMF (Gfam m S) (lastPool hm S)) (escapeSet φ k) = ρ k j := by
    intro m hm k hkt j hj1 hjm S hS
    have hk_last := level_lastPool_of_mem_strictProfileWindowSet hm hj1 hS
    have hkt' : level φ ε (lastPool hm S) < targetLevel φ ε := hk_last.symm ▸ hkt
    have hj' : ∃ j' ∈ Finset.Icc 1 m,
        S ∈ strictProfileWindowSet φ ε (level φ ε (lastPool hm S)) j' :=
      ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjm⟩, hk_last ▸ hS⟩
    have hchoose : Classical.choose hj' = j := by
      have hs := Classical.choose_spec hj'; have hms := Finset.mem_Icc.mp hs.1; by_contra hne
      exact Set.disjoint_left.mp
        (disjoint_strictProfileWindowSet φ ε k hms.1 hms.2 hj1 hjm hne) (hk_last ▸ hs.2) hS
    dsimp only [Gfam]; simp only [hm, hkt', hj', ↓reduceDIte]
    rw [show escapeSet φ k = escapeSet φ (level φ ε (lastPool hm S)) from hk_last ▸ rfl,
      h_prob (level φ ε (lastPool hm S)) hkt' _ _ (lastPool hm S), hchoose, hk_last]
  have hpos : ∀ (m : ℕ) (hm : 1 ≤ m), HasWindowUniformPositivity hm α (Gfam m) := by
    intro m hm; rw [hasWindowUniformPositivity_iff]; intro S
    dsimp only [Gfam]; simp only [hm, ↓reduceDIte]
    split_ifs with hkt hj
    · have hj_mem := Finset.mem_Icc.mp (Classical.choose_spec hj).1
      exact h_floor _ hkt (hρ _ hkt _ hj_mem.1).1 (hρ _ hkt _ hj_mem.1).2 _ (lastPool hm S)
    · exact h_unif_floor (lastPool hm S)
    · exact h_unif_floor (lastPool hm S)
  have hsh : HasStrictSharedProfile φ ε Gfam ρ := by
    intro m hm k hkt j hj1 hjm ⟨S₀, hS₀⟩
    have hset : {r : ℝ | ∃ S ∈ strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j,
        r = pmfSetProb (genKernelToPMF (Gfam m S) (lastPool hm S)) (escapeSet φ k)} =
        {ρ k j} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨S, hS, hr⟩ ↦ hr.trans (hG_esc hm hkt hj1 hjm hS),
        fun hr ↦ ⟨S₀, hS₀, hr.trans (hG_esc hm hkt hj1 hjm hS₀).symm⟩⟩
    rw [strictLearningProfile_def, hset, csInf_singleton]
  exact ⟨Gfam, hpos, hsh, fun m hm k hkt j hj1 hjm S hS ↦ by
    rw [hsh m hm k hkt j hj1 hjm ⟨S, hS⟩]; exact hG_esc hm hkt hj1 hjm hS⟩

/-- Marginal value of memory on `strictLearningProfile` under
`HasStrictSharedProfile`: exact increment formula and sign law comparing depth `m + 1` vs `m`. -/
theorem nm_margin_shared {φ : X → ℝ} {ε α : ℝ} (hε : 0 ≤ ε) {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m)
    (Gfam : (d : ℕ) → (Fin d → Population X N) → GenKernelSpace X N)
    (ρ : Fin (numLevels φ) → ℕ → ℝ) (hsh : HasStrictSharedProfile φ ε Gfam ρ)
    (hpos₂ : HasWindowUniformPositivity (Nat.le_succ_of_le hm) α (Gfam (m + 1)))
    {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk_lt : ∃ P_lt : Population X N, level φ ε P_lt < k)
    (hk_inh : ∃ P : Population X N, level φ ε P = k) (hlt1 : ∀ j, 1 ≤ j → j ≤ m → ρ k j < 1) :
    profileExitTime (strictLearningProfile (Nat.le_succ_of_le hm) φ ε (Gfam (m + 1)) k) M (m + 1) -
        profileExitTime (strictLearningProfile hm φ ε (Gfam m) k) M m =
      profileSurvProd (ρ k) M (m - 1) * (1 - 1 / profileLift M (ρ k) m +
        (1 - profileLift M (ρ k) m) / profileLift M (ρ k) (m + 1)) ∧
    (profileExitTime (strictLearningProfile (Nat.le_succ_of_le hm) φ ε (Gfam (m + 1)) k) M
        (m + 1) < profileExitTime (strictLearningProfile hm φ ε (Gfam m) k) M m ↔
      ρ k m < ρ k (m + 1)) := by
  rw [profileExitTime_strictLearningProfile_eq_of_hasStrictSharedProfile hsh hm hkt hk_lt hk_inh,
    profileExitTime_strictLearningProfile_eq_of_hasStrictSharedProfile hsh
      (Nat.le_succ_of_le hm) hkt hk_lt hk_inh]
  refine ⟨profileExitTime_succ_sub (ρ k) M hm, profileExitTime_succ_lt_iff hM hm
    (fun j hj1 hj2 ↦ by
      have hne := strictProfileWindowSet_nonempty_of_lt (m := m + 1) φ ε k j hk_lt hk_inh
      rw [← hsh (m + 1) (Nat.le_succ_of_le hm) k hkt j hj1 hj2 hne]
      exact strictLearningProfile_pos (Nat.le_succ_of_le hm) φ hε (Gfam (m + 1)) hpos₂ hkt hne)
    hlt1 (by
      have hne := strictProfileWindowSet_nonempty_of_lt (m := m + 1) φ ε k (m + 1) hk_lt hk_inh
      rw [← hsh (m + 1) (Nat.le_succ_of_le hm) k hkt (m + 1) (by omega) le_rfl hne]
      exact strictLearningProfile_le_one (Nat.le_succ_of_le hm) φ ε (Gfam (m + 1)) k (m + 1))⟩

/-- Level-adaptive memory kernel (`\S 5.2`, ll. 1821–1848; `\label{alg:emsgs}`): at each round
`t`, observes `k = level φ ε (h (Fin.last t))` and queries `Gfam (depth k)` on `paddedWindow`. -/
noncomputable def levelAdaptiveKernel (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ) (t : ℕ) (h : Fin (t + 1) → Population X N) :
    Population X N → PMF X :=
  let k := level φ ε (h (Fin.last t))
  genKernelToPMF (Gfam (depth k) (paddedWindow (depth k) h))

lemma levelAdaptiveKernel_def (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) (depth : Fin (numLevels φ) → ℕ)
    (t : ℕ) (h : Fin (t + 1) → Population X N) : levelAdaptiveKernel φ ε Gfam depth t h =
      genKernelToPMF (Gfam (depth (level φ ε (h (Fin.last t))))
        (paddedWindow (depth (level φ ε (h (Fin.last t)))) h)) := (rfl)

/-- Path law of the level-adaptive memory process (`\S 5.2`). -/
noncomputable def levelAdaptivePathLaw (ν₀ : Measure (Population X N)) (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) (depth : Fin (numLevels φ) → ℕ)
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) : Measure (ℕ → Population X N) :=
  adaptivePathLaw ν₀ (levelAdaptiveKernel φ ε Gfam depth) M sel

lemma levelAdaptivePathLaw_def (ν₀ : Measure (Population X N)) (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) (depth : Fin (numLevels φ) → ℕ)
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) :
    levelAdaptivePathLaw ν₀ φ ε Gfam depth M sel =
      adaptivePathLaw ν₀ (levelAdaptiveKernel φ ε Gfam depth) M sel := (rfl)

/-- Probability-measure instance for `levelAdaptivePathLaw`. -/
instance instIsProbabilityMeasureLevelAdaptivePathLaw (ν₀ : Measure (Population X N))
    [IsProbabilityMeasure ν₀] (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) (depth : Fin (numLevels φ) → ℕ)
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) :
    IsProbabilityMeasure (levelAdaptivePathLaw ν₀ φ ε Gfam depth M sel) := by
  rw [levelAdaptivePathLaw_def]; infer_instance

/-- Almost-sure convergence and geometric tail of `levelAdaptivePathLaw` under elitism and uniform
positivity at the chosen depths. -/
theorem levelAdaptive_conv [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) (depth : Fin (numLevels φ) → ℕ)
    (hdepth : ∀ k : Fin (numLevels φ), 1 ≤ depth k)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ k : Fin (numLevels φ), HasWindowUniformPositivity (hdepth k) α (Gfam (depth k))) :
    let β : ℝ := batchEscapeProb α M
    0 < β ∧ β ≤ 1 ∧ (∀ T : ℕ, (levelAdaptivePathLaw ν₀ φ ε Gfam depth M sel).real
        {ω : ℕ → Population X N | (T : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} ≤
        (1 - β) ^ T) ∧ (∀ᵐ ω ∂(levelAdaptivePathLaw ν₀ φ ε Gfam depth M sel),
        hittingTime φ ε (fun t ω ↦ ω t) ω < ⊤) ∧
      Integrable (fun ω ↦ (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ))
        (levelAdaptivePathLaw ν₀ φ ε Gfam depth M sel) ∧
      (∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(levelAdaptivePathLaw ν₀ φ ε Gfam depth M sel) ≤ 1 / β) := by
  let F' : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
    fun t h _ ↦ levelAdaptiveKernel φ ε Gfam depth t h (h (Fin.last t))
  rw [levelAdaptivePathLaw_def, show adaptivePathLaw ν₀ (levelAdaptiveKernel φ ε Gfam depth) M sel =
      adaptivePathLaw ν₀ F' M sel by rw [adaptivePathLaw_def, adaptivePathLaw_def]; congr 1]
  refine base_conv_adaptive φ hε hM ν₀ F' sel hsel fun t h _ ↦ ?_
  have hp := (hasWindowUniformPositivity_iff (hdepth (level φ ε (h (Fin.last t))))).mp
    (hpos (level φ ε (h (Fin.last t)))) (paddedWindow (depth (level φ ε (h (Fin.last t)))) h)
  dsimp only [F']; rw [levelAdaptiveKernel_def]; rwa [lastPool_paddedWindow (hdepth _) h] at hp

/-- Level-adaptive non-monotone layered exit-time bound (`\S 5.2`, ll. 1821–1828): using depth
`depth k` while at level `k` bounds expected exit time by
`∑ k ∈ Ico (level φ ε P₀) (targetLevel φ ε), levelSojournTarget (level φ ε P₀) ... M (depth k) k`.
-/
theorem levelAdaptive_nm_exit [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (P₀ : Population X N) (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ) (hdepth : ∀ k : Fin (numLevels φ), 1 ≤ depth k)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ k : Fin (numLevels φ), HasWindowUniformPositivity (hdepth k) α (Gfam (depth k))) :
    let μ := levelAdaptivePathLaw (Measure.dirac P₀) φ ε Gfam depth M sel
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ) ∂μ ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), levelSojournTarget (level φ ε P₀)
        (fun k ↦ strictLearningProfile (hdepth k) φ ε (Gfam (depth k)) k) M (depth k) k := by
  dsimp only
  have hae_fin := (levelAdaptive_conv φ hε hM (Measure.dirac P₀) Gfam depth hdepth sel hsel
    hpos).2.2.2.1
  have hper : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      let μ := adaptivePathLaw (Measure.dirac P₀) (levelAdaptiveKernel φ ε Gfam depth) M sel
      Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)) μ ∧
      (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ) ∂μ ≤ levelSojournTarget
        (level φ ε P₀) (fun k ↦ strictLearningProfile (hdepth k) φ ε (Gfam (depth k)) k)
        M (depth k) k) := by
    intro k hk; rw [Finset.mem_Ico] at hk
    have hpos_m := strictLearningProfile_pos_m_of_uniformFloor (hdepth k) φ hε P₀
      (Gfam (depth k)) (hpos k) hk.1 hk.2
    obtain ⟨_, _, hint_k, hle_k⟩ := adaptivePathLaw_strict_window_sojourn_le φ ε hM P₀
      (levelAdaptiveKernel φ ε Gfam depth) sel hsel (hdepth k) (Gfam (depth k)) hk.1 hk.2
      hpos_m fun t h hk_eq ↦ by rw [levelAdaptiveKernel_def, hk_eq]
    exact ⟨hint_k, hle_k.trans_eq
      (profileExitTime_effectiveLearningProfile_eq (hdepth k) φ ε P₀ (Gfam (depth k)) hM k hpos_m)⟩
  rw [levelAdaptivePathLaw_def, adaptivePathLaw_hittingTime_integral_eq_sum_sojourn φ ε P₀ _ sel
    hsel (by simpa [levelAdaptivePathLaw_def] using hae_fin) fun k hk ↦ (hper k hk).1]
  exact Finset.sum_le_sum fun k hk ↦ (hper k hk).2

private lemma levelAdaptive_exit_le_shared_target [DecidableEq X] (φ : X → ℝ) {ε α : ℝ}
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (P₀ : Population X N)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (ρ : Fin (numLevels φ) → ℕ → ℝ) (hsh : HasStrictSharedProfile φ ε Gfam ρ)
    (depth : Fin (numLevels φ) → ℕ) (hdepth : ∀ k : Fin (numLevels φ), 1 ≤ depth k)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ k : Fin (numLevels φ), HasWindowUniformPositivity (hdepth k) α (Gfam (depth k))) :
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(levelAdaptivePathLaw (Measure.dirac P₀) φ ε Gfam depth M sel) ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        levelSojournTarget (level φ ε P₀) ρ M (depth k) k := by
  refine (levelAdaptive_nm_exit φ hε hM P₀ Gfam depth hdepth sel hsel hpos).trans_eq ?_
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
  simpa [levelSojournTarget_apply] using
    levelSojournTarget_strictLearningProfile_eq_of_hasStrictSharedProfile P₀ hsh (hdepth k) (M := M)
      hk.1 hk.2

/-- Adaptive depth dominates any fixed depth: under
`HasStrictSharedProfile` and uniform positivity, level-adaptive memory achieves the stochastic
exit-time bound `∑ k, levelSojournTarget (level φ ε P₀) ρ M (depth k) k` and weakly dominates
every fixed depth `m₀ ≥ 1`. -/
theorem levelAdaptive_dominates_fixed [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (P₀ : Population X N)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (ρ : Fin (numLevels φ) → ℕ → ℝ) (hsh : HasStrictSharedProfile φ ε Gfam ρ)
    (depth : Fin (numLevels φ) → ℕ) (hdepth : ∀ k : Fin (numLevels φ), 1 ≤ depth k)
    (hopt : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), ∀ n : ℕ, 1 ≤ n →
      levelSojournTarget (level φ ε P₀) ρ M (depth k) k ≤
        levelSojournTarget (level φ ε P₀) ρ M n k)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ k : Fin (numLevels φ), HasWindowUniformPositivity (hdepth k) α (Gfam (depth k))) :
    let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(levelAdaptivePathLaw (Measure.dirac P₀) φ ε Gfam depth M sel) ≤
      ∑ k ∈ s, levelSojournTarget (level φ ε P₀) ρ M (depth k) k ∧ (∀ m₀ : ℕ, 1 ≤ m₀ →
        ∑ k ∈ s, levelSojournTarget (level φ ε P₀) ρ M (depth k) k ≤
          ∑ k ∈ s, levelSojournTarget (level φ ε P₀) ρ M m₀ k) := by
  intro s
  refine ⟨levelAdaptive_exit_le_shared_target φ hε hM P₀ Gfam ρ hsh depth hdepth sel hsel hpos,
    fun m₀ hm₀ ↦ ?_⟩
  by_cases hlt : level φ ε P₀ < targetLevel φ ε
  · have hk0_mem : level φ ε P₀ ∈ s := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
    rw [← Finset.add_sum_erase s _ hk0_mem, ← Finset.add_sum_erase s _ hk0_mem]
    have hrest := sum_profileExitTime_adaptive_le (s.erase (level φ ε P₀)) M ρ depth
      (fun k hk ↦ ⟨hdepth k, fun n hn ↦ by
        simpa [levelSojournTarget_apply, (Finset.mem_erase.mp hk).1] using
          hopt k (Finset.mem_erase.mp hk).2 n hn⟩) hm₀
    have hsum_eq : ∀ d : Fin (numLevels φ) → ℕ,
        ∑ k ∈ s.erase (level φ ε P₀), levelSojournTarget (level φ ε P₀) ρ M (d k) k =
        ∑ k ∈ s.erase (level φ ε P₀), profileExitTime (ρ k) M (d k) := fun d ↦
      Finset.sum_congr rfl fun k hk ↦ by simp [levelSojournTarget_apply, (Finset.mem_erase.mp hk).1]
    rw [hsum_eq depth, hsum_eq (fun _ ↦ m₀)]
    exact add_le_add (hopt (level φ ε P₀) hk0_mem m₀ hm₀) hrest
  · simp [s, Finset.Ico_eq_empty_of_le (not_lt.mp hlt)]

/-- Strict adaptive dominance: when no single fixed depth `m₀ ≥ 1`
simultaneously minimizes `levelSojournTarget (level φ ε P₀) ρ M · k` across all transient levels,
adaptive depth strictly outperforms every fixed depth `m₀ ≥ 1`. -/
theorem levelAdaptive_strict_dominates_fixed [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (P₀ : Population X N)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (ρ : Fin (numLevels φ) → ℕ → ℝ) (hsh : HasStrictSharedProfile φ ε Gfam ρ)
    (depth : Fin (numLevels φ) → ℕ) (hdepth : ∀ k : Fin (numLevels φ), 1 ≤ depth k)
    (hopt : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), ∀ n : ℕ, 1 ≤ n →
      levelSojournTarget (level φ ε P₀) ρ M (depth k) k ≤
        levelSojournTarget (level φ ε P₀) ρ M n k)
    (hno : ¬ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      ∀ n : ℕ, 1 ≤ n → levelSojournTarget (level φ ε P₀) ρ M m₀ k ≤
        levelSojournTarget (level φ ε P₀) ρ M n k)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ k : Fin (numLevels φ), HasWindowUniformPositivity (hdepth k) α (Gfam (depth k))) :
    let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(levelAdaptivePathLaw (Measure.dirac P₀) φ ε Gfam depth M sel) ≤
      ∑ k ∈ s, levelSojournTarget (level φ ε P₀) ρ M (depth k) k ∧ (∀ m₀ : ℕ, 1 ≤ m₀ →
        ∑ k ∈ s, levelSojournTarget (level φ ε P₀) ρ M (depth k) k <
          ∑ k ∈ s, levelSojournTarget (level φ ε P₀) ρ M m₀ k) := by
  intro s
  refine ⟨levelAdaptive_exit_le_shared_target φ hε hM P₀ Gfam ρ hsh depth hdepth sel hsel hpos,
    fun m₀ hm₀ ↦ ?_⟩
  obtain ⟨k₀, hk₀, hlt⟩ : ∃ k ∈ s, levelSojournTarget (level φ ε P₀) ρ M (depth k) k <
      levelSojournTarget (level φ ε P₀) ρ M m₀ k := by
    by_contra hnot; push Not at hnot
    exact hno ⟨m₀, hm₀, fun k hk n hn ↦ (hnot k hk).trans (hopt k hk n hn)⟩
  exact Finset.sum_lt_sum (fun k hk ↦ hopt k hk m₀ hm₀) ⟨k₀, hk₀, hlt⟩

/-- Unique-minimizer specialization of `levelAdaptive_strict_dominates_fixed`: if per-level
minimizers of `levelSojournTarget` are unique and two
transient levels require distinct optimal depths, adaptive depth strictly beats every fixed depth.
-/
theorem levelAdaptive_strict_dominates_fixed_of_unique_mins (φ : X → ℝ) (ε : ℝ) (M : ℕ)
    (P₀ : Population X N) (ρ : Fin (numLevels φ) → ℕ → ℝ) (depth : Fin (numLevels φ) → ℕ)
    (_hdepth : ∀ k : Fin (numLevels φ), 1 ≤ depth k)
    (huniq : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), ∀ n : ℕ, 1 ≤ n → n ≠ depth k →
      levelSojournTarget (level φ ε P₀) ρ M (depth k) k <
        levelSojournTarget (level φ ε P₀) ρ M n k)
    {k₁ k₂ : Fin (numLevels φ)} (hk₁ : k₁ ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε))
    (hk₂ : k₂ ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε)) (hne : depth k₁ ≠ depth k₂) :
    ∀ m₀ : ℕ, 1 ≤ m₀ → ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        levelSojournTarget (level φ ε P₀) ρ M (depth k) k <
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        levelSojournTarget (level φ ε P₀) ρ M m₀ k := by
  intro m₀ hm₀
  refine Finset.sum_lt_sum (fun k hk ↦ (eq_or_ne m₀ (depth k)).elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ (huniq k hk m₀ hm₀ h).le) ?_
  by_cases h1 : m₀ = depth k₁
  · exact ⟨k₂, hk₂, huniq k₂ hk₂ m₀ hm₀ (fun h ↦ hne (h1.symm.trans h))⟩
  · exact ⟨k₁, hk₁, huniq k₁ hk₁ m₀ hm₀ h1⟩

end StrictSharedAndAdaptive

end Papers.arxiv_2607_22211
