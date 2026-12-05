module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21122.ContinuumKernel
public import Papers.arxiv_2608_21122.PopulationPerturbation

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signal and Population-Tree Constants for LABS

This module formalizes the signal-level spacing and slope-jump constants
$(\delta_{\min}, \underline d, \bar d)$, structural and bottom-up induction properties of the
population recursion tree $\mathcal{T}(g)$, the Case A and Case B population re-test windows,
the tree-level constants $(\kappa, \Lambda_{\min}, \Lambda_{\max}, \varrho_0,
\Lambda_{\mathrm{det}})$, interior/exterior $\kappa$-separation on tree nodes and re-test
windows, and uniform perturbation bounds across all non-empty population nodes.

## Main declarations
- `deltaMin`, `dMin`, `dMax`, `deltaMin_pos`, `deltaMin_le_first`, `deltaMin_le_one_sub`,
  `deltaMin_le_sub`, `dMin_pos`, `dMin_le_abs`, `abs_le_dMax`, `dMax_nonneg`: signal spacing
  and slope-jump constants.
- `popTree_mem_root`, `popTree_bounds`, `popTree_closed`, `popTree_induction`,
  `popTree_endpoint_cases`: structural properties and bottom-up induction on `popTree`.
- `popNonemptyNodes`, `popRetestLeft`, `popRetestRight`, `popRetestWindows`,
  `popRetest_caseA_empty`, `popRetest_caseA_both`, `popRetest_caseA_left_empty`,
  `popRetest_caseA_right_empty`, `popRetest_caseB`, `popRetestWindows_spec`: population
  look-ahead re-test windows in Case A and Case B.
- `popKappa`, `popLambdaMin`, `popLambdaMax`, `popMargin`, `popLambdaDet`, `popKappa_pos`,
  `popKappa_le_deltaMin`, `popKappa_le_len`, `popKappa_sep_node`, `popKappa_sep_retest`,
  `popLambdaMin_pos`, `popLambdaMin_le_popAmplitude`, `popAmplitude_le_popLambdaMax`,
  `popMargin_pos`, `popMargin_le_half`, `popMargin_mul_le`, `popLambdaDet_pos`,
  `popLambdaDet_le_popLambdaMin`, `popLambdaDet_le_retest`: node and detection constants.
- `popTree_conseq`: uniform perturbation constants $(\varkappa, \varsigma_0, C_L)$ across all
  non-empty nodes of $\mathcal{T}(g)$.

## Source correspondence
Formalizes Section 4.1 signal constants and Supplement Sections S3.1–S3.2 (`\ref{prop:popexact}`
re-test structure, `\eqref{eq:kappa}`–`\eqref{eq:Lamdet}`, and uniform `\ref{lem:conseq}` across
$\mathcal{T}(g)$) of Piotr Fryzlewicz, *"LABS: Extending the scope of binary segmentation via a
look-ahead device"*, `arXiv:2608.21122v1`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

section SignalConstants

/-- The minimum kink spacing $\delta_{\min} = \min_{0 \le i \le N} (q_{i+1} - q_i)$ with
boundary conventions $q_0 = 0$ and $q_{N+1} = 1$ (equal to $1$ when $N = 0$). -/
def deltaMin {N : ℕ} (q : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin (N + 1) ↦
    (if hiN : i.1 < N then q ⟨i.1, hiN⟩ else 1) -
      (if hi0 : i.1 = 0 then 0 else q ⟨i.1 - 1, by omega⟩)

/-- Definitional unfolding lemma for `deltaMin`. -/
theorem deltaMin_def {N : ℕ} (q : Fin N → ℝ) :
    deltaMin q =
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin (N + 1) ↦
        (if hiN : i.1 < N then q ⟨i.1, hiN⟩ else 1) -
          (if hi0 : i.1 = 0 then 0 else q ⟨i.1 - 1, by omega⟩) := by
  rfl

/-- Strict positivity $\delta_{\min} > 0$ for strictly increasing kinks in $(0, 1)$. -/
theorem deltaMin_pos {N : ℕ} {q : Fin N → ℝ} (hq : StrictMono q)
    (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) : 0 < deltaMin q := by
  rw [deltaMin_def, Finset.lt_inf'_iff]
  intro i _
  by_cases hi0 : i.1 = 0
  · rw [dite_eq_left hi0, sub_zero]
    split_ifs with hiN
    · exact (hq01 ⟨i.1, hiN⟩).1
    · exact zero_lt_one
  · rw [dite_eq_right hi0]
    split_ifs with hiN
    · exact sub_pos.mpr (hq (show (⟨i.1 - 1, by omega⟩ : Fin N) < ⟨i.1, hiN⟩ by
        simp only [Fin.lt_def]; omega))
    · exact sub_pos.mpr (hq01 ⟨i.1 - 1, by omega⟩).2

/-- Lower bound $\delta_{\min} \le q_j$ for every kink $j$ when $q$ is strictly increasing. -/
theorem deltaMin_le_first {N : ℕ} {q : Fin N → ℝ} (hq : StrictMono q) (j : Fin N) :
    deltaMin q ≤ q j := by
  have h0 := Finset.inf'_le (fun i : Fin (N + 1) ↦
    (if hiN : i.1 < N then q ⟨i.1, hiN⟩ else 1) -
      (if hi0 : i.1 = 0 then 0 else q ⟨i.1 - 1, by omega⟩))
    (Finset.mem_univ (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)))
  dsimp only at h0
  rw [dite_eq_left j.pos, dite_eq_left rfl, sub_zero] at h0
  have hj0 : (⟨0, j.pos⟩ : Fin N) ≤ j := Nat.zero_le j.1
  exact (deltaMin_def q ▸ h0).trans (hq.monotone hj0)

/-- Lower bound $\delta_{\min} \le 1 - q_j$ for every kink $j$ when $q$ is strictly increasing. -/
theorem deltaMin_le_one_sub {N : ℕ} {q : Fin N → ℝ} (hq : StrictMono q) (j : Fin N) :
    deltaMin q ≤ 1 - q j := by
  have hN := Finset.inf'_le (fun i : Fin (N + 1) ↦
    (if hiN : i.1 < N then q ⟨i.1, hiN⟩ else 1) -
      (if hi0 : i.1 = 0 then 0 else q ⟨i.1 - 1, by omega⟩))
    (Finset.mem_univ (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)))
  dsimp only at hN
  rw [dite_eq_right (lt_irrefl N), dite_eq_right j.pos.ne'] at hN
  have hj_pos := j.pos
  have hj_lt := j.2
  have hj_le : q j ≤ q ⟨N - 1, by omega⟩ :=
    hq.monotone (by simp only [Fin.le_def]; omega)
  linarith [deltaMin_def q ▸ hN]

/-- Lower bound $\delta_{\min} \le q_j - q_i$ for ordered kinks $i < j$. -/
theorem deltaMin_le_sub {N : ℕ} {q : Fin N → ℝ} (hq : StrictMono q) {i j : Fin N}
    (hij : i < j) : deltaMin q ≤ q j - q i := by
  have hi_lt : i.1 + 1 < N := by have := j.2; simp only [Fin.lt_def] at hij; omega
  have hk := Finset.inf'_le (fun k : Fin (N + 1) ↦
    (if hkN : k.1 < N then q ⟨k.1, hkN⟩ else 1) -
      (if hk0 : k.1 = 0 then 0 else q ⟨k.1 - 1, by omega⟩))
    (Finset.mem_univ (⟨i.1 + 1, by omega⟩ : Fin (N + 1)))
  dsimp only at hk
  rw [dite_eq_left hi_lt, dite_eq_right (Nat.succ_ne_zero i.1)] at hk
  have hnext_le : q ⟨i.1 + 1, hi_lt⟩ ≤ q j :=
    hq.monotone (by simp only [Fin.le_def] at hij ⊢; omega)
  have heq_i : (⟨i.1 + 1 - 1, by omega⟩ : Fin N) = i := Fin.ext (Nat.add_sub_cancel i.1 1)
  rw [heq_i] at hk
  linarith [deltaMin_def q ▸ hk]

/-- Minimum absolute slope jump $\underline d = \min_j |d_j|$ for $N \ge 1$, and $0$ for
$N = 0$. -/
def dMin {N : ℕ} (d : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.inf' h fun j ↦ |d j|
  else 0

/-- Definitional unfolding lemma for `dMin`. -/
theorem dMin_def {N : ℕ} (d : Fin N → ℝ) :
    dMin d =
      if h : (Finset.univ : Finset (Fin N)).Nonempty then
        Finset.univ.inf' h fun j ↦ |d j|
      else 0 := by
  rfl

/-- Maximum absolute slope jump $\bar d = \max_j |d_j|$ for $N \ge 1$, and $0$ for $N = 0$. -/
def dMax {N : ℕ} (d : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.sup' h fun j ↦ |d j|
  else 0

/-- Definitional unfolding lemma for `dMax`. -/
theorem dMax_def {N : ℕ} (d : Fin N → ℝ) :
    dMax d =
      if h : (Finset.univ : Finset (Fin N)).Nonempty then
        Finset.univ.sup' h fun j ↦ |d j|
      else 0 := by
  rfl

/-- Strict positivity $\underline d > 0$ when $N \ge 1$ and all slope jumps are non-zero. -/
theorem dMin_pos {N : ℕ} {d : Fin N → ℝ} (hN : 0 < N) (hd : ∀ j, d j ≠ 0) : 0 < dMin d := by
  have h : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [dMin_def, dite_eq_left h, Finset.lt_inf'_iff]
  intro j _
  exact abs_pos.mpr (hd j)

/-- Pointwise lower bound $\underline d \le |d_j|$ for every kink $j$. -/
theorem dMin_le_abs {N : ℕ} (d : Fin N → ℝ) (j : Fin N) : dMin d ≤ |d j| := by
  have h : (Finset.univ : Finset (Fin N)).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [dMin_def, dite_eq_left h]
  exact Finset.inf'_le (fun i ↦ |d i|) (Finset.mem_univ j)

/-- Pointwise upper bound $|d_j| \le \bar d$ for every kink $j$. -/
theorem abs_le_dMax {N : ℕ} (d : Fin N → ℝ) (j : Fin N) : |d j| ≤ dMax d := by
  have h : (Finset.univ : Finset (Fin N)).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [dMax_def, dite_eq_left h]
  exact Finset.le_sup' (fun i ↦ |d i|) (Finset.mem_univ j)

/-- Non-negativity $\bar d \ge 0$ of the maximum slope-jump magnitude. -/
theorem dMax_nonneg {N : ℕ} (d : Fin N → ℝ) : 0 ≤ dMax d := by
  by_cases h : (Finset.univ : Finset (Fin N)).Nonempty
  · obtain ⟨j, _⟩ := h
    exact (abs_nonneg (d j)).trans (abs_le_dMax d j)
  · rw [dMax_def, dite_eq_right h]

end SignalConstants

section TreeStructure

private lemma popRun_zero {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) :
    popRun q d 0 α β = none :=
  rfl

private lemma popRun_succ_of_not_nonempty {N : ℕ} {q d : Fin N → ℝ} {k : ℕ} {α β : ℝ}
    (hV : ¬ (popLiveKinks q α β).Nonempty) :
    popRun q d (k + 1) α β = some (∅, {(α, β)}) :=
  ite_eq_right hV

private lemma popRun_succ_of_nonempty {N : ℕ} {q d : Fin N → ℝ} {k : ℕ} {α β : ℝ}
    (hV : (popLiveKinks q α β).Nonempty) :
    popRun q d (k + 1) α β =
      (let c := popArgmax q d α β
       match popRun q d k α c, popRun q d k c β with
       | some (L, TL), some (R, TR) =>
         let T := insert (α, β) (TL ∪ TR)
         if L.Nonempty ∨ R.Nonempty then
           let α' := if hL : L.Nonempty then L.max' hL else α
           let β' := if hR : R.Nonempty then R.min' hR else β
           if (popLiveKinks q α' β').Nonempty then
             some (L ∪ {popArgmax q d α' β'} ∪ R, T)
           else
             some (L ∪ R, T)
         else
           some ({c}, T)
       | _, _ => none) :=
  ite_eq_left hV

private lemma popRun_mono' {N : ℕ} (q d : Fin N → ℝ) {fuel₁ fuel₂ : ℕ} (hle : fuel₁ ≤ fuel₂)
    {α β : ℝ} {res : Finset ℝ × Finset (ℝ × ℝ)} (hrun : popRun q d fuel₁ α β = some res) :
    popRun q d fuel₂ α β = some res := by
  induction fuel₁ generalizing fuel₂ α β res with
  | zero => rw [popRun_zero] at hrun; cases hrun
  | succ k ih =>
      obtain ⟨m, rfl⟩ : ∃ m, fuel₂ = m + 1 := ⟨fuel₂ - 1, by omega⟩
      have hkm : k ≤ m := by omega
      by_cases hV : (popLiveKinks q α β).Nonempty
      · rw [popRun_succ_of_nonempty hV] at hrun ⊢
        dsimp only at hrun ⊢
        cases hL : popRun q d k α (popArgmax q d α β) with
        | none => rw [hL] at hrun; simp at hrun
        | some pL =>
            cases hR : popRun q d k (popArgmax q d α β) β with
            | none => rw [hL, hR] at hrun; simp at hrun
            | some pR => rw [hL, hR] at hrun; rw [ih hkm hL, ih hkm hR]; exact hrun
      · rw [popRun_succ_of_not_nonempty hV] at hrun ⊢; exact hrun

private lemma popRun_mem_tree' {N : ℕ} (q d : Fin N → ℝ) {fuel : ℕ} {α β : ℝ}
    {S : Finset ℝ} {T : Finset (ℝ × ℝ)} (hrun : popRun q d fuel α β = some (S, T)) :
    (α, β) ∈ T := by
  cases fuel with
  | zero => rw [popRun_zero] at hrun; cases hrun
  | succ k =>
      by_cases hV : (popLiveKinks q α β).Nonempty
      · rw [popRun_succ_of_nonempty hV] at hrun; dsimp only at hrun
        cases hL : popRun q d k α (popArgmax q d α β) with
        | none => rw [hL] at hrun; simp at hrun
        | some pL =>
            cases hR : popRun q d k (popArgmax q d α β) β with
            | none => rw [hL, hR] at hrun; simp at hrun
            | some pR =>
                rw [hL, hR] at hrun; dsimp only at hrun
                split_ifs at hrun <;> cases hrun <;> exact Finset.mem_insert_self _ _
      · rw [popRun_succ_of_not_nonempty hV] at hrun
        cases hrun
        exact Finset.mem_singleton_self _

private lemma popRun_eq_of_popTree' {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d) :
    ∃ fuel, popRun q d fuel 0 1 = some (pop q d 0 1, popTree q d) := by
  classical
  have hterm₀ : ∃ fuel, (popRun q d fuel 0 1).isSome := PopTerminates_def q d |>.mp hterm
  obtain ⟨res₂, hres₂⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hterm₀)
  have htree : popTree q d = res₂.2 := by
    have htree_def : popTree q d = (Option.get _ (Classical.choose_spec hterm)).2 :=
      dite_eq_left hterm
    rw [htree_def]
    obtain ⟨res₃, hres₃⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hterm)
    have heq23 : res₂ = res₃ := Option.some.inj
      ((popRun_mono' q d (le_max_left _ _) hres₂).symm.trans
        (popRun_mono' q d (le_max_right _ _) hres₃))
    simp only [hres₃, Option.get_some, heq23]
  have hpop : pop q d 0 1 = res₂.1 := by
    have hpop_def : pop q d 0 1 = (Option.get _ (Classical.choose_spec hterm₀)).1 :=
      dite_eq_left hterm₀
    rw [hpop_def]; simp only [hres₂, Option.get_some]
  refine ⟨Classical.choose hterm₀, ?_⟩
  rw [hres₂, hpop, htree]

private lemma popRun_split {N : ℕ} {q d : Fin N → ℝ} {k : ℕ} {α₀ β₀ : ℝ}
    {S : Finset ℝ} {T : Finset (ℝ × ℝ)} (hV : (popLiveKinks q α₀ β₀).Nonempty)
    (hrun : popRun q d (k + 1) α₀ β₀ = some (S, T)) :
    ∃ L TL R TR,
      popRun q d k α₀ (popArgmax q d α₀ β₀) = some (L, TL) ∧
      popRun q d k (popArgmax q d α₀ β₀) β₀ = some (R, TR) ∧
      T = insert (α₀, β₀) (TL ∪ TR) := by
  rw [popRun_succ_of_nonempty hV] at hrun; dsimp only at hrun
  cases hL : popRun q d k α₀ (popArgmax q d α₀ β₀) with
  | none => rw [hL] at hrun; simp at hrun
  | some pL =>
      cases hR : popRun q d k (popArgmax q d α₀ β₀) β₀ with
      | none => rw [hL, hR] at hrun; simp at hrun
      | some pR =>
          rcases pL with ⟨L, TL⟩; rcases pR with ⟨R, TR⟩
          rw [hL, hR] at hrun; dsimp only at hrun
          refine ⟨L, TL, R, TR, rfl, rfl, ?_⟩
          split_ifs at hrun <;> cases hrun <;> rfl

/-- The root interval $(0, 1)$ belongs to $\mathcal{T}(g)$ whenever `PopTerminates q d` holds. -/
theorem popTree_mem_root {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d) :
    (0, 1) ∈ popTree q d := by
  obtain ⟨fuel, hrun⟩ := popRun_eq_of_popTree' hterm
  exact popRun_mem_tree' q d hrun

/-- Every window $(\alpha, \beta) \in \mathcal{T}(g)$ satisfies $0 \le \alpha < \beta \le 1$. -/
theorem popTree_bounds {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) :
    ∀ p ∈ popTree q d, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
  suffices haux : ∀ (fuel : ℕ) {α₀ β₀ : ℝ} {S : Finset ℝ} {T : Finset (ℝ × ℝ)},
      0 ≤ α₀ → α₀ < β₀ → β₀ ≤ 1 → popRun q d fuel α₀ β₀ = some (S, T) →
      ∀ p ∈ T, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 by
    obtain ⟨fuel, hrun⟩ := popRun_eq_of_popTree' hterm
    exact haux fuel le_rfl zero_lt_one le_rfl hrun
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hrun; rw [popRun_zero] at hrun; cases hrun
  | succ k ih =>
      intro α₀ β₀ S T hα0 hαβ hβ1 hrun
      by_cases hV : (popLiveKinks q α₀ β₀).Nonempty
      · obtain ⟨L, TL, R, TR, hL, hR, rfl⟩ := popRun_split hV hrun
        have hc := (popArgmax_mem hαβ hq hd hV).1
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hsub
        · exact ⟨hα0, hαβ, hβ1⟩
        · rcases Finset.mem_union.mp hsub with hpL | hpR
          · exact ih hα0 hc.1 (hc.2.le.trans hβ1) hL p hpL
          · exact ih (hα0.trans hc.1.le) hc.2 hβ1 hR p hpR
      · rw [popRun_succ_of_not_nonempty hV] at hrun; cases hrun
        intro p hp; rw [Finset.mem_singleton.mp hp]; exact ⟨hα0, hαβ, hβ1⟩

/-- The population tree $\mathcal{T}(g)$ is closed under population LABS splits from $(0, 1)$. -/
theorem popTree_closed {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d) :
    IsPopClosed q d 0 1 (popTree q d) := by
  suffices haux : ∀ (fuel : ℕ) {α₀ β₀ : ℝ} {S : Finset ℝ} {T : Finset (ℝ × ℝ)},
      popRun q d fuel α₀ β₀ = some (S, T) → IsPopClosed q d α₀ β₀ T by
    obtain ⟨fuel, hrun⟩ := popRun_eq_of_popTree' hterm
    exact haux fuel hrun
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hrun; rw [popRun_zero] at hrun; cases hrun
  | succ k ih =>
      intro α₀ β₀ S T hrun
      rw [IsPopClosed_def]
      refine ⟨popRun_mem_tree' q d hrun, fun α β hmem hV_node ↦ ?_⟩
      by_cases hV : (popLiveKinks q α₀ β₀).Nonempty
      · obtain ⟨L, TL, R, TR, hL, hR, hTeq⟩ := popRun_split hV hrun
        rw [hTeq] at hmem ⊢
        rcases Finset.mem_insert.mp hmem with hroot | hsub
        · cases hroot
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (popRun_mem_tree' q d hL)),
            Finset.mem_insert_of_mem (Finset.mem_union_right _ (popRun_mem_tree' q d hR))⟩
        · rcases Finset.mem_union.mp hsub with hpL | hpR
          · obtain ⟨hc1, hc2⟩ := ((IsPopClosed_def q d _ _ _).mp (ih hL)).2 α β hpL hV_node
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hc1),
              Finset.mem_insert_of_mem (Finset.mem_union_left _ hc2)⟩
          · obtain ⟨hc1, hc2⟩ := ((IsPopClosed_def q d _ _ _).mp (ih hR)).2 α β hpR hV_node
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hc1),
              Finset.mem_insert_of_mem (Finset.mem_union_right _ hc2)⟩
      · rw [popRun_succ_of_not_nonempty hV] at hrun; cases hrun
        rw [Finset.mem_singleton] at hmem; cases hmem; exact absurd hV_node hV

/-- Bottom-up induction principle over nodes $(\alpha, \beta) \in \mathcal{T}(g)$. -/
theorem popTree_induction {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    {P : ℝ → ℝ → Prop}
    (hbase : ∀ α β, (α, β) ∈ popTree q d → popLiveKinks q α β = ∅ → P α β)
    (hstep : ∀ α β, (α, β) ∈ popTree q d → (popLiveKinks q α β).Nonempty →
      P α (popArgmax q d α β) → P (popArgmax q d α β) β → P α β) :
    ∀ α β, (α, β) ∈ popTree q d → P α β := by
  suffices haux : ∀ (fuel : ℕ) {α₀ β₀ : ℝ} {S : Finset ℝ} {T : Finset (ℝ × ℝ)},
      popRun q d fuel α₀ β₀ = some (S, T) → T ⊆ popTree q d →
      ∀ α β, (α, β) ∈ T → P α β by
    obtain ⟨fuel, hrun⟩ := popRun_eq_of_popTree' hterm
    exact haux fuel hrun Finset.Subset.rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hrun; rw [popRun_zero] at hrun; cases hrun
  | succ k ih =>
      intro α₀ β₀ S T hrun hsub
      by_cases hV : (popLiveKinks q α₀ β₀).Nonempty
      · obtain ⟨L, TL, R, TR, hL, hR, rfl⟩ := popRun_split hV hrun
        have hsubL : TL ⊆ popTree q d := fun p hp ↦
          hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))
        have hsubR : TR ⊆ popTree q d := fun p hp ↦
          hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))
        have ihL := ih hL hsubL
        have ihR := ih hR hsubR
        intro α β hmem
        rcases Finset.mem_insert.mp hmem with hroot | hchild
        · cases hroot
          exact hstep α₀ β₀ (hsub (Finset.mem_insert_self _ _)) hV
            (ihL α₀ _ (popRun_mem_tree' q d hL)) (ihR _ β₀ (popRun_mem_tree' q d hR))
        · rcases Finset.mem_union.mp hchild with hpL | hpR
          · exact ihL α β hpL
          · exact ihR α β hpR
      · rw [popRun_succ_of_not_nonempty hV] at hrun; cases hrun
        intro α β hmem; rw [Finset.mem_singleton] at hmem; cases hmem
        exact hbase α₀ β₀ (hsub (Finset.mem_singleton_self _))
          (Finset.not_nonempty_iff_eq_empty.mp hV)

/-- Endpoint classification for $\mathcal{T}(g)$: every endpoint of a node in $\mathcal{T}(g)$
is $0$, $1$, a kink $q_l$, or $c(p)$ at a non-empty node $p \in \mathcal{T}(g)$. -/
theorem popTree_endpoint_cases {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    {α β : ℝ} (hmem : (α, β) ∈ popTree q d) {x : ℝ} (hx : x ∈ ({α, β} : Set ℝ)) :
    x = 0 ∨ x = 1 ∨ (∃ l, x = q l) ∨
      ∃ p ∈ popTree q d, (popLiveKinks q p.1 p.2).Nonempty ∧ x = popArgmax q d p.1 p.2 := by
  let E : ℝ → Prop := fun y ↦ y = 0 ∨ y = 1 ∨ (∃ l, y = q l) ∨
    ∃ p ∈ popTree q d, (popLiveKinks q p.1 p.2).Nonempty ∧ y = popArgmax q d p.1 p.2
  suffices haux : ∀ (fuel : ℕ) {α₀ β₀ : ℝ} {S : Finset ℝ} {T : Finset (ℝ × ℝ)},
      E α₀ → E β₀ → popRun q d fuel α₀ β₀ = some (S, T) → T ⊆ popTree q d →
      ∀ p ∈ T, E p.1 ∧ E p.2 by
    obtain ⟨fuel, hrun⟩ := popRun_eq_of_popTree' hterm
    obtain ⟨hα, hβ⟩ := haux fuel (Or.inl rfl) (Or.inr (Or.inl rfl)) hrun Finset.Subset.rfl
      (α, β) hmem
    rcases Set.mem_insert_iff.mp hx with rfl | hxβ
    · exact hα
    · rw [Set.mem_singleton_iff.mp hxβ]; exact hβ
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hrun; rw [popRun_zero] at hrun; cases hrun
  | succ k ih =>
      intro α₀ β₀ S T hEα hEβ hrun hsub
      by_cases hV : (popLiveKinks q α₀ β₀).Nonempty
      · obtain ⟨L, TL, R, TR, hL, hR, rfl⟩ := popRun_split hV hrun
        have hEc : E (popArgmax q d α₀ β₀) :=
          Or.inr (Or.inr (Or.inr ⟨(α₀, β₀), hsub (Finset.mem_insert_self _ _), hV, rfl⟩))
        have hsubL : TL ⊆ popTree q d := fun p hp ↦
          hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))
        have hsubR : TR ⊆ popTree q d := fun p hp ↦
          hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hchild
        · exact ⟨hEα, hEβ⟩
        · rcases Finset.mem_union.mp hchild with hpL | hpR
          · exact ih hEα hEc hL hsubL p hpL
          · exact ih hEc hEβ hR hsubR p hpR
      · rw [popRun_succ_of_not_nonempty hV] at hrun; cases hrun
        intro p hp; rw [Finset.mem_singleton.mp hp]; exact ⟨hEα, hEβ⟩

end TreeStructure

section RetestWindows

/-- The subset of population tree nodes $(\alpha, \beta) \in \mathcal{T}(g)$ whose live-kink
set $V(\alpha, \beta)$ is non-empty. -/
def popNonemptyNodes {N : ℕ} (q d : Fin N → ℝ) : Finset (ℝ × ℝ) :=
  (popTree q d).filter fun p ↦ (popLiveKinks q p.1 p.2).Nonempty

/-- Definitional unfolding lemma for `popNonemptyNodes`. -/
theorem popNonemptyNodes_def {N : ℕ} (q d : Fin N → ℝ) :
    popNonemptyNodes q d = (popTree q d).filter fun p ↦ (popLiveKinks q p.1 p.2).Nonempty := by
  rfl

/-- Membership characterization for `popNonemptyNodes`. -/
@[simp, grind =]
theorem mem_popNonemptyNodes {N : ℕ} {q d : Fin N → ℝ} {p : ℝ × ℝ} :
    p ∈ popNonemptyNodes q d ↔ p ∈ popTree q d ∧ (popLiveKinks q p.1 p.2).Nonempty := by
  simp [popNonemptyNodes]

/-- Left endpoint $\alpha'$ of the population look-ahead re-test window at node
$(\alpha, \beta)$. -/
def popRetestLeft {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) : ℝ :=
  if hL : ((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty then
    ((popLiveKinks q α (popArgmax q d α β)).image q).max' hL
  else α

/-- Definitional unfolding lemma for `popRetestLeft`. -/
theorem popRetestLeft_def {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) :
    popRetestLeft q d α β =
      if hL : ((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty then
        ((popLiveKinks q α (popArgmax q d α β)).image q).max' hL
      else α := by
  rfl

/-- Right endpoint $\beta'$ of the population look-ahead re-test window at node
$(\alpha, \beta)$. -/
def popRetestRight {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) : ℝ :=
  if hR : ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty then
    ((popLiveKinks q (popArgmax q d α β) β).image q).min' hR
  else β

/-- Definitional unfolding lemma for `popRetestRight`. -/
theorem popRetestRight_def {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) :
    popRetestRight q d α β =
      if hR : ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty then
        ((popLiveKinks q (popArgmax q d α β) β).image q).min' hR
      else β := by
  rfl

/-- The finite set of Case B one-kink population re-test windows $(\alpha', \beta')$ generated
across non-empty nodes of $\mathcal{T}(g)$. -/
def popRetestWindows {N : ℕ} (q d : Fin N → ℝ) : Finset (ℝ × ℝ) :=
  ((popNonemptyNodes q d).filter fun p ↦
    (((popLiveKinks q p.1 (popArgmax q d p.1 p.2)).image q).Nonempty ∨
      ((popLiveKinks q (popArgmax q d p.1 p.2) p.2).image q).Nonempty) ∧
      ∃ j ∈ popLiveKinks q p.1 p.2, q j = popArgmax q d p.1 p.2).image
    fun p ↦ (popRetestLeft q d p.1 p.2, popRetestRight q d p.1 p.2)

/-- Definitional unfolding lemma for `popRetestWindows`. -/
theorem popRetestWindows_def {N : ℕ} (q d : Fin N → ℝ) :
    popRetestWindows q d =
      ((popNonemptyNodes q d).filter fun p ↦
        (((popLiveKinks q p.1 (popArgmax q d p.1 p.2)).image q).Nonempty ∨
          ((popLiveKinks q (popArgmax q d p.1 p.2) p.2).image q).Nonempty) ∧
          ∃ j ∈ popLiveKinks q p.1 p.2, q j = popArgmax q d p.1 p.2).image
        fun p ↦ (popRetestLeft q d p.1 p.2, popRetestRight q d p.1 p.2) := by
  rfl

private lemma popRetest_sandwich {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ} (hαβ : α < β)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) (hV : (popLiveKinks q α β).Nonempty) :
    α ≤ popRetestLeft q d α β ∧ popRetestLeft q d α β < popArgmax q d α β ∧
      popArgmax q d α β < popRetestRight q d α β ∧ popRetestRight q d α β ≤ β := by
  have hc := (popArgmax_mem hαβ hq hd hV).1
  have hL_bd : α ≤ popRetestLeft q d α β ∧ popRetestLeft q d α β < popArgmax q d α β := by
    rw [popRetestLeft_def]
    by_cases hL : ((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty
    · rw [dite_eq_left hL]
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hL)
      rw [← heq]; exact ⟨(mem_popLiveKinks.mp hj).1.le, (mem_popLiveKinks.mp hj).2⟩
    · rw [dite_eq_right hL]; exact ⟨le_rfl, hc.1⟩
  have hR_bd : popArgmax q d α β < popRetestRight q d α β ∧ popRetestRight q d α β ≤ β := by
    rw [popRetestRight_def]
    by_cases hR : ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty
    · rw [dite_eq_left hR]
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hR)
      rw [← heq]; exact ⟨(mem_popLiveKinks.mp hj).1, (mem_popLiveKinks.mp hj).2.le⟩
    · rw [dite_eq_right hR]; exact ⟨hc.2, le_rfl⟩
  exact ⟨hL_bd.1, hL_bd.2, hR_bd.1, hR_bd.2⟩

private lemma mem_popLiveKinks_retest_iff {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ} (hαβ : α < β)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) (hV : (popLiveKinks q α β).Nonempty) (j : Fin N) :
    j ∈ popLiveKinks q (popRetestLeft q d α β) (popRetestRight q d α β) ↔
      q j = popArgmax q d α β := by
  obtain ⟨hαL, hLc, hcR, hRβ⟩ := popRetest_sandwich hαβ hq hd hV
  rw [mem_popLiveKinks]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun heq ↦ ⟨heq ▸ hLc, heq ▸ hcR⟩⟩
  rcases lt_trichotomy (q j) (popArgmax q d α β) with hlt | heq | hgt
  · have hjL : q j ∈ (popLiveKinks q α (popArgmax q d α β)).image q :=
      Finset.mem_image_of_mem q (mem_popLiveKinks.mpr ⟨hαL.trans_lt h1, hlt⟩)
    have hLne : ((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty := ⟨q j, hjL⟩
    have hle : q j ≤ popRetestLeft q d α β := by
      rw [popRetestLeft_def, dite_eq_left hLne]; exact Finset.le_max' _ _ hjL
    linarith
  · exact heq
  · have hjR : q j ∈ (popLiveKinks q (popArgmax q d α β) β).image q :=
      Finset.mem_image_of_mem q (mem_popLiveKinks.mpr ⟨hgt, h2.trans_le hRβ⟩)
    have hRne : ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty := ⟨q j, hjR⟩
    have hge : popRetestRight q d α β ≤ q j := by
      rw [popRetestRight_def, dite_eq_left hRne]; exact Finset.min'_le _ _ hjR
    linarith

/-- Case A re-test emptiness: when no live kink of $(\alpha, \beta)$ equals $c(\alpha, \beta)$,
the population re-test window $(\alpha', \beta')$ contains no live kinks. -/
theorem popRetest_caseA_empty {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ} (hαβ : α < β)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) (hV : (popLiveKinks q α β).Nonempty)
    (hcaseA : ∀ j ∈ popLiveKinks q α β, q j ≠ popArgmax q d α β) :
    popLiveKinks q (popRetestLeft q d α β) (popRetestRight q d α β) = ∅ := by
  obtain ⟨hαL, hLc, hcR, hRβ⟩ := popRetest_sandwich hαβ hq hd hV
  ext j
  simp only [mem_popLiveKinks_retest_iff hαβ hq hd hV, Finset.notMem_empty, iff_false]
  intro heq
  exact hcaseA j (mem_popLiveKinks.mpr ⟨hαL.trans_lt (heq ▸ hLc), (heq ▸ hcR).trans_le hRβ⟩) heq

/-- Case A with both child kink sets non-empty: $\alpha' = q_{j_a}$ and $\beta' = q_{j_b}$ for
consecutive kinks $j_b = j_a + 1$. -/
theorem popRetest_caseA_both {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ} (hq : StrictMono q)
    (hcaseA : ∀ j ∈ popLiveKinks q α β, q j ≠ popArgmax q d α β)
    (hL : ((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty)
    (hR : ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty) :
    ∃ ja ∈ popLiveKinks q α (popArgmax q d α β),
      ∃ jb ∈ popLiveKinks q (popArgmax q d α β) β,
        popRetestLeft q d α β = q ja ∧ popRetestRight q d α β = q jb ∧ jb.1 = ja.1 + 1 := by
  have hL_eq :
      popRetestLeft q d α β = ((popLiveKinks q α (popArgmax q d α β)).image q).max' hL := by
    rw [popRetestLeft_def, dite_eq_left hL]
  have hR_eq :
      popRetestRight q d α β = ((popLiveKinks q (popArgmax q d α β) β).image q).min' hR := by
    rw [popRetestRight_def, dite_eq_left hR]
  obtain ⟨ja, hja, hqja⟩ := Finset.mem_image.mp (Finset.max'_mem _ hL)
  obtain ⟨jb, hjb, hqjb⟩ := Finset.mem_image.mp (Finset.min'_mem _ hR)
  refine ⟨ja, hja, jb, hjb, hL_eq.trans hqja.symm, hR_eq.trans hqjb.symm, ?_⟩
  have hja_lt_jb : ja < jb :=
    hq.lt_iff_lt.mp ((mem_popLiveKinks.mp hja).2.trans (mem_popLiveKinks.mp hjb).1)
  have hle : ja.1 + 1 ≤ jb.1 := by simp only [Fin.lt_def] at hja_lt_jb; omega
  by_contra hne
  have hlt : ja.1 + 1 < jb.1 := Nat.lt_of_le_of_ne hle (Ne.symm hne)
  let jm : Fin N := ⟨ja.1 + 1, lt_trans hlt jb.2⟩
  have hja_jm : q ja < q jm := hq (by simp only [Fin.lt_def, jm]; omega)
  have hjm_jb : q jm < q jb := hq (by simp only [Fin.lt_def, jm]; omega)
  have hjm_V : jm ∈ popLiveKinks q α β := mem_popLiveKinks.mpr
    ⟨(mem_popLiveKinks.mp hja).1.trans hja_jm, hjm_jb.trans (mem_popLiveKinks.mp hjb).2⟩
  rcases lt_trichotomy (q jm) (popArgmax q d α β) with hmc | hmc | hmc
  · have hle_max : q jm ≤ ((popLiveKinks q α (popArgmax q d α β)).image q).max' hL :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem q (mem_popLiveKinks.mpr
        ⟨(mem_popLiveKinks.mp hja).1.trans hja_jm, hmc⟩))
    linarith [hqja]
  · exact hcaseA jm hjm_V hmc
  · have hmin_le : ((popLiveKinks q (popArgmax q d α β) β).image q).min' hR ≤ q jm :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem q (mem_popLiveKinks.mpr
        ⟨hmc, hjm_jb.trans (mem_popLiveKinks.mp hjb).2⟩))
    linarith [hqjb]

/-- Case A with empty left child kink set: $\alpha' = \alpha$ and $\beta'$ equals the smallest
live kink in $(\alpha, \beta)$. -/
theorem popRetest_caseA_left_empty {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ} (hαβ : α < β)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) (hV : (popLiveKinks q α β).Nonempty)
    (hcaseA : ∀ j ∈ popLiveKinks q α β, q j ≠ popArgmax q d α β)
    (hL : (popLiveKinks q α (popArgmax q d α β)).image q = ∅) :
    popRetestLeft q d α β = α ∧
      ∃ jmin ∈ popLiveKinks q α β, popRetestRight q d α β = q jmin ∧
        ∀ j ∈ popLiveKinks q α β, q jmin ≤ q j := by
  have hc := (popArgmax_mem hαβ hq hd hV).1
  have hL_not : ¬ ((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty := by rw [hL]; simp
  have hleft : popRetestLeft q d α β = α := by
    rw [popRetestLeft_def, dite_eq_right hL_not]
  have hVR_eq : popLiveKinks q (popArgmax q d α β) β = popLiveKinks q α β := by
    ext j; simp only [mem_popLiveKinks]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hc.1.trans h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
    rcases lt_trichotomy (q j) (popArgmax q d α β) with hlt | heq | hgt
    · exact absurd ⟨q j, Finset.mem_image_of_mem q (mem_popLiveKinks.mpr ⟨h1, hlt⟩)⟩ hL_not
    · exact absurd heq (hcaseA j (mem_popLiveKinks.mpr ⟨h1, h2⟩))
    · exact hgt
  have hRne : ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty := by
    rw [hVR_eq]; exact hV.image q
  have hright :
      popRetestRight q d α β = ((popLiveKinks q (popArgmax q d α β) β).image q).min' hRne := by
    rw [popRetestRight_def, dite_eq_left hRne]
  obtain ⟨jmin, hjmin, hqjmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ hRne)
  refine ⟨hleft, jmin, hVR_eq ▸ hjmin, hright.trans hqjmin.symm, fun j hj ↦ ?_⟩
  rw [hqjmin]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem q (hVR_eq.symm ▸ hj))

/-- Case A with empty right child kink set: $\beta' = \beta$ and $\alpha'$ equals the largest
live kink in $(\alpha, \beta)$. -/
theorem popRetest_caseA_right_empty {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ} (hαβ : α < β)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) (hV : (popLiveKinks q α β).Nonempty)
    (hcaseA : ∀ j ∈ popLiveKinks q α β, q j ≠ popArgmax q d α β)
    (hR : (popLiveKinks q (popArgmax q d α β) β).image q = ∅) :
    popRetestRight q d α β = β ∧
      ∃ jmax ∈ popLiveKinks q α β, popRetestLeft q d α β = q jmax ∧
        ∀ j ∈ popLiveKinks q α β, q j ≤ q jmax := by
  have hc := (popArgmax_mem hαβ hq hd hV).1
  have hR_not : ¬ ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty := by rw [hR]; simp
  have hright : popRetestRight q d α β = β := by
    rw [popRetestRight_def, dite_eq_right hR_not]
  have hVL_eq : popLiveKinks q α (popArgmax q d α β) = popLiveKinks q α β := by
    ext j; simp only [mem_popLiveKinks]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hc.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
    rcases lt_trichotomy (q j) (popArgmax q d α β) with hlt | heq | hgt
    · exact hlt
    · exact absurd heq (hcaseA j (mem_popLiveKinks.mpr ⟨h1, h2⟩))
    · exact absurd ⟨q j, Finset.mem_image_of_mem q (mem_popLiveKinks.mpr ⟨hgt, h2⟩)⟩ hR_not
  have hLne : ((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty := by
    rw [hVL_eq]; exact hV.image q
  have hleft :
      popRetestLeft q d α β = ((popLiveKinks q α (popArgmax q d α β)).image q).max' hLne := by
    rw [popRetestLeft_def, dite_eq_left hLne]
  obtain ⟨jmax, hjmax, hqjmax⟩ := Finset.mem_image.mp (Finset.max'_mem _ hLne)
  refine ⟨hright, jmax, hVL_eq ▸ hjmax, hleft.trans hqjmax.symm, fun j hj ↦ ?_⟩
  rw [hqjmax]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem q (hVL_eq.symm ▸ hj))

private lemma finset_mem_image_filter_pair {S : Finset (ℝ × ℝ)}
    (Q : ℝ → ℝ → Prop) [DecidablePred fun p : ℝ × ℝ ↦ Q p.1 p.2]
    (L R : ℝ → ℝ → ℝ) {α β : ℝ} (hS : (α, β) ∈ S) (hQ : Q α β) :
    (L α β, R α β) ∈
      (S.filter fun p ↦ Q p.1 p.2).image (fun p ↦ (L p.1 p.2, R p.1 p.2)) :=
  Finset.mem_image_of_mem (fun p ↦ (L p.1 p.2, R p.1 p.2)) (Finset.mem_filter.mpr ⟨hS, hQ⟩)

/-- Case B re-test isolation: when $c(\alpha, \beta) = q_{j^*}$ for $j^* \in V(\alpha, \beta)$
and at least one child live-kink set is non-empty, $(\alpha', \beta')$ belongs to
`popRetestWindows q d`, satisfies $0 \le \alpha' < \beta' \le 1$, and isolates $j^*$. -/
theorem popRetest_caseB {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) {α β : ℝ} (hmem : (α, β) ∈ popTree q d)
    (hLR : ((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty ∨
      ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty)
    {jstar : Fin N} (hjstar : jstar ∈ popLiveKinks q α β)
    (hc_eq : q jstar = popArgmax q d α β) :
    (popRetestLeft q d α β, popRetestRight q d α β) ∈ popRetestWindows q d ∧
      (0 ≤ popRetestLeft q d α β ∧ popRetestLeft q d α β < popRetestRight q d α β ∧
        popRetestRight q d α β ≤ 1) ∧
      popLiveKinks q (popRetestLeft q d α β) (popRetestRight q d α β) = {jstar} := by
  have hV : (popLiveKinks q α β).Nonempty := ⟨jstar, hjstar⟩
  obtain ⟨hα0, hαβ, hβ1⟩ := popTree_bounds hterm hq hd (α, β) hmem
  obtain ⟨hαL, hLc, hcR, hRβ⟩ := popRetest_sandwich hαβ hq hd hV
  have hw_mem : (popRetestLeft q d α β, popRetestRight q d α β) ∈ popRetestWindows q d := by
    rw [popRetestWindows_def]
    exact finset_mem_image_filter_pair
      (fun a b ↦ (((popLiveKinks q a (popArgmax q d a b)).image q).Nonempty ∨
        ((popLiveKinks q (popArgmax q d a b) b).image q).Nonempty) ∧
        ∃ j ∈ popLiveKinks q a b, q j = popArgmax q d a b)
      (popRetestLeft q d) (popRetestRight q d)
      (mem_popNonemptyNodes.mpr ⟨hmem, hV⟩) ⟨hLR, jstar, hjstar, hc_eq⟩
  refine ⟨hw_mem, ⟨hα0.trans hαL, hLc.trans hcR, hRβ.trans hβ1⟩, ?_⟩
  ext j
  rw [mem_popLiveKinks_retest_iff hαβ hq hd hV, Finset.mem_singleton, ← hc_eq]
  exact hq.injective.eq_iff

/-- Every window in `popRetestWindows q d` lies in $[0, 1]$ with $\alpha' < \beta'$ and has a
singleton live-kink set. -/
theorem popRetestWindows_spec {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) {α' β' : ℝ}
    (hw : (α', β') ∈ popRetestWindows q d) :
    (0 ≤ α' ∧ α' < β' ∧ β' ≤ 1) ∧ ∃ jstar, popLiveKinks q α' β' = {jstar} := by
  rw [popRetestWindows_def] at hw
  obtain ⟨⟨α, β⟩, hp_flt, hp_eq⟩ := Finset.mem_image.mp hw
  obtain ⟨hp_ne, hLR, jstar, hjstar, hc_eq⟩ := Finset.mem_filter.mp hp_flt
  obtain ⟨hmem, _⟩ := mem_popNonemptyNodes.mp hp_ne
  obtain ⟨_, hbds, hsing⟩ := popRetest_caseB hterm hq hd hmem hLR hjstar hc_eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
  exact ⟨hbds, jstar, hsing⟩

end RetestWindows

section NodeConstants

/-- The tree separation constant $\kappa$ bounding kink-to-endpoint and non-coincident
split-to-kink distances across $\mathcal{T}(g)$, together with $\delta_{\min}$. -/
def popKappa {N : ℕ} (q d : Fin N → ℝ) : ℝ :=
  let S₁ := (popTree q d).biUnion fun p ↦
    (popLiveKinks q p.1 p.2).biUnion fun j ↦ {q j - p.1, p.2 - q j}
  let S₂ := (popNonemptyNodes q d).biUnion fun p ↦
    (Finset.univ.filter fun l : Fin N ↦ popArgmax q d p.1 p.2 ≠ q l).image fun l ↦
      |popArgmax q d p.1 p.2 - q l|
  (insert (deltaMin q) (S₁ ∪ S₂)).inf' (Finset.insert_nonempty _ _) fun x : ℝ ↦ x

/-- Definitional unfolding lemma for `popKappa`. -/
theorem popKappa_def {N : ℕ} (q d : Fin N → ℝ) :
    popKappa q d =
      let S₁ := (popTree q d).biUnion fun p ↦
        (popLiveKinks q p.1 p.2).biUnion fun j ↦ {q j - p.1, p.2 - q j}
      let S₂ := (popNonemptyNodes q d).biUnion fun p ↦
        (Finset.univ.filter fun l : Fin N ↦ popArgmax q d p.1 p.2 ≠ q l).image fun l ↦
          |popArgmax q d p.1 p.2 - q l|
      (insert (deltaMin q) (S₁ ∪ S₂)).inf' (Finset.insert_nonempty _ _) fun x : ℝ ↦ x := by
  rfl

/-- Minimum population amplitude $\Lambda_{\min}$ across non-empty nodes of $\mathcal{T}(g)$,
or $0$ if none exist. -/
def popLambdaMin {N : ℕ} (q d : Fin N → ℝ) : ℝ :=
  if h : (popNonemptyNodes q d).Nonempty then
    (popNonemptyNodes q d).inf' h fun p ↦ popAmplitude q d p.1 p.2
  else 0

/-- Definitional unfolding lemma for `popLambdaMin`. -/
theorem popLambdaMin_def {N : ℕ} (q d : Fin N → ℝ) :
    popLambdaMin q d =
      if h : (popNonemptyNodes q d).Nonempty then
        (popNonemptyNodes q d).inf' h fun p ↦ popAmplitude q d p.1 p.2
      else 0 := by
  rfl

/-- Maximum population amplitude $\Lambda_{\max}$ across non-empty nodes of $\mathcal{T}(g)$,
or $0$ if none exist. -/
def popLambdaMax {N : ℕ} (q d : Fin N → ℝ) : ℝ :=
  if h : (popNonemptyNodes q d).Nonempty then
    (popNonemptyNodes q d).sup' h fun p ↦ popAmplitude q d p.1 p.2
  else 0

/-- Definitional unfolding lemma for `popLambdaMax`. -/
theorem popLambdaMax_def {N : ℕ} (q d : Fin N → ℝ) :
    popLambdaMax q d =
      if h : (popNonemptyNodes q d).Nonempty then
        (popNonemptyNodes q d).sup' h fun p ↦ popAmplitude q d p.1 p.2
      else 0 := by
  rfl

/-- Minimum relative endpoint margin $\varrho_0 = \min_{(\alpha, \beta)}
\min(c(\alpha, \beta) - \alpha, \beta - c(\alpha, \beta)) / (\beta - \alpha)$ across non-empty
nodes of $\mathcal{T}(g)$, or $0$ if none exist. -/
def popMargin {N : ℕ} (q d : Fin N → ℝ) : ℝ :=
  if h : (popNonemptyNodes q d).Nonempty then
    (popNonemptyNodes q d).inf' h fun p ↦
      min (popArgmax q d p.1 p.2 - p.1) (p.2 - popArgmax q d p.1 p.2) / (p.2 - p.1)
  else 0

/-- Definitional unfolding lemma for `popMargin`. -/
theorem popMargin_def {N : ℕ} (q d : Fin N → ℝ) :
    popMargin q d =
      if h : (popNonemptyNodes q d).Nonempty then
        (popNonemptyNodes q d).inf' h fun p ↦
          min (popArgmax q d p.1 p.2 - p.1) (p.2 - popArgmax q d p.1 p.2) / (p.2 - p.1)
      else 0 := by
  rfl

/-- Minimum detection amplitude $\Lambda_{\mathrm{det}}$ across non-empty proposal nodes of
$\mathcal{T}(g)$ and Case B one-kink re-test windows, or $0$ if none exist. -/
def popLambdaDet {N : ℕ} (q d : Fin N → ℝ) : ℝ :=
  if h : (popNonemptyNodes q d ∪ popRetestWindows q d).Nonempty then
    (popNonemptyNodes q d ∪ popRetestWindows q d).inf' h fun p ↦ popAmplitude q d p.1 p.2
  else 0

/-- Definitional unfolding lemma for `popLambdaDet`. -/
theorem popLambdaDet_def {N : ℕ} (q d : Fin N → ℝ) :
    popLambdaDet q d =
      if h : (popNonemptyNodes q d ∪ popRetestWindows q d).Nonempty then
        (popNonemptyNodes q d ∪ popRetestWindows q d).inf' h fun p ↦ popAmplitude q d p.1 p.2
      else 0 := by
  rfl

private lemma popNonemptyNodes_nonempty {N : ℕ} {q d : Fin N → ℝ} (hN : 0 < N)
    (hterm : PopTerminates q d) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) :
    (popNonemptyNodes q d).Nonempty :=
  ⟨(0, 1), mem_popNonemptyNodes.mpr
    ⟨popTree_mem_root hterm, ⟨⟨0, hN⟩, mem_popLiveKinks.mpr (hq01 ⟨0, hN⟩)⟩⟩⟩

/-- Strict positivity $\kappa > 0$ of the tree separation constant. -/
theorem popKappa_pos {N : ℕ} {q d : Fin N → ℝ} (hq : StrictMono q)
    (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) : 0 < popKappa q d := by
  rw [popKappa_def, Finset.lt_inf'_iff]
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx_u
  · exact deltaMin_pos hq hq01
  · rcases Finset.mem_union.mp hx_u with hx1 | hx2
    · obtain ⟨p, _, hx_j⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨j, hj, hx_pair⟩ := Finset.mem_biUnion.mp hx_j
      obtain ⟨h1, h2⟩ := mem_popLiveKinks.mp hj
      rcases Finset.mem_insert.mp hx_pair with rfl | hx_r
      · exact sub_pos.mpr h1
      · rw [Finset.mem_singleton.mp hx_r]; exact sub_pos.mpr h2
    · obtain ⟨p, _, hx_im⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx_im
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hl).2)

/-- Upper bound $\kappa \le \delta_{\min}$. -/
theorem popKappa_le_deltaMin {N : ℕ} (q d : Fin N → ℝ) : popKappa q d ≤ deltaMin q := by
  rw [popKappa_def]
  exact Finset.inf'_le (fun x : ℝ ↦ x) (Finset.mem_insert_self _ _)

private lemma popKappa_le_abs_sub_endpoint {N : ℕ} {q d : Fin N → ℝ} (hq : StrictMono q)
    (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) {x : ℝ}
    (hx : x = 0 ∨ x = 1 ∨ (∃ l, x = q l) ∨
      ∃ p ∈ popTree q d, (popLiveKinks q p.1 p.2).Nonempty ∧ x = popArgmax q d p.1 p.2)
    (j : Fin N) : q j = x ∨ popKappa q d ≤ |q j - x| := by
  by_cases hqx : q j = x
  · exact Or.inl hqx
  · right
    rcases hx with rfl | rfl | ⟨l, rfl⟩ | ⟨p, hp_tree, hp_ne, rfl⟩
    · rw [sub_zero, abs_of_pos (hq01 j).1]
      exact (popKappa_le_deltaMin q d).trans (deltaMin_le_first hq j)
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hq01 j).2)]
      exact (popKappa_le_deltaMin q d).trans (deltaMin_le_one_sub hq j)
    · have hjl : j ≠ l := fun heq ↦ hqx (congrArg q heq)
      rcases lt_or_gt_of_ne hjl with hlt | hgt
      · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hq hlt))]
        exact (popKappa_le_deltaMin q d).trans (deltaMin_le_sub hq hlt)
      · rw [abs_of_pos (sub_pos.mpr (hq hgt))]
        exact (popKappa_le_deltaMin q d).trans (deltaMin_le_sub hq hgt)
    · rw [popKappa_def, abs_sub_comm]
      refine Finset.inf'_le (fun x : ℝ ↦ x) (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_))
      exact Finset.mem_biUnion.mpr ⟨p, mem_popNonemptyNodes.mpr ⟨hp_tree, hp_ne⟩,
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hqx⟩, rfl⟩⟩

private lemma popKappa_sep_of_endpoints {N : ℕ} {q d : Fin N → ℝ} (hq : StrictMono q)
    (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) {u v : ℝ}
    (hu : u = 0 ∨ u = 1 ∨ (∃ l, u = q l) ∨
      ∃ p ∈ popTree q d, (popLiveKinks q p.1 p.2).Nonempty ∧ u = popArgmax q d p.1 p.2)
    (hv : v = 0 ∨ v = 1 ∨ (∃ l, v = q l) ∨
      ∃ p ∈ popTree q d, (popLiveKinks q p.1 p.2).Nonempty ∧ v = popArgmax q d p.1 p.2) :
    (∀ j ∈ popLiveKinks q u v, u + popKappa q d ≤ q j ∧ q j ≤ v - popKappa q d) ∧
      (∀ j ∉ popLiveKinks q u v,
        q j = u ∨ q j = v ∨ q j + popKappa q d ≤ u ∨ v + popKappa q d ≤ q j) := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := mem_popLiveKinks.mp hj
    have hL := (popKappa_le_abs_sub_endpoint hq hq01 hu j).resolve_left h1.ne'
    have hR := (popKappa_le_abs_sub_endpoint hq hq01 hv j).resolve_left h2.ne
    rw [abs_of_pos (sub_pos.mpr h1)] at hL
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h2)] at hR
    exact ⟨by linarith, by linarith⟩
  · rw [mem_popLiveKinks, not_and_or] at hj
    rcases hj with hle_u | hge_v
    · rcases eq_or_lt_of_le (not_lt.mp hle_u) with heq | hlt
      · exact Or.inl heq
      · have hL := (popKappa_le_abs_sub_endpoint hq hq01 hu j).resolve_left hlt.ne
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hL
        exact Or.inr (Or.inr (Or.inl (by linarith)))
    · rcases eq_or_lt_of_le (not_lt.mp hge_v) with heq | hgt
      · exact Or.inr (Or.inl heq.symm)
      · have hR := (popKappa_le_abs_sub_endpoint hq hq01 hv j).resolve_left hgt.ne'
        rw [abs_of_pos (sub_pos.mpr hgt)] at hR
        exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- Interior and exterior $\kappa$-separation of kinks at every node $(\alpha, \beta) \in
\mathcal{T}(g)$. -/
theorem popKappa_sep_node {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) {α β : ℝ}
    (hmem : (α, β) ∈ popTree q d) :
    (∀ j ∈ popLiveKinks q α β, α + popKappa q d ≤ q j ∧ q j ≤ β - popKappa q d) ∧
      (∀ j ∉ popLiveKinks q α β,
        q j = α ∨ q j = β ∨ q j + popKappa q d ≤ α ∨ β + popKappa q d ≤ q j) :=
  popKappa_sep_of_endpoints hq hq01
    (popTree_endpoint_cases hterm hmem (Set.mem_insert α {β}))
    (popTree_endpoint_cases hterm hmem (Set.mem_insert_of_mem α rfl))

/-- Length lower bound $2\kappa \le \beta - \alpha$ (and $\kappa \le \beta - \alpha$) at every
non-empty node of $\mathcal{T}(g)$. -/
theorem popKappa_le_len {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ popTree q d) (hV : (popLiveKinks q p.1 p.2).Nonempty) :
    2 * popKappa q d ≤ p.2 - p.1 ∧ popKappa q d ≤ p.2 - p.1 := by
  obtain ⟨j, hj⟩ := hV
  obtain ⟨h1, h2⟩ := (popKappa_sep_node hterm hq hq01 hp).1 j hj
  have hpos := popKappa_pos (d := d) hq hq01
  exact ⟨by linarith, by linarith⟩

/-- Interior and exterior $\kappa$-separation of kinks on every population re-test window
$(\alpha', \beta')$ (covering both Case A and Case B) at a non-empty node of $\mathcal{T}(g)$. -/
theorem popKappa_sep_retest {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    {α β : ℝ} (hmem : (α, β) ∈ popTree q d) (hV : (popLiveKinks q α β).Nonempty) :
    let α' := popRetestLeft q d α β
    let β' := popRetestRight q d α β
    (0 ≤ α' ∧ α' < β' ∧ β' ≤ 1) ∧
      (∀ j ∈ popLiveKinks q α' β', α' + popKappa q d ≤ q j ∧ q j ≤ β' - popKappa q d) ∧
      (∀ j ∉ popLiveKinks q α' β',
        q j = α' ∨ q j = β' ∨ q j + popKappa q d ≤ α' ∨ β' + popKappa q d ≤ q j) := by
  obtain ⟨hα0, hαβ, hβ1⟩ := popTree_bounds hterm hq hd (α, β) hmem
  obtain ⟨hαL, hLc, hcR, hRβ⟩ := popRetest_sandwich hαβ hq hd hV
  have hEα' : popRetestLeft q d α β = 0 ∨ popRetestLeft q d α β = 1 ∨
      (∃ l, popRetestLeft q d α β = q l) ∨
      ∃ p ∈ popTree q d, (popLiveKinks q p.1 p.2).Nonempty ∧
        popRetestLeft q d α β = popArgmax q d p.1 p.2 := by
    rw [popRetestLeft_def]
    by_cases hL : ((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty
    · rw [dite_eq_left hL]
      obtain ⟨l, _, heq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hL)
      exact Or.inr (Or.inr (Or.inl ⟨l, heq.symm⟩))
    · rw [dite_eq_right hL]
      exact popTree_endpoint_cases hterm hmem (Set.mem_insert α {β})
  have hEβ' : popRetestRight q d α β = 0 ∨ popRetestRight q d α β = 1 ∨
      (∃ l, popRetestRight q d α β = q l) ∨
      ∃ p ∈ popTree q d, (popLiveKinks q p.1 p.2).Nonempty ∧
        popRetestRight q d α β = popArgmax q d p.1 p.2 := by
    rw [popRetestRight_def]
    by_cases hR : ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty
    · rw [dite_eq_left hR]
      obtain ⟨l, _, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hR)
      exact Or.inr (Or.inr (Or.inl ⟨l, heq.symm⟩))
    · rw [dite_eq_right hR]
      exact popTree_endpoint_cases hterm hmem (Set.mem_insert_of_mem α rfl)
  exact ⟨⟨hα0.trans hαL, hLc.trans hcR, hRβ.trans hβ1⟩,
    popKappa_sep_of_endpoints hq hq01 hEα' hEβ'⟩

private lemma finset_inf'_le_pair {S : Finset (ℝ × ℝ)} (hNE : S.Nonempty) (F : ℝ → ℝ → ℝ)
    {α β : ℝ} (hp : (α, β) ∈ S) :
    (S.inf' hNE fun p ↦ F p.1 p.2) ≤ F α β :=
  Finset.inf'_le (fun p ↦ F p.1 p.2) hp

private lemma finset_le_sup'_pair {S : Finset (ℝ × ℝ)} (hNE : S.Nonempty) (F : ℝ → ℝ → ℝ)
    {α β : ℝ} (hp : (α, β) ∈ S) :
    F α β ≤ (S.sup' hNE fun p ↦ F p.1 p.2) :=
  Finset.le_sup' (fun p ↦ F p.1 p.2) hp

private lemma popMargin_inf'_le_pair {S : Finset (ℝ × ℝ)} (hNE : S.Nonempty) (c : ℝ → ℝ → ℝ)
    {α β : ℝ} (hp : (α, β) ∈ S) :
    (S.inf' hNE fun p ↦ min (c p.1 p.2 - p.1) (p.2 - c p.1 p.2) / (p.2 - p.1)) ≤
      min (c α β - α) (β - c α β) / (β - α) :=
  Finset.inf'_le (fun p ↦ min (c p.1 p.2 - p.1) (p.2 - c p.1 p.2) / (p.2 - p.1)) hp

private lemma finset_inf'_union_left {A B : Finset (ℝ × ℝ)}
    (hU : (A ∪ B).Nonempty) (hA : A.Nonempty) (f : ℝ × ℝ → ℝ) :
    (A ∪ B).inf' hU f ≤ A.inf' hA f := by
  rw [Finset.le_inf'_iff]
  exact fun p hp ↦ Finset.inf'_le f (Finset.mem_union_left B hp)

private lemma finset_inf'_union_right_pair {A B : Finset (ℝ × ℝ)}
    (hU : (A ∪ B).Nonempty) (F : ℝ → ℝ → ℝ) {α β : ℝ} (hb : (α, β) ∈ B) :
    ((A ∪ B).inf' hU fun p ↦ F p.1 p.2) ≤ F α β :=
  Finset.inf'_le (fun p ↦ F p.1 p.2) (Finset.mem_union_right A hb)

/-- Strict positivity $\Lambda_{\min} > 0$ when $N \ge 1$. -/
theorem popLambdaMin_pos {N : ℕ} {q d : Fin N → ℝ} (hN : 0 < N)
    (hterm : PopTerminates q d) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) : 0 < popLambdaMin q d := by
  have hNE := popNonemptyNodes_nonempty (d := d) hN hterm hq01
  rw [popLambdaMin_def, dite_eq_left hNE, Finset.lt_inf'_iff]
  intro p hp
  obtain ⟨hp_tree, hp_v⟩ := mem_popNonemptyNodes.mp hp
  exact popAmplitude_pos_of_nonempty (popTree_bounds hterm hq hd p hp_tree).2.1 hq hd hp_v

/-- Lower bound $\Lambda_{\min} \le \Lambda(\alpha, \beta)$ at every non-empty node of
$\mathcal{T}(g)$. -/
theorem popLambdaMin_le_popAmplitude {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ}
    (hmem : (α, β) ∈ popTree q d) (hV : (popLiveKinks q α β).Nonempty) :
    popLambdaMin q d ≤ popAmplitude q d α β := by
  have hp : (α, β) ∈ popNonemptyNodes q d := mem_popNonemptyNodes.mpr ⟨hmem, hV⟩
  have hNE : (popNonemptyNodes q d).Nonempty := ⟨(α, β), hp⟩
  rw [popLambdaMin_def, dite_eq_left hNE]
  exact finset_inf'_le_pair hNE (popAmplitude q d) hp

/-- Upper bound $\Lambda(\alpha, \beta) \le \Lambda_{\max}$ at every non-empty node of
$\mathcal{T}(g)$. -/
theorem popAmplitude_le_popLambdaMax {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ}
    (hmem : (α, β) ∈ popTree q d) (hV : (popLiveKinks q α β).Nonempty) :
    popAmplitude q d α β ≤ popLambdaMax q d := by
  have hp : (α, β) ∈ popNonemptyNodes q d := mem_popNonemptyNodes.mpr ⟨hmem, hV⟩
  have hNE : (popNonemptyNodes q d).Nonempty := ⟨(α, β), hp⟩
  rw [popLambdaMax_def, dite_eq_left hNE]
  exact finset_le_sup'_pair hNE (popAmplitude q d) hp

/-- Strict positivity $\varrho_0 > 0$ of the minimum relative endpoint margin when $N \ge 1$. -/
theorem popMargin_pos {N : ℕ} {q d : Fin N → ℝ} (hN : 0 < N)
    (hterm : PopTerminates q d) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) : 0 < popMargin q d := by
  have hNE := popNonemptyNodes_nonempty (d := d) hN hterm hq01
  rw [popMargin_def, dite_eq_left hNE, Finset.lt_inf'_iff]
  intro p hp
  obtain ⟨hp_tree, hp_v⟩ := mem_popNonemptyNodes.mp hp
  have hlt := (popTree_bounds hterm hq hd p hp_tree).2.1
  have hc := (popArgmax_mem hlt hq hd hp_v).1
  exact div_pos (lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)) (sub_pos.mpr hlt)

/-- Upper bound $\varrho_0 \le 1 / 2$ on the relative endpoint margin. -/
theorem popMargin_le_half {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) : popMargin q d ≤ 1 / 2 := by
  by_cases hNE : (popNonemptyNodes q d).Nonempty
  · rw [popMargin_def, dite_eq_left hNE]
    obtain ⟨p, hp⟩ := hNE
    have hlt := (popTree_bounds hterm hq hd p (mem_popNonemptyNodes.mp hp).1).2.1
    have hden : 0 < p.2 - p.1 := sub_pos.mpr hlt
    refine (Finset.inf'_le _ hp).trans ?_
    rw [div_le_iff₀ hden]
    linarith [min_le_left (popArgmax q d p.1 p.2 - p.1) (p.2 - popArgmax q d p.1 p.2),
      min_le_right (popArgmax q d p.1 p.2 - p.1) (p.2 - popArgmax q d p.1 p.2)]
  · rw [popMargin_def, dite_eq_right hNE]; norm_num

/-- Endpoint margin bound $\varrho_0 (\beta - \alpha) \le \min(c(\alpha, \beta) - \alpha,
\beta - c(\alpha, \beta))$ at every non-empty node of $\mathcal{T}(g)$. -/
theorem popMargin_mul_le {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) {α β : ℝ} (hmem : (α, β) ∈ popTree q d)
    (hV : (popLiveKinks q α β).Nonempty) :
    popMargin q d * (β - α) ≤ min (popArgmax q d α β - α) (β - popArgmax q d α β) := by
  have hp : (α, β) ∈ popNonemptyNodes q d := mem_popNonemptyNodes.mpr ⟨hmem, hV⟩
  have hNE : (popNonemptyNodes q d).Nonempty := ⟨(α, β), hp⟩
  have hden : 0 < β - α := sub_pos.mpr (popTree_bounds hterm hq hd (α, β) hmem).2.1
  rw [popMargin_def, dite_eq_left hNE, ← le_div_iff₀ hden]
  exact popMargin_inf'_le_pair hNE (popArgmax q d) hp

/-- Strict positivity $\Lambda_{\mathrm{det}} > 0$ when $N \ge 1$. -/
theorem popLambdaDet_pos {N : ℕ} {q d : Fin N → ℝ} (hN : 0 < N)
    (hterm : PopTerminates q d) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) : 0 < popLambdaDet q d := by
  obtain ⟨p₀, hp₀⟩ := popNonemptyNodes_nonempty (d := d) hN hterm hq01
  have hW : (popNonemptyNodes q d ∪ popRetestWindows q d).Nonempty :=
    ⟨p₀, Finset.mem_union_left _ hp₀⟩
  rw [popLambdaDet_def, dite_eq_left hW, Finset.lt_inf'_iff]
  intro p hp
  rcases Finset.mem_union.mp hp with hp_node | hp_rt
  · obtain ⟨hp_tree, hp_v⟩ := mem_popNonemptyNodes.mp hp_node
    exact popAmplitude_pos_of_nonempty (popTree_bounds hterm hq hd p hp_tree).2.1 hq hd hp_v
  · obtain ⟨hbds, jstar, hsing⟩ := popRetestWindows_spec hterm hq hd hp_rt
    exact popAmplitude_pos_of_nonempty hbds.2.1 hq hd ⟨jstar, hsing ▸ Finset.mem_singleton_self _⟩

/-- Comparison $\Lambda_{\mathrm{det}} \le \Lambda_{\min}$ between detection and node
amplitudes. -/
theorem popLambdaDet_le_popLambdaMin {N : ℕ} (q d : Fin N → ℝ) :
    popLambdaDet q d ≤ popLambdaMin q d := by
  by_cases hNE : (popNonemptyNodes q d).Nonempty
  · have ⟨p₀, hp₀⟩ := hNE
    have hW : (popNonemptyNodes q d ∪ popRetestWindows q d).Nonempty :=
      ⟨p₀, Finset.mem_union_left _ hp₀⟩
    rw [popLambdaDet_def, popLambdaMin_def, dite_eq_left hW, dite_eq_left hNE]
    exact finset_inf'_union_left hW hNE (fun p ↦ popAmplitude q d p.1 p.2)
  · have hRT : popRetestWindows q d = ∅ := by
      rw [popRetestWindows_def, Finset.not_nonempty_iff_eq_empty.mp hNE]
      simp
    have hW : ¬ (popNonemptyNodes q d ∪ popRetestWindows q d).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hNE, hRT]
      simp
    rw [popLambdaDet_def, popLambdaMin_def, dite_eq_right hW, dite_eq_right hNE]

/-- Detection lower bound and exact singleton amplitude formula on every Case B re-test window
$(\alpha', \beta') \in \mathrm{popRetestWindows}(q, d)$ with $V(\alpha', \beta') = \{j^*\}$. -/
theorem popLambdaDet_le_retest {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) {α' β' : ℝ}
    (hw : (α', β') ∈ popRetestWindows q d) {jstar : Fin N}
    (hsing : popLiveKinks q α' β' = {jstar}) :
    popLambdaDet q d ≤ popAmplitude q d α' β' ∧
      popAmplitude q d α' β' = |popProfile q d α' β' (q jstar)| ∧
      |popProfile q d α' β' (q jstar)| =
        |d jstar| * Real.sqrt (∫ u in α'..β', continuumProjHinge α' β' (q jstar) u ^ 2) := by
  have hW : (popNonemptyNodes q d ∪ popRetestWindows q d).Nonempty :=
    ⟨(α', β'), Finset.mem_union_right _ hw⟩
  have hle : popLambdaDet q d ≤ popAmplitude q d α' β' := by
    rw [popLambdaDet_def, dite_eq_left hW]
    exact finset_inf'_union_right_pair hW (popAmplitude q d) hw
  have hαβ : α' < β' := (popRetestWindows_spec hterm hq hd hw).1.2.1
  have hc_mem := popArgmax_mem hαβ hq hd ⟨jstar, hsing ▸ Finset.mem_singleton_self jstar⟩
  have hc_eq := (popArgmax_singleton hαβ hq hd hsing).1
  have hamp_eq : popAmplitude q d α' β' = |popProfile q d α' β' (q jstar)| := by
    rw [← hc_mem.2, hc_eq]
  refine ⟨hle, hamp_eq, ?_⟩
  rw [popProfile_def, popProfileSubset_def, hsing, Finset.sum_singleton,
    intervalIntegral.integral_congr fun u _ ↦ (sq _).symm, mul_div_assoc, Real.div_sqrt,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

end NodeConstants

section UniformTreePerturbation

private lemma abs_popProfile_le_popAmplitude {N : ℕ} {q d : Fin N → ℝ} {α β v : ℝ}
    (hαβ : α < β) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    (hV : (popLiveKinks q α β).Nonempty) (hv : v ∈ Set.Ioo α β) :
    |popProfile q d α β v| ≤ popAmplitude q d α β := by
  have hpos := popAmplitude_pos_of_nonempty hαβ hq hd hV
  rw [popAmplitude_def] at hpos ⊢
  have hbdd : BddAbove ((fun w ↦ |popProfile q d α β w|) '' Set.Ioo α β) := by
    by_contra hnb
    rw [Real.sSup_of_not_bddAbove hnb] at hpos
    exact lt_irrefl 0 hpos
  exact le_csSup hbdd (Set.mem_image_of_mem _ hv)

/-- Uniform perturbation stability across $\mathcal{T}(g)$: under termination and non-degeneracy
for $N \ge 1$, there exist uniform constants $\varkappa, \varsigma_0, C_L > 0$ depending only on
$(q, d)$ such that all single-window perturbation conclusions hold simultaneously at every
non-empty node $(\alpha, \beta) \in \mathrm{popNonemptyNodes}(q, d)$. -/
theorem popTree_conseq {N : ℕ} {q d : Fin N → ℝ} (hN : 0 < N)
    (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0) :
    ∃ ϰ > 0, ∃ ς₀ > 0, ∃ C_L > 0,
      ∀ α β, (α, β) ∈ popNonemptyNodes q d →
        let V := popLiveKinks q α β
        let c := popArgmax q d α β
        (∀ v ∈ Set.Ioo α β,
          ϰ * (v - c) ^ 2 ≤ |popProfileSubset q d V α β c| - |popProfileSubset q d V α β v|) ∧
        (∀ α' β' : ℝ, |α' - α| + |β' - β| < ς₀ →
          α' < β' ∧ (∀ j ∈ V, α' < q j ∧ q j < β') ∧
          ∃ c' ∈ Set.Ioo α' β',
            (∀ v ∈ Set.Ioo α' β', |popProfileSubset q d V α' β' v| ≤
              |popProfileSubset q d V α' β' c'|) ∧
            (∀ v ∈ Set.Ioo α' β',
              |popProfileSubset q d V α' β' v| = |popProfileSubset q d V α' β' c'| → v = c') ∧
            |c' - c| ≤ C_L * (|α' - α| + |β' - β|) ∧
            (1 / 2) * |popProfileSubset q d V α β c| ≤ |popProfileSubset q d V α' β' c'| ∧
            (∀ v ∈ Set.Ioo α' β', (1 / 2) * ϰ * (v - c') ^ 2 ≤
              |popProfileSubset q d V α' β' c'| - |popProfileSubset q d V α' β' v|) ∧
            (1 / 2) * (min (c - α) (β - c) / (β - α)) * (β' - α') ≤ min (c' - α') (β' - c')) := by
  have hNE := popNonemptyNodes_nonempty (d := d) hN hterm hq01
  have hnode : ∀ p : {p // p ∈ popNonemptyNodes q d},
      ∃ ϰ > 0, ∃ ς₀ > 0, ∃ C_L > 0,
        let α := p.1.1; let β := p.1.2
        let V := popLiveKinks q α β; let c := popArgmax q d α β
        (∀ v ∈ Set.Ioo α β,
          ϰ * (v - c) ^ 2 ≤ |popProfileSubset q d V α β c| - |popProfileSubset q d V α β v|) ∧
        (∀ α' β' : ℝ, |α' - α| + |β' - β| < ς₀ →
          α' < β' ∧ (∀ j ∈ V, α' < q j ∧ q j < β') ∧
          ∃ c' ∈ Set.Ioo α' β',
            (∀ v ∈ Set.Ioo α' β', |popProfileSubset q d V α' β' v| ≤
              |popProfileSubset q d V α' β' c'|) ∧
            (∀ v ∈ Set.Ioo α' β',
              |popProfileSubset q d V α' β' v| = |popProfileSubset q d V α' β' c'| → v = c') ∧
            |c' - c| ≤ C_L * (|α' - α| + |β' - β|) ∧
            (1 / 2) * |popProfileSubset q d V α β c| ≤ |popProfileSubset q d V α' β' c'| ∧
            (∀ v ∈ Set.Ioo α' β', (1 / 2) * ϰ * (v - c') ^ 2 ≤
              |popProfileSubset q d V α' β' c'| - |popProfileSubset q d V α' β' v|) ∧
            (1 / 2) * (min (c - α) (β - c) / (β - α)) * (β' - α') ≤
              min (c' - α') (β' - c')) := by
    rintro ⟨⟨α, β⟩, hp⟩
    obtain ⟨hp_tree, hVne⟩ := mem_popNonemptyNodes.mp hp
    have hαβ := (popTree_bounds hterm hq hd (α, β) hp_tree).2.1
    obtain ⟨hc_mem, hc_eq⟩ := popArgmax_mem hαβ hq hd hVne
    obtain ⟨huniq_nd, hneg2_nd⟩ := (PopNonDegenerate_def q d).mp hnondeg α β hp_tree hVne
    have hprof_eq : popProfileSubset q d (popLiveKinks q α β) α β = popProfile q d α β :=
      funext fun v ↦ (popProfile_def q d α β v).symm
    refine popProfileSubset_conseq hαβ (popLiveKinks q α β) (fun j hj ↦ mem_popLiveKinks.mp hj)
      hc_mem (fun v hv ↦ ?_) (fun v hv heq ↦ ?_) ?_ ?_
    · rw [← popProfile_def, ← popProfile_def, hc_eq]
      exact abs_popProfile_le_popAmplitude hαβ hq hd hVne hv
    · rw [← popProfile_def, ← popProfile_def, hc_eq] at heq
      exact huniq_nd v hv heq
    · rw [← popProfile_def, hc_eq]
      exact popAmplitude_pos_of_nonempty hαβ hq hd hVne
    · rw [hprof_eq]; exact hneg2_nd
  choose fϰ hfϰ fς hfς fCL hfCL hspec using hnode
  have hNE_att : (popNonemptyNodes q d).attach.Nonempty := Finset.attach_nonempty_iff.mpr hNE
  let ϰ := (popNonemptyNodes q d).attach.inf' hNE_att fϰ
  let ς₀ := (popNonemptyNodes q d).attach.inf' hNE_att fς
  let C_L := (popNonemptyNodes q d).attach.sup' hNE_att fCL
  obtain ⟨p₀, hp₀⟩ := hNE_att
  have hϰ_pos : 0 < ϰ := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hfϰ p
  have hς_pos : 0 < ς₀ := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hfς p
  have hCL_pos : 0 < C_L := (hfCL p₀).trans_le (Finset.le_sup' fCL hp₀)
  refine ⟨ϰ, hϰ_pos, ς₀, hς_pos, C_L, hCL_pos, fun α β hp ↦ ?_⟩
  let ps : {p // p ∈ popNonemptyNodes q d} := ⟨(α, β), hp⟩
  have hϰ_le : ϰ ≤ fϰ ps := Finset.inf'_le fϰ (Finset.mem_attach _ ps)
  have hς_le : ς₀ ≤ fς ps := Finset.inf'_le fς (Finset.mem_attach _ ps)
  have hCL_ge : fCL ps ≤ C_L := Finset.le_sup' fCL (Finset.mem_attach _ ps)
  obtain ⟨ha, hb⟩ := hspec ps
  refine ⟨fun v hv ↦ (mul_le_mul_of_nonneg_right hϰ_le (sq_nonneg _)).trans (ha v hv),
    fun α' β' hpert ↦ ?_⟩
  obtain ⟨h1, h2, c', hc', hmax', huniq', hdrift', hamp', hquad', hmarg'⟩ :=
    hb α' β' (hpert.trans_le hς_le)
  exact ⟨h1, h2, c', hc', hmax', huniq',
    hdrift'.trans (mul_le_mul_of_nonneg_right hCL_ge (add_nonneg (abs_nonneg _) (abs_nonneg _))),
    hamp', fun v hv ↦ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hϰ_le (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (sq_nonneg _)).trans (hquad' v hv), hmarg'⟩

end UniformTreePerturbation

end Papers.arxiv_2608_21122

end

end
