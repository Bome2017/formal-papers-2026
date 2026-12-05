module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Vincent Lubenia, Taposh Banerjee,
   "Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown
   Post-Change Model", arXiv:2610.16055 (v1), https://arxiv.org/abs/2610.16055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16055.Policy
public import PaperLib.Statistics.Sequential.CusumAsymptotics

/-!
# Pathwise Cycle Comparison and Truncated Renewal Bound for `m`E-RCUSUM

This module develops the deterministic pathwise comparison machinery underlying Theorem 4
(`\label{thm:upper-bound}`) of Lubenia and Banerjee, *Robust Quickest Change Detection with
Cost-Efficient Experiment Design and Unknown Post-Change Model* (`arXiv:2610.16055v1`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».mercStateFrom`, `Papers.«arxiv-2610.16055».mercStopTimeFrom`,
  `Papers.«arxiv-2610.16055».mercStat_nonneg_of_lvl_eq_top` — arbitrary-state `m`E-RCUSUM
  trajectory and top-level nonnegativity.
* `Papers.«arxiv-2610.16055».cusumFrom`, `Papers.«arxiv-2610.16055».cusumFromStopTime`,
  `Papers.«arxiv-2610.16055».cusumFromStopTime_eq_add_of_zero` — head-started top-experiment
  CUSUM process and stopping-time shift identity at zero crossings.
* `Papers.«arxiv-2610.16055».firstDropTime`, `Papers.«arxiv-2610.16055».firstResetTime`,
  `Papers.«arxiv-2610.16055».remStopTrunc` — drop/reset cycle stopping times and truncated
  geometric cycle majorant on `mercStopTimeFrom`.
* `Papers.«arxiv-2610.16055».toENNReal_mercStopTimeFrom_le_iSup_remStopTrunc`,
  `Papers.«arxiv-2610.16055».firstDropTime_mercInitState_eq_firstNegPassage` — monotone
  truncation limit and identification of initial-state drop times with top-level negative
  passage.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

/-! ### Forward Trajectory From an Arbitrary State and Top-Level Comparison -/

section PathwiseComparison

/-- Forward state trajectory of `m`E-RCUSUM starting from an arbitrary initial state `s₀`. -/
noncomputable def mercStateFrom {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) (ω : ExpSample m 𝓧) :
    ℕ → MERCUSUMState m
  | 0 => s₀
  | k + 1 =>
    let s := mercStateFrom hm p llrFn s₀ ω k
    stepState hm p llrFn s (stepObs (stateAction hm s) (ω k))

@[simp] theorem mercStateFrom_zero {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m)
    (ω : ExpSample m 𝓧) :
    mercStateFrom hm p llrFn s₀ ω 0 = s₀ := by rw [mercStateFrom]

@[simp] theorem mercStateFrom_succ {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m)
    (ω : ExpSample m 𝓧) (k : ℕ) :
    mercStateFrom hm p llrFn s₀ ω (k + 1) =
      stepState hm p llrFn (mercStateFrom hm p llrFn s₀ ω k)
        (stepObs (stateAction hm (mercStateFrom hm p llrFn s₀ ω k)) (ω k)) := by
  rw [mercStateFrom]

@[simp] theorem mercStateFrom_mercInitState {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    mercStateFrom hm p llrFn (mercInitState m) ω = mercStateSeq hm p llrFn ω := by
  funext k
  induction k with
  | zero => rw [mercStateFrom_zero, mercStateSeq_zero]
  | succ k ih =>
    rw [mercStateFrom_succ, ih, mercStateSeq_succ, obsAt_eq_stepObs, mercAct_apply]

theorem mercStateFrom_add {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) (ω : ExpSample m 𝓧) (a b : ℕ) :
    mercStateFrom hm p llrFn s₀ ω (a + b) =
      mercStateFrom hm p llrFn (mercStateFrom hm p llrFn s₀ ω a) (fun k ↦ ω (a + k)) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, mercStateFrom_succ, ih, mercStateFrom_succ]

theorem validSubState_mercStateFrom {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₀ : MERCUSUMState m}
    (hs₀ : ValidSubState p s₀) (ω : ExpSample m 𝓧) :
    ∀ k : ℕ, ValidSubState p (mercStateFrom hm p llrFn s₀ ω k)
  | 0 => by rw [mercStateFrom_zero]; exact hs₀
  | k + 1 => by
    rw [mercStateFrom_succ]
    exact validSubState_stepState hm p llrFn (validSubState_mercStateFrom hm p llrFn hs₀ ω k) _

private theorem stepState_stat_zero_of_lt_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ)
    {s : MERCUSUMState m} (hl : s.lvl < m) {obs : Option ((i : Fin m) × 𝓧 i)}
    (htop : (stepState hm p llrFn s obs).lvl = m) :
    (stepState hm p llrFn s obs).stat = 0 := by
  have hne_m : s.lvl ≠ m := ne_of_lt hl
  rw [stepState_def, stepAtLevel_def] at htop ⊢
  split_ifs at htop ⊢ with h1 h2
  · exact False.elim (hne_m h1)
  · dsimp only at htop ⊢
    split_ifs at htop ⊢ with hu hs
    · exact unwind_stat_eq_zero_of_lvl_eq_top s.zeroLvl _ (by omega) htop
    · exact False.elim (hne_m htop)
    · dsimp only at htop; omega
  · dsimp only at htop ⊢
    split_ifs at htop ⊢ with hu0
    · exact unwind_stat_eq_zero_of_lvl_eq_top s.zeroLvl _ (by omega) htop
    · dsimp only at htop; omega

theorem stepState_top_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ)
    {s : MERCUSUMState m} (hl : s.lvl = m) (x : ∀ i : Fin m, 𝓧 i) :
    let iTop : Fin m := ⟨m - 1, by omega⟩
    let s' := stepState hm p llrFn s (stepObs (stateAction hm s) x)
    (s'.lvl = m ↔ 0 ≤ s.stat + llrFn iTop (x iTop)) ∧
      (s'.lvl = m → s'.stat = s.stat + llrFn iTop (x iTop)) := by
  dsimp only
  set iTop : Fin m := ⟨m - 1, by omega⟩
  have hobs : stepObs (stateAction hm s) x = some ⟨iTop, x iTop⟩ := by
    rw [stateAction_of_lvl_eq_top hm hl, stepObs_some]
  by_cases hd : 0 ≤ s.stat + llrFn iTop (x iTop)
  · have hd' : 0 ≤ s.stat + obsInc llrFn iTop (stepObs (stateAction hm s) x) := by
      rw [hobs, obsInc_some_self]; exact hd
    rw [stepState_top_nonneg hm p llrFn hl hd', hobs, obsInc_some_self]
    simp only [true_iff, forall_true_left]
    exact ⟨hd, rfl⟩
  · push Not at hd
    have hd' : s.stat + obsInc llrFn iTop (stepObs (stateAction hm s) x) < 0 := by
      rw [hobs, obsInc_some_self]; exact hd
    rw [stepState_top_neg hm p llrFn hl hd']
    dsimp only
    exact ⟨⟨fun h ↦ by omega, fun h ↦ False.elim (not_le.mpr hd h)⟩, fun h ↦ by omega⟩

theorem mercStateFrom_stat_nonneg_of_lvl_eq_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₀ : MERCUSUMState m}
    (hs₀_valid : ValidSubState p s₀) (hs₀ : s₀.lvl = m → 0 ≤ s₀.stat)
    (ω : ExpSample m 𝓧) :
    ∀ k : ℕ, (mercStateFrom hm p llrFn s₀ ω k).lvl = m →
      0 ≤ (mercStateFrom hm p llrFn s₀ ω k).stat
  | 0, hl => by rw [mercStateFrom_zero] at hl ⊢; exact hs₀ hl
  | k + 1, hl => by
    rw [mercStateFrom_succ] at hl ⊢
    set s := mercStateFrom hm p llrFn s₀ ω k
    by_cases hsl : s.lvl = m
    · rcases stepState_top_iff hm p llrFn hsl (ω k) with ⟨hiff, heq⟩
      rw [heq hl]
      exact hiff.mp hl
    · have hlt : s.lvl < m :=
        lt_of_le_of_ne (validSubState_mercStateFrom hm p llrFn hs₀_valid ω k).lvl_le hsl
      rw [stepState_stat_zero_of_lt_top hm p llrFn hlt hl]

/-- Whenever `(mercStateSeq hm p llrFn ω n).lvl = m`, the statistic `mercStat hm p llrFn n ω` is
nonnegative. -/
theorem mercStat_nonneg_of_lvl_eq_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) {n : ℕ}
    (hl : (mercStateSeq hm p llrFn ω n).lvl = m) :
    0 ≤ mercStat hm p llrFn n ω := by
  rw [← mercStateFrom_mercInitState hm p llrFn ω] at hl
  rw [mercStat_apply, ← mercStateFrom_mercInitState hm p llrFn ω]
  exact mercStateFrom_stat_nonneg_of_lvl_eq_top hm p llrFn
    (validSubState_mercInitState p) (fun _ ↦ by simp) ω n hl

private theorem sojournPotential_pos_of_lt {m : ℕ} (p : MERCUSUMParams m)
    {s : MERCUSUMState m} (hs : ValidSubState p s) (hl : s.lvl < m) :
    1 ≤ sojournPotential p s := by
  rcases hs.rem_bounds hl with ⟨hrem_pos, _, _⟩
  rw [sojournPotential_def]
  have hsplit : Finset.Ico s.lvl m = insert s.lvl (Finset.Ico (s.lvl + 1) m) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hhead := Nat.mul_pos hrem_pos (levelWeight_pos p.N s.lvl)
  omega

private theorem exists_top_zero_mercStateFrom_aux {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    ∀ (b : ℕ) (s : MERCUSUMState m),
      ValidSubState p s → s.lvl < m → sojournPotential p s ≤ b →
      ∃ k ≤ b, (mercStateFrom hm p llrFn s ω k).lvl = m ∧
        (mercStateFrom hm p llrFn s ω k).stat = 0
  | 0, s, hs, hl, hb => by
    have hpos := sojournPotential_pos_of_lt p hs hl
    omega
  | b + 1, s, hs, hl, hb => by
    rcases stepState_sojournPotential_lt hm p llrFn hs hl
      (stepObs (stateAction hm s) (ω 0)) with hdone | hdec
    · refine ⟨1, by omega, ?_, ?_⟩
      · rw [mercStateFrom_succ, mercStateFrom_zero]; exact hdone.1
      · rw [mercStateFrom_succ, mercStateFrom_zero]; exact hdone.2
    · set s₁ := mercStateFrom hm p llrFn s ω 1
      have hs₁_eq : s₁ = stepState hm p llrFn s (stepObs (stateAction hm s) (ω 0)) := by
        rw [show s₁ = mercStateFrom hm p llrFn s ω 1 from rfl, mercStateFrom_succ,
          mercStateFrom_zero]
      have hs₁_valid : ValidSubState p s₁ := validSubState_mercStateFrom hm p llrFn hs ω 1
      by_cases htop1 : s₁.lvl = m
      · have hstat0 : s₁.stat = 0 := by
          rw [hs₁_eq] at htop1 ⊢
          exact stepState_stat_zero_of_lt_top hm p llrFn hl htop1
        exact ⟨1, by omega, htop1, hstat0⟩
      · have hl1 : s₁.lvl < m := lt_of_le_of_ne hs₁_valid.lvl_le htop1
        have hpot1 : sojournPotential p s₁ ≤ b := by
          have hdec' : sojournPotential p s₁ + 1 ≤ sojournPotential p s := by
            rw [hs₁_eq]; exact hdec
          omega
        rcases exists_top_zero_mercStateFrom_aux hm p llrFn (fun k ↦ ω (1 + k)) b s₁
          hs₁_valid hl1 hpot1 with ⟨k, hk, hlvl_k, hstat_k⟩
        have hshift : mercStateFrom hm p llrFn s ω (k + 1) =
            mercStateFrom hm p llrFn s₁ (fun j ↦ ω (1 + j)) k := by
          rw [Nat.add_comm, mercStateFrom_add]
        rw [← hshift] at hlvl_k hstat_k
        exact ⟨k + 1, by omega, hlvl_k, hstat_k⟩

theorem exists_top_zero_mercStateFrom_of_lvl_lt {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s : MERCUSUMState m}
    (hs : ValidSubState p s) (hl : s.lvl < m) (ω : ExpSample m 𝓧) :
    ∃ k ≤ sojournBound p.N (m - 1),
      (mercStateFrom hm p llrFn s ω k).lvl = m ∧
        (mercStateFrom hm p llrFn s ω k).stat = 0 :=
  exists_top_zero_mercStateFrom_aux hm p llrFn ω (sojournBound p.N (m - 1)) s hs hl
    (sojournPotential_le_sojournBound p hs)

/-- Head-started additive CUSUM process `W_0 = x`, `W_{n+1} = max (W_n + Z_n) 0`. -/
noncomputable def cusumFrom {Ω : Type*} (x : ℝ) (Z : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => x
  | n + 1, ω => max (cusumFrom x Z n ω + Z n ω) 0

@[simp] theorem cusumFrom_zero {Ω : Type*} (x : ℝ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    cusumFrom x Z 0 ω = x := by rw [cusumFrom]

@[simp] theorem cusumFrom_succ {Ω : Type*} (x : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cusumFrom x Z (n + 1) ω = max (cusumFrom x Z n ω + Z n ω) 0 := by rw [cusumFrom]

@[simp] theorem cusumFrom_zero_eq_cusumProcess {Ω : Type*} (Z : ℕ → Ω → ℝ) :
    cusumFrom 0 Z = cusumProcess Z := by
  funext n ω
  induction n with
  | zero => rw [cusumFrom_zero, cusumProcess_zero]
  | succ n ih => rw [cusumFrom_succ, cusumProcess_succ, ih]

theorem cusumProcess_le_cusumFrom {Ω : Type*} {x : ℝ} (hx : 0 ≤ x) (Z : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    cusumProcess Z n ω ≤ cusumFrom x Z n ω := by
  induction n with
  | zero => rw [cusumProcess_zero, cusumFrom_zero]; exact hx
  | succ n ih =>
    rw [cusumProcess_succ, cusumFrom_succ]
    gcongr

theorem cusumFrom_add {Ω : Type*} (x : ℝ) (Z : ℕ → Ω → ℝ) (ω : Ω) (a b : ℕ) :
    cusumFrom x Z (a + b) ω =
      cusumFrom (cusumFrom x Z a ω) (fun k ω' ↦ Z (a + k) ω') b ω := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, cusumFrom_succ, ih, cusumFrom_succ]

/-- Stopping time `inf {n ≥ 1 : A ≤ cusumFrom x Z n ω}` in `WithTop ℕ`. -/
noncomputable def cusumFromStopTime {Ω : Type*} (x : ℝ) (Z : ℕ → Ω → ℝ) (A : ℝ) (ω : Ω) :
    WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ A ≤ cusumFrom x Z n ω})

theorem cusumFromStopTime_zero_eq {Ω : Type*} (Z : ℕ → Ω → ℝ) {A : ℝ} (hA : 0 < A) (ω : Ω) :
    cusumFromStopTime 0 Z A ω = cusumStoppingTime Z A ω := by
  rw [cusumFromStopTime, cusumStoppingTime_def, cusumFrom_zero_eq_cusumProcess]
  congr 2
  ext n
  simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hge
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  simp at hge
  linarith

theorem cusumFromStopTime_le_cusumStoppingTime {Ω : Type*} {x : ℝ} (hx : 0 ≤ x)
    (Z : ℕ → Ω → ℝ) {A : ℝ} (hA : 0 < A) (ω : Ω) :
    cusumFromStopTime x Z A ω ≤ cusumStoppingTime Z A ω := by
  rw [← cusumFromStopTime_zero_eq Z hA ω, cusumFromStopTime, cusumFromStopTime]
  refine sInf_le_sInf (Set.image_mono ?_)
  rintro n ⟨hn1, hge⟩
  rw [cusumFrom_zero_eq_cusumProcess] at hge
  exact ⟨hn1, hge.trans (cusumProcess_le_cusumFrom hx Z n ω)⟩

theorem cusumFromStopTime_le_iff {Ω : Type*} {x : ℝ} {Z : ℕ → Ω → ℝ} {A : ℝ} {n : ℕ} {ω : Ω} :
    cusumFromStopTime x Z A ω ≤ (n : WithTop ℕ) ↔
      ∃ k ≤ n, 1 ≤ k ∧ A ≤ cusumFrom x Z k ω := by
  rw [cusumFromStopTime, withTop_nat_sInf_image_le_iff]
  exact ⟨fun ⟨k, hk, hkn⟩ ↦ ⟨k, hkn, hk.1, hk.2⟩,
    fun ⟨k, hkn, hk1, hkA⟩ ↦ ⟨k, ⟨hk1, hkA⟩, hkn⟩⟩

theorem cusumFromStopTime_eq_add_of_zero {Ω : Type*} {x : ℝ} {Z : ℕ → Ω → ℝ} {A : ℝ}
    (hA : 0 < A) {r : ℕ} {ω : Ω} (hr0 : cusumFrom x Z r ω = 0)
    (hrle : (r : WithTop ℕ) ≤ cusumFromStopTime x Z A ω) :
    cusumFromStopTime x Z A ω =
      ((r : ℕ) : WithTop ℕ) + cusumStoppingTime (fun k ω' ↦ Z (r + k) ω') A ω := by
  have hlt_r : ∀ j < r, 1 ≤ j → cusumFrom x Z j ω < A := by
    intro j hj hj1
    by_contra hge
    push Not at hge
    have h1 : cusumFromStopTime x Z A ω ≤ (j : WithTop ℕ) :=
      cusumFromStopTime_le_iff.mpr ⟨j, le_rfl, hj1, hge⟩
    have h2 : (r : WithTop ℕ) ≤ (j : WithTop ℕ) := hrle.trans h1
    exact Nat.not_lt.mpr (WithTop.coe_le_coe.mp h2) hj
  rw [← cusumFromStopTime_zero_eq _ hA ω]
  refine le_antisymm ?_ ?_
  · cases htail : cusumFromStopTime 0 (fun k ω' ↦ Z (r + k) ω') A ω with
    | top => exact le_top
    | coe d =>
      obtain ⟨j, hjd, hj1, hjA⟩ := cusumFromStopTime_le_iff.mp (le_of_eq htail)
      have hle : cusumFromStopTime x Z A ω ≤ ((r + j : ℕ) : WithTop ℕ) := by
        refine cusumFromStopTime_le_iff.mpr ⟨r + j, le_rfl, by omega, ?_⟩
        rw [cusumFrom_add, hr0]
        exact hjA
      exact hle.trans (WithTop.coe_le_coe.mpr (Nat.add_le_add_left hjd r))
  · cases hfull : cusumFromStopTime x Z A ω with
    | top => exact le_top
    | coe k =>
      obtain ⟨j, hjk, hj1, hjA⟩ := cusumFromStopTime_le_iff.mp (le_of_eq hfull)
      have hrj : r < j := by
        by_contra hle
        push Not at hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · rw [hr0] at hjA; linarith
        · exact not_le.mpr (hlt_r j hlt hj1) hjA
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = r + d := ⟨j - r, by omega⟩
      have hd1 : 1 ≤ d := by omega
      have htail_le : cusumFromStopTime 0 (fun i ω' ↦ Z (r + i) ω') A ω ≤ (d : WithTop ℕ) := by
        refine cusumFromStopTime_le_iff.mpr ⟨d, le_rfl, hd1, ?_⟩
        rw [cusumFrom_add, hr0] at hjA
        exact hjA
      calc ((r : ℕ) : WithTop ℕ) + cusumFromStopTime 0 (fun i ω' ↦ Z (r + i) ω') A ω
          ≤ ((r : ℕ) : WithTop ℕ) + (d : WithTop ℕ) := add_le_add_right htail_le _
        _ = ((r + d : ℕ) : WithTop ℕ) := (WithTop.coe_add r d).symm
        _ ≤ (k : WithTop ℕ) := WithTop.coe_le_coe.mpr hjk

/-- Stopping time `inf {k ≥ 1 : A ≤ (mercStateFrom hm p llrFn s₀ ω k).stat}` in `WithTop ℕ`. -/
noncomputable def mercStopTimeFrom {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m)
    (ω : ExpSample m 𝓧) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {k : ℕ | 1 ≤ k ∧ p.A ≤ (mercStateFrom hm p llrFn s₀ ω k).stat})

theorem mercStopTimeFrom_mercInitState {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    mercStopTimeFrom hm p llrFn (mercInitState m) ω = mercStopTime hm p llrFn ω := by
  rw [mercStopTimeFrom, mercStopTime_def]
  simp only [mercStat_apply, mercStateFrom_mercInitState]

theorem mercStopTimeFrom_le_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m)
    (n : ℕ) (ω : ExpSample m 𝓧) :
    mercStopTimeFrom hm p llrFn s₀ ω ≤ (n : WithTop ℕ) ↔
      ∃ k ≤ n, 1 ≤ k ∧ p.A ≤ (mercStateFrom hm p llrFn s₀ ω k).stat := by
  rw [mercStopTimeFrom, withTop_nat_sInf_image_le_iff]
  exact ⟨fun ⟨k, hk, hkn⟩ ↦ ⟨k, hkn, hk.1, hk.2⟩,
    fun ⟨k, hkn, hk1, hkA⟩ ↦ ⟨k, ⟨hk1, hkA⟩, hkn⟩⟩

theorem mercStateFrom_top_eq_cusumFrom {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₀ : MERCUSUMState m}
    (hs₀_lvl : s₀.lvl = m) (hs₀_stat : 0 ≤ s₀.stat) (ω : ExpSample m 𝓧) :
    ∀ n : ℕ, (∀ j ≤ n, (mercStateFrom hm p llrFn s₀ ω j).lvl = m) →
      (mercStateFrom hm p llrFn s₀ ω n).stat =
        cusumFrom s₀.stat (fun k (x : ExpSample m 𝓧) ↦ llrFn ⟨m - 1, by omega⟩
          (x k ⟨m - 1, by omega⟩)) n ω
  | 0, _ => by simp
  | n + 1, htop => by
    have hprev_lvl : (mercStateFrom hm p llrFn s₀ ω n).lvl = m := htop n (Nat.le_succ n)
    have hcurr_lvl : (mercStateFrom hm p llrFn s₀ ω (n + 1)).lvl = m := htop (n + 1) le_rfl
    have hprev_eq := mercStateFrom_top_eq_cusumFrom hm p llrFn hs₀_lvl hs₀_stat ω n
      (fun j hj ↦ htop j (Nat.le_succ_of_le hj))
    rw [mercStateFrom_succ] at hcurr_lvl ⊢
    rcases stepState_top_iff hm p llrFn hprev_lvl (ω n) with ⟨hiff, heq⟩
    have hnonneg : 0 ≤ (mercStateFrom hm p llrFn s₀ ω n).stat +
        llrFn ⟨m - 1, by omega⟩ (ω n ⟨m - 1, by omega⟩) := hiff.mp hcurr_lvl
    rw [heq hcurr_lvl, hprev_eq, cusumFrom_succ, max_eq_left (hprev_eq ▸ hnonneg)]

theorem mercStateFrom_top_eq_add_partialSum {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₀ : MERCUSUMState m}
    (hs₀_lvl : s₀.lvl = m) (ω : ExpSample m 𝓧) :
    ∀ n : ℕ, (∀ j ≤ n, (mercStateFrom hm p llrFn s₀ ω j).lvl = m) →
      (mercStateFrom hm p llrFn s₀ ω n).stat =
        s₀.stat + partialSumProcess (fun k (x : ExpSample m 𝓧) ↦ llrFn ⟨m - 1, by omega⟩
          (x k ⟨m - 1, by omega⟩)) n ω
  | 0, _ => by simp
  | n + 1, htop => by
    have hprev_lvl : (mercStateFrom hm p llrFn s₀ ω n).lvl = m := htop n (Nat.le_succ n)
    have hcurr_lvl : (mercStateFrom hm p llrFn s₀ ω (n + 1)).lvl = m := htop (n + 1) le_rfl
    have hprev_eq := mercStateFrom_top_eq_add_partialSum hm p llrFn hs₀_lvl ω n
      (fun j hj ↦ htop j (Nat.le_succ_of_le hj))
    rw [mercStateFrom_succ] at hcurr_lvl ⊢
    rcases stepState_top_iff hm p llrFn hprev_lvl (ω n) with ⟨_, heq⟩
    rw [heq hcurr_lvl, hprev_eq, partialSumProcess_succ]
    abel

/-! ### Renewal Cycle Decomposition and Truncated Cycle Bound -/

theorem withTop_nat_sInf_image_eq_coe_iff {S : Set ℕ} {r : ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) = (r : WithTop ℕ) ↔
      r ∈ S ∧ ∀ j ∈ S, r ≤ j := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, hmin⟩ ↦ le_antisymm
    (sInf_le (Set.mem_image_of_mem _ hr))
    (le_sInf fun _ ⟨j, hj, hjeq⟩ ↦ hjeq ▸ WithTop.coe_le_coe.mpr (hmin j hj))⟩
  obtain ⟨k, hk, hkr⟩ := withTop_nat_sInf_image_le_iff.mp (le_of_eq h)
  have hrk : r ≤ k := by
    have h1 : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (k : WithTop ℕ) :=
      sInf_le (Set.mem_image_of_mem _ hk)
    rw [h] at h1
    exact WithTop.coe_le_coe.mp h1
  have hr_eq : r = k := Nat.le_antisymm hrk hkr
  subst hr_eq
  refine ⟨hk, fun j hj ↦ ?_⟩
  have h1 : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (j : WithTop ℕ) :=
    sInf_le (Set.mem_image_of_mem _ hj)
  rw [h] at h1
  exact WithTop.coe_le_coe.mp h1

theorem withTop_nat_sInf_image_eq_top_iff {S : Set ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) = ⊤ ↔ ∀ j : ℕ, j ∉ S := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · have h1 : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (j : WithTop ℕ) :=
      sInf_le (Set.mem_image_of_mem _ hj)
    rw [h] at h1
    exact WithTop.coe_ne_top (top_le_iff.mp h1)
  · have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
    simp [hemp]

/-- First positive step `r ≥ 1` at which `mercStateFrom` drops below the top level `m`. -/
noncomputable def firstDropTime {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m)
    (ω : ExpSample m 𝓧) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {r : ℕ | 1 ≤ r ∧ (mercStateFrom hm p llrFn s₀ ω r).lvl < m})

theorem firstDropTime_eq_top_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m)
    (ω : ExpSample m 𝓧) :
    firstDropTime hm p llrFn s₀ ω = ⊤ ↔
      ∀ r : ℕ, 1 ≤ r → m ≤ (mercStateFrom hm p llrFn s₀ ω r).lvl := by
  rw [firstDropTime, withTop_nat_sInf_image_eq_top_iff]
  simp only [Set.mem_ofPred_eq, not_and, not_lt]

theorem firstDropTime_eq_coe_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m)
    (r : ℕ) (ω : ExpSample m 𝓧) :
    firstDropTime hm p llrFn s₀ ω = (r : WithTop ℕ) ↔
      (1 ≤ r ∧ (mercStateFrom hm p llrFn s₀ ω r).lvl < m) ∧
        ∀ j < r, 1 ≤ j → m ≤ (mercStateFrom hm p llrFn s₀ ω j).lvl := by
  rw [firstDropTime, withTop_nat_sInf_image_eq_coe_iff]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hr, hmin⟩ ↦ ⟨hr, fun j hj hj1 ↦ by
    by_contra hlt
    push Not at hlt
    exact Nat.not_le.mpr hj (hmin j ⟨hj1, hlt⟩)⟩, fun ⟨hr, hlt⟩ ↦ ⟨hr, fun j ⟨hj1, hj_lt⟩ ↦ by
      by_contra hji
      push Not at hji
      exact not_lt.mpr (hlt j hji hj1) hj_lt⟩⟩

/-- First positive step `ρ ≥ 1` at which `mercStateFrom` returns to the top level `m`. -/
noncomputable def firstResetTime {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₁ : MERCUSUMState m)
    (ω : ExpSample m 𝓧) : ℕ :=
  sInf {ρ : ℕ | 1 ≤ ρ ∧ (mercStateFrom hm p llrFn s₁ ω ρ).lvl = m}

theorem firstResetTime_def {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₁ : MERCUSUMState m)
    (ω : ExpSample m 𝓧) :
    firstResetTime hm p llrFn s₁ ω =
      sInf {ρ : ℕ | 1 ≤ ρ ∧ (mercStateFrom hm p llrFn s₁ ω ρ).lvl = m} := by
  rw [firstResetTime]

theorem firstResetTime_eq_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₁ : MERCUSUMState m)
    (ω : ExpSample m 𝓧) {d : ℕ} (hd : 1 ≤ d) :
    firstResetTime hm p llrFn s₁ ω = d ↔
      (mercStateFrom hm p llrFn s₁ ω d).lvl = m ∧
        ∀ u : ℕ, 1 ≤ u ∧ u < d → (mercStateFrom hm p llrFn s₁ ω u).lvl ≠ m := by
  rw [firstResetTime_def]
  set S : Set ℕ := {ρ : ℕ | 1 ≤ ρ ∧ (mercStateFrom hm p llrFn s₁ ω ρ).lvl = m}
  constructor
  · intro hsInf
    have hne : S.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Nat.sInf_empty] at hsInf
      omega
    have hd_mem : d ∈ S := hsInf ▸ Nat.sInf_mem hne
    refine ⟨hd_mem.2, fun u hu h_eq ↦ ?_⟩
    have hle : d ≤ u := hsInf ▸ Nat.sInf_le (⟨hu.1, h_eq⟩ : u ∈ S)
    omega
  · rintro ⟨hd_eq, hmin⟩
    have hd_mem : d ∈ S := ⟨hd, hd_eq⟩
    have hne : S.Nonempty := ⟨d, hd_mem⟩
    refine le_antisymm (Nat.sInf_le hd_mem) ?_
    by_contra hlt
    push Not at hlt
    have hmem := Nat.sInf_mem hne
    exact hmin (sInf S) ⟨hmem.1, hlt⟩ hmem.2

theorem firstResetTime_props {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₁ : MERCUSUMState m}
    (hs₁ : ValidSubState p s₁) (hl : s₁.lvl < m) (ω : ExpSample m 𝓧) :
    1 ≤ firstResetTime hm p llrFn s₁ ω ∧
      firstResetTime hm p llrFn s₁ ω ≤ sojournBound p.N (m - 1) ∧
      (mercStateFrom hm p llrFn s₁ ω (firstResetTime hm p llrFn s₁ ω)).lvl = m ∧
      (mercStateFrom hm p llrFn s₁ ω (firstResetTime hm p llrFn s₁ ω)).stat = 0 := by
  obtain ⟨k, hkK, hk_lvl, _⟩ := exists_top_zero_mercStateFrom_of_lvl_lt hm p llrFn hs₁ hl ω
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    rw [mercStateFrom_zero] at hk_lvl
    omega
  have hmem : k ∈ {ρ : ℕ | 1 ≤ ρ ∧ (mercStateFrom hm p llrFn s₁ ω ρ).lvl = m} := ⟨hk1, hk_lvl⟩
  have hne : {ρ : ℕ | 1 ≤ ρ ∧ (mercStateFrom hm p llrFn s₁ ω ρ).lvl = m}.Nonempty := ⟨k, hmem⟩
  set ρ := firstResetTime hm p llrFn s₁ ω
  have hρ_mem : ρ ∈ {ρ : ℕ | 1 ≤ ρ ∧ (mercStateFrom hm p llrFn s₁ ω ρ).lvl = m} :=
    Nat.sInf_mem hne
  have hρ_le_K : ρ ≤ sojournBound p.N (m - 1) := (Nat.sInf_le hmem).trans hkK
  have hρ_pos : 1 ≤ ρ := hρ_mem.1
  have hprev_lt : (mercStateFrom hm p llrFn s₁ ω (ρ - 1)).lvl < m := by
    by_cases hρ1 : ρ = 1
    · rw [hρ1, mercStateFrom_zero]; exact hl
    · have hprev_le := (validSubState_mercStateFrom hm p llrFn hs₁ ω (ρ - 1)).lvl_le
      refine lt_of_le_of_ne hprev_le fun heq ↦ ?_
      have hmem' : ρ - 1 ∈ {ρ : ℕ | 1 ≤ ρ ∧ (mercStateFrom hm p llrFn s₁ ω ρ).lvl = m} :=
        ⟨by omega, heq⟩
      have hle' : ρ ≤ ρ - 1 := Nat.sInf_le hmem'
      omega
  have hρ_eq : ρ = (ρ - 1) + 1 := by omega
  have hstat0 : (mercStateFrom hm p llrFn s₁ ω ρ).stat = 0 := by
    have hlvl' := hρ_mem.2
    rw [hρ_eq, mercStateFrom_succ] at hlvl' ⊢
    exact stepState_stat_zero_of_lt_top hm p llrFn hprev_lt hlvl'
  exact ⟨hρ_pos, hρ_le_K, hρ_mem.2, hstat0⟩

private def TopEquiv {m : ℕ} (s₁ s₂ : MERCUSUMState m) : Prop :=
  s₁.stat = s₂.stat ∧ s₁.lvl = s₂.lvl ∧ s₁.lvl ≤ m ∧ s₁.zeroLvl m = 0 ∧ s₂.zeroLvl m = 0 ∧
    ∀ j < m, s₁.lvl ≤ j → s₁.zeroLvl j = s₂.zeroLvl j ∧ s₁.rem j = s₂.rem j

private theorem topEquiv_of_lvl_eq_top_stat_eq {m : ℕ} {s₁ s₂ : MERCUSUMState m}
    (hl₁ : s₁.lvl = m) (hl₂ : s₂.lvl = m) (hstat : s₁.stat = s₂.stat)
    (hz₁ : s₁.zeroLvl m = 0) (hz₂ : s₂.zeroLvl m = 0) :
    TopEquiv s₁ s₂ :=
  ⟨hstat, hl₁.trans hl₂.symm, le_of_eq hl₁, hz₁, hz₂, fun j hjm hle ↦ by omega⟩

private theorem topEquiv_unwind {m : ℕ} (hm : 1 ≤ m) {z₁ z₂ : ℕ → ℝ} {r₁ r₂ : ℕ → ℕ}
    (hz_top : z₁ m = 0) (hz_top₂ : z₂ m = 0) :
    ∀ {k : ℕ}, k < m → (∀ j < m, m - k ≤ j → z₁ j = z₂ j ∧ r₁ j = r₂ j) →
      TopEquiv (unwind (m := m) z₁ r₁ k) (unwind (m := m) z₂ r₂ k)
  | 0, _, _ => by
    simp only [TopEquiv, unwind_zero]
    exact ⟨trivial, trivial, le_rfl, hz_top, hz_top₂, fun j hjm hle ↦ by omega⟩
  | k + 1, hk, hagree => by
    rw [unwind_succ, unwind_succ]
    have hkm : m - (k + 1) < m := by omega
    have ha := hagree (m - (k + 1)) hkm (by omega)
    rw [ha.2]
    split_ifs with hpos
    · simp only [TopEquiv]
      exact ⟨ha.1, trivial, by omega, hz_top, hz_top₂,
        fun j hjm hle ↦ hagree j hjm (by omega)⟩
    · exact topEquiv_unwind hm hz_top hz_top₂ (by omega)
        (fun j hjm hle ↦ hagree j hjm (by omega))

private theorem topEquiv_stepState {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ)
    {s₁ s₂ : MERCUSUMState m} (heq : TopEquiv s₁ s₂)
    (obs : Option ((i : Fin m) × 𝓧 i)) :
    TopEquiv (stepState hm p llrFn s₁ obs) (stepState hm p llrFn s₂ obs) := by
  rcases heq with ⟨hstat, hlvl, hl_le, hz₁, hz₂, hagree⟩
  rw [stepState_def, stepState_def, ← hlvl, stepAtLevel_def, stepAtLevel_def]
  split_ifs with htop hpos
  · dsimp only
    rw [hstat]
    split_ifs with hd
    · simp only [TopEquiv]
      exact ⟨trivial, trivial, le_rfl, hz₁, hz₂, fun j hjm hle ↦ by omega⟩
    · simp only [TopEquiv]
      refine ⟨trivial, trivial, by omega, ?_, ?_, fun j hjm hle ↦ ?_⟩
      · rw [Function.update_of_ne (by omega : m ≠ m - 1)]; exact hz₁
      · rw [Function.update_of_ne (by omega : m ≠ m - 1)]; exact hz₂
      · have hjm1 : j = m - 1 := by omega
        subst hjm1
        simp
  · dsimp only
    have hl_lt : s₁.lvl < m := lt_of_le_of_ne hl_le htop
    have ha_l := hagree s₁.lvl hl_lt le_rfl
    have ha_l1 : s₁.zeroLvl (s₁.lvl + 1) = s₂.zeroLvl (s₁.lvl + 1) := by
      by_cases hlm1 : s₁.lvl + 1 = m
      · rw [hlm1, hz₁, hz₂]
      · exact (hagree (s₁.lvl + 1) (by omega) (by omega)).1
    rw [hstat, ha_l.1, ha_l.2, ha_l1]
    split_ifs with hunw hstay
    · refine topEquiv_unwind (by omega) hz₁ hz₂ (by omega) (fun j hjm hle ↦ ?_)
      by_cases hjl : j = s₁.lvl
      · subst hjl; simp [ha_l.1]
      · have hle' : s₁.lvl ≤ j := by omega
        simp [Function.update_of_ne hjl, (hagree j hjm hle').1, (hagree j hjm hle').2]
    · simp only [TopEquiv]
      refine ⟨trivial, trivial, hl_le, hz₁, hz₂, fun j hjm hle ↦ ?_⟩
      by_cases hjl : j = s₁.lvl
      · subst hjl; simp [ha_l.1]
      · simp [Function.update_of_ne hjl, (hagree j hjm hle).1, (hagree j hjm hle).2]
    · simp only [TopEquiv]
      refine ⟨trivial, trivial, by omega, ?_, ?_, fun j hjm hle ↦ ?_⟩
      · rw [Function.update_of_ne (by omega : m ≠ s₁.lvl - 1)]; exact hz₁
      · rw [Function.update_of_ne (by omega : m ≠ s₁.lvl - 1)]; exact hz₂
      · by_cases hjl1 : j = s₁.lvl - 1
        · subst hjl1; simp
        · by_cases hjl : j = s₁.lvl
          · subst hjl
            simp [Function.update_of_ne (by omega : s₁.lvl ≠ s₁.lvl - 1), ha_l.1]
          · simp [Function.update_of_ne hjl1, Function.update_of_ne hjl,
              (hagree j hjm (by omega)).1, (hagree j hjm (by omega)).2]
  · dsimp only
    have hl0 : s₁.lvl = 0 := by omega
    have ha_0 := hagree 0 (by omega) (by omega)
    have ha_1 : s₁.zeroLvl 1 = s₂.zeroLvl 1 := (hagree 1 (by omega) (by omega)).1
    rw [hstat, ha_0.2, ha_1]
    split_ifs with hunw0
    · refine topEquiv_unwind (by omega) hz₁ hz₂ (by omega) (fun j hjm hle ↦ ?_)
      by_cases hj0 : j = 0
      · subst hj0; simp [ha_0.1]
      · simp [Function.update_of_ne hj0, (hagree j hjm (by omega)).1, (hagree j hjm (by omega)).2]
    · simp only [TopEquiv]
      refine ⟨trivial, trivial, Nat.zero_le m, hz₁, hz₂, fun j hjm hle ↦ ?_⟩
      by_cases hj0 : j = 0
      · subst hj0; simp [ha_0.1]
      · simp [Function.update_of_ne hj0, (hagree j hjm (by omega)).1, (hagree j hjm (by omega)).2]

theorem mercStateFrom_zeroLvl_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₀ : MERCUSUMState m}
    (hs₀ : ValidSubState p s₀) (hz₀ : s₀.zeroLvl m = 0) (ω : ExpSample m 𝓧) :
    ∀ k : ℕ, (mercStateFrom hm p llrFn s₀ ω k).zeroLvl m = 0
  | 0 => by rw [mercStateFrom_zero]; exact hz₀
  | k + 1 => by
    rw [mercStateFrom_succ, stepState_def, stepAtLevel_def]
    have ih := mercStateFrom_zeroLvl_top hm p llrFn hs₀ hz₀ ω k
    have hle := (validSubState_mercStateFrom hm p llrFn hs₀ ω k).lvl_le
    split_ifs with h1 h2
    · dsimp only; split_ifs
      · exact ih
      · dsimp only
        rw [Function.update_of_ne (by omega : m ≠ m - 1)]
        exact ih
    · dsimp only; split_ifs
      · rw [unwind_zeroLvl]; exact ih
      · exact ih
      · dsimp only
        rw [Function.update_of_ne
          (by omega : m ≠ (mercStateFrom hm p llrFn s₀ ω k).lvl - 1)]
        exact ih
    · dsimp only; split_ifs
      · rw [unwind_zeroLvl]; exact ih
      · exact ih

theorem mercStopTimeFrom_eq_of_top_stat_eq {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₁ s₂ : MERCUSUMState m}
    (hl₁ : s₁.lvl = m) (hl₂ : s₂.lvl = m) (hstat : s₁.stat = s₂.stat)
    (hz₁ : s₁.zeroLvl m = 0) (hz₂ : s₂.zeroLvl m = 0) (ω : ExpSample m 𝓧) :
    mercStopTimeFrom hm p llrFn s₁ ω = mercStopTimeFrom hm p llrFn s₂ ω := by
  have heq : ∀ k : ℕ, TopEquiv (mercStateFrom hm p llrFn s₁ ω k)
      (mercStateFrom hm p llrFn s₂ ω k) := by
    intro k
    induction k with
    | zero =>
      rw [mercStateFrom_zero, mercStateFrom_zero]
      exact topEquiv_of_lvl_eq_top_stat_eq hl₁ hl₂ hstat hz₁ hz₂
    | succ k ih =>
      rw [mercStateFrom_succ, mercStateFrom_succ]
      have hact : stateAction hm (mercStateFrom hm p llrFn s₁ ω k) =
          stateAction hm (mercStateFrom hm p llrFn s₂ ω k) := by
        simp only [stateAction_apply, ih.2.1]
      rw [hact]
      exact topEquiv_stepState hm p llrFn ih _
  rw [mercStopTimeFrom, mercStopTimeFrom]
  congr 2
  ext k
  simp only [Set.mem_ofPred_eq, (heq k).1]

theorem mercStopTimeFrom_eq_of_top_zero {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₂ : MERCUSUMState m}
    (hl : s₂.lvl = m) (hstat : s₂.stat = 0) (hz : s₂.zeroLvl m = 0) (ω : ExpSample m 𝓧) :
    mercStopTimeFrom hm p llrFn s₂ ω = mercStopTimeFrom hm p llrFn (mercInitState m) ω :=
  mercStopTimeFrom_eq_of_top_stat_eq hm p llrFn hl (mercInitState_lvl m)
    (hstat.trans (mercInitState_stat m).symm) hz (mercInitState_zeroLvl m m) ω

/-- `n`-cycle truncated renewal upper bound on `mercStopTimeFrom`. -/
noncomputable def remStopTrunc {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) :
    ℕ → MERCUSUMState m → ExpSample m 𝓧 → ℝ≥0∞
  | 0, _, _ => 0
  | n + 1, s₀, ω =>
    let Ztop : ℕ → ExpSample m 𝓧 → ℝ :=
      fun k x ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩)
    let τC := cusumFromStopTime s₀.stat Ztop p.A ω
    match firstDropTime hm p llrFn s₀ ω with
    | ⊤ => ENat.toENNReal τC
    | some r₁ =>
      if τC < (r₁ : WithTop ℕ) then ENat.toENNReal τC
      else
        let s₁ := mercStateFrom hm p llrFn s₀ ω r₁
        let ρ := firstResetTime hm p llrFn s₁ (fun k ↦ ω (r₁ + k))
        let t₁ := r₁ + ρ
        (r₁ : ℝ≥0∞) + (sojournBound p.N (m - 1) : ℝ≥0∞) +
          remStopTrunc hm p llrFn n (mercInitState m) (fun k ↦ ω (t₁ + k))

theorem remStopTrunc_zero {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m)
    (ω : ExpSample m 𝓧) :
    remStopTrunc hm p llrFn 0 s₀ ω = 0 := by
  rw [remStopTrunc]

theorem remStopTrunc_succ {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (n : ℕ) (s₀ : MERCUSUMState m)
    (ω : ExpSample m 𝓧) :
    remStopTrunc hm p llrFn (n + 1) s₀ ω =
      let Ztop : ℕ → ExpSample m 𝓧 → ℝ :=
        fun k x ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩)
      let τC := cusumFromStopTime s₀.stat Ztop p.A ω
      match firstDropTime hm p llrFn s₀ ω with
      | ⊤ => ENat.toENNReal τC
      | some r₁ =>
        if τC < (r₁ : WithTop ℕ) then ENat.toENNReal τC
        else
          let s₁ := mercStateFrom hm p llrFn s₀ ω r₁
          let ρ := firstResetTime hm p llrFn s₁ (fun k ↦ ω (r₁ + k))
          let t₁ := r₁ + ρ
          (r₁ : ℝ≥0∞) + (sojournBound p.N (m - 1) : ℝ≥0∞) +
            remStopTrunc hm p llrFn n (mercInitState m) (fun k ↦ ω (t₁ + k)) := by
  rw [remStopTrunc]; rfl

theorem remStopTrunc_mono {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) :
    ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → ∀ (s₀ : MERCUSUMState m) (ω : ExpSample m 𝓧),
      remStopTrunc hm p llrFn n₁ s₀ ω ≤ remStopTrunc hm p llrFn n₂ s₀ ω
  | 0, _, _, _, _ => by simp [remStopTrunc]
  | _ + 1, 0, h, _, _ => by omega
  | n₁ + 1, n₂ + 1, h, s₀, ω => by
    unfold remStopTrunc
    cases firstDropTime hm p llrFn s₀ ω with
    | top => exact le_rfl
    | coe r₁ =>
      dsimp only
      split_ifs
      · exact le_rfl
      · exact add_le_add_right (remStopTrunc_mono hm p llrFn (by omega) _ _) _

private theorem mercStopTimeFrom_le_of_top_cycle {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₀ : MERCUSUMState m}
    (hs₀_valid : ValidSubState p s₀) (hs₀_lvl : s₀.lvl = m) (hs₀_stat : 0 ≤ s₀.stat)
    (ω : ExpSample m 𝓧)
    (htop : ∀ r : ℕ, 1 ≤ r → m ≤ (mercStateFrom hm p llrFn s₀ ω r).lvl) :
    mercStopTimeFrom hm p llrFn s₀ ω ≤
      cusumFromStopTime s₀.stat
        (fun k (x : ExpSample m 𝓧) ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩)) p.A ω := by
  rw [mercStopTimeFrom, cusumFromStopTime]
  refine sInf_le_sInf (Set.image_mono ?_)
  rintro k ⟨hk1, hkA⟩
  refine ⟨hk1, hkA.trans_eq (mercStateFrom_top_eq_cusumFrom hm p llrFn hs₀_lvl hs₀_stat ω k
    fun j hj ↦ ?_).symm⟩
  by_cases hj0 : j = 0
  · subst hj0; rw [mercStateFrom_zero]; exact hs₀_lvl
  · exact le_antisymm (validSubState_mercStateFrom hm p llrFn hs₀_valid ω j).lvl_le
      (htop j (by omega))

private theorem min_add_nat_succ_le (a : ℝ≥0∞) {t n : ℕ} (ht : 1 ≤ t) :
    min ((t : ℝ≥0∞) + a) ((n + 1 : ℕ) : ℝ≥0∞) ≤ (t : ℝ≥0∞) + min a (n : ℝ≥0∞) := by
  by_cases ha : a ≤ (n : ℝ≥0∞)
  · rw [min_eq_left ha]
    exact min_le_left _ _
  · push Not at ha
    rw [min_eq_right ha.le]
    calc min ((t : ℝ≥0∞) + a) ((n + 1 : ℕ) : ℝ≥0∞)
        ≤ ((n + 1 : ℕ) : ℝ≥0∞) := min_le_right _ _
      _ ≤ ((t + n : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (by omega)
      _ = (t : ℝ≥0∞) + (n : ℝ≥0∞) := Nat.cast_add t n

private theorem min_toENNReal_mercStopTimeFrom_le_remStopTrunc {m : ℕ} {𝓧 : Fin m → Type*}
    (hm : 2 ≤ m) (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) :
    ∀ (n : ℕ) {s₀ : MERCUSUMState m},
      ValidSubState p s₀ → s₀.lvl = m → 0 ≤ s₀.stat → s₀.zeroLvl m = 0 →
      ∀ (ω : ExpSample m 𝓧),
      min (ENat.toENNReal (mercStopTimeFrom hm p llrFn s₀ ω)) (n : ℝ≥0∞) ≤
        remStopTrunc hm p llrFn n s₀ ω
  | 0, _, _, _, _, _, _ => by simp [remStopTrunc]
  | n + 1, s₀, hs₀_valid, hs₀_lvl, hs₀_stat, hs₀_zero, ω => by
    let Ztop : ℕ → ExpSample m 𝓧 → ℝ :=
      fun k x ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩)
    let τC := cusumFromStopTime s₀.stat Ztop p.A ω
    have hunfold : remStopTrunc hm p llrFn (n + 1) s₀ ω =
        match firstDropTime hm p llrFn s₀ ω with
        | ⊤ => ENat.toENNReal τC
        | some r₁ =>
          if τC < (r₁ : WithTop ℕ) then ENat.toENNReal τC
          else
            let s₁ := mercStateFrom hm p llrFn s₀ ω r₁
            let ρ := firstResetTime hm p llrFn s₁ (fun k ↦ ω (r₁ + k))
            let t₁ := r₁ + ρ
            (r₁ : ℝ≥0∞) + (sojournBound p.N (m - 1) : ℝ≥0∞) +
              remStopTrunc hm p llrFn n (mercInitState m) (fun k ↦ ω (t₁ + k)) := rfl
    rw [hunfold]
    cases hdrop : firstDropTime hm p llrFn s₀ ω with
    | top =>
      have hle := mercStopTimeFrom_le_of_top_cycle hm p llrFn hs₀_valid hs₀_lvl hs₀_stat ω
        ((firstDropTime_eq_top_iff hm p llrFn s₀ ω).mp hdrop)
      exact (min_le_left _ _).trans (ENat.toENNReal_mono hle)
    | coe r₁ =>
      dsimp only
      obtain ⟨⟨hr₁_pos, hs₁_lt⟩, hr₁_min⟩ :=
        (firstDropTime_eq_coe_iff hm p llrFn s₀ r₁ ω).mp hdrop
      split_ifs with hlt
      · have hle : mercStopTimeFrom hm p llrFn s₀ ω ≤ τC := by
          cases hτC : τC with
          | top => simp [hτC] at hlt
          | coe c =>
            rw [hτC] at hlt
            have hcr₁ : c < r₁ := WithTop.coe_lt_coe.mp hlt
            obtain ⟨j, hjc, hj1, hjA⟩ := cusumFromStopTime_le_iff.mp (le_of_eq hτC)
            have htop_j : ∀ u ≤ j, (mercStateFrom hm p llrFn s₀ ω u).lvl = m := by
              intro u hu
              by_cases hu0 : u = 0
              · subst hu0; rw [mercStateFrom_zero]; exact hs₀_lvl
              · exact le_antisymm (validSubState_mercStateFrom hm p llrFn hs₀_valid ω u).lvl_le
                  (hr₁_min u (by omega) (by omega))
            have hstat_j := mercStateFrom_top_eq_cusumFrom hm p llrFn hs₀_lvl hs₀_stat ω j htop_j
            have hstop_le : mercStopTimeFrom hm p llrFn s₀ ω ≤ (j : WithTop ℕ) :=
              (mercStopTimeFrom_le_iff hm p llrFn s₀ j ω).mpr ⟨j, le_rfl, hj1, hstat_j ▸ hjA⟩
            exact hstop_le.trans (WithTop.coe_le_coe.mpr hjc)
        exact (min_le_left _ _).trans (ENat.toENNReal_mono hle)
      · set s₁ := mercStateFrom hm p llrFn s₀ ω r₁
        have hs₁_valid : ValidSubState p s₁ := validSubState_mercStateFrom hm p llrFn hs₀_valid ω r₁
        have hs₁_zero : s₁.zeroLvl m = 0 :=
          mercStateFrom_zeroLvl_top hm p llrFn hs₀_valid hs₀_zero ω r₁
        set ρ := firstResetTime hm p llrFn s₁ (fun k ↦ ω (r₁ + k))
        obtain ⟨hρ_pos, hρ_le_K, hs₂_lvl, hs₂_stat⟩ :=
          firstResetTime_props hm p llrFn hs₁_valid hs₁_lt (fun k ↦ ω (r₁ + k))
        set t₁ := r₁ + ρ
        set s₂ := mercStateFrom hm p llrFn s₁ (fun k ↦ ω (r₁ + k)) ρ
        have hs₂_zero : s₂.zeroLvl m = 0 :=
          mercStateFrom_zeroLvl_top hm p llrFn hs₁_valid hs₁_zero (fun k ↦ ω (r₁ + k)) ρ
        have hstop_split :
            mercStopTimeFrom hm p llrFn s₀ ω ≤
              (t₁ : WithTop ℕ) +
                mercStopTimeFrom hm p llrFn (mercInitState m) (fun k ↦ ω (t₁ + k)) := by
          rw [← mercStopTimeFrom_eq_of_top_zero hm p llrFn hs₂_lvl hs₂_stat hs₂_zero]
          cases htail : mercStopTimeFrom hm p llrFn s₂ (fun k ↦ ω (t₁ + k)) with
          | top => exact le_top
          | coe d =>
            obtain ⟨k, hkd, hk1, hkA⟩ :=
              (mercStopTimeFrom_le_iff hm p llrFn s₂ d (fun k ↦ ω (t₁ + k))).mp (le_of_eq htail)
            have hshift :
                mercStateFrom hm p llrFn s₀ ω (t₁ + k) =
                  mercStateFrom hm p llrFn s₂ (fun j ↦ ω (t₁ + j)) k := by
              rw [show t₁ = r₁ + ρ from rfl, Nat.add_assoc, mercStateFrom_add, mercStateFrom_add]
              have hfun : (fun k ↦ ω (r₁ + (ρ + k))) = (fun j ↦ ω (r₁ + ρ + j)) :=
                funext fun j ↦ by rw [Nat.add_assoc]
              rw [hfun]
            have hle1 : mercStopTimeFrom hm p llrFn s₀ ω ≤ ((t₁ + k : ℕ) : WithTop ℕ) :=
              (mercStopTimeFrom_le_iff hm p llrFn s₀ (t₁ + k) ω).mpr
                ⟨t₁ + k, le_rfl, by omega, hshift ▸ hkA⟩
            exact hle1.trans (by
              rw [Nat.cast_add]
              exact add_le_add_right (Nat.cast_le.mpr hkd) _)
        have hih := min_toENNReal_mercStopTimeFrom_le_remStopTrunc hm p llrFn n
          (validSubState_mercInitState p) (mercInitState_lvl m)
          (le_of_eq (mercInitState_stat m).symm) (mercInitState_zeroLvl m m)
          (fun k ↦ ω (t₁ + k))
        calc min (ENat.toENNReal (mercStopTimeFrom hm p llrFn s₀ ω)) ((n + 1 : ℕ) : ℝ≥0∞)
            ≤ min ((t₁ : ℝ≥0∞) +
                ENat.toENNReal
                  (mercStopTimeFrom hm p llrFn (mercInitState m) (fun k ↦ ω (t₁ + k))))
                ((n + 1 : ℕ) : ℝ≥0∞) := by
              gcongr
              let τ₀ : ℕ∞ := mercStopTimeFrom hm p llrFn s₀ ω
              let τ₁ : ℕ∞ :=
                mercStopTimeFrom hm p llrFn (mercInitState m) (fun k ↦ ω (t₁ + k))
              have hm1 := ENat.toENNReal_mono (show τ₀ ≤ (t₁ : ℕ∞) + τ₁ from hstop_split)
              rwa [ENat.toENNReal_add, ENat.toENNReal_coe] at hm1
          _ ≤ (t₁ : ℝ≥0∞) +
                min (ENat.toENNReal
                  (mercStopTimeFrom hm p llrFn (mercInitState m) (fun k ↦ ω (t₁ + k))))
                  (n : ℝ≥0∞) :=
              min_add_nat_succ_le _ (by omega)
          _ ≤ (t₁ : ℝ≥0∞) + remStopTrunc hm p llrFn n (mercInitState m) (fun k ↦ ω (t₁ + k)) :=
              add_le_add_right hih _
          _ ≤ (r₁ : ℝ≥0∞) + (sojournBound p.N (m - 1) : ℝ≥0∞) +
                remStopTrunc hm p llrFn n (mercInitState m) (fun k ↦ ω (t₁ + k)) := by
              dsimp only [t₁]
              rw [Nat.cast_add]
              gcongr

theorem toENNReal_mercStopTimeFrom_le_iSup_remStopTrunc {m : ℕ} {𝓧 : Fin m → Type*}
    (hm : 2 ≤ m) (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₀ : MERCUSUMState m}
    (hs₀_valid : ValidSubState p s₀) (hs₀_lvl : s₀.lvl = m) (hs₀_stat : 0 ≤ s₀.stat)
    (hs₀_zero : s₀.zeroLvl m = 0) (ω : ExpSample m 𝓧) :
    ENat.toENNReal (mercStopTimeFrom hm p llrFn s₀ ω) ≤
      ⨆ n : ℕ, remStopTrunc hm p llrFn n s₀ ω := by
  have hsup : ENat.toENNReal (mercStopTimeFrom hm p llrFn s₀ ω) ≤
      ⨆ n : ℕ, min (ENat.toENNReal (mercStopTimeFrom hm p llrFn s₀ ω)) (n : ℝ≥0∞) := by
    let τ : ℕ∞ := mercStopTimeFrom hm p llrFn s₀ ω
    change ENat.toENNReal τ ≤ ⨆ n : ℕ, min (ENat.toENNReal τ) (n : ℝ≥0∞)
    by_cases htop : τ = (⊤ : ℕ∞)
    · rw [htop, ENat.toENNReal_top]
      simpa [min_top_left] using ENNReal.iSup_natCast.symm.le
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (htop : (τ : WithTop ℕ) ≠ ⊤)
      have hk_eq : τ = (k : ℕ∞) := hk.symm
      rw [hk_eq, ENat.toENNReal_coe]
      exact le_iSup_of_le k (by simp)
  exact hsup.trans (iSup_mono fun n ↦
    min_toENNReal_mercStopTimeFrom_le_remStopTrunc hm p llrFn n hs₀_valid hs₀_lvl hs₀_stat
      hs₀_zero ω)

/-! ### Cycle Drop Time and CUSUM Shift Identities -/

private lemma sInf_withTop_nat_eq_of_first_equiv {P Q : ℕ → Prop}
    (hstep : ∀ r : ℕ, 1 ≤ r → (∀ j < r, 1 ≤ j → ¬ P j ∧ ¬ Q j) → (P r ↔ Q r)) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {r : ℕ | 1 ≤ r ∧ P r}) =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {r : ℕ | 1 ≤ r ∧ Q r}) := by
  have hcoe : ∀ r : ℕ,
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | 1 ≤ k ∧ P k}) = (r : WithTop ℕ) ↔
        sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | 1 ≤ k ∧ Q k}) = (r : WithTop ℕ) := by
    intro r
    rw [withTop_nat_sInf_image_eq_coe_iff, withTop_nat_sInf_image_eq_coe_iff]
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hr1, hPr⟩, hmin⟩ ↦ ?_, fun ⟨⟨hr1, hQr⟩, hmin⟩ ↦ ?_⟩
    · have hboth : ∀ j < r, 1 ≤ j → ¬ P j ∧ ¬ Q j := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
          intro hjr hj1
          have hnPj : ¬ P j := fun hPj ↦ Nat.not_le.mpr hjr (hmin j ⟨hj1, hPj⟩)
          have hprev : ∀ u < j, 1 ≤ u → ¬ P u ∧ ¬ Q u :=
            fun u huj hu1 ↦ ih u huj (huj.trans hjr) hu1
          exact ⟨hnPj, fun hQj ↦ hnPj ((hstep j hj1 hprev).mpr hQj)⟩
      refine ⟨⟨hr1, (hstep r hr1 hboth).mp hPr⟩, fun k ⟨hk1, hQk⟩ ↦ ?_⟩
      by_contra hkr
      push Not at hkr
      exact (hboth k hkr hk1).2 hQk
    · have hboth : ∀ j < r, 1 ≤ j → ¬ P j ∧ ¬ Q j := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
          intro hjr hj1
          have hnQj : ¬ Q j := fun hQj ↦ Nat.not_le.mpr hjr (hmin j ⟨hj1, hQj⟩)
          have hprev : ∀ u < j, 1 ≤ u → ¬ P u ∧ ¬ Q u :=
            fun u huj hu1 ↦ ih u huj (huj.trans hjr) hu1
          exact ⟨fun hPj ↦ hnQj ((hstep j hj1 hprev).mp hPj), hnQj⟩
      refine ⟨⟨hr1, (hstep r hr1 hboth).mpr hQr⟩, fun k ⟨hk1, hPk⟩ ↦ ?_⟩
      by_contra hkr
      push Not at hkr
      exact (hboth k hkr hk1).1 hPk
  cases h1 : sInf ((Nat.cast : ℕ → WithTop ℕ) '' {r : ℕ | 1 ≤ r ∧ P r}) with
  | top =>
    cases h2 : sInf ((Nat.cast : ℕ → WithTop ℕ) '' {r : ℕ | 1 ≤ r ∧ Q r}) with
    | top => rfl
    | coe r =>
      have h1' := (hcoe r).mpr h2
      rw [h1] at h1'
      exact False.elim (WithTop.coe_ne_top h1'.symm)
  | coe r =>
    exact ((hcoe r).mp h1).symm

theorem firstDropTime_mercInitState_eq_firstNegPassage {m : ℕ} {𝓧 : Fin m → Type*}
    (hm : 2 ≤ m) (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    firstDropTime hm p llrFn (mercInitState m) ω =
      ProbabilityTheory.firstNegPassage
        (fun k (x : ExpSample m 𝓧) ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩)) ω := by
  let Ztop : ℕ → ExpSample m 𝓧 → ℝ :=
    fun k x ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩)
  have hprefix : ∀ r : ℕ,
      (∀ j ≤ r, 1 ≤ j →
        ¬ (mercStateFrom hm p llrFn (mercInitState m) ω j).lvl < m ∧
          ¬ partialSumProcess Ztop j ω < 0) →
        (mercStateFrom hm p llrFn (mercInitState m) ω r).lvl = m ∧
          (mercStateFrom hm p llrFn (mercInitState m) ω r).stat = partialSumProcess Ztop r ω := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hprev
      obtain ⟨hr_lvl, hr_stat⟩ := ih (fun j hj hj1 ↦ hprev j (Nat.le_succ_of_le hj) hj1)
      have hr1 := hprev (r + 1) le_rfl (by omega)
      have hr1_lvl : (mercStateFrom hm p llrFn (mercInitState m) ω (r + 1)).lvl = m :=
        le_antisymm
          (validSubState_mercStateFrom hm p llrFn (validSubState_mercInitState p) ω (r + 1)).lvl_le
          (not_lt.mp hr1.1)
      refine ⟨hr1_lvl, ?_⟩
      rw [mercStateFrom_succ] at hr1_lvl ⊢
      rcases stepState_top_iff hm p llrFn hr_lvl (ω r) with ⟨_, heq⟩
      rw [heq hr1_lvl, hr_stat, partialSumProcess_succ]
  rw [firstDropTime, firstNegPassage_def]
  refine sInf_withTop_nat_eq_of_first_equiv fun r hr1 hprev ↦ ?_
  obtain ⟨hr_lvl, hr_stat⟩ := hprefix (r - 1) (fun j hj hj1 ↦ hprev j (by omega) hj1)
  have hr_eq : r = (r - 1) + 1 := by omega
  have hr_le : (mercStateFrom hm p llrFn (mercInitState m) ω r).lvl ≤ m :=
    (validSubState_mercStateFrom hm p llrFn (validSubState_mercInitState p) ω r).lvl_le
  rw [hr_eq, mercStateFrom_succ, partialSumProcess_succ]
  rcases stepState_top_iff hm p llrFn hr_lvl (ω (r - 1)) with ⟨hiff, _⟩
  rw [hr_stat] at hiff
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have heq_m := hiff.mpr hge
    omega
  · intro hneg
    by_contra hge
    push Not at hge
    have heq_m :
        (stepState hm p llrFn (mercStateFrom hm p llrFn (mercInitState m) ω (r - 1))
          (stepObs (stateAction hm (mercStateFrom hm p llrFn (mercInitState m) ω (r - 1)))
            (ω (r - 1)))).lvl = m := by
      refine le_antisymm ?_ hge
      rw [← mercStateFrom_succ hm p llrFn (mercInitState m) ω (r - 1), ← hr_eq]
      exact hr_le
    linarith [hiff.mp heq_m]

theorem cusumFrom_eq_zero_at_firstDropTime {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₀ : MERCUSUMState m}
    (hs₀_valid : ValidSubState p s₀) (hs₀_lvl : s₀.lvl = m) (hs₀_stat : 0 ≤ s₀.stat)
    {r₁ : ℕ} {ω : ExpSample m 𝓧}
    (hdrop : firstDropTime hm p llrFn s₀ ω = (r₁ : WithTop ℕ)) :
    let Ztop : ℕ → ExpSample m 𝓧 → ℝ :=
      fun k x ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩)
    cusumFrom s₀.stat Ztop r₁ ω = 0 ∧ cusumProcess Ztop r₁ ω = 0 := by
  dsimp only
  set Ztop : ℕ → ExpSample m 𝓧 → ℝ :=
    fun k x ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩)
  obtain ⟨⟨hr₁_pos, hr₁_lt⟩, hr₁_min⟩ :=
    (firstDropTime_eq_coe_iff hm p llrFn s₀ r₁ ω).mp hdrop
  have hr_eq : r₁ = (r₁ - 1) + 1 := by omega
  have htop_prev : ∀ u ≤ r₁ - 1, (mercStateFrom hm p llrFn s₀ ω u).lvl = m := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; rw [mercStateFrom_zero]; exact hs₀_lvl
    · exact le_antisymm (validSubState_mercStateFrom hm p llrFn hs₀_valid ω u).lvl_le
        (hr₁_min u (by omega) (by omega))
  have hstat_prev :=
    mercStateFrom_top_eq_cusumFrom hm p llrFn hs₀_lvl hs₀_stat ω (r₁ - 1) htop_prev
  have hlvl_prev := htop_prev (r₁ - 1) le_rfl
  rcases stepState_top_iff hm p llrFn hlvl_prev (ω (r₁ - 1)) with ⟨hiff, _⟩
  have hneg : (mercStateFrom hm p llrFn s₀ ω (r₁ - 1)).stat +
      llrFn ⟨m - 1, by omega⟩ (ω (r₁ - 1) ⟨m - 1, by omega⟩) < 0 := by
    by_contra hge
    push Not at hge
    have hm_eq := hiff.mpr hge
    rw [← mercStateFrom_succ hm p llrFn s₀ ω (r₁ - 1), ← hr_eq] at hm_eq
    omega
  have hcusum0 : cusumFrom s₀.stat Ztop r₁ ω = 0 := by
    rw [hr_eq, cusumFrom_succ]
    refine max_eq_right ?_
    rw [← hstat_prev]
    exact hneg.le
  have hproc0 : cusumProcess Ztop r₁ ω = 0 :=
    le_antisymm ((cusumProcess_le_cusumFrom hs₀_stat Ztop r₁ ω).trans_eq hcusum0)
      (cusumProcess_nonneg Ztop r₁ ω)
  exact ⟨hcusum0, hproc0⟩

theorem firstDropTime_eq_top_of_forall_nonneg_partialSum {m : ℕ} {𝓧 : Fin m → Type*}
    (hm : 2 ≤ m) (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₀ : MERCUSUMState m}
    (hs₀_lvl : s₀.lvl = m) (hs₀_stat : 0 ≤ s₀.stat) {ω : ExpSample m 𝓧}
    (hnonneg : ∀ n : ℕ, 0 ≤ partialSumProcess
      (fun k (x : ExpSample m 𝓧) ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩)) n ω) :
    firstDropTime hm p llrFn s₀ ω = ⊤ := by
  let Ztop : ℕ → ExpSample m 𝓧 → ℝ :=
    fun k x ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩)
  have hstay : ∀ r : ℕ, ∀ j ≤ r, (mercStateFrom hm p llrFn s₀ ω j).lvl = m := by
    intro r
    induction r with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      rw [mercStateFrom_zero]; exact hs₀_lvl
    | succ r ih =>
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact ih j (Nat.lt_succ_iff.mp hlt)
      · have hstat_r := mercStateFrom_top_eq_add_partialSum hm p llrFn hs₀_lvl ω r ih
        rw [mercStateFrom_succ]
        rcases stepState_top_iff hm p llrFn (ih r le_rfl) (ω r) with ⟨hiff, _⟩
        refine hiff.mpr ?_
        rw [hstat_r]
        have hps := hnonneg (r + 1)
        rw [partialSumProcess_succ] at hps
        linarith
  exact (firstDropTime_eq_top_iff hm p llrFn s₀ ω).mpr fun r _ ↦ (hstay r r le_rfl).ge

end PathwiseComparison

end Papers.arxiv_2610_16055
