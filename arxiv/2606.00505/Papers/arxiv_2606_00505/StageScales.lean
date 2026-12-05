module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wai Lee, "Prescribed realisation of
   longest runs in continued fractions", arXiv:2606.00505, https://arxiv.org/abs/2606.00505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00505.BasicLemmas

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage Scale Sequences and Asymptotic Bounds

Formalizes the stage parameter sequences ($H_\lambda$, $t_k$, $r_k$, $m_k$, $g_k$, $p_k$, $q_k$,
$s_k$, $d_k$, $l_k$) and Proposition 1 of Ying Wai Lee,
*Prescribed realisation of longest runs in continued fractions* (`arXiv:2606.00505`, Section 4).

## Main declarations

- `Papers.arxiv_2606_00505.HParam`
- `Papers.arxiv_2606_00505.stageT`, `Papers.arxiv_2606_00505.stageR`,
  `Papers.arxiv_2606_00505.stageM`, `Papers.arxiv_2606_00505.stageG`,
  `Papers.arxiv_2606_00505.stageP`, `Papers.arxiv_2606_00505.stageQ`,
  `Papers.arxiv_2606_00505.stageS`, `Papers.arxiv_2606_00505.stageD`,
  `Papers.arxiv_2606_00505.stageL`, `Papers.arxiv_2606_00505.freeStart`
- `Papers.arxiv_2606_00505.scale_inputs_final` (Proposition 1)

## Source correspondence

`main.tex` (`arXiv:2606.00505`), Section 4 (lines 298–369):
definitions of $H_\lambda$ and $(t_k, r_k, m_k, g_k, p_k, q_k, s_k, d_k, l_k)$, and Proposition 1
(`\label{prop:scale-inputs-final}`, `\eqref{eq:scale-inputs-final}`,
`\eqref{eq:ell-eventual-bound-final}`).

## Formalization Notes

None.
-/

public section

open Filter GenContFract Topology

namespace Papers.arxiv_2606_00505

/-! ### Stage Parameters and Elementary Properties -/

section StageDefs

/-- Scaling constant $H_\lambda \coloneqq \lfloor \log \tau_\lambda / \log \varphi \rfloor + 1$. -/
noncomputable def HParam (lam : ℕ) : ℕ :=
  ⌊Real.log (metallicMean lam) / Real.log Real.goldenRatio⌋₊ + 1

/-- Definitional equation for `HParam`. -/
theorem HParam_def (lam : ℕ) :
    HParam lam = ⌊Real.log (metallicMean lam) / Real.log Real.goldenRatio⌋₊ + 1 := by rfl

/-- `HParam lam ≥ 1` for every `lam : ℕ`. -/
theorem one_le_HParam (lam : ℕ) : 1 ≤ HParam lam :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- `log τ_λ < H_λ * log φ` for every `lam : ℕ`. -/
theorem log_metallicMean_lt_HParam_mul_log_goldenRatio (lam : ℕ) :
    Real.log (metallicMean lam) < (HParam lam : ℝ) * Real.log Real.goldenRatio := by
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlt := Nat.lt_floor_add_one (Real.log (metallicMean lam) / Real.log Real.goldenRatio)
  rw [HParam_def, Nat.cast_add, Nat.cast_one]
  exact (div_lt_iff₀ hlogφ).mp hlt

/-- Starting position $t_k$ of stage $k + 1$ ($t_0 = 1$, $t_k = t_{k-1} + l_k$). -/
noncomputable def stageT (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let t := stageT lam f M k
    let r := f t
    let m := Nat.sqrt r
    let g := M * HParam lam * r
    let p := g / m
    let s := f (t + g)
    let d := 2 * p + 2 + s
    t + (g + d)

/-- Target scale $r_k \coloneqq f(t_{k-1})$ at the start of stage $k$. -/
noncomputable def stageR (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : ℕ :=
  f (stageT lam f M (k - 1))

/-- Auxiliary subdivision length $m_k \coloneqq \lfloor \sqrt{r_k} \rfloor$ at stage $k$. -/
noncomputable def stageM (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : ℕ :=
  Nat.sqrt (stageR lam f M k)

/-- Retained free length $g_k \coloneqq M H_\lambda r_k$ at stage $k$. -/
noncomputable def stageG (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : ℕ :=
  M * HParam lam * stageR lam f M k

/-- Number of full free sub-blocks $p_k \coloneqq \lfloor g_k / m_k \rfloor$ at stage $k$. -/
noncomputable def stageP (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : ℕ :=
  stageG lam f M k / stageM lam f M k

/-- Remainder free sub-block length $q_k \coloneqq g_k - p_k m_k$ at stage $k$. -/
noncomputable def stageQ (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : ℕ :=
  stageG lam f M k - stageP lam f M k * stageM lam f M k

/-- Prescribed run length $s_k \coloneqq f(t_{k-1} + g_k)$ at stage $k$. -/
noncomputable def stageS (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : ℕ :=
  f (stageT lam f M (k - 1) + stageG lam f M k)

/-- Inserted non-free length $d_k \coloneqq 2 p_k + 2 + s_k$ at stage $k$. -/
noncomputable def stageD (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : ℕ :=
  2 * stageP lam f M k + 2 + stageS lam f M k

/-- Total length $l_k \coloneqq g_k + d_k$ of stage $k$. -/
noncomputable def stageL (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : ℕ :=
  stageG lam f M k + stageD lam f M k

/-- Cumulative free-digit offset before stage `k`: `∑ j ∈ [1, k), g_j`. -/
noncomputable def freeStart (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 1 k, stageG lam f M j

/-- `stageT lam f M 0 = 1`. -/
@[simp, grind =]
theorem stageT_zero (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) : stageT lam f M 0 = 1 := by rfl

/-- Recurrence `stageT lam f M (k + 1) = stageT lam f M k + stageL lam f M (k + 1)`. -/
theorem stageT_succ (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageT lam f M (k + 1) = stageT lam f M k + stageL lam f M (k + 1) := by rfl

/-- For `1 ≤ k`, `stageT lam f M k = stageT lam f M (k - 1) + stageL lam f M k`. -/
theorem stageT_eq_prev_add_stageL (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    stageT lam f M k = stageT lam f M (k - 1) + stageL lam f M k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact stageT_succ lam f M j

/-- Definitional equation for `stageR`. -/
theorem stageR_def (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageR lam f M k = f (stageT lam f M (k - 1)) := by rfl

/-- Definitional equation for `stageM`. -/
theorem stageM_def (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageM lam f M k = Nat.sqrt (stageR lam f M k) := by rfl

/-- `stageM` equals the real floor `⌊√r_k⌋₊`. -/
theorem stageM_eq_floor_sqrt (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageM lam f M k = ⌊Real.sqrt (stageR lam f M k : ℝ)⌋₊ := by
  rw [stageM_def]
  symm
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  have h1 : Nat.sqrt (stageR lam f M k) * Nat.sqrt (stageR lam f M k) ≤ stageR lam f M k :=
    Nat.sqrt_le _
  have h2 : stageR lam f M k < (Nat.sqrt (stageR lam f M k) + 1) *
      (Nat.sqrt (stageR lam f M k) + 1) := Nat.lt_succ_sqrt _
  constructor
  · rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast h1
  · rw [Real.sqrt_lt' (by positivity), sq]
    exact_mod_cast h2

/-- Definitional equation for `stageG`. -/
theorem stageG_def (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageG lam f M k = M * HParam lam * stageR lam f M k := by rfl

/-- Definitional equation for `stageP`. -/
theorem stageP_def (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageP lam f M k = stageG lam f M k / stageM lam f M k := by rfl

/-- Definitional equation for `stageQ`. -/
theorem stageQ_def (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageQ lam f M k = stageG lam f M k - stageP lam f M k * stageM lam f M k := by rfl

/-- Definitional equation for `stageS`. -/
theorem stageS_def (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageS lam f M k = f (stageT lam f M (k - 1) + stageG lam f M k) := by rfl

/-- Definitional equation for `stageD`. -/
theorem stageD_def (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageD lam f M k = 2 * stageP lam f M k + 2 + stageS lam f M k := by rfl

/-- Definitional equation for `stageL`. -/
theorem stageL_def (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageL lam f M k = stageG lam f M k + stageD lam f M k := by rfl

/-- Definitional equation for `freeStart`. -/
theorem freeStart_def (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    freeStart lam f M k = ∑ j ∈ Finset.Ico 1 k, stageG lam f M j := by rfl

/-- `freeStart lam f M 1 = 0`. -/
@[simp, grind =]
theorem freeStart_one (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) : freeStart lam f M 1 = 0 := by
  simp [freeStart_def]

/-- For `1 ≤ k`, `freeStart lam f M (k + 1) = freeStart lam f M k + stageG lam f M k`. -/
theorem freeStart_succ (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    freeStart lam f M (k + 1) = freeStart lam f M k + stageG lam f M k := by
  rw [freeStart_def, freeStart_def, Finset.sum_Ico_succ_top hk]

/-- Every stage has length `stageL ≥ 2`. -/
theorem two_le_stageL (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : 2 ≤ stageL lam f M k := by
  rw [stageL_def, stageD_def]; omega

/-- `stageT lam f M` is strictly increasing (unconditionally). -/
theorem stageT_strictMono (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) : StrictMono (stageT lam f M) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [stageT_succ]
    have := two_le_stageL lam f M (k + 1)
    omega

/-- `1 ≤ stageT lam f M k` for every `k : ℕ`. -/
theorem one_le_stageT (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : 1 ≤ stageT lam f M k := by
  have := (stageT_strictMono lam f M).monotone (Nat.zero_le k)
  simpa using this

/-- `k + 1 ≤ stageT lam f M k` for every `k : ℕ`. -/
theorem succ_le_stageT (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) : k + 1 ≤ stageT lam f M k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [stageT_succ]
    have := two_le_stageL lam f M (n + 1)
    omega

/-- `stageT lam f M k = 1 + ∑ j ∈ Icc 1 k, stageL lam f M j`. -/
theorem stageT_eq_one_add_sum_stageL (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageT lam f M k = 1 + ∑ j ∈ Finset.Icc 1 k, stageL lam f M j := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [stageT_succ, ih, show Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) from rfl,
      Finset.sum_Ico_succ_top (by omega), show Finset.Ico 1 (n + 1) = Finset.Icc 1 n from rfl,
      add_assoc]

/-- `stageT lam f M` tends to `∞`. -/
theorem tendsto_stageT (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) :
    Tendsto (stageT lam f M) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (succ_le_stageT lam f M k)) tendsto_id

/-- Division identity `stageP * stageM + stageQ = stageG`. -/
theorem stageP_mul_stageM_add_stageQ (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageP lam f M k * stageM lam f M k + stageQ lam f M k = stageG lam f M k := by
  rw [stageQ_def, stageP_def]
  have hle : stageG lam f M k / stageM lam f M k * stageM lam f M k ≤ stageG lam f M k :=
    Nat.div_mul_le_self _ _
  omega

/-- `stageP * stageM ≤ stageG`. -/
theorem stageP_mul_stageM_le_stageG (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) :
    stageP lam f M k * stageM lam f M k ≤ stageG lam f M k := by
  have := stageP_mul_stageM_add_stageQ lam f M k
  omega

/-- When `1 ≤ stageM k`, `stageQ k < stageM k` and `stageQ k = stageG k % stageM k`. -/
theorem stageQ_lt_stageM {lam : ℕ} {f : ℕ → ℕ} {M k : ℕ} (hm : 1 ≤ stageM lam f M k) :
    stageQ lam f M k < stageM lam f M k := by
  rw [stageQ_def, stageP_def]
  have hmod := Nat.div_add_mod (stageG lam f M k) (stageM lam f M k)
  rw [mul_comm] at hmod
  have hq : stageG lam f M k - stageG lam f M k / stageM lam f M k * stageM lam f M k =
      stageG lam f M k % stageM lam f M k := by
    calc stageG lam f M k - stageG lam f M k / stageM lam f M k * stageM lam f M k
        = (stageG lam f M k / stageM lam f M k * stageM lam f M k +
            stageG lam f M k % stageM lam f M k) -
          stageG lam f M k / stageM lam f M k * stageM lam f M k := by rw [hmod]
      _ = stageG lam f M k % stageM lam f M k := Nat.add_sub_cancel_left _ _
  rw [hq]
  exact Nat.mod_lt _ hm

/-- For admissible `f`, `1 ≤ stageR k`. -/
theorem one_le_stageR {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M k : ℕ) :
    1 ≤ stageR lam f M k :=
  hf.one_le (one_le_stageT lam f M (k - 1))

/-- For admissible `f`, `1 ≤ stageM k`. -/
theorem one_le_stageM {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M k : ℕ) :
    1 ≤ stageM lam f M k := by
  rw [stageM_def]
  exact Nat.le_sqrt.mpr (by simpa using one_le_stageR (lam := lam) hf M k)

/-- For admissible `f` and `1 ≤ M`, `1 ≤ stageG k`. -/
theorem one_le_stageG {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    1 ≤ stageG lam f M k := by
  rw [stageG_def]
  have hH := one_le_HParam lam
  have hr := one_le_stageR (lam := lam) hf M k
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

/-- For admissible `f`, `1 ≤ stageS k`. -/
theorem one_le_stageS {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M k : ℕ) :
    1 ≤ stageS lam f M k := by
  rw [stageS_def]
  exact hf.one_le (Nat.le_add_right_of_le (one_le_stageT lam f M (k - 1)))

/-- For admissible `f`, `stageR k ≤ stageS k`. -/
theorem stageR_le_stageS {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M k : ℕ) :
    stageR lam f M k ≤ stageS lam f M k :=
  hf.mono (one_le_stageT lam f M (k - 1)) (Nat.le_add_right _ _)

/-- For admissible `f`, `stageR` is monotone on `k ≥ 1`. -/
theorem stageR_mono {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) : stageR lam f M j ≤ stageR lam f M k :=
  hf.mono (one_le_stageT lam f M (j - 1)) ((stageT_strictMono lam f M).monotone (by omega))

/-- For admissible `f`, `stageM` is monotone on `k ≥ 1`. -/
theorem stageM_mono {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) : stageM lam f M j ≤ stageM lam f M k :=
  Nat.sqrt_le_sqrt (stageR_mono hf M hj hjk)

/-- For admissible `f`, `stageS` is monotone on `k ≥ 1`. -/
theorem stageS_mono {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) : stageS lam f M j ≤ stageS lam f M k := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_rfl
  · rw [stageS_def, stageS_def]
    refine hf.mono (Nat.le_add_right_of_le (one_le_stageT lam f M (j - 1))) ?_
    have htj : stageT lam f M (j - 1) + stageG lam f M j ≤ stageT lam f M j := by
      rw [stageT_eq_prev_add_stageL lam f M hj, stageL_def]
      omega
    have htk : stageT lam f M j ≤ stageT lam f M (k - 1) :=
      (stageT_strictMono lam f M).monotone (by omega)
    omega

/-- For admissible `f` and `1 ≤ M`, `freeStart` is strictly increasing on `k ≥ 1`. -/
theorem freeStart_strictMonoOn {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) {M : ℕ} (hM : 1 ≤ M)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    freeStart lam f M j < freeStart lam f M k := by
  induction k with
  | zero => omega
  | succ n ih =>
    rw [freeStart_succ lam f M (by omega)]
    have hg : 1 ≤ stageG lam f M n := one_le_stageG hf hM n
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with rfl | hlt
    · omega
    · exact (ih hlt).trans (by omega)

/-- For admissible `f` and `1 ≤ M`, `k - 1 ≤ freeStart lam f M k` for `1 ≤ k`. -/
theorem sub_one_le_freeStart {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) {M : ℕ} (hM : 1 ≤ M)
    {k : ℕ} (hk : 1 ≤ k) : k - 1 ≤ freeStart lam f M k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, freeStart_succ lam f M (by omega)]
    have hg := one_le_stageG (lam := lam) hf hM (m + 1)
    have hih := ih (by omega)
    omega

/-- For admissible `f`, `stageR k → ∞`. -/
theorem tendsto_stageR {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ) :
    Tendsto (stageR lam f M) atTop atTop :=
  hf.tendsto_atTop.comp ((tendsto_stageT lam f M).comp (tendsto_sub_atTop_nat 1))

/-- For admissible `f`, `stageM k → ∞`. -/
theorem tendsto_stageM {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ) :
    Tendsto (stageM lam f M) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp (tendsto_stageR (lam := lam) hf M) (b * b)
  exact ⟨K, fun k hk ↦ Nat.le_sqrt.mpr (hK k hk)⟩

/-- For admissible `f`, `stageS k → ∞`. -/
theorem tendsto_stageS {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ) :
    Tendsto (stageS lam f M) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ stageR_le_stageS hf M k) (tendsto_stageR hf M)

end StageDefs

/-! ### Proposition 1 -/

section PropScaleInputs

/-- First limit of Proposition 1: `s_k / r_k → 1`. -/
theorem tendsto_stageS_div_stageR {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f)
    {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun k ↦ (stageS lam f M k : ℝ) / (stageR lam f M k : ℝ)) atTop (𝓝 1) := by
  have hC : 1 ≤ M * HParam lam := Nat.mul_pos (by omega) (one_le_HParam lam)
  have hlim := (tendsto_admissible_add_mul_div hf (M * HParam lam) hC).comp
    ((tendsto_stageT lam f M).comp (tendsto_sub_atTop_nat 1))
  exact hlim

/-- Third limit of Proposition 1: `p_k / r_k → 0`. -/
theorem tendsto_stageP_div_stageR {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ) :
    Tendsto (fun k ↦ (stageP lam f M k : ℝ) / (stageR lam f M k : ℝ)) atTop (𝓝 0) := by
  have htop : Tendsto (fun k ↦ (stageM lam f M k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_stageM hf M)
  have hupper : Tendsto (fun k ↦ ((M * HParam lam : ℕ) : ℝ) / (stageM lam f M k : ℝ))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop htop
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) hupper
  have hr_pos : (0 : ℝ) < (stageR lam f M k : ℝ) := Nat.cast_pos.mpr (one_le_stageR hf M k)
  have hm_pos : (0 : ℝ) < (stageM lam f M k : ℝ) := Nat.cast_pos.mpr (one_le_stageM hf M k)
  rw [div_le_div_iff₀ hr_pos hm_pos]
  have hle : stageP lam f M k * stageM lam f M k ≤ (M * HParam lam) * stageR lam f M k := by
    simpa [stageG_def] using stageP_mul_stageM_le_stageG lam f M k
  exact_mod_cast hle

/-- Limit `l_k / r_k → M * H_λ + 1`. -/
theorem tendsto_stageL_div_stageR {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f)
    {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun k ↦ (stageL lam f M k : ℝ) / (stageR lam f M k : ℝ))
      atTop (𝓝 ((M * HParam lam : ℝ) + 1)) := by
  have h1 : Tendsto (fun k ↦ 2 * ((stageP lam f M k : ℝ) / (stageR lam f M k : ℝ)))
      atTop (𝓝 (2 * 0)) := (tendsto_stageP_div_stageR hf M).const_mul 2
  have h2 : Tendsto (fun k ↦ (2 : ℝ) / (stageR lam f M k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_stageR hf M))
  have h3 := tendsto_stageS_div_stageR (lam := lam) hf hM
  have hcomb :
      Tendsto (fun k ↦ (M * HParam lam : ℝ) +
          2 * ((stageP lam f M k : ℝ) / (stageR lam f M k : ℝ)) +
          (2 : ℝ) / (stageR lam f M k : ℝ) +
          (stageS lam f M k : ℝ) / (stageR lam f M k : ℝ))
        atTop (𝓝 ((M * HParam lam : ℝ) + 2 * 0 + 0 + 1)) :=
    ((tendsto_const_nhds.add h1).add h2).add h3
  rw [mul_zero, add_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards with k
  have hr_ne : (stageR lam f M k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (one_le_stageR hf M k)).ne'
  rw [stageL_def, stageD_def, stageG_def]
  push_cast
  field_simp
  ring

/-- Eventual bound `\eqref{eq:ell-eventual-bound-final}` of Proposition 1:
eventually `l_k ≤ (M * H_λ + 2) * r_k`. -/
theorem exists_stageL_le {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) {M : ℕ} (hM : 1 ≤ M) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k, K ≤ k → stageL lam f M k ≤ (M * HParam lam + 2) * stageR lam f M k := by
  have hlt : (M * HParam lam : ℝ) + 1 < (M * HParam lam : ℝ) + 2 := by linarith
  have hev : ∀ᶠ k in atTop,
      (stageL lam f M k : ℝ) / (stageR lam f M k : ℝ) < (M * HParam lam : ℝ) + 2 :=
    (tendsto_stageL_div_stageR hf hM).eventually (gt_mem_nhds hlt)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨max K 1, le_max_right _ _, fun k hk ↦ ?_⟩
  have hlt_k := hK k ((le_max_left _ _).trans hk)
  have hr_pos : (0 : ℝ) < (stageR lam f M k : ℝ) := Nat.cast_pos.mpr (one_le_stageR hf M k)
  have hreal : (stageL lam f M k : ℝ) ≤ ((M * HParam lam + 2) * stageR lam f M k : ℕ) := by
    push_cast
    exact ((div_lt_iff₀ hr_pos).mp hlt_k).le
  exact_mod_cast hreal

/-- Second limit of Proposition 1: `s_{k-1} / r_k → 1`. -/
theorem tendsto_stageS_prev_div_stageR {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f)
    {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun k ↦ (stageS lam f M (k - 1) : ℝ) / (stageR lam f M k : ℝ)) atTop (𝓝 1) := by
  obtain ⟨K, hK1, hK⟩ := exists_stageL_le (lam := lam) hf hM
  have hC : 1 ≤ M * HParam lam + 2 := by omega
  have hlim_ratio :
      Tendsto (fun k ↦ (stageR lam f M k : ℝ) / (stageR lam f M (k - 1) : ℝ)) atTop (𝓝 1) := by
    have hupper := (tendsto_admissible_add_mul_div hf (M * HParam lam + 2) hC).comp
      ((tendsto_stageT lam f M).comp (tendsto_sub_atTop_nat 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (K + 1)] with k hk
      have hr_pos : (0 : ℝ) < (stageR lam f M (k - 1) : ℝ) :=
        Nat.cast_pos.mpr (one_le_stageR hf M (k - 1))
      rw [one_le_div hr_pos]
      exact_mod_cast stageR_mono hf M (by omega) (by omega)
    · filter_upwards [eventually_ge_atTop (K + 1)] with k hk
      have hr_pos : (0 : ℝ) < (stageR lam f M (k - 1) : ℝ) :=
        Nat.cast_pos.mpr (one_le_stageR hf M (k - 1))
      have ht_le : stageT lam f M (k - 1) ≤
          stageT lam f M (k - 2) + (M * HParam lam + 2) * f (stageT lam f M (k - 2)) := by
        rw [stageT_eq_prev_add_stageL lam f M (by omega), show k - 1 - 1 = k - 2 by omega]
        exact Nat.add_le_add_left (hK (k - 1) (by omega)) _
      have hf_le : f (stageT lam f M (k - 1)) ≤
          f (stageT lam f M (k - 2) + (M * HParam lam + 2) * f (stageT lam f M (k - 2))) :=
        hf.mono (one_le_stageT lam f M (k - 1)) ht_le
      have h_eq : stageR lam f M (k - 1) = f (stageT lam f M (k - 2)) := by
        rw [stageR_def, show k - 1 - 1 = k - 2 by omega]
      dsimp only [Function.comp_apply]
      rw [stageR_def, h_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hf_le) (Nat.cast_nonneg _)
  have hinv : Tendsto (fun k ↦ (stageR lam f M (k - 1) : ℝ) / (stageR lam f M k : ℝ))
      atTop (𝓝 1) := by
    have h1 := hlim_ratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    rw [inv_one] at h1
    exact h1.congr fun k ↦ by rw [inv_div]
  have hs_prev : Tendsto (fun k ↦ (stageS lam f M (k - 1) : ℝ) / (stageR lam f M (k - 1) : ℝ))
      atTop (𝓝 1) :=
    (tendsto_stageS_div_stageR (lam := lam) hf hM).comp (tendsto_sub_atTop_nat 1)
  have hprod := hs_prev.mul hinv
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards with k
  have hr_ne : (stageR lam f M (k - 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (one_le_stageR hf M (k - 1))).ne'
  exact div_mul_div_cancel₀ hr_ne

/-- **Proposition 1**: combined asymptotic limits
`s_k / r_k → 1`, `s_{k-1} / r_k → 1`, `p_k / r_k → 0`, and eventual linear bound
`l_k ≤ (M H_λ + 2) r_k`. -/
theorem scale_inputs_final {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun k ↦ (stageS lam f M k : ℝ) / (stageR lam f M k : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ (stageS lam f M (k - 1) : ℝ) / (stageR lam f M k : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ (stageP lam f M k : ℝ) / (stageR lam f M k : ℝ)) atTop (𝓝 0) ∧
      ∃ K : ℕ, 1 ≤ K ∧ ∀ k, K ≤ k → stageL lam f M k ≤ (M * HParam lam + 2) * stageR lam f M k :=
  ⟨tendsto_stageS_div_stageR hf hM, tendsto_stageS_prev_div_stageR hf hM,
    tendsto_stageP_div_stageR hf M, exists_stageL_le hf hM⟩

end PropScaleInputs

end Papers.arxiv_2606_00505
