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

public import Papers.arxiv_2606_00505.CantorConstruction

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Continuant Distortion Estimates (Lemmas 7–8)

Formalizes the continuant distortion constants $C_\lambda$ and $\eta_{\lambda, M, \alpha}$,
Lemma 7, the positional retained word $W^-$ (`retainedWord`),
and Lemma 8 of Ying Wai Lee,
*Prescribed realisation of longest runs in continued fractions* (`arXiv:2606.00505`, Section 5).

## Main declarations

- `Papers.arxiv_2606_00505.CConst`, `Papers.arxiv_2606_00505.etaConst`,
  `Papers.arxiv_2606_00505.etaConst_pos`
- `Papers.arxiv_2606_00505.full_stage_comparison` (Lemma 7)
- `Papers.arxiv_2606_00505.retainedLen`, `Papers.arxiv_2606_00505.retainedWord`
- `Papers.arxiv_2606_00505.stage_prefix_comparison` (Lemma 8)

## Source correspondence

`main.tex` (`arXiv:2606.00505`), Section 5 (lines 495–589):
$C_\lambda$, $\eta_{\lambda,M,\alpha}$, Lemma 7, and
Lemma 8.

## Formalization Notes

None.
-/

public section

open Filter GenContFract Topology

namespace Papers.arxiv_2606_00505

/-! ### Distortion Constants and Continuant Concatenation Bounds -/

section ConstantsAndHelpers

/-- Separator continuant constant $C_\lambda \coloneqq 8(\lambda + 1)(\lambda + 2)$. -/
def CConst (lam : ℕ) : ℕ := 8 * (lam + 1) * (lam + 2)

/-- Definitional equation for `CConst`. -/
theorem CConst_def (lam : ℕ) : CConst lam = 8 * (lam + 1) * (lam + 2) := by rfl

/-- Lower bound `8 ≤ CConst lam`. -/
theorem eight_le_CConst (lam : ℕ) : 8 ≤ CConst lam := by
  rw [CConst_def]
  have h1 : 1 ≤ lam + 1 := by omega
  have h2 : 1 ≤ lam + 2 := by omega
  nlinarith

/-- Exponential margin parameter
$\eta_{\lambda, M, \alpha} \coloneqq
((1 - \alpha) M H_\lambda \log \varphi - \alpha \log \tau_\lambda) / 4$. -/
noncomputable def etaConst (lam M : ℕ) (α : ℝ) : ℝ :=
  ((1 - α) * (M : ℝ) * (HParam lam : ℝ) * Real.log Real.goldenRatio -
      α * Real.log (metallicMean lam)) / 4

/-- Definitional equation for `etaConst`. -/
theorem etaConst_def (lam M : ℕ) (α : ℝ) :
    etaConst lam M α =
      ((1 - α) * (M : ℝ) * (HParam lam : ℝ) * Real.log Real.goldenRatio -
          α * Real.log (metallicMean lam)) / 4 := by rfl

/-- Positivity of `etaConst lam M α` for `1 ≤ M` and `0 < α < M / (M + 1)`. -/
theorem etaConst_pos (lam : ℕ) {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < (M : ℝ) / ((M : ℝ) + 1)) :
    0 < etaConst lam M α := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
  have halpha_lt : α * ((M : ℝ) + 1) < (M : ℝ) := (lt_div_iff₀ hM1_pos).mp hα1
  have hcoeff : α < (1 - α) * (M : ℝ) := by linarith
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hH_pos : (0 : ℝ) < (HParam lam : ℝ) * Real.log Real.goldenRatio :=
    mul_pos (Nat.cast_pos.mpr (one_le_HParam lam)) hlogφ
  have hlog_lt := log_metallicMean_lt_HParam_mul_log_goldenRatio lam
  have hstep1 : α * Real.log (metallicMean lam) <
      α * ((HParam lam : ℝ) * Real.log Real.goldenRatio) :=
    mul_lt_mul_of_pos_left hlog_lt hα0
  have hstep2 : α * ((HParam lam : ℝ) * Real.log Real.goldenRatio) <
      (1 - α) * (M : ℝ) * ((HParam lam : ℝ) * Real.log Real.goldenRatio) :=
    mul_lt_mul_of_pos_right hcoeff hH_pos
  rw [etaConst_def]
  linarith

private lemma continuant_insert_pair_le (lam : ℕ) {a c : List ℕ}
    (ha : ∀ d ∈ a, 1 ≤ d) (hc : ∀ d ∈ c, 1 ≤ d) :
    continuant (a ++ [lam + 1, lam + 2] ++ c) ≤ CConst lam * continuant (a ++ c) := by
  have hpair_pos : ∀ d ∈ ([lam + 1, lam + 2] : List ℕ), 1 ≤ d := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  have hab_pos : ∀ d ∈ a ++ [lam + 1, lam + 2], 1 ≤ d := fun d hd ↦
    (List.mem_append.mp hd).elim (ha d) (hpair_pos d)
  have h1 := (continuant_append_bounds hab_pos hc).2
  have h2 := (continuant_append_bounds ha hpair_pos).2
  have h3 := (continuant_append_bounds ha hc).1
  have hpair : continuant ([lam + 1, lam + 2] : List ℕ) = (lam + 1) * (lam + 2) + 1 := by
    rw [continuant_cons_cons, continuant_singleton, continuant_nil]
  have hpair_le : continuant ([lam + 1, lam + 2] : List ℕ) ≤ 2 * (lam + 1) * (lam + 2) := by
    rw [hpair]
    have hmul : 1 ≤ (lam + 1) * (lam + 2) := Nat.mul_pos (by omega) (by omega)
    nlinarith
  calc continuant (a ++ [lam + 1, lam + 2] ++ c)
      ≤ 2 * (continuant (a ++ [lam + 1, lam + 2]) * continuant c) := h1
    _ ≤ 2 * ((2 * (continuant a * continuant [lam + 1, lam + 2])) * continuant c) := by
        gcongr
    _ = 4 * continuant [lam + 1, lam + 2] * (continuant a * continuant c) := by ring
    _ ≤ 4 * (2 * (lam + 1) * (lam + 2)) * continuant (a ++ c) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpair_le) h3
    _ = CConst lam * continuant (a ++ c) := by rw [CConst_def]; ring

private lemma continuant_append_tail_le (lam : ℕ) {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d)
    (u : ℕ) (hlam : 1 ≤ lam) {θ : List ℕ} (hθ : θ = [] ∨ θ = [lam + 2]) :
    continuant (a ++ [lam + 1] ++ List.replicate u lam ++ θ) ≤
      CConst lam * continuant (List.replicate u lam) * continuant a := by
  have hrep : ∀ d ∈ List.replicate u lam, 1 ≤ d := by
    intro d hd
    rcases List.mem_replicate.mp hd with ⟨_, rfl⟩
    omega
  have hs1 : ∀ d ∈ ([lam + 1] : List ℕ), 1 ≤ d := by
    intro d hd; simp at hd; omega
  have hmid : ∀ d ∈ ([lam + 1] ++ List.replicate u lam), 1 ≤ d := fun d hd ↦
    (List.mem_append.mp hd).elim (hs1 d) (hrep d)
  have hmid_le : continuant ([lam + 1] ++ List.replicate u lam) ≤
      2 * (lam + 1) * continuant (List.replicate u lam) := by
    have h := (continuant_append_bounds hs1 hrep).2
    rwa [continuant_singleton, ← mul_assoc] at h
  rcases hθ with rfl | rfl
  · rw [List.append_nil, List.append_assoc]
    have h1 := (continuant_append_bounds ha hmid).2
    have hcoeff : 4 * (lam + 1) ≤ 8 * (lam + 1) * (lam + 2) := by
      have h12 : 1 ≤ lam + 2 := by omega
      nlinarith
    calc continuant (a ++ ([lam + 1] ++ List.replicate u lam))
        ≤ 2 * (continuant a * continuant ([lam + 1] ++ List.replicate u lam)) := h1
      _ ≤ 2 * (continuant a * (2 * (lam + 1) * continuant (List.replicate u lam))) := by
          gcongr
      _ = 4 * (lam + 1) * continuant (List.replicate u lam) * continuant a := by ring
      _ ≤ 8 * (lam + 1) * (lam + 2) * continuant (List.replicate u lam) * continuant a := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)
      _ = CConst lam * continuant (List.replicate u lam) * continuant a := by
          rw [CConst_def]
  · have hs2 : ∀ d ∈ ([lam + 2] : List ℕ), 1 ≤ d := by
      intro d hd; simp at hd; omega
    have htail : ∀ d ∈ ([lam + 1] ++ List.replicate u lam ++ [lam + 2]), 1 ≤ d := fun d hd ↦
      (List.mem_append.mp hd).elim (hmid d) (hs2 d)
    have htail_le : continuant ([lam + 1] ++ List.replicate u lam ++ [lam + 2]) ≤
        2 * (2 * (lam + 1) * continuant (List.replicate u lam)) * (lam + 2) := by
      have h := (continuant_append_bounds hmid hs2).2
      rw [continuant_singleton] at h
      calc continuant ([lam + 1] ++ List.replicate u lam ++ [lam + 2])
          ≤ 2 * (continuant ([lam + 1] ++ List.replicate u lam) * (lam + 2)) := h
        _ ≤ 2 * (2 * (lam + 1) * continuant (List.replicate u lam) * (lam + 2)) := by
            gcongr
        _ = 2 * (2 * (lam + 1) * continuant (List.replicate u lam)) * (lam + 2) := by ring
    rw [show a ++ [lam + 1] ++ List.replicate u lam ++ [lam + 2] =
        a ++ ([lam + 1] ++ List.replicate u lam ++ [lam + 2]) by simp [List.append_assoc]]
    have h1 := (continuant_append_bounds ha htail).2
    calc continuant (a ++ ([lam + 1] ++ List.replicate u lam ++ [lam + 2]))
        ≤ 2 * (continuant a * continuant ([lam + 1] ++ List.replicate u lam ++ [lam + 2])) := h1
      _ ≤ 2 * (continuant a *
            (2 * (2 * (lam + 1) * continuant (List.replicate u lam)) * (lam + 2))) := by
          gcongr
      _ = CConst lam * continuant (List.replicate u lam) * continuant a := by
          rw [CConst_def]; ring

private lemma mem_flatMap_pieces_one_le (lam m r : ℕ) {U : List ℕ} (hU : ∀ d ∈ U, 1 ≤ d) :
    ∀ d ∈ (List.range r).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2],
      1 ≤ d := by
  intro d hd
  simp only [List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with ⟨_, _, h⟩
  rcases h with hdrop | rfl | rfl
  · exact hU d (List.mem_of_mem_drop (List.mem_of_mem_take hdrop))
  · omega
  · omega

private lemma continuant_flatMap_pieces_append_drop_le (lam m : ℕ) {U : List ℕ}
    (hU : ∀ d ∈ U, 1 ≤ d) (r : ℕ) :
    continuant (((List.range r).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
        U.drop (r * m)) ≤
      CConst lam ^ r * continuant U := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hdrop_split : U.drop (r * m) = (U.drop (r * m)).take m ++ U.drop ((r + 1) * m) := by
      have hadd : (r + 1) * m = r * m + m := by ring
      rw [hadd, ← List.drop_drop, List.take_append_drop]
    have ha_pos : ∀ d ∈ ((List.range r).flatMap fun i ↦
        ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++ (U.drop (r * m)).take m, 1 ≤ d := by
      intro d hd
      rcases List.mem_append.mp hd with h1 | h2
      · exact mem_flatMap_pieces_one_le lam m r hU d h1
      · exact hU d (List.mem_of_mem_drop (List.mem_of_mem_take h2))
    have hc_pos : ∀ d ∈ U.drop ((r + 1) * m), 1 ≤ d := fun d hd ↦
      hU d (List.mem_of_mem_drop hd)
    have hsplit :
        ((List.range (r + 1)).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
            U.drop ((r + 1) * m) =
          (((List.range r).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
              (U.drop (r * m)).take m) ++ [lam + 1, lam + 2] ++ U.drop ((r + 1) * m) := by
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rw [hsplit]
    calc continuant ((((List.range r).flatMap fun i ↦
            ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++ (U.drop (r * m)).take m) ++
            [lam + 1, lam + 2] ++ U.drop ((r + 1) * m))
        ≤ CConst lam * continuant ((((List.range r).flatMap fun i ↦
            ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++ (U.drop (r * m)).take m) ++
            U.drop ((r + 1) * m)) := continuant_insert_pair_le lam ha_pos hc_pos
      _ = CConst lam * continuant (((List.range r).flatMap fun i ↦
            ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++ U.drop (r * m)) := by
          rw [List.append_assoc, ← hdrop_split]
      _ ≤ CConst lam * (CConst lam ^ r * continuant U) := Nat.mul_le_mul_left _ ih
      _ = CConst lam ^ (r + 1) * continuant U := by ring

private lemma continuant_expandBlock_le {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} {M k : ℕ}
    {U : List ℕ} (hUlen : U.length = stageG lam f M k) (hU : ∀ d ∈ U, 1 ≤ d) :
    continuant (expandBlock lam f M k U) ≤
      CConst lam ^ (stageP lam f M k + 1) * continuant (List.replicate (stageS lam f M k) lam) *
        continuant U := by
  have hsum := stageP_mul_stageM_add_stageQ lam f M k
  have hrem_eq : (U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k) =
      U.drop (stageP lam f M k * stageM lam f M k) := by
    apply List.take_of_length_le
    rw [List.length_drop, hUlen]
    omega
  have hprefix_pos : ∀ d ∈ ((List.range (stageP lam f M k)).flatMap fun i ↦
      ((U.drop (i * stageM lam f M k)).take (stageM lam f M k)) ++ [lam + 1, lam + 2]) ++
        (U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k), 1 ≤ d := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · exact mem_flatMap_pieces_one_le lam (stageM lam f M k) (stageP lam f M k) hU d h1
    · exact hU d (List.mem_of_mem_drop (List.mem_of_mem_take h2))
  have hpre_le := continuant_flatMap_pieces_append_drop_le lam (stageM lam f M k) hU
    (stageP lam f M k)
  rw [← hrem_eq] at hpre_le
  rw [expandBlock_def]
  have h1 := continuant_append_tail_le lam hprefix_pos (stageS lam f M k) hlam (Or.inr rfl)
  calc continuant (((List.range (stageP lam f M k)).flatMap fun i ↦
          ((U.drop (i * stageM lam f M k)).take (stageM lam f M k)) ++ [lam + 1, lam + 2]) ++
          (U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k) ++ [lam + 1] ++
          List.replicate (stageS lam f M k) lam ++ [lam + 2])
      ≤ CConst lam * continuant (List.replicate (stageS lam f M k) lam) *
          continuant (((List.range (stageP lam f M k)).flatMap fun i ↦
            ((U.drop (i * stageM lam f M k)).take (stageM lam f M k)) ++ [lam + 1, lam + 2]) ++
            (U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k)) := h1
    _ ≤ CConst lam * continuant (List.replicate (stageS lam f M k) lam) *
          (CConst lam ^ stageP lam f M k * continuant U) := Nat.mul_le_mul_left _ hpre_le
    _ = CConst lam ^ (stageP lam f M k + 1) * continuant (List.replicate (stageS lam f M k) lam) *
          continuant U := by ring

end ConstantsAndHelpers

/-! ### Lemma 7 -/

section FullStageComparison

/-- **Lemma 7**: for all sufficiently large `k` and any
`U ∈ {1, …, B}^{g_k}`, `K(U^+) ^ α ≤ 2 ^ (-2 α) * K(U)`. -/
theorem full_stage_comparison {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} (hf : IsAdmissible f)
    {M : ℕ} (hM : 1 ≤ M) (B : ℕ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < (M : ℝ) / ((M : ℝ) + 1)) :
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k, k₁ ≤ k → ∀ U : List ℕ,
      U.length = stageG lam f M k → (∀ d ∈ U, 1 ≤ d ∧ d ≤ B) →
      ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) ^ α ≤
        (2 : ℝ) ^ (-2 * α) * ((continuant U : ℕ) : ℝ) := by
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hα_lt1 : α < 1 := by
    have hlt : (M : ℝ) / ((M : ℝ) + 1) < 1 := (div_lt_one hM1_pos).mpr (by linarith)
    exact hα1.trans hlt
  have h1α_pos : 0 < 1 - α := by linarith
  have hη : 0 < etaConst lam M α := etaConst_pos lam hM hα0 hα1
  have hlogC : 0 < Real.log (CConst lam : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by have := eight_le_CConst lam; omega : 1 < CConst lam)
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have htau_pos : 0 < metallicMean lam := metallicMean_pos lam
  have hlim_p : Tendsto (fun k ↦ ((stageP lam f M k : ℝ) + 1) / (stageR lam f M k : ℝ))
      atTop (𝓝 0) := by
    have h1 := tendsto_stageP_div_stageR (lam := lam) hf M
    have h2 : Tendsto (fun k ↦ (1 : ℝ) / (stageR lam f M k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_stageR hf M))
    simpa [add_div] using h1.add h2
  have hlim_s : Tendsto (fun k ↦ (stageS lam f M k : ℝ) / (stageR lam f M k : ℝ) - 1)
      atTop (𝓝 0) := by
    simpa using (tendsto_stageS_div_stageR (lam := lam) hf hM).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim_invR : Tendsto (fun k ↦ (1 : ℝ) / (stageR lam f M k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_stageR hf M))
  have hlim_err :
      Tendsto (fun k ↦
          α * (((stageP lam f M k : ℝ) + 1) / (stageR lam f M k : ℝ)) * Real.log (CConst lam : ℝ) +
          α * ((stageS lam f M k : ℝ) / (stageR lam f M k : ℝ) - 1) *
            Real.log (metallicMean lam) +
          (1 - α) * Real.log Real.goldenRatio * ((1 : ℝ) / (stageR lam f M k : ℝ)))
        atTop (𝓝 0) := by
    have t1 : Tendsto (fun k ↦
        α * (((stageP lam f M k : ℝ) + 1) / (stageR lam f M k : ℝ)) * Real.log (CConst lam : ℝ))
        atTop (𝓝 (α * 0 * Real.log (CConst lam : ℝ))) :=
      (hlim_p.const_mul α).mul_const _
    have t2 : Tendsto (fun k ↦
        α * ((stageS lam f M k : ℝ) / (stageR lam f M k : ℝ) - 1) * Real.log (metallicMean lam))
        atTop (𝓝 (α * 0 * Real.log (metallicMean lam))) :=
      (hlim_s.const_mul α).mul_const _
    have t3 : Tendsto (fun k ↦
        (1 - α) * Real.log Real.goldenRatio * ((1 : ℝ) / (stageR lam f M k : ℝ)))
        atTop (𝓝 ((1 - α) * Real.log Real.goldenRatio * 0)) :=
      hlim_invR.const_mul _
    simpa using (t1.add t2).add t3
  have hR_top : Tendsto (fun k ↦ (stageR lam f M k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_stageR (lam := lam) hf M)
  have hev1 : ∀ᶠ k in atTop,
      α * (((stageP lam f M k : ℝ) + 1) / (stageR lam f M k : ℝ)) * Real.log (CConst lam : ℝ) +
        α * ((stageS lam f M k : ℝ) / (stageR lam f M k : ℝ) - 1) *
          Real.log (metallicMean lam) +
        (1 - α) * Real.log Real.goldenRatio * ((1 : ℝ) / (stageR lam f M k : ℝ)) ≤
      2 * etaConst lam M α :=
    hlim_err.eventually (ge_mem_nhds (show (0 : ℝ) < 2 * etaConst lam M α by linarith))
  have hev2 : ∀ᶠ k in atTop,
      α * Real.log 2 / etaConst lam M α ≤ (stageR lam f M k : ℝ) :=
    tendsto_atTop.mp hR_top (α * Real.log 2 / etaConst lam M α)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨max K 1, le_max_right _ _, fun k hk U hUlen hUbnd ↦ ?_⟩
  have hK_k := hK k ((le_max_left _ _).trans hk)
  have herr_k := hK_k.1
  have hr_ge := hK_k.2
  have hUpos_list : ∀ d ∈ U, 1 ≤ d := fun d hd ↦ (hUbnd d hd).1
  have hKU_nat : 1 ≤ continuant U := continuant_word_pos hUpos_list
  have hKU_pos : (0 : ℝ) < ((continuant U : ℕ) : ℝ) := Nat.cast_pos.mpr hKU_nat
  have hKexp_pos : (0 : ℝ) < ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) := by
    apply Nat.cast_pos.mpr
    refine continuant_word_pos fun d hd ↦ ?_
    have := mem_expandBlock_bounds hlam (by omega : lam + 2 ≤ max B (lam + 2))
      (fun d' hd' ↦ ⟨(hUbnd d' hd').1, le_max_of_le_left (hUbnd d' hd').2⟩) d hd
    exact this.1
  have hcont_le := continuant_expandBlock_le hlam hUlen hUpos_list
  have hrep_le := continuant_replicate_le_metallicMean_pow lam (stageS lam f M k)
  have hK_real_le : ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) ≤
      (CConst lam : ℝ) ^ (stageP lam f M k + 1) *
        (metallicMean lam) ^ (stageS lam f M k) * ((continuant U : ℕ) : ℝ) := by
    have hnat_real : ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) ≤
        ((CConst lam ^ (stageP lam f M k + 1) *
          continuant (List.replicate (stageS lam f M k) lam) * continuant U : ℕ) : ℝ) := by
      exact_mod_cast hcont_le
    push_cast at hnat_real
    have hmul_le : (CConst lam : ℝ) ^ (stageP lam f M k + 1) *
          ((continuant (List.replicate (stageS lam f M k) lam) : ℕ) : ℝ) *
            ((continuant U : ℕ) : ℝ) ≤
        (CConst lam : ℝ) ^ (stageP lam f M k + 1) *
          (metallicMean lam) ^ (stageS lam f M k) * ((continuant U : ℕ) : ℝ) := by
      gcongr
    exact hnat_real.trans hmul_le
  have hr_pos : (0 : ℝ) < (stageR lam f M k : ℝ) := Nat.cast_pos.mpr (one_le_stageR hf M k)
  have hC_pos : (0 : ℝ) < (CConst lam : ℝ) := by
    exact_mod_cast (by have := eight_le_CConst lam; omega : 0 < CConst lam)
  have hlog_exp_le :
      Real.log ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) ≤
        ((stageP lam f M k : ℝ) + 1) * Real.log (CConst lam : ℝ) +
          (stageS lam f M k : ℝ) * Real.log (metallicMean lam) +
          Real.log ((continuant U : ℕ) : ℝ) := by
    have h1 := Real.log_le_log hKexp_pos hK_real_le
    rw [Real.log_mul (by positivity) hKU_pos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hg_pos : 1 ≤ stageG lam f M k := one_le_stageG hf hM k
  have hphi_le : Real.goldenRatio ^ (stageG lam f M k - 1) ≤ ((continuant U : ℕ) : ℝ) := by
    have := goldenRatio_pow_le_continuant hUpos_list
    rwa [hUlen] at this
  have hlog_U_ge : ((stageG lam f M k : ℝ) - 1) * Real.log Real.goldenRatio ≤
      Real.log ((continuant U : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hphi_le
    rw [Real.log_pow] at h1
    have hsub_eq : ((stageG lam f M k - 1 : ℕ) : ℝ) = (stageG lam f M k : ℝ) - 1 := by
      rw [Nat.cast_sub hg_pos, Nat.cast_one]
    rwa [hsub_eq] at h1
  have hstageG_real : (stageG lam f M k : ℝ) =
      (M : ℝ) * (HParam lam : ℝ) * (stageR lam f M k : ℝ) := by
    rw [stageG_def]; push_cast; ring
  have hdiff_le :
      α * Real.log ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) -
          Real.log ((continuant U : ℕ) : ℝ) ≤
        (stageR lam f M k : ℝ) *
          (α * (((stageP lam f M k : ℝ) + 1) / (stageR lam f M k : ℝ)) * Real.log (CConst lam : ℝ) +
            α * ((stageS lam f M k : ℝ) / (stageR lam f M k : ℝ) - 1) *
              Real.log (metallicMean lam) +
            (1 - α) * Real.log Real.goldenRatio * ((1 : ℝ) / (stageR lam f M k : ℝ)) -
            4 * etaConst lam M α) := by
    have hmul_log := mul_le_mul_of_nonneg_left hlog_exp_le hα0.le
    have hmul_U := mul_le_mul_of_nonneg_left hlog_U_ge h1α_pos.le
    have hlin :
        α * (((stageP lam f M k : ℝ) + 1) * Real.log (CConst lam : ℝ) +
            (stageS lam f M k : ℝ) * Real.log (metallicMean lam)) -
          (1 - α) * (((stageG lam f M k : ℝ) - 1) * Real.log Real.goldenRatio) =
        (stageR lam f M k : ℝ) *
          (α * (((stageP lam f M k : ℝ) + 1) / (stageR lam f M k : ℝ)) * Real.log (CConst lam : ℝ) +
            α * ((stageS lam f M k : ℝ) / (stageR lam f M k : ℝ) - 1) *
              Real.log (metallicMean lam) +
            (1 - α) * Real.log Real.goldenRatio * ((1 : ℝ) / (stageR lam f M k : ℝ)) -
            4 * etaConst lam M α) := by
      rw [hstageG_real, etaConst_def]
      field_simp [hr_pos.ne']
      ring
    linarith
  have hbound_r :
      α * Real.log ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) -
          Real.log ((continuant U : ℕ) : ℝ) ≤
        -2 * etaConst lam M α * (stageR lam f M k : ℝ) := by
    have hmul_r := mul_le_mul_of_nonneg_left (by linarith :
      α * (((stageP lam f M k : ℝ) + 1) / (stageR lam f M k : ℝ)) * Real.log (CConst lam : ℝ) +
        α * ((stageS lam f M k : ℝ) / (stageR lam f M k : ℝ) - 1) *
          Real.log (metallicMean lam) +
        (1 - α) * Real.log Real.goldenRatio * ((1 : ℝ) / (stageR lam f M k : ℝ)) -
        4 * etaConst lam M α ≤ -2 * etaConst lam M α) hr_pos.le
    linarith
  have hbound_2 :
      α * Real.log ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) ≤
        (-2 * α) * Real.log 2 + Real.log ((continuant U : ℕ) : ℝ) := by
    have hmul_eta : 2 * α * Real.log 2 ≤ 2 * etaConst lam M α * (stageR lam f M k : ℝ) := by
      have h := (div_le_iff₀ hη).mp hr_ge
      nlinarith
    linarith
  calc ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) ^ α
      = Real.exp (Real.log ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) * α) :=
          Real.rpow_def_of_pos hKexp_pos α
    _ ≤ Real.exp ((-2 * α) * Real.log 2 + Real.log ((continuant U : ℕ) : ℝ)) := by
          exact Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (Real.log 2 * (-2 * α)) * Real.exp (Real.log ((continuant U : ℕ) : ℝ)) := by
          rw [Real.exp_add, mul_comm (Real.log 2)]
    _ = (2 : ℝ) ^ (-2 * α) * ((continuant U : ℕ) : ℝ) := by
          rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_log hKU_pos]

end FullStageComparison

/-! ### Retained Prefix Words and Lemma 8 -/

section StagePrefixComparison

/-- Length of the retained subword `W⁻` of `U` corresponding to the length-`t` prefix `W`
of `expandBlock lam f M k U`. -/
noncomputable def retainedLen (lam : ℕ) (f : ℕ → ℕ) (M k t : ℕ) : ℕ :=
  let m := stageM lam f M k
  let p := stageP lam f M k
  let q := stageQ lam f M k
  if t < p * (m + 2) then (t / (m + 2)) * m + min (t % (m + 2)) m
  else min (p * m + (t - p * (m + 2))) (p * m + q)

/-- Definitional equation for `retainedLen`. -/
theorem retainedLen_def (lam : ℕ) (f : ℕ → ℕ) (M k t : ℕ) :
    retainedLen lam f M k t =
      if t < stageP lam f M k * (stageM lam f M k + 2) then
        (t / (stageM lam f M k + 2)) * stageM lam f M k +
          min (t % (stageM lam f M k + 2)) (stageM lam f M k)
      else
        min (stageP lam f M k * stageM lam f M k +
            (t - stageP lam f M k * (stageM lam f M k + 2)))
          (stageP lam f M k * stageM lam f M k + stageQ lam f M k) := by rfl

/-- `retainedLen lam f M k t ≤ stageG lam f M k`. -/
theorem retainedLen_le_stageG (lam : ℕ) (f : ℕ → ℕ) (M k t : ℕ) :
    retainedLen lam f M k t ≤ stageG lam f M k := by
  have hsum := stageP_mul_stageM_add_stageQ lam f M k
  rw [retainedLen_def]
  split_ifs with hlt
  · have hdiv : t / (stageM lam f M k + 2) < stageP lam f M k :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    have hmul : (t / (stageM lam f M k + 2) + 1) * stageM lam f M k ≤
        stageP lam f M k * stageM lam f M k := Nat.mul_le_mul_right _ hdiv
    have hmul_eq : (t / (stageM lam f M k + 2) + 1) * stageM lam f M k =
        (t / (stageM lam f M k + 2)) * stageM lam f M k + stageM lam f M k := by ring
    have hmin : min (t % (stageM lam f M k + 2)) (stageM lam f M k) ≤ stageM lam f M k :=
      min_le_right _ _
    omega
  · exact (min_le_right _ _).trans (by omega)

/-- Retained prefix word $W^-$ of `U` corresponding to `(expandBlock lam f M k U).take t`. -/
noncomputable def retainedWord (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) (U : List ℕ) (t : ℕ) : List ℕ :=
  U.take (retainedLen lam f M k t)

/-- Definitional equation for `retainedWord`. -/
theorem retainedWord_def (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) (U : List ℕ) (t : ℕ) :
    retainedWord lam f M k U t = U.take (retainedLen lam f M k t) := by rfl

/-- Length of `retainedWord lam f M k U t` equals `retainedLen lam f M k t` when
`U.length = stageG lam f M k`. -/
theorem retainedWord_length {lam : ℕ} {f : ℕ → ℕ} {M k : ℕ} {U : List ℕ}
    (hU : U.length = stageG lam f M k) (t : ℕ) :
    (retainedWord lam f M k U t).length = retainedLen lam f M k t := by
  rw [retainedWord_def, List.length_take, hU]
  exact Nat.min_eq_left (retainedLen_le_stageG lam f M k t)

/-- `retainedWord` equals `U` once `t ≥ stageP * (stageM + 2) + stageQ`. -/
theorem retainedWord_eq_of_ge {lam : ℕ} {f : ℕ → ℕ} {M k t : ℕ} {U : List ℕ}
    (hU : U.length = stageG lam f M k)
    (ht : stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k ≤ t) :
    retainedWord lam f M k U t = U := by
  rw [retainedWord_def, retainedLen_def, ite_eq_right (by omega),
    min_eq_right (by omega), stageP_mul_stageM_add_stageQ, ← hU]
  exact List.take_length

private lemma flatMap_pieces_length (lam : ℕ) (U : List ℕ) (m p : ℕ) (hpm : p * m ≤ U.length) :
    ((List.range p).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]).length =
      p * (m + 2) := by
  induction p with
  | zero => simp
  | succ r ih =>
    have hrm : r * m ≤ U.length := (Nat.mul_le_mul_right m (Nat.le_succ r)).trans hpm
    have htake : ((U.drop (r * m)).take m).length = m := by
      rw [List.length_take, List.length_drop]
      have hsub : m ≤ U.length - r * m := by
        have : (r + 1) * m = r * m + m := by ring
        omega
      exact Nat.min_eq_left hsub
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih hrm, List.length_append, List.length_cons, List.length_cons, List.length_nil, htake]
    ring

private lemma flatMap_pieces_split_take (lam m p : ℕ) (U : List ℕ) (hpm : p * m ≤ U.length)
    {j : ℕ} (hj : j < p) {rem : ℕ} (hrem : rem < m + 2) :
    ((List.range p).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]).take
        (j * (m + 2) + rem) =
      ((List.range j).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
        ((((U.drop (j * m)).take m) ++ [lam + 1, lam + 2]).take rem) := by
  have hrange :
      List.range p = List.range j ++ j :: (List.range (p - (j + 1))).map (j + 1 + ·) := by
    calc List.range p = List.range ((j + 1) + (p - (j + 1))) := by rw [Nat.add_sub_of_le (by omega)]
      _ = List.range (j + 1) ++ (List.range (p - (j + 1))).map (j + 1 + ·) := List.range_add
      _ = List.range j ++ [j] ++ (List.range (p - (j + 1))).map (j + 1 + ·) := by
          rw [List.range_succ]
      _ = List.range j ++ j :: (List.range (p - (j + 1))).map (j + 1 + ·) := by
          simp [List.append_assoc]
  have hlen1 :
      ((List.range j).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]).length =
        j * (m + 2) :=
    flatMap_pieces_length lam U m j ((Nat.mul_le_mul_right m hj.le).trans hpm)
  have hlen2 : (((U.drop (j * m)).take m) ++ [lam + 1, lam + 2]).length = m + 2 := by
    have htake : ((U.drop (j * m)).take m).length = m := by
      rw [List.length_take, List.length_drop]
      have hjm : (j + 1) * m ≤ U.length := (Nat.mul_le_mul_right m hj).trans hpm
      have hmul : (j + 1) * m = j * m + m := by ring
      exact Nat.min_eq_left (by omega)
    simp [htake]
  rw [hrange, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  rw [List.take_append_of_le_length (by rw [List.length_append, hlen1, hlen2]; omega)]
  rw [List.take_append, hlen1, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

private lemma flatMap_pieces_take_prefix (lam m : ℕ) (U : List ℕ) (j N : ℕ) (hN : j * m ≤ N) :
    ((List.range j).flatMap fun i ↦
        (((U.take N).drop (i * m)).take m) ++ [lam + 1, lam + 2]) =
      ((List.range j).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hij : i < j := List.mem_range.mp hi
  have him : (i + 1) * m ≤ j * m := Nat.mul_le_mul_right m hij
  have hmul : (i + 1) * m = i * m + m := by ring
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private lemma expandBlock_take_continuant_le {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ}
    {M k t : ℕ} (ht : t ≤ stageL lam f M k) {U : List ℕ} (hUlen : U.length = stageG lam f M k)
    (hU : ∀ d ∈ U, 1 ≤ d) :
    let m := stageM lam f M k
    let p := stageP lam f M k
    let q := stageQ lam f M k
    let s := stageS lam f M k
    let W := (expandBlock lam f M k U).take t
    let W' := retainedWord lam f M k U t
    (t < p * (m + 2) + q →
      ∃ j ≤ p, j * m ≤ W'.length ∧ continuant W ≤ CConst lam ^ (j + 1) * continuant W') ∧
    (p * (m + 2) + q ≤ t →
      W' = U ∧ continuant W ≤ CConst lam ^ (p + 1) *
        continuant (List.replicate s lam) * continuant U) := by
  intro m p q s W W'
  have hsum : p * m + q = stageG lam f M k := stageP_mul_stageM_add_stageQ lam f M k
  have hpm : p * m ≤ U.length := by rw [hUlen]; omega
  have hplen :
      ((List.range p).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]).length =
        p * (m + 2) := flatMap_pieces_length lam U m p hpm
  have hqlen : ((U.drop (p * m)).take q).length = q := by
    rw [List.length_take, List.length_drop, hUlen]; exact Nat.min_eq_left (by omega)
  constructor
  · intro ht_lt
    by_cases ht1 : t < p * (m + 2)
    · have hm_pos : 0 < m + 2 := by omega
      let j := t / (m + 2)
      let rem := t % (m + 2)
      have hj_lt : j < p := (Nat.div_lt_iff_lt_mul hm_pos).mpr ht1
      have hrem_lt : rem < m + 2 := Nat.mod_lt t hm_pos
      have ht_eq : t = j * (m + 2) + rem := by
        have hdm := Nat.div_add_mod t (m + 2)
        dsimp only [j, rem]
        linarith
      have hW_eq : W = ((List.range j).flatMap fun i ↦
            ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
          (((U.drop (j * m)).take m) ++ [lam + 1, lam + 2]).take rem := by
        dsimp only [W]
        rw [expandBlock_def, List.append_assoc, List.append_assoc, List.append_assoc]
        rw [List.take_append_of_le_length (by rw [hplen]; exact ht1.le), ht_eq]
        exact flatMap_pieces_split_take lam m p U hpm hj_lt hrem_lt
      have hret_eq : retainedLen lam f M k t = j * m + min rem m := by
        rw [retainedLen_def, ite_eq_left ht1]
      have hW'_len : W'.length = j * m + min rem m := by
        rw [retainedWord_length hUlen, hret_eq]
      have hW'_pos : ∀ d ∈ W', 1 ≤ d := fun d hd ↦ hU d (List.mem_of_mem_take hd)
      have hpieces_eq :
          ((List.range j).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) =
            ((List.range j).flatMap fun i ↦ ((W'.drop (i * m)).take m) ++ [lam + 1, lam + 2]) := by
        dsimp only [W']
        rw [retainedWord_def, hret_eq]
        exact (flatMap_pieces_take_prefix lam m U j (j * m + min rem m) (Nat.le_add_right _ _)).symm
      have hdrop_eq : W'.drop (j * m) = (U.drop (j * m)).take (min rem m) := by
        dsimp only [W']
        rw [retainedWord_def, hret_eq, List.drop_take]
        simp
      have hbase : continuant (((List.range j).flatMap fun i ↦
            ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
          (U.drop (j * m)).take (min rem m)) ≤ CConst lam ^ j * continuant W' := by
        rw [hpieces_eq, ← hdrop_eq]
        exact continuant_flatMap_pieces_append_drop_le lam m hW'_pos j
      refine ⟨j, hj_lt.le, by omega, ?_⟩
      by_cases hrem_m : rem ≤ m
      · have htake_rem : (((U.drop (j * m)).take m) ++ [lam + 1, lam + 2]).take rem =
            (U.drop (j * m)).take rem := by
          have htake_len : ((U.drop (j * m)).take m).length = m := by
            rw [List.length_take, List.length_drop, hUlen]
            have hmul : (j + 1) * m ≤ p * m := Nat.mul_le_mul_right m hj_lt
            have hmul_eq : (j + 1) * m = j * m + m := by ring
            exact Nat.min_eq_left (by omega)
          rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left hrem_m]
        rw [hW_eq, htake_rem]
        rw [min_eq_left hrem_m] at hbase
        calc continuant (((List.range j).flatMap fun i ↦
                ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
              (U.drop (j * m)).take rem)
            ≤ CConst lam ^ j * continuant W' := hbase
          _ ≤ CConst lam ^ (j + 1) * continuant W' := by
              rw [pow_succ']
              exact Nat.mul_le_mul_right _
                (Nat.le_mul_of_pos_left _ (by have := eight_le_CConst lam; omega))
      · have hrem_eq : rem = m + 1 := by omega
        have htake_len : ((U.drop (j * m)).take m).length = m := by
          rw [List.length_take, List.length_drop, hUlen]
          have hmul : (j + 1) * m ≤ p * m := Nat.mul_le_mul_right m hj_lt
          have hmul_eq : (j + 1) * m = j * m + m := by ring
          exact Nat.min_eq_left (by omega)
        have htake_rem : (((U.drop (j * m)).take m) ++ [lam + 1, lam + 2]).take rem =
            (U.drop (j * m)).take m ++ [lam + 1] := by
          rw [hrem_eq, List.take_append, htake_len,
            List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
          rfl
        have hhead_pos : ∀ d ∈ ((List.range j).flatMap fun i ↦
            ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++ (U.drop (j * m)).take m, 1 ≤ d := by
          intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact mem_flatMap_pieces_one_le lam m j hU d h1
          · exact hU d (List.mem_of_mem_drop (List.mem_of_mem_take h2))
        have hs1 : ∀ d ∈ ([lam + 1] : List ℕ), 1 ≤ d := by
          intro d hd; simp at hd; omega
        rw [hW_eq, htake_rem, ← List.append_assoc]
        rw [min_eq_right (by omega)] at hbase
        have hstep := (continuant_append_bounds hhead_pos hs1).2
        rw [continuant_singleton] at hstep
        have hcoeff : 2 * (lam + 1) ≤ 8 * (lam + 1) * (lam + 2) := by
          have h12 : 1 ≤ lam + 2 := by omega
          nlinarith
        calc continuant (((List.range j).flatMap fun i ↦
                ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
              (U.drop (j * m)).take m ++ [lam + 1])
            ≤ 2 * (continuant (((List.range j).flatMap fun i ↦
                  ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
                (U.drop (j * m)).take m) * (lam + 1)) := hstep
          _ = 2 * (lam + 1) * continuant (((List.range j).flatMap fun i ↦
                  ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
                (U.drop (j * m)).take m) := by ring
          _ ≤ 8 * (lam + 1) * (lam + 2) * continuant (((List.range j).flatMap fun i ↦
                  ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
                (U.drop (j * m)).take m) := Nat.mul_le_mul_right _ hcoeff
          _ = CConst lam * continuant (((List.range j).flatMap fun i ↦
                  ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
                (U.drop (j * m)).take m) := by rw [CConst_def]
          _ ≤ CConst lam * (CConst lam ^ j * continuant W') := Nat.mul_le_mul_left _ hbase
          _ = CConst lam ^ (j + 1) * continuant W' := by ring
    · have ht1' : ¬ t < stageP lam f M k * (stageM lam f M k + 2) := ht1
      have ht_lt' : t < stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k := ht_lt
      have hret_eq : retainedLen lam f M k t = p * m + (t - p * (m + 2)) := by
        rw [retainedLen_def, ite_eq_right ht1', min_eq_left (by omega)]
      have hW'_len : W'.length = p * m + (t - p * (m + 2)) := by
        rw [retainedWord_length hUlen, hret_eq]
      have hW'_pos : ∀ d ∈ W', 1 ≤ d := fun d hd ↦ hU d (List.mem_of_mem_take hd)
      have hW_eq : W = ((List.range p).flatMap fun i ↦
            ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
          (U.drop (p * m)).take (t - p * (m + 2)) := by
        dsimp only [W]
        have hp_le_t : ((List.range p).flatMap fun i ↦
            ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]).length ≤ t := by
          rw [hplen]; exact Nat.le_of_not_lt ht1
        have htake_p : (((List.range p).flatMap fun i ↦
              ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2])).take t =
            ((List.range p).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) :=
          List.take_of_length_le hp_le_t
        have hrem_le_q : t - p * (m + 2) ≤ q :=
          Nat.le_of_lt (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt ht1) ht_lt)
        rw [expandBlock_def, List.append_assoc, List.append_assoc, List.append_assoc]
        rw [List.take_append, htake_p, hplen]
        rw [List.take_append_of_le_length (by rw [hqlen]; exact hrem_le_q), List.take_take,
          Nat.min_eq_left hrem_le_q]
      have hpieces_eq :
          ((List.range p).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) =
            ((List.range p).flatMap fun i ↦ ((W'.drop (i * m)).take m) ++ [lam + 1, lam + 2]) := by
        dsimp only [W']
        rw [retainedWord_def, hret_eq]
        exact (flatMap_pieces_take_prefix lam m U p (p * m + (t - p * (m + 2)))
          (Nat.le_add_right _ _)).symm
      have hdrop_eq : W'.drop (p * m) = (U.drop (p * m)).take (t - p * (m + 2)) := by
        dsimp only [W']
        rw [retainedWord_def, hret_eq, List.drop_take]
        simp
      have hbase : continuant W ≤ CConst lam ^ p * continuant W' := by
        rw [hW_eq, hpieces_eq, ← hdrop_eq]
        exact continuant_flatMap_pieces_append_drop_le lam m hW'_pos p
      refine ⟨p, le_rfl, by rw [hW'_len]; exact Nat.le_add_right _ _, hbase.trans ?_⟩
      rw [pow_succ']
      exact Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_left _ (by have := eight_le_CConst lam; omega))
  · intro ht_ge
    have hW'_eq : W' = U := retainedWord_eq_of_ge hUlen ht_ge
    refine ⟨hW'_eq, ?_⟩
    have hpre_le := continuant_flatMap_pieces_append_drop_le lam m hU p
    have hrem_eq : (U.drop (p * m)).take q = U.drop (p * m) := by
      apply List.take_of_length_le
      rw [List.length_drop, hUlen]; omega
    rw [← hrem_eq] at hpre_le
    have hpre_pos : ∀ d ∈ ((List.range p).flatMap fun i ↦
        ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++ (U.drop (p * m)).take q, 1 ≤ d := by
      intro d hd
      rcases List.mem_append.mp hd with h1 | h2
      · exact mem_flatMap_pieces_one_le lam m p hU d h1
      · exact hU d (List.mem_of_mem_drop (List.mem_of_mem_take h2))
    have hL_eq : stageL lam f M k = p * (m + 2) + q + 1 + s + 1 := by
      have hmul : p * (m + 2) = p * m + 2 * p := by ring
      rw [stageL_def, stageD_def]
      omega
    have hpre_take_len :
        (((List.range p).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
            (U.drop (p * m)).take q).length = p * (m + 2) + q := by
      rw [List.length_append, hplen, hqlen]
    by_cases ht_end : t = stageL lam f M k
    · have hlen_exp : (expandBlock lam f M k U).length = t := by
        rw [expandBlock_length hUlen, ht_end]
      have hW_full : W = expandBlock lam f M k U := by
        dsimp only [W]
        rw [← hlen_exp]
        exact List.take_length
      rw [hW_full]
      exact continuant_expandBlock_le hlam hUlen hU
    · have ht_lt_end : t < p * (m + 2) + q + 1 + s + 1 := by omega
      by_cases ht_eq0 : t = p * (m + 2) + q
      · have hW_eq : W = ((List.range p).flatMap fun i ↦
              ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
            (U.drop (p * m)).take q := by
          dsimp only [W]
          rw [expandBlock_def]
          have hA_len :
              ((((List.range p).flatMap fun i ↦
                  ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2])) ++
                (U.drop (p * m)).take q).length = t := by
            rw [hpre_take_len, ht_eq0]
          rw [show ((List.range (stageP lam f M k)).flatMap fun i ↦
                  ((U.drop (i * stageM lam f M k)).take (stageM lam f M k)) ++
                    [lam + 1, lam + 2]) ++
                (U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k) ++
                [lam + 1] ++ List.replicate (stageS lam f M k) lam ++ [lam + 2] =
              (((List.range p).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
                (U.drop (p * m)).take q) ++
              ([lam + 1] ++ List.replicate s lam ++ [lam + 2]) by
                simp [m, p, q, s, List.append_assoc]]
          rw [← hA_len, List.take_append_length]
        rw [hW_eq]
        have hC1 : 1 ≤ CConst lam := by have := eight_le_CConst lam; omega
        have hrep1 : 1 ≤ continuant (List.replicate s lam) :=
          continuant_word_pos fun d hd ↦ by
            rcases List.mem_replicate.mp hd with ⟨_, rfl⟩; omega
        calc continuant (((List.range p).flatMap fun i ↦
                ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++ (U.drop (p * m)).take q)
            ≤ CConst lam ^ p * continuant U := hpre_le
          _ ≤ CConst lam ^ (p + 1) * continuant (List.replicate s lam) * continuant U := by
              rw [pow_succ']
              have hmul_le : CConst lam ^ p ≤
                  CConst lam * CConst lam ^ p * continuant (List.replicate s lam) := by
                have h1 : CConst lam ^ p ≤ CConst lam * CConst lam ^ p :=
                  Nat.le_mul_of_pos_left _ (by omega)
                exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))
              exact Nat.mul_le_mul_right _ hmul_le
      · let u := t - (p * (m + 2) + q + 1)
        have hu_le : u ≤ s := by omega
        have hW_eq : W = (((List.range p).flatMap fun i ↦
              ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
            (U.drop (p * m)).take q) ++ [lam + 1] ++ List.replicate u lam := by
          dsimp only [W]
          rw [expandBlock_def]
          rw [show ((List.range (stageP lam f M k)).flatMap fun i ↦
                  ((U.drop (i * stageM lam f M k)).take (stageM lam f M k)) ++
                    [lam + 1, lam + 2]) ++
                (U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k) ++
                [lam + 1] ++ List.replicate (stageS lam f M k) lam ++ [lam + 2] =
              (((List.range p).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
                (U.drop (p * m)).take q) ++
              (([lam + 1] ++ List.replicate s lam) ++ [lam + 2]) by
                simp [m, p, q, s, List.append_assoc]]
          have hpre_take_t :
              (((List.range p).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
                  (U.drop (p * m)).take q).take t =
                (((List.range p).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
                  (U.drop (p * m)).take q) :=
            List.take_of_length_le (by rw [hpre_take_len]; dsimp only [m, p, q] at ht_ge; omega)
          rw [List.take_append, hpre_take_t, hpre_take_len]
          have hmid_len : ([lam + 1] ++ List.replicate s lam).length = 1 + s := by
            simp [Nat.add_comm]
          have hsub_u : t - (p * (m + 2) + q) = 1 + u := by
            dsimp only [u, m, p, q] at *; omega
          rw [List.take_append_of_le_length (by rw [hmid_len, hsub_u]; omega)]
          have h1_take : ([lam + 1] : List ℕ).take (1 + u) = [lam + 1] :=
            List.take_of_length_le (by simp)
          rw [hsub_u, List.take_append, h1_take, show ([lam + 1] : List ℕ).length = 1 from rfl,
            Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hu_le]
          simp only [List.append_assoc]
        have htail := continuant_append_tail_le lam hpre_pos u hlam (Or.inl rfl)
        rw [List.append_nil] at htail
        have hrep_mono : continuant (List.replicate u lam) ≤ continuant (List.replicate s lam) := by
          have hsplit_rep : List.replicate s lam =
              List.replicate u lam ++ List.replicate (s - u) lam := by
            rw [← List.replicate_add, Nat.add_sub_of_le hu_le]
          have h1 := (continuant_append_bounds
            (u := List.replicate u lam) (v := List.replicate (s - u) lam)
            (fun d hd ↦ by rcases List.mem_replicate.mp hd with ⟨_, rfl⟩; omega)
            (fun d hd ↦ by rcases List.mem_replicate.mp hd with ⟨_, rfl⟩; omega)).1
          rw [← hsplit_rep] at h1
          have hpos_su : 1 ≤ continuant (List.replicate (s - u) lam) :=
            continuant_word_pos fun d hd ↦ by
              rcases List.mem_replicate.mp hd with ⟨_, rfl⟩; omega
          exact (Nat.le_mul_of_pos_right _ hpos_su).trans h1
        rw [hW_eq]
        calc continuant (((List.range p).flatMap fun i ↦
                  ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
                (U.drop (p * m)).take q ++ [lam + 1] ++ List.replicate u lam)
            ≤ CConst lam * continuant (List.replicate u lam) *
                continuant (((List.range p).flatMap fun i ↦
                    ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++
                  (U.drop (p * m)).take q) := htail
          _ ≤ CConst lam * continuant (List.replicate s lam) * (CConst lam ^ p * continuant U) := by
              gcongr
          _ = CConst lam ^ (p + 1) * continuant (List.replicate s lam) * continuant U := by ring

/-- **Lemma 8**: for all sufficiently large `k`, any
`U ∈ {1, …, B}^{g_k}`, and any prefix `W = (expandBlock lam f M k U).take t` (`t ≤ stageL`),
`K(W) ^ α ≤ C₂ * K(W⁻)`. -/
theorem stage_prefix_comparison {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} (hf : IsAdmissible f)
    {M : ℕ} (hM : 1 ≤ M) (B : ℕ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < (M : ℝ) / ((M : ℝ) + 1)) :
    ∃ C₂ > 0, ∃ k₂ : ℕ, 1 ≤ k₂ ∧ ∀ k, k₂ ≤ k → ∀ U : List ℕ,
      U.length = stageG lam f M k → (∀ d ∈ U, 1 ≤ d ∧ d ≤ B) →
      ∀ t, t ≤ stageL lam f M k →
      ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) ^ α ≤
        C₂ * ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) := by
  obtain ⟨k₁, hk₁, hfull⟩ := full_stage_comparison (lam := lam) hlam hf hM B hα0 hα1
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hα_lt1 : α < 1 := hα1.trans ((div_lt_one hM1_pos).mpr (by linarith))
  have h1α_pos : 0 < 1 - α := by linarith
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hC_pos : (0 : ℝ) < (CConst lam : ℝ) := by
    exact_mod_cast (by have := eight_le_CConst lam; omega : 0 < CConst lam)
  have hlogC : 0 < Real.log (CConst lam : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by have := eight_le_CConst lam; omega : 1 < CConst lam)
  let C₂ : ℝ := max 1 ((CConst lam : ℝ) ^ α * Real.goldenRatio ^ (1 - α))
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨Km, hKm⟩ := eventually_atTop.mp (tendsto_atTop.mp
    (tendsto_natCast_atTop_atTop.comp (tendsto_stageM (lam := lam) hf M))
    (α * Real.log (CConst lam : ℝ) / ((1 - α) * Real.log Real.goldenRatio)))
  refine ⟨C₂, hC₂_pos, max k₁ Km, le_max_of_le_left hk₁, fun k hk U hUlen hUbnd t ht ↦ ?_⟩
  have hUpos : ∀ d ∈ U, 1 ≤ d := fun d hd ↦ (hUbnd d hd).1
  obtain ⟨hcase1, hcase2⟩ := expandBlock_take_continuant_le hlam ht hUlen hUpos
  by_cases hsplit : t < stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k
  · obtain ⟨j, _, hjlen, hK_nat⟩ := hcase1 hsplit
    have hW'_pos_list : ∀ d ∈ retainedWord lam f M k U t, 1 ≤ d := fun d hd ↦
      hUpos d (List.mem_of_mem_take hd)
    have hKW'_pos : (0 : ℝ) < ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (continuant_word_pos hW'_pos_list)
    have hKW'_ge1 : (1 : ℝ) ≤ ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) := by
      exact_mod_cast continuant_word_pos hW'_pos_list
    have hKW_pos : (0 : ℝ) < ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) := by
      apply Nat.cast_pos.mpr
      apply continuant_word_pos
      intro d hd
      have hmem := mem_expandBlock_bounds hlam (by omega : lam + 2 ≤ max B (lam + 2))
        (fun d' hd' ↦ ⟨(hUbnd d' hd').1, le_max_of_le_left (hUbnd d' hd').2⟩) d
        (List.mem_of_mem_take hd)
      exact hmem.1
    have hK_real : ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) ≤
        (CConst lam : ℝ) ^ (j + 1) * ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) := by
      have h1 : ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) ≤
          ((CConst lam ^ (j + 1) * continuant (retainedWord lam f M k U t) : ℕ) : ℝ) := by
        exact_mod_cast hK_nat
      push_cast at h1
      exact h1
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hpow_le : ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) ^ α ≤
          (CConst lam : ℝ) ^ α * ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) ^ α := by
        rw [← Real.mul_rpow hC_pos.le hKW'_pos.le]
        exact Real.rpow_le_rpow hKW_pos.le (by simpa using hK_real) hα0.le
      have hKW'_rpow_le : ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) ^ α ≤
          ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) := by
        calc ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) ^ α
            ≤ ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hKW'_ge1 hα_lt1.le
          _ = ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) := Real.rpow_one _
      have hphi_ge1 : (1 : ℝ) ≤ Real.goldenRatio ^ (1 - α) :=
        Real.one_le_rpow Real.one_lt_goldenRatio.le h1α_pos.le
      have hC_le_C2 : (CConst lam : ℝ) ^ α ≤ C₂ := by
        calc (CConst lam : ℝ) ^ α = (CConst lam : ℝ) ^ α * 1 := by ring
          _ ≤ (CConst lam : ℝ) ^ α * Real.goldenRatio ^ (1 - α) :=
              mul_le_mul_of_nonneg_left hphi_ge1 (by positivity)
          _ ≤ C₂ := le_max_right _ _
      calc ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) ^ α
          ≤ (CConst lam : ℝ) ^ α * ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) ^ α :=
            hpow_le
        _ ≤ C₂ * ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) :=
            mul_le_mul hC_le_C2 hKW'_rpow_le (by positivity) hC₂_pos.le
    · have hm_pos : 1 ≤ stageM lam f M k := one_le_stageM hf M k
      have hlen_pos : 1 ≤ (retainedWord lam f M k U t).length :=
        (Nat.mul_pos hj_pos hm_pos).trans_le hjlen
      have hphi_le : Real.goldenRatio ^ ((retainedWord lam f M k U t).length - 1) ≤
          ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) :=
        goldenRatio_pow_le_continuant hW'_pos_list
      have hjm_le : Real.goldenRatio ^ (j * stageM lam f M k - 1) ≤
          ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) := by
        have hle_exp : j * stageM lam f M k - 1 ≤ (retainedWord lam f M k U t).length - 1 := by
          omega
        exact (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hle_exp).trans hphi_le
      have hlog_W' : ((j : ℝ) * (stageM lam f M k : ℝ) - 1) * Real.log Real.goldenRatio ≤
          Real.log ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hjm_le
        rw [Real.log_pow] at h1
        have hsub_eq : ((j * stageM lam f M k - 1 : ℕ) : ℝ) =
            (j : ℝ) * (stageM lam f M k : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.mul_pos hj_pos hm_pos), Nat.cast_mul, Nat.cast_one]
        rwa [hsub_eq] at h1
      have hlog_W : Real.log ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) ≤
          ((j : ℝ) + 1) * Real.log (CConst lam : ℝ) +
            Real.log ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) := by
        have h1 := Real.log_le_log hKW_pos hK_real
        rw [Real.log_mul (by positivity) hKW'_pos.ne', Real.log_pow,
          Nat.cast_add, Nat.cast_one] at h1
        exact h1
      have hm_ge := hKm k ((le_max_right _ _).trans hk)
      dsimp only [Function.comp_apply] at hm_ge
      have hm_coeff : α * Real.log (CConst lam : ℝ) ≤
          (1 - α) * (stageM lam f M k : ℝ) * Real.log Real.goldenRatio := by
        have h := (div_le_iff₀ (mul_pos h1α_pos hlogφ)).mp hm_ge
        linarith
      have hj_coeff : (j : ℝ) * (α * Real.log (CConst lam : ℝ)) ≤
          (1 - α) * ((j : ℝ) * (stageM lam f M k : ℝ)) * Real.log Real.goldenRatio := by
        have h := mul_le_mul_of_nonneg_left hm_coeff (Nat.cast_nonneg j)
        linarith
      have hdiff_le :
          α * Real.log ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) -
              Real.log ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) ≤
            α * Real.log (CConst lam : ℝ) + (1 - α) * Real.log Real.goldenRatio := by
        have hmul_W := mul_le_mul_of_nonneg_left hlog_W hα0.le
        have hmul_W' := mul_le_mul_of_nonneg_left hlog_W' h1α_pos.le
        linarith
      calc ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) ^ α
          = Real.exp (α * Real.log ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ)) := by
              rw [Real.rpow_def_of_pos hKW_pos, mul_comm]
        _ ≤ Real.exp (α * Real.log (CConst lam : ℝ) + (1 - α) * Real.log Real.goldenRatio +
              Real.log ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Real.log (CConst lam : ℝ) * α) *
              Real.exp (Real.log Real.goldenRatio * (1 - α)) *
              Real.exp (Real.log ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ)) := by
              rw [Real.exp_add, Real.exp_add, mul_comm α, mul_comm (1 - α)]
        _ = (CConst lam : ℝ) ^ α * Real.goldenRatio ^ (1 - α) *
              ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) := by
              rw [← Real.rpow_def_of_pos hC_pos,
                ← Real.rpow_def_of_pos (zero_lt_one.trans Real.one_lt_goldenRatio),
                Real.exp_log hKW'_pos]
        _ ≤ C₂ * ((continuant (retainedWord lam f M k U t) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hKW'_pos.le
  · have ht_ge : stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k ≤ t := by omega
    obtain ⟨hW'_eq, hK_nat⟩ := hcase2 ht_ge
    rw [hW'_eq]
    have hKW'_pos : (0 : ℝ) < ((continuant U : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (continuant_word_pos hUpos)
    have hK_le : ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) ≤
        ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) := by
      have hK_mono : continuant ((expandBlock lam f M k U).take t) ≤
          continuant (expandBlock lam f M k U) := by
        have hdrop := (continuant_append_bounds
          (u := (expandBlock lam f M k U).take t)
          (v := (expandBlock lam f M k U).drop t)
          (fun d hd ↦ (mem_expandBlock_bounds hlam (by omega : lam + 2 ≤ max B (lam + 2))
            (fun d' hd' ↦ ⟨(hUbnd d' hd').1, le_max_of_le_left (hUbnd d' hd').2⟩) d
            (List.mem_of_mem_take hd)).1)
          (fun d hd ↦ (mem_expandBlock_bounds hlam (by omega : lam + 2 ≤ max B (lam + 2))
            (fun d' hd' ↦ ⟨(hUbnd d' hd').1, le_max_of_le_left (hUbnd d' hd').2⟩) d
            (List.mem_of_mem_drop hd)).1)).1
        rw [List.take_append_drop] at hdrop
        have hdrop_pos : 1 ≤ continuant ((expandBlock lam f M k U).drop t) :=
          continuant_word_pos fun d hd ↦
            (mem_expandBlock_bounds hlam (by omega : lam + 2 ≤ max B (lam + 2))
              (fun d' hd' ↦ ⟨(hUbnd d' hd').1, le_max_of_le_left (hUbnd d' hd').2⟩) d
              (List.mem_of_mem_drop hd)).1
        exact (Nat.le_mul_of_pos_right _ hdrop_pos).trans hdrop
      exact_mod_cast hK_mono
    have hKW_take_nonneg : 0 ≤ ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hfull_k := hfull k ((le_max_left _ _).trans hk) U hUlen hUbnd
    have h2_le : (2 : ℝ) ^ (-2 * α) ≤ C₂ := by
      have h2_le1 : (2 : ℝ) ^ (-2 * α) ≤ 1 := by
        rw [← Real.rpow_zero (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact h2_le1.trans (le_max_left _ _)
    calc ((continuant ((expandBlock lam f M k U).take t) : ℕ) : ℝ) ^ α
        ≤ ((continuant (expandBlock lam f M k U) : ℕ) : ℝ) ^ α :=
          Real.rpow_le_rpow hKW_take_nonneg hK_le hα0.le
      _ ≤ (2 : ℝ) ^ (-2 * α) * ((continuant U : ℕ) : ℝ) := hfull_k
      _ ≤ C₂ * ((continuant U : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h2_le hKW'_pos.le

end StagePrefixComparison

end Papers.arxiv_2606_00505
