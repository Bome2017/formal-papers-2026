module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinyang He, Yonatan Mintz, "Prescriptive
   Optimization for Adaptive Auto-insurance Pricing with Telematics Data", arXiv:2605.06954,
   https://arxiv.org/abs/2605.06954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06954.ModelAndDP
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Compact

/-!
# Single-Driver Bellman Dynamic Programming, 2D Bilinear Grid Interpolation, and Proposition 1

This module formalizes the exact single-driver Bellman backward recursion, the 2D uniform-grid
tensor-product $\mathbb{Q}_1$ bilinear interpolation operator, and Proposition 1 (the linear-in-
horizon discretization error bound) from Sections III-A and III-B of Qinyang He and Yonatan Mintz,
*"Prescriptive Optimization for Adaptive Auto-insurance Pricing with Telematics Data"*
(`arXiv:2605.06954`), proved under standard Lean axioms.

## Main declarations

- **Exact Bellman DP**: `exactValueFun`, `exactValueFun_last`, `exactValueFun_castSucc`,
  `continuous_exactValueFun`, `exactValueFun_zero_eq_singleDriverDual`, `valueLipschitzConst`,
  `abs_exactValueFun_sub_le_stage`, `abs_exactValueFun_sub_le`, `lipschitzOnWith_exactValueFun`.
- **2D Uniform Grid & Bilinear Interpolation**: `UniformGrid2D`, `bilinearInterp`,
  `continuous_bilinearInterp`, `bilinearInterp_eq_on_cell`, `bilinearInterp_node`,
  `abs_bilinearInterp_sub_le`, `abs_bilinearInterp_sub_le_sSup`,
  `abs_sub_bilinearInterp_le_of_lipschitz`.
- **Approximate DP & Proposition 1**: `approxValueFun`, `approxValueFun_last`,
  `approxValueFun_castSucc`, `continuous_approxValueFun`,
  `abs_exactValueFun_sub_approxValueFun_le`, `sSup_abs_exactValueFun_sub_approxValueFun_le`,
  `exists_pos_discretization_error_bound`, `prop1CexDriver_exit_stateDomain`,
  `prop1Cex_lipschitz_gt_one`, `not_exists_discretization_error_bound_without_invariance`,
  `benchmarkDriverParams`, `benchmarkGrid`, `benchmarkDriverParams_admissible_and_error_bound`.

## Source correspondence

- `main.tex`:
  - Section III-A (Eq. (5)): `exactValueFun`, `exactValueFun_zero_eq_singleDriverDual`.
  - Section III-B (Proposition 1, Eqs. (6)–(13)): `UniformGrid2D`, `bilinearInterp`,
    `approxValueFun`, `valueLipschitzConst`, `abs_exactValueFun_sub_approxValueFun_le`,
    `sSup_abs_exactValueFun_sub_approxValueFun_le`, `exists_pos_discretization_error_bound`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06954

/-! ### Exact Bellman Backward Recursion -/

private lemma le_sInf_add_of_forall {S : Set ℝ} (hS : S.Nonempty) (a b : ℝ)
    (h : ∀ x ∈ S, b ≤ x + a) : b ≤ sInf S + a := by
  rw [← sub_le_iff_le_add]; exact le_csInf hS fun x hx ↦ sub_le_iff_le_add.mpr (h x hx)

private lemma continuous_sInf_Icc {η : ℝ} (hη : 0 ≤ η) {g : (ℝ × ℝ) × ℝ → ℝ}
    (hg : Continuous g) :
    Continuous (fun s : ℝ × ℝ ↦ sInf ((fun c ↦ g (s, c)) '' Set.Icc 0 η)) := by
  rw [continuous_iff_continuousAt]; intro s₀; rw [Metric.continuousAt_iff]; intro ε hε
  let B : Set (ℝ × ℝ) := Set.Icc (s₀.1 - 1) (s₀.1 + 1) ×ˢ Set.Icc (s₀.2 - 1) (s₀.2 + 1)
  have hBComp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hKComp : IsCompact (Set.Icc (0 : ℝ) η) := isCompact_Icc
  have hKNe : (Set.Icc (0 : ℝ) η).Nonempty := ⟨0, le_rfl, hη⟩
  have hUnif : UniformContinuousOn g (B ×ˢ Set.Icc 0 η) :=
    (hBComp.prod hKComp).uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUnif
  obtain ⟨δ, hδ, hClose⟩ := hUnif (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun {s} hs ↦ ?_⟩
  have hs_lt_δ : dist s s₀ < δ := hs.trans_le (min_le_left _ _)
  have hs_lt_1 : dist s s₀ < 1 := hs.trans_le (min_le_right _ _)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hs_lt_1
  have hsB : s ∈ B := ⟨⟨by linarith [(abs_lt.mp ((le_max_left _ _).trans_lt hs_lt_1)).1],
    by linarith [(abs_lt.mp ((le_max_left _ _).trans_lt hs_lt_1)).2]⟩,
    ⟨by linarith [(abs_lt.mp ((le_max_right _ _).trans_lt hs_lt_1)).1],
    by linarith [(abs_lt.mp ((le_max_right _ _).trans_lt hs_lt_1)).2]⟩⟩
  have hs₀B : s₀ ∈ B := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpt : ∀ c ∈ Set.Icc (0 : ℝ) η, |g (s, c) - g (s₀, c)| ≤ ε / 2 := fun c hc ↦
    (Real.dist_eq _ _ ▸ hClose (s, c) ⟨hsB, hc⟩ (s₀, c) ⟨hs₀B, hc⟩
      (by simpa [Prod.dist_eq] using hs_lt_δ)).le
  have hBdd_s : BddBelow ((fun c ↦ g (s, c)) '' Set.Icc 0 η) :=
    (hKComp.image (hg.comp (continuous_const.prodMk continuous_id))).bddBelow
  have hBdd_s₀ : BddBelow ((fun c ↦ g (s₀, c)) '' Set.Icc 0 η) :=
    (hKComp.image (hg.comp (continuous_const.prodMk continuous_id))).bddBelow
  have hle1 : sInf ((fun c ↦ g (s, c)) '' Set.Icc 0 η) ≤
      sInf ((fun c ↦ g (s₀, c)) '' Set.Icc 0 η) + ε / 2 := by
    refine le_sInf_add_of_forall (hKNe.image _) _ _ ?_
    rintro _ ⟨c, hc, rfl⟩
    exact (csInf_le hBdd_s ⟨c, hc, rfl⟩).trans (by linarith [(abs_le.mp (hpt c hc)).2])
  have hle2 : sInf ((fun c ↦ g (s₀, c)) '' Set.Icc 0 η) ≤
      sInf ((fun c ↦ g (s, c)) '' Set.Icc 0 η) + ε / 2 := by
    refine le_sInf_add_of_forall (hKNe.image _) _ _ ?_
    rintro _ ⟨c, hc, rfl⟩
    exact (csInf_le hBdd_s₀ ⟨c, hc, rfl⟩).trans (by linarith [(abs_le.mp (hpt c hc)).1])
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Exact single-driver Bellman value function `V_t(s)` over `t ∈ Fin (M + 1)`. -/
def exactValueFun (d : DriverParams) (η : ℝ) :
    {M : ℕ} → (Fin M → ℝ) → Fin (M + 1) → (ℝ × ℝ) → ℝ
  | 0, _, _, _ => 0
  | _ + 1, lam, t, s =>
    Fin.cases
      (sInf ((fun c₀ ↦ stageCost d (lam 0) s c₀ +
        exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s)) '' Set.Icc 0 η))
      (fun i ↦ exactValueFun d η (Fin.tail lam) i s)
      t

lemma exactValueFun_succ_cons (d : DriverParams) (η : ℝ) {m : ℕ} (lam : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) (s : ℝ × ℝ) :
    exactValueFun d η lam i.succ s = exactValueFun d η (Fin.tail lam) i s := rfl

lemma exactValueFun_zero_cons (d : DriverParams) (η : ℝ) {m : ℕ} (lam : Fin (m + 1) → ℝ)
    (s : ℝ × ℝ) :
    exactValueFun d η lam 0 s =
      sInf ((fun c₀ ↦ stageCost d (lam 0) s c₀ +
        exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s)) '' Set.Icc 0 η) := rfl

/-- Terminal condition `V_M(s) = 0` for the exact Bellman value function. -/
@[simp, grind =]
theorem exactValueFun_last (d : DriverParams) (η : ℝ) {M : ℕ} (lam : Fin M → ℝ) (s : ℝ × ℝ) :
    exactValueFun d η lam (Fin.last M) s = 0 := by
  induction M with
  | zero => rfl
  | succ m ih => rw [← Fin.succ_last m, exactValueFun_succ_cons]; exact ih (Fin.tail lam)

/-- One-step Bellman backward recursion for `exactValueFun`. -/
@[simp, grind =]
theorem exactValueFun_castSucc (d : DriverParams) (η : ℝ) {M : ℕ} (lam : Fin M → ℝ)
    (t : Fin M) (s : ℝ × ℝ) :
    exactValueFun d η lam t.castSucc s =
      sInf ((fun c_t ↦ stageCost d (lam t) s c_t +
        exactValueFun d η lam t.succ (stateStep d c_t s)) '' Set.Icc 0 η) := by
  induction M with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) t
    · rfl
    · have hcs : (j.succ).castSucc = (j.castSucc).succ := by ext; simp
      rw [hcs, exactValueFun_succ_cons, ih (Fin.tail lam) j]; rfl

/-- Continuity of `exactValueFun d η lam t` on `ℝ × ℝ` when `0 ≤ η`. -/
theorem continuous_exactValueFun (d : DriverParams) {η : ℝ} (hη : 0 ≤ η) {M : ℕ}
    (lam : Fin M → ℝ) (t : Fin (M + 1)) :
    Continuous (exactValueFun d η lam t) := by
  induction M with
  | zero => exact continuous_const
  | succ m ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) t
    · have hNext := ih (Fin.tail lam) 0
      have hStep : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ stateStep d p.2 p.1) := by
        simp only [stateStep_apply, probStep_apply, amountStep_apply]
        have hs1 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) := continuous_fst.comp continuous_fst
        have hs2 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
        have hc : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.2) := continuous_snd
        fun_prop
      have hEq : (fun x ↦ exactValueFun d η lam 0 x) =
          fun s ↦ sInf ((fun c ↦ stageCost d (lam 0) s c +
            exactValueFun d η (Fin.tail lam) 0 (stateStep d c s)) '' Set.Icc 0 η) := rfl
      rw [show exactValueFun d η lam 0 = fun s ↦ sInf ((fun c ↦ stageCost d (lam 0) s c +
          exactValueFun d η (Fin.tail lam) 0 (stateStep d c s)) '' Set.Icc 0 η) from hEq]
      exact continuous_sInf_Icc hη ((continuous_stageCost d (lam 0)).add (hNext.comp hStep))
    · exact ih (Fin.tail lam) i

/-- Dynamic Programming Principle: `exactValueFun d η lam 0 s₀ = singleDriverDual d s₀ η lam`. -/
theorem exactValueFun_zero_eq_singleDriverDual (d : DriverParams) {η : ℝ} (hη : 0 ≤ η)
    {M : ℕ} (lam : Fin M → ℝ) (s₀ : ℝ × ℝ) :
    exactValueFun d η lam 0 s₀ = singleDriverDual d s₀ η lam := by
  induction M generalizing s₀ with
  | zero =>
    have hL : ∀ c : Fin 0 → ℝ, singleDriverLagrangian d s₀ lam c = 0 := fun c ↦ by
      simp [singleDriverLagrangian_apply]
    have hImg : singleDriverLagrangian d s₀ lam '' controlBox 0 η = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨c, _, rfl⟩; exact hL c,
        fun hy ↦ ⟨0, zero_mem_controlBox hη, by rw [hy, hL 0]⟩⟩
    rw [singleDriverDual_def]; dsimp only; rw [hImg, csInf_singleton]; rfl
  | succ m ih =>
    rw [exactValueFun_zero_cons]
    have hBellmanEq : ∀ c : Fin (m + 1) → ℝ,
        singleDriverLagrangian d s₀ lam c =
          stageCost d (lam 0) s₀ (c 0) +
            singleDriverLagrangian d (stateStep d (c 0) s₀) (Fin.tail lam) (Fin.tail c) := by
      intro c
      rw [singleDriverLagrangian_eq_sum_stageCost, singleDriverLagrangian_eq_sum_stageCost,
        Fin.sum_univ_succ]
      simp only [Fin.castSucc_zero, stateTraj_zero]
      congr 1
    have hContQ : Continuous (fun c₀ : ℝ ↦ stageCost d (lam 0) s₀ c₀ +
        exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₀)) := by
      have hStep : Continuous (fun c₀ : ℝ ↦ stateStep d c₀ s₀) := by
        simp only [stateStep_apply, probStep_apply, amountStep_apply]; fun_prop
      exact ((continuous_stageCost d (lam 0)).comp (continuous_const.prodMk continuous_id)).add
        ((continuous_exactValueFun d hη (Fin.tail lam) 0).comp hStep)
    have hBddQ : BddBelow ((fun c₀ ↦ stageCost d (lam 0) s₀ c₀ +
        exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₀)) '' Set.Icc 0 η) :=
      (isCompact_Icc.image hContQ).bddBelow
    apply le_antisymm
    · refine le_csInf ((nonempty_controlBox hη).image _) ?_
      rintro _ ⟨c, hc, rfl⟩; rw [hBellmanEq c]
      calc sInf ((fun c₀ ↦ stageCost d (lam 0) s₀ c₀ +
            exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₀)) '' Set.Icc 0 η)
        _ ≤ stageCost d (lam 0) s₀ (c 0) +
              exactValueFun d η (Fin.tail lam) 0 (stateStep d (c 0) s₀) :=
            csInf_le hBddQ ⟨c 0, hc 0, rfl⟩
        _ = stageCost d (lam 0) s₀ (c 0) +
              singleDriverDual d (stateStep d (c 0) s₀) η (Fin.tail lam) := by
            rw [ih (Fin.tail lam) (stateStep d (c 0) s₀)]
        _ ≤ stageCost d (lam 0) s₀ (c 0) +
              singleDriverLagrangian d (stateStep d (c 0) s₀) (Fin.tail lam) (Fin.tail c) := by
            gcongr; exact singleDriverDual_le (fun j ↦ hc j.succ)
    · obtain ⟨c₀, hc₀, hMin₀⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hη⟩ hContQ.continuousOn
      obtain ⟨cTail, hcTail, _, hTailEq⟩ :=
        exists_isMinOn_singleDriverLagrangian d (stateStep d c₀ s₀) hη (Fin.tail lam)
      let c : Fin (m + 1) → ℝ := Fin.cons c₀ cTail
      have hc : c ∈ controlBox (m + 1) η := Fin.forall_fin_succ.mpr ⟨hc₀, hcTail⟩
      calc singleDriverDual d s₀ η lam
        _ ≤ singleDriverLagrangian d s₀ lam c := singleDriverDual_le hc
        _ = stageCost d (lam 0) s₀ c₀ +
              singleDriverLagrangian d (stateStep d c₀ s₀) (Fin.tail lam) cTail := by
            simpa [c] using hBellmanEq c
        _ = stageCost d (lam 0) s₀ c₀ +
              exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₀) := by
            rw [hTailEq, ih (Fin.tail lam) (stateStep d c₀ s₀)]
        _ ≤ sInf ((fun c₀' ↦ stageCost d (lam 0) s₀ c₀' +
              exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀' s₀)) '' Set.Icc 0 η) := by
            refine le_csInf (Set.Nonempty.image _ ⟨0, le_rfl, hη⟩) ?_
            rintro _ ⟨c₀', hc₀', rfl⟩
            exact hMin₀ hc₀'

/-- Positive uniform Lipschitz constant `L_v = (M + 1) * (Y_max + 1)` for `exactValueFun`. -/
def valueLipschitzConst (M : ℕ) (Y_max : ℝ) : ℝ := ((M + 1 : ℕ) : ℝ) * (Y_max + 1)

lemma valueLipschitzConst_def (M : ℕ) (Y_max : ℝ) :
    valueLipschitzConst M Y_max = ((M + 1 : ℕ) : ℝ) * (Y_max + 1) := rfl

@[simp, grind =]
lemma valueLipschitzConst_apply (M : ℕ) (Y_max : ℝ) :
    valueLipschitzConst M Y_max = ((M + 1 : ℕ) : ℝ) * (Y_max + 1) := rfl

lemma valueLipschitzConst_pos (M : ℕ) {Y_max : ℝ} (hY : 0 ≤ Y_max) :
    0 < valueLipschitzConst M Y_max := by rw [valueLipschitzConst_apply]; positivity

private lemma isMinOn_sInf_Icc_eq {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ}
    (hf : Continuous f) {cStar : ℝ} (hcStar : cStar ∈ Set.Icc 0 η)
    (hMin : IsMinOn f (Set.Icc 0 η) cStar) :
    sInf (f '' Set.Icc 0 η) = f cStar := by
  have hBdd : BddBelow (f '' Set.Icc 0 η) := (isCompact_Icc.image hf).bddBelow
  refine le_antisymm (csInf_le hBdd ⟨cStar, hcStar, rfl⟩) ?_
  refine le_csInf (Set.Nonempty.image _ ⟨0, le_rfl, hη⟩) ?_
  rintro _ ⟨c, hc, rfl⟩
  exact hMin hc

/-- Stagewise Lipschitz estimate `(M - t) * (Y_max + 1)` for `exactValueFun` on
`stateDomain Y_max`. -/
theorem abs_exactValueFun_sub_le_stage {d : DriverParams} {η Y_max : ℝ}
    (hd : d.IsAdmissible η Y_max) (hη : 0 ≤ η) {M : ℕ} (lam : Fin M → ℝ)
    (t : Fin (M + 1)) {s₁ s₂ : ℝ × ℝ}
    (hs₁ : s₁ ∈ stateDomain Y_max) (hs₂ : s₂ ∈ stateDomain Y_max) :
    |exactValueFun d η lam t s₁ - exactValueFun d η lam t s₂| ≤
      ((M - t.1 : ℕ) : ℝ) * (Y_max + 1) * ‖s₁ - s₂‖ := by
  induction M generalizing s₁ s₂ with
  | zero => simp [exactValueFun]
  | succ m ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) t
    · rw [exactValueFun_zero_cons, exactValueFun_zero_cons]
      have hCont : ∀ s : ℝ × ℝ, Continuous (fun c₀ : ℝ ↦ stageCost d (lam 0) s c₀ +
          exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s)) := fun s ↦ by
        have hStep : Continuous (fun c₀ : ℝ ↦ stateStep d c₀ s) := by
          simp only [stateStep_apply, probStep_apply, amountStep_apply]; fun_prop
        exact ((continuous_stageCost d (lam 0)).comp (continuous_const.prodMk continuous_id)).add
          ((continuous_exactValueFun d hη (Fin.tail lam) 0).comp hStep)
      have hPt : ∀ c₀ ∈ Set.Icc 0 η,
          |(stageCost d (lam 0) s₁ c₀ + exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₁)) -
            (stageCost d (lam 0) s₂ c₀ + exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₂))| ≤
            ((m + 1 : ℕ) : ℝ) * (Y_max + 1) * ‖s₁ - s₂‖ := by
        intro c₀ hc₀
        have hs₁' := stateStep_mem_stateDomain hd hc₀ hs₁
        have hs₂' := stateStep_mem_stateDomain hd hc₀ hs₂
        have hStage := abs_stageCost_sub_le (lam_t := lam 0) hd hc₀ hs₁ hs₂
        have hNext := ih (Fin.tail lam) 0 hs₁' hs₂'
        simp only [Fin.val_zero, Nat.sub_zero] at hNext
        have hY1 : 0 ≤ ((m : ℕ) : ℝ) * (Y_max + 1) := by
          have := hd.amountMax_nonneg; positivity
        have hNext' :=
          hNext.trans (mul_le_mul_of_nonneg_left (norm_stateStep_sub_le hd hc₀ s₁ s₂) hY1)
        calc |(stageCost d (lam 0) s₁ c₀ +
              exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₁)) -
              (stageCost d (lam 0) s₂ c₀ +
                exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₂))|
          _ = |(stageCost d (lam 0) s₁ c₀ - stageCost d (lam 0) s₂ c₀) +
                (exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₁) -
                  exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₂))| := by ring_nf
          _ ≤ |stageCost d (lam 0) s₁ c₀ - stageCost d (lam 0) s₂ c₀| +
                |exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₁) -
                  exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₂)| := abs_add_le _ _
          _ ≤ (Y_max + 1) * ‖s₁ - s₂‖ + ((m : ℕ) : ℝ) * (Y_max + 1) * ‖s₁ - s₂‖ :=
              add_le_add hStage hNext'
          _ = ((m + 1 : ℕ) : ℝ) * (Y_max + 1) * ‖s₁ - s₂‖ := by push_cast; ring
      have hBdd1 : BddBelow ((fun c₀ ↦ stageCost d (lam 0) s₁ c₀ +
          exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₁)) '' Set.Icc 0 η) :=
        (isCompact_Icc.image (hCont s₁)).bddBelow
      have hBdd2 : BddBelow ((fun c₀ ↦ stageCost d (lam 0) s₂ c₀ +
          exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₂)) '' Set.Icc 0 η) :=
        (isCompact_Icc.image (hCont s₂)).bddBelow
      obtain ⟨c₂, hc₂, hMin₂⟩ :=
        isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hη⟩ (hCont s₂).continuousOn
      obtain ⟨c₁, hc₁, hMin₁⟩ :=
        isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hη⟩ (hCont s₁).continuousOn
      have hInf2 := isMinOn_sInf_Icc_eq hη (hCont s₂) hc₂ hMin₂
      have hInf1 := isMinOn_sInf_Icc_eq hη (hCont s₁) hc₁ hMin₁
      have hUpper := sub_le_sub_right (csInf_le hBdd1 ⟨c₂, hc₂, rfl⟩)
        (sInf ((fun c₀ ↦ stageCost d (lam 0) s₂ c₀ +
          exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₂)) '' Set.Icc 0 η))
      rw [hInf2] at hUpper
      have hLower := sub_le_sub_left (csInf_le hBdd2 ⟨c₁, hc₁, rfl⟩)
        (sInf ((fun c₀ ↦ stageCost d (lam 0) s₁ c₀ +
          exactValueFun d η (Fin.tail lam) 0 (stateStep d c₀ s₁)) '' Set.Icc 0 η))
      rw [hInf1] at hLower
      simp only [Fin.val_zero, Nat.sub_zero]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp (hPt c₁ hc₁)).1],
        by linarith [(abs_le.mp (hPt c₂ hc₂)).2]⟩
    · rw [exactValueFun_succ_cons, exactValueFun_succ_cons]
      have hsub : m + 1 - (i.succ : Fin (m + 2)).1 = m - i.1 := by simp [Fin.val_succ]
      simpa only [hsub] using ih (Fin.tail lam) i hs₁ hs₂

/-- Uniform stage-independent Lipschitz bound `valueLipschitzConst M Y_max` for `exactValueFun`. -/
theorem abs_exactValueFun_sub_le {d : DriverParams} {η Y_max : ℝ}
    (hd : d.IsAdmissible η Y_max) (hη : 0 ≤ η) {M : ℕ} (lam : Fin M → ℝ)
    (t : Fin (M + 1)) {s₁ s₂ : ℝ × ℝ}
    (hs₁ : s₁ ∈ stateDomain Y_max) (hs₂ : s₂ ∈ stateDomain Y_max) :
    |exactValueFun d η lam t s₁ - exactValueFun d η lam t s₂| ≤
      valueLipschitzConst M Y_max * ‖s₁ - s₂‖ := by
  calc |exactValueFun d η lam t s₁ - exactValueFun d η lam t s₂|
    _ ≤ ((M - t.1 : ℕ) : ℝ) * (Y_max + 1) * ‖s₁ - s₂‖ :=
        abs_exactValueFun_sub_le_stage hd hη lam t hs₁ hs₂
    _ ≤ ((M + 1 : ℕ) : ℝ) * (Y_max + 1) * ‖s₁ - s₂‖ := by
        have hY : 0 ≤ Y_max + 1 := by linarith [hd.amountMax_nonneg]
        have hNat : ((M - t.1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.sub_le M t.1).trans (Nat.le_succ M)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNat hY) (norm_nonneg _)
    _ = valueLipschitzConst M Y_max * ‖s₁ - s₂‖ := rfl

/-- Bundled `LipschitzOnWith` bound for `exactValueFun d η lam t` on `stateDomain Y_max`. -/
theorem lipschitzOnWith_exactValueFun {d : DriverParams} {η Y_max : ℝ}
    (hd : d.IsAdmissible η Y_max) (hη : 0 ≤ η) {M : ℕ} (lam : Fin M → ℝ) (t : Fin (M + 1)) :
    LipschitzOnWith
      ⟨valueLipschitzConst M Y_max, (valueLipschitzConst_pos M hd.amountMax_nonneg).le⟩
      (exactValueFun d η lam t) (stateDomain Y_max) := by
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
  simp only [dist_eq_norm, Real.norm_eq_abs]
  exact abs_exactValueFun_sub_le hd hη lam t hs₁ hs₂

/-! ### Section III-B: 2D Uniform-Grid Bilinear Interpolation and Discretization Bound -/

/-- Two-dimensional uniform Cartesian grid on `stateDomain Y_max = [0, 1] × [0, Y_max]`. -/
@[ext]
structure UniformGrid2D where
  /-- Number of uniform grid intervals along the probability axis `[0, 1]`. -/
  nP : ℕ
  /-- Number of uniform grid intervals along the claim-amount axis `[0, Y_max]`. -/
  nY : ℕ
  /-- Upper bound `Y_max ≥ 0` on expected claim amount. -/
  Y_max : ℝ
  /-- Positivity of the probability-axis subdivision count `nP`. -/
  hnP : 0 < nP
  /-- Positivity of the claim-amount-axis subdivision count `nY`. -/
  hnY : 0 < nY
  /-- Non-negativity of the claim-amount domain cap `Y_max`. -/
  hY_max : 0 ≤ Y_max

/-- Grid step size `Δp = 1 / nP` along the probability axis. -/
def UniformGrid2D.deltaP (G : UniformGrid2D) : ℝ := 1 / (G.nP : ℝ)
/-- Grid step size `Δy = Y_max / nY` along the claim-amount axis. -/
def UniformGrid2D.deltaY (G : UniformGrid2D) : ℝ := G.Y_max / (G.nY : ℝ)
/-- Maximal grid spacing `Δ = max(Δp, Δy)`. -/
def UniformGrid2D.maxSpacing (G : UniformGrid2D) : ℝ := max G.deltaP G.deltaY

@[simp, grind =] lemma UniformGrid2D.deltaP_def (G : UniformGrid2D) :
    G.deltaP = 1 / (G.nP : ℝ) := rfl
@[simp, grind =] lemma UniformGrid2D.deltaY_def (G : UniformGrid2D) :
    G.deltaY = G.Y_max / (G.nY : ℝ) := rfl
@[simp, grind =] lemma UniformGrid2D.maxSpacing_def (G : UniformGrid2D) :
    G.maxSpacing = max G.deltaP G.deltaY := rfl

lemma UniformGrid2D.deltaP_pos (G : UniformGrid2D) : 0 < G.deltaP := by
  rw [deltaP_def]; have := G.hnP; positivity
lemma UniformGrid2D.deltaY_nonneg (G : UniformGrid2D) : 0 ≤ G.deltaY := by
  rw [deltaY_def]; have := G.hnY; have := G.hY_max; positivity
lemma UniformGrid2D.maxSpacing_pos (G : UniformGrid2D) : 0 < G.maxSpacing :=
  G.deltaP_pos.trans_le (le_max_left _ _)

/-- Grid node coordinate `p_i = i * Δp` along the probability axis. -/
def UniformGrid2D.nodeP (G : UniformGrid2D) (i : ℕ) : ℝ := (i : ℝ) * G.deltaP
/-- Grid node coordinate `y_j = j * Δy` along the claim-amount axis. -/
def UniformGrid2D.nodeY (G : UniformGrid2D) (j : ℕ) : ℝ := (j : ℝ) * G.deltaY
/-- Grid node `(p_i, y_j)` in `ℝ × ℝ`. -/
def UniformGrid2D.node (G : UniformGrid2D) (i j : ℕ) : ℝ × ℝ := (G.nodeP i, G.nodeY j)

@[simp, grind =] lemma UniformGrid2D.nodeP_apply (G : UniformGrid2D) (i : ℕ) :
    G.nodeP i = (i : ℝ) * G.deltaP := rfl
@[simp, grind =] lemma UniformGrid2D.nodeY_apply (G : UniformGrid2D) (j : ℕ) :
    G.nodeY j = (j : ℝ) * G.deltaY := rfl
@[simp, grind =] lemma UniformGrid2D.node_apply (G : UniformGrid2D) (i j : ℕ) :
    G.node i j = (G.nodeP i, G.nodeY j) := rfl

lemma UniformGrid2D.node_mem_stateDomain (G : UniformGrid2D) {i j : ℕ}
    (hi : i ≤ G.nP) (hj : j ≤ G.nY) :
    G.node i j ∈ stateDomain G.Y_max := by
  have hnP_pos : (0 : ℝ) < G.nP := Nat.cast_pos.mpr G.hnP
  have hnY_pos : (0 : ℝ) < G.nY := Nat.cast_pos.mpr G.hnY
  refine ⟨⟨mul_nonneg (Nat.cast_nonneg i) G.deltaP_pos.le, ?_⟩,
    ⟨mul_nonneg (Nat.cast_nonneg j) G.deltaY_nonneg, ?_⟩⟩
  · rw [node_apply, nodeP_apply, deltaP_def, mul_one_div, div_le_one hnP_pos]
    exact Nat.cast_le.mpr hi
  · rw [node_apply, nodeY_apply, deltaY_def]
    calc (j : ℝ) * (G.Y_max / (G.nY : ℝ))
      _ ≤ (G.nY : ℝ) * (G.Y_max / (G.nY : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) G.deltaY_nonneg
      _ = G.Y_max := mul_div_cancel₀ _ hnY_pos.ne'

/-- 1D piecewise-linear nodal hat basis function centered at node `i`. -/
def hatBasis (i : ℕ) (t : ℝ) : ℝ := max 0 (1 - |t - (i : ℝ)|)

private lemma continuous_hatBasis (i : ℕ) : Continuous (hatBasis i) := by
  unfold hatBasis; fun_prop

private lemma hatBasis_nat (i m : ℕ) : hatBasis i (m : ℝ) = if m = i then 1 else 0 := by
  unfold hatBasis
  split_ifs with h
  · subst h; simp
  · have hne : (m : ℤ) ≠ (i : ℤ) := by omega
    have hz : (1 : ℤ) ≤ |(m : ℤ) - (i : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have hdiff : (1 : ℝ) ≤ |(m : ℝ) - (i : ℝ)| := by exact_mod_cast hz
    exact max_eq_left (by linarith)

private lemma hatBasis_eq_zero_of_le_sub_one {i : ℕ} {t : ℝ} (h : (i : ℝ) ≤ t - 1) :
    hatBasis i t = 0 := by
  unfold hatBasis
  have habs : 1 ≤ |t - (i : ℝ)| := (by linarith : 1 ≤ t - (i : ℝ)).trans (le_abs_self _)
  exact max_eq_left (by linarith)

private lemma hatBasis_eq_zero_of_add_one_le {i : ℕ} {t : ℝ} (h : t + 1 ≤ (i : ℝ)) :
    hatBasis i t = 0 := by
  unfold hatBasis
  have habs : 1 ≤ |t - (i : ℝ)| := by
    rw [← abs_neg, neg_sub]
    exact (by linarith : 1 ≤ (i : ℝ) - t).trans (le_abs_self _)
  exact max_eq_left (by linarith)

private lemma sum_hatBasis_cell {n k : ℕ} (hk : k < n) {t : ℝ}
    (ht0 : (k : ℝ) ≤ t) (ht1 : t ≤ ((k + 1 : ℕ) : ℝ)) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (n + 1), hatBasis i t * f i) =
      (1 - (t - (k : ℝ))) * f k + (t - (k : ℝ)) * f (k + 1) := by
  have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hk1_mem : k + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hPairSub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hPairSub]
  · rw [Finset.sum_pair (by omega : k ≠ k + 1)]
    have ht1' : t ≤ (k : ℝ) + 1 := by exact_mod_cast ht1
    have h0 : hatBasis k t = 1 - (t - (k : ℝ)) := by
      unfold hatBasis; rw [abs_of_nonneg (by linarith)]; exact max_eq_right (by linarith)
    have h1 : hatBasis (k + 1) t = t - (k : ℝ) := by
      unfold hatBasis; push_cast
      rw [abs_of_nonpos (by linarith : t - ((k : ℝ) + 1) ≤ 0)]
      have : 1 - -(t - ((k : ℝ) + 1)) = t - (k : ℝ) := by ring
      rw [this]; exact max_eq_right (by linarith)
    rw [h0, h1]
  · intro i _ hi_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
    have ht1' : t ≤ (k : ℝ) + 1 := by exact_mod_cast ht1
    rcases lt_or_gt_of_ne hi_not.1 with hlt | hgt
    · have : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlt
      push_cast at this; rw [hatBasis_eq_zero_of_le_sub_one (by linarith), zero_mul]
    · have : (k : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ i)
      rw [hatBasis_eq_zero_of_add_one_le (by linarith), zero_mul]

/-- Clamped normalized grid coordinate `p / Δp ∈ [0, nP]`. -/
def UniformGrid2D.normCoordP (G : UniformGrid2D) (p : ℝ) : ℝ :=
  max 0 (min (G.nP : ℝ) (p * (G.nP : ℝ)))

/-- Clamped normalized grid coordinate `y / Δy ∈ [0, nY]` (zero when `Y_max = 0`). -/
def UniformGrid2D.normCoordY (G : UniformGrid2D) (y : ℝ) : ℝ :=
  if G.Y_max = 0 then 0 else max 0 (min (G.nY : ℝ) (y * (G.nY : ℝ) / G.Y_max))

private lemma continuous_normCoordP (G : UniformGrid2D) : Continuous G.normCoordP := by
  unfold UniformGrid2D.normCoordP; fun_prop

private lemma continuous_normCoordY (G : UniformGrid2D) : Continuous G.normCoordY := by
  unfold UniformGrid2D.normCoordY
  split_ifs
  · exact continuous_const
  · fun_prop

private lemma normCoordP_eq_of_mem_Icc (G : UniformGrid2D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    G.normCoordP p = p * (G.nP : ℝ) := by
  unfold UniformGrid2D.normCoordP
  have hnP : (0 : ℝ) ≤ G.nP := Nat.cast_nonneg G.nP
  rw [min_eq_right (by nlinarith [hp.2]), max_eq_right (mul_nonneg hp.1 hnP)]

private lemma normCoordY_eq_of_mem_Icc (G : UniformGrid2D) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) G.Y_max) (hY : 0 < G.Y_max) :
    G.normCoordY y = y * (G.nY : ℝ) / G.Y_max := by
  unfold UniformGrid2D.normCoordY
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hY.ne']
  have hnY : (0 : ℝ) ≤ G.nY := Nat.cast_nonneg G.nY
  have h1 : y * (G.nY : ℝ) / G.Y_max ≤ (G.nY : ℝ) := by
    rw [div_le_iff₀ hY]; nlinarith [hy.2]
  rw [min_eq_right h1, max_eq_right (div_nonneg (mul_nonneg hy.1 hnY) hY.le)]

/-- Two-dimensional uniform-grid tensor-product `Q_1` bilinear interpolation operator
`I[V](p, y)` on `stateDomain G.Y_max`. -/
def bilinearInterp (G : UniformGrid2D) (V : ℝ × ℝ → ℝ) (s : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (G.nP + 1), ∑ j ∈ Finset.range (G.nY + 1),
    hatBasis i (G.normCoordP s.1) * hatBasis j (G.normCoordY s.2) * V (G.node i j)

lemma bilinearInterp_def (G : UniformGrid2D) (V : ℝ × ℝ → ℝ) :
    bilinearInterp G V = fun s ↦
      ∑ i ∈ Finset.range (G.nP + 1), ∑ j ∈ Finset.range (G.nY + 1),
        hatBasis i (G.normCoordP s.1) * hatBasis j (G.normCoordY s.2) * V (G.node i j) := rfl

/-- Continuity of the grid interpolation operator `bilinearInterp G V` on `ℝ × ℝ`. -/
theorem continuous_bilinearInterp (G : UniformGrid2D) (V : ℝ × ℝ → ℝ) :
    Continuous (bilinearInterp G V) := by
  rw [bilinearInterp_def]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  have h1 : Continuous (fun s : ℝ × ℝ ↦ hatBasis i (G.normCoordP s.1)) :=
    (continuous_hatBasis i).comp ((continuous_normCoordP G).comp continuous_fst)
  have h2 : Continuous (fun s : ℝ × ℝ ↦ hatBasis j (G.normCoordY s.2)) :=
    (continuous_hatBasis j).comp ((continuous_normCoordY G).comp continuous_snd)
  fun_prop

lemma continuousOn_bilinearInterp (G : UniformGrid2D) (V : ℝ × ℝ → ℝ) :
    ContinuousOn (bilinearInterp G V) (stateDomain G.Y_max) :=
  (continuous_bilinearInterp G V).continuousOn

/-- Cellwise `Q_1` bilinear combination identity on `[p_i, p_{i+1}] × [y_j, y_{j+1}]`. -/
theorem bilinearInterp_eq_on_cell (G : UniformGrid2D) (V : ℝ × ℝ → ℝ)
    {i j : ℕ} (hi : i < G.nP) (hj : j < G.nY) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hβ0 : G.Y_max = 0 → β = 0) :
    let p := (1 - α) * G.nodeP i + α * G.nodeP (i + 1)
    let y := (1 - β) * G.nodeY j + β * G.nodeY (j + 1)
    bilinearInterp G V (p, y) =
      (1 - α) * (1 - β) * V (G.node i j) + α * (1 - β) * V (G.node (i + 1) j) +
        (1 - α) * β * V (G.node i (j + 1)) + α * β * V (G.node (i + 1) (j + 1)) := by
  intro p y
  have hnP_pos : (0 : ℝ) < G.nP := Nat.cast_pos.mpr G.hnP
  have hnY_pos : (0 : ℝ) < G.nY := Nat.cast_pos.mpr G.hnY
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := by
    have hi0 := (G.node_mem_stateDomain hi.le (Nat.zero_le _)).1
    have hi1 := (G.node_mem_stateDomain (Nat.succ_le_of_lt hi) (Nat.zero_le _)).1
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have hα0 : 0 ≤ α := hα.1
    have hp0 : 0 ≤ G.nodeP i := hi0.1
    have hp1 : 0 ≤ G.nodeP (i + 1) := hi1.1
    exact ⟨by dsimp [p]; positivity, by
      dsimp [p]
      calc (1 - α) * G.nodeP i + α * G.nodeP (i + 1)
        _ ≤ (1 - α) * 1 + α * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hi0.2 h1α)
              (mul_le_mul_of_nonneg_left hi1.2 hα0)
        _ = 1 := by ring⟩
  have htP : G.normCoordP p = (i : ℝ) + α := by
    rw [normCoordP_eq_of_mem_Icc G hp_mem]
    dsimp [p]
    push_cast; field_simp [hnP_pos.ne']; ring
  have htP0 : (i : ℝ) ≤ G.normCoordP p := by rw [htP]; linarith [hα.1]
  have htP1 : G.normCoordP p ≤ ((i + 1 : ℕ) : ℝ) := by rw [htP]; push_cast; linarith [hα.2]
  have hSubP : G.normCoordP p - (i : ℝ) = α := by rw [htP]; ring
  have hYrow : ∀ k : ℕ,
      (∑ l ∈ Finset.range (G.nY + 1), hatBasis l (G.normCoordY y) * V (G.node k l)) =
        (1 - β) * V (G.node k j) + β * V (G.node k (j + 1)) := by
    intro k
    rcases eq_or_lt_of_le G.hY_max with hY0 | hYpos
    · have hβ_eq : β = 0 := hβ0 hY0.symm
      have htY : G.normCoordY y = 0 := by unfold UniformGrid2D.normCoordY; simp [← hY0]
      have hy_nodes : ∀ l, G.node k l = (G.nodeP k, 0) := fun l ↦ by
        simp [UniformGrid2D.node_apply, UniformGrid2D.nodeY_apply, UniformGrid2D.deltaY_def, ← hY0]
      rw [htY, hβ_eq]
      have h0mem : (0 : ℕ) ∈ Finset.range (G.nY + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · have h0 : hatBasis 0 (0 : ℝ) = 1 := by simpa using hatBasis_nat 0 0
        rw [h0, one_mul, hy_nodes 0, hy_nodes j, hy_nodes (j + 1)]
        ring
      · intro l _ hl0
        have hl : hatBasis l ((0 : ℕ) : ℝ) = 0 := by
          rw [hatBasis_nat, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hl0]
        rw [Nat.cast_zero] at hl; rw [hl, zero_mul]
      · intro h; exact absurd h0mem h
    · have hy_mem : y ∈ Set.Icc (0 : ℝ) G.Y_max := by
        have hj0 := (G.node_mem_stateDomain (Nat.zero_le _) hj.le).2
        have hj1 := (G.node_mem_stateDomain (Nat.zero_le _) (Nat.succ_le_of_lt hj)).2
        have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
        have hβ_nonneg : 0 ≤ β := hβ.1
        have hy0 : 0 ≤ G.nodeY j := hj0.1
        have hy1 : 0 ≤ G.nodeY (j + 1) := hj1.1
        exact ⟨by dsimp [y]; positivity, by
          dsimp [y]
          calc (1 - β) * G.nodeY j + β * G.nodeY (j + 1)
            _ ≤ (1 - β) * G.Y_max + β * G.Y_max :=
                add_le_add (mul_le_mul_of_nonneg_left hj0.2 h1β)
                  (mul_le_mul_of_nonneg_left hj1.2 hβ_nonneg)
            _ = G.Y_max := by ring⟩
      have htY : G.normCoordY y = (j : ℝ) + β := by
        rw [normCoordY_eq_of_mem_Icc G hy_mem hYpos]
        dsimp [y]
        push_cast; field_simp [hnY_pos.ne', hYpos.ne']; ring
      have htY0 : (j : ℝ) ≤ G.normCoordY y := by rw [htY]; linarith [hβ.1]
      have htY1 : G.normCoordY y ≤ ((j + 1 : ℕ) : ℝ) := by rw [htY]; push_cast; linarith [hβ.2]
      have hsum := sum_hatBasis_cell hj htY0 htY1 (fun l ↦ V (G.node k l))
      have hsub : G.normCoordY y - (j : ℝ) = β := by rw [htY]; ring
      simpa [hsub] using hsum
  calc bilinearInterp G V (p, y)
    _ = ∑ k ∈ Finset.range (G.nP + 1),
          hatBasis k (G.normCoordP p) *
            (∑ l ∈ Finset.range (G.nY + 1), hatBasis l (G.normCoordY y) * V (G.node k l)) := by
        simp only [bilinearInterp, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k ∈ Finset.range (G.nP + 1),
          hatBasis k (G.normCoordP p) * ((1 - β) * V (G.node k j) + β * V (G.node k (j + 1))) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hYrow k]
    _ = (1 - α) * ((1 - β) * V (G.node i j) + β * V (G.node i (j + 1))) +
          α * ((1 - β) * V (G.node (i + 1) j) + β * V (G.node (i + 1) (j + 1))) := by
        have hsumP := sum_hatBasis_cell hi htP0 htP1
          (fun k ↦ (1 - β) * V (G.node k j) + β * V (G.node k (j + 1)))
        simpa [hSubP] using hsumP
    _ = (1 - α) * (1 - β) * V (G.node i j) + α * (1 - β) * V (G.node (i + 1) j) +
          (1 - α) * β * V (G.node i (j + 1)) + α * β * V (G.node (i + 1) (j + 1)) := by ring

/-- Nodal exactness of `bilinearInterp` at every grid node `(p_i, y_j)`. -/
theorem bilinearInterp_node (G : UniformGrid2D) (V : ℝ × ℝ → ℝ) {i j : ℕ}
    (hi : i ≤ G.nP) (hj : j ≤ G.nY) :
    bilinearInterp G V (G.node i j) = V (G.node i j) := by
  have hnP_pos : (0 : ℝ) < G.nP := Nat.cast_pos.mpr G.hnP
  have hnY_pos : (0 : ℝ) < G.nY := Nat.cast_pos.mpr G.hnY
  have hmem := G.node_mem_stateDomain hi hj
  have htP : G.normCoordP (G.node i j).1 = (i : ℝ) := by
    rw [normCoordP_eq_of_mem_Icc G hmem.1, UniformGrid2D.node_apply, UniformGrid2D.nodeP_apply,
      UniformGrid2D.deltaP_def, mul_one_div, div_mul_cancel₀ _ hnP_pos.ne']
  have hi_mem : i ∈ Finset.range (G.nP + 1) := Finset.mem_range.mpr (by omega)
  have hOuter : bilinearInterp G V (G.node i j) =
      ∑ l ∈ Finset.range (G.nY + 1),
        hatBasis l (G.normCoordY (G.node i j).2) * V (G.node i l) := by
    unfold bilinearInterp
    rw [htP, Finset.sum_eq_single i]
    · simp only [hatBasis_nat, ↓reduceIte, one_mul]
    · intro k _ hki
      have hk0 : hatBasis k (i : ℝ) = 0 := by
        rw [hatBasis_nat, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hki]
      simp only [hk0, zero_mul, Finset.sum_const_zero]
    · intro h; exact absurd hi_mem h
  rw [hOuter]
  rcases eq_or_lt_of_le G.hY_max with hY0 | hYpos
  · have htY : G.normCoordY (G.node i j).2 = 0 := by
      unfold UniformGrid2D.normCoordY; simp [← hY0]
    have hy_nodes : ∀ l, G.node i l = (G.nodeP i, 0) := fun l ↦ by
      simp [UniformGrid2D.node_apply, UniformGrid2D.nodeY_apply, UniformGrid2D.deltaY_def, ← hY0]
    have h0mem : (0 : ℕ) ∈ Finset.range (G.nY + 1) := Finset.mem_range.mpr (by omega)
    rw [htY, Finset.sum_eq_single 0]
    · have h0 : hatBasis 0 (0 : ℝ) = 1 := by simpa using hatBasis_nat 0 0
      rw [h0, one_mul, hy_nodes 0, hy_nodes j]
    · intro l _ hl0
      have hl : hatBasis l ((0 : ℕ) : ℝ) = 0 := by
        rw [hatBasis_nat, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hl0]
      rw [Nat.cast_zero] at hl; rw [hl, zero_mul]
    · intro h; exact absurd h0mem h
  · have htY : G.normCoordY (G.node i j).2 = (j : ℝ) := by
      rw [normCoordY_eq_of_mem_Icc G hmem.2 hYpos, UniformGrid2D.node_apply,
        UniformGrid2D.nodeY_apply, UniformGrid2D.deltaY_def]
      field_simp [hnY_pos.ne', hYpos.ne']
    have hj_mem : j ∈ Finset.range (G.nY + 1) := Finset.mem_range.mpr (by omega)
    rw [htY, Finset.sum_eq_single j]
    · simp [hatBasis_nat]
    · intro l _ hlj
      have hl : hatBasis l (j : ℝ) = 0 := by
        rw [hatBasis_nat, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hlj]
      rw [hl, zero_mul]
    · intro h; exact absurd hj_mem h

private lemma bilinearWeight_nonneg {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1 - α) * (1 - β) ∧ 0 ≤ α * (1 - β) ∧ 0 ≤ (1 - α) * β ∧ 0 ≤ α * β :=
  ⟨mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hβ.2),
   mul_nonneg hα.1 (sub_nonneg.mpr hβ.2),
   mul_nonneg (sub_nonneg.mpr hα.2) hβ.1,
   mul_nonneg hα.1 hβ.1⟩

private lemma bilinearWeight_sum_eq_one (α β : ℝ) :
    (1 - α) * (1 - β) + α * (1 - β) + (1 - α) * β + α * β = 1 := by ring

private lemma exists_cell_of_mem_Icc {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (n : ℝ)) :
    ∃ k < n, (k : ℝ) ≤ t ∧ t ≤ ((k + 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · refine ⟨n - 1, Nat.sub_lt hn zero_lt_one, ?_, ?_⟩
    · exact_mod_cast Nat.sub_le n 1
    · exact_mod_cast (Nat.sub_add_cancel hn).ge
  · let k := ⌊t⌋₊
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht.1
    exact ⟨k, Nat.cast_lt.mp (hk_le.trans_lt hlt), hk_le,
      by push_cast; exact (Nat.lt_floor_add_one t).le⟩

/-- Explicit cell decomposition of every state `s ∈ stateDomain G.Y_max`. -/
lemma exists_grid_cell_coords (G : UniformGrid2D) {s : ℝ × ℝ} (hs : s ∈ stateDomain G.Y_max) :
    ∃ (i j : ℕ) (α β : ℝ),
      i < G.nP ∧ j < G.nY ∧
      α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧
      (G.Y_max = 0 → β = 0) ∧
      s.1 = (1 - α) * G.nodeP i + α * G.nodeP (i + 1) ∧
      s.2 = (1 - β) * G.nodeY j + β * G.nodeY (j + 1) := by
  have hnP_pos : (0 : ℝ) < G.nP := Nat.cast_pos.mpr G.hnP
  have htP_mem : s.1 * (G.nP : ℝ) ∈ Set.Icc (0 : ℝ) (G.nP : ℝ) :=
    ⟨mul_nonneg hs.1.1 hnP_pos.le, by nlinarith [hs.1.2]⟩
  obtain ⟨i, hi, hi0, hi1⟩ := exists_cell_of_mem_Icc G.hnP htP_mem
  let α := s.1 * (G.nP : ℝ) - (i : ℝ)
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
    have hi1' : s.1 * (G.nP : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hi1
    exact ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  have hs1 : s.1 = (1 - α) * G.nodeP i + α * G.nodeP (i + 1) := by
    dsimp [α]; push_cast; field_simp [hnP_pos.ne']; ring
  rcases eq_or_lt_of_le G.hY_max with hY0 | hYpos
  · have hs2_zero : s.2 = 0 := le_antisymm (hY0 ▸ hs.2.2) hs.2.1
    refine ⟨i, 0, α, 0, hi, G.hnY, hα, ⟨le_rfl, zero_le_one⟩, fun _ ↦ rfl, hs1, ?_⟩
    simp [hs2_zero, UniformGrid2D.nodeY_apply, UniformGrid2D.deltaY_def, ← hY0]
  · have hnY_pos : (0 : ℝ) < G.nY := Nat.cast_pos.mpr G.hnY
    have htY_mem : s.2 * (G.nY : ℝ) / G.Y_max ∈ Set.Icc (0 : ℝ) (G.nY : ℝ) := by
      refine ⟨div_nonneg (mul_nonneg hs.2.1 hnY_pos.le) hYpos.le, ?_⟩
      rw [div_le_iff₀ hYpos]; nlinarith [hs.2.2]
    obtain ⟨j, hj, hj0, hj1⟩ := exists_cell_of_mem_Icc G.hnY htY_mem
    let β := s.2 * (G.nY : ℝ) / G.Y_max - (j : ℝ)
    have hβ : β ∈ Set.Icc (0 : ℝ) 1 := by
      have hj1' : s.2 * (G.nY : ℝ) / G.Y_max ≤ (j : ℝ) + 1 := by exact_mod_cast hj1
      exact ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
    have hs2 : s.2 = (1 - β) * G.nodeY j + β * G.nodeY (j + 1) := by
      dsimp [β]; push_cast; field_simp [hnY_pos.ne', hYpos.ne']; ring
    exact ⟨i, j, α, β, hi, hj, hα, hβ, fun h0 ↦ absurd h0 hYpos.ne', hs1, hs2⟩

private lemma abs_bilinearWeight_comb_le {α β a b c d M : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M) :
    |(1 - α) * (1 - β) * a + α * (1 - β) * b + (1 - α) * β * c + α * β * d| ≤ M := by
  obtain ⟨hw00, hw10, hw01, hw11⟩ := bilinearWeight_nonneg hα hβ
  calc |(1 - α) * (1 - β) * a + α * (1 - β) * b + (1 - α) * β * c + α * β * d|
    _ ≤ |(1 - α) * (1 - β) * a + α * (1 - β) * b + (1 - α) * β * c| + |α * β * d| :=
        abs_add_le _ _
    _ ≤ |(1 - α) * (1 - β) * a + α * (1 - β) * b| + |(1 - α) * β * c| + |α * β * d| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |(1 - α) * (1 - β) * a| + |α * (1 - β) * b| + |(1 - α) * β * c| + |α * β * d| := by
        gcongr; exact abs_add_le _ _
    _ = (1 - α) * (1 - β) * |a| + α * (1 - β) * |b| + (1 - α) * β * |c| + α * β * |d| := by
        simp only [abs_mul, abs_of_nonneg hw00, abs_of_nonneg hw10, abs_of_nonneg hw01,
          abs_of_nonneg hw11]
    _ ≤ (1 - α) * (1 - β) * M + α * (1 - β) * M + (1 - α) * β * M + α * β * M := by gcongr
    _ = ((1 - α) * (1 - β) + α * (1 - β) + (1 - α) * β + α * β) * M := by ring
    _ = M := by rw [bilinearWeight_sum_eq_one, one_mul]

/-- Pointwise supremum-norm non-expansivity of `bilinearInterp G` on `stateDomain G.Y_max`. -/
theorem abs_bilinearInterp_sub_le (G : UniformGrid2D) (U V : ℝ × ℝ → ℝ) {M : ℝ}
    (hUV : ∀ z ∈ stateDomain G.Y_max, |U z - V z| ≤ M)
    {s : ℝ × ℝ} (hs : s ∈ stateDomain G.Y_max) :
    |bilinearInterp G U s - bilinearInterp G V s| ≤ M := by
  obtain ⟨i, j, α, β, hi, hj, hα, hβ, hβ0, hs1, hs2⟩ := exists_grid_cell_coords G hs
  have hs_eq : s = ((1 - α) * G.nodeP i + α * G.nodeP (i + 1),
      (1 - β) * G.nodeY j + β * G.nodeY (j + 1)) := Prod.ext hs1 hs2
  rw [hs_eq, bilinearInterp_eq_on_cell G U hi hj hα hβ hβ0,
    bilinearInterp_eq_on_cell G V hi hj hα hβ hβ0]
  have hdiff :
      ((1 - α) * (1 - β) * U (G.node i j) + α * (1 - β) * U (G.node (i + 1) j) +
          (1 - α) * β * U (G.node i (j + 1)) + α * β * U (G.node (i + 1) (j + 1))) -
        ((1 - α) * (1 - β) * V (G.node i j) + α * (1 - β) * V (G.node (i + 1) j) +
          (1 - α) * β * V (G.node i (j + 1)) + α * β * V (G.node (i + 1) (j + 1))) =
      (1 - α) * (1 - β) * (U (G.node i j) - V (G.node i j)) +
        α * (1 - β) * (U (G.node (i + 1) j) - V (G.node (i + 1) j)) +
        (1 - α) * β * (U (G.node i (j + 1)) - V (G.node i (j + 1))) +
        α * β * (U (G.node (i + 1) (j + 1)) - V (G.node (i + 1) (j + 1))) := by ring
  rw [hdiff]
  exact abs_bilinearWeight_comb_le hα hβ
    (hUV _ (G.node_mem_stateDomain hi.le hj.le))
    (hUV _ (G.node_mem_stateDomain (Nat.succ_le_of_lt hi) hj.le))
    (hUV _ (G.node_mem_stateDomain hi.le (Nat.succ_le_of_lt hj)))
    (hUV _ (G.node_mem_stateDomain (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hj)))

/-- Supremum-norm non-expansivity of `bilinearInterp G` over `stateDomain G.Y_max`. -/
theorem abs_bilinearInterp_sub_le_sSup (G : UniformGrid2D) (U V : ℝ × ℝ → ℝ)
    (hBdd : BddAbove ((fun z ↦ |U z - V z|) '' stateDomain G.Y_max))
    {s : ℝ × ℝ} (hs : s ∈ stateDomain G.Y_max) :
    |bilinearInterp G U s - bilinearInterp G V s| ≤
      sSup ((fun z ↦ |U z - V z|) '' stateDomain G.Y_max) :=
  abs_bilinearInterp_sub_le G U V (fun z hz ↦ le_csSup hBdd ⟨z, hz, rfl⟩) hs

/-- Interpolation error bound `|V s - bilinearInterp G V s| ≤ K * G.maxSpacing` for any
`K`-Lipschitz function on `stateDomain G.Y_max`. -/
theorem abs_sub_bilinearInterp_le_of_lipschitz (G : UniformGrid2D) (V : ℝ × ℝ → ℝ) {K : ℝ}
    (hK : 0 ≤ K)
    (hLip : ∀ s₁ ∈ stateDomain G.Y_max, ∀ s₂ ∈ stateDomain G.Y_max,
      |V s₁ - V s₂| ≤ K * ‖s₁ - s₂‖)
    {s : ℝ × ℝ} (hs : s ∈ stateDomain G.Y_max) :
    |V s - bilinearInterp G V s| ≤ K * G.maxSpacing := by
  obtain ⟨i, j, α, β, hi, hj, hα, hβ, hβ0, hs1, hs2⟩ := exists_grid_cell_coords G hs
  have hs_eq : s = ((1 - α) * G.nodeP i + α * G.nodeP (i + 1),
      (1 - β) * G.nodeY j + β * G.nodeY (j + 1)) := Prod.ext hs1 hs2
  have hInterp := bilinearInterp_eq_on_cell G V hi hj hα hβ hβ0
  dsimp only at hInterp
  rw [← hs_eq] at hInterp
  rw [hInterp]
  have hp_step : G.nodeP (i + 1) - G.nodeP i = G.deltaP := by
    simp only [UniformGrid2D.nodeP_apply, Nat.cast_add, Nat.cast_one]; ring
  have hy_step : G.nodeY (j + 1) - G.nodeY j = G.deltaY := by
    simp only [UniformGrid2D.nodeY_apply, Nat.cast_add, Nat.cast_one]; ring
  have hp_diff0 : |s.1 - G.nodeP i| ≤ G.maxSpacing := by
    rw [show s.1 - G.nodeP i = α * G.deltaP by rw [hs1, ← hp_step]; ring,
      abs_of_nonneg (mul_nonneg hα.1 G.deltaP_pos.le)]
    exact ((mul_le_mul_of_nonneg_right hα.2 G.deltaP_pos.le).trans_eq (one_mul _)).trans
      (le_max_left _ _)
  have hp_diff1 : |s.1 - G.nodeP (i + 1)| ≤ G.maxSpacing := by
    rw [show s.1 - G.nodeP (i + 1) = -((1 - α) * G.deltaP) by rw [hs1, ← hp_step]; ring,
      abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) G.deltaP_pos.le)]
    exact ((mul_le_mul_of_nonneg_right (by linarith [hα.1]) G.deltaP_pos.le).trans_eq
      (one_mul _)).trans (le_max_left _ _)
  have hy_diff0 : |s.2 - G.nodeY j| ≤ G.maxSpacing := by
    rw [show s.2 - G.nodeY j = β * G.deltaY by rw [hs2, ← hy_step]; ring,
      abs_of_nonneg (mul_nonneg hβ.1 G.deltaY_nonneg)]
    exact ((mul_le_mul_of_nonneg_right hβ.2 G.deltaY_nonneg).trans_eq (one_mul _)).trans
      (le_max_right _ _)
  have hy_diff1 : |s.2 - G.nodeY (j + 1)| ≤ G.maxSpacing := by
    rw [show s.2 - G.nodeY (j + 1) = -((1 - β) * G.deltaY) by rw [hs2, ← hy_step]; ring,
      abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hβ.2) G.deltaY_nonneg)]
    exact ((mul_le_mul_of_nonneg_right (by linarith [hβ.1]) G.deltaY_nonneg).trans_eq
      (one_mul _)).trans (le_max_right _ _)
  have hCorner : ∀ {i' j' : ℕ}, i' ≤ G.nP → j' ≤ G.nY →
      |s.1 - G.nodeP i'| ≤ G.maxSpacing → |s.2 - G.nodeY j'| ≤ G.maxSpacing →
      |V s - V (G.node i' j')| ≤ K * G.maxSpacing := fun hi' hj' hp' hy' ↦ by
    refine (hLip s hs _ (G.node_mem_stateDomain hi' hj')).trans
      (mul_le_mul_of_nonneg_left ?_ hK)
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hp' hy'
  have hDecomp :
      V s - ((1 - α) * (1 - β) * V (G.node i j) + α * (1 - β) * V (G.node (i + 1) j) +
          (1 - α) * β * V (G.node i (j + 1)) + α * β * V (G.node (i + 1) (j + 1))) =
        (1 - α) * (1 - β) * (V s - V (G.node i j)) +
          α * (1 - β) * (V s - V (G.node (i + 1) j)) +
          (1 - α) * β * (V s - V (G.node i (j + 1))) +
          α * β * (V s - V (G.node (i + 1) (j + 1))) := by
    have hsum := bilinearWeight_sum_eq_one α β
    linear_combination V s * hsum.symm
  rw [hDecomp]
  exact abs_bilinearWeight_comb_le hα hβ
    (hCorner hi.le hj.le hp_diff0 hy_diff0)
    (hCorner (Nat.succ_le_of_lt hi) hj.le hp_diff1 hy_diff0)
    (hCorner hi.le (Nat.succ_le_of_lt hj) hp_diff0 hy_diff1)
    (hCorner (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hj) hp_diff1 hy_diff1)

/-- Approximate Bellman value function `V̂_t(s)` using `bilinearInterp G`. -/
def approxValueFun (G : UniformGrid2D) (d : DriverParams) (η : ℝ) :
    {M : ℕ} → (Fin M → ℝ) → Fin (M + 1) → (ℝ × ℝ) → ℝ
  | 0, _, _, _ => 0
  | _ + 1, lam, t, s =>
    Fin.cases
      (sInf ((fun c₀ ↦ stageCost d (lam 0) s c₀ +
        bilinearInterp G (approxValueFun G d η (Fin.tail lam) 0) (stateStep d c₀ s)) ''
        Set.Icc 0 η))
      (fun i ↦ approxValueFun G d η (Fin.tail lam) i s)
      t

lemma approxValueFun_succ_cons (G : UniformGrid2D) (d : DriverParams) (η : ℝ) {m : ℕ}
    (lam : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (s : ℝ × ℝ) :
    approxValueFun G d η lam i.succ s = approxValueFun G d η (Fin.tail lam) i s := rfl

lemma approxValueFun_zero_cons (G : UniformGrid2D) (d : DriverParams) (η : ℝ) {m : ℕ}
    (lam : Fin (m + 1) → ℝ) (s : ℝ × ℝ) :
    approxValueFun G d η lam 0 s =
      sInf ((fun c₀ ↦ stageCost d (lam 0) s c₀ +
        bilinearInterp G (approxValueFun G d η (Fin.tail lam) 0) (stateStep d c₀ s)) ''
        Set.Icc 0 η) := rfl

/-- Terminal condition `V̂_M(s) = 0` for the approximate grid Bellman value function. -/
@[simp, grind =]
theorem approxValueFun_last (G : UniformGrid2D) (d : DriverParams) (η : ℝ) {M : ℕ}
    (lam : Fin M → ℝ) (s : ℝ × ℝ) :
    approxValueFun G d η lam (Fin.last M) s = 0 := by
  induction M with
  | zero => rfl
  | succ m ih => rw [← Fin.succ_last m, approxValueFun_succ_cons]; exact ih (Fin.tail lam)

/-- One-step Bellman backward recursion for `approxValueFun`. -/
@[simp, grind =]
theorem approxValueFun_castSucc (G : UniformGrid2D) (d : DriverParams) (η : ℝ) {M : ℕ}
    (lam : Fin M → ℝ) (t : Fin M) (s : ℝ × ℝ) :
    approxValueFun G d η lam t.castSucc s =
      sInf ((fun c_t ↦ stageCost d (lam t) s c_t +
        bilinearInterp G (approxValueFun G d η lam t.succ) (stateStep d c_t s)) ''
        Set.Icc 0 η) := by
  induction M with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) t
    · rfl
    · have hcs : (j.succ).castSucc = (j.castSucc).succ := by ext; simp
      rw [hcs, approxValueFun_succ_cons, ih (Fin.tail lam) j]; rfl

/-- Continuity of `approxValueFun G d η lam t` on `ℝ × ℝ` when `0 ≤ η`. -/
theorem continuous_approxValueFun (G : UniformGrid2D) (d : DriverParams) {η : ℝ} (hη : 0 ≤ η)
    {M : ℕ} (lam : Fin M → ℝ) (t : Fin (M + 1)) :
    Continuous (approxValueFun G d η lam t) := by
  induction M with
  | zero => exact continuous_const
  | succ m ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) t
    · have hStep : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ stateStep d p.2 p.1) := by
        simp only [stateStep_apply, probStep_apply, amountStep_apply]
        have hs1 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) := continuous_fst.comp continuous_fst
        have hs2 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
        have hc : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.2) := continuous_snd
        fun_prop
      have hEq : (fun x ↦ approxValueFun G d η lam 0 x) =
          fun s ↦ sInf ((fun c ↦ stageCost d (lam 0) s c +
            bilinearInterp G (approxValueFun G d η (Fin.tail lam) 0) (stateStep d c s)) ''
            Set.Icc 0 η) := rfl
      rw [show approxValueFun G d η lam 0 = fun s ↦ sInf ((fun c ↦ stageCost d (lam 0) s c +
          bilinearInterp G (approxValueFun G d η (Fin.tail lam) 0) (stateStep d c s)) ''
          Set.Icc 0 η) from hEq]
      exact continuous_sInf_Icc hη ((continuous_stageCost d (lam 0)).add
        ((continuous_bilinearInterp G (approxValueFun G d η (Fin.tail lam) 0)).comp hStep))
    · exact ih (Fin.tail lam) i

/-- Linear-in-horizon grid discretization error bound with explicit constant
`valueLipschitzConst M G.Y_max`. -/
theorem abs_exactValueFun_sub_approxValueFun_le (G : UniformGrid2D) {d : DriverParams} {η : ℝ}
    (hd : d.IsAdmissible η G.Y_max) (hη : 0 ≤ η) {M : ℕ} (lam : Fin M → ℝ)
    (t : Fin (M + 1)) {s : ℝ × ℝ} (hs : s ∈ stateDomain G.Y_max) :
    |exactValueFun d η lam t s - approxValueFun G d η lam t s| ≤
      valueLipschitzConst M G.Y_max * ((M - t.1 : ℕ) : ℝ) * G.maxSpacing := by
  suffices hGen : ∀ (m : ℕ) (L : ℝ), ((m + 1 : ℕ) : ℝ) * (G.Y_max + 1) ≤ L →
      ∀ (lam' : Fin m → ℝ) (t' : Fin (m + 1)) {s' : ℝ × ℝ}, s' ∈ stateDomain G.Y_max →
        |exactValueFun d η lam' t' s' - approxValueFun G d η lam' t' s'| ≤
          L * ((m - t'.1 : ℕ) : ℝ) * G.maxSpacing by
    exact hGen M (valueLipschitzConst M G.Y_max) le_rfl lam t hs
  intro m
  induction m with
  | zero => intro L _ lam' t' s' _; simp [exactValueFun, approxValueFun]
  | succ k ih =>
    intro L hL lam' t' s' hs'
    have hL_nonneg : 0 ≤ L := by
      have : 0 ≤ ((k + 2 : ℕ) : ℝ) * (G.Y_max + 1) := by have := G.hY_max; positivity
      linarith
    have hL_sub : ((k + 1 : ℕ) : ℝ) * (G.Y_max + 1) ≤ L :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (k + 1))
        (by linarith [G.hY_max])).trans hL
    refine Fin.cases ?_ (fun i ↦ ?_) t'
    · rw [exactValueFun_zero_cons, approxValueFun_zero_cons]
      let Vnext := exactValueFun d η (Fin.tail lam') 0
      let VhatNext := approxValueFun G d η (Fin.tail lam') 0
      have hIH : ∀ z ∈ stateDomain G.Y_max,
          |Vnext z - VhatNext z| ≤ L * ((k : ℕ) : ℝ) * G.maxSpacing := fun z hz ↦ by
        simpa [Vnext, VhatNext] using ih L hL_sub (Fin.tail lam') 0 hz
      have hLipNext : ∀ z₁ ∈ stateDomain G.Y_max, ∀ z₂ ∈ stateDomain G.Y_max,
          |Vnext z₁ - Vnext z₂| ≤ L * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦
        (abs_exactValueFun_sub_le hd hη (Fin.tail lam') 0 hz₁ hz₂).trans
          (mul_le_mul_of_nonneg_right hL_sub (norm_nonneg _))
      have hPt : ∀ c₀ ∈ Set.Icc 0 η,
          |(stageCost d (lam' 0) s' c₀ + Vnext (stateStep d c₀ s')) -
            (stageCost d (lam' 0) s' c₀ + bilinearInterp G VhatNext (stateStep d c₀ s'))| ≤
            L * ((k + 1 : ℕ) : ℝ) * G.maxSpacing := by
        intro c₀ hc₀
        have hsNext := stateStep_mem_stateDomain hd hc₀ hs'
        have hInterpErr :=
          abs_sub_bilinearInterp_le_of_lipschitz G Vnext hL_nonneg hLipNext hsNext
        have hNonExp := abs_bilinearInterp_sub_le G Vnext VhatNext hIH hsNext
        calc |(stageCost d (lam' 0) s' c₀ + Vnext (stateStep d c₀ s')) -
              (stageCost d (lam' 0) s' c₀ + bilinearInterp G VhatNext (stateStep d c₀ s'))|
          _ = |(Vnext (stateStep d c₀ s') - bilinearInterp G Vnext (stateStep d c₀ s')) +
                (bilinearInterp G Vnext (stateStep d c₀ s') -
                  bilinearInterp G VhatNext (stateStep d c₀ s'))| := by ring_nf
          _ ≤ |Vnext (stateStep d c₀ s') - bilinearInterp G Vnext (stateStep d c₀ s')| +
                |bilinearInterp G Vnext (stateStep d c₀ s') -
                  bilinearInterp G VhatNext (stateStep d c₀ s')| := abs_add_le _ _
          _ ≤ L * G.maxSpacing + L * ((k : ℕ) : ℝ) * G.maxSpacing :=
              add_le_add hInterpErr hNonExp
          _ = L * ((k + 1 : ℕ) : ℝ) * G.maxSpacing := by push_cast; ring
      have hStepCont : Continuous (fun c₀ : ℝ ↦ stateStep d c₀ s') := by
        simp only [stateStep_apply, probStep_apply, amountStep_apply]; fun_prop
      have hContExact : Continuous (fun c₀ : ℝ ↦ stageCost d (lam' 0) s' c₀ +
          Vnext (stateStep d c₀ s')) :=
        ((continuous_stageCost d (lam' 0)).comp (continuous_const.prodMk continuous_id)).add
          ((continuous_exactValueFun d hη (Fin.tail lam') 0).comp hStepCont)
      have hContApprox : Continuous (fun c₀ : ℝ ↦ stageCost d (lam' 0) s' c₀ +
          bilinearInterp G VhatNext (stateStep d c₀ s')) :=
        ((continuous_stageCost d (lam' 0)).comp (continuous_const.prodMk continuous_id)).add
          ((continuous_bilinearInterp G VhatNext).comp hStepCont)
      have hBddE : BddBelow ((fun c₀ ↦ stageCost d (lam' 0) s' c₀ +
          Vnext (stateStep d c₀ s')) '' Set.Icc 0 η) :=
        (isCompact_Icc.image hContExact).bddBelow
      have hBddA : BddBelow ((fun c₀ ↦ stageCost d (lam' 0) s' c₀ +
          bilinearInterp G VhatNext (stateStep d c₀ s')) '' Set.Icc 0 η) :=
        (isCompact_Icc.image hContApprox).bddBelow
      obtain ⟨cA, hcA, hMinA⟩ :=
        isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hη⟩ hContApprox.continuousOn
      obtain ⟨cE, hcE, hMinE⟩ :=
        isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hη⟩ hContExact.continuousOn
      have hInfA := isMinOn_sInf_Icc_eq hη hContApprox hcA hMinA
      have hInfE := isMinOn_sInf_Icc_eq hη hContExact hcE hMinE
      have hUpper := sub_le_sub_right (csInf_le hBddE ⟨cA, hcA, rfl⟩)
        (sInf ((fun c₀ ↦ stageCost d (lam' 0) s' c₀ +
          bilinearInterp G VhatNext (stateStep d c₀ s')) '' Set.Icc 0 η))
      rw [hInfA] at hUpper
      have hLower := sub_le_sub_left (csInf_le hBddA ⟨cE, hcE, rfl⟩)
        (sInf ((fun c₀ ↦ stageCost d (lam' 0) s' c₀ +
          Vnext (stateStep d c₀ s')) '' Set.Icc 0 η))
      rw [hInfE] at hLower
      simp only [Fin.val_zero, Nat.sub_zero]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp (hPt cE hcE)).1],
        by linarith [(abs_le.mp (hPt cA hcA)).2]⟩
    · rw [exactValueFun_succ_cons, approxValueFun_succ_cons]
      have hsub : k + 1 - (i.succ : Fin (k + 2)).1 = k - i.1 := by simp [Fin.val_succ]
      simpa only [hsub] using ih L hL_sub (Fin.tail lam') i hs'

lemma bddAbove_image_abs_exact_sub_approx (G : UniformGrid2D) (d : DriverParams) {η : ℝ}
    (hη : 0 ≤ η) {M : ℕ} (lam : Fin M → ℝ) (t : Fin (M + 1)) :
    BddAbove ((fun s ↦ |exactValueFun d η lam t s - approxValueFun G d η lam t s|) ''
      stateDomain G.Y_max) :=
  ((isCompact_stateDomain G.Y_max).image
    (continuous_abs.comp ((continuous_exactValueFun d hη lam t).sub
      (continuous_approxValueFun G d hη lam t)))).bddAbove

/-- Supremum-norm linear-in-horizon discretization error bound on `stateDomain G.Y_max`. -/
theorem sSup_abs_exactValueFun_sub_approxValueFun_le (G : UniformGrid2D) {d : DriverParams}
    {η : ℝ} (hd : d.IsAdmissible η G.Y_max) (hη : 0 ≤ η) {M : ℕ} (lam : Fin M → ℝ)
    (t : Fin (M + 1)) :
    sSup ((fun s ↦ |exactValueFun d η lam t s - approxValueFun G d η lam t s|) ''
      stateDomain G.Y_max) ≤
      valueLipschitzConst M G.Y_max * ((M - t.1 : ℕ) : ℝ) * G.maxSpacing := by
  refine csSup_le ((nonempty_stateDomain G.hY_max).image _) ?_
  rintro _ ⟨s, hs, rfl⟩; exact abs_exactValueFun_sub_approxValueFun_le G hd hη lam t hs

/-- Existential linear-in-horizon discretization error bound across arbitrary uniform grids `G`
on `stateDomain Y_max`. -/
theorem exists_pos_discretization_error_bound {d : DriverParams} {η Y_max : ℝ}
    (hd : d.IsAdmissible η Y_max) (hη : 0 ≤ η) (M : ℕ) :
    ∃ L_v > 0, ∀ (G : UniformGrid2D), G.Y_max = Y_max →
      ∀ (lam : Fin M → ℝ) (t : Fin (M + 1)),
        (∀ s ∈ stateDomain G.Y_max,
          |exactValueFun d η lam t s - approxValueFun G d η lam t s| ≤
            L_v * ((M - t.1 : ℕ) : ℝ) * G.maxSpacing) ∧
        sSup ((fun s ↦ |exactValueFun d η lam t s - approxValueFun G d η lam t s|) ''
          stateDomain G.Y_max) ≤ L_v * ((M - t.1 : ℕ) : ℝ) * G.maxSpacing := by
  refine ⟨valueLipschitzConst M Y_max, valueLipschitzConst_pos M hd.amountMax_nonneg, ?_⟩
  intro G hGY lam t
  have hdG : d.IsAdmissible η G.Y_max := hGY.symm ▸ hd
  rw [← hGY]
  exact ⟨fun s hs ↦ abs_exactValueFun_sub_approxValueFun_le G hdG hη lam t hs,
    sSup_abs_exactValueFun_sub_approxValueFun_le G hdG hη lam t⟩

/-! ### Sharpness Counterexamples Without `β * η ≤ θ` -/

/-- Counterexample driver satisfying all baseline bounds (`B = 1`, `P = 0`, `Y = 1000`, `β^p = 1`,
`θ^p = 1/4`) while violating `β^p * η ≤ θ^p` at `η = 1/2`. -/
private def prop1CexDriver : DriverParams where
  basePremium := 1; baselineProb := 0; baselineAmount := 1000
  betaProb := 1; betaAmount := 0; thetaProb := 1 / 4; thetaAmount := 1

/-- Without `β * η ≤ θ`, `stateStep` exits `[0, 1] × [0, Y_max]`. -/
theorem prop1CexDriver_exit_stateDomain :
    ∃ (d : DriverParams) (η Y_max c : ℝ) (s : ℝ × ℝ),
      0 ≤ d.basePremium ∧ d.baselineProb ∈ Set.Icc 0 1 ∧
      d.baselineAmount ∈ Set.Icc 0 Y_max ∧ 0 ≤ d.betaProb ∧ 0 ≤ d.betaAmount ∧
      d.thetaProb ∈ Set.Ioc 0 1 ∧ d.thetaAmount ∈ Set.Ioc 0 1 ∧
      0 ≤ η ∧ η < 1 ∧ c ∈ Set.Icc 0 η ∧ s ∈ stateDomain Y_max ∧
      stateStep d c s ∉ stateDomain Y_max := by
  refine ⟨prop1CexDriver, 1 / 2, 1000, 1 / 2, (1, 1000), ?_⟩
  refine ⟨by norm_num [prop1CexDriver], by norm_num [prop1CexDriver],
    by norm_num [prop1CexDriver], by norm_num [prop1CexDriver], by norm_num [prop1CexDriver],
    by norm_num [prop1CexDriver], by norm_num [prop1CexDriver], by norm_num, by norm_num,
    by norm_num, by rw [mem_stateDomain]; norm_num, ?_⟩
  rw [mem_stateDomain, not_and_or]; left
  simp only [stateStep_fst, probStep_apply, prop1CexDriver, Set.mem_Icc, not_and_or]; left
  norm_num

/-- Without `β * η ≤ θ`, `stateStep` can have Lipschitz constant strictly greater than `1`. -/
theorem prop1Cex_lipschitz_gt_one :
    ∃ (d : DriverParams) (η Y_max c : ℝ) (s₁ s₂ : ℝ × ℝ),
      0 ≤ d.basePremium ∧ d.baselineProb ∈ Set.Icc 0 1 ∧
      d.baselineAmount ∈ Set.Icc 0 Y_max ∧ 0 ≤ d.betaProb ∧ 0 ≤ d.betaAmount ∧
      d.thetaProb ∈ Set.Ioc 0 1 ∧ d.thetaAmount ∈ Set.Ioc 0 1 ∧
      0 ≤ η ∧ η < 1 ∧ c ∈ Set.Icc 0 η ∧
      s₁ ∈ stateDomain Y_max ∧ s₂ ∈ stateDomain Y_max ∧
      ‖s₁ - s₂‖ < ‖stateStep d c s₁ - stateStep d c s₂‖ := by
  let d : DriverParams :=
    { basePremium := 1, baselineProb := 0, baselineAmount := 1000
      betaProb := 2, betaAmount := 0, thetaProb := 1 / 4, thetaAmount := 1 }
  refine ⟨d, 3 / 4, 1000, 3 / 4, (1, 1000), (0, 1000),
    by norm_num [d], by norm_num [d], by norm_num [d], by norm_num [d], by norm_num [d],
    by norm_num [d], by norm_num [d], by norm_num, by norm_num, by norm_num,
    by rw [mem_stateDomain]; norm_num, by rw [mem_stateDomain]; norm_num, ?_⟩
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, stateStep_fst, stateStep_snd, probStep_apply,
    amountStep_apply, d, Real.norm_eq_abs]
  norm_num

private lemma prop1Cex_stageCost_eval (s : ℝ × ℝ) (c : ℝ) :
    stageCost prop1CexDriver 0 s c = c + (1 / 4 - c) * s.1 * s.2 := by
  simp only [stageCost_apply, stateStep_fst, stateStep_snd, probStep_apply, amountStep_apply,
    prop1CexDriver]
  ring

private lemma prop1Cex_exactValueFun_stage1_le :
    exactValueFun prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ) (0 : Fin 2).succ
      (stateStep prop1CexDriver (1 / 2) (1, 1000)) ≤ -62.5 := by
  have hs1 : stateStep prop1CexDriver (1 / 2) (1, 1000) = (-1 / 4, 1000) := by
    ext <;> simp [stateStep_apply, probStep_apply, amountStep_apply, prop1CexDriver]
    norm_num
  have hTailZero : Fin.tail (0 : Fin 2 → ℝ) = 0 := by ext i; rfl
  have hcs : ((0 : Fin 1).castSucc) = (0 : Fin 2) := rfl
  rw [hs1, exactValueFun_succ_cons, hTailZero, ← hcs, exactValueFun_castSucc]
  have hCont : Continuous (fun c : ℝ ↦ stageCost prop1CexDriver ((0 : Fin 1 → ℝ) 0)
      (-1 / 4, 1000) c + exactValueFun prop1CexDriver (1 / 2) (0 : Fin 1 → ℝ)
      (0 : Fin 1).succ (stateStep prop1CexDriver c (-1 / 4, 1000))) := by
    have hLast : ∀ c : ℝ, exactValueFun prop1CexDriver (1 / 2) (0 : Fin 1 → ℝ) (0 : Fin 1).succ
        (stateStep prop1CexDriver c (-1 / 4, 1000)) = 0 := fun c ↦ by
      rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, exactValueFun_last]
    simp only [hLast, add_zero]
    exact (continuous_stageCost prop1CexDriver 0).comp (continuous_const.prodMk continuous_id)
  have hBdd : BddBelow ((fun c : ℝ ↦ stageCost prop1CexDriver ((0 : Fin 1 → ℝ) 0)
      (-1 / 4, 1000) c + exactValueFun prop1CexDriver (1 / 2) (0 : Fin 1 → ℝ)
      (0 : Fin 1).succ (stateStep prop1CexDriver c (-1 / 4, 1000))) '' Set.Icc 0 (1 / 2)) :=
    (isCompact_Icc.image hCont).bddBelow
  refine (csInf_le hBdd ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩).trans_eq ?_
  dsimp only
  rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, exactValueFun_last, add_zero]
  simp only [Pi.zero_apply, prop1Cex_stageCost_eval]
  norm_num

private lemma prop1Cex_approxValueFun_stage1_ge (G : UniformGrid2D) (hGY : G.Y_max ≤ 1000)
    {s : ℝ × ℝ} (hs : s ∈ stateDomain G.Y_max) :
    -250 ≤ approxValueFun G prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ) (0 : Fin 2).succ s := by
  have hTailZero : Fin.tail (0 : Fin 2 → ℝ) = 0 := by ext i; rfl
  have hcs : ((0 : Fin 1).castSucc) = (0 : Fin 2) := rfl
  rw [approxValueFun_succ_cons, hTailZero, ← hcs, approxValueFun_castSucc]
  refine le_csInf (Set.Nonempty.image _ ⟨0, le_rfl, by norm_num⟩) ?_
  rintro _ ⟨c, hc, rfl⟩
  dsimp only
  have hLastFun : approxValueFun G prop1CexDriver (1 / 2) (0 : Fin 1 → ℝ) (0 : Fin 1).succ =
      fun _ ↦ 0 := funext fun z ↦ by
    rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, approxValueFun_last]
  rw [hLastFun,
    show bilinearInterp G (fun _ ↦ (0 : ℝ)) (stateStep prop1CexDriver c s) = 0 by
      simp [bilinearInterp],
    add_zero, Pi.zero_apply, prop1Cex_stageCost_eval]
  have hp0 : 0 ≤ s.1 := hs.1.1
  have hp1 : s.1 ≤ 1 := hs.1.2
  have hy0 : 0 ≤ s.2 := hs.2.1
  have hy1 : s.2 ≤ 1000 := hs.2.2.trans hGY
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c ≤ 1 / 2 := hc.2
  nlinarith [mul_nonneg hp0 hy0, mul_nonneg (sub_nonneg.mpr hp1) hy0,
    mul_nonneg hp0 (sub_nonneg.mpr hy1)]

private lemma prop1Cex_bilinearInterp_stage1_ge (G : UniformGrid2D) (hGY : G.Y_max ≤ 1000)
    (s : ℝ × ℝ) :
    -250 ≤ bilinearInterp G (approxValueFun G prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ)
      (0 : Fin 2).succ) s := by
  unfold bilinearInterp
  have hSum1 : ∀ n (x : ℝ), ∑ i ∈ Finset.range (n + 1), hatBasis i x ≤ 1 := by
    intro n x
    by_cases hx0 : x ≤ 0
    · have hzero : ∀ i ∈ Finset.range (n + 1), i ≠ 0 → hatBasis i x = 0 := fun i _ hi ↦ by
        apply hatBasis_eq_zero_of_add_one_le
        have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
        linarith
      rw [Finset.sum_eq_single 0 (fun i hi hne ↦ hzero i hi hne)
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h)]
      unfold hatBasis; simp only [Nat.cast_zero, sub_zero, abs_of_nonpos hx0]
      exact max_le (by norm_num) (by linarith)
    · push Not at hx0
      by_cases hxn : (n : ℝ) ≤ x
      · have hzero : ∀ i ∈ Finset.range (n + 1), i ≠ n → hatBasis i x = 0 := fun i hi hin ↦ by
          have hilt : i < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hin
          apply hatBasis_eq_zero_of_le_sub_one
          have : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hilt
          push_cast at this; linarith
        rw [Finset.sum_eq_single n (fun i hi hne ↦ hzero i hi hne)
          (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h)]
        unfold hatBasis; rw [abs_of_nonneg (sub_nonneg.mpr hxn)]
        exact max_le (by norm_num) (by linarith)
      · push Not at hxn
        have hn_pos : 0 < n := by
          rcases Nat.eq_zero_or_pos n with rfl | hpos
          · exfalso; simp only [Nat.cast_zero] at hx0 hxn; linarith
          · exact hpos
        obtain ⟨k, hk, hk0, hk1⟩ := exists_cell_of_mem_Icc hn_pos ⟨hx0.le, hxn.le⟩
        have hEqMul : (∑ i ∈ Finset.range (n + 1), hatBasis i x) =
            ∑ i ∈ Finset.range (n + 1), hatBasis i x * (1 : ℝ) := by
          simp only [mul_one]
        rw [hEqMul, sum_hatBasis_cell hk hk0 hk1 (fun _ ↦ (1 : ℝ))]; ring_nf; rfl
  have hHat_nn : ∀ i t, 0 ≤ hatBasis i t := fun _ _ ↦ le_max_left 0 _
  have hSumP : ∑ i ∈ Finset.range (G.nP + 1), hatBasis i (G.normCoordP s.1) ≤ 1 :=
    hSum1 G.nP (G.normCoordP s.1)
  have hSumY : ∑ j ∈ Finset.range (G.nY + 1), hatBasis j (G.normCoordY s.2) ≤ 1 :=
    hSum1 G.nY (G.normCoordY s.2)
  have hProdSum :
      ∑ i ∈ Finset.range (G.nP + 1), ∑ j ∈ Finset.range (G.nY + 1),
        hatBasis i (G.normCoordP s.1) * hatBasis j (G.normCoordY s.2) ≤ 1 := by
    calc ∑ i ∈ Finset.range (G.nP + 1), ∑ j ∈ Finset.range (G.nY + 1),
          hatBasis i (G.normCoordP s.1) * hatBasis j (G.normCoordY s.2)
      _ = (∑ i ∈ Finset.range (G.nP + 1), hatBasis i (G.normCoordP s.1)) *
            (∑ j ∈ Finset.range (G.nY + 1), hatBasis j (G.normCoordY s.2)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
      _ ≤ 1 * 1 := mul_le_mul hSumP hSumY
          (Finset.sum_nonneg fun j _ ↦ hHat_nn j _) zero_le_one
      _ = 1 := one_mul 1
  calc (-250 : ℝ)
    _ ≤ (-250 : ℝ) * ∑ i ∈ Finset.range (G.nP + 1), ∑ j ∈ Finset.range (G.nY + 1),
          hatBasis i (G.normCoordP s.1) * hatBasis j (G.normCoordY s.2) := by
        nlinarith [hProdSum]
    _ = ∑ i ∈ Finset.range (G.nP + 1), ∑ j ∈ Finset.range (G.nY + 1),
          hatBasis i (G.normCoordP s.1) * hatBasis j (G.normCoordY s.2) * (-250) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (G.nP + 1), ∑ j ∈ Finset.range (G.nY + 1),
          hatBasis i (G.normCoordP s.1) * hatBasis j (G.normCoordY s.2) *
            approxValueFun G prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ) (0 : Fin 2).succ
              (G.node i j) := by
        refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
        have hi' : i ≤ G.nP := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hj' : j ≤ G.nY := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact mul_le_mul_of_nonneg_left
          (prop1Cex_approxValueFun_stage1_ge G hGY (G.node_mem_stateDomain hi' hj'))
          (mul_nonneg (hHat_nn i _) (hHat_nn j _))

private lemma prop1Cex_bilinearInterp_stage1_nonneg_of_fst_nonpos (G : UniformGrid2D)
    {s : ℝ × ℝ} (hs1 : s.1 ≤ 0) :
    0 ≤ bilinearInterp G (approxValueFun G prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ)
      (0 : Fin 2).succ) s := by
  have hNormP0 : G.normCoordP s.1 = 0 := by
    unfold UniformGrid2D.normCoordP
    have hnP : (0 : ℝ) ≤ G.nP := Nat.cast_nonneg _
    have hmul : s.1 * (G.nP : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs1 hnP
    rw [min_eq_right (hmul.trans hnP), max_eq_left hmul]
  have hNode0 : ∀ j ≤ G.nY, 0 ≤ approxValueFun G prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ)
      (0 : Fin 2).succ (G.node 0 j) := by
    intro j hj
    have hTailZero : Fin.tail (0 : Fin 2 → ℝ) = 0 := by ext i; rfl
    have hcs : ((0 : Fin 1).castSucc) = (0 : Fin 2) := rfl
    rw [approxValueFun_succ_cons, hTailZero, ← hcs, approxValueFun_castSucc]
    refine le_csInf (Set.Nonempty.image _ ⟨0, le_rfl, by norm_num⟩) ?_
    rintro _ ⟨c, hc, rfl⟩
    dsimp only
    have hLastFun : approxValueFun G prop1CexDriver (1 / 2) (0 : Fin 1 → ℝ) (0 : Fin 1).succ =
        fun _ ↦ 0 := funext fun z ↦ by
      rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, approxValueFun_last]
    rw [hLastFun, show bilinearInterp G (fun _ ↦ (0 : ℝ))
        (stateStep prop1CexDriver c (G.node 0 j)) = 0 by simp [bilinearInterp],
      add_zero, Pi.zero_apply, prop1Cex_stageCost_eval]
    have hNodeP0 : (G.node 0 j).1 = 0 := by
      simp [UniformGrid2D.node_apply, UniformGrid2D.nodeP_apply]
    rw [hNodeP0]; linarith [hc.1]
  unfold bilinearInterp
  rw [hNormP0, Finset.sum_eq_single 0]
  · refine Finset.sum_nonneg fun j hj ↦ ?_
    have hj' : j ≤ G.nY := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h0 : hatBasis 0 (0 : ℝ) = 1 := by simpa using hatBasis_nat 0 0
    rw [h0, one_mul]
    exact mul_nonneg (le_max_left 0 _) (hNode0 j hj')
  · intro i _ hi0
    have h0 : hatBasis i ((0 : ℕ) : ℝ) = 0 := by
      rw [hatBasis_nat, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi0]
    rw [Nat.cast_zero] at h0
    simp [h0]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ G.nP)) h

/-- Without `β * η ≤ θ`, no constant `L_v` independent of `G` bounds the discretization error
linearly in `G.maxSpacing` across all uniform grids on `[0, 1] × [0, 1000]`. -/
theorem not_exists_discretization_error_bound_without_invariance :
    ∃ (d : DriverParams) (η Y_max : ℝ) (M : ℕ),
      0 ≤ d.basePremium ∧ d.baselineProb ∈ Set.Icc 0 1 ∧
      d.baselineAmount ∈ Set.Icc 0 Y_max ∧ 0 ≤ d.betaProb ∧ 0 ≤ d.betaAmount ∧
      d.thetaProb ∈ Set.Ioc 0 1 ∧ d.thetaAmount ∈ Set.Ioc 0 1 ∧
      0 ≤ η ∧ η < 1 ∧
      ¬ ∃ L_v > 0, ∀ (G : UniformGrid2D), G.Y_max = Y_max →
        ∀ (lam : Fin M → ℝ) (t : Fin (M + 1)) (s : ℝ × ℝ), s ∈ stateDomain G.Y_max →
          |exactValueFun d η lam t s - approxValueFun G d η lam t s| ≤
            L_v * ((M - t.1 : ℕ) : ℝ) * G.maxSpacing := by
  refine ⟨prop1CexDriver, 1 / 2, 1000, 2,
    by norm_num [prop1CexDriver], by norm_num [prop1CexDriver], by norm_num [prop1CexDriver],
    by norm_num [prop1CexDriver], by norm_num [prop1CexDriver], by norm_num [prop1CexDriver],
    by norm_num [prop1CexDriver], by norm_num, by norm_num, ?_⟩
  rintro ⟨L_v, hLv_pos, hBound⟩
  let n : ℕ := Nat.ceil (40 * L_v) + 1
  let G : UniformGrid2D :=
    { nP := n, nY := n, Y_max := 1000, hnP := Nat.succ_pos _, hnY := Nat.succ_pos _,
      hY_max := by norm_num }
  have hSpec := hBound G rfl (0 : Fin 2 → ℝ) 0 (1, 1000) (by rw [mem_stateDomain]; norm_num [G])
  have hcs : ((0 : Fin 2).castSucc) = (0 : Fin 3) := rfl
  have hExact_ub : exactValueFun prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ) 0 (1, 1000) ≤ -312 := by
    rw [← hcs, exactValueFun_castSucc]
    have hCont : Continuous (fun c : ℝ ↦ stageCost prop1CexDriver ((0 : Fin 2 → ℝ) 0) (1, 1000) c +
        exactValueFun prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ) (0 : Fin 2).succ
          (stateStep prop1CexDriver c (1, 1000))) := by
      have hStep : Continuous (fun c : ℝ ↦ stateStep prop1CexDriver c (1, 1000)) := by
        simp only [stateStep_apply, probStep_apply, amountStep_apply]; fun_prop
      exact ((continuous_stageCost prop1CexDriver 0).comp
        (continuous_const.prodMk continuous_id)).add
        ((continuous_exactValueFun prop1CexDriver (by norm_num) (0 : Fin 2 → ℝ)
          (0 : Fin 2).succ).comp hStep)
    have hBdd : BddBelow ((fun c : ℝ ↦ stageCost prop1CexDriver ((0 : Fin 2 → ℝ) 0) (1, 1000) c +
        exactValueFun prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ) (0 : Fin 2).succ
          (stateStep prop1CexDriver c (1, 1000))) '' Set.Icc 0 (1 / 2)) :=
      (isCompact_Icc.image hCont).bddBelow
    refine (csInf_le hBdd ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩).trans ?_
    dsimp only
    have hStage : stageCost prop1CexDriver ((0 : Fin 2 → ℝ) 0) (1, 1000) (1 / 2) = -249.5 := by
      simp only [Pi.zero_apply, prop1Cex_stageCost_eval]; norm_num
    linarith [prop1Cex_exactValueFun_stage1_le]
  have hApprox_lb : -249.75 ≤
      approxValueFun G prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ) 0 (1, 1000) := by
    rw [← hcs, approxValueFun_castSucc]
    refine le_csInf (Set.Nonempty.image _ ⟨0, le_rfl, by norm_num⟩) ?_
    rintro _ ⟨c, hc, rfl⟩
    dsimp only
    have hSt : stageCost prop1CexDriver ((0 : Fin 2 → ℝ) 0) (1, 1000) c = 250 - 999 * c := by
      simp only [Pi.zero_apply, prop1Cex_stageCost_eval]; ring
    rw [hSt]
    by_cases hc14 : c ≤ 1 / 4
    · have hBi := prop1Cex_bilinearInterp_stage1_ge G (by norm_num [G])
        (stateStep prop1CexDriver c (1, 1000))
      linarith
    · push Not at hc14
      have hf1 : (stateStep prop1CexDriver c (1, 1000)).1 ≤ 0 := by
        simp only [stateStep_fst, probStep_apply, prop1CexDriver]; linarith
      have hBi0 := prop1Cex_bilinearInterp_stage1_nonneg_of_fst_nonpos G hf1
      have hc2 : c ≤ 1 / 2 := hc.2
      linarith
  have hGap : 62.25 ≤
      |exactValueFun prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ) 0 (1, 1000) -
        approxValueFun G prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ) 0 (1, 1000)| := by
    have hDiff : (62.25 : ℝ) ≤
        -(exactValueFun prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ) 0 (1, 1000) -
          approxValueFun G prop1CexDriver (1 / 2) (0 : Fin 2 → ℝ) 0 (1, 1000)) := by linarith
    exact hDiff.trans (neg_le_abs _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hSp : G.maxSpacing ≤ 1000 / (n : ℝ) := by
    rw [UniformGrid2D.maxSpacing_def, UniformGrid2D.deltaP_def, UniformGrid2D.deltaY_def]
    exact max_le (div_le_div_of_nonneg_right (by norm_num [G]) hn_pos.le)
      (by simp only [G, le_refl])
  have h40Lv : 40 * L_v < (n : ℝ) :=
    (Nat.le_ceil (40 * L_v)).trans_lt (by push_cast [n]; linarith)
  have hSmall : L_v * (((2 - (0 : Fin 3).1 : ℕ) : ℝ)) * G.maxSpacing < 50 := by
    have hMul : L_v * 2 * (1000 / (n : ℝ)) < 50 := by
      rw [mul_div_assoc', div_lt_iff₀ hn_pos]; nlinarith
    calc L_v * (((2 - (0 : Fin 3).1 : ℕ) : ℝ)) * G.maxSpacing
      _ = L_v * 2 * G.maxSpacing := by norm_num
      _ ≤ L_v * 2 * (1000 / (n : ℝ)) := by gcongr
      _ < 50 := hMul
  linarith [hGap, hSpec, hSmall]

/-! ### Non-Vacuity Benchmark Witness -/

/-- Benchmark admissible driver parameters (`B = 800`, `P = 1/20`, `Y = 500`, `θ = 1/2`). -/
def benchmarkDriverParams : DriverParams where
  basePremium := 800
  baselineProb := 1 / 20
  baselineAmount := 500
  betaProb := 1 / 5
  betaAmount := 1 / 5
  thetaProb := 1 / 2
  thetaAmount := 1 / 2

/-- Benchmark `20 × 20` uniform Cartesian grid on `[0, 1] × [0, 1000]`. -/
def benchmarkGrid : UniformGrid2D where
  nP := 20
  nY := 20
  Y_max := 1000
  hnP := by decide
  hnY := by decide
  hY_max := by norm_num

/-- Non-vacuity witness verifying `IsAdmissible` and the linear discretization error bound on
`benchmarkDriverParams` and `benchmarkGrid`. -/
theorem benchmarkDriverParams_admissible_and_error_bound :
    benchmarkDriverParams.IsAdmissible (1 / 5) benchmarkGrid.Y_max ∧
      (1 / 10, (400 : ℝ)) ∈ stateDomain benchmarkGrid.Y_max ∧
      0 < benchmarkGrid.maxSpacing ∧
      ∀ (lam : Fin 2 → ℝ) (t : Fin 3),
        |exactValueFun benchmarkDriverParams (1 / 5) lam t (1 / 10, 400) -
          approxValueFun benchmarkGrid benchmarkDriverParams (1 / 5) lam t (1 / 10, 400)| ≤
          valueLipschitzConst 2 benchmarkGrid.Y_max *
            ((2 - t.1 : ℕ) : ℝ) * benchmarkGrid.maxSpacing := by
  have hd : benchmarkDriverParams.IsAdmissible (1 / 5) benchmarkGrid.Y_max := by
    rw [DriverParams.isAdmissible_iff]; norm_num [benchmarkDriverParams, benchmarkGrid]
  have hs : ((1 / 10 : ℝ), (400 : ℝ)) ∈ stateDomain benchmarkGrid.Y_max := by
    rw [mem_stateDomain]; norm_num [benchmarkGrid]
  refine ⟨hd, hs, benchmarkGrid.maxSpacing_pos, fun lam t ↦ ?_⟩
  exact abs_exactValueFun_sub_approxValueFun_le benchmarkGrid hd (by norm_num) lam t hs

end Papers.arxiv_2605_06954

end
