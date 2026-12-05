module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam
   Ho-Nguyen, "Auto-Conditioned Frank-Wolfe Algorithms", arXiv:2605.15512,
   https://arxiv.org/abs/2605.15512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_15512.Framework

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# General Convergence Guarantees (Nonconvex and Convex)

Baseline convergence theory for Algorithm 1 (`\label{alg:ac-fw}`) common to all admissible
direction-finding subroutines from Section 3 (`\label{sec:convergence}`) of
*Auto-Conditioned Frank-Wolfe Algorithms* (`arXiv:2605.15512`):

- Controlled subsequence `goodSigSet` (`\mathcal{G} \cap \mathcal{I}_\eta`) and increasing index
  enumeration `goodSigIndex` (`h_t` in `unified.tex:879`).
- First-order nonstationarity identities over `\mathrm{conv}(\mathcal{A})` and symmetric
  `\mathrm{lin}(\mathcal{A})` (`unified.tex:767-792`).
- Nonconvex minimum-stationarity bound `acFw_nonconvex_stationarity` (`\label{thm:nonconvex}`),
  asymptotic stationarity `acFw_min_stationarity_tendsto_zero`, and `O(1/\sqrt{t})` rate bounds
  `acFw_nonconvex_rate_of_linear_good` and `acFw_nonconvex_isBigO_of_linear_good`
  (`\label{cor:nonconvex}`).
- Subsequence-to-full-sequence translation `goodSigIndex_le_of_ncard_ge`
  (`\label{lem:conv:translate}`), sublinear `O(1/t)` subsequence convergence
  `acFw_convex_subseq_rate` (`\label{thm:convex}`), and generic full-sequence rate inheritance
  `acFw_convex_full_sequence` (`\label{cor:convex-full-sequence}`).

## Main declarations

- `Papers.«arxiv-2605.15512».goodSigSet`, `Papers.«arxiv-2605.15512».goodSigIndex`: good
  significant-descent index set `\mathcal{G} \cap \mathcal{I}_\eta` and its ordered enumeration.
- `Papers.«arxiv-2605.15512».acFw_nonconvex_stationarity`,
  `Papers.«arxiv-2605.15512».acFw_nonconvex_stationarity_max`: `\label{thm:nonconvex}`.
- `Papers.«arxiv-2605.15512».acFw_min_stationarity_tendsto_zero`,
  `Papers.«arxiv-2605.15512».acFw_nonconvex_rate_of_linear_good`,
  `Papers.«arxiv-2605.15512».acFw_nonconvex_isBigO_of_linear_good`: `\label{cor:nonconvex}`.
- `Papers.«arxiv-2605.15512».goodSigIndex_le_of_ncard_ge`: `\label{lem:conv:translate}`.
- `Papers.«arxiv-2605.15512».acFw_convex_subseq_rate_of_gap`,
  `Papers.«arxiv-2605.15512».acFw_convex_subseq_rate`: `\label{thm:convex}`.
- `Papers.«arxiv-2605.15512».acFw_convex_full_sequence`,
  `Papers.«arxiv-2605.15512».acFw_convex_full_sequence_sublinear`:
  `\label{cor:convex-full-sequence}`.

## Source correspondence

- `unified.tex` (`arXiv:2605.15512`): `\label{sec:convergence}`, `\label{thm:nonconvex}`,
  `\label{cor:nonconvex}`, `\label{sec:convex-convergence}`, `\label{ass:convex-functions}`,
  `\label{lem:conv:translate}`, `\label{thm:convex}`, `\label{cor:convex-full-sequence}`
  (`unified.tex:760-1028`).

## Formalization notes

In Corollary 1 (`\label{cor:nonconvex}`, `unified.tex:860-865`), Condition 2 (`\label{cond:sub}`)
alone requires only that `\mathcal{G}` be infinite without bounding how fast
`|\mathcal{G} \cap \mathcal{I}_\eta \cap [t]|` grows, which yields asymptotic convergence
`\min_{k \in [t]} \nabla f(x_k)^\top d_k \to 0` (`acFw_min_stationarity_tendsto_zero`) rather than
an unconditional `O(1/\sqrt{t})` rate. Including the linear growth condition
`|\mathcal{G} \cap \mathcal{I}_\eta \cap [t]| \ge a t - b` (`a > 0`, `b \ge 0`) cited in the
preceding prose (`unified.tex:858`, and made explicit in `\label{cor:convex-full-sequence}`)
recovers the claimed `O(1/\sqrt{t})` guarantee (`acFw_nonconvex_rate_of_linear_good`,
`acFw_nonconvex_isBigO_of_linear_good`).
-/

public section

namespace Papers.arxiv_2605_15512

open Filter Set Topology
open scoped Asymptotics RealInnerProductSpace

section GoodSignificantSubsequence

variable {E St : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Intersection `\mathcal{G} \cap \mathcal{I}_\eta` of good iterations and significant-descent
iterations (`unified.tex:795`, `unified.tex:879`). -/
def goodSigSet (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ η : ℝ) : Set ℕ :=
  goodIterSet f gradf rSeq sub lmo x₀ L₀ ∩ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η

theorem goodSigSet_def (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ η : ℝ) :
    goodSigSet f gradf rSeq sub lmo x₀ L₀ η =
      goodIterSet f gradf rSeq sub lmo x₀ L₀ ∩ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η := by
  simp [goodSigSet]

@[simp]
theorem mem_goodSigSet_iff {f : E → ℝ} {gradf : E → E} {rSeq : ℕ → ℝ}
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ η : ℝ} {t : ℕ} :
    t ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η ↔
      t ∈ goodIterSet f gradf rSeq sub lmo x₀ L₀ ∧
        t ∈ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η := by
  simp [goodSigSet]

/-- Ordered enumeration `h_q` (`0`-indexed `Nat.nth`) of `\mathcal{G} \cap \mathcal{I}_\eta`
(`unified.tex:879`). -/
noncomputable def goodSigIndex (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ η : ℝ) (q : ℕ) : ℕ :=
  Nat.nth (· ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η) q

theorem goodSigIndex_def (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ η : ℝ) (q : ℕ) :
    goodSigIndex f gradf rSeq sub lmo x₀ L₀ η q =
      Nat.nth (· ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η) q := by
  simp [goodSigIndex]

/-- Whenever `\mathcal{G}` is infinite and `\mathcal{I}_\eta^c` is finite (`\label{lemma:index}`),
`\mathcal{G} \cap \mathcal{I}_\eta` is infinite. -/
theorem goodSigSet_infinite {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ}
    (hη : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    (hG : (goodIterSet f gradf rSeq sub lmo x₀ L₀).Infinite) :
    (goodSigSet f gradf rSeq sub lmo x₀ L₀ η).Infinite := by
  obtain ⟨hr_bounds, r, hr_mem, hprod⟩ := isAdmissibleDamping_iff.mp hdamp
  have hfin := compl_sigDescentSet_finite hsmooth ⟨hr_bounds, hr_mem, hprod⟩ sub lmo x₀ hη
    hL₀_pos hL₀_le
  refine (hG.sdiff hfin).mono fun k hk ↦ ?_
  rw [mem_goodSigSet_iff]
  exact ⟨hk.1, Set.notMem_compl_iff.mp hk.2⟩

/-- When `goodSigSet` is infinite, `goodSigIndex` is strictly increasing. -/
theorem goodSigIndex_strictMono {f : E → ℝ} {gradf : E → E} {rSeq : ℕ → ℝ}
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ η : ℝ}
    (hinf : (goodSigSet f gradf rSeq sub lmo x₀ L₀ η).Infinite) :
    StrictMono (goodSigIndex f gradf rSeq sub lmo x₀ L₀ η) := by
  intro a b hab
  rw [goodSigIndex_def, goodSigIndex_def]
  exact Nat.nth_strictMono hinf hab

/-- When `goodSigSet` is infinite, every `goodSigIndex ... q` belongs to `goodSigSet`. -/
theorem goodSigIndex_mem {f : E → ℝ} {gradf : E → E} {rSeq : ℕ → ℝ}
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ η : ℝ}
    (hinf : (goodSigSet f gradf rSeq sub lmo x₀ L₀ η).Infinite) (q : ℕ) :
    goodSigIndex f gradf rSeq sub lmo x₀ L₀ η q ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η := by
  rw [goodSigIndex_def]
  exact Nat.nth_mem_of_infinite hinf q

/-- When `goodSigSet` is infinite, `q ≤ goodSigIndex ... q` for all `q`. -/
theorem le_goodSigIndex {f : E → ℝ} {gradf : E → E} {rSeq : ℕ → ℝ}
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ η : ℝ}
    (hinf : (goodSigSet f gradf rSeq sub lmo x₀ L₀ η).Infinite) (q : ℕ) :
    q ≤ goodSigIndex f gradf rSeq sub lmo x₀ L₀ η q :=
  (goodSigIndex_strictMono hinf).id_le q

private lemma goodSigSet_inter_Iic_eq_filter (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ η : ℝ)
    [DecidablePred (· ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η)] (t : ℕ) :
    goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t =
      (((Finset.range (t + 1)).filter (· ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η) :
        Finset ℕ) : Set ℕ) := by
  ext k
  simp only [Set.mem_inter_iff, Set.mem_Iic, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, and_comm]

private lemma ncard_goodSigSet_inter_Iic_eq_count (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ η : ℝ)
    [DecidablePred (· ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η)] (t : ℕ) :
    (goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t).ncard =
      Nat.count (· ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η) (t + 1) := by
  rw [goodSigSet_inter_Iic_eq_filter, Set.ncard_coe_finset, Nat.count_eq_card_filter_range]

end GoodSignificantSubsequence

section NonconvexConvergence

variable {E St : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Over `convexHull ℝ A`, an LMO minimizer `v` of `⟪gradf x, ·⟫` on `A` maximizes the Frank-Wolfe
gap functional `u ↦ ⟪gradf x, x - u⟫` on `A` (`unified.tex:776-777`). -/
theorem lmo_isMaxOn_inner_sub {A : Set E} {gradf : E → E} {x v : E}
    (hmin : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v) :
    IsMaxOn (fun u ↦ ⟪gradf x, x - u⟫) A v := fun u hu ↦ by
  have h : ⟪gradf x, v⟫ ≤ ⟪gradf x, u⟫ := hmin hu
  change ⟪gradf x, x - u⟫ ≤ ⟪gradf x, x - v⟫
  rw [inner_sub_right, inner_sub_right]
  linarith

/-- Under dictionary symmetry (`∀ a ∈ A, -a ∈ A`), if `v ∈ A` minimizes `⟪gradf x, ·⟫` over `A`,
then `-v ∈ A` maximizes `⟪gradf x, ·⟫` over `A` (`unified.tex:786-791`). -/
theorem symm_lmo_isMaxOn_inner {A : Set E} {gradf : E → E} {x v : E}
    (hsymm : ∀ a ∈ A, -a ∈ A) (hv : v ∈ A) (hmin : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v) :
    -v ∈ A ∧ IsMaxOn (fun u ↦ ⟪gradf x, u⟫) A (-v) := by
  refine ⟨hsymm v hv, fun u hu ↦ ?_⟩
  have h : ⟪gradf x, v⟫ ≤ ⟪gradf x, -u⟫ := hmin (hsymm u hu)
  change ⟪gradf x, u⟫ ≤ ⟪gradf x, -v⟫
  rw [inner_neg_right] at h ⊢
  linarith

/-- Single-step descent lower bound along `k ∈ goodSigSet` after replacing `L_k ‖d_k‖^2` by the
uniform upper bound `L D_A^2` (`unified.tex:835-845`). -/
private lemma acFw_descent_good_sig_uniform {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ}
    {X : Set E} {D_A : ℝ} {xStar : E}
    (hadm : IsAdmissibleSubroutine f gradf rSeq sub lmo x₀ L₀ X D_A xStar)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) {η : ℝ} (hη2 : η < 2) {k : ℕ}
    (hk : k ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η) :
    let x_k := acFwX f gradf rSeq sub lmo x₀ L₀ k
    let d_k := acFwDir f gradf rSeq sub lmo x₀ L₀ k
    (1 - η / 2) * min 1 (⟪gradf x_k, d_k⟫ / (L * D_A ^ 2)) * ⟪gradf x_k, d_k⟫ ≤
      f x_k - f (acFwX f gradf rSeq sub lmo x₀ L₀ (k + 1)) := by
  dsimp only
  obtain ⟨hr_bounds, _⟩ := isAdmissibleDamping_iff.mp hdamp
  obtain ⟨hkG, hkI⟩ := mem_goodSigSet_iff.mp hk
  set x_k := acFwX f gradf rSeq sub lmo x₀ L₀ k
  set d_k := acFwDir f gradf rSeq sub lmo x₀ L₀ k
  set L_k := acFwL f gradf rSeq sub lmo x₀ L₀ k
  by_cases hd0 : d_k = 0
  · have hle := acFw_apply_succ_le f gradf rSeq sub lmo x₀ L₀ k
    simp only [d_k, hd0, inner_zero_right, mul_zero]; linarith
  · have hLk_pos := acFwL_pos f gradf rSeq sub lmo x₀ hL₀_pos (fun j ↦ (hr_bounds j).1) k
    have hLk_le : L_k ≤ L :=
      acFwL_le_L hsmooth (fun j ↦ (hr_bounds j).2) sub lmo hL₀_pos.le hL₀_le k
    have hden_pos : 0 < L_k * ‖d_k‖ ^ 2 := mul_pos hLk_pos (sq_pos_of_pos (norm_pos_iff.mpr hd0))
    have hden_le : L_k * ‖d_k‖ ^ 2 ≤ L * D_A ^ 2 := mul_le_mul hLk_le
      (pow_le_pow_left₀ (norm_nonneg _) (hadm.dir_norm_le k) 2) (sq_nonneg _) hsmooth.nonneg
    have hmin_le : min 1 (⟪gradf x_k, d_k⟫ / (L * D_A ^ 2)) ≤
        min 1 (⟪gradf x_k, d_k⟫ / (L_k * ‖d_k‖ ^ 2)) :=
      min_le_min_left 1 (div_le_div_of_nonneg_left (hadm.dir_nonneg k) hden_pos hden_le)
    have hstep := acFw_descent_good_sig f gradf rSeq sub lmo x₀ L₀ η hη2 hLk_pos
      (hadm.gammaMax_nonneg k) (hadm.dir_nonneg k) hkG hkI
    have hmul := mul_le_mul_of_nonneg_left hmin_le
      (mul_nonneg (by linarith) (hadm.dir_nonneg k) : 0 ≤ (1 - η / 2) * ⟪gradf x_k, d_k⟫)
    nlinarith

private lemma minStat_nonneg {f : E → ℝ} {gradf : E → E} {rSeq : ℕ → ℝ}
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ}
    (hdir : ∀ k, 0 ≤ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
      acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫) (t : ℕ) :
    0 ≤ ((Finset.range (t + 1)).image
      (fun k ↦ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
        acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫)).min' (by simp) := by
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
  exact hdir k

/-- **Theorem 1 (`\label{thm:nonconvex}`, `unified.tex:794-856`):**
for any `t` with `|\mathcal{G} \cap \mathcal{I}_\eta \cap [t]| \ge 1` (`\eta < 2`), there exists
`k \in \mathcal{G} \cap \mathcal{I}_\eta \cap [t]` achieving the two-regime stationarity bound in
terms of `|\mathcal{G} \cap \mathcal{I}_\eta \cap [t]|`. -/
theorem acFw_nonconvex_stationarity {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ}
    {X : Set E} {D_A : ℝ} {xStar : E}
    (hadm : IsAdmissibleSubroutine f gradf rSeq sub lmo x₀ L₀ X D_A xStar)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ x ∈ X, f xStar ≤ f x)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) {η : ℝ} (hη2 : η < 2)
    {t : ℕ} (hcard : 1 ≤ (goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t).ncard) :
    ∃ k ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t,
      (⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
          acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫ ≤ L * D_A ^ 2 →
        ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
            acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫ ≤
          Real.sqrt ((2 * L * D_A ^ 2 * (f x₀ - f xStar)) /
            ((2 - η) * ((goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t).ncard : ℝ)))) ∧
      (L * D_A ^ 2 < ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
          acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫ →
        ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
            acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫ ≤
          (2 * (f x₀ - f xStar)) /
            ((2 - η) * ((goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t).ncard : ℝ))) := by
  classical
  set S := goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t
  set F := (Finset.range (t + 1)).filter (· ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η)
  have hSF : S = (F : Set ℕ) := goodSigSet_inter_Iic_eq_filter f gradf rSeq sub lmo x₀ L₀ η t
  have hncard : S.ncard = F.card := by rw [hSF, Set.ncard_coe_finset]
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hD_nn : 0 ≤ D_A := (norm_nonneg _).trans (hadm.dir_norm_le 0)
  have hf_gap_nn : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr (hxStar x₀ hx₀)
  have hden_pos : 0 < (2 - η) * (S.ncard : ℝ) := by
    have h1 : (0 : ℝ) < (S.ncard : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hcard)
    exact mul_pos (by linarith) h1
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · obtain ⟨k, hkF⟩ := hFne
    have hdk0 : acFwDir f gradf rSeq sub lmo x₀ L₀ k = 0 :=
      norm_le_zero_iff.mp (hD0 ▸ hadm.dir_norm_le k)
    refine ⟨k, hSF ▸ hkF, fun _ ↦ by simp [hdk0, Real.sqrt_nonneg], fun _ ↦ ?_⟩
    rw [hdk0, inner_zero_right]; exact div_nonneg (by linarith) hden_pos.le
  · have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL₀_le
    have hLD_pos : 0 < L * D_A ^ 2 := mul_pos hL_pos (sq_pos_of_pos hD_pos)
    set g : ℕ → ℝ := fun k ↦
      ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k), acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫
    set φ : ℕ → ℝ := fun k ↦ min 1 (g k / (L * D_A ^ 2)) * g k
    obtain ⟨k, hkF, hk_min⟩ := F.exists_min_image φ hFne
    have htele : ∑ j ∈ Finset.range (t + 1),
        (f (acFwX f gradf rSeq sub lmo x₀ L₀ j) -
          f (acFwX f gradf rSeq sub lmo x₀ L₀ (j + 1))) =
        f x₀ - f (acFwX f gradf rSeq sub lmo x₀ L₀ (t + 1)) := by
      simpa [acFwX_zero] using
        Finset.sum_range_sub' (fun j ↦ f (acFwX f gradf rSeq sub lmo x₀ L₀ j)) (t + 1)
    have hx_next_mem := acFwX_mem f gradf rSeq sub lmo hx₀ hL₀_pos.le hadm.dir_nonneg
      hadm.gammaMax_nonneg hadm.segment_mem (t + 1)
    have hsum_le : (S.ncard : ℝ) * ((1 - η / 2) * φ k) ≤ f x₀ - f xStar := by
      rw [hncard, ← nsmul_eq_mul, ← Finset.sum_const]
      calc ∑ _j ∈ F, (1 - η / 2) * φ k
          ≤ ∑ j ∈ F, (1 - η / 2) * φ j :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hk_min j hj) (by linarith)
        _ ≤ ∑ j ∈ F, (f (acFwX f gradf rSeq sub lmo x₀ L₀ j) -
              f (acFwX f gradf rSeq sub lmo x₀ L₀ (j + 1))) :=
            Finset.sum_le_sum fun j hj ↦ by
              have h := acFw_descent_good_sig_uniform hsmooth hdamp hadm hL₀_pos hL₀_le hη2
                (Finset.mem_filter.mp hj).2
              dsimp only at h; linarith
        _ ≤ ∑ j ∈ Finset.range (t + 1), (f (acFwX f gradf rSeq sub lmo x₀ L₀ j) -
              f (acFwX f gradf rSeq sub lmo x₀ L₀ (j + 1))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
              sub_nonneg.mpr (acFw_apply_succ_le f gradf rSeq sub lmo x₀ L₀ j)
        _ = f x₀ - f (acFwX f gradf rSeq sub lmo x₀ L₀ (t + 1)) := htele
        _ ≤ f x₀ - f xStar := sub_le_sub_left (hxStar _ hx_next_mem) _
    have hφ_le : φ k ≤ (2 * (f x₀ - f xStar)) / ((2 - η) * (S.ncard : ℝ)) := by
      rw [le_div_iff₀ hden_pos]; linarith
    refine ⟨k, hSF ▸ hkF, fun hle ↦ ?_, fun hgt ↦ ?_⟩
    · have hdiv_le : g k / (L * D_A ^ 2) ≤ 1 := (div_le_one hLD_pos).mpr hle
      have hφ_eq : φ k = g k ^ 2 / (L * D_A ^ 2) := by simp only [φ, min_eq_right hdiv_le]; ring
      rw [hφ_eq, div_le_iff₀ hLD_pos] at hφ_le
      have hsq_le : g k ^ 2 ≤ (2 * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * (S.ncard : ℝ)) :=
        hφ_le.trans_eq (by ring)
      calc g k = Real.sqrt (g k ^ 2) := (Real.sqrt_sq (hadm.dir_nonneg k)).symm
        _ ≤ Real.sqrt ((2 * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * (S.ncard : ℝ))) :=
            Real.sqrt_le_sqrt hsq_le
    · have h1_le : 1 ≤ g k / (L * D_A ^ 2) := (one_le_div hLD_pos).mpr hgt.le
      have hφ_eq : φ k = g k := by simp [φ, min_eq_left h1_le]
      exact hφ_eq.symm.trans_le hφ_le

/-- Combined unconditional form of `\label{thm:nonconvex}` bounding `⟪gradf x_k, d_k⟫` by the
maximum of the two regimes. -/
theorem acFw_nonconvex_stationarity_max {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ}
    {X : Set E} {D_A : ℝ} {xStar : E}
    (hadm : IsAdmissibleSubroutine f gradf rSeq sub lmo x₀ L₀ X D_A xStar)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ x ∈ X, f xStar ≤ f x)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) {η : ℝ} (hη2 : η < 2)
    {t : ℕ} (hcard : 1 ≤ (goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t).ncard) :
    ∃ k ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t,
      ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
          acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫ ≤
        max
          (Real.sqrt ((2 * L * D_A ^ 2 * (f x₀ - f xStar)) /
            ((2 - η) * ((goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t).ncard : ℝ))))
          ((2 * (f x₀ - f xStar)) /
            ((2 - η) * ((goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t).ncard : ℝ))) := by
  obtain ⟨k, hk, h1, h2⟩ :=
    acFw_nonconvex_stationarity hsmooth hdamp hadm hx₀ hxStar hL₀_pos hL₀_le hη2 hcard
  refine ⟨k, hk, ?_⟩
  rcases le_or_gt
      ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k), acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫
      (L * D_A ^ 2) with hle | hgt
  · exact (h1 hle).trans (le_max_left _ _)
  · exact (h2 hgt).trans (le_max_right _ _)

/-- **Corollary 1 (asymptotic form under `\label{cond:sub}` alone, `\label{cor:nonconvex}`):**
`\min_{k \in [t]} ⟪gradf x_k, d_k⟫ \to 0` as `t \to \infty`. -/
theorem acFw_min_stationarity_tendsto_zero {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ}
    {X : Set E} {D_A : ℝ} {xStar : E}
    (hadm : IsAdmissibleSubroutine f gradf rSeq sub lmo x₀ L₀ X D_A xStar)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ x ∈ X, f xStar ≤ f x)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    Filter.Tendsto
      (fun t ↦
        ((Finset.range (t + 1)).image
          (fun k ↦ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
            acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫)).min' (by simp))
      Filter.atTop (nhds 0) := by
  set η : ℝ := 3 / 2
  have hη1 : 1 < η := by norm_num [η]
  have hη2 : η < 2 := by norm_num [η]
  have hinf := goodSigSet_infinite hsmooth hdamp sub lmo x₀ hη1 hL₀_pos hL₀_le hadm.good_infinite
  let p : ℕ → Prop := (· ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η)
  let _ : DecidablePred p := Classical.decPred p
  have hp_inf : (Set.ofPred p).Infinite := hinf
  set mSeq : ℕ → ℝ := fun t ↦
    ((Finset.range (t + 1)).image
      (fun k ↦ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
        acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫)).min' (by simp)
  set C₁ := (2 * L * D_A ^ 2 * (f x₀ - f xStar)) / (2 - η)
  set C₂ := (2 * (f x₀ - f xStar)) / (2 - η)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max (C₁ / (ε ^ 2)) (C₂ / ε))
  set T₀ := goodSigIndex f gradf rSeq sub lmo x₀ L₀ η N
  refine ⟨T₀, fun t ht ↦ ?_⟩
  set S := goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t
  have hN_card : N + 1 ≤ S.ncard := by
    have hcount : Nat.count p (T₀ + 1) = N + 1 := by
      rw [show T₀ = Nat.nth p N from goodSigIndex_def _ _ _ _ _ _ _ _ N]
      exact Nat.count_nth_succ_of_infinite hp_inf N
    have hmono : Nat.count p (T₀ + 1) ≤ Nat.count p (t + 1) :=
      Nat.count_monotone p (Nat.succ_le_succ ht)
    rw [show S.ncard = Nat.count p (t + 1) from
      ncard_goodSigSet_inter_Iic_eq_count f gradf rSeq sub lmo x₀ L₀ η t]
    omega
  obtain ⟨k, hk, hk_bd⟩ := acFw_nonconvex_stationarity_max hsmooth hdamp hadm hx₀ hxStar hL₀_pos
    hL₀_le hη2 (by omega : 1 ≤ S.ncard)
  have hm_le_k : mSeq t ≤ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
      acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫ :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)))
  have hcard_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hcard_ge : (N : ℝ) + 1 ≤ (S.ncard : ℝ) := by exact_mod_cast hN_card
  have hC1_nn : 0 ≤ C₁ := div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hsmooth.nonneg) (sq_nonneg _))
      (sub_nonneg.mpr (hxStar x₀ hx₀))) (by linarith)
  have hC2_nn : 0 ≤ C₂ := div_nonneg
    (mul_nonneg zero_le_two (sub_nonneg.mpr (hxStar x₀ hx₀))) (by linarith)
  have hb1 : Real.sqrt ((2 * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * (S.ncard : ℝ))) < ε := by
    rw [show (2 * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * (S.ncard : ℝ)) =
      C₁ / (S.ncard : ℝ) by simp only [C₁]; ring]
    have h1 := div_le_div_of_nonneg_left hC1_nn hcard_pos hcard_ge
    have h2 : C₁ / (ε ^ 2) < (N : ℝ) + 1 := (le_max_left _ _).trans_lt (hN.trans (by linarith))
    have h3 : C₁ < ε ^ 2 * ((N : ℝ) + 1) := by linarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp h2]
    exact (Real.sqrt_lt_sqrt (div_nonneg hC1_nn (Nat.cast_nonneg _))
      (h1.trans_lt ((div_lt_iff₀ hcard_pos).mpr h3))).trans_eq (Real.sqrt_sq hε.le)
  have hb2 : (2 * (f x₀ - f xStar)) / ((2 - η) * (S.ncard : ℝ)) < ε := by
    rw [show (2 * (f x₀ - f xStar)) / ((2 - η) * (S.ncard : ℝ)) =
      C₂ / (S.ncard : ℝ) by simp only [C₂]; ring]
    have h1 := div_le_div_of_nonneg_left hC2_nn hcard_pos hcard_ge
    have h2 : C₂ / ε < (N : ℝ) + 1 := (le_max_right _ _).trans_lt (hN.trans (by linarith))
    have h3 : C₂ < ε * ((N : ℝ) + 1) := by linarith [(div_lt_iff₀ hε).mp h2]
    exact h1.trans_lt ((div_lt_iff₀ hcard_pos).mpr h3)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (minStat_nonneg hadm.dir_nonneg t)]
  exact (hm_le_k.trans hk_bd).trans_lt (max_lt hb1 hb2)

/-- **Corollary 1 (explicit `O(1/\sqrt{t})` rate under linear good-significant growth,
`\label{cor:nonconvex}`):** if `|\mathcal{G} \cap \mathcal{I}_\eta \cap [t]| \ge a t - b`
(`a > 0`, `b \ge 0`), then for all `t \ge (b + 1) / a`,
`\min_{k \in [t]} ⟪gradf x_k, d_k⟫ \le K / \sqrt{t}`. -/
theorem acFw_nonconvex_rate_of_linear_good {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ}
    {X : Set E} {D_A : ℝ} {xStar : E}
    (hadm : IsAdmissibleSubroutine f gradf rSeq sub lmo x₀ L₀ X D_A xStar)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ x ∈ X, f xStar ≤ f x)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) {η : ℝ} (hη2 : η < 2)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hlin : ∀ s : ℕ, a * (s : ℝ) - b ≤
      ((goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic s).ncard : ℝ))
    {t : ℕ} (ht : (b + 1) / a ≤ (t : ℝ)) :
    ((Finset.range (t + 1)).image
        (fun k ↦ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
          acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫)).min' (by simp) ≤
      max
        (Real.sqrt ((2 * (b + 1) * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * a)))
        ((2 * (b + 1) * (f x₀ - f xStar)) / ((2 - η) * a)) *
        (1 / Real.sqrt (t : ℝ)) := by
  set S := goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t
  have hbt : b + 1 ≤ a * (t : ℝ) := by linarith [(div_le_iff₀ ha).mp ht]
  have hncard : 1 ≤ S.ncard := by
    exact_mod_cast (show (1 : ℝ) ≤ a * (t : ℝ) - b by linarith).trans (hlin t)
  have ht_pos_r : (0 : ℝ) < (t : ℝ) := pos_of_mul_pos_right (by linarith : 0 < a * (t : ℝ)) ha.le
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp ht_pos_r)
  have hb1_pos : 0 < b + 1 := by linarith
  have h2η_pos : 0 < 2 - η := by linarith
  have hlin_lb : (a / (b + 1)) * (t : ℝ) ≤ (S.ncard : ℝ) := by
    refine (?_ : (a / (b + 1)) * (t : ℝ) ≤ a * (t : ℝ) - b).trans (hlin t)
    rw [div_mul_eq_mul_div, div_le_iff₀ hb1_pos]; nlinarith
  obtain ⟨k, hk, hk_bd⟩ := acFw_nonconvex_stationarity_max hsmooth hdamp hadm hx₀ hxStar hL₀_pos
    hL₀_le hη2 hncard
  have hm_le_k : ((Finset.range (t + 1)).image
      (fun j ↦ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ j),
        acFwDir f gradf rSeq sub lmo x₀ L₀ j⟫)).min' (by simp) ≤
      ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k), acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫ :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)))
  have hf_nn : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr (hxStar x₀ hx₀)
  have hden_lb_pos : 0 < (2 - η) * ((a / (b + 1)) * (t : ℝ)) :=
    mul_pos h2η_pos (mul_pos (div_pos ha hb1_pos) ht_pos_r)
  have hden_le := mul_le_mul_of_nonneg_left hlin_lb h2η_pos.le
  have hinv_t_le : 1 / (t : ℝ) ≤ 1 / Real.sqrt (t : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr ht_pos_r)
      ((Real.sqrt_le_sqrt (by nlinarith : (t : ℝ) ≤ (t : ℝ) ^ 2)).trans_eq
        (Real.sqrt_sq ht_pos_r.le))
  have hb1 : Real.sqrt ((2 * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * (S.ncard : ℝ))) ≤
      Real.sqrt ((2 * (b + 1) * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * a)) *
        (1 / Real.sqrt (t : ℝ)) := by
    have hnum_nn : 0 ≤ 2 * L * D_A ^ 2 * (f x₀ - f xStar) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hsmooth.nonneg) (sq_nonneg _)) hf_nn
    have hdiv := div_le_div_of_nonneg_left hnum_nn hden_lb_pos hden_le
    have hrew : (2 * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * ((a / (b + 1)) * (t : ℝ))) =
        ((2 * (b + 1) * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * a)) * (1 / (t : ℝ)) := by
      field_simp [hb1_pos.ne', ha.ne', h2η_pos.ne', ht_pos_r.ne']
    have hK1_nn : 0 ≤ (2 * (b + 1) * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * a) :=
      div_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hb1_pos.le) hsmooth.nonneg)
          (sq_nonneg _)) hf_nn) (mul_nonneg h2η_pos.le ha.le)
    calc Real.sqrt ((2 * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * (S.ncard : ℝ)))
        ≤ Real.sqrt (((2 * (b + 1) * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * a)) *
            (1 / (t : ℝ))) := Real.sqrt_le_sqrt (hrew ▸ hdiv)
      _ = Real.sqrt ((2 * (b + 1) * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * a)) *
            (1 / Real.sqrt (t : ℝ)) := by
          rw [Real.sqrt_mul hK1_nn, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hb2 : (2 * (f x₀ - f xStar)) / ((2 - η) * (S.ncard : ℝ)) ≤
      ((2 * (b + 1) * (f x₀ - f xStar)) / ((2 - η) * a)) * (1 / Real.sqrt (t : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_left (mul_nonneg zero_le_two hf_nn) hden_lb_pos hden_le
    have hrew : (2 * (f x₀ - f xStar)) / ((2 - η) * ((a / (b + 1)) * (t : ℝ))) =
        ((2 * (b + 1) * (f x₀ - f xStar)) / ((2 - η) * a)) * (1 / (t : ℝ)) := by
      field_simp [hb1_pos.ne', ha.ne', h2η_pos.ne', ht_pos_r.ne']
    have hK2_nn : 0 ≤ (2 * (b + 1) * (f x₀ - f xStar)) / ((2 - η) * a) :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two hb1_pos.le) hf_nn)
        (mul_nonneg h2η_pos.le ha.le)
    exact (hrew ▸ hdiv).trans (mul_le_mul_of_nonneg_left hinv_t_le hK2_nn)
  refine (hm_le_k.trans hk_bd).trans (max_le ?_ ?_)
  · exact hb1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact hb2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Corollary 1 (`Asymptotics.IsBigO` formulation, `\label{cor:nonconvex}`):**
under linear growth `|\mathcal{G} \cap \mathcal{I}_\eta \cap [t]| \ge a t - b`,
`\min_{k \in [t]} ⟪gradf x_k, d_k⟫ = O(1 / \sqrt{t})`. -/
theorem acFw_nonconvex_isBigO_of_linear_good {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ}
    {X : Set E} {D_A : ℝ} {xStar : E}
    (hadm : IsAdmissibleSubroutine f gradf rSeq sub lmo x₀ L₀ X D_A xStar)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ x ∈ X, f xStar ≤ f x)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) {η : ℝ} (hη2 : η < 2)
    (hlin : ∃ a > 0, ∃ b ≥ 0, ∀ s : ℕ, a * (s : ℝ) - b ≤
      ((goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic s).ncard : ℝ)) :
    (fun t : ℕ ↦
      ((Finset.range (t + 1)).image
        (fun k ↦ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k),
          acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫)).min' (by simp))
      =O[Filter.atTop] (fun t : ℕ ↦ 1 / Real.sqrt (t : ℝ)) := by
  obtain ⟨a, ha, b, hb, hlin'⟩ := hlin
  set K := max
    (Real.sqrt ((2 * (b + 1) * L * D_A ^ 2 * (f x₀ - f xStar)) / ((2 - η) * a)))
    ((2 * (b + 1) * (f x₀ - f xStar)) / ((2 - η) * a))
  refine Asymptotics.IsBigO.of_bound K (Filter.eventually_atTop.mpr ⟨Nat.ceil ((b + 1) / a), ?_⟩)
  intro t ht
  have ht_r : (b + 1) / a ≤ (t : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ht)
  rw [Real.norm_of_nonneg (minStat_nonneg hadm.dir_nonneg t),
    Real.norm_of_nonneg (by positivity)]
  exact acFw_nonconvex_rate_of_linear_good hsmooth hdamp hadm hx₀ hxStar hL₀_pos hL₀_le hη2 ha hb
    hlin' ht_r

end NonconvexConvergence

section ConvexConvergence

variable {E St : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 9 (`\label{lem:conv:translate}`, `unified.tex:881-894`):**
if `|\mathcal{G} \cap \mathcal{I}_\eta \cap [t]| \ge q + 1`, then `h_q \le t` and
`f(x_t) - f(x^\star) \le f(x_{h_q}) - f(x^\star)`. -/
theorem goodSigIndex_le_of_ncard_ge (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ xStar : E) (L₀ η : ℝ)
    {t q : ℕ} (hq : q + 1 ≤ (goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t).ncard) :
    goodSigIndex f gradf rSeq sub lmo x₀ L₀ η q ≤ t ∧
      f (acFwX f gradf rSeq sub lmo x₀ L₀ t) - f xStar ≤
        f (acFwX f gradf rSeq sub lmo x₀ L₀
          (goodSigIndex f gradf rSeq sub lmo x₀ L₀ η q)) - f xStar := by
  let _ : DecidablePred (· ∈ goodSigSet f gradf rSeq sub lmo x₀ L₀ η) := Classical.decPred _
  rw [ncard_goodSigSet_inter_Iic_eq_count] at hq
  have hlt : goodSigIndex f gradf rSeq sub lmo x₀ L₀ η q < t + 1 := by
    rw [goodSigIndex_def]; exact Nat.nth_lt_of_lt_count hq
  have hle : goodSigIndex f gradf rSeq sub lmo x₀ L₀ η q ≤ t := Nat.lt_succ_iff.mp hlt
  exact ⟨hle, sub_le_sub_right (acFw_apply_antitone f gradf rSeq sub lmo x₀ L₀ hle) _⟩

/-- **Theorem 2 (`\label{thm:convex}`, explicit-`R` form, `unified.tex:897-1011`):**
given any `R \ge 1` satisfying the convex gap condition `(f x_k - f xStar) / R \le ⟪gradf x_k, d_k⟫`
for all `k`, the subsequence `x_{h_t}` converges at `O(1/t)` without prior knowledge of `L`. -/
theorem acFw_convex_subseq_rate_of_gap {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ}
    {X : Set E} {D_A : ℝ} {xStar : E}
    (hadm : IsAdmissibleSubroutine f gradf rSeq sub lmo x₀ L₀ X D_A xStar)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ x ∈ X, f xStar ≤ f x)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) {η : ℝ} (hη1 : 1 < η) (hη2 : η < 2)
    {R : ℝ} (hR1 : 1 ≤ R)
    (hgap : ∀ k, (f (acFwX f gradf rSeq sub lmo x₀ L₀ k) - f xStar) / R ≤
      ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k), acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫)
    (t : ℕ) :
    f (acFwX f gradf rSeq sub lmo x₀ L₀ (goodSigIndex f gradf rSeq sub lmo x₀ L₀ η t)) -
        f xStar ≤
      max ((2 * R / (2 - η) - 1) * (f x₀ - f xStar)) (2 * L * R ^ 2 * D_A ^ 2 / (2 - η)) /
        ((t : ℝ) + 2 * R / (2 - η) - 1) := by
  set h := goodSigIndex f gradf rSeq sub lmo x₀ L₀ η
  set Δ : ℕ → ℝ := fun s ↦ f (acFwX f gradf rSeq sub lmo x₀ L₀ (h s)) - f xStar
  set δ : ℝ := 2 * R / (2 - η) - 1
  set C : ℝ := max (δ * (f x₀ - f xStar)) (2 * L * R ^ 2 * D_A ^ 2 / (2 - η))
  have h2η_pos : 0 < 2 - η := by linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hδ_gt1 : 1 < δ := by
    have : 2 < 2 * R / (2 - η) := (lt_div_iff₀ h2η_pos).mpr (by linarith)
    linarith
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ_gt1
  have hf0_nn : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr (hxStar x₀ hx₀)
  have hC_nn : 0 ≤ C := le_max_of_le_left (mul_nonneg hδ_pos.le hf0_nn)
  have hD_nn : 0 ≤ D_A := (norm_nonneg _).trans (hadm.dir_norm_le 0)
  rw [show (t : ℝ) + 2 * R / (2 - η) - 1 = (t : ℝ) + δ by simp only [δ]; ring]
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · have hdk0 : acFwDir f gradf rSeq sub lmo x₀ L₀ (h t) = 0 :=
      norm_le_zero_iff.mp (hD0 ▸ hadm.dir_norm_le (h t))
    have hg := hgap (h t)
    rw [hdk0, inner_zero_right, div_le_iff₀ hR_pos, zero_mul] at hg
    exact hg.trans (div_nonneg hC_nn (by positivity))
  · have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL₀_le
    have hLD_pos : 0 < L * D_A ^ 2 := mul_pos hL_pos (sq_pos_of_pos hD_pos)
    have hinf := goodSigSet_infinite hsmooth hdamp sub lmo x₀ hη1 hL₀_pos hL₀_le hadm.good_infinite
    have hΔ_nn : ∀ s, 0 ≤ Δ s := fun s ↦ sub_nonneg.mpr (hxStar _
      (acFwX_mem f gradf rSeq sub lmo hx₀ hL₀_pos.le hadm.dir_nonneg hadm.gammaMax_nonneg
        hadm.segment_mem (h s)))
    set α : ℝ := (2 - η) / (2 * R)
    set β : ℝ := (2 - η) / (2 * L * R ^ 2 * D_A ^ 2)
    have hα_pos : 0 < α := div_pos h2η_pos (by positivity)
    have hβ_pos : 0 < β := div_pos h2η_pos (by positivity)
    have hrec : ∀ s, Δ (s + 1) ≤ max (1 - α) (1 - β * Δ s) * Δ s := fun s ↦ by
      have hs_lt : h s + 1 ≤ h (s + 1) :=
        Nat.succ_le_of_lt (goodSigIndex_strictMono hinf (Nat.lt_succ_self s))
      have hmono_next := acFw_apply_antitone f gradf rSeq sub lmo x₀ L₀ hs_lt
      have hdesc := acFw_descent_good_sig_uniform hsmooth hdamp hadm hL₀_pos hL₀_le hη2
        (goodSigIndex_mem hinf s)
      dsimp only at hdesc
      set g_s := ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ (h s)),
        acFwDir f gradf rSeq sub lmo x₀ L₀ (h s)⟫
      have hg_lb : Δ s / R ≤ g_s := hgap (h s)
      have hmin_le : min 1 (Δ s / (R * L * D_A ^ 2)) ≤ min 1 (g_s / (L * D_A ^ 2)) := by
        refine min_le_min_left 1 ?_
        rw [show Δ s / (R * L * D_A ^ 2) = (Δ s / R) / (L * D_A ^ 2) by ring]
        exact div_le_div_of_nonneg_right hg_lb hLD_pos.le
      have hprod_le : min 1 (Δ s / (R * L * D_A ^ 2)) * (Δ s / R) ≤
          min 1 (g_s / (L * D_A ^ 2)) * g_s :=
        mul_le_mul hmin_le hg_lb (div_nonneg (hΔ_nn s) hR_pos.le)
          (le_min zero_le_one (div_nonneg (hadm.dir_nonneg _) hLD_pos.le))
      have hstep_Δ : Δ (s + 1) ≤ Δ s - α * min 1 (Δ s / (R * L * D_A ^ 2)) * Δ s := by
        have hmul := mul_le_mul_of_nonneg_left hprod_le (by linarith : 0 ≤ 1 - η / 2)
        have hid : (1 - η / 2) * (min 1 (Δ s / (R * L * D_A ^ 2)) * (Δ s / R)) =
            α * min 1 (Δ s / (R * L * D_A ^ 2)) * Δ s := by
          simp only [α]; field_simp [hR_pos.ne']
        linarith
      have hmin_αβ : α * min 1 (Δ s / (R * L * D_A ^ 2)) = min α (β * Δ s) := by
        rw [mul_min_of_nonneg _ _ hα_pos.le, mul_one]; congr 1
        simp only [α, β]; field_simp [hR_pos.ne', hL_pos.ne', hD_pos.ne']
      have hmax_id : 1 - min α (β * Δ s) = max (1 - α) (1 - β * Δ s) := by
        rcases le_total α (β * Δ s) with hle | hle
        · rw [min_eq_left hle, max_eq_left (by linarith)]
        · rw [min_eq_right hle, max_eq_right (by linarith)]
      calc Δ (s + 1) ≤ Δ s - min α (β * Δ s) * Δ s := by rw [← hmin_αβ]; exact hstep_Δ
        _ = (1 - min α (β * Δ s)) * Δ s := by ring
        _ = max (1 - α) (1 - β * Δ s) * Δ s := by rw [hmax_id]
    induction t with
    | zero =>
      have hf_h0 : f (acFwX f gradf rSeq sub lmo x₀ L₀ (h 0)) ≤ f x₀ := by
        simpa [acFwX_zero] using acFw_apply_antitone f gradf rSeq sub lmo x₀ L₀ (Nat.zero_le _)
      rw [Nat.cast_zero, zero_add, le_div_iff₀ hδ_pos]
      calc Δ 0 * δ ≤ (f x₀ - f xStar) * δ :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right hf_h0 _) hδ_pos.le
        _ = δ * (f x₀ - f xStar) := mul_comm _ _
        _ ≤ C := le_max_left _ _
    | succ s ih =>
      rw [show ((s + 1 : ℕ) : ℝ) + δ = (s : ℝ) + δ + 1 by push_cast; ring]
      have hsδ_pos : 0 < (s : ℝ) + δ := by positivity
      have hsδ1_pos : 0 < (s : ℝ) + δ + 1 := by positivity
      by_cases hsmall : Δ s ≤ C / ((s : ℝ) + δ + 1)
      · have hs_le := (goodSigIndex_strictMono hinf (Nat.lt_succ_self s)).le
        exact (sub_le_sub_right (acFw_apply_antitone f gradf rSeq sub lmo x₀ L₀ hs_le) _).trans
          hsmall
      · have hlarge : C / ((s : ℝ) + δ + 1) < Δ s := lt_of_not_ge hsmall
        have hβC : 1 ≤ β * C := by
          have h1 : 1 = β * (2 * L * R ^ 2 * D_A ^ 2 / (2 - η)) := by
            simp only [β]; field_simp [h2η_pos.ne', hR_pos.ne', hL_pos.ne', hD_pos.ne']
          rw [h1]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hβ_pos.le
        have h1_lt_βΔ : 1 / ((s : ℝ) + δ + 1) < β * Δ s := by
          calc 1 / ((s : ℝ) + δ + 1)
              ≤ (β * C) / ((s : ℝ) + δ + 1) := div_le_div_of_nonneg_right hβC hsδ1_pos.le
            _ = β * (C / ((s : ℝ) + δ + 1)) := mul_div_assoc β C _
            _ < β * Δ s := mul_lt_mul_of_pos_left hlarge hβ_pos
        have hb_β : 1 - β * Δ s ≤ ((s : ℝ) + δ) / ((s : ℝ) + δ + 1) := by
          have heq : 1 - 1 / ((s : ℝ) + δ + 1) = ((s : ℝ) + δ) / ((s : ℝ) + δ + 1) := by
            field_simp [hsδ1_pos.ne']; ring
          linarith
        have h1mα : 1 - α = δ / (δ + 1) := by
          simp only [α, δ]; field_simp [h2η_pos.ne', hR_pos.ne']; ring
        have hb_α : 1 - α ≤ ((s : ℝ) + δ) / ((s : ℝ) + δ + 1) := by
          rw [h1mα, div_le_div_iff₀ (by positivity) hsδ1_pos]
          have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          nlinarith
        calc Δ (s + 1)
            ≤ max (1 - α) (1 - β * Δ s) * Δ s := hrec s
          _ ≤ (((s : ℝ) + δ) / ((s : ℝ) + δ + 1)) * (C / ((s : ℝ) + δ)) :=
              mul_le_mul (max_le hb_α hb_β) ih (hΔ_nn s) (by positivity)
          _ = C / ((s : ℝ) + δ + 1) := by field_simp [hsδ_pos.ne', hsδ1_pos.ne']

/-- **Theorem 2 (`\label{thm:convex}`, `unified.tex:897-1011`):**
under convexity of `f` (`\label{ass:convex-functions}`), `L`-smoothness, admissible damping, and
Condition 2 (`IsAdmissibleSubroutine`), there exists `R \ge 1` such that `x_{h_t}` achieves the
`O(1/t)` objective error bound for all `t \ge 0`. -/
theorem acFw_convex_subseq_rate {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ}
    {X : Set E} {D_A : ℝ} {xStar : E}
    (hadm : IsAdmissibleSubroutine f gradf rSeq sub lmo x₀ L₀ X D_A xStar)
    (hf : ConvexOn ℝ Set.univ f)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ x ∈ X, f xStar ≤ f x)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) {η : ℝ} (hη1 : 1 < η) (hη2 : η < 2) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t : ℕ,
      f (acFwX f gradf rSeq sub lmo x₀ L₀ (goodSigIndex f gradf rSeq sub lmo x₀ L₀ η t)) -
          f xStar ≤
        max ((2 * R / (2 - η) - 1) * (f x₀ - f xStar)) (2 * L * R ^ 2 * D_A ^ 2 / (2 - η)) /
          ((t : ℝ) + 2 * R / (2 - η) - 1) := by
  obtain ⟨R, hR1, hgap⟩ := hadm.convex_gap hf
  exact ⟨R, hR1, acFw_convex_subseq_rate_of_gap hsmooth hdamp hadm hx₀ hxStar hL₀_pos hL₀_le hη1
    hη2 hR1 hgap⟩

/-- **Corollary 2 (`\label{cor:convex-full-sequence}`, `unified.tex:1016-1027`):**
if `|\mathcal{G} \cap \mathcal{I}_\eta \cap [t]| \ge a t - b` (`a > 0`) and
`f(x_{h_k}) - f(x^\star) \le rate(k)` for all `k`, then for all `t \ge (b + 1) / a`,
`f(x_t) - f(x^\star) \le rate(\lceil a t - b \rceil - 1)`.
(Applying `goodSigIndex_le_of_ncard_ge` directly at `q = \lceil a t - b \rceil - 1` avoids needing
`0 \le b` or monotonicity/nonnegativity of `rate`.) -/
theorem acFw_convex_full_sequence (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ xStar : E) (L₀ η : ℝ)
    {a b : ℝ} (ha : 0 < a)
    (hlin : ∀ s : ℕ, a * (s : ℝ) - b ≤
      ((goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic s).ncard : ℝ))
    {rate : ℕ → ℝ}
    (hrate : ∀ k : ℕ,
      f (acFwX f gradf rSeq sub lmo x₀ L₀ (goodSigIndex f gradf rSeq sub lmo x₀ L₀ η k)) -
        f xStar ≤ rate k)
    {t : ℕ} (ht : (b + 1) / a ≤ (t : ℝ)) :
    f (acFwX f gradf rSeq sub lmo x₀ L₀ t) - f xStar ≤ rate (Nat.ceil (a * (t : ℝ) - b) - 1) := by
  have hbt : b + 1 ≤ a * (t : ℝ) := by linarith [(div_le_iff₀ ha).mp ht]
  have hceil_pos : 1 ≤ Nat.ceil (a * (t : ℝ) - b) := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (by linarith)).ne'
  have hceil_le : Nat.ceil (a * (t : ℝ) - b) ≤
      (goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t).ncard := Nat.ceil_le.mpr (hlin t)
  set q := Nat.ceil (a * (t : ℝ) - b) - 1
  have hq : q + 1 ≤ (goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic t).ncard := by omega
  exact (goodSigIndex_le_of_ncard_ge f gradf rSeq sub lmo x₀ xStar L₀ η hq).2.trans (hrate q)

/-- Full-sequence `O(1/t)` specialization combining `\label{thm:convex}` and
`\label{cor:convex-full-sequence}` under linear good-significant growth. -/
theorem acFw_convex_full_sequence_sublinear {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq)
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ}
    {X : Set E} {D_A : ℝ} {xStar : E}
    (hadm : IsAdmissibleSubroutine f gradf rSeq sub lmo x₀ L₀ X D_A xStar)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ x ∈ X, f xStar ≤ f x)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) {η : ℝ} (hη1 : 1 < η) (hη2 : η < 2)
    {R : ℝ} (hR1 : 1 ≤ R)
    (hgap : ∀ k, (f (acFwX f gradf rSeq sub lmo x₀ L₀ k) - f xStar) / R ≤
      ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k), acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫)
    {a b : ℝ} (ha : 0 < a)
    (hlin : ∀ s : ℕ, a * (s : ℝ) - b ≤
      ((goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic s).ncard : ℝ))
    {t : ℕ} (ht : (b + 1) / a ≤ (t : ℝ)) :
    f (acFwX f gradf rSeq sub lmo x₀ L₀ t) - f xStar ≤
      max ((2 * R / (2 - η) - 1) * (f x₀ - f xStar)) (2 * L * R ^ 2 * D_A ^ 2 / (2 - η)) /
        (a * (t : ℝ) - b + 2 * R / (2 - η) - 2) := by
  have hfull := acFw_convex_full_sequence f gradf rSeq sub lmo x₀ xStar L₀ η ha hlin
    (acFw_convex_subseq_rate_of_gap hsmooth hdamp hadm hx₀ hxStar hL₀_pos hL₀_le hη1 hη2 hR1 hgap)
    ht
  have hbt : b + 1 ≤ a * (t : ℝ) := by linarith [(div_le_iff₀ ha).mp ht]
  have hceil_pos : 1 ≤ Nat.ceil (a * (t : ℝ) - b) := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (by linarith)).ne'
  have hceil_r : a * (t : ℝ) - b - 1 ≤ ((Nat.ceil (a * (t : ℝ) - b) - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith [Nat.le_ceil (a * (t : ℝ) - b)]
  have h2R_gt2 : 2 < 2 * R / (2 - η) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hC_nn : 0 ≤ max ((2 * R / (2 - η) - 1) * (f x₀ - f xStar))
      (2 * L * R ^ 2 * D_A ^ 2 / (2 - η)) :=
    le_max_of_le_left (mul_nonneg (by linarith) (sub_nonneg.mpr (hxStar x₀ hx₀)))
  exact hfull.trans (div_le_div_of_nonneg_left hC_nn (by linarith) (by linarith))

end ConvexConvergence

end Papers.arxiv_2605_15512
