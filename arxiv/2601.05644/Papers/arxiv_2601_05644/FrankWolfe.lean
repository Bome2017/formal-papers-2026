module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Immanuel Bomze, Chiara Faccio, Francesco
   Rinaldi, Giovanni Spisso, "The Maximum Clique Problem under Adversarial Uncertainty: a
   min-max approach", arXiv:2601.05644, https://arxiv.org/abs/2601.05644. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2601_05644.GoldsteinSubdiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Nonsmooth Frank–Wolfe Algorithm and Goldstein/Clarke Stationarity Guarantees

Projection-free nonsmooth Frank–Wolfe method with Armijo backtracking over `etaSubdiff`,
finite-time `(η, ξ)`-Goldstein stationarity rates, and subsequential Clarke stationarity under
diminishing `η_k` for Bomze, Faccio, Rinaldi, and Spisso (`arXiv:2601.05644`, `v1`).

## Main declarations
- `etaGap`, `IsLMOStep`, `SatisfiesArmijoStep`, `IsArmijoFWSeq`, `IsGoldsteinStationary`,
  `domainDiamBound`, `effStepRadius`, `armijo_step_ge`, `bestGap`, `thm_alg_conv`.
- `clarkeDualGap`, `IsClarkeStationary`, `exists_accumulation_isClarkeStationary`,
  `thm_final_convergence`, `exists_fin2_armijoFW_witness`.

## Source correspondence
`template.tex` Section 3.2 (`\label{subsec:alg_scheme}`, Algorithm
`\ref{Alg. FW}`, `\eqref{eq:LMO}`, Definition `\ref{def:eta_gap}`, `\eqref{eq:Armijo_stepsize}`,
lines 967–1044) and Section 3.3 (`\label{sec:Convergence Results}`, Theorems `\ref{thm:alg_conv}`
and `\ref{thm:final_convergence}`, Definition `\ref{def:first_order_stat}`, lines 1045–1316).

## Formalization Notes
- Theorems `\ref{thm:alg_conv}` and `\ref{thm:final_convergence}` set `D := diam(Δ^V_ε)^2 = n + 1`;
  `domainDiamBound V = n + 2` validly bounds both `‖d_k‖` and `‖d_k‖^2` on `feasibleDomain`.
- Theorem `\ref{thm:alg_conv}` uses `L` (`\eqref{eq:L}`) for `L_∇`, omits `1 / √n` in Case 2, and
  drops `ω` and `2 / L_∇` in `\eqref{eq:alpha_k_bound}`; `effStepRadius` restores these factors.
- Theorem `\ref{thm:final_convergence}` (`\eqref{eq:thm4_ck*}`) inverts a lower bound on `S_k` for
  its branch threshold and omits the minus sign in `O(k^{-(1 - τ) / 2})`.
-/

public section
open Filter Set Finset
open scoped BigOperators Matrix Pointwise RealInnerProductSpace Topology
namespace Papers.arxiv_2601_05644

section DomainHelpers
variable (V : Type*) [Fintype V]
/-- Valid upper bound `Fintype.card V + 2` on diameter and squared diameter of `feasibleDomain`. -/
def domainDiamBound : ℝ := (Fintype.card V : ℝ) + 2
/-- Definitional unfolding of `domainDiamBound`. -/
theorem domainDiamBound_def : domainDiamBound V = (Fintype.card V : ℝ) + 2 := by
  unfold domainDiamBound; rfl
/-- Strict inequality `1 < domainDiamBound V`. -/
theorem one_lt_domainDiamBound : 1 < domainDiamBound V := by
  rw [domainDiamBound_def]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
variable {V}
/-- Upper bound `‖w - z‖ ≤ D` and `‖w - z‖ ^ 2 ≤ D` on `feasibleDomain V ε`. -/
theorem norm_le_and_norm_sq_le_domainDiamBound {ε : ℝ} {z w : StateVec V}
    (hz : z ∈ feasibleDomain V ε) (hw : w ∈ feasibleDomain V ε) :
    ‖w - z‖ ≤ domainDiamBound V ∧ ‖w - z‖ ^ 2 ≤ domainDiamBound V := by
  have hsq := domainDiamBound_def V ▸ diam_sq_le_card_add_two hw hz
  exact ⟨by nlinarith [one_lt_domainDiamBound V, sq_nonneg (‖w - z‖ - 1)], hsq⟩
private lemma sSup_inner_convexHull_gradG_eq_sup' (β γ : ℝ) {S : Finset (SimpleGraph V)}
    (hS : S.Nonempty) (z v : StateVec V) :
    sSup ((fun h : StateVec V ↦ ⟪h, v⟫) '' convexHull ℝ ((fun G ↦ gradG β γ G z) '' (S : Set _))) =
      S.sup' hS (fun G ↦ ⟪gradG β γ G z, v⟫) := by
  have hcomp := (((S.finite_toSet.image (fun G ↦ gradG β γ G z)).isCompact_convexHull ℝ).image
    (Continuous.inner (𝕜 := ℝ) continuous_id (continuous_const (y := v))))
  have ⟨G₀, hG₀⟩ := hS
  refine le_antisymm (csSup_le ⟨_, _, subset_convexHull ℝ _ ⟨G₀, hG₀, rfl⟩, rfl⟩ ?_)
    (Finset.sup'_le hS _ fun G hG ↦
      le_csSup hcomp.bddAbove ⟨gradG β γ G z, subset_convexHull ℝ _ ⟨G, hG, rfl⟩, rfl⟩)
  rintro _ ⟨h, hh, rfl⟩; let M := S.sup' hS (fun G ↦ ⟪gradG β γ G z, v⟫)
  have hconv : Convex ℝ {x : StateVec V | ⟪x, v⟫ ≤ M} := fun x hx y hy a b ha hb hab ↦ by
    rw [mem_ofPred_eq] at hx hy ⊢; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  refine convexHull_min ?_ hconv hh
  rintro _ ⟨G, hG, rfl⟩; rw [mem_ofPred_eq]; exact Finset.le_sup' (fun K ↦ ⟪gradG β γ K z, v⟫) hG
private lemma line_mem_feasibleDomain {ε : ℝ} {z w : StateVec V} (hz : z ∈ feasibleDomain V ε)
    (hw : w ∈ feasibleDomain V ε) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    z + α • (w - z) ∈ feasibleDomain V ε :=
  (show z + α • (w - z) = (1 - α) • z + α • w by rw [sub_smul, one_smul, smul_sub]; abel) ▸
    convex_feasibleDomain ε hz hw (sub_nonneg.2 hα1) hα0 (sub_add_cancel 1 α)
private lemma abs_coord_le_norm (u : StateVec V) (i : V) : |u.fst i| ≤ ‖u‖ ∧ |u.snd i| ≤ ‖u‖ := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 u
  exact ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u.fst i).trans
      (by nlinarith [sq_nonneg ‖u.snd‖, norm_nonneg u.fst, norm_nonneg u]),
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u.snd i).trans
      (by nlinarith [sq_nonneg ‖u.fst‖, norm_nonneg u.snd, norm_nonneg u])⟩
end DomainHelpers

section ScalarHelpers
private lemma le_ite_of_mul_min_le {A B c ρ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : A * c * min 1 (B * c) ≤ ρ) :
    (c ≤ if 1 < B * c then ρ / A else Real.sqrt (ρ / (B * A))) ∧
    (c ≤ if A < ρ * B then ρ / A else Real.sqrt (ρ / (B * A))) := by
  have h1 : c ≤ if 1 < B * c then ρ / A else Real.sqrt (ρ / (B * A)) := by
    split_ifs with hlt
    · rw [min_eq_left hlt.le, mul_one] at h; exact (le_div_iff₀ hA).2 (by linarith)
    · rw [min_eq_right (not_lt.1 hlt)] at h
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (mul_pos hB hA)).2 (by nlinarith))
  refine ⟨h1, ?_⟩; split_ifs with hlt <;> rcases lt_or_ge 1 (B * c) with hbc | hbc
  · simp only [hbc, ↓reduceIte] at h1; exact h1
  · exact (le_div_iff₀ hA).2 (by nlinarith [show B * (A * c) ≤ A by nlinarith])
  · rw [min_eq_left hbc.le, mul_one] at h; exfalso; nlinarith [not_lt.1 hlt]
  · simp only [not_lt.2 hbc, ↓reduceIte] at h1; exact h1
private lemma tendsto_zero_of_mul_min_le {B ρ : ℝ} {A c : ℕ → ℝ} (hB : 0 < B)
    (hA_nn : ∀ k, 0 ≤ A k) (hA_top : Tendsto A atTop atTop) (hc_nn : ∀ k, 0 ≤ c k)
    (h : ∀ k, A k * c k * min 1 (B * c k) ≤ ρ) : Tendsto c atTop (𝓝 0) :=
  Metric.tendsto_atTop.2 fun ξ hξ ↦ by
    let c₀ := (ξ / 2) * min 1 (B * (ξ / 2))
    have hc₀ : 0 < c₀ := mul_pos (half_pos hξ) (lt_min zero_lt_one (mul_pos hB (half_pos hξ)))
    refine Filter.eventually_atTop.1
      ((hA_top.eventually (eventually_gt_atTop (ρ / c₀))).mono fun k hk ↦ ?_)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc_nn k)]
    by_contra hge; have hge' : ξ / 2 ≤ c k := by linarith [not_lt.1 hge]
    have hcm : c₀ ≤ c k * min 1 (B * c k) := mul_le_mul hge'
      (min_le_min_left 1 (mul_le_mul_of_nonneg_left hge' hB.le))
      (lt_min zero_lt_one (mul_pos hB (half_pos hξ))).le ((half_pos hξ).le.trans hge')
    linarith [(div_lt_iff₀ hc₀).1 hk, (mul_le_mul_of_nonneg_left hcm (hA_nn k)).trans
      (by simpa only [mul_assoc] using h k)]
private lemma rpow_sum_ge_of_one_le {a τ : ℝ} (ha : 1 ≤ a) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (((a + (k : ℝ) + 1) ^ (1 - τ) - a ^ (1 - τ)) / (1 - τ)) ≤
      ∑ i ∈ Finset.range (k + 1), 1 / ((a + (i : ℝ)) ^ τ) := by
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ.2
  let g : ℕ → ℝ := fun j ↦ ((a + (j : ℝ)) ^ (1 - τ)) / (1 - τ)
  have hstep : ∀ i ∈ Finset.range (k + 1), g (i + 1) - g i ≤ 1 / ((a + (i : ℝ)) ^ τ) := fun i _ ↦ by
    let b : ℝ := a + (i : ℝ); let f : ℝ → ℝ := fun x ↦ x ^ (1 - τ) / (1 - τ)
    have hb : 0 < b := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hf : ∀ x ∈ Set.Icc b (b + 1), HasDerivAt f (x ^ (-τ)) x := fun x hx ↦ by
      have hd := (Real.hasDerivAt_rpow_const (p := 1 - τ)
        (Or.inl (lt_of_lt_of_le hb hx.1).ne')).div_const (1 - τ)
      rwa [show (1 - τ) * x ^ (1 - τ - 1) / (1 - τ) = x ^ (-τ) by
        rw [show 1 - τ - 1 = -τ by ring, mul_div_cancel_left₀ _ h1τ.ne']] at hd
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ x ^ (-τ)) (lt_add_one b)
      (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x (Set.Ioo_subset_Icc_self hx))
    rw [add_sub_cancel_left, div_one] at hc_eq
    rw [show g (i + 1) - g i = f (b + 1) - f b by dsimp only [g, f, b]; push_cast; rw [add_assoc],
      ← hc_eq, Real.rpow_neg (hb.trans hc.1).le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hb τ)
      (Real.rpow_le_rpow hb.le hc.1.le hτ.1.le)
  have hsum := Finset.sum_le_sum hstep; rw [Finset.sum_range_sub g (k + 1)] at hsum
  rwa [show g 0 = a ^ (1 - τ) / (1 - τ) by simp [g], show g (k + 1) =
    ((a + (k : ℝ) + 1) ^ (1 - τ)) / (1 - τ) by dsimp only [g]; push_cast; rw [add_assoc],
    ← sub_div] at hsum
private lemma tendsto_rpow_sum_atTop {a τ : ℝ} (ha : 1 ≤ a) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), 1 / ((a + (i : ℝ)) ^ τ)) atTop atTop :=
  Filter.tendsto_atTop.2 fun M ↦ (((tendsto_rpow_atTop (sub_pos.2 hτ.2)).comp
    (tendsto_atTop_add_const_left atTop (a + 1) tendsto_natCast_atTop_atTop)).eventually
    (eventually_ge_atTop (M * (1 - τ) + a ^ (1 - τ)))).mono fun k hk ↦ by
    dsimp only [Function.comp_apply] at hk
    have heq : (a + (k : ℝ) + 1) ^ (1 - τ) = (a + 1 + (k : ℝ)) ^ (1 - τ) := by
      congr 1; ring
    exact ((le_div_iff₀ (sub_pos.2 hτ.2)).2 (by linarith)).trans (rpow_sum_ge_of_one_le ha hτ k)
/-- Mean-value lower bound `(((k + 2) ^ (1 - τ) - 1) / (1 - τ)) ≤ ∑_{i=0}^k 1 / (i + 1) ^ τ`. -/
theorem harmonic_rpow_sum_ge {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (((k : ℝ) + 2) ^ (1 - τ) - 1) / (1 - τ) ≤
      ∑ i ∈ Finset.range (k + 1), 1 / (((i : ℝ) + 1) ^ τ) := by
  have h := rpow_sum_ge_of_one_le (a := 1) le_rfl hτ k
  rw [Real.one_rpow, show (1 : ℝ) + (k : ℝ) + 1 = (k : ℝ) + 2 by ring] at h
  simpa only [add_comm (1 : ℝ)] using h
private lemma rpow_le_harmonic_rpow_sum {τ : ℝ} (hτ0 : 0 ≤ τ) (k : ℕ) :
    ((k : ℝ) + 1) ^ (1 - τ) ≤ ∑ i ∈ Finset.range (k + 1), 1 / (((i : ℝ) + 1) ^ τ) := by
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hsum : ∑ _i ∈ Finset.range (k + 1), (1 / (((k : ℝ) + 1) ^ τ)) ≤
      ∑ i ∈ Finset.range (k + 1), 1 / (((i : ℝ) + 1) ^ τ) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_pos : 0 < (i : ℝ) + 1 := by positivity
    have hle : ((i : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.1 (mem_range.1 hi)) 1
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hi_pos τ)
      (Real.rpow_le_rpow hi_pos.le hle hτ0)
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    show ((k : ℝ) + 1) * (1 / (((k : ℝ) + 1) ^ τ)) = ((k : ℝ) + 1) ^ (1 - τ) by
      rw [Real.rpow_sub hk1, Real.rpow_one, mul_one_div]] at hsum
end ScalarHelpers

section FWMain
variable {V : Type*} [Fintype V] (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)

/-- Extreme-point reduction of inner maximization over `etaSubdiff` to `approxLocalActiveSet`. -/
theorem sSup_inner_etaSubdiff_eq_sup' {ε δ η : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (v : StateVec V) :
    sSup ((fun h : StateVec V ↦ ⟪h, v⟫) '' etaSubdiff 𝒰 h𝒰 β γ ε δ η z) =
      (approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z).sup'
        (approxLocalActiveSet_nonempty 𝒰 h𝒰 β γ hz hδ hη) (fun G ↦ ⟪gradG β γ G z, v⟫) :=
  etaSubdiff_def 𝒰 h𝒰 β γ ε δ η z ▸
    sSup_inner_convexHull_gradG_eq_sup' β γ (approxLocalActiveSet_nonempty 𝒰 h𝒰 β γ hz hδ hη) z v
/-- Goldstein `η`-gap `c_η(z)` on `feasibleDomain V ε`. -/
noncomputable def etaGap (ε δ η : ℝ) (z : StateVec V) : ℝ := - sInf ((fun w ↦
  sSup ((fun h ↦ ⟪h, w - z⟫) '' etaSubdiff 𝒰 h𝒰 β γ ε δ η z)) '' feasibleDomain V ε)
/-- Definitional unfolding of `etaGap`. -/
theorem etaGap_def (ε δ η : ℝ) (z : StateVec V) : etaGap 𝒰 h𝒰 β γ ε δ η z = - sInf ((fun w ↦
    sSup ((fun h ↦ ⟪h, w - z⟫) '' etaSubdiff 𝒰 h𝒰 β γ ε δ η z)) '' feasibleDomain V ε) := by
  unfold etaGap; rfl
private lemma continuous_sSup_inner_etaSubdiff {ε δ η : ℝ} {z : StateVec V}
    (hz : z ∈ feasibleDomain V ε) (hδ : 0 ≤ δ) (hη : 0 ≤ η) :
    Continuous fun w ↦ sSup ((fun h ↦ ⟪h, w - z⟫) '' etaSubdiff 𝒰 h𝒰 β γ ε δ η z) :=
  (funext fun w ↦ sSup_inner_etaSubdiff_eq_sup' 𝒰 h𝒰 β γ hz hδ hη (w - z)) ▸
    Continuous.finset_sup'_apply _ fun _ _ ↦
      Continuous.inner (𝕜 := ℝ) continuous_const (continuous_id.sub continuous_const)
private lemma bddBelow_image_etaSubdiff {ε δ η : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) : BddBelow ((fun w ↦
      sSup ((fun h ↦ ⟪h, w - z⟫) '' etaSubdiff 𝒰 h𝒰 β γ ε δ η z)) '' feasibleDomain V ε) :=
  ((isCompact_feasibleDomain ε).image (continuous_sSup_inner_etaSubdiff 𝒰 h𝒰 β γ hz hδ hη)).bddBelow
/-- Nonnegativity `0 ≤ etaGap 𝒰 h𝒰 β γ ε δ η z` on `feasibleDomain V ε` (`0 ≤ δ`, `0 ≤ η`). -/
theorem etaGap_nonneg {ε δ η : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) : 0 ≤ etaGap 𝒰 h𝒰 β γ ε δ η z := by
  rw [etaGap_def, Left.nonneg_neg_iff]
  have hle := csInf_le (bddBelow_image_etaSubdiff 𝒰 h𝒰 β γ hz hδ hη) ⟨z, hz, rfl⟩
  have h0 : sSup ((fun h ↦ ⟪h, z - z⟫) '' etaSubdiff 𝒰 h𝒰 β γ ε δ η z) = 0 := by
    rw [sSup_inner_etaSubdiff_eq_sup' 𝒰 h𝒰 β γ hz hδ hη]; simp
  linarith
/-- Linear minimization oracle optimality predicate for `wHat ∈ feasibleDomain V ε` at `z`. -/
def IsLMOStep (ε δ η : ℝ) (z wHat : StateVec V) : Prop := wHat ∈ feasibleDomain V ε ∧
  sSup ((fun h ↦ ⟪h, wHat - z⟫) '' etaSubdiff 𝒰 h𝒰 β γ ε δ η z) = - etaGap 𝒰 h𝒰 β γ ε δ η z
/-- Definitional unfolding of `IsLMOStep`. -/
theorem isLMOStep_def (ε δ η : ℝ) (z wHat : StateVec V) : IsLMOStep 𝒰 h𝒰 β γ ε δ η z wHat =
    (wHat ∈ feasibleDomain V ε ∧ sSup ((fun h ↦ ⟪h, wHat - z⟫) '' etaSubdiff 𝒰 h𝒰 β γ ε δ η z) =
      - etaGap 𝒰 h𝒰 β γ ε δ η z) := by unfold IsLMOStep; rfl
/-- Armijo sufficient-decrease condition `G(z + α • d) ≤ G(z) - σ * α * c_η(z)`. -/
def SatisfiesArmijoStep (ε δ η σ : ℝ) (z d : StateVec V) (α : ℝ) : Prop :=
  objG 𝒰 h𝒰 β γ (z + α • d) ≤ objG 𝒰 h𝒰 β γ z - σ * α * etaGap 𝒰 h𝒰 β γ ε δ η z
/-- Definitional unfolding of `SatisfiesArmijoStep`. -/
theorem satisfiesArmijoStep_def (ε δ η σ : ℝ) (z d : StateVec V) (α : ℝ) :
    SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ η σ z d α = (objG 𝒰 h𝒰 β γ (z + α • d) ≤
      objG 𝒰 h𝒰 β γ z - σ * α * etaGap 𝒰 h𝒰 β γ ε δ η z) := by unfold SatisfiesArmijoStep; rfl
/-- Trajectory predicate for nonsmooth Frank–Wolfe iterates with minimal Armijo exponent `m`. -/
def IsArmijoFWSeq (ε δ ω σ : ℝ) (ηSeq : ℕ → ℝ) (zSeq : ℕ → StateVec V) : Prop :=
  zSeq 0 ∈ feasibleDomain V ε ∧ ∀ k : ℕ, ∃ (wHat : StateVec V) (m : ℕ),
    IsLMOStep 𝒰 h𝒰 β γ ε δ (ηSeq k) (zSeq k) wHat ∧
    SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ (ηSeq k) σ (zSeq k) (wHat - zSeq k) (ω ^ m) ∧
    (∀ j < m, ¬ SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ (ηSeq k) σ (zSeq k) (wHat - zSeq k) (ω ^ j)) ∧
    zSeq (k + 1) = zSeq k + (ω ^ m) • (wHat - zSeq k)
/-- Definitional unfolding of `IsArmijoFWSeq`. -/
theorem isArmijoFWSeq_def (ε δ ω σ : ℝ) (ηSeq : ℕ → ℝ) (zSeq : ℕ → StateVec V) :
    IsArmijoFWSeq 𝒰 h𝒰 β γ ε δ ω σ ηSeq zSeq = (zSeq 0 ∈ feasibleDomain V ε ∧
      ∀ k : ℕ, ∃ (wHat : StateVec V) (m : ℕ), IsLMOStep 𝒰 h𝒰 β γ ε δ (ηSeq k) (zSeq k) wHat ∧
        SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ (ηSeq k) σ (zSeq k) (wHat - zSeq k) (ω ^ m) ∧
        (∀ j < m, ¬ SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ (ηSeq k) σ (zSeq k) (wHat - zSeq k) (ω ^ j)) ∧
        zSeq (k + 1) = zSeq k + (ω ^ m) • (wHat - zSeq k)) := by unfold IsArmijoFWSeq; rfl
/-- `(η, ξ)`-Goldstein stationarity predicate: `z ∈ feasibleDomain V ε` and `etaGap z ≤ ξ`. -/
def IsGoldsteinStationary (ε δ η ξ : ℝ) (z : StateVec V) : Prop :=
  z ∈ feasibleDomain V ε ∧ etaGap 𝒰 h𝒰 β γ ε δ η z ≤ ξ
/-- Definitional unfolding of `IsGoldsteinStationary`. -/
theorem isGoldsteinStationary_def (ε δ η ξ : ℝ) (z : StateVec V) :
    IsGoldsteinStationary 𝒰 h𝒰 β γ ε δ η ξ z =
      (z ∈ feasibleDomain V ε ∧ etaGap 𝒰 h𝒰 β γ ε δ η z ≤ ξ) := by unfold IsGoldsteinStationary; rfl
/-- First-order Clarke stationarity predicate for minimizing `objG` on `feasibleDomain V ε`. -/
def IsClarkeStationary (ε : ℝ) (z : StateVec V) : Prop := z ∈ feasibleDomain V ε ∧
  ∀ w ∈ feasibleDomain V ε, 0 ≤ sSup ((fun h ↦ ⟪h, w - z⟫) '' clarkeSubdiffG 𝒰 h𝒰 β γ z)
/-- Definitional unfolding of `IsClarkeStationary`. -/
theorem isClarkeStationary_def (ε : ℝ) (z : StateVec V) : IsClarkeStationary 𝒰 h𝒰 β γ ε z =
    (z ∈ feasibleDomain V ε ∧ ∀ w ∈ feasibleDomain V ε,
      0 ≤ sSup ((fun h ↦ ⟪h, w - z⟫) '' clarkeSubdiffG 𝒰 h𝒰 β γ z)) := by
  unfold IsClarkeStationary; rfl

section ImplicitIff
variable {𝒰 h𝒰 β γ}
/-- Equivalence characterizing `IsLMOStep`. -/
@[simp, grind =] theorem isLMOStep_iff {ε δ η : ℝ} {z wHat : StateVec V} :
    IsLMOStep 𝒰 h𝒰 β γ ε δ η z wHat ↔ wHat ∈ feasibleDomain V ε ∧ sSup
      ((fun h ↦ ⟪h, wHat - z⟫) '' etaSubdiff 𝒰 h𝒰 β γ ε δ η z) = - etaGap 𝒰 h𝒰 β γ ε δ η z := by
  rw [isLMOStep_def]
/-- Upper bound `⟪gradG β γ G z, wHat - z⟫ ≤ -etaGap` for `G ∈ approxLocalActiveSet`. -/
theorem IsLMOStep.inner_gradG_le {ε δ η : ℝ} {z wHat : StateVec V}
    (hlmo : IsLMOStep 𝒰 h𝒰 β γ ε δ η z wHat) (hz : z ∈ feasibleDomain V ε) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) {G : SimpleGraph V} (hG : G ∈ approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z) :
    ⟪gradG β γ G z, wHat - z⟫ ≤ - etaGap 𝒰 h𝒰 β γ ε δ η z :=
  (Finset.le_sup' (fun H ↦ ⟪gradG β γ H z, wHat - z⟫) hG).trans_eq
    (sSup_inner_etaSubdiff_eq_sup' 𝒰 h𝒰 β γ hz hδ hη (wHat - z) ▸ (isLMOStep_iff.1 hlmo).2)
/-- Attainment of `-etaGap` by at least one matrix in `approxLocalActiveSet` along `wHat - z`. -/
theorem IsLMOStep.exists_inner_gradG_eq {ε δ η : ℝ} {z wHat : StateVec V}
    (hlmo : IsLMOStep 𝒰 h𝒰 β γ ε δ η z wHat) (hz : z ∈ feasibleDomain V ε) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) : ∃ G ∈ approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z,
      ⟪gradG β γ G z, wHat - z⟫ = - etaGap 𝒰 h𝒰 β γ ε δ η z := by
  obtain ⟨G, hG, hsup⟩ := Finset.exists_mem_eq_sup'
    (approxLocalActiveSet_nonempty 𝒰 h𝒰 β γ hz hδ hη) (fun H ↦ ⟪gradG β γ H z, wHat - z⟫)
  exact ⟨G, hG, hsup.symm.trans
    (sSup_inner_etaSubdiff_eq_sup' 𝒰 h𝒰 β γ hz hδ hη (wHat - z) ▸ (isLMOStep_iff.1 hlmo).2)⟩
/-- Equivalence characterizing `SatisfiesArmijoStep`. -/
@[simp, grind =] theorem satisfiesArmijoStep_iff {ε δ η σ : ℝ} {z d : StateVec V} {α : ℝ} :
    SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ η σ z d α ↔ objG 𝒰 h𝒰 β γ (z + α • d) ≤
      objG 𝒰 h𝒰 β γ z - σ * α * etaGap 𝒰 h𝒰 β γ ε δ η z := by rw [satisfiesArmijoStep_def]
/-- Feasibility preservation `zSeq k ∈ feasibleDomain V ε` along every `IsArmijoFWSeq`. -/
theorem IsArmijoFWSeq.mem_feasibleDomain {ε δ ω σ : ℝ} {ηSeq : ℕ → ℝ} {zSeq : ℕ → StateVec V}
    (hseq : IsArmijoFWSeq 𝒰 h𝒰 β γ ε δ ω σ ηSeq zSeq) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    ∀ k : ℕ, zSeq k ∈ feasibleDomain V ε
  | 0 => (isArmijoFWSeq_def 𝒰 h𝒰 β γ ε δ ω σ ηSeq zSeq ▸ hseq).1
  | k + 1 => by
    obtain ⟨wHat, m, hlmo, _, _, hstep⟩ := (isArmijoFWSeq_def 𝒰 h𝒰 β γ ε δ ω σ ηSeq zSeq ▸ hseq).2 k
    exact hstep ▸ line_mem_feasibleDomain (hseq.mem_feasibleDomain hω0 hω1 k)
      (isLMOStep_iff.1 hlmo).1 (pow_nonneg hω0 m) (pow_le_one₀ hω0 hω1)
/-- Equivalence characterizing `IsGoldsteinStationary`. -/
@[simp, grind =] theorem isGoldsteinStationary_iff {ε δ η ξ : ℝ} {z : StateVec V} :
    IsGoldsteinStationary 𝒰 h𝒰 β γ ε δ η ξ z ↔
      z ∈ feasibleDomain V ε ∧ etaGap 𝒰 h𝒰 β γ ε δ η z ≤ ξ := by rw [isGoldsteinStationary_def]
/-- Equivalence characterizing `IsClarkeStationary`. -/
@[simp, grind =] theorem isClarkeStationary_iff {ε : ℝ} {z : StateVec V} :
    IsClarkeStationary 𝒰 h𝒰 β γ ε z ↔ z ∈ feasibleDomain V ε ∧ ∀ w ∈ feasibleDomain V ε,
      0 ≤ sSup ((fun h ↦ ⟪h, w - z⟫) '' clarkeSubdiffG 𝒰 h𝒰 β γ z) := by rw [isClarkeStationary_def]
end ImplicitIff

/-- Existence of a linear minimization oracle solution `wHat` at any feasible point `z`. -/
theorem exists_isLMOStep {ε δ η : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) : ∃ wHat : StateVec V, IsLMOStep 𝒰 h𝒰 β γ ε δ η z wHat := by
  obtain ⟨wHat, hwHat, hmin⟩ := (isCompact_feasibleDomain ε).exists_isMinOn ⟨z, hz⟩
    (continuous_sSup_inner_etaSubdiff 𝒰 h𝒰 β γ hz hδ hη).continuousOn
  refine ⟨wHat, isLMOStep_iff.2 ⟨hwHat, ?_⟩⟩; rw [etaGap_def, neg_neg]
  exact le_antisymm (le_csInf ⟨_, z, hz, rfl⟩ <| by rintro _ ⟨w, hw, rfl⟩; exact hmin hw)
    (csInf_le (bddBelow_image_etaSubdiff 𝒰 h𝒰 β γ hz hδ hη) ⟨wHat, hwHat, rfl⟩)
/-- Lower bound `1 ≤ gradLipschitzConst 𝒰 h𝒰 β γ` whenever `V` is nonempty. -/
theorem one_le_gradLipschitzConst [Nonempty V] : 1 ≤ gradLipschitzConst 𝒰 h𝒰 β γ := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›; let u : StateVec V := WithLp.toLp 2 (charVec {v₀}, 0)
  have hsq_u : ‖u‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖charVec {v₀}‖ ^ 2 + ‖(0 : EuclideanSpace ℝ V)‖ ^ 2 = 1
    rw [norm_sq_charVec (Finset.singleton_nonempty v₀)]; simp
  have hcoord : gradXG β h𝒰.choose u.fst v₀ = -1 := by
    rw [gradXG_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single v₀
      (fun j _ hj ↦ by change _ * charVec {v₀} j = 0; simp [charVec_apply, hj])
      (fun h ↦ absurd (Finset.mem_univ v₀) h)]
    change 2 * (_ * charVec {v₀} v₀) = -1
    simp [charVec_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, regAdj_apply]
  have h1 : (1 : ℝ) ≤ ‖(gradG β γ h𝒰.choose u).fst‖ := by
    rw [gradG_fst]; have hle := PiLp.norm_apply_le (gradXG β h𝒰.choose u.fst) v₀
    rw [hcoord, Real.norm_eq_abs] at hle; norm_num at hle; exact hle
  have h3 := norm_gradG_sub_le_gradLipschitzConst h𝒰 β γ h𝒰.choose_spec u 0
  rw [show gradG β γ h𝒰.choose 0 = 0 by simpa using gradG_smul β γ h𝒰.choose 0 (0 : StateVec V),
    sub_zero, sub_zero] at h3
  have h4 := h3.trans (mul_le_of_le_one_right (gradLipschitzConst_nonneg 𝒰 h𝒰 β γ)
    (by nlinarith [norm_nonneg u]))
  nlinarith [WithLp.prod_norm_sq_eq_of_L2 (gradG β γ h𝒰.choose u),
    sq_nonneg ‖(gradG β γ h𝒰.choose u).snd‖, norm_nonneg (gradG β γ h𝒰.choose u).fst,
    norm_nonneg (gradG β γ h𝒰.choose u)]
/-- Strict positivity `0 < gradLipschitzConst 𝒰 h𝒰 β γ` whenever `V` is nonempty. -/
theorem gradLipschitzConst_pos [Nonempty V] : 0 < gradLipschitzConst 𝒰 h𝒰 β γ :=
  lt_of_lt_of_le zero_lt_one (one_le_gradLipschitzConst 𝒰 h𝒰 β γ)
/-- Effective step-scaling radius `min D (min (ω * η / √n) (2 * ω / L_∇))` for Armijo steps. -/
noncomputable def effStepRadius (ω η : ℝ) : ℝ := min (domainDiamBound V)
  (min (ω * η / Real.sqrt (Fintype.card V)) (2 * ω / gradLipschitzConst 𝒰 h𝒰 β γ))
/-- Definitional unfolding of `effStepRadius`. -/
theorem effStepRadius_def (ω η : ℝ) : effStepRadius 𝒰 h𝒰 β γ ω η = min (domainDiamBound V)
    (min (ω * η / Real.sqrt (Fintype.card V)) (2 * ω / gradLipschitzConst 𝒰 h𝒰 β γ)) := by
  unfold effStepRadius; rfl
/-- Strict positivity of `effStepRadius` when `V` is nonempty, `0 < ω`, and `0 < η`. -/
theorem effStepRadius_pos [Nonempty V] {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    0 < effStepRadius 𝒰 h𝒰 β γ ω η := by
  rw [effStepRadius_def]; exact lt_min (zero_lt_one.trans (one_lt_domainDiamBound V))
    (lt_min (div_pos (mul_pos hω hη) (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)))
      (div_pos (by positivity) (gradLipschitzConst_pos 𝒰 h𝒰 β γ)))
/-- Small-radius identity `effStepRadius 𝒰 h𝒰 β γ ω η = ω * η / √n` for sufficiently small `η`. -/
theorem effStepRadius_eq [Nonempty V] {ω η : ℝ} (hω : 0 < ω)
    (hη : η ≤ min (2 * Real.sqrt (Fintype.card V) / gradLipschitzConst 𝒰 h𝒰 β γ)
      (Real.sqrt (Fintype.card V) * domainDiamBound V / ω)) :
    effStepRadius 𝒰 h𝒰 β γ ω η = ω * η / Real.sqrt (Fintype.card V) := by
  rw [effStepRadius_def]; have hL := gradLipschitzConst_pos 𝒰 h𝒰 β γ
  have hsqrt : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  rw [min_eq_left ((div_le_div_iff₀ hsqrt hL).2
      (by nlinarith [(le_div_iff₀ hL).1 (hη.trans (min_le_left _ _))])),
    min_eq_right ((div_le_iff₀ hsqrt).2
      (by nlinarith [(le_div_iff₀ hω).1 (hη.trans (min_le_right _ _))]))]
variable {𝒰 β γ} in
private lemma lt_mul_of_not_satisfiesArmijoStep [Nonempty V] {ε δ η ω σ α : ℝ} {z wHat : StateVec V}
    (hz : z ∈ feasibleDomain V ε) (hδ : 0 < δ) (hη : 0 < η)
    (hη_le : η ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε)) (hω : 0 < ω) (hσ : σ < 1)
    (hlmo : IsLMOStep 𝒰 h𝒰 β γ ε δ η z wHat) (hgap : 0 < etaGap 𝒰 h𝒰 β γ ε δ η z)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hrej : ¬ SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ η σ z (wHat - z) α) :
    min (effStepRadius 𝒰 h𝒰 β γ ω η / domainDiamBound V)
      (effStepRadius 𝒰 h𝒰 β γ ω η * (1 - σ) * etaGap 𝒰 h𝒰 β γ ε δ η z / domainDiamBound V) <
      ω * α := by
  classical
  let d := wHat - z; let z' := z + α • d; let D := domainDiamBound V
  let ηEff := effStepRadius 𝒰 h𝒰 β γ ω η; let gap := etaGap 𝒰 h𝒰 β γ ε δ η z
  have hD : 0 < D := zero_lt_one.trans (one_lt_domainDiamBound V)
  have hd_bd := norm_le_and_norm_sq_le_domainDiamBound hz (isLMOStep_iff.1 hlmo).1
  have hz' := line_mem_feasibleDomain hz (isLMOStep_iff.1 hlmo).1 hα.1.le hα.2
  have hgt := lt_of_not_ge (by simpa only [satisfiesArmijoStep_iff] using hrej)
  rcases (activeMatrices 𝒰 h𝒰 β γ z' ∩ approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z).eq_empty_or_nonempty
    with hemp | ⟨G, hG⟩
  · have h2 : η / Real.sqrt (Fintype.card V) < α * ‖d‖ := by
      by_contra hle; push Not at hle
      have hnorm : ‖z' - z‖ = α * ‖d‖ := by
        change ‖(z + α • d) - z‖ = _; simp [norm_smul, abs_of_pos hα.1]
      have hdist : ‖z' - z‖ ≤ η := hnorm ▸ hle.trans
        (div_le_self hη.le (Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos (α := V))))
      obtain ⟨Gbar, hGbar⟩ := activeMatrices_nonempty 𝒰 h𝒰 β γ z'
      exact Finset.notMem_empty Gbar (hemp ▸ Finset.mem_inter.2 ⟨hGbar,
        mem_approxLocalActiveSet_of_mem_activeMatrices h𝒰 β γ hz hz' hδ.le hdist
          (fun i ↦ by simpa only [WithLp.sub_fst, PiLp.sub_apply] using
            (abs_coord_le_norm (z' - z) i).1.trans (hnorm ▸ hle))
          (fun i ↦ by simpa only [WithLp.sub_snd, PiLp.sub_apply] using
            (abs_coord_le_norm (z' - z) i).2.trans (hnorm ▸ hle)) hη_le hGbar⟩)
    have hsqrt : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    have h2' := ((div_lt_iff₀ hsqrt).1 h2).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_bd.1 hα.1.le) hsqrt.le)
    exact (min_le_left _ _).trans_lt ((div_lt_iff₀ hD).2 (((min_le_right _ _).trans
      (min_le_left _ _) : ηEff ≤ _).trans_lt ((div_lt_iff₀ hsqrt).2
        (by linarith [mul_lt_mul_of_pos_left h2' hω]))))
  · obtain ⟨hG_act, hG_loc⟩ := Finset.mem_inter.1 hG
    obtain ⟨hG𝒰, hG_eq⟩ := mem_activeMatrices_iff.1 hG_act
    have htay := (hasLipschitzGrad_gU h𝒰 β γ hG𝒰).apply_le_add_inner_add_div_norm_sq z z'
    rw [show z' - z = α • d from add_sub_cancel_left z (α • d), real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hα.1, mul_pow, hG_eq] at htay
    let L := gradLipschitzConst 𝒰 h𝒰 β γ; have hL : 0 < L := gradLipschitzConst_pos 𝒰 h𝒰 β γ
    have h1' := (show 2 * (1 - σ) * gap < L * ‖d‖ ^ 2 * α by
      dsimp only [gap, L]
      nlinarith [hlmo.inner_gradG_le hz hδ.le hη.le hG_loc, gU_le_objG h𝒰 β γ hG𝒰 z, hα.1]).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_bd.2 hL.le) hα.1.le)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _) : ηEff ≤ 2 * ω / L) (sub_pos.2 hσ).le) hgap.le
    have hdiv : (2 * ω / L) * (1 - σ) * gap < ω * α * D := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hL]
      linarith [mul_lt_mul_of_pos_left h1' hω]
    exact (min_le_right _ _).trans_lt ((div_lt_iff₀ hD).2 (hmul.trans_lt hdiv))
/-- Termination of the Armijo backtracking line search whenever `0 < etaGap`. -/
theorem exists_armijo_exp [Nonempty V] (ε : ℝ) {δ η ω σ : ℝ} {z wHat : StateVec V}
    (hz : z ∈ feasibleDomain V ε) (hδ : 0 < δ) (hη : 0 < η)
    (hη_le : η ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε)) (hω : ω ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hlmo : IsLMOStep 𝒰 h𝒰 β γ ε δ η z wHat)
    (hgap : 0 < etaGap 𝒰 h𝒰 β γ ε δ η z) :
    ∃ m : ℕ, SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ η σ z (wHat - z) (ω ^ m) := by
  have hB : 0 < min (effStepRadius 𝒰 h𝒰 β γ ω η / domainDiamBound V)
      (effStepRadius 𝒰 h𝒰 β γ ω η * (1 - σ) * etaGap 𝒰 h𝒰 β γ ε δ η z / domainDiamBound V) := by
    have := effStepRadius_pos 𝒰 h𝒰 β γ hω.1 hη; have := zero_lt_one.trans (one_lt_domainDiamBound V)
    have := sub_pos.2 hσ.2; positivity
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hω.1.le hω.2).eventually
    (gt_mem_nhds hB)).exists
  refine ⟨m, ?_⟩; by_contra hrej
  linarith [lt_mul_of_not_satisfiesArmijoStep h𝒰 hz hδ hη hη_le hω.1 hσ.2 hlmo hgap
    ⟨pow_pos hω.1 m, pow_le_one₀ hω.1.le hω.2.le⟩ hrej,
    mul_le_of_le_one_left (pow_pos hω.1 m).le hω.2.le]
/-- Unconditional existence of an infinite `IsArmijoFWSeq` starting from any feasible point `z₀`. -/
theorem exists_isArmijoFWSeq [Nonempty V] (ε : ℝ) {δ ω σ : ℝ} {ηSeq : ℕ → ℝ} {z₀ : StateVec V}
    (hz₀ : z₀ ∈ feasibleDomain V ε) (hδ : 0 < δ) (hη_pos : ∀ k, 0 < ηSeq k)
    (hη_le : ∀ k, ηSeq k ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε))
    (hω : ω ∈ Set.Ioo (0 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ zSeq : ℕ → StateVec V, zSeq 0 = z₀ ∧ IsArmijoFWSeq 𝒰 h𝒰 β γ ε δ ω σ ηSeq zSeq := by
  classical
  have hstep : ∀ (k : ℕ) (z : {z // z ∈ feasibleDomain V ε}), ∃ (wHat : StateVec V) (m : ℕ),
      IsLMOStep 𝒰 h𝒰 β γ ε δ (ηSeq k) z.1 wHat ∧
      SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ (ηSeq k) σ z.1 (wHat - z.1) (ω ^ m) ∧
      (∀ j < m, ¬ SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ (ηSeq k) σ z.1 (wHat - z.1) (ω ^ j)) ∧
      z.1 + (ω ^ m) • (wHat - z.1) ∈ feasibleDomain V ε := fun k ⟨z, hz⟩ ↦ by
    rcases eq_or_lt_of_le (etaGap_nonneg 𝒰 h𝒰 β γ hz hδ.le (hη_pos k).le) with hgap0 | hgap_pos
    · refine ⟨z, 0, isLMOStep_iff.2 ⟨hz, ?_⟩, satisfiesArmijoStep_iff.2 (by rw [← hgap0]; simp),
        fun j hj ↦ absurd hj (Nat.not_lt_zero j), by simp [hz]⟩
      rw [← hgap0, sSup_inner_etaSubdiff_eq_sup' 𝒰 h𝒰 β γ hz hδ.le (hη_pos k).le]; simp
    · obtain ⟨wHat, hlmo⟩ := exists_isLMOStep 𝒰 h𝒰 β γ hz hδ.le (hη_pos k).le
      have hex := exists_armijo_exp 𝒰 h𝒰 β γ ε hz hδ (hη_pos k) (hη_le k) hω hσ hlmo hgap_pos
      exact ⟨wHat, Nat.find hex, hlmo, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj,
        line_mem_feasibleDomain hz (isLMOStep_iff.1 hlmo).1 (pow_nonneg hω.1.le _)
          (pow_le_one₀ hω.1.le hω.2.le)⟩
  let seq : ℕ → {z // z ∈ feasibleDomain V ε} := Nat.rec ⟨z₀, hz₀⟩ fun i zi ↦
    ⟨zi.1 + (ω ^ (hstep i zi).choose_spec.choose) • ((hstep i zi).choose - zi.1),
      (hstep i zi).choose_spec.choose_spec.2.2.2⟩
  refine ⟨fun k ↦ (seq k).1, rfl, isArmijoFWSeq_def 𝒰 h𝒰 β γ ε δ ω σ ηSeq _ ▸ ⟨hz₀, fun k ↦ ?_⟩⟩
  let hk := hstep k (seq k); have hs := hk.choose_spec.choose_spec
  exact ⟨hk.choose, hk.choose_spec.choose, hs.1, hs.2.1, hs.2.2.1, rfl⟩
/-- Lower bound on the accepted Armijo step `ω ^ m` and unconditional per-step decrease bound. -/
theorem armijo_step_ge [Nonempty V] (ε : ℝ) {δ η ω σ : ℝ} {z wHat : StateVec V} {m : ℕ}
    (hz : z ∈ feasibleDomain V ε) (hδ : 0 < δ) (hη : 0 < η)
    (hη_le : η ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε)) (hω : ω ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hlmo : IsLMOStep 𝒰 h𝒰 β γ ε δ η z wHat)
    (harm : SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ η σ z (wHat - z) (ω ^ m))
    (hmin : ∀ j < m, ¬ SatisfiesArmijoStep 𝒰 h𝒰 β γ ε δ η σ z (wHat - z) (ω ^ j)) :
    (0 < etaGap 𝒰 h𝒰 β γ ε δ η z →
      min (effStepRadius 𝒰 h𝒰 β γ ω η / domainDiamBound V)
        (effStepRadius 𝒰 h𝒰 β γ ω η * (1 - σ) * etaGap 𝒰 h𝒰 β γ ε δ η z / domainDiamBound V) ≤
        ω ^ m) ∧
    σ * etaGap 𝒰 h𝒰 β γ ε δ η z *
      min (effStepRadius 𝒰 h𝒰 β γ ω η / domainDiamBound V)
        (effStepRadius 𝒰 h𝒰 β γ ω η * (1 - σ) * etaGap 𝒰 h𝒰 β γ ε δ η z / domainDiamBound V) ≤
      objG 𝒰 h𝒰 β γ z - objG 𝒰 h𝒰 β γ (z + (ω ^ m) • (wHat - z)) := by
  have hD : 0 < domainDiamBound V := zero_lt_one.trans (one_lt_domainDiamBound V)
  let r := min (effStepRadius 𝒰 h𝒰 β γ ω η / domainDiamBound V)
    (effStepRadius 𝒰 h𝒰 β γ ω η * (1 - σ) * etaGap 𝒰 h𝒰 β γ ε δ η z / domainDiamBound V)
  have hstep : 0 < etaGap 𝒰 h𝒰 β γ ε δ η z → r ≤ ω ^ m := fun hgap ↦ by
    rcases m with _ | j
    · exact (min_le_left _ _).trans ((pow_zero ω).symm ▸ (div_le_one hD).2 (min_le_left _ _))
    · exact (pow_succ' ω j).symm ▸ (lt_mul_of_not_satisfiesArmijoStep h𝒰 hz hδ hη hη_le hω.1 hσ.2
        hlmo hgap ⟨pow_pos hω.1 j, pow_le_one₀ hω.1.le hω.2.le⟩ (hmin j (Nat.lt_succ_self j))).le
  refine ⟨hstep, ?_⟩; have harm' := satisfiesArmijoStep_iff.1 harm
  rcases eq_or_lt_of_le (etaGap_nonneg 𝒰 h𝒰 β γ hz hδ.le hη.le) with h0 | hpos
  · rw [← h0] at harm' ⊢; linarith
  · linarith [(mul_le_mul_of_nonneg_left (hstep hpos)
      (mul_nonneg hσ.1.le hpos.le)).trans_eq (by ring : _ = σ * ω ^ m * etaGap 𝒰 h𝒰 β γ ε δ η z)]
/-- Running minimum `min_{0 ≤ i ≤ k} etaGap (ηSeq i) (zSeq i)` over the first `k + 1` iterates. -/
noncomputable def bestGap (ε δ : ℝ) (ηSeq : ℕ → ℝ) (zSeq : ℕ → StateVec V) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
    fun i ↦ etaGap 𝒰 h𝒰 β γ ε δ (ηSeq i) (zSeq i)
/-- Definitional unfolding of `bestGap`. -/
theorem bestGap_def (ε δ : ℝ) (ηSeq : ℕ → ℝ) (zSeq : ℕ → StateVec V) (k : ℕ) :
    bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq k = (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
      fun i ↦ etaGap 𝒰 h𝒰 β γ ε δ (ηSeq i) (zSeq i) := by unfold bestGap; rfl
/-- Pointwise bound `bestGap ... k ≤ etaGap ... (ηSeq i) (zSeq i)` for `i ≤ k`. -/
theorem bestGap_le (ε δ : ℝ) (ηSeq : ℕ → ℝ) (zSeq : ℕ → StateVec V) {i k : ℕ} (hi : i ≤ k) :
    bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq k ≤ etaGap 𝒰 h𝒰 β γ ε δ (ηSeq i) (zSeq i) := by
  rw [bestGap_def]; exact Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
/-- Nonnegativity of `bestGap` when the first `k + 1` iterates are feasible with `0 ≤ δ, ηSeq i`. -/
theorem bestGap_nonneg {ε δ : ℝ} {ηSeq : ℕ → ℝ} {zSeq : ℕ → StateVec V} {k : ℕ}
    (hz : ∀ i ≤ k, zSeq i ∈ feasibleDomain V ε) (hδ : 0 ≤ δ) (hη : ∀ i ≤ k, 0 ≤ ηSeq i) :
    0 ≤ bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq k := by
  rw [bestGap_def, Finset.le_inf'_iff]; intro i hi
  exact etaGap_nonneg 𝒰 h𝒰 β γ (hz i (Nat.lt_succ_iff.1 (mem_range.1 hi))) hδ
    (hη i (Nat.lt_succ_iff.1 (mem_range.1 hi)))
variable {𝒰 β γ} in
private lemma sum_step_descent_le [Nonempty V] {ε δ ω σ : ℝ} {ηSeq rSeq : ℕ → ℝ}
    {zSeq : ℕ → StateVec V} {zStar : StateVec V} (hδ : 0 < δ) (hω : ω ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hseq : IsArmijoFWSeq 𝒰 h𝒰 β γ ε δ ω σ ηSeq zSeq)
    (hmin : IsMinOn (objG 𝒰 h𝒰 β γ) (feasibleDomain V ε) zStar) (k : ℕ)
    (hη_pos : ∀ i ≤ k, 0 < ηSeq i) (hη_le : ∀ i ≤ k, ηSeq i ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε))
    (hr0 : ∀ i ≤ k, 0 ≤ rSeq i) (hr : ∀ i ≤ k, rSeq i ≤ effStepRadius 𝒰 h𝒰 β γ ω (ηSeq i)) :
    (∑ i ∈ Finset.range (k + 1), rSeq i) * bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq k *
      min 1 ((1 - σ) * bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq k) ≤
      domainDiamBound V * (objG 𝒰 h𝒰 β γ (zSeq 0) - objG 𝒰 h𝒰 β γ zStar) / σ := by
  have hz_mem := hseq.mem_feasibleDomain hω.1.le hω.2.le
  let D := domainDiamBound V; have hD : 0 < D := zero_lt_one.trans (one_lt_domainDiamBound V)
  have h1σ : 0 < 1 - σ := sub_pos.2 hσ.2; let c := bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq k
  have hc_nn := bestGap_nonneg 𝒰 h𝒰 β γ (fun i _ ↦ hz_mem i) hδ.le fun i hi ↦ (hη_pos i hi).le
  have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (k + 1)) ↦ by
    have hik := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hci := bestGap_le 𝒰 h𝒰 β γ ε δ ηSeq zSeq hik
    have hEff_i := effStepRadius_pos 𝒰 h𝒰 β γ hω.1 (hη_pos i hik)
    obtain ⟨wHat, m, hlmo, harm, hmin_m, hnext⟩ :=
      (isArmijoFWSeq_def 𝒰 h𝒰 β γ ε δ ω σ ηSeq zSeq ▸ hseq).2 i
    have hd := hnext ▸ (armijo_step_ge 𝒰 h𝒰 β γ ε (hz_mem i) hδ (hη_pos i hik) (hη_le i hik)
      hω hσ hlmo harm hmin_m).2
    have hdiv := div_le_div_of_nonneg_right (hr i hik) hD.le
    have hmin_le : rSeq i / D * min 1 ((1 - σ) * c) ≤ min (effStepRadius 𝒰 h𝒰 β γ ω (ηSeq i) / D)
        (effStepRadius 𝒰 h𝒰 β γ ω (ηSeq i) * (1 - σ) * etaGap 𝒰 h𝒰 β γ ε δ (ηSeq i) (zSeq i) / D) :=
      le_min ((mul_le_of_le_one_right (div_nonneg (hr0 i hik) hD.le) (min_le_left _ _)).trans hdiv)
        ((mul_le_mul hdiv ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hci h1σ.le))
          (le_min zero_le_one (mul_nonneg h1σ.le hc_nn))
          (div_nonneg hEff_i.le hD.le)).trans_eq (by ring))
    exact (by ring : (σ / D * c * min 1 ((1 - σ) * c)) * rSeq i =
      σ * c * (rSeq i / D * min 1 ((1 - σ) * c))).trans_le
      ((mul_le_mul (mul_le_mul_of_nonneg_left hci hσ.1.le) hmin_le
        (mul_nonneg (div_nonneg (hr0 i hik) hD.le) (le_min zero_le_one (mul_nonneg h1σ.le hc_nn)))
        (mul_nonneg hσ.1.le (hc_nn.trans hci))).trans hd)
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i ↦ objG 𝒰 h𝒰 β γ (zSeq i)) (k + 1)] at hsum
  rw [le_div_iff₀ hσ.1]
  have hmulD := mul_le_mul_of_nonneg_left
    (hsum.trans (sub_le_sub_left (hmin (hz_mem (k + 1))) _)) hD.le
  have hring : D * ((σ / D * c * min 1 ((1 - σ) * c)) * ∑ i ∈ Finset.range (k + 1), rSeq i) =
    (∑ i ∈ Finset.range (k + 1), rSeq i) * c * min 1 ((1 - σ) * c) * σ := by field_simp [hD.ne']
  linarith
/-- Fixed-`η` convergence rate, asymptotic convergence `bestGap → 0`, and explicit `O(1 / (η ξ²))`
iteration complexity to reach an `(η, ξ)`-Goldstein stationary point. -/
theorem thm_alg_conv [Nonempty V] (ε : ℝ) {δ η ω σ : ℝ} {zSeq : ℕ → StateVec V}
    {zStar : StateVec V} (hδ : 0 < δ) (hη : 0 < η)
    (hη_le : η ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε)) (hω : ω ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hseq : IsArmijoFWSeq 𝒰 h𝒰 β γ ε δ ω σ (fun _ ↦ η) zSeq)
    (hmin : IsMinOn (objG 𝒰 h𝒰 β γ) (feasibleDomain V ε) zStar) :
    let D := domainDiamBound V; let ηEff := effStepRadius 𝒰 h𝒰 β γ ω η
    let ρ := D * (objG 𝒰 h𝒰 β γ (zSeq 0) - objG 𝒰 h𝒰 β γ zStar) / σ
    (∀ k : ℕ, bestGap 𝒰 h𝒰 β γ ε δ (fun _ ↦ η) zSeq k ≤
      if (k : ℝ) < ρ * (1 - σ) / ηEff - 1 then ρ / (((k : ℝ) + 1) * ηEff)
      else Real.sqrt (ρ / (((k : ℝ) + 1) * (1 - σ) * ηEff))) ∧
    Tendsto (bestGap 𝒰 h𝒰 β γ ε δ (fun _ ↦ η) zSeq) atTop (𝓝 0) ∧
    (∀ ξ : ℝ, 0 < ξ → ∃ i ≤ Nat.ceil (max (ρ / (ηEff * ξ)) (ρ / ((1 - σ) * ηEff * ξ ^ 2))),
      IsGoldsteinStationary 𝒰 h𝒰 β γ ε δ η ξ (zSeq i)) := by
  intro D ηEff ρ; have hηEff : 0 < ηEff := effStepRadius_pos 𝒰 h𝒰 β γ hω.1 hη
  have h1σ : 0 < 1 - σ := sub_pos.2 hσ.2; have hz_mem := hseq.mem_feasibleDomain hω.1.le hω.2.le
  let bg := bestGap 𝒰 h𝒰 β γ ε δ (fun _ ↦ η) zSeq
  have htele : ∀ k : ℕ, (((k : ℝ) + 1) * ηEff) * bg k * min 1 ((1 - σ) * bg k) ≤ ρ := fun k ↦ by
    simpa [bg, Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
      sum_step_descent_le h𝒰 hδ hω hσ hseq hmin k (fun _ _ ↦ hη) (fun _ _ ↦ hη_le)
        (fun _ _ ↦ hηEff.le) (fun _ _ ↦ le_rfl)
  have hrate : ∀ k : ℕ, bg k ≤ if (k : ℝ) < ρ * (1 - σ) / ηEff - 1 then ρ / (((k : ℝ) + 1) * ηEff)
      else Real.sqrt (ρ / (((k : ℝ) + 1) * (1 - σ) * ηEff)) := fun k ↦ by
    have h2 := (le_ite_of_mul_min_le (mul_pos (by positivity) hηEff) h1σ (htele k)).2
    have hiff : (((k : ℝ) + 1) * ηEff < ρ * (1 - σ)) ↔ (k : ℝ) < ρ * (1 - σ) / ηEff - 1 := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hηEff]
    simpa only [hiff, show (1 - σ) * (((k : ℝ) + 1) * ηEff) = ((k : ℝ) + 1) * (1 - σ) * ηEff
      by ring] using h2
  have hA_top : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * ηEff) atTop atTop :=
    Filter.tendsto_atTop.2 fun M ↦ (eventually_ge_atTop (Nat.ceil (M / ηEff))).mono fun k hk ↦
      (div_le_iff₀ hηEff).1 (by linarith [(Nat.le_ceil _).trans (Nat.cast_le.2 hk)])
  refine ⟨hrate, tendsto_zero_of_mul_min_le h1σ (fun _ ↦ by positivity) hA_top
    (fun _ ↦ bestGap_nonneg 𝒰 h𝒰 β γ (fun i _ ↦ hz_mem i) hδ.le (fun _ _ ↦ hη.le)) htele,
    fun ξ hξ ↦ ?_⟩
  let K := Nat.ceil (max (ρ / (ηEff * ξ)) (ρ / ((1 - σ) * ηEff * ξ ^ 2)))
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := K))
    (fun j ↦ etaGap 𝒰 h𝒰 β γ ε δ η (zSeq j))
  refine ⟨i, Nat.lt_succ_iff.1 (mem_range.1 hi_mem), isGoldsteinStationary_iff.2
    ⟨hz_mem i, hi_eq ▸ bestGap_def 𝒰 h𝒰 β γ ε δ _ zSeq K ▸ ?_⟩⟩
  have hr := hrate K; dsimp only [bg] at hr
  have hk1 : max (ρ / (ηEff * ξ)) (ρ / ((1 - σ) * ηEff * ξ ^ 2)) < (K : ℝ) + 1 := by
    linarith [Nat.le_ceil (max (ρ / (ηEff * ξ)) (ρ / ((1 - σ) * ηEff * ξ ^ 2)))]
  split_ifs at hr
  · have hlt1 := (div_lt_iff₀ (mul_pos hηEff hξ)).1 ((le_max_left _ _).trans_lt hk1)
    exact hr.trans ((div_le_iff₀ (mul_pos (by positivity) hηEff)).2
      (by linarith [show ((K : ℝ) + 1) * (ηEff * ξ) = ξ * (((K : ℝ) + 1) * ηEff) by ring]))
  · have hlt2 := (div_lt_iff₀ (by positivity)).1 ((le_max_right _ _).trans_lt hk1)
    exact hr.trans (Real.sqrt_le_iff.2 ⟨hξ.le, (div_le_iff₀ (by positivity)).2
      (by linarith [show ((K : ℝ) + 1) * ((1 - σ) * ηEff * ξ ^ 2) =
        ξ ^ 2 * (((K : ℝ) + 1) * (1 - σ) * ηEff) by ring])⟩)
/-- Extreme-point reduction of inner maximization over `clarkeSubdiffG` to `activeMatrices`. -/
theorem sSup_inner_clarkeSubdiffG_eq_sup' (z v : StateVec V) :
    sSup ((fun h : StateVec V ↦ ⟪h, v⟫) '' clarkeSubdiffG 𝒰 h𝒰 β γ z) =
      (activeMatrices 𝒰 h𝒰 β γ z).sup' (activeMatrices_nonempty 𝒰 h𝒰 β γ z)
        (fun G ↦ ⟪gradG β γ G z, v⟫) :=
  clarkeSubdiffG_eq_convexHull 𝒰 h𝒰 β γ z ▸
    sSup_inner_convexHull_gradG_eq_sup' β γ (activeMatrices_nonempty 𝒰 h𝒰 β γ z) z v
/-- Clarke dual gap `c(z)` on `feasibleDomain V ε`. -/
noncomputable def clarkeDualGap (ε : ℝ) (z : StateVec V) : ℝ := - sInf ((fun w ↦
  sSup ((fun h ↦ ⟪h, w - z⟫) '' clarkeSubdiffG 𝒰 h𝒰 β γ z)) '' feasibleDomain V ε)
/-- Definitional unfolding of `clarkeDualGap`. -/
theorem clarkeDualGap_def (ε : ℝ) (z : StateVec V) : clarkeDualGap 𝒰 h𝒰 β γ ε z = - sInf ((fun w ↦
    sSup ((fun h ↦ ⟪h, w - z⟫) '' clarkeSubdiffG 𝒰 h𝒰 β γ z)) '' feasibleDomain V ε) := by
  unfold clarkeDualGap; rfl
/-- Nonnegativity `0 ≤ clarkeDualGap 𝒰 h𝒰 β γ ε z` on `feasibleDomain V ε`. -/
theorem clarkeDualGap_nonneg {ε : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε) :
    0 ≤ clarkeDualGap 𝒰 h𝒰 β γ ε z := by
  have heq : clarkeDualGap 𝒰 h𝒰 β γ ε z = etaGap 𝒰 h𝒰 β γ ε 0 0 z := by
    rw [clarkeDualGap_def, etaGap_def]
    simp_rw [etaSubdiff_zero_eq_clarkeSubdiffG 𝒰 h𝒰 β γ hz le_rfl]
  exact heq ▸ etaGap_nonneg 𝒰 h𝒰 β γ hz le_rfl le_rfl
/-- Monotonicity `etaGap 𝒰 h𝒰 β γ ε δ η z ≤ clarkeDualGap 𝒰 h𝒰 β γ ε z` (`0 ≤ δ`, `0 ≤ η`). -/
theorem etaGap_le_clarkeDualGap {ε δ η : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) : etaGap 𝒰 h𝒰 β γ ε δ η z ≤ clarkeDualGap 𝒰 h𝒰 β γ ε z := by
  have hc_eq : clarkeDualGap 𝒰 h𝒰 β γ ε z = etaGap 𝒰 h𝒰 β γ ε δ 0 z := by
    rw [clarkeDualGap_def, etaGap_def]; simp_rw [etaSubdiff_zero_eq_clarkeSubdiffG 𝒰 h𝒰 β γ hz hδ]
  rw [hc_eq, etaGap_def, etaGap_def, neg_le_neg_iff]; refine le_csInf ⟨_, z, hz, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  refine (csInf_le (bddBelow_image_etaSubdiff 𝒰 h𝒰 β γ hz hδ le_rfl) ⟨w, hw, rfl⟩).trans ?_
  dsimp only; rw [sSup_inner_etaSubdiff_eq_sup' 𝒰 h𝒰 β γ hz hδ le_rfl,
    sSup_inner_etaSubdiff_eq_sup' 𝒰 h𝒰 β γ hz hδ hη]
  exact Finset.sup'_le _ _ fun G hG ↦
    Finset.le_sup' (fun H ↦ ⟪gradG β γ H z, w - z⟫) (approxLocalActiveSet_mono 𝒰 h𝒰 β γ ε δ hη z hG)
/-- For `z ∈ feasibleDomain V ε`, Clarke stationarity is equivalent to `clarkeDualGap z = 0`. -/
theorem isClarkeStationary_iff_clarkeDualGap_eq_zero {ε : ℝ} {z : StateVec V}
    (hz : z ∈ feasibleDomain V ε) :
    IsClarkeStationary 𝒰 h𝒰 β γ ε z ↔ clarkeDualGap 𝒰 h𝒰 β γ ε z = 0 := by
  rw [isClarkeStationary_iff]
  have hbdd : BddBelow ((fun w ↦
      sSup ((fun h ↦ ⟪h, w - z⟫) '' clarkeSubdiffG 𝒰 h𝒰 β γ z)) '' feasibleDomain V ε) := by
    simpa only [etaSubdiff_zero_eq_clarkeSubdiffG 𝒰 h𝒰 β γ hz le_rfl] using
      bddBelow_image_etaSubdiff 𝒰 h𝒰 β γ hz (δ := 0) le_rfl le_rfl
  refine ⟨fun ⟨_, hall⟩ ↦ le_antisymm ?_ (clarkeDualGap_nonneg 𝒰 h𝒰 β γ hz), fun h0 ↦ ⟨hz, ?_⟩⟩
  · rw [clarkeDualGap_def, neg_nonpos]
    exact le_csInf ⟨_, z, hz, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hall w hw)
  · intro w hw; have hinf : sInf ((fun u ↦
        sSup ((fun h ↦ ⟪h, u - z⟫) '' clarkeSubdiffG 𝒰 h𝒰 β γ z)) '' feasibleDomain V ε) = 0 := by
      rw [clarkeDualGap_def] at h0; linarith
    exact hinf ▸ csInf_le hbdd ⟨w, hw, rfl⟩
private lemma isLocallyLipschitzAt_objG (z : StateVec V) :
    VariationalAnalysis.IsLocallyLipschitzAt (objG 𝒰 h𝒰 β γ) z := by
  let L := gradLipschitzConst 𝒰 h𝒰 β γ; have hL := gradLipschitzConst_nonneg 𝒰 h𝒰 β γ
  let M := L * (‖z‖ + 2)
  refine ⟨M, by positivity, Metric.ball z 1, Metric.ball_mem_nhds z zero_lt_one,
    fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hle : ∀ u₁ ∈ Metric.ball z 1, ∀ u₂ ∈ Metric.ball z 1,
      objG 𝒰 h𝒰 β γ u₁ - objG 𝒰 h𝒰 β γ u₂ ≤ M * ‖u₁ - u₂‖ := fun u₁ hu₁ u₂ hu₂ ↦ by
    rw [sub_le_iff_le_add, objG_le_iff]; intro G hG
    have ht := (hasLipschitzGrad_gU h𝒰 β γ hG).apply_le_add_inner_add_div_norm_sq u₂ u₁
    have hg0 := norm_gradG_sub_le_gradLipschitzConst h𝒰 β γ hG u₂ 0
    rw [show gradG β γ G 0 = 0 by simpa using gradG_smul β γ G 0 0, sub_zero, sub_zero] at hg0
    have hu₂_le : ‖u₂‖ ≤ ‖z‖ + 1 := by
      linarith [norm_sub_norm_le u₂ z, dist_eq_norm u₂ z ▸ Metric.mem_ball.1 hu₂]
    have h12 : ‖u₁ - u₂‖ ≤ 2 := by
      linarith [dist_eq_norm u₁ u₂ ▸ dist_triangle_right u₁ u₂ z,
        Metric.mem_ball.1 hu₁, Metric.mem_ball.1 hu₂]
    have hinn := (real_inner_le_norm _ (u₁ - u₂)).trans (mul_le_mul_of_nonneg_right
      (hg0.trans (mul_le_mul_of_nonneg_left hu₂_le hL)) (norm_nonneg _))
    have hrem := (mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg (u₁ - u₂)] : ‖u₁ - u₂‖ ^ 2 ≤ 2 * ‖u₁ - u₂‖)
      (div_nonneg hL zero_le_two)).trans_eq (by ring : L / 2 * (2 * ‖u₁ - u₂‖) = L * ‖u₁ - u₂‖)
    have hM_eq : L * (‖z‖ + 1) * ‖u₁ - u₂‖ + L * ‖u₁ - u₂‖ = M * ‖u₁ - u₂‖ := by
      dsimp only [M]; ring
    dsimp only [L] at *; linarith [gU_le_objG h𝒰 β γ hG u₂]
  rw [abs_sub_le_iff]; exact ⟨hle y₁ hy₁ y₂ hy₂, norm_sub_rev y₂ y₁ ▸ hle y₂ hy₂ y₁ hy₁⟩
/-- Normal-cone Fermat inclusion `0 ∈ clarkeSubdiffG z + convexNormalCone (feasibleDomain V ε) z`
at any constrained local minimizer of `objG`. -/
theorem zero_mem_clarkeSubdiffG_add_convexNormalCone_of_isLocalMinOn {ε : ℝ} {z : StateVec V}
    (hz : z ∈ feasibleDomain V ε) (hmin : IsLocalMinOn (objG 𝒰 h𝒰 β γ) (feasibleDomain V ε) z) :
    (0 : StateVec V) ∈ clarkeSubdiffG 𝒰 h𝒰 β γ z +
      VariationalAnalysis.convexNormalCone (feasibleDomain V ε) z :=
  clarkeSubdiffG_def 𝒰 h𝒰 β γ z ▸
    VariationalAnalysis.zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn
      (convex_feasibleDomain ε) hz (isLocallyLipschitzAt_objG 𝒰 h𝒰 β γ z) hmin
/-- Every constrained local minimizer of `objG` on `feasibleDomain V ε` is Clarke stationary. -/
theorem isClarkeStationary_of_isLocalMinOn {ε : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε)
    (hmin : IsLocalMinOn (objG 𝒰 h𝒰 β γ) (feasibleDomain V ε) z) :
    IsClarkeStationary 𝒰 h𝒰 β γ ε z := by
  obtain ⟨g, hg, n, hn, hgn⟩ := Set.mem_add.1
    (zero_mem_clarkeSubdiffG_add_convexNormalCone_of_isLocalMinOn 𝒰 h𝒰 β γ hz hmin)
  refine isClarkeStationary_iff.2 ⟨hz, fun w hw ↦ ?_⟩
  have hn_le := (VariationalAnalysis.mem_convexNormalCone_iff.1 hn).2 w hw
  rw [eq_neg_of_add_eq_zero_right hgn, inner_neg_left] at hn_le
  have hcomp : IsCompact ((fun h : StateVec V ↦ ⟪h, w - z⟫) '' clarkeSubdiffG 𝒰 h𝒰 β γ z) :=
    (isCompact_clarkeSubdiffG 𝒰 h𝒰 β γ z).image
      (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)
  linarith [le_csSup hcomp.bddAbove ⟨g, hg, rfl⟩]
private lemma effStepRadius_div_rpow_le (ω η₀ : ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hEff_nn : 0 ≤ effStepRadius 𝒰 h𝒰 β γ ω η₀) :
    effStepRadius 𝒰 h𝒰 β γ ω η₀ / p ≤ effStepRadius 𝒰 h𝒰 β γ ω (η₀ / p) := by
  have hle_self := div_le_self hEff_nn hp; rw [effStepRadius_def 𝒰 h𝒰 β γ ω (η₀ / p)]
  exact le_min (hle_self.trans (min_le_left _ _)) (le_min
    ((div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (zero_lt_one.trans_le hp).le).trans_eq (by ring))
    (hle_self.trans ((min_le_right _ _).trans (min_le_right _ _))))
variable {𝒰 β γ} in
private lemma tele_rpow_bestGap [Nonempty V] {ε δ η₀ a τ ω σ : ℝ} {zSeq : ℕ → StateVec V}
    {zStar : StateVec V} (ha : 1 ≤ a) (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hη₀_le : η₀ ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε)) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hseq : IsArmijoFWSeq 𝒰 h𝒰 β γ ε δ ω σ (fun k : ℕ ↦ η₀ / ((a + (k : ℝ)) ^ τ)) zSeq)
    (hmin : IsMinOn (objG 𝒰 h𝒰 β γ) (feasibleDomain V ε) zStar) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), 1 / ((a + (i : ℝ)) ^ τ)) *
      bestGap 𝒰 h𝒰 β γ ε δ (fun j : ℕ ↦ η₀ / ((a + (j : ℝ)) ^ τ)) zSeq k *
      min 1 ((1 - σ) * bestGap 𝒰 h𝒰 β γ ε δ (fun j : ℕ ↦ η₀ / ((a + (j : ℝ)) ^ τ)) zSeq k) ≤
      domainDiamBound V * (objG 𝒰 h𝒰 β γ (zSeq 0) - objG 𝒰 h𝒰 β γ zStar) /
        (σ * effStepRadius 𝒰 h𝒰 β γ ω η₀) := by
  have hp_ge1 : ∀ i : ℕ, 1 ≤ (a + (i : ℝ)) ^ τ := fun i ↦
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) i]) hτ.1.le
  have hηEff₀ : 0 < effStepRadius 𝒰 h𝒰 β γ ω η₀ := effStepRadius_pos 𝒰 h𝒰 β γ hω.1 hη₀
  have hsum := sum_step_descent_le h𝒰 hδ hω hσ hseq hmin k
    (fun i _ ↦ div_pos hη₀ (zero_lt_one.trans_le (hp_ge1 i)))
    (fun i _ ↦ (div_le_self hη₀.le (hp_ge1 i)).trans hη₀_le)
    (fun i _ ↦ mul_nonneg hηEff₀.le (by positivity))
    (rSeq := fun i ↦ effStepRadius 𝒰 h𝒰 β γ ω η₀ * (1 / ((a + (i : ℝ)) ^ τ))) fun i _ ↦ by
      simpa only [mul_one_div] using effStepRadius_div_rpow_le 𝒰 h𝒰 β γ ω η₀ (hp_ge1 i) hηEff₀.le
  rw [← Finset.mul_sum] at hsum; rw [← div_div]
  exact (le_div_iff₀' hηEff₀).2 (by simpa only [mul_assoc] using hsum)
/-- Existence of a Clarke stationary accumulation point for any `IsArmijoFWSeq` run with
diminishing radii `η_k = η₀ / (1 + k) ^ τ` (`τ ∈ (0, 1)`). -/
theorem exists_accumulation_isClarkeStationary [Nonempty V] (ε : ℝ) {δ η₀ τ ω σ : ℝ}
    {zSeq : ℕ → StateVec V} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hη₀_le : η₀ ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε)) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hseq : IsArmijoFWSeq 𝒰 h𝒰 β γ ε δ ω σ (fun k : ℕ ↦ η₀ / ((1 + (k : ℝ)) ^ τ)) zSeq) :
    ∃ (zAcc : StateVec V) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (zSeq ∘ φ) atTop (𝓝 zAcc) ∧ IsClarkeStationary 𝒰 h𝒰 β γ ε zAcc := by
  classical
  let ηSeq : ℕ → ℝ := fun k ↦ η₀ / ((1 + (k : ℝ)) ^ τ)
  have hz_mem := hseq.mem_feasibleDomain hω.1.le hω.2.le
  obtain ⟨zStar, _, hminStar⟩ := (isCompact_feasibleDomain ε).exists_isMinOn
    ⟨zSeq 0, hz_mem 0⟩ (continuous_objG 𝒰 h𝒰 β γ).continuousOn
  have hη_pos : ∀ k, 0 < ηSeq k := fun k ↦
    div_pos hη₀ (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) τ)
  have hfreq : ∀ ε₀ : ℝ, 0 < ε₀ →
      ∃ᶠ i in atTop, etaGap 𝒰 h𝒰 β γ ε δ (ηSeq i) (zSeq i) < ε₀ := fun ε₀ hε₀ ↦ by
    rw [Filter.frequently_atTop]; intro K; let a : ℝ := 1 + (K : ℝ)
    have ha : 1 ≤ a := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) K]
    have hη_shift : (fun j : ℕ ↦ ηSeq (K + j)) = fun j : ℕ ↦ η₀ / ((a + (j : ℝ)) ^ τ) :=
      funext fun j ↦ by dsimp only [ηSeq, a]; congr 2; push_cast; ring
    have hseq' : IsArmijoFWSeq 𝒰 h𝒰 β γ ε δ ω σ (fun j : ℕ ↦ η₀ / ((a + (j : ℝ)) ^ τ))
        (fun j ↦ zSeq (K + j)) := hη_shift ▸ isArmijoFWSeq_def 𝒰 h𝒰 β γ ε δ ω σ _ _ ▸
      ⟨hz_mem K, fun j ↦ by simpa only [Nat.add_assoc] using
        (isArmijoFWSeq_def 𝒰 h𝒰 β γ ε δ ω σ ηSeq zSeq ▸ hseq).2 (K + j)⟩
    have hA_nn : ∀ k : ℕ, 0 ≤ ∑ i ∈ Finset.range (k + 1), 1 / ((a + (i : ℝ)) ^ τ) := fun _ ↦
      Finset.sum_nonneg fun i _ ↦ one_div_nonneg.2
        (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]) τ)
    have hlim := tendsto_zero_of_mul_min_le (sub_pos.2 hσ.2) hA_nn (tendsto_rpow_sum_atTop ha hτ)
      (fun _ ↦ bestGap_nonneg 𝒰 h𝒰 β γ (fun j _ ↦ hz_mem (K + j)) hδ.le fun j _ ↦
        congr_fun hη_shift j ▸ (hη_pos (K + j)).le)
      (tele_rpow_bestGap h𝒰 ha hδ hη₀ hη₀_le hτ hω hσ hseq' hminStar)
    obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hε₀)).exists
    rw [← hη_shift, bestGap_def, Finset.inf'_lt_iff] at hm
    obtain ⟨j, _, hj⟩ := hm; exact ⟨K + j, Nat.le_add_right K j, hj⟩
  have hcl : MapClusterPt (0 : ℝ) atTop (fun i ↦ etaGap 𝒰 h𝒰 β γ ε δ (ηSeq i) (zSeq i)) := by
    rw [mapClusterPt_iff_frequently]; intro s hs; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hs
    exact (hfreq r hr).mono fun i hi ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (etaGap_nonneg 𝒰 h𝒰 β γ (hz_mem i) hδ.le (hη_pos i).le)]; exact hi)
  obtain ⟨φ₁, hφ₁_mono, hgap_φ₁⟩ := hcl.tendsto_subseq
  obtain ⟨zAcc, hzAcc, φ₂, hφ₂_mono, hz_tendsto⟩ :=
    (isCompact_feasibleDomain ε).tendsto_subseq (fun m ↦ hz_mem (φ₁ m))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂; have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hgap_φ := hgap_φ₁.comp hφ₂_mono.tendsto_atTop
  have hη_tendsto : Tendsto (fun m ↦ ηSeq (φ m)) atTop (𝓝 0) := by
    have heq : ηSeq = fun k : ℕ ↦ η₀ * (((k : ℝ) + 1) ^ (-τ)) := funext fun k ↦ by
      dsimp only [ηSeq]; rw [add_comm (1 : ℝ), Real.rpow_neg (by positivity), div_eq_mul_inv]
    have hbase : Tendsto ηSeq atTop (𝓝 0) := by
      rw [heq, show (0 : ℝ) = η₀ * 0 by ring]
      exact ((tendsto_rpow_neg_atTop hτ.1).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul η₀
    exact hbase.comp hφ_mono.tendsto_atTop
  refine ⟨zAcc, φ, hφ_mono, hz_tendsto, isClarkeStationary_iff.2 ⟨hzAcc, fun w hw ↦ ?_⟩⟩
  choose Gm hGm hGm_eq using fun m ↦ Finset.exists_mem_eq_sup'
    (approxLocalActiveSet_nonempty 𝒰 h𝒰 β γ (hz_mem (φ m)) hδ.le (hη_pos (φ m)).le)
    fun G ↦ ⟪gradG β γ G (zSeq (φ m)), w - zSeq (φ m)⟫
  obtain ⟨hAcc, _, ψ, hψ_mono, hh_lim⟩ := (isCompact_closedBall (0 : StateVec V)
    (lipschitzConst 𝒰 h𝒰 β γ ε)).tendsto_subseq (x := fun m ↦ gradG β γ (Gm m) (zSeq (φ m)))
    fun m ↦ Metric.mem_closedBall.2 ((dist_zero_right _).trans_le (norm_gradG_le_lipschitzConst
      h𝒰 β γ (approxLocalActiveSet_subset 𝒰 h𝒰 β γ ε δ _ _ (hGm m)) (hz_mem (φ m))))
  have hhAcc : hAcc ∈ clarkeSubdiffG 𝒰 h𝒰 β γ zAcc := by
    rw [← (prop_goldstein_subdiff_iInter 𝒰 h𝒰 β γ hzAcc hδ.le).2, Set.mem_iInter₂]
    intro r hr
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((hη_tendsto.comp hψ_mono.tendsto_atTop).eventually
      (gt_mem_nhds (lt_min hr (hη₀.trans_le hη₀_le))))
    exact etaSubdiff_mono 𝒰 h𝒰 β γ ε δ (min_le_left _ _) zAcc
      (prop_goldstein_subdiff_upper_semicont 𝒰 h𝒰 β γ ε hδ (min_le_right _ _)
        (fun k ↦ hz_mem (φ (ψ (k + N))))
        ((hz_tendsto.comp hψ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat N))
        (fun k ↦ etaSubdiff_mono 𝒰 h𝒰 β γ ε δ (hN (k + N) (Nat.le_add_left N k)).le _
          (gradG_mem_etaSubdiff (hGm (ψ (k + N))))) (hh_lim.comp (tendsto_add_atTop_nat N)))
  have h0_le : 0 ≤ ⟪hAcc, w - zAcc⟫ := le_of_tendsto_of_tendsto
    (by simpa using (hgap_φ.comp hψ_mono.tendsto_atTop).neg)
    (hh_lim.inner (tendsto_const_nhds.sub (hz_tendsto.comp hψ_mono.tendsto_atTop))) <|
    Eventually.of_forall fun k ↦ by
      have hinf := csInf_le (bddBelow_image_etaSubdiff 𝒰 h𝒰 β γ (hz_mem (φ (ψ k))) hδ.le
        (hη_pos (φ (ψ k))).le) ⟨w, hw, rfl⟩
      rw [etaGap_def, neg_neg]
      exact hinf.trans_eq ((sSup_inner_etaSubdiff_eq_sup' 𝒰 h𝒰 β γ (hz_mem (φ (ψ k))) hδ.le
        (hη_pos (φ (ψ k))).le _).trans (hGm_eq (ψ k)))
  have hcomp : IsCompact ((fun h : StateVec V ↦ ⟪h, w - zAcc⟫) '' clarkeSubdiffG 𝒰 h𝒰 β γ zAcc) :=
    (isCompact_clarkeSubdiffG 𝒰 h𝒰 β γ zAcc).image
      (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)
  exact h0_le.trans (le_csSup hcomp.bddAbove ⟨hAcc, hhAcc, rfl⟩)
/-- Diminishing-`η_k` convergence (`η_k = η₀ / (1 + k) ^ τ`, `0 < τ < 1`): two-branch rate bounds,
`O((k + 1)^{-(1 - τ) / 2})` convergence of `bestGap`, and Clarke stationary accumulation point. -/
theorem thm_final_convergence [Nonempty V] (ε : ℝ) {δ η₀ τ ω σ : ℝ} {zSeq : ℕ → StateVec V}
    {zStar : StateVec V} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hη₀_le : η₀ ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε)) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hω : ω ∈ Set.Ioo (0 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hseq : IsArmijoFWSeq 𝒰 h𝒰 β γ ε δ ω σ (fun k : ℕ ↦ η₀ / ((1 + (k : ℝ)) ^ τ)) zSeq)
    (hmin : IsMinOn (objG 𝒰 h𝒰 β γ) (feasibleDomain V ε) zStar) :
    let ηSeq : ℕ → ℝ := fun k ↦ η₀ / ((1 + (k : ℝ)) ^ τ)
    let ηEff₀ := effStepRadius 𝒰 h𝒰 β γ ω η₀; let D := domainDiamBound V
    let ρ := D * (objG 𝒰 h𝒰 β γ (zSeq 0) - objG 𝒰 h𝒰 β γ zStar) / (σ * ηEff₀)
    let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), 1 / (((i : ℝ) + 1) ^ τ)
    (∀ k : ℕ, (((k : ℝ) + 2) ^ (1 - τ) - 1) / (1 - τ) ≤ S k) ∧
    (∀ k : ℕ, bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq k ≤
      if 1 < (1 - σ) * bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq k then ρ / S k
      else Real.sqrt (ρ / ((1 - σ) * S k))) ∧
    (∀ k : ℕ, bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq k ≤
      if S k < ρ * (1 - σ) then ρ / S k else Real.sqrt (ρ / ((1 - σ) * S k))) ∧
    (∃ C > 0, ∀ k : ℕ, bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq k ≤
      C * (((k : ℝ) + 1) ^ (-((1 - τ) / 2)))) ∧
    Tendsto (bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq) atTop (𝓝 0) ∧
    (∃ (zAcc : StateVec V) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (zSeq ∘ φ) atTop (𝓝 zAcc) ∧ IsClarkeStationary 𝒰 h𝒰 β γ ε zAcc) := by
  intro ηSeq ηEff₀ D ρ S; have hz_mem := hseq.mem_feasibleDomain hω.1.le hω.2.le
  have hη_pos : ∀ k, 0 < ηSeq k := fun k ↦
    div_pos hη₀ (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) τ)
  have hD : 0 < D := zero_lt_one.trans (one_lt_domainDiamBound V)
  have hηEff₀ : 0 < ηEff₀ := effStepRadius_pos 𝒰 h𝒰 β γ hω.1 hη₀
  have h1σ : 0 < 1 - σ := sub_pos.2 hσ.2
  have hρ_nn : 0 ≤ ρ :=
    div_nonneg (mul_nonneg hD.le (sub_nonneg.2 (hmin (hz_mem 0)))) (mul_pos hσ.1 hηEff₀).le
  have hS_eq : (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), 1 / (((1 : ℝ) + (i : ℝ)) ^ τ)) = S :=
    funext fun k ↦ Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]
  let bg := bestGap 𝒰 h𝒰 β γ ε δ ηSeq zSeq
  have htele : ∀ k : ℕ, S k * bg k * min 1 ((1 - σ) * bg k) ≤ ρ := fun k ↦
    congr_fun hS_eq k ▸ tele_rpow_bestGap h𝒰 le_rfl hδ hη₀ hη₀_le hτ hω hσ hseq hmin k
  have hS_pos : ∀ k : ℕ, 0 < S k := fun k ↦
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (rpow_le_harmonic_rpow_sum hτ.1.le k)
  have hbranches := fun k ↦ le_ite_of_mul_min_le (hS_pos k) h1σ (htele k)
  let C := ρ + Real.sqrt (ρ / (1 - σ)) + 1; have hC_pos : 0 < C := by positivity
  have hrate_C : ∀ k : ℕ, bg k ≤ C * (((k : ℝ) + 1) ^ (-((1 - τ) / 2))) := fun k ↦ by
    let x : ℝ := (k : ℝ) + 1; let q : ℝ := (1 - τ) / 2
    have hx1 : 1 ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1; have hSk := rpow_le_harmonic_rpow_sum hτ.1.le k
    have hxq_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx_pos q
    have hxq_le_S : x ^ q ≤ S k := (Real.rpow_le_rpow_of_exponent_le hx1
      (by dsimp only [q]; linarith [sub_pos.2 hτ.2])).trans hSk
    have hxq_sq : (x ^ q) ^ 2 = x ^ (1 - τ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; dsimp only [q]; ring
    have hbr := (hbranches k).1; split_ifs at hbr
    · exact hbr.trans (((div_le_div_of_nonneg_right
        (by dsimp only [C]; linarith [Real.sqrt_nonneg (ρ / (1 - σ))]) (hS_pos k).le).trans
        (div_le_div_of_nonneg_left hC_pos.le hxq_pos hxq_le_S)).trans_eq
        (by rw [div_eq_mul_inv, Real.rpow_neg hx_pos.le]))
    · rw [← div_div, Real.sqrt_div (div_nonneg hρ_nn h1σ.le)] at hbr
      exact hbr.trans (((div_le_div_of_nonneg_right (by dsimp only [C]; linarith [hρ_nn])
        (Real.sqrt_nonneg _)).trans (div_le_div_of_nonneg_left hC_pos.le hxq_pos
          (Real.le_sqrt_of_sq_le (hxq_sq ▸ hSk)))).trans_eq
        (by rw [div_eq_mul_inv, Real.rpow_neg hx_pos.le]))
  exact ⟨harmonic_rpow_sum_ge hτ, fun k ↦ (hbranches k).1, fun k ↦ (hbranches k).2,
    ⟨C, hC_pos, hrate_C⟩, tendsto_zero_of_mul_min_le h1σ (fun k ↦ (hS_pos k).le)
      (hS_eq ▸ tendsto_rpow_sum_atTop le_rfl hτ)
      (fun _ ↦ bestGap_nonneg 𝒰 h𝒰 β γ (fun i _ ↦ hz_mem i) hδ.le fun i _ ↦ (hη_pos i).le) htele,
    exists_accumulation_isClarkeStationary 𝒰 h𝒰 β γ ε hδ hη₀ hη₀_le hτ hω hσ hseq⟩
end FWMain

/-- Concrete instantiation on `V = Fin 2` with two-graph uncertainty set `{⊥, ⊤}`, `ε = 1 / 2`,
`β = 1`, `γ = 1`, `δ = 1`, `η₀ = 1 / (4 * L)`, `τ = 1 / 2`, `ω = 1 / 2`, and `σ = 1 / 4`,
witnessing that all hypotheses of `thm_alg_conv` and `thm_final_convergence` hold jointly. -/
theorem exists_fin2_armijoFW_witness :
    ∃ (𝒰 : Finset (SimpleGraph (Fin 2))) (h𝒰 : 𝒰.Nonempty), ⊥ ∈ 𝒰 ∧ ⊤ ∈ 𝒰 ∧ 𝒰.card = 2 ∧
      let η₀ : ℝ := 1 / (4 * lipschitzConst 𝒰 h𝒰 1 1 (1 / 2))
      ∃ (zStar : StateVec (Fin 2)) (zSeq₁ zSeq₂ : ℕ → StateVec (Fin 2)),
        zStar ∈ feasibleDomain (Fin 2) (1 / 2) ∧
        IsMinOn (objG 𝒰 h𝒰 1 1) (feasibleDomain (Fin 2) (1 / 2)) zStar ∧
        IsArmijoFWSeq 𝒰 h𝒰 1 1 (1 / 2) 1 (1 / 2) (1 / 4) (fun _ ↦ η₀) zSeq₁ ∧
        Tendsto (bestGap 𝒰 h𝒰 1 1 (1 / 2) 1 (fun _ ↦ η₀) zSeq₁) atTop (𝓝 0) ∧
        IsArmijoFWSeq 𝒰 h𝒰 1 1 (1 / 2) 1 (1 / 2) (1 / 4)
          (fun k ↦ η₀ / ((1 + (k : ℝ)) ^ (1 / 2 : ℝ))) zSeq₂ ∧
        (∃ (zAcc : StateVec (Fin 2)) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (zSeq₂ ∘ φ) atTop (𝓝 zAcc) ∧ IsClarkeStationary 𝒰 h𝒰 1 1 (1 / 2) zAcc) := by
  classical
  have hne : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ :=
    fun h ↦ by simpa using congr_arg (fun G : SimpleGraph (Fin 2) ↦ G.Adj 0 1) h
  let 𝒰 : Finset (SimpleGraph (Fin 2)) := {⊥, ⊤}
  let h𝒰 : 𝒰.Nonempty := Finset.insert_nonempty ⊥ {⊤}
  refine ⟨𝒰, h𝒰, by simp [𝒰], by simp [𝒰], Finset.card_pair hne, ?_⟩; intro η₀
  have hL := lipschitzConst_pos 𝒰 h𝒰 1 1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hη₀_pos : 0 < η₀ := div_pos zero_lt_one (by positivity)
  have hη₀_le : η₀ ≤ 1 / (2 * lipschitzConst 𝒰 h𝒰 1 1 (1 / 2)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨z₀, hz₀⟩ := feasibleDomain_nonempty (V := Fin 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  obtain ⟨zStar, hzStar, hmin⟩ := (isCompact_feasibleDomain (V := Fin 2) (1 / 2)).exists_isMinOn
    ⟨z₀, hz₀⟩ (continuous_objG 𝒰 h𝒰 1 1).continuousOn
  have hω : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hσ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hτ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hp_ge1 : ∀ k : ℕ, 1 ≤ (1 + (k : ℝ)) ^ (1 / 2 : ℝ) := fun k ↦
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
  obtain ⟨zSeq₁, _, hseq₁⟩ := exists_isArmijoFWSeq 𝒰 h𝒰 1 1 (1 / 2) hz₀ zero_lt_one
    (fun _ ↦ hη₀_pos) (fun _ ↦ hη₀_le) hω hσ
  obtain ⟨zSeq₂, _, hseq₂⟩ := exists_isArmijoFWSeq 𝒰 h𝒰 1 1 (1 / 2) hz₀ zero_lt_one
    (fun k ↦ div_pos hη₀_pos (zero_lt_one.trans_le (hp_ge1 k)))
    (fun k ↦ (div_le_self hη₀_pos.le (hp_ge1 k)).trans hη₀_le) hω hσ
  exact ⟨zStar, zSeq₁, zSeq₂, hzStar, hmin, hseq₁,
    (thm_alg_conv 𝒰 h𝒰 1 1 (1 / 2) zero_lt_one hη₀_pos hη₀_le hω hσ hseq₁ hmin).2.1, hseq₂,
    (thm_final_convergence 𝒰 h𝒰 1 1 (1 / 2) zero_lt_one hη₀_pos hη₀_le hτ hω hσ hseq₂
      hmin).2.2.2.2.2⟩
end Papers.arxiv_2601_05644
