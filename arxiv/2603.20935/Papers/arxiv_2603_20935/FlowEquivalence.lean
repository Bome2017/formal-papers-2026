module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20935.Defs
public import Papers.arxiv_2603_20935.BCHDefs
public import Papers.arxiv_2603_20935.PlanarBendixson
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.ProjIcc
import Papers.arxiv_2603_20935.AnalyticFlow
import Papers.arxiv_2603_20935.DynkinUniversal
import Papers.arxiv_2603_20935.JetPullback
import Papers.arxiv_2603_20935.VectorFieldBCH
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Flow Equivalence (Theorem 1), Planar Bendixson–Dulac Criterion (Corollary 1)

All-order Baker–Campbell–Hausdorff–Dynkin flow-equivalence theorem, planar
Bendixson–Dulac periodic-orbit equilibrium criterion (`\label{cor1}`, L261–269 in
`arXiv:2603.20935v3`, which merged `v1` Theorem 2 and Remark 2 into a single Dulac-multiplier
corollary), and a non-commuting planar witness for `arXiv:2603.20935v3`.

## Main declarations

* `bchSwitchedVF_N1`, `thm1_N1_hasSwitchedFlow_iff_hasFlowValue`,
  `thm1_N1_isSwitchedSolution_iff`: exact `N = 1` equivalence for all `τ > 0`.
* `thm1_bch_flow_equivalence`, `thm1_repairedOrder3_flow_equivalence`: all-order BCHD flow
  equivalence and `O(τ^4)` order-`3` comparison (`\eqref{F_general}`).
* `cor1_of_flowEquiv`, `cor1_of_flowEquiv_neg`, `cor1_bch_switched_fixed_iff`,
  `cor1_const_mul_bch_switched_fixed_iff`: `v3` Corollary 1 (`\label{cor1}`, L261–269) and its
  constant Dulac-multiplier specialization (`ρ ≡ ±1`, Section 4.1, L556).
* `thm2_of_flowEquiv`, `thm2_of_flowEquiv_neg`, `rem2_of_flowEquiv`, `rem2_of_flowEquiv_neg`,
  `thm2_bch_switched_fixed_iff`, `rem2_bch_switched_fixed_iff`: `v1` Theorem 2 & Remark 2 names
  kept for downstream compatibility (merged into `\label{cor1}` in `arXiv:2603.20935v3`).
* `thm1_thm2_planar_noncommuting_witness`: concrete non-commuting planar witness.
-/

public section

namespace Papers.arxiv_2603_20935

open Filter MeasureTheory Set
open scoped Asymptotics ContDiff Topology

noncomputable section

/-! ### 1. Exact `N = 1` Equivalence (`\label{thm1}`, L211–213) -/

section ExactN1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `N = 1` and normalized weight `∑ k, α k = 1`, `bchSwitchedVF M α τ f` reduces to
`fun y ↦ τ • f 0 y`. -/
theorem bchSwitchedVF_N1 (M : ℕ) {α : Fin 1 → ℝ} (hsum : ∑ k : Fin 1, α k = 1) (τ : ℝ)
    (f : Fin 1 → E → E) : bchSwitchedVF M α τ f = fun y ↦ τ • f 0 y := by
  have hα0 : α 0 = 1 := by simpa using hsum
  ext y; rw [bchSwitchedVF_apply, List.ofFn_succ, List.ofFn_zero, bchMultiStepVF_singleton,
    hα0, one_mul]

private lemma hasFlowValue_rescaled_iff {D : Set E} {v : E → E} {τ : ℝ} (hτ : 0 < τ)
    {x₀ x₁ : E} : HasFlowValue D v τ x₀ x₁ ↔ HasFlowValue D (fun y ↦ τ • v y) 1 x₀ x₁ := by
  rw [hasFlowValue_def, hasFlowValue_def]; constructor
  · rintro ⟨_, γ, h0, hτe, hc, hD, hd⟩
    have hm : MapsTo (τ * ·) (Icc 0 1) (Icc 0 τ) := fun _ ht ↦
      ⟨mul_nonneg hτ.le ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 hτ.le⟩
    exact ⟨zero_le_one, fun t ↦ γ (τ * t), by simp [h0], by simp [hτe],
      hc.comp (continuous_const.mul continuous_id).continuousOn hm, fun t ht ↦ hD _ (hm ht),
      fun t ht ↦ by simpa only [Function.comp_def, mul_one] using
        (hd (τ * t) (hm ht)).scomp t ((hasDerivAt_id' t).const_mul τ).hasDerivWithinAt hm⟩
  · rintro ⟨_, γ, h0, h1, hc, hD, hd⟩
    have hm : MapsTo (· / τ) (Icc 0 τ) (Icc 0 1) := fun _ hs ↦
      ⟨div_nonneg hs.1 hτ.le, (div_le_one hτ).mpr hs.2⟩
    exact ⟨hτ.le, fun s ↦ γ (s / τ), by simp [h0], by simp [div_self hτ.ne', h1],
      hc.comp (continuous_id.div_const τ).continuousOn hm, fun s hs ↦ hD _ (hm hs),
      fun s hs ↦ by simpa only [Function.comp_def, smul_smul, one_div_mul_cancel hτ.ne',
        one_smul] using
        (hd (s / τ) (hm hs)).scomp s ((hasDerivAt_id' s).div_const τ).hasDerivWithinAt hm⟩

/-- Exact `N = 1` flow equivalence for all `τ > 0` (`\label{thm1}`, L211–213). -/
theorem thm1_N1_hasSwitchedFlow_iff_hasFlowValue {D : Set E} {α : Fin 1 → ℝ}
    (hsum : ∑ k : Fin 1, α k = 1) {τ : ℝ} (hτ : 0 < τ) (f : Fin 1 → E → E) (x₀ : E) :
    HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D (fun y ↦ τ • f 0 y) 1 x₀ x₀ := by
  have hα0 : α 0 = 1 := by simpa using hsum
  rw [hasSwitchedFlow_def, ← hasFlowValue_rescaled_iff hτ]; constructor
  · rintro ⟨w, hw0, hw1, hb⟩; have h0 := hb 0
    rwa [Fin.castSucc_zero, Fin.succ_zero_eq_one, hw0, show (1 : Fin 2) = Fin.last 1 from rfl,
      hw1, hα0, one_mul] at h0
  · intro h; refine ⟨fun _ ↦ x₀, rfl, rfl, fun k ↦ ?_⟩; fin_cases k; simpa [hα0] using h

/-- Exact `N = 1` periodic-solution equivalence for all `τ > 0` (`\label{thm1}`, L211–213). -/
theorem thm1_N1_isSwitchedSolution_iff {D : Set E} {α : Fin 1 → ℝ}
    (hsum : ∑ k : Fin 1, α k = 1) {τ : ℝ} (hτ : 0 < τ) (f : Fin 1 → E → E) (x₀ : E) :
    (∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔
      HasFlowValue D (fun y ↦ τ • f 0 y) 1 x₀ x₀ := by
  have hα0 : 0 < α 0 := by linarith [show α 0 = 1 by simpa using hsum]
  rw [exists_isSwitchedSolution_iff_hasSwitchedFlow Nat.zero_lt_one
    (fun k ↦ by rwa [Fin.eq_zero k]) hsum hτ, thm1_N1_hasSwitchedFlow_iff_hasFlowValue hsum hτ]
end ExactN1

/-! ### 2. Single-Flow Exponential Identity and Switched Flow Jet -/

section SingleFlowExp
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eventually_forall_mem_cmap {X T F : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [CompactSpace T] [NormedAddCommGroup F] {γ : X → C(T, F)} {x₀ : X} {y₀ : C(T, F)}
    (hγ : Tendsto γ (𝓝 x₀) (𝓝 y₀)) {U : Set F} (hU : IsOpen U) (h0 : ∀ t, y₀ t ∈ U) :
    ∀ᶠ x in 𝓝 x₀, ∀ t : T, γ x t ∈ U :=
  (hγ.eventually (ContinuousMap.eventually_mapsTo isCompact_univ hU fun t _ ↦ h0 t)).mono
    fun _ hx t ↦ hx (mem_univ t)

private noncomputable def dirDerivOp (W : ℕ → E → E) (S : Finset ℕ) (k : ℕ) (ψ : E → ℝ) :
    E → ℝ := if k ∈ S then fun y ↦ fderiv ℝ ψ y (W k y) else 0

private noncomputable def iterOp (W : ℕ → E → E) (S : Finset ℕ) : ℕ → ℕ → (E → ℝ) → E → ℝ
  | 0, m, ψ, y => if m = 0 then ψ y else 0
  | l + 1, m, ψ, y => ∑ i ∈ Finset.range (m + 1), dirDerivOp W S i (iterOp W S l (m - i) ψ) y

private lemma iterOp_zero_fun (W : ℕ → E → E) (S : Finset ℕ) (l m : ℕ) (y : E) :
    iterOp W S l m 0 y = 0 := by
  induction l generalizing m y with
  | zero => simp [iterOp]
  | succ l ih =>
    refine Finset.sum_eq_zero fun i _ ↦ ?_; have hz : iterOp W S l (m - i) 0 = 0 := funext (ih _)
    dsimp only [dirDerivOp]; split_ifs <;> simp [hz]

private lemma iterOp_eq_zero_of_lt {W : ℕ → E → E} {S : Finset ℕ} (hS0 : 0 ∉ S) :
    ∀ {l m : ℕ}, m < l → ∀ (ψ : E → ℝ) (y : E), iterOp W S l m ψ y = 0
  | 0, _, h, _, _ => by omega
  | l + 1, m, h, ψ, y => Finset.sum_eq_zero fun i hi ↦ by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst hi0; simp [dirDerivOp, hS0]
    · have hz : iterOp W S l (m - i) ψ = 0 := funext (iterOp_eq_zero_of_lt hS0 (by omega) ψ)
      dsimp only [dirDerivOp]; split_ifs <;> simp [hz]

private lemma dirDerivOp_contDiffAt {W : ℕ → E → E} {S : Finset ℕ} {x₀ : E}
    (hW : ∀ k ∈ S, ContDiffAt ℝ ∞ (W k) x₀) {ψ : E → ℝ} (hψ : ContDiffAt ℝ ∞ ψ x₀) (k : ℕ) :
    ContDiffAt ℝ ∞ (dirDerivOp W S k ψ) x₀ := by
  dsimp only [dirDerivOp]; split_ifs with hk
  exacts [(hψ.fderiv_right le_rfl).clm_apply (hW k hk), contDiffAt_const]

private lemma iterOp_contDiffAt {W : ℕ → E → E} {S : Finset ℕ} {x₀ : E}
    (hW : ∀ k ∈ S, ContDiffAt ℝ ∞ (W k) x₀) {ψ : E → ℝ} (hψ : ContDiffAt ℝ ∞ ψ x₀) (l m : ℕ) :
    ContDiffAt ℝ ∞ (iterOp W S l m ψ) x₀ := by
  induction l generalizing m with
  | zero => by_cases hm : m = 0 <;> simp [iterOp, hm, hψ, contDiffAt_const]
  | succ l ih => exact ContDiffAt.sum fun i _ ↦ dirDerivOp_contDiffAt hW (ih (m - i)) i

private lemma dirDerivJet_coeff_mkGerm {x₀ : E} {M : ℕ} {W : ℕ → E → E} {S : Finset ℕ}
    (hW : ∀ k ∈ S, ContDiffAt ℝ ∞ (W k) x₀) {V : PolyLie (SmoothVFGermAt x₀)}
    (hV : ∀ j : ℕ, V.toFinsupp j = if hk : j ∈ S then mkGermAt (W j) (hW j hk) else 0)
    (i : Fin (M + 1)) {ψ : E → ℝ} (hψ : ContDiffAt ℝ ∞ ψ x₀) :
    ((dirDerivJet (x₀ := x₀) M V).coeff i) (mkGermAt ψ hψ) =
      mkGermAt (dirDerivOp W S i.1 ψ) (dirDerivOp_contDiffAt hW hψ i.1) := by
  rw [dirDerivJet_coeff, hV i.1]; split_ifs with hk
  · rw [dirDerivGerm_mk (hW i.1 hk) hψ]; exact sg_eq fun _ ↦ by simp [dirDerivOp, hk]
  · rw [map_zero, LinearMap.zero_apply]; exact sg_eq fun _ ↦ by simp [dirDerivOp, hk]

private lemma iterOp_eq_pow_dirDerivJet {x₀ : E} {M : ℕ} {W : ℕ → E → E} {S : Finset ℕ}
    (hW : ∀ k ∈ S, ContDiffAt ℝ ∞ (W k) x₀) {V : PolyLie (SmoothVFGermAt x₀)}
    (hV : ∀ j : ℕ, V.toFinsupp j = if hk : j ∈ S then mkGermAt (W j) (hW j hk) else 0)
    (l : ℕ) (m : Fin (M + 1)) {ψ : E → ℝ} (hψ : ContDiffAt ℝ ∞ ψ x₀) :
    ((dirDerivJet (x₀ := x₀) M V ^ l).coeff m) (mkGermAt ψ hψ) =
      mkGermAt (iterOp W S l m.1 ψ) (iterOp_contDiffAt hW hψ l m.1) := by
  induction l generalizing m with
  | zero =>
    rw [pow_zero, ts_one_c]; split_ifs with hm
    · exact sg_eq fun _ ↦ by simp [iterOp, hm]
    · rw [LinearMap.zero_apply]; exact sg_eq fun _ ↦ by simp [iterOp, hm]
  | succ l ih =>
    rw [pow_succ', ts_mul_c, LinearMap.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) (sum_mkGermAt _
      (fun i y ↦ dirDerivOp W S i (iterOp W S l (m.1 - i) ψ) y)
      fun i ↦ dirDerivOp_contDiffAt hW (iterOp_contDiffAt hW hψ l (m.1 - i)) i)
    have hi' : i < M + 1 := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) m.isLt
    have hmi : m.1 - i < M + 1 := lt_of_le_of_lt (Nat.sub_le _ _) m.isLt
    rw [extCoeff_lt _ hi', extCoeff_lt _ hmi, mul_apply_eq_comp, ih ⟨m.1 - i, hmi⟩]
    exact dirDerivJet_coeff_mkGerm hW hV ⟨i, hi'⟩ (iterOp_contDiffAt hW hψ l (m.1 - i))

private lemma iterOp_succ_right {x₀ : E} {M : ℕ} {W : ℕ → E → E} {S : Finset ℕ}
    (hW : ∀ k ∈ S, ContDiffAt ℝ ∞ (W k) x₀) {V : PolyLie (SmoothVFGermAt x₀)}
    (hV : ∀ j : ℕ, V.toFinsupp j = if hk : j ∈ S then mkGermAt (W j) (hW j hk) else 0)
    (l : ℕ) {m : ℕ} (hm : m + 1 ≤ M) {ψ : E → ℝ} (hψ : ContDiffAt ℝ ∞ ψ x₀) :
    ∀ᶠ y in 𝓝 x₀, iterOp W S (l + 1) (m + 1) ψ y =
      ∑ k ∈ S.filter (· ≤ m + 1), iterOp W S l (m + 1 - k) (dirDerivOp W S k ψ) y := by
  have hL := iterOp_eq_pow_dirDerivJet hW hV (l + 1) ⟨m + 1, Nat.lt_succ_of_le hm⟩ hψ
  rw [pow_succ, ts_mul_c, LinearMap.sum_apply] at hL
  have hR : (∑ i ∈ Finset.range (m + 2),
      (extCoeff (dirDerivJet (x₀ := x₀) M V ^ l).coeff i *
        extCoeff (dirDerivJet (x₀ := x₀) M V).coeff (m + 1 - i)) (mkGermAt ψ hψ)) =
      mkGermAt (fun y ↦ ∑ i ∈ Finset.range (m + 2),
        iterOp W S l i (dirDerivOp W S (m + 1 - i) ψ) y) (ContDiffAt.sum fun i _ ↦
          iterOp_contDiffAt hW (dirDerivOp_contDiffAt hW hψ (m + 1 - i)) l i) := by
    refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) (sum_mkGermAt (Finset.range (m + 2))
      (fun i y ↦ iterOp W S l i (dirDerivOp W S (m + 1 - i) ψ) y)
      fun i ↦ iterOp_contDiffAt hW (dirDerivOp_contDiffAt hW hψ (m + 1 - i)) l i)
    have hi' : i < M + 1 := by have := Finset.mem_range.mp hi; omega
    have hmi : m + 1 - i < M + 1 := by omega
    rw [extCoeff_lt _ hi', extCoeff_lt _ hmi, mul_apply_eq_comp,
      dirDerivJet_coeff_mkGerm hW hV ⟨m + 1 - i, hmi⟩ hψ]; dsimp only
    exact iterOp_eq_pow_dirDerivJet hW hV l ⟨i, hi'⟩ (dirDerivOp_contDiffAt hW hψ (m + 1 - i))
  rw [hR] at hL; filter_upwards [eventuallyEq_of_mkGermAt_eq hL] with y hy
  rw [← hy, ← Finset.sum_range_reflect (fun i ↦ iterOp W S l i (dirDerivOp W S (m + 1 - i) ψ) y)
      (m + 2), Finset.sum_congr rfl fun k hk ↦ show iterOp W S l (m + 2 - 1 - k)
      (dirDerivOp W S (m + 1 - (m + 2 - 1 - k)) ψ) y = if k ∈ S then
        iterOp W S l (m + 1 - k) (dirDerivOp W S k ψ) y else 0 from by
    have := Finset.mem_range.mp hk
    rw [show m + 2 - 1 - k = m + 1 - k by omega, show m + 1 - (m + 1 - k) = k by omega]
    by_cases hkS : k ∈ S; · simp [hkS]
    · simp [hkS, show dirDerivOp W S k ψ = 0 from funext fun _ ↦ by simp [dirDerivOp, hkS],
        iterOp_zero_fun], ← Finset.sum_filter,
    show (Finset.range (m + 2)).filter (· ∈ S) = S.filter (· ≤ m + 1) from by
      ext k; simp [Nat.lt_succ_iff, and_comm]]

private lemma inv_factorial_iteratedDeriv_pow_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m k : ℕ) {h : ℝ → F} (hh : ContDiffAt ℝ m h 0) :
    ((m.factorial : ℝ)⁻¹ • iteratedDeriv m (fun τ ↦ τ ^ k • h τ) 0) =
      if k ≤ m then ((m - k).factorial : ℝ)⁻¹ • iteratedDeriv (m - k) h 0 else 0 := by
  split_ifs with hkm
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkm; simpa [Nat.add_sub_cancel_left] using
      TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul (𝕜 := ℝ) k i (hh.of_le (by norm_cast))
  · rw [← iteratedDerivWithin_univ, show (fun τ : ℝ ↦ τ ^ k • h τ) = (fun τ : ℝ ↦ τ ^ k) • h
        from rfl, iteratedDerivWithin_smul (mem_univ 0) uniqueDiffOn_univ
        (by simpa using (contDiffAt_id.pow k).contDiffWithinAt) hh.contDiffWithinAt,
      Finset.sum_eq_zero fun i hi ↦ ?_, smul_zero]
    have hik : i ≠ k := by have := Finset.mem_range.mp hi; omega
    rw [iteratedDerivWithin_univ, iteratedDeriv_fun_pow_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hik, Nat.cast_zero, zero_smul, smul_zero]

private lemma contDiffAt_mkD_slice [CompleteSpace E] {U : Set E} (hUo : IsOpen U) {m : ℕ}
    {φ : E → ℝ} (hφ : ContDiffOn ℝ ((m : ℕ∞) : ℕ∞ω) φ U) {γ : ℝ × E → C(Icc (0 : ℝ) 1, E)}
    {y : E} (hγ : AnalyticAt ℝ γ (0, y)) (hγU : ∀ s : Icc (0 : ℝ) 1, γ (0, y) s ∈ U) :
    ContDiffAt ℝ ((m : ℕ∞) : ℕ∞ω) (fun τ ↦ ContinuousMap.mkD (fun s ↦ φ (γ (τ, y) s)) 0) 0 := by
  let e : ULift.{u} ℝ ≃L[ℝ] ℝ :=
    (LinearIsometryEquiv.ulift (R := ℝ) (E := ℝ)).toContinuousLinearEquiv
  let L : C(Icc (0 : ℝ) 1, ULift.{u} ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
    ContinuousMap.applyContinuousLinearMap
      (ContinuousMap.const (Icc (0 : ℝ) 1) e.toContinuousLinearMap)
  have hmk : ContDiffAt ℝ ((m : ℕ∞) : ℕ∞ω)
      (fun τ ↦ L (ContinuousMap.mkD (fun s ↦ e.symm (φ (γ (τ, y) s))) 0)) 0 :=
    L.contDiff.contDiffAt.comp (0 : ℝ)
      ((ContinuousMap.contDiffAt_mkD_comp (m : ℕ∞) hUo
        (e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn hφ) hγU
        (0 : C(Icc (0 : ℝ) 1, ULift.{u} ℝ))).comp (0 : ℝ)
        ((hγ.contDiffAt.of_le le_top).comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const)))
  refine hmk.congr_of_eventuallyEq ?_
  have hγ_cont : ContinuousAt (fun τ ↦ γ (τ, y)) 0 :=
    ContinuousAt.comp (x := (0 : ℝ)) hγ.continuousAt
      (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [eventually_forall_mem_cmap hγ_cont.tendsto hUo hγU] with τ hτU
  ext s
  have hc1 : Continuous fun t ↦ φ (γ (τ, y) t) :=
    hφ.continuousOn.comp_continuous (γ (τ, y)).continuous hτU
  have hc2 : Continuous fun t ↦ e.symm (φ (γ (τ, y) t)) :=
    e.symm.continuous.comp hc1
  simp [L, ContinuousMap.applyContinuousLinearMap_apply,
    ContinuousMap.mkD_apply_of_continuous hc1, ContinuousMap.mkD_apply_of_continuous hc2]

private lemma iteratedDeriv_mkD_slice_eval {U : Set E} {m j : ℕ} (hjm : j ≤ m) {φ : E → ℝ}
    (hφ : ContDiffOn ℝ ((m : ℕ∞) : ℕ∞ω) φ U) {γ : ℝ × E → C(Icc (0 : ℝ) 1, E)} {y : E}
    (hP : ContDiffAt ℝ ((m : ℕ∞) : ℕ∞ω) (fun τ ↦ ContinuousMap.mkD (fun s ↦ φ (γ (τ, y) s)) 0) 0)
    (hγU : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ s : Icc (0 : ℝ) 1, γ (τ, y) s ∈ U) (t : Icc (0 : ℝ) 1) :
    (iteratedDeriv j (fun τ ↦ ContinuousMap.mkD (fun s ↦ φ (γ (τ, y) s)) 0) 0) t =
      iteratedDeriv j (fun τ ↦ φ (γ (τ, y) t)) 0 :=
  ((ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ).iteratedDeriv_comp_left hP
    (by norm_cast)).symm.trans (Filter.EventuallyEq.iteratedDeriv_eq j (hγU.mono fun τ hτU ↦
    ContinuousMap.mkD_apply_of_continuous (hφ.continuousOn.comp_continuous (γ (τ, y)).continuous
      hτU)))

private lemma exists_open_contDiffOn {x₀ : E} {ψ : E → ℝ} (hψ : ContDiffAt ℝ ∞ ψ x₀) (k : ℕ) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ ((k : ℕ∞) : ℕ∞ω) ψ U := by
  have hk : ((k : ℕ∞) : ℕ∞ω) ≠ ∞ := by exact_mod_cast ENat.natCast_ne_top k
  obtain ⟨U, hUo, hxU, hcd⟩ := (hψ.of_le (by exact_mod_cast le_top :
    ((k : ℕ∞) : ℕ∞ω) ≤ ∞)).contDiffOn' le_rfl (fun h ↦ absurd h hk)
  exact ⟨U, hUo, hxU, by rwa [insert_eq_of_mem (mem_univ _), univ_inter] at hcd⟩

private lemma flowPullbackJet_single_flow_exp [CompleteSpace E] {D : Set E} (hD : IsOpen D)
    {x₀ : E} (hx₀ : x₀ ∈ D) (M : ℕ) {S : Finset ℕ} (hS : ∀ k ∈ S, 1 ≤ k) {W : ℕ → E → E}
    (hW : ∀ k ∈ S, AnalyticOnNhd ℝ (W k) D) {G : ℝ → E → E}
    (hG_eq : ∀ τ : ℝ, ∀ y ∈ D, G τ y = ∑ k ∈ S, τ ^ k • W k y)
    {γ : ℝ × E → C(Icc (0 : ℝ) 1, E)} (hγ_an : AnalyticAt ℝ γ (0, x₀))
    (hγ_base : γ (0, x₀) = ContinuousMap.const _ x₀)
    (hγ_pic : ∀ᶠ p : ℝ × E in 𝓝 (0, x₀), γ p 0 = p.2 ∧
      (∀ t : Icc (0 : ℝ) 1,
        γ p t = p.2 + ∫ r in (0 : ℝ)..t, G p.1 (γ p (projIcc 0 1 zero_le_one r))) ∧
      ∀ t ∈ Icc 0 1, HasDerivWithinAt (fun s ↦ γ p (projIcc 0 1 zero_le_one s))
        (G p.1 (γ p (projIcc 0 1 zero_le_one t))) (Icc 0 1) t)
    {V : PolyLie (SmoothVFGermAt x₀)} (hV : ∀ j : ℕ, V.toFinsupp j = if hk : j ∈ S then
      mkGermAt (W j) (((hW j hk).contDiffOn hD.uniqueDiffOn).contDiffAt
        (hD.mem_nhds hx₀) |>.of_le le_top) else 0)
    (hΦ_an : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ γ p 1) (0, x₀)) (hΦ₀ : γ (0, x₀) 1 = x₀) :
    flowPullbackJet M (fun p : ℝ × E ↦ γ p 1) hΦ_an hΦ₀ =
      IsNilpotent.exp (dirDerivJet (x₀ := x₀) M V) := by
  have hS0 : 0 ∉ S := fun h0 ↦ by have := hS 0 h0; omega
  have hW_cd : ∀ k ∈ S, ContDiffAt ℝ ∞ (W k) x₀ := fun k hk ↦
    ((hW k hk).contDiffOn hD.uniqueDiffOn).contDiffAt (hD.mem_nhds hx₀) |>.of_le le_top
  have hclaim : ∀ m : ℕ, m ≤ M → ∀ (ψ : E → ℝ), ContDiffAt ℝ ∞ ψ x₀ →
      ∀ᶠ y in 𝓝 x₀, ∀ t : Icc (0 : ℝ) 1,
        (Nat.factorial m : ℝ)⁻¹ * iteratedDeriv m (fun τ ↦ ψ (γ (τ, y) t)) 0 =
          ∑ l ∈ Finset.range (M + 1), ((t : ℝ) ^ l / (Nat.factorial l : ℝ)) *
            iterOp W S l m ψ y := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm ψ hψ; rcases m with _ | m
      · have ht0 : Tendsto (fun y : E ↦ ((0 : ℝ), y)) (𝓝 x₀) (𝓝 (0, x₀)) :=
          (continuousAt_const.prodMk continuousAt_id).tendsto
        filter_upwards [ht0.eventually hγ_pic, ht0.eventually (eventually_forall_mem_cmap
          hγ_an.continuousAt.tendsto hD fun _ ↦ by rw [hγ_base]; exact hx₀)] with y hyp hyD t
        have hG0 (r) : G 0 (γ (0, y) (projIcc 0 1 zero_le_one r)) = 0 := by
          rw [hG_eq 0 _ (hyD _)]
          exact Finset.sum_eq_zero fun k hk ↦ by rw [zero_pow (Nat.ne_of_gt (hS k hk)), zero_smul]
        rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero,
          show γ (0, y) t = y by rw [hyp.2.1 t]; simp [hG0],
          Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
          iterOp, Finset.sum_eq_zero fun l _ ↦ by
            rw [iterOp_eq_zero_of_lt hS0 (Nat.zero_lt_succ l), mul_zero], zero_add]; simp
      · obtain ⟨Uψ, hUψo, hx₀Uψ, hUψ_cd⟩ := exists_open_contDiffOn hψ (m + 2)
        choose Uk hUko hx₀Uk hUk_cd using fun k : ℕ ↦
          exists_open_contDiffOn (dirDerivOp_contDiffAt hW_cd hψ k) (m + 2)
        let U : Set E := D ∩ Uψ ∩ ⋂ k ∈ S, Uk k
        have hUo : IsOpen U := (hD.inter hUψo).inter (isOpen_biInter_finset fun k _ ↦ hUko k)
        have hx₀U : x₀ ∈ U := ⟨⟨hx₀, hx₀Uψ⟩, mem_iInter₂.mpr fun k _ ↦ hx₀Uk k⟩
        obtain ⟨A_ev, hA_ev, B_ev, hB_ev, hPQ⟩ := Filter.mem_prod_iff.mp
          ((nhds_prod_eq (x := (0 : ℝ)) (y := x₀)).symm ▸
            (((eventually_forall_mem_cmap hγ_an.continuousAt.tendsto hUo fun _ ↦ by
              rw [hγ_base]; exact hx₀U).and hγ_pic).and hγ_an.eventually_analyticAt))
        have hih_S : ∀ᶠ y in 𝓝 x₀, ∀ k ∈ S, ∀ t : Icc (0 : ℝ) 1, k ≤ m + 1 →
            (Nat.factorial (m + 1 - k) : ℝ)⁻¹ *
              iteratedDeriv (m + 1 - k) (fun τ ↦ dirDerivOp W S k ψ (γ (τ, y) t)) 0 =
              ∑ l ∈ Finset.range (M + 1), ((t : ℝ) ^ l / (Nat.factorial l : ℝ)) *
                iterOp W S l (m + 1 - k) (dirDerivOp W S k ψ) y := by
          rw [Filter.eventually_all_finset]; intro k hk; by_cases hkm : k ≤ m + 1
          · filter_upwards [ih (m + 1 - k) (by have := hS k hk; omega) (by omega)
              (dirDerivOp W S k ψ) (dirDerivOp_contDiffAt hW_cd hψ k)] with y hy t _; exact hy t
          · exact Eventually.of_forall fun _ _ hle ↦ absurd hle hkm
        have hiter_S : ∀ᶠ y in 𝓝 x₀, ∀ l ∈ Finset.range M, iterOp W S (l + 1) (m + 1) ψ y =
            ∑ k ∈ S.filter (· ≤ m + 1), iterOp W S l (m + 1 - k) (dirDerivOp W S k ψ) y := by
          rw [Filter.eventually_all_finset]; intro l _; exact iterOp_succ_right hW_cd hV l hm hψ
        filter_upwards [hB_ev, hih_S, hiter_S] with y hyB hy_ih hy_iter t
        let P₀ (τ : ℝ) : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.mkD (fun s ↦ ψ (γ (τ, y) s)) 0
        let Pk (k : ℕ) (τ : ℝ) : C(Icc (0 : ℝ) 1, ℝ) :=
          ContinuousMap.mkD (fun s ↦ dirDerivOp W S k ψ (γ (τ, y) s)) 0
        have h0y : ((0 : ℝ), y) ∈ A_ev ×ˢ B_ev := ⟨mem_of_mem_nhds hA_ev, hyB⟩
        have hUψ_on : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : ℕ∞ω) ψ U :=
          (hUψ_cd.mono (inter_subset_left.trans inter_subset_right)).of_le
            (by exact_mod_cast Nat.le_succ (m + 1))
        have hUk_on : ∀ k ∈ S, ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : ℕ∞ω) (dirDerivOp W S k ψ) U :=
          fun k hk ↦ ((hUk_cd k).mono (inter_subset_right.trans
            (biInter_subset_of_mem hk))).of_le (by exact_mod_cast Nat.le_succ (m + 1))
        have hP₀_cd := contDiffAt_mkD_slice hUo hUψ_on (hPQ h0y).2 (hPQ h0y).1.1
        have hPk_cd := fun k hk ↦ contDiffAt_mkD_slice hUo (hUk_on k hk) (hPQ h0y).2 (hPQ h0y).1.1
        have hγ_U_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ s : Icc (0 : ℝ) 1, γ (τ, y) s ∈ U :=
          Filter.eventually_of_mem hA_ev fun τ hτA ↦ (hPQ (mk_mem_prod hτA hyB)).1.1
        have hP₀_eq : P₀ =ᶠ[𝓝 0] fun τ ↦ ContinuousMap.const _ (ψ y) +
            ∑ k ∈ S, τ ^ k • ContinuousMap.unitIntervalIntegral (Pk k τ) := by
          filter_upwards [hA_ev] with τ hτA
          obtain ⟨hτU, hτ0, _, hτderiv⟩ := (hPQ (mk_mem_prod hτA hyB)).1; ext s
          simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.sum_apply,
            ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.unitIntervalIntegral_apply]
          let gy : ℝ → E := fun r ↦ γ (τ, y) (projIcc 0 1 zero_le_one r)
          have hgy_c : Continuous gy := (γ (τ, y)).continuous.comp continuous_projIcc
          have hGgy : Continuous fun r ↦ G τ (gy r) :=
            (((ContDiffOn.sum (𝕜 := ℝ) fun k hk ↦ contDiffOn_const.smul
              (((hW k hk).contDiffOn hD.uniqueDiffOn).of_le le_top)).continuousOn
              (n := ω)).comp_continuous hgy_c fun r ↦ (hτU _).1.1).congr fun r ↦
              (hG_eq τ (gy r) (hτU _).1.1).symm
          have hψ_fd : Continuous fun r ↦ fderiv ℝ ψ (gy r) :=
            ((hUψ_on.fderiv_of_isOpen hUo (m := (0 : ℕ∞ω)) (by
              rw [zero_add]; exact_mod_cast Nat.succ_le_succ
                (Nat.zero_le m))).continuousOn.comp_continuous hgy_c fun r ↦ hτU _)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.2.1
            (hUψ_on.continuousOn.comp_continuous hgy_c fun r ↦ hτU _).continuousOn
            (fun r hr ↦ ((hUψ_on.differentiableOn (by exact_mod_cast Nat.succ_ne_zero m) _
              (hτU _)).differentiableAt (hUo.mem_nhds (hτU _))).hasFDerivAt.comp_hasDerivAt r
              ((hτderiv r ⟨hr.1.le, hr.2.le.trans s.2.2⟩).hasDerivAt
                (Icc_mem_nhds hr.1 (hr.2.trans_le s.2.2))))
            ((hψ_fd.clm_apply hGgy).intervalIntegrable 0 s)
          have hgy0 : ψ (gy 0) = ψ y := by rw [show gy 0 = (γ (τ, y)) 0 from by simp [gy], hτ0]
          dsimp only [P₀]
          rw [ContinuousMap.mkD_apply_of_continuous (f := fun s ↦ ψ (γ (τ, y) s))
              (hUψ_on.continuousOn.comp_continuous (γ (τ, y)).continuous hτU),
            show ψ (γ (τ, y) s) = ψ (gy s) by simp [gy, projIcc_of_mem zero_le_one s.2],
            show ψ (gy s) = ψ y + ∫ r in (0 : ℝ)..s, fderiv ℝ ψ (gy r) (G τ (gy r)) by
              rw [hftc]; change _ = ψ y + (ψ (gy s) - ψ (gy 0)); rw [hgy0, add_sub_cancel]]
          congr 1
          rw [show (∫ r in (0 : ℝ)..s, fderiv ℝ ψ (gy r) (G τ (gy r))) =
              ∫ r in (0 : ℝ)..s, ∑ k ∈ S, τ ^ k * Pk k τ (projIcc 0 1 zero_le_one r) from
            intervalIntegral.integral_congr fun r _ ↦ by
              rw [hG_eq τ (gy r) (hτU _).1.1, map_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [map_smul, smul_eq_mul]; dsimp only [Pk]
              rw [ContinuousMap.mkD_apply_of_continuous
                (f := fun s ↦ dirDerivOp W S k ψ (γ (τ, y) s))
                ((hUk_on k hk).continuousOn.comp_continuous (γ (τ, y)).continuous hτU)]
              simp [dirDerivOp, hk, gy],
            intervalIntegral.integral_finsetSum
              (f := fun k r ↦ τ ^ k * Pk k τ (projIcc 0 1 zero_le_one r)) fun k _ ↦
              ((continuous_const.mul ((Pk k τ).continuous.comp
                continuous_projIcc)).intervalIntegrable 0 s)]
          exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
        let UI : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
          ContinuousMap.unitIntervalIntegral
        have hsum_cd : ∀ k ∈ S, ContDiffAt ℝ (m + 1 : ℕ) (fun τ ↦ τ ^ k • UI (Pk k τ)) 0 :=
          fun k hk ↦ (contDiffAt_id.pow k).smul
            (UI.contDiff.comp_contDiffAt 0 ((hPk_cd k hk).of_le (by norm_cast)))
        have hinv_der : (Nat.factorial (m + 1) : ℝ)⁻¹ • iteratedDeriv (m + 1) P₀ 0 =
            ∑ k ∈ S.filter (· ≤ m + 1), (Nat.factorial (m + 1 - k) : ℝ)⁻¹ •
              UI (iteratedDeriv (m + 1 - k) (Pk k) 0) := by
          rw [hP₀_eq.iteratedDeriv_eq (m + 1), iteratedDeriv_fun_add contDiffAt_const
            (ContDiffAt.sum hsum_cd), iteratedDeriv_const, ite_eq_right_iff.mpr (by omega),
            zero_add, iteratedDeriv_fun_sum hsum_cd, Finset.smul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hPk_sub : ContDiffAt ℝ (m + 1 : ℕ) (Pk k) 0 := (hPk_cd k hk).of_le (by norm_cast)
          have hinv := inv_factorial_iteratedDeriv_pow_smul (m + 1) k
            (UI.contDiff.comp_contDiffAt 0 hPk_sub)
          dsimp only [Function.comp_def] at hinv; rw [hinv]; split_ifs with hkm
          · exact congrArg ((Nat.factorial (m + 1 - k) : ℝ)⁻¹ • ·)
              (UI.iteratedDeriv_comp_left hPk_sub (by norm_cast; exact Nat.sub_le _ _))
          · rfl
        have hev_t := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f t) hinv_der
        rw [ContinuousMap.smul_apply, ContinuousMap.sum_apply,
          iteratedDeriv_mkD_slice_eval (le_refl (m + 1)) hUψ_on hP₀_cd hγ_U_ev t,
          smul_eq_mul] at hev_t
        have hterm : ∀ k ∈ S.filter (· ≤ m + 1),
            ((Nat.factorial (m + 1 - k) : ℝ)⁻¹ • UI (iteratedDeriv (m + 1 - k) (Pk k) 0)) t =
            ∑ l ∈ Finset.range M, ((t : ℝ) ^ (l + 1) / (Nat.factorial (l + 1) : ℝ)) *
              iterOp W S l (m + 1 - k) (dirDerivOp W S k ψ) y := fun k hk ↦ by
          obtain ⟨hkS, hk_le⟩ := Finset.mem_filter.mp hk
          rw [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.unitIntervalIntegral_apply,
            ← intervalIntegral.integral_const_mul,
            show (∫ r in (0 : ℝ)..t, (Nat.factorial (m + 1 - k) : ℝ)⁻¹ *
                (iteratedDeriv (m + 1 - k) (Pk k) 0) (projIcc 0 1 zero_le_one r)) =
              ∫ r in (0 : ℝ)..t, ∑ l ∈ Finset.range (M + 1), (r ^ l / (Nat.factorial l : ℝ)) *
                iterOp W S l (m + 1 - k) (dirDerivOp W S k ψ) y from
              intervalIntegral.integral_congr fun r hr ↦ by
                rw [uIcc_of_le t.2.1] at hr
                let r' : Icc (0 : ℝ) 1 := ⟨r, ⟨hr.1, hr.2.trans t.2.2⟩⟩
                rw [projIcc_of_mem zero_le_one r'.2, iteratedDeriv_mkD_slice_eval (by omega)
                  (hUk_on k hkS) (hPk_cd k hkS) hγ_U_ev r', hy_ih k hkS r' hk_le],
            intervalIntegral.integral_finsetSum (f := fun l r ↦ (r ^ l / (Nat.factorial l : ℝ)) *
              iterOp W S l (m + 1 - k) (dirDerivOp W S k ψ) y) fun l _ ↦
              (((continuous_pow l).div_const _).mul continuous_const).intervalIntegrable 0 t,
            Finset.sum_range_succ (n := M),
            show (∫ r in (0 : ℝ)..t, (r ^ M / (Nat.factorial M : ℝ)) *
              iterOp W S M (m + 1 - k) (dirDerivOp W S k ψ) y) = 0 from by
              rw [iterOp_eq_zero_of_lt hS0 (l := M) (m := m + 1 - k)
                (by have := hS k hkS; omega)]; simp, add_zero]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp_rw [div_eq_mul_inv, mul_assoc, intervalIntegral.integral_mul_const, integral_pow,
            zero_pow (Nat.succ_ne_zero l), sub_zero, Nat.factorial_succ, Nat.cast_mul, mul_inv]
          push_cast; ring
        rw [hev_t, Finset.sum_congr rfl hterm, Finset.sum_comm]
        conv_rhs => rw [Finset.sum_range_succ' (n := M), show ((t : ℝ) ^ 0 /
          (Nat.factorial 0 : ℝ)) * iterOp W S 0 (m + 1) ψ y = 0 by simp [iterOp], add_zero]
        exact Finset.sum_congr rfl fun l hl ↦ by rw [← Finset.mul_sum, ← hy_iter l hl]
  refine TruncSeries.ext <| funext fun m ↦ LinearMap.ext fun ψ ↦ ?_
  induction ψ using SmoothGermAt.inductionOn with | h ψ hψ =>
  have hexp_eq : IsNilpotent.exp (dirDerivJet (x₀ := x₀) M V) =
      ∑ l ∈ Finset.range (M + 1), (Nat.factorial l : ℝ)⁻¹ • dirDerivJet (x₀ := x₀) M V ^ l := by
    rw [IsNilpotent.exp_eq_sum (ts_pow_zero (K := M + 1) fun i hi ↦ by
      rw [dirDerivJet_coeff, hV i.1, dite_eq_right_iff.mpr (fun h ↦ absurd (hi ▸ h) hS0),
        map_zero])]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change ((Nat.factorial l : ℚ)⁻¹ : ℚ) • (dirDerivJet (x₀ := x₀) M V ^ l) = _
    rw [← algebraMap_smul (R := ℚ) ℝ]; simp
  rw [hexp_eq, ts_sum_c]
  change ((flowPullbackJet M _ hΦ_an hΦ₀).coeff m) (mkGermAt ψ hψ) =
    (∑ l ∈ Finset.range (M + 1),
      ((Nat.factorial l : ℝ)⁻¹ • dirDerivJet (x₀ := x₀) M V ^ l).coeff m) (mkGermAt ψ hψ)
  rw [fpj_mkGerm, LinearMap.sum_apply]
  have hRHS : (∑ l ∈ Finset.range (M + 1),
      (((Nat.factorial l : ℝ)⁻¹ • dirDerivJet (x₀ := x₀) M V ^ l).coeff m) (mkGermAt ψ hψ)) =
      mkGermAt (fun y ↦ ∑ l ∈ Finset.range (M + 1),
        (Nat.factorial l : ℝ)⁻¹ * iterOp W S l m.1 ψ y)
        (ContDiffAt.sum fun l _ ↦ contDiffAt_const.mul (iterOp_contDiffAt hW_cd hψ l m.1)) := by
    refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) (sum_mkGermAt (Finset.range (M + 1))
      (fun l y ↦ (Nat.factorial l : ℝ)⁻¹ * iterOp W S l m.1 ψ y)
      fun l ↦ contDiffAt_const.mul (iterOp_contDiffAt hW_cd hψ l m.1))
    change ((Nat.factorial l : ℝ)⁻¹ • ((dirDerivJet (x₀ := x₀) M V ^ l).coeff m))
      (mkGermAt ψ hψ) = _
    rw [LinearMap.smul_apply, iterOp_eq_pow_dirDerivJet hW_cd hV l m hψ]
    rfl
  rw [hRHS]
  exact mkGermAt_eq_of_eventuallyEq ((hclaim m.1 (Nat.lt_succ_iff.mp m.isLt) ψ hψ).mono
    fun y hy ↦ by simpa [div_eq_inv_mul] using hy 1)

private lemma exists_switched_flow_jet {n M N : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) D) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D) :
    ∃ Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ p.1 p.2) (0, x₀) ∧
      (∀ᶠ x in 𝓝 x₀, Φ 0 x = x) ∧
      (∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (0, x₀), 0 ≤ p.1 →
        HasSwitchedFlow D α p.1 f p.2 (Φ p.1 p.2)) ∧
      ∀ (hΦ_cd : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ p.1 p.2) (0, x₀))
        (hΦ₀ : Φ 0 x₀ = x₀),
        flowPullbackJet M (fun p ↦ Φ p.1 p.2) hΦ_cd hΦ₀ =
          ((List.ofFn fun k : Fin N ↦ singlePoly one_ne_zero
            (α k • mkGermAt (f k) (((hf k).contDiffOn hD.uniqueDiffOn).contDiffAt
              (hD.mem_nhds hx₀) |>.of_le le_top)) :
              List (PolyLie (SmoothVFGermAt x₀))).map
            fun g ↦ IsNilpotent.exp (dirDerivJet (x₀ := x₀) M g)).prod := by
  let E := EuclideanSpace ℝ (Fin n); induction N with
  | zero =>
    refine ⟨fun _ x ↦ x, analyticAt_snd, Eventually.of_forall fun _ ↦ rfl,
      Eventually.of_forall fun p _ ↦ (hasSwitchedFlow_def ..).mpr ⟨fun _ ↦ p.2, rfl, rfl,
        fun k ↦ Fin.elim0 k⟩, fun _ _ ↦ ?_⟩
    rw [List.ofFn_zero, List.map_nil, List.prod_nil]
    refine TruncSeries.ext <| funext fun m ↦ LinearMap.ext fun φ ↦ ?_
    induction φ using SmoothGermAt.inductionOn with | h φ hφ =>
    change ((flowPullbackJet M _ _ _).coeff m) (mkGermAt φ hφ) =
      ((1 : TruncSeries (Module.End ℝ (SmoothFunAt x₀)) (M + 1)).coeff m) (mkGermAt φ hφ)
    rw [fpj_mkGerm, ts_one_c]; split_ifs with hm
    · exact sg_eq fun _ ↦ by simp [hm]
    · rw [LinearMap.zero_apply]; exact sg_eq fun _ ↦ by simp [hm, iteratedDeriv_const]
  | succ N ih =>
    obtain ⟨Φ_prev, hprev_an, hprev_0, hprev_sw, hprev_jet⟩ :=
      ih (fun k ↦ hα k.castSucc) (fun k ↦ hf k.castSucc)
    let c := α (Fin.last N); let v := f (Fin.last N); let G : ℝ → E → E := fun τ y ↦ τ • (c • v y)
    have hG_an : AnalyticAt ℝ (fun p : ℝ × E ↦ G p.1 p.2) (0, x₀) :=
      analyticAt_fst.smul ((analyticAt_const (v := c)).smul
        ((hf (Fin.last N) x₀ hx₀).comp_of_eq analyticAt_snd rfl))
    obtain ⟨γ, hγ_an, hγ_base, hγ_p₀, hγ_pic⟩ :=
      exists_analyticAt_parametric_flow_of_finiteDimensional hG_an
        (Eventually.of_forall fun _ ↦ by simp [G])
    let Φ_last : ℝ → E → E := fun τ x ↦ γ (τ, x) 1
    have hlast_an : AnalyticAt ℝ (fun p : ℝ × E ↦ Φ_last p.1 p.2) (0, x₀) :=
      (ContinuousMap.evalCLM ℝ (1 : Icc (0 : ℝ) 1) :
        C(Icc (0 : ℝ) 1, E) →L[ℝ] E).analyticAt _ |>.comp hγ_an
    have hlast_0 : ∀ᶠ x in 𝓝 x₀, Φ_last 0 x = x := hγ_p₀.mono fun x hx ↦ by simp [Φ_last, hx]
    have hlast_flow : ∀ᶠ p : ℝ × E in 𝓝 (0, x₀),
        0 ≤ p.1 → HasFlowValue D v (c * p.1) p.2 (Φ_last p.1 p.2) := by
      filter_upwards [hγ_pic, eventually_forall_mem_cmap hγ_an.continuousAt.tendsto hD
        fun _ ↦ by rw [hγ_base]; exact hx₀] with ⟨τ₀, y₀⟩ ⟨h0, hpic, hderiv⟩ hpD hpτ
      rcases eq_or_lt_of_le hpτ with rfl | hpos
      · rw [mul_zero]; refine (hasFlowValue_def ..).mpr ⟨le_rfl, fun _ ↦ y₀, rfl,
          (by simpa [Φ_last, G] using hpic 1 : Φ_last 0 y₀ = y₀).symm, continuousOn_const,
          fun _ _ ↦ by rw [show y₀ = γ (0, y₀) 0 from h0.symm]; exact hpD 0, fun s hs ↦ ?_⟩
        rw [Icc_self] at hs ⊢; obtain rfl := mem_singleton_iff.mp hs
        rw [← hasDerivWithinAt_sdiff_singleton, Set.sdiff_self]
        exact HasFDerivWithinAt.of_notMem_closure (by simp)
      · let T := c * τ₀; have hT : 0 < T := mul_pos (hα (Fin.last N)) hpos
        let η : ℝ → E := fun s ↦ γ (τ₀, y₀) (projIcc 0 1 zero_le_one (s / T))
        have hmaps : MapsTo (fun r : ℝ ↦ r / T) (Icc 0 T) (Icc 0 1) := fun r hr ↦
          ⟨div_nonneg hr.1 hT.le, (div_le_one hT).mpr hr.2⟩
        refine (hasFlowValue_def ..).mpr ⟨hT.le, η,
          by simpa [η, projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)] using h0,
          by dsimp only [η, Φ_last, T]; rw [div_self hT.ne',
            projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)]; rfl,
          ((γ (τ₀, y₀)).continuous.comp (continuous_projIcc.comp
            (continuous_id.div_const T))).continuousOn, fun _ _ ↦ hpD _, fun s hs ↦ ?_⟩
        have hval : (1 / T) • G τ₀ (γ (τ₀, y₀) (projIcc 0 1 zero_le_one (s / T))) = v (η s) := by
          simp only [G, η, smul_smul, show 1 / T * (τ₀ * c) = 1 from by
            rw [mul_comm τ₀ c]; exact one_div_mul_cancel hT.ne', one_smul]
        simpa only [Function.comp_def, η, hval] using (hderiv (s / T) (hmaps hs)).scomp s
          ((hasDerivAt_id' s).div_const T).hasDerivWithinAt hmaps
    let Φ : ℝ → E → E := fun τ x ↦ Φ_last τ (Φ_prev τ x)
    have hprev_base : Φ_prev 0 x₀ = x₀ := hprev_0.self_of_nhds
    have hcomp_tend : Tendsto (fun p : ℝ × E ↦ (p.1, Φ_prev p.1 p.2)) (𝓝 (0, x₀)) (𝓝 (0, x₀)) :=
      (continuousAt_fst.prodMk hprev_an.continuousAt).tendsto.mono_right
        (by rw [show ((0 : ℝ), Φ_prev 0 x₀) = (0, x₀) from Prod.ext rfl hprev_base])
    refine ⟨Φ, hlast_an.comp_of_eq (analyticAt_fst.prod hprev_an) (by simp [hprev_base]), ?_, ?_,
      ?_⟩
    · filter_upwards [hprev_0, ((hprev_an.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).tendsto.mono_right
          (le_of_eq (congrArg 𝓝 hprev_base))).eventually hlast_0] with x h1 h2
      change Φ_last 0 (Φ_prev 0 x) = x; dsimp only [Function.comp_def] at h2; exact h2.trans h1
    · filter_upwards [hprev_sw, hcomp_tend.eventually hlast_flow] with p hp_prev hp_last hpτ
      obtain ⟨w', hw'0, hw'end, hw'blocks⟩ := (hasSwitchedFlow_def ..).mp (hp_prev hpτ)
      refine (hasSwitchedFlow_def ..).mpr ⟨Fin.snoc w' (Φ p.1 p.2), by
        rw [show (0 : Fin (N + 1 + 1)) = (0 : Fin (N + 1)).castSucc from rfl,
          Fin.snoc_castSucc, hw'0], Fin.snoc_last _ _, fun k ↦ Fin.lastCases (by
        rw [Fin.snoc_castSucc, hw'end, show (Fin.last N).succ = Fin.last (N + 1) from rfl,
          Fin.snoc_last]; exact hp_last hpτ) (fun j ↦ by
        rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hw'blocks j) k⟩
    · intro hΦ_cd _
      have hprev_cd : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ Φ_prev p.1 p.2) (0, x₀) :=
        hprev_an.contDiffAt.of_le le_top
      have hlast_cd : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ Φ_last p.1 p.2) (0, x₀) :=
        hlast_an.contDiffAt.of_le le_top
      let g_last : PolyLie (SmoothVFGermAt x₀) := singlePoly one_ne_zero (c • mkGermAt v
        (((hf (Fin.last N)).contDiffOn hD.uniqueDiffOn).contDiffAt
          (hD.mem_nhds hx₀) |>.of_le le_top))
      have hlast_eq := flowPullbackJet_single_flow_exp hD hx₀ M (S := ({1} : Finset ℕ)) (by simp)
        (W := fun _ y ↦ c • v y) (fun _ _ ↦ analyticOnNhd_const.smul (hf (Fin.last N)))
        (fun τ y _ ↦ by simp [G]) hγ_an hγ_base hγ_pic (V := g_last) (fun j ↦ by
          dsimp only [g_last]; rw [singlePoly_toFinsupp]; by_cases hj : j = 1
          · subst hj; rw [Finsupp.single_eq_same,
              dite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_singleton_self 1) h]; rfl
          · rw [Finsupp.single_eq_of_ne hj,
              dite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mp h) hj])
        hlast_cd hlast_0.self_of_nhds
      rw [flowPullbackJet_comp M hprev_cd hprev_base hlast_cd hlast_0.self_of_nhds,
        hprev_jet hprev_cd hprev_base, hlast_eq, List.ofFn_succ', List.concat_eq_append,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
end SingleFlowExp

/-! ### 3. All-Order BCHD Flow Equivalence -/

section Theorem1

/-- **All-order Baker–Campbell–Hausdorff–Dynkin flow equivalence**:
for normalized positive switching weights `α` (`∑ k, α k = 1`), real-analytic vector fields
`f_k` on open `D ⊆ ℝⁿ`, truncation order `M : ℕ`, and `x₀ ∈ D`, there exist an analytic
correction `c : ℝ → ℝⁿ` (`c 0 = 0`, `c(τ) = O(τ^{M+1})`) and `T* > 0` such that on `(0, T*)`,
`F(y) = bchSwitchedVF M α τ f y + c τ` has a `1`-time flow at `x₀` returning to `x₀` iff the
switched system has a `τ`-periodic solution (or switched flow) starting at `x₀`. -/
theorem thm1_bch_flow_equivalence {n M N : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {α : Fin N → ℝ} (hα : ∀ k, 0 < α k) (hsum : ∑ k, α k = 1)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) D) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin n),
      AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧ (c =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ (M + 1)) ∧
      ∃ Tstar > 0, ∀ τ ∈ Ioo 0 Tstar,
        let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
          fun y ↦ bchSwitchedVF M α τ f y + c τ
        AnalyticOnNhd ℝ F D ∧
        ((∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ HasFlowValue D F 1 x₀ x₀) ∧
        (HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hsum
  obtain ⟨S, W, hW, V, hS, hG_poly, hV_coeff, hV_bch⟩ := bchSwitchedVF_poly_decomp hD M α hf hx₀
  let E := EuclideanSpace ℝ (Fin n); let G : ℝ → E → E := fun τ ↦ bchSwitchedVF M α τ f
  have hG_an : AnalyticAt ℝ (fun p : ℝ × E ↦ G p.1 p.2) (0, x₀) :=
    (Finset.analyticAt_fun_sum S fun k _ ↦ (analyticAt_fst.pow k).smul
      ((hW k x₀ hx₀).comp analyticAt_snd)).congr ((continuousAt_snd.tendsto.eventually
        (hD.mem_nhds hx₀)).mono fun p hp ↦ (hG_poly p.1 p.2 hp).symm)
  have hG₀ : ∀ᶠ y in 𝓝 x₀, G 0 y = 0 := Filter.eventually_of_mem (hD.mem_nhds hx₀) fun y hy ↦ by
    rw [show G 0 y = bchSwitchedVF M α 0 f y from rfl, hG_poly 0 y hy]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [zero_pow (Nat.ne_of_gt (hS k hk)), zero_smul]
  obtain ⟨Φ_sw, hsw_an, hsw_0, hev_sw⟩ := exists_analyticAt_switched_flow hD hf hα hx₀
  obtain ⟨Φ_pert, c, hc_an, hc₀, hpert_an, hev_pert, _, hmatch_flow, hord_tr⟩ :=
    exists_analyticAt_correction_flow_match hG_an hG₀
      (hsw_an.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) hsw_0.self_of_nhds
  obtain ⟨γ_bch, hγ_an, hγ_base, _, hγ_pic⟩ :=
    exists_analyticAt_parametric_flow_of_finiteDimensional hG_an hG₀
  obtain ⟨Φ_jet, hjet_an, hjet_0, hjet_sw, hjet_eq⟩ :=
    exists_switched_flow_jet hD (M := M) hα hf hx₀
  have hγ_cd : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ γ_bch p 1) (0, x₀) :=
    ((ContinuousMap.evalCLM ℝ (1 : Icc (0 : ℝ) 1) : C(Icc (0 : ℝ) 1, E) →L[ℝ] E).analyticAt _
      |>.comp hγ_an).contDiffAt.of_le le_top
  have hjet_cd : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ Φ_jet p.1 p.2) (0, x₀) :=
    hjet_an.contDiffAt.of_le le_top
  have hpull_eq : flowPullbackJet M (fun p : ℝ × E ↦ γ_bch p 1) hγ_cd (by simp [hγ_base]) =
      flowPullbackJet M (fun p ↦ Φ_jet p.1 p.2) hjet_cd hjet_0.self_of_nhds :=
    (flowPullbackJet_single_flow_exp hD hx₀ M hS (fun k _ ↦ hW k) hG_poly hγ_an hγ_base hγ_pic
      (V := V) hV_coeff hγ_cd (by simp [hγ_base])).trans
      (by rw [hV_bch, exp_dirDerivJet_bchMultiStepLie]
          exact (hjet_eq hjet_cd hjet_0.self_of_nhds).symm)
  have hderiv_γ_jet : ∀ j ≤ M,
      iteratedDeriv j (fun τ ↦ γ_bch (τ, x₀) 1) 0 = iteratedDeriv j (fun τ ↦ Φ_jet τ x₀) 0 := by
    intro j hj; ext i; let φi : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    change φi _ = φi _
    have h1 : ContDiffAt ℝ ∞ (fun τ ↦ γ_bch (τ, x₀) 1) 0 :=
      hγ_cd.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
    have h2 : ContDiffAt ℝ ∞ (fun τ ↦ Φ_jet τ x₀) 0 :=
      hjet_cd.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
    rw [← φi.iteratedDeriv_comp_left h1 (by simp), ← φi.iteratedDeriv_comp_left h2 (by simp)]
    have hc := LinearMap.congr_fun (congrFun (congrArg TruncSeries.coeff hpull_eq)
      ⟨j, Nat.lt_succ_of_le hj⟩) (mkGermAt φi φi.contDiff.contDiffAt)
    rw [fpj_mkGerm, fpj_mkGerm] at hc
    exact mul_left_cancel₀ (inv_ne_zero (by positivity))
      (eventuallyEq_of_mkGermAt_eq hc).eq_of_nhds
  have hpert_γ : (fun τ ↦ Φ_pert (τ, 0) x₀ 1) =ᶠ[𝓝 (0 : ℝ)] fun τ ↦ γ_bch (τ, x₀) 1 := by
    have ht1 : Tendsto (fun τ : ℝ ↦ ((τ, (0 : E)), x₀)) (𝓝 0) (𝓝 ((0, 0), x₀)) :=
      ((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const).tendsto
    have ht2 : Tendsto (fun τ : ℝ ↦ (τ, x₀)) (𝓝 0) (𝓝 (0, x₀)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [ht1.eventually hev_pert, ht2.eventually hγ_pic, ht2.eventually
      (eventually_forall_mem_cmap hγ_an.continuousAt.tendsto hD fun _ ↦ by
        rw [hγ_base]; exact hx₀)] with τ ⟨hc1, h01, _, hd1⟩ ⟨h02, _, hd2⟩ hτD
    have h02' : γ_bch (τ, x₀) (projIcc 0 1 zero_le_one 0) = x₀ := by
      simpa [projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)] using h02
    have heq := ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode (left_mem_Icc.mpr zero_le_one)
      (h02'.trans h01.symm) ((γ_bch (τ, x₀)).continuous.comp continuous_projIcc).continuousOn
      hc1 hd2 (fun t ht ↦ by simpa only [add_zero] using hd1 t ht)
      fun s _ ↦ analyticOnNhd_bchSwitchedVF hD M α τ hf _ (hτD (projIcc 0 1 zero_le_one s))
    simpa [projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)] using
      (heq (right_mem_Icc.mpr zero_le_one)).symm
  have hjet_1d : AnalyticAt ℝ (fun τ ↦ Φ_jet τ x₀) 0 :=
    hjet_an.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hsw_1d : AnalyticAt ℝ (fun τ ↦ Φ_sw τ x₀) 0 :=
    hsw_an.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hderiv_jet_sw : ∀ j ≤ M, iteratedDeriv j (fun τ ↦ Φ_jet τ x₀) 0 =
      iteratedDeriv j (fun τ ↦ Φ_sw τ x₀) 0 := fun j hj ↦ by
    have ht : Tendsto (fun τ : ℝ ↦ (τ, x₀)) (𝓝[>] 0) (𝓝 (0, x₀)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have hz := iteratedDeriv_eq_zero_of_isBigO_nhdsGT
      ((hjet_1d.sub hsw_1d).contDiffAt.of_le (by norm_cast))
      (Asymptotics.isBigO_iff.mpr ⟨0, ((ht.eventually hjet_sw).and ((ht.eventually hev_sw).and
        self_mem_nhdsWithin)).mono fun τ ⟨h1, h2, hτ⟩ ↦ by simp [(h2 hτ.le).2 _ (h1 hτ.le)]⟩) j hj
    rwa [iteratedDeriv_sub (hjet_1d.contDiffAt.of_le (by norm_cast))
      (hsw_1d.contDiffAt.of_le (by norm_cast)), sub_eq_zero] at hz
  have hc_O : c =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ (M + 1) := by
    have hpert_1d : AnalyticAt ℝ (fun τ ↦ Φ_pert (τ, 0) x₀ 1) 0 :=
      (hpert_an 1 (right_mem_Icc.mpr zero_le_one)).comp_of_eq
        ((analyticAt_id.prod analyticAt_const).prod analyticAt_const) rfl
    exact analyticAt_isBigO_pow_of_iteratedDeriv_eq_zero hc_an (hord_tr M fun j hj ↦ by
      change iteratedDeriv j (fun τ ↦ Φ_pert (τ, 0) x₀ 1 - Φ_sw τ x₀) 0 = 0
      rw [iteratedDeriv_fun_sub (hpert_1d.contDiffAt.of_le (by norm_cast))
        (hsw_1d.contDiffAt.of_le (by norm_cast)), hpert_γ.iteratedDeriv_eq j, hderiv_γ_jet j hj,
        hderiv_jet_sw j hj, sub_self])
  obtain ⟨Tstar, hTstar, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((((continuousAt_id (x := (0 : ℝ))).prodMk (continuousAt_const (y := x₀))).tendsto.eventually
      hev_sw).and (hmatch_flow D hD hx₀))
  refine ⟨c, hc_an, hc₀, hc_O, Tstar, hTstar, fun τ hτ ↦ ?_⟩
  have hb := hball τ (by simpa [Real.norm_eq_abs, abs_of_pos hτ.1] using hτ.2)
  obtain ⟨hsw_v, hsw_u⟩ := hb.1 hτ.1.le; obtain ⟨hfl_v, hfl_u⟩ := hb.2
  have hsw_iff : HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D (fun y ↦ G τ y + c τ) 1 x₀ x₀ :=
    ⟨fun h ↦ by nth_rw 2 [hsw_u x₀ h]; exact hfl_v,
     fun h ↦ by nth_rw 2 [hfl_u x₀ h]; exact hsw_v⟩
  exact ⟨(analyticOnNhd_bchSwitchedVF hD M α τ hf).add analyticOnNhd_const,
    (exists_isSwitchedSolution_iff_hasSwitchedFlow hN hα hsum hτ.1 f x₀ x₀).trans hsw_iff,
    hsw_iff⟩

/-- **Order-3 repaired BCHD flow equivalence (`\label{thm1}`, `\eqref{F_general}`)**:
for `3 ≤ M`, `thm1_bch_flow_equivalence` and `bchSwitchedVF_sub_repairedFGeneralOrder3_isBigO`
additionally bound `(bchSwitchedVF M α τ f y + c τ) - repairedFGeneralOrder3 α τ f y = O(τ^4)`
at every `y ∈ D`. -/
theorem thm1_repairedOrder3_flow_equivalence {n M N : ℕ} (hM : 3 ≤ M)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    (hsum : ∑ k, α k = 1) {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) D) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin n),
      AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧ (c =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ (M + 1)) ∧
      (∀ y ∈ D, (fun τ ↦ bchSwitchedVF M α τ f y + c τ -
        repairedFGeneralOrder3 α τ f y) =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ 4) ∧
      ∃ Tstar > 0, ∀ τ ∈ Ioo 0 Tstar,
        let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
          fun y ↦ bchSwitchedVF M α τ f y + c τ
        AnalyticOnNhd ℝ F D ∧
        ((∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ HasFlowValue D F 1 x₀ x₀) ∧
        (HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀) := by
  obtain ⟨c, hc_an, hc₀, hc_O, Tstar, hTstar, hflow⟩ :=
    thm1_bch_flow_equivalence hD hα hsum hf hx₀
  have hpow : (fun τ : ℝ ↦ τ ^ (M + 1)) =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ 4 :=
    Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos)
      fun τ hτ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
        exact pow_le_pow_of_le_one (abs_nonneg τ)
          (by simpa [Real.norm_eq_abs, dist_zero_right] using (Metric.mem_ball.mp hτ).le)
          (by omega)⟩
  refine ⟨c, hc_an, hc₀, hc_O, fun y hy ↦ ?_, Tstar, hTstar, hflow⟩
  rw [show (fun τ ↦ bchSwitchedVF M α τ f y + c τ - repairedFGeneralOrder3 α τ f y) =
      (fun τ ↦ bchSwitchedVF M α τ f y - repairedFGeneralOrder3 α τ f y) + c from
    funext fun _ ↦ by simp only [Pi.add_apply]; abel]
  exact (bchSwitchedVF_sub_repairedFGeneralOrder3_isBigO hD hM α hf hy).add (hc_O.trans hpow)

end Theorem1

/-! ### 4. Planar Bendixson–Dulac Criterion (`\label{cor1}`, L261–269 in `v3`) & Witness -/

section Theorem2AndWitness

/-- **Corollary 1 (`\label{cor1}`, L261–269 in `arXiv:2603.20935v3`, positive Dulac divergence;
`v1` Theorem 2)**: if `F` is `C¹` on simply connected open planar domain `D` with `div (ρ • F) > 0`
a.e. on `D` and `HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀`, then a `τ`-periodic
switched solution starting at `x₀` exists iff `F x₀ = 0`. -/
theorem thm2_of_flowEquiv {N : ℕ} (hN : 0 < N) {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    (hsum : ∑ k, α k = 1) {τ : ℝ} (hτ : 0 < τ)
    {f : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 1 F D) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiffOn ℝ 1 ρ D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, 0 < divergence (fun y ↦ ρ y • F y) x)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D)
    (heq : HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀) :
    (∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0 :=
  (exists_isSwitchedSolution_iff_hasSwitchedFlow hN hα hsum hτ f x₀ x₀).trans
    (heq.trans (hasFlowValue_fixed_iff_eq_zero_of_ae_div_smul_pos
      hD_open hD_sc hF hρ hdiv one_pos hx₀))

/-- **Corollary 1 (`\label{cor1}`, L261–269 in `arXiv:2603.20935v3`, negative Dulac divergence
via `-ρ`; `v1` Theorem 2)**. -/
theorem thm2_of_flowEquiv_neg {N : ℕ} (hN : 0 < N) {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    (hsum : ∑ k, α k = 1) {τ : ℝ} (hτ : 0 < τ)
    {f : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 1 F D) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiffOn ℝ 1 ρ D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, divergence (fun y ↦ ρ y • F y) x < 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D)
    (heq : HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀) :
    (∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0 :=
  (exists_isSwitchedSolution_iff_hasSwitchedFlow hN hα hsum hτ f x₀ x₀).trans
    (heq.trans (hasFlowValue_fixed_iff_eq_zero_of_ae_div_smul_neg
      hD_open hD_sc hF hρ hdiv one_pos hx₀))

/-- **Corollary 1 (`\label{cor1}`, `ρ ≡ 1`, positive divergence; `v1` Remark 2, Section 4.1 L556
in `arXiv:2603.20935v3`)**. -/
theorem rem2_of_flowEquiv {N : ℕ} (hN : 0 < N) {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    (hsum : ∑ k, α k = 1) {τ : ℝ} (hτ : 0 < τ)
    {f : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 1 F D) (hdiv : ∀ᵐ x ∂volume.restrict D, 0 < divergence F x)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D)
    (heq : HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀) :
    (∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0 :=
  (exists_isSwitchedSolution_iff_hasSwitchedFlow hN hα hsum hτ f x₀ x₀).trans
    (heq.trans (hasFlowValue_fixed_iff_eq_zero_of_ae_div_pos hD_open hD_sc hF hdiv one_pos hx₀))

/-- **Corollary 1 (`\label{cor1}`, `ρ ≡ -1`, negative divergence; `v1` Remark 2, Section 4.1 L556
in `arXiv:2603.20935v3`)**. -/
theorem rem2_of_flowEquiv_neg {N : ℕ} (hN : 0 < N) {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    (hsum : ∑ k, α k = 1) {τ : ℝ} (hτ : 0 < τ)
    {f : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 1 F D) (hdiv : ∀ᵐ x ∂volume.restrict D, divergence F x < 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D)
    (heq : HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀) :
    (∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0 :=
  (exists_isSwitchedSolution_iff_hasSwitchedFlow hN hα hsum hτ f x₀ x₀).trans
    (heq.trans (hasFlowValue_fixed_iff_eq_zero_of_ae_div_neg hD_open hD_sc hF hdiv one_pos hx₀))

/-- **Combined Theorem 1 + Corollary 1 (`\label{cor1}`, L261–269 in `arXiv:2603.20935v3`; `v1`
Theorem 2)**: for analytic planar vector fields `f_k` on simply connected open `D`, the
Theorem 1 corrected field `F(y) = bchSwitchedVF M α τ f y + c τ` satisfies the
Bendixson–Dulac periodic-orbit equilibrium equivalence whenever `div(ρ F) > 0` a.e. or `< 0`
a.e. on `D`. -/
theorem thm2_bch_switched_fixed_iff {M N : ℕ} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    (hsum : ∑ k, α k = 1) {f : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) D) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ D) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 2),
      AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧ (c =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ (M + 1)) ∧
      ∃ Tstar > 0, ∀ τ ∈ Ioo 0 Tstar,
        let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun y ↦ bchSwitchedVF M α τ f y + c τ
        ((∀ᵐ x ∂volume.restrict D, 0 < divergence (fun y ↦ ρ y • F y) x) ∨
          (∀ᵐ x ∂volume.restrict D, divergence (fun y ↦ ρ y • F y) x < 0)) →
          ((∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hsum
  obtain ⟨c, hc_an, hc₀, hc_O, Tstar, hTstar, hflow⟩ :=
    thm1_bch_flow_equivalence hD_open hα hsum hf hx₀
  refine ⟨c, hc_an, hc₀, hc_O, Tstar, hTstar, fun τ hτ hdiv ↦ ?_⟩
  obtain ⟨hF_an, _, heq⟩ := hflow τ hτ
  have hF_cd := (hF_an.contDiffOn hD_open.uniqueDiffOn).of_le (le_top : (1 : ℕ∞ω) ≤ ω)
  exact hdiv.elim (fun h ↦ thm2_of_flowEquiv hN hD_open hD_sc hα hsum hτ.1 hF_cd hρ h hx₀ heq)
    fun h ↦ thm2_of_flowEquiv_neg hN hD_open hD_sc hα hsum hτ.1 hF_cd hρ h hx₀ heq

/-- **Combined Theorem 1 + Corollary 1 with `ρ ≡ ±1` (`\label{cor1}`, Section 4.1 L556 in
`arXiv:2603.20935v3`; `v1` Remark 2)**: since `c τ` is spatially constant,
`divergence (fun y ↦ bchSwitchedVF M α τ f y + c τ) x = divergence (bchSwitchedVF M α τ f) x`,
so a.e. constant sign of `divergence (bchSwitchedVF M α τ f)` on `D` directly characterizes
`τ`-periodic switched solutions by `bchSwitchedVF M α τ f x₀ + c τ = 0`. -/
theorem rem2_bch_switched_fixed_iff {M N : ℕ} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    (hsum : ∑ k, α k = 1) {f : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) D) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 2),
      AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧ (c =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ (M + 1)) ∧
      ∃ Tstar > 0, ∀ τ ∈ Ioo 0 Tstar,
        let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun y ↦ bchSwitchedVF M α τ f y + c τ
        ((∀ᵐ x ∂volume.restrict D, 0 < divergence (bchSwitchedVF M α τ f) x) ∨
          (∀ᵐ x ∂volume.restrict D, divergence (bchSwitchedVF M α τ f) x < 0)) →
          ((∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hsum
  obtain ⟨c, hc_an, hc₀, hc_O, Tstar, hTstar, hflow⟩ :=
    thm1_bch_flow_equivalence hD_open hα hsum hf hx₀
  refine ⟨c, hc_an, hc₀, hc_O, Tstar, hTstar, fun τ hτ hdiv ↦ ?_⟩
  obtain ⟨hF_an, _, heq⟩ := hflow τ hτ
  have hF_cd := (hF_an.contDiffOn hD_open.uniqueDiffOn).of_le (le_top : (1 : ℕ∞ω) ≤ ω)
  have hdiv_eq (x) : divergence (fun y ↦ bchSwitchedVF M α τ f y + c τ) x =
      divergence (bchSwitchedVF M α τ f) x := by
    rw [divergence_eq_trace, divergence_eq_trace, fderiv_add_const]
  exact hdiv.elim
    (fun h ↦ rem2_of_flowEquiv hN hD_open hD_sc hα hsum hτ.1 hF_cd
      (h.mono fun x hx ↦ by rwa [hdiv_eq x]) hx₀ heq)
    fun h ↦ rem2_of_flowEquiv_neg hN hD_open hD_sc hα hsum hτ.1 hF_cd
      (h.mono fun x hx ↦ by rwa [hdiv_eq x]) hx₀ heq

/-- **Corollary 1 (`\label{cor1}`, L261–269 in `arXiv:2603.20935v3`, positive Dulac divergence)**:
if `F` is `C¹` on simply connected open planar domain `D` with `div (ρ • F) > 0` a.e. on `D`
and `HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀`, then a `τ`-periodic switched
solution starting at `x₀` exists iff `F x₀ = 0`. -/
theorem cor1_of_flowEquiv {N : ℕ} (hN : 0 < N) {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    (hsum : ∑ k, α k = 1) {τ : ℝ} (hτ : 0 < τ)
    {f : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 1 F D) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiffOn ℝ 1 ρ D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, 0 < divergence (fun y ↦ ρ y • F y) x)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D)
    (heq : HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀) :
    (∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0 :=
  thm2_of_flowEquiv hN hD_open hD_sc hα hsum hτ hF hρ hdiv hx₀ heq

/-- **Corollary 1 (`\label{cor1}`, L261–269 in `arXiv:2603.20935v3`, Dulac multiplier `-ρ`,
i.e., `div (ρ • F) < 0` a.e.)**. -/
theorem cor1_of_flowEquiv_neg {N : ℕ} (hN : 0 < N) {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    (hsum : ∑ k, α k = 1) {τ : ℝ} (hτ : 0 < τ)
    {f : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 1 F D) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiffOn ℝ 1 ρ D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, divergence (fun y ↦ ρ y • F y) x < 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D)
    (heq : HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀) :
    (∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0 :=
  thm2_of_flowEquiv_neg hN hD_open hD_sc hα hsum hτ hF hρ hdiv hx₀ heq

/-- **Combined Theorem 1 + Corollary 1 (`\label{cor1}`, L261–269 in `arXiv:2603.20935v3`)**: for
analytic planar vector fields `f_k` on simply connected open `D`, the Theorem 1 corrected field
`F(y) = bchSwitchedVF M α τ f y + c τ` satisfies the Bendixson–Dulac periodic-orbit
equilibrium equivalence whenever `div(ρ F) > 0` a.e. or `< 0` a.e. on `D`. -/
theorem cor1_bch_switched_fixed_iff {M N : ℕ} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    (hsum : ∑ k, α k = 1) {f : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) D) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ D) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 2),
      AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧ (c =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ (M + 1)) ∧
      ∃ Tstar > 0, ∀ τ ∈ Ioo 0 Tstar,
        let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun y ↦ bchSwitchedVF M α τ f y + c τ
        ((∀ᵐ x ∂volume.restrict D, 0 < divergence (fun y ↦ ρ y • F y) x) ∨
          (∀ᵐ x ∂volume.restrict D, divergence (fun y ↦ ρ y • F y) x < 0)) →
          ((∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0) :=
  thm2_bch_switched_fixed_iff hD_open hD_sc hα hsum hf hρ hx₀

/-- **Combined Theorem 1 + Corollary 1 with `ρ ≡ ±1` (`\label{cor1}`, Section 4.1 L556 in
`arXiv:2603.20935v3`)**: since `c τ` is spatially constant, `divergence (fun y ↦
bchSwitchedVF M α τ f y + c τ) x = divergence (bchSwitchedVF M α τ f) x`, so a.e. constant sign
of `divergence (bchSwitchedVF M α τ f)` on `D` characterizes `τ`-periodic switched solutions by
`bchSwitchedVF M α τ f x₀ + c τ = 0`. -/
theorem cor1_const_mul_bch_switched_fixed_iff {M N : ℕ} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    (hsum : ∑ k, α k = 1) {f : Fin N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) D) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 2),
      AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧ (c =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ (M + 1)) ∧
      ∃ Tstar > 0, ∀ τ ∈ Ioo 0 Tstar,
        let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun y ↦ bchSwitchedVF M α τ f y + c τ
        ((∀ᵐ x ∂volume.restrict D, 0 < divergence (bchSwitchedVF M α τ f) x) ∨
          (∀ᵐ x ∂volume.restrict D, divergence (bchSwitchedVF M α τ f) x < 0)) →
          ((∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0) :=
  rem2_bch_switched_fixed_iff hD_open hD_sc hα hsum hf hx₀

/-- **Concrete planar non-commuting witness** instantiating Theorem 1 and
Corollary 1 (`\label{cor1}`, `ρ ≡ -1`, Section 4.1 L556 in `arXiv:2603.20935v3`) on `D = univ`
with `f₁(x₁, x₂) = (-x₁, -2 x₂)`, `f₂(x₁, x₂) = (-x₁ + 1, -2 x₂)`, `α = ![1/2, 1/2]`, and
`M = 2`. -/
theorem thm1_thm2_planar_noncommuting_witness (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-x 0, -2 * x 1]
    let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-x 0 + 1, -2 * x 1]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := ![f₁, f₂]
    (∀ k, AnalyticOnNhd ℝ (f k) univ) ∧
    VectorField.lieBracket ℝ f₁ f₂ 0 ≠ 0 ∧
    (∀ τ > 0, ∀ x, divergence (bchSwitchedVF 2 α τ f) x = -(3 * τ) ∧
      divergence (bchSwitchedVF 2 α τ f) x < 0) ∧
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 2), AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧
      (c =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ 3) ∧
      ∃ Tstar > 0, ∀ τ ∈ Ioo 0 Tstar,
        let F := fun y ↦ bchSwitchedVF 2 α τ f y + c τ
        ((∃ x, IsSwitchedSolution univ α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0) ∧
        (HasSwitchedFlow univ α τ f x₀ x₀ ↔ HasFlowValue univ F 1 x₀ x₀) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let L₀ : E₂ →L[ℝ] E₂ := ({
    toFun := fun x ↦ WithLp.toLp 2 ![-x 0, -2 * x 1]
    map_add' := fun x y ↦ PiLp.ext fun i ↦ by
      fin_cases i
      · change -(x 0 + y 0) = -x 0 + -y 0; ring
      · change -2 * (x 1 + y 1) = -2 * x 1 + -2 * y 1; ring
    map_smul' := fun c x ↦ PiLp.ext fun i ↦ by
      fin_cases i
      · change -(c * x 0) = c * -x 0; ring
      · change -2 * (c * x 1) = c * (-2 * x 1); ring } :
      E₂ →ₗ[ℝ] E₂).toContinuousLinearMap
  let e₀ : E₂ := WithLp.toLp 2 ![(1 : ℝ), 0]
  let f₁ : E₂ → E₂ := L₀; let f₂ : E₂ → E₂ := fun x ↦ L₀ x + e₀
  have hf₂_eq : (fun x : E₂ ↦ WithLp.toLp 2 ![-x 0 + 1, -2 * x 1]) = f₂ := funext fun x ↦
    PiLp.ext fun i ↦ by fin_cases i; exacts [rfl, (add_zero _).symm]
  let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let f : Fin 2 → E₂ → E₂ := ![f₁, f₂]
  have hf_an : ∀ k : Fin 2, AnalyticOnNhd ℝ (f k) univ := fun k ↦ by
    fin_cases k; exacts [L₀.analyticOnNhd univ, (L₀.analyticOnNhd univ).add analyticOnNhd_const]
  have hfd₁ (x) : fderiv ℝ f₁ x = L₀ := L₀.fderiv
  have hfd₂ (x) : fderiv ℝ f₂ x = L₀ := (L₀.hasFDerivAt.add_const e₀).fderiv
  have hL0e : L₀ e₀ = -e₀ := PiLp.ext fun i ↦ by
    fin_cases i; exacts [rfl, show -(2 : ℝ) * 0 = -0 by norm_num]
  have hbr_ne : VectorField.lieBracket ℝ f₁ f₂ 0 ≠ 0 := by
    have hbr : VectorField.lieBracket ℝ f₁ f₂ 0 = e₀ := by
      rw [vectorFieldBracket_apply, hfd₁, hfd₂]; dsimp only [f₁, f₂]
      rw [map_add, sub_add_cancel_left, hL0e, neg_neg]
    intro h; have h0 := congrArg (fun z : E₂ ↦ z 0) (hbr ▸ h)
    exact one_ne_zero ((rfl : e₀ 0 = 1) ▸ h0)
  have hbch_formula (τ x) : bchSwitchedVF 2 α τ f x = τ • L₀ x + (τ / 2 + τ ^ 2 / 8) • e₀ := by
    let g₁ : E₂ → E₂ := fun y ↦ (τ / 2) • L₀ y
    let g₂ : E₂ → E₂ := fun y ↦ (τ / 2) • L₀ y + (τ / 2) • e₀
    have hg1 : (fun y ↦ (α 0 * τ) • f 0 y) = g₁ :=
      funext fun y ↦ congrArg (· • L₀ y) (by dsimp only [α]; norm_num; ring)
    have hg2 : (fun y ↦ (α (Fin.succ 0) * τ) • f (Fin.succ 0) y) = g₂ := funext fun y ↦ by
      rw [Fin.succ_zero_eq_one]; change (1 / 2 * τ) • (L₀ y + e₀) = _
      rw [smul_add, show (1 / 2 * τ : ℝ) = τ / 2 by ring]
    have hg1_an : AnalyticOnNhd ℝ g₁ univ := analyticOnNhd_const.smul (L₀.analyticOnNhd univ)
    have hg2_an : AnalyticOnNhd ℝ g₂ univ :=
      (analyticOnNhd_const.smul (L₀.analyticOnNhd univ)).add analyticOnNhd_const
    have h1 := vfBchDynkinHomog_one isOpen_univ hg1_an hg2_an (mem_univ x)
    have h2 := vfBchDynkinHomog_two isOpen_univ hg1_an hg2_an (mem_univ x)
    have hbr_g : VectorField.lieBracket ℝ g₁ g₂ x = ((τ / 2) * (τ / 2)) • e₀ := by
      rw [vectorFieldBracket_apply, show fderiv ℝ g₁ x = (τ / 2) • L₀ from by
          rw [show g₁ = (τ / 2) • f₁ from rfl, fderiv_const_smul L₀.differentiableAt, hfd₁],
        show fderiv ℝ g₂ x = (τ / 2) • L₀ from by
          rw [show g₂ = fun y ↦ ((τ / 2) • L₀) y + (τ / 2) • e₀ from rfl, fderiv_add_const,
            ContinuousLinearMap.fderiv]]
      dsimp only [g₁, g₂]; simp only [smul_apply, map_add, sub_add_eq_sub_sub, sub_self, zero_sub,
        map_smul, hL0e, smul_neg, neg_neg, smul_smul]
    rw [bchSwitchedVF_apply, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, hg1, hg2,
      bchMultiStepVF_cons_cons, bchMultiStepVF_singleton, bchStepVF_apply,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide), Finset.sum_singleton,
      h1, h2, hbr_g]
    change (g₁ x + g₂ x) + _ = _; dsimp only [g₁, g₂]
    rw [← add_assoc, ← add_smul, add_assoc, smul_smul, ← add_smul]; congr 1 <;> congr 1 <;> ring
  have hdiv : ∀ τ > 0, ∀ x, divergence (bchSwitchedVF 2 α τ f) x = -(3 * τ) ∧
      divergence (bchSwitchedVF 2 α τ f) x < 0 := fun τ hτ x ↦ by
    have hfd : fderiv ℝ (bchSwitchedVF 2 α τ f) x = τ • L₀ := by
      rw [show bchSwitchedVF 2 α τ f = fun y ↦ (τ • L₀) y + (τ / 2 + τ ^ 2 / 8) • e₀ from
        funext (hbch_formula τ), fderiv_add_const, ContinuousLinearMap.fderiv]
    have hval : divergence (bchSwitchedVF 2 α τ f) x = -(3 * τ) := by
      rw [divergence_def, Matrix.trace_fin_two, jacobianMatrix_apply, jacobianMatrix_apply, hfd]
      change τ * (L₀ (EuclideanSpace.single 0 1)) 0 + τ * (L₀ (EuclideanSpace.single 1 1)) 1 = _
      dsimp only [L₀, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        EuclideanSpace.single]
      simp; ring
    exact ⟨hval, by linarith⟩
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by fin_cases k <;> norm_num [α]
  have hsum : ∑ k, α k = 1 := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, α]
    norm_num
  obtain ⟨c, hc_an, hc₀, hc_O, Tstar, hTstar, hflow⟩ :=
    thm1_bch_flow_equivalence (M := 2) isOpen_univ hα_pos hsum hf_an (mem_univ x₀)
  rw [hf₂_eq]; refine ⟨hf_an, hbr_ne, hdiv, c, hc_an, hc₀, hc_O, Tstar, hTstar, fun τ hτ ↦ ?_⟩
  obtain ⟨hF_an, _, heq⟩ := hflow τ hτ
  have hF_cd := (hF_an.contDiffOn isOpen_univ.uniqueDiffOn).of_le (le_top : (1 : ℕ∞ω) ≤ ω)
  have hdiv_F : ∀ᵐ x ∂volume.restrict univ,
      divergence (fun y ↦ bchSwitchedVF 2 α τ f y + c τ) x < 0 := ae_of_all _ fun x ↦ by
    rw [divergence_eq_trace, fderiv_add_const, ← divergence_eq_trace]; exact (hdiv τ hτ.1 x).2
  exact ⟨rem2_of_flowEquiv_neg (by norm_num) isOpen_univ
    (convex_univ.isSimplyConnected univ_nonempty) hα_pos hsum hτ.1 hF_cd hdiv_F
    (mem_univ x₀) heq, heq⟩

end Theorem2AndWitness

end

end Papers.arxiv_2603_20935
