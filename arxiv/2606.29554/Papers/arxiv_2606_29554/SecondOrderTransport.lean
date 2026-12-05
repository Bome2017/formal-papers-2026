module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Sweeney, "Optimizer Memory Makes
   Shuffle Order a First-Order Source of Fine-Tuning Noise", arXiv:2606.29554 (v1),
   https://arxiv.org/abs/2606.29554. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29554.OptimizerKernels
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frozen-$P$ Second-Order Transport, Balanced Edge Curl, and Local Diagnostics

Formalization of Section 4 (`prop:second-order-transport`, `eq:second-order-word`, `eq:rho`,
`eq:edge-decomp-main`, `eq:curl-main`, `eq:rhocurl`, `eq:chi`, and local scalar sortability),
Appendices A.5–A.6 (`app:transport-weight-decay`, `app:edge-decomp`), and Algorithm 1
(`alg:diagnostic-app` in `appendix/B_experimental_protocol.tex`) of John Sweeney,
*Optimizer Memory Makes Shuffle Order a First-Order Source of Fine-Tuning Noise*
(`arXiv:2606.29554v1`).

## Main declarations

- `Papers.arxiv_2606_29554.frozenPSecondCoeff`, `Papers.arxiv_2606_29554.frozenPLiveStep`, and
  `Papers.arxiv_2606_29554.frozenP_second_order_expansion`: Frozen-preconditioner second-order
  curvature transport coefficient `C_2(w)` and `O(\eta^3)` live-gradient Taylor expansion
  (`prop:second-order-transport`, `eq:second-order-word`).
- `Papers.arxiv_2606_29554.frozenPWeightDecayAddendum`,
  `Papers.arxiv_2606_29554.frozenFGStepWithDecay`,
  `Papers.arxiv_2606_29554.frozenPLiveStepWithDecay`,
  `Papers.arxiv_2606_29554.frozenFGStepWithDecay_expansion`,
  `Papers.arxiv_2606_29554.frozenPLiveStepWithDecay_residual_expansion`, and
  `Papers.arxiv_2606_29554.secondOrderWeightDecay_balanced_potential`: Decoupled
  weight-decay frozen-gradient and live trajectories, `O(\eta^2)` and `O(|\eta|^3)` residual
  expansions, and proof that the balanced-block addendum contrast is a conservative scalar
  potential difference (`sections/03_first_order.tex:18`, `app:transport-weight-decay`).
- `Papers.arxiv_2606_29554.curvatureContraction`,
  `Papers.arxiv_2606_29554.warmCurvatureContraction`,
  `Papers.arxiv_2606_29554.secondOrderSelfCoeff`,
  `Papers.arxiv_2606_29554.secondOrderCrossCoeff`,
  `Papers.arxiv_2606_29554.secondOrderWarmCoeff`, and
  `Papers.arxiv_2606_29554.secondOrder_balanced_edge_decomp`: Exact finite-clock decomposition
  of the second-order balanced-block edge contrast `e_{ij}^{(2)}` (`eq:edge-decomp-main`,
  `app:edge-decomp`).
- `Papers.arxiv_2606_29554.trustRegionRatio`, `Papers.arxiv_2606_29554.conservativityGap`,
  `Papers.arxiv_2606_29554.curlRadius`, `Papers.arxiv_2606_29554.triangleCurl`, and
  `Papers.arxiv_2606_29554.secondOrder_triangleCurl_eq`: Trust-region ratio `\rho`,
  conservativity gap `\chi`, curl radius `\rho_{\mathrm{curl}}`, and directed triangle curl
  telescoping (`eq:rho`, `eq:chi`, `eq:rhocurl`, `eq:curl-main`).
- `Papers.arxiv_2606_29554.scalar_sortable_sign_iff`,
  `Papers.arxiv_2606_29554.scalar_sortable_no_directed_3cycle`, and
  `Papers.arxiv_2606_29554.directed_3cycle_witness`: Local scalar sortability theorem under
  `|B_{ij}| < |\Pi_{ij}|` and explicit Euclidean 3-domain cyclic sharpness witness
  (`sections/04_second_order.tex:52`).
- `Papers.arxiv_2606_29554.DiagnosticRegime` and
  `Papers.arxiv_2606_29554.classifyDiagnosticRegime`: Regime classification of the local
  AdamW order diagnostic (`alg:diagnostic-app`).

## Source correspondence

- `sections/04_second_order.tex`: , ,
  , , ,
  , , , ,
  and local scalar sortability (`line 52`).
- `appendix/A_proofs.tex`:  (`lines 151-158`) and
   (`lines 164-200`).
- `appendix/B_experimental_protocol.tex`:  (`lines 47-70`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29554

open Asymptotics Filter Finset Topology

section SecondOrderTransport

variable {Domain : Type*}

/-- Frozen-preconditioner second-order transport coefficient (`eq:second-order-word`,
`sections/04_second_order.tex:15`):
`C_2(w) = \sum_{t : \mathrm{Fin}\,K} W_{t,K}^{(s,\beta)} P_0 H_{w_t}`
`(\sum_{r : \mathrm{Fin}\,t} W_{r,t}^{(s,\beta)} P_0 g_{w_r} + A_t^{(s,\beta)} P_0 m_0)`. -/
noncomputable def frozenPSecondCoeff {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →ₗ[ℝ] Θ)
    (s : ℕ) (β : ℝ) (m₀ : Θ) (w : List Domain) : Θ :=
  ∑ t : Fin w.length,
    (adamWKernel s β t.1 w.length) •
      P₀ (H w[t]
        ((adamWWarmCoeff s β t.1) • (P₀ m₀) +
          ∑ r : Fin t.1, (adamWKernel s β r.1 t.1) •
            P₀ (g (w.take t.1)[r])))

theorem frozenPSecondCoeff_def {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →ₗ[ℝ] Θ)
    (s : ℕ) (β : ℝ) (m₀ : Θ) (w : List Domain) :
    frozenPSecondCoeff P₀ g H s β m₀ w =
      ∑ t : Fin w.length,
        (adamWKernel s β t.1 w.length) •
          P₀ (H w[t]
            ((adamWWarmCoeff s β t.1) • (P₀ m₀) +
              ∑ r : Fin t.1, (adamWKernel s β r.1 t.1) •
                P₀ (g (w.take t.1)[r]))) := by
  rfl

/-- Live-gradient frozen-preconditioner AdamW trajectory evolving `(m, \theta)` along `w`
with step size `\eta` (`appendix/A_proofs.tex:153-157`). -/
noncomputable def frozenPLiveStep {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (gLive : Domain → Θ → Θ) (β : ℝ) :
    ℕ → ℝ → List Domain → Θ → Θ → Θ
  | _, _, [], _, θ => θ
  | s, η, D :: w, m, θ =>
    let m' := β • m + (1 - β) • gLive D θ
    let θ' := θ - (η / (1 - β ^ (s + 1))) • P₀ m'
    frozenPLiveStep P₀ gLive β (s + 1) η w m' θ'

@[simp]
theorem frozenPLiveStep_nil {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (gLive : Domain → Θ → Θ) (β : ℝ)
    (s : ℕ) (η : ℝ) (m θ : Θ) :
    frozenPLiveStep P₀ gLive β s η [] m θ = θ := by
  rfl

@[simp]
theorem frozenPLiveStep_cons {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (gLive : Domain → Θ → Θ) (β : ℝ)
    (s : ℕ) (η : ℝ) (D : Domain) (w : List Domain) (m θ : Θ) :
    frozenPLiveStep P₀ gLive β s η (D :: w) m θ =
      let m' := β • m + (1 - β) • gLive D θ
      frozenPLiveStep P₀ gLive β (s + 1) η w m'
        (θ - (η / (1 - β ^ (s + 1))) • P₀ m') := by
  rfl

private lemma adamWWarmCoeff_succ_step (s n : ℕ) (β : ℝ) :
    (adamWWarmCoeff (s + 1) β n) * β + 1 / (1 - β ^ (s + 1)) * β =
      adamWWarmCoeff s β (n + 1) := by
  have hwarm_rhs : adamWWarmCoeff s β (n + 1) =
      β / (1 - β ^ (s + 1)) +
        ∑ q ∈ Finset.range n, β ^ (q + 1 + 1) / (1 - β ^ (s + (q + 1) + 1)) := by
    rw [adamWWarmCoeff_def, Finset.sum_range_succ', Nat.add_zero, pow_one, add_comm]
  rw [hwarm_rhs, adamWWarmCoeff_def, Finset.sum_mul]
  have hterm : ∀ q ∈ Finset.range n,
      β ^ (q + 1) / (1 - β ^ (s + 1 + q + 1)) * β =
      β ^ (q + 1 + 1) / (1 - β ^ (s + (q + 1) + 1)) := by
    intro q _
    have hs : s + 1 + q + 1 = s + (q + 1) + 1 := by omega
    rw [hs]; ring
  rw [Finset.sum_congr rfl hterm]; ring

private lemma adamWKernel_zero_succ_step (s n : ℕ) (β : ℝ) :
    1 / (1 - β ^ (s + 1)) * (1 - β) + (adamWWarmCoeff (s + 1) β n) * (1 - β) =
      adamWKernel s β 0 (n + 1) := by
  rw [adamWWarmCoeff_def, adamWKernel_def,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ n), Nat.sub_self, pow_zero,
    Nat.add_zero, mul_add]
  congr 1
  · ring
  · rw [mul_comm (1 - β)]
    congr 1
    refine Finset.sum_bij (fun (q : ℕ) _ => q + 1) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_range] at hq
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro q₁ _ q₂ _ h; omega
    · intro t ht; simp only [Finset.mem_Ico] at ht
      exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro q _
      have hs : s + 1 + q + 1 = s + (q + 1) + 1 := by omega
      simp [hs]

private lemma adamWKernel_succ_succ_step (s i n : ℕ) (β : ℝ) :
    adamWKernel (s + 1) β i n = adamWKernel s β (i + 1) (n + 1) := by
  rw [adamWKernel_def, adamWKernel_def]
  congr 1
  refine Finset.sum_bij (fun (t : ℕ) _ => t + 1) ?_ ?_ ?_ ?_
  · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
  · intro t₁ _ t₂ _ h; omega
  · intro t ht; simp only [Finset.mem_Ico] at ht
    exact ⟨t - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro t _
    have hs : s + 1 + t + 1 = s + (t + 1) + 1 := by omega
    simp [hs]

private noncomputable def frozenPSecondUnrolledWithDecay {Θ : Type*}
    [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →ₗ[ℝ] Θ)
    (s : ℕ) (β lam : ℝ) (θ₀ : Θ) : List Domain → Θ → Θ → Θ → Θ
  | [], _, _, _ => 0
  | D :: w, m, dm, dθ =>
    let α := 1 / (1 - β ^ (s + 1))
    let m' := β • m + (1 - β) • g D
    let dm' := β • dm + (1 - β) • H D dθ
    let dθ' := dθ - α • P₀ m' - lam • θ₀
    (-α) • P₀ dm' + frozenPSecondUnrolledWithDecay P₀ g H (s + 1) β lam θ₀ w m' dm' dθ'

private lemma frozenPSecondUnrolledWithDecay_eq_general {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →ₗ[ℝ] Θ)
    (s : ℕ) (β lam : ℝ) (θ₀ : Θ) (w : List Domain) (m dm dθ : Θ) :
    frozenPSecondUnrolledWithDecay P₀ g H s β lam θ₀ w m dm dθ =
      -(adamWWarmCoeff s β w.length) • P₀ dm -
        ∑ t : Fin w.length, (adamWKernel s β t.1 w.length) •
          P₀ (H w[t] (dθ + frozenPFirstCoeff P₀ g s β m (w.take t.1) -
            ((t.1 : ℝ) * lam) • θ₀)) := by
  induction w generalizing s m dm dθ with
  | nil => simp [frozenPSecondUnrolledWithDecay, adamWWarmCoeff_def]
  | cons D w ih =>
    rw [frozenPSecondUnrolledWithDecay, ih]
    let α := 1 / (1 - β ^ (s + 1))
    let m' := β • m + (1 - β) • g D
    let dm' := β • dm + (1 - β) • H D dθ
    let dθ' := dθ - α • P₀ m' - lam • θ₀
    have hPdm : P₀ dm' = β • P₀ dm + (1 - β) • P₀ (H D dθ) := by
      dsimp [dm']; rw [map_add, map_smul, map_smul]
    have htake : ∀ i : Fin w.length,
        dθ' + frozenPFirstCoeff P₀ g (s + 1) β m' (w.take i.1) - ((i.1 : ℝ) * lam) • θ₀ =
          dθ + frozenPFirstCoeff P₀ g s β m ((D :: w).take (i.1 + 1)) -
            (((i.1 + 1 : ℕ) : ℝ) * lam) • θ₀ := by
      intro i
      rw [← frozenP_first_order_expansion, ← frozenP_first_order_expansion,
        List.take_succ_cons, frozenPUnrolledDisp_cons]
      dsimp [dθ', α, m']
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul, neg_smul]
      abel
    have htake0 : frozenPFirstCoeff P₀ g s β m ((D :: w).take 0) = 0 := by
      rw [List.take_zero, ← frozenP_first_order_expansion, frozenPUnrolledDisp_nil]
    have hsum_rhs : ∑ t : Fin (D :: w).length,
          (adamWKernel s β t.1 (D :: w).length) •
            P₀ (H (D :: w)[t] (dθ + frozenPFirstCoeff P₀ g s β m ((D :: w).take t.1) -
              ((t.1 : ℝ) * lam) • θ₀)) =
        (adamWKernel s β 0 (w.length + 1)) • P₀ (H D dθ) +
          ∑ i : Fin w.length, (adamWKernel (s + 1) β i.1 w.length) •
            P₀ (H w[i.1] (dθ' + frozenPFirstCoeff P₀ g (s + 1) β m' (w.take i.1) -
              ((i.1 : ℝ) * lam) • θ₀)) := by
      change (∑ t : Fin (w.length + 1),
        (adamWKernel s β t.1 (w.length + 1)) •
          P₀ (H (D :: w)[t.1] (dθ + frozenPFirstCoeff P₀ g s β m ((D :: w).take t.1) -
            ((t.1 : ℝ) * lam) • θ₀))) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        adamWKernel_succ_succ_step, Nat.cast_zero, zero_mul, zero_smul, sub_zero]
      congr 1
      · rw [htake0, add_zero]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [htake i]
    have hwarm_len : adamWWarmCoeff s β (D :: w).length = adamWWarmCoeff s β (w.length + 1) := rfl
    rw [hwarm_len, hsum_rhs, hPdm, ← adamWWarmCoeff_succ_step, ← adamWKernel_zero_succ_step]
    simp only [smul_add, neg_add_rev, add_smul, smul_smul, neg_smul, neg_mul]
    abel

private lemma neg_frozenPFirstCoeff_take {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (s : ℕ) (β : ℝ) (m₀ : Θ) (w : List Domain)
    (t : Fin w.length) :
    -(frozenPFirstCoeff P₀ g s β m₀ (w.take t.1)) =
      (adamWWarmCoeff s β t.1) • (P₀ m₀) +
        ∑ r : Fin t.1, (adamWKernel s β r.1 t.1) • P₀ (g (w.take t.1)[r]) := by
  rw [frozenPFirstCoeff_def]
  have hlen : (w.take t.1).length = t.1 := by simp [Nat.le_of_lt t.2]
  rw [sub_eq_add_neg, neg_add, neg_smul, neg_neg, neg_neg]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [hlen]
  · have hs1 : ∑ r : Fin (w.take t.1).length,
          (adamWKernel s β r.1 (w.take t.1).length) • P₀ (g (w.take t.1)[r]) =
        ∑ r ∈ Finset.range (w.take t.1).length,
          (adamWKernel s β r (w.take t.1).length) • P₀ (g ((w.take t.1).getD r w[t])) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r.2, Option.getD_some]
      rfl
    have hs2 : ∑ r : Fin t.1,
          (adamWKernel s β r.1 t.1) • P₀ (g (w.take t.1)[r]) =
        ∑ r ∈ Finset.range t.1,
          (adamWKernel s β r t.1) • P₀ (g ((w.take t.1).getD r w[t])) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrt : r.1 < (w.take t.1).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrt, Option.getD_some]
      rfl
    rw [hs1, hs2, hlen]

private lemma isBigO_abs_cube_sq :
    (fun η : ℝ => |η| ^ 3) =O[𝓝 0] fun η : ℝ => η ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Eventually.mono (Metric.ball_mem_nhds 0 zero_lt_one) fun η hη => ?_⟩
  change dist η 0 < 1 at hη
  rw [dist_zero_right, Real.norm_eq_abs] at hη
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg η) 3), Real.norm_of_nonneg (sq_nonneg η),
    one_mul, ← sq_abs]
  have hpow : |η| ^ 3 = |η| ^ 2 * |η| := by ring
  rw [hpow]
  exact mul_le_of_le_one_right (sq_nonneg _) hη.le

private lemma isBigO_sq_id :
    (fun η : ℝ => η ^ 2) =O[𝓝 0] fun η : ℝ => η := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Eventually.mono (Metric.ball_mem_nhds 0 zero_lt_one) fun η hη => ?_⟩
  change dist η 0 < 1 at hη
  rw [dist_zero_right, Real.norm_eq_abs] at hη
  rw [Real.norm_of_nonneg (sq_nonneg η), Real.norm_eq_abs, one_mul, ← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) hη.le

private lemma isBigO_smul_cube {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (c : ℝ) {f : ℝ → Θ} (hf : f =O[𝓝 0] fun η : ℝ => η ^ 2) :
    (fun η : ℝ => (η * c) • f η) =O[𝓝 0] fun η : ℝ => |η| ^ 3 := by
  have hid : (fun η : ℝ => η * c) =O[𝓝 0] fun η : ℝ => |η| := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|c|, Eventually.of_forall fun η => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_mul, mul_comm]
  convert hid.smul hf using 1
  ext η
  rw [smul_eq_mul, ← sq_abs]
  ring

private lemma liveMomentum_step_isBigO {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (g : Domain → Θ) (H : Domain → Θ →L[ℝ] Θ) (gLive : Domain → Θ → Θ)
    (θ₀ : Θ) {δR CR : ℝ} (hδR : 0 < δR) (hCR : 0 ≤ CR)
    (hTaylor : ∀ D h, ‖h‖ ≤ δR → ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ CR * ‖h‖ ^ 2)
    (D : Domain) (β : ℝ) (m_base dm dθ : Θ) {m θ : ℝ → Θ}
    (hm : (fun η : ℝ => m η - (m_base + η • dm)) =O[𝓝 0] fun η : ℝ => η ^ 2)
    (hθ_sq : (fun η : ℝ => θ η - (θ₀ + η • dθ)) =O[𝓝 0] fun η : ℝ => η ^ 2) :
    (fun η : ℝ => (β • m η + (1 - β) • gLive D (θ η)) -
      ((β • m_base + (1 - β) • g D) + η • (β • dm + (1 - β) • H D dθ)))
      =O[𝓝 0] fun η : ℝ => η ^ 2 := by
  have hdiff_eq : ∀ η : ℝ, θ η - θ₀ = η • dθ + (θ η - (θ₀ + η • dθ)) := fun η => by abel
  have hdiff_O_lin : (fun η : ℝ => θ η - θ₀) =O[𝓝 0] fun η : ℝ => η := by
    have h1 : (fun η : ℝ => η • dθ) =O[𝓝 0] fun η : ℝ => η := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖dθ‖, Eventually.of_forall fun η => ?_⟩
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
    convert h1.add (hθ_sq.trans isBigO_sq_id) using 1
    ext η; exact hdiff_eq η
  have hrem_O : (fun η : ℝ => gLive D (θ η) - (g D + H D (θ η - θ₀)))
      =O[𝓝 0] fun η : ℝ => η ^ 2 := by
    rcases Asymptotics.isBigO_iff.mp hdiff_O_lin with ⟨C₁, hC₁⟩
    let C₁' := max C₁ 0
    have hC₁' : 0 ≤ C₁' := le_max_right _ _
    have hC₁_ev : ∀ᶠ η : ℝ in 𝓝 0, ‖θ η - θ₀‖ ≤ C₁' * |η| :=
      hC₁.mono fun η hη => by
        rw [Real.norm_eq_abs] at hη
        exact le_trans hη (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    let δ₁ := δR / (C₁' + 1)
    have hδ₁ : 0 < δ₁ := div_pos hδR (by positivity)
    rw [Asymptotics.isBigO_iff]
    refine ⟨CR * C₁' ^ 2, ?_⟩
    filter_upwards [hC₁_ev, Metric.ball_mem_nhds 0 hδ₁] with η hη_norm hη_ball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη_ball
    have hsmall : ‖θ η - θ₀‖ ≤ δR := by
      calc ‖θ η - θ₀‖ ≤ C₁' * |η| := hη_norm
        _ ≤ (C₁' + 1) * δ₁ := by
            refine mul_le_mul (by linarith) hη_ball.le (abs_nonneg _) (by positivity)
        _ = δR := by dsimp [δ₁]; field_simp
    have hadd : θ₀ + (θ η - θ₀) = θ η := add_sub_cancel θ₀ (θ η)
    have ht := hTaylor D (θ η - θ₀) hsmall
    rw [hadd] at ht
    rw [Real.norm_of_nonneg (sq_nonneg η)]
    calc ‖gLive D (θ η) - (g D + H D (θ η - θ₀))‖
        ≤ CR * ‖θ η - θ₀‖ ^ 2 := ht
      _ ≤ CR * (C₁' * |η|) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hη_norm 2) hCR
      _ = CR * C₁' ^ 2 * η ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hg_O : (fun η : ℝ => gLive D (θ η) - (g D + η • H D dθ)) =O[𝓝 0] fun η : ℝ => η ^ 2 := by
    have hH_rem : (fun η : ℝ => H D (θ η - (θ₀ + η • dθ))) =O[𝓝 0] fun η : ℝ => η ^ 2 :=
      ((H D).isBigO_comp _ (𝓝 0)).trans hθ_sq
    convert hrem_O.add hH_rem using 1
    ext η
    have hlin : H D (θ η - θ₀) = η • H D dθ + H D (θ η - (θ₀ + η • dθ)) := by
      rw [hdiff_eq η, map_add, map_smul]
    rw [hlin]
    abel
  have h1 := hm.const_smul_left β
  have h2 := hg_O.const_smul_left (1 - β)
  convert h1.add h2 using 1
  ext η
  simp only [Pi.smul_apply, smul_add, smul_sub, smul_smul, mul_comm η]
  abel

private lemma frozenPLiveStep_step_isBigO {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P₀ : Θ →L[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →L[ℝ] Θ) (gLive : Domain → Θ → Θ)
    (θ₀ : Θ) {δR CR : ℝ} (hδR : 0 < δR) (hCR : 0 ≤ CR)
    (hTaylor : ∀ D h, ‖h‖ ≤ δR → ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ CR * ‖h‖ ^ 2)
    (D : Domain) (s : ℕ) (β : ℝ) (m_base dm dθ ddθ : Θ) {m θ : ℝ → Θ}
    (hm : (fun η : ℝ => m η - (m_base + η • dm)) =O[𝓝 0] fun η : ℝ => η ^ 2)
    (hθ : (fun η : ℝ => θ η - (θ₀ + η • dθ + (η ^ 2) • ddθ)) =O[𝓝 0] fun η : ℝ => |η| ^ 3) :
    let α := 1 / (1 - β ^ (s + 1))
    let m_base' := β • m_base + (1 - β) • g D
    let dm' := β • dm + (1 - β) • H D dθ
    let dθ' := dθ - α • P₀ m_base'
    let ddθ' := ddθ - α • P₀ dm'
    (fun η : ℝ => (β • m η + (1 - β) • gLive D (θ η)) - (m_base' + η • dm'))
      =O[𝓝 0] (fun η : ℝ => η ^ 2) ∧
    (fun η : ℝ => (θ η - (η / (1 - β ^ (s + 1))) • P₀ (β • m η + (1 - β) • gLive D (θ η))) -
      (θ₀ + η • dθ' + (η ^ 2) • ddθ')) =O[𝓝 0] (fun η : ℝ => |η| ^ 3) := by
  dsimp only
  set α := 1 / (1 - β ^ (s + 1))
  set m_base' := β • m_base + (1 - β) • g D
  set dm' := β • dm + (1 - β) • H D dθ
  set dθ' := dθ - α • P₀ m_base'
  set ddθ' := ddθ - α • P₀ dm'
  have hθ_sq : (fun η : ℝ => θ η - (θ₀ + η • dθ)) =O[𝓝 0] fun η : ℝ => η ^ 2 := by
    have hddθ_O : (fun η : ℝ => (η ^ 2) • ddθ) =O[𝓝 0] fun η : ℝ => η ^ 2 := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖ddθ‖, Eventually.of_forall fun η => ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η), mul_comm]
    convert hddθ_O.add (hθ.trans isBigO_abs_cube_sq) using 1
    ext η; abel
  have hm_next := liveMomentum_step_isBigO g H gLive θ₀ hδR hCR hTaylor D β m_base dm dθ hm hθ_sq
  refine ⟨hm_next, ?_⟩
  have hη_Pm := isBigO_smul_cube α ((P₀.isBigO_comp _ (𝓝 0)).trans hm_next)
  convert hθ.sub hη_Pm using 1
  ext η
  have hP_eval : P₀ (β • m η + (1 - β) • gLive D (θ η)) =
      P₀ m_base' + η • P₀ dm' +
        P₀ ((β • m η + (1 - β) • gLive D (θ η)) - (m_base' + η • dm')) := by
    rw [← map_smul, ← map_add, ← map_add]
    congr 1
    abel
  have hdiv : η / (1 - β ^ (s + 1)) = η * α := by dsimp [α]; ring
  rw [hdiv, hP_eval]
  dsimp only [dθ', ddθ', m_base', dm']
  simp only [smul_add, smul_sub, smul_smul]
  have hsq : η * α * η = η ^ 2 * α := by ring
  rw [hsq]
  abel

private lemma frozenPLiveStep_asymptotic_aux {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P₀ : Θ →L[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →L[ℝ] Θ) (gLive : Domain → Θ → Θ)
    (θ₀ : Θ) {δR CR : ℝ} (hδR : 0 < δR) (hCR : 0 ≤ CR)
    (hTaylor : ∀ D h, ‖h‖ ≤ δR → ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ CR * ‖h‖ ^ 2)
    (β : ℝ) (w : List Domain) (s : ℕ) (m_base dm dθ ddθ : Θ) {m θ : ℝ → Θ}
    (hm : (fun η : ℝ => m η - (m_base + η • dm)) =O[𝓝 0] fun η : ℝ => η ^ 2)
    (hθ : (fun η : ℝ => θ η - (θ₀ + η • dθ + (η ^ 2) • ddθ)) =O[𝓝 0] fun η : ℝ => |η| ^ 3) :
    (fun η : ℝ => frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η w (m η) (θ η) -
      (θ₀ + η • (dθ + frozenPUnrolledDisp (P₀ : Θ →ₗ[ℝ] Θ) g s β w m_base) +
        (η ^ 2) • (ddθ + frozenPSecondUnrolledWithDecay (P₀ : Θ →ₗ[ℝ] Θ) g
          (fun D => (H D : Θ →ₗ[ℝ] Θ)) s β 0 0 w m_base dm dθ)))
      =O[𝓝 0] fun η : ℝ => |η| ^ 3 := by
  induction w generalizing s m_base dm dθ ddθ m θ with
  | nil =>
    convert hθ using 1
    ext η
    simp [frozenPLiveStep, frozenPUnrolledDisp_nil, frozenPSecondUnrolledWithDecay]
  | cons D w ih =>
    rcases frozenPLiveStep_step_isBigO P₀ g H gLive θ₀ hδR hCR hTaylor D s β
      m_base dm dθ ddθ hm hθ with ⟨hm', hθ'⟩
    let α := 1 / (1 - β ^ (s + 1))
    let m_base' := β • m_base + (1 - β) • g D
    let dm' := β • dm + (1 - β) • H D dθ
    have hrec := ih (s + 1) m_base' dm' (dθ - α • P₀ m_base') (ddθ - α • P₀ dm') hm' hθ'
    convert hrec using 1
    ext η
    simp only [frozenPLiveStep, frozenPUnrolledDisp_cons, frozenPSecondUnrolledWithDecay,
      ContinuousLinearMap.coe_coe, zero_smul, sub_zero]
    have hfirst_eq : dθ - α • P₀ m_base' +
        frozenPUnrolledDisp (↑P₀) g (s + 1) β w m_base' =
      dθ + ((-α) • P₀ m_base' + frozenPUnrolledDisp (↑P₀) g (s + 1) β w m_base') := by
      rw [sub_eq_add_neg, add_assoc, neg_smul]
    have hsec_eq : ddθ - α • P₀ dm' +
        frozenPSecondUnrolledWithDecay (↑P₀) g (fun D => ↑(H D)) (s + 1) β 0 0 w m_base' dm'
          (dθ - α • P₀ m_base') =
      ddθ + ((-α) • P₀ dm' +
        frozenPSecondUnrolledWithDecay (↑P₀) g (fun D => ↑(H D)) (s + 1) β 0 0 w m_base' dm'
          (dθ - α • P₀ m_base')) := by
      rw [sub_eq_add_neg, add_assoc, neg_smul]
    dsimp only [α, m_base', dm'] at hfirst_eq hsec_eq ⊢
    rw [hfirst_eq, hsec_eq]

/-- **Proposition 3** (`prop:second-order-transport`, `eq:second-order-word`):
Under a local second-order Taylor expansion `g_D(\theta_0 + h) = g_D + H_D h + O(\|h\|^2)`,
the live frozen-preconditioner AdamW trajectory satisfies
`\theta_K(w) = \theta_0 + \eta C_1(w) + \eta^2 C_2(w) + O(\eta^3)` as `\eta \to 0`. -/
theorem frozenP_second_order_expansion {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P₀ : Θ →L[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →L[ℝ] Θ) (gLive : Domain → Θ → Θ)
    (θ₀ m₀ : Θ) {δR CR : ℝ} (hδR : 0 < δR) (hCR : 0 ≤ CR)
    (hTaylor : ∀ D h, ‖h‖ ≤ δR → ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ CR * ‖h‖ ^ 2)
    (s : ℕ) (β : ℝ) (w : List Domain) :
    (fun η : ℝ =>
      frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η w m₀ θ₀ -
        (θ₀ + η • frozenPFirstCoeff (P₀ : Θ →ₗ[ℝ] Θ) g s β m₀ w +
          (η ^ 2) • frozenPSecondCoeff (P₀ : Θ →ₗ[ℝ] Θ) g
            (fun D => (H D : Θ →ₗ[ℝ] Θ)) s β m₀ w))
      =O[𝓝 0] fun η : ℝ => |η| ^ 3 := by
  have hm0 : (fun η : ℝ => m₀ - (m₀ + η • (0 : Θ))) =O[𝓝 0] fun η : ℝ => η ^ 2 :=
    (isBigO_zero (fun η : ℝ => η ^ 2) (𝓝 (0 : ℝ))).congr'
      (Eventually.of_forall fun _ => by simp) EventuallyEq.rfl
  have hθ0 : (fun η : ℝ => θ₀ - (θ₀ + η • (0 : Θ) + (η ^ 2) • (0 : Θ)))
      =O[𝓝 0] fun η : ℝ => |η| ^ 3 :=
    (isBigO_zero (fun η : ℝ => |η| ^ 3) (𝓝 (0 : ℝ))).congr'
      (Eventually.of_forall fun _ => by simp) EventuallyEq.rfl
  have hasymp := frozenPLiveStep_asymptotic_aux P₀ g H gLive θ₀ hδR hCR hTaylor β w s
    m₀ 0 0 0 hm0 hθ0
  convert hasymp using 1
  ext η
  have hsec : frozenPSecondUnrolledWithDecay (P₀ : Θ →ₗ[ℝ] Θ) g
      (fun D => (H D : Θ →ₗ[ℝ] Θ)) s β 0 0 w m₀ 0 0 =
      frozenPSecondCoeff (P₀ : Θ →ₗ[ℝ] Θ) g (fun D => (H D : Θ →ₗ[ℝ] Θ)) s β m₀ w := by
    rw [frozenPSecondUnrolledWithDecay_eq_general]
    unfold frozenPSecondCoeff
    simp only [map_zero, smul_zero, zero_sub, zero_add, mul_zero, sub_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← smul_neg, ← map_neg, ← map_neg, neg_frozenPFirstCoeff_take]
  rw [frozenP_first_order_expansion, hsec, zero_add, zero_add]

/-- Decoupled weight-decay prefix addendum to `C_2(w)` (`appendix/A_proofs.tex:157`):
shifting the first-order prefix displacement by `-\lambda t \theta_0` adds
`\lambda \sum_{t : \mathrm{Fin}\,K} t W_{t,K}^{(s,\beta)} P_0 H_{w_t} \theta_0`. -/
noncomputable def frozenPWeightDecayAddendum {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (H : Domain → Θ →ₗ[ℝ] Θ)
    (s : ℕ) (β lam : ℝ) (θ₀ : Θ) (w : List Domain) : Θ :=
  ∑ t : Fin w.length,
    (lam * (t.1 : ℝ) * adamWKernel s β t.1 w.length) • P₀ (H w[t] θ₀)

/-- Full frozen-preconditioner second-order transport coefficient with decoupled weight-decay
prefix addendum (`appendix/A_proofs.tex:157`). -/
noncomputable def frozenPSecondCoeffWithDecay {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →ₗ[ℝ] Θ)
    (s : ℕ) (β lam : ℝ) (m₀ θ₀ : Θ) (w : List Domain) : Θ :=
  frozenPSecondCoeff P₀ g H s β m₀ w + frozenPWeightDecayAddendum P₀ H s β lam θ₀ w

@[simp]
theorem frozenPWeightDecayAddendum_zero {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (H : Domain → Θ →ₗ[ℝ] Θ)
    (s : ℕ) (β : ℝ) (θ₀ : Θ) (w : List Domain) :
    frozenPWeightDecayAddendum P₀ H s β 0 θ₀ w = 0 := by
  simp [frozenPWeightDecayAddendum]

/-- Frozen-gradient AdamW trajectory with decoupled weight decay `\lambda`
(`sections/03_first_order.tex:18`, `appendix/A_proofs.tex:157`). -/
noncomputable def frozenFGStepWithDecay {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (β lam : ℝ) :
    ℕ → ℝ → List Domain → Θ → Θ → Θ
  | _, _, [], _, θ => θ
  | s, η, D :: w, m, θ =>
    let m' := β • m + (1 - β) • g D
    let θ' := θ - (η / (1 - β ^ (s + 1))) • P₀ m' - (η * lam) • θ
    frozenFGStepWithDecay P₀ g β lam (s + 1) η w m' θ'

@[simp]
theorem frozenFGStepWithDecay_nil {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (β lam : ℝ) (s : ℕ) (η : ℝ) (m θ : Θ) :
    frozenFGStepWithDecay P₀ g β lam s η [] m θ = θ := by rfl

@[simp]
theorem frozenFGStepWithDecay_cons {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (β lam : ℝ) (s : ℕ) (η : ℝ)
    (D : Domain) (w : List Domain) (m θ : Θ) :
    frozenFGStepWithDecay P₀ g β lam s η (D :: w) m θ =
      let m' := β • m + (1 - β) • g D
      frozenFGStepWithDecay P₀ g β lam (s + 1) η w m'
        (θ - (η / (1 - β ^ (s + 1))) • P₀ m' - (η * lam) • θ) := by rfl

/-- Live-gradient frozen-preconditioner AdamW trajectory with decoupled weight decay `\lambda`
(`appendix/A_proofs.tex:153-157`). -/
noncomputable def frozenPLiveStepWithDecay {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (gLive : Domain → Θ → Θ) (β lam : ℝ) :
    ℕ → ℝ → List Domain → Θ → Θ → Θ
  | _, _, [], _, θ => θ
  | s, η, D :: w, m, θ =>
    let m' := β • m + (1 - β) • gLive D θ
    let θ' := θ - (η / (1 - β ^ (s + 1))) • P₀ m' - (η * lam) • θ
    frozenPLiveStepWithDecay P₀ gLive β lam (s + 1) η w m' θ'

@[simp]
theorem frozenPLiveStepWithDecay_nil {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (gLive : Domain → Θ → Θ) (β lam : ℝ) (s : ℕ) (η : ℝ) (m θ : Θ) :
    frozenPLiveStepWithDecay P₀ gLive β lam s η [] m θ = θ := by rfl

@[simp]
theorem frozenPLiveStepWithDecay_cons {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (gLive : Domain → Θ → Θ) (β lam : ℝ) (s : ℕ) (η : ℝ)
    (D : Domain) (w : List Domain) (m θ : Θ) :
    frozenPLiveStepWithDecay P₀ gLive β lam s η (D :: w) m θ =
      let m' := β • m + (1 - β) • gLive D θ
      frozenPLiveStepWithDecay P₀ gLive β lam (s + 1) η w m'
        (θ - (η / (1 - β ^ (s + 1))) • P₀ m' - (η * lam) • θ) := by rfl

private lemma frozenFGStepWithDecay_step_isBigO {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (θ₀ : Θ)
    (D : Domain) (s : ℕ) (β lam : ℝ) (m dθ : Θ) {θ : ℝ → Θ}
    (hθ : (fun η : ℝ => θ η - (θ₀ + η • dθ)) =O[𝓝 0] fun η : ℝ => η ^ 2) :
    let α := 1 / (1 - β ^ (s + 1))
    let m' := β • m + (1 - β) • g D
    let dθ' := dθ - α • P₀ m' - lam • θ₀
    (fun η : ℝ =>
      (θ η - (η / (1 - β ^ (s + 1))) • P₀ m' - (η * lam) • θ η) -
        (θ₀ + η • dθ')) =O[𝓝 0] fun η : ℝ => η ^ 2 := by
  dsimp only
  set α := 1 / (1 - β ^ (s + 1))
  set m' := β • m + (1 - β) • g D
  have hdiff_lin : (fun η : ℝ => θ η - θ₀) =O[𝓝 0] fun η : ℝ => η := by
    have h1 : (fun η : ℝ => η • dθ) =O[𝓝 0] fun η : ℝ => η := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖dθ‖, Eventually.of_forall fun η => ?_⟩
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
    convert h1.add (hθ.trans isBigO_sq_id) using 1
    ext η; abel
  have hdec : (fun η : ℝ => (η * lam) • (θ η - θ₀)) =O[𝓝 0] fun η : ℝ => η ^ 2 := by
    have hid : (fun η : ℝ => η * lam) =O[𝓝 0] fun η : ℝ => η := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨|lam|, Eventually.of_forall fun η => ?_⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    convert hid.smul hdiff_lin using 1
    ext η; rw [smul_eq_mul, sq]
  convert hθ.sub hdec using 1
  ext η
  have hdiv : η / (1 - β ^ (s + 1)) = η * α := by dsimp [α]; ring
  rw [hdiv]
  simp only [smul_sub, smul_smul]
  abel

private lemma frozenFGStepWithDecay_asymptotic_aux {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (θ₀ : Θ)
    (β lam : ℝ) (w : List Domain) (s : ℕ) (m dθ : Θ) {θ : ℝ → Θ}
    (hθ : (fun η : ℝ => θ η - (θ₀ + η • dθ)) =O[𝓝 0] fun η : ℝ => η ^ 2) :
    (fun η : ℝ => frozenFGStepWithDecay P₀ g β lam s η w m (θ η) -
      (θ₀ + η • (dθ + frozenPUnrolledDisp P₀ g s β w m - ((w.length : ℝ) * lam) • θ₀)))
      =O[𝓝 0] fun η : ℝ => η ^ 2 := by
  induction w generalizing s m dθ θ with
  | nil =>
    convert hθ using 1
    ext η
    simp [frozenPUnrolledDisp_nil]
  | cons D w ih =>
    let α := 1 / (1 - β ^ (s + 1))
    let m' := β • m + (1 - β) • g D
    have hθ' := frozenFGStepWithDecay_step_isBigO P₀ g θ₀ D s β lam m dθ hθ
    have hrec := ih (s + 1) m' (dθ - α • P₀ m' - lam • θ₀) hθ'
    convert hrec using 1
    ext η
    simp only [frozenFGStepWithDecay_cons, frozenPUnrolledDisp_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    have hcoeff : dθ + ((-α) • P₀ m' + frozenPUnrolledDisp P₀ g (s + 1) β w m') -
        (((w.length : ℝ) + 1) * lam) • θ₀ =
      dθ - α • P₀ m' - lam • θ₀ + frozenPUnrolledDisp P₀ g (s + 1) β w m' -
        ((w.length : ℝ) * lam) • θ₀ := by
      rw [add_mul, one_mul, add_smul, neg_smul]
      abel
    dsimp only [α, m'] at hcoeff ⊢
    rw [hcoeff]

/-- First-order expansion of the frozen-gradient AdamW trajectory with decoupled weight decay
(`sections/03_first_order.tex:18`, `appendix/A_proofs.tex:157`):
`\theta_K^{\mathrm{fg}}(w) = \theta_0 + \eta (C_1(w) - K \lambda \theta_0) + O(\eta^2)`. -/
theorem frozenFGStepWithDecay_expansion {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (s : ℕ) (β lam : ℝ) (m₀ θ₀ : Θ) (w : List Domain) :
    (fun η : ℝ =>
      frozenFGStepWithDecay P₀ g β lam s η w m₀ θ₀ -
        (θ₀ + η • (frozenPFirstCoeff P₀ g s β m₀ w - ((w.length : ℝ) * lam) • θ₀)))
      =O[𝓝 0] fun η : ℝ => η ^ 2 := by
  have hθ0 : (fun η : ℝ => θ₀ - (θ₀ + η • (0 : Θ))) =O[𝓝 0] fun η : ℝ => η ^ 2 :=
    (isBigO_zero (fun η : ℝ => η ^ 2) (𝓝 (0 : ℝ))).congr'
      (Eventually.of_forall fun _ => by simp) EventuallyEq.rfl
  have hasymp := frozenFGStepWithDecay_asymptotic_aux P₀ g θ₀ β lam w s m₀ 0 hθ0
  convert hasymp using 1
  ext η
  rw [frozenP_first_order_expansion, zero_add]

private lemma frozenPSecondUnrolledWithDecay_eq_coeff {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →ₗ[ℝ] Θ)
    (s : ℕ) (β lam : ℝ) (m₀ θ₀ : Θ) (w : List Domain) :
    frozenPSecondUnrolledWithDecay P₀ g H s β lam θ₀ w m₀ 0 0 =
      frozenPSecondCoeffWithDecay P₀ g H s β lam m₀ θ₀ w := by
  rw [frozenPSecondUnrolledWithDecay_eq_general]
  unfold frozenPSecondCoeffWithDecay frozenPSecondCoeff frozenPWeightDecayAddendum
  simp only [map_zero, smul_zero, zero_sub, zero_add]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_sub, map_sub, smul_sub, neg_sub, sub_eq_add_neg, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← smul_neg, ← map_neg, ← map_neg, neg_frozenPFirstCoeff_take]
  · rw [map_smul, map_smul, smul_smul]; congr 1; ring

private lemma frozenPLiveStepWithDecay_step_isBigO {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (P₀ : Θ →L[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →L[ℝ] Θ)
    (gLive : Domain → Θ → Θ) (θ₀ : Θ) {δR CR : ℝ} (hδR : 0 < δR) (hCR : 0 ≤ CR)
    (hTaylor : ∀ D h, ‖h‖ ≤ δR → ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ CR * ‖h‖ ^ 2)
    (D : Domain) (s : ℕ) (β lam : ℝ) (m_base dm dθ ddθ_res : Θ) {m θ_live θ_fg : ℝ → Θ}
    (hfg : (fun η : ℝ => θ_fg η - (θ₀ + η • dθ)) =O[𝓝 0] fun η : ℝ => η ^ 2)
    (hm : (fun η : ℝ => m η - (m_base + η • dm)) =O[𝓝 0] fun η : ℝ => η ^ 2)
    (hres : (fun η : ℝ => (θ_live η - θ_fg η) - (η ^ 2) • ddθ_res)
      =O[𝓝 0] fun η : ℝ => |η| ^ 3) :
    let α := 1 / (1 - β ^ (s + 1))
    let m_base' := β • m_base + (1 - β) • g D
    let dm' := β • dm + (1 - β) • H D dθ
    let dθ' := dθ - α • P₀ m_base' - lam • θ₀
    let ddθ_res' := ddθ_res - α • P₀ dm'
    (fun η : ℝ =>
      (θ_fg η - (η / (1 - β ^ (s + 1))) • P₀ m_base' - (η * lam) • θ_fg η) -
        (θ₀ + η • dθ')) =O[𝓝 0] (fun η : ℝ => η ^ 2) ∧
    (fun η : ℝ => (β • m η + (1 - β) • gLive D (θ_live η)) - (m_base' + η • dm'))
      =O[𝓝 0] (fun η : ℝ => η ^ 2) ∧
    (fun η : ℝ =>
      ((θ_live η - (η / (1 - β ^ (s + 1))) • P₀ (β • m η + (1 - β) • gLive D (θ_live η)) -
          (η * lam) • θ_live η) -
        (θ_fg η - (η / (1 - β ^ (s + 1))) • P₀ m_base' - (η * lam) • θ_fg η)) -
      (η ^ 2) • ddθ_res') =O[𝓝 0] (fun η : ℝ => |η| ^ 3) := by
  dsimp only
  set α := 1 / (1 - β ^ (s + 1))
  set m_base' := β • m_base + (1 - β) • g D
  set dm' := β • dm + (1 - β) • H D dθ
  have hfg' := frozenFGStepWithDecay_step_isBigO (P₀ : Θ →ₗ[ℝ] Θ) g θ₀ D s β lam m_base dθ hfg
  have hres_sq : (fun η : ℝ => θ_live η - θ_fg η) =O[𝓝 0] fun η : ℝ => η ^ 2 := by
    have hdd_O : (fun η : ℝ => (η ^ 2) • ddθ_res) =O[𝓝 0] fun η : ℝ => η ^ 2 := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖ddθ_res‖, Eventually.of_forall fun η => ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η), mul_comm]
    convert hdd_O.add (hres.trans isBigO_abs_cube_sq) using 1
    ext η; abel
  have hlive_sq : (fun η : ℝ => θ_live η - (θ₀ + η • dθ)) =O[𝓝 0] fun η : ℝ => η ^ 2 := by
    convert hfg.add hres_sq using 1
    ext η; abel
  have hm' := liveMomentum_step_isBigO g H gLive θ₀ hδR hCR hTaylor D β m_base dm dθ hm hlive_sq
  refine ⟨hfg', hm', ?_⟩
  have hη_Pm := isBigO_smul_cube α ((P₀.isBigO_comp _ (𝓝 0)).trans hm')
  have hη_dec := isBigO_smul_cube lam hres_sq
  convert (hres.sub hη_Pm).sub hη_dec using 1
  ext η
  have hP_eval : P₀ (β • m η + (1 - β) • gLive D (θ_live η)) - P₀ m_base' =
      η • P₀ dm' +
        P₀ ((β • m η + (1 - β) • gLive D (θ_live η)) - (m_base' + η • dm')) := by
    rw [← map_sub, ← map_smul, ← map_add]
    congr 1
    abel
  have hdiv : η / (1 - β ^ (s + 1)) = η * α := by dsimp [α]; ring
  have hsub_P : (η / (1 - β ^ (s + 1))) • P₀ (β • m η + (1 - β) • gLive D (θ_live η)) -
      (η / (1 - β ^ (s + 1))) • P₀ m_base' =
      (η ^ 2 * α) • P₀ dm' +
        (η * α) • P₀ ((β • m η + (1 - β) • gLive D (θ_live η)) - (m_base' + η • dm')) := by
    rw [hdiv, ← smul_sub, hP_eval, smul_add, smul_smul]
    have hsq : η * α * η = η ^ 2 * α := by ring
    rw [hsq]
  have hstep_sub :
      (θ_live η - (η / (1 - β ^ (s + 1))) • P₀ (β • m η + (1 - β) • gLive D (θ_live η)) -
          (η * lam) • θ_live η) -
        (θ_fg η - (η / (1 - β ^ (s + 1))) • P₀ m_base' - (η * lam) • θ_fg η) =
      (θ_live η - θ_fg η) -
        ((η / (1 - β ^ (s + 1))) • P₀ (β • m η + (1 - β) • gLive D (θ_live η)) -
          (η / (1 - β ^ (s + 1))) • P₀ m_base') -
        (η * lam) • (θ_live η - θ_fg η) := by
    rw [smul_sub]; abel
  rw [hstep_sub, hsub_P]
  simp only [smul_sub, smul_smul]
  dsimp only [m_base', dm']
  abel

private lemma frozenPLiveStepWithDecay_asymptotic_aux {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (P₀ : Θ →L[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →L[ℝ] Θ)
    (gLive : Domain → Θ → Θ) (θ₀ : Θ) {δR CR : ℝ} (hδR : 0 < δR) (hCR : 0 ≤ CR)
    (hTaylor : ∀ D h, ‖h‖ ≤ δR → ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ CR * ‖h‖ ^ 2)
    (β lam : ℝ) (w : List Domain) (s : ℕ) (m_base dm dθ ddθ_res : Θ)
    {m θ_live θ_fg : ℝ → Θ}
    (hfg : (fun η : ℝ => θ_fg η - (θ₀ + η • dθ)) =O[𝓝 0] fun η : ℝ => η ^ 2)
    (hm : (fun η : ℝ => m η - (m_base + η • dm)) =O[𝓝 0] fun η : ℝ => η ^ 2)
    (hres : (fun η : ℝ => (θ_live η - θ_fg η) - (η ^ 2) • ddθ_res)
      =O[𝓝 0] fun η : ℝ => |η| ^ 3) :
    (fun η : ℝ =>
      (frozenPLiveStepWithDecay (P₀ : Θ →ₗ[ℝ] Θ) gLive β lam s η w (m η) (θ_live η) -
        frozenFGStepWithDecay (P₀ : Θ →ₗ[ℝ] Θ) g β lam s η w m_base (θ_fg η)) -
      (η ^ 2) • (ddθ_res + frozenPSecondUnrolledWithDecay (P₀ : Θ →ₗ[ℝ] Θ) g
        (fun D => (H D : Θ →ₗ[ℝ] Θ)) s β lam θ₀ w m_base dm dθ))
      =O[𝓝 0] fun η : ℝ => |η| ^ 3 := by
  induction w generalizing s m_base dm dθ ddθ_res m θ_live θ_fg with
  | nil =>
    convert hres using 1
    ext η
    simp [frozenPSecondUnrolledWithDecay]
  | cons D w ih =>
    rcases frozenPLiveStepWithDecay_step_isBigO P₀ g H gLive θ₀ hδR hCR hTaylor D s β lam
        m_base dm dθ ddθ_res hfg hm hres with ⟨hfg', hm', hres'⟩
    let α := 1 / (1 - β ^ (s + 1))
    let m_base' := β • m_base + (1 - β) • g D
    let dm' := β • dm + (1 - β) • H D dθ
    let dθ' := dθ - α • P₀ m_base' - lam • θ₀
    have hrec := ih (s + 1) m_base' dm' dθ' (ddθ_res - α • P₀ dm') hfg' hm' hres'
    convert hrec using 1
    ext η
    simp only [frozenPLiveStepWithDecay_cons, frozenFGStepWithDecay_cons,
      frozenPSecondUnrolledWithDecay, ContinuousLinearMap.coe_coe]
    have hsec_eq : ddθ_res - α • P₀ dm' +
        frozenPSecondUnrolledWithDecay (↑P₀) g (fun D => ↑(H D)) (s + 1) β lam θ₀ w
          m_base' dm' dθ' =
      ddθ_res + ((-α) • P₀ dm' +
        frozenPSecondUnrolledWithDecay (↑P₀) g (fun D => ↑(H D)) (s + 1) β lam θ₀ w
          m_base' dm' dθ') := by
      rw [sub_eq_add_neg, add_assoc, neg_smul]
    dsimp only [α, m_base', dm', dθ'] at hsec_eq ⊢
    rw [hsec_eq]

/-- **Second-order residual expansion with decoupled weight decay**
(`appendix/A_proofs.tex:157`): subtracting the frozen-gradient decay replay from the live
frozen-preconditioner AdamW trajectory isolates the curvature transport residual
`\theta_K^{\mathrm{live}}(w) - \theta_K^{\mathrm{fg}}(w) =`
`\eta^2 (C_2(w) + C_2^{\mathrm{wd}}(w)) + O(|\eta|^3)`. -/
theorem frozenPLiveStepWithDecay_residual_expansion
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P₀ : Θ →L[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →L[ℝ] Θ) (gLive : Domain → Θ → Θ)
    (θ₀ m₀ : Θ) {δR CR : ℝ} (hδR : 0 < δR) (hCR : 0 ≤ CR)
    (hTaylor : ∀ D h, ‖h‖ ≤ δR → ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ CR * ‖h‖ ^ 2)
    (s : ℕ) (β lam : ℝ) (w : List Domain) :
    (fun η : ℝ =>
      (frozenPLiveStepWithDecay (P₀ : Θ →ₗ[ℝ] Θ) gLive β lam s η w m₀ θ₀ -
        frozenFGStepWithDecay (P₀ : Θ →ₗ[ℝ] Θ) g β lam s η w m₀ θ₀) -
      (η ^ 2) • frozenPSecondCoeffWithDecay (P₀ : Θ →ₗ[ℝ] Θ) g
        (fun D => (H D : Θ →ₗ[ℝ] Θ)) s β lam m₀ θ₀ w)
      =O[𝓝 0] fun η : ℝ => |η| ^ 3 := by
  have hfg0 : (fun η : ℝ => θ₀ - (θ₀ + η • (0 : Θ))) =O[𝓝 0] fun η : ℝ => η ^ 2 :=
    (isBigO_zero (fun η : ℝ => η ^ 2) (𝓝 (0 : ℝ))).congr'
      (Eventually.of_forall fun _ => by simp) EventuallyEq.rfl
  have hm0 : (fun η : ℝ => m₀ - (m₀ + η • (0 : Θ))) =O[𝓝 0] fun η : ℝ => η ^ 2 :=
    (isBigO_zero (fun η : ℝ => η ^ 2) (𝓝 (0 : ℝ))).congr'
      (Eventually.of_forall fun _ => by simp) EventuallyEq.rfl
  have hres0 : (fun η : ℝ => (θ₀ - θ₀) - (η ^ 2) • (0 : Θ)) =O[𝓝 0] fun η : ℝ => |η| ^ 3 :=
    (isBigO_zero (fun η : ℝ => |η| ^ 3) (𝓝 (0 : ℝ))).congr'
      (Eventually.of_forall fun _ => by simp) EventuallyEq.rfl
  have hasymp := frozenPLiveStepWithDecay_asymptotic_aux P₀ g H gLive θ₀ hδR hCR hTaylor
    β lam w s m₀ 0 0 0 hfg0 hm0 hres0
  convert hasymp using 1
  ext η
  rw [frozenPSecondUnrolledWithDecay_eq_coeff, zero_add]

end SecondOrderTransport

section BalancedEdgeDecomp

variable {Domain : Type*} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- Curvature contraction `M_{D, q} = \langle g_E, P_0 H_D P_0 g_q \rangle`
(`eq:edge-decomp-main`, `appendix/A_proofs.tex:168`). -/
noncomputable def curvatureContraction (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ)
    (H : Domain → Θ →ₗ[ℝ] Θ) (gE : Θ) (D q : Domain) : ℝ :=
  @inner ℝ Θ _ gE (P₀ (H D (P₀ (g q))))

/-- Warmed-momentum curvature contraction `M_{D, 0} = \langle g_E, P_0 H_D P_0 m_0 \rangle`
(`eq:edge-decomp-main`, `appendix/A_proofs.tex:168`). -/
noncomputable def warmCurvatureContraction (P₀ : Θ →ₗ[ℝ] Θ)
    (H : Domain → Θ →ₗ[ℝ] Θ) (m₀ gE : Θ) (D : Domain) : ℝ :=
  @inner ℝ Θ _ gE (P₀ (H D (P₀ m₀)))

/-- First-block self-interaction weight `C_{ff}` (`appendix/A_proofs.tex:178`). -/
noncomputable def secondOrderCff (s : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  ∑ t ∈ Finset.range h,
    adamWKernel s β t (2 * h) * ∑ r ∈ Finset.range t, adamWKernel s β r t

/-- Second-block self-interaction weight `C_{ss}` (`appendix/A_proofs.tex:179`). -/
noncomputable def secondOrderCss (s : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico h (2 * h),
    adamWKernel s β t (2 * h) * ∑ r ∈ Finset.Ico h t, adamWKernel s β r t

/-- Cross-block interaction weight `C_{\times}` (`appendix/A_proofs.tex:180`). -/
noncomputable def secondOrderCcross (s : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico h (2 * h),
    adamWKernel s β t (2 * h) * ∑ r ∈ Finset.range h, adamWKernel s β r t

/-- First-block warmed-momentum weight `C_{m,f}` (`appendix/A_proofs.tex:181`). -/
noncomputable def secondOrderCmf (s : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  ∑ t ∈ Finset.range h, adamWKernel s β t (2 * h) * adamWWarmCoeff s β t

/-- Second-block warmed-momentum weight `C_{m,s}` (`appendix/A_proofs.tex:183`). -/
noncomputable def secondOrderCms (s : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico h (2 * h), adamWKernel s β t (2 * h) * adamWWarmCoeff s β t

/-- Conservative self-curvature contrast weight `a_K = C_{ff} - C_{ss}` (`eq:edge-decomp-main`). -/
noncomputable def secondOrderSelfCoeff (s : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  secondOrderCff s β h - secondOrderCss s β h

/-- Curl-carrying cross-block weight `b_K = C_{\times}` (`eq:edge-decomp-main`). -/
noncomputable def secondOrderCrossCoeff (s : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  secondOrderCcross s β h

/-- Conservative warmed-momentum contrast weight `c_K = C_{m,f} - C_{m,s}`
(`eq:edge-decomp-main`). -/
noncomputable def secondOrderWarmCoeff (s : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  secondOrderCmf s β h - secondOrderCms s β h

/-- Positivity of `b_K = C_{\times}` for `0 < \beta < 1` and `h \ge 1`. -/
theorem secondOrderCrossCoeff_pos {s h : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hh : 1 ≤ h) :
    0 < secondOrderCrossCoeff s β h := by
  unfold secondOrderCrossCoeff secondOrderCcross
  refine Finset.sum_pos' (fun t ht => ?_) ⟨h, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
  · have ht1 : h ≤ t := (Finset.mem_Ico.mp ht).1
    have ht2 : t < 2 * h := (Finset.mem_Ico.mp ht).2
    refine mul_nonneg (adamWKernel_pos hβ0 hβ1 ht2).le ?_
    exact Finset.sum_nonneg fun r hr =>
      (adamWKernel_pos hβ0 hβ1 (lt_of_lt_of_le (Finset.mem_range.mp hr) ht1)).le
  · refine mul_pos (adamWKernel_pos hβ0 hβ1 (by omega)) ?_
    exact Finset.sum_pos (fun r hr => adamWKernel_pos hβ0 hβ1 (Finset.mem_range.mp hr))
      ⟨0, Finset.mem_range.mpr (by omega)⟩

private lemma getD_blockWord {i j : Domain} {h t : ℕ} (ht : t < 2 * h) :
    (List.replicate h i ++ List.replicate h j).getD t i =
      if t < h then i else j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some]
  split_ifs with hlt
  · have hltL : t < (List.replicate h i).length := by simpa using hlt
    rw [List.getElem_append_left hltL, List.getElem_replicate]
  · have hgeL : (List.replicate h i).length ≤ t := by simpa using hlt
    rw [List.getElem_append_right hgeL, List.getElem_replicate]

private lemma frozenPSecondCoeff_range_sum (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ)
    (H : Domain → Θ →ₗ[ℝ] Θ) (s : ℕ) (β : ℝ) (m₀ : Θ) (d0 : Domain) (w : List Domain) :
    frozenPSecondCoeff P₀ g H s β m₀ w =
      ∑ t ∈ Finset.range w.length,
        (adamWKernel s β t w.length) •
          P₀ (H (w.getD t d0)
            ((adamWWarmCoeff s β t) • (P₀ m₀) +
              ∑ r ∈ Finset.range t, (adamWKernel s β r t) •
                P₀ (g (w.getD r d0)))) := by
  unfold frozenPSecondCoeff
  rw [← Fin.sum_univ_eq_sum_range (fun t =>
    (adamWKernel s β t w.length) •
      P₀ (H (w.getD t d0)
        ((adamWWarmCoeff s β t) • (P₀ m₀) +
          ∑ r ∈ Finset.range t, (adamWKernel s β r t) •
            P₀ (g (w.getD r d0)))))]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hwt : w.getD t.1 d0 = w[t] := by simp [List.getD_eq_getElem?_getD]
  rw [hwt]
  congr 3
  have hinner : ∑ r : Fin t.1, (adamWKernel s β r.1 t.1) • P₀ (g (w.take t.1)[r]) =
      ∑ r ∈ Finset.range t.1, (adamWKernel s β r t.1) • P₀ (g (w.getD r d0)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r =>
      (adamWKernel s β r t.1) • P₀ (g (w.getD r d0)))]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hwr : w.getD r.1 d0 = (w.take t.1)[r] := by
      have hlt : r.1 < w.length := Nat.lt_trans r.2 t.2
      simp [List.getD_eq_getElem?_getD, hlt]
    rw [hwr]
  exact congrArg (fun x => (adamWWarmCoeff s β t.1) • P₀ m₀ + x) hinner

/-- Block evaluation of `Y^{(1)}(i^h j^h) = \langle g_E, C_2(i^h j^h) \rangle`
(`appendix/A_proofs.tex:187`). -/
theorem secondOrder_block_eval (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →ₗ[ℝ] Θ)
    (s : ℕ) (β : ℝ) (m₀ gE : Θ) (i j : Domain) (h : ℕ) :
    @inner ℝ Θ _ gE
      (frozenPSecondCoeff P₀ g H s β m₀ (List.replicate h i ++ List.replicate h j)) =
      secondOrderCff s β h * curvatureContraction P₀ g H gE i i +
        secondOrderCcross s β h * curvatureContraction P₀ g H gE j i +
        secondOrderCss s β h * curvatureContraction P₀ g H gE j j +
        secondOrderCmf s β h * warmCurvatureContraction P₀ H m₀ gE i +
        secondOrderCms s β h * warmCurvatureContraction P₀ H m₀ gE j := by
  let w := List.replicate h i ++ List.replicate h j
  have hlen : w.length = 2 * h := by simp [w]; omega
  rw [frozenPSecondCoeff_range_sum P₀ g H s β m₀ i w, inner_sum, hlen]
  have hrange : ∀ t ∈ Finset.range (2 * h),
      @inner ℝ Θ _ gE
        ((adamWKernel s β t (2 * h)) •
          P₀ (H (w.getD t i)
            ((adamWWarmCoeff s β t) • (P₀ m₀) +
              ∑ r ∈ Finset.range t, (adamWKernel s β r t) • P₀ (g (w.getD r i))))) =
      adamWKernel s β t (2 * h) *
        (adamWWarmCoeff s β t *
            warmCurvatureContraction P₀ H m₀ gE (if t < h then i else j) +
          ∑ r ∈ Finset.range t, adamWKernel s β r t *
            curvatureContraction P₀ g H gE (if t < h then i else j) (if r < h then i else j)) := by
    intro t ht
    have ht' : t < 2 * h := Finset.mem_range.mp ht
    rw [inner_smul_right, map_add, map_add, map_smul, map_smul, inner_add_right,
      inner_smul_right, map_sum, map_sum, inner_sum, getD_blockWord ht']
    congr 2
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r < 2 * h := Nat.lt_trans (Finset.mem_range.mp hr) ht'
    rw [map_smul, map_smul, inner_smul_right, getD_blockWord hr']
    rfl
  rw [Finset.sum_congr rfl hrange]
  have hsplit : Finset.range (2 * h) = Finset.range h ∪ Finset.Ico h (2 * h) := by
    ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range h) (Finset.Ico h (2 * h)) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hfirst : ∑ t ∈ Finset.range h,
      adamWKernel s β t (2 * h) *
        (adamWWarmCoeff s β t *
            warmCurvatureContraction P₀ H m₀ gE (if t < h then i else j) +
          ∑ r ∈ Finset.range t, adamWKernel s β r t *
            curvatureContraction P₀ g H gE (if t < h then i else j) (if r < h then i else j)) =
      secondOrderCmf s β h * warmCurvatureContraction P₀ H m₀ gE i +
        secondOrderCff s β h * curvatureContraction P₀ g H gE i i := by
    unfold secondOrderCmf secondOrderCff
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hth : t < h := Finset.mem_range.mp ht
    simp only [hth, ↓reduceIte]
    have hinner : ∑ r ∈ Finset.range t, adamWKernel s β r t *
          curvatureContraction P₀ g H gE i (if r < h then i else j) =
        (∑ r ∈ Finset.range t, adamWKernel s β r t) * curvatureContraction P₀ g H gE i i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrh : r < h := Nat.lt_trans (Finset.mem_range.mp hr) hth
      simp only [hrh, ↓reduceIte]
    rw [hinner]; ring
  have hsecond : ∑ t ∈ Finset.Ico h (2 * h),
      adamWKernel s β t (2 * h) *
        (adamWWarmCoeff s β t *
            warmCurvatureContraction P₀ H m₀ gE (if t < h then i else j) +
          ∑ r ∈ Finset.range t, adamWKernel s β r t *
            curvatureContraction P₀ g H gE (if t < h then i else j) (if r < h then i else j)) =
      secondOrderCms s β h * warmCurvatureContraction P₀ H m₀ gE j +
        secondOrderCcross s β h * curvatureContraction P₀ g H gE j i +
        secondOrderCss s β h * curvatureContraction P₀ g H gE j j := by
    unfold secondOrderCms secondOrderCcross secondOrderCss
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases Finset.mem_Ico.mp ht with ⟨ht1, _⟩
    have hnot : ¬ t < h := Nat.not_lt.mpr ht1
    simp only [hnot, ↓reduceIte]
    have hrsplit : Finset.range t = Finset.range h ∪ Finset.Ico h t := by
      ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hrdisj : Disjoint (Finset.range h) (Finset.Ico h t) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
    have hinner : ∑ r ∈ Finset.range t, adamWKernel s β r t *
          curvatureContraction P₀ g H gE j (if r < h then i else j) =
        (∑ r ∈ Finset.range h, adamWKernel s β r t) * curvatureContraction P₀ g H gE j i +
          (∑ r ∈ Finset.Ico h t, adamWKernel s β r t) * curvatureContraction P₀ g H gE j j := by
      rw [hrsplit, Finset.sum_union hrdisj, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hrh : r < h := Finset.mem_range.mp hr
        simp only [hrh, ↓reduceIte]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hrnot : ¬ r < h := Nat.not_lt.mpr (Finset.mem_Ico.mp hr).1
        simp only [hrnot, ↓reduceIte]
    rw [hinner]; ring
  rw [hfirst, hsecond]
  ring

/-- **Balanced second-order edge decomposition** (`eq:edge-decomp-main`,
`appendix/A_proofs.tex:192-195`):
`e^{(2)}_{ij} = a_K (M_{i,i} - M_{j,j}) + b_K (M_{j,i} - M_{i,j}) + c_K (M_{i,0} - M_{j,0})`. -/
theorem secondOrder_balanced_edge_decomp (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ)
    (H : Domain → Θ →ₗ[ℝ] Θ) (s : ℕ) (β : ℝ) (m₀ gE : Θ) (i j : Domain) (h : ℕ) :
    @inner ℝ Θ _ gE
      (frozenPSecondCoeff P₀ g H s β m₀ (List.replicate h i ++ List.replicate h j) -
       frozenPSecondCoeff P₀ g H s β m₀ (List.replicate h j ++ List.replicate h i)) =
      secondOrderSelfCoeff s β h *
          (curvatureContraction P₀ g H gE i i - curvatureContraction P₀ g H gE j j) +
        secondOrderCrossCoeff s β h *
          (curvatureContraction P₀ g H gE j i - curvatureContraction P₀ g H gE i j) +
        secondOrderWarmCoeff s β h *
          (warmCurvatureContraction P₀ H m₀ gE i - warmCurvatureContraction P₀ H m₀ gE j) := by
  rw [inner_sub_right, secondOrder_block_eval, secondOrder_block_eval]
  unfold secondOrderSelfCoeff secondOrderCrossCoeff secondOrderWarmCoeff
  ring

/-- Conservative scalar potential form of the decoupled weight-decay prefix addendum on balanced
blocks (`appendix/A_proofs.tex:157`): its `i^h j^h` versus `j^h i^h` contrast equals
`\psi_{\mathrm{wd}}(i) - \psi_{\mathrm{wd}}(j)` with
`\psi_{\mathrm{wd}}(D) = \lambda d_K \langle g_E, P_0 H_D \theta_0 \rangle`. -/
theorem secondOrderWeightDecay_balanced_potential (P₀ : Θ →ₗ[ℝ] Θ) (H : Domain → Θ →ₗ[ℝ] Θ)
    (s : ℕ) (β lam : ℝ) (θ₀ gE : Θ) (i j : Domain) (h : ℕ) :
    let dK := (∑ t ∈ Finset.range h, (t : ℝ) * adamWKernel s β t (2 * h)) -
      (∑ t ∈ Finset.Ico h (2 * h), (t : ℝ) * adamWKernel s β t (2 * h))
    @inner ℝ Θ _ gE
      (frozenPWeightDecayAddendum P₀ H s β lam θ₀ (List.replicate h i ++ List.replicate h j) -
       frozenPWeightDecayAddendum P₀ H s β lam θ₀ (List.replicate h j ++ List.replicate h i)) =
      (lam * dK * @inner ℝ Θ _ gE (P₀ (H i θ₀))) -
        (lam * dK * @inner ℝ Θ _ gE (P₀ (H j θ₀))) := by
  dsimp only
  let eval : Domain → Domain → ℝ := fun u v =>
    @inner ℝ Θ _ gE
      (frozenPWeightDecayAddendum P₀ H s β lam θ₀ (List.replicate h u ++ List.replicate h v))
  have heval : ∀ u v : Domain, eval u v =
      lam * (∑ t ∈ Finset.range h, (t : ℝ) * adamWKernel s β t (2 * h)) *
          @inner ℝ Θ _ gE (P₀ (H u θ₀)) +
        lam * (∑ t ∈ Finset.Ico h (2 * h), (t : ℝ) * adamWKernel s β t (2 * h)) *
          @inner ℝ Θ _ gE (P₀ (H v θ₀)) := by
    intro u v
    dsimp [eval]
    unfold frozenPWeightDecayAddendum
    let w := List.replicate h u ++ List.replicate h v
    have hlen : w.length = 2 * h := by simp [w]; omega
    have hrange_eq : ∑ t : Fin w.length,
        (lam * (t.1 : ℝ) * adamWKernel s β t.1 w.length) • P₀ (H w[t] θ₀) =
      ∑ t ∈ Finset.range (2 * h),
        (lam * (t : ℝ) * adamWKernel s β t (2 * h)) • P₀ (H (w.getD t u) θ₀) := by
      rw [← hlen, ← Fin.sum_univ_eq_sum_range (fun t =>
        (lam * (t : ℝ) * adamWKernel s β t w.length) • P₀ (H (w.getD t u) θ₀))]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hget : w.getD t.1 u = w[t] := by simp [List.getD_eq_getElem?_getD]
      rw [hget]
    rw [hrange_eq, inner_sum]
    have hterm : ∀ t ∈ Finset.range (2 * h),
        @inner ℝ Θ _ gE
          ((lam * (t : ℝ) * adamWKernel s β t (2 * h)) • P₀ (H (w.getD t u) θ₀)) =
        lam * (t : ℝ) * adamWKernel s β t (2 * h) *
          @inner ℝ Θ _ gE (P₀ (H (if t < h then u else v) θ₀)) := by
      intro t ht
      rw [inner_smul_right, getD_blockWord (Finset.mem_range.mp ht)]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : Finset.range (2 * h) = Finset.range h ∪ Finset.Ico h (2 * h) := by
      ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range h) (Finset.Ico h (2 * h)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hth : t < h := Finset.mem_range.mp ht
      simp only [hth, ↓reduceIte]; ring
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htnot : ¬ t < h := Nat.not_lt.mpr (Finset.mem_Ico.mp ht).1
      simp only [htnot, ↓reduceIte]; ring
  rw [inner_sub_right]
  change eval i j - eval j i = _
  rw [heval i j, heval j i]
  ring

end BalancedEdgeDecomp

section DiagnosticsAndCurl

/-- Trust-region ratio `\rho = |\Delta^{(1)} / \tau_{\mathrm{Adam}}|` (`eq:rho`,
`sections/04_second_order.tex:24`). Guarded against `\tau_{\mathrm{Adam}} \approx 0` by
Algorithm 1 (`classifyDiagnosticRegime`). -/
noncomputable def trustRegionRatio (Δ1 τAdam : ℝ) : ℝ :=
  |Δ1 / τAdam|

theorem trustRegionRatio_nonneg (Δ1 τAdam : ℝ) : 0 ≤ trustRegionRatio Δ1 τAdam :=
  abs_nonneg _

theorem trustRegionRatio_lt_one_iff {Δ1 τAdam : ℝ} (hτ : τAdam ≠ 0) :
    trustRegionRatio Δ1 τAdam < 1 ↔ |Δ1| < |τAdam| := by
  unfold trustRegionRatio
  rw [abs_div, div_lt_one (abs_pos.mpr hτ)]

/-- Conservativity gap
`\chi = |\tau_{\mathrm{Adam}} - \tau_P| / (|\tau_{\mathrm{Adam}}| + \epsilon)`
(`eq:chi`, `sections/04_second_order.tex:50`). -/
noncomputable def conservativityGap (τAdam τP ε : ℝ) : ℝ :=
  |τAdam - τP| / (|τAdam| + ε)

theorem conservativityGap_nonneg {τAdam τP ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ conservativityGap τAdam τP ε :=
  div_nonneg (abs_nonneg _) (by positivity)

theorem conservativityGap_zero_of_eq (τ ε : ℝ) :
    conservativityGap τ τ ε = 0 := by
  simp [conservativityGap]

/-- Edge-level curl radius `\rho_{\mathrm{curl}}(i, j) = |B_{ij}| / (|\Pi_{ij}| + \epsilon)`
(`eq:rhocurl`, `sections/04_second_order.tex:42`). -/
noncomputable def curlRadius (B PiVal ε : ℝ) : ℝ :=
  |B| / (|PiVal| + ε)

theorem curlRadius_nonneg {B PiVal ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ curlRadius B PiVal ε :=
  div_nonneg (abs_nonneg _) (by positivity)

theorem curlRadius_lt_one_iff {B PiVal ε : ℝ} (hden : 0 < |PiVal| + ε) :
    curlRadius B PiVal ε < 1 ↔ |B| < |PiVal| + ε := by
  unfold curlRadius
  rw [div_lt_one hden]

/-- Discrete directed triangle curl `e(i, j) + e(j, k) + e(k, i)` around a domain triple
(`sections/04_second_order.tex:29`, `appendix/A_proofs.tex:196-200`). -/
def triangleCurl {Domain : Type*} (e : Domain → Domain → ℝ) (i j k : Domain) : ℝ :=
  e i j + e j k + e k i

/-- Any conservative scalar potential difference `\pi(u) - \pi(v)` has zero triangle curl. -/
theorem triangleCurl_potential_eq_zero {Domain : Type*} (π : Domain → ℝ) (i j k : Domain) :
    triangleCurl (fun u v => π u - π v) i j k = 0 := by
  unfold triangleCurl
  ring

/-- Triangle curl telescoping (`appendix/A_proofs.tex:196-200`): subtracting a conservative
scalar potential difference leaves only the curl of the non-conservative remainder `B`. -/
theorem triangleCurl_decomp_eq {Domain : Type*} (e B : Domain → Domain → ℝ) (π : Domain → ℝ)
    (hdecomp : ∀ u v, e u v = (π u - π v) + B u v) (i j k : Domain) :
    triangleCurl e i j k = triangleCurl B i j k := by
  unfold triangleCurl
  rw [hdecomp i j, hdecomp j k, hdecomp k i]
  ring

/-- Projected bracket reduction for `P_0 = \mathrm{id}` (`eq:curl-main`,
`appendix/A_proofs.tex:200`): `M_{j,i} - M_{i,j} = \langle g_E, H_j g_i - H_i g_j \rangle`. -/
theorem curl_bracket_id {Domain Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    (g : Domain → Θ) (H : Domain → Θ →ₗ[ℝ] Θ) (gE : Θ) (i j : Domain) :
    curvatureContraction LinearMap.id g H gE j i -
      curvatureContraction LinearMap.id g H gE i j =
      @inner ℝ Θ _ gE (H j (g i) - H i (g j)) := by
  unfold curvatureContraction
  simp [inner_sub_right]

/-- Projected bracket reduction for self-adjoint `P_0` (`eq:curl-main`):
`M_{j,i} - M_{i,j} = \langle P_0 g_E, H_j P_0 g_i - H_i P_0 g_j \rangle`. -/
theorem curl_bracket_selfAdjoint {Domain Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (hP₀ : ∀ x y : Θ, @inner ℝ Θ _ (P₀ x) y = @inner ℝ Θ _ x (P₀ y))
    (g : Domain → Θ) (H : Domain → Θ →ₗ[ℝ] Θ) (gE : Θ) (i j : Domain) :
    curvatureContraction P₀ g H gE j i - curvatureContraction P₀ g H gE i j =
      @inner ℝ Θ _ (P₀ gE) (H j (P₀ (g i)) - H i (P₀ (g j))) := by
  unfold curvatureContraction
  rw [← hP₀ gE, ← hP₀ gE, ← inner_sub_right]

/-- Full triangle curl of the balanced-block second-order edge contrast (`eq:curl-main`):
both self-curvature and warmed-momentum terms telescope to zero, leaving
`b_K \, \mathrm{curl}(M_{\cdot,\cdot} - M_{\cdot,\cdot}^T)(i, j, k)`. -/
theorem secondOrder_triangleCurl_eq {Domain Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →ₗ[ℝ] Θ)
    (s : ℕ) (β : ℝ) (m₀ gE : Θ) (h : ℕ) (i j k : Domain) :
    triangleCurl
      (fun u v => @inner ℝ Θ _ gE
        (frozenPSecondCoeff P₀ g H s β m₀ (List.replicate h u ++ List.replicate h v) -
         frozenPSecondCoeff P₀ g H s β m₀ (List.replicate h v ++ List.replicate h u))) i j k =
      secondOrderCrossCoeff s β h *
        triangleCurl
          (fun u v => curvatureContraction P₀ g H gE v u - curvatureContraction P₀ g H gE u v)
          i j k := by
  let π : Domain → ℝ := fun u =>
    secondOrderSelfCoeff s β h * curvatureContraction P₀ g H gE u u +
      secondOrderWarmCoeff s β h * warmCurvatureContraction P₀ H m₀ gE u
  let B : Domain → Domain → ℝ := fun u v =>
    secondOrderCrossCoeff s β h *
      (curvatureContraction P₀ g H gE v u - curvatureContraction P₀ g H gE u v)
  rw [triangleCurl_decomp_eq _ B π]
  · unfold triangleCurl B
    ring
  · intro u v
    rw [secondOrder_balanced_edge_decomp]
    dsimp [π, B]
    ring

/-- **Local scalar sortability (sign equivalence)** (`sections/04_second_order.tex:52`):
whenever an edge score decomposes as `e(u, v) = (\pi(u) - \pi(v)) + B(u, v)` and satisfies the
unstabilized sortability bound `|B(u, v)| < |\pi(u) - \pi(v)|`, its strict sign agrees with the
scalar potential difference `\pi(u) - \pi(v)`. -/
theorem scalar_sortable_sign_iff {Domain : Type*} (e B : Domain → Domain → ℝ) (π : Domain → ℝ)
    (u v : Domain) (hdecomp : e u v = (π u - π v) + B u v)
    (hdom : |B u v| < |π u - π v|) :
    (0 < e u v ↔ π v < π u) ∧ (e u v < 0 ↔ π u < π v) := by
  have hB := abs_lt.mp hdom
  rcases lt_trichotomy (π u) (π v) with hlt | heq | hgt
  · have habs : |π u - π v| = π v - π u := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    rw [habs] at hB
    have he : e u v < 0 := by linarith
    refine ⟨?_, ?_⟩
    · constructor
      · intro h; linarith
      · intro h; linarith
    · exact ⟨fun _ => hlt, fun _ => he⟩
  · rw [heq, sub_self, abs_zero] at hdom
    linarith [abs_nonneg (B u v)]
  · have habs : |π u - π v| = π u - π v := abs_of_pos (sub_pos.mpr hgt)
    rw [habs] at hB
    have he : 0 < e u v := by linarith
    refine ⟨?_, ?_⟩
    · exact ⟨fun _ => hgt, fun _ => he⟩
    · constructor
      · intro h; linarith
      · intro h; linarith

/-- **Local scalar sortability (acyclicity)** (`sections/04_second_order.tex:52`):
if `e(u, v) = (\pi(u) - \pi(v)) + B(u, v)` and `|B(u, v)| < |\pi(u) - \pi(v)|` on every edge of
a triple `(i, j, k)`, no directed 3-cycle `e(i, j) > 0, e(j, k) > 0, e(k, i) > 0` can exist. -/
theorem scalar_sortable_no_directed_3cycle {Domain : Type*} (e B : Domain → Domain → ℝ)
    (π : Domain → ℝ) (i j k : Domain)
    (hdecomp : ∀ u v, e u v = (π u - π v) + B u v)
    (hdom_ij : |B i j| < |π i - π j|)
    (hdom_jk : |B j k| < |π j - π k|)
    (hdom_ki : |B k i| < |π k - π i|) :
    ¬ (0 < e i j ∧ 0 < e j k ∧ 0 < e k i) := by
  rintro ⟨hij, hjk, hki⟩
  have h1 := ((scalar_sortable_sign_iff e B π i j (hdecomp i j) hdom_ij).1).mp hij
  have h2 := ((scalar_sortable_sign_iff e B π j k (hdecomp j k) hdom_jk).1).mp hjk
  have h3 := ((scalar_sortable_sign_iff e B π k i (hdecomp k i) hdom_ki).1).mp hki
  linarith

/-- Unstabilized stabilized-radius link (`sections/04_second_order.tex:52`): when `\epsilon = 0`
and `\Pi \ne 0`, `\rho_{\mathrm{curl}}(B, \Pi, 0) < 1` is equivalent to `|B| < |\Pi|`. -/
theorem curlRadius_zero_lt_one_iff {B PiVal : ℝ} (hPi : PiVal ≠ 0) :
    curlRadius B PiVal 0 < 1 ↔ |B| < |PiVal| := by
  rw [curlRadius_lt_one_iff (by positivity), add_zero]

/-- Concrete three-domain gradient family on `EuclideanSpace ℝ (Fin 2)` exhibiting a directed
3-cycle in second-order curvature transport (`sections/04_second_order.tex:52`). -/
noncomputable def cyclicWitnessGrad : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[0, 1]
  | 2 => !₂[-1, -1]

/-- Concrete three-domain symmetric Hessian family on `EuclideanSpace ℝ (Fin 2)` paired with
`cyclicWitnessGrad` (`sections/04_second_order.tex:52`). -/
noncomputable def cyclicWitnessHess :
    Fin 3 → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 =>
    { toFun := fun x => !₂[-x 1, -x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  | 1 =>
    { toFun := fun x => !₂[x 0, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  | 2 =>
    { toFun := fun x => !₂[x 1, x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

/-- **Sharpness / non-vacuity cyclic witness** (`sections/04_second_order.tex:52`):
on `EuclideanSpace ℝ (Fin 2)` with `P_0 = \mathrm{id}`, `m_0 = 0`, `s = 0`, `\beta = 1/2`, and
`h = 1`, there exist three domains whose conservative potential differences vanish while the
curl-carrying bracket term produces a strict directed 3-cycle
`e^{(2)}_{01} > 0, e^{(2)}_{12} > 0, e^{(2)}_{20} > 0` and positive triangle curl. -/
theorem directed_3cycle_witness :
    let e : Fin 3 → Fin 3 → ℝ := fun u v =>
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ !₂[1, 0]
        (frozenPSecondCoeff LinearMap.id cyclicWitnessGrad cyclicWitnessHess 0 (1 / 2) 0
          (List.replicate 1 u ++ List.replicate 1 v) -
         frozenPSecondCoeff LinearMap.id cyclicWitnessGrad cyclicWitnessHess 0 (1 / 2) 0
          (List.replicate 1 v ++ List.replicate 1 u))
    0 < e 0 1 ∧ 0 < e 1 2 ∧ 0 < e 2 0 ∧ 0 < triangleCurl e 0 1 2 := by
  dsimp only
  have hb : 0 < secondOrderCrossCoeff 0 (1 / 2) 1 :=
    secondOrderCrossCoeff_pos (by norm_num) (by norm_num) le_rfl
  have hM : ∀ u v : Fin 3,
      curvatureContraction LinearMap.id cyclicWitnessGrad cyclicWitnessHess !₂[1, 0] v u -
        curvatureContraction LinearMap.id cyclicWitnessGrad cyclicWitnessHess !₂[1, 0] u v =
      (cyclicWitnessHess v (cyclicWitnessGrad u)) 0 -
        (cyclicWitnessHess u (cyclicWitnessGrad v)) 0 := by
    intro u v
    rw [curl_bracket_id]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead]
  have he : ∀ u v : Fin 3,
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ !₂[1, 0]
        (frozenPSecondCoeff LinearMap.id cyclicWitnessGrad cyclicWitnessHess 0 (1 / 2) 0
          (List.replicate 1 u ++ List.replicate 1 v) -
         frozenPSecondCoeff LinearMap.id cyclicWitnessGrad cyclicWitnessHess 0 (1 / 2) 0
          (List.replicate 1 v ++ List.replicate 1 u)) =
      secondOrderCrossCoeff 0 (1 / 2) 1 *
        ((cyclicWitnessHess v (cyclicWitnessGrad u)) 0 -
          (cyclicWitnessHess u (cyclicWitnessGrad v)) 0) := by
    intro u v
    rw [secondOrder_balanced_edge_decomp, hM]
    have ha : secondOrderSelfCoeff 0 (1 / 2) 1 = 0 := by
      simp [secondOrderSelfCoeff, secondOrderCff, secondOrderCss]
    have hw : ∀ d : Fin 3,
        warmCurvatureContraction LinearMap.id cyclicWitnessHess 0 !₂[1, 0] d = 0 := by
      intro d; simp [warmCurvatureContraction]
    rw [ha, hw u, hw v]
    ring
  have h01 : (cyclicWitnessHess 1 (cyclicWitnessGrad 0)) 0 -
      (cyclicWitnessHess 0 (cyclicWitnessGrad 1)) 0 = 2 := by
    simp [cyclicWitnessHess, cyclicWitnessGrad]; norm_num
  have h12 : (cyclicWitnessHess 2 (cyclicWitnessGrad 1)) 0 -
      (cyclicWitnessHess 1 (cyclicWitnessGrad 2)) 0 = 2 := by
    simp [cyclicWitnessHess, cyclicWitnessGrad]; norm_num
  have h20 : (cyclicWitnessHess 0 (cyclicWitnessGrad 2)) 0 -
      (cyclicWitnessHess 2 (cyclicWitnessGrad 0)) 0 = 1 := by
    simp [cyclicWitnessHess, cyclicWitnessGrad]
  have he01 : 0 < @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ !₂[1, 0]
      (frozenPSecondCoeff LinearMap.id cyclicWitnessGrad cyclicWitnessHess 0 (1 / 2) 0
        (List.replicate 1 0 ++ List.replicate 1 1) -
       frozenPSecondCoeff LinearMap.id cyclicWitnessGrad cyclicWitnessHess 0 (1 / 2) 0
        (List.replicate 1 1 ++ List.replicate 1 0)) := by
    rw [he 0 1, h01]; linarith
  have he12 : 0 < @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ !₂[1, 0]
      (frozenPSecondCoeff LinearMap.id cyclicWitnessGrad cyclicWitnessHess 0 (1 / 2) 0
        (List.replicate 1 1 ++ List.replicate 1 2) -
       frozenPSecondCoeff LinearMap.id cyclicWitnessGrad cyclicWitnessHess 0 (1 / 2) 0
        (List.replicate 1 2 ++ List.replicate 1 1)) := by
    rw [he 1 2, h12]; linarith
  have he20 : 0 < @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ !₂[1, 0]
      (frozenPSecondCoeff LinearMap.id cyclicWitnessGrad cyclicWitnessHess 0 (1 / 2) 0
        (List.replicate 1 2 ++ List.replicate 1 0) -
       frozenPSecondCoeff LinearMap.id cyclicWitnessGrad cyclicWitnessHess 0 (1 / 2) 0
        (List.replicate 1 0 ++ List.replicate 1 2)) := by
    rw [he 2 0, h20]; linarith
  refine ⟨he01, he12, he20, ?_⟩
  unfold triangleCurl
  linarith

/-- Outcome regime of the local AdamW order diagnostic (`alg:diagnostic-app`,
`appendix/B_experimental_protocol.tex:47-70`). -/
inductive DiagnosticRegime where
  /-- First-order denominator singularity `|\tau_{\mathrm{Adam}}| \le \mathrm{tol}`. -/
  | denominatorSingular
  /-- Perturbative regime `\rho < \rho_{\mathrm{low}}` where first-order sorting applies. -/
  | perturbativeFirstOrder
  /-- Comparable transport `\rho_{\mathrm{low}} \le \rho \le \rho_{\mathrm{high}}`. -/
  | comparableTransport
  /-- Outside the local trust region (`\rho > \rho_{\mathrm{high}}`). -/
  | outsideTrustRegion
  deriving DecidableEq, Repr

/-- Regime classification of Algorithm 1 (`alg:diagnostic-app`). -/
noncomputable def classifyDiagnosticRegime (tol ρLow ρHigh Δ1 τAdam : ℝ) : DiagnosticRegime :=
  if |τAdam| ≤ tol then
    .denominatorSingular
  else
    let ρ := trustRegionRatio Δ1 τAdam
    if ρ < ρLow then
      .perturbativeFirstOrder
    else if ρ ≤ ρHigh then
      .comparableTransport
    else
      .outsideTrustRegion

theorem classifyDiagnosticRegime_eq_denominatorSingular_iff {tol ρLow ρHigh Δ1 τAdam : ℝ} :
    classifyDiagnosticRegime tol ρLow ρHigh Δ1 τAdam = .denominatorSingular ↔
      |τAdam| ≤ tol := by
  unfold classifyDiagnosticRegime
  by_cases h1 : |τAdam| ≤ tol
  · simp [h1]
  · simp only [h1, ↓reduceIte, iff_false]
    by_cases h2 : trustRegionRatio Δ1 τAdam < ρLow
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : trustRegionRatio Δ1 τAdam ≤ ρHigh <;> simp [h3]

theorem classifyDiagnosticRegime_eq_perturbativeFirstOrder_iff {tol ρLow ρHigh Δ1 τAdam : ℝ} :
    classifyDiagnosticRegime tol ρLow ρHigh Δ1 τAdam = .perturbativeFirstOrder ↔
      tol < |τAdam| ∧ trustRegionRatio Δ1 τAdam < ρLow := by
  unfold classifyDiagnosticRegime
  by_cases h1 : |τAdam| ≤ tol
  · simp [h1, not_lt.mpr h1]
  · have h1' : tol < |τAdam| := lt_of_not_ge h1
    simp only [h1, ↓reduceIte, h1', true_and]
    by_cases h2 : trustRegionRatio Δ1 τAdam < ρLow
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : trustRegionRatio Δ1 τAdam ≤ ρHigh <;> simp [h3]

theorem classifyDiagnosticRegime_eq_comparableTransport_iff {tol ρLow ρHigh Δ1 τAdam : ℝ} :
    classifyDiagnosticRegime tol ρLow ρHigh Δ1 τAdam = .comparableTransport ↔
      tol < |τAdam| ∧ ρLow ≤ trustRegionRatio Δ1 τAdam ∧ trustRegionRatio Δ1 τAdam ≤ ρHigh := by
  unfold classifyDiagnosticRegime
  by_cases h1 : |τAdam| ≤ tol
  · simp [h1, not_lt.mpr h1]
  · have h1' : tol < |τAdam| := lt_of_not_ge h1
    simp only [h1, ↓reduceIte, h1', true_and]
    by_cases h2 : trustRegionRatio Δ1 τAdam < ρLow
    · simp [h2, not_le.mpr h2]
    · have h2' : ρLow ≤ trustRegionRatio Δ1 τAdam := le_of_not_gt h2
      simp only [h2, ↓reduceIte, h2', true_and]
      by_cases h3 : trustRegionRatio Δ1 τAdam ≤ ρHigh <;> simp [h3]

theorem classifyDiagnosticRegime_eq_outsideTrustRegion_iff {tol ρLow ρHigh Δ1 τAdam : ℝ}
    (hρ : ρLow ≤ ρHigh) :
    classifyDiagnosticRegime tol ρLow ρHigh Δ1 τAdam = .outsideTrustRegion ↔
      tol < |τAdam| ∧ ρHigh < trustRegionRatio Δ1 τAdam := by
  unfold classifyDiagnosticRegime
  by_cases h1 : |τAdam| ≤ tol
  · simp [h1, not_lt.mpr h1]
  · have h1' : tol < |τAdam| := lt_of_not_ge h1
    simp only [h1, ↓reduceIte, h1', true_and]
    by_cases h2 : trustRegionRatio Δ1 τAdam < ρLow
    · simp only [h2, ↓reduceIte, reduceCtorEq, false_iff, not_lt]
      linarith
    · simp only [h2, ↓reduceIte]
      by_cases h3 : trustRegionRatio Δ1 τAdam ≤ ρHigh
      · simp [h3, not_lt.mpr h3]
      · simp [h3, lt_of_not_ge h3]

theorem trustRegionRatio_lt_one_of_perturbative {tol ρLow ρHigh Δ1 τAdam : ℝ}
    (hρLow : ρLow ≤ 1)
    (hreg : classifyDiagnosticRegime tol ρLow ρHigh Δ1 τAdam = .perturbativeFirstOrder) :
    trustRegionRatio Δ1 τAdam < 1 := by
  have h := (classifyDiagnosticRegime_eq_perturbativeFirstOrder_iff.mp hreg).2
  linarith

end DiagnosticsAndCurl

end Papers.arxiv_2606_29554
