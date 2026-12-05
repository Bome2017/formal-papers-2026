module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Ke Wei, "On the Policy
   Convergence of Policy Mirror Descent Methods", arXiv:2607.11626v1,
   https://arxiv.org/abs/2607.11626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11626.ConvergenceCriteria
public import Papers.arxiv_2607_11626.IntegralSummability
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Case 2 Convergence Analysis for Unregularized Policy Mirror Descent

Sections 3.2 and 4.2–4.4 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent
Methods*, `arXiv:2607.11626v1`): local two-sided value-error bounds (`case2_local_suboptProb_upper`,
`case2_local_value_bounds`), summability of value errors and asymptotic policy convergence
(`case2_summable_value_error`, `case2_policy_convergence`), the shared $C^2$ policy-rate bound on
multi-optimal-action states (`policy_rate_statesGt1_of_pos_mem_interior`), and the state-dependent
local policy convergence rates (`case2_policy_convergence_rate_eq1`,
`case2_policy_convergence_rate_gt1`, `case2_policy_convergence_rate`).

## Main declarations

- `case2_local_suboptProb_upper`, `case2_local_value_bounds`: local two-sided $\varphi^{-1}$
  value-error and suboptimal-probability bounds.
- `case2_summable_value_error`, `case2_policy_convergence`: summability of value errors and
  convergence to a limiting optimal policy with interior optimal support on $\mathcal{S}_{>1}$.
- `policy_rate_statesGt1_of_pos_mem_interior`: reusable $C^2$ policy convergence rate on
  $\mathcal{S}_{>1}$ whenever all optimal actions have positive limiting mass in the domain
  interior.
- `case2_policy_convergence_rate_eq1`, `case2_policy_convergence_rate_gt1`,
  `case2_policy_convergence_rate`: local policy convergence rates on $\mathcal{S}_{=1}$ and
  $\mathcal{S}_{>1}$.

## Source correspondence

- `main.tex`:
  - `\label{thm:case-2-local-convergence}` (lines 679–686, 1136–1209):
    `case2_local_suboptProb_upper`, `case2_local_value_bounds`.
  - `\label{thm:case-2-policy-convergence}` (lines 688–694, 1211–1225):
    `case2_summable_value_error`, `case2_policy_convergence`.
  - `\label{thm:case-2-policy-convergence-rate}` (lines 702–716, 1227–1322):
    `policy_rate_statesGt1_of_pos_mem_interior`, `case2_policy_convergence_rate_eq1`,
    `case2_policy_convergence_rate_gt1`, `case2_policy_convergence_rate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2607_11626

/-! ### Local Value Error Bounds for Case 2 -/

section Case2LocalBounds

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

omit [Fintype S] [Fintype A] [Nonempty A] in
private lemma lt_one_of_pos_ne [Finite A] {p : PMF A} {a b : A} (hne : a ≠ b)
    (hb : 0 < (p b).toReal) : (p a).toReal < 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have hsum : (p a).toReal + (p b).toReal ≤ ∑ c : A, (p c).toReal := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (s := ({a, b} : Finset A))
      (t := Finset.univ) (f := fun c : A ↦ (p c).toReal)
      (Finset.subset_univ _) (fun _ _ _ ↦ ENNReal.toReal_nonneg)
    rwa [Finset.sum_pair hne] at this
  rw [PMF.sum_toReal_eq_one] at hsum
  linarith

private lemma scoreGapAt_ge_linear (hψ : IsAdmissiblePotential ψ)
    (h0 : (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤}) {η : ℝ} (hη : 0 < η)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {s : S} (hs : s ∈ nontrivialStates P r hγ₀ hγ₁) {k : ℕ}
    (hk : localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k) :
    scoreGapAt P r hγ₀ hγ₁ ψ π (localEntranceTime P r hγ₀ hγ₁ π σ hex) s +
        η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) *
          ((k : ℝ) - (localEntranceTime P r hγ₀ hγ₁ π σ hex : ℝ)) ≤
      scoreGapAt P r hγ₀ hγ₁ ψ π k s := by
  set Tσ := localEntranceTime P r hγ₀ hγ₁ π σ hex
  have hind (m : ℕ) :
      scoreGapAt P r hγ₀ hγ₁ ψ π Tσ s + η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) * (m : ℝ) ≤
        scoreGapAt P r hγ₀ hγ₁ ψ π (Tσ + m) s := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hb : 0 < suboptProb P r hγ₀ hγ₁ (π (Tσ + m + 1)) s := by
        obtain ⟨a', ha'⟩ := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs
        rw [mem_suboptActionSet_iff] at ha'
        exact (suboptProb_pos_iff P r hγ₀ hγ₁ (π (Tσ + m + 1)) s).mpr
          ⟨a', ha', pos_of_isPMDSeq_notMem_interior hψ h0 hπ₀ hseq (Tσ + m + 1) s a'⟩
      have hstep := scoreGapAt_add_one_ge_gap hψ hη hS hπ₀ hseq hσ₀ hex
        (Nat.le_add_right Tσ m) hs hb
      rw [← Nat.add_assoc]
      push_cast
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hcast : ((Tσ + m : ℕ) : ℝ) - (Tσ : ℝ) = (m : ℝ) := by push_cast; ring
  rw [hcast]
  exact hind m

private lemma scoreGapAction_le_linear (hψ : IsAdmissiblePotential ψ)
    (h0 : (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤}) {η : ℝ} (hη : 0 < η)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {s₀ : S} {a₀' : A}
    (hgap : optValue P r hγ₀ hγ₁ s₀ - optActionVal P r hγ₀ hγ₁ s₀ a₀' =
      suboptGap P r hγ₀ hγ₁ hS) {k : ℕ}
    (hk : localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k) :
    scoreGapAction P r hγ₀ hγ₁ ψ π k s₀ a₀' ≤
      scoreGapAction P r hγ₀ hγ₁ ψ π (localEntranceTime P r hγ₀ hγ₁ π σ hex) s₀ a₀' +
        η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ) *
          ((k : ℝ) - (localEntranceTime P r hγ₀ hγ₁ π σ hex : ℝ)) := by
  set Tσ := localEntranceTime P r hγ₀ hγ₁ π σ hex
  have hind (m : ℕ) :
      scoreGapAction P r hγ₀ hγ₁ ψ π (Tσ + m) s₀ a₀' ≤
        scoreGapAction P r hγ₀ hγ₁ ψ π Tσ s₀ a₀' +
          η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ) * (m : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hb : suboptProb P r hγ₀ hγ₁ (π (Tσ + m + 1)) s₀ < 1 := by
        rw [suboptProb_eq_one_sub_sum_opt]
        obtain ⟨aStar, haStar⟩ := optActionSet_nonempty P r hγ₀ hγ₁ s₀
        have hpos : 0 < (π (Tσ + m + 1) s₀ aStar).toReal :=
          pos_of_isPMDSeq_notMem_interior hψ h0 hπ₀ hseq (Tσ + m + 1) s₀ aStar
        have hle : (π (Tσ + m + 1) s₀ aStar).toReal ≤
            ∑ a ∈ optActionSet P r hγ₀ hγ₁ s₀, (π (Tσ + m + 1) s₀ a).toReal :=
          Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) haStar
        linarith
      have hstep := scoreGapAction_add_one_le hψ hη hπ₀ hseq hσ₀ hex
        (Nat.le_add_right Tσ m) hb (a' := a₀')
      rw [hgap] at hstep
      rw [← Nat.add_assoc]
      push_cast
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hcast : ((Tσ + m : ℕ) : ℝ) - (Tσ : ℝ) = (m : ℝ) := by push_cast; ring
  rw [hcast]
  exact hind m

private lemma norm_optValue_sub_le_of_suboptProb_le
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1) (π : S → PMF A) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ s : S, suboptProb P r hγ₀ hγ₁ π s ≤ B) :
    ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π‖ ≤ B / (1 - γ) ^ 2 := by
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hB₀ (sq_nonneg _))).mpr fun s₀ ↦ ?_
  have hnn : 0 ≤ optValue P r hγ₀ hγ₁ s₀ - randPolicyValue P r hγ₀ hγ₁ π s₀ :=
    sub_nonneg.mpr (randPolicyValue_le_optValue P r hγ₀ hγ₁ π s₀)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hnn]
  refine (optValue_sub_le_inv_sq_mul_visitation_suboptProb P r hγ₀ hγ₁ hr π s₀).trans ?_
  have hsum : ∑ s' : S, (visitationPMF P hγ₀ hγ₁ π s₀ s').toReal *
      suboptProb P r hγ₀ hγ₁ π s' ≤ B := by
    calc ∑ s' : S, (visitationPMF P hγ₀ hγ₁ π s₀ s').toReal * suboptProb P r hγ₀ hγ₁ π s'
        ≤ ∑ s' : S, (visitationPMF P hγ₀ hγ₁ π s₀ s').toReal * B :=
          Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (hB s') ENNReal.toReal_nonneg
      _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  calc (1 - γ)⁻¹ ^ 2 * ∑ s' : S, (visitationPMF P hγ₀ hγ₁ π s₀ s').toReal *
        suboptProb P r hγ₀ hγ₁ π s'
      ≤ (1 - γ)⁻¹ ^ 2 * B := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = B / (1 - γ) ^ 2 := by rw [inv_pow, div_eq_mul_inv, mul_comm]

/-- Local upper bound on suboptimal action probabilities in Case 2: for every $\sigma \in (0,
\Delta/2)$, there exist $T_1 \ge T(\sigma)$ and $C_1 \in \mathbb{R}$ such that for all $k \ge T_1$
and all $s \in \mathcal{S}$, $k \eta (\Delta - 2\sigma) - C_1 \in \varphi((0, 1))$ and
$b^{\pi_k}_s \le |\mathcal{A}| \cdot \varphi^{-1}(k \eta (\Delta - 2\sigma) - C_1)$. -/
theorem case2_local_suboptProb_upper (hψ : IsAdmissiblePotential ψ) (h2 : IsCase2 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ T₁ : ℕ, ∃ C₁ : ℝ,
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₁ ∧
      (∀ k ≥ T₁, (k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁ ∈
        phiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₁, ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
        (Fintype.card A : ℝ) *
          phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁)) := by
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  set Δ := suboptGap P r hγ₀ hγ₁ hS
  have hex := exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1
  set Tσ := localEntranceTime P r hγ₀ hγ₁ π σ hex
  have hrate_pos : 0 < η * (Δ - 2 * σ) := mul_pos hη (by linarith [hσ.2])
  let Cs : S → ℝ := fun s ↦
    g' 1 - scoreGapAt P r hγ₀ hγ₁ ψ π Tσ s + η * (Δ - 2 * σ) * (Tσ : ℝ)
  let C₁ : ℝ := (nontrivialStates P r hγ₀ hγ₁).sup' hS Cs
  obtain ⟨N, hN⟩ := exists_nat_gt ((C₁ - g' 1) / (η * (Δ - 2 * σ)))
  have himg_all : ∀ k ≥ max Tσ N,
      (k : ℝ) * η * (Δ - 2 * σ) - C₁ ∈ phiFun ψ '' Set.Ioo (0 : ℝ) 1 := by
    intro k hk
    have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right Tσ N).trans hk
    have hlt : C₁ - g' 1 < (k : ℝ) * (η * (Δ - 2 * σ)) := by
      have h1 := (div_lt_iff₀' hrate_pos).mp hN
      nlinarith
    exact mem_image_phiFun_of_gt hψ h2.1 h2.2 (show -g' 1 < _ by linarith)
  refine ⟨max Tσ N, C₁, le_max_left _ _, himg_all, fun k hk s ↦ ?_⟩
  have hkT : Tσ ≤ k := (le_max_left Tσ N).trans hk
  have hymem := himg_all k hk
  by_cases hs : s ∈ nontrivialStates P r hγ₀ hγ₁
  · have hCs_le : Cs s ≤ C₁ := Finset.le_sup' Cs hs
    have hgap_k := scoreGapAt_ge_linear hψ h2.1 hη hS hπ₀ hseq hσ.1.le hex hs hkT
    have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s
    have hsub_ne := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs
    have hinf_le_g1 : (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne
        (fun aStar ↦ g' (π k s aStar).toReal) ≤ g' 1 := by
      obtain ⟨aStar, haStar⟩ := hopt_ne
      have hle1 : (π k s aStar).toReal ≤ 1 := by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (π k s) aStar)
      exact (Finset.inf'_le (fun a ↦ g' (π k s a).toReal) haStar).trans
        (deriv_le_deriv_of_mem_interior hψ (hseq.mem_interior hψ hπ₀ k s aStar) h2.2 hle1)
    have ha'_le : ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s,
        (π k s a').toReal ≤ phiInv ψ ((k : ℝ) * η * (Δ - 2 * σ) - C₁) := by
      intro a' ha'
      have ha'_mem : a' ∈ suboptActionSet P r hγ₀ hγ₁ s :=
        (mem_suboptActionSet_iff P r hγ₀ hγ₁).mpr ha'
      have ha'_le_sup : g' (π k s a').toReal ≤ (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne
          (fun b ↦ g' (π k s b).toReal) :=
        Finset.le_sup' (fun b ↦ g' (π k s b).toReal) ha'_mem
      have hscore_eq := scoreGapAt_eq_of_mem P r hγ₀ hγ₁ ψ π k hs
      have hphi_le : (k : ℝ) * η * (Δ - 2 * σ) - C₁ ≤ phiFun ψ (π k s a').toReal := by
        rw [phiFun_def]
        change (k : ℝ) * η * (Δ - 2 * σ) - C₁ ≤ -g' (π k s a').toReal
        dsimp only [Cs] at hCs_le
        linarith
      have hx_pos : 0 < (π k s a').toReal := pos_of_isPMDSeq_notMem_interior hψ h2.1 hπ₀ hseq k s a'
      obtain ⟨aStar, haStar⟩ := hopt_ne
      have hx_lt1 : (π k s a').toReal < 1 :=
        lt_one_of_pos_ne (fun heq ↦ ha' (heq ▸ haStar))
          (pos_of_isPMDSeq_notMem_interior hψ h2.1 hπ₀ hseq k s aStar)
      exact (le_phiInv_iff hψ ⟨hx_pos, hx_lt1⟩ hymem).mpr hphi_le
    calc suboptProb P r hγ₀ hγ₁ (π k) s
        = ∑ a' ∈ suboptActionSet P r hγ₀ hγ₁ s, (π k s a').toReal := rfl
      _ ≤ ∑ _a' ∈ suboptActionSet P r hγ₀ hγ₁ s,
            phiInv ψ ((k : ℝ) * η * (Δ - 2 * σ) - C₁) :=
          Finset.sum_le_sum fun a' ha' ↦
            ha'_le a' ((mem_suboptActionSet_iff P r hγ₀ hγ₁).mp ha')
      _ = ((suboptActionSet P r hγ₀ hγ₁ s).card : ℝ) *
            phiInv ψ ((k : ℝ) * η * (Δ - 2 * σ) - C₁) := by simp
      _ ≤ (Fintype.card A : ℝ) * phiInv ψ ((k : ℝ) * η * (Δ - 2 * σ) - C₁) := by
          refine mul_le_mul_of_nonneg_right ?_ (phiInv_mem_Ioo hymem).1.le
          exact_mod_cast (suboptActionSet P r hγ₀ hγ₁ s).card_le_univ
  · rw [suboptProb_eq_zero_of_notMem_nontrivialStates P r hγ₀ hγ₁ (π k) hs]
    exact mul_nonneg (Nat.cast_nonneg _) (phiInv_mem_Ioo hymem).1.le

private lemma case2_local_value_lower (hψ : IsAdmissiblePotential ψ) (h2 : IsCase2 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ T₂ : ℕ, ∃ C₂ : ℝ,
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₂ ∧
      (∀ k ≥ T₂, (k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ) - C₂ ∈
        phiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₂, suboptGap P r hγ₀ hγ₁ hS *
          phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ) - C₂) ≤
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  set Δ := suboptGap P r hγ₀ hγ₁ hS
  have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
  have hex := exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1
  set Tσ := localEntranceTime P r hγ₀ hγ₁ π σ hex
  obtain ⟨s₀, _, a₀', ha₀', hgap_eq⟩ := exists_subopt_eq_suboptGap P r hγ₀ hγ₁ hS
  have hrate_pos : 0 < η * (Δ + 2 * σ) := mul_pos hη (by linarith [hσ.1])
  let x₀ : ℝ := (1 / (Fintype.card A : ℝ)) * (1 - σ / Δ)
  have hcard_ge : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by
    exact_mod_cast two_le_card_of_nontrivialStates P r hγ₀ hγ₁ hS
  have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1s : 0 < 1 - σ / Δ := by
      have hdiv : σ / Δ < 1 := (div_lt_one hΔ).mpr (by linarith [hσ.2])
      linarith
    have h1s_lt : 1 - σ / Δ < 1 := by have : 0 < σ / Δ := div_pos hσ.1 hΔ; linarith
    have hinv_pos : 0 < 1 / (Fintype.card A : ℝ) := by positivity
    have hinv_le1 : 1 / (Fintype.card A : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact ⟨mul_pos hinv_pos h1s, (mul_lt_mul_of_pos_left h1s_lt hinv_pos).trans_le (by linarith)⟩
  have hx₀_int : x₀ ∈ interior {x : ℝ | ψ x ≠ ⊤} := hψ.Ioo_subset_interior_dom hx₀_Ioo
  let C₂ : ℝ := g' x₀ - scoreGapAction P r hγ₀ hγ₁ ψ π Tσ s₀ a₀' + η * (Δ + 2 * σ) * (Tσ : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt ((C₂ - g' 1) / (η * (Δ + 2 * σ)))
  have himg_all : ∀ k ≥ max Tσ N,
      (k : ℝ) * η * (Δ + 2 * σ) - C₂ ∈ phiFun ψ '' Set.Ioo (0 : ℝ) 1 := by
    intro k hk
    have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right Tσ N).trans hk
    have hlt : C₂ - g' 1 < (k : ℝ) * (η * (Δ + 2 * σ)) := by
      have h1 := (div_lt_iff₀' hrate_pos).mp hN
      nlinarith
    exact mem_image_phiFun_of_gt hψ h2.1 h2.2 (show -g' 1 < _ by linarith)
  refine ⟨max Tσ N, C₂, le_max_left _ _, himg_all, fun k hk ↦ ?_⟩
  have hkT : Tσ ≤ k := (le_max_left Tσ N).trans hk
  have hymem := himg_all k hk
  have hnorm_le_σ : ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ :=
    norm_optValue_sub_le_of_localEntranceTime P r hγ₀ hγ₁ hψ hη hπ₀ hseq hσ.1.le hex hkT
  have hb_le : suboptProb P r hγ₀ hγ₁ (π k) s₀ ≤ σ / Δ := by
    rw [le_div_iff₀' hΔ]
    refine (suboptGap_mul_suboptProb_le_optValue_sub P r hγ₀ hγ₁ hS (π k) s₀).trans ?_
    have hs := norm_le_pi_norm (optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)) s₀
    rw [Pi.sub_apply, Real.norm_eq_abs] at hs
    exact (le_abs_self _).trans (hs.trans hnorm_le_σ)
  have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s₀
  obtain ⟨aMax, haMax_mem, haMax_eq⟩ := Finset.exists_mem_eq_sup' hopt_ne
    (fun a ↦ (π k s₀ a).toReal)
  have hx₀_le_max : x₀ ≤ (π k s₀ aMax).toReal := by
    have hsum_ge : 1 - σ / Δ ≤ ∑ a ∈ optActionSet P r hγ₀ hγ₁ s₀, (π k s₀ a).toReal := by
      rw [suboptProb_eq_one_sub_sum_opt] at hb_le
      linarith
    have hsum_le : ∑ a ∈ optActionSet P r hγ₀ hγ₁ s₀, (π k s₀ a).toReal ≤
        (Fintype.card A : ℝ) * (π k s₀ aMax).toReal := by
      calc ∑ a ∈ optActionSet P r hγ₀ hγ₁ s₀, (π k s₀ a).toReal
          ≤ ∑ _a ∈ optActionSet P r hγ₀ hγ₁ s₀, (π k s₀ aMax).toReal :=
            Finset.sum_le_sum fun a ha ↦
              haMax_eq ▸ Finset.le_sup' (fun b ↦ (π k s₀ b).toReal) ha
        _ = ((optActionSet P r hγ₀ hγ₁ s₀).card : ℝ) * (π k s₀ aMax).toReal := by simp
        _ ≤ (Fintype.card A : ℝ) * (π k s₀ aMax).toReal := by
            refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
            exact_mod_cast (optActionSet P r hγ₀ hγ₁ s₀).card_le_univ
    dsimp only [x₀]
    rw [one_div_mul_eq_div, div_le_iff₀' (by positivity)]
    linarith
  have hg'_le_sup : g' x₀ ≤ (optActionSet P r hγ₀ hγ₁ s₀).sup' hopt_ne
      (fun aStar ↦ g' (π k s₀ aStar).toReal) :=
    (deriv_le_deriv_of_mem_interior hψ hx₀_int (hseq.mem_interior hψ hπ₀ k s₀ aMax)
      hx₀_le_max).trans (Finset.le_sup' (fun a ↦ g' (π k s₀ a).toReal) haMax_mem)
  have hact_le := scoreGapAction_le_linear hψ h2.1 hη hS hπ₀ hseq hσ.1.le hex hgap_eq hkT
  have hphi_le : phiFun ψ (π k s₀ a₀').toReal ≤ (k : ℝ) * η * (Δ + 2 * σ) - C₂ := by
    rw [phiFun_def]
    change -g' (π k s₀ a₀').toReal ≤ (k : ℝ) * η * (Δ + 2 * σ) - C₂
    rw [scoreGapAction_def] at hact_le
    dsimp only [C₂]
    linarith
  have ha₀'_pos : 0 < (π k s₀ a₀').toReal :=
    pos_of_isPMDSeq_notMem_interior hψ h2.1 hπ₀ hseq k s₀ a₀'
  obtain ⟨aStar, haStar⟩ := hopt_ne
  have ha₀'_lt1 : (π k s₀ a₀').toReal < 1 :=
    lt_one_of_pos_ne (fun heq ↦ ha₀' (heq ▸ haStar))
      (pos_of_isPMDSeq_notMem_interior hψ h2.1 hπ₀ hseq k s₀ aStar)
  have hphiInv_le : phiInv ψ ((k : ℝ) * η * (Δ + 2 * σ) - C₂) ≤ (π k s₀ a₀').toReal :=
    (phiInv_le_iff hψ ⟨ha₀'_pos, ha₀'_lt1⟩ hymem).mpr hphi_le
  have hprob_ge : (π k s₀ a₀').toReal ≤ suboptProb P r hγ₀ hγ₁ (π k) s₀ :=
    le_suboptProb_of_notMem P r hγ₀ hγ₁ (π k) ha₀'
  have hval_ge : Δ * suboptProb P r hγ₀ hγ₁ (π k) s₀ ≤
      ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
    refine (suboptGap_mul_suboptProb_le_optValue_sub P r hγ₀ hγ₁ hS (π k) s₀).trans ?_
    have hs := norm_le_pi_norm (optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)) s₀
    rw [Pi.sub_apply, Real.norm_eq_abs] at hs
    exact (le_abs_self _).trans hs
  exact (mul_le_mul_of_nonneg_left (hphiInv_le.trans hprob_ge) hΔ.le).trans hval_ge

/-- Local two-sided value-error bounds in Case 2: for every $\sigma \in (0, \Delta/2)$, there exist
finite times $T_1, T_2 \ge T(\sigma)$ and constants $C_1, C_2 \in \mathbb{R}$ bounding
$\|V^* - V^{\pi_k}\|_\infty$ above and below by $\varphi^{-1}(k\eta(\Delta \mp 2\sigma) - C_{1,2})$.
-/
theorem case2_local_value_bounds (hψ : IsAdmissiblePotential ψ) (h2 : IsCase2 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ T₁ T₂ : ℕ, ∃ C₁ C₂ : ℝ,
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₁ ∧
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₂ ∧
      (∀ k ≥ T₁, (k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁ ∈
        phiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₁, ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
        (Fintype.card A : ℝ) *
          phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁)) ∧
      (∀ k ≥ T₁, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
        ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
          phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁)) ∧
      (∀ k ≥ T₂, (k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ) - C₂ ∈
        phiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₂, suboptGap P r hγ₀ hγ₁ hS *
          phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ) - C₂) ≤
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  obtain ⟨T₁, C₁, hT₁, himg₁, hprob₁⟩ :=
    case2_local_suboptProb_upper hψ h2 hη hr hS hπ₀ hseq hσ
  obtain ⟨T₂, C₂, hT₂, himg₂, hlow₂⟩ :=
    case2_local_value_lower hψ h2 hη hr hS hπ₀ hseq hσ
  refine ⟨T₁, T₂, C₁, C₂, hT₁, hT₂, himg₁, hprob₁, ?_, himg₂, hlow₂⟩
  intro k hk
  have hnn : 0 ≤ (Fintype.card A : ℝ) *
      phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁) :=
    mul_nonneg (Nat.cast_nonneg _) (phiInv_mem_Ioo (himg₁ k hk)).1.le
  have hbd := norm_optValue_sub_le_of_suboptProb_le hr (π k) hnn (hprob₁ k hk)
  rwa [mul_div_right_comm] at hbd

end Case2LocalBounds

/-! ### Value-Error Summability and Policy Convergence for Case 2 -/

section Case2PolicyConvergence

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

/-- In Case 2, the sequence of value errors $\sum_{k=0}^\infty \|V^* - V^{\pi_k}\|_\infty$ is
summable (without requiring $\tilde{\mathcal{S}}$ to be nonempty). -/
theorem case2_summable_value_error (hψ : IsAdmissiblePotential ψ) (h2 : IsCase2 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) :
    Summable (fun k : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  by_cases hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty
  · set Δ := suboptGap P r hγ₀ hγ₁ hS
    have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
    have hσ : Δ / 4 ∈ Set.Ioo (0 : ℝ) (Δ / 2) := ⟨by positivity, by linarith⟩
    obtain ⟨T₁, _, C₁, _, _, _, _, _, hub, _, _⟩ :=
      case2_local_value_bounds hψ h2 hη hr hS hπ₀ hseq hσ
    have hc₁ : 0 < η * (Δ / 2) := mul_pos hη (half_pos hΔ)
    have hphi_sum := summable_phiInv_linear hψ h2.1
      ((T₁ : ℝ) * η * (Δ / 2) - C₁) hc₁
    have heq_arg (k : ℕ) :
        ((T₁ : ℝ) * η * (Δ / 2) - C₁) + (η * (Δ / 2)) * (k : ℝ) =
          ((k + T₁ : ℕ) : ℝ) * η * (Δ - 2 * (Δ / 4)) - C₁ := by
      push_cast; ring
    have hphi_shift : Summable (fun k : ℕ ↦
        phiInv ψ (((k + T₁ : ℕ) : ℝ) * η * (Δ - 2 * (Δ / 4)) - C₁)) := by
      simpa only [heq_arg] using hphi_sum
    have hmaj : Summable (fun k : ℕ ↦ ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
        phiInv ψ (((k + T₁ : ℕ) : ℝ) * η * (Δ - 2 * (Δ / 4)) - C₁)) :=
      hphi_shift.mul_left _
    have hshift : Summable (fun k : ℕ ↦
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + T₁))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ hub (k + T₁) (Nat.le_add_left T₁ k)) hmaj
    exact (summable_nat_add_iff T₁).mp hshift
  · obtain ⟨hopt, hstat⟩ := isOptimalPolicy_and_eq_of_forall_suboptProb_eq_zero hψ hη.le hπ₀ hseq
      (k := 0) (fun s hs ↦ (hS ⟨s, hs⟩).elim)
    have hzero : (fun k : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) =
        fun _ ↦ 0 := by
      ext k
      rw [hstat k (Nat.zero_le k), (isOptimalPolicy_iff P r hγ₀ hγ₁).mp hopt, sub_self, norm_zero]
    rw [hzero]
    exact summable_zero

/-- In Case 2, the policy sequence converges to an optimal policy $\pi_\infty \in \Pi^*$ satisfying
zero suboptimal mass, uniqueness on $\mathcal{S}_{=1}$, and interior support on
$\mathcal{S}_{>1}$. -/
theorem case2_policy_convergence (hψ : IsAdmissiblePotential ψ) (h2 : IsCase2 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) :
    ∃ πInf : S → PMF A,
      IsOptimalPolicy P r hγ₀ hγ₁ πInf ∧
      (∀ s : S, ∀ a : A,
        Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal)) ∧
      (∀ s : S, ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (πInf s a').toReal = 0) ∧
      (∀ s ∈ statesEq1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
        (πInf s aStar).toReal = 1) ∧
      (∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
        (πInf s aStar).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :=
  summable_error_gives_policy_convergence hψ hη hr hπ₀ hseq
    (case2_summable_value_error hψ h2 hη hr hπ₀ hseq)

end Case2PolicyConvergence

/-! ### Shared $C^2$ Policy Convergence Rate on `statesGt1` -/

section SharedStatesGt1Rate

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

private lemma c2_bilipschitz_on_Icc {g : ℝ → ℝ} {D : Set ℝ}
    (hD : IsOpen D) (hc2 : ContDiffOn ℝ 2 g D)
    (hpos2 : ∀ x ∈ D, 0 < deriv (deriv g) x) {a b : ℝ} (hab : a ≤ b)
    (hI_sub : Set.Icc a b ⊆ D) :
    ∃ U > 0, ∃ L > 0, L ≤ U ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        L * |x - y| ≤ |deriv g x - deriv g y| ∧ |deriv g x - deriv g y| ≤ U * |x - y| := by
  have hc1 : ContDiffOn ℝ 1 (deriv g) D := hc2.deriv_of_isOpen hD (by norm_num)
  have hdiff_g' : DifferentiableOn ℝ (deriv g) D := hc1.differentiableOn (by norm_num)
  have hcont_g' : ContinuousOn (deriv g) D := hc1.continuousOn
  have hcont_g'' : ContinuousOn (deriv (deriv g)) D :=
    hc1.continuousOn_deriv_of_isOpen hD (by norm_num)
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨xMax, _, hxMax⟩ := isCompact_Icc.exists_isMaxOn hne (hcont_g''.mono hI_sub)
  obtain ⟨xMin, hxMin_mem, hxMin⟩ := isCompact_Icc.exists_isMinOn hne (hcont_g''.mono hI_sub)
  set U : ℝ := deriv (deriv g) xMax
  set L : ℝ := deriv (deriv g) xMin
  have hL_pos : 0 < L := hpos2 xMin (hI_sub hxMin_mem)
  have hL_le_U : L ≤ U := hxMax hxMin_mem
  have hU_pos : 0 < U := hL_pos.trans_le hL_le_U
  refine ⟨U, hU_pos, L, hL_pos, hL_le_U, fun x hx y hy ↦ ?_⟩
  have hpair : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u < v →
      L * (v - u) ≤ deriv g v - deriv g u ∧ deriv g v - deriv g u ≤ U * (v - u) := by
    intro u hu v hv huv
    have hsub_uv : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (deriv g) huv
      (hcont_g'.mono (hsub_uv.trans hI_sub))
      (hdiff_g'.mono ((Set.Ioo_subset_Icc_self.trans hsub_uv).trans hI_sub))
    have hc_I : c ∈ Set.Icc a b := hsub_uv (Set.Ioo_subset_Icc_self hc_mem)
    have hvu : 0 < v - u := sub_pos.mpr huv
    have hslope : deriv g v - deriv g u = deriv (deriv g) c * (v - u) := by
      rw [hc_eq, div_mul_cancel₀ _ hvu.ne']
    rw [hslope]
    exact ⟨mul_le_mul_of_nonneg_right (hxMin hc_I) hvu.le,
      mul_le_mul_of_nonneg_right (hxMax hc_I) hvu.le⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨h1, h2⟩ := hpair x hx y hy hxy
    have hnn : 0 ≤ deriv g y - deriv g x := (mul_nonneg hL_pos.le (sub_pos.mpr hxy).le).trans h1
    rw [abs_sub_comm x y, abs_sub_comm (deriv g x) (deriv g y),
      abs_of_pos (sub_pos.mpr hxy), abs_of_nonneg hnn]
    exact ⟨h1, h2⟩
  · simp
  · obtain ⟨h1, h2⟩ := hpair y hy x hx hyx
    have hnn : 0 ≤ deriv g x - deriv g y := (mul_nonneg hL_pos.le (sub_pos.mpr hyx).le).trans h1
    rw [abs_of_pos (sub_pos.mpr hyx), abs_of_nonneg hnn]
    exact ⟨h1, h2⟩

private lemma abs_policyActionVal_sub_le (P : S → A → PMF S) (r : S → A → ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) :
    |optActionVal P r hγ₀ hγ₁ s a - policyActionVal P r hγ₀ hγ₁ π s a| ≤
      ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ π‖ := by
  have h1 := norm_le_pi_norm (optActionVal P r hγ₀ hγ₁ - policyActionVal P r hγ₀ hγ₁ π) s
  have h2 := norm_le_pi_norm ((optActionVal P r hγ₀ hγ₁ - policyActionVal P r hγ₀ hγ₁ π) s) a
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs] at h2
  exact h2.trans (h1.trans ((norm_optActionVal_sub_policyActionVal_le P r hγ₀ hγ₁ π).trans
    (mul_le_of_le_one_left (norm_nonneg _) hγ₁.le)))

/-- Reusable $C^2$ local policy convergence rate on any multi-optimal-action state
$s \in \mathcal{S}_{>1}$ whenever all optimal actions at $s$ carry positive limiting mass in
$\mathrm{int}(\mathrm{dom}\,\psi)$: there exist $U_s, L_s > 0$ and $T_3 \in \mathbb{N}$ such that
for all $k \ge T_3$,
$\|\pi_k(\cdot \mid s) - \pi_\infty(\cdot \mid s)\|_\infty \le
\frac{U_s}{L_s} b^{\pi_k}_s + \frac{2\eta U_s}{L_s^2}\sum_{t=k}^\infty
\|V^* - V^{\pi_t}\|_\infty$. -/
theorem policy_rate_statesGt1_of_pos_mem_interior
    (hψ : IsAdmissiblePotential ψ)
    (hc2 : ContDiffOn ℝ 2 (fun z ↦ (ψ z).toReal) (interior {x : ℝ | ψ x ≠ ⊤}))
    (hpos2 : ∀ x ∈ interior {x : ℝ | ψ x ≠ ⊤},
      0 < deriv (deriv (fun z ↦ (ψ z).toReal)) x)
    {η : ℝ} (hη : 0 < η) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π)
    (hsum : Summable (fun k ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖))
    {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A,
      Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    (hsub0 : ∀ s : S, ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (πInf s a').toReal = 0)
    {s : S} (hs : s ∈ statesGt1 P r hγ₀ hγ₁)
    (hgt1_pos : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s, 0 < (πInf s aStar).toReal)
    (hgt1_int : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
      (πInf s aStar).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    ∃ U_s > 0, ∃ L_s > 0, ∃ T₃ : ℕ, ∀ k ≥ T₃,
      ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
        (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s +
          (2 * η * U_s / L_s ^ 2) *
            ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ := by
  classical
  let g : ℝ → ℝ := fun z ↦ (ψ z).toReal
  let g' : ℝ → ℝ := deriv g
  let err : ℕ → ℝ := fun j ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π j)‖
  have hsum_err : Summable err := hsum
  have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s
  have hs_gt1 : 1 < (optActionSet P r hγ₀ hγ₁ s).card := (mem_statesGt1_iff P r hγ₀ hγ₁).mp hs
  have hlt1 : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s, (πInf s aStar).toReal < 1 := by
    intro aStar _
    obtain ⟨a₂, ha₂_mem, ha₂_ne⟩ := Finset.exists_mem_ne hs_gt1 aStar
    exact lt_one_of_pos_ne ha₂_ne.symm (hgt1_pos a₂ ha₂_mem)
  let mInf : ℝ := (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun aStar ↦ (πInf s aStar).toReal)
  let MInf : ℝ := (optActionSet P r hγ₀ hγ₁ s).sup' hopt_ne (fun aStar ↦ (πInf s aStar).toReal)
  have hmInf_pos : 0 < mInf := by
    obtain ⟨aMin, haMin_mem, haMin_eq⟩ := Finset.exists_mem_eq_inf' hopt_ne
      (fun aStar ↦ (πInf s aStar).toReal)
    dsimp only [mInf]; rw [haMin_eq]; exact hgt1_pos aMin haMin_mem
  have hMInf_lt1 : MInf < 1 := by
    obtain ⟨aMax, haMax_mem, haMax_eq⟩ := Finset.exists_mem_eq_sup' hopt_ne
      (fun aStar ↦ (πInf s aStar).toReal)
    dsimp only [MInf]; rw [haMax_eq]; exact hlt1 aMax haMax_mem
  let ϱ : ℝ := (1 / 2 : ℝ) * min mInf (1 - MInf)
  have hϱ_pos : 0 < ϱ := mul_pos (by norm_num) (lt_min hmInf_pos (sub_pos.mpr hMInf_lt1))
  let aLo : ℝ := mInf - ϱ
  let bHi : ℝ := MInf + ϱ
  let Is : Set ℝ := Set.Icc aLo bHi
  have haLo_pos : 0 < aLo := by
    have hle : ϱ ≤ mInf / 2 := by dsimp only [ϱ]; linarith [min_le_left mInf (1 - MInf)]
    dsimp only [aLo]; linarith
  have hbHi_lt1 : bHi < 1 := by
    have hle : ϱ ≤ (1 - MInf) / 2 := by dsimp only [ϱ]; linarith [min_le_right mInf (1 - MInf)]
    dsimp only [bHi]; linarith
  have hm_le_M : mInf ≤ MInf := by
    obtain ⟨a₀, ha₀⟩ := hopt_ne
    exact (Finset.inf'_le (fun a ↦ (πInf s a).toReal) ha₀).trans
      (Finset.le_sup' (fun a ↦ (πInf s a).toReal) ha₀)
  have hab_le : aLo ≤ bHi := by dsimp only [aLo, bHi]; linarith
  have hIs_int : Is ⊆ interior {x : ℝ | ψ x ≠ ⊤} :=
    Set.Subset.trans
      (show Is ⊆ Set.Ioo (0 : ℝ) 1 from fun _ hx ↦ ⟨haLo_pos.trans_le hx.1, hx.2.trans_lt hbHi_lt1⟩)
      hψ.Ioo_subset_interior_dom
  have hmono_Is : StrictMonoOn g' Is := hψ.strictMonoOn_deriv_interior.mono hIs_int
  have hcont_Is : ContinuousOn g' Is := hψ.continuousOn_deriv_interior.mono hIs_int
  obtain ⟨U_s, hUs_pos, L_s, hLs_pos, hLs_le_Us, hbilip⟩ :=
    c2_bilipschitz_on_Icc isOpen_interior hc2 hpos2 hab_le hIs_int
  have hmInf_Is : mInf ∈ Is := ⟨by dsimp only [aLo]; linarith, by dsimp only [bHi]; linarith⟩
  have hMInf_Is : MInf ∈ Is := ⟨by dsimp only [aLo]; linarith, by dsimp only [bHi]; linarith⟩
  let δ : ℝ := min (g' mInf - g' aLo) (g' bHi - g' MInf)
  have hδ_pos : 0 < δ :=
    lt_min
      (sub_pos.mpr
        (hmono_Is (Set.left_mem_Icc.mpr hab_le) hmInf_Is (by dsimp only [aLo]; linarith)))
      (sub_pos.mpr
        (hmono_Is hMInf_Is (Set.right_mem_Icc.mpr hab_le) (by dsimp only [bHi]; linarith)))
  have hlim_g' : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
      Tendsto (fun k ↦ g' (π k s aStar).toReal) atTop (𝓝 (g' (πInf s aStar).toReal)) := by
    intro aStar haStar
    exact ((hψ.continuousOn_deriv_interior _ (hgt1_int aStar haStar)).continuousAt
      (isOpen_interior.mem_nhds (hgt1_int aStar haStar))).tendsto.comp (hlim s aStar)
  have hev_in : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
      ∃ T : ℕ, ∀ k ≥ T, |(π k s aStar).toReal - (πInf s aStar).toReal| ≤ ϱ := by
    intro aStar _
    obtain ⟨T, hT⟩ := ((hlim s aStar).eventually
      (Metric.closedBall_mem_nhds _ hϱ_pos)).exists_forall_of_atTop
    exact ⟨T, fun k hk ↦ by simpa only [Metric.mem_closedBall, Real.dist_eq] using hT k hk⟩
  choose T_in hT_in using hev_in
  have hev_c : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
      ∃ T : ℕ, ∀ k ≥ T, |g' (π k s aStar).toReal - g' (πInf s aStar).toReal| ≤ δ / 2 := by
    intro aStar haStar
    obtain ⟨T, hT⟩ := ((hlim_g' aStar haStar).eventually
      (Metric.closedBall_mem_nhds _ (half_pos hδ_pos))).exists_forall_of_atTop
    exact ⟨T, fun k hk ↦ by simpa only [Metric.mem_closedBall, Real.dist_eq] using hT k hk⟩
  choose T_c hT_c using hev_c
  let T_in_max : ℕ := (optActionSet P r hγ₀ hγ₁ s).attach.sup'
    (Finset.attach_nonempty_iff.mpr hopt_ne) fun x ↦ T_in x.1 x.2
  let T_c_max : ℕ := (optActionSet P r hγ₀ hγ₁ s).attach.sup'
    (Finset.attach_nonempty_iff.mpr hopt_ne) fun x ↦ T_c x.1 x.2
  let T₃ : ℕ := max T_in_max T_c_max
  have hT_in_all : ∀ k ≥ T₃, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
      |(π k s aStar).toReal - (πInf s aStar).toReal| ≤ ϱ := by
    intro k hk aStar haStar
    have hle1 := Finset.le_sup' (fun x : {x // x ∈ optActionSet P r hγ₀ hγ₁ s} ↦ T_in x.1 x.2)
      (Finset.mem_attach _ ⟨aStar, haStar⟩)
    exact hT_in aStar haStar k ((hle1.trans (le_max_left _ _)).trans hk)
  have hT_c_all : ∀ k ≥ T₃, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
      |g' (π k s aStar).toReal - g' (πInf s aStar).toReal| ≤ δ / 2 := by
    intro k hk aStar haStar
    have hle1 := Finset.le_sup' (fun x : {x // x ∈ optActionSet P r hγ₀ hγ₁ s} ↦ T_c x.1 x.2)
      (Finset.mem_attach _ ⟨aStar, haStar⟩)
    exact hT_c aStar haStar k ((hle1.trans (le_max_right _ _)).trans hk)
  have hπInf_Is : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s, (πInf s aStar).toReal ∈ Is :=
    fun aStar haStar ↦ ⟨by
      have := Finset.inf'_le (fun a ↦ (πInf s a).toReal) haStar
      dsimp only [aLo, mInf]; linarith, by
      have := Finset.le_sup' (fun a ↦ (πInf s a).toReal) haStar
      dsimp only [bHi, MInf]; linarith⟩
  have hπk_Is : ∀ k ≥ T₃, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s, (π k s aStar).toReal ∈ Is := by
    intro k hk aStar haStar
    have hdist := abs_le.mp (hT_in_all k hk aStar haStar)
    have h1 := Finset.inf'_le (fun a ↦ (πInf s a).toReal) haStar
    have h2 := Finset.le_sup' (fun a ↦ (πInf s a).toReal) haStar
    exact ⟨by dsimp only [aLo, mInf]; linarith, by dsimp only [bHi, MInf]; linarith⟩
  have hsum_inf : ∑ aStar ∈ optActionSet P r hγ₀ hγ₁ s, (πInf s aStar).toReal = 1 := by
    have hpart := (Finset.sum_add_sum_compl (optActionSet P r hγ₀ hγ₁ s)
      (fun a ↦ (πInf s a).toReal)).symm
    rw [PMF.sum_toReal_eq_one, Finset.sum_eq_zero (fun a ha ↦
      hsub0 s a (Finset.mem_compl.mp ha)), add_zero] at hpart
    exact hpart.symm
  refine ⟨U_s, hUs_pos, L_s, hLs_pos, T₃, fun k hk ↦ ?_⟩
  have hsum_shift : Summable (fun t : ℕ ↦ err (k + t)) := by
    have h1 : Summable (fun t : ℕ ↦ err (t + k)) := (summable_nat_add_iff k).mpr hsum_err
    have heq : (fun t : ℕ ↦ err (t + k)) = (fun t : ℕ ↦ err (k + t)) :=
      funext fun t ↦ by rw [add_comm t k]
    rwa [← heq]
  set S_k : ℝ := ∑' t : ℕ, err (k + t)
  have hSk_nn : 0 ≤ S_k := tsum_nonneg fun _ ↦ norm_nonneg _
  have hb_nn : 0 ≤ suboptProb P r hγ₀ hγ₁ (π k) s := suboptProb_nonneg P r hγ₀ hγ₁ (π k) s
  have hrhs_nn : 0 ≤ (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s +
      (2 * η * U_s / L_s ^ 2) * S_k := by positivity
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun a ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases ha : a ∈ optActionSet P r hγ₀ hγ₁ s
  · let d : A → ℕ → ℝ := fun aTilde j ↦
      policyActionVal P r hγ₀ hγ₁ (π j) s a - policyActionVal P r hγ₀ hγ₁ (π j) s aTilde
    have hd_bd : ∀ aTilde ∈ optActionSet P r hγ₀ hγ₁ s, ∀ j : ℕ, |d aTilde j| ≤ 2 * err j := by
      intro aTilde haTilde j
      have hbd1 := abs_policyActionVal_sub_le P r hγ₀ hγ₁ (π j) s a
      have hbd2 := abs_policyActionVal_sub_le P r hγ₀ hγ₁ (π j) s aTilde
      have hv1 := (mem_optActionSet_iff P r hγ₀ hγ₁).mp ha
      have hv2 := (mem_optActionSet_iff P r hγ₀ hγ₁).mp haTilde
      dsimp only [d]
      rw [show policyActionVal P r hγ₀ hγ₁ (π j) s a - policyActionVal P r hγ₀ hγ₁ (π j) s aTilde =
          (optActionVal P r hγ₀ hγ₁ s aTilde - policyActionVal P r hγ₀ hγ₁ (π j) s aTilde) -
          (optActionVal P r hγ₀ hγ₁ s a - policyActionVal P r hγ₀ hγ₁ (π j) s a) by linarith]
      exact (abs_sub _ _).trans (by linarith)
    have hd_sum : ∀ aTilde ∈ optActionSet P r hγ₀ hγ₁ s, Summable (fun t ↦ d aTilde (k + t)) := by
      intro aTilde haTilde
      have hs0 : Summable (fun t ↦ |d aTilde t|) :=
        Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hd_bd aTilde haTilde) (hsum_err.mul_left 2)
      have h1 : Summable (fun t ↦ d aTilde (t + k)) := (summable_nat_add_iff k).mpr hs0.of_abs
      have heq : (fun t ↦ d aTilde (t + k)) = (fun t ↦ d aTilde (k + t)) :=
        funext fun t ↦ by rw [add_comm t k]
      rwa [← heq]
    let e_k : A → ℝ := fun aTilde ↦ ∑' t : ℕ, d aTilde (k + t)
    have he_bd : ∀ aTilde ∈ optActionSet P r hγ₀ hγ₁ s, |e_k aTilde| ≤ 2 * S_k := by
      intro aTilde haTilde
      have hsum_abs : Summable (fun t ↦ ‖d aTilde (k + t)‖) := by
        simpa only [Real.norm_eq_abs] using (hd_sum aTilde haTilde).abs
      have htsum_norm := norm_tsum_le_tsum_norm hsum_abs
      rw [Real.norm_eq_abs] at htsum_norm
      have hle_tsum : ∑' t : ℕ, ‖d aTilde (k + t)‖ ≤ ∑' t : ℕ, 2 * err (k + t) :=
        hsum_abs.tsum_le_tsum
          (fun t ↦ by rw [Real.norm_eq_abs]; exact hd_bd aTilde haTilde (k + t))
          (hsum_shift.mul_left 2)
      calc |e_k aTilde| ≤ ∑' t : ℕ, ‖d aTilde (k + t)‖ := htsum_norm
        _ ≤ ∑' t : ℕ, 2 * err (k + t) := hle_tsum
        _ = 2 * S_k := tsum_mul_left
    have hstep_id : ∀ aTilde ∈ optActionSet P r hγ₀ hγ₁ s, ∀ j ≥ T₃,
        g' (π (j + 1) s a).toReal - g' (π (j + 1) s aTilde).toReal =
          (g' (π j s a).toReal - g' (π j s aTilde).toReal) + η * d aTilde j := by
      intro aTilde haTilde j hj
      obtain ⟨ν, lam, _, hlam_cs, hkkt⟩ := kkt_of_isPMDSeq hψ hπ₀ hseq j s
      have ha_pos : 0 < (π (j + 1) s a).toReal :=
        haLo_pos.trans_le (hπk_Is (j + 1) (by omega) a ha).1
      have haT_pos : 0 < (π (j + 1) s aTilde).toReal :=
        haLo_pos.trans_le (hπk_Is (j + 1) (by omega) aTilde haTilde).1
      have hl1 : lam a = 0 := (mul_eq_zero.mp (hlam_cs a)).resolve_left ha_pos.ne'
      have hl2 : lam aTilde = 0 := (mul_eq_zero.mp (hlam_cs aTilde)).resolve_left haT_pos.ne'
      have h1 := hkkt a
      have h2 := hkkt aTilde
      change g' (π (j + 1) s a).toReal =
        g' (π j s a).toReal + η * policyActionVal P r hγ₀ hγ₁ (π j) s a + lam a + ν at h1
      change g' (π (j + 1) s aTilde).toReal =
        g' (π j s aTilde).toReal + η * policyActionVal P r hγ₀ hγ₁ (π j) s aTilde +
          lam aTilde + ν at h2
      dsimp only [d]
      linarith
    have htele : ∀ aTilde ∈ optActionSet P r hγ₀ hγ₁ s, ∀ m : ℕ,
        g' (π (k + m) s a).toReal - g' (π (k + m) s aTilde).toReal =
          (g' (π k s a).toReal - g' (π k s aTilde).toReal) +
            η * ∑ t ∈ Finset.range m, d aTilde (k + t) := by
      intro aTilde haTilde m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← add_assoc, hstep_id aTilde haTilde (k + m) (by omega), ih,
          Finset.sum_range_succ, mul_add]
        ring
    let c_k : ℝ := g' (π k s a).toReal - g' (πInf s a).toReal
    have hg'_eq : ∀ aTilde ∈ optActionSet P r hγ₀ hγ₁ s,
        g' (π k s aTilde).toReal = g' (πInf s aTilde).toReal + c_k + η * e_k aTilde := by
      intro aTilde haTilde
      have hlhs : Tendsto (fun m : ℕ ↦
            g' (π (k + m) s a).toReal - g' (π (k + m) s aTilde).toReal)
          atTop (𝓝 (g' (πInf s a).toReal - g' (πInf s aTilde).toReal)) := by
        have h1 : Tendsto (fun m : ℕ ↦ g' (π (k + m) s a).toReal) atTop
            (𝓝 (g' (πInf s a).toReal)) :=
          ((hlim_g' a ha).comp (tendsto_add_atTop_nat k)).congr
            fun m ↦ by dsimp only [Function.comp_apply]; rw [add_comm m k]
        have h2 : Tendsto (fun m : ℕ ↦ g' (π (k + m) s aTilde).toReal) atTop
            (𝓝 (g' (πInf s aTilde).toReal)) :=
          ((hlim_g' aTilde haTilde).comp (tendsto_add_atTop_nat k)).congr
            fun m ↦ by dsimp only [Function.comp_apply]; rw [add_comm m k]
        exact h1.sub h2
      have hrhs : Tendsto (fun m : ℕ ↦
            (g' (π k s a).toReal - g' (π k s aTilde).toReal) +
              η * ∑ t ∈ Finset.range m, d aTilde (k + t))
          atTop (𝓝 ((g' (π k s a).toReal - g' (π k s aTilde).toReal) + η * e_k aTilde)) :=
        tendsto_const_nhds.add ((hd_sum aTilde haTilde).hasSum.tendsto_sum_nat.const_mul η)
      rw [show (fun m : ℕ ↦ g' (π (k + m) s a).toReal - g' (π (k + m) s aTilde).toReal) =
          fun m : ℕ ↦ (g' (π k s a).toReal - g' (π k s aTilde).toReal) +
            η * ∑ t ∈ Finset.range m, d aTilde (k + t) from funext (htele aTilde haTilde)]
        at hlhs
      have hlim_eq := tendsto_nhds_unique hlhs hrhs
      dsimp only [c_k]
      linarith
    have hck_bd : |c_k| ≤ δ / 2 := hT_c_all k hk a ha
    have hu_img : ∀ aHat ∈ optActionSet P r hγ₀ hγ₁ s,
        g' (πInf s aHat).toReal + c_k ∈ g' '' Is := by
      intro aHat haHat
      have h1 : g' mInf ≤ g' (πInf s aHat).toReal :=
        hmono_Is.monotoneOn hmInf_Is (hπInf_Is aHat haHat)
          (Finset.inf'_le (fun b ↦ (πInf s b).toReal) haHat)
      have h2 : g' (πInf s aHat).toReal ≤ g' MInf :=
        hmono_Is.monotoneOn (hπInf_Is aHat haHat) hMInf_Is
          (Finset.le_sup' (fun b ↦ (πInf s b).toReal) haHat)
      have hlo : g' aLo ≤ g' (πInf s aHat).toReal + c_k := by
        have := min_le_left (g' mInf - g' aLo) (g' bHi - g' MInf)
        linarith [(abs_le.mp hck_bd).1]
      have hhi : g' (πInf s aHat).toReal + c_k ≤ g' bHi := by
        have := min_le_right (g' mInf - g' aLo) (g' bHi - g' MInf)
        linarith [(abs_le.mp hck_bd).2]
      exact intermediate_value_Icc hab_le hcont_Is ⟨hlo, hhi⟩
    let u : A → ℝ := fun aHat ↦ strictMonoInv Is g' (g' (πInf s aHat).toReal + c_k)
    have hu_mem : ∀ aHat ∈ optActionSet P r hγ₀ hγ₁ s, u aHat ∈ Is :=
      fun aHat haHat ↦ strictMonoInv_mem (hu_img aHat haHat)
    have hu_eq : ∀ aHat ∈ optActionSet P r hγ₀ hγ₁ s, g' (u aHat) = g' (πInf s aHat).toReal + c_k :=
      fun aHat haHat ↦ apply_strictMonoInv (hu_img aHat haHat)
    let termI : ℝ := ∑ aHat ∈ optActionSet P r hγ₀ hγ₁ s, ((πInf s aHat).toReal - u aHat)
    let termII : ℝ := ∑ aTilde ∈ optActionSet P r hγ₀ hγ₁ s, (u aTilde - (π k s aTilde).toReal)
    have hb_eq : suboptProb P r hγ₀ hγ₁ (π k) s = termI + termII := by
      rw [suboptProb_eq_one_sub_sum_opt, ← hsum_inf, ← Finset.sum_sub_distrib]
      dsimp only [termI, termII]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have htermI_abs : |termI| =
        ∑ aHat ∈ optActionSet P r hγ₀ hγ₁ s, |(πInf s aHat).toReal - u aHat| := by
      rcases le_or_gt 0 c_k with hck0 | hck0
      · have hle : ∀ aHat ∈ optActionSet P r hγ₀ hγ₁ s, (πInf s aHat).toReal ≤ u aHat :=
          fun aHat haHat ↦ by
            rw [← hmono_Is.le_iff_le (hπInf_Is aHat haHat) (hu_mem aHat haHat), hu_eq aHat haHat]
            linarith
        have hnn : 0 ≤ -termI := by
          dsimp only [termI]
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_nonneg fun aHat haHat ↦ by linarith [hle aHat haHat]
        rw [← abs_neg, abs_of_nonneg hnn]
        dsimp only [termI]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun aHat haHat ↦ ?_
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle aHat haHat))]; ring
      · have hle : ∀ aHat ∈ optActionSet P r hγ₀ hγ₁ s, u aHat ≤ (πInf s aHat).toReal :=
          fun aHat haHat ↦ by
            rw [← hmono_Is.le_iff_le (hu_mem aHat haHat) (hπInf_Is aHat haHat), hu_eq aHat haHat]
            linarith
        rw [abs_of_nonneg (Finset.sum_nonneg fun aHat haHat ↦ sub_nonneg.mpr (hle aHat haHat))]
        exact Finset.sum_congr rfl fun aHat haHat ↦
          (abs_of_nonneg (sub_nonneg.mpr (hle aHat haHat))).symm
    have htermI_lb : ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) * (|c_k| / U_s) ≤ |termI| := by
      rw [htermI_abs]
      calc ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) * (|c_k| / U_s)
          = ∑ _aHat ∈ optActionSet P r hγ₀ hγ₁ s, (|c_k| / U_s) := by simp
        _ ≤ ∑ aHat ∈ optActionSet P r hγ₀ hγ₁ s, |(πInf s aHat).toReal - u aHat| := by
            refine Finset.sum_le_sum fun aHat haHat ↦ ?_
            have hlip := (hbilip _ (hπInf_Is aHat haHat) _ (hu_mem aHat haHat)).2
            dsimp only [g', g] at hu_eq
            rw [hu_eq aHat haHat,
              show deriv (fun z ↦ (ψ z).toReal) (πInf s aHat).toReal -
                (deriv (fun z ↦ (ψ z).toReal) (πInf s aHat).toReal + c_k) = -c_k by ring,
              abs_neg] at hlip
            exact (div_le_iff₀' hUs_pos).mpr hlip
    have htermII_ub : |termII| ≤
        ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) * ((2 * η / L_s) * S_k) := by
      calc |termII|
          ≤ ∑ aTilde ∈ optActionSet P r hγ₀ hγ₁ s, |u aTilde - (π k s aTilde).toReal| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _aTilde ∈ optActionSet P r hγ₀ hγ₁ s, (2 * η / L_s) * S_k := by
            refine Finset.sum_le_sum fun aTilde haTilde ↦ ?_
            have hlip := (hbilip _ (hu_mem aTilde haTilde) _ (hπk_Is k hk aTilde haTilde)).1
            dsimp only [g', g] at hu_eq hg'_eq
            rw [hu_eq aTilde haTilde, hg'_eq aTilde haTilde,
              show deriv (fun z ↦ (ψ z).toReal) (πInf s aTilde).toReal + c_k -
                (deriv (fun z ↦ (ψ z).toReal) (πInf s aTilde).toReal + c_k + η * e_k aTilde) =
                  -(η * e_k aTilde) by ring,
              abs_neg, abs_mul, abs_of_pos hη] at hlip
            have he2 : L_s * |u aTilde - (π k s aTilde).toReal| ≤ 2 * η * S_k :=
              hlip.trans
                ((mul_le_mul_of_nonneg_left (he_bd aTilde haTilde) hη.le).trans_eq (by ring))
            rw [show (2 * η / L_s) * S_k = (2 * η * S_k) / L_s by ring, le_div_iff₀ hLs_pos]
            linarith
        _ = ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) * ((2 * η / L_s) * S_k) := by simp
    have hcard_ge1 : (1 : ℝ) ≤ ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) := by
      exact_mod_cast hopt_ne.card_pos
    have hcard_pos : (0 : ℝ) < ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) := by linarith
    have hI_le : |termI| ≤ suboptProb P r hγ₀ hγ₁ (π k) s + |termII| := by
      rw [show termI = suboptProb P r hγ₀ hγ₁ (π k) s - termII by linarith [hb_eq]]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hb_nn])
    have hmul_le : ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) * (|c_k| / U_s) ≤
        ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) *
          (suboptProb P r hγ₀ hγ₁ (π k) s + (2 * η / L_s) * S_k) := by
      calc ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) * (|c_k| / U_s)
          ≤ |termI| := htermI_lb
        _ ≤ suboptProb P r hγ₀ hγ₁ (π k) s + |termII| := hI_le
        _ ≤ ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) * suboptProb P r hγ₀ hγ₁ (π k) s +
              ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) * ((2 * η / L_s) * S_k) :=
            add_le_add (le_mul_of_one_le_left hb_nn hcard_ge1) htermII_ub
        _ = ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) *
              (suboptProb P r hγ₀ hγ₁ (π k) s + (2 * η / L_s) * S_k) := by ring
    have hck_ub : |c_k| ≤ U_s * suboptProb P r hγ₀ hγ₁ (π k) s + (2 * η * U_s / L_s) * S_k := by
      have h1 := (div_le_iff₀ hUs_pos).mp (le_of_mul_le_mul_left hmul_le hcard_pos)
      calc |c_k| ≤ (suboptProb P r hγ₀ hγ₁ (π k) s + (2 * η / L_s) * S_k) * U_s := h1
        _ = U_s * suboptProb P r hγ₀ hγ₁ (π k) s + (2 * η * U_s / L_s) * S_k := by ring
    have hcoord : |(π k s a).toReal - (πInf s a).toReal| ≤ |c_k| / L_s :=
      (le_div_iff₀' hLs_pos).mpr (hbilip _ (hπk_Is k hk a ha) _ (hπInf_Is a ha)).1
    calc |(π k s a).toReal - (πInf s a).toReal|
        ≤ |c_k| / L_s := hcoord
      _ ≤ (U_s * suboptProb P r hγ₀ hγ₁ (π k) s + (2 * η * U_s / L_s) * S_k) / L_s :=
          div_le_div_of_nonneg_right hck_ub hLs_pos.le
      _ = (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s + (2 * η * U_s / L_s ^ 2) * S_k := by
          field_simp [hLs_pos.ne']
  · rw [hsub0 s a ha, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle_b := le_suboptProb_of_notMem P r hγ₀ hγ₁ (π k) ha
    have hratio : 1 ≤ U_s / L_s := (one_le_div hLs_pos).mpr hLs_le_Us
    have htail_nn : 0 ≤ (2 * η * U_s / L_s ^ 2) * S_k := by positivity
    calc (π k s a).toReal ≤ suboptProb P r hγ₀ hγ₁ (π k) s := hle_b
      _ ≤ (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s := le_mul_of_one_le_left hb_nn hratio
      _ ≤ (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s + (2 * η * U_s / L_s ^ 2) * S_k :=
          le_add_of_nonneg_right htail_nn

end SharedStatesGt1Rate

/-! ### Local Policy Convergence Rates for Case 2 -/

section Case2PolicyRate

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

private lemma case2_limit_props (hψ : IsAdmissiblePotential ψ) (h2 : IsCase2 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal)) :
    IsOptimalPolicy P r hγ₀ hγ₁ πInf ∧
      (∀ s : S, ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (πInf s a').toReal = 0) ∧
      (∀ s ∈ statesEq1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
        (πInf s aStar).toReal = 1) ∧
      (∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
        (πInf s aStar).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) := by
  obtain ⟨πLim, hopt, hlim', hsub0', heq1', hgt1'⟩ :=
    case2_policy_convergence hψ h2 hη hr hπ₀ hseq
  have heq : πInf = πLim := by
    ext s a
    have htoReal : (πInf s a).toReal = (πLim s a).toReal :=
      tendsto_nhds_unique (hlim s a) (hlim' s a)
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp htoReal
  subst heq
  exact ⟨hopt, hsub0', heq1', hgt1'⟩

private lemma norm_sub_piInf_le_suboptProb_of_statesEq1 {π πInf : S → PMF A} {s : S}
    (hsub0 : ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (πInf s a').toReal = 0)
    (heq1 : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s, (πInf s aStar).toReal = 1)
    (hs : s ∈ statesEq1 P r hγ₀ hγ₁) :
    ‖fun a ↦ (π s a).toReal - (πInf s a).toReal‖ ≤ suboptProb P r hγ₀ hγ₁ π s := by
  rw [mem_statesEq1_iff] at hs
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hs
  refine (pi_norm_le_iff_of_nonneg (suboptProb_nonneg P r hγ₀ hγ₁ π s)).mpr fun a ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases ha : a ∈ optActionSet P r hγ₀ hγ₁ s
  · have ha_eq : a = a₀ := by simpa [ha₀] using ha
    subst ha_eq
    have h1 : (πInf s a).toReal = 1 := heq1 a ha
    have hle1 : (π s a).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (π s) a)
    have hb_eq : suboptProb P r hγ₀ hγ₁ π s = 1 - (π s a).toReal := by
      rw [suboptProb_eq_one_sub_sum_opt, ha₀, Finset.sum_singleton]
    rw [h1, hb_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
  · rw [hsub0 a ha, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact le_suboptProb_of_notMem P r hγ₀ hγ₁ π ha

/-- Local policy convergence rate in Case 2 on $\mathcal{S}_{=1}$: for every
$\sigma \in (0, \Delta/2)$, there exist $T_1 \ge T(\sigma)$ and $C_1 \in \mathbb{R}$ such that
for all $k \ge T_1$ and $s \in \mathcal{S}_{=1}$,
$\|\pi_k(\cdot \mid s) - \pi_\infty(\cdot \mid s)\|_\infty \le b^{\pi_k}_s \le
|\mathcal{A}| \cdot \varphi^{-1}(k \eta (\Delta - 2\sigma) - C_1)$. -/
theorem case2_policy_convergence_rate_eq1 (hψ : IsAdmissiblePotential ψ) (h2 : IsCase2 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ T₁ : ℕ, ∃ C₁ : ℝ,
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₁ ∧
      (∀ k ≥ T₁, (k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁ ∈
        phiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₁, ∀ s ∈ statesEq1 P r hγ₀ hγ₁,
        ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤ suboptProb P r hγ₀ hγ₁ (π k) s ∧
        suboptProb P r hγ₀ hγ₁ (π k) s ≤
          (Fintype.card A : ℝ) *
            phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁)) ∧
      (∀ k ≥ T₁, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
        ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
          phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁)) := by
  obtain ⟨_, hsub0, heq1, _⟩ := case2_limit_props hψ h2 hη hr hπ₀ hseq hlim
  obtain ⟨T₁, _, C₁, _, hT₁, _, himg₁, hprob₁, hval₁, _, _⟩ :=
    case2_local_value_bounds hψ h2 hη hr hS hπ₀ hseq hσ
  refine ⟨T₁, C₁, hT₁, himg₁, fun k hk s hs ↦ ⟨?_, hprob₁ k hk s⟩, hval₁⟩
  exact norm_sub_piInf_le_suboptProb_of_statesEq1 (hsub0 s) (heq1 s hs) hs

/-- Local policy convergence rate in Case 2 on $\mathcal{S}_{>1}$: if $\psi$ is $C^2$ with
$\psi'' > 0$ on $\mathrm{int}(\mathrm{dom}\,\psi)$, then for every $s \in \mathcal{S}_{>1}$,
there exist $U_s, L_s > 0$ and $T_3 \in \mathbb{N}$ such that for all $k \ge T_3$,
$\|\pi_k(\cdot \mid s) - \pi_\infty(\cdot \mid s)\|_\infty \le
\frac{U_s}{L_s} b^{\pi_k}_s + \frac{2\eta U_s}{L_s^2} \sum_{t=k}^\infty
\|V^* - V^{\pi_t}\|_\infty$. -/
theorem case2_policy_convergence_rate_gt1 (hψ : IsAdmissiblePotential ψ) (h2 : IsCase2 ψ)
    (hc2 : ContDiffOn ℝ 2 (fun z ↦ (ψ z).toReal) (interior {x : ℝ | ψ x ≠ ⊤}))
    (hpos2 : ∀ x ∈ interior {x : ℝ | ψ x ≠ ⊤},
      0 < deriv (deriv (fun z ↦ (ψ z).toReal)) x)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    {s : S} (hs : s ∈ statesGt1 P r hγ₀ hγ₁) :
    ∃ U_s > 0, ∃ L_s > 0, ∃ T₃ : ℕ, ∀ k ≥ T₃,
      ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
        (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s +
          (2 * η * U_s / L_s ^ 2) *
            ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ := by
  have hsum := case2_summable_value_error hψ h2 hη hr hπ₀ hseq
  obtain ⟨_, hsub0, _, hgt1⟩ := case2_limit_props hψ h2 hη hr hπ₀ hseq hlim
  have hgt1_pos : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s, 0 < (πInf s aStar).toReal :=
    fun aStar haStar ↦ zero_lt_of_notMem_interior hψ h2.1 (hgt1 s hs aStar haStar)
  exact policy_rate_statesGt1_of_pos_mem_interior hψ hc2 hpos2 hη hπ₀ hseq hsum hlim hsub0 hs
    hgt1_pos (hgt1 s hs)

/-- Combined local policy convergence rate in Case 2 across both $\mathcal{S}_{=1}$ and
$\mathcal{S}_{>1}$, sharing the local threshold $(T_1, C_1)$ with $T_1 \le T_3$ on
$\mathcal{S}_{>1}$. -/
theorem case2_policy_convergence_rate (hψ : IsAdmissiblePotential ψ) (h2 : IsCase2 ψ)
    (hc2 : ContDiffOn ℝ 2 (fun z ↦ (ψ z).toReal) (interior {x : ℝ | ψ x ≠ ⊤}))
    (hpos2 : ∀ x ∈ interior {x : ℝ | ψ x ≠ ⊤},
      0 < deriv (deriv (fun z ↦ (ψ z).toReal)) x)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ T₁ : ℕ, ∃ C₁ : ℝ,
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₁ ∧
      (∀ k ≥ T₁, (k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁ ∈
        phiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₁, ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
        (Fintype.card A : ℝ) *
          phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁)) ∧
      (∀ k ≥ T₁, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
        ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
          phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁)) ∧
      (∀ k ≥ T₁, ∀ s ∈ statesEq1 P r hγ₀ hγ₁,
        ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤ suboptProb P r hγ₀ hγ₁ (π k) s ∧
        suboptProb P r hγ₀ hγ₁ (π k) s ≤
          (Fintype.card A : ℝ) *
            phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁)) ∧
      (∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∃ U_s > 0, ∃ L_s > 0, ∃ T₃ : ℕ, T₁ ≤ T₃ ∧ ∀ k ≥ T₃,
        ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
          (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s +
            (2 * η * U_s / L_s ^ 2) *
              ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖) := by
  obtain ⟨_, hsub0, heq1, _⟩ := case2_limit_props hψ h2 hη hr hπ₀ hseq hlim
  obtain ⟨T₁, _, C₁, _, hT₁, _, himg₁, hprob₁, hval₁, _, _⟩ :=
    case2_local_value_bounds hψ h2 hη hr hS hπ₀ hseq hσ
  refine ⟨T₁, C₁, hT₁, himg₁, hprob₁, hval₁, ?_, ?_⟩
  · intro k hk s hs
    exact ⟨norm_sub_piInf_le_suboptProb_of_statesEq1 (hsub0 s) (heq1 s hs) hs, hprob₁ k hk s⟩
  · intro s hs
    obtain ⟨U_s, hUs, L_s, hLs, T₃', hT₃'⟩ :=
      case2_policy_convergence_rate_gt1 hψ h2 hc2 hpos2 hη hr hπ₀ hseq hlim hs
    exact ⟨U_s, hUs, L_s, hLs, max T₁ T₃', le_max_left _ _,
      fun k hk ↦ hT₃' k ((le_max_right T₁ T₃').trans hk)⟩

end Case2PolicyRate

end Papers.arxiv_2607_11626
