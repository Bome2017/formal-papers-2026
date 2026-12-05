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

public import Papers.arxiv_2607_11626.Case2

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Case 4 Local Bounds, Policy Convergence, and Convergence Rates

Sections 3.4 and 4.9–4.10 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent
Methods*, `arXiv:2607.11626v1`): local two-sided value-error and suboptimal-probability bounds
(`case4_local_suboptProb_upper`, `case4_local_value_bounds`), summability of value errors and
asymptotic policy convergence (`case4_summable_value_error`, `case4_policy_convergence`), and the
state-dependent local policy convergence rates (`case4_policy_convergence_rate_eq1`,
`case4_policy_convergence_rate_gt1`, `case4_policy_convergence_rate`).

## Main declarations

- `case4_local_suboptProb_upper`, `case4_local_value_bounds`: local $\varphi^{-1} + \chi^{-1}$
  upper bounds and $\varphi^{-1}$ lower bound holding directly from $T(\sigma)$.
- `case4_summable_value_error`, `case4_policy_convergence`: summability of value errors and
  convergence to a limiting optimal policy with interior optimal support on $\mathcal{S}_{>1}$.
- `case4_policy_convergence_rate_eq1`, `case4_policy_convergence_rate_gt1`,
  `case4_policy_convergence_rate`: local policy convergence rates on $\mathcal{S}_{=1}$ and
  $\mathcal{S}_{>1}$.

## Source correspondence

- `main.tex`:
  - `\label{thm:case-4-local-convergence}` (lines 834–841, 1603–1660):
    `case4_local_suboptProb_upper`, `case4_local_value_bounds`.
  - `\label{thm:case-4-policy-convergence}` (lines 847–853, 1662–1681):
    `case4_summable_value_error`, `case4_policy_convergence`.
  - `\label{thm:case-4-policy-convergence-rate}` (lines 857–879):
    `case4_policy_convergence_rate_eq1`, `case4_policy_convergence_rate_gt1`,
    `case4_policy_convergence_rate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2607_11626

/-! ### Local Value Error Bounds for Case 4 -/

section Case4LocalBounds

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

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

/-- Local upper bound on suboptimal action probabilities in Case 4: for every
$\sigma \in (0, \Delta/2)$, there exists $C_1 \in \mathbb{R}$ such that for all $k \ge T(\sigma)$
and all $s \in \mathcal{S}$, $b^{\pi_k}_s \le |\mathcal{A}| \cdot \bigl(
\varphi^{-1}(\frac{1}{2}(k \eta (\Delta - 2\sigma) + C_1)) +
\chi^{-1}(\frac{1}{2}(k \eta (\Delta - 2\sigma) + C_1))\bigr)$. -/
theorem case4_local_suboptProb_upper (hψ : IsAdmissiblePotential ψ) (h4 : IsCase4 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ C₁ : ℝ,
      ∀ k ≥ localEntranceTime P r hγ₀ hγ₁ π σ
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1),
        ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
          (Fintype.card A : ℝ) *
            (phiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)) +
            chiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁))) := by
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  set Δ := suboptGap P r hγ₀ hγ₁ hS
  have hex := exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1
  set Tσ := localEntranceTime P r hγ₀ hγ₁ π σ hex
  let Cs : S → ℝ := fun s ↦
    scoreGapAt P r hγ₀ hγ₁ ψ π Tσ s - η * (Δ - 2 * σ) * (Tσ : ℝ)
  let C₁ : ℝ := (nontrivialStates P r hγ₀ hγ₁).inf' hS Cs
  refine ⟨C₁, fun k hk s ↦ ?_⟩
  set y : ℝ := (1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁)
  have hy_phi : y ∈ phiFun ψ '' Set.Ioo (0 : ℝ) 1 := mem_image_phiFun_of_case4 hψ h4 y
  have hy_chi : y ∈ chiFun ψ '' Set.Ioo (0 : ℝ) 1 := mem_image_chiFun_of_case4 hψ h4 y
  have hphi_pos : 0 < phiInv ψ y := (phiInv_mem_Ioo hy_phi).1
  have hchi_pos : 0 < chiInv ψ y := (chiInv_mem_Ioo hy_chi).1
  by_cases hs : s ∈ nontrivialStates P r hγ₀ hγ₁
  · have hC₁_le : C₁ ≤ Cs s := Finset.inf'_le Cs hs
    have hgap_k := scoreGapAt_ge_linear hψ h4.1 hη hS hπ₀ hseq hσ.1.le hex hs hk
    have hscore_eq := scoreGapAt_eq_of_mem P r hγ₀ hγ₁ ψ π k hs
    have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s
    have hsub_ne := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs
    have h2y_le : 2 * y ≤
        (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun aStar ↦ g' (π k s aStar).toReal) -
        (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne (fun a' ↦ g' (π k s a').toReal) := by
      dsimp only [y, Cs] at hC₁_le ⊢
      rw [hscore_eq] at hgap_k
      linarith
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    by_cases hopt_ge :
        y ≤ (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun aStar ↦ g' (π k s aStar).toReal)
    · obtain ⟨aStar, haStar⟩ := optActionSet_nonempty P r hγ₀ hγ₁ s
      have hb_pos : 0 < suboptProb P r hγ₀ hγ₁ (π k) s := by
        obtain ⟨a', ha'⟩ := hsub_ne
        rw [mem_suboptActionSet_iff] at ha'
        exact (suboptProb_pos_iff P r hγ₀ hγ₁ (π k) s).mpr
          ⟨a', ha', pos_of_isPMDSeq_notMem_interior hψ h4.1 hπ₀ hseq k s a'⟩
      have haStar_le_sum : (π k s aStar).toReal ≤ 1 - suboptProb P r hγ₀ hγ₁ (π k) s := by
        rw [suboptProb_eq_one_sub_sum_opt]
        have hle := Finset.single_le_sum (f := fun a ↦ (π k s a).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) haStar
        linarith
      have hb_lt1 : suboptProb P r hγ₀ hγ₁ (π k) s < 1 := by
        have hpos := pos_of_isPMDSeq_notMem_interior hψ h4.1 hπ₀ hseq k s aStar
        linarith
      have h1mb_int : 1 - suboptProb P r hγ₀ hγ₁ (π k) s ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
        hψ.Ioo_subset_interior_dom ⟨by linarith, by linarith⟩
      have hchi_le : y ≤ chiFun ψ (suboptProb P r hγ₀ hγ₁ (π k) s) := by
        rw [chiFun_def]
        exact hopt_ge.trans ((Finset.inf'_le (fun b ↦ g' (π k s b).toReal) haStar).trans
          (deriv_le_deriv_of_mem_interior hψ (hseq.mem_interior hψ hπ₀ k s aStar)
            h1mb_int haStar_le_sum))
      have hb_le_chi : suboptProb P r hγ₀ hγ₁ (π k) s ≤ chiInv ψ y :=
        (le_chiInv_iff hψ ⟨hb_pos, hb_lt1⟩ hy_chi).mpr hchi_le
      calc suboptProb P r hγ₀ hγ₁ (π k) s
          ≤ chiInv ψ y := hb_le_chi
        _ ≤ phiInv ψ y + chiInv ψ y := le_add_of_nonneg_left hphi_pos.le
        _ ≤ (Fintype.card A : ℝ) * (phiInv ψ y + chiInv ψ y) :=
            le_mul_of_one_le_left (by linarith) hcard_ge1
    · have hsub_le : (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne
          (fun a' ↦ g' (π k s a').toReal) ≤ -y := by linarith
      have ha'_le : ∀ a' ∈ suboptActionSet P r hγ₀ hγ₁ s, (π k s a').toReal ≤ phiInv ψ y := by
        intro a' ha'
        have hle_sup := Finset.le_sup' (fun b ↦ g' (π k s b).toReal) ha'
        have hphi_le : y ≤ phiFun ψ (π k s a').toReal := by
          rw [phiFun_def]
          change y ≤ -g' (π k s a').toReal
          linarith
        exact (le_phiInv_iff hψ ⟨pos_of_isPMDSeq_notMem_interior hψ h4.1 hπ₀ hseq k s a',
          lt_one_of_isPMDSeq_notMem_interior hψ h4.2 hπ₀ hseq k s a'⟩ hy_phi).mpr hphi_le
      calc suboptProb P r hγ₀ hγ₁ (π k) s
          = ∑ a' ∈ suboptActionSet P r hγ₀ hγ₁ s, (π k s a').toReal := rfl
        _ ≤ ∑ _a' ∈ suboptActionSet P r hγ₀ hγ₁ s, phiInv ψ y :=
            Finset.sum_le_sum fun a' ha' ↦ ha'_le a' ha'
        _ = ((suboptActionSet P r hγ₀ hγ₁ s).card : ℝ) * phiInv ψ y := by simp
        _ ≤ (Fintype.card A : ℝ) * phiInv ψ y := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (suboptActionSet P r hγ₀ hγ₁ s).card_le_univ) hphi_pos.le
        _ ≤ (Fintype.card A : ℝ) * (phiInv ψ y + chiInv ψ y) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hchi_pos.le) (Nat.cast_nonneg _)
  · rw [suboptProb_eq_zero_of_notMem_nontrivialStates P r hγ₀ hγ₁ (π k) hs]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

private lemma case4_local_value_lower (hψ : IsAdmissiblePotential ψ) (h4 : IsCase4 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ C₂ : ℝ,
      ∀ k ≥ localEntranceTime P r hγ₀ hγ₁ π σ
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1),
        suboptGap P r hγ₀ hγ₁ hS *
          phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ) + C₂) ≤
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  set Δ := suboptGap P r hγ₀ hγ₁ hS
  have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
  have hex := exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1
  set Tσ := localEntranceTime P r hγ₀ hγ₁ π σ hex
  obtain ⟨s₀, _, a₀', ha₀', hgap_eq⟩ := exists_subopt_eq_suboptGap P r hγ₀ hγ₁ hS
  let x₀ : ℝ := 1 / (2 * (Fintype.card A : ℝ))
  have hcard_ge : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by
    exact_mod_cast two_le_card_of_nontrivialStates P r hγ₀ hγ₁ hS
  have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by dsimp only [x₀]; rw [div_lt_one (by positivity)]; linarith⟩
  have hx₀_int : x₀ ∈ interior {x : ℝ | ψ x ≠ ⊤} := hψ.Ioo_subset_interior_dom hx₀_Ioo
  let C₂ : ℝ := scoreGapAction P r hγ₀ hγ₁ ψ π Tσ s₀ a₀' - η * (Δ + 2 * σ) * (Tσ : ℝ) - g' x₀
  refine ⟨C₂, fun k hk ↦ ?_⟩
  have hnorm_le_σ : ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ :=
    norm_optValue_sub_le_of_localEntranceTime P r hγ₀ hγ₁ hψ hη hπ₀ hseq hσ.1.le hex hk
  have hval_ge : Δ * suboptProb P r hγ₀ hγ₁ (π k) s₀ ≤
      ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
    refine (suboptGap_mul_suboptProb_le_optValue_sub P r hγ₀ hγ₁ hS (π k) s₀).trans ?_
    have hs := norm_le_pi_norm (optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)) s₀
    rw [Pi.sub_apply, Real.norm_eq_abs] at hs
    exact (le_abs_self _).trans hs
  have hb_lt_half : suboptProb P r hγ₀ hγ₁ (π k) s₀ < 1 / 2 :=
    ((le_div_iff₀' hΔ).mpr (hval_ge.trans hnorm_le_σ)).trans_lt
      ((div_lt_iff₀ hΔ).mpr (by linarith [hσ.2]))
  have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s₀
  obtain ⟨aMax, haMax_mem, haMax_eq⟩ := Finset.exists_mem_eq_sup' hopt_ne
    (fun a ↦ (π k s₀ a).toReal)
  have hx₀_le_max : x₀ ≤ (π k s₀ aMax).toReal := by
    have hsum_ge : 1 / 2 < ∑ a ∈ optActionSet P r hγ₀ hγ₁ s₀, (π k s₀ a).toReal := by
      rw [suboptProb_eq_one_sub_sum_opt] at hb_lt_half; linarith
    have hsum_le : ∑ a ∈ optActionSet P r hγ₀ hγ₁ s₀, (π k s₀ a).toReal ≤
        (Fintype.card A : ℝ) * (π k s₀ aMax).toReal := by
      calc ∑ a ∈ optActionSet P r hγ₀ hγ₁ s₀, (π k s₀ a).toReal
          ≤ ∑ _a ∈ optActionSet P r hγ₀ hγ₁ s₀, (π k s₀ aMax).toReal :=
            Finset.sum_le_sum fun a ha ↦
              haMax_eq ▸ Finset.le_sup' (fun b ↦ (π k s₀ b).toReal) ha
        _ = ((optActionSet P r hγ₀ hγ₁ s₀).card : ℝ) * (π k s₀ aMax).toReal := by simp
        _ ≤ (Fintype.card A : ℝ) * (π k s₀ aMax).toReal := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (optActionSet P r hγ₀ hγ₁ s₀).card_le_univ) ENNReal.toReal_nonneg
    dsimp only [x₀]
    rw [div_le_iff₀' (by positivity)]
    linarith
  have hg'_le_sup : g' x₀ ≤ (optActionSet P r hγ₀ hγ₁ s₀).sup' hopt_ne
      (fun aStar ↦ g' (π k s₀ aStar).toReal) :=
    (deriv_le_deriv_of_mem_interior hψ hx₀_int (hseq.mem_interior hψ hπ₀ k s₀ aMax)
      hx₀_le_max).trans (Finset.le_sup' (fun a ↦ g' (π k s₀ a).toReal) haMax_mem)
  have hb_pos : 0 < suboptProb P r hγ₀ hγ₁ (π k) s₀ :=
    (pos_of_isPMDSeq_notMem_interior hψ h4.1 hπ₀ hseq k s₀ a₀').trans_le
      (le_suboptProb_of_notMem P r hγ₀ hγ₁ (π k) ha₀')
  have hb_Ioo : suboptProb P r hγ₀ hγ₁ (π k) s₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hb_pos, hb_lt_half.trans (by norm_num)⟩
  have hb_int : suboptProb P r hγ₀ hγ₁ (π k) s₀ ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
    hψ.Ioo_subset_interior_dom hb_Ioo
  have hg'_a0'_le_b : g' (π k s₀ a₀').toReal ≤ g' (suboptProb P r hγ₀ hγ₁ (π k) s₀) :=
    deriv_le_deriv_of_mem_interior hψ (hseq.mem_interior hψ hπ₀ k s₀ a₀') hb_int
      (le_suboptProb_of_notMem P r hγ₀ hγ₁ (π k) ha₀')
  have hact_le := scoreGapAction_le_linear hψ h4.1 hη hS hπ₀ hseq hσ.1.le hex hgap_eq hk
  have hphi_le : phiFun ψ (suboptProb P r hγ₀ hγ₁ (π k) s₀) ≤
      (k : ℝ) * η * (Δ + 2 * σ) + C₂ := by
    rw [phiFun_def]
    change -g' (suboptProb P r hγ₀ hγ₁ (π k) s₀) ≤ (k : ℝ) * η * (Δ + 2 * σ) + C₂
    rw [scoreGapAction_def] at hact_le
    dsimp only [C₂]
    linarith
  have hymem := mem_image_phiFun_of_case4 hψ h4 ((k : ℝ) * η * (Δ + 2 * σ) + C₂)
  have hphiInv_le := (phiInv_le_iff hψ hb_Ioo hymem).mpr hphi_le
  exact (mul_le_mul_of_nonneg_left hphiInv_le hΔ.le).trans hval_ge

/-- Local two-sided value-error bounds in Case 4: for every $\sigma \in (0, \Delta/2)$, there exist
constants $C_1, C_2 \in \mathbb{R}$ such that for all $k \ge T(\sigma)$,
$\|V^* - V^{\pi_k}\|_\infty$ is bounded above by $\frac{|\mathcal{A}|}{(1-\gamma)^2} \bigl(
\varphi^{-1}(\frac{1}{2}(k \eta (\Delta - 2\sigma) + C_1)) +
\chi^{-1}(\frac{1}{2}(k \eta (\Delta - 2\sigma) + C_1))\bigr)$ and below by
$\Delta \, \varphi^{-1}(k \eta (\Delta + 2\sigma) + C_2)$. -/
theorem case4_local_value_bounds (hψ : IsAdmissiblePotential ψ) (h4 : IsCase4 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ C₁ C₂ : ℝ,
      (∀ k ≥ localEntranceTime P r hγ₀ hγ₁ π σ
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1),
        ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
          (Fintype.card A : ℝ) *
            (phiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)) +
            chiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)))) ∧
      (∀ k ≥ localEntranceTime P r hγ₀ hγ₁ π σ
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1),
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
          ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
            (phiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)) +
            chiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)))) ∧
      (∀ k ≥ localEntranceTime P r hγ₀ hγ₁ π σ
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1),
        suboptGap P r hγ₀ hγ₁ hS *
          phiInv ψ ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ) + C₂) ≤
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  obtain ⟨C₁, hprob₁⟩ := case4_local_suboptProb_upper hψ h4 hη hr hS hπ₀ hseq hσ
  obtain ⟨C₂, hlow₂⟩ := case4_local_value_lower hψ h4 hη hr hS hπ₀ hseq hσ
  refine ⟨C₁, C₂, hprob₁, fun k hk ↦ ?_, hlow₂⟩
  set y : ℝ := (1 / 2 : ℝ) * ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)
  have hphi_nn : 0 ≤ phiInv ψ y := (phiInv_mem_Ioo (mem_image_phiFun_of_case4 hψ h4 y)).1.le
  have hchi_nn : 0 ≤ chiInv ψ y := (chiInv_mem_Ioo (mem_image_chiFun_of_case4 hψ h4 y)).1.le
  have hnn : 0 ≤ (Fintype.card A : ℝ) * (phiInv ψ y + chiInv ψ y) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hphi_nn hchi_nn)
  have hbd := norm_optValue_sub_le_of_suboptProb_le hr (π k) hnn (hprob₁ k hk)
  rwa [mul_div_right_comm] at hbd

end Case4LocalBounds

/-! ### Value-Error Summability and Policy Convergence for Case 4 -/

section Case4PolicyConvergence

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

/-- In Case 4, the sequence of value errors $\sum_{k=0}^\infty \|V^* - V^{\pi_k}\|_\infty$ is
summable (without requiring $\tilde{\mathcal{S}}$ to be nonempty). -/
theorem case4_summable_value_error (hψ : IsAdmissiblePotential ψ) (h4 : IsCase4 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) :
    Summable (fun k : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  by_cases hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty
  · set Δ := suboptGap P r hγ₀ hγ₁ hS
    have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
    have hσ : Δ / 4 ∈ Set.Ioo (0 : ℝ) (Δ / 2) := ⟨by positivity, by linarith⟩
    obtain ⟨C₁, _, _, hub, _⟩ := case4_local_value_bounds hψ h4 hη hr hS hπ₀ hseq hσ
    have hex := exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1
    set Tσ := localEntranceTime P r hγ₀ hγ₁ π (Δ / 4) hex
    have hc₁ : 0 < η * (Δ / 4) := mul_pos hη (by positivity)
    set c₀ : ℝ := (Tσ : ℝ) * η * (Δ / 4) + C₁ / 2
    have hphi_sum := summable_phiInv_linear hψ h4.1 c₀ hc₁
    have hchi_sum := summable_chiInv_linear hψ h4.2 c₀ hc₁
    have heq_arg (k : ℕ) :
        c₀ + (η * (Δ / 4)) * (k : ℝ) =
          (1 / 2 : ℝ) * (((k + Tσ : ℕ) : ℝ) * η * (Δ - 2 * (Δ / 4)) + C₁) := by
      dsimp only [c₀]; push_cast; ring
    have hsum_inv : Summable (fun k : ℕ ↦
        phiInv ψ ((1 / 2 : ℝ) * (((k + Tσ : ℕ) : ℝ) * η * (Δ - 2 * (Δ / 4)) + C₁)) +
        chiInv ψ ((1 / 2 : ℝ) * (((k + Tσ : ℕ) : ℝ) * η * (Δ - 2 * (Δ / 4)) + C₁))) := by
      simpa only [heq_arg] using hphi_sum.add hchi_sum
    have hmaj : Summable (fun k : ℕ ↦ ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
        (phiInv ψ ((1 / 2 : ℝ) * (((k + Tσ : ℕ) : ℝ) * η * (Δ - 2 * (Δ / 4)) + C₁)) +
        chiInv ψ ((1 / 2 : ℝ) * (((k + Tσ : ℕ) : ℝ) * η * (Δ - 2 * (Δ / 4)) + C₁)))) :=
      hsum_inv.mul_left _
    have hshift : Summable (fun k : ℕ ↦
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + Tσ))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ hub (k + Tσ) (Nat.le_add_left Tσ k)) hmaj
    exact (summable_nat_add_iff Tσ).mp hshift
  · obtain ⟨hopt, hstat⟩ := isOptimalPolicy_and_eq_of_forall_suboptProb_eq_zero hψ hη.le hπ₀ hseq
      (k := 0) (fun s hs ↦ (hS ⟨s, hs⟩).elim)
    have hzero : (fun k : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) =
        fun _ ↦ 0 := by
      ext k
      rw [hstat k (Nat.zero_le k), (isOptimalPolicy_iff P r hγ₀ hγ₁).mp hopt, sub_self, norm_zero]
    rw [hzero]
    exact summable_zero

/-- In Case 4, the policy sequence converges to an optimal policy $\pi_\infty \in \Pi^*$ satisfying
zero suboptimal mass, uniqueness on $\mathcal{S}_{=1}$, and interior support on
$\mathcal{S}_{>1}$. -/
theorem case4_policy_convergence (hψ : IsAdmissiblePotential ψ) (h4 : IsCase4 ψ)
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
    (case4_summable_value_error hψ h4 hη hr hπ₀ hseq)

end Case4PolicyConvergence

/-! ### Local Policy Convergence Rates for Case 4 -/

section Case4PolicyRate

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

private lemma case4_limit_props (hψ : IsAdmissiblePotential ψ) (h4 : IsCase4 ψ)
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
    case4_policy_convergence hψ h4 hη hr hπ₀ hseq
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

/-- Local policy convergence rate in Case 4 on $\mathcal{S}_{=1}$: for every
$\sigma \in (0, \Delta/2)$, there exists $C_1 \in \mathbb{R}$ such that for all
$k \ge T(\sigma)$ and $s \in \mathcal{S}_{=1}$,
$\|\pi_k(\cdot \mid s) - \pi_\infty(\cdot \mid s)\|_\infty \le b^{\pi_k}_s \le
|\mathcal{A}| \cdot \bigl(\varphi^{-1}(\frac{1}{2}(k \eta (\Delta - 2\sigma) + C_1)) +
\chi^{-1}(\frac{1}{2}(k \eta (\Delta - 2\sigma) + C_1))\bigr)$. -/
theorem case4_policy_convergence_rate_eq1 (hψ : IsAdmissiblePotential ψ) (h4 : IsCase4 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ C₁ : ℝ,
      (∀ k ≥ localEntranceTime P r hγ₀ hγ₁ π σ
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1),
        ∀ s ∈ statesEq1 P r hγ₀ hγ₁,
          ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤ suboptProb P r hγ₀ hγ₁ (π k) s ∧
          suboptProb P r hγ₀ hγ₁ (π k) s ≤
            (Fintype.card A : ℝ) *
              (phiInv ψ ((1 / 2 : ℝ) *
                ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)) +
              chiInv ψ ((1 / 2 : ℝ) *
                ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)))) ∧
      (∀ k ≥ localEntranceTime P r hγ₀ hγ₁ π σ
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1),
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
          ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
            (phiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)) +
            chiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)))) := by
  obtain ⟨_, hsub0, heq1, _⟩ := case4_limit_props hψ h4 hη hr hπ₀ hseq hlim
  obtain ⟨C₁, _, hprob₁, hval₁, _⟩ := case4_local_value_bounds hψ h4 hη hr hS hπ₀ hseq hσ
  refine ⟨C₁, fun k hk s hs ↦ ⟨?_, hprob₁ k hk s⟩, hval₁⟩
  exact norm_sub_piInf_le_suboptProb_of_statesEq1 (hsub0 s) (heq1 s hs) hs

/-- Local policy convergence rate in Case 4 on $\mathcal{S}_{>1}$: if $\psi$ is $C^2$ with
$\psi'' > 0$ on $\mathrm{int}(\mathrm{dom}\,\psi)$, then for every $s \in \mathcal{S}_{>1}$,
there exist $U_s, L_s > 0$ and $T_3 \in \mathbb{N}$ such that for all $k \ge T_3$,
$\|\pi_k(\cdot \mid s) - \pi_\infty(\cdot \mid s)\|_\infty \le
\frac{U_s}{L_s} b^{\pi_k}_s + \frac{2\eta U_s}{L_s^2} \sum_{t=k}^\infty
\|V^* - V^{\pi_t}\|_\infty$. -/
theorem case4_policy_convergence_rate_gt1 (hψ : IsAdmissiblePotential ψ) (h4 : IsCase4 ψ)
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
  have hsum := case4_summable_value_error hψ h4 hη hr hπ₀ hseq
  obtain ⟨_, hsub0, _, hgt1⟩ := case4_limit_props hψ h4 hη hr hπ₀ hseq hlim
  have hgt1_pos : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s, 0 < (πInf s aStar).toReal :=
    fun aStar haStar ↦ zero_lt_of_notMem_interior hψ h4.1 (hgt1 s hs aStar haStar)
  exact policy_rate_statesGt1_of_pos_mem_interior hψ hc2 hpos2 hη hπ₀ hseq hsum hlim hsub0 hs
    hgt1_pos (hgt1 s hs)

/-- Combined local policy convergence rate in Case 4 across both $\mathcal{S}_{=1}$ and
$\mathcal{S}_{>1}$, sharing the local constant $C_1$ from $T(\sigma)$ with $T(\sigma) \le T_3$
on $\mathcal{S}_{>1}$. -/
theorem case4_policy_convergence_rate (hψ : IsAdmissiblePotential ψ) (h4 : IsCase4 ψ)
    (hc2 : ContDiffOn ℝ 2 (fun z ↦ (ψ z).toReal) (interior {x : ℝ | ψ x ≠ ⊤}))
    (hpos2 : ∀ x ∈ interior {x : ℝ | ψ x ≠ ⊤},
      0 < deriv (deriv (fun z ↦ (ψ z).toReal)) x)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ C₁ : ℝ,
      (∀ k ≥ localEntranceTime P r hγ₀ hγ₁ π σ
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1),
        ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
          (Fintype.card A : ℝ) *
            (phiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)) +
            chiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)))) ∧
      (∀ k ≥ localEntranceTime P r hγ₀ hγ₁ π σ
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1),
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
          ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
            (phiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)) +
            chiInv ψ ((1 / 2 : ℝ) *
              ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)))) ∧
      (∀ k ≥ localEntranceTime P r hγ₀ hγ₁ π σ
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1),
        ∀ s ∈ statesEq1 P r hγ₀ hγ₁,
          ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤ suboptProb P r hγ₀ hγ₁ (π k) s ∧
          suboptProb P r hγ₀ hγ₁ (π k) s ≤
            (Fintype.card A : ℝ) *
              (phiInv ψ ((1 / 2 : ℝ) *
                ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)) +
              chiInv ψ ((1 / 2 : ℝ) *
                ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) + C₁)))) ∧
      (∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∃ U_s > 0, ∃ L_s > 0, ∃ T₃ : ℕ,
        localEntranceTime P r hγ₀ hγ₁ π σ
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₃ ∧
        ∀ k ≥ T₃,
          ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
            (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s +
              (2 * η * U_s / L_s ^ 2) *
                ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖) := by
  obtain ⟨_, hsub0, heq1, _⟩ := case4_limit_props hψ h4 hη hr hπ₀ hseq hlim
  obtain ⟨C₁, _, hprob₁, hval₁, _⟩ := case4_local_value_bounds hψ h4 hη hr hS hπ₀ hseq hσ
  set Tσ := localEntranceTime P r hγ₀ hγ₁ π σ
    (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1)
  refine ⟨C₁, hprob₁, hval₁, ?_, ?_⟩
  · intro k hk s hs
    exact ⟨norm_sub_piInf_le_suboptProb_of_statesEq1 (hsub0 s) (heq1 s hs) hs, hprob₁ k hk s⟩
  · intro s hs
    obtain ⟨U_s, hUs, L_s, hLs, T₃', hT₃'⟩ :=
      case4_policy_convergence_rate_gt1 hψ h4 hc2 hpos2 hη hr hπ₀ hseq hlim hs
    exact ⟨U_s, hUs, L_s, hLs, max Tσ T₃', le_max_left _ _,
      fun k hk ↦ hT₃' k ((le_max_right Tσ T₃').trans hk)⟩

end Case4PolicyRate

end Papers.arxiv_2607_11626
