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
# Case 3 Convergence Analysis for Unregularized Policy Mirror Descent

Sections 3.3 and 4.5–4.7 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent
Methods*, `arXiv:2607.11626v1`): value-error summability and asymptotic policy convergence
(`case3_summable_value_error`, `case3_policy_convergence`), uniform upper boundedness of
$\psi'(\pi_k(a \mid s))$ on $\mathcal{S}_{>1}$ (`case3_deriv_bddAbove_statesGt1`), finite-time
optimal-action absorption on $\mathcal{S}_{>1}$ (`case3_exists_stop_time_statesGt1`), finite-time
termination when $\mathcal{S}_{>1} = \mathcal{S}$ (`case3_finite_time_termination`), and local
two-sided $\chi^{-1}$ bounds when $\mathcal{S}_{=1} \neq \emptyset$
(`nontrivialStates_nonempty_of_statesEq1`, `case3_local_suboptProb_upper`,
`case3_local_value_bounds`).

## Main declarations

- `case3_summable_value_error`, `case3_policy_convergence`: summability of value errors and
  convergence to an optimal policy $\pi_\infty \in \Pi^*$ with interior optimal support on
  $\mathcal{S}_{>1}$.
- `case3_deriv_bddAbove_statesGt1`: uniform upper bound on $\psi'(\pi_k(a \mid s))$ across all
  $k \ge 0$, $s \in \mathcal{S}_{>1}$, and $a \in \mathcal{A}$.
- `case3_exists_stop_time_statesGt1`: every multi-optimal-action state reaches and remains at
  zero suboptimal mass in finitely many steps.
- `case3_finite_time_termination`: finite-time termination $\pi_t = \pi_{T_{\mathrm{ter}}} \in
  \Pi^*$ whenever $\mathcal{S}_{>1} = \mathcal{S}$.
- `nontrivialStates_nonempty_of_statesEq1`, `case3_local_suboptProb_upper`,
  `case3_local_value_bounds`: local two-sided $\chi^{-1}$ suboptimal-probability and value-error
  bounds when $\mathcal{S}_{=1} \neq \emptyset$.

## Source correspondence

- `main.tex`:
  - `\label{thm:case-3-policy-convergence}` (lines 766–772, 1324–1360):
    `case3_summable_value_error`, `case3_policy_convergence`.
  - `\label{lem:case-3-psi-prime-bounded}` (lines 1365–1388): `case3_deriv_bddAbove_statesGt1`.
  - `\label{thm:case-3-finite-time}` (lines 776–781, 1390–1403):
    `case3_exists_stop_time_statesGt1`, `case3_finite_time_termination`.
  - `\label{thm:case-3-local-convergence}` (lines 784–791, 1405–1456):
    `nontrivialStates_nonempty_of_statesEq1`, `case3_local_suboptProb_upper`,
    `case3_local_value_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2607_11626

/-! ### Helper Bounds for Score Gaps and Suboptimal Probabilities in Case 3 -/

section Case3Helpers

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

private lemma scoreGapAt_ge_linear_of_pos (hψ : IsAdmissiblePotential ψ) {η : ℝ} (hη : 0 < η)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {s : S} (hs : s ∈ nontrivialStates P r hγ₀ hγ₁)
    (hb_pos : ∀ k : ℕ, localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k →
      0 < suboptProb P r hγ₀ hγ₁ (π k) s)
    {k : ℕ} (hk : localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k) :
    scoreGapAt P r hγ₀ hγ₁ ψ π (localEntranceTime P r hγ₀ hγ₁ π σ hex) s +
        η * (suboptGapAt P r hγ₀ hγ₁ s - 2 * σ) *
          ((k : ℝ) - (localEntranceTime P r hγ₀ hγ₁ π σ hex : ℝ)) ≤
      scoreGapAt P r hγ₀ hγ₁ ψ π k s := by
  set Tσ := localEntranceTime P r hγ₀ hγ₁ π σ hex
  have hind (m : ℕ) :
      scoreGapAt P r hγ₀ hγ₁ ψ π Tσ s + η * (suboptGapAt P r hγ₀ hγ₁ s - 2 * σ) * (m : ℝ) ≤
        scoreGapAt P r hγ₀ hγ₁ ψ π (Tσ + m) s := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hb : 0 < suboptProb P r hγ₀ hγ₁ (π (Tσ + m + 1)) s :=
        hb_pos (Tσ + m + 1) (by omega)
      have hstep := scoreGapAt_add_one_ge hψ hη hπ₀ hseq hσ₀ hex
        (Nat.le_add_right Tσ m) hs hb
      rw [← Nat.add_assoc]
      push_cast
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hcast : ((Tσ + m : ℕ) : ℝ) - (Tσ : ℝ) = (m : ℝ) := by push_cast; ring
  rw [hcast]
  exact hind m

private lemma scoreGapAt_le_chiFun_sub_deriv_zero (hψ : IsAdmissiblePotential ψ)
    (h0 : (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}) {η : ℝ} {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {k : ℕ} {s : S}
    (hs : s ∈ nontrivialStates P r hγ₀ hγ₁)
    (hb_pos : 0 < suboptProb P r hγ₀ hγ₁ (π k) s)
    (hb_lt1 : suboptProb P r hγ₀ hγ₁ (π k) s < 1) :
    scoreGapAt P r hγ₀ hγ₁ ψ π k s ≤
      chiFun ψ (suboptProb P r hγ₀ hγ₁ (π k) s) - deriv (fun z ↦ (ψ z).toReal) 0 := by
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s
  have hsub_ne := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs
  obtain ⟨aStar, haStar⟩ := id hopt_ne
  obtain ⟨a', ha'⟩ := id hsub_ne
  have h1b_int : 1 - suboptProb P r hγ₀ hγ₁ (π k) s ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
    hψ.Ioo_subset_interior_dom ⟨sub_pos.mpr hb_lt1, sub_lt_self 1 hb_pos⟩
  have haStar_le : (π k s aStar).toReal ≤ 1 - suboptProb P r hγ₀ hγ₁ (π k) s := by
    have hsum : (π k s aStar).toReal ≤
        ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, (π k s a).toReal :=
      Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) haStar
    rw [suboptProb_eq_one_sub_sum_opt]
    linarith
  have hinf_le : (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne
      (fun a ↦ g' (π k s a).toReal) ≤ chiFun ψ (suboptProb P r hγ₀ hγ₁ (π k) s) := by
    rw [chiFun_def]
    exact (Finset.inf'_le (fun a ↦ g' (π k s a).toReal) haStar).trans
      (deriv_le_deriv_of_mem_interior hψ (hseq.mem_interior hψ hπ₀ k s aStar) h1b_int haStar_le)
  have hg0_le : g' 0 ≤ (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne
      (fun a ↦ g' (π k s a).toReal) :=
    (deriv_le_deriv_of_mem_interior hψ h0 (hseq.mem_interior hψ hπ₀ k s a')
      ENNReal.toReal_nonneg).trans (Finset.le_sup' (fun a ↦ g' (π k s a).toReal) ha')
  rw [scoreGapAt_eq_of_mem P r hγ₀ hγ₁ ψ π k hs]
  change (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun a ↦ g' (π k s a).toReal) -
      (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne (fun a ↦ g' (π k s a).toReal) ≤
    chiFun ψ (suboptProb P r hγ₀ hγ₁ (π k) s) - g' 0
  linarith

private lemma suboptProb_le_div_of_localEntranceTime (hψ : IsAdmissiblePotential ψ)
    {η : ℝ} (hη : 0 < η) (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {k : ℕ} (hk : localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k) (s : S) :
    suboptProb P r hγ₀ hγ₁ (π k) s ≤ σ / suboptGap P r hγ₀ hγ₁ hS := by
  rw [le_div_iff₀' (suboptGap_pos P r hγ₀ hγ₁ hS)]
  refine (suboptGap_mul_suboptProb_le_optValue_sub P r hγ₀ hγ₁ hS (π k) s).trans ?_
  have hs := norm_le_pi_norm (optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)) s
  rw [Pi.sub_apply, Real.norm_eq_abs] at hs
  exact (le_abs_self _).trans
    (hs.trans (norm_optValue_sub_le_of_localEntranceTime P r hγ₀ hγ₁ hψ hη hπ₀ hseq hσ₀ hex hk))

end Case3Helpers

/-! ### Value-Error Summability and Policy Convergence for Case 3 -/

section Case3PolicyConvergence

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

/-- In Case 3, the sequence of value errors $\sum_{k=0}^\infty \|V^* - V^{\pi_k}\|_\infty$ is
summable (without requiring $\tilde{\mathcal{S}}$ to be nonempty). -/
theorem case3_summable_value_error (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) :
    Summable (fun k : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  by_cases hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty
  · let _ : Nonempty S := ⟨hS.choose⟩
    let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
    set Δ := suboptGap P r hγ₀ hγ₁ hS
    have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
    set σ := Δ / 4
    have hσ : 0 < σ := by dsimp only [σ]; positivity
    have hσ_lt : σ < Δ / 2 := by dsimp only [σ]; linarith
    have hex := exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ
    set Tloc := localEntranceTime P r hγ₀ hγ₁ π σ hex
    have hsub_sum : ∀ s : S, Summable (fun k : ℕ ↦ suboptProb P r hγ₀ hγ₁ (π k) s) := by
      intro s
      by_cases hs : s ∈ nontrivialStates P r hγ₀ hγ₁
      · by_cases hstop : ∃ T₀ ≥ Tloc, suboptProb P r hγ₀ hγ₁ (π T₀) s = 0
        · obtain ⟨T₀, hT₀, hb₀⟩ := hstop
          have hzero : (fun k : ℕ ↦ suboptProb P r hγ₀ hγ₁ (π (k + T₀)) s) = fun _ ↦ 0 := by
            ext k
            exact suboptProb_eq_zero_of_le hψ hη hS hπ₀ hseq hσ.le hσ_lt hex hT₀ hb₀
              (Nat.le_add_left T₀ k)
          have hs_shift : Summable (fun k : ℕ ↦ suboptProb P r hγ₀ hγ₁ (π (k + T₀)) s) := by
            rw [hzero]
            exact summable_zero
          exact (summable_nat_add_iff T₀).mp hs_shift
        · have hb_pos : ∀ k ≥ Tloc, 0 < suboptProb P r hγ₀ hγ₁ (π k) s := by
            intro k hk
            exact lt_of_le_of_ne (suboptProb_nonneg P r hγ₀ hγ₁ (π k) s)
              (fun heq ↦ hstop ⟨k, hk, heq.symm⟩)
          have hrate_pos : 0 < η * (Δ / 2) := mul_pos hη (half_pos hΔ)
          let E_s : ℝ :=
            g' 0 + scoreGapAt P r hγ₀ hγ₁ ψ π Tloc s - (η * (Δ / 2)) * (Tloc : ℝ)
          obtain ⟨N, hN⟩ := exists_nat_gt ((g' 0 - E_s) / (η * (Δ / 2)))
          set Ttilde := max Tloc N
          have himg_all : ∀ j : ℕ,
              (E_s + (η * (Δ / 2)) * (Ttilde : ℝ)) + (η * (Δ / 2)) * (j : ℝ) ∈
                chiFun ψ '' Set.Ioo (0 : ℝ) 1 := by
            intro j
            have hkN : (N : ℝ) ≤ ((j + Ttilde : ℕ) : ℝ) := by
              exact_mod_cast (le_max_right Tloc N).trans (Nat.le_add_left Ttilde j)
            have hlt : g' 0 - E_s < ((j + Ttilde : ℕ) : ℝ) * (η * (Δ / 2)) := by
              have h1 := (div_lt_iff₀' hrate_pos).mp hN
              nlinarith
            have heq_y : (E_s + (η * (Δ / 2)) * (Ttilde : ℝ)) + (η * (Δ / 2)) * (j : ℝ) =
                E_s + ((j + Ttilde : ℕ) : ℝ) * (η * (Δ / 2)) := by
              push_cast; ring
            rw [heq_y]
            exact mem_image_chiFun_of_gt hψ h3.1 h3.2 (by linarith)
          have hle_chiInv : ∀ j : ℕ,
              suboptProb P r hγ₀ hγ₁ (π (j + Ttilde)) s ≤
                chiInv ψ ((E_s + (η * (Δ / 2)) * (Ttilde : ℝ)) + (η * (Δ / 2)) * (j : ℝ)) := by
            intro j
            have hkT : Tloc ≤ j + Ttilde := (le_max_left Tloc N).trans (Nat.le_add_left Ttilde j)
            have hb_lt1 : suboptProb P r hγ₀ hγ₁ (π (j + Ttilde)) s < 1 := by
              have hle := suboptProb_le_div_of_localEntranceTime hψ hη hS hπ₀ hseq hσ.le hex hkT s
              have hdiv : σ / Δ = 1 / 4 := by dsimp only [σ]; field_simp [hΔ.ne']
              linarith
            have hb_Ioo : suboptProb P r hγ₀ hγ₁ (π (j + Ttilde)) s ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨hb_pos (j + Ttilde) hkT, hb_lt1⟩
            have hscore_lin := scoreGapAt_ge_linear_of_pos hψ hη hπ₀ hseq hσ.le hex hs hb_pos hkT
            have hscore_upp := scoreGapAt_le_chiFun_sub_deriv_zero hψ h3.1 hπ₀ hseq hs
              hb_Ioo.1 hb_Ioo.2
            have hgap_le : Δ / 2 ≤ suboptGapAt P r hγ₀ hγ₁ s - 2 * σ := by
              have h1 := suboptGap_le_suboptGapAt P r hγ₀ hγ₁ hS hs
              dsimp only [σ]
              linarith
            have hk_diff_nn : (0 : ℝ) ≤ ((j + Ttilde : ℕ) : ℝ) - (Tloc : ℝ) := by
              have hle_cast : (Tloc : ℝ) ≤ ((j + Ttilde : ℕ) : ℝ) := by exact_mod_cast hkT
              linarith
            have hrate_le : (η * (Δ / 2)) * (((j + Ttilde : ℕ) : ℝ) - (Tloc : ℝ)) ≤
                η * (suboptGapAt P r hγ₀ hγ₁ s - 2 * σ) * (((j + Ttilde : ℕ) : ℝ) - (Tloc : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap_le hη.le) hk_diff_nn
            have hchi_ge : (E_s + (η * (Δ / 2)) * (Ttilde : ℝ)) + (η * (Δ / 2)) * (j : ℝ) ≤
                chiFun ψ (suboptProb P r hγ₀ hγ₁ (π (j + Ttilde)) s) := by
              have heq_lhs : (E_s + (η * (Δ / 2)) * (Ttilde : ℝ)) + (η * (Δ / 2)) * (j : ℝ) =
                  g' 0 + scoreGapAt P r hγ₀ hγ₁ ψ π Tloc s +
                    (η * (Δ / 2)) * (((j + Ttilde : ℕ) : ℝ) - (Tloc : ℝ)) := by
                dsimp only [E_s]; push_cast; ring
              rw [heq_lhs]
              dsimp only [g']
              linarith
            exact (le_chiInv_iff hψ hb_Ioo (himg_all j)).mpr hchi_ge
          have hchi_sum := summable_chiInv_linear hψ h3.2
            (E_s + (η * (Δ / 2)) * (Ttilde : ℝ)) hrate_pos
          have hshift : Summable (fun j : ℕ ↦ suboptProb P r hγ₀ hγ₁ (π (j + Ttilde)) s) :=
            Summable.of_nonneg_of_le (fun j ↦ suboptProb_nonneg P r hγ₀ hγ₁ (π (j + Ttilde)) s)
              hle_chiInv hchi_sum
          exact (summable_nat_add_iff Ttilde).mp hshift
      · have hzero : (fun k : ℕ ↦ suboptProb P r hγ₀ hγ₁ (π k) s) = fun _ ↦ 0 := by
          ext k
          exact suboptProb_eq_zero_of_notMem_nontrivialStates P r hγ₀ hγ₁ (π k) hs
        rw [hzero]
        exact summable_zero
    have hsum_tot : Summable (fun k : ℕ ↦ ∑ s : S, suboptProb P r hγ₀ hγ₁ (π k) s) :=
      summable_sum fun s _ ↦ hsub_sum s
    have hmaj : Summable (fun k : ℕ ↦ (1 - γ)⁻¹ ^ 2 * ∑ s : S, suboptProb P r hγ₀ hγ₁ (π k) s) :=
      hsum_tot.mul_left _
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_optValue_sub_randPolicyValue_le_inv_sq_mul_sum P r hγ₀ hγ₁ hr (π k)) hmaj
  · obtain ⟨hopt, hstat⟩ := isOptimalPolicy_and_eq_of_forall_suboptProb_eq_zero hψ hη.le hπ₀ hseq
      (k := 0) (fun s hs ↦ (hS ⟨s, hs⟩).elim)
    have hzero : (fun k : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) =
        fun _ ↦ 0 := by
      ext k
      rw [hstat k (Nat.zero_le k), (isOptimalPolicy_iff P r hγ₀ hγ₁).mp hopt, sub_self, norm_zero]
    rw [hzero]
    exact summable_zero

/-- In Case 3, the policy sequence converges to an optimal policy $\pi_\infty \in \Pi^*$ satisfying
zero suboptimal mass, uniqueness on $\mathcal{S}_{=1}$, and interior support on
$\mathcal{S}_{>1}$. -/
theorem case3_policy_convergence (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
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
    (case3_summable_value_error hψ h3 hη hr hπ₀ hseq)

end Case3PolicyConvergence

/-! ### Bounded Dual Coordinates on `statesGt1` and Finite-Time Termination -/

section Case3FiniteTime

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

/-- In Case 3, the dual coordinates $\psi'(\pi_k(a \mid s))$ are uniformly bounded above across all
iterations $k \ge 0$, multi-optimal-action states $s \in \mathcal{S}_{>1}$, and actions
$a \in \mathcal{A}$. -/
theorem case3_deriv_bddAbove_statesGt1 (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) :
    ∃ β : ℝ, ∀ k : ℕ, ∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∀ a : A,
      deriv (fun z ↦ (ψ z).toReal) (π k s a).toReal ≤ β := by
  classical
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  have hsum := case3_summable_value_error hψ h3 hη hr hπ₀ hseq
  have hhalf_int : (1 / 2 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
    hψ.Ioo_subset_interior_dom (by norm_num)
  have hcoord : ∀ s : S, ∀ a : A, ∃ B : ℝ,
      s ∈ statesGt1 P r hγ₀ hγ₁ → ∀ k : ℕ, g' (π k s a).toReal ≤ B := by
    intro s a
    by_cases hs : s ∈ statesGt1 P r hγ₀ hγ₁
    · by_cases ha : a ∈ optActionSet P r hγ₀ hγ₁ s
      · obtain ⟨M, hM⟩ := optScoreGapAt_bddAbove_of_summable hψ hη hπ₀ hseq hsum s
        refine ⟨M + g' (1 / 2), fun _ k ↦ ?_⟩
        have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s
        obtain ⟨aMin, haMin_mem, haMin_eq⟩ := Finset.exists_mem_eq_inf' hopt_ne
          (fun b ↦ (π k s b).toReal)
        have hcard_ge2 : (2 : ℝ) ≤ ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) := by
          exact_mod_cast (mem_statesGt1_iff P r hγ₀ hγ₁).mp hs
        have hmin_le : (π k s aMin).toReal ≤ 1 / 2 := by
          have hsum_ge : 2 * (π k s aMin).toReal ≤
              ∑ b ∈ optActionSet P r hγ₀ hγ₁ s, (π k s b).toReal := by
            calc 2 * (π k s aMin).toReal
                ≤ ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) * (π k s aMin).toReal :=
                  mul_le_mul_of_nonneg_right hcard_ge2 ENNReal.toReal_nonneg
              _ = ∑ _b ∈ optActionSet P r hγ₀ hγ₁ s, (π k s aMin).toReal := by simp
              _ ≤ ∑ b ∈ optActionSet P r hγ₀ hγ₁ s, (π k s b).toReal :=
                  Finset.sum_le_sum fun b hb ↦
                    haMin_eq ▸ Finset.inf'_le (fun c ↦ (π k s c).toReal) hb
          have hsum_le1 : ∑ b ∈ optActionSet P r hγ₀ hγ₁ s, (π k s b).toReal ≤ 1 := by
            rw [← PMF.sum_toReal_eq_one (π k s)]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
          linarith
        have hg_min : g' (π k s aMin).toReal ≤ g' (1 / 2) :=
          deriv_le_deriv_of_mem_interior hψ (hseq.mem_interior hψ hπ₀ k s aMin) hhalf_int hmin_le
        have hM_k : optScoreGapAt P r hγ₀ hγ₁ ψ π k s ≤ M := hM ⟨k, rfl⟩
        rw [optScoreGapAt_def] at hM_k
        have ha_le : g' (π k s a).toReal ≤
            (optActionSet P r hγ₀ hγ₁ s).sup' hopt_ne (fun b ↦ g' (π k s b).toReal) :=
          Finset.le_sup' (fun b ↦ g' (π k s b).toReal) ha
        have hinf_le : (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun b ↦ g' (π k s b).toReal) ≤
            g' (π k s aMin).toReal :=
          Finset.inf'_le (fun b ↦ g' (π k s b).toReal) haMin_mem
        change g' (π k s a).toReal ≤ M + g' (1 / 2)
        linarith
      · have hconv0 := suboptProb_tendsto_zero_of_summable (P := P) (r := r) (hγ₀ := hγ₀)
          (hγ₁ := hγ₁) hsum.tendsto_atTop_zero s
        obtain ⟨T, hT⟩ := (hconv0.eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
        let B : ℝ := max (g' (1 / 2))
          ((Finset.range (T + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
            (fun k ↦ g' (π k s a).toReal))
        refine ⟨B, fun _ k ↦ ?_⟩
        by_cases hk : T ≤ k
        · have hle : (π k s a).toReal ≤ 1 / 2 :=
            (le_suboptProb_of_notMem P r hγ₀ hγ₁ (π k) ha).trans (hT k hk)
          exact (deriv_le_deriv_of_mem_interior hψ (hseq.mem_interior hψ hπ₀ k s a)
            hhalf_int hle).trans (le_max_left _ _)
        · have hlt : k ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
          exact (Finset.le_sup' (fun j ↦ g' (π j s a).toReal) hlt).trans (le_max_right _ _)
    · exact ⟨0, fun hmem _ ↦ (hs hmem).elim⟩
  choose B hB using hcoord
  by_cases hGt : (statesGt1 P r hγ₀ hγ₁).Nonempty
  · let β : ℝ := (statesGt1 P r hγ₀ hγ₁).sup' hGt fun s ↦
      (Finset.univ : Finset A).sup' Finset.univ_nonempty fun a ↦ B s a
    refine ⟨β, fun k s hs a ↦ ?_⟩
    exact (hB s a hs k).trans
      ((Finset.le_sup' (fun b ↦ B s b) (Finset.mem_univ a)).trans
        (Finset.le_sup' (fun u ↦ (Finset.univ : Finset A).sup' Finset.univ_nonempty (B u)) hs))
  · exact ⟨0, fun _ _ hs _ ↦ (hGt ⟨_, hs⟩).elim⟩

/-- In Case 3, every state $s \in \mathcal{S}_{>1}$ with multiple optimal actions reaches and
remains at zero suboptimal probability $b^{\pi_k}_s = 0$ after a finite stopping time. -/
public theorem case3_exists_stop_time_statesGt1 (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {s : S} (hs : s ∈ statesGt1 P r hγ₀ hγ₁) :
    ∃ T_stop : ℕ, ∀ k ≥ T_stop, suboptProb P r hγ₀ hγ₁ (π k) s = 0 := by
  by_cases hs_nt : s ∈ nontrivialStates P r hγ₀ hγ₁
  · have hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty := ⟨s, hs_nt⟩
    set Δ := suboptGap P r hγ₀ hγ₁ hS
    have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
    set σ := Δ / 4
    have hσ : 0 < σ := by dsimp only [σ]; positivity
    have hσ_lt : σ < Δ / 2 := by dsimp only [σ]; linarith
    have hex := exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ
    set Tloc := localEntranceTime P r hγ₀ hγ₁ π σ hex
    by_cases hstop : ∃ T₀ ≥ Tloc, suboptProb P r hγ₀ hγ₁ (π T₀) s = 0
    · obtain ⟨T₀, hT₀, hb₀⟩ := hstop
      exact ⟨T₀, fun k hk ↦ suboptProb_eq_zero_of_le hψ hη hS hπ₀ hseq hσ.le hσ_lt hex hT₀ hb₀ hk⟩
    · exfalso
      obtain ⟨β, hβ⟩ := case3_deriv_bddAbove_statesGt1 hψ h3 hη hr hπ₀ hseq
      let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
      have hb_pos : ∀ k ≥ Tloc, 0 < suboptProb P r hγ₀ hγ₁ (π k) s := fun k hk ↦
        lt_of_le_of_ne (suboptProb_nonneg P r hγ₀ hγ₁ (π k) s) (fun heq ↦ hstop ⟨k, hk, heq.symm⟩)
      have hgap_upp : ∀ k : ℕ, scoreGapAt P r hγ₀ hγ₁ ψ π k s ≤ β - g' 0 := by
        intro k
        have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s
        have hsub_ne := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs_nt
        obtain ⟨aStar, haStar⟩ := id hopt_ne
        obtain ⟨a', ha'⟩ := id hsub_ne
        have hinf_le : (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne
            (fun a ↦ g' (π k s a).toReal) ≤ β :=
          (Finset.inf'_le (fun a ↦ g' (π k s a).toReal) haStar).trans (hβ k s hs aStar)
        have hsup_ge : g' 0 ≤ (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne
            (fun a ↦ g' (π k s a).toReal) :=
          (deriv_le_deriv_of_mem_interior hψ h3.1 (hseq.mem_interior hψ hπ₀ k s a')
            ENNReal.toReal_nonneg).trans (Finset.le_sup' (fun a ↦ g' (π k s a).toReal) ha')
        rw [scoreGapAt_eq_of_mem P r hγ₀ hγ₁ ψ π k hs_nt]
        change (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun a ↦ g' (π k s a).toReal) -
            (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne (fun a ↦ g' (π k s a).toReal) ≤
          β - g' 0
        linarith
      have hrate_pos : 0 < η * (Δ / 2) := mul_pos hη (half_pos hΔ)
      obtain ⟨m, hm⟩ :=
        exists_nat_gt ((β - g' 0 - scoreGapAt P r hγ₀ hγ₁ ψ π Tloc s) / (η * (Δ / 2)))
      have hlin := scoreGapAt_ge_linear_of_pos hψ hη hπ₀ hseq hσ.le hex hs_nt hb_pos
        (Nat.le_add_right Tloc m)
      have hgap_le : Δ / 2 ≤ suboptGapAt P r hγ₀ hγ₁ s - 2 * σ := by
        have h1 := suboptGap_le_suboptGapAt P r hγ₀ hγ₁ hS hs_nt
        dsimp only [σ]
        linarith
      have hdiff_eq : ((Tloc + m : ℕ) : ℝ) - (Tloc : ℝ) = (m : ℝ) := by push_cast; ring
      rw [hdiff_eq] at hlin
      have hrate_le : (η * (Δ / 2)) * (m : ℝ) ≤
          η * (suboptGapAt P r hγ₀ hγ₁ s - 2 * σ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap_le hη.le) (Nat.cast_nonneg m)
      have hlt : β - g' 0 - scoreGapAt P r hγ₀ hγ₁ ψ π Tloc s < (η * (Δ / 2)) * (m : ℝ) := by
        have h1 := (div_lt_iff₀' hrate_pos).mp hm
        linarith
      linarith [hgap_upp (Tloc + m)]
  · exact ⟨0, fun k _ ↦ suboptProb_eq_zero_of_notMem_nontrivialStates P r hγ₀ hγ₁ (π k) hs_nt⟩

/-- Finite-time termination in Case 3: whenever every state admits multiple optimal actions
($\mathcal{S}_{>1} = \mathcal{S}$), PMD reaches an optimal policy $\pi_{T_{\mathrm{ter}}} \in
\Pi^*$ in finitely many iterations and stays constant thereafter. -/
theorem case3_finite_time_termination (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hGt1 : ∀ s : S, s ∈ statesGt1 P r hγ₀ hγ₁) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) :
    ∃ T_ter : ℕ, ∀ t ≥ T_ter, π t = π T_ter ∧ IsOptimalPolicy P r hγ₀ hγ₁ (π T_ter) := by
  have hex : ∀ s : S, ∃ T_stop : ℕ, ∀ k ≥ T_stop, suboptProb P r hγ₀ hγ₁ (π k) s = 0 :=
    fun s ↦ case3_exists_stop_time_statesGt1 hψ h3 hη hr hπ₀ hseq (hGt1 s)
  choose T_stop hT_stop using hex
  let T_ter : ℕ := Finset.univ.sup T_stop
  have hb_zero : ∀ s ∈ nontrivialStates P r hγ₀ hγ₁, suboptProb P r hγ₀ hγ₁ (π T_ter) s = 0 :=
    fun s _ ↦ hT_stop s T_ter (Finset.le_sup (Finset.mem_univ s))
  obtain ⟨hopt, hstat⟩ :=
    isOptimalPolicy_and_eq_of_forall_suboptProb_eq_zero hψ hη.le hπ₀ hseq hb_zero
  exact ⟨T_ter, fun t ht ↦ ⟨hstat t ht, hopt⟩⟩

end Case3FiniteTime

/-! ### Local Value Error Bounds for Case 3 when `statesEq1` is Nonempty -/

section Case3LocalBounds

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

/-- When $1 \notin \mathrm{int}(\mathrm{dom}\,\psi)$ and an interior policy $q$ exists,
nonemptiness of $\mathcal{S}_{=1}$ implies $|\mathcal{A}| \ge 2$ and hence nonemptiness of
$\tilde{\mathcal{S}}$. -/
theorem nontrivialStates_nonempty_of_statesEq1
    (h1 : (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤}) {q : S → PMF A}
    (hq : ∀ s : S, ∀ a : A, (q s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) :
    (nontrivialStates P r hγ₀ hγ₁).Nonempty := by
  obtain ⟨s, hs⟩ := hS₁
  have hcard : 2 ≤ Fintype.card A := two_le_card_of_one_notMem_interior h1 (hq s)
  refine ⟨s, (mem_nontrivialStates_iff P r hγ₀ hγ₁).mpr fun heq ↦ ?_⟩
  have h1c := (mem_statesEq1_iff P r hγ₀ hγ₁).mp hs
  rw [heq, Finset.card_univ] at h1c
  omega

/-- Local upper bound on suboptimal action probabilities in Case 3 when
$\mathcal{S}_{=1} \neq \varnothing$: for every $\sigma \in (0, \Delta / 2)$, there exist
$T_1 \ge T(\sigma)$ and $C_1 \in \mathbb{R}$ such that for all $k \ge T_1$ and all
$s \in \mathcal{S}$, $k\eta(\Delta_{=1} - 2\sigma) + C_1 \in \chi((0, 1))$ and
$b^{\pi_k}_s \le \chi^{-1}(k\eta(\Delta_{=1} - 2\sigma) + C_1)$. -/
public theorem case3_local_suboptProb_upper (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ)
      (suboptGap P r hγ₀ hγ₁ (nontrivialStates_nonempty_of_statesEq1 h3.2 hπ₀ hS₁) / 2)) :
    ∃ T₁ : ℕ, ∃ C₁ : ℝ,
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₁ ∧
      (∀ k ≥ T₁, (k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁ ∈
        chiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₁, ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
        chiInv ψ ((k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁)) := by
  classical
  have hS := nontrivialStates_nonempty_of_statesEq1 h3.2 hπ₀ hS₁
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  set Δ := suboptGap P r hγ₀ hγ₁ hS
  set Δ₁ := suboptGapEq1 P r hγ₀ hγ₁ hS₁
  have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
  have hΔ_le : Δ ≤ Δ₁ := suboptGap_le_suboptGapEq1 P r hγ₀ hγ₁ hS hS₁
  have hrate_pos : 0 < η * (Δ₁ - 2 * σ) := mul_pos hη (by linarith [hσ.2])
  have hex := exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1
  set Tσ := localEntranceTime P r hγ₀ hγ₁ π σ hex
  let Es : S → ℝ := fun s ↦
    g' 0 + scoreGapAt P r hγ₀ hγ₁ ψ π Tσ s - η * (Δ₁ - 2 * σ) * (Tσ : ℝ)
  let C₁ : ℝ := (statesEq1 P r hγ₀ hγ₁).inf' hS₁ Es
  obtain ⟨N, hN⟩ := exists_nat_gt ((g' 0 - C₁) / (η * (Δ₁ - 2 * σ)))
  have hex_gt : ∀ s : S, ∃ T_stop : ℕ,
      s ∈ statesGt1 P r hγ₀ hγ₁ → ∀ k ≥ T_stop, suboptProb P r hγ₀ hγ₁ (π k) s = 0 := by
    intro s
    by_cases hs : s ∈ statesGt1 P r hγ₀ hγ₁
    · obtain ⟨T_stop, hT⟩ := case3_exists_stop_time_statesGt1 hψ h3 hη hr hπ₀ hseq hs
      exact ⟨T_stop, fun _ ↦ hT⟩
    · exact ⟨0, fun hmem ↦ (hs hmem).elim⟩
  choose T_stop hT_stop using hex_gt
  let T_gt : ℕ := (statesGt1 P r hγ₀ hγ₁).sup T_stop
  let T₁ : ℕ := max (max Tσ N) T_gt
  have himg_all : ∀ k ≥ T₁, (k : ℝ) * η * (Δ₁ - 2 * σ) + C₁ ∈ chiFun ψ '' Set.Ioo (0 : ℝ) 1 := by
    intro k hk
    have hkN : (N : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (le_max_right Tσ N).trans ((le_max_left _ T_gt).trans hk)
    have hlt : g' 0 - C₁ < (k : ℝ) * (η * (Δ₁ - 2 * σ)) := by
      have h1 := (div_lt_iff₀' hrate_pos).mp hN
      nlinarith
    exact mem_image_chiFun_of_gt hψ h3.1 h3.2 (by linarith)
  refine ⟨T₁, C₁, (le_max_left Tσ N).trans (le_max_left _ T_gt), himg_all, fun k hk s ↦ ?_⟩
  have hymem := himg_all k hk
  rcases mem_statesEq1_or_statesGt1 P r hγ₀ hγ₁ s with hs1 | hsgt
  · have hkT : Tσ ≤ k := (le_max_left Tσ N).trans ((le_max_left _ T_gt).trans hk)
    have hs_nt : s ∈ nontrivialStates P r hγ₀ hγ₁ :=
      statesEq1_subset_nontrivialStates P r hγ₀ hγ₁ hS hs1
    have hb_pos : ∀ j : ℕ, Tσ ≤ j → 0 < suboptProb P r hγ₀ hγ₁ (π j) s := fun j _ ↦
      suboptProb_pos_of_statesEq1_of_one_notMem_interior hψ h3.2 hπ₀ hseq j hs1
    have hb_lt1 : suboptProb P r hγ₀ hγ₁ (π k) s < 1 := by
      have hle := suboptProb_le_div_of_localEntranceTime hψ hη hS hπ₀ hseq hσ.1.le hex hkT s
      have hdiv : σ / Δ < 1 / 2 := (div_lt_iff₀ hΔ).mpr (by linarith [hσ.2])
      linarith
    have hb_Ioo : suboptProb P r hγ₀ hγ₁ (π k) s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb_pos k hkT, hb_lt1⟩
    have hscore_lin := scoreGapAt_ge_linear_of_pos hψ hη hπ₀ hseq hσ.1.le hex hs_nt hb_pos hkT
    have hscore_upp := scoreGapAt_le_chiFun_sub_deriv_zero hψ h3.1 hπ₀ hseq hs_nt
      hb_Ioo.1 hb_Ioo.2
    have hgap_le : Δ₁ - 2 * σ ≤ suboptGapAt P r hγ₀ hγ₁ s - 2 * σ :=
      sub_le_sub_right (suboptGapEq1_le_suboptGapAt P r hγ₀ hγ₁ hS₁ hs1) _
    have hk_diff_nn : (0 : ℝ) ≤ (k : ℝ) - (Tσ : ℝ) := by
      have hcast : (Tσ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkT
      linarith
    have hrate_le : η * (Δ₁ - 2 * σ) * ((k : ℝ) - (Tσ : ℝ)) ≤
        η * (suboptGapAt P r hγ₀ hγ₁ s - 2 * σ) * ((k : ℝ) - (Tσ : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap_le hη.le) hk_diff_nn
    have hC₁_le : C₁ ≤ Es s := Finset.inf'_le Es hs1
    have hchi_ge : (k : ℝ) * η * (Δ₁ - 2 * σ) + C₁ ≤
        chiFun ψ (suboptProb P r hγ₀ hγ₁ (π k) s) := by
      dsimp only [Es, g'] at hC₁_le
      have hmul_eq : η * (Δ₁ - 2 * σ) * ((k : ℝ) - (Tσ : ℝ)) =
          (k : ℝ) * η * (Δ₁ - 2 * σ) - η * (Δ₁ - 2 * σ) * (Tσ : ℝ) := by ring
      linarith
    exact (le_chiInv_iff hψ hb_Ioo hymem).mpr hchi_ge
  · have hk_gt : T_stop s ≤ k := (Finset.le_sup hsgt).trans ((le_max_right _ T_gt).trans hk)
    rw [hT_stop s hsgt k hk_gt]
    exact (chiInv_mem_Ioo hymem).1.le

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

private lemma case3_local_value_lower (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ)
      (suboptGap P r hγ₀ hγ₁ (nontrivialStates_nonempty_of_statesEq1 h3.2 hπ₀ hS₁) / 2)) :
    ∃ T₂ : ℕ, ∃ C₂ : ℝ,
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₂ ∧
      (∀ k ≥ T₂, (k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ + 2 * σ) + C₂ ∈
        chiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₂,
        suboptGap P r hγ₀ hγ₁ (nontrivialStates_nonempty_of_statesEq1 h3.2 hπ₀ hS₁) *
          chiInv ψ ((k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ + 2 * σ) + C₂) ≤
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  have hS := nontrivialStates_nonempty_of_statesEq1 h3.2 hπ₀ hS₁
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  set Δ := suboptGap P r hγ₀ hγ₁ hS
  set Δ₁ := suboptGapEq1 P r hγ₀ hγ₁ hS₁
  have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
  have hΔ_le : Δ ≤ Δ₁ := suboptGap_le_suboptGapEq1 P r hγ₀ hγ₁ hS hS₁
  have hex := exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1
  set Tσ := localEntranceTime P r hγ₀ hγ₁ π σ hex
  obtain ⟨s₀, hs₀, a₀', ha₀', _, hgap_eq⟩ := exists_subopt_eq_suboptGapEq1 P r hγ₀ hγ₁ hS hS₁
  obtain ⟨aStar, haStar⟩ := Finset.card_eq_one.mp ((mem_statesEq1_iff P r hγ₀ hγ₁).mp hs₀)
  have hrate_pos : 0 < η * (Δ₁ + 2 * σ) := mul_pos hη (by linarith [hσ.1])
  let C₂ : ℝ :=
    g' (1 / 2) + scoreGapAction P r hγ₀ hγ₁ ψ π Tσ s₀ a₀' - η * (Δ₁ + 2 * σ) * (Tσ : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt ((g' 0 - C₂) / (η * (Δ₁ + 2 * σ)))
  have himg_all : ∀ k ≥ max Tσ N,
      (k : ℝ) * η * (Δ₁ + 2 * σ) + C₂ ∈ chiFun ψ '' Set.Ioo (0 : ℝ) 1 := by
    intro k hk
    have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right Tσ N).trans hk
    have hlt : g' 0 - C₂ < (k : ℝ) * (η * (Δ₁ + 2 * σ)) := by
      have h1 := (div_lt_iff₀' hrate_pos).mp hN
      nlinarith
    exact mem_image_chiFun_of_gt hψ h3.1 h3.2 (by linarith)
  refine ⟨max Tσ N, C₂, le_max_left _ _, himg_all, fun k hk ↦ ?_⟩
  have hkT : Tσ ≤ k := (le_max_left Tσ N).trans hk
  have hymem := himg_all k hk
  have hb_div : ∀ j ≥ Tσ, suboptProb P r hγ₀ hγ₁ (π j) s₀ ≤ σ / Δ := fun j hj ↦
    suboptProb_le_div_of_localEntranceTime hψ hη hS hπ₀ hseq hσ.1.le hex hj s₀
  have hdiv_lt : σ / Δ < 1 / 2 := (div_lt_iff₀ hΔ).mpr (by linarith [hσ.2])
  have hact_le : scoreGapAction P r hγ₀ hγ₁ ψ π k s₀ a₀' ≤
      scoreGapAction P r hγ₀ hγ₁ ψ π Tσ s₀ a₀' + η * (Δ₁ + 2 * σ) * ((k : ℝ) - (Tσ : ℝ)) := by
    have hind (m : ℕ) :
        scoreGapAction P r hγ₀ hγ₁ ψ π (Tσ + m) s₀ a₀' ≤
          scoreGapAction P r hγ₀ hγ₁ ψ π Tσ s₀ a₀' + η * (Δ₁ + 2 * σ) * (m : ℝ) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hb1 : suboptProb P r hγ₀ hγ₁ (π (Tσ + m + 1)) s₀ < 1 := by
          have h1 := hb_div (Tσ + m + 1) (by omega)
          linarith
        have hstep := scoreGapAction_add_one_le hψ hη hπ₀ hseq hσ.1.le hex
          (Nat.le_add_right Tσ m) hb1 (a' := a₀')
        rw [hgap_eq] at hstep
        rw [← Nat.add_assoc]
        push_cast
        linarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkT
    have hcast : ((Tσ + m : ℕ) : ℝ) - (Tσ : ℝ) = (m : ℝ) := by push_cast; ring
    rw [hcast]
    exact hind m
  have hsup_eq : (optActionSet P r hγ₀ hγ₁ s₀).sup' (optActionSet_nonempty P r hγ₀ hγ₁ s₀)
      (fun a ↦ g' (π k s₀ a).toReal) = g' (π k s₀ aStar).toReal := by
    simp only [haStar, Finset.sup'_singleton]
  have haStar_eq : (π k s₀ aStar).toReal = 1 - suboptProb P r hγ₀ hγ₁ (π k) s₀ := by
    rw [suboptProb_eq_one_sub_sum_opt, haStar, Finset.sum_singleton]
    ring
  have ha₀'_le : g' (π k s₀ a₀').toReal ≤ g' (1 / 2) := by
    have hle_half : (π k s₀ a₀').toReal ≤ 1 / 2 :=
      (le_suboptProb_of_notMem P r hγ₀ hγ₁ (π k) ha₀').trans ((hb_div k hkT).trans hdiv_lt.le)
    exact deriv_le_deriv_of_mem_interior hψ (hseq.mem_interior hψ hπ₀ k s₀ a₀')
      (hψ.Ioo_subset_interior_dom (by norm_num)) hle_half
  have hchi_le : chiFun ψ (suboptProb P r hγ₀ hγ₁ (π k) s₀) ≤
      (k : ℝ) * η * (Δ₁ + 2 * σ) + C₂ := by
    rw [chiFun_def]
    change g' (1 - suboptProb P r hγ₀ hγ₁ (π k) s₀) ≤ (k : ℝ) * η * (Δ₁ + 2 * σ) + C₂
    rw [← haStar_eq, ← hsup_eq]
    rw [scoreGapAction_def] at hact_le
    change (optActionSet P r hγ₀ hγ₁ s₀).sup' (optActionSet_nonempty P r hγ₀ hγ₁ s₀)
        (fun a ↦ g' (π k s₀ a).toReal) - g' (π k s₀ a₀').toReal ≤
      scoreGapAction P r hγ₀ hγ₁ ψ π Tσ s₀ a₀' + η * (Δ₁ + 2 * σ) * ((k : ℝ) - (Tσ : ℝ))
      at hact_le
    dsimp only [C₂]
    linarith
  have hb_Ioo : suboptProb P r hγ₀ hγ₁ (π k) s₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨suboptProb_pos_of_statesEq1_of_one_notMem_interior hψ h3.2 hπ₀ hseq k hs₀,
      (hb_div k hkT).trans_lt (by linarith)⟩
  have hchiInv_le : chiInv ψ ((k : ℝ) * η * (Δ₁ + 2 * σ) + C₂) ≤
      suboptProb P r hγ₀ hγ₁ (π k) s₀ :=
    (chiInv_le_iff hψ hb_Ioo hymem).mpr hchi_le
  have hval_ge : Δ * suboptProb P r hγ₀ hγ₁ (π k) s₀ ≤
      ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
    refine (suboptGap_mul_suboptProb_le_optValue_sub P r hγ₀ hγ₁ hS (π k) s₀).trans ?_
    have hs := norm_le_pi_norm (optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)) s₀
    rw [Pi.sub_apply, Real.norm_eq_abs] at hs
    exact (le_abs_self _).trans hs
  exact (mul_le_mul_of_nonneg_left hchiInv_le hΔ.le).trans hval_ge

/-- Local two-sided value-error bounds in Case 3 when $\mathcal{S}_{=1} \neq \varnothing$: for
every $\sigma \in (0, \Delta / 2)$, there exist finite times $T_1, T_2 \ge T(\sigma)$ and
constants $C_1, C_2 \in \mathbb{R}$ bounding $\|V^* - V^{\pi_k}\|_\infty$ above by
$(1-\gamma)^{-2} \chi^{-1}(k\eta(\Delta_{=1} - 2\sigma) + C_1)$ and below by
$\Delta \, \chi^{-1}(k\eta(\Delta_{=1} + 2\sigma) + C_2)$. -/
theorem case3_local_value_bounds (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ)
      (suboptGap P r hγ₀ hγ₁ (nontrivialStates_nonempty_of_statesEq1 h3.2 hπ₀ hS₁) / 2)) :
    ∃ T₁ T₂ : ℕ, ∃ C₁ C₂ : ℝ,
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₁ ∧
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₂ ∧
      (∀ k ≥ T₁, (k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁ ∈
        chiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₁, ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
        chiInv ψ ((k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁)) ∧
      (∀ k ≥ T₁, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
        (1 / (1 - γ) ^ 2) *
          chiInv ψ ((k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁)) ∧
      (∀ k ≥ T₂, (k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ + 2 * σ) + C₂ ∈
        chiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₂,
        suboptGap P r hγ₀ hγ₁ (nontrivialStates_nonempty_of_statesEq1 h3.2 hπ₀ hS₁) *
          chiInv ψ ((k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ + 2 * σ) + C₂) ≤
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  obtain ⟨T₁, C₁, hT₁, himg₁, hprob₁⟩ :=
    case3_local_suboptProb_upper hψ h3 hη hr hS₁ hπ₀ hseq hσ
  obtain ⟨T₂, C₂, hT₂, himg₂, hlow₂⟩ :=
    case3_local_value_lower hψ h3 hη hr hS₁ hπ₀ hseq hσ
  refine ⟨T₁, T₂, C₁, C₂, hT₁, hT₂, himg₁, hprob₁, ?_, himg₂, hlow₂⟩
  intro k hk
  have hnn : 0 ≤ chiInv ψ ((k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁) :=
    (chiInv_mem_Ioo (himg₁ k hk)).1.le
  have hbd := norm_optValue_sub_le_of_suboptProb_le hr (π k) hnn (hprob₁ k hk)
  rwa [one_div_mul_eq_div]

end Case3LocalBounds

end Papers.arxiv_2607_11626
