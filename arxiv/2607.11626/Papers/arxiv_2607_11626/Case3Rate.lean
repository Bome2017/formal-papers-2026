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

public import Papers.arxiv_2607_11626.Case3

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Local Policy Convergence Rates for Case 3

Sections 3.3 and 4.8 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent Methods*,
`arXiv:2607.11626v1`): local policy convergence rates in Case 3 ($0 \in \mathrm{int}(\mathrm{dom}\,
\psi)$ and $1 \notin \mathrm{int}(\mathrm{dom}\,\psi)$) when $\mathcal{S}_{=1} \neq \varnothing$
and $\psi$ is $C^2$ with $\psi'' > 0$ on $\mathrm{int}(\mathrm{dom}\,\psi)$, covering both the
$\chi^{-1}$ rate on unique-optimal-action states $\mathcal{S}_{=1}$ and the two-regime
$(\mathcal{B}^*_s = \varnothing$ vs. $\mathcal{B}^*_s \neq \varnothing)$ $C^2$ policy-rate
analysis on multi-optimal-action states $\mathcal{S}_{>1}$.

## Main declarations

- `case3_policy_convergence_rate_eq1`: local $\chi^{-1}(k\eta(\Delta_{=1} - 2\sigma) + C_1)$
  policy convergence rate on $\mathcal{S}_{=1}$.
- `case3_policy_convergence_rate_gt1`: local $C^2$ policy convergence rate
  $\frac{U_s}{L_s} b^{\pi_k}_s + \frac{2\eta U_s}{L_s^2}(1 + |\mathcal{A}|)
  \sum_{t=k}^\infty \|V^* - V^{\pi_t}\|_\infty$ on $\mathcal{S}_{>1}$, handling both
  $\mathcal{B}^*_s = \varnothing$ and $\mathcal{B}^*_s \neq \varnothing$.
- `case3_policy_convergence_rate`: combined Case 3 local policy convergence rate sharing
  $(T_1, C_1)$ across $\mathcal{S}_{=1}$ and $\mathcal{S}_{>1}$ with $T_1 \le T_3$.

## Source correspondence

- `main.tex`:
  - `\label{thm:case-3-policy-convergence-rate}` (lines 795–809, 1457–1601):
    `case3_policy_convergence_rate_eq1`, `case3_policy_convergence_rate_gt1`,
    `case3_policy_convergence_rate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2607_11626

/-! ### Local Analytic and Limit Helpers for Case 3 Policy Rates -/

section Case3RateHelpers

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

private lemma case3_limit_props (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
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
    case3_policy_convergence hψ h3 hη hr hπ₀ hseq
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

omit [Fintype S] [Fintype A] [Nonempty A] in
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

private lemma case3_gt1_rate_of_bstar_nonempty
    (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
    (hc2 : ContDiffOn ℝ 2 (fun z ↦ (ψ z).toReal) (interior {x : ℝ | ψ x ≠ ⊤}))
    (hpos2 : ∀ x ∈ interior {x : ℝ | ψ x ≠ ⊤},
      0 < deriv (deriv (fun z ↦ (ψ z).toReal)) x)
    {η : ℝ} (hη : 0 < η) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π)
    (hsum : Summable (fun k ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖))
    {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    (hsub0 : ∀ s : S, ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (πInf s a').toReal = 0)
    {s : S}
    (hgt1_int : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
      (πInf s aStar).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    let CStar : Finset A :=
      (optActionSet P r hγ₀ hγ₁ s).filter fun aStar ↦ 0 < (πInf s aStar).toReal
    CStar.Nonempty →
    ∃ U_s > 0, ∃ L_s > 0, ∃ T₃ : ℕ, ∀ k ≥ T₃,
      ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
        (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s +
          (2 * η * U_s / L_s ^ 2) * (1 + (Fintype.card A : ℝ)) *
            ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ := by
  classical
  intro CStar hCStar_ne
  let BStar : Finset A :=
    (optActionSet P r hγ₀ hγ₁ s).filter fun aStar ↦ (πInf s aStar).toReal = 0
  let g : ℝ → ℝ := fun z ↦ (ψ z).toReal
  let g' : ℝ → ℝ := deriv g
  let err : ℕ → ℝ := fun j ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π j)‖
  have hsum_err : Summable err := hsum
  have hCStar_sub : CStar ⊆ optActionSet P r hγ₀ hγ₁ s := Finset.filter_subset _ _
  have hBStar_sub : BStar ⊆ optActionSet P r hγ₀ hγ₁ s := Finset.filter_subset _ _
  have hdisj : Disjoint CStar BStar := by
    rw [Finset.disjoint_left]
    intro a haC haB
    have h1 := (Finset.mem_filter.mp haC).2
    have h2 := (Finset.mem_filter.mp haB).2
    linarith
  have hunion : CStar ∪ BStar = optActionSet P r hγ₀ hγ₁ s := by
    ext a
    simp only [Finset.mem_union, CStar, BStar, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ha
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (πInf s a).toReal) with h0 | hpos
      · exact Or.inr ⟨ha, h0.symm⟩
      · exact Or.inl ⟨ha, hpos⟩
  have hC_pos : ∀ aStar ∈ CStar, 0 < (πInf s aStar).toReal := fun _ ha ↦
    (Finset.mem_filter.mp ha).2
  have hC_lt1 : ∀ aStar ∈ CStar, (πInf s aStar).toReal < 1 := fun aStar haStar ↦
    lt_one_of_notMem_interior hψ h3.2 (hgt1_int aStar (hCStar_sub haStar))
  have hB_zero : ∀ aB ∈ BStar, (πInf s aB).toReal = 0 := fun _ ha ↦
    (Finset.mem_filter.mp ha).2
  have hsum_C : ∑ aStar ∈ CStar, (πInf s aStar).toReal = 1 := by
    have hsum_opt : ∑ aStar ∈ optActionSet P r hγ₀ hγ₁ s, (πInf s aStar).toReal = 1 := by
      have hpart := (Finset.sum_add_sum_compl (optActionSet P r hγ₀ hγ₁ s)
        (fun a ↦ (πInf s a).toReal)).symm
      rw [PMF.sum_toReal_eq_one,
        Finset.sum_eq_zero (fun a ha ↦ hsub0 s a (Finset.mem_compl.mp ha)), add_zero] at hpart
      exact hpart.symm
    rw [← hsum_opt, ← hunion, Finset.sum_union hdisj,
      Finset.sum_eq_zero (fun a ha ↦ hB_zero a ha), add_zero]
  let mInf : ℝ := CStar.inf' hCStar_ne (fun aStar ↦ (πInf s aStar).toReal)
  let MInf : ℝ := CStar.sup' hCStar_ne (fun aStar ↦ (πInf s aStar).toReal)
  have hmInf_pos : 0 < mInf := by
    obtain ⟨aMin, haMin, hmin⟩ := Finset.exists_mem_eq_inf' hCStar_ne
      (fun aStar ↦ (πInf s aStar).toReal)
    dsimp only [mInf]; rw [hmin]; exact hC_pos aMin haMin
  have hMInf_lt1 : MInf < 1 := by
    obtain ⟨aMax, haMax, hmax⟩ := Finset.exists_mem_eq_sup' hCStar_ne
      (fun aStar ↦ (πInf s aStar).toReal)
    dsimp only [MInf]; rw [hmax]; exact hC_lt1 aMax haMax
  have hm_le_M : mInf ≤ MInf := by
    obtain ⟨a₀, ha₀⟩ := hCStar_ne
    exact (Finset.inf'_le (fun a ↦ (πInf s a).toReal) ha₀).trans
      (Finset.le_sup' (fun a ↦ (πInf s a).toReal) ha₀)
  obtain ⟨ε, hε, hIoo_sub⟩ := exists_pos_Ioo_neg_subset_interior_dom hψ h3.1
  let ϱ : ℝ := (1 / 2 : ℝ) * min ε (1 - MInf)
  have hϱ_pos : 0 < ϱ := mul_pos (by norm_num) (lt_min hε (sub_pos.mpr hMInf_lt1))
  let Is : Set ℝ := Set.Icc (-ϱ) (MInf + ϱ)
  have hneg_lt_M : -ϱ ≤ MInf + ϱ := by linarith
  have hIs_int : Is ⊆ interior {x : ℝ | ψ x ≠ ⊤} := by
    refine fun x hx ↦ hIoo_sub ⟨?_, ?_⟩
    · have hle : ϱ ≤ ε / 2 := by dsimp only [ϱ]; linarith [min_le_left ε (1 - MInf)]
      linarith [hx.1]
    · have hle : ϱ ≤ (1 - MInf) / 2 := by dsimp only [ϱ]; linarith [min_le_right ε (1 - MInf)]
      linarith [hx.2]
  have hmono_Is : StrictMonoOn g' Is := hψ.strictMonoOn_deriv_interior.mono hIs_int
  have hcont_Is : ContinuousOn g' Is := hψ.continuousOn_deriv_interior.mono hIs_int
  obtain ⟨U_s, hUs_pos, L_s, hLs_pos, hLs_le_Us, hbilip⟩ :=
    c2_bilipschitz_on_Icc isOpen_interior hc2 hpos2 hneg_lt_M hIs_int
  have h0_Is : (0 : ℝ) ∈ Is := ⟨by linarith, by linarith⟩
  have hmInf_Is : mInf ∈ Is := ⟨by linarith, by linarith⟩
  have hMInf_Is : MInf ∈ Is := ⟨by linarith, by linarith⟩
  let δ : ℝ := min (g' mInf - g' (-ϱ)) (g' (MInf + ϱ) - g' MInf)
  have hδ_pos : 0 < δ :=
    lt_min
      (sub_pos.mpr (hmono_Is (Set.left_mem_Icc.mpr hneg_lt_M) hmInf_Is (by linarith)))
      (sub_pos.mpr (hmono_Is hMInf_Is (Set.right_mem_Icc.mpr hneg_lt_M) (by linarith)))
  let ϱC : ℝ := min ϱ (mInf / 2)
  have hϱC_pos : 0 < ϱC := lt_min hϱ_pos (half_pos hmInf_pos)
  have hlim_g' : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
      Tendsto (fun k ↦ g' (π k s aStar).toReal) atTop (𝓝 (g' (πInf s aStar).toReal)) := by
    intro aStar haStar
    exact ((hψ.continuousOn_deriv_interior _ (hgt1_int aStar haStar)).continuousAt
      (isOpen_interior.mem_nhds (hgt1_int aStar haStar))).tendsto.comp (hlim s aStar)
  have hev_C : ∀ aStar ∈ CStar,
      ∃ T : ℕ, ∀ k ≥ T, |(π k s aStar).toReal - (πInf s aStar).toReal| ≤ ϱC := by
    intro aStar _
    obtain ⟨T, hT⟩ := ((hlim s aStar).eventually
      (Metric.closedBall_mem_nhds _ hϱC_pos)).exists_forall_of_atTop
    exact ⟨T, fun k hk ↦ by simpa only [Metric.mem_closedBall, Real.dist_eq] using hT k hk⟩
  choose T_C hT_C using hev_C
  have hev_c : ∀ aStar ∈ CStar,
      ∃ T : ℕ, ∀ k ≥ T, |g' (π k s aStar).toReal - g' (πInf s aStar).toReal| ≤ δ / 2 := by
    intro aStar haStar
    obtain ⟨T, hT⟩ := ((hlim_g' aStar (hCStar_sub haStar)).eventually
      (Metric.closedBall_mem_nhds _ (half_pos hδ_pos))).exists_forall_of_atTop
    exact ⟨T, fun k hk ↦ by simpa only [Metric.mem_closedBall, Real.dist_eq] using hT k hk⟩
  choose T_c hT_c using hev_c
  have hev_B : ∀ aB ∈ BStar, ∃ T : ℕ, ∀ k ≥ T, (π k s aB).toReal ≤ ϱ := by
    intro aB haB
    have htend : Tendsto (fun k ↦ (π k s aB).toReal) atTop (𝓝 0) := by
      simpa only [hB_zero aB haB] using hlim s aB
    exact (htend.eventually (Iic_mem_nhds hϱ_pos)).exists_forall_of_atTop
  choose T_B hT_B using hev_B
  let T_C_max : ℕ :=
    CStar.attach.sup' (Finset.attach_nonempty_iff.mpr hCStar_ne) fun x ↦ T_C x.1 x.2
  let T_c_max : ℕ :=
    CStar.attach.sup' (Finset.attach_nonempty_iff.mpr hCStar_ne) fun x ↦ T_c x.1 x.2
  let T_B_max : ℕ := BStar.attach.sup fun x ↦ T_B x.1 x.2
  let T₃ : ℕ := max (max T_C_max T_c_max) T_B_max
  have hT_C_all : ∀ k ≥ T₃, ∀ aStar ∈ CStar,
      |(π k s aStar).toReal - (πInf s aStar).toReal| ≤ ϱC := by
    intro k hk aStar haStar
    have hle1 := Finset.le_sup' (fun x : {x // x ∈ CStar} ↦ T_C x.1 x.2)
      (Finset.mem_attach _ ⟨aStar, haStar⟩)
    exact hT_C aStar haStar k ((hle1.trans (le_max_left _ _)).trans ((le_max_left _ _).trans hk))
  have hT_c_all : ∀ k ≥ T₃, ∀ aStar ∈ CStar,
      |g' (π k s aStar).toReal - g' (πInf s aStar).toReal| ≤ δ / 2 := by
    intro k hk aStar haStar
    have hle1 := Finset.le_sup' (fun x : {x // x ∈ CStar} ↦ T_c x.1 x.2)
      (Finset.mem_attach _ ⟨aStar, haStar⟩)
    exact hT_c aStar haStar k ((hle1.trans (le_max_right _ _)).trans ((le_max_left _ _).trans hk))
  have hT_B_all : ∀ k ≥ T₃, ∀ aB ∈ BStar, (π k s aB).toReal ≤ ϱ := by
    intro k hk aB haB
    have hle1 := Finset.le_sup (f := fun x : {x // x ∈ BStar} ↦ T_B x.1 x.2)
      (Finset.mem_attach _ ⟨aB, haB⟩)
    exact hT_B aB haB k (hle1.trans ((le_max_right _ _).trans hk))
  have hC_pos_k : ∀ k ≥ T₃, ∀ aStar ∈ CStar, 0 < (π k s aStar).toReal := by
    intro k hk aStar haStar
    have hdist := (abs_le.mp (hT_C_all k hk aStar haStar)).1
    have h1 : mInf ≤ (πInf s aStar).toReal := Finset.inf'_le (fun a ↦ (πInf s a).toReal) haStar
    have h2 : ϱC ≤ mInf / 2 := min_le_right _ _
    linarith
  have hπInf_Is : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s, (πInf s aStar).toReal ∈ Is := by
    intro aStar haStar
    rw [← hunion, Finset.mem_union] at haStar
    rcases haStar with haC | haB
    · have h1 : mInf ≤ (πInf s aStar).toReal := Finset.inf'_le (fun a ↦ (πInf s a).toReal) haC
      have h2 : (πInf s aStar).toReal ≤ MInf := Finset.le_sup' (fun a ↦ (πInf s a).toReal) haC
      exact ⟨by linarith, by linarith⟩
    · rw [hB_zero aStar haB]; exact h0_Is
  have hπk_C_Is : ∀ k ≥ T₃, ∀ aStar ∈ CStar, (π k s aStar).toReal ∈ Is := by
    intro k hk aStar haStar
    have hdist := abs_le.mp (hT_C_all k hk aStar haStar)
    have h1 : ϱC ≤ ϱ := min_le_left _ _
    have h2 : (πInf s aStar).toReal ≤ MInf := Finset.le_sup' (fun a ↦ (πInf s a).toReal) haStar
    exact ⟨by linarith [ENNReal.toReal_nonneg (a := π k s aStar)], by linarith⟩
  have hπk_B_Is : ∀ k ≥ T₃, ∀ aB ∈ BStar, (π k s aB).toReal ∈ Is := fun k hk aB haB ↦
    ⟨by linarith [ENNReal.toReal_nonneg (a := π k s aB)],
      (hT_B_all k hk aB haB).trans (by linarith)⟩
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
      (2 * η * U_s / L_s ^ 2) * (1 + (Fintype.card A : ℝ)) * S_k := by positivity
  have hB_coord_bd : ∀ aB ∈ BStar, (π k s aB).toReal ≤ (2 * η / L_s) * S_k := by
    intro aB haB
    have hex_ak : ∃ aStar ∈ CStar, (π k s aStar).toReal ≤ (πInf s aStar).toReal := by
      by_contra hnone
      push Not at hnone
      have hlt_sum : ∑ aHat ∈ CStar, (πInf s aHat).toReal <
          ∑ aHat ∈ CStar, (π k s aHat).toReal :=
        Finset.sum_lt_sum (fun aHat haHat ↦ (hnone aHat haHat).le)
          ⟨Classical.choose hCStar_ne, Classical.choose_spec hCStar_ne,
            hnone _ (Classical.choose_spec hCStar_ne)⟩
      have hle1 : ∑ aHat ∈ CStar, (π k s aHat).toReal ≤ 1 := by
        rw [← PMF.sum_toReal_eq_one (π k s)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
      linarith [hsum_C]
    obtain ⟨ak, hak_mem, hak_le⟩ := hex_ak
    have hstep_B : ∀ j ≥ T₃,
        g' (π (j + 1) s ak).toReal - g' (π (j + 1) s aB).toReal ≤
          g' (π j s ak).toReal - g' (π j s aB).toReal + 2 * η * err j := by
      intro j hj
      obtain ⟨ν, lam, hlam0, hlam_cs, hkkt⟩ := kkt_of_isPMDSeq hψ hπ₀ hseq j s
      have hak_pos : 0 < (π (j + 1) s ak).toReal := hC_pos_k (j + 1) (by omega) ak hak_mem
      have hlam_ak : lam ak = 0 := (mul_eq_zero.mp (hlam_cs ak)).resolve_left hak_pos.ne'
      have h1 := hkkt ak
      have h2 := hkkt aB
      change g' (π (j + 1) s ak).toReal =
        g' (π j s ak).toReal + η * policyActionVal P r hγ₀ hγ₁ (π j) s ak + lam ak + ν at h1
      change g' (π (j + 1) s aB).toReal =
        g' (π j s aB).toReal + η * policyActionVal P r hγ₀ hγ₁ (π j) s aB + lam aB + ν at h2
      have hbd1 := abs_le.mp (abs_policyActionVal_sub_le P r hγ₀ hγ₁ (π j) s ak)
      have hbd2 := abs_le.mp (abs_policyActionVal_sub_le P r hγ₀ hγ₁ (π j) s aB)
      have hv1 := (mem_optActionSet_iff P r hγ₀ hγ₁).mp (hCStar_sub hak_mem)
      have hv2 := (mem_optActionSet_iff P r hγ₀ hγ₁).mp (hBStar_sub haB)
      have hq_le : policyActionVal P r hγ₀ hγ₁ (π j) s ak -
          policyActionVal P r hγ₀ hγ₁ (π j) s aB ≤ 2 * err j := by
        dsimp only [err]; linarith
      have hmul := mul_le_mul_of_nonneg_left hq_le hη.le
      linarith [hlam0 aB]
    have htele_B : ∀ m : ℕ,
        g' (π k s aB).toReal ≤ g' (π k s ak).toReal +
          (g' (π (k + m) s aB).toReal - g' (π (k + m) s ak).toReal) +
          2 * η * ∑ t ∈ Finset.range m, err (k + t) := by
      intro m
      have hind (m : ℕ) :
          g' (π (k + m) s ak).toReal - g' (π (k + m) s aB).toReal ≤
            g' (π k s ak).toReal - g' (π k s aB).toReal +
              2 * η * ∑ t ∈ Finset.range m, err (k + t) := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [← add_assoc, Finset.sum_range_succ, mul_add]
          linarith [hstep_B (k + m) (by omega)]
      linarith [hind m]
    have hlhs_tend : Tendsto (fun _ : ℕ ↦ g' (π k s aB).toReal) atTop
        (𝓝 (g' (π k s aB).toReal)) := tendsto_const_nhds
    have hrhs_tend : Tendsto (fun m : ℕ ↦ g' (π k s ak).toReal +
          (g' (π (k + m) s aB).toReal - g' (π (k + m) s ak).toReal) +
          2 * η * ∑ t ∈ Finset.range m, err (k + t)) atTop
        (𝓝 (g' (π k s ak).toReal + (g' (πInf s aB).toReal - g' (πInf s ak).toReal) +
          2 * η * S_k)) := by
      have h1 : Tendsto (fun m : ℕ ↦ g' (π (k + m) s aB).toReal) atTop
          (𝓝 (g' (πInf s aB).toReal)) :=
        ((hlim_g' aB (hBStar_sub haB)).comp (tendsto_add_atTop_nat k)).congr
          fun m ↦ by dsimp only [Function.comp_apply]; rw [add_comm m k]
      have h2 : Tendsto (fun m : ℕ ↦ g' (π (k + m) s ak).toReal) atTop
          (𝓝 (g' (πInf s ak).toReal)) :=
        ((hlim_g' ak (hCStar_sub hak_mem)).comp (tendsto_add_atTop_nat k)).congr
          fun m ↦ by dsimp only [Function.comp_apply]; rw [add_comm m k]
      have h3sum := (hsum_shift.hasSum.tendsto_sum_nat).const_mul (2 * η)
      exact (tendsto_const_nhds.add (h1.sub h2)).add h3sum
    have hlim_B : g' (π k s aB).toReal ≤
        g' (π k s ak).toReal + (g' (πInf s aB).toReal - g' (πInf s ak).toReal) + 2 * η * S_k :=
      le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall htele_B)
    have hak_g'_le : g' (π k s ak).toReal ≤ g' (πInf s ak).toReal :=
      deriv_le_deriv_of_mem_interior hψ (hseq.mem_interior hψ hπ₀ k s ak)
        (hgt1_int ak (hCStar_sub hak_mem)) hak_le
    have hB_g'_diff : g' (π k s aB).toReal - g' (πInf s aB).toReal ≤ 2 * η * S_k := by linarith
    have hB_g'_nn : 0 ≤ g' (π k s aB).toReal - g' (πInf s aB).toReal := by
      rw [hB_zero aB haB, sub_nonneg]
      exact deriv_le_deriv_of_mem_interior hψ h3.1 (hseq.mem_interior hψ hπ₀ k s aB)
        ENNReal.toReal_nonneg
    have hbilip_B := (hbilip _ (hπk_B_Is k hk aB haB) _ (hπInf_Is aB (hBStar_sub haB))).1
    have hB_eq : (π k s aB).toReal = |(π k s aB).toReal - (πInf s aB).toReal| := by
      rw [hB_zero aB haB, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hg'_abs : |g' (π k s aB).toReal - g' (πInf s aB).toReal| ≤ 2 * η * S_k := by
      rwa [abs_of_nonneg hB_g'_nn]
    rw [hB_eq, show (2 * η / L_s) * S_k = (2 * η * S_k) / L_s by ring, le_div_iff₀' hLs_pos]
    exact hbilip_B.trans hg'_abs
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun a ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases ha_opt : a ∈ optActionSet P r hγ₀ hγ₁ s
  · rw [← hunion, Finset.mem_union] at ha_opt
    rcases ha_opt with haC | haB
    · let d : A → ℕ → ℝ := fun aTilde j ↦
        policyActionVal P r hγ₀ hγ₁ (π j) s a - policyActionVal P r hγ₀ hγ₁ (π j) s aTilde
      have hd_bd : ∀ aTilde ∈ CStar, ∀ j : ℕ, |d aTilde j| ≤ 2 * err j := by
        intro aTilde haTilde j
        have hbd1 := abs_policyActionVal_sub_le P r hγ₀ hγ₁ (π j) s a
        have hbd2 := abs_policyActionVal_sub_le P r hγ₀ hγ₁ (π j) s aTilde
        have hv1 := (mem_optActionSet_iff P r hγ₀ hγ₁).mp (hCStar_sub haC)
        have hv2 := (mem_optActionSet_iff P r hγ₀ hγ₁).mp (hCStar_sub haTilde)
        dsimp only [d]
        rw [show policyActionVal P r hγ₀ hγ₁ (π j) s a -
            policyActionVal P r hγ₀ hγ₁ (π j) s aTilde =
            (optActionVal P r hγ₀ hγ₁ s aTilde - policyActionVal P r hγ₀ hγ₁ (π j) s aTilde) -
            (optActionVal P r hγ₀ hγ₁ s a - policyActionVal P r hγ₀ hγ₁ (π j) s a) by linarith]
        exact (abs_sub _ _).trans (by linarith)
      have hd_sum : ∀ aTilde ∈ CStar, Summable (fun t ↦ d aTilde (k + t)) := by
        intro aTilde haTilde
        have hs0 : Summable (fun t ↦ |d aTilde t|) :=
          Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hd_bd aTilde haTilde)
            (hsum_err.mul_left 2)
        have h1 : Summable (fun t ↦ d aTilde (t + k)) := (summable_nat_add_iff k).mpr hs0.of_abs
        have heq : (fun t ↦ d aTilde (t + k)) = (fun t ↦ d aTilde (k + t)) :=
          funext fun t ↦ by rw [add_comm t k]
        rwa [← heq]
      let e_k : A → ℝ := fun aTilde ↦ ∑' t : ℕ, d aTilde (k + t)
      have he_bd : ∀ aTilde ∈ CStar, |e_k aTilde| ≤ 2 * S_k := by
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
      have hstep_id : ∀ aTilde ∈ CStar, ∀ j ≥ T₃,
          g' (π (j + 1) s a).toReal - g' (π (j + 1) s aTilde).toReal =
            (g' (π j s a).toReal - g' (π j s aTilde).toReal) + η * d aTilde j := by
        intro aTilde haTilde j hj
        obtain ⟨ν, lam, _, hlam_cs, hkkt⟩ := kkt_of_isPMDSeq hψ hπ₀ hseq j s
        have ha_pos : 0 < (π (j + 1) s a).toReal := hC_pos_k (j + 1) (by omega) a haC
        have haT_pos : 0 < (π (j + 1) s aTilde).toReal := hC_pos_k (j + 1) (by omega) aTilde haTilde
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
      have htele : ∀ aTilde ∈ CStar, ∀ m : ℕ,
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
      have hg'_eq : ∀ aTilde ∈ CStar,
          g' (π k s aTilde).toReal = g' (πInf s aTilde).toReal + c_k + η * e_k aTilde := by
        intro aTilde haTilde
        have hlhs : Tendsto (fun m : ℕ ↦
              g' (π (k + m) s a).toReal - g' (π (k + m) s aTilde).toReal)
            atTop (𝓝 (g' (πInf s a).toReal - g' (πInf s aTilde).toReal)) := by
          have h1 : Tendsto (fun m : ℕ ↦ g' (π (k + m) s a).toReal) atTop
              (𝓝 (g' (πInf s a).toReal)) :=
            ((hlim_g' a (hCStar_sub haC)).comp (tendsto_add_atTop_nat k)).congr
              fun m ↦ by dsimp only [Function.comp_apply]; rw [add_comm m k]
          have h2 : Tendsto (fun m : ℕ ↦ g' (π (k + m) s aTilde).toReal) atTop
              (𝓝 (g' (πInf s aTilde).toReal)) :=
            ((hlim_g' aTilde (hCStar_sub haTilde)).comp (tendsto_add_atTop_nat k)).congr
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
      have hck_bd : |c_k| ≤ δ / 2 := hT_c_all k hk a haC
      have hu_img : ∀ aHat ∈ CStar, g' (πInf s aHat).toReal + c_k ∈ g' '' Is := by
        intro aHat haHat
        have h1 : g' mInf ≤ g' (πInf s aHat).toReal :=
          hmono_Is.monotoneOn hmInf_Is (hπInf_Is aHat (hCStar_sub haHat))
            (Finset.inf'_le (fun b ↦ (πInf s b).toReal) haHat)
        have h2 : g' (πInf s aHat).toReal ≤ g' MInf :=
          hmono_Is.monotoneOn (hπInf_Is aHat (hCStar_sub haHat)) hMInf_Is
            (Finset.le_sup' (fun b ↦ (πInf s b).toReal) haHat)
        have hlo : g' (-ϱ) ≤ g' (πInf s aHat).toReal + c_k := by
          have := min_le_left (g' mInf - g' (-ϱ)) (g' (MInf + ϱ) - g' MInf)
          linarith [(abs_le.mp hck_bd).1]
        have hhi : g' (πInf s aHat).toReal + c_k ≤ g' (MInf + ϱ) := by
          have := min_le_right (g' mInf - g' (-ϱ)) (g' (MInf + ϱ) - g' MInf)
          linarith [(abs_le.mp hck_bd).2]
        exact intermediate_value_Icc hneg_lt_M hcont_Is ⟨hlo, hhi⟩
      let u : A → ℝ := fun aHat ↦ strictMonoInv Is g' (g' (πInf s aHat).toReal + c_k)
      have hu_mem : ∀ aHat ∈ CStar, u aHat ∈ Is := fun aHat haHat ↦
        strictMonoInv_mem (hu_img aHat haHat)
      have hu_eq : ∀ aHat ∈ CStar, g' (u aHat) = g' (πInf s aHat).toReal + c_k :=
        fun aHat haHat ↦ apply_strictMonoInv (hu_img aHat haHat)
      let termI : ℝ := ∑ aHat ∈ CStar, ((πInf s aHat).toReal - u aHat)
      let termII : ℝ := ∑ aTilde ∈ CStar, (u aTilde - (π k s aTilde).toReal)
      let termIII : ℝ := ∑ aB ∈ BStar, (π k s aB).toReal
      have hb_eq : suboptProb P r hγ₀ hγ₁ (π k) s = termI + termII - termIII := by
        rw [suboptProb_eq_one_sub_sum_opt, ← hsum_C, ← hunion, Finset.sum_union hdisj]
        dsimp only [termI, termII, termIII]
        simp_rw [Finset.sum_sub_distrib]
        ring
      have htermI_abs : |termI| = ∑ aHat ∈ CStar, |(πInf s aHat).toReal - u aHat| := by
        rcases le_or_gt 0 c_k with hck0 | hck0
        · have hle : ∀ aHat ∈ CStar, (πInf s aHat).toReal ≤ u aHat := fun aHat haHat ↦ by
            rw [← hmono_Is.le_iff_le (hπInf_Is aHat (hCStar_sub haHat)) (hu_mem aHat haHat),
              hu_eq aHat haHat]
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
        · have hle : ∀ aHat ∈ CStar, u aHat ≤ (πInf s aHat).toReal := fun aHat haHat ↦ by
            rw [← hmono_Is.le_iff_le (hu_mem aHat haHat) (hπInf_Is aHat (hCStar_sub haHat)),
              hu_eq aHat haHat]
            linarith
          rw [abs_of_nonneg (Finset.sum_nonneg fun aHat haHat ↦ sub_nonneg.mpr (hle aHat haHat))]
          exact Finset.sum_congr rfl fun aHat haHat ↦
            (abs_of_nonneg (sub_nonneg.mpr (hle aHat haHat))).symm
      have htermI_lb : (CStar.card : ℝ) * (|c_k| / U_s) ≤ |termI| := by
        rw [htermI_abs]
        calc (CStar.card : ℝ) * (|c_k| / U_s)
            = ∑ _aHat ∈ CStar, (|c_k| / U_s) := by simp
          _ ≤ ∑ aHat ∈ CStar, |(πInf s aHat).toReal - u aHat| := by
              refine Finset.sum_le_sum fun aHat haHat ↦ ?_
              have hlip := (hbilip _ (hπInf_Is aHat (hCStar_sub haHat)) _ (hu_mem aHat haHat)).2
              dsimp only [g', g] at hu_eq
              rw [hu_eq aHat haHat,
                show deriv (fun z ↦ (ψ z).toReal) (πInf s aHat).toReal -
                  (deriv (fun z ↦ (ψ z).toReal) (πInf s aHat).toReal + c_k) = -c_k by ring,
                abs_neg] at hlip
              exact (div_le_iff₀' hUs_pos).mpr hlip
      have htermII_ub : |termII| ≤ (CStar.card : ℝ) * ((2 * η / L_s) * S_k) := by
        calc |termII|
            ≤ ∑ aTilde ∈ CStar, |u aTilde - (π k s aTilde).toReal| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _aTilde ∈ CStar, (2 * η / L_s) * S_k := by
              refine Finset.sum_le_sum fun aTilde haTilde ↦ ?_
              have hlip := (hbilip _ (hu_mem aTilde haTilde) _ (hπk_C_Is k hk aTilde haTilde)).1
              dsimp only [g', g] at hu_eq hg'_eq
              rw [hu_eq aTilde haTilde, hg'_eq aTilde haTilde,
                show deriv (fun z ↦ (ψ z).toReal) (πInf s aTilde).toReal + c_k -
                  (deriv (fun z ↦ (ψ z).toReal) (πInf s aTilde).toReal + c_k +
                    η * e_k aTilde) = -(η * e_k aTilde) by ring,
                abs_neg, abs_mul, abs_of_pos hη] at hlip
              have he2 : L_s * |u aTilde - (π k s aTilde).toReal| ≤ 2 * η * S_k :=
                hlip.trans
                  ((mul_le_mul_of_nonneg_left (he_bd aTilde haTilde) hη.le).trans_eq (by ring))
              rw [show (2 * η / L_s) * S_k = (2 * η * S_k) / L_s by ring, le_div_iff₀ hLs_pos]
              linarith
          _ = (CStar.card : ℝ) * ((2 * η / L_s) * S_k) := by simp
      have htermIII_ub : termIII ≤ (BStar.card : ℝ) * ((2 * η / L_s) * S_k) := by
        calc termIII = ∑ aB ∈ BStar, (π k s aB).toReal := rfl
          _ ≤ ∑ _aB ∈ BStar, (2 * η / L_s) * S_k :=
              Finset.sum_le_sum fun aB haB ↦ hB_coord_bd aB haB
          _ = (BStar.card : ℝ) * ((2 * η / L_s) * S_k) := by simp
      have hcard_ge1 : (1 : ℝ) ≤ (CStar.card : ℝ) := by exact_mod_cast hCStar_ne.card_pos
      have hcard_pos : (0 : ℝ) < (CStar.card : ℝ) := by linarith
      have hCB_card : (CStar.card : ℝ) + (BStar.card : ℝ) ≤
          (CStar.card : ℝ) * (1 + (Fintype.card A : ℝ)) := by
        have hdisj_card : CStar.card + BStar.card ≤ Fintype.card A := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_univ _
        have hleA : (CStar.card : ℝ) + (BStar.card : ℝ) ≤ (Fintype.card A : ℝ) := by
          exact_mod_cast hdisj_card
        have hA_le : (Fintype.card A : ℝ) ≤ (CStar.card : ℝ) * (1 + (Fintype.card A : ℝ)) := by
          calc (Fintype.card A : ℝ) ≤ 1 + (Fintype.card A : ℝ) := by linarith
            _ ≤ (CStar.card : ℝ) * (1 + (Fintype.card A : ℝ)) :=
                le_mul_of_one_le_left (by positivity) hcard_ge1
        exact hleA.trans hA_le
      have hI_le : |termI| ≤ suboptProb P r hγ₀ hγ₁ (π k) s + |termII| + termIII := by
        have htermIII_nn : 0 ≤ termIII := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        rw [show termI = suboptProb P r hγ₀ hγ₁ (π k) s + termIII - termII by linarith [hb_eq]]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (add_nonneg hb_nn htermIII_nn)]
        linarith
      have hmul_le : (CStar.card : ℝ) * (|c_k| / U_s) ≤
          (CStar.card : ℝ) * (suboptProb P r hγ₀ hγ₁ (π k) s +
            (2 * η / L_s) * (1 + (Fintype.card A : ℝ)) * S_k) := by
        have hηS_nn : 0 ≤ (2 * η / L_s) * S_k := by positivity
        calc (CStar.card : ℝ) * (|c_k| / U_s)
            ≤ |termI| := htermI_lb
          _ ≤ suboptProb P r hγ₀ hγ₁ (π k) s + |termII| + termIII := hI_le
          _ ≤ (CStar.card : ℝ) * suboptProb P r hγ₀ hγ₁ (π k) s +
                ((CStar.card : ℝ) + (BStar.card : ℝ)) * ((2 * η / L_s) * S_k) := by
              have h1 := le_mul_of_one_le_left hb_nn hcard_ge1
              linarith [htermII_ub, htermIII_ub]
          _ ≤ (CStar.card : ℝ) * suboptProb P r hγ₀ hγ₁ (π k) s +
                ((CStar.card : ℝ) * (1 + (Fintype.card A : ℝ))) * ((2 * η / L_s) * S_k) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hCB_card hηS_nn)
          _ = (CStar.card : ℝ) *
                (suboptProb P r hγ₀ hγ₁ (π k) s +
                  (2 * η / L_s) * (1 + (Fintype.card A : ℝ)) * S_k) := by ring
      have hck_ub : |c_k| ≤ U_s * suboptProb P r hγ₀ hγ₁ (π k) s +
          (2 * η * U_s / L_s) * (1 + (Fintype.card A : ℝ)) * S_k := by
        have h1 := (div_le_iff₀ hUs_pos).mp (le_of_mul_le_mul_left hmul_le hcard_pos)
        calc |c_k| ≤ (suboptProb P r hγ₀ hγ₁ (π k) s +
              (2 * η / L_s) * (1 + (Fintype.card A : ℝ)) * S_k) * U_s := h1
          _ = U_s * suboptProb P r hγ₀ hγ₁ (π k) s +
              (2 * η * U_s / L_s) * (1 + (Fintype.card A : ℝ)) * S_k := by ring
      have hcoord : |(π k s a).toReal - (πInf s a).toReal| ≤ |c_k| / L_s :=
        (le_div_iff₀' hLs_pos).mpr
          (hbilip _ (hπk_C_Is k hk a haC) _ (hπInf_Is a (hCStar_sub haC))).1
      calc |(π k s a).toReal - (πInf s a).toReal|
          ≤ |c_k| / L_s := hcoord
        _ ≤ (U_s * suboptProb P r hγ₀ hγ₁ (π k) s +
              (2 * η * U_s / L_s) * (1 + (Fintype.card A : ℝ)) * S_k) / L_s :=
            div_le_div_of_nonneg_right hck_ub hLs_pos.le
        _ = (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s +
              (2 * η * U_s / L_s ^ 2) * (1 + (Fintype.card A : ℝ)) * S_k := by
            field_simp [hLs_pos.ne']
    · rw [hB_zero a haB, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      have hratio : 1 ≤ U_s / L_s := (one_le_div hLs_pos).mpr hLs_le_Us
      have hcardA : (1 : ℝ) ≤ 1 + (Fintype.card A : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]
      have hprod_ge1 : 1 ≤ (U_s / L_s) * (1 + (Fintype.card A : ℝ)) :=
        hratio.trans (le_mul_of_one_le_right (by positivity) hcardA)
      have htail_le : (2 * η / L_s) * S_k ≤
          (2 * η * U_s / L_s ^ 2) * (1 + (Fintype.card A : ℝ)) * S_k := by
        calc (2 * η / L_s) * S_k
            ≤ ((2 * η / L_s) * S_k) * ((U_s / L_s) * (1 + (Fintype.card A : ℝ))) :=
              le_mul_of_one_le_right (by positivity) hprod_ge1
          _ = (2 * η * U_s / L_s ^ 2) * (1 + (Fintype.card A : ℝ)) * S_k := by
              field_simp [hLs_pos.ne']
      have hb_term_nn : 0 ≤ (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s := by positivity
      linarith [hB_coord_bd a haB]
  · rw [hsub0 s a ha_opt, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle_b := le_suboptProb_of_notMem P r hγ₀ hγ₁ (π k) ha_opt
    have hratio : 1 ≤ U_s / L_s := (one_le_div hLs_pos).mpr hLs_le_Us
    have htail_nn : 0 ≤ (2 * η * U_s / L_s ^ 2) * (1 + (Fintype.card A : ℝ)) * S_k := by
      positivity
    calc (π k s a).toReal ≤ suboptProb P r hγ₀ hγ₁ (π k) s := hle_b
      _ ≤ (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s := le_mul_of_one_le_left hb_nn hratio
      _ ≤ (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s +
            (2 * η * U_s / L_s ^ 2) * (1 + (Fintype.card A : ℝ)) * S_k :=
          le_add_of_nonneg_right htail_nn

end Case3RateHelpers

/-! ### Local Policy Convergence Rates for Case 3 (Theorem 3.15) -/

section Case3PolicyRate

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

/-- Local policy convergence rate in Case 3 on $\mathcal{S}_{=1}$: when
$\mathcal{S}_{=1} \neq \varnothing$, for every $\sigma \in (0, \Delta / 2)$ there exist
$T_1 \ge T(\sigma)$ and $C_1 \in \mathbb{R}$ such that for all $k \ge T_1$ and
$s \in \mathcal{S}_{=1}$, $\|\pi_k(\cdot \mid s) - \pi_\infty(\cdot \mid s)\|_\infty \le
b^{\pi_k}_s \le \chi^{-1}(k\eta(\Delta_{=1} - 2\sigma) + C_1)$, together with the matching
value-error upper bound. -/
theorem case3_policy_convergence_rate_eq1 (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ)
      (suboptGap P r hγ₀ hγ₁ (nontrivialStates_nonempty_of_statesEq1 h3.2 hπ₀ hS₁) / 2)) :
    ∃ T₁ : ℕ, ∃ C₁ : ℝ,
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₁ ∧
      (∀ k ≥ T₁, (k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁ ∈
        chiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₁, ∀ s ∈ statesEq1 P r hγ₀ hγ₁,
        ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤ suboptProb P r hγ₀ hγ₁ (π k) s ∧
        suboptProb P r hγ₀ hγ₁ (π k) s ≤
          chiInv ψ ((k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁)) ∧
      (∀ k ≥ T₁, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
        (1 / (1 - γ) ^ 2) *
          chiInv ψ ((k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁)) := by
  obtain ⟨_, hsub0, heq1, _⟩ := case3_limit_props hψ h3 hη hr hπ₀ hseq hlim
  obtain ⟨T₁, _, C₁, _, hT₁, _, himg₁, hprob₁, hval₁, _, _⟩ :=
    case3_local_value_bounds hψ h3 hη hr hS₁ hπ₀ hseq hσ
  refine ⟨T₁, C₁, hT₁, himg₁, fun k hk s hs ↦ ⟨?_, hprob₁ k hk s⟩, hval₁⟩
  exact norm_sub_piInf_le_suboptProb_of_statesEq1 (hsub0 s) (heq1 s hs) hs

/-- Local policy convergence rate in Case 3 on $\mathcal{S}_{>1}$: if $\psi$ is $C^2$ with
$\psi'' > 0$ on $\mathrm{int}(\mathrm{dom}\,\psi)$, then for every $s \in \mathcal{S}_{>1}$,
there exist $U_s, L_s > 0$ and $T_3 \in \mathbb{N}$ such that for all $k \ge T_3$,
$\|\pi_k(\cdot \mid s) - \pi_\infty(\cdot \mid s)\|_\infty \le
\frac{U_s}{L_s} b^{\pi_k}_s + \frac{2\eta U_s}{L_s^2}(1 + |\mathcal{A}|)
\sum_{t=k}^\infty \|V^* - V^{\pi_t}\|_\infty$. -/
theorem case3_policy_convergence_rate_gt1 (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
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
          (2 * η * U_s / L_s ^ 2) * (1 + (Fintype.card A : ℝ)) *
            ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ := by
  classical
  have hsum := case3_summable_value_error hψ h3 hη hr hπ₀ hseq
  obtain ⟨_, hsub0, _, hgt1⟩ := case3_limit_props hψ h3 hη hr hπ₀ hseq hlim
  let CStar : Finset A :=
    (optActionSet P r hγ₀ hγ₁ s).filter fun aStar ↦ 0 < (πInf s aStar).toReal
  let BStar : Finset A :=
    (optActionSet P r hγ₀ hγ₁ s).filter fun aStar ↦ (πInf s aStar).toReal = 0
  by_cases hB : BStar.Nonempty
  · have hCStar_ne : CStar.Nonempty := by
      by_contra hC_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hC_empty
      have hzero_opt : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s, (πInf s aStar).toReal = 0 := by
        intro aStar haStar
        by_contra hne
        have hpos : 0 < (πInf s aStar).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
        have hmem : aStar ∈ CStar := Finset.mem_filter.mpr ⟨haStar, hpos⟩
        rw [hC_empty] at hmem
        exact Finset.notMem_empty _ hmem
      have hsum_one : ∑ a : A, (πInf s a).toReal = 1 := PMF.sum_toReal_eq_one (πInf s)
      have hsum_zero : ∑ a : A, (πInf s a).toReal = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          by_cases ha : a ∈ optActionSet P r hγ₀ hγ₁ s
          · exact hzero_opt a ha
          · exact hsub0 s a ha
      linarith
    exact case3_gt1_rate_of_bstar_nonempty hψ h3 hc2 hpos2 hη hπ₀ hseq hsum hlim hsub0
      (hgt1 s hs) hCStar_ne
  · have hgt1_pos : ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s, 0 < (πInf s aStar).toReal := by
      intro aStar haStar
      by_contra hle
      have h0 : (πInf s aStar).toReal = 0 :=
        le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
      exact hB ⟨aStar, Finset.mem_filter.mpr ⟨haStar, h0⟩⟩
    obtain ⟨U_s, hUs, L_s, hLs, T₃, hbd⟩ :=
      policy_rate_statesGt1_of_pos_mem_interior hψ hc2 hpos2 hη hπ₀ hseq hsum hlim hsub0 hs
        hgt1_pos (hgt1 s hs)
    refine ⟨U_s, hUs, L_s, hLs, T₃, fun k hk ↦ ?_⟩
    set S_k : ℝ := ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖
    have hSk_nn : 0 ≤ S_k := tsum_nonneg fun _ ↦ norm_nonneg _
    have hcard_ge : (1 : ℝ) ≤ 1 + (Fintype.card A : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]
    have htail_le : (2 * η * U_s / L_s ^ 2) * S_k ≤
        (2 * η * U_s / L_s ^ 2) * (1 + (Fintype.card A : ℝ)) * S_k := by
      calc (2 * η * U_s / L_s ^ 2) * S_k
          ≤ (2 * η * U_s / L_s ^ 2) * ((1 + (Fintype.card A : ℝ)) * S_k) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hSk_nn hcard_ge) (by positivity)
        _ = (2 * η * U_s / L_s ^ 2) * (1 + (Fintype.card A : ℝ)) * S_k := by ring
    exact (hbd k hk).trans (add_le_add le_rfl htail_le)

/-- Combined local policy convergence rate in Case 3 across both $\mathcal{S}_{=1}$ and
$\mathcal{S}_{>1}$, sharing the local threshold $(T_1, C_1)$ with $T_1 \le T_3$ on
$\mathcal{S}_{>1}$. -/
theorem case3_policy_convergence_rate (hψ : IsAdmissiblePotential ψ) (h3 : IsCase3 ψ)
    (hc2 : ContDiffOn ℝ 2 (fun z ↦ (ψ z).toReal) (interior {x : ℝ | ψ x ≠ ⊤}))
    (hpos2 : ∀ x ∈ interior {x : ℝ | ψ x ≠ ⊤},
      0 < deriv (deriv (fun z ↦ (ψ z).toReal)) x)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ)
      (suboptGap P r hγ₀ hγ₁ (nontrivialStates_nonempty_of_statesEq1 h3.2 hπ₀ hS₁) / 2)) :
    ∃ T₁ : ℕ, ∃ C₁ : ℝ,
      localEntranceTime P r hγ₀ hγ₁ π σ
        (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ.1) ≤ T₁ ∧
      (∀ k ≥ T₁, (k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁ ∈
        chiFun ψ '' Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ T₁, ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
        chiInv ψ ((k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁)) ∧
      (∀ k ≥ T₁, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
        (1 / (1 - γ) ^ 2) *
          chiInv ψ ((k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁)) ∧
      (∀ k ≥ T₁, ∀ s ∈ statesEq1 P r hγ₀ hγ₁,
        ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤ suboptProb P r hγ₀ hγ₁ (π k) s ∧
        suboptProb P r hγ₀ hγ₁ (π k) s ≤
          chiInv ψ ((k : ℝ) * η * (suboptGapEq1 P r hγ₀ hγ₁ hS₁ - 2 * σ) + C₁)) ∧
      (∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∃ U_s > 0, ∃ L_s > 0, ∃ T₃ : ℕ, T₁ ≤ T₃ ∧ ∀ k ≥ T₃,
        ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
          (U_s / L_s) * suboptProb P r hγ₀ hγ₁ (π k) s +
            (2 * η * U_s / L_s ^ 2) * (1 + (Fintype.card A : ℝ)) *
              ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖) := by
  obtain ⟨_, hsub0, heq1, _⟩ := case3_limit_props hψ h3 hη hr hπ₀ hseq hlim
  obtain ⟨T₁, _, C₁, _, hT₁, _, himg₁, hprob₁, hval₁, _, _⟩ :=
    case3_local_value_bounds hψ h3 hη hr hS₁ hπ₀ hseq hσ
  refine ⟨T₁, C₁, hT₁, himg₁, hprob₁, hval₁, ?_, ?_⟩
  · intro k hk s hs
    exact ⟨norm_sub_piInf_le_suboptProb_of_statesEq1 (hsub0 s) (heq1 s hs) hs, hprob₁ k hk s⟩
  · intro s hs
    obtain ⟨U_s, hUs, L_s, hLs, T₃', hT₃'⟩ :=
      case3_policy_convergence_rate_gt1 hψ h3 hc2 hpos2 hη hr hπ₀ hseq hlim hs
    exact ⟨U_s, hUs, L_s, hLs, max T₁ T₃', le_max_left _ _,
      fun k hk ↦ hT₃' k ((le_max_right T₁ T₃').trans hk)⟩

end Case3PolicyRate

end Papers.arxiv_2607_11626
