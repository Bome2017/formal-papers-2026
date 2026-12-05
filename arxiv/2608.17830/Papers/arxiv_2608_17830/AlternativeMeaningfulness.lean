module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Papers.arxiv_2608_17830.NonDegeneracy
public import Papers.arxiv_2608_17830.Meaningfulness
public import Papers.arxiv_2608_17830.EpiRegularity
public import Papers.arxiv_2608_17830.AlternativeCones
public import Papers.arxiv_2608_17830.InnerStability
public import Papers.arxiv_2608_17830.ValueExpansion

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Alternative Meaningfulness Result Without Strict Complementarity

Formalization of Appendix A (§A.4–A.6, `eq:UCO`, `eq:SCond-NoVel`, `eq:DualPb-1`, and
Theorem A.2 `theo:PreciseMeaningfulness`, `MinMax.tex:2223-2285, 2349-2457`) of Stefano Cipolla,
Oliver Stein, and Alain Zemkoho, *A single loop method for quadratic minmax optimization*
(`arXiv:2608.17830`):

- **Unconstrained max-function `ψ` (`eq:UCO`)**: `PsiIndex`, `psiComponent`, `psiUnconstrained`,
  `psiUnconstrained_eq_zero_of_mem_outerSet`, `isStrictLocalOptimal_of_psiUnconstrained_growth`,
  `activePsiIndex`, and `isSecondOrderEpiRegularAt_psiUnconstrained`.
- **Directional derivatives & LP duality (`eq:SCond-NoVel`, `eq:DualPb-1`)**:
  `directionalDeriv_psiUnconstrained_nonneg`,
  `mem_outerCriticalConeAlt_iff_directionalDeriv_psiUnconstrained_eq_zero`, `altDualSimplex`,
  `altDualSimplex_weak_duality`, and `exists_pos_le_secondOrderDirectionalDeriv_psiUnconstrained`.
- **Theorem A.2 (`theo:PreciseMeaningfulness`)**:
  `isStrictLocalOptimal_of_jointKKT_of_preciseMeaningfulness` and
  `isStrictLocalOptimal_of_preciseMeaningfulness` (established via explicit outer KKT dual
  witness without requiring `(ISCS)` or `(OLICQ)`).
- **Non-strictly-complementary witness**: `nonSCSExample` (where `(ISCS)` fails at `ȳ_1 = 0`,
  `(OLICQ)`/`(ILICQ)`/`(ISOSC')`/`(OSOSC')` hold, and Theorem A.2 certifies strict local
  optimality `alternativeMeaningfulness_nonSCS_example`).

## Formalization Notes

- In `MinMax.tex:2225, 2456`, `(OLICQ)` is assumed in `theo:PreciseMeaningfulness` to rule out
  `κ = 0` in the dual problem `eq:DualPb-1`; however, `OuterKKT` already exhibits an explicit dual
  feasible simplex point with `κ = 1 / S > 0`
  (`exists_pos_le_secondOrderDirectionalDeriv_psiUnconstrained`), so Theorem A.2 holds without
  `(OLICQ)`.
- In `MinMax.tex:2411, 2425, 2451-2453`, `j = 1, ..., q` and `a_O^k` appear for the `p` outer
  equality constraints `A_O x = b_O` (`k : Fin p`).
- `MinMax.tex:2337` writes `-A_Iᵀ λ_I` by sign typo; see `ValueExpansion.lean`.
-/

public section

open Matrix Set Filter
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830

namespace QuadraticMinMaxProblem

section PreciseMeaningfulness

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    (Sum.elim a b) ⬝ᵥ (Sum.elim c d) = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Index type for the components of the unconstrained max-function `ψ` (`eq:UCO`). -/
abbrev PsiIndex (n p : ℕ) := Fin 1 ⊕ (Fin n ⊕ (Fin p ⊕ Fin p))

/-- Component functions of the unconstrained max-function `ψ` (`eq:UCO`, `MinMax.tex:2252-2254`). -/
@[expose] noncomputable def psiComponent (xBar : Fin n → ℝ) (idx : PsiIndex n p)
    (x : Fin n → ℝ) : EReal :=
  match idx with
  | Sum.inl _ => P.phiExt x - (P.optimalValue xBar : EReal)
  | Sum.inr (Sum.inl i) => ((-x i : ℝ) : EReal)
  | Sum.inr (Sum.inr (Sum.inl k)) => (((P.AO *ᵥ x) k - P.bO k : ℝ) : EReal)
  | Sum.inr (Sum.inr (Sum.inr k)) => ((-((P.AO *ᵥ x) k - P.bO k) : ℝ) : EReal)

theorem psiComponent_def (xBar : Fin n → ℝ) (idx : PsiIndex n p) (x : Fin n → ℝ) :
    P.psiComponent xBar idx x = match idx with
      | Sum.inl _ => P.phiExt x - (P.optimalValue xBar : EReal)
      | Sum.inr (Sum.inl i) => ((-x i : ℝ) : EReal)
      | Sum.inr (Sum.inr (Sum.inl k)) => (((P.AO *ᵥ x) k - P.bO k : ℝ) : EReal)
      | Sum.inr (Sum.inr (Sum.inr k)) => ((-((P.AO *ᵥ x) k - P.bO k) : ℝ) : EReal) := rfl

/-- Auxiliary unconstrained objective `ψ(x)` (`eq:UCO`, `MinMax.tex:2250-2255`). -/
@[expose] noncomputable def psiUnconstrained (xBar x : Fin n → ℝ) : EReal :=
  Finset.univ.sup' ⟨Sum.inl 0, Finset.mem_univ _⟩ fun idx ↦ P.psiComponent xBar idx x

theorem psiUnconstrained_def (xBar x : Fin n → ℝ) :
    P.psiUnconstrained xBar x =
      Finset.univ.sup' ⟨Sum.inl 0, Finset.mem_univ _⟩ fun idx ↦ P.psiComponent xBar idx x := rfl

theorem psiUnconstrained_eq_zero_of_mem_outerSet {xBar : Fin n → ℝ} (hx : xBar ∈ P.outerSet) :
    P.psiUnconstrained xBar xBar = (0 : EReal) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun idx _ ↦ ?_
    rcases idx with _ | i | k | k
    · simp [psiComponent, P.phiExt_eq_of_mem_outerSet hx]
    · exact EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr (hx.2 i))
    · have hk := congrFun hx.1 k; exact EReal.coe_le_coe_iff.mpr (by simp [hk])
    · have hk := congrFun hx.1 k; exact EReal.coe_le_coe_iff.mpr (by simp [hk])
  · exact (Finset.le_sup' (fun idx ↦ P.psiComponent xBar idx xBar)
      (Finset.mem_univ (Sum.inl 0))).trans_eq'
      (by simp [psiComponent, P.phiExt_eq_of_mem_outerSet hx])

/-- Reduction from second-order growth of `psiUnconstrained` on `Set.univ` to strict local
optimality for `(P_O)` (`MinMax.tex:2265-2282`). -/
theorem isStrictLocalOptimal_of_psiUnconstrained_growth {xBar : Fin n → ℝ}
    (hxBar : xBar ∈ P.outerSet)
    (hgrow : HasSecondOrderGrowthOn (P.psiUnconstrained xBar) Set.univ xBar) :
    P.IsStrictLocalOptimal xBar := by
  obtain ⟨_, v₀, hv₀, α, hα, hg⟩ := hgrow
  obtain rfl : v₀ = 0 := EReal.coe_eq_coe_iff.mp
    (hv₀.symm.trans (P.psiUnconstrained_eq_zero_of_mem_outerSet hxBar))
  refine ⟨hxBar, ?_⟩
  filter_upwards [hg] with x hx hxX hne
  have hpsi_le : P.psiUnconstrained xBar x ≤
      ((max (P.optimalValue x - P.optimalValue xBar) 0 : ℝ) : EReal) := by
    refine Finset.sup'_le _ _ fun idx _ ↦ ?_
    rcases idx with _ | i | k | k
    · simp only [psiComponent, P.phiExt_eq_of_mem_outerSet hxX, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]; exact le_max_left _ _
    · exact EReal.coe_le_coe_iff.mpr ((neg_nonpos.mpr (hxX.2 i)).trans (le_max_right _ _))
    · have hk := congrFun hxX.1 k; exact EReal.coe_le_coe_iff.mpr (by simp [hk])
    · have hk := congrFun hxX.1 k; exact EReal.coe_le_coe_iff.mpr (by simp [hk])
  have hreal := EReal.coe_le_coe_iff.mp ((hx (Set.mem_univ x)).trans hpsi_le)
  have hpos : 0 < α * ‖x - xBar‖ ^ 2 :=
    mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  rcases le_max_iff.mp hreal with h1 | h2 <;> linarith

/-- Active index set of `psiUnconstrained` at `xBar` (`MinMax.tex:2349-2353`). -/
@[expose] noncomputable def activePsiIndex (xBar : Fin n → ℝ) : Finset (PsiIndex n p) := by
  classical
  exact Finset.univ.filter fun idx ↦ P.psiComponent xBar idx xBar = (0 : EReal)

theorem mem_activePsiIndex_iff {xBar : Fin n → ℝ} {idx : PsiIndex n p} :
    idx ∈ P.activePsiIndex xBar ↔ P.psiComponent xBar idx xBar = (0 : EReal) := by
  classical
  simp [activePsiIndex]

theorem inl_zero_mem_activePsiIndex {xBar : Fin n → ℝ} (hx : xBar ∈ P.outerSet) :
    Sum.inl 0 ∈ P.activePsiIndex xBar := by
  rw [mem_activePsiIndex_iff]
  simp [psiComponent, P.phiExt_eq_of_mem_outerSet hx]

/-- Second-order epi-regularity and directional derivative formula for `psiUnconstrained`
(`eq:varphi-prime`, `MinMax.tex:2349-2429`). Note: `MinMax.tex:2411, 2425, 2451-2453` write
`j = 1, ..., q` with `a_O^k` for the `p` outer equality constraints `a_O^k ⬝ᵥ x = b_{O,k}`
(`k : Fin p`). -/
theorem isSecondOrderEpiRegularAt_psiUnconstrained {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hxBar : xBar ∈ P.outerSet)
    (hkkt : P.InnerKKT xBar yBar lamI sI) (hILICQ : P.HasILICQ yBar)
    (hISOSC' : P.HasISOSCPrime xBar yBar) (d : Fin n → ℝ) :
    IsSecondOrderEpiRegularAt (P.psiUnconstrained xBar) xBar d ∧
      HasDirectionalDerivAt (P.psiUnconstrained xBar) xBar d 0
        ((P.activePsiIndex xBar).sup' ⟨Sum.inl 0, P.inl_zero_mem_activePsiIndex hxBar⟩
          fun idx ↦ directionalDeriv (P.psiComponent xBar idx) xBar d) ∧
      ∀ idx ∈ P.activePsiIndex xBar, ∀ (w : Fin n → ℝ),
        directionalDeriv (P.psiComponent xBar idx) xBar d =
          (P.activePsiIndex xBar).sup' ⟨Sum.inl 0, P.inl_zero_mem_activePsiIndex hxBar⟩
            (fun j ↦ directionalDeriv (P.psiComponent xBar j) xBar d) →
        secondOrderDirectionalDeriv (P.psiComponent xBar idx) xBar d w ≤
          secondOrderDirectionalDeriv (P.psiUnconstrained xBar) xBar d w := by
  classical
  have hact_ne : (P.activePsiIndex xBar).Nonempty :=
    ⟨Sum.inl 0, P.inl_zero_mem_activePsiIndex hxBar⟩
  obtain ⟨_, _, _, hfeas_ev⟩ := P.exists_inner_feasible_perturbation_of_hasILICQ hkkt hILICQ
  have hphi_ev : P.phiExt =ᶠ[𝓝 xBar] fun x ↦ (P.optimalValue x : EReal) :=
    hfeas_ev.mono fun x hx ↦ P.phiExt_eq_of_nonempty ⟨_, hx⟩
  have hphi_epi := P.isSecondOrderEpiRegularAt_phiExt hkkt hILICQ hISOSC' d
  have hphi_real_epi : IsSecondOrderEpiRegularAt (fun x ↦ (P.optimalValue x : EReal)) xBar d :=
    hphi_epi.1.congr_of_eventuallyEq hphi_ev
  have hcomp_inl_ev : P.psiComponent xBar (Sum.inl 0) =ᶠ[𝓝 xBar]
      fun x ↦ ((P.optimalValue x - P.optimalValue xBar : ℝ) : EReal) :=
    hphi_ev.mono fun x hx ↦ by simp [psiComponent, hx, ← EReal.coe_sub]
  have hcomp_inl_epi : IsSecondOrderEpiRegularAt
      (fun x ↦ ((P.optimalValue x - P.optimalValue xBar : ℝ) : EReal)) xBar d := by
    obtain ⟨v₀, v₁, hd1, hd2, hep⟩ := hphi_real_epi
    obtain rfl : v₀ = P.optimalValue xBar := EReal.coe_eq_coe_iff.mp hd1.1.symm
    have hd1' : HasDirectionalDerivAt
        (fun x ↦ ((P.optimalValue x - P.optimalValue xBar : ℝ) : EReal)) xBar d 0 v₁ :=
      ⟨by simp, fun ε hε ↦ (hd1.2 ε hε).mono fun t ⟨hl, hu⟩ ↦ by
        simp only [EReal.coe_le_coe_iff] at hl hu ⊢; constructor <;> linarith⟩
    have hd2' : ∀ w : Fin n → ℝ, HasSecondOrderDirectionalDerivAt
        (fun x ↦ ((P.optimalValue x - P.optimalValue xBar : ℝ) : EReal)) xBar d w 0 v₁
        (secondOrderDirectionalDeriv (fun x ↦ (P.optimalValue x : EReal)) xBar d w) := fun w ↦ by
      obtain ⟨v₂, hv₂⟩ := hd2 w; rw [hv₂.secondOrderDirectionalDeriv_eq]
      exact ⟨hd1', fun ε hε ↦ (hv₂.2 ε hε).mono fun t ⟨hl, hu⟩ ↦ by
        simp only [EReal.coe_le_coe_iff] at hl hu ⊢; constructor <;> linarith⟩
    refine ⟨0, v₁, hd1', fun w ↦ ⟨_, hd2' w⟩, fun path hpath ↦ ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩⟩
    · exact ((hep path hpath).1 ε hε).mono fun t hl ↦ by
        simp only [EReal.coe_le_coe_iff] at hl ⊢; linarith
    · exact ((hep path hpath).2 ε hε).mono fun t hl ↦ by
        rw [(hd2' ((t ^ 2)⁻¹ • path t)).secondOrderDirectionalDeriv_eq]
        simp only [EReal.coe_le_coe_iff] at hl ⊢; linarith
  have hcomp_epi : ∀ idx ∈ P.activePsiIndex xBar,
      IsSecondOrderEpiRegularAt (P.psiComponent xBar idx) xBar d := fun idx _ ↦ by
    rcases idx with _ | i | k | k
    · exact hcomp_inl_epi.congr_of_eventuallyEq hcomp_inl_ev.symm
    · have heq : P.psiComponent xBar (Sum.inr (Sum.inl i)) =
          fun x ↦ (((-Pi.single i (1 : ℝ)) ⬝ᵥ x + 0 : ℝ) : EReal) := by
        ext x; simp [psiComponent]
      rw [heq]; exact (isSecondOrderEpiRegularAt_affine (-Pi.single i (1 : ℝ)) 0 xBar d).1
    · have heq : P.psiComponent xBar (Sum.inr (Sum.inr (Sum.inl k))) =
          fun x ↦ (((P.AO k) ⬝ᵥ x + (-P.bO k) : ℝ) : EReal) := by
        ext x; simp [psiComponent, mulVec, sub_eq_add_neg]
      rw [heq]; exact (isSecondOrderEpiRegularAt_affine (P.AO k) (-P.bO k) xBar d).1
    · have heq : P.psiComponent xBar (Sum.inr (Sum.inr (Sum.inr k))) =
          fun x ↦ (((-P.AO k) ⬝ᵥ x + P.bO k : ℝ) : EReal) := by
        funext x; dsimp only [psiComponent]; congr 1; simp [mulVec, dotProduct]; ring
      rw [heq]; exact (isSecondOrderEpiRegularAt_affine (-P.AO k) (P.bO k) xBar d).1
  have hval_zero : ∀ idx ∈ P.activePsiIndex xBar, P.psiComponent xBar idx xBar = (0 : EReal) :=
    fun _ hidx ↦ Iff.mp P.mem_activePsiIndex_iff hidx
  have hsup_res := isSecondOrderEpiRegularAt_finset_sup' hact_ne hval_zero hcomp_epi
  have hpsi_ev : P.psiUnconstrained xBar =ᶠ[𝓝 xBar]
      fun x ↦ (P.activePsiIndex xBar).sup' hact_ne (fun idx ↦ P.psiComponent xBar idx x) := by
    obtain ⟨C0, hC0, hlb_ev⟩ := P.eventually_inner_optimalValue_lower_bound hkkt hILICQ hISOSC'
    have hinact : ∀ idx : PsiIndex n p, idx ∉ P.activePsiIndex xBar →
        ∀ᶠ x in 𝓝 xBar, P.psiComponent xBar idx x ≤ P.psiComponent xBar (Sum.inl 0) x := by
      intro idx hidx
      rcases idx with j | i | k | k
      · fin_cases j; exact absurd (P.inl_zero_mem_activePsiIndex hxBar) hidx
      · have hxi : 0 < xBar i := lt_of_le_of_ne (hxBar.2 i) (fun h0 ↦
          hidx (Iff.mpr P.mem_activePsiIndex_iff (by simp [psiComponent, ← h0])))
        have hc : Continuous fun x : Fin n → ℝ ↦ -x i := (continuous_apply i).neg
        filter_upwards
          [(hc.tendsto xBar).eventually (Iio_mem_nhds (by linarith : -xBar i < -xBar i / 2)),
            hcomp_inl_ev, hlb_ev,
            Metric.ball_mem_nhds xBar (div_pos (half_pos hxi) (by positivity : 0 < C0 + 1))] with
          x hxi_x heq hlb hxb
        rw [Metric.mem_ball, dist_eq_norm] at hxb
        simp only [psiComponent] at heq ⊢
        rw [heq, EReal.coe_le_coe_iff]
        have hmul : C0 * ‖x - xBar‖ ≤ C0 * ((xBar i / 2) / (C0 + 1)) :=
          mul_le_mul_of_nonneg_left hxb.le hC0.le
        have hlt1 : C0 * ((xBar i / 2) / (C0 + 1)) < xBar i / 2 := by
          have h1 : C0 / (C0 + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          have h2 : C0 * ((xBar i / 2) / (C0 + 1)) = (C0 / (C0 + 1)) * (xBar i / 2) := by ring
          rw [h2]; nlinarith [half_pos hxi]
        linarith
      · exact absurd (Iff.mpr P.mem_activePsiIndex_iff
          (by simp [psiComponent, congrFun hxBar.1 k])) hidx
      · exact absurd (Iff.mpr P.mem_activePsiIndex_iff
          (by simp [psiComponent, congrFun hxBar.1 k])) hidx
    have hev_all : ∀ᶠ x in 𝓝 xBar, ∀ idx : PsiIndex n p,
        idx ∈ P.activePsiIndex xBar ∨
          P.psiComponent xBar idx x ≤ P.psiComponent xBar (Sum.inl 0) x := by
      refine eventually_all.mpr fun idx ↦ ?_
      by_cases hidx : idx ∈ P.activePsiIndex xBar
      · exact Eventually.of_forall fun _ ↦ Or.inl hidx
      · exact (hinact idx hidx).mono fun _ h ↦ Or.inr h
    filter_upwards [hev_all] with x hx
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun idx _ ↦ ?_
      rcases hx idx with hidx | hle
      · exact Finset.le_sup' (fun j ↦ P.psiComponent xBar j x) hidx
      · exact hle.trans (Finset.le_sup' (fun j ↦ P.psiComponent xBar j x)
          (P.inl_zero_mem_activePsiIndex hxBar))
    · refine Finset.sup'_le _ _ fun idx _ ↦ ?_
      exact Finset.le_sup' (fun j ↦ P.psiComponent xBar j x) (Finset.mem_univ idx)
  obtain ⟨hepi_sup, hd_sup, h2_sup⟩ := hsup_res
  have hd_psi : HasDirectionalDerivAt (P.psiUnconstrained xBar) xBar d 0
      ((P.activePsiIndex xBar).sup' hact_ne
        fun idx ↦ directionalDeriv (P.psiComponent xBar idx) xBar d) := by
    refine ⟨P.psiUnconstrained_eq_zero_of_mem_outerSet hxBar, fun ε hε ↦ ?_⟩
    have hray : Tendsto (fun t : ℝ ↦ xBar + t • d) (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
      have hc : Continuous fun t : ℝ ↦ xBar + t • d :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hd_sup.2 ε hε, hray.eventually hpsi_ev] with t ⟨hl, hu⟩ ht
    rw [ht]; exact ⟨hl, hu⟩
  refine ⟨hepi_sup.congr_of_eventuallyEq hpsi_ev.symm, hd_psi, fun idx hidx w hact ↦ ?_⟩
  have hcongr_sdd : secondOrderDirectionalDeriv
      (fun x ↦ (P.activePsiIndex xBar).sup' hact_ne (fun j ↦ P.psiComponent xBar j x)) xBar d w =
      secondOrderDirectionalDeriv (P.psiUnconstrained xBar) xBar d w := by
    obtain ⟨v₀', v₁', hd_s, h2s, _⟩ := hepi_sup
    obtain ⟨rfl, rfl⟩ := hd_s.eq hd_sup
    obtain ⟨v₂, hv₂⟩ := h2s w
    have hv₂' : HasSecondOrderDirectionalDerivAt (P.psiUnconstrained xBar) xBar d w 0
        ((P.activePsiIndex xBar).sup' hact_ne
          fun j ↦ directionalDeriv (P.psiComponent xBar j) xBar d) v₂ := by
      refine ⟨hd_psi, fun ε hε ↦ ?_⟩
      have hray : Tendsto (fun t : ℝ ↦ xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w)
          (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
        have hc : Continuous fun t : ℝ ↦ xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w :=
          (continuous_const.add (continuous_id.smul continuous_const)).add
            ((continuous_const.mul (continuous_id.pow 2)).smul continuous_const)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hv₂.2 ε hε, hray.eventually hpsi_ev] with t ⟨hl, hu⟩ ht
      rw [ht]; exact ⟨hl, hu⟩
    exact hv₂.secondOrderDirectionalDeriv_eq.trans hv₂'.secondOrderDirectionalDeriv_eq.symm
  rw [← hcongr_sdd]; exact h2_sup idx hidx w hact

private lemma directionalDeriv_psiComponent_eq {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hxBar : xBar ∈ P.outerSet)
    (hkkt : P.InnerKKT xBar yBar lamI sI) (hILICQ : P.HasILICQ yBar)
    (hISOSC' : P.HasISOSCPrime xBar yBar) (d : Fin n → ℝ) (idx : PsiIndex n p) :
    directionalDeriv (P.psiComponent xBar idx) xBar d = match idx with
      | Sum.inl _ => (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d
      | Sum.inr (Sum.inl i) => -d i
      | Sum.inr (Sum.inr (Sum.inl k)) => (P.AO *ᵥ d) k
      | Sum.inr (Sum.inr (Sum.inr k)) => -((P.AO *ᵥ d) k) := by
  rcases idx with _ | i | k | k
  · obtain ⟨_, hd_phi, _⟩ := P.isSecondOrderEpiRegularAt_phiExt hkkt hILICQ hISOSC' d
    obtain ⟨_, _, _, hfeas_ev⟩ := P.exists_inner_feasible_perturbation_of_hasILICQ hkkt hILICQ
    have hray : Tendsto (fun t : ℝ ↦ xBar + t • d) (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
      have hc : Continuous fun t : ℝ ↦ xBar + t • d :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hd_comp : HasDirectionalDerivAt (P.psiComponent xBar (Sum.inl 0)) xBar d 0
        ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d) := by
      refine ⟨by simp [psiComponent, P.phiExt_eq_of_mem_outerSet hxBar], fun ε hε ↦ ?_⟩
      filter_upwards [hd_phi.2 ε hε, hray.eventually hfeas_ev] with t ⟨hl, hu⟩ hft
      simp only [psiComponent, P.phiExt_eq_of_nonempty ⟨_, hft⟩, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hl hu ⊢
      constructor <;> linarith
    exact hd_comp.directionalDeriv_eq
  · have heq : P.psiComponent xBar (Sum.inr (Sum.inl i)) =
        fun x ↦ (((-Pi.single i (1 : ℝ)) ⬝ᵥ x + 0 : ℝ) : EReal) := by
      ext x; simp [psiComponent]
    rw [heq]; simpa using
      (isSecondOrderEpiRegularAt_affine (-Pi.single i (1 : ℝ)) 0 xBar d).2.1.directionalDeriv_eq
  · have heq : P.psiComponent xBar (Sum.inr (Sum.inr (Sum.inl k))) =
        fun x ↦ (((P.AO k) ⬝ᵥ x + (-P.bO k) : ℝ) : EReal) := by
      ext x; simp [psiComponent, mulVec, sub_eq_add_neg]
    rw [heq]; simpa [mulVec] using
      (isSecondOrderEpiRegularAt_affine (P.AO k) (-P.bO k) xBar d).2.1.directionalDeriv_eq
  · have heq : P.psiComponent xBar (Sum.inr (Sum.inr (Sum.inr k))) =
        fun x ↦ (((-P.AO k) ⬝ᵥ x + P.bO k : ℝ) : EReal) := by
      funext x; dsimp only [psiComponent]; congr 1; simp [mulVec, dotProduct]; ring
    rw [heq]; simpa [mulVec] using
      (isSecondOrderEpiRegularAt_affine (-P.AO k) (P.bO k) xBar d).2.1.directionalDeriv_eq

private lemma secondOrderDirectionalDeriv_psiComponent_eq {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hxBar : xBar ∈ P.outerSet)
    (hkkt : P.InnerKKT xBar yBar lamI sI) (hILICQ : P.HasILICQ yBar)
    (hISOSC' : P.HasISOSCPrime xBar yBar) (d w : Fin n → ℝ) (idx : PsiIndex n p) :
    secondOrderDirectionalDeriv (P.psiComponent xBar idx) xBar d w = match idx with
      | Sum.inl _ => (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ w +
          P.innerSecondOrderQuadVal xBar yBar sI lamI d
      | Sum.inr (Sum.inl i) => -w i
      | Sum.inr (Sum.inr (Sum.inl k)) => (P.AO *ᵥ w) k
      | Sum.inr (Sum.inr (Sum.inr k)) => -((P.AO *ᵥ w) k) := by
  rcases idx with _ | i | k | k
  · obtain ⟨_, hd_phi, h2_phi⟩ := P.isSecondOrderEpiRegularAt_phiExt hkkt hILICQ hISOSC' d
    obtain ⟨_, _, _, hfeas_ev⟩ := P.exists_inner_feasible_perturbation_of_hasILICQ hkkt hILICQ
    have hray1 : Tendsto (fun t : ℝ ↦ xBar + t • d) (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
      have hc : Continuous fun t : ℝ ↦ xBar + t • d :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hray2 : Tendsto (fun t : ℝ ↦ xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w)
        (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
      have hc : Continuous fun t : ℝ ↦ xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w :=
        (continuous_const.add (continuous_id.smul continuous_const)).add
          ((continuous_const.mul (continuous_id.pow 2)).smul continuous_const)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hd1 : HasDirectionalDerivAt (P.psiComponent xBar (Sum.inl 0)) xBar d 0
        ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d) := by
      refine ⟨by simp [psiComponent, P.phiExt_eq_of_mem_outerSet hxBar], fun ε hε ↦ ?_⟩
      filter_upwards [hd_phi.2 ε hε, hray1.eventually hfeas_ev] with t ⟨hl, hu⟩ hft
      simp only [psiComponent, P.phiExt_eq_of_nonempty ⟨_, hft⟩, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hl hu ⊢
      constructor <;> linarith
    have hd2 : HasSecondOrderDirectionalDerivAt (P.psiComponent xBar (Sum.inl 0)) xBar d w 0
        ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d)
        ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ w +
          P.innerSecondOrderQuadVal xBar yBar sI lamI d) := by
      refine ⟨hd1, fun ε hε ↦ ?_⟩
      filter_upwards [(h2_phi w).2 ε hε, hray2.eventually hfeas_ev] with t ⟨hl, hu⟩ hft
      simp only [psiComponent, P.phiExt_eq_of_nonempty ⟨_, hft⟩, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hl hu ⊢
      constructor <;> linarith
    exact hd2.secondOrderDirectionalDeriv_eq
  · have heq : P.psiComponent xBar (Sum.inr (Sum.inl i)) =
        fun x ↦ (((-Pi.single i (1 : ℝ)) ⬝ᵥ x + 0 : ℝ) : EReal) := by
      ext x; simp [psiComponent]
    rw [heq]; simpa using
      ((isSecondOrderEpiRegularAt_affine (-Pi.single i (1 : ℝ)) 0 xBar d).2.2
        w).secondOrderDirectionalDeriv_eq
  · have heq : P.psiComponent xBar (Sum.inr (Sum.inr (Sum.inl k))) =
        fun x ↦ (((P.AO k) ⬝ᵥ x + (-P.bO k) : ℝ) : EReal) := by
      ext x; simp [psiComponent, mulVec, sub_eq_add_neg]
    rw [heq]; simpa [mulVec] using
      ((isSecondOrderEpiRegularAt_affine (P.AO k) (-P.bO k) xBar d).2.2
        w).secondOrderDirectionalDeriv_eq
  · have heq : P.psiComponent xBar (Sum.inr (Sum.inr (Sum.inr k))) =
        fun x ↦ (((-P.AO k) ⬝ᵥ x + P.bO k : ℝ) : EReal) := by
      funext x; dsimp only [psiComponent]; congr 1; simp [mulVec, dotProduct]; ring
    rw [heq]; simpa [mulVec] using
      ((isSecondOrderEpiRegularAt_affine (-P.AO k) (P.bO k) xBar d).2.2
        w).secondOrderDirectionalDeriv_eq

/-- Nonnegativity of `directionalDeriv (P.psiUnconstrained xBar) xBar d` under `OuterKKT`
(`eq:EqLabel-0-R`, `MinMax.tex:2365-2381`). -/
theorem directionalDeriv_psiUnconstrained_nonneg {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamO : Fin p → ℝ} {sO : Fin n → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hkktO : P.OuterKKT xBar yBar lamO sO lamI) (hkktI : P.InnerKKT xBar yBar lamI sI)
    (hILICQ : P.HasILICQ yBar) (hISOSC' : P.HasISOSCPrime xBar yBar) (d : Fin n → ℝ) :
    0 ≤ directionalDeriv (P.psiUnconstrained xBar) xBar d := by
  have hpsi := P.isSecondOrderEpiRegularAt_psiUnconstrained hkktO.1 hkktI hILICQ hISOSC' d
  rw [hpsi.2.1.directionalDeriv_eq]
  by_contra hlt; push Not at hlt
  have hle_all := (Finset.sup'_lt_iff _).mp hlt
  have h0_lt := hle_all (Sum.inl 0) (P.inl_zero_mem_activePsiIndex hkktO.1)
  rw [P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d (Sum.inl 0)] at h0_lt
  have hAO_d : P.AO *ᵥ d = 0 := funext fun k ↦ by
    have hk1 := hle_all (Sum.inr (Sum.inr (Sum.inl k)))
      (Iff.mpr P.mem_activePsiIndex_iff (by simp [psiComponent, congrFun hkktO.1.1 k]))
    have hk2 := hle_all (Sum.inr (Sum.inr (Sum.inr k)))
      (Iff.mpr P.mem_activePsiIndex_iff (by simp [psiComponent, congrFun hkktO.1.1 k]))
    rw [P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d] at hk1 hk2
    dsimp only at hk1 hk2
    simp only [Pi.zero_apply]
    linarith
  have hd_act : ∀ i ∈ activeX xBar, 0 ≤ d i := fun i hi ↦ by
    have hi1 := hle_all (Sum.inr (Sum.inl i))
      (Iff.mpr P.mem_activePsiIndex_iff (by simp [psiComponent, mem_activeX_iff.mp hi]))
    rw [P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d] at hi1
    dsimp only at hi1; linarith
  have hstat : P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI = sO - P.AOᵀ *ᵥ lamO := by
    ext i; have hi := congrFun hkktO.2.2.2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith
  have hdot : (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d = sO ⬝ᵥ d := by
    rw [hstat, sub_dotProduct,
      show (P.AOᵀ *ᵥ lamO) ⬝ᵥ d = 0 by
        rw [mulVec_transpose, ← dotProduct_mulVec, hAO_d, dotProduct_zero], sub_zero]
  have hsO_d : 0 ≤ sO ⬝ᵥ d := Finset.sum_nonneg fun i _ ↦ by
    by_cases hi : i ∈ activeX xBar
    · exact mul_nonneg (hkktO.2.1 i) (hd_act i hi)
    · have hs0 : sO i = 0 := (mul_eq_zero.mp (hkktO.2.2.1 i)).resolve_left (by simpa using hi)
      rw [hs0, zero_mul]
  linarith

/-- Characterization of the outer critical cone `\mathcal{C}_X(x̄)` as directions where
`ψ'(x̄; d) = 0` (`MinMax.tex:2383-2392`). -/
theorem mem_outerCriticalConeAlt_iff_directionalDeriv_psiUnconstrained_eq_zero
    {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamO : Fin p → ℝ} {sO : Fin n → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hkktO : P.OuterKKT xBar yBar lamO sO lamI) (hkktI : P.InnerKKT xBar yBar lamI sI)
    (hILICQ : P.HasILICQ yBar) (hISOSC' : P.HasISOSCPrime xBar yBar) (d : Fin n → ℝ) :
    d ∈ P.outerCriticalConeAlt xBar yBar lamI ↔
      directionalDeriv (P.psiUnconstrained xBar) xBar d = 0 := by
  have hpsi := P.isSecondOrderEpiRegularAt_psiUnconstrained hkktO.1 hkktI hILICQ hISOSC' d
  rw [hpsi.2.1.directionalDeriv_eq, mem_outerCriticalConeAlt_iff]
  refine ⟨fun ⟨hg0, hAO, hact⟩ ↦ le_antisymm ?_ ?_, fun h0 ↦ ?_⟩
  · refine Finset.sup'_le _ _ fun idx hidx ↦ ?_
    rw [P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d idx]
    rcases idx with _ | i | k | k
    · linarith
    · have hi : i ∈ activeX xBar := by
        rw [mem_activePsiIndex_iff] at hidx
        simp only [psiComponent, EReal.coe_eq_zero, neg_eq_zero] at hidx
        exact mem_activeX_iff.mpr hidx
      linarith [hact i hi]
    · simp [congrFun hAO k]
    · simp [congrFun hAO k]
  · have hle := Finset.le_sup' (fun idx ↦ directionalDeriv (P.psiComponent xBar idx) xBar d)
      (P.inl_zero_mem_activePsiIndex hkktO.1)
    rw [P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d (Sum.inl 0), hg0] at hle
    exact hle
  · have hle_all : ∀ idx ∈ P.activePsiIndex xBar,
        directionalDeriv (P.psiComponent xBar idx) xBar d ≤ 0 := fun idx hidx ↦
      h0 ▸ Finset.le_sup' (fun j ↦ directionalDeriv (P.psiComponent xBar j) xBar d) hidx
    have hg_le := hle_all (Sum.inl 0) (P.inl_zero_mem_activePsiIndex hkktO.1)
    rw [P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d (Sum.inl 0)] at hg_le
    have hAO : P.AO *ᵥ d = 0 := funext fun k ↦ by
      have hk1 := hle_all (Sum.inr (Sum.inr (Sum.inl k)))
        (Iff.mpr P.mem_activePsiIndex_iff (by simp [psiComponent, congrFun hkktO.1.1 k]))
      have hk2 := hle_all (Sum.inr (Sum.inr (Sum.inr k)))
        (Iff.mpr P.mem_activePsiIndex_iff (by simp [psiComponent, congrFun hkktO.1.1 k]))
      rw [P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d] at hk1 hk2
      dsimp only at hk1 hk2
      simp only [Pi.zero_apply]
      linarith
    have hact : ∀ i ∈ activeX xBar, 0 ≤ d i := fun i hi ↦ by
      have hi1 := hle_all (Sum.inr (Sum.inl i))
        (Iff.mpr P.mem_activePsiIndex_iff (by simp [psiComponent, mem_activeX_iff.mp hi]))
      rw [P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d] at hi1
      dsimp only at hi1; linarith
    have hstat : P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI = sO - P.AOᵀ *ᵥ lamO := by
      ext i; have hi := congrFun hkktO.2.2.2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith
    have hdot : (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d = sO ⬝ᵥ d := by
      rw [hstat, sub_dotProduct,
        show (P.AOᵀ *ᵥ lamO) ⬝ᵥ d = 0 by
          rw [mulVec_transpose, ← dotProduct_mulVec, hAO, dotProduct_zero], sub_zero]
    have hsO_d : 0 ≤ sO ⬝ᵥ d := Finset.sum_nonneg fun i _ ↦ by
      by_cases hi : i ∈ activeX xBar
      · exact mul_nonneg (hkktO.2.1 i) (hact i hi)
      · have hs0 : sO i = 0 := (mul_eq_zero.mp (hkktO.2.2.1 i)).resolve_left (by simpa using hi)
        rw [hs0, zero_mul]
    exact ⟨by linarith, hAO, hact⟩

/-- Dual feasible simplex (`eq:DualPb-1`, `MinMax.tex:2439-2446`) for the second-order directional
derivative lower-bound LP (`eq:SCond-NoVel`). -/
@[expose] def altDualSimplex (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (lamI : Fin q → ℝ)
    (d : Fin n → ℝ) (κ₀ : ℝ) (ν : Fin n → ℝ) (μPos μNeg : Fin p → ℝ) : Prop :=
  0 ≤ κ₀ ∧ (∀ i, 0 ≤ ν i) ∧ (∀ i, ¬(i ∈ activeX xBar ∧ d i = 0) → ν i = 0) ∧
    (∀ k, 0 ≤ μPos k) ∧ (∀ k, 0 ≤ μNeg k) ∧
    κ₀ + ∑ i : Fin n, ν i + ∑ k : Fin p, (μPos k + μNeg k) = 1 ∧
    κ₀ • (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) - ν +
      P.AOᵀ *ᵥ (μPos - μNeg) = 0

theorem altDualSimplex_def (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (lamI : Fin q → ℝ)
    (d : Fin n → ℝ) (κ₀ : ℝ) (ν : Fin n → ℝ) (μPos μNeg : Fin p → ℝ) :
    P.altDualSimplex xBar yBar lamI d κ₀ ν μPos μNeg =
      (0 ≤ κ₀ ∧ (∀ i, 0 ≤ ν i) ∧ (∀ i, ¬(i ∈ activeX xBar ∧ d i = 0) → ν i = 0) ∧
        (∀ k, 0 ≤ μPos k) ∧ (∀ k, 0 ≤ μNeg k) ∧
        κ₀ + ∑ i : Fin n, ν i + ∑ k : Fin p, (μPos k + μNeg k) = 1 ∧
        κ₀ • (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) - ν +
          P.AOᵀ *ᵥ (μPos - μNeg) = 0) := rfl

/-- Weak duality between `(eq:SCond-NoVel)` and `(eq:DualPb-1)` (`MinMax.tex:2431-2456`). -/
theorem altDualSimplex_weak_duality {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} {d : Fin n → ℝ} {κ₀ : ℝ} {ν : Fin n → ℝ}
    {μPos μNeg : Fin p → ℝ}
    (hdual : P.altDualSimplex xBar yBar lamI d κ₀ ν μPos μNeg)
    {ω : Fin n → ℝ} {σ : ℝ}
    (h0 : (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ ω +
      P.innerSecondOrderQuadVal xBar yBar sI lamI d ≤ σ)
    (h1 : ∀ i ∈ activeX xBar, d i = 0 → -ω i ≤ σ)
    (h2 : ∀ k : Fin p, (P.AO *ᵥ ω) k ≤ σ)
    (h3 : ∀ k : Fin p, -((P.AO *ᵥ ω) k) ≤ σ) :
    κ₀ * P.innerSecondOrderQuadVal xBar yBar sI lamI d ≤ σ := by
  obtain ⟨hκ, hν_nn, hν_supp, hμp, hμn, hsum1, hstat⟩ := hdual
  have hAO_dot : (P.AOᵀ *ᵥ (μPos - μNeg)) ⬝ᵥ ω = (μPos - μNeg) ⬝ᵥ (P.AO *ᵥ ω) := by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  have hdot0 := congr_arg (fun v : Fin n → ℝ ↦ v ⬝ᵥ ω) hstat
  rw [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
    hAO_dot] at hdot0
  have hν_sum : ν ⬝ᵥ ω = ∑ i : Fin n, ν i * ω i := rfl
  have hμ_sum : (μPos - μNeg) ⬝ᵥ (P.AO *ᵥ ω) =
      ∑ k : Fin p, (μPos k * (P.AO *ᵥ ω) k + μNeg k * -((P.AO *ᵥ ω) k)) := by
    simp only [dotProduct, Pi.sub_apply]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hbound1 : ∑ i : Fin n, ν i * (-ω i) ≤ (∑ i : Fin n, ν i) * σ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hc : i ∈ activeX xBar ∧ d i = 0
    · exact mul_le_mul_of_nonneg_left (h1 i hc.1 hc.2) (hν_nn i)
    · rw [hν_supp i hc, zero_mul, zero_mul]
  have hbound2 : ∑ k : Fin p, (μPos k * (P.AO *ᵥ ω) k + μNeg k * -((P.AO *ᵥ ω) k)) ≤
      (∑ k : Fin p, (μPos k + μNeg k)) * σ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have ha := mul_le_mul_of_nonneg_left (h2 k) (hμp k)
    have hb := mul_le_mul_of_nonneg_left (h3 k) (hμn k)
    linarith
  have hbound0 : κ₀ * ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ ω +
      P.innerSecondOrderQuadVal xBar yBar sI lamI d) ≤ κ₀ * σ :=
    mul_le_mul_of_nonneg_left h0 hκ
  have hcomb : (κ₀ + ∑ i : Fin n, ν i + ∑ k : Fin p, (μPos k + μNeg k)) * σ = σ := by
    rw [hsum1, one_mul]
  have hν_neg : ∑ i : Fin n, ν i * (-ω i) = -(ν ⬝ᵥ ω) := by
    simp [dotProduct, ← Finset.sum_neg_distrib]
  linarith

/-- Uniform positive lower bound `inf_ω ψ''(x̄; d, ω) > 0` for all nonzero critical directions
`d ∈ \mathcal{C}_X(x̄) \setminus \{0\}` under `OuterKKT` and `(OSOSC')` (`MinMax.tex:2431-2456`). -/
theorem exists_pos_le_secondOrderDirectionalDeriv_psiUnconstrained
    {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamO : Fin p → ℝ} {sO : Fin n → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hkktO : P.OuterKKT xBar yBar lamO sO lamI) (hkktI : P.InnerKKT xBar yBar lamI sI)
    (hILICQ : P.HasILICQ yBar) (hISOSC' : P.HasISOSCPrime xBar yBar)
    (hOSOSC' : P.HasOSOSCPrime xBar yBar sI lamI)
    {d : Fin n → ℝ} (hd : d ∈ P.outerCriticalConeAlt xBar yBar lamI) (hd_ne : d ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ ω : Fin n → ℝ,
      c ≤ secondOrderDirectionalDeriv (P.psiUnconstrained xBar) xBar d ω := by
  have hψ0 := (P.mem_outerCriticalConeAlt_iff_directionalDeriv_psiUnconstrained_eq_zero
    hkktO hkktI hILICQ hISOSC' d).mp hd
  have hρ_pos := ((P.hasOSOSCPrime_iff_innerSecondOrderQuadVal_pos hkktI hISOSC').mp
    hOSOSC' d hd hd_ne).2
  have hsO_supp : ∀ i : Fin n, ¬(i ∈ activeX xBar ∧ d i = 0) → sO i = 0 := by
    intro i hnot
    by_cases hi : i ∈ activeX xBar
    · have hdi_ne : d i ≠ 0 := fun h0 ↦ hnot ⟨hi, h0⟩
      have hstat : P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI = sO - P.AOᵀ *ᵥ lamO := by
        ext j; have hj := congrFun hkktO.2.2.2 j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢; linarith
      have hsO_d0 : sO ⬝ᵥ d = 0 := by
        have h0 := hd.1
        rw [hstat, sub_dotProduct,
          show (P.AOᵀ *ᵥ lamO) ⬝ᵥ d = 0 by
            rw [mulVec_transpose, ← dotProduct_mulVec, hd.2.1, dotProduct_zero], sub_zero] at h0
        exact h0
      have hterms : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ sO j * d j := fun j _ ↦ by
        by_cases hj : j ∈ activeX xBar
        · exact mul_nonneg (hkktO.2.1 j) (hd.2.2 j hj)
        · have hs0 : sO j = 0 := (mul_eq_zero.mp (hkktO.2.2.1 j)).resolve_left (by simpa using hj)
          rw [hs0, zero_mul]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsO_d0 i (Finset.mem_univ i)
      exact (mul_eq_zero.mp h0).resolve_right hdi_ne
    · exact (mul_eq_zero.mp (hkktO.2.2.1 i)).resolve_left (by simpa using hi)
  let S : ℝ := 1 + ∑ i : Fin n, sO i + ∑ k : Fin p, (max (lamO k) 0 + max (-lamO k) 0)
  have hS_ge1 : 1 ≤ S := by
    dsimp only [S]
    have h1 : 0 ≤ ∑ i : Fin n, sO i := Finset.sum_nonneg fun i _ ↦ hkktO.2.1 i
    have h2 : 0 ≤ ∑ k : Fin p, (max (lamO k) 0 + max (-lamO k) 0) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _)
    linarith
  have hS_pos : 0 < S := by linarith
  have hdual : P.altDualSimplex xBar yBar lamI d S⁻¹ (S⁻¹ • sO)
      (S⁻¹ • fun k ↦ max (lamO k) 0) (S⁻¹ • fun k ↦ max (-lamO k) 0) := by
    refine ⟨inv_nonneg.mpr hS_pos.le, fun i ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (hkktO.2.1 i),
      fun i hc ↦ by simp [hsO_supp i hc],
      fun k ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (le_max_right _ _),
      fun k ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (le_max_right _ _), ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have heq : S⁻¹ + S⁻¹ * ∑ i : Fin n, sO i +
          (S⁻¹ * ∑ k : Fin p, max (lamO k) 0 + S⁻¹ * ∑ k : Fin p, max (-lamO k) 0) =
            S⁻¹ * S := by
        dsimp only [S]; rw [Finset.sum_add_distrib]; ring
      rw [heq, inv_mul_cancel₀ hS_pos.ne']
    · ext i
      have hlam_decomp : ∀ k : Fin p, max (lamO k) 0 - max (-lamO k) 0 = lamO k := fun k ↦ by
        rcases le_total 0 (lamO k) with hk | hk
        · rw [max_eq_left hk, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right hk, max_eq_left (by linarith), zero_sub, neg_neg]
      have hvec : (S⁻¹ • fun k ↦ max (lamO k) 0) - (S⁻¹ • fun k ↦ max (-lamO k) 0) =
          S⁻¹ • lamO := by
        ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, hlam_decomp k]
      rw [hvec, Matrix.mulVec_smul]
      have hstat := congrFun hkktO.2.2.2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hstat ⊢
      calc S⁻¹ * (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) i - S⁻¹ * sO i +
            S⁻¹ * (P.AOᵀ *ᵥ lamO) i
          = S⁻¹ * ((P.Q11 *ᵥ xBar) i + (P.Q12 *ᵥ yBar) i + P.cx i + (P.AIᵀ *ᵥ lamI) i +
              (P.AOᵀ *ᵥ lamO) i - sO i) := by
            simp only [Pi.add_apply]; ring
        _ = 0 := by rw [hstat, mul_zero]
  refine ⟨S⁻¹ * P.innerSecondOrderQuadVal xBar yBar sI lamI d,
    mul_pos (inv_pos.mpr hS_pos) hρ_pos, fun ω ↦ ?_⟩
  have hpsi := P.isSecondOrderEpiRegularAt_psiUnconstrained hkktO.1 hkktI hILICQ hISOSC' d
  have hsup_eq : (P.activePsiIndex xBar).sup' ⟨Sum.inl 0, P.inl_zero_mem_activePsiIndex hkktO.1⟩
      (fun j ↦ directionalDeriv (P.psiComponent xBar j) xBar d) = 0 :=
    hpsi.2.1.directionalDeriv_eq.symm.trans hψ0
  refine P.altDualSimplex_weak_duality hdual (ω := ω) ?_ (fun i hi hdi ↦ ?_) (fun k ↦ ?_)
    (fun k ↦ ?_)
  · have hact : directionalDeriv (P.psiComponent xBar (Sum.inl 0)) xBar d =
        (P.activePsiIndex xBar).sup' ⟨Sum.inl 0, P.inl_zero_mem_activePsiIndex hkktO.1⟩
          (fun j ↦ directionalDeriv (P.psiComponent xBar j) xBar d) := by
      rw [hsup_eq, P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d (Sum.inl 0),
        hd.1]
    have hle := hpsi.2.2 (Sum.inl 0) (P.inl_zero_mem_activePsiIndex hkktO.1) ω hact
    rwa [P.secondOrderDirectionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d ω
      (Sum.inl 0)] at hle
  · have hmem : Sum.inr (Sum.inl i) ∈ P.activePsiIndex xBar :=
      Iff.mpr P.mem_activePsiIndex_iff (by simp [psiComponent, mem_activeX_iff.mp hi])
    have hact : directionalDeriv (P.psiComponent xBar (Sum.inr (Sum.inl i))) xBar d =
        (P.activePsiIndex xBar).sup' ⟨Sum.inl 0, P.inl_zero_mem_activePsiIndex hkktO.1⟩
          (fun j ↦ directionalDeriv (P.psiComponent xBar j) xBar d) := by
      rw [hsup_eq, P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d]; simp [hdi]
    have hle := hpsi.2.2 (Sum.inr (Sum.inl i)) hmem ω hact
    rwa [P.secondOrderDirectionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d ω] at hle
  · have hmem : Sum.inr (Sum.inr (Sum.inl k)) ∈ P.activePsiIndex xBar :=
      Iff.mpr P.mem_activePsiIndex_iff (by simp [psiComponent, congrFun hkktO.1.1 k])
    have hact : directionalDeriv (P.psiComponent xBar (Sum.inr (Sum.inr (Sum.inl k)))) xBar d =
        (P.activePsiIndex xBar).sup' ⟨Sum.inl 0, P.inl_zero_mem_activePsiIndex hkktO.1⟩
          (fun j ↦ directionalDeriv (P.psiComponent xBar j) xBar d) := by
      rw [hsup_eq, P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d]
      simp [congrFun hd.2.1 k]
    have hle := hpsi.2.2 (Sum.inr (Sum.inr (Sum.inl k))) hmem ω hact
    rwa [P.secondOrderDirectionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d ω] at hle
  · have hmem : Sum.inr (Sum.inr (Sum.inr k)) ∈ P.activePsiIndex xBar :=
      Iff.mpr P.mem_activePsiIndex_iff (by simp [psiComponent, congrFun hkktO.1.1 k])
    have hact : directionalDeriv (P.psiComponent xBar (Sum.inr (Sum.inr (Sum.inr k)))) xBar d =
        (P.activePsiIndex xBar).sup' ⟨Sum.inl 0, P.inl_zero_mem_activePsiIndex hkktO.1⟩
          (fun j ↦ directionalDeriv (P.psiComponent xBar j) xBar d) := by
      rw [hsup_eq, P.directionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d]
      simp [congrFun hd.2.1 k]
    have hle := hpsi.2.2 (Sum.inr (Sum.inr (Sum.inr k))) hmem ω hact
    rwa [P.secondOrderDirectionalDeriv_psiComponent_eq hkktO.1 hkktI hILICQ hISOSC' d ω] at hle

/-- **Theorem A.2 (`theo:PreciseMeaningfulness`, Joint KKT form)**: if `(x̄, ȳ)` satisfies the
joint KKT system together with `(ILICQ)`, `(ISOSC')`, and `(OSOSC')` (requiring neither `(ISCS)`
nor `(OLICQ)`), then `x̄` is a strict local optimal solution of `(P)`. -/
theorem isStrictLocalOptimal_of_jointKKT_of_preciseMeaningfulness
    {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamO : Fin p → ℝ} {sO : Fin n → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hkkt : P.JointKKT xBar yBar lamO sO lamI sI)
    (hILICQ : P.HasILICQ yBar) (hISOSC' : P.HasISOSCPrime xBar yBar)
    (hOSOSC' : P.HasOSOSCPrime xBar yBar sI lamI) :
    P.IsStrictLocalOptimal xBar :=
  P.isStrictLocalOptimal_of_psiUnconstrained_growth hkkt.1.1
    (hasSecondOrderGrowthOn_of_epiRegular
      (fun d ↦ (P.isSecondOrderEpiRegularAt_psiUnconstrained hkkt.1.1 hkkt.2 hILICQ hISOSC' d).1)
      (P.directionalDeriv_psiUnconstrained_nonneg hkkt.1 hkkt.2 hILICQ hISOSC')
      (fun d hd_ne hd0 ↦ P.exists_pos_le_secondOrderDirectionalDeriv_psiUnconstrained
        hkkt.1 hkkt.2 hILICQ hISOSC' hOSOSC'
        ((P.mem_outerCriticalConeAlt_iff_directionalDeriv_psiUnconstrained_eq_zero
          hkkt.1 hkkt.2 hILICQ hISOSC' d).mpr hd0) hd_ne))

/-- **Theorem A.2 (`theo:PreciseMeaningfulness`, Stationarity form)**: if `x̄` is stationary
(`IsStationaryWith x̄ ȳ`) with `(ILICQ)`, `(ISOSC')`, and `(OSOSC')` (for the inner multipliers
`(λ_I, s_I)`), then `x̄` is a strict local optimal solution of `(P)`. -/
theorem isStrictLocalOptimal_of_preciseMeaningfulness
    {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    (hstat : P.IsStationaryWith xBar yBar)
    (hILICQ : P.HasILICQ yBar) (hISOSC' : P.HasISOSCPrime xBar yBar)
    (hOSOSC' : ∀ {lamI : Fin q → ℝ} {sI : Fin m → ℝ},
      P.InnerKKT xBar yBar lamI sI → P.HasOSOSCPrime xBar yBar sI lamI) :
    P.IsStrictLocalOptimal xBar := by
  obtain ⟨_, lamO, sO, lamI, sI, hkkt⟩ := hstat
  exact P.isStrictLocalOptimal_of_jointKKT_of_preciseMeaningfulness hkkt hILICQ hISOSC'
    (hOSOSC' hkkt.2)

end PreciseMeaningfulness

end QuadraticMinMaxProblem

/-! ### 6. Concrete Non-Strictly-Complementary Witness (`(ISCS)` Fails, Theorem A.2 Applies) -/

section NonSCSExample

open Matrix

/-- Concrete quadratic minmax instance (`n = 1, m = 2, p = 0, q = 1`) where inner strict
complementarity `(ISCS)` fails at `(x̄, ȳ) = (![0], ![1, 0])`, yet `(ILICQ)`, `(ISOSC')`,
`(OLICQ)`, and `(OSOSC')` all hold and Theorem A.2 certifies strict local optimality. -/
@[expose] noncomputable def nonSCSExample : QuadraticMinMaxProblem 1 2 0 1 where
  Q11 := !![1]
  Q22 := !![0, 0; 0, 1]
  Q12 := !![1, 0]
  cx := ![-1]
  cy := ![0, 0]
  AO := 0
  bO := 0
  AI := !![0]
  BI := !![1, 1]
  bI := ![1]
  Q11_posSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i; fin_cases j; rfl) fun x ↦ by
      simp only [star_trivial, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero]
      nlinarith [sq_nonneg (x 0)]
  Q22_posSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun y ↦ by
      simp only [star_trivial, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (y 1)]
  p_lt_n := by decide
  q_lt_m := by decide
  nonempty_S x hx := by
    refine ⟨![1, 0], ⟨funext fun i ↦ ?_, fun j ↦ by fin_cases j <;> norm_num⟩, fun y hy ↦ ?_⟩
    · fin_cases i
      simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · have hsum : y 0 + y 1 = 1 := by
        have h0 := congrFun hy.1 0
        simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
          Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        linarith
      have hy0_le : y 0 ≤ 1 := by linarith [hy.2 1]
      have hx0_nn : 0 ≤ x 0 := hx.2 0
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hy.2 0, hy.2 1, sq_nonneg (y 1)]

/-- Outer point `x̄ = (0)` for the non-strictly-complementary witness `nonSCSExample`. -/
@[expose] def nonSCSExample_xBar : Fin 1 → ℝ := ![0]

/-- Inner solution `ȳ = (1, 0)` for the non-strictly-complementary witness `nonSCSExample`. -/
@[expose] def nonSCSExample_yBar : Fin 2 → ℝ := ![1, 0]

/-- Empty outer equality multiplier `λ_O` (`p = 0`) for `nonSCSExample`. -/
@[expose] def nonSCSExample_lamO : Fin 0 → ℝ := 0

/-- Outer complementarity multiplier `s_O = (0)` for `nonSCSExample`. -/
@[expose] def nonSCSExample_sO : Fin 1 → ℝ := ![0]

/-- Inner equality multiplier `λ_I = (0)` for `nonSCSExample`. -/
@[expose] def nonSCSExample_lamI : Fin 1 → ℝ := ![0]

/-- Inner complementarity multiplier `s_I = (0, 0)` (violating `(ISCS)`) for `nonSCSExample`. -/
@[expose] def nonSCSExample_sI : Fin 2 → ℝ := ![0, 0]

theorem nonSCSExample_jointKKT :
    nonSCSExample.JointKKT nonSCSExample_xBar nonSCSExample_yBar nonSCSExample_lamO
      nonSCSExample_sO nonSCSExample_lamI nonSCSExample_sI := by
  refine ⟨⟨⟨funext fun i ↦ i.elim0, fun i ↦ by fin_cases i; simp [nonSCSExample_xBar]⟩,
      fun i ↦ by fin_cases i; simp [nonSCSExample_sO],
      fun i ↦ by fin_cases i; simp [nonSCSExample_xBar, nonSCSExample_sO],
      funext fun i ↦ by
        fin_cases i
        simp only [nonSCSExample, nonSCSExample_xBar, nonSCSExample_yBar, nonSCSExample_lamO,
          nonSCSExample_sO, nonSCSExample_lamI, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
          Matrix.transpose_apply, Matrix.zero_apply, mulVec, dotProduct, Fin.sum_univ_zero,
          Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num⟩,
    ⟨⟨funext fun i ↦ by
        fin_cases i
        simp only [nonSCSExample, nonSCSExample_xBar, nonSCSExample_yBar, Pi.add_apply, mulVec,
          dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num,
      fun j ↦ by fin_cases j <;> simp [nonSCSExample_yBar]⟩,
      fun j ↦ by fin_cases j <;> simp [nonSCSExample_sI],
      fun j ↦ by fin_cases j <;> simp [nonSCSExample_yBar, nonSCSExample_sI],
      funext fun j ↦ by
        fin_cases j <;>
          simp only [nonSCSExample, nonSCSExample_xBar, nonSCSExample_yBar, nonSCSExample_lamI,
            nonSCSExample_sI, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Matrix.transpose_apply,
            mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          norm_num⟩⟩

/-- Inner strict complementarity `(ISCS)` fails at `j = 1` (`ȳ_1 = 0` and `s_{I,1} = 0`). -/
theorem nonSCSExample_not_ISCS :
    ¬ QuadraticMinMaxProblem.HasInnerStrictCompl nonSCSExample_yBar nonSCSExample_sI := by
  intro h; have h1 := h 1
  simp [nonSCSExample_yBar, nonSCSExample_sI] at h1

theorem nonSCSExample_hasILICQ : nonSCSExample.HasILICQ nonSCSExample_yBar := by
  rw [QuadraticMinMaxProblem.hasILICQ_iff_mulVec_injective]; intro u₁ u₂ hu
  have h0 : Matrix.fromCols nonSCSExample.BIᵀ (activeYMat nonSCSExample_yBar)ᵀ *ᵥ
      (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
  rw [Matrix.fromCols_mulVec] at h0
  have hj0 := congrFun h0 0; have hj1 := congrFun h0 1
  rw [Pi.add_apply, activeYMat_transpose_mulVec] at hj0 hj1
  rw [dite_eq_right (by simp [nonSCSExample_yBar])] at hj0
  rw [dite_eq_left (by simp [nonSCSExample_yBar])] at hj1
  simp only [nonSCSExample, Pi.zero_apply, mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply, add_zero] at hj0 hj1
  have huL : ∀ i : Fin 1, (u₁ - u₂) (Sum.inl i) = 0 := fun i ↦ by
    fin_cases i; change (u₁ - u₂) (Sum.inl 0) = 0; linarith
  have huR : ∀ j : ↥(activeY nonSCSExample_yBar), (u₁ - u₂) (Sum.inr j) = 0 :=
    fun ⟨j, hj⟩ ↦ by
      rw [mem_activeY_iff] at hj; fin_cases j
      · simp [nonSCSExample_yBar] at hj
      · dsimp at *; linarith [huL 0]
  ext (i | j) <;> [exact sub_eq_zero.mp (huL i); exact sub_eq_zero.mp (huR j)]

theorem nonSCSExample_hasISOSCPrime :
    nonSCSExample.HasISOSCPrime nonSCSExample_xBar nonSCSExample_yBar := by
  intro d hd hne
  have hBI : d 0 + d 1 = 0 := by
    have h0 := congrFun hd.2.1 0
    simpa [nonSCSExample, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] using h0
  have hd1_ne : d 1 ≠ 0 := fun h0 ↦ hne (funext fun j ↦ by
    fin_cases j
    · simp only [h0, add_zero] at hBI; exact hBI
    · exact h0)
  simp only [nonSCSExample, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_pos_of_ne_zero hd1_ne]

theorem nonSCSExample_hasOLICQ : nonSCSExample.HasOLICQ nonSCSExample_xBar := by
  rw [QuadraticMinMaxProblem.hasOLICQ_iff_mulVec_injective]; intro u₁ u₂ hu
  have h0 : Matrix.fromCols nonSCSExample.AOᵀ (activeXMat nonSCSExample_xBar)ᵀ *ᵥ
      (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
  rw [Matrix.fromCols_mulVec] at h0
  have hi0 := congrFun h0 0
  rw [Pi.add_apply, activeXMat_transpose_mulVec,
    dite_eq_left (by simp [nonSCSExample_xBar])] at hi0
  simp only [nonSCSExample, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply,
    zero_add] at hi0
  ext (k | i)
  · exact k.elim0
  · rcases i with ⟨i, _⟩; fin_cases i; exact sub_eq_zero.mp hi0

theorem nonSCSExample_hasOSOSCPrime :
    nonSCSExample.HasOSOSCPrime nonSCSExample_xBar nonSCSExample_yBar
      nonSCSExample_sI nonSCSExample_lamI := by
  intro d _ hne
  have hd0_ne : d 0 ≠ 0 := fun h0 ↦ hne (funext fun i ↦ by fin_cases i; exact h0)
  refine ⟨![0, 0], ⟨fun j _ hs ↦ by fin_cases j <;> simp [nonSCSExample_sI] at hs,
    fun j _ _ ↦ by fin_cases j <;> norm_num,
    funext fun i ↦ by
      fin_cases i
      simp only [nonSCSExample, Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_one,
        Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring⟩, ?_⟩
  rw [QuadraticMinMaxProblem.jointQ_elim_expand]
  simp only [nonSCSExample, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_pos_of_ne_zero hd0_ne]

/-- Strict local optimality certificate at `x̄ = ![0]` via Theorem A.2 despite `(ISCS)` failure. -/
theorem alternativeMeaningfulness_nonSCS_example :
    nonSCSExample.IsStrictLocalOptimal nonSCSExample_xBar :=
  nonSCSExample.isStrictLocalOptimal_of_jointKKT_of_preciseMeaningfulness
    nonSCSExample_jointKKT nonSCSExample_hasILICQ nonSCSExample_hasISOSCPrime
    nonSCSExample_hasOSOSCPrime

end NonSCSExample

end Papers.arxiv_2608_17830
