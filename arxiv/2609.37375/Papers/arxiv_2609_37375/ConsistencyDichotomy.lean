module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.SectorDichotomy

/-!
# The Consistency Dichotomy and Perfect-Record Phenomenon

This module formalizes the consistency dichotomy for branch structures (Theorem 4.4
`\label{thm:dichotomy}`) and the perfect-record phenomenon (Remark 4.5 `\label{rem:perfect}`)
from Section 4.1 of Andrew Lesniewski, *"Consistent histories and the
ultrametric on infinite tensor products of Hilbert spaces"* (`arXiv:2609.37375v1`), under standard
Lean axioms.

## Main declarations

* `BranchStructure.cumulativeFidelity_eq_partialOverlapProd`,
  `BranchStructure.consistency_dichotomy_equiv`,
  `BranchStructure.consistency_dichotomy_not_equiv`: the consistency dichotomy (Theorem 4.4).
* `BranchStructure.dowkerHalliwellRatio_eq_zero_of_stepFidelity_eq_zero`,
  `BranchStructure.perfect_record_consistency_without_sector_separation`,
  `exists_perfect_record_histories`: exact consistency without sector separation (Remark 4.5).

## Source correspondence

* Section 4.1: Theorem 4.4 and Remark 4.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter
open scoped Real NNReal ENNReal ComplexInnerProductSpace BigOperators Topology

universe u

section ConsistencyDichotomy

variable {X : Type*} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace BranchStructure

variable (B : BranchStructure X H)

theorem cumulativeFidelity_eq_partialOverlapProd (Ω Θ : History X) (N : ℕ) :
    B.record.cumulativeFidelity Ω Θ N =
      partialOverlapProd (B.record.recordSeq Ω) (B.record.recordSeq Θ) N :=
  rfl

section CompleteDichotomy

variable [CompleteSpace H]

/-- First branch of the consistency dichotomy for histories: if
$\sum_m b_m(\boldsymbol{\Omega}, \boldsymbol{\Theta}) < \infty$, then the record sequences
$R(\boldsymbol{\Omega})$ and $R(\boldsymbol{\Theta})$ are weakly equivalent,
$|\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})|$ converges to $\prod_m F_m$, this
limit is strictly positive if and only if $F_m > 0$ for every $m$, and the induced product states
on $\mathfrak{A}$ are quasi-equivalent. -/
theorem consistency_dichotomy_equiv {Ω Θ : History X} (h : B.record.MergerEquiv Ω Θ) :
    WeakEquiv (B.record.recordSeq Ω) (B.record.recordSeq Θ) ∧
      Tendsto (fun N => ‖B.dowkerHalliwellRatio Ω Θ N‖) atTop
        (𝓝 (infiniteOverlapProd (B.record.recordSeq Ω) (B.record.recordSeq Θ))) ∧
      (0 < infiniteOverlapProd (B.record.recordSeq Ω) (B.record.recordSeq Θ) ↔
        ∀ m, 0 < B.record.stepFidelity Ω Θ m) ∧
      StateQuasiEquiv (productState (B.record.recordSeq Ω))
        (productState (B.record.recordSeq Θ))
        (productState_mem_stateSpace _) (productState_mem_stateSpace _) := by
  have hw : WeakEquiv (B.record.recordSeq Ω) (B.record.recordSeq Θ) := h
  obtain ⟨htend, hpos_iff, _, _, hq⟩ :=
    kakutani_vonNeumann_equiv (R := B.record.recordSeq Ω) (R' := B.record.recordSeq Θ) hw
  have hnorm_eq : (fun N => ‖B.dowkerHalliwellRatio Ω Θ N‖) =
      partialOverlapProd (B.record.recordSeq Ω) (B.record.recordSeq Θ) := by
    ext N
    exact B.norm_dowkerHalliwellRatio Ω Θ N
  refine ⟨hw, hnorm_eq.symm ▸ htend, ?_, hq⟩
  rw [hpos_iff]
  refine forall_congr' fun m => ?_
  change ⟪B.record.vec (Ω m), B.record.vec (Θ m)⟫ ≠ 0 ↔
    0 < ‖⟪B.record.vec (Ω m), B.record.vec (Θ m)⟫‖
  exact norm_pos_iff.symm

/-- Second branch of the consistency dichotomy for histories: if
$\sum_m b_m(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = \infty$, then
$\lim_{N \to \infty} \mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 0$, the record
sectors are mutually orthogonal for every choice of per-register phases, the induced product states
on $\mathfrak{A}$ are disjoint, and no quasi-local observable connects the two branches. -/
theorem consistency_dichotomy_not_equiv {Ω Θ : History X} (h : ¬ B.record.MergerEquiv Ω Θ) :
    Tendsto (fun N => B.dowkerHalliwellRatio Ω Θ N) atTop (𝓝 0) ∧
      (∀ (θ θ' : ℕ → ℝ) ⦃Φ Ψ : InfiniteTensorSpace H⦄,
        Φ ∈ sectorSubspace ((B.record.recordSeq Ω).phaseShift θ) →
        Ψ ∈ sectorSubspace ((B.record.recordSeq Θ).phaseShift θ') → ⟪Φ, Ψ⟫ = 0) ∧
      StateDisjoint (productState (B.record.recordSeq Ω))
        (productState (B.record.recordSeq Θ))
        (productState_mem_stateSpace _) (productState_mem_stateSpace _) ∧
      (∀ ⦃A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H⦄,
        A ∈ quasiLocalAlgebra H →
        ∀ ⦃Φ Ψ : InfiniteTensorSpace H⦄,
          Φ ∈ sectorSubspace (B.record.recordSeq Ω) →
          Ψ ∈ sectorSubspace (B.record.recordSeq Θ) → ⟪Φ, A Ψ⟫ = 0) := by
  have hw : ¬ WeakEquiv (B.record.recordSeq Ω) (B.record.recordSeq Θ) := h
  obtain ⟨_, hprod_zero, horth, hdisj, hsup⟩ :=
    kakutani_vonNeumann_not_equiv (R := B.record.recordSeq Ω) (R' := B.record.recordSeq Θ) hw
  have hnorm_eq : (fun N => ‖B.dowkerHalliwellRatio Ω Θ N‖) =
      partialOverlapProd (B.record.recordSeq Ω) (B.record.recordSeq Θ) := by
    ext N
    exact B.norm_dowkerHalliwellRatio Ω Θ N
  have h_dh_zero : Tendsto (fun N => B.dowkerHalliwellRatio Ω Θ N) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm_eq.symm ▸ hprod_zero)
  exact ⟨h_dh_zero, horth, hdisj, hsup⟩

end CompleteDichotomy

/-- A single registration step $m_0$ with orthogonal records ($F_{m_0} = 0$) annihilates the
Dowker--Halliwell ratio for all $N > m_0$. -/
theorem dowkerHalliwellRatio_eq_zero_of_stepFidelity_eq_zero {Ω Θ : History X} {m₀ : ℕ}
    (h0 : B.record.stepFidelity Ω Θ m₀ = 0) {N : ℕ} (hN : m₀ < N) :
    B.dowkerHalliwellRatio Ω Θ N = 0 := by
  rw [← norm_eq_zero, B.norm_dowkerHalliwellRatio, B.record.cumulativeFidelity_def]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hN) h0

/-- Perfect-record phenomenon: if a pair of histories is recorded orthogonally at a
single step $m_0$ ($F_{m_0} = 0$) and with unit fidelity at all other steps ($F_m = 1$ for
$m \neq m_0$), then the Dowker--Halliwell ratio vanishes identically for all $N > m_0$ (yielding
exact consistency), while $\sum_m b_m = 1 < \infty$ so the histories remain merger-equivalent and no
asymptotic sector separation occurs. -/
theorem perfect_record_consistency_without_sector_separation {Ω Θ : History X} {m₀ : ℕ}
    (h0 : B.record.stepFidelity Ω Θ m₀ = 0)
    (h1 : ∀ m ≠ m₀, B.record.stepFidelity Ω Θ m = 1) :
    (∀ N > m₀, B.dowkerHalliwellRatio Ω Θ N = 0) ∧
      Tendsto (fun N => B.dowkerHalliwellRatio Ω Θ N) atTop (𝓝 0) ∧
      B.record.MergerEquiv Ω Θ ∧
      WeakEquiv (B.record.recordSeq Ω) (B.record.recordSeq Θ) ∧
      ∑' m, B.record.stepDefect Ω Θ m = 1 := by
  have hdh : ∀ N > m₀, B.dowkerHalliwellRatio Ω Θ N = 0 :=
    fun N hN => B.dowkerHalliwellRatio_eq_zero_of_stepFidelity_eq_zero h0 hN
  have htend : Tendsto (fun N => B.dowkerHalliwellRatio Ω Θ N) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop m₀] with N hN
    exact (hdh N hN).symm
  have hdef_ne : ∀ m ≠ m₀, B.record.stepDefect Ω Θ m = 0 := by
    intro m hm
    rw [B.record.stepDefect_def, h1 m hm, sub_self]
  have hdef_eq : B.record.stepDefect Ω Θ m₀ = 1 := by
    rw [B.record.stepDefect_def, h0, sub_zero]
  have hmerger : B.record.MergerEquiv Ω Θ :=
    summable_of_ne_finset_zero (s := {m₀}) fun m hm =>
      hdef_ne m (Finset.notMem_singleton.mp hm)
  have htsum : ∑' m, B.record.stepDefect Ω Θ m = 1 := by
    rw [tsum_eq_single m₀ hdef_ne, hdef_eq]
  exact ⟨hdh, htend, hmerger, hmerger, htsum⟩

end BranchStructure

/-- Explicit two-outcome record family and pair of histories realizing the perfect-record
phenomenon: given orthogonal unit vectors $u, v \in H$, the histories
$\boldsymbol{\Omega} = (0, 0, 0, \dots)$ and $\boldsymbol{\Theta} = (1, 0, 0, \dots)$ have
$F_0 = 0$ and $F_m = 1$ for all $m \ge 1$, so the Dowker--Halliwell ratio vanishes for all
$N \ge 1$ while $\boldsymbol{\Omega} \sim \boldsymbol{\Theta}$ ($\sum_m b_m = 1 < \infty$). -/
theorem exists_perfect_record_histories {u v : H}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ∃ (B : BranchStructure Bool H) (Ω Θ : History Bool),
      B.record.stepFidelity Ω Θ 0 = 0 ∧
      (∀ m ≥ 1, B.record.stepFidelity Ω Θ m = 1) ∧
      (∀ N ≥ 1, B.dowkerHalliwellRatio Ω Θ N = 0) ∧
      B.record.MergerEquiv Ω Θ ∧
      ∑' m, B.record.stepDefect Ω Θ m = 1 := by
  let r : RecordFamily Bool H :=
    { vec := fun b => if b then v else u
      norm_vec := fun b => by cases b <;> simp [hu, hv] }
  let B : BranchStructure Bool H :=
    { record := r
      amplitude := fun _ _ => 1
      amplitude_ne_zero := fun _ _ => one_ne_zero }
  let Ω : History Bool := fun _ => false
  let Θ : History Bool := fun m => m == 0
  have h0 : B.record.stepFidelity Ω Θ 0 = 0 := by
    change ‖⟪u, v⟫‖ = 0
    simp [huv]
  have h1 : ∀ m ≠ 0, B.record.stepFidelity Ω Θ m = 1 := by
    intro m hm
    have hbeq : (m == 0) = false := beq_false_of_ne hm
    change r.twoPointFidelity false (m == 0) = 1
    rw [hbeq]
    exact r.twoPointFidelity_self false
  obtain ⟨hdh, _, hmerger, _, htsum⟩ :=
    B.perfect_record_consistency_without_sector_separation h0 h1
  exact ⟨B, Ω, Θ, h0, fun m hm => h1 m (Nat.ne_of_gt hm), hdh, hmerger, htsum⟩

end ConsistencyDichotomy
end Papers.arxiv_2609_37375
