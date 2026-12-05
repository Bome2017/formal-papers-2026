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

public import Papers.arxiv_2607_11626.BregmanConvergence
public import Papers.arxiv_2607_11626.MonotoneInverses
public import Papers.arxiv_2607_11626.Visitation

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Policy Mirror Descent Objective, Root-Finding Solver, and Uniqueness

Sections 2.2 and 3.5 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent Methods*,
`arXiv:2607.11626v1`): the unregularized PMD subproblem objective `pmdObjective`, the step and
sequence predicates `IsPMDStep` and `IsPMDSeq`, and the full 1D root-finding solver constructing
the unique PMD update `pmdStep` / `pmdNext` / `pmdSeq` along with its KKT optimality certificate.

## Main declarations

- `pmdObjective`, `IsPMDStep`, `IsPMDSeq`: PMD maximization objective and update predicates.
- `pmdRootTerm`, `pmdNu`, `pmdNu_spec`, `pmdNu_unique`: Section 3.5 root-finding function and
  existence and uniqueness of the Lagrange multiplier root `ν_s`.
- `pmdStep`, `pmdStep_mem_interior`, `pmdStep_kkt`, `pmdObjective_sub_ge_policyBregmanDiv`:
  canonical single-state PMD step, KKT identity, and strict Bregman optimality gap.
- `pmdNext`, `pmdSeq`, `isPMDStep_iff_eq_pmdNext`, `isPMDSeq_pmdSeq`: existence and uniqueness
  of PMD policy updates and full trajectories.

## Source correspondence

- `main.tex`:
  - `\eqref{eq:PMD}` (lines 468–471): `pmdObjective`, `IsPMDStep`, `IsPMDSeq`.
  - Section 3.5 (lines 936–981): `pmdRootTerm`, `pmdNu`, `pmdStep`, `pmdNext`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2607_11626

/-! ### Domain Interior Boundaries and PMD Objective Definitions -/

section ObjectiveAndHelpers

lemma zero_lt_of_notMem_interior {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    (h0 : (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤})
    {z : ℝ} (hz : z ∈ interior {x : ℝ | ψ x ≠ ⊤}) : 0 < z := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hneg
  · exact h0 hz
  · have hm : (1 / 2 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
      hψ.Ioo_subset_interior_dom (by norm_num)
    have hmem := hψ.convex_interior_dom.ordConnected.out hz hm ⟨hneg.le, by norm_num⟩
    exact h0 hmem

lemma lt_one_of_notMem_interior {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    (h1 : (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤})
    {z : ℝ} (hz : z ∈ interior {x : ℝ | ψ x ≠ ⊤}) : z < 1 := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
  · exact h1 hz
  · have hm : (1 / 2 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
      hψ.Ioo_subset_interior_dom (by norm_num)
    have hmem := hψ.convex_interior_dom.ordConnected.out hm hz ⟨by norm_num, hgt.le⟩
    exact h1 hmem

lemma two_le_card_of_one_notMem_interior {A : Type*} [Fintype A] [Nonempty A]
    {ψ : ℝ → EReal} (h1 : (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤})
    {q : PMF A} (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    2 ≤ Fintype.card A := by
  have hpos : 0 < Fintype.card A := Fintype.card_pos
  by_contra hlt
  have h1c : Fintype.card A = 1 := by omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp h1c
  have hsum := q.sum_toReal_eq_one
  rw [Finset.sum_eq_single a₀ (fun b _ hba ↦ by
    exfalso
    have hb : b ∈ (Finset.univ : Finset A) := Finset.mem_univ b
    rw [ha₀, Finset.mem_singleton] at hb
    exact hba hb) (fun h ↦ (h (Finset.mem_univ a₀)).elim)] at hsum
  exact h1 (hsum ▸ hq a₀)

/-- Unregularized single-state PMD maximization objective:
$\eta \langle p, q_{\mathrm{val}} \rangle - D_h(p \| q)$. -/
def pmdObjective {A : Type*} [Fintype A] (ψ : ℝ → EReal) (η : ℝ) (qVal : A → ℝ)
    (q p : PMF A) : ℝ :=
  η * (∑ a : A, (p a).toReal * qVal a) - policyBregmanDiv ψ p q

lemma pmdObjective_def {A : Type*} [Fintype A] (ψ : ℝ → EReal) (η : ℝ) (qVal : A → ℝ)
    (q p : PMF A) :
    pmdObjective ψ η qVal q p =
      η * (∑ a : A, (p a).toReal * qVal a) - policyBregmanDiv ψ p q := rfl

/-- Single-step PMD update relation: $\pi_{\mathrm{next}}(\cdot \mid s)$ maximizes
$\eta \langle p, Q^{\pi_{\mathrm{curr}}}(s, \cdot) \rangle - D_h(p \| \pi_{\mathrm{curr}}
(\cdot \mid s))$ over $p \in \Delta(\mathcal{A})$ at every state $s$. -/
def IsPMDStep {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : ℝ → EReal) (η : ℝ) (πCurr πNext : S → PMF A) : Prop :=
  ∀ s : S, ∀ p : PMF A,
    pmdObjective ψ η (policyActionVal P r hγ₀ hγ₁ πCurr s) (πCurr s) p ≤
      pmdObjective ψ η (policyActionVal P r hγ₀ hγ₁ πCurr s) (πCurr s) (πNext s)

lemma isPMDStep_def {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : ℝ → EReal) (η : ℝ) (πCurr πNext : S → PMF A) :
    IsPMDStep P r hγ₀ hγ₁ ψ η πCurr πNext =
      ∀ s : S, ∀ p : PMF A,
        pmdObjective ψ η (policyActionVal P r hγ₀ hγ₁ πCurr s) (πCurr s) p ≤
          pmdObjective ψ η (policyActionVal P r hγ₀ hγ₁ πCurr s) (πCurr s) (πNext s) := rfl

/-- Infinite policy sequence generated by unregularized PMD with constant step size $\eta$. -/
def IsPMDSeq {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : ℝ → EReal) (η : ℝ) (π : ℕ → S → PMF A) : Prop :=
  ∀ k : ℕ, IsPMDStep P r hγ₀ hγ₁ ψ η (π k) (π (k + 1))

lemma isPMDSeq_def {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : ℝ → EReal) (η : ℝ) (π : ℕ → S → PMF A) :
    IsPMDSeq P r hγ₀ hγ₁ ψ η π =
      ∀ k : ℕ, IsPMDStep P r hγ₀ hγ₁ ψ η (π k) (π (k + 1)) := rfl

end ObjectiveAndHelpers

/-! ### Section 3.5 Root-Finding Solver and Uniqueness -/

section RootFindingSolver

/-- Dual threshold argument $\max\{y, \psi'(0^+)\}$ when $0 \in \mathrm{int}(\mathrm{dom}\,\psi)$
and $y$ otherwise. -/
def pmdArg (ψ : ℝ → EReal) (y : ℝ) : ℝ := by
  classical
  exact if (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} then
    max y (deriv (fun z ↦ (ψ z).toReal) 0)
  else y

/-- Dual-to-primal coordinate map $(\psi')^{-1}(\max\{y, \psi'(0^+)\})$. -/
def pmdRootTerm (ψ : ℝ → EReal) (y : ℝ) : ℝ :=
  strictMonoInv (interior {x : ℝ | ψ x ≠ ⊤}) (deriv (fun z ↦ (ψ z).toReal)) (pmdArg ψ y)

/-- Valid domain predicate ensuring `pmdArg ψ y` lies in the range of `ψ'` on
$\mathrm{int}(\mathrm{dom}\,\psi)$. -/
def pmdValidArg (ψ : ℝ → EReal) (y : ℝ) : Prop :=
  pmdArg ψ y ∈ deriv (fun z ↦ (ψ z).toReal) '' interior {x : ℝ | ψ x ≠ ⊤}

private lemma pmdArg_mono (ψ : ℝ → EReal) : Monotone (pmdArg ψ) := by
  classical
  intro y₁ y₂ hy
  dsimp only [pmdArg]
  split_ifs
  · exact max_le_max_right _ hy
  · exact hy

private lemma continuous_pmdArg (ψ : ℝ → EReal) : Continuous (pmdArg ψ) := by
  classical
  change Continuous (fun y ↦ if (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} then
    max y (deriv (fun z ↦ (ψ z).toReal) 0) else y)
  split_ifs
  · exact continuous_id.max continuous_const
  · exact continuous_id

private lemma pmdRootTerm_mem_interior {ψ : ℝ → EReal} {y : ℝ} (hy : pmdValidArg ψ y) :
    pmdRootTerm ψ y ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
  strictMonoInv_mem hy

private lemma pmdRootTerm_nonneg {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) {y : ℝ}
    (hy : pmdValidArg ψ y) : 0 ≤ pmdRootTerm ψ y := by
  classical
  by_cases h0 : (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}
  · have harg : deriv (fun z ↦ (ψ z).toReal) 0 ≤ pmdArg ψ y := by
      simp only [pmdArg, h0, ↓reduceIte, le_max_iff, le_rfl, or_true]
    exact (le_strictMonoInv_iff hψ.strictMonoOn_deriv_interior h0 hy).mpr harg
  · exact (zero_lt_of_notMem_interior hψ h0 (pmdRootTerm_mem_interior hy)).le

private lemma pmdRootTerm_le_of_le_deriv {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    {y x : ℝ} (hx : x ∈ interior {z : ℝ | ψ z ≠ ⊤}) (hx0 : 0 ≤ x)
    (hy : pmdValidArg ψ y) (hle : y ≤ deriv (fun z ↦ (ψ z).toReal) x) :
    pmdRootTerm ψ y ≤ x := by
  classical
  rw [pmdRootTerm, strictMonoInv_le_iff hψ.strictMonoOn_deriv_interior hx hy]
  dsimp only [pmdArg]
  split_ifs with h0
  · exact max_le hle (deriv_le_deriv_of_mem_interior hψ h0 hx hx0)
  · exact hle

private lemma le_pmdRootTerm_of_deriv_le {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    {y x : ℝ} (hx : x ∈ interior {z : ℝ | ψ z ≠ ⊤})
    (hy : pmdValidArg ψ y) (hle : deriv (fun z ↦ (ψ z).toReal) x ≤ y) :
    x ≤ pmdRootTerm ψ y := by
  classical
  rw [pmdRootTerm, le_strictMonoInv_iff hψ.strictMonoOn_deriv_interior hx hy]
  dsimp only [pmdArg]
  split_ifs
  · exact hle.trans (le_max_left _ _)
  · exact hle

private lemma pmdRootTerm_monoOn {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) :
    MonotoneOn (pmdRootTerm ψ) {y | pmdValidArg ψ y} := by
  intro y₁ hy₁ y₂ hy₂ hle
  exact strictMonoOn_strictMonoInv hψ.strictMonoOn_deriv_interior |>.monotoneOn
    hy₁ hy₂ (pmdArg_mono ψ hle)

private lemma pmdRootTerm_lt_of_pos {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    {y₁ y₂ : ℝ} (hy₁ : pmdValidArg ψ y₁) (hy₂ : pmdValidArg ψ y₂)
    (hpos : 0 < pmdRootTerm ψ y₁) (hlt : y₁ < y₂) :
    pmdRootTerm ψ y₁ < pmdRootTerm ψ y₂ := by
  classical
  have harg : pmdArg ψ y₁ < pmdArg ψ y₂ := by
    dsimp only [pmdArg]
    split_ifs with h0
    · have hgt : deriv (fun z ↦ (ψ z).toReal) 0 < pmdArg ψ y₁ := by
        rw [← apply_strictMonoInv hy₁]
        exact hψ.strictMonoOn_deriv_interior h0 (pmdRootTerm_mem_interior hy₁) hpos
      have h' : deriv (fun z ↦ (ψ z).toReal) 0 < y₁ := by
        by_contra hle
        have hmax : max y₁ (deriv (fun z ↦ (ψ z).toReal) 0) =
            deriv (fun z ↦ (ψ z).toReal) 0 := max_eq_right (not_lt.mp hle)
        simp only [pmdArg, h0, ↓reduceIte, hmax] at hgt
        exact lt_irrefl _ hgt
      rw [max_eq_left h'.le]
      exact hlt.trans_le (le_max_left _ _)
    · exact hlt
  exact strictMonoOn_strictMonoInv hψ.strictMonoOn_deriv_interior hy₁ hy₂ harg

private lemma pmdValidArg_of_le {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    {u₂ y : ℝ} (hu₂ : u₂ ∈ interior {x : ℝ | ψ x ≠ ⊤}) (hu₂_pos : 0 < u₂)
    (hy : y ≤ deriv (fun z ↦ (ψ z).toReal) u₂) :
    pmdValidArg ψ y := by
  classical
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  refine mem_image_deriv_interior hψ ?_ ?_
  · by_cases h0 : (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}
    · refine ⟨0, h0, ?_⟩
      simp only [pmdArg, h0, ↓reduceIte, le_max_iff, le_rfl, or_true]
    · obtain ⟨x₁, hx₁_le, hx₁_mem⟩ :=
        ((Filter.tendsto_atBot.mp (tendsto_deriv_nhdsGT_zero_atBot hψ h0) y).and
          (Ioo_mem_nhdsGT zero_lt_one)).exists
      refine ⟨x₁, hψ.Ioo_subset_interior_dom hx₁_mem, ?_⟩
      simpa only [pmdArg, h0, ↓reduceIte] using hx₁_le
  · refine ⟨u₂, hu₂, ?_⟩
    dsimp only [pmdArg]
    split_ifs with h0
    · exact max_le hy (deriv_le_deriv_of_mem_interior hψ h0 hu₂ hu₂_pos.le)
    · exact hy

private lemma pmdValidArg_of_one_notMem_interior {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    (h1 : (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤}) (y : ℝ) : pmdValidArg ψ y := by
  obtain ⟨u₂, hy_le, hu₂_mem⟩ :=
    ((Filter.tendsto_atTop.mp (tendsto_deriv_nhdsLT_one_atTop hψ h1) y).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact pmdValidArg_of_le hψ (hψ.Ioo_subset_interior_dom hu₂_mem) hu₂_mem.1 hy_le

/-- Dual linear-plus-gradient score vector $\theta_a = \psi'(q(a)) + \eta q_{\mathrm{val}}(a)$. -/
def pmdTheta {A : Type*} (ψ : ℝ → EReal) (η : ℝ) (qVal : A → ℝ) (q : PMF A) (a : A) : ℝ :=
  deriv (fun z ↦ (ψ z).toReal) (q a).toReal + η * qVal a

lemma pmdTheta_def {A : Type*} (ψ : ℝ → EReal) (η : ℝ) (qVal : A → ℝ) (q : PMF A) (a : A) :
    pmdTheta ψ η qVal q a = deriv (fun z ↦ (ψ z).toReal) (q a).toReal + η * qVal a := rfl

/-- Existence of a Lagrange multiplier normalization root $\nu$ for the 1D PMD equations. -/
theorem exists_pmdNu {A : Type*} [Fintype A] [Nonempty A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) (θ : A → ℝ)
    (hcard : (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤} → 2 ≤ Fintype.card A) :
    ∃ ν : ℝ, (∀ a : A, pmdValidArg ψ (θ a + ν)) ∧
      ∑ a : A, pmdRootTerm ψ (θ a + ν) = 1 := by
  classical
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  let ε : ℝ := 1 / (2 * (Fintype.card A : ℝ))
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    dsimp only [ε]
    rw [div_lt_one (by positivity)]
    linarith
  have hε_int : ε ∈ interior {x : ℝ | ψ x ≠ ⊤} := hψ.Ioo_subset_interior_dom ⟨hε0, hε1⟩
  obtain ⟨aMax, -, haMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty θ
  obtain ⟨aMin, -, haMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty θ
  let θMax : ℝ := Finset.univ.sup' Finset.univ_nonempty θ
  let θMin : ℝ := Finset.univ.inf' Finset.univ_nonempty θ
  let ν₁ : ℝ := g' ε - θMax
  have hleft_valid : ∀ a : A, pmdValidArg ψ (θ a + ν₁) := fun a ↦ by
    have hle : θ a + ν₁ ≤ g' ε := by
      have ha : θ a ≤ θMax := Finset.le_sup' θ (Finset.mem_univ a)
      dsimp only [ν₁]; linarith
    exact pmdValidArg_of_le hψ hε_int hε0 hle
  have hsum_left : ∑ a : A, pmdRootTerm ψ (θ a + ν₁) < 1 := by
    have hpt : ∀ a : A, pmdRootTerm ψ (θ a + ν₁) ≤ ε := fun a ↦ by
      have hle : θ a + ν₁ ≤ g' ε := by
        have ha : θ a ≤ θMax := Finset.le_sup' θ (Finset.mem_univ a)
        dsimp only [ν₁]; linarith
      exact pmdRootTerm_le_of_le_deriv hψ hε_int hε0.le (hleft_valid a) hle
    calc ∑ a : A, pmdRootTerm ψ (θ a + ν₁)
        ≤ ∑ _a : A, ε := Finset.sum_le_sum fun a _ ↦ hpt a
      _ = (Fintype.card A : ℝ) * ε := by simp
      _ = 1 / 2 := by dsimp only [ε]; field_simp [hcard_pos.ne']
      _ < 1 := by norm_num
  by_cases h1 : (1 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}
  · obtain ⟨δ, hδ, hsub⟩ := exists_pos_Ioo_one_add_subset_interior_dom hψ h1
    let u₂ : ℝ := 1 + δ / 2
    have hu₂_int : u₂ ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
      hsub ⟨by dsimp only [u₂]; linarith, by dsimp only [u₂]; linarith⟩
    have hu₂_pos : 0 < u₂ := by dsimp only [u₂]; linarith
    let ν₂ : ℝ := g' u₂ - θMax
    have hν₁₂ : ν₁ ≤ ν₂ := by
      dsimp only [ν₁, ν₂]
      linarith [hψ.strictMonoOn_deriv_interior hε_int hu₂_int (by dsimp only [u₂]; linarith)]
    have hvalid : ∀ ν ∈ Set.Icc ν₁ ν₂, ∀ a : A, pmdValidArg ψ (θ a + ν) := fun ν hν a ↦ by
      have hle : θ a + ν ≤ g' u₂ := by
        have ha : θ a ≤ θMax := Finset.le_sup' θ (Finset.mem_univ a)
        linarith [hν.2]
      exact pmdValidArg_of_le hψ hu₂_int hu₂_pos hle
    have hsum_right : 1 < ∑ a : A, pmdRootTerm ψ (θ a + ν₂) := by
      have hmax_eq : θ aMax + ν₂ = g' u₂ := by
        have heq : θ aMax = θMax := haMax.symm
        dsimp only [ν₂]; linarith
      have haMax_ge : u₂ ≤ pmdRootTerm ψ (θ aMax + ν₂) :=
        le_pmdRootTerm_of_deriv_le hψ hu₂_int (hvalid ν₂ ⟨hν₁₂, le_rfl⟩ aMax) hmax_eq.ge
      have hsingle := Finset.single_le_sum (f := fun a ↦ pmdRootTerm ψ (θ a + ν₂))
        (fun a _ ↦ pmdRootTerm_nonneg hψ (hvalid ν₂ ⟨hν₁₂, le_rfl⟩ a)) (Finset.mem_univ aMax)
      have hu2_gt : 1 < u₂ := by dsimp only [u₂]; linarith
      linarith
    have hcont : ContinuousOn (fun ν ↦ ∑ a : A, pmdRootTerm ψ (θ a + ν)) (Set.Icc ν₁ ν₂) := by
      refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
      have hinv := continuousOn_strictMonoInv_of_ordConnected hψ.convex_interior_dom.ordConnected
        hψ.strictMonoOn_deriv_interior
      refine hinv.comp ((continuous_pmdArg ψ).comp
        (continuous_const.add continuous_id)).continuousOn fun ν hν ↦ ?_
      exact hvalid ν hν a
    obtain ⟨ν, hν_mem, hν_eq⟩ := intermediate_value_Icc hν₁₂ hcont ⟨hsum_left.le, hsum_right.le⟩
    exact ⟨ν, hvalid ν hν_mem, hν_eq⟩
  · have h2 : 2 ≤ Fintype.card A := hcard h1
    let u₂ : ℝ := 3 / 4
    have hu₂_int : u₂ ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
      hψ.Ioo_subset_interior_dom (by norm_num)
    let ν₂ : ℝ := g' u₂ - θMin
    have hvalid : ∀ ν : ℝ, ∀ a : A, pmdValidArg ψ (θ a + ν) :=
      fun ν a ↦ pmdValidArg_of_one_notMem_interior hψ h1 (θ a + ν)
    have hsum_right : 1 < ∑ a : A, pmdRootTerm ψ (θ a + ν₂) := by
      have hpt : ∀ a : A, u₂ ≤ pmdRootTerm ψ (θ a + ν₂) := fun a ↦ by
        have hge : g' u₂ ≤ θ a + ν₂ := by
          have ha : θMin ≤ θ a := Finset.inf'_le θ (Finset.mem_univ a)
          dsimp only [ν₂]; linarith
        exact le_pmdRootTerm_of_deriv_le hψ hu₂_int (hvalid ν₂ a) hge
      have hcard2 : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast h2
      calc (1 : ℝ) < (Fintype.card A : ℝ) * u₂ := by dsimp only [u₂]; nlinarith
        _ = ∑ _a : A, u₂ := by simp
        _ ≤ ∑ a : A, pmdRootTerm ψ (θ a + ν₂) := Finset.sum_le_sum fun a _ ↦ hpt a
    have hν₁₂ : ν₁ ≤ ν₂ := by
      by_contra hgt
      have hmono := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
        pmdRootTerm_monoOn hψ (hvalid ν₂ a) (hvalid ν₁ a) (by linarith : θ a + ν₂ ≤ θ a + ν₁)
      linarith
    have hcont : ContinuousOn (fun ν ↦ ∑ a : A, pmdRootTerm ψ (θ a + ν)) (Set.Icc ν₁ ν₂) := by
      refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
      have hinv := continuousOn_strictMonoInv_of_ordConnected hψ.convex_interior_dom.ordConnected
        hψ.strictMonoOn_deriv_interior
      refine hinv.comp ((continuous_pmdArg ψ).comp
        (continuous_const.add continuous_id)).continuousOn fun ν _ ↦ ?_
      exact hvalid ν a
    obtain ⟨ν, _, hν_eq⟩ := intermediate_value_Icc hν₁₂ hcont ⟨hsum_left.le, hsum_right.le⟩
    exact ⟨ν, hvalid ν, hν_eq⟩

private lemma pmdNu_unique_aux {A : Type*} [Fintype A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) (θ : A → ℝ) {ν ν' : ℝ}
    (hν_val : ∀ a : A, pmdValidArg ψ (θ a + ν)) (hν_sum : ∑ a : A, pmdRootTerm ψ (θ a + ν) = 1)
    (hν'_val : ∀ a : A, pmdValidArg ψ (θ a + ν'))
    (hν'_sum : ∑ a : A, pmdRootTerm ψ (θ a + ν') = 1) : ν = ν' := by
  wlog hlt : ν < ν' generalizing ν ν'
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rfl
    · exact (this hν'_val hν'_sum hν_val hν_sum hgt).symm
  exfalso
  have hle : ∀ a ∈ (Finset.univ : Finset A),
      pmdRootTerm ψ (θ a + ν) ≤ pmdRootTerm ψ (θ a + ν') := fun a _ ↦
    pmdRootTerm_monoOn hψ (hν_val a) (hν'_val a) (by linarith)
  have heq : ∀ a ∈ (Finset.univ : Finset A),
      pmdRootTerm ψ (θ a + ν) = pmdRootTerm ψ (θ a + ν') :=
    (Finset.sum_eq_sum_iff_of_le hle).mp (hν_sum.trans hν'_sum.symm)
  have hex : ∃ a₀ : A, 0 < pmdRootTerm ψ (θ a₀ + ν) := by
    by_contra hnone
    push Not at hnone
    have hz : ∑ a : A, pmdRootTerm ψ (θ a + ν) ≤ 0 :=
      Finset.sum_nonpos fun a _ ↦ hnone a
    linarith
  obtain ⟨a₀, ha₀⟩ := hex
  have hlt_pt := pmdRootTerm_lt_of_pos hψ (hν_val a₀) (hν'_val a₀) ha₀ (by linarith)
  linarith [heq a₀ (Finset.mem_univ a₀)]

/-- Unique Lagrange multiplier root $\nu$ solving the simplex normalization equation for
dual scores $\theta(a) = \psi'(q(a)) + \eta q_{\mathrm{val}}(a)$. -/
def pmdNu {A : Type*} [Fintype A] [Nonempty A] {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    (η : ℝ) (qVal : A → ℝ) (q : PMF A) (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    ℝ :=
  (exists_pmdNu hψ (pmdTheta ψ η qVal q)
    (fun h1 ↦ two_le_card_of_one_notMem_interior h1 hq)).choose

lemma pmdNu_spec {A : Type*} [Fintype A] [Nonempty A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) (η : ℝ) (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    (∀ a : A, pmdValidArg ψ (pmdTheta ψ η qVal q a + pmdNu hψ η qVal q hq)) ∧
      ∑ a : A, pmdRootTerm ψ (pmdTheta ψ η qVal q a + pmdNu hψ η qVal q hq) = 1 :=
  (exists_pmdNu hψ (pmdTheta ψ η qVal q)
    (fun h1 ↦ two_le_card_of_one_notMem_interior h1 hq)).choose_spec

theorem pmdNu_unique {A : Type*} [Fintype A] [Nonempty A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) (η : ℝ) (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) {ν : ℝ}
    (hval : ∀ a : A, pmdValidArg ψ (pmdTheta ψ η qVal q a + ν))
    (hsum : ∑ a : A, pmdRootTerm ψ (pmdTheta ψ η qVal q a + ν) = 1) :
    ν = pmdNu hψ η qVal q hq :=
  let hspec := pmdNu_spec hψ η qVal q hq
  pmdNu_unique_aux hψ (pmdTheta ψ η qVal q) hval hsum hspec.1 hspec.2

/-- Canonical unique solution `PMF A` of the single-state PMD subproblem constructed via 1D
Lagrange-multiplier root-finding. -/
def pmdStep {A : Type*} [Fintype A] [Nonempty A] {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    (η : ℝ) (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal
    (pmdRootTerm ψ (pmdTheta ψ η qVal q a + pmdNu hψ η qVal q hq))) (by
    have hspec := pmdNu_spec hψ η qVal q hq
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ pmdRootTerm_nonneg hψ (hspec.1 a)),
      hspec.2, ENNReal.ofReal_one])

lemma pmdStep_toReal {A : Type*} [Fintype A] [Nonempty A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) (η : ℝ) (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) (a : A) :
    (pmdStep hψ η qVal q hq a).toReal =
      pmdRootTerm ψ (pmdTheta ψ η qVal q a + pmdNu hψ η qVal q hq) := by
  have hspec := pmdNu_spec hψ η qVal q hq
  simp only [pmdStep, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (pmdRootTerm_nonneg hψ (hspec.1 a))

/-- Every coordinate of `pmdStep` lies in $\mathrm{int}(\mathrm{dom}\,\psi)$. -/
theorem pmdStep_mem_interior {A : Type*} [Fintype A] [Nonempty A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) (η : ℝ) (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) (a : A) :
    (pmdStep hψ η qVal q hq a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤} := by
  rw [pmdStep_toReal]
  exact pmdRootTerm_mem_interior ((pmdNu_spec hψ η qVal q hq).1 a)

/-- First-order KKT optimality condition satisfied by `pmdStep`. -/
theorem pmdStep_kkt {A : Type*} [Fintype A] [Nonempty A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) (η : ℝ) (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    ∃ (ν : ℝ) (lam : A → ℝ),
      (∀ a : A, 0 ≤ lam a) ∧
      (∀ a : A, (pmdStep hψ η qVal q hq a).toReal * lam a = 0) ∧
      (∀ a : A,
        deriv (fun z ↦ (ψ z).toReal) (pmdStep hψ η qVal q hq a).toReal =
          deriv (fun z ↦ (ψ z).toReal) (q a).toReal + η * qVal a + lam a + ν) := by
  classical
  let ν := pmdNu hψ η qVal q hq
  let θ := pmdTheta ψ η qVal q
  let g' := deriv (fun z ↦ (ψ z).toReal)
  let lam : A → ℝ := fun a ↦ g' (pmdStep hψ η qVal q hq a).toReal - (θ a + ν)
  have hspec := pmdNu_spec hψ η qVal q hq
  have hg'_eq (a : A) : g' (pmdStep hψ η qVal q hq a).toReal = pmdArg ψ (θ a + ν) := by
    rw [pmdStep_toReal, pmdRootTerm]
    exact apply_strictMonoInv (hspec.1 a)
  refine ⟨ν, lam, ?_, ?_, ?_⟩
  · intro a
    dsimp only [lam]
    rw [hg'_eq a]
    by_cases h0 : (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}
    · simp only [pmdArg, h0, ↓reduceIte]
      exact sub_nonneg.mpr (le_max_left _ _)
    · simp only [pmdArg, h0, ↓reduceIte, sub_self, le_refl]
  · intro a
    dsimp only [lam]
    rw [hg'_eq a]
    by_cases h0 : (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}
    · simp only [pmdArg, h0, ↓reduceIte]
      by_cases hle : g' 0 ≤ θ a + ν
      · rw [max_eq_left hle, sub_self, mul_zero]
      · have hmax : max (θ a + ν) (g' 0) = g' 0 := max_eq_right (not_le.mp hle).le
        rw [hmax, pmdStep_toReal, pmdRootTerm]
        change strictMonoInv (interior {x : ℝ | ψ x ≠ ⊤}) g' (pmdArg ψ (θ a + ν)) * _ = 0
        have harg : pmdArg ψ (θ a + ν) = g' 0 := by simpa only [pmdArg, h0, ↓reduceIte] using hmax
        rw [harg, strictMonoInv_apply hψ.strictMonoOn_deriv_interior h0, zero_mul]
    · simp only [pmdArg, h0, ↓reduceIte, sub_self, mul_zero]
  · intro a
    dsimp only [lam, θ, pmdTheta]
    ring

/-- Strict Bregman optimality gap for `pmdStep`: for every $p \in \Delta(\mathcal{A})$,
`pmdObjective p* - pmdObjective p ≥ D_h(p || p*)`. -/
theorem pmdObjective_sub_ge_policyBregmanDiv {A : Type*} [Fintype A] [Nonempty A]
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (η : ℝ) (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) (p : PMF A) :
    policyBregmanDiv ψ p (pmdStep hψ η qVal q hq) ≤
      pmdObjective ψ η qVal q (pmdStep hψ η qVal q hq) - pmdObjective ψ η qVal q p := by
  let pStar := pmdStep hψ η qVal q hq
  obtain ⟨ν, lam, hlam0, hlam_cs, hkkt⟩ := pmdStep_kkt hψ η qVal q hq
  let g' := deriv (fun z ↦ (ψ z).toReal)
  have hdiff : pmdObjective ψ η qVal q pStar - pmdObjective ψ η qVal q p =
      policyBregmanDiv ψ p pStar + ∑ a : A, (p a).toReal * lam a := by
    rw [pmdObjective_def, pmdObjective_def, policyBregmanDiv_def, policyBregmanDiv_def,
      policyBregmanDiv_def]
    have hsum_breg : ∑ a : A, (bregman1D ψ (p a).toReal (q a).toReal -
        bregman1D ψ (pStar a).toReal (q a).toReal) =
        ∑ a : A, bregman1D ψ (p a).toReal (pStar a).toReal -
          ∑ a : A, (g' (q a).toReal - g' (pStar a).toReal) *
            ((p a).toReal - (pStar a).toReal) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h3 := bregman1D_three_point ψ (p a).toReal (pStar a).toReal (q a).toReal
      change bregman1D ψ (pStar a).toReal (q a).toReal +
          bregman1D ψ (p a).toReal (pStar a).toReal -
          bregman1D ψ (p a).toReal (q a).toReal =
        (g' (q a).toReal - g' (pStar a).toReal) * ((p a).toReal - (pStar a).toReal) at h3
      linarith
    have hsum_nu : ∑ a : A, ν * ((p a).toReal - (pStar a).toReal) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one,
        PMF.sum_toReal_eq_one, sub_self, mul_zero]
    have hsum_kkt : ∑ a : A, (g' (q a).toReal - g' (pStar a).toReal) *
          ((p a).toReal - (pStar a).toReal) =
        -(η * ∑ a : A, ((p a).toReal - (pStar a).toReal) * qVal a) -
          ∑ a : A, ((p a).toReal - (pStar a).toReal) * lam a := by
      have hterm (a : A) : (g' (q a).toReal - g' (pStar a).toReal) *
            ((p a).toReal - (pStar a).toReal) =
          -(η * (((p a).toReal - (pStar a).toReal) * qVal a)) -
            ((p a).toReal - (pStar a).toReal) * lam a -
            ν * ((p a).toReal - (pStar a).toReal) := by
        have hka := hkkt a
        change g' (pStar a).toReal = g' (q a).toReal + η * qVal a + lam a + ν at hka
        rw [hka]
        ring
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum_nu,
        sub_zero]
    have hsum_lam : ∑ a : A, ((p a).toReal - (pStar a).toReal) * lam a =
        ∑ a : A, (p a).toReal * lam a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sub_mul, hlam_cs a, sub_zero]
    have hsum_q : η * (∑ a : A, (pStar a).toReal * qVal a) -
        η * (∑ a : A, (p a).toReal * qVal a) =
        -(η * ∑ a : A, ((p a).toReal - (pStar a).toReal) * qVal a) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    calc η * (∑ a : A, (pStar a).toReal * qVal a) -
          ∑ a : A, bregman1D ψ (pStar a).toReal (q a).toReal -
          (η * (∑ a : A, (p a).toReal * qVal a) -
          ∑ a : A, bregman1D ψ (p a).toReal (q a).toReal)
        = (η * (∑ a : A, (pStar a).toReal * qVal a) -
            η * (∑ a : A, (p a).toReal * qVal a)) +
            ∑ a : A, (bregman1D ψ (p a).toReal (q a).toReal -
              bregman1D ψ (pStar a).toReal (q a).toReal) := by
          rw [Finset.sum_sub_distrib]; ring
      _ = -(η * ∑ a : A, ((p a).toReal - (pStar a).toReal) * qVal a) +
            (∑ a : A, bregman1D ψ (p a).toReal (pStar a).toReal -
              (-(η * ∑ a : A, ((p a).toReal - (pStar a).toReal) * qVal a) -
                ∑ a : A, (p a).toReal * lam a)) := by
          rw [hsum_q, hsum_breg, hsum_kkt, hsum_lam]
      _ = ∑ a : A, bregman1D ψ (p a).toReal (pStar a).toReal +
            ∑ a : A, (p a).toReal * lam a := by ring
  have hnonneg : 0 ≤ ∑ a : A, (p a).toReal * lam a :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hlam0 a)
  linarith

theorem pmdObjective_le_pmdStep {A : Type*} [Fintype A] [Nonempty A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) (η : ℝ) (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) (p : PMF A) :
    pmdObjective ψ η qVal q p ≤ pmdObjective ψ η qVal q (pmdStep hψ η qVal q hq) := by
  have hb := policyBregmanDiv_nonneg hψ p (pmdStep hψ η qVal q hq)
    (pmdStep_mem_interior hψ η qVal q hq)
  linarith [pmdObjective_sub_ge_policyBregmanDiv hψ η qVal q hq p]

theorem eq_pmdStep_of_le_pmdObjective {A : Type*} [Fintype A] [Nonempty A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) (η : ℝ) (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) {pStar : PMF A}
    (hmax : ∀ p : PMF A, pmdObjective ψ η qVal q p ≤ pmdObjective ψ η qVal q pStar) :
    pStar = pmdStep hψ η qVal q hq := by
  have hle := pmdObjective_sub_ge_policyBregmanDiv hψ η qVal q hq pStar
  have hle0 : pmdObjective ψ η qVal q (pmdStep hψ η qVal q hq) -
      pmdObjective ψ η qVal q pStar ≤ 0 :=
    sub_nonpos.mpr (hmax (pmdStep hψ η qVal q hq))
  have hb0 : policyBregmanDiv ψ pStar (pmdStep hψ η qVal q hq) ≤ 0 := hle.trans hle0
  ext a
  have ha0 : bregman1D ψ (pStar a).toReal (pmdStep hψ η qVal q hq a).toReal = 0 := by
    have h1 := bregman1D_le_policyBregmanDiv hψ pStar (pmdStep hψ η qVal q hq)
      (pmdStep_mem_interior hψ η qVal q hq) a
    have h2 := bregman1D_nonneg hψ (hψ.Icc_subset_dom ⟨ENNReal.toReal_nonneg,
      by simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one pStar a)⟩)
      (pmdStep_mem_interior hψ η qVal q hq a)
    linarith
  have heq_r : (pStar a).toReal = (pmdStep hψ η qVal q hq a).toReal :=
    (bregman1D_eq_zero_iff hψ (hψ.Icc_subset_dom ⟨ENNReal.toReal_nonneg,
      by simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one pStar a)⟩)
      (pmdStep_mem_interior hψ η qVal q hq a)).mp ha0
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top pStar a)
    (PMF.apply_ne_top (pmdStep hψ η qVal q hq) a)).mp heq_r

/-- Canonical next-policy operator for unregularized PMD constructed via statewise 1D
root-finding. -/
def pmdNext {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (η : ℝ) (πCurr : S → PMF A)
    (hCurr : ∀ s : S, ∀ a : A, (πCurr s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) : S → PMF A :=
  fun s ↦ pmdStep hψ η (policyActionVal P r hγ₀ hγ₁ πCurr s) (πCurr s) (hCurr s)

theorem pmdNext_mem_interior {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (η : ℝ) (πCurr : S → PMF A)
    (hCurr : ∀ s : S, ∀ a : A, (πCurr s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (s : S) (a : A) :
    (pmdNext P r hγ₀ hγ₁ hψ η πCurr hCurr s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
  pmdStep_mem_interior hψ η (policyActionVal P r hγ₀ hγ₁ πCurr s) (πCurr s) (hCurr s) a

theorem isPMDStep_pmdNext {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (η : ℝ) (πCurr : S → PMF A)
    (hCurr : ∀ s : S, ∀ a : A, (πCurr s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    IsPMDStep P r hγ₀ hγ₁ ψ η πCurr (pmdNext P r hγ₀ hγ₁ hψ η πCurr hCurr) :=
  fun s p ↦ pmdObjective_le_pmdStep hψ η (policyActionVal P r hγ₀ hγ₁ πCurr s) (πCurr s)
    (hCurr s) p

theorem eq_pmdNext_of_isPMDStep {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (η : ℝ) (πCurr πNext : S → PMF A)
    (hCurr : ∀ s : S, ∀ a : A, (πCurr s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hstep : IsPMDStep P r hγ₀ hγ₁ ψ η πCurr πNext) :
    πNext = pmdNext P r hγ₀ hγ₁ hψ η πCurr hCurr :=
  funext fun s ↦ eq_pmdStep_of_le_pmdObjective hψ η (policyActionVal P r hγ₀ hγ₁ πCurr s)
    (πCurr s) (hCurr s) (hstep s)

theorem isPMDStep_iff_eq_pmdNext {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (η : ℝ) (πCurr πNext : S → PMF A)
    (hCurr : ∀ s : S, ∀ a : A, (πCurr s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    IsPMDStep P r hγ₀ hγ₁ ψ η πCurr πNext ↔
      πNext = pmdNext P r hγ₀ hγ₁ hψ η πCurr hCurr :=
  ⟨eq_pmdNext_of_isPMDStep P r hγ₀ hγ₁ hψ η πCurr πNext hCurr,
    fun h ↦ h ▸ isPMDStep_pmdNext P r hγ₀ hγ₁ hψ η πCurr hCurr⟩

/-- Inductive construction of the unique PMD trajectory paired with interior feasibility. -/
def pmdSeqPair {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (η : ℝ) (π₀ : S → PMF A)
    (hπ₀ : ∀ s : S, ∀ a : A, (π₀ s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    ℕ → { π : S → PMF A // ∀ s : S, ∀ a : A, (π s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤} }
  | 0 => ⟨π₀, hπ₀⟩
  | k + 1 =>
    let cur := pmdSeqPair P r hγ₀ hγ₁ hψ η π₀ hπ₀ k
    ⟨pmdNext P r hγ₀ hγ₁ hψ η cur.1 cur.2, pmdNext_mem_interior P r hγ₀ hγ₁ hψ η cur.1 cur.2⟩

/-- Unique infinite PMD policy sequence generated from an interior initial policy $\pi_0$. -/
def pmdSeq {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (η : ℝ) (π₀ : S → PMF A)
    (hπ₀ : ∀ s : S, ∀ a : A, (π₀ s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) (k : ℕ) : S → PMF A :=
  (pmdSeqPair P r hγ₀ hγ₁ hψ η π₀ hπ₀ k).1

theorem pmdSeq_zero {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (η : ℝ) (π₀ : S → PMF A)
    (hπ₀ : ∀ s : S, ∀ a : A, (π₀ s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    pmdSeq P r hγ₀ hγ₁ hψ η π₀ hπ₀ 0 = π₀ := rfl

theorem pmdSeq_mem_interior {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (η : ℝ) (π₀ : S → PMF A)
    (hπ₀ : ∀ s : S, ∀ a : A, (π₀ s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (k : ℕ) (s : S) (a : A) :
    (pmdSeq P r hγ₀ hγ₁ hψ η π₀ hπ₀ k s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
  (pmdSeqPair P r hγ₀ hγ₁ hψ η π₀ hπ₀ k).2 s a

theorem isPMDSeq_pmdSeq {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (η : ℝ) (π₀ : S → PMF A)
    (hπ₀ : ∀ s : S, ∀ a : A, (π₀ s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    IsPMDSeq P r hγ₀ hγ₁ ψ η (pmdSeq P r hγ₀ hγ₁ hψ η π₀ hπ₀) := fun k ↦
  isPMDStep_pmdNext P r hγ₀ hγ₁ hψ η _ (pmdSeqPair P r hγ₀ hγ₁ hψ η π₀ hπ₀ k).2

end RootFindingSolver

end Papers.arxiv_2607_11626
