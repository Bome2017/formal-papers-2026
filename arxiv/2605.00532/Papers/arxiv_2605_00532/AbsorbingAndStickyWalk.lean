module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lorenzo Gregoris,
   Nelly Litvak, "Linking PageRank, Time Reversal, and Policy Evaluation", arXiv:2605.00532,
   https://arxiv.org/abs/2605.00532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00532.IrreduciblePageRank
public import Papers.arxiv_2605_00532.QuasiStationaryDoob
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Undiscounted Absorbing MDPs (Theorem 4) and Sticky Random Walk Model

Formalization of Sections 3.4 and 4 (Model) (`conference_final.tex`, `arXiv:2605.00532v2`) of
Konstantin Avrachenkov, Lorenzo Gregoris, and Nelly Litvak, *Linking PageRank, Time Reversal, and
Policy Evaluation*:
- **Section 3.4 (Theorem 4)**: undiscounted MDPs (`γ = 1`) with absorbing terminal set `A`
  and transient complement `T := Aᶜ`, existence and uniqueness of `absorbingValueFunction`, Neumann
  series, pathwise expected total reward before absorption on `markovChainLaw`, PageRank
  representation via `timeRevDoobMatrix`, zero-reward companion (`r|_T = 0`), and `Fin 3` witness.
- **Section 4 Model (`stickyRandomWalk`)**: sticky random walk on a connected finite simple graph
  `G` (`[Nontrivial V]`, `0 ≤ α x < 1`), row-stochasticity, irreducibility, explicit stationary
  distribution `μ(x) ∝ d_x / (1 - α_x)`, detailed balance and time-reversal self-adjointness
  (reducing policy evaluation directly to PageRank on `stickyWalkMatrix`), graph-reward model, and
  a concrete `Fin 3` `FiniteMDP` instantiation.
-/

public section

namespace Papers.arxiv_2605_00532

open Filter Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Undiscounted MDPs with terminal states (Theorem 4,
`conference_final.tex:846–882`) -/

section AbsorbingMDP

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- When `P ∈ Matrix.rowStochastic ℝ S` and `P s s = 1`, all off-diagonal entries in row `s` vanish.
-/
theorem eq_zero_of_diag_eq_one {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {s : S} (hs : P s s = 1) {t : S} (hst : t ≠ s) : P s t = 0 := by
  have hnn : ∀ i j, 0 ≤ P i j := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP
  have hpair : P s s + P s t ≤ ∑ x : S, P s x := by
    have hsub : ∑ x ∈ ({s, t} : Finset S), P s x ≤ ∑ x : S, P s x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hnn s x
    rwa [Finset.sum_pair hst.symm] at hsub
  have hsum := Matrix.sum_row_of_mem_rowStochastic hP s
  linarith [hnn s t]

private lemma pow_apply_absorbing {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {A : Set S} (hA : ∀ s ∈ A, P s s = 1) (k : ℕ) {s : S} (hs : s ∈ A) (t : S) :
    (P ^ k) s t = if s = t then 1 else 0 := by
  induction k generalizing t with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hsum : ∑ x : S, P s x * (P ^ k) x t = P s s * (P ^ k) s t := by
      refine Finset.sum_eq_single s (fun x _ hx ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))
      rw [eq_zero_of_diag_eq_one hP (hA s hs) hx, zero_mul]
    rw [hsum, hA s hs, one_mul, ih t]

private lemma pow_submatrixClass_compl_eq {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {A : Set S} (hA : ∀ s ∈ A, P s s = 1) [Fintype ↥(Aᶜ)] (k : ℕ) (s t : ↥(Aᶜ)) :
    ((Matrix.submatrixClass P Aᶜ) ^ k) s t = (P ^ k) s.1 t.1 := by
  induction k generalizing s t with
  | zero =>
    by_cases h : s = t
    · subst h; simp
    · have hne : s.1 ≠ t.1 := fun heq ↦ h (Subtype.ext heq)
      simp [h, hne]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hzero : ∀ x ∈ Finset.univ,
        x ∉ (Finset.univ : Finset ↥(Aᶜ)).map ⟨Subtype.val, Subtype.coe_injective⟩ →
        (P ^ k) s.1 x * P x t.1 = 0 := by
      intro x _ hx
      have hxA : x ∈ A := by
        by_contra hxnot
        exact hx (Finset.mem_map.mpr ⟨(⟨x, hxnot⟩ : ↥(Aᶜ)), Finset.mem_univ _, rfl⟩)
      have hne : t.1 ≠ x := fun heq ↦ t.2 (heq ▸ hxA)
      rw [eq_zero_of_diag_eq_one hP (hA x hxA) hne, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ih s x, Matrix.submatrixClass_apply]; rfl

/-- Under almost-sure finite-time absorption (`∀ s ∈ Aᶜ, ∃ t ∈ A, ReflTransGen adj s t`), the
transient principal submatrix `submatrixClass P Aᶜ` satisfies `Matrix.perronRoot < 1` and
`IsUnit (1 - submatrixClass P Aᶜ)`. -/
theorem perronRoot_submatrixClass_lt_one_absorbing {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (A : Set S) [Fintype ↥(Aᶜ)]
    (hreach : ∀ s ∈ Aᶜ, ∃ t ∈ A, Relation.ReflTransGen P.supportDigraph.Adj s t) :
    Matrix.perronRoot (Matrix.submatrixClass P Aᶜ) < 1 ∧
      IsUnit ((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Matrix.submatrixClass P Aᶜ) := by
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hP
  have hreach' : ∀ s ∈ (Aᶜ : Set S),
      ∃ t ∉ (Aᶜ : Set S), Relation.ReflTransGen P.supportDigraph.Adj s t := by
    intro s hs; obtain ⟨t, htA, hst⟩ := hreach s hs; exact ⟨t, Set.notMem_compl_iff.mpr htA, hst⟩
  have hlam := Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl hsub Aᶜ hreach'
  exact ⟨hlam, Matrix.isUnit_one_sub_of_perronRoot_lt_one hlam⟩

end AbsorbingMDP

section AbsorbingDefs

variable {S : Type*} [DecidableEq S]

/-- Undiscounted value function (`γ = 1`) for an MDP with terminal absorbing set `A` and
transient complement `Aᶜ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def absorbingValueFunction (P : Matrix S S ℝ)
    (A : Set S) [DecidablePred (· ∈ A)] [Fintype ↥(Aᶜ)] (r : S → ℝ) (s : S) : ℝ :=
  if hs : s ∈ A then 0
  else (((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Matrix.submatrixClass P Aᶜ)⁻¹ *ᵥ
    (fun x : ↥(Aᶜ) ↦ r x.1)) ⟨s, hs⟩

/-- Definitional formula for `absorbingValueFunction`. -/
theorem absorbingValueFunction_def (P : Matrix S S ℝ) (A : Set S)
    [DecidablePred (· ∈ A)] [Fintype ↥(Aᶜ)] (r : S → ℝ) :
    absorbingValueFunction P A r = fun s ↦ if hs : s ∈ A then 0 else
      (((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Matrix.submatrixClass P Aᶜ)⁻¹ *ᵥ
        (fun x : ↥(Aᶜ) ↦ r x.1)) ⟨s, hs⟩ :=
  rfl

/-- `absorbingValueFunction` vanishes identically on the terminal set `A`. -/
@[simp, grind =]
theorem absorbingValueFunction_of_mem (P : Matrix S S ℝ) (A : Set S)
    [DecidablePred (· ∈ A)] [Fintype ↥(Aᶜ)] (r : S → ℝ) {s : S} (hs : s ∈ A) :
    absorbingValueFunction P A r s = 0 := by
  simp only [absorbingValueFunction_def, hs, ↓reduceDIte]

/-- Explicit transient-block formula for `absorbingValueFunction` outside `A`. -/
@[simp, grind =]
theorem absorbingValueFunction_of_notMem (P : Matrix S S ℝ) (A : Set S)
    [DecidablePred (· ∈ A)] [Fintype ↥(Aᶜ)] (r : S → ℝ) {s : S} (hs : s ∉ A) :
    absorbingValueFunction P A r s =
      (((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Matrix.submatrixClass P Aᶜ)⁻¹ *ᵥ
        (fun x : ↥(Aᶜ) ↦ r x.1)) ⟨s, hs⟩ := by
  simp only [absorbingValueFunction_def, hs, ↓reduceDIte]

/-- Zero-transient-reward companion to Theorem 4: if `r` vanishes on the transient complement
`Aᶜ`, then `absorbingValueFunction P A r = 0` everywhere. -/
theorem absorbingValueFunction_eq_zero_of_compl (P : Matrix S S ℝ) (A : Set S)
    [DecidablePred (· ∈ A)] [Fintype ↥(Aᶜ)] {r : S → ℝ} (hr : ∀ s : ↥(Aᶜ), r s.1 = 0) :
    absorbingValueFunction P A r = 0 := by
  ext s
  by_cases hs : s ∈ A
  · simp [absorbingValueFunction_of_mem P A r hs]
  · simp only [absorbingValueFunction_of_notMem P A r hs, Pi.zero_apply]
    have hzero : (fun x : ↥(Aᶜ) ↦ r x.1) = 0 := funext hr
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]

/-- Zero-reward companion to Theorem 4: if `r = 0`, then `absorbingValueFunction P A 0 = 0`
everywhere (whereas `rewardRestartVec 0 ν` is not a probability vector by
`not_isProbVec_rewardRestartVec_zero_qsd`). -/
theorem absorbingValueFunction_zero (P : Matrix S S ℝ) (A : Set S)
    [DecidablePred (· ∈ A)] [Fintype ↥(Aᶜ)] :
    absorbingValueFunction P A (0 : S → ℝ) = 0 :=
  absorbingValueFunction_eq_zero_of_compl P A fun _ ↦ rfl

end AbsorbingDefs

section AbsorbingMDP

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Undiscounted Bellman existence and uniqueness (`conference_final.tex:250–268`)**: for `P`
row-stochastic with absorbing terminal set `A` (`∀ s ∈ A, P s s = 1`, `r s = 0`) reached from every
transient state, `absorbingValueFunction P A r` is the unique solution of
`IsBellmanSolution P 1 r v` vanishing on `A`. -/
theorem absorbingValueFunction_bellman_unique {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (A : Set S) [DecidablePred (· ∈ A)] [Fintype ↥(Aᶜ)]
    (hA : ∀ s ∈ A, P s s = 1)
    (hreach : ∀ s ∈ Aᶜ, ∃ t ∈ A, Relation.ReflTransGen P.supportDigraph.Adj s t)
    {r : S → ℝ} (hrA : ∀ s ∈ A, r s = 0) :
    let v := absorbingValueFunction P A r
    (IsBellmanSolution P 1 r v ∧ ∀ s ∈ A, v s = 0) ∧
      ∀ v' : S → ℝ, IsBellmanSolution P 1 r v' → (∀ s ∈ A, v' s = 0) → v' = v := by
  intro v
  let Q := Matrix.submatrixClass P Aᶜ
  have ⟨_, hunit⟩ := perronRoot_submatrixClass_lt_one_absorbing hP A hreach
  have hdet : IsUnit ((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hQ_sol : ((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Q) *ᵥ (fun x : ↥(Aᶜ) ↦ v x.1) =
      fun x : ↥(Aᶜ) ↦ r x.1 := by
    have hv_eq : (fun x : ↥(Aᶜ) ↦ v x.1) =
        ((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Q)⁻¹ *ᵥ (fun x : ↥(Aᶜ) ↦ r x.1) := by
      ext x; exact absorbingValueFunction_of_notMem P A r x.2
    rw [hv_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hv_bell : IsBellmanSolution P 1 r v := by
    rw [isBellmanSolution_iff, one_smul]; ext s
    by_cases hs : s ∈ A
    · have hsum : (P *ᵥ v) s = P s s * v s := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_single s (fun x _ hx ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))
        rw [eq_zero_of_diag_eq_one hP (hA s hs) hx, zero_mul]
      rw [Pi.add_apply, hsum, hA s hs, one_mul, hrA s hs, add_zero]
    · have hsplit : (P *ᵥ v) s = (Q *ᵥ (fun x : ↥(Aᶜ) ↦ v x.1)) ⟨s, hs⟩ := by
        simp only [Matrix.mulVec, dotProduct]
        have hzero : ∀ x ∈ Finset.univ,
            x ∉ (Finset.univ : Finset ↥(Aᶜ)).map ⟨Subtype.val, Subtype.coe_injective⟩ →
            P s x * v x = 0 := fun x _ hx ↦ by
          have hxA : x ∈ A := by
            by_contra hnot
            exact hx (Finset.mem_map.mpr ⟨(⟨x, hnot⟩ : ↥(Aᶜ)), Finset.mem_univ _, rfl⟩)
          rw [show v x = 0 from absorbingValueFunction_of_mem P A r hxA, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_map]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [Q, Matrix.submatrixClass_apply]
      have hxs := congrFun hQ_sol ⟨s, hs⟩
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hxs
      rw [Pi.add_apply, hsplit]; linarith
  refine ⟨⟨hv_bell, fun s hs ↦ absorbingValueFunction_of_mem P A r hs⟩, fun v' hv' hv'A ↦ ?_⟩
  have hQ_sol' : ((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Q) *ᵥ (fun x : ↥(Aᶜ) ↦ v' x.1) =
      fun x : ↥(Aᶜ) ↦ r x.1 := by
    ext ⟨s, hs⟩
    have hsplit : (P *ᵥ v') s = (Q *ᵥ (fun x : ↥(Aᶜ) ↦ v' x.1)) ⟨s, hs⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      have hzero : ∀ x ∈ Finset.univ,
          x ∉ (Finset.univ : Finset ↥(Aᶜ)).map ⟨Subtype.val, Subtype.coe_injective⟩ →
          P s x * v' x = 0 := fun x _ hx ↦ by
        have hxA : x ∈ A := by
          by_contra hnot
          exact hx (Finset.mem_map.mpr ⟨(⟨x, hnot⟩ : ↥(Aᶜ)), Finset.mem_univ _, rfl⟩)
        rw [hv'A x hxA, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [Q, Matrix.submatrixClass_apply]
    have hs' := congrFun (isBellmanSolution_iff.mp hv') s
    simp only [Pi.add_apply, one_smul] at hs'
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rw [hsplit] at hs'; linarith
  have hsub_eq : (fun x : ↥(Aᶜ) ↦ v' x.1) =
      ((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Q)⁻¹ *ᵥ (fun x : ↥(Aᶜ) ↦ r x.1) := by
    calc (fun x : ↥(Aᶜ) ↦ v' x.1)
        = (((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Q)⁻¹ * ((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Q)) *ᵥ
            (fun x : ↥(Aᶜ) ↦ v' x.1) :=
          by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = ((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Q)⁻¹ *ᵥ (fun x : ↥(Aᶜ) ↦ r x.1) := by
          rw [← Matrix.mulVec_mulVec, hQ_sol']
  ext s
  by_cases hs : s ∈ A
  · rw [hv'A s hs, show v s = 0 from absorbingValueFunction_of_mem P A r hs]
  · dsimp only [v]; rw [absorbingValueFunction_of_notMem P A r hs]
    exact congrFun hsub_eq ⟨s, hs⟩

/-- Neumann series `HasSum (fun t ↦ P ^ t *ᵥ r) (absorbingValueFunction P A r)` on the full
state space when `r` vanishes on `A`. -/
theorem hasSum_absorbingValueFunction {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (A : Set S) [DecidablePred (· ∈ A)] [Fintype ↥(Aᶜ)] (hA : ∀ s ∈ A, P s s = 1)
    (hreach : ∀ s ∈ Aᶜ, ∃ t ∈ A, Relation.ReflTransGen P.supportDigraph.Adj s t)
    {r : S → ℝ} (hrA : ∀ s ∈ A, r s = 0) :
    HasSum (fun t : ℕ ↦ P ^ t *ᵥ r) (absorbingValueFunction P A r) := by
  let Q := Matrix.submatrixClass P Aᶜ
  have hlam := (perronRoot_submatrixClass_lt_one_absorbing hP A hreach).1
  have hQ_has := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hlam
  let L : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ →+ (↥(Aᶜ) → ℝ) :=
    ⟨⟨fun M ↦ M *ᵥ (fun x : ↥(Aᶜ) ↦ r x.1), Matrix.zero_mulVec _⟩,
      fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ _⟩
  have hQ_vec : HasSum (fun t : ℕ ↦ Q ^ t *ᵥ (fun x : ↥(Aᶜ) ↦ r x.1))
      (((1 : Matrix ↥(Aᶜ) ↥(Aᶜ) ℝ) - Q)⁻¹ *ᵥ (fun x : ↥(Aᶜ) ↦ r x.1)) :=
    hQ_has.map L (continuous_id.matrix_mulVec continuous_const)
  rw [Pi.hasSum]; intro s
  by_cases hs : s ∈ A
  · rw [absorbingValueFunction_of_mem P A r hs]
    have hzero : (fun t : ℕ ↦ (P ^ t *ᵥ r) s) = 0 := by
      ext t; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxs : s = x
      · rw [← hxs, hrA s hs, mul_zero]
      · rw [pow_apply_absorbing hP hA t hs x, ite_eq_right_iff.mpr fun h ↦ absurd h hxs,
          zero_mul]
    rw [hzero]; exact hasSum_zero
  · have hterm : ∀ t : ℕ, (P ^ t *ᵥ r) s = (Q ^ t *ᵥ (fun x : ↥(Aᶜ) ↦ r x.1)) ⟨s, hs⟩ := by
      intro t; simp only [Matrix.mulVec, dotProduct]
      have hzero : ∀ x ∈ Finset.univ,
          x ∉ (Finset.univ : Finset ↥(Aᶜ)).map ⟨Subtype.val, Subtype.coe_injective⟩ →
          (P ^ t) s x * r x = 0 := fun x _ hx ↦ by
        have hxA : x ∈ A := by
          by_contra hnot
          exact hx (Finset.mem_map.mpr ⟨(⟨x, hnot⟩ : ↥(Aᶜ)), Finset.mem_univ _, rfl⟩)
        rw [hrA x hxA, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_submatrixClass_compl_eq hP hA t ⟨s, hs⟩ x]; rfl
    simp_rw [hterm]; rw [absorbingValueFunction_of_notMem P A r hs]
    let idx : ↥(Aᶜ) := ⟨s, hs⟩
    exact hQ_vec.map (Pi.evalAddMonoidHom (fun _ : ↥(Aᶜ) ↦ ℝ) idx) (continuous_apply idx)

/-- **Pathwise expected total reward before absorption (`conference_final.tex:267–268`)**: for an
absorbing chain reaching `A` from every state in `Aᶜ` and `r` vanishing on `A`,
`discountedTrajectoryReward 1 r` (`∑' t, r (ω t)`) is integrable under
`markovChainLaw (Measure.dirac s) κ` with expectation `absorbingValueFunction P A r s`. -/
theorem integral_totalTrajectoryReward_dirac_absorbing [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (A : Set S) [DecidablePred (· ∈ A)] [Fintype ↥(Aᶜ)] (hA : ∀ s ∈ A, P s s = 1)
    (hreach : ∀ s ∈ Aᶜ, ∃ t ∈ A, Relation.ReflTransGen P.supportDigraph.Adj s t)
    {r : S → ℝ} (hrA : ∀ s ∈ A, r s = 0) (s : S) :
    Integrable (discountedTrajectoryReward 1 r)
        (markovChainLaw (Measure.dirac s)
          (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP))) ∧
      ∫ ω, discountedTrajectoryReward 1 r ω ∂(markovChainLaw (Measure.dirac s)
        (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP))) =
        absorbingValueFunction P A r s := by
  let κ := Matrix.rowStochastic.toKernel (rowStochasticNNReal hP)
  let μ := markovChainLaw (Measure.dirac s) κ
  let Q := Matrix.submatrixClass P Aᶜ
  have hlam := (perronRoot_submatrixClass_lt_one_absorbing hP A hreach).1
  obtain ⟨K, _, ρ, ⟨hρ0, hρ1⟩, hQ_bd⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hlam
  let δ : S → ℝ := Pi.single s 1
  have hδ : Matrix.IsProbVec δ := Matrix.isProbVec_iff.mpr
    ⟨fun x ↦ by by_cases h : x = s <;> simp [δ, h], by simp [δ]⟩
  have hdirac : (probVecPMF hδ).toMeasure = Measure.dirac s := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), probVecPMF_apply,
      Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases h : x = s <;> simp [δ, h]
  have hprob_t : ∀ t x, μ.real {ω | ω t = x} = (P ^ t) s x := fun t x ↦ by
    change (markovChainLaw (Measure.dirac s) κ).real {ω | ω t = x} = (P ^ t) s x
    rw [← hdirac, markovChainLaw_setOf_eval_eq_real hP hδ t x]
    simp [δ, Matrix.vecMul, dotProduct, Pi.single_apply]
  have hF_int : ∀ t : ℕ, Integrable (fun ω : ℕ → S ↦ (1 : ℝ) ^ t * r (ω t)) μ := fun t ↦ by
    have hbd : ∀ ω : ℕ → S, ‖(1 : ℝ) ^ t * r (ω t)‖ ≤ ∑ x : S, |r x| := fun ω ↦ by
      rw [one_pow, one_mul, Real.norm_eq_abs]
      exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (r x)) (Finset.mem_univ (ω t))
    exact (integrable_const (∑ x : S, |r x|)).mono'
      (((measurable_of_countable r).comp (measurable_pi_apply t)).const_mul _).aestronglyMeasurable
      (Eventually.of_forall hbd)
  have hterm_int : ∀ t : ℕ, ∫ ω, (1 : ℝ) ^ t * r (ω t) ∂μ = (P ^ t *ᵥ r) s := fun t ↦ by
    have hsplit : (fun ω : ℕ → S ↦ r (ω t)) =
        fun ω ↦ ∑ x : S, ({ω' : ℕ → S | ω' t = x}).indicator (fun _ ↦ r x) ω := by
      funext ω; symm
      rw [Finset.sum_eq_single (ω t) (fun _ _ hx ↦ by simp [Set.indicator, hx.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
    have hms : ∀ x : S, MeasurableSet {ω' : ℕ → S | ω' t = x} := fun x ↦
      show MeasurableSet ((fun ω' : ℕ → S ↦ ω' t) ⁻¹' {x}) from
        (measurable_pi_apply t) (measurableSet_singleton x)
    calc ∫ ω, (1 : ℝ) ^ t * r (ω t) ∂μ
        = ∫ ω, r (ω t) ∂μ := by simp only [one_pow, one_mul]
      _ = ∑ x : S, ∫ ω, ({ω' : ℕ → S | ω' t = x}).indicator (fun _ ↦ r x) ω ∂μ := by
          rw [hsplit, integral_finsetSum _ fun x _ ↦ (integrable_const (r x)).indicator (hms x)]
      _ = ∑ x : S, (P ^ t) s x * r x := Finset.sum_congr rfl fun x _ ↦ by
          rw [integral_indicator_const (r x) (hms x), smul_eq_mul, hprob_t t x]
      _ = (P ^ t *ᵥ r) s := rfl
  have hF_sum : Summable (fun t : ℕ ↦ ∫ ω, ‖(1 : ℝ) ^ t * r (ω t)‖ ∂μ) := by
    let C : ℝ := (∑ x : S, |r x|) * (Fintype.card ↥(Aᶜ) : ℝ) * K
    have hmaj : Summable (fun t : ℕ ↦ C * ρ ^ t) :=
      (summable_geometric_of_lt_one hρ0.le hρ1).mul_left C
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_) hmaj
    have hsplit : (fun ω : ℕ → S ↦ ‖(1 : ℝ) ^ t * r (ω t)‖) =
        fun ω ↦ ∑ x : S, ({ω' : ℕ → S | ω' t = x}).indicator (fun _ ↦ |r x|) ω := by
      funext ω; symm
      rw [Finset.sum_eq_single (ω t) (fun _ _ hx ↦ by simp [Set.indicator, hx.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
    have hms : ∀ x : S, MeasurableSet {ω' : ℕ → S | ω' t = x} := fun x ↦
      show MeasurableSet ((fun ω' : ℕ → S ↦ ω' t) ⁻¹' {x}) from
        (measurable_pi_apply t) (measurableSet_singleton x)
    have hint_eq : ∫ ω, ‖(1 : ℝ) ^ t * r (ω t)‖ ∂μ = ∑ x : S, (P ^ t) s x * |r x| := by
      rw [hsplit, integral_finsetSum _ fun x _ ↦ (integrable_const |r x|).indicator (hms x)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [integral_indicator_const |r x| (hms x), smul_eq_mul, hprob_t t x]
    rw [hint_eq]
    by_cases hs : s ∈ A
    · have hzero : ∑ x : S, (P ^ t) s x * |r x| = 0 := Finset.sum_eq_zero fun x _ ↦ by
        by_cases hxs : s = x
        · rw [← hxs, hrA s hs, abs_zero, mul_zero]
        · rw [pow_apply_absorbing hP hA t hs x, ite_eq_right_iff.mpr fun h ↦ absurd h hxs,
            zero_mul]
      rw [hzero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Nat.cast_nonneg _)) (by linarith)) (pow_nonneg hρ0.le t)
    · have hzero : ∀ x ∈ Finset.univ,
          x ∉ (Finset.univ : Finset ↥(Aᶜ)).map ⟨Subtype.val, Subtype.coe_injective⟩ →
          (P ^ t) s x * |r x| = 0 := fun x _ hx ↦ by
        have hxA : x ∈ A := by
          by_contra hnot
          exact hx (Finset.mem_map.mpr ⟨(⟨x, hnot⟩ : ↥(Aᶜ)), Finset.mem_univ _, rfl⟩)
        rw [hrA x hxA, abs_zero, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_map]
      calc ∑ x : ↥(Aᶜ), (P ^ t) s x.1 * |r x.1|
          = ∑ x : ↥(Aᶜ), (Q ^ t) ⟨s, hs⟩ x * |r x.1| := Finset.sum_congr rfl fun x _ ↦ by
            rw [pow_submatrixClass_compl_eq hP hA t ⟨s, hs⟩ x]
        _ ≤ ∑ _x : ↥(Aᶜ), (K * ρ ^ t) * (∑ y : S, |r y|) := Finset.sum_le_sum fun x _ ↦ by
            refine mul_le_mul ((le_abs_self _).trans (hQ_bd t ⟨s, hs⟩ x))
              (Finset.single_le_sum (fun y _ ↦ abs_nonneg (r y)) (Finset.mem_univ x.1))
              (abs_nonneg _) (mul_nonneg (by linarith) (pow_nonneg hρ0.le t))
        _ = C * ρ ^ t := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]; ring
  have hsum_abs := ((hasSum_absorbingValueFunction hP A hA hreach hrA).map
    (Pi.evalAddMonoidHom (fun _ : S ↦ ℝ) s) (continuous_apply s)).tsum_eq
  have hint_tsum : ∫ ω, discountedTrajectoryReward 1 r ω ∂μ =
      ∑' t : ℕ, ∫ ω, (1 : ℝ) ^ t * r (ω t) ∂μ := by
    simpa only [discountedTrajectoryReward_def] using
      (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  refine ⟨?_, ?_⟩
  · have hsum_int : Integrable (fun ω ↦ ∑' t : ℕ, (1 : ℝ) ^ t * r (ω t)) μ := by
      refine ⟨AEStronglyMeasurable.tsum fun t ↦ (hF_int t).1, ?_⟩
      have hlint : ∫⁻ ω, ‖∑' t : ℕ, (1 : ℝ) ^ t * r (ω t)‖ₑ ∂μ ≤
          ∑' t : ℕ, ∫⁻ ω, ‖(1 : ℝ) ^ t * r (ω t)‖ₑ ∂μ := by
        rw [← lintegral_tsum (fun t ↦ (hF_int t).1.eNorm)]
        refine lintegral_mono fun ω ↦ ?_
        by_cases hs_norm : Summable (fun t : ℕ ↦ ‖(1 : ℝ) ^ t * r (ω t)‖)
        · rw [← ofReal_norm]
          have hle := norm_tsum_le_tsum_norm hs_norm
          refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs_norm]
          simp only [ofReal_norm]
        · have hnot : ¬ Summable (fun t : ℕ ↦ (1 : ℝ) ^ t * r (ω t)) :=
            fun hs ↦ hs_norm hs.norm
          rw [tsum_eq_zero_of_not_summable hnot, eNorm_zero]
          exact zero_le
      have hterm_enorm : ∀ t : ℕ, ∫⁻ ω, ‖(1 : ℝ) ^ t * r (ω t)‖ₑ ∂μ =
          ‖∫ ω, ‖(1 : ℝ) ^ t * r (ω t)‖ ∂μ‖ₑ := fun t ↦ by
        simp_rw [← ofReal_norm]
        rw [← ofReal_integral_eq_lintegral_ofReal (hF_int t).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _),
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      rw [funext hterm_enorm] at hlint
      exact hlint.trans_lt
        (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hF_sum.abs)).lt_top
    simpa only [discountedTrajectoryReward_def] using hsum_int
  · rw [hint_tsum]
    simp_rw [hterm_int]
    exact hsum_abs

/-- **Theorem 4 (`conference_final.tex:863–876`)**: for an undiscounted MDP (`γ = 1`) with
absorbing set `A`, transient complement `Aᶜ`, irreducible transient block
`Q := submatrixClass P Aᶜ`, and nonnegative nonzero rewards on `Aᶜ`,
`absorbingValueFunction P A r` equals the rescaled PageRank vector of `timeRevDoobMatrix Q λ ν`
with teleportation parameter `λ = perronRoot Q` on `Aᶜ`, and `0` on `A`. -/
theorem absorbingValueFunction_eq_pageRankVector {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (A : Set S) [DecidablePred (· ∈ A)] [Fintype ↥(Aᶜ)]
    [Nonempty ↥(Aᶜ)]
    (hreach : ∀ s ∈ Aᶜ, ∃ t ∈ A, Relation.ReflTransGen P.supportDigraph.Adj s t)
    (hQ_irr : (Matrix.submatrixClass P Aᶜ).IsIrreducible) {r : S → ℝ}
    (hr_nn : ∀ s : ↥(Aᶜ), 0 ≤ r s.1) (hr_ne : ∃ s : ↥(Aᶜ), 0 < r s.1) :
    let Q := Matrix.submatrixClass P Aᶜ
    let ν := quasiStationaryDist Q
    let lam := Matrix.perronRoot Q
    let Qstar := timeRevDoobMatrix Q lam ν
    let u := rewardRestartVec (fun s : ↥(Aᶜ) ↦ r s.1) ν
    let w := pageRankVector Qstar lam u
    (0 < lam ∧ lam < 1) ∧ Matrix.IsProbVec u ∧ Matrix.IsProbVec w ∧
      (∀ s : ↥(Aᶜ), absorbingValueFunction P A r s.1 =
        ((∑ t : ↥(Aᶜ), r t.1 * ν t) / (1 - lam)) * (w s / ν s)) ∧
      (∀ s ∈ A, absorbingValueFunction P A r s = 0) := by
  intro Q ν lam Qstar u w
  have hQ_sub := (Matrix.IsRowSubstochastic.of_mem_rowStochastic hP).submatrixClass Aᶜ
  have hlam_lt := (perronRoot_submatrixClass_lt_one_absorbing hP A hreach).1
  have htr := transPoisson_eq_pageRankVector hQ_sub hQ_irr
    (γ := 1) zero_le_one le_rfl (by simpa only [one_mul] using hlam_lt) hr_nn hr_ne
  refine ⟨⟨htr.1.1, hlam_lt⟩, htr.2.2.1, ?_, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · simpa only [one_mul] using htr.2.2.2.1
  · have hs_eq := htr.2.2.2.2.1 s
    rw [absorbingValueFunction_of_notMem P A r s.2]
    simpa only [one_mul, one_smul] using hs_eq
  · exact absorbingValueFunction_of_mem P A r hs

/-- Concrete `Fin 3` absorbing-MDP witness embedding `finTwoTransMatrix` as the transient block on
`Aᶜ = {0, 1}` with terminal absorbing state `A = {2}`, verifying `absorbingValueFunction P A
![1, 2, 0] = ![3, 7 / 2, 0]`. -/
theorem absorbing_finThree_witness :
    let P : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(3 / 8 : ℝ), 1 / 4, 3 / 8], ![1 / 16, 3 / 8, 9 / 16], ![0, 0, 1]]
    let A : Set (Fin 3) := {2}
    let r : Fin 3 → ℝ := ![(1 : ℝ), 2, 0]
    P ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      (∀ s ∈ A, P s s = 1) ∧
      (∀ s ∈ Aᶜ, ∃ t ∈ A, Relation.ReflTransGen P.supportDigraph.Adj s t) ∧
      (Matrix.submatrixClass P Aᶜ).IsIrreducible ∧
      absorbingValueFunction P A r = ![(3 : ℝ), 7 / 2, 0] := by
  intro P A r
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
       fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_three, P]⟩
  have hA : ∀ s ∈ A, P s s = 1 := fun s hs ↦ by
    have : s = 2 := hs; subst this; norm_num [P]
  have hreach : ∀ s ∈ Aᶜ, ∃ t ∈ A, Relation.ReflTransGen P.supportDigraph.Adj s t := by
    intro s _; refine ⟨2, rfl, .single ?_⟩
    rw [P.supportDigraph_adj]; fin_cases s <;> norm_num [P]
  have hnnQ : ∀ i j : ↥(Aᶜ), 0 ≤ Matrix.submatrixClass P Aᶜ i j := fun i j ↦
    Matrix.nonneg_of_mem_rowStochastic hP
  have hQ_irr : (Matrix.submatrixClass P Aᶜ).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnnQ]; intro i j
    refine ⟨1, Nat.one_pos, ?_⟩; rw [pow_one, Matrix.submatrixClass_apply]
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;> simp [A] at hi hj <;> norm_num [P]
  have hv_bell : IsBellmanSolution P 1 r ![(3 : ℝ), 7 / 2, 0] := by
    rw [isBellmanSolution_iff, one_smul]; ext i
    fin_cases i <;> norm_num [P, r, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hv_eq : ![(3 : ℝ), 7 / 2, 0] = absorbingValueFunction P A r :=
    (absorbingValueFunction_bellman_unique hP A hA hreach (fun s hs ↦ by
      have : s = 2 := hs; subst this; norm_num [r])).2 ![(3 : ℝ), 7 / 2, 0] hv_bell
      (fun s hs ↦ by have : s = 2 := hs; subst this; norm_num)
  exact ⟨hP, hA, hreach, hQ_irr, hv_eq.symm⟩

end AbsorbingMDP

/-! ### 2. Sticky random walk model on connected finite graphs (`Section 4`,
`conference_final.tex:908–924`) -/

section StickyRandomWalk

section StickyDefs

/-- Distance-to-target baseline reward `β_x = 1 / (d(x, x*) + 1)`
(`conference_final.tex:924`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stickyDistanceReward {V : Type*} (G : SimpleGraph V) (target x : V) :
    ℝ :=
  1 / ((G.dist x target : ℝ) + 1)

/-- `stickyDistanceReward G target x` is strictly positive for every vertex `x`. -/
theorem stickyDistanceReward_pos {V : Type*} (G : SimpleGraph V) (target x : V) :
    0 < stickyDistanceReward G target x := by
  unfold stickyDistanceReward
  positivity

variable {V : Type*} [Fintype V]

/-- Transition matrix of the sticky random walk on a finite graph `G` with stickiness `α : V → ℝ`:
at `x`, stay at `x` with probability `α x` and move to a uniformly chosen neighbor with probability
`(1 - α x) / G.degree x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stickyWalkMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y ↦ if x = y then α x else if G.Adj x y then (1 - α x) / (G.degree x : ℝ) else 0

/-- Definitional formula for `stickyWalkMatrix`. -/
theorem stickyWalkMatrix_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : V → ℝ) :
    stickyWalkMatrix G α =
      Matrix.of fun x y ↦
        if x = y then α x else if G.Adj x y then (1 - α x) / (G.degree x : ℝ) else 0 := rfl

/-- Entrywise evaluation of `stickyWalkMatrix`. -/
@[simp, grind =]
theorem stickyWalkMatrix_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : V → ℝ) (x y : V) :
    stickyWalkMatrix G α x y =
      if x = y then α x else if G.Adj x y then (1 - α x) / (G.degree x : ℝ) else 0 := rfl

/-- Explicit stationary distribution `μ(x) = (d_x / (1 - α_x)) / ∑ y, (d_y / (1 - α_y))` of the
sticky random walk (`conference_final.tex:916–919`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stickyStationaryDist (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : V → ℝ) (x : V) : ℝ :=
  ((G.degree x : ℝ) / (1 - α x)) / ∑ y : V, (G.degree y : ℝ) / (1 - α y)

/-- Definitional formula for `stickyStationaryDist`. -/
theorem stickyStationaryDist_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : V → ℝ) :
    stickyStationaryDist G α =
      fun x ↦ ((G.degree x : ℝ) / (1 - α x)) / ∑ y : V, (G.degree y : ℝ) / (1 - α y) := rfl

/-- Pointwise evaluation of `stickyStationaryDist`. -/
@[simp, grind =]
theorem stickyStationaryDist_apply (G : SimpleGraph V) [DecidableRel G.Adj] (α : V → ℝ)
    (x : V) :
    stickyStationaryDist G α x =
      ((G.degree x : ℝ) / (1 - α x)) / ∑ y : V, (G.degree y : ℝ) / (1 - α y) := rfl

/-- Action cost `c(α_x) = κ * α_x / (1 - α_x)` for the sticky random walk MDP
(`conference_final.tex:920–922`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stickyActionCost (κ a : ℝ) : ℝ := κ * a / (1 - a)

/-- Instantaneous state reward `β x - stickyActionCost κ (α x)` for the sticky random walk MDP. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stickyGraphReward (β : V → ℝ) (κ : ℝ) (α : V → ℝ) (x : V) : ℝ :=
  β x - stickyActionCost κ (α x)

/-- `stickyStationaryDist G α` is strictly positive everywhere and sums to `1`. -/
theorem stickyStationaryDist_pos_and_sum_one [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : V → ℝ} (hα1 : ∀ x, α x < 1) :
    (∀ x, 0 < stickyStationaryDist G α x) ∧ ∑ x : V, stickyStationaryDist G α x = 1 := by
  have hterm : ∀ x : V, 0 < (G.degree x : ℝ) / (1 - α x) := fun x ↦
    div_pos (Nat.cast_pos.mpr (hG.preconnected.degree_pos_of_nontrivial x))
      (sub_pos.mpr (hα1 x))
  have hZ : 0 < ∑ y : V, (G.degree y : ℝ) / (1 - α y) :=
    Finset.sum_pos (fun y _ ↦ hterm y) Finset.univ_nonempty
  refine ⟨fun x ↦ div_pos (hterm x) hZ, ?_⟩
  simp_rw [stickyStationaryDist_apply, ← Finset.sum_div]
  exact div_self hZ.ne'

end StickyDefs

section StickyTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `stickyWalkMatrix G α` is row-stochastic whenever `G` is connected on `[Nontrivial V]` and
`0 ≤ α x < 1` for all `x`. -/
theorem stickyWalkMatrix_mem_rowStochastic [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : V → ℝ}
    (hα0 : ∀ x, 0 ≤ α x) (hα1 : ∀ x, α x < 1) :
    stickyWalkMatrix G α ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [stickyWalkMatrix_apply]
    split_ifs with hxy hadj
    · exact hα0 x
    · exact div_nonneg (sub_nonneg.mpr (hα1 x).le) (Nat.cast_nonneg _)
    · exact le_rfl
  · have hdeg : (G.degree x : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hG.preconnected.degree_pos_of_nontrivial x).ne'
    have hsplit : ∑ y : V, stickyWalkMatrix G α x y =
        α x + ∑ y ∈ G.neighborFinset x, (1 - α x) / (G.degree x : ℝ) := by
      have hx_not : x ∉ G.neighborFinset x := G.notMem_neighborFinset_self x
      have hzero : ∀ y ∈ Finset.univ, y ∉ insert x (G.neighborFinset x) →
          stickyWalkMatrix G α x y = 0 := fun y _ hy ↦ by
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hy
        simp [stickyWalkMatrix_apply, Ne.symm hy.1, hy.2]
      rw [← Finset.sum_subset (Finset.subset_univ (insert x (G.neighborFinset x))) hzero,
        Finset.sum_insert hx_not, stickyWalkMatrix_apply]
      simp only [↓reduceIte]
      congr 1; refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hadj : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy
      have hne : x ≠ y := hadj.ne
      simp [stickyWalkMatrix_apply, hne, hadj]
    rw [hsplit, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    field_simp [hdeg]; ring

/-- `stickyWalkMatrix G α` is irreducible when `G` is connected on `[Nontrivial V]` and `α < 1`. -/
theorem stickyWalkMatrix_isIrreducible [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : V → ℝ}
    (hα0 : ∀ x, 0 ≤ α x) (hα1 : ∀ x, α x < 1) :
    (stickyWalkMatrix G α).IsIrreducible := by
  have hsto := stickyWalkMatrix_mem_rowStochastic hG hα0 hα1
  rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph
    (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hsto)]
  intro x y
  have hreach : Relation.ReflTransGen G.Adj x y :=
    (SimpleGraph.reachable_iff_reflTransGen x y).mp (hG x y)
  induction hreach with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    refine ih.tail (((stickyWalkMatrix G α).supportDigraph_adj b c).mpr ?_)
    have hne : b ≠ c := hbc.ne
    have hdeg : (0 : ℝ) < G.degree b :=
      Nat.cast_pos.mpr (hG.preconnected.degree_pos_of_nontrivial b)
    simp only [stickyWalkMatrix_apply, hne, ↓reduceIte, hbc]
    exact div_pos (sub_pos.mpr (hα1 b)) hdeg

/-- **Detailed balance and reversibility of the sticky random walk
(`conference_final.tex:914–919`)**: `stickyStationaryDist G α` is the unique stationary
distribution of `stickyWalkMatrix G α`, satisfies detailed balance `μ x * P x y = μ y * P y x`,
and hence `timeRevMatrix P μ = P`. -/
theorem stickyWalkMatrix_reversible [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {α : V → ℝ} (hα0 : ∀ x, 0 ≤ α x) (hα1 : ∀ x, α x < 1) :
    let P := stickyWalkMatrix G α
    let μ := stickyStationaryDist G α
    (∀ x y : V, μ x * P x y = μ y * P y x) ∧
      stationaryDist P = μ ∧ timeRevMatrix P μ = P := by
  intro P μ
  have hsto := stickyWalkMatrix_mem_rowStochastic hG hα0 hα1
  have hirr := stickyWalkMatrix_isIrreducible hG hα0 hα1
  have ⟨hμ_pos, hμ_sum⟩ := stickyStationaryDist_pos_and_sum_one hG hα1
  have hdb : ∀ x y : V, μ x * P x y = μ y * P y x := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; rfl
    · by_cases hadj : G.Adj x y
      · have hadj' : G.Adj y x := hadj.symm
        have hdx : (G.degree x : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hG.preconnected.degree_pos_of_nontrivial x).ne'
        have hdy : (G.degree y : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hG.preconnected.degree_pos_of_nontrivial y).ne'
        have h1x : 1 - α x ≠ 0 := (sub_pos.mpr (hα1 x)).ne'
        have h1y : 1 - α y ≠ 0 := (sub_pos.mpr (hα1 y)).ne'
        simp only [μ, P, stickyStationaryDist_apply, stickyWalkMatrix_apply,
          hxy, Ne.symm hxy, hadj, hadj', ↓reduceIte]
        field_simp [hdx, hdy, h1x, h1y]
      · have hadj' : ¬ G.Adj y x := fun h ↦ hadj h.symm
        simp [P, stickyWalkMatrix_apply, hxy, Ne.symm hxy, hadj, hadj']
  have hvm : μ ᵥ* P = μ := by
    ext y
    calc (μ ᵥ* P) y = ∑ x : V, μ x * P x y := rfl
      _ = ∑ x : V, μ y * P y x := Finset.sum_congr rfl fun x _ ↦ hdb x y
      _ = μ y * ∑ x : V, P y x := (Finset.mul_sum _ _ _).symm
      _ = μ y := by rw [Matrix.sum_row_of_mem_rowStochastic hsto y, mul_one]
  have hstat : stationaryDist P = μ :=
    (eq_stationaryDist_of_vecMul hsto hirr hμ_pos hμ_sum hvm).symm
  have hrev : timeRevMatrix P μ = P :=
    (timeRevMatrix_eq_self_iff_detailedBalance P (fun s ↦ (hμ_pos s).ne')).mpr hdb
  exact ⟨hdb, hstat, hrev⟩

/-- **Single-PageRank policy evaluation for sticky random walks (`conference_final.tex:905–922`)**:
because `stickyWalkMatrix G α` is reversible, `valueFunction (stickyWalkMatrix G α) γ r` reduces
directly to `pageRankVector (stickyWalkMatrix G α) γ (rewardRestartVec r μ)` without a distinct
time reversal. -/
theorem stickyWalkMatrix_valueFunction_eq_pageRankVector [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : V → ℝ} (hα0 : ∀ x, 0 ≤ α x)
    (hα1 : ∀ x, α x < 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {r : V → ℝ}
    (hr_nn : ∀ x, 0 ≤ r x) (hr_ne : ∃ x, 0 < r x) :
    let P := stickyWalkMatrix G α
    let μ := stickyStationaryDist G α
    let u := rewardRestartVec r μ
    let w := pageRankVector P γ u
    Matrix.IsProbVec u ∧ Matrix.IsProbVec w ∧
      ∀ s : V, valueFunction P γ r s = ((∑ x, r x * μ x) / (1 - γ)) * (w s / μ s) := by
  intro P μ u w
  have hsto := stickyWalkMatrix_mem_rowStochastic hG hα0 hα1
  have hirr := stickyWalkMatrix_isIrreducible hG hα0 hα1
  have ⟨_, hstat, hrev⟩ := stickyWalkMatrix_reversible hG hα0 hα1
  have hth1 := valueFunction_eq_pageRankVector hsto hirr hγ0 hγ1 hr_nn hr_ne
  simpa only [hstat, hrev] using hth1

/-- Concrete `FiniteMDP (Fin 3) Bool` instance of the Section 4 sticky random walk control model on
`completeGraph (Fin 3)` (`⊤ : SimpleGraph (Fin 3)`) with stickiness policies
`false ↦ ![1/2, 0, 1/3]` and `true ↦ ![0, 1/2, 0]`, giving stationary distribution
`![4 / 9, 2 / 9, 1 / 3]` under policy `false`. -/
@[nolint defsWithUnderscore]
noncomputable def stickyCompleteThreeMDP : FiniteMDP (Fin 3) Bool where
  trans s a s' :=
    let α : Fin 3 → ℝ := cond a ![(0 : ℝ), 1 / 2, 0] ![(1 / 2 : ℝ), 0, 1 / 3]
    stickyWalkMatrix (⊤ : SimpleGraph (Fin 3)) α s s'
  trans_nonneg s a s' := by
    cases a
    · exact Matrix.nonneg_of_mem_rowStochastic (stickyWalkMatrix_mem_rowStochastic
        ⟨SimpleGraph.preconnected_top⟩ (fun x ↦ by fin_cases x <;> norm_num)
        (fun x ↦ by fin_cases x <;> norm_num))
    · exact Matrix.nonneg_of_mem_rowStochastic (stickyWalkMatrix_mem_rowStochastic
        ⟨SimpleGraph.preconnected_top⟩ (fun x ↦ by fin_cases x <;> norm_num)
        (fun x ↦ by fin_cases x <;> norm_num))
  trans_sum_eq_one s a := by
    cases a
    · exact Matrix.sum_row_of_mem_rowStochastic (stickyWalkMatrix_mem_rowStochastic
        ⟨SimpleGraph.preconnected_top⟩ (fun x ↦ by fin_cases x <;> norm_num)
        (fun x ↦ by fin_cases x <;> norm_num)) s
    · exact Matrix.sum_row_of_mem_rowStochastic (stickyWalkMatrix_mem_rowStochastic
        ⟨SimpleGraph.preconnected_top⟩ (fun x ↦ by fin_cases x <;> norm_num)
        (fun x ↦ by fin_cases x <;> norm_num)) s
  reward s a :=
    let α : Fin 3 → ℝ := cond a ![(0 : ℝ), 1 / 2, 0] ![(1 / 2 : ℝ), 0, 1 / 3]
    stickyGraphReward ![(2 : ℝ), 1, 1] (1 / 10) α s

/-- Verification of `stickyCompleteThreeMDP` under policy `false`: induced transition equals
`stickyWalkMatrix (⊤ : SimpleGraph (Fin 3)) ![1 / 2, 0, 1 / 3]`, stationary distribution equals
`![4 / 9, 2 / 9, 1 / 3]`, and `timeRevMatrix P μ = P`. -/
theorem stickyCompleteThreeMDP_false_properties :
    let P := stickyCompleteThreeMDP.inducedTransition (fun _ ↦ false)
    let μ := ![(4 / 9 : ℝ), 2 / 9, 1 / 3]
    P = stickyWalkMatrix (⊤ : SimpleGraph (Fin 3)) ![(1 / 2 : ℝ), 0, 1 / 3] ∧
      stationaryDist P = μ ∧ timeRevMatrix P μ = P := by
  intro P μ
  have hP_eq : P = stickyWalkMatrix (⊤ : SimpleGraph (Fin 3)) ![(1 / 2 : ℝ), 0, 1 / 3] := rfl
  have hrev := stickyWalkMatrix_reversible (G := (⊤ : SimpleGraph (Fin 3)))
    ⟨SimpleGraph.preconnected_top⟩ (α := ![(1 / 2 : ℝ), 0, 1 / 3])
    (fun x ↦ by fin_cases x <;> norm_num) (fun x ↦ by fin_cases x <;> norm_num)
  have hdeg : ∀ x : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree x = 2 := fun x ↦ by
    have hnb : (⊤ : SimpleGraph (Fin 3)).neighborFinset x = Finset.univ.erase x := by
      ext y; simp [ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
  have hμ_eq : stickyStationaryDist (⊤ : SimpleGraph (Fin 3)) ![(1 / 2 : ℝ), 0, 1 / 3] = μ := by
    ext x
    fin_cases x <;>
      norm_num [stickyStationaryDist_apply, Fin.sum_univ_three, hdeg, μ]
  refine ⟨hP_eq, ?_, ?_⟩
  · rw [hP_eq, hrev.2.1, hμ_eq]
  · rw [hP_eq, ← hμ_eq, hrev.2.2]

end StickyTheory

end StickyRandomWalk

end Papers.arxiv_2605_00532
