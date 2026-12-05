module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dooley, Camden Kilton, Brynley
   Needham, Graham Walther, Todd R. Young, "Population Structures with Positive Feedback and
   Asymmetric Division", arXiv:2608.03604 (v1), https://arxiv.org/abs/2608.03604v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03604.ClusterDynamics

/-!
# Individual Cell-Population ODE Models (`c_a`, `c_f`, `c_s`) and Cluster Invariant Subspaces

This module formalizes the continuous-time individual cell-population models (`Eqs. 1–2`,
`Definitions 2.1–2.2`), cell-level cohort event neighborhoods (`Definition 2.7`), and the
invariant-subspace embedding theorem (`Section 2.2`, lines 720–722) showing that every mode
$p:q$ Perfectly Clustered Solution embeds into full `t ≥ 0` solutions of both the fixed (`c_f`)
and switching (`c_s`) $n$-cell populations ($n = m(p + q)$):

- `Papers.arxiv_2608_03604.IsCellODESolutionOn`: piecewise-smooth $n$-cell ODE (`Eqs. 1–2`).
- `Papers.arxiv_2608_03604.applyDivisionList`, `Papers.arxiv_2608_03604.IsCellResetStep`:
  division reset step across conventions `.alternating` ($\mathbf{c_a}$), `.fixed` ($\mathbf{c_f}$),
  and `.switching` ($\mathbf{c_s}$).
- `Papers.arxiv_2608_03604.IsCellPopulationSol`: global `t ≥ 0` hybrid ODE + division-reset
  solution for all $n$ cells.
- `Papers.arxiv_2608_03604.IsCellEventClose`: faithful `Definition 2.7` cell-cohort event
  closeness with equal cohort cardinalities $m = n / (p + q)$.
- `Papers.arxiv_2608_03604.embedPeriodicClusterCellSol` and
  `Papers.arxiv_2608_03604.IsModePCSCycle.exists_cell_embedding`: exact invariant-subspace
  embedding of any mode $p:q$ PCS into both `.fixed` ($\mathbf{c_f}$) and `.switching`
  ($\mathbf{c_s}$) cell-population trajectories for all $t \ge 0$.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2608_03604

/-! ### Continuous-Time Cell ODE and Reset Models (`c_a`, `c_f`, `c_s`) -/

/-- Piecewise-smooth solution predicate for the individual $n$-cell ODE (`Eqs. 1–2`) on
`[a, b]`: every cell phase is continuous on `[a, b]` and satisfies `cellVelocity P ρ (x t) k` on
`(a, b)` away from a finite exceptional switching set `E`. -/
@[expose] def IsCellODESolutionOn (P : RegionParams) (ρ : ℝ → ℝ) {n : ℕ}
    (x : ℝ → Fin n → ℝ) (a b : ℝ) : Prop :=
  (∀ k : Fin n, ContinuousOn (fun t ↦ x t k) (Set.Icc a b)) ∧
  ∃ E : Finset ℝ, ∀ t ∈ Set.Ioo a b, t ∉ E →
    ∀ k : Fin n, HasDerivAt (fun s ↦ x s k) (cellVelocity P ρ (x t) k) t

/-- Definitional unfolding of `IsCellODESolutionOn`. -/
theorem isCellODESolutionOn_def (P : RegionParams) (ρ : ℝ → ℝ) {n : ℕ}
    (x : ℝ → Fin n → ℝ) (a b : ℝ) :
    IsCellODESolutionOn P ρ x a b =
      ((∀ k : Fin n, ContinuousOn (fun t ↦ x t k) (Set.Icc a b)) ∧
        ∃ E : Finset ℝ, ∀ t ∈ Set.Ioo a b, t ∉ E →
          ∀ k : Fin n, HasDerivAt (fun s ↦ x s k) (cellVelocity P ρ (x t) k) t) :=
  rfl

/-- Sequential division reset fold over an ordered list `divCells` of dividing cells in
`Fin n`, tracking `(phases, cellRoles, lastAssignedRole)`. -/
@[expose] def applyDivisionList {n : ℕ} (conv : DivisionConvention) (g : ℝ)
    (state : (Fin n → ℝ) × (Fin n → CellRole) × CellRole) :
    List (Fin n) → (Fin n → ℝ) × (Fin n → CellRole) × CellRole
  | [] => state
  | k :: rest =>
    let res := conv.divisionReset g state.2.2 (state.2.1 k)
    applyDivisionList conv g
      (Function.update state.1 k res.2, Function.update state.2.1 k res.1, res.1) rest

@[simp]
theorem applyDivisionList_nil {n : ℕ} (conv : DivisionConvention) (g : ℝ)
    (state : (Fin n → ℝ) × (Fin n → CellRole) × CellRole) :
    applyDivisionList conv g state [] = state := rfl

theorem applyDivisionList_fixed_eq {n : ℕ} (g : ℝ)
    (x : Fin n → ℝ) (roles : Fin n → CellRole) (prev : CellRole) :
    ∀ (l : List (Fin n)), l.Nodup →
      (∀ k : Fin n, (applyDivisionList .fixed g (x, roles, prev) l).1 k =
        if k ∈ l then (roles k).resetPos g else x k) ∧
      (applyDivisionList .fixed g (x, roles, prev) l).2.1 = roles
  | [], _ => by
    simp [applyDivisionList]
  | a :: rest, hnd => by
    have ha : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hrest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hupdate : Function.update roles a (roles a) = roles := by
      ext j
      by_cases hja : j = a <;> simp [hja]
    have hih := applyDivisionList_fixed_eq g
      (Function.update x a ((roles a).resetPos g)) roles (roles a) rest hrest
    dsimp [applyDivisionList]
    rw [hupdate]
    refine ⟨fun k ↦ ?_, hih.2⟩
    rw [hih.1 k]
    by_cases hka : k = a
    · subst hka
      simp [ha]
    · have hkmem : k ∈ k :: rest ↔ True := by simp
      have hk_iff : (k ∈ a :: rest) ↔ k ∈ rest := by simp [hka]
      simp [hk_iff, Function.update_of_ne hka]

theorem applyDivisionList_switching_eq {n : ℕ} (g : ℝ)
    (x : Fin n → ℝ) (roles : Fin n → CellRole) (prev : CellRole) :
    ∀ (l : List (Fin n)), l.Nodup →
      (∀ k : Fin n, (applyDivisionList .switching g (x, roles, prev) l).1 k =
        if k ∈ l then (roles k).flip.resetPos g else x k) ∧
      (∀ k : Fin n, (applyDivisionList .switching g (x, roles, prev) l).2.1 k =
        if k ∈ l then (roles k).flip else roles k)
  | [], _ => by
    simp [applyDivisionList]
  | a :: rest, hnd => by
    have ha : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hrest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hih := applyDivisionList_switching_eq g
      (Function.update x a ((roles a).flip.resetPos g))
      (Function.update roles a (roles a).flip) (roles a).flip rest hrest
    dsimp [applyDivisionList]
    constructor
    · intro k
      rw [hih.1 k]
      by_cases hka : k = a
      · subst hka
        simp [ha]
      · have hk_iff : (k ∈ a :: rest) ↔ k ∈ rest := by simp [hka]
        simp [hk_iff, Function.update_of_ne hka]
    · intro k
      rw [hih.2 k]
      by_cases hka : k = a
      · subst hka
        simp [ha]
      · have hk_iff : (k ∈ a :: rest) ↔ k ∈ rest := by simp [hka]
        simp [hk_iff, Function.update_of_ne hka]

/-- Discrete division reset step at a division time where cells reaching phase `1` reset
simultaneously according to `conv` ($\mathbf{c_a}, \mathbf{c_f}, \mathbf{c_s}$). -/
@[expose] def IsCellResetStep {n : ℕ} (conv : DivisionConvention) (g : ℝ)
    (xBefore : Fin n → ℝ) (rolesBefore : Fin n → CellRole) (prevBefore : CellRole)
    (xAfter : Fin n → ℝ) (rolesAfter : Fin n → CellRole) (prevAfter : CellRole) : Prop :=
  ∃ divCells : List (Fin n),
    divCells.Nodup ∧
    (∀ k : Fin n, k ∈ divCells ↔ xBefore k = 1) ∧
    (xAfter, rolesAfter, prevAfter) =
      applyDivisionList conv g (xBefore, rolesBefore, prevBefore) divCells

/-- Global `t ≥ 0` continuous-time hybrid solution predicate for an $n$-cell population under
division convention `conv` ($\mathbf{c_a}$, $\mathbf{c_f}$, or $\mathbf{c_s}$): a strictly
increasing unbounded sequence of division times `resetT : ℕ → ℝ` (`resetT 0 = 0`), piecewise
ODE satisfaction on `[resetT s, resetT (s + 1)]`, constant roles on `[resetT s, resetT (s + 1))`,
strictly sub-threshold phases `< 1` before division, and exact `IsCellResetStep` resets at
every `resetT (s + 1)`. -/
@[expose] def IsCellPopulationSol (conv : DivisionConvention) (P : RegionParams) (ρ : ℝ → ℝ)
    (g : ℝ) (n : ℕ) (x : ℝ → Fin n → ℝ) (roles : ℝ → Fin n → CellRole) : Prop :=
  ∃ (resetT : ℕ → ℝ) (prevRole : ℕ → CellRole) (xLeft : ℕ → Fin n → ℝ),
    resetT 0 = 0 ∧
    StrictMono resetT ∧
    Tendsto resetT atTop atTop ∧
    ∀ s : ℕ,
      let xSeg : ℝ → Fin n → ℝ := fun t k ↦ if t < resetT (s + 1) then x t k else xLeft s k
      IsCellODESolutionOn P ρ xSeg (resetT s) (resetT (s + 1)) ∧
      (∀ t ∈ Set.Ico (resetT s) (resetT (s + 1)), roles t = roles (resetT s)) ∧
      (∀ t ∈ Set.Ico (resetT s) (resetT (s + 1)), ∀ k : Fin n, x t k < 1) ∧
      (∀ k : Fin n, xLeft s k ≤ 1) ∧
      (∃ k : Fin n, xLeft s k = 1) ∧
      IsCellResetStep conv g (xLeft s) (roles (resetT s)) (prevRole s)
        (x (resetT (s + 1))) (roles (resetT (s + 1))) (prevRole (s + 1))

/-! ### Cell-Level Cohort Event Closeness (`Definition 2.7`) -/

/-- **Cell-level event-closeness (`Definition 2.7`)**: a non-clustered cell trajectory
`y : ℝ → Fin n → ℝ` is event-close to clustered reference `X` under `spec` on `(ε₀, T + ε₁)`
when `Fin n` partitions into pairwise-disjoint cohorts `dGroup i` and `mGroup j` each of exact
cardinality `m = n / (p + q)` within initial tolerance `δ`, and every cell in cohort `r₁` crosses
`(spec.ev r₁).threshold P` strictly before any cell in cohort `r₂` crosses
`(spec.ev r₂).threshold P` for `r₁ < r₂`. -/
@[expose] def IsCellEventClose {P : RegionParams} {p q K : ℕ} (m : ℕ) (δ : ℝ)
    {ε₀ ε₁ T : ℝ} (spec : CohortEventSpec P p q K ε₀ ε₁ T)
    (X : ℝ → ClusterState p q) {n : ℕ} (y : ℝ → Fin n → ℝ) : Prop :=
  FollowsCohortSpec spec X ∧
  ∃ (dGroup : Fin q → Finset (Fin n)) (mGroup : Fin p → Finset (Fin n)),
    (∀ i₁ i₂ : Fin q, i₁ ≠ i₂ → Disjoint (dGroup i₁) (dGroup i₂)) ∧
    (∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → Disjoint (mGroup j₁) (mGroup j₂)) ∧
    (∀ (i : Fin q) (j : Fin p), Disjoint (dGroup i) (mGroup j)) ∧
    (∀ i : Fin q, (dGroup i).card = m) ∧
    (∀ j : Fin p, (mGroup j).card = m) ∧
    (∀ k : Fin n, (∃ i : Fin q, k ∈ dGroup i) ∨ (∃ j : Fin p, k ∈ mGroup j)) ∧
    (∀ i : Fin q, ∀ k ∈ dGroup i, |y 0 k - (X 0).daughter i| < δ) ∧
    (∀ j : Fin p, ∀ k ∈ mGroup j, |y 0 k - (X 0).mother j| < δ) ∧
    ∃ tCell : Fin K → Fin n → ℝ,
      let inCohort : Fin K → Fin n → Prop := fun r k ↦
        (∃ i ∈ spec.dCohort r, k ∈ dGroup i) ∨ (∃ j ∈ spec.mCohort r, k ∈ mGroup j)
      (∀ r : Fin K, ∀ k : Fin n, inCohort r k →
        tCell r k ∈ Set.Ioo ε₀ (T + ε₁) ∧ y (tCell r k) k = (spec.ev r).threshold P) ∧
      (∀ ⦃r₁ r₂ : Fin K⦄, r₁ < r₂ → ∀ k₁ k₂ : Fin n,
        inCohort r₁ k₁ → inCohort r₂ k₂ → tCell r₁ k₁ < tCell r₂ k₂)

/-! ### Invariant-Subspace Embedding `C_f ↪ c_f` and `C_s ↪ c_s` (`Section 2.2`, Lines 720–722) -/

private def blockEquivSum (p q : ℕ) : Fin q ⊕ Fin p ≃ Fin (p + q) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr j => ⟨q + j.val, by omega⟩
  invFun b :=
    if h : b.val < q then .inl ⟨b.val, h⟩
    else .inr ⟨b.val - q, by omega⟩
  left_inv
    | .inl i => by simp [i.isLt]
    | .inr j => by
      have h : ¬ (q + j.val < q) := by omega
      simp [h]
  right_inv b := by
    dsimp only
    split_ifs with h
    · exact Fin.ext rfl
    · apply Fin.ext
      dsimp only
      omega

private def cellBlockEquiv (p q m : ℕ) (hm : 0 < m) :
    (Fin q ⊕ Fin p) × Fin m ≃ Fin (m * (p + q)) where
  toFun x :=
    let b := blockEquivSum p q x.1
    ⟨b.val * m + x.2.val, by
      have h1 : b.val * m + x.2.val < (b.val + 1) * m := by
        calc b.val * m + x.2.val < b.val * m + m := Nat.add_lt_add_left x.2.isLt (b.val * m)
          _ = (b.val + 1) * m := by ring
      have h2 : (b.val + 1) * m ≤ m * (p + q) := by
        rw [mul_comm m (p + q)]
        exact Nat.mul_le_mul_right m (by omega)
      exact h1.trans_le h2⟩
  invFun k :=
    have hdiv : k.val / m < p + q := Nat.div_lt_of_lt_mul k.isLt
    ((blockEquivSum p q).symm ⟨k.val / m, hdiv⟩, ⟨k.val % m, Nat.mod_lt k.val hm⟩)
  left_inv := by
    rintro ⟨c, r⟩
    have hdiv : ((blockEquivSum p q c).val * m + r.val) / m = (blockEquivSum p q c).val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt r.isLt, zero_add]
    have hmod : ((blockEquivSum p q c).val * m + r.val) % m = r.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    apply Prod.ext
    · simp [hdiv]
    · exact Fin.ext hmod
  right_inv k := by
    ext
    dsimp only
    rw [blockEquivSum_apply_symm (p := p) (q := q)]
    · rw [mul_comm (k.val / m) m]
      exact Nat.div_add_mod k.val m
where
  blockEquivSum_apply_symm {p q : ℕ} (b : Fin (p + q)) :
      (blockEquivSum p q ((blockEquivSum p q).symm b)).val = b.val := by
    rw [(blockEquivSum p q).apply_symm_apply b]

private def clusterStepPerm (conv : DivisionConvention) (p q : ℕ) :
    Equiv.Perm (Fin q ⊕ Fin p) :=
  match conv with
  | .fixed => (cyclicShiftPerm q).sumCongr (cyclicShiftPerm p)
  | .switching => Equiv.permCongr (blockEquivSum p q).symm (cyclicShiftPerm (p + q))
  | .alternating => Equiv.refl _

private lemma clusterStepPerm_fixed_inl {p q : ℕ} (i : Fin q) :
    clusterStepPerm .fixed p q (.inl i) = .inl (cyclicShiftPerm q i) := rfl

private lemma clusterStepPerm_fixed_inr {p q : ℕ} (j : Fin p) :
    clusterStepPerm .fixed p q (.inr j) = .inr (cyclicShiftPerm p j) := rfl

private lemma cyclicShiftPerm_val {n : ℕ} (i : Fin n) :
    (cyclicShiftPerm n i).val = (i.val + 1) % n :=
  cyclicShiftPerm_iterate_val 1 i

private lemma clusterStepPerm_switching_inl_lt {p q : ℕ} {i : Fin q} (hi : i.val + 1 < q) :
    clusterStepPerm .switching p q (.inl i) = .inl ⟨i.val + 1, hi⟩ := by
  have hval : (blockEquivSum p q (.inl i)).val = i.val := rfl
  have hcyc : cyclicShiftPerm (p + q) (blockEquivSum p q (.inl i)) = ⟨i.val + 1, by omega⟩ := by
    apply Fin.ext
    rw [cyclicShiftPerm_val, hval]
    exact Nat.mod_eq_of_lt (by omega)
  rw [clusterStepPerm, Equiv.permCongr_apply, Equiv.symm_symm, hcyc]
  dsimp [blockEquivSum]
  simp [hi]

private lemma clusterStepPerm_switching_inl_last {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    clusterStepPerm .switching p q (.inl ⟨q - 1, by omega⟩) = .inr ⟨0, hp⟩ := by
  have hval : (blockEquivSum p q (.inl ⟨q - 1, by omega⟩)).val = q - 1 := rfl
  have hcyc : cyclicShiftPerm (p + q) (blockEquivSum p q (.inl ⟨q - 1, by omega⟩)) =
      ⟨q, by omega⟩ := by
    apply Fin.ext
    rw [cyclicShiftPerm_val, hval, show q - 1 + 1 = q by omega]
    exact Nat.mod_eq_of_lt (by omega)
  rw [clusterStepPerm, Equiv.permCongr_apply, Equiv.symm_symm, hcyc]
  dsimp [blockEquivSum]
  split_ifs with h
  · exact absurd h (lt_irrefl q)
  · congr 1; exact Fin.ext (Nat.sub_self q)

private lemma clusterStepPerm_switching_inr_lt {p q : ℕ} {j : Fin p} (hj : j.val + 1 < p) :
    clusterStepPerm .switching p q (.inr j) = .inr ⟨j.val + 1, hj⟩ := by
  have hval : (blockEquivSum p q (.inr j)).val = q + j.val := rfl
  have hcyc : cyclicShiftPerm (p + q) (blockEquivSum p q (.inr j)) =
      ⟨q + j.val + 1, by omega⟩ := by
    apply Fin.ext
    rw [cyclicShiftPerm_val, hval]
    exact Nat.mod_eq_of_lt (by omega)
  rw [clusterStepPerm, Equiv.permCongr_apply, Equiv.symm_symm, hcyc]
  dsimp [blockEquivSum]
  split_ifs with h
  · exact absurd h (by omega)
  · congr 1; exact Fin.ext (by dsimp only; omega)

private lemma clusterStepPerm_switching_inr_last {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    clusterStepPerm .switching p q (.inr ⟨p - 1, by omega⟩) = .inl ⟨0, hq⟩ := by
  have hval : (blockEquivSum p q (.inr ⟨p - 1, by omega⟩)).val = q + (p - 1) := rfl
  have hcyc : cyclicShiftPerm (p + q) (blockEquivSum p q (.inr ⟨p - 1, by omega⟩)) =
      ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [cyclicShiftPerm_val, hval, show q + (p - 1) + 1 = p + q by omega, Nat.mod_self]
  rw [clusterStepPerm, Equiv.permCongr_apply, Equiv.symm_symm, hcyc]
  dsimp [blockEquivSum]
  simp [hq]

private def sumRole {p q : ℕ} : Fin q ⊕ Fin p → CellRole
  | .inl _ => .daughter
  | .inr _ => .mother

/-- Periodic cell-population lift of a periodic mode $p:q$ cluster trajectory `X` with period
`τ > 0` under convention `conv` (`.fixed` or `.switching`) into `m * (p + q)` cells. -/
noncomputable def embedPeriodicClusterCellSol (conv : DivisionConvention)
    (p q m : ℕ) (hm : 0 < m) (τ : ℝ) (hτ : 0 < τ)
    (X : ℝ → ClusterState p q) (t : ℝ) (k : Fin (m * (p + q))) : ℝ :=
  let s : ℕ := (toIcoDiv hτ 0 t).toNat
  let c₀ : Fin q ⊕ Fin p := ((cellBlockEquiv p q m hm).symm k).1
  Sum.elim (X t).daughter (X t).mother ((clusterStepPerm conv p q)^[s] c₀)

/-- Role trajectory corresponding to `embedPeriodicClusterCellSol`. -/
noncomputable def embedPeriodicClusterCellRoles (conv : DivisionConvention)
    (p q m : ℕ) (hm : 0 < m) (τ : ℝ) (hτ : 0 < τ) (t : ℝ)
    (k : Fin (m * (p + q))) : CellRole :=
  let s : ℕ := (toIcoDiv hτ 0 t).toNat
  let c₀ : Fin q ⊕ Fin p := ((cellBlockEquiv p q m hm).symm k).1
  sumRole ((clusterStepPerm conv p q)^[s] c₀)

private lemma toIcoDiv_mul_interval {τ : ℝ} (hτ : 0 < τ) {s : ℕ} {t : ℝ}
    (ht1 : (s : ℝ) * τ ≤ t) (ht2 : t < ((s + 1 : ℕ) : ℝ) * τ) :
    toIcoDiv hτ 0 t = (s : ℤ) ∧ (toIcoDiv hτ 0 t).toNat = s ∧
      toIcoMod hτ 0 t = t - (s : ℝ) * τ := by
  have hdiv_eq : toIcoDiv hτ 0 t = (s : ℤ) := by
    rw [toIcoDiv_eq_floor, sub_zero, Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · exact (le_div_iff₀ hτ).mpr (by simpa using ht1)
    · rw [div_lt_iff₀ hτ]
      push_cast at ht2 ⊢
      exact ht2
  have htoNat : (toIcoDiv hτ 0 t).toNat = s := by
    rw [hdiv_eq]
    exact Int.toNat_natCast s
  have hmod : toIcoMod hτ 0 t = t - (s : ℝ) * τ := by
    rw [← self_sub_toIcoDiv_mul hτ 0 t, hdiv_eq]
    push_cast
    rfl
  exact ⟨hdiv_eq, htoNat, hmod⟩

private lemma clusterPermCellEquiv_signaling_and_vel {P : RegionParams} (ρ : ℝ → ℝ)
    {p q m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin q ⊕ Fin p))
    (S : ClusterState p q) (k : Fin (m * (p + q))) :
    let hm0 : 0 < m := hm
    let x : Fin (m * (p + q)) → ℝ := fun idx ↦
      Sum.elim S.daughter S.mother (π ((cellBlockEquiv p q m hm0).symm idx).1)
    cellSignalingFraction P x = clusterSignalingFraction P S ∧
    cellVelocity P ρ x k = clusterPointVelocity P ρ S (x k) := by
  classical
  intro hm0 x
  let e : (Fin q ⊕ Fin p) × Fin m ≃ Fin (m * (p + q)) :=
    (Equiv.prodCongrLeft (fun _ ↦ π.symm)).trans (cellBlockEquiv p q m hm0)
  have hx_e : ∀ w : (Fin q ⊕ Fin p) × Fin m, x (e w) = Sum.elim S.daughter S.mother w.1 := by
    intro ⟨c, r⟩
    dsimp [x, e]
    rw [Equiv.symm_apply_apply]
    simp
  have hcard :
      (Finset.univ.filter fun idx : Fin (m * (p + q)) ↦ x idx ∈ P.signalingRegion).card =
      ((Finset.univ.filter fun i : Fin q ↦ S.daughter i ∈ P.signalingRegion).card +
        (Finset.univ.filter fun j : Fin p ↦ S.mother j ∈ P.signalingRegion).card) * m := by
    have hbij :
        (Finset.univ.filter fun idx : Fin (m * (p + q)) ↦ x idx ∈ P.signalingRegion).card =
        (Finset.univ.filter fun w : (Fin q ⊕ Fin p) × Fin m ↦
          x (e w) ∈ P.signalingRegion).card := by
      symm
      refine Finset.card_bij (fun w _ ↦ e w) (fun _ hw ↦ by simpa using hw)
        (fun _ _ _ _ h ↦ e.injective h) (fun idx hidx ↦ ⟨e.symm idx, by simpa using hidx,
          e.apply_symm_apply idx⟩)
    rw [hbij]
    simp_rw [hx_e]
    have hprod :
        (Finset.univ.filter fun w : (Fin q ⊕ Fin p) × Fin m ↦
          Sum.elim S.daughter S.mother w.1 ∈ P.signalingRegion) =
        (Finset.univ.filter fun c : Fin q ⊕ Fin p ↦
          Sum.elim S.daughter S.mother c ∈ P.signalingRegion) ×ˢ
          (Finset.univ : Finset (Fin m)) := by
      ext ⟨c, r⟩
      simp
    rw [hprod, Finset.card_product, Finset.card_fin]
    congr 1
    have hsum :
        (Finset.univ.filter fun c : Fin q ⊕ Fin p ↦
          Sum.elim S.daughter S.mother c ∈ P.signalingRegion) =
        (Finset.univ.filter fun i : Fin q ↦ S.daughter i ∈ P.signalingRegion).disjSum
          (Finset.univ.filter fun j : Fin p ↦ S.mother j ∈ P.signalingRegion) := by
      ext (i | j) <;> simp
    rw [hsum, Finset.card_disjSum]
  have hsig : cellSignalingFraction P x = clusterSignalingFraction P S := by
    rw [cellSignalingFraction_def, clusterSignalingFraction_def, hcard]
    push_cast
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    rw [mul_comm _ (m : ℝ), mul_div_mul_left _ _ hm_ne]
  refine ⟨hsig, ?_⟩
  rw [cellVelocity_def, clusterPointVelocity_def, hsig]

private lemma sumRole_clusterStepPerm_switching {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {d : Fin q → ℝ} {m : Fin p → ℝ}
    (hd_lt : ∀ i : Fin q, i.val + 1 < q → d i ≠ 1)
    (hd_last : d ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ = 1)
    (hm_lt : ∀ j : Fin p, j.val + 1 < p → m j ≠ 1)
    (hm_last : m ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ = 1)
    (c : Fin q ⊕ Fin p) :
    sumRole (clusterStepPerm .switching p q c) =
      if Sum.elim d m c = 1 then (sumRole c).flip else sumRole c := by
  rcases c with i | j
  · rcases lt_or_eq_of_le (Nat.le_pred_of_lt i.isLt) with hi | hi
    · have hi1 : i.val + 1 < q := Nat.lt_pred_iff.mp hi
      have hne : Sum.elim d m (.inl i) ≠ 1 := hd_lt i hi1
      rw [clusterStepPerm_switching_inl_lt hi1, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; rfl
    · have hid : i = ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ := Fin.ext hi
      subst hid
      have heq : Sum.elim d m (.inl ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩) = 1 := hd_last
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, clusterStepPerm_switching_inl_last hp hq]; rfl
  · rcases lt_or_eq_of_le (Nat.le_pred_of_lt j.isLt) with hj | hj
    · have hj1 : j.val + 1 < p := Nat.lt_pred_iff.mp hj
      have hne : Sum.elim d m (.inr j) ≠ 1 := hm_lt j hj1
      rw [clusterStepPerm_switching_inr_lt hj1, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; rfl
    · have hid : j = ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ := Fin.ext hj
      subst hid
      have heq : Sum.elim d m (.inr ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) = 1 := hm_last
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, clusterStepPerm_switching_inr_last hp hq]; rfl

private lemma sumElem_clusterStepPerm_fixed {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (g : ℝ)
    {d₀ dτ : Fin q → ℝ} {m₀ mτ : Fin p → ℝ}
    (hd_sh : ∀ (k : ℕ) (hk : k + 1 < q), dτ ⟨k, Nat.lt_of_succ_lt hk⟩ = d₀ ⟨k + 1, hk⟩)
    (hd_lt : ∀ i : Fin q, i.val + 1 < q → dτ i ≠ 1)
    (hd_last : dτ ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ = 1)
    (hd_zero : d₀ ⟨0, hq⟩ = 0)
    (hm_sh : ∀ (k : ℕ) (hk : k + 1 < p), mτ ⟨k, Nat.lt_of_succ_lt hk⟩ = m₀ ⟨k + 1, hk⟩)
    (hm_lt : ∀ j : Fin p, j.val + 1 < p → mτ j ≠ 1)
    (hm_last : mτ ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ = 1)
    (hm_zero : m₀ ⟨0, hp⟩ = g)
    (c : Fin q ⊕ Fin p) :
    Sum.elim d₀ m₀ (clusterStepPerm .fixed p q c) =
      if Sum.elim dτ mτ c = 1 then CellRole.resetPos g (sumRole c) else Sum.elim dτ mτ c := by
  rcases c with i | j
  · rcases lt_or_eq_of_le (Nat.le_pred_of_lt i.isLt) with hi | hi
    · have hi1 : i.val + 1 < q := Nat.lt_pred_iff.mp hi
      have hcyc_i : clusterStepPerm .fixed p q (.inl i) = .inl ⟨i.val + 1, hi1⟩ := by
        rw [clusterStepPerm_fixed_inl]
        congr 1; exact Fin.ext ((cyclicShiftPerm_val i).trans (Nat.mod_eq_of_lt hi1))
      have hne : Sum.elim dτ mτ (.inl i) ≠ 1 := hd_lt i hi1
      rw [hcyc_i, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      dsimp only [Sum.elim_inl]
      exact (hd_sh i.val hi1).symm.trans (congrArg dτ (Fin.ext rfl))
    · have hid : i = ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ := Fin.ext hi
      subst hid
      have hcyc_last : clusterStepPerm .fixed p q (.inl ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩) =
          .inl ⟨0, hq⟩ := by
        rw [clusterStepPerm_fixed_inl]
        congr 1; apply Fin.ext
        rw [cyclicShiftPerm_val]
        dsimp only
        rw [show q - 1 + 1 = q by omega, Nat.mod_self]
      have heq : Sum.elim dτ mτ (.inl ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩) = 1 := hd_last
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, hcyc_last]
      exact hd_zero
  · rcases lt_or_eq_of_le (Nat.le_pred_of_lt j.isLt) with hj | hj
    · have hj1 : j.val + 1 < p := Nat.lt_pred_iff.mp hj
      have hcyc_j : clusterStepPerm .fixed p q (.inr j) = .inr ⟨j.val + 1, hj1⟩ := by
        rw [clusterStepPerm_fixed_inr]
        congr 1; exact Fin.ext ((cyclicShiftPerm_val j).trans (Nat.mod_eq_of_lt hj1))
      have hne : Sum.elim dτ mτ (.inr j) ≠ 1 := hm_lt j hj1
      rw [hcyc_j, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      dsimp only [Sum.elim_inr]
      exact (hm_sh j.val hj1).symm.trans (congrArg mτ (Fin.ext rfl))
    · have hid : j = ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ := Fin.ext hj
      subst hid
      have hcyc_last : clusterStepPerm .fixed p q (.inr ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) =
          .inr ⟨0, hp⟩ := by
        rw [clusterStepPerm_fixed_inr]
        congr 1; apply Fin.ext
        rw [cyclicShiftPerm_val]
        dsimp only
        rw [show p - 1 + 1 = p by omega, Nat.mod_self]
      have heq : Sum.elim dτ mτ (.inr ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) = 1 := hm_last
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, hcyc_last]
      exact hm_zero

private lemma sumElem_clusterStepPerm_switching {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (g : ℝ)
    {d₀ dτ : Fin q → ℝ} {m₀ mτ : Fin p → ℝ}
    (hd_sh : ∀ (k : ℕ) (hk : k + 1 < q), dτ ⟨k, Nat.lt_of_succ_lt hk⟩ = d₀ ⟨k + 1, hk⟩)
    (hd_lt : ∀ i : Fin q, i.val + 1 < q → dτ i ≠ 1)
    (hd_last : dτ ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ = 1)
    (hd_zero : d₀ ⟨0, hq⟩ = 0)
    (hm_sh : ∀ (k : ℕ) (hk : k + 1 < p), mτ ⟨k, Nat.lt_of_succ_lt hk⟩ = m₀ ⟨k + 1, hk⟩)
    (hm_lt : ∀ j : Fin p, j.val + 1 < p → mτ j ≠ 1)
    (hm_last : mτ ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ = 1)
    (hm_zero : m₀ ⟨0, hp⟩ = g)
    (c : Fin q ⊕ Fin p) :
    Sum.elim d₀ m₀ (clusterStepPerm .switching p q c) =
      if Sum.elim dτ mτ c = 1 then CellRole.resetPos g (sumRole c).flip
      else Sum.elim dτ mτ c := by
  rcases c with i | j
  · rcases lt_or_eq_of_le (Nat.le_pred_of_lt i.isLt) with hi | hi
    · have hi1 : i.val + 1 < q := Nat.lt_pred_iff.mp hi
      have hne : Sum.elim dτ mτ (.inl i) ≠ 1 := hd_lt i hi1
      rw [clusterStepPerm_switching_inl_lt hi1, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      dsimp only [Sum.elim_inl]
      exact (hd_sh i.val hi1).symm.trans (congrArg dτ (Fin.ext rfl))
    · have hid : i = ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ := Fin.ext hi
      subst hid
      have heq : Sum.elim dτ mτ (.inl ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩) = 1 := hd_last
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, clusterStepPerm_switching_inl_last hp hq]
      exact hm_zero
  · rcases lt_or_eq_of_le (Nat.le_pred_of_lt j.isLt) with hj | hj
    · have hj1 : j.val + 1 < p := Nat.lt_pred_iff.mp hj
      have hne : Sum.elim dτ mτ (.inr j) ≠ 1 := hm_lt j hj1
      rw [clusterStepPerm_switching_inr_lt hj1, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      dsimp only [Sum.elim_inr]
      exact (hm_sh j.val hj1).symm.trans (congrArg mτ (Fin.ext rfl))
    · have hid : j = ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ := Fin.ext hj
      subst hid
      have heq : Sum.elim dτ mτ (.inr ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) = 1 := hm_last
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, clusterStepPerm_switching_inr_last hp hq]
      exact hd_zero

/-- **Invariant-subspace embedding (`C_f ↪ c_f` and `C_s ↪ c_s`, Section 2.2 lines 720–722)**:
given any periodic mode $p:q$ Perfectly Clustered Solution `(X, X_cycle)` of period `τ > 0`
under `HasPositiveClusterSpeed ρ p q`, and any cluster multiplicity `m ≥ 1`, the lifted
$n$-cell trajectory (`n = m(p + q)`) satisfies `IsCellPopulationSol` for **both** `.fixed`
($\mathbf{c_f}$) and `.switching` ($\mathbf{c_s}$) over all $t \ge 0$, agrees at $t = 0$ with
`embedClusterToCells m (X 0)`, and witnesses `IsCellEventClose` for any cohort event spec
realized by `X_cycle` inside `(0, τ)`. -/
theorem IsModePCSCycle.exists_cell_embedding {P : RegionParams} {ρ : ℝ → ℝ} {p q m : ℕ}
    {g τ : ℝ} {X X_cycle : ℝ → ClusterState p q}
    (hcyc : IsModePCSCycle P ρ p q g τ X X_cycle)
    (hspeed : HasPositiveClusterSpeed ρ p q) (hm : 1 ≤ m) :
    ∀ conv ∈ ({DivisionConvention.fixed, DivisionConvention.switching} :
      Finset DivisionConvention),
      ∃ (x : ℝ → Fin (m * (p + q)) → ℝ) (roles : ℝ → Fin (m * (p + q)) → CellRole),
        x 0 = embedClusterToCells m (X 0) ∧
        IsCellPopulationSol conv P ρ g (m * (p + q)) x roles ∧
        (∀ K ε₀ ε₁ T, 0 ≤ ε₀ → ∀ spec : CohortEventSpec P p q K ε₀ ε₁ T,
          (∀ r, spec.tRef r < τ) → FollowsCohortSpec spec X →
          ∀ δ > 0, IsCellEventClose m δ spec X x) := by
  have hp : 1 ≤ p := hcyc.1
  have hpq : p ≤ q := hcyc.2.1
  have hq : 0 < q := by omega
  have hτ : 0 < τ := hcyc.2.2.2.1
  have hper := hcyc.2.2.2.2.1
  have hcycle_eq := hcyc.2.2.2.2.2.1
  have hODE := hcyc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hshift_d := hcyc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlast_d := hcyc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlast_m := hcyc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hd_Ico := hcyc.2.2.2.2.2.2.2.2.2.2.2.1
  have hm_Ico := hcyc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hX_sτ : ∀ s : ℕ, X ((s : ℝ) * τ) = X 0 := by
    intro s
    induction s with
    | zero => simp
    | succ k ih =>
      have hnonneg : 0 ≤ (k : ℝ) * τ := mul_nonneg (Nat.cast_nonneg k) hτ.le
      calc X (((k + 1 : ℕ) : ℝ) * τ) = X ((k : ℝ) * τ + τ) := by push_cast; ring_nf
        _ = X ((k : ℝ) * τ) := hper _ hnonneg
        _ = X 0 := ih
  have hX_shift : ∀ s : ℕ, ∀ t : ℝ, 0 ≤ t → X ((s : ℝ) * τ + t) = X t := by
    intro s
    induction s with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      have hnonneg : 0 ≤ (k : ℝ) * τ + t := add_nonneg (mul_nonneg (Nat.cast_nonneg k) hτ.le) ht
      calc X (((k + 1 : ℕ) : ℝ) * τ + t) = X (((k : ℝ) * τ + t) + τ) := by push_cast; ring_nf
        _ = X ((k : ℝ) * τ + t) := hper _ hnonneg
        _ = X t := ih t ht
  have hstrict_cycle := strictMonoOn_of_clusterODESolution hspeed hODE
  intro conv hconv
  have hm0 : 0 < m := hm
  let X_ext : ℝ → ClusterState p q := periodicClusterExtend τ hτ X_cycle
  have hX_ext_eq : ∀ t : ℝ, 0 ≤ t → X t = X_ext t := by
    intro t ht
    have hdiv_nonneg : 0 ≤ toIcoDiv hτ 0 t := by
      rw [toIcoDiv_eq_floor, sub_zero]
      exact Int.floor_nonneg.mpr (div_nonneg ht hτ.le)
    let k : ℕ := (toIcoDiv hτ 0 t).toNat
    have hk_eq : (k : ℤ) = toIcoDiv hτ 0 t := Int.toNat_of_nonneg hdiv_nonneg
    have hdecomp : t = (k : ℝ) * τ + toIcoMod hτ 0 t := by
      rw [← self_sub_toIcoDiv_mul hτ 0 t, ← hk_eq]
      push_cast; ring
    have hmod_mem : toIcoMod hτ 0 t ∈ Set.Ico 0 τ := by
      simpa [zero_add] using toIcoMod_mem_Ico hτ 0 t
    rw [hdecomp, hX_shift k _ hmod_mem.1]
    dsimp [X_ext]
    rw [periodicClusterExtend_apply]
    have hmod_id : toIcoMod hτ 0 ((k : ℝ) * τ + toIcoMod hτ 0 t) = toIcoMod hτ 0 t := by
      rw [← hdecomp]
    rw [hmod_id, (hcycle_eq _ hmod_mem).symm]
  let x : ℝ → Fin (m * (p + q)) → ℝ :=
    embedPeriodicClusterCellSol conv p q m hm0 τ hτ X
  let roles : ℝ → Fin (m * (p + q)) → CellRole :=
    embedPeriodicClusterCellRoles conv p q m hm0 τ hτ
  refine ⟨x, roles, ?_, ?_, ?_⟩
  · ext k
    dsimp [x, embedPeriodicClusterCellSol]
    have h0_mem := toIcoDiv_mul_interval hτ (s := 0) (t := 0) (by simp) (by simpa using hτ)
    rw [h0_mem.2.1, Function.iterate_zero_apply]
    have hinv : ((cellBlockEquiv p q m hm0).symm k).1 =
        if h : k.val / m < q then Sum.inl ⟨k.val / m, h⟩
        else Sum.inr ⟨k.val / m - q,
          Nat.sub_lt_left_of_lt_add (not_lt.mp h)
            (Nat.div_lt_of_lt_mul (k.isLt.trans_eq (by ring)))⟩ := rfl
    change Sum.elim (X 0).daughter (X 0).mother ((cellBlockEquiv p q m hm0).symm k).1 =
      embedClusterToCells m (X 0) k
    rw [hinv]
    split_ifs with hlt
    · rw [embedClusterToCells_of_div_lt _ _ hlt]; rfl
    · rw [embedClusterToCells_of_le_div _ _ (not_lt.mp hlt)]; rfl
  · let resetT : ℕ → ℝ := fun s ↦ (s : ℝ) * τ
    let xLeft : ℕ → Fin (m * (p + q)) → ℝ := fun s k ↦
      Sum.elim (X_cycle τ).daughter (X_cycle τ).mother
        ((clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1)
    let prevRole : ℕ → CellRole := fun s ↦
      Nat.rec .daughter
        (fun idx prev ↦ (applyDivisionList conv g (xLeft idx, roles (resetT idx), prev)
          ((Finset.univ.filter fun k : Fin (m * (p + q)) ↦ xLeft idx k = 1).toList)).2.2) s
    refine ⟨resetT, prevRole, xLeft, by simp [resetT], fun s₁ s₂ hs ↦ ?_, ?_, fun s ↦ ?_⟩
    · exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hs) hτ
    · exact tendsto_natCast_atTop_atTop.atTop_mul_const hτ
    · intro xSeg
      have hreset_mem : ∀ t ∈ Set.Ico (resetT s) (resetT (s + 1)),
          (toIcoDiv hτ 0 t).toNat = s ∧ toIcoMod hτ 0 t = t - resetT s ∧
          X t = X_cycle (t - resetT s) := by
        intro t ht
        have h1 : (s : ℝ) * τ ≤ t := ht.1
        have h2 : t < ((s + 1 : ℕ) : ℝ) * τ := ht.2
        have hti := toIcoDiv_mul_interval hτ h1 h2
        have hnonneg : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg s) hτ.le) h1
        have hmod_mem : t - resetT s ∈ Set.Ico 0 τ := ⟨sub_nonneg.mpr h1, by
          dsimp [resetT] at h2 ⊢; push_cast at h2; linarith⟩
        refine ⟨hti.2.1, hti.2.2, ?_⟩
        rw [hX_ext_eq t hnonneg]
        dsimp [X_ext]
        rw [periodicClusterExtend_apply, hti.2.2]
      have hxSeg_eq : ∀ t ∈ Set.Icc (resetT s) (resetT (s + 1)), ∀ k : Fin (m * (p + q)),
          xSeg t k = Sum.elim (X_cycle (t - resetT s)).daughter (X_cycle (t - resetT s)).mother
            ((clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1) := by
        intro t ht k
        rcases lt_or_eq_of_le ht.2 with hlt | heq
        · have hmem := hreset_mem t ⟨ht.1, hlt⟩
          dsimp [xSeg, x, embedPeriodicClusterCellSol]
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn, hmem.1, hmem.2.2]
        · dsimp [xSeg]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge heq.ge), heq]
          have hsub : resetT (s + 1) - resetT s = τ := by dsimp [resetT]; push_cast; ring
          rw [hsub]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun k ↦ ?_, ?_⟩
        · have hcont_base : ContinuousOn
              (fun t ↦ Sum.elim (X_cycle (t - resetT s)).daughter
                (X_cycle (t - resetT s)).mother
                ((clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1))
              (Set.Icc (resetT s) (resetT (s + 1))) := by
            have hshift_maps : Set.MapsTo (fun t : ℝ ↦ t - resetT s)
                (Set.Icc (resetT s) (resetT (s + 1))) (Set.Icc 0 τ) := fun t ht ↦ by
              refine ⟨sub_nonneg.mpr ht.1, ?_⟩
              dsimp [resetT] at ht; push_cast at ht; linarith [ht.2]
            have hshift_cont : ContinuousOn (fun t : ℝ ↦ t - resetT s)
                (Set.Icc (resetT s) (resetT (s + 1))) :=
              (continuous_id.sub continuous_const).continuousOn
            rcases hODE with ⟨hcontD, hcontM, _⟩
            cases hidx : (clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1 with
            | inl i =>
              simp only [Sum.elim_inl]
              exact (hcontD i).comp hshift_cont hshift_maps
            | inr j =>
              simp only [Sum.elim_inr]
              exact (hcontM j).comp hshift_cont hshift_maps
          exact hcont_base.congr fun t ht ↦ hxSeg_eq t ht k
        · rcases hODE with ⟨_, _, E, hderiv⟩
          refine ⟨E.image (fun u ↦ u + resetT s), fun t ht htE k ↦ ?_⟩
          have ht' : t - resetT s ∈ Set.Ioo 0 τ := by
            refine ⟨sub_pos.mpr ht.1, ?_⟩
            dsimp [resetT] at ht; push_cast at ht; linarith [ht.2]
          have htE' : t - resetT s ∉ E := fun hmem ↦ htE
            (Finset.mem_image.mpr ⟨t - resetT s, hmem, sub_add_cancel t (resetT s)⟩)
          have hperm_eq := clusterPermCellEquiv_signaling_and_vel (P := P) ρ hm
            ((clusterStepPerm conv p q) ^ s) (X_cycle (t - resetT s)) k
          have hxSeg_t : (fun idx ↦ Sum.elim (X_cycle (t - resetT s)).daughter
              (X_cycle (t - resetT s)).mother
              ((clusterStepPerm conv p q ^ s) ((cellBlockEquiv p q m hm0).symm idx).1)) =
              xSeg t := by
            ext idx
            rw [Equiv.Perm.coe_pow]
            exact (hxSeg_eq t ⟨ht.1.le, ht.2.le⟩ idx).symm
          have hvel_eq : cellVelocity P ρ (xSeg t) k =
              clusterPointVelocity P ρ (X_cycle (t - resetT s)) (xSeg t k) := by
            rw [← hxSeg_t]
            exact hperm_eq.2
          rw [hvel_eq]
          have hshift_deriv : HasDerivAt (fun u : ℝ ↦ u - resetT s) 1 t := by
            simpa using (hasDerivAt_id t).sub_const (resetT s)
          have hbase : HasDerivAt (fun u : ℝ ↦ Sum.elim (X_cycle (u - resetT s)).daughter
              (X_cycle (u - resetT s)).mother
              ((clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1))
              (clusterPointVelocity P ρ (X_cycle (t - resetT s)) (xSeg t k)) t := by
            rw [hxSeg_eq t ⟨ht.1.le, ht.2.le⟩ k]
            cases hidx : (clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1 with
            | inl i =>
              dsimp only [Sum.elim_inl]
              have hc := ((hderiv (t - resetT s) ht' htE').1 i).comp t hshift_deriv
              rw [mul_one] at hc
              exact hc
            | inr j =>
              dsimp only [Sum.elim_inr]
              have hc := ((hderiv (t - resetT s) ht' htE').2 j).comp t hshift_deriv
              rw [mul_one] at hc
              exact hc
          refine hbase.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
          exact hxSeg_eq u ⟨hu.1.le, hu.2.le⟩ k
      · intro t ht
        ext k
        dsimp [roles, embedPeriodicClusterCellRoles]
        have h0 := toIcoDiv_mul_interval hτ (s := s) (t := resetT s) le_rfl
          (by dsimp [resetT]; push_cast; linarith)
        have ht' := hreset_mem t ht
        rw [ht'.1, h0.2.1]
      · intro t ht k
        have hmem := hreset_mem t ht
        dsimp [x, embedPeriodicClusterCellSol]
        rw [hmem.1, hmem.2.2]
        have hu : t - resetT s ∈ Set.Ico 0 τ := ⟨sub_nonneg.mpr ht.1, by
          dsimp [resetT] at ht ⊢; push_cast at ht; linarith [ht.2]⟩
        cases hidx : (clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1 with
        | inl i =>
          dsimp only [Sum.elim_inl]
          have hlt := hstrict_cycle.1 i ⟨hu.1, hu.2.le⟩ ⟨hτ.le, le_rfl⟩ hu.2
          dsimp only at hlt
          rcases lt_or_eq_of_le (Nat.le_pred_of_lt i.isLt) with hi_lt | hi_eq
          · have hi1 : i.val + 1 < q := Nat.lt_pred_iff.mp hi_lt
            have hsh := hshift_d i.val hi1
            have hid : (⟨i.val, by omega⟩ : Fin q) = i := Fin.ext rfl
            exact hlt.trans (by rw [← hid, hsh]; exact (hd_Ico ⟨i.val + 1, hi1⟩).2)
          · have hid : i = ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ := Fin.ext hi_eq
            have hlast_i : (X_cycle τ).daughter i = 1 :=
              (congrArg (X_cycle τ).daughter hid).trans (hlast_d hq)
            exact hlt.trans_eq hlast_i
        | inr j =>
          dsimp only [Sum.elim_inr]
          have hlt := hstrict_cycle.2 j ⟨hu.1, hu.2.le⟩ ⟨hτ.le, le_rfl⟩ hu.2
          dsimp only at hlt
          rcases lt_or_eq_of_le (Nat.le_pred_of_lt j.isLt) with hj_lt | hj_eq
          · have hj1 : j.val + 1 < p := Nat.lt_pred_iff.mp hj_lt
            have hsh := hcyc.mother_shift_eq j.val hj1
            have hid : (⟨j.val, by omega⟩ : Fin p) = j := Fin.ext rfl
            exact hlt.trans (by rw [← hid, hsh]; exact (hm_Ico ⟨j.val + 1, hj1⟩).2)
          · have hid : j = ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ := Fin.ext hj_eq
            have hlast_j : (X_cycle τ).mother j = 1 :=
              (congrArg (X_cycle τ).mother hid).trans (hlast_m hp)
            exact hlt.trans_eq hlast_j
      · intro k
        dsimp [xLeft]
        cases (clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1 with
        | inl i =>
          dsimp only [Sum.elim_inl]
          rcases lt_or_eq_of_le (Nat.le_pred_of_lt i.isLt) with hi_lt | hi_eq
          · have hi1 : i.val + 1 < q := Nat.lt_pred_iff.mp hi_lt
            have hsh := hshift_d i.val hi1
            have hid : (⟨i.val, by omega⟩ : Fin q) = i := Fin.ext rfl
            exact le_of_lt (by rw [← hid, hsh]; exact (hd_Ico ⟨i.val + 1, hi1⟩).2)
          · have hid : i = ⟨q - 1, by omega⟩ := Fin.ext hi_eq
            rw [hid, hlast_d hq]
        | inr j =>
          dsimp only [Sum.elim_inr]
          rcases lt_or_eq_of_le (Nat.le_pred_of_lt j.isLt) with hj_lt | hj_eq
          · have hj1 : j.val + 1 < p := Nat.lt_pred_iff.mp hj_lt
            have hsh := hcyc.mother_shift_eq j.val hj1
            have hid : (⟨j.val, by omega⟩ : Fin p) = j := Fin.ext rfl
            exact le_of_lt (by rw [← hid, hsh]; exact (hm_Ico ⟨j.val + 1, hj1⟩).2)
          · have hid : j = ⟨p - 1, by omega⟩ := Fin.ext hj_eq
            rw [hid, hlast_m hp]
      · let cTarget : Fin q ⊕ Fin p :=
          ((clusterStepPerm conv p q).symm)^[s] (.inl ⟨q - 1, by omega⟩)
        let kTarget : Fin (m * (p + q)) := cellBlockEquiv p q m hm0 (cTarget, ⟨0, hm0⟩)
        refine ⟨kTarget, ?_⟩
        dsimp [xLeft]
        have hiter : ∀ (n : ℕ) (z : Fin q ⊕ Fin p),
            (clusterStepPerm conv p q)^[n] ((clusterStepPerm conv p q).symm^[n] z) = z := by
          intro n z
          induction n generalizing z with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih,
              Equiv.apply_symm_apply]
        have hperm : (clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm kTarget).1 =
            .inl ⟨q - 1, by omega⟩ := by
          dsimp [kTarget]
          rw [Equiv.symm_apply_apply]
          exact hiter s (.inl ⟨q - 1, by omega⟩)
        rw [hperm]
        exact hlast_d hq
      · let divCells : List (Fin (m * (p + q))) :=
          (Finset.univ.filter fun k : Fin (m * (p + q)) ↦ xLeft s k = 1).toList
        refine ⟨divCells, Finset.nodup_toList _, fun k ↦ by simp [divCells], ?_⟩
        have h0s := toIcoDiv_mul_interval hτ (s := s) (t := resetT s) le_rfl
          (by dsimp [resetT]; push_cast; linarith)
        have h0s1 := toIcoDiv_mul_interval hτ (s := s + 1) (t := resetT (s + 1)) le_rfl
          (by dsimp [resetT]; push_cast; linarith)
        have hx_next : ∀ k, x (resetT (s + 1)) k = Sum.elim (X 0).daughter (X 0).mother
            ((clusterStepPerm conv p q)
              ((clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1)) := by
          intro k
          dsimp [x, embedPeriodicClusterCellSol]
          rw [h0s1.2.1, Function.iterate_succ_apply', hX_sτ (s + 1)]
        have hroles_s : ∀ k, roles (resetT s) k =
            sumRole ((clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1) := by
          intro k
          dsimp [roles, embedPeriodicClusterCellRoles]
          rw [h0s.2.1]
        have hroles_next : ∀ k, roles (resetT (s + 1)) k =
            sumRole ((clusterStepPerm conv p q)
              ((clusterStepPerm conv p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1)) := by
          intro k
          dsimp [roles, embedPeriodicClusterCellRoles]
          rw [h0s1.2.1, Function.iterate_succ_apply']
        have hprev_succ : prevRole (s + 1) =
            (applyDivisionList conv g (xLeft s, roles (resetT s), prevRole s) divCells).2.2 := rfl
        rw [hprev_succ]
        rcases Finset.mem_insert.mp hconv with rfl | hconv'
        · have hfixed := applyDivisionList_fixed_eq g (xLeft s) (roles (resetT s))
            (prevRole s) divCells (Finset.nodup_toList _)
          ext k
          · dsimp only
            rw [hfixed.1 k, hx_next k, hroles_s k]
            simp only [divCells, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp [xLeft]
            refine sumElem_clusterStepPerm_fixed hp hq g hshift_d ?_ (hlast_d hq)
              (hcyc.2.2.2.2.2.2.2.2.1 hq) hcyc.mother_shift_eq ?_ (hlast_m hp)
              (hcyc.2.2.2.2.2.2.2.2.2.1 hp) _
            · intro i hi1
              have hsh := hshift_d i.val hi1
              have hid : (⟨i.val, by omega⟩ : Fin q) = i := Fin.ext rfl
              rw [← hid, hsh]; exact (hd_Ico ⟨i.val + 1, hi1⟩).2.ne
            · intro j hj1
              have hsh := hcyc.mother_shift_eq j.val hj1
              have hid : (⟨j.val, by omega⟩ : Fin p) = j := Fin.ext rfl
              rw [← hid, hsh]; exact (hm_Ico ⟨j.val + 1, hj1⟩).2.ne
          · dsimp only
            rw [hfixed.2, hroles_next k, hroles_s k]
            cases (clusterStepPerm .fixed p q)^[s] ((cellBlockEquiv p q m hm0).symm k).1 <;> rfl
          · rfl
        · have hconv_s : conv = .switching := Finset.mem_singleton.mp hconv'
          subst hconv_s
          have hsw := applyDivisionList_switching_eq g (xLeft s) (roles (resetT s))
            (prevRole s) divCells (Finset.nodup_toList _)
          ext k
          · dsimp only
            rw [hsw.1 k, hx_next k, hroles_s k]
            simp only [divCells, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp [xLeft]
            refine sumElem_clusterStepPerm_switching hp hq g hshift_d ?_ (hlast_d hq)
              (hcyc.2.2.2.2.2.2.2.2.1 hq) hcyc.mother_shift_eq ?_ (hlast_m hp)
              (hcyc.2.2.2.2.2.2.2.2.2.1 hp) _
            · intro i hi1
              have hsh := hshift_d i.val hi1
              have hid : (⟨i.val, by omega⟩ : Fin q) = i := Fin.ext rfl
              rw [← hid, hsh]; exact (hd_Ico ⟨i.val + 1, hi1⟩).2.ne
            · intro j hj1
              have hsh := hcyc.mother_shift_eq j.val hj1
              have hid : (⟨j.val, by omega⟩ : Fin p) = j := Fin.ext rfl
              rw [← hid, hsh]; exact (hm_Ico ⟨j.val + 1, hj1⟩).2.ne
          · dsimp only
            rw [hsw.2 k, hroles_next k, hroles_s k]
            simp only [divCells, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp [xLeft]
            refine sumRole_clusterStepPerm_switching hp hq ?_ ?_ ?_ ?_ _
            · intro i hi1
              have hsh := hshift_d i.val hi1
              have hid : (⟨i.val, by omega⟩ : Fin q) = i := Fin.ext rfl
              rw [← hid, hsh]
              exact (hd_Ico ⟨i.val + 1, hi1⟩).2.ne
            · exact hlast_d hq
            · intro j hj1
              have hsh := hcyc.mother_shift_eq j.val hj1
              have hid : (⟨j.val, by omega⟩ : Fin p) = j := Fin.ext rfl
              rw [← hid, hsh]
              exact (hm_Ico ⟨j.val + 1, hj1⟩).2.ne
            · exact hlast_m hp
          · rfl
  · intro K ε₀ ε₁ T hε₀ spec hltτ hspec δ hδ
    let dGroup : Fin q → Finset (Fin (m * (p + q))) := fun i ↦
      Finset.univ.image fun r : Fin m ↦ cellBlockEquiv p q m hm0 (.inl i, r)
    let mGroup : Fin p → Finset (Fin (m * (p + q))) := fun j ↦
      Finset.univ.image fun r : Fin m ↦ cellBlockEquiv p q m hm0 (.inr j, r)
    refine ⟨hspec, dGroup, mGroup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hne
      rw [Finset.disjoint_left]
      rintro k hk₁ hk₂
      rcases Finset.mem_image.mp hk₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hk₂ with ⟨r₂, _, heq⟩
      have hpair := (cellBlockEquiv p q m hm0).injective heq.symm
      exact hne (Sum.inl.inj (Prod.ext_iff.mp hpair).1)
    · intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      rintro k hk₁ hk₂
      rcases Finset.mem_image.mp hk₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hk₂ with ⟨r₂, _, heq⟩
      have hpair := (cellBlockEquiv p q m hm0).injective heq.symm
      exact hne (Sum.inr.inj (Prod.ext_iff.mp hpair).1)
    · intro i j
      rw [Finset.disjoint_left]
      rintro k hki hkj
      rcases Finset.mem_image.mp hki with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hkj with ⟨r₂, _, heq⟩
      have hpair := (cellBlockEquiv p q m hm0).injective heq.symm
      simp only [Prod.ext_iff, reduceCtorEq, false_and] at hpair
    · intro i
      rw [Finset.card_image_of_injective _ fun r₁ r₂ heq ↦
        (Prod.ext_iff.mp ((cellBlockEquiv p q m hm0).injective heq)).2]
      exact Finset.card_fin m
    · intro j
      rw [Finset.card_image_of_injective _ fun r₁ r₂ heq ↦
        (Prod.ext_iff.mp ((cellBlockEquiv p q m hm0).injective heq)).2]
      exact Finset.card_fin m
    · intro k
      rcases hmem : ((cellBlockEquiv p q m hm0).symm k) with ⟨i | j, r⟩
      · refine Or.inl ⟨i, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, ?_⟩⟩
        simp [← hmem]
      · refine Or.inr ⟨j, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, ?_⟩⟩
        simp [← hmem]
    · intro i k hk
      rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
      have h0 := toIcoDiv_mul_interval hτ (s := 0) (t := 0) (by simp) (by simpa using hτ)
      dsimp [x, embedPeriodicClusterCellSol]
      rw [h0.2.1, Function.iterate_zero_apply, Equiv.symm_apply_apply]
      simpa using hδ
    · intro j k hk
      rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
      have h0 := toIcoDiv_mul_interval hτ (s := 0) (t := 0) (by simp) (by simpa using hτ)
      dsimp [x, embedPeriodicClusterCellSol]
      rw [h0.2.1, Function.iterate_zero_apply, Equiv.symm_apply_apply]
      simpa using hδ
    · refine ⟨fun r _ ↦ spec.tRef r, fun r k hk ↦ ⟨spec.tRef_mem r, ?_⟩,
        fun r₁ r₂ hr _ _ _ _ ↦ spec.tRef_strictMono hr⟩
      have hpos_r : 0 ≤ spec.tRef r := hε₀.trans (spec.tRef_mem r).1.le
      have hdiv_r := toIcoDiv_mul_interval hτ (s := 0) (t := spec.tRef r)
        (by simpa using hpos_r) (by simpa using hltτ r)
      dsimp [x, embedPeriodicClusterCellSol]
      rw [hdiv_r.2.1, Function.iterate_zero_apply]
      rcases hk with ⟨i, hi_mem, hk_mem⟩ | ⟨j, hj_mem, hk_mem⟩
      · rcases Finset.mem_image.mp hk_mem with ⟨r', _, rfl⟩
        rw [Equiv.symm_apply_apply]
        exact (hspec r).1 i hi_mem
      · rcases Finset.mem_image.mp hk_mem with ⟨r', _, rfl⟩
        rw [Equiv.symm_apply_apply]
        exact (hspec r).2 j hj_mem

/-- For any mode $p:q$ PCS (`IsModePCS`) and any cluster size $m \ge 1$, the embedded
$n = m(p + q)$ cell population partitions all $n$ cells into $q$ daughter clusters and $p$ mother
clusters of equal size $m = n / (p + q)$, with every mother cluster synchronized with a daughter
cluster for all $t \ge 0$ (`Definition 2.4` and `Section 2.2`). -/
theorem IsModePCS.embedded_cell_synchronization {P : RegionParams} {ρ : ℝ → ℝ} {p q : ℕ}
    {g : ℝ} {X : ℝ → ClusterState p q} (hPCS : IsModePCS P ρ p q g X) {m : ℕ} (hm : 1 ≤ m) :
    (m * (p + q)) / (p + q) = m ∧
      ∀ t : ℝ, 0 ≤ t → ∀ j : Fin p,
        (X t).mother j = (X t).daughter ⟨q - p + j.val, by
          obtain ⟨_, _, _, h2, _⟩ := hPCS; have hj := j.isLt; omega⟩ ∧
        cellSignalingFraction P (embedClusterToCells m (X t)) =
          clusterSignalingFraction P (X t) := by
  obtain ⟨τ, X_cycle, hcyc⟩ := hPCS
  have hp : 1 ≤ p := hcyc.1
  have hpq : p ≤ q := hcyc.2.1
  have hpq_pos : 0 < p + q := by omega
  have hsync := hcyc.2.2.2.2.2.2.1
  refine ⟨Nat.mul_div_left m hpq_pos, fun t ht j ↦ ⟨hsync t ht j (by omega), ?_⟩⟩
  exact cellSignalingFraction_embedClusterToCells P hm (X t)

end Papers.arxiv_2608_03604
