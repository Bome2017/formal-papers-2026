module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Kumar Singh, Abhishek Dhar, Sanjay
   Moudgalya, "Absence of hidden analytic conserved quantities in harmonically confined rods",
   arXiv:2607.18872 (v2), https://arxiv.org/abs/2607.18872v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Papers.arxiv_2607_18872.Defs
public import Papers.arxiv_2607_18872.FreeMotion
public import Papers.arxiv_2607_18872.SOInvariants

import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Stochastic Momentum Exchange Dynamics (SMED) Invariants (`arXiv:2607.18872v2`)

Formalizes Section 5 (`\label{thm:Pexchange}`, `main2_copy_.tex:883-1044`) and its formal power
series extension (`main2_copy_.tex:496-502`) from Singh, Dhar, and Moudgalya (`arXiv:2607.18872v2`):
1. The `U(1)` rotation at `θ = π / 2` bridging `S_N^{(p)}` and `S_N^{(x)}` invariance
   (`\label{eq:SpSxinvariance}`, `main2_copy_.tex:921-924`), including the pointwise
   single-permutation bridge used in Section 6.
2. Automatic elastic collision conservation for arbitrary rod lengths under momentum-permutation
   invariance.
3. Conservation of total energy `E`, center-of-mass energy `E_{\mathrm{cm}}`, and the subalgebra
   `\mathbb{C}[E, E_{\mathrm{cm}}]`.
4. Main Theorem 5.1 (`theorem_smed`) and full equivalence characterizations.
5. Formal power series extension (`momPermActionPS`, `IsMomPermInvariantPS`) showing every
   homogeneous component of a free-conserved, momentum-exchange-invariant power series lies in
   `\mathbb{C}[E, E_{\mathrm{cm}}]` and vanishes in odd degrees.
-/

namespace Papers.arxiv_2607_18872

open scoped BigOperators

public section

/-! ## 1. `U(1)` rotation at `θ = π / 2` bridging `S_N^{(p)}` and `S_N^{(x)}` -/

/-- The `U(1)` rotation at `θ = π / 2` maps position coordinate `x_i` to momentum `p_i`. -/
theorem u1Action_pi_div_two_xVar {N : ℕ} (i : Fin N) :
    u1Action (Real.pi / 2) (xVar i) = pVar i := by
  simp [u1Action_xVar, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- The `U(1)` rotation at `θ = π / 2` maps momentum coordinate `p_i` to `-x_i`. -/
theorem u1Action_pi_div_two_pVar {N : ℕ} (i : Fin N) :
    u1Action (Real.pi / 2) (pVar i) = -xVar i := by
  simp [u1Action_pVar, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- The `U(1)` rotation at `θ = -π / 2` maps position coordinate `x_i` to `-p_i`. -/
theorem u1Action_neg_pi_div_two_xVar {N : ℕ} (i : Fin N) :
    u1Action (-(Real.pi / 2)) (xVar i) = -pVar i := by
  simp [u1Action_xVar, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- The `U(1)` rotation at `θ = -π / 2` maps momentum coordinate `p_i` to `x_i`. -/
theorem u1Action_neg_pi_div_two_pVar {N : ℕ} (i : Fin N) :
    u1Action (-(Real.pi / 2)) (pVar i) = xVar i := by
  simp [u1Action_pVar, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- The `U(1)` rotation at `θ = π / 2` intertwines position permutations with momentum
permutations. -/
theorem u1Action_pi_div_two_comp_posPermAction {N : ℕ} (σ : Equiv.Perm (Fin N))
    (Q : PhasePoly N) :
    u1Action (Real.pi / 2) (posPermAction σ Q) =
      momPermAction σ (u1Action (Real.pi / 2) Q) := by
  have hcomp :
      (u1Action (N := N) (Real.pi / 2)).comp (posPermAction σ) =
        (momPermAction σ).comp (u1Action (Real.pi / 2)) := by
    apply MvPolynomial.algHom_ext
    intro v
    change u1Action (Real.pi / 2) (posPermAction σ (MvPolynomial.X v)) =
      momPermAction σ (u1Action (Real.pi / 2) (MvPolynomial.X v))
    cases v with
    | inl i =>
      rw [← xVar_def, posPermAction_xVar, u1Action_pi_div_two_xVar, u1Action_pi_div_two_xVar,
        momPermAction_pVar]
    | inr i =>
      rw [← pVar_def, posPermAction_pVar, u1Action_pi_div_two_pVar, map_neg, momPermAction_xVar]
  exact DFunLike.congr_fun hcomp Q

/-- The `U(1)` rotation at `θ = -π / 2` is a left inverse to the `U(1)` rotation at `θ = π / 2`. -/
theorem u1Action_neg_pi_div_two_comp {N : ℕ} (Q : PhasePoly N) :
    u1Action (-(Real.pi / 2)) (u1Action (Real.pi / 2) Q) = Q := by
  have hcomp :
      (u1Action (N := N) (-(Real.pi / 2))).comp (u1Action (Real.pi / 2)) =
        AlgHom.id ℂ (PhasePoly N) := by
    apply MvPolynomial.algHom_ext
    intro v
    change u1Action (-(Real.pi / 2)) (u1Action (Real.pi / 2) (MvPolynomial.X v)) =
      MvPolynomial.X v
    cases v with
    | inl i =>
      rw [← xVar_def, u1Action_pi_div_two_xVar, u1Action_neg_pi_div_two_pVar]
    | inr i =>
      rw [← pVar_def, u1Action_pi_div_two_pVar, map_neg, u1Action_neg_pi_div_two_xVar, neg_neg]
  exact DFunLike.congr_fun hcomp Q

/-- Pointwise single-permutation bridge: if a `U(1)`-invariant polynomial is fixed by a momentum
permutation `σ`, then it is also fixed by the corresponding position permutation `σ`. -/
theorem posPermAction_eq_of_u1_momPerm {N : ℕ} {Q : PhasePoly N}
    (hU1 : IsU1Invariant Q) (σ : Equiv.Perm (Fin N)) (hσ : momPermAction σ Q = Q) :
    posPermAction σ Q = Q := by
  have h1 : u1Action (Real.pi / 2) (posPermAction σ Q) = Q := by
    rw [u1Action_pi_div_two_comp_posPermAction, (isU1Invariant_iff Q).mp hU1 (Real.pi / 2), hσ]
  calc posPermAction σ Q
      = u1Action (-(Real.pi / 2)) (u1Action (Real.pi / 2) (posPermAction σ Q)) :=
        (u1Action_neg_pi_div_two_comp _).symm
    _ = u1Action (-(Real.pi / 2)) Q := by rw [h1]
    _ = Q := (isU1Invariant_iff Q).mp hU1 (-(Real.pi / 2))

/-- Any `U(1)`-invariant and momentum-permutation-invariant polynomial is also invariant under all
position permutations. -/
theorem isPosPermInvariant_of_u1_momPerm {N : ℕ} {Q : PhasePoly N}
    (hU1 : IsU1Invariant Q) (hMom : IsMomPermInvariant Q) :
    IsPosPermInvariant Q := by
  rw [isPosPermInvariant_iff]
  intro σ
  exact posPermAction_eq_of_u1_momPerm hU1 σ ((isMomPermInvariant_iff Q).mp hMom σ)

/-! ## 2. SMED invariance implies collision conservation for arbitrary rod lengths -/

/-- The adjacent momentum swap operator `\mathcal{P}_n` coincides with the momentum-permutation
action of the adjacent transposition `Equiv.swap n (n + 1)`. -/
theorem adjMomSwap_eq_momPermAction {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    adjMomSwap (N := N) n hn = momPermAction (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩) := by
  rw [adjMomSwap_def, momPermAction_def]

/-- Every momentum permutation commutes with the collision-surface substitution operator
`\mathcal{X}_n^{(b)}`. -/
theorem momPermAction_collisionSubst_comm {N : ℕ} (σ : Equiv.Perm (Fin N))
    (n : ℕ) (hn : n + 1 < N) (b : ℝ) (Q : PhasePoly N) :
    momPermAction σ (collisionSubst n hn b Q) =
      collisionSubst n hn b (momPermAction σ Q) := by
  have hcomp :
      (momPermAction σ).comp (collisionSubst n hn b) =
        (collisionSubst n hn b).comp (momPermAction σ) := by
    apply MvPolynomial.algHom_ext
    intro v
    change momPermAction σ (collisionSubst n hn b (MvPolynomial.X v)) =
      collisionSubst n hn b (momPermAction σ (MvPolynomial.X v))
    cases v with
    | inl i =>
      rw [← xVar_def, momPermAction_xVar, collisionSubst_xVar]
      split_ifs
      · rw [map_add, momPermAction_xVar, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          MvPolynomial.algebraMap_eq]
      · rw [momPermAction_xVar]
    | inr i =>
      rw [← pVar_def, collisionSubst_pVar, momPermAction_pVar, collisionSubst_pVar]
  exact DFunLike.congr_fun hcomp Q

/-- The adjacent momentum swap `\mathcal{P}_n` commutes with the collision-surface substitution
operator `\mathcal{X}_n^{(b)}`. -/
theorem adjMomSwap_collisionSubst_comm {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ)
    (Q : PhasePoly N) :
    adjMomSwap n hn (collisionSubst n hn b Q) =
      collisionSubst n hn b (adjMomSwap n hn Q) := by
  rw [adjMomSwap_eq_momPermAction]
  exact momPermAction_collisionSubst_comm _ n hn b Q

/-- Any polynomial invariant under all momentum permutations is automatically conserved under
elastic collisions for arbitrary rod lengths `a : Fin N → ℝ`. -/
theorem isCollisionConserved_of_isMomPermInvariant {N : ℕ} {Q : PhasePoly N}
    (hMom : IsMomPermInvariant Q) (a : Fin N → ℝ) :
    IsCollisionConserved a Q := by
  rw [isCollisionConserved_iff]
  intro n hn
  rw [isPairCollisionConserved_iff, adjMomSwap_collisionSubst_comm, adjMomSwap_eq_momPermAction,
    (isMomPermInvariant_iff Q).mp hMom]

/-! ## 3. Conservation of `E`, `E_{\mathrm{cm}}`, and `\mathbb{C}[E, E_{\mathrm{cm}}]` -/

/-- Total energy `E` is invariant under all momentum permutations. -/
theorem isMomPermInvariant_totalEnergy {N : ℕ} :
    IsMomPermInvariant (totalEnergy N) := by
  rw [isMomPermInvariant_iff]
  intro σ
  rw [totalEnergy_def, map_sum, Finset.sum_add_distrib]
  simp only [map_add, map_pow, momPermAction_xVar, momPermAction_pVar, Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp σ (fun i : Fin N => pVar i ^ 2)

/-- Total energy `E` is invariant under all position permutations. -/
theorem isPosPermInvariant_totalEnergy {N : ℕ} :
    IsPosPermInvariant (totalEnergy N) := by
  rw [isPosPermInvariant_iff]
  intro σ
  rw [totalEnergy_def, map_sum, Finset.sum_add_distrib]
  simp only [map_add, map_pow, posPermAction_xVar, posPermAction_pVar, Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp σ (fun i : Fin N => xVar i ^ 2)

/-- Total energy `E` is conserved under elastic collisions for arbitrary rod lengths. -/
theorem isCollisionConserved_totalEnergy {N : ℕ} (a : Fin N → ℝ) :
    IsCollisionConserved a (totalEnergy N) :=
  isCollisionConserved_of_isMomPermInvariant isMomPermInvariant_totalEnergy a

/-- Center-of-mass energy `E_{\mathrm{cm}}` is invariant under all momentum permutations. -/
theorem isMomPermInvariant_comEnergy {N : ℕ} :
    IsMomPermInvariant (comEnergy N) := by
  rw [isMomPermInvariant_iff]
  intro σ
  rw [comEnergy_def, map_add, map_pow, map_pow, map_sum, map_sum]
  simp only [momPermAction_xVar, momPermAction_pVar]
  congr 2
  exact Equiv.sum_comp σ (fun i : Fin N => pVar i)

/-- Center-of-mass energy `E_{\mathrm{cm}}` is invariant under all position permutations. -/
theorem isPosPermInvariant_comEnergy {N : ℕ} :
    IsPosPermInvariant (comEnergy N) := by
  rw [isPosPermInvariant_iff]
  intro σ
  rw [comEnergy_def, map_add, map_pow, map_pow, map_sum, map_sum]
  simp only [posPermAction_xVar, posPermAction_pVar]
  congr 2
  exact Equiv.sum_comp σ (fun i : Fin N => xVar i)

/-- Center-of-mass energy `E_{\mathrm{cm}}` is conserved under elastic collisions for arbitrary
rod lengths. -/
theorem isCollisionConserved_comEnergy {N : ℕ} (a : Fin N → ℝ) :
    IsCollisionConserved a (comEnergy N) :=
  isCollisionConserved_of_isMomPermInvariant isMomPermInvariant_comEnergy a

/-- Every polynomial in `\mathbb{C}[E, E_{\mathrm{cm}}]` is conserved under free motion and
invariant under both momentum and position permutations. -/
theorem smed_conserved_of_mem_energySubalgebra {N : ℕ} {Q : PhasePoly N}
    (hQ : Q ∈ energySubalgebra N) :
    IsFreeConserved Q ∧ IsMomPermInvariant Q ∧ IsPosPermInvariant Q := by
  rw [energySubalgebra_def] at hQ
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hQ
  · rintro _ (rfl | rfl)
    · exact ⟨isFreeConserved_totalEnergy, isMomPermInvariant_totalEnergy,
        isPosPermInvariant_totalEnergy⟩
    · exact ⟨isFreeConserved_comEnergy, isMomPermInvariant_comEnergy,
        isPosPermInvariant_comEnergy⟩
  · intro c
    refine ⟨?_, ?_, ?_⟩
    · rw [isFreeConserved_iff, MvPolynomial.algebraMap_eq, freeTimeDeriv_C]
    · rw [isMomPermInvariant_iff]
      intro σ
      exact AlgHom.commutes (momPermAction σ) c
    · rw [isPosPermInvariant_iff]
      intro σ
      exact AlgHom.commutes (posPermAction σ) c
  · rintro P R _ _ ⟨hPF, hPM, hPP⟩ ⟨hRF, hRM, hRP⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [isFreeConserved_iff, freeTimeDeriv_add, (isFreeConserved_iff P).mp hPF,
        (isFreeConserved_iff R).mp hRF, add_zero]
    · rw [isMomPermInvariant_iff]
      intro σ
      rw [map_add, (isMomPermInvariant_iff P).mp hPM σ, (isMomPermInvariant_iff R).mp hRM σ]
    · rw [isPosPermInvariant_iff]
      intro σ
      rw [map_add, (isPosPermInvariant_iff P).mp hPP σ, (isPosPermInvariant_iff R).mp hRP σ]
  · rintro P R _ _ ⟨hPF, hPM, hPP⟩ ⟨hRF, hRM, hRP⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [isFreeConserved_iff, freeTimeDeriv_mul, (isFreeConserved_iff P).mp hPF,
        (isFreeConserved_iff R).mp hRF, zero_mul, mul_zero, add_zero]
    · rw [isMomPermInvariant_iff]
      intro σ
      rw [map_mul, (isMomPermInvariant_iff P).mp hPM σ, (isMomPermInvariant_iff R).mp hRM σ]
    · rw [isPosPermInvariant_iff]
      intro σ
      rw [map_mul, (isPosPermInvariant_iff P).mp hPP σ, (isPosPermInvariant_iff R).mp hRP σ]

/-- Every polynomial in `\mathbb{C}[E, E_{\mathrm{cm}}]` is conserved under elastic collisions for
arbitrary rod lengths. -/
theorem isCollisionConserved_of_mem_energySubalgebra {N : ℕ} {Q : PhasePoly N}
    (hQ : Q ∈ energySubalgebra N) (a : Fin N → ℝ) :
    IsCollisionConserved a Q :=
  isCollisionConserved_of_isMomPermInvariant (smed_conserved_of_mem_energySubalgebra hQ).2.1 a

/-! ## 4. Main SMED classification theorem -/

/-- Main SMED theorem: any free-conserved polynomial symmetric under arbitrary momentum exchanges
is also symmetric under arbitrary position exchanges and belongs to
`\mathbb{C}[E, E_{\mathrm{cm}}]`. -/
theorem theorem_smed {N : ℕ} (Q : PhasePoly N)
    (hFree : Q ∈ freeConservedSubalgebra N) (hMom : IsMomPermInvariant Q) :
    IsPosPermInvariant Q ∧ Q ∈ energySubalgebra N := by
  have hU1 : IsU1Invariant Q := (isU1Invariant_iff_mem_freeConservedSubalgebra Q).mpr hFree
  have hPos : IsPosPermInvariant Q := isPosPermInvariant_of_u1_momPerm hU1 hMom
  have hFree' : IsFreeConserved Q := (isFreeConserved_iff_mem_freeConservedSubalgebra Q).mpr hFree
  exact ⟨hPos, mem_energySubalgebra_of_free_pos_mom_inv Q hFree' hPos hMom⟩

/-- Full equivalence characterizing `\mathbb{C}[E, E_{\mathrm{cm}}]` as the algebra of
free-conserved, momentum-exchange-invariant phase-space polynomials. -/
theorem mem_energySubalgebra_iff_smed {N : ℕ} (Q : PhasePoly N) :
    Q ∈ energySubalgebra N ↔ IsFreeConserved Q ∧ IsMomPermInvariant Q := by
  constructor
  · intro hQ
    have h := smed_conserved_of_mem_energySubalgebra hQ
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hFree, hMom⟩
    exact (theorem_smed Q ((isFreeConserved_iff_mem_freeConservedSubalgebra Q).mp hFree) hMom).2

/-- Equivalent characterization of `\mathbb{C}[E, E_{\mathrm{cm}}]` via `U(1)` invariance and
momentum-exchange invariance. -/
theorem mem_energySubalgebra_iff_u1_momPerm {N : ℕ} (Q : PhasePoly N) :
    Q ∈ energySubalgebra N ↔ IsU1Invariant Q ∧ IsMomPermInvariant Q := by
  rw [mem_energySubalgebra_iff_smed, isFreeConserved_iff_isU1Invariant]

/-! ## 5. Formal power series extension for SMED -/

/-- Action of momentum permutations `S_N^{(p)}` on formal phase-space power series
`\mathbb{C}[[\{x_i\}, \{p_i\}]]`. -/
noncomputable def momPermActionPS {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    PhasePowerSeries N →ₐ[ℂ] PhasePowerSeries N :=
  (MvPowerSeries.renameEquiv ℂ (Equiv.sumCongr (Equiv.refl (Fin N)) σ)).toAlgHom

theorem momPermActionPS_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    momPermActionPS σ =
      (MvPowerSeries.renameEquiv ℂ (Equiv.sumCongr (Equiv.refl (Fin N)) σ)).toAlgHom := by rfl

/-- Invariance of a formal phase-space power series under all momentum permutations `S_N^{(p)}`. -/
def IsMomPermInvariantPS {N : ℕ} (F : PhasePowerSeries N) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), momPermActionPS σ F = F

@[simp]
theorem isMomPermInvariantPS_iff {N : ℕ} (F : PhasePowerSeries N) :
    IsMomPermInvariantPS F ↔ ∀ σ : Equiv.Perm (Fin N), momPermActionPS σ F = F := by rfl

@[simp]
theorem momPermActionPS_X_inl {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    momPermActionPS σ (MvPowerSeries.X (Sum.inl i)) = MvPowerSeries.X (Sum.inl i) := by
  rw [momPermActionPS_def]
  change MvPowerSeries.rename (Equiv.sumCongr (Equiv.refl (Fin N)) σ)
    (MvPowerSeries.X (Sum.inl i)) = MvPowerSeries.X (Sum.inl i)
  simp [MvPowerSeries.rename_X]

@[simp]
theorem momPermActionPS_X_inr {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    momPermActionPS σ (MvPowerSeries.X (Sum.inr i)) = MvPowerSeries.X (Sum.inr (σ i)) := by
  rw [momPermActionPS_def]
  change MvPowerSeries.rename (Equiv.sumCongr (Equiv.refl (Fin N)) σ)
    (MvPowerSeries.X (Sum.inr i)) = MvPowerSeries.X (Sum.inr (σ i))
  simp [MvPowerSeries.rename_X]

private lemma sumCongr_refl_coe {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ⇑(Equiv.sumCongr (Equiv.refl (Fin N)) σ) = Sum.map id σ := by
  ext v
  cases v <;> rfl

/-- `momPermActionPS` restricts to `momPermAction` on polynomials. -/
theorem momPermActionPS_coe {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : PhasePoly N) :
    momPermActionPS σ (Q : PhasePowerSeries N) = (momPermAction σ Q : PhasePowerSeries N) := by
  rw [momPermActionPS_def, momPermAction_def]
  change MvPowerSeries.rename (Equiv.sumCongr (Equiv.refl (Fin N)) σ) (Q : PhasePowerSeries N) = _
  rw [MvPowerSeries.rename_coe, sumCongr_refl_coe]

private lemma degree_equivMapDomain {α β : Type*} (e : α ≃ β) (d : α →₀ ℕ) :
    (d.equivMapDomain e).degree = d.degree := by
  classical
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_eq_weight_one,
    Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp)]

/-- `momPermActionPS` commutes with taking degree-`k` homogeneous components. -/
theorem momPermActionPS_homogeneousComponent {N : ℕ} (σ : Equiv.Perm (Fin N)) (k : ℕ)
    (F : PhasePowerSeries N) :
    momPermActionPS σ (MvPowerSeries.homogeneousComponent k F) =
      MvPowerSeries.homogeneousComponent k (momPermActionPS σ F) := by
  let e : PhaseVar N ≃ PhaseVar N := Equiv.sumCongr (Equiv.refl (Fin N)) σ
  have hact : ∀ G : PhasePowerSeries N, momPermActionPS σ G = MvPowerSeries.rename e G :=
    fun _ => rfl
  rw [hact, hact]
  ext d
  let t : PhaseVar N →₀ ℕ := d.equivMapDomain e.symm
  have hd_eq : d = t.equivMapDomain e := by
    simp [t, ← Finsupp.equivMapDomain_trans]
  have hdeg : t.degree = d.degree := degree_equivMapDomain e.symm d
  rw [hd_eq, MvPowerSeries.coeff_equivMapDomain_rename, MvPowerSeries.coeff_homogeneousComponent,
    MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_equivMapDomain_rename, ← hd_eq,
    hdeg]

/-- Taking the degree-`k` homogeneous polynomial component intertwines `momPermActionPS` and
`momPermAction`. -/
theorem momPermAction_homogeneousComponentPolynomial {N : ℕ} (σ : Equiv.Perm (Fin N)) (k : ℕ)
    (F : PhasePowerSeries N) :
    MvPowerSeries.homogeneousComponentPolynomial k (momPermActionPS σ F) =
      momPermAction σ (MvPowerSeries.homogeneousComponentPolynomial k F) := by
  rw [← MvPolynomial.coe_inj (R := ℂ) (σ := PhaseVar N),
    MvPowerSeries.coe_homogeneousComponentPolynomial, ← momPermActionPS_homogeneousComponent,
    ← MvPowerSeries.coe_homogeneousComponentPolynomial, momPermActionPS_coe]

/-- If a formal power series is momentum-exchange invariant, then each of its homogeneous
polynomial components is momentum-exchange invariant. -/
theorem isMomPermInvariant_homogeneousComponentPolynomial {N : ℕ} {F : PhasePowerSeries N}
    (hMom : IsMomPermInvariantPS F) (k : ℕ) :
    IsMomPermInvariant (MvPowerSeries.homogeneousComponentPolynomial k F) := by
  rw [isMomPermInvariant_iff]
  intro σ
  rw [← momPermAction_homogeneousComponentPolynomial, (isMomPermInvariantPS_iff F).mp hMom σ]

/-- Every homogeneous polynomial component of a free-conserved, momentum-exchange-invariant formal
power series lies in `\mathbb{C}[E, E_{\mathrm{cm}}]`. -/
theorem smed_ps_mem_energySubalgebra {N : ℕ} {F : PhasePowerSeries N}
    (hFree : IsFreeConservedPS F) (hMom : IsMomPermInvariantPS F) (k : ℕ) :
    MvPowerSeries.homogeneousComponentPolynomial k F ∈ energySubalgebra N :=
  (theorem_smed (MvPowerSeries.homogeneousComponentPolynomial k F)
    (isFreeConservedPS_mem_freeConservedSubalgebra hFree k)
    (isMomPermInvariant_homogeneousComponentPolynomial hMom k)).2

/-- Every homogeneous component of a free-conserved, momentum-exchange-invariant formal power
series is the image of a polynomial in `\mathbb{C}[E, E_{\mathrm{cm}}]`. -/
theorem smed_ps_homogeneousComponent_mem_energySubalgebra {N : ℕ} {F : PhasePowerSeries N}
    (hFree : IsFreeConservedPS F) (hMom : IsMomPermInvariantPS F) (k : ℕ) :
    ∃ Q ∈ energySubalgebra N,
      (Q : PhasePowerSeries N) = MvPowerSeries.homogeneousComponent k F :=
  ⟨MvPowerSeries.homogeneousComponentPolynomial k F,
    smed_ps_mem_energySubalgebra hFree hMom k,
    MvPowerSeries.coe_homogeneousComponentPolynomial k F⟩

/-- Formal power series SMED corollary: if a formal power series is conserved under free motion
and invariant under all momentum exchanges, then every homogeneous component polynomial lies in
`\mathbb{C}[E, E_{\mathrm{cm}}]` and every odd-degree homogeneous component vanishes. -/
theorem theorem_smed_ps {N : ℕ} {F : PhasePowerSeries N}
    (hFree : IsFreeConservedPS F) (hMom : IsMomPermInvariantPS F) :
    (∀ k : ℕ, MvPowerSeries.homogeneousComponentPolynomial k F ∈ energySubalgebra N) ∧
      (∀ k : ℕ, Odd k → MvPowerSeries.homogeneousComponent k F = 0) :=
  ⟨fun k => smed_ps_mem_energySubalgebra hFree hMom k,
    fun _ hk => isFreeConservedPS_odd_homogeneousComponent hFree hk⟩

/-- Every homogeneous polynomial component of a free-conserved, momentum-exchange-invariant formal
power series is also position-exchange invariant. -/
theorem smed_ps_isPosPermInvariant {N : ℕ} {F : PhasePowerSeries N}
    (hFree : IsFreeConservedPS F) (hMom : IsMomPermInvariantPS F) (k : ℕ) :
    IsPosPermInvariant (MvPowerSeries.homogeneousComponentPolynomial k F) :=
  (theorem_smed (MvPowerSeries.homogeneousComponentPolynomial k F)
    (isFreeConservedPS_mem_freeConservedSubalgebra hFree k)
    (isMomPermInvariant_homogeneousComponentPolynomial hMom k)).1

/-- Full equivalence characterizing free-conserved, momentum-exchange-invariant formal power series
by membership of all homogeneous polynomial components in `\mathbb{C}[E, E_{\mathrm{cm}}]`. -/
theorem isFreeConservedPS_and_isMomPermInvariantPS_iff {N : ℕ} (F : PhasePowerSeries N) :
    (IsFreeConservedPS F ∧ IsMomPermInvariantPS F) ↔
      ∀ k : ℕ, MvPowerSeries.homogeneousComponentPolynomial k F ∈ energySubalgebra N := by
  refine ⟨fun ⟨hFree, hMom⟩ k => smed_ps_mem_energySubalgebra hFree hMom k, fun hk => ?_⟩
  refine ⟨?_, ?_⟩
  · rw [isFreeConservedPS_iff_forall_mem_freeConservedSubalgebra]
    intro k
    exact (isFreeConserved_iff_mem_freeConservedSubalgebra _).mp
      (smed_conserved_of_mem_energySubalgebra (hk k)).1
  · rw [isMomPermInvariantPS_iff]
    intro σ
    ext d
    have hcomp := congrArg (MvPowerSeries.coeff d)
      (momPermActionPS_homogeneousComponent σ d.degree F)
    rw [← MvPowerSeries.coe_homogeneousComponentPolynomial, momPermActionPS_coe,
      (isMomPermInvariant_iff _).mp (smed_conserved_of_mem_energySubalgebra (hk d.degree)).2.1 σ,
      MvPowerSeries.coe_homogeneousComponentPolynomial] at hcomp
    simpa [MvPowerSeries.coeff_homogeneousComponent] using hcomp.symm

/-- Total energy `E`, viewed as a formal power series, is invariant under all momentum
permutations. -/
theorem isMomPermInvariantPS_totalEnergy {N : ℕ} :
    IsMomPermInvariantPS (totalEnergy N : PhasePowerSeries N) := by
  rw [isMomPermInvariantPS_iff]
  intro σ
  rw [momPermActionPS_coe, (isMomPermInvariant_iff _).mp isMomPermInvariant_totalEnergy σ]

/-- Unconditional `N = 3` non-vacuity witness for `IsMomPermInvariantPS` showing total energy `E`
is nonzero, conserved under free motion, and momentum-exchange invariant as a formal power series,
whereas `p_0` is not. -/
theorem smed_ps_nonvacuity_witness :
    IsFreeConservedPS (totalEnergy 3 : PhasePowerSeries 3) ∧
      IsMomPermInvariantPS (totalEnergy 3 : PhasePowerSeries 3) ∧
      (totalEnergy 3 : PhasePowerSeries 3) ≠ 0 ∧
      ¬ IsMomPermInvariantPS (pVar (N := 3) 0 : PhasePowerSeries 3) := by
  have hnz : (totalEnergy 3 : PhasePowerSeries 3) ≠ 0 := by
    intro h0
    have hpoly : totalEnergy 3 = 0 :=
      MvPolynomial.coe_inj.mp (h0.trans MvPolynomial.coe_zero.symm)
    have heval := congrArg (MvPolynomial.eval (fun _ : PhaseVar 3 => (1 : ℂ))) hpoly
    simp [totalEnergy_def, xVar_def, pVar_def] at heval
  have hnot : ¬ IsMomPermInvariantPS (pVar (N := 3) 0 : PhasePowerSeries 3) := by
    intro hp
    have hswap := (isMomPermInvariantPS_iff _).mp hp (Equiv.swap (0 : Fin 3) 1)
    have hcoeff := congrArg
      (MvPowerSeries.coeff (Finsupp.single (Sum.inr (1 : Fin 3)) 1)) hswap
    rw [pVar_def, MvPolynomial.coe_X, momPermActionPS_X_inr, Equiv.swap_apply_left,
      MvPowerSeries.coeff_X, MvPowerSeries.coeff_X] at hcoeff
    simp [Finsupp.single_eq_single_iff] at hcoeff
  exact ⟨isFreeConservedPS_totalEnergy, isMomPermInvariantPS_totalEnergy, hnz, hnot⟩

end

end Papers.arxiv_2607_18872
