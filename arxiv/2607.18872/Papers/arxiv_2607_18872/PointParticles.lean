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

public import Papers.arxiv_2607_18872.Defs
public import Papers.arxiv_2607_18872.FreeMotion
public import Papers.arxiv_2607_18872.PolarRank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Exhaustive Analytic Conserved Quantities for Point Particles (`arXiv:2607.18872v2`)

Formalizes Section 4 (`\label{sec:a=0}`, `main2_copy_.tex:621-882`) of Singh, Dhar, and Moudgalya
(`arXiv:2607.18872v2`):
1. Lemma 4.1: adjacent label-exchange symmetry for `a_n = a_{n+1} = 0`.
2. Generation of `S_N` by adjacent transpositions and joint permutation invariance for `a = 0`.
3. Theorem 4.2: characterization of `pointParticleSubalgebra N` via injective
   power-sum decomposition and monomial symmetrization.
4. Low-degree conserved examples, polynomial representatives of `I_k` and `J_k`, and maximal
   superintegrability (`2N - 1` independent conserved quantities).
5. Formal power series extension (`collisionSubstZeroPS`, `adjMomSwapPS`) for `a = 0`.
-/

namespace Papers.arxiv_2607_18872

open scoped BigOperators

public section

/-! ## 1. Complex joint permutation action and Lemma 4.1 -/

/-- Joint permutation action of `S_N^{(x,p)}` in complex coordinates:
`(z_i, \bar{z}_i) \mapsto (z_{\sigma(i)}, \bar{z}_{\sigma(i)})`. -/
noncomputable def complexJointPermAction {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ComplexPhasePoly N →ₐ[ℂ] ComplexPhasePoly N :=
  MvPolynomial.rename (Sum.map σ σ)

theorem complexJointPermAction_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    complexJointPermAction σ = MvPolynomial.rename (Sum.map σ σ) := by rfl

@[simp]
theorem complexJointPermAction_zCoord {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    complexJointPermAction σ (zCoord i) = zCoord (σ i) := by
  simp [complexJointPermAction_def, zCoord_def]

@[simp]
theorem complexJointPermAction_zBarCoord {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    complexJointPermAction σ (zBarCoord i) = zBarCoord (σ i) := by
  simp [complexJointPermAction_def, zBarCoord_def]

/-- Conjugation of `jointPermAction` by `toComplexAlgEquiv N`. -/
theorem toComplexAlgEquiv_jointPermAction {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : PhasePoly N) :
    toComplexAlgEquiv N (jointPermAction σ Q) =
      complexJointPermAction σ (toComplexAlgEquiv N Q) := by
  have hcomp :
      ((toComplexAlgEquiv N).toAlgHom.comp (jointPermAction σ)) =
        (complexJointPermAction σ).comp (toComplexAlgEquiv N).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro v
    change toComplexAlgEquiv N (jointPermAction σ (MvPolynomial.X v)) =
      complexJointPermAction σ (toComplexAlgEquiv N (MvPolynomial.X v))
    cases v with
    | inl i =>
      rw [← xVar_def, jointPermAction_xVar, toComplexAlgEquiv_xVar, toComplexAlgEquiv_xVar,
        map_smul, map_add, complexJointPermAction_zCoord, complexJointPermAction_zBarCoord]
    | inr i =>
      rw [← pVar_def, jointPermAction_pVar, toComplexAlgEquiv_pVar, toComplexAlgEquiv_pVar,
        map_smul, map_sub, complexJointPermAction_zCoord, complexJointPermAction_zBarCoord]
  exact DFunLike.congr_fun hcomp Q

/-- `complexJointPermAction σ` preserves balancedness (`IsBalanced`). -/
theorem isBalanced_complexJointPermAction {N : ℕ} (σ : Equiv.Perm (Fin N))
    {P : ComplexPhasePoly N} (hP : IsBalanced P) :
    IsBalanced (complexJointPermAction σ P) := by
  rw [isBalanced_iff_mem_balancedComplexSubalgebra] at hP ⊢
  rw [balancedComplexSubalgebra_def] at hP
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [map_mul, complexJointPermAction_zCoord, complexJointPermAction_zBarCoord,
      balancedComplexSubalgebra_def]
    exact Algebra.subset_adjoin ⟨(σ i, σ j), rfl⟩
  · intro c
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  · intro x y _ _ hx hy
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact Subalgebra.mul_mem _ hx hy

/-- On `x_{n+1} = x_n`, swapping `(x_n, p_n)` and `(x_{n+1}, p_{n+1})` agrees with swapping
momenta `(p_n, p_{n+1})` (`main2_copy_.tex:662`). -/
theorem collisionSubst_zero_jointPermAction_swap {N : ℕ} (n : ℕ) (hn : n + 1 < N)
    (Q : PhasePoly N) :
    collisionSubst n hn 0
        (jointPermAction (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩) Q) =
      adjMomSwap n hn (collisionSubst n hn 0 Q) := by
  let i₀ : Fin N := ⟨n, by omega⟩
  let i₁ : Fin N := ⟨n + 1, hn⟩
  have hne : i₀ ≠ i₁ := fun h => by
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  have hcomp :
      (collisionSubst n hn 0).comp (jointPermAction (Equiv.swap i₀ i₁)) =
        (adjMomSwap n hn).comp (collisionSubst n hn 0) := by
    apply MvPolynomial.algHom_ext
    intro v
    change collisionSubst n hn 0 (jointPermAction (Equiv.swap i₀ i₁) (MvPolynomial.X v)) =
      adjMomSwap n hn (collisionSubst n hn 0 (MvPolynomial.X v))
    cases v with
    | inl i =>
      rw [← xVar_def, jointPermAction_xVar, collisionSubst_xVar, collisionSubst_xVar]
      by_cases hi₀ : i = i₀
      · subst hi₀
        simp [i₀, i₁, hne, Equiv.swap_apply_left]
      · by_cases hi₁ : i = i₁
        · subst hi₁
          simp [i₀, i₁, Equiv.swap_apply_right]
        · simp [i₀, i₁, Equiv.swap_apply_of_ne_of_ne hi₀ hi₁, hi₁]
    | inr i =>
      rw [← pVar_def, jointPermAction_pVar, collisionSubst_pVar, collisionSubst_pVar,
        adjMomSwap_pVar]
  exact DFunLike.congr_fun hcomp Q

private noncomputable def evalInAdjacentPos {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    PhasePoly N →ₐ[ℂ] Polynomial (PhasePoly N) :=
  MvPolynomial.aeval fun v =>
    if v = Sum.inl ⟨n + 1, hn⟩ then Polynomial.X
    else Polynomial.C (collisionSubst n hn 0 (MvPolynomial.X v))

private lemma eval_x0_evalInAdjacentPos {N : ℕ} (n : ℕ) (hn : n + 1 < N) (F : PhasePoly N) :
    Polynomial.eval (xVar ⟨n, by omega⟩) (evalInAdjacentPos n hn F) =
      collisionSubst n hn 0 F := by
  have hcomp :
      (Polynomial.evalRingHom (xVar ⟨n, by omega⟩)).comp (evalInAdjacentPos n hn).toRingHom =
        (collisionSubst n hn 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        IsScalarTower.algebraMap_apply ℂ (PhasePoly N) (Polynomial (PhasePoly N)),
        Polynomial.coe_evalRingHom, ← Polynomial.C_eq_algebraMap, Polynomial.eval_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    · intro v
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_evalRingHom, evalInAdjacentPos, MvPolynomial.aeval_X]
      split_ifs with hv
      · subst hv
        rw [Polynomial.eval_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ← xVar_def, collisionSubst_xVar]
        simp [Complex.ofReal_zero]
      · rw [Polynomial.eval_C]; rfl
  exact RingHom.congr_fun hcomp F

private lemma eval_x1_evalInAdjacentPos {N : ℕ} (n : ℕ) (hn : n + 1 < N) (F : PhasePoly N) :
    Polynomial.eval (xVar ⟨n + 1, hn⟩) (evalInAdjacentPos n hn F) = F := by
  have hcomp :
      (Polynomial.evalRingHom (xVar ⟨n + 1, hn⟩)).comp (evalInAdjacentPos n hn).toRingHom =
        RingHom.id (PhasePoly N) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        IsScalarTower.algebraMap_apply ℂ (PhasePoly N) (Polynomial (PhasePoly N)),
        Polynomial.coe_evalRingHom, ← Polynomial.C_eq_algebraMap, Polynomial.eval_C,
        MvPolynomial.algebraMap_eq, RingHom.id_apply]
    · intro v
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_evalRingHom, RingHom.id_apply, evalInAdjacentPos, MvPolynomial.aeval_X]
      split_ifs with hv
      · subst hv; rw [Polynomial.eval_X, xVar_def]
      · rw [Polynomial.eval_C]
        cases v with
        | inl i =>
          have hne : i ≠ ⟨n + 1, hn⟩ := fun h => hv (congrArg Sum.inl h)
          rw [← xVar_def, collisionSubst_xVar, ite_eq_right_iff.mpr (fun h => absurd h hne)]
        | inr i => rw [← pVar_def, collisionSubst_pVar]
  exact RingHom.congr_fun hcomp F

/-- Polynomial factor theorem on the collision hyperplane `x_{n+1} = x_n`
(`main2_copy_.tex:669`): if `collisionSubst n hn 0 F = 0`, then `x_n - x_{n+1}` divides `F`. -/
theorem dvd_of_collisionSubst_zero_eq_zero {N : ℕ} (n : ℕ) (hn : n + 1 < N)
    {F : PhasePoly N} (hF : collisionSubst n hn 0 F = 0) :
    (xVar ⟨n, by omega⟩ - xVar ⟨n + 1, hn⟩) ∣ F := by
  have hroot : (evalInAdjacentPos n hn F).IsRoot (xVar ⟨n, by omega⟩) := by
    rw [Polynomial.IsRoot, eval_x0_evalInAdjacentPos, hF]
  have hdvd : (Polynomial.X - Polynomial.C (xVar ⟨n, by omega⟩)) ∣
      evalInAdjacentPos n hn F :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  have hdvd' := map_dvd (Polynomial.evalRingHom (xVar ⟨n + 1, hn⟩)) hdvd
  simp only [Polynomial.coe_evalRingHom, eval_x1_evalInAdjacentPos,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hdvd'
  simpa [neg_sub] using hdvd'.neg_left

private lemma deltaDeg_add {N : ℕ} (d₁ d₂ : PhaseVar N →₀ ℕ) :
    deltaDeg (d₁ + d₂) = deltaDeg d₁ + deltaDeg d₂ := by
  simp only [deltaDeg_def, zDeg_def, zBarDeg_def, Finsupp.coe_add, Pi.add_apply,
    Finset.sum_add_distrib, Nat.cast_add]
  ring

private lemma deltaDeg_eq_zero_of_isBalanced {N : ℕ} {P : ComplexPhasePoly N}
    (hP : IsBalanced P) {d : PhaseVar N →₀ ℕ} (hd : d ∈ P.support) :
    deltaDeg d = 0 := by
  rw [deltaDeg_def, (isBalanced_iff P).mp hP d hd, sub_self]

private lemma exists_support_add_of_mem_support_mul {N : ℕ} {P Q : ComplexPhasePoly N}
    {d : PhaseVar N →₀ ℕ} (hd : d ∈ (P * Q).support) :
    ∃ a ∈ P.support, ∃ b ∈ Q.support, a + b = d := by
  classical
  have hne : (P * Q).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨⟨a, b⟩, hab, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_antidiagonal] at hab
  exact ⟨a, MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul),
    b, MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul), hab⟩

private noncomputable def deltaSlice {N : ℕ} (U : ComplexPhasePoly N) (p : ℤ → Prop)
    [DecidablePred p] : ComplexPhasePoly N :=
  ∑ d ∈ U.support with p (deltaDeg d), MvPolynomial.monomial d (U.coeff d)

private lemma deltaSlice_coeff {N : ℕ} (U : ComplexPhasePoly N) (p : ℤ → Prop)
    [DecidablePred p] (d : PhaseVar N →₀ ℕ) :
    (deltaSlice U p).coeff d = if p (deltaDeg d) then U.coeff d else 0 := by
  classical
  simp only [deltaSlice, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_filter, MvPolynomial.mem_support_iff]
  by_cases hp : p (deltaDeg d)
  · rw [ite_eq_left_iff.mpr (fun h => absurd hp h)]
    by_cases hc : U.coeff d = 0
    · simp [hc]
    · simp [hc, hp]
  · simp [hp]

private lemma deltaSlice_split {N : ℕ} (U : ComplexPhasePoly N) (p : ℤ → Prop)
    [DecidablePred p] : U = deltaSlice U p + deltaSlice U (fun t => ¬p t) := by
  classical
  conv_lhs => rw [U.as_sum]
  rw [← Finset.sum_filter_add_sum_filter_not U.support (fun d => p (deltaDeg d))]
  rfl

private lemma balanced_extremal_deltaDeg {N : ℕ} {P Q U : ComplexPhasePoly N}
    (hPne : P ≠ 0) {s t : ℤ} (hP : ∀ d ∈ P.support, deltaDeg d = s)
    {dExt : PhaseVar N →₀ ℕ} (hdExtMem : dExt ∈ U.support) (hdExtEq : deltaDeg dExt = t)
    (hPUrest : ∀ u ∈ U.support, deltaDeg u ≠ t → s + deltaDeg u ≠ s + t)
    (hOther : ∀ b ∈ Q.support, ∀ u ∈ U.support, deltaDeg b + deltaDeg u ≠ s + t)
    (hBal : IsBalanced ((P + Q) * U)) :
    s + t = 0 := by
  classical
  let Ut := deltaSlice U (· = t)
  let UtRest := deltaSlice U (· ≠ t)
  have hUt_ne : Ut ≠ 0 := fun h0 => by
    have hc := congrArg (fun R : ComplexPhasePoly N => R.coeff dExt) h0
    rw [deltaSlice_coeff, ite_eq_left_iff.mpr (fun h => absurd hdExtEq h),
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact (MvPolynomial.mem_support_iff.mp hdExtMem) hc
  obtain ⟨d0, hd0⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hPne hUt_ne)
  obtain ⟨a, ha, u, hu, hau⟩ := exists_support_add_of_mem_support_mul hd0
  have hu_deg : deltaDeg u = t := by
    have huc := MvPolynomial.mem_support_iff.mp hu
    rw [deltaSlice_coeff] at huc
    by_contra hne; exact huc (ite_eq_right_iff.mpr fun h => absurd h hne)
  have hd0_deg : deltaDeg d0 = s + t := by rw [← hau, deltaDeg_add, hP a ha, hu_deg]
  have hd0_QU : d0 ∉ (Q * U).support := fun hmem => by
    obtain ⟨b, hb, u', hu', hbu'⟩ := exists_support_add_of_mem_support_mul hmem
    have hEq : deltaDeg b + deltaDeg u' = s + t := by rw [← hd0_deg, ← hbu', deltaDeg_add]
    exact hOther b hb u' hu' hEq
  have hd0_PUrest : d0 ∉ (P * UtRest).support := fun hmem => by
    obtain ⟨a', ha', u', hu', hau'⟩ := exists_support_add_of_mem_support_mul hmem
    have huc := MvPolynomial.mem_support_iff.mp hu'
    rw [deltaSlice_coeff] at huc
    have hu'ne : deltaDeg u' ≠ t := by
      intro heq; exact huc (ite_eq_right_iff.mpr fun h => absurd heq h)
    have hu'mem : u' ∈ U.support := MvPolynomial.mem_support_iff.mpr (by
      simpa [ite_eq_left_iff.mpr (fun h => absurd hu'ne h)] using huc)
    have hEq : deltaDeg a' + deltaDeg u' = s + t := by
      rw [← hd0_deg, ← hau', deltaDeg_add]
    rw [hP a' ha'] at hEq
    exact hPUrest u' hu'mem hu'ne hEq
  have hd0_mem : d0 ∈ ((P + Q) * U).support := by
    rw [MvPolynomial.mem_support_iff]
    have hdecomp : (P + Q) * U = Q * U + P * Ut + P * UtRest := by
      calc (P + Q) * U = Q * U + P * U := by ring
      _ = Q * U + P * (Ut + UtRest) := by rw [← deltaSlice_split U (· = t)]
      _ = Q * U + P * Ut + P * UtRest := by ring
    change ((P + Q) * U).coeff d0 ≠ 0
    rw [hdecomp]
    have hc1 : (Q * U + P * Ut + P * UtRest).coeff d0 =
        (Q * U).coeff d0 + (P * Ut).coeff d0 + (P * UtRest).coeff d0 := by
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hc1, MvPolynomial.notMem_support_iff.mp hd0_QU,
      MvPolynomial.notMem_support_iff.mp hd0_PUrest, zero_add, add_zero]
    exact MvPolynomial.mem_support_iff.mp hd0
  rw [← hd0_deg]
  exact deltaDeg_eq_zero_of_isBalanced hBal hd0_mem

/-- Extremal `\delta`-degree lemma (`main2_copy_.tex:684-708`): if `A` has pure `\delta`-degree `1`,
`B` has pure `\delta`-degree `-1`, `A ≠ 0`, `B ≠ 0`, and `(A + B) * U` is balanced, then `U = 0`. -/
theorem eq_zero_of_isBalanced_add_mul {N : ℕ} {A B U : ComplexPhasePoly N}
    (hAne : A ≠ 0) (hBne : B ≠ 0)
    (hA : ∀ d ∈ A.support, deltaDeg d = 1)
    (hB : ∀ d ∈ B.support, deltaDeg d = -1)
    (hBal : IsBalanced ((A + B) * U)) : U = 0 := by
  classical
  by_contra hUne
  have hsupp : U.support.Nonempty := MvPolynomial.support_nonempty.mpr hUne
  let tMin : ℤ := U.support.inf' hsupp deltaDeg
  let tMax : ℤ := U.support.sup' hsupp deltaDeg
  obtain ⟨dMin, hdMinMem, hdMinEq⟩ := Finset.exists_mem_eq_inf' hsupp deltaDeg
  obtain ⟨dMax, hdMaxMem, hdMaxEq⟩ := Finset.exists_mem_eq_sup' hsupp deltaDeg
  have htLe : tMin ≤ tMax := by
    have h1 : tMin = deltaDeg dMin := hdMinEq
    have h2 : deltaDeg dMin ≤ tMax := Finset.le_sup' deltaDeg hdMinMem
    exact h1 ▸ h2
  have hMin : -1 + tMin = 0 := by
    refine balanced_extremal_deltaDeg (P := B) (Q := A) (U := U) hBne hB hdMinMem
      hdMinEq.symm (fun u _ hne => by omega) (fun b hb u hu => ?_)
      (by simpa [add_comm] using hBal)
    rw [hA b hb]; have hle : tMin ≤ deltaDeg u := Finset.inf'_le deltaDeg hu; omega
  have hMax : 1 + tMax = 0 := by
    refine balanced_extremal_deltaDeg (P := A) (Q := B) (U := U) hAne hA hdMaxMem
      hdMaxEq.symm (fun u _ hne => by omega) (fun b hb u hu => ?_) hBal
    rw [hB b hb]; have hle : deltaDeg u ≤ tMax := Finset.le_sup' deltaDeg hu; omega
  omega

/-- Lemma 4.1 (`\label{lem:a=0}`, `main2_copy_.tex:636-717`): when `a_n = a_{n+1} = 0`, any
free-conserved polynomial `Q` satisfying the pair `(n, n + 1)` elastic collision condition is
invariant under swapping the indices `n` and `n + 1` in both positions and momenta. -/
theorem lemma_zero_length_adjacent_swap {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N)
    (ha0 : a ⟨n, by omega⟩ = 0) (ha1 : a ⟨n + 1, hn⟩ = 0)
    (Q : PhasePoly N) (hFree : Q ∈ freeConservedSubalgebra N)
    (hColl : IsPairCollisionConserved a n hn Q) :
    jointPermAction (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩) Q = Q := by
  let i₀ : Fin N := ⟨n, by omega⟩
  let i₁ : Fin N := ⟨n + 1, hn⟩
  have hne : i₀ ≠ i₁ := fun h => by
    have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  have hdist : contactDist a n hn = 0 := by
    rw [contactDist_def, ha0, ha1, add_zero, zero_div]
  rw [isPairCollisionConserved_iff, hdist] at hColl
  let g : PhasePoly N := Q - jointPermAction (Equiv.swap i₀ i₁) Q
  have hg_subst : collisionSubst n hn 0 g = 0 := by
    rw [map_sub, collisionSubst_zero_jointPermAction_swap, ← hColl, sub_self]
  obtain ⟨U, hU⟩ := dvd_of_collisionSubst_zero_eq_zero n hn hg_subst
  let Lplus : ComplexPhasePoly N := zCoord i₀ - zCoord i₁
  let Lminus : ComplexPhasePoly N := zBarCoord i₀ - zBarCoord i₁
  have hL : toComplexAlgEquiv N (xVar i₀ - xVar i₁) = (1 / 2 : ℂ) • (Lplus + Lminus) := by
    rw [map_sub, toComplexAlgEquiv_xVar, toComplexAlgEquiv_xVar]
    simp only [Lplus, Lminus]; module
  have hg_bal : IsBalanced (toComplexAlgEquiv N g) := by
    have hQbal := (mem_freeConservedSubalgebra_iff_isBalanced Q).mp hFree
    have hSbal : IsBalanced (toComplexAlgEquiv N (jointPermAction (Equiv.swap i₀ i₁) Q)) := by
      rw [toComplexAlgEquiv_jointPermAction]
      exact isBalanced_complexJointPermAction (Equiv.swap i₀ i₁) hQbal
    rw [isBalanced_iff_mem_balancedComplexSubalgebra, map_sub]
    exact Subalgebra.sub_mem _
      ((isBalanced_iff_mem_balancedComplexSubalgebra _).mp hQbal)
      ((isBalanced_iff_mem_balancedComplexSubalgebra _).mp hSbal)
  have hG_eq : toComplexAlgEquiv N g =
      (Lplus + Lminus) * ((1 / 2 : ℂ) • toComplexAlgEquiv N U) := by
    rw [hU, map_mul, hL, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [hG_eq] at hg_bal
  have hsub_coeff : ∀ (X Y : ComplexPhasePoly N) (d : PhaseVar N →₀ ℕ),
      (X - Y).coeff d = X.coeff d - Y.coeff d := fun X Y d => by
    rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, sub_eq_add_neg]
  have hLplus_ne : Lplus ≠ 0 := fun h0 => by
    have hc := congrArg (fun P : ComplexPhasePoly N => P.coeff (Finsupp.single (Sum.inl i₀) 1)) h0
    rw [hsub_coeff, zCoord_def, zCoord_def, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hne_s : (Finsupp.single (Sum.inl i₁) (1 : ℕ) : PhaseVar N →₀ ℕ) ≠
        Finsupp.single (Sum.inl i₀) 1 := by
      intro h
      have h1 := congrArg (fun f : PhaseVar N →₀ ℕ => f (Sum.inl i₁)) h
      simp [hne.symm] at h1
    simp [hne_s] at hc
  have hLminus_ne : Lminus ≠ 0 := fun h0 => by
    have hc := congrArg (fun P : ComplexPhasePoly N => P.coeff (Finsupp.single (Sum.inr i₀) 1)) h0
    rw [hsub_coeff, zBarCoord_def, zBarCoord_def, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hne_s : (Finsupp.single (Sum.inr i₁) (1 : ℕ) : PhaseVar N →₀ ℕ) ≠
        Finsupp.single (Sum.inr i₀) 1 := by
      intro h
      have h1 := congrArg (fun f : PhaseVar N →₀ ℕ => f (Sum.inr i₁)) h
      simp [hne.symm] at h1
    simp [hne_s] at hc
  have hLplus_deg : ∀ d ∈ Lplus.support, deltaDeg d = 1 := fun d hd => by
    have hcoeff : (zCoord i₀).coeff d - (zCoord i₁).coeff d ≠ 0 := by
      simpa [Lplus, hsub_coeff] using MvPolynomial.mem_support_iff.mp hd
    have hor : (zCoord i₀).coeff d ≠ 0 ∨ (zCoord i₁).coeff d ≠ 0 := by
      by_contra hnot; push Not at hnot; exact hcoeff (by simp [hnot.1, hnot.2])
    rcases hor with h0 | h1
    · rw [zCoord_def, MvPolynomial.coeff_X] at h0
      split_ifs at h0 with heq
      · subst heq; simp [deltaDeg_def, zDeg_def, zBarDeg_def, Finsupp.single_apply]
      · exact absurd rfl h0
    · rw [zCoord_def, MvPolynomial.coeff_X] at h1
      split_ifs at h1 with heq
      · subst heq; simp [deltaDeg_def, zDeg_def, zBarDeg_def, Finsupp.single_apply]
      · exact absurd rfl h1
  have hLminus_deg : ∀ d ∈ Lminus.support, deltaDeg d = -1 := fun d hd => by
    have hcoeff : (zBarCoord i₀).coeff d - (zBarCoord i₁).coeff d ≠ 0 := by
      simpa [Lminus, hsub_coeff] using MvPolynomial.mem_support_iff.mp hd
    have hor : (zBarCoord i₀).coeff d ≠ 0 ∨ (zBarCoord i₁).coeff d ≠ 0 := by
      by_contra hnot; push Not at hnot; exact hcoeff (by simp [hnot.1, hnot.2])
    rcases hor with h0 | h1
    · rw [zBarCoord_def, MvPolynomial.coeff_X] at h0
      split_ifs at h0 with heq
      · subst heq; simp [deltaDeg_def, zDeg_def, zBarDeg_def, Finsupp.single_apply]
      · exact absurd rfl h0
    · rw [zBarCoord_def, MvPolynomial.coeff_X] at h1
      split_ifs at h1 with heq
      · subst heq; simp [deltaDeg_def, zDeg_def, zBarDeg_def, Finsupp.single_apply]
      · exact absurd rfl h1
  have hU'_zero := eq_zero_of_isBalanced_add_mul hLplus_ne hLminus_ne hLplus_deg hLminus_deg hg_bal
  have hU_zero : U = 0 := by
    apply (toComplexAlgEquiv N).injective
    rw [map_zero]
    exact (smul_eq_zero.mp hU'_zero).resolve_left (by norm_num)
  have hg_zero : g = 0 := by rw [hU, hU_zero, mul_zero]
  exact (sub_eq_zero.mp hg_zero).symm

/-! ## 2. Generation of `S_N` by adjacent transpositions -/

private lemma jointPermAction_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (Q : PhasePoly N) :
    jointPermAction (σ * τ) Q = jointPermAction σ (jointPermAction τ Q) := by
  rw [jointPermAction_def, jointPermAction_def, jointPermAction_def]
  have hmap : Sum.map (σ * τ) (σ * τ) = Sum.map σ σ ∘ Sum.map τ τ := by
    ext v; cases v <;> rfl
  rw [hmap, ← MvPolynomial.rename_rename]

private lemma jointPermAction_one {N : ℕ} (Q : PhasePoly N) :
    jointPermAction (1 : Equiv.Perm (Fin N)) Q = Q := by
  rw [jointPermAction_def]
  have hmap : Sum.map (1 : Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N)) = id := by
    ext v; cases v <;> rfl
  rw [hmap, MvPolynomial.rename_id, AlgHom.id_apply]

private lemma swap_eq_conj_of_lt {N : ℕ} {i z j : Fin N} (hiz : i ≠ z) (hzj : z ≠ j)
    (hij : i ≠ j) :
    Equiv.swap i j = Equiv.swap i z * Equiv.swap z j * Equiv.swap i z := by
  ext a; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all

/-- Any polynomial invariant under all adjacent transpositions `(n, n + 1)` is invariant under
the full symmetric group `S_N^{(x,p)}` (`main2_copy_.tex:735`). -/
theorem isJointPermInvariant_of_adj_swaps {N : ℕ} (Q : PhasePoly N)
    (hAdj : ∀ (n : ℕ) (hn : n + 1 < N),
      jointPermAction (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩) Q = Q) :
    IsJointPermInvariant Q := by
  have hswap_le : ∀ d : ℕ, ∀ (i j : Fin N), i.val ≤ j.val → j.val - i.val = d →
      jointPermAction (Equiv.swap i j) Q = Q := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hij hd
      rcases d with _ | _ | k
      · have heq : i = j := Fin.ext (by omega)
        subst heq; rw [Equiv.swap_self]
        exact jointPermAction_one Q
      · have hlt : i.val + 1 < N := by have : j.val < N := j.isLt; omega
        have hi : i = ⟨i.val, i.isLt⟩ := rfl
        have hjval : j.val = i.val + 1 := by omega
        have hj : j = ⟨i.val + 1, hlt⟩ := Fin.ext hjval
        rw [hi, hj]; exact hAdj i.val hlt
      · let z : Fin N := ⟨i.val + 1, by omega⟩
        have hiz : i ≠ z := Fin.ne_of_val_ne (by simp [z])
        have hzj : z ≠ j := Fin.ne_of_val_ne (by simp [z]; omega)
        have hij_ne : i ≠ j := Fin.ne_of_val_ne (by omega)
        rw [swap_eq_conj_of_lt hiz hzj hij_ne, jointPermAction_mul, jointPermAction_mul]
        have h1 : jointPermAction (Equiv.swap i z) Q = Q := by
          have hlt : i.val + 1 < N := by omega
          rw [show i = ⟨i.val, i.isLt⟩ from rfl]; exact hAdj i.val hlt
        have h2 := ih (k + 1) (by omega) z j (by simp [z]; omega) (by simp [z]; omega)
        rw [h1, h2, h1]
  have hswap : ∀ i j : Fin N, jointPermAction (Equiv.swap i j) Q = Q := fun i j => by
    by_cases hle : i.val ≤ j.val
    · exact hswap_le (j.val - i.val) i j hle rfl
    · rw [Equiv.swap_comm]; exact hswap_le (i.val - j.val) j i (by omega) rfl
  rw [isJointPermInvariant_iff]
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact jointPermAction_one Q
  | swap_mul f x y hxy ih => rw [jointPermAction_mul, ih, hswap x y]

/-- For point particles (`a = 0`), every free- and collision-conserved polynomial is invariant
under `S_N^{(x,p)}` (`main2_copy_.tex:721`). -/
theorem lemma_zero_length_joint_perm_inv {N : ℕ} (Q : PhasePoly N)
    (hFree : Q ∈ freeConservedSubalgebra N) (hColl : IsCollisionConserved (fun _ => 0) Q) :
    IsJointPermInvariant Q := by
  rw [isCollisionConserved_iff] at hColl
  exact isJointPermInvariant_of_adj_swaps Q fun n hn =>
    lemma_zero_length_adjacent_swap (fun _ => 0) n hn rfl rfl Q hFree (hColl n hn)

/-! ## 3. Injective power sums and Theorem 4.2 -/

/-- Complex point-particle subalgebra
`\mathbb{C}[\{\prod_\alpha Z_{m_\alpha, n_\alpha} : \sum m_\alpha = \sum n_\alpha\}]`
(`main2_copy_.tex:728`). -/
noncomputable def complexPointParticleSubalgebra (N : ℕ) :
    Subalgebra ℂ (ComplexPhasePoly N) :=
  Algebra.adjoin ℂ
    { P : ComplexPhasePoly N | ∃ L : List (ℕ × ℕ),
      (L.map Prod.fst).sum = (L.map Prod.snd).sum ∧
        P = (L.map (fun p => complexPowerSum p.1 p.2)).prod }

theorem complexPointParticleSubalgebra_def (N : ℕ) :
    complexPointParticleSubalgebra N =
      Algebra.adjoin ℂ
        { P : ComplexPhasePoly N | ∃ L : List (ℕ × ℕ),
          (L.map Prod.fst).sum = (L.map Prod.snd).sum ∧
            P = (L.map (fun p => complexPowerSum p.1 p.2)).prod } := by rfl

@[simp]
theorem toComplexAlgEquiv_phasePowerSum {N : ℕ} (m n : ℕ) :
    toComplexAlgEquiv N (phasePowerSum m n) = complexPowerSum m n := by
  rw [phasePowerSum_def, complexPowerSum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_pow, toComplexAlgEquiv_zVar, toComplexAlgEquiv_zBarVar]

@[simp]
theorem toComplexAlgEquiv_symm_complexPowerSum {N : ℕ} (m n : ℕ) :
    (toComplexAlgEquiv N).symm (complexPowerSum m n) = phasePowerSum m n := by
  apply (toComplexAlgEquiv N).injective
  rw [AlgEquiv.apply_symm_apply, toComplexAlgEquiv_phasePowerSum]

/-- Membership in `pointParticleSubalgebra N` corresponds to membership in
`complexPointParticleSubalgebra N` under `toComplexAlgEquiv N`. -/
theorem mem_pointParticleSubalgebra_iff_toComplex {N : ℕ} (Q : PhasePoly N) :
    Q ∈ pointParticleSubalgebra N ↔
      toComplexAlgEquiv N Q ∈ complexPointParticleSubalgebra N := by
  constructor
  · intro hQ
    rw [pointParticleSubalgebra_def] at hQ
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨L, hsum, rfl⟩
      rw [map_list_prod, List.map_map]
      have hmap : List.map (fun p : ℕ × ℕ =>
          toComplexAlgEquiv N (phasePowerSum (N := N) p.1 p.2)) L =
          List.map (fun p : ℕ × ℕ => complexPowerSum (N := N) p.1 p.2) L :=
        List.map_congr_left fun p _ => toComplexAlgEquiv_phasePowerSum p.1 p.2
      change (List.map (fun p : ℕ × ℕ =>
        toComplexAlgEquiv N (phasePowerSum (N := N) p.1 p.2)) L).prod ∈ _
      rw [hmap, complexPointParticleSubalgebra_def]
      exact Algebra.subset_adjoin ⟨L, hsum, rfl⟩
    · intro c; rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ c
    · intro _ _ _ _ hx hy; rw [map_add]; exact Subalgebra.add_mem _ hx hy
    · intro _ _ _ _ hx hy; rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  · intro hP
    have hsymm : ∀ P ∈ complexPointParticleSubalgebra N,
        (toComplexAlgEquiv N).symm P ∈ pointParticleSubalgebra N := by
      intro P hPm
      rw [complexPointParticleSubalgebra_def] at hPm
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hPm
      · rintro _ ⟨L, hsum, rfl⟩
        rw [map_list_prod, List.map_map]
        have hmap : List.map (fun p : ℕ × ℕ =>
            (toComplexAlgEquiv N).symm (complexPowerSum (N := N) p.1 p.2)) L =
            List.map (fun p : ℕ × ℕ => phasePowerSum (N := N) p.1 p.2) L :=
          List.map_congr_left fun p _ => toComplexAlgEquiv_symm_complexPowerSum p.1 p.2
        change (List.map (fun p : ℕ × ℕ =>
          (toComplexAlgEquiv N).symm (complexPowerSum (N := N) p.1 p.2)) L).prod ∈ _
        rw [hmap, pointParticleSubalgebra_def]
        exact Algebra.subset_adjoin ⟨L, hsum, rfl⟩
      · intro c; rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ c
      · intro _ _ _ _ hx hy; rw [map_add]; exact Subalgebra.add_mem _ hx hy
      · intro _ _ _ _ hx hy; rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
    simpa using hsymm (toComplexAlgEquiv N Q) hP

/-- Injective power sum over distinct particle indices for exponent pairs `L : List (ℕ × ℕ)`. -/
noncomputable def injPowerSum (N : ℕ) (L : List (ℕ × ℕ)) : ComplexPhasePoly N :=
  ∑ f ∈ (Finset.univ : Finset (Fin L.length → Fin N)).filter Function.Injective,
    ∏ α : Fin L.length, zCoord (f α) ^ (L.get α).1 * zBarCoord (f α) ^ (L.get α).2

private noncomputable def powerSumProd (N : ℕ) (L : List (ℕ × ℕ)) : ComplexPhasePoly N :=
  (L.map (fun p => complexPowerSum p.1 p.2)).prod

private noncomputable def spanOfBidegreeSums (N a b : ℕ) :
    Submodule ℂ (ComplexPhasePoly N) :=
  Submodule.span ℂ
    { P : ComplexPhasePoly N | ∃ M : List (ℕ × ℕ),
      (M.map Prod.fst).sum = a ∧ (M.map Prod.snd).sum = b ∧ P = powerSumProd N M }

private lemma complexPowerSum_mul_mem_spanOfBidegreeSums {N m n a b : ℕ}
    {P : ComplexPhasePoly N} (hP : P ∈ spanOfBidegreeSums N a b) :
    complexPowerSum m n * P ∈ spanOfBidegreeSums N (m + a) (n + b) := by
  let mulLin : ComplexPhasePoly N →ₗ[ℂ] ComplexPhasePoly N :=
    LinearMap.mulLeft ℂ (complexPowerSum m n)
  change mulLin P ∈ spanOfBidegreeSums N (m + a) (n + b)
  rw [spanOfBidegreeSums] at hP
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨M, ha, hb, rfl⟩
    apply Submodule.subset_span
    exact ⟨(m, n) :: M, by simp [ha], by simp [hb],
      by simp [mulLin, powerSumProd, List.map_cons, List.prod_cons]⟩
  · simp
  · intro _ _ _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c _ _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

private lemma injPowerSum_nil (N : ℕ) : injPowerSum N ([] : List (ℕ × ℕ)) = 1 := by
  classical
  rw [injPowerSum]
  have huniv : (Finset.univ : Finset (Fin ([] : List (ℕ × ℕ)).length → Fin N)).filter
      Function.Injective = Finset.univ := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro α; exact Fin.elim0 α
  rw [huniv]; simp

private lemma complexPowerSum_mul_injPowerSum {N : ℕ} (m n : ℕ) (L : List (ℕ × ℕ)) :
    complexPowerSum m n * injPowerSum N L =
      injPowerSum N ((m, n) :: L) +
        ∑ β : Fin L.length,
          injPowerSum N (L.set β ((L.get β).1 + m, (L.get β).2 + n)) := by
  classical
  let term : (Fin L.length → Fin N) → ComplexPhasePoly N := fun f =>
    ∏ α : Fin L.length, zCoord (f α) ^ (L.get α).1 * zBarCoord (f α) ^ (L.get α).2
  have hL_eq : injPowerSum N L =
      ∑ f ∈ (Finset.univ : Finset (Fin L.length → Fin N)).filter Function.Injective, term f := rfl
  rw [hL_eq, complexPowerSum_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsplit : ∀ f : Fin L.length → Fin N, Function.Injective f →
      (∑ j : Fin N, (zCoord j ^ m * zBarCoord j ^ n) * term f) =
        (∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range f),
          (zCoord j ^ m * zBarCoord j ^ n) * term f) +
        (∑ β : Fin L.length, (zCoord (f β) ^ m * zBarCoord (f β) ^ n) * term f) := by
    intro f hf
    have hdisj : Disjoint (Finset.univ.filter (fun j => j ∉ Set.range f))
        (Finset.univ.image f) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_filter] at hj1; rcases Finset.mem_image.mp hj2 with ⟨β, _, rfl⟩
      exact hj1.2 ⟨β, rfl⟩
    have hunion : Finset.univ.filter (fun j => j ∉ Set.range f) ∪ Finset.univ.image f =
        Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Set.mem_range, iff_true]; tauto
    calc ∑ j : Fin N, (zCoord j ^ m * zBarCoord j ^ n) * term f
        = ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range f) ∪ Finset.univ.image f,
            (zCoord j ^ m * zBarCoord j ^ n) * term f := by rw [hunion]
      _ = (∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range f),
            (zCoord j ^ m * zBarCoord j ^ n) * term f) +
          ∑ j ∈ Finset.univ.image f, (zCoord j ^ m * zBarCoord j ^ n) * term f :=
          Finset.sum_union hdisj
      _ = _ := by rw [Finset.sum_image (fun a _ b _ hab => hf hab)]
  have hsum_eq :
      (∑ f ∈ (Finset.univ : Finset (Fin L.length → Fin N)).filter Function.Injective,
        ∑ j : Fin N, (zCoord j ^ m * zBarCoord j ^ n) * term f) =
      (∑ f ∈ (Finset.univ : Finset (Fin L.length → Fin N)).filter Function.Injective,
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range f),
          (zCoord j ^ m * zBarCoord j ^ n) * term f) +
      (∑ f ∈ (Finset.univ : Finset (Fin L.length → Fin N)).filter Function.Injective,
        ∑ β : Fin L.length, (zCoord (f β) ^ m * zBarCoord (f β) ^ n) * term f) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f hf => hsplit f (Finset.mem_filter.mp hf).2
  rw [hsum_eq]
  congr 1
  · have hsig :
        (∑ f ∈ (Finset.univ : Finset (Fin L.length → Fin N)).filter Function.Injective,
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range f),
            (zCoord j ^ m * zBarCoord j ^ n) * term f) =
        ∑ p ∈ ((Finset.univ : Finset (Fin L.length → Fin N)).filter Function.Injective).sigma
            (fun f => Finset.univ.filter (fun j => j ∉ Set.range f)),
          (zCoord p.2 ^ m * zBarCoord p.2 ^ n) * term p.1 :=
      Finset.sum_sigma' _ _ _
    rw [hsig, injPowerSum]
    have hlen_succ : ((m, n) :: L).length = L.length + 1 := List.length_cons
    refine Finset.sum_bij (fun p _ => Fin.cons p.2 p.1 ∘ Fin.cast hlen_succ) ?_ ?_ ?_ ?_
    · intro ⟨f, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hinj : Function.Injective (Fin.cons j f) := by
        refine Fin.cases ?_ ?_
        · refine Fin.cases (fun _ => rfl) (fun β h => absurd ⟨β, h.symm⟩ hp.2)
        · intro α; refine Fin.cases (fun h => absurd ⟨α, h⟩ hp.2) (fun β h => ?_)
          exact congrArg Fin.succ (hp.1 h)
      intro α₁ α₂ hα; exact Fin.ext (by simpa using congrArg Fin.val (hinj hα))
    · intro ⟨f₁, j₁⟩ _ ⟨f₂, j₂⟩ _ h
      have h0' : j₁ = j₂ := by simpa using congrFun h (Fin.cast hlen_succ.symm 0)
      subst h0'
      have hf : f₁ = f₂ := funext fun α => by
        simpa using congrFun h (Fin.cast hlen_succ.symm α.succ)
      subst hf; rfl
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      let f : Fin L.length → Fin N := fun α => g (Fin.cast hlen_succ.symm α.succ)
      let j : Fin N := g (Fin.cast hlen_succ.symm 0)
      refine ⟨⟨f, j⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun α₁ α₂ hα => Fin.ext (by simpa using congrArg Fin.val (hg hα)), ?_⟩
        rintro ⟨α, hα⟩; have hv := congrArg Fin.val (hg hα); simp at hv
      · funext α
        have hcases : ∀ β : Fin (L.length + 1),
            (Fin.cons j f : Fin (L.length + 1) → Fin N) β = g (Fin.cast hlen_succ.symm β) := by
          intro β
          refine Fin.cases rfl (fun γ => rfl) β
        have hcast : Fin.cast hlen_succ.symm (Fin.cast hlen_succ α) = α := Fin.ext rfl
        rw [Function.comp_apply, hcases (Fin.cast hlen_succ α), hcast]
    · intro ⟨f, j⟩ _
      simp only [term]
      have hprod :
          (∏ α : Fin ((m, n) :: L).length,
            zCoord ((Fin.cons j f ∘ Fin.cast hlen_succ) α) ^ (((m, n) :: L).get α).1 *
            zBarCoord ((Fin.cons j f ∘ Fin.cast hlen_succ) α) ^ (((m, n) :: L).get α).2) =
          ∏ α : Fin (L.length + 1),
            zCoord ((Fin.cons j f : Fin (L.length + 1) → Fin N) α) ^
              (((m, n) :: L).get (Fin.cast hlen_succ.symm α)).1 *
            zBarCoord ((Fin.cons j f : Fin (L.length + 1) → Fin N) α) ^
              (((m, n) :: L).get (Fin.cast hlen_succ.symm α)).2 := by
        refine Finset.prod_bij (fun α _ => Fin.cast hlen_succ α)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun α _ => ⟨Fin.cast hlen_succ.symm α, Finset.mem_univ _, by ext; simp⟩)
          (fun α _ => ?_)
        have hcast : Fin.cast hlen_succ.symm (Fin.cast hlen_succ α) = α := by ext; simp
        simp only [Function.comp_apply, hcast]
      rw [hprod, Fin.prod_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [injPowerSum]
    have hlen : (L.set β ((L.get β).1 + m, (L.get β).2 + n)).length = L.length := List.length_set
    refine Finset.sum_bij (fun f _ => f ∘ Fin.cast hlen) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      intro α₁ α₂ hα; exact Fin.ext (by simpa using congrArg Fin.val (hf hα))
    · intro f₁ _ f₂ _ h; funext α; simpa using congrFun h (Fin.cast hlen.symm α)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨g ∘ Fin.cast hlen.symm, ?_, funext fun α => by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro α₁ α₂ hα; exact Fin.ext (by simpa using congrArg Fin.val (hg hα))
    · intro f _
      simp only [term]
      have hprod_rhs :
          (∏ α : Fin (L.set β ((L.get β).1 + m, (L.get β).2 + n)).length,
            zCoord ((f ∘ Fin.cast hlen) α) ^
              ((L.set β ((L.get β).1 + m, (L.get β).2 + n)).get α).1 *
            zBarCoord ((f ∘ Fin.cast hlen) α) ^
              ((L.set β ((L.get β).1 + m, (L.get β).2 + n)).get α).2) =
          ∏ α : Fin L.length,
            zCoord (f α) ^
              ((L.set β ((L.get β).1 + m, (L.get β).2 + n)).get (Fin.cast hlen.symm α)).1 *
            zBarCoord (f α) ^
              ((L.set β ((L.get β).1 + m, (L.get β).2 + n)).get (Fin.cast hlen.symm α)).2 :=
        Finset.prod_bij (fun α _ => Fin.cast hlen α)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun α _ => ⟨Fin.cast hlen.symm α, Finset.mem_univ _, by ext; simp⟩)
          (fun α _ => by
            dsimp only [Function.comp_apply]
            have hcast : Fin.cast hlen.symm (Fin.cast hlen α) = α := Fin.ext rfl
            rw [hcast])
      rw [hprod_rhs, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β)]
      have hget_same :
          (L.set β ((L.get β).1 + m, (L.get β).2 + n)).get (Fin.cast hlen.symm β) =
            ((L.get β).1 + m, (L.get β).2 + n) := by
        simp [List.get_eq_getElem, List.getElem_set_self]
      rw [hget_same, pow_add, pow_add]
      have hrest :
          (∏ α ∈ Finset.univ.erase β, zCoord (f α) ^ (L.get α).1 * zBarCoord (f α) ^ (L.get α).2) =
          ∏ α ∈ Finset.univ.erase β,
            zCoord (f α) ^
              ((L.set β ((L.get β).1 + m, (L.get β).2 + n)).get (Fin.cast hlen.symm α)).1 *
            zBarCoord (f α) ^
              ((L.set β ((L.get β).1 + m, (L.get β).2 + n)).get (Fin.cast hlen.symm α)).2 := by
        refine Finset.prod_congr rfl fun α hα => ?_
        have hne : (α : ℕ) ≠ β := fun h => (Finset.mem_erase.mp hα).1 (Fin.ext h)
        simp [List.get_eq_getElem, List.getElem_set_ne hne.symm]
      rw [hrest]; ring

private lemma list_sum_map_set (L : List (ℕ × ℕ)) (β : Fin L.length) (m n : ℕ) (f : ℕ × ℕ → ℕ)
    (hstep : f ((L.get β).1 + m, (L.get β).2 + n) = f (L.get β) + f (m, n)) :
    ((L.set β ((L.get β).1 + m, (L.get β).2 + n)).map f).sum =
      f (m, n) + (L.map f).sum := by
  have hsum : ∀ (K : List (ℕ × ℕ)) (k : ℕ) (hk : k < K.length),
      f (K[k].1 + m, K[k].2 + n) = f (K[k]) + f (m, n) →
      ((K.set k (K[k].1 + m, K[k].2 + n)).map f).sum = f (m, n) + (K.map f).sum := by
    intro K
    induction K with
    | nil => intro k hk; simp at hk
    | cons hd tl ih =>
      intro k hk hst
      cases k with
      | zero => simp [List.set_cons_zero] at hst ⊢; omega
      | succ k' =>
        simp only [List.length_cons] at hk
        simp only [List.set_cons_succ, List.getElem_cons_succ, List.map_cons,
          List.sum_cons] at hst ⊢
        rw [ih k' (by omega) hst]; omega
  simpa [List.get_eq_getElem] using hsum L β.val β.isLt hstep

private lemma injPowerSum_mem_spanOfBidegreeSums {N : ℕ} :
    ∀ (k : ℕ) (L : List (ℕ × ℕ)), L.length = k →
      injPowerSum N L ∈ spanOfBidegreeSums N (L.map Prod.fst).sum (L.map Prod.snd).sum
  | 0, L, hlen => by
    have hnil : L = [] := List.length_eq_zero_iff.mp hlen
    subst hnil; rw [injPowerSum_nil]
    exact Submodule.subset_span ⟨[], by simp, by simp, by simp [powerSumProd]⟩
  | k + 1, L, hlen => by
    cases L with
    | nil => simp at hlen
    | cons p L' =>
      rcases p with ⟨m, n⟩
      simp only [List.length_cons, Nat.succ_inj] at hlen
      have hrec := injPowerSum_mem_spanOfBidegreeSums (N := N) k L' hlen
      have hcomb : injPowerSum N ((m, n) :: L') =
          complexPowerSum m n * injPowerSum N L' -
            ∑ β : Fin L'.length,
              injPowerSum N (L'.set β ((L'.get β).1 + m, (L'.get β).2 + n)) :=
        eq_sub_of_add_eq (complexPowerSum_mul_injPowerSum (N := N) m n L').symm
      rw [hcomb, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      refine Submodule.sub_mem _ (complexPowerSum_mul_mem_spanOfBidegreeSums hrec) ?_
      refine Submodule.sum_mem _ fun β _ => ?_
      have hmem := injPowerSum_mem_spanOfBidegreeSums (N := N) k
        (L'.set β ((L'.get β).1 + m, (L'.get β).2 + n)) (by simp [hlen])
      rwa [list_sum_map_set L' β m n Prod.fst rfl,
        list_sum_map_set L' β m n Prod.snd rfl] at hmem

/-- Every balanced injective power sum belongs to `complexPointParticleSubalgebra N`. -/
theorem injPowerSum_mem_complexPointParticleSubalgebra {N : ℕ} (L : List (ℕ × ℕ))
    (hbal : (L.map Prod.fst).sum = (L.map Prod.snd).sum) :
    injPowerSum N L ∈ complexPointParticleSubalgebra N := by
  have hmem := injPowerSum_mem_spanOfBidegreeSums (N := N) L.length L rfl
  rw [hbal, spanOfBidegreeSums] at hmem
  have hle : Submodule.span ℂ
      { P : ComplexPhasePoly N | ∃ M : List (ℕ × ℕ),
        (M.map Prod.fst).sum = (L.map Prod.snd).sum ∧
        (M.map Prod.snd).sum = (L.map Prod.snd).sum ∧
        P = powerSumProd N M } ≤
      Subalgebra.toSubmodule (complexPointParticleSubalgebra N) := by
    rw [Submodule.span_le]
    rintro P ⟨M, hm1, hm2, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule, complexPointParticleSubalgebra_def]
    exact Algebra.subset_adjoin ⟨M, hm1.trans hm2.symm, rfl⟩
  exact hle hmem

private lemma perm_fiber_card {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k)
    (e : Fin k ≃ S) (f : Fin k → Fin N) (hfinj : Function.Injective f) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => (fun α => σ (e α).1) = f)).card =
      (N - k).factorial := by
  classical
  let T : Finset (Fin N) := Finset.univ.image f
  have hTcard : T.card = k := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  let toT : Fin k → T := fun α => ⟨f α, Finset.mem_image_of_mem f (Finset.mem_univ α)⟩
  have htoT_bij : Function.Bijective toT := by
    refine ⟨fun a b h => hfinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨α, rfl⟩
  let hequivS : S ≃ T := e.symm.trans (Equiv.ofBijective toT htoT_bij)
  have hScard_compl : Fintype.card { a : Fin N // a ∉ S } = N - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, show Fintype.card S = k from by simp [hS]]
  have hTcard_compl : Fintype.card { a : Fin N // a ∉ T } = N - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, show Fintype.card T = k from by simp [hTcard]]
  let gCompl : { a : Fin N // a ∉ S } ≃ { a : Fin N // a ∉ T } :=
    Fintype.equivOfCardEq (hScard_compl.trans hTcard_compl.symm)
  let σ₀ : Equiv.Perm (Fin N) := (Equiv.sumCompl (· ∈ S)).symm.trans
    ((Equiv.sumCongr hequivS gCompl).trans (Equiv.sumCompl (· ∈ T)))
  have hσ₀_mem : (fun α => σ₀ (e α).1) = f := funext fun α => by
    have h1 : σ₀ (e α).1 = (hequivS (e α)).1 := by
      simp [σ₀, Equiv.sumCompl_symm_apply_of_pos (e α).2]
    have h2 : (hequivS (e α)).1 = f α := by simp [hequivS, toT]
    rw [h1, h2]
  let stabEquiv : { τ : Equiv.Perm (Fin N) // ∀ a, ¬(a ∉ S) → τ a = a } ≃
      Equiv.Perm { a : Fin N // a ∉ S } :=
    (Equiv.Perm.subtypeEquivSubtypePerm (· ∉ S)).symm
  let fiberEquiv : { σ : Equiv.Perm (Fin N) // (fun α => σ (e α).1) = f } ≃
      { τ : Equiv.Perm (Fin N) // ∀ a, ¬(a ∉ S) → τ a = a } :=
    { toFun := fun σ => ⟨σ₀⁻¹ * σ.1, fun j hj => by
        obtain ⟨α', hα'⟩ := e.surjective ⟨j, not_not.mp hj⟩
        have hj' : j = (e α').1 := (congrArg Subtype.val hα').symm
        rw [hj', Equiv.Perm.mul_apply, congrFun σ.2 α', ← congrFun hσ₀_mem α']
        exact σ₀.left_inv (e α').1⟩
      invFun := fun τ => ⟨σ₀ * τ.1, funext fun α => by
        have hfix : τ.1 (e α).1 = (e α).1 := τ.2 (e α).1 (not_not.mpr (e α).2)
        rw [Equiv.Perm.mul_apply, hfix, congrFun hσ₀_mem α]⟩
      left_inv := fun σ => Subtype.ext (by simp)
      right_inv := fun τ => Subtype.ext (by simp) }
  rw [show (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => (fun α => σ (e α).1) = f)).card =
      Fintype.card { σ : Equiv.Perm (Fin N) // (fun α => σ (e α).1) = f } from
      (Fintype.card_subtype _).symm,
    Fintype.card_congr (fiberEquiv.trans stabEquiv), Fintype.card_perm, hScard_compl]

private lemma complex_monomial_symm_eq_injPowerSum {N : ℕ} (d : PhaseVar N →₀ ℕ)
    (hbal : zDeg d = zBarDeg d) :
    ∃ L : List (ℕ × ℕ),
      (L.map Prod.fst).sum = (L.map Prod.snd).sum ∧
      ∃ c : ℕ, 0 < c ∧
        (∑ σ : Equiv.Perm (Fin N), complexJointPermAction σ (MvPolynomial.monomial d (1 : ℂ))) =
          (c : ℂ) • injPowerSum N L := by
  classical
  let S : Finset (Fin N) :=
    Finset.univ.filter (fun j => d (Sum.inl j) ≠ 0 ∨ d (Sum.inr j) ≠ 0)
  let k : ℕ := S.card
  let e : Fin k ≃ S := S.equivFin.symm
  let L : List (ℕ × ℕ) :=
    List.ofFn fun α : Fin k => (d (Sum.inl (e α).1), d (Sum.inr (e α).1))
  have hLlen : L.length = k := by simp [L]
  have hfst : (L.map Prod.fst).sum = zDeg d := by
    simp only [L, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    rw [Equiv.sum_comp e (fun j : S => d (Sum.inl j.1)),
      Finset.sum_coe_sort S (fun j => d (Sum.inl j)),
      zDeg_def, ← Finset.sum_subset (Finset.subset_univ S)]
    intro j _ hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hj; exact hj.1
  have hsnd : (L.map Prod.snd).sum = zBarDeg d := by
    simp only [L, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    rw [Equiv.sum_comp e (fun j : S => d (Sum.inr j.1)),
      Finset.sum_coe_sort S (fun j => d (Sum.inr j)),
      zBarDeg_def, ← Finset.sum_subset (Finset.subset_univ S)]
    intro j _ hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hj; exact hj.2
  have hmon : MvPolynomial.monomial d (1 : ℂ) =
      ∏ α : Fin k, zCoord (e α).1 ^ (L.get (Fin.cast hLlen.symm α)).1 *
        zBarCoord (e α).1 ^ (L.get (Fin.cast hLlen.symm α)).2 := by
    have hprod : MvPolynomial.monomial d (1 : ℂ) =
        ∏ j : Fin N, zCoord j ^ d (Sum.inl j) * zBarCoord j ^ d (Sum.inr j) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
        Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      simp only [zCoord_def, zBarCoord_def]
    rw [hprod, ← Finset.prod_subset (Finset.subset_univ S)]
    · rw [← Finset.prod_coe_sort S
          (fun j => zCoord j ^ d (Sum.inl j) * zBarCoord j ^ d (Sum.inr j)),
        ← Equiv.prod_comp e]
      refine Finset.prod_congr rfl fun α _ => ?_
      simp [L, List.get_eq_getElem]
    · intro j _ hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hj
      rw [hj.1, hj.2, pow_zero, pow_zero, mul_one]
  refine ⟨L, by rw [hfst, hsnd, hbal], (N - k).factorial, Nat.factorial_pos _, ?_⟩
  have hperm_apply : ∀ σ : Equiv.Perm (Fin N),
      complexJointPermAction σ (MvPolynomial.monomial d (1 : ℂ)) =
        ∏ α : Fin L.length, zCoord (σ (e (Fin.cast hLlen α)).1) ^ (L.get α).1 *
          zBarCoord (σ (e (Fin.cast hLlen α)).1) ^ (L.get α).2 := fun σ => by
    rw [hmon, map_prod]
    refine Finset.prod_bij (fun α _ => Fin.cast hLlen.symm α)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun α _ => ⟨Fin.cast hLlen α, Finset.mem_univ _, by ext; simp⟩)
      (fun α _ => by
        rw [map_mul, map_pow, map_pow, complexJointPermAction_zCoord,
          complexJointPermAction_zBarCoord,
          show Fin.cast hLlen (Fin.cast hLlen.symm α) = α from Fin.ext rfl])
  simp_rw [hperm_apply]
  let Φ : Equiv.Perm (Fin N) → (Fin L.length → Fin N) := fun σ α => σ (e (Fin.cast hLlen α)).1
  have hΦ_inj : ∀ σ : Equiv.Perm (Fin N),
      Φ σ ∈ (Finset.univ : Finset (Fin L.length → Fin N)).filter Function.Injective := fun σ => by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun α₁ α₂ h =>
      Fin.ext (by simpa using congrArg Fin.val (e.injective (Subtype.ext (σ.injective h))))⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin L.length → Fin N)).filter Function.Injective)
    (g := Φ) (fun σ _ => hΦ_inj σ)
    (fun σ => ∏ α : Fin L.length,
      zCoord (σ (e (Fin.cast hLlen α)).1) ^ (L.get α).1 *
      zBarCoord (σ (e (Fin.cast hLlen α)).1) ^ (L.get α).2)
  rw [← hfib, injPowerSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
  have hterm :
      (∑ σ ∈ Finset.univ.filter (fun σ => Φ σ = f),
        ∏ α : Fin L.length, zCoord (σ (e (Fin.cast hLlen α)).1) ^ (L.get α).1 *
          zBarCoord (σ (e (Fin.cast hLlen α)).1) ^ (L.get α).2) =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => Φ σ = f)).card •
        ∏ α : Fin L.length, zCoord (f α) ^ (L.get α).1 * zBarCoord (f α) ^ (L.get α).2 := by
    have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ => Φ σ = f),
        (∏ α : Fin L.length, zCoord (σ (e (Fin.cast hLlen α)).1) ^ (L.get α).1 *
          zBarCoord (σ (e (Fin.cast hLlen α)).1) ^ (L.get α).2) =
        ∏ α : Fin L.length, zCoord (f α) ^ (L.get α).1 * zBarCoord (f α) ^ (L.get α).2 := by
      intro σ hσ; refine Finset.prod_congr rfl fun α _ => ?_
      have hfa : σ (e (Fin.cast hLlen α)).1 = f α := congrFun (Finset.mem_filter.mp hσ).2 α
      rw [hfa]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const]
  rw [hterm, Nat.cast_smul_eq_nsmul]
  congr 1
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => Φ σ = f) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
        (fun α => σ (e α).1) = f ∘ Fin.cast hLlen.symm) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => funext fun α => congrFun h (Fin.cast hLlen.symm α),
      fun h => funext fun α => by simpa [Φ] using congrFun h (Fin.cast hLlen α)⟩
  rw [hfilt]
  exact perm_fiber_card S rfl e (f ∘ Fin.cast hLlen.symm) fun α₁ α₂ h =>
    Fin.ext (by simpa using congrArg Fin.val (hfinj h))

/-- Theorem 4.2 (`\label{thm:a=0}`, `main2_copy_.tex:725-773`): any free-conserved polynomial
satisfying point-particle collision conservation (`a = 0`) belongs to
`pointParticleSubalgebra N`. -/
theorem theorem_point_particles {N : ℕ} (Q : PhasePoly N)
    (hFree : Q ∈ freeConservedSubalgebra N) (hColl : IsCollisionConserved (fun _ => 0) Q) :
    Q ∈ pointParticleSubalgebra N := by
  classical
  have hInv : IsJointPermInvariant Q := lemma_zero_length_joint_perm_inv Q hFree hColl
  have hBal : IsBalanced (toComplexAlgEquiv N Q) :=
    (mem_freeConservedSubalgebra_iff_isBalanced Q).mp hFree
  have hNfact : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have havg : toComplexAlgEquiv N Q =
      (1 / (N.factorial : ℂ)) • ∑ σ : Equiv.Perm (Fin N),
        complexJointPermAction σ (toComplexAlgEquiv N Q) := by
    have hsum : (∑ σ : Equiv.Perm (Fin N), complexJointPermAction σ (toComplexAlgEquiv N Q)) =
        (N.factorial : ℂ) • toComplexAlgEquiv N Q := by
      have hterm : ∀ σ : Equiv.Perm (Fin N),
          complexJointPermAction σ (toComplexAlgEquiv N Q) = toComplexAlgEquiv N Q := fun σ => by
        rw [← toComplexAlgEquiv_jointPermAction, (isJointPermInvariant_iff Q).mp hInv σ]
      rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_smul, one_div, inv_mul_cancel₀ hNfact, one_smul]
  have hsum_expand :
      (∑ σ : Equiv.Perm (Fin N), complexJointPermAction σ (toComplexAlgEquiv N Q)) =
      ∑ d ∈ (toComplexAlgEquiv N Q).support,
        ((toComplexAlgEquiv N Q).coeff d) •
          ∑ σ : Equiv.Perm (Fin N), complexJointPermAction σ (MvPolynomial.monomial d (1 : ℂ)) := by
    have hstep : ∀ σ : Equiv.Perm (Fin N),
        complexJointPermAction σ (toComplexAlgEquiv N Q) =
          ∑ d ∈ (toComplexAlgEquiv N Q).support, ((toComplexAlgEquiv N Q).coeff d) •
            complexJointPermAction σ (MvPolynomial.monomial d (1 : ℂ)) := fun σ => by
      conv_lhs => rw [(toComplexAlgEquiv N Q).as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_one ((toComplexAlgEquiv N Q).coeff d), ← smul_eq_mul,
        ← MvPolynomial.smul_monomial, map_smul, smul_eq_mul, mul_one]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => by rw [← Finset.smul_sum]
  rw [mem_pointParticleSubalgebra_iff_toComplex, havg, hsum_expand]
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun d hd => Subalgebra.smul_mem _ ?_ _) _
  obtain ⟨L, hLbal, c, _, hsymm⟩ := complex_monomial_symm_eq_injPowerSum d
    ((isBalanced_iff _).mp hBal d hd)
  rw [hsymm]
  exact Subalgebra.smul_mem _ (injPowerSum_mem_complexPointParticleSubalgebra L hLbal) _

/-- Any polynomial in `pointParticleSubalgebra N` is invariant under `S_N^{(x,p)}`. -/
theorem isJointPermInvariant_of_mem_pointParticleSubalgebra {N : ℕ} {Q : PhasePoly N}
    (hQ : Q ∈ pointParticleSubalgebra N) : IsJointPermInvariant Q := by
  rw [isJointPermInvariant_iff]
  intro σ
  rw [pointParticleSubalgebra_def] at hQ
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨L, _, rfl⟩
    rw [map_list_prod]
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    change jointPermAction σ (phasePowerSum p.1 p.2) = phasePowerSum p.1 p.2
    rw [phasePowerSum_def, map_sum]
    have hterm : ∀ j : Fin N,
        jointPermAction σ (zVar j ^ p.1 * zBarVar j ^ p.2) =
          zVar (σ j) ^ p.1 * zBarVar (σ j) ^ p.2 := fun j => by
      rw [map_mul, map_pow, map_pow, zVar_def, zBarVar_def, map_add, map_sub,
        jointPermAction_xVar, Algebra.smul_def, map_mul, AlgHom.commutes,
        jointPermAction_pVar, ← Algebra.smul_def, ← zVar_def, ← zBarVar_def]
    simp_rw [hterm]
    exact Equiv.sum_comp σ (fun j => zVar j ^ p.1 * zBarVar j ^ p.2)
  · intro c; exact AlgHom.commutes _ c
  · intro _ _ _ _ hx hy; rw [map_add, hx, hy]
  · intro _ _ _ _ hx hy; rw [map_mul, hx, hy]

/-- Every `S_N^{(x,p)}`-invariant polynomial satisfies point-particle collision conservation
(`a = 0`). -/
theorem isCollisionConserved_zero_of_isJointPermInvariant {N : ℕ} {Q : PhasePoly N}
    (hInv : IsJointPermInvariant Q) : IsCollisionConserved (fun _ => 0) Q := by
  rw [isCollisionConserved_iff]
  intro n hn
  rw [isPairCollisionConserved_iff, contactDist_def, zero_add, zero_div,
    ← collisionSubst_zero_jointPermAction_swap n hn,
    (isJointPermInvariant_iff Q).mp hInv (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩)]

private lemma deltaDeg_complexPowerSum {N : ℕ} (m n : ℕ) {d : PhaseVar N →₀ ℕ}
    (hd : d ∈ (complexPowerSum (N := N) m n).support) :
    deltaDeg d = (m : ℤ) - (n : ℤ) := by
  classical
  rw [complexPowerSum_def] at hd
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨j, _, hdj⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_support_add_of_mem_support_mul hdj
  rw [zCoord_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial] at ha
  rw [zBarCoord_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial] at hb
  have ha' : a = Finsupp.single (Sum.inl j) m := by simpa using ha
  have hb' : b = Finsupp.single (Sum.inr j) n := by simpa using hb
  subst ha' hb'
  rw [deltaDeg_add]
  simp [deltaDeg_def, zDeg_def, zBarDeg_def, Finsupp.single_apply]
  ring

private lemma deltaDeg_prod_complexPowerSum {N : ℕ} (L : List (ℕ × ℕ)) {d : PhaseVar N →₀ ℕ}
    (hd : d ∈ (L.map (fun p => complexPowerSum (N := N) p.1 p.2)).prod.support) :
    deltaDeg d = ((L.map Prod.fst).sum : ℤ) - ((L.map Prod.snd).sum : ℤ) := by
  induction L generalizing d with
  | nil =>
    simp only [List.map_nil, List.prod_nil, MvPolynomial.support_one, Finset.mem_singleton] at hd
    subst hd; simp [deltaDeg_def, zDeg_def, zBarDeg_def]
  | cons p tl ih =>
    simp only [List.map_cons, List.prod_cons] at hd ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_support_add_of_mem_support_mul hd
    rw [deltaDeg_add, deltaDeg_complexPowerSum p.1 p.2 ha, ih hb, List.sum_cons, List.sum_cons]
    push_cast; ring

/-- Any polynomial in `pointParticleSubalgebra N` is conserved under free motion. -/
theorem isFreeConserved_of_mem_pointParticleSubalgebra {N : ℕ} {Q : PhasePoly N}
    (hQ : Q ∈ pointParticleSubalgebra N) : IsFreeConserved Q := by
  rw [isFreeConserved_iff_mem_freeConservedSubalgebra, mem_freeConservedSubalgebra_iff_isBalanced,
    isBalanced_iff_mem_balancedComplexSubalgebra]
  rw [mem_pointParticleSubalgebra_iff_toComplex, complexPointParticleSubalgebra_def] at hQ
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨L, hsum, rfl⟩
    have hprod_bal : IsBalanced ((L.map (fun p => complexPowerSum (N := N) p.1 p.2)).prod) := by
      rw [isBalanced_iff]
      intro d hd
      have hdz := deltaDeg_prod_complexPowerSum L hd
      rw [hsum, sub_self, deltaDeg_def, sub_eq_zero] at hdz
      exact Int.natCast_inj.mp hdz
    exact (isBalanced_iff_mem_balancedComplexSubalgebra _).mp hprod_bal
  · intro c; rw [MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ c
  · intro _ _ _ _ hx hy; exact Subalgebra.add_mem _ hx hy
  · intro _ _ _ _ hx hy; exact Subalgebra.mul_mem _ hx hy

/-- Full iff characterization of the point-particle conserved subalgebra (`\label{thm:a=0}`,
`main2_copy_.tex:725-773`). -/
theorem mem_pointParticleSubalgebra_iff {N : ℕ} (Q : PhasePoly N) :
    Q ∈ pointParticleSubalgebra N ↔
      IsFreeConserved Q ∧ IsCollisionConserved (fun _ => 0) Q := by
  constructor
  · intro hQ
    exact ⟨isFreeConserved_of_mem_pointParticleSubalgebra hQ,
      isCollisionConserved_zero_of_isJointPermInvariant
        (isJointPermInvariant_of_mem_pointParticleSubalgebra hQ)⟩
  · rintro ⟨hFree, hColl⟩
    exact theorem_point_particles Q ((isFreeConserved_iff_mem_freeConservedSubalgebra Q).mp hFree)
      hColl

/-! ## 4. Low-degree examples, `I_k, J_k`, and superintegrability -/

/-- `Z_{1,1} = E` (`main2_copy_.tex:783`). -/
theorem phasePowerSum_one_one (N : ℕ) : phasePowerSum 1 1 = totalEnergy N := by
  rw [phasePowerSum_def, totalEnergy_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_one, pow_one, zVar_def, zBarVar_def]
  calc (xVar j + Complex.I • pVar j) * (xVar j - Complex.I • pVar j)
      = xVar j ^ 2 - (Complex.I • pVar j) ^ 2 := by ring
    _ = xVar j ^ 2 + pVar j ^ 2 := by
        rw [smul_pow, Complex.I_sq, neg_one_smul, sub_neg_eq_add]

/-- `Z_{1,0} Z_{0,1} = E_{\mathrm{cm}}` (`main2_copy_.tex:784`). -/
theorem phasePowerSum_one_zero_mul (N : ℕ) :
    phasePowerSum 1 0 * phasePowerSum 0 1 = comEnergy N := by
  rw [phasePowerSum_def, phasePowerSum_def, comEnergy_def]
  simp only [pow_one, pow_zero, mul_one, one_mul, zVar_def, zBarVar_def, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum]
  calc ((∑ i : Fin N, xVar i) + Complex.I • ∑ i : Fin N, pVar i) *
        ((∑ i : Fin N, xVar i) - Complex.I • ∑ i : Fin N, pVar i)
      = (∑ i : Fin N, xVar i) ^ 2 - (Complex.I • ∑ i : Fin N, pVar i) ^ 2 := by ring
    _ = (∑ i : Fin N, xVar i) ^ 2 + (∑ i : Fin N, pVar i) ^ 2 := by
        rw [smul_pow, Complex.I_sq, neg_one_smul, sub_neg_eq_add]

/-- Each diagonal symmetric power sum `Z_{k,k}` belongs to `pointParticleSubalgebra N`. -/
theorem phasePowerSum_mem_pointParticleSubalgebra_diag {N : ℕ} (k : ℕ) :
    phasePowerSum (N := N) k k ∈ pointParticleSubalgebra N := by
  rw [pointParticleSubalgebra_def]
  exact Algebra.subset_adjoin ⟨[(k, k)], by simp, by simp⟩

/-- Each `Z_{k,k}` is conserved under free motion. -/
theorem isFreeConserved_phasePowerSum_diag {N : ℕ} (k : ℕ) :
    IsFreeConserved (phasePowerSum (N := N) k k) :=
  ((mem_pointParticleSubalgebra_iff _).mp (phasePowerSum_mem_pointParticleSubalgebra_diag k)).1

/-- Each `Z_{k,k}` is conserved under point-particle collisions (`a = 0`). -/
theorem isCollisionConserved_zero_phasePowerSum_diag {N : ℕ} (k : ℕ) :
    IsCollisionConserved (fun _ => 0) (phasePowerSum (N := N) k k) :=
  ((mem_pointParticleSubalgebra_iff _).mp (phasePowerSum_mem_pointParticleSubalgebra_diag k)).2

/-- Low-degree conserved examples `Z_{2,2}`, `Z_{2,0} Z_{0,2}`, `Z_{2,1} Z_{0,1}`
(`main2_copy_.tex:786-787`). -/
theorem phasePowerSum_two_two_conserved (N : ℕ) :
    IsFreeConserved (phasePowerSum (N := N) 2 2) ∧
      IsCollisionConserved (fun _ => 0) (phasePowerSum (N := N) 2 2) :=
  (mem_pointParticleSubalgebra_iff _).mp (phasePowerSum_mem_pointParticleSubalgebra_diag 2)

theorem phasePowerSum_two_zero_mul_conserved (N : ℕ) :
    IsFreeConserved (phasePowerSum (N := N) 2 0 * phasePowerSum (N := N) 0 2) ∧
      IsCollisionConserved (fun _ => 0)
        (phasePowerSum (N := N) 2 0 * phasePowerSum (N := N) 0 2) := by
  rw [← mem_pointParticleSubalgebra_iff, pointParticleSubalgebra_def]
  exact Algebra.subset_adjoin ⟨[(2, 0), (0, 2)], by simp, by simp⟩

theorem phasePowerSum_two_one_mul_conserved (N : ℕ) :
    IsFreeConserved (phasePowerSum (N := N) 2 1 * phasePowerSum (N := N) 0 1) ∧
      IsCollisionConserved (fun _ => 0)
        (phasePowerSum (N := N) 2 1 * phasePowerSum (N := N) 0 1) := by
  rw [← mem_pointParticleSubalgebra_iff, pointParticleSubalgebra_def]
  exact Algebra.subset_adjoin ⟨[(2, 1), (0, 1)], by simp, by simp⟩

/-- Polynomial representative in `PhasePoly N` of the angular conserved quantity
`J_k = \mathrm{Im}(Z_{k+1,k} Z_{0,1})` (`main2_copy_.tex:803-805`). -/
noncomputable def pointParticleJPoly {N : ℕ} (k : ℕ) : PhasePoly N :=
  (-Complex.I / 2 : ℂ) •
    (phasePowerSum (k + 1) k * phasePowerSum 0 1 - phasePowerSum k (k + 1) * phasePowerSum 1 0)

theorem pointParticleJPoly_def {N : ℕ} (k : ℕ) :
    pointParticleJPoly (N := N) k =
      (-Complex.I / 2 : ℂ) •
        (phasePowerSum (k + 1) k * phasePowerSum 0 1 -
          phasePowerSum k (k + 1) * phasePowerSum 1 0) := by rfl

/-- Each `pointParticleJPoly k` belongs to `pointParticleSubalgebra N`. -/
theorem pointParticleJPoly_mem_pointParticleSubalgebra {N : ℕ} (k : ℕ) :
    pointParticleJPoly (N := N) k ∈ pointParticleSubalgebra N := by
  rw [pointParticleJPoly_def]
  refine Subalgebra.smul_mem _ (Subalgebra.sub_mem _ ?_ ?_) _
  · rw [pointParticleSubalgebra_def]
    exact Algebra.subset_adjoin ⟨[(k + 1, k), (0, 1)], by simp, by simp⟩
  · rw [pointParticleSubalgebra_def]
    exact Algebra.subset_adjoin ⟨[(k, k + 1), (1, 0)], by simp, by simp⟩

/-- Each `pointParticleJPoly k` is conserved under free motion and point-particle collisions. -/
theorem pointParticleJPoly_conserved {N : ℕ} (k : ℕ) :
    IsFreeConserved (pointParticleJPoly (N := N) k) ∧
      IsCollisionConserved (fun _ => 0) (pointParticleJPoly (N := N) k) :=
  (mem_pointParticleSubalgebra_iff _).mp (pointParticleJPoly_mem_pointParticleSubalgebra k)

private lemma polarEval_phasePowerSum_step_conj {N : ℕ} (r θ : Fin N → ℝ) (k : ℕ) :
    polarEval r θ (phasePowerSum k (k + 1)) =
      ∑ j : Fin N, (r j : ℂ) ^ (2 * k + 1) * Complex.exp (-Complex.I * θ j) := by
  rw [phasePowerSum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_pow, polarEval_zVar, polarEval_zBarVar, pow_succ, mul_pow, mul_pow]
  have hexp : Complex.exp (Complex.I * (θ j : ℂ)) ^ k *
      Complex.exp (-Complex.I * (θ j : ℂ)) ^ k = 1 := by
    rw [← mul_pow, ← Complex.exp_add,
      show Complex.I * (θ j : ℂ) + -Complex.I * (θ j : ℂ) = 0 from by ring,
      Complex.exp_zero, one_pow]
  have hpow : (r j : ℂ) ^ (2 * k + 1) = (r j : ℂ) ^ k * (r j : ℂ) ^ k * (r j : ℂ) := by
    rw [pow_succ, two_mul, pow_add]
  calc (r j : ℂ) ^ k * Complex.exp (Complex.I * (θ j : ℂ)) ^ k *
        ((r j : ℂ) ^ k * Complex.exp (-Complex.I * (θ j : ℂ)) ^ k *
          ((r j : ℂ) * Complex.exp (-Complex.I * (θ j : ℂ))))
      = ((r j : ℂ) ^ k * (r j : ℂ) ^ k * (r j : ℂ) * Complex.exp (-Complex.I * (θ j : ℂ))) *
          (Complex.exp (Complex.I * (θ j : ℂ)) ^ k *
            Complex.exp (-Complex.I * (θ j : ℂ)) ^ k) := by ring
    _ = (r j : ℂ) ^ (2 * k + 1) * Complex.exp (-Complex.I * (θ j : ℂ)) := by
        rw [hexp, mul_one, ← hpow]

/-- Polar-coordinate evaluation of `pointParticleJPoly k` equals `(polarJ k r θ : ℂ)`. -/
theorem polarEval_pointParticleJPoly {N : ℕ} (r θ : Fin N → ℝ) (k : ℕ) :
    polarEval r θ (pointParticleJPoly k) = (polarJ k r θ : ℂ) := by
  have h1 : polarEval r θ (phasePowerSum (k + 1) k * phasePowerSum 0 1) =
      ∑ i : Fin N, ∑ j : Fin N, ((r i ^ (2 * k + 1) * r j : ℝ) : ℂ) *
        Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, polarEval_phasePowerSum_step, polarEval_phasePowerSum_zero_one, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hexp : Complex.exp (Complex.I * (θ i : ℂ)) * Complex.exp (-Complex.I * (θ j : ℂ)) =
        Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show (r i : ℂ) ^ (2 * k + 1) * Complex.exp (Complex.I * (θ i : ℂ)) *
        ((r j : ℂ) * Complex.exp (-Complex.I * (θ j : ℂ))) =
        ((r i ^ (2 * k + 1) * r j : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (θ i : ℂ)) * Complex.exp (-Complex.I * (θ j : ℂ))) by
      push_cast; ring, hexp]
  have h3 : polarEval r θ (phasePowerSum 1 0) =
      ∑ j : Fin N, (r j : ℂ) * Complex.exp (Complex.I * θ j) := by
    rw [phasePowerSum_def, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [polarEval_zVar]
  have h23 : polarEval r θ (phasePowerSum k (k + 1) * phasePowerSum 1 0) =
      ∑ i : Fin N, ∑ j : Fin N, ((r i ^ (2 * k + 1) * r j : ℝ) : ℂ) *
        Complex.exp (-(((θ i - θ j : ℝ) : ℂ) * Complex.I)) := by
    rw [map_mul, polarEval_phasePowerSum_step_conj, h3, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hexp : Complex.exp (-Complex.I * (θ i : ℂ)) * Complex.exp (Complex.I * (θ j : ℂ)) =
        Complex.exp (-(((θ i - θ j : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show (r i : ℂ) ^ (2 * k + 1) * Complex.exp (-Complex.I * (θ i : ℂ)) *
        ((r j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) =
        ((r i ^ (2 * k + 1) * r j : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (θ i : ℂ)) * Complex.exp (Complex.I * (θ j : ℂ))) by
      push_cast; ring, hexp]
  rw [pointParticleJPoly_def, map_smul, map_sub, h1, h23, ← Finset.sum_sub_distrib,
    Finset.smul_sum, polarJ_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.smul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, smul_eq_mul]
  have hsin : Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-(((θ i - θ j : ℝ) : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin (θ i - θ j) : ℂ) := by
    rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hI : (-Complex.I / 2 : ℂ) * (2 * Complex.I) = 1 := by
    linear_combination (-1 : ℂ) * Complex.I_sq
  rw [hsin, show (-Complex.I / 2 : ℂ) * (((r i ^ (2 * k + 1) * r j : ℝ) : ℂ) *
      (2 * Complex.I * (Real.sin (θ i - θ j) : ℂ))) =
      ((-Complex.I / 2 : ℂ) * (2 * Complex.I)) *
        ((r i ^ (2 * k + 1) * r j * Real.sin (θ i - θ j) : ℝ) : ℂ) by push_cast; ring,
    hI, one_mul]

/-- Maximal superintegrability of the `N` point-particle system (`main2_copy_.tex:796-881`):
the `2N - 1` polynomials `I_k = Z_{k,k}` (`1 ≤ k ≤ N`) and `J_k` (`1 ≤ k ≤ N - 1`) belong to
`pointParticleSubalgebra N`, evaluate in polar coordinates to `polarI` and `polarJ`, and have a
polar Jacobian of full rank `2N - 1` at generic positive distinct radii. -/
theorem pointParticle_superintegrability {N : ℕ} (hN : 0 < N) :
    (∀ k : Fin N, phasePowerSum (N := N) (k.val + 1) (k.val + 1) ∈ pointParticleSubalgebra N) ∧
    (∀ k : Fin (N - 1), pointParticleJPoly (N := N) (k.val + 1) ∈ pointParticleSubalgebra N) ∧
    (∀ (r θ : Fin N → ℝ) (k : Fin N),
      polarEval r θ (phasePowerSum (k.val + 1) (k.val + 1)) = (polarI (k.val + 1) r : ℂ)) ∧
    (∀ (r θ : Fin N → ℝ) (k : Fin (N - 1)),
      polarEval r θ (pointParticleJPoly (k.val + 1)) = (polarJ (k.val + 1) r θ : ℂ)) ∧
    (∃ r θ : Fin N → ℝ, (∀ j, 0 < r j) ∧ (polarJacobian r θ).rank = 2 * N - 1) :=
  ⟨fun k => phasePowerSum_mem_pointParticleSubalgebra_diag (k.val + 1),
   fun k => pointParticleJPoly_mem_pointParticleSubalgebra (k.val + 1),
   fun r θ k => polarEval_phasePowerSum_diag r θ (k.val + 1),
   fun r θ k => polarEval_pointParticleJPoly r θ (k.val + 1),
   exists_polarJacobian_full_rank hN⟩

/-! ## 5. Formal power series extension for `a = 0` (`main2_copy_.tex:496-502`) -/

private def collisionSubstZeroVar (N n : ℕ) (hn : n + 1 < N) (v : PhaseVar N) : PhaseVar N :=
  if v = Sum.inl ⟨n + 1, hn⟩ then Sum.inl ⟨n, by omega⟩ else v

/-- Zero-distance collision-surface substitution `\mathcal{X}_n^{(0)}` on formal power series. -/
noncomputable def collisionSubstZeroPS {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    PhasePowerSeries N →ₐ[ℂ] PhasePowerSeries N :=
  MvPowerSeries.rename (collisionSubstZeroVar N n hn)

/-- Adjacent momentum swap `\mathcal{P}_n` on formal power series. -/
noncomputable def adjMomSwapPS {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    PhasePowerSeries N →ₐ[ℂ] PhasePowerSeries N :=
  MvPowerSeries.rename (Sum.map id (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩))

/-- Pairwise elastic collision conservation for `a = 0` on formal power series. -/
def IsPairCollisionConservedZeroPS {N : ℕ} (n : ℕ) (hn : n + 1 < N)
    (F : PhasePowerSeries N) : Prop :=
  collisionSubstZeroPS n hn F = adjMomSwapPS n hn (collisionSubstZeroPS n hn F)

/-- Full elastic collision conservation for `a = 0` on formal power series. -/
def IsCollisionConservedZeroPS {N : ℕ} (F : PhasePowerSeries N) : Prop :=
  ∀ (n : ℕ) (hn : n + 1 < N), IsPairCollisionConservedZeroPS n hn F

theorem collisionSubstZeroPS_coe {N : ℕ} (n : ℕ) (hn : n + 1 < N) (P : PhasePoly N) :
    collisionSubstZeroPS n hn (P : PhasePowerSeries N) =
      (collisionSubst n hn 0 P : PhasePowerSeries N) := by
  rw [collisionSubstZeroPS, MvPowerSeries.rename_coe]
  congr 1
  have hhom :
      MvPolynomial.rename (collisionSubstZeroVar N n hn) = collisionSubst n hn 0 := by
    apply MvPolynomial.algHom_ext
    intro v
    change MvPolynomial.rename (collisionSubstZeroVar N n hn) (MvPolynomial.X v) =
      collisionSubst n hn 0 (MvPolynomial.X v)
    rw [MvPolynomial.rename_X]
    cases v with
    | inl i =>
      rw [← xVar_def, collisionSubst_xVar]
      by_cases hi : i = ⟨n + 1, hn⟩
      · subst hi; simp [collisionSubstZeroVar, xVar_def, Complex.ofReal_zero]
      · simp [collisionSubstZeroVar, hi, xVar_def]
    | inr i =>
      rw [← pVar_def, collisionSubst_pVar]
      simp [collisionSubstZeroVar, pVar_def]
  exact DFunLike.congr_fun hhom P

theorem adjMomSwapPS_coe {N : ℕ} (n : ℕ) (hn : n + 1 < N) (P : PhasePoly N) :
    adjMomSwapPS n hn (P : PhasePowerSeries N) =
      (adjMomSwap n hn P : PhasePowerSeries N) := by
  rw [adjMomSwapPS, MvPowerSeries.rename_coe, adjMomSwap_def]

private lemma rename_homogeneousComponent_ps {σ τ R : Type*} [CommSemiring R] [Finite σ]
    (f : σ → τ) (k : ℕ) (F : MvPowerSeries σ R) :
    MvPowerSeries.rename f (MvPowerSeries.homogeneousComponent k F) =
      MvPowerSeries.homogeneousComponent k (MvPowerSeries.rename f F) := by
  classical
  ext d
  rw [MvPowerSeries.coeff_rename, MvPowerSeries.coeff_homogeneousComponent]
  split_ifs with hd
  · rw [MvPowerSeries.coeff_rename]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPowerSeries.coeff_homogeneousComponent]
    have hpre : Finsupp.mapDomain f e = d := (Set.Finite.mem_toFinset _).mp he
    have hdeg : e.degree = d.degree := by rw [← hpre, Finsupp.degree_mapDomain]
    rw [ite_eq_left_iff.mpr fun h => absurd (hdeg.trans hd) h]
  · refine Finset.sum_eq_zero fun e he => ?_
    rw [MvPowerSeries.coeff_homogeneousComponent]
    have hpre : Finsupp.mapDomain f e = d := (Set.Finite.mem_toFinset _).mp he
    have hdeg : e.degree = d.degree := by rw [← hpre, Finsupp.degree_mapDomain]
    exact ite_eq_right_iff.mpr fun h => absurd (hdeg.symm.trans h) hd

theorem collisionSubstZeroPS_homogeneousComponent {N : ℕ} (n : ℕ) (hn : n + 1 < N)
    (k : ℕ) (F : PhasePowerSeries N) :
    collisionSubstZeroPS n hn (MvPowerSeries.homogeneousComponent k F) =
      MvPowerSeries.homogeneousComponent k (collisionSubstZeroPS n hn F) :=
  rename_homogeneousComponent_ps (collisionSubstZeroVar N n hn) k F

theorem adjMomSwapPS_homogeneousComponent {N : ℕ} (n : ℕ) (hn : n + 1 < N)
    (k : ℕ) (F : PhasePowerSeries N) :
    adjMomSwapPS n hn (MvPowerSeries.homogeneousComponent k F) =
      MvPowerSeries.homogeneousComponent k (adjMomSwapPS n hn F) := by
  rw [adjMomSwapPS]
  exact rename_homogeneousComponent_ps (Sum.map id (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩)) k F

private lemma eq_of_homogeneousComponent_eq' {σ R : Type*} [CommSemiring R]
    {F G : MvPowerSeries σ R}
    (h : ∀ k, MvPowerSeries.homogeneousComponent k F = MvPowerSeries.homogeneousComponent k G) :
    F = G := by
  ext d
  have hd := congrArg (MvPowerSeries.coeff d) (h d.degree)
  simpa [MvPowerSeries.coeff_homogeneousComponent] using hd

/-- If a formal power series `F` is conserved under free motion and point-particle collisions
(`a = 0`), then every homogeneous component polynomial of `F` lies in
`pointParticleSubalgebra N` (`main2_copy_.tex:496-502`). -/
theorem pointParticlePS_homogeneousComponent_mem_pointParticleSubalgebra {N : ℕ}
    {F : PhasePowerSeries N} (hFree : IsFreeConservedPS F)
    (hColl : IsCollisionConservedZeroPS F) (k : ℕ) :
    MvPowerSeries.homogeneousComponentPolynomial k F ∈ pointParticleSubalgebra N := by
  rw [mem_pointParticleSubalgebra_iff]
  refine ⟨(isFreeConserved_iff_mem_freeConservedSubalgebra _).mpr
      (isFreeConservedPS_mem_freeConservedSubalgebra hFree k), ?_⟩
  rw [isCollisionConserved_iff]
  intro n hn
  rw [isPairCollisionConserved_iff, contactDist_def, zero_add, zero_div,
    ← MvPolynomial.coe_inj (R := ℂ) (σ := PhaseVar N), ← collisionSubstZeroPS_coe,
    ← adjMomSwapPS_coe, ← collisionSubstZeroPS_coe,
    MvPowerSeries.coe_homogeneousComponentPolynomial,
    collisionSubstZeroPS_homogeneousComponent,
    adjMomSwapPS_homogeneousComponent]
  exact congrArg (MvPowerSeries.homogeneousComponent k) (hColl n hn)

/-- Equivalence between formal power series conservation for `a = 0` and membership of all
homogeneous components in `pointParticleSubalgebra N`. -/
theorem pointParticlePS_iff_forall_mem_pointParticleSubalgebra {N : ℕ}
    (F : PhasePowerSeries N) :
    (IsFreeConservedPS F ∧ IsCollisionConservedZeroPS F) ↔
      ∀ k : ℕ, MvPowerSeries.homogeneousComponentPolynomial k F ∈ pointParticleSubalgebra N := by
  refine ⟨fun ⟨hFree, hColl⟩ k =>
    pointParticlePS_homogeneousComponent_mem_pointParticleSubalgebra hFree hColl k, fun hk => ?_⟩
  refine ⟨?_, fun n hn => ?_⟩
  · rw [isFreeConservedPS_iff_forall_mem_freeConservedSubalgebra]
    exact fun k => (isFreeConserved_iff_mem_freeConservedSubalgebra _).mp
      ((mem_pointParticleSubalgebra_iff _).mp (hk k)).1
  · rw [IsPairCollisionConservedZeroPS]
    refine eq_of_homogeneousComponent_eq' fun k => ?_
    have hcomp := (isCollisionConserved_iff (fun _ => 0) _).mp
      ((mem_pointParticleSubalgebra_iff _).mp (hk k)).2 n hn
    rw [isPairCollisionConserved_iff, contactDist_def, zero_add, zero_div] at hcomp
    calc (MvPowerSeries.homogeneousComponent k) ((collisionSubstZeroPS n hn) F)
        = (collisionSubstZeroPS n hn) (MvPowerSeries.homogeneousComponent k F) :=
          (collisionSubstZeroPS_homogeneousComponent n hn k F).symm
      _ = ((collisionSubst n hn 0) (MvPowerSeries.homogeneousComponentPolynomial k F) :
            PhasePowerSeries N) := by
          rw [← MvPowerSeries.coe_homogeneousComponentPolynomial, collisionSubstZeroPS_coe]
      _ = ((adjMomSwap n hn) ((collisionSubst n hn 0)
            (MvPowerSeries.homogeneousComponentPolynomial k F)) : PhasePowerSeries N) := by
          conv_lhs => rw [hcomp]
      _ = (adjMomSwapPS n hn)
            ((collisionSubstZeroPS n hn) (MvPowerSeries.homogeneousComponent k F)) := by
          rw [← adjMomSwapPS_coe, ← collisionSubstZeroPS_coe,
            MvPowerSeries.coe_homogeneousComponentPolynomial]
      _ = (MvPowerSeries.homogeneousComponent k)
            ((adjMomSwapPS n hn) ((collisionSubstZeroPS n hn) F)) := by
          rw [collisionSubstZeroPS_homogeneousComponent, adjMomSwapPS_homogeneousComponent]

/-- Each `Z_{k,k}` is collision-conserved at `a = 0` as a formal power series. -/
theorem isCollisionConservedZeroPS_phasePowerSum_diag {N : ℕ} (k : ℕ) :
    IsCollisionConservedZeroPS (phasePowerSum (N := N) k k : PhasePowerSeries N) := fun n hn => by
  rw [IsPairCollisionConservedZeroPS, collisionSubstZeroPS_coe, adjMomSwapPS_coe]
  exact congrArg (MvPolynomial.coeToMvPowerSeries.ringHom (R := ℂ) (σ := PhaseVar N)) <| by
    simpa [contactDist_def] using
      (isCollisionConserved_iff _ _).mp (isCollisionConserved_zero_phasePowerSum_diag k) n hn

/-- Non-vacuity witness: `Z_{2,2}` (`N = 3`) is a nonzero free- and `a = 0`-conserved series. -/
theorem pointParticle_ps_nonvacuity_witness :
    IsFreeConservedPS (phasePowerSum (N := 3) 2 2 : PhasePowerSeries 3) ∧
      IsCollisionConservedZeroPS (phasePowerSum (N := 3) 2 2 : PhasePowerSeries 3) ∧
      (phasePowerSum (N := 3) 2 2 : PhasePowerSeries 3) ≠ 0 := by
  refine ⟨by rw [isFreeConservedPS_iff, freeTimeDerivPS_coe,
    (isFreeConserved_iff _).mp (phasePowerSum_two_two_conserved 3).1, MvPolynomial.coe_zero],
    isCollisionConservedZeroPS_phasePowerSum_diag 2, fun h0 => ?_⟩
  have he := congrArg (MvPolynomial.eval fun v => if v = Sum.inl 0 then 1 else 0)
    (MvPolynomial.coe_inj.mp (h0.trans MvPolynomial.coe_zero.symm))
  simp [phasePowerSum_def, zVar_def, zBarVar_def, xVar_def, pVar_def, Fin.sum_univ_three] at he

end

end Papers.arxiv_2607_18872
