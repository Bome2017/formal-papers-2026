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
public import Papers.arxiv_2607_18872.PointParticles
public import Papers.arxiv_2607_18872.SMED

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Fin

/-!
# Absence of Additional Analytic Conserved Quantities for Hard Rods (`arXiv:2607.18872v2`)

Formalizes Section 6 (`\label{sec:absenceofthird}`, `main2_copy_.tex:1046-1188`) of Singh, Dhar,
and Moudgalya (`arXiv:2607.18872v2`):
1. Lemma 6.1 (`\label{lem:collisions}`, `main2_copy_.tex:1053-1058`): whenever `b_n ≠ 0`
   (in particular, when `a_n ≥ 0`, `a_{n+1} ≥ 0`, and `a_n ≠ 0 ∨ a_{n+1} ≠ 0`), any
   free-conserved polynomial satisfying the adjacent pair elastic collision condition is invariant
   under exchanging the momenta of rods `n` and `n + 1`.
2. Theorem 6.2: when at least one rod has nonzero length (`a_i ≥ 0` for
   all `i` and `∃ i, a_i ≠ 0`), every free- and collision-conserved polynomial is invariant under
   all momentum permutations `S_N^{(p)}` and lies in `\mathbb{C}[E, E_{\mathrm{cm}}]`.
3. End-to-end characterization (`hard_rods_conserved_iff`) and an explicit `N = 3` non-vacuity and
   separation witness (`hard_rods_nonvacuity_witness`) distinguishing point particles (`a = 0`)
   from hard rods (`a = (1, 1, 1)`).
-/

namespace Papers.arxiv_2607_18872

open scoped BigOperators

public section

/-! ## 1. Relative complex coordinates `(u_n, \bar{u}_n, v_n, \bar{v}_n)` and Lemma 6.1 -/

private lemma idx_ne_succ {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    (⟨n, by omega⟩ : Fin N) ≠ ⟨n + 1, hn⟩ := fun h => by
  have hv := congrArg Fin.val h
  simp at hv

private noncomputable def uvFwd {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    ComplexPhasePoly N →ₐ[ℂ] ComplexPhasePoly N :=
  let i₀ : Fin N := ⟨n, by omega⟩
  let i₁ : Fin N := ⟨n + 1, hn⟩
  MvPolynomial.aeval fun v => match v with
    | Sum.inl i =>
      if i = i₀ then (1 / 2 : ℂ) • (zCoord i₀ - zCoord i₁)
      else if i = i₁ then (1 / 2 : ℂ) • (zCoord i₀ + zCoord i₁)
      else zCoord i
    | Sum.inr i =>
      if i = i₀ then (1 / 2 : ℂ) • (zBarCoord i₀ - zBarCoord i₁)
      else if i = i₁ then (1 / 2 : ℂ) • (zBarCoord i₀ + zBarCoord i₁)
      else zBarCoord i

private noncomputable def uvInv {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    ComplexPhasePoly N →ₐ[ℂ] ComplexPhasePoly N :=
  let i₀ : Fin N := ⟨n, by omega⟩
  let i₁ : Fin N := ⟨n + 1, hn⟩
  MvPolynomial.aeval fun v => match v with
    | Sum.inl i =>
      if i = i₀ then zCoord i₁ + zCoord i₀
      else if i = i₁ then zCoord i₁ - zCoord i₀
      else zCoord i
    | Sum.inr i =>
      if i = i₀ then zBarCoord i₁ + zBarCoord i₀
      else if i = i₁ then zBarCoord i₁ - zBarCoord i₀
      else zBarCoord i

private lemma uvFwd_zCoord {N : ℕ} (n : ℕ) (hn : n + 1 < N) (i : Fin N) :
    uvFwd n hn (zCoord i) =
      if i = ⟨n, by omega⟩ then (1 / 2 : ℂ) • (zCoord ⟨n, by omega⟩ - zCoord ⟨n + 1, hn⟩)
      else if i = ⟨n + 1, hn⟩ then (1 / 2 : ℂ) • (zCoord ⟨n, by omega⟩ + zCoord ⟨n + 1, hn⟩)
      else zCoord i := by
  simp [uvFwd, zCoord_def]

private lemma uvFwd_zBarCoord {N : ℕ} (n : ℕ) (hn : n + 1 < N) (i : Fin N) :
    uvFwd n hn (zBarCoord i) =
      if i = ⟨n, by omega⟩ then (1 / 2 : ℂ) • (zBarCoord ⟨n, by omega⟩ - zBarCoord ⟨n + 1, hn⟩)
      else if i = ⟨n + 1, hn⟩ then
        (1 / 2 : ℂ) • (zBarCoord ⟨n, by omega⟩ + zBarCoord ⟨n + 1, hn⟩)
      else zBarCoord i := by
  simp [uvFwd, zBarCoord_def]

private lemma uvInv_zCoord {N : ℕ} (n : ℕ) (hn : n + 1 < N) (i : Fin N) :
    uvInv n hn (zCoord i) =
      if i = ⟨n, by omega⟩ then zCoord ⟨n + 1, hn⟩ + zCoord ⟨n, by omega⟩
      else if i = ⟨n + 1, hn⟩ then zCoord ⟨n + 1, hn⟩ - zCoord ⟨n, by omega⟩
      else zCoord i := by
  simp [uvInv, zCoord_def]

private lemma uvInv_zBarCoord {N : ℕ} (n : ℕ) (hn : n + 1 < N) (i : Fin N) :
    uvInv n hn (zBarCoord i) =
      if i = ⟨n, by omega⟩ then zBarCoord ⟨n + 1, hn⟩ + zBarCoord ⟨n, by omega⟩
      else if i = ⟨n + 1, hn⟩ then zBarCoord ⟨n + 1, hn⟩ - zBarCoord ⟨n, by omega⟩
      else zBarCoord i := by
  simp [uvInv, zBarCoord_def]

private noncomputable def uvEquiv {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    ComplexPhasePoly N ≃ₐ[ℂ] ComplexPhasePoly N :=
  let i₀ : Fin N := ⟨n, by omega⟩
  let i₁ : Fin N := ⟨n + 1, hn⟩
  have hne : i₀ ≠ i₁ := idx_ne_succ n hn
  AlgEquiv.ofAlgHom (uvFwd n hn) (uvInv n hn)
    (by
      apply MvPolynomial.algHom_ext
      intro v
      change uvFwd n hn (uvInv n hn (MvPolynomial.X v)) = MvPolynomial.X v
      cases v with
      | inl i =>
        rw [← zCoord_def, uvInv_zCoord]
        by_cases hi₀ : i = i₀
        · subst hi₀
          simp only [i₀, i₁, ↓reduceIte, map_add, uvFwd_zCoord, hne.symm]
          module
        · by_cases hi₁ : i = i₁
          · subst hi₁
            simp only [i₀, i₁, hi₀, ↓reduceIte, map_sub, uvFwd_zCoord]
            module
          · simp [i₀, i₁, hi₀, hi₁, uvFwd_zCoord]
      | inr i =>
        rw [← zBarCoord_def, uvInv_zBarCoord]
        by_cases hi₀ : i = i₀
        · subst hi₀
          simp only [i₀, i₁, ↓reduceIte, map_add, uvFwd_zBarCoord, hne.symm]
          module
        · by_cases hi₁ : i = i₁
          · subst hi₁
            simp only [i₀, i₁, hi₀, ↓reduceIte, map_sub, uvFwd_zBarCoord]
            module
          · simp [i₀, i₁, hi₀, hi₁, uvFwd_zBarCoord])
    (by
      apply MvPolynomial.algHom_ext
      intro v
      change uvInv n hn (uvFwd n hn (MvPolynomial.X v)) = MvPolynomial.X v
      cases v with
      | inl i =>
        rw [← zCoord_def, uvFwd_zCoord]
        by_cases hi₀ : i = i₀
        · subst hi₀
          simp only [i₀, i₁, ↓reduceIte, map_smul, map_sub, uvInv_zCoord, hne.symm]
          module
        · by_cases hi₁ : i = i₁
          · subst hi₁
            simp only [i₀, i₁, hi₀, ↓reduceIte, map_smul, map_add, uvInv_zCoord]
            module
          · simp [i₀, i₁, hi₀, hi₁, uvInv_zCoord]
      | inr i =>
        rw [← zBarCoord_def, uvFwd_zBarCoord]
        by_cases hi₀ : i = i₀
        · subst hi₀
          simp only [i₀, i₁, ↓reduceIte, map_smul, map_sub, uvInv_zBarCoord, hne.symm]
          module
        · by_cases hi₁ : i = i₁
          · subst hi₁
            simp only [i₀, i₁, hi₀, ↓reduceIte, map_smul, map_add, uvInv_zBarCoord]
            module
          · simp [i₀, i₁, hi₀, hi₁, uvInv_zBarCoord])

private lemma uvEquiv_zCoord {N : ℕ} (n : ℕ) (hn : n + 1 < N) (i : Fin N) :
    uvEquiv n hn (zCoord i) =
      if i = ⟨n, by omega⟩ then (1 / 2 : ℂ) • (zCoord ⟨n, by omega⟩ - zCoord ⟨n + 1, hn⟩)
      else if i = ⟨n + 1, hn⟩ then (1 / 2 : ℂ) • (zCoord ⟨n, by omega⟩ + zCoord ⟨n + 1, hn⟩)
      else zCoord i :=
  uvFwd_zCoord n hn i

private lemma uvEquiv_zBarCoord {N : ℕ} (n : ℕ) (hn : n + 1 < N) (i : Fin N) :
    uvEquiv n hn (zBarCoord i) =
      if i = ⟨n, by omega⟩ then (1 / 2 : ℂ) • (zBarCoord ⟨n, by omega⟩ - zBarCoord ⟨n + 1, hn⟩)
      else if i = ⟨n + 1, hn⟩ then
        (1 / 2 : ℂ) • (zBarCoord ⟨n, by omega⟩ + zBarCoord ⟨n + 1, hn⟩)
      else zBarCoord i :=
  uvFwd_zBarCoord n hn i

private lemma isBalanced_uvEquiv {N : ℕ} (n : ℕ) (hn : n + 1 < N) {P : ComplexPhasePoly N}
    (hP : IsBalanced P) : IsBalanced (uvEquiv n hn P) := by
  rw [isBalanced_iff_mem_balancedComplexSubalgebra] at hP ⊢
  rw [balancedComplexSubalgebra_def] at hP
  have hgen : ∀ a b : Fin N, zCoord a * zBarCoord b ∈ balancedComplexSubalgebra N := fun a b => by
    rw [balancedComplexSubalgebra_def]
    exact Algebra.subset_adjoin ⟨(a, b), rfl⟩
  have hprod : ∀ i j : Fin N, uvEquiv n hn (zCoord i) * uvEquiv n hn (zBarCoord j) ∈
      balancedComplexSubalgebra N := fun i j => by
    have hz : ∃ a b : Fin N, ∃ c₁ c₂ : ℂ,
        uvEquiv n hn (zCoord i) = c₁ • zCoord a + c₂ • zCoord b := by
      rw [uvEquiv_zCoord]
      split_ifs
      · exact ⟨⟨n, by omega⟩, ⟨n + 1, hn⟩, 1 / 2, -(1 / 2), by module⟩
      · exact ⟨⟨n, by omega⟩, ⟨n + 1, hn⟩, 1 / 2, 1 / 2, by module⟩
      · exact ⟨i, i, 1, 0, by module⟩
    have hzb : ∃ a b : Fin N, ∃ c₁ c₂ : ℂ,
        uvEquiv n hn (zBarCoord j) = c₁ • zBarCoord a + c₂ • zBarCoord b := by
      rw [uvEquiv_zBarCoord]
      split_ifs
      · exact ⟨⟨n, by omega⟩, ⟨n + 1, hn⟩, 1 / 2, -(1 / 2), by module⟩
      · exact ⟨⟨n, by omega⟩, ⟨n + 1, hn⟩, 1 / 2, 1 / 2, by module⟩
      · exact ⟨j, j, 1, 0, by module⟩
    rcases hz with ⟨a₁, a₂, c₁, c₂, hzeq⟩
    rcases hzb with ⟨b₁, b₂, d₁, d₂, hzbeq⟩
    rw [hzeq, hzbeq]
    have hexpand :
        (c₁ • zCoord a₁ + c₂ • zCoord a₂) * (d₁ • zBarCoord b₁ + d₂ • zBarCoord b₂) =
          (c₁ * d₁) • (zCoord a₁ * zBarCoord b₁) + (c₁ * d₂) • (zCoord a₁ * zBarCoord b₂) +
          (c₂ * d₁) • (zCoord a₂ * zBarCoord b₁) + (c₂ * d₂) • (zCoord a₂ * zBarCoord b₂) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      rw [mul_comm d₁ c₁, mul_comm d₁ c₂, mul_comm d₂ c₁, mul_comm d₂ c₂]
      abel
    rw [hexpand]
    exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _
      (Subalgebra.smul_mem _ (hgen _ _) _) (Subalgebra.smul_mem _ (hgen _ _) _))
      (Subalgebra.smul_mem _ (hgen _ _) _)) (Subalgebra.smul_mem _ (hgen _ _) _)
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [map_mul]
    exact hprod i j
  · intro c
    rw [AlgEquiv.commutes]
    exact Subalgebra.algebraMap_mem _ c
  · intro _ _ _ _ hx hy
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy
  · intro _ _ _ _ hx hy
    rw [map_mul]
    exact Subalgebra.mul_mem _ hx hy

private noncomputable def swapU {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    ComplexPhasePoly N →ₐ[ℂ] ComplexPhasePoly N :=
  MvPolynomial.rename (Equiv.swap (Sum.inl ⟨n + 1, hn⟩) (Sum.inr ⟨n + 1, hn⟩))

private lemma swapU_zCoord {N : ℕ} (n : ℕ) (hn : n + 1 < N) (i : Fin N) :
    swapU n hn (zCoord i) = if i = ⟨n + 1, hn⟩ then zBarCoord ⟨n + 1, hn⟩ else zCoord i := by
  rw [swapU, zCoord_def, MvPolynomial.rename_X, zBarCoord_def]
  by_cases hi : i = ⟨n + 1, hn⟩
  · subst hi; simp [Equiv.swap_apply_left]
  · have h1 : (Sum.inl i : PhaseVar N) ≠ Sum.inl ⟨n + 1, hn⟩ := fun h => hi (Sum.inl.inj h)
    have h2 : (Sum.inl i : PhaseVar N) ≠ Sum.inr ⟨n + 1, hn⟩ := by simp
    simp [hi, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma swapU_zBarCoord {N : ℕ} (n : ℕ) (hn : n + 1 < N) (i : Fin N) :
    swapU n hn (zBarCoord i) = if i = ⟨n + 1, hn⟩ then zCoord ⟨n + 1, hn⟩ else zBarCoord i := by
  rw [swapU, zBarCoord_def, MvPolynomial.rename_X, zCoord_def]
  by_cases hi : i = ⟨n + 1, hn⟩
  · subst hi; simp [Equiv.swap_apply_right]
  · have h1 : (Sum.inr i : PhaseVar N) ≠ Sum.inl ⟨n + 1, hn⟩ := by simp
    have h2 : (Sum.inr i : PhaseVar N) ≠ Sum.inr ⟨n + 1, hn⟩ := fun h => hi (Sum.inr.inj h)
    simp [hi, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma uv_toComplex_adjMomSwap {N : ℕ} (n : ℕ) (hn : n + 1 < N) (Q : PhasePoly N) :
    ((toComplexAlgEquiv N).trans (uvEquiv n hn)) (adjMomSwap n hn Q) =
      swapU n hn (((toComplexAlgEquiv N).trans (uvEquiv n hn)) Q) := by
  let i₀ : Fin N := ⟨n, by omega⟩
  let i₁ : Fin N := ⟨n + 1, hn⟩
  have hne : i₀ ≠ i₁ := idx_ne_succ n hn
  let Φ : PhasePoly N ≃ₐ[ℂ] ComplexPhasePoly N := (toComplexAlgEquiv N).trans (uvEquiv n hn)
  have hcomp : Φ.toAlgHom.comp (adjMomSwap n hn) = (swapU n hn).comp Φ.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro v
    change Φ (adjMomSwap n hn (MvPolynomial.X v)) = swapU n hn (Φ (MvPolynomial.X v))
    cases v with
    | inl i =>
      rw [← xVar_def, adjMomSwap_xVar]
      simp only [Φ, AlgEquiv.trans_apply, toComplexAlgEquiv_xVar, map_smul, map_add,
        uvEquiv_zCoord, uvEquiv_zBarCoord]
      by_cases hi₀ : i = i₀
      · subst hi₀
        simp only [i₀, i₁, ↓reduceIte, map_smul, map_sub, swapU_zCoord, swapU_zBarCoord, hne]
        module
      · by_cases hi₁ : i = i₁
        · subst hi₁
          simp only [i₀, i₁, hi₀, ↓reduceIte, map_smul, map_add, swapU_zCoord, swapU_zBarCoord,
            hne]
          module
        · simp [i₀, i₁, hi₀, hi₁, swapU_zCoord, swapU_zBarCoord]
    | inr i =>
      rw [← pVar_def, adjMomSwap_pVar]
      simp only [Φ, AlgEquiv.trans_apply, toComplexAlgEquiv_pVar, map_smul, map_sub,
        uvEquiv_zCoord, uvEquiv_zBarCoord]
      by_cases hi₀ : i = i₀
      · subst hi₀
        simp only [i₀, i₁, Equiv.swap_apply_left, hne, hne.symm, ↓reduceIte, map_smul, map_sub,
          swapU_zCoord, swapU_zBarCoord]
        module
      · by_cases hi₁ : i = i₁
        · subst hi₁
          simp only [i₀, i₁, Equiv.swap_apply_right, hne, hne.symm, ↓reduceIte, map_smul, map_add,
            swapU_zCoord, swapU_zBarCoord]
          module
        · simp [i₀, i₁, Equiv.swap_apply_of_ne_of_ne hi₀ hi₁, hi₀, hi₁, swapU_zCoord,
            swapU_zBarCoord]
  exact DFunLike.congr_fun hcomp Q

private noncomputable def evalInAdjacentPosB {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    PhasePoly N →ₐ[ℂ] Polynomial (PhasePoly N) :=
  MvPolynomial.aeval fun v =>
    if v = Sum.inl ⟨n + 1, hn⟩ then Polynomial.X else Polynomial.C (MvPolynomial.X v)

private lemma eval_x0_add_b_evalInAdjacentPosB {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ)
    (F : PhasePoly N) :
    Polynomial.eval (xVar ⟨n, by omega⟩ + MvPolynomial.C (b : ℂ)) (evalInAdjacentPosB n hn F) =
      collisionSubst n hn b F := by
  have hcomp :
      (Polynomial.evalRingHom (xVar ⟨n, by omega⟩ + MvPolynomial.C (b : ℂ))).comp
          (evalInAdjacentPosB n hn).toRingHom =
        (collisionSubst n hn b).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        IsScalarTower.algebraMap_apply ℂ (PhasePoly N) (Polynomial (PhasePoly N)),
        Polynomial.coe_evalRingHom, ← Polynomial.C_eq_algebraMap, Polynomial.eval_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    · intro v
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_evalRingHom, evalInAdjacentPosB, MvPolynomial.aeval_X]
      split_ifs with hv
      · subst hv
        rw [Polynomial.eval_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ← xVar_def, collisionSubst_xVar]
        simp
      · rw [Polynomial.eval_C]
        cases v with
        | inl i =>
          have hne : i ≠ ⟨n + 1, hn⟩ := fun h => hv (congrArg Sum.inl h)
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← xVar_def, collisionSubst_xVar,
            ite_eq_right_iff.mpr (fun h => absurd h hne)]
        | inr i =>
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← pVar_def, collisionSubst_pVar]
  exact RingHom.congr_fun hcomp F

private lemma eval_x1_evalInAdjacentPosB {N : ℕ} (n : ℕ) (hn : n + 1 < N) (F : PhasePoly N) :
    Polynomial.eval (xVar ⟨n + 1, hn⟩) (evalInAdjacentPosB n hn F) = F := by
  have hcomp :
      (Polynomial.evalRingHom (xVar ⟨n + 1, hn⟩)).comp (evalInAdjacentPosB n hn).toRingHom =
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
        Polynomial.coe_evalRingHom, RingHom.id_apply, evalInAdjacentPosB, MvPolynomial.aeval_X]
      split_ifs with hv
      · subst hv; rw [Polynomial.eval_X, xVar_def]
      · rw [Polynomial.eval_C]
  exact RingHom.congr_fun hcomp F

private lemma dvd_of_collisionSubst_eq_zero {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ)
    {F : PhasePoly N} (hF : collisionSubst n hn b F = 0) :
    (xVar ⟨n + 1, hn⟩ - (xVar ⟨n, by omega⟩ + MvPolynomial.C (b : ℂ))) ∣ F := by
  have hroot :
      (evalInAdjacentPosB n hn F).IsRoot (xVar ⟨n, by omega⟩ + MvPolynomial.C (b : ℂ)) := by
    rw [Polynomial.IsRoot, eval_x0_add_b_evalInAdjacentPosB, hF]
  have hdvd : (Polynomial.X - Polynomial.C (xVar ⟨n, by omega⟩ + MvPolynomial.C (b : ℂ))) ∣
      evalInAdjacentPosB n hn F :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  have hdvd' := map_dvd (Polynomial.evalRingHom (xVar ⟨n + 1, hn⟩)) hdvd
  simpa only [Polynomial.coe_evalRingHom, eval_x1_evalInAdjacentPosB,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hdvd'

private noncomputable def evalAtU {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) (t : ℂ) :
    ComplexPhasePoly N →ₐ[ℂ] ComplexPhasePoly N :=
  MvPolynomial.aeval fun v =>
    if v = Sum.inl ⟨n + 1, hn⟩ then MvPolynomial.C t
    else if v = Sum.inr ⟨n + 1, hn⟩ then MvPolynomial.C (2 * (b : ℂ) - t)
    else MvPolynomial.X v

private lemma evalAtU_swapU {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) (t : ℂ)
    (P : ComplexPhasePoly N) :
    evalAtU n hn b t (swapU n hn P) = evalAtU n hn b (2 * (b : ℂ) - t) P := by
  let i₁ : Fin N := ⟨n + 1, hn⟩
  have hcomp :
      (evalAtU n hn b t).comp (swapU n hn) = evalAtU n hn b (2 * (b : ℂ) - t) := by
    apply MvPolynomial.algHom_ext
    intro v
    change evalAtU n hn b t (swapU n hn (MvPolynomial.X v)) =
      evalAtU n hn b (2 * (b : ℂ) - t) (MvPolynomial.X v)
    cases v with
    | inl i =>
      rw [← zCoord_def, swapU_zCoord]
      by_cases hi : i = i₁
      · subst hi
        simp [i₁, evalAtU, zCoord_def, zBarCoord_def]
      · have h1 : (Sum.inl i : PhaseVar N) ≠ Sum.inl i₁ := fun h => hi (Sum.inl.inj h)
        simp [i₁, hi, h1, evalAtU, zCoord_def]
    | inr i =>
      rw [← zBarCoord_def, swapU_zBarCoord]
      by_cases hi : i = i₁
      · subst hi
        simp [i₁, evalAtU, zCoord_def, zBarCoord_def]
      · have h2 : (Sum.inr i : PhaseVar N) ≠ Sum.inr i₁ := fun h => hi (Sum.inr.inj h)
        simp [i₁, hi, h2, evalAtU, zBarCoord_def]
  exact DFunLike.congr_fun hcomp P

private lemma evalAtU_eq_evalAtU_swapU_of_coll {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ)
    (Q : PhasePoly N)
    (hColl : collisionSubst n hn b Q = adjMomSwap n hn (collisionSubst n hn b Q)) (t : ℂ) :
    evalAtU n hn b t (((toComplexAlgEquiv N).trans (uvEquiv n hn)) Q) =
      evalAtU n hn b (2 * (b : ℂ) - t) (((toComplexAlgEquiv N).trans (uvEquiv n hn)) Q) := by
  let i₀ : Fin N := ⟨n, by omega⟩
  let i₁ : Fin N := ⟨n + 1, hn⟩
  have hne : i₀ ≠ i₁ := idx_ne_succ n hn
  let Φ : PhasePoly N ≃ₐ[ℂ] ComplexPhasePoly N := (toComplexAlgEquiv N).trans (uvEquiv n hn)
  have hF0 : collisionSubst n hn b (Q - adjMomSwap n hn Q) = 0 := by
    rw [map_sub, ← adjMomSwap_collisionSubst_comm, ← hColl, sub_self]
  obtain ⟨U, hU⟩ := dvd_of_collisionSubst_eq_zero n hn b hF0
  have hdiv : Φ (xVar i₁ - (xVar i₀ + MvPolynomial.C (b : ℂ))) =
      (1 / 2 : ℂ) • (zCoord i₁ + zBarCoord i₁) - MvPolynomial.C (b : ℂ) := by
    rw [map_sub, map_add, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq]
    simp only [Φ, AlgEquiv.trans_apply, toComplexAlgEquiv_xVar, map_smul, map_add,
      uvEquiv_zCoord, uvEquiv_zBarCoord, i₀, i₁, hne.symm, ↓reduceIte]
    module
  have hkill : evalAtU n hn b t (Φ (xVar i₁ - (xVar i₀ + MvPolynomial.C (b : ℂ)))) = 0 := by
    rw [hdiv, map_sub, map_smul, map_add, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq]
    simp only [evalAtU, zCoord_def, zBarCoord_def, MvPolynomial.aeval_X, i₁, ↓reduceIte,
      reduceCtorEq, ← map_add, MvPolynomial.smul_eq_C_mul, ← map_mul, ← map_sub]
    have hval : (1 / 2 : ℂ) * (t + (2 * (b : ℂ) - t)) - (b : ℂ) = 0 := by ring
    rw [hval, map_zero]
  have hsub0 : evalAtU n hn b t (Φ Q - swapU n hn (Φ Q)) = 0 := by
    rw [← uv_toComplex_adjMomSwap n hn Q, ← map_sub, hU, map_mul, map_mul, hkill, zero_mul]
  rw [map_sub, sub_eq_zero, evalAtU_swapU] at hsub0
  exact hsub0

private noncomputable def dRest {N : ℕ} (n : ℕ) (hn : n + 1 < N) (d : PhaseVar N →₀ ℕ) :
    PhaseVar N →₀ ℕ :=
  (d.erase (Sum.inl ⟨n + 1, hn⟩)).erase (Sum.inr ⟨n + 1, hn⟩)

private lemma d_eq_single_add_dRest {N : ℕ} (n : ℕ) (hn : n + 1 < N) (d : PhaseVar N →₀ ℕ) :
    d = Finsupp.single (Sum.inl ⟨n + 1, hn⟩) (d (Sum.inl ⟨n + 1, hn⟩)) +
      Finsupp.single (Sum.inr ⟨n + 1, hn⟩) (d (Sum.inr ⟨n + 1, hn⟩)) + dRest n hn d := by
  let i₁ : Fin N := ⟨n + 1, hn⟩
  ext v
  simp only [dRest, Finsupp.add_apply, Finsupp.single_apply, Finsupp.erase_apply]
  by_cases h1 : v = Sum.inl i₁
  · subst h1; simp [i₁]
  · by_cases h2 : v = Sum.inr i₁
    · subst h2; simp [i₁]
    · simp [i₁, Ne.symm h1, Ne.symm h2, h1, h2]

private lemma deltaDeg_split_u {N : ℕ} (n : ℕ) (hn : n + 1 < N) (d : PhaseVar N →₀ ℕ) :
    deltaDeg d =
      ((d (Sum.inl ⟨n + 1, hn⟩) : ℤ) - (d (Sum.inr ⟨n + 1, hn⟩) : ℤ)) +
        deltaDeg (dRest n hn d) := by
  let i₁ : Fin N := ⟨n + 1, hn⟩
  have hadd : ∀ a b : PhaseVar N →₀ ℕ, deltaDeg (a + b) = deltaDeg a + deltaDeg b := fun a b => by
    simp only [deltaDeg_def, zDeg_def, zBarDeg_def, Finsupp.coe_add, Pi.add_apply,
      Finset.sum_add_distrib, Nat.cast_add]
    ring
  conv_lhs => rw [d_eq_single_add_dRest n hn d]
  rw [hadd, hadd]
  have hl : deltaDeg (Finsupp.single (Sum.inl i₁) (d (Sum.inl i₁))) = (d (Sum.inl i₁) : ℤ) := by
    simp [deltaDeg_def, zDeg_def, zBarDeg_def, Finsupp.single_apply]
  have hr : deltaDeg (Finsupp.single (Sum.inr i₁) (d (Sum.inr i₁))) = -(d (Sum.inr i₁) : ℤ) := by
    simp [deltaDeg_def, zDeg_def, zBarDeg_def, Finsupp.single_apply]
  rw [hl, hr]
  ring

private lemma evalAtU_monomial {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) (t : ℂ)
    (d : PhaseVar N →₀ ℕ) (c : ℂ) :
    evalAtU n hn b t (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (dRest n hn d)
        (c * t ^ d (Sum.inl ⟨n + 1, hn⟩) * (2 * (b : ℂ) - t) ^ d (Sum.inr ⟨n + 1, hn⟩)) := by
  let i₁ : Fin N := ⟨n + 1, hn⟩
  have hmon : MvPolynomial.monomial d c =
      MvPolynomial.C c * MvPolynomial.X (Sum.inl i₁) ^ d (Sum.inl i₁) *
        MvPolynomial.X (Sum.inr i₁) ^ d (Sum.inr i₁) *
        MvPolynomial.monomial (dRest n hn d) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, mul_one, mul_one, ← d_eq_single_add_dRest n hn d]
  have hrest : evalAtU n hn b t (MvPolynomial.monomial (dRest n hn d) 1) =
      MvPolynomial.monomial (dRest n hn d) 1 := by
    rw [evalAtU, MvPolynomial.aeval_monomial, map_one, one_mul, MvPolynomial.monomial_eq, map_one,
      one_mul]
    refine Finsupp.prod_congr fun v hv => ?_
    have hne1 : v ≠ Sum.inl i₁ := by
      intro h; subst h
      simp [dRest, i₁, Finsupp.mem_support_iff] at hv
    have hne2 : v ≠ Sum.inr i₁ := by
      intro h; subst h
      simp [dRest, i₁, Finsupp.mem_support_iff] at hv
    simp [i₁, hne1, hne2]
  rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, MvPolynomial.algebraMap_eq, hrest]
  simp only [evalAtU, MvPolynomial.aeval_X, i₁, ↓reduceIte, reduceCtorEq, ← map_pow, ← map_mul,
    MvPolynomial.C_mul_monomial, mul_one]

private lemma coeff_evalAtU {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) (t : ℂ)
    (P : ComplexPhasePoly N) (e : PhaseVar N →₀ ℕ) :
    (evalAtU n hn b t P).coeff e =
      ∑ d ∈ P.support with dRest n hn d = e,
        P.coeff d * t ^ d (Sum.inl ⟨n + 1, hn⟩) *
          (2 * (b : ℂ) - t) ^ d (Sum.inr ⟨n + 1, hn⟩) := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ d ∈ P.support,
      (evalAtU n hn b t (MvPolynomial.monomial d (P.coeff d))).coeff e =
        if dRest n hn d = e then
          P.coeff d * t ^ d (Sum.inl ⟨n + 1, hn⟩) * (2 * (b : ℂ) - t) ^ d (Sum.inr ⟨n + 1, hn⟩)
        else 0 := fun d _ => by
    rw [evalAtU_monomial, MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter]

private lemma poly_comp_quad_eq_zero {b : ℝ} (hb : b ≠ 0) {m : ℕ} (hm : 0 < m)
    {G : Polynomial ℂ}
    (hG : ∀ t : ℂ, (t ^ m - (2 * (b : ℂ) - t) ^ m) * G.eval (t * (2 * (b : ℂ) - t)) = 0) :
    G = 0 := by
  let q : Polynomial ℂ := Polynomial.X * (Polynomial.C (2 * (b : ℂ)) - Polynomial.X)
  let A : Polynomial ℂ := Polynomial.X ^ m - (Polynomial.C (2 * (b : ℂ)) - Polynomial.X) ^ m
  have hH0 : A * G.comp q = 0 := by
    apply Polynomial.funext
    intro t
    simp only [A, q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_zero]
    exact hG t
  have hAne : A ≠ 0 := by
    intro hA0
    have h0 := congrArg (Polynomial.eval 0) hA0
    simp only [A, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero, zero_pow (Nat.pos_iff_ne_zero.mp hm), sub_zero, zero_sub,
      neg_eq_zero, pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hm), mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, Complex.ofReal_eq_zero] at h0
    exact hb h0
  have hcomp0 : G.comp q = 0 := (mul_eq_zero.mp hH0).resolve_left hAne
  have hq_eq : q = Polynomial.C (-1 : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (2 * (b : ℂ)) * Polynomial.X := by
    simp only [q, map_neg, map_one]; ring
  have hq_deg : q.natDegree = 2 := by
    rw [hq_eq]
    have hdeg1 : (Polynomial.C (-1 : ℂ) * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul_X_pow 2 (-1) (by norm_num)]
    have hdeg2 : (Polynomial.C (2 * (b : ℂ)) * Polynomial.X).natDegree < 2 := by
      calc (Polynomial.C (2 * (b : ℂ)) * Polynomial.X).natDegree
          ≤ (Polynomial.C (2 * (b : ℂ))).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
        _ = 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
        _ < 2 := by omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg1]
  by_contra hGne
  by_cases hGdeg : G.natDegree = 0
  · have hGc : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hGdeg
    rw [hGc, Polynomial.C_comp] at hcomp0
    exact hGne (hGc.trans hcomp0)
  · have hpos : 0 < (G.comp q).natDegree := by
      rw [Polynomial.natDegree_comp, hq_deg]
      omega
    rw [hcomp0, Polynomial.natDegree_zero] at hpos
    omega

private lemma exponent_eq_of_isBalanced_evalAtU {N : ℕ} (n : ℕ) (hn : n + 1 < N) {b : ℝ}
    (hb : b ≠ 0) {P : ComplexPhasePoly N} (hBal : IsBalanced P)
    (hEq : ∀ t : ℂ, evalAtU n hn b t P = evalAtU n hn b (2 * (b : ℂ) - t) P)
    {d₀ : PhaseVar N →₀ ℕ} (hd₀ : d₀ ∈ P.support) :
    d₀ (Sum.inl ⟨n + 1, hn⟩) = d₀ (Sum.inr ⟨n + 1, hn⟩) := by
  classical
  let i₁ : Fin N := ⟨n + 1, hn⟩
  let e : PhaseVar N →₀ ℕ := dRest n hn d₀
  let S : Finset (PhaseVar N →₀ ℕ) := P.support.filter (fun d => dRest n hn d = e)
  have hd₀S : d₀ ∈ S := Finset.mem_filter.mpr ⟨hd₀, rfl⟩
  have hdiff : ∀ d ∈ S,
      (d (Sum.inl i₁) : ℤ) - (d (Sum.inr i₁) : ℤ) =
        (d₀ (Sum.inl i₁) : ℤ) - (d₀ (Sum.inr i₁) : ℤ) := fun d hd => by
    have hmem := (Finset.mem_filter.mp hd).1
    have hrest := (Finset.mem_filter.mp hd).2
    have h1 := deltaDeg_split_u n hn d
    have h2 := deltaDeg_split_u n hn d₀
    have hz1 : deltaDeg d = 0 := by
      rw [deltaDeg_def, (isBalanced_iff P).mp hBal d hmem, sub_self]
    have hz2 : deltaDeg d₀ = 0 := by
      rw [deltaDeg_def, (isBalanced_iff P).mp hBal d₀ hd₀, sub_self]
    rw [hz1, hrest] at h1
    rw [hz2] at h2
    change (0 : ℤ) = ((d (Sum.inl i₁) : ℤ) - (d (Sum.inr i₁) : ℤ)) + deltaDeg e at h1
    change (0 : ℤ) = ((d₀ (Sum.inl i₁) : ℤ) - (d₀ (Sum.inr i₁) : ℤ)) + deltaDeg e at h2
    omega
  have hsumEq : ∀ t : ℂ,
      (∑ d ∈ S, P.coeff d * t ^ d (Sum.inl i₁) * (2 * (b : ℂ) - t) ^ d (Sum.inr i₁)) =
        ∑ d ∈ S, P.coeff d * (2 * (b : ℂ) - t) ^ d (Sum.inl i₁) * t ^ d (Sum.inr i₁) := fun t => by
    have hc := congrArg (fun R : ComplexPhasePoly N => R.coeff e) (hEq t)
    rw [coeff_evalAtU, coeff_evalAtU] at hc
    have h2b : 2 * (b : ℂ) - (2 * (b : ℂ) - t) = t := by ring
    simpa only [S, i₁, h2b] using hc
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let m : ℕ := d₀ (Sum.inr i₁) - d₀ (Sum.inl i₁)
    have hm : 0 < m := by dsimp only [m, i₁]; omega
    have hsr : ∀ d ∈ S, d (Sum.inr i₁) = d (Sum.inl i₁) + m := fun d hd => by
      have := hdiff d hd; dsimp only [m, i₁] at *; omega
    let G : Polynomial ℂ := ∑ d ∈ S, Polynomial.monomial (d (Sum.inl i₁)) (P.coeff d)
    have hG_eval : ∀ t : ℂ,
        (t ^ m - (2 * (b : ℂ) - t) ^ m) * G.eval (t * (2 * (b : ℂ) - t)) = 0 := fun t => by
      have hevsum : G.eval (t * (2 * (b : ℂ) - t)) =
          ∑ d ∈ S, (Polynomial.monomial (d (Sum.inl i₁)) (P.coeff d)).eval
            (t * (2 * (b : ℂ) - t)) := by
        simpa only [G, Polynomial.coe_evalRingHom] using
          map_sum (Polynomial.evalRingHom (t * (2 * (b : ℂ) - t)))
            (fun d => Polynomial.monomial (d (Sum.inl i₁)) (P.coeff d)) S
      rw [hevsum, Finset.mul_sum]
      have hterm : ∀ d ∈ S,
          (t ^ m - (2 * (b : ℂ) - t) ^ m) *
            (Polynomial.monomial (d (Sum.inl i₁)) (P.coeff d)).eval (t * (2 * (b : ℂ) - t)) =
          P.coeff d * (2 * (b : ℂ) - t) ^ d (Sum.inl i₁) * t ^ d (Sum.inr i₁) -
            P.coeff d * t ^ d (Sum.inl i₁) * (2 * (b : ℂ) - t) ^ d (Sum.inr i₁) := fun d hd => by
        rw [Polynomial.eval_monomial, hsr d hd, pow_add, pow_add, mul_pow]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hsumEq t, sub_self]
    have hG0 : G = 0 := poly_comp_quad_eq_zero hb hm hG_eval
    have hcoeff : G.coeff (d₀ (Sum.inl i₁)) = P.coeff d₀ := by
      have hcsum : G.coeff (d₀ (Sum.inl i₁)) =
          ∑ d ∈ S, (Polynomial.monomial (d (Sum.inl i₁)) (P.coeff d)).coeff (d₀ (Sum.inl i₁)) := by
        simpa only [G, Polynomial.lcoeff_apply] using
          map_sum (Polynomial.lcoeff ℂ (d₀ (Sum.inl i₁)))
            (fun d => Polynomial.monomial (d (Sum.inl i₁)) (P.coeff d)) S
      rw [hcsum]
      have huniq : ∀ d ∈ S, d (Sum.inl i₁) = d₀ (Sum.inl i₁) ↔ d = d₀ := fun d hd => by
        refine ⟨fun heq => ?_, fun h => by rw [h]⟩
        rw [d_eq_single_add_dRest n hn d, d_eq_single_add_dRest n hn d₀]
        have hrest : dRest n hn d = dRest n hn d₀ := (Finset.mem_filter.mp hd).2
        have hsr1 := hsr d hd
        have hsr0 := hsr d₀ hd₀S
        change Finsupp.single (Sum.inl i₁) (d (Sum.inl i₁)) +
          Finsupp.single (Sum.inr i₁) (d (Sum.inr i₁)) + dRest n hn d = _
        rw [heq, hsr1, heq, ← hsr0, hrest]
      rw [Finset.sum_eq_single d₀]
      · simp
      · intro d hd hne'
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h => absurd ((huniq d hd).mp h) hne'
      · intro h; exact absurd hd₀S h
    rw [hG0, Polynomial.coeff_zero] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hd₀ hcoeff.symm
  · let m : ℕ := d₀ (Sum.inl i₁) - d₀ (Sum.inr i₁)
    have hm : 0 < m := by dsimp only [m, i₁]; omega
    have hrs : ∀ d ∈ S, d (Sum.inl i₁) = d (Sum.inr i₁) + m := fun d hd => by
      have := hdiff d hd; dsimp only [m, i₁] at *; omega
    let G : Polynomial ℂ := ∑ d ∈ S, Polynomial.monomial (d (Sum.inr i₁)) (P.coeff d)
    have hG_eval : ∀ t : ℂ,
        (t ^ m - (2 * (b : ℂ) - t) ^ m) * G.eval (t * (2 * (b : ℂ) - t)) = 0 := fun t => by
      have hevsum : G.eval (t * (2 * (b : ℂ) - t)) =
          ∑ d ∈ S, (Polynomial.monomial (d (Sum.inr i₁)) (P.coeff d)).eval
            (t * (2 * (b : ℂ) - t)) := by
        simpa only [G, Polynomial.coe_evalRingHom] using
          map_sum (Polynomial.evalRingHom (t * (2 * (b : ℂ) - t)))
            (fun d => Polynomial.monomial (d (Sum.inr i₁)) (P.coeff d)) S
      rw [hevsum, Finset.mul_sum]
      have hterm : ∀ d ∈ S,
          (t ^ m - (2 * (b : ℂ) - t) ^ m) *
            (Polynomial.monomial (d (Sum.inr i₁)) (P.coeff d)).eval (t * (2 * (b : ℂ) - t)) =
          P.coeff d * t ^ d (Sum.inl i₁) * (2 * (b : ℂ) - t) ^ d (Sum.inr i₁) -
            P.coeff d * (2 * (b : ℂ) - t) ^ d (Sum.inl i₁) * t ^ d (Sum.inr i₁) := fun d hd => by
        rw [Polynomial.eval_monomial, hrs d hd, pow_add, pow_add, mul_pow]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hsumEq t, sub_self]
    have hG0 : G = 0 := poly_comp_quad_eq_zero hb hm hG_eval
    have hcoeff : G.coeff (d₀ (Sum.inr i₁)) = P.coeff d₀ := by
      have hcsum : G.coeff (d₀ (Sum.inr i₁)) =
          ∑ d ∈ S, (Polynomial.monomial (d (Sum.inr i₁)) (P.coeff d)).coeff (d₀ (Sum.inr i₁)) := by
        simpa only [G, Polynomial.lcoeff_apply] using
          map_sum (Polynomial.lcoeff ℂ (d₀ (Sum.inr i₁)))
            (fun d => Polynomial.monomial (d (Sum.inr i₁)) (P.coeff d)) S
      rw [hcsum]
      have huniq : ∀ d ∈ S, d (Sum.inr i₁) = d₀ (Sum.inr i₁) ↔ d = d₀ := fun d hd => by
        refine ⟨fun heq => ?_, fun h => by rw [h]⟩
        rw [d_eq_single_add_dRest n hn d, d_eq_single_add_dRest n hn d₀]
        have hrest : dRest n hn d = dRest n hn d₀ := (Finset.mem_filter.mp hd).2
        have hrs1 := hrs d hd
        have hrs0 := hrs d₀ hd₀S
        change Finsupp.single (Sum.inl i₁) (d (Sum.inl i₁)) +
          Finsupp.single (Sum.inr i₁) (d (Sum.inr i₁)) + dRest n hn d = _
        rw [hrs1, heq, ← hrs0, hrest]
      rw [Finset.sum_eq_single d₀]
      · simp
      · intro d hd hne'
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h => absurd ((huniq d hd).mp h) hne'
      · intro h; exact absurd hd₀S h
    rw [hG0, Polynomial.coeff_zero] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hd₀ hcoeff.symm

/-- Lemma 6.1 (`\label{lem:collisions}`, `main2_copy_.tex:1053-1058`): whenever the contact
distance `b_n = (a_n + a_{n+1}) / 2` is nonzero, any free-conserved polynomial satisfying the
pair `(n, n + 1)` elastic collision condition is invariant under exchanging the momenta of rods
`n` and `n + 1`. -/
theorem lemma_nonzero_contactDist_mom_swap {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N)
    (hb : contactDist a n hn ≠ 0) (Q : PhasePoly N)
    (hFree : Q ∈ freeConservedSubalgebra N) (hColl : IsPairCollisionConserved a n hn Q) :
    adjMomSwap n hn Q = Q := by
  let i₁ : Fin N := ⟨n + 1, hn⟩
  let Φ : PhasePoly N ≃ₐ[ℂ] ComplexPhasePoly N := (toComplexAlgEquiv N).trans (uvEquiv n hn)
  let P : ComplexPhasePoly N := Φ Q
  have hBal : IsBalanced P :=
    isBalanced_uvEquiv n hn ((mem_freeConservedSubalgebra_iff_isBalanced Q).mp hFree)
  have hEq : ∀ t : ℂ, evalAtU n hn (contactDist a n hn) t P =
      evalAtU n hn (contactDist a n hn) (2 * (contactDist a n hn : ℂ) - t) P :=
    evalAtU_eq_evalAtU_swapU_of_coll n hn (contactDist a n hn) Q
      ((isPairCollisionConserved_iff a n hn Q).mp hColl)
  have hswapP : swapU n hn P = P := by
    conv_lhs => rw [P.as_sum, map_sum]
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hexp : d (Sum.inl i₁) = d (Sum.inr i₁) :=
      exponent_eq_of_isBalanced_evalAtU n hn hb hBal hEq hd
    rw [swapU, MvPolynomial.rename_monomial]
    refine congrArg (fun e => MvPolynomial.monomial e (P.coeff d)) ?_
    ext v
    rw [Finsupp.mapDomain_equiv_apply]
    have hsymm : (Equiv.swap (Sum.inl i₁) (Sum.inr i₁)).symm =
        Equiv.swap (Sum.inl i₁) (Sum.inr i₁) := Equiv.symm_swap _ _
    rw [hsymm]
    by_cases h1 : v = Sum.inl i₁
    · subst h1; simp [Equiv.swap_apply_left, hexp]
    · by_cases h2 : v = Sum.inr i₁
      · subst h2; simp [Equiv.swap_apply_right, hexp]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  apply Φ.injective
  change Φ (adjMomSwap n hn Q) = P
  rw [uv_toComplex_adjMomSwap n hn Q]
  exact hswapP

/-- Nonnegative-rod-length specialization of Lemma 6.1 (`main2_copy_.tex:1132-1135`): whenever
two adjacent rods have nonnegative lengths with at least one nonzero, any free-conserved
polynomial satisfying their pair elastic collision condition is invariant under exchanging their
momenta. -/
theorem lemma_nonzero_length_mom_swap {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N)
    (ha0 : 0 ≤ a ⟨n, by omega⟩) (ha1 : 0 ≤ a ⟨n + 1, hn⟩)
    (hne : a ⟨n, by omega⟩ ≠ 0 ∨ a ⟨n + 1, hn⟩ ≠ 0) (Q : PhasePoly N)
    (hFree : Q ∈ freeConservedSubalgebra N) (hColl : IsPairCollisionConserved a n hn Q) :
    adjMomSwap n hn Q = Q := by
  have hb : contactDist a n hn ≠ 0 := by
    rw [contactDist_def]
    rcases hne with h0 | h1
    · have : 0 < a ⟨n, by omega⟩ := lt_of_le_of_ne ha0 h0.symm
      linarith
    · have : 0 < a ⟨n + 1, hn⟩ := lt_of_le_of_ne ha1 h1.symm
      linarith
  exact lemma_nonzero_contactDist_mom_swap a n hn hb Q hFree hColl

/-! ## 2. Group conjugation and Theorem 6.2 -/

private lemma jointPermAction_eq_pos_comp_mom {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : PhasePoly N) :
    jointPermAction σ Q = posPermAction σ (momPermAction σ Q) := by
  rw [jointPermAction_def, posPermAction_def, momPermAction_def]
  have hmap : Sum.map σ σ = Sum.map σ id ∘ Sum.map id σ := by
    ext v; cases v <;> rfl
  rw [hmap, ← MvPolynomial.rename_rename]

private lemma momPermAction_one {N : ℕ} (Q : PhasePoly N) :
    momPermAction (1 : Equiv.Perm (Fin N)) Q = Q := by
  rw [momPermAction_def]
  have hmap : Sum.map (id : Fin N → Fin N) (1 : Equiv.Perm (Fin N)) = id := by
    ext v; cases v <;> rfl
  rw [hmap, MvPolynomial.rename_id, AlgHom.id_apply]

private lemma momPermAction_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (Q : PhasePoly N) :
    momPermAction (σ * τ) Q = momPermAction σ (momPermAction τ Q) := by
  rw [momPermAction_def, momPermAction_def, momPermAction_def]
  have hmap : Sum.map (id : Fin N → Fin N) (σ * τ) = Sum.map id σ ∘ Sum.map id τ := by
    ext v; cases v <;> rfl
  rw [hmap, ← MvPolynomial.rename_rename]

/-- Conjugation of a momentum permutation by a joint position-momentum permutation yields the
conjugate momentum permutation (`main2_copy_.tex:1177`). -/
theorem jointPermAction_conj_momPermAction {N : ℕ} (ρ σ : Equiv.Perm (Fin N)) (Q : PhasePoly N) :
    jointPermAction ρ (momPermAction σ (jointPermAction ρ⁻¹ Q)) =
      momPermAction (ρ * σ * ρ⁻¹) Q := by
  rw [jointPermAction_def, jointPermAction_def, momPermAction_def, momPermAction_def,
    MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  have hmap : (Sum.map ⇑ρ ⇑ρ ∘ Sum.map id ⇑σ) ∘ Sum.map ⇑(ρ⁻¹) ⇑(ρ⁻¹) =
      Sum.map id ⇑(ρ * σ * ρ⁻¹) := by
    ext v
    cases v with
    | inl i => simp [Function.comp_apply]
    | inr i => rfl
  rw [hmap]

private lemma exists_perm_conj_swap {N : ℕ} {u v j k : Fin N} (huv : u ≠ v) (hjk : j ≠ k) :
    ∃ ρ : Equiv.Perm (Fin N), ρ * Equiv.swap u v * ρ⁻¹ = Equiv.swap j k := by
  let ρ₁ : Equiv.Perm (Fin N) := Equiv.swap u j
  let v' : Fin N := ρ₁ v
  have hv'j : v' ≠ j := fun h => by
    have hv'u : ρ₁ v = ρ₁ u := by simpa [ρ₁, v', Equiv.swap_apply_left] using h
    exact huv (ρ₁.injective hv'u).symm
  let ρ₂ : Equiv.Perm (Fin N) := Equiv.swap v' k
  refine ⟨ρ₂ * ρ₁, ?_⟩
  have hρu : (ρ₂ * ρ₁) u = j := by
    rw [Equiv.Perm.mul_apply]
    simp [ρ₁, ρ₂, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv'j.symm hjk]
  have hρv : (ρ₂ * ρ₁) v = k := by
    rw [Equiv.Perm.mul_apply]
    simp [ρ₂, v', Equiv.swap_apply_left]
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.swap_apply_def]
  have h1 : (ρ₂ * ρ₁)⁻¹ x = u ↔ x = j := by
    rw [Equiv.Perm.inv_eq_iff_eq, hρu, eq_comm]
  have h2 : (ρ₂ * ρ₁)⁻¹ x = v ↔ x = k := by
    rw [Equiv.Perm.inv_eq_iff_eq, hρv, eq_comm]
  by_cases hxj : x = j
  · subst hxj
    rw [ite_eq_left_iff.mpr (fun h => absurd (h1.mpr rfl) h),
      ite_eq_left_iff.mpr (fun h => absurd rfl h), hρv]
  · by_cases hxk : x = k
    · subst hxk
      rw [ite_eq_right_iff.mpr (fun h => absurd (h1.mp h) hxj),
        ite_eq_left_iff.mpr (fun h => absurd (h2.mpr rfl) h),
        ite_eq_right_iff.mpr (fun h => absurd h hxj),
        ite_eq_left_iff.mpr (fun h => absurd rfl h), hρu]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (h1.mp h) hxj),
        ite_eq_right_iff.mpr (fun h => absurd (h2.mp h) hxk),
        ite_eq_right_iff.mpr (fun h => absurd h hxj),
        ite_eq_right_iff.mpr (fun h => absurd h hxk)]
      exact congrArg Fin.val (Equiv.apply_symm_apply (ρ₂ * ρ₁) x)

/-- Theorem 6.2 (`\label{thm:collisions}`, `main2_copy_.tex:1125-1188`): when all rods have
nonnegative lengths and at least one rod has nonzero length, any free- and collision-conserved
phase-space polynomial is invariant under all momentum permutations and lies in
`\mathbb{C}[E, E_{\mathrm{cm}}]`. -/
theorem theorem_hard_rods {N : ℕ} (a : Fin N → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_nonzero : ∃ i, a i ≠ 0) (Q : PhasePoly N)
    (hFree : Q ∈ freeConservedSubalgebra N) (hColl : IsCollisionConserved a Q) :
    IsMomPermInvariant Q ∧ Q ∈ energySubalgebra N := by
  by_cases hN2 : N < 2
  · have hMom : IsMomPermInvariant Q := by
      rw [isMomPermInvariant_iff]
      intro σ
      have hσ1 : σ = 1 := by
        ext i
        simp only [Equiv.Perm.one_apply]
        omega
      rw [hσ1, momPermAction_one]
    exact ⟨hMom, (theorem_smed Q hFree hMom).2⟩
  · have hNge2 : 2 ≤ N := Nat.le_of_not_lt hN2
    have hU1 : IsU1Invariant Q := (isU1Invariant_iff_mem_freeConservedSubalgebra Q).mpr hFree
    have hColl' := (isCollisionConserved_iff a Q).mp hColl
    have hJoint : IsJointPermInvariant Q := by
      refine isJointPermInvariant_of_adj_swaps Q fun n hn => ?_
      by_cases hzero : a ⟨n, by omega⟩ = 0 ∧ a ⟨n + 1, hn⟩ = 0
      · exact lemma_zero_length_adjacent_swap a n hn hzero.1 hzero.2 Q hFree (hColl' n hn)
      · have hne : a ⟨n, by omega⟩ ≠ 0 ∨ a ⟨n + 1, hn⟩ ≠ 0 := by
          by_contra h; push Not at h; exact hzero h
        have hmom : momPermAction (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩) Q = Q := by
          rw [← adjMomSwap_eq_momPermAction]
          exact lemma_nonzero_length_mom_swap a n hn (ha_nonneg _) (ha_nonneg _) hne Q hFree
            (hColl' n hn)
        have hpos : posPermAction (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩) Q = Q :=
          posPermAction_eq_of_u1_momPerm hU1 _ hmom
        rw [jointPermAction_eq_pos_comp_mom, hmom, hpos]
    obtain ⟨i₀, hi₀⟩ := ha_nonzero
    have hpair : ∃ n₀ : ℕ, ∃ hn₀ : n₀ + 1 < N,
        a ⟨n₀, by omega⟩ ≠ 0 ∨ a ⟨n₀ + 1, hn₀⟩ ≠ 0 := by
      by_cases hlt : i₀.val + 1 < N
      · exact ⟨i₀.val, hlt, Or.inl (by simpa using hi₀)⟩
      · have hn0 : N - 2 + 1 < N := by omega
        have heq : (⟨N - 2 + 1, hn0⟩ : Fin N) = i₀ := Fin.ext (by dsimp only; omega)
        exact ⟨N - 2, hn0, Or.inr (by rw [heq]; exact hi₀)⟩
    obtain ⟨n₀, hn₀, hne₀⟩ := hpair
    let u₀ : Fin N := ⟨n₀, by omega⟩
    let v₀ : Fin N := ⟨n₀ + 1, hn₀⟩
    have huv₀ : u₀ ≠ v₀ := idx_ne_succ n₀ hn₀
    have hmom₀ : momPermAction (Equiv.swap u₀ v₀) Q = Q := by
      rw [← adjMomSwap_eq_momPermAction]
      exact lemma_nonzero_length_mom_swap a n₀ hn₀ (ha_nonneg _) (ha_nonneg _) hne₀ Q hFree
        (hColl' n₀ hn₀)
    have hswap : ∀ j k : Fin N, momPermAction (Equiv.swap j k) Q = Q := fun j k => by
      by_cases hjk : j = k
      · subst hjk
        rw [Equiv.swap_self]
        exact momPermAction_one Q
      · obtain ⟨ρ, hρ⟩ := exists_perm_conj_swap huv₀ hjk
        rw [← hρ, ← jointPermAction_conj_momPermAction,
          (isJointPermInvariant_iff Q).mp hJoint ρ⁻¹, hmom₀,
          (isJointPermInvariant_iff Q).mp hJoint ρ]
    have hMom : IsMomPermInvariant Q := by
      rw [isMomPermInvariant_iff]
      intro σ
      induction σ using Equiv.Perm.swap_induction_on with
      | one => exact momPermAction_one Q
      | swap_mul f x y _ ih => rw [momPermAction_mul, ih, hswap x y]
    exact ⟨hMom, (theorem_smed Q hFree hMom).2⟩

/-! ## 3. End-to-end characterization and non-vacuity separation witness -/

/-- Full equivalence characterizing the analytic conserved polynomials of harmonically confined
hard rods with nonnegative lengths and at least one nonzero length as
`\mathbb{C}[E, E_{\mathrm{cm}}]`. -/
theorem hard_rods_conserved_iff {N : ℕ} (a : Fin N → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_nonzero : ∃ i, a i ≠ 0) (Q : PhasePoly N) :
    (IsFreeConserved Q ∧ IsCollisionConserved a Q) ↔ Q ∈ energySubalgebra N := by
  constructor
  · rintro ⟨hFree, hColl⟩
    exact (theorem_hard_rods a ha_nonneg ha_nonzero Q
      ((isFreeConserved_iff_mem_freeConservedSubalgebra Q).mp hFree) hColl).2
  · intro hQ
    exact ⟨(smed_conserved_of_mem_energySubalgebra hQ).1,
      isCollisionConserved_of_mem_energySubalgebra hQ a⟩

/-- Unconditional non-vacuity and separation witness for three unit-length hard rods:
`E` and `E_{\mathrm{cm}}` are distinct conserved elements of `\mathbb{C}[E, E_{\mathrm{cm}}]`,
while the quartic symmetric power sum `Z_{2,2}` is conserved for point particles (`a = 0`) yet
fails collision conservation for unit-length hard rods (`a = (1, 1, 1)`). -/
theorem hard_rods_nonvacuity_witness :
    let a : Fin 3 → ℝ := fun _ => 1
    (∀ i, 0 ≤ a i) ∧
    (∃ i, a i ≠ 0) ∧
    (IsFreeConserved (totalEnergy 3) ∧ IsCollisionConserved a (totalEnergy 3) ∧
      totalEnergy 3 ∈ energySubalgebra 3) ∧
    (IsFreeConserved (comEnergy 3) ∧ IsCollisionConserved a (comEnergy 3) ∧
      comEnergy 3 ∈ energySubalgebra 3) ∧
    totalEnergy 3 ≠ comEnergy 3 ∧
    (IsFreeConserved (phasePowerSum (N := 3) 2 2) ∧
      IsCollisionConserved (fun _ => 0) (phasePowerSum (N := 3) 2 2) ∧
      ¬ IsCollisionConserved a (phasePowerSum (N := 3) 2 2)) := by
  intro a
  have hE_mem : totalEnergy 3 ∈ energySubalgebra 3 := by
    rw [energySubalgebra_def]
    exact Algebra.subset_adjoin (Or.inl rfl)
  have hcm_mem : comEnergy 3 ∈ energySubalgebra 3 := by
    rw [energySubalgebra_def]
    exact Algebra.subset_adjoin (Or.inr rfl)
  have hne : totalEnergy 3 ≠ comEnergy 3 := by
    intro h
    let pt : PhaseVar 3 → ℂ := fun v => match v with
      | Sum.inl i => if i = 0 ∨ i = 1 then 1 else 0
      | Sum.inr _ => 0
    have hev := congrArg (MvPolynomial.eval pt) h
    simp only [totalEnergy_def, comEnergy_def, xVar_def, pVar_def, Fin.sum_univ_three,
      map_add, map_pow, MvPolynomial.eval_X, pt] at hev
    norm_num at hev
  have hnot : ¬ IsCollisionConserved a (phasePowerSum (N := 3) 2 2) := by
    intro hColl
    have h0 := (isPairCollisionConserved_iff a 0 (by omega) _).mp
      ((isCollisionConserved_iff a _).mp hColl 0 (by omega))
    have hb : contactDist a 0 (by omega) = 1 := by
      rw [contactDist_def]; norm_num [a]
    rw [hb, adjMomSwap_collisionSubst_comm] at h0
    let pt : PhaseVar 3 → ℂ := fun v => match v with
      | Sum.inl _ => 0
      | Sum.inr i => if i = 0 then 1 else 0
    have hev := congrArg (MvPolynomial.eval pt) h0
    have hterm : ∀ j : Fin 3,
        zVar j ^ 2 * zBarVar j ^ 2 = (xVar j ^ 2 + pVar j ^ 2) ^ 2 := fun j => by
      rw [zVar_def, zBarVar_def]
      calc (xVar j + Complex.I • pVar j) ^ 2 * (xVar j - Complex.I • pVar j) ^ 2
          = ((xVar j + Complex.I • pVar j) * (xVar j - Complex.I • pVar j)) ^ 2 := by ring
        _ = (xVar j ^ 2 - (Complex.I • pVar j) ^ 2) ^ 2 := by ring
        _ = (xVar j ^ 2 + pVar j ^ 2) ^ 2 := by
            rw [smul_pow, Complex.I_sq, neg_one_smul, sub_neg_eq_add]
    have hpow : phasePowerSum (N := 3) 2 2 = ∑ j : Fin 3, (xVar j ^ 2 + pVar j ^ 2) ^ 2 := by
      rw [phasePowerSum_def]
      exact Finset.sum_congr rfl fun j _ => hterm j
    rw [hpow] at hev
    simp only [Fin.sum_univ_three, map_add, map_pow, adjMomSwap_xVar, adjMomSwap_pVar,
      collisionSubst_xVar, collisionSubst_pVar] at hev
    simp only [xVar_def, pVar_def, MvPolynomial.eval_X, pt] at hev
    norm_num [Equiv.swap_apply_def] at hev
  exact ⟨fun _ => by norm_num [a], ⟨0, by norm_num [a]⟩,
    ⟨isFreeConserved_totalEnergy, isCollisionConserved_totalEnergy a, hE_mem⟩,
    ⟨isFreeConserved_comEnergy, isCollisionConserved_comEnergy a, hcm_mem⟩,
    hne, ⟨(phasePowerSum_two_two_conserved 3).1, (phasePowerSum_two_two_conserved 3).2, hnot⟩⟩

end

end Papers.arxiv_2607_18872
