module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17883.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Papers.arxiv_2610_17883.OneSpinWave

/-!
# Two-Body Wave-Function Reduction of the Two-Magnon Sector

This module formalizes Section 2.1 of `arXiv:2610.17883v1`, reducing the many-body Heisenberg
dynamics on the `d = 1`, `S = 1/2` two-excitation sector to the effective two-body Hamiltonian
`h_Λ` acting on symmetric off-diagonal periodic wave functions `\mathfrak{h}_Λ`.

## Main declarations

- `Papers.arxiv_2610_17883.IsTwoBodyWaveFn`, `TwoBodyWaveSpace`: periodic symmetric wave
  functions vanishing on the diagonal (`\eqref{PBC}`, `\eqref{psi_conditions}`).
- `Papers.arxiv_2610_17883.twoExcState`, `twoExcLinearMap`: two-excitation state map
  `Ψ = ∑_{x,y} ψ(x, y) S^+_x S^+_y Ω` (`\eqref{eq:wave_fct}`).
- `Papers.arxiv_2610_17883.inner_twoExcState`, `inner_twoExcState_ne`, `norm_sq_twoExcState`,
  `norm_sq_twoExcState_lp`: exact inner-product and norm scaling (`\eqref{eq:spinscalarproduct}`).
- `Papers.arxiv_2610_17883.negGraphLaplacian1`, `negGraphLaplacian2`: discrete graph Laplacians
  `-Δ^G_1` and `-Δ^G_2` (`\eqref{def:graphlaplacian}`).
- `Papers.arxiv_2610_17883.twoBodyHamFun`, `twoBodyHamOp`: two-body Hamiltonian `h_Λ`
  (`\eqref{eq:wave_fct_eq}`) and invariance of `TwoBodyWaveSpace`.
- `Papers.arxiv_2610_17883.heisenbergHam_twoExcState`, `twoBodyHamOp_isSymmetric_on`,
  `wave_exp_twoExcState`: intertwining identity `H_Λ Ψ = ∑ (h_Λ ψ)(x,y) S^+_x S^+_y Ω`
  (`\eqref{eq:Schrodinger_wave_fct}`), symmetry of `h_Λ` on `TwoBodyWaveSpace`, and unitary
  evolution reduction (`\eqref{eq:Schrodinger_psi_small}`).

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`, Section 2.1
  (lines 407–458, `\eqref{eq:wave_fct}`–`\eqref{eq:Schrodinger_psi_small}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Two-Excitation Wave-Function Space and Inner Product -/

section TwoBodySpace

private lemma site1_eq_iff {L : ℕ} {x y : ZMod L} :
    ((fun _ : Fin 1 ↦ x) : Site 1 L) = (fun _ : Fin 1 ↦ y) ↔ x = y :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ by subst h; rfl⟩

private lemma site1_eta {L : ℕ} (z : Site 1 L) :
    ((fun _ : Fin 1 ↦ z 0) : Site 1 L) = z := by
  funext i; rw [Fin.eq_zero i]

/-- Predicate for a two-body periodic wave function satisfying `\eqref{PBC}` and
`\eqref{psi_conditions}`: vanishing on the diagonal and symmetric under coordinate exchange. -/
def IsTwoBodyWaveFn (L : ℕ) (ψ : ZMod L → ZMod L → ℂ) : Prop :=
  (∀ x, ψ x x = 0) ∧ (∀ x y, ψ x y = ψ y x)

@[simp]
theorem isTwoBodyWaveFn_iff (L : ℕ) (ψ : ZMod L → ZMod L → ℂ) :
    IsTwoBodyWaveFn L ψ ↔ (∀ x, ψ x x = 0) ∧ (∀ x y, ψ x y = ψ y x) := by
  rfl

/-- Subspace `\mathfrak{h}_Λ` of periodic two-body wave functions satisfying
`\eqref{psi_conditions}`. -/
def TwoBodyWaveSpace (L : ℕ) : Submodule ℂ (EuclideanSpace ℂ (ZMod L × ZMod L)) where
  carrier := {ψ | IsTwoBodyWaveFn L (Function.curry ψ.ofLp)}
  add_mem' := fun {φ ψ} hφ hψ ↦
    ⟨fun x ↦ by simpa [Function.curry] using congrArg₂ (· + ·) (hφ.1 x) (hψ.1 x),
      fun x y ↦ by simpa [Function.curry] using congrArg₂ (· + ·) (hφ.2 x y) (hψ.2 x y)⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' := fun c {ψ} hψ ↦
    ⟨fun x ↦ by simpa [Function.curry] using congrArg (c * ·) (hψ.1 x),
      fun x y ↦ by simpa [Function.curry] using congrArg (c * ·) (hψ.2 x y)⟩

@[simp]
theorem mem_twoBodyWaveSpace_iff (L : ℕ) (ψ : EuclideanSpace ℂ (ZMod L × ZMod L)) :
    ψ ∈ TwoBodyWaveSpace L ↔ IsTwoBodyWaveFn L (Function.curry ψ.ofLp) := by
  rfl

/-- Two-excitation state `Ψ = ∑_{x,y ∈ Λ} ψ(x, y) S^+_x S^+_y Ω` (`\eqref{eq:wave_fct}`). -/
noncomputable def twoExcState (L : ℕ) [NeZero L] (ψ : ZMod L → ZMod L → ℂ) :
    SpinChainSpace 1 L 1 :=
  ∑ x : ZMod L, ∑ y : ZMod L,
    ψ x y • spinPlusAt 1 L 1 (fun _ ↦ x) (spinPlusAt 1 L 1 (fun _ ↦ y) (vacuumState 1 L 1))

theorem twoExcState_def (L : ℕ) [NeZero L] (ψ : ZMod L → ZMod L → ℂ) :
    twoExcState L ψ =
      ∑ x : ZMod L, ∑ y : ZMod L,
        ψ x y • spinPlusAt 1 L 1 (fun _ ↦ x)
          (spinPlusAt 1 L 1 (fun _ ↦ y) (vacuumState 1 L 1)) := by
  rfl

theorem twoExcState_add (L : ℕ) [NeZero L] (ψ₁ ψ₂ : ZMod L → ZMod L → ℂ) :
    twoExcState L (fun x y ↦ ψ₁ x y + ψ₂ x y) = twoExcState L ψ₁ + twoExcState L ψ₂ := by
  simp only [twoExcState_def, add_smul, Finset.sum_add_distrib]

theorem twoExcState_smul (L : ℕ) [NeZero L] (c : ℂ) (ψ : ZMod L → ZMod L → ℂ) :
    twoExcState L (fun x y ↦ c * ψ x y) = c • twoExcState L ψ := by
  simp only [twoExcState_def, Finset.smul_sum, smul_smul]

theorem twoExcState_zero (L : ℕ) [NeZero L] :
    twoExcState L (fun _ _ ↦ 0) = 0 := by
  simp [twoExcState_def]

/-- Continuous linear map sending a two-body wave function to its two-excitation state
`\eqref{eq:wave_fct}`. -/
noncomputable def twoExcLinearMap (L : ℕ) [NeZero L] :
    EuclideanSpace ℂ (ZMod L × ZMod L) →L[ℂ] SpinChainSpace 1 L 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ twoExcState L (Function.curry ψ.ofLp)
      map_add' := fun φ ψ ↦ twoExcState_add L (Function.curry φ.ofLp) (Function.curry ψ.ofLp)
      map_smul' := fun c ψ ↦ twoExcState_smul L c (Function.curry ψ.ofLp) }

@[simp]
theorem twoExcLinearMap_apply (L : ℕ) [NeZero L] (ψ : EuclideanSpace ℂ (ZMod L × ZMod L)) :
    twoExcLinearMap L ψ = twoExcState L (Function.curry ψ.ofLp) := by
  rfl

/-- Exact inner-product scaling on `\mathfrak{h}_Λ` (`\eqref{eq:spinscalarproduct}`):
`⟪Ψ₁, Ψ₂⟫ = 2 ∑_{x,y} conj(ψ₁(x,y)) ψ₂(x,y)`. -/
theorem inner_twoExcState (L : ℕ) [NeZero L] {ψ₁ ψ₂ : ZMod L → ZMod L → ℂ}
    (h₁ : IsTwoBodyWaveFn L ψ₁) (h₂ : IsTwoBodyWaveFn L ψ₂) :
    ⟪twoExcState L ψ₁, twoExcState L ψ₂⟫_ℂ =
      2 * ∑ x : ZMod L, ∑ y : ZMod L, starRingEnd ℂ (ψ₁ x y) * ψ₂ x y := by
  rw [twoExcState_def, twoExcState_def, sum_inner]
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  have hswap (f : ZMod L → ZMod L → ZMod L → ZMod L → ℂ) :
      (∑ x, ∑ y, ∑ u, ∑ v, f x y u v) = ∑ u, ∑ v, ∑ x, ∑ y, f x y u v := by
    calc (∑ x, ∑ y, ∑ u, ∑ v, f x y u v)
      _ = ∑ x, ∑ u, ∑ v, ∑ y, f x y u v := Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u, ∑ x, ∑ v, ∑ y, f x y u v := Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ x, ∑ y, f x y u v := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [h₁.1 u, h₂.1 u]
    · have hinner (x y : ZMod L) :
          ⟪spinPlusAt 1 L 1 (fun _ ↦ x) (spinPlusAt 1 L 1 (fun _ ↦ y) (vacuumState 1 L 1)),
            spinPlusAt 1 L 1 (fun _ ↦ u) (spinPlusAt 1 L 1 (fun _ ↦ v) (vacuumState 1 L 1))⟫_ℂ =
            if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : ℂ) else 0 := by
        rw [inner_spinPlus_pair_vacuum (d := 1) (L := L) (twoS := 1) le_rfl
          (mt site1_eq_iff.mp huv)]
        simp only [site1_eq_iff, Nat.cast_one, one_pow, Complex.ofReal_one]
      have hsum_y (x : ZMod L) :
          ∑ y : ZMod L, starRingEnd ℂ (ψ₁ x y) *
            (ψ₂ u v * if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : ℂ) else 0) =
          (if x = u then starRingEnd ℂ (ψ₁ u v) * ψ₂ u v else 0) +
            (if x = v then starRingEnd ℂ (ψ₁ v u) * ψ₂ u v else 0) := by
        by_cases hxu : x = u
        · subst hxu; simp [huv, mul_ite, Finset.sum_ite_eq']
        · by_cases hxv : x = v
          · subst hxv; simp [Ne.symm huv, mul_ite, Finset.sum_ite_eq']
          · simp [hxu, hxv]
      simp_rw [hinner, hsum_y]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h₁.2 v u]; ring

/-- Inner-product scaling restricted to off-diagonal pairs `x ≠ y`
(`\eqref{eq:spinscalarproduct}`). -/
theorem inner_twoExcState_ne (L : ℕ) [NeZero L] {ψ₁ ψ₂ : ZMod L → ZMod L → ℂ}
    (h₁ : IsTwoBodyWaveFn L ψ₁) (h₂ : IsTwoBodyWaveFn L ψ₂) :
    ⟪twoExcState L ψ₁, twoExcState L ψ₂⟫_ℂ =
      2 * ∑ p ∈ Finset.univ.filter (fun p : ZMod L × ZMod L ↦ p.1 ≠ p.2),
        starRingEnd ℂ (ψ₁ p.1 p.2) * ψ₂ p.1 p.2 := by
  rw [inner_twoExcState L h₁ h₂, ← Fintype.sum_prod_type']
  congr 1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨x, y⟩ _ hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
  subst hnot; simp [h₁.1 x]

/-- Inner-product scaling on `TwoBodyWaveSpace L` in terms of `twoExcLinearMap`. -/
theorem inner_twoExcLinearMap (L : ℕ) [NeZero L] {φ ψ : EuclideanSpace ℂ (ZMod L × ZMod L)}
    (hφ : φ ∈ TwoBodyWaveSpace L) (hψ : ψ ∈ TwoBodyWaveSpace L) :
    ⟪twoExcLinearMap L φ, twoExcLinearMap L ψ⟫_ℂ = 2 * ⟪φ, ψ⟫_ℂ := by
  rw [twoExcLinearMap_apply, twoExcLinearMap_apply, inner_twoExcState L hφ hψ,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  exact congrArg (2 * ·)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Norm-squared identity `‖Ψ‖² = 2 ∑_{x,y} |ψ(x,y)|²` (`\eqref{eq:spinscalarproduct}`). -/
theorem norm_sq_twoExcState (L : ℕ) [NeZero L] {ψ : ZMod L → ZMod L → ℂ}
    (hψ : IsTwoBodyWaveFn L ψ) :
    ‖twoExcState L ψ‖ ^ 2 = 2 * ∑ x : ZMod L, ∑ y : ZMod L, ‖ψ x y‖ ^ 2 := by
  have h := inner_twoExcState L hψ hψ
  rw [inner_self_eq_norm_sq_to_K] at h
  have hterm (x y : ZMod L) : starRingEnd ℂ (ψ x y) * ψ x y = ((‖ψ x y‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul, Complex.ofReal_sum] using h)

/-- Norm-squared identity in `EuclideanSpace` form (`\eqref{eq:spinscalarproduct}`). -/
theorem norm_sq_twoExcState_lp (L : ℕ) [NeZero L] {ψ : ZMod L → ZMod L → ℂ}
    (hψ : IsTwoBodyWaveFn L ψ) :
    ‖twoExcState L ψ‖ ^ 2 = 2 * ‖WithLp.toLp 2 (Function.uncurry ψ)‖ ^ 2 := by
  rw [norm_sq_twoExcState L hψ, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; rfl

end TwoBodySpace

/-! ### 2. Discrete Graph Laplacians and Effective Two-Body Hamiltonian -/

section TwoBodyHamiltonian

/-- Discrete graph Laplacian `-Δ^G_1` acting on the first argument
(`\eqref{def:graphlaplacian}`). -/
noncomputable def negGraphLaplacian1 (L : ℕ) [NeZero L] (ψ : ZMod L → ZMod L → ℂ)
    (x y : ZMod L) : ℂ := by
  classical
  exact ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x), (ψ x y - ψ (z 0) y)

/-- Discrete graph Laplacian `-Δ^G_2` acting on the second argument
(`\eqref{def:graphlaplacian}`). -/
noncomputable def negGraphLaplacian2 (L : ℕ) [NeZero L] (ψ : ZMod L → ZMod L → ℂ)
    (x y : ZMod L) : ℂ := by
  classical
  exact ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ y), (ψ x y - ψ x (z 0))

theorem negGraphLaplacian1_def (L : ℕ) [NeZero L] (ψ : ZMod L → ZMod L → ℂ) (x y : ZMod L)
    [Fintype ↑((latticeGraph 1 L).neighborSet (fun _ ↦ x))] :
    negGraphLaplacian1 L ψ x y =
      ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x), (ψ x y - ψ (z 0) y) := by
  rw [negGraphLaplacian1]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext z; simp

theorem negGraphLaplacian2_def (L : ℕ) [NeZero L] (ψ : ZMod L → ZMod L → ℂ) (x y : ZMod L)
    [Fintype ↑((latticeGraph 1 L).neighborSet (fun _ ↦ y))] :
    negGraphLaplacian2 L ψ x y =
      ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ y), (ψ x y - ψ x (z 0)) := by
  rw [negGraphLaplacian2]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext z; simp

private lemma latticeGraph_one_neighborFinset_of_three_le {L : ℕ} (hL : 3 ≤ L)
    (x : ZMod L) [Fintype ↑((latticeGraph 1 L).neighborSet (fun _ ↦ x))] :
    (latticeGraph 1 L).neighborFinset (fun _ ↦ x) = {(fun _ ↦ x + 1), (fun _ ↦ x - 1)} := by
  have hupd (a : ZMod L) : Function.update ((fun _ : Fin 1 ↦ x) : Site 1 L) 0 a = (fun _ ↦ a) := by
    ext i; rw [Fin.eq_zero i]; simp
  have h1 : ((fun _ : Fin 1 ↦ x) : Site 1 L) ≠ (fun _ : Fin 1 ↦ x + 1) := by
    rw [← hupd (x + 1)]; exact site_update_add_one_ne (d := 1) (L := L) (by omega) (fun _ ↦ x) 0
  have h2 : ((fun _ : Fin 1 ↦ x) : Site 1 L) ≠ (fun _ : Fin 1 ↦ x - 1) := fun heq ↦
    h1 (site1_eq_iff.mpr (by have hx := site1_eq_iff.mp heq; linear_combination -hx))
  ext z
  rw [SimpleGraph.mem_neighborFinset, latticeGraph_adj_iff, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨j, hzx, _⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ ⟨0, Or.inl (hupd _).symm, h1⟩)
    (fun h ↦ h ▸ ⟨0, Or.inr (hupd _).symm, h2⟩)⟩
  rw [Fin.eq_zero j] at hzx
  exact hzx.elim (fun h ↦ Or.inl (h.trans (hupd _))) (fun h ↦ Or.inr (h.trans (hupd _)))

private lemma site1_add_one_ne_sub_one {L : ℕ} (hL : 3 ≤ L) (x : ZMod L) :
    ((fun _ : Fin 1 ↦ x + 1) : Site 1 L) ≠ (fun _ : Fin 1 ↦ x - 1) := fun heq ↦ by
  have h2 : (2 : ZMod L) = 0 := by have hx := site1_eq_iff.mp heq; linear_combination hx
  have hval := congrArg ZMod.val h2
  have : NeZero L := ⟨by omega⟩
  rw [ZMod.val_zero, show (2 : ZMod L) = ((2 : ℕ) : ZMod L) from rfl,
    ZMod.val_natCast, Nat.mod_eq_of_lt hL] at hval
  omega

/-- Explicit formula for `-Δ^G_1` when `L ≥ 3`. -/
theorem negGraphLaplacian1_eq_of_three_le (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (ψ : ZMod L → ZMod L → ℂ) (x y : ZMod L) :
    negGraphLaplacian1 L ψ x y = 2 * ψ x y - ψ (x + 1) y - ψ (x - 1) y := by
  classical
  rw [negGraphLaplacian1_def, latticeGraph_one_neighborFinset_of_three_le hL x,
    Finset.sum_pair (site1_add_one_ne_sub_one hL x)]
  ring

/-- Explicit formula for `-Δ^G_2` when `L ≥ 3`. -/
theorem negGraphLaplacian2_eq_of_three_le (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (ψ : ZMod L → ZMod L → ℂ) (x y : ZMod L) :
    negGraphLaplacian2 L ψ x y = 2 * ψ x y - ψ x (y + 1) - ψ x (y - 1) := by
  classical
  rw [negGraphLaplacian2_def, latticeGraph_one_neighborFinset_of_three_le hL y,
    Finset.sum_pair (site1_add_one_ne_sub_one hL y)]
  ring

/-- Pointwise formula for the effective two-body Hamiltonian `h_Λ` (`\eqref{eq:wave_fct_eq}`). -/
noncomputable def twoBodyHamFun (L : ℕ) [NeZero L] (ψ : ZMod L → ZMod L → ℂ)
    (x y : ZMod L) : ℂ := by
  classical
  exact if x = y then 0
    else if (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ y) then
      (1 / 2 : ℂ) * negGraphLaplacian1 L ψ x y +
        (1 / 2 : ℂ) * negGraphLaplacian2 L ψ x y - ψ x y
    else
      (1 / 2 : ℂ) * negGraphLaplacian1 L ψ x y +
        (1 / 2 : ℂ) * negGraphLaplacian2 L ψ x y

theorem twoBodyHamFun_def (L : ℕ) [NeZero L] (ψ : ZMod L → ZMod L → ℂ) (x y : ZMod L)
    [Decidable ((latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ y))] :
    twoBodyHamFun L ψ x y =
      if x = y then 0
      else if (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ y) then
        (1 / 2 : ℂ) * negGraphLaplacian1 L ψ x y +
          (1 / 2 : ℂ) * negGraphLaplacian2 L ψ x y - ψ x y
      else
        (1 / 2 : ℂ) * negGraphLaplacian1 L ψ x y +
          (1 / 2 : ℂ) * negGraphLaplacian2 L ψ x y := by
  classical rw [twoBodyHamFun]; split_ifs <;> rfl

theorem twoBodyHamFun_diag (L : ℕ) [NeZero L] (ψ : ZMod L → ZMod L → ℂ) (x : ZMod L) :
    twoBodyHamFun L ψ x x = 0 := by
  classical rw [twoBodyHamFun_def]; simp

theorem twoBodyHamFun_of_adj (L : ℕ) [NeZero L] (ψ : ZMod L → ZMod L → ℂ) {x y : ZMod L}
    (hadj : (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ y)) :
    twoBodyHamFun L ψ x y =
      (1 / 2 : ℂ) * negGraphLaplacian1 L ψ x y +
        (1 / 2 : ℂ) * negGraphLaplacian2 L ψ x y - ψ x y := by
  classical
  have hne : x ≠ y := fun h ↦ (latticeGraph 1 L).ne_of_adj hadj (site1_eq_iff.mpr h)
  simp only [twoBodyHamFun_def, hne, hadj, ↓reduceIte]

theorem twoBodyHamFun_of_not_adj (L : ℕ) [NeZero L] (ψ : ZMod L → ZMod L → ℂ) {x y : ZMod L}
    (hne : x ≠ y) (hnadj : ¬ (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ y)) :
    twoBodyHamFun L ψ x y =
      (1 / 2 : ℂ) * negGraphLaplacian1 L ψ x y +
        (1 / 2 : ℂ) * negGraphLaplacian2 L ψ x y := by
  classical simp only [twoBodyHamFun_def, hne, hnadj, ↓reduceIte]

/-- Continuous linear operator `h_Λ` on `EuclideanSpace ℂ (ZMod L × ZMod L)`
(`\eqref{eq:wave_fct_eq}`). -/
noncomputable def twoBodyHamOp (L : ℕ) [NeZero L] :
    EuclideanSpace ℂ (ZMod L × ZMod L) →L[ℂ] EuclideanSpace ℂ (ZMod L × ZMod L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 (Function.uncurry (twoBodyHamFun L (Function.curry ψ.ofLp)))
      map_add' := fun φ ψ ↦ by
        classical
        ext ⟨x, y⟩
        change twoBodyHamFun L (fun a b ↦ φ.ofLp (a, b) + ψ.ofLp (a, b)) x y =
          twoBodyHamFun L (Function.curry φ.ofLp) x y +
            twoBodyHamFun L (Function.curry ψ.ofLp) x y
        simp only [twoBodyHamFun_def, negGraphLaplacian1_def, negGraphLaplacian2_def,
          Function.curry]
        have ha (a b c d : ℂ) : (a + b) - (c + d) = (a - c) + (b - d) := by ring
        simp_rw [ha, Finset.sum_add_distrib]; split_ifs <;> ring
      map_smul' := fun c ψ ↦ by
        classical
        ext ⟨x, y⟩
        change twoBodyHamFun L (fun a b ↦ c * ψ.ofLp (a, b)) x y =
          c * twoBodyHamFun L (Function.curry ψ.ofLp) x y
        simp only [twoBodyHamFun_def, negGraphLaplacian1_def, negGraphLaplacian2_def,
          Function.curry, ← mul_sub, ← Finset.mul_sum]
        split_ifs <;> ring }

theorem twoBodyHamOp_def (L : ℕ) [NeZero L] (ψ : EuclideanSpace ℂ (ZMod L × ZMod L)) :
    twoBodyHamOp L ψ =
      WithLp.toLp 2 (Function.uncurry (twoBodyHamFun L (Function.curry ψ.ofLp))) := by
  rfl

@[simp]
theorem twoBodyHamOp_apply (L : ℕ) [NeZero L] (ψ : EuclideanSpace ℂ (ZMod L × ZMod L))
    (p : ZMod L × ZMod L) :
    (twoBodyHamOp L ψ).ofLp p = twoBodyHamFun L (Function.curry ψ.ofLp) p.1 p.2 := by
  rfl

/-- `h_Λ` preserves the two-body wave-function symmetry and diagonal vanishing conditions. -/
theorem twoBodyHamFun_isTwoBodyWaveFn (L : ℕ) [NeZero L] {ψ : ZMod L → ZMod L → ℂ}
    (hψ : IsTwoBodyWaveFn L ψ) :
    IsTwoBodyWaveFn L (twoBodyHamFun L ψ) := by
  classical
  refine ⟨fun x ↦ twoBodyHamFun_diag L ψ x, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hswap1 : negGraphLaplacian1 L ψ y x = negGraphLaplacian2 L ψ x y := by
      simp only [negGraphLaplacian1_def, negGraphLaplacian2_def]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [hψ.2 y x, hψ.2 (z 0) x]
    have hswap2 : negGraphLaplacian2 L ψ y x = negGraphLaplacian1 L ψ x y := by
      simp only [negGraphLaplacian1_def, negGraphLaplacian2_def]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [hψ.2 y x, hψ.2 y (z 0)]
    by_cases hadj : (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ y)
    · rw [twoBodyHamFun_of_adj L ψ hadj, twoBodyHamFun_of_adj L ψ hadj.symm,
        hswap1, hswap2, hψ.2 y x]; ring
    · have hadj' : ¬ (latticeGraph 1 L).Adj (fun _ ↦ y) (fun _ ↦ x) := fun h ↦ hadj h.symm
      rw [twoBodyHamFun_of_not_adj L ψ hxy hadj,
        twoBodyHamFun_of_not_adj L ψ (Ne.symm hxy) hadj', hswap1, hswap2]; ring

/-- `TwoBodyWaveSpace L` is invariant under `twoBodyHamOp L`. -/
theorem twoBodyHamOp_mem_twoBodyWaveSpace (L : ℕ) [NeZero L]
    {ψ : EuclideanSpace ℂ (ZMod L × ZMod L)} (hψ : ψ ∈ TwoBodyWaveSpace L) :
    twoBodyHamOp L ψ ∈ TwoBodyWaveSpace L := by
  rw [mem_twoBodyWaveSpace_iff] at hψ ⊢
  exact twoBodyHamFun_isTwoBodyWaveFn L hψ

end TwoBodyHamiltonian

/-! ### 3. Two-Body Schrödinger Reduction and Unitary Time Evolution -/

section SchrodingerReduction

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma spinPlusAt_configKet_half {d L : ℕ} [NeZero L] (w : Site d L)
    (σ : Site d L → Fin 2) :
    spinPlusAt d L 1 w (configKet σ) =
      if σ w = 0 then configKet (Function.update σ w 1) else 0 := by
  rw [spinPlusAt_configKet]
  rcases fin2_cases (σ w) with h | h <;> simp [h]

private lemma spinMinusAt_configKet_half {d L : ℕ} [NeZero L] (w : Site d L)
    (σ : Site d L → Fin 2) :
    spinMinusAt d L 1 w (configKet σ) =
      if σ w = 1 then configKet (Function.update σ w 0) else 0 := by
  rw [spinMinusAt_configKet]
  rcases fin2_cases (σ w) with h | h <;> simp [h]

private lemma heisenbergBondPMOp_configKet_half {d L : ℕ} [NeZero L]
    {u v : Site d L} (huv : u ≠ v) (σ : Site d L → Fin 2) :
    heisenbergBondPMOp d L 1 u v (configKet σ) =
      if σ u = σ v then 0
      else (2 : ℂ)⁻¹ • (configKet σ -
        configKet (Function.update (Function.update σ v (σ u)) u (σ v))) := by
  rw [heisenbergBondPMOp_def]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, add_apply,
    ContinuousLinearMap.comp_apply, spinThreeAt_configKet, map_smul,
    spinPlusAt_configKet_half, spinMinusAt_configKet_half]
  rcases fin2_cases (σ u) with hu | hu <;> rcases fin2_cases (σ v) with hv | hv <;>
    simp [hu, hv, spinPlusAt_configKet_half, spinMinusAt_configKet_half,
      Function.update_of_ne huv, spinVal_def, spinMag_def, smul_smul] <;>
    module

private noncomputable def pairKet (L : ℕ) [NeZero L] (x y : Site 1 L) : SpinChainSpace 1 L 1 :=
  spinPlusAt 1 L 1 x (spinPlusAt 1 L 1 y (vacuumState 1 L 1))

private lemma pairKet_comm (L : ℕ) [NeZero L] (x y : Site 1 L) :
    pairKet L x y = pairKet L y x := by
  simpa [pairKet] using congrArg (fun f ↦ f (vacuumState 1 L 1)) (spinPlusAt_commute x y)

private lemma pairKet_self (L : ℕ) [NeZero L] (x : Site 1 L) :
    pairKet L x x = 0 := by
  simpa [pairKet] using congrArg (fun f ↦ f (vacuumState 1 L 1)) (spinPlusAt_sq_half_eq_zero x)

private lemma pairKet_eq_configKet {L : ℕ} [NeZero L] {x y : Site 1 L} (hxy : x ≠ y) :
    pairKet L x y = configKet (Function.update (Function.update (fun _ ↦ 0) y 1) x 1) := by
  simpa [pairKet] using spinPlusAt_spinPlusAt_vacuum_eq (d := 1) (L := L) (twoS := 1) le_rfl hxy

private lemma heisenbergBondPMOp_pairKet_eq_zero {L : ℕ} [NeZero L]
    {u v x y : Site 1 L} (huv : u ≠ v) (hxy : x ≠ y)
    (h : (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨ (u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y)) :
    heisenbergBondPMOp 1 L 1 u v (pairKet L x y) = 0 := by
  rw [pairKet_eq_configKet hxy, heisenbergBondPMOp_configKet_half huv]
  have heq : Function.update (Function.update (fun _ : Site 1 L ↦ (0 : Fin 2)) y 1) x 1 u =
      Function.update (Function.update (fun _ : Site 1 L ↦ (0 : Fin 2)) y 1) x 1 v := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hux, huy, hvx, hvy⟩ <;>
      simp [Function.update_of_ne, hxy.symm, *]
  simp [heq]

private lemma heisenbergBondPMOp_pairKet_left {L : ℕ} [NeZero L]
    {x y z : Site 1 L} (hxy : x ≠ y) (hxz : x ≠ z) (hzy : z ≠ y) :
    heisenbergBondPMOp 1 L 1 x z (pairKet L x y) =
      (2 : ℂ)⁻¹ • (pairKet L x y - pairKet L z y) := by
  rw [pairKet_eq_configKet hxy, pairKet_eq_configKet hzy, heisenbergBondPMOp_configKet_half hxz]
  have hx : Function.update (Function.update (fun _ : Site 1 L ↦ (0 : Fin 2)) y 1) x 1 x = 1 :=
    Function.update_self _ _ _
  have hz : Function.update (Function.update (fun _ : Site 1 L ↦ (0 : Fin 2)) y 1) x 1 z = 0 := by
    rw [Function.update_of_ne hxz.symm, Function.update_of_ne hzy]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [hx, hz, h10, ↓reduceIte]
  congr 3; ext w
  by_cases hwx : w = x
  · subst hwx; simp [hxz, hxy]
  · by_cases hwz : w = z
    · subst hwz; simp [hwx]
    · by_cases hwy : w = y
      · subst hwy; simp [hwx, hwz]
      · simp [hwx, hwz, hwy]

private lemma heisenbergBondPMOp_pairKet_right {L : ℕ} [NeZero L]
    {x y z : Site 1 L} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    heisenbergBondPMOp 1 L 1 y z (pairKet L x y) =
      (2 : ℂ)⁻¹ • (pairKet L x y - pairKet L x z) := by
  rw [pairKet_comm L x y, heisenbergBondPMOp_pairKet_left hxy.symm hyz hzx, pairKet_comm L z x]

private lemma heisenbergHam_pairKet {L : ℕ} [NeZero L] {x y : Site 1 L} (hxy : x ≠ y)
    [Fintype ↑((latticeGraph 1 L).neighborSet x)] [Fintype ↑((latticeGraph 1 L).neighborSet y)]
    [Decidable ((latticeGraph 1 L).Adj x y)] :
    heisenbergHam 1 L 1 (pairKet L x y) =
      (2 : ℂ)⁻¹ • ∑ z ∈ (latticeGraph 1 L).neighborFinset x, (pairKet L x y - pairKet L z y) +
      (2 : ℂ)⁻¹ • ∑ z ∈ (latticeGraph 1 L).neighborFinset y, (pairKet L x y - pairKet L x z) -
      if (latticeGraph 1 L).Adj x y then pairKet L x y else 0 := by
  classical
  rw [heisenbergHam_eq_heisenbergHamPM, heisenbergHamPM_def, sum_apply]
  let F : Sym2 (Site 1 L) → SpinChainSpace 1 L 1 := fun e ↦
    Sym2.lift ⟨fun u v ↦ heisenbergBondPMOp 1 L 1 u v,
      fun u v ↦ if h : u = v then by subst h; rfl else heisenbergBondPMOp_symm 1 L 1 h⟩
      e (pairKet L x y)
  let Nx := (latticeGraph 1 L).neighborFinset x
  let Ny := (latticeGraph 1 L).neighborFinset y
  let E₁ : Finset (Sym2 (Site 1 L)) := (Nx.erase y).image (fun z ↦ s(x, z))
  let E₂ : Finset (Sym2 (Site 1 L)) := (Ny.erase x).image (fun z ↦ s(y, z))
  have hsub (w a : Site 1 L) [Fintype ↑((latticeGraph 1 L).neighborSet w)] :
      (((latticeGraph 1 L).neighborFinset w).erase a).image (fun z ↦ s(w, z)) ⊆
        (latticeGraph 1 L).edgeFinset := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hz))
  have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    rcases Finset.mem_image.mp he₁ with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨z₂, hz₂, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hyx, _⟩ | ⟨hyz, _⟩
    · exact hxy hyx.symm
    · exact (Finset.ne_of_mem_erase hz₁) hyz.symm
  have hmem₁ {w : Site 1 L} (hwy : w ≠ y) (hadj : (latticeGraph 1 L).Adj x w) :
      s(x, w) ∈ E₁ ∪ E₂ := Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨w, Finset.mem_erase.mpr ⟨hwy, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩, rfl⟩)
  have hmem₂ {w : Site 1 L} (hwx : w ≠ x) (hadj : (latticeGraph 1 L).Adj y w) :
      s(y, w) ∈ E₁ ∪ E₂ := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨w, Finset.mem_erase.mpr ⟨hwx, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩, rfl⟩)
  have hsum_edge : ∑ e ∈ (latticeGraph 1 L).edgeFinset, F e = ∑ e ∈ E₁ ∪ E₂, F e := by
    symm
    refine Finset.sum_subset (Finset.union_subset (hsub x y) (hsub y x)) fun e he hnot ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (latticeGraph 1 L).Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have huv : u ≠ v := (latticeGraph 1 L).ne_of_adj hadj
      change heisenbergBondPMOp 1 L 1 u v (pairKet L x y) = 0
      by_cases hux : u = x
      · subst hux; by_cases hvy : v = y
        · exact heisenbergBondPMOp_pairKet_eq_zero huv hxy (Or.inl ⟨rfl, hvy⟩)
        · exact absurd (hmem₁ hvy hadj) hnot
      · by_cases huy : u = y
        · subst huy; by_cases hvx : v = x
          · exact heisenbergBondPMOp_pairKet_eq_zero huv hxy (Or.inr (Or.inl ⟨rfl, hvx⟩))
          · exact absurd (hmem₂ hvx hadj) hnot
        · by_cases hvx : v = x
          · subst hvx; exact absurd (by simpa [Sym2.eq_swap] using hmem₁ huy hadj.symm) hnot
          · by_cases hvy : v = y
            · subst hvy; exact absurd (by simpa [Sym2.eq_swap] using hmem₂ hux hadj.symm) hnot
            · exact heisenbergBondPMOp_pairKet_eq_zero huv hxy
                (Or.inr (Or.inr ⟨hux, huy, hvx, hvy⟩))
  have hinj (w a b : Site 1 L) (hab : s(w, a) = s(w, b)) : a = b := by
    rw [Sym2.eq_iff] at hab
    exact hab.elim (fun h ↦ h.2) (fun h ↦ h.2.trans h.1)
  have hE₁ : ∑ e ∈ E₁, F e = (2 : ℂ)⁻¹ • ∑ z ∈ Nx.erase y, (pairKet L x y - pairKet L z y) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj x a b h), Finset.smul_sum]
    exact Finset.sum_congr rfl fun z hz ↦ heisenbergBondPMOp_pairKet_left hxy
      ((latticeGraph 1 L).ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_of_mem_erase hz))) (Finset.ne_of_mem_erase hz)
  have hE₂ : ∑ e ∈ E₂, F e = (2 : ℂ)⁻¹ • ∑ z ∈ Ny.erase x, (pairKet L x y - pairKet L x z) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj y a b h), Finset.smul_sum]
    exact Finset.sum_congr rfl fun z hz ↦ heisenbergBondPMOp_pairKet_right hxy
      ((latticeGraph 1 L).ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_of_mem_erase hz))) (Finset.ne_of_mem_erase hz)
  change ∑ e ∈ (latticeGraph 1 L).edgeFinset, F e = _
  rw [hsum_edge, Finset.sum_union hdisj, hE₁, hE₂]
  by_cases hadj : (latticeGraph 1 L).Adj x y
  · have hs₁ := (Finset.add_sum_erase Nx (fun z ↦ pairKet L x y - pairKet L z y)
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)).symm
    have hs₂ := (Finset.add_sum_erase Ny (fun z ↦ pairKet L x y - pairKet L x z)
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm)).symm
    simp only [hadj, ↓reduceIte]
    rw [hs₁, hs₂]; simp only [pairKet_self, sub_zero, smul_add]; module
  · have hyN : y ∉ Nx := fun h ↦ hadj ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
    have hxN : x ∉ Ny := fun h ↦ hadj ((SimpleGraph.mem_neighborFinset _ _ _).mp h).symm
    simp only [hadj, ↓reduceIte, sub_zero, Finset.erase_eq_of_notMem hyN,
      Finset.erase_eq_of_notMem hxN]; rfl

private lemma sum_neighbor_swap {L : ℕ} [NeZero L]
    (F : ZMod L → ZMod L → SpinChainSpace 1 L 1)
    [∀ x : ZMod L, Fintype ↑((latticeGraph 1 L).neighborSet (fun _ ↦ x))] :
    (∑ x : ZMod L, ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x), F x (z 0)) =
      ∑ x : ZMod L, ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x), F (z 0) x := by
  classical
  have hite (G : ZMod L → ZMod L → SpinChainSpace 1 L 1) :
      (∑ x : ZMod L, ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x), G x (z 0)) =
      ∑ x : ZMod L, ∑ w : ZMod L,
        if (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ w) then G x w else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun z _ ↦ z 0)
        (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [site1_eta z]; exact (SimpleGraph.mem_neighborFinset _ _ _).mp hz⟩)
        (fun z₁ _ z₂ _ heq ↦ by rw [← site1_eta z₁, ← site1_eta z₂, heq])
        (fun w hw ↦ ⟨fun _ ↦ w,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2, rfl⟩)
        (fun _ _ ↦ rfl)
  rw [hite F, hite (fun x w ↦ F w x), Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hadj : (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ w)
  · simp [hadj, hadj.symm]
  · simp [hadj, show ¬ (latticeGraph 1 L).Adj (fun _ ↦ w) (fun _ ↦ x) from fun h ↦ hadj h.symm]

private lemma sum_laplacian1_pairKet {L : ℕ} [NeZero L] (φ : ZMod L → ZMod L → ℂ)
    [∀ x : ZMod L, Fintype ↑((latticeGraph 1 L).neighborSet (fun _ ↦ x))] :
    (∑ x : ZMod L, ∑ y : ZMod L,
      φ x y • ((2 : ℂ)⁻¹ • ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x),
        (pairKet L (fun _ ↦ x) (fun _ ↦ y) - pairKet L z (fun _ ↦ y)))) =
    ∑ x : ZMod L, ∑ y : ZMod L,
      ((1 / 2 : ℂ) * negGraphLaplacian1 L φ x y) • pairKet L (fun _ ↦ x) (fun _ ↦ y) := by
  have hsplit (x y : ZMod L) :
      φ x y • ((2 : ℂ)⁻¹ • ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x),
        (pairKet L (fun _ ↦ x) (fun _ ↦ y) - pairKet L z (fun _ ↦ y))) =
      (2 : ℂ)⁻¹ • (∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x),
          φ x y • pairKet L (fun _ ↦ x) (fun _ ↦ y)) -
        (2 : ℂ)⁻¹ • (∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x),
          φ x y • pairKet L (fun _ ↦ z 0) (fun _ ↦ y)) := by
    rw [smul_comm, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum, Finset.smul_sum, smul_sub]
    congr 2; exact Finset.sum_congr rfl fun z _ ↦ by rw [site1_eta z]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hhop :
      (∑ x : ZMod L, ∑ y : ZMod L, (2 : ℂ)⁻¹ •
        ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x),
          φ x y • pairKet L (fun _ ↦ z 0) (fun _ ↦ y)) =
      ∑ x : ZMod L, ∑ y : ZMod L, (2 : ℂ)⁻¹ •
        ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x),
          φ (z 0) y • pairKet L (fun _ ↦ x) (fun _ ↦ y) := by
    have hpull (G : ZMod L → ZMod L → SpinChainSpace 1 L 1) :
        (∑ x : ZMod L, ∑ y : ZMod L, (2 : ℂ)⁻¹ • G x y) =
        (2 : ℂ)⁻¹ • ∑ x : ZMod L, ∑ y : ZMod L, G x y := by simp_rw [← Finset.smul_sum]
    rw [hpull, hpull]; congr 1
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦
      sum_neighbor_swap (fun x w ↦ φ x y • pairKet L (fun _ ↦ w) (fun _ ↦ y))
  rw [hhop, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← smul_sub, ← Finset.sum_sub_distrib, negGraphLaplacian1_def]
    simp_rw [← sub_smul, ← Finset.sum_smul, smul_smul, one_div]

/-- Two-body Schrödinger reduction `\eqref{eq:Schrodinger_wave_fct}`: on `TwoBodyWaveSpace`,
the many-body Heisenberg Hamiltonian `H_Λ` acts via the effective two-body operator `h_Λ`. -/
theorem heisenbergHam_twoExcState (L : ℕ) [NeZero L] {ψ : ZMod L → ZMod L → ℂ}
    (hψ : IsTwoBodyWaveFn L ψ) :
    heisenbergHam 1 L 1 (twoExcState L ψ) = twoExcState L (twoBodyHamFun L ψ) := by
  classical
  have hL_eq : heisenbergHam 1 L 1 (twoExcState L ψ) =
      (∑ x : ZMod L, ∑ y : ZMod L,
        ψ x y • ((2 : ℂ)⁻¹ • ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ x),
          (pairKet L (fun _ ↦ x) (fun _ ↦ y) - pairKet L z (fun _ ↦ y)))) +
      (∑ x : ZMod L, ∑ y : ZMod L,
        ψ x y • ((2 : ℂ)⁻¹ • ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ y),
          (pairKet L (fun _ ↦ x) (fun _ ↦ y) - pairKet L (fun _ ↦ x) z))) -
      (∑ x : ZMod L, ∑ y : ZMod L,
        ψ x y • if (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ y) then
          pairKet L (fun _ ↦ x) (fun _ ↦ y) else 0) := by
    rw [twoExcState_def, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by
      rw [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_smul, ← smul_add, ← smul_sub]
      by_cases hxy : x = y
      · subst hxy; simp [hψ.1 x]
      · exact congrArg (ψ x y • ·) (heisenbergHam_pairKet (mt site1_eq_iff.mp hxy))
  have h2 : (∑ x : ZMod L, ∑ y : ZMod L,
        ψ x y • ((2 : ℂ)⁻¹ • ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ y),
          (pairKet L (fun _ ↦ x) (fun _ ↦ y) - pairKet L (fun _ ↦ x) z))) =
      ∑ x : ZMod L, ∑ y : ZMod L,
        ((1 / 2 : ℂ) * negGraphLaplacian2 L ψ x y) • pairKet L (fun _ ↦ x) (fun _ ↦ y) := by
    calc (∑ x : ZMod L, ∑ y : ZMod L,
          ψ x y • ((2 : ℂ)⁻¹ • ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ y),
            (pairKet L (fun _ ↦ x) (fun _ ↦ y) - pairKet L (fun _ ↦ x) z)))
      _ = ∑ y : ZMod L, ∑ x : ZMod L,
            ψ x y • ((2 : ℂ)⁻¹ • ∑ z ∈ (latticeGraph 1 L).neighborFinset (fun _ ↦ y),
              (pairKet L (fun _ ↦ y) (fun _ ↦ x) - pairKet L z (fun _ ↦ x))) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
              congr 2; exact Finset.sum_congr rfl fun z _ ↦ by
                rw [pairKet_comm L _ (fun _ ↦ y), pairKet_comm L (fun _ ↦ x) z]
      _ = ∑ y : ZMod L, ∑ x : ZMod L,
            ((1 / 2 : ℂ) * negGraphLaplacian1 L (fun y x ↦ ψ x y) y x) •
              pairKet L (fun _ ↦ y) (fun _ ↦ x) := sum_laplacian1_pairKet (fun y x ↦ ψ x y)
      _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
              rw [pairKet_comm L (fun _ ↦ y) (fun _ ↦ x), negGraphLaplacian1_def,
                negGraphLaplacian2_def]
  rw [hL_eq, sum_laplacian1_pairKet ψ, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    twoExcState_def]
  refine Finset.sum_congr rfl fun x _ ↦ by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change _ = twoBodyHamFun L ψ x y • pairKet L (fun _ ↦ x) (fun _ ↦ y)
    by_cases hxy : x = y
    · subst hxy; simp [pairKet_self]
    · by_cases hadj : (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ y)
      · simp only [hadj, ↓reduceIte, twoBodyHamFun_of_adj L ψ hadj, sub_smul, add_smul]
      · simp only [hadj, ↓reduceIte, smul_zero, sub_zero,
          twoBodyHamFun_of_not_adj L ψ hxy hadj, add_smul]

/-- Symmetry of the two-body Hamiltonian `h_Λ` on `\mathfrak{h}_Λ`. -/
theorem twoBodyHamOp_isSymmetric_on (L : ℕ) [NeZero L]
    {φ ψ : EuclideanSpace ℂ (ZMod L × ZMod L)}
    (hφ : φ ∈ TwoBodyWaveSpace L) (hψ : ψ ∈ TwoBodyWaveSpace L) :
    ⟪φ, twoBodyHamOp L ψ⟫_ℂ = ⟪twoBodyHamOp L φ, ψ⟫_ℂ := by
  refine mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) ?_
  rw [← inner_twoExcLinearMap L hφ (twoBodyHamOp_mem_twoBodyWaveSpace L hψ),
    ← inner_twoExcLinearMap L (twoBodyHamOp_mem_twoBodyWaveSpace L hφ) hψ]
  simp only [twoExcLinearMap_apply]
  rw [show twoExcState L (Function.curry (twoBodyHamOp L ψ).ofLp) =
        heisenbergHam 1 L 1 (twoExcState L (Function.curry ψ.ofLp)) from
      (heisenbergHam_twoExcState L hψ).symm,
    show twoExcState L (Function.curry (twoBodyHamOp L φ).ofLp) =
        heisenbergHam 1 L 1 (twoExcState L (Function.curry φ.ofLp)) from
      (heisenbergHam_twoExcState L hφ).symm,
    ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (heisenbergHam_isSelfAdjoint 1 L 1)]

/-- Powers of `twoBodyHamOp L` preserve `TwoBodyWaveSpace L`. -/
theorem twoBodyHamOp_pow_mem_twoBodyWaveSpace (L : ℕ) [NeZero L]
    {ψ : EuclideanSpace ℂ (ZMod L × ZMod L)} (hψ : ψ ∈ TwoBodyWaveSpace L) (n : ℕ) :
    (twoBodyHamOp L ^ n) ψ ∈ TwoBodyWaveSpace L := by
  induction n with
  | zero => simpa using hψ
  | succ n ih => rw [pow_succ']; exact twoBodyHamOp_mem_twoBodyWaveSpace L ih

/-- Power intertwining `(H_Λ)^n (twoExcLinearMap ψ) = twoExcLinearMap ((h_Λ)^n ψ)` on
`TwoBodyWaveSpace L`. -/
theorem heisenbergHam_pow_twoExcLinearMap (L : ℕ) [NeZero L]
    {ψ : EuclideanSpace ℂ (ZMod L × ZMod L)} (hψ : ψ ∈ TwoBodyWaveSpace L) (n : ℕ) :
    (heisenbergHam 1 L 1 ^ n) (twoExcLinearMap L ψ) =
      twoExcLinearMap L ((twoBodyHamOp L ^ n) ψ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change heisenbergHam 1 L 1 ((heisenbergHam 1 L 1 ^ n) (twoExcLinearMap L ψ)) =
      twoExcLinearMap L (twoBodyHamOp L ((twoBodyHamOp L ^ n) ψ))
    rw [ih, twoExcLinearMap_apply, twoExcLinearMap_apply]
    exact heisenbergHam_twoExcState L (twoBodyHamOp_pow_mem_twoBodyWaveSpace L hψ n)

/-- Unitary evolution generated by `twoBodyHamOp L` preserves `TwoBodyWaveSpace L`. -/
theorem exp_twoBodyHamOp_mem_twoBodyWaveSpace (L : ℕ) [NeZero L] (z : ℂ)
    {ψ : EuclideanSpace ℂ (ZMod L × ZMod L)} (hψ : ψ ∈ TwoBodyWaveSpace L) :
    NormedSpace.exp (z • twoBodyHamOp L) ψ ∈ TwoBodyWaveSpace L := by
  have hsum : HasSum (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ • (z • twoBodyHamOp L) ^ n)) ψ)
      (NormedSpace.exp (z • twoBodyHamOp L) ψ) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • twoBodyHamOp L)).map
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (ZMod L × ZMod L)) ψ)
      (ContinuousLinearMap.continuous _)
  have hmem (n : ℕ) :
      ((n.factorial : ℂ)⁻¹ • (z • twoBodyHamOp L) ^ n) ψ ∈ TwoBodyWaveSpace L := by
    rw [smul_pow, smul_smul, smul_apply]
    exact (TwoBodyWaveSpace L).smul_mem _ (twoBodyHamOp_pow_mem_twoBodyWaveSpace L hψ n)
  have hclosed : IsClosed (TwoBodyWaveSpace L : Set (EuclideanSpace ℂ (ZMod L × ZMod L))) :=
    Submodule.isClosed_of_finiteDimensional (TwoBodyWaveSpace L)
  exact hclosed.mem_of_tendsto hsum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun s ↦ (TwoBodyWaveSpace L).sum_mem fun n _ ↦ hmem n)

/-- Two-body unitary evolution reduction (`\eqref{eq:Schrodinger_psi_small}`):
`e^{-i t H_Λ} (∑ ψ(x,y) S^+_x S^+_y Ω) = ∑ (e^{-i t h_Λ} ψ)(x,y) S^+_x S^+_y Ω`. -/
theorem wave_exp_twoExcState (L : ℕ) [NeZero L] {ψ : EuclideanSpace ℂ (ZMod L × ZMod L)}
    (hψ : ψ ∈ TwoBodyWaveSpace L) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • heisenbergHam 1 L 1)
        (twoExcState L (Function.curry ψ.ofLp)) =
      twoExcState L (Function.curry
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • twoBodyHamOp L) ψ).ofLp) := by
  let z : ℂ := -Complex.I * (t : ℂ)
  have hL : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (z • heisenbergHam 1 L 1) ^ n)
        (twoExcLinearMap L ψ))
      (NormedSpace.exp (z • heisenbergHam 1 L 1) (twoExcLinearMap L ψ)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • heisenbergHam 1 L 1)).map
      (ContinuousLinearMap.apply ℂ (SpinChainSpace 1 L 1) (twoExcLinearMap L ψ))
      (ContinuousLinearMap.continuous _)
  have hR : HasSum (fun n : ℕ ↦ twoExcLinearMap L
        (((n.factorial : ℂ)⁻¹ • (z • twoBodyHamOp L) ^ n) ψ))
      (twoExcLinearMap L (NormedSpace.exp (z • twoBodyHamOp L) ψ)) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • twoBodyHamOp L)).map
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (ZMod L × ZMod L)) ψ)
      (ContinuousLinearMap.continuous _)).map
      (twoExcLinearMap L) (twoExcLinearMap L).continuous
  have hterm (n : ℕ) :
      ((n.factorial : ℂ)⁻¹ • (z • heisenbergHam 1 L 1) ^ n) (twoExcLinearMap L ψ) =
      twoExcLinearMap L (((n.factorial : ℂ)⁻¹ • (z • twoBodyHamOp L) ^ n) ψ) := by
    rw [smul_pow, smul_pow]
    simp only [smul_apply, map_smul, heisenbergHam_pow_twoExcLinearMap L hψ n]
  simp_rw [hterm] at hL
  simpa only [twoExcLinearMap_apply] using hL.unique hR

end SchrodingerReduction

end Papers.arxiv_2610_17883
