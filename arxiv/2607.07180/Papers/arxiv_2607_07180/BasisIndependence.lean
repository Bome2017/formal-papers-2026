module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Xiao, "Schanuel Integration and
   Euler Characteristic of Semi-algebraic Sets", arXiv:2607.07180,
   https://arxiv.org/abs/2607.07180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07180.RootExtension

import PaperLib.Geometry.RealAlgebraic.OneDim
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Permutation Reduction, 2D Schanuel Fubini, and Basis Independence

Formalization of Proposition 4.4 (`prop:permutation-reduction`), two-dimensional Schanuel Fubini
for semialgebraic sets, and Theorem 4.5 / Theorem 1.1 (`thm:basis-independence-schanuel-euler`)
from `arXiv:2607.07180` (Section 4, lines 554--730, and Section 1, lines 104--106).

## Main declarations

- **Permutation reduction (Proposition 4.4)**: `permBasis`, `permBasis_def`, `permBasis_apply`,
  `integralWrt_eq_of_forall_perm`, `permutation_reduction`.
- **2D Schanuel Fubini**: `stdIntegral_swap_fin_two`.
- **Basis independence (Theorem 4.5 / Theorem 1.1)**:
  `stdIntegral_perm_indicator_of_isSemialgebraic`,
  `isIntegrable_indicator_of_isSemialgebraic`,
  `integralWrt_indicator_eq_schanuelEulerChar`, `integralWrt_indicator_eq`.

## Source correspondence

`Euler_Characteristic_of_Semi_Algebraic_Sets.tex` (Section 1,
lines 104--106; Section 4, lines 554--730): Proposition 4.4
and Theorem 4.5.

## Implementation notes

In the two-dimensional Fubini proof (source lines 618--657), passing directly to a 2D CAD cell `K`
adapted to `L₁` could introduce boundary root functions coming from `L₁ \ L` (e.g. `∂f/∂x`) whose
`x`-derivatives are not included in `L₁`. Instead, over each 1D cell `C` of the `L₁`-adapted CAD
we take the `L`-delineation `snocStackCells C ξ`: every root function `ξ i` arises from `L`, while
its graph over `C` lies inside a graph of `L₁` and is therefore `L₁`-sign-invariant, so Remark 4.3
(`monotone_root_of_closed_pderiv_one`) applies unconditionally to every `ξ i`.
-/

public section

open Filter Function MvPolynomial Set Topology
open scoped Polynomial

namespace Papers.arxiv_2607_07180

/-! ### Section 1: Permutation Reduction (Proposition 4.4) -/

section Prop4_4

/-- Reindex an ordered basis `v` of `ℝ^n` by a permutation `σ`, yielding
`v_σ = (v_{σ(0)}, …, v_{σ(n-1)})`. -/
@[expose] noncomputable def permBasis {n : ℕ} (v : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  v.reindex σ.symm

/-- Definitional unfolding of `permBasis`. -/
theorem permBasis_def {n : ℕ} (v : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) : permBasis v σ = v.reindex σ.symm := rfl

/-- Evaluating `permBasis v σ` at coordinate `i` yields `v (σ i)`. -/
@[simp] theorem permBasis_apply {n : ℕ} (v : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : permBasis v σ i = v (σ i) := by
  simp [permBasis_def]

private lemma permBasis_equivFun_symm {n : ℕ} (v : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    (permBasis v σ).equivFun.symm y = v.equivFun.symm (y ∘ σ.symm) := by
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
  simp only [permBasis_apply]
  exact Fintype.sum_equiv σ _ (fun j ↦ y (σ.symm j) • v j) fun i ↦ by simp

private lemma stdIntegral_cons_affine_shear : ∀ {k : ℕ} (g : (Fin (k + 1) → ℝ) → ℝ)
    {a : ℝ}, a ≠ 0 → ∀ (c : Fin k → ℝ),
    stdIntegral (fun y ↦ g (Fin.cons (a * y 0) (fun j ↦ y j.succ + c j * y 0))) =
      stdIntegral g
  | 0, g, a, ha, c => by
    rw [stdIntegral_fin_one, stdIntegral_fin_one]
    have h0 : (fun t : ℝ ↦ g (Fin.cons (a * (fun _ : Fin 1 ↦ t) 0)
        (fun j ↦ (fun _ : Fin 1 ↦ t) j.succ + c j * (fun _ : Fin 1 ↦ t) 0))) =
        fun t ↦ g (fun _ ↦ a * t) := by
      ext t; congr 1; ext i; rw [Fin.eq_zero i]; rfl
    rw [h0]
    simpa using integral1D_comp_affine (fun t ↦ g (fun _ ↦ t)) ha 0
  | k + 1, g, a, ha, c => by
    rw [stdIntegral_succ, stdIntegral_succ]
    have hstep : stepIntegral (fun y : Fin (k + 2) → ℝ ↦
          g (Fin.cons (a * y 0) (fun j ↦ y j.succ + c j * y 0))) =
        fun x : Fin (k + 1) → ℝ ↦
          stepIntegral g
            (Fin.cons (a * x 0) (fun j : Fin k ↦ x j.succ + c j.castSucc * x 0)) := by
      ext x
      rw [stepIntegral_apply, stepIntegral_apply]
      let x' : Fin (k + 1) → ℝ :=
        Fin.cons (a * x 0) (fun j : Fin k ↦ x j.succ + c j.castSucc * x 0)
      have hfib : (fun t : ℝ ↦ g (Fin.cons (a * (Fin.snoc (α := fun _ ↦ ℝ) x t) 0)
            (fun j : Fin (k + 1) ↦ (Fin.snoc (α := fun _ ↦ ℝ) x t) j.succ +
              c j * (Fin.snoc (α := fun _ ↦ ℝ) x t) 0))) =
          fun t ↦ g (Fin.snoc (α := fun _ ↦ ℝ) x' (t + c (Fin.last k) * x 0)) := by
        ext t; congr 1; ext i
        cases i using Fin.cases with
        | zero =>
          change a * Fin.snoc (α := fun _ ↦ ℝ) x t 0 =
            Fin.snoc (α := fun _ ↦ ℝ) x' (t + c (Fin.last k) * x 0) 0
          rw [Fin.snoc_apply_zero, Fin.snoc_apply_zero]; rfl
        | succ j =>
          simp only [Fin.cons_succ]
          cases j using Fin.lastCases with
          | cast j' =>
            change Fin.snoc (α := fun _ ↦ ℝ) x t j'.castSucc.succ +
                c j'.castSucc * Fin.snoc (α := fun _ ↦ ℝ) x t 0 =
              Fin.snoc (α := fun _ ↦ ℝ) x' (t + c (Fin.last k) * x 0) j'.castSucc.succ
            rw [Fin.snoc_apply_zero, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
            rfl
          | last =>
            change Fin.snoc (α := fun _ ↦ ℝ) x t (Fin.last (k + 1)) +
                c (Fin.last k) * Fin.snoc (α := fun _ ↦ ℝ) x t 0 =
              Fin.snoc (α := fun _ ↦ ℝ) x' (t + c (Fin.last k) * x 0) (Fin.last (k + 1))
            rw [Fin.snoc_apply_zero, Fin.snoc_last, Fin.snoc_last]
      rw [hfib]
      exact integral1D_comp_add_right (fun t ↦ g (Fin.snoc x' t)) (c (Fin.last k) * x 0)
    rw [hstep]
    exact stdIntegral_cons_affine_shear (stepIntegral g) ha (fun j ↦ c j.castSucc)

private lemma integralWrt_replace_zero {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ)
    (u w : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ))
    (hsucc : ∀ j : Fin m, w j.succ = u j.succ) :
    integralWrt w f = integralWrt u f := by
  let a : ℝ := u.equivFun (w 0) 0
  let c : Fin m → ℝ := fun j ↦ u.equivFun (w 0) j.succ
  have hw0 : w 0 = a • u 0 + ∑ j : Fin m, c j • u j.succ := by
    have h := (u.equivFun.symm_apply_apply (w 0)).symm
    rwa [Module.Basis.equivFun_symm_apply, Fin.sum_univ_succ] at h
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_smul, zero_add] at hw0
    have hsum : w 0 = ∑ j : Fin m, c j • w j.succ := by simpa only [hsucc] using hw0
    have hcoord := congrFun (congrArg w.equivFun hsum) 0
    simp [Module.Basis.equivFun_self, Finset.sum_apply] at hcoord
  have hcomp : ∀ y : Fin (m + 1) → ℝ,
      w.equivFun.symm y =
        u.equivFun.symm (Fin.cons (a * y 0) (fun j ↦ y j.succ + c j * y 0)) := by
    intro y
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_succ, hw0, smul_add, Finset.smul_sum,
      add_assoc, show y 0 • (a • u 0) = (a * y 0) • u 0 by rw [smul_smul, mul_comm]]
    have h2 : (∑ j : Fin m, y 0 • (c j • u j.succ)) + ∑ j : Fin m, y j.succ • w j.succ =
        ∑ j : Fin m, (y j.succ + c j * y 0) • u j.succ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsucc j, smul_smul, ← add_smul, add_comm (y 0 * c j), mul_comm (c j) (y 0)]
    rw [h2, Module.Basis.equivFun_symm_apply, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  rw [integralWrt_def, integralWrt_def]
  change stdIntegral (fun y ↦ f (w.equivFun.symm y)) = stdIntegral (f ∘ u.equivFun.symm)
  simp_rw [hcomp]
  exact stdIntegral_cons_affine_shear (f ∘ u.equivFun.symm) ha c

private lemma steinitz_exchange_aux (m : ℕ) (f : (Fin (m + 1) → ℝ) → ℝ)
    (w : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ))
    (hperm : ∀ (v : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ))
      (σ : Equiv.Perm (Fin (m + 1))), integralWrt v f = integralWrt (permBasis v σ) f) :
    ∀ (r : ℕ) (u : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ))
      (S : Finset (Fin (m + 1))) (π : Fin (m + 1) → Fin (m + 1)),
      (Finset.univ \ S).card = r → Set.InjOn π S → (∀ i ∈ S, u i = w (π i)) →
        integralWrt u f = integralWrt w f
  | 0, u, S, π, hr, hinj, hagree => by
    have hS : S = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hr
      exact Finset.Subset.antisymm (Finset.subset_univ _) hr
    have hπ_inj : Function.Injective π := fun x y hxy ↦
      hinj (hS ▸ Finset.mem_univ x) (hS ▸ Finset.mem_univ y) hxy
    let σ : Equiv.Perm (Fin (m + 1)) :=
      Equiv.ofBijective π ((Fintype.bijective_iff_injective_and_card π).mpr ⟨hπ_inj, rfl⟩)
    have hu_eq : u = permBasis w σ := Module.Basis.repr_injective (LinearEquiv.ext fun x ↦ by
      have hx : u.repr.toLinearMap = (permBasis w σ).repr.toLinearMap := u.ext fun i ↦ by
        have hi : u i = permBasis w σ i :=
          (hagree i (hS ▸ Finset.mem_univ i)).trans (permBasis_apply w σ i).symm
        change u.repr (u i) = (permBasis w σ).repr (u i)
        rw [Module.Basis.repr_self, hi, Module.Basis.repr_self]
      exact congrArg (· x) hx)
    rw [hu_eq]
    exact (hperm w σ).symm
  | k + 1, u, S, π, hr, hinj, hagree => by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
    have hi₀S : i₀ ∉ S := (Finset.mem_sdiff.mp hi₀).2
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
    let u₁ : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ) := permBasis u τ
    let H : Submodule ℝ (Fin (m + 1) → ℝ) :=
      Submodule.span ℝ (Set.range fun j : Fin m ↦ u₁ j.succ)
    have hu₁0_notMem : u₁ 0 ∉ H := by
      have hcons : (Fin.cons (u₁ 0) (fun j : Fin m ↦ u₁ j.succ) : Fin (m + 1) → _) = ⇑u₁ := by
        ext i; cases i using Fin.cases <;> rfl
      have hli := u₁.linearIndependent
      rw [← hcons] at hli
      exact (linearIndependent_finCons.mp hli).2
    have hex_j : ∃ j₀ : Fin (m + 1), w j₀ ∉ H := by
      by_contra hnot; push Not at hnot
      have htop : (⊤ : Submodule ℝ (Fin (m + 1) → ℝ)) ≤ H := by
        rw [← w.span_eq]; exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hnot)
      exact hu₁0_notMem (htop Submodule.mem_top)
    obtain ⟨j₀, hj₀H⟩ := hex_j
    have hj₀_not_img : ∀ s ∈ S, π s ≠ j₀ := fun s hs hps ↦ by
      have hsne : s ≠ i₀ := fun h ↦ hi₀S (h ▸ hs)
      have hτs_ne : τ s ≠ 0 := fun h0 ↦
        hsne (τ.injective (h0.trans (Equiv.swap_apply_right 0 i₀).symm))
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hτs_ne
      have hu_eq : u₁ j.succ = w j₀ := by
        rw [permBasis_apply, hj, Equiv.swap_apply_self]
        exact (hagree s hs).trans (congrArg w hps)
      exact hj₀H (hu_eq ▸ Submodule.subset_span (Set.mem_range_self j))
    have hli_new : LinearIndependent ℝ (Fin.cons (w j₀) (fun j : Fin m ↦ u₁ j.succ)) :=
      linearIndependent_finCons.mpr
        ⟨u₁.linearIndependent.comp Fin.succ (Fin.succ_injective m), hj₀H⟩
    have hcard : Fintype.card (Fin (m + 1)) = Module.finrank ℝ (Fin (m + 1) → ℝ) := by simp
    let u₂ := basisOfLinearIndependentOfCardEqFinrank hli_new hcard
    have hu₂_coe : ⇑u₂ = Fin.cons (w j₀) (fun j : Fin m ↦ u₁ j.succ) :=
      coe_basisOfLinearIndependentOfCardEqFinrank hli_new hcard
    have hu₂_succ : ∀ j : Fin m, u₂ j.succ = u₁ j.succ := fun j ↦ by
      rw [hu₂_coe, Fin.cons_succ]
    have hu₂_zero : u₂ 0 = w j₀ := by
      rw [hu₂_coe, Fin.cons_zero]
    let u' : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ) := permBasis u₂ τ
    let π' : Fin (m + 1) → Fin (m + 1) := Function.update π i₀ j₀
    have hS'_card : (Finset.univ \ insert i₀ S).card = k := by
      rw [show Finset.univ \ insert i₀ S = (Finset.univ \ S).erase i₀ by ext x; simp,
        Finset.card_erase_of_mem hi₀, hr]; omega
    have hinj' : Set.InjOn π' (insert i₀ S : Finset (Fin (m + 1))) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with hx0 | hxS <;> rcases hy with hy0 | hyS
      · exact hx0.trans hy0.symm
      · exfalso
        have hny : y ≠ i₀ := fun h ↦ hi₀S (h ▸ hyS)
        rw [hx0] at hxy
        simp only [π', Function.update_self, Function.update_of_ne hny] at hxy
        exact hj₀_not_img y hyS hxy.symm
      · exfalso
        have hnx : x ≠ i₀ := fun h ↦ hi₀S (h ▸ hxS)
        rw [hy0] at hxy
        simp only [π', Function.update_self, Function.update_of_ne hnx] at hxy
        exact hj₀_not_img x hxS hxy
      · have hnx : x ≠ i₀ := fun h ↦ hi₀S (h ▸ hxS)
        have hny : y ≠ i₀ := fun h ↦ hi₀S (h ▸ hyS)
        simp only [π', Function.update_of_ne hnx, Function.update_of_ne hny] at hxy
        exact hinj hxS hyS hxy
    have hagree' : ∀ i ∈ insert i₀ S, u' i = w (π' i) := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · simp [u', permBasis_apply, τ, hu₂_zero, π']
      · have hni : i ≠ i₀ := fun h ↦ hi₀S (h ▸ hiS)
        have hτi_ne : τ i ≠ 0 := fun h0 ↦
          hni (τ.injective (h0.trans (Equiv.swap_apply_right 0 i₀).symm))
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hτi_ne
        calc u' i = u₂ j.succ := by rw [permBasis_apply, hj]
          _ = u (τ (τ i)) := by rw [hu₂_succ j, ← hj, permBasis_apply]
          _ = w (π i) := by rw [Equiv.swap_apply_self]; exact hagree i hiS
          _ = w (π' i) := by rw [show π' i = π i from Function.update_of_ne hni j₀ π]
    exact (hperm u τ).trans ((integralWrt_replace_zero f u₁ u₂ hu₂_succ).symm.trans
      ((hperm u₂ τ).trans
        (steinitz_exchange_aux m f w hperm k u' (insert i₀ S) π' hS'_card hinj' hagree')))

/-- **Proposition 4.4 (Permutation reduction, value equality).**
If `∫_v f = ∫_{v_σ} f` for every ordered basis `v` of `ℝ^n` and every permutation `σ ∈ S_n`,
then `∫_v f` is independent of the ordered basis `v`. -/
theorem integralWrt_eq_of_forall_perm {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hperm : ∀ (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (σ : Equiv.Perm (Fin n)),
      integralWrt v f = integralWrt (permBasis v σ) f)
    (v w : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    integralWrt v f = integralWrt w f := by
  cases n with
  | zero =>
    rw [integralWrt_def, integralWrt_def, stdIntegral_zero, stdIntegral_zero]
    exact congrArg f (Subsingleton.elim _ _)
  | succ m =>
    exact steinitz_exchange_aux m f w hperm (m + 1) v ∅ id (by simp)
      (fun _ hx ↦ by simp at hx) (fun _ hx ↦ by simp at hx)

/-- **Proposition 4.4 (Permutation reduction).**
If `f` is Schanuel integrable with respect to every ordered basis of `ℝ^n` and `∫_v f = ∫_{v_σ} f`
for every ordered basis `v` and every permutation `σ ∈ S_n`, then `f` is basis-independent Schanuel
integrable (`IsIntegrable f`). -/
theorem permutation_reduction {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hint : ∀ v : Module.Basis (Fin n) ℝ (Fin n → ℝ), IsIntegrableWrt v f)
    (hperm : ∀ (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (σ : Equiv.Perm (Fin n)),
      integralWrt v f = integralWrt (permBasis v σ) f) :
    IsIntegrable f :=
  ⟨hint, integralWrt_eq_of_forall_perm f hperm⟩

end Prop4_4

/-! ### Section 2: Two-Dimensional Schanuel Fubini for Semialgebraic Sets -/

section TwoDimFubini

private lemma fin_init_pair (x y : ℝ) : Fin.init ![x, y] = fun _ ↦ x := by
  ext k; rw [Fin.eq_zero k]; rfl

private lemma fin_snoc_const (x t : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ x) t = ![x, t] := by
  ext k; fin_cases k
  · exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) t (fun _ : Fin 1 ↦ x) 0
  · exact Fin.snoc_last (α := fun _ ↦ ℝ) t (fun _ : Fin 1 ↦ x)

private lemma fin_one_const (x : Fin 1 → ℝ) : (fun _ : Fin 1 ↦ x 0) = x :=
  funext fun k ↦ by rw [Fin.eq_zero k]

private lemma isOpenIntervalOrRay_of_isOpen_of_isPreconnected {J : Set ℝ}
    (hopen : IsOpen J) (hconn : IsPreconnected J) : J.IsOpenIntervalOrRay := by
  have hlt_inf {x : ℝ} (hx : x ∈ J) (hb : BddBelow J) : sInf J < x :=
    lt_of_le_of_ne (csInf_le hb hx) fun heq ↦ by
      obtain ⟨a, b, hxab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds (heq ▸ hx))
      have hmid : (a + sInf J) / 2 ∈ J :=
        hab ⟨by linarith [hxab.1], by linarith [hxab.1, hxab.2]⟩
      linarith [csInf_le hb hmid, hxab.1]
  have hlt_sup {x : ℝ} (hx : x ∈ J) (ha : BddAbove J) : x < sSup J :=
    lt_of_le_of_ne (le_csSup ha hx) fun heq ↦ by
      obtain ⟨a, b, hxab, hab⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds (heq.symm ▸ hx))
      have hmid : (sSup J + b) / 2 ∈ J :=
        hab ⟨by linarith [hxab.1, hxab.2], by linarith [hxab.2]⟩
      linarith [le_csSup ha hmid, hxab.2]
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact .empty
  by_cases hb : BddBelow J <;> by_cases ha : BddAbove J
  · have hsub : J ⊆ Set.Ioo (sInf J) (sSup J) := fun _ hx ↦ ⟨hlt_inf hx hb, hlt_sup hx ha⟩
    rw [Set.Subset.antisymm hsub (IsConnected.Ioo_csInf_csSup_subset ⟨hne, hconn⟩ hb ha)]
    exact .Ioo _ _
  · have hsub : J ⊆ Set.Ioi (sInf J) := fun _ hx ↦ hlt_inf hx hb
    rw [Set.Subset.antisymm hsub (hconn.Ioi_csInf_subset hb ha)]; exact .Ioi _
  · have hsub : J ⊆ Set.Iio (sSup J) := fun _ hx ↦ hlt_sup hx ha
    rw [Set.Subset.antisymm hsub (hconn.Iio_csSup_subset hb ha)]; exact .Iio _
  · rw [hconn.eq_univ_of_unbounded hb ha]; exact .univ

private lemma openIntervalOrRay_preconnected {I : Set ℝ} (hI : I.IsOpenIntervalOrRay) :
    IsOpen I ∧ Convex ℝ I ∧ IsPreconnected I := by
  rcases Set.isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨isOpen_empty, convex_empty, isPreconnected_empty⟩
  · exact ⟨isOpen_univ, convex_univ, isPreconnected_univ⟩
  · exact ⟨isOpen_Iio, convex_Iio b, isPreconnected_Iio⟩
  · exact ⟨isOpen_Ioi, convex_Ioi a, isPreconnected_Ioi⟩
  · exact ⟨isOpen_Ioo, convex_Ioo a b, isPreconnected_Ioo⟩

private lemma isIntegrable1D_indicator_of_isOpenIntervalOrRay {J : Set ℝ}
    (hJ : J.IsOpenIntervalOrRay) : IsIntegrable1D (J.indicator (fun _ ↦ (1 : ℝ))) := by
  rcases Set.isOpenIntervalOrRay_iff.mp hJ with h | h | ⟨b, h⟩ | ⟨a, h⟩ | ⟨a, b, h⟩ <;> rw [h]
  · exact isIntegrable1D_indicator_empty
  · exact isIntegrable1D_indicator_univ
  · exact isIntegrable1D_indicator_Iio b
  · exact isIntegrable1D_indicator_Ioi a
  · exact isIntegrable1D_indicator_Ioo a b

private lemma integral1D_indicator_of_isOpenIntervalOrRay {J : Set ℝ}
    (hJ : J.IsOpenIntervalOrRay) (hne : J.Nonempty) :
    integral1D (J.indicator (fun _ ↦ (1 : ℝ))) = -1 := by
  rcases Set.isOpenIntervalOrRay_iff.mp hJ with h | h | ⟨b, h⟩ | ⟨a, h⟩ | ⟨a, b, h⟩ <;> rw [h]
  · rw [h] at hne; exact absurd hne Set.not_nonempty_empty
  · exact integral1D_indicator_univ
  · exact integral1D_indicator_Iio b
  · exact integral1D_indicator_Ioi a
  · rw [h] at hne; obtain ⟨t, ht⟩ := hne; exact integral1D_indicator_Ioo (ht.1.trans ht.2)

private lemma bandSlice_isOpenIntervalOrRay {k r : ℕ} (ξ : Fin r → (Fin k → ℝ) → ℝ)
    (x : Fin k → ℝ) (hm : StrictMono fun i ↦ ξ i x) (j : Fin (r + 1)) :
    let S := {t : ℝ | (∀ l : Fin r, l.castSucc < j → ξ l x < t) ∧
      (∀ l : Fin r, j ≤ l.castSucc → t < ξ l x)}
    S.IsOpenIntervalOrRay ∧ S.Nonempty := by
  cases r with
  | zero =>
    have hS : {t : ℝ | (∀ l : Fin 0, l.castSucc < j → ξ l x < t) ∧
        (∀ l : Fin 0, j ≤ l.castSucc → t < ξ l x)} = Set.univ := by ext t; simp
    rw [hS]; exact ⟨.univ, Set.univ_nonempty⟩
  | succ m =>
    by_cases h0 : j = 0
    · subst h0
      have hS : {t : ℝ | (∀ l : Fin (m + 1), l.castSucc < 0 → ξ l x < t) ∧
          (∀ l : Fin (m + 1), 0 ≤ l.castSucc → t < ξ l x)} = Set.Iio (ξ 0 x) := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
        exact ⟨fun h ↦ h.2 0 (Fin.zero_le _), fun ht ↦ ⟨fun l hl ↦
          False.elim (Fin.not_lt_zero _ hl), fun l _ ↦
          lt_of_lt_of_le ht (hm.monotone (Fin.zero_le l))⟩⟩
      rw [hS]; exact ⟨.Iio _, ⟨_, Set.mem_Iio.mpr (sub_one_lt _)⟩⟩
    · by_cases hl : j = Fin.last (m + 1)
      · subst hl
        have hS : {t : ℝ | (∀ l : Fin (m + 1), l.castSucc < Fin.last (m + 1) → ξ l x < t) ∧
            (∀ l : Fin (m + 1), Fin.last (m + 1) ≤ l.castSucc → t < ξ l x)} =
            Set.Ioi (ξ (Fin.last m) x) := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
          exact ⟨fun h ↦ h.1 (Fin.last m) (Fin.castSucc_lt_last _), fun ht ↦
            ⟨fun l _ ↦ lt_of_le_of_lt (hm.monotone (Fin.le_last l)) ht,
            fun l hi ↦ False.elim (not_le.mpr (Fin.castSucc_lt_last l) hi)⟩⟩
        rw [hS]; exact ⟨.Ioi _, ⟨_, Set.mem_Ioi.mpr (lt_add_one _)⟩⟩
      · have hjp : 0 < j.1 := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
        have hjl : j.1 < m + 1 :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) fun heq ↦ hl (Fin.ext heq)
        let i₀ : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
        let i₁ : Fin (m + 1) := ⟨j.1, by omega⟩
        have hS : {t : ℝ | (∀ l : Fin (m + 1), l.castSucc < j → ξ l x < t) ∧
            (∀ l : Fin (m + 1), j ≤ l.castSucc → t < ξ l x)} =
            Set.Ioo (ξ i₀ x) (ξ i₁ x) := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
          refine ⟨fun h ↦ ⟨h.1 i₀ (Fin.mk_lt_mk.mpr (by dsimp [i₀]; omega)),
              h.2 i₁ (Fin.le_def.mpr (by dsimp [i₁]; exact le_rfl))⟩,
            fun ⟨ht1, ht2⟩ ↦ ⟨fun l hl' ↦ ?_, fun l hl' ↦ ?_⟩⟩
          · exact lt_of_le_of_lt (hm.monotone (Fin.le_def.mpr (by
              have hlt' : l.1 < j.1 := hl'; dsimp [i₀]; omega))) ht1
          · exact lt_of_lt_of_le ht2 (hm.monotone (Fin.le_def.mpr (by
              have hle' : j.1 ≤ l.1 := hl'; dsimp [i₁]; exact hle')))
        rw [hS]; exact ⟨.Ioo _ _, nonempty_Ioo.mpr (hm (Fin.mk_lt_mk.mpr (by omega)))⟩

private lemma integral1D_snocBandCell_fiber {k r : ℕ} {C : Set (Fin k → ℝ)}
    {ξ : Fin r → (Fin k → ℝ) → ℝ} (hξ_mono : ∀ x ∈ C, StrictMono fun i ↦ ξ i x)
    (j : Fin (r + 1)) {x : Fin k → ℝ} (hx : x ∈ C) :
    IsIntegrable1D
        (fun t ↦ (snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) ∧
      integral1D (fun t ↦ (snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) =
        -1 := by
  let S : Set ℝ := {t : ℝ | (∀ l : Fin r, l.castSucc < j → ξ l x < t) ∧
    (∀ l : Fin r, j ≤ l.castSucc → t < ξ l x)}
  have hfib : (fun t ↦ (snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem
        (by rw [mem_snocBandCell, Fin.init_snoc, Fin.snoc_last]; exact ⟨hx, ht⟩)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem
        (by rw [mem_snocBandCell, Fin.init_snoc, Fin.snoc_last]; exact fun h ↦ ht h.2)]
  have hS := bandSlice_isOpenIntervalOrRay ξ x (hξ_mono x hx) j
  rw [hfib]
  exact ⟨isIntegrable1D_indicator_of_isOpenIntervalOrRay hS.1,
    integral1D_indicator_of_isOpenIntervalOrRay hS.1 hS.2⟩

private lemma isOpen_image_of_strictMonoOn_or_strictAntiOn {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hcont : ContinuousOn φ I)
    (hmon : StrictMonoOn φ I ∨ StrictAntiOn φ I) : IsOpen (φ '' I) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x₀, hx₀, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI x₀ hx₀
  have hab : x₀ - δ / 2 ≤ x₀ + δ / 2 := by linarith
  have hIcc : Set.Icc (x₀ - δ / 2) (x₀ + δ / 2) ⊆ I := fun t ht ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  rcases hmon with hm | ha
  · refine ⟨Set.Ioo (φ (x₀ - δ / 2)) (φ (x₀ + δ / 2)), ?_, isOpen_Ioo,
      ⟨hm (hIcc ⟨le_rfl, hab⟩) hx₀ (by linarith), hm hx₀ (hIcc ⟨hab, le_rfl⟩) (by linarith)⟩⟩
    rw [← (hcont.mono hIcc).image_Ioo_of_strictMonoOn hab (hm.mono hIcc)]
    exact Set.image_mono (Set.Ioo_subset_Icc_self.trans hIcc)
  · refine ⟨Set.Ioo (φ (x₀ + δ / 2)) (φ (x₀ - δ / 2)), ?_, isOpen_Ioo,
      ⟨ha hx₀ (hIcc ⟨hab, le_rfl⟩) (by linarith), ha (hIcc ⟨le_rfl, hab⟩) hx₀ (by linarith)⟩⟩
    rw [← (hcont.mono hIcc).image_Ioo_of_strictAntiOn hab (ha.mono hIcc)]
    exact Set.image_mono (Set.Ioo_subset_Icc_self.trans hIcc)

private lemma monotone_sublevel_open_convex {I : Set ℝ} {φ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hcont : ContinuousOn φ I)
    (hmon : (∀ s ∈ I, ∀ t ∈ I, φ s = φ t) ∨ StrictMonoOn φ I ∨ StrictAntiOn φ I) (y : ℝ) :
    IsOpen {x ∈ I | φ x < y} ∧ Convex ℝ {x ∈ I | φ x < y} ∧
      IsOpen {x ∈ I | y < φ x} ∧ Convex ℝ {x ∈ I | y < φ x} := by
  have hopen_pre {U : Set ℝ} (hU : IsOpen U) : IsOpen {x ∈ I | φ x ∈ U} :=
    isOpen_iff_mem_nhds.mpr fun x ⟨hxI, hxU⟩ ↦ Filter.inter_mem (hI_open.mem_nhds hxI)
      (((hcont x hxI).continuousAt (hI_open.mem_nhds hxI)).preimage_mem_nhds (hU.mem_nhds hxU))
  refine ⟨hopen_pre isOpen_Iio, convex_iff_ordConnected.mpr ⟨fun x₁ hx₁ x₂ hx₂ t ht ↦ ?_⟩,
      hopen_pre isOpen_Ioi, convex_iff_ordConnected.mpr ⟨fun x₁ hx₁ x₂ hx₂ t ht ↦ ?_⟩⟩
  · have htI : t ∈ I := hI_conv.ordConnected.out hx₁.1 hx₂.1 ht
    refine ⟨htI, ?_⟩
    rcases hmon with hc | hm | ha
    · rw [hc t htI x₁ hx₁.1]; exact hx₁.2
    · exact lt_of_le_of_lt (hm.monotoneOn htI hx₂.1 ht.2) hx₂.2
    · exact lt_of_le_of_lt (ha.antitoneOn hx₁.1 htI ht.1) hx₁.2
  · have htI : t ∈ I := hI_conv.ordConnected.out hx₁.1 hx₂.1 ht
    refine ⟨htI, ?_⟩
    rcases hmon with hc | hm | ha
    · rw [hc t htI x₁ hx₁.1]; exact hx₁.2
    · exact lt_of_lt_of_le hx₁.2 (hm.monotoneOn hx₁.1 htI ht.1)
    · exact lt_of_lt_of_le hx₂.2 (ha.antitoneOn htI hx₂.1 ht.2)

private lemma pderiv_zero_revPoly_fin2 (g : MvPolynomial (Fin 2) ℝ) :
    pderiv (0 : Fin 2) (revPoly g) = revPoly (pderiv (1 : Fin 2) g) :=
  MvPolynomial.pderiv_rename Fin.revPerm.injective 1 g

private lemma finSuccEquiv_revPoly_iterate_pderiv (f : MvPolynomial (Fin 2) ℝ) (x : Fin 1 → ℝ) :
    ∀ k : ℕ,
      (MvPolynomial.finSuccEquiv ℝ 1 (revPoly ((pderiv (1 : Fin 2))^[k] f))).map
          (MvPolynomial.eval (revCoord 1 x)) =
        Polynomial.derivative^[k]
          ((MvPolynomial.finSuccEquiv ℝ 1 (revPoly f)).map (MvPolynomial.eval (revCoord 1 x)))
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← pderiv_zero_revPoly_fin2,
      ← MvPolynomial.finSuccEquiv'_zero, MvPolynomial.finSuccEquiv'_pderiv,
      ← Polynomial.derivative_map, MvPolynomial.finSuccEquiv'_zero,
      finSuccEquiv_revPoly_iterate_pderiv f x k]

private lemma eval_snoc_iterate_pderiv_one (f : MvPolynomial (Fin 2) ℝ) (x : Fin 1 → ℝ) (t : ℝ)
    (k : ℕ) :
    eval (Fin.snoc x t) ((pderiv (1 : Fin 2))^[k] f) =
      (Polynomial.derivative^[k]
        ((MvPolynomial.finSuccEquiv ℝ 1 (revPoly f)).map
          (MvPolynomial.eval (revCoord 1 x)))).eval t := by
  rw [← finSuccEquiv_revPoly_iterate_pderiv]
  have hval := MvPolynomial.polynomial_eval_map_finSuccEquiv
    (RingHom.id ℝ) (revCoord 1 x) t (revPoly ((pderiv (1 : Fin 2))^[k] f))
  have hev : MvPolynomial.eval₂Hom (RingHom.id ℝ) (revCoord 1 x) =
      MvPolynomial.eval (revCoord 1 x) := by ext p <;> simp
  rw [hev] at hval
  rw [hval]
  have h2 : MvPolynomial.eval₂ (RingHom.id ℝ) (Fin.cons t (revCoord 1 x))
      (revPoly ((pderiv (1 : Fin 2))^[k] f)) =
      MvPolynomial.eval (Fin.cons t (revCoord 1 x)) (revPoly ((pderiv (1 : Fin 2))^[k] f)) := rfl
  rw [h2, ← revCoord_snoc, eval_revPoly, revCoord_involutive]

private lemma exists_iterate_derivative_eval_ne_zero (P : ℝ[X]) (hP : P ≠ 0) (r : ℝ) :
    ∃ k : ℕ, (Polynomial.derivative^[k] P).eval r ≠ 0 := by
  by_contra h; push Not at h
  refine hP (Polynomial.eq_zero_of_hasseDeriv_eq_zero P r fun k ↦ ?_)
  have hk := congrArg (fun q : ℝ[X] ↦ q.eval r)
    (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := k)) P)
  change (k.factorial • Polynomial.hasseDeriv k P).eval r =
    (Polynomial.derivative^[k] P).eval r at hk
  rw [Polynomial.eval_smul, nsmul_eq_mul, h k] at hk
  exact (mul_eq_zero.mp hk).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

private lemma stdIntegral_swap_fin_two_eq (f : (Fin 2 → ℝ) → ℝ) :
    stdIntegral (fun u : Fin 2 → ℝ ↦ f ![u 1, u 0]) =
      integral1D (fun y ↦ integral1D (fun x ↦ f ![x, y])) := by
  rw [stdIntegral_succ, stdIntegral_fin_one]
  simp [stepIntegral_apply, fin_snoc_const]

private lemma stdIntegral_snocGraphCell_of_one {C : Set (Fin 1 → ℝ)} (ξ : (Fin 1 → ℝ) → ℝ) :
    stdIntegral ((snocGraphCell C ξ).indicator (fun _ ↦ (1 : ℝ))) =
      integral1D ({t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C}.indicator (fun _ ↦ (1 : ℝ))) := by
  rw [stdIntegral_succ, stdIntegral_fin_one]
  congr 1; ext x; rw [stepIntegral_apply]
  by_cases hx : (fun _ : Fin 1 ↦ x) ∈ C
  · have hf : (fun t ↦ (snocGraphCell C ξ).indicator (fun _ ↦ (1 : ℝ))
        (Fin.snoc (fun _ ↦ x) t)) = ({ξ (fun _ ↦ x)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t; by_cases ht : t = ξ (fun _ ↦ x)
      · have hm : Fin.snoc (fun _ ↦ x) t ∈ snocGraphCell C ξ := by
          rw [mem_snocGraphCell, Fin.init_snoc, Fin.snoc_last]; exact ⟨hx, ht⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem ht]
      · have hm : Fin.snoc (fun _ ↦ x) t ∉ snocGraphCell C ξ := by
          rw [mem_snocGraphCell, Fin.init_snoc, Fin.snoc_last]; exact fun h ↦ ht h.2
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem ht]
    rw [hf, integral1D_indicator_singleton,
      Set.indicator_of_mem (show x ∈ {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C} from hx)]
  · have hf : (fun t ↦ (snocGraphCell C ξ).indicator (fun _ ↦ (1 : ℝ))
        (Fin.snoc (fun _ ↦ x) t)) = 0 := by
      ext t; rw [Set.indicator_of_notMem
        (by rw [mem_snocGraphCell, Fin.init_snoc]; exact fun h ↦ hx h.1), Pi.zero_apply]
    rw [hf, integral1D_zero,
      Set.indicator_of_notMem (show x ∉ {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C} from hx)]

private lemma stdIntegral_snocBandCell_of_one {r : ℕ} {C : Set (Fin 1 → ℝ)}
    {ξ : Fin r → (Fin 1 → ℝ) → ℝ} (hξ_mono : ∀ x ∈ C, StrictMono fun i ↦ ξ i x)
    (hC_int : IsIntegrable1D ({t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C}.indicator (fun _ ↦ (1 : ℝ))))
    (j : Fin (r + 1)) :
    stdIntegral ((snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ))) =
      -integral1D ({t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C}.indicator (fun _ ↦ (1 : ℝ))) := by
  rw [stdIntegral_succ, stdIntegral_fin_one]
  have hfib : (fun x : ℝ ↦
        stepIntegral ((snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ))) (fun _ ↦ x)) =
      fun x ↦ -({t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C}.indicator (fun _ ↦ (1 : ℝ)) x) := by
    ext x; rw [stepIntegral_apply]
    by_cases hx : (fun _ : Fin 1 ↦ x) ∈ C
    · rw [(integral1D_snocBandCell_fiber hξ_mono j hx).2,
        Set.indicator_of_mem (show x ∈ {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C} from hx)]
    · have hf : (fun t ↦ (snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ))
          (Fin.snoc (fun _ ↦ x) t)) = 0 := by
        ext t; rw [Set.indicator_of_notMem
          (by rw [mem_snocBandCell, Fin.init_snoc]; exact fun h ↦ hx h.1), Pi.zero_apply]
      rw [hf, integral1D_zero,
        Set.indicator_of_notMem (show x ∉ {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C} from hx), neg_zero]
  rw [hfib, integral1D_neg hC_int]

private lemma integral1D_pair_of_fst_eq (a : ℝ) {E : Set (Fin 2 → ℝ)}
    (hE : ∀ p ∈ E, p 0 = a) (y : ℝ) :
    integral1D (fun x ↦ E.indicator (fun _ ↦ (1 : ℝ)) ![x, y]) =
      ({t : ℝ | ![a, t] ∈ E}.indicator (fun _ ↦ (1 : ℝ))) y := by
  by_cases hy : ![a, y] ∈ E
  · have hf : (fun x ↦ E.indicator (fun _ ↦ (1 : ℝ)) ![x, y]) =
        ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x = a
      · subst hx; rw [Set.indicator_of_mem hy, Set.indicator_of_mem rfl]
      · rw [Set.indicator_of_notMem (fun h ↦ hx (hE _ h)), Set.indicator_of_notMem hx]
    rw [hf, integral1D_indicator_singleton,
      Set.indicator_of_mem (show y ∈ {t | ![a, t] ∈ E} from hy)]
  · have hf : (fun x ↦ E.indicator (fun _ ↦ (1 : ℝ)) ![x, y]) = 0 := by
      ext x
      rw [Set.indicator_of_notMem (fun h ↦ by have ha : x = a := hE _ h; exact hy (ha ▸ h)),
        Pi.zero_apply]
    rw [hf, integral1D_zero, Set.indicator_of_notMem (show y ∉ {t | ![a, t] ∈ E} from hy)]

private lemma snocCell_swap2_eq_of_point {r : ℕ} (a : ℝ) (ξ : Fin r → (Fin 1 → ℝ) → ℝ)
    (hξ_mono : ∀ x ∈ ({fun _ : Fin 1 ↦ a} : Set (Fin 1 → ℝ)), StrictMono fun i ↦ ξ i x)
    (E : Set (Fin 2 → ℝ)) (hE : E ∈ snocStackCells {fun _ : Fin 1 ↦ a} ξ) :
    stdIntegral (E.indicator (fun _ ↦ (1 : ℝ))) =
      stdIntegral (fun u : Fin 2 → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) ![u 1, u 0]) := by
  let C : Set (Fin 1 → ℝ) := {fun _ ↦ a}
  have hCa : {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C} = {a} := by ext t; simp [C, funext_iff]
  rw [stdIntegral_swap_fin_two_eq]
  rcases mem_snocStackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have hL : stdIntegral ((snocGraphCell C (ξ i)).indicator (fun _ ↦ (1 : ℝ))) = 1 := by
      rw [stdIntegral_snocGraphCell_of_one, hCa, integral1D_indicator_singleton]
    have hR : (fun y ↦ integral1D (fun x ↦
          (snocGraphCell C (ξ i)).indicator (fun _ ↦ (1 : ℝ)) ![x, y])) =
        ({ξ i (fun _ ↦ a)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y
      rw [integral1D_pair_of_fst_eq a (E := snocGraphCell C (ξ i)) (fun p hp ↦ congrFun hp.1 0)]
      congr 1; ext t; simp [C, mem_snocGraphCell, fin_init_pair]
    rw [hL, hR, integral1D_indicator_singleton]
  · let J : Set ℝ := {y : ℝ | ![a, y] ∈ snocBandCell C ξ j}
    have hJeq : J = {t : ℝ | (∀ l : Fin r, l.castSucc < j → ξ l (fun _ ↦ a) < t) ∧
        (∀ l : Fin r, j ≤ l.castSucc → t < ξ l (fun _ ↦ a))} := by
      ext t; simp [J, mem_snocBandCell, fin_init_pair, C]
    have hJ_spec : J.IsOpenIntervalOrRay ∧ J.Nonempty :=
      hJeq ▸ bandSlice_isOpenIntervalOrRay ξ (fun _ ↦ a) (hξ_mono (fun _ ↦ a) rfl) j
    have hL : stdIntegral ((snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ))) = -1 := by
      rw [stdIntegral_snocBandCell_of_one hξ_mono
        (hCa ▸ isIntegrable1D_indicator_singleton a), hCa, integral1D_indicator_singleton]
    have hR : (fun y ↦ integral1D (fun x ↦
          (snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ)) ![x, y])) =
        J.indicator (fun _ ↦ (1 : ℝ)) :=
      funext fun y ↦
        integral1D_pair_of_fst_eq a (E := snocBandCell C ξ j) (fun p hp ↦ congrFun hp.1 0) y
    rw [hL, hR, integral1D_indicator_of_isOpenIntervalOrRay hJ_spec.1 hJ_spec.2]

private lemma snocCell_swap2_eq_of_openInterval {r : ℕ} {I : Set ℝ}
    (hI : I.IsOpenIntervalOrRay) (hIne : I.Nonempty)
    (ξ : Fin r → (Fin 1 → ℝ) → ℝ)
    (hξ_cont : ∀ i, ContinuousOn (ξ i) {x : Fin 1 → ℝ | x 0 ∈ I})
    (hξ_mono : ∀ x ∈ ({x : Fin 1 → ℝ | x 0 ∈ I}), StrictMono fun i ↦ ξ i x)
    (hξ_mon : ∀ i, (∀ s ∈ I, ∀ t ∈ I, ξ i (fun _ ↦ s) = ξ i (fun _ ↦ t)) ∨
      StrictMonoOn (fun t ↦ ξ i (fun _ ↦ t)) I ∨
      StrictAntiOn (fun t ↦ ξ i (fun _ ↦ t)) I)
    (hξ_sa : ∀ i, TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ ξ i x)
      {x : Fin 1 → ℝ | x 0 ∈ I})
    (E : Set (Fin 2 → ℝ)) (hE : E ∈ snocStackCells {x : Fin 1 → ℝ | x 0 ∈ I} ξ) :
    stdIntegral (E.indicator (fun _ ↦ (1 : ℝ))) =
      stdIntegral (fun u : Fin 2 → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) ![u 1, u 0]) := by
  classical
  let C : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ∈ I}
  obtain ⟨hI_open, hI_conv, hI_preconn⟩ := openIntervalOrRay_preconnected hI
  have hC_sa : TauCeti.IsSemialgebraic C :=
    TauCeti.isSemialgebraic_of_isOpenIntervalOrRay (σ := Fin 1) hI
  have hCI : {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C} = I := rfl
  rw [stdIntegral_swap_fin_two_eq]
  rcases mem_snocStackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · let φ : ℝ → ℝ := fun t ↦ ξ i (fun _ ↦ t)
    have hφ_cont : ContinuousOn φ I :=
      (hξ_cont i).comp (continuous_pi fun _ ↦ continuous_id).continuousOn fun _ ht ↦ ht
    have hL : stdIntegral ((snocGraphCell C (ξ i)).indicator (fun _ ↦ (1 : ℝ))) = -1 := by
      rw [stdIntegral_snocGraphCell_of_one, hCI,
        integral1D_indicator_of_isOpenIntervalOrRay hI hIne]
    rcases hξ_mon i with hconst | hma
    · have ⟨t₀, ht₀⟩ := hIne
      let c := φ t₀
      have hR : (fun y : ℝ ↦
            integral1D (fun x ↦ (snocGraphCell C (ξ i)).indicator (fun _ ↦ (1 : ℝ)) ![x, y])) =
          fun y ↦ -({c} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) y := by
        ext y
        by_cases hy : y = c
        · rcases hy with rfl
          have hf : (fun x ↦ (snocGraphCell C (ξ i)).indicator (fun _ ↦ (1 : ℝ)) ![x, c]) =
              I.indicator (fun _ ↦ (1 : ℝ)) := by
            ext x; simp only [Set.indicator_apply, mem_snocGraphCell, fin_init_pair, C,
              Set.mem_ofPred_eq]
            by_cases hx : x ∈ I
            · simp [hx, show c = φ x from (hconst x hx t₀ ht₀).symm, φ]
            · simp [hx]
          rw [hf, integral1D_indicator_of_isOpenIntervalOrRay hI hIne, Set.indicator_of_mem rfl]
        · have hf : (fun x ↦ (snocGraphCell C (ξ i)).indicator (fun _ ↦ (1 : ℝ)) ![x, y]) = 0 := by
            ext x; rw [Set.indicator_of_notMem fun h ↦ hy (by
              have hx : x ∈ I := by simpa [C, fin_init_pair] using h.1
              exact (show y = φ x by simpa [φ, fin_init_pair] using h.2).trans
                (hconst x hx t₀ ht₀)), Pi.zero_apply]
          rw [hf, integral1D_zero, Set.indicator_of_notMem hy, neg_zero]
      rw [hL, hR, integral1D_neg (isIntegrable1D_indicator_singleton c),
        integral1D_indicator_singleton]
    · let J : Set ℝ := φ '' I
      have hinj : Set.InjOn φ I := hma.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)
      have hJ_int : J.IsOpenIntervalOrRay := isOpenIntervalOrRay_of_isOpen_of_isPreconnected
        (isOpen_image_of_strictMonoOn_or_strictAntiOn hI_open hφ_cont hma)
        (hI_preconn.image φ hφ_cont)
      have hR : (fun y : ℝ ↦
            integral1D (fun x ↦ (snocGraphCell C (ξ i)).indicator (fun _ ↦ (1 : ℝ)) ![x, y])) =
          J.indicator (fun _ ↦ (1 : ℝ)) := by
        ext y
        by_cases hy : y ∈ J
        · obtain ⟨x₀, hx₀, rfl⟩ := hy
          have hf : (fun x ↦ (snocGraphCell C (ξ i)).indicator (fun _ ↦ (1 : ℝ)) ![x, φ x₀]) =
              ({x₀} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) := by
            ext x; simp only [Set.indicator_apply, mem_snocGraphCell, fin_init_pair, C,
              Set.mem_ofPred_eq, Set.mem_singleton_iff]
            by_cases hx : x = x₀
            · subst hx; simp [φ, hx₀]
            · simpa [φ, hx] using fun hxI heq ↦ hx (hinj hxI hx₀ heq.symm)
          rw [hf, integral1D_indicator_singleton,
            Set.indicator_of_mem (Set.mem_image_of_mem φ hx₀)]
        · have hf : (fun x ↦ (snocGraphCell C (ξ i)).indicator (fun _ ↦ (1 : ℝ)) ![x, y]) = 0 := by
            ext x; rw [Set.indicator_of_notMem fun h ↦ hy ⟨x, by simpa [C, fin_init_pair] using h.1,
              by simpa [φ, fin_init_pair] using h.2.symm⟩, Pi.zero_apply]
          rw [hf, integral1D_zero, Set.indicator_of_notMem hy]
      rw [hL, hR, integral1D_indicator_of_isOpenIntervalOrRay hJ_int (hIne.image φ)]
  · have hL : stdIntegral ((snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ))) = 1 := by
      rw [stdIntegral_snocBandCell_of_one hξ_mono
        (hCI ▸ isIntegrable1D_indicator_of_isOpenIntervalOrRay hI), hCI,
        integral1D_indicator_of_isOpenIntervalOrRay hI hIne]; ring
    let H : ℝ → Set ℝ := fun y ↦ {x : ℝ | ![x, y] ∈ snocBandCell C ξ j}
    let J : Set ℝ := (fun p : Fin 2 → ℝ ↦ p 1) '' snocBandCell C ξ j
    have hJ_mem_iff : ∀ y, y ∈ J ↔ (H y).Nonempty := fun y ↦
      ⟨fun ⟨p, hp, hpy⟩ ↦ ⟨p 0, by
          rw [← hpy]; change ![p 0, p 1] ∈ snocBandCell C ξ j
          rwa [show ![p 0, p 1] = p from by ext k; fin_cases k <;> rfl]⟩,
        fun ⟨x, hx⟩ ↦ ⟨![x, y], hx, rfl⟩⟩
    have hH_open_conv : ∀ y : ℝ, IsOpen (H y) ∧ Convex ℝ (H y) := fun y ↦ by
      let S₁ : Finset (Fin r) := Finset.univ.filter fun l ↦ l.castSucc < j
      let S₂ : Finset (Fin r) := Finset.univ.filter fun l ↦ j ≤ l.castSucc
      have hinter : H y = I ∩ (⋂ l ∈ S₁, {x ∈ I | ξ l (fun _ ↦ x) < y}) ∩
          (⋂ l ∈ S₂, {x ∈ I | y < ξ l (fun _ ↦ x)}) := by
        ext x
        simp only [H, Set.mem_ofPred_eq, mem_snocBandCell, fin_init_pair, C, Set.mem_inter_iff,
          Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂]
        exact ⟨fun ⟨hxI, h1, h2⟩ ↦ ⟨⟨hxI, fun l hl ↦ ⟨hxI, h1 l hl⟩⟩, fun l hl ↦ ⟨hxI, h2 l hl⟩⟩,
          fun ⟨⟨hxI, h1⟩, h2⟩ ↦ ⟨hxI, fun l hl ↦ (h1 l hl).2, fun l hl ↦ (h2 l hl).2⟩⟩
      rw [hinter]
      have hφ_oc : ∀ l : Fin r,
          IsOpen {x ∈ I | ξ l (fun _ ↦ x) < y} ∧ Convex ℝ {x ∈ I | ξ l (fun _ ↦ x) < y} ∧
            IsOpen {x ∈ I | y < ξ l (fun _ ↦ x)} ∧ Convex ℝ {x ∈ I | y < ξ l (fun _ ↦ x)} :=
        fun l ↦ monotone_sublevel_open_convex hI_open hI_conv
          ((hξ_cont l).comp (continuous_pi fun _ ↦ continuous_id).continuousOn fun _ ht ↦ ht)
          (hξ_mon l) y
      exact ⟨(hI_open.inter (isOpen_biInter_finset fun l _ ↦ (hφ_oc l).1)).inter
          (isOpen_biInter_finset fun l _ ↦ (hφ_oc l).2.2.1),
        (hI_conv.inter (convex_iInter fun l ↦ convex_iInter fun _ ↦ (hφ_oc l).2.1)).inter
          (convex_iInter fun l ↦ convex_iInter fun _ ↦ (hφ_oc l).2.2.2)⟩
    have hJ_open : IsOpen J := by
      have hJ_eq : J = ⋃ x ∈ I, {y : ℝ | ![x, y] ∈ snocBandCell C ξ j} := by
        ext y; rw [hJ_mem_iff]
        simp only [H, Set.Nonempty, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa [C, fin_init_pair] using hx.1, hx⟩,
          fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
      rw [hJ_eq]
      refine isOpen_biUnion fun x _ ↦ ?_
      have h_int : {y : ℝ | ![x, y] ∈ snocBandCell C ξ j} =
          (⋂ l ∈ Finset.univ.filter (fun l : Fin r ↦ l.castSucc < j),
            Set.Ioi (ξ l (fun _ ↦ x))) ∩
          (⋂ l ∈ Finset.univ.filter (fun l : Fin r ↦ j ≤ l.castSucc),
            Set.Iio (ξ l (fun _ ↦ x))) := by
        ext t; simp only [Set.mem_ofPred_eq, mem_snocBandCell, fin_init_pair, C, Set.mem_inter_iff,
          Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨by assumption, h.1, h.2⟩⟩
      rw [h_int]
      exact (isOpen_biInter_finset fun _ _ ↦ isOpen_Ioi).inter
        (isOpen_biInter_finset fun _ _ ↦ isOpen_Iio)
    obtain ⟨eB, _⟩ := isSemialgebraicHomeomorph_snocBandCell hC_sa hξ_cont hξ_sa hξ_mono j
    have hprod_conn : IsPreconnected (snocProdIoo C) := by
      let φp : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ ![p.1, p.2]
      have himg : snocProdIoo C = φp '' (I ×ˢ Set.Ioo (0 : ℝ) 1) := by
        ext y; simp only [mem_snocProdIoo, Set.mem_image, Set.mem_prod, Prod.exists]
        refine ⟨fun ⟨hy0, hy1, hy2⟩ ↦ ⟨y 0, y 1, ⟨hy0, hy1, hy2⟩,
            by ext k; fin_cases k <;> rfl⟩,
          fun ⟨a, b, ⟨ha, hb1, hb2⟩, hab⟩ ↦ hab ▸
            ⟨by simpa [φp, fin_init_pair, C] using ha, hb1, hb2⟩⟩
      rw [himg]
      exact (hI_preconn.prod isPreconnected_Ioo).image φp
        (continuous_pi fun k ↦ by
          fin_cases k <;> [exact continuous_fst; exact continuous_snd]).continuousOn
    have hE_conn : IsPreconnected (snocBandCell C ξ j) := by
      have h_univ : IsPreconnected (Set.univ : Set ↥(snocProdIoo C)) :=
        preconnectedSpace_iff_univ.mp (Subtype.preconnectedSpace hprod_conn)
      have himg : (fun z : ↥(snocProdIoo C) ↦ (eB.symm z : Fin 2 → ℝ)) '' Set.univ =
          snocBandCell C ξ j := by
        ext y; exact ⟨fun ⟨z, _, hz⟩ ↦ hz ▸ (eB.symm z).2,
          fun hy ↦ ⟨eB ⟨y, hy⟩, Set.mem_univ _, by simp⟩⟩
      rw [← himg]
      exact h_univ.image _ (continuous_subtype_val.comp eB.symm.continuous).continuousOn
    have hJ_ne : J.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hIne
      obtain ⟨y₀, hy₀⟩ := (bandSlice_isOpenIntervalOrRay ξ (fun _ ↦ x₀) (hξ_mono _ hx₀) j).2
      exact ⟨y₀, ![x₀, y₀],
        by rw [mem_snocBandCell, fin_init_pair]; exact ⟨hx₀, hy₀.1, hy₀.2⟩, rfl⟩
    have hJ_int : J.IsOpenIntervalOrRay := isOpenIntervalOrRay_of_isOpen_of_isPreconnected hJ_open
      (hE_conn.image (fun p : Fin 2 → ℝ ↦ p 1) (continuous_apply 1).continuousOn)
    have hR : (fun y : ℝ ↦
          integral1D (fun x ↦ (snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ)) ![x, y])) =
        fun y ↦ -(J.indicator (fun _ ↦ (1 : ℝ)) y) := by
      ext y
      have hHy_ind : (fun x ↦ (snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ)) ![x, y]) =
          (H y).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; simp only [Set.indicator_apply, H, Set.mem_ofPred_eq]
      rw [hHy_ind]
      by_cases hy : y ∈ J
      · rw [integral1D_indicator_of_isOpenIntervalOrRay
          (isOpenIntervalOrRay_of_isOpen_of_isPreconnected
            (hH_open_conv y).1 (hH_open_conv y).2.isPreconnected)
          ((hJ_mem_iff y).mp hy), Set.indicator_of_mem hy]
      · have hH_empty : H y = ∅ := Set.not_nonempty_iff_eq_empty.mp (mt (hJ_mem_iff y).mpr hy)
        rw [hH_empty, integral1D_indicator_empty, Set.indicator_of_notMem hy, neg_zero]
    rw [hL, hR, integral1D_neg (isIntegrable1D_indicator_of_isOpenIntervalOrRay hJ_int),
      integral1D_indicator_of_isOpenIntervalOrRay hJ_int hJ_ne]
    ring

/-- **Two-dimensional Schanuel Fubini theorem for semialgebraic sets.**
For every semialgebraic set `A ⊆ Fin 2 → ℝ`, reversing the two coordinates does not change
`stdIntegral (A.indicator 1)`. -/
theorem stdIntegral_swap_fin_two {A : Set (Fin 2 → ℝ)} (hA : TauCeti.IsSemialgebraic A) :
    stdIntegral (A.indicator (fun _ ↦ (1 : ℝ))) =
      stdIntegral (fun u : Fin 2 → ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) ![u 1, u 0]) := by
  classical
  obtain ⟨m, p, Φ, hA_eq⟩ := hA.exists_eq_setOf_sign_eval
  let L₀ : Finset (MvPolynomial (Fin 2) ℝ) := Finset.univ.image p
  let L : Finset (MvPolynomial (Fin 2) ℝ) :=
    L₀.biUnion fun q ↦
      (Finset.range (q.degreeOf 1 + 1)).image fun k ↦ (pderiv (1 : Fin 2))^[k] q
  let L₁ : Finset (MvPolynomial (Fin 2) ℝ) := L ∪ L.image (pderiv (0 : Fin 2))
  have hL₀_sub : L₀ ⊆ L := fun q hq ↦ Finset.mem_biUnion.mpr ⟨q, hq,
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩⟩
  have hL_sub : L ⊆ L₁ := Finset.subset_union_left
  have hL_closed : ∀ q ∈ L, pderiv (1 : Fin 2) q ∈ L ∨ pderiv (1 : Fin 2) q = 0 := by
    intro r hr
    obtain ⟨q, hq, k, hk, rfl⟩ := by
      simpa only [L, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] using hr
    rw [← Function.iterate_succ_apply' (pderiv (1 : Fin 2)) k q]
    by_cases hk1 : k + 1 < q.degreeOf 1 + 1
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨q, hq,
        Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk1, rfl⟩⟩)
    · exact Or.inr (MvPolynomial.iterate_pderiv_eq_zero_of_degreeOf_lt (by omega))
  obtain ⟨𝒞₁, h𝒞₁_cad, h𝒞₁_one, _, _, h𝒞₁_inv⟩ := cad_theorem L₁
  have hcad1 := h𝒞₁_cad 1 (by omega)
  let 𝒞₁_fin : Finset (Set (Fin 1 → ℝ)) := hcad1.finite.toFinset
  have h_cell_eq : ∀ C ∈ 𝒞₁_fin,
      ∃ (𝒜 : Finset (Set (Fin 2 → ℝ))),
        (∀ E ∈ 𝒜, TauCeti.IsSemialgebraic E ∧
          stdIntegral (E.indicator (fun _ ↦ (1 : ℝ))) =
            stdIntegral (fun u : Fin 2 → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) ![u 1, u 0])) ∧
        (A ∩ {y : Fin 2 → ℝ | Fin.init y ∈ C}).indicator (fun _ ↦ (1 : ℝ)) =
          fun y ↦ ∑ E ∈ 𝒜, E.indicator (fun _ ↦ (1 : ℝ)) y := by
    intro C hC_fin
    have hC : C ∈ 𝒞₁ 1 (by omega) := hcad1.finite.mem_toFinset.mp hC_fin
    have hC_conn := hcad1.isConnected hC
    have hC_sa := hcad1.isSemialgebraic hC
    obtain ⟨x₀, hx₀C⟩ := hC_conn.nonempty
    have hC_inv_L₁ : IsPolySignInvariant (projPoly 1 L₁) C := by
      have h1 := h𝒞₁_inv 1 (by omega) C hC
      rwa [iteratedProjPolyAt_lt le_rfl, iteratedProjPolyAt_self] at h1
    have hC_inv_L : IsPolySignInvariant (projPoly 1 L) C :=
      hC_inv_L₁.mono (projPoly_mono 1 hL_sub)
    let ε₁ : projPoly 1 L₁ → SignType := fun q ↦ SignType.sign (eval x₀ q.1)
    let S₁ : Set (Fin 1 → ℝ) :=
      {x : Fin 1 → ℝ | ∀ q : projPoly 1 L₁, SignType.sign (eval x q.1) = ε₁ q}
    have hC_sub_S₁ : C ⊆ S₁ := fun x hx q ↦
      TauCeti.signInvariant_def.mp (hC_inv_L₁ q.1 q.2) x hx x₀ hx₀C
    have hC_sub_cc₁ : C ⊆ connectedComponentIn S₁ x₀ :=
      hC_conn.isPreconnected.subset_connectedComponentIn hx₀C hC_sub_S₁
    let C₁_full := connectedComponentIn S₁ x₀
    obtain ⟨_, _, r₁, η, hη_cont, _, hη_mono, hη_range, hη_inv, _, _⟩ :=
      (projPoly_signConditions_spec 1 L₁).2 S₁ ⟨ε₁, rfl⟩ C₁_full ⟨x₀, hC_sub_S₁ hx₀C, rfl⟩
    let ε : projPoly 1 L → SignType := fun q ↦ SignType.sign (eval x₀ q.1)
    let S : Set (Fin 1 → ℝ) :=
      {x : Fin 1 → ℝ | ∀ q : projPoly 1 L, SignType.sign (eval x q.1) = ε q}
    have hC_sub_S : C ⊆ S := fun x hx q ↦
      TauCeti.signInvariant_def.mp (hC_inv_L q.1 q.2) x hx x₀ hx₀C
    have hC_sub_cc : C ⊆ connectedComponentIn S x₀ :=
      hC_conn.isPreconnected.subset_connectedComponentIn hx₀C hC_sub_S
    let C_full := connectedComponentIn S x₀
    obtain ⟨_, _, r, ξ, hξ_cont, hξ_sa, hξ_mono, hξ_range, hξ_inv, _, hξ_union⟩ :=
      (projPoly_signConditions_spec 1 L).2 S ⟨ε, rfl⟩ C_full ⟨x₀, hC_sub_S hx₀C, rfl⟩
    have hξ_cont_C : ∀ i, ContinuousOn (ξ i) C := fun i ↦ (hξ_cont i).mono hC_sub_cc
    have hξ_sa_C : ∀ i, TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ ξ i x) C :=
      fun i ↦ (hξ_sa i).mono hC_sa hC_sub_cc
    have hξ_mono_C : ∀ x ∈ C, StrictMono fun i ↦ ξ i x := fun x hx ↦ hξ_mono x (hC_sub_cc hx)
    have hξ_sub_η : ∀ i : Fin r, ∃ j : Fin r₁, ∀ x ∈ C, ξ i x = η j x := by
      intro i
      have hx₀_root : ∃ j₀ : Fin r₁, ξ i x₀ = η j₀ x₀ := by
        have hmem_L : ξ i x₀ ∈ Set.range (fun k ↦ ξ k x₀) := Set.mem_range_self i
        rw [hξ_range x₀ (hC_sub_cc hx₀C)] at hmem_L
        obtain ⟨f, hfL, hf0, hfev⟩ := hmem_L
        have hmem_L₁ : ξ i x₀ ∈ {t : ℝ | ∃ g ∈ L₁,
            (MvPolynomial.finSuccEquiv ℝ 1 (revPoly g)).map
              (MvPolynomial.eval (revCoord 1 x₀)) ≠ 0 ∧ eval (Fin.snoc x₀ t) g = 0} :=
          ⟨f, hL_sub hfL, hf0, hfev⟩
        rw [← hη_range x₀ (hC_sub_cc₁ hx₀C)] at hmem_L₁
        exact hmem_L₁.imp fun _ h ↦ h.symm
      obtain ⟨j₀, hj₀⟩ := hx₀_root
      refine ⟨j₀, fun x hx ↦ ?_⟩
      let U : Set C := {z : C | ξ i z.1 = η j₀ z.1}
      have hU_ne : U.Nonempty := ⟨⟨x₀, hx₀C⟩, hj₀⟩
      have hU_closed : IsClosed U := isClosed_eq
        (continuousOn_iff_continuous_domRestrict.mp (hξ_cont_C i))
        (continuousOn_iff_continuous_domRestrict.mp ((hη_cont j₀).mono hC_sub_cc₁))
      have hU_compl_closed : IsClosed Uᶜ := by
        let Jneq : Finset (Fin r₁) := Finset.univ.filter (· ≠ j₀)
        have hcompl_eq : Uᶜ = ⋃ j ∈ Jneq, {z : C | ξ i z.1 = η j z.1} := by
          ext z
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, U, Jneq]
          constructor
          · intro hne
            have hmem_L : ξ i z.1 ∈ Set.range (fun k ↦ ξ k z.1) := Set.mem_range_self i
            rw [hξ_range z.1 (hC_sub_cc z.2)] at hmem_L
            obtain ⟨f, hfL, hf0, hfev⟩ := hmem_L
            have hmem_L₁ : ξ i z.1 ∈ {t : ℝ | ∃ g ∈ L₁,
                (MvPolynomial.finSuccEquiv ℝ 1 (revPoly g)).map
                  (MvPolynomial.eval (revCoord 1 z.1)) ≠ 0 ∧ eval (Fin.snoc z.1 t) g = 0} :=
              ⟨f, hL_sub hfL, hf0, hfev⟩
            rw [← hη_range z.1 (hC_sub_cc₁ z.2)] at hmem_L₁
            obtain ⟨j, hj⟩ := hmem_L₁
            exact ⟨j, fun heq ↦ hne (hj.symm.trans (by rw [heq])), hj.symm⟩
          · rintro ⟨j, hjne, hj⟩ h0
            exact hjne ((hη_mono z.1 (hC_sub_cc₁ z.2)).injective (hj.symm.trans h0))
        rw [hcompl_eq]
        exact isClosed_biUnion_finset fun j _ ↦ isClosed_eq
          (continuousOn_iff_continuous_domRestrict.mp (hξ_cont_C i))
          (continuousOn_iff_continuous_domRestrict.mp ((hη_cont j).mono hC_sub_cc₁))
      have _ : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC_conn.isPreconnected
      have hfull := IsClopen.eq_univ ⟨hU_closed, isClosed_compl_iff.mp hU_compl_closed⟩ hU_ne
      exact show (⟨x, hx⟩ : C) ∈ U from hfull ▸ trivial
    have hξ_graph_inv : ∀ i : Fin r, IsPolySignInvariant L₁ (snocGraphCell C (ξ i)) := by
      intro i
      obtain ⟨j, hj⟩ := hξ_sub_η i
      have hsub : snocGraphCell C (ξ i) ⊆ snocGraphCell C₁_full (η j) := fun y hy ↦
        ⟨hC_sub_cc₁ hy.1, hy.2.trans (hj (Fin.init y) hy.1)⟩
      exact fun q hq ↦ TauCeti.signInvariant_def.mpr fun x hx y hy ↦
        TauCeti.signInvariant_def.mp (hη_inv (snocGraphCell C₁_full (η j)) (Or.inl ⟨j, rfl⟩) q hq)
          x (hsub hx) y (hsub hy)
    let allCells : Finset (Set (Fin 2 → ℝ)) :=
      (Finset.univ.image (fun i : Fin r ↦ snocGraphCell C (ξ i))) ∪
        (Finset.univ.image (fun j : Fin (r + 1) ↦ snocBandCell C ξ j))
    have hall_mem : ∀ E, E ∈ allCells ↔ E ∈ snocStackCells C ξ := fun E ↦ by
      simp [allCells, mem_snocStackCells, eq_comm]
    have hall_inv : ∀ E ∈ snocStackCells C ξ, IsPolySignInvariant L E := fun E hE q hq ↦ by
      rcases mem_snocStackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · have hsub : snocGraphCell C (ξ i) ⊆ snocGraphCell C_full (ξ i) :=
          fun y hy ↦ ⟨hC_sub_cc hy.1, hy.2⟩
        exact TauCeti.signInvariant_def.mpr fun x hx y hy ↦
          TauCeti.signInvariant_def.mp (hξ_inv _ (Or.inl ⟨i, rfl⟩) q hq) x (hsub hx) y (hsub hy)
      · have hsub : snocBandCell C ξ j ⊆ snocBandCell C_full ξ j :=
          fun y hy ↦ ⟨hC_sub_cc hy.1, hy.2⟩
        exact TauCeti.signInvariant_def.mpr fun x hx y hy ↦
          TauCeti.signInvariant_def.mp (hξ_inv _ (Or.inr ⟨j, rfl⟩) q hq) x (hsub hx) y (hsub hy)
    have hall_pd : (snocStackCells C ξ).PairwiseDisjoint id := by
      rintro E₁ hE₁ E₂ hE₂ hne
      rw [onFun, id, Set.disjoint_left]
      intro y hy₁ hy₂
      rcases mem_snocStackCells.mp hE₁ with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
        rcases mem_snocStackCells.mp hE₂ with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
      · exact hne (by rw [(hξ_mono (Fin.init y) (hC_sub_cc hy₁.1)).injective
          (hy₁.2.symm.trans hy₂.2)])
      · rcases lt_trichotomy i₁.castSucc j₂ with hlt | rfl | hlt
        · linarith [hy₁.2, hy₂.2.1 i₁ hlt]
        · linarith [hy₁.2, hy₂.2.2 i₁ le_rfl]
        · linarith [hy₁.2, hy₂.2.2 i₁ hlt.le]
      · rcases lt_trichotomy i₂.castSucc j₁ with hlt | rfl | hlt
        · linarith [hy₂.2, hy₁.2.1 i₂ hlt]
        · linarith [hy₂.2, hy₁.2.2 i₂ le_rfl]
        · linarith [hy₂.2, hy₁.2.2 i₂ hlt.le]
      · by_contra _
        rcases lt_or_gt_of_ne (fun heq : j₁ = j₂ ↦ hne (by rw [heq])) with hlt | hlt
        · let i : Fin r := ⟨j₁.1, by omega⟩
          linarith [hy₁.2.2 i le_rfl, hy₂.2.1 i (show i.castSucc < j₂ from hlt)]
        · let i : Fin r := ⟨j₂.1, by omega⟩
          linarith [hy₂.2.2 i le_rfl, hy₁.2.1 i (show i.castSucc < j₁ from hlt)]
    have hall_union : ⋃₀ snocStackCells C ξ = {y : Fin 2 → ℝ | Fin.init y ∈ C} := by
      ext y; simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
      refine ⟨fun ⟨E, hE, hyE⟩ ↦ ?_, fun hyC ↦ ?_⟩
      · rcases mem_snocStackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> exact hyE.1
      · have hyC_full : y ∈ ⋃₀ snocStackCells C_full ξ := by
          rw [hξ_union]; exact hC_sub_cc hyC
        obtain ⟨E_full, hE_full, hyE_full⟩ := Set.mem_sUnion.mp hyC_full
        rcases mem_snocStackCells.mp hE_full with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨snocGraphCell C (ξ i), Or.inl ⟨i, rfl⟩, hyC, hyE_full.2⟩
        · exact ⟨snocBandCell C ξ j, Or.inr ⟨j, rfl⟩, hyC, hyE_full.2⟩
    let 𝒜 := allCells.filter (· ⊆ A)
    have hE_sa : ∀ E ∈ snocStackCells C ξ, TauCeti.IsSemialgebraic E := fun E hE ↦ by
      rcases mem_snocStackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact isSemialgebraic_snocGraphCell (hξ_sa_C i)
      · exact isSemialgebraic_snocBandCell hC_sa hξ_sa_C j
    have hE_swap : ∀ E ∈ snocStackCells C ξ,
        stdIntegral (E.indicator (fun _ ↦ (1 : ℝ))) =
          stdIntegral (fun u : Fin 2 → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) ![u 1, u 0]) := by
      rcases h𝒞₁_one (by omega) C hC with ⟨a, rfl⟩ | hI_int
      · exact snocCell_swap2_eq_of_point a ξ hξ_mono_C
      · let I : Set ℝ := {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C}
        have hC_eq_I : C = {x : Fin 1 → ℝ | x 0 ∈ I} := by
          ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
          · change (fun _ : Fin 1 ↦ x 0) ∈ C; rwa [fin_one_const x]
          · rw [← fin_one_const x]; exact hx
        have hIne : I.Nonempty := ⟨x₀ 0, by change (fun _ : Fin 1 ↦ x₀ 0) ∈ C; rwa [fin_one_const]⟩
        have hξ_mon_I : ∀ i : Fin r,
            (∀ s ∈ I, ∀ t ∈ I, ξ i (fun _ ↦ s) = ξ i (fun _ ↦ t)) ∨
              StrictMonoOn (fun t ↦ ξ i (fun _ ↦ t)) I ∨
              StrictAntiOn (fun t ↦ ξ i (fun _ ↦ t)) I := by
          intro i
          have hmem_L : ξ i x₀ ∈ Set.range (fun k ↦ ξ k x₀) := Set.mem_range_self i
          rw [hξ_range x₀ (hC_sub_cc hx₀C)] at hmem_L
          obtain ⟨f, hfL, hf0, hfev⟩ := hmem_L
          let P₀ : ℝ[X] :=
            (MvPolynomial.finSuccEquiv ℝ 1 (revPoly f)).map (MvPolynomial.eval (revCoord 1 x₀))
          have hex : ∃ k : ℕ, (Polynomial.derivative^[k] P₀).eval (ξ i x₀) ≠ 0 :=
            exists_iterate_derivative_eval_ne_zero P₀ hf0 (ξ i x₀)
          let m := Nat.find hex
          have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
            have h0 := Nat.find_spec hex
            change (Polynomial.derivative^[m] P₀).eval (ξ i x₀) ≠ 0 at h0
            rw [hm0, Function.iterate_zero_apply] at h0
            have hev0 : P₀.eval (ξ i x₀) = 0 := by
              have h0' := eval_snoc_iterate_pderiv_one f x₀ (ξ i x₀) 0
              rw [Function.iterate_zero_apply] at h0'
              exact h0'.symm.trans hfev
            exact h0 hev0
          have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne0
          have hm_sub : (Polynomial.derivative^[m - 1] P₀).eval (ξ i x₀) = 0 :=
            by_contra fun hne ↦ Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one) hne
          have hm_spec : (Polynomial.derivative^[m] P₀).eval (ξ i x₀) ≠ 0 := Nat.find_spec hex
          have hx₀_const : x₀ = fun _ ↦ x₀ 0 := (fin_one_const x₀).symm
          have hm_root_x₀ :
              eval (Fin.snoc (fun _ : Fin 1 ↦ x₀ 0) (ξ i (fun _ ↦ x₀ 0)))
                ((pderiv (1 : Fin 2))^[m - 1] f) = 0 := by
            rw [← hx₀_const, eval_snoc_iterate_pderiv_one]; exact hm_sub
          have hm_simp_x₀ :
              eval (Fin.snoc (fun _ : Fin 1 ↦ x₀ 0) (ξ i (fun _ ↦ x₀ 0)))
                ((pderiv (1 : Fin 2))^[m] f) ≠ 0 := by
            rw [← hx₀_const, eval_snoc_iterate_pderiv_one]; exact hm_spec
          have hiter_mem : ∀ k, (pderiv (1 : Fin 2))^[k] f ∈ L ∨ (pderiv (1 : Fin 2))^[k] f = 0 :=
            fun k ↦ by induction k with
            | zero => exact Or.inl hfL
            | succ k ih =>
              rw [Function.iterate_succ_apply']
              rcases ih with hk | hk
              · exact hL_closed _ hk
              · right; rw [hk, map_zero]
          have hg_mem_L : (pderiv (1 : Fin 2))^[m - 1] f ∈ L := by
            rcases hiter_mem (m - 1) with hmem | hz
            · exact hmem
            · exfalso
              have hm_succ : (pderiv (1 : Fin 2))^[m] f = 0 := by
                rw [← Nat.sub_add_cancel hm_pos, Function.iterate_succ_apply', hz, map_zero]
              rw [hm_succ, map_zero] at hm_simp_x₀; exact hm_simp_x₀ rfl
          have hgraph_inv := hξ_graph_inv i
          rw [hC_eq_I] at hgraph_inv
          have hpt_mem : ∀ {s : ℝ}, s ∈ I →
              Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ s) (ξ i (fun _ ↦ s)) ∈
                snocGraphCell {x : Fin 1 → ℝ | x 0 ∈ I} (ξ i) := fun hs ↦
            ⟨by rw [Fin.init_snoc]; exact hs, by rw [Fin.init_snoc, Fin.snoc_last]⟩
          have hx₀I : x₀ 0 ∈ I := by
            have hmem := hC_eq_I ▸ hx₀C; exact hmem
          have hξ_root : ∀ t ∈ I, eval (Fin.snoc (fun _ : Fin 1 ↦ t) (ξ i (fun _ ↦ t)))
              ((pderiv (1 : Fin 2))^[m - 1] f) = 0 := fun t ht ↦ by
            have hsign := TauCeti.signInvariant_def.mp (hgraph_inv _ (hL_sub hg_mem_L))
              _ (hpt_mem ht) _ (hpt_mem hx₀I)
            rw [hm_root_x₀, sign_zero] at hsign
            exact sign_eq_zero_iff.mp hsign
          have hξ_simp : ∀ t ∈ I, eval (Fin.snoc (fun _ : Fin 1 ↦ t) (ξ i (fun _ ↦ t)))
              ((pderiv (1 : Fin 2))^[m] f) ≠ 0 := fun t ht ↦ by
            rcases hiter_mem m with hmem | hz
            · have hsign := TauCeti.signInvariant_def.mp (hgraph_inv _ (hL_sub hmem))
                _ (hpt_mem ht) _ (hpt_mem hx₀I)
              intro hz'; rw [hz', sign_zero] at hsign
              exact hm_simp_x₀ (sign_eq_zero_iff.mp hsign.symm)
            · rw [hz, map_zero] at hm_simp_x₀; exact absurd rfl hm_simp_x₀
          exact monotone_root_of_closed_pderiv_one hL_sub hL_closed hI_int (ξ i)
            (hC_eq_I ▸ hξ_cont_C i) hfL hm_pos hξ_root hξ_simp
            (Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg_mem_L))) hgraph_inv
        rw [hC_eq_I]
        exact snocCell_swap2_eq_of_openInterval hI_int hIne ξ (hC_eq_I ▸ hξ_cont_C)
          (hC_eq_I ▸ hξ_mono_C) hξ_mon_I (hC_eq_I ▸ hξ_sa_C)
    have h_part_A : (A ∩ {y : Fin 2 → ℝ | Fin.init y ∈ C}).indicator (fun _ ↦ (1 : ℝ)) =
        fun y ↦ ∑ E ∈ 𝒜, E.indicator (fun _ ↦ (1 : ℝ)) y := by
      ext y
      have hadap : ∀ E ∈ snocStackCells C ξ, E ⊆ A ∨ Disjoint E A := fun E hE ↦ by
        rw [hA_eq]
        exact TauCeti.subset_or_disjoint_setOf_sign (f := fun j z ↦ eval z (p j)) (fun j ↦
          hall_inv E hE (p j) (hL₀_sub (Finset.mem_image_of_mem _ (Finset.mem_univ j)))) Φ
      by_cases hy : y ∈ A ∩ {y : Fin 2 → ℝ | Fin.init y ∈ C}
      · rw [Set.indicator_of_mem hy]
        obtain ⟨E₀, hE₀, hyE₀⟩ := Set.mem_sUnion.mp (hall_union.symm ▸ hy.2)
        have hE₀𝒜 : E₀ ∈ 𝒜 := Finset.mem_filter.mpr ⟨(hall_mem E₀).mpr hE₀,
          (hadap E₀ hE₀).resolve_right fun hd ↦ Set.disjoint_left.mp hd hyE₀ hy.1⟩
        rw [Finset.sum_eq_single E₀ (fun E hE hne ↦ by
            exact Set.indicator_of_notMem (Set.disjoint_left.mp
              (hall_pd ((hall_mem E).mp (Finset.mem_filter.mp hE).1) hE₀ hne).symm hyE₀) _)
          fun hnot ↦ absurd hE₀𝒜 hnot, Set.indicator_of_mem hyE₀]
      · rw [Set.indicator_of_notMem hy, Finset.sum_eq_zero]
        intro E hE
        have hEC : E ⊆ {y : Fin 2 → ℝ | Fin.init y ∈ C} := fun z hz ↦
          hall_union ▸ Set.mem_sUnion_of_mem hz ((hall_mem E).mp (Finset.mem_filter.mp hE).1)
        exact Set.indicator_of_notMem (fun hyE ↦ hy ⟨(Finset.mem_filter.mp hE).2 hyE, hEC hyE⟩) _
    refine ⟨𝒜, fun E hE ↦ ?_, h_part_A⟩
    have hE_st := (hall_mem E).mp (Finset.mem_filter.mp hE).1
    exact ⟨hE_sa E hE_st, hE_swap E hE_st⟩
  choose 𝒜 h𝒜_prop h𝒜_eq using fun C (hC : C ∈ 𝒞₁_fin) ↦ h_cell_eq C hC
  have hA_split : A.indicator (fun _ ↦ (1 : ℝ)) =
      fun y ↦ ∑ C ∈ 𝒞₁_fin.attach, ∑ E ∈ 𝒜 C.1 C.2, E.indicator (fun _ ↦ (1 : ℝ)) y := by
    ext y
    obtain ⟨C₀, hC₀, hyC₀⟩ := Set.mem_sUnion.mp
      (hcad1.isPartition.sUnion_eq_univ ▸ Set.mem_univ (Fin.init y))
    have hC₀_fin : C₀ ∈ 𝒞₁_fin := hcad1.finite.mem_toFinset.mpr hC₀
    rw [Finset.sum_eq_single ⟨C₀, hC₀_fin⟩ (fun C _ hne ↦ by
        have hdisj := hcad1.isPartition.pairwiseDisjoint
          (hcad1.finite.mem_toFinset.mp C.2) hC₀ fun h ↦ hne (Subtype.ext h)
        have hy_not : y ∉ A ∩ {z : Fin 2 → ℝ | Fin.init z ∈ C.1} :=
          fun h ↦ Set.disjoint_left.mp hdisj h.2 hyC₀
        have h0 := congrFun (h𝒜_eq C.1 C.2) y
        rw [Set.indicator_of_notMem hy_not] at h0
        exact h0.symm)
      fun hnot ↦ absurd (Finset.mem_attach _ _) hnot, ← congrFun (h𝒜_eq C₀ hC₀_fin) y]
    by_cases hyA : y ∈ A
    · rw [Set.indicator_of_mem hyA,
        Set.indicator_of_mem (show y ∈ A ∩ {z | Fin.init z ∈ C₀} from ⟨hyA, hyC₀⟩)]
    · rw [Set.indicator_of_notMem hyA,
        Set.indicator_of_notMem (show y ∉ A ∩ {z | Fin.init z ∈ C₀} from fun h ↦ hyA h.1)]
  have hswap_sa : ∀ {E : Set (Fin 2 → ℝ)}, TauCeti.IsSemialgebraic E →
      IsStdIntegrable (fun u : Fin 2 → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) ![u 1, u 0]) := by
    intro E hE
    have hpre : TauCeti.IsSemialgebraic {u : Fin 2 → ℝ | ![u 1, u 0] ∈ E} := by
      convert hE.preimage_comp (Equiv.swap (0 : Fin 2) 1) using 1
      ext u; rw [Set.mem_preimage, show u ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![u 1, u 0] from by
        ext k; fin_cases k <;> simp]; rfl
    simpa [Set.indicator] using isStdIntegrable_indicator_of_isSemialgebraic hpre
  have hL_sum : stdIntegral (A.indicator (fun _ ↦ (1 : ℝ))) =
      ∑ C ∈ 𝒞₁_fin.attach, ∑ E ∈ 𝒜 C.1 C.2, stdIntegral (E.indicator (fun _ ↦ (1 : ℝ))) := by
    rw [hA_split, stdIntegral_finset_sum]
    · exact Finset.sum_congr rfl fun C _ ↦ stdIntegral_finset_sum _ _ fun E hE ↦
        isStdIntegrable_indicator_of_isSemialgebraic (h𝒜_prop C.1 C.2 E hE).1
    · exact fun C _ ↦ isStdIntegrable_finset_sum _ _ fun E hE ↦
        isStdIntegrable_indicator_of_isSemialgebraic (h𝒜_prop C.1 C.2 E hE).1
  have hR_sum : stdIntegral (fun u : Fin 2 → ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) ![u 1, u 0]) =
      ∑ C ∈ 𝒞₁_fin.attach, ∑ E ∈ 𝒜 C.1 C.2,
        stdIntegral (fun u : Fin 2 → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) ![u 1, u 0]) := by
    have hA_swap_split : (fun u : Fin 2 → ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) ![u 1, u 0]) =
        fun u ↦ ∑ C ∈ 𝒞₁_fin.attach, ∑ E ∈ 𝒜 C.1 C.2,
          E.indicator (fun _ ↦ (1 : ℝ)) ![u 1, u 0] := funext fun u ↦ congrFun hA_split ![u 1, u 0]
    rw [hA_swap_split, stdIntegral_finset_sum]
    · exact Finset.sum_congr rfl fun C _ ↦ stdIntegral_finset_sum _ _ fun E hE ↦
        hswap_sa (h𝒜_prop C.1 C.2 E hE).1
    · exact fun C _ ↦ isStdIntegrable_finset_sum _ _ fun E hE ↦
        hswap_sa (h𝒜_prop C.1 C.2 E hE).1
  rw [hL_sum, hR_sum]
  exact Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun E hE ↦
    (h𝒜_prop C.1 C.2 E hE).2

end TwoDimFubini

/-! ### Section 3: Permutation Invariance and Main Basis Independence Theorem -/

section MainTheorem

private lemma stepIntegral_indicator_semialgebraic {m : ℕ} {A : Set (Fin (m + 1) → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) :
    ∃ (r : ℕ) (c : Fin r → ℝ) (T : Fin r → Set (Fin m → ℝ)),
      (∀ j, TauCeti.IsSemialgebraic (T j)) ∧
      stepIntegral (A.indicator (fun _ ↦ (1 : ℝ))) =
        fun x ↦ ∑ j : Fin r, c j * (T j).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  obtain ⟨k, p, Φ, rfl⟩ := hA.exists_eq_setOf_sign_eval
  let L : Finset (MvPolynomial (Fin (m + 1)) ℝ) := Finset.univ.image p
  obtain ⟨𝒞, h𝒞_cad, _, _, _, h𝒞_inv⟩ := cad_theorem L
  have hcad_top := h𝒞_cad (m + 1) le_rfl
  let S : Set (Fin (m + 1) → ℝ) := {y | Φ fun i ↦ SignType.sign (eval y (p i))}
  have hadap : ∀ E ∈ 𝒞 (m + 1) le_rfl, E ⊆ S ∨ Disjoint E S := fun E hE ↦
    TauCeti.subset_or_disjoint_setOf_sign (f := fun i y ↦ eval y (p i)) (fun i ↦
      h𝒞_inv (m + 1) le_rfl E hE (p i) (by
        rw [iteratedProjPolyAt_self]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))) Φ
  let 𝒜 : Finset (Set (Fin (m + 1) → ℝ)) := hcad_top.finite.toFinset.filter (· ⊆ S)
  have hS_ind : S.indicator (fun _ ↦ (1 : ℝ)) =
      fun y ↦ ∑ E ∈ 𝒜, E.indicator (fun _ ↦ (1 : ℝ)) y := by
    ext y
    have hUnion : ⋃₀ {E ∈ 𝒞 (m + 1) le_rfl | E ⊆ S} = S := hcad_top.sUnion_sep_subset hadap
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      obtain ⟨E₀, hE₀, hyE₀⟩ := Set.mem_sUnion.mp (hUnion.symm ▸ hy)
      have hE₀𝒜 : E₀ ∈ 𝒜 := Finset.mem_filter.mpr ⟨hcad_top.finite.mem_toFinset.mpr hE₀.1, hE₀.2⟩
      rw [Finset.sum_eq_single E₀ (fun E hE hne ↦ by
          exact Set.indicator_of_notMem (Set.disjoint_left.mp
            (hcad_top.isPartition.pairwiseDisjoint
              (hcad_top.finite.mem_toFinset.mp (Finset.mem_filter.mp hE).1) hE₀.1 hne).symm
            hyE₀) _)
        fun hnot ↦ absurd hE₀𝒜 hnot, Set.indicator_of_mem hyE₀]
    · rw [Set.indicator_of_notMem hy, Finset.sum_eq_zero]
      intro E hE; exact Set.indicator_of_notMem (fun hyE ↦ hy ((Finset.mem_filter.mp hE).2 hyE)) _
  have hE_step : ∀ E ∈ 𝒜, ∃ c : ℝ,
      stepIntegral (E.indicator (fun _ ↦ (1 : ℝ))) =
        fun x ↦ c * (Fin.init '' E).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro E hE
    have hE𝒞 : E ∈ 𝒞 (m + 1) le_rfl := hcad_top.finite.mem_toFinset.mp (Finset.mem_filter.mp hE).1
    let C := Fin.init '' E
    obtain ⟨r, ξ, _, _, hξ_mono, hstack⟩ :=
      hcad_top.exists_snocStackCells (Set.mem_image_of_mem _ hE𝒞)
    rcases mem_snocStackCells.mp ((Set.ext_iff.mp hstack E).mp ⟨hE𝒞, rfl⟩) with
        ⟨i, hi⟩ | ⟨j, hj⟩
    · refine ⟨1, funext fun x ↦ ?_⟩
      rw [one_mul, stepIntegral_apply]
      by_cases hx : x ∈ C
      · have hf : (fun t ↦ E.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) =
            ({ξ i x} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) := by
          ext t; rw [← hi]
          by_cases ht : t = ξ i x
          · have hm : Fin.snoc x t ∈ snocGraphCell (Fin.init '' E) (ξ i) := by
              rw [mem_snocGraphCell, Fin.init_snoc, Fin.snoc_last]; exact ⟨hx, ht⟩
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem (Set.mem_singleton_iff.mpr ht)]
          · have hm : Fin.snoc x t ∉ snocGraphCell (Fin.init '' E) (ξ i) := by
              rw [mem_snocGraphCell, Fin.init_snoc, Fin.snoc_last]; exact fun h ↦ ht h.2
            rw [Set.indicator_of_notMem hm,
              Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr ht)]
        rw [hf, integral1D_indicator_singleton, Set.indicator_of_mem hx]
      · have hf : (fun t ↦ E.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) = 0 := by
          ext t; rw [← hi, Set.indicator_of_notMem fun h ↦ by
            rw [mem_snocGraphCell, Fin.init_snoc] at h; exact hx h.1, Pi.zero_apply]
        rw [hf, integral1D_zero, Set.indicator_of_notMem hx]
    · refine ⟨-1, funext fun x ↦ ?_⟩
      rw [stepIntegral_apply]
      by_cases hx : x ∈ C
      · rw [Set.indicator_of_mem hx, mul_one, ← hj, (integral1D_snocBandCell_fiber hξ_mono j hx).2]
      · have hf : (fun t ↦ E.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) = 0 := by
          ext t; rw [← hj, Set.indicator_of_notMem fun h ↦ by
            rw [mem_snocBandCell, Fin.init_snoc] at h; exact hx h.1, Pi.zero_apply]
        rw [hf, integral1D_zero, Set.indicator_of_notMem hx, mul_zero]
  choose cE hcE using fun E (hE : E ∈ 𝒜) ↦ hE_step E hE
  let e : 𝒜 ≃ Fin 𝒜.card := (Fintype.equivFin 𝒜).trans (finCongr (Fintype.card_coe 𝒜))
  refine ⟨𝒜.card, fun j ↦ cE (e.symm j).1 (e.symm j).2,
    fun j ↦ Fin.init '' (e.symm j).1, fun j ↦ hcad_top.image_init.isSemialgebraic
      (Set.mem_image_of_mem _
        (hcad_top.finite.mem_toFinset.mp (Finset.mem_filter.mp (e.symm j).2).1)),
    funext fun x ↦ ?_⟩
  have hstep_sum : stepIntegral (S.indicator (fun _ ↦ (1 : ℝ))) x =
      ∑ E ∈ 𝒜.attach, stepIntegral (E.1.indicator (fun _ ↦ (1 : ℝ))) x := by
    rw [stepIntegral_apply, hS_ind, integral1D_finset_sum]
    · rw [← Finset.sum_attach 𝒜]; rfl
    · intro E hE
      exact ((isStdIntegrable_succ _).mp (isStdIntegrable_snocCell hcad_top
        (hcad_top.finite.mem_toFinset.mp (Finset.mem_filter.mp hE).1))).1 x
  change stepIntegral (S.indicator (fun _ ↦ (1 : ℝ))) x = _
  rw [hstep_sum, Finset.sum_congr rfl fun E _ ↦ congrFun (hcE E.1 E.2) x]
  exact (Fintype.sum_equiv e.symm _
    (fun E : 𝒜 ↦ cE E.1 E.2 * (Fin.init '' E.1).indicator (fun _ ↦ (1 : ℝ)) x)
    fun _ ↦ rfl).symm

/-- For every `n : ℕ`, every semialgebraic set `A ⊆ Fin n → ℝ`, and every coordinate permutation
`σ : Equiv.Perm (Fin n)`, permuting coordinates preserves `stdIntegral (A.indicator 1)`. -/
theorem stdIntegral_perm_indicator_of_isSemialgebraic :
    ∀ {n : ℕ} (A : Set (Fin n → ℝ)), TauCeti.IsSemialgebraic A →
      ∀ σ : Equiv.Perm (Fin n),
        stdIntegral (A.indicator (fun _ ↦ (1 : ℝ))) =
          stdIntegral (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (x ∘ σ))
  | 0, _, _, σ => by rw [Subsingleton.elim σ 1]; rfl
  | 1, _, _, σ => by rw [Subsingleton.elim σ 1]; rfl
  | m + 2, A, hA, σ => by
    have hadj : ∀ i : Fin (m + 1), ∀ (B : Set (Fin (m + 2) → ℝ)), TauCeti.IsSemialgebraic B →
        stdIntegral (B.indicator (fun _ ↦ (1 : ℝ))) =
          stdIntegral
            (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x ∘ Equiv.swap i.castSucc i.succ)) := by
      intro i B hB
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, stdIntegral_append_eq (n := m) (m := 2),
          stdIntegral_append_eq (n := m) (m := 2)]
        congr 1; ext z
        have hBz : TauCeti.IsSemialgebraic {u : Fin 2 → ℝ | Fin.append z u ∈ B} := by
          let p : Fin (m + 2) → MvPolynomial (Fin 2) ℝ := fun k ↦
            @Fin.addCases m 2 (fun _ ↦ MvPolynomial (Fin 2) ℝ) (fun a ↦ C (z a)) (fun b ↦ X b) k
          have hp : ∀ u : Fin 2 → ℝ, Fin.append z u = fun k ↦ eval u (p k) := fun u ↦
            funext (@Fin.addCases m 2 (fun k ↦ Fin.append z u k = eval u (p k))
              (fun a ↦ by simp [p]) (fun b ↦ by simp [p]))
          have hpre : {u : Fin 2 → ℝ | Fin.append z u ∈ B} =
              (fun u k ↦ eval u (p k)) ⁻¹' B := by
            ext u; rw [Set.mem_preimage, ← hp u]; rfl
          rw [hpre]; exact hB.preimage_eval p
        have hswap_app : ∀ u : Fin 2 → ℝ,
            Fin.append z u ∘ ⇑(Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))) =
              Fin.append z ![u 1, u 0] := fun u ↦ by
          ext k
          refine @Fin.addCases m 2
            (fun k ↦ (Fin.append z u ∘
              ⇑(Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))) k =
              Fin.append z ![u 1, u 0] k) (fun a ↦ ?_) (fun b ↦ ?_) k
          · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
              Fin.append_left, Fin.append_left]
          · fin_cases b
            · change Fin.append z u ((Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))
                  (Fin.natAdd m (0 : Fin 2))) = Fin.append z ![u 1, u 0] (Fin.natAdd m (0 : Fin 2))
              conv_lhs =>
                rw [show Fin.natAdd m (0 : Fin 2) = (Fin.last m).castSucc from Fin.ext (by simp),
                  Equiv.swap_apply_left,
                  show Fin.last (m + 1) = Fin.natAdd m (1 : Fin 2) from Fin.ext (by simp)]
              rw [Fin.append_right, Fin.append_right]; rfl
            · change Fin.append z u ((Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))
                  (Fin.natAdd m (1 : Fin 2))) = Fin.append z ![u 1, u 0] (Fin.natAdd m (1 : Fin 2))
              conv_lhs =>
                rw [show Fin.natAdd m (1 : Fin 2) = Fin.last (m + 1) from Fin.ext (by simp),
                  Equiv.swap_apply_right,
                  show (Fin.last m).castSucc = Fin.natAdd m (0 : Fin 2) from Fin.ext (by simp)]
              rw [Fin.append_right, Fin.append_right]; rfl
        have hL2 : (fun u : Fin 2 → ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Fin.append z u)) =
            ({u : Fin 2 → ℝ | Fin.append z u ∈ B}).indicator (fun _ ↦ (1 : ℝ)) := by
          ext u; by_cases hu : Fin.append z u ∈ B <;> simp [hu]
        have hR2 : (fun u : Fin 2 → ℝ ↦
              B.indicator (fun _ ↦ (1 : ℝ))
                (Fin.append z u ∘ ⇑(Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))))) =
            fun u : Fin 2 → ℝ ↦ ({u : Fin 2 → ℝ | Fin.append z u ∈ B}).indicator
              (fun _ ↦ (1 : ℝ)) ![u 1, u 0] := by
          ext u; rw [hswap_app u]; by_cases hu : Fin.append z ![u 1, u 0] ∈ B <;> simp [hu]
        rw [hL2, hR2]
        exact stdIntegral_swap_fin_two hBz
      | cast j =>
        let σ₀ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j.castSucc j.succ
        let σ' : Equiv.Perm (Fin (m + 2)) := Equiv.swap j.castSucc.castSucc j.castSucc.succ
        obtain ⟨r, c, T, hT_sa, hstep⟩ := stepIntegral_indicator_semialgebraic hB
        have hstep_swap : stepIntegral (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x ∘ σ')) =
            fun y ↦ stepIntegral (B.indicator (fun _ ↦ (1 : ℝ))) (y ∘ σ₀) := by
          ext y; rw [stepIntegral_apply, stepIntegral_apply]; congr 1; ext t
          rw [show σ' = Equiv.swap j.castSucc.castSucc j.succ.castSucc from
            congrArg (Equiv.swap j.castSucc.castSucc) (Fin.castSucc_succ j).symm,
            Fin.snoc_comp_swap_castSucc]
        have hL_sum : stdIntegral (B.indicator (fun _ ↦ (1 : ℝ))) =
            ∑ l : Fin r, c l * stdIntegral ((T l).indicator (fun _ ↦ (1 : ℝ))) := by
          rw [stdIntegral_succ, hstep, stdIntegral_finset_sum]
          · exact Finset.sum_congr rfl fun l _ ↦
              stdIntegral_const_mul (c l) (isStdIntegrable_indicator_of_isSemialgebraic (hT_sa l))
          · exact fun l _ ↦
              (isStdIntegrable_indicator_of_isSemialgebraic (hT_sa l)).const_mul (c l)
        have hT_swap_sa : ∀ l : Fin r,
            TauCeti.IsSemialgebraic {y : Fin (m + 1) → ℝ | y ∘ σ₀ ∈ T l} := fun l ↦
          (hT_sa l).preimage_comp σ₀
        have hT_ind : ∀ l : Fin r,
            (fun y : Fin (m + 1) → ℝ ↦ (T l).indicator (fun _ ↦ (1 : ℝ)) (y ∘ σ₀)) =
              ({y : Fin (m + 1) → ℝ | y ∘ σ₀ ∈ T l}).indicator (fun _ ↦ (1 : ℝ)) := fun l ↦ by
          ext y; by_cases hy : y ∘ σ₀ ∈ T l <;> simp [hy]
        have hR_sum : stdIntegral (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x ∘ σ')) =
            ∑ l : Fin r, c l *
              stdIntegral (fun y ↦ (T l).indicator (fun _ ↦ (1 : ℝ)) (y ∘ σ₀)) := by
          rw [stdIntegral_succ, hstep_swap, show (fun y ↦
                stepIntegral (B.indicator (fun _ ↦ (1 : ℝ))) (y ∘ σ₀)) =
              fun y ↦ ∑ l : Fin r, c l * (T l).indicator (fun _ ↦ (1 : ℝ)) (y ∘ σ₀) from
                funext fun y ↦ congrFun hstep (y ∘ σ₀), stdIntegral_finset_sum]
          · exact Finset.sum_congr rfl fun l _ ↦ stdIntegral_const_mul (c l)
              (by rw [hT_ind l]; exact isStdIntegrable_indicator_of_isSemialgebraic (hT_swap_sa l))
          · exact fun l _ ↦ by
              rw [show (fun y ↦ c l * (T l).indicator (fun _ ↦ (1 : ℝ)) (y ∘ σ₀)) =
                fun y ↦ c l * ({y | y ∘ σ₀ ∈ T l}).indicator (fun _ ↦ (1 : ℝ)) y from
                  congrArg (fun g y ↦ c l * g y) (hT_ind l)]
              exact (isStdIntegrable_indicator_of_isSemialgebraic (hT_swap_sa l)).const_mul (c l)
        change stdIntegral (B.indicator (fun _ ↦ (1 : ℝ))) =
          stdIntegral (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x ∘ σ'))
        rw [hL_sum, hR_sum]
        exact Finset.sum_congr rfl fun l _ ↦ congrArg (c l * ·)
          (stdIntegral_perm_indicator_of_isSemialgebraic (T l) (hT_sa l) σ₀)
    have hcl : ∀ (τ : Equiv.Perm (Fin (m + 2))),
        τ ∈ Submonoid.closure (Set.range fun i : Fin (m + 1) ↦ Equiv.swap i.castSucc i.succ) →
          ∀ (B : Set (Fin (m + 2) → ℝ)), TauCeti.IsSemialgebraic B →
            stdIntegral (B.indicator (fun _ ↦ (1 : ℝ))) =
              stdIntegral (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x ∘ τ)) := by
      intro τ hτ
      induction hτ using Submonoid.closure_induction with
      | mem g hg => obtain ⟨i, rfl⟩ := hg; exact hadj i
      | one => intro B _; rfl
      | mul τ₁ τ₂ _ _ ih₁ ih₂ =>
        intro B hB
        let B₂ : Set (Fin (m + 2) → ℝ) := {y | y ∘ τ₂ ∈ B}
        have hB₂ : TauCeti.IsSemialgebraic B₂ := hB.preimage_comp τ₂
        have hcomp : (fun x : Fin (m + 2) → ℝ ↦ B₂.indicator (fun _ ↦ (1 : ℝ)) (x ∘ τ₁)) =
            fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x ∘ (τ₁ * τ₂)) := by
          ext x
          have hmul : (x ∘ τ₁) ∘ τ₂ = x ∘ ⇑(τ₁ * τ₂) := by ext k; rfl
          by_cases hx : x ∘ ⇑(τ₁ * τ₂) ∈ B
          · rw [Set.indicator_of_mem (show x ∘ τ₁ ∈ B₂ by change (x ∘ τ₁) ∘ τ₂ ∈ B; rwa [hmul]),
              Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem
              (show x ∘ τ₁ ∉ B₂ by change ¬ (x ∘ τ₁) ∘ τ₂ ∈ B; rwa [hmul]),
              Set.indicator_of_notMem hx]
        have hB₂_eq : B₂.indicator (fun _ ↦ (1 : ℝ)) =
            fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) (y ∘ τ₂) := by
          ext y; by_cases hy : y ∘ τ₂ ∈ B <;> simp [B₂, hy]
        calc stdIntegral (B.indicator (fun _ ↦ (1 : ℝ)))
            = stdIntegral (fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) (y ∘ τ₂)) := ih₂ B hB
          _ = stdIntegral (B₂.indicator (fun _ ↦ (1 : ℝ))) := congrArg stdIntegral hB₂_eq.symm
          _ = stdIntegral (fun x ↦ B₂.indicator (fun _ ↦ (1 : ℝ)) (x ∘ τ₁)) := ih₁ B₂ hB₂
          _ = stdIntegral (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x ∘ (τ₁ * τ₂))) :=
              congrArg stdIntegral hcomp
    exact hcl σ ((Equiv.Perm.mclosure_swap_castSucc_succ (m + 1)).symm ▸ Submonoid.mem_top σ) A hA

/-- **Theorem 4.5 / Theorem 1.1 (`thm:basis-independence-schanuel-euler`).**
For every semialgebraic set `A ⊆ Fin n → ℝ`, the indicator function `1_A` is basis-independent
Schanuel integrable (`IsIntegrable`), i.e., Schanuel integrable with respect to every ordered linear
basis of `ℝ^n` and with `integralWrt v (1_A)` independent of the choice of ordered basis `v`. -/
theorem isIntegrable_indicator_of_isSemialgebraic {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) :
    IsIntegrable (A.indicator (fun _ ↦ (1 : ℝ))) := by
  refine permutation_reduction (A.indicator (fun _ ↦ (1 : ℝ)))
    (fun v ↦ isIntegrableWrt_indicator_of_isSemialgebraic hA v) ?_
  intro v σ
  have hB : TauCeti.IsSemialgebraic (v.equivFun '' A) := by
    have hpre : v.equivFun '' A = (fun y : Fin n → ℝ ↦ v.equivFun.symm y) ⁻¹' A := by
      ext y; exact ⟨fun ⟨x, hx, hy⟩ ↦ by simpa [← hy] using hx,
        fun hy ↦ ⟨v.equivFun.symm y, hy, v.equivFun.apply_symm_apply y⟩⟩
    rw [hpre]
    have hep : ∃ p : Fin n → MvPolynomial (Fin n) ℝ,
        ∀ y, v.equivFun.symm y = fun i ↦ eval y (p i) := by
      refine ⟨fun i ↦ ∑ j : Fin n, C (v.equivFun.symm (Pi.single j 1) i) * X j,
        fun y ↦ funext fun i ↦ ?_⟩
      have hy : y = ∑ j : Fin n, y j • Pi.single j 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        eval_sum, eval_mul, eval_C, eval_X, mul_comm]
    rcases hep with ⟨p, hp⟩
    rw [show (fun y : Fin n → ℝ ↦ v.equivFun.symm y) = fun y i ↦ eval y (p i) from funext hp]
    exact hA.preimage_eval p
  have hcomp₁ : (A.indicator (fun _ ↦ (1 : ℝ)) ∘ v.equivFun.symm) =
      (v.equivFun '' A).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    have hm : v.equivFun.symm y ∈ A ↔ y ∈ v.equivFun '' A :=
      ⟨fun hy ↦ ⟨_, hy, v.equivFun.apply_symm_apply y⟩, fun ⟨_, hz, he⟩ ↦ he ▸ by simpa using hz⟩
    by_cases hy : y ∈ v.equivFun '' A
    · rw [Function.comp_apply, Set.indicator_of_mem (hm.mpr hy), Set.indicator_of_mem hy]
    · rw [Function.comp_apply, Set.indicator_of_notMem (mt hm.mp hy), Set.indicator_of_notMem hy]
  have hcomp₂ : (A.indicator (fun _ ↦ (1 : ℝ)) ∘ (permBasis v σ).equivFun.symm) =
      fun y ↦ (v.equivFun '' A).indicator (fun _ ↦ (1 : ℝ)) (y ∘ σ.symm) := by
    ext y; rw [Function.comp_apply, permBasis_equivFun_symm]; exact congrFun hcomp₁ (y ∘ σ.symm)
  rw [integralWrt_def, integralWrt_def, hcomp₁, hcomp₂]
  exact stdIntegral_perm_indicator_of_isSemialgebraic (v.equivFun '' A) hB σ.symm

/-- For every semialgebraic set `A ⊆ Fin n → ℝ` and every ordered linear basis `v` of `ℝ^n`, the
iterated Schanuel integral `integralWrt v (1_A)` equals `schanuelEulerChar A`. -/
theorem integralWrt_indicator_eq_schanuelEulerChar {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    integralWrt v (A.indicator (fun _ ↦ (1 : ℝ))) = schanuelEulerChar A :=
  integralWrt_eq_eulerCharFun_of_isIntegrable (isIntegrable_indicator_of_isSemialgebraic hA) v

/-- For every semialgebraic set `A ⊆ Fin n → ℝ` and any two ordered linear bases `v, w` of `ℝ^n`,
`integralWrt v (1_A) = integralWrt w (1_A)`. -/
theorem integralWrt_indicator_eq {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) (v w : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    integralWrt v (A.indicator (fun _ ↦ (1 : ℝ))) =
      integralWrt w (A.indicator (fun _ ↦ (1 : ℝ))) :=
  (isIntegrable_indicator_of_isSemialgebraic hA).2 v w

end MainTheorem

end Papers.arxiv_2607_07180
