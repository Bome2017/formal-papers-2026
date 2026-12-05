module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.TransferAndParseval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Topology.Defs.Basic

import PaperLib.Analysis.Matrix.RealSpectralSplitting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.List.OfFn
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice

/-!
# Boundary Margin, Spectral Grouping, Uniform Transfer Bound, and Algebraic CRT Splitting

This module formalizes the spectral boundary margin `b_∂(A)` (`\eqref{eq:boundary-margin}`),
the near-circle simple-root separation lemma, the uniform groupwise transfer bound `β₀`, and the
algebraic Chinese Remainder Theorem (CRT) decomposition with uniform remainder-matrix operator-norm
bounds from Section 4-B and Appendix G of
Peregudin and Dinh (`arXiv:2610.02187v1`).

## Main declarations

- `leaveOneRootProd`, `polyBoundaryMargin`, `boundaryMargin`: unit-circle leave-one-root product
  and spectral boundary margin `b_∂(A)`, including sorted-distance and quadratic-product identities.
- `spectralGap`, `sep_near_circle_roots_of_polyBoundaryMargin`,
  `rootMultiplicity_eq_one_of_near_circle`: gap parameter `θ` and simplicity/separation of roots
  within `θ` of the unit circle.
- `exists_uniform_transfer_bound`: uniform transfer bound `‖φ_q(z)‖₂ ≤ β₀ |q(z)|` on `|z| = 1`
  for monic polynomials of bounded degree and root modulus separated from the unit circle.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`), Section 4-B
(`\eqref{eq:boundary-margin}`) and Appendix G.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Leave-One-Root Product and Spectral Boundary Margin -/

section BoundaryMargin

/-- Product of distances from `z` to all roots in `R` except a closest root (equal to `1` when
`R` is empty or has one root). -/
def leaveOneRootProd (R : Multiset ℂ) (z : ℂ) : ℝ :=
  if hR : R.toFinset.Nonempty then
    R.toFinset.sup' hR (fun r ↦ ((R.erase r).map (fun μ ↦ ‖z - μ‖)).prod)
  else 1

lemma leaveOneRootProd_def (R : Multiset ℂ) (z : ℂ) :
    leaveOneRootProd R z =
      if hR : R.toFinset.Nonempty then
        R.toFinset.sup' hR (fun r ↦ ((R.erase r).map (fun μ ↦ ‖z - μ‖)).prod)
      else 1 := by rfl

@[simp] lemma leaveOneRootProd_zero (z : ℂ) : leaveOneRootProd 0 z = 1 := by
  simp [leaveOneRootProd_def]

private lemma multiset_prod_dist_nonneg (S : Multiset ℂ) (z : ℂ) :
    0 ≤ (S.map (fun μ ↦ ‖z - μ‖)).prod :=
  Multiset.prod_nonneg fun x hx ↦ by
    obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_nonneg _

lemma leaveOneRootProd_nonneg (R : Multiset ℂ) (z : ℂ) : 0 ≤ leaveOneRootProd R z := by
  rw [leaveOneRootProd_def]
  split_ifs with hR
  · obtain ⟨r, hr⟩ := hR
    exact (multiset_prod_dist_nonneg (R.erase r) z).trans
      (Finset.le_sup' (fun s ↦ ((R.erase s).map (fun μ ↦ ‖z - μ‖)).prod) hr)
  · exact zero_le_one

lemma leaveOneRootProd_card_le_one {R : Multiset ℂ} (hR : R.card ≤ 1) (z : ℂ) :
    leaveOneRootProd R z = 1 := by
  rw [leaveOneRootProd_def]
  split_ifs with hne
  · obtain ⟨r₀, hr₀⟩ := hne
    have hcard_erase : ∀ r ∈ R.toFinset, (R.erase r).card = 0 := fun r hr ↦ by
      rw [Multiset.card_erase_of_mem (Multiset.mem_toFinset.mp hr)]
      exact Nat.sub_eq_zero_of_le hR
    have hconst : ∀ r ∈ R.toFinset, ((R.erase r).map (fun μ ↦ ‖z - μ‖)).prod = 1 :=
      fun r hr ↦ by
        rw [Multiset.card_eq_zero.mp (hcard_erase r hr), Multiset.map_zero, Multiset.prod_zero]
    refine le_antisymm (Finset.sup'_le _ _ fun r hr ↦ (hconst r hr).le) ?_
    exact (hconst r₀ hr₀).symm.trans_le
      (Finset.le_sup' (fun s ↦ ((R.erase s).map (fun μ ↦ ‖z - μ‖)).prod) hr₀)
  · rfl

lemma prod_erase_le_leaveOneRootProd {R : Multiset ℂ} {r : ℂ} (hr : r ∈ R) (z : ℂ) :
    ((R.erase r).map (fun μ ↦ ‖z - μ‖)).prod ≤ leaveOneRootProd R z := by
  have hmem : r ∈ R.toFinset := Multiset.mem_toFinset.mpr hr
  have hne : R.toFinset.Nonempty := ⟨r, hmem⟩
  simp only [leaveOneRootProd_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun s ↦ ((R.erase s).map (fun μ ↦ ‖z - μ‖)).prod) hmem

private lemma multiset_map_erase_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) {R : Multiset α} {r : α} (hr : r ∈ R) :
    (R.erase r).map f = (R.map f).erase (f r) := by
  have h1 : f r ::ₘ (R.erase r).map f = R.map f := by
    rw [← Multiset.map_cons, Multiset.cons_erase hr]
  have h2 : f r ::ₘ (R.map f).erase (f r) = R.map f :=
    Multiset.cons_erase (Multiset.mem_map_of_mem f hr)
  exact (Multiset.cons_inj_right (f r)).mp (h1.trans h2.symm)

private lemma prod_erase_le_of_dist_le {R : Multiset ℂ} {r₀ r : ℂ} (hr₀ : r₀ ∈ R) (hr : r ∈ R)
    (z : ℂ) (hle : ‖z - r₀‖ ≤ ‖z - r‖) :
    ((R.erase r).map (fun μ ↦ ‖z - μ‖)).prod ≤ ((R.erase r₀).map (fun μ ↦ ‖z - μ‖)).prod := by
  classical
  let f : ℂ → ℝ := fun μ ↦ ‖z - μ‖
  change ((R.erase r).map f).prod ≤ ((R.erase r₀).map f).prod
  by_cases heq : f r₀ = f r
  · have h1 : f r₀ ::ₘ (R.erase r₀).map f = R.map f := by
      rw [← Multiset.map_cons, Multiset.cons_erase hr₀]
    have h2 : f r ::ₘ (R.erase r).map f = R.map f := by
      rw [← Multiset.map_cons, Multiset.cons_erase hr]
    rw [← heq] at h2
    exact (congrArg Multiset.prod ((Multiset.cons_inj_right (f r₀)).mp (h2.trans h1.symm))).le
  · have hmem : f r₀ ∈ (R.erase r).map f := by
      rw [multiset_map_erase_eq f hr]
      exact (Multiset.mem_erase_of_ne heq).mpr (Multiset.mem_map_of_mem f hr₀)
    let S : Multiset ℝ := ((R.erase r).map f).erase (f r₀)
    have hS : (R.erase r).map f = f r₀ ::ₘ S := (Multiset.cons_erase hmem).symm
    have hS0 : (R.erase r₀).map f = f r ::ₘ S := by
      have h1 : f r₀ ::ₘ (R.erase r₀).map f = R.map f := by
        rw [← Multiset.map_cons, Multiset.cons_erase hr₀]
      have h2 : f r ::ₘ (R.erase r).map f = R.map f := by
        rw [← Multiset.map_cons, Multiset.cons_erase hr]
      rw [hS, Multiset.cons_swap] at h2
      exact (Multiset.cons_inj_right (f r₀)).mp (h1.trans h2.symm)
    rw [hS, hS0, Multiset.prod_cons, Multiset.prod_cons]
    have hS_nn : 0 ≤ S.prod := Multiset.prod_nonneg fun x hx ↦ by
      have hx' : x ∈ R.map f := by
        have hcons : x ∈ f r₀ ::ₘ S := Multiset.mem_cons_of_mem hx
        rw [← hS] at hcons
        obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hcons
        exact Multiset.mem_map_of_mem f (Multiset.mem_of_mem_erase hμ)
      obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hx'
      exact norm_nonneg _
    exact mul_le_mul_of_nonneg_right hle hS_nn

private lemma leaveOneRootProd_eq_of_min {R : Multiset ℂ} {r₀ : ℂ} (hr₀ : r₀ ∈ R) (z : ℂ)
    (hmin : ∀ r ∈ R, ‖z - r₀‖ ≤ ‖z - r‖) :
    leaveOneRootProd R z = ((R.erase r₀).map (fun μ ↦ ‖z - μ‖)).prod := by
  have hne : R.toFinset.Nonempty := ⟨r₀, Multiset.mem_toFinset.mpr hr₀⟩
  simp only [leaveOneRootProd_def, hne, ↓reduceDIte]
  refine le_antisymm (Finset.sup'_le _ _ fun r hr ↦ ?_) ?_
  · exact prod_erase_le_of_dist_le hr₀ (Multiset.mem_toFinset.mp hr) z
      (hmin r (Multiset.mem_toFinset.mp hr))
  · exact Finset.le_sup' (fun s ↦ ((R.erase s).map (fun μ ↦ ‖z - μ‖)).prod)
      (Multiset.mem_toFinset.mpr hr₀)

lemma exists_mem_leaveOneRootProd_eq {R : Multiset ℂ} (hR : R ≠ 0) (z : ℂ) :
    ∃ r ∈ R, ((R.erase r).map (fun μ ↦ ‖z - μ‖)).prod = leaveOneRootProd R z := by
  have hne : R.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    exact hR
  obtain ⟨r₀, hr₀, hmin⟩ := R.toFinset.exists_min_image (fun r ↦ ‖z - r‖) hne
  refine ⟨r₀, Multiset.mem_toFinset.mp hr₀, ?_⟩
  exact (leaveOneRootProd_eq_of_min (Multiset.mem_toFinset.mp hr₀) z
    fun r hr ↦ hmin r (Multiset.mem_toFinset.mpr hr)).symm

lemma leaveOneRootProd_eq_sSup {R : Multiset ℂ} (hR : R ≠ 0) (z : ℂ) :
    leaveOneRootProd R z =
      sSup {val : ℝ | ∃ r ∈ R, val = ((R.erase r).map (fun μ ↦ ‖z - μ‖)).prod} := by
  let S : Set ℝ := {val : ℝ | ∃ r ∈ R, val = ((R.erase r).map (fun μ ↦ ‖z - μ‖)).prod}
  obtain ⟨r₀, hr₀, hEq⟩ := exists_mem_leaveOneRootProd_eq hR z
  have hmem : leaveOneRootProd R z ∈ S := ⟨r₀, hr₀, hEq.symm⟩
  have hbdd : BddAbove S := ⟨leaveOneRootProd R z, by
    rintro val ⟨r, hr, rfl⟩
    exact prod_erase_le_leaveOneRootProd hr z⟩
  refine le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨_, hmem⟩ ?_)
  rintro val ⟨r, hr, rfl⟩
  exact prod_erase_le_leaveOneRootProd hr z

lemma leaveOneRootProd_eq_sort_tail_prod (R : Multiset ℂ) (z : ℂ) :
    leaveOneRootProd R z = ((R.map (fun μ ↦ ‖z - μ‖)).sort (· ≤ ·)).tail.prod := by
  by_cases hR : R = 0
  · subst hR; simp
  · let f : ℂ → ℝ := fun μ ↦ ‖z - μ‖
    let D : Multiset ℝ := R.map f
    let L : List ℝ := D.sort (· ≤ ·)
    have hD_ne : D ≠ 0 := by simpa [D] using hR
    have hL_coe : (L : Multiset ℝ) = D := Multiset.sort_eq D (· ≤ ·)
    have hL_ne : L ≠ [] := by
      intro h0
      have : D = 0 := by rw [← hL_coe, h0, Multiset.coe_nil]
      exact hD_ne this
    obtain ⟨d₀, t, hL_eq⟩ := List.exists_cons_of_ne_nil hL_ne
    have hpair : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort D (· ≤ ·)
    rw [hL_eq] at hpair
    have hd₀_min : ∀ x ∈ D, d₀ ≤ x := fun x hx ↦ by
      have hxL : x ∈ d₀ :: t := by
        rw [← hL_eq, ← Multiset.mem_coe, hL_coe]
        exact hx
      rcases List.mem_cons.mp hxL with rfl | hxt
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpair).1 x hxt
    have hd₀_mem : d₀ ∈ D := by
      rw [← hL_coe, hL_eq]
      exact Multiset.mem_coe.mpr List.mem_cons_self
    obtain ⟨r₀, hr₀, hr₀_eq⟩ := Multiset.mem_map.mp hd₀_mem
    have heq_min := leaveOneRootProd_eq_of_min hr₀ z fun r hr ↦ by
      change f r₀ ≤ f r
      rw [hr₀_eq]
      exact hd₀_min (f r) (Multiset.mem_map_of_mem f hr)
    have herase_eq : (R.erase r₀).map f = (t : Multiset ℝ) := by
      have h1 : f r₀ ::ₘ (R.erase r₀).map f = D := by
        rw [← Multiset.map_cons, Multiset.cons_erase hr₀]
      have h2 : d₀ ::ₘ (t : Multiset ℝ) = D := by
        rw [Multiset.cons_coe, ← hL_eq, hL_coe]
      rw [hr₀_eq] at h1
      exact (Multiset.cons_inj_right d₀).mp (h1.trans h2.symm)
    rw [heq_min, show (R.erase r₀).map (fun μ ↦ ‖z - μ‖) = (t : Multiset ℝ) from herase_eq,
      Multiset.prod_coe]
    have htail : L.tail = t := by rw [hL_eq, List.tail_cons]
    rw [← htail]

lemma leaveOneRootProd_eq_of_ordered {d : ℕ} (r : Fin d → ℂ) (z : ℂ)
    (hord : Monotone (fun i ↦ ‖z - r i‖)) :
    leaveOneRootProd (Multiset.ofList (List.ofFn r)) z =
      ((List.ofFn r).tail.map (fun μ ↦ ‖z - μ‖)).prod := by
  cases d with
  | zero => simp [List.ofFn_zero]
  | succ d' =>
    have hr₀ : r 0 ∈ Multiset.ofList (List.ofFn r) :=
      Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨0, rfl⟩)
    have hmin : ∀ s ∈ Multiset.ofList (List.ofFn r), ‖z - r 0‖ ≤ ‖z - s‖ := by
      intro s hs
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hs)
      exact hord (Fin.zero_le i)
    rw [leaveOneRootProd_eq_of_min hr₀ z hmin]
    have hcons : List.ofFn r = r 0 :: List.ofFn (fun j : Fin d' ↦ r j.succ) :=
      List.ofFn_succ
    have herase : (Multiset.ofList (List.ofFn r)).erase (r 0) =
        Multiset.ofList (List.ofFn (fun j : Fin d' ↦ r j.succ)) := by
      rw [hcons, ← Multiset.cons_coe, Multiset.erase_cons_head]
    rw [herase, hcons, List.tail_cons, Multiset.map_coe, Multiset.prod_coe]

lemma continuous_leaveOneRootProd (R : Multiset ℂ) : Continuous (leaveOneRootProd R) := by
  have hprod : ∀ S : Multiset ℂ, Continuous (fun z : ℂ ↦ (S.map (fun μ ↦ ‖z - μ‖)).prod) := by
    intro S
    induction S using Multiset.induction with
    | empty => simp [continuous_const]
    | cons a S ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (continuous_id.sub continuous_const).norm.mul ih
  rw [funext (leaveOneRootProd_def R)]
  split_ifs with hR
  · have hfn : (fun z : ℂ ↦ R.toFinset.sup' hR fun r ↦ ((R.erase r).map (fun μ ↦ ‖z - μ‖)).prod) =
        R.toFinset.sup' hR (fun r z ↦ ((R.erase r).map (fun μ ↦ ‖z - μ‖)).prod) := by
      ext z; simp [Finset.sup'_apply]
    rw [hfn]
    exact Continuous.finset_sup' hR fun r _ ↦ hprod (R.erase r)
  · exact continuous_const

lemma leaveOneRootProd_pair (μ₁ μ₂ z : ℂ) :
    leaveOneRootProd ({μ₁, μ₂} : Multiset ℂ) z = max ‖z - μ₁‖ ‖z - μ₂‖ := by
  classical
  have h1 : μ₁ ∈ ({μ₁, μ₂} : Multiset ℂ) := by simp
  have h2 : μ₂ ∈ ({μ₁, μ₂} : Multiset ℂ) := by simp
  have hp1 : (({μ₁, μ₂} : Multiset ℂ).erase μ₁).map (fun μ ↦ ‖z - μ‖) = {‖z - μ₂‖} := by
    rw [show ({μ₁, μ₂} : Multiset ℂ) = μ₁ ::ₘ {μ₂} from rfl, Multiset.erase_cons_head,
      Multiset.map_singleton]
  have hp2 : (({μ₁, μ₂} : Multiset ℂ).erase μ₂).map (fun μ ↦ ‖z - μ‖) = {‖z - μ₁‖} := by
    rw [show ({μ₁, μ₂} : Multiset ℂ) = μ₂ ::ₘ {μ₁} from Multiset.pair_comm μ₁ μ₂,
      Multiset.erase_cons_head, Multiset.map_singleton]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [leaveOneRootProd_def]
    split_ifs with hne
    · refine Finset.sup'_le _ _ fun r hr ↦ ?_
      rcases Multiset.mem_cons.mp (Multiset.mem_toFinset.mp hr) with rfl | hr2
      · rw [hp1, Multiset.prod_singleton]; exact le_max_right _ _
      · rw [Multiset.mem_singleton.mp hr2, hp2, Multiset.prod_singleton]; exact le_max_left _ _
    · exfalso; exact hne ⟨μ₁, Multiset.mem_toFinset.mpr h1⟩
  · have hle := prod_erase_le_leaveOneRootProd h2 z
    rwa [hp2, Multiset.prod_singleton] at hle
  · have hle := prod_erase_le_leaveOneRootProd h1 z
    rwa [hp1, Multiset.prod_singleton] at hle

lemma leaveOneRootProd_X_sub_C_mul_X_sub_C (μ₁ μ₂ z : ℂ) :
    leaveOneRootProd ((Polynomial.X - Polynomial.C μ₁) *
        (Polynomial.X - Polynomial.C μ₂)).roots z = max ‖z - μ₁‖ ‖z - μ₂‖ := by
  have hne1 : Polynomial.X - Polynomial.C μ₁ ≠ 0 := Polynomial.X_sub_C_ne_zero μ₁
  have hne2 : Polynomial.X - Polynomial.C μ₂ ≠ 0 := Polynomial.X_sub_C_ne_zero μ₂
  rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, show ({μ₁} : Multiset ℂ) + {μ₂} = {μ₁, μ₂} from rfl]
  exact leaveOneRootProd_pair μ₁ μ₂ z

/-- Spectral boundary margin of a complex polynomial `p`, defined as the infimum of
`leaveOneRootProd p.roots z` over the unit circle `{z : ℂ | ‖z‖ = 1}`. -/
def polyBoundaryMargin (p : Polynomial ℂ) : ℝ :=
  sInf (leaveOneRootProd p.roots '' {z : ℂ | ‖z‖ = 1})

lemma polyBoundaryMargin_def (p : Polynomial ℂ) :
    polyBoundaryMargin p = sInf (leaveOneRootProd p.roots '' {z : ℂ | ‖z‖ = 1}) := by rfl

lemma exists_unit_norm_polyBoundaryMargin_eq (p : Polynomial ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ polyBoundaryMargin p = leaveOneRootProd p.roots z := by
  have hsp : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hsp_eq : Metric.sphere (0 : ℂ) 1 = {z : ℂ | ‖z‖ = 1} := by
    ext z; simp
  rw [hsp_eq] at hsp
  have himg_cpct : IsCompact (leaveOneRootProd p.roots '' {z : ℂ | ‖z‖ = 1}) :=
    hsp.image (continuous_leaveOneRootProd p.roots)
  have himg_ne : (leaveOneRootProd p.roots '' {z : ℂ | ‖z‖ = 1}).Nonempty :=
    ⟨leaveOneRootProd p.roots 1, 1, by simp, rfl⟩
  obtain ⟨z, hz, hz_eq⟩ := himg_cpct.sInf_mem himg_ne
  exact ⟨z, hz, hz_eq.symm⟩

lemma polyBoundaryMargin_nonneg (p : Polynomial ℂ) : 0 ≤ polyBoundaryMargin p := by
  obtain ⟨z, _, hz_eq⟩ := exists_unit_norm_polyBoundaryMargin_eq p
  rw [hz_eq]
  exact leaveOneRootProd_nonneg p.roots z

lemma polyBoundaryMargin_le (p : Polynomial ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    polyBoundaryMargin p ≤ leaveOneRootProd p.roots z := by
  have hsp : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hsp_eq : Metric.sphere (0 : ℂ) 1 = {w : ℂ | ‖w‖ = 1} := by
    ext w; simp
  rw [hsp_eq] at hsp
  have hbdd : BddBelow (leaveOneRootProd p.roots '' {w : ℂ | ‖w‖ = 1}) :=
    (hsp.image (continuous_leaveOneRootProd p.roots)).bddBelow
  exact csInf_le hbdd ⟨z, hz, rfl⟩

lemma polyBoundaryMargin_eq_one_of_natDegree_le_one {p : Polynomial ℂ} (hp : p.natDegree ≤ 1) :
    polyBoundaryMargin p = 1 := by
  obtain ⟨z, _, hz_eq⟩ := exists_unit_norm_polyBoundaryMargin_eq p
  rw [hz_eq]
  exact leaveOneRootProd_card_le_one (p.card_roots'.trans hp) z

/-- Boundary margin `b_∂(A)` of a real square matrix (`\eqref{eq:boundary-margin}`), defined as
`polyBoundaryMargin ((minpoly ℝ A).map (algebraMap ℝ ℂ))`. -/
def boundaryMargin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  polyBoundaryMargin ((minpoly ℝ A).map (algebraMap ℝ ℂ))

lemma boundaryMargin_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    boundaryMargin A = polyBoundaryMargin ((minpoly ℝ A).map (algebraMap ℝ ℂ)) := by rfl

lemma boundaryMargin_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ boundaryMargin A :=
  polyBoundaryMargin_nonneg _

lemma boundaryMargin_eq_one_of_natDegree_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdeg : (minpoly ℝ A).natDegree = 1) : boundaryMargin A = 1 := by
  rw [boundaryMargin_def]
  refine polyBoundaryMargin_eq_one_of_natDegree_le_one ?_
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdeg]

end BoundaryMargin

/-! ### 2. Spectral Grouping Separation Lemma -/

section SpectralGrouping

/-- Near-circle spectral grouping gap `θ = (1 / 4) * min 1 (b₀ / (1 + M)^(n - 2))`. -/
def spectralGap (n : ℕ) (M b₀ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * min 1 (b₀ / (1 + M) ^ (n - 2))

lemma spectralGap_def (n : ℕ) (M b₀ : ℝ) :
    spectralGap n M b₀ = (1 / 4 : ℝ) * min 1 (b₀ / (1 + M) ^ (n - 2)) := by rfl

lemma spectralGap_pos (n : ℕ) {M b₀ : ℝ} (hM : 0 ≤ M) (hb₀ : 0 < b₀) :
    0 < spectralGap n M b₀ := by
  have hbase : 0 < 1 + M := by linarith
  have hpow : 0 < (1 + M) ^ (n - 2) := pow_pos hbase _
  rw [spectralGap_def]
  positivity

lemma spectralGap_le_quarter (n : ℕ) (M b₀ : ℝ) : spectralGap n M b₀ ≤ 1 / 4 := by
  rw [spectralGap_def]
  have := min_le_left (1 : ℝ) (b₀ / (1 + M) ^ (n - 2))
  linarith

private lemma four_mul_spectralGap_mul_pow_le (n : ℕ) {M b₀ : ℝ} (hM : 0 ≤ M) :
    4 * spectralGap n M b₀ * (1 + M) ^ (n - 2) ≤ b₀ := by
  have hbase : 0 < 1 + M := by linarith
  have hpow : 0 < (1 + M) ^ (n - 2) := pow_pos hbase _
  rw [spectralGap_def]
  calc 4 * ((1 / 4 : ℝ) * min 1 (b₀ / (1 + M) ^ (n - 2))) * (1 + M) ^ (n - 2)
      = min 1 (b₀ / (1 + M) ^ (n - 2)) * (1 + M) ^ (n - 2) := by ring
    _ ≤ (b₀ / (1 + M) ^ (n - 2)) * (1 + M) ^ (n - 2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hpow.le
    _ = b₀ := div_mul_cancel₀ b₀ hpow.ne'

private lemma multiset_prod_dist_le_pow {T : Multiset ℂ} {z : ℂ} (hz : ‖z‖ = 1) {M : ℝ}
    (hM : 0 ≤ M) (hT : ∀ w ∈ T, ‖w‖ ≤ M) :
    (T.map (fun w ↦ ‖z - w‖)).prod ≤ (1 + M) ^ T.card := by
  induction T using Multiset.induction with
  | empty => simp
  | cons a T ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha : ‖z - a‖ ≤ 1 + M :=
      (norm_sub_le z a).trans (by rw [hz]; linarith [hT a (Multiset.mem_cons_self a T)])
    have ih' := ih fun w hw ↦ hT w (Multiset.mem_cons_of_mem hw)
    exact mul_le_mul ha ih' (multiset_prod_dist_nonneg T z) (by linarith)

/-- Separation lemma for near-circle roots (`main.tex` line 91): if `p` is monic of degree
`2 ≤ p.natDegree ≤ n` with all roots in `‖μ‖ ≤ M` and `b₀ ≤ polyBoundaryMargin p`, then any root
`μ` with `|‖μ‖ - 1| ≤ θ` (`θ = spectralGap n M b₀`) is separated by at least `2 * θ` from every
other root `ν ∈ p.roots.erase μ`. -/
theorem sep_near_circle_roots_of_polyBoundaryMargin {n : ℕ} {M b₀ : ℝ} (hM : 0 ≤ M)
    (hb₀ : 0 < b₀) {p : Polynomial ℂ} (_hp : p.Monic) (hd2 : 2 ≤ p.natDegree)
    (hdn : p.natDegree ≤ n) (hroots : ∀ μ ∈ p.roots, ‖μ‖ ≤ M) (hb : b₀ ≤ polyBoundaryMargin p)
    {μ : ℂ} (hμ : μ ∈ p.roots) (hnear : |‖μ‖ - 1| ≤ spectralGap n M b₀)
    {ν : ℂ} (hν : ν ∈ p.roots.erase μ) :
    2 * spectralGap n M b₀ ≤ ‖μ - ν‖ := by
  by_contra hlt
  push Not at hlt
  set θ := spectralGap n M b₀
  have hθ_pos : 0 < θ := spectralGap_pos n hM hb₀
  have hθ_le : θ ≤ 1 / 4 := spectralGap_le_quarter n M b₀
  have hμ_ge : 3 / 4 ≤ ‖μ‖ := by
    have := (abs_le.mp hnear).1
    linarith
  have hμ_pos : 0 < ‖μ‖ := by linarith
  let z : ℂ := μ / (‖μ‖ : ℂ)
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hμ_pos.le, div_self hμ_pos.ne']
  have hz_μ : ‖z - μ‖ ≤ θ := by
    have hdiff : z - μ = z * (((1 - ‖μ‖ : ℝ) : ℂ)) := by
      dsimp only [z]
      have hμc : (‖μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
      field_simp [hμc]
      simp [Complex.ofReal_sub]
    rw [hdiff, norm_mul, hz_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact hnear
  have hz_ν : ‖z - ν‖ < 3 * θ := by
    have htri : ‖z - ν‖ ≤ ‖z - μ‖ + ‖μ - ν‖ := by
      simpa using norm_add_le (z - μ) (μ - ν)
    linarith
  have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hM1 : 1 ≤ 1 + M := by linarith
  have hpow_le : (1 + M) ^ (p.natDegree - 2) ≤ (1 + M) ^ (n - 2) :=
    pow_le_pow_right₀ hM1 (Nat.sub_le_sub_right hdn 2)
  have hpow_pos : 0 < (1 + M) ^ (p.natDegree - 2) := pow_pos (by linarith) _
  have hlt_b0 : 3 * θ * (1 + M) ^ (p.natDegree - 2) < b₀ := by
    have h1 : 3 * θ * (1 + M) ^ (p.natDegree - 2) < 4 * θ * (1 + M) ^ (p.natDegree - 2) := by
      nlinarith
    have h2 : 4 * θ * (1 + M) ^ (p.natDegree - 2) ≤ 4 * θ * (1 + M) ^ (n - 2) :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact h1.trans_le (h2.trans (four_mul_spectralGap_mul_pow_le n hM))
  have hprod_lt : ∀ r ∈ p.roots, ((p.roots.erase r).map (fun w ↦ ‖z - w‖)).prod < b₀ := by
    intro r hr
    by_cases hrμ : r = μ
    · subst hrμ
      let T : Multiset ℂ := (p.roots.erase r).erase ν
      have hT_cons : ν ::ₘ T = p.roots.erase r := Multiset.cons_erase hν
      have hT_card : T.card = p.natDegree - 2 := by
        rw [Multiset.card_erase_of_mem hν, Multiset.card_erase_of_mem hr, hcard]
        simp [Nat.pred_eq_sub_one]; omega
      have hT_bd : (T.map (fun w ↦ ‖z - w‖)).prod ≤ (1 + M) ^ (p.natDegree - 2) :=
        hT_card ▸ multiset_prod_dist_le_pow hz_norm hM
          fun w hw ↦ hroots w (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hw))
      rw [← hT_cons, Multiset.map_cons, Multiset.prod_cons]
      calc ‖z - ν‖ * (T.map (fun w ↦ ‖z - w‖)).prod
          ≤ ‖z - ν‖ * (1 + M) ^ (p.natDegree - 2) :=
            mul_le_mul_of_nonneg_left hT_bd (norm_nonneg _)
        _ < 3 * θ * (1 + M) ^ (p.natDegree - 2) := mul_lt_mul_of_pos_right hz_ν hpow_pos
        _ < b₀ := hlt_b0
    · have hμ_mem : μ ∈ p.roots.erase r := (Multiset.mem_erase_of_ne (Ne.symm hrμ)).mpr hμ
      let T : Multiset ℂ := (p.roots.erase r).erase μ
      have hT_cons : μ ::ₘ T = p.roots.erase r := Multiset.cons_erase hμ_mem
      have hT_card : T.card = p.natDegree - 2 := by
        rw [Multiset.card_erase_of_mem hμ_mem, Multiset.card_erase_of_mem hr, hcard]
        simp [Nat.pred_eq_sub_one]; omega
      have hT_bd : (T.map (fun w ↦ ‖z - w‖)).prod ≤ (1 + M) ^ (p.natDegree - 2) :=
        hT_card ▸ multiset_prod_dist_le_pow hz_norm hM
          fun w hw ↦ hroots w (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hw))
      rw [← hT_cons, Multiset.map_cons, Multiset.prod_cons]
      calc ‖z - μ‖ * (T.map (fun w ↦ ‖z - w‖)).prod
          ≤ θ * (1 + M) ^ (p.natDegree - 2) :=
            mul_le_mul hz_μ hT_bd (multiset_prod_dist_nonneg T z) hθ_pos.le
        _ < 3 * θ * (1 + M) ^ (p.natDegree - 2) := by nlinarith
        _ < b₀ := hlt_b0
  have hne : p.roots ≠ 0 := by
    intro h0
    have := congrArg Multiset.card h0
    rw [hcard, Multiset.card_zero] at this
    omega
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := exists_mem_leaveOneRootProd_eq hne z
  have hmargin_lt : leaveOneRootProd p.roots z < b₀ := by
    rw [← hr₀_eq]
    exact hprod_lt r₀ hr₀
  exact (not_le_of_gt hmargin_lt) (hb.trans (polyBoundaryMargin_le p hz_norm))

/-- Any root `μ` within `spectralGap n M b₀` of the unit circle is simple in `p`. -/
theorem rootMultiplicity_eq_one_of_near_circle {n : ℕ} {M b₀ : ℝ} (hM : 0 ≤ M)
    (hb₀ : 0 < b₀) {p : Polynomial ℂ} (hp : p.Monic) (hd2 : 2 ≤ p.natDegree)
    (hdn : p.natDegree ≤ n) (hroots : ∀ μ ∈ p.roots, ‖μ‖ ≤ M) (hb : b₀ ≤ polyBoundaryMargin p)
    {μ : ℂ} (hμ : μ ∈ p.roots) (hnear : |‖μ‖ - 1| ≤ spectralGap n M b₀) :
    p.rootMultiplicity μ = 1 := by
  have hcnt_pos : 1 ≤ Multiset.count μ p.roots := Multiset.count_pos.mpr hμ
  rw [Polynomial.count_roots p] at hcnt_pos
  by_contra hne1
  have h2 : 2 ≤ Multiset.count μ p.roots := by
    rw [Polynomial.count_roots p]; omega
  have hμ_erase : μ ∈ p.roots.erase μ := by
    rw [← Multiset.count_pos, Multiset.count_erase_self]
    omega
  have hsep := sep_near_circle_roots_of_polyBoundaryMargin hM hb₀ hp hd2 hdn hroots hb hμ hnear
    hμ_erase
  rw [sub_self, norm_zero] at hsep
  linarith [spectralGap_pos n hM hb₀]

end SpectralGrouping

/-! ### 3. Uniform Groupwise Transfer Bound `β₀` -/

section UniformTransferBound

private lemma coeff_prod_X_sub_C_norm_le_multiset (S : Multiset ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ μ ∈ S, ‖μ‖ ≤ M) (j : ℕ) :
    ‖(S.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod.coeff j‖ ≤
      (S.card.choose j : ℝ) * M ^ (S.card - j) := by
  induction S using Multiset.induction generalizing j with
  | empty => cases j <;> simp [Polynomial.coeff_one]
  | cons a S ih =>
    have ha : ‖a‖ ≤ M := hS a (Multiset.mem_cons_self a S)
    have hS' : ∀ μ ∈ S, ‖μ‖ ≤ M := fun μ hμ ↦ hS μ (Multiset.mem_cons_of_mem hμ)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, sub_mul]
    cases j with
    | zero =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
        zero_sub, norm_neg, norm_mul, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        pow_succ']
      exact mul_le_mul ha (by simpa using ih hS' 0) (norm_nonneg _) hM
    | succ m =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      refine ((norm_sub_le _ _).trans_eq (by rw [norm_mul])).trans
        ((add_le_add (ih hS' m) (mul_le_mul ha (ih hS' (m + 1)) (norm_nonneg _) hM)).trans_eq ?_)
      by_cases hm : m + 1 ≤ S.card
      · rw [show S.card + 1 - (m + 1) = S.card - m by omega,
          show S.card - m = S.card - (m + 1) + 1 by omega, pow_succ',
          Nat.choose_succ_succ, Nat.cast_add]
        ring
      · have hch0 : S.card.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)
        rw [hch0, show S.card - m = 0 by omega, show S.card + 1 - (m + 1) = 0 by omega,
          Nat.choose_succ_succ, hch0, add_zero]
        simp

private lemma eval_prod_X_sub_C_norm_ge (S : Multiset ℂ) {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ μ ∈ S, δ ≤ ‖z - μ‖) :
    δ ^ S.card ≤ ‖(S.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod.eval z‖ := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hS a (Multiset.mem_cons_self a S))
      (ih fun μ hμ ↦ hS μ (Multiset.mem_cons_of_mem hμ)) (pow_nonneg hδ _) (norm_nonneg _)

/-- Uniform groupwise transfer bound `β₀` (`main.tex` line 93): for fixed degree cap `n`, root
modulus bound `M ≥ 0`, and unit-circle gap `θ > 0`, there exists `β₀ ≥ 1` such that every monic
polynomial `q` of degree `1 ≤ q.natDegree ≤ n` whose roots satisfy `‖μ‖ ≤ M` and `|‖μ‖ - 1| > θ`
obeys `‖φ_q(z)‖₂ ≤ β₀ |q(z)|` on `|z| = 1`. -/
theorem exists_uniform_transfer_bound (n : ℕ) {M θ : ℝ} (hM : 0 ≤ M) (hθ : 0 < θ) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ (q : Polynomial ℂ), q.Monic → 1 ≤ q.natDegree → q.natDegree ≤ n →
      (∀ μ : ℂ, q.IsRoot μ → ‖μ‖ ≤ M ∧ θ < |‖μ‖ - 1|) →
      ∀ z : ℂ, ‖z‖ = 1 → l2VecNormC (phiVec q z) ≤ β₀ * ‖q.eval z‖ := by
  let δ : ℝ := min 1 θ
  have hδ_pos : 0 < δ := lt_min one_pos hθ
  have hδ_le1 : δ ≤ 1 := min_le_left 1 θ
  have hδ_leθ : δ ≤ θ := min_le_right 1 θ
  let B : ℝ := (n : ℝ) * (1 + M) ^ n
  let β₀ : ℝ := max 1 (B / δ ^ n)
  refine ⟨β₀, le_max_left 1 _, fun q hq hd1 hdn hroots z hz ↦ ?_⟩
  have hsplits : q.Splits := IsAlgClosed.splits q
  have hq_prod : q = (q.roots.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod :=
    hsplits.eq_prod_roots_of_monic hq
  have hcard : q.roots.card = q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hroots_mem : ∀ μ ∈ q.roots, ‖μ‖ ≤ M ∧ θ < |‖μ‖ - 1| := fun μ hμ ↦
    hroots μ ((Polynomial.mem_roots hq.ne_zero).mp hμ)
  have hdist_ge : ∀ μ ∈ q.roots, δ ≤ ‖z - μ‖ := fun μ hμ ↦ by
    have hsep := (hroots_mem μ hμ).2
    have htri : |‖μ‖ - 1| ≤ ‖z - μ‖ := by
      rw [← hz, abs_sub_comm]
      exact abs_norm_sub_norm_le z μ
    linarith
  have heval_ge : δ ^ n ≤ ‖q.eval z‖ := by
    have h1 : δ ^ q.roots.card ≤ ‖q.eval z‖ := by
      conv_rhs => rw [hq_prod]
      exact eval_prod_X_sub_C_norm_ge q.roots hδ_pos.le hdist_ge
    have h2 : δ ^ n ≤ δ ^ q.natDegree := pow_le_pow_of_le_one hδ_pos.le hδ_le1 hdn
    rw [hcard] at h1
    exact h2.trans h1
  have hsum_coeff : ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖ ≤ (1 + M) ^ n := by
    calc ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖
        ≤ ∑ j ∈ Finset.range (q.natDegree + 1),
            (q.natDegree.choose j : ℝ) * M ^ (q.natDegree - j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← hcard]
          conv_lhs => rw [hq_prod]
          exact coeff_prod_X_sub_C_norm_le_multiset q.roots hM (fun μ hμ ↦ (hroots_mem μ hμ).1) j
      _ = (1 + M) ^ q.natDegree := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
      _ ≤ (1 + M) ^ n := pow_le_pow_right₀ (by linarith) hdn
  have hphi_entry : ∀ k : Fin q.natDegree, ‖phiVec q z k‖ ≤ (1 + M) ^ n := fun k ↦ by
    rw [phiVec_apply, phiCoeff_def]
    calc ‖∑ j ∈ Finset.Ico (k.1 + 1) (q.natDegree + 1), q.coeff j * z ^ (j - 1 - k.1)‖
        ≤ ∑ j ∈ Finset.Ico (k.1 + 1) (q.natDegree + 1), ‖q.coeff j * z ^ (j - 1 - k.1)‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ Finset.Ico (k.1 + 1) (q.natDegree + 1), ‖q.coeff j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_pow, hz, one_pow, mul_one]
      _ ≤ ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ norm_nonneg _)
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      _ ≤ (1 + M) ^ n := hsum_coeff
  have hphi_norm : l2VecNormC (phiVec q z) ≤ B := by
    have hM1 : (0 : ℝ) ≤ (1 + M) ^ n := pow_nonneg (by linarith) n
    have hsq : l2VecNormC (phiVec q z) ^ 2 ≤ B ^ 2 := by
      rw [l2VecNormC_sq]
      calc ∑ k : Fin q.natDegree, ‖phiVec q z k‖ ^ 2
          ≤ ∑ _k : Fin q.natDegree, ((1 + M) ^ n) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hphi_entry k) 2
        _ = (q.natDegree : ℝ) * ((1 + M) ^ n) ^ 2 := by simp
        _ ≤ ((n : ℝ) ^ 2) * ((1 + M) ^ n) ^ 2 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hd1.trans hdn)
            have hdnR : (q.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
            have hq_le_sq : (q.natDegree : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right hq_le_sq (sq_nonneg _)
        _ = B ^ 2 := by dsimp only [B]; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hδn_pos : 0 < δ ^ n := pow_pos hδ_pos n
  calc l2VecNormC (phiVec q z)
      ≤ B := hphi_norm
    _ = (B / δ ^ n) * δ ^ n := (div_mul_cancel₀ B hδn_pos.ne').symm
    _ ≤ β₀ * ‖q.eval z‖ :=
        mul_le_mul (le_max_right 1 _) heval_ge hδn_pos.le (by positivity)

end UniformTransferBound

end Papers.arxiv_2610_02187
