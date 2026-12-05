/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lotz, Abhiram Natarajan,
   "Khovanskii's Bezout-type Theorem for Pfaffian Functions: A Self-Contained Proof, and
   Applications", arXiv:2607.29267, https://arxiv.org/abs/2607.29267. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2607_29267.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.RegularValue.Level
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Continuum

/-!
# Connected-Component Reduction to a Regular Critical-Point System

This module formalizes Steps 1–4 of the proof of Theorem 1.2 (Section 5 of `arXiv:2607.29267`):
given a smooth nonnegative function `f : ℝⁿ → ℝ` (`n ≥ 1`) and `N` points lying in pairwise
distinct connected components of `Z = {x | f x = 0}`, we construct parameters `R > 0`, `ε > 0`,
and `c : Fin n → ℝ` such that the perturbed critical-point system (eq. 5.1) has at least `N`
distinct regular solutions.

All results are proved under standard Lean axioms.
-/

public section

open Set Function
open scoped Manifold ContDiff Topology

namespace Papers.arxiv_2607_29267

/-! ### Perturbed Function and Critical-Point System -/

/-- Euclidean norm squared `‖x‖₂² = ∑ j, (x j)²`. -/
def euclidSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (x j) ^ 2

@[simp]
theorem euclidSq_apply {n : ℕ} (x : Fin n → ℝ) :
    euclidSq x = ∑ j : Fin n, (x j) ^ 2 := by
  rfl

/-- The perturbed function `F_ε(x) = f(x) + ε * (‖x‖₂² - R²)`. -/
def perturbedSumSq {n : ℕ} (f : (Fin n → ℝ) → ℝ) (R ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  f x + ε * (euclidSq x - R ^ 2)

@[simp]
theorem perturbedSumSq_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (R ε : ℝ) (x : Fin n → ℝ) :
    perturbedSumSq f R ε x = f x + ε * (euclidSq x - R ^ 2) := by
  rfl

/-- The `n`-equation critical-point system (eq. 5.1): equation `0` is `F_ε(x) = 0`, and for
`j ≥ 1`, equation `j` is `∂F_ε/∂xⱼ(x) - c j * ∂F_ε/∂x₀(x) = 0`. -/
noncomputable def critSystem {n : ℕ} (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (R ε : ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦
    if j.1 = 0 then perturbedSumSq f R ε x
    else partialDeriv (perturbedSumSq f R ε) j x -
      c j * partialDeriv (perturbedSumSq f R ε) ⟨0, hn⟩ x

@[simp]
theorem critSystem_zero {n : ℕ} (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (R ε : ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) :
    critSystem hn f R ε c x ⟨0, hn⟩ = perturbedSumSq f R ε x := by
  simp [critSystem]

@[simp]
theorem critSystem_of_pos {n : ℕ} (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (R ε : ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) {j : Fin n} (hj : 0 < j.1) :
    critSystem hn f R ε c x j =
      partialDeriv (perturbedSumSq f R ε) j x -
        c j * partialDeriv (perturbedSumSq f R ε) ⟨0, hn⟩ x := by
  have hj0 : j.1 ≠ 0 := Nat.ne_of_gt hj
  simp [critSystem, hj0]

/-! ### Smoothness, Calculus, and Linear-Algebra Helpers -/

private lemma euclidSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ euclidSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma contDiff_euclidSq {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (euclidSq (n := n)) := by
  refine ContDiff.sum fun j _ ↦ ?_
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.pow 2

private lemma hasFDerivAt_euclidSq {n : ℕ} (x : Fin n → ℝ) :
    HasFDerivAt (euclidSq (n := n))
      (∑ j : Fin n,
        (2 * x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
  change HasFDerivAt (fun z : Fin n → ℝ ↦ ∑ j : Fin n, (z j) ^ 2) _ x
  refine HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ ?_
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt (x := x)
  have hmul : HasFDerivAt (fun z : Fin n → ℝ ↦ z j * z j) _ x := hp.mul hp
  have hfun : (fun z : Fin n → ℝ ↦ z j * z j) = fun z ↦ (z j) ^ 2 := by
    funext z; exact (sq (z j)).symm
  rw [hfun] at hmul
  convert hmul using 1
  ext v
  simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private lemma fderiv_euclidSq_self {n : ℕ} (x : Fin n → ℝ) :
    fderiv ℝ euclidSq x x = 2 * euclidSq x := by
  rw [(hasFDerivAt_euclidSq x).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, euclidSq_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_le_of_euclidSq_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : Fin n → ℝ}
    (hx : euclidSq x ≤ R ^ 2) : ‖x‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  intro j
  have hsq : (x j) ^ 2 ≤ R ^ 2 := by
    refine le_trans ?_ hx
    exact Finset.single_le_sum (f := fun k ↦ (x k) ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (x j), abs_nonneg (x j)]

private lemma contDiff_perturbedSumSq {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (R ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (perturbedSumSq f R ε) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ f x + ε * (euclidSq x - R ^ 2))
  exact hf.add (contDiff_const.mul (contDiff_euclidSq.sub contDiff_const))

private lemma contDiff_partialDeriv {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv g j) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fderiv ℝ g p.1 p.2) :=
    hg.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)
  have hcomp := hfd.comp (contDiff_id.prodMk (contDiff_const (c := Pi.single j (1 : ℝ))))
  have hfun : partialDeriv g j =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fderiv ℝ g p.1 p.2) ∘
        fun x ↦ (x, Pi.single j (1 : ℝ)) := by
    funext x
    exact partialDeriv_def g j x
  rw [hfun]
  exact hcomp

private lemma fderiv_mul_vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {x : E} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hbx : b x = 0) :
    fderiv ℝ (fun z ↦ a z * b z) x = a x • fderiv ℝ b x := by
  have hmul := ha.hasFDerivAt.mul hb.hasFDerivAt
  change fderiv ℝ (a * b) x = a x • fderiv ℝ b x
  rw [hmul.fderiv, hbx, zero_smul, add_zero]

private lemma linearFunctional_proportional_of_ker_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L₁ L₂ : E →ₗ[ℝ] ℝ} (hL₁ : L₁ ≠ 0) (hker : LinearMap.ker L₁ ≤ LinearMap.ker L₂) :
    ∃ μ : ℝ, ∀ v : E, L₂ v = μ * L₁ v := by
  have hex : ∃ v₀ : E, L₁ v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hL₁ (LinearMap.ext h)
  obtain ⟨v₀, hv₀⟩ := hex
  refine ⟨L₂ v₀ / L₁ v₀, fun v ↦ ?_⟩
  have hmem : v - (L₁ v / L₁ v₀) • v₀ ∈ LinearMap.ker L₁ := by
    simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    field_simp [hv₀]
    ring
  have hmem₂ : L₂ (v - (L₁ v / L₁ v₀) • v₀) = 0 := hker hmem
  simp only [map_sub, map_smul, smul_eq_mul] at hmem₂
  have hEq : L₂ v = L₁ v / L₁ v₀ * L₂ v₀ := sub_eq_zero.mp hmem₂
  rw [hEq]
  ring

private lemma isOpen_not_compact_univ {n : ℕ} (hn : 0 < n) :
    ¬ IsCompact (Set.univ : Set (Fin n → ℝ)) := by
  intro hcpt
  obtain ⟨C, hC⟩ := hcpt.isBounded.subset_closedBall (0 : Fin n → ℝ)
  let v : Fin n → ℝ := (|C| + 1) • Pi.single ⟨0, hn⟩ (1 : ℝ)
  have hv : v ∈ Metric.closedBall (0 : Fin n → ℝ) C := hC (Set.mem_univ v)
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hge : |C| + 1 ≤ ‖v‖ := by
    have h0 := norm_le_pi_norm v ⟨0, hn⟩
    have hv0 : v ⟨0, hn⟩ = |C| + 1 := by simp [v]
    rw [hv0, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h0
    exact h0
  linarith [le_abs_self C]

/-! ### Step 1: Separating Components Inside a Compact Set -/

private lemma step1_separate_components {n N : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (p : Fin N → Fin n → ℝ) (hpZ : ∀ i, f (p i) = 0)
    (hp_dist : ∀ i j, i ≠ j →
      connectedComponentIn {x | f x = 0} (p i) ≠ connectedComponentIn {x | f x = 0} (p j)) :
    ∃ (R ε₀ : ℝ), 0 < R ∧ 0 < ε₀ ∧
      (∀ i, euclidSq (p i) < R ^ 2) ∧
      (∀ ε ∈ Set.Ioo 0 ε₀, ∀ i j, i ≠ j →
        Disjoint
          (connectedComponentIn {x | perturbedSumSq f R ε x ≤ 0} (p i))
          (connectedComponentIn {x | perturbedSumSq f R ε x ≤ 0} (p j))) := by
  let R : ℝ := 1 + ∑ i : Fin N, Real.sqrt (euclidSq (p i))
  have hR_pos : 0 < R := by
    have hsum : 0 ≤ ∑ i : Fin N, Real.sqrt (euclidSq (p i)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    linarith
  have hp_lt : ∀ i : Fin N, euclidSq (p i) < R ^ 2 := by
    intro i
    have hle : Real.sqrt (euclidSq (p i)) ≤ ∑ k : Fin N, Real.sqrt (euclidSq (p k)) :=
      Finset.single_le_sum (f := fun k ↦ Real.sqrt (euclidSq (p k)))
        (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ i)
    have hlt : Real.sqrt (euclidSq (p i)) < R := by linarith
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt
    rw [Real.mul_self_sqrt (euclidSq_nonneg (p i)), ← sq] at hsq
    exact hsq
  let D : ℝ → Set (Fin n → ℝ) := fun ε ↦ {x | perturbedSumSq f R ε x ≤ 0}
  have hD_ball : ∀ {ε : ℝ}, 0 < ε → D ε ⊆ {x | euclidSq x ≤ R ^ 2} := by
    intro ε hε x hx
    simp only [D, mem_ofPred_eq, perturbedSumSq_apply] at hx ⊢
    have hfx : 0 ≤ f x := hf_nonneg x
    nlinarith
  have hD_cpt : ∀ {ε : ℝ}, 0 < ε → IsCompact (D ε) := by
    intro ε hε
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_le (contDiff_perturbedSumSq hf R ε).continuous continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := R)).subset fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_euclidSq_le hR_pos.le (hD_ball hε hx)
  have hD_mono : ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ → D ε₁ ⊆ D ε₂ := by
    intro ε₁ ε₂ hε₁ hle x hx
    have hball : euclidSq x ≤ R ^ 2 := hD_ball hε₁ hx
    simp only [D, mem_ofPred_eq, perturbedSumSq_apply] at hx ⊢
    nlinarith
  have hp_mem_D : ∀ {ε : ℝ}, 0 < ε → ∀ i : Fin N, p i ∈ D ε := by
    intro ε hε i
    simp only [D, mem_ofPred_eq, perturbedSumSq_apply, hpZ i, zero_add]
    have := hp_lt i
    nlinarith
  have hD_inter : ⋂ l : ℕ, D (1 / (l + 1 : ℝ)) ⊆ {x | f x = 0} := by
    intro x hx
    rw [mem_iInter] at hx
    have hx0 : x ∈ D (1 / (0 + 1 : ℝ)) := by simpa using hx 0
    have hball : euclidSq x ≤ R ^ 2 := hD_ball (by positivity : (0 : ℝ) < 1 / (0 + 1 : ℝ)) hx0
    have hle0 : f x ≤ 0 := by
      by_contra hpos
      push Not at hpos
      obtain ⟨l, hl⟩ := exists_nat_gt (R ^ 2 / f x)
      have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have hxl := hx l
      simp only [D, mem_ofPred_eq, perturbedSumSq_apply] at hxl
      have h1 : f x * ((l : ℝ) + 1) ≤ R ^ 2 - euclidSq x := by
        have hmul := mul_le_mul_of_nonneg_right hxl hl_pos.le
        have hcancel : 1 / ((l : ℝ) + 1) * (euclidSq x - R ^ 2) * ((l : ℝ) + 1) =
            euclidSq x - R ^ 2 := by
          field_simp [hl_pos.ne']
        linarith
      have h2 : R ^ 2 < (l : ℝ) * f x := (div_lt_iff₀ hpos).mp hl
      have h3 : 0 ≤ euclidSq x := euclidSq_nonneg x
      nlinarith
    exact le_antisymm hle0 (hf_nonneg x)
  let K : Fin N → ℝ → Set (Fin n → ℝ) := fun i ε ↦ connectedComponentIn (D ε) (p i)
  have hK_mono : ∀ (i : Fin N) {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ → K i ε₁ ⊆ K i ε₂ := by
    intro i ε₁ ε₂ hε₁ hle
    exact connectedComponentIn_mono (p i) (hD_mono hε₁ hle)
  have hA_sub : ∀ i : Fin N,
      (⋂ l : ℕ, K i (1 / (l + 1 : ℝ))) ⊆ connectedComponentIn {x | f x = 0} (p i) := by
    intro i
    let t : ℕ → Set (Fin n → ℝ) := fun l ↦ K i (1 / (l + 1 : ℝ))
    have ht_anti : Antitone t := by
      intro l₁ l₂ hle
      refine hK_mono i (by positivity) ?_
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
    have ht_dir : Directed (· ⊇ ·) t := fun l₁ l₂ ↦
      ⟨max l₁ l₂, ht_anti (le_max_left _ _), ht_anti (le_max_right _ _)⟩
    have ht_ne : ∀ l : ℕ, (t l).Nonempty := fun l ↦
      ⟨p i, mem_connectedComponentIn (hp_mem_D (by positivity) i)⟩
    have ht_cpt : ∀ l : ℕ, IsCompact (t l) := fun l ↦
      (hD_cpt (by positivity)).connectedComponentIn (p i)
    have ht_pre : ∀ l : ℕ, IsPreconnected (t l) := fun _ ↦ isPreconnected_connectedComponentIn
    have hA_conn : IsConnected (⋂ l : ℕ, t l) :=
      TauCeti.isConnected_iInter_of_directed ht_dir ht_ne ht_cpt ht_pre
    have hp_mem_A : p i ∈ ⋂ l : ℕ, t l :=
      mem_iInter.mpr fun l ↦ mem_connectedComponentIn (hp_mem_D (by positivity) i)
    have hA_sub_Z : (⋂ l : ℕ, t l) ⊆ {x | f x = 0} :=
      (iInter_mono fun l ↦ connectedComponentIn_subset _ _).trans hD_inter
    exact hA_conn.isPreconnected.subset_connectedComponentIn hp_mem_A hA_sub_Z
  have hex_sep : ∀ i j : Fin N, i ≠ j → ∃ l : ℕ, p j ∉ K i (1 / (l + 1 : ℝ)) := by
    intro i j hij
    have hpj_not : p j ∉ ⋂ l : ℕ, K i (1 / (l + 1 : ℝ)) := by
      intro hmem
      have hcc : p j ∈ connectedComponentIn {x | f x = 0} (p i) := hA_sub i hmem
      exact hp_dist i j hij (connectedComponentIn_eq hcc)
    simpa only [mem_iInter, not_forall] using hpj_not
  classical
  let lpair : Fin N × Fin N → ℕ := fun ij ↦
    if h : ij.1 ≠ ij.2 then (hex_sep ij.1 ij.2 h).choose else 0
  let L : ℕ := Finset.univ.sup lpair
  let ε₀ : ℝ := 1 / (L + 1 : ℝ)
  refine ⟨R, ε₀, hR_pos, by positivity, hp_lt, ?_⟩
  intro ε hε i j hij
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hcomp_eq : K i ε = K j ε := by
    have h1 : K i ε = connectedComponentIn (D ε) z := connectedComponentIn_eq hzi
    have h2 : K j ε = connectedComponentIn (D ε) z := connectedComponentIn_eq hzj
    exact h1.trans h2.symm
  have hpj_in : p j ∈ K i ε := by
    rw [hcomp_eq]
    exact mem_connectedComponentIn (hp_mem_D hε.1 j)
  have hl_le : lpair (i, j) ≤ L := Finset.le_sup (f := lpair) (Finset.mem_univ (i, j))
  have hε_le : ε ≤ 1 / ((lpair (i, j) : ℝ) + 1) := by
    refine le_trans hε.2.le ?_
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hl_le 1)
  have hpj_in' : p j ∈ K i (1 / ((lpair (i, j) : ℝ) + 1)) := hK_mono i hε.1 hε_le hpj_in
  have hspec : p j ∉ K i (1 / ((hex_sep i j hij).choose + 1 : ℝ)) := (hex_sep i j hij).choose_spec
  have hlp : lpair (i, j) = (hex_sep i j hij).choose := by simp [lpair, hij]
  rw [hlp] at hpj_in'
  exact hspec hpj_in'

/-! ### Step 2: Regular Hypersurface `X_ε` and Disjoint Components `Γ_i` -/

private lemma step2_regular_hypersurface {n N : ℕ} (hn : 0 < n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {R ε₀ : ℝ} (hR : 0 < R) (hε₀ : 0 < ε₀)
    {p : Fin N → Fin n → ℝ} (hpZ : ∀ i, f (p i) = 0) (hp_lt : ∀ i, euclidSq (p i) < R ^ 2)
    (hdisj : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ i j, i ≠ j →
      Disjoint
        (connectedComponentIn {x | perturbedSumSq f R ε x ≤ 0} (p i))
        (connectedComponentIn {x | perturbedSumSq f R ε x ≤ 0} (p j))) :
    ∃ (ε : ℝ) (q : Fin N → Fin n → ℝ),
      0 < ε ∧
      TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (perturbedSumSq f R ε) 0 ∧
      (∀ i, perturbedSumSq f R ε (q i) = 0) ∧
      (∀ i, IsCompact (connectedComponentIn {x | perturbedSumSq f R ε x = 0} (q i))) ∧
      (∀ i j, i ≠ j →
        Disjoint
          (connectedComponentIn {x | perturbedSumSq f R ε x = 0} (q i))
          (connectedComponentIn {x | perturbedSumSq f R ε x = 0} (q j))) := by
  let BR : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨{x | euclidSq x < R ^ 2}, isOpen_lt contDiff_euclidSq.continuous continuous_const⟩
  let g : (Fin n → ℝ) → ℝ := fun x ↦ f x / (R ^ 2 - euclidSq x)
  let G : BR → ℝ := fun x ↦ g x.1
  have hg_cdAt : ∀ x : BR, ContDiffAt ℝ (∞ : ℕ∞ω) g x.1 := by
    intro x
    have hden : R ^ 2 - euclidSq x.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt x.2)
    have hf' : ContDiffAt ℝ (∞ : ℕ∞ω) f x.1 :=
      (hf.contDiffAt).of_le (by simp)
    have hsq' : ContDiffAt ℝ (∞ : ℕ∞ω) (fun z : Fin n → ℝ ↦ R ^ 2 - euclidSq z) x.1 :=
      ((contDiff_const.sub contDiff_euclidSq).contDiffAt).of_le (by simp)
    exact hf'.div hsq' hden
  have hG_cmd : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) G := by
    intro x
    have hg_m : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) g x.1 :=
      (hg_cdAt x).contMDiffAt
    exact hg_m.comp x (contMDiff_subtype_val (U := BR) x)
  have hdense : Dense {y : ℝ | TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) G y} :=
    hG_cmd.dense_isRegularValue (by simp)
  obtain ⟨ε, hε_Ioo, hε_reg⟩ := hdense.inter_open_nonempty (Set.Ioo 0 ε₀) isOpen_Ioo
    ⟨ε₀ / 2, by linarith, by linarith⟩
  let Fε : (Fin n → ℝ) → ℝ := perturbedSumSq f R ε
  have hFε_cd : ContDiff ℝ (⊤ : ℕ∞) Fε := contDiff_perturbedSumSq hf R ε
  have hreg_Fε : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) Fε 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro x hx
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
    have hfx_nonneg : 0 ≤ f x := hf_nonneg x
    have hle : euclidSq x ≤ R ^ 2 := by
      simp only [Fε, perturbedSumSq_apply] at hx
      nlinarith [hε_Ioo.1]
    have hne : fderiv ℝ Fε x ≠ 0 := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · let xB : BR := ⟨x, hlt⟩
        have hGx : G xB = ε := by
          have hden : R ^ 2 - euclidSq x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
          simp only [G, g, xB]
          rw [div_eq_iff hden]
          simp only [Fε, perturbedSumSq_apply] at hx
          linarith
        have hreg_xB : TauCeti.IsRegularPoint 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) G xB :=
          hε_reg.isRegularPoint hGx
        have hg_mdiff : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) g x :=
          ((hg_cdAt xB).contMDiffAt).mdifferentiableAt (by simp)
        have hval_mdiff : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
            (Subtype.val : BR → (Fin n → ℝ)) xB :=
          (contMDiff_subtype_val (U := BR) (n := (∞ : ℕ∞ω)) xB).mdifferentiableAt (by simp)
        have hg_surj : Function.Surjective (fderiv ℝ g x) := by
          rw [← TauCeti.isRegularPoint_iff_surjective_fderiv, TauCeti.isRegularPoint_iff]
          have hcomp := mfderiv_comp xB hg_mdiff hval_mdiff
          have hsurjG : Function.Surjective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) G xB) :=
            TauCeti.isRegularPoint_iff.mp hreg_xB
          change Function.Surjective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (g ∘ Subtype.val) xB) at hsurjG
          rw [hcomp] at hsurjG
          exact Function.Surjective.of_comp hsurjG
        have hg_ne : fderiv ℝ g x ≠ 0 := by
          intro h0
          obtain ⟨v, hv⟩ := hg_surj 1
          rw [h0] at hv
          simp at hv
        have heq_nhds : Fε =ᶠ[𝓝 x] fun z ↦ (R ^ 2 - euclidSq z) * (g z - ε) := by
          filter_upwards [BR.isOpen.mem_nhds hlt] with z hz
          have hden : R ^ 2 - euclidSq z ≠ 0 := sub_ne_zero.mpr (ne_of_gt hz)
          simp only [Fε, perturbedSumSq_apply, g]
          field_simp [hden]
          ring
        have hda : DifferentiableAt ℝ (fun z : Fin n → ℝ ↦ R ^ 2 - euclidSq z) x :=
          (contDiff_const.sub contDiff_euclidSq).differentiable (by simp) x
        have hdb : DifferentiableAt ℝ (fun z : Fin n → ℝ ↦ g z - ε) x :=
          ((hg_cdAt xB).differentiableAt (by simp)).sub (differentiableAt_const ε)
        have hfd : fderiv ℝ Fε x = (R ^ 2 - euclidSq x) • fderiv ℝ g x := by
          rw [heq_nhds.fderiv_eq, fderiv_mul_vanish hda hdb (sub_eq_zero.mpr hGx)]
          congr 1
          exact fderiv_sub_const ε
        rw [hfd]
        exact smul_ne_zero (sub_ne_zero.mpr (ne_of_gt hlt)) hg_ne
      · have hfx0 : f x = 0 := by
          simp only [Fε, perturbedSumSq_apply, heq, sub_self, mul_zero, add_zero] at hx
          exact hx
        have hmin : IsLocalMin f x :=
          Filter.Eventually.of_forall fun y ↦ by rw [hfx0]; exact hf_nonneg y
        have hfdf : fderiv ℝ f x = 0 := hmin.fderiv_eq_zero
        have hfdF : HasFDerivAt Fε
            (fderiv ℝ f x + ε • fderiv ℝ euclidSq x) x := by
          have hf1 := (hf.differentiable (by simp) x).hasFDerivAt
          have hsq1 := (contDiff_euclidSq.differentiable (by simp) x).hasFDerivAt
          have hsub1 := hsq1.sub_const (R ^ 2)
          have hmul1 := hsub1.const_mul ε
          exact hf1.add hmul1
        intro h0
        have hval := congr_arg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L x) (hfdF.fderiv.symm.trans h0)
        simp only [smul_apply, hfdf, zero_apply, zero_add, smul_eq_mul,
          fderiv_euclidSq_self, heq] at hval
        have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
        nlinarith [hε_Ioo.1, hR2]
    change Function.Surjective (fderiv ℝ Fε x).toLinearMap
    exact (LinearMap.surjective_iff_ne_zero).mpr fun h ↦
      hne (ContinuousLinearMap.ext (LinearMap.congr_fun h))
  let Dε : Set (Fin n → ℝ) := {x | Fε x ≤ 0}
  let Xε : Set (Fin n → ℝ) := {x | Fε x = 0}
  have hDε_cpt : IsCompact Dε := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le hFε_cd.continuous continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := R)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine norm_le_of_euclidSq_le hR.le ?_
    simp only [Dε, Fε, mem_ofPred_eq, perturbedSumSq_apply] at hx
    nlinarith [hf_nonneg x, hε_Ioo.1]
  have hXε_sub : Xε ⊆ Dε := fun x hx ↦ le_of_eq hx
  have hXε_cpt : IsCompact Xε :=
    hDε_cpt.of_isClosed_subset (isClosed_eq hFε_cd.continuous continuous_const) hXε_sub
  have hfront : ∀ i : Fin N, ∃ x ∈ connectedComponentIn Dε (p i), Fε x = 0 := by
    intro i
    let Ki : Set (Fin n → ℝ) := connectedComponentIn Dε (p i)
    have hp_mem : p i ∈ Dε := by
      simp only [Dε, Fε, mem_ofPred_eq, perturbedSumSq_apply, hpZ i, zero_add]
      nlinarith [hε_Ioo.1, hp_lt i]
    have hKi_ne : Ki.Nonempty := ⟨p i, mem_connectedComponentIn hp_mem⟩
    have hKi_cpt : IsCompact Ki := hDε_cpt.connectedComponentIn (p i)
    have hKi_closed : IsClosed Ki := hKi_cpt.isClosed
    have hfr_ne : (frontier Ki).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hopen : IsOpen Ki := by
        rw [← interior_eq_iff_isOpen]
        refine subset_antisymm interior_subset fun x hx ↦ ?_
        by_contra hnot
        have hmem_fr : x ∈ frontier Ki := ⟨subset_closure hx, hnot⟩
        rw [hempty] at hmem_fr
        exact hmem_fr
      have huniv : Ki = Set.univ := IsClopen.eq_univ ⟨hKi_closed, hopen⟩ hKi_ne
      rw [huniv] at hKi_cpt
      exact isOpen_not_compact_univ hn hKi_cpt
    obtain ⟨x, hx_fr⟩ := hfr_ne
    have hx_Ki : x ∈ Ki := by
      have := hx_fr.1
      rwa [hKi_closed.closure_eq] at this
    have hx_le : Fε x ≤ 0 := connectedComponentIn_subset Dε (p i) hx_Ki
    refine ⟨x, hx_Ki, le_antisymm hx_le ?_⟩
    by_contra hlt
    push Not at hlt
    have hopen_lt : IsOpen {z | Fε z < 0} := isOpen_lt hFε_cd.continuous continuous_const
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_lt x hlt
    have hball_sub_D : Metric.ball x r ⊆ Dε := fun z hz ↦
      le_of_lt (show Fε z < 0 from hr_sub hz)
    have hball_conn : IsPreconnected (Metric.ball x r) := (convex_ball x r).isPreconnected
    have hball_sub_Ki : Metric.ball x r ⊆ Ki := by
      have h1 : Metric.ball x r ⊆ connectedComponentIn Dε x :=
        hball_conn.subset_connectedComponentIn (Metric.mem_ball_self hr_pos) hball_sub_D
      rwa [← connectedComponentIn_eq hx_Ki] at h1
    have hx_int : x ∈ interior Ki :=
      mem_interior.mpr ⟨Metric.ball x r, hball_sub_Ki, Metric.isOpen_ball,
        Metric.mem_ball_self hr_pos⟩
    exact hx_fr.2 hx_int
  classical
  let q : Fin N → Fin n → ℝ := fun i ↦ (hfront i).choose
  have hq_Ki : ∀ i, q i ∈ connectedComponentIn Dε (p i) := fun i ↦ (hfront i).choose_spec.1
  have hq_X : ∀ i, Fε (q i) = 0 := fun i ↦ (hfront i).choose_spec.2
  have hΓ_sub_K : ∀ i, connectedComponentIn Xε (q i) ⊆ connectedComponentIn Dε (p i) := by
    intro i
    calc connectedComponentIn Xε (q i)
        ⊆ connectedComponentIn Dε (q i) := connectedComponentIn_mono (q i) hXε_sub
      _ = connectedComponentIn Dε (p i) := (connectedComponentIn_eq (hq_Ki i)).symm
  refine ⟨ε, q, hε_Ioo.1, hreg_Fε, hq_X,
    fun i ↦ hXε_cpt.connectedComponentIn (q i), fun i j hij ↦ ?_⟩
  exact (hdisj ε hε_Ioo i j hij).mono (hΓ_sub_K i) (hΓ_sub_K j)

/-! ### Step 3 & Step 4: Main Reduction Theorem -/

private lemma mfderiv_eq_zero_of_isLocalMin {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M] [IsManifold 𝓘(ℝ, Fin d → ℝ) 1 M]
    {g : M → ℝ} {x : M} (hg : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) g x)
    (hmin : IsLocalMin g x) :
    mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) g x = 0 := by
  let I := 𝓘(ℝ, Fin d → ℝ)
  have he_tgt : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hcont_symm : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
    continuousAt_extChartAt_symm x
  have hsymm_eq : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hmin_chart : IsLocalMin (g ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have h1 : IsLocalMin g ((extChartAt I x).symm (extChartAt I x x)) := by rwa [hsymm_eq]
    exact h1.comp_continuous hcont_symm
  have hfd0 : fderiv ℝ (g ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 :=
    hmin_chart.fderiv_eq_zero
  have hdiff : DifferentiableAt ℝ (g ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have hmd : DifferentiableWithinAt ℝ (g ∘ (extChartAt I x).symm) Set.univ
        (extChartAt I x x) := by
      simpa [I, DifferentiableWithinAtProp, extChartAt, chartAt_self_eq,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hg.2
    exact hmd.differentiableAt Filter.univ_mem
  have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x) (y := x)
    (mem_extChartAt_source x) hdiff
  change mfderiv I 𝓘(ℝ) g x = 0
  ext v
  rw [hmf, hfd0]
  rfl

/-- Steps 1–4 of Section 5: for any smooth nonnegative function `f : ℝⁿ → ℝ` (`n ≥ 1`) with zero
set `Z = {x | f x = 0}` and any `N` points `p : Fin N → Z` lying in pairwise distinct connected
components of `Z`, there exist `R > 0`, `ε > 0`, and `c : Fin n → ℝ` such that
`critSystem hn f R ε c = 0` has at least `N` distinct regular solutions. -/
theorem exists_critSystem_regularSolutions_ge {n N : ℕ} (hn : 0 < n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (p : Fin N → Fin n → ℝ) (hpZ : ∀ i, f (p i) = 0)
    (hp_dist : ∀ i j, i ≠ j →
      connectedComponentIn {x | f x = 0} (p i) ≠ connectedComponentIn {x | f x = 0} (p j)) :
    ∃ (R ε : ℝ) (c : Fin n → ℝ) (S : Finset (Fin n → ℝ)),
      0 < R ∧ 0 < ε ∧ S.card = N ∧
        (S : Set (Fin n → ℝ)) ⊆ regularSolutions (critSystem hn f R ε c) 0 := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨1, 1, 0, ∅, one_pos, one_pos, rfl, by simp⟩
  obtain ⟨R, ε₀, hR, hε₀, hp_lt, hdisj⟩ :=
    step1_separate_components hf hf_nonneg p hpZ hp_dist
  obtain ⟨ε, q, hε, hreg_Fε, hq_X, hΓ_cpt, hΓ_disj⟩ :=
    step2_regular_hypersurface hn hf hf_nonneg hR hε₀ hpZ hp_lt hdisj
  let Fε : (Fin n → ℝ) → ℝ := perturbedSumSq f R ε
  have hFε_cd : ContDiff ℝ (⊤ : ℕ∞) Fε := contDiff_perturbedSumSq hf R ε
  -- Case `n = 1`: every point of `X_ε` is already a regular solution of `critSystem`.
  by_cases hn1 : n = 1
  · let c : Fin n → ℝ := 0
    have hq_reg : ∀ i : Fin N, q i ∈ regularSolutions (critSystem hn f R ε c) 0 := by
      intro i
      rw [mem_regularSolutions, isRegularSolution_iff]
      have hcs_eq : critSystem hn f R ε c = fun x _ ↦ Fε x := by
        funext x j
        have hj0 : j.1 = 0 := by omega
        simp [critSystem, hj0, Fε]
      constructor
      · rw [hcs_eq]
        funext j
        exact hq_X i
      · rw [hcs_eq]
        have hF_surj : Function.Surjective (fderiv ℝ Fε (q i)) :=
          TauCeti.isRegularPoint_iff_surjective_fderiv.mp (hreg_Fε.isRegularPoint (hq_X i))
        let L : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
        have hcomp : HasFDerivAt (fun x : Fin n → ℝ ↦ fun _ : Fin n ↦ Fε x)
            (L.comp (fderiv ℝ Fε (q i))) (q i) :=
          L.hasFDerivAt.comp (q i) (hFε_cd.differentiable (by simp) (q i)).hasFDerivAt
        rw [hcomp.fderiv]
        intro w
        obtain ⟨v, hv⟩ := hF_surj (w ⟨0, hn⟩)
        refine ⟨v, ?_⟩
        funext j
        have hj : j = ⟨0, hn⟩ := Fin.ext (by omega)
        rw [hj]
        simpa [L] using hv
    have hq_inj : Function.Injective q := by
      intro i j hij
      by_contra hne
      have hmem : q i ∈ connectedComponentIn {x | Fε x = 0} (q i) :=
        mem_connectedComponentIn (hq_X i)
      have hmem' : q i ∈ connectedComponentIn {x | Fε x = 0} (q j) := by
        rw [hij]
        exact mem_connectedComponentIn (hq_X j)
      exact Set.disjoint_left.mp (hΓ_disj i j hne) hmem hmem'
    let S : Finset (Fin n → ℝ) := Finset.univ.image q
    refine ⟨R, ε, c, S, hR, hε, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
    · intro x hx
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hq_reg i
  -- Case `n ≥ 2`: use the smooth `(n - 1)`-manifold structure on `X_ε` and Sard's theorem.
  have hn2 : 2 ≤ n := by omega
  let M := {x : Fin n → ℝ // Fε x = 0}
  have hFε_cmd : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) Fε :=
    contMDiff_iff_contDiff.mpr (hFε_cd.of_le (by simp))
  have hFε_C1 : ∀ x : Fin n → ℝ, Fε x = 0 →
      ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 1 Fε x :=
    fun x _ ↦ (hFε_cmd x).of_le (by simp)
  have hFε_Cinf : ∀ x : Fin n → ℝ, Fε x = 0 →
      ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) Fε x :=
    fun x _ ↦ hFε_cmd x
  have hdim : Module.finrank ℝ (Fin n → ℝ) - Module.finrank ℝ ℝ = n - 1 := by
    simp
  let _ : ChartedSpace (Fin (n - 1) → ℝ) M :=
    TauCeti.regularLevelChartedSpace (I := 𝓘(ℝ, Fin n → ℝ)) (f := Fε) (c := 0) (n := n - 1)
      hFε_C1 hreg_Fε hdim
  have _ : IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) (∞ : ℕ∞ω) M :=
    TauCeti.isManifold_regularLevel (I := 𝓘(ℝ, Fin n → ℝ)) (f := Fε) (c := 0) (n := n - 1)
      (m := (∞ : ℕ∞ω)) (by simp) hFε_Cinf hreg_Fε hdim
  have _ : IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) 1 M :=
    IsManifold.of_le (m := (1 : ℕ∞ω)) (n := (∞ : ℕ∞ω)) (by simp)
  have hcoe_cmd : ContMDiff 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) (∞ : ℕ∞ω)
      (Subtype.val : M → (Fin n → ℝ)) :=
    (TauCeti.isSmoothEmbedding_coe_regularLevel (I := 𝓘(ℝ, Fin n → ℝ)) (f := Fε) (c := 0)
      (n := n - 1) (m := (∞ : ℕ∞ω)) (by simp) hFε_Cinf hreg_Fε hdim).contMDiff
  -- Step 3: construct `ψ : X_ε ∩ V → ℝ^{n-1}` and pick a regular value `c'`.
  let j₀ : Fin n := ⟨0, hn⟩
  have hpd_cd : ∀ j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (partialDeriv Fε j) :=
    fun j ↦ contDiff_partialDeriv hFε_cd j
  let V : Set (Fin n → ℝ) := {x | partialDeriv Fε j₀ x ≠ 0}
  have hV_open : IsOpen V := isOpen_ne_fun (hpd_cd j₀).continuous continuous_const
  let XV : TopologicalSpace.Opens M := ⟨Subtype.val ⁻¹' V, hV_open.preimage continuous_subtype_val⟩
  let ψ_ext : (Fin n → ℝ) → (Fin (n - 1) → ℝ) :=
    fun x k ↦ partialDeriv Fε ⟨k.1 + 1, by omega⟩ x / partialDeriv Fε j₀ x
  let ψ : XV → (Fin (n - 1) → ℝ) := fun x ↦ ψ_ext x.1.1
  have hψ_ext_cdAt : ∀ x ∈ V, ContDiffAt ℝ (∞ : ℕ∞ω) ψ_ext x := by
    intro x hx
    refine contDiffAt_pi.mpr fun k ↦ ?_
    have hnum : ContDiffAt ℝ (∞ : ℕ∞ω) (partialDeriv Fε ⟨k.1 + 1, by omega⟩) x :=
      ((hpd_cd ⟨k.1 + 1, by omega⟩).contDiffAt).of_le (by simp)
    have hden : ContDiffAt ℝ (∞ : ℕ∞ω) (partialDeriv Fε j₀) x :=
      ((hpd_cd j₀).contDiffAt).of_le (by simp)
    exact hnum.div hden hx
  have hψ_cmd : ContMDiff 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) (∞ : ℕ∞ω) ψ := by
    intro x
    have h1 : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) (∞ : ℕ∞ω) ψ_ext x.1.1 :=
      (hψ_ext_cdAt x.1.1 x.2).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) (∞ : ℕ∞ω)
        (Subtype.val : M → (Fin n → ℝ)) x.1 := hcoe_cmd x.1
    have h3 : ContMDiffAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) (∞ : ℕ∞ω)
        (Subtype.val : XV → M) x := contMDiff_subtype_val (U := XV) x
    exact (h1.comp x.1 h2).comp x h3
  have hψ_dense : Dense {y | TauCeti.IsRegularValue 𝓘(ℝ, Fin (n - 1) → ℝ)
      𝓘(ℝ, Fin (n - 1) → ℝ) ψ y} :=
    hψ_cmd.dense_isRegularValue (by simp)
  obtain ⟨c', hc'_reg⟩ := hψ_dense.nonempty
  let c : Fin n → ℝ := fun j ↦ if h : j.1 = 0 then 0 else c' ⟨j.1 - 1, by omega⟩
  -- Every solution of `critSystem hn f R ε c = 0` is regular.
  have hall_reg : ∀ x : Fin n → ℝ, critSystem hn f R ε c x = 0 →
      x ∈ regularSolutions (critSystem hn f R ε c) 0 := by
    intro x hx
    rw [mem_regularSolutions, isRegularSolution_iff]
    refine ⟨hx, ?_⟩
    have hxF : Fε x = 0 := by
      have h0 := congr_fun hx j₀
      simpa [critSystem, j₀, Fε] using h0
    have hxV : partialDeriv Fε j₀ x ≠ 0 := by
      intro h0
      have hgrad0 : gradientVec Fε x = 0 := by
        funext j
        by_cases hj : j.1 = 0
        · have : j = j₀ := Fin.ext hj
          simpa [gradientVec_apply, this] using h0
        · have hjx := congr_fun hx j
          simp only [critSystem, hj, ↓reduceIte, Pi.zero_apply] at hjx
          rw [h0, mul_zero, sub_zero] at hjx
          rw [gradientVec_apply]
          exact hjx
      have hfd0 : fderiv ℝ Fε x = 0 := by
        ext v
        rw [fderiv_apply_eq_dotProduct_gradientVec, hgrad0]
        simp
      have hsurj := TauCeti.isRegularPoint_iff_surjective_fderiv.mp (hreg_Fε.isRegularPoint hxF)
      obtain ⟨v, hv⟩ := hsurj 1
      rw [hfd0] at hv
      simp at hv
    let xM : M := ⟨x, hxF⟩
    let xV : XV := ⟨xM, hxV⟩
    have hψ_eq : ψ xV = c' := by
      funext k
      have hjk := congr_fun hx ⟨k.1 + 1, by omega⟩
      have hpos : 0 < (⟨k.1 + 1, by omega⟩ : Fin n).1 := Nat.succ_pos k.1
      rw [critSystem_of_pos hn f R ε c x hpos] at hjk
      have hck : c ⟨k.1 + 1, by omega⟩ = c' k := by
        simp [c]
      rw [hck] at hjk
      simp only [ψ, ψ_ext, xV, xM, Pi.zero_apply] at hjk ⊢
      rw [div_eq_iff hxV]
      linarith
    -- It suffices to show `fderiv ℝ (critSystem ...) x` is injective.
    change Function.Surjective (fderiv ℝ (critSystem hn f R ε c) x).toLinearMap
    rw [← LinearMap.injective_iff_surjective]
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hcs_diff : ∀ j : Fin n,
        DifferentiableAt ℝ (fun z ↦ critSystem hn f R ε c z j) x := by
      intro j
      by_cases hj : j.1 = 0
      · have hfun : (fun z ↦ critSystem hn f R ε c z j) = Fε := by
          funext z; simp [critSystem, hj, Fε]
        rw [hfun]
        exact hFε_cd.differentiable (by simp) x
      · have hfun : (fun z ↦ critSystem hn f R ε c z j) =
            fun z ↦ partialDeriv Fε j z - c j * partialDeriv Fε j₀ z := by
          funext z; simp [critSystem, hj, Fε, j₀]
        rw [hfun]
        exact ((hpd_cd j).differentiable (by simp) x).sub
          (((hpd_cd j₀).differentiable (by simp) x).const_mul (c j))
    have hcoord_fd : ∀ j : Fin n,
        fderiv ℝ (fun z ↦ critSystem hn f R ε c z j) x v = 0 := by
      intro j
      have hproj : HasFDerivAt (fun z ↦ critSystem hn f R ε c z j)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
            (fderiv ℝ (critSystem hn f R ε c) x)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp x
          (differentiableAt_pi.mpr hcs_diff).hasFDerivAt
      rw [hproj.fderiv]
      change (fderiv ℝ (critSystem hn f R ε c) x v) j = 0
      have hv' : fderiv ℝ (critSystem hn f R ε c) x v = 0 := hv
      rw [hv']
      rfl
    have hv_kerF : fderiv ℝ Fε x v = 0 := by
      have h0 := hcoord_fd j₀
      have hfun : (fun z ↦ critSystem hn f R ε c z j₀) = Fε := by
        funext z; simp [critSystem, j₀, Fε]
      rwa [hfun] at h0
    have hv_kerψ : fderiv ℝ ψ_ext x v = 0 := by
      have hψ_diff : ∀ k : Fin (n - 1), DifferentiableAt ℝ (fun z ↦ ψ_ext z k) x := by
        intro k
        exact (((hpd_cd ⟨k.1 + 1, by omega⟩).contDiffAt.div
          (hpd_cd j₀).contDiffAt hxV).differentiableAt (by simp))
      funext k
      have hproj : HasFDerivAt (fun z ↦ ψ_ext z k)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 1) ↦ ℝ) k).comp
            (fderiv ℝ ψ_ext x)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 1) ↦ ℝ) k).hasFDerivAt.comp x
          (differentiableAt_pi.mpr hψ_diff).hasFDerivAt
      have hval_k : fderiv ℝ ψ_ext x v k = fderiv ℝ (fun z ↦ ψ_ext z k) x v := by
        rw [hproj.fderiv]; rfl
      rw [hval_k]
      let jk : Fin n := ⟨k.1 + 1, by omega⟩
      have hjk_eq : (fun z ↦ critSystem hn f R ε c z jk) =ᶠ[𝓝 x]
          fun z ↦ partialDeriv Fε j₀ z * (ψ_ext z k - c' k) := by
        filter_upwards [hV_open.mem_nhds hxV] with z hz
        have hz' : partialDeriv Fε j₀ z ≠ 0 := hz
        have hpos : 0 < jk.1 := Nat.succ_pos k.1
        rw [critSystem_of_pos hn f R ε c z hpos]
        have hck : c jk = c' k := by simp [c, jk]
        rw [hck]
        simp only [ψ_ext, jk, Fε, j₀]
        dsimp only [Fε, j₀] at hz'
        field_simp [hz']
      have hda : DifferentiableAt ℝ (partialDeriv Fε j₀) x :=
        (hpd_cd j₀).differentiable (by simp) x
      have hdb : DifferentiableAt ℝ (fun z ↦ ψ_ext z k - c' k) x :=
        (hψ_diff k).sub (differentiableAt_const (c' k))
      have hbx : ψ_ext x k - c' k = 0 := sub_eq_zero.mpr (congr_fun hψ_eq k)
      have hfd_jk : fderiv ℝ (fun z ↦ critSystem hn f R ε c z jk) x =
          partialDeriv Fε j₀ x • fderiv ℝ (fun z ↦ ψ_ext z k) x := by
        rw [hjk_eq.fderiv_eq, fderiv_mul_vanish hda hdb hbx]
        congr 1
        exact fderiv_sub_const (c' k)
      have h0 := hcoord_fd jk
      rw [hfd_jk, smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hxV
    -- Lift `v` to `TangentSpace` of `M` and `XV` and apply injectivity of `mfderiv ψ xV`.
    let vT : TangentSpace 𝓘(ℝ, Fin n → ℝ) x := (NormedSpace.fromTangentSpace x).symm v
    have hvT_ker : vT ∈ (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) Fε x).ker := by
      rw [LinearMap.mem_ker]
      change mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) Fε x vT = 0
      rw [mfderiv_eq_fderiv]
      simp [vT, hv_kerF]
    have hrange := TauCeti.range_mfderiv_coe_regularLevel (I := 𝓘(ℝ, Fin n → ℝ))
      (f := Fε) (c := 0) (n := n - 1) hFε_C1 hreg_Fε hdim xM
    have hvT_mem : vT ∈ (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin n → ℝ)
        (Subtype.val : M → (Fin n → ℝ)) xM).range := by
      rw [hrange]
      exact hvT_ker
    obtain ⟨w, hw⟩ := hvT_mem
    have hw_eq : mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin n → ℝ)
        (Subtype.val : M → (Fin n → ℝ)) xM w = vT := hw
    have hXV_surj : Function.Surjective
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ)
          (Subtype.val : XV → M) xV) :=
      TauCeti.isRegularPoint_iff.mp (TauCeti.isRegularPoint_subtype_val (U := XV) xV)
    obtain ⟨w', hw'⟩ := hXV_surj w
    have hψ_w' : mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) ψ xV w' = 0 := by
      have hmd1 : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) ψ_ext x :=
        ((hψ_ext_cdAt x hxV).contMDiffAt).mdifferentiableAt (by simp)
      have hmd2 : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin n → ℝ)
          (Subtype.val : M → (Fin n → ℝ)) xM :=
        (hcoe_cmd xM).mdifferentiableAt (by simp)
      have hmd3 : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ)
          (Subtype.val : XV → M) xV :=
        (contMDiff_subtype_val (U := XV) (n := (∞ : ℕ∞ω)) xV).mdifferentiableAt (by simp)
      have hfun_ψ : ψ = (ψ_ext ∘ (Subtype.val : M → (Fin n → ℝ))) ∘ (Subtype.val : XV → M) := rfl
      rw [hfun_ψ, mfderiv_comp_apply xV (hmd1.comp xM hmd2) hmd3 w', hw',
        mfderiv_comp_apply xM hmd1 hmd2 w, hw_eq, mfderiv_eq_fderiv]
      simp [vT, xM, hv_kerψ]
    have hψ_inj : Function.Injective
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) ψ xV) :=
      (TauCeti.isRegularPoint_iff_injective_mfderiv rfl).mp (hc'_reg.isRegularPoint hψ_eq)
    have hw'0 : w' = 0 := hψ_inj (by rw [hψ_w', map_zero])
    have hw0 : w = 0 := by rw [← hw', hw'0, map_zero]
    have hvT0 : vT = 0 := by rw [← hw, hw0, map_zero]
    have hv0 := congr_arg (NormedSpace.fromTangentSpace x) hvT0
    simpa [vT] using hv0
  -- Step 4: minimize `ℓ(x) = ⟨u, x⟩` on each connected component `Γ_i` of `X_ε`.
  let u : Fin n → ℝ := fun j ↦ if j.1 = 0 then 1 else c j
  let Lℓ : (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin n, u j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  let ℓ : (Fin n → ℝ) → ℝ := fun x ↦ Lℓ x
  have _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Fin (n - 1) → ℝ) M
  have hex_z : ∀ i : Fin N, ∃ z ∈ connectedComponentIn {x | Fε x = 0} (q i),
      critSystem hn f R ε c z = 0 := by
    intro i
    let Γi : Set (Fin n → ℝ) := connectedComponentIn {x | Fε x = 0} (q i)
    have hΓ_ne : Γi.Nonempty := ⟨q i, mem_connectedComponentIn (hq_X i)⟩
    obtain ⟨z, hz_Γ, hz_min⟩ := (hΓ_cpt i).exists_isMinOn hΓ_ne Lℓ.continuous.continuousOn
    have hz_X : Fε z = 0 := connectedComponentIn_subset _ _ hz_Γ
    let zM : M := ⟨z, hz_X⟩
    have hΓ_eq : Γi = Subtype.val '' connectedComponent zM := by
      have h1 : Γi = connectedComponentIn {x | Fε x = 0} z := connectedComponentIn_eq hz_Γ
      rw [h1, connectedComponentIn_eq_image hz_X]
      rfl
    have hlocmin : IsLocalMin (ℓ ∘ (Subtype.val : M → (Fin n → ℝ))) zM := by
      have hopen : IsOpen (connectedComponent zM) := isOpen_connectedComponent
      filter_upwards [hopen.mem_nhds mem_connectedComponent] with y hy
      have hy_Γ : y.1 ∈ Γi := by rw [hΓ_eq]; exact ⟨y, hy, rfl⟩
      exact hz_min hy_Γ
    have hℓ_mdiff : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ z := by
      have hℓ_cmd : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) ℓ :=
        contMDiff_iff_contDiff.mpr Lℓ.contDiff
      exact (hℓ_cmd z).mdifferentiableAt (by simp)
    have hcoe_mdiff : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin n → ℝ)
        (Subtype.val : M → (Fin n → ℝ)) zM :=
      (hcoe_cmd zM).mdifferentiableAt (by simp)
    have hmf0 : mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ)
        (ℓ ∘ (Subtype.val : M → (Fin n → ℝ))) zM = 0 :=
      mfderiv_eq_zero_of_isLocalMin (hℓ_mdiff.comp zM hcoe_mdiff) hlocmin
    have hker_le : LinearMap.ker (fderiv ℝ Fε z).toLinearMap ≤
        LinearMap.ker (fderiv ℝ ℓ z).toLinearMap := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      let vT : TangentSpace 𝓘(ℝ, Fin n → ℝ) z := (NormedSpace.fromTangentSpace z).symm v
      have hvT_ker : vT ∈ (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) Fε z).ker := by
        rw [LinearMap.mem_ker]
        change mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) Fε z vT = 0
        rw [mfderiv_eq_fderiv]
        simp only [vT]
        exact hv
      have hrange := TauCeti.range_mfderiv_coe_regularLevel (I := 𝓘(ℝ, Fin n → ℝ))
        (f := Fε) (c := 0) (n := n - 1) hFε_C1 hreg_Fε hdim zM
      rw [← hrange] at hvT_ker
      obtain ⟨w, hw⟩ := hvT_ker
      have hw' : mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin n → ℝ)
          (Subtype.val : M → (Fin n → ℝ)) zM w = vT := hw
      have hcomp_w := congr_arg (fun T : TangentSpace 𝓘(ℝ, Fin (n - 1) → ℝ) zM →L[ℝ]
        TangentSpace 𝓘(ℝ) (ℓ z) ↦ T w) hmf0
      rw [mfderiv_comp_apply zM hℓ_mdiff hcoe_mdiff w, hw', mfderiv_eq_fderiv] at hcomp_w
      simpa [vT, zM] using hcomp_w
    have hF_ne0 : (fderiv ℝ Fε z).toLinearMap ≠ 0 := by
      intro h0
      have hsurj := TauCeti.isRegularPoint_iff_surjective_fderiv.mp (hreg_Fε.isRegularPoint hz_X)
      obtain ⟨v, hv⟩ := hsurj 1
      have hfv := LinearMap.congr_fun h0 v
      simp only [LinearMap.zero_apply] at hfv
      exact one_ne_zero (hv.symm.trans hfv)
    obtain ⟨μ, hμ⟩ := linearFunctional_proportional_of_ker_le hF_ne0 hker_le
    have hcoord : ∀ j : Fin n, u j = μ * partialDeriv Fε j z := by
      intro j
      have hj := hμ (Pi.single j (1 : ℝ))
      have hfdℓ : fderiv ℝ ℓ z = Lℓ := Lℓ.hasFDerivAt.fderiv
      have hℓj : fderiv ℝ ℓ z (Pi.single j (1 : ℝ)) = u j := by
        rw [hfdℓ]
        simp [Lℓ, Pi.single_apply]
      rw [partialDeriv_def]
      exact hℓj.symm.trans hj
    have h0 : 1 = μ * partialDeriv Fε j₀ z := by
      have := hcoord j₀
      simpa [u, j₀] using this
    have hμ_ne : μ ≠ 0 := by
      intro hμ0
      rw [hμ0, zero_mul] at h0
      exact one_ne_zero h0
    refine ⟨z, hz_Γ, ?_⟩
    funext j
    by_cases hj : j.1 = 0
    · simpa [critSystem, hj, Fε] using hz_X
    · have hpos : 0 < j.1 := Nat.pos_of_ne_zero hj
      rw [critSystem_of_pos hn f R ε c z hpos]
      have hcj : c j = μ * partialDeriv Fε j z := by
        have := hcoord j
        simpa [u, hj] using this
      have hmul : μ * (partialDeriv Fε j z - c j * partialDeriv Fε j₀ z) = 0 := by
        calc μ * (partialDeriv Fε j z - c j * partialDeriv Fε j₀ z)
            = μ * partialDeriv Fε j z - c j * (μ * partialDeriv Fε j₀ z) := by ring
          _ = c j - c j * 1 := by rw [← hcj, ← h0]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_left hμ_ne
  classical
  let z : Fin N → Fin n → ℝ := fun i ↦ (hex_z i).choose
  have hz_Γ : ∀ i, z i ∈ connectedComponentIn {x | Fε x = 0} (q i) :=
    fun i ↦ (hex_z i).choose_spec.1
  have hz_sol : ∀ i, critSystem hn f R ε c (z i) = 0 :=
    fun i ↦ (hex_z i).choose_spec.2
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hmem' : z i ∈ connectedComponentIn {x | Fε x = 0} (q j) := by
      rw [hij]; exact hz_Γ j
    exact Set.disjoint_left.mp (hΓ_disj i j hne) (hz_Γ i) hmem'
  let S : Finset (Fin n → ℝ) := Finset.univ.image z
  refine ⟨R, ε, c, S, hR, hε, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hall_reg (z i) (hz_sol i)

end Papers.arxiv_2607_29267
