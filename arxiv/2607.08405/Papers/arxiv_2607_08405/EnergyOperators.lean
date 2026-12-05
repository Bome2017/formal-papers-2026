module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08405.Framework

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Discrete $p$-Energy and $p$-Laplacian Integration by Parts

Discrete $p$-energy functional on `dirichletSpace V Ω` (finiteness, homogeneity, definiteness,
Minkowski triangle inequality, continuity, and finite-dimensional `ℓ^∞` embedding) and discrete
integration-by-parts identities for the canonical weighted $p$-Laplacian `SimpleGraph.pLaplacian`
(`arXiv:2607.08405`), proved under standard Lean axioms.

## Main declarations

- **Discrete $p$-energy and norm/embedding properties**: `pEnergy`, `pEnergy_eq_sum_finset`,
  `pEnergy_eq_sum_finset_double`, `pEnergy_smul`, `pEnergy_eq_zero_iff`,
  `pEnergy_rpow_inv_add_le`, `ball_sum_energy_le_two_mul_pEnergy`,
  `continuous_pEnergy_on_dirichletSpace`, `exists_linftyNorm_le_mul_pEnergy`.
- **Discrete $p$-Laplacian bridges and integration by parts**: `pLaplacian_eq_signedPow_sum`,
  `pLaplacian_integration_by_parts`, `pLaplacian_integration_by_parts_self`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- Section 2.2: `pEnergy`, `pEnergy_eq_sum_finset`, `pEnergy_eq_sum_finset_double`,
  `pEnergy_smul`, `pEnergy_eq_zero_iff`, `pEnergy_rpow_inv_add_le`,
  `ball_sum_energy_le_two_mul_pEnergy`, `continuous_pEnergy_on_dirichletSpace`,
  `exists_linftyNorm_le_mul_pEnergy`.
- Section 2.3: canonical `SimpleGraph.pLaplacian` (with linear $p = 2$ specialization
  `SimpleGraph.pLaplacian_two`), `pLaplacian_eq_signedPow_sum`,
  `pLaplacian_integration_by_parts`, `pLaplacian_integration_by_parts_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

open WeightedGraph

/-! ### Discrete $p$-Energy and Norm Properties -/

section Energy

variable {V : Type*}

/-- The discrete $p$-energy `E_p(u) = (1 / 2) ∑_{x, y} ω_{xy} |u(y) - u(x)|^p`. -/
noncomputable def pEnergy (ω : V → V → ℝ) (p : ℝ) (u : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' e : V × V, ω e.1 e.2 * |u e.2 - u e.1| ^ p

lemma pEnergy_def (ω : V → V → ℝ) (p : ℝ) (u : V → ℝ) :
    pEnergy ω p u = (1 / 2 : ℝ) * ∑' e : V × V, ω e.1 e.2 * |u e.2 - u e.1| ^ p := by rfl

lemma pEnergy_nonneg {ω : V → V → ℝ} (hω : ∀ x y, 0 ≤ ω x y) (p : ℝ) (u : V → ℝ) :
    0 ≤ pEnergy ω p u :=
  mul_nonneg (by norm_num) (tsum_nonneg fun e ↦
    mul_nonneg (hω e.1 e.2) (Real.rpow_nonneg (abs_nonneg _) _))

private lemma pEnergy_term_eq_zero_of_notMem [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p)
    {Ω : Finset V} {u : V → ℝ} (hu : u ∈ dirichletSpace V Ω) {x y : V}
    (hnot : ¬(x ∈ Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v) ∧
        y ∈ Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v))) :
    ω x y * |u y - u x| ^ p = 0 := by
  by_contra hne
  have hω0 : ω x y ≠ 0 := fun h ↦ hne (by rw [h, zero_mul])
  have hadj : G.Adj x y := (hω.adj_iff x y).mpr (lt_of_le_of_ne (hω.nonneg x y) (Ne.symm hω0))
  have hdiff : u y - u x ≠ 0 := fun h0 ↦
    hne (by rw [h0, abs_zero, Real.zero_rpow hp.ne', mul_zero])
  have hmem : x ∈ Ω ∨ y ∈ Ω := by
    by_contra hboth
    push Not at hboth
    exact hdiff (by rw [hu y hboth.2, hu x hboth.1, sub_zero])
  apply hnot
  rcases hmem with hx | hy
  · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, hx, (G.mem_neighborFinset x y).mpr hadj⟩)⟩
  · exact ⟨Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨y, hy, (G.mem_neighborFinset y x).mpr hadj.symm⟩),
      Finset.mem_union_left _ hy⟩

private lemma summable_pEnergy {G : SimpleGraph V} [G.LocallyFinite] {ω : V → V → ℝ}
    (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p) {Ω : Finset V} {u : V → ℝ}
    (hu : u ∈ dirichletSpace V Ω) :
    Summable (fun e : V × V ↦ ω e.1 e.2 * |u e.2 - u e.1| ^ p) := by
  classical
  let T : Finset V := Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v)
  refine summable_of_ne_finset_zero (s := T ×ˢ T) fun e he ↦ ?_
  refine pEnergy_term_eq_zero_of_notMem hω hp hu fun h ↦ he ?_
  simp only [T, Finset.mem_product]
  exact h

/-- Finite-sum formula for `pEnergy` of a function in `dirichletSpace V Ω` over the 1-neighborhood
`T = Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v)` and incident neighbors. -/
theorem pEnergy_eq_sum_finset [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p) {Ω : Finset V} {u : V → ℝ}
    (hu : u ∈ dirichletSpace V Ω) :
    pEnergy ω p u =
      (1 / 2 : ℝ) * ∑ x ∈ Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v),
        ∑ y ∈ G.neighborFinset x, ω x y * |u y - u x| ^ p := by
  let T : Finset V := Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v)
  have hsumm := summable_pEnergy hω hp hu
  rw [pEnergy_def, hsumm.tsum_prod, tsum_eq_sum (s := T)]
  · congr 1
    refine Finset.sum_congr rfl fun x _ ↦ tsum_eq_sum (s := G.neighborFinset x) fun y hy ↦ ?_
    rw [hω.eq_zero_of_not_adj (fun h ↦ hy ((G.mem_neighborFinset x y).mpr h)), zero_mul]
  · intro x hx
    rw [tsum_congr fun y ↦ pEnergy_term_eq_zero_of_notMem hω hp hu (fun ⟨h1, _⟩ ↦ hx h1),
      tsum_zero]

/-- Double finite-sum formula for `pEnergy` of a function in `dirichletSpace V Ω` over
`T × T` where `T = Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v)`. -/
theorem pEnergy_eq_sum_finset_double [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p) {Ω : Finset V} {u : V → ℝ}
    (hu : u ∈ dirichletSpace V Ω) :
    pEnergy ω p u =
      (1 / 2 : ℝ) * ∑ x ∈ Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v),
        ∑ y ∈ Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v), ω x y * |u y - u x| ^ p := by
  let T : Finset V := Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v)
  rw [pEnergy_def, tsum_eq_sum (s := T ×ˢ T), Finset.sum_product]
  intro e he
  refine pEnergy_term_eq_zero_of_notMem hω hp hu fun h ↦ he ?_
  simp only [T, Finset.mem_product]
  exact h

/-- Degree-`p` homogeneity of `pEnergy`. -/
theorem pEnergy_smul (ω : V → V → ℝ) {p : ℝ} (hp : p ≠ 0) (c : ℝ) (u : V → ℝ) :
    pEnergy ω p (c • u) = |c| ^ p * pEnergy ω p u := by
  rw [pEnergy_def, pEnergy_def]
  rcases eq_or_ne c 0 with rfl | _
  · simp [Real.zero_rpow hp]
  · have hts : (∑' e : V × V, ω e.1 e.2 * |(c • u) e.2 - (c • u) e.1| ^ p) =
        |c| ^ p * ∑' e : V × V, ω e.1 e.2 * |u e.2 - u e.1| ^ p := by
      rw [← tsum_mul_left]
      refine tsum_congr fun e ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
        Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
      ring
    rw [hts]
    ring

/-- On an infinite connected locally finite graph with compatible edge weights, `pEnergy ω p u = 0`
on `dirichletSpace V Ω` (for `p > 0`) if and only if `u = 0`. -/
theorem pEnergy_eq_zero_iff [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p)
    {Ω : Finset V} {u : V → ℝ} (hu : u ∈ dirichletSpace V Ω) :
    pEnergy ω p u = 0 ↔ u = 0 := by
  constructor
  · intro hE
    have hsumm := summable_pEnergy hω hp hu
    rw [pEnergy_def, mul_eq_zero] at hE
    rcases hE with hhalf | hts
    · norm_num at hhalf
    · have hadj_eq : ∀ ⦃a b : V⦄, G.Adj a b → u a = u b := by
        intro a b hab
        have hle := hsumm.le_tsum (a, b) fun e _ ↦
          mul_nonneg (hω.nonneg e.1 e.2) (Real.rpow_nonneg (abs_nonneg _) _)
        rw [hts] at hle
        have h0 : ω a b * |u b - u a| ^ p = 0 :=
          le_antisymm hle (mul_nonneg (hω.nonneg a b) (Real.rpow_nonneg (abs_nonneg _) _))
        rw [mul_eq_zero] at h0
        rcases h0 with hω0 | hpow0
        · exact absurd hω0 (hω.pos_of_adj hab).ne'
        · have habs : |u b - u a| = 0 := by
            by_contra hne
            exact absurd hpow0 (Real.rpow_pos_of_pos
              (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) p).ne'
          exact (sub_eq_zero.mp (abs_eq_zero.mp habs)).symm
      have hwalk_eq : ∀ {a b : V} (q : G.Walk a b), u a = u b := by
        intro a b q
        induction q with
        | nil => rfl
        | cons hadj _ ih => exact (hadj_eq hadj).trans ih
      ext x
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset Ω
      obtain ⟨q⟩ := hG x y
      exact (hwalk_eq q).trans (hu y hy)
  · rintro rfl
    rw [pEnergy_def]
    simp [hp.ne']

private lemma half_mul_weight_rpow_p {a : ℝ} (ha : 0 ≤ a) {p : ℝ} (hp : 0 < p) (c : ℝ)
    (hc : 0 ≤ c) : ((1 / 2 * a) ^ (1 / p) * c) ^ p = (1 / 2) * (a * c ^ p) := by
  rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg (by norm_num) ha) _) hc,
    ← Real.rpow_mul (mul_nonneg (by norm_num) ha), one_div_mul_cancel hp.ne', Real.rpow_one]
  ring

/-- Minkowski triangle inequality for `(pEnergy ω p ·) ^ (1 / p)` on `dirichletSpace V Ω` for
`1 ≤ p`. -/
theorem pEnergy_rpow_inv_add_le {G : SimpleGraph V} [G.LocallyFinite] {ω : V → V → ℝ}
    (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 1 ≤ p) {Ω : Finset V} {u v : V → ℝ}
    (hu : u ∈ dirichletSpace V Ω) (hv : v ∈ dirichletSpace V Ω) :
    (pEnergy ω p (u + v)) ^ (1 / p) ≤
      (pEnergy ω p u) ^ (1 / p) + (pEnergy ω p v) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have huv : u + v ∈ dirichletSpace V Ω := (dirichletSpace V Ω).add_mem hu hv
  let T : Finset V := Ω ∪ Ω.biUnion (fun w ↦ G.neighborFinset w)
  let a : V × V → ℝ := fun e ↦ (1 / 2 * ω e.1 e.2) ^ (1 / p) * |u e.2 - u e.1|
  let b : V × V → ℝ := fun e ↦ (1 / 2 * ω e.1 e.2) ^ (1 / p) * |v e.2 - v e.1|
  have ha : ∀ e ∈ T ×ˢ T, 0 ≤ a e := fun e _ ↦
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) (hω.nonneg e.1 e.2)) _) (abs_nonneg _)
  have hb : ∀ e ∈ T ×ˢ T, 0 ≤ b e := fun e _ ↦
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) (hω.nonneg e.1 e.2)) _) (abs_nonneg _)
  have hE_eq : ∀ {w : V → ℝ}, w ∈ dirichletSpace V Ω →
      pEnergy ω p w = ∑ e ∈ T ×ˢ T, ((1 / 2 * ω e.1 e.2) ^ (1 / p) * |w e.2 - w e.1|) ^ p := by
    intro w hw
    rw [pEnergy_eq_sum_finset_double hω hp0 hw, ← Finset.sum_product', Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦
      (half_mul_weight_rpow_p (hω.nonneg e.1 e.2) hp0 _ (abs_nonneg _)).symm
  have hle : pEnergy ω p (u + v) ≤ ∑ e ∈ T ×ˢ T, (a e + b e) ^ p := by
    rw [hE_eq huv]
    refine Finset.sum_le_sum fun e _ ↦ Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) (hω.nonneg e.1 e.2)) _)
        (abs_nonneg _)) ?_ hp0.le
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg (mul_nonneg (by norm_num) (hω.nonneg e.1 e.2)) _)
    calc |(u + v) e.2 - (u + v) e.1|
        = |(u e.2 - u e.1) + (v e.2 - v e.1)| := by simp only [Pi.add_apply]; ring_nf
      _ ≤ |u e.2 - u e.1| + |v e.2 - v e.1| := abs_add_le _ _
  calc (pEnergy ω p (u + v)) ^ (1 / p)
      ≤ (∑ e ∈ T ×ˢ T, (a e + b e) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (pEnergy_nonneg hω.nonneg p (u + v)) hle (one_div_nonneg.mpr hp0.le)
    _ ≤ (∑ e ∈ T ×ˢ T, a e ^ p) ^ (1 / p) + (∑ e ∈ T ×ˢ T, b e ^ p) ^ (1 / p) :=
        Real.Lp_add_le_of_nonneg (T ×ˢ T) hp ha hb
    _ = (pEnergy ω p u) ^ (1 / p) + (pEnergy ω p v) ^ (1 / p) := by
        rw [← hE_eq hu, ← hE_eq hv]

/-- Any finite ball sum of edge energy is bounded above by `2 * pEnergy ω p u`. -/
theorem ball_sum_energy_le_two_mul_pEnergy {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableRel G.Adj] {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p)
    {Ω : Finset V} {u : V → ℝ} (hu : u ∈ dirichletSpace V Ω) (B : Finset V) :
    ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |u y - u x| ^ p ≤ 2 * pEnergy ω p u := by
  have hsumm := summable_pEnergy hω hp hu
  have hnn : ∀ e : V × V, 0 ≤ ω e.1 e.2 * |u e.2 - u e.1| ^ p := fun e ↦
    mul_nonneg (hω.nonneg e.1 e.2) (Real.rpow_nonneg (abs_nonneg _) _)
  calc ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |u y - u x| ^ p
      ≤ ∑ x ∈ B, ∑ y ∈ B, ω x y * |u y - u x| ^ p :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun y _ _ ↦ hnn (x, y)
    _ = ∑ e ∈ B ×ˢ B, ω e.1 e.2 * |u e.2 - u e.1| ^ p := (Finset.sum_product' _ _ _).symm
    _ ≤ ∑' e : V × V, ω e.1 e.2 * |u e.2 - u e.1| ^ p :=
        hsumm.sum_le_tsum (B ×ˢ B) fun e _ ↦ hnn e
    _ = 2 * pEnergy ω p u := by rw [pEnergy_def]; ring

/-- Any finite-set `ballEdgeEnergy` is bounded above by `2 * pEnergy ω p u`. -/
theorem ballEdgeEnergy_le_two_mul_pEnergy {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p)
    {Ω : Finset V} {u : V → ℝ} (hu : u ∈ dirichletSpace V Ω) (B : Finset V) :
    ballEdgeEnergy G ω p B u ≤ 2 * pEnergy ω p u := by
  classical
  rw [ballEdgeEnergy_eq_sum]
  exact ball_sum_energy_le_two_mul_pEnergy hω hp hu B

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- On the finite-dimensional space `Ω → ℝ`, the `p`-energy of `(dirichletSpaceEquiv Ω).symm v`
is continuous for `p > 0`. -/
theorem continuous_pEnergy_on_dirichletSpace {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p) (Ω : Finset V) :
    Continuous (fun v : (Ω → ℝ) ↦ pEnergy ω p ((dirichletSpaceEquiv Ω).symm v : V → ℝ)) := by
  classical
  let T : Finset V := Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v)
  have h_eq : (fun v : (Ω → ℝ) ↦ pEnergy ω p ((dirichletSpaceEquiv Ω).symm v : V → ℝ)) =
      fun v ↦ (1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ T,
        ω x y * |((dirichletSpaceEquiv Ω).symm v : V → ℝ) y -
          ((dirichletSpaceEquiv Ω).symm v : V → ℝ) x| ^ p := by
    funext v
    exact pEnergy_eq_sum_finset_double hω hp ((dirichletSpaceEquiv Ω).symm v).2
  rw [h_eq]
  have hcoord : ∀ x : V, Continuous (fun v : (Ω → ℝ) ↦
      ((dirichletSpaceEquiv Ω).symm v : V → ℝ) x) := by
    intro x
    by_cases hx : x ∈ Ω
    · have hfn : (fun v : (Ω → ℝ) ↦ ((dirichletSpaceEquiv Ω).symm v : V → ℝ) x) =
          fun v ↦ v ⟨x, hx⟩ :=
        funext fun v ↦ dirichletSpaceEquiv_symm_apply_of_mem Ω v hx
      rw [hfn]
      exact continuous_apply (⟨x, hx⟩ : Ω)
    · have hfn : (fun v : (Ω → ℝ) ↦ ((dirichletSpaceEquiv Ω).symm v : V → ℝ) x) =
          fun _ ↦ 0 :=
        funext fun v ↦ dirichletSpaceEquiv_symm_apply_of_notMem Ω v hx
      rw [hfn]
      exact continuous_const
  refine continuous_const.mul (continuous_finset_sum_real T fun x _ ↦
    continuous_finset_sum_real T fun y _ ↦ continuous_const.mul ?_)
  exact ((hcoord y).sub (hcoord x)).abs.rpow_const fun _ ↦ Or.inr hp.le

/-- Discrete Sobolev/Poincaré embedding on `dirichletSpace V Ω`: there exists `C > 0` such that
`‖u‖_{ℓ^∞(Ω)} ≤ C * E_p(u) ^ (1 / p)` for all `u ∈ dirichletSpace V Ω`. -/
theorem exists_linftyNorm_le_mul_pEnergy [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 1 ≤ p)
    {Ω : Finset V} (hΩ : Ω.Nonempty) :
    ∃ C > 0, ∀ u ∈ dirichletSpace V Ω, linftyNorm Ω u ≤ C * (pEnergy ω p u) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let v₁ : Ω → ℝ := fun _ ↦ 1
  have hv₁_norm : ‖v₁‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [v₁]) ?_
    obtain ⟨x, hx⟩ := hΩ
    exact le_trans (by simp [v₁]) (norm_le_pi_norm v₁ ⟨x, hx⟩)
  have hv₁_mem : v₁ ∈ Metric.sphere (0 : Ω → ℝ) 1 := by simp [hv₁_norm]
  have hcont := continuous_pEnergy_on_dirichletSpace hω hp0 Ω
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : Ω → ℝ) 1).exists_isMinOn ⟨v₁, hv₁_mem⟩ hcont.continuousOn
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hv₀_mem
    exact zero_ne_one hv₀_mem
  let u₀ : dirichletSpace V Ω := (dirichletSpaceEquiv Ω).symm v₀
  have hu₀_ne : (u₀ : V → ℝ) ≠ 0 := fun h0 ↦ by
    have h0' : u₀ = 0 := by ext z; exact congrFun h0 z
    exact hv₀_ne (by simpa [u₀] using congrArg (dirichletSpaceEquiv Ω) h0')
  have hm_pos : 0 < pEnergy ω p (u₀ : V → ℝ) := lt_of_le_of_ne (pEnergy_nonneg hω.nonneg p _)
    fun h0 ↦ hu₀_ne ((pEnergy_eq_zero_iff hG hω hp0 u₀.2).mp h0.symm)
  let m : ℝ := pEnergy ω p (u₀ : V → ℝ)
  refine ⟨m ^ (-1 / p), Real.rpow_pos_of_pos hm_pos _, fun u hu ↦ ?_⟩
  let v : Ω → ℝ := dirichletSpaceEquiv Ω ⟨u, hu⟩
  have hlinf_le_norm : linftyNorm Ω u ≤ ‖v‖ := by
    rw [linftyNorm_eq_sup' hΩ]
    exact Finset.sup'_le hΩ _ fun x hx ↦ by
      simpa [v, Real.norm_eq_abs] using norm_le_pi_norm v ⟨x, hx⟩
  by_cases hv0 : v = 0
  · rw [le_antisymm (by simpa [hv0] using hlinf_le_norm) (linftyNorm_nonneg Ω u)]
    exact mul_nonneg (Real.rpow_pos_of_pos hm_pos _).le
      (Real.rpow_nonneg (pEnergy_nonneg hω.nonneg p u) _)
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let w : Ω → ℝ := (‖v‖⁻¹) • v
    have hw_mem : w ∈ Metric.sphere (0 : Ω → ℝ) 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hw_coe : ((dirichletSpaceEquiv Ω).symm w : V → ℝ) = (‖v‖⁻¹) • u :=
      congrArg Subtype.val (show (dirichletSpaceEquiv Ω).symm w =
        (‖v‖⁻¹) • (⟨u, hu⟩ : dirichletSpace V Ω) by simp [w, v])
    have hmin_le : m ≤ pEnergy ω p ((dirichletSpaceEquiv Ω).symm w : V → ℝ) := hv₀_min hw_mem
    rw [hw_coe, pEnergy_smul ω hp0.ne', abs_of_pos (inv_pos.mpr hnorm_pos)] at hmin_le
    have hnorm_pow : ‖v‖ ^ p ≤ m⁻¹ * pEnergy ω p u := by
      have hmul := mul_le_mul_of_nonneg_left hmin_le (Real.rpow_nonneg hnorm_pos.le p)
      rw [← mul_assoc, ← Real.mul_rpow hnorm_pos.le (inv_pos.mpr hnorm_pos).le,
        mul_inv_cancel₀ hnorm_pos.ne', Real.one_rpow, one_mul] at hmul
      exact (le_inv_mul_iff₀ hm_pos).mpr (by linarith)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hnorm_pos.le p) hnorm_pow
      (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul hnorm_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (inv_pos.mpr hm_pos).le (pEnergy_nonneg hω.nonneg p u),
      ← Real.rpow_neg_one m, ← Real.rpow_mul hm_pos.le,
      show (-1 : ℝ) * (1 / p) = -1 / p by ring] at hrpow
    exact hlinf_le_norm.trans hrpow

end Energy

/-! ### Discrete $p$-Laplacian Integration by Parts -/

section PLaplacianIBP

variable {V : Type*}

lemma signedPow_sub_one_eq (p t : ℝ) : signedPow (p - 1) t = |t| ^ (p - 2) * t := by
  rw [signedPow_def, show p - 1 - 1 = p - 2 by ring]

/-- Representation of the canonical `SimpleGraph.pLaplacian` in terms of
`WeightedGraph.signedPow (p - 1)`. -/
theorem pLaplacian_eq_signedPow_sum (G : SimpleGraph V) [G.LocallyFinite] (ω : V → V → ℝ)
    (μ : V → ℝ) (p : ℝ) (u : V → ℝ) (x : V) :
    G.pLaplacian ω μ p u x =
      (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, ω x y * signedPow (p - 1) (u y - u x) := by
  rw [G.pLaplacian_def]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by rw [signedPow_sub_one_eq]

/-- Discrete integration by parts for `SimpleGraph.pLaplacian` on `dirichletSpace V Ω`. -/
theorem pLaplacian_integration_by_parts {G : SimpleGraph V} [G.LocallyFinite] {ω : V → V → ℝ}
    (hω : IsEdgeWeight G ω) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {p : ℝ} {Ω : Finset V}
    {u φ : V → ℝ} : 1 < p → u ∈ dirichletSpace V Ω → φ ∈ dirichletSpace V Ω →
    -∑ x ∈ Ω, μ x * G.pLaplacian ω μ p u x * φ x =
      (1 / 2 : ℝ) * ∑' e : V × V,
        ω e.1 e.2 * (|u e.2 - u e.1| ^ (p - 2) * (u e.2 - u e.1)) * (φ e.2 - φ e.1) := by
  intro _ _ hφ
  classical
  let g₁ : V × V → ℝ := fun e ↦ ω e.1 e.2 * signedPow (p - 1) (u e.2 - u e.1) * φ e.1
  let g₂ : V × V → ℝ := fun e ↦ ω e.1 e.2 * signedPow (p - 1) (u e.2 - u e.1) * φ e.2
  let S₁ : Finset (V × V) := Ω.biUnion fun x ↦ (G.neighborFinset x).image (x, ·)
  have hg₁_supp : ∀ e : V × V, e ∉ S₁ → g₁ e = 0 := by
    intro ⟨x, y⟩ he
    by_cases hx : x ∈ Ω
    · by_cases hy : G.Adj x y
      · exact False.elim (he (Finset.mem_biUnion.mpr
          ⟨x, hx, Finset.mem_image.mpr ⟨y, (G.mem_neighborFinset x y).mpr hy, rfl⟩⟩))
      · dsimp only [g₁]
        rw [hω.eq_zero_of_not_adj hy, zero_mul, zero_mul]
    · dsimp only [g₁]
      rw [hφ x hx, mul_zero]
  have hs₁ : Summable g₁ := summable_of_ne_finset_zero (s := S₁) hg₁_supp
  have hg₂_eq : ∀ e : V × V, g₂ e = -g₁ (e.2, e.1) := fun ⟨x, y⟩ ↦ by
    dsimp only [g₁, g₂]
    rw [hω.symm x y, show u y - u x = -(u x - u y) by ring, signedPow_neg]; ring
  have hs₂ : Summable g₂ :=
    (hs₁.comp_injective (Equiv.prodComm V V).injective).neg.congr fun e ↦ (hg₂_eq e).symm
  have htsum_g₂ : (∑' e : V × V, g₂ e) = -(∑' e : V × V, g₁ e) := by
    rw [tsum_congr hg₂_eq, tsum_neg]
    change -(∑' p : V × V, g₁ (Equiv.prodComm V V p)) = _
    rw [(Equiv.prodComm V V).tsum_eq g₁]
  have htsum_diff : (∑' e : V × V,
      ω e.1 e.2 * (|u e.2 - u e.1| ^ (p - 2) * (u e.2 - u e.1)) * (φ e.2 - φ e.1)) =
      -(2 * ∑' e : V × V, g₁ e) := by
    have hcongr : (fun e : V × V ↦
        ω e.1 e.2 * (|u e.2 - u e.1| ^ (p - 2) * (u e.2 - u e.1)) * (φ e.2 - φ e.1)) =
        fun e ↦ g₂ e - g₁ e := funext fun e ↦ by
      dsimp only [g₁, g₂]
      rw [signedPow_sub_one_eq]; ring
    rw [hcongr, hs₂.tsum_sub hs₁, htsum_g₂]; ring
  have htsum_g₁ : (∑' e : V × V, g₁ e) = ∑ x ∈ Ω, μ x * G.pLaplacian ω μ p u x * φ x := by
    rw [hs₁.tsum_prod, tsum_eq_sum (s := Ω)]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [tsum_eq_sum (s := G.neighborFinset x)]
      · rw [pLaplacian_eq_signedPow_sum, ← mul_assoc, mul_inv_cancel₀ (hμ x).ne', one_mul,
          Finset.sum_mul]
      · intro y hy
        dsimp only [g₁]
        rw [hω.eq_zero_of_not_adj (fun h ↦ hy ((G.mem_neighborFinset x y).mpr h)), zero_mul,
          zero_mul]
    · intro x hx; dsimp only [g₁]; simp [hφ x hx]
  rw [htsum_diff, htsum_g₁]; ring

private lemma abs_rpow_sub_two_mul_self_mul {p : ℝ} (hp : 1 < p) (t : ℝ) :
    (|t| ^ (p - 2) * t) * t = |t| ^ p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hpos : 0 < |t| := abs_pos.mpr ht
    rw [mul_assoc, show t * t = |t| ^ (2 : ℝ) by rw [Real.rpow_two, sq_abs, sq],
      ← Real.rpow_add hpos, show p - 2 + 2 = p by ring]

/-- Energy identity obtained from discrete integration by parts with `φ = u`. -/
theorem pLaplacian_integration_by_parts_self {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {p : ℝ}
    (hp : 1 < p) {Ω : Finset V} {u : V → ℝ} (hu : u ∈ dirichletSpace V Ω) :
    -∑ x ∈ Ω, μ x * G.pLaplacian ω μ p u x * u x = pEnergy ω p u := by
  rw [pLaplacian_integration_by_parts hω hμ hp hu hu, pEnergy_def]
  congr 1
  refine tsum_congr fun e ↦ ?_
  rw [mul_assoc, abs_rpow_sub_two_mul_self_mul hp]

end PLaplacianIBP

end Papers.arxiv_2607_08405
