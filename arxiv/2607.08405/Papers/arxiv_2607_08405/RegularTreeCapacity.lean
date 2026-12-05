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

public import Papers.arxiv_2607_08405.RegularTreeStructure
public import Papers.arxiv_2607_08405.CapacitaryLyapunov

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Uniform Capacitary Bounds, Lyapunov Inequality, and Sharpness on Regular Trees

Uniform point $p$-capacity lower bounds, capacitary radius upper bounds, uniform Lyapunov-type
inequalities, exact ball capacity formulas, and sharpness of the uniform constant $c_{p,q}$ on
locally finite $q$-regular trees ($q \ge 3$) endowed with counting measure and unit edge weights,
together with specializations to the canonical tree `regularTreeGraph q` (`arXiv:2607.08405`),
proved under standard Lean axioms.

## Main declarations

- **Tree capacity constant and unit edge weight**: `treeCapConst`, `treeCapConst_pos`,
  `treeWeight`, `treeWeight_of_adj`, `treeWeight_of_not_adj`, `isEdgeWeight_treeWeight`.
- **Uniform capacity, Lyapunov inequality, and sharpness**: `treeCapConst_le_pointCap`,
  `prop_tree_cap`, `thm_tree_lyap`, `pointCap_graphBall_tree_eq`, `prop_tree_sharp`.
- **Concrete specializations on $\mathbb{T}_q$**: `prop_tree_cap_regularTree`,
  `thm_tree_lyap_regularTree`, `prop_tree_sharp_regularTree`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- Section 3.4: `treeCapConst`, `treeCapConst_pos`, `treeWeight`,
  `isEdgeWeight_treeWeight`.
- Section 3.4 and Section 5.4:
  `treeCapConst_le_pointCap`, `prop_tree_cap`, `prop_tree_cap_regularTree`.
- Section 3.4 and Section 5.4:
  `thm_tree_lyap`, `thm_tree_lyap_regularTree`.
- Section 3.4 and Section 5.4: `pointCap_graphBall_tree_eq`,
  `prop_tree_sharp`, `prop_tree_sharp_regularTree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

open WeightedGraph

/-! ### Uniform Capacitary Estimates, Lyapunov Inequality, and Sharpness -/

section RegularTreeCapacityAndLyapunov

/-- Explicit uniform capacity constant `c_{p,q} = q * (1 - (q - 1)^(-1/(p-1)))^(p-1)` on a
$q$-regular tree. -/
noncomputable def treeCapConst (p : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) * (1 - ((q - 1 : ℕ) : ℝ) ^ (-(1 / (p - 1)))) ^ (p - 1)

lemma treeCapConst_def (p : ℝ) (q : ℕ) :
    treeCapConst p q = (q : ℝ) * (1 - ((q - 1 : ℕ) : ℝ) ^ (-(1 / (p - 1)))) ^ (p - 1) := by rfl

private lemma sub_one_rpow_lt_one {q : ℕ} (hq : 3 ≤ q) {p : ℝ} (hp : 1 < p) :
    ((q - 1 : ℕ) : ℝ) ^ (-(1 / (p - 1))) < 1 := by
  have hq1 : (1 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < q - 1)
  exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr (one_div_pos.mpr (sub_pos.mpr hp)))

/-- For `q ≥ 3` and `p > 1`, `treeCapConst p q` is strictly positive. -/
theorem treeCapConst_pos {p : ℝ} {q : ℕ} (hq : 3 ≤ q) (hp : 1 < p) :
    0 < treeCapConst p q := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [treeCapConst_def]
  exact mul_pos hq0 (Real.rpow_pos_of_pos (sub_pos.mpr (sub_one_rpow_lt_one hq hp)) _)

/-- Unit edge weights on a simple graph `G`: `treeWeight G x y = 1` if `G.Adj x y` and `0`
otherwise. -/
noncomputable def treeWeight {V : Type*} (G : SimpleGraph V) (x y : V) : ℝ :=
  simpleGraphWeight G x y

lemma treeWeight_def {V : Type*} (G : SimpleGraph V) (x y : V) :
    treeWeight G x y = simpleGraphWeight G x y := by rfl

@[simp, grind =]
lemma treeWeight_of_adj {V : Type*} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    treeWeight G x y = 1 := by
  rw [treeWeight_def]
  exact simpleGraphWeight_of_adj h

@[simp, grind =]
lemma treeWeight_of_not_adj {V : Type*} {G : SimpleGraph V} {x y : V} (h : ¬G.Adj x y) :
    treeWeight G x y = 0 := by
  rw [treeWeight_def]
  exact simpleGraphWeight_of_not_adj h

/-- Unit edge weight `treeWeight G` satisfies `IsEdgeWeight G (treeWeight G)`. -/
theorem isEdgeWeight_treeWeight {V : Type*} (G : SimpleGraph V) :
    IsEdgeWeight G (treeWeight G) := by
  rw [isEdgeWeight_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · by_cases h : G.Adj x y <;> simp [h]
  · by_cases h : G.Adj x y
    · simp [h, h.symm]
    · simp [h, mt (fun h' : G.Adj y x ↦ h'.symm) h]
  · constructor
    · intro h; simp [h]
    · intro hpos; by_contra hnot; simp [hnot] at hpos

private lemma pEnergy_treeWeight_eq_sum_layerEdges {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {p : ℝ} (hp : 0 < p) (o : V) (R : ℕ) {φ : V → ℝ}
    (hφ : φ ∈ dirichletSpace V (graphBall G o (R : ℝ))) :
    pEnergy (treeWeight G) p φ =
      ∑ n ∈ Finset.range (R + 1), ∑ e ∈ treeLayerEdges hG o n, |φ e.2 - φ e.1| ^ p := by
  classical
  let E_fwd : Finset (V × V) := (Finset.range (R + 1)).biUnion (treeLayerEdges hG o)
  let E_bwd : Finset (V × V) := E_fwd.image Prod.swap
  have hdisj_layers : (Finset.range (R + 1) : Set ℕ).PairwiseDisjoint (treeLayerEdges hG o) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e ha hb
    exact hab (((mem_treeLayerEdges_iff hG).mp ha).1.symm.trans
      ((mem_treeLayerEdges_iff hG).mp hb).1)
  have hdisj_fb : Disjoint E_fwd E_bwd := by
    rw [Finset.disjoint_left]
    intro e hf hb
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨e', he', hswap⟩ := Finset.mem_image.mp hb
    obtain ⟨b, _, hb'⟩ := Finset.mem_biUnion.mp he'
    have ha_d := (mem_treeLayerEdges_iff hG).mp ha
    have hb_d := (mem_treeLayerEdges_iff hG).mp hb'
    rw [← hswap] at ha_d
    simp only [Prod.fst_swap, Prod.snd_swap] at ha_d
    omega
  have hsupp : ∀ e : V × V, e ∉ E_fwd ∪ E_bwd →
      treeWeight G e.1 e.2 * |φ e.2 - φ e.1| ^ p = 0 := by
    rintro ⟨u, v⟩ hnot
    by_contra hne
    have hw : treeWeight G u v ≠ 0 := fun h ↦ hne (by rw [h, zero_mul])
    have hadj : G.Adj u v := by
      by_contra hna; exact hw (treeWeight_of_not_adj hna)
    have hdiff : φ v - φ u ≠ 0 := fun h ↦
      hne (by rw [h, abs_zero, Real.zero_rpow hp.ne', mul_zero])
    have hmem_ball : u ∈ graphBall G o (R : ℝ) ∨ v ∈ graphBall G o (R : ℝ) := by
      by_contra hboth; push Not at hboth
      exact hdiff (by rw [hφ v hboth.2, hφ u hboth.1, sub_zero])
    have hmem_dist : ∀ z ∈ graphBall G o (R : ℝ), G.dist o z ≤ R := fun z hz ↦ by
      exact_mod_cast (mem_graphBall_iff hG.connected (Nat.cast_nonneg R)).mp hz
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with huv | hvu
    · have hdist := (hG.isChild_iff_adj_and_dist_eq.mp huv).2
      have hdu : G.dist o u ≤ R :=
        hmem_ball.elim (hmem_dist u) (fun hv ↦ by have := hmem_dist v hv; omega)
      exact hnot (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨G.dist o u, Finset.mem_range.mpr (by omega),
          (mem_treeLayerEdges_iff hG).mpr ⟨rfl, hdist, hadj⟩⟩))
    · have hdist := (hG.isChild_iff_adj_and_dist_eq.mp hvu).2
      have hdv : G.dist o v ≤ R :=
        hmem_ball.elim (fun hu ↦ by have := hmem_dist u hu; omega) (hmem_dist v)
      exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v, u),
        Finset.mem_biUnion.mpr ⟨G.dist o v, Finset.mem_range.mpr (by omega),
          (mem_treeLayerEdges_iff hG).mpr ⟨rfl, hdist, hadj.symm⟩⟩, rfl⟩))
  have hsum_fwd : ∑ e ∈ E_fwd, treeWeight G e.1 e.2 * |φ e.2 - φ e.1| ^ p =
      ∑ n ∈ Finset.range (R + 1), ∑ e ∈ treeLayerEdges hG o n, |φ e.2 - φ e.1| ^ p := by
    rw [Finset.sum_biUnion hdisj_layers]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [treeWeight_of_adj ((mem_treeLayerEdges_iff hG).mp he).2.2, one_mul]
  have hsum_bwd : ∑ e ∈ E_bwd, treeWeight G e.1 e.2 * |φ e.2 - φ e.1| ^ p =
      ∑ e ∈ E_fwd, treeWeight G e.1 e.2 * |φ e.2 - φ e.1| ^ p := by
    rw [Finset.sum_image (fun a _ b _ h ↦ Prod.swap_inj.mp h)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap, (isEdgeWeight_treeWeight G).symm, abs_sub_comm]
  rw [pEnergy_def, tsum_eq_sum (s := E_fwd ∪ E_bwd) hsupp, Finset.sum_union hdisj_fb, hsum_bwd,
    hsum_fwd]
  ring

private lemma sum_treeLayerEdges_le_pEnergy {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {p : ℝ} (hp : 0 < p) (o : V) (N : ℕ) {Ω : Finset V} {φ : V → ℝ}
    (hφ : φ ∈ dirichletSpace V Ω) :
    ∑ n ∈ Finset.range N, ∑ e ∈ treeLayerEdges hG o n, |φ e.2 - φ e.1| ^ p ≤
      pEnergy (treeWeight G) p φ := by
  let R : ℕ := max N (Ω.sup (G.dist o))
  have hsub_ball : Ω ⊆ graphBall G o (R : ℝ) := fun x hx ↦
    (mem_graphBall_iff hG.connected (Nat.cast_nonneg R)).mpr
      (by exact_mod_cast (Finset.le_sup hx).trans (le_max_right N _))
  have hφ_ball : φ ∈ dirichletSpace V (graphBall G o (R : ℝ)) := fun x hx ↦
    (mem_dirichletSpace_iff.mp hφ) x fun hxΩ ↦ hx (hsub_ball hxΩ)
  rw [pEnergy_treeWeight_eq_sum_layerEdges hG hp o R hφ_ball]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun n _ _ ↦ Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (abs_nonneg _) p

private lemma layer_sum_rpow_le_pEnergy {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {q : ℕ} (hq : 3 ≤ q) (hreg : G.IsRegularOfDegree q) {p : ℝ} (hp : 1 < p)
    (o : V) {N : ℕ} (hN : 1 ≤ N) {Ω : Finset V} {φ : V → ℝ} (hφ : φ ∈ dirichletSpace V Ω)
    (hφo : φ o = 1) (hφN : ∀ y ∈ hG.levelFinset o N, φ y = 0) :
    (∑ n ∈ Finset.range N, ((treeLayerEdges hG o n).card : ℝ) ^ (-(1 / (p - 1)))) ^ (1 - p) ≤
      pEnergy (treeWeight G) p φ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq_nat : 0 < q := by omega
  have hq1_nat : 0 < q - 1 := by omega
  have hN_pos : 0 < ((hG.levelFinset o N).card : ℝ) := by
    have hsucc : N = (N - 1) + 1 := by omega
    rw [hsucc, card_levelFinset_tree_succ hG hreg o (N - 1)]
    positivity
  have htele : ∀ y ∈ hG.levelFinset o N,
      (1 : ℝ) ≤ ∑ n ∈ Finset.range N,
        |φ (pathVert hG o y (n + 1)) - φ (pathVert hG o y n)| := fun y hy ↦ by
    have hsum : ∑ n ∈ Finset.range N, (φ (pathVert hG o y (n + 1)) - φ (pathVert hG o y n)) =
        φ (pathVert hG o y N) - φ (pathVert hG o y 0) :=
      Finset.sum_range_sub (fun i ↦ φ (pathVert hG o y i)) N
    have hdy : G.dist o y = N := hG.mem_levelFinset_iff.mp hy
    calc (1 : ℝ) = |φ (pathVert hG o y N) - φ (pathVert hG o y 0)| := by
          rw [pathVert_zero, ← hdy, pathVert_dist, hφo, hφN y hy, zero_sub, abs_neg, abs_one]
      _ = |∑ n ∈ Finset.range N, (φ (pathVert hG o y (n + 1)) - φ (pathVert hG o y n))| := by
          rw [hsum]
      _ ≤ ∑ n ∈ Finset.range N, |φ (pathVert hG o y (n + 1)) - φ (pathVert hG o y n)| :=
          Finset.abs_sum_le_sum_abs _ _
  have havg : (1 : ℝ) ≤ (1 / ((hG.levelFinset o N).card : ℝ)) *
      ∑ y ∈ hG.levelFinset o N, ∑ n ∈ Finset.range N,
        |φ (pathVert hG o y (n + 1)) - φ (pathVert hG o y n)| := by
    have h1 : ((hG.levelFinset o N).card : ℝ) ≤ ∑ y ∈ hG.levelFinset o N,
        ∑ n ∈ Finset.range N, |φ (pathVert hG o y (n + 1)) - φ (pathVert hG o y n)| := by
      simpa using Finset.sum_le_sum htele
    rw [one_div_mul_eq_div, le_div_iff₀ hN_pos, one_mul]
    exact h1
  rw [sum_levelFinset_path_abs_sub hG hq hreg o hN φ] at havg
  let S : Finset (Σ _ : ℕ, V × V) := (Finset.range N).sigma (treeLayerEdges hG o)
  let f : (Σ _ : ℕ, V × V) → ℝ := fun x ↦ |φ x.2.2 - φ x.2.1|
  let g : (Σ _ : ℕ, V × V) → ℝ := fun x ↦ ((treeLayerEdges hG o x.1).card : ℝ)⁻¹
  have hS_eq : ∑ x ∈ S, f x * g x =
      ∑ n ∈ Finset.range N, ((treeLayerEdges hG o n).card : ℝ)⁻¹ *
        ∑ e ∈ treeLayerEdges hG o n, |φ e.2 - φ e.1| := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := f) (g := g)
    (Real.HolderConjugate.conjExponent hp)
    (fun x _ ↦ abs_nonneg _) (fun x _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [hS_eq] at hholder
  have hF_le : ∑ x ∈ S, f x ^ p ≤ pEnergy (treeWeight G) p φ := by
    rw [Finset.sum_sigma]
    exact sum_treeLayerEdges_le_pEnergy hG hp0 o N hφ
  let A : ℝ := ∑ n ∈ Finset.range N, ((treeLayerEdges hG o n).card : ℝ) ^ (-(1 / (p - 1)))
  have hG_eq : ∑ x ∈ S, g x ^ p.conjExponent = A := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcn : 0 < ((treeLayerEdges hG o n).card : ℝ) := by
      rw [card_treeLayerEdges hG hreg o n]; positivity
    simp only [g, Finset.sum_const, nsmul_eq_mul]
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hcn.le]
    conv_lhs => lhs; rw [← Real.rpow_one ((treeLayerEdges hG o n).card : ℝ)]
    rw [← Real.rpow_add hcn, (Real.HolderConjugate.conjExponent hp).conjugate_eq]
    congr 1; field_simp [hp1.ne']; ring
  have hA_pos : 0 < A := by
    refine Finset.sum_pos (fun n _ ↦ Real.rpow_pos_of_pos ?_ _) ⟨0, Finset.mem_range.mpr hN⟩
    rw [card_treeLayerEdges hG hreg o n]; positivity
  have h1_le : (1 : ℝ) ≤ (pEnergy (treeWeight G) p φ) ^ (1 / p) * A ^ (1 / p.conjExponent) :=
    havg.trans (hholder.trans (mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hF_le
        (one_div_nonneg.mpr hp0.le))
      (congrArg (· ^ (1 / p.conjExponent)) hG_eq).le
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (inv_nonneg.mpr
        (Nat.cast_nonneg _)) _) _)
      (Real.rpow_nonneg (pEnergy_nonneg (isEdgeWeight_treeWeight G).nonneg p φ) _)))
  have hpow := Real.rpow_le_rpow zero_le_one h1_le hp0.le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg (pEnergy_nonneg
    (isEdgeWeight_treeWeight G).nonneg p φ) _) (Real.rpow_nonneg hA_pos.le _),
    ← Real.rpow_mul (pEnergy_nonneg (isEdgeWeight_treeWeight G).nonneg p φ),
    one_div_mul_cancel hp0.ne', Real.rpow_one, ← Real.rpow_mul hA_pos.le,
    show (1 / p.conjExponent) * p = p - 1 by
      rw [(Real.HolderConjugate.conjExponent hp).conjugate_eq]
      field_simp [hp0.ne', hp1.ne']] at hpow
  have hAp_pos : 0 < A ^ (p - 1) := Real.rpow_pos_of_pos hA_pos (p - 1)
  have hdiv : 1 / A ^ (p - 1) ≤ pEnergy (treeWeight G) p φ :=
    (div_le_iff₀ hAp_pos).mpr (by linarith)
  rwa [one_div, ← Real.rpow_neg hA_pos.le, neg_sub] at hdiv

private lemma sum_layerEdges_rpow_eq_geom {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {q : ℕ} (hreg : G.IsRegularOfDegree q) (p : ℝ) (o : V) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((treeLayerEdges hG o n).card : ℝ) ^ (-(1 / (p - 1))) =
      (q : ℝ) ^ (-(1 / (p - 1))) *
        ∑ n ∈ Finset.range N, (((q - 1 : ℕ) : ℝ) ^ (-(1 / (p - 1)))) ^ n := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hq1 : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by positivity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [card_treeLayerEdges hG hreg o n]
  push_cast
  rw [Real.mul_rpow hq0 (pow_nonneg hq1 n), ← Real.rpow_natCast (((q - 1 : ℕ) : ℝ)) n,
    ← Real.rpow_mul hq1, mul_comm (n : ℝ), Real.rpow_mul hq1, Real.rpow_natCast]

private lemma treeCapConst_eq_geom_limit {q : ℕ} (hq : 3 ≤ q) {p : ℝ} (hp : 1 < p) :
    ((q : ℝ) ^ (-(1 / (p - 1))) / (1 - ((q - 1 : ℕ) : ℝ) ^ (-(1 / (p - 1))))) ^ (1 - p) =
      treeCapConst p q := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hbase : 0 < 1 - ((q - 1 : ℕ) : ℝ) ^ (-(1 / (p - 1))) :=
    sub_pos.mpr (sub_one_rpow_lt_one hq hp)
  rw [Real.div_rpow (Real.rpow_nonneg hq0.le _) hbase.le, ← Real.rpow_mul hq0.le,
    show -(1 / (p - 1)) * (1 - p) = 1 by field_simp [hp1]; ring, Real.rpow_one,
    div_eq_mul_inv, ← Real.rpow_neg hbase.le, neg_sub, treeCapConst_def]

/-- Uniform point $p$-capacity lower bound on any locally finite $q$-regular tree (`q ≥ 3`,
`p > 1`): `c_{p,q} ≤ Cap_p(o, Ω)` for every finite subset `Ω` and every `o ∈ Ω`. -/
theorem treeCapConst_le_pointCap {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    {q : ℕ} (hq : 3 ≤ q) (hreg : G.IsRegularOfDegree q) {p : ℝ} (hp : 1 < p)
    {Ω : Finset V} {o : V} (ho : o ∈ Ω) :
    treeCapConst p q ≤ pointCap (treeWeight G) p Ω o := by
  refine le_pointCap_of_forall ho fun φ hφ hφo ↦ ?_
  let N : ℕ := Ω.sup (G.dist o) + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hφN : ∀ y ∈ hG.levelFinset o N, φ y = 0 := fun y hy ↦ by
    refine mem_dirichletSpace_iff.mp hφ y fun hyΩ ↦ ?_
    have hdy := hG.mem_levelFinset_iff.mp hy
    have hsup := Finset.le_sup (f := G.dist o) hyΩ
    omega
  have hlow := layer_sum_rpow_le_pEnergy hG hq hreg hp o hN hφ hφo hφN
  let r : ℝ := ((q - 1 : ℕ) : ℝ) ^ (-(1 / (p - 1)))
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hr_lt : r < 1 := sub_one_rpow_lt_one hq hp
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have hgeom_le : ∑ n ∈ Finset.range N, r ^ n ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr h1r.le) (sub_le_self 1 (pow_nonneg hr_nn N))
  have hq0_nat : 0 < q := by omega
  have hq1_nat : 0 < q - 1 := by omega
  have hA_pos : 0 < ∑ n ∈ Finset.range N, ((treeLayerEdges hG o n).card : ℝ) ^ (-(1 / (p - 1))) :=
    Finset.sum_pos (fun n _ ↦ Real.rpow_pos_of_pos
      (by rw [card_treeLayerEdges hG hreg o n]; positivity) _) ⟨0, Finset.mem_range.mpr hN⟩
  have hA_le : ∑ n ∈ Finset.range N, ((treeLayerEdges hG o n).card : ℝ) ^ (-(1 / (p - 1))) ≤
      (q : ℝ) ^ (-(1 / (p - 1))) / (1 - r) := by
    rw [sum_layerEdges_rpow_eq_geom hG hreg p o N, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hgeom_le (Real.rpow_nonneg (by positivity) _)
  have hrpow_le := Real.rpow_le_rpow_of_nonpos hA_pos hA_le (by linarith : 1 - p ≤ 0)
  rw [treeCapConst_eq_geom_limit hq hp] at hrpow_le
  exact hrpow_le.trans hlow

/-- Uniform capacitary radius upper bound on any locally finite $q$-regular tree (`q ≥ 3`,
`p > 1`): `ℛ_p(Ω) ≤ c_{p,q}⁻¹` for every nonempty finite subset `Ω`. -/
theorem prop_tree_cap {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    {q : ℕ} (hq : 3 ≤ q) (hreg : G.IsRegularOfDegree q) {p : ℝ} (hp : 1 < p)
    {Ω : Finset V} (hΩ : Ω.Nonempty) :
    capRadius (treeWeight G) p Ω ≤ (treeCapConst p q)⁻¹ :=
  capRadius_le_inv_of_forall hΩ (treeWeight G) p (treeCapConst_pos hq hp)
    fun _ ho ↦ treeCapConst_le_pointCap hG hq hreg hp ho

/-- Uniform Lyapunov-type inequality on any locally finite $q$-regular tree (`q ≥ 3`, `p > 1`)
with counting measure and unit edge weights: any nontrivial Dirichlet solution `u` with
potential `w` on a nonempty finite domain `Ω` satisfies `c_{p,q} ≤ ‖w₊‖_{ℓ^1(Ω)}`. -/
theorem thm_tree_lyap {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    {q : ℕ} (hq : 3 ≤ q) (hreg : G.IsRegularOfDegree q) {p : ℝ} (hp : 1 < p)
    {Ω : Finset V} (hΩ : Ω.Nonempty) {w u : V → ℝ}
    (hsol : IsDirichletSol G (treeWeight G) (fun _ ↦ 1) p Ω w u) (hu_ne : u ≠ 0) :
    treeCapConst p q ≤ lpNorm (fun _ ↦ 1) Ω 1 (fun x ↦ posPart (w x)) := by
  have hinf : Infinite V := infinite_of_isRegularOfDegree_tree hG hq hreg
  have hcap_pos : 0 < capRadius (treeWeight G) p Ω :=
    capRadius_pos hG.connected (isEdgeWeight_treeWeight G) hp hΩ
  have hinv : treeCapConst p q ≤ (capRadius (treeWeight G) p Ω)⁻¹ := by
    have hle := inv_anti₀ hcap_pos (prop_tree_cap hG hq hreg hp hΩ)
    rwa [inv_inv] at hle
  exact hinv.trans (lyapunov_capRadius hG.connected (isEdgeWeight_treeWeight G)
    (fun _ ↦ zero_lt_one) hp hΩ hsol hu_ne)

/-- Exact point $p$-capacity of the center `o` in a ball `B(o, R)` (`R : ℕ`) on a locally finite
$q$-regular tree (`q ≥ 3`, `p > 1`). -/
theorem pointCap_graphBall_tree_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {q : ℕ} (hq : 3 ≤ q) (hreg : G.IsRegularOfDegree q) {p : ℝ} (hp : 1 < p)
    (o : V) (R : ℕ) :
    pointCap (treeWeight G) p (graphBall G o (R : ℝ)) o =
      (∑ n ∈ Finset.range (R + 1),
        ((treeLayerEdges hG o n).card : ℝ) ^ (-(1 / (p - 1)))) ^ (1 - p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  let a : ℕ → ℝ := fun k ↦ ((treeLayerEdges hG o k).card : ℝ) ^ (-(1 / (p - 1)))
  let A_R : ℝ := ∑ k ∈ Finset.range (R + 1), a k
  have hq0_nat : 0 < q := by omega
  have hq1_nat : 0 < q - 1 := by omega
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by
    dsimp only [a]; rw [card_treeLayerEdges hG hreg o k]; positivity
  have hA_pos : 0 < A_R :=
    Finset.sum_pos (fun k _ ↦ ha_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos R)⟩
  refine le_antisymm ?_ ?_
  · let ψ : V → ℝ := fun x ↦
      if G.dist o x ≤ R then (∑ k ∈ Finset.Icc (G.dist o x) R, a k) / A_R else 0
    have hψ_mem : ψ ∈ dirichletSpace V (graphBall G o (R : ℝ)) := fun x hx ↦ by
      have hgt : ¬ G.dist o x ≤ R := fun hle ↦
        hx ((mem_graphBall_iff hG.connected (Nat.cast_nonneg R)).mpr (by exact_mod_cast hle))
      simp [ψ, hgt]
    have hψo : ψ o = 1 := by
      have hIcc : Finset.Icc 0 R = Finset.range (R + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and]; omega
      simp only [ψ, G.dist_self, Nat.zero_le, ↓reduceIte, hIcc]
      exact div_self hA_pos.ne'
    have hψ_diff : ∀ n ∈ Finset.range (R + 1), ∀ e ∈ treeLayerEdges hG o n,
        |ψ e.2 - ψ e.1| = a n / A_R := by
      intro n hn e he
      have hn_le : n ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      obtain ⟨hd1, hd2, _⟩ := (mem_treeLayerEdges_iff hG).mp he
      have hIcc : Finset.Icc n R = insert n (Finset.Icc (n + 1) R) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn_not : n ∉ Finset.Icc (n + 1) R := by simp
      have hsum_ins : ∑ k ∈ Finset.Icc n R, a k = a n + ∑ k ∈ Finset.Icc (n + 1) R, a k := by
        rw [hIcc, Finset.sum_insert hn_not]
      have hdiff : ψ e.1 - ψ e.2 = a n / A_R := by
        dsimp only [ψ]
        rw [hd1, hd2]
        by_cases hlt : n + 1 ≤ R
        · simp only [hn_le, ↓reduceIte, hlt, ← sub_div, hsum_ins, add_sub_cancel_right]
        · have h_empty : Finset.Icc (n + 1) R = ∅ := by ext k; simp; omega
          simp only [hn_le, ↓reduceIte, hlt, sub_zero, hsum_ins, h_empty, Finset.sum_empty,
            add_zero]
      rw [abs_sub_comm, hdiff, abs_of_pos (div_pos (ha_pos n) hA_pos)]
    have hE_eq : pEnergy (treeWeight G) p ψ = A_R ^ (1 - p) := by
      rw [pEnergy_treeWeight_eq_sum_layerEdges hG hp0 o R hψ_mem]
      calc ∑ n ∈ Finset.range (R + 1), ∑ e ∈ treeLayerEdges hG o n, |ψ e.2 - ψ e.1| ^ p
          = ∑ n ∈ Finset.range (R + 1), ∑ _e ∈ treeLayerEdges hG o n, (a n / A_R) ^ p :=
            Finset.sum_congr rfl fun n hn ↦
              Finset.sum_congr rfl fun e he ↦ by rw [hψ_diff n hn e he]
        _ = ∑ n ∈ Finset.range (R + 1), ((treeLayerEdges hG o n).card : ℝ) * (a n / A_R) ^ p :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (A_R ^ p)⁻¹ * ∑ n ∈ Finset.range (R + 1),
              ((treeLayerEdges hG o n).card : ℝ) * a n ^ p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Real.div_rpow (ha_pos n).le hA_pos.le, div_eq_mul_inv]; ring
        _ = (A_R ^ p)⁻¹ * A_R := by
            congr 1
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have hc_pos : 0 < ((treeLayerEdges hG o n).card : ℝ) := by
              rw [card_treeLayerEdges hG hreg o n]; positivity
            dsimp only [a]
            rw [← Real.rpow_mul hc_pos.le]
            conv_lhs => lhs; rw [← Real.rpow_one ((treeLayerEdges hG o n).card : ℝ)]
            rw [← Real.rpow_add hc_pos]
            congr 1; field_simp [hp1]; ring
        _ = A_R ^ (1 - p) := by
            rw [← Real.rpow_neg hA_pos.le]
            conv_lhs => rhs; rw [← Real.rpow_one A_R]
            rw [← Real.rpow_add hA_pos, neg_add_eq_sub]
    exact hE_eq ▸ pointCap_le_pEnergy (isEdgeWeight_treeWeight G).nonneg p hψ_mem hψo
  · refine le_pointCap_of_forall (self_mem_graphBall G o (Nat.cast_nonneg R)) fun φ hφ hφo ↦ ?_
    have hφ_next : ∀ y ∈ hG.levelFinset o (R + 1), φ y = 0 := fun y hy ↦ by
      refine mem_dirichletSpace_iff.mp hφ y fun hyB ↦ ?_
      have hdy := hG.mem_levelFinset_iff.mp hy
      have hle := (mem_graphBall_iff hG.connected (Nat.cast_nonneg R)).mp hyB
      have hnat : G.dist o y ≤ R := by exact_mod_cast hle
      omega
    exact layer_sum_rpow_le_pEnergy hG hq hreg hp o (Nat.succ_pos R) hφ hφo hφ_next

/-- Sharpness of the uniform Lyapunov constant `treeCapConst p q` on any locally finite
$q$-regular tree (`q ≥ 3`, `p > 1`): for every `C_star > c_{p,q}` and sufficiently large balls
`B(o, R)`, there exists a nonnegative potential `w_R` and a nontrivial Dirichlet solution `u_R`
with `‖w_R‖_{ℓ^1(B(o, R))} < C_star`. -/
theorem prop_tree_sharp {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    {q : ℕ} (hq : 3 ≤ q) (hreg : G.IsRegularOfDegree q) (o : V) {p C_star : ℝ} (hp : 1 < p)
    (hC : treeCapConst p q < C_star) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
      ∃ w_R u_R : V → ℝ,
        (∀ x, 0 ≤ w_R x) ∧
        IsDirichletSol G (treeWeight G) (fun _ ↦ 1) p (graphBall G o (R : ℝ)) w_R u_R ∧
        u_R ≠ 0 ∧
        lpNorm (fun _ ↦ 1) (graphBall G o (R : ℝ)) 1 w_R < C_star := by
  classical
  have hinf : Infinite V := infinite_of_isRegularOfDegree_tree hG hq hreg
  have hp0 : 0 < p := zero_lt_one.trans hp
  let r : ℝ := ((q - 1 : ℕ) : ℝ) ^ (-(1 / (p - 1)))
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hr_lt : r < 1 := sub_one_rpow_lt_one hq hp
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have hpow_tend : Filter.Tendsto (fun R : ℕ ↦ r ^ (R + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).comp (Filter.tendsto_add_atTop_nat 1)
  have hgeom_tend : Filter.Tendsto (fun R : ℕ ↦ ∑ n ∈ Finset.range (R + 1), r ^ n)
      Filter.atTop (nhds (1 / (1 - r))) := by
    simp_rw [geom_sum_eq hr_lt.ne]
    have heq : (fun R : ℕ ↦ (r ^ (R + 1) - 1) / (r - 1)) =
        fun R : ℕ ↦ (1 - r ^ (R + 1)) / (1 - r) := funext fun R ↦ by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [heq]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_tend).div_const (1 - r)
  have hA_tend : Filter.Tendsto (fun R : ℕ ↦
      ∑ n ∈ Finset.range (R + 1), ((treeLayerEdges hG o n).card : ℝ) ^ (-(1 / (p - 1))))
      Filter.atTop (nhds ((q : ℝ) ^ (-(1 / (p - 1))) / (1 - r))) := by
    simp_rw [sum_layerEdges_rpow_eq_geom hG hreg p o]
    simpa [r, div_eq_mul_inv] using hgeom_tend.const_mul ((q : ℝ) ^ (-(1 / (p - 1))))
  have hlim_pos : 0 < (q : ℝ) ^ (-(1 / (p - 1))) / (1 - r) :=
    div_pos (Real.rpow_pos_of_pos hq0 _) h1r
  have hcap_tend : Filter.Tendsto
      (fun R : ℕ ↦ pointCap (treeWeight G) p (graphBall G o (R : ℝ)) o)
      Filter.atTop (nhds (treeCapConst p q)) := by
    simp_rw [pointCap_graphBall_tree_eq hG hq hreg hp o]
    have hrpow_cont : ContinuousAt (fun t : ℝ ↦ t ^ (1 - p))
        ((q : ℝ) ^ (-(1 / (p - 1))) / (1 - r)) :=
      Real.continuousAt_rpow_const _ _ (Or.inl hlim_pos.ne')
    rw [← treeCapConst_eq_geom_limit hq hp]
    exact hrpow_cont.tendsto.comp hA_tend
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hcap_tend.eventually (Iio_mem_nhds hC))
  refine ⟨max (N₀ : ℝ) 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun R hR ↦ ?_⟩
  have hRN : N₀ ≤ R := by exact_mod_cast (le_max_left (N₀ : ℝ) 2).trans hR
  let Ω_R : Finset V := graphBall G o (R : ℝ)
  have ho_mem : o ∈ Ω_R := self_mem_graphBall G o (Nat.cast_nonneg R)
  obtain ⟨u_R, hu_mem, hu_ne, _, _, hu_pde⟩ := localizedEigenvalue_attained
    (ω := treeWeight G) (μ := fun _ ↦ 1) hG.connected (isEdgeWeight_treeWeight G)
    (fun _ ↦ zero_lt_one) hp (Finset.singleton_nonempty o) (Finset.singleton_subset_iff.mpr ho_mem)
  let lam : ℝ := localizedEigenvalue (treeWeight G) (fun _ ↦ 1) p Ω_R {o}
  let w_R : V → ℝ := fun x ↦ lam * (if x = o then 1 else 0)
  have hlam_nn : 0 ≤ lam :=
    localizedEigenvalue_nonneg (isEdgeWeight_treeWeight G).nonneg _ _ _ _
  have hw_nn : ∀ x, 0 ≤ w_R x := fun x ↦ by
    dsimp only [w_R]; split_ifs <;> [exact mul_nonneg hlam_nn zero_le_one; simp]
  have hsol : IsDirichletSol G (treeWeight G) (fun _ ↦ 1) p Ω_R w_R u_R := by
    rw [isDirichletSol_iff]
    refine ⟨hu_mem, fun x hx ↦ ?_⟩
    rw [hu_pde x hx]
    by_cases hxo : x = o <;> simp [w_R, lam, hxo]
  have hnorm_eq : lpNorm (fun _ ↦ 1) Ω_R 1 w_R =
      pointCap (treeWeight G) p Ω_R o := by
    have hlam_eq : lam = pointCap (treeWeight G) p Ω_R o := by
      dsimp only [lam]
      rw [localizedEigenvalue_singleton_eq_pointCap_div
        (isEdgeWeight_treeWeight G).nonneg hp0 ho_mem zero_lt_one, div_one]
    rw [lpNorm_def, one_div_one, Real.rpow_one, ← hlam_eq]
    have hsum : ∑ x ∈ Ω_R, (1 : ℝ) * |w_R x| ^ (1 : ℝ) = ∑ x ∈ Ω_R, w_R x :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [one_mul, abs_of_nonneg (hw_nn x), Real.rpow_one]
    rw [hsum, Finset.sum_eq_single o
      (fun x _ hx ↦ by simp [w_R, hx]) (fun h ↦ absurd ho_mem h)]
    simp [w_R]
  exact ⟨w_R, u_R, hw_nn, hsol, hu_ne, hnorm_eq ▸ hN₀ R hRN⟩

/-- Concrete uniform capacitary radius upper bound on the canonical $q$-regular tree
`regularTreeGraph q`. -/
theorem prop_tree_cap_regularTree {q : ℕ} (hq : 3 ≤ q) {p : ℝ} (hp : 1 < p)
    {Ω : Finset (RegularTreeVertex q)} (hΩ : Ω.Nonempty) :
    capRadius (treeWeight (regularTreeGraph q)) p Ω ≤ (treeCapConst p q)⁻¹ :=
  prop_tree_cap (isTree_regularTreeGraph q) hq (isRegularOfDegree_regularTreeGraph hq) hp hΩ

/-- Concrete uniform Lyapunov-type inequality on the canonical $q$-regular tree
`regularTreeGraph q`. -/
theorem thm_tree_lyap_regularTree {q : ℕ} (hq : 3 ≤ q) {p : ℝ} (hp : 1 < p)
    {Ω : Finset (RegularTreeVertex q)} (hΩ : Ω.Nonempty) {w u : RegularTreeVertex q → ℝ}
    (hsol : IsDirichletSol (regularTreeGraph q) (treeWeight (regularTreeGraph q))
      (fun _ ↦ 1) p Ω w u) (hu_ne : u ≠ 0) :
    treeCapConst p q ≤ lpNorm (fun _ ↦ 1) Ω 1 (fun x ↦ posPart (w x)) :=
  thm_tree_lyap (isTree_regularTreeGraph q) hq (isRegularOfDegree_regularTreeGraph hq)
    hp hΩ hsol hu_ne

/-- Concrete sharpness of the uniform Lyapunov constant on the canonical $q$-regular tree
`regularTreeGraph q`, establishing non-vacuity and optimality on $\mathbb{T}_q$. -/
theorem prop_tree_sharp_regularTree {q : ℕ} (hq : 3 ≤ q) (o : RegularTreeVertex q)
    {p C_star : ℝ} (hp : 1 < p) (hC : treeCapConst p q < C_star) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
      ∃ w_R u_R : RegularTreeVertex q → ℝ,
        (∀ x, 0 ≤ w_R x) ∧
        IsDirichletSol (regularTreeGraph q) (treeWeight (regularTreeGraph q))
          (fun _ ↦ 1) p (graphBall (regularTreeGraph q) o (R : ℝ)) w_R u_R ∧
        u_R ≠ 0 ∧
        lpNorm (fun _ ↦ 1) (graphBall (regularTreeGraph q) o (R : ℝ)) 1 w_R < C_star :=
  prop_tree_sharp (isTree_regularTreeGraph q) hq (isRegularOfDegree_regularTreeGraph hq) o hp hC

end RegularTreeCapacityAndLyapunov

end Papers.arxiv_2607_08405
