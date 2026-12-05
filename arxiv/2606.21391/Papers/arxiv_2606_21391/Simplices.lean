module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Martin Kružík, Stephan Weis,
   "Extreme points and faces in the moment problem", arXiv:2606.21391 (v1),
   https://arxiv.org/abs/2606.21391v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Straszewicz
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Algebra.VectorLattice.RieszDecomposition
import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Choquet Simplices, Linearly Compact Convex Sets, and Neighborliness

This module formalizes the convex-geometric foundations for finitely constrained moment problems in
an arbitrary real vector space $V$ (carrying no ambient topology), proved under standard Lean
axioms:

1. **Linearly compact convex sets and finite-dimensional compactness**: `IsLinearlyCompact`, its
   one-dimensional parameter-slice characterization (`isLinearlyCompact_iff_isCompact_preimage`),
   invariance under injective affine preimages (`IsLinearlyCompact.affine_preimage_of_injective`),
   Kendall's finite-dimensional compactness theorem
   (`IsLinearlyCompact.isCompact_of_finiteDimensional`), and the resulting topology-free
   Minkowski extreme-point hull identity (`IsLinearlyCompact.convexHull_extremePoints_eq`) for
   linearly compact sets of finite affine dimension.
2. **$k$-neighborly convex sets**: `IsNeighborly`, monotonicity in $k$ (`IsNeighborly.mono_le`),
   and faciality of convex hulls of indexed tuples of at most $k$ extreme points
   (`IsNeighborly.isConvexFace_convexHull_range`).
3. **Choquet simplices and $k$-simplices**: the homogenized cone `homogenizedCone` in
   $V \times \mathbb{R}$ ordered by `coneLe`, order-theoretic joins and meets (`IsConeLUB`,
   `IsConeGLB`), `IsChoquetSimplex`, the partial-order and `Lattice` equivalence on nonempty convex
   sets (`homogenizedConePartialOrder`, `isChoquetSimplex_iff_exists_lattice`,
   `isChoquetSimplex_iff_nonempty_lattice`), and finite affinely independent $k$-simplices
   (`IsKSimplex`, `IsKSimplex.isChoquetSimplex`).
4. **Basic convexity permanence properties of simplices and faces**:
   - convex hulls of arbitrary subsets of extreme points of a Choquet simplex are convex faces, and
     every Choquet simplex is $k$-neighborly for all $k$
     (`IsChoquetSimplex.isConvexFace_convexHull_of_subset_extremePoints`,
     `IsChoquetSimplex.isNeighborly`);
   - every Choquet simplex is linearly compact (`IsChoquetSimplex.isLinearlyCompact`);
   - convex faces inherit being a Choquet simplex, being $k$-neighborly, and being linearly compact
     (`IsChoquetSimplex.of_isConvexFace`, `IsNeighborly.of_isConvexFace`,
     `IsLinearlyCompact.of_isConvexFace`).

## Main declarations

* `Papers.arxiv_2606_21391.IsLinearlyCompact`,
  `Papers.arxiv_2606_21391.isLinearlyCompact_iff_isCompact_preimage`,
  `Papers.arxiv_2606_21391.IsLinearlyCompact.isCompact_of_finiteDimensional`,
  `Papers.arxiv_2606_21391.IsLinearlyCompact.convexHull_extremePoints_eq`
* `Papers.arxiv_2606_21391.IsNeighborly`, `Papers.arxiv_2606_21391.IsNeighborly.mono_le`,
  `Papers.arxiv_2606_21391.IsNeighborly.isConvexFace_convexHull_range`
* `Papers.arxiv_2606_21391.homogenizedCone`, `Papers.arxiv_2606_21391.coneLe`,
  `Papers.arxiv_2606_21391.IsConeLUB`, `Papers.arxiv_2606_21391.IsConeGLB`,
  `Papers.arxiv_2606_21391.IsChoquetSimplex`, `Papers.arxiv_2606_21391.IsKSimplex`,
  `Papers.arxiv_2606_21391.homogenizedConePartialOrder`,
  `Papers.arxiv_2606_21391.isChoquetSimplex_iff_exists_lattice`,
  `Papers.arxiv_2606_21391.isChoquetSimplex_iff_nonempty_lattice`,
  `Papers.arxiv_2606_21391.IsKSimplex.isChoquetSimplex`
* `Papers.arxiv_2606_21391.IsChoquetSimplex.isConvexFace_convexHull_of_subset_extremePoints`,
  `Papers.arxiv_2606_21391.IsChoquetSimplex.isNeighborly`,
  `Papers.arxiv_2606_21391.IsChoquetSimplex.isLinearlyCompact`,
  `Papers.arxiv_2606_21391.IsChoquetSimplex.of_isConvexFace`,
  `Papers.arxiv_2606_21391.IsNeighborly.of_isConvexFace`,
  `Papers.arxiv_2606_21391.IsLinearlyCompact.of_isConvexFace`,
  `Papers.arxiv_2606_21391.exists_euclidean_two_simplex_choquet_linearlyCompact_neighborly`

## Source correspondence

Read against
`2026-06-19T15-Extreme-points-and-faces-in-the-moment-problem.tex`
(Section 3, lines 558–577 and 669–723):
* Linear compactness, $k$-neighborliness, and Kendall's step in Proposition `\label{pro:ext-fin}`
  (lines 558–577, 604): `IsLinearlyCompact`, `isLinearlyCompact_iff_isCompact_preimage`,
  `IsLinearlyCompact.isCompact_of_finiteDimensional`,
  `IsLinearlyCompact.convexHull_extremePoints_eq`, `IsNeighborly`.
* Definition `\label{def:simplex}` (lines 669–680): `homogenizedCone`, `coneLe`, `IsConeLUB`,
  `IsConeGLB`, `IsChoquetSimplex`, `homogenizedConePartialOrder`,
  `isChoquetSimplex_iff_exists_lattice`, `isChoquetSimplex_iff_nonempty_lattice`, `IsKSimplex`,
  `IsKSimplex.isChoquetSimplex`.
* Lemma `\label{lem:basic-convexity}` (lines 697–723): (1)
  `IsChoquetSimplex.isConvexFace_convexHull_of_subset_extremePoints`,
  `IsChoquetSimplex.isNeighborly`; (2) `IsChoquetSimplex.isLinearlyCompact`; (3a)
  `IsChoquetSimplex.of_isConvexFace`; (3b) `IsNeighborly.of_isConvexFace`; (3c)
  `IsLinearlyCompact.of_isConvexFace`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology

namespace Papers.arxiv_2606_21391

/-! ### Section 1: Linearly Compact Convex Sets and Finite-Dimensional Compactness -/

section LinearlyCompact

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A subset $K \subseteq V$ of a real vector space is *linearly compact* if $K$ is convex and
every affine line meeting $K$ intersects $K$ in a closed line segment `segment ℝ a b` (possibly
degenerate with $a = b$). -/
def IsLinearlyCompact (K : Set V) : Prop :=
  Convex ℝ K ∧ ∀ p v : V, v ≠ 0 → ({x : V | ∃ t : ℝ, p + t • v = x} ∩ K).Nonempty →
    ∃ a b : V, {x : V | ∃ t : ℝ, p + t • v = x} ∩ K = segment ℝ a b

theorem isLinearlyCompact_def {K : Set V} :
    IsLinearlyCompact K ↔
      Convex ℝ K ∧ ∀ p v : V, v ≠ 0 → ({x : V | ∃ t : ℝ, p + t • v = x} ∩ K).Nonempty →
        ∃ a b : V, {x : V | ∃ t : ℝ, p + t • v = x} ∩ K = segment ℝ a b :=
  Iff.rfl

@[simp, grind =]
theorem isLinearlyCompact_iff {K : Set V} :
    IsLinearlyCompact K ↔
      Convex ℝ K ∧ ∀ p v : V, v ≠ 0 → ({x : V | ∃ t : ℝ, p + t • v = x} ∩ K).Nonempty →
        ∃ a b : V, {x : V | ∃ t : ℝ, p + t • v = x} ∩ K = segment ℝ a b :=
  Iff.rfl

/-- Every linearly compact set is convex. -/
theorem IsLinearlyCompact.convex {K : Set V} (hK : IsLinearlyCompact K) : Convex ℝ K :=
  hK.1

/-- The empty set is linearly compact. -/
theorem isLinearlyCompact_empty : IsLinearlyCompact (∅ : Set V) :=
  ⟨convex_empty, fun _ _ _ hne ↦ False.elim (by simp at hne)⟩

private lemma affine_smul_add {a b : ℝ} (hab : a + b = 1) (q v₁ v₂ : V) :
    q + (a • v₁ + b • v₂) = a • (q + v₁) + b • (q + v₂) := by
  have hq : a • q + b • q = q := by rw [← add_smul, hab, one_smul]
  calc
    q + (a • v₁ + b • v₂) = (a • q + b • q) + (a • v₁ + b • v₂) := by rw [hq]
    _ = a • (q + v₁) + b • (q + v₂) := by simp only [smul_add]; abel

private lemma convex_setOf_add_smul_mem {K : Set V} (hK : Convex ℝ K) (x v : V) :
    Convex ℝ {t : ℝ | x + t • v ∈ K} := fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ by
  change x + (a • s₁ + b • s₂) • v ∈ K
  rw [add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul, affine_smul_add hab]
  exact hK hs₁ hs₂ ha hb hab

private lemma image_add_smul_segment (q v : V) (t₁ t₂ : ℝ) :
    (fun t : ℝ ↦ q + t • v) '' segment ℝ t₁ t₂ = segment ℝ (q + t₁ • v) (q + t₂ • v) := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    dsimp only
    rw [add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul, affine_smul_add hab]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a • t₁ + b • t₂, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    dsimp only
    rw [add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul, affine_smul_add hab]

/-- Parameter-slice characterization of linear compactness: $K$ is linearly compact if and only if
$K$ is convex and, for every $x \in K$ and nonzero direction $v \neq 0$, the one-dimensional slice
$\{t \in \mathbb{R} \mid x + t \cdot v \in K\}$ is compact in $\mathbb{R}$. -/
theorem isLinearlyCompact_iff_isCompact_preimage {K : Set V} :
    IsLinearlyCompact K ↔
      Convex ℝ K ∧ ∀ x ∈ K, ∀ v : V, v ≠ 0 → IsCompact {t : ℝ | x + t • v ∈ K} := by
  refine ⟨fun ⟨hconv, hline⟩ ↦ ⟨hconv, fun x hx v hv ↦ ?_⟩, fun ⟨hconv, hcomp⟩ ↦ ⟨hconv, ?_⟩⟩
  · let L : Set V := {y : V | ∃ t : ℝ, x + t • v = y}
    obtain ⟨a, b, hseg⟩ := hline x v hv ⟨x, ⟨0, by simp⟩, hx⟩
    have haL : a ∈ L := (hseg.symm ▸ left_mem_segment ℝ a b).1
    have hbL : b ∈ L := (hseg.symm ▸ right_mem_segment ℝ a b).1
    obtain ⟨t₁, rfl⟩ := haL; obtain ⟨t₂, rfl⟩ := hbL
    have hf_inj : Function.Injective (fun t : ℝ ↦ x + t • v) := fun s t hst ↦
      sub_eq_zero.mp ((smul_eq_zero.mp
        (by rw [sub_smul, sub_eq_zero]; exact add_left_cancel hst)).resolve_right hv)
    have hset : {t : ℝ | x + t • v ∈ K} = segment ℝ t₁ t₂ := by
      ext t; change x + t • v ∈ K ↔ t ∈ segment ℝ t₁ t₂
      have h1 : x + t • v ∈ K ↔ x + t • v ∈ L ∩ K := ⟨fun ht ↦ ⟨⟨t, rfl⟩, ht⟩, fun ht ↦ ht.2⟩
      rw [h1, hseg, ← image_add_smul_segment x v t₁ t₂]
      exact ⟨fun ⟨s, hs, hsf⟩ ↦ hf_inj hsf ▸ hs, fun ht ↦ ⟨t, ht, rfl⟩⟩
    rw [hset, segment_eq_uIcc]
    exact isCompact_uIcc
  · rintro p v hv ⟨x₀, ⟨t₀, rfl⟩, hx₀⟩
    let q : V := p + t₀ • v
    let I : Set ℝ := {s : ℝ | q + s • v ∈ K}
    have hI_comp : IsCompact I := hcomp q hx₀ v hv
    have hI_ne : I.Nonempty := ⟨0, by simpa [I, q] using hx₀⟩
    have hαI : sInf I ∈ I := hI_comp.sInf_mem hI_ne
    have hβI : sSup I ∈ I := hI_comp.sSup_mem hI_ne
    have hI_eq : I = segment ℝ (sInf I) (sSup I) := by
      rw [segment_eq_Icc (csInf_le hI_comp.bddBelow hβI)]
      exact Subset.antisymm
        (fun s hs ↦ ⟨csInf_le hI_comp.bddBelow hs, le_csSup hI_comp.bddAbove hs⟩)
        ((convex_setOf_add_smul_mem hconv q v).ordConnected.out hαI hβI)
    refine ⟨q + sInf I • v, q + sSup I • v, ?_⟩
    rw [← image_add_smul_segment q v, ← hI_eq]
    ext y; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_image, I, q]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨t, rfl⟩, hyK⟩
      have heq : (p + t₀ • v) + (t - t₀) • v = p + t • v := by rw [sub_smul]; abel
      exact ⟨t - t₀, heq.symm ▸ hyK, heq⟩
    · rintro ⟨s, hsK, rfl⟩
      exact ⟨⟨t₀ + s, by rw [add_smul, add_assoc]⟩, hsK⟩

/-- Preimages of linearly compact sets under injective affine maps are linearly compact. -/
theorem IsLinearlyCompact.affine_preimage_of_injective
    {W : Type*} [AddCommGroup W] [Module ℝ W] {K : Set V}
    (hK : IsLinearlyCompact K) {f : W →ᵃ[ℝ] V} (hf : Function.Injective f) :
    IsLinearlyCompact (f ⁻¹' K) := by
  rw [isLinearlyCompact_iff_isCompact_preimage] at hK ⊢
  refine ⟨hK.1.affine_preimage f, fun x hx w hw ↦ ?_⟩
  have hf_add : ∀ u : W, f (x + u) = f x + f.linear u := fun u ↦ by
    have h := f.map_vadd x u
    simpa only [vadd_eq_add, add_comm] using h
  have hlin_ne : f.linear w ≠ 0 := fun h0 ↦ by
    have heq : x + w = x + 0 := hf (by rw [hf_add w, h0, add_zero, add_zero])
    exact hw (add_left_cancel heq)
  have hset : {t : ℝ | x + t • w ∈ f ⁻¹' K} = {t : ℝ | f x + t • f.linear w ∈ K} := by
    ext t
    change f (x + t • w) ∈ K ↔ f x + t • f.linear w ∈ K
    rw [hf_add (t • w), map_smul]
  exact hset ▸ hK.2 (f x) hx (f.linear w) hlin_ne

/-- Helper for finite-dimensional compactness: a convex set containing `0` and spanning a
finite-dimensional real normed space contains an open metric ball. -/
private lemma exists_ball_subset_of_span_eq_top
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {F₀ : Set W} (hconv : Convex ℝ F₀) (h0 : (0 : W) ∈ F₀) (hspan : Submodule.span ℝ F₀ = ⊤) :
    ∃ x₀ ∈ F₀, ∃ r : ℝ, 0 < r ∧ Metric.ball x₀ r ⊆ F₀ := by
  classical
  obtain ⟨B, hBF₀, hspanB, hlinB⟩ := exists_linearIndependent ℝ F₀
  let _ : Fintype B := Set.Finite.fintype hlinB.finite
  let b : Module.Basis B ℝ W := Module.Basis.mk hlinB (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspanB, hspan])
  have hb_mem : ∀ i : B, b i ∈ F₀ := fun i ↦ hBF₀ (by simp [b])
  let c : ℝ := ((Fintype.card B : ℝ) + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  let x₀ : W := ∑ i : B, c • b i
  let coord : W →ₗ[ℝ] (B → ℝ) := b.equivFun.toLinearMap
  have hcoord_cont : Continuous coord := coord.continuous_of_finiteDimensional
  let U : Set W := (⋂ i : B, {w : W | 0 < coord w i}) ∩ {w : W | ∑ i : B, coord w i < 1}
  have hU_open : IsOpen U :=
    (isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const ((continuous_apply i).comp hcoord_cont)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hx₀_coord : ∀ i : B, coord x₀ i = c := fun i ↦ by
    change b.repr x₀ i = c
    simp [x₀, map_sum, map_smul, b.repr_self, Finsupp.single_apply]
  have hx₀U : x₀ ∈ U := by
    refine ⟨mem_iInter.mpr fun i ↦ by simp [hx₀_coord i, hc_pos], ?_⟩
    simp only [Set.mem_ofPred_eq, hx₀_coord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hden : 0 < (Fintype.card B : ℝ) + 1 := by positivity
    dsimp only [c]
    rw [mul_inv_lt_iff₀ hden, one_mul]
    linarith
  have hU_sub : U ⊆ F₀ := by
    intro w hw
    let wt : Option B → ℝ := fun o ↦ Option.casesOn o (1 - ∑ i : B, coord w i) (fun i ↦ coord w i)
    let pt : Option B → W := fun o ↦ Option.casesOn o 0 (fun i ↦ b i)
    have hwt_nn : ∀ o ∈ (Finset.univ : Finset (Option B)), 0 ≤ wt o := by
      rintro (_ | i) _
      · exact sub_nonneg.mpr hw.2.le
      · exact (mem_iInter.mp hw.1 i).le
    have hwt_sum : ∑ o ∈ (Finset.univ : Finset (Option B)), wt o = 1 := by
      simp [Fintype.sum_option, wt]
    have hpt_mem : ∀ o ∈ (Finset.univ : Finset (Option B)), pt o ∈ F₀ := by
      rintro (_ | _) _
      · exact h0
      · exact hb_mem _
    have hcomb : ∑ o ∈ (Finset.univ : Finset (Option B)), wt o • pt o = w := by
      simp only [Fintype.sum_option, wt, pt, smul_zero, zero_add]
      exact b.sum_equivFun w
    exact hcomb ▸ hconv.sum_mem hwt_nn hwt_sum hpt_mem
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
  exact ⟨x₀, hU_sub hx₀U, r, hr_pos, hr_ball.trans hU_sub⟩

/-- Helper for finite-dimensional compactness: a linearly compact convex set containing `0` and
spanning a finite-dimensional real normed space is compact. -/
private lemma isCompact_of_span_eq_top
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {F₀ : Set W} (hF₀ : IsLinearlyCompact F₀) (h0 : (0 : W) ∈ F₀)
    (hspan : Submodule.span ℝ F₀ = ⊤) :
    IsCompact F₀ := by
  obtain ⟨x₀, hx₀, r, hr_pos, hball⟩ := exists_ball_subset_of_span_eq_top hF₀.convex h0 hspan
  have hcomp_slice := (isLinearlyCompact_iff_isCompact_preimage.mp hF₀).2
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_of_closure_subset fun y hy ↦ ?_, ?_⟩
  · by_cases hyx : y = x₀
    · exact hyx ▸ hx₀
    have hv_ne : y - x₀ ≠ 0 := sub_ne_zero.mpr hyx
    let I : Set ℝ := {t : ℝ | x₀ + t • (y - x₀) ∈ F₀}
    have hI_closed : IsClosed I := (hcomp_slice x₀ hx₀ (y - x₀) hv_ne).isClosed
    have hIoo_sub : Ioo (0 : ℝ) 1 ⊆ I := by
      intro t ⟨ht0, ht1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      obtain ⟨y', hy'F₀, hy'dist⟩ :=
        Metric.mem_closure_iff.mp hy (r * (1 - t) / t) (div_pos (mul_pos hr_pos h1t) ht0)
      let z : W := x₀ + (t / (1 - t)) • (y - y')
      have hz_mem : z ∈ F₀ := by
        refine hball ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_pos ht0 h1t).le]
        rw [dist_eq_norm] at hy'dist
        calc
          t / (1 - t) * ‖y - y'‖ < t / (1 - t) * (r * (1 - t) / t) :=
            mul_lt_mul_of_pos_left hy'dist (div_pos ht0 h1t)
          _ = r := by field_simp
      have hcomb : (1 - t) • z + t • y' = x₀ + t • (y - x₀) := by
        dsimp only [z]
        rw [smul_add, smul_smul, mul_div_cancel₀ _ h1t.ne']
        simp only [sub_smul, one_smul, smul_sub]
        abel
      change x₀ + t • (y - x₀) ∈ F₀
      rw [← hcomb]
      exact hF₀.convex hz_mem hy'F₀ h1t.le ht0.le (sub_add_cancel 1 t)
    have h1I : (1 : ℝ) ∈ I :=
      closure_minimal hIoo_sub hI_closed (by rw [closure_Ioo zero_ne_one]; simp)
    simpa [I] using h1I
  · by_contra h_unb
    have hex : ∀ n : ℕ, ∃ y : W, y ∈ F₀ ∧ (n : ℝ) + 1 ≤ ‖y - x₀‖ := fun n ↦ by
      by_contra h_all
      push Not at h_all
      refine h_unb ((Metric.isBounded_closedBall (x := x₀) (r := (n : ℝ) + 1)).subset fun y hy ↦ ?_)
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (h_all y hy).le
    choose y hyF₀ hy_norm using hex
    let R : ℕ → ℝ := fun n ↦ ‖y n - x₀‖
    have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ lt_of_lt_of_le (by positivity) (hy_norm n)
    let u : ℕ → W := fun n ↦ (R n)⁻¹ • (y n - x₀)
    have hu_sph : ∀ n : ℕ, u n ∈ Metric.sphere (0 : W) 1 := fun n ↦ by
      rw [mem_sphere_zero_iff_norm]
      simp [u, norm_smul, R, inv_mul_cancel₀ (hR_pos n).ne']
    obtain ⟨u₀, hu₀_sph, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere (0 : W) 1).tendsto_subseq hu_sph
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      have := mem_sphere_zero_iff_norm.mp hu₀_sph
      simp [h0] at this
    let I : Set ℝ := {t : ℝ | x₀ + t • u₀ ∈ F₀}
    obtain ⟨M, hM⟩ := (hcomp_slice x₀ hx₀ u₀ hu₀_ne).bddAbove
    let t : ℝ := max M 0 + 1
    have ht_pos : 0 < t := by positivity
    have ht_gt_M : M < t := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
    obtain ⟨K₁, hK₁⟩ :=
      Metric.tendsto_atTop.mp hφ_lim (r / (2 * t)) (div_pos hr_pos (by positivity))
    let k : ℕ := max K₁ ⌈2 * t⌉₊
    have hk_2t : 2 * t ≤ (k : ℝ) := (Nat.le_ceil (2 * t)).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hRk_gt : 2 * t < R (φ k) := by
      have hφk : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      linarith [hy_norm (φ k)]
    let lam : ℝ := t / R (φ k)
    have hlam_pos : 0 < lam := div_pos ht_pos (hR_pos (φ k))
    have hlam_half : lam ≤ 1 / 2 := by
      dsimp only [lam]
      rw [div_le_div_iff₀ (hR_pos (φ k)) two_pos]
      linarith
    have h1lam_pos : 0 < 1 - lam := by linarith
    let zk : W := x₀ + (t / (1 - lam)) • (u₀ - u (φ k))
    have hzk_mem : zk ∈ F₀ := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_pos ht_pos h1lam_pos).le]
      have hdist : ‖u₀ - u (φ k)‖ < r / (2 * t) := by
        simpa [dist_eq_norm, norm_sub_rev] using hK₁ k (le_max_left _ _)
      have hcoeff : t / (1 - lam) ≤ 2 * t := by rw [div_le_iff₀ h1lam_pos]; nlinarith
      calc
        t / (1 - lam) * ‖u₀ - u (φ k)‖ ≤ (2 * t) * ‖u₀ - u (φ k)‖ :=
          mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
        _ < (2 * t) * (r / (2 * t)) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = r := by field_simp
    have hy_eq : y (φ k) = x₀ + R (φ k) • u (φ k) := by
      dsimp only [u]; rw [smul_inv_smul₀ (hR_pos (φ k)).ne', add_sub_cancel]
    have hcomb : (1 - lam) • zk + lam • y (φ k) = x₀ + t • u₀ := by
      dsimp only [zk]
      rw [hy_eq, smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1lam_pos.ne',
        div_mul_cancel₀ t (hR_pos (φ k)).ne']
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have htI : t ∈ I := by
      change x₀ + t • u₀ ∈ F₀
      rw [← hcomb]
      exact hF₀.convex hzk_mem (hyF₀ (φ k)) h1lam_pos.le hlam_pos.le (sub_add_cancel 1 lam)
    linarith [hM htI]

/-- Affine chart sending $u \in E$ to $p_0 + L(u) \in V$ for a linear map $L : E \to V$. -/
private def translateLinearAffineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p₀ : V) (L : E →ₗ[ℝ] V) : E →ᵃ[ℝ] V where
  toFun u := p₀ + L u
  linear := L
  map_vadd' u v := by simp only [vadd_eq_add, map_add]; abel

private lemma translateLinearAffineMap_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p₀ : V) (L : E →ₗ[ℝ] V) (u : E) :
    translateLinearAffineMap p₀ L u = p₀ + L u := rfl

private lemma translateLinearAffineMap_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p₀ : V) (L : E →ₗ[ℝ] V) {a b : ℝ} (hab : a + b = 1) (u₁ u₂ : E) :
    translateLinearAffineMap p₀ L (a • u₁ + b • u₂) =
      a • translateLinearAffineMap p₀ L u₁ + b • translateLinearAffineMap p₀ L u₂ := by
  simp only [translateLinearAffineMap_apply, map_add, map_smul, smul_add]
  have hp₀ : a • p₀ + b • p₀ = p₀ := by rw [← add_smul, hab, one_smul]
  calc
    p₀ + (a • L u₁ + b • L u₂)
      = (a • p₀ + b • p₀) + (a • L u₁ + b • L u₂) := by rw [hp₀]
    _ = a • p₀ + a • L u₁ + (b • p₀ + b • L u₂) := by abel

/-- **Finite-Dimensional Compactness of Linearly Compact Convex Sets**: in any finite-dimensional
real normed space, every linearly compact convex set is compact. -/
theorem IsLinearlyCompact.isCompact_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Set E} (hF : IsLinearlyCompact F) : IsCompact F := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact isCompact_empty
  let S : Submodule ℝ E := vectorSpan ℝ F
  let φ : S →ᵃ[ℝ] E := translateLinearAffineMap p₀ S.subtype
  have hφ_inj : Function.Injective φ := fun u v huv ↦
    S.subtype_injective (add_left_cancel huv)
  have hφ_cont : Continuous φ := continuous_const.add continuous_subtype_val
  let F₀ : Set S := φ ⁻¹' F
  have hF_sub_range : ∀ y ∈ F, ∃ u ∈ F₀, φ u = y := fun y hyF ↦ by
    let u : S := ⟨y - p₀, vsub_mem_vectorSpan ℝ hyF hp₀⟩
    have hu : φ u = y := add_sub_cancel p₀ y
    have huF₀ : u ∈ F₀ := by change φ u ∈ F; rw [hu]; exact hyF
    exact ⟨u, huF₀, hu⟩
  have hspan : Submodule.span ℝ F₀ = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hsub_map : vectorSpan ℝ F ≤ (Submodule.span ℝ F₀).map S.subtype := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hp₀, Submodule.span_le]
      rintro _ ⟨y, hyF, rfl⟩
      obtain ⟨u, huF₀, huφ⟩ := hF_sub_range y hyF
      exact ⟨u, Submodule.subset_span huF₀, eq_sub_iff_add_eq'.mpr huφ⟩
    obtain ⟨w', hw'span, hw'eq⟩ := hsub_map w.2
    exact S.subtype_injective hw'eq ▸ hw'span
  have h0_mem : (0 : S) ∈ F₀ := by change p₀ + (0 : E) ∈ F; simpa using hp₀
  have hF₀_comp : IsCompact F₀ :=
    isCompact_of_span_eq_top (hF.affine_preimage_of_injective hφ_inj) h0_mem hspan
  have himg : φ '' F₀ = F := Subset.antisymm (image_preimage_subset φ F) hF_sub_range
  exact himg ▸ hF₀_comp.image hφ_cont

/-- **Minkowski's Theorem for Linearly Compact Convex Sets**: in an arbitrary real vector space $V$
(with no ambient topology), every linearly compact convex set $F \subseteq V$ whose affine span has
finite dimension equals the convex hull of its extreme points. -/
theorem IsLinearlyCompact.convexHull_extremePoints_eq {F : Set V}
    (hF : IsLinearlyCompact F) (hfin : FiniteDimensional ℝ (vectorSpan ℝ F)) :
    convexHull ℝ (F.extremePoints ℝ) = F := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  let S : Submodule ℝ V := vectorSpan ℝ F
  let m : ℕ := Module.finrank ℝ S
  let b : Module.Basis (Fin m) ℝ S := Module.finBasis ℝ S
  let eL : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] S :=
    (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv.trans b.equivFun.symm
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] V := S.subtype.comp eL.toLinearMap
  have hL_inj : Function.Injective L := S.subtype_injective.comp eL.injective
  let φ : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] V := translateLinearAffineMap p₀ L
  have hφ_inj : Function.Injective φ := fun u v huv ↦ hL_inj (add_left_cancel huv)
  let F₀ : Set (EuclideanSpace ℝ (Fin m)) := φ ⁻¹' F
  have hF_sub_range : ∀ y ∈ F, ∃ u ∈ F₀, φ u = y := fun y hyF ↦ by
    let s : S := ⟨y - p₀, vsub_mem_vectorSpan ℝ hyF hp₀⟩
    let u : EuclideanSpace ℝ (Fin m) := eL.symm s
    have hLu : L u = y - p₀ := congr_arg Subtype.val (eL.apply_symm_apply s)
    have hu : φ u = y := by
      rw [translateLinearAffineMap_apply, hLu, add_sub_cancel]
    have huF₀ : u ∈ F₀ := by change φ u ∈ F; rw [hu]; exact hyF
    exact ⟨u, huF₀, hu⟩
  have himg_F₀ : φ '' F₀ = F := Subset.antisymm (image_preimage_subset φ F) hF_sub_range
  have hF₀_lc : IsLinearlyCompact F₀ := hF.affine_preimage_of_injective hφ_inj
  have hF₀_hull : convexHull ℝ (F₀.extremePoints ℝ) = F₀ :=
    hF₀_lc.isCompact_of_finiteDimensional.convexHull_extremePoints hF₀_lc.convex
  have himg_ext : φ '' (F₀.extremePoints ℝ) = F.extremePoints ℝ := by
    ext y
    constructor
    · rintro ⟨u, hu_ext, rfl⟩
      refine ⟨hu_ext.1, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
      obtain ⟨u₁, hu₁, rfl⟩ := hF_sub_range y₁ hy₁
      obtain ⟨u₂, hu₂, rfl⟩ := hF_sub_range y₂ hy₂
      have hmap := translateLinearAffineMap_comb p₀ L hab u₁ u₂
      have hu_seg : u ∈ openSegment ℝ u₁ u₂ :=
        ⟨a, b, ha, hb, hab, hφ_inj (hmap.trans hcomb)⟩
      exact congr_arg φ (hu_ext.2 hu₁ hu₂ hu_seg)
    · intro hy_ext
      obtain ⟨u, huF₀, rfl⟩ := hF_sub_range _ hy_ext.1
      refine ⟨u, ⟨huF₀, fun u₁ hu₁ u₂ hu₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩, rfl⟩
      have hmap := translateLinearAffineMap_comb p₀ L hab u₁ u₂
      have hseg : φ u ∈ openSegment ℝ (φ u₁) (φ u₂) :=
        ⟨a, b, ha, hb, hab, hmap.symm.trans (congr_arg φ hcomb)⟩
      exact hφ_inj (hy_ext.2 hu₁ hu₂ hseg)
  calc
    convexHull ℝ (F.extremePoints ℝ)
      = convexHull ℝ (φ '' (F₀.extremePoints ℝ)) := by rw [himg_ext]
    _ = φ '' convexHull ℝ (F₀.extremePoints ℝ) := (φ.image_convexHull _).symm
    _ = φ '' F₀ := by rw [hF₀_hull]
    _ = F := himg_F₀

end LinearlyCompact

/-! ### Section 2: $k$-Neighborly Convex Sets -/

section Neighborly

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A subset $K \subseteq V$ is *$k$-neighborly* if $K$ is convex and the convex hull of every
finite set of at most $k$ extreme points of $K$ is a convex face of $K$. -/
def IsNeighborly (k : ℕ) (K : Set V) : Prop :=
  Convex ℝ K ∧ ∀ S : Finset V, (S : Set V) ⊆ K.extremePoints ℝ → S.card ≤ k →
    Set.IsConvexFace K (convexHull ℝ (S : Set V))

theorem isNeighborly_def {k : ℕ} {K : Set V} :
    IsNeighborly k K ↔
      Convex ℝ K ∧ ∀ S : Finset V, (S : Set V) ⊆ K.extremePoints ℝ → S.card ≤ k →
        Set.IsConvexFace K (convexHull ℝ (S : Set V)) :=
  Iff.rfl

@[simp, grind =]
theorem isNeighborly_iff {k : ℕ} {K : Set V} :
    IsNeighborly k K ↔
      Convex ℝ K ∧ ∀ S : Finset V, (S : Set V) ⊆ K.extremePoints ℝ → S.card ≤ k →
        Set.IsConvexFace K (convexHull ℝ (S : Set V)) :=
  Iff.rfl

/-- Every $k$-neighborly set is convex. -/
theorem IsNeighborly.convex {k : ℕ} {K : Set V} (hK : IsNeighborly k K) : Convex ℝ K :=
  hK.1

/-- The empty set is $k$-neighborly for every $k$. -/
theorem isNeighborly_empty (k : ℕ) : IsNeighborly k (∅ : Set V) := by
  refine ⟨convex_empty, fun S hS _ ↦ ?_⟩
  have hS_emp : (S : Set V) = ∅ := eq_empty_of_subset (by simpa using hS) rfl
  rw [hS_emp, convexHull_empty]
  exact Set.isConvexFace_empty ∅

/-- Monotonicity of $k$-neighborliness: if $j \le k$ and $K$ is $k$-neighborly, then $K$ is
$j$-neighborly. -/
theorem IsNeighborly.mono_le {j k : ℕ} (hjk : j ≤ k) {K : Set V} (hK : IsNeighborly k K) :
    IsNeighborly j K :=
  ⟨hK.1, fun S hS hcard ↦ hK.2 S hS (hcard.trans hjk)⟩

/-- In a $k$-neighborly set $K$, the convex hull of the range of any tuple of at most $k$ extreme
points of $K$ is a convex face of $K$. -/
theorem IsNeighborly.isConvexFace_convexHull_range {ι : Type*} [Fintype ι] {k : ℕ} {K : Set V}
    (hK : IsNeighborly k K) (hcard : Fintype.card ι ≤ k) {x : ι → V}
    (hx : ∀ i, x i ∈ K.extremePoints ℝ) :
    Set.IsConvexFace K (convexHull ℝ (Set.range x)) := by
  classical
  let S : Finset V := Finset.univ.image x
  have hS_coe : (S : Set V) = Set.range x := by simp [S]
  have hS_ext : (S : Set V) ⊆ K.extremePoints ℝ := hS_coe ▸ range_subset_iff.mpr hx
  have hS_card : S.card ≤ k :=
    Finset.card_image_le.trans (by simpa only [Finset.card_univ] using hcard)
  exact hS_coe ▸ hK.2 S hS_ext hS_card

end Neighborly

/-! ### Section 3: Homogenized Cones, Choquet Simplices, and $k$-Simplices -/

section ConeOrderDefs

variable {V : Type*} [AddCommGroup V]

/-- The order relation $u \le_C v \iff v - u \in C$ induced by a subset $C \subseteq V \times
\mathbb{R}$. -/
def coneLe (C : Set (V × ℝ)) (u v : V × ℝ) : Prop :=
  v - u ∈ C

theorem coneLe_def {C : Set (V × ℝ)} {u v : V × ℝ} :
    coneLe C u v ↔ v - u ∈ C :=
  Iff.rfl

@[simp, grind =]
theorem coneLe_iff {C : Set (V × ℝ)} {u v : V × ℝ} :
    coneLe C u v ↔ v - u ∈ C :=
  Iff.rfl

/-- `IsConeLUB C a b s` states that $s \in C$ is a least upper bound of $a$ and $b$ within $C$ for
the cone order `coneLe C`. -/
def IsConeLUB (C : Set (V × ℝ)) (a b s : V × ℝ) : Prop :=
  s ∈ C ∧ coneLe C a s ∧ coneLe C b s ∧
    ∀ u ∈ C, coneLe C a u → coneLe C b u → coneLe C s u

theorem isConeLUB_def {C : Set (V × ℝ)} {a b s : V × ℝ} :
    IsConeLUB C a b s ↔
      s ∈ C ∧ coneLe C a s ∧ coneLe C b s ∧
        ∀ u ∈ C, coneLe C a u → coneLe C b u → coneLe C s u :=
  Iff.rfl

@[simp, grind =]
theorem isConeLUB_iff {C : Set (V × ℝ)} {a b s : V × ℝ} :
    IsConeLUB C a b s ↔
      s ∈ C ∧ coneLe C a s ∧ coneLe C b s ∧
        ∀ u ∈ C, coneLe C a u → coneLe C b u → coneLe C s u :=
  Iff.rfl

/-- `IsConeGLB C a b m` states that $m \in C$ is a greatest lower bound of $a$ and $b$ within $C$
for the cone order `coneLe C`. -/
def IsConeGLB (C : Set (V × ℝ)) (a b m : V × ℝ) : Prop :=
  m ∈ C ∧ coneLe C m a ∧ coneLe C m b ∧
    ∀ l ∈ C, coneLe C l a → coneLe C l b → coneLe C l m

theorem isConeGLB_def {C : Set (V × ℝ)} {a b m : V × ℝ} :
    IsConeGLB C a b m ↔
      m ∈ C ∧ coneLe C m a ∧ coneLe C m b ∧
        ∀ l ∈ C, coneLe C l a → coneLe C l b → coneLe C l m :=
  Iff.rfl

@[simp, grind =]
theorem isConeGLB_iff {C : Set (V × ℝ)} {a b m : V × ℝ} :
    IsConeGLB C a b m ↔
      m ∈ C ∧ coneLe C m a ∧ coneLe C m b ∧
        ∀ l ∈ C, coneLe C l a → coneLe C l b → coneLe C l m :=
  Iff.rfl

end ConeOrderDefs

section Simplices

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The homogenized cone $\{\lambda (x, 1) \mid \lambda \ge 0,\ x \in K\} \subseteq V \times
\mathbb{R}$ associated with a subset $K \subseteq V$. -/
def homogenizedCone (K : Set V) : Set (V × ℝ) :=
  {u : V × ℝ | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ K, u = r • (x, (1 : ℝ))}

theorem homogenizedCone_def (K : Set V) :
    homogenizedCone K = {u : V × ℝ | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ K, u = r • (x, (1 : ℝ))} := by
  rfl

@[simp, grind =]
theorem mem_homogenizedCone_iff {K : Set V} {u : V × ℝ} :
    u ∈ homogenizedCone K ↔ ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ K, u = r • (x, (1 : ℝ)) :=
  Iff.rfl

@[simp]
theorem homogenizedCone_empty : homogenizedCone (∅ : Set V) = ∅ := by
  ext u; simp

theorem zero_mem_homogenizedCone {K : Set V} (hne : K.Nonempty) :
    (0 : V × ℝ) ∈ homogenizedCone K :=
  let ⟨x, hx⟩ := hne
  ⟨0, le_rfl, x, hx, (zero_smul ℝ _).symm⟩

theorem pair_one_mem_homogenizedCone_iff {K : Set V} {x : V} :
    (x, (1 : ℝ)) ∈ homogenizedCone K ↔ x ∈ K := by
  refine ⟨fun ⟨r, _, y, hy, heq⟩ ↦ ?_, fun hx ↦ ⟨1, zero_le_one, x, hx, (one_smul ℝ _).symm⟩⟩
  have hr : r = 1 := by simpa using (congr_arg Prod.snd heq).symm
  exact (by simpa [hr] using congr_arg Prod.fst heq : x = y) ▸ hy

private lemma snd_nonneg_of_mem_homogenizedCone {K : Set V} {u : V × ℝ}
    (hu : u ∈ homogenizedCone K) : 0 ≤ u.2 := by obtain ⟨r, hr, _, _, rfl⟩ := hu; simpa using hr

private lemma eq_zero_of_mem_homogenizedCone_of_snd_eq_zero {K : Set V} {u : V × ℝ}
    (hu : u ∈ homogenizedCone K) (h0 : u.2 = 0) : u = 0 := by
  obtain ⟨r, _, _, _, rfl⟩ := hu; simp [show r = 0 by simpa using h0]

private lemma smul_mem_homogenizedCone {K : Set V} {u : V × ℝ} (hu : u ∈ homogenizedCone K)
    {t : ℝ} (ht : 0 ≤ t) : t • u ∈ homogenizedCone K := by
  obtain ⟨r, hr, x, hx, rfl⟩ := hu; exact ⟨t * r, mul_nonneg ht hr, x, hx, (mul_smul t r _).symm⟩

private lemma add_mem_homogenizedCone {K : Set V} (hK : Convex ℝ K) {u v : V × ℝ}
    (hu : u ∈ homogenizedCone K) (hv : v ∈ homogenizedCone K) :
    u + v ∈ homogenizedCone K := by
  obtain ⟨r, hr, x, hx, rfl⟩ := hu; obtain ⟨s, hs, y, hy, rfl⟩ := hv
  rcases (add_nonneg hr hs).eq_or_lt with hrs0 | hrs_pos
  · exact ⟨0, le_rfl, x, hx, by simp [show r = 0 by linarith, show s = 0 by linarith]⟩
  · refine ⟨r + s, hrs_pos.le, (r / (r + s)) • x + (s / (r + s)) • y,
      hK hx hy (div_nonneg hr hrs_pos.le) (div_nonneg hs hrs_pos.le) (by field_simp), ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_add, smul_smul, mul_div_cancel₀ _ hrs_pos.ne']
    · simp

/-- Reflexivity of `coneLe (homogenizedCone K)` when $K$ is nonempty. -/
theorem coneLe_refl {K : Set V} (hne : K.Nonempty) (u : V × ℝ) :
    coneLe (homogenizedCone K) u u := by simpa [coneLe] using zero_mem_homogenizedCone hne

/-- Transitivity of `coneLe (homogenizedCone K)` when $K$ is convex. -/
theorem coneLe_trans {K : Set V} (hK : Convex ℝ K) {u v w : V × ℝ}
    (huv : coneLe (homogenizedCone K) u v) (hvw : coneLe (homogenizedCone K) v w) :
    coneLe (homogenizedCone K) u w := by
  change w - u ∈ homogenizedCone K
  rw [show w - u = (w - v) + (v - u) by abel]
  exact add_mem_homogenizedCone hK hvw huv

/-- Antisymmetry of `coneLe (homogenizedCone K)`. -/
theorem coneLe_antisymm {K : Set V} {u v : V × ℝ}
    (huv : coneLe (homogenizedCone K) u v) (hvu : coneLe (homogenizedCone K) v u) :
    u = v := by
  have h1 : 0 ≤ v.2 - u.2 := snd_nonneg_of_mem_homogenizedCone huv
  have h2 : 0 ≤ u.2 - v.2 := snd_nonneg_of_mem_homogenizedCone hvu
  have hsnd0 : (v - u).2 = 0 := by change v.2 - u.2 = 0; linarith
  exact (sub_eq_zero.mp (eq_zero_of_mem_homogenizedCone_of_snd_eq_zero huv hsnd0)).symm

/-- A subset $K \subseteq V$ is a *Choquet simplex* if $K$ is convex and its homogenized cone
`homogenizedCone K` admits binary least upper bounds and greatest lower bounds in its intrinsic
order `coneLe (homogenizedCone K)`. -/
def IsChoquetSimplex (K : Set V) : Prop :=
  Convex ℝ K ∧ ∀ a ∈ homogenizedCone K, ∀ b ∈ homogenizedCone K,
    (∃ s, IsConeLUB (homogenizedCone K) a b s) ∧ (∃ m, IsConeGLB (homogenizedCone K) a b m)

theorem isChoquetSimplex_def {K : Set V} :
    IsChoquetSimplex K ↔
      Convex ℝ K ∧ ∀ a ∈ homogenizedCone K, ∀ b ∈ homogenizedCone K,
        (∃ s, IsConeLUB (homogenizedCone K) a b s) ∧ (∃ m, IsConeGLB (homogenizedCone K) a b m) :=
  Iff.rfl

@[simp, grind =]
theorem isChoquetSimplex_iff {K : Set V} :
    IsChoquetSimplex K ↔
      Convex ℝ K ∧ ∀ a ∈ homogenizedCone K, ∀ b ∈ homogenizedCone K,
        (∃ s, IsConeLUB (homogenizedCone K) a b s) ∧ (∃ m, IsConeGLB (homogenizedCone K) a b m) :=
  Iff.rfl

/-- Every Choquet simplex is convex. -/
theorem IsChoquetSimplex.convex {K : Set V} (hK : IsChoquetSimplex K) : Convex ℝ K :=
  hK.1

/-- The empty set is vacuously a Choquet simplex. -/
theorem isChoquetSimplex_empty : IsChoquetSimplex (∅ : Set V) :=
  ⟨convex_empty, fun _ ha ↦ False.elim (by simp at ha)⟩

/-- When $K \subseteq V$ is nonempty and convex, `coneLe (homogenizedCone K)` equips
`↥(homogenizedCone K)` with a genuine `PartialOrder`. -/
@[instance_reducible]
def homogenizedConePartialOrder {K : Set V} (hK : Convex ℝ K) (hne : K.Nonempty) :
    PartialOrder ↥(homogenizedCone K) where
  le a b := coneLe (homogenizedCone K) a.1 b.1
  le_refl a := coneLe_refl hne a.1
  le_trans _ _ _ := coneLe_trans hK
  le_antisymm _ _ h1 h2 := Subtype.ext (coneLe_antisymm h1 h2)

/-- Helper transferring a `Lattice` instance on `↥(homogenizedCone K)` whose partial order is
`homogenizedConePartialOrder hK hne` into `IsChoquetSimplex K`. -/
private lemma isChoquetSimplex_of_lattice {K : Set V} (hK : Convex ℝ K) (hne : K.Nonempty)
    (L : Lattice ↥(homogenizedCone K))
    (hL : L.toPartialOrder = homogenizedConePartialOrder hK hne) :
    IsChoquetSimplex K := by
  let _ : Lattice ↥(homogenizedCone K) := L
  have hle : ∀ x y : ↥(homogenizedCone K), x ≤ y ↔ coneLe (homogenizedCone K) x.1 y.1 :=
    fun x y ↦ by
      change L.toPartialOrder.le x y ↔ _
      rw [hL]
      rfl
  refine ⟨hK, fun a ha b hb ↦ ⟨?_, ?_⟩⟩
  · let s : ↥(homogenizedCone K) := (⟨a, ha⟩ : ↥(homogenizedCone K)) ⊔ ⟨b, hb⟩
    exact ⟨s.1, s.2, (hle ⟨a, ha⟩ s).mp le_sup_left, (hle ⟨b, hb⟩ s).mp le_sup_right,
      fun u hu hau hbu ↦ (hle s ⟨u, hu⟩).mp
        (sup_le ((hle ⟨a, ha⟩ ⟨u, hu⟩).mpr hau) ((hle ⟨b, hb⟩ ⟨u, hu⟩).mpr hbu))⟩
  · let m : ↥(homogenizedCone K) := (⟨a, ha⟩ : ↥(homogenizedCone K)) ⊓ ⟨b, hb⟩
    exact ⟨m.1, m.2, (hle m ⟨a, ha⟩).mp inf_le_left, (hle m ⟨b, hb⟩).mp inf_le_right,
      fun l hl hla hlb ↦ (hle ⟨l, hl⟩ m).mp
        (le_inf ((hle ⟨l, hl⟩ ⟨a, ha⟩).mpr hla) ((hle ⟨l, hl⟩ ⟨b, hb⟩).mpr hlb))⟩

/-- For a nonempty convex set $K \subseteq V$, $K$ is a Choquet simplex if and only if
`↥(homogenizedCone K)` admits a `Lattice` structure whose underlying partial order is
`homogenizedConePartialOrder hK hne`. -/
theorem isChoquetSimplex_iff_exists_lattice {K : Set V} (hK : Convex ℝ K) (hne : K.Nonempty) :
    IsChoquetSimplex K ↔
      ∃ L : Lattice ↥(homogenizedCone K),
        L.toPartialOrder = homogenizedConePartialOrder hK hne := by
  refine ⟨fun hSimp ↦ ?_, fun ⟨L, hL⟩ ↦ isChoquetSimplex_of_lattice hK hne L hL⟩
  classical
  choose s hs using fun (a b : ↥(homogenizedCone K)) ↦ (hSimp.2 a.1 a.2 b.1 b.2).1
  choose m hm using fun (a b : ↥(homogenizedCone K)) ↦ (hSimp.2 a.1 a.2 b.1 b.2).2
  let P := homogenizedConePartialOrder hK hne
  refine ⟨{
    toPartialOrder := P
    sup := fun a b ↦ ⟨s a b, (hs a b).1⟩
    le_sup_left := fun a b ↦ (hs a b).2.1
    le_sup_right := fun a b ↦ (hs a b).2.2.1
    sup_le := fun a b c hac hbc ↦ (hs a b).2.2.2 c.1 c.2 hac hbc
    inf := fun a b ↦ ⟨m a b, (hm a b).1⟩
    inf_le_left := fun a b ↦ (hm a b).2.1
    inf_le_right := fun a b ↦ (hm a b).2.2.1
    le_inf := fun c a b hca hcb ↦ (hm a b).2.2.2 c.1 c.2 hca hcb
  }, rfl⟩

/-- Subtype-witness form of `isChoquetSimplex_iff_exists_lattice`. -/
theorem isChoquetSimplex_iff_nonempty_lattice {K : Set V} (hK : Convex ℝ K) (hne : K.Nonempty) :
    IsChoquetSimplex K ↔
      Nonempty {L : Lattice ↥(homogenizedCone K) //
        L.toPartialOrder = homogenizedConePartialOrder hK hne} := by
  rw [isChoquetSimplex_iff_exists_lattice hK hne]
  exact ⟨fun ⟨L, hL⟩ ↦ ⟨⟨L, hL⟩⟩, fun ⟨⟨L, hL⟩⟩ ↦ ⟨L, hL⟩⟩

/-- A subset $K \subseteq V$ is a *$k$-simplex* ($k \in \mathbb{N}$) if $K$ is the convex hull of
$k + 1$ affinely independent points in $V$. -/
def IsKSimplex (k : ℕ) (K : Set V) : Prop :=
  ∃ x : Fin (k + 1) → V, AffineIndependent ℝ x ∧ K = convexHull ℝ (Set.range x)

theorem isKSimplex_def {k : ℕ} {K : Set V} :
    IsKSimplex k K ↔
      ∃ x : Fin (k + 1) → V, AffineIndependent ℝ x ∧ K = convexHull ℝ (Set.range x) :=
  Iff.rfl

@[simp, grind =]
theorem isKSimplex_iff {k : ℕ} {K : Set V} :
    IsKSimplex k K ↔
      ∃ x : Fin (k + 1) → V, AffineIndependent ℝ x ∧ K = convexHull ℝ (Set.range x) :=
  Iff.rfl

/-- Every $k$-simplex is convex. -/
theorem IsKSimplex.convex {k : ℕ} {K : Set V} (hK : IsKSimplex k K) : Convex ℝ K := by
  obtain ⟨x, _, rfl⟩ := hK
  exact convex_convexHull ℝ (Set.range x)

/-- Every $k$-simplex is nonempty. -/
theorem IsKSimplex.nonempty {k : ℕ} {K : Set V} (hK : IsKSimplex k K) : K.Nonempty := by
  obtain ⟨x, _, rfl⟩ := hK
  exact ⟨x 0, subset_convexHull ℝ _ (mem_range_self 0)⟩

/-- Every $k$-simplex is a Choquet simplex, via barycentric coordinates on $\mathbb{R}^{k+1}$ with
the coordinatewise lattice order. -/
theorem IsKSimplex.isChoquetSimplex {k : ℕ} {K : Set V} (hK : IsKSimplex k K) :
    IsChoquetSimplex K := by
  obtain ⟨x, hx, rfl⟩ := hK
  let Φ : (Fin (k + 1) → ℝ) →ₗ[ℝ] (V × ℝ) :=
    { toFun := fun w ↦ (∑ i : Fin (k + 1), w i • x i, ∑ i : Fin (k + 1), w i)
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by simp [mul_smul, Finset.smul_sum, Finset.mul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw_fst : ∑ i : Fin (k + 1), w i • x i = 0 := congr_arg Prod.fst hw
    have hw_snd : ∑ i : Fin (k + 1), w i = 0 := congr_arg Prod.snd hw
    ext i
    exact affineIndependent_iff.mp hx Finset.univ w hw_snd hw_fst i (Finset.mem_univ i)
  let P : Set (Fin (k + 1) → ℝ) := {w | ∀ i, 0 ≤ w i}
  have hΦ_img : Φ '' P = homogenizedCone (convexHull ℝ (Set.range x)) := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      let r : ℝ := ∑ i : Fin (k + 1), w i
      have hr : 0 ≤ r := Finset.sum_nonneg fun i _ ↦ hw i
      rcases hr.eq_or_lt with hr0 | hr_pos
      · have hw0 : ∀ i, w i = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw j).mp hr0.symm i (Finset.mem_univ i)
        exact ⟨0, le_rfl, x 0, subset_convexHull ℝ _ (mem_range_self 0), by simp [Φ, hw0]⟩
      · let y : V := ∑ i : Fin (k + 1), (r⁻¹ * w i) • x i
        have hy : y ∈ convexHull ℝ (Set.range x) :=
          (convex_convexHull ℝ (Set.range x)).sum_mem
            (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (hw i))
            (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hr_pos.ne')
            (fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i))
        refine ⟨r, hr_pos.le, y, hy, ?_⟩
        ext
        · simp [Φ, y, Finset.smul_sum, smul_smul, mul_inv_cancel_left₀ hr_pos.ne']
        · simp [Φ, r]
    · rintro ⟨r, hr, y, hy, rfl⟩
      rw [mem_convexHull_iff_exists_fintype] at hy
      obtain ⟨ι, _, μ, z, hμ_nn, hμ_sum, hz_mem, hy_sum⟩ := hy
      classical
      choose idx hidx using hz_mem
      let w₁ : Fin (k + 1) → ℝ := fun i ↦ ∑ j : ι, if idx j = i then μ j else 0
      have hw₁_nn : ∀ i, 0 ≤ w₁ i := fun i ↦ Finset.sum_nonneg fun j _ ↦ by
        split_ifs <;> [exact hμ_nn j; exact le_rfl]
      have hw₁_sum : ∑ i : Fin (k + 1), w₁ i = 1 :=
        Finset.sum_comm.trans ((Finset.sum_congr rfl fun j _ ↦ by simp).trans hμ_sum)
      have hw₁_comb : ∑ i : Fin (k + 1), w₁ i • x i = y := by
        calc
          ∑ i : Fin (k + 1), (∑ j : ι, if idx j = i then μ j else 0) • x i
            = ∑ i : Fin (k + 1), ∑ j : ι, (if idx j = i then μ j • x i else 0) :=
              Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_smul, ite_smul]
          _ = ∑ j : ι, ∑ i : Fin (k + 1), (if idx j = i then μ j • x i else 0) := Finset.sum_comm
          _ = ∑ j : ι, μ j • z j := Finset.sum_congr rfl fun j _ ↦ by simp [hidx j]
          _ = y := hy_sum
      refine ⟨fun i ↦ r * w₁ i, fun i ↦ mul_nonneg hr (hw₁_nn i), ?_⟩
      ext <;> simp [Φ, ← hw₁_comb, ← Finset.mul_sum, hw₁_sum, Finset.smul_sum, mul_smul]
  have hle_iff : ∀ w₁ w₂ : Fin (k + 1) → ℝ,
      coneLe (homogenizedCone (convexHull ℝ (Set.range x))) (Φ w₁) (Φ w₂) ↔ w₁ ≤ w₂ :=
    fun w₁ w₂ ↦ by
      rw [coneLe_iff, ← map_sub, ← hΦ_img]
      refine ⟨fun ⟨v, hv, hv_eq⟩ i ↦ by
          have hvi : v i = w₂ i - w₁ i := congr_fun (hΦ_inj hv_eq) i
          exact sub_nonneg.mp (hvi ▸ hv i),
        fun hle ↦ ⟨w₂ - w₁, fun i ↦ sub_nonneg.mpr (hle i), rfl⟩⟩
  refine ⟨convex_convexHull ℝ (Set.range x), fun a ha b hb ↦ ?_⟩
  rw [← hΦ_img] at ha hb
  obtain ⟨w₁, hw₁, rfl⟩ := ha
  obtain ⟨w₂, hw₂, rfl⟩ := hb
  refine ⟨⟨Φ (w₁ ⊔ w₂), ?_⟩, ⟨Φ (w₁ ⊓ w₂), ?_⟩⟩
  · refine ⟨hΦ_img ▸ ⟨w₁ ⊔ w₂, fun i ↦ (hw₁ i).trans (le_sup_left (a := w₁) (b := w₂) i), rfl⟩,
      (hle_iff w₁ (w₁ ⊔ w₂)).mpr le_sup_left,
      (hle_iff w₂ (w₁ ⊔ w₂)).mpr le_sup_right, fun u hu hau hbu ↦ ?_⟩
    rw [← hΦ_img] at hu
    obtain ⟨w, _, rfl⟩ := hu
    exact (hle_iff (w₁ ⊔ w₂) w).mpr (sup_le ((hle_iff w₁ w).mp hau) ((hle_iff w₂ w).mp hbu))
  · refine ⟨hΦ_img ▸ ⟨w₁ ⊓ w₂, fun i ↦ le_inf (hw₁ i) (hw₂ i), rfl⟩,
      (hle_iff (w₁ ⊓ w₂) w₁).mpr inf_le_left,
      (hle_iff (w₁ ⊓ w₂) w₂).mpr inf_le_right, fun l hl hla hlb ↦ ?_⟩
    rw [← hΦ_img] at hl
    obtain ⟨w, _, rfl⟩ := hl
    exact (hle_iff w (w₁ ⊓ w₂)).mpr (le_inf ((hle_iff w w₁).mp hla) ((hle_iff w w₂).mp hlb))

end Simplices

/-! ### Section 4: Vector Lattice Span of a Choquet Simplex and Permanence Properties -/

section BasicConvexity

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Submodule $E = C - C \subseteq V \times \mathbb{R}$ generated by the homogenized cone
$C = \mathrm{homogenizedCone}(K)$ of a nonempty convex set $K$. -/
private def coneSubmodule {K : Set V} (hK : Convex ℝ K) (hne : K.Nonempty) :
    Submodule ℝ (V × ℝ) where
  carrier := {u : V × ℝ | ∃ c ∈ homogenizedCone K, ∃ d ∈ homogenizedCone K, u = c - d}
  zero_mem' := ⟨0, zero_mem_homogenizedCone hne, 0, zero_mem_homogenizedCone hne, (sub_zero 0).symm⟩
  add_mem' := by
    rintro _ _ ⟨c₁, hc₁, d₁, hd₁, rfl⟩ ⟨c₂, hc₂, d₂, hd₂, rfl⟩
    exact ⟨c₁ + c₂, add_mem_homogenizedCone hK hc₁ hc₂,
      d₁ + d₂, add_mem_homogenizedCone hK hd₁ hd₂, by abel⟩
  smul_mem' := by
    rintro r _ ⟨c, hc, d, hd, rfl⟩
    rcases le_or_gt 0 r with hr | hr
    · exact ⟨r • c, smul_mem_homogenizedCone hc hr, r • d, smul_mem_homogenizedCone hd hr,
        smul_sub r c d⟩
    · have hnr : 0 ≤ -r := by linarith
      exact ⟨(-r) • d, smul_mem_homogenizedCone hd hnr, (-r) • c, smul_mem_homogenizedCone hc hnr,
        by rw [neg_smul, neg_smul, sub_neg_eq_add, smul_sub]; abel⟩

private lemma mem_coneSubmodule_of_mem_homogenizedCone {K : Set V} {hK : Convex ℝ K}
    {hne : K.Nonempty} {u : V × ℝ} (hu : u ∈ homogenizedCone K) :
    u ∈ coneSubmodule hK hne :=
  ⟨u, hu, 0, zero_mem_homogenizedCone hne, (sub_zero u).symm⟩

/-- Dedicated type copy of the vector lattice $E = C - C \subseteq V \times \mathbb{R}$ generated
by the homogenized cone of a nonempty Choquet simplex $K$. -/
private structure ConeSpace {K : Set V} (hSimp : IsChoquetSimplex K) (hne : K.Nonempty) where
  elem : coneSubmodule hSimp.convex hne

private abbrev ConeSpace.val {K : Set V} {hSimp : IsChoquetSimplex K} {hne : K.Nonempty}
    (x : ConeSpace hSimp hne) : V × ℝ := x.elem.1

@[ext]
private lemma ConeSpace.ext {K : Set V} {hSimp : IsChoquetSimplex K} {hne : K.Nonempty}
    {x y : ConeSpace hSimp hne} (h : x.val = y.val) : x = y := by
  cases x with | mk ex => cases y with | mk ey => congr; exact Subtype.ext h

private def coneSpaceEquiv {K : Set V} (hSimp : IsChoquetSimplex K) (hne : K.Nonempty) :
    ConeSpace hSimp hne ≃ coneSubmodule hSimp.convex hne :=
  ⟨ConeSpace.elem, ConeSpace.mk, fun x ↦ by cases x; rfl, fun _ ↦ rfl⟩

private instance instAddCommGroupConeSpace {K : Set V} (hSimp : IsChoquetSimplex K)
    (hne : K.Nonempty) : AddCommGroup (ConeSpace hSimp hne) :=
  (coneSpaceEquiv hSimp hne).addCommGroup

private instance instModuleRealConeSpace {K : Set V} (hSimp : IsChoquetSimplex K)
    (hne : K.Nonempty) : Module ℝ (ConeSpace hSimp hne) :=
  AddEquiv.module ℝ (coneSpaceEquiv hSimp hne).addEquiv

@[simp] private lemma ConeSpace.val_zero {K : Set V} {hSimp : IsChoquetSimplex K}
    {hne : K.Nonempty} : (0 : ConeSpace hSimp hne).val = 0 := rfl

@[simp] private lemma ConeSpace.val_add {K : Set V} {hSimp : IsChoquetSimplex K}
    {hne : K.Nonempty} (x y : ConeSpace hSimp hne) : (x + y).val = x.val + y.val := rfl

@[simp] private lemma ConeSpace.val_neg {K : Set V} {hSimp : IsChoquetSimplex K}
    {hne : K.Nonempty} (x : ConeSpace hSimp hne) : (-x).val = -x.val := rfl

@[simp] private lemma ConeSpace.val_sub {K : Set V} {hSimp : IsChoquetSimplex K}
    {hne : K.Nonempty} (x y : ConeSpace hSimp hne) : (x - y).val = x.val - y.val := rfl

@[simp] private lemma ConeSpace.val_smul {K : Set V} {hSimp : IsChoquetSimplex K}
    {hne : K.Nonempty} (r : ℝ) (x : ConeSpace hSimp hne) : (r • x).val = r • x.val := rfl

private noncomputable instance instLatticeConeSpace {K : Set V} (hSimp : IsChoquetSimplex K)
    (hne : K.Nonempty) : Lattice (ConeSpace hSimp hne) := by
  classical
  have hsup : ∀ x y : ConeSpace hSimp hne, ∃ s : ConeSpace hSimp hne,
      coneLe (homogenizedCone K) x.val s.val ∧ coneLe (homogenizedCone K) y.val s.val ∧
      ∀ z : ConeSpace hSimp hne, coneLe (homogenizedCone K) x.val z.val →
        coneLe (homogenizedCone K) y.val z.val → coneLe (homogenizedCone K) s.val z.val := by
    intro x y
    obtain ⟨c₁, hc₁, d₁, hd₁, hx⟩ := x.elem.2
    obtain ⟨c₂, hc₂, d₂, hd₂, hy⟩ := y.elem.2
    let d : V × ℝ := d₁ + d₂
    have hd : d ∈ homogenizedCone K := add_mem_homogenizedCone hSimp.convex hd₁ hd₂
    have hxd : x.val + d ∈ homogenizedCone K :=
      (show x.val + d = c₁ + d₂ by change x.elem.1 + d = _; rw [hx]; dsimp only [d]; abel) ▸
        add_mem_homogenizedCone hSimp.convex hc₁ hd₂
    have hyd : y.val + d ∈ homogenizedCone K :=
      (show y.val + d = c₂ + d₁ by change y.elem.1 + d = _; rw [hy]; dsimp only [d]; abel) ▸
        add_mem_homogenizedCone hSimp.convex hc₂ hd₁
    obtain ⟨s₀, hs₀_mem, hs₀_x, hs₀_y, hs₀_lub⟩ := (hSimp.2 _ hxd _ hyd).1
    refine ⟨⟨⟨s₀ - d, s₀, hs₀_mem, d, hd, rfl⟩⟩, ?_, ?_, fun z hxz hyz ↦ ?_⟩
    · rw [coneLe_iff]; exact (by abel : (s₀ - d) - x.val = s₀ - (x.val + d)) ▸ hs₀_x
    · rw [coneLe_iff]; exact (by abel : (s₀ - d) - y.val = s₀ - (y.val + d)) ▸ hs₀_y
    · rw [coneLe_iff] at hxz hyz ⊢
      have hzd : z.val + d ∈ homogenizedCone K :=
        (by abel : z.val + d = (z.val - x.val) + (x.val + d)) ▸
          add_mem_homogenizedCone hSimp.convex hxz hxd
      have h3 := hs₀_lub (z.val + d) hzd
        (by rw [coneLe_iff]; simpa only [add_sub_add_right_eq_sub] using hxz)
        (by rw [coneLe_iff]; simpa only [add_sub_add_right_eq_sub] using hyz)
      exact (by abel : z.val - (s₀ - d) = (z.val + d) - s₀) ▸ h3
  choose supFn hsupFn using hsup
  have hneg_le : ∀ a b : ConeSpace hSimp hne,
      coneLe (homogenizedCone K) (-b).val (-a).val ↔ coneLe (homogenizedCone K) a.val b.val :=
    fun a b ↦ by
      simp only [coneLe_iff, ConeSpace.val_neg]
      rw [show -a.val - -b.val = b.val - a.val by abel]
  exact
    { le := fun x y ↦ coneLe (homogenizedCone K) x.val y.val
      le_refl := fun x ↦ coneLe_refl hne x.val
      le_trans := fun _ _ _ ↦ coneLe_trans hSimp.convex
      le_antisymm := fun _ _ h1 h2 ↦ ConeSpace.ext (coneLe_antisymm h1 h2)
      sup := supFn
      le_sup_left := fun x y ↦ (hsupFn x y).1
      le_sup_right := fun x y ↦ (hsupFn x y).2.1
      sup_le := fun x y z hxz hyz ↦ (hsupFn x y).2.2 z hxz hyz
      inf := fun x y ↦ -(supFn (-x) (-y))
      inf_le_left := fun x y ↦
        (hneg_le (-(supFn (-x) (-y))) x).mp (by simpa only [neg_neg] using (hsupFn (-x) (-y)).1)
      inf_le_right := fun x y ↦
        (hneg_le (-(supFn (-x) (-y))) y).mp (by simpa only [neg_neg] using (hsupFn (-x) (-y)).2.1)
      le_inf := fun z x y hzx hzy ↦ by
        have h := (hsupFn (-x) (-y)).2.2 (-z) ((hneg_le z x).mpr hzx) ((hneg_le z y).mpr hzy)
        exact (hneg_le z (-(supFn (-x) (-y)))).mp (by simpa only [neg_neg] using h) }

private lemma ConeSpace.le_iff {K : Set V} {hSimp : IsChoquetSimplex K} {hne : K.Nonempty}
    {x y : ConeSpace hSimp hne} : x ≤ y ↔ y.val - x.val ∈ homogenizedCone K :=
  Iff.rfl

private lemma ConeSpace.nonneg_iff {K : Set V} {hSimp : IsChoquetSimplex K} {hne : K.Nonempty}
    {x : ConeSpace hSimp hne} : 0 ≤ x ↔ x.val ∈ homogenizedCone K := by
  rw [ConeSpace.le_iff, ConeSpace.val_zero, sub_zero]

private instance instIsOrderedAddMonoidConeSpace {K : Set V} (hSimp : IsChoquetSimplex K)
    (hne : K.Nonempty) : IsOrderedAddMonoid (ConeSpace hSimp hne) where
  add_le_add_left a b hab c := by
    rw [ConeSpace.le_iff] at hab ⊢
    simpa only [ConeSpace.val_add, add_sub_add_right_eq_sub] using hab

private lemma ConeSpace.smul_le_smul_iff_of_pos {K : Set V} {hSimp : IsChoquetSimplex K}
    {hne : K.Nonempty} {r : ℝ} (hr : 0 < r) {x y : ConeSpace hSimp hne} :
    r • x ≤ r • y ↔ x ≤ y := by
  rw [ConeSpace.le_iff, ConeSpace.le_iff, ConeSpace.val_smul, ConeSpace.val_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : r⁻¹ • (r • y.val - r • x.val) ∈ homogenizedCone K :=
      smul_mem_homogenizedCone h (inv_pos.mpr hr).le
    rwa [← smul_sub, inv_smul_smul₀ hr.ne'] at hmem
  · rw [← smul_sub]
    exact smul_mem_homogenizedCone h hr.le

/-- Archimedean property of the real vector lattice `ConeSpace` generated by a nonempty Choquet
simplex. -/
private lemma ConeSpace.archimedean {K : Set V} (hSimp : IsChoquetSimplex K) (hne : K.Nonempty)
    {x y : ConeSpace hSimp hne} (hy : 0 ≤ y)
    (hxy : ∀ n : ℕ, 1 ≤ n → (n : ℝ) • x ≤ y) : x ≤ 0 := by
  let xp : ConeSpace hSimp hne := x ⊔ 0
  have hxp_mem : xp.val ∈ homogenizedCone K := ConeSpace.nonneg_iff.mp le_sup_right
  have hy_mem : y.val ∈ homogenizedCone K := ConeSpace.nonneg_iff.mp hy
  have hxp_snd_nn : 0 ≤ xp.val.2 := snd_nonneg_of_mem_homogenizedCone hxp_mem
  have hxp_snd_zero : xp.val.2 = 0 := by
    by_contra hne0
    have hpos : 0 < xp.val.2 := hxp_snd_nn.lt_of_ne' hne0
    obtain ⟨n, hn⟩ := exists_nat_gt (y.val.2 / xp.val.2)
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · have hy_nn : 0 ≤ y.val.2 := snd_nonneg_of_mem_homogenizedCone hy_mem
        linarith [div_nonneg hy_nn hpos.le]
      · exact hnpos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsup_smul : (n : ℝ) • xp ≤ y := by
      have h1 : x ≤ (n : ℝ)⁻¹ • y := by
        refine (ConeSpace.smul_le_smul_iff_of_pos hn_pos).mp ?_
        rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
        exact hxy n hn1
      have h2 : (0 : ConeSpace hSimp hne) ≤ (n : ℝ)⁻¹ • y := by
        rw [← smul_zero (n : ℝ)⁻¹]
        exact (ConeSpace.smul_le_smul_iff_of_pos (inv_pos.mpr hn_pos)).mpr hy
      have h3 : (n : ℝ) • xp ≤ (n : ℝ) • ((n : ℝ)⁻¹ • y) :=
        (ConeSpace.smul_le_smul_iff_of_pos hn_pos).mpr (sup_le h1 h2)
      rwa [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul] at h3
    have hdiff_nn : 0 ≤ (y.val - (n : ℝ) • xp.val).2 :=
      snd_nonneg_of_mem_homogenizedCone (ConeSpace.le_iff.mp hsup_smul)
    simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, sub_nonneg] at hdiff_nn
    linarith [(div_lt_iff₀ hpos).mp hn]
  have hxp_eq : xp = 0 :=
    ConeSpace.ext (eq_zero_of_mem_homogenizedCone_of_snd_eq_zero hxp_mem hxp_snd_zero)
  exact hxp_eq ▸ (le_sup_left : x ≤ xp)

/-- The convex hull of any subset $E_0 \subseteq \mathrm{ext}(K)$ of extreme points of a Choquet
simplex $K$ is a convex face of $K$. -/
theorem IsChoquetSimplex.isConvexFace_convexHull_of_subset_extremePoints {K E₀ : Set V}
    (hK : IsChoquetSimplex K) (hE₀ : E₀ ⊆ K.extremePoints ℝ) :
    Set.IsConvexFace K (convexHull ℝ E₀) := by
  rw [Set.isConvexFace_iff]
  refine ⟨convex_convexHull ℝ E₀, ⟨convexHull_min (hE₀.trans extremePoints_subset) hK.convex, ?_⟩⟩
  intro y hy z hz x hx_hull hx_seg
  have hne : K.Nonempty := ⟨y, hy⟩
  obtain ⟨a, b, ha, hb, hab, hx_comb⟩ := hx_seg
  rw [mem_convexHull_iff_exists_fintype] at hx_hull
  obtain ⟨ι, _, μ, e, hμ_nn, hμ_sum, he_mem, hx_sum⟩ := hx_hull
  let C : Set (V × ℝ) := homogenizedCone K
  let u₁ : ConeSpace hK hne :=
    ⟨⟨a • (y, 1), mem_coneSubmodule_of_mem_homogenizedCone ⟨a, ha.le, y, hy, rfl⟩⟩⟩
  let u₂ : ConeSpace hK hne :=
    ⟨⟨b • (z, 1), mem_coneSubmodule_of_mem_homogenizedCone ⟨b, hb.le, z, hz, rfl⟩⟩⟩
  let v : ι → ConeSpace hK hne := fun j ↦
    ⟨⟨μ j • (e j, 1), mem_coneSubmodule_of_mem_homogenizedCone
      ⟨μ j, hμ_nn j, e j, extremePoints_subset (hE₀ (he_mem j)), rfl⟩⟩⟩
  have hv_nn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ v j := fun j _ ↦
    ConeSpace.nonneg_iff.mpr ⟨μ j, hμ_nn j, e j, extremePoints_subset (hE₀ (he_mem j)), rfl⟩
  have hu₁_nn : 0 ≤ u₁ := ConeSpace.nonneg_iff.mpr ⟨a, ha.le, y, hy, rfl⟩
  let valHom : ConeSpace hK hne →+ V × ℝ :=
    { toFun := ConeSpace.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hsum_val : (∑ j : ι, v j).val = u₁.val + u₂.val := by
    change valHom (∑ j : ι, v j) = u₁.val + u₂.val
    rw [map_sum]
    have hvj : ∀ j : ι, valHom (v j) = μ j • (e j, (1 : ℝ)) := fun _ ↦ rfl
    have hu₁₂ : u₁.val + u₂.val = a • (y, (1 : ℝ)) + b • (z, (1 : ℝ)) := rfl
    rw [hu₁₂]
    simp only [hvj]
    ext
    · simpa [Prod.fst_sum, ← hx_comb] using hx_sum
    · simp only [Prod.snd_sum, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
      exact hμ_sum.trans hab.symm
  have hu₁_le : u₁ ≤ ∑ j : ι, v j := by
    rw [ConeSpace.le_iff, hsum_val, add_sub_cancel_left]
    exact ⟨b, hb.le, z, hz, rfl⟩
  obtain ⟨g, hg, hu₁_eq⟩ :=
    PaperLib.HasRieszDecomposition.exists_finset_sum_decomp Finset.univ hv_nn hu₁_nn hu₁_le
  have hg_ray : ∀ j : ι, ∃ α : ℝ, 0 ≤ α ∧ (g j).val = α • (e j, (1 : ℝ)) := fun j ↦ by
    have hgj_mem : (g j).val ∈ C := ConeSpace.nonneg_iff.mp (hg j (Finset.mem_univ j)).1
    have hrem_mem : (v j).val - (g j).val ∈ C := ConeSpace.le_iff.mp (hg j (Finset.mem_univ j)).2
    obtain ⟨α, hα, p, hp, hgj_eq⟩ := hgj_mem
    obtain ⟨β, hβ, q, hq, hrem_eq⟩ := hrem_mem
    rcases hα.eq_or_lt with rfl | hα_pos
    · exact ⟨0, le_rfl, by simp [hgj_eq]⟩
    rcases hβ.eq_or_lt with rfl | hβ_pos
    · refine ⟨μ j, hμ_nn j, ?_⟩
      have hzero : (v j).val - (g j).val = 0 := by rw [hrem_eq]; simp
      exact (sub_eq_zero.mp hzero).symm
    have hadd : α • (p, (1 : ℝ)) + β • (q, (1 : ℝ)) = μ j • (e j, (1 : ℝ)) := by
      rw [← hgj_eq, ← hrem_eq, add_sub_cancel]
    have hμj_eq : α + β = μ j := by simpa using congr_arg Prod.snd hadd
    have hμj_pos : 0 < μ j := by linarith
    have hpq_eq : (α / μ j) • p + (β / μ j) • q = e j := by
      have h1 : α • p + β • q = μ j • e j := by simpa using congr_arg Prod.fst hadd
      calc
        (α / μ j) • p + (β / μ j) • q = (μ j)⁻¹ • (α • p + β • q) := by
          rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
        _ = (μ j)⁻¹ • (μ j • e j) := by rw [h1]
        _ = e j := inv_smul_smul₀ hμj_pos.ne' (e j)
    have hej_seg : e j ∈ openSegment ℝ p q :=
      ⟨α / μ j, β / μ j, div_pos hα_pos hμj_pos, div_pos hβ_pos hμj_pos,
        by rw [← add_div, hμj_eq, div_self hμj_pos.ne'], hpq_eq⟩
    exact ⟨α, hα_pos.le, by rw [hgj_eq, (hE₀ (he_mem j)).2 hp hq hej_seg]⟩
  choose α hα_nn hα_eq using hg_ray
  have hu₁_val : u₁.val = ∑ j : ι, α j • (e j, (1 : ℝ)) := by
    have hmap : valHom u₁ = ∑ j : ι, valHom (g j) := by
      rw [hu₁_eq, map_sum]
    exact hmap.trans (Finset.sum_congr rfl fun j _ ↦ hα_eq j)
  have hα_sum : ∑ j : ι, α j = a := by
    simpa [Prod.snd_sum, u₁] using (congr_arg Prod.snd hu₁_val).symm
  have hα_fst : ∑ j : ι, α j • e j = a • y := by
    simpa [Prod.fst_sum, u₁] using (congr_arg Prod.fst hu₁_val).symm
  have hy_eq : ∑ j : ι, (a⁻¹ * α j) • e j = y := by
    calc
      ∑ j : ι, (a⁻¹ * α j) • e j = a⁻¹ • ∑ j : ι, α j • e j := by
        simp [Finset.smul_sum, mul_smul]
      _ = a⁻¹ • (a • y) := by rw [hα_fst]
      _ = y := inv_smul_smul₀ ha.ne' y
  exact hy_eq ▸ (convex_convexHull ℝ E₀).sum_mem
    (fun j _ ↦ mul_nonneg (inv_nonneg.mpr ha.le) (hα_nn j))
    (by rw [← Finset.mul_sum, hα_sum, inv_mul_cancel₀ ha.ne'])
    (fun j _ ↦ subset_convexHull ℝ E₀ (he_mem j))

/-- Every Choquet simplex is $k$-neighborly for all $k \in \mathbb{N}$. -/
theorem IsChoquetSimplex.isNeighborly {K : Set V} (hK : IsChoquetSimplex K) (k : ℕ) :
    IsNeighborly k K :=
  ⟨hK.convex, fun _ hS _ ↦ hK.isConvexFace_convexHull_of_subset_extremePoints hS⟩

/-- **Kendall's Theorem**: every Choquet simplex is linearly compact. -/
theorem IsChoquetSimplex.isLinearlyCompact {K : Set V} (hK : IsChoquetSimplex K) :
    IsLinearlyCompact K := by
  rw [isLinearlyCompact_iff_isCompact_preimage]
  refine ⟨hK.convex, fun x₀ hx₀ v hv ↦ ?_⟩
  have hne : K.Nonempty := ⟨x₀, hx₀⟩
  let I : Set ℝ := {t : ℝ | x₀ + t • v ∈ K}
  have h0I : (0 : ℝ) ∈ I := by simpa [I] using hx₀
  have hI_conv : Convex ℝ I := convex_setOf_add_smul_mem hK.convex x₀ v
  by_cases htriv : ∀ t ∈ I, t = 0
  · have hI_zero : {t : ℝ | x₀ + t • v ∈ K} = {0} :=
      Subset.antisymm (fun t ht ↦ mem_singleton_iff.mpr (htriv t ht))
        (singleton_subset_iff.mpr h0I)
    rw [hI_zero]
    exact isCompact_singleton
  push Not at htriv
  obtain ⟨t₁, ht₁I, ht₁_ne⟩ := htriv
  let e₀ : ConeSpace hK hne :=
    ⟨⟨(x₀, 1), mem_coneSubmodule_of_mem_homogenizedCone
      (pair_one_mem_homogenizedCone_iff.mpr hx₀)⟩⟩
  have he₀_nn : 0 ≤ e₀ := ConeSpace.nonneg_iff.mpr (pair_one_mem_homogenizedCone_iff.mpr hx₀)
  let wt₁ : ConeSpace hK hne :=
    ⟨⟨(t₁ • v, 0), (x₀ + t₁ • v, 1), pair_one_mem_homogenizedCone_iff.mpr ht₁I,
      (x₀, 1), pair_one_mem_homogenizedCone_iff.mpr hx₀, by ext <;> simp⟩⟩
  let w : ConeSpace hK hne := t₁⁻¹ • wt₁
  have hw_val : w.val = (v, 0) := by
    have hwt₁ : wt₁.val = (t₁ • v, 0) := rfl
    rw [ConeSpace.val_smul, hwt₁]
    ext <;> simp [inv_smul_smul₀ ht₁_ne]
  have hmem_I_iff : ∀ t : ℝ, t ∈ I ↔ 0 ≤ e₀ + t • w := fun t ↦ by
    rw [ConeSpace.nonneg_iff]
    have hval : (e₀ + t • w).val = (x₀ + t • v, 1) := by
      rw [ConeSpace.val_add, ConeSpace.val_smul, hw_val]
      ext <;> simp [e₀]
    rw [hval, pair_one_mem_homogenizedCone_iff]
    rfl
  have hbdd_above : BddAbove I := by
    by_contra h_unb
    have hn_le : ∀ n : ℕ, 1 ≤ n → (n : ℝ) • (-w) ≤ e₀ := fun n _ ↦ by
      rw [not_bddAbove_iff] at h_unb
      obtain ⟨t, htI, hnt⟩ := h_unb (n : ℝ)
      have hnI : (n : ℝ) ∈ I := hI_conv.ordConnected.out h0I htI ⟨Nat.cast_nonneg n, hnt.le⟩
      have h0le : 0 ≤ e₀ + (n : ℝ) • w := (hmem_I_iff (n : ℝ)).mp hnI
      rw [smul_neg, neg_le_iff_add_nonneg]
      exact h0le
    have hnw : -w ≤ 0 := ConeSpace.archimedean hK hne he₀_nn hn_le
    have hw_mem : (v, (0 : ℝ)) ∈ homogenizedCone K :=
      hw_val ▸ ConeSpace.nonneg_iff.mp (neg_nonpos.mp hnw)
    exact hv (congr_arg Prod.fst (eq_zero_of_mem_homogenizedCone_of_snd_eq_zero hw_mem rfl))
  have hbdd_below : BddBelow I := by
    by_contra h_unb
    have hn_le : ∀ n : ℕ, 1 ≤ n → (n : ℝ) • w ≤ e₀ := fun n _ ↦ by
      rw [not_bddBelow_iff] at h_unb
      obtain ⟨t, htI, htn⟩ := h_unb (-(n : ℝ))
      have hnI : -(n : ℝ) ∈ I :=
        hI_conv.ordConnected.out htI h0I ⟨htn.le, neg_nonpos.mpr (Nat.cast_nonneg n)⟩
      have h0le := (hmem_I_iff (-(n : ℝ))).mp hnI
      rw [neg_smul, ← sub_eq_add_neg] at h0le
      exact sub_nonneg.mp h0le
    have hw_le : w ≤ 0 := ConeSpace.archimedean hK hne he₀_nn hn_le
    have hnw_val : (-w).val = (-v, 0) := by rw [ConeSpace.val_neg, hw_val]; ext <;> simp
    have hnw_mem : (-v, (0 : ℝ)) ∈ homogenizedCone K :=
      hnw_val ▸ ConeSpace.nonneg_iff.mp (neg_nonneg.mpr hw_le)
    exact hv (neg_eq_zero.mp
      (congr_arg Prod.fst (eq_zero_of_mem_homogenizedCone_of_snd_eq_zero hnw_mem rfl)))
  let α : ℝ := sInf I
  let β : ℝ := sSup I
  have hα_lt_β : α < β := by
    rcases lt_or_gt_of_ne ht₁_ne with ht₁_neg | ht₁_pos
    · exact lt_of_le_of_lt (csInf_le hbdd_below ht₁I)
        (lt_of_lt_of_le ht₁_neg (le_csSup hbdd_above h0I))
    · exact lt_of_le_of_lt (csInf_le hbdd_below h0I)
        (lt_of_lt_of_le ht₁_pos (le_csSup hbdd_above ht₁I))
  let t₀ : ℝ := (α + β) / 2
  have hα_lt_t₀ : α < t₀ := by dsimp only [t₀]; linarith
  have ht₀_lt_β : t₀ < β := by dsimp only [t₀]; linarith
  obtain ⟨a₀, ha₀I, ha₀_lt⟩ := exists_lt_of_csInf_lt ⟨0, h0I⟩ hα_lt_t₀
  obtain ⟨b₀, hb₀I, hb₀_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0I⟩ ht₀_lt_β
  have hIco_sub : Ico t₀ β ⊆ I := fun s ⟨hs_lo, hs_hi⟩ ↦ by
    obtain ⟨b, hbI, hb_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0I⟩ hs_hi
    exact hI_conv.ordConnected.out ha₀I hbI ⟨ha₀_lt.le.trans hs_lo, hb_gt.le⟩
  have hIoc_sub : Ioc α t₀ ⊆ I := fun s ⟨hs_lo, hs_hi⟩ ↦ by
    obtain ⟨a, haI, ha_lt⟩ := exists_lt_of_csInf_lt ⟨0, h0I⟩ hs_lo
    exact hI_conv.ordConnected.out haI hb₀I ⟨ha_lt.le, hs_hi.trans hb₀_gt.le⟩
  have hβI : β ∈ I := by
    rw [hmem_I_iff]
    have hbt₀ : 0 < β - t₀ := sub_pos.mpr ht₀_lt_β
    let y_up : ConeSpace hK hne := (β - t₀) • ((-w) ⊔ 0)
    have hy_up_nn : 0 ≤ y_up := by
      rw [← smul_zero (β - t₀)]; exact (ConeSpace.smul_le_smul_iff_of_pos hbt₀).mpr le_sup_right
    have hn_le : ∀ n : ℕ, 1 ≤ n → (n : ℝ) • (-(e₀ + β • w)) ≤ y_up := fun n hn1 ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      let sn : ℝ := β - (β - t₀) / (n : ℝ)
      have hsn_mem : sn ∈ Ico t₀ β :=
        ⟨by linarith [div_le_self hbt₀.le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)],
          sub_lt_self β (div_pos hbt₀ hn_pos)⟩
      have h0le : 0 ≤ (e₀ + β • w) - ((β - t₀) / (n : ℝ)) • w :=
        (show e₀ + sn • w = (e₀ + β • w) - ((β - t₀) / (n : ℝ)) • w by
          dsimp only [sn]; rw [sub_smul]; abel) ▸ (hmem_I_iff sn).mp (hIco_sub hsn_mem)
      have hneg : -(e₀ + β • w) ≤ ((β - t₀) / (n : ℝ)) • (-w) := by
        simpa only [smul_neg] using neg_le_neg (sub_nonneg.mp h0le)
      have hsmul : (n : ℝ) • (-(e₀ + β • w)) ≤ (β - t₀) • (-w) := by
        refine (ConeSpace.smul_le_smul_iff_of_pos hn_pos).mpr hneg |>.trans_eq ?_
        rw [smul_smul, mul_div_cancel₀ _ hn_pos.ne']
      exact hsmul.trans
        ((ConeSpace.smul_le_smul_iff_of_pos hbt₀).mpr (le_sup_left : -w ≤ (-w) ⊔ 0))
    exact neg_nonpos.mp (ConeSpace.archimedean hK hne hy_up_nn hn_le)
  have hαI : α ∈ I := by
    rw [hmem_I_iff]
    have ht₀a : 0 < t₀ - α := sub_pos.mpr hα_lt_t₀
    let y_dn : ConeSpace hK hne := (t₀ - α) • (w ⊔ 0)
    have hy_dn_nn : 0 ≤ y_dn := by
      rw [← smul_zero (t₀ - α)]; exact (ConeSpace.smul_le_smul_iff_of_pos ht₀a).mpr le_sup_right
    have hn_le : ∀ n : ℕ, 1 ≤ n → (n : ℝ) • (-(e₀ + α • w)) ≤ y_dn := fun n hn1 ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      let rn : ℝ := α + (t₀ - α) / (n : ℝ)
      have hrn_mem : rn ∈ Ioc α t₀ :=
        ⟨lt_add_of_pos_right α (div_pos ht₀a hn_pos),
          by linarith [div_le_self ht₀a.le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)]⟩
      have h0le : 0 ≤ (e₀ + α • w) + ((t₀ - α) / (n : ℝ)) • w :=
        (show e₀ + rn • w = (e₀ + α • w) + ((t₀ - α) / (n : ℝ)) • w by
          dsimp only [rn]; rw [add_smul, add_assoc]) ▸ (hmem_I_iff rn).mp (hIoc_sub hrn_mem)
      have hsmul : (n : ℝ) • (-(e₀ + α • w)) ≤ (t₀ - α) • w := by
        refine (ConeSpace.smul_le_smul_iff_of_pos hn_pos).mpr
          (neg_le_iff_add_nonneg'.mpr h0le) |>.trans_eq ?_
        rw [smul_smul, mul_div_cancel₀ _ hn_pos.ne']
      exact hsmul.trans
        ((ConeSpace.smul_le_smul_iff_of_pos ht₀a).mpr (le_sup_left : w ≤ w ⊔ 0))
    exact neg_nonpos.mp (ConeSpace.archimedean hK hne hy_dn_nn hn_le)
  have hI_eq : {t : ℝ | x₀ + t • v ∈ K} = Icc α β :=
    Subset.antisymm (fun s hs ↦ ⟨csInf_le hbdd_below hs, le_csSup hbdd_above hs⟩)
      (hI_conv.ordConnected.out hαI hβI)
  rw [hI_eq]
  exact isCompact_Icc

/-- Every $k$-simplex is linearly compact. -/
theorem IsKSimplex.isLinearlyCompact {k : ℕ} {K : Set V} (hK : IsKSimplex k K) :
    IsLinearlyCompact K :=
  hK.isChoquetSimplex.isLinearlyCompact

/-- Every $k$-simplex is $j$-neighborly for all $j \in \mathbb{N}$. -/
theorem IsKSimplex.isNeighborly {k : ℕ} {K : Set V} (hK : IsKSimplex k K) (j : ℕ) :
    IsNeighborly j K :=
  hK.isChoquetSimplex.isNeighborly j

/-- Hereditary property of the homogenized cone of a convex face: if $F$ is a convex face of $K$,
$u \in \mathrm{homogenizedCone}(K)$, $v \in \mathrm{homogenizedCone}(F)$, and $u \le_{C_K} v$,
then $u \in \mathrm{homogenizedCone}(F)$. -/
private lemma mem_homogenizedCone_of_isConvexFace {K F : Set V} (hF : Set.IsConvexFace K F)
    {u v : V × ℝ} (hu : u ∈ homogenizedCone K) (hv : v ∈ homogenizedCone F)
    (hle : coneLe (homogenizedCone K) u v) :
    u ∈ homogenizedCone F := by
  obtain ⟨r, hr, z, hz, rfl⟩ := hv
  obtain ⟨α, hα, x, hx, rfl⟩ := hu
  obtain ⟨β, hβ, y, hy, hdiff⟩ := hle
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact ⟨0, le_rfl, z, hz, by simp⟩
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · have heq : r • (z, (1 : ℝ)) = α • (x, (1 : ℝ)) :=
      sub_eq_zero.mp (by rw [hdiff]; simp)
    exact heq ▸ ⟨r, hr, z, hz, rfl⟩
  have hadd : α • (x, (1 : ℝ)) + β • (y, (1 : ℝ)) = r • (z, (1 : ℝ)) := by
    rw [← hdiff, add_sub_cancel]
  have hr_eq : α + β = r := by simpa using congr_arg Prod.snd hadd
  have hr_pos : 0 < r := by linarith
  have hxy_eq : (α / r) • x + (β / r) • y = z := by
    have h1 : α • x + β • y = r • z := by simpa using congr_arg Prod.fst hadd
    calc
      (α / r) • x + (β / r) • y = r⁻¹ • (α • x + β • y) := by
        rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
      _ = r⁻¹ • (r • z) := by rw [h1]
      _ = z := inv_smul_smul₀ hr_pos.ne' z
  have hz_seg : z ∈ openSegment ℝ x y :=
    ⟨α / r, β / r, div_pos hα_pos hr_pos, div_pos hβ_pos hr_pos,
      by rw [← add_div, hr_eq, div_self hr_pos.ne'], hxy_eq⟩
  exact ⟨α, hα_pos.le, x, hF.isExtreme.left_mem_of_mem_openSegment hx hy hz hz_seg, rfl⟩

/-- Every convex face $F$ of a Choquet simplex $K$ is itself a Choquet simplex. -/
theorem IsChoquetSimplex.of_isConvexFace {K F : Set V} (hK : IsChoquetSimplex K)
    (hF : Set.IsConvexFace K F) :
    IsChoquetSimplex F := by
  have hmono : homogenizedCone F ⊆ homogenizedCone K := by
    rintro _ ⟨r, hr, x, hx, rfl⟩
    exact ⟨r, hr, x, hF.subset hx, rfl⟩
  have hle_iff : ∀ u ∈ homogenizedCone F, ∀ v ∈ homogenizedCone F,
      coneLe (homogenizedCone F) u v ↔ coneLe (homogenizedCone K) u v := fun u hu v hv ↦ by
    refine ⟨fun h ↦ hmono h, fun h ↦ mem_homogenizedCone_of_isConvexFace hF h hv ?_⟩
    rw [coneLe_iff]
    simpa only [sub_sub_cancel] using hmono hu
  refine ⟨hF.convex, fun a ha b hb ↦ ?_⟩
  obtain ⟨⟨s, hs_mem, hs_a, hs_b, hs_lub⟩, ⟨m, hm_mem, hm_a, hm_b, hm_glb⟩⟩ :=
    hK.2 a (hmono ha) b (hmono hb)
  have hab_F : a + b ∈ homogenizedCone F := add_mem_homogenizedCone hF.convex ha hb
  have ha_ab : coneLe (homogenizedCone K) a (a + b) := by
    rw [coneLe_iff]; simpa only [add_sub_cancel_left] using hmono hb
  have hb_ab : coneLe (homogenizedCone K) b (a + b) := by
    rw [coneLe_iff]; simpa only [add_sub_cancel_right] using hmono ha
  have hs_F : s ∈ homogenizedCone F :=
    mem_homogenizedCone_of_isConvexFace hF hs_mem hab_F (hs_lub (a + b) (hmono hab_F) ha_ab hb_ab)
  have hm_F : m ∈ homogenizedCone F :=
    mem_homogenizedCone_of_isConvexFace hF hm_mem ha hm_a
  refine ⟨⟨s, hs_F, (hle_iff a ha s hs_F).mpr hs_a, (hle_iff b hb s hs_F).mpr hs_b,
      fun u hu hau hbu ↦ (hle_iff s hs_F u hu).mpr
        (hs_lub u (hmono hu) ((hle_iff a ha u hu).mp hau) ((hle_iff b hb u hu).mp hbu))⟩,
    ⟨m, hm_F, (hle_iff m hm_F a ha).mpr hm_a, (hle_iff m hm_F b hb).mpr hm_b,
      fun l hl hla hlb ↦ (hle_iff l hl m hm_F).mpr
        (hm_glb l (hmono hl) ((hle_iff l hl a ha).mp hla) ((hle_iff l hl b hb).mp hlb))⟩⟩

/-- Every convex face $F$ of a $k$-neighborly set $K$ is itself $k$-neighborly. -/
theorem IsNeighborly.of_isConvexFace {K F : Set V} {k : ℕ} (hK : IsNeighborly k K)
    (hF : Set.IsConvexFace K F) :
    IsNeighborly k F := by
  refine ⟨hF.convex, fun S hS hcard ↦ ?_⟩
  have hS_K : (S : Set V) ⊆ K.extremePoints ℝ :=
    hS.trans hF.isExtreme.extremePoints_subset_extremePoints
  have hG_K : Set.IsConvexFace K (convexHull ℝ (S : Set V)) := hK.2 S hS_K hcard
  have hG_sub_F : convexHull ℝ (S : Set V) ⊆ F :=
    convexHull_min (hS.trans extremePoints_subset) hF.convex
  rw [Set.isConvexFace_iff]
  exact ⟨hG_K.convex, ⟨hG_sub_F, fun x₁ hx₁ x₂ hx₂ x hxG hxseg ↦
    hG_K.isExtreme.2 (hF.subset hx₁) (hF.subset hx₂) hxG hxseg⟩⟩

/-- Every convex face $F$ of a linearly compact convex set $K$ is itself linearly compact. -/
theorem IsLinearlyCompact.of_isConvexFace {K F : Set V} (hK : IsLinearlyCompact K)
    (hF : Set.IsConvexFace K F) :
    IsLinearlyCompact F := by
  refine ⟨hF.convex, fun p v hv ⟨x₀, hx₀L, hx₀F⟩ ↦ ?_⟩
  let L : Set V := {x : V | ∃ t : ℝ, p + t • v = x}
  obtain ⟨a, b, hLK⟩ := hK.2 p v hv ⟨x₀, hx₀L, hF.subset hx₀F⟩
  have haLK : a ∈ L ∩ K := hLK.symm ▸ left_mem_segment ℝ a b
  have hbLK : b ∈ L ∩ K := hLK.symm ▸ right_mem_segment ℝ a b
  have hLF_sub : L ∩ F ⊆ segment ℝ a b := hLK ▸ inter_subset_inter_right L hF.subset
  have hmem_seg_cases : ∀ x ∈ segment ℝ a b, x = a ∨ x = b ∨ x ∈ openSegment ℝ a b := by
    rintro x ⟨α, β, hα, hβ, hαβ, rfl⟩
    rcases hα.eq_or_lt with rfl | hα_pos
    · exact Or.inr (Or.inl (by simp [show β = 1 by linarith]))
    rcases hβ.eq_or_lt with rfl | hβ_pos
    · exact Or.inl (by simp [show α = 1 by linarith])
    exact Or.inr (Or.inr ⟨α, β, hα_pos, hβ_pos, hαβ, rfl⟩)
  by_cases hopen : ∃ z ∈ F, z ∈ openSegment ℝ a b
  · obtain ⟨z, hzF, hz_open⟩ := hopen
    have haF : a ∈ F := hF.isExtreme.left_mem_of_mem_openSegment haLK.2 hbLK.2 hzF hz_open
    have hbF : b ∈ F := hF.isExtreme.right_mem_of_mem_openSegment haLK.2 hbLK.2 hzF hz_open
    exact ⟨a, b, Subset.antisymm hLF_sub fun x hxseg ↦
      ⟨(hLK.symm ▸ hxseg).1, hF.convex.segment_subset haF hbF hxseg⟩⟩
  · have hnot_both : ¬ (a ∈ F ∧ b ∈ F) := fun ⟨haF, hbF⟩ ↦
      hopen ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b,
        hF.convex haF hbF (by norm_num) (by norm_num) (by norm_num),
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩⟩
    have hsingleton (hother : ∀ x ∈ F, x ∈ segment ℝ a b → x = x₀) :
        {x : V | ∃ t : ℝ, p + t • v = x} ∩ F = segment ℝ x₀ x₀ := by
      rw [segment_same]
      exact Subset.antisymm (fun x ⟨hxL, hxF⟩ ↦ hother x hxF (hLF_sub ⟨hxL, hxF⟩))
        (singleton_subset_iff.mpr ⟨hx₀L, hx₀F⟩)
    rcases hmem_seg_cases x₀ (hLF_sub ⟨hx₀L, hx₀F⟩) with rfl | rfl | hx₀_open
    · refine ⟨x₀, x₀, hsingleton fun x hxF hxseg ↦ ?_⟩
      rcases hmem_seg_cases x hxseg with rfl | rfl | hx_open
      · rfl
      · exact False.elim (hnot_both ⟨hx₀F, hxF⟩)
      · exact False.elim (hopen ⟨x, hxF, hx_open⟩)
    · refine ⟨x₀, x₀, hsingleton fun x hxF hxseg ↦ ?_⟩
      rcases hmem_seg_cases x hxseg with rfl | rfl | hx_open
      · exact False.elim (hnot_both ⟨hxF, hx₀F⟩)
      · rfl
      · exact False.elim (hopen ⟨x, hxF, hx_open⟩)
    · exact False.elim (hopen ⟨x₀, hx₀F, hx₀_open⟩)

end BasicConvexity

/-! ### Section 5: Non-Degenerate Two-Dimensional Simplex Witness -/

/-- Non-degenerate two-dimensional Euclidean $2$-simplex witness simultaneously instantiating
`IsKSimplex 2`, `IsChoquetSimplex`, `IsLinearlyCompact`, and `IsNeighborly` in $\mathbb{R}^2$. -/
theorem exists_euclidean_two_simplex_choquet_linearlyCompact_neighborly :
    ∃ Δ : Set (Fin 2 → ℝ), IsKSimplex 2 Δ ∧ IsChoquetSimplex Δ ∧
      IsLinearlyCompact Δ ∧ (∀ j, IsNeighborly j Δ) ∧
      ((0 : Fin 2 → ℝ) ∈ Δ ∧ (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ Δ) := by
  let v : Fin 3 → (Fin 2 → ℝ) := ![0, ![1, 0], ![0, 1]]
  have hv_indep : AffineIndependent ℝ v := by
    rw [affineIndependent_iff]
    intro s w hw_sum hw_vsub i hi
    classical
    let w' : Fin 3 → ℝ := fun j ↦ if j ∈ s then w j else 0
    have hw'_sum : w' 0 + w' 1 + w' 2 = 0 := by
      have hsum : ∑ j : Fin 3, w' j = 0 := by
        simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hw_sum
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have hvsub_eq : ∑ j : Fin 3, w' j • v j = 0 := by
      simpa [w', ite_smul, Finset.sum_ite_mem, Finset.univ_inter] using hw_vsub
    have h0 : w' 1 = 0 := by simpa [Fin.sum_univ_three, v] using congr_fun hvsub_eq 0
    have h1 : w' 2 = 0 := by simpa [Fin.sum_univ_three, v] using congr_fun hvsub_eq 1
    have hw'0 : w' 0 = 0 := by linarith
    simpa [w', hi] using (show w' i = 0 by fin_cases i <;> assumption)
  have hK : IsKSimplex 2 (convexHull ℝ (Set.range v)) := ⟨v, hv_indep, rfl⟩
  refine ⟨convexHull ℝ (Set.range v), hK, hK.isChoquetSimplex, hK.isLinearlyCompact,
    hK.isNeighborly, ⟨subset_convexHull ℝ _ ⟨0, rfl⟩, fun hmem ↦ ?_⟩⟩
  have hsub : convexHull ℝ (Set.range v) ⊆ {p : Fin 2 → ℝ | p 0 + p 1 ≤ 1} := by
    refine convexHull_min ?_ fun p hp q hq a b _ _ hab ↦ ?_
    · rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [v]
    · change (a * p 0 + b * q 0) + (a * p 1 + b * q 1) ≤ 1
      have hp' : p 0 + p 1 ≤ 1 := hp; have hq' : q 0 + q 1 ≤ 1 := hq; nlinarith
  linarith [show (1 : ℝ) + 1 ≤ 1 from hsub hmem]

end Papers.arxiv_2606_21391
