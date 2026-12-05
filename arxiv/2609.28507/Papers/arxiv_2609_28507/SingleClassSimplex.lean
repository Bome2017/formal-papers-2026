module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congyi Luo, "A proof of the
   Athanasiadis-Chapoton ordinal-sum conjecture", arXiv:2609.28507v1,
   https://arxiv.org/abs/2609.28507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.NormalizedVolume
public import PaperLib.Combinatorics.LatticePolytope.PolarPreorder

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Positivity

/-!
# The Simplex of a Single Equivalence Class (Appendix A of `arXiv:2609.28507v1`)

This module formalizes Appendix A of Congyi Luo, *"A proof of the Athanasiadis–Chapoton
ordinal-sum conjecture"* (`arXiv:2609.28507v1`), under standard Lean axioms.

When a finite preorder $\tau$ on $d$ elements consists of a single equivalence class ($i \le j$ for
all $i, j$), its only nonempty lower set is the whole ground set, so its polar preorder polytope
$\mathcal{R}_\tau^\vee$ coincides up to coordinate labeling with the simplex
\[
  S_d = \mathrm{conv}(v_0, v_1, \dots, v_d) \subseteq \mathbb{R}^d, \qquad
  v_0 = (1, \dots, 1), \quad v_i = -e_i \ (1 \le i \le d).
\]
Lifting $v_r \in \mathbb{R}^d$ to $w_r = (v_r, 1) \in \mathbb{Z}^{d+1}$ produces a linearly
independent integer generator family whose half-open fundamental parallelepiped
$\Pi = \{\sum_{r=0}^d a_r w_r : 0 \le a_r < 1\}$ contains exactly the $d + 1$ integer points
$(0, k)$ for $0 \le k \le d$. Decomposing cone coefficients into integer and fractional parts
gives an explicit bijection at each dilation height $m \in \mathbb{N}$ and proves
\[
  (1 - X)^{d+1} \mathrm{Ehr}_{S_d}(X) = \sum_{k=0}^d X^k, \qquad
  h^*(S_d; X) = \sum_{k=0}^d X^k, \qquad
  \mathrm{Vol}_{\mathbb{Z}}(S_d) = d + 1,
\]
together with transport to arbitrary finite indiscrete preorders.

## Main declarations

- `Papers.arxiv_2609_28507.singleClassVertex`, `Papers.arxiv_2609_28507.singleClassSimplex`:
  vertices $v_0, \dots, v_d$ and simplex $S_d \subseteq \mathbb{R}^d$, with
  `affineIndependent_singleClassVertex`, `zero_mem_interior_singleClassSimplex`, and
  `affineDim_singleClassSimplex`.
- `Papers.arxiv_2609_28507.IndiscretePreorder`,
  `Papers.arxiv_2609_28507.lowerSet_eq_top_of_forall_le`,
  `Papers.arxiv_2609_28507.reindexPolytope_polarPreorderPolytope_of_forall_le`: single-class
  preorder type synonym and identification of $\mathcal{R}_\tau^\vee$ with $S_d$ whenever
  $\forall i\, j,\ i \le j$.
- `Papers.arxiv_2609_28507.singleClassConeVec`,
  `Papers.arxiv_2609_28507.linearIndependent_singleClassConeVec`,
  `Papers.arxiv_2609_28507.singleClassParallelepiped`,
  `Papers.arxiv_2609_28507.mem_singleClassParallelepiped_iff`,
  `Papers.arxiv_2609_28507.singleClassConeEquiv`,
  `Papers.arxiv_2609_28507.ehrCount_singleClassSimplex`: cone generators, half-open parallelepiped
  characterization, floor-fractional cone bijection, and exact Ehrhart count.
- `Papers.arxiv_2609_28507.one_sub_X_pow_mul_ehrhartSeries_singleClassSimplex`,
  `Papers.arxiv_2609_28507.hStarPoly_singleClassSimplex`,
  `Papers.arxiv_2609_28507.hasEhrhartRationalSeries_singleClassSimplex`,
  `Papers.arxiv_2609_28507.normalizedVolume_singleClassSimplex`: Ehrhart series, $h^*$-polynomial,
  rationality, and normalized volume of $S_d$ and arbitrary finite indiscrete preorders.

## Source correspondence

- `sections/equivalence.tex` (`arXiv:2609.28507v1`,
  `\label{app:single}`):
  - Simplex $S_d$ (`equivalence.tex:8-14`): `Papers.arxiv_2609_28507.singleClassVertex`,
    `Papers.arxiv_2609_28507.singleClassSimplex`,
    `Papers.arxiv_2609_28507.affineIndependent_singleClassVertex`,
    `Papers.arxiv_2609_28507.IndiscretePreorder`,
    `Papers.arxiv_2609_28507.lowerSet_eq_top_of_forall_le`,
    `Papers.arxiv_2609_28507.reindexPolytope_polarPreorderPolytope_of_forall_le`,
    `Papers.arxiv_2609_28507.zero_mem_interior_singleClassSimplex`,
    `Papers.arxiv_2609_28507.affineDim_singleClassSimplex`
  - Cone and parallelepiped (`equivalence.tex:22-45`): `Papers.arxiv_2609_28507.singleClassConeVec`,
    `Papers.arxiv_2609_28507.linearIndependent_singleClassConeVec`,
    `Papers.arxiv_2609_28507.singleClassParallelepiped`,
    `Papers.arxiv_2609_28507.mem_singleClassParallelepiped_iff`,
    `Papers.arxiv_2609_28507.singleClassConeEquiv`,
    `Papers.arxiv_2609_28507.ehrCount_singleClassSimplex_nat`,
    `Papers.arxiv_2609_28507.ehrCount_singleClassSimplex`
  - `\label{equivalenceclass}` (`equivalence.tex:15-20`):
    `Papers.arxiv_2609_28507.one_sub_X_pow_mul_ehrhartSeries_singleClassSimplex`,
    `Papers.arxiv_2609_28507.hStarPoly_singleClassSimplex`,
    `Papers.arxiv_2609_28507.hasEhrhartRationalSeries_singleClassSimplex`,
    `Papers.arxiv_2609_28507.normalizedVolume_singleClassSimplex`,
    `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_of_forall_le`,
    `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_of_forall_le_finite`,
    `Papers.arxiv_2609_28507.hasEhrhartRationalSeries_polarPreorderPolytope_of_forall_le`,
    `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_of_forall_le`
-/

@[expose] public section

open scoped Pointwise Polynomial

namespace Papers.arxiv_2609_28507

open Order LatticePolytope

/-! ### Simplex $S_d$ of a single equivalence class and indiscrete preorders -/

section SingleClassSimplex

/-- The $r$-th vertex of the single-equivalence-class simplex $S_d \subseteq \mathbb{R}^d$:
$v_0 = (1, \dots, 1)$ and $v_{i+1} = -e_i$ for $i \in \mathrm{Fin}\, d$. -/
noncomputable def singleClassVertex {d : ℕ} (r : Fin (d + 1)) : Fin d → ℝ :=
  Fin.cases (fun _ ↦ 1) (fun i ↦ negBasisVec i) r

/-- Definitional characterization of `Order.singleClassVertex`. -/
theorem singleClassVertex_def {d : ℕ} (r : Fin (d + 1)) :
    singleClassVertex r = Fin.cases (fun _ ↦ 1) (fun i ↦ negBasisVec i) r := rfl

@[simp, grind =] lemma singleClassVertex_zero {d : ℕ} :
    singleClassVertex (0 : Fin (d + 1)) = fun _ ↦ 1 := rfl

@[simp, grind =] lemma singleClassVertex_succ {d : ℕ} (i : Fin d) :
    singleClassVertex i.succ = negBasisVec i := rfl

private lemma sum_smul_singleClassVertex_apply {d : ℕ} (c : Fin (d + 1) → ℝ) (i : Fin d) :
    (∑ r : Fin (d + 1), c r • singleClassVertex r) i = c 0 - c i.succ := by
  rw [Finset.sum_apply, Fin.sum_univ_succ, Pi.smul_apply, singleClassVertex_zero, smul_eq_mul,
    mul_one, Finset.sum_eq_single i]
  · rw [Pi.smul_apply, singleClassVertex_succ, negBasisVec_apply_self, smul_eq_mul]; ring
  · intro k _ hki
    rw [Pi.smul_apply, singleClassVertex_succ, negBasisVec_apply_of_ne hki.symm, smul_eq_mul,
      mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The simplex $S_d = \mathrm{conv}(v_0, \dots, v_d) \subseteq \mathbb{R}^d$ associated with a
single equivalence class of cardinality $d$. -/
noncomputable def singleClassSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range (singleClassVertex (d := d)))

/-- Definitional characterization of `Order.singleClassSimplex`. -/
theorem singleClassSimplex_def (d : ℕ) :
    singleClassSimplex d = convexHull ℝ (Set.range (singleClassVertex (d := d))) := rfl

/-- Every vertex `Order.singleClassVertex r` belongs to `Order.singleClassSimplex d`. -/
theorem singleClassVertex_mem_singleClassSimplex {d : ℕ} (r : Fin (d + 1)) :
    singleClassVertex r ∈ singleClassSimplex d :=
  subset_convexHull ℝ _ ⟨r, rfl⟩

/-- `Order.singleClassSimplex d` is convex over $\mathbb{R}$. -/
theorem convex_singleClassSimplex (d : ℕ) : Convex ℝ (singleClassSimplex d) :=
  convex_convexHull ℝ _

/-- `Order.singleClassSimplex d` is compact in $\mathbb{R}^d$. -/
theorem isCompact_singleClassSimplex (d : ℕ) : IsCompact (singleClassSimplex d) :=
  (Set.finite_range (singleClassVertex (d := d))).isCompact_convexHull ℝ

/-- `Order.singleClassSimplex d` is nonempty for every $d \in \mathbb{N}$. -/
theorem singleClassSimplex_nonempty (d : ℕ) : (singleClassSimplex d).Nonempty :=
  ⟨singleClassVertex 0, singleClassVertex_mem_singleClassSimplex 0⟩

/-- In dimension $0$, `Order.singleClassSimplex 0` is `{0}`. -/
@[simp] theorem singleClassSimplex_zero : singleClassSimplex 0 = {0} := by
  have hrng : Set.range (singleClassVertex (d := 0)) = {0} := by
    ext x; exact ⟨fun _ ↦ Subsingleton.elim x 0, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  rw [singleClassSimplex_def, hrng, convexHull_singleton]

/-- Explicit barycentric characterization of membership in `Order.singleClassSimplex d`. -/
theorem mem_singleClassSimplex_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ singleClassSimplex d ↔
      ∃ w : Fin (d + 1) → ℝ, (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧
        x = ∑ r : Fin (d + 1), w r • singleClassVertex r := by
  let S : Set (Fin d → ℝ) := {y | ∃ w : Fin (d + 1) → ℝ, (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧
    y = ∑ r : Fin (d + 1), w r • singleClassVertex r}
  have hconv : Convex ℝ S := by
    rintro _ ⟨w₁, hw₁, hs₁, rfl⟩ _ ⟨w₂, hw₂, hs₂, rfl⟩ a b ha hb hab
    refine ⟨fun r ↦ a * w₁ r + b * w₂ r,
      fun r ↦ add_nonneg (mul_nonneg ha (hw₁ r)) (mul_nonneg hb (hw₂ r)), ?_, ?_⟩
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs₁, hs₂, mul_one, hab]
    · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hsub : singleClassSimplex d ⊆ S := by
    rw [singleClassSimplex_def]
    refine convexHull_min ?_ hconv
    rintro _ ⟨r₀, rfl⟩
    refine ⟨Pi.single r₀ 1, fun r ↦ ?_, by simp, ?_⟩
    · by_cases hr : r = r₀ <;> simp [hr]
    · rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr])
        (fun h ↦ absurd (Finset.mem_univ r₀) h), Pi.single_eq_same, one_smul]
  refine ⟨fun hx ↦ hsub hx, ?_⟩
  rintro ⟨w, hw, hsum, rfl⟩
  exact (convex_singleClassSimplex d).sum_mem (fun r _ ↦ hw r) hsum
    (fun r _ ↦ singleClassVertex_mem_singleClassSimplex r)

/-- The vertices $v_0, \dots, v_d$ of `Order.singleClassSimplex d` are affinely independent over
$\mathbb{R}$ for every $d \in \mathbb{N}$. -/
theorem affineIndependent_singleClassVertex (d : ℕ) :
    AffineIndependent ℝ (singleClassVertex (d := d)) := by
  rw [affineIndependent_iff_of_fintype]
  intro c hc_sum hc_vsub
  rw [Finset.univ.weightedVSub_eq_linear_combination hc_sum] at hc_vsub
  have hcoord : ∀ i : Fin d, c i.succ = c 0 := fun i ↦ by
    have hi := congrFun hc_vsub i
    rw [sum_smul_singleClassVertex_apply, Pi.zero_apply] at hi; linarith
  have hc0 : c 0 = 0 := by
    rw [Fin.sum_univ_succ] at hc_sum
    have hsum_eq : ∑ i : Fin d, c i.succ = (d : ℝ) * c 0 := by
      simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum_eq] at hc_sum
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    nlinarith
  exact Fin.cases hc0 (fun i ↦ (hcoord i).trans hc0)

/-- Type synonym equipping `E` with the indiscrete (single-equivalence-class) preorder in which
$x \le y$ holds for all $x, y \in E$. -/
def IndiscretePreorder.{u} (E : Type u) : Type u := E

/-- Canonical bijection between `E` and `Order.IndiscretePreorder E`. -/
def IndiscretePreorder.of.{u} (E : Type u) : E ≃ IndiscretePreorder E := Equiv.refl E

/-- Indiscrete `Preorder` instance on `Order.IndiscretePreorder E`, relating every pair of elements.
-/
instance instPreorderIndiscretePreorder (E : Type*) : Preorder (IndiscretePreorder E) where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := by simp

@[simp] theorem indiscretePreorder_le {E : Type*} (x y : IndiscretePreorder E) : x ≤ y := trivial

@[simp] theorem not_indiscretePreorder_lt {E : Type*} (x y : IndiscretePreorder E) : ¬ x < y := id

/-- `Fintype` instance on `Order.IndiscretePreorder E`. -/
instance instFintypeIndiscretePreorder (E : Type*) [Fintype E] :
    Fintype (IndiscretePreorder E) := ‹Fintype E›

@[simp] theorem card_indiscretePreorder (E : Type*) [Fintype E] :
    Fintype.card (IndiscretePreorder E) = Fintype.card E := rfl

/-- `Finite` instance on `Order.IndiscretePreorder E`. -/
instance instFiniteIndiscretePreorder (E : Type*) [Finite E] :
    Finite (IndiscretePreorder E) := ‹Finite E›

@[simp] theorem natCard_indiscretePreorder (E : Type*) :
    Nat.card (IndiscretePreorder E) = Nat.card E := rfl

/-- `IsEmpty` instance on `Order.IndiscretePreorder E`. -/
instance instIsEmptyIndiscretePreorder (E : Type*) [IsEmpty E] :
    IsEmpty (IndiscretePreorder E) := ‹IsEmpty E›

/-- `Nonempty` instance on `Order.IndiscretePreorder E`. -/
instance instNonemptyIndiscretePreorder (E : Type*) [Nonempty E] :
    Nonempty (IndiscretePreorder E) := ‹Nonempty E›

/-- In any preorder where every pair of elements satisfies $i \le j$, every nonempty lower set is
the whole space `⊤`. -/
theorem lowerSet_eq_top_of_forall_le {E : Type*} [Preorder E] (hE : ∀ i j : E, i ≤ j)
    {I : LowerSet E} (hI : (I : Set E).Nonempty) : I = ⊤ := by
  rcases hI with ⟨i₀, hi₀⟩
  ext j
  exact ⟨fun _ ↦ Set.mem_univ j, fun _ ↦ I.lower (hE j i₀) hi₀⟩

/-- Reindexing `Order.polarPreorderPolytope E` along any bijection $e : E \simeq \mathrm{Fin}\, d$
when all elements of $E$ are mutually comparable (`∀ i j, i ≤ j`) yields
`Order.singleClassSimplex d`. -/
theorem reindexPolytope_polarPreorderPolytope_of_forall_le {E : Type*} [Preorder E] {d : ℕ}
    (hE : ∀ i j : E, i ≤ j) (e : E ≃ Fin d) :
    LatticePolytope.reindexPolytope e (polarPreorderPolytope E) = singleClassSimplex d := by
  cases d with
  | zero =>
    have : IsEmpty E := e.isEmpty
    rw [polarPreorderPolytope_of_isEmpty, singleClassSimplex_zero]
    ext y; rw [LatticePolytope.mem_reindexPolytope, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ Subsingleton.elim y 0, fun _ ↦ Subsingleton.elim (y ∘ e) 0⟩
  | succ n =>
    have : Nonempty E := ⟨e.symm 0⟩
    let L : (E → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
    let Lm : (E → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) := L.toLinearMap
    have hreindex : LatticePolytope.reindexPolytope e (polarPreorderPolytope E) =
        Lm '' (polarPreorderPolytope E) := by
      ext y; rw [LatticePolytope.mem_reindexPolytope]
      exact ⟨fun hy ↦ ⟨y ∘ e, hy, funext fun k ↦ by simp [Lm, L]⟩,
        fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa [Lm, L, Function.comp_def] using hx⟩
    have hneg : ∀ i : E, Lm (negBasisVec i) = negBasisVec (e i) := fun i ↦ funext fun j ↦ by
      change negBasisVec i (e.symm j) = negBasisVec (e i) j
      by_cases hj : j = e i
      · subst hj; simp
      · rw [negBasisVec_apply_of_ne (fun h ↦ hj (by rw [← h, e.apply_symm_apply])),
          negBasisVec_apply_of_ne hj]
    rw [hreindex, polarPreorderPolytope_of_nonempty, Lm.image_convexHull, singleClassSimplex_def]
    congr 1; ext w
    simp only [Set.mem_image, mem_polarPreorderGenerators, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, ⟨i, rfl⟩ | ⟨I, hI, rfl⟩, rfl⟩
      · exact ⟨(e i).succ, (hneg i).symm⟩
      · rw [lowerSet_eq_top_of_forall_le hE hI, LowerSet.coe_top, orderIdealIndicator_univ]
        exact ⟨0, funext fun _ ↦ rfl⟩
    · rintro ⟨r, rfl⟩
      refine Fin.cases ?_ (fun j ↦ ?_) r
      · refine ⟨orderIdealIndicator ((⊤ : LowerSet E) : Set E),
          Or.inr ⟨⊤, ⟨e.symm 0, trivial⟩, rfl⟩, ?_⟩
        rw [LowerSet.coe_top, orderIdealIndicator_univ]; exact funext fun _ ↦ rfl
      · exact ⟨negBasisVec (e.symm j), Or.inl ⟨e.symm j, rfl⟩, by simp [hneg]⟩

/-- For $d \ge 1$, the origin $0 \in \mathbb{R}^d$ lies in the interior of
`Order.singleClassSimplex d`. -/
theorem zero_mem_interior_singleClassSimplex {d : ℕ} (hd : 1 ≤ d) :
    (0 : Fin d → ℝ) ∈ interior (singleClassSimplex d) := by
  have : Nonempty (IndiscretePreorder (Fin d)) := ⟨⟨0, hd⟩⟩
  have hset : singleClassSimplex d = polarPreorderPolytope (IndiscretePreorder (Fin d)) := by
    rw [← reindexPolytope_polarPreorderPolytope_of_forall_le
      (fun i j : IndiscretePreorder (Fin d) ↦ indiscretePreorder_le i j)
      (IndiscretePreorder.of (Fin d)).symm]
    ext y; rw [LatticePolytope.mem_reindexPolytope]; rfl
  rw [hset]
  exact zero_mem_interior_polarPreorderPolytope (IndiscretePreorder (Fin d))

/-- The affine dimension of `Order.singleClassSimplex d` equals $d$ for every $d \in \mathbb{N}$
(including $d = 0$). -/
theorem affineDim_singleClassSimplex (d : ℕ) :
    LatticePolytope.affineDim (singleClassSimplex d) = d := by
  rw [← reindexPolytope_polarPreorderPolytope_of_forall_le
      (fun i j : IndiscretePreorder (Fin d) ↦ indiscretePreorder_le i j)
      (IndiscretePreorder.of (Fin d)).symm,
    LatticePolytope.affineDim_reindexPolytope, affineDim_polarPreorderPolytope,
    card_indiscretePreorder, Fintype.card_fin]

end SingleClassSimplex

/-! ### Cone over $S_d$ and half-open fundamental parallelepiped -/

section ConeAndParallelepiped

/-- Lifted integer cone generator $w_r = (v_r, 1) \in \mathbb{Z}^{d + 1}$ of the cone over
`Order.singleClassSimplex d`, placing spatial coordinates on `i.castSucc` ($i \in \mathrm{Fin}\, d$)
and height $1$ at `Fin.last d`. -/
def singleClassConeVec {d : ℕ} (r : Fin (d + 1)) : Fin (d + 1) → ℤ :=
  Fin.cases (fun _ ↦ 1)
    (fun i j ↦ if j = i.castSucc then -1 else if j = Fin.last d then 1 else 0) r

/-- Definitional characterization of `Order.singleClassConeVec`. -/
theorem singleClassConeVec_def {d : ℕ} (r : Fin (d + 1)) :
    singleClassConeVec r =
      Fin.cases (fun _ ↦ 1)
        (fun i j ↦ if j = i.castSucc then -1 else if j = Fin.last d then 1 else 0) r := rfl

/-- Every cone generator $w_r$ has last (height) coordinate equal to $1$. -/
@[simp] theorem singleClassConeVec_last {d : ℕ} (r : Fin (d + 1)) :
    singleClassConeVec r (Fin.last d) = 1 := by
  refine Fin.cases rfl (fun i ↦ ?_) r
  rw [singleClassConeVec_def, Fin.cases_succ, ite_eq_right (Fin.castSucc_lt_last i).ne',
    ite_eq_left rfl]

/-- Spatial projection bridge: at `i.castSucc`, `(singleClassConeVec r i.castSucc : ℝ)` equals
`singleClassVertex r i`. -/
@[simp] theorem singleClassConeVec_castSucc {d : ℕ} (r : Fin (d + 1)) (i : Fin d) :
    (singleClassConeVec r i.castSucc : ℝ) = singleClassVertex r i := by
  refine Fin.cases (by simp [singleClassConeVec_def]) (fun k ↦ ?_) r
  rw [singleClassConeVec_def, Fin.cases_succ, singleClassVertex_succ]
  by_cases hik : i = k
  · subst hik; simp
  · rw [ite_eq_right (Fin.castSucc_inj.not.mpr hik), ite_eq_right (Fin.castSucc_lt_last i).ne,
      negBasisVec_apply_of_ne hik, Int.cast_zero]

private lemma sum_smul_singleClassConeVec_castSucc {d : ℕ} (c : Fin (d + 1) → ℝ) (i : Fin d) :
    (∑ r : Fin (d + 1), c r • LatticePolytope.intCast (singleClassConeVec r)) i.castSucc =
      c 0 - c i.succ := by
  have hsum : (∑ r : Fin (d + 1), c r • LatticePolytope.intCast (singleClassConeVec r)) i.castSucc =
      (∑ r : Fin (d + 1), c r • singleClassVertex r) i := by
    simp only [Finset.sum_apply, Pi.smul_apply, LatticePolytope.intCast_apply,
      singleClassConeVec_castSucc]
  rw [hsum, sum_smul_singleClassVertex_apply]

private lemma sum_smul_singleClassConeVec_last {d : ℕ} (c : Fin (d + 1) → ℝ) :
    (∑ r : Fin (d + 1), c r • LatticePolytope.intCast (singleClassConeVec r)) (Fin.last d) =
      ∑ r : Fin (d + 1), c r := by
  simp only [Finset.sum_apply, Pi.smul_apply, LatticePolytope.intCast_apply,
    singleClassConeVec_last, Int.cast_one, smul_eq_mul, mul_one]

/-- The cone generators $w_0, \dots, w_d \in \mathbb{R}^{d+1}$ are linearly independent over
$\mathbb{R}$ for every $d \in \mathbb{N}$. -/
theorem linearIndependent_singleClassConeVec (d : ℕ) :
    LinearIndependent ℝ
      (fun r : Fin (d + 1) ↦ LatticePolytope.intCast (singleClassConeVec (d := d) r)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoord : ∀ i : Fin d, c i.succ = c 0 := fun i ↦ by
    have hi := congrFun hc i.castSucc
    rw [sum_smul_singleClassConeVec_castSucc, Pi.zero_apply] at hi; linarith
  have hc0 : c 0 = 0 := by
    have hlast := congrFun hc (Fin.last d)
    rw [sum_smul_singleClassConeVec_last, Pi.zero_apply, Fin.sum_univ_succ] at hlast
    have hsum_eq : ∑ i : Fin d, c i.succ = (d : ℝ) * c 0 := by
      simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum_eq] at hlast
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    nlinarith
  exact Fin.cases hc0 (fun i ↦ (hcoord i).trans hc0)

/-- Integer lattice points in the half-open fundamental parallelepiped
$\Pi = \{\sum_{r=0}^d a_r w_r : 0 \le a_r < 1\} \subseteq \mathbb{R}^{d+1}$ of the cone over
`Order.singleClassSimplex d`. -/
def singleClassParallelepiped (d : ℕ) : Set (Fin (d + 1) → ℤ) :=
  {q | ∃ a : Fin (d + 1) → ℝ, (∀ r, 0 ≤ a r ∧ a r < 1) ∧
    LatticePolytope.intCast q =
      ∑ r : Fin (d + 1), a r • LatticePolytope.intCast (singleClassConeVec r)}

/-- Definitional characterization of `Order.singleClassParallelepiped`. -/
theorem singleClassParallelepiped_def (d : ℕ) :
    singleClassParallelepiped d =
      {q | ∃ a : Fin (d + 1) → ℝ, (∀ r, 0 ≤ a r ∧ a r < 1) ∧
        LatticePolytope.intCast q =
          ∑ r : Fin (d + 1), a r • LatticePolytope.intCast (singleClassConeVec r)} := rfl

/-- Exact characterization of the integer lattice points in the half-open fundamental parallelepiped
$\Pi$: $q \in \Pi \cap \mathbb{Z}^{d+1}$ if and only if all spatial coordinates vanish and the
height coordinate $q_{d+1}$ lies in $\{0, 1, \dots, d\}$. -/
theorem mem_singleClassParallelepiped_iff {d : ℕ} {q : Fin (d + 1) → ℤ} :
    q ∈ singleClassParallelepiped d ↔
      (∀ i : Fin d, q i.castSucc = 0) ∧ 0 ≤ q (Fin.last d) ∧ q (Fin.last d) ≤ (d : ℤ) := by
  rw [singleClassParallelepiped_def, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, hq⟩
    have hspatial : ∀ i : Fin d, q i.castSucc = 0 ∧ a i.succ = a 0 := fun i ↦ by
      have hi := congrFun hq i.castSucc
      rw [LatticePolytope.intCast_apply, sum_smul_singleClassConeVec_castSucc] at hi
      have hlo : -1 < q i.castSucc :=
        Int.cast_lt (R := ℝ).mp (by push_cast; linarith [(ha 0).1, (ha i.succ).2])
      have hhi : q i.castSucc < 1 :=
        Int.cast_lt (R := ℝ).mp (by push_cast; linarith [(ha 0).2, (ha i.succ).1])
      have hq0 : q i.castSucc = 0 := by omega
      exact ⟨hq0, by rw [hq0, Int.cast_zero] at hi; linarith⟩
    have hlast := congrFun hq (Fin.last d)
    rw [LatticePolytope.intCast_apply, sum_smul_singleClassConeVec_last, Fin.sum_univ_succ] at hlast
    have hsum_a : ∑ i : Fin d, a i.succ = (d : ℝ) * a 0 := by
      simp_rw [(hspatial _).2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum_a] at hlast
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hq_nonneg : (0 : ℝ) ≤ (q (Fin.last d) : ℝ) := by
      have := mul_nonneg hd1.le (ha 0).1; linarith
    have hq_lt' : q (Fin.last d) < (d : ℤ) + 1 := Int.cast_lt (R := ℝ).mp (by
      push_cast; have := mul_lt_mul_of_pos_left (ha 0).2 hd1; linarith)
    exact ⟨fun i ↦ (hspatial i).1, by exact_mod_cast hq_nonneg, by omega⟩
  · rintro ⟨hq_sp, hq_lo, hq_hi⟩
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    let a0 : ℝ := (q (Fin.last d) : ℝ) / ((d : ℝ) + 1)
    have ha0_lo : 0 ≤ a0 := div_nonneg (by exact_mod_cast hq_lo) hd1.le
    have ha0_hi : a0 < 1 := (div_lt_one hd1).mpr (by
      have : (q (Fin.last d) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hq_hi
      linarith)
    refine ⟨fun _ ↦ a0, fun _ ↦ ⟨ha0_lo, ha0_hi⟩, funext fun j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [LatticePolytope.intCast_apply, sum_smul_singleClassConeVec_last, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      dsimp only [a0]; field_simp [hd1.ne']; push_cast; ring
    · rw [LatticePolytope.intCast_apply, sum_smul_singleClassConeVec_castSucc, sub_self, hq_sp i,
        Int.cast_zero]

/-- Cone-section characterization: $z \in \mathbb{Z}^d$ lies in $L_m(S_d)$ if and only if
$(z, m) \in \mathbb{Z}^{d+1}$ belongs to the nonnegative cone generated by $w_0, \dots, w_d$. -/
theorem mem_latticeSet_singleClassSimplex_iff_cone {d m : ℕ} {z : Fin d → ℤ} :
    z ∈ LatticePolytope.latticeSet (singleClassSimplex d) m ↔
      ∃ lam : Fin (d + 1) → ℝ, (∀ r, 0 ≤ lam r) ∧
        LatticePolytope.intCast (Fin.lastCases (m : ℤ) z) =
          ∑ r : Fin (d + 1), lam r • LatticePolytope.intCast (singleClassConeVec r) := by
  constructor
  · intro hz
    rcases LatticePolytope.mem_latticeSet.mp hz with ⟨x, hx, hmx⟩
    obtain ⟨w, hw, hw_sum, rfl⟩ := mem_singleClassSimplex_iff.mp hx
    refine ⟨fun r ↦ (m : ℝ) * w r, fun r ↦ mul_nonneg (Nat.cast_nonneg m) (hw r),
      funext fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
    · rw [LatticePolytope.intCast_apply, Fin.lastCases_last, sum_smul_singleClassConeVec_last,
        ← Finset.mul_sum, hw_sum, mul_one, Int.cast_natCast]
    · rw [LatticePolytope.intCast_apply, Fin.lastCases_castSucc,
        sum_smul_singleClassConeVec_castSucc, ← mul_sub, ← sum_smul_singleClassVertex_apply]
      exact (congrFun hmx i).symm
  · rintro ⟨lam, hlam, heq⟩
    have hlast := congrFun heq (Fin.last d)
    rw [LatticePolytope.intCast_apply, Fin.lastCases_last, Int.cast_natCast,
      sum_smul_singleClassConeVec_last] at hlast
    by_cases hm : m = 0
    · subst hm; rw [Nat.cast_zero] at hlast
      have hlam0 : ∀ r, lam r = 0 := fun r ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hlam k)).mp hlast.symm r (Finset.mem_univ r)
      have hz0 : z = 0 := funext fun i ↦ by
        have hi := congrFun heq i.castSucc
        rw [LatticePolytope.intCast_apply, Fin.lastCases_castSucc,
          sum_smul_singleClassConeVec_castSucc, hlam0 0, hlam0 i.succ, sub_zero] at hi
        exact Int.cast_eq_zero.mp hi
      rw [hz0, LatticePolytope.latticeSet_zero_of_nonempty (singleClassSimplex_nonempty d)]
      exact Set.mem_singleton 0
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [LatticePolytope.mem_latticeSet]
      refine ⟨∑ r : Fin (d + 1), (lam r / (m : ℝ)) • singleClassVertex r,
        mem_singleClassSimplex_iff.mpr ⟨fun r ↦ lam r / (m : ℝ),
          fun r ↦ div_nonneg (hlam r) hm_pos.le,
          by rw [← Finset.sum_div, ← hlast, div_self hm_pos.ne'], rfl⟩,
        funext fun i ↦ ?_⟩
      have hi := congrFun heq i.castSucc
      rw [LatticePolytope.intCast_apply, Fin.lastCases_castSucc,
        sum_smul_singleClassConeVec_castSucc] at hi
      change (m : ℝ) * (∑ r : Fin (d + 1), (lam r / (m : ℝ)) • singleClassVertex r) i = (z i : ℝ)
      rw [sum_smul_singleClassVertex_apply, ← sub_div, ← hi, mul_div_cancel₀ _ hm_pos.ne']

/-- Every pair $(k, n) \in \mathrm{Fin}(d + 1) \times \mathbb{N}^{d + 1}$ with
$k + \sum_{r=0}^d n_r = m$ defines a lattice point $z_i = n_0 - n_{i+1}$ in $L_m(S_d)$. -/
theorem singleClassConeFromPair_mem {d m : ℕ}
    (p : {p : Fin (d + 1) × (Fin (d + 1) → ℕ) // p.1.val + ∑ r : Fin (d + 1), p.2 r = m}) :
    (fun i : Fin d ↦ (p.1.2 0 : ℤ) - (p.1.2 i.succ : ℤ)) ∈
      LatticePolytope.latticeSet (singleClassSimplex d) m := by
  rcases p with ⟨⟨k, n⟩, hkn⟩
  dsimp only at hkn ⊢
  rw [mem_latticeSet_singleClassSimplex_iff_cone]
  let qk : Fin (d + 1) → ℤ := Fin.lastCases (k.val : ℤ) 0
  have hqk : qk ∈ singleClassParallelepiped d :=
    mem_singleClassParallelepiped_iff.mpr
      ⟨fun i ↦ by simp [qk], by simp [qk],
        by simpa [qk] using Int.ofNat_le.mpr (Nat.le_of_lt_succ k.isLt)⟩
  obtain ⟨a, ha, hqa⟩ := hqk
  refine ⟨fun r ↦ (n r : ℝ) + a r, fun r ↦ add_nonneg (Nat.cast_nonneg _) (ha r).1,
    funext fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
  · have hj_a := congrFun hqa (Fin.last d)
    rw [LatticePolytope.intCast_apply, Fin.lastCases_last, Int.cast_natCast,
      sum_smul_singleClassConeVec_last, Finset.sum_add_distrib]
    rw [LatticePolytope.intCast_apply, sum_smul_singleClassConeVec_last] at hj_a
    simp only [qk, Fin.lastCases_last, Int.cast_natCast] at hj_a
    have hcast : (m : ℝ) = (k.val : ℝ) + ∑ r : Fin (d + 1), (n r : ℝ) := by
      exact_mod_cast hkn.symm
    linarith
  · have hj_a := congrFun hqa i.castSucc
    rw [LatticePolytope.intCast_apply, Fin.lastCases_castSucc,
      sum_smul_singleClassConeVec_castSucc]
    rw [LatticePolytope.intCast_apply, sum_smul_singleClassConeVec_castSucc] at hj_a
    simp only [qk, Fin.lastCases_castSucc, Pi.zero_apply, Int.cast_zero] at hj_a
    push_cast; linarith

/-- Bijectivity of the floor-fractional cone reconstruction map
$(k, n) \mapsto (n_0 - n_{i+1})_{i < d}$ onto $L_m(S_d)$. -/
theorem singleClassConeFromPair_bijective (d m : ℕ) :
    Function.Bijective
      (fun p : {p : Fin (d + 1) × (Fin (d + 1) → ℕ) // p.1.val + ∑ r : Fin (d + 1), p.2 r = m} ↦
        (⟨fun i : Fin d ↦ (p.1.2 0 : ℤ) - (p.1.2 i.succ : ℤ),
          singleClassConeFromPair_mem p⟩ :
          LatticePolytope.latticeSet (singleClassSimplex d) m)) := by
  refine ⟨fun ⟨(k₁, n₁), h₁⟩ ⟨(k₂, n₂), h₂⟩ heq ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · have heq' := Subtype.mk.inj heq
    let δ : ℤ := (n₁ 0 : ℤ) - (n₂ 0 : ℤ)
    have hn_diff : ∀ r : Fin (d + 1), (n₁ r : ℤ) - (n₂ r : ℤ) = δ :=
      Fin.cases rfl fun i ↦ by have hi := congrFun heq' i; dsimp only [δ]; linarith
    have hsum_diff : (∑ r : Fin (d + 1), (n₁ r : ℤ)) - ∑ r : Fin (d + 1), (n₂ r : ℤ) =
        ((d : ℤ) + 1) * δ := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hn_diff, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
    have hk_eq : (k₁.val : ℤ) + ∑ r : Fin (d + 1), (n₁ r : ℤ) =
        (k₂.val : ℤ) + ∑ r : Fin (d + 1), (n₂ r : ℤ) := by exact_mod_cast h₁.trans h₂.symm
    have hmul : ((d : ℤ) + 1) * δ = (k₂.val : ℤ) - (k₁.val : ℤ) := by linarith
    have hk₁_lt : (k₁.val : ℤ) < (d : ℤ) + 1 := by exact_mod_cast k₁.isLt
    have hk₂_lt : (k₂.val : ℤ) < (d : ℤ) + 1 := by exact_mod_cast k₂.isLt
    have hδ0 : δ = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : ((d : ℤ) + 1) * δ ≤ -((d : ℤ) + 1) := by nlinarith
        omega
      · have : (d : ℤ) + 1 ≤ ((d : ℤ) + 1) * δ := by nlinarith
        omega
    have hk_val : k₁.val = k₂.val := by rw [hδ0, mul_zero] at hmul; omega
    have hn_eq : n₁ = n₂ := funext fun r ↦ by have hr := hn_diff r; rw [hδ0] at hr; omega
    exact Subtype.ext (Prod.ext (Fin.ext hk_val) hn_eq)
  · obtain ⟨lam, hlam, hcone⟩ := mem_latticeSet_singleClassSimplex_iff_cone.mp hz
    let n : Fin (d + 1) → ℕ := fun r ↦ ⌊lam r⌋₊
    let q : Fin (d + 1) → ℤ :=
      Fin.lastCases (m : ℤ) z - ∑ r : Fin (d + 1), (n r : ℤ) • singleClassConeVec r
    have hq_mem : q ∈ singleClassParallelepiped d := by
      rw [singleClassParallelepiped_def, Set.mem_ofPred_eq]
      refine ⟨fun r ↦ lam r - (n r : ℝ), fun r ↦ ⟨sub_nonneg.mpr (Nat.floor_le (hlam r)),
        sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (lam r))⟩, funext fun j ↦ ?_⟩
      have hj := congrFun hcone j
      simp only [q, LatticePolytope.intCast_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, smul_eq_mul] at hj ⊢
      rw [hj, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    obtain ⟨hq_sp, hq_lo, hq_hi⟩ := mem_singleClassParallelepiped_iff.mp hq_mem
    let kNat : ℕ := (q (Fin.last d)).toNat
    have hk_cast : (kNat : ℤ) = q (Fin.last d) := Int.toNat_of_nonneg hq_lo
    have hk_lt : kNat < d + 1 := by have := hk_cast.trans_le hq_hi; omega
    have hkn : kNat + ∑ r : Fin (d + 1), n r = m := by
      have hql : q (Fin.last d) = (m : ℤ) - ∑ r : Fin (d + 1), (n r : ℤ) := by simp [q]
      have hsum_int : (kNat : ℤ) + ∑ r : Fin (d + 1), (n r : ℤ) = (m : ℤ) := by
        rw [hk_cast, hql, sub_add_cancel]
      exact_mod_cast hsum_int
    refine ⟨⟨(⟨kNat, hk_lt⟩, n), hkn⟩, Subtype.ext (funext fun i ↦ ?_)⟩
    have hcast : ((Fin.lastCases (m : ℤ) z -
        ∑ r : Fin (d + 1), (n r : ℤ) • singleClassConeVec r) i.castSucc : ℝ) =
        (z i : ℝ) - ((n 0 : ℝ) - (n i.succ : ℝ)) := by
      have hs := sum_smul_singleClassConeVec_castSucc (d := d) (fun r ↦ (n r : ℝ)) i
      simp only [Finset.sum_apply, Pi.smul_apply, LatticePolytope.intCast_apply, smul_eq_mul] at hs
      simp only [Pi.sub_apply, Fin.lastCases_castSucc, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      rw [hs]
    have hqi_exp : q i.castSucc = z i - ((n 0 : ℤ) - (n i.succ : ℤ)) := by exact_mod_cast hcast
    have hqi : q i.castSucc = 0 := hq_sp i
    dsimp only; omega

/-- Explicit floor-fractional cone decomposition equivalence identifying $L_m(S_d)$ with pairs
$(k, n) \in \mathrm{Fin}(d + 1) \times \mathbb{N}^{d + 1}$ satisfying $k + \sum_{r=0}^d n_r = m$.
-/
noncomputable def singleClassConeEquiv (d m : ℕ) :
    LatticePolytope.latticeSet (singleClassSimplex d) m ≃
      {p : Fin (d + 1) × (Fin (d + 1) → ℕ) // p.1.val + ∑ r : Fin (d + 1), p.2 r = m} :=
  (Equiv.ofBijective _ (singleClassConeFromPair_bijective d m)).symm

private lemma card_antidiagonalTuple_succ (d s : ℕ) :
    (Finset.Nat.antidiagonalTuple (d + 1) s).card = (s + d).choose d := by
  have hlen : ∀ k m : ℕ, (List.Nat.antidiagonalTuple (k + 1) m).length = (m + k).choose k := by
    intro k; induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [List.Nat.antidiagonalTuple, List.length_flatMap, List.Nat.antidiagonal, List.map_map]
      have hmap : List.map ((fun ni : ℕ × ℕ ↦
          List.length (List.map (fun x : Fin (k + 1) → ℕ ↦
            Fin.cons (α := fun _ : Fin (k + 2) ↦ ℕ) ni.1 x)
            (List.Nat.antidiagonalTuple (k + 1) ni.2))) ∘
            fun i ↦ (i, m - i)) (List.range (m + 1)) =
          List.map (fun i ↦ (m - i + k).choose k) (List.range (m + 1)) :=
        List.map_congr_left fun i _ ↦ by simp [ih]
      rw [hmap]
      change (∑ i ∈ Finset.range (m + 1), (m + 1 - 1 - i + k).choose k) =
        (m + (k + 1)).choose (k + 1)
      rw [Finset.sum_range_reflect (fun i ↦ (i + k).choose k) (m + 1),
        Nat.sum_range_add_choose m k, add_assoc]
  simpa [Finset.Nat.antidiagonalTuple, Multiset.Nat.antidiagonalTuple] using hlen d s

/-- Exact natural-number Ehrhart count of `Order.singleClassSimplex d`:
$\mathrm{ehr}_{S_d}(m) = \sum_{k=0}^d \binom{m + d - k}{d}$ for all $d, m \in \mathbb{N}$. -/
theorem ehrCount_singleClassSimplex_nat (d m : ℕ) :
    LatticePolytope.ehrCount (singleClassSimplex d) m =
      ∑ k ∈ Finset.range (d + 1), (m + d - k).choose d := by
  let slice : Fin (d + 1) → Finset (Fin (d + 1) × (Fin (d + 1) → ℕ)) := fun k ↦
    if k.val ≤ m then
      (Finset.Nat.antidiagonalTuple (d + 1) (m - k.val)).map ⟨Prod.mk k, Prod.mk_right_injective k⟩
    else ∅
  let S : Finset (Fin (d + 1) × (Fin (d + 1) → ℕ)) := Finset.univ.biUnion slice
  have hmemS : ∀ p : Fin (d + 1) × (Fin (d + 1) → ℕ),
      p ∈ S ↔ p.1.val + ∑ r : Fin (d + 1), p.2 r = m := fun ⟨k, n⟩ ↦ by
    simp only [S, slice, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨?_, fun hsum ↦ ?_⟩
    · rintro ⟨k', hk'⟩
      split_ifs at hk' with hle
      · obtain ⟨n', hn', hpair⟩ := Finset.mem_map.mp hk'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have := Finset.Nat.mem_antidiagonalTuple.mp hn'; omega
      · exact False.elim (Finset.notMem_empty _ hk')
    · refine ⟨k, ?_⟩
      rw [ite_eq_left (by omega : k.val ≤ m)]
      exact Finset.mem_map.mpr ⟨n, Finset.Nat.mem_antidiagonalTuple.mpr (by omega), rfl⟩
  have hdisj : ((Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1))).PairwiseDisjoint
      slice := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    dsimp only [slice] at hp₁ hp₂
    split_ifs at hp₁ hp₂ with h₁ h₂ h₂
    · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp₁
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
    · exact Finset.notMem_empty _ hp₂
    · exact Finset.notMem_empty _ hp₁
    · exact Finset.notMem_empty _ hp₁
  have heq_sub : {p : Fin (d + 1) × (Fin (d + 1) → ℕ) //
      p.1.val + ∑ r : Fin (d + 1), p.2 r = m} ≃ S :=
    { toFun := fun p ↦ ⟨p.1, (hmemS p.1).mpr p.2⟩
      invFun := fun p ↦ ⟨p.1, (hmemS p.1).mp p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hslice_card : ∀ u : Fin (d + 1), (slice u).card = (m + d - u.val).choose d := fun u ↦ by
    have hud : u.val ≤ d := Nat.le_of_lt_succ u.isLt
    dsimp only [slice]
    split_ifs with hum
    · rw [Finset.card_map, card_antidiagonalTuple_succ, show m - u.val + d = m + d - u.val by omega]
    · rw [Finset.card_empty, Nat.choose_eq_zero_of_lt (show m + d - u.val < d by omega)]
  rw [LatticePolytope.ehrCount_def, ← Nat.card_coe_set_eq,
    Nat.card_congr ((singleClassConeEquiv d m).trans heq_sub), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun u _ ↦ hslice_card u,
    Fin.sum_univ_eq_sum_range (fun k ↦ (m + d - k).choose d) (d + 1)]

/-- Real-valued Ehrhart count of `Order.singleClassSimplex d`:
$\mathrm{ehr}_{S_d}(m) = \sum_{k=0}^d \binom{m + d - k}{d}$. -/
theorem ehrCount_singleClassSimplex (d m : ℕ) :
    (LatticePolytope.ehrCount (singleClassSimplex d) m : ℝ) =
      ∑ k ∈ Finset.range (d + 1), ((m + d - k).choose d : ℝ) := by
  rw [ehrCount_singleClassSimplex_nat, Nat.cast_sum]

end ConeAndParallelepiped

/-! ### Rational Ehrhart series, $h^*$-polynomial, and normalized volume -/

section EhrhartAndVolume

private lemma one_sub_X_pow_mul_shifted_choose (d k : ℕ) (hk : k ≤ d) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      PowerSeries.mk (fun m ↦ ((m + d - k).choose d : ℝ)) = PowerSeries.X ^ k := by
  have hshift : PowerSeries.mk (fun m ↦ ((m + d - k).choose d : ℝ)) =
      PowerSeries.X ^ k * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
    ext m; rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with hkm
    · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
        show d + (m - k) = m + d - k by omega]
    · simp [Nat.choose_eq_zero_of_lt (show m + d - k < d by omega)]
  rw [hshift, ← mul_assoc, mul_comm ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)),
    mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1), Units.inv_val, mul_one]

/-- Formal Ehrhart series identity for `Order.singleClassSimplex d`:
$(1 - X)^{d + 1} \mathrm{Ehr}_{S_d}(X) = \sum_{k=0}^d X^k$ in $\mathbb{R}\llbracket X \rrbracket$.
-/
theorem one_sub_X_pow_mul_ehrhartSeries_singleClassSimplex (d : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      LatticePolytope.ehrhartSeries (singleClassSimplex d) =
    ((∑ k ∈ Finset.range (d + 1), Polynomial.X ^ k : ℝ[X]) : PowerSeries ℝ) := by
  have hser : LatticePolytope.ehrhartSeries (singleClassSimplex d) =
      ∑ k ∈ Finset.range (d + 1), PowerSeries.mk (fun m ↦ ((m + d - k).choose d : ℝ)) := by
    ext m
    rw [LatticePolytope.coeff_ehrhartSeries, ehrCount_singleClassSimplex, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      (PowerSeries.coeff_mk m fun m ↦ ((m + d - k).choose d : ℝ)).symm
  have hcoe : ((∑ k ∈ Finset.range (d + 1), Polynomial.X ^ k : ℝ[X]) : PowerSeries ℝ) =
      ∑ k ∈ Finset.range (d + 1), (PowerSeries.X : PowerSeries ℝ) ^ k := by
    ext n; simp
  rw [hser, Finset.mul_sum, hcoe]
  exact Finset.sum_congr rfl fun k hk ↦
    one_sub_X_pow_mul_shifted_choose d k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

private lemma natDegree_sum_X_pow_le (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), Polynomial.X ^ k : ℝ[X]).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_X_pow_le k).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- The intrinsic $h^*$-polynomial of `Order.singleClassSimplex d` equals
$1 + X + \cdots + X^d = \sum_{k=0}^d X^k$ for every $d \in \mathbb{N}$. -/
theorem hStarPoly_singleClassSimplex (d : ℕ) :
    LatticePolytope.hStarPoly (singleClassSimplex d) =
      ∑ k ∈ Finset.range (d + 1), Polynomial.X ^ k :=
  LatticePolytope.hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_singleClassSimplex d) (natDegree_sum_X_pow_le d)
    (one_sub_X_pow_mul_ehrhartSeries_singleClassSimplex d)

/-- `Order.singleClassSimplex d` satisfies `LatticePolytope.HasEhrhartRationalSeries` for every
$d \in \mathbb{N}$. -/
theorem hasEhrhartRationalSeries_singleClassSimplex (d : ℕ) :
    LatticePolytope.HasEhrhartRationalSeries (singleClassSimplex d) :=
  LatticePolytope.hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_singleClassSimplex d) (natDegree_sum_X_pow_le d)
    (one_sub_X_pow_mul_ehrhartSeries_singleClassSimplex d)

/-- The normalized lattice volume of `Order.singleClassSimplex d` equals $d + 1$ for every
$d \in \mathbb{N}$. -/
theorem normalizedVolume_singleClassSimplex (d : ℕ) :
    LatticePolytope.normalizedVolume (singleClassSimplex d) = (d : ℝ) + 1 := by
  have hdim : LatticePolytope.affineDim (singleClassSimplex d) = Fintype.card (Fin d) := by
    rw [affineDim_singleClassSimplex, Fintype.card_fin]
  rw [LatticePolytope.normalizedVolume_eq_eval_one_hStarPoly (isCompact_singleClassSimplex d)
      (convex_singleClassSimplex d) (hasEhrhartRationalSeries_singleClassSimplex d) hdim,
    hStarPoly_singleClassSimplex, Polynomial.eval_finsetSum]
  simp

/-- For any finite preorder $E$ in which all elements are equivalent (`∀ i j, i ≤ j`),
$h^*(\mathcal{R}_\tau^\vee; X) = \sum_{k=0}^{|E|} X^k$. -/
theorem hStarPoly_polarPreorderPolytope_of_forall_le {E : Type*} [Preorder E] [Fintype E]
    (hE : ∀ i j : E, i ≤ j) :
    LatticePolytope.hStarPoly (polarPreorderPolytope E) =
      ∑ k ∈ Finset.range (Fintype.card E + 1), Polynomial.X ^ k := by
  let e : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  have hre := reindexPolytope_polarPreorderPolytope_of_forall_le hE e
  have hehr : LatticePolytope.ehrhartSeries (polarPreorderPolytope E) =
      LatticePolytope.ehrhartSeries (singleClassSimplex (Fintype.card E)) := by
    ext q
    rw [LatticePolytope.coeff_ehrhartSeries, LatticePolytope.coeff_ehrhartSeries, ← hre,
      LatticePolytope.ehrCount_reindexPolytope]
  refine LatticePolytope.hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_polarPreorderPolytope E) (natDegree_sum_X_pow_le (Fintype.card E)) ?_
  rw [hehr]; exact one_sub_X_pow_mul_ehrhartSeries_singleClassSimplex (Fintype.card E)

/-- `[Finite E]` version of `Order.hStarPoly_polarPreorderPolytope_of_forall_le` in terms of
`Nat.card E`. -/
theorem hStarPoly_polarPreorderPolytope_of_forall_le_finite {E : Type*} [Preorder E] [Finite E]
    (hE : ∀ i j : E, i ≤ j) :
    LatticePolytope.hStarPoly (polarPreorderPolytope E) =
      ∑ k ∈ Finset.range (Nat.card E + 1), Polynomial.X ^ k := by
  have := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card]; exact hStarPoly_polarPreorderPolytope_of_forall_le hE

/-- Every finite single-equivalence-class preorder (`∀ i j, i ≤ j`) satisfies
`LatticePolytope.HasEhrhartRationalSeries` on its polar preorder polytope. -/
theorem hasEhrhartRationalSeries_polarPreorderPolytope_of_forall_le {E : Type*} [Preorder E]
    [Finite E] (hE : ∀ i j : E, i ≤ j) :
    LatticePolytope.HasEhrhartRationalSeries (polarPreorderPolytope E) := by
  have := Fintype.ofFinite E
  let e : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  have hre := reindexPolytope_polarPreorderPolytope_of_forall_le hE e
  have hinv : LatticePolytope.reindexPolytope e.symm (singleClassSimplex (Fintype.card E)) =
      polarPreorderPolytope E := by
    rw [← hre]; ext x; simp [LatticePolytope.mem_reindexPolytope, Function.comp_def]
  rw [← hinv]
  exact (hasEhrhartRationalSeries_singleClassSimplex (Fintype.card E)).reindexPolytope e.symm

/-- For any finite preorder $E$ in which all elements are equivalent (`∀ i j, i ≤ j`), the
normalized volume of $\mathcal{R}_\tau^\vee$ equals $|E| + 1$. -/
theorem normalizedVolume_polarPreorderPolytope_of_forall_le {E : Type*} [Preorder E] [Fintype E]
    (hE : ∀ i j : E, i ≤ j) :
    LatticePolytope.normalizedVolume (polarPreorderPolytope E) = (Fintype.card E : ℝ) + 1 := by
  let e : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  rw [← LatticePolytope.normalizedVolume_reindexPolytope e,
    reindexPolytope_polarPreorderPolytope_of_forall_le hE e, normalizedVolume_singleClassSimplex]

/-- Ehrhart count of `Order.polarPreorderPolytope E` for any finite preorder with `∀ i j, i ≤ j`.
-/
theorem ehrCount_polarPreorderPolytope_of_forall_le {E : Type*} [Preorder E] [Fintype E]
    (hE : ∀ i j : E, i ≤ j) (m : ℕ) :
    LatticePolytope.ehrCount (polarPreorderPolytope E) m =
      ∑ k ∈ Finset.range (Fintype.card E + 1),
        (m + Fintype.card E - k).choose (Fintype.card E) := by
  let e : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  rw [← LatticePolytope.ehrCount_reindexPolytope e,
    reindexPolytope_polarPreorderPolytope_of_forall_le hE e, ehrCount_singleClassSimplex_nat]

@[simp] theorem hStarPoly_polarPreorderPolytope_indiscretePreorder (E : Type*) [Fintype E] :
    LatticePolytope.hStarPoly (polarPreorderPolytope (IndiscretePreorder E)) =
      ∑ k ∈ Finset.range (Fintype.card E + 1), Polynomial.X ^ k := by
  simpa using hStarPoly_polarPreorderPolytope_of_forall_le
    (fun i j : IndiscretePreorder E ↦ indiscretePreorder_le i j)

/-- `[Finite E]` formula for the $h^*$-polynomial of
`Order.polarPreorderPolytope (IndiscretePreorder E)`. -/
theorem hStarPoly_polarPreorderPolytope_indiscretePreorder_finite (E : Type*) [Finite E] :
    LatticePolytope.hStarPoly (polarPreorderPolytope (IndiscretePreorder E)) =
      ∑ k ∈ Finset.range (Nat.card E + 1), Polynomial.X ^ k := by
  simpa using hStarPoly_polarPreorderPolytope_of_forall_le_finite
    (fun i j : IndiscretePreorder E ↦ indiscretePreorder_le i j)

/-- Rationality of the Ehrhart series of `Order.polarPreorderPolytope (IndiscretePreorder E)` for
every finite type `E`. -/
theorem hasEhrhartRationalSeries_polarPreorderPolytope_indiscretePreorder (E : Type*) [Finite E] :
    LatticePolytope.HasEhrhartRationalSeries (polarPreorderPolytope (IndiscretePreorder E)) :=
  hasEhrhartRationalSeries_polarPreorderPolytope_of_forall_le
    (fun i j : IndiscretePreorder E ↦ indiscretePreorder_le i j)

@[simp] theorem normalizedVolume_polarPreorderPolytope_indiscretePreorder (E : Type*) [Fintype E] :
    LatticePolytope.normalizedVolume (polarPreorderPolytope (IndiscretePreorder E)) =
      (Fintype.card E : ℝ) + 1 := by
  simpa using normalizedVolume_polarPreorderPolytope_of_forall_le
    (fun i j : IndiscretePreorder E ↦ indiscretePreorder_le i j)

@[simp] theorem ehrCount_polarPreorderPolytope_indiscretePreorder (E : Type*) [Fintype E] (m : ℕ) :
    LatticePolytope.ehrCount (polarPreorderPolytope (IndiscretePreorder E)) m =
      ∑ k ∈ Finset.range (Fintype.card E + 1),
        (m + Fintype.card E - k).choose (Fintype.card E) := by
  simpa using ehrCount_polarPreorderPolytope_of_forall_le
    (fun i j : IndiscretePreorder E ↦ indiscretePreorder_le i j) m

end EhrhartAndVolume

end Papers.arxiv_2609_28507
