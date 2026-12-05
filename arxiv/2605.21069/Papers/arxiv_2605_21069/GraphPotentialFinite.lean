module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21069.WeightedGraph

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Finite-Subset Dirichlet Green's Functions on Weighted Graphs

This module develops finite-subset Dirichlet operators `finDirichletOp` and Dirichlet Green's
functions `greenFin` on infinite connected components of a locally summable weighted graph, used in
the proof of `[KLW, Theorem 6.1]` for Section 4 of Bartmann and Keller, *The complex property of
the boundary operator on simplicial complexes* (`arXiv:2605.21069`).

## Main declarations

- `Papers.arxiv_2605_21069.WeightedGraph.killWeight`,
  `Papers.arxiv_2605_21069.WeightedGraph.finEnergy`,
  `Papers.arxiv_2605_21069.WeightedGraph.finDirichletOp`,
  `Papers.arxiv_2605_21069.WeightedGraph.greenFin`,
  `Papers.arxiv_2605_21069.WeightedGraph.extendFin`.

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 4 (lines 227–231, 245, 254, 308, 445), following Keller,
  Lenz, and Wojciechowski, *Graphs and Discrete Dirichlet Spaces*, Theorem 6.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex

namespace Papers.arxiv_2605_21069

open scoped Papers.arxiv_2605_21069

namespace WeightedGraph

variable {V : Type*} (G : WeightedGraph V)

/-- Boundary killing weight `deg(x) - ∑_{y ∈ F} b(x, y)` on a finite subset `F ⊆ C`. -/
def killWeight {C : Set V} (F : Finset C) (x : F) : ℝ :=
  G.deg x.1.1 - ∑ y : F, G.b x.1.1 y.1.1

/-- Definitional equation for `killWeight`. -/
theorem killWeight_def {C : Set V} (F : Finset C) (x : F) :
    G.killWeight F x = G.deg x.1.1 - ∑ y : F, G.b x.1.1 y.1.1 := rfl

/-- Nonnegativity of `killWeight`. -/
theorem killWeight_nonneg {C : Set V} (F : Finset C) (x : F) :
    0 ≤ G.killWeight F x := by
  classical
  rw [killWeight, deg_def, sub_nonneg]
  have hinj : Function.Injective (fun y : F ↦ y.1.1) := fun a b h ↦
    Subtype.ext (Subtype.ext h)
  have hsum : (∑ y : F, G.b x.1.1 y.1.1) =
      ∑ v ∈ Finset.univ.image (fun y : F ↦ y.1.1), G.b x.1.1 v := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  rw [hsum]
  exact Summable.sum_le_tsum _ (fun v _ ↦ G.b_nonneg x.1.1 v) (G.b_summable x.1.1)

/-- On an infinite connected component `C`, every nonempty finite subset `F ⊆ C` has at least one
vertex with strictly positive boundary killing weight. -/
theorem exists_boundary_vertex {C : Set V} (hC : G.IsConnectedComponent C)
    (hinf : ¬ Finite C) (F : Finset C) (hFne : F.Nonempty) :
    ∃ x : F, 0 < G.killWeight F x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hFne
  have hex_out : ∃ z : C, z ∉ F := by
    by_contra hall
    push Not at hall
    exact hinf (Finite.of_fintype F |>.of_surjective (fun y : F ↦ y.1)
      (fun z ↦ ⟨⟨z, hall z⟩, rfl⟩))
  obtain ⟨z, hz⟩ := hex_out
  rcases hC with ⟨r, _, hCeq⟩
  have hx₀r : G.Reachable r x₀.1 := by simpa [hCeq] using x₀.2
  have hzr : G.Reachable r z.1 := by simpa [hCeq] using z.2
  have hpath : G.Reachable x₀.1 z.1 := G.reachable_trans (G.reachable_symm hx₀r) hzr
  have hex_edge : ∀ u w : V, G.Reachable u w →
      ∀ huC : u ∈ C, (⟨u, huC⟩ : C) ∈ F →
      ∀ hwC : w ∈ C, (⟨w, hwC⟩ : C) ∉ F →
      ∃ a b : V, ∃ haC : a ∈ C, (⟨a, haC⟩ : C) ∈ F ∧ ∃ hbC : b ∈ C, (⟨b, hbC⟩ : C) ∉ F ∧
        0 < G.b a b := by
    intro u w huw
    induction huw with
    | refl =>
      intro huC huF _ hwF
      exact absurd huF hwF
    | @tail a b h12 hab ih =>
      intro huC huF hbC hbF
      have haC : a ∈ C := by
        rw [hCeq]
        have hur : G.Reachable r u := by simpa [hCeq] using huC
        rw [Reachable_def] at hur
        exact Relation.ReflTransGen.trans hur h12
      by_cases haF : (⟨a, haC⟩ : C) ∈ F
      · exact ⟨a, b, haC, haF, hbC, hbF, hab⟩
      · exact ih huC huF haC haF
  obtain ⟨u, v, huC, huF', hvC, hvF', huv⟩ := hex_edge x₀.1 z.1 hpath x₀.2 hx₀ z.2 hz
  refine ⟨⟨⟨u, huC⟩, huF'⟩, ?_⟩
  rw [killWeight, deg_def, sub_pos]
  have hinj : Function.Injective (fun y : F ↦ y.1.1) := fun a b h ↦
    Subtype.ext (Subtype.ext h)
  have hsum : (∑ y : F, G.b u y.1.1) =
      ∑ w ∈ Finset.univ.image (fun y : F ↦ y.1.1), G.b u w := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  rw [hsum]
  have hv_notMem : v ∉ Finset.univ.image (fun y : F ↦ y.1.1) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro y hy
    have hy_eq : y.1 = ⟨v, hvC⟩ := Subtype.ext hy
    exact hvF' (hy_eq ▸ y.2)
  calc
    ∑ w ∈ Finset.univ.image (fun y : F ↦ y.1.1), G.b u w
      < (∑ w ∈ Finset.univ.image (fun y : F ↦ y.1.1), G.b u w) + G.b u v := by linarith
    _ = ∑ w ∈ insert v (Finset.univ.image (fun y : F ↦ y.1.1)), G.b u w := by
        rw [Finset.sum_insert hv_notMem, add_comm]
    _ ≤ ∑' w : V, G.b u w :=
        Summable.sum_le_tsum _ (fun w _ ↦ G.b_nonneg u w) (G.b_summable u)

/-- Dirichlet energy on a finite subset `F ⊆ C` with zero exterior boundary condition. -/
def finEnergy {C : Set V} (F : Finset C) (v : F → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y) ^ 2) +
    ∑ x : F, G.killWeight F x * v x ^ 2

/-- Definitional equation for `finEnergy`. -/
theorem finEnergy_def {C : Set V} (F : Finset C) (v : F → ℝ) :
    G.finEnergy F v =
      (1 / 2 : ℝ) * (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y) ^ 2) +
        ∑ x : F, G.killWeight F x * v x ^ 2 := rfl

/-- Finite Dirichlet Laplacian
`(L_F v)(x) = ∑_{y ∈ F} b(x, y)(v(x) - v(y)) + killWeight(x) v(x)`. -/
def finDirichletOp {C : Set V} (F : Finset C) : (F → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun v x := (∑ y : F, G.b x.1.1 y.1.1 * (v x - v y)) + G.killWeight F x * v x
  map_add' v w := by
    ext x
    simp only [Pi.add_apply]
    have hsplit : ∀ y : F, G.b x.1.1 y.1.1 * ((v x + w x) - (v y + w y)) =
        G.b x.1.1 y.1.1 * (v x - v y) + G.b x.1.1 y.1.1 * (w x - w y) := fun y ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsplit : ∀ y : F, G.b x.1.1 y.1.1 * (c * v x - c * v y) =
        c * (G.b x.1.1 y.1.1 * (v x - v y)) := fun y ↦ by ring
    simp_rw [hsplit, ← Finset.mul_sum]
    ring

/-- Pointwise evaluation of `finDirichletOp`. -/
theorem finDirichletOp_apply {C : Set V} (F : Finset C) (v : F → ℝ) (x : F) :
    G.finDirichletOp F v x =
      (∑ y : F, G.b x.1.1 y.1.1 * (v x - v y)) + G.killWeight F x * v x := rfl

/-- Green's identity `∑_{x ∈ F} v(x) (L_F v)(x) = finEnergy F v`. -/
theorem sum_mul_finDirichletOp_self {C : Set V} (F : Finset C) (v : F → ℝ) :
    (∑ x : F, v x * G.finDirichletOp F v x) = G.finEnergy F v := by
  simp only [finDirichletOp, LinearMap.coe_mk, AddHom.coe_mk, finEnergy, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · have h1 : (∑ x : F, v x * ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y)) =
        ∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y) * v x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have h2 : (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y) * v x) =
        ∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v y - v x) * v y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [G.b_symm]
    rw [h1]
    linarith [show (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y) * v x) +
        (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v y - v x) * v y) =
        ∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y) ^ 2 by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by ring]
  · refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Symmetry of the bilinear form associated to `finDirichletOp`. -/
theorem sum_mul_finDirichletOp_comm {C : Set V} (F : Finset C) (v w : F → ℝ) :
    (∑ x : F, v x * G.finDirichletOp F w x) = ∑ x : F, w x * G.finDirichletOp F v x := by
  simp only [finDirichletOp, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.sum_add_distrib]
  congr 1
  · have h1 : (∑ x : F, v x * ∑ y : F, G.b x.1.1 y.1.1 * (w x - w y)) =
        ∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * v x * (w x - w y) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    have h2 : (∑ x : F, w x * ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y)) =
        ∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * w x * (v x - v y) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h1, h2]
    have hswap : (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * v x * w y) =
        ∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * w x * v y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [G.b_symm]; ring
    have he1 : (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * v x * (w x - w y)) =
        (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * v x * w x) -
          ∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * v x * w y := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have he2 : (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * w x * (v x - v y)) =
        (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * w x * v x) -
          ∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * w x * v y := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [he1, he2, hswap]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  · refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Injectivity of `finDirichletOp F` on any finite subset `F` of an infinite component. -/
theorem finDirichletOp_injective {C : Set V} (hC : G.IsConnectedComponent C)
    (hinf : ¬ Finite C) (F : Finset C) : Function.Injective (G.finDirichletOp F) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  by_cases hFne : F.Nonempty
  · obtain ⟨xb, hxb⟩ := G.exists_boundary_vertex hC hinf F hFne
    have he0 : G.finEnergy F v = 0 := by
      rw [← G.sum_mul_finDirichletOp_self F v, hv]
      simp
    rw [finEnergy] at he0
    have h1nn : 0 ≤ (1 / 2 : ℝ) * ∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (G.b_nonneg _ _) (sq_nonneg _))
    have h2nn : 0 ≤ ∑ x : F, G.killWeight F x * v x ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (G.killWeight_nonneg F x) (sq_nonneg _)
    have h1z : (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y) ^ 2) = 0 := by linarith
    have h2z : (∑ x : F, G.killWeight F x * v x ^ 2) = 0 := by linarith
    have hkill_zero : ∀ x : F, 0 < G.killWeight F x → v x = 0 := by
      intro x hx
      have hterm := Finset.sum_eq_zero_iff_of_nonneg
        (fun y (_ : y ∈ Finset.univ) ↦ mul_nonneg (G.killWeight_nonneg F y) (sq_nonneg _)) |>.mp
        h2z x (Finset.mem_univ x)
      rcases mul_eq_zero.mp hterm with hk | hvx
      · linarith
      · exact sq_eq_zero_iff.mp hvx
    have hedge_eq : ∀ x y : F, 0 < G.b x.1.1 y.1.1 → v x = v y := by
      intro x y hxy
      have hx_sum := Finset.sum_eq_zero_iff_of_nonneg
        (fun z (_ : z ∈ Finset.univ) ↦ Finset.sum_nonneg fun w _ ↦
          mul_nonneg (G.b_nonneg _ _) (sq_nonneg _)) |>.mp h1z x (Finset.mem_univ x)
      have hxy_term := Finset.sum_eq_zero_iff_of_nonneg
        (fun w (_ : w ∈ Finset.univ) ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg _)) |>.mp
        hx_sum y (Finset.mem_univ y)
      rcases mul_eq_zero.mp hxy_term with hb | hdiff
      · linarith
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
    ext x
    simp only [Pi.zero_apply]
    rcases hC with ⟨r, _, hCeq⟩
    have hx_reach : G.Reachable xb.1.1 x.1.1 := by
      have hxbr : G.Reachable r xb.1.1 := by simpa [hCeq] using xb.1.2
      have hxr : G.Reachable r x.1.1 := by simpa [hCeq] using x.1.2
      exact G.reachable_trans (G.reachable_symm hxbr) hxr
    have hreach_zero : ∀ u w : V, G.Reachable u w →
        (∀ hu : u ∈ C, ∀ huF : (⟨u, hu⟩ : C) ∈ F, v ⟨⟨u, hu⟩, huF⟩ = 0) →
        ∀ hw : w ∈ C, ∀ hwF : (⟨w, hw⟩ : C) ∈ F, v ⟨⟨w, hw⟩, hwF⟩ = 0 := by
      intro u w huw
      induction huw with
      | refl => exact fun hu hw hwF ↦ hu hw hwF
      | @tail a b h12 hbc ih =>
        intro hu hbC hbF
        have haC : a ∈ C := by
          rw [hCeq]
          have hbr : G.Reachable r b := by simpa [hCeq] using hbC
          have hba_adj : G.Adj b a := by rw [Adj_def, G.b_symm]; exact hbc
          exact G.reachable_trans hbr (Relation.ReflTransGen.single hba_adj)
        by_cases haF : (⟨a, haC⟩ : C) ∈ F
        · rw [← hedge_eq ⟨⟨a, haC⟩, haF⟩ ⟨⟨b, hbC⟩, hbF⟩ hbc]
          exact ih hu haC haF
        · refine hkill_zero ⟨⟨b, hbC⟩, hbF⟩ ?_
          rw [killWeight, deg_def, sub_pos]
          have hinj : Function.Injective (fun y : F ↦ y.1.1) := fun p q h ↦
            Subtype.ext (Subtype.ext h)
          have hsum : (∑ y : F, G.b b y.1.1) =
              ∑ q ∈ Finset.univ.image (fun y : F ↦ y.1.1), G.b b q := by
            rw [Finset.sum_image (fun p _ q _ h ↦ hinj h)]
          rw [hsum]
          have ha_notMem : a ∉ Finset.univ.image (fun y : F ↦ y.1.1) := by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro y hy
            have hy_eq : y.1 = ⟨a, haC⟩ := Subtype.ext hy
            exact haF (hy_eq ▸ y.2)
          have hba : 0 < G.b b a := by rw [G.b_symm]; exact hbc
          calc
            ∑ q ∈ Finset.univ.image (fun y : F ↦ y.1.1), G.b b q
              < (∑ q ∈ Finset.univ.image (fun y : F ↦ y.1.1), G.b b q) + G.b b a := by linarith
            _ = ∑ q ∈ insert a (Finset.univ.image (fun y : F ↦ y.1.1)), G.b b q := by
                rw [Finset.sum_insert ha_notMem, add_comm]
            _ ≤ ∑' q : V, G.b b q :=
                Summable.sum_le_tsum _ (fun q _ ↦ G.b_nonneg b q) (G.b_summable b)
    exact hreach_zero xb.1.1 x.1.1 hx_reach (fun _ _ ↦ hkill_zero xb hxb) x.1.2 x.2
  · ext x
    exact absurd ⟨x, x.2⟩ hFne

/-- Surjectivity of `finDirichletOp F` on finite-dimensional `(F → ℝ)`. -/
theorem finDirichletOp_surjective {C : Set V} (hC : G.IsConnectedComponent C)
    (hinf : ¬ Finite C) (F : Finset C) : Function.Surjective (G.finDirichletOp F) :=
  LinearMap.injective_iff_surjective.mp (G.finDirichletOp_injective hC hinf F)

/-- Finite Dirichlet Green's function `g_F^{v₀}` solving `finDirichletOp F g = m(v₀) 1_{v₀}`. -/
def greenFin {C : Set V} (hC : G.IsConnectedComponent C)
    (hinf : ¬ Finite C) (F : Finset C) (v₀ : F) : F → ℝ := by
  classical
  exact Classical.choose (G.finDirichletOp_surjective hC hinf F
    (fun x ↦ if x = v₀ then G.m v₀.1.1 else 0))

/-- Defining equation `finDirichletOp F (greenFin hC hinf F v₀) x = m(v₀) 1_{v₀}(x)`. -/
theorem finDirichletOp_greenFin {C : Set V} (hC : G.IsConnectedComponent C)
    (hinf : ¬ Finite C) (F : Finset C) (v₀ x : F) :
    G.finDirichletOp F (G.greenFin hC hinf F v₀) x =
      by classical exact if x = v₀ then G.m v₀.1.1 else 0 := by
  classical
  exact congrFun (Classical.choose_spec (G.finDirichletOp_surjective hC hinf F
    (fun x ↦ if x = v₀ then G.m v₀.1.1 else 0))) x

/-- Positive definiteness of `finEnergy F` on an infinite connected component. -/
theorem finEnergy_eq_zero_iff {C : Set V} (hC : G.IsConnectedComponent C)
    (hinf : ¬ Finite C) (F : Finset C) (v : F → ℝ) :
    G.finEnergy F v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [finEnergy]⟩
  have h1nn : 0 ≤ (1 / 2 : ℝ) * ∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (G.b_nonneg _ _) (sq_nonneg _))
  have h2nn : 0 ≤ ∑ x : F, G.killWeight F x * v x ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (G.killWeight_nonneg F x) (sq_nonneg _)
  rw [finEnergy] at h
  have h1z : (∑ x : F, ∑ y : F, G.b x.1.1 y.1.1 * (v x - v y) ^ 2) = 0 := by linarith
  have h2z : (∑ x : F, G.killWeight F x * v x ^ 2) = 0 := by linarith
  have hLv : G.finDirichletOp F v = 0 := by
    ext x
    simp only [finDirichletOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hx_sum := Finset.sum_eq_zero_iff_of_nonneg
      (fun z (_ : z ∈ Finset.univ) ↦ Finset.sum_nonneg fun w _ ↦
        mul_nonneg (G.b_nonneg _ _) (sq_nonneg _)) |>.mp h1z x (Finset.mem_univ x)
    have hkill_x := Finset.sum_eq_zero_iff_of_nonneg
      (fun z (_ : z ∈ Finset.univ) ↦ mul_nonneg (G.killWeight_nonneg F z) (sq_nonneg _)) |>.mp
      h2z x (Finset.mem_univ x)
    have hterm1 : (∑ y : F, G.b x.1.1 y.1.1 * (v x - v y)) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hy := Finset.sum_eq_zero_iff_of_nonneg
        (fun w (_ : w ∈ Finset.univ) ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg _)) |>.mp
        hx_sum y (Finset.mem_univ y)
      rcases mul_eq_zero.mp hy with hb | hsq
      · simp [hb]
      · simp [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)]
    have hterm2 : G.killWeight F x * v x = 0 := by
      rcases mul_eq_zero.mp hkill_x with hk | hsq
      · simp [hk]
      · simp [sq_eq_zero_iff.mp hsq]
    linarith
  exact G.finDirichletOp_injective hC hinf F (by simpa using hLv)

/-- Nonnegativity of `finEnergy`. -/
theorem finEnergy_nonneg {C : Set V} (F : Finset C) (v : F → ℝ) :
    0 ≤ G.finEnergy F v := by
  rw [finEnergy]
  exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg _)))
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg (G.killWeight_nonneg F x) (sq_nonneg _))

/-- Energy identity `finEnergy F (greenFin hC hinf F v₀) = m(v₀) * greenFin hC hinf F v₀ v₀`. -/
theorem finEnergy_greenFin {C : Set V} (hC : G.IsConnectedComponent C)
    (hinf : ¬ Finite C) (F : Finset C) (v₀ : F) :
    G.finEnergy F (G.greenFin hC hinf F v₀) = G.m v₀.1.1 * G.greenFin hC hinf F v₀ v₀ := by
  classical
  rw [← G.sum_mul_finDirichletOp_self]
  simp_rw [G.finDirichletOp_greenFin]
  rw [Finset.sum_eq_single v₀]
  · simp [mul_comm]
  · intro x _ hxv; simp [hxv]
  · intro hv; exact absurd (Finset.mem_univ v₀) hv

/-- Nonnegativity of the finite Dirichlet Green's function `greenFin`. -/
theorem greenFin_nonneg {C : Set V} (hC : G.IsConnectedComponent C)
    (hinf : ¬ Finite C) (F : Finset C) (v₀ x : F) :
    0 ≤ G.greenFin hC hinf F v₀ x := by
  classical
  let g := G.greenFin hC hinf F v₀
  let w : F → ℝ := fun y ↦ min (g y) 0
  have hsub_le : ∀ a b : ℝ, (min a 0 - min b 0) ^ 2 ≤ (min a 0 - min b 0) * (a - b) := by
    intro a b
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [min_eq_left ha, min_eq_left hb, sq]
    · simp only [min_eq_left ha, min_eq_right hb, sub_zero]
      nlinarith
    · simp only [min_eq_right ha, min_eq_left hb, zero_sub]
      nlinarith
    · simp [min_eq_right ha, min_eq_right hb]
  have hprod_le : ∀ y : F, w y ^ 2 ≤ w y * g y := by
    intro y
    dsimp [w]
    rcases le_total (g y) 0 with hy | hy
    · simp [min_eq_left hy, sq]
    · simp [min_eq_right hy]
  have he_le : G.finEnergy F w ≤ ∑ y : F, w y * G.finDirichletOp F g y := by
    rw [finEnergy, ← G.sum_mul_finDirichletOp_comm]
    simp only [finDirichletOp, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h1 : (∑ y : F, g y * ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z)) =
          (1 / 2 : ℝ) * ∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z) * (g y - g z) := by
        have ha : (∑ y : F, g y * ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z)) =
            ∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z) * g y :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
        have hb : (∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z) * g y) =
            ∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w z - w y) * g z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
          rw [G.b_symm]
        linarith [show (∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z) * g y) +
            (∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w z - w y) * g z) =
            ∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z) * (g y - g z) by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ ↦ by ring]
      rw [h1]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ ?_)
        (by norm_num)
      have hstep := mul_le_mul_of_nonneg_left (hsub_le (g y) (g z)) (G.b_nonneg y.1.1 z.1.1)
      have hrw : G.b y.1.1 z.1.1 * ((min (g y) 0 - min (g z) 0) * (g y - g z)) =
          G.b y.1.1 z.1.1 * (w y - w z) * (g y - g z) := by
        dsimp [w]; ring
      linarith
    · refine Finset.sum_le_sum fun y _ ↦ ?_
      have hk := G.killWeight_nonneg F y
      nlinarith [hprod_le y]
  have hrhs_le : (∑ y : F, w y * G.finDirichletOp F g y) ≤ 0 := by
    simp only [g, G.finDirichletOp_greenFin]
    rw [Finset.sum_eq_single v₀]
    · simp only [↓reduceIte]
      exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (G.m_pos _).le
    · intro y _ hy; simp [hy]
    · intro hv; exact absurd (Finset.mem_univ v₀) hv
  have hw0 : w = 0 := (G.finEnergy_eq_zero_iff hC hinf F w).mp
    (le_antisymm (he_le.trans hrhs_le) (G.finEnergy_nonneg F w))
  have hwx : min (g x) 0 = 0 := congrFun hw0 x
  exact min_eq_right_iff.mp hwx

/-- Strict positivity of the diagonal Green's function value `greenFin hC hinf F v₀ v₀`. -/
theorem greenFin_diag_pos {C : Set V} (hC : G.IsConnectedComponent C)
    (hinf : ¬ Finite C) (F : Finset C) (v₀ : F) :
    0 < G.greenFin hC hinf F v₀ v₀ := by
  classical
  refine lt_of_le_of_ne (G.greenFin_nonneg hC hinf F v₀ v₀) (fun h0 ↦ ?_)
  have he0 : G.finEnergy F (G.greenFin hC hinf F v₀) = 0 := by
    rw [G.finEnergy_greenFin, ← h0, mul_zero]
  have hg0 := (G.finEnergy_eq_zero_iff hC hinf F _).mp he0
  have hval := G.finDirichletOp_greenFin hC hinf F v₀ v₀
  rw [hg0, _root_.map_zero, Pi.zero_apply] at hval
  simp only [↓reduceIte] at hval
  exact (G.m_pos v₀.1.1).ne' hval.symm

/-- Maximum principle `greenFin hC hinf F v₀ x ≤ greenFin hC hinf F v₀ v₀`. -/
theorem greenFin_le_diag {C : Set V} (hC : G.IsConnectedComponent C)
    (hinf : ¬ Finite C) (F : Finset C) (v₀ x : F) :
    G.greenFin hC hinf F v₀ x ≤ G.greenFin hC hinf F v₀ v₀ := by
  classical
  let g := G.greenFin hC hinf F v₀
  let c := g v₀
  have hc : 0 ≤ c := G.greenFin_nonneg hC hinf F v₀ v₀
  let w : F → ℝ := fun y ↦ min (g y) c
  have hsub_le : ∀ a b : ℝ, (min a c - min b c) ^ 2 ≤ (min a c - min b c) * (a - b) := by
    intro a b
    rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb
    · simp [min_eq_left ha, min_eq_left hb, sq]
    · simp only [min_eq_left ha, min_eq_right hb]
      nlinarith
    · simp only [min_eq_right ha, min_eq_left hb]
      nlinarith
    · simp [min_eq_right ha, min_eq_right hb]
  have hprod_le : ∀ y : F, w y ^ 2 ≤ w y * g y := by
    intro y
    have hy0 : 0 ≤ g y := G.greenFin_nonneg hC hinf F v₀ y
    dsimp [w]
    rcases le_total (g y) c with hy | hy
    · simp [min_eq_left hy, sq]
    · rw [min_eq_right hy]
      nlinarith
  have he_le : G.finEnergy F w ≤ ∑ y : F, w y * G.finDirichletOp F g y := by
    rw [finEnergy, ← G.sum_mul_finDirichletOp_comm]
    simp only [finDirichletOp, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h1 : (∑ y : F, g y * ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z)) =
          (1 / 2 : ℝ) * ∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z) * (g y - g z) := by
        have ha : (∑ y : F, g y * ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z)) =
            ∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z) * g y :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
        have hb : (∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z) * g y) =
            ∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w z - w y) * g z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
          rw [G.b_symm]
        linarith [show (∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z) * g y) +
            (∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w z - w y) * g z) =
            ∑ y : F, ∑ z : F, G.b y.1.1 z.1.1 * (w y - w z) * (g y - g z) by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ ↦ by ring]
      rw [h1]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ ?_)
        (by norm_num)
      have hstep := mul_le_mul_of_nonneg_left (hsub_le (g y) (g z)) (G.b_nonneg y.1.1 z.1.1)
      have hrw : G.b y.1.1 z.1.1 * ((min (g y) c - min (g z) c) * (g y - g z)) =
          G.b y.1.1 z.1.1 * (w y - w z) * (g y - g z) := by
        dsimp [w]; ring
      linarith
    · refine Finset.sum_le_sum fun y _ ↦ ?_
      have hk := G.killWeight_nonneg F y
      nlinarith [hprod_le y]
  have hrhs_eq : (∑ y : F, w y * G.finDirichletOp F g y) = G.m v₀.1.1 * c := by
    simp only [g, G.finDirichletOp_greenFin]
    rw [Finset.sum_eq_single v₀]
    · simp [w, c, mul_comm]
    · intro y _ hy; simp [hy]
    · intro hv; exact absurd (Finset.mem_univ v₀) hv
  have hdiff_energy : G.finEnergy F (g - w) =
      G.finEnergy F g - 2 * (∑ y : F, w y * G.finDirichletOp F g y) + G.finEnergy F w := by
    rw [← G.sum_mul_finDirichletOp_self, _root_.map_sub]
    have hcross : (∑ y : F, g y * G.finDirichletOp F w y) = ∑ y : F, w y * G.finDirichletOp F g y :=
      G.sum_mul_finDirichletOp_comm F g w
    have h1 : (∑ y : F, (g - w) y * (G.finDirichletOp F g - G.finDirichletOp F w) y) =
        (∑ y : F, g y * G.finDirichletOp F g y) - (∑ y : F, g y * G.finDirichletOp F w y) -
          (∑ y : F, w y * G.finDirichletOp F g y) + ∑ y : F, w y * G.finDirichletOp F w y := by
      simp only [Pi.sub_apply]
      have hsp : ∀ y : F, (g y - w y) * (G.finDirichletOp F g y - G.finDirichletOp F w y) =
          g y * G.finDirichletOp F g y - g y * G.finDirichletOp F w y -
            w y * G.finDirichletOp F g y + w y * G.finDirichletOp F w y := fun y ↦ by ring
      simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, hcross, G.sum_mul_finDirichletOp_self, G.sum_mul_finDirichletOp_self]
    ring
  have hdiff0 : g - w = 0 := (G.finEnergy_eq_zero_iff hC hinf F (g - w)).mp
    (le_antisymm (by rw [hdiff_energy, G.finEnergy_greenFin, hrhs_eq]; linarith)
      (G.finEnergy_nonneg F (g - w)))
  have hgx : g x = min (g x) c := sub_eq_zero.mp (congrFun hdiff0 x)
  exact min_eq_left_iff.mp hgx.symm

/-- Zero extension of a function `v : F → ℝ` from `F : Finset C` to all of `V`. -/
def extendFin {C : Set V} (F : Finset C) (v : F → ℝ) (x : V) : ℝ := by
  classical
  exact if hx : ∃ hC : x ∈ C, (⟨x, hC⟩ : C) ∈ F then v ⟨⟨x, hx.1⟩, hx.2⟩ else 0

/-- Evaluation of `extendFin` on a vertex belonging to `F`. -/
theorem extendFin_apply_mem {C : Set V} (F : Finset C) (v : F → ℝ) (y : F) :
    extendFin F v y.1.1 = v y := by
  classical
  simp [extendFin]

/-- Evaluation of `extendFin` outside `F`. -/
theorem extendFin_apply_notMem {C : Set V} (F : Finset C) (v : F → ℝ) {x : V}
    (hx : ¬ ∃ hC : x ∈ C, (⟨x, hC⟩ : C) ∈ F) : extendFin F v x = 0 := by
  classical
  simp [extendFin, hx]

/-- Relation between `finDirichletOp F v` and the formal graph Laplacian `ℒ(extendFin F v)`. -/
theorem finDirichletOp_eq_formalLaplacian {C : Set V} (F : Finset C) (v : F → ℝ) (y : F) :
    G.finDirichletOp F v y =
      G.m y.1.1 * (G.formalLaplacian (fun z ↦ (extendFin F v z : ℂ)) y.1.1).re := by
  classical
  have hre : (G.formalLaplacian (fun z ↦ (extendFin F v z : ℂ)) y.1.1).re =
      (G.m y.1.1)⁻¹ * ∑' z : V, G.b y.1.1 z * (extendFin F v y.1.1 - extendFin F v z) := by
    rw [formalLaplacian_def, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have hs : Summable (fun z : V ↦ (G.b y.1.1 z : ℂ) *
        ((extendFin F v y.1.1 : ℂ) - (extendFin F v z : ℂ))) := by
      refine Summable.of_norm_bounded ((G.b_summable y.1.1).mul_right
        (|v y| + Finset.univ.sup' ⟨y, Finset.mem_univ y⟩ (fun w : F ↦ |v w|))) fun z ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (G.b_nonneg _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (G.b_nonneg _ _)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, extendFin_apply_mem]
      have hz_le : |extendFin F v z| ≤
          Finset.univ.sup' ⟨y, Finset.mem_univ y⟩ (fun w : F ↦ |v w|) := by
        by_cases hz : ∃ hC : z ∈ C, (⟨z, hC⟩ : C) ∈ F
        · simp only [extendFin, hz, ↓reduceDIte]
          exact Finset.le_sup' (fun w : F ↦ |v w|) (Finset.mem_univ _)
        · rw [extendFin_apply_notMem F v hz, abs_zero]
          exact le_trans (abs_nonneg _) (Finset.le_sup' (fun w : F ↦ |v w|) (Finset.mem_univ y))
      exact (abs_sub _ _).trans (add_le_add le_rfl hz_le)
    rw [Complex.re_tsum hs]
    refine tsum_congr fun z ↦ ?_
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, ← mul_assoc, mul_inv_cancel₀ (G.m_ne_zero y.1.1), one_mul]
  let S : Finset V := Finset.univ.image (fun w : F ↦ w.1.1)
  have hinj : Function.Injective (fun w : F ↦ w.1.1) := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hsplit : (∑' z : V, G.b y.1.1 z * (extendFin F v y.1.1 - extendFin F v z)) =
      (∑ z ∈ S, G.b y.1.1 z * (extendFin F v y.1.1 - extendFin F v z)) +
        ∑' z : V, if z ∈ S then 0 else G.b y.1.1 z * (extendFin F v y.1.1 - extendFin F v z) := by
    have hsall : Summable (fun z : V ↦ G.b y.1.1 z * (extendFin F v y.1.1 - extendFin F v z)) := by
      refine Summable.of_norm_bounded ((G.b_summable y.1.1).mul_right
        (|v y| + Finset.univ.sup' ⟨y, Finset.mem_univ y⟩ (fun w : F ↦ |v w|))) fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G.b_nonneg _ _), extendFin_apply_mem]
      refine mul_le_mul_of_nonneg_left ?_ (G.b_nonneg _ _)
      have hz_le : |extendFin F v z| ≤
          Finset.univ.sup' ⟨y, Finset.mem_univ y⟩ (fun w : F ↦ |v w|) := by
        by_cases hz : ∃ hC : z ∈ C, (⟨z, hC⟩ : C) ∈ F
        · simp only [extendFin, hz, ↓reduceDIte]
          exact Finset.le_sup' (fun w : F ↦ |v w|) (Finset.mem_univ _)
        · rw [extendFin_apply_notMem F v hz, abs_zero]
          exact le_trans (abs_nonneg _) (Finset.le_sup' (fun w : F ↦ |v w|) (Finset.mem_univ y))
      exact (abs_sub _ _).trans (add_le_add le_rfl hz_le)
    rw [← Summable.sum_add_tsum_compl (s := S) hsall]
    congr 1
    rw [tsum_subtype (S : Set V)ᶜ
      (fun z ↦ G.b y.1.1 z * (extendFin F v y.1.1 - extendFin F v z))]
    refine tsum_congr fun z ↦ ?_
    by_cases hz : z ∈ S <;> simp [hz]
  rw [hsplit]
  simp only [finDirichletOp, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  · dsimp [S]
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [extendFin_apply_mem, extendFin_apply_mem]
  · have hcompl : (∑' z : V, if z ∈ S then 0 else
        G.b y.1.1 z * (extendFin F v y.1.1 - extendFin F v z)) =
        (∑' z : V, if z ∈ S then 0 else G.b y.1.1 z) * v y := by
      rw [← tsum_mul_right]
      refine tsum_congr fun z ↦ ?_
      by_cases hz : z ∈ S
      · simp [hz]
      · have hnot : ¬ ∃ hC : z ∈ C, (⟨z, hC⟩ : C) ∈ F := by
          rintro ⟨hC, hF⟩
          exact hz (Finset.mem_image.mpr ⟨⟨⟨z, hC⟩, hF⟩, Finset.mem_univ _, rfl⟩)
        simp [hz, extendFin_apply_mem, extendFin_apply_notMem F v hnot]
    rw [hcompl]
    congr 1
    rw [killWeight, deg_def]
    have hsum_F : (∑ w : F, G.b y.1.1 w.1.1) = ∑ z ∈ S, G.b y.1.1 z := by
      dsimp [S]
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    rw [hsum_F]
    have hdeg_split : (∑' z : V, G.b y.1.1 z) =
        (∑ z ∈ S, G.b y.1.1 z) + ∑' z : V, if z ∈ S then 0 else G.b y.1.1 z := by
      rw [← Summable.sum_add_tsum_compl (s := S) (G.b_summable y.1.1)]
      congr 1
      rw [tsum_subtype (S : Set V)ᶜ (fun z ↦ G.b y.1.1 z)]
      refine tsum_congr fun z ↦ ?_
      by_cases hz : z ∈ S <;> simp [hz]
    linarith

/-- Domain monotonicity of the extended Dirichlet Green's function `extendFin F (greenFin F v₀)`. -/
theorem extendFin_greenFin_mono {C : Set V} (hC : G.IsConnectedComponent C)
    (hinf : ¬ Finite C) {F₁ F₂ : Finset C} (hsub : F₁ ⊆ F₂) (v₀ : C) (hv₁ : v₀ ∈ F₁)
    (x : V) :
    extendFin F₁ (G.greenFin hC hinf F₁ ⟨v₀, hv₁⟩) x ≤
      extendFin F₂ (G.greenFin hC hinf F₂ ⟨v₀, hsub hv₁⟩) x := by
  classical
  by_cases hxF₁ : ∃ hC' : x ∈ C, (⟨x, hC'⟩ : C) ∈ F₁
  · obtain ⟨hxC, hx₁⟩ := hxF₁
    have hx₂ : (⟨x, hxC⟩ : C) ∈ F₂ := hsub hx₁
    rw [extendFin_apply_mem F₁ _ ⟨⟨x, hxC⟩, hx₁⟩, extendFin_apply_mem F₂ _ ⟨⟨x, hxC⟩, hx₂⟩]
    let g₁ := G.greenFin hC hinf F₁ ⟨v₀, hv₁⟩
    let g₂ := G.greenFin hC hinf F₂ ⟨v₀, hsub hv₁⟩
    let d : F₁ → ℝ := fun y ↦ g₂ ⟨y.1, hsub y.2⟩ - g₁ y
    let w : F₁ → ℝ := fun y ↦ min (d y) 0
    have hLd_nonneg : ∀ y : F₁, 0 ≤ G.finDirichletOp F₁ d y := by
      intro y
      have h1 : G.finDirichletOp F₁ (fun z : F₁ ↦ g₂ ⟨z.1, hsub z.2⟩) y =
          G.finDirichletOp F₂ g₂ ⟨y.1, hsub y.2⟩ +
            ∑ q ∈ (Finset.univ : Finset F₂) with q.1 ∉ F₁, G.b y.1.1 q.1.1 * g₂ q := by
        simp only [finDirichletOp, LinearMap.coe_mk, AddHom.coe_mk, killWeight]
        have hsp1 : (∑ z : F₁, G.b y.1.1 z.1.1 * (g₂ ⟨y.1, hsub y.2⟩ - g₂ ⟨z.1, hsub z.2⟩)) +
            (G.deg y.1.1 - ∑ z : F₁, G.b y.1.1 z.1.1) * g₂ ⟨y.1, hsub y.2⟩ =
            G.deg y.1.1 * g₂ ⟨y.1, hsub y.2⟩ - ∑ z : F₁, G.b y.1.1 z.1.1 * g₂ ⟨z.1, hsub z.2⟩ := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        have hsp2 : (∑ z : F₂, G.b y.1.1 z.1.1 * (g₂ ⟨y.1, hsub y.2⟩ - g₂ z)) +
            (G.deg y.1.1 - ∑ z : F₂, G.b y.1.1 z.1.1) * g₂ ⟨y.1, hsub y.2⟩ =
            G.deg y.1.1 * g₂ ⟨y.1, hsub y.2⟩ - ∑ z : F₂, G.b y.1.1 z.1.1 * g₂ z := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        rw [hsp1, hsp2]
        have hF₂_split : (∑ z : F₂, G.b y.1.1 z.1.1 * g₂ z) =
            (∑ z : F₁, G.b y.1.1 z.1.1 * g₂ ⟨z.1, hsub z.2⟩) +
              ∑ q ∈ (Finset.univ : Finset F₂) with q.1 ∉ F₁, G.b y.1.1 q.1.1 * g₂ q := by
          rw [← Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset F₂)) (p := fun q : F₂ ↦ q.1 ∈ F₁)
            (f := fun q : F₂ ↦ G.b y.1.1 q.1.1 * g₂ q)]
          suffices h : (∑ z : F₁, G.b y.1.1 z.1.1 * g₂ ⟨z.1, hsub z.2⟩) =
              ∑ x ∈ (Finset.univ : Finset F₂) with x.1 ∈ F₁, G.b y.1.1 x.1.1 * g₂ x by linarith
          refine Finset.sum_bij
            (fun (z : F₁) _ ↦ (⟨z.1, hsub z.2⟩ : F₂))
            (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ (α := F₂) _, z.2⟩)
            (fun a _ b _ h ↦ Subtype.ext (congrArg (Subtype.val : F₂ → C) h))
            (fun q hq ↦ ⟨(⟨q.1, (Finset.mem_filter.mp hq).2⟩ : F₁),
              Finset.mem_univ (α := F₁) _, Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)
        linarith
      have h2 : G.finDirichletOp F₁ g₁ y = G.finDirichletOp F₂ g₂ ⟨y.1, hsub y.2⟩ := by
        rw [G.finDirichletOp_greenFin, G.finDirichletOp_greenFin]
        have hiff : (y = ⟨v₀, hv₁⟩) ↔ ((⟨y.1, hsub y.2⟩ : F₂) = ⟨v₀, hsub hv₁⟩) := by
          simp [Subtype.ext_iff]
        by_cases hy : y = ⟨v₀, hv₁⟩
        · simp [hy]
        · simp [hy, mt hiff.mpr hy]
      have hd_eq : d = (fun z : F₁ ↦ g₂ ⟨z.1, hsub z.2⟩) - g₁ := rfl
      rw [hd_eq, _root_.map_sub, Pi.sub_apply, h1, h2]
      simp only [add_sub_cancel_left]
      exact Finset.sum_nonneg fun q _ ↦
        mul_nonneg (G.b_nonneg _ _) (G.greenFin_nonneg hC hinf F₂ ⟨v₀, hsub hv₁⟩ q)
    have hsub_le : ∀ a b : ℝ, (min a 0 - min b 0) ^ 2 ≤ (min a 0 - min b 0) * (a - b) := by
      intro a b
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
      · simp [min_eq_left ha, min_eq_left hb, sq]
      · simp only [min_eq_left ha, min_eq_right hb, sub_zero]; nlinarith
      · simp only [min_eq_right ha, min_eq_left hb, zero_sub]; nlinarith
      · simp [min_eq_right ha, min_eq_right hb]
    have hprod_le : ∀ y : F₁, w y ^ 2 ≤ w y * d y := by
      intro y; dsimp [w]
      rcases le_total (d y) 0 with hy | hy
      · simp [min_eq_left hy, sq]
      · simp [min_eq_right hy]
    have he_le : G.finEnergy F₁ w ≤ ∑ y : F₁, w y * G.finDirichletOp F₁ d y := by
      rw [finEnergy, ← G.sum_mul_finDirichletOp_comm]
      simp only [finDirichletOp, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · have h1 : (∑ y : F₁, d y * ∑ z : F₁, G.b y.1.1 z.1.1 * (w y - w z)) =
            (1 / 2 : ℝ) * ∑ y : F₁, ∑ z : F₁, G.b y.1.1 z.1.1 * (w y - w z) * (d y - d z) := by
          have ha : (∑ y : F₁, d y * ∑ z : F₁, G.b y.1.1 z.1.1 * (w y - w z)) =
              ∑ y : F₁, ∑ z : F₁, G.b y.1.1 z.1.1 * (w y - w z) * d y :=
            Finset.sum_congr rfl fun y _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
          have hb : (∑ y : F₁, ∑ z : F₁, G.b y.1.1 z.1.1 * (w y - w z) * d y) =
              ∑ y : F₁, ∑ z : F₁, G.b y.1.1 z.1.1 * (w z - w y) * d z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
            rw [G.b_symm]
          linarith [show (∑ y : F₁, ∑ z : F₁, G.b y.1.1 z.1.1 * (w y - w z) * d y) +
              (∑ y : F₁, ∑ z : F₁, G.b y.1.1 z.1.1 * (w z - w y) * d z) =
              ∑ y : F₁, ∑ z : F₁, G.b y.1.1 z.1.1 * (w y - w z) * (d y - d z) by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ ↦ by ring]
        rw [h1]
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ ?_) (by norm_num)
        have hstep := mul_le_mul_of_nonneg_left (hsub_le (d y) (d z)) (G.b_nonneg y.1.1 z.1.1)
        linarith [show G.b y.1.1 z.1.1 * ((min (d y) 0 - min (d z) 0) * (d y - d z)) =
          G.b y.1.1 z.1.1 * (w y - w z) * (d y - d z) by dsimp [w]; ring]
      · refine Finset.sum_le_sum fun y _ ↦ ?_
        have hk := G.killWeight_nonneg F₁ y
        nlinarith [hprod_le y]
    have hrhs_le : (∑ y : F₁, w y * G.finDirichletOp F₁ d y) ≤ 0 :=
      Finset.sum_nonpos fun y _ ↦ mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hLd_nonneg y)
    have hw0 : w = 0 := (G.finEnergy_eq_zero_iff hC hinf F₁ w).mp
      (le_antisymm (he_le.trans hrhs_le) (G.finEnergy_nonneg F₁ w))
    have hwx : min (d ⟨⟨x, hxC⟩, hx₁⟩) 0 = 0 := congrFun hw0 ⟨⟨x, hxC⟩, hx₁⟩
    exact sub_nonneg.mp (min_eq_right_iff.mp hwx)
  · rw [extendFin_apply_notMem F₁ _ hxF₁]
    by_cases hxF₂ : ∃ hC' : x ∈ C, (⟨x, hC'⟩ : C) ∈ F₂
    · obtain ⟨hxC, hx₂⟩ := hxF₂
      rw [extendFin_apply_mem F₂ _ ⟨⟨x, hxC⟩, hx₂⟩]
      exact G.greenFin_nonneg hC hinf F₂ ⟨v₀, hsub hv₁⟩ ⟨⟨x, hxC⟩, hx₂⟩
    · rw [extendFin_apply_notMem F₂ _ hxF₂]

end WeightedGraph

end Papers.arxiv_2605_21069
