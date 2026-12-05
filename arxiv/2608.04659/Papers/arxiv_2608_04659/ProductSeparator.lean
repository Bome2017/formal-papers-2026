module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Munaro, "Subdivided expanders and
   counterexamples to the Tree Product Conjecture", arXiv:2608.04659 (v1),
   https://arxiv.org/abs/2608.04659. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04659.Defs
public import PaperLib.Combinatorics.SimpleGraph.PolynomialGrowth
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Basic

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small Balanced Separators in Strong Products of Linear-Growth Trees

Formalizes §2 of `arXiv:2608.04659v1`:
- `periodic_level_components` (Lemma `periodic-level-components`, `arxiv_v1.tex:265`):
  every connected component `C` of `T - L(T, p, ξ)` has diameter strictly less than `2p`, and when
  `T` has linear growth with constant `a > 0`, `C` is finite with `|V(C)| ≤ 2ap`.
- `product_of_trees_separator` (Theorem `product-of-trees-separator`, `arxiv_v1.tex:285`):
  every `n`-vertex subgraph `H` of `T₁ ⊠ ⋯ ⊠ T_d ⊠ K_s` where each `T_i` is a tree with
  `HasLinearGrowthGraph a` admits a `(2 / 3)`-balanced separation of order at most
  `4 a d (3 s)^(1 / d) n^(1 - 1 / d)`.
-/

public section

namespace Papers.arxiv_2608_04659

open Finset
open scoped BigOperators SimpleGraph

section PeriodicLevel

private lemma exists_unique_mod_residue (w p ξ : ℕ) (hp : 1 ≤ p) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ p ∧ (w + j) % p = ξ % p := by
  have hlt1 : w % p < p := Nat.mod_lt _ hp
  have hlt2 : ξ % p < p := Nat.mod_lt _ hp
  rcases lt_trichotomy (w % p) (ξ % p) with hlt | heq | hgt
  · refine ⟨ξ % p - w % p, by omega, by omega, ?_⟩
    have hmod : (ξ % p - w % p) % p = ξ % p - w % p := Nat.mod_eq_of_lt (by omega)
    rw [Nat.add_mod, hmod, show w % p + (ξ % p - w % p) = ξ % p by omega, Nat.mod_eq_of_lt hlt2]
  · exact ⟨p, hp, le_rfl, by rw [Nat.add_mod_right, heq]⟩
  · refine ⟨p + ξ % p - w % p, by omega, by omega, ?_⟩
    have hmod : (p + ξ % p - w % p) % p = p + ξ % p - w % p := Nat.mod_eq_of_lt (by omega)
    rw [Nat.add_mod, hmod, show w % p + (p + ξ % p - w % p) = ξ % p + p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]

private lemma dist_triangle_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (a b c : V) : G.dist a c ≤ G.dist a b + G.dist b c := by
  have hcast : ((G.dist a c : ℕ) : ℕ∞) ≤ ((G.dist a b + G.dist b c : ℕ) : ℕ∞) := by
    rw [Nat.cast_add, (hG a c).coe_dist_eq_edist, (hG a b).coe_dist_eq_edist,
      (hG b c).coe_dist_eq_edist]
    exact G.edist_triangle
  exact Nat.cast_le.mp hcast

private lemma dist_rho_add_of_mem_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {ρ w u z : V} (hw : w ∈ (hT.uniquePath ρ u).support)
    (hz : z ∈ (hT.uniquePath w u).support) :
    T.dist ρ z = T.dist ρ w + T.dist w z := by
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
  have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
  have h3 := dist_triangle_of_connected hT.connected ρ z u
  have h4 := dist_triangle_of_connected hT.connected ρ w z
  omega

private lemma isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {u w v : V}
    {q₁ : G.Walk u w} {q₂ : G.Walk w v}
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hinter : ∀ x ∈ q₁.support, x ∈ q₂.support → x = w) :
    (q₁.append q₂).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  refine List.nodup_append.mpr ⟨hq₁.support_nodup, hq₂.support_nodup.tail, ?_⟩
  intro x hx1 y hy2 heq
  subst heq
  cases q₂ with
  | nil =>
    simp at hy2
  | @cons _ b _ hadj q₂' =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hy2
    have hxw : x = w := hinter x hx1 <| by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ hy2
    subst hxw
    have hnd := hq₂.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 hy2

private lemma lca_mem_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (ρ u v : V) :
    ∃ w : V, w ∈ (hT.uniquePath ρ u).support ∧ w ∈ (hT.uniquePath ρ v).support ∧
      w ∈ (hT.uniquePath u v).support ∧
      T.dist u w + T.dist w v = T.dist u v := by
  classical
  let I : Finset V := (hT.uniquePath ρ u).support.toFinset ∩ (hT.uniquePath ρ v).support.toFinset
  have hρI : ρ ∈ I := Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr (hT.uniquePath ρ u).start_mem_support,
     List.mem_toFinset.mpr (hT.uniquePath ρ v).start_mem_support⟩
  obtain ⟨w, hwI, hwMax⟩ := Finset.exists_max_image I (fun x ↦ T.dist ρ x) ⟨ρ, hρI⟩
  have hwu : w ∈ (hT.uniquePath ρ u).support := List.mem_toFinset.mp (Finset.mem_inter.mp hwI).1
  have hwv : w ∈ (hT.uniquePath ρ v).support := List.mem_toFinset.mp (Finset.mem_inter.mp hwI).2
  let p₁ : T.Walk w u := hT.uniquePath w u
  let p₂ : T.Walk w v := hT.uniquePath w v
  have hinter : ∀ z ∈ p₁.reverse.support, z ∈ p₂.support → z = w := by
    intro z hz1 hz2
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz1
    have hsplit₁ := hT.uniquePath_append_of_mem_support hwu
    have hsplit₂ := hT.uniquePath_append_of_mem_support hwv
    have hzu : z ∈ (hT.uniquePath ρ u).support := by
      rw [← hsplit₁]
      exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hz1)
    have hzv : z ∈ (hT.uniquePath ρ v).support := by
      rw [← hsplit₂]
      exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hz2)
    have hzI : z ∈ I := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzu, List.mem_toFinset.mpr hzv⟩
    have hmax := hwMax z hzI
    have hadd := dist_rho_add_of_mem_uniquePath hT hwu hz1
    have hdwz0 : T.dist w z = 0 := by omega
    exact (hT.connected.dist_eq_zero_iff.mp hdwz0).symm
  have hpath : (p₁.reverse.append p₂).IsPath :=
    isPath_append_of_inter_eq (hT.uniquePath_isPath w u).reverse (hT.uniquePath_isPath w v) hinter
  have heq : p₁.reverse.append p₂ = hT.uniquePath u v := hT.uniquePath_eq_of_isPath hpath
  have hw_uv : w ∈ (hT.uniquePath u v).support := by
    rw [← heq]
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl p₁.reverse.end_mem_support)
  exact ⟨w, hwu, hwv, hw_uv, hT.dist_add_dist_eq_of_mem_uniquePath_support hw_uv⟩

private def splitWalk {α : Type*} {K : SimpleGraph α} :
    ∀ {a b : α} (p : K.Walk a b) (i : ℕ), i ≤ p.length →
      Σ' (q₁ : K.Walk a (p.getVert i)) (q₂ : K.Walk (p.getVert i) b),
        q₁.length = i ∧ q₂.length + i = p.length
  | _, _, p, 0, _ =>
    ⟨.copy .nil rfl (SimpleGraph.Walk.getVert_zero p).symm,
      p.copy (SimpleGraph.Walk.getVert_zero p).symm rfl, by simp, by simp⟩
  | _, _, .cons hadj q, i + 1, hi =>
    let ⟨q₁, q₂, h1, h2⟩ := splitWalk q i (Nat.le_of_succ_le_succ hi)
    ⟨.cons hadj q₁, q₂, by simp [h1], by simp [SimpleGraph.Walk.length_cons]; omega⟩

private lemma dist_getVert_of_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {w u : V} {j : ℕ} (hj : j ≤ T.dist w u) :
    T.dist w ((hT.uniquePath w u).getVert j) = j := by
  let p := hT.uniquePath w u
  change T.dist w (p.getVert j) = j
  have hp_len : p.length = T.dist w u := hT.uniquePath_length_eq_dist w u
  obtain ⟨q₁, q₂, hq₁, hq₂⟩ := splitWalk p j (hp_len.symm ▸ hj)
  have hd1 : T.dist w (p.getVert j) ≤ q₁.length := SimpleGraph.dist_le q₁
  have hd2 : T.dist (p.getVert j) u ≤ q₂.length := SimpleGraph.dist_le q₂
  have htri := dist_triangle_of_connected hT.connected w (p.getVert j) u
  omega

private def liftWalkInduce {V : Type*} {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s),
      (G.induce s).Walk ⟨a, hp a (SimpleGraph.Walk.start_mem_support p)⟩
        ⟨b, hp b (SimpleGraph.Walk.end_mem_support p)⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hp =>
    .cons (SimpleGraph.induce_adj.mpr hadj)
      (liftWalkInduce q fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))

private lemma liftWalkInduce_length {V : Type*} {G : SimpleGraph V} {s : Set V} {a b : V}
    (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s) :
    (liftWalkInduce p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

private lemma dist_lca_lt_of_avoid_periodicLevel {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (ρ : V) {p ξ : ℕ} (hp : 1 ≤ p) (hξ : ξ < p) {w z : V}
    (hwz : w ∈ (hT.uniquePath ρ z).support)
    (havoid : ∀ x ∈ (hT.uniquePath w z).support, x ∉ periodicLevelSet T ρ p ξ) :
    T.dist w z < p := by
  by_contra hge
  push Not at hge
  obtain ⟨j, hj1, hjp, hmod⟩ := exists_unique_mod_residue (T.dist ρ w) p ξ hp
  let q := hT.uniquePath w z
  have hj_le : j ≤ q.length := by rw [hT.uniquePath_length_eq_dist]; omega
  let x := q.getVert j
  have hx_sup : x ∈ q.support := SimpleGraph.Walk.getVert_mem_support q j
  have hdx : T.dist w x = j := dist_getVert_of_uniquePath hT (by omega)
  have hrx : T.dist ρ x = T.dist ρ w + j := by
    rw [dist_rho_add_of_mem_uniquePath hT hwz hx_sup, hdx]
  have hx_mem : x ∈ periodicLevelSet T ρ p ξ := by
    rw [mem_periodicLevelSet_iff, hrx, hmod, Nat.mod_eq_of_lt hξ]
  exact havoid x hx_sup hx_mem

/-- **Lemma `periodic-level-components` (`arxiv_v1.tex:265`)**:
For any tree `T`, root `ρ`, integer `p ≥ 1`, and residue `ξ < p`, every connected component `C` of
`T - L(T, p, ξ)` has diameter strictly less than `2p` (both in `C` and in `T`), and if `T` has
linear growth with constant `a > 0`, then `V(C)` is finite with `|V(C)| ≤ 2 a p`. -/
theorem periodic_level_components {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (ρ : V)
    {p ξ : ℕ} (hp : 1 ≤ p) (hξ : ξ < p)
    (C : (T.induce (periodicLevelSet T ρ p ξ)ᶜ).ConnectedComponent) :
    (∀ u ∈ C.supp, ∀ v ∈ C.supp,
      (T.induce (periodicLevelSet T ρ p ξ)ᶜ).dist u v < 2 * p ∧ T.dist u.1 v.1 < 2 * p) ∧
      ∀ {a : ℝ}, 0 < a → T.HasLinearGrowthGraph a →
        (Subtype.val '' C.supp).Finite ∧
          ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * a * (p : ℝ) := by
  let S := periodicLevelSet T ρ p ξ
  let H := T.induce Sᶜ
  have hcomp_dist : ∀ u ∈ C.supp, ∀ v ∈ C.supp, H.dist u v < 2 * p ∧ T.dist u.1 v.1 < 2 * p := by
    classical
    intro u hu v hv
    have hreach : H.Reachable u v :=
      SimpleGraph.ConnectedComponent.eq.mp
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hu |>.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv).symm)
    obtain ⟨wH⟩ := hreach
    let wT : T.Walk u.1 v.1 := wH.map (SimpleGraph.Embedding.induce Sᶜ).toHom
    have hpath_eq : (wT.toPath : T.Walk u.1 v.1) = hT.uniquePath u.1 v.1 :=
      hT.uniquePath_eq_of_isPath wT.toPath.isPath
    have hsupp_sub : ∀ x ∈ (hT.uniquePath u.1 v.1).support, x ∈ Sᶜ := fun x hx ↦ by
      have hx' : x ∈ wT.support :=
        SimpleGraph.Walk.support_toPath_subset_support wT (hpath_eq ▸ hx)
      have hsup : wT.support = wH.support.map (SimpleGraph.Embedding.induce Sᶜ).toHom :=
        SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce Sᶜ).toHom wH
      rw [hsup] at hx'
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx'
      exact b.2
    have hH_dist : H.dist u v = T.dist u.1 v.1 := by
      refine le_antisymm ?_ ?_
      · let wLift := liftWalkInduce (hT.uniquePath u.1 v.1) hsupp_sub
        have hlen : wLift.length = T.dist u.1 v.1 :=
          (liftWalkInduce_length _ _).trans (hT.uniquePath_length_eq_dist u.1 v.1)
        exact (SimpleGraph.dist_le (wLift.copy rfl rfl)).trans (by simp [hlen])
      · have hed : T.edist u.1 v.1 ≤ H.edist u v :=
          (SimpleGraph.Embedding.induce Sᶜ).toHom.edist_le u v
        rw [← (SimpleGraph.Reachable.coe_dist_eq_edist ⟨wH⟩),
          ← (hT.connected u.1 v.1).coe_dist_eq_edist] at hed
        exact Nat.cast_le.mp hed
    obtain ⟨w, hwu, hwv, hw_uv, hadd_uv⟩ := lca_mem_uniquePath hT ρ u.1 v.1
    have hsplit_uv := hT.uniquePath_append_of_mem_support hw_uv
    have hw_u_avoid : ∀ x ∈ (hT.uniquePath w u.1).support, x ∉ S := fun x hx ↦ by
      have hx' : x ∈ (hT.uniquePath u.1 w).support := by
        rw [← hT.uniquePath_reverse w u.1, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hx
      have hx'' : x ∈ (hT.uniquePath u.1 v.1).support := by
        rw [← hsplit_uv]
        exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl hx')
      exact hsupp_sub x hx''
    have hw_v_avoid : ∀ x ∈ (hT.uniquePath w v.1).support, x ∉ S := fun x hx ↦ by
      have hx'' : x ∈ (hT.uniquePath u.1 v.1).support := by
        rw [← hsplit_uv]
        exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hx)
      exact hsupp_sub x hx''
    have hdu := dist_lca_lt_of_avoid_periodicLevel hT ρ hp hξ hwu hw_u_avoid
    have hdv := dist_lca_lt_of_avoid_periodicLevel hT ρ hp hξ hwv hw_v_avoid
    have hdt : T.dist u.1 v.1 < 2 * p := by
      rw [← hadd_uv, SimpleGraph.dist_comm (G := T)]
      omega
    exact ⟨hH_dist ▸ hdt, hdt⟩
  refine ⟨hcomp_dist, fun {a} ha hlin ↦ ?_⟩
  obtain ⟨c, hc⟩ := Quot.exists_rep C
  have hc_mem : c ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hc
  have hsub_ball : Subtype.val '' C.supp ⊆ T.closedBallSet c.1 (2 * p) := by
    rintro _ ⟨x, hx, rfl⟩
    have hdt : T.dist c.1 x.1 < 2 * p := (hcomp_dist c hc_mem x hx).2
    rw [SimpleGraph.mem_closedBallSet, ← (hT.connected c.1 x.1).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (by omega)
  have hp2 : 1 ≤ 2 * p := by omega
  have hball := hlin c.1 (2 * p) hp2
  refine ⟨hball.1.subset hsub_ball, ?_⟩
  have hnc : ((Subtype.val '' C.supp).ncard : ℝ) ≤ ((T.closedBallSet c.1 (2 * p)).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hsub_ball hball.1)
  have hbound : ((T.closedBallSet c.1 (2 * p)).ncard : ℝ) ≤ a * ((2 * p : ℕ) : ℝ) := hball.2
  have hcast : a * ((2 * p : ℕ) : ℝ) = 2 * a * (p : ℝ) := by push_cast; ring
  linarith

end PeriodicLevel

section ProductSeparator

private lemma card_mul_filter_coord_eq {d p : ℕ} (i : Fin d) (r : Fin p) :
    p * #(Finset.univ.filter fun ξ : Fin d → Fin p ↦ ξ i = r) = p ^ d := by
  classical
  let F : Finset (Fin d → Fin p) := Finset.univ.filter fun ξ ↦ ξ i = r
  let e : (Σ _ : Fin p, ↥F) ≃ (Fin d → Fin p) :=
    { toFun := fun ⟨y, ⟨ξ, _⟩⟩ ↦ Function.update ξ i y
      invFun := fun η ↦
        ⟨η i, ⟨Function.update η i r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩⟩
      left_inv := fun ⟨y, ⟨ξ, hξ⟩⟩ ↦ by
        refine Sigma.ext (by simp) (heq_of_eq (Subtype.ext ?_))
        ext j
        by_cases hj : j = i
        · subst hj
          have hξ' : ξ j = r := (Finset.mem_filter.mp hξ).2
          simp [hξ']
        · simp [hj]
      right_inv := fun η ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_coe] at hcard
  exact hcard

private lemma rpow_one_div_mul_natCast {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : d ≠ 0) :
    (x ^ (d : ℕ)) ^ ((1 : ℝ) / (d : ℝ)) = x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [← Real.rpow_natCast x d, ← Real.rpow_mul hx, mul_one_div_cancel hd_ne, Real.rpow_one]

private lemma rpow_one_div_pow_natCast {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : d ≠ 0) :
    (x ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℕ) = x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hd_ne, Real.rpow_one]

private lemma reachable_proj_induce {d s : ℕ} {W : Fin d → Type*}
    {T : ∀ i : Fin d, SimpleGraph (W i)} {U : Type*} {H : SimpleGraph U}
    (φ : H.Copy (PaperLib.SimpleGraph.piStrongProd T ⊠ SimpleGraph.completeGraph (Fin s)))
    {S : Set U} (i : Fin d) {P : Set (W i)}
    (hmap : ∀ u ∈ Sᶜ, (φ u).1 i ∈ Pᶜ)
    {x y : ↥Sᶜ} (w : (H.induce Sᶜ).Walk x y) :
    ((T i).induce Pᶜ).Reachable ⟨(φ x.1).1 i, hmap x.1 x.2⟩ ⟨(φ y.1).1 i, hmap y.1 y.2⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj q ih =>
    have hadjP : (PaperLib.SimpleGraph.piStrongProd T ⊠ SimpleGraph.completeGraph (Fin s)).Adj
        (φ a.1) (φ b.1) := φ.toHom.map_rel hadj
    rcases (SimpleGraph.strongProd_adj.mp hadjP).2.1 with heq | ⟨_, hpi⟩
    · have hab : (φ a.1).1 i = (φ b.1).1 i := congrFun heq i
      have hsub : (⟨(φ a.1).1 i, hmap a.1 a.2⟩ : ↥Pᶜ) = ⟨(φ b.1).1 i, hmap b.1 b.2⟩ :=
        Subtype.ext hab
      exact hsub ▸ ih
    · rcases hpi i with heq | hadjT
      · have hsub : (⟨(φ a.1).1 i, hmap a.1 a.2⟩ : ↥Pᶜ) = ⟨(φ b.1).1 i, hmap b.1 b.2⟩ :=
          Subtype.ext heq
        exact hsub ▸ ih
      · exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (show
          ((T i).induce Pᶜ).Adj ⟨(φ a.1).1 i, hmap a.1 a.2⟩ ⟨(φ b.1).1 i, hmap b.1 b.2⟩ from
            hadjT)) ih

/-- **Theorem `product-of-trees-separator` (`arxiv_v1.tex:285`)**:
For integers `d, s ≥ 1` and `a > 0`, if `T₁, …, T_d` are trees with `HasLinearGrowthGraph a` and
`H` is a finite `n`-vertex subgraph of `T₁ ⊠ ⋯ ⊠ T_d ⊠ K_s`, then `H` admits a `(2 / 3)`-balanced
separation `(A, B)` of order `|A ∩ B| ≤ 4 a d (3 s)^(1 / d) n^(1 - 1 / d)`. -/
theorem product_of_trees_separator {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) {a : ℝ} (ha : 0 < a)
    {W : Fin d → Type*} {T : ∀ i : Fin d, SimpleGraph (W i)}
    (hT : ∀ i : Fin d, (T i).IsTree ∧ (T i).HasLinearGrowthGraph a)
    {U : Type*} [Finite U] (H : SimpleGraph U)
    (hsub : H ⊑ (PaperLib.SimpleGraph.piStrongProd T ⊠ SimpleGraph.completeGraph (Fin s))) :
    ∃ A B : Set U, H.IsBalancedSeparation (2 / 3) A B ∧
      ((A ∩ B).ncard : ℝ) ≤ 4 * a * (d : ℝ) * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
        ((Nat.card U : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ))) := by
  classical
  have := Fintype.ofFinite U
  let n : ℕ := Fintype.card U
  have hn_card : Nat.card U = n := Nat.card_eq_fintype_card
  rw [hn_card]
  by_cases hn0 : n = 0
  · have hEmpty : IsEmpty U := Fintype.card_eq_zero_iff.mp hn0
    refine ⟨∅, ∅, ⟨inferInstance, ⟨by ext u; exact isEmptyElim u,
      fun u _ ↦ isEmptyElim u⟩, by simp, by simp⟩, ?_⟩
    simp only [Set.inter_self, Set.ncard_empty, Nat.cast_zero, hn0]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hd_ne : d ≠ 0 := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    let q : ℝ := (s : ℝ) * (2 * a) ^ d
    have hq_pos : 0 < q := by positivity
    by_cases hsmall : (n : ℝ) < 3 * q * (2 : ℝ) ^ d
    · refine ⟨Set.univ, Set.univ, ⟨inferInstance, ⟨Set.union_univ _, by simp⟩,
        by simp, by simp⟩, ?_⟩
      rw [Set.inter_self, Set.ncard_univ, Nat.card_eq_fintype_card]
      have hdecomp : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        simp
      have hpow_le : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤
          (3 * q * (2 : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow hn_pos.le hsmall.le (by positivity)
      have hfactor : (3 * q * (2 : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) =
          (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * (4 * a) := by
        have hq_eq : 3 * q * (2 : ℝ) ^ d = (3 * (s : ℝ)) * (4 * a) ^ d := by
          dsimp only [q]
          rw [show (4 * a : ℝ) ^ d = (2 * a) ^ d * (2 : ℝ) ^ d by
            rw [← mul_pow]; ring_nf]
          ring
        rw [hq_eq, Real.mul_rpow (by positivity) (by positivity),
          rpow_one_div_mul_natCast (by positivity) hd_ne]
      have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hmain : (n : ℝ) ≤ 4 * a * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
        calc
          (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := hdecomp
          _ ≤ ((3 * q * (2 : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ))) *
              (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = ((3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * (4 * a)) *
              (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by rw [hfactor]
          _ = 4 * a * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
              (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by ring
      have hnonneg : 0 ≤ 4 * a * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by positivity
      calc
        (n : ℝ) ≤ 4 * a * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := hmain
        _ = 1 * (4 * a * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ))) := (one_mul _).symm
        _ ≤ (d : ℝ) * (4 * a * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_right h1d hnonneg
        _ = 4 * a * (d : ℝ) * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by ring
    · push Not at hsmall
      obtain ⟨φ⟩ := hsub
      let X : ℝ := ((n : ℝ) / (3 * q)) ^ ((1 : ℝ) / (d : ℝ))
      have h2d : (2 : ℝ) ^ d ≤ (n : ℝ) / (3 * q) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hX_ge2 : 2 ≤ X := by
        have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ d) h2d
          (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ))
        rw [rpow_one_div_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) hd_ne] at hpow
        exact hpow
      let p : ℕ := Nat.floor X
      have hp_ge2 : 2 ≤ p := Nat.le_floor hX_ge2
      have hp_pos : 1 ≤ p := by omega
      have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      have hp_leX : (p : ℝ) ≤ X := Nat.floor_le (by positivity)
      have hX_lt : X < (p : ℝ) + 1 := Nat.lt_floor_add_one X
      have hp_ge_halfX : X / 2 ≤ (p : ℝ) := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
        linarith
      let ρ : ∀ i : Fin d, W i := fun i ↦ Classical.choice (hT i).1.nonempty
      let Sset : (Fin d → Fin p) → Finset U := fun ξ ↦
        Finset.univ.filter fun u ↦
          ∃ i : Fin d, (φ u).1 i ∈ periodicLevelSet (T i) (ρ i) p (ξ i).1
      have hsum_nat : p * ∑ ξ : Fin d → Fin p, #(Sset ξ) ≤ n * d * p ^ d := by
        have hswap : ∑ ξ : Fin d → Fin p, #(Sset ξ) =
            ∑ u : U, #(Finset.univ.filter fun ξ : Fin d → Fin p ↦ u ∈ Sset ξ) := by
          calc
            ∑ ξ : Fin d → Fin p, #(Sset ξ)
              = ∑ ξ : Fin d → Fin p, ∑ u : U, if u ∈ Sset ξ then (1 : ℕ) else 0 :=
                  Finset.sum_congr rfl fun ξ _ ↦ by
                    rw [← Finset.card_filter]; congr 1; ext u; simp
            _ = ∑ u : U, ∑ ξ : Fin d → Fin p, if u ∈ Sset ξ then (1 : ℕ) else 0 :=
                  Finset.sum_comm
            _ = ∑ u : U, #(Finset.univ.filter fun ξ : Fin d → Fin p ↦ u ∈ Sset ξ) :=
                  Finset.sum_congr rfl fun u _ ↦ (Finset.card_filter _ _).symm
        have hle_u : ∀ u : U, p * #(Finset.univ.filter fun ξ : Fin d → Fin p ↦ u ∈ Sset ξ) ≤
            d * p ^ d := fun u ↦ by
          have hsub_u : (Finset.univ.filter fun ξ : Fin d → Fin p ↦ u ∈ Sset ξ) ⊆
              Finset.univ.biUnion fun i : Fin d ↦ Finset.univ.filter fun ξ : Fin d → Fin p ↦
                (ξ i).1 = (T i).dist (ρ i) ((φ u).1 i) % p := by
            intro ξ hξ
            rw [Finset.mem_biUnion]
            dsimp only [Sset] at hξ
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hξ).2).2
            rw [mem_periodicLevelSet_iff] at hi
            exact ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩
          have hcard_bi : #(Finset.univ.filter fun ξ : Fin d → Fin p ↦ u ∈ Sset ξ) ≤
              ∑ i : Fin d, #(Finset.univ.filter fun ξ : Fin d → Fin p ↦
                ξ i = ⟨(T i).dist (ρ i) ((φ u).1 i) % p, Nat.mod_lt _ hp_pos⟩) := by
            refine (Finset.card_le_card hsub_u).trans (Finset.card_biUnion_le.trans ?_)
            refine Finset.sum_le_sum fun i _ ↦ le_of_eq (congrArg Finset.card ?_)
            exact Finset.filter_congr fun ξ _ ↦ by simp [Fin.ext_iff]
          calc
            p * #(Finset.univ.filter fun ξ : Fin d → Fin p ↦ u ∈ Sset ξ)
              ≤ ∑ i : Fin d, p * #(Finset.univ.filter fun ξ : Fin d → Fin p ↦
                  ξ i = ⟨(T i).dist (ρ i) ((φ u).1 i) % p, Nat.mod_lt _ hp_pos⟩) := by
                  rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left p hcard_bi
            _ = ∑ _i : Fin d, p ^ d := Finset.sum_congr rfl fun i _ ↦
                  card_mul_filter_coord_eq i _
            _ = d * p ^ d := by simp
        calc
          p * ∑ ξ : Fin d → Fin p, #(Sset ξ)
            = ∑ u : U, p * #(Finset.univ.filter fun ξ : Fin d → Fin p ↦ u ∈ Sset ξ) := by
                rw [hswap, Finset.mul_sum]
          _ ≤ ∑ _u : U, d * p ^ d := Finset.sum_le_sum fun u _ ↦ hle_u u
          _ = n * d * p ^ d := by simp [n, mul_assoc]
      have hexists_ξ : ∃ ξ : Fin d → Fin p, (#(Sset ξ) : ℝ) ≤ (d : ℝ) * (n : ℝ) / (p : ℝ) := by
        by_contra hneg
        push Not at hneg
        have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp_pos
        have hsum_gt : ∑ _ξ : Fin d → Fin p, (d : ℝ) * (n : ℝ) / (p : ℝ) <
            ∑ ξ : Fin d → Fin p, (#(Sset ξ) : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ξ _ ↦ hneg ξ
        have hLHS : ∑ _ξ : Fin d → Fin p, (d : ℝ) * (n : ℝ) / (p : ℝ) =
            (p : ℝ) ^ d * ((d : ℝ) * (n : ℝ) / (p : ℝ)) := by
          simp [Finset.card_univ]
        have hsum_natR : (p : ℝ) * ∑ ξ : Fin d → Fin p, (#(Sset ξ) : ℝ) ≤
            (n : ℝ) * (d : ℝ) * (p : ℝ) ^ d := by
          exact_mod_cast hsum_nat
        have hmul_gt : (p : ℝ) * ((p : ℝ) ^ d * ((d : ℝ) * (n : ℝ) / (p : ℝ))) <
            (p : ℝ) * ∑ ξ : Fin d → Fin p, (#(Sset ξ) : ℝ) := by
          rw [← hLHS]; exact mul_lt_mul_of_pos_left hsum_gt hp_posR
        have heq_cancel : (p : ℝ) * ((p : ℝ) ^ d * ((d : ℝ) * (n : ℝ) / (p : ℝ))) =
            (n : ℝ) * (d : ℝ) * (p : ℝ) ^ d := by
          field_simp [hp_posR.ne']
        linarith
      obtain ⟨ξ₀, hξ₀_card⟩ := hexists_ξ
      have hS_bound : (#(Sset ξ₀) : ℝ) ≤ 4 * a * (d : ℝ) * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
        have hdiv_le : (d : ℝ) * (n : ℝ) / (p : ℝ) ≤ (d : ℝ) * (n : ℝ) / (X / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hp_ge_halfX
        have hX_eq : X = (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) / (3 * q) ^ ((1 : ℝ) / (d : ℝ)) := by
          dsimp only [X]
          rw [Real.div_rpow hn_pos.le (by positivity)]
        have hq_rpow : (3 * q) ^ ((1 : ℝ) / (d : ℝ)) =
            (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * (2 * a) := by
          dsimp only [q]
          rw [show 3 * ((s : ℝ) * (2 * a) ^ d) = (3 * (s : ℝ)) * (2 * a) ^ d by ring,
            Real.mul_rpow (by positivity) (by positivity),
            rpow_one_div_mul_natCast (by positivity) hd_ne]
        have hn_sub : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
            (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
          rw [eq_comm, Real.rpow_sub hn_pos, Real.rpow_one]
        calc
          (#(Sset ξ₀) : ℝ) ≤ (d : ℝ) * (n : ℝ) / (p : ℝ) := hξ₀_card
          _ ≤ (d : ℝ) * (n : ℝ) / (X / 2) := hdiv_le
          _ = 2 * (d : ℝ) * (3 * q) ^ ((1 : ℝ) / (d : ℝ)) *
              ((n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
              rw [hX_eq]; field_simp
          _ = 2 * (d : ℝ) * ((3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * (2 * a)) *
              (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by rw [hq_rpow, hn_sub]
          _ = 4 * a * (d : ℝ) * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
              (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by ring
      have hcomp_le : ∀ D : (H.induce (Sset ξ₀ : Set U)ᶜ).ConnectedComponent,
          ((Subtype.val '' D.supp).ncard : ℝ) ≤ (Nat.card U : ℝ) / 3 := fun D ↦ by
        obtain ⟨x₀, hx₀⟩ := Quot.exists_rep D
        have hmap : ∀ i : Fin d, ∀ u ∈ ((Sset ξ₀ : Set U)ᶜ),
            (φ u).1 i ∈ (periodicLevelSet (T i) (ρ i) p (ξ₀ i).1)ᶜ := by
          intro i u hu hmem
          apply hu
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, i, hmem⟩
        let C : ∀ i : Fin d,
            ((T i).induce (periodicLevelSet (T i) (ρ i) p (ξ₀ i).1)ᶜ).ConnectedComponent :=
          fun i ↦ SimpleGraph.connectedComponentMk _ ⟨(φ x₀.1).1 i, hmap i x₀.1 x₀.2⟩
        have hfin_ci : ∀ i : Fin d, (Subtype.val '' (C i).supp).Finite := fun i ↦
          ((periodic_level_components (hT i).1 (ρ i) hp_pos (ξ₀ i).2 (C i)).2 ha
            (hT i).2).1
        have hnc_ci : ∀ i : Fin d, ((Subtype.val '' (C i).supp).ncard : ℝ) ≤ 2 * a * (p : ℝ) :=
          fun i ↦ ((periodic_level_components (hT i).1 (ρ i) hp_pos (ξ₀ i).2 (C i)).2 ha
            (hT i).2).2
        have hfinD : (Subtype.val '' D.supp).Finite := Set.toFinite (Subtype.val '' D.supp)
        let mapV : ↥hfinD.toFinset → (∀ i : Fin d, ↥(hfin_ci i).toFinset) × Fin s :=
          fun ⟨u, hu⟩ ↦
            have hu_mem : ∃ h : u ∈ ((Sset ξ₀ : Set U)ᶜ),
                (H.induce (Sset ξ₀ : Set U)ᶜ).connectedComponentMk ⟨u, h⟩ = D := by
              rcases hfinD.mem_toFinset.mp hu with ⟨⟨u', hu'⟩, hD, rfl⟩
              exact ⟨hu', (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hD⟩
            let uSub : ↥((Sset ξ₀ : Set U)ᶜ) := ⟨u, hu_mem.1⟩
            have hreachD : (H.induce (Sset ξ₀ : Set U)ᶜ).Reachable x₀ uSub :=
              SimpleGraph.ConnectedComponent.eq.mp (hx₀.trans hu_mem.2.symm)
            (fun i ↦ ⟨(φ u).1 i, (hfin_ci i).mem_toFinset.mpr ⟨⟨(φ u).1 i, hmap i u hu_mem.1⟩,
              (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr <| by
                obtain ⟨w⟩ := hreachD
                exact (SimpleGraph.ConnectedComponent.eq.mpr
                  (reachable_proj_induce φ i (hmap i) w)).symm, rfl⟩⟩, (φ u).2)
        have hinj : Function.Injective mapV := by
          rintro ⟨u₁, _⟩ ⟨u₂, _⟩ heq
          have hfst : ∀ i : Fin d, (φ u₁).1 i = (φ u₂).1 i := fun i ↦ by
            have h := congrArg Subtype.val (congrFun (congrArg Prod.fst heq) i)
            dsimp only [mapV] at h
            exact h
          have hsnd : (φ u₁).2 = (φ u₂).2 := by
            have h := congrArg Prod.snd heq
            dsimp only [mapV] at h
            exact h
          exact Subtype.ext (φ.injective (Prod.ext (funext hfst) hsnd))
        have hcard_le : #hfinD.toFinset ≤ (∏ i : Fin d, #(hfin_ci i).toFinset) * s := by
          simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using
            Fintype.card_le_of_injective mapV hinj
        have hncD : (Subtype.val '' D.supp).ncard = #hfinD.toFinset :=
          Set.ncard_eq_toFinset_card _ hfinD
        have hncCi : ∀ i : Fin d, (Subtype.val '' (C i).supp).ncard = #(hfin_ci i).toFinset :=
          fun i ↦ Set.ncard_eq_toFinset_card _ (hfin_ci i)
        have hprod_le : (∏ i : Fin d, ((Subtype.val '' (C i).supp).ncard : ℝ)) ≤
            (2 * a * (p : ℝ)) ^ d := by
          calc
            ∏ i : Fin d, ((Subtype.val '' (C i).supp).ncard : ℝ)
              ≤ ∏ _i : Fin d, (2 * a * (p : ℝ)) :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ hnc_ci i
            _ = (2 * a * (p : ℝ)) ^ d := by simp
        have hcardD_R : ((Subtype.val '' D.supp).ncard : ℝ) ≤ (s : ℝ) * (2 * a * (p : ℝ)) ^ d := by
          rw [hncD]
          calc
            (#hfinD.toFinset : ℝ)
              ≤ (∏ i : Fin d, ((Subtype.val '' (C i).supp).ncard : ℝ)) * (s : ℝ) := by
                  simp_rw [hncCi]
                  exact_mod_cast hcard_le
            _ ≤ (2 * a * (p : ℝ)) ^ d * (s : ℝ) :=
                mul_le_mul_of_nonneg_right hprod_le hs_pos.le
            _ = (s : ℝ) * (2 * a * (p : ℝ)) ^ d := by ring
        have hqp : (s : ℝ) * (2 * a * (p : ℝ)) ^ d ≤ (n : ℝ) / 3 := by
          have hp_pow : (p : ℝ) ^ d ≤ (n : ℝ) / (3 * q) := by
            calc
              (p : ℝ) ^ d ≤ X ^ d := pow_le_pow_left₀ hp_posR.le hp_leX d
              _ = (n : ℝ) / (3 * q) := rpow_one_div_pow_natCast (by positivity) hd_ne
          have hmul_q : q * (p : ℝ) ^ d ≤ q * ((n : ℝ) / (3 * q)) :=
            mul_le_mul_of_nonneg_left hp_pow hq_pos.le
          have hq_id : (s : ℝ) * (2 * a * (p : ℝ)) ^ d = q * (p : ℝ) ^ d := by
            dsimp only [q]; rw [mul_pow]; ring
          have hq_rhs : q * ((n : ℝ) / (3 * q)) = (n : ℝ) / 3 := by field_simp [hq_pos.ne']
          linarith
        rw [Nat.card_eq_fintype_card]
        exact hcardD_R.trans hqp
      obtain ⟨A, B, hAB_bal, hAB_inter⟩ :=
        SimpleGraph.exists_isBalancedSeparation_of_components_le H (Sset ξ₀ : Set U) hcomp_le
      refine ⟨A, B, hAB_bal, ?_⟩
      rw [hAB_inter, Set.ncard_coe_finset]
      exact hS_bound

end ProductSeparator

end Papers.arxiv_2608_04659
