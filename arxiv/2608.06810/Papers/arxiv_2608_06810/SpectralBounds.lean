module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xucheng Bu, Lihua Feng, Lu Lu, Rongrong Lu,
   "A Spectral Hilton--Milner--Frankl Theorem for $t$-Intersecting Families", arXiv:2608.06810,
   https://arxiv.org/abs/2608.06810. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_06810/README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Papers.arxiv_2608_06810.Defs

import PaperLib.Analysis.Convex.Maclaurin
import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Preliminaries and Product-Layer Bounds (`arXiv:2608.06810`)

Formalizes Sections 2 and 3.2 of `arXiv:2608.06810`:
1. Monotonicity, subadditivity, strict monotonicity via weak irreducibility, the
   Keevash--Lenz--Mubayi edge-count bound, and orbit-averaging symmetrization (`lem:basic`,
   `lem:strict-monotonicity`, `lem:edge-bound`, `lem:symmetrization`).
2. Product-layer factorization, `betaCoeff` upper and lower bounds, kernel radii for `rStar` and
   `completePlusOne` (and proper subgraphs), product-layer specializations, and the exact full-star
   formula (`lem:product`, `lem:beta-lower`, `eq:beta-upper`, `prop:kernel-radii`,
   `lem:star-formula`, `eq:Z-bound`).
-/

public section

namespace Papers.arxiv_2608_06810
open Finset TauCeti

/-! ### 1. Basic spectral properties, strict monotonicity, edge bound, and symmetrization -/
section SpectralPrelims

private lemma lpRadius_eq_zero_of_isEmpty {k m : ℕ} {V : Type*} [Fintype V] [IsEmpty V]
    (H : UniformHypergraph k V) : lpRadius m H = 0 := by
  simp [lpRadius_def, show Hypermatrix.unitSphereNonneg m V = ∅ by
    ext x; simp [Hypermatrix.mem_unitSphereNonneg]]

/-- Edge-inclusion monotonicity of `lpRadius`. -/
theorem lpRadius_mono {k m : ℕ} {V : Type*} [Fintype V] {G H : UniformHypergraph k V}
    (hm : 1 ≤ m) (hsub : G.edges ⊆ H.edges) : lpRadius m G ≤ lpRadius m H := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [lpRadius_eq_zero_of_isEmpty, lpRadius_eq_zero_of_isEmpty]
  · exact lpRadius_le_of_forall hm G fun x hx ↦
      (mul_le_mul_of_nonneg_left (objVal_mono hsub hx.1) (Nat.cast_nonneg _)).trans
        (objVal_mul_factorial_le_lpRadius hm H hx)

/-- Union subadditivity of `lpRadius`. -/
theorem lpRadius_le_add_of_edges_subset_union {k m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K G H : UniformHypergraph k V} (hm : 1 ≤ m) (hsub : K.edges ⊆ G.edges ∪ H.edges) :
    lpRadius m K ≤ lpRadius m G + lpRadius m H := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [lpRadius_eq_zero_of_isEmpty]
  · exact lpRadius_le_of_forall hm K fun x hx ↦ ((mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Finset.prod_nonneg fun v _ ↦ hx.1 v)
        |>.trans (objVal_union_le G H hx.1)) (Nat.cast_nonneg _)).trans_eq (mul_add _ _ _)).trans
      (add_le_add (objVal_mul_factorial_le_lpRadius hm G hx)
        (objVal_mul_factorial_le_lpRadius hm H hx))

private lemma objVal_biUnion_le {k : ℕ} {V ι : Type*} [DecidableEq V]
    (s : Finset ι) (F : ι → UniformHypergraph k V) {x : V → ℝ}
    (hx : x ∈ Hypermatrix.nonnegOrthant V) :
    ∑ e ∈ s.biUnion fun i ↦ (F i).edges, ∏ v ∈ e, x v ≤ ∑ i ∈ s, objVal (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha, objVal_def]
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      Finset.prod_nonneg fun v _ ↦ hx v)).trans
      (Finset.sum_union_inter.le.trans (add_le_add le_rfl ih))

private lemma objVal_le_sum_of_edges_subset_biUnion {k : ℕ} {V ι : Type*} [DecidableEq V]
    {K : UniformHypergraph k V} {s : Finset ι} {F : ι → UniformHypergraph k V}
    (hsub : K.edges ⊆ s.biUnion fun i ↦ (F i).edges) {x : V → ℝ}
    (hx : x ∈ Hypermatrix.nonnegOrthant V) : objVal K x ≤ ∑ i ∈ s, objVal (F i) x :=
  (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Finset.prod_nonneg fun v _ ↦ hx v).trans
    (objVal_biUnion_le s F hx)

/-- Finite-union subadditivity of `lpRadius`. -/
theorem lpRadius_le_sum_of_edges_subset_biUnion {k m : ℕ} {V ι : Type*} [Fintype V] [DecidableEq V]
    {K : UniformHypergraph k V} {s : Finset ι} {F : ι → UniformHypergraph k V} (hm : 1 ≤ m)
    (hsub : K.edges ⊆ s.biUnion fun i ↦ (F i).edges) :
        lpRadius m K ≤ ∑ i ∈ s, lpRadius m (F i) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [lpRadius_eq_zero_of_isEmpty]
  · refine lpRadius_le_of_forall hm K fun x hx ↦ ?_
    exact ((mul_le_mul_of_nonneg_left (objVal_le_sum_of_edges_subset_biUnion hsub hx.1)
      (Nat.cast_nonneg k.factorial)).trans_eq (Finset.mul_sum _ _ _)).trans
      (Finset.sum_le_sum fun i _ ↦ objVal_mul_factorial_le_lpRadius hm (F i) hx)

/-- Connectedness of `H.toHypergraph.primalGraph` is equivalent to connectedness of
`H.toHypergraph` (`[Nonempty V]`). -/
theorem primalGraph_connected_iff_isConnected {k : ℕ} {V : Type*} [Nonempty V]
    (H : UniformHypergraph k V) :
    H.toHypergraph.primalGraph.Connected ↔ H.toHypergraph.IsConnected := by
  have hreach : ∀ u v : V,
      H.toHypergraph.primalGraph.Reachable u v ↔ H.toHypergraph.VertReachable u v := by
    intro u v
    rw [SimpleGraph.reachable_iff_reflTransGen, Hypergraph.vertReachable_def,
      UniformHypergraph.toHypergraph_vertexSet]
    simp only [Set.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.trans (.single (Hypergraph.primalGraph_adj.mp hadj).2)
    · induction h with
      | refl => exact .refl
      | @tail a b _ hadj ih =>
        by_cases hab : a = b
        · subst hab; exact ih
        · exact ih.tail (Hypergraph.primalGraph_adj.mpr ⟨hab, hadj⟩)
  rw [SimpleGraph.connected_iff, Hypergraph.isConnected_def,
    UniformHypergraph.toHypergraph_vertexSet]
  exact ⟨fun ⟨hpre, _⟩ ↦ ⟨Set.univ_nonempty, fun u _ v _ ↦ (hreach u v).mp (hpre u v)⟩,
    fun ⟨_, hvert⟩ ↦ ⟨fun u v ↦ (hreach u v).mpr (hvert (Set.mem_univ u) (Set.mem_univ v)),
      ‹Nonempty V›⟩⟩

/-- Strict monotonicity of `lpRadius`: if `G.edges ⊂ H.edges` and the two-section of `H` is
connected, then `lpRadius k G < lpRadius k H` (`1 ≤ k`). -/
theorem lpRadius_lt_of_ssubset {k : ℕ} {V : Type*} [Fintype V] {G H : UniformHypergraph k V}
    (hk : 1 ≤ k) (hss : G.edges ⊂ H.edges) (hconn : H.toHypergraph.primalGraph.Connected) :
    lpRadius k G < lpRadius k H := by
  classical
  have : Nonempty V := hconn.nonempty
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hsub : Subsingleton V := ⟨fun u v ↦ by
      obtain ⟨w⟩ := hconn u v
      induction w with
      | nil => rfl
      | @cons a b _ hadj _ _ =>
        exfalso
        obtain ⟨hne, e, he, ha, hb⟩ := Hypergraph.primalGraph_adj.mp hadj
        obtain ⟨f, hf, rfl⟩ := (UniformHypergraph.toHypergraph_edgeSet H) ▸ he
        obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (H.edge_card f hf)
        exact hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)⟩
    obtain ⟨e₀, he₀H, he₀G⟩ := Finset.exists_of_ssubset hss
    obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp (H.edge_card e₀ he₀H)
    have hGemp : G.edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (G.edge_card e he)
      rw [Subsingleton.elim v v₀] at he; exact he₀G he
    rw [UniformHypergraph.ext (hGemp.trans UniformHypergraph.edges_empty.symm),
      lpRadius_empty le_rfl]
    refine (show (0 : ℝ) < (1 : ℕ).factorial * objVal H (fun _ ↦ 1) by
      rw [Nat.factorial_one, Nat.cast_one, one_mul, objVal_def]
      exact Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun _ _ ↦ zero_lt_one) ⟨{v₀}, he₀H⟩).trans_le
      (objVal_mul_factorial_le_lpRadius le_rfl H ⟨fun _ ↦ zero_le_one, by
        simp [Fintype.card_eq_one_iff.mpr ⟨v₀, fun v ↦ Subsingleton.elim v v₀⟩]⟩)
  · by_contra hle; push Not at hle
    have heq : lpRadius k G = lpRadius k H :=
      le_antisymm (lpRadius_mono hk (Finset.ssubset_iff_subset_ne.mp hss).1) hle
    obtain ⟨x, hx, _, hlpG⟩ := exists_isMaxOn_lpRadius_eq hk G
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hx_eq : (k.factorial : ℝ) * objVal H x = lpRadius k H := by
      refine le_antisymm (objVal_mul_factorial_le_lpRadius hk H hx) ?_
      rw [← heq, ← hlpG]; exact mul_le_mul_of_nonneg_left
        (objVal_mono (Finset.ssubset_iff_subset_ne.mp hss).1 hx.1) hfact_pos.le
    have hxH_max : IsMaxOn (objVal H) (Hypermatrix.unitSphereNonneg k V) x := fun y hy ↦
      le_of_mul_le_mul_left ((objVal_mul_factorial_le_lpRadius hk H hy).trans_eq hx_eq.symm)
        hfact_pos
    have hx_eval_max : IsMaxOn (Hypermatrix.eval (H.toHypergraph.adjTensor k))
        (Hypermatrix.unitSphereNonneg k V) x := fun y hy ↦ by
      change Hypermatrix.eval (H.toHypergraph.adjTensor k) y ≤
        Hypermatrix.eval (H.toHypergraph.adjTensor k) x
      rw [eval_adjTensor_eq_mul_objVal hk H y, eval_adjTensor_eq_mul_objVal hk H x]
      exact mul_le_mul_of_nonneg_left (hxH_max hy) (Nat.cast_nonneg k)
    have hIrr : (H.toHypergraph.adjTensor k).IsWeaklyIrreducible :=
      (Hypermatrix.isWeaklyIrreducible_iff_of_pos hk _).mpr
        ((H.toHypergraph.isConnected_iff_forall_cut_adjTensor_pos hk2
          H.toHypergraph_vertexSet H.isUniform_toHypergraph).mp
          ((primalGraph_connected_iff_isConnected H).mp hconn))
    have hx_pos : x ∈ Hypermatrix.posOrthant V :=
      Hypermatrix.mem_posOrthant_of_isMaxOn_unitSphereNonneg hk2
        (H.toHypergraph.isNonneg_adjTensor k) hIrr hx hx_eval_max
    obtain ⟨e₀, he₀H, he₀G⟩ := Finset.exists_of_ssubset hss
    have hlt_obj : objVal G x < objVal H x := by
      rw [objVal_def, objVal_def, ← Finset.add_sum_erase H.edges _ he₀H]
      have hle_rem : ∑ e ∈ G.edges, ∏ v ∈ e, x v ≤ ∑ e ∈ H.edges.erase e₀, ∏ v ∈ e, x v :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ he₀G (h ▸ he), (Finset.ssubset_iff_subset_ne.mp hss).1 he⟩)
          fun _ _ _ ↦ Finset.prod_nonneg fun v _ ↦ hx.1 v
      linarith [Finset.prod_pos (s := e₀) fun v _ ↦ hx_pos v]
    have h1 := hx_eq.le; rw [← heq, ← hlpG] at h1
    linarith [le_of_mul_le_mul_left h1 hfact_pos]

/-- Strict monotonicity of `spectralRadius` (`2 ≤ k`). -/
theorem spectralRadius_lt_of_ssubset {k : ℕ} {V : Type*} [Fintype V]
    {G H : UniformHypergraph k V} (hk : 2 ≤ k) (hss : G.edges ⊂ H.edges)
    (hconn : H.toHypergraph.primalGraph.Connected) :
    G.toHypergraph.spectralRadius k < H.toHypergraph.spectralRadius k :=
  (spectralRadius_lt_iff_lpRadius_lt hk G H).mpr (lpRadius_lt_of_ssubset (by omega) hss hconn)

/-- Keevash--Lenz--Mubayi edge-count upper bound: `lpRadius k G ≤ (k! * #G.edges) ^ θ` (`1 ≤ k`).
-/
theorem lpRadius_le_card_edges_rpow {k : ℕ} {V : Type*} [Fintype V] (hk : 1 ≤ k)
    (G : UniformHypergraph k V) : lpRadius k G ≤ ((k.factorial * #G.edges : ℕ) :
        ℝ) ^ thetaVal k := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [lpRadius_eq_zero_of_isEmpty]; positivity
  · rcases Nat.eq_zero_or_pos #G.edges with hm0 | hm_pos
    · rw [UniformHypergraph.ext ((Finset.card_eq_zero.mp hm0).trans
        UniformHypergraph.edges_empty.symm), lpRadius_empty hk]; positivity
    · refine lpRadius_le_of_forall hk G fun x hx ↦ ?_
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hm_pos_r : (0 : ℝ) < (#G.edges : ℝ) := Nat.cast_pos.mpr hm_pos
      have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      let m : ℝ := (#G.edges : ℝ)
      have hpm := Real.rpow_arith_mean_le_arith_mean_rpow G.edges (fun _ ↦ 1 / m)
        (fun e ↦ ∏ v ∈ e, x v) (fun _ _ ↦ by positivity)
        (by simp only [Finset.sum_const, nsmul_eq_mul, m]; exact mul_one_div_cancel hm_pos_r.ne')
        (fun _ _ ↦ Finset.prod_nonneg fun v _ ↦ hx.1 v) (by exact_mod_cast hk : (1 : ℝ) ≤ (k : ℝ))
      rw [show (∑ e ∈ G.edges, (1 / m) * ∏ v ∈ e, x v) = objVal G x / m by
            rw [← Finset.mul_sum, objVal_def, one_div_mul_eq_div],
          show (∑ e ∈ G.edges, (1 / m) * (∏ v ∈ e, x v) ^ (k : ℝ)) =
              (∑ e ∈ G.edges, ∏ v ∈ e, x v ^ k) / m by
            rw [← Finset.mul_sum, one_div_mul_eq_div]; congr 1
            exact Finset.sum_congr rfl fun e _ ↦ by rw [Real.rpow_natCast, Finset.prod_pow]]
        at hpm
      have hkV : k ≤ Fintype.card V := by
        obtain ⟨e, he⟩ := Finset.card_pos.mp hm_pos
        simpa [G.edge_card e he] using Finset.card_le_univ e
      have hes : ∑ e ∈ G.edges, ∏ v ∈ e, x v ^ k ≤
          (Finset.univ : Finset V).esymmSum k (fun v ↦ x v ^ k) := by
        rw [Finset.esymmSum_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg G.edges_subset_powersetCard
          fun _ _ _ ↦ Finset.prod_nonneg fun v _ ↦ pow_nonneg (hx.1 v) k
      have hmac := Finset.esymmSum_le_choose_mul_avg_pow (Finset.univ : Finset V) hk
        (by simpa using hkV) (fun v _ ↦ pow_nonneg (hx.1 v) k)
      rw [Finset.card_univ, show (∑ v : V, x v ^ k) / (Fintype.card V : ℝ) =
        1 / (Fintype.card V : ℝ) by rw [hx.2]] at hmac
      have hchoose_le : ((Fintype.card V).choose k : ℝ) * (1 / (Fintype.card V : ℝ)) ^ k ≤
          1 / (k.factorial : ℝ) := by
        have hreal : (k.factorial : ℝ) * ((Fintype.card V).choose k : ℝ) ≤
            (Fintype.card V : ℝ) ^ k := by
          exact_mod_cast (by rw [← Nat.descFactorial_eq_factorial_mul_choose]
                             exact Nat.descFactorial_le_pow _ k :
            k.factorial * (Fintype.card V).choose k ≤ (Fintype.card V) ^ k)
        rw [one_div_pow, mul_one_div, div_le_div_iff₀
          (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k) hfact_pos, one_mul]; linarith
      have hpow_bound : (objVal G x / m) ^ (k : ℝ) ≤ (1 / (k.factorial : ℝ)) / m :=
        hpm.trans (div_le_div_of_nonneg_right (hes.trans (hmac.trans hchoose_le)) hm_pos_r.le)
      have hobj_nn : 0 ≤ objVal G x := objVal_nonneg G hx.1
      have hmul_pow : ((k.factorial : ℝ) * objVal G x) ^ (k : ℝ) ≤
          ((k.factorial : ℝ) * m) ^ ((k : ℝ) - 1) := by
        have hdiv : objVal G x ^ (k : ℝ) / m ^ (k : ℝ) ≤ 1 / ((k.factorial : ℝ) * m) := by
          rw [← Real.div_rpow hobj_nn hm_pos_r.le]; exact hpow_bound.trans_eq (by ring)
        have hobj_le : objVal G x ^ (k : ℝ) ≤ m ^ (k : ℝ) / ((k.factorial : ℝ) * m) :=
          ((div_le_iff₀ (Real.rpow_pos_of_pos hm_pos_r _)).mp hdiv).trans_eq (by ring)
        rw [Real.mul_rpow hfact_pos.le hobj_nn, show ((k.factorial : ℝ) * m) ^ ((k : ℝ) - 1) =
            (k.factorial : ℝ) ^ (k : ℝ) * (m ^ (k : ℝ) / ((k.factorial : ℝ) * m)) by
              rw [Real.rpow_sub (mul_pos hfact_pos hm_pos_r), Real.rpow_one,
                Real.mul_rpow hfact_pos.le hm_pos_r.le]; ring]
        exact mul_le_mul_of_nonneg_left hobj_le (Real.rpow_nonneg hfact_pos.le _)
      have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hfact_pos.le hobj_nn) _)
        hmul_pow (inv_nonneg.mpr hk_pos.le)
      rw [← Real.rpow_mul (mul_nonneg hfact_pos.le hobj_nn), mul_inv_cancel₀ hk_ne, Real.rpow_one,
        ← Real.rpow_mul (mul_nonneg hfact_pos.le hm_pos_r.le), ← div_eq_mul_inv,
        ← thetaVal_def] at hfinal
      simpa [m, Nat.cast_mul] using hfinal

/-- Automorphism group of a `k`-uniform hypergraph `G` on `V`. -/
def autSubgroup {k : ℕ} {V : Type*} (G : UniformHypergraph k V) : Subgroup (Equiv.Perm V) where
  carrier := { σ : Equiv.Perm V | G.mapEquiv σ = G }
  mul_mem' {σ τ} hσ hτ := by
    change G.mapEquiv (τ.trans σ) = G; rw [← UniformHypergraph.mapEquiv_trans, hτ, hσ]
  one_mem' := UniformHypergraph.mapEquiv_id G
  inv_mem' {σ} hσ := by
    change G.mapEquiv σ⁻¹ = G
    calc G.mapEquiv σ⁻¹ = (G.mapEquiv σ).mapEquiv σ⁻¹ := by rw [hσ]
      _ = G.mapEquiv (σ⁻¹ * σ) := UniformHypergraph.mapEquiv_trans σ σ⁻¹ G
      _ = G.mapEquiv 1 := by rw [inv_mul_cancel]
      _ = G := UniformHypergraph.mapEquiv_id G

@[simp] theorem mem_autSubgroup {k : ℕ} {V : Type*} {G : UniformHypergraph k V}
    {σ : Equiv.Perm V} : σ ∈ autSubgroup G ↔ G.mapEquiv σ = G := Iff.rfl

/-- Group-orbit symmetrization (`lem:symmetrization`): for `1 ≤ k ≤ m` and `A ≤ autSubgroup G`,
there exists a maximizer of `objVal G` on `unitSphereNonneg m V` constant on every `A`-orbit. -/
theorem exists_isMaxOn_lpRadius_invariant {k m : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {G : UniformHypergraph k V} (hk : 1 ≤ k) (hkm : k ≤ m) (A : Subgroup (Equiv.Perm V))
    (hAG : A ≤ autSubgroup G) : ∃ x ∈ Hypermatrix.unitSphereNonneg m V,
      IsMaxOn (objVal G) (Hypermatrix.unitSphereNonneg m V) x ∧
      ∀ σ ∈ A, ∀ v : V, x (σ v) = x v := by
  classical
  obtain ⟨x₀, hx₀, hmax⟩ := exists_isMaxOn_lpRadius (hk.trans hkm) G
  let _ : Fintype A := Fintype.ofFinite A
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); let y : V → ℝ := fun v ↦ x₀ v ^ m
  have hy_nn : ∀ v : V, 0 ≤ y v := fun v ↦ pow_nonneg (hx₀.1 v) m
  let ybar : V → ℝ := fun v ↦ (1 / (Fintype.card A : ℝ)) * ∑ σ : A, y (σ.1 v)
  have hybar_nn : ∀ v : V, 0 ≤ ybar v := fun v ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦ hy_nn (σ.1 v))
  let xbar : V → ℝ := fun v ↦ ybar v ^ (1 / (m : ℝ))
  have hxbar_pow : ∀ v : V, xbar v ^ m = ybar v := fun v ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hybar_nn v), one_div_mul_cancel hm_ne, Real.rpow_one]
  have hxbar_sum : ∑ v : V, xbar v ^ m = 1 := by
    simp_rw [hxbar_pow, ybar, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hperm : ∀ σ : A, ∑ v : V, y (σ.1 v) = 1 := fun σ ↦ by
      simpa [y] using (Equiv.sum_comp σ.1 (fun v ↦ x₀ v ^ m)).trans hx₀.2
    simp_rw [hperm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      one_div_mul_cancel hA_pos.ne']
  have hedge : ∀ e ∈ G.edges,
      (1 / (Fintype.card A : ℝ)) * ∑ σ : A, ∏ i ∈ e, x₀ (σ.1 i) ≤ ∏ i ∈ e, xbar i := by
    intro e he
    by_cases hzero : ∃ i ∈ e, ybar i = 0
    · obtain ⟨i₀, hi₀e, hi₀z⟩ := hzero
      have hsum0 : ∑ σ : A, y (σ.1 i₀) = 0 := by
        simpa [ybar, hA_pos.ne'] using congrArg ((Fintype.card A : ℝ) * ·) hi₀z
      have hx0_zero : ∀ σ : A, x₀ (σ.1 i₀) = 0 := fun σ ↦ (pow_eq_zero_iff (by omega : m ≠ 0)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun σ _ ↦ hy_nn (σ.1 i₀)).mp hsum0 σ (Finset.mem_univ _))
      rw [show (1 / (Fintype.card A : ℝ)) * ∑ σ : A, ∏ i ∈ e, x₀ (σ.1 i) = 0 by
        simp [fun σ : A ↦ Finset.prod_eq_zero (f := fun i ↦ x₀ (σ.1 i)) hi₀e (hx0_zero σ)]]
      exact Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hybar_nn i) _
    · push Not at hzero
      have hybar_pos : ∀ i ∈ e, 0 < ybar i := fun i hi ↦
        lt_of_le_of_ne (hybar_nn i) (Ne.symm (hzero i hi))
      have hprod_pos : 0 < ∏ i ∈ e, xbar i :=
        Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (hybar_pos i hi) _
      let s : Finset (Option V) := insert none (e.map ⟨some, Option.some_injective V⟩)
      have hnone_not : none ∉ e.map ⟨some, Option.some_injective V⟩ := by simp
      let w : Option V → ℝ | none => ((m - k : ℕ) : ℝ) / (m : ℝ) | some _ => 1 / (m : ℝ)
      have hw_sum : ∑ j ∈ s, w j = 1 := by
        rw [Finset.sum_insert hnone_not, Finset.sum_map, show
          ∑ x ∈ e, w ((⟨some, Option.some_injective V⟩ : V ↪ Option V) x) = (k : ℝ) / (m : ℝ) by
            simp only [w, Function.Embedding.coeFn_mk, Finset.sum_const, G.edge_card e he,
              nsmul_eq_mul, mul_one_div]]
        dsimp only [w]; rw [Nat.cast_sub hkm]; field_simp [hm_ne]; ring
      have hσ_ineq : ∀ σ : A, (∏ i ∈ e, x₀ (σ.1 i)) / (∏ i ∈ e, xbar i) ≤
          (∑ i ∈ e, (1 / (m : ℝ)) * (y (σ.1 i) / ybar i)) + ((m - k : ℕ) : ℝ) / (m : ℝ) := by
        intro σ; let z : Option V → ℝ | none => 1 | some i => y (σ.1 i) / ybar i
        have hamgm := Real.geom_mean_le_arith_mean_weighted s w z
          (fun j _ ↦ by cases j <;> positivity) hw_sum (fun j _ ↦ by
            cases j with
            | none => exact zero_le_one
            | some _ => exact div_nonneg (hy_nn _) (hybar_nn _))
        have hlhs : ∏ j ∈ s, z j ^ w j = (∏ i ∈ e, x₀ (σ.1 i)) / (∏ i ∈ e, xbar i) := by
          rw [Finset.prod_insert hnone_not, Finset.prod_map,
            show z none ^ w none = 1 by simp [z], one_mul, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp only [z, w, xbar, y, Function.Embedding.coeFn_mk]
          rw [Real.div_rpow (pow_nonneg (hx₀.1 _) m) (hybar_nn i), ← Real.rpow_natCast,
            ← Real.rpow_mul (hx₀.1 _), mul_one_div_cancel hm_ne, Real.rpow_one]
        rwa [hlhs, show ∑ j ∈ s, w j * z j =
            (∑ i ∈ e, (1 / (m : ℝ)) * (y (σ.1 i) / ybar i)) + ((m - k : ℕ) : ℝ) / (m : ℝ) by
          rw [Finset.sum_insert hnone_not, Finset.sum_map]
          simp only [w, z, Function.Embedding.coeFn_mk, mul_one, add_comm]] at hamgm
      refine (div_le_one hprod_pos).mp (calc
        ((1 / (Fintype.card A : ℝ)) * ∑ σ : A, ∏ i ∈ e, x₀ (σ.1 i)) / (∏ i ∈ e, xbar i)
          = (1 / (Fintype.card A : ℝ)) * ∑ σ : A, (∏ i ∈ e, x₀ (σ.1 i)) / (∏ i ∈ e, xbar i) := by
              rw [mul_div_assoc, Finset.sum_div]
        _ ≤ (1 / (Fintype.card A : ℝ)) * ∑ σ : A,
              ((∑ i ∈ e, (1 / (m : ℝ)) * (y (σ.1 i) / ybar i)) + ((m - k : ℕ) : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hσ_ineq σ) (by positivity)
        _ = (∑ i ∈ e, (1 / (m : ℝ)) * (((1 / (Fintype.card A : ℝ)) * ∑ σ : A, y
            (σ.1 i)) / ybar i)) + ((m - k : ℕ) : ℝ) / (m : ℝ) := by
            rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              show (1 / (Fintype.card A : ℝ)) *
                ((Fintype.card A : ℝ) * (((m - k : ℕ) : ℝ) / (m : ℝ))) =
                ((m - k : ℕ) : ℝ) / (m : ℝ) by field_simp [hA_pos.ne'], Finset.sum_comm,
              Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, ← Finset.sum_div]; ring
        _ = 1 := by
            rw [Finset.sum_congr rfl fun i hi ↦ by rw [div_self (hybar_pos i hi).ne', mul_one],
              Finset.sum_const, G.edge_card e he, nsmul_eq_mul, mul_one_div, Nat.cast_sub hkm]
            field_simp [hm_ne]; ring)
  have hobj_le : objVal G x₀ ≤ objVal G xbar := by
    have hσ_eq : ∀ σ : A, objVal G (x₀ ∘ σ.1) = objVal G x₀ := fun σ ↦ by
      rw [← objVal_mapEquiv σ.1 G x₀, mem_autSubgroup.mp (hAG σ.2)]
    calc objVal G x₀
        = (1 / (Fintype.card A : ℝ)) * ∑ σ : A, objVal G (x₀ ∘ σ.1) := by
          simp_rw [hσ_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hA_pos.ne']
      _ = ∑ e ∈ G.edges, (1 / (Fintype.card A : ℝ)) * ∑ σ : A, ∏ i ∈ e, x₀ (σ.1 i) := by
          simp_rw [objVal_def, Finset.sum_comm (s := (Finset.univ : Finset A)), Finset.mul_sum]; rfl
      _ ≤ ∑ e ∈ G.edges, ∏ i ∈ e, xbar i := Finset.sum_le_sum hedge
      _ = objVal G xbar := (objVal_def G xbar).symm
  refine ⟨xbar, ⟨fun v ↦ Real.rpow_nonneg (hybar_nn v) _, hxbar_sum⟩,
    fun z hz ↦ (hmax hz).trans hobj_le, fun τ hτ v ↦ ?_⟩
  dsimp only [xbar, ybar]; congr 2
  exact Equiv.sum_comp (Equiv.mulRight ⟨τ, hτ⟩) fun σ : A ↦ y (σ.1 v)

/-- Transposition-invariant maximizer specialization of `exists_isMaxOn_lpRadius_invariant`. -/
theorem exists_isMaxOn_lpRadius_swap_eq {k m : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : UniformHypergraph k V) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ x ∈ Hypermatrix.unitSphereNonneg m V,
      IsMaxOn (objVal G) (Hypermatrix.unitSphereNonneg m V) x ∧
      ∀ a b : V, G.mapEquiv (Equiv.swap a b) = G → x a = x b := by
  obtain ⟨x, hx, hmax, hinv⟩ := exists_isMaxOn_lpRadius_invariant hk hkm (autSubgroup G) le_rfl
  exact ⟨x, hx, hmax, fun a b hab ↦ by
    simpa using hinv (Equiv.swap a b) (mem_autSubgroup.mpr hab) b⟩

end SpectralPrelims

/-! ### 2. Product-layer factorization, `betaCoeff` bounds, and kernel radii -/

section ProductLayerAndKernels

/-- Two-variable weighted `rpow` product bound via `Real.geom_mean_le_arith_mean2_weighted`. -/
private lemma rpow_weighted_prod_le {w₁ w₂ u c : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hc : 0 ≤ c) :
    u ^ (w₁ * c) * (1 - u) ^ (w₂ * c) ≤ w₁ ^ (w₁ * c) * w₂ ^ (w₂ * c) := by
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  rcases hw₁.eq_or_lt with rfl | hw₁_pos
  · have hw₂' : w₂ = 1 := by linarith
    subst hw₂'; simp only [zero_mul, Real.rpow_zero, one_mul, Real.one_rpow]
    exact Real.rpow_le_one h1u (by linarith) hc
  · rcases hw₂.eq_or_lt with rfl | hw₂_pos
    · have hw₁' : w₁ = 1 := by linarith
      subst hw₁'; simp only [one_mul, zero_mul, Real.rpow_zero, mul_one, Real.one_rpow]
      exact Real.rpow_le_one hu0 hu1 hc
    · have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
        (div_nonneg hu0 hw₁_pos.le) (div_nonneg h1u hw₂_pos.le) hw
      rw [show w₁ * (u / w₁) + w₂ * ((1 - u) / w₂) = 1 by
        rw [mul_div_cancel₀ _ hw₁_pos.ne', mul_div_cancel₀ _ hw₂_pos.ne']; ring] at hamgm
      have hpow := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg (div_nonneg hu0 hw₁_pos.le) _)
          (Real.rpow_nonneg (div_nonneg h1u hw₂_pos.le) _)) hamgm hc
      rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg (div_nonneg hu0 hw₁_pos.le) _)
        (Real.rpow_nonneg (div_nonneg h1u hw₂_pos.le) _),
        ← Real.rpow_mul (div_nonneg hu0 hw₁_pos.le), ← Real.rpow_mul (div_nonneg h1u hw₂_pos.le),
        Real.div_rpow hu0 hw₁_pos.le, Real.div_rpow h1u hw₂_pos.le] at hpow
      have hden : 0 < w₁ ^ (w₁ * c) * w₂ ^ (w₂ * c) :=
        mul_pos (Real.rpow_pos_of_pos hw₁_pos _) (Real.rpow_pos_of_pos hw₂_pos _)
      calc u ^ (w₁ * c) * (1 - u) ^ (w₂ * c)
          = (u ^ (w₁ * c) / w₁ ^ (w₁ * c) * ((1 - u) ^ (w₂ * c) / w₂ ^ (w₂ * c))) *
              (w₁ ^ (w₁ * c) * w₂ ^ (w₂ * c)) := by field_simp [hden.ne']
        _ ≤ 1 * (w₁ ^ (w₁ * c) * w₂ ^ (w₂ * c)) := mul_le_mul_of_nonneg_right hpow hden.le
        _ = w₁ ^ (w₁ * c) * w₂ ^ (w₂ * c) := one_mul _

/-- Maclaurin + power-mean bound for elementary symmetric sums in terms of `ℓ_k`-mass. -/
private lemma esymmSum_le_choose_mul_rpow_sum {V : Type*} (s : Finset V) (d : ℕ) {k : ℕ}
    (hk : 1 ≤ k) {x : V → ℝ} (hx : ∀ v ∈ s, 0 ≤ x v) : s.esymmSum d x ≤
      ((#s).choose d : ℝ) * (#s : ℝ) ^ (-((d : ℝ) / (k : ℝ))) *
        (∑ v ∈ s, x v ^ k) ^ ((d : ℝ) / (k : ℝ)) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [Finset.esymmSum_zero]
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    rcases lt_or_ge #s d with hlt | hds
    · rw [Finset.esymmSum_of_gt s hlt, Nat.choose_eq_zero_of_lt hlt]; simp
    · have hs_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hd1 hds)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hpm := Real.rpow_arith_mean_le_arith_mean_rpow s (fun _ ↦ 1 / (#s : ℝ)) x
        (fun _ _ ↦ by positivity)
        (by simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_one_div_cancel hs_pos.ne')
        hx (by exact_mod_cast hk : (1 : ℝ) ≤ (k : ℝ))
      rw [show (∑ v ∈ s, (1 / (#s : ℝ)) * x v) = (∑ v ∈ s, x v) / (#s : ℝ) by
            rw [← Finset.mul_sum, one_div_mul_eq_div],
          show (∑ v ∈ s, (1 / (#s : ℝ)) * x v ^ (k : ℝ)) = (∑ v ∈ s, x v ^ k) / (#s : ℝ) by
            rw [← Finset.mul_sum, one_div_mul_eq_div]; simp_rw [Real.rpow_natCast]] at hpm
      have havg_nn : 0 ≤ (∑ v ∈ s, x v) / (#s : ℝ) := div_nonneg (Finset.sum_nonneg hx) hs_pos.le
      have hstep := Real.rpow_le_rpow (Real.rpow_nonneg havg_nn _) hpm
        (div_nonneg (Nat.cast_nonneg d) hk_pos.le)
      rw [← Real.rpow_mul havg_nn, mul_div_assoc', mul_div_cancel_left₀ _ hk_pos.ne',
        Real.rpow_natCast, Real.div_rpow (Finset.sum_nonneg fun v hv ↦ pow_nonneg (hx v hv) k)
          hs_pos.le] at hstep
      exact (Finset.esymmSum_le_choose_mul_avg_pow s hd1 hds hx).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (by simpa [div_eq_mul_inv, Real.rpow_neg hs_pos.le, mul_comm] using hstep)
          (Nat.cast_nonneg _))

private lemma objVal_pureProductLayer_eq {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K : UniformHypergraph r V} {U : Finset V} (hrk : r ≤ k) (hKU : ∀ T ∈ K.edges, T ⊆ U)
    (x : V → ℝ) :
    objVal (pureProductLayer K U k) x = objVal K x * (Finset.univ \ U).esymmSum (k - r) x := by
  classical
  rw [objVal_def, objVal_def, Finset.esymmSum_def, Finset.sum_mul_sum, ← Finset.sum_product']
  symm; refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨T, D⟩ hp; rcases Finset.mem_product.mp hp with ⟨hT, hD⟩
    exact (mem_edges_pureProductLayer_iff_union hKU hrk).mpr ⟨T, hT, D, hD, rfl⟩
  · rintro ⟨T₁, D₁⟩ hp₁ ⟨T₂, D₂⟩ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hT₁, hD₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hT₂, hD₂⟩
    have hinter : ∀ {T D : Finset V}, T ⊆ U → D ⊆ Finset.univ \ U → (T ∪ D) ∩ U = T := by
      intro T D hT hD; ext v; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hv, hvU⟩ ↦ hv.elim id fun hvD ↦ ((Finset.mem_sdiff.mp (hD hvD)).2 hvU).elim,
        fun hv ↦ ⟨Or.inl hv, hT hv⟩⟩
    have hsdiff : ∀ {T D : Finset V}, T ⊆ U → D ⊆ Finset.univ \ U → (T ∪ D) \ U = D := by
      intro T D hT hD; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hv, hvU⟩ ↦ hv.elim (fun hvT ↦ (hvU (hT hvT)).elim) id,
        fun hv ↦ ⟨Or.inr hv, (Finset.mem_sdiff.mp (hD hv)).2⟩⟩
    exact Prod.ext
      (by have := congrArg (· ∩ U) heq; rwa [hinter (hKU T₁ hT₁) (Finset.mem_powersetCard.mp hD₁).1,
        hinter (hKU T₂ hT₂) (Finset.mem_powersetCard.mp hD₂).1] at this)
      (by have := congrArg (· \ U) heq; rwa [hsdiff (hKU T₁ hT₁) (Finset.mem_powersetCard.mp hD₁).1,
        hsdiff (hKU T₂ hT₂) (Finset.mem_powersetCard.mp hD₂).1] at this)
  · intro F hF; obtain ⟨T, hT, D, hD, rfl⟩ := (mem_edges_pureProductLayer_iff_union hKU hrk).mp hF
    exact ⟨(T, D), Finset.mem_product.mpr ⟨hT, hD⟩, rfl⟩
  · rintro ⟨T, D⟩ hp; rcases Finset.mem_product.mp hp with ⟨hT, hD⟩
    exact (Finset.prod_union (Finset.disjoint_left.mpr fun _ hvT hvD ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hD).1 hvD)).2 (hKU T hT hvT))).symm

private lemma objVal_ite_mul_rpow {r k : ℕ} {V : Type*} [DecidableEq V]
    {K : UniformHypergraph r V} {U : Finset V} (hk : 1 ≤ k) (hKU : ∀ T ∈ K.edges, T ⊆ U)
    {c d : ℝ} (hc : 0 ≤ c) (y : V → ℝ) :
    (∑ v ∈ U, (if v ∈ U then c ^ (1 / (k : ℝ)) * y v else d) ^ k = c * ∑ v ∈ U, y v ^ k) ∧
      objVal K (fun v ↦ if v ∈ U then c ^ (1 / (k : ℝ)) * y v else d) =
        c ^ ((r : ℝ) / (k : ℝ)) * objVal K y := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl (fun v hv ↦ by
      simp only [hv, ↓reduceIte, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc,
        one_div_mul_cancel hk_ne, Real.rpow_one] :
      ∀ v ∈ U, (if v ∈ U then c ^ (1 / (k : ℝ)) * y v else d) ^ k = c * y v ^ k), ← Finset.mul_sum]
  · rw [objVal_def, objVal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.prod_congr rfl (fun v hv ↦ by simp [hKU T hT hv] :
        ∀ v ∈ T, (if v ∈ U then c ^ (1 / (k : ℝ)) * y v else d) = c ^ (1 / (k : ℝ)) * y v),
      Finset.prod_mul_distrib, Finset.prod_const, K.edge_card T hT,
      ← Real.rpow_natCast, ← Real.rpow_mul hc, one_div_mul_eq_div]

private lemma objVal_eq_zero_of_subset {r : ℕ} {V : Type*} (hr : 1 ≤ r)
    {K : UniformHypergraph r V} {U : Finset V} (hKU : ∀ T ∈ K.edges, T ⊆ U)
    {x : V → ℝ} (hxU : ∀ v ∈ U, x v = 0) : objVal K x = 0 := by
  rw [objVal_def]; refine Finset.sum_eq_zero fun T hT ↦ ?_
  obtain ⟨i, hiT⟩ := Finset.card_pos.mp (by rw [K.edge_card T hT]; omega)
  exact Finset.prod_eq_zero hiT (hxU i (hKU T hT hiT))

/-- Product-layer spectral radius factorization (`lem:product`). -/
theorem lpRadius_pureProductLayer {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K : UniformHypergraph r V} {U : Finset V} (hr : 1 ≤ r) (hrk : r ≤ k)
    (hKU : ∀ T ∈ K.edges, T ⊆ U) : lpRadius k (pureProductLayer K U k) =
      (k.factorial : ℝ) / (r.factorial : ℝ) * lpRadius k K *
        ((r : ℝ) / (k : ℝ)) ^ ((r : ℝ) / (k : ℝ)) *
        (((k - r : ℕ) : ℝ) / (k : ℝ)) ^ (((k - r : ℕ) : ℝ) / (k : ℝ)) *
        (((Fintype.card V - #U).choose (k - r) : ℕ) : ℝ) *
        ((Fintype.card V - #U : ℕ) : ℝ) ^ (-(((k - r : ℕ) : ℝ) / (k : ℝ))) := by
  have hk : 1 ≤ k := hr.trans hrk; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'; have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hkfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hN_card : #(Finset.univ \ U) = Fintype.card V - #U := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rcases isEmpty_or_nonempty V with _ | _
  · rw [lpRadius_eq_zero_of_isEmpty, lpRadius_eq_zero_of_isEmpty]; simp
  · rcases eq_or_ne K.edges ∅ with hKemp | _
    · rw [UniformHypergraph.ext (by
          rw [UniformHypergraph.edges_empty, Finset.eq_empty_iff_forall_notMem]
          intro F hF; obtain ⟨_, hFU⟩ := mem_edges_pureProductLayer.mp hF; simp [hKemp] at hFU :
          (pureProductLayer K U k).edges = (UniformHypergraph.empty k V).edges),
        UniformHypergraph.ext (hKemp.trans UniformHypergraph.edges_empty.symm),
        lpRadius_empty hk, lpRadius_empty hk]; simp
    · by_cases hNd : Fintype.card V - #U < k - r
      · rw [UniformHypergraph.ext (by
            rw [UniformHypergraph.edges_empty, Finset.eq_empty_iff_forall_notMem]
            intro F hF; obtain ⟨_, _, D, hD, _⟩ :=
              (mem_edges_pureProductLayer_iff_union hKU hrk).mp hF
            have hcard := Finset.card_le_card (Finset.mem_powersetCard.mp hD).1
            rw [(Finset.mem_powersetCard.mp hD).2, hN_card] at hcard; omega :
            (pureProductLayer K U k).edges = (UniformHypergraph.empty k V).edges),
          lpRadius_empty hk, Nat.choose_eq_zero_of_lt hNd]; simp
      · have hNd' : k - r ≤ Fintype.card V - #U := not_lt.mp hNd
        let N : ℕ := Fintype.card V - #U; let d : ℕ := k - r
        let rhs : ℝ := (k.factorial : ℝ) / (r.factorial : ℝ) * lpRadius k K *
          ((r : ℝ) / (k : ℝ)) ^ ((r : ℝ) / (k : ℝ)) *
          ((d : ℝ) / (k : ℝ)) ^ ((d : ℝ) / (k : ℝ)) *
          ((N.choose d : ℕ) : ℝ) * (N : ℝ) ^ (-((d : ℝ) / (k : ℝ)))
        have hupper : lpRadius k (pureProductLayer K U k) ≤ rhs := by
          refine lpRadius_le_of_forall hk (pureProductLayer K U k) fun x hx ↦ ?_
          rw [objVal_pureProductLayer_eq hrk hKU x]; let u : ℝ := ∑ i ∈ U, x i ^ k
          have hu_nn : 0 ≤ u := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hx.1 i) k
          have hv_eq : ∑ j ∈ Finset.univ \ U, x j ^ k = 1 - u := by
            have := Finset.sum_sdiff (Finset.subset_univ U) (f := fun i : V ↦ x i ^ k)
            rw [hx.2] at this; linarith
          have hu_le : u ≤ 1 := by
            linarith [Finset.sum_nonneg (s := Finset.univ \ U) fun j _ ↦ pow_nonneg (hx.1 j) k]
          have hK_bound : objVal K x ≤
              (lpRadius k K / (r.factorial : ℝ)) * u ^ ((r : ℝ) / (k : ℝ)) := by
            rcases hu_nn.eq_or_lt with hu0 | hu_pos
            · have hxU0 : ∀ i ∈ U, x i = 0 := fun i hi ↦ (pow_eq_zero_iff (by omega : k ≠ 0)).mp
                ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
                  pow_nonneg (hx.1 j) k).mp hu0.symm i hi)
              rw [objVal_eq_zero_of_subset hr hKU hxU0]; positivity [lpRadius_nonneg (m := k) K]
            · obtain ⟨hyU, hy_obj⟩ := objVal_ite_mul_rpow hk hKU (inv_nonneg.mpr hu_nn) (d := 0) x
              let y : V → ℝ := fun i ↦ if i ∈ U then (u⁻¹) ^ (1 / (k : ℝ)) * x i else 0
              have hy_nn : ∀ i : V, 0 ≤ y i :=
                fun i ↦ by dsimp [y]; split_ifs <;> positivity [hx.1 i]
              have hy_sum : ∑ i : V, y i ^ k = 1 := by
                rw [← Finset.sum_sdiff (Finset.subset_univ U) (f := fun i : V ↦ y i ^ k),
                  Finset.sum_eq_zero fun i hi ↦ by
                    simp [y, (Finset.mem_sdiff.mp hi).2, zero_pow (by omega : k ≠ 0)],
                  zero_add, hyU]; exact inv_mul_cancel₀ hu_pos.ne'
              have hle_K := objVal_mul_factorial_le_lpRadius hk K ⟨hy_nn, hy_sum⟩
              rw [hy_obj, Real.inv_rpow hu_nn] at hle_K
              have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀' hrfact_pos).mpr hle_K)
                (Real.rpow_nonneg hu_nn ((r : ℝ) / (k : ℝ)))
              rwa [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hu_pos _).ne',
                one_mul, mul_comm (u ^ _)] at h1
          have hes_bound : (Finset.univ \ U).esymmSum d x ≤
              ((N.choose d : ℕ) : ℝ) * (N : ℝ) ^ (-((d : ℝ) / (k : ℝ))) *
                (1 - u) ^ ((d : ℝ) / (k : ℝ)) := by
            have h := esymmSum_le_choose_mul_rpow_sum (Finset.univ \ U) d hk (fun j _ ↦ hx.1 j)
            rwa [hN_card, hv_eq] at h
          have hw_sum : (r : ℝ) / (k : ℝ) + (d : ℝ) / (k : ℝ) = 1 := by
            have : (d : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk
            dsimp [d] at *; rw [this]; field_simp [hk_ne]; ring
          have hwt := rpow_weighted_prod_le (div_nonneg hr_pos.le hk_pos.le)
            (div_nonneg (Nat.cast_nonneg d) hk_pos.le) hw_sum hu_nn hu_le zero_le_one
          simp only [mul_one] at hwt
          have hm := mul_le_mul_of_nonneg_left (mul_le_mul hK_bound hes_bound
            (Finset.esymmSum_nonneg _ _ fun j _ ↦ hx.1 j)
            (mul_nonneg (div_nonneg (lpRadius_nonneg K) hrfact_pos.le)
              (Real.rpow_nonneg hu_nn _))) hkfact_pos.le
          have hc_nn : 0 ≤ (k.factorial : ℝ) / (r.factorial : ℝ) * lpRadius k K *
              ((N.choose d : ℕ) : ℝ) * (N : ℝ) ^ (-((d : ℝ) / (k : ℝ))) := by
            have := lpRadius_nonneg (m := k) K; positivity
          have hfac : (k.factorial : ℝ) * (objVal K x * (Finset.univ \ U).esymmSum d x) ≤
              ((k.factorial : ℝ) / (r.factorial : ℝ) * lpRadius k K *
                ((N.choose d : ℕ) : ℝ) * (N : ℝ) ^ (-((d : ℝ) / (k : ℝ)))) *
                (u ^ ((r : ℝ) / (k : ℝ)) * (1 - u) ^ ((d : ℝ) / (k : ℝ))) := by
            linarith [show (k.factorial : ℝ) *
                (((lpRadius k K / (r.factorial : ℝ)) * u ^ ((r : ℝ) / (k : ℝ))) *
                  (((N.choose d : ℕ) : ℝ) * (N : ℝ) ^ (-((d : ℝ) / (k : ℝ))) *
                    (1 - u) ^ ((d : ℝ) / (k : ℝ)))) =
                ((k.factorial : ℝ) / (r.factorial : ℝ) * lpRadius k K *
                  ((N.choose d : ℕ) : ℝ) * (N : ℝ) ^ (-((d : ℝ) / (k : ℝ)))) *
                  (u ^ ((r : ℝ) / (k : ℝ)) * (1 - u) ^ ((d : ℝ) / (k : ℝ))) by ring]
          exact (hfac.trans (mul_le_mul_of_nonneg_left hwt hc_nn)).trans_eq (by dsimp [rhs]; ring)
        have hlower : rhs ≤ lpRadius k (pureProductLayer K U k) := by
          obtain ⟨y₀, hy₀_sph, _, hy₀_eq⟩ := exists_isMaxOn_lpRadius_eq hk K
          let s : ℝ := ∑ i ∈ U, y₀ i ^ k
          have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hy₀_sph.1 i) k
          have hs_le : s ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
            fun i _ _ ↦ pow_nonneg (hy₀_sph.1 i) k).trans_eq hy₀_sph.2
          rcases hs_nn.eq_or_lt with hs0 | hs_pos
          · have hyU0 : ∀ i ∈ U, y₀ i = 0 := fun i hi ↦ (pow_eq_zero_iff (by omega : k ≠ 0)).mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
                pow_nonneg (hy₀_sph.1 j) k).mp hs0.symm i hi)
            dsimp [rhs]; rw [← hy₀_eq, objVal_eq_zero_of_subset hr hKU hyU0, mul_zero]
            simp [lpRadius_nonneg]
          · rcases eq_or_ne d 0 with hd0 | hd_ne
            · obtain rfl : r = k := by omega
              dsimp [rhs]; rw [UniformHypergraph.ext (by
                ext F; rw [mem_edges_pureProductLayer]; refine ⟨?_, ?_⟩
                · rintro ⟨hFc, hFU⟩
                  rwa [Finset.eq_of_subset_of_card_le Finset.inter_subset_left
                    (by rw [K.edge_card _ hFU, hFc])] at hFU
                · intro hF; exact ⟨K.edge_card F hF, by rwa [Finset.inter_eq_left.mpr (hKU F hF)]⟩ :
                (pureProductLayer K U r).edges = K.edges), hd0]
              simp [div_self hk_ne, div_self hkfact_pos.ne']
            · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
              have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hd_pos hNd')
              let α : ℝ := ((r : ℝ) / (k : ℝ)) / s; let β : ℝ := ((d : ℝ) / (k : ℝ)) / (N : ℝ)
              have hα_pos : 0 < α := div_pos (div_pos hr_pos hk_pos) hs_pos
              have hβ_pos : 0 < β := div_pos (div_pos (Nat.cast_pos.mpr hd_pos) hk_pos) hN_pos
              obtain ⟨hxU, hx_obj⟩ :=
                objVal_ite_mul_rpow hk hKU hα_pos.le (d := β ^ (1 / (k : ℝ))) y₀
              let x : V → ℝ := fun i ↦
                if i ∈ U then α ^ (1 / (k : ℝ)) * y₀ i else β ^ (1 / (k : ℝ))
              have hx_sum : ∑ i : V, x i ^ k = 1 := by
                rw [← Finset.sum_sdiff (Finset.subset_univ U) (f := fun i : V ↦ x i ^ k),
                  Finset.sum_congr rfl (fun i hi ↦ by
                    simp only [x, (Finset.mem_sdiff.mp hi).2, ↓reduceIte, ← Real.rpow_natCast,
                      ← Real.rpow_mul hβ_pos.le, one_div_mul_cancel hk_ne, Real.rpow_one] :
                    ∀ i ∈ Finset.univ \ U, x i ^ k = β),
                  Finset.sum_const, hN_card, nsmul_eq_mul, mul_div_cancel₀ _ hN_pos.ne', hxU,
                  show α * s = (r : ℝ) / (k : ℝ) by dsimp [α]; exact div_mul_cancel₀ _ hs_pos.ne',
                  Nat.cast_sub hrk]; field_simp [hk_ne]; ring
              have hx_K : ((r : ℝ) / (k : ℝ)) ^ ((r : ℝ) / (k : ℝ)) * objVal K y₀ ≤ objVal K x := by
                rw [hx_obj]; exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (div_nonneg hr_pos.le hk_pos.le)
                    (le_div_self (div_nonneg hr_pos.le hk_pos.le) hs_pos hs_le)
                    (div_nonneg hr_pos.le hk_pos.le)) (objVal_nonneg K hy₀_sph.1)
              have hx_es : (Finset.univ \ U).esymmSum d x =
                  ((N.choose d : ℕ) : ℝ) * ((d : ℝ) / (k : ℝ)) ^ ((d : ℝ) / (k : ℝ)) *
                    (N : ℝ) ^ (-((d : ℝ) / (k : ℝ))) := by
                rw [Finset.esymmSum_congr (Finset.univ \ U) d (y := fun _ ↦ β ^ (1 / (k : ℝ)))
                  (fun i hi ↦ by simp [x, (Finset.mem_sdiff.mp hi).2]),
                  Finset.esymmSum_const, hN_card, ← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le,
                  one_div_mul_eq_div,
                  Real.div_rpow (div_nonneg (Nat.cast_nonneg d) hk_pos.le) hN_pos.le,
                  div_eq_mul_inv, Real.rpow_neg hN_pos.le]; ring
              refine (show rhs ≤ (k.factorial : ℝ) * objVal (pureProductLayer K U k) x by
                rw [objVal_pureProductLayer_eq hrk hKU x, hx_es,
                  show rhs = (k.factorial : ℝ) *
                    ((((r : ℝ) / (k : ℝ)) ^ ((r : ℝ) / (k : ℝ)) * objVal K y₀) *
                      (((N.choose d : ℕ) : ℝ) * ((d : ℝ) / (k : ℝ)) ^ ((d : ℝ) / (k : ℝ)) *
                        (N : ℝ) ^ (-((d : ℝ) / (k : ℝ))))) by
                    dsimp [rhs]; rw [← hy₀_eq]; field_simp [hrfact_pos.ne']]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx_K (by positivity))
                  hkfact_pos.le).trans
                (objVal_mul_factorial_le_lpRadius hk (pureProductLayer K U k)
                  ⟨fun i ↦ by dsimp [x]; split_ifs <;> positivity [hy₀_sph.1 i], hx_sum⟩)
        exact le_antisymm hupper hlower

/-- Rewriting `lpRadius_pureProductLayer` in terms of `constP` and `betaCoeff`. -/
theorem lpRadius_pureProductLayer_eq_constP {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K : UniformHypergraph r V} {U : Finset V} (hr : 1 ≤ r) (hrk : r ≤ k)
    (hKU : ∀ T ∈ K.edges, T ⊆ U) : lpRadius k (pureProductLayer K U k) =
      constP (k - r) k * (lpRadius k K / (r.factorial : ℝ)) *
        (r : ℝ) ^ ((r : ℝ) / (k : ℝ)) * betaCoeff (k - r) k (Fintype.card V - #U) := by
  rw [lpRadius_pureProductLayer hr hrk hKU, constP_def, betaCoeff_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hr.trans hrk)
  have hdfact_ne : (((k - r).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Real.div_rpow (Nat.cast_nonneg r) hk_pos.le,
    Real.div_rpow (Nat.cast_nonneg (k - r)) hk_pos.le,
    div_eq_mul_inv ((r : ℝ) ^ _), div_eq_mul_inv (((k - r : ℕ) : ℝ) ^ _),
    ← Real.rpow_neg hk_pos.le (y := (r : ℝ) / (k : ℝ)),
    ← Real.rpow_neg hk_pos.le (y := ((k - r : ℕ) : ℝ) / (k : ℝ))]
  calc _ = ((k.factorial : ℝ) / (r.factorial : ℝ) * lpRadius k K * (r : ℝ) ^ ((r : ℝ) / (k : ℝ)) *
          ((k - r : ℕ) : ℝ) ^ (((k - r : ℕ) : ℝ) / (k : ℝ)) *
          (((Fintype.card V - #U).choose (k - r) : ℕ) : ℝ) *
          ((Fintype.card V - #U : ℕ) : ℝ) ^ (-(((k - r : ℕ) : ℝ) / (k : ℝ)))) *
          ((k : ℝ) ^ (-((r : ℝ) / (k : ℝ))) *
            (k : ℝ) ^ (-(((k - r : ℕ) : ℝ) / (k : ℝ)))) := by ring
    _ = _ := by
        rw [← Real.rpow_add hk_pos, Nat.cast_sub hrk,
          show -((r : ℝ) / (k : ℝ)) + -(((k : ℝ) - (r : ℝ)) / (k : ℝ)) = -1 by
            field_simp [hk_pos.ne']; ring, Real.rpow_neg_one]; field_simp [hdfact_ne]

/-- Simple upper bound on `betaCoeff` (`eq:beta-upper`):
`betaCoeff d k N ≤ N ^ (d * θ)` (`1 ≤ k`). -/
theorem betaCoeff_le {d k N : ℕ} (hk : 1 ≤ k) :
    betaCoeff d k N ≤ (N : ℝ) ^ ((d : ℝ) * thetaVal k) := by
  rw [betaCoeff_def]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rcases lt_or_ge N d with hNd | hNd
    · rw [Nat.choose_eq_zero_of_lt hNd]; simp only [CharP.cast_eq_zero, mul_zero, zero_mul]
      exact Real.rpow_nonneg (Nat.cast_nonneg N) _
    · have hN_pos : (0 : ℝ) < (N : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero hd0) hNd)
      have hdesc : (d.factorial : ℝ) * (N.choose d : ℝ) ≤ (N : ℝ) ^ (d : ℝ) := by
        simpa [Real.rpow_natCast] using (by
          exact_mod_cast (by rw [← Nat.descFactorial_eq_factorial_mul_choose]
                             exact Nat.descFactorial_le_pow N d :
            d.factorial * N.choose d ≤ N ^ d) :
          (d.factorial : ℝ) * (N.choose d : ℝ) ≤ (N : ℝ) ^ d)
      calc ((d.factorial : ℝ) * (N.choose d : ℝ)) * (N : ℝ) ^ (-((d : ℝ) / (k : ℝ)))
          ≤ (N : ℝ) ^ (d : ℝ) * (N : ℝ) ^ (-((d : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hdesc (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ ((d : ℝ) + -((d : ℝ) / (k : ℝ))) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ ((d : ℝ) * thetaVal k) := by
            rw [thetaVal_def]; congr 1
            field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]; ring

/-- Monotonic upper bound `betaCoeff d k N ≤ n ^ (d * θ)` for `N ≤ n`. -/
theorem betaCoeff_le_pow {d k N n : ℕ} (hk : 1 ≤ k) (hNn : N ≤ n) :
    betaCoeff d k N ≤ (n : ℝ) ^ ((d : ℝ) * thetaVal k) :=
  (betaCoeff_le hk).trans (Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hNn)
    (mul_nonneg (Nat.cast_nonneg d) (thetaVal_nonneg hk)))

private lemma descFactorial_eq_prod_range (N d : ℕ) :
    N.descFactorial d = ∏ j ∈ Finset.range d, (N - j) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih, mul_comm]

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := (hf a (Finset.mem_insert_self a s)).1
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).1
    exact (show 1 - (f a + ∑ i ∈ s, f i) ≤ (1 - f a) * (1 - ∑ i ∈ s, f i) by
      nlinarith [mul_nonneg ha0 hsum_nn]).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (sub_nonneg.mpr (hf a (Finset.mem_insert_self a s)).2))

private lemma one_sub_mul_le_one_sub_rpow_of_le_half {α x : ℝ} (hα : 0 ≤ α) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / 2) : 1 - 2 * α * x ≤ (1 - x) ^ α := by
  have h1x_pos : 0 < 1 - x := by linarith
  by_cases h1 : 1 ≤ α
  · have hα_pos : 0 < α := by linarith
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / α)
      (sub_nonneg.mpr ((div_le_one hα_pos).mpr h1)) (Real.rpow_nonneg h1x_pos.le α) zero_le_one
      (by ring)
    rw [← Real.rpow_mul h1x_pos.le, mul_one_div_cancel hα_pos.ne', Real.rpow_one,
      Real.one_rpow, mul_one, mul_one] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm hα_pos.le
    rw [show α * ((1 / α) * (1 - x) ^ α + (1 - 1 / α)) = (1 - x) ^ α + α - 1 by
      field_simp [hα_pos.ne']; ring] at hmul
    nlinarith [mul_nonneg hα hx0]
  · push Not at h1
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hα (by linarith : 0 ≤ 1 - α)
      (by linarith : 0 ≤ 1 + 2 * x) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one] at hamgm
    have hinv_rpow : ((1 - x) ^ α)⁻¹ ≤ 1 + 2 * α * x := by
      calc ((1 - x) ^ α)⁻¹ = ((1 - x)⁻¹) ^ α := (Real.inv_rpow h1x_pos.le α).symm
        _ ≤ (1 + 2 * x) ^ α := Real.rpow_le_rpow (inv_nonneg.mpr h1x_pos.le)
            ((inv_le_iff_one_le_mul₀ h1x_pos).mpr (by nlinarith)) hα
        _ ≤ 1 + 2 * α * x := by linarith
    have hprod_pos : 0 < 1 + 2 * α * x := by positivity
    have hsq : (1 - 2 * α * x) * (1 + 2 * α * x) ≤ 1 := by nlinarith [sq_nonneg (2 * α * x)]
    exact (by simpa [one_div] using (le_div_iff₀ hprod_pos).mpr hsq :
      1 - 2 * α * x ≤ (1 + 2 * α * x)⁻¹).trans
      ((inv_le_comm₀ hprod_pos (Real.rpow_pos_of_pos h1x_pos α)).mpr hinv_rpow)

/-- Lower bound on `betaCoeff (n - u)` (`lem:beta-lower`). -/
theorem betaCoeff_lower {d k u n : ℕ} (hk : 1 ≤ k) (hu : 2 * u ≤ n) (hud : u + d ≤ n) :
    (n : ℝ) ^ ((d : ℝ) * thetaVal k) * (1 - luBound d k u / (n : ℝ)) ≤ betaCoeff d k (n - u) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [betaCoeff_def, luBound_def]
  · rcases eq_or_ne n 0 with rfl | hn0
    · omega
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      by_cases hL : (n : ℝ) ≤ luBound d k u
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hn_pos.le _)
          (sub_nonpos.mpr ((one_le_div hn_pos).mpr hL))).trans (betaCoeff_nonneg d k (n - u))
      · push Not at hL
        let N : ℕ := n - u; have hNd : d ≤ N := by omega
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hd_pos hNd)
        have hbeta_eq : betaCoeff d k N =
            (N : ℝ) ^ ((d : ℝ) * thetaVal k) * ∏ j ∈ Finset.range d, (1 - (j : ℝ) / (N : ℝ)) := by
          rw [betaCoeff_def]
          have hdesc : ((d.factorial * N.choose d : ℕ) : ℝ) =
              (N : ℝ) ^ (d : ℝ) * ∏ j ∈ Finset.range d, (1 - (j : ℝ) / (N : ℝ)) := by
            rw [← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range,
              Nat.cast_prod, Finset.prod_congr rfl fun j hj ↦ (by
                rw [Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hNd)]; field_simp [hN_pos.ne'] :
                ((N - j : ℕ) : ℝ) = (N : ℝ) * (1 - (j : ℝ) / (N : ℝ))),
              Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Real.rpow_natCast]
          have hpow : (N : ℝ) ^ (d : ℝ) * (N : ℝ) ^ (-((d : ℝ) / (k : ℝ))) =
              (N : ℝ) ^ ((d : ℝ) * thetaVal k) := by
            rw [← Real.rpow_add hN_pos, thetaVal_def]; congr 1
            field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]; ring
          rw [show (d.factorial : ℝ) * (N.choose d : ℝ) = ((d.factorial * N.choose d : ℕ) : ℝ) by
            push_cast; ring, hdesc, mul_right_comm, hpow]
        have h1u : 0 ≤ 1 - (u : ℝ) / (n : ℝ) :=
          sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : u ≤ n)))
        have hN_pow : (N : ℝ) ^ ((d : ℝ) * thetaVal k) = (n : ℝ) ^ ((d : ℝ) * thetaVal k) *
              (1 - (u : ℝ) / (n : ℝ)) ^ ((d : ℝ) * thetaVal k) := by
          rw [show (N : ℝ) = (n : ℝ) * (1 - (u : ℝ) / (n : ℝ)) by
            rw [Nat.cast_sub (by omega : u ≤ n)]; field_simp [hn_pos.ne'],
            Real.mul_rpow hn_pos.le h1u]
        have hpow_lower : 1 - 2 * (d : ℝ) * thetaVal k * (u : ℝ) / (n : ℝ) ≤
            (1 - (u : ℝ) / (n : ℝ)) ^ ((d : ℝ) * thetaVal k) := by
          have h := one_sub_mul_le_one_sub_rpow_of_le_half (x := (u : ℝ) / (n : ℝ))
            (mul_nonneg (Nat.cast_nonneg d) (thetaVal_nonneg hk)) (by positivity)
            ((div_le_div_iff₀ hn_pos (by positivity : (0 : ℝ) < 2)).mpr (by
              have hu2 : 2 * (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hu
              linarith [mul_comm (u : ℝ) 2]))
          linarith [show 2 * ((d : ℝ) * thetaVal k) * ((u : ℝ) / (n : ℝ)) =
            2 * (d : ℝ) * thetaVal k * (u : ℝ) / (n : ℝ) by ring]
        have hprod_lower : 1 - (d : ℝ) * ((d : ℝ) - 1) / (n : ℝ) ≤
            ∏ j ∈ Finset.range d, (1 - (j : ℝ) / (N : ℝ)) := by
          have hweier := one_sub_sum_le_prod_one_sub (Finset.range d)
            (fun j ↦ (j : ℝ) / (N : ℝ)) fun j hj ↦ ⟨by positivity,
              (div_le_one hN_pos).mpr (by exact_mod_cast (Finset.mem_range.mp hj).le.trans hNd)⟩
          have hsum_real : ∀ m : ℕ, ∑ j ∈ Finset.range m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 :=
            fun m ↦ by induction m with
              | zero => simp
              | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
          rw [← Finset.sum_div, hsum_real d, div_div] at hweier
          linarith [div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg d)
              (sub_nonneg.mpr (by exact_mod_cast hd_pos : (1 : ℝ) ≤ (d : ℝ))) :
              0 ≤ (d : ℝ) * ((d : ℝ) - 1)) hn_pos
            (by exact_mod_cast (by omega : n ≤ 2 * N) : (n : ℝ) ≤ 2 * (N : ℝ))]
        have h2_nn : 0 ≤ 1 - (d : ℝ) * ((d : ℝ) - 1) / (n : ℝ) := sub_nonneg.mpr
          ((div_le_one hn_pos).mpr (by
            have h0 : 0 ≤ 2 * (d : ℝ) * thetaVal k * (u : ℝ) := by positivity [thetaVal_nonneg hk]
            rw [luBound_def] at hL; linarith))
        have hprod_comb : 1 - luBound d k u / (n : ℝ) ≤
            (1 - 2 * (d : ℝ) * thetaVal k * (u : ℝ) / (n : ℝ)) *
              (1 - (d : ℝ) * ((d : ℝ) - 1) / (n : ℝ)) := by
          have hxy : 0 ≤ (2 * (d : ℝ) * thetaVal k * (u : ℝ) / (n : ℝ)) *
              ((d : ℝ) * ((d : ℝ) - 1) / (n : ℝ)) := by
            positivity [thetaVal_nonneg hk,
              (sub_nonneg.mpr (by exact_mod_cast hd_pos : (1 : ℝ) ≤ (d : ℝ)))]
          rw [luBound_def, add_div]; nlinarith
        rw [hbeta_eq, hN_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left
          (hprod_comb.trans (mul_le_mul hpow_lower hprod_lower h2_nn (Real.rpow_nonneg h1u _)))
          (Real.rpow_nonneg hn_pos.le _)

private lemma finset_map_swap_eq {V : Type*} [DecidableEq V] {S : Finset V} {u v : V}
    (h : u ∈ S ↔ v ∈ S) : S.map (Equiv.swap u v).toEmbedding = S := by
  ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  have hmem : ∀ w, Equiv.swap u v w ∈ S ↔ w ∈ S := fun w ↦ by
    rcases eq_or_ne w u with rfl | hwu
    · simpa using h.symm
    · rcases eq_or_ne w v with rfl | hwv
      · simpa using h
      · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv]
  exact ⟨fun ⟨w, hw, hweq⟩ ↦ hweq ▸ (hmem w).mpr hw,
    fun hz ↦ ⟨Equiv.swap u v z, (hmem z).mpr hz, by simp⟩⟩

private lemma finset_map_swap_invol {V : Type*} [DecidableEq V] (u v : V) (F : Finset V) :
    (F.map (Equiv.swap u v).toEmbedding).map (Equiv.swap u v).toEmbedding = F := by
  ext w; simp

private lemma mapEquiv_swap_eq_of_edges_iff {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (u v : V)
    (h : ∀ F : Finset V, F.map (Equiv.swap u v).toEmbedding ∈ H.edges ↔ F ∈ H.edges) :
    H.mapEquiv (Equiv.swap u v) = H := by
  apply UniformHypergraph.ext; ext F
  rw [UniformHypergraph.mem_mapEquiv_edges_iff, Equiv.symm_swap]
  refine ⟨fun hm ↦ ?_, fun hm ↦ (h _).mp (by rwa [finset_map_swap_invol])⟩
  have h1 := (h _).mpr hm; rwa [finset_map_swap_invol] at h1

private lemma finset_map_swap_subset_iff {V : Type*} [DecidableEq V] {F S : Finset V} {u v : V}
    (h : u ∈ S ↔ v ∈ S) : F.map (Equiv.swap u v).toEmbedding ⊆ S ↔ F ⊆ S := by
  have hS := finset_map_swap_eq h
  refine ⟨fun hs z hz ↦ ?_, fun hs z hz ↦ ?_⟩
  · have hmem : Equiv.swap u v z ∈ S := hs (Finset.mem_map_of_mem _ hz)
    rw [← hS] at hmem; obtain ⟨w, hw, hwz⟩ := Finset.mem_map.mp hmem
    exact (Equiv.swap u v).injective hwz ▸ hw
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    have := Finset.mem_map_of_mem (Equiv.swap u v).toEmbedding (hs hw); rwa [hS] at this

private lemma exists_const_of_pairwise_eq {V : Type*} (S : Finset V) (x : V → ℝ)
    (hx : ∀ u ∈ S, ∀ v ∈ S, x u = x v) (hnn : ∀ v, 0 ≤ x v) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ u ∈ S, x u = a := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨0, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · exact ⟨x u₀, hnn u₀, fun u hu ↦ hx u hu u₀ hu₀⟩

private lemma sum_pow_add_sum_pow_le_one {k : ℕ} {V : Type*} [Fintype V]
    {A B : Finset V} (hAB : Disjoint A B) {x : V → ℝ} (hx : x ∈ Hypermatrix.unitSphereNonneg k V)
    {a b : ℝ} (ha : ∀ v ∈ A, x v = a) (hb : ∀ v ∈ B, x v = b) :
    (#A : ℝ) * a ^ k + (#B : ℝ) * b ^ k ≤ 1 := by
  classical
  rw [show (#A : ℝ) * a ^ k = ∑ v ∈ A, x v ^ k by
      rw [Finset.sum_congr rfl fun v hv ↦ congrArg (· ^ k) (ha v hv),
        Finset.sum_const, nsmul_eq_mul],
    show (#B : ℝ) * b ^ k = ∑ v ∈ B, x v ^ k by
      rw [Finset.sum_congr rfl fun v hv ↦ congrArg (· ^ k) (hb v hv),
        Finset.sum_const, nsmul_eq_mul],
    ← Finset.sum_union hAB]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun v _ _ ↦ pow_nonneg (hx.1 v) k).trans_eq hx.2

private lemma twoBlock_pow_mul_le {k p q : ℕ} {m₁ m₂ a b : ℝ} (hk : 1 ≤ k) (hpq : 1 ≤ p + q)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hp : p ≠ 0 → 0 < m₁) (hq : q ≠ 0 → 0 < m₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : m₁ * a ^ k + m₂ * b ^ k ≤ 1) : a ^ p * b ^ q ≤
      m₁ ^ (-((p : ℝ) / (k : ℝ))) * m₂ ^ (-((q : ℝ) / (k : ℝ))) *
        ((p : ℝ) / ((p + q : ℕ) : ℝ)) ^ ((p : ℝ) / (k : ℝ)) *
        ((q : ℝ) / ((p + q : ℕ) : ℝ)) ^ ((q : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_pos : (0 : ℝ) < ((p + q : ℕ) : ℝ) := Nat.cast_pos.mpr hpq
  by_cases hp0 : p = 0
  · subst hp0; have hq0 : q ≠ 0 := by omega
    have hpow := Real.rpow_le_rpow (pow_nonneg hb k)
      (((le_div_iff₀' (hq hq0)).mpr (by linarith [mul_nonneg hm₁ (pow_nonneg ha k)])).trans_eq
        (one_div m₂)) (div_nonneg (Nat.cast_nonneg q) hk_pos.le)
    rw [← Real.rpow_natCast b k, ← Real.rpow_mul hb, mul_div_cancel₀ _ hk_pos.ne',
      Real.rpow_natCast, ← Real.rpow_neg_one m₂, ← Real.rpow_mul hm₂, neg_one_mul] at hpow
    simpa [Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, zero_add,
      div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hq0), Real.one_rpow] using hpow
  · by_cases hq0 : q = 0
    · subst hq0
      have hpow := Real.rpow_le_rpow (pow_nonneg ha k)
        (((le_div_iff₀' (hp hp0)).mpr (by linarith [mul_nonneg hm₂ (pow_nonneg hb k)])).trans_eq
          (one_div m₁)) (div_nonneg (Nat.cast_nonneg p) hk_pos.le)
      rw [← Real.rpow_natCast a k, ← Real.rpow_mul ha, mul_div_cancel₀ _ hk_pos.ne',
        Real.rpow_natCast, ← Real.rpow_neg_one m₁, ← Real.rpow_mul hm₁, neg_one_mul] at hpow
      simpa [Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, add_zero,
        div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hp0), Real.one_rpow] using hpow
    · let u : ℝ := m₁ * a ^ k
      have hu : 0 ≤ u := mul_nonneg hm₁ (pow_nonneg ha k)
      have hu1 : u ≤ 1 := by linarith [mul_nonneg hm₂ (pow_nonneg hb k)]
      have hap : a ^ p = m₁ ^ (-((p : ℝ) / (k : ℝ))) * u ^ ((p : ℝ) / (k : ℝ)) := by
        rw [← Real.rpow_natCast a p, show a = (u / m₁) ^ (1 / (k : ℝ)) by
          rw [show u / m₁ = a ^ k by dsimp [u]; field_simp [(hp hp0).ne'],
            ← Real.rpow_natCast a k, ← Real.rpow_mul ha, mul_one_div_cancel hk_pos.ne',
            Real.rpow_one],
          ← Real.rpow_mul (div_nonneg hu hm₁), one_div_mul_eq_div, Real.div_rpow hu hm₁,
          div_eq_mul_inv, Real.rpow_neg hm₁, mul_comm]
      have hbq : b ^ q ≤ m₂ ^ (-((q : ℝ) / (k : ℝ))) * (1 - u) ^ ((q : ℝ) / (k : ℝ)) := by
        have hpow := Real.rpow_le_rpow (pow_nonneg hb k)
          ((le_div_iff₀ (hq hq0)).mpr (by change b ^ k * m₂ ≤ 1 - m₁ * a ^ k; linarith))
          (div_nonneg (Nat.cast_nonneg q) hk_pos.le)
        rwa [← Real.rpow_natCast b k, ← Real.rpow_mul hb, mul_div_cancel₀ _ hk_pos.ne',
          Real.rpow_natCast, Real.div_rpow (sub_nonneg.mpr hu1) hm₂,
          div_eq_mul_inv, ← Real.rpow_neg hm₂, mul_comm] at hpow
      have hwt := rpow_weighted_prod_le (div_nonneg (Nat.cast_nonneg p) hr_pos.le)
        (div_nonneg (Nat.cast_nonneg q) hr_pos.le)
        (by push_cast; field_simp [hr_pos.ne']) hu hu1 (div_nonneg hr_pos.le hk_pos.le)
      rw [show (p : ℝ) / ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) / (k : ℝ)) = (p : ℝ) / (k : ℝ) by
          field_simp [hr_pos.ne', hk_pos.ne'],
        show (q : ℝ) / ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) / (k : ℝ)) = (q : ℝ) / (k : ℝ) by
          field_simp [hr_pos.ne', hk_pos.ne']] at hwt
      calc a ^ p * b ^ q ≤ (m₁ ^ (-((p : ℝ) / (k : ℝ))) * m₂ ^ (-((q : ℝ) / (k : ℝ)))) *
            (u ^ ((p : ℝ) / (k : ℝ)) * (1 - u) ^ ((q : ℝ) / (k : ℝ))) := by
            nlinarith [mul_le_mul hap.le hbq (pow_nonneg hb q) (by positivity)]
        _ ≤ _ := (mul_le_mul_of_nonneg_left hwt
            (mul_nonneg (Real.rpow_nonneg hm₁ _) (Real.rpow_nonneg hm₂ _))).trans_eq (by ring)

private lemma twoBlock_vec_exists {k p q m₁ m₂ : ℕ} {V : Type*} [Fintype V]
    {A B : Finset V} (hk : 1 ≤ k) (hpq : 1 ≤ p + q) (hAB : Disjoint A B)
    (hA : #A = m₁) (hB : #B = m₂) (hp : p ≠ 0 → 0 < m₁) (hq : q ≠ 0 → 0 < m₂) :
    ∃ (x : V → ℝ) (a b : ℝ), x ∈ Hypermatrix.unitSphereNonneg k V ∧
      (∀ v ∈ A, x v = a) ∧ (∀ v ∈ B, x v = b) ∧ a ^ p * b ^ q =
        (m₁ : ℝ) ^ (-((p : ℝ) / (k : ℝ))) * (m₂ : ℝ) ^ (-((q : ℝ) / (k : ℝ))) *
          ((p : ℝ) / ((p + q : ℕ) : ℝ)) ^ ((p : ℝ) / (k : ℝ)) *
          ((q : ℝ) / ((p + q : ℕ) : ℝ)) ^ ((q : ℝ) / (k : ℝ)) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_pos : (0 : ℝ) < ((p + q : ℕ) : ℝ) := Nat.cast_pos.mpr hpq
  let a : ℝ := ((p : ℝ) / (((p + q : ℕ) : ℝ) * (m₁ : ℝ))) ^ (1 / (k : ℝ))
  let b : ℝ := ((q : ℝ) / (((p + q : ℕ) : ℝ) * (m₂ : ℝ))) ^ (1 / (k : ℝ))
  let x : V → ℝ := fun v ↦ if v ∈ A then a else if v ∈ B then b else 0
  have hsum_blk : ∀ (S : Finset V) (c m : ℕ), #S = m → (c ≠ 0 → 0 < m) →
      (∀ v ∈ S, x v = ((c : ℝ) / (((p + q : ℕ) : ℝ) * (m : ℝ))) ^ (1 / (k : ℝ))) →
      ∑ v ∈ S, x v ^ k = (c : ℝ) / ((p + q : ℕ) : ℝ) := fun S c m hS hc hcon ↦ by
    rw [Finset.sum_congr rfl (fun v hv ↦ congrArg (· ^ k) (hcon v hv)), Finset.sum_const, hS,
      nsmul_eq_mul]
    rcases eq_or_ne c 0 with rfl | hc0
    · simp only [Nat.cast_zero, zero_div, Real.zero_rpow (one_div_ne_zero hk_pos.ne'),
        zero_pow (by omega : k ≠ 0), mul_zero]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk_pos.ne',
        Real.rpow_one]; field_simp [hr_pos.ne', (Nat.cast_pos.mpr (hc hc0) : (0 : ℝ) < m).ne']
  have hx_sum : ∑ v : V, x v ^ k = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B)) fun v _ hv ↦ by
        rw [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2, zero_pow (by omega : k ≠ 0)],
      Finset.sum_union hAB,
      hsum_blk A p m₁ hA hp (fun v hv ↦ by simp only [x, hv, ↓reduceIte]; rfl),
      hsum_blk B q m₂ hB hq (fun v hv ↦ by
        simp only [x, hv, Finset.disjoint_right.mp hAB hv, ↓reduceIte]; rfl),
      ← add_div, ← Nat.cast_add, div_self hr_pos.ne']
  have hrpow_blk : ∀ (c m : ℕ), (c ≠ 0 → 0 < m) →
      (((c : ℝ) / (((p + q : ℕ) : ℝ) * (m : ℝ))) ^ (1 / (k : ℝ))) ^ c =
        (m : ℝ) ^ (-((c : ℝ) / (k : ℝ))) *
          ((c : ℝ) / ((p + q : ℕ) : ℝ)) ^ ((c : ℝ) / (k : ℝ)) := fun c m hc ↦ by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hc hc0)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
        show (c : ℝ) / (((p + q : ℕ) : ℝ) * (m : ℝ)) =
          ((c : ℝ) / ((p + q : ℕ) : ℝ)) / (m : ℝ) by ring,
        Real.div_rpow (by positivity) hm_pos.le, div_eq_mul_inv, Real.rpow_neg hm_pos.le, mul_comm]
  refine ⟨x, a, b, ⟨fun v ↦ by dsimp [x]; split_ifs <;> positivity, hx_sum⟩,
    fun v hv ↦ by simp [x, hv], fun v hv ↦ by simp [x, hv, Finset.disjoint_right.mp hAB hv], ?_⟩
  dsimp [a, b]; rw [hrpow_blk p m₁ hp, hrpow_blk q m₂ hq]; ring

private lemma lpRadius_eq_of_twoBlock {r k p q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {A B : Finset V} (hr : 1 ≤ r) (hrk : r ≤ k)
    (hpq : 1 ≤ p + q) (hAB : Disjoint A B) (hp : p ≠ 0 → 0 < #A) (hq : q ≠ 0 → 0 < #B)
    {C : ℝ} (hC : 0 ≤ C)
    (hobj : ∀ (x : V → ℝ) (a b : ℝ), (∀ v ∈ A, x v = a) → (∀ v ∈ B, x v = b) →
      objVal H x = C * (a ^ p * b ^ q))
    (hswA : ∀ u ∈ A, ∀ v ∈ A, H.mapEquiv (Equiv.swap u v) = H)
    (hswB : ∀ u ∈ B, ∀ v ∈ B, H.mapEquiv (Equiv.swap u v) = H) :
    lpRadius k H = (r.factorial : ℝ) * (C *
      ((#A : ℝ) ^ (-((p : ℝ) / (k : ℝ))) * (#B : ℝ) ^ (-((q : ℝ) / (k : ℝ))) *
        ((p : ℝ) / ((p + q : ℕ) : ℝ)) ^ ((p : ℝ) / (k : ℝ)) *
        ((q : ℝ) / ((p + q : ℕ) : ℝ)) ^ ((q : ℝ) / (k : ℝ)))) := by
  have hk : 1 ≤ k := hr.trans hrk; have : Nonempty V := by
    rcases ne_or_eq p 0 with hp0 | rfl
    · obtain ⟨v, _⟩ := Finset.card_pos.mp (hp hp0); exact ⟨v⟩
    · obtain ⟨v, _⟩ := Finset.card_pos.mp (hq (by omega)); exact ⟨v⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx_sph, hmax, hswap⟩ := exists_isMaxOn_lpRadius_swap_eq H hr hrk
    obtain ⟨a, ha, hxA⟩ := exists_const_of_pairwise_eq A x
      (fun u hu v hv ↦ hswap u v (hswA u hu v hv)) hx_sph.1
    obtain ⟨b, hb, hxB⟩ := exists_const_of_pairwise_eq B x
      (fun u hu v hv ↦ hswap u v (hswB u hu v hv)) hx_sph.1
    have hpow := twoBlock_pow_mul_le hk hpq (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (fun hp0 ↦ Nat.cast_pos.mpr (hp hp0)) (fun hq0 ↦ Nat.cast_pos.mpr (hq hq0)) ha hb
      (sum_pow_add_sum_pow_le_one hAB hx_sph hxA hxB)
    have hlp : lpRadius k H ≤ (r.factorial : ℝ) * objVal H x :=
      lpRadius_le_of_forall hk H fun y hy ↦ mul_le_mul_of_nonneg_left (hmax hy) (Nat.cast_nonneg _)
    rw [hobj x a b hxA hxB] at hlp
    exact hlp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC)
      (Nat.cast_nonneg _))
  · obtain ⟨x, a, b, hx_sph, hxA, hxB, hab⟩ := twoBlock_vec_exists hk hpq hAB rfl rfl hp hq
    have hle := objVal_mul_factorial_le_lpRadius hk H hx_sph; rwa [hobj x a b hxA hxB, hab] at hle

/-- Spectral radius of the `r`-uniform `t`-star kernel `S_s^{(r)}` (`eq:kernel-star-radius`). -/
theorem lpRadius_rStar {t s r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : Finset V} (hX : #X = t) (hY : #Y = s) (hXY : Disjoint X Y) (hs : 1 ≤ s)
    (hr1 : 1 ≤ r) (hr : r = t + 1) (hrk : r ≤ k) : lpRadius k (rStar X Y r) =
      (r.factorial : ℝ) * (r : ℝ) ^ (-((r : ℝ) / (k : ℝ))) * (s : ℝ) ^ thetaVal k := by
  have hk : 1 ≤ k := hr1.trans hrk; have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hobj : ∀ (x : V → ℝ) (a b : ℝ), (∀ v ∈ X, x v = a) → (∀ v ∈ Y, x v = b) →
      objVal (rStar X Y r) x = (s : ℝ) * (a ^ t * b ^ 1) := fun x a b hxX hxY ↦ by
    rw [objVal_def, show ∑ E ∈ (rStar X Y r).edges, ∏ v ∈ E, x v = ∑ y ∈ Y, ∏ v ∈ insert y X, x v by
      exact (Finset.sum_bij (fun y _ ↦ insert y X)
        (fun y hy ↦ (mem_edges_rStar hX hXY hr).mpr ⟨y, hy, rfl⟩)
        (fun y₁ hy₁ y₂ _ heq ↦ (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self y₁ X)).elim id
          fun h ↦ ((Finset.disjoint_right.mp hXY hy₁) h).elim)
        (fun E hE ↦ by obtain ⟨y, hy, rfl⟩ := (mem_edges_rStar hX hXY hr).mp hE; exact ⟨y, hy, rfl⟩)
        fun _ _ ↦ rfl).symm]
    have hterm : ∀ y ∈ Y, ∏ v ∈ insert y X, x v = a ^ t * b ^ 1 := fun y hy ↦ by
      rw [Finset.prod_insert (Finset.disjoint_right.mp hXY hy),
        Finset.prod_congr rfl (fun v hv ↦ hxX v hv), Finset.prod_const, hX, hxY y hy, pow_one,
        mul_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hY, nsmul_eq_mul]
  have hswX : ∀ u ∈ X, ∀ v ∈ X, (rStar X Y r).mapEquiv (Equiv.swap u v) = rStar X Y r :=
    fun u hu v hv ↦ mapEquiv_swap_eq_of_edges_iff _ u v fun E ↦ by
      rw [mem_edges_rStar hX hXY hr, mem_edges_rStar hX hXY hr]
      have hX_map := finset_map_swap_eq (iff_of_true hu hv)
      have hsw_y : ∀ y ∈ Y, (insert y X).map (Equiv.swap u v).toEmbedding = insert y X :=
        fun y hy ↦ by
          rw [Finset.map_insert, Equiv.coe_toEmbedding, Equiv.swap_apply_of_ne_of_ne
            (fun (h : y = u) ↦ Finset.disjoint_right.mp hXY hy (h ▸ hu))
            (fun (h : y = v) ↦ Finset.disjoint_right.mp hXY hy (h ▸ hv)), hX_map]
      exact ⟨fun ⟨y, hy, hE⟩ ↦ ⟨y, hy, by rw [← finset_map_swap_invol u v E, hE, hsw_y y hy]⟩,
        fun ⟨y, hy, hE⟩ ↦ ⟨y, hy, by rw [hE, hsw_y y hy]⟩⟩
  have hswY : ∀ u ∈ Y, ∀ v ∈ Y, (rStar X Y r).mapEquiv (Equiv.swap u v) = rStar X Y r :=
    fun u hu v hv ↦ mapEquiv_swap_eq_of_edges_iff _ u v fun E ↦ by
      rw [mem_edges_rStar hX hXY hr, mem_edges_rStar hX hXY hr]
      have hX_map := finset_map_swap_eq (iff_of_false
        (fun h ↦ Finset.disjoint_left.mp hXY h hu) (fun h ↦ Finset.disjoint_left.mp hXY h hv))
      have hsw_y : ∀ y ∈ Y, Equiv.swap u v y ∈ Y := fun y hy ↦ by
        rcases eq_or_ne y u with rfl | hyu
        · simpa using hv
        · rcases eq_or_ne y v with rfl | hyv
          · simpa using hu
          · simp [Equiv.swap_apply_of_ne_of_ne hyu hyv, hy]
      exact ⟨fun ⟨y, hy, hE⟩ ↦ ⟨Equiv.swap u v y, hsw_y y hy, by
          rw [← finset_map_swap_invol u v E, hE, Finset.map_insert, Equiv.coe_toEmbedding,
            hX_map]⟩,
        fun ⟨y, hy, hE⟩ ↦ ⟨Equiv.swap u v y, hsw_y y hy, by
          rw [hE, Finset.map_insert, Equiv.coe_toEmbedding, hX_map]⟩⟩
  rw [lpRadius_eq_of_twoBlock hr1 hrk (by omega : 1 ≤ t + 1) hXY (by omega) (by omega)
    (Nat.cast_nonneg s) hobj hswX hswY, hX, hY]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hs_theta : (s : ℝ) * (s : ℝ) ^ (-((1 : ℕ) : ℝ) / (k : ℝ)) = (s : ℝ) ^ thetaVal k := by
    nth_rw 1 [← Real.rpow_one (s : ℝ)]
    rw [← Real.rpow_add hs_pos, thetaVal_def]; congr 1; simp; field_simp [hk_ne]; ring
  have hr_pow : (t : ℝ) ^ (-((t : ℝ) / (k : ℝ))) * ((t : ℝ) / (r : ℝ)) ^ ((t : ℝ) / (k : ℝ)) *
      (1 / (r : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) = (r : ℝ) ^ (-((r : ℝ) / (k : ℝ))) := by
    have h1 : (t : ℝ) ^ (-((t : ℝ) / (k : ℝ))) * ((t : ℝ) / (r : ℝ)) ^ ((t : ℝ) / (k : ℝ)) =
        (r : ℝ) ^ (-((t : ℝ) / (k : ℝ))) := by
      rw [Real.div_rpow (Nat.cast_nonneg t) hr_pos.le, div_eq_mul_inv ((t : ℝ) ^ _),
        ← Real.rpow_neg hr_pos.le]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · rw [← mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)),
          neg_add_cancel, Real.rpow_zero, one_mul]
    rw [h1, one_div, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos, hr]
    congr 1; push_cast; ring
  rw [show ((t + 1 : ℕ) : ℝ) = (r : ℝ) by exact_mod_cast hr.symm]
  calc _ = (r.factorial : ℝ) *
        ((t : ℝ) ^ (-((t : ℝ) / (k : ℝ))) * ((t : ℝ) / (r : ℝ)) ^ ((t : ℝ) / (k : ℝ)) *
          (1 / (r : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) *
        ((s : ℝ) * (s : ℝ) ^ (-((1 : ℕ) : ℝ) / (k : ℝ))) := by
          simp only [Nat.cast_one, neg_div]; ring
    _ = _ := by rw [hr_pow, hs_theta]

/-- Spectral radius of the complete `r`-graph `T^{(r)}` on `r + 1` vertices
(`eq:kernel-top-radius`). -/
theorem lpRadius_completePlusOne {r k : ℕ} {V : Type*} [Fintype V] {Z : Finset V}
    (hZ : #Z = r + 1) (hr : 1 ≤ r) (hrk : r ≤ k) : lpRadius k (completePlusOne Z r) =
      (r.factorial : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (1 - (r : ℝ) / (k : ℝ)) := by
  classical
  have hobj : ∀ (x : V → ℝ) (a b : ℝ), (∀ v ∈ Z, x v = a) → (∀ v ∈ (∅ : Finset V), x v = b) →
      objVal (completePlusOne Z r) x = ((r + 1 : ℕ) : ℝ) * (a ^ r * b ^ 0) := fun x a _ hxZ _ ↦ by
    rw [objVal_def, show (completePlusOne Z r).edges = Z.powersetCard r by
        ext E; simp [mem_edges_completePlusOne, Finset.mem_powersetCard],
      Finset.sum_congr rfl fun E hE ↦ by
        rw [Finset.prod_congr rfl (fun v hv ↦ hxZ v ((Finset.mem_powersetCard.mp hE).1 hv)),
          Finset.prod_const, (Finset.mem_powersetCard.mp hE).2], Finset.sum_const,
      Finset.card_powersetCard, hZ, Nat.choose_succ_self_right, nsmul_eq_mul, pow_zero, mul_one]
  have hswZ : ∀ u ∈ Z, ∀ v ∈ Z,
      (completePlusOne Z r).mapEquiv (Equiv.swap u v) = completePlusOne Z r :=
    fun u hu v hv ↦ mapEquiv_swap_eq_of_edges_iff _ u v fun E ↦ by
      rw [mem_edges_completePlusOne, mem_edges_completePlusOne, Finset.card_map,
        finset_map_swap_subset_iff (iff_of_true hu hv)]
  rw [lpRadius_eq_of_twoBlock hr hrk (by omega : 1 ≤ r + 0) (Finset.disjoint_empty_right Z)
    (fun _ ↦ by omega) (fun h ↦ (h rfl).elim) (by positivity) hobj hswZ
    (fun _ h ↦ (Finset.notMem_empty _ h).elim), hZ]
  simp only [Finset.card_empty, Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, add_zero,
    div_self (Nat.cast_ne_zero.mpr (by omega) : (r : ℝ) ≠ 0), Real.one_rpow, mul_one]
  nth_rw 1 [← Real.rpow_one ((r + 1 : ℕ) : ℝ)]
  rw [← mul_assoc, mul_assoc (r.factorial : ℝ),
    ← Real.rpow_add (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ)), sub_eq_add_neg]

/-- Exact spectral radius of `completePlusOne Z r` with one edge `E` deleted (`eq:proper-top`). -/
theorem lpRadius_completePlusOne_erase {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {Z E : Finset V} {K : UniformHypergraph r V} (hZ : #Z = r + 1)
    (hE : E ∈ (completePlusOne Z r).edges) (hK : K.edges = (completePlusOne Z r).edges.erase E)
    (hr : 2 ≤ r) (hrk : r ≤ k) : lpRadius k K =
      (r.factorial : ℝ) * (r : ℝ) ^ (1 - ((2 * r - 1 : ℕ) : ℝ) / (k : ℝ)) *
        ((r - 1 : ℕ) : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (k : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hEZ, hEc⟩ := mem_edges_completePlusOne.mp hE; have hZE_card : #(Z \ E) = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEZ, hZ, hEc]; omega
  obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hZE_card
  have hv₀Z : v₀ ∈ Z := (Finset.mem_sdiff.mp (hv₀_eq ▸ Finset.mem_singleton_self v₀)).1
  have hv₀E : v₀ ∉ E := (Finset.mem_sdiff.mp (hv₀_eq ▸ Finset.mem_singleton_self v₀)).2
  have hZ_ins : insert v₀ E = Z := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hv₀Z, hEZ⟩) (by rw [Finset.card_insert_of_notMem hv₀E, hEc, hZ])
  have hobj : ∀ (x : V → ℝ) (a b : ℝ), (∀ v ∈ E, x v = a) → (∀ v ∈ Z \ E, x v = b) →
      objVal K x = (r : ℝ) * (a ^ (r - 1) * b ^ 1) := fun x a b hxE hxZE ↦ by
    rw [objVal_def, hK, show ∑ F ∈ (completePlusOne Z r).edges.erase E, ∏ v ∈ F, x v =
        ∑ u ∈ E, ∏ v ∈ Z.erase u, x v by
      refine (Finset.sum_bij (fun u _ ↦ Z.erase u) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
      · intro u hu
        refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp (h ▸ hu)).1 rfl,
          mem_edges_completePlusOne.mpr ⟨Finset.erase_subset _ _, ?_⟩⟩
        rw [Finset.card_erase_of_mem (hEZ hu), hZ]; omega
      · intro u₁ hu₁ u₂ _ heq; by_contra hne
        exact (Finset.mem_erase.mp (heq.symm ▸ Finset.mem_erase.mpr ⟨hne, hEZ hu₁⟩)).1 rfl
      · intro F hF
        obtain ⟨hFE, hFZ, hFc⟩ := by simpa [Finset.mem_erase, mem_edges_completePlusOne] using hF
        obtain ⟨u, huZ, huF⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨hFZ, fun h ↦ by subst h; omega⟩)
        have hF_eq : Z.erase u = F := (Finset.eq_of_subset_of_card_le
          (fun v hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ huF (by rw [← h]; exact hv), hFZ hv⟩)
          (by rw [Finset.card_erase_of_mem huZ, hZ, hFc]; omega)).symm
        refine ⟨u, ?_, hF_eq⟩; by_contra huE; exact hFE (Finset.eq_of_subset_of_card_le
          (fun v hv ↦ hF_eq ▸ Finset.mem_erase.mpr ⟨fun h ↦ huE (by rw [← h]; exact hv), hEZ hv⟩)
          (by rw [hEc, hFc])).symm]
    have hterm : ∀ u ∈ E, ∏ v ∈ Z.erase u, x v = a ^ (r - 1) * b ^ 1 := fun u hu ↦ by
      have hu_ne : u ≠ v₀ := fun h ↦ hv₀E (by rw [← h]; exact hu)
      rw [← hZ_ins, Finset.erase_insert_of_ne hu_ne.symm,
        Finset.prod_insert (fun h ↦ hv₀E (Finset.erase_subset _ _ h)),
        Finset.prod_congr rfl (fun v hv ↦ hxE v (Finset.erase_subset _ _ hv)), Finset.prod_const,
        Finset.card_erase_of_mem hu, hEc, hxZE v₀ (hv₀_eq ▸ Finset.mem_singleton_self v₀),
        pow_one, mul_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hEc, nsmul_eq_mul]
  have hswE : ∀ u ∈ E, ∀ v ∈ E, K.mapEquiv (Equiv.swap u v) = K :=
    fun u hu v hv ↦ mapEquiv_swap_eq_of_edges_iff _ u v fun F ↦ by
      rw [hK, Finset.mem_erase, Finset.mem_erase, mem_edges_completePlusOne,
        mem_edges_completePlusOne, Finset.card_map,
        finset_map_swap_subset_iff (iff_of_true (hEZ hu) (hEZ hv))]
      have hE_map := finset_map_swap_eq (iff_of_true hu hv)
      rw [show F.map (Equiv.swap u v).toEmbedding ≠ E ↔ F ≠ E from not_congr ⟨fun h ↦ by
        simpa [finset_map_swap_invol, hE_map] using
          congrArg (Finset.map (Equiv.swap u v).toEmbedding) h, fun h ↦ h ▸ hE_map⟩]
  have hswZE : ∀ u ∈ Z \ E, ∀ v ∈ Z \ E, K.mapEquiv (Equiv.swap u v) = K := fun u hu v hv ↦ by
    rw [hv₀_eq, Finset.mem_singleton] at hu hv; subst hu; subst hv; simp
  rw [lpRadius_eq_of_twoBlock (by omega) hrk (by omega : 1 ≤ (r - 1) + 1)
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1)
    (by omega) (by omega) hr_pos.le hobj hswE hswZE, hEc, hZE_card,
    show (r - 1) + 1 = r by omega, Nat.cast_one, Real.one_rpow, mul_one,
    Real.div_rpow (Nat.cast_nonneg (r - 1)) hr_pos.le,
    Real.div_rpow zero_le_one hr_pos.le, Real.one_rpow,
    div_eq_mul_inv (((r - 1 : ℕ) : ℝ) ^ _), div_eq_mul_inv (1 : ℝ),
    ← Real.rpow_neg hr_pos.le (y := ((r - 1 : ℕ) : ℝ) / (k : ℝ)),
    ← Real.rpow_neg hr_pos.le (y := 1 / (k : ℝ))]
  calc _ = (r.factorial : ℝ) * ((r : ℝ) * (r : ℝ) ^ (-(((r - 1 : ℕ) : ℝ) / (k : ℝ))) *
          (r : ℝ) ^ (-(((r - 1 : ℕ) : ℝ) / (k : ℝ))) * (r : ℝ) ^ (-(1 / (k : ℝ)))) *
        ((r - 1 : ℕ) : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (k : ℝ)) := by ring
    _ = _ := by
        nth_rw 1 [← Real.rpow_one (r : ℝ)]
        rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos,
          show 1 + -(((r - 1 : ℕ) : ℝ) / (k : ℝ)) + -(((r - 1 : ℕ) : ℝ) / (k : ℝ)) +
            -(1 / (k : ℝ)) = 1 - ((2 * r - 1 : ℕ) : ℝ) / (k : ℝ) by
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ 2 * r)]
            push_cast; ring]

/-- Upper bound for any proper subgraph `K ⊂ completePlusOne Z r` (`eq:proper-top`). -/
theorem lpRadius_proper_completePlusOne_le {r k : ℕ} {V : Type*} [Fintype V]
    {Z : Finset V} {K : UniformHypergraph r V} (hZ : #Z = r + 1) (hr : 2 ≤ r) (hrk : r ≤ k)
    (hss : K.edges ⊂ (completePlusOne Z r).edges) : lpRadius k K ≤
      (r.factorial : ℝ) * (r : ℝ) ^ (1 - ((2 * r - 1 : ℕ) : ℝ) / (k : ℝ)) *
        ((r - 1 : ℕ) : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (k : ℝ)) := by
  classical
  obtain ⟨E, hEZ, hEK⟩ := Finset.exists_of_ssubset hss
  let K' : UniformHypergraph r V := ⟨(completePlusOne Z r).edges.erase E,
      fun _ h ↦ (completePlusOne Z r).edge_card _ (Finset.erase_subset _ _ h)⟩
  have hsub : K.edges ⊆ K'.edges := fun F hF ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hEK (h ▸ hF), hss.1 hF⟩
  exact (lpRadius_mono (by omega : 1 ≤ k) hsub).trans
    (lpRadius_completePlusOne_erase hZ hEZ rfl hr hrk).le

/-- Product-layer specialization for `rStar X Y (t + 1)` (`s ≥ 1`). -/
theorem lpRadius_pureProductLayer_rStar {t s k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {X Y U : Finset V} (hX : #X = t) (hY : #Y = s) (hXY : Disjoint X Y) (hs : 1 ≤ s)
    (htk : t + 1 ≤ k) (hU : X ∪ Y ⊆ U) : lpRadius k (pureProductLayer (rStar X Y (t + 1)) U k) =
      constP (k - t - 1) k * (s : ℝ) ^ thetaVal k *
        betaCoeff (k - t - 1) k (Fintype.card V - #U) := by
  rw [lpRadius_pureProductLayer_eq_constP (by omega) htk (fun T hT ↦ by
      obtain ⟨y, hy, rfl⟩ := (mem_edges_rStar hX hXY rfl).mp hT
      exact Finset.insert_subset_iff.mpr ⟨hU (Finset.mem_union_right X hy),
        Finset.subset_union_left.trans hU⟩),
    lpRadius_rStar hX hY hXY hs (by omega) rfl htk, show k - (t + 1) = k - t - 1 by omega]
  have hrfact : (((t + 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hr_pow : ((t + 1 : ℕ) : ℝ) ^ (-(((t + 1 : ℕ) : ℝ) / (k : ℝ))) *
      ((t + 1 : ℕ) : ℝ) ^ (((t + 1 : ℕ) : ℝ) / (k : ℝ)) = 1 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((t + 1 : ℕ) : ℝ)),
      neg_add_cancel, Real.rpow_zero]
  calc _ = constP (k - t - 1) k * (s : ℝ) ^ thetaVal k *
        (((t + 1).factorial : ℝ) / ((t + 1).factorial : ℝ)) *
        (((t + 1 : ℕ) : ℝ) ^ (-(((t + 1 : ℕ) : ℝ) / (k : ℝ))) *
          ((t + 1 : ℕ) : ℝ) ^ (((t + 1 : ℕ) : ℝ) / (k : ℝ))) *
        betaCoeff (k - t - 1) k (Fintype.card V - #U) := by ring
    _ = _ := by rw [div_self hrfact, hr_pow]; ring

/-- Full-star Hilton--Milner product-layer radius in terms of `constH0`. -/
theorem lpRadius_pureProductLayer_rStar_eq_constH0 {t k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {X Y U : Finset V} (hX : #X = t) (hY : #Y = k - t + 1)
    (hXY : Disjoint X Y) (htk : t + 1 ≤ k) (hU : X ∪ Y ⊆ U) :
    lpRadius k (pureProductLayer (rStar X Y (t + 1)) U k) =
      constH0 k t * betaCoeff (k - t - 1) k (Fintype.card V - #U) := by
  rw [lpRadius_pureProductLayer_rStar hX hY hXY (by omega) htk hU, constH0_def]

/-- Sub-star product-layer upper bound with loss `lossS`. -/
theorem lpRadius_pureProductLayer_rStar_le_sub_lossS {t s k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {X Y U : Finset V} (hX : #X = t) (hY : #Y = s) (hXY : Disjoint X Y)
    (hs : s < k - t + 1) (htk : t + 1 ≤ k) (hU : X ∪ Y ⊆ U) :
    lpRadius k (pureProductLayer (rStar X Y (t + 1)) U k) ≤
      (constH0 k t - lossS k t) * betaCoeff (k - t - 1) k (Fintype.card V - #U) := by
  have hk : 1 ≤ k := by omega
  rw [show constH0 k t - lossS k t =
    constP (k - t - 1) k * ((k - t : ℕ) : ℝ) ^ thetaVal k by rw [constH0_def, lossS_def]; ring]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [UniformHypergraph.ext (by
        rw [UniformHypergraph.edges_empty, Finset.eq_empty_iff_forall_notMem]
        intro F hF; obtain ⟨_, hFU⟩ := mem_edges_pureProductLayer.mp hF
        obtain ⟨y, hy, _⟩ := (mem_edges_rStar hX hXY rfl).mp hFU
        simp [Finset.card_eq_zero.mp hY] at hy :
        (pureProductLayer (rStar X Y (t + 1)) U k).edges = (UniformHypergraph.empty k V).edges),
      lpRadius_empty hk]
    exact mul_nonneg (mul_nonneg (constP_pos hk).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (betaCoeff_nonneg _ _ _)
  · rw [lpRadius_pureProductLayer_rStar hX hY hXY hs_pos htk hU]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg s) (by exact_mod_cast (by omega : s ≤ k - t))
        (thetaVal_nonneg hk)) (constP_pos hk).le) (betaCoeff_nonneg _ _ _)

/-- Proper-subgraph product-layer upper bound for `rStar` with loss `lossS`. -/
theorem lpRadius_pureProductLayer_proper_rStar_le {t k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {X Y U : Finset V} {K : UniformHypergraph (t + 1) V} (hX : #X = t)
    (hY : #Y = k - t + 1) (hXY : Disjoint X Y) (htk : t + 1 ≤ k)
    (hss : K.edges ⊂ (rStar X Y (t + 1)).edges) (hU : X ∪ Y ⊆ U) :
    lpRadius k (pureProductLayer K U k) ≤
      (constH0 k t - lossS k t) * betaCoeff (k - t - 1) k (Fintype.card V - #U) := by
  obtain ⟨E, hEr, hEK⟩ := Finset.exists_of_ssubset hss
  obtain ⟨y₀, hy₀, rfl⟩ := (mem_edges_rStar hX hXY rfl).mp hEr
  have hsubK : K.edges ⊆ (rStar X (Y.erase y₀) (t + 1)).edges := fun F hF ↦ by
    obtain ⟨y, hy, rfl⟩ := (mem_edges_rStar hX hXY rfl).mp (hss.1 hF)
    refine (mem_edges_rStar hX (hXY.mono_right (Finset.erase_subset _ _)) rfl).mpr
      ⟨y, Finset.mem_erase.mpr ⟨fun h ↦ hEK (h ▸ hF), hy⟩, rfl⟩
  exact (lpRadius_mono (by omega : 1 ≤ k) fun F hF ↦
    let ⟨hFc, hFU⟩ := mem_edges_pureProductLayer.mp hF
    mem_edges_pureProductLayer.mpr ⟨hFc, hsubK hFU⟩).trans
    (lpRadius_pureProductLayer_rStar_le_sub_lossS hX (Finset.card_erase_of_mem hy₀)
      (hXY.mono_right (Finset.erase_subset _ _))
      (by have := Finset.card_erase_lt_of_mem hy₀; omega) htk
      (Finset.union_subset (Finset.subset_union_left.trans hU)
        ((Finset.erase_subset _ _).trans (Finset.subset_union_right.trans hU))))

/-- Product-layer specialization for `completePlusOne Z (t + 1)` in terms of `constA0`. -/
theorem lpRadius_pureProductLayer_completePlusOne {t k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {Z U : Finset V} (hZ : #Z = t + 2) (htk : t + 1 ≤ k) (hZU : Z ⊆ U) :
    lpRadius k (pureProductLayer (completePlusOne Z (t + 1)) U k) =
      constA0 k t * betaCoeff (k - t - 1) k (Fintype.card V - #U) := by
  rw [lpRadius_pureProductLayer_eq_constP (by omega) htk
      (fun E hE ↦ (mem_edges_completePlusOne.mp hE).1.trans hZU),
    lpRadius_completePlusOne hZ (by omega) htk, constA0_def, show k - (t + 1) = k - t - 1 by omega]
  have hrfact : (((t + 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hrfact]

/-- Proper-subgraph product-layer upper bound for `completePlusOne` with loss `lossT`. -/
theorem lpRadius_pureProductLayer_proper_completePlusOne_le {t k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {Z U : Finset V} {K : UniformHypergraph (t + 1) V} (hZ : #Z = t + 2)
    (ht : 1 ≤ t) (htk : t + 1 ≤ k) (hKZ : ∀ E ∈ K.edges, E ⊆ Z)
    (hss : K.edges ⊂ (completePlusOne Z (t + 1)).edges) (hZU : Z ⊆ U) :
    lpRadius k (pureProductLayer K U k) ≤
      (constA0 k t - lossT k t) * betaCoeff (k - t - 1) k (Fintype.card V - #U) := by
  have hk : 1 ≤ k := by omega
  rw [show constA0 k t - lossT k t =
    constP (k - t - 1) k * ((t + 1 : ℕ) : ℝ) ^ (1 - (t : ℝ) / (k : ℝ)) *
      (t : ℝ) ^ ((t : ℝ) / (k : ℝ)) by rw [constA0_def, lossT_def]; ring,
    lpRadius_pureProductLayer_eq_constP (by omega) htk fun E hE ↦ (hKZ E hE).trans hZU]
  have hrfact_pos : (0 : ℝ) < ((t + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (t + 1))
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (lpRadius_proper_completePlusOne_le hZ (by omega) htk hss)
        hrfact_pos.le) (constP_pos (d := k - t - 1) hk).le)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (t + 1)) (((t + 1 : ℕ) : ℝ) / (k : ℝ)))
      (betaCoeff_nonneg (k - t - 1) k (Fintype.card V - #U)))
  rw [show k - (t + 1) = k - t - 1 by omega]
  refine (mul_assoc _ _ _).trans_le (hmul.trans_eq ?_)
  calc _ = constP (k - t - 1) k * (((t + 1).factorial : ℝ) / ((t + 1).factorial : ℝ)) *
        (((t + 1 : ℕ) : ℝ) ^ (1 - ((2 * (t + 1) - 1 : ℕ) : ℝ) / (k : ℝ)) *
          ((t + 1 : ℕ) : ℝ) ^ (((t + 1 : ℕ) : ℝ) / (k : ℝ))) *
        ((t + 1 - 1 : ℕ) : ℝ) ^ (((t + 1 - 1 : ℕ) : ℝ) / (k : ℝ)) *
        betaCoeff (k - t - 1) k (Fintype.card V - #U) := by ring
    _ = _ := by
        rw [div_self hrfact_pos.ne', mul_one,
          ← Real.rpow_add (by positivity : (0 : ℝ) < ((t + 1 : ℕ) : ℝ)),
          show 2 * (t + 1) - 1 = 2 * t + 1 by omega, Nat.add_sub_cancel,
          show 1 - ((2 * t + 1 : ℕ) : ℝ) / (k : ℝ) + ((t + 1 : ℕ) : ℝ) / (k : ℝ) =
            1 - (t : ℝ) / (k : ℝ) by push_cast; ring]

/-- Exact spectral radius formula for a full `k`-uniform `c`-star (`lem:star-formula`). -/
theorem lpRadius_tStar {c k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {T : Finset V} (hT : #T = c) (hck : c ≤ k) (hk : 1 ≤ k) : lpRadius k (tStar T k) =
      (k.factorial : ℝ) * (((Fintype.card V - c).choose (k - c) : ℕ) : ℝ) * (k : ℝ)⁻¹ *
        ((k - c : ℕ) : ℝ) ^ (((k - c : ℕ) : ℝ) / (k : ℝ)) *
        ((Fintype.card V - c : ℕ) : ℝ) ^ (-(((k - c : ℕ) : ℝ) / (k : ℝ))) := by
  let n : ℕ := Fintype.card V; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hUc : #(Finset.univ \ T) = n - c := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hT]
  by_cases hnk : n < k
  · have hT_le : c ≤ n := hT ▸ Finset.card_le_univ T
    rw [UniformHypergraph.ext (by
        rw [UniformHypergraph.edges_empty, Finset.eq_empty_iff_forall_notMem]
        intro e he; have hle := Finset.card_le_univ e
        rw [(mem_edges_tStar.mp he).1] at hle; omega :
        (tStar T k).edges = (UniformHypergraph.empty k V).edges),
      lpRadius_empty hk, Nat.choose_eq_zero_of_lt (by omega : n - c < k - c)]; simp
  · have hkn : k ≤ n := not_lt.mp hnk
    have hobj : ∀ (x : V → ℝ) (a b : ℝ), (∀ v ∈ T, x v = a) → (∀ v ∈ Finset.univ \ T, x v = b) →
        objVal (tStar T k) x = (((n - c).choose (k - c) : ℕ) : ℝ) * (a ^ c * b ^ (k - c)) :=
      fun x a b hxT hxU ↦ by
      rw [objVal_def, show ∑ e ∈ (tStar T k).edges, ∏ v ∈ e, x v =
          ∑ D ∈ (Finset.univ \ T).powersetCard (k - c), ∏ v ∈ T ∪ D, x v by
        refine (Finset.sum_bij (fun D _ ↦ T ∪ D) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
        · intro D hD; obtain ⟨hDT, hDc⟩ := Finset.mem_powersetCard.mp hD
          have hd : Disjoint T D := Finset.disjoint_left.mpr fun v hvT hvD ↦
            (Finset.mem_sdiff.mp (hDT hvD)).2 hvT
          exact mem_edges_tStar.mpr ⟨by rw [Finset.card_union_of_disjoint hd, hT, hDc]; omega,
            Finset.subset_union_left⟩
        · intro D₁ hD₁ D₂ hD₂ heq
          have hd_canc : ∀ D ∈ (Finset.univ \ T).powersetCard (k - c), (T ∪ D) \ T = D :=
            fun D hD ↦ Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun v hvT hvD ↦
              (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hD).1 hvD)).2 hvT)
          have := congrArg (· \ T) heq; rwa [hd_canc D₁ hD₁, hd_canc D₂ hD₂] at this
        · intro e he; obtain ⟨hec, hTe⟩ := mem_edges_tStar.mp he
          refine ⟨e \ T, Finset.mem_powersetCard.mpr ⟨fun v hv ↦
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩, ?_⟩,
            Finset.union_sdiff_of_subset hTe⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTe, hT, hec],
        Finset.sum_congr rfl fun D hD ↦ by
          obtain ⟨hDT, hDc⟩ := Finset.mem_powersetCard.mp hD
          have hd : Disjoint T D := Finset.disjoint_left.mpr fun v hvT hvD ↦
            (Finset.mem_sdiff.mp (hDT hvD)).2 hvT
          rw [Finset.prod_union hd, Finset.prod_congr rfl (fun v hv ↦ hxT v hv),
            Finset.prod_congr rfl (fun v hv ↦ hxU v (hDT hv)), Finset.prod_const,
            Finset.prod_const, hT, hDc],
        Finset.sum_const, Finset.card_powersetCard, hUc, nsmul_eq_mul]
    have hsw : ∀ u v : V, (u ∈ T ↔ v ∈ T) → (tStar T k).mapEquiv (Equiv.swap u v) = tStar T k :=
      fun u v huv ↦ mapEquiv_swap_eq_of_edges_iff _ u v fun e ↦ by
        rw [mem_edges_tStar, mem_edges_tStar, Finset.card_map]
        have hT_map := finset_map_swap_eq huv
        refine and_congr_right fun _ ↦ ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
        · have hz' := Finset.mem_map_of_mem (Equiv.swap u v).toEmbedding hz
          rw [hT_map] at hz'; obtain ⟨w, hw, hwz⟩ := Finset.mem_map.mp (h hz')
          exact (Equiv.swap u v).injective hwz ▸ hw
        · rw [← hT_map] at hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
          exact Finset.mem_map_of_mem _ (h hw)
    rw [lpRadius_eq_of_twoBlock hk le_rfl (by omega : 1 ≤ c + (k - c))
      (Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1)
      (fun hc ↦ by omega) (fun hkc ↦ by omega) (by positivity) hobj
      (fun u hu v hv ↦ hsw u v (iff_of_true hu hv))
      (fun u hu v hv ↦ hsw u v (iff_of_false
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).2)), hT, hUc,
      show c + (k - c) = k by omega, Real.div_rpow (Nat.cast_nonneg (k - c)) hk_pos.le,
      div_eq_mul_inv (((k - c : ℕ) : ℝ) ^ _),
      ← Real.rpow_neg hk_pos.le (y := ((k - c : ℕ) : ℝ) / (k : ℝ))]
    have hc_cancel : (c : ℝ) ^ (-((c : ℝ) / (k : ℝ))) *
        ((c : ℝ) / (k : ℝ)) ^ ((c : ℝ) / (k : ℝ)) = (k : ℝ) ^ (-((c : ℝ) / (k : ℝ))) := by
      rw [Real.div_rpow (Nat.cast_nonneg c) hk_pos.le, div_eq_mul_inv ((c : ℝ) ^ _),
        ← Real.rpow_neg hk_pos.le]
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      · rw [← mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)),
          neg_add_cancel, Real.rpow_zero, one_mul]
    calc _ = (k.factorial : ℝ) * (((n - c).choose (k - c) : ℕ) : ℝ) *
          ((c : ℝ) ^ (-((c : ℝ) / (k : ℝ))) * ((c : ℝ) / (k : ℝ)) ^ ((c : ℝ) / (k : ℝ)) *
            (k : ℝ) ^ (-(((k - c : ℕ) : ℝ) / (k : ℝ)))) *
          ((k - c : ℕ) : ℝ) ^ (((k - c : ℕ) : ℝ) / (k : ℝ)) *
          ((n - c : ℕ) : ℝ) ^ (-(((k - c : ℕ) : ℝ) / (k : ℝ))) := by ring
      _ = _ := by
          rw [hc_cancel, ← Real.rpow_add hk_pos, Nat.cast_sub hck, show -((c : ℝ) / (k : ℝ)) +
            -(((k : ℝ) - (c : ℝ)) / (k : ℝ)) = -1 by field_simp [hk_pos.ne']; ring,
            Real.rpow_neg_one]

/-- Upper bound for a full `(t + 2)`-star in terms of `constZ` (`eq:Z-bound`). -/
theorem lpRadius_tStar_le_constZ {t k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {T : Finset V} (hT : #T = t + 2) (htk : t + 2 ≤ k) : lpRadius k (tStar T k) ≤
      constZ (k - t - 1) k * (Fintype.card V : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) := by
  have hk : 1 ≤ k := by omega
  rw [lpRadius_tStar hT htk hk, show
    (k.factorial : ℝ) * (((Fintype.card V - (t + 2)).choose (k - (t + 2)) : ℕ) : ℝ) *
      (k : ℝ)⁻¹ * ((k - (t + 2) : ℕ) : ℝ) ^ (((k - (t + 2) : ℕ) : ℝ) / (k : ℝ)) *
      ((Fintype.card V - (t + 2) : ℕ) : ℝ) ^ (-(((k - (t + 2) : ℕ) : ℝ) / (k : ℝ))) =
    constZ (k - t - 1) k * betaCoeff (k - t - 2) k (Fintype.card V - (t + 2)) by
      rw [constZ_def, betaCoeff_def, show k - (t + 2) = k - t - 2 by omega,
        show (k - t - 1) - 1 = k - t - 2 by omega]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - t - 2))]]
  exact mul_le_mul_of_nonneg_left (betaCoeff_le_pow hk (Nat.sub_le _ _))
    (constZ_pos hk).le
end ProductLayerAndKernels
end Papers.arxiv_2608_06810
