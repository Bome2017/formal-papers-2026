module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wankai He, Chengjie Yu, "Faber-Krahn
   inequalities for first Dirichlet eigenvalues of combinatorial $p$-Laplacian on graphs with
   boundary", arXiv:2603.20814, https://arxiv.org/abs/2603.20814. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.DirichletPLaplacian
public import PaperLib.Combinatorics.SpectralGraph.DirichletPSpectrum
public import Papers.arxiv_2603_20814.Tadpole

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Properties of Tadpole and Path Graphs

This module formalizes the boundary/interior characterizations, exact Dirichlet Cheeger constants,
maximum-in-head lemma (`lem-max-in-head`), symmetry of positive first eigenfunctions, and strict
eigenvalue comparison lemmas (`lem-comparison-tadpole` and `lem-comparison-path`) for both the
unweighted combinatorial $p$-Laplacian (`p > 1`) and the normalized combinatorial Laplacian
(`μ = degree`, `p = 2`) on `pathGraph` and `tadpoleGraph` (`arXiv:2603.20814`).
-/

public section

namespace Papers.arxiv_2603_20814

open SimpleGraph

/-! ### 1. Private Analytical and Structural Helpers -/

section Helpers

private lemma firstDirichletPEigenvalue_le_pRayleigh_of_interior {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {μ : V → ℝ}
    (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) {p : ℝ} (hp : p ≠ 0) {f : V → ℝ}
    (hf_mem : f ∈ G.dirichletSpace) (hf_ne : f ≠ 0) :
    G.firstDirichletPEigenvalue μ p ≤ G.pRayleigh μ p f := by
  have hInt : (G.dirichletInterior).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hf_ne
    ext x
    have hxI : x ∉ G.dirichletInterior := by simp [h]
    rw [mem_dirichletInterior_iff, not_not, ← mem_dirichletBoundary_iff] at hxI
    exact hf_mem x hxI
  rw [firstDirichletPEigenvalue_def, ite_eq_left hInt]
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf_mem, hf_ne, rfl⟩
  rintro r ⟨g, hg_mem, _, rfl⟩
  rw [pRayleigh_def]
  refine div_nonneg (G.pEdgeEnergy_nonneg p g) ?_
  rw [pVertexNormPow_eq_sum_dirichletInterior μ hp hg_mem]
  exact Finset.sum_nonneg fun x hx ↦
    mul_nonneg (hμ x hx).le (Real.rpow_nonneg (abs_nonneg _) p)

private lemma first_lt_of_pEdgeEnergy_lt {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {μ₁ : V₁ → ℝ} {μ₂ : V₂ → ℝ}
    (hμ₁ : ∀ x ∈ G₁.dirichletInterior, 0 < μ₁ x)
    (hμ₂ : ∀ x ∈ G₂.dirichletInterior, 0 < μ₂ x)
    {p : ℝ} (hp_pos : 0 < p) {f₂ : V₂ → ℝ} {f' : V₁ → ℝ}
    (heig₂ : G₂.IsDirichletPEigenpair μ₂ p (G₂.firstDirichletPEigenvalue μ₂ p) f₂)
    (hf'_mem : f' ∈ G₁.dirichletSpace) (hf'_ne : f' ≠ 0)
    (hE_lt : G₁.pEdgeEnergy p f' < G₂.pEdgeEnergy p f₂)
    (hN_le : pVertexNormPow μ₂ p f₂ ≤ pVertexNormPow μ₁ p f') :
    G₁.firstDirichletPEigenvalue μ₁ p < G₂.firstDirichletPEigenvalue μ₂ p := by
  have hN₂_pos : 0 < pVertexNormPow μ₂ p f₂ :=
    pVertexNormPow_pos_of_mem_dirichletSpace hμ₂ hp_pos.ne' heig₂.1 heig₂.2.1
  have hR_lt : G₁.pRayleigh μ₁ p f' < G₂.pRayleigh μ₂ p f₂ := by
    rw [pRayleigh_def, pRayleigh_def]
    calc G₁.pEdgeEnergy p f' / pVertexNormPow μ₁ p f'
        ≤ G₁.pEdgeEnergy p f' / pVertexNormPow μ₂ p f₂ :=
          div_le_div_of_nonneg_left (G₁.pEdgeEnergy_nonneg p f') hN₂_pos hN_le
      _ < G₂.pEdgeEnergy p f₂ / pVertexNormPow μ₂ p f₂ :=
          div_lt_div_of_pos_right hE_lt hN₂_pos
  have hfirst_le :=
    firstDirichletPEigenvalue_le_pRayleigh_of_interior hμ₁ hp_pos.ne' hf'_mem hf'_ne
  exact hfirst_le.trans_lt (hR_lt.trans_eq (heig₂.pRayleigh_eq hp_pos hμ₂))

private lemma first_lt_of_pEdgeEnergy_le_of_ne {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {μ₁ : V₁ → ℝ} {μ₂ : V₂ → ℝ}
    (hμ₁ : ∀ x ∈ G₁.dirichletInterior, 0 < μ₁ x)
    (hμ₂ : ∀ x ∈ G₂.dirichletInterior, 0 < μ₂ x)
    {p : ℝ} (hp_pos : 0 < p) {f₂ : V₂ → ℝ} {f' : V₁ → ℝ}
    (heig₂ : G₂.IsDirichletPEigenpair μ₂ p (G₂.firstDirichletPEigenvalue μ₂ p) f₂)
    (hf'_mem : f' ∈ G₁.dirichletSpace) (hf'_ne : f' ≠ 0)
    (hE_le : G₁.pEdgeEnergy p f' ≤ G₂.pEdgeEnergy p f₂)
    (hN_le : pVertexNormPow μ₂ p f₂ ≤ pVertexNormPow μ₁ p f')
    (hne : G₁.pRayleigh μ₁ p f' ≠ G₁.firstDirichletPEigenvalue μ₁ p) :
    G₁.firstDirichletPEigenvalue μ₁ p < G₂.firstDirichletPEigenvalue μ₂ p := by
  have hN₂_pos : 0 < pVertexNormPow μ₂ p f₂ :=
    pVertexNormPow_pos_of_mem_dirichletSpace hμ₂ hp_pos.ne' heig₂.1 heig₂.2.1
  have hR_le : G₁.pRayleigh μ₁ p f' ≤ G₂.pRayleigh μ₂ p f₂ := by
    rw [pRayleigh_def, pRayleigh_def]
    calc G₁.pEdgeEnergy p f' / pVertexNormPow μ₁ p f'
        ≤ G₁.pEdgeEnergy p f' / pVertexNormPow μ₂ p f₂ :=
          div_le_div_of_nonneg_left (G₁.pEdgeEnergy_nonneg p f') hN₂_pos hN_le
      _ ≤ G₂.pEdgeEnergy p f₂ / pVertexNormPow μ₂ p f₂ :=
          div_le_div_of_nonneg_right hE_le hN₂_pos.le
  have hfirst_le :=
    firstDirichletPEigenvalue_le_pRayleigh_of_interior hμ₁ hp_pos.ne' hf'_mem hf'_ne
  have hlt := lt_of_le_of_ne hfirst_le hne.symm
  exact hlt.trans_le (hR_le.trans_eq (heig₂.pRayleigh_eq hp_pos hμ₂))

private lemma abs_rpow_mul_pos_iff (p x : ℝ) : 0 < |x| ^ (p - 2) * x ↔ 0 < x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hneg : |x| ^ (p - 2) * x < 0 :=
      mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) (p - 2)) hx
    constructor <;> intro h <;> linarith
  · simp
  · exact ⟨fun _ ↦ hx, fun _ ↦
      mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') (p - 2)) hx⟩

private lemma abs_rpow_mul_neg_of_neg {p x : ℝ} (hx : x < 0) : |x| ^ (p - 2) * x < 0 :=
  mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) (p - 2)) hx

private lemma abs_rpow_le_of_nonneg {x y p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 0 ≤ p) :
    |x| ^ p ≤ |y| ^ p := by
  rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
  exact Real.rpow_le_rpow hx hxy hp

private lemma nonneg_of_dirichletSpace_of_interior_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℝ}
    (hf_mem : f ∈ G.dirichletSpace) (hf_pos : ∀ x ∈ G.dirichletInterior, 0 < f x) (x : V) :
    0 ≤ f x := by
  by_cases hxB : x ∈ G.dirichletBoundary
  · rw [hf_mem x hxB]
  · have hxI : x ∈ G.dirichletInterior := by
      rw [mem_dirichletInterior_iff]; rwa [mem_dirichletBoundary_iff] at hxB
    exact (hf_pos x hxI).le

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {G : SimpleGraph V} (U : Set V) :
    ∀ {u v : V}, G.Walk u v → u ∈ U → v ∉ U → ∃ a b : V, a ∈ U ∧ b ∉ U ∧ G.Adj a b
  | _, _, .nil, hu, hv => False.elim (hv hu)
  | u, _, .cons (v := a) hadj w', hu, hv => by
    by_cases ha : a ∈ U
    · exact exists_adj_mem_notMem_of_walk U w' ha hv
    · exact ⟨u, a, hu, ha, hadj⟩

private lemma sum_fin_split_head (n k m : ℕ) (hkm : k + m = n) (φ : Fin n → ℝ) :
    (∑ i : Fin n, φ i) =
      (∑ i : Fin k, φ ⟨i.1, by omega⟩) + ∑ i : Fin m, φ ⟨k + i.1, by omega⟩ := by
  subst hkm
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin k, φ (Fin.castAdd m i)) = ∑ i : Fin k, φ ⟨i.1, by omega⟩ :=
    Finset.sum_congr rfl fun i _ ↦ congrArg φ (Fin.ext (by simp))
  have h2 : (∑ i : Fin m, φ (Fin.natAdd k i)) = ∑ i : Fin m, φ ⟨k + i.1, by omega⟩ :=
    Finset.sum_congr rfl fun i _ ↦ congrArg φ (Fin.ext (by simp))
  rw [h1, h2]

private lemma sum_fin_eq_ends_add_mid {n : ℕ} (hn : 2 ≤ n) (φ : Fin n → ℝ) :
    (∑ k : Fin n, φ k) =
      φ ⟨0, by omega⟩ + (∑ k : Fin (n - 2), φ ⟨k.1 + 1, by omega⟩) +
        φ ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, m + 2 = n := ⟨n - 2, by omega⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : φ (Fin.castSucc 0) = φ ⟨0, by omega⟩ := congrArg φ (Fin.ext (by simp))
  have hlast : φ (Fin.last (m + 1)) = φ ⟨m + 2 - 1, by omega⟩ :=
    congrArg φ (Fin.ext (by simp))
  have hmid : (∑ k : Fin m, φ (Fin.castSucc (Fin.succ k))) =
      ∑ k : Fin (m + 2 - 2), φ ⟨k.1 + 1, by omega⟩ :=
    Fintype.sum_equiv
      ⟨Fin.cast (Nat.add_sub_cancel m 2).symm, Fin.cast (Nat.add_sub_cancel m 2),
        fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩ _ _
      fun _ ↦ congrArg φ (Fin.ext rfl)
  rw [h0, hlast, hmid]

private lemma sum_fin_eq_init_add_last {n : ℕ} (hn : 1 ≤ n) (φ : Fin n → ℝ) :
    (∑ k : Fin n, φ k) =
      (∑ k : Fin (n - 1), φ ⟨k.1, by omega⟩) + φ ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, m + 1 = n := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  have hlast : φ (Fin.last m) = φ ⟨m + 1 - 1, by omega⟩ := congrArg φ (Fin.ext (by simp))
  have hinit : (∑ k : Fin m, φ (Fin.castSucc k)) =
      ∑ k : Fin (m + 1 - 1), φ ⟨k.1, by omega⟩ :=
    Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_cancel m 1).symm).toEquiv _ _
      fun k ↦ congrArg φ (Fin.ext (by simp))
  rw [hlast, hinit]

private lemma sum_fin_one (φ : Fin 1 → ℝ) : (∑ i : Fin 1, φ i) = φ ⟨0, by omega⟩ := by
  rw [Fin.sum_univ_one]; rfl

private lemma sum_fin_two (φ : Fin 2 → ℝ) :
    (∑ i : Fin 2, φ i) = φ ⟨0, by omega⟩ + φ ⟨1, by omega⟩ := by
  rw [Fin.sum_univ_two]; rfl

private lemma sum_fin_three (φ : Fin 3 → ℝ) :
    (∑ i : Fin 3, φ i) = φ ⟨0, by omega⟩ + φ ⟨1, by omega⟩ + φ ⟨2, by omega⟩ := by
  rw [Fin.sum_univ_three]; rfl

private lemma sum_fin_four (φ : Fin 4 → ℝ) :
    (∑ i : Fin 4, φ i) =
      φ ⟨0, by omega⟩ + φ ⟨1, by omega⟩ + φ ⟨2, by omega⟩ + φ ⟨3, by omega⟩ := by
  rw [Fin.sum_univ_four]; rfl

private lemma sum_edgeFinset_pathGraph_succ (n : ℕ) (g : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hsym : ∀ x y, g x y = g y x) :
    ∑ e ∈ (pathGraph (n + 1)).edgeFinset, Sym2.lift ⟨g, hsym⟩ e =
      ∑ k : Fin n, g ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  rw [sum_edgeFinset_pathGraph g hsym]
  exact Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_cancel n 1)).toEquiv _ _ fun _ ↦ rfl

end Helpers

/-! ### 2. Boundary, Interior, and Exact Cheeger Constants -/

section BoundaryInteriorAndCheeger

/-- Exact Dirichlet boundary of `pathGraph n` (`3 ≤ n`): `{0, n - 1}`. -/
theorem dirichletBoundary_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).dirichletBoundary = {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
  ext v
  simp only [mem_dirichletBoundary_iff, isPendant_pathGraph_iff (by omega : 2 ≤ n),
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]

/-- Exact Dirichlet interior of `pathGraph n` (`3 ≤ n`): vertices with `0 < v.1 < n - 1`. -/
theorem dirichletInterior_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).dirichletInterior =
      Finset.univ.filter fun v : Fin n ↦ 0 < v.1 ∧ v.1 < n - 1 := by
  ext v
  simp only [mem_dirichletInterior_iff, isPendant_pathGraph_iff (by omega : 2 ≤ n),
    Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Membership characterization for `(pathGraph n).dirichletInterior` (`3 ≤ n`). -/
theorem mem_dirichletInterior_pathGraph_iff {n : ℕ} (hn : 3 ≤ n) {v : Fin n} :
    v ∈ (pathGraph n).dirichletInterior ↔ 0 < v.1 ∧ v.1 < n - 1 := by
  rw [dirichletInterior_pathGraph hn, Finset.mem_filter]
  simp

private lemma mem_dirichletInterior_pathGraph_mk {n k : ℕ} (hn : 3 ≤ n) (hk0 : 0 < k)
    (hkn : k < n - 1) (hk : k < n := by omega) :
    (⟨k, hk⟩ : Fin n) ∈ (pathGraph n).dirichletInterior :=
  (mem_dirichletInterior_pathGraph_iff hn).mpr ⟨hk0, hkn⟩

private lemma mem_dirichletInterior_pathGraph_succ_iff {n : ℕ} (hn : 2 ≤ n) {v : Fin (n + 1)} :
    v ∈ (pathGraph (n + 1)).dirichletInterior ↔ 0 < v.1 ∧ v.1 < n := by
  rw [mem_dirichletInterior_pathGraph_iff (by omega : 3 ≤ n + 1)]
  omega

private lemma mem_dirichletInterior_pathGraph_succ_mk {n k : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k)
    (hkn : k < n) (hk : k < n + 1 := by omega) :
    (⟨k, hk⟩ : Fin (n + 1)) ∈ (pathGraph (n + 1)).dirichletInterior :=
  (mem_dirichletInterior_pathGraph_succ_iff hn).mpr ⟨hk0, hkn⟩

/-- Nonemptiness of `(pathGraph n).dirichletBoundary` (`3 ≤ n`). -/
theorem dirichletBoundary_pathGraph_nonempty {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).dirichletBoundary.Nonempty := by
  rw [dirichletBoundary_pathGraph hn]
  exact Finset.insert_nonempty _ _

/-- Nonemptiness of `(pathGraph n).dirichletInterior` (`3 ≤ n`). -/
theorem dirichletInterior_pathGraph_nonempty {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).dirichletInterior.Nonempty :=
  ⟨⟨1, by omega⟩, mem_dirichletInterior_pathGraph_mk hn Nat.one_pos (by omega)⟩

/-- Cardinality of `(pathGraph n).dirichletInterior` (`3 ≤ n`) is `n - 2`. -/
theorem card_dirichletInterior_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).dirichletInterior.card = n - 2 := by
  have hsum := card_dirichletBoundary_add_card_dirichletInterior (pathGraph n)
  rw [dirichletBoundary_pathGraph hn, Finset.card_pair (by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega), Fintype.card_fin] at hsum
  omega

/-- Every interior vertex of `pathGraph n` (`3 ≤ n`) has degree `2`. -/
theorem degree_pathGraph_of_mem_dirichletInterior {n : ℕ} (hn : 3 ≤ n) {v : Fin n}
    (hv : v ∈ (pathGraph n).dirichletInterior) : (pathGraph n).degree v = 2 := by
  rw [mem_dirichletInterior_pathGraph_iff hn] at hv
  rw [degree_pathGraph (by omega : 2 ≤ n) v, ite_eq_right (by omega)]

/-- Symmetry of the degree weight of `pathGraph n` under `TauCeti.pathGraphRevIso n`. -/
theorem pathGraph_degree_comp_revIso (n : ℕ) :
    (fun v : Fin n ↦ ((pathGraph n).degree v : ℝ)) ∘ TauCeti.pathGraphRevIso n =
      fun v : Fin n ↦ ((pathGraph n).degree v : ℝ) := by
  ext v
  simp [(TauCeti.pathGraphRevIso n).degree_eq v]

private lemma sum_dirichletInterior_pathGraph {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) :
    ∑ v ∈ (pathGraph n).dirichletInterior, φ v =
      ∑ k : Fin (n - 2), φ ⟨k.1 + 1, by omega⟩ := by
  refine Finset.sum_bij (fun v hv ↦ (⟨v.1 - 1, by
    have h := (mem_dirichletInterior_pathGraph_iff hn).mp hv; omega⟩ : Fin (n - 2)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u hu v hv h ↦ by
      have hu' := (mem_dirichletInterior_pathGraph_iff hn).mp hu
      have hv' := (mem_dirichletInterior_pathGraph_iff hn).mp hv
      have := congrArg Fin.val h; dsimp only at this
      exact Fin.ext (by omega))
    (fun k _ ↦ ⟨⟨k.1 + 1, by omega⟩,
      mem_dirichletInterior_pathGraph_mk hn (by omega) (by have := k.2; omega),
      by ext; simp⟩)
    (fun v hv ↦ by
      have h := (mem_dirichletInterior_pathGraph_iff hn).mp hv
      congr 1; ext; dsimp only; omega)

private lemma sum_dirichletInterior_pathGraph_succ {n : ℕ} (hn : 2 ≤ n) (φ : Fin (n + 1) → ℝ) :
    ∑ v ∈ (pathGraph (n + 1)).dirichletInterior, φ v =
      ∑ k : Fin (n - 1), φ ⟨k.1 + 1, by omega⟩ := by
  rw [sum_dirichletInterior_pathGraph (by omega : 3 ≤ n + 1)]
  exact Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_add_right n 1 1)).toEquiv _ _
    fun _ ↦ rfl

private lemma exists_left_boundary_of_path (n : ℕ) (U : Finset (Fin (n + 1)))
    (h0 : (⟨0, by omega⟩ : Fin (n + 1)) ∉ U) :
    ∀ m : ℕ, (hm : m < n + 1) → (⟨m, hm⟩ : Fin (n + 1)) ∈ U →
      ∃ a : ℕ, ∃ ha : a + 1 < n + 1, a + 1 ≤ m ∧
        (⟨a, by omega⟩ : Fin (n + 1)) ∉ U ∧ (⟨a + 1, ha⟩ : Fin (n + 1)) ∈ U
  | 0, _, hmU => False.elim (h0 hmU)
  | m + 1, hm, hmU => by
    by_cases hprev : (⟨m, by omega⟩ : Fin (n + 1)) ∈ U
    · obtain ⟨a, ha, hle, ha0, ha1⟩ :=
        exists_left_boundary_of_path n U h0 m (by omega) hprev
      exact ⟨a, ha, by omega, ha0, ha1⟩
    · exact ⟨m, hm, le_rfl, hprev, hmU⟩

private lemma exists_right_boundary_of_path (n : ℕ) (U : Finset (Fin (n + 1)))
    (hn : (⟨n, by omega⟩ : Fin (n + 1)) ∉ U) :
    ∀ d m : ℕ, m + d = n → (hm : m < n + 1) → (⟨m, hm⟩ : Fin (n + 1)) ∈ U →
      ∃ b : ℕ, ∃ hb : b + 1 < n + 1, m ≤ b ∧
        (⟨b, by omega⟩ : Fin (n + 1)) ∈ U ∧ (⟨b + 1, hb⟩ : Fin (n + 1)) ∉ U
  | 0, m, hd, _, hmU => by
    have hmn : m = n := by omega
    subst hmn
    exact False.elim (hn hmU)
  | d + 1, m, hd, hm, hmU => by
    by_cases hnext : (⟨m + 1, by omega⟩ : Fin (n + 1)) ∈ U
    · obtain ⟨b, hb, hle, hb0, hb1⟩ :=
        exists_right_boundary_of_path n U hn d (m + 1) (by omega) (by omega) hnext
      exact ⟨b, hb, by omega, hb0, hb1⟩
    · exact ⟨m, by omega, le_rfl, hmU, hnext⟩

/-- Exact Dirichlet Cheeger constant of `pathGraph (n + 1)` (`3 ≤ n`): `2 / (n - 1)`. -/
theorem dirichletCheeger_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph (n + 1)).dirichletCheeger = 2 / ((n : ℝ) - 1) := by
  classical
  let G := pathGraph (n + 1)
  have hInt : G.dirichletInterior.Nonempty :=
    dirichletInterior_pathGraph_nonempty (by omega : 3 ≤ n + 1)
  have hcardI : G.dirichletInterior.card = n - 1 := by
    simpa [G] using card_dirichletInterior_pathGraph (by omega : 3 ≤ n + 1)
  have hcast_card : (G.dirichletInterior.card : ℝ) = (n : ℝ) - 1 := by
    rw [hcardI, Nat.cast_sub (by omega), Nat.cast_one]
  refine le_antisymm ?_ ?_
  · have hcut_real : (G.edgeCutCount G.dirichletInterior : ℝ) = 2 := by
      rw [← G.pEdgeEnergy_indicator_eq_edgeCutCount zero_lt_one G.dirichletInterior]
      let ind : Fin (n + 1) → ℝ := fun x ↦ if x ∈ G.dirichletInterior then 1 else 0
      have hind_pos {x} (hx : x ∈ G.dirichletInterior) : ind x = 1 := ite_eq_left hx
      have hind_neg {x} (hx : x ∉ G.dirichletInterior) : ind x = 0 := ite_eq_right hx
      change G.pEdgeEnergy 1 ind = 2
      rw [pEdgeEnergy_def, sum_edgeFinset_pathGraph_succ n
        (fun x y ↦ |ind x - ind y| ^ (1 : ℝ)) (fun x y ↦ by rw [abs_sub_comm])]
      rw [sum_fin_eq_ends_add_mid (by omega : 2 ≤ n)]
      dsimp only
      have h0 : (⟨0, by omega⟩ : Fin (n + 1)) ∉ G.dirichletInterior := fun h ↦ by
        have := (mem_dirichletInterior_pathGraph_succ_iff (by omega)).mp h
        change 0 < (0 : ℕ) ∧ (0 : ℕ) < n at this; omega
      have h1 : (⟨1, by omega⟩ : Fin (n + 1)) ∈ G.dirichletInterior :=
        mem_dirichletInterior_pathGraph_succ_mk (by omega) Nat.one_pos (by omega)
      have hn1 : (⟨n - 1, by omega⟩ : Fin (n + 1)) ∈ G.dirichletInterior :=
        mem_dirichletInterior_pathGraph_succ_mk (by omega) (by omega) (by omega)
      have hnn : (⟨n, by omega⟩ : Fin (n + 1)) ∉ G.dirichletInterior := fun h ↦ by
        have := (mem_dirichletInterior_pathGraph_succ_iff (by omega)).mp h
        change 0 < n ∧ n < n at this; omega
      have hmid : ∑ k : Fin (n - 2),
          |ind ⟨k.1 + 1, by omega⟩ - ind ⟨k.1 + 1 + 1, by omega⟩| ^ (1 : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk := k.2
        rw [hind_pos (mem_dirichletInterior_pathGraph_succ_mk (by omega) (by omega) (by omega)),
          hind_pos (mem_dirichletInterior_pathGraph_succ_mk (by omega) (by omega) (by omega))]
        norm_num
      have ha : (⟨0 + 1, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ := rfl
      have hb : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hmid, add_zero, ha, hb, hind_neg h0, hind_pos h1, hind_pos hn1, hind_neg hnn]
      norm_num
    have hle := G.dirichletCheeger_le hInt (Finset.Subset.refl _)
    rwa [hcut_real, hcast_card] at hle
  · refine G.le_dirichletCheeger hInt fun U hUne hUsub ↦ ?_
    have hU_card_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
    have hU_card_le : (U.card : ℝ) ≤ (n : ℝ) - 1 := by
      rw [← hcast_card]
      exact Nat.cast_le.mpr (Finset.card_le_card hUsub)
    obtain ⟨u, hu⟩ := hUne
    have h0_not : (⟨0, by omega⟩ : Fin (n + 1)) ∉ U := fun h ↦ by
      have := (mem_dirichletInterior_pathGraph_succ_iff (by omega)).mp (hUsub h)
      change 0 < (0 : ℕ) ∧ (0 : ℕ) < n at this; omega
    have hn_not : (⟨n, by omega⟩ : Fin (n + 1)) ∉ U := fun h ↦ by
      have := (mem_dirichletInterior_pathGraph_succ_iff (by omega)).mp (hUsub h)
      change 0 < n ∧ n < n at this; omega
    obtain ⟨a, ha, _, ha0, ha1⟩ :=
      exists_left_boundary_of_path n U h0_not u.1 u.2 (by convert hu)
    obtain ⟨b, hb, _, hb0, hb1⟩ :=
      exists_right_boundary_of_path n U hn_not (n - u.1) u.1 (by omega) u.2 (by convert hu)
    let p₁ : Fin (n + 1) × Fin (n + 1) := (⟨a + 1, ha⟩, ⟨a, by omega⟩)
    let p₂ : Fin (n + 1) × Fin (n + 1) := (⟨b, by omega⟩, ⟨b + 1, hb⟩)
    have hp_ne : p₁ ≠ p₂ := fun h ↦ by
      have h2 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.2.1) h
      dsimp only [p₁, p₂] at h2; omega
    have hp1_mem : p₁ ∈ Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
        p.1 ∈ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, ha0, pathGraph_adj.mpr (Or.inr rfl)⟩
    have hp2_mem : p₂ ∈ Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
        p.1 ∈ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0, hb1, pathGraph_adj.mpr (Or.inl rfl)⟩
    have hcut_ge2 : (2 : ℝ) ≤ (G.edgeCutCount U : ℝ) := by
      have hsub : ({p₁, p₂} : Finset (Fin (n + 1) × Fin (n + 1))) ⊆
          Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
            p.1 ∈ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2 := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair hp_ne, ← G.edgeCutCount_eq_card_filter] at hcard2
      exact_mod_cast hcard2
    exact div_le_div₀ (Nat.cast_nonneg _) hcut_ge2 hU_card_pos hU_card_le

/-- Exact Dirichlet boundary of `tadpoleGraph n i` (`3 ≤ i < n`): `{n - 1}`. -/
theorem dirichletBoundary_tadpoleGraph {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) :
    (tadpoleGraph n i).dirichletBoundary = {⟨n - 1, by omega⟩} := by
  ext v
  simp only [mem_dirichletBoundary_iff, isPendant_tadpoleGraph_iff hi3 hin, Finset.mem_singleton,
    Fin.ext_iff]

/-- Exact Dirichlet interior of `tadpoleGraph n i` (`3 ≤ i < n`): `{v | v.1 < n - 1}`. -/
theorem dirichletInterior_tadpoleGraph {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) :
    (tadpoleGraph n i).dirichletInterior = Finset.univ.filter fun v : Fin n ↦ v.1 < n - 1 := by
  ext v
  simp only [mem_dirichletInterior_iff, isPendant_tadpoleGraph_iff hi3 hin, Finset.mem_filter,
    Finset.mem_univ, true_and]
  omega

/-- Membership characterization for `(tadpoleGraph n i).dirichletInterior` (`3 ≤ i < n`). -/
theorem mem_dirichletInterior_tadpoleGraph_iff {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n)
    {v : Fin n} : v ∈ (tadpoleGraph n i).dirichletInterior ↔ v.1 < n - 1 := by
  rw [dirichletInterior_tadpoleGraph hi3 hin, Finset.mem_filter]
  simp

private lemma mem_dirichletInterior_tadpoleGraph_mk {n i k : ℕ} (hi3 : 3 ≤ i) (hin : i < n)
    (hk : k < n - 1) (hkn : k < n := by omega) :
    (⟨k, hkn⟩ : Fin n) ∈ (tadpoleGraph n i).dirichletInterior :=
  (mem_dirichletInterior_tadpoleGraph_iff hi3 hin).mpr hk

/-- Nonemptiness of `(tadpoleGraph n i).dirichletBoundary` (`3 ≤ i < n`). -/
theorem dirichletBoundary_tadpoleGraph_nonempty {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) :
    (tadpoleGraph n i).dirichletBoundary.Nonempty := by
  rw [dirichletBoundary_tadpoleGraph hi3 hin]
  exact Finset.singleton_nonempty _

/-- Nonemptiness of `(tadpoleGraph n i).dirichletInterior` (`3 ≤ i < n`). -/
theorem dirichletInterior_tadpoleGraph_nonempty {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) :
    (tadpoleGraph n i).dirichletInterior.Nonempty :=
  ⟨⟨0, by omega⟩, mem_dirichletInterior_tadpoleGraph_mk hi3 hin (by omega)⟩

/-- Cardinality of `(tadpoleGraph n i).dirichletInterior` (`3 ≤ i < n`) is `n - 1`. -/
theorem card_dirichletInterior_tadpoleGraph {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) :
    (tadpoleGraph n i).dirichletInterior.card = n - 1 := by
  have hsum := card_dirichletBoundary_add_card_dirichletInterior (tadpoleGraph n i)
  rw [dirichletBoundary_tadpoleGraph hi3 hin, Finset.card_singleton, Fintype.card_fin] at hsum
  omega

/-- Every vertex of `tadpoleGraph n i` (`3 ≤ i < n`) has strictly positive degree. -/
theorem tadpoleGraph_degree_pos {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) (v : Fin n) :
    0 < (tadpoleGraph n i).degree v := by
  rw [degree_tadpoleGraph hi3 hin v]
  split_ifs <;> omega

private lemma degree_tadpoleGraph_real {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) (v : Fin n) :
    ((tadpoleGraph n i).degree v : ℝ) =
      if v.1 = n - 1 then 1 else if v.1 = i - 1 then 3 else 2 := by
  rw [degree_tadpoleGraph hi3 hin v]
  split_ifs <;> norm_num

/-- Symmetry of the degree weight of `tadpoleGraph n 4` (`4 < n`) under `tadpoleHeadFlip`. -/
theorem tadpoleGraph_four_degree_comp_headFlip {n : ℕ} (hn : 4 < n) :
    (fun v : Fin n ↦ ((tadpoleGraph n 4).degree v : ℝ)) ∘ tadpoleHeadFlip n hn =
      fun v : Fin n ↦ ((tadpoleGraph n 4).degree v : ℝ) := by
  ext v
  simp [(tadpoleHeadFlip n hn).degree_eq v]

private lemma sum_dirichletInterior_tadpoleGraph {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n)
    (φ : Fin n → ℝ) :
    ∑ v ∈ (tadpoleGraph n i).dirichletInterior, φ v =
      ∑ k : Fin (n - 1), φ ⟨k.1, by omega⟩ := by
  refine Finset.sum_bij
    (fun v hv ↦ (⟨v.1, (mem_dirichletInterior_tadpoleGraph_iff hi3 hin).mp hv⟩ : Fin (n - 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k _ ↦ ⟨⟨k.1, by omega⟩, mem_dirichletInterior_tadpoleGraph_mk hi3 hin k.2, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Exact Dirichlet Cheeger constant of `tadpoleGraph n i` (`3 ≤ i < n`): `1 / (n - 1)`. -/
theorem dirichletCheeger_tadpoleGraph {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) :
    (tadpoleGraph n i).dirichletCheeger = 1 / ((n : ℝ) - 1) := by
  classical
  let G := tadpoleGraph n i
  have hInt : G.dirichletInterior.Nonempty := dirichletInterior_tadpoleGraph_nonempty hi3 hin
  have hcardI : G.dirichletInterior.card = n - 1 := card_dirichletInterior_tadpoleGraph hi3 hin
  have hcast_card : (G.dirichletInterior.card : ℝ) = (n : ℝ) - 1 := by
    rw [hcardI, Nat.cast_sub (by omega), Nat.cast_one]
  refine le_antisymm ?_ ?_
  · have hcut_real : (G.edgeCutCount G.dirichletInterior : ℝ) = 1 := by
      rw [← G.pEdgeEnergy_indicator_eq_edgeCutCount zero_lt_one G.dirichletInterior]
      let ind : Fin n → ℝ := fun x ↦ if x ∈ G.dirichletInterior then 1 else 0
      have hind_pos {x} (hx : x ∈ G.dirichletInterior) : ind x = 1 := ite_eq_left hx
      have hind_neg {x} (hx : x ∉ G.dirichletInterior) : ind x = 0 := ite_eq_right hx
      change G.pEdgeEnergy 1 ind = 1
      rw [pEdgeEnergy_def, sum_edgeFinset_tadpoleGraph hi3 hin
        (fun x y ↦ |ind x - ind y| ^ (1 : ℝ)) (fun x y ↦ by rw [abs_sub_comm])]
      rw [sum_fin_eq_init_add_last (by omega : 1 ≤ n - 1)]
      dsimp only
      have h0 : (⟨0, by omega⟩ : Fin n) ∈ G.dirichletInterior :=
        mem_dirichletInterior_tadpoleGraph_mk hi3 hin (by omega)
      have hi1 : (⟨i - 1, by omega⟩ : Fin n) ∈ G.dirichletInterior :=
        mem_dirichletInterior_tadpoleGraph_mk hi3 hin (by omega)
      have hn2 : (⟨n - 2, by omega⟩ : Fin n) ∈ G.dirichletInterior :=
        mem_dirichletInterior_tadpoleGraph_mk hi3 hin (by omega)
      have hn1 : (⟨n - 1, by omega⟩ : Fin n) ∉ G.dirichletInterior := fun h ↦ by
        have := (mem_dirichletInterior_tadpoleGraph_iff hi3 hin).mp h
        change n - 1 < n - 1 at this; omega
      have hinit : ∑ k : Fin (n - 1 - 1),
          |ind ⟨k.1, by omega⟩ - ind ⟨k.1 + 1, by omega⟩| ^ (1 : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk := k.2
        rw [hind_pos (mem_dirichletInterior_tadpoleGraph_mk hi3 hin (by omega)),
          hind_pos (mem_dirichletInterior_tadpoleGraph_mk hi3 hin (by omega))]
        norm_num
      have ha : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hb : (⟨n - 1 - 1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hinit, zero_add, ha, hb, hind_pos h0, hind_pos hi1, hind_pos hn2, hind_neg hn1]
      norm_num
    have hle := G.dirichletCheeger_le hInt (Finset.Subset.refl _)
    rwa [hcut_real, hcast_card] at hle
  · refine G.le_dirichletCheeger hInt fun U hUne hUsub ↦ ?_
    have hU_card_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
    have hU_card_le : (U.card : ℝ) ≤ (n : ℝ) - 1 := by
      rw [← hcast_card]
      exact Nat.cast_le.mpr (Finset.card_le_card hUsub)
    obtain ⟨u, hu⟩ := hUne
    have hn1_not : (⟨n - 1, by omega⟩ : Fin n) ∉ U := fun h ↦ by
      have := (mem_dirichletInterior_tadpoleGraph_iff hi3 hin).mp (hUsub h)
      change n - 1 < n - 1 at this; omega
    obtain ⟨w⟩ := (tadpoleGraph_connected hi3 hin) u ⟨n - 1, by omega⟩
    obtain ⟨a, b, ha, hb, hadj⟩ := exists_adj_mem_notMem_of_walk (U : Set (Fin n)) w hu hn1_not
    have hcut_pos : 0 < G.edgeCutCount U := by
      rw [G.edgeCutCount_eq_card_filter, Finset.card_pos]
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, hadj⟩⟩
    have hcut_ge1 : (1 : ℝ) ≤ (G.edgeCutCount U : ℝ) := by exact_mod_cast hcut_pos
    exact div_le_div₀ (Nat.cast_nonneg _) hcut_ge1 hU_card_pos hU_card_le

end BoundaryInteriorAndCheeger

/-! ### 3. Maximum-in-Head Lemma and Eigenfunction Symmetry -/

section MaxInHeadAndSymmetry

/-- **Lemma `lem-max-in-head` (general weighted form)**: for `3 ≤ i < n`, `1 < p`, and interior-
positive weights `μ`, a positive first `(μ, p)`-Dirichlet eigenfunction of `tadpoleGraph n i`
cannot achieve its global maximum on the tail `{j : Fin n | i - 1 ≤ j.1}`. -/
theorem exists_lt_of_le_tail_tadpole {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n)
    {μ : Fin n → ℝ} (hμ : ∀ x ∈ (tadpoleGraph n i).dirichletInterior, 0 < μ x)
    {p : ℝ} (hp : 1 < p) {f : Fin n → ℝ}
    (heig : (tadpoleGraph n i).IsDirichletPEigenpair μ p
      ((tadpoleGraph n i).firstDirichletPEigenvalue μ p) f)
    (hf_pos : ∀ x ∈ (tadpoleGraph n i).dirichletInterior, 0 < f x)
    {j : Fin n} (hj : i - 1 ≤ j.1) : ∃ k : Fin n, f j < f k := by
  classical
  by_contra hnot
  push Not at hnot
  have hj_lt : j.1 < n - 1 := by
    by_contra hj_ge
    have hjB : j ∈ (tadpoleGraph n i).dirichletBoundary := by
      rw [dirichletBoundary_tadpoleGraph hi3 hin, Finset.mem_singleton]
      exact Fin.ext (by have := j.2; dsimp only; omega)
    have h0I := mem_dirichletInterior_tadpoleGraph_mk hi3 hin (by omega) (k := 0)
    have := hnot ⟨0, by omega⟩
    linarith [heig.1 j hjB, hf_pos ⟨0, by omega⟩ h0I]
  have hjI : j ∈ (tadpoleGraph n i).dirichletInterior :=
    (mem_dirichletInterior_tadpoleGraph_iff hi3 hin).mpr hj_lt
  have hfj_pos : 0 < f j := hf_pos j hjI
  let f' : Fin n → ℝ := fun k ↦ if k.1 ≤ j.1 then f j else f k
  have hf'_le {x : Fin n} (hx : x.1 ≤ j.1) : f' x = f j := ite_eq_left hx
  have hf'_gt {x : Fin n} (hx : ¬ x.1 ≤ j.1) : f' x = f x := ite_eq_right hx
  have hf'_mem : f' ∈ (tadpoleGraph n i).dirichletSpace := fun x hx ↦ by
    rw [dirichletBoundary_tadpoleGraph hi3 hin, Finset.mem_singleton] at hx
    have hxv : x.1 = n - 1 := congrArg Fin.val hx
    rw [hf'_gt (by omega)]
    exact heig.1 x
      (by rw [dirichletBoundary_tadpoleGraph hi3 hin, Finset.mem_singleton]; exact hx)
  have hf'_0 : f' ⟨0, by omega⟩ = f j := hf'_le (Nat.zero_le _)
  have hf'_ne : f' ≠ 0 := fun h0 ↦ by
    have h0' := congrFun h0 ⟨0, by omega⟩
    rw [hf'_0, Pi.zero_apply] at h0'
    linarith
  have hf_le_f' : ∀ k, f k ≤ f' k := fun k ↦ by
    by_cases hk : k.1 ≤ j.1
    · rw [hf'_le hk]; exact hnot k
    · rw [hf'_gt hk]
  have hf_nn := nonneg_of_dirichletSpace_of_interior_pos heig.1 hf_pos
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hN_le : pVertexNormPow μ p f ≤ pVertexNormPow μ p f' := by
    rw [pVertexNormPow_eq_sum_dirichletInterior μ hp_pos.ne' heig.1,
      pVertexNormPow_eq_sum_dirichletInterior μ hp_pos.ne' hf'_mem]
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (abs_rpow_le_of_nonneg (hf_nn k) (hf_le_f' k) hp_pos.le) (hμ k hk).le
  have hE_le : (tadpoleGraph n i).pEdgeEnergy p f' ≤ (tadpoleGraph n i).pEdgeEnergy p f := by
    rw [pEdgeEnergy_def, pEdgeEnergy_def,
      sum_edgeFinset_tadpoleGraph hi3 hin (fun x y ↦ |f' x - f' y| ^ p)
        (fun x y ↦ by rw [abs_sub_comm]),
      sum_edgeFinset_tadpoleGraph hi3 hin (fun x y ↦ |f x - f y| ^ p)
        (fun x y ↦ by rw [abs_sub_comm])]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
    · by_cases hk1 : k.1 + 1 ≤ j.1
      · rw [hf'_le (by change k.1 ≤ j.1; omega), hf'_le (by change k.1 + 1 ≤ j.1; omega),
          sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
        exact Real.rpow_nonneg (abs_nonneg _) p
      · by_cases hk0 : k.1 ≤ j.1
        · have heq : (⟨k.1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          rw [hf'_le (by change k.1 ≤ j.1; omega), hf'_gt (by change ¬ k.1 + 1 ≤ j.1; omega), heq]
        · rw [hf'_gt (by change ¬ k.1 ≤ j.1; omega), hf'_gt (by change ¬ k.1 + 1 ≤ j.1; omega)]
    · rw [hf'_le (by change 0 ≤ j.1; omega), hf'_le (by change i - 1 ≤ j.1; exact hj),
        sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
      exact Real.rpow_nonneg (abs_nonneg _) p
  have hN_pos : 0 < pVertexNormPow μ p f :=
    pVertexNormPow_pos_of_mem_dirichletSpace hμ hp_pos.ne' heig.1 heig.2.1
  have hR_le : (tadpoleGraph n i).pRayleigh μ p f' ≤ (tadpoleGraph n i).pRayleigh μ p f := by
    rw [pRayleigh_def, pRayleigh_def]
    exact div_le_div₀ ((tadpoleGraph n i).pEdgeEnergy_nonneg p f) hE_le hN_pos hN_le
  have hR_eq : (tadpoleGraph n i).pRayleigh μ p f' =
      (tadpoleGraph n i).firstDirichletPEigenvalue μ p :=
    le_antisymm (hR_le.trans_eq (heig.pRayleigh_eq hp_pos hμ))
      (firstDirichletPEigenvalue_le_pRayleigh_of_interior hμ hp_pos.ne' hf'_mem hf'_ne)
  have heig' := (tadpoleGraph n i).isDirichletPEigenpair_of_pRayleigh_eq_first hμ hp hf'_mem
    hf'_ne hR_eq
  have h0I := mem_dirichletInterior_tadpoleGraph_mk hi3 hin (by omega) (k := 0)
  have hcomb0 : (tadpoleGraph n i).combPLaplacian p f' ⟨0, by omega⟩ = 0 := by
    rw [combPLaplacian_def]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [mem_neighborFinset, tadpoleGraph_adj,
      show (⟨0, by omega⟩ : Fin n).1 = 0 from rfl] at hy
    have hy_le : y.1 ≤ j.1 := by
      rcases hy with (h | h) | ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> omega
    rw [hf'_0, hf'_le hy_le, sub_self, abs_zero, mul_zero]
  have heq0 := heig'.2.2 ⟨0, by omega⟩ h0I
  rw [hcomb0] at heq0
  have hlam_pos : 0 < (tadpoleGraph n i).firstDirichletPEigenvalue μ p :=
    firstDirichletPEigenvalue_pos (tadpoleGraph_connected hi3 hin)
      (dirichletBoundary_tadpoleGraph_nonempty hi3 hin)
      (dirichletInterior_tadpoleGraph_nonempty hi3 hin) hμ hp_pos
  have hrhs_pos : 0 < (tadpoleGraph n i).firstDirichletPEigenvalue μ p * μ ⟨0, by omega⟩ *
      (|f' ⟨0, by omega⟩| ^ (p - 2) * f' ⟨0, by omega⟩) := by
    refine mul_pos (mul_pos hlam_pos (hμ ⟨0, by omega⟩ h0I)) ?_
    rw [abs_rpow_mul_pos_iff, hf'_0]
    exact hfj_pos
  linarith

/-- **Lemma `lem-max-in-head` (unweighted specialization)**: a positive first
`(1, p)`-Dirichlet eigenfunction of `tadpoleGraph n i` (`3 ≤ i < n`, `1 < p`) does not achieve its
maximum on the tail. -/
theorem exists_lt_of_le_tail_tadpole_unweighted {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n)
    {p : ℝ} (hp : 1 < p) {f : Fin n → ℝ}
    (heig : (tadpoleGraph n i).IsDirichletPEigenpair (fun _ ↦ 1) p
      ((tadpoleGraph n i).dirichletPEigenvalue p) f)
    (hf_pos : ∀ x ∈ (tadpoleGraph n i).dirichletInterior, 0 < f x)
    {j : Fin n} (hj : i - 1 ≤ j.1) : ∃ k : Fin n, f j < f k :=
  exists_lt_of_le_tail_tadpole hi3 hin (fun _ _ ↦ zero_lt_one) hp
    (by rwa [← dirichletPEigenvalue_def]) hf_pos hj

/-- **Lemma `lem-max-in-head` (normalized specialization)**: a positive first normalized
Dirichlet eigenfunction of `tadpoleGraph n i` (`3 ≤ i < n`) does not achieve its maximum on the
tail. -/
theorem exists_lt_of_le_tail_tadpole_norm {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n)
    {f : Fin n → ℝ}
    (heig : (tadpoleGraph n i).IsDirichletPEigenpair
      (fun v ↦ ((tadpoleGraph n i).degree v : ℝ)) 2
      ((tadpoleGraph n i).normDirichletEigenvalue) f)
    (hf_pos : ∀ x ∈ (tadpoleGraph n i).dirichletInterior, 0 < f x)
    {j : Fin n} (hj : i - 1 ≤ j.1) : ∃ k : Fin n, f j < f k :=
  exists_lt_of_le_tail_tadpole hi3 hin
    (fun x _ ↦ Nat.cast_pos.mpr (tadpoleGraph_degree_pos hi3 hin x)) one_lt_two
    (by rwa [← normDirichletEigenvalue_def]) hf_pos hj

private lemma first_eigenfunction_comp_invol_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hInt : G.dirichletInterior.Nonempty)
    (e : G ≃g G) (he_invol : ∀ x : V, e (e x) = x) {μ : V → ℝ}
    (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) (hμsym : μ ∘ e = μ) {p : ℝ} (hp : 1 < p)
    {f : V → ℝ} (heig : G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) f)
    (x : V) : f (e x) = f x := by
  have heig_comp : G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) (f ∘ e) := by
    have h := (IsDirichletPEigenpair.iso e μ p (G.firstDirichletPEigenvalue μ p) f).mpr heig
    rwa [hμsym] at h
  obtain ⟨c, _, hc_smul⟩ := heig.eq_smul_of_first heig_comp hConn hμ hp
  obtain ⟨x₀, hx₀⟩ := hInt
  have hex₀ : e x₀ ∈ G.dirichletInterior := (e.mem_dirichletInterior_iff x₀).mpr hx₀
  have hfx₀_ne : f x₀ ≠ 0 := heig.ne_zero_of_mem_dirichletInterior_of_first hConn hμ hp hx₀
  have hc_pos : 0 < c := by
    rcases heig.pos_or_neg_on_dirichletInterior_of_first hConn hμ hp with hpos | hneg
    · have h1 := hpos (e x₀) hex₀
      have h2 := congrFun hc_smul x₀
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h2
      have h3 := hpos x₀ hx₀
      nlinarith
    · have h1 := hneg (e x₀) hex₀
      have h2 := congrFun hc_smul x₀
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h2
      have h3 := hneg x₀ hx₀
      nlinarith
  have hc_sq : c ^ 2 = 1 := by
    have h1 : f (e x₀) = c * f x₀ := congrFun hc_smul x₀
    have h2 : f (e (e x₀)) = c * f (e x₀) := congrFun hc_smul (e x₀)
    rw [he_invol x₀, h1] at h2
    have hfac : (c ^ 2 - 1) * f x₀ = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | hfx0
    · linarith
    · exact False.elim (hfx₀_ne hfx0)
  have hc1 : c = 1 := by nlinarith
  simpa [hc1] using congrFun hc_smul x

/-- Every first `(μ, p)`-Dirichlet eigenfunction on `tadpoleGraph n 4` (`4 < n`) with
head-flip symmetric weights satisfies `f 0 = f 2`. -/
theorem tadpoleGraph_four_eigenfunction_zero_eq_two {n : ℕ} (hn : 4 < n)
    {μ : Fin n → ℝ} (hμ : ∀ x ∈ (tadpoleGraph n 4).dirichletInterior, 0 < μ x)
    (hμsym : μ ∘ tadpoleHeadFlip n hn = μ) {p : ℝ} (hp : 1 < p) {f : Fin n → ℝ}
    (heig : (tadpoleGraph n 4).IsDirichletPEigenpair μ p
      ((tadpoleGraph n 4).firstDirichletPEigenvalue μ p) f) :
    f ⟨0, by omega⟩ = f ⟨2, by omega⟩ := by
  have heq := first_eigenfunction_comp_invol_eq
    (tadpoleGraph_connected (by omega) hn)
    (dirichletInterior_tadpoleGraph_nonempty (by omega) hn)
    (tadpoleHeadFlip n hn)
    (fun v ↦ by
      rw [tadpoleHeadFlip_apply]
      by_cases h0 : v.1 = 0 <;> by_cases h2 : v.1 = 2 <;>
        simp [h0, h2, tadpoleHeadFlip_apply, Fin.ext_iff])
    hμ hμsym hp heig ⟨0, by omega⟩
  simpa [tadpoleHeadFlip_zero] using heq.symm

/-- Every first `(μ, p)`-Dirichlet eigenfunction on `pathGraph n` (`3 ≤ n`) with reversal-
symmetric weights satisfies `f v = f v.rev`. -/
theorem pathGraph_eigenfunction_rev {n : ℕ} (hn : 3 ≤ n)
    {μ : Fin n → ℝ} (hμ : ∀ x ∈ (pathGraph n).dirichletInterior, 0 < μ x)
    (hμsym : μ ∘ TauCeti.pathGraphRevIso n = μ) {p : ℝ} (hp : 1 < p) {f : Fin n → ℝ}
    (heig : (pathGraph n).IsDirichletPEigenpair μ p
      ((pathGraph n).firstDirichletPEigenvalue μ p) f) (v : Fin n) :
    f v = f v.rev := by
  have heq := first_eigenfunction_comp_invol_eq
    (connected_pathGraph.mpr (by omega))
    (dirichletInterior_pathGraph_nonempty hn)
    (TauCeti.pathGraphRevIso n)
    (fun x ↦ by simp [TauCeti.pathGraphRevIso_apply])
    hμ hμsym hp heig v
  simpa [TauCeti.pathGraphRevIso_apply] using heq.symm

end MaxInHeadAndSymmetry

/-! ### 4. Comparison of `T_{n,3}` and `T_{n,4}` (`lem-comparison-tadpole`) -/

section ComparisonTadpole

private lemma neighborFinset_tadpoleGraph_four_zero {n : ℕ} (hn : 4 < n) :
    (tadpoleGraph n 4).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩, ⟨3, by omega⟩} := by
  ext y
  simp only [mem_neighborFinset, tadpoleGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  constructor
  · rintro ((h | h) | ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩) <;> omega
  · rintro (h | h)
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inr ⟨by omega, hn, Or.inl ⟨trivial, by omega⟩⟩

private lemma pVertexNormPow_tadpole_four_le_three {n : ℕ} (hn : 5 ≤ n)
    {μ₄ μ₃ : Fin n → ℝ} (hμ₃ : ∀ x ∈ (tadpoleGraph n 3).dirichletInterior, 0 < μ₃ x)
    (hμ_eq : ∀ v : Fin n, v.1 ≠ 2 → v.1 ≠ 3 → μ₄ v ≤ μ₃ v)
    (hμ_neck_le : μ₄ ⟨2, by omega⟩ ≤ μ₃ ⟨2, by omega⟩)
    (hμ_neck_sum : μ₄ ⟨2, by omega⟩ + μ₄ ⟨3, by omega⟩ ≤ μ₃ ⟨2, by omega⟩ + μ₃ ⟨3, by omega⟩)
    {p : ℝ} (hp_pos : 0 < p) {f f' : Fin n → ℝ}
    (hf_mem : f ∈ (tadpoleGraph n 4).dirichletSpace)
    (hf'_mem : f' ∈ (tadpoleGraph n 3).dirichletSpace)
    (hf_nn : ∀ v, 0 ≤ f v) (hf_le : ∀ v : Fin n, v.1 ≠ 2 → v.1 ≠ 3 → f v ≤ f' v)
    (hf2 : f' ⟨2, by omega⟩ = f ⟨2, by omega⟩)
    (hf3 : f' ⟨3, by omega⟩ = f ⟨3, by omega⟩)
    (hf32 : f ⟨3, by omega⟩ ≤ f ⟨2, by omega⟩) :
    pVertexNormPow μ₄ p f ≤ pVertexNormPow μ₃ p f' := by
  rw [pVertexNormPow_eq_sum_dirichletInterior μ₄ hp_pos.ne' hf_mem,
    pVertexNormPow_eq_sum_dirichletInterior μ₃ hp_pos.ne' hf'_mem,
    sum_dirichletInterior_tadpoleGraph (by omega) (by omega),
    sum_dirichletInterior_tadpoleGraph (by omega) (by omega),
    sum_fin_split_head (n - 1) 4 (n - 5) (by omega),
    sum_fin_split_head (n - 1) 4 (n - 5) (by omega)]
  refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ ?_)
  · rw [sum_fin_four, sum_fin_four]
    dsimp only
    have h0 := mul_le_mul (hμ_eq ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
      (abs_rpow_le_of_nonneg (hf_nn _)
        (hf_le ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)) hp_pos.le)
      (Real.rpow_nonneg (abs_nonneg _) p)
      (hμ₃ _ (mem_dirichletInterior_tadpoleGraph_mk (by omega) (by omega) (by omega))).le
    have h1 := mul_le_mul (hμ_eq ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
      (abs_rpow_le_of_nonneg (hf_nn _)
        (hf_le ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)) hp_pos.le)
      (Real.rpow_nonneg (abs_nonneg _) p)
      (hμ₃ _ (mem_dirichletInterior_tadpoleGraph_mk (by omega) (by omega) (by omega))).le
    have hba : |f ⟨3, by omega⟩| ^ p ≤ |f ⟨2, by omega⟩| ^ p :=
      abs_rpow_le_of_nonneg (hf_nn _) hf32 hp_pos.le
    have hd1 : 0 ≤ μ₃ ⟨2, by omega⟩ - μ₄ ⟨2, by omega⟩ := sub_nonneg.mpr hμ_neck_le
    have hd2 : 0 ≤ (μ₃ ⟨2, by omega⟩ + μ₃ ⟨3, by omega⟩) -
        (μ₄ ⟨2, by omega⟩ + μ₄ ⟨3, by omega⟩) := sub_nonneg.mpr hμ_neck_sum
    have hd3 : 0 ≤ |f ⟨2, by omega⟩| ^ p - |f ⟨3, by omega⟩| ^ p := sub_nonneg.mpr hba
    have hd4 : 0 ≤ |f ⟨3, by omega⟩| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    have h23 : μ₄ ⟨2, by omega⟩ * |f ⟨2, by omega⟩| ^ p +
          μ₄ ⟨3, by omega⟩ * |f ⟨3, by omega⟩| ^ p ≤
        μ₃ ⟨2, by omega⟩ * |f' ⟨2, by omega⟩| ^ p +
          μ₃ ⟨3, by omega⟩ * |f' ⟨3, by omega⟩| ^ p := by
      rw [hf2, hf3]
      nlinarith
    linarith [h0, h1, h23]
  · dsimp only
    have hk := k.2
    have hμk := hμ_eq ⟨4 + k.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have hfk := abs_rpow_le_of_nonneg (hf_nn _)
      (hf_le ⟨4 + k.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)) hp_pos.le
    have hμk3 := hμ₃ ⟨4 + k.1, by omega⟩
      (mem_dirichletInterior_tadpoleGraph_mk (by omega) (by omega) (by omega))
    exact mul_le_mul hμk hfk (Real.rpow_nonneg (abs_nonneg _) p) hμk3.le

/-- General weighted form of `lem-comparison-tadpole` (`5 ≤ n`, `1 < p`): under the structural
weight comparison between `T_{n,4}` and `T_{n,3}`, `λ_{1,p}(T_{n,3}, μ₃) < λ_{1,p}(T_{n,4}, μ₄)`.
-/
theorem firstDirichletPEigenvalue_tadpoleGraph_three_lt_four {n : ℕ} (hn : 5 ≤ n)
    {μ₄ μ₃ : Fin n → ℝ}
    (hμ₄_pos : ∀ x ∈ (tadpoleGraph n 4).dirichletInterior, 0 < μ₄ x)
    (hμ₃_pos : ∀ x ∈ (tadpoleGraph n 3).dirichletInterior, 0 < μ₃ x)
    (hμ₄_sym : μ₄ ∘ tadpoleHeadFlip n (by omega) = μ₄)
    (hμ_eq : ∀ v : Fin n, v.1 ≠ 2 → v.1 ≠ 3 → μ₄ v ≤ μ₃ v)
    (hμ_neck_le : μ₄ ⟨2, by omega⟩ ≤ μ₃ ⟨2, by omega⟩)
    (hμ_neck_sum : μ₄ ⟨2, by omega⟩ + μ₄ ⟨3, by omega⟩ ≤
      μ₃ ⟨2, by omega⟩ + μ₃ ⟨3, by omega⟩)
    {p : ℝ} (hp : 1 < p) :
    (tadpoleGraph n 3).firstDirichletPEigenvalue μ₃ p <
      (tadpoleGraph n 4).firstDirichletPEigenvalue μ₄ p := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp
  obtain ⟨f, heig, hf_pos⟩ := (tadpoleGraph n 4).exists_pos_firstDirichletPEigenfunction
    (tadpoleGraph_connected (by omega) (by omega))
    (dirichletInterior_tadpoleGraph_nonempty (by omega) (by omega)) hμ₄_pos hp
  have hf02 : f ⟨0, by omega⟩ = f ⟨2, by omega⟩ :=
    tadpoleGraph_four_eigenfunction_zero_eq_two (by omega) hμ₄_pos hμ₄_sym hp heig
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hm_lt3 : m.1 < 3 := by
    by_contra hm_ge
    obtain ⟨k, hk⟩ := exists_lt_of_le_tail_tadpole (by omega) (by omega) hμ₄_pos hp heig hf_pos
      (j := m) (by omega)
    exact absurd hk (not_lt.mpr (hm_max k (Finset.mem_univ k)))
  have hf_nn := nonneg_of_dirichletSpace_of_interior_pos heig.1 hf_pos
  have h0I4 := mem_dirichletInterior_tadpoleGraph_mk (by omega) (by omega) (by omega)
    (n := n) (i := 4) (k := 0)
  have h2I4 := mem_dirichletInterior_tadpoleGraph_mk (by omega) (by omega) (by omega)
    (n := n) (i := 4) (k := 2)
  have h2I3 := mem_dirichletInterior_tadpoleGraph_mk (by omega) (by omega) (by omega)
    (n := n) (i := 3) (k := 2)
  by_cases hcaseA : ∀ k : Fin n, f k ≤ f ⟨2, by omega⟩
  · let f' : Fin n → ℝ := fun k ↦ if k.1 < 2 then f ⟨2, by omega⟩ else f k
    have hf'_lt {x : Fin n} (hx : x.1 < 2) : f' x = f ⟨2, by omega⟩ := ite_eq_left hx
    have hf'_ge {x : Fin n} (hx : ¬ x.1 < 2) : f' x = f x := ite_eq_right hx
    have hf'_mem : f' ∈ (tadpoleGraph n 3).dirichletSpace := fun x hx ↦ by
      rw [dirichletBoundary_tadpoleGraph (by omega) (by omega), Finset.mem_singleton] at hx
      have hxv : x.1 = n - 1 := congrArg Fin.val hx
      rw [hf'_ge (by omega)]
      exact heig.1 x (by
        rw [dirichletBoundary_tadpoleGraph (by omega) (by omega), Finset.mem_singleton]; exact hx)
    have hf'_pos : ∀ x ∈ (tadpoleGraph n 3).dirichletInterior, 0 < f' x := fun x hx ↦ by
      by_cases hx2 : x.1 < 2
      · rw [hf'_lt hx2]; exact hf_pos ⟨2, by omega⟩ h2I4
      · rw [hf'_ge hx2]
        rw [mem_dirichletInterior_tadpoleGraph_iff (by omega) (by omega)] at hx
        exact hf_pos x ((mem_dirichletInterior_tadpoleGraph_iff (by omega) (by omega)).mpr hx)
    have hf'_ne : f' ≠ 0 := fun h0 ↦ by
      have h0' := congrFun h0 ⟨2, by omega⟩
      rw [Pi.zero_apply] at h0'
      linarith [hf'_pos ⟨2, by omega⟩ h2I3]
    have hE_le : (tadpoleGraph n 3).pEdgeEnergy p f' ≤ (tadpoleGraph n 4).pEdgeEnergy p f := by
      rw [pEdgeEnergy_def, pEdgeEnergy_def,
        sum_edgeFinset_tadpoleGraph (by omega) (by omega) (fun x y ↦ |f' x - f' y| ^ p)
          (fun x y ↦ by rw [abs_sub_comm]),
        sum_edgeFinset_tadpoleGraph (by omega) (by omega) (fun x y ↦ |f x - f y| ^ p)
          (fun x y ↦ by rw [abs_sub_comm])]
      refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
      · by_cases hk1 : k.1 + 1 < 2
        · rw [hf'_lt (by change k.1 < 2; omega), hf'_lt (by change k.1 + 1 < 2; omega),
            sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
          exact Real.rpow_nonneg (abs_nonneg _) p
        · by_cases hk0 : k.1 < 2
          · have hk_eq : (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hf'_lt (by change k.1 < 2; omega), hf'_ge (by change ¬ k.1 + 1 < 2; omega),
              hk_eq, sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
            exact Real.rpow_nonneg (abs_nonneg _) p
          · rw [hf'_ge (by change ¬ k.1 < 2; omega), hf'_ge (by change ¬ k.1 + 1 < 2; omega)]
      · rw [hf'_lt (by change (0 : ℕ) < 2; omega), hf'_ge (by change ¬ 3 - 1 < 2; omega),
          show (⟨3 - 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ from rfl,
          sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
        exact Real.rpow_nonneg (abs_nonneg _) p
    have hN_le := pVertexNormPow_tadpole_four_le_three hn hμ₃_pos hμ_eq hμ_neck_le hμ_neck_sum
      hp_pos heig.1 hf'_mem hf_nn (fun v _ _ ↦ by
        by_cases hv : v.1 < 2
        · rw [hf'_lt hv]; exact hcaseA v
        · rw [hf'_ge hv])
      (hf'_ge (by dsimp only; omega)) (hf'_ge (by dsimp only; omega)) (hcaseA ⟨3, by omega⟩)
    refine first_lt_of_pEdgeEnergy_le_of_ne hμ₃_pos hμ₄_pos hp_pos heig hf'_mem hf'_ne
      hE_le hN_le fun heq ↦ ?_
    have heig' := (tadpoleGraph n 3).isDirichletPEigenpair_of_pRayleigh_eq_first hμ₃_pos hp
      hf'_mem hf'_ne heq
    obtain ⟨k, hk⟩ := exists_lt_of_le_tail_tadpole (by omega) (by omega) hμ₃_pos hp heig' hf'_pos
      (j := ⟨2, by omega⟩) (by dsimp only; omega)
    have hf'2 : f' ⟨2, by omega⟩ = f ⟨2, by omega⟩ := hf'_ge (by dsimp only; omega)
    have hk_le : f' k ≤ f' ⟨2, by omega⟩ := by
      rw [hf'2]
      by_cases hk2 : k.1 < 2
      · rw [hf'_lt hk2]
      · rw [hf'_ge hk2]; exact hcaseA k
    linarith
  · push Not at hcaseA
    obtain ⟨kmax, hkmax⟩ := hcaseA
    have hm1 : m.1 = 1 := by
      have h1 : f ⟨2, by omega⟩ < f m := hkmax.trans_le (hm_max kmax (Finset.mem_univ kmax))
      have hm_ne2 : m.1 ≠ 2 := fun h ↦ by
        have hm_eq : m = ⟨2, by omega⟩ := Fin.ext h
        rw [hm_eq] at h1; exact lt_irrefl _ h1
      have hm_ne0 : m.1 ≠ 0 := fun h ↦ by
        have hm_eq : m = ⟨0, by omega⟩ := Fin.ext h
        rw [hm_eq, hf02] at h1; exact lt_irrefl _ h1
      omega
    have hf01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := by
      have hm1_eq : m = ⟨1, by omega⟩ := Fin.ext hm1
      rw [hf02, ← hm1_eq]
      exact hkmax.trans_le (hm_max kmax (Finset.mem_univ kmax))
    have hlam4_pos : 0 < (tadpoleGraph n 4).firstDirichletPEigenvalue μ₄ p :=
      firstDirichletPEigenvalue_pos (tadpoleGraph_connected (by omega) (by omega))
        (dirichletBoundary_tadpoleGraph_nonempty (by omega) (by omega))
        (dirichletInterior_tadpoleGraph_nonempty (by omega) (by omega)) hμ₄_pos hp_pos
    have hcomb0 : (tadpoleGraph n 4).combPLaplacian p f ⟨0, by omega⟩ =
        |f ⟨0, by omega⟩ - f ⟨1, by omega⟩| ^ (p - 2) * (f ⟨0, by omega⟩ - f ⟨1, by omega⟩) +
        |f ⟨0, by omega⟩ - f ⟨3, by omega⟩| ^ (p - 2) * (f ⟨0, by omega⟩ - f ⟨3, by omega⟩) := by
      rw [combPLaplacian_def, neighborFinset_tadpoleGraph_four_zero (by omega),
        Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
    have heq0 := heig.2.2 ⟨0, by omega⟩ h0I4
    have hrhs_pos : 0 < (tadpoleGraph n 4).firstDirichletPEigenvalue μ₄ p * μ₄ ⟨0, by omega⟩ *
        (|f ⟨0, by omega⟩| ^ (p - 2) * f ⟨0, by omega⟩) := by
      refine mul_pos (mul_pos hlam4_pos (hμ₄_pos ⟨0, by omega⟩ h0I4)) ?_
      rw [abs_rpow_mul_pos_iff]; exact hf_pos ⟨0, by omega⟩ h0I4
    have hterm1_neg :
        |f ⟨0, by omega⟩ - f ⟨1, by omega⟩| ^ (p - 2) * (f ⟨0, by omega⟩ - f ⟨1, by omega⟩) < 0 :=
      abs_rpow_mul_neg_of_neg (sub_neg.mpr hf01)
    have hterm3_pos :
        0 < |f ⟨0, by omega⟩ - f ⟨3, by omega⟩| ^ (p - 2) * (f ⟨0, by omega⟩ - f ⟨3, by omega⟩) :=
      by linarith [hcomb0, heq0]
    rw [abs_rpow_mul_pos_iff, sub_pos] at hterm3_pos
    have hf32 : f ⟨3, by omega⟩ < f ⟨2, by omega⟩ := hf02 ▸ hterm3_pos
    have hf_mem3 : f ∈ (tadpoleGraph n 3).dirichletSpace := fun x hx ↦ by
      rw [dirichletBoundary_tadpoleGraph (by omega) (by omega), Finset.mem_singleton] at hx
      exact heig.1 x (by
        rw [dirichletBoundary_tadpoleGraph (by omega) (by omega), Finset.mem_singleton]; exact hx)
    have hE_lt : (tadpoleGraph n 3).pEdgeEnergy p f < (tadpoleGraph n 4).pEdgeEnergy p f := by
      rw [pEdgeEnergy_def, pEdgeEnergy_def,
        sum_edgeFinset_tadpoleGraph (by omega) (by omega) (fun x y ↦ |f x - f y| ^ p)
          (fun x y ↦ by rw [abs_sub_comm]),
        sum_edgeFinset_tadpoleGraph (by omega) (by omega) (fun x y ↦ |f x - f y| ^ p)
          (fun x y ↦ by rw [abs_sub_comm])]
      have hzero : |f ⟨0, by omega⟩ - f ⟨3 - 1, by omega⟩| ^ p = 0 := by
        change |f ⟨0, by omega⟩ - f ⟨2, by omega⟩| ^ p = 0
        rw [hf02, sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
      have hpos : 0 < |f ⟨0, by omega⟩ - f ⟨4 - 1, by omega⟩| ^ p :=
        Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hterm3_pos.ne')) p
      linarith
    have hN_le := pVertexNormPow_tadpole_four_le_three hn hμ₃_pos hμ_eq hμ_neck_le hμ_neck_sum
      hp_pos heig.1 hf_mem3 hf_nn (fun _ _ _ ↦ le_rfl) rfl rfl hf32.le
    exact first_lt_of_pEdgeEnergy_lt hμ₃_pos hμ₄_pos hp_pos heig hf_mem3 heig.2.1 hE_lt hN_le

/-- **Lemma `lem-comparison-tadpole` (unweighted)**: for `5 ≤ n` and `1 < p`,
`λ_{1,p}(T_{n,3}) < λ_{1,p}(T_{n,4})`. -/
theorem dirichletPEigenvalue_tadpoleGraph_three_lt_four {n : ℕ} (hn : 5 ≤ n)
    {p : ℝ} (hp : 1 < p) :
    (tadpoleGraph n 3).dirichletPEigenvalue p < (tadpoleGraph n 4).dirichletPEigenvalue p := by
  rw [dirichletPEigenvalue_def, dirichletPEigenvalue_def]
  exact firstDirichletPEigenvalue_tadpoleGraph_three_lt_four hn
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) rfl
    (fun _ _ _ ↦ le_rfl) le_rfl le_rfl hp

/-- **Lemma `lem-comparison-tadpole` (normalized)**: for `5 ≤ n`,
`λ̃₁(T_{n,3}) < λ̃₁(T_{n,4})`. -/
theorem normDirichletEigenvalue_tadpoleGraph_three_lt_four {n : ℕ} (hn : 5 ≤ n) :
    (tadpoleGraph n 3).normDirichletEigenvalue < (tadpoleGraph n 4).normDirichletEigenvalue := by
  rw [normDirichletEigenvalue_def, normDirichletEigenvalue_def]
  have h4 := degree_tadpoleGraph_real (n := n) (i := 4) (by omega) (by omega)
  have h3 := degree_tadpoleGraph_real (n := n) (i := 3) (by omega) (by omega)
  have h4_2 : ((tadpoleGraph n 4).degree ⟨2, by omega⟩ : ℝ) = 2 := by
    rw [h4]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have h4_3 : ((tadpoleGraph n 4).degree ⟨3, by omega⟩ : ℝ) = 3 := by
    rw [h4]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have h3_2 : ((tadpoleGraph n 3).degree ⟨2, by omega⟩ : ℝ) = 3 := by
    rw [h3]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have h3_3 : ((tadpoleGraph n 3).degree ⟨3, by omega⟩ : ℝ) = 2 := by
    rw [h3]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine firstDirichletPEigenvalue_tadpoleGraph_three_lt_four hn
    (fun x _ ↦ Nat.cast_pos.mpr (tadpoleGraph_degree_pos (by omega) (by omega) x))
    (fun x _ ↦ Nat.cast_pos.mpr (tadpoleGraph_degree_pos (by omega) (by omega) x))
    (tadpoleGraph_four_degree_comp_headFlip (by omega))
    (fun v hv2 hv3 ↦ by
      rw [h4 v, h3 v]
      by_cases hv : v.1 = n - 1
      · rw [ite_eq_left hv, ite_eq_left hv]
      · rw [ite_eq_right hv, ite_eq_right hv,
          ite_eq_right (by omega), ite_eq_right (by omega)])
    (by linarith [h4_2, h3_2]) (by linarith [h4_2, h4_3, h3_2, h3_3]) one_lt_two

end ComparisonTadpole

/-! ### 5. Comparison of `T_{n,3}`, `P_{n+1}`, and `P_n` (`lem-comparison-path`) -/

section ComparisonPath

private lemma neighborFinset_pathGraph_interior {n k : ℕ} (hk0 : 0 < k) (hkn : k + 1 < n) :
    (pathGraph n).neighborFinset ⟨k, by omega⟩ = {⟨k - 1, by omega⟩, ⟨k + 1, hkn⟩} := by
  ext y
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  omega

/-- Monotonicity along the first half of `pathGraph (n + 1)` (`n ≥ 4`) for a positive first
`(μ, p)`-Dirichlet eigenfunction with reversal-symmetric weights: `g k < g (k + 1)` for all
`k < n / 2`. -/
theorem pathGraph_succ_eigenfunction_strictMono_half {n : ℕ} (hn : 4 ≤ n)
    {μ : Fin (n + 1) → ℝ} (hμ : ∀ x ∈ (pathGraph (n + 1)).dirichletInterior, 0 < μ x)
    (hμsym : μ ∘ TauCeti.pathGraphRevIso (n + 1) = μ) {p : ℝ} (hp : 1 < p)
    {g : Fin (n + 1) → ℝ}
    (heig : (pathGraph (n + 1)).IsDirichletPEigenpair μ p
      ((pathGraph (n + 1)).firstDirichletPEigenvalue μ p) g)
    (hg_pos : ∀ x ∈ (pathGraph (n + 1)).dirichletInterior, 0 < g x)
    {k : ℕ} (hk : k < n / 2) :
    g ⟨k, by omega⟩ < g ⟨k + 1, by omega⟩ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hrev : ∀ i : ℕ, (hi : i < n + 1) → g ⟨i, hi⟩ = g ⟨n - i, by omega⟩ := fun i hi ↦ by
    have h := pathGraph_eigenfunction_rev (by omega : 3 ≤ n + 1) hμ hμsym hp heig ⟨i, hi⟩
    have hrev_eq : (⟨i, hi⟩ : Fin (n + 1)).rev = ⟨n - i, by omega⟩ := by
      ext; simp [Fin.val_rev]
    rwa [hrev_eq] at h
  have hlam_pos : 0 < (pathGraph (n + 1)).firstDirichletPEigenvalue μ p :=
    firstDirichletPEigenvalue_pos (connected_pathGraph.mpr (by omega))
      (dirichletBoundary_pathGraph_nonempty (by omega))
      (dirichletInterior_pathGraph_nonempty (by omega)) hμ hp_pos
  let m : ℕ := n / 2
  have hm2 : 2 ≤ m := by omega
  have hmn : m < n := by omega
  have hstep_mid : g ⟨m - 1, by omega⟩ < g ⟨m, by omega⟩ := by
    have hmI := mem_dirichletInterior_pathGraph_succ_mk (by omega : 2 ≤ n) (by omega : 0 < m) hmn
    have hcomb := heig.2.2 ⟨m, by omega⟩ hmI
    rw [combPLaplacian_def, neighborFinset_pathGraph_interior (by omega) (by omega),
      Finset.sum_pair (by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega)] at hcomb
    have hrhs_pos : 0 < (pathGraph (n + 1)).firstDirichletPEigenvalue μ p * μ ⟨m, by omega⟩ *
        (|g ⟨m, by omega⟩| ^ (p - 2) * g ⟨m, by omega⟩) := by
      refine mul_pos (mul_pos hlam_pos (hμ ⟨m, by omega⟩ hmI)) ?_
      rw [abs_rpow_mul_pos_iff]; exact hg_pos ⟨m, by omega⟩ hmI
    have hLHS_pos :
        0 < |g ⟨m, by omega⟩ - g ⟨m - 1, by omega⟩| ^ (p - 2) *
          (g ⟨m, by omega⟩ - g ⟨m - 1, by omega⟩) +
          |g ⟨m, by omega⟩ - g ⟨m + 1, by omega⟩| ^ (p - 2) *
            (g ⟨m, by omega⟩ - g ⟨m + 1, by omega⟩) := by linarith
    rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
    · have hmt : m = t := by omega
      have hsym_eq : g ⟨m + 1, by omega⟩ = g ⟨m - 1, by omega⟩ := by
        rw [hrev (m + 1) (by omega)]
        congr 1; ext; dsimp only; omega
      rw [hsym_eq] at hLHS_pos
      have hpos1 : 0 < |g ⟨m, by omega⟩ - g ⟨m - 1, by omega⟩| ^ (p - 2) *
          (g ⟨m, by omega⟩ - g ⟨m - 1, by omega⟩) := by linarith
      rwa [abs_rpow_mul_pos_iff, sub_pos] at hpos1
    · have hmt : m = t := by omega
      have hsym_eq : g ⟨m + 1, by omega⟩ = g ⟨m, by omega⟩ := by
        rw [hrev (m + 1) (by omega)]
        congr 1; ext; dsimp only; omega
      rw [hsym_eq, sub_self, mul_zero, add_zero, abs_rpow_mul_pos_iff, sub_pos] at hLHS_pos
      exact hLHS_pos
  have hdown : ∀ d : ℕ, d ≤ m - 1 →
      g ⟨m - d - 1, by omega⟩ < g ⟨m - d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; simpa using hstep_mid
    | succ d ih =>
      intro hd
      have hih := ih (by omega)
      let j : ℕ := m - d - 1
      have hj0 : 0 < j := by dsimp only [j]; omega
      have hjn : j < n := by dsimp only [j]; omega
      have hjI := mem_dirichletInterior_pathGraph_succ_mk (by omega : 2 ≤ n) hj0 hjn
      have hcomb := heig.2.2 ⟨j, by omega⟩ hjI
      rw [combPLaplacian_def, neighborFinset_pathGraph_interior hj0 (by omega),
        Finset.sum_pair (by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega)] at hcomb
      have hrhs_pos : 0 < (pathGraph (n + 1)).firstDirichletPEigenvalue μ p * μ ⟨j, by omega⟩ *
          (|g ⟨j, by omega⟩| ^ (p - 2) * g ⟨j, by omega⟩) := by
        refine mul_pos (mul_pos hlam_pos (hμ ⟨j, by omega⟩ hjI)) ?_
        rw [abs_rpow_mul_pos_iff]; exact hg_pos ⟨j, by omega⟩ hjI
      have hlt_next : g ⟨j, by omega⟩ < g ⟨j + 1, by omega⟩ := by
        have h1 : (⟨j, by omega⟩ : Fin (n + 1)) = ⟨m - d - 1, by omega⟩ := rfl
        have h2 : (⟨j + 1, by omega⟩ : Fin (n + 1)) = ⟨m - d, by omega⟩ :=
          Fin.ext (by dsimp only [j]; omega)
        rwa [h1, h2]
      have hterm2_neg := abs_rpow_mul_neg_of_neg (p := p) (sub_neg.mpr hlt_next)
      have hterm1_pos : 0 < |g ⟨j, by omega⟩ - g ⟨j - 1, by omega⟩| ^ (p - 2) *
          (g ⟨j, by omega⟩ - g ⟨j - 1, by omega⟩) := by linarith
      rw [abs_rpow_mul_pos_iff, sub_pos] at hterm1_pos
      have h3 : (⟨j - 1, by omega⟩ : Fin (n + 1)) = ⟨m - (d + 1) - 1, by omega⟩ :=
        Fin.ext (by dsimp only [j]; omega)
      have h4 : (⟨j, by omega⟩ : Fin (n + 1)) = ⟨m - (d + 1), by omega⟩ :=
        Fin.ext (by dsimp only [j]; omega)
      rwa [← h3, ← h4]
  have hres := hdown (m - 1 - k) (by omega)
  have h1 : (⟨m - (m - 1 - k) - 1, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have h2 : (⟨m - (m - 1 - k), by omega⟩ : Fin (n + 1)) = ⟨k + 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rwa [h1, h2] at hres

/-- General weighted form of the path-inclusion inequality (`3 ≤ n`, `1 < p`):
`λ_{1,p}(P_{n+1}, μ') < λ_{1,p}(P_n, μ)` whenever `μ x ≤ μ' (x + 1)` on
`(pathGraph n).dirichletInterior`. -/
theorem firstDirichletPEigenvalue_pathGraph_succ_lt {n : ℕ} (hn : 3 ≤ n)
    {μ : Fin n → ℝ} {μ' : Fin (n + 1) → ℝ}
    (hμ : ∀ x ∈ (pathGraph n).dirichletInterior, 0 < μ x)
    (hμ' : ∀ x ∈ (pathGraph (n + 1)).dirichletInterior, 0 < μ' x)
    (hμ_le : ∀ x ∈ (pathGraph n).dirichletInterior, μ x ≤ μ' ⟨x.1 + 1, by omega⟩)
    {p : ℝ} (hp : 1 < p) :
    (pathGraph (n + 1)).firstDirichletPEigenvalue μ' p <
      (pathGraph n).firstDirichletPEigenvalue μ p := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp
  obtain ⟨f, heig, hf_pos⟩ := (pathGraph n).exists_pos_firstDirichletPEigenfunction
    (connected_pathGraph.mpr (by omega)) (dirichletInterior_pathGraph_nonempty hn) hμ hp
  let f' : Fin (n + 1) → ℝ := fun k ↦ if h : k.1 = 0 then 0 else f ⟨k.1 - 1, by omega⟩
  have hf'_0 {x : Fin (n + 1)} (hx : x.1 = 0) : f' x = 0 := dite_eq_left hx
  have hf'_pos {x : Fin (n + 1)} (hx : x.1 ≠ 0) :
      f' x = f ⟨x.1 - 1, by omega⟩ := dite_eq_right hx
  have hf'_mem : f' ∈ (pathGraph (n + 1)).dirichletSpace := fun x hx ↦ by
    rw [dirichletBoundary_pathGraph (by omega), Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | hxn
    · exact hf'_0 rfl
    · have hxv : x.1 = n := by have := congrArg Fin.val hxn; dsimp only at this; omega
      have hxb : (⟨x.1 - 1, by omega⟩ : Fin n) ∈ (pathGraph n).dirichletBoundary := by
        rw [dirichletBoundary_pathGraph hn, Finset.mem_insert, Finset.mem_singleton]
        right; exact Fin.ext (by dsimp only; omega)
      rw [hf'_pos (by omega), heig.1 _ hxb]
  have h1I' := mem_dirichletInterior_pathGraph_succ_mk (by omega : 2 ≤ n) Nat.one_pos (by omega)
  have h1I := mem_dirichletInterior_pathGraph_mk hn Nat.one_pos (by omega)
  have hf'_ne : f' ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 ⟨2, by omega⟩
    rw [hf'_pos (by dsimp only; omega), Pi.zero_apply] at h2
    have h1eq : (⟨2 - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := rfl
    rw [h1eq] at h2
    linarith [hf_pos ⟨1, by omega⟩ h1I]
  have hf0 : f ⟨0, by omega⟩ = 0 :=
    heig.1 ⟨0, by omega⟩ (by rw [dirichletBoundary_pathGraph hn]; simp)
  have hE_eq : (pathGraph (n + 1)).pEdgeEnergy p f' = (pathGraph n).pEdgeEnergy p f := by
    rw [pEdgeEnergy_def, pEdgeEnergy_def,
      sum_edgeFinset_pathGraph_succ n (fun x y ↦ |f' x - f' y| ^ p)
        (fun x y ↦ by rw [abs_sub_comm]),
      sum_edgeFinset_pathGraph (n := n) (fun x y ↦ |f x - f y| ^ p)
        (fun x y ↦ by rw [abs_sub_comm]),
      sum_fin_split_head n 1 (n - 1) (by omega), sum_fin_one]
    dsimp only
    have hfirst0 : |f' ⟨0, by omega⟩ - f' ⟨0 + 1, by omega⟩| ^ p = 0 := by
      rw [hf'_0 rfl, hf'_pos (by dsimp only; omega),
        show (⟨0 + 1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from rfl,
        hf0, sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
    rw [hfirst0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hf'_pos (by dsimp only; omega), hf'_pos (by dsimp only; omega)]
    have hA : (⟨1 + k.1 - 1, by omega⟩ : Fin n) = ⟨k.1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hB : (⟨1 + k.1 + 1 - 1, by omega⟩ : Fin n) = ⟨k.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hA, hB]
  have hN_le : pVertexNormPow μ p f ≤ pVertexNormPow μ' p f' := by
    rw [pVertexNormPow_eq_sum_dirichletInterior μ hp_pos.ne' heig.1,
      pVertexNormPow_eq_sum_dirichletInterior μ' hp_pos.ne' hf'_mem,
      sum_dirichletInterior_pathGraph hn,
      sum_dirichletInterior_pathGraph_succ (by omega : 2 ≤ n),
      sum_fin_split_head (n - 1) 1 (n - 2) (by omega), sum_fin_one]
    dsimp only
    have hf'1_zero : μ' ⟨0 + 1, by omega⟩ * |f' ⟨0 + 1, by omega⟩| ^ p = 0 := by
      rw [hf'_pos (by dsimp only; omega),
        show (⟨0 + 1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from rfl,
        hf0, abs_zero, Real.zero_rpow hp_pos.ne', mul_zero]
    rw [hf'1_zero, zero_add]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := k.2
    have hf'k : f' ⟨1 + k.1 + 1, by omega⟩ = f ⟨k.1 + 1, by omega⟩ := by
      rw [hf'_pos (by dsimp only; omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hμk := hμ_le ⟨k.1 + 1, by omega⟩
      (mem_dirichletInterior_pathGraph_mk hn (by omega) (by omega))
    have hμk' : μ ⟨k.1 + 1, by omega⟩ ≤ μ' ⟨1 + k.1 + 1, by omega⟩ := by
      convert hμk using 2; exact Fin.ext (by dsimp only; omega)
    rw [hf'k]
    exact mul_le_mul_of_nonneg_right hμk' (Real.rpow_nonneg (abs_nonneg _) p)
  refine first_lt_of_pEdgeEnergy_le_of_ne hμ' hμ hp_pos heig hf'_mem hf'_ne hE_eq.le hN_le
    fun heq ↦ ?_
  have heig' := (pathGraph (n + 1)).isDirichletPEigenpair_of_pRayleigh_eq_first hμ' hp
    hf'_mem hf'_ne heq
  have hnz := heig'.ne_zero_of_mem_dirichletInterior_of_first
    (connected_pathGraph.mpr (by omega)) hμ' hp h1I'
  have hf'1 : f' ⟨1, by omega⟩ = 0 := by
    rw [hf'_pos (by dsimp only; omega),
      show (⟨1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from rfl, hf0]
  exact hnz hf'1

/-- **Lemma `lem-comparison-path` (second inequality, unweighted)**: for `4 ≤ n` and `1 < p`,
`λ_{1,p}(P_{n+1}) < λ_{1,p}(P_n)`. -/
theorem dirichletPEigenvalue_pathGraph_succ_lt {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp : 1 < p) :
    (pathGraph (n + 1)).dirichletPEigenvalue p < (pathGraph n).dirichletPEigenvalue p := by
  rw [dirichletPEigenvalue_def, dirichletPEigenvalue_def]
  exact firstDirichletPEigenvalue_pathGraph_succ_lt (by omega : 3 ≤ n)
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ le_rfl) hp

/-- **Lemma `lem-comparison-path` (second inequality, normalized)**: for `4 ≤ n`,
`λ̃₁(P_{n+1}) < λ̃₁(P_n)`. -/
theorem normDirichletEigenvalue_pathGraph_succ_lt {n : ℕ} (hn : 4 ≤ n) :
    (pathGraph (n + 1)).normDirichletEigenvalue < (pathGraph n).normDirichletEigenvalue := by
  rw [normDirichletEigenvalue_def, normDirichletEigenvalue_def]
  refine firstDirichletPEigenvalue_pathGraph_succ_lt (by omega : 3 ≤ n)
    (fun x hx ↦ by
      rw [degree_pathGraph_of_mem_dirichletInterior (by omega : 3 ≤ n) hx]; norm_num)
    (fun x hx ↦ by
      rw [degree_pathGraph_of_mem_dirichletInterior (by omega : 3 ≤ n + 1) hx]; norm_num)
    (fun x hx ↦ ?_) one_lt_two
  have hx' := (mem_dirichletInterior_pathGraph_iff (by omega : 3 ≤ n)).mp hx
  have hxI' := mem_dirichletInterior_pathGraph_succ_mk (by omega : 2 ≤ n)
    (by omega : 0 < x.1 + 1) (by omega : x.1 + 1 < n)
  rw [degree_pathGraph_of_mem_dirichletInterior (by omega : 3 ≤ n) hx,
    degree_pathGraph_of_mem_dirichletInterior (by omega : 3 ≤ n + 1) hxI']

/-- General weighted form of the first inequality of `lem-comparison-path` (`4 ≤ n`, `1 < p`):
`λ_{1,p}(T_{n,3}, μ_T) < λ_{1,p}(P_{n+1}, μ_P)` under reversal-symmetric `μ_P` and structural
weight dominance. -/
theorem firstDirichletPEigenvalue_tadpoleGraph_three_lt_pathGraph_succ {n : ℕ} (hn : 4 ≤ n)
    {μ_T : Fin n → ℝ} {μ_P : Fin (n + 1) → ℝ}
    (hμT_pos : ∀ x ∈ (tadpoleGraph n 3).dirichletInterior, 0 < μ_T x)
    (hμP_pos : ∀ x ∈ (pathGraph (n + 1)).dirichletInterior, 0 < μ_P x)
    (hμP_sym : μ_P ∘ TauCeti.pathGraphRevIso (n + 1) = μ_P)
    (hμ_tail : ∀ x : Fin n, 3 ≤ x.1 → x.1 < n - 1 → μ_P ⟨x.1 + 1, by omega⟩ ≤ μ_T x)
    (hμ_n4 : n = 4 → ∀ x : Fin n, x.1 < 3 → μ_P ⟨x.1 + 1, by omega⟩ ≤ μ_T x)
    (hμ_head : 5 ≤ n →
      μ_P ⟨1, by omega⟩ + μ_P ⟨2, by omega⟩ + μ_P ⟨3, by omega⟩ ≤
        μ_T ⟨0, by omega⟩ + μ_T ⟨1, by omega⟩ + μ_T ⟨2, by omega⟩)
    {p : ℝ} (hp : 1 < p) :
    (tadpoleGraph n 3).firstDirichletPEigenvalue μ_T p <
      (pathGraph (n + 1)).firstDirichletPEigenvalue μ_P p := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp
  obtain ⟨g, heig, hg_pos⟩ := (pathGraph (n + 1)).exists_pos_firstDirichletPEigenfunction
    (connected_pathGraph.mpr (by omega)) (dirichletInterior_pathGraph_nonempty (by omega))
    hμP_pos hp
  have hg0 : g ⟨0, by omega⟩ = 0 :=
    heig.1 ⟨0, by omega⟩ (by rw [dirichletBoundary_pathGraph (by omega)]; simp)
  have hgn : g ⟨n, by omega⟩ = 0 :=
    heig.1 ⟨n, by omega⟩ (by rw [dirichletBoundary_pathGraph (by omega)]; simp)
  have h1IP := mem_dirichletInterior_pathGraph_succ_mk (by omega : 2 ≤ n) Nat.one_pos (by omega)
  have h2IP := mem_dirichletInterior_pathGraph_succ_mk (by omega : 2 ≤ n) (by omega) (by omega)
    (k := 2)
  have h3IP := mem_dirichletInterior_pathGraph_succ_mk (by omega : 2 ≤ n) (by omega) (by omega)
    (k := 3)
  have hg1_pos : 0 < g ⟨1, by omega⟩ := hg_pos ⟨1, by omega⟩ h1IP
  have hg_nn := nonneg_of_dirichletSpace_of_interior_pos heig.1 hg_pos
  rcases eq_or_lt_of_le hn with rfl | hn5
  · have hg13 : g ⟨1, by omega⟩ = g ⟨3, by omega⟩ := by
      have h := pathGraph_eigenfunction_rev (by omega : 3 ≤ 5) hμP_pos hμP_sym hp heig
        ⟨1, by omega⟩
      have hrev1 : (⟨1, by omega⟩ : Fin 5).rev = ⟨3, by omega⟩ := by decide
      rwa [hrev1] at h
    let g' : Fin 4 → ℝ := fun k ↦ g ⟨k.1 + 1, by omega⟩
    have hg'_mem : g' ∈ (tadpoleGraph 4 3).dirichletSpace := fun x hx ↦ by
      rw [dirichletBoundary_tadpoleGraph (by omega) (by omega), Finset.mem_singleton] at hx
      subst hx
      simpa [g'] using hgn
    have hg'_ne : g' ≠ 0 := fun h0 ↦ by
      have h0' := congrFun h0 ⟨0, by omega⟩
      change g ⟨1, by omega⟩ = 0 at h0'
      linarith [hg1_pos]
    have hE_lt : (tadpoleGraph 4 3).pEdgeEnergy p g' < (pathGraph 5).pEdgeEnergy p g := by
      rw [pEdgeEnergy_def, pEdgeEnergy_def,
        sum_edgeFinset_tadpoleGraph (by omega) (by omega) (fun x y ↦ |g' x - g' y| ^ p)
          (fun x y ↦ by rw [abs_sub_comm]),
        sum_edgeFinset_pathGraph_succ 4 (fun x y ↦ |g x - g y| ^ p)
          (fun x y ↦ by rw [abs_sub_comm]),
        sum_fin_three, sum_fin_four]
      dsimp only
      have hneck0 : |g' ⟨0, by omega⟩ - g' ⟨3 - 1, by omega⟩| ^ p = 0 := by
        change |g ⟨1, by omega⟩ - g ⟨3, by omega⟩| ^ p = 0
        rw [hg13, sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
      have hhead_pos : 0 < |g ⟨0, by omega⟩ - g ⟨0 + 1, by omega⟩| ^ p :=
        Real.rpow_pos_of_pos (abs_pos.mpr (by
          intro hsub
          change g ⟨0, by omega⟩ - g ⟨1, by omega⟩ = 0 at hsub
          linarith [hg0, hg1_pos])) p
      have heq0 : |g' ⟨0, by omega⟩ - g' ⟨0 + 1, by omega⟩| ^ p =
          |g ⟨1, by omega⟩ - g ⟨1 + 1, by omega⟩| ^ p := rfl
      have heq1 : |g' ⟨1, by omega⟩ - g' ⟨1 + 1, by omega⟩| ^ p =
          |g ⟨2, by omega⟩ - g ⟨2 + 1, by omega⟩| ^ p := rfl
      have heq2 : |g' ⟨2, by omega⟩ - g' ⟨2 + 1, by omega⟩| ^ p =
          |g ⟨3, by omega⟩ - g ⟨3 + 1, by omega⟩| ^ p := rfl
      linarith [hneck0, hhead_pos, heq0, heq1, heq2]
    have hN_le : pVertexNormPow μ_P p g ≤ pVertexNormPow μ_T p g' := by
      rw [pVertexNormPow_eq_sum_dirichletInterior μ_P hp_pos.ne' heig.1,
        pVertexNormPow_eq_sum_dirichletInterior μ_T hp_pos.ne' hg'_mem,
        sum_dirichletInterior_pathGraph_succ (by omega : 2 ≤ 4),
        sum_dirichletInterior_tadpoleGraph (by omega) (by omega)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := k.2
      exact mul_le_mul_of_nonneg_right (hμ_n4 rfl ⟨k.1, by omega⟩ hk)
        (Real.rpow_nonneg (abs_nonneg _) p)
    exact first_lt_of_pEdgeEnergy_lt hμT_pos hμP_pos hp_pos heig hg'_mem hg'_ne hE_lt hN_le
  · have hg12 : g ⟨1, by omega⟩ < g ⟨2, by omega⟩ :=
      pathGraph_succ_eigenfunction_strictMono_half hn hμP_pos hμP_sym hp heig hg_pos
        (k := 1) (by omega)
    have hg23 : g ⟨2, by omega⟩ ≤ g ⟨3, by omega⟩ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn5) with rfl | hn6
      · have h := pathGraph_eigenfunction_rev (by omega : 3 ≤ 6) hμP_pos hμP_sym hp heig
          ⟨2, by omega⟩
        have hrev2 : (⟨2, by omega⟩ : Fin (5 + 1)).rev = ⟨3, by omega⟩ := by decide
        rw [hrev2] at h; exact h.le
      · exact (pathGraph_succ_eigenfunction_strictMono_half hn hμP_pos hμP_sym hp heig hg_pos
          (k := 2) (by omega)).le
    have hg13 : g ⟨1, by omega⟩ ≤ g ⟨3, by omega⟩ := hg12.le.trans hg23
    let g' : Fin n → ℝ := fun k ↦ if k.1 < 2 then g ⟨3, by omega⟩ else g ⟨k.1 + 1, by omega⟩
    have hg'_lt {x : Fin n} (hx : x.1 < 2) : g' x = g ⟨3, by omega⟩ := ite_eq_left hx
    have hg'_ge {x : Fin n} (hx : ¬ x.1 < 2) : g' x = g ⟨x.1 + 1, by omega⟩ := ite_eq_right hx
    have hg'_mem : g' ∈ (tadpoleGraph n 3).dirichletSpace := fun x hx ↦ by
      rw [dirichletBoundary_tadpoleGraph (by omega) (by omega), Finset.mem_singleton] at hx
      have hxv : x.1 = n - 1 := congrArg Fin.val hx
      have hxn : (⟨x.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hg'_ge (by omega), hxn, hgn]
    have hg'_ne : g' ≠ 0 := fun h0 ↦ by
      have h0' := congrFun h0 ⟨0, by omega⟩
      rw [hg'_lt (by dsimp only; omega), Pi.zero_apply] at h0'
      linarith [hg_pos ⟨3, by omega⟩ h3IP]
    have hE_lt : (tadpoleGraph n 3).pEdgeEnergy p g' <
        (pathGraph (n + 1)).pEdgeEnergy p g := by
      rw [pEdgeEnergy_def, pEdgeEnergy_def,
        sum_edgeFinset_tadpoleGraph (by omega) (by omega) (fun x y ↦ |g' x - g' y| ^ p)
          (fun x y ↦ by rw [abs_sub_comm]),
        sum_edgeFinset_pathGraph_succ n (fun x y ↦ |g x - g y| ^ p)
          (fun x y ↦ by rw [abs_sub_comm]),
        sum_fin_split_head (n - 1) 2 (n - 3) (by omega),
        sum_fin_split_head n 3 (n - 3) (by omega),
        sum_fin_two, sum_fin_three]
      dsimp only
      have ht0 : |g' ⟨0, by omega⟩ - g' ⟨0 + 1, by omega⟩| ^ p = 0 := by
        rw [hg'_lt (by dsimp only; omega), hg'_lt (by dsimp only; omega),
          sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
      have ht1 : |g' ⟨1, by omega⟩ - g' ⟨1 + 1, by omega⟩| ^ p = 0 := by
        rw [hg'_lt (by dsimp only; omega), hg'_ge (by dsimp only; omega),
          show (⟨1 + 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨3, by omega⟩ from rfl,
          sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
      have hneck0 : |g' ⟨0, by omega⟩ - g' ⟨3 - 1, by omega⟩| ^ p = 0 := by
        rw [hg'_lt (by dsimp only; omega), hg'_ge (by dsimp only; omega),
          show (⟨3 - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨3, by omega⟩ from rfl,
          sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
      have htail_eq :
          ∑ k : Fin (n - 3), |g' ⟨2 + k.1, by omega⟩ - g' ⟨2 + k.1 + 1, by omega⟩| ^ p =
          ∑ k : Fin (n - 3), |g ⟨3 + k.1, by omega⟩ - g ⟨3 + k.1 + 1, by omega⟩| ^ p := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hg'_ge (by dsimp only; omega), hg'_ge (by dsimp only; omega)]
        have hA : (⟨2 + k.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨3 + k.1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hB : (⟨2 + k.1 + 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨3 + k.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hA, hB]
      have hp0_pos : 0 < |g ⟨0, by omega⟩ - g ⟨0 + 1, by omega⟩| ^ p :=
        Real.rpow_pos_of_pos (abs_pos.mpr (by
          intro hsub
          change g ⟨0, by omega⟩ - g ⟨1, by omega⟩ = 0 at hsub
          linarith [hg0, hg1_pos])) p
      have hp1_nn : 0 ≤ |g ⟨1, by omega⟩ - g ⟨1 + 1, by omega⟩| ^ p :=
        Real.rpow_nonneg (abs_nonneg _) p
      have hp2_nn : 0 ≤ |g ⟨2, by omega⟩ - g ⟨2 + 1, by omega⟩| ^ p :=
        Real.rpow_nonneg (abs_nonneg _) p
      linarith
    have hN_le : pVertexNormPow μ_P p g ≤ pVertexNormPow μ_T p g' := by
      rw [pVertexNormPow_eq_sum_dirichletInterior μ_P hp_pos.ne' heig.1,
        pVertexNormPow_eq_sum_dirichletInterior μ_T hp_pos.ne' hg'_mem,
        sum_dirichletInterior_pathGraph_succ (by omega : 2 ≤ n),
        sum_dirichletInterior_tadpoleGraph (by omega) (by omega),
        sum_fin_split_head (n - 1) 3 (n - 4) (by omega),
        sum_fin_split_head (n - 1) 3 (n - 4) (by omega)]
      refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ ?_)
      · rw [sum_fin_three, sum_fin_three]
        dsimp only
        rw [hg'_lt (by dsimp only; omega), hg'_lt (by dsimp only; omega),
          hg'_ge (by dsimp only; omega)]
        have h13 := abs_rpow_le_of_nonneg (hg_nn _) hg13 hp_pos.le
        have h23 := abs_rpow_le_of_nonneg (hg_nn _) hg23 hp_pos.le
        have hm1 := mul_le_mul_of_nonneg_left h13 (hμP_pos ⟨1, by omega⟩ h1IP).le
        have hm2 := mul_le_mul_of_nonneg_left h23 (hμP_pos ⟨2, by omega⟩ h2IP).le
        have hsum_c := mul_le_mul_of_nonneg_right (hμ_head hn5)
          (Real.rpow_nonneg (abs_nonneg (g ⟨3, by omega⟩)) p)
        change μ_P ⟨1, _⟩ * |g ⟨1, _⟩| ^ p + μ_P ⟨2, _⟩ * |g ⟨2, _⟩| ^ p +
            μ_P ⟨3, _⟩ * |g ⟨3, _⟩| ^ p ≤
          μ_T ⟨0, _⟩ * |g ⟨3, _⟩| ^ p + μ_T ⟨1, _⟩ * |g ⟨3, _⟩| ^ p +
            μ_T ⟨2, _⟩ * |g ⟨3, _⟩| ^ p
        linarith
      · dsimp only
        have hk := k.2
        have hg'k : g' ⟨3 + k.1, by omega⟩ = g ⟨3 + k.1 + 1, by omega⟩ :=
          hg'_ge (by dsimp only; omega)
        have hμk := hμ_tail ⟨3 + k.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        rw [hg'k]
        exact mul_le_mul_of_nonneg_right hμk (Real.rpow_nonneg (abs_nonneg _) p)
    exact first_lt_of_pEdgeEnergy_lt hμT_pos hμP_pos hp_pos heig hg'_mem hg'_ne hE_lt hN_le

/-- **Lemma `lem-comparison-path` (first inequality, unweighted)**: for `4 ≤ n` and `1 < p`,
`λ_{1,p}(T_{n,3}) < λ_{1,p}(P_{n+1})`. -/
theorem dirichletPEigenvalue_tadpoleGraph_three_lt_pathGraph_succ {n : ℕ} (hn : 4 ≤ n)
    {p : ℝ} (hp : 1 < p) :
    (tadpoleGraph n 3).dirichletPEigenvalue p < (pathGraph (n + 1)).dirichletPEigenvalue p := by
  rw [dirichletPEigenvalue_def, dirichletPEigenvalue_def]
  exact firstDirichletPEigenvalue_tadpoleGraph_three_lt_pathGraph_succ hn
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) rfl
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl) hp

/-- **Lemma `lem-comparison-path` (first inequality, normalized)**: for `4 ≤ n`,
`λ̃₁(T_{n,3}) < λ̃₁(P_{n+1})`. -/
theorem normDirichletEigenvalue_tadpoleGraph_three_lt_pathGraph_succ {n : ℕ} (hn : 4 ≤ n) :
    (tadpoleGraph n 3).normDirichletEigenvalue < (pathGraph (n + 1)).normDirichletEigenvalue := by
  rw [normDirichletEigenvalue_def, normDirichletEigenvalue_def]
  have hT := degree_tadpoleGraph_real (n := n) (i := 3) (by omega) (by omega)
  have hP_int : ∀ (k : ℕ) (hk0 : 0 < k) (hkn : k < n),
      ((pathGraph (n + 1)).degree ⟨k, by omega⟩ : ℝ) = 2 := fun k hk0 hkn ↦ by
    rw [degree_pathGraph_of_mem_dirichletInterior (by omega : 3 ≤ n + 1)
      (mem_dirichletInterior_pathGraph_succ_mk (by omega : 2 ≤ n) hk0 hkn)]
    norm_num
  refine firstDirichletPEigenvalue_tadpoleGraph_three_lt_pathGraph_succ hn
    (fun x _ ↦ Nat.cast_pos.mpr (tadpoleGraph_degree_pos (by omega) (by omega) x))
    (fun x hx ↦ by
      rw [degree_pathGraph_of_mem_dirichletInterior (by omega : 3 ≤ n + 1) hx]; norm_num)
    (pathGraph_degree_comp_revIso (n + 1))
    (fun x hx3 hxn ↦ by
      rw [hP_int (x.1 + 1) (by omega) (by omega), hT x,
        ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun hn4 x hx3 ↦ by
      subst hn4
      rw [hP_int (x.1 + 1) (by omega) (by omega), hT x, ite_eq_right (by omega)]
      split_ifs <;> norm_num)
    (fun hn5 ↦ by
      have h0 : ((tadpoleGraph n 3).degree ⟨0, by omega⟩ : ℝ) = 2 := by
        rw [hT]; dsimp only
        rw [ite_eq_right (show (0 : ℕ) ≠ n - 1 by omega),
          ite_eq_right (show (0 : ℕ) ≠ 3 - 1 by omega)]
      have h1 : ((tadpoleGraph n 3).degree ⟨1, by omega⟩ : ℝ) = 2 := by
        rw [hT]; dsimp only
        rw [ite_eq_right (show (1 : ℕ) ≠ n - 1 by omega),
          ite_eq_right (show (1 : ℕ) ≠ 3 - 1 by omega)]
      have h2 : ((tadpoleGraph n 3).degree ⟨2, by omega⟩ : ℝ) = 3 := by
        rw [hT]; dsimp only
        rw [ite_eq_right (show (2 : ℕ) ≠ n - 1 by omega),
          ite_eq_left (show (2 : ℕ) = 3 - 1 by omega)]
      rw [hP_int 1 (by omega) (by omega), hP_int 2 (by omega) (by omega),
        hP_int 3 (by omega) (by omega), h0, h1, h2]
      norm_num)
    one_lt_two

end ComparisonPath

end Papers.arxiv_2603_20814
