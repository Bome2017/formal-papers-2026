module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, "On the Strong Structural
   Controllability of Matrix-Weighted Networks", arXiv:2607.27852 (v1),
   https://arxiv.org/abs/2607.27852. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_27852.NetworkDynamics
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

import Mathlib.Data.ENat.Lattice
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Layer-Specific Squeeze Theorem, Optimal Basis Null-Space, and Generic Rank

Formalizes Sections 3.3--3.4 of `arXiv:2607.27852v1` (*On the Strong Structural Controllability
of Matrix-Weighted Networks* by Lanhao Zhao) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations & source correspondence (`0729djhf.tex`)

* Sec. 3.3 (`174-191`): Def. 3 (`ReachIn`, `ldpDist`, `ldpCell`, `ldpMaxDist`, `ldpPartitionCard`,
  `ldpMaxDistOn`, `ldpPartitionCardOn`), DP comparison (`ldpDist_anti`,
  `macro_cardOn_le_ldp_cardOn`, `macro_card_le_ldp_card`), Thm. 3 (`rankOneProj`,
  `scalarSystemMatrix`, `scalarLeaderMatrix`, `scalarControllableSubspace`, `layerEmbed`,
  `layerProject`, `sum_finrank_scalarControllableSubspace_le`,
  `ldpPartitionCard_le_finrank_scalarControllableSubspace`,
  `sum_ldpPartitionCard_le_finrank_controllableSubspace`, `squeeze_theorem_sscs`).
* Sec. 3.4 (`193-236`): Thm. 4 (`vecMat`, `symDiffMatrix`, `shortcutMatrix`, `intersectionMatrix`,
  `vecMul_intersectionMatrix_eq_zero_iff`, `finrank_ker_transpose_add_rank`,
  `exists_optimalBasis_iff_rank_lt`), Def. 4 (`genericRank`), Thm. 5
  (`exists_optimalBasis_everywhere_of_genericRank_lt`, `ae_exists_optimalBasis_of_genericRank_lt`,
  `volume_optimalBasis_eq_zero_of_genericRank_eq`).

## Formalization notes

Theorem 3 (`179-183`) verbatim assumes only orthogonal basis matrices and nonzero weights, failing
when basis matrices couple coordinates or signed weights cancel; proved under sharp decoupling.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2607_27852

section LayerDistancePartition

variable {V : Type*}

/-- `ReachIn D S k v` holds when `v` is reachable from `S` via a directed `k`-step walk in `D`. -/
inductive ReachIn (D : Digraph V) (S : Finset V) : ℕ → V → Prop where
  | zero {v : V} : v ∈ S → ReachIn D S 0 v
  | step {k : ℕ} {u v : V} : ReachIn D S k u → D.Adj u v → ReachIn D S (k + 1) v

@[simp] theorem reachIn_zero_iff (D : Digraph V) (S : Finset V) (v : V) :
    ReachIn D S 0 v ↔ v ∈ S := ⟨fun h ↦ by cases h; assumption, ReachIn.zero⟩

@[simp] theorem reachIn_succ_iff (D : Digraph V) (S : Finset V) (k : ℕ) (v : V) :
    ReachIn D S (k + 1) v ↔ ∃ u : V, ReachIn D S k u ∧ D.Adj u v :=
  ⟨fun h ↦ by cases h with | step hu huv => exact ⟨_, hu, huv⟩, fun ⟨_, hu, huv⟩ ↦ .step hu huv⟩

/-- Step reachability is monotone with respect to spanning subdigraph inclusion. -/
theorem reachIn_mono {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) {S : Finset V} {k : ℕ} {v : V}
    (h : ReachIn D₁ S k v) : ReachIn D₂ S k v := by
  induction h with
  | zero hv => exact .zero hv
  | step _ huv ih => exact .step ih (hD huv)

/-- Finite-step reachability from `S` coincides with reflexive-transitive reachability in `D`. -/
theorem reachIn_exists_iff_reflTransGen (D : Digraph V) (S : Finset V) (v : V) :
    (∃ k : ℕ, ReachIn D S k v) ↔ ∃ l ∈ S, Relation.ReflTransGen D.Adj l v := by
  constructor
  · rintro ⟨k, hk⟩; induction hk with
    | zero hl => exact ⟨_, hl, .refl⟩
    | step _ hadj ih => obtain ⟨l, hl, hrt⟩ := ih; exact ⟨l, hl, hrt.tail hadj⟩
  · rintro ⟨l, hl, hrt⟩; induction hrt with
    | refl => exact ⟨0, .zero hl⟩
    | tail _ hadj ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .step hk hadj⟩

/-- Directed shortest-path distance `ldpDist D leaders v : ℕ∞` from `leaders` to `v` in `D`. -/
@[expose] noncomputable def ldpDist (D : Digraph V) (leaders : Finset V) (v : V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' { k : ℕ | ReachIn D leaders k v })

private theorem ldpDist_eq_find (D : Digraph V) (leaders : Finset V) (v : V)
    (h : ∃ k : ℕ, ReachIn D leaders k v) :
    ldpDist D leaders v = ((by classical exact Nat.find h : ℕ) : ℕ∞) := by
  classical
  exact le_antisymm (sInf_le ⟨Nat.find h, Nat.find_spec h, rfl⟩)
    (le_sInf fun _ ⟨_, hk, hk'⟩ ↦ hk' ▸ Nat.cast_le.mpr (Nat.find_min' h hk))

/-- Any `k`-step walk from `leaders` to `v` bounds `ldpDist D leaders v` above by `k`. -/
theorem ldpDist_le_of_reachIn {D : Digraph V} {leaders : Finset V} {k : ℕ} {v : V}
    (h : ReachIn D leaders k v) : ldpDist D leaders v ≤ k := sInf_le ⟨k, h, rfl⟩

/-- A vertex has infinite distance `⊤` if and only if it is unreachable from `leaders`. -/
theorem ldpDist_eq_top_iff {D : Digraph V} {leaders : Finset V} {v : V} :
    ldpDist D leaders v = ⊤ ↔ ∀ k : ℕ, ¬ ReachIn D leaders k v := by
  by_cases h : ∃ k : ℕ, ReachIn D leaders k v
  · rw [ldpDist_eq_find D leaders v h]; exact ⟨fun hm ↦ absurd hm (ENat.natCast_ne_top _),
      fun hn ↦ let ⟨k, hk⟩ := h; absurd hk (hn k)⟩
  · push Not at h; simp [ldpDist, h]

/-- A vertex has finite distance `< ⊤` if and only if it is reachable from `leaders`. -/
theorem ldpDist_lt_top_iff {D : Digraph V} {leaders : Finset V} {v : V} :
    ldpDist D leaders v < ⊤ ↔ ∃ k : ℕ, ReachIn D leaders k v := by
  rw [lt_top_iff_ne_top, ne_eq, ldpDist_eq_top_iff]; push Not; rfl

/-- Exact characterization of `ldpDist D leaders v = k` for `k : ℕ`. -/
theorem ldpDist_eq_natCast_iff {D : Digraph V} {leaders : Finset V} {k : ℕ} {v : V} :
    ldpDist D leaders v = k ↔ ReachIn D leaders k v ∧ ∀ j < k, ¬ ReachIn D leaders j v := by
  classical
  constructor
  · intro hk
    have hex : ∃ n : ℕ, ReachIn D leaders n v :=
      ldpDist_lt_top_iff.mp (hk ▸ ENat.natCast_lt_top k)
    rw [ldpDist_eq_find D leaders v hex, Nat.cast_inj] at hk
    exact hk ▸ ⟨Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
  · rintro ⟨hk, hmin⟩
    have hex : ∃ n : ℕ, ReachIn D leaders n v := ⟨k, hk⟩
    rw [ldpDist_eq_find D leaders v hex, Nat.cast_inj]; exact (Nat.find_eq_iff hex).mpr ⟨hk, hmin⟩

@[simp] theorem ldpDist_eq_zero_iff {D : Digraph V} {leaders : Finset V} {v : V} :
    ldpDist D leaders v = 0 ↔ v ∈ leaders := by
  simpa [Nat.cast_zero] using
    ldpDist_eq_natCast_iff (D := D) (leaders := leaders) (k := 0) (v := v)

/-- Triangle inequality along a single directed arc `(u, v)`. -/
theorem ldpDist_le_succ_of_adj {D : Digraph V} {leaders : Finset V} {u v : V}
    (h : D.Adj u v) : ldpDist D leaders v ≤ ldpDist D leaders u + 1 := by
  cases hu : ldpDist D leaders u with
  | top => simp
  | coe k => exact_mod_cast ldpDist_le_of_reachIn (.step ((ldpDist_eq_natCast_iff.mp hu).1) h)

/-- Any vertex at positive finite distance `r + 1` has an in-neighbor at distance `r`. -/
theorem exists_adj_of_ldpDist_eq_succ {D : Digraph V} {leaders : Finset V} {r : ℕ} {v : V}
    (hv : ldpDist D leaders v = (r + 1 : ℕ)) :
    ∃ u : V, ldpDist D leaders u = r ∧ D.Adj u v := by
  obtain ⟨hr, hmin⟩ := ldpDist_eq_natCast_iff.mp hv
  obtain ⟨u, hru, huv⟩ := (reachIn_succ_iff D leaders r v).mp hr
  exact ⟨u, ldpDist_eq_natCast_iff.mpr ⟨hru, fun j hj hju ↦
    hmin (j + 1) (Nat.add_lt_add_right hj 1) (.step hju huv)⟩, huv⟩

/-- If some vertex lies at finite distance `k`, every distance `r ≤ k` is attained. -/
theorem exists_ldpDist_eq_of_le {D : Digraph V} {leaders : Finset V} {k r : ℕ} {v : V}
    (hv : ldpDist D leaders v = k) (hrk : r ≤ k) : ∃ u : V, ldpDist D leaders u = r := by
  induction k generalizing v with
  | zero => obtain rfl : r = 0 := Nat.le_zero.mp hrk; exact ⟨v, hv⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hrk with rfl | hlt
    · exact ⟨v, hv⟩
    · obtain ⟨u, hu, _⟩ := exists_adj_of_ldpDist_eq_succ hv; exact ih hu (Nat.lt_succ_iff.mp hlt)

/-- Shortest-path distance is antitone with respect to digraph inclusion `D₁ ≤ D₂`. -/
theorem ldpDist_anti {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (leaders : Finset V) (v : V) :
    ldpDist D₂ leaders v ≤ ldpDist D₁ leaders v := by
  cases h₁ : ldpDist D₁ leaders v with
  | top => exact le_top
  | coe k => exact ldpDist_le_of_reachIn (reachIn_mono hD (ldpDist_eq_natCast_iff.mp h₁).1)

/-- The `r`-th distance layer `D_r` of vertices at shortest-path distance `r` from `leaders`. -/
@[expose] noncomputable def ldpCell [Fintype V] (D : Digraph V) (leaders : Finset V)
    (r : ℕ) : Finset V := by classical exact Finset.univ.filter fun v ↦ ldpDist D leaders v = r

@[simp] theorem mem_ldpCell_iff [Fintype V] {D : Digraph V} {leaders : Finset V} {r : ℕ} {v : V} :
    v ∈ ldpCell D leaders r ↔ ldpDist D leaders v = r := by classical simp [ldpCell]

@[simp] theorem ldpCell_zero [Fintype V] (D : Digraph V) (leaders : Finset V) :
    ldpCell D leaders 0 = leaders := by ext v; simp

/-- Distinct distance layers are disjoint. -/
theorem disjoint_ldpCell [Fintype V] (D : Digraph V) (leaders : Finset V) {r₁ r₂ : ℕ}
    (hne : r₁ ≠ r₂) : Disjoint (ldpCell D leaders r₁) (ldpCell D leaders r₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <|
    Nat.cast_injective ((mem_ldpCell_iff.mp h₁).symm.trans (mem_ldpCell_iff.mp h₂))

/-- Maximum finite distance from `leaders` restricted to a given finset `S` of vertices. -/
@[expose] noncomputable def ldpMaxDistOn (D : Digraph V) (leaders S : Finset V) : ℕ := by
  classical
  exact (S.filter fun v ↦ ldpDist D leaders v < ⊤).sup fun v ↦ (ldpDist D leaders v).toNat

/-- Maximum finite shortest-path distance `d_max` from `leaders` across reachable vertices. -/
@[expose] noncomputable def ldpMaxDist [Fintype V] (D : Digraph V) (leaders : Finset V) : ℕ :=
  ldpMaxDistOn D leaders Finset.univ

/-- Partition cardinality `ldpMaxDistOn D leaders S + 1` restricted to a finset `S`. -/
@[expose] noncomputable def ldpPartitionCardOn (D : Digraph V) (leaders S : Finset V) : ℕ :=
  ldpMaxDistOn D leaders S + 1

/-- Cardinality `|π_LDP| = d_max + 1` of the layer-specific distance partition. -/
@[expose] noncomputable def ldpPartitionCard [Fintype V] (D : Digraph V) (leaders : Finset V) :
    ℕ := ldpMaxDist D leaders + 1

/-- When `leaders` is nonempty, `ldpMaxDist D leaders` is attained by some vertex in `V`. -/
theorem exists_ldpDist_eq_ldpMaxDist [Fintype V] (D : Digraph V) {leaders : Finset V}
    (hle : leaders.Nonempty) : ∃ v : V, ldpDist D leaders v = ldpMaxDist D leaders := by
  classical
  obtain ⟨l, hl⟩ := hle
  let R := Finset.univ.filter fun v ↦ ldpDist D leaders v < ⊤
  have hR : R.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, by
    rw [← ldpDist_eq_zero_iff (D := D)] at hl; simp [hl]⟩⟩
  obtain ⟨v, hvR, hvmax⟩ := Finset.exists_mem_eq_sup R hR fun u ↦ (ldpDist D leaders u).toNat
  exact ⟨v, by rw [show ldpMaxDist D leaders = (ldpDist D leaders v).toNat from hvmax,
    ENat.natCast_toNat (Finset.mem_filter.mp hvR).2.ne_top]⟩

/-- Every distance `r ≤ ldpMaxDist D leaders` has a nonempty cell when `leaders.Nonempty`. -/
theorem ldpCell_nonempty_of_le_ldpMaxDist [Fintype V] (D : Digraph V) {leaders : Finset V}
    (hle : leaders.Nonempty) {r : ℕ} (hr : r ≤ ldpMaxDist D leaders) :
    (ldpCell D leaders r).Nonempty :=
  let ⟨_, hv⟩ := exists_ldpDist_eq_ldpMaxDist D hle
  let ⟨u, hu⟩ := exists_ldpDist_eq_of_le hv hr
  ⟨u, mem_ldpCell_iff.mpr hu⟩

/-- Any reachable vertex belongs to `ldpCell D leaders r` for some `r ≤ ldpMaxDist D leaders`. -/
theorem mem_ldpCell_of_ldpDist_lt_top [Fintype V] {D : Digraph V} {leaders : Finset V} {v : V}
    (hv : ldpDist D leaders v < ⊤) : ∃ r ≤ ldpMaxDist D leaders, v ∈ ldpCell D leaders r :=
  ⟨(ldpDist D leaders v).toNat, Finset.le_sup (f := fun u ↦ (ldpDist D leaders u).toNat)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩),
    mem_ldpCell_iff.mpr (ENat.natCast_toNat hv.ne_top).symm⟩

/-- Restricted maximum distance is antitone under digraph inclusion preserving reachability. -/
theorem ldpMaxDistOn_anti {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (leaders S : Finset V)
    (hreach : ∀ v ∈ S, ldpDist D₂ leaders v < ⊤ → ldpDist D₁ leaders v < ⊤) :
    ldpMaxDistOn D₂ leaders S ≤ ldpMaxDistOn D₁ leaders S := by
  refine Finset.sup_le fun v hv ↦ ?_
  obtain ⟨hvS, hv₂⟩ := Finset.mem_filter.mp hv
  have hv₁ : ldpDist D₁ leaders v < ⊤ := hreach v hvS hv₂
  have hle : (ldpDist D₂ leaders v).toNat ≤ (ldpDist D₁ leaders v).toNat := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hv₂.ne_top, ENat.natCast_toNat hv₁.ne_top]
    exact ldpDist_anti hD leaders v
  exact hle.trans (Finset.le_sup (f := fun u ↦ (ldpDist D₁ leaders u).toNat)
    (Finset.mem_filter.mpr ⟨hvS, hv₁⟩))

/-- On shared reachable nodes `S`, removing edges cannot shrink the distance partition. -/
theorem macro_cardOn_le_ldp_cardOn {D_m D_macro : Digraph V} (hD : D_m ≤ D_macro)
    (leaders S : Finset V) (hreach : ∀ v ∈ S, ldpDist D_m leaders v < ⊤) :
    ldpPartitionCardOn D_macro leaders S ≤ ldpPartitionCardOn D_m leaders S :=
  Nat.add_le_add_right (ldpMaxDistOn_anti hD leaders S fun v hv _ ↦ hreach v hv) 1

/-- When `D_m ≤ D_macro` preserves reachability, `ldpMaxDist D_macro ≤ ldpMaxDist D_m`. -/
theorem macro_maxDist_le_ldp_maxDist [Fintype V] {D_m D_macro : Digraph V} (hD : D_m ≤ D_macro)
    (leaders : Finset V)
    (hreach : ∀ v : V, ldpDist D_macro leaders v < ⊤ → ldpDist D_m leaders v < ⊤) :
    ldpMaxDist D_macro leaders ≤ ldpMaxDist D_m leaders :=
  ldpMaxDistOn_anti hD leaders Finset.univ fun v _ ↦ hreach v

/-- Macroscopic distance partition cardinality is at most the layer-specific LDP cardinality. -/
theorem macro_card_le_ldp_card [Fintype V] {D_m D_macro : Digraph V} (hD : D_m ≤ D_macro)
    (leaders : Finset V)
    (hreach : ∀ v : V, ldpDist D_macro leaders v < ⊤ → ldpDist D_m leaders v < ⊤) :
    ldpPartitionCard D_macro leaders ≤ ldpPartitionCard D_m leaders :=
  Nat.add_le_add_right (macro_maxDist_le_ldp_maxDist hD leaders hreach) 1

/-- Macroscopic digraph of a matrix-weighted network (`Adj u v ↔ G.adj v u ≠ 0`). -/
@[expose] def MatrixWeightedNetwork.macroDigraph {ι : Type*} (G : MatrixWeightedNetwork V ι) :
    Digraph V where Adj u v := G.adj v u ≠ 0

@[simp] theorem MatrixWeightedNetwork.macroDigraph_adj {ι : Type*}
    (G : MatrixWeightedNetwork V ι) (u v : V) : G.macroDigraph.Adj u v ↔ G.adj v u ≠ 0 := Iff.rfl

/-- Directed graph of a scalar weight layer `w` (`Adj u v ↔ w v u ≠ 0`). -/
@[expose] def scalarLayerDigraph (w : V → V → ℝ) : Digraph V where Adj u v := w v u ≠ 0

@[simp] theorem scalarLayerDigraph_adj (w : V → V → ℝ) (u v : V) :
    (scalarLayerDigraph w).Adj u v ↔ w v u ≠ 0 := Iff.rfl

end LayerDistancePartition

section SqueezeTheorem

variable {V ι μ κ : Type*}

/-- Rank-one matrix `v vᵀ` constructed from a vector `v : ι → ℝ`. -/
@[expose] def rankOneProj (v : ι → ℝ) : Matrix ι ι ℝ := Matrix.vecMulVec v v

@[simp] theorem rankOneProj_apply (v : ι → ℝ) (a b : ι) : rankOneProj v a b = v a * v b := rfl

/-- Left multiplication of a vector by `rankOneProj v` scales `v` by `v ⬝ᵥ x`. -/
theorem rankOneProj_mulVec [Fintype ι] (v x : ι → ℝ) : rankOneProj v *ᵥ x = (v ⬝ᵥ x) • v := by
  ext a; simp only [Matrix.mulVec, dotProduct, rankOneProj_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Closed-loop scalar system matrix `L = λ I - (D_w - A_w)` for scalar weights `w` and `lam`. -/
@[expose] def scalarSystemMatrix [Fintype V] [DecidableEq V] (w : V → V → ℝ) (lam : ℝ) :
    Matrix V V ℝ := Matrix.of fun i j ↦ if i = j then lam - ∑ t : V, w i t else w i j

@[simp] theorem scalarSystemMatrix_apply [Fintype V] [DecidableEq V] (w : V → V → ℝ) (lam : ℝ)
    (i j : V) :
    scalarSystemMatrix w lam i j = if i = j then lam - ∑ t : V, w i t else w i j := rfl

/-- Scalar leader input matrix with columns indexed by `{v : V // v ∈ leaders}`. -/
@[expose] def scalarLeaderMatrix [DecidableEq V] (leaders : Finset V) :
    Matrix V {v : V // v ∈ leaders} ℝ := Matrix.of fun i l ↦ if i = l.1 then 1 else 0

@[simp] theorem scalarLeaderMatrix_apply [DecidableEq V] (leaders : Finset V) (i : V)
    (l : {v : V // v ∈ leaders}) :
    scalarLeaderMatrix leaders i l = if i = l.1 then 1 else 0 := rfl

/-- Controllable subspace `⟨L_scalar | M_scalar⟩` of a scalar layer `(w, lam, leaders)`. -/
@[expose] noncomputable def scalarControllableSubspace [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (lam : ℝ) (leaders : Finset V) : Submodule ℝ (V → ℝ) :=
  Matrix.controllabilitySubspace (scalarSystemMatrix w lam) (scalarLeaderMatrix leaders)

/-- Equivalence of `scalarControllableSubspace` with `Matrix.reachableSubmodule`. -/
theorem scalarControllableSubspace_eq_reachableSubmodule [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (lam : ℝ) (leaders : Finset V) :
    scalarControllableSubspace w lam leaders =
      Matrix.reachableSubmodule (scalarSystemMatrix w lam) (scalarLeaderMatrix leaders) :=
  Matrix.controllabilitySubspace_eq_reachableSubmodule _ _

/-- Linear embedding `(u ↦ u ⊗ v)` lifting a scalar vertex state `u : V → ℝ` along `v : ι → ℝ`. -/
@[expose] def layerEmbed (v : ι → ℝ) : (V → ℝ) →ₗ[ℝ] (V × ι → ℝ) where
  toFun u p := u p.1 * v p.2
  map_add' _ _ := by ext p; simp [add_mul]
  map_smul' _ _ := by ext p; simp [mul_assoc]

@[simp] theorem layerEmbed_apply (v : ι → ℝ) (u : V → ℝ) (i : V) (a : ι) :
    layerEmbed v u (i, a) = u i * v a := rfl

/-- Linear projection `(x ↦ ⟨v, x_i⟩)` extracting the scalar component along `v : ι → ℝ`. -/
@[expose] def layerProject [Fintype ι] (v : ι → ℝ) : (V × ι → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x i := ∑ a : ι, v a * x (i, a)
  map_add' _ _ := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem layerProject_apply [Fintype ι] (v : ι → ℝ) (x : V × ι → ℝ) (i : V) :
    layerProject v x i = ∑ a : ι, v a * x (i, a) := rfl

/-- Composing `layerProject v` with `layerEmbed v'` scales by `v ⬝ᵥ v'`. -/
theorem layerProject_layerEmbed [Fintype ι] (v v' : ι → ℝ) (u : V → ℝ) :
    layerProject v (layerEmbed v' u) = (v ⬝ᵥ v') • u := by
  ext i; simp only [layerProject_apply, layerEmbed_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `layerEmbed v` is injective whenever `v ⬝ᵥ v = 1`. -/
theorem layerEmbed_injective [Fintype ι] {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) :
    Function.Injective (layerEmbed (V := V) v) := fun _ _ h ↦ by
  simpa [layerProject_layerEmbed, hv] using congrArg (layerProject v) h

private theorem systemMatrix_mulVec_layerEmbed
    [Fintype V] [DecidableEq V] [Fintype ι]
    (G : MatrixWeightedNetwork V ι) {v : ι → ℝ} {lam : ℝ} {w : V → V → ℝ}
    (hdyn : G.dyn *ᵥ v = lam • v) (hadj : ∀ i j : V, G.adj i j *ᵥ v = w i j • v)
    (u : V → ℝ) :
    G.systemMatrix *ᵥ layerEmbed v u = layerEmbed v (scalarSystemMatrix w lam *ᵥ u) := by
  ext ⟨i, a⟩
  have hindeg : G.inDegree i *ᵥ v = (∑ t : V, w i t) • v := by
    rw [MatrixWeightedNetwork.inDegree_def, Matrix.sum_mulVec]; simp_rw [hadj, ← Finset.sum_smul]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, layerEmbed_apply,
    G.systemMatrix_apply, scalarSystemMatrix_apply]
  have hterm : ∀ j : V,
      ∑ b : ι, (if i = j then (G.dyn - G.inDegree i) a b else G.adj i j a b) * (u j * v b) =
        (if i = j then lam - ∑ t : V, w i t else w i j) * u j * v a := fun j ↦ by
    by_cases hij : i = j
    · subst hij
      have h1 : ∑ b : ι, (G.dyn a b - G.inDegree i a b) * (u i * v b) =
          u i * ((G.dyn *ᵥ v) a - (G.inDegree i *ᵥ v) a) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [↓reduceIte, Matrix.sub_apply, h1, hdyn, hindeg, Pi.smul_apply, smul_eq_mul]; ring
    · have h2 : ∑ b : ι, G.adj i j a b * (u j * v b) = u j * (G.adj i j *ᵥ v) a := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [hij, ↓reduceIte, h2, hadj i j, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm, ← Finset.sum_mul]

private theorem leaderInputMatrix_mulVec_lift
    [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (leaders : Finset V) (v : ι → ℝ) (c : {l : V // l ∈ leaders} → ℝ) :
    leaderInputMatrix leaders ι ℝ *ᵥ (fun q ↦ c q.1 * v q.2) =
      layerEmbed v (scalarLeaderMatrix leaders *ᵥ c) := by
  ext ⟨i, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, leaderInputMatrix_apply,
    layerEmbed_apply, scalarLeaderMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by by_cases hil : i = l.1 <;> simp [hil]

/-- If `v` is an eigenvector of `G.dyn` and each `G.adj i j` with weight `w i j`, `layerEmbed v`
maps `scalarControllableSubspace w lam G.leaders` into `G.controllableSubspace`. -/
theorem map_scalarControllableSubspace_le_controllableSubspace
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : MatrixWeightedNetwork V ι) {v : ι → ℝ} {lam : ℝ} {w : V → V → ℝ}
    (hdyn : G.dyn *ᵥ v = lam • v) (hadj : ∀ i j : V, G.adj i j *ᵥ v = w i j • v) :
    Submodule.map (layerEmbed v) (scalarControllableSubspace w lam G.leaders) ≤
      G.controllableSubspace := by
  rw [scalarControllableSubspace_eq_reachableSubmodule,
    G.controllableSubspace_eq_reachableSubmodule, Matrix.reachableSubmodule_def]
  refine Submodule.map_le_iff_le_comap.mpr (iSup_le fun k ↦ ?_)
  rintro x ⟨c, rfl⟩; rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_mul]; rw [← leaderInputMatrix_mulVec_lift]
    exact Matrix.mulVec_mem_reachableSubmodule _ _ _
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← systemMatrix_mulVec_layerEmbed G hdyn hadj]
    exact Matrix.map_mulVecLin_reachableSubmodule_le _ _ ⟨_, ih, rfl⟩

/-- Subspaces embedded along mutually orthogonal vectors are independent (`iSupIndep`). -/
theorem iSupIndep_map_layerEmbed [Fintype ι] [DecidableEq μ]
    {v : μ → ι → ℝ} (hv : ∀ m m' : μ, v m ⬝ᵥ v m' = if m = m' then 1 else 0)
    (W : μ → Submodule ℝ (V → ℝ)) :
    iSupIndep fun m : μ ↦ Submodule.map (layerEmbed (v m)) (W m) := by
  rw [iSupIndep_def]; intro m; refine Submodule.disjoint_def.mpr fun x hxm hrest ↦ ?_
  have hle : (⨆ m', ⨆ (_ : m' ≠ m), Submodule.map (layerEmbed (v m')) (W m')) ≤
      LinearMap.ker (layerProject (v m)) := iSup₂_le fun m' hm' _ ⟨u, _, hu⟩ ↦ by
    simp [← hu, LinearMap.mem_ker, layerProject_layerEmbed, hv m m', hm'.symm]
  obtain ⟨u, _, rfl⟩ := hxm
  have hker := LinearMap.mem_ker.mp (hle hrest)
  simp [layerProject_layerEmbed, hv m m] at hker; simp [hker]

/-- Independent layer embedding inequality: orthonormal decoupling via `rankOneProj (v m)` gives
`∑ m, finrank(scalarControllableSubspace) ≤ finrank G.controllableSubspace` and `D_m ≤ D_macro`. -/
theorem sum_finrank_scalarControllableSubspace_le
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (G : MatrixWeightedNetwork V ι) (v : μ → ι → ℝ) (lam : μ → ℝ) (w : μ → V → V → ℝ)
    (hv : ∀ m m' : μ, v m ⬝ᵥ v m' = if m = m' then 1 else 0)
    (hdyn : ∀ m : μ, G.dyn *ᵥ v m = lam m • v m)
    (hadj : ∀ i j : V, G.adj i j = ∑ m : μ, w m i j • rankOneProj (v m)) :
    (∑ m : μ, Module.finrank ℝ (scalarControllableSubspace (w m) (lam m) G.leaders)) ≤
        Module.finrank ℝ G.controllableSubspace ∧
      ∀ m : μ, scalarLayerDigraph (w m) ≤ G.macroDigraph := by
  have hadj_vec : ∀ (m : μ) (i j : V), G.adj i j *ᵥ v m = w m i j • v m := fun m i j ↦ by
    rw [hadj i j, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, rankOneProj_mulVec, hv, ite_smul, one_smul, zero_smul]; simp
  let S : μ → Submodule ℝ (V × ι → ℝ) :=
    fun m ↦ Submodule.map (layerEmbed (v m)) (scalarControllableSubspace (w m) (lam m) G.leaders)
  have hsum : Module.finrank ℝ ↥(⨆ m : μ, S m) =
      ∑ m : μ, Module.finrank ℝ (scalarControllableSubspace (w m) (lam m) G.leaders) := by
    rw [TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep (iSupIndep_map_layerEmbed hv _)]
    exact Finset.sum_congr rfl fun m _ ↦ (Submodule.equivMapOfInjective (layerEmbed (v m))
      (layerEmbed_injective (by simpa using hv m m))
      (scalarControllableSubspace (w m) (lam m) G.leaders)).finrank_eq.symm
  refine ⟨hsum ▸ Submodule.finrank_mono (iSup_le fun m ↦
      map_scalarControllableSubspace_le_controllableSubspace G (hdyn m) (hadj_vec m)),
    fun m u v' huv hzero ↦ ?_⟩
  simp only [scalarLayerDigraph_adj] at huv
  have hdot : (w m v' u • v m) ⬝ᵥ v m = 0 := by
    rw [show w m v' u • v m = 0 by simpa [hzero] using (hadj_vec m v' u).symm, zero_dotProduct]
  exact huv (by simpa [smul_dotProduct, hv m m] using hdot)

private def scalarIterVec [Fintype V] [DecidableEq V] (w : V → V → ℝ) (lam : ℝ)
    (leaders : Finset V) (r : ℕ) : V → ℝ :=
  (scalarSystemMatrix w lam ^ r * scalarLeaderMatrix leaders) *ᵥ fun _ ↦ 1

private theorem scalarIterVec_zero [Fintype V] [DecidableEq V] (w : V → V → ℝ) (lam : ℝ)
    (leaders : Finset V) (v : V) :
    scalarIterVec w lam leaders 0 v = if v ∈ leaders then 1 else 0 := by
  simp only [scalarIterVec, pow_zero, Matrix.one_mul, Matrix.mulVec, dotProduct,
    scalarLeaderMatrix_apply, mul_one]
  by_cases hv : v ∈ leaders
  · rw [Finset.sum_eq_single ⟨v, hv⟩ (fun l _ hlv ↦ ite_eq_right_iff.mpr fun h : v = l.1 ↦
      absurd (Subtype.ext h.symm) hlv) fun hm ↦ absurd (Finset.mem_univ _) hm]; simp [hv]
  · rw [Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h : v = l.1 ↦ absurd (h ▸ l.2) hv]
    simp [hv]

private theorem scalarIterVec_succ [Fintype V] [DecidableEq V] (w : V → V → ℝ) (lam : ℝ)
    (leaders : Finset V) (r : ℕ) (v : V) :
    scalarIterVec w lam leaders (r + 1) v =
      (lam - ∑ t : V, w v t) * scalarIterVec w lam leaders r v +
        ∑ u ∈ Finset.univ.erase v, w v u * scalarIterVec w lam leaders r u := by
  have hstep : scalarIterVec w lam leaders (r + 1) =
      scalarSystemMatrix w lam *ᵥ scalarIterVec w lam leaders r := by
    simp only [scalarIterVec, pow_succ', Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hstep, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  simp only [scalarSystemMatrix_apply, ↓reduceIte]
  exact congrArg _ (Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1.symm])

private theorem scalarIterVec_vanishing_and_pos
    [Fintype V] [DecidableEq V] {D : Digraph V} {w : V → V → ℝ} {lam : ℝ}
    {leaders : Finset V} (hw_nonneg : ∀ u v : V, 0 ≤ w v u)
    (hw_adj : ∀ u v : V, D.Adj u v ↔ 0 < w v u) :
    ∀ r : ℕ, (∀ v : V, (r : ℕ∞) < ldpDist D leaders v → scalarIterVec w lam leaders r v = 0) ∧
      (∀ v : V, ldpDist D leaders v = r → 0 < scalarIterVec w lam leaders r v) := by
  have hw0 : ∀ {u v : V}, ¬ D.Adj u v → w v u = 0 :=
    fun h ↦ le_antisymm (not_lt.mp ((hw_adj _ _).not.mp h)) (hw_nonneg _ _)
  intro r; induction r with
  | zero =>
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ by simp [scalarIterVec_zero, ldpDist_eq_zero_iff.mp hv]⟩
    have hne : v ∉ leaders := fun hm ↦ by
      rw [← ldpDist_eq_zero_iff (D := D)] at hm; simp [hm] at hv
    simp [scalarIterVec_zero, hne]
  | succ r ih =>
    have hzero : ∀ v : V, ((r + 1 : ℕ) : ℕ∞) < ldpDist D leaders v →
        scalarIterVec w lam leaders (r + 1) v = 0 := fun v hv ↦ by
      rw [scalarIterVec_succ, ih.1 v (lt_of_lt_of_le (Nat.cast_lt.mpr r.lt_succ_self) hv.le),
        mul_zero, zero_add]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hadj : D.Adj u v
      · have hru : (r : ℕ∞) < ldpDist D leaders u := by
          by_contra hle; rw [not_lt] at hle
          exact (not_lt.mpr ((ldpDist_le_succ_of_adj hadj).trans
            ((add_le_add hle le_rfl).trans_eq (by norm_cast)))) hv
        rw [ih.1 u hru, mul_zero]
      · rw [hw0 hadj, zero_mul]
    refine ⟨hzero, fun v hv ↦ ?_⟩
    rw [scalarIterVec_succ, ih.1 v (hv ▸ Nat.cast_lt.mpr r.lt_succ_self), mul_zero, zero_add]
    obtain ⟨u₀, hu₀_dist, hu₀_adj⟩ := exists_adj_of_ldpDist_eq_succ hv
    have hu₀_ne : u₀ ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨fun h ↦ by
      subst h; rw [hu₀_dist] at hv; exact r.lt_succ_self.ne (Nat.cast_injective hv),
      Finset.mem_univ u₀⟩
    refine Finset.sum_pos' (fun u _ ↦ ?_)
      ⟨u₀, hu₀_ne, mul_pos ((hw_adj u₀ v).mp hu₀_adj) (ih.2 u₀ hu₀_dist)⟩
    by_cases hadj : D.Adj u v
    · have htri := ldpDist_le_succ_of_adj (leaders := leaders) hadj; rw [hv] at htri
      have hle : (r : ℕ∞) ≤ ldpDist D leaders u := by
        cases hu : ldpDist D leaders u with
        | top => simp
        | coe d =>
          rw [hu] at htri
          exact Nat.cast_le.mpr (Nat.succ_le_succ_iff.mp (by exact_mod_cast htri))
      rcases eq_or_lt_of_le hle with hEq | hLt
      · exact mul_nonneg (hw_nonneg u v) (ih.2 u hEq.symm).le
      · rw [ih.1 u hLt, mul_zero]
    · rw [hw0 hadj, zero_mul]

/-- Single-layer LDP lower bound: for nonnegative scalar weights matching `D`, the controllable
subspace dimension is at least `ldpPartitionCard D leaders = d_max + 1`. -/
theorem ldpPartitionCard_le_finrank_scalarControllableSubspace
    [Fintype V] [DecidableEq V] (D : Digraph V) (w : V → V → ℝ) (lam : ℝ)
    {leaders : Finset V} (hle : leaders.Nonempty)
    (hw_nonneg : ∀ u v : V, 0 ≤ w v u) (hw_adj : ∀ u v : V, D.Adj u v ↔ 0 < w v u) :
    ldpPartitionCard D leaders ≤
      Module.finrank ℝ (scalarControllableSubspace w lam leaders) := by
  classical
  let dmax := ldpMaxDist D leaders
  have hcell : ∀ r : Fin (dmax + 1), ∃ u : V, ldpDist D leaders u = (r : ℕ) := fun r ↦
    let ⟨_, hv_max⟩ := exists_ldpDist_eq_ldpMaxDist D hle
    exists_ldpDist_eq_of_le hv_max (Nat.lt_succ_iff.mp r.isLt)
  choose u hu using hcell
  let y : Fin (dmax + 1) → (V → ℝ) := fun r ↦ scalarIterVec w lam leaders r
  have hy_mem : ∀ r : Fin (dmax + 1), y r ∈ scalarControllableSubspace w lam leaders := fun r ↦ by
    rw [scalarControllableSubspace_eq_reachableSubmodule]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ r (fun _ ↦ 1)
  have hy_li : LinearIndependent ℝ y := by
    rw [Fintype.linearIndependent_iff]; intro c hc r; by_contra hne
    let S : Finset (Fin (dmax + 1)) := Finset.univ.filter fun s ↦ c s ≠ 0
    let s := S.max' ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩⟩
    have hs_mem : c s ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
    have hsum := congrFun hc (u s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
    have hsingle : (∑ j : Fin (dmax + 1), c j * y j (u s)) = c s * y s (u s) := by
      refine Finset.sum_eq_single s (fun j _ hjs ↦ ?_) (fun h ↦ absurd (Finset.mem_univ s) h)
      rcases lt_or_gt_of_ne hjs with hlt | hgt
      · dsimp only [y]; rw [(scalarIterVec_vanishing_and_pos hw_nonneg hw_adj j).1 (u s)
          (hu s ▸ Nat.cast_lt.mpr hlt), mul_zero]
      · have hcj : c j = 0 := by
          by_contra hne'; exact (not_le.mpr hgt)
            (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩))
        rw [hcj, zero_mul]
    rw [hsingle] at hsum
    exact mul_ne_zero hs_mem
      ((scalarIterVec_vanishing_and_pos hw_nonneg hw_adj s).2 (u s) (hu s)).ne' hsum
  calc ldpPartitionCard D leaders = Fintype.card (Fin (dmax + 1)) := by
        simp [ldpPartitionCard, dmax]
    _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range y)) := by rw [finrank_span_eq_card hy_li]
    _ ≤ Module.finrank ℝ (scalarControllableSubspace w lam leaders) :=
      Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hy_mem))

/-- Layer-specific lower bound for a single decoupled network with nonnegative layer weights. -/
theorem sum_ldpPartitionCard_le_finrank_controllableSubspace
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (G : MatrixWeightedNetwork V ι) (v : μ → ι → ℝ) (lam : μ → ℝ) (w : μ → V → V → ℝ)
    (D : μ → Digraph V) (hle : G.leaders.Nonempty)
    (hv : ∀ m m' : μ, v m ⬝ᵥ v m' = if m = m' then 1 else 0)
    (hdyn : ∀ m : μ, G.dyn *ᵥ v m = lam m • v m)
    (hadj : ∀ i j : V, G.adj i j = ∑ m : μ, w m i j • rankOneProj (v m))
    (hw_nonneg : ∀ m : μ, ∀ u v' : V, 0 ≤ w m v' u)
    (hw_adj : ∀ m : μ, ∀ u v' : V, (D m).Adj u v' ↔ 0 < w m v' u) :
    (∑ m : μ, ldpPartitionCard (D m) G.leaders) ≤ Module.finrank ℝ G.controllableSubspace :=
  le_trans (Finset.sum_le_sum fun m _ ↦ ldpPartitionCard_le_finrank_scalarControllableSubspace
      (D m) (w m) (lam m) hle (hw_nonneg m) (hw_adj m))
    (sum_finrank_scalarControllableSubspace_le G v lam w hv hdyn hadj).1

/-- Layer-specific Squeeze Theorem for SSCS (sharp repaired form): over an admissible family `adm`
decoupling along `v : μ → ι → ℝ` matching `D`, `∑ m, |π_LDP^{(m)}| ≤ sscsMinDim adm ≤ |κ| * |ι|`. -/
theorem squeeze_theorem_sscs
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    [Fintype κ] [DecidableEq κ]
    (adm : Set (MatrixWeightedNetwork V ι)) (hadm : adm.Nonempty)
    (leaders : Finset V) (hle : leaders.Nonempty) (v : μ → ι → ℝ) (D : μ → Digraph V)
    (hv : ∀ m m' : μ, v m ⬝ᵥ v m' = if m = m' then 1 else 0)
    (hadm_decouple : ∀ G ∈ adm, G.leaders = leaders ∧ ∃ (lam : μ → ℝ) (w : μ → V → V → ℝ),
      (∀ m : μ, G.dyn *ᵥ v m = lam m • v m) ∧
      (∀ i j : V, G.adj i j = ∑ m : μ, w m i j • rankOneProj (v m)) ∧
      (∀ m : μ, ∀ u v' : V, 0 ≤ w m v' u) ∧
      (∀ m : μ, ∀ u v' : V, (D m).Adj u v' ↔ 0 < w m v' u))
    {G_jm : MatrixWeightedNetwork V ι} (hG_jm : G_jm ∈ adm)
    {π : V → κ} (hπ : IsMatrixEquitable π G_jm.adj)
    (hsingle : ∀ l ∈ G_jm.leaders, ∀ u : V, π u = π l → u = l) :
    (∑ m : μ, ldpPartitionCard (D m) leaders) ≤ sscsMinDim adm ∧
      sscsMinDim adm ≤ Fintype.card κ * Fintype.card ι := by
  refine ⟨?_, sscsMinDim_le adm hG_jm hπ hsingle⟩
  rw [sscsMinDim_def]; refine le_csInf (hadm.image _) fun _ ⟨G, hG, hGeq⟩ ↦ ?_
  subst hGeq; obtain ⟨hlead, lam, w, hdyn, hadj, hw_nonneg, hw_adj⟩ := hadm_decouple G hG
  rw [← hlead]; exact sum_ldpPartitionCard_le_finrank_controllableSubspace G v lam w D
    (hlead ▸ hle) hv hdyn hadj hw_nonneg hw_adj

/-- Tightness comparison against the macroscopic DP: `|μ| * |π_DP| ≤ ∑ m, |π_LDP^{(m)}|`. -/
theorem sum_macro_card_le_sum_ldpPartitionCard [Fintype V] [Fintype μ]
    (D_macro : Digraph V) (D : μ → Digraph V) (leaders : Finset V)
    (hsub : ∀ m : μ, D m ≤ D_macro)
    (hreach : ∀ m : μ, ∀ v : V, ldpDist D_macro leaders v < ⊤ → ldpDist (D m) leaders v < ⊤) :
    Fintype.card μ * ldpPartitionCard D_macro leaders ≤
      ∑ m : μ, ldpPartitionCard (D m) leaders :=
  le_trans (by simp : Fintype.card μ * ldpPartitionCard D_macro leaders ≤
      ∑ _m : μ, ldpPartitionCard D_macro leaders)
    (Finset.sum_le_sum fun m _ ↦ macro_card_le_ldp_card (hsub m) leaders (hreach m))

end SqueezeTheorem

section OptimalBasis

variable {V ι κ R S : Type*}

/-- Row-major vectorization `vecMat M : (ι × ι) → R` of a square matrix `M : Matrix ι ι R`. -/
@[expose] def vecMat (M : Matrix ι ι R) : (ι × ι) → R := fun p ↦ M p.1 p.2

@[simp] theorem vecMat_apply (M : Matrix ι ι R) (a b : ι) : vecMat M (a, b) = M a b := rfl

/-- Symmetry difference matrix `S_π` (`vec(∑_{t ∈ V_j} A_{rt} - ∑_{t ∈ V_j} A_{st})`). -/
@[expose] def symDiffMatrix [Fintype V] [DecidableEq κ] [AddCommGroup R]
    (adj : V → V → Matrix ι ι R) (π : V → κ) :
    Matrix (ι × ι) { q : (V × V) × κ // π q.1.1 = π q.1.2 } R :=
  Matrix.of fun p q ↦
    vecMat (∑ t ∈ Finset.univ.filter (fun t ↦ π t = q.1.2), adj q.1.1.1 t -
      ∑ t ∈ Finset.univ.filter (fun t ↦ π t = q.1.2), adj q.1.1.2 t) p

@[simp] theorem symDiffMatrix_apply [Fintype V] [DecidableEq κ] [AddCommGroup R]
    (adj : V → V → Matrix ι ι R) (π : V → κ) (p : ι × ι)
    (q : { q : (V × V) × κ // π q.1.1 = π q.1.2 }) :
    symDiffMatrix adj π p q =
      (∑ t ∈ Finset.univ.filter (fun t ↦ π t = q.1.2), adj q.1.1.1 t p.1 p.2) -
        ∑ t ∈ Finset.univ.filter (fun t ↦ π t = q.1.2), adj q.1.1.2 t p.1 p.2 := by
  simp [symDiffMatrix, vecMat, Matrix.sum_apply]

/-- Mapping a ring homomorphism across `symDiffMatrix` commutes with mapping `adj`. -/
theorem symDiffMatrix_map [Fintype V] [DecidableEq κ] [Ring R] [Ring S]
    (f : R →+* S) (adj : V → V → Matrix ι ι R) (π : V → κ) :
    (symDiffMatrix adj π).map f = symDiffMatrix (fun i j ↦ (adj i j).map f) π := by
  ext p q; simp [map_sub, map_sum]

/-- Shortcut matrix `W_short` collecting `vec(A_{vu})` for directed shortcut edges `(u, v)`. -/
@[expose] def shortcutMatrix (adj : V → V → Matrix ι ι R) (E_short : Finset (V × V)) :
    Matrix (ι × ι) { e : V × V // e ∈ E_short } R :=
  Matrix.of fun p e ↦ vecMat (adj e.1.2 e.1.1) p

@[simp] theorem shortcutMatrix_apply (adj : V → V → Matrix ι ι R) (E_short : Finset (V × V))
    (p : ι × ι) (e : { e : V × V // e ∈ E_short }) :
    shortcutMatrix adj E_short p e = adj e.1.2 e.1.1 p.1 p.2 := rfl

/-- Mapping a function across `shortcutMatrix` commutes with mapping `adj`. -/
theorem shortcutMatrix_map (f : R → S) (adj : V → V → Matrix ι ι R) (E_short : Finset (V × V)) :
    (shortcutMatrix adj E_short).map f = shortcutMatrix (fun i j ↦ (adj i j).map f) E_short := rfl

/-- Augmented null-space intersection matrix `H = [S_π | W_short]`. -/
@[expose] def intersectionMatrix [Fintype V] [DecidableEq κ] [AddCommGroup R]
    (adj : V → V → Matrix ι ι R) (π : V → κ) (E_short : Finset (V × V)) :
    Matrix (ι × ι)
      ({ q : (V × V) × κ // π q.1.1 = π q.1.2 } ⊕ { e : V × V // e ∈ E_short }) R :=
  Matrix.fromCols (symDiffMatrix adj π) (shortcutMatrix adj E_short)

@[simp] theorem intersectionMatrix_apply_inl [Fintype V] [DecidableEq κ] [AddCommGroup R]
    (adj : V → V → Matrix ι ι R) (π : V → κ) (E_short : Finset (V × V))
    (p : ι × ι) (q : { q : (V × V) × κ // π q.1.1 = π q.1.2 }) :
    intersectionMatrix adj π E_short p (Sum.inl q) = symDiffMatrix adj π p q := rfl

@[simp] theorem intersectionMatrix_apply_inr [Fintype V] [DecidableEq κ] [AddCommGroup R]
    (adj : V → V → Matrix ι ι R) (π : V → κ) (E_short : Finset (V × V))
    (p : ι × ι) (e : { e : V × V // e ∈ E_short }) :
    intersectionMatrix adj π E_short p (Sum.inr e) = shortcutMatrix adj E_short p e := rfl

/-- Mapping a ring homomorphism across `intersectionMatrix` commutes with mapping `adj`. -/
theorem intersectionMatrix_map [Fintype V] [DecidableEq κ] [Ring R] [Ring S]
    (f : R →+* S) (adj : V → V → Matrix ι ι R) (π : V → κ) (E_short : Finset (V × V)) :
    (intersectionMatrix adj π E_short).map f =
      intersectionMatrix (fun i j ↦ (adj i j).map f) π E_short := by
  rw [intersectionMatrix, Matrix.fromCols_map, symDiffMatrix_map, shortcutMatrix_map,
    ← intersectionMatrix]

/-- `p ᵥ* S_π = 0` iff `π` is scalar-equitable on `fun i j ↦ vecMat (adj i j) ⬝ᵥ p`. -/
theorem vecMul_symDiffMatrix_eq_zero_iff [Fintype V] [DecidableEq κ] [Fintype ι]
    (adj : V → V → Matrix ι ι ℝ) (π : V → κ) (p : (ι × ι) → ℝ) :
    p ᵥ* symDiffMatrix adj π = 0 ↔
      IsScalarLayerEquitable π (fun i j ↦ vecMat (adj i j) ⬝ᵥ p) := by
  have hcol : ∀ q : { q : (V × V) × κ // π q.1.1 = π q.1.2 },
      (p ᵥ* symDiffMatrix adj π) q =
        (∑ t ∈ Finset.univ.filter (fun t ↦ π t = q.1.2), vecMat (adj q.1.1.1 t) ⬝ᵥ p) -
          ∑ t ∈ Finset.univ.filter (fun t ↦ π t = q.1.2), vecMat (adj q.1.1.2 t) ⬝ᵥ p := by
    intro q; simp only [Matrix.vecMul, dotProduct, symDiffMatrix_apply, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp [vecMat, mul_comm]
  exact ⟨fun hp r s hrs c ↦ sub_eq_zero.mp (by simpa [hcol] using congrFun hp ⟨((r, s), c), hrs⟩),
    fun hp ↦ by ext q; rw [Pi.zero_apply, hcol, sub_eq_zero]; exact hp q.1.1.1 q.1.1.2 q.2 q.1.2⟩

/-- Left multiplication `p ᵥ* W_short = 0` holds iff `p` annihilates all shortcut edges. -/
theorem vecMul_shortcutMatrix_eq_zero_iff [Fintype ι]
    (adj : V → V → Matrix ι ι ℝ) (E_short : Finset (V × V)) (p : (ι × ι) → ℝ) :
    p ᵥ* shortcutMatrix adj E_short = 0 ↔ ∀ e ∈ E_short, vecMat (adj e.2 e.1) ⬝ᵥ p = 0 := by
  have hentry : ∀ e : { e : V × V // e ∈ E_short },
      (p ᵥ* shortcutMatrix adj E_short) e = vecMat (adj e.1.2 e.1.1) ⬝ᵥ p := fun e ↦ by
    simp only [Matrix.vecMul, dotProduct, shortcutMatrix_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [vecMat, mul_comm]
  exact ⟨fun hp e he ↦ by simpa [hentry] using congrFun hp ⟨e, he⟩,
    fun hp ↦ by ext e; rw [Pi.zero_apply, hentry]; exact hp e.1 e.2⟩

/-- `p ᵥ* H = 0` iff `p` induces scalar equitable `π` and eliminates `E_short`. -/
theorem vecMul_intersectionMatrix_eq_zero_iff [Fintype V] [DecidableEq κ] [Fintype ι]
    (adj : V → V → Matrix ι ι ℝ) (π : V → κ) (E_short : Finset (V × V)) (p : (ι × ι) → ℝ) :
    p ᵥ* intersectionMatrix adj π E_short = 0 ↔
      IsScalarLayerEquitable π (fun i j ↦ vecMat (adj i j) ⬝ᵥ p) ∧
        ∀ e ∈ E_short, vecMat (adj e.2 e.1) ⬝ᵥ p = 0 := by
  rw [intersectionMatrix, Matrix.vecMul_fromCols, ← vecMul_symDiffMatrix_eq_zero_iff,
    ← vecMul_shortcutMatrix_eq_zero_iff]
  exact ⟨fun h ↦ ⟨funext fun q ↦ by simpa using congrFun h (Sum.inl q),
      funext fun e ↦ by simpa using congrFun h (Sum.inr e)⟩,
    fun ⟨h1, h2⟩ ↦ by ext (q | e) <;> simp [h1, h2]⟩

/-- Transpose characterization of the left null-space intersection condition `Hᵀ *ᵥ p = 0`. -/
theorem transpose_mulVec_intersectionMatrix_eq_zero_iff [Fintype V] [DecidableEq κ] [Fintype ι]
    (adj : V → V → Matrix ι ι ℝ) (π : V → κ) (E_short : Finset (V × V)) (p : (ι × ι) → ℝ) :
    (intersectionMatrix adj π E_short)ᵀ *ᵥ p = 0 ↔
      IsScalarLayerEquitable π (fun i j ↦ vecMat (adj i j) ⬝ᵥ p) ∧
        ∀ e ∈ E_short, vecMat (adj e.2 e.1) ⬝ᵥ p = 0 := by
  rw [Matrix.mulVec_transpose, vecMul_intersectionMatrix_eq_zero_iff]

/-- Rank-nullity identity for `Hᵀ`: `finrank ℝ (ker Hᵀ.mulVecLin) + H.rank = Fintype.card α`. -/
theorem finrank_ker_transpose_add_rank {α β : Type*} [Fintype α] [Fintype β]
    (H : Matrix α β ℝ) :
    Module.finrank ℝ (LinearMap.ker Hᵀ.mulVecLin) + H.rank = Fintype.card α := by
  have hr : Module.finrank ℝ (LinearMap.range Hᵀ.mulVecLin) = H.rank := by
    rw [← Matrix.rank, Matrix.rank_transpose]
  have hrn := LinearMap.finrank_range_add_finrank_ker Hᵀ.mulVecLin
  rwa [hr, Module.finrank_fintype_fun_eq_card, add_comm] at hrn

/-- A nonzero vector lies in the left null-space of `H` iff `H.rank < Fintype.card α`. -/
theorem exists_transpose_mulVec_eq_zero_iff_rank_lt {α β : Type*} [Fintype α] [Fintype β]
    (H : Matrix α β ℝ) : (∃ p : α → ℝ, p ≠ 0 ∧ Hᵀ *ᵥ p = 0) ↔ H.rank < Fintype.card α := by
  have hdim := finrank_ker_transpose_add_rank H
  have hker : (∃ p : α → ℝ, p ≠ 0 ∧ Hᵀ *ᵥ p = 0) ↔ LinearMap.ker Hᵀ.mulVecLin ≠ ⊥ := by
    rw [ne_eq, Submodule.eq_bot_iff]; push Not
    exact ⟨fun ⟨p, hp0, hp⟩ ↦ ⟨p, LinearMap.mem_ker.mpr hp, hp0⟩,
      fun ⟨p, hp, hp0⟩ ↦ ⟨p, hp0, LinearMap.mem_ker.mp hp⟩⟩
  rw [hker, ne_eq, ← Submodule.finrank_eq_zero (R := ℝ)]; omega

/-- Optimal basis exists for `(π, E_short)` iff `rank H < Fintype.card (ι × ι)`. -/
theorem exists_optimalBasis_iff_rank_lt [Fintype V] [Fintype κ] [DecidableEq κ] [Fintype ι]
    (adj : V → V → Matrix ι ι ℝ) (π : V → κ) (E_short : Finset (V × V)) :
    (∃ p : (ι × ι) → ℝ, p ≠ 0 ∧
        IsScalarLayerEquitable π (fun i j ↦ vecMat (adj i j) ⬝ᵥ p) ∧
        ∀ e ∈ E_short, vecMat (adj e.2 e.1) ⬝ᵥ p = 0) ↔
      (intersectionMatrix adj π E_short).rank < Fintype.card (ι × ι) := by
  simp_rw [← transpose_mulVec_intersectionMatrix_eq_zero_iff]
  exact exists_transpose_mulVec_eq_zero_iff_rank_lt _

end OptimalBasis

section GenericRankAndExistence

variable {α β σ ι V κ : Type*}

/-- Generic rank `g-rank(H_pat)` of a symbolic multivariate-polynomial matrix `H_pat` over `ℝ`. -/
@[expose] noncomputable def genericRank [Fintype β] (H_pat : Matrix α β (MvPolynomial σ ℝ)) : ℕ :=
  sSup (Set.range fun lam : σ → ℝ ↦ (H_pat.map (MvPolynomial.eval lam)).rank)

/-- Every specialization `H_pat(lam)` has rank at most `genericRank H_pat`. -/
theorem rank_map_eval_le_genericRank [Fintype β] (H_pat : Matrix α β (MvPolynomial σ ℝ))
    (lam : σ → ℝ) : (H_pat.map (MvPolynomial.eval lam)).rank ≤ genericRank H_pat :=
  le_csSup ⟨Fintype.card β, fun _ ⟨mu, hmu⟩ ↦
    hmu ▸ (H_pat.map (MvPolynomial.eval mu)).rank_le_card_width⟩ ⟨lam, rfl⟩

/-- `genericRank H_pat` is at most the column count `Fintype.card β`. -/
theorem genericRank_le_card_width [Fintype β] (H_pat : Matrix α β (MvPolynomial σ ℝ)) :
    genericRank H_pat ≤ Fintype.card β :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun _ ↦ Matrix.rank_le_card_width _)

/-- `genericRank H_pat` is at most the row count `Fintype.card α`. -/
theorem genericRank_le_card_height [Fintype α] [Fintype β]
    (H_pat : Matrix α β (MvPolynomial σ ℝ)) : genericRank H_pat ≤ Fintype.card α :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun _ ↦ Matrix.rank_le_card_height _)

/-- The generic rank is attained by at least one parameter vector `lam₀ : σ → ℝ`. -/
theorem exists_eval_rank_eq_genericRank [Fintype β] (H_pat : Matrix α β (MvPolynomial σ ℝ)) :
    ∃ lam₀ : σ → ℝ, (H_pat.map (MvPolynomial.eval lam₀)).rank = genericRank H_pat :=
  Nat.sSup_mem (Set.range_nonempty _)
    ⟨Fintype.card β, Set.forall_mem_range.mpr fun _ ↦ Matrix.rank_le_card_width _⟩

/-- `genericRank H_pat < Fintype.card α` holds iff every specialization has rank `< card α`. -/
theorem genericRank_lt_iff_forall_rank_lt [Fintype α] [Fintype β]
    (H_pat : Matrix α β (MvPolynomial σ ℝ)) :
    genericRank H_pat < Fintype.card α ↔
      ∀ lam : σ → ℝ, (H_pat.map (MvPolynomial.eval lam)).rank < Fintype.card α :=
  ⟨fun hlt lam ↦ lt_of_le_of_lt (rank_map_eval_le_genericRank H_pat lam) hlt,
    fun hforall ↦ let ⟨lam₀, hlam₀⟩ := exists_eval_rank_eq_genericRank H_pat
      hlam₀ ▸ hforall lam₀⟩

/-- When `genericRank H_pat < Fintype.card (ι × ι)`, a nonzero left null-space vector exists
everywhere in `σ → ℝ`. -/
theorem exists_optimalBasis_everywhere_of_genericRank_lt [Fintype ι] [Fintype β]
    (H_pat : Matrix (ι × ι) β (MvPolynomial σ ℝ))
    (hgr : genericRank H_pat < Fintype.card (ι × ι)) (lam : σ → ℝ) :
    ∃ p : (ι × ι) → ℝ, p ≠ 0 ∧ (H_pat.map (MvPolynomial.eval lam))ᵀ *ᵥ p = 0 :=
  (exists_transpose_mulVec_eq_zero_iff_rank_lt _).mpr
    ((genericRank_lt_iff_forall_rank_lt H_pat).mp hgr lam)

/-- Network specialization: if `genericRank (intersectionMatrix adj_pat π E_short) < d^2`, an
optimal basis solving `π` and `E_short` exists everywhere. -/
theorem exists_optimalBasis_network_everywhere_of_genericRank_lt
    [Fintype V] [Fintype κ] [DecidableEq κ] [Fintype ι]
    (adj_pat : V → V → Matrix ι ι (MvPolynomial σ ℝ)) (π : V → κ) (E_short : Finset (V × V))
    (hgr : genericRank (intersectionMatrix adj_pat π E_short) < Fintype.card (ι × ι))
    (lam : σ → ℝ) :
    ∃ p : (ι × ι) → ℝ, p ≠ 0 ∧
      IsScalarLayerEquitable π
        (fun i j ↦ vecMat ((adj_pat i j).map (MvPolynomial.eval lam)) ⬝ᵥ p) ∧
      ∀ e ∈ E_short, vecMat ((adj_pat e.2 e.1).map (MvPolynomial.eval lam)) ⬝ᵥ p = 0 := by
  refine (exists_optimalBasis_iff_rank_lt _ π E_short).mpr ?_
  rw [← intersectionMatrix_map (MvPolynomial.eval lam)]
  exact (genericRank_lt_iff_forall_rank_lt _).mp hgr lam

/-- When `genericRank H_pat < Fintype.card (ι × ι)`, an optimal basis exists Lebesgue-a.e. -/
theorem ae_exists_optimalBasis_of_genericRank_lt [Fintype ι] [Fintype β] [Fintype σ]
    (H_pat : Matrix (ι × ι) β (MvPolynomial σ ℝ))
    (hgr : genericRank H_pat < Fintype.card (ι × ι)) :
    ∀ᵐ lam ∂(MeasureTheory.volume : MeasureTheory.Measure (σ → ℝ)),
      ∃ p : (ι × ι) → ℝ, p ≠ 0 ∧ (H_pat.map (MvPolynomial.eval lam))ᵀ *ᵥ p = 0 :=
  Filter.Eventually.of_forall (exists_optimalBasis_everywhere_of_genericRank_lt H_pat hgr)

/-- Network specialization of Lebesgue-almost-everywhere existence of an optimal basis. -/
theorem ae_exists_optimalBasis_network_of_genericRank_lt
    [Fintype V] [Fintype κ] [DecidableEq κ] [Fintype ι] [Fintype σ]
    (adj_pat : V → V → Matrix ι ι (MvPolynomial σ ℝ)) (π : V → κ) (E_short : Finset (V × V))
    (hgr : genericRank (intersectionMatrix adj_pat π E_short) < Fintype.card (ι × ι)) :
    ∀ᵐ lam ∂(MeasureTheory.volume : MeasureTheory.Measure (σ → ℝ)),
      ∃ p : (ι × ι) → ℝ, p ≠ 0 ∧
        IsScalarLayerEquitable π
          (fun i j ↦ vecMat ((adj_pat i j).map (MvPolynomial.eval lam)) ⬝ᵥ p) ∧
        ∀ e ∈ E_short, vecMat ((adj_pat e.2 e.1).map (MvPolynomial.eval lam)) ⬝ᵥ p = 0 :=
  Filter.Eventually.of_forall
    (exists_optimalBasis_network_everywhere_of_genericRank_lt adj_pat π E_short hgr)

/-- Algebraic variety nullity: if `genericRank H_pat = card α`, rank drop has `volume = 0`. -/
theorem volume_rank_lt_eq_zero_of_genericRank_eq [Fintype α] [Fintype β] [Fintype σ]
    (H_pat : Matrix α β (MvPolynomial σ ℝ)) (hgr : genericRank H_pat = Fintype.card α) :
    MeasureTheory.volume
      { lam : σ → ℝ | (H_pat.map (MvPolynomial.eval lam)).rank < Fintype.card α } = 0 := by
  obtain ⟨lam₀, hlam₀⟩ := exists_eval_rank_eq_genericRank H_pat
  obtain ⟨r, c, hdet₀⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (hgr ▸ hlam₀).ge
  let P : MvPolynomial σ ℝ := (H_pat.submatrix r c).det
  have heval_det : ∀ lam : σ → ℝ, MvPolynomial.eval lam P =
      ((H_pat.map (MvPolynomial.eval lam)).submatrix r c).det := fun lam ↦ by
    rw [show (H_pat.map (MvPolynomial.eval lam)).submatrix r c =
      (H_pat.submatrix r c).map (MvPolynomial.eval lam) by ext _ _; rfl]
    exact RingHom.map_det (MvPolynomial.eval lam) (H_pat.submatrix r c)
  have hP : P ≠ 0 := fun h0 ↦ hdet₀ (by
    have h := congrArg (MvPolynomial.eval lam₀) h0; rw [heval_det, map_zero] at h; exact h)
  have hsub : { lam : σ → ℝ | (H_pat.map (MvPolynomial.eval lam)).rank < Fintype.card α } ⊆
      { lam : σ → ℝ | MvPolynomial.eval lam P = 0 } := fun lam hlt ↦ by
    change MvPolynomial.eval lam P = 0; by_contra hne; rw [heval_det] at hne
    exact (not_lt.mpr (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, hne⟩)) hlt
  exact measure_mono_null hsub (MvPolynomial.volume_setOfPred_eval_eq_zero P hP)

/-- Full-generic-rank nullity: when `genericRank H_pat = d^2`, optimal basis locus has
`volume = 0`. -/
theorem volume_optimalBasis_eq_zero_of_genericRank_eq [Fintype ι] [Fintype β] [Fintype σ]
    (H_pat : Matrix (ι × ι) β (MvPolynomial σ ℝ))
    (hgr : genericRank H_pat = Fintype.card (ι × ι)) :
    MeasureTheory.volume { lam : σ → ℝ |
      ∃ p : (ι × ι) → ℝ, p ≠ 0 ∧ (H_pat.map (MvPolynomial.eval lam))ᵀ *ᵥ p = 0 } = 0 := by
  rw [show { lam : σ → ℝ | ∃ p : (ι × ι) → ℝ, p ≠ 0 ∧
      (H_pat.map (MvPolynomial.eval lam))ᵀ *ᵥ p = 0 } =
    { lam : σ → ℝ | (H_pat.map (MvPolynomial.eval lam)).rank < Fintype.card (ι × ι) } by
    ext lam; exact exists_transpose_mulVec_eq_zero_iff_rank_lt _]
  exact volume_rank_lt_eq_zero_of_genericRank_eq H_pat hgr

/-- Network full-generic-rank nullity: when `genericRank H_pat = d^2`, optimal basis has
`volume = 0`. -/
theorem volume_optimalBasis_network_eq_zero_of_genericRank_eq
    [Fintype V] [Fintype κ] [DecidableEq κ] [Fintype ι] [Fintype σ]
    (adj_pat : V → V → Matrix ι ι (MvPolynomial σ ℝ)) (π : V → κ) (E_short : Finset (V × V))
    (hgr : genericRank (intersectionMatrix adj_pat π E_short) = Fintype.card (ι × ι)) :
    MeasureTheory.volume { lam : σ → ℝ | ∃ p : (ι × ι) → ℝ, p ≠ 0 ∧
      IsScalarLayerEquitable π
        (fun i j ↦ vecMat ((adj_pat i j).map (MvPolynomial.eval lam)) ⬝ᵥ p) ∧
      ∀ e ∈ E_short, vecMat ((adj_pat e.2 e.1).map (MvPolynomial.eval lam)) ⬝ᵥ p = 0 } = 0 := by
  rw [show { lam : σ → ℝ | ∃ p : (ι × ι) → ℝ, p ≠ 0 ∧ IsScalarLayerEquitable π
      (fun i j ↦ vecMat ((adj_pat i j).map (MvPolynomial.eval lam)) ⬝ᵥ p) ∧
      ∀ e ∈ E_short, vecMat ((adj_pat e.2 e.1).map (MvPolynomial.eval lam)) ⬝ᵥ p = 0 } =
      { lam : σ → ℝ | ∃ p : (ι × ι) → ℝ, p ≠ 0 ∧
        ((intersectionMatrix adj_pat π E_short).map (MvPolynomial.eval lam))ᵀ *ᵥ p = 0 } by
    ext lam; refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
    rw [intersectionMatrix_map (MvPolynomial.eval lam),
      transpose_mulVec_intersectionMatrix_eq_zero_iff]]
  exact volume_optimalBasis_eq_zero_of_genericRank_eq _ hgr

end GenericRankAndExistence

end Papers.arxiv_2607_27852
