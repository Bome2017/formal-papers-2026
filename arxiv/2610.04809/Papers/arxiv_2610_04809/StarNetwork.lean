module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.GesselViennot
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.FinCases

/-!
# Planar Networks, Simple Star Networks, and Path Matrices

Formalizes planar networks $\mathcal{F}_n$, simple star networks $F_{[a,b]}$, trivial network
$F_\emptyset$, concatenations $E \circ F$ and $E \bullet F$, path matrices $B = (b_{i,j})$, path
families $\Pi_{I,J}(F)$, Lindström–Gessel–Viennot minor expansion, and permanental minor formulas
from Sections 2–3 of Pan, Skandera, and Wang (`arXiv:2610.04809`), using standard Lean axioms.

## Formalization Notes

None.
-/
public section
open Finset Matrix TauCeti
namespace Papers.arxiv_2610_04809
/-- Vertices of a layered planar network of order `n`: `n` sources, interior `IntV`, `n` sinks. -/
inductive NetVertex (n : ℕ) (IntV : Type) : Type
  | src (i : Fin n) | mid (v : IntV) | snk (j : Fin n) deriving DecidableEq
/-- Equivalence between `NetVertex n IntV` and `Fin n ⊕ IntV ⊕ Fin n`. -/
@[expose] def netVertexEquiv (n : ℕ) (IntV : Type) : NetVertex n IntV ≃ Fin n ⊕ IntV ⊕ Fin n :=
  ⟨fun | .src i => .inl i | .mid v => .inr (.inl v) | .snk j => .inr (.inr j),
   fun | .inl i => .src i | .inr (.inl v) => .mid v | .inr (.inr j) => .snk j,
   fun x ↦ by cases x <;> rfl, fun x ↦ by rcases x with i | v | j <;> rfl⟩
theorem netVertexEquiv_def (n : ℕ) (IntV : Type) : (netVertexEquiv n IntV : _ → _) =
    fun | .src i => .inl i | .mid v => .inr (.inl v) | .snk j => .inr (.inr j) := rfl
@[simp, grind =] theorem netVertexEquiv_src (n : ℕ) (IntV : Type) (i : Fin n) :
    netVertexEquiv n IntV (.src i) = .inl i := rfl
@[simp, grind =] theorem netVertexEquiv_mid (n : ℕ) (IntV : Type) (v : IntV) :
    netVertexEquiv n IntV (.mid v) = .inr (.inl v) := rfl
@[simp, grind =] theorem netVertexEquiv_snk (n : ℕ) (IntV : Type) (j : Fin n) :
    netVertexEquiv n IntV (.snk j) = .inr (.inr j) := rfl
instance instFintypeNetVertex (n : ℕ) (IntV : Type) [Fintype IntV] : Fintype (NetVertex n IntV) :=
  Fintype.ofEquiv (Fin n ⊕ IntV ⊕ Fin n) (netVertexEquiv n IntV).symm
/-- Layer index: sources at `0`, interior `v` at `layer v + 1`, sinks at `bound + 1`. -/
@[expose] def totalLayer {n : ℕ} {IntV : Type} (bound : ℕ) (layer : IntV → ℕ) :
    NetVertex n IntV → ℕ | .src _ => 0 | .mid v => layer v + 1 | .snk _ => bound + 1
theorem totalLayer_def {n : ℕ} {IntV : Type} (b : ℕ) (l : IntV → ℕ) (x : NetVertex n IntV) :
    totalLayer b l x = match x with | .src _ => 0 | .mid v => l v + 1 | .snk _ => b + 1 := rfl
@[simp, grind =] theorem totalLayer_src {n : ℕ} {IntV : Type} (b : ℕ) (l : IntV → ℕ) (i : Fin n) :
    totalLayer b l (.src i) = 0 := rfl
@[simp, grind =] theorem totalLayer_mid (n : ℕ) {IntV : Type} (b : ℕ) (l : IntV → ℕ) (v : IntV) :
    totalLayer b l (NetVertex.mid (n := n) v) = l v + 1 := rfl
@[simp, grind =] theorem totalLayer_snk {n : ℕ} {IntV : Type} (b : ℕ) (l : IntV → ℕ) (j : Fin n) :
    totalLayer b l (.snk j) = b + 1 := rfl
/-- Layered finite acyclic planar quiver network of order `n`. -/
structure AcyclicQuiverNetwork (n : ℕ) : Type 1 where
  /-- Number of interior vertices. -/ numMid : ℕ
  /-- Directed edge type between vertices. -/
  Adj : NetVertex n (Fin numMid) → NetVertex n (Fin numMid) → Type
  /-- Fintype instance on edge sets. -/
  [instFintypeAdj : ∀ u v, Fintype (Adj u v)]
  /-- Decidable equality on edge sets. -/
  [instDecidableEqAdj : ∀ u v, DecidableEq (Adj u v)]
  /-- Strict upper bound on interior layers. -/ layerBound : ℕ
  /-- Layer assignment on interior vertices. -/ layer : Fin numMid → ℕ
  /-- Interior layers lie below `layerBound`. -/ layer_lt : ∀ v, layer v < layerBound
  /-- Directed edges strictly increase `totalLayer`. -/
  strict_layer : ∀ {u v}, Adj u v → totalLayer layerBound layer u < totalLayer layerBound layer v
  /-- Outdegree `1` at each source. -/ src_unique : ∀ i : Fin n, Unique (Σ v, Adj (.src i) v)
  /-- Indegree `1` at each sink. -/ snk_unique : ∀ j : Fin n, Unique (Σ u, Adj u (.snk j))
  /-- Planar crossing property: paths from crossing source/sink pairs intersect. -/
  crossing : ∀ {i₁ i₂ j₁ j₂ : Fin n}, i₁ < i₂ → j₂ < j₁ →
    ∀ (p : ArrowWalk Adj (.src i₁) (.snk j₁)) (q : ArrowWalk Adj (.src i₂) (.snk j₂)),
      ¬ AreVertexDisjoint p q
scoped[Papers.arxiv_2610_04809] attribute [instance]
  AcyclicQuiverNetwork.instFintypeAdj AcyclicQuiverNetwork.instDecidableEqAdj
namespace AcyclicQuiverNetwork
variable {n : ℕ}
private lemma totalLayer_le_bound_succ (G : AcyclicQuiverNetwork n)
    (v : NetVertex n (Fin G.numMid)) : totalLayer G.layerBound G.layer v ≤ G.layerBound + 1 := by
  cases v with | src _ | snk _ => simp | mid w => exact Nat.succ_le_succ (G.layer_lt w).le
private lemma totalLayer_le_of_walk (G : AcyclicQuiverNetwork n) {u v} (p : ArrowWalk G.Adj u v) :
    totalLayer G.layerBound G.layer u ≤ totalLayer G.layerBound G.layer v := by
  induction p with | nil => exact le_rfl | cons _ e ih => exact ih.trans (G.strict_layer e).le
/-- Every `AcyclicQuiverNetwork` is acyclic as a quiver. -/
theorem isAcyclic (G : AcyclicQuiverNetwork n) :
    @TauCeti.Quiver.IsAcyclic (NetVertex n (Fin G.numMid)) ⟨G.Adj⟩ :=
  (@TauCeti.Quiver.isAcyclic_def (NetVertex n (Fin G.numMid)) ⟨G.Adj⟩).mpr fun _ p ↦ by
    cases p with | nil => rfl | cons p' e =>
      exact ((G.totalLayer_le_of_walk p').trans_lt (G.strict_layer e)).false.elim
instance instFiniteArrowWalk (G : AcyclicQuiverNetwork n) (u v : NetVertex n (Fin G.numMid)) :
    Finite (ArrowWalk G.Adj u v) := finite_arrowWalk_of_isAcyclic G.isAcyclic u v
/-- No arrow in `G` has a source vertex as its target. -/
theorem adj_src_target_isEmpty (G : AcyclicQuiverNetwork n)
    (u : NetVertex n (Fin G.numMid)) (i : Fin n) : IsEmpty (G.Adj u (.src i)) :=
  ⟨fun e ↦ by have h := G.strict_layer e; simp at h⟩
/-- No arrow in `G` has a sink vertex as its source. -/
theorem adj_snk_source_isEmpty (G : AcyclicQuiverNetwork n)
    (j : Fin n) (v : NetVertex n (Fin G.numMid)) : IsEmpty (G.Adj (.snk j) v) :=
  ⟨fun e ↦ by have h := (G.strict_layer e).trans_le (G.totalLayer_le_bound_succ v); simp at h⟩
/-- A walk in `G` visits a source `.src k` if and only if it starts at `.src k`. -/
theorem mem_vertices_src_iff (G : AcyclicQuiverNetwork n) {u v : NetVertex n (Fin G.numMid)}
    (p : ArrowWalk G.Adj u v) (k : Fin n) : NetVertex.src k ∈ p.vertices ↔ u = .src k := by
  induction p with | nil => simp [eq_comm] | @cons w _ _ e ih =>
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton, ih]
    exact ⟨fun h ↦ h.elim id fun h ↦ ((G.adj_src_target_isEmpty w k).false (h ▸ e)).elim, Or.inl⟩
/-- A walk in `G` visits a sink `.snk k` if and only if it ends at `.snk k`. -/
theorem mem_vertices_snk_iff (G : AcyclicQuiverNetwork n) {u v : NetVertex n (Fin G.numMid)}
    (p : ArrowWalk G.Adj u v) (k : Fin n) : NetVertex.snk k ∈ p.vertices ↔ v = .snk k := by
  induction p with | nil => simp [eq_comm] | @cons _ z _ e ih =>
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton, ih]
    exact ⟨fun h ↦ h.elim (fun h ↦ ((G.adj_snk_source_isEmpty k z).false (h ▸ e)).elim) Eq.symm,
      fun h ↦ Or.inr h.symm⟩
private lemma exists_inversion_of_perm_ne_one {k : ℕ} {σ : Equiv.Perm (Fin k)} (hσ : σ ≠ 1) :
    ∃ a b : Fin k, a < b ∧ σ b < σ a := by
  by_contra h; push Not at h
  have hmono : StrictMono σ := fun a b hab ↦ lt_of_le_of_ne (h a b hab) (σ.injective.ne hab.ne)
  have hle : ∀ i : Fin k, i ≤ σ i := fun ⟨i, hi⟩ ↦ by
    induction i with | zero => exact Nat.zero_le _ | succ m ih =>
      exact Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt hi)).trans_lt (hmono (Nat.lt_succ_self m)))
  have hsum : ∑ i : Fin k, (σ i).val = ∑ i : Fin k, i.val :=
    Equiv.sum_comp (σ : Fin k ≃ _) Fin.val
  exact hσ (Equiv.ext fun i ↦ Fin.ext (((Finset.sum_eq_sum_iff_of_le (f := Fin.val)
    (g := fun j ↦ (σ j).val) (fun j _ ↦ hle j)).mp hsum.symm i (Finset.mem_univ i)).symm))
/-- By planarity, non-intersecting path tuples between ordered subsets must have `σ = 1`. -/
theorem nonIntersecting_id_only (G : AcyclicQuiverNetwork n) {k : ℕ} {rows cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) {σ : Equiv.Perm (Fin k)} (hσ : σ ≠ 1)
    (P : PathTuple G.Adj (fun r ↦ .src (rows r)) (fun r ↦ .snk (cols r)) σ) :
    ¬ IsNonIntersecting P := fun hnon ↦
  let ⟨a, b, hab, hσba⟩ := exists_inversion_of_perm_ne_one hσ
  G.crossing (hrows hab) (hcols hσba) (P a) (P b) (isNonIntersecting_iff.mp hnon hab.ne)
/-- Weighted path matrix of `G` with edge weights `w` in a commutative semiring `R`. -/
@[expose] noncomputable def weightPathMatrix {R : Type*} [CommSemiring R]
    (G : AcyclicQuiverNetwork n) (w : ∀ u v, G.Adj u v → R) : Matrix (Fin n) (Fin n) R :=
  pathWeightMatrix G.isAcyclic w NetVertex.src NetVertex.snk
theorem weightPathMatrix_def {R : Type*} [CommSemiring R] (G : AcyclicQuiverNetwork n)
    (w : ∀ u v, G.Adj u v → R) :
    G.weightPathMatrix w = pathWeightMatrix G.isAcyclic w NetVertex.src NetVertex.snk := rfl
@[simp, grind =] theorem weightPathMatrix_apply {R : Type*} [CommSemiring R]
    (G : AcyclicQuiverNetwork n) (w : ∀ u v, G.Adj u v → R) (i j : Fin n) :
    G.weightPathMatrix w i j = totalPathWeight G.isAcyclic w (.src i) (.snk j) := rfl
/-- Unweighted path matrix of `G`: entry `(i, j)` counts walks from `.src i` to `.snk j`. -/
@[expose] noncomputable def pathMatrix (G : AcyclicQuiverNetwork n) : Matrix (Fin n) (Fin n) ℕ :=
  G.weightPathMatrix (fun _ _ _ ↦ (1 : ℕ))
theorem pathMatrix_def (G : AcyclicQuiverNetwork n) :
    G.pathMatrix = G.weightPathMatrix (fun _ _ _ ↦ (1 : ℕ)) := rfl
private lemma pathWeight_one {V : Type*} {Q : V → V → Type*} {R : Type*} [Monoid R]
    {s t : V} (p : ArrowWalk Q s t) : pathWeight (fun _ _ _ ↦ (1 : R)) p = 1 := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]
private lemma pathTupleWeight_one {V : Type*} {Q : V → V → Type*} {R : Type*} [CommMonoid R]
    {k : ℕ} {A B : Fin k → V} {σ : Equiv.Perm (Fin k)} (P : PathTuple Q A B σ) :
    pathTupleWeight (fun _ _ _ ↦ (1 : R)) P = 1 := by simp [pathTupleWeight_def, pathWeight_one]
@[grind =] theorem pathMatrix_apply (G : AcyclicQuiverNetwork n) (i j : Fin n) :
    G.pathMatrix i j = (arrowWalkFinset G.isAcyclic (.src i) (.snk j)).card := by
  rw [pathMatrix_def, weightPathMatrix_apply, totalPathWeight_def]; simp [pathWeight_one]
private lemma pathMatrix_eq_natCard (G : AcyclicQuiverNetwork n) (i j : Fin n) :
    G.pathMatrix i j = Nat.card (ArrowWalk G.Adj (.src i) (.snk j)) := by
  rw [G.pathMatrix_apply, arrowWalkFinset_def]
  let ft := Fintype.ofFinite (ArrowWalk G.Adj (.src i) (.snk j))
  exact (@Finset.card_univ _ ft).trans (@Nat.card_eq_fintype_card _ ft).symm
/-- If walks from `.src i` to `.snk j` are subsingleton, then `G.pathMatrix i j ≤ 1`. -/
theorem pathMatrix_le_one_of_subsingleton (G : AcyclicQuiverNetwork n) (i j : Fin n)
    (hsub : Subsingleton (ArrowWalk G.Adj (.src i) (.snk j))) : G.pathMatrix i j ≤ 1 := by
  rw [G.pathMatrix_apply]; exact Finset.card_le_one.mpr fun p _ q _ ↦ hsub.elim p q
/-- Positivity of `G.pathMatrix i j` characterizes existence of a walk `.src i →* .snk j`. -/
theorem pathMatrix_pos_iff_nonempty (G : AcyclicQuiverNetwork n) (i j : Fin n) :
    0 < G.pathMatrix i j ↔ Nonempty (ArrowWalk G.Adj (.src i) (.snk j)) := by
  rw [G.pathMatrix_eq_natCard, Nat.card_pos_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩
end AcyclicQuiverNetwork
/-- Path families $\Pi_{I,J}(G)$ from sources indexed by `I` to sinks indexed by `J`. -/
@[expose] def PathFamily {n : ℕ} (G : AcyclicQuiverNetwork n)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) : Type :=
  SignedPathTuple G.Adj (fun r : Fin I.card ↦ NetVertex.src (I.orderEmbOfFin rfl r))
    (fun r : Fin I.card ↦ NetVertex.snk (J.orderEmbOfFin hIJ.symm r))
theorem pathFamily_def {n : ℕ} (G : AcyclicQuiverNetwork n)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) : PathFamily G I J hIJ =
      SignedPathTuple G.Adj (fun r ↦ NetVertex.src (I.orderEmbOfFin rfl r))
        (fun r ↦ NetVertex.snk (J.orderEmbOfFin hIJ.symm r)) := rfl
instance instFinitePathFamily {n : ℕ} (G : AcyclicQuiverNetwork n)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) : Finite (PathFamily G I J hIJ) := by
  rw [pathFamily_def]; infer_instance
/-- Pairwise non-intersecting path families from `I` to `J` in `G`. -/
@[expose] def NonIntersectingPathFamily {n : ℕ} (G : AcyclicQuiverNetwork n)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) : Type :=
  { P : PathTuple G.Adj (fun r ↦ NetVertex.src (I.orderEmbOfFin rfl r))
      (fun r ↦ NetVertex.snk (J.orderEmbOfFin hIJ.symm r)) 1 // IsNonIntersecting P }
theorem nonIntersectingPathFamily_def {n : ℕ} (G : AcyclicQuiverNetwork n)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) : NonIntersectingPathFamily G I J hIJ =
      { P : PathTuple G.Adj (fun r ↦ NetVertex.src (I.orderEmbOfFin rfl r))
          (fun r ↦ NetVertex.snk (J.orderEmbOfFin hIJ.symm r)) 1 // IsNonIntersecting P } := rfl
instance instFiniteNonIntersectingPathFamily {n : ℕ} (G : AcyclicQuiverNetwork n) (I J)
    (hIJ : I.card = J.card) : Finite (NonIntersectingPathFamily G I J hIJ) := by
  rw [nonIntersectingPathFamily_def]; infer_instance
/-- Equivalence between `NonIntersectingPathFamily` and non-intersecting `PathFamily` elements. -/
@[expose] noncomputable def nonIntersectingPathFamilyEquiv {n : ℕ} (G : AcyclicQuiverNetwork n)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) : NonIntersectingPathFamily G I J hIJ ≃
      { P : PathFamily G I J hIJ // IsNonIntersecting P.2 } :=
  ⟨fun P ↦ ⟨⟨1, P.1⟩, P.2⟩, fun P ↦
    have hσ : P.1.1 = 1 := by_contra fun hne ↦ G.nonIntersecting_id_only
      (I.orderEmbOfFin rfl).strictMono (J.orderEmbOfFin hIJ.symm).strictMono hne P.1.2 P.2
    ⟨hσ ▸ P.1.2, by rcases P with ⟨⟨σ, q⟩, hp⟩; dsimp at hσ; subst hσ; exact hp⟩,
   fun P ↦ by cases P; rfl, fun ⟨⟨σ, q⟩, hq⟩ ↦ by
    have hσ : σ = 1 := by_contra fun hne ↦ G.nonIntersecting_id_only
      (I.orderEmbOfFin rfl).strictMono (J.orderEmbOfFin hIJ.symm).strictMono hne q hq
    subst hσ; rfl⟩
theorem nonIntersectingPathFamilyEquiv_def {n : ℕ} (G : AcyclicQuiverNetwork n)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    (nonIntersectingPathFamilyEquiv G I J hIJ : _ → _) = fun P ↦ ⟨⟨1, P.1⟩, P.2⟩ := rfl
@[simp, grind =] theorem nonIntersectingPathFamilyEquiv_apply {n : ℕ} (G : AcyclicQuiverNetwork n)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) (P : NonIntersectingPathFamily G I J hIJ) :
    nonIntersectingPathFamilyEquiv G I J hIJ P = ⟨⟨1, P.1⟩, P.2⟩ := rfl
/-- Weighted Lindström–Gessel–Viennot minor expansion for `G.weightPathMatrix w`. -/
theorem det_weightPathMatrix_submatrix {n : ℕ} {R : Type*} [CommRing R]
    (G : AcyclicQuiverNetwork n) (w : ∀ u v, G.Adj u v → R) {k : ℕ}
    {rows cols : Fin k → Fin n} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ((G.weightPathMatrix w).submatrix rows cols).det = ∑ P ∈ nonIntersectingFinset G.isAcyclic
      (fun r ↦ .src (rows r)) (fun r ↦ .snk (cols r)) 1, pathTupleWeight w P := by
  have hsub : (G.weightPathMatrix w).submatrix rows cols = Matrix.of (fun i j : Fin k ↦
      totalPathWeight G.isAcyclic w (.src (rows i)) (.snk (cols j))) := by ext i j; simp
  rw [hsub]; exact det_totalPathWeight_eq_sum_nonIntersecting_id G.isAcyclic w _ _
    fun σ hσ P ↦ G.nonIntersecting_id_only hrows hcols hσ P
private lemma pathMatrix_map_int {n : ℕ} (G : AcyclicQuiverNetwork n) :
    G.pathMatrix.map (Nat.cast : ℕ → ℤ) = G.weightPathMatrix (fun _ _ _ ↦ (1 : ℤ)) := by
  ext i j; simp [G.pathMatrix_apply, totalPathWeight_def, AcyclicQuiverNetwork.pathWeight_one]
/-- Determinantal minor formula counting `NonIntersectingPathFamily G I J hIJ`. -/
theorem det_pathMatrix_submatrix {n : ℕ} (G : AcyclicQuiverNetwork n)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    ((G.pathMatrix.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).map
        (Nat.cast : ℕ → ℤ)).det = (Nat.card (NonIntersectingPathFamily G I J hIJ) : ℤ) := by
  classical
  have hmap : (G.pathMatrix.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).map
      (Nat.cast : ℕ → ℤ) = (G.weightPathMatrix (fun _ _ _ ↦ (1 : ℤ))).submatrix
        (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) := by rw [← pathMatrix_map_int]; rfl
  let _ : Fintype (PathTuple G.Adj (fun r ↦ NetVertex.src (I.orderEmbOfFin rfl r))
    (fun r ↦ NetVertex.snk (J.orderEmbOfFin hIJ.symm r)) 1) := Fintype.ofFinite _
  rw [hmap, det_weightPathMatrix_submatrix G _ (I.orderEmbOfFin rfl).strictMono
    (J.orderEmbOfFin hIJ.symm).strictMono, nonIntersectingPathFamily_def,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [AcyclicQuiverNetwork.pathTupleWeight_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.cast_inj]; rw [nonIntersectingFinset_def, pathTupleFinset_def]
/-- Full determinant formula counting non-intersecting path families in `G`. -/
theorem det_pathMatrix {n : ℕ} (G : AcyclicQuiverNetwork n) : (G.pathMatrix.map
    (Nat.cast : ℕ → ℤ)).det = ((nonIntersectingFinset G.isAcyclic .src .snk 1).card : ℤ) := by
  rw [pathMatrix_map_int]; change ((G.weightPathMatrix _).submatrix id id).det = _
  rw [det_weightPathMatrix_submatrix G _ strictMono_id strictMono_id]
  simp [AcyclicQuiverNetwork.pathTupleWeight_one]
private theorem permanent_submatrix_eq_card_signedPathTuple {n k : ℕ}
    (G : AcyclicQuiverNetwork n) (rows cols : Fin k → Fin n) :
    (G.pathMatrix.submatrix rows cols).permanent = Nat.card (SignedPathTuple G.Adj
      (fun r ↦ NetVertex.src (rows r)) (fun r ↦ NetVertex.snk (cols r))) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent, Nat.card_sigma]
  exact Finset.sum_congr rfl fun σ _ ↦ (Finset.prod_congr rfl fun r _ ↦
    G.pathMatrix_eq_natCard _ _).trans Nat.card_pi.symm
/-- Permanental minor formula: the `(I, J)` submatrix permanent counts `PathFamily G I J hIJ`. -/
theorem permanent_pathMatrix_submatrix {n : ℕ} (G : AcyclicQuiverNetwork n)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    (G.pathMatrix.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).permanent =
      Nat.card (PathFamily G I J hIJ) := permanent_submatrix_eq_card_signedPathTuple G _ _
/-- Full permanent formula: `perm (G.pathMatrix)` counts all source-to-sink path families. -/
theorem permanent_pathMatrix {n : ℕ} (G : AcyclicQuiverNetwork n) : G.pathMatrix.permanent =
    Nat.card (SignedPathTuple G.Adj NetVertex.src NetVertex.snk) := by
  simpa using permanent_submatrix_eq_card_signedPathTuple G id id
private instance instFintypePLift {P : Prop} [Decidable P] : Fintype (PLift P) :=
  if h : P then ⟨{PLift.up h}, fun x ↦ by cases x; simp⟩ else ⟨∅, fun x ↦ absurd x.down h⟩
private instance instDecEqPLift {P : Prop} : DecidableEq (PLift P) :=
  fun a b ↦ isTrue (Subsingleton.elim a b)
private lemma pathMatrix_eq_ite_of_subsingleton {n : ℕ} (G : AcyclicQuiverNetwork n) (i j : Fin n)
    (P : Prop) [Decidable P] (hsub : Subsingleton (ArrowWalk G.Adj (.src i) (.snk j)))
    (hne : Nonempty (ArrowWalk G.Adj (.src i) (.snk j)) ↔ P) :
    G.pathMatrix i j = if P then 1 else 0 := by
  rw [G.pathMatrix_eq_natCard]; by_cases hP : P
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h]; exact @Nat.card_unique _ (hne.mpr hP) hsub
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP]
    exact @Nat.card_of_isEmpty _ ⟨fun p ↦ hP (hne.mp ⟨p⟩)⟩
private def trivialAdj {n : ℕ} : NetVertex n (Fin 0) → NetVertex n (Fin 0) → Type
  | .src i, .snk j => PLift (i = j) | _, _ => Empty
private instance instFintypeTrivialAdj {n : ℕ} (u v : NetVertex n (Fin 0)) :
    Fintype (trivialAdj u v) := by cases u <;> cases v <;> dsimp [trivialAdj] <;> infer_instance
private instance instDecEqTrivialAdj {n} (u v) : DecidableEq (trivialAdj (n := n) u v) :=
  by cases u <;> cases v <;> dsimp [trivialAdj] <;> infer_instance
private lemma trivialWalk_eq {n : ℕ} {i j : Fin n} (p : ArrowWalk trivialAdj (.src i) (.snk j)) :
    ∃ h : i = j, p = (ArrowWalk.nil (NetVertex.src i)).cons (PLift.up h) := by
  cases p with | @cons u _ p' e => cases u with
    | src _ => cases p' with
      | nil => exact ⟨e.down, rfl⟩ | @cons w _ _ e' => cases w <;> exact Empty.elim e'
    | mid w => exact Fin.elim0 w | snk _ => exact Empty.elim e
/-- Trivial planar network $F_\emptyset$ of order `n` (`0` interior vertices). -/
def trivialQuiver (n : ℕ) : AcyclicQuiverNetwork n where
  numMid := 0; Adj := trivialAdj; layerBound := 0; layer := Fin.elim0; layer_lt v := Fin.elim0 v
  strict_layer {u v} e := by cases u <;> cases v <;> first | exact Empty.elim e | simp
  src_unique i := ⟨⟨⟨.snk i, PLift.up rfl⟩⟩, fun ⟨v, e⟩ ↦ by cases v with
    | src _ => exact Empty.elim e | mid w => exact Fin.elim0 w
    | snk _ => cases e with | up h => subst h; rfl⟩
  snk_unique j := ⟨⟨⟨.src j, PLift.up rfl⟩⟩, fun ⟨u, e⟩ ↦ by cases u with
    | src _ => cases e with | up h => subst h; rfl
    | mid w => exact Fin.elim0 w | snk _ => exact Empty.elim e⟩
  crossing hi hj p q _ := ((trivialWalk_eq p).1 ▸ hi).trans ((trivialWalk_eq q).1 ▸ hj) |>.false
theorem trivialQuiver_def (n : ℕ) : (trivialQuiver n).numMid = 0 := by rfl
private lemma subsingleton_arrowWalk_snk {n : ℕ} (G : AcyclicQuiverNetwork n) (m j : Fin n) :
    Subsingleton (ArrowWalk G.Adj (.snk m) (.snk j)) := ⟨fun p q ↦ by
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q' e =>
      have h := (G.totalLayer_le_of_walk q').trans_lt (G.strict_layer e); simp at h
  | cons p' e =>
    have h := (G.totalLayer_le_of_walk p').trans_lt (G.strict_layer e); simp at h⟩
/-- Every walk to a sink in `trivialQuiver n` is unique. -/
theorem subsingleton_arrowWalk_trivialQuiver (n : ℕ)
    (u : NetVertex n (Fin (trivialQuiver n).numMid)) (j : Fin n) :
    Subsingleton (ArrowWalk (trivialQuiver n).Adj u (.snk j)) := by
  cases u with
  | src i => exact ⟨fun p q ↦ by
      obtain ⟨_, rfl⟩ := trivialWalk_eq p; obtain ⟨_, rfl⟩ := trivialWalk_eq q; rfl⟩
  | mid w => exact Fin.elim0 w
  | snk m => exact subsingleton_arrowWalk_snk (trivialQuiver n) m j
/-- The path matrix of `trivialQuiver n` is the `n × n` identity matrix. -/
@[simp, grind =] theorem pathMatrix_trivialQuiver (n : ℕ) : (trivialQuiver n).pathMatrix = 1 := by
  ext i j; rw [Matrix.one_apply]
  exact pathMatrix_eq_ite_of_subsingleton (trivialQuiver n) i j (i = j)
    (subsingleton_arrowWalk_trivialQuiver n (.src i) j)
    ⟨fun ⟨p⟩ ↦ (trivialWalk_eq p).1, fun h ↦ ⟨(ArrowWalk.nil _).cons (PLift.up h)⟩⟩
private def starAdj {n : ℕ} (a b : Fin n) : NetVertex n (Fin 1) → NetVertex n (Fin 1) → Type
  | .src i, .mid _ => PLift (a ≤ i ∧ i ≤ b) | .src i, .snk j => PLift (i = j ∧ ¬ (a ≤ i ∧ i ≤ b))
  | .mid _, .snk j => PLift (a ≤ j ∧ j ≤ b) | _, _ => Empty
private instance instFintypeStarAdj {n : ℕ} (a b : Fin n) (u v : NetVertex n (Fin 1)) :
    Fintype (starAdj a b u v) := by cases u <;> cases v <;> dsimp [starAdj] <;> infer_instance
private instance instDecEqStarAdj {n : ℕ} (a b : Fin n) (u v : NetVertex n (Fin 1)) :
    DecidableEq (starAdj a b u v) := by cases u <;> cases v <;> dsimp [starAdj] <;> infer_instance
private instance instSubStarAdj {n} (a b : Fin n) (u v) : Subsingleton (starAdj a b u v) :=
  by cases u <;> cases v <;> dsimp [starAdj] <;> infer_instance
private lemma starWalk_cases {n : ℕ} {a b i j : Fin n}
    (r : ArrowWalk (starAdj a b) (.src i) (.snk j)) :
    (∃ (e₁ : starAdj a b (.src i) (.mid 0)) (e₂ : starAdj a b (.mid 0) (.snk j)),
      r = ((ArrowWalk.nil (NetVertex.src i)).cons e₁).cons e₂) ∨
    (∃ (e : starAdj a b (.src i) (.snk j)), r = (ArrowWalk.nil (NetVertex.src i)).cons e) := by
  cases r with | @cons u _ r' e => cases u with
    | src _ => cases r' with
      | nil => exact Or.inr ⟨e, rfl⟩ | @cons w _ _ e' => cases w <;> exact Empty.elim e'
    | mid z => obtain rfl : z = 0 := Subsingleton.elim z 0; cases r' with | @cons w _ r'' e' =>
      cases w with
      | src _ => cases r'' with
        | nil => exact Or.inl ⟨e', e, rfl⟩ | @cons v _ _ e'' => cases v <;> exact Empty.elim e''
      | mid _ | snk _ => exact Empty.elim e'
    | snk _ => exact Empty.elim e
private def nonTrivialStarQuiver {n : ℕ} (a b : Fin n) : AcyclicQuiverNetwork n where
  numMid := 1; Adj := starAdj a b; layerBound := 1; layer := fun _ ↦ 0; layer_lt _ := zero_lt_one
  strict_layer {u v} e := by cases u <;> cases v <;> first | exact Empty.elim e | simp
  src_unique i := if hi : a ≤ i ∧ i ≤ b then
      ⟨⟨⟨.mid 0, PLift.up hi⟩⟩, fun ⟨v, e⟩ ↦ by cases v with
        | src _ => exact Empty.elim e | snk _ => exact absurd hi e.down.2
        | mid z => cases Subsingleton.elim z 0; exact Sigma.ext rfl (heq_of_eq rfl)⟩
    else ⟨⟨⟨.snk i, PLift.up ⟨rfl, hi⟩⟩⟩, fun ⟨v, e⟩ ↦ by cases v with
      | src _ => exact Empty.elim e | mid _ => exact absurd e.down hi
      | snk _ => obtain rfl := e.down.1; exact Sigma.ext rfl (heq_of_eq rfl)⟩
  snk_unique j := if hj : a ≤ j ∧ j ≤ b then
      ⟨⟨⟨.mid 0, PLift.up hj⟩⟩, fun ⟨u, e⟩ ↦ by cases u with
        | src _ => obtain rfl := e.down.1; exact absurd hj e.down.2 | snk _ => exact Empty.elim e
        | mid z => cases Subsingleton.elim z 0; exact Sigma.ext rfl (heq_of_eq rfl)⟩
    else ⟨⟨⟨.src j, PLift.up ⟨rfl, hj⟩⟩⟩, fun ⟨u, e⟩ ↦ by cases u with
      | src _ => obtain rfl := e.down.1; exact Sigma.ext rfl (heq_of_eq rfl)
      | mid _ => exact absurd e.down hj | snk _ => exact Empty.elim e⟩
  crossing hi hj p q hdisj := by
    rcases starWalk_cases p with ⟨e₁, e₂, rfl⟩ | ⟨e, rfl⟩ <;>
      rcases starWalk_cases q with ⟨f₁, f₂, rfl⟩ | ⟨f, rfl⟩
    · exact (areVertexDisjoint_iff.mp hdisj) (.mid 0) (by simp) (by simp)
    · obtain rfl := f.down.1; exact f.down.2 ⟨e₁.down.1.trans hi.le, hj.le.trans e₂.down.2⟩
    · obtain rfl := e.down.1; exact e.down.2 ⟨f₂.down.1.trans hj.le, hi.le.trans f₁.down.2⟩
    · obtain rfl := e.down.1; obtain rfl := f.down.1; exact (hi.trans hj).false
private lemma subsingleton_arrowWalk_nonTrivialStar {n : ℕ} (a b : Fin n)
    (u : NetVertex n (Fin (nonTrivialStarQuiver a b).numMid)) (j : Fin n) :
    Subsingleton (ArrowWalk (nonTrivialStarQuiver a b).Adj u (.snk j)) := by
  cases u with
  | src i => exact ⟨fun p q ↦ by
      rcases starWalk_cases p with ⟨e₁, e₂, rfl⟩ | ⟨e, rfl⟩ <;>
        rcases starWalk_cases q with ⟨f₁, f₂, rfl⟩ | ⟨f, rfl⟩
      · cases Subsingleton.elim e₁ f₁; cases Subsingleton.elim e₂ f₂; rfl
      · exact absurd e₁.down f.down.2
      · exact absurd f₁.down e.down.2
      · cases Subsingleton.elim e f; rfl⟩
  | mid z => exact ⟨fun p q ↦ by
      have hm : ∀ r : ArrowWalk (nonTrivialStarQuiver a b).Adj (.mid z) (.snk j),
          ∃ e : starAdj a b (.mid z) (.snk j), r = (ArrowWalk.nil (NetVertex.mid z)).cons e := by
        intro r; cases r with | @cons u₀ _ r' e => cases u₀ with
          | src k =>
            have hk := ((nonTrivialStarQuiver a b).mem_vertices_src_iff r' k).mp
              (@Quiver.Path.end_mem_vertices _ ⟨starAdj a b⟩ _ _ r')
            cases hk
          | mid _ =>
            cases r' with
            | nil => exact ⟨e, rfl⟩
            | @cons w _ r'' e' => cases w with
              | mid _ | snk _ => exact Empty.elim e'
              | src k =>
                have hk := ((nonTrivialStarQuiver a b).mem_vertices_src_iff r'' k).mp
                  (@Quiver.Path.end_mem_vertices _ ⟨starAdj a b⟩ _ _ r'')
                cases hk
          | snk _ => exact Empty.elim e
      obtain ⟨e₁, rfl⟩ := hm p; obtain ⟨e₂, rfl⟩ := hm q
      cases Subsingleton.elim e₁ e₂; rfl⟩
  | snk m => exact subsingleton_arrowWalk_snk (nonTrivialStarQuiver a b) m j
/-- Simple star network $F_{[a,b]}$: collapses `[a, b]` when `a < b`, else trivial. -/
def simpleStarQuiver {n : ℕ} (a b : Fin n) : AcyclicQuiverNetwork n :=
  if a < b then nonTrivialStarQuiver a b else trivialQuiver n
theorem simpleStarQuiver_def {n} (a b : Fin n) : (simpleStarQuiver a b).numMid =
    if a < b then 1 else 0 := by dsimp [simpleStarQuiver]; split_ifs <;> rfl
private lemma simpleStarQuiver_of_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    simpleStarQuiver a b = nonTrivialStarQuiver a b :=
  ite_eq_left_iff.mpr fun h ↦ absurd hab h
private lemma simpleStarQuiver_of_not_lt {n : ℕ} {a b : Fin n} (hab : ¬ a < b) :
    simpleStarQuiver a b = trivialQuiver n :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hab
/-- Every walk to a sink in `simpleStarQuiver a b` is unique. -/
theorem subsingleton_arrowWalk_simpleStarQuiver {n : ℕ} (a b : Fin n)
    (u : NetVertex n (Fin (simpleStarQuiver a b).numMid)) (j : Fin n) :
    Subsingleton (ArrowWalk (simpleStarQuiver a b).Adj u (.snk j)) := by
  by_cases hab : a < b
  · revert u; rw [simpleStarQuiver_of_lt hab]
    exact fun u ↦ subsingleton_arrowWalk_nonTrivialStar a b u j
  · revert u; rw [simpleStarQuiver_of_not_lt hab]
    exact fun u ↦ subsingleton_arrowWalk_trivialQuiver n u j
/-- Any two indices `k₁, k₂ ∈ [a, b]` share the same out-neighbor in `simpleStarQuiver a b`. -/
theorem src_unique_simpleStarQuiver_eq {n : ℕ} {a b k₁ k₂ : Fin n}
    (hk₁ : a ≤ k₁ ∧ k₁ ≤ b) (hk₂ : a ≤ k₂ ∧ k₂ ≤ b) :
    ((simpleStarQuiver a b).src_unique k₁).default.1 =
      ((simpleStarQuiver a b).src_unique k₂).default.1 := by
  by_cases hab : a < b
  · rw [simpleStarQuiver_of_lt hab]
    let m0 : Fin (nonTrivialStarQuiver a b).numMid := (0 : Fin 1)
    have h₁ : ((nonTrivialStarQuiver a b).src_unique k₁).default.1 = .mid m0 :=
      (congrArg Sigma.fst (((nonTrivialStarQuiver a b).src_unique k₁).uniq
        ⟨.mid m0, (PLift.up hk₁ : starAdj a b (.src k₁) (.mid m0))⟩)).symm
    have h₂ : ((nonTrivialStarQuiver a b).src_unique k₂).default.1 = .mid m0 :=
      (congrArg Sigma.fst (((nonTrivialStarQuiver a b).src_unique k₂).uniq
        ⟨.mid m0, (PLift.up hk₂ : starAdj a b (.src k₂) (.mid m0))⟩)).symm
    exact h₁.trans h₂.symm
  · obtain rfl : k₁ = k₂ := le_antisymm (hk₁.2.trans ((not_lt.mp hab).trans hk₂.1))
      (hk₂.2.trans ((not_lt.mp hab).trans hk₁.1)); rfl
/-- Explicit `(i, j)` entry formula for the path matrix of a simple star network `F_{[a,b]}`. -/
@[simp, grind =] theorem pathMatrix_simpleStarQuiver {n : ℕ} (a b i j : Fin n) :
    (simpleStarQuiver a b).pathMatrix i j =
      if (i = j) ∨ (a ≤ i ∧ i ≤ b ∧ a ≤ j ∧ j ≤ b) then 1 else 0 := by
  by_cases hab : a < b
  · rw [simpleStarQuiver_of_lt hab]
    refine pathMatrix_eq_ite_of_subsingleton (nonTrivialStarQuiver a b) i j _
      (subsingleton_arrowWalk_nonTrivialStar a b (.src i) j) ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases starWalk_cases p with ⟨e₁, e₂, _⟩ | ⟨e, _⟩
      · exact Or.inr ⟨e₁.down.1, e₁.down.2, e₂.down.1, e₂.down.2⟩
      · exact Or.inl e.down.1
    · dsimp [nonTrivialStarQuiver]
      let mkMid {u v} (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b) :
          ArrowWalk (starAdj a b) (.src u) (.snk v) :=
        let e₁ : starAdj a b (.src u) (.mid 0) := PLift.up hu
        let e₂ : starAdj a b (.mid 0) (.snk v) := PLift.up hv
        ((ArrowWalk.nil (NetVertex.src u)).cons e₁).cons e₂
      rcases h with rfl | ⟨hai, hib, haj, hjb⟩
      · exact if hi : a ≤ i ∧ i ≤ b then ⟨mkMid hi hi⟩
          else ⟨(ArrowWalk.nil (NetVertex.src i)).cons (PLift.up ⟨rfl, hi⟩)⟩
      · exact ⟨mkMid ⟨hai, hib⟩ ⟨haj, hjb⟩⟩
  · rw [simpleStarQuiver_of_not_lt hab, pathMatrix_trivialQuiver, Matrix.one_apply]
    have hiff : ((i = j) ∨ (a ≤ i ∧ i ≤ b ∧ a ≤ j ∧ j ≤ b)) ↔ i = j :=
      ⟨by rintro (rfl | ⟨hai, hib, haj, hjb⟩); · rfl
          · exact le_antisymm (hib.trans ((not_lt.mp hab).trans haj))
              (hjb.trans ((not_lt.mp hab).trans hai)), Or.inl⟩
    simp [hiff]
section Comp
variable {n : ℕ} (E F : AcyclicQuiverNetwork n)
private abbrev CompV := NetVertex n (Fin (E.numMid + F.numMid))
private abbrev embL {m₁ m₂ : ℕ} : NetVertex n (Fin m₁) → NetVertex n (Fin (m₁ + m₂))
  | .src i => .src i | .mid u => .mid (finSumFinEquiv (.inl u)) | .snk j => .snk j
private abbrev embR {m₁ m₂ : ℕ} : NetVertex n (Fin m₂) → NetVertex n (Fin (m₁ + m₂))
  | .src i => .src i | .mid v => .mid (finSumFinEquiv (.inr v)) | .snk j => .snk j
private abbrev preE (k : Fin n) := (E.snk_unique k).default
private abbrev postF (k : Fin n) := (F.src_unique k).default
private lemma snk_eq {k} (x y : Σ u, E.Adj u (.snk k)) : x = y :=
  ((E.snk_unique k).uniq x).trans ((E.snk_unique k).uniq y).symm
private lemma src_eq {k} (x y : Σ v, F.Adj (.src k) v) : x = y :=
  ((F.src_unique k).uniq x).trans ((F.src_unique k).uniq y).symm
private abbrev NSnk {m : ℕ} : NetVertex n (Fin m) → Prop | .snk _ => False | _ => True
private abbrev NSrc {m : ℕ} : NetVertex n (Fin m) → Prop | .src _ => False | _ => True
private def isLV {m₁ m₂ : ℕ} : NetVertex n (Fin (m₁ + m₂)) → Bool
  | .src _ => true | .mid w => (finSumFinEquiv.symm w).isLeft | .snk _ => false
private lemma preE_ns (k : Fin n) : NSnk (preE E k).1 := by cases h : (preE E k).1 with
  | src _ | mid _ => trivial
  | snk m => exact (E.adj_snk_source_isEmpty m _).false (h ▸ (preE E k).2)
private lemma postF_ns (k : Fin n) : NSrc (postF F k).1 := by cases h : (postF F k).1 with
  | mid _ | snk _ => trivial
  | src m => exact (F.adj_src_target_isEmpty _ m).false (h ▸ (postF F k).2)
private lemma adj_nsL {u} {v : Fin E.numMid} (e : E.Adj u (.mid v)) : NSnk u := by
  cases u with | src _ | mid _ => trivial | snk m => exact (E.adj_snk_source_isEmpty m _).false e
private lemma adj_nsR {u : Fin F.numMid} {v} (e : F.Adj (.mid u) v) : NSrc v := by
  cases v with | src m => exact (F.adj_src_target_isEmpty _ m).false e | mid _ | snk _ => trivial
private lemma embL_ne_R {m₁ m₂ : ℕ} {u : NetVertex n (Fin m₁)} {v : NetVertex n (Fin m₂)}
    (hu : NSnk u) (hv : NSrc v) : embL (m₂ := m₂) u ≠ embR (m₁ := m₁) v := fun h ↦ by
  have hc := congrArg isLV h; cases u <;> cases v <;> simp [NSnk, NSrc, isLV] at hu hv hc
private lemma embL_inj {m₁ m₂} {u₁ u₂ : NetVertex n (Fin m₁)} (h₁ : NSnk u₁) (h₂ : NSnk u₂)
    (h : embL (m₂ := m₂) u₁ = embL (m₂ := m₂) u₂) : u₁ = u₂ := by
  cases u₁ <;> cases u₂ <;> simp_all
private lemma embR_inj {m₁ m₂} {v₁ v₂ : NetVertex n (Fin m₂)} (h₁ : NSrc v₁) (h₂ : NSrc v₂)
    (h : embR (m₁ := m₁) v₁ = embR (m₁ := m₁) v₂) : v₁ = v₂ := by
  cases v₁ <;> cases v₂ <;> simp_all
private def compAdj (u v : CompV E F) : Type :=
  (Σ (u' : NetVertex n (Fin E.numMid)) (v' : Fin E.numMid),
    E.Adj u' (.mid v') × PLift (embL u' = u ∧ embL (.mid v') = v)) ⊕
  (Σ (u' : Fin F.numMid) (v' : NetVertex n (Fin F.numMid)),
    F.Adj (.mid u') v' × PLift (embR (.mid u') = u ∧ embR v' = v)) ⊕
  (Σ k : Fin n, PLift (embL (preE E k).1 = u ∧ embR (postF F k).1 = v))
private instance instFintypeCompAdj (u v) : Fintype (compAdj E F u v) :=
  by dsimp [compAdj]; infer_instance
private instance instDecEqCompAdj (u v) : DecidableEq (compAdj E F u v) :=
  let _ := E.instDecidableEqAdj; let _ := F.instDecidableEqAdj
  @instDecidableEqSum _ _ (@instDecidableEqSigma _ _ _ fun _ ↦ @instDecidableEqSigma _ _ _
    fun _ ↦ @instDecidableEqProd _ _ _ instDecEqPLift) (@instDecidableEqSum _ _
    (@instDecidableEqSigma _ _ _ fun _ ↦ @instDecidableEqSigma _ _ _ fun _ ↦
      @instDecidableEqProd _ _ _ instDecEqPLift)
    (@instDecidableEqSigma _ _ _ fun _ ↦ instDecEqPLift))
private abbrev mkL {u'} {v' : Fin E.numMid} (e : E.Adj u' (.mid v')) :
    compAdj E F (embL u') (embL (.mid v')) := .inl ⟨u', v', e, PLift.up ⟨rfl, rfl⟩⟩
private abbrev mkR {u' : Fin F.numMid} {v'} (e : F.Adj (.mid u') v') :
    compAdj E F (embR (.mid u')) (embR v') := .inr (.inl ⟨u', v', e, PLift.up ⟨rfl, rfl⟩⟩)
private abbrev mkB (k : Fin n) : compAdj E F (embL (preE E k).1) (embR (postF F k).1) :=
  .inr (.inr ⟨k, PLift.up ⟨rfl, rfl⟩⟩)
private def compLayer (w : Fin (E.numMid + F.numMid)) : ℕ :=
  (finSumFinEquiv.symm w).elim E.layer (fun v ↦ E.layerBound + 1 + F.layer v)
private lemma compLayer_lt (w) : compLayer E F w < E.layerBound + 1 + F.layerBound := by
  dsimp [compLayer]; cases finSumFinEquiv.symm w with
  | inl u => have := E.layer_lt u; dsimp; omega | inr v => have := F.layer_lt v; dsimp; omega
private lemma layer_embL {u : NetVertex n (Fin E.numMid)} (hu : NSnk u) :
    totalLayer (E.layerBound + 1 + F.layerBound) (compLayer E F) (embL u) =
      totalLayer E.layerBound E.layer u := by cases u <;> simp [NSnk, embL, compLayer] at hu ⊢
private lemma layer_embR {v : NetVertex n (Fin F.numMid)} (hv : NSrc v) :
    totalLayer (E.layerBound + 1 + F.layerBound) (compLayer E F) (embR v) =
      E.layerBound + 1 + totalLayer F.layerBound F.layer v := by
  cases v <;> simp [NSrc, embR, compLayer] at hv ⊢ <;> omega
private lemma compAdj_strict {u v} (e : compAdj E F u v) :
    totalLayer (E.layerBound + 1 + F.layerBound) (compLayer E F) u <
    totalLayer (E.layerBound + 1 + F.layerBound) (compLayer E F) v := by
  rcases e with ⟨u', v', a, ⟨rfl, rfl⟩⟩ | ⟨u', v', a, ⟨rfl, rfl⟩⟩ | ⟨k, ⟨rfl, rfl⟩⟩
  · rw [layer_embL E F (adj_nsL E a), layer_embL E F (u := .mid v') trivial]
    exact E.strict_layer a
  · rw [layer_embR E F (v := .mid u') trivial, layer_embR E F (adj_nsR F a)]
    exact Nat.add_lt_add_left (F.strict_layer a) _
  · rw [layer_embL E F (preE_ns E k), layer_embR E F (postF_ns F k)]
    have hle := E.strict_layer (preE E k).2; simp only [totalLayer_snk] at hle; omega
private def liftL {s} : ∀ {u}, NSnk u → ArrowWalk E.Adj s u →
    ArrowWalk (compAdj E F) (embL s) (embL u)
  | _, _, @Quiver.Path.nil _ ⟨_⟩ _ => .nil (embL s) | .snk _, hu, _ => hu.elim
  | .src m, _, @Quiver.Path.cons _ ⟨_⟩ _ w _ _ e => ((E.adj_src_target_isEmpty w m).false e).elim
  | .mid _, _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ p' e => (liftL (adj_nsL E e) p').cons (mkL E F e)
private def liftR {s} (hs : NSrc s) : ∀ {v}, NSrc v → ArrowWalk F.Adj s v →
    ArrowWalk (compAdj E F) (embR s) (embR v)
  | _, _, @Quiver.Path.nil _ ⟨_⟩ _ => .nil (embR s) | .src _, hv, _ => hv.elim
  | _, _, @Quiver.Path.cons _ ⟨_⟩ _ (.src m) _ p' _ =>
    False.elim (by have h := (F.mem_vertices_src_iff p' m).mp
                     (@Quiver.Path.end_mem_vertices _ ⟨F.Adj⟩ _ _ p'); subst h; exact hs)
  | _, _, @Quiver.Path.cons _ ⟨_⟩ _ (.mid u') _ p' e =>
    (liftR hs (v := .mid u') trivial p').cons (mkR E F e)
  | _, _, @Quiver.Path.cons _ ⟨_⟩ _ (.snk m) _ _ e =>
    ((F.adj_snk_source_isEmpty m _).false e).elim
private lemma liftR_mid {s t} (hs : NSrc s) (ht : NSrc t) {u'}
    (p' : ArrowWalk F.Adj s (.mid u')) (e : F.Adj (.mid u') t) :
    liftR E F hs ht (p'.cons e) = (liftR E F hs (v := .mid u') trivial p').cons (mkR E F e) := by
  cases t with | src _ => exact ht.elim | mid _ | snk _ => rfl
private lemma mem_liftL {s u} (hu : NSnk u) (p : ArrowWalk E.Adj s u) {z}
    (hz : z ∈ p.vertices) : embL z ∈ (liftL E F hu p).vertices := by
  induction p with
  | nil => simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hz; subst hz
           exact @Quiver.Path.start_mem_vertices _ ⟨compAdj E F⟩ _ _ _
  | @cons w t _ e ih => cases t with
    | src m => exact ((E.adj_src_target_isEmpty w m).false e).elim | snk _ => exact hu.elim
    | mid _ => dsimp [liftL]; simp only [ArrowWalk.vertices_cons, List.concat_eq_append,
        List.mem_append, List.mem_singleton] at hz ⊢; exact hz.imp (ih _) (congrArg embL)
private lemma mem_liftR {s v} (hs : NSrc s) (hv : NSrc v) (p : ArrowWalk F.Adj s v)
    {z} (hz : z ∈ p.vertices) : embR z ∈ (liftR E F hs hv p).vertices := by
  induction p with
  | nil => simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hz; subst hz
           exact @Quiver.Path.start_mem_vertices _ ⟨compAdj E F⟩ _ _ _
  | @cons w _ p' e ih => cases w with
    | src m => have h := (F.mem_vertices_src_iff p' m).mp
                 (@Quiver.Path.end_mem_vertices _ ⟨F.Adj⟩ _ _ p'); subst h; exact hs.elim
    | snk m => exact ((F.adj_snk_source_isEmpty m _).false e).elim
    | mid _ => rw [liftR_mid]; simp only [ArrowWalk.vertices_cons, List.concat_eq_append,
        List.mem_append, List.mem_singleton] at hz ⊢; exact hz.imp (ih trivial) (congrArg embR)
private def stripE {i k : Fin n} : ArrowWalk E.Adj (.src i) (.snk k) →
    ArrowWalk E.Adj (.src i) (preE E k).1
  | @Quiver.Path.cons _ ⟨_⟩ _ w _ q e => (Sigma.mk.inj (snk_eq E ⟨w, e⟩ (preE E k))).1 ▸ q
private lemma stripE_cons {i k : Fin n} (p : ArrowWalk E.Adj (.src i) (.snk k)) :
    (stripE E p).cons (preE E k).2 = p := by cases p with | @cons w _ q e =>
  obtain ⟨hw, he⟩ := Sigma.mk.inj (snk_eq E ⟨w, e⟩ (preE E k)); subst hw; cases eq_of_heq he; rfl
private def stripF {k : Fin n} : ∀ {v}, NSrc v → ArrowWalk F.Adj (.src k) v →
    ArrowWalk F.Adj (postF F k).1 v
  | _, hv, @Quiver.Path.nil _ ⟨_⟩ _ => hv.elim
  | z, _, @Quiver.Path.cons _ ⟨_⟩ _ (.src _) _ (@Quiver.Path.nil _ ⟨_⟩ _) e =>
    (Sigma.mk.inj (src_eq F ⟨z, e⟩ (postF F k))).1.symm ▸ .nil _
  | _, _, @Quiver.Path.cons _ ⟨_⟩ _ (.src m) _ (@Quiver.Path.cons _ ⟨_⟩ _ _ _ _ e') _ =>
    ((F.adj_src_target_isEmpty _ m).false e').elim
  | _, _, @Quiver.Path.cons _ ⟨_⟩ _ (.mid u') _ p' e => (stripF (v := .mid u') trivial p').cons e
  | _, _, @Quiver.Path.cons _ ⟨_⟩ _ (.snk m) _ _ e =>
    ((F.adj_snk_source_isEmpty m _).false e).elim
private lemma stripF_comp {k : Fin n} {v} (hv : NSrc v) (p : ArrowWalk F.Adj (.src k) v) :
    ((ArrowWalk.nil (NetVertex.src k)).cons (postF F k).2).comp (stripF F hv p) = p := by
  induction p with | nil => exact hv.elim | @cons w z p' e ih => cases w with
    | src m => cases p' with
      | nil => obtain ⟨hz, he⟩ := Sigma.mk.inj (src_eq F ⟨z, e⟩ (postF F k))
               subst hz; obtain rfl := eq_of_heq he; rfl
      | cons _ e' => exact ((F.adj_src_target_isEmpty _ m).false e').elim
    | mid _ => exact congrArg (fun r ↦ ArrowWalk.cons r e) (ih trivial)
    | snk m => exact ((F.adj_snk_source_isEmpty m _).false e).elim
private def unliftL {s} (hs : NSnk s) : ∀ {b}, ArrowWalk (compAdj E F) (embL s) b →
    ∀ {u}, NSnk u → embL u = b → ArrowWalk E.Adj s u
  | _, @Quiver.Path.nil _ ⟨_⟩ _, _, hu, hb => embL_inj hs hu hb.symm ▸ .nil s
  | _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ q' (.inl ⟨_, v₀, e₀, ⟨rfl, rfl⟩⟩), _, hu, hb =>
    (embL_inj hu (u₂ := .mid v₀) trivial hb).symm ▸ (unliftL hs q' (adj_nsL E e₀) rfl).cons e₀
  | _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ _ (.inr (.inl ⟨_, _, e₀, ⟨_, hy⟩⟩)), _, hu, hb =>
    (embL_ne_R hu (adj_nsR F e₀) (hb.trans hy.symm)).elim
  | _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ _ (.inr (.inr ⟨k, ⟨_, hk⟩⟩)), _, hu, hb =>
    (embL_ne_R hu (postF_ns F k) (hb.trans hk.symm)).elim
private lemma liftL_unliftL {s} (hs : NSnk s) {b} (q : ArrowWalk (compAdj E F) (embL s) b)
    {u} (hu : NSnk u) (hb : embL u = b) : liftL E F hu (unliftL E F hs q hu hb) = hb ▸ q := by
  induction q generalizing u with
  | nil => obtain rfl : s = u := embL_inj hs hu hb.symm; cases hb; rfl
  | @cons _ _ _ e ih =>
    rcases e with ⟨_, v₀, e₀, ⟨rfl, rfl⟩⟩ | ⟨_, _, e₀, ⟨_, hy⟩⟩ | ⟨k, ⟨_, hk⟩⟩
    · obtain rfl : u = .mid v₀ := embL_inj hu (u₂ := .mid v₀) trivial hb; cases hb
      dsimp [unliftL, liftL]; rw [ih (adj_nsL E e₀) rfl]
    · exact (embL_ne_R hu (adj_nsR F e₀) (hb.trans hy.symm)).elim
    · exact (embL_ne_R hu (postF_ns F k) (hb.trans hk.symm)).elim
private lemma unliftL_liftL {s u} (hs : NSnk s) (hu : NSnk u) (p : ArrowWalk E.Adj s u) :
    unliftL E F hs (liftL E F hu p) hu rfl = p := by
  induction p with | nil => rfl | @cons w t _ e ih => cases t with
    | src m => exact ((E.adj_src_target_isEmpty w m).false e).elim
    | snk _ => exact hu.elim | mid _ => dsimp [liftL, unliftL]; rw [ih]
private def splitW {i : Fin n} : ∀ {b}, ArrowWalk (compAdj E F) (.src i) b → ∀ {v}, NSrc v →
    embR v = b → Σ k : Fin n,
      ArrowWalk E.Adj (.src i) (preE E k).1 × ArrowWalk F.Adj (postF F k).1 v
  | _, @Quiver.Path.nil _ ⟨_⟩ _, _, hv, hb => (embL_ne_R (u := .src i) trivial hv hb.symm).elim
  | _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ _ (.inl ⟨_, v₀, _, ⟨_, hu⟩⟩), _, hv, hb =>
    (embL_ne_R (u := .mid v₀) trivial hv (hu.trans hb.symm)).elim
  | _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ q' (.inr (.inl ⟨u₀, _, e₀, ⟨hu, hv₀⟩⟩)), _, hv, hb =>
    let r := splitW q' (v := .mid u₀) trivial hu
    ⟨r.1, r.2.1, (embR_inj hv (adj_nsR F e₀) (hb.trans hv₀.symm)).symm ▸ r.2.2.cons e₀⟩
  | _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ q' (.inr (.inr ⟨k, ⟨hu, hv₀⟩⟩)), _, hv, hb =>
    ⟨k, unliftL E F (s := .src i) trivial q' (preE_ns E k) hu,
      (embR_inj hv (postF_ns F k) (hb.trans hv₀.symm)).symm ▸ .nil _⟩
private lemma splitW_glue {i k : Fin n} (qE : ArrowWalk E.Adj (.src i) (preE E k).1)
    {v} (hv : NSrc v) (qF : ArrowWalk F.Adj (postF F k).1 v) :
    splitW E F (((liftL E F (s := .src i) (preE_ns E k) qE).cons (mkB E F k)).comp
      (liftR E F (postF_ns F k) hv qF)) hv rfl = ⟨k, qE, qF⟩ := by
  induction qF with
  | nil => dsimp [liftR, Quiver.Path.comp, splitW]
           rw [unliftL_liftL E F (s := .src i) trivial (preE_ns E k) qE]
  | @cons w _ qF' e ih => cases w with
    | src m => have h := (F.mem_vertices_src_iff qF' m).mp
                 (@Quiver.Path.end_mem_vertices _ ⟨F.Adj⟩ _ _ qF')
               have hs := postF_ns F k; rw [h] at hs; exact hs.elim
    | snk m => exact ((F.adj_snk_source_isEmpty m _).false e).elim
    | mid u' =>
      rw [liftR_mid]; exact congrArg (fun r : Σ k', ArrowWalk E.Adj (.src i) (preE E k').1 ×
          ArrowWalk F.Adj (postF F k').1 (.mid u') ↦ (⟨r.1, r.2.1, r.2.2.cons e⟩ :
            Σ k', ArrowWalk E.Adj (.src i) (preE E k').1 × ArrowWalk F.Adj (postF F k').1 _))
        (ih trivial)
private lemma glue_splitW {i : Fin n} {b} (p : ArrowWalk (compAdj E F) (.src i) b)
    {v} (hv : NSrc v) (hb : embR v = b) : let r := splitW E F p hv hb
    ((liftL E F (s := .src i) (preE_ns E r.1) r.2.1).cons (mkB E F r.1)).comp
      (liftR E F (postF_ns F r.1) hv r.2.2) = hb ▸ p := by
  induction p generalizing v with
  | nil => exact (embL_ne_R (u := .src i) trivial hv hb.symm).elim
  | @cons _ _ p' e ih =>
    rcases e with ⟨_, v₀, _, ⟨_, hu⟩⟩ | ⟨u₀, v₀, e₀, ⟨rfl, rfl⟩⟩ | ⟨k, ⟨rfl, rfl⟩⟩
    · exact (embL_ne_R (u := .mid v₀) trivial hv (hu.trans hb.symm)).elim
    · obtain rfl : v = v₀ := embR_inj hv (adj_nsR F e₀) hb; cases hb; dsimp only [splitW]
      rw [liftR_mid]; exact congrArg (fun r ↦ ArrowWalk.cons r _) (ih (v := .mid u₀) trivial rfl)
    · obtain rfl : v = (postF F k).1 := embR_inj hv (postF_ns F k) hb; cases hb
      dsimp only [splitW, liftR, Quiver.Path.comp]
      rw [liftL_unliftL E F (s := .src i) trivial p' (preE_ns E k) rfl]; rfl
private def glueWalk {i j : Fin n}
    (t : Σ k : Fin n, ArrowWalk E.Adj (.src i) (.snk k) × ArrowWalk F.Adj (.src k) (.snk j)) :
    ArrowWalk (compAdj E F) (.src i) (.snk j) :=
  ((liftL E F (s := .src i) (preE_ns E t.1) (stripE E t.2.1)).cons (mkB E F t.1)).comp
    (liftR E F (postF_ns F t.1) (v := .snk j) trivial (stripF F (v := .snk j) trivial t.2.2))
private def compWalkEquiv (i j : Fin n) :
    (Σ k : Fin n, ArrowWalk E.Adj (.src i) (.snk k) × ArrowWalk F.Adj (.src k) (.snk j)) ≃
      ArrowWalk (compAdj E F) (.src i) (.snk j) :=
  ⟨glueWalk E F, fun p ↦ let r := splitW E F p (v := .snk j) trivial rfl
    ⟨r.1, r.2.1.cons (preE E r.1).2,
      ((ArrowWalk.nil (NetVertex.src r.1)).cons (postF F r.1).2).comp r.2.2⟩,
   fun ⟨_, _, _⟩ ↦ by dsimp [glueWalk]; rw [splitW_glue]; dsimp; rw [stripE_cons, stripF_comp],
   fun p ↦ by
    dsimp [glueWalk]
    rw [(arrowWalk_comp_inj_of_isAcyclic F.isAcyclic (stripF_comp F (v := .snk j) trivial _)).2]
    exact glue_splitW E F p (v := .snk j) trivial rfl⟩
private lemma mem_glueL {i j k : Fin n} (pE : ArrowWalk E.Adj (.src i) (.snk k))
    (pF : ArrowWalk F.Adj (.src k) (.snk j)) {v} (hv : v ∈ pE.vertices) (hne : v ≠ .snk k) :
    embL v ∈ (glueWalk E F ⟨k, pE, pF⟩).vertices := by
  rw [← stripE_cons E pE, ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
    List.mem_singleton] at hv; dsimp [glueWalk]
  rw [@ArrowWalk.vertices_comp _ (compAdj E F), @ArrowWalk.vertices_cons _ (compAdj E F),
    List.concat_eq_append, List.dropLast_concat, List.mem_append]
  exact Or.inl (mem_liftL E F (s := .src i) (preE_ns E k) _ (hv.resolve_right hne))
private lemma mem_glueR {i j k : Fin n} (pE : ArrowWalk E.Adj (.src i) (.snk k))
    (pF : ArrowWalk F.Adj (.src k) (.snk j)) {v} (hv : v ∈ pF.vertices) (hne : v ≠ .src k) :
    embR v ∈ (glueWalk E F ⟨k, pE, pF⟩).vertices := by
  rw [← stripF_comp F (v := .snk j) trivial pF, ArrowWalk.vertices_nil_cons_comp,
    List.mem_cons] at hv; dsimp [glueWalk]
  rw [@ArrowWalk.vertices_comp _ (compAdj E F), List.mem_append]
  exact Or.inr (mem_liftR E F (postF_ns F k) (v := .snk j) trivial _ (hv.resolve_left hne))
private def compSrcEquiv (i : Fin n) : (Σ w, compAdj E F (.src i) w) ≃ Σ v, E.Adj (.src i) v :=
  ⟨fun
    | ⟨_, .inl ⟨_, v', e, ⟨hx, _⟩⟩⟩ =>
      ⟨.mid v', embL_inj (adj_nsL E e) (u₂ := .src i) trivial hx ▸ e⟩
    | ⟨_, .inr (.inl ⟨u', _, _, ⟨hv', _⟩⟩)⟩ =>
      (embL_ne_R (u := .src i) trivial (v := .mid u') trivial hv'.symm).elim
    | ⟨_, .inr (.inr ⟨k, ⟨hk, _⟩⟩)⟩ =>
      ⟨.snk k, embL_inj (preE_ns E k) (u₂ := .src i) trivial hk ▸ (preE E k).2⟩, fun
    | ⟨.src m, e⟩ => ((E.adj_src_target_isEmpty _ m).false e).elim
    | ⟨.mid u, e⟩ => ⟨embL (.mid u), mkL E F e⟩
    | ⟨.snk k, e⟩ => ⟨embR (postF F k).1, .inr (.inr ⟨k,
        PLift.up ⟨congrArg embL (congrArg Sigma.fst (snk_eq E _ ⟨.src i, e⟩)), rfl⟩⟩)⟩,
   fun ⟨_, a⟩ ↦ by rcases a with ⟨_, _, e, ⟨hx, rfl⟩⟩ | ⟨u', _, _, ⟨hv', _⟩⟩ | ⟨_, ⟨_, rfl⟩⟩
                   · obtain rfl := embL_inj (adj_nsL E e) (u₂ := .src i) trivial hx; rfl
                   · exact (embL_ne_R (u := .src i) trivial (v := .mid u') trivial hv'.symm).elim
                   · rfl,
   fun x ↦ ((E.src_unique i).uniq _).trans ((E.src_unique i).uniq x).symm⟩
private def compSnkEquiv (j : Fin n) : (Σ w, compAdj E F w (.snk j)) ≃ Σ u, F.Adj u (.snk j) :=
  ⟨fun
    | ⟨_, .inl ⟨_, v', _, ⟨_, hu'⟩⟩⟩ =>
      (embL_ne_R (u := .mid v') trivial (v := .snk j) trivial hu').elim
    | ⟨_, .inr (.inl ⟨u', _, e, ⟨_, hy⟩⟩)⟩ =>
      ⟨.mid u', embR_inj (adj_nsR F e) (v₂ := .snk j) trivial hy ▸ e⟩
    | ⟨_, .inr (.inr ⟨k, ⟨_, hk⟩⟩)⟩ =>
      ⟨.src k, embR_inj (postF_ns F k) (v₂ := .snk j) trivial hk ▸ (postF F k).2⟩, fun
    | ⟨.snk m, e⟩ => ((F.adj_snk_source_isEmpty m _).false e).elim
    | ⟨.mid v, e⟩ => ⟨embR (.mid v), mkR E F e⟩
    | ⟨.src k, e⟩ => ⟨embL (preE E k).1, .inr (.inr ⟨k,
        PLift.up ⟨rfl, congrArg embR (congrArg Sigma.fst (src_eq F _ ⟨.snk j, e⟩))⟩⟩)⟩,
   fun ⟨_, a⟩ ↦ by rcases a with ⟨_, v', _, ⟨_, hu'⟩⟩ | ⟨_, _, e, ⟨rfl, hy⟩⟩ | ⟨_, ⟨rfl, _⟩⟩
                   · exact (embL_ne_R (u := .mid v') trivial (v := .snk j) trivial hu').elim
                   · obtain rfl := embR_inj (adj_nsR F e) (v₂ := .snk j) trivial hy; rfl
                   · rfl,
   fun x ↦ ((F.snk_unique j).uniq _).trans ((F.snk_unique j).uniq x).symm⟩
/-- Ordinary concatenation `E ∘ F` of two `AcyclicQuiverNetwork n`. -/
def compQuiver : AcyclicQuiverNetwork n where
  numMid := E.numMid + F.numMid; Adj := compAdj E F; layerBound := E.layerBound + 1 + F.layerBound
  layer := compLayer E F; layer_lt := compLayer_lt E F; strict_layer := compAdj_strict E F
  src_unique i := @Equiv.unique _ _ (E.src_unique i) (compSrcEquiv E F i)
  snk_unique j := @Equiv.unique _ _ (F.snk_unique j) (compSnkEquiv E F j)
  crossing {i₁ i₂ j₁ j₂} hi hj p q hdisj := by
    obtain ⟨⟨k₁, pE, pF⟩, rfl⟩ := (compWalkEquiv E F i₁ j₁).surjective p
    obtain ⟨⟨k₂, qE, qF⟩, rfl⟩ := (compWalkEquiv E F i₂ j₂).surjective q
    rcases lt_trichotomy k₁ k₂ with hk12 | rfl | hk21
    · have hnon := F.crossing hk12 hj pF qF
      rw [areVertexDisjoint_iff] at hnon; push Not at hnon; obtain ⟨v, hvp, hvq⟩ := hnon
      exact (areVertexDisjoint_iff.mp hdisj) (embR v)
        (mem_glueR E F pE pF hvp fun hv ↦
          hk12.ne (NetVertex.src.inj ((F.mem_vertices_src_iff qF k₁).mp (hv ▸ hvq)).symm))
        (mem_glueR E F qE qF hvq fun hv ↦
          hk12.ne (NetVertex.src.inj ((F.mem_vertices_src_iff pF k₂).mp (hv ▸ hvp))))
    · have hmem : ∀ (i₀ j₀) (qE : ArrowWalk E.Adj (.src i₀) (.snk k₁))
          (qF : ArrowWalk F.Adj (.src k₁) (.snk j₀)),
          embL (preE E k₁).1 ∈ (glueWalk E F ⟨k₁, qE, qF⟩).vertices := fun _ _ _ _ ↦ by
        dsimp [glueWalk]; rw [@ArrowWalk.vertices_comp _ (compAdj E F),
          @ArrowWalk.vertices_cons _ (compAdj E F), List.concat_eq_append, List.dropLast_concat,
          List.mem_append]; exact Or.inl (@Quiver.Path.end_mem_vertices _ ⟨compAdj E F⟩ _ _ _)
      exact (areVertexDisjoint_iff.mp hdisj) _ (hmem i₁ j₁ pE pF) (hmem i₂ j₂ qE qF)
    · have hnon := E.crossing hi hk21 pE qE
      rw [areVertexDisjoint_iff] at hnon; push Not at hnon; obtain ⟨v, hvp, hvq⟩ := hnon
      exact (areVertexDisjoint_iff.mp hdisj) (embL v)
        (mem_glueL E F pE pF hvp fun hv ↦
          hk21.ne (NetVertex.snk.inj ((E.mem_vertices_snk_iff qE k₁).mp (hv ▸ hvq))))
        (mem_glueL E F qE qF hvq fun hv ↦
          hk21.ne (NetVertex.snk.inj ((E.mem_vertices_snk_iff pE k₂).mp (hv ▸ hvp)).symm))
theorem compQuiver_def : (compQuiver E F).numMid = E.numMid + F.numMid := by rfl
/-- The path matrix of `compQuiver E F` equals `E.pathMatrix * F.pathMatrix`. -/
@[simp, grind =] theorem pathMatrix_compQuiver :
    (compQuiver E F).pathMatrix = E.pathMatrix * F.pathMatrix := by
  ext i j; rw [(compQuiver E F).pathMatrix_eq_natCard, Matrix.mul_apply]; dsimp [compQuiver]
  rw [Nat.card_congr (compWalkEquiv E F i j).symm, Nat.card_sigma]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Nat.card_prod, E.pathMatrix_eq_natCard, F.pathMatrix_eq_natCard]
private abbrev condAdj (u v : CompV E F) : Type := PLift (Nonempty (compAdj E F u v))
private instance instFintypeCondAdj (u v) : Fintype (condAdj E F u v) :=
  @instFintypePLift _ (if h : (Finset.univ : Finset (compAdj E F u v)).Nonempty
    then isTrue ⟨h.choose⟩ else isFalse fun ⟨x⟩ ↦ h ⟨x, Finset.mem_univ x⟩)
private instance instDecEqCondAdj (u v) : DecidableEq (condAdj E F u v) := instDecEqPLift
private def condMapWalk {u} : ∀ {v}, ArrowWalk (compAdj E F) u v → ArrowWalk (condAdj E F) u v
  | _, @Quiver.Path.nil _ ⟨_⟩ _ => .nil u
  | _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ r' e => (condMapWalk r').cons (PLift.up ⟨e⟩)
private lemma vertices_condMapWalk {u v} (r : ArrowWalk (compAdj E F) u v) :
    (condMapWalk E F r).vertices = r.vertices := by
  induction r with | nil => rfl | cons _ _ ih => dsimp [condMapWalk]; simp [ih]
private lemma condMapWalk_surj {u v} : Function.Surjective (condMapWalk E F (u := u) (v := v)) :=
  fun r ↦ by induction r with | nil => exact ⟨.nil u, rfl⟩ | cons _ e ih =>
    obtain ⟨r', rfl⟩ := ih; obtain ⟨e'⟩ := e.down; exact ⟨r'.cons e', rfl⟩
private abbrev condUnique {α : Type} {P : α → Type} (u : Unique (Σ x, P x)) :
    Unique (Σ x, PLift (Nonempty (P x))) :=
  ⟨⟨⟨u.default.1, PLift.up ⟨u.default.2⟩⟩⟩, fun ⟨x, ⟨⟨e⟩⟩⟩ ↦ by
    obtain rfl : x = u.default.1 := congrArg Sigma.fst (u.uniq ⟨x, e⟩)
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))⟩
/-- Condensed concatenation `E • F`: merges parallel edges in `compQuiver E F`. -/
def condCompQuiver : AcyclicQuiverNetwork n where
  numMid := E.numMid + F.numMid; Adj := condAdj E F; layerBound := E.layerBound + 1 + F.layerBound
  layer := compLayer E F; layer_lt := compLayer_lt E F
  strict_layer e := compAdj_strict E F e.down.some
  src_unique i := condUnique ((compQuiver E F).src_unique i)
  snk_unique j := condUnique ((compQuiver E F).snk_unique j)
  crossing hi hj p q hdisj := by
    obtain ⟨p', rfl⟩ := condMapWalk_surj E F p; obtain ⟨q', rfl⟩ := condMapWalk_surj E F q
    exact (compQuiver E F).crossing hi hj p' q'
      ((@areVertexDisjoint_iff _ (compQuiver E F).Adj _ _ _ _ p' q').mpr fun v hp hq ↦
        (areVertexDisjoint_iff.mp hdisj) v ((vertices_condMapWalk E F p').symm ▸ hp)
          ((vertices_condMapWalk E F q').symm ▸ hq))
theorem condCompQuiver_def : (condCompQuiver E F).numMid = E.numMid + F.numMid := by rfl
theorem pathMatrix_condCompQuiver_le (i j : Fin n) :
    (condCompQuiver E F).pathMatrix i j ≤ (compQuiver E F).pathMatrix i j := by
  rw [(condCompQuiver E F).pathMatrix_eq_natCard, (compQuiver E F).pathMatrix_eq_natCard]
  have hfin : Finite (ArrowWalk (compQuiver E F).Adj (.src i) (.snk j)) := inferInstance
  dsimp [condCompQuiver, compQuiver] at hfin ⊢
  exact @Nat.card_le_card_of_surjective _ _ hfin (condMapWalk E F) (condMapWalk_surj E F)
theorem pathMatrix_condCompQuiver_pos_iff (i j : Fin n) :
    0 < (condCompQuiver E F).pathMatrix i j ↔ 0 < (compQuiver E F).pathMatrix i j :=
  ⟨fun h ↦ h.trans_le (pathMatrix_condCompQuiver_le E F i j), fun h ↦ by
    rw [(compQuiver E F).pathMatrix_eq_natCard] at h
    rw [(condCompQuiver E F).pathMatrix_eq_natCard]
    have h1 : Finite (ArrowWalk (condCompQuiver E F).Adj (.src i) (.snk j)) := inferInstance
    dsimp [condCompQuiver, compQuiver] at h1 h ⊢
    obtain ⟨⟨q⟩, -⟩ := Nat.card_pos_iff.mp h
    exact Nat.card_pos_iff.mpr ⟨⟨condMapWalk E F q⟩, h1⟩⟩
private lemma compAdj_layer_le_of_walk {u v} (p : ArrowWalk (compAdj E F) u v) :
    totalLayer (E.layerBound + 1 + F.layerBound) (compLayer E F) u ≤
      totalLayer (E.layerBound + 1 + F.layerBound) (compLayer E F) v := by
  induction p with | nil => exact le_rfl | cons _ e ih => exact ih.trans (compAdj_strict E F e).le
private def unliftR {s : NetVertex n (Fin F.numMid)} (hs : NSrc s) :
    ∀ {v : CompV E F} {t : NetVertex n (Fin F.numMid)}, NSrc t →
      embR (m₁ := E.numMid) t = v →
      ArrowWalk (compAdj E F) (embR (m₁ := E.numMid) s) v → ArrowWalk F.Adj s t
  | _, t, ht, hv, @Quiver.Path.nil _ ⟨_⟩ _ => embR_inj hs ht hv.symm ▸ .nil s
  | _, t, ht, hv, @Quiver.Path.cons _ ⟨_⟩ _ w _ p' e => by
    rcases e with ⟨_, v', _, ⟨_, hv'⟩⟩ | ⟨u', v', e₀, ⟨hu', hv'⟩⟩ | ⟨k, ⟨hk, _⟩⟩
    · exact ((embL_ne_R (u := .mid v') trivial ht) (hv'.trans hv.symm)).elim
    · obtain rfl : t = v' := embR_inj ht (adj_nsR F e₀) (hv.trans hv'.symm)
      exact (unliftR hs (t := .mid u') trivial hu' p').cons e₀
    · have h1 := compAdj_layer_le_of_walk E F p'
      rw [← hk, layer_embR E F hs, layer_embL E F (preE_ns E k)] at h1
      have h2 := E.strict_layer (preE E k).2; simp only [totalLayer_snk] at h2; omega
private lemma vertices_unliftR {s : NetVertex n (Fin F.numMid)} (hs : NSrc s) :
    ∀ {v : CompV E F} {t : NetVertex n (Fin F.numMid)} (ht : NSrc t)
      (hv : embR (m₁ := E.numMid) t = v)
      (p : ArrowWalk (compAdj E F) (embR (m₁ := E.numMid) s) v),
      (unliftR E F hs ht hv p).vertices.map (embR (m₁ := E.numMid)) = p.vertices := by
  intro v t ht hv p; induction p generalizing t with
  | nil => obtain rfl := embR_inj hs ht hv.symm; cases hv; rfl
  | @cons w b p' e ih =>
    rcases e with ⟨_, v', _, ⟨_, hv'⟩⟩ | ⟨u', v', e₀, ⟨hu', hv'⟩⟩ | ⟨k, ⟨hk, _⟩⟩
    · exact ((embL_ne_R (u := .mid v') trivial ht) (hv'.trans hv.symm)).elim
    · obtain rfl : t = v' := embR_inj ht (adj_nsR F e₀) (hv.trans hv'.symm)
      subst hv; cases hv'; dsimp [unliftR]
      change List.map embR
          ((@ArrowWalk.vertices _ F.Adj _ _ (unliftR E F hs trivial hu' p')).concat t) =
        (@ArrowWalk.vertices _ (compAdj E F) _ _ p').concat (embR t)
      rw [List.map_concat, ih (t := .mid u') trivial hu']
    · have h1 := compAdj_layer_le_of_walk E F p'
      rw [← hk, layer_embR E F hs, layer_embL E F (preE_ns E k)] at h1
      have h2 := E.strict_layer (preE E k).2; simp only [totalLayer_snk] at h2; omega
private lemma arrowWalk_head_cases {V : Type} {Q : V → V → Type} {u v : V}
    (p : ArrowWalk Q u v) : (∃ h : u = v, p = h ▸ .nil u) ∨
      ∃ w, ∃ (e : Q u w) (r : ArrowWalk Q w v), p = ((ArrowWalk.nil u).cons e).comp r := by
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons _ e ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨w, e₀, r, rfl⟩
    · exact Or.inr ⟨_, e, .nil _, rfl⟩
    · exact Or.inr ⟨w, e₀, r.cons e, rfl⟩
private lemma arrowWalk_vertices_head {V : Type} {Q : V → V → Type} {w v : V}
    (r : ArrowWalk Q w v) : ∃ tl, r.vertices = w :: tl := by
  induction r with
  | nil => exact ⟨[], rfl⟩
  | cons _ _ ih =>
    obtain ⟨tl, htl⟩ := ih
    exact ⟨tl.concat _, by rw [ArrowWalk.vertices_cons, htl]; rfl⟩
private lemma arrowWalk_comp_vertices {V : Type} {Q : V → V → Type} {u w v : V}
    (e : Q u w) (r : ArrowWalk Q w v) :
    (((ArrowWalk.nil u).cons e).comp r).vertices = u :: r.vertices := by
  induction r with
  | nil => rfl
  | cons r' e' ih =>
    change ((((ArrowWalk.nil u).cons e).comp r').cons e').vertices = _
    rw [ArrowWalk.vertices_cons, ih, ArrowWalk.vertices_cons]; rfl
private lemma simpleStar_adj_mid_mid {n : ℕ} {a b : Fin n} :
    ∀ (u v : Fin (simpleStarQuiver a b).numMid),
      IsEmpty ((simpleStarQuiver a b).Adj (.mid u) (.mid v)) := by
  by_cases hab : a < b
  · rw [simpleStarQuiver_of_lt hab]; exact fun _ _ ↦ ⟨fun e ↦ Empty.elim e⟩
  · rw [simpleStarQuiver_of_not_lt hab]; exact fun u _ ↦ Fin.elim0 u
private lemma simpleStar_adj_mid_snk {n : ℕ} {a b k : Fin n} :
    ∀ (u : Fin (simpleStarQuiver a b).numMid),
      (simpleStarQuiver a b).Adj (.mid u) (.snk k) → a ≤ k ∧ k ≤ b := by
  by_cases hab : a < b
  · rw [simpleStarQuiver_of_lt hab]; exact fun _ e ↦ e.down
  · rw [simpleStarQuiver_of_not_lt hab]; exact fun u ↦ Fin.elim0 u
private lemma condComp_nonTrivialStar_src_unique {a b k : Fin n}
    (F : AcyclicQuiverNetwork n) (hk : a ≤ k ∧ k ≤ b) :
    ((condCompQuiver (nonTrivialStarQuiver a b) F).src_unique k).default.1 =
      .mid (finSumFinEquiv (.inl (0 : Fin 1))) := by
  have he : (nonTrivialStarQuiver a b).Adj (.src k) (.mid (0 : Fin 1)) := PLift.up hk
  have ha : (condCompQuiver (nonTrivialStarQuiver a b) F).Adj (.src k)
      (.mid (finSumFinEquiv (.inl (0 : Fin 1)))) :=
    PLift.up ⟨mkL (nonTrivialStarQuiver a b) F he⟩
  exact (congrArg Sigma.fst
    (((condCompQuiver (nonTrivialStarQuiver a b) F).src_unique k).uniq ⟨_, ha⟩)).symm
/-- Any two indices `k₁, k₂ ∈ [a, b]` share the same out-neighbor in
`condCompQuiver (simpleStarQuiver a b) F`. -/
theorem src_unique_condCompQuiver_simpleStar_eq {a b k₁ k₂ : Fin n}
    (hk₁ : a ≤ k₁ ∧ k₁ ≤ b) (hk₂ : a ≤ k₂ ∧ k₂ ≤ b) :
    ((condCompQuiver (simpleStarQuiver a b) F).src_unique k₁).default.1 =
      ((condCompQuiver (simpleStarQuiver a b) F).src_unique k₂).default.1 := by
  by_cases hab : a < b
  · rw [simpleStarQuiver_of_lt hab]
    exact (condComp_nonTrivialStar_src_unique F hk₁).trans
      (condComp_nonTrivialStar_src_unique F hk₂).symm
  · obtain rfl : k₁ = k₂ := le_antisymm (hk₁.2.trans ((not_lt.mp hab).trans hk₂.1))
      (hk₂.2.trans ((not_lt.mp hab).trans hk₁.1)); rfl
/-- If `F` has unique paths to sinks and merges overlapping exits from `[a, b]`, then every walk
to a sink in `condCompQuiver (simpleStarQuiver a b) F` is unique. -/
theorem subsingleton_arrowWalk_condCompQuiver_simpleStar (a b : Fin n)
    (hF : ∀ (w : NetVertex n (Fin F.numMid)) (j : Fin n), Subsingleton (ArrowWalk F.Adj w (.snk j)))
    (hMerge : ∀ (k₁ k₂ j : Fin n), a ≤ k₁ → k₁ ≤ b → a ≤ k₂ → k₂ ≤ b →
      0 < F.pathMatrix k₁ j → 0 < F.pathMatrix k₂ j →
      (F.src_unique k₁).default.1 = (F.src_unique k₂).default.1)
    (u : NetVertex n (Fin (condCompQuiver (simpleStarQuiver a b) F).numMid)) (j : Fin n) :
    Subsingleton (ArrowWalk (condCompQuiver (simpleStarQuiver a b) F).Adj u (.snk j)) := by
  let E := simpleStarQuiver a b
  let H := condCompQuiver E F
  have hnext : ∀ (x w₁ w₂ : NetVertex n (Fin (E.numMid + F.numMid))),
      (∃ e₁ : condAdj E F x w₁, Nonempty (ArrowWalk (condAdj E F) w₁ (.snk j))) →
      (∃ e₂ : condAdj E F x w₂, Nonempty (ArrowWalk (condAdj E F) w₂ (.snk j))) → w₁ = w₂ := by
    rintro x w₁ w₂ ⟨e₁, ⟨r₁⟩⟩ ⟨e₂, ⟨r₂⟩⟩
    cases x with
    | snk m => exact ((H.adj_snk_source_isEmpty m w₁).false e₁).elim
    | src i => exact congrArg Sigma.fst (((H.src_unique i).uniq ⟨w₁, e₁⟩).trans
        ((H.src_unique i).uniq ⟨w₂, e₂⟩).symm)
    | mid m =>
      rcases hsym : finSumFinEquiv.symm m with mE | mF
      · have hm : NetVertex.mid (n := n) m = embL (m₂ := F.numMid) (.mid mE) := by
          dsimp [embL]; congr 1
          exact finSumFinEquiv.symm.injective
            (hsym.trans (finSumFinEquiv.symm_apply_apply _).symm)
        have hmk : ∀ {w} (e : condAdj E F (embL (.mid mE)) w)
            (r : ArrowWalk (condAdj E F) w (.snk j)),
            ∃ k : Fin n, a ≤ k ∧ k ≤ b ∧ 0 < F.pathMatrix k j ∧ w = embR (postF F k).1 := by
          intro w e r; obtain ⟨ec⟩ := e.down
          rcases ec with ⟨u', v', aE, ⟨hx, _⟩⟩ | ⟨u', _, _, ⟨hx, _⟩⟩ | ⟨k, ⟨hx, hw⟩⟩
          · obtain rfl : u' = .mid mE := embL_inj (adj_nsL E aE) trivial hx
            exact ((simpleStar_adj_mid_mid mE v').false aE).elim
          · exact ((embL_ne_R (u := .mid mE) trivial (v := .mid u') trivial) hx.symm).elim
          · have hpe : (preE E k).1 = .mid mE := embL_inj (preE_ns E k) trivial hx
            have hbounds := simpleStar_adj_mid_snk mE (hpe ▸ (preE E k).2)
            obtain ⟨rc, _⟩ := condMapWalk_surj E F r
            have hFwalk := unliftR E F (postF_ns F k) (t := .snk j) trivial rfl (hw ▸ rc)
            have hpos : 0 < F.pathMatrix k j := (F.pathMatrix_pos_iff_nonempty k j).mpr
              ⟨((ArrowWalk.nil (.src k)).cons (postF F k).2).comp hFwalk⟩
            exact ⟨k, hbounds.1, hbounds.2, hpos, hw.symm⟩
        obtain ⟨k₁, hk1a, hk1b, hp1, hw1⟩ := hmk (hm ▸ e₁) r₁
        obtain ⟨k₂, hk2a, hk2b, hp2, hw2⟩ := hmk (hm ▸ e₂) r₂
        rw [hw1, hw2]; congr 1; exact hMerge k₁ k₂ j hk1a hk1b hk2a hk2b hp1 hp2
      · have hm : NetVertex.mid (n := n) m = embR (m₁ := E.numMid) (.mid mF) := by
          dsimp [embR]; congr 1
          exact finSumFinEquiv.symm.injective
            (hsym.trans (finSumFinEquiv.symm_apply_apply _).symm)
        have hlift : ∀ {w} (e : condAdj E F (embR (.mid mF)) w)
            (r : ArrowWalk (condAdj E F) w (.snk j)),
            ∃ q : ArrowWalk F.Adj (.mid mF) (.snk j), q.vertices.map (embR (m₁ := E.numMid)) =
              (((ArrowWalk.nil (embR (m₁ := E.numMid) (.mid mF))).cons e).comp r).vertices := by
          intro w e r
          let p : ArrowWalk (condAdj E F) (embR (.mid mF)) (.snk j) :=
            ((ArrowWalk.nil _).cons e).comp r
          obtain ⟨pc, hpc⟩ := condMapWalk_surj E F p
          refine ⟨unliftR E F (s := .mid mF) trivial (t := .snk j) trivial rfl pc, ?_⟩
          rw [vertices_unliftR, ← vertices_condMapWalk E F pc, hpc]
        obtain ⟨q₁, hq1⟩ := hlift (hm ▸ e₁) r₁; obtain ⟨q₂, hq₂⟩ := hlift (hm ▸ e₂) r₂
        obtain rfl : q₁ = q₂ := (hF (.mid mF) j).elim q₁ q₂
        have hv : (((ArrowWalk.nil _).cons (hm ▸ e₁)).comp r₁).vertices =
            (((ArrowWalk.nil _).cons (hm ▸ e₂)).comp r₂).vertices := hq1.symm.trans hq₂
        rw [arrowWalk_comp_vertices (Q := condAdj E F),
          arrowWalk_comp_vertices (Q := condAdj E F)] at hv
        obtain ⟨_, hr1⟩ := arrowWalk_vertices_head (Q := condAdj E F) r₁
        obtain ⟨_, hr2⟩ := arrowWalk_vertices_head (Q := condAdj E F) r₂
        rw [hr1, hr2] at hv; exact List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq hv)
  have hmain : ∀ (k : ℕ) (x : NetVertex n (Fin (E.numMid + F.numMid))),
      H.layerBound + 1 - totalLayer H.layerBound H.layer x ≤ k →
      ∀ (p q : ArrowWalk (condAdj E F) x (.snk j)), p = q := fun k ↦ by
    induction k using Nat.strong_induction_on with | _ k ih =>
      intro x hk p q
      rcases arrowWalk_head_cases (Q := condAdj E F) p with ⟨rfl, hp⟩ | ⟨w₁, e₁, r₁, rfl⟩
      · rcases arrowWalk_head_cases (Q := condAdj E F) q with ⟨_, hq⟩ | ⟨w₂, e₂, _, _⟩
        · exact hp.trans hq.symm
        · exact ((H.adj_snk_source_isEmpty j w₂).false e₂).elim
      · rcases arrowWalk_head_cases (Q := condAdj E F) q with ⟨rfl, _⟩ | ⟨w₂, e₂, r₂, rfl⟩
        · exact ((H.adj_snk_source_isEmpty j w₁).false e₁).elim
        · obtain rfl : w₁ = w₂ := hnext x w₁ w₂ ⟨e₁, ⟨r₁⟩⟩ ⟨e₂, ⟨r₂⟩⟩
          have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
          have hlt : H.layerBound + 1 - totalLayer H.layerBound H.layer w₁ < k := by
            have h1 := H.strict_layer e₁; have h2 := H.totalLayer_le_bound_succ w₁; omega
          have hr : r₁ = r₂ := ih _ hlt w₁ le_rfl r₁ r₂
          rw [he, hr]
  exact ⟨hmain _ u le_rfl⟩
end Comp
/-- Inductive syntax of planar networks of order `n`. -/
inductive PlanarNetwork (n : ℕ) : Type
  | trivial | simpleStar (a b : Fin n) | comp (E F : PlanarNetwork n)
  | condComp (E F : PlanarNetwork n)
namespace PlanarNetwork
/-- Interpretation of `PlanarNetwork n` as a concrete `AcyclicQuiverNetwork n`. -/
@[expose] def toNetwork {n : ℕ} : PlanarNetwork n → AcyclicQuiverNetwork n
  | .trivial => trivialQuiver n | .simpleStar a b => simpleStarQuiver a b
  | .comp E F => compQuiver E.toNetwork F.toNetwork
  | .condComp E F => condCompQuiver E.toNetwork F.toNetwork
theorem toNetwork_def {n : ℕ} (F : PlanarNetwork n) : F.toNetwork = match F with
    | .trivial => trivialQuiver n | .simpleStar a b => simpleStarQuiver a b
    | .comp E₁ E₂ => compQuiver E₁.toNetwork E₂.toNetwork
    | .condComp E₁ E₂ => condCompQuiver E₁.toNetwork E₂.toNetwork := by cases F <;> rfl
@[simp, grind =] theorem toNetwork_trivial (n : ℕ) :
    (PlanarNetwork.trivial (n := n)).toNetwork = trivialQuiver n := rfl
@[simp, grind =] theorem toNetwork_simpleStar {n : ℕ} (a b : Fin n) :
    (PlanarNetwork.simpleStar a b).toNetwork = simpleStarQuiver a b := rfl
@[simp, grind =] theorem toNetwork_comp {n : ℕ} (E F : PlanarNetwork n) :
    (PlanarNetwork.comp E F).toNetwork = compQuiver E.toNetwork F.toNetwork := rfl
@[simp, grind =] theorem toNetwork_condComp {n : ℕ} (E F : PlanarNetwork n) :
    (PlanarNetwork.condComp E F).toNetwork = condCompQuiver E.toNetwork F.toNetwork := rfl
/-- Path matrix of a `PlanarNetwork n`. -/
@[expose] noncomputable def pathMatrix {n : ℕ} (F : PlanarNetwork n) : Matrix (Fin n) (Fin n) ℕ :=
  F.toNetwork.pathMatrix
theorem pathMatrix_def {n} (F : PlanarNetwork n) : F.pathMatrix = F.toNetwork.pathMatrix := rfl
@[grind =] theorem pathMatrix_apply {n : ℕ} (F : PlanarNetwork n) (i j : Fin n) :
    F.pathMatrix i j = F.toNetwork.pathMatrix i j := rfl
@[simp] theorem pathMatrix_trivial (n : ℕ) : (PlanarNetwork.trivial (n := n)).pathMatrix = 1 := by
  rw [pathMatrix_def, toNetwork_trivial, pathMatrix_trivialQuiver]
@[simp] theorem pathMatrix_simpleStar {n : ℕ} (a b i j : Fin n) :
    (PlanarNetwork.simpleStar a b).pathMatrix i j =
      if (i = j) ∨ (a ≤ i ∧ i ≤ b ∧ a ≤ j ∧ j ≤ b) then 1 else 0 := by
  rw [pathMatrix_apply, toNetwork_simpleStar, pathMatrix_simpleStarQuiver]
@[simp] theorem pathMatrix_comp {n : ℕ} (E F : PlanarNetwork n) :
    (PlanarNetwork.comp E F).pathMatrix = E.pathMatrix * F.pathMatrix := by
  rw [pathMatrix_def, toNetwork_comp, pathMatrix_compQuiver, ← pathMatrix_def, ← pathMatrix_def]
theorem pathMatrix_condComp_le {n : ℕ} (E F : PlanarNetwork n) (i j : Fin n) :
    (PlanarNetwork.condComp E F).pathMatrix i j ≤ (E.pathMatrix * F.pathMatrix) i j := by
  rw [pathMatrix_apply, toNetwork_condComp]
  exact (pathMatrix_condCompQuiver_le E.toNetwork F.toNetwork i j).trans_eq
    (by rw [pathMatrix_compQuiver, pathMatrix_def, pathMatrix_def])
theorem pathMatrix_condComp_pos_iff {n : ℕ} (E F : PlanarNetwork n) (i j : Fin n) :
    0 < (PlanarNetwork.condComp E F).pathMatrix i j ↔ 0 < (E.pathMatrix * F.pathMatrix) i j := by
  rw [pathMatrix_apply, toNetwork_condComp]
  exact (pathMatrix_condCompQuiver_pos_iff E.toNetwork F.toNetwork i j).trans
    (by rw [pathMatrix_compQuiver, pathMatrix_def, pathMatrix_def])
/-- Path families $\Pi_{I,J}(F)$ of a `PlanarNetwork n`. -/
@[expose] def PathFamily {n : ℕ} (F : PlanarNetwork n) (I J : Finset (Fin n))
    (hIJ : I.card = J.card) : Type := Papers.arxiv_2610_04809.PathFamily F.toNetwork I J hIJ
theorem pathFamily_def {n : ℕ} (F : PlanarNetwork n) (I J : Finset (Fin n))
    (hIJ : I.card = J.card) :
    F.PathFamily I J hIJ = Papers.arxiv_2610_04809.PathFamily F.toNetwork I J hIJ := rfl
/-- Concrete `Fin 4` sanity check: `simpleStar 1 3` ($F_{[2,4]}$ in 1-indexed notation) has the
exact expected `0`-`1` block path matrix. -/
theorem simpleStar_one_three_fin4_pathMatrix :
    (PlanarNetwork.simpleStar (1 : Fin 4) 3).pathMatrix =
      !![1, 0, 0, 0; 0, 1, 1, 1; 0, 1, 1, 1; 0, 1, 1, 1] := by
  ext i j; rw [pathMatrix_simpleStar]; fin_cases i <;> fin_cases j <;> decide
end PlanarNetwork
end Papers.arxiv_2610_04809
