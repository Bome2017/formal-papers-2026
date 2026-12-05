module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.BrascampLiebBCCT
public import Papers.arxiv_2608_13972.ExactFPT
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brascamp–Lieb Polytopes and Approximate/Exact Algorithms (§4.2)

Formalizes the remainder of Section 4.2 (`main.tex:1122-1203`) of Hiroshi Hirai,
*Horospherically convex optimization for fractional subspace packing and its applications*
(`arXiv:2608.13972`): the Brascamp–Lieb polytope `BLP(B)`, its `ε`-relaxation `BLP_ε(B)`, the
subspace-packing relation `(4.8)` (`eqn:VXrelation`), **Lemma 4.4** (`lem:BLP_epsilon`),
**Theorem 4.5** (`O(n⁷ m³ ε⁻²)` approximate membership on a real algebraic RAM), and
**Theorem 4.6** (`(1)` `O(n⁷ m³ ε⁻²)` approximate nonemptiness and `(2)` `O(n^{2n+7} m³)` exact
nonemptiness).

## Main definitions

* `Papers.arxiv_2608_13972.BLPolytope`: Brascamp–Lieb polytope `BLP(B)`.
* `Papers.arxiv_2608_13972.BLPolytopeEps`: `ε`-relaxed Brascamp–Lieb polytope `BLP_ε(B)`.
* `Papers.arxiv_2608_13972.blSubspace`: row-space subspace `S_k = image B_kᵀ ⊆ ℝ^n`.
* `Papers.arxiv_2608_13972.dotOrth`: standard-inner-product orthogonal complement `V^⊥`.
* `Papers.arxiv_2608_13972.blpApproxMemProg`: real-RAM approximate membership algorithm.
* `Papers.arxiv_2608_13972.blpApproxNonemptyProg`: real-RAM approximate nonemptiness algorithm.
* `Papers.arxiv_2608_13972.blpExactNonemptyProg`: real-RAM exact nonemptiness algorithm.

## Main results

* `Papers.arxiv_2608_13972.mem_BLPolytope_iff_brascampLiebConst_lt_top`: equivalence of
  `u ∈ BLP(B)` with finiteness of the Brascamp–Lieb constant (via **Theorem 4.3**).
* `Papers.arxiv_2608_13972.bl_subspace_relation`: equation `(4.8)` (`eqn:VXrelation`).
* `Papers.arxiv_2608_13972.lemma_blp_epsilon`: **Lemma 4.4** (`lem:BLP_epsilon`).
* `Papers.arxiv_2608_13972.theorem_blp_approx_mem`: **Theorem 4.5** (`O(n⁷ m³ ε⁻²)`).
* `Papers.arxiv_2608_13972.theorem_blp_nonempty`: **Theorem 4.6** (`(1)` & `(2)`).
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Matrix

/-! ### Brascamp–Lieb polytopes, orthogonal complements, and equation `(4.8)` -/

section BLPolytopeDefs

/-- The Brascamp–Lieb polytope `BLP(B)` associated with `B_k : ℝ^{r_k × n}` (`main.tex:1122-1123`):
all nonnegative `u ∈ ℝ^m_{≥ 0}` satisfying the BCCT conditions of Theorem 4.3. -/
@[expose]
def BLPolytope {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) : Set (Fin m → ℝ) :=
  {u | (∀ k, 0 ≤ u k) ∧
    (n : ℝ) = ∑ k : Fin m, (r k : ℝ) * u k ∧
    ∀ V : Submodule ℝ (Fin n → ℝ),
      (Module.finrank ℝ V : ℝ) ≤
        ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ)}

/-- The `ε`-relaxed Brascamp–Lieb polytope `BLP_ε(B)` (`main.tex:1158-1161`). -/
@[expose]
def BLPolytopeEps {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) (ε : ℝ) : Set (Fin m → ℝ) :=
  {u | (∀ k, 0 ≤ u k) ∧
    (n : ℝ) - ε ≤ ∑ k : Fin m, (r k : ℝ) * u k ∧
    ∑ k : Fin m, (r k : ℝ) * u k ≤ (n : ℝ) ∧
    ∀ V : Submodule ℝ (Fin n → ℝ),
      (Module.finrank ℝ V : ℝ) - ε ≤
        ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ)}

/-- At `ε = 0`, `BLP_0(B) = BLP(B)`. -/
theorem BLPolytopeEps_zero {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) :
    BLPolytopeEps B 0 = BLPolytope B := by
  ext u
  simp only [BLPolytopeEps, BLPolytope, Set.mem_ofPred_eq, sub_zero]
  constructor
  · rintro ⟨hu0, hge, hle, hV⟩
    exact ⟨hu0, le_antisymm hge hle, hV⟩
  · rintro ⟨hu0, heq, hV⟩
    exact ⟨hu0, le_of_eq heq, le_of_eq heq.symm, hV⟩

/-- Direct bridge to **Theorem 4.3** (`thm:BCCT`): for full-row-rank `B_k`, `u ∈ BLP(B)` if and
only if `u ≥ 0` and the Brascamp–Lieb constant `brascampLiebConst (B ·).mulVecLin u` is finite. -/
theorem mem_BLPolytope_iff_brascampLiebConst_lt_top {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ}
    (hsurj : ∀ k, Function.Surjective (B k).mulVecLin) (u : Fin m → ℝ) :
    u ∈ BLPolytope B ↔
      (∀ k, 0 ≤ u k) ∧ brascampLiebConst (fun k => (B k).mulVecLin) u < ⊤ := by
  constructor
  · rintro ⟨hu0, hscale, hV⟩
    exact ⟨hu0, (theorem_bcct (fun k => (B k).mulVecLin) u hu0 hsurj).mpr ⟨hscale, hV⟩⟩
  · rintro ⟨hu0, hfin⟩
    obtain ⟨hscale, hV⟩ := (theorem_bcct (fun k => (B k).mulVecLin) u hu0 hsurj).mp hfin
    exact ⟨hu0, hscale, hV⟩

/-- The row-space subspace `S_k := image B_kᵀ ⊆ ℝ^n` (`main.tex:1138`). -/
@[expose]
def blSubspace {n r : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range Bᵀ.mulVecLin

/-- `blSubspace B` coincides with the column span of `Bᵀ`. -/
theorem blSubspace_eq_span_cols {n r : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) :
    blSubspace B = Submodule.span ℝ (Set.range fun h : Fin r => fun i : Fin n => Bᵀ i h) := by
  ext x
  simp only [blSubspace, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, rfl⟩
    have hy : Bᵀ *ᵥ y = ∑ h : Fin r, y h • (fun i : Fin n => Bᵀ i h) := by
      funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hy]
    exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)
  · intro hx
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨fun h => c h, funext fun i => ?_⟩
    simp [Matrix.mulVec, dotProduct, Finsupp.sum_fintype, mul_comm]

/-- Standard dot-product orthogonal complement `V^⊥ = {x ∈ ℝ^n | ∀ v ∈ V, x ⬝ᵥ v = 0}`
(`main.tex:1141-1142`). -/
@[expose]
def dotOrth {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ v ∈ V, x ⬝ᵥ v = 0}
  add_mem' {x y} hx hy v hv := by rw [add_dotProduct, hx v hv, hy v hv, add_zero]
  zero_mem' v _ := zero_dotProduct v
  smul_mem' c x hx v hv := by rw [smul_dotProduct, hx v hv, smul_zero]

private lemma dotOrth_eq_map_orthogonal {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) :
    let e := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
    dotOrth V = (V.map e.symm.toLinearMap)ᗮ.map e.toLinearMap := by
  intro e
  ext x
  simp only [dotOrth, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_map, Submodule.mem_orthogonal]
  constructor
  · intro hx
    refine ⟨e.symm x, fun u hu => ?_, e.apply_symm_apply x⟩
    obtain ⟨v, hv, rfl⟩ := hu
    have hinner : @inner ℝ _ _ (e.symm v) (e.symm x) = x ⬝ᵥ v := by
      simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change @inner ℝ _ _ (e.symm v) (e.symm x) = 0
    rw [hinner]
    exact hx v hv
  · rintro ⟨w, hw, rfl⟩ v hv
    have hinner : @inner ℝ _ _ (e.symm v) w = (e w) ⬝ᵥ v := by
      simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change (e w) ⬝ᵥ v = 0
    rw [← hinner]
    exact hw (e.symm v) ⟨v, hv, rfl⟩

/-- Dimension identity `dim(V^⊥) + dim(V) = n`. -/
theorem finrank_dotOrth_add {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (dotOrth V) + Module.finrank ℝ V = n := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := V.map e.symm.toLinearMap
  have h1 : Module.finrank ℝ U = Module.finrank ℝ V :=
    (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective V).symm.finrank_eq
  have h2 : Module.finrank ℝ (dotOrth V) = Module.finrank ℝ (Uᗮ) := by
    rw [dotOrth_eq_map_orthogonal V]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective Uᗮ).symm.finrank_eq
  have h3 := Submodule.finrank_add_finrank_orthogonal U
  rw [finrank_euclideanSpace_fin] at h3
  omega

/-- Involution `(V^⊥)^⊥ = V`. -/
theorem dotOrth_dotOrth {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) :
    dotOrth (dotOrth V) = V := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  rw [dotOrth_eq_map_orthogonal (dotOrth V), dotOrth_eq_map_orthogonal V]
  have hcomp : ((V.map e.symm.toLinearMap)ᗮ.map e.toLinearMap).map e.symm.toLinearMap =
      (V.map e.symm.toLinearMap)ᗮ := by
    ext x; simp
  rw [hcomp, Submodule.orthogonal_orthogonal]
  ext x
  simp [e]
  rfl

/-- Surjectivity of `B` implies injectivity of `Bᵀ`. -/
theorem transpose_mulVecLin_injective_of_surjective {n r : ℕ} {B : Matrix (Fin r) (Fin n) ℝ}
    (hB : Function.Surjective B.mulVecLin) : Function.Injective Bᵀ.mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, hx⟩ := hB y
  have hdot : y ⬝ᵥ y = 0 := by
    calc y ⬝ᵥ y = (B *ᵥ x) ⬝ᵥ y := by rw [← hx]; rfl
      _ = x ⬝ᵥ (Bᵀ *ᵥ y) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            dotProduct_comm]
      _ = 0 := by rw [show Bᵀ *ᵥ y = 0 from hy, dotProduct_zero]
  have hsq : ∑ i : Fin r, y i ^ 2 = 0 := by simpa [dotProduct, sq] using hdot
  funext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (y j)).mp hsq i
    (Finset.mem_univ i))

/-- Surjectivity of `B` implies the columns of `Bᵀ` are linearly independent. -/
theorem linearIndependent_transpose_cols_of_surjective {n r : ℕ} {B : Matrix (Fin r) (Fin n) ℝ}
    (hB : Function.Surjective B.mulVecLin) :
    LinearIndependent ℝ (fun h : Fin r => fun i : Fin n => Bᵀ i h) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : Bᵀ.mulVecLin g = 0 := funext fun i => by
    change ∑ h : Fin r, Bᵀ i h * g h = 0
    simpa [mul_comm] using congrFun hg i
  have hg0 : g = 0 := transpose_mulVecLin_injective_of_surjective hB (by rwa [map_zero])
  exact fun h => congrFun hg0 h

/-- Surjectivity of `B` implies `dim (blSubspace B) = r`. -/
theorem finrank_blSubspace {n r : ℕ} {B : Matrix (Fin r) (Fin n) ℝ}
    (hB : Function.Surjective B.mulVecLin) :
    Module.finrank ℝ (blSubspace B) = r := by
  rw [blSubspace_eq_span_cols,
    finrank_span_eq_card (linearIndependent_transpose_cols_of_surjective hB), Fintype.card_fin]

/-- Dimension formula `dim(B V) + dim(S ∩ V^⊥) = r` for full-row-rank `B` (`main.tex:1143-1145`). -/
theorem finrank_map_add_finrank_inf_dotOrth {n r : ℕ} {B : Matrix (Fin r) (Fin n) ℝ}
    (hB : Function.Surjective B.mulVecLin) (V : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (V.map B.mulVecLin) +
      Module.finrank ℝ (blSubspace B ⊓ dotOrth V : Submodule ℝ (Fin n → ℝ)) = r := by
  have hinj := transpose_mulVecLin_injective_of_surjective hB
  have hmap_eq : (dotOrth (V.map B.mulVecLin)).map Bᵀ.mulVecLin = blSubspace B ⊓ dotOrth V := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, blSubspace, LinearMap.mem_range, dotOrth,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, rfl⟩, fun v hv => ?_⟩
      have h1 : (Bᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (B *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [Matrix.mulVecLin_apply, h1]
      exact hu (B.mulVecLin v) ⟨v, hv, rfl⟩
    · rintro ⟨⟨u, rfl⟩, hux⟩
      refine ⟨u, ?_, rfl⟩
      rintro _ ⟨v, hv, rfl⟩
      have h1 : u ⬝ᵥ (B *ᵥ v) = (Bᵀ *ᵥ u) ⬝ᵥ v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [Matrix.mulVecLin_apply, h1]
      exact hux v hv
  have hfr_eq : Module.finrank ℝ (blSubspace B ⊓ dotOrth V : Submodule ℝ (Fin n → ℝ)) =
      Module.finrank ℝ (dotOrth (V.map B.mulVecLin)) := by
    rw [← hmap_eq]
    exact (Submodule.equivMapOfInjective Bᵀ.mulVecLin hinj _).symm.finrank_eq
  rw [hfr_eq, add_comm]
  exact finrank_dotOrth_add (V.map B.mulVecLin)

/-- **Equation `(4.8)`** (`eqn:VXrelation`, `main.tex:1146-1149`): links the Brascamp–Lieb
subspace condition for `V` to the fractional subspace packing condition for `X = V^⊥`. -/
theorem bl_subspace_relation {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ)
    (hsurj : ∀ k, Function.Surjective (B k).mulVecLin)
    (u : Fin m → ℝ) (V : Submodule ℝ (Fin n → ℝ)) :
    (∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ)) -
      (Module.finrank ℝ V : ℝ) =
    -(∑ k : Fin m, u k *
        (Module.finrank ℝ (blSubspace (B k) ⊓ dotOrth V : Submodule ℝ (Fin n → ℝ)) : ℝ)) +
      (Module.finrank ℝ (dotOrth V) : ℝ) -
      ((n : ℝ) - ∑ k : Fin m, (r k : ℝ) * u k) := by
  have hV : (Module.finrank ℝ V : ℝ) = (n : ℝ) - (Module.finrank ℝ (dotOrth V) : ℝ) := by
    have h := finrank_dotOrth_add V
    have hR : (Module.finrank ℝ (dotOrth V) : ℝ) + (Module.finrank ℝ V : ℝ) = (n : ℝ) := by
      exact_mod_cast h
    linarith
  have hBk : ∀ k : Fin m,
      u k * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ) =
        (r k : ℝ) * u k -
          u k * (Module.finrank ℝ (blSubspace (B k) ⊓ dotOrth V : Submodule ℝ (Fin n → ℝ)) : ℝ) :=
    fun k => by
      have h := finrank_map_add_finrank_inf_dotOrth (hsurj k) V
      have hR : (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ) +
          (Module.finrank ℝ (blSubspace (B k) ⊓ dotOrth V : Submodule ℝ (Fin n → ℝ)) : ℝ) =
          (r k : ℝ) := by exact_mod_cast h
      calc u k * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ)
          = u k * ((r k : ℝ) -
              (Module.finrank ℝ (blSubspace (B k) ⊓ dotOrth V : Submodule ℝ (Fin n → ℝ)) : ℝ)) := by
            congr 1; linarith
        _ = (r k : ℝ) * u k -
              u k * (Module.finrank ℝ
                (blSubspace (B k) ⊓ dotOrth V : Submodule ℝ (Fin n → ℝ)) : ℝ) := by ring
  simp_rw [hBk, Finset.sum_sub_distrib, hV]
  ring

/-- Every `u ∈ BLP(B)` satisfies `u_k ≤ 1` for every `k` with `r_k ≠ 0` (`main.tex:1169`). -/
theorem le_one_of_mem_BLPolytope {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ}
    (hsurj : ∀ k, Function.Surjective (B k).mulVecLin)
    {u : Fin m → ℝ} (hu : u ∈ BLPolytope B) {k : Fin m} (hr : r k ≠ 0) :
    u k ≤ 1 := by
  obtain ⟨hu0, hscale, hV⟩ := hu
  have hrel := bl_subspace_relation B hsurj u (dotOrth (blSubspace (B k)))
  rw [dotOrth_dotOrth, ← hscale, sub_self, sub_zero] at hrel
  have hge : 0 ≤ (∑ j : Fin m, u j * (Module.finrank ℝ
      ((dotOrth (blSubspace (B k))).map (B j).mulVecLin) : ℝ)) -
      (Module.finrank ℝ (dotOrth (blSubspace (B k))) : ℝ) := sub_nonneg.mpr (hV _)
  have hle : ∑ j : Fin m,
      u j * (Module.finrank ℝ (blSubspace (B j) ⊓ blSubspace (B k) : Submodule ℝ (Fin n → ℝ)) : ℝ) ≤
      (Module.finrank ℝ (blSubspace (B k)) : ℝ) := by linarith
  have hsingle : u k * (Module.finrank ℝ (blSubspace (B k)) : ℝ) ≤
      ∑ j : Fin m,
        u j * (Module.finrank ℝ (blSubspace (B j) ⊓ blSubspace (B k) :
          Submodule ℝ (Fin n → ℝ)) : ℝ) := by
    have h := Finset.single_le_sum
      (f := fun j : Fin m =>
        u j * (Module.finrank ℝ (blSubspace (B j) ⊓ blSubspace (B k) :
          Submodule ℝ (Fin n → ℝ)) : ℝ))
      (fun j _ => mul_nonneg (hu0 j) (Nat.cast_nonneg _)) (Finset.mem_univ k)
    rwa [inf_idem] at h
  have hdim_pos : (0 : ℝ) < (Module.finrank ℝ (blSubspace (B k)) : ℝ) := by
    rw [finrank_blSubspace (hsurj k)]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  nlinarith

/-- Clamping zero-rank coordinates (`r_k = 0 ↦ 0`) preserves membership in `BLP(B)`. -/
private lemma clampZeroRank_mem_BLPolytope {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ}
    {u : Fin m → ℝ} (hu0 : ∀ k, 0 ≤ u k) :
    (fun k => if r k = 0 then (0 : ℝ) else u k) ∈ BLPolytope B ↔ u ∈ BLPolytope B := by
  have hsum_r : ∑ k : Fin m, (r k : ℝ) * (if r k = 0 then (0 : ℝ) else u k) =
      ∑ k : Fin m, (r k : ℝ) * u k :=
    Finset.sum_congr rfl fun k _ => by split_ifs with hk <;> simp [hk]
  have hsum_V : ∀ V : Submodule ℝ (Fin n → ℝ),
      ∑ k : Fin m, (if r k = 0 then (0 : ℝ) else u k) *
        (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ) =
      ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ) := fun V =>
    Finset.sum_congr rfl fun k _ => by
      split_ifs with hk
      · have hdim0 : Module.finrank ℝ (V.map (B k).mulVecLin) = 0 := by
          have hle := Submodule.finrank_le (V.map (B k).mulVecLin)
          rw [Module.finrank_pi, Fintype.card_fin] at hle
          omega
        simp [hdim0]
      · rfl
  simp only [BLPolytope, Set.mem_ofPred_eq, hsum_r, hsum_V]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨hu0, h1, h2⟩,
    fun ⟨_, h1, h2⟩ => ⟨fun k => by
      split_ifs
      · exact le_rfl
      · exact hu0 k, h1, h2⟩⟩

/-- Clamping zero-rank coordinates (`r_k = 0 ↦ 0`) preserves membership in `BLP_ε(B)`. -/
private lemma clampZeroRank_mem_BLPolytopeEps {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {ε : ℝ}
    {u : Fin m → ℝ} (hu0 : ∀ k, 0 ≤ u k) :
    (fun k => if r k = 0 then (0 : ℝ) else u k) ∈ BLPolytopeEps B ε ↔ u ∈ BLPolytopeEps B ε := by
  have hsum_r : ∑ k : Fin m, (r k : ℝ) * (if r k = 0 then (0 : ℝ) else u k) =
      ∑ k : Fin m, (r k : ℝ) * u k :=
    Finset.sum_congr rfl fun k _ => by split_ifs with hk <;> simp [hk]
  have hsum_V : ∀ V : Submodule ℝ (Fin n → ℝ),
      ∑ k : Fin m, (if r k = 0 then (0 : ℝ) else u k) *
        (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ) =
      ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ) := fun V =>
    Finset.sum_congr rfl fun k _ => by
      split_ifs with hk
      · have hdim0 : Module.finrank ℝ (V.map (B k).mulVecLin) = 0 := by
          have hle := Submodule.finrank_le (V.map (B k).mulVecLin)
          rw [Module.finrank_pi, Fintype.card_fin] at hle
          omega
        simp [hdim0]
      · rfl
  simp only [BLPolytopeEps, Set.mem_ofPred_eq, hsum_r, hsum_V]
  exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨hu0, h1, h2, h3⟩,
    fun ⟨_, h1, h2, h3⟩ => ⟨fun k => by
      split_ifs
      · exact le_rfl
      · exact hu0 k, h1, h2, h3⟩⟩

/-- **Lemma 4.4** (`lem:BLP_epsilon`, `main.tex:1164-1166`, strengthened to arbitrary `ε : ℝ` and
`u ≥ 0`): if `τ*_{r, u} ≥ n - ε` (for the subspaces `S_k = image B_kᵀ`), then `BLP_ε(B) ∩ [0, u]`
is nonempty. -/
theorem lemma_blp_epsilon {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ)
    (hsurj : ∀ k, Function.Surjective (B k).mulVecLin)
    {ε : ℝ} {u : Fin m → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (htau : (n : ℝ) - ε ≤ tauStar (fun k => blSubspace (B k)) (fun k => (r k : ℝ)) u) :
    ∃ x ∈ BLPolytopeEps B ε, ∀ k, 0 ≤ x k ∧ x k ≤ u k := by
  let S : Fin m → Submodule ℝ (Fin n → ℝ) := fun k => blSubspace (B k)
  obtain ⟨x, hx_feas, hx_val⟩ := (tauStar_isGreatest_primal S (fun k => (r k : ℝ)) u hu0).1
  refine ⟨x, ⟨fun k => (hx_feas.2 k).1, ?_, ?_, ?_⟩, hx_feas.2⟩
  · have hobj : ∑ k : Fin m, (r k : ℝ) * x k = tauStar S (fun k => (r k : ℝ)) u := hx_val
    linarith
  · have htop := hx_feas.1 ⊤
    simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at htop
    have hcomm : ∑ k : Fin m, (r k : ℝ) * x k =
        ∑ k : Fin m, x k * (Module.finrank ℝ (S k ⊓ ⊤ : Submodule ℝ (Fin n → ℝ)) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by
        rw [inf_top_eq, show S k = blSubspace (B k) from rfl, finrank_blSubspace (hsurj k),
          mul_comm]
    linarith
  · intro V
    have hrel := bl_subspace_relation B hsurj x V
    have hX := hx_feas.1 (dotOrth V)
    have hobj : ∑ k : Fin m, (r k : ℝ) * x k = tauStar S (fun k => (r k : ℝ)) u := hx_val
    linarith

/-- Upper bound `τ*_{r, u} ≤ n` for the Brascamp–Lieb subspaces `S_k = image B_kᵀ`. -/
theorem tauStar_blSubspace_le_n {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ)
    (hsurj : ∀ k, Function.Surjective (B k).mulVecLin)
    {u : Fin m → ℝ} (hu0 : ∀ k, 0 ≤ u k) :
    tauStar (fun k => blSubspace (B k)) (fun k => (r k : ℝ)) u ≤ (n : ℝ) := by
  let S : Fin m → Submodule ℝ (Fin n → ℝ) := fun k => blSubspace (B k)
  obtain ⟨x, hx_feas, hx_val⟩ := (tauStar_isGreatest_primal S (fun k => (r k : ℝ)) u hu0).1
  have htop := hx_feas.1 ⊤
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at htop
  have hcomm : ∑ k : Fin m, (r k : ℝ) * x k =
      ∑ k : Fin m, x k * (Module.finrank ℝ (S k ⊓ ⊤ : Submodule ℝ (Fin n → ℝ)) : ℝ) :=
    Finset.sum_congr rfl fun k _ => by
      rw [inf_top_eq, show S k = blSubspace (B k) from rfl, finrank_blSubspace (hsurj k),
        mul_comm]
  have hobj : ∑ k : Fin m, (r k : ℝ) * x k = tauStar S (fun k => (r k : ℝ)) u := hx_val
  linarith

/-- Characterization of nonemptiness of `BLP(B)`: `BLP(B).Nonempty ↔ τ*_{r, 1} = n`. -/
theorem BLPolytope_nonempty_iff_tauStar_eq {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ)
    (hsurj : ∀ k, Function.Surjective (B k).mulVecLin) :
    (BLPolytope B).Nonempty ↔
      tauStar (fun k => blSubspace (B k)) (fun k => (r k : ℝ)) (fun _ => 1) = (n : ℝ) := by
  let S : Fin m → Submodule ℝ (Fin n → ℝ) := fun k => blSubspace (B k)
  constructor
  · rintro ⟨u, hu⟩
    let u' : Fin m → ℝ := fun k => if r k = 0 then 0 else u k
    have hu' : u' ∈ BLPolytope B := (clampZeroRank_mem_BLPolytope hu.1).mpr hu
    have hu'1 : ∀ k, u' k ≤ 1 := fun k => by
      dsimp only [u']
      split_ifs with hk
      · exact zero_le_one
      · exact le_one_of_mem_BLPolytope hsurj hu hk
    have hfeas : IsPrimalFeasible S (fun _ => 1) u' := by
      refine ⟨fun X => ?_, fun k => ⟨hu'.1 k, hu'1 k⟩⟩
      have hrel := bl_subspace_relation B hsurj u' (dotOrth X)
      rw [dotOrth_dotOrth, ← hu'.2.1, sub_self, sub_zero] at hrel
      have hge := hu'.2.2 (dotOrth X)
      linarith
    have hge : (n : ℝ) ≤ tauStar S (fun k => (r k : ℝ)) (fun _ => 1) := by
      have h1 := primalObj_le_tauStar (S := S) (c := fun k => (r k : ℝ)) (u := fun _ => 1)
        (fun _ => zero_le_one) hfeas
      rw [primalObj_eq_sum] at h1
      linarith [hu'.2.1]
    exact le_antisymm (tauStar_blSubspace_le_n B hsurj fun _ => zero_le_one) hge
  · intro htau
    obtain ⟨x, hx, _⟩ := lemma_blp_epsilon B hsurj (fun _ => zero_le_one) (ε := 0) (by linarith)
    rw [BLPolytopeEps_zero] at hx
    exact ⟨x, hx⟩

end BLPolytopeDefs

/-! ### Theorems 4.5 and 4.6: Real-RAM approximate membership and nonemptiness algorithms -/

section BLAlgorithms

/-- Local classical decidable equality on `ℝ` for evaluating real-RAM programs. -/
noncomputable local instance instDecidableEqReal : DecidableEq ℝ := Classical.decEq ℝ

private lemma subgradIters_blp_mul_le {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) {ε : ℚ}
    (hε : 0 < ε) (htriv : ε < (n : ℚ)) :
    ((3 * m + subgradIters n m (n : ℚ) ε * (47 * m * n ^ 3) : ℕ) : ℝ) ≤
      28000 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by
  set N := subgradIters n m (n : ℚ) ε
  have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
  have hn_gt_ε : (ε : ℝ) < (n : ℝ) := by exact_mod_cast htriv
  have hne_ge1 : (1 : ℝ) ≤ (n : ℝ) * (ε : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hεR]; exact hn_gt_ε.le
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hceil_lt : (Nat.ceil ((12 * ((m + 1 : ℕ) : ℚ) * (n : ℚ) * (n : ℚ) / ε) ^ 2) : ℝ) <
      (12 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) / (ε : ℝ)) ^ 2 + 1 := by
    have h1 := Nat.ceil_lt_add_one
      (a := (12 * ((m + 1 : ℕ) : ℚ) * (n : ℚ) * (n : ℚ) / ε) ^ 2) (by positivity)
    have h2 : (Nat.ceil ((12 * ((m + 1 : ℕ) : ℚ) * (n : ℚ) * (n : ℚ) / ε) ^ 2) : ℝ) <
        (((12 * ((m + 1 : ℕ) : ℚ) * (n : ℚ) * (n : ℚ) / ε) ^ 2 + 1 : ℚ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    simpa using h2
  have hm2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
  have hsq_le : (12 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) / (ε : ℝ)) ^ 2 ≤
      576 * (n : ℝ) ^ 4 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by
    rw [div_eq_mul_inv]
    have h1 : 12 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) * (ε : ℝ)⁻¹ ≤
        24 * (m : ℝ) * (n : ℝ) ^ 2 * (ε : ℝ)⁻¹ := by
      have hnn : 0 ≤ (n : ℝ) * (n : ℝ) * (ε : ℝ)⁻¹ := by positivity
      have hsq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := by ring
      nlinarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have hbase_ge : (1 : ℝ) ≤ (n : ℝ) ^ 4 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) * (ε : ℝ)⁻¹) ^ 2 := by nlinarith
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1r
    have hm2' : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1r
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 := by nlinarith
    have h3 : ((n : ℝ) * (ε : ℝ)⁻¹) ^ 2 * ((n : ℝ) ^ 2 * (m : ℝ) ^ 2) =
        (n : ℝ) ^ 4 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by ring
    nlinarith
  have hN_le : (N : ℝ) ≤ 577 * (n : ℝ) ^ 4 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by
    have hN_real : (N : ℝ) ≤
        max 1 ((12 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) / (ε : ℝ)) ^ 2 + 1) := by
      rw [show N = subgradIters n m (n : ℚ) ε from rfl, subgradIters_eq_max,
        Nat.cast_max, Nat.cast_one]
      exact max_le_max_left 1 hceil_lt.le
    have hmax : max (1 : ℝ) ((12 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) / (ε : ℝ)) ^ 2 + 1) ≤
        577 * (n : ℝ) ^ 4 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 :=
      max_le (by linarith) (by linarith [hsq_le, hbase_ge])
    exact hN_real.trans hmax
  have hmul : (N : ℝ) * (47 * (m : ℝ) * (n : ℝ) ^ 3) ≤
      27119 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hN_le
      (by positivity : (0 : ℝ) ≤ 47 * (m : ℝ) * (n : ℝ) ^ 3)
    have h2 : 577 * (n : ℝ) ^ 4 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 * (47 * (m : ℝ) * (n : ℝ) ^ 3) =
        27119 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by ring
    rw [h2] at h1
    exact h1
  have h3m : 3 * (m : ℝ) ≤ 3 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 7 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by
      have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1r
      have hprod : (n : ℝ) ^ 3 * ((n : ℝ) ^ 4 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2) =
          (n : ℝ) ^ 7 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by ring
      nlinarith
    have h2 : 3 * (m : ℝ) * 1 ≤ 3 * (m : ℝ) * ((n : ℝ) ^ 7 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show 3 * (m : ℝ) * ((n : ℝ) ^ 7 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2) =
      3 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 by ring]
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by positivity
  push_cast
  linarith

private lemma incBusemann_totalOps_le {n m : ℕ} {r : Fin m → ℕ} (hr : ∀ k, r k ≤ n)
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ)
    (u : Fin m → ℚ) {ε : ℚ} (hε : 0 < ε) (htriv : ε < (n : ℚ)) :
    (totalOps (incrementalBusemannProg (fun k => (B k)ᵀ) (fun k => (r k : ℚ)) u (n : ℚ)
      (subgradIters n m (n : ℚ) ε)) : ℝ) ≤
      28000 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by
  set N := subgradIters n m (n : ℚ) ε
  rw [totalOps_eq_fieldOps_add_ratOps]
  have hf := fieldOps_incrementalBusemannProg_le hr (fun k => (B k)ᵀ) (fun k => (r k : ℚ)) u
    (n : ℚ) N
  have hrOp := ratOps_incrementalBusemannProg_le (fun k => (B k)ᵀ) (fun k => (r k : ℚ)) u (n : ℚ) N
  have hclog : Nat.clog 2 n ≤ n := nat_clog_two_le n
  have hper : 28 * m * n ^ 3 + (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) ≤
      47 * m * n ^ 3 := by
    have h1 : n * Nat.clog 2 n ≤ n * n := Nat.mul_le_mul_left n hclog
    have h2 : n * n ≤ n ^ 3 := by nlinarith
    have h3 : n ≤ n ^ 3 := by nlinarith
    have h4 : 1 ≤ m * n ^ 3 := by nlinarith
    have h5 : m * (n * Nat.clog 2 n + 4 * n + 7) ≤ m * (12 * n ^ 3) :=
      Nat.mul_le_mul_left m (by nlinarith)
    have h6 : 3 * n + 4 ≤ 7 * m * n ^ 3 := by nlinarith
    nlinarith
  have htot_nat : fieldOps (incrementalBusemannProg (fun k => (B k)ᵀ) (fun k => (r k : ℚ)) u
        (n : ℚ) N) +
      ratOps (incrementalBusemannProg (fun k => (B k)ᵀ) (fun k => (r k : ℚ)) u (n : ℚ) N) ≤
      3 * m + N * (47 * m * n ^ 3) := by
    have hmul : N * (28 * m * n ^ 3) +
        N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) ≤ N * (47 * m * n ^ 3) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left N hper
    omega
  exact (Nat.cast_le.mpr htot_nat).trans (subgradIters_blp_mul_le hn1 hm1 hε htriv)

/-- Auxiliary algebraic RAM subroutine computing `∑ k, (r k : ℚ) * u k` and checking
`∀ k, r k ≠ 0 → u k ≤ 1` in at most `3 * m` rational operations. -/
private noncomputable def checkNecessaryBLProg {m : ℕ} (r : Fin m → ℕ) (u : Fin m → ℚ) :
    AlgRAM ℝ (ℚ × Bool) :=
  foldlRAM (fun st k => do
    let prod ← doMulQ (r k : ℚ) (u k)
    let acc ← doAddQ st.1 prod
    if r k = 0 then
      pure (acc, st.2)
    else do
      let ok ← doLeQ (u k) 1
      pure (acc, st.2 && ok)) (0, true) (List.finRange m)

private lemma evalRAM_checkNecessaryBLProg {m : ℕ} (r : Fin m → ℕ) (u : Fin m → ℚ) :
    let res := evalRAM (checkNecessaryBLProg r u)
    res.1 = ∑ k : Fin m, (r k : ℚ) * u k ∧
    (res.2 = true ↔ ∀ k : Fin m, r k ≠ 0 → u k ≤ 1) := by
  let step : (ℚ × Bool) → Fin m → (ℚ × Bool) := fun st k =>
    (st.1 + (r k : ℚ) * u k, if r k = 0 then st.2 else st.2 && decide (u k ≤ 1))
  have hstep : ∀ st k, evalRAM (do
      let prod ← doMulQ (K := ℝ) (r k : ℚ) (u k)
      let acc ← doAddQ st.1 prod
      if r k = 0 then pure (acc, st.2)
      else do
        let ok ← doLeQ (u k) 1
        pure (acc, st.2 && ok)) = step st k := fun st k => by
    simp only [evalRAM_bind, evalRAM_doMulQ, evalRAM_doAddQ, step]
    split_ifs <;> simp
  have hfold : ∀ (l : List (Fin m)) (init : ℚ × Bool),
      let res := l.foldl step init
      res.1 = init.1 + (l.map fun k => (r k : ℚ) * u k).sum ∧
      (res.2 = true ↔ init.2 = true ∧ ∀ k ∈ l, r k ≠ 0 → u k ≤ 1) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons k ks ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h := ih (step init k)
      refine ⟨by rw [h.1]; dsimp only [step]; ring, ?_⟩
      rw [h.2]
      dsimp only [step]
      by_cases hrk : r k = 0
      · simp only [hrk, ↓reduceIte]
        constructor
        · rintro ⟨h2, hks⟩
          refine ⟨h2, fun j hj hrj => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact (hrj hrk).elim
          · exact hks j hj' hrj
        · rintro ⟨h2, hall⟩
          exact ⟨h2, fun j hj => hall j (List.mem_cons_of_mem k hj)⟩
      · simp only [hrk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_iff]
        constructor
        · rintro ⟨⟨h2, hk⟩, hks⟩
          refine ⟨h2, fun j hj hrj => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact hk
          · exact hks j hj' hrj
        · rintro ⟨h2, hall⟩
          exact ⟨⟨h2, hall k List.mem_cons_self hrk⟩,
            fun j hj => hall j (List.mem_cons_of_mem k hj)⟩
  have hres : evalRAM (checkNecessaryBLProg r u) = (List.finRange m).foldl step (0, true) := by
    unfold checkNecessaryBLProg
    rw [evalRAM_foldlRAM]
    simp_rw [hstep]
  have h := hfold (List.finRange m) (0, true)
  rw [hres]
  refine ⟨?_, ?_⟩
  · have hsum : ((List.finRange m).map fun k => (r k : ℚ) * u k).sum =
        ∑ k : Fin m, (r k : ℚ) * u k := by
      rw [← Fin.sum_univ_def]
    simpa [hsum] using h.1
  · simpa using h.2

private lemma fieldOps_checkNecessaryBLProg {m : ℕ} (r : Fin m → ℕ) (u : Fin m → ℚ) :
    fieldOps (checkNecessaryBLProg r u) = 0 := by
  have h := fieldOps_foldlRAM_le (K := ℝ) (B := 0)
    (fun st k => do
      let prod ← doMulQ (r k : ℚ) (u k)
      let acc ← doAddQ st.1 prod
      if r k = 0 then pure (acc, st.2)
      else do
        let ok ← doLeQ (u k) 1
        pure (acc, st.2 && ok))
    (fun st k => by
      simp only [fieldOps_bind, fieldOps_doMulQ, fieldOps_doAddQ, zero_add]
      split_ifs <;> simp)
    (0, true) (List.finRange m)
  simp only [mul_zero, Nat.le_zero] at h
  exact h

private lemma ratOps_checkNecessaryBLProg_le {m : ℕ} (r : Fin m → ℕ) (u : Fin m → ℚ) :
    ratOps (checkNecessaryBLProg r u) ≤ 3 * m := by
  have h := ratOps_foldlRAM_le (K := ℝ) (B := 3)
    (fun st k => do
      let prod ← doMulQ (r k : ℚ) (u k)
      let acc ← doAddQ st.1 prod
      if r k = 0 then pure (acc, st.2)
      else do
        let ok ← doLeQ (u k) 1
        pure (acc, st.2 && ok))
    (fun st k => by
      simp only [ratOps_bind, ratOps_doMulQ, ratOps_doAddQ]
      split_ifs <;> simp)
    (0, true) (List.finRange m)
  simpa [checkNecessaryBLProg, mul_comm] using h

/-- **Approximate membership algorithm for the BL-polytope** (**Theorem 4.5**,
`main.tex:1169-1185`): checks the necessary conditions `∑ r_k u_k = n` and `u_k ≤ 1`
(for `r_k ≠ 0`), then runs the incremental Busemann subgradient method with accuracy `ε` on
`S_k = image B_kᵀ`. -/
noncomputable def blpApproxMemProg {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) (u : Fin m → ℚ) (ε : ℚ) :
    AlgRAM ℝ Bool := do
  let chk ← checkNecessaryBLProg r u
  let le1 ← doLeQ chk.1 (n : ℚ)
  let le2 ← doLeQ (n : ℚ) chk.1
  if !(chk.2 && le1 && le2) then
    pure false
  else do
    let triv ← doLeQ (n : ℚ) ε
    if triv then
      pure true
    else do
      let u' : Fin m → ℚ := fun k => if r k = 0 then 0 else u k
      let N := subgradIters n m (n : ℚ) ε
      let res ← incrementalBusemannProg (fun k => (B k)ᵀ) (fun k => (r k : ℚ)) u' (n : ℚ) N
      doLeQ (n : ℚ) res.2

/-- **Theorem 4.5** (`main.tex:1180-1185`):
for full-row-rank `B_k ∈ ℝ^{r_k × n}`, `u ∈ ℚ^m_{≥ 0}`, and `ε > 0`, `blpApproxMemProg B u ε`
decides in `O(n⁷ m³ ε⁻²)` algebraic RAM operations whether `u ∈ BLP_ε(B)` (output `true`) or
`u ∉ BLP(B)` (output `false`). -/
theorem theorem_blp_approx_mem {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ)
    (hsurj : ∀ k, Function.Surjective (B k).mulVecLin)
    (u : Fin m → ℚ) (hu0 : ∀ k, 0 ≤ u k) {ε : ℚ} (hε : 0 < ε) :
    let uR : Fin m → ℝ := fun k => (u k : ℝ)
    (evalRAM (blpApproxMemProg B u ε) = true → uR ∈ BLPolytopeEps B (ε : ℝ)) ∧
    (evalRAM (blpApproxMemProg B u ε) = false → uR ∉ BLPolytope B) ∧
    (1 ≤ n → 1 ≤ m →
      (totalOps (blpApproxMemProg B u ε) : ℝ) ≤
        28000 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 + 3 * (m : ℝ) + 4) ∧
    (1 ≤ n → 1 ≤ m → ε ≤ (n : ℚ) →
      (totalOps (blpApproxMemProg B u ε) : ℝ) ≤
        28010 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2) := by
  dsimp only
  set uR : Fin m → ℝ := fun k => (u k : ℝ)
  have huR0 : ∀ k, 0 ≤ uR k := fun k => Rat.cast_nonneg.mpr (hu0 k)
  have hS_li : ∀ k, LinearIndependent ℝ (fun h : Fin (r k) => fun i : Fin n => (B k)ᵀ i h) :=
    fun k => linearIndependent_transpose_cols_of_surjective (hsurj k)
  have hr_le : ∀ k, r k ≤ n := fun k => by
    have hcard := (hS_li k).fintype_card_le_finrank
    simpa [Fintype.card_fin, Module.finrank_pi] using hcard
  have hS_eq : (fun k => Submodule.span ℝ (Set.range fun h : Fin (r k) =>
      fun i : Fin n => (B k)ᵀ i h)) = fun k => blSubspace (B k) :=
    funext fun k => (blSubspace_eq_span_cols (B k)).symm
  obtain ⟨hchk1, hchk2⟩ := evalRAM_checkNecessaryBLProg r u
  have hnec_iff : ((evalRAM (checkNecessaryBLProg r u)).2 &&
      decide ((evalRAM (checkNecessaryBLProg r u)).1 ≤ (n : ℚ)) &&
      decide ((n : ℚ) ≤ (evalRAM (checkNecessaryBLProg r u)).1)) = true ↔
      (∀ k, r k ≠ 0 → u k ≤ 1) ∧ ∑ k : Fin m, (r k : ℚ) * u k = (n : ℚ) := by
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      hchk1, hchk2, and_assoc, ← le_antisymm_iff]
  have hcond_ops : (totalOps (blpApproxMemProg B u ε) : ℝ) ≤
      28000 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 + 3 * (m : ℝ) + 4 →
      1 ≤ n → 1 ≤ m → ε ≤ (n : ℚ) →
      (totalOps (blpApproxMemProg B u ε) : ℝ) ≤
        28010 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by
    intro hle hn1 hm1 hεn
    have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
    have hne : (1 : ℝ) ≤ (n : ℝ) * (ε : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hεR]; exact_mod_cast hεn
    have hbase : (1 : ℝ) ≤ (n : ℝ) ^ 7 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) * (ε : ℝ)⁻¹) ^ 2 := by nlinarith
      have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hn1r
      have hm2' : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1r
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 5 * (m : ℝ) ^ 2 := by nlinarith
      have h3 : ((n : ℝ) * (ε : ℝ)⁻¹) ^ 2 * ((n : ℝ) ^ 5 * (m : ℝ) ^ 2) =
          (n : ℝ) ^ 7 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by ring
      nlinarith
    have h3m : 3 * (m : ℝ) + 4 ≤ 10 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by
      have h1 : (m : ℝ) ≤ (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hbase (by positivity : (0 : ℝ) ≤ (m : ℝ))
        linarith [show (m : ℝ) * ((n : ℝ) ^ 7 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2) =
          (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 by ring]
      linarith
    linarith
  have hmain_ops : 1 ≤ n → 1 ≤ m →
      (totalOps (blpApproxMemProg B u ε) : ℝ) ≤
        28000 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 + 3 * (m : ℝ) + 4 := by
    intro hn1 hm1
    rw [totalOps_eq_fieldOps_add_ratOps]
    unfold blpApproxMemProg
    simp only [fieldOps_bind, ratOps_bind, fieldOps_checkNecessaryBLProg, fieldOps_doLeQ,
      ratOps_doLeQ, evalRAM_doLeQ, zero_add]
    have hrc := ratOps_checkNecessaryBLProg_le r u
    split_ifs with hfail
    · simp only [fieldOps_pure, ratOps_pure, zero_add, add_zero]
      have hnat : ratOps (checkNecessaryBLProg r u) + (1 + 1) ≤ 3 * m + 4 := by omega
      have hcast : ((ratOps (checkNecessaryBLProg r u) + (1 + 1) : ℕ) : ℝ) ≤ 3 * (m : ℝ) + 4 := by
        exact_mod_cast hnat
      have hnn : (0 : ℝ) ≤ 28000 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by positivity
      linarith
    · simp only [fieldOps_bind, ratOps_bind, fieldOps_doLeQ, ratOps_doLeQ, evalRAM_doLeQ, zero_add]
      split_ifs with htriv
      · simp only [fieldOps_pure, ratOps_pure, zero_add, add_zero]
        have hnat : ratOps (checkNecessaryBLProg r u) + (1 + (1 + 1)) ≤ 3 * m + 4 := by omega
        have hcast : ((ratOps (checkNecessaryBLProg r u) + (1 + (1 + 1)) : ℕ) : ℝ) ≤
            3 * (m : ℝ) + 4 := by exact_mod_cast hnat
        have hnn : (0 : ℝ) ≤ 28000 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by positivity
        linarith
      · simp only [fieldOps_bind, ratOps_bind, fieldOps_doLeQ, ratOps_doLeQ, add_zero]
        have hlt : ε < (n : ℚ) := by
          have : ¬ (n : ℚ) ≤ ε := by simpa using htriv
          linarith
        set u' : Fin m → ℚ := fun k => if r k = 0 then 0 else u k
        have hinc := incBusemann_totalOps_le hr_le hn1 hm1 B u' hε hlt
        rw [totalOps_eq_fieldOps_add_ratOps] at hinc
        push_cast at hinc ⊢
        have hrcR : (ratOps (checkNecessaryBLProg r u) : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hrc
        linarith
  refine ⟨?_, ?_, hmain_ops, fun hn1 hm1 hεn => hcond_ops (hmain_ops hn1 hm1) hn1 hm1 hεn⟩
  · intro htrue
    unfold blpApproxMemProg at htrue
    simp only [evalRAM_bind, evalRAM_doLeQ] at htrue
    by_cases hcond : ((evalRAM (checkNecessaryBLProg r u)).2 &&
        decide ((evalRAM (checkNecessaryBLProg r u)).1 ≤ (n : ℚ)) &&
        decide ((n : ℚ) ≤ (evalRAM (checkNecessaryBLProg r u)).1)) = true
    · obtain ⟨hu1_nz, hsum_eq⟩ := hnec_iff.mp hcond
      have hsumR : ∑ k : Fin m, (r k : ℝ) * uR k = (n : ℝ) := by
        have h : ((∑ k : Fin m, (r k : ℚ) * u k : ℚ) : ℝ) = ((n : ℚ) : ℝ) :=
          congrArg Rat.cast hsum_eq
        simpa [uR] using h
      simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalRAM_bind,
        evalRAM_doLeQ] at htrue
      by_cases htriv : (n : ℚ) ≤ ε
      · refine ⟨huR0, ?_, le_of_eq hsumR, fun V => ?_⟩
        · have hεge : (n : ℝ) ≤ (ε : ℝ) := by exact_mod_cast htriv
          linarith
        · have hVle : (Module.finrank ℝ V : ℝ) ≤ (n : ℝ) := by
            have h := Submodule.finrank_le V
            rw [Module.finrank_pi, Fintype.card_fin] at h
            exact_mod_cast h
          have hεge : (n : ℝ) ≤ (ε : ℝ) := by exact_mod_cast htriv
          have hrhs_nn : 0 ≤ ∑ k : Fin m,
              uR k * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ) :=
            Finset.sum_nonneg fun k _ => mul_nonneg (huR0 k) (Nat.cast_nonneg _)
          linarith
      · simp only [htriv, decide_false, Bool.false_eq_true, ↓reduceIte, evalRAM_bind,
          evalRAM_doLeQ, decide_eq_true_eq] at htrue
        let u' : Fin m → ℚ := fun k => if r k = 0 then 0 else u k
        have hu'0 : ∀ k, 0 ≤ u' k := fun k => by
          dsimp only [u']
          split_ifs
          · exact le_rfl
          · exact hu0 k
        have hu'1 : ∀ k, u' k ≤ 1 := fun k => by
          dsimp only [u']
          split_ifs with hk
          · exact zero_le_one
          · exact hu1_nz k hk
        obtain ⟨hV, hp, _, hval, hacc, _⟩ := theorem_incremental_busemann (fun k => (B k)ᵀ) hS_li
          (fun k => (r k : ℚ)) u' (Nat.cast_nonneg n)
          (fun k => Nat.cast_le.mpr (hr_le k)) hu'0 hu'1 hε
        rw [hS_eq] at hval hacc
        simp only [Rat.cast_natCast] at hval hacc
        have hres_ge : (n : ℝ) ≤ ((evalRAM (incrementalBusemannProg (fun k => (B k)ᵀ)
            (fun k => (r k : ℚ)) u' (n : ℚ) (subgradIters n m (n : ℚ) ε))).2 : ℝ) := by
          exact_mod_cast htrue
        have htau_ge : (n : ℝ) - (ε : ℝ) ≤
            tauStar (fun k => blSubspace (B k)) (fun k => (r k : ℝ)) (fun k => (u' k : ℝ)) := by
          linarith
        obtain ⟨x, hx_eps, hx_le⟩ := lemma_blp_epsilon B hsurj
          (fun k => Rat.cast_nonneg.mpr (hu'0 k)) htau_ge
        -- Since `x ∈ BLP_ε(B)` and `x ≤ u'`, we get `u' ∈ BLP_ε(B)`, hence `u ∈ BLP_ε(B)`.
        have hu'_pt : ∀ k, (u' k : ℝ) = if r k = 0 then (0 : ℝ) else uR k :=
          fun k => by dsimp only [u', uR]; split_ifs <;> simp
        have hu'_eq : (fun k => (u' k : ℝ)) = fun k => if r k = 0 then (0 : ℝ) else uR k :=
          funext hu'_pt
        rw [← clampZeroRank_mem_BLPolytopeEps huR0, ← hu'_eq]
        have hsum_u' : ∑ k : Fin m, (r k : ℝ) * (u' k : ℝ) = (n : ℝ) := by
          simp_rw [hu'_pt]
          have h := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) =>
            (show (r k : ℝ) * (if r k = 0 then (0 : ℝ) else uR k) = (r k : ℝ) * uR k by
              split_ifs with hk <;> simp [hk])
          rw [h, hsumR]
        refine ⟨fun k => Rat.cast_nonneg.mpr (hu'0 k), ?_, le_of_eq hsum_u', fun V => ?_⟩
        · have hεR : (0 : ℝ) ≤ (ε : ℝ) := Rat.cast_nonneg.mpr hε.le
          linarith
        · have h1 := hx_eps.2.2.2 V
          have h2 : ∑ k : Fin m, x k * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ) ≤
              ∑ k : Fin m, (u' k : ℝ) * (Module.finrank ℝ (V.map (B k).mulVecLin) : ℝ) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hx_le k).2 (Nat.cast_nonneg _)
          linarith
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte, evalRAM_pure,
        Bool.false_eq_true] at htrue
  · intro hfalse hu_mem
    unfold blpApproxMemProg at hfalse
    simp only [evalRAM_bind, evalRAM_doLeQ] at hfalse
    have hu1_nz : ∀ k, r k ≠ 0 → u k ≤ 1 := fun k hrk => by
      have h1 : (u k : ℝ) ≤ 1 := le_one_of_mem_BLPolytope hsurj hu_mem hrk
      exact_mod_cast h1
    have hsum_eq : ∑ k : Fin m, (r k : ℚ) * u k = (n : ℚ) := by
      have hR : ((∑ k : Fin m, (r k : ℚ) * u k : ℚ) : ℝ) = ((n : ℚ) : ℝ) := by
        simpa [uR] using hu_mem.2.1.symm
      exact_mod_cast hR
    have hcond := hnec_iff.mpr ⟨hu1_nz, hsum_eq⟩
    simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalRAM_bind,
      evalRAM_doLeQ] at hfalse
    by_cases htriv : (n : ℚ) ≤ ε
    · simp [htriv] at hfalse
    · simp only [htriv, decide_false, Bool.false_eq_true, ↓reduceIte, evalRAM_bind,
        evalRAM_doLeQ, decide_eq_false_iff_not, not_le] at hfalse
      let u' : Fin m → ℚ := fun k => if r k = 0 then 0 else u k
      have hu'0 : ∀ k, 0 ≤ u' k := fun k => by
        dsimp only [u']
        split_ifs
        · exact le_rfl
        · exact hu0 k
      have hu'1 : ∀ k, u' k ≤ 1 := fun k => by
        dsimp only [u']
        split_ifs with hk
        · exact zero_le_one
        · exact hu1_nz k hk
      obtain ⟨hV, hp, hbox, hval, _, _⟩ := theorem_incremental_busemann (fun k => (B k)ᵀ) hS_li
        (fun k => (r k : ℚ)) u' (Nat.cast_nonneg n)
        (fun k => Nat.cast_le.mpr (hr_le k)) hu'0 hu'1 hε
      rw [hS_eq] at hval
      simp only [Rat.cast_natCast] at hval
      have htau_le_res : tauStar (fun k => blSubspace (B k)) (fun k => (r k : ℝ))
          (fun k => (u' k : ℝ)) ≤
          ((evalRAM (incrementalBusemannProg (fun k => (B k)ᵀ) (fun k => (r k : ℚ)) u' (n : ℚ)
            (subgradIters n m (n : ℚ) ε))).2 : ℝ) := by
        rw [hval]
        exact tauStar_le_busemannObj (fun k => Rat.cast_nonneg.mpr (hu'0 k)) fun i => (hbox i).1
      -- Yet `u' ∈ BLP(B)` is primal feasible for capacity `u'` with objective `n`!
      have hu'_eq : (fun k => (u' k : ℝ)) = fun k => if r k = 0 then (0 : ℝ) else uR k :=
        funext fun k => by dsimp only [u', uR]; split_ifs <;> simp
      have hu'_mem : (fun k => (u' k : ℝ)) ∈ BLPolytope B := by
        rw [hu'_eq]; exact (clampZeroRank_mem_BLPolytope huR0).mpr hu_mem
      have hfeas : IsPrimalFeasible (fun k => blSubspace (B k)) (fun k => (u' k : ℝ))
          (fun k => (u' k : ℝ)) := by
        refine ⟨fun X => ?_, fun k => ⟨hu'_mem.1 k, le_rfl⟩⟩
        have hrel := bl_subspace_relation B hsurj (fun k => (u' k : ℝ)) (dotOrth X)
        rw [dotOrth_dotOrth, ← hu'_mem.2.1, sub_self, sub_zero] at hrel
        linarith [hu'_mem.2.2 (dotOrth X)]
      have htau_ge : (n : ℝ) ≤ tauStar (fun k => blSubspace (B k)) (fun k => (r k : ℝ))
          (fun k => (u' k : ℝ)) := by
        have h1 := primalObj_le_tauStar (S := fun k => blSubspace (B k)) (c := fun k => (r k : ℝ))
          (u := fun k => (u' k : ℝ)) (fun k => Rat.cast_nonneg.mpr (hu'0 k)) hfeas
        rw [primalObj_eq_sum] at h1
        linarith [hu'_mem.2.1]
      have hlt : ((evalRAM (incrementalBusemannProg (fun k => (B k)ᵀ) (fun k => (r k : ℚ)) u'
          (n : ℚ) (subgradIters n m (n : ℚ) ε))).2 : ℝ) < (n : ℝ) := by exact_mod_cast hfalse
      linarith

/-- **Approximate nonemptiness algorithm for the BL-polytope** (**Theorem 4.6(1)**,
`main.tex:1196-1199`). -/
noncomputable def blpApproxNonemptyProg {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) (ε : ℚ) : AlgRAM ℝ Bool := do
  let triv ← doLeQ (n : ℚ) ε
  if triv then
    pure true
  else do
    let N := subgradIters n m (n : ℚ) ε
    let res ← incrementalBusemannProg (fun k => (B k)ᵀ) (fun k => (r k : ℚ)) (fun _ => 1) (n : ℚ) N
    doLeQ (n : ℚ) res.2

/-- **Exact nonemptiness algorithm for the BL-polytope** (**Theorem 4.6(2)**,
`main.tex:1200-1202`). -/
noncomputable def blpExactNonemptyProg {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) : AlgRAM ℝ Bool := do
  let q ← exactTauStarProg (fun k => (B k)ᵀ) r n
  doLeQ (n : ℚ) q

/-- **Theorem 4.6** (`main.tex:1193-1203`):
for full-row-rank `B_k ∈ ℝ^{r_k × n}`:
(1) for any `ε > 0`, `blpApproxNonemptyProg B ε` decides in `O(n⁷ m³ ε⁻²)` algebraic RAM
operations whether `BLP_ε(B) ≠ ∅` (output `true`) or `BLP(B) = ∅` (output `false`);
(2) `blpExactNonemptyProg B` decides exact nonemptiness `BLP(B).Nonempty` in
`O(n^{2n+7} m³)` algebraic RAM operations. -/
theorem theorem_blp_nonempty {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ)
    (hsurj : ∀ k, Function.Surjective (B k).mulVecLin) :
    (∀ {ε : ℚ}, 0 < ε →
      (evalRAM (blpApproxNonemptyProg B ε) = true → (BLPolytopeEps B (ε : ℝ)).Nonempty) ∧
      (evalRAM (blpApproxNonemptyProg B ε) = false → BLPolytope B = ∅) ∧
      (1 ≤ n → 1 ≤ m →
        (totalOps (blpApproxNonemptyProg B ε) : ℝ) ≤
          28000 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 + 2)) ∧
    ((evalRAM (blpExactNonemptyProg B) = true ↔ (BLPolytope B).Nonempty) ∧
      (1 ≤ n → 1 ≤ m →
        totalOps (blpExactNonemptyProg B) ≤ 350001 * n ^ (2 * n + 7) * m ^ 3)) := by
  have hS_li : ∀ k, LinearIndependent ℝ (fun h : Fin (r k) => fun i : Fin n => (B k)ᵀ i h) :=
    fun k => linearIndependent_transpose_cols_of_surjective (hsurj k)
  have hr_le : ∀ k, r k ≤ n := fun k => by
    have hcard := (hS_li k).fintype_card_le_finrank
    simpa [Fintype.card_fin, Module.finrank_pi] using hcard
  have hS_eq : (fun k => Submodule.span ℝ (Set.range fun h : Fin (r k) =>
      fun i : Fin n => (B k)ᵀ i h)) = fun k => blSubspace (B k) :=
    funext fun k => (blSubspace_eq_span_cols (B k)).symm
  constructor
  · intro ε hε
    refine ⟨?_, ?_, ?_⟩
    · intro htrue
      unfold blpApproxNonemptyProg at htrue
      simp only [evalRAM_bind, evalRAM_doLeQ] at htrue
      by_cases htriv : (n : ℚ) ≤ ε
      · refine ⟨0, fun _ => le_rfl, ?_, ?_, fun V => ?_⟩
        · have hεge : (n : ℝ) ≤ (ε : ℝ) := by exact_mod_cast htriv
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
          linarith
        · simp
        · have hVle : (Module.finrank ℝ V : ℝ) ≤ (n : ℝ) := by
            have h := Submodule.finrank_le V
            rw [Module.finrank_pi, Fintype.card_fin] at h
            exact_mod_cast h
          have hεge : (n : ℝ) ≤ (ε : ℝ) := by exact_mod_cast htriv
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
          linarith
      · simp only [htriv, decide_false, Bool.false_eq_true, ↓reduceIte, evalRAM_bind,
          evalRAM_doLeQ, decide_eq_true_eq] at htrue
        obtain ⟨hV, hp, _, hval, hacc, _⟩ := theorem_incremental_busemann (fun k => (B k)ᵀ) hS_li
          (fun k => (r k : ℚ)) (fun _ => 1) (Nat.cast_nonneg n)
          (fun k => Nat.cast_le.mpr (hr_le k)) (fun _ => zero_le_one) (fun _ => le_rfl) hε
        rw [hS_eq] at hval hacc
        simp only [Rat.cast_natCast, Rat.cast_one] at hval hacc
        have hres_ge : (n : ℝ) ≤ ((evalRAM (incrementalBusemannProg (fun k => (B k)ᵀ)
            (fun k => (r k : ℚ)) (fun _ => 1) (n : ℚ) (subgradIters n m (n : ℚ) ε))).2 : ℝ) := by
          exact_mod_cast htrue
        obtain ⟨x, hx, _⟩ := lemma_blp_epsilon B hsurj
          (fun _ => zero_le_one) (ε := (ε : ℝ)) (by linarith)
        exact ⟨x, hx⟩
    · intro hfalse
      rw [Set.eq_empty_iff_forall_notMem]
      intro u hu
      have htau_n := (BLPolytope_nonempty_iff_tauStar_eq B hsurj).mp ⟨u, hu⟩
      unfold blpApproxNonemptyProg at hfalse
      simp only [evalRAM_bind, evalRAM_doLeQ] at hfalse
      by_cases htriv : (n : ℚ) ≤ ε
      · simp [htriv] at hfalse
      · simp only [htriv, decide_false, Bool.false_eq_true, ↓reduceIte, evalRAM_bind,
          evalRAM_doLeQ, decide_eq_false_iff_not, not_le] at hfalse
        obtain ⟨hV, hp, hbox, hval, _, _⟩ := theorem_incremental_busemann (fun k => (B k)ᵀ) hS_li
          (fun k => (r k : ℚ)) (fun _ => 1) (Nat.cast_nonneg n)
          (fun k => Nat.cast_le.mpr (hr_le k)) (fun _ => zero_le_one) (fun _ => le_rfl) hε
        rw [hS_eq] at hval
        simp only [Rat.cast_natCast, Rat.cast_one] at hval
        have hle := tauStar_le_busemannObj (S := fun k => blSubspace (B k))
          (c := fun k => (r k : ℝ)) (u := fun _ => 1) (fun _ => zero_le_one)
          (fun i => (hbox i).1)
        have hlt : ((evalRAM (incrementalBusemannProg (fun k => (B k)ᵀ) (fun k => (r k : ℚ))
            (fun _ => 1) (n : ℚ) (subgradIters n m (n : ℚ) ε))).2 : ℝ) < (n : ℝ) := by
          exact_mod_cast hfalse
        linarith
    · intro hn1 hm1
      rw [totalOps_eq_fieldOps_add_ratOps]
      unfold blpApproxNonemptyProg
      simp only [fieldOps_bind, ratOps_bind, fieldOps_doLeQ, ratOps_doLeQ, evalRAM_doLeQ, zero_add]
      split_ifs with htriv
      · simp only [fieldOps_pure, ratOps_pure, zero_add, add_zero, Nat.cast_one]
        have hnn : (0 : ℝ) ≤ 28000 * (n : ℝ) ^ 7 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by positivity
        linarith
      · simp only [fieldOps_bind, ratOps_bind, fieldOps_doLeQ, ratOps_doLeQ, add_zero]
        have hlt : ε < (n : ℚ) := by
          have : ¬ (n : ℚ) ≤ ε := by simpa using htriv
          linarith
        have hinc := incBusemann_totalOps_le hr_le hn1 hm1 B (fun _ => 1) hε hlt
        rw [totalOps_eq_fieldOps_add_ratOps] at hinc
        push_cast at hinc ⊢
        linarith
  · obtain ⟨hexact, hops⟩ := theorem_fpt_exact (fun k => (B k)ᵀ) hS_li r n hr_le
    rw [hS_eq] at hexact
    constructor
    · unfold blpExactNonemptyProg
      simp only [evalRAM_bind, evalRAM_doLeQ, decide_eq_true_eq]
      rw [BLPolytope_nonempty_iff_tauStar_eq B hsurj]
      constructor
      · intro hge
        have hgeR : (n : ℝ) ≤ ((evalRAM (exactTauStarProg (fun k => (B k)ᵀ) r n) : ℚ) : ℝ) := by
          exact_mod_cast hge
        rw [hexact] at hgeR
        exact le_antisymm (tauStar_blSubspace_le_n B hsurj fun _ => zero_le_one) hgeR
      · intro heq
        have hgeR : ((n : ℚ) : ℝ) ≤
            ((evalRAM (exactTauStarProg (fun k => (B k)ᵀ) r n) : ℚ) : ℝ) := by
          rw [hexact, heq]; simp
        exact_mod_cast hgeR
    · intro hn1 hm1
      rw [totalOps_eq_fieldOps_add_ratOps]
      unfold blpExactNonemptyProg
      simp only [fieldOps_bind, ratOps_bind, fieldOps_doLeQ, ratOps_doLeQ, add_zero]
      have h1 := hops hn1 hm1 hn1
      rw [totalOps_eq_fieldOps_add_ratOps] at h1
      have hpow : n ^ 2 * n ^ (2 * n + 5) = n ^ (2 * n + 7) := by
        rw [← pow_add]; congr 1; omega
      have hprod : 350000 * n ^ 2 * n ^ (2 * n + 5) * m ^ 3 =
          350000 * n ^ (2 * n + 7) * m ^ 3 := by
        calc 350000 * n ^ 2 * n ^ (2 * n + 5) * m ^ 3
            = 350000 * (n ^ 2 * n ^ (2 * n + 5)) * m ^ 3 := by ring
          _ = 350000 * n ^ (2 * n + 7) * m ^ 3 := by rw [hpow]
      have hge1 : 1 ≤ n ^ (2 * n + 7) * m ^ 3 :=
        Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
      have hstep : 350000 * n ^ (2 * n + 7) * m ^ 3 + 1 ≤
          350001 * n ^ (2 * n + 7) * m ^ 3 := by
        have : 350001 * n ^ (2 * n + 7) * m ^ 3 =
            350000 * n ^ (2 * n + 7) * m ^ 3 + n ^ (2 * n + 7) * m ^ 3 := by ring
        omega
      omega

end BLAlgorithms

end Papers.arxiv_2608_13972
