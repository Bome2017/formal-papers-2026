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

public import Papers.arxiv_2608_13972.BrascampLiebPolytope
public import Papers.arxiv_2608_13972.MatroidParityMatching
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relation to Set Packing and Covering LPs (§5) and Non-Degenerate Witnesses

Formalizes Section 5 (`main.tex:1313-1388`) of Hiroshi Hirai,
*Horospherically convex optimization for fractional subspace packing and its applications*
(`arXiv:2608.13972`): coordinate subspaces `K^J`, **Lemma 5.1** (`lem:coordinate_subspace`),
equivalence of the fractional subspace packing LP `(1.1)` and hitting subspace LP `(1.2)` to
the set packing LP `(5.2)` (`eqn:set-packing_LP`) and set covering LP `(5.3)`
(`eqn:set-covering_LP`), and **Proposition 5.2** (`eqn:perfect_set-packing`) identifying the
Brascamp–Lieb polytope of coordinate projections with the perfect fractional set-packing
polytope. Also records unconditional non-degenerate joint-hypothesis witnesses for the paper's
headline theorems on concrete instances with `n ≥ 2`.

## Main definitions

* `Papers.arxiv_2608_13972.coordSubspace`: coordinate subspace `K^J ⊆ K^n`.
* `Papers.arxiv_2608_13972.IsSetPackingFeasible`: feasibility for set packing LP `(5.2)`.
* `Papers.arxiv_2608_13972.IsSetCoverFeasible`: feasibility for set covering LP `(5.3)`.

## Main results

* `Papers.arxiv_2608_13972.lemma_coordinate_subspace`: **Lemma 5.1** (`lem:coordinate_subspace`).
* `Papers.arxiv_2608_13972.theorem_coord_subspace_packing_equiv`: equivalence of `(1.1)` and
  `(5.2)` (`eqn:set-packing_LP`).
* `Papers.arxiv_2608_13972.theorem_coord_subspace_covering_equiv`: equivalence of `(1.2)` and
  `(5.3)` (`eqn:set-covering_LP`).
* `Papers.arxiv_2608_13972.proposition_coord_blp`: **Proposition 5.2**
  (`eqn:perfect_set-packing`).
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Matrix

/-! ### Coordinate subspaces and Lemma 5.1 (`lem:coordinate_subspace`) -/

section CoordinateSubspaces

variable (K : Type*) [Field K]

/-- Coordinate subspace `K^J = {v ∈ K^n | ∀ i ∉ J, v i = 0}` (`main.tex:1319-1320`). -/
@[expose]
def coordSubspace {n : ℕ} (J : Finset (Fin n)) : Submodule K (Fin n → K) where
  carrier := {v | ∀ i : Fin n, i ∉ J → v i = 0}
  add_mem' {u v} hu hv i hi := by simp [hu i hi, hv i hi]
  zero_mem' _ _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]

/-- Intersection of coordinate subspaces is the coordinate subspace of the intersection. -/
theorem coordSubspace_inf {n : ℕ} (I J : Finset (Fin n)) :
    coordSubspace K I ⊓ coordSubspace K J = coordSubspace K (I ∩ J) := by
  ext v
  simp only [Submodule.mem_inf, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_inter, not_and_or]
  constructor
  · rintro ⟨hI, hJ⟩ i (hi | hi)
    · exact hI i hi
    · exact hJ i hi
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩

/-- Dimension of the coordinate subspace `K^J` equals `|J|`. -/
theorem finrank_coordSubspace {n : ℕ} (J : Finset (Fin n)) :
    Module.finrank K (coordSubspace K J) = J.card := by
  classical
  let e : coordSubspace K J ≃ₗ[K] (J → K) :=
    { toFun := fun v i => v.1 i.1
      invFun := fun w => ⟨fun i => if h : i ∈ J then w ⟨i, h⟩ else 0,
        fun i hi => by simp [hi]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => Subtype.ext (funext fun i => by
        by_cases hi : i ∈ J
        · simp [hi]
        · simp [hi, v.2 i hi])
      right_inv := fun w => funext fun i => by simp [i.2] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

variable {K}

/-- **Lemma 5.1** (`lem:coordinate_subspace`, `main.tex:1321-1329`):
if `A ∈ K^{n × k}` has columns forming a basis of `X ⊆ K^n` and the submatrix of `A` on row
indices `rows : Fin k → Fin n` is nonsingular, then for every `J ⊆ Fin n`,
`dim(X ∩ K^J) ≤ |image(rows) ∩ J| = dim(K^{image(rows)} ∩ K^J)`. -/
theorem lemma_coordinate_subspace {n k : ℕ} (X : Submodule K (Fin n → K))
    (A : Matrix (Fin n) (Fin k) K)
    (hA_span : Submodule.span K (Set.range fun j : Fin k => fun i : Fin n => A i j) = X)
    (rows : Fin k → Fin n) (hnonsing : IsUnit (A.submatrix rows id).det)
    (J : Finset (Fin n)) :
    Module.finrank K (X ⊓ coordSubspace K J : Submodule K (Fin n → K)) ≤
      ((Finset.univ.image rows) ∩ J).card ∧
    ((Finset.univ.image rows) ∩ J).card =
      Module.finrank K (coordSubspace K (Finset.univ.image rows) ⊓ coordSubspace K J :
        Submodule K (Fin n → K)) := by
  classical
  -- Coordinate projection onto the `k` selected rows `rows`.
  let proj : (Fin n → K) →ₗ[K] (Fin k → K) :=
    { toFun := fun v t => v (rows t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- `proj` is injective on `X` because `A.submatrix rows id` is invertible.
  have hproj_inj : Function.Injective (proj.comp X.subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hvX⟩ h0
    apply Subtype.ext
    rw [← hA_span, Finsupp.mem_span_range_iff_exists_finsupp] at hvX
    obtain ⟨c, hc⟩ := hvX
    have hv_eq : v = A *ᵥ (fun j => c j) := by
      rw [← hc]
      funext i
      simp [Matrix.mulVec, dotProduct, Finsupp.sum_fintype, mul_comm]
    have hsub_zero : (A.submatrix rows id) *ᵥ (fun j => c j) = 0 := by
      funext t
      have ht := congrFun h0 t
      change v (rows t) = 0 at ht
      rw [hv_eq] at ht
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using ht
    have hc0 : (fun j => c j) = 0 := by
      have h1 := congrArg ((A.submatrix rows id)⁻¹ *ᵥ ·) hsub_zero
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hnonsing, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
    change v = 0
    rw [hv_eq, hc0, Matrix.mulVec_zero]
  -- `rows` is injective because `A.submatrix rows id` has nonzero determinant.
  have hrows_inj : Function.Injective rows := by
    intro t₁ t₂ hEq
    by_contra hne
    have hdet0 : (A.submatrix rows id).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun j => by simp [Matrix.submatrix_apply, hEq])
    exact hnonsing.ne_zero hdet0
  -- Image of `X ∩ K^J` under `proj` lands in `coordSubspace K T` where `T = {t | rows t ∈ J}`.
  let T : Finset (Fin k) := Finset.univ.filter fun t : Fin k => rows t ∈ J
  have hmap_le : (X ⊓ coordSubspace K J : Submodule K (Fin n → K)).map proj ≤
      coordSubspace K T := by
    rintro _ ⟨v, ⟨_, hvJ⟩, rfl⟩ t ht
    have hnotin : rows t ∉ J := by
      intro hmem
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hmem⟩)
    exact hvJ (rows t) hnotin
  -- Injectivity of `proj` on `X ⊓ K^J` yields `dim(X ∩ K^J) ≤ |T|`.
  have hinj_inf : Function.Injective
      (proj.comp (X ⊓ coordSubspace K J : Submodule K (Fin n → K)).subtype) := fun a b h => by
    have h1 := @hproj_inj ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ h
    exact Subtype.ext (congrArg (fun z : X => z.1) h1)
  have hdim_eq : Module.finrank K ((X ⊓ coordSubspace K J : Submodule K (Fin n → K)).map proj) =
      Module.finrank K (X ⊓ coordSubspace K J : Submodule K (Fin n → K)) := by
    have hrange : LinearMap.range
        (proj.comp (X ⊓ coordSubspace K J : Submodule K (Fin n → K)).subtype) =
        (X ⊓ coordSubspace K J : Submodule K (Fin n → K)).map proj := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    exact ((LinearEquiv.ofInjective _ hinj_inf).trans
      (LinearEquiv.ofEq _ _ hrange)).symm.finrank_eq
  have hcard_T : T.card = ((Finset.univ.image rows) ∩ J).card := by
    have himg : T.image rows = (Finset.univ.image rows) ∩ J := by
      ext i
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, rfl⟩, ht⟩
      · rintro ⟨⟨t, rfl⟩, ht⟩; exact ⟨t, ht, rfl⟩
    rw [← himg, Finset.card_image_of_injective T hrows_inj]
  have hle : Module.finrank K (X ⊓ coordSubspace K J : Submodule K (Fin n → K)) ≤
      ((Finset.univ.image rows) ∩ J).card := by
    rw [← hdim_eq, ← hcard_T, ← finrank_coordSubspace K T]
    exact Submodule.finrank_mono hmap_le
  refine ⟨hle, ?_⟩
  rw [coordSubspace_inf, finrank_coordSubspace]

/-- Every subspace `X ⊆ K^n` of dimension `k` admits a coordinate subset `I ⊆ Fin n` with
`|I| = dim X` and `dim(X ∩ K^J) ≤ |I ∩ J|` for all `J ⊆ Fin n`. -/
theorem exists_coord_dominating_subspace {n : ℕ} (X : Submodule K (Fin n → K)) :
    ∃ I : Finset (Fin n),
      I.card = Module.finrank K X ∧
      ∀ J : Finset (Fin n),
        Module.finrank K (X ⊓ coordSubspace K J : Submodule K (Fin n → K)) ≤ (I ∩ J).card := by
  classical
  set k := Module.finrank K X
  let bX : Module.Basis (Fin k) K X := Module.finBasis K X
  let A : Matrix (Fin n) (Fin k) K := Matrix.of fun i j => (bX j : Fin n → K) i
  have hA_li : LinearIndependent K (fun j : Fin k => fun i : Fin n => A i j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsumX : ∑ j : Fin k, g j • bX j = 0 := Subtype.ext (funext fun i => by
      have hi := congrFun hg i
      simpa [A, Finset.sum_apply] using hi)
    exact Fintype.linearIndependent_iff.mp bX.linearIndependent g hsumX
  have hA_span : Submodule.span K (Set.range fun j : Fin k => fun i : Fin n => A i j) = X := by
    ext v
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨c, rfl⟩
      have hmem : (∑ j : Fin k, c j • bX j : X).1 = c.sum fun j a => a • fun i => A i j := by
        funext i; simp [A, Finsupp.sum_fintype, Finset.sum_apply]
      rw [← hmem]
      exact (∑ j : Fin k, c j • bX j).2
    · intro hv
      refine ⟨Finsupp.equivFunOnFinite.symm (bX.repr ⟨v, hv⟩), ?_⟩
      funext i
      have hrepr : (∑ j : Fin k, bX.repr ⟨v, hv⟩ j • (bX j : Fin n → K)) = v := by
        have h0 := congrArg Subtype.val (bX.sum_repr ⟨v, hv⟩)
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h0
      have hi := congrFun hrepr i
      simpa [A, Finsupp.sum_fintype, Finset.sum_apply] using hi
  -- The `n` rows of `A` span `Fin k → K`: otherwise a nonzero functional vanishing on all rows
  -- gives a nontrivial linear dependence among the columns of `A`.
  have hrows_span : Submodule.span K (Set.range fun i : Fin n => fun j : Fin k => A i j) = ⊤ := by
    by_contra hne
    set R := Submodule.span K (Set.range fun i : Fin n => fun j : Fin k => A i j)
    obtain ⟨W, hRW⟩ := Submodule.exists_isCompl R
    have hW_ne : W ≠ ⊥ := fun hW0 => hne (by simpa [hW0] using hRW.sup_eq_top)
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    -- Build a linear functional `φ : (Fin k → K) →ₗ[K] K` vanishing on `R` with `φ w = 1`.
    let bW : Module.Basis (Fin (Module.finrank K W)) K W := Module.finBasis K W
    have hrepr_ne : bW.repr ⟨w, hwW⟩ ≠ 0 := fun h0 => by
      have h1 : (⟨w, hwW⟩ : W) = 0 := bW.repr.injective (by rw [h0, map_zero])
      exact hw0 (congrArg Subtype.val h1)
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin (Module.finrank K W), bW.repr ⟨w, hwW⟩ t₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hrepr_ne (Finsupp.ext hall)
    let projW : (Fin k → K) →ₗ[K] W :=
      (LinearMap.snd K R W).comp (Submodule.prodEquivOfIsCompl R W hRW).symm.toLinearMap
    let φ : (Fin k → K) →ₗ[K] K := (bW.coord t₀).comp projW
    have hφ_R : ∀ r ∈ R, φ r = 0 := fun r hr => by
      have h0 : projW r = 0 := by
        have h1 : (Submodule.prodEquivOfIsCompl R W hRW).symm r = (⟨r, hr⟩, 0) := by
          apply (Submodule.prodEquivOfIsCompl R W hRW).injective
          rw [LinearEquiv.apply_symm_apply]
          change r = r + 0
          simp
        change ((Submodule.prodEquivOfIsCompl R W hRW).symm r).2 = 0
        rw [h1]
      simp [φ, h0]
    have hφ_w : φ w ≠ 0 := by
      have h1 : projW w = ⟨w, hwW⟩ := by
        have h2 : (Submodule.prodEquivOfIsCompl R W hRW).symm w = (0, ⟨w, hwW⟩) := by
          apply (Submodule.prodEquivOfIsCompl R W hRW).injective
          rw [LinearEquiv.apply_symm_apply]
          change w = 0 + w
          simp
        change ((Submodule.prodEquivOfIsCompl R W hRW).symm w).2 = ⟨w, hwW⟩
        rw [h2]
      simpa [φ, h1] using ht₀
    let c : Fin k → K := fun j => φ (Pi.single j 1)
    have hc_ne : ∃ j : Fin k, c j ≠ 0 := by
      by_contra hall; push Not at hall
      have hw_sum : w = ∑ j : Fin k, w j • Pi.single j (1 : K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      have hφw0 : φ w = 0 := by
        rw [hw_sum, map_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [map_smul, show φ (Pi.single j 1) = 0 from hall j,
          smul_zero]
      exact hφ_w hφw0
    have hcol_dep : ∑ j : Fin k, c j • (fun i : Fin n => A i j) = 0 := funext fun i => by
      have hrow : (fun j : Fin k => A i j) = ∑ j : Fin k, A i j • Pi.single j (1 : K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      have h0 := hφ_R _ (Submodule.subset_span ⟨i, rfl⟩)
      dsimp only at h0
      rw [hrow, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simpa [c, Finset.sum_apply, mul_comm] using h0
    obtain ⟨j₀, hj₀⟩ := hc_ne
    exact hj₀ (Fintype.linearIndependent_iff.mp hA_li c hcol_dep j₀)
  -- Extract a `k`-element subset of rows forming a basis of `Fin k → K`.
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range fun i : Fin n => fun j : Fin k => A i j)
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let sFin : Finset (Fin k → K) := hs_fin.toFinset
  have hs_card : sFin.card = k := by
    have hsp : Submodule.span K (Set.range fun x : sFin => (x : Fin k → K)) = ⊤ := by
      have heq : Set.range (fun x : sFin => (x : Fin k → K)) = s := by
        ext v; simp [sFin]
      rw [heq, hs_span, hrows_span]
    have hli' : LinearIndependent K (fun x : sFin => (x : Fin k → K)) := by
      refine hs_li.comp (fun x : sFin => ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩) ?_
      intro a b h; exact Subtype.ext (congrArg (fun z : s => z.1) h)
    have h1 := finrank_span_eq_card hli'
    rw [hsp, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at h1
    exact h1.symm
  let eFin : Fin k ≃ sFin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs_card])).symm
  choose rowIdx hrowIdx using fun t : Fin k =>
    show ∃ i : Fin n, (fun j : Fin k => A i j) = (eFin t).1 from
      hs_sub (hs_fin.mem_toFinset.mp (eFin t).2)
  have hsub_li : LinearIndependent K (fun t : Fin k => fun j : Fin k => (A.submatrix rowIdx id) t j)
      := by
    have hfun : (fun t : Fin k => fun j : Fin k => (A.submatrix rowIdx id) t j) =
        (fun x : s => (x : Fin k → K)) ∘ fun t : Fin k =>
          ⟨(eFin t).1, hs_fin.mem_toFinset.mp (eFin t).2⟩ := by
      funext t j; simp [Matrix.submatrix_apply, hrowIdx t]
    rw [hfun]
    refine hs_li.comp _ fun t₁ t₂ h => ?_
    exact eFin.injective (Subtype.ext (congrArg (fun z : s => z.1) h))
  have hdet_ne : (A.submatrix rowIdx id).det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff
      (M := (A.submatrix rowIdx id)ᵀ)).mpr (by rwa [Matrix.det_transpose])
    have hv0 := Fintype.linearIndependent_iff.mp hsub_li v (funext fun j => by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv_mul j)
    exact hv_ne (funext hv0)
  have hnonsing : IsUnit (A.submatrix rowIdx id).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hrowIdx_inj : Function.Injective rowIdx := by
    intro t₁ t₂ hEq
    by_contra hne
    exact hdet_ne (Matrix.det_zero_of_row_eq hne (funext fun j => by
      simp [Matrix.submatrix_apply, hEq]))
  refine ⟨Finset.univ.image rowIdx, ?_, fun J =>
    (lemma_coordinate_subspace X A hA_span rowIdx hnonsing J).1⟩
  rw [Finset.card_image_of_injective _ hrowIdx_inj, Finset.card_univ, Fintype.card_fin]

end CoordinateSubspaces

/-! ### Equivalence to set packing `(5.2)`, set covering `(5.3)`, and Proposition 5.2 -/

section SetPackingAndCovering

variable {K : Type*} [Field K]

/-- Feasibility for the fractional set packing LP `(5.2)` (`eqn:set-packing_LP`,
`main.tex:1362-1364`). -/
@[expose]
def IsSetPackingFeasible {n m : ℕ} (J : Fin m → Finset (Fin n)) (x : Fin m → ℝ) : Prop :=
  (∀ i : Fin n, ∑ k : Fin m, (if i ∈ J k then x k else 0) ≤ 1) ∧
  (∀ k : Fin m, 0 ≤ x k)

/-- Feasibility for the fractional set covering LP `(5.3)` (`eqn:set-covering_LP`,
`main.tex:1366-1368`). -/
@[expose]
def IsSetCoverFeasible {n m : ℕ} (J : Fin m → Finset (Fin n)) (p : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ p i) ∧
  (∀ k : Fin m, 1 ≤ ∑ i ∈ J k, p i)

/-- **Equivalence of `(1.1)` and set packing LP `(5.2)`** (`main.tex:1356-1364`):
when `S_k = K^{J_k}` are coordinate subspaces, primal feasibility for `(1.1)` coincides with
fractional set packing feasibility `(5.2)`. -/
theorem theorem_coord_subspace_packing_equiv {n m : ℕ}
    (J : Fin m → Finset (Fin n)) (x : Fin m → ℝ) :
    IsUnweightedPrimalFeasible (fun k => coordSubspace K (J k)) x ↔
      IsSetPackingFeasible J x := by
  classical
  constructor
  · rintro ⟨hX, hx0⟩
    refine ⟨fun i => ?_, hx0⟩
    have hi := hX (coordSubspace K {i})
    rw [finrank_coordSubspace, Finset.card_singleton, Nat.cast_one] at hi
    have hterm : ∀ k : Fin m,
        x k * (Module.finrank K (coordSubspace K (J k) ⊓ coordSubspace K {i} :
          Submodule K (Fin n → K)) : ℝ) = if i ∈ J k then x k else 0 := fun k => by
      rw [coordSubspace_inf, finrank_coordSubspace]
      by_cases hmem : i ∈ J k
      · have hEq : J k ∩ {i} = {i} := by ext a; simp [hmem]
        rw [hEq, Finset.card_singleton, Nat.cast_one, mul_one]
        simp [hmem]
      · have hEq : J k ∩ {i} = ∅ := by
          ext a; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨ha, rfl⟩; exact hmem ha
        rw [hEq, Finset.card_empty, Nat.cast_zero, mul_zero]
        simp [hmem]
    simpa [hterm] using hi
  · rintro ⟨hpack, hx0⟩
    refine ⟨fun X => ?_, hx0⟩
    obtain ⟨I, hI_card, hI_dom⟩ := exists_coord_dominating_subspace X
    have h1 : ∑ k : Fin m, x k *
          (Module.finrank K (coordSubspace K (J k) ⊓ X : Submodule K (Fin n → K)) : ℝ) ≤
        ∑ k : Fin m, x k * ((I ∩ J k).card : ℝ) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hx0 k)
      rw [inf_comm]
      exact Nat.cast_le.mpr (hI_dom (J k))
    have h2 : ∑ k : Fin m, x k * ((I ∩ J k).card : ℝ) =
        ∑ i ∈ I, ∑ k : Fin m, (if i ∈ J k then x k else 0) := by
      have hcard_eq : ∀ k : Fin m, x k * ((I ∩ J k).card : ℝ) =
          ∑ i ∈ I, (if i ∈ J k then x k else 0) := fun k => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
          show I.filter (fun i => i ∈ J k) = I ∩ J k by ext i; simp [Finset.mem_inter]]
      simp_rw [hcard_eq]
      exact Finset.sum_comm
    have h3 : ∑ i ∈ I, ∑ k : Fin m, (if i ∈ J k then x k else 0) ≤ (I.card : ℝ) := by
      calc ∑ i ∈ I, ∑ k : Fin m, (if i ∈ J k then x k else 0)
          ≤ ∑ _i ∈ I, (1 : ℝ) := Finset.sum_le_sum fun i _ => hpack i
        _ = (I.card : ℝ) := by simp
    rw [hI_card] at h3
    linarith

/-- **Equivalence of `(1.2)` and set covering LP `(5.3)`** (`main.tex:1365-1371`):
when `S_k = K^{J_k}` are coordinate subspaces, every feasible set cover `p` induces a feasible
fractional hitting subspace `λ` of identical objective `∑ p_i`, and conversely every feasible
fractional hitting subspace `λ` induces a feasible set cover `p` of identical objective
`hittingObj λ`. -/
theorem theorem_coord_subspace_covering_equiv {n m : ℕ}
    (J : Fin m → Finset (Fin n)) :
    (∀ p : Fin n → ℝ, IsSetCoverFeasible J p →
      ∃ lam : Submodule K (Fin n → K) →₀ ℝ,
        IsFractionalHittingSubspace (fun k => coordSubspace K (J k)) lam ∧
        hittingObj lam = ∑ i : Fin n, p i) ∧
    (∀ lam : Submodule K (Fin n → K) →₀ ℝ,
      IsFractionalHittingSubspace (fun k => coordSubspace K (J k)) lam →
      ∃ p : Fin n → ℝ,
        IsSetCoverFeasible J p ∧ ∑ i : Fin n, p i = hittingObj lam) := by
  classical
  constructor
  · intro p ⟨hp0, hcov⟩
    let lam : Submodule K (Fin n → K) →₀ ℝ :=
      ∑ i : Fin n, Finsupp.single (coordSubspace K {i}) (p i)
    have hcoord_inj : Function.Injective (fun i : Fin n => coordSubspace K {i}) := by
      intro i₁ i₂ hEq
      change coordSubspace K {i₁} = coordSubspace K {i₂} at hEq
      have hmem : Pi.single i₁ (1 : K) ∈ coordSubspace K {i₂} := by
        rw [← hEq]
        intro j hj
        have hne : j ≠ i₁ := by simpa using hj
        simp [hne]
      by_contra hne
      have h0 : (Pi.single i₁ (1 : K) : Fin n → K) i₁ = 0 := hmem i₁ (by simp [hne])
      simp at h0
    have hlam_apply : ∀ X : Submodule K (Fin n → K),
        lam X = if h : ∃ i : Fin n, coordSubspace K {i} = X then p h.choose else 0 := by
      intro X
      have hsum_apply : ∀ (s : Finset (Fin n)),
          (∑ i ∈ s, Finsupp.single (coordSubspace K {i}) (p i)) X =
            ∑ i ∈ s, Finsupp.single (coordSubspace K {i}) (p i) X := by
        intro s
        refine Finset.induction_on s (by simp) fun a s ha ih => ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      dsimp only [lam]
      rw [hsum_apply]
      split_ifs with h
      · rw [Finset.sum_eq_single h.choose]
        · rw [h.choose_spec, Finsupp.single_eq_same]
        · intro i _ hne
          exact Finsupp.single_eq_of_ne (fun heq => hne (hcoord_inj (h.choose_spec.trans heq)).symm)
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      · refine Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun heq => h ⟨i, heq.symm⟩
    have hsupp_sub : lam.support ⊆ Finset.univ.image (fun i : Fin n => coordSubspace K {i}) := by
      intro X hX
      rw [Finsupp.mem_support_iff, hlam_apply] at hX
      split_ifs at hX with h
      · exact Finset.mem_image.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩
      · exact (hX rfl).elim
    have hsum_lam : ∀ g : Submodule K (Fin n → K) → ℝ,
        ∑ X ∈ lam.support, lam X * g X = ∑ i : Fin n, p i * g (coordSubspace K {i}) := fun g => by
      rw [Finset.sum_subset hsupp_sub (fun X _ hX => by
        rw [Finsupp.notMem_support_iff.mp hX, zero_mul])]
      rw [Finset.sum_image (fun _ _ _ _ h => hcoord_inj h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hlam_apply]
      have hex : ∃ j : Fin n, coordSubspace K {j} = coordSubspace K {i} := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [hcoord_inj hex.choose_spec]
    refine ⟨lam, ⟨fun X => by
        rw [hlam_apply]
        split_ifs
        · exact hp0 _
        · exact le_rfl,
      fun k => ?_⟩, ?_⟩
    · have hcomm : ∑ X ∈ lam.support,
          (Module.finrank K (coordSubspace K (J k) ⊓ X : Submodule K (Fin n → K)) : ℝ) * lam X =
          ∑ X ∈ lam.support,
            lam X * (Module.finrank K (coordSubspace K (J k) ⊓ X : Submodule K (Fin n → K)) : ℝ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm, hsum_lam]
      have hterm : ∀ i : Fin n, p i * (Module.finrank K
          (coordSubspace K (J k) ⊓ coordSubspace K {i} : Submodule K (Fin n → K)) : ℝ) =
          if i ∈ J k then p i else 0 := fun i => by
        rw [coordSubspace_inf, finrank_coordSubspace]
        by_cases hmem : i ∈ J k
        · have hEq : J k ∩ {i} = {i} := by ext a; simp [hmem]
          rw [hEq, Finset.card_singleton, Nat.cast_one, mul_one]
          simp [hmem]
        · have hEq : J k ∩ {i} = ∅ := by
            ext a; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false]
            rintro ⟨ha, rfl⟩; exact hmem ha
          rw [hEq, Finset.card_empty, Nat.cast_zero, mul_zero]
          simp [hmem]
      simp_rw [hterm, ← Finset.sum_filter]
      have hflt : Finset.univ.filter (fun i : Fin n => i ∈ J k) = J k := by ext i; simp
      rw [hflt]
      exact hcov k
    · rw [hittingObj_eq_sum, hsum_lam]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [finrank_coordSubspace, Finset.card_singleton, Nat.cast_one, mul_one]
  · intro lam ⟨hlam0, hhit⟩
    choose domI hdom_card hdom_le using fun X : Submodule K (Fin n → K) =>
      exists_coord_dominating_subspace X
    let p : Fin n → ℝ := fun i => ∑ X ∈ lam.support, if i ∈ domI X then lam X else 0
    refine ⟨p, ⟨fun i => Finset.sum_nonneg fun X _ => by
        split_ifs
        · exact hlam0 X
        · exact le_rfl,
      fun k => ?_⟩, ?_⟩
    · have hswap : ∑ i ∈ J k, p i = ∑ X ∈ lam.support, ((domI X ∩ J k).card : ℝ) * lam X := by
        dsimp only [p]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          show (J k).filter (fun i => i ∈ domI X) = domI X ∩ J k by
            ext i; simp [Finset.mem_inter, and_comm]]
      rw [hswap]
      refine (hhit k).trans (Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_right ?_ (hlam0 X))
      rw [inf_comm]
      exact Nat.cast_le.mpr (hdom_le X (J k))
    · rw [hittingObj_eq_sum]
      dsimp only [p]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← Finset.sum_filter,
        show Finset.univ.filter (fun i : Fin n => i ∈ domI X) = domI X by ext i; simp,
        Finset.sum_const, hdom_card X, nsmul_eq_mul, mul_comm]

/-- **Proposition 5.2** (`eqn:perfect_set-packing`, `main.tex:1373-1382`):
if each full-row-rank matrix `B_k ∈ ℝ^{r_k × n}` is a coordinate projection supported on `J_k`
with `|J_k| = r_k` (i.e. `(B_k)_{ij} = 0` for all `j ∉ J_k`), then `BLP(B)` equals the perfect
fractional set-packing polytope `{u ∈ ℝ^m_{≥ 0} | ∀ i, ∑_{k : i ∈ J_k} u_k = 1}`. -/
theorem proposition_coord_blp {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ)
    (hsurj : ∀ k, Function.Surjective (B k).mulVecLin)
    (J : Fin m → Finset (Fin n))
    (hJ_card : ∀ k, (J k).card = r k)
    (hB_zero : ∀ k (i : Fin (r k)) (j : Fin n), j ∉ J k → B k i j = 0) :
    BLPolytope B =
      {u : Fin m → ℝ | (∀ k, 0 ≤ u k) ∧
        ∀ i : Fin n, ∑ k : Fin m, (if i ∈ J k then u k else 0) = 1} := by
  classical
  have hS_eq : ∀ k : Fin m, blSubspace (B k) = coordSubspace ℝ (J k) := fun k => by
    have hle : blSubspace (B k) ≤ coordSubspace ℝ (J k) := by
      rintro _ ⟨y, rfl⟩ j hj
      change ((B k)ᵀ *ᵥ y) j = 0
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [hB_zero k i j hj, zero_mul]
    have hdim : Module.finrank ℝ (blSubspace (B k)) = Module.finrank ℝ (coordSubspace ℝ (J k)) := by
      rw [finrank_blSubspace (hsurj k), finrank_coordSubspace, hJ_card k]
    exact Submodule.eq_of_le_of_finrank_eq hle hdim
  have hsum_double : ∀ u : Fin m → ℝ,
      ∑ i : Fin n, ∑ k : Fin m, (if i ∈ J k then u k else 0) =
        ∑ k : Fin m, (r k : ℝ) * u k := fun u => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter,
      show Finset.univ.filter (fun i : Fin n => i ∈ J k) = J k by ext i; simp,
      Finset.sum_const, hJ_card k, nsmul_eq_mul]
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hu
    have hprim : IsUnweightedPrimalFeasible (fun k => coordSubspace ℝ (J k)) u := by
      refine ⟨fun X => ?_, hu.1⟩
      have hrel := bl_subspace_relation B hsurj u (dotOrth X)
      rw [dotOrth_dotOrth, ← hu.2.1, sub_self, sub_zero] at hrel
      have hsum_eq : ∑ k : Fin m, u k *
            (Module.finrank ℝ (blSubspace (B k) ⊓ X : Submodule ℝ (Fin n → ℝ)) : ℝ) =
          ∑ k : Fin m, u k *
            (Module.finrank ℝ (coordSubspace ℝ (J k) ⊓ X : Submodule ℝ (Fin n → ℝ)) : ℝ) :=
        Finset.sum_congr rfl fun k _ => by rw [hS_eq k]
      rw [hsum_eq] at hrel
      linarith [hu.2.2 (dotOrth X)]
    have hpack := (theorem_coord_subspace_packing_equiv (K := ℝ) J u).mp hprim
    refine ⟨hu.1, fun i => ?_⟩
    by_contra hne
    have hlt : ∑ k : Fin m, (if i ∈ J k then u k else 0) < 1 := lt_of_le_of_ne (hpack.1 i) hne
    have hsum_lt : ∑ j : Fin n, ∑ k : Fin m, (if j ∈ J k then u k else 0) <
        ∑ _j : Fin n, (1 : ℝ) :=
      Finset.sum_lt_sum (fun j _ => hpack.1 j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [hsum_double u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hsum_lt
    linarith [hu.2.1]
  · rintro ⟨hu0, hperf⟩
    have hscale : (n : ℝ) = ∑ k : Fin m, (r k : ℝ) * u k := by
      rw [← hsum_double u]
      have h1 : ∑ i : Fin n, ∑ k : Fin m, (if i ∈ J k then u k else 0) = ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ => hperf i
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hprim : IsUnweightedPrimalFeasible (fun k => coordSubspace ℝ (J k)) u :=
      (theorem_coord_subspace_packing_equiv (K := ℝ) J u).mpr ⟨fun i => le_of_eq (hperf i), hu0⟩
    refine ⟨hu0, hscale, fun V => ?_⟩
    have hrel := bl_subspace_relation B hsurj u V
    rw [← hscale, sub_self, sub_zero] at hrel
    have hsum_eq : ∑ k : Fin m, u k *
          (Module.finrank ℝ (blSubspace (B k) ⊓ dotOrth V : Submodule ℝ (Fin n → ℝ)) : ℝ) =
        ∑ k : Fin m, u k *
          (Module.finrank ℝ (coordSubspace ℝ (J k) ⊓ dotOrth V : Submodule ℝ (Fin n → ℝ)) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [hS_eq k]
    rw [hsum_eq] at hrel
    linarith [hprim.1 (dotOrth V)]

end SetPackingAndCovering

/-! ### Unconditional non-degenerate joint-hypothesis witnesses (`n = 2`, `m = 2`) -/

section NonDegenerateWitnesses

/-- Non-degenerate coordinate-projection datum on `ℝ²`: `B_0 = [1 0]`, `B_1 = [0 1]` (`r = (1, 1)`),
satisfying surjectivity, Proposition 5.2, Theorem 4.3 (BCCT), and Theorems 4.5–4.6 with
`(1, 1) ∈ BLP(B)`. -/
theorem witness_blp_coord_dim2 :
    let r : Fin 2 → ℕ := fun _ => 1
    let B : (k : Fin 2) → Matrix (Fin (r k)) (Fin 2) ℝ := fun k =>
      Matrix.of fun _ j => if j = k then 1 else 0
    (∀ k, Function.Surjective (B k).mulVecLin) ∧
    (fun _ : Fin 2 => (1 : ℝ)) ∈ BLPolytope B ∧
    brascampLiebConst (fun k => (B k).mulVecLin) (fun _ => 1) < ⊤ := by
  let r : Fin 2 → ℕ := fun _ => 1
  let B : (k : Fin 2) → Matrix (Fin (r k)) (Fin 2) ℝ := fun k =>
    Matrix.of fun _ j => if j = k then 1 else 0
  have hsurj : ∀ k, Function.Surjective (B k).mulVecLin := fun k y => by
    refine ⟨fun j => if j = k then y 0 else 0, funext fun a => ?_⟩
    fin_cases a
    simp [B, Matrix.mulVec, dotProduct]
  let J : Fin 2 → Finset (Fin 2) := fun k => {k}
  have hblp := proposition_coord_blp B hsurj J (fun _ => Finset.card_singleton _)
    (fun k i j hj => by
      have hne : j ≠ k := by simpa [J] using hj
      simp [B, hne])
  have hmem : (fun _ : Fin 2 => (1 : ℝ)) ∈ BLPolytope B := by
    rw [hblp]
    refine ⟨fun _ => zero_le_one, fun i => ?_⟩
    simp [J]
  exact ⟨hsurj, hmem, ((mem_BLPolytope_iff_brascampLiebConst_lt_top hsurj _).mp hmem).2⟩

/-- Non-degenerate joint-hypothesis witness on `ℚ²` (`n = 2`, `m = 2`) for **Theorem 1.1**
(`theorem_main_fptas`) and **Theorem 3.7** (`theorem_fpt_exact`): two complementary lines
`S_0 = span {e_0}` and `S_1 = span {e_1}` with `τ* = 2`. -/
theorem witness_fptas_and_fpt_dim2 :
    let d : Fin 2 → ℕ := fun _ => 1
    let S_mat : (k : Fin 2) → Matrix (Fin 2) (Fin (d k)) ℚ := fun k =>
      Matrix.of fun i _ => if i = k then 1 else 0
    (∀ k, 1 ≤ d k) ∧
    (∀ k, LinearIndependent ℚ (fun h : Fin (d k) => fun i : Fin 2 => S_mat k i h)) ∧
    ((evalRAM (exactTauStarProg S_mat (fun _ => 1) 1) : ℚ) : ℝ) = 2 := by
  let d : Fin 2 → ℕ := fun _ => 1
  let S_mat : (k : Fin 2) → Matrix (Fin 2) (Fin (d k)) ℚ := fun k =>
    Matrix.of fun i _ => if i = k then 1 else 0
  have hli : ∀ k, LinearIndependent ℚ (fun h : Fin (d k) => fun i : Fin 2 => S_mat k i h) := by
    intro k
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    fin_cases j
    have hk := congrFun hg k
    simpa [S_mat] using hk
  have hfpt := (theorem_fpt_exact S_mat hli (fun _ => 1) 1 (fun _ => le_rfl)).1
  have hS_eq : ∀ k : Fin 2, Submodule.span ℚ
      (Set.range fun h : Fin (d k) => fun i : Fin 2 => S_mat k i h) = coordSubspace ℚ {k} := by
    intro k
    ext v
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨c, rfl⟩ i hi
      have hne : i ≠ k := by simpa using hi
      simp [S_mat, Finsupp.sum_fintype, hne]
    · intro hv
      refine ⟨Finsupp.single 0 (v k), funext fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp [S_mat, Finsupp.sum_fintype]
      · simp [S_mat, Finsupp.sum_fintype, hik, hv i (by simpa using hik)]
  have htau2 : tauStar (fun k : Fin 2 => coordSubspace ℚ ({k} : Finset (Fin 2)))
      (fun _ => (1 : ℝ)) (fun _ => 1) = 2 := by
    have hprim : IsPrimalFeasible (fun k : Fin 2 => coordSubspace ℚ ({k} : Finset (Fin 2)))
        (fun _ => 1) (fun _ => 1) := by
      have hu : IsUnweightedPrimalFeasible
          (fun k : Fin 2 => coordSubspace ℚ ({k} : Finset (Fin 2))) (fun _ => 1) :=
        (theorem_coord_subspace_packing_equiv (K := ℚ) (fun k : Fin 2 => ({k} : Finset (Fin 2)))
          (fun _ => 1)).mpr ⟨fun i => by simp, fun _ => zero_le_one⟩
      exact ⟨hu.1, fun _ => ⟨zero_le_one, le_rfl⟩⟩
    have hge : (2 : ℝ) ≤ tauStar (fun k : Fin 2 => coordSubspace ℚ ({k} : Finset (Fin 2)))
        (fun _ => 1) (fun _ => 1) := by
      have h1 := primalObj_le_tauStar
        (S := fun k : Fin 2 => coordSubspace ℚ ({k} : Finset (Fin 2)))
        (c := fun _ => (1 : ℝ)) (u := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hprim
      rw [primalObj_eq_sum] at h1
      simpa using h1
    have hle : tauStar (fun k : Fin 2 => coordSubspace ℚ ({k} : Finset (Fin 2)))
        (fun _ => 1) (fun _ => 1) ≤ 2 := by
      obtain ⟨x, hx, hval⟩ := (tauStar_isGreatest_primal
        (fun k : Fin 2 => coordSubspace ℚ ({k} : Finset (Fin 2)))
        (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)).1
      have hsum : ∑ k : Fin 2, (1 : ℝ) * x k ≤ 2 := by
        have h0 := (hx.2 0).2
        have h1 := (hx.2 1).2
        simp only [Fin.sum_univ_two, one_mul]
        linarith
      linarith [show primalObj (fun _ => (1 : ℝ)) x = ∑ k : Fin 2, (1 : ℝ) * x k from rfl]
    exact le_antisymm hle hge
  refine ⟨fun _ => le_rfl, hli, ?_⟩
  have hfn : (fun k : Fin 2 => Submodule.span ℚ
      (Set.range fun h : Fin (d k) => fun i : Fin 2 => S_mat k i h)) =
      fun k : Fin 2 => coordSubspace ℚ {k} := funext hS_eq
  rw [hfn] at hfpt
  simpa [htau2] using hfpt

/-- Non-degenerate joint-hypothesis witness on `ℚ⁴` (`n = 4`, `m = 2`) for **Theorem 4.1**
(`theorem_twoCover_duality`), **Lemma 4.2** (`exists_twoCover_decomposition`), and the Section 4.1
matroid-parity algorithms: two disjoint `2`-dimensional coordinate planes with `τ* = 2`. -/
theorem witness_matroid_parity_dim4 :
    let S : Fin 2 → Submodule ℚ (Fin 4 → ℚ) := fun k =>
      if k = 0 then coordSubspace ℚ {0, 1} else coordSubspace ℚ {2, 3}
    (∀ k, Module.finrank ℚ (S k) = 2) ∧
    tauStarUnweighted S = 2 := by
  let S : Fin 2 → Submodule ℚ (Fin 4 → ℚ) := fun k =>
    if k = 0 then coordSubspace ℚ {0, 1} else coordSubspace ℚ {2, 3}
  have hdim : ∀ k, Module.finrank ℚ (S k) = 2 := fun k => by
    fin_cases k <;> simp [S, finrank_coordSubspace]
  let J : Fin 2 → Finset (Fin 4) := fun k => if k = 0 then {0, 1} else {2, 3}
  have hS_eq : S = fun k => coordSubspace ℚ (J k) := funext fun k => by fin_cases k <;> simp [S, J]
  have htau2 : tauStarUnweighted S = 2 := by
    rw [hS_eq]
    have hpack : IsSetPackingFeasible J (fun _ => 1) := by
      refine ⟨fun i => ?_, fun _ => zero_le_one⟩
      rw [Fin.sum_univ_two]
      fin_cases i <;> simp [J]
    have hprim : IsPrimalFeasible (fun k => coordSubspace ℚ (J k)) (fun _ => 1) (fun _ => 1) :=
      ⟨((theorem_coord_subspace_packing_equiv (K := ℚ) J (fun _ => 1)).mpr hpack).1,
        fun _ => ⟨zero_le_one, le_rfl⟩⟩
    have hge : (2 : ℝ) ≤ tauStarUnweighted (fun k => coordSubspace ℚ (J k)) := by
      have h1 := primalObj_le_tauStar (S := fun k => coordSubspace ℚ (J k))
        (c := fun _ => (1 : ℝ)) (u := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hprim
      rw [primalObj_eq_sum, ← tauStarUnweighted_eq_tauStar] at h1
      simpa using h1
    have hle : tauStarUnweighted (fun k => coordSubspace ℚ (J k)) ≤ 2 := by
      obtain ⟨x, hx, hval⟩ := (tauStar_isGreatest_primal (fun k => coordSubspace ℚ (J k))
        (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)).1
      have h0 := (hx.2 0).2
      have h1 := (hx.2 1).2
      have hsum : primalObj (fun _ => (1 : ℝ)) x ≤ 2 := by
        rw [primalObj_eq_sum]; simp only [Fin.sum_univ_two, one_mul]; linarith
      rw [tauStarUnweighted_eq_tauStar]; linarith
    exact le_antisymm hle hge
  exact ⟨hdim, htau2⟩

end NonDegenerateWitnesses

end Papers.arxiv_2608_13972
