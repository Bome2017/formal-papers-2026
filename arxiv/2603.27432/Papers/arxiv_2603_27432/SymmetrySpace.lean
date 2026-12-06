module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungbae Chun, "The Geometric Cost of
   Normalization: Affine Bounds on the Bayesian Complexity of Neural Networks", arXiv:2603.27432
   (v1), https://arxiv.org/abs/2603.27432v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear and Affine Symmetry Spaces on Data Manifolds

Formalizes the algebraic and affine-geometric results on data-manifold induced parameter
symmetries from Sungbae Chun, *"The Geometric Cost of Normalization: Affine Bounds on the
Bayesian Complexity of Neural Networks"* (`arXiv:2603.27432v1`, compiled `.tex` labels
`sec:theory`, `lem:symmetry_llc`, and `cor:affine_llc`):

- **Linear symmetry space** `symmetrySpace`: the subspace of `m × d` weight perturbations
  annihilating every vector in `ℳ ⊆ ℝ^d`, its invariance under taking the linear span, and
  its exact dimension `m * (d - finrank (span ℝ ℳ))` via quotient rank-nullity.
- **Zero-loss manifold & free action**: free and transitive additive action of `symmetrySpace`
  on `zeroLossManifold`, identification with the translate `W_star + S_ℳ` and the affine
  subspace `zeroLossAffineSubspace`, and codimension `m * finrank (span ℝ ℳ)`.
- **Multi-layer invariance**: preservation of any downstream composition `ℓ ∘ g` under
  perturbations in `symmetrySpace`.
- **Homogeneous coordinates & affine symmetry space**: lifting `ℳ ⊆ ℝ^d` via `homogLift`
  into `ℝ^{d + 1}`, linear isomorphism `affineSymmetrySpaceEquiv`, span dimension
  `finrank (vectorSpan ℝ ℳ) + 1`, and affine symmetry dimension
  `m * (d - finrank (vectorSpan ℝ ℳ))`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_27432

open scoped BigOperators Pointwise

/-! ### Linear Symmetry Space -/

/-- The linear symmetry space of a subset `ℳ ⊆ ℝ^d` for an `m × d` linear layer: all weight
perturbations `U` satisfying `U *ᵥ x = 0` for every `x ∈ ℳ`. -/
def symmetrySpace (m : ℕ) {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    Submodule ℝ (Matrix (Fin m) (Fin d) ℝ) where
  carrier := {U | ∀ x ∈ ℳ, U.mulVec x = 0}
  zero_mem' x _ := Matrix.zero_mulVec x
  add_mem' {U V} hU hV x hx := by
    rw [Matrix.add_mulVec, hU x hx, hV x hx, add_zero]
  smul_mem' c {U} hU x hx := by
    rw [Matrix.smul_mulVec, hU x hx, smul_zero]

/-- Membership characterization for `symmetrySpace`. -/
@[grind =]
theorem mem_symmetrySpace_iff {m d : ℕ} {ℳ : Set (Fin d → ℝ)}
    {U : Matrix (Fin m) (Fin d) ℝ} :
    U ∈ symmetrySpace m ℳ ↔ ∀ x ∈ ℳ, U.mulVec x = 0 :=
  Iff.rfl

/-- Annihilating `ℳ` under left matrix multiplication is equivalent to annihilating its linear
span `Submodule.span ℝ ℳ`. -/
theorem mem_symmetrySpace_iff_forall_span {m d : ℕ} {ℳ : Set (Fin d → ℝ)}
    {U : Matrix (Fin m) (Fin d) ℝ} :
    U ∈ symmetrySpace m ℳ ↔ ∀ x ∈ Submodule.span ℝ ℳ, U.mulVec x = 0 := by
  refine ⟨fun hU x hx ↦ ?_, fun h x hx ↦ h x (Submodule.subset_span hx)⟩
  induction hx using Submodule.span_induction with
  | mem y hy => exact hU y hy
  | zero => exact Matrix.mulVec_zero U
  | add u v _ _ ihu ihv => rw [Matrix.mulVec_add, ihu, ihv, add_zero]
  | smul a u _ ihu => rw [Matrix.mulVec_smul, ihu, smul_zero]

/-- Replacing `ℳ` by its linear span leaves `symmetrySpace` unchanged. -/
theorem symmetrySpace_eq_symmetrySpace_span (m : ℕ) {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    symmetrySpace m ℳ = symmetrySpace m (Submodule.span ℝ ℳ : Set (Fin d → ℝ)) := by
  ext U
  exact mem_symmetrySpace_iff_forall_span

private noncomputable def symmetrySpaceQuotientEquiv (m : ℕ) {d : ℕ}
    (ℳ : Set (Fin d → ℝ)) :
    symmetrySpace m ℳ ≃ₗ[ℝ]
      (Fin m → ((Fin d → ℝ) ⧸ Submodule.span ℝ ℳ) →ₗ[ℝ] ℝ) where
  toFun U i :=
    Submodule.liftQ (Submodule.span ℝ ℳ)
      { toFun := fun x ↦ (U.1.mulVec x) i
        map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun c x ↦ by simp [Matrix.mulVec_smul] }
      (fun x hx ↦ by
        simp [mem_symmetrySpace_iff_forall_span.mp U.2 x hx])
  map_add' U V := by
    ext i j
    simp [Matrix.add_mulVec]
  map_smul' c U := by
    ext i j
    simp [Matrix.smul_mulVec]
  invFun f :=
    ⟨Matrix.of fun i j ↦
      f i ((Submodule.span ℝ ℳ).mkQ (Pi.single j 1)), by
      intro x hx
      ext i
      have hsingle : ∀ y : Fin d → ℝ,
          ((Matrix.of fun r c ↦
              f r ((Submodule.span ℝ ℳ).mkQ (Pi.single c 1))).mulVec y) i =
            f i ((Submodule.span ℝ ℳ).mkQ y) := by
        intro y
        have hy : y = ∑ j : Fin d, y j • Pi.single j (1 : ℝ) := by
          ext k
          simp [Pi.single_apply]
        conv_rhs => rw [hy]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply,
          map_sum, map_smul, smul_eq_mul, mul_comm]
      rw [hsingle x]
      have hmk : (Submodule.span ℝ ℳ).mkQ x = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hx)
      simp [hmk]⟩
  left_inv U := by
    ext i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  right_inv f := by
    ext i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The linear symmetry space has dimension `m * (d - finrank (span ℝ ℳ))`. -/
theorem finrank_symmetrySpace (m : ℕ) {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    Module.finrank ℝ (symmetrySpace m ℳ) =
      m * (d - Module.finrank ℝ (Submodule.span ℝ ℳ)) := by
  let S := Submodule.span ℝ ℳ
  have h1 : Module.finrank ℝ (symmetrySpace m ℳ) =
      Module.finrank ℝ (Fin m → ((Fin d → ℝ) ⧸ S) →ₗ[ℝ] ℝ) :=
    (symmetrySpaceQuotientEquiv m ℳ).finrank_eq
  rw [h1, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  congr 1
  rw [Module.finrank_linearMap_self]
  have hq := Submodule.finrank_quotient_add_finrank S
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hq
  dsimp only [S] at hq ⊢
  omega

/-! ### Zero-Loss Manifold and Free Action -/

/-- The zero-loss manifold of weight matrices realizing the same outputs on `ℳ` as a teacher
matrix `W_star`. -/
def zeroLossManifold {m d : ℕ} (W_star : Matrix (Fin m) (Fin d) ℝ)
    (ℳ : Set (Fin d → ℝ)) : Set (Matrix (Fin m) (Fin d) ℝ) :=
  {W | ∀ x ∈ ℳ, W.mulVec x = W_star.mulVec x}

/-- Membership characterization for `zeroLossManifold`. -/
@[grind =]
theorem mem_zeroLossManifold_iff {m d : ℕ} {W_star W : Matrix (Fin m) (Fin d) ℝ}
    {ℳ : Set (Fin d → ℝ)} :
    W ∈ zeroLossManifold W_star ℳ ↔ ∀ x ∈ ℳ, W.mulVec x = W_star.mulVec x :=
  Iff.rfl

/-- The symmetry space acts freely by right addition on the zero-loss manifold. -/
theorem symmetrySpace_free_action {m d : ℕ} (W_star : Matrix (Fin m) (Fin d) ℝ)
    (ℳ : Set (Fin d → ℝ)) {U W : Matrix (Fin m) (Fin d) ℝ}
    (hU : U ∈ symmetrySpace m ℳ) (hW : W ∈ zeroLossManifold W_star ℳ) :
    W + U ∈ zeroLossManifold W_star ℳ ∧ (W + U = W → U = 0) := by
  refine ⟨fun x hx ↦ ?_, fun h ↦ add_eq_left.mp h⟩
  rw [Matrix.add_mulVec, hW x hx, hU x hx, add_zero]

/-- The symmetry space acts transitively (and uniquely) on the zero-loss manifold. -/
theorem symmetrySpace_transitive_action {m d : ℕ} (W_star : Matrix (Fin m) (Fin d) ℝ)
    (ℳ : Set (Fin d → ℝ)) {W₁ W₂ : Matrix (Fin m) (Fin d) ℝ}
    (hW₁ : W₁ ∈ zeroLossManifold W_star ℳ)
    (hW₂ : W₂ ∈ zeroLossManifold W_star ℳ) :
    ∃! U ∈ symmetrySpace m ℳ, W₁ + U = W₂ := by
  refine ⟨W₂ - W₁, ⟨fun x hx ↦ ?_, add_sub_cancel W₁ W₂⟩, ?_⟩
  · rw [Matrix.sub_mulVec, hW₂ x hx, hW₁ x hx, sub_self]
  · rintro U ⟨_, rfl⟩
    exact (add_sub_cancel_left W₁ U).symm

/-- The zero-loss manifold equals the additive translate `W_star + symmetrySpace m ℳ`. -/
theorem zeroLossManifold_eq_translate {m d : ℕ} (W_star : Matrix (Fin m) (Fin d) ℝ)
    (ℳ : Set (Fin d → ℝ)) :
    zeroLossManifold W_star ℳ =
      (fun U ↦ W_star + U) '' (symmetrySpace m ℳ) := by
  ext W
  constructor
  · intro hW
    refine ⟨W - W_star, fun x hx ↦ ?_, add_sub_cancel W_star W⟩
    rw [Matrix.sub_mulVec, hW x hx, sub_self]
  · rintro ⟨U, hU, rfl⟩ x hx
    rw [Matrix.add_mulVec, hU x hx, add_zero]

/-- The zero-loss manifold packaged as an `AffineSubspace` with direction `symmetrySpace m ℳ`. -/
def zeroLossAffineSubspace {m d : ℕ} (W_star : Matrix (Fin m) (Fin d) ℝ)
    (ℳ : Set (Fin d → ℝ)) :
    AffineSubspace ℝ (Matrix (Fin m) (Fin d) ℝ) :=
  AffineSubspace.mk' W_star (symmetrySpace m ℳ)

/-- Definitional expansion of `zeroLossAffineSubspace`. -/
lemma zeroLossAffineSubspace_def {m d : ℕ} (W_star : Matrix (Fin m) (Fin d) ℝ)
    (ℳ : Set (Fin d → ℝ)) :
    zeroLossAffineSubspace W_star ℳ = AffineSubspace.mk' W_star (symmetrySpace m ℳ) := by
  unfold zeroLossAffineSubspace
  rfl

/-- The underlying point set of `zeroLossAffineSubspace` is `zeroLossManifold`. -/
@[simp, grind =]
theorem coe_zeroLossAffineSubspace {m d : ℕ} (W_star : Matrix (Fin m) (Fin d) ℝ)
    (ℳ : Set (Fin d → ℝ)) :
    (zeroLossAffineSubspace W_star ℳ : Set (Matrix (Fin m) (Fin d) ℝ)) =
      zeroLossManifold W_star ℳ := by
  ext W
  rw [zeroLossAffineSubspace, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    zeroLossManifold_eq_translate]
  constructor
  · intro hsub
    exact ⟨W - W_star, hsub, add_sub_cancel W_star W⟩
  · rintro ⟨U, hU, rfl⟩
    rw [add_sub_cancel_left]
    exact hU

/-- The direction submodule of `zeroLossAffineSubspace` is `symmetrySpace m ℳ`. -/
@[simp]
theorem direction_zeroLossAffineSubspace {m d : ℕ} (W_star : Matrix (Fin m) (Fin d) ℝ)
    (ℳ : Set (Fin d → ℝ)) :
    (zeroLossAffineSubspace W_star ℳ).direction = symmetrySpace m ℳ := by
  rw [zeroLossAffineSubspace_def, AffineSubspace.direction_mk']

/-- Membership characterization for `zeroLossAffineSubspace`. -/
lemma mem_zeroLossAffineSubspace_iff {m d : ℕ} {W_star W : Matrix (Fin m) (Fin d) ℝ}
    {ℳ : Set (Fin d → ℝ)} :
    W ∈ zeroLossAffineSubspace W_star ℳ ↔ W ∈ zeroLossManifold W_star ℳ := by
  rw [← SetLike.mem_coe, coe_zeroLossAffineSubspace]

/-- The codimension of the zero-loss subspace in `ℝ^{m × d}` equals
`m * finrank (span ℝ ℳ)`. -/
theorem codim_zeroLossSubspace (m : ℕ) {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    m * d - Module.finrank ℝ (symmetrySpace m ℳ) =
      m * Module.finrank ℝ (Submodule.span ℝ ℳ) := by
  rw [finrank_symmetrySpace]
  have hle : Module.finrank ℝ (Submodule.span ℝ ℳ) ≤ d := by
    have h := Submodule.finrank_le (Submodule.span ℝ ℳ)
    simpa [Module.finrank_fintype_fun_eq_card] using h
  rw [Nat.mul_sub_left_distrib]
  have hmul : m * Module.finrank ℝ (Submodule.span ℝ ℳ) ≤ m * d :=
    Nat.mul_le_mul_left m hle
  omega

/-! ### Multi-Layer Network Symmetry Invariance -/

/-- Any perturbation `U ∈ symmetrySpace m ℳ` leaves every downstream composition `ℓ ∘ g`
unchanged on inputs `x ∈ ℳ`. -/
theorem multilayer_network_symmetry_invariance {m d : ℕ} {α : Type*}
    (g : (Fin m → ℝ) → α) (ℓ : α → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    {ℳ : Set (Fin d → ℝ)} {U : Matrix (Fin m) (Fin d) ℝ}
    (hU : U ∈ symmetrySpace m ℳ) {x : Fin d → ℝ} (hx : x ∈ ℳ) :
    ℓ (g ((W + U).mulVec x)) = ℓ (g (W.mulVec x)) := by
  rw [Matrix.add_mulVec, hU x hx, add_zero]

/-! ### Homogeneous Coordinates and Affine Symmetry Space -/

/-- Homogeneous lift `x ↦ [x, 1] ∈ ℝ^{d + 1}` appending a trailing coordinate `1`. -/
def homogLift {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc x 1

/-- Definitional expansion of `homogLift`. -/
lemma homogLift_def {d : ℕ} (x : Fin d → ℝ) :
    homogLift x = Fin.snoc x 1 := by
  unfold homogLift
  rfl

/-- The initial `d` coordinates of `homogLift x` recover `x`. -/
@[simp, grind =]
theorem homogLift_castSucc {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    homogLift x i.castSucc = x i := by
  simp [homogLift]

/-- The final coordinate of `homogLift x` is `1`. -/
@[simp, grind =]
theorem homogLift_last {d : ℕ} (x : Fin d → ℝ) :
    homogLift x (Fin.last d) = 1 := by
  simp [homogLift]

/-- Image of a subset `ℳ ⊆ ℝ^d` under `homogLift`. -/
def homogLiftSet {d : ℕ} (ℳ : Set (Fin d → ℝ)) : Set (Fin (d + 1) → ℝ) :=
  homogLift '' ℳ

/-- Membership characterization for `homogLiftSet`. -/
@[grind =]
theorem mem_homogLiftSet_iff {d : ℕ} {ℳ : Set (Fin d → ℝ)} {y : Fin (d + 1) → ℝ} :
    y ∈ homogLiftSet ℳ ↔ ∃ x ∈ ℳ, homogLift x = y :=
  Iff.rfl

/-- The affine symmetry space of `ℳ ⊆ ℝ^d`: all weight-bias perturbations `(U, c)` satisfying
`U *ᵥ x + c = 0` for every `x ∈ ℳ`. -/
def affineSymmetrySpace (m : ℕ) {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    Submodule ℝ (Matrix (Fin m) (Fin d) ℝ × (Fin m → ℝ)) where
  carrier := {p | ∀ x ∈ ℳ, p.1.mulVec x + p.2 = 0}
  zero_mem' x _ := by simp
  add_mem' {p q} hp hq x hx := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mulVec]
    rw [← add_assoc, add_right_comm (p.1.mulVec x), hp x hx, zero_add, hq x hx]
  smul_mem' a {p} hp x hx := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mulVec, ← smul_add,
      hp x hx, smul_zero]

/-- Membership characterization for `affineSymmetrySpace`. -/
@[grind =]
theorem mem_affineSymmetrySpace_iff {m d : ℕ} {ℳ : Set (Fin d → ℝ)}
    {p : Matrix (Fin m) (Fin d) ℝ × (Fin m → ℝ)} :
    p ∈ affineSymmetrySpace m ℳ ↔ ∀ x ∈ ℳ, p.1.mulVec x + p.2 = 0 :=
  Iff.rfl

private def augmentMatrix {m d : ℕ} (U : Matrix (Fin m) (Fin d) ℝ)
    (c : Fin m → ℝ) : Matrix (Fin m) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (c i) (fun k ↦ U i k) j

private theorem augmentMatrix_mulVec_homogLift {m d : ℕ}
    (U : Matrix (Fin m) (Fin d) ℝ) (c : Fin m → ℝ) (x : Fin d → ℝ) :
    (augmentMatrix U c).mulVec (homogLift x) = U.mulVec x + c := by
  ext i
  simp only [Matrix.mulVec, dotProduct, augmentMatrix, Matrix.of_apply,
    Fin.sum_univ_castSucc, Fin.lastCases_castSucc, homogLift_castSucc,
    Fin.lastCases_last, homogLift_last, mul_one, Pi.add_apply]

/-- Linear equivalence `(U, c) ↦ [U, c]` between the affine symmetry space of `ℳ` and the
linear symmetry space of `homogLiftSet ℳ` in homogeneous coordinates. -/
def affineSymmetrySpaceEquiv (m : ℕ) {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    affineSymmetrySpace m ℳ ≃ₗ[ℝ] symmetrySpace m (homogLiftSet ℳ) where
  toFun p :=
    ⟨augmentMatrix p.1.1 p.1.2, by
      rintro _ ⟨x, hx, rfl⟩
      rw [augmentMatrix_mulVec_homogLift]
      exact p.2 x hx⟩
  map_add' p q := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;>
      simp [augmentMatrix]
  map_smul' a p := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;>
      simp [augmentMatrix]
  invFun W :=
    ⟨(Matrix.of fun i k ↦ W.1 i k.castSucc, fun i ↦ W.1 i (Fin.last d)), by
      intro x hx
      have hW := W.2 (homogLift x) ⟨x, hx, rfl⟩
      have haug : augmentMatrix (Matrix.of fun i k ↦ W.1 i k.castSucc)
          (fun i ↦ W.1 i (Fin.last d)) = W.1 := by
        ext i j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [augmentMatrix]
      rw [← haug, augmentMatrix_mulVec_homogLift] at hW
      exact hW⟩
  left_inv p := by
    ext i j <;> simp [augmentMatrix]
  right_inv W := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [augmentMatrix]

/-- Underlying matrix of `affineSymmetrySpaceEquiv m ℳ p`. -/
@[simp]
theorem affineSymmetrySpaceEquiv_apply_val {m d : ℕ} {ℳ : Set (Fin d → ℝ)}
    (p : affineSymmetrySpace m ℳ) :
    (affineSymmetrySpaceEquiv m ℳ p : Matrix (Fin m) (Fin (d + 1)) ℝ) =
      Matrix.of fun i j ↦ Fin.lastCases (p.1.2 i) (fun k ↦ p.1.1 i k) j := by
  unfold affineSymmetrySpaceEquiv
  rfl

/-- Underlying `(U, c)` pair of `(affineSymmetrySpaceEquiv m ℳ).symm W`. -/
@[simp]
theorem affineSymmetrySpaceEquiv_symm_apply_val {m d : ℕ} {ℳ : Set (Fin d → ℝ)}
    (W : symmetrySpace m (homogLiftSet ℳ)) :
    ((affineSymmetrySpaceEquiv m ℳ).symm W : Matrix (Fin m) (Fin d) ℝ × (Fin m → ℝ)) =
      (Matrix.of fun i k ↦ W.1 i k.castSucc, fun i ↦ W.1 i (Fin.last d)) := by
  unfold affineSymmetrySpaceEquiv
  rfl

private def zeroSnocLinearMap (d : ℕ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun v := Fin.snoc v 0
  map_add' u v := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
  map_smul' c v := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp

private theorem zeroSnocLinearMap_injective (d : ℕ) :
    Function.Injective (zeroSnocLinearMap d) := by
  intro u v h
  ext k
  have hk := congr_fun h k.castSucc
  simpa [zeroSnocLinearMap] using hk

private theorem homogLift_sub_homogLift {d : ℕ} (x x₀ : Fin d → ℝ) :
    homogLift x - homogLift x₀ = zeroSnocLinearMap d (x - x₀) := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [zeroSnocLinearMap]

private theorem vectorSpan_eq_span_vadd_neg {d : ℕ} {ℳ : Set (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ ℳ) :
    vectorSpan ℝ ℳ = Submodule.span ℝ ((-x₀) +ᵥ ℳ) := by
  rw [← vectorSpan_vadd ℝ ℳ (-x₀), vectorSpan_def]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  · refine Submodule.span_le.mpr ?_
    intro y hy
    apply Submodule.subset_span
    refine ⟨y, hy, 0, ⟨x₀, hx₀, neg_add_cancel x₀⟩, ?_⟩
    simp

/-- Lifting a nonempty subset `ℳ ⊆ ℝ^d` into homogeneous coordinates `ℝ^{d + 1}` increases the
dimension of its linear span to `finrank (vectorSpan ℝ ℳ) + 1`. -/
theorem finrank_span_homogLiftSet {d : ℕ} {ℳ : Set (Fin d → ℝ)} (hne : ℳ.Nonempty) :
    Module.finrank ℝ (Submodule.span ℝ (homogLiftSet ℳ)) =
      Module.finrank ℝ (vectorSpan ℝ ℳ) + 1 := by
  rcases hne with ⟨x₀, hx₀⟩
  let ℳ₀ : Set (Fin d → ℝ) := (-x₀) +ᵥ ℳ
  let L₂ : Submodule ℝ (Fin (d + 1) → ℝ) :=
    Submodule.map (zeroSnocLinearMap d) (Submodule.span ℝ ℳ₀)
  have hspan_eq : Submodule.span ℝ (homogLiftSet ℳ) =
      L₂ ⊔ Submodule.span ℝ {homogLift x₀} := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      have hdecomp : homogLift x =
          zeroSnocLinearMap d (-x₀ + x) + homogLift x₀ := by
        rw [neg_add_eq_sub, ← homogLift_sub_homogLift, sub_add_cancel]
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ (Submodule.mem_span_singleton_self _)
      exact Submodule.mem_map_of_mem
        (Submodule.subset_span ⟨x, hx, rfl⟩)
    · refine sup_le ?_ ?_
      · rw [Submodule.map_le_iff_le_comap]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hx, rfl⟩
        change zeroSnocLinearMap d (-x₀ + x) ∈ Submodule.span ℝ (homogLiftSet ℳ)
        rw [neg_add_eq_sub, ← homogLift_sub_homogLift]
        exact Submodule.sub_mem _
          (Submodule.subset_span ⟨x, hx, rfl⟩)
          (Submodule.subset_span ⟨x₀, hx₀, rfl⟩)
      · exact Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr
            (Submodule.subset_span ⟨x₀, hx₀, rfl⟩))
  have hnotmem : homogLift x₀ ∉ L₂ := by
    intro hmem
    rcases Submodule.mem_map.mp hmem with ⟨v, _, hv⟩
    have hlast := congr_fun hv (Fin.last d)
    simp [zeroSnocLinearMap] at hlast
  have hL₂ : Module.finrank ℝ L₂ = Module.finrank ℝ (Submodule.span ℝ ℳ₀) :=
    (Submodule.equivMapOfInjective (zeroSnocLinearMap d)
      (zeroSnocLinearMap_injective d) (Submodule.span ℝ ℳ₀)).finrank_eq.symm
  rw [hspan_eq, Submodule.finrank_sup_span_singleton hnotmem, hL₂,
    ← vectorSpan_eq_span_vadd_neg hx₀]

/-- For any nonempty dataset `ℳ ⊆ ℝ^d`, the affine symmetry space has dimension
`m * (d - finrank (vectorSpan ℝ ℳ))`. -/
theorem finrank_affineSymmetrySpace (m : ℕ) {d : ℕ} (ℳ : Set (Fin d → ℝ))
    (hne : ℳ.Nonempty) :
    Module.finrank ℝ (affineSymmetrySpace m ℳ) =
      m * (d - Module.finrank ℝ (vectorSpan ℝ ℳ)) := by
  rw [(affineSymmetrySpaceEquiv m ℳ).finrank_eq,
    finrank_symmetrySpace, finrank_span_homogLiftSet hne,
    Nat.add_sub_add_right]

end Papers.arxiv_2603_27432
