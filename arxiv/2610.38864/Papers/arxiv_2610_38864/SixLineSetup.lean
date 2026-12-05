module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AllEven.Defs
public import PaperLib.Geometry.Euclidean.AllEven.Basic
public import PaperLib.Geometry.Euclidean.AllEven.Obstructions
public import Papers.arxiv_2610_38864.RigidityReduction

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Six-Line Rigidity Reduction Setup and the Four-Line Case

Formalization of the Section 8 vertical-fiber coordinate setup and the $k = 4$ exclusion of
Kalmanovich and Nivasch, *"All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$"*
(`arXiv:2610.38864v1`, `AE_paper_v4.tex`, lines 873–885), verified
under standard Lean axioms on canonical `EuclideanGeometry` carriers:

* **Vertical fiber sets (`verticalFiberSet`)**: finite subsets of $\mathbb{R}^3$ organized into
  vertical fibers above a finite planar base $P \subset \mathbb{R}^2$, together with base affine
  transport (`liftBaseAffineEquiv`, `verticalFiberSet_map_base_affineEquiv`,
  `isLineAllEven_verticalFiberSet_map_base_affineEquiv`).
* **Lifting singly-determined directions (`singlyDetermines_verticalFiberSet_of_base`)**: if a
  planar base $P$ singly determines a direction and every fiber is nonempty, then the extremal pair
  between the two spanning fibers singly determines a spatial direction, obstructing
  `IsLineAllEven`.
* **Coordinate reduction (`exists_verticalFiberSet_of_not_isHeightRigid`)**: any non-height-rigid
  planar all-even set $A$ with a direction of line-projection count at most $6$ admits an affine
  image of an admissible non-coplanar spatial lift equal to `verticalFiberSet P T` over a
  non-collinear base $P$ of size $4$ or $6$ with no singly-determined directions.
* **Four-line exclusion (`four_noncollinear_exists_singlyDetermines`,
  `isHeightRigid_of_lineProjectionCount_eq_four`)**: every four-point non-collinear planar set
  singly determines at least one direction, so every planar all-even set having a direction with
  four parallel lines is height-rigid.
-/

public section

open scoped LinearAlgebra.Projectivization RealInnerProductSpace

namespace Papers.arxiv_2610_38864

open EuclideanGeometry

/-! ### Planar Coordinate Projection Helpers -/

private noncomputable def projBase :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0, x 1]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

@[simp]
private theorem projBase_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    projBase x 0 = x 0 :=
  rfl

@[simp]
private theorem projBase_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    projBase x 1 = x 1 :=
  rfl

@[simp]
private theorem projBase_liftPoint (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    projBase (liftPoint p t) = p := by
  ext i; fin_cases i <;> rfl

@[simp]
private theorem liftPoint_projBase (x : EuclideanSpace ℝ (Fin 3)) :
    liftPoint (projBase x) (x 2) = x := by
  ext i; fin_cases i <;> rfl

private theorem liftPoint_add (p q : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    liftPoint (p + q) (s + t) = liftPoint p s + liftPoint q t := by
  ext i; fin_cases i <;> rfl

private theorem liftPoint_sub (p q : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    liftPoint (p - q) (s - t) = liftPoint p s - liftPoint q t := by
  ext i; fin_cases i <;> rfl

private theorem liftPoint_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    liftPoint (c • p) (c * t) = c • liftPoint p t := by
  ext i; fin_cases i <;> rfl

/-! ### Vertical Fiber Sets and Base Affine Transport -/

/-- The finite subset of $\mathbb{R}^3$ obtained by placing the vertical fiber
$\{(p_0, p_1, t) \mid t \in T(p)\}$ above each planar base point $p \in P$. -/
noncomputable def verticalFiberSet (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact P.biUnion fun p ↦ (T p).image (liftPoint p)

/-- Definitional unfolding of `verticalFiberSet`. -/
theorem verticalFiberSet_def (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ) :
    verticalFiberSet P T = by
      classical
      exact P.biUnion fun p ↦ (T p).image (liftPoint p) := by
  rfl

/-- Membership characterization for `verticalFiberSet`. -/
@[simp, grind =]
theorem mem_verticalFiberSet_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ verticalFiberSet P T ↔ ∃ p ∈ P, ∃ t ∈ T p, liftPoint p t = x := by
  classical
  simp only [verticalFiberSet_def, Finset.mem_biUnion, Finset.mem_image]

/-- The cardinality of `verticalFiberSet P T` equals the sum of fiber cardinalities over $P$. -/
theorem card_verticalFiberSet (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ) :
    (verticalFiberSet P T).card = ∑ p ∈ P, (T p).card := by
  classical
  rw [verticalFiberSet_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ ↦ Finset.card_image_of_injective _ fun t₁ t₂ h ↦ ?_
    exact (liftPoint_injective h).2
  · intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Finset.mem_image.mp hx₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨t₂, _, h⟩
    exact hne (liftPoint_injective h.symm).1

/-- If $P$ is nonempty and every fiber over $P$ is nonempty, `verticalFiberSet P T` is nonempty. -/
theorem verticalFiberSet_nonempty {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hP : P.Nonempty) (hT : ∀ p ∈ P, (T p).Nonempty) :
    (verticalFiberSet P T).Nonempty := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨t, ht⟩ := hT p hp
  exact ⟨liftPoint p t, mem_verticalFiberSet_iff.mpr ⟨p, hp, t, ht, rfl⟩⟩

private noncomputable def liftBaseLinearEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := liftPoint (e (projBase x)) (x 2)
  map_add' x y := by rw [map_add, map_add, PiLp.add_apply, liftPoint_add]
  map_smul' c x := by
    rw [map_smul, map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, liftPoint_smul]
  invFun y := liftPoint (e.symm (projBase y)) (y 2)
  left_inv x := by simp
  right_inv y := by simp

/-- Spatial affine equivalence lifting a planar affine equivalence $\varphi$ on the first two
coordinates while preserving the vertical coordinate $x_2$. -/
noncomputable def liftBaseAffineEquiv
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toEquiv :=
    { toFun := fun x ↦ liftPoint (φ (projBase x)) (x 2)
      invFun := fun y ↦ liftPoint (φ.symm (projBase y)) (y 2)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp }
  linear := liftBaseLinearEquiv φ.linear
  map_vadd' p v := by
    change liftPoint (φ (projBase (v + p))) ((v + p) 2) =
      liftPoint (φ.linear (projBase v)) (v 2) + liftPoint (φ (projBase p)) (p 2)
    have hvadd : φ (projBase v + projBase p) = φ.linear (projBase v) + φ (projBase p) :=
      φ.map_vadd (projBase p) (projBase v)
    rw [map_add, hvadd, PiLp.add_apply, liftPoint_add]

@[simp]
theorem liftBaseAffineEquiv_liftPoint
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    liftBaseAffineEquiv φ (liftPoint p t) = liftPoint (φ p) t := by
  change liftPoint (φ (projBase (liftPoint p t))) ((liftPoint p t) 2) = liftPoint (φ p) t
  simp

/-- Transporting a vertical fiber set by a planar affine equivalence on the base transforms $(P, T)$
to $(\varphi(P), T \circ \varphi^{-1})$. -/
theorem verticalFiberSet_map_base_affineEquiv
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ) :
    (verticalFiberSet P T).map (liftBaseAffineEquiv φ).toEquiv.toEmbedding =
      verticalFiberSet (P.map φ.toEquiv.toEmbedding) (fun q ↦ T (φ.symm q)) := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv,
    mem_verticalFiberSet_iff]
  constructor
  · rintro ⟨x, ⟨p, hp, t, ht, rfl⟩, rfl⟩
    rw [liftBaseAffineEquiv_liftPoint]
    exact ⟨φ p, ⟨p, hp, rfl⟩, t, by simpa using ht, rfl⟩
  · rintro ⟨q, ⟨p, hp, rfl⟩, t, ht, rfl⟩
    refine ⟨liftPoint p t, ⟨p, hp, t, by simpa using ht, rfl⟩, ?_⟩
    exact liftBaseAffineEquiv_liftPoint φ p t

/-- Line-all-evenness of a vertical fiber set is invariant under affine equivalences of the base. -/
theorem isLineAllEven_verticalFiberSet_map_base_affineEquiv
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ) :
    IsLineAllEven (verticalFiberSet (P.map φ.toEquiv.toEmbedding) (fun q ↦ T (φ.symm q))) ↔
      IsLineAllEven (verticalFiberSet P T) := by
  rw [← verticalFiberSet_map_base_affineEquiv]
  exact isLineAllEven_map_affineEquiv (liftBaseAffineEquiv φ) (verticalFiberSet P T)

/-! ### Lifting Singly-Determined Directions from the Planar Base -/

/-- If every fiber over $P$ is nonempty and $P$ singly determines a planar direction $\ell$, then
`verticalFiberSet P T` singly determines a spatial direction in $\mathbb{P}(\mathbb{R}^3)$. -/
theorem singlyDetermines_verticalFiberSet_of_base
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hT : ∀ p ∈ P, (T p).Nonempty) {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : SinglyDetermines P ℓ) :
    ∃ ℓ_hat : ℙ ℝ (EuclideanSpace ℝ (Fin 3)), SinglyDetermines (verticalFiberSet P T) ℓ_hat := by
  rcases singlyDetermines_iff.mp hℓ with ⟨p, hp, q, hq, hpq, rfl, huniq⟩
  let z_min : ℝ := (T p).min' (hT p hp)
  let z_max : ℝ := (T q).max' (hT q hq)
  let q_hat : EuclideanSpace ℝ (Fin 3) := liftPoint p z_min
  let r_hat : EuclideanSpace ℝ (Fin 3) := liftPoint q z_max
  have hq_mem : q_hat ∈ verticalFiberSet P T :=
    mem_verticalFiberSet_iff.mpr ⟨p, hp, z_min, Finset.min'_mem (T p) (hT p hp), rfl⟩
  have hr_mem : r_hat ∈ verticalFiberSet P T :=
    mem_verticalFiberSet_iff.mpr ⟨q, hq, z_max, Finset.max'_mem (T q) (hT q hq), rfl⟩
  have hqr_ne : q_hat ≠ r_hat := fun h ↦ hpq (liftPoint_injective h).1
  refine ⟨Projectivization.mk ℝ (r_hat - q_hat) (sub_ne_zero.mpr hqr_ne.symm),
    singlyDetermines_iff.mpr ⟨q_hat, hq_mem, r_hat, hr_mem, hqr_ne, rfl, ?_⟩⟩
  intro x hx y hy hxy hmk
  rcases mem_verticalFiberSet_iff.mp hx with ⟨p', hp', z', hz', rfl⟩
  rcases mem_verticalFiberSet_iff.mp hy with ⟨q', hq', w', hw', rfl⟩
  rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at hmk
  rcases hmk with ⟨c, hc, hvec⟩
  have hbase_vec : q' - p' = c • (q - p) := by
    have hproj := congrArg projBase hvec
    simpa [r_hat, q_hat, map_sub, map_smul] using hproj
  have hcoord2 : w' - z' = c * (z_max - z_min) := by
    have h2 := congrArg (· (2 : Fin 3)) hvec
    simpa [r_hat, q_hat] using h2
  have hpq' : p' ≠ q' := by
    intro heq
    rw [heq, sub_self, eq_comm, smul_eq_zero] at hbase_vec
    exact hpq.symm (sub_eq_zero.mp (hbase_vec.resolve_left hc))
  have hmk_base :
      Projectivization.mk ℝ (q' - p') (sub_ne_zero.mpr hpq'.symm) =
        Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm) :=
    (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mpr ⟨c, hc, hbase_vec⟩
  rcases huniq p' hp' q' hq' hpq' hmk_base with ⟨hp'_eq, hq'_eq⟩ | ⟨hp'_eq, hq'_eq⟩
  · subst p'; subst q'
    have hc1 : c = 1 := by
      have hdiff : (1 - c) • (q - p) = 0 := by rw [sub_smul, one_smul, ← hbase_vec, sub_self]
      have h0 := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hpq.symm)
      linarith
    have hz_le : z_min ≤ z' := Finset.min'_le (T p) z' hz'
    have hw_le : w' ≤ z_max := Finset.le_max' (T q) w' hw'
    rw [hc1, one_mul] at hcoord2
    exact Or.inl ⟨congrArg (liftPoint p) (by linarith), congrArg (liftPoint q) (by linarith)⟩
  · subst p'; subst q'
    have hcn1 : c = -1 := by
      have hdiff : (1 + c) • (q - p) = 0 := by
        rw [add_smul, one_smul, ← hbase_vec, sub_add_sub_cancel, sub_self]
      have h0 := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hpq.symm)
      linarith
    have hz_le : z' ≤ z_max := Finset.le_max' (T q) z' hz'
    have hw_le : z_min ≤ w' := Finset.min'_le (T p) w' hw'
    rw [hcn1, neg_one_mul] at hcoord2
    exact Or.inr ⟨congrArg (liftPoint q) (by linarith), congrArg (liftPoint p) (by linarith)⟩

/-- If every fiber over $P$ is nonempty and $P$ singly determines a planar direction, then
`verticalFiberSet P T` is not line-all-even. -/
theorem not_isLineAllEven_verticalFiberSet_of_singlyDetermines
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hT : ∀ p ∈ P, (T p).Nonempty) {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : SinglyDetermines P ℓ) :
    ¬ IsLineAllEven (verticalFiberSet P T) := by
  obtain ⟨ℓ_hat, hℓ_hat⟩ := singlyDetermines_verticalFiberSet_of_base hT hℓ
  exact hℓ_hat.not_isLineAllEven

/-! ### Section 8 Coordinate Reduction to Vertical Fibers -/

/-- If `verticalFiberSet P T` affinely spans $\mathbb{R}^3$, then its planar base $P$ is
non-collinear. -/
theorem noncollinear_base_of_affineSpan_verticalFiberSet_eq_top
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hspan : affineSpan ℝ (verticalFiberSet P T : Set (EuclideanSpace ℝ (Fin 3))) = ⊤) :
    ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have hne_fib : (verticalFiberSet P T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    simp [hempty] at hspan
  obtain ⟨x₀, hx₀⟩ := hne_fib
  obtain ⟨p₀, hp₀, _, _, _⟩ := mem_verticalFiberSet_iff.mp hx₀
  have hP_ne : (P : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨p₀, hp₀⟩
  have hmap_top :
      (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))).map projBase.toAffineMap = ⊤ := by
    rw [eq_top_iff]
    intro q _
    exact ⟨liftPoint q 0, trivial, projBase_liftPoint q 0⟩
  have hsub :
      projBase.toAffineMap '' (verticalFiberSet P T : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases mem_verticalFiberSet_iff.mp hx with ⟨p, hp, t, _, rfl⟩
    change projBase (liftPoint p t) ∈ (P : Set (EuclideanSpace ℝ (Fin 2)))
    simpa using hp
  have hP_span : affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    rw [← top_le_iff, ← hmap_top, ← hspan, AffineSubspace.map_span]
    exact affineSpan_mono ℝ hsub
  have hvec_top : vectorSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hP_span
  have hdim_le : Module.finrank ℝ (vectorSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) ≤ 1 :=
    collinear_iff_finrank_le_one.mp hcol
  rw [hvec_top, finrank_top, finrank_euclideanSpace_fin] at hdim_le
  omega

private theorem lineProjectionCount_le_card_sub_one_of_mem_secantDirections
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))}
    (hsec : ℓ ∈ secantDirections A) :
    lineProjectionCount A ℓ ≤ A.card - 1 := by
  classical
  rcases mem_secantDirections_iff.mp hsec with ⟨p, hp, q, hq, hpq, hmk⟩
  have heq : ℓ.submodule.mkQ p = ℓ.submodule.mkQ q :=
    (mkQ_eq_iff_projectivization_mk_eq p q hpq ℓ).mpr hmk
  have himg :
      ℓ.submodule.mkQ '' (A : Set (EuclideanSpace ℝ (Fin 2))) =
        ℓ.submodule.mkQ '' ((A.erase q : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxq : x = q
      · subst hxq
        exact ⟨p, ⟨hpq, hp⟩, heq⟩
      · exact ⟨x, ⟨hxq, hx⟩, rfl⟩
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [lineProjectionCount_def, himg]
  exact (Set.ncard_image_le (A.erase q).finite_toSet).trans
    ((Set.ncard_coe_finset (A.erase q)).trans_le (by rw [Finset.card_erase_of_mem hq]))

/-- Every planar all-even set having a direction of line-projection count at most $k$ also has a
*secant* direction of line-projection count at most $k$. -/
theorem exists_secantDirection_lineProjectionCount_le
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : IsAllEven A) {k : ℕ}
    (hk : ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), lineProjectionCount A ℓ ≤ k) :
    ∃ ℓ₀ ∈ secantDirections A, lineProjectionCount A ℓ₀ ≤ k := by
  obtain ⟨ℓ, hℓ⟩ := hk
  by_cases hsec : ℓ ∈ secantDirections A
  · exact ⟨ℓ, hsec, hℓ⟩
  · have hcard_eq : lineProjectionCount A ℓ = A.card :=
      lineProjectionCount_eq_card_of_notMem_secantDirections hsec
    have h4 : 4 ≤ A.card := four_le_card_of_isAllEven hA
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    let ℓ₀ := Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm)
    have hsec₀ : ℓ₀ ∈ secantDirections A := mem_secantDirections_iff.mpr ⟨p, hp, q, hq, hpq, rfl⟩
    have hle := lineProjectionCount_le_card_sub_one_of_mem_secantDirections hsec₀
    exact ⟨ℓ₀, hsec₀, by omega⟩

private noncomputable def secantAlignLinearEquiv
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) (Δz : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  let N : ℝ := u 0 ^ 2 + u 1 ^ 2
  have hN : N ≠ 0 := by
    intro h0
    have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    apply hu
    ext i; fin_cases i <;> assumption
  exact
    { toFun := fun x ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
          ![-u 1 * x 0 + u 0 * x 1,
            x 2 - (Δz / N) * (u 0 * x 0 + u 1 * x 1),
            (1 / N) * (u 0 * x 0 + u 1 * x 1)]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · change -u 1 * (x 0 + y 0) + u 0 * (x 1 + y 1) =
            (-u 1 * x 0 + u 0 * x 1) + (-u 1 * y 0 + u 0 * y 1)
          ring
        · change (x 2 + y 2) - (Δz / N) * (u 0 * (x 0 + y 0) + u 1 * (x 1 + y 1)) =
            (x 2 - (Δz / N) * (u 0 * x 0 + u 1 * x 1)) +
              (y 2 - (Δz / N) * (u 0 * y 0 + u 1 * y 1))
          ring
        · change (1 / N) * (u 0 * (x 0 + y 0) + u 1 * (x 1 + y 1)) =
            (1 / N) * (u 0 * x 0 + u 1 * x 1) + (1 / N) * (u 0 * y 0 + u 1 * y 1)
          ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · change -u 1 * (c * x 0) + u 0 * (c * x 1) = c * (-u 1 * x 0 + u 0 * x 1)
          ring
        · change c * x 2 - (Δz / N) * (u 0 * (c * x 0) + u 1 * (c * x 1)) =
            c * (x 2 - (Δz / N) * (u 0 * x 0 + u 1 * x 1))
          ring
        · change (1 / N) * (u 0 * (c * x 0) + u 1 * (c * x 1)) =
            c * ((1 / N) * (u 0 * x 0 + u 1 * x 1))
          ring
      invFun := fun y ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
          ![(-u 1 / N) * y 0 + u 0 * y 2,
            (u 0 / N) * y 0 + u 1 * y 2,
            y 1 + Δz * y 2]
      left_inv := fun x ↦ by
        have hN_def : u 0 ^ 2 + u 1 ^ 2 = N := rfl
        ext i; fin_cases i
        · change (-u 1 / N) * (-u 1 * x 0 + u 0 * x 1) +
              u 0 * ((1 / N) * (u 0 * x 0 + u 1 * x 1)) = x 0
          field_simp
          linear_combination x 0 * hN_def
        · change (u 0 / N) * (-u 1 * x 0 + u 0 * x 1) +
              u 1 * ((1 / N) * (u 0 * x 0 + u 1 * x 1)) = x 1
          field_simp
          linear_combination x 1 * hN_def
        · change (x 2 - (Δz / N) * (u 0 * x 0 + u 1 * x 1)) +
              Δz * ((1 / N) * (u 0 * x 0 + u 1 * x 1)) = x 2
          field_simp
          ring
      right_inv := fun y ↦ by
        have hN_def : u 0 ^ 2 + u 1 ^ 2 = N := rfl
        ext i; fin_cases i
        · change -u 1 * ((-u 1 / N) * y 0 + u 0 * y 2) +
              u 0 * ((u 0 / N) * y 0 + u 1 * y 2) = y 0
          field_simp
          linear_combination y 0 * hN_def
        · change (y 1 + Δz * y 2) -
              (Δz / N) * (u 0 * ((-u 1 / N) * y 0 + u 0 * y 2) +
                u 1 * ((u 0 / N) * y 0 + u 1 * y 2)) = y 1
          field_simp
          linear_combination -Δz * y 2 * N * hN_def
        · change (1 / N) * (u 0 * ((-u 1 / N) * y 0 + u 0 * y 2) +
              u 1 * ((u 0 / N) * y 0 + u 1 * y 2)) = y 2
          field_simp
          linear_combination N * y 2 * hN_def }

/-- Given an admissible height function $z$ on $A$ and a secant direction $\ell_0$ of $A$, there is
an explicit spatial affine equivalence $F$ mapping `liftPointSet A z` onto `verticalFiberSet P T`
over a planar base $P$ of size `lineProjectionCount A ℓ₀` with nonempty fibers. -/
theorem exists_verticalFiberSet_of_admissibleHeight_secantDirection
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {z : A → ℝ} (hz : IsAdmissibleHeight A z)
    {ℓ₀ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ₀ : ℓ₀ ∈ secantDirections A) :
    ∃ (F : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ),
      (liftPointSet A z).map F.toEquiv.toEmbedding = verticalFiberSet P T ∧
      P.card = lineProjectionCount A ℓ₀ ∧
      (∀ p ∈ P, (T p).Nonempty) := by
  classical
  rcases mem_secantDirections_iff.mp hℓ₀ with ⟨p₀, hp₀, q₀, hq₀, hpq₀, rfl⟩
  let u : EuclideanSpace ℝ (Fin 2) := q₀ - p₀
  have hu : u ≠ 0 := sub_ne_zero.mpr hpq₀.symm
  let N : ℝ := u 0 ^ 2 + u 1 ^ 2
  have hN : N ≠ 0 := by
    intro h0
    have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    apply hu
    ext i; fin_cases i <;> assumption
  let Δz : ℝ := z ⟨q₀, hq₀⟩ - z ⟨p₀, hp₀⟩
  let F₀ := secantAlignLinearEquiv u hu Δz
  let F : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) := F₀.toAffineEquiv
  let S' : Finset (EuclideanSpace ℝ (Fin 3)) := (liftPointSet A z).map F.toEquiv.toEmbedding
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := S'.image projBase
  let T : EuclideanSpace ℝ (Fin 2) → Finset ℝ :=
    fun p ↦ (S'.filter fun y ↦ projBase y = p).image (· 2)
  refine ⟨F, P, T, ?_, ?_, ?_⟩
  · change S' = verticalFiberSet P T
    ext y
    simp only [mem_verticalFiberSet_iff, P, T, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hy
      exact ⟨projBase y, ⟨y, hy, rfl⟩, y 2, ⟨y, ⟨hy, rfl⟩, rfl⟩, liftPoint_projBase y⟩
    · rintro ⟨_, _, _, ⟨y', ⟨hy', rfl⟩, rfl⟩, rfl⟩
      rwa [liftPoint_projBase]
  · let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun a ↦
      if ha : a ∈ A then projBase (F₀ (liftPoint a (z ⟨a, ha⟩))) else 0
    have hP_img :
        (P : Set (EuclideanSpace ℝ (Fin 2))) = g '' (A : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext p
      simp only [P, S', Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_map,
        Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv, mem_liftPointSet_iff]
      constructor
      · rintro ⟨y, ⟨x, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        exact ⟨a, ha, by simp [g, ha, F]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨F₀ (liftPoint a (z ⟨a, ha⟩)),
          ⟨liftPoint a (z ⟨a, ha⟩), ⟨a, ha, rfl⟩, rfl⟩, by simp [g, ha]⟩
    have hker_eq : ∀ a₁ ∈ (A : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ a₂ ∈ (A : Set (EuclideanSpace ℝ (Fin 2))),
          g a₁ = g a₂ ↔
            (Projectivization.mk ℝ u hu).submodule.mkQ a₁ =
              (Projectivization.mk ℝ u hu).submodule.mkQ a₂ := by
      intro a₁ ha₁ a₂ ha₂
      have ha₁' : a₁ ∈ A := ha₁
      have ha₂' : a₂ ∈ A := ha₂
      simp only [g, ha₁', ha₂', ↓reduceDIte]
      constructor
      · intro hgeq
        have h0 : -u 1 * a₁ 0 + u 0 * a₁ 1 = -u 1 * a₂ 0 + u 0 * a₂ 1 := congrArg (· 0) hgeq
        have hcross : -u 1 * (a₂ 0 - a₁ 0) + u 0 * (a₂ 1 - a₁ 1) = 0 := by linarith
        let c : ℝ := (u 0 * (a₂ 0 - a₁ 0) + u 1 * (a₂ 1 - a₁ 1)) / N
        have hw : a₂ - a₁ = c • u := by
          have hN_def : u 0 ^ 2 + u 1 ^ 2 = N := rfl
          ext i; fin_cases i
          · change a₂ 0 - a₁ 0 = c * u 0
            dsimp only [c]
            field_simp
            linear_combination (a₂ 0 - a₁ 0) * hN_def - u 1 * hcross
          · change a₂ 1 - a₁ 1 = c * u 1
            dsimp only [c]
            field_simp
            linear_combination (a₂ 1 - a₁ 1) * hN_def + u 0 * hcross
        rw [Projectivization.submodule_mk, eq_comm, ← sub_eq_zero, ← map_sub,
          ← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_span_singleton]
        exact ⟨c, hw.symm⟩
      · intro hmkQ
        rw [Projectivization.submodule_mk, eq_comm, ← sub_eq_zero, ← map_sub,
          ← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_span_singleton] at hmkQ
        rcases hmkQ with ⟨c, hc⟩
        by_cases hc0 : c = 0
        · have heq : a₁ = a₂ := by
            rw [hc0, zero_smul, eq_comm, sub_eq_zero] at hc
            exact hc.symm
          subst heq
          rfl
        · have hz_diff : z ⟨a₂, ha₂'⟩ - z ⟨a₁, ha₁'⟩ = c * Δz :=
            isAdmissibleHeight_iff.mp hz ⟨a₁, ha₁'⟩ ⟨a₂, ha₂'⟩ ⟨p₀, hp₀⟩ ⟨q₀, hq₀⟩ c hc0 hc.symm
          have ha₂_0 : a₂ 0 = a₁ 0 + c * u 0 := by
            have h := congrArg (· 0) hc.symm
            linarith [show (a₂ - a₁) 0 = a₂ 0 - a₁ 0 from rfl,
              show (c • u) 0 = c * u 0 from rfl]
          have ha₂_1 : a₂ 1 = a₁ 1 + c * u 1 := by
            have h := congrArg (· 1) hc.symm
            linarith [show (a₂ - a₁) 1 = a₂ 1 - a₁ 1 from rfl,
              show (c • u) 1 = c * u 1 from rfl]
          have hN_def : u 0 ^ 2 + u 1 ^ 2 = N := rfl
          ext i; fin_cases i
          · change -u 1 * a₁ 0 + u 0 * a₁ 1 = -u 1 * a₂ 0 + u 0 * a₂ 1
            rw [ha₂_0, ha₂_1]
            ring
          · change z ⟨a₁, ha₁'⟩ - (Δz / N) * (u 0 * a₁ 0 + u 1 * a₁ 1) =
                z ⟨a₂, ha₂'⟩ - (Δz / N) * (u 0 * a₂ 0 + u 1 * a₂ 1)
            rw [ha₂_0, ha₂_1]
            field_simp
            linear_combination -N * hz_diff + c * Δz * hN_def
    rw [← Set.ncard_coe_finset P, hP_img, lineProjectionCount_def]
    exact ncard_image_eq_of_kernel_eq hker_eq
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    exact ⟨y 2, Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩⟩

/-- **Section 8 coordinate reduction**: if $A \subset \mathbb{R}^2$ is all-even, not height-rigid,
and has a direction with at most $6$ occupied parallel lines, then there exist a planar base
$P \subset \mathbb{R}^2$ of size $4$ or $6$ and nonempty vertical fibers $T$ such that $P$ is
non-collinear, `verticalFiberSet P T` is line-all-even, and $P$ has no singly-determined
directions. -/
theorem exists_verticalFiberSet_of_not_isHeightRigid
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : IsAllEven A) (hnot : ¬ IsHeightRigid A)
    (h6 : ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), lineProjectionCount A ℓ ≤ 6) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ),
      P.card ∈ ({4, 6} : Set ℕ) ∧
      ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ p ∈ P, (T p).Nonempty) ∧
      IsLineAllEven (verticalFiberSet P T) ∧
      (∀ ℓ' : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), ¬ SinglyDetermines P ℓ') := by
  obtain ⟨ℓ₀, hsec₀, hle₀⟩ := exists_secantDirection_lineProjectionCount_le hA h6
  have h4₀ : 4 ≤ lineProjectionCount A ℓ₀ := four_le_lineProjectionCount_of_isAllEven hA ℓ₀
  have heven₀ : Even (lineProjectionCount A ℓ₀) :=
    (isLineAllEven_iff.mp ((isAllEven_finTwo_iff_isLineAllEven A).mp hA)).2 ℓ₀
  have hcard_mem : lineProjectionCount A ℓ₀ ∈ ({4, 6} : Set ℕ) := by
    rcases heven₀ with ⟨m, hm⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [isHeightRigid_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨z, hz, hnon_aff⟩
  obtain ⟨F, P, T, hmap, hPcard, hT⟩ :=
    exists_verticalFiberSet_of_admissibleHeight_secantDirection hz hsec₀
  have hLAE_lift : IsLineAllEven (liftPointSet A z) :=
    (isLineAllEven_liftPointSet_iff hz).mp hA
  have hLAE_fib : IsLineAllEven (verticalFiberSet P T) := by
    rw [← hmap]
    exact (isLineAllEven_map_affineEquiv F (liftPointSet A z)).mpr hLAE_lift
  have hspan_lift : affineSpan ℝ (liftPointSet A z : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ :=
    (affineSpan_liftPointSet_eq_top_iff (noncollinear_of_isAllEven hA) z).mpr
      (fun ⟨f, hf⟩ ↦ by obtain ⟨a, ha⟩ := hnon_aff f; exact ha (hf a))
  have hspan_fib : affineSpan ℝ (verticalFiberSet P T : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
    rw [← hmap]
    have himg :
        (((liftPointSet A z).map F.toEquiv.toEmbedding : Finset _) :
          Set (EuclideanSpace ℝ (Fin 3))) =
          F.toAffineMap '' (liftPointSet A z : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext x; simp
    rw [himg, ← AffineSubspace.map_span, hspan_lift, eq_top_iff]
    exact fun y _ ↦ ⟨F.symm y, trivial, F.apply_symm_apply y⟩
  refine ⟨P, T, hPcard ▸ hcard_mem,
    noncollinear_base_of_affineSpan_verticalFiberSet_eq_top hspan_fib,
    hT, hLAE_fib, fun ℓ' hSD ↦ ?_⟩
  exact not_isLineAllEven_verticalFiberSet_of_singlyDetermines hT hSD hLAE_fib

/-! ### Exclusion of the Four-Line Case ($k = 4$) -/

private theorem det2_ne_zero_of_noncollinear_three
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (b - a) 0 * (c - a) 1 - (b - a) 1 * (c - a) 0 ≠ 0 := by
  intro hdet
  apply hnc
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))]
  by_cases hab : b = a
  · refine ⟨c - a, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx | hx
    · exact ⟨0, by simp [hx]⟩
    · exact ⟨0, by simp [hx, hab]⟩
    · exact ⟨1, by simp [hx]⟩
  · have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab
    let N : ℝ := (b - a) 0 ^ 2 + (b - a) 1 ^ 2
    have hN : N ≠ 0 := by
      intro h0
      have h00 : (b - a) 0 = 0 := by nlinarith [sq_nonneg ((b - a) 0), sq_nonneg ((b - a) 1)]
      have h01 : (b - a) 1 = 0 := by nlinarith [sq_nonneg ((b - a) 0), sq_nonneg ((b - a) 1)]
      apply hba_ne
      ext i; fin_cases i <;> assumption
    let t : ℝ := ((b - a) 0 * (c - a) 0 + (b - a) 1 * (c - a) 1) / N
    refine ⟨b - a, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx | hx
    · exact ⟨0, by simp [hx]⟩
    · exact ⟨1, by simp [hx]⟩
    · refine ⟨t, ?_⟩
      rw [hx]
      have hN_def : N = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
        simp only [N, PiLp.sub_apply]
      have hN' : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := hN_def ▸ hN
      have hdet' : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := hdet
      have ht_def : t = ((b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1)) / N := rfl
      ext i; fin_cases i
      · change c 0 = t * (b 0 - a 0) + a 0
        rw [ht_def, hN_def]
        field_simp
        linear_combination -(b 1 - a 1) * hdet'
      · change c 1 = t * (b 1 - a 1) + a 1
        rw [ht_def, hN_def]
        field_simp
        linear_combination (b 0 - a 0) * hdet'

private theorem exists_singlyDetermines_of_noncollinear_triple_and_fourth
    {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)),
      SinglyDetermines ({a, b, c, d} : Finset (EuclideanSpace ℝ (Fin 2))) ℓ := by
  let e₁ := b - a
  let e₂ := c - a
  let D : ℝ := e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0
  have hD : D ≠ 0 := det2_ne_zero_of_noncollinear_three hnc
  let α : ℝ := ((d 0 - a 0) * e₂ 1 - (d 1 - a 1) * e₂ 0) / D
  let β : ℝ := (e₁ 0 * (d 1 - a 1) - e₁ 1 * (d 0 - a 0)) / D
  have hd_eq : d - a = α • e₁ + β • e₂ := by
    have hD_def : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = D := rfl
    ext i; fin_cases i
    · change d 0 - a 0 = α * e₁ 0 + β * e₂ 0
      dsimp only [α, β]
      field_simp
      linear_combination (d 0 - a 0) * hD_def
    · change d 1 - a 1 = α * e₁ 1 + β * e₂ 1
      dsimp only [α, β]
      field_simp
      linear_combination (d 1 - a 1) * hD_def
  have hnot_α0_β0 : ¬ (α = 0 ∧ β = 0) := by
    rintro ⟨hα0, hβ0⟩
    apply had
    have h0 : d - a = 0 := by rw [hd_eq, hα0, hβ0, zero_smul, zero_smul, add_zero]
    exact (sub_eq_zero.mp h0).symm
  have hnot_α1_β0 : ¬ (α = 1 ∧ β = 0) := by
    rintro ⟨hα1, hβ0⟩
    apply hbd
    have h0 : d - a = b - a := by rw [hd_eq, hα1, hβ0, one_smul, zero_smul, add_zero]
    exact (sub_left_inj.mp h0).symm
  have hnot_α0_β1 : ¬ (α = 0 ∧ β = 1) := by
    rintro ⟨hα0, hβ1⟩
    apply hcd
    have h0 : d - a = c - a := by rw [hd_eq, hα0, hβ1, zero_smul, one_smul, zero_add]
    exact (sub_left_inj.mp h0).symm
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {a, b, c, d}
  -- Unified linear-functional evaluator on all ordered pairs `(u, v)` of `S`
  have hpair_eval : ∀ (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (u v : EuclideanSpace ℝ (Fin 2)),
      u ∈ S → v ∈ S → u ≠ v → φ (v - u) = 0 →
      (((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧ φ e₁ = 0) ∨
      (((u = a ∧ v = c) ∨ (u = c ∧ v = a)) ∧ φ e₂ = 0) ∨
      (((u = a ∧ v = d) ∨ (u = d ∧ v = a)) ∧ α * φ e₁ + β * φ e₂ = 0) ∨
      (((u = b ∧ v = c) ∨ (u = c ∧ v = b)) ∧ φ e₂ - φ e₁ = 0) ∨
      (((u = b ∧ v = d) ∨ (u = d ∧ v = b)) ∧ (α - 1) * φ e₁ + β * φ e₂ = 0) ∨
      (((u = c ∧ v = d) ∨ (u = d ∧ v = c)) ∧ α * φ e₁ + (β - 1) * φ e₂ = 0) := by
    intro φ u v hu hv huv hφ0
    have hφ_da : φ (d - a) = α * φ e₁ + β * φ e₂ := by
      rw [hd_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hφ_cb : φ (c - b) = φ e₂ - φ e₁ := by
      have hv_eq : c - b = e₂ - e₁ := by dsimp only [e₁, e₂]; abel
      rw [hv_eq, map_sub]
    have hφ_db : φ (d - b) = (α - 1) * φ e₁ + β * φ e₂ := by
      have hv_eq : d - b = (d - a) - e₁ := by dsimp only [e₁]; abel
      rw [hv_eq, map_sub, hφ_da]; ring
    have hφ_dc : φ (d - c) = α * φ e₁ + (β - 1) * φ e₂ := by
      have hv_eq : d - c = (d - a) - e₂ := by dsimp only [e₂]; abel
      rw [hv_eq, map_sub, hφ_da]; ring
    have hu_mem : u = a ∨ u = b ∨ u = c ∨ u = d := by simpa [S] using hu
    have hv_mem : v = a ∨ v = b ∨ v = c ∨ v = d := by simpa [S] using hv
    rcases hu_mem with hu_eq | hu_eq | hu_eq | hu_eq <;>
      rcases hv_mem with hv_eq | hv_eq | hv_eq | hv_eq
    · exact absurd (hu_eq.trans hv_eq.symm) huv
    · rw [hu_eq, hv_eq] at hφ0
      exact Or.inl ⟨Or.inl ⟨hu_eq, hv_eq⟩, hφ0⟩
    · rw [hu_eq, hv_eq] at hφ0
      exact Or.inr (Or.inl ⟨Or.inl ⟨hu_eq, hv_eq⟩, hφ0⟩)
    · rw [hu_eq, hv_eq, hφ_da] at hφ0
      exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨hu_eq, hv_eq⟩, hφ0⟩))
    · rw [hu_eq, hv_eq, ← neg_sub, map_neg, neg_eq_zero] at hφ0
      exact Or.inl ⟨Or.inr ⟨hu_eq, hv_eq⟩, hφ0⟩
    · exact absurd (hu_eq.trans hv_eq.symm) huv
    · rw [hu_eq, hv_eq, hφ_cb] at hφ0
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨hu_eq, hv_eq⟩, hφ0⟩)))
    · rw [hu_eq, hv_eq, hφ_db] at hφ0
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨hu_eq, hv_eq⟩, hφ0⟩))))
    · rw [hu_eq, hv_eq, ← neg_sub, map_neg, neg_eq_zero] at hφ0
      exact Or.inr (Or.inl ⟨Or.inr ⟨hu_eq, hv_eq⟩, hφ0⟩)
    · rw [hu_eq, hv_eq, ← neg_sub, map_neg, neg_eq_zero, hφ_cb] at hφ0
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨hu_eq, hv_eq⟩, hφ0⟩)))
    · exact absurd (hu_eq.trans hv_eq.symm) huv
    · rw [hu_eq, hv_eq, hφ_dc] at hφ0
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨hu_eq, hv_eq⟩, hφ0⟩))))
    · rw [hu_eq, hv_eq, ← neg_sub, map_neg, neg_eq_zero, hφ_da] at hφ0
      exact Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨hu_eq, hv_eq⟩, hφ0⟩))
    · rw [hu_eq, hv_eq, ← neg_sub, map_neg, neg_eq_zero, hφ_db] at hφ0
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨hu_eq, hv_eq⟩, hφ0⟩))))
    · rw [hu_eq, hv_eq, ← neg_sub, map_neg, neg_eq_zero, hφ_dc] at hφ0
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨hu_eq, hv_eq⟩, hφ0⟩))))
    · exact absurd (hu_eq.trans hv_eq.symm) huv
  have hsingly_of_linear : ∀ (p q : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ S) (hq : q ∈ S)
      (hpq : p ≠ q) (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ),
      φ (q - p) = 0 →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → φ (v - u) = 0 → (u = p ∧ v = q) ∨ (u = q ∧ v = p)) →
      SinglyDetermines S (Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm)) := by
    intro p q hp hq hpq φ hφ0 hall
    refine singlyDetermines_iff.mpr ⟨p, hp, q, hq, hpq, rfl, fun u hu v hv huv hmk ↦ ?_⟩
    rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at hmk
    rcases hmk with ⟨t, _, hvec⟩
    apply hall u hu v hv huv
    rw [hvec, map_smul, hφ0, smul_zero]
  let φ₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ w 0 * e₂ 1 - w 1 * e₂ 0
      map_add' := fun u v ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun t u ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let φ₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ e₁ 0 * w 1 - e₁ 1 * w 0
      map_add' := fun u v ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun t u ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hφ₁_e₁ : φ₁ e₁ = D := rfl
  have hφ₁_e₂ : φ₁ e₂ = 0 := by change e₂ 0 * e₂ 1 - e₂ 1 * e₂ 0 = 0; ring
  have hφ₂_e₁ : φ₂ e₁ = 0 := by change e₁ 0 * e₁ 1 - e₁ 1 * e₁ 0 = 0; ring
  have hφ₂_e₂ : φ₂ e₂ = D := rfl
  by_cases hα : α ≠ 0 ∧ α ≠ 1
  · refine ⟨Projectivization.mk ℝ (c - a) (sub_ne_zero.mpr hac.symm),
      hsingly_of_linear a c (by simp [S]) (by simp [S]) hac φ₁ hφ₁_e₂ ?_⟩
    intro u hu v hv huv hφ0
    rcases hpair_eval φ₁ u v hu hv huv hφ0 with
      ⟨_, h⟩ | ⟨hp, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact absurd (hφ₁_e₁ ▸ h) hD
    · exact hp
    · rw [hφ₁_e₁, hφ₁_e₂, mul_zero, add_zero] at h
      exact absurd ((mul_eq_zero.mp h).resolve_right hD) hα.1
    · rw [hφ₁_e₁, hφ₁_e₂, zero_sub, neg_eq_zero] at h
      exact absurd h hD
    · rw [hφ₁_e₁, hφ₁_e₂, mul_zero, add_zero] at h
      exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hD)) hα.2
    · rw [hφ₁_e₁, hφ₁_e₂, mul_zero, add_zero] at h
      exact absurd ((mul_eq_zero.mp h).resolve_right hD) hα.1
  · by_cases hβ : β ≠ 0 ∧ β ≠ 1
    · refine ⟨Projectivization.mk ℝ (b - a) (sub_ne_zero.mpr hab.symm),
        hsingly_of_linear a b (by simp [S]) (by simp [S]) hab φ₂ hφ₂_e₁ ?_⟩
      intro u hu v hv huv hφ0
      rcases hpair_eval φ₂ u v hu hv huv hφ0 with
        ⟨hp, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact hp
      · exact absurd (hφ₂_e₂ ▸ h) hD
      · rw [hφ₂_e₁, hφ₂_e₂, mul_zero, zero_add] at h
        exact absurd ((mul_eq_zero.mp h).resolve_right hD) hβ.1
      · rw [hφ₂_e₁, hφ₂_e₂, sub_zero] at h
        exact absurd h hD
      · rw [hφ₂_e₁, hφ₂_e₂, mul_zero, zero_add] at h
        exact absurd ((mul_eq_zero.mp h).resolve_right hD) hβ.1
      · rw [hφ₂_e₁, hφ₂_e₂, mul_zero, zero_add] at h
        exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hD)) hβ.2
    · have hα_or : α = 0 ∨ α = 1 := by tauto
      have hβ_or : β = 0 ∨ β = 1 := by tauto
      have hα1 : α = 1 := by
        rcases hα_or with hα0 | hα1
        · rcases hβ_or with hβ0 | hβ1
          · exact absurd ⟨hα0, hβ0⟩ hnot_α0_β0
          · exact absurd ⟨hα0, hβ1⟩ hnot_α0_β1
        · exact hα1
      have hβ1 : β = 1 := by
        rcases hβ_or with hβ0 | hβ1
        · exact absurd ⟨hα1, hβ0⟩ hnot_α1_β0
        · exact hβ1
      have hφ12_e₁ : (φ₁ + φ₂) e₁ = D := by
        change φ₁ e₁ + φ₂ e₁ = D; rw [hφ₁_e₁, hφ₂_e₁, add_zero]
      have hφ12_e₂ : (φ₁ + φ₂) e₂ = D := by
        change φ₁ e₂ + φ₂ e₂ = D; rw [hφ₁_e₂, hφ₂_e₂, zero_add]
      have hφ_cb : (φ₁ + φ₂) (c - b) = 0 := by
        have hv : c - b = e₂ - e₁ := by dsimp only [e₁, e₂]; abel
        rw [hv, map_sub, hφ12_e₂, hφ12_e₁, sub_self]
      refine ⟨Projectivization.mk ℝ (c - b) (sub_ne_zero.mpr hbc.symm),
        hsingly_of_linear b c (by simp [S]) (by simp [S]) hbc (φ₁ + φ₂) hφ_cb ?_⟩
      intro u hu v hv huv hφ0
      rcases hpair_eval (φ₁ + φ₂) u v hu hv huv hφ0 with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hp, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact absurd (hφ12_e₁ ▸ h) hD
      · exact absurd (hφ12_e₂ ▸ h) hD
      · rw [hφ12_e₁, hφ12_e₂, hα1, hβ1] at h
        exact absurd (by linarith) hD
      · exact hp
      · rw [hφ12_e₁, hφ12_e₂, hα1, hβ1] at h
        exact absurd (by linarith) hD
      · rw [hφ12_e₁, hφ12_e₂, hα1, hβ1] at h
        exact absurd (by linarith) hD

/-- Every non-collinear four-point subset of $\mathbb{R}^2$ singly determines at least one
direction. -/
theorem four_noncollinear_exists_singlyDetermines
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : P.card = 4) (hnc : ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), SinglyDetermines P ℓ := by
  classical
  obtain ⟨a, S₁, ha, rfl, hS₁⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨b, S₂, hb, rfl, hS₂⟩ := Finset.card_eq_succ.mp hS₁
  obtain ⟨c, S₃, hc, rfl, hS₃⟩ := Finset.card_eq_succ.mp hS₂
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hS₃
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hc
  rcases ha with ⟨hab, hac, had⟩
  rcases hb with ⟨hbc, hbd⟩
  by_cases hnc_abc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))
  · exact exists_singlyDetermines_of_noncollinear_triple_and_fourth
      hab hac had hbc hbd hc hnc_abc
  · push Not at hnc_abc
    have hnc_abd : ¬ Collinear ℝ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hcol_abd
      apply hnc
      rw [collinear_iff_of_mem
        (by simp : a ∈ (({a, b, c, d} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))))]
      rw [collinear_iff_of_mem
        (by simp : a ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))] at hnc_abc
      rw [collinear_iff_of_mem
        (by simp : a ∈ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))))] at hcol_abd
      rcases hnc_abc with ⟨v₁, hv₁⟩
      rcases hcol_abd with ⟨v₂, hv₂⟩
      obtain ⟨t₁, ht₁⟩ := hv₁ b (by simp)
      obtain ⟨s₁, hs₁⟩ := hv₁ c (by simp)
      obtain ⟨t₂, ht₂⟩ := hv₂ b (by simp)
      obtain ⟨s₂, hs₂⟩ := hv₂ d (by simp)
      have ht₁_ne : t₁ ≠ 0 := by rintro rfl; exact hab (by simpa using ht₁.symm)
      have ht₂_ne : t₂ ≠ 0 := by rintro rfl; exact hab (by simpa using ht₂.symm)
      refine ⟨b - a, fun x hx ↦ ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | hx | hx | hx
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [hx]⟩
      · refine ⟨s₁ / t₁, ?_⟩
        rw [hx]
        have hb_sub : b - a = t₁ • v₁ := sub_eq_of_eq_add (by simpa [vadd_eq_add] using ht₁)
        have hc_sub : c - a = s₁ • v₁ := sub_eq_of_eq_add (by simpa [vadd_eq_add] using hs₁)
        rw [vadd_eq_add, hb_sub, smul_smul, div_mul_cancel₀ _ ht₁_ne, ← hc_sub, sub_add_cancel]
      · refine ⟨s₂ / t₂, ?_⟩
        rw [hx]
        have hb_sub : b - a = t₂ • v₂ := sub_eq_of_eq_add (by simpa [vadd_eq_add] using ht₂)
        have hd_sub : d - a = s₂ • v₂ := sub_eq_of_eq_add (by simpa [vadd_eq_add] using hs₂)
        rw [vadd_eq_add, hb_sub, smul_smul, div_mul_cancel₀ _ ht₂_ne, ← hd_sub, sub_add_cancel]
    have hswap : ({a, b, c, d} : Finset (EuclideanSpace ℝ (Fin 2))) = {a, b, d, c} := by
      ext x; simp; tauto
    rw [hswap]
    exact exists_singlyDetermines_of_noncollinear_triple_and_fourth
      hab had hac hbd hbc (Ne.symm hc) hnc_abd

/-- Every planar all-even set having a direction with four occupied parallel lines is
height-rigid. -/
theorem isHeightRigid_of_lineProjectionCount_eq_four
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : IsAllEven A)
    (h4 : ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), lineProjectionCount A ℓ = 4) :
    IsHeightRigid A := by
  by_contra hnot
  obtain ⟨ℓ, hℓ⟩ := h4
  obtain ⟨ℓ₀, hsec₀, hle₀⟩ :=
    exists_secantDirection_lineProjectionCount_le hA ⟨ℓ, hℓ.le⟩
  have hge₀ : 4 ≤ lineProjectionCount A ℓ₀ := four_le_lineProjectionCount_of_isAllEven hA ℓ₀
  have heq₀ : lineProjectionCount A ℓ₀ = 4 := by omega
  rw [isHeightRigid_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨z, hz, hnon_aff⟩
  obtain ⟨F, P, T, hmap, hPcard, hT⟩ :=
    exists_verticalFiberSet_of_admissibleHeight_secantDirection hz hsec₀
  have hLAE_fib : IsLineAllEven (verticalFiberSet P T) := by
    rw [← hmap]
    exact (isLineAllEven_map_affineEquiv F (liftPointSet A z)).mpr
      ((isLineAllEven_liftPointSet_iff hz).mp hA)
  have hspan_lift : affineSpan ℝ (liftPointSet A z : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ :=
    (affineSpan_liftPointSet_eq_top_iff (noncollinear_of_isAllEven hA) z).mpr
      (fun ⟨f, hf⟩ ↦ by obtain ⟨a, ha⟩ := hnon_aff f; exact ha (hf a))
  have hspan_fib : affineSpan ℝ (verticalFiberSet P T : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
    rw [← hmap]
    have himg :
        (((liftPointSet A z).map F.toEquiv.toEmbedding : Finset _) :
          Set (EuclideanSpace ℝ (Fin 3))) =
          F.toAffineMap '' (liftPointSet A z : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext x; simp
    rw [himg, ← AffineSubspace.map_span, hspan_lift, eq_top_iff]
    exact fun y _ ↦ ⟨F.symm y, trivial, F.apply_symm_apply y⟩
  have hnc_P := noncollinear_base_of_affineSpan_verticalFiberSet_eq_top hspan_fib
  obtain ⟨ℓ', hSD⟩ := four_noncollinear_exists_singlyDetermines (hPcard.trans heq₀) hnc_P
  exact not_isLineAllEven_verticalFiberSet_of_singlyDetermines hT hSD hLAE_fib

/-- Combined six-line reduction: if $A \subset \mathbb{R}^2$ is all-even, not height-rigid, and has
a direction with at most $6$ occupied parallel lines, then $k = 4$ is excluded and there is a
six-point non-collinear base $P$ without singly-determined directions supporting a line-all-even
vertical fiber set. -/
theorem exists_six_verticalFiberSet_of_not_isHeightRigid
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : IsAllEven A) (hnot : ¬ IsHeightRigid A)
    (h6 : ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), lineProjectionCount A ℓ ≤ 6) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ),
      P.card = 6 ∧
      ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ p ∈ P, (T p).Nonempty) ∧
      IsLineAllEven (verticalFiberSet P T) ∧
      (∀ ℓ' : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), ¬ SinglyDetermines P ℓ') := by
  obtain ⟨P, T, hcard, hnc, hT, hLAE, hnoSD⟩ :=
    exists_verticalFiberSet_of_not_isHeightRigid hA hnot h6
  rcases hcard with h4 | h6_eq
  · obtain ⟨ℓ', hSD⟩ := four_noncollinear_exists_singlyDetermines h4 hnc
    exact absurd hSD (hnoSD ℓ')
  · exact ⟨P, T, h6_eq, hnc, hT, hLAE, hnoSD⟩

end Papers.arxiv_2610_38864
