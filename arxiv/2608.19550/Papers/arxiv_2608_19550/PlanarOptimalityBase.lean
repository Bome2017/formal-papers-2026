module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2608_19550.PlanarQuasiArcs
public import Papers.arxiv_2608_19550.SubspaceCounting

/-!
# Basic Multiset, Symmetry, and Side-Count Machinery for Planar Optimality

Multiset bridges, coordinate-permutation symmetry, general $3$-secant counting, and
triangle-side $\beta$-count evaluations in $\mathrm{PG}(2, F)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_19550.setMultiset`: multiplicity-free multiset associated with a subset
  $S \subseteq \mathrm{PG}(n, F)$ over a finite field $F$, with cardinality, membership, and
  `Finset` coercion bridges (`card_setMultiset`, `count_setMultiset`, `setMultiset_coe_finset`).
* `Papers.arxiv_2608_19550.generalThreeSecantCount`,
  `Papers.arxiv_2608_19550.ncard_inter_simplexEdges_of_isGeneralLine`,
  `Papers.arxiv_2608_19550.isWeakArc_iff_generalThreeSecantCount_eq_zero`,
  `Papers.arxiv_2608_19550.generalThreeSecantCount_planarQuasiArcSet`: count of general
  $3$-secant lines and exact characterization on triangle-side sets.
* `Papers.arxiv_2608_19550.multisetRecoveryExpectation_of_isBalancedQuasiArc`,
  `Papers.arxiv_2608_19550.worstCaseRecoveryExpectation_of_isBalancedQuasiArc`: exact recovery
  expectation $3 + \phi_{3a+3}(a)$ at fundamental points for planar balanced quasi-arcs.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`), Section 3.2
(`subs:opt`), supporting machinery for Propositions ,
, Theorem , and the
full fundamental triangle proposition.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Point-Set Multisets and Coordinate-Permutation Symmetry in $\mathrm{PG}(2, F)$ -/

section SetMultisetAndSymmetry

/-- The multiplicity-free multiset associated with a point set $S \subseteq \mathrm{PG}(n, F)$
over a finite field $F$. -/
noncomputable def setMultiset {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (S : Set (PG n F)) : Multiset (PG n F) := by
  classical
  exact (Set.toFinite S).toFinset.val

/-- Explicit unfolding of `setMultiset`. -/
theorem setMultiset_def {n : ℕ} {F : Type*} [Field F] [Fintype F] (S : Set (PG n F)) :
    setMultiset S = by classical exact (Set.toFinite S).toFinset.val := by
  rfl

/-- The cardinality of `setMultiset S` equals `Set.ncard S`. -/
@[simp, grind =]
theorem card_setMultiset {n : ℕ} {F : Type*} [Field F] [Fintype F] (S : Set (PG n F)) :
    (setMultiset S).card = Set.ncard S := by
  classical
  rw [setMultiset_def, Finset.card_val, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- Membership in `setMultiset S` agrees with membership in $S$. -/
@[simp, grind =]
theorem mem_setMultiset_iff {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {S : Set (PG n F)} {Q : PG n F} :
    Q ∈ setMultiset S ↔ Q ∈ S := by
  classical
  rw [setMultiset_def, Finset.mem_val, Set.Finite.mem_toFinset]

/-- Multiplicity in `setMultiset S` is the `{0, 1}`-indicator of membership in $S$. -/
theorem count_setMultiset {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG n F)] (S : Set (PG n F)) (Q : PG n F) :
    (setMultiset S).count Q = by classical exact if Q ∈ S then 1 else 0 := by
  classical
  rw [setMultiset_def]
  by_cases hQ : Q ∈ S
  · rw [ite_eq_left hQ]
    exact Multiset.count_eq_one_of_mem (Set.toFinite S).toFinset.nodup
      (Finset.mem_val.mpr ((Set.Finite.mem_toFinset _).mpr hQ))
  · rw [ite_eq_right hQ]
    exact Multiset.count_eq_zero_of_notMem
      (mt (fun h ↦ (Set.Finite.mem_toFinset _).mp (Finset.mem_val.mp h)) hQ)

/-- Coercing a `Finset` $T$ to `Set (PG n F)` and taking `setMultiset` recovers `T.val`. -/
@[simp, grind =]
theorem setMultiset_coe_finset {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (T : Finset (PG n F)) :
    setMultiset (T : Set (PG n F)) = T.val := by
  classical
  rw [setMultiset_def]
  exact congr_arg Finset.val (by ext x; simp)

/-- For $s = 1$ and $P \in S$, `betaCount P (setMultiset S) 1 = Set.ncard S - 1`. -/
theorem betaCount_setMultiset_one {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {P : PG n F} {S : Set (PG n F)} (hP : P ∈ S) :
    betaCount P (setMultiset S) 1 = Set.ncard S - 1 := by
  classical
  rw [betaCount_one, card_setMultiset, count_setMultiset, ite_eq_left hP]

/-- Whenever $S$ contains all standard fundamental points of $\mathrm{PG}(n, F)$, every point of
$\mathrm{PG}(n, F)$ lies in the projective span of `setMultiset S`. -/
theorem mem_span_setMultiset_of_fundamentalPoint_mem {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {S : Set (PG n F)} (hP : ∀ i : Fin (n + 1), fundamentalPoint n F i ∈ S)
    (Q : PG n F) :
    Q ∈ Projectivization.Subspace.span {R | R ∈ setMultiset S} := by
  have hsub : Set.range (fundamentalPoint n F) ⊆ {R | R ∈ setMultiset S} := by
    rintro _ ⟨i, rfl⟩
    exact mem_setMultiset_iff.mpr (hP i)
  have htop : Projectivization.Subspace.span {R | R ∈ setMultiset S} = ⊤ :=
    top_unique (span_range_fundamentalPoint n F ▸ Projectivization.Subspace.span_le_span hsub)
  rw [htop]
  change Q ∈ ((⊤ : Projectivization.Subspace F (Fin (n + 1) → F)) : Set (PG n F))
  rw [Projectivization.Subspace.coe_top]
  exact Set.mem_univ Q

/-- Mapping `setMultiset S` under a projective linear equivalence agrees with `setMultiset` of
the image. -/
theorem map_setMultiset_equiv {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (e : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)) (S : Set (PG n F)) :
    (setMultiset S).map (Projectivization.mapEquiv e) =
      setMultiset (Projectivization.mapEquiv e '' S) := by
  classical
  rw [setMultiset_def, setMultiset_def]
  have hmap : ((Set.toFinite S).toFinset.map
      ⟨Projectivization.mapEquiv e, (Projectivization.mapEquiv e).injective⟩).val =
      ((Set.toFinite (Projectivization.mapEquiv e '' S)).toFinset).val :=
    congr_arg Finset.val (by ext Q; simp)
  simpa [Finset.map_val] using hmap

/-- Coordinate permutation as a linear equivalence of `Fin 3 → F`. -/
def permLinearEquiv (F : Type*) [Field F] (σ : Equiv.Perm (Fin 3)) :
    (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
  LinearEquiv.funCongrLeft F F σ.symm

/-- Coordinate evaluation of `permLinearEquiv`. -/
theorem permLinearEquiv_apply (F : Type*) [Field F] (σ : Equiv.Perm (Fin 3))
    (v : Fin 3 → F) (i : Fin 3) :
    permLinearEquiv F σ v i = v (σ.symm i) := by
  rfl

/-- Permutation equivalence sends fundamental point `i` to `σ i`. -/
theorem mapEquiv_permLinearEquiv_fundamentalPoint {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    Projectivization.mapEquiv (permLinearEquiv F σ) (fundamentalPoint 2 F i) =
      fundamentalPoint 2 F (σ i) := by
  rw [fundamentalPoint_def, fundamentalPoint_def, Projectivization.mapEquiv_mk,
    Projectivization.mk_eq_mk_iff']
  refine ⟨1, funext fun k ↦ ?_⟩
  simp only [Pi.smul_apply, one_smul, permLinearEquiv, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]

private lemma mapEquiv_permLinearEquiv_comp_fundamentalPoint {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 3)) :
    Projectivization.mapEquiv (permLinearEquiv F σ) ∘ fundamentalPoint 2 F =
      fundamentalPoint 2 F ∘ σ :=
  funext (mapEquiv_permLinearEquiv_fundamentalPoint σ)

private lemma map_permLinearEquiv_symm_map {F : Type*} [Field F] (σ : Equiv.Perm (Fin 3))
    (L : Projectivization.Subspace F (Fin 3 → F)) :
    Projectivization.Subspace.map (permLinearEquiv F σ).toLinearMap
        (permLinearEquiv F σ).injective
        (Projectivization.Subspace.map (permLinearEquiv F σ.symm).toLinearMap
          (permLinearEquiv F σ.symm).injective L) = L := by
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_map, Projectivization.Subspace.submodule_map]
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hcomp : (permLinearEquiv F σ : (Fin 3 → F) →ₗ[F] Fin 3 → F)
        ((permLinearEquiv F σ.symm : (Fin 3 → F) →ₗ[F] Fin 3 → F) z) = z := by
      ext k; simp [permLinearEquiv]
    rwa [hcomp]
  · intro hx
    refine ⟨(permLinearEquiv F σ.symm : (Fin 3 → F) →ₗ[F] Fin 3 → F) x, ⟨x, hx, rfl⟩, ?_⟩
    ext k; simp [permLinearEquiv]

/-- Equivariance of `joinLine` under linear equivalences. -/
theorem map_joinLine_equiv {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (p q : Projectivization F V) :
    Projectivization.Subspace.map e.toLinearMap e.injective (Projectivization.joinLine p q) =
      Projectivization.joinLine (Projectivization.mapEquiv e p)
        (Projectivization.mapEquiv e q) := by
  apply le_antisymm
  · rw [Projectivization.Subspace.map_le_iff_le_comap, Projectivization.joinLine_le_iff]
    exact ⟨by rw [Projectivization.Subspace.mem_comap_iff, ← Projectivization.mapEquiv_apply]
              exact Projectivization.mem_joinLine_left _ _,
           by rw [Projectivization.Subspace.mem_comap_iff, ← Projectivization.mapEquiv_apply]
              exact Projectivization.mem_joinLine_right _ _⟩
  · rw [Projectivization.joinLine_le_iff, ← SetLike.mem_coe, ← SetLike.mem_coe,
      Projectivization.Subspace.coe_map]
    exact ⟨⟨p, Projectivization.mem_joinLine_left p q, rfl⟩,
           ⟨q, Projectivization.mem_joinLine_right p q, rfl⟩⟩

private lemma image_permLinearEquiv_joinLine_fundamentalPoint {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    Projectivization.mapEquiv (permLinearEquiv F σ) ''
        (Projectivization.joinLine (fundamentalPoint 2 F i) (fundamentalPoint 2 F j) :
          Set (PG 2 F)) =
      (Projectivization.joinLine (fundamentalPoint 2 F (σ i)) (fundamentalPoint 2 F (σ j)) :
        Set (PG 2 F)) := by
  change Projectivization.map (permLinearEquiv F σ).toLinearMap (permLinearEquiv F σ).injective ''
      (Projectivization.joinLine (fundamentalPoint 2 F i) (fundamentalPoint 2 F j) :
        Set (PG 2 F)) = _
  rw [← Projectivization.Subspace.coe_map, map_joinLine_equiv,
    mapEquiv_permLinearEquiv_fundamentalPoint, mapEquiv_permLinearEquiv_fundamentalPoint]

/-- Coordinate permutations map `edgeInterior (fundamentalPoint 2 F) i j` onto
`edgeInterior (fundamentalPoint 2 F) (σ i) (σ j)`. -/
theorem image_permLinearEquiv_edgeInterior {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    Projectivization.mapEquiv (permLinearEquiv F σ) ''
        edgeInterior (fundamentalPoint 2 F) i j =
      edgeInterior (fundamentalPoint 2 F) (σ i) (σ j) := by
  rw [edgeInterior_def, edgeInterior_def,
    Set.image_sdiff (Projectivization.mapEquiv (permLinearEquiv F σ)).injective,
    image_permLinearEquiv_joinLine_fundamentalPoint, Set.image_insert_eq, Set.image_singleton,
    mapEquiv_permLinearEquiv_fundamentalPoint, mapEquiv_permLinearEquiv_fundamentalPoint]

/-- Coordinate permutations preserve `simplexEdges (fundamentalPoint 2 F)`. -/
theorem image_permLinearEquiv_simplexEdges {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 3)) :
    Projectivization.mapEquiv (permLinearEquiv F σ) ''
        simplexEdges (fundamentalPoint 2 F) =
      simplexEdges (fundamentalPoint 2 F) := by
  ext Q
  simp only [Set.mem_image, mem_simplexEdges_iff]
  constructor
  · rintro ⟨R, ⟨i, j, hij, hR⟩, rfl⟩
    refine ⟨σ i, σ j, σ.injective.ne hij, ?_⟩
    rw [← SetLike.mem_coe, ← image_permLinearEquiv_joinLine_fundamentalPoint]
    exact ⟨R, hR, rfl⟩
  · rintro ⟨i, j, hij, hQ⟩
    refine ⟨(Projectivization.mapEquiv (permLinearEquiv F σ)).symm Q,
      ⟨σ.symm i, σ.symm j, σ.symm.injective.ne hij, ?_⟩,
      (Projectivization.mapEquiv (permLinearEquiv F σ)).apply_symm_apply Q⟩
    have him := image_permLinearEquiv_joinLine_fundamentalPoint (F := F) σ.symm i j
    rw [← SetLike.mem_coe] at hQ ⊢
    have hsymm : Projectivization.mapEquiv (permLinearEquiv F σ.symm) =
        (Projectivization.mapEquiv (permLinearEquiv F σ)).symm := by
      ext x; rfl
    rw [← him, hsymm]
    exact ⟨Q, hQ, rfl⟩

private lemma isGeneralLine_perm_iff {F : Type*} [Field F] (σ : Equiv.Perm (Fin 3))
    {L : Projectivization.Subspace F (Fin 3 → F)} :
    IsGeneralLine (fundamentalPoint 2 F)
      (Projectivization.Subspace.map (permLinearEquiv F σ).toLinearMap
        (permLinearEquiv F σ).injective L) ↔
      IsGeneralLine (fundamentalPoint 2 F) L := by
  have hmap := isGeneralLine_map_iff (permLinearEquiv F σ) (P := fundamentalPoint 2 F) (L := L)
  rw [mapEquiv_permLinearEquiv_comp_fundamentalPoint] at hmap
  rw [isGeneralLine_iff, isGeneralLine_iff] at hmap
  rw [isGeneralLine_iff, isGeneralLine_iff]
  have hiff : (∀ i : Fin 3, fundamentalPoint 2 F i ∉
      Projectivization.Subspace.map (permLinearEquiv F σ).toLinearMap
        (permLinearEquiv F σ).injective L) ↔
      ∀ i : Fin 3, (fundamentalPoint 2 F ∘ σ) i ∉
      Projectivization.Subspace.map (permLinearEquiv F σ).toLinearMap
        (permLinearEquiv F σ).injective L :=
    ⟨fun h i ↦ h (σ i), fun h i ↦ by simpa [Function.comp_apply] using h (σ.symm i)⟩
  rw [hiff]
  exact hmap

/-- Coordinate permutations preserve `IsWeakArc (fundamentalPoint 2 F)`. -/
theorem isWeakArc_image_permLinearEquiv_iff {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 3)) {S : Set (PG 2 F)} :
    IsWeakArc (fundamentalPoint 2 F)
        (Projectivization.mapEquiv (permLinearEquiv F σ) '' S) ↔
      IsWeakArc (fundamentalPoint 2 F) S := by
  rw [← isWeakCap_iff_isWeakArc_pg_two, ← isWeakCap_iff_isWeakArc_pg_two,
    isWeakCap_iff, isWeakCap_iff]
  let e := permLinearEquiv F σ
  constructor
  · intro h L hL
    have hL' : IsGeneralLine (fundamentalPoint 2 F)
        (Projectivization.Subspace.map e.toLinearMap e.injective L) :=
      (isGeneralLine_perm_iff σ).mpr hL
    have him : ((Projectivization.Subspace.map e.toLinearMap e.injective L : Set (PG 2 F)) ∩
        (Projectivization.mapEquiv e '' S)) =
        Projectivization.mapEquiv e '' ((L : Set (PG 2 F)) ∩ S) := by
      rw [Projectivization.Subspace.coe_map]
      change (Projectivization.mapEquiv e '' (L : Set (PG 2 F))) ∩
        (Projectivization.mapEquiv e '' S) = _
      exact (Set.image_inter (Projectivization.mapEquiv e).injective).symm
    have hle := h _ hL'
    rw [him, Set.ncard_image_of_injective _ (Projectivization.mapEquiv e).injective] at hle
    exact ⟨hle.1.of_finite_image (Projectivization.mapEquiv e).injective.injOn, hle.2⟩
  · intro h L hL
    let L₀ := Projectivization.Subspace.map (permLinearEquiv F σ.symm).toLinearMap
      (permLinearEquiv F σ.symm).injective L
    have hL₀ : IsGeneralLine (fundamentalPoint 2 F) L₀ := (isGeneralLine_perm_iff σ.symm).mpr hL
    have hmap_L₀ : Projectivization.Subspace.map e.toLinearMap e.injective L₀ = L :=
      map_permLinearEquiv_symm_map σ L
    have him : (L : Set (PG 2 F)) ∩ (Projectivization.mapEquiv e '' S) =
        Projectivization.mapEquiv e '' ((L₀ : Set (PG 2 F)) ∩ S) := by
      conv_lhs => rw [← hmap_L₀, Projectivization.Subspace.coe_map]
      change (Projectivization.mapEquiv e '' (L₀ : Set (PG 2 F))) ∩
        (Projectivization.mapEquiv e '' S) = _
      exact (Set.image_inter (Projectivization.mapEquiv e).injective).symm
    rw [him, Set.ncard_image_of_injective _ (Projectivization.mapEquiv e).injective]
    exact ⟨(h L₀ hL₀).1.image _, (h L₀ hL₀).2⟩

/-- Coordinate permutations preserve `IsBalancedQuasiArc (fundamentalPoint 2 F) a`. -/
theorem isBalancedQuasiArc_image_permLinearEquiv_iff {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 3)) {a : ℕ} {S : Set (PG 2 F)} :
    IsBalancedQuasiArc (fundamentalPoint 2 F) a
        (Projectivization.mapEquiv (permLinearEquiv F σ) '' S) ↔
      IsBalancedQuasiArc (fundamentalPoint 2 F) a S := by
  let e := Projectivization.mapEquiv (permLinearEquiv F σ)
  rw [isBalancedQuasiArc_iff, isBalancedQuasiArc_iff, isWeakArc_image_permLinearEquiv_iff]
  refine and_congr_right fun _ ↦ ?_
  have hmem : (∀ i, fundamentalPoint 2 F i ∈ e '' S) ↔ ∀ i, fundamentalPoint 2 F i ∈ S := by
    constructor
    · intro h i
      obtain ⟨Q, hQ, hQi⟩ := h (σ i)
      rw [← mapEquiv_permLinearEquiv_fundamentalPoint σ i] at hQi
      exact e.injective hQi ▸ hQ
    · intro h i
      exact ⟨fundamentalPoint 2 F (σ.symm i), h _, by
        simpa [e] using mapEquiv_permLinearEquiv_fundamentalPoint (F := F) σ (σ.symm i)⟩
  have hsub : e '' S ⊆ simplexEdges (fundamentalPoint 2 F) ↔
      S ⊆ simplexEdges (fundamentalPoint 2 F) := by
    conv_lhs => rw [← image_permLinearEquiv_simplexEdges σ]
    exact Set.image_subset_image_iff e.injective
  refine and_congr hmem (and_congr hsub ?_)
  constructor
  · intro h i j hij
    have him : e '' (S ∩ edgeInterior (fundamentalPoint 2 F) i j) =
        (e '' S) ∩ edgeInterior (fundamentalPoint 2 F) (σ i) (σ j) := by
      rw [Set.image_inter e.injective, image_permLinearEquiv_edgeInterior]
    have h' := h (σ i) (σ j) (σ.injective.ne hij)
    rw [← him] at h'
    exact ⟨h'.1.of_finite_image e.injective.injOn,
      (Set.ncard_image_of_injective _ e.injective).symm.trans h'.2⟩
  · intro h i j hij
    have him : e '' (S ∩ edgeInterior (fundamentalPoint 2 F) (σ.symm i) (σ.symm j)) =
        (e '' S) ∩ edgeInterior (fundamentalPoint 2 F) i j := by
      rw [Set.image_inter e.injective, image_permLinearEquiv_edgeInterior,
        σ.apply_symm_apply, σ.apply_symm_apply]
    have h' := h (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
    rw [← him, Set.ncard_image_of_injective _ e.injective]
    exact ⟨h'.1.image _, h'.2⟩

/-- Coordinate permutation invariance of recovery expectation at fundamental points. -/
theorem multisetRecoveryExpectation_perm {F : Type*} [Field F] [Fintype F]
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (S : Set (PG 2 F)) :
    multisetRecoveryExpectation (fundamentalPoint 2 F i) (setMultiset S) =
      multisetRecoveryExpectation (fundamentalPoint 2 F (σ i))
        (setMultiset (Projectivization.mapEquiv (permLinearEquiv F σ) '' S)) := by
  rw [← map_setMultiset_equiv, ← mapEquiv_permLinearEquiv_fundamentalPoint,
    multisetRecoveryExpectation_mapEquiv]

end SetMultisetAndSymmetry

/-! ### 2. General $3$-Secants and Subset-Avoidance Counts on Triangle Sides -/

section TriangleSideBetaCounts

/-- The number of general lines in $\mathrm{PG}(2, F)$ (avoiding all three fundamental points) that
meet a point set $S$ in exactly $3$ points. -/
noncomputable def generalThreeSecantCount {F : Type*} [Field F] [Finite F]
    (S : Set (PG 2 F)) : ℕ := by
  classical
  have _ : Finite (Fin 3 → F) := Pi.finite
  exact (Set.toFinite {L : Projectivization.Subspace F (Fin 3 → F) |
    IsGeneralLine (fundamentalPoint 2 F) L ∧
      (Set.toFinite ((L : Set (PG 2 F)) ∩ S)).toFinset.card = 3}).toFinset.card

/-- Explicit unfolding of `generalThreeSecantCount`. -/
theorem generalThreeSecantCount_def {F : Type*} [Field F] [Finite F] (S : Set (PG 2 F)) :
    generalThreeSecantCount S =
      Set.ncard {L : Projectivization.Subspace F (Fin 3 → F) |
        IsGeneralLine (fundamentalPoint 2 F) L ∧
          Set.ncard ((L : Set (PG 2 F)) ∩ S) = 3} := by
  classical
  rw [generalThreeSecantCount, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  simp only [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- Coordinate permutations preserve `generalThreeSecantCount`. -/
theorem generalThreeSecantCount_image_permLinearEquiv {F : Type*} [Field F] [Finite F]
    (σ : Equiv.Perm (Fin 3)) (S : Set (PG 2 F)) :
    generalThreeSecantCount (Projectivization.mapEquiv (permLinearEquiv F σ) '' S) =
      generalThreeSecantCount S := by
  rw [generalThreeSecantCount_def, generalThreeSecantCount_def]
  let e := permLinearEquiv F σ
  let f : Projectivization.Subspace F (Fin 3 → F) → Projectivization.Subspace F (Fin 3 → F) :=
    Projectivization.Subspace.map e.toLinearMap e.injective
  have hf_inj : Function.Injective f := fun L₁ L₂ h ↦ by
    apply Projectivization.Subspace.submodule.injective
    have hsub := congr_arg Projectivization.Subspace.submodule h
    rw [Projectivization.Subspace.submodule_map, Projectivization.Subspace.submodule_map] at hsub
    exact Submodule.map_injective_of_injective e.injective hsub
  have him_set : f '' {L | IsGeneralLine (fundamentalPoint 2 F) L ∧
        Set.ncard ((L : Set (PG 2 F)) ∩ S) = 3} =
      {L | IsGeneralLine (fundamentalPoint 2 F) L ∧
        Set.ncard ((L : Set (PG 2 F)) ∩ (Projectivization.mapEquiv e '' S)) = 3} := by
    ext L
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨L₀, ⟨hL₀, hc₀⟩, rfl⟩
      refine ⟨(isGeneralLine_perm_iff σ).mpr hL₀, ?_⟩
      have hinter : ((f L₀ : Set (PG 2 F)) ∩ (Projectivization.mapEquiv e '' S)) =
          Projectivization.mapEquiv e '' ((L₀ : Set (PG 2 F)) ∩ S) := by
        dsimp only [f]
        rw [Projectivization.Subspace.coe_map]
        change (Projectivization.mapEquiv e '' (L₀ : Set (PG 2 F))) ∩
          (Projectivization.mapEquiv e '' S) = _
        exact (Set.image_inter (Projectivization.mapEquiv e).injective).symm
      rw [hinter, Set.ncard_image_of_injective _ (Projectivization.mapEquiv e).injective, hc₀]
    · rintro ⟨hL, hc⟩
      let L₀ := Projectivization.Subspace.map (permLinearEquiv F σ.symm).toLinearMap
        (permLinearEquiv F σ.symm).injective L
      have hfL₀ : f L₀ = L := map_permLinearEquiv_symm_map σ L
      refine ⟨L₀, ⟨(isGeneralLine_perm_iff σ.symm).mpr hL, ?_⟩, hfL₀⟩
      have hinter : ((L : Set (PG 2 F)) ∩ (Projectivization.mapEquiv e '' S)) =
          Projectivization.mapEquiv e '' ((L₀ : Set (PG 2 F)) ∩ S) := by
        conv_lhs => rw [← hfL₀]
        dsimp only [f]
        rw [Projectivization.Subspace.coe_map]
        change (Projectivization.mapEquiv e '' (L₀ : Set (PG 2 F))) ∩
          (Projectivization.mapEquiv e '' S) = _
        exact (Set.image_inter (Projectivization.mapEquiv e).injective).symm
      rw [hinter, Set.ncard_image_of_injective _ (Projectivization.mapEquiv e).injective] at hc
      exact hc
  rw [← him_set, Set.ncard_image_of_injective _ hf_inj]

private noncomputable def generalLineOfUnits {F : Type*} [Field F] (x y : Fˣ) :
    Projectivization.Subspace F (Fin 3 → F) :=
  coordHyperplane (fun i ↦ ((![x * y, y, -1] : Fin 3 → Fˣ) i : F))

private lemma isGeneralLine_generalLineOfUnits {F : Type*} [Field F] (x y : Fˣ) :
    IsGeneralLine (fundamentalPoint 2 F) (generalLineOfUnits x y) := by
  rw [isGeneralLine_iff, isProjectiveLine_iff_isHyperplane_pg_two, ← isGeneralHyperplane_iff,
    isGeneralHyperplane_fundamentalPoint_iff]
  exact ⟨![x * y, y, -1], rfl⟩

private lemma generalLineOfUnits_injective {F : Type*} [Field F] :
    Function.Injective (fun p : Fˣ × Fˣ ↦ generalLineOfUnits p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  obtain ⟨c, hc⟩ := coordHyperplane_eq_coordHyperplane_iff.mp h
  have hc2 : (c : F) * (-1 : F) = (-1 : F) := by simpa [Units.smul_def] using congr_fun hc 2
  have hc1 : (c : F) = 1 := by linear_combination -hc2
  have hy : y₁ = y₂ := Units.ext (by simpa [Units.smul_def, hc1] using congr_fun hc 1)
  subst hy
  have hx : x₁ * y₁ = x₂ * y₁ :=
    Units.ext (by simpa [Units.smul_def, hc1, Units.val_mul] using congr_fun hc 0)
  exact Prod.ext (mul_right_cancel hx) rfl

private lemma exists_generalLineOfUnits_of_isGeneralLine {F : Type*} [Field F]
    {L : Projectivization.Subspace F (Fin 3 → F)}
    (hL : IsGeneralLine (fundamentalPoint 2 F) L) :
    ∃ x y : Fˣ, L = generalLineOfUnits x y := by
  obtain ⟨u, rfl⟩ := (isGeneralHyperplane_fundamentalPoint_iff L).mp
    (isGeneralHyperplane_iff.mpr
      ⟨isProjectiveLine_iff_isHyperplane_pg_two.mp (isGeneralLine_iff.mp hL).1,
       (isGeneralLine_iff.mp hL).2⟩)
  let x : Fˣ := u 0 * (u 1)⁻¹
  let y : Fˣ := -(u 1 * (u 2)⁻¹)
  refine ⟨x, y, (coordHyperplane_eq_coordHyperplane_iff.mpr ⟨-(u 2), funext fun i ↦ ?_⟩).symm⟩
  fin_cases i
  · change -(u 2 : F) * ((x * y : Fˣ) : F) = (u 0 : F)
    simp only [x, y, Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
    field_simp [(u 1).ne_zero, (u 2).ne_zero]
  · change -(u 2 : F) * (y : F) = (u 1 : F)
    simp only [y, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp [(u 2).ne_zero]
  · simp [Units.smul_def]

private lemma generalLineOfUnits_inter_simplexEdges {F : Type*} [Field F] (x y : Fˣ) :
    ((generalLineOfUnits x y : Set (PG 2 F)) ∩ simplexEdges (fundamentalPoint 2 F)) =
      {planarSidePoint12 x, planarSidePoint23 y, planarSidePoint13 (x * y)} := by
  ext Q
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hQL, hQE⟩
    rcases mem_simplexEdges_pg_two_iff.mp hQE with ⟨i, rfl⟩ | h01 | h12 | h02
    · exact False.elim ((isGeneralLine_iff.mp (isGeneralLine_generalLineOfUnits x y)).2 i hQL)
    · rw [← range_planarSidePoint12] at h01
      obtain ⟨a, rfl⟩ := h01
      rw [generalLineOfUnits, planarSidePoint12_mem_coordHyperplane_iff] at hQL
      exact Or.inl (congr_arg planarSidePoint12 (by simpa [mul_assoc] using hQL))
    · rw [← range_planarSidePoint23] at h12
      obtain ⟨b, rfl⟩ := h12
      rw [generalLineOfUnits, planarSidePoint23_mem_coordHyperplane_iff] at hQL
      exact Or.inr (Or.inl (congr_arg planarSidePoint23 (by simpa using hQL)))
    · rw [← range_planarSidePoint13] at h02
      obtain ⟨c, rfl⟩ := h02
      rw [generalLineOfUnits, planarSidePoint13_mem_coordHyperplane_iff] at hQL
      exact Or.inr (Or.inr (congr_arg planarSidePoint13 (by simpa using hQL)))
  · rintro (rfl | rfl | rfl)
    · refine ⟨?_, mem_simplexEdges_pg_two_iff.mpr
        (Or.inr (Or.inl (planarSidePoint12_mem_edgeInterior x)))⟩
      rw [generalLineOfUnits, planarSidePoint12_mem_coordHyperplane_iff]; simp [mul_assoc]
    · refine ⟨?_, mem_simplexEdges_pg_two_iff.mpr
        (Or.inr (Or.inr (Or.inl (planarSidePoint23_mem_edgeInterior y))))⟩
      rw [generalLineOfUnits, planarSidePoint23_mem_coordHyperplane_iff]; simp
    · refine ⟨?_, mem_simplexEdges_pg_two_iff.mpr
        (Or.inr (Or.inr (Or.inr (planarSidePoint13_mem_edgeInterior (x * y)))))⟩
      rw [generalLineOfUnits, planarSidePoint13_mem_coordHyperplane_iff]; simp

/-- Every general line in $\mathrm{PG}(2, F)$ intersects `simplexEdges (fundamentalPoint 2 F)` in
exactly $3$ points. -/
theorem ncard_inter_simplexEdges_of_isGeneralLine {F : Type*} [Field F]
    {L : Projectivization.Subspace F (Fin 3 → F)}
    (hL : IsGeneralLine (fundamentalPoint 2 F) L) :
    Set.ncard ((L : Set (PG 2 F)) ∩ simplexEdges (fundamentalPoint 2 F)) = 3 := by
  obtain ⟨x, y, rfl⟩ := exists_generalLineOfUnits_of_isGeneralLine hL
  rw [generalLineOfUnits_inter_simplexEdges,
    Set.ncard_insert_of_notMem (by
      simp [planarSidePoint12_ne_planarSidePoint23, planarSidePoint12_ne_planarSidePoint13]),
    Set.ncard_insert_of_notMem (by simp [planarSidePoint23_ne_planarSidePoint13]),
    Set.ncard_singleton]

/-- Any subset $S \subseteq \mathrm{simplexEdges}(\mathrm{fundamentalPoint}\, 2\, F)$ is a planar
weak arc if and only if it has zero general $3$-secant lines. -/
theorem isWeakArc_iff_generalThreeSecantCount_eq_zero {F : Type*} [Field F] [Finite F]
    {S : Set (PG 2 F)} (hS : S ⊆ simplexEdges (fundamentalPoint 2 F)) :
    IsWeakArc (fundamentalPoint 2 F) S ↔ generalThreeSecantCount S = 0 := by
  rw [← isWeakCap_iff_isWeakArc_pg_two, isWeakCap_iff, generalThreeSecantCount_def,
    Set.ncard_eq_zero (s := {L | IsGeneralLine (fundamentalPoint 2 F) L ∧
      Set.ncard ((L : Set (PG 2 F)) ∩ S) = 3}) (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun L ↦ ?_
  simp only [Set.mem_ofPred_eq, not_and]
  refine imp_congr_right fun hL ↦ ?_
  have hle3 : Set.ncard ((L : Set (PG 2 F)) ∩ S) ≤ 3 :=
    ncard_inter_simplexEdges_of_isGeneralLine hL ▸
      Set.ncard_le_ncard (Set.inter_subset_inter_right _ hS) (Set.toFinite _)
  exact ⟨fun h ↦ by have := h.2; omega, fun h ↦ ⟨Set.toFinite _, by omega⟩⟩

/-- On `planarQuasiArcSet A B C`, `generalThreeSecantCount` equals the number of multiplicative
triples $(x, y) \in A \times B$ with $x y \in C$. -/
theorem generalThreeSecantCount_planarQuasiArcSet {F : Type*} [Field F] [Finite F]
    (A B C : Set Fˣ) :
    generalThreeSecantCount (planarQuasiArcSet A B C) =
      Set.ncard {p : Fˣ × Fˣ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 * p.2 ∈ C} := by
  rw [generalThreeSecantCount_def,
    ← Set.ncard_image_of_injective _ generalLineOfUnits_injective]
  congr 1
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨hL, hc⟩
    obtain ⟨x, y, rfl⟩ := exists_generalLineOfUnits_of_isGeneralLine hL
    let tri : Set (PG 2 F) :=
      {planarSidePoint12 x, planarSidePoint23 y, planarSidePoint13 (x * y)}
    have htri_card : Set.ncard tri = 3 := by
      dsimp only [tri]
      rw [Set.ncard_insert_of_notMem (by
        simp [planarSidePoint12_ne_planarSidePoint23, planarSidePoint12_ne_planarSidePoint13]),
        Set.ncard_insert_of_notMem (by simp [planarSidePoint23_ne_planarSidePoint13]),
        Set.ncard_singleton]
    have hsub : ((generalLineOfUnits x y : Set (PG 2 F)) ∩ planarQuasiArcSet A B C) ⊆ tri := by
      have h1 := Set.inter_subset_inter_right (generalLineOfUnits x y : Set (PG 2 F))
        (planarQuasiArcSet_subset_simplexEdges A B C)
      rwa [generalLineOfUnits_inter_simplexEdges] at h1
    have heq : ((generalLineOfUnits x y : Set (PG 2 F)) ∩ planarQuasiArcSet A B C) = tri :=
      Set.eq_of_subset_of_ncard_le hsub (htri_card.trans hc.symm).le (Set.toFinite _)
    have hmem_side : ∀ {Q : PG 2 F}, Q ∈ planarQuasiArcSet A B C →
        Q ∉ Set.range (fundamentalPoint 2 F) → Q ∈ planarSideSet A B C := by
      intro Q hQ hn
      rw [planarQuasiArcSet_def] at hQ
      exact hQ.resolve_right hn
    have hxA : x ∈ A := mem_planarSideSet_12_iff.mp (hmem_side
      ((Set.ext_iff.mp heq (planarSidePoint12 x)).mpr (by simp [tri])).2
      (Set.disjoint_left.mp (disjoint_edgeInterior_range (independent_fundamentalPoint 2 F))
        (planarSidePoint12_mem_edgeInterior x)))
    have hyB : y ∈ B := mem_planarSideSet_23_iff.mp (hmem_side
      ((Set.ext_iff.mp heq (planarSidePoint23 y)).mpr (by simp [tri])).2
      (Set.disjoint_left.mp (disjoint_edgeInterior_range (independent_fundamentalPoint 2 F))
        (planarSidePoint23_mem_edgeInterior y)))
    have hxyC : x * y ∈ C := mem_planarSideSet_13_iff.mp (hmem_side
      ((Set.ext_iff.mp heq (planarSidePoint13 (x * y))).mpr (by simp [tri])).2
      (Set.disjoint_left.mp (disjoint_edgeInterior_range (independent_fundamentalPoint 2 F))
        (planarSidePoint13_mem_edgeInterior (x * y))))
    exact ⟨x, y, ⟨hxA, hyB, hxyC⟩, rfl⟩
  · rintro ⟨x, y, ⟨hxA, hyB, hxyC⟩, rfl⟩
    refine ⟨isGeneralLine_generalLineOfUnits x y, ?_⟩
    have heq : ((generalLineOfUnits x y : Set (PG 2 F)) ∩ planarQuasiArcSet A B C) =
        {planarSidePoint12 x, planarSidePoint23 y, planarSidePoint13 (x * y)} := by
      apply Set.Subset.antisymm
      · rw [← generalLineOfUnits_inter_simplexEdges]
        exact Set.inter_subset_inter_right _ (planarQuasiArcSet_subset_simplexEdges A B C)
      · intro Q hQ
        have hQE : Q ∈ (generalLineOfUnits x y : Set (PG 2 F)) ∩
            simplexEdges (fundamentalPoint 2 F) := by
          rwa [generalLineOfUnits_inter_simplexEdges]
        refine ⟨hQE.1, planarSideSet_subset_planarQuasiArcSet A B C ?_⟩
        rcases hQ with rfl | rfl | rfl
        · exact mem_planarSideSet_12_iff.mpr hxA
        · exact mem_planarSideSet_23_iff.mpr hyB
        · exact mem_planarSideSet_13_iff.mpr hxyC
    rw [heq, Set.ncard_insert_of_notMem (by
      simp [planarSidePoint12_ne_planarSidePoint23, planarSidePoint12_ne_planarSidePoint13]),
      Set.ncard_insert_of_notMem (by simp [planarSidePoint23_ne_planarSidePoint13]),
      Set.ncard_singleton]

/-- Cardinality of a triangle-side configuration $S$ containing $P_0, P_1, P_2$ with open-edge
counts $a_1, a_2, a_3$ equals $3 + a_1 + a_2 + a_3$. -/
theorem ncard_triangle_sides_of_edgeInterior_counts {F : Type*} [Field F] [Finite F]
    {S : Set (PG 2 F)} {a₁ a₂ a₃ : ℕ}
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (ha₁ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 1 2) = a₁)
    (ha₂ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 2) = a₂)
    (ha₃ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 1) = a₃) :
    Set.ncard S = 3 + a₁ + a₂ + a₃ := by
  let P := fundamentalPoint 2 F
  have hP_ind := independent_fundamentalPoint 2 F
  let E12 := S ∩ edgeInterior P 1 2
  let E02 := S ∩ edgeInterior P 0 2
  let E01 := S ∩ edgeInterior P 0 1
  have hdecomp : S = Set.range P ∪ E12 ∪ E02 ∪ E01 := by
    ext Q
    simp only [Set.mem_union, E12, E02, E01, Set.mem_inter_iff]
    constructor
    · intro hQS
      rcases mem_simplexEdges_pg_two_iff.mp (hS hQS) with hr | h01 | h12 | h02
      · exact Or.inl (Or.inl (Or.inl hr))
      · exact Or.inr ⟨hQS, h01⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hQS, h12⟩))
      · exact Or.inl (Or.inr ⟨hQS, h02⟩)
    · rintro (((⟨i, rfl⟩ | ⟨hQ, _⟩) | ⟨hQ, _⟩) | ⟨hQ, _⟩)
      · exact hP i
      · exact hQ
      · exact hQ
      · exact hQ
  have hd_r_12 : Disjoint (Set.range P) E12 :=
    (disjoint_edgeInterior_range hP_ind).symm.mono_right Set.inter_subset_right
  have hd_r_02 : Disjoint (Set.range P) E02 :=
    (disjoint_edgeInterior_range hP_ind).symm.mono_right Set.inter_subset_right
  have hd_r_01 : Disjoint (Set.range P) E01 :=
    (disjoint_edgeInterior_range hP_ind).symm.mono_right Set.inter_subset_right
  have hd_12_02 : Disjoint E12 E02 :=
    (disjoint_edgeInterior_of_ne hP_ind (by decide) (by decide)
      (by intro h; have := (Set.ext_iff.mp h 1).mp (by simp); simp at this)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hd_12_01 : Disjoint E12 E01 :=
    (disjoint_edgeInterior_of_ne hP_ind (by decide) (by decide)
      (by intro h; have := (Set.ext_iff.mp h 2).mp (by simp); simp at this)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hd_02_01 : Disjoint E02 E01 :=
    (disjoint_edgeInterior_of_ne hP_ind (by decide) (by decide)
      (by intro h; have := (Set.ext_iff.mp h 2).mp (by simp); simp at this)).mono
      Set.inter_subset_right Set.inter_subset_right
  have _ : Finite (Fin 3 → F) := Module.finite_of_finite F
  rw [hdecomp,
    Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_left.mpr ⟨hd_r_01, hd_12_01⟩, hd_02_01⟩)
      (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hd_r_02, hd_12_02⟩)
      (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd_r_12 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective (injective_fundamentalPoint 2 F), Nat.card_fin,
    ha₁, ha₂, ha₃]

/-- `joinLine x y` contains `p` iff `joinLine p x` contains `y`, when `p ≠ x` and `x ≠ y`. -/
theorem mem_joinLine_iff_of_ne {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {p x y : Projectivization F V} (hpx : p ≠ x) (hxy : x ≠ y) :
    p ∈ Projectivization.joinLine x y ↔ y ∈ Projectivization.joinLine p x := by
  have h2_xy : Module.finrank F (Projectivization.joinLine x y).submodule = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hxy
  have h2_px : Module.finrank F (Projectivization.joinLine p x).submodule = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpx
  have _ : FiniteDimensional F (Projectivization.joinLine x y).submodule :=
    Module.finite_of_finrank_pos (by omega)
  have _ : FiniteDimensional F (Projectivization.joinLine p x).submodule :=
    Module.finite_of_finrank_pos (by omega)
  constructor
  · intro hp
    have hle : Projectivization.joinLine p x ≤ Projectivization.joinLine x y :=
      Projectivization.joinLine_le_iff.mpr ⟨hp, Projectivization.mem_joinLine_left x y⟩
    have heq : Projectivization.joinLine p x = Projectivization.joinLine x y :=
      Projectivization.Subspace.submodule.injective
        (Submodule.eq_of_le_of_finrank_eq
          (Projectivization.Subspace.submodule.monotone hle) (h2_px.trans h2_xy.symm))
    rw [heq]
    exact Projectivization.mem_joinLine_right x y
  · intro hy
    have hle : Projectivization.joinLine x y ≤ Projectivization.joinLine p x :=
      Projectivization.joinLine_le_iff.mpr ⟨Projectivization.mem_joinLine_right p x, hy⟩
    have heq : Projectivization.joinLine x y = Projectivization.joinLine p x :=
      Projectivization.Subspace.submodule.injective
        (Submodule.eq_of_le_of_finrank_eq
          (Projectivization.Subspace.submodule.monotone hle) (h2_xy.trans h2_px.symm))
    rw [heq]
    exact Projectivization.mem_joinLine_left p x

/-- The join line $P_0 P_1$ in $\mathrm{PG}(2, F)$ equals the coordinate hyperplane $X_2 = 0$. -/
theorem joinLine_fundamentalPoint_zero_one_eq_coordHyperplane {F : Type*} [Field F] :
    Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 1) =
      coordHyperplane (![0, 0, 1] : Fin 3 → F) := by
  have hle : Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 1) ≤
      coordHyperplane (![0, 0, 1] : Fin 3 → F) := by
    rw [Projectivization.joinLine_le_iff, fundamentalPoint_mem_coordHyperplane_iff,
      fundamentalPoint_mem_coordHyperplane_iff]
    exact ⟨rfl, rfl⟩
  have hdim1 : Module.finrank F
      (Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 1)).submodule = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
      (by rw [ne_eq, fundamentalPoint_inj]; decide)
  have hhp : IsHyperplane (coordHyperplane (![0, 0, 1] : Fin 3 → F)) :=
    isHyperplane_coordHyperplane_iff.mpr
      (fun h ↦ one_ne_zero (α := F) (by simpa using congr_fun h 2))
  rw [← isProjectiveLine_iff_isHyperplane_pg_two, isProjectiveLine_iff] at hhp
  exact Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone hle) (hdim1.trans hhp.symm))

/-- The join line $P_0 P_2$ in $\mathrm{PG}(2, F)$ equals the coordinate hyperplane $X_1 = 0$. -/
theorem joinLine_fundamentalPoint_zero_two_eq_coordHyperplane {F : Type*} [Field F] :
    Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 2) =
      coordHyperplane (![0, 1, 0] : Fin 3 → F) := by
  have hle : Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 2) ≤
      coordHyperplane (![0, 1, 0] : Fin 3 → F) := by
    rw [Projectivization.joinLine_le_iff, fundamentalPoint_mem_coordHyperplane_iff,
      fundamentalPoint_mem_coordHyperplane_iff]
    exact ⟨rfl, rfl⟩
  have hdim1 : Module.finrank F
      (Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 2)).submodule = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
      (by rw [ne_eq, fundamentalPoint_inj]; decide)
  have hhp : IsHyperplane (coordHyperplane (![0, 1, 0] : Fin 3 → F)) :=
    isHyperplane_coordHyperplane_iff.mpr
      (fun h ↦ one_ne_zero (α := F) (by simpa using congr_fun h 1))
  rw [← isProjectiveLine_iff_isHyperplane_pg_two, isProjectiveLine_iff] at hhp
  exact Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone hle) (hdim1.trans hhp.symm))

/-- The join line $P_1 P_2$ in $\mathrm{PG}(2, F)$ equals the coordinate hyperplane $X_0 = 0$. -/
theorem joinLine_fundamentalPoint_one_two_eq_coordHyperplane {F : Type*} [Field F] :
    Projectivization.joinLine (fundamentalPoint 2 F 1) (fundamentalPoint 2 F 2) =
      coordHyperplane (![1, 0, 0] : Fin 3 → F) := by
  have hle : Projectivization.joinLine (fundamentalPoint 2 F 1) (fundamentalPoint 2 F 2) ≤
      coordHyperplane (![1, 0, 0] : Fin 3 → F) := by
    rw [Projectivization.joinLine_le_iff, fundamentalPoint_mem_coordHyperplane_iff,
      fundamentalPoint_mem_coordHyperplane_iff]
    exact ⟨rfl, rfl⟩
  have hdim1 : Module.finrank F
      (Projectivization.joinLine (fundamentalPoint 2 F 1) (fundamentalPoint 2 F 2)).submodule = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
      (by rw [ne_eq, fundamentalPoint_inj]; decide)
  have hhp : IsHyperplane (coordHyperplane (![1, 0, 0] : Fin 3 → F)) :=
    isHyperplane_coordHyperplane_iff.mpr
      (fun h ↦ one_ne_zero (α := F) (by simpa using congr_fun h 0))
  rw [← isProjectiveLine_iff_isHyperplane_pg_two, isProjectiveLine_iff] at hhp
  exact Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone hle) (hdim1.trans hhp.symm))

/-- The fundamental point $P_0$ does not lie on the opposite side $P_1 P_2$. -/
theorem notMem_joinLine_one_two_fundamentalPoint_zero {F : Type*} [Field F] :
    fundamentalPoint 2 F 0 ∉
      Projectivization.joinLine (fundamentalPoint 2 F 1) (fundamentalPoint 2 F 2) := by
  rw [joinLine_fundamentalPoint_one_two_eq_coordHyperplane,
    fundamentalPoint_mem_coordHyperplane_iff]
  exact one_ne_zero

/-- Complement of `{P_0}` in `joinLine P_0 P_1`. -/
theorem joinLine_zero_one_sdiff_zero {F : Type*} [Field F] :
    (Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 1) :
        Set (PG 2 F)) \ {fundamentalPoint 2 F 0} =
      edgeInterior (fundamentalPoint 2 F) 0 1 ∪ {fundamentalPoint 2 F 1} := by
  ext Q
  simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Set.mem_union,
    mem_edgeInterior_iff]
  constructor
  · rintro ⟨hQ, hne0⟩
    by_cases hne1 : Q = fundamentalPoint 2 F 1
    · exact Or.inr hne1
    · exact Or.inl ⟨hQ, hne0, hne1⟩
  · rintro (⟨hQ, hne0, _⟩ | rfl)
    · exact ⟨hQ, hne0⟩
    · exact ⟨Projectivization.mem_joinLine_right _ _, by rw [fundamentalPoint_inj]; decide⟩

/-- Complement of `{P_0}` in `joinLine P_0 P_2`. -/
theorem joinLine_zero_two_sdiff_zero {F : Type*} [Field F] :
    (Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 2) :
        Set (PG 2 F)) \ {fundamentalPoint 2 F 0} =
      edgeInterior (fundamentalPoint 2 F) 0 2 ∪ {fundamentalPoint 2 F 2} := by
  ext Q
  simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Set.mem_union,
    mem_edgeInterior_iff]
  constructor
  · rintro ⟨hQ, hne0⟩
    by_cases hne2 : Q = fundamentalPoint 2 F 2
    · exact Or.inr hne2
    · exact Or.inl ⟨hQ, hne0, hne2⟩
  · rintro (⟨hQ, hne0, _⟩ | rfl)
    · exact ⟨hQ, hne0⟩
    · exact ⟨Projectivization.mem_joinLine_right _ _, by rw [fundamentalPoint_inj]; decide⟩

/-- Two distinct points $x, y \ne P_0$ on the fundamental triangle span a line through $P_0$ if
and only if both lie on $P_0 P_1$ or both lie on $P_0 P_2$. -/
theorem fundamentalPoint_zero_mem_joinLine_simplexEdges_iff {F : Type*} [Field F]
    {x y : PG 2 F} (hx : x ∈ simplexEdges (fundamentalPoint 2 F))
    (hy : y ∈ simplexEdges (fundamentalPoint 2 F))
    (hx0 : x ≠ fundamentalPoint 2 F 0) (hy0 : y ≠ fundamentalPoint 2 F 0) (hxy : x ≠ y) :
    fundamentalPoint 2 F 0 ∈ Projectivization.joinLine x y ↔
      (x ∈ Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 1) ∧
        y ∈ Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 1)) ∨
      (x ∈ Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 2) ∧
        y ∈ Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 2)) := by
  let P := fundamentalPoint 2 F
  constructor
  · intro hp
    have hy_in : y ∈ Projectivization.joinLine (P 0) x :=
      (mem_joinLine_iff_of_ne hx0.symm hxy).mp hp
    rcases mem_simplexEdges_pg_two_iff.mp hx with ⟨i, rfl⟩ | hx01 | hx12 | hx02
    · fin_cases i
      · exact False.elim (hx0 rfl)
      · exact Or.inl ⟨Projectivization.mem_joinLine_right _ _, hy_in⟩
      · exact Or.inr ⟨Projectivization.mem_joinLine_right _ _, hy_in⟩
    · have heq : Projectivization.joinLine (P 0) x = Projectivization.joinLine (P 0) (P 1) := by
        have hle : Projectivization.joinLine (P 0) x ≤ Projectivization.joinLine (P 0) (P 1) :=
          Projectivization.joinLine_le_iff.mpr
            ⟨Projectivization.mem_joinLine_left _ _, (mem_edgeInterior_iff.mp hx01).1⟩
        exact Projectivization.Subspace.submodule.injective
          (Submodule.eq_of_le_of_finrank_eq
            (Projectivization.Subspace.submodule.monotone hle)
            ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hx0.symm).trans
              (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
                (by rw [ne_eq, fundamentalPoint_inj]; decide)).symm))
      exact Or.inl ⟨(mem_edgeInterior_iff.mp hx01).1, heq ▸ hy_in⟩
    · exfalso
      rw [← range_planarSidePoint23] at hx12
      obtain ⟨b, rfl⟩ := hx12
      let H := coordHyperplane (![0, (b : F), -1] : Fin 3 → F)
      have h0H : P 0 ∈ H := by
        rw [fundamentalPoint_mem_coordHyperplane_iff]; rfl
      have hxH : planarSidePoint23 b ∈ H := by
        rw [planarSidePoint23_def, mem_coordHyperplane_mk_iff, Fin.sum_univ_three]
        simp [mul_comm]
      have hyH : y ∈ H :=
        (Projectivization.joinLine_le_iff.mpr ⟨h0H, hxH⟩) hy_in
      rcases mem_simplexEdges_pg_two_iff.mp hy with ⟨j, rfl⟩ | hy01 | hy12 | hy02
      · fin_cases j
        · exact hy0 rfl
        · rw [fundamentalPoint_mem_coordHyperplane_iff] at hyH
          exact b.ne_zero (by simp at hyH)
        · rw [fundamentalPoint_mem_coordHyperplane_iff] at hyH
          exact one_ne_zero (α := F) (by simpa using neg_eq_zero.mp hyH)
      · rw [← range_planarSidePoint12] at hy01
        obtain ⟨a, rfl⟩ := hy01
        rw [planarSidePoint12_def, mem_coordHyperplane_mk_iff, Fin.sum_univ_three] at hyH
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_mul, zero_add, mul_neg, mul_zero, add_zero, neg_eq_zero, mul_eq_zero] at hyH
        exact hyH.elim b.ne_zero a.ne_zero
      · rw [← range_planarSidePoint23] at hy12
        obtain ⟨b', rfl⟩ := hy12
        rw [planarSidePoint23_def, mem_coordHyperplane_mk_iff, Fin.sum_univ_three] at hyH
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_mul, zero_add, mul_one, neg_one_mul] at hyH
        exact hxy (congr_arg planarSidePoint23 (Units.ext (by linear_combination hyH)))
      · rw [← range_planarSidePoint13] at hy02
        obtain ⟨c, rfl⟩ := hy02
        rw [planarSidePoint13_def, mem_coordHyperplane_mk_iff, Fin.sum_univ_three] at hyH
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_mul, mul_zero, add_zero, zero_add, neg_one_mul] at hyH
        exact c.ne_zero (neg_eq_zero.mp hyH)
    · have heq : Projectivization.joinLine (P 0) x = Projectivization.joinLine (P 0) (P 2) :=
        Projectivization.Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
          (Projectivization.Subspace.submodule.monotone (Projectivization.joinLine_le_iff.mpr
            ⟨Projectivization.mem_joinLine_left _ _, (mem_edgeInterior_iff.mp hx02).1⟩))
          ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hx0.symm).trans
            (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
              (by rw [ne_eq, fundamentalPoint_inj]; decide)).symm))
      exact Or.inr ⟨(mem_edgeInterior_iff.mp hx02).1, heq ▸ hy_in⟩
  · rintro (⟨hxL, hyL⟩ | ⟨hxL, hyL⟩)
    · have heq : Projectivization.joinLine x y = Projectivization.joinLine (P 0) (P 1) :=
        Projectivization.Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
          (Projectivization.Subspace.submodule.monotone
            (Projectivization.joinLine_le_iff.mpr ⟨hxL, hyL⟩))
          ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hxy).trans
            (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
              (by rw [ne_eq, fundamentalPoint_inj]; decide)).symm))
      rw [heq]; exact Projectivization.mem_joinLine_left _ _
    · have heq : Projectivization.joinLine x y = Projectivization.joinLine (P 0) (P 2) :=
        Projectivization.Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
          (Projectivization.Subspace.submodule.monotone
            (Projectivization.joinLine_le_iff.mpr ⟨hxL, hyL⟩))
          ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hxy).trans
            (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
              (by rw [ne_eq, fundamentalPoint_inj]; decide)).symm))
      rw [heq]; exact Projectivization.mem_joinLine_left _ _

/-- For any point set $S$ on the sides of the fundamental triangle containing $P_0, P_1, P_2$ with
edge-interior counts $a_1, a_2, a_3$, $\beta_{P_0}(S, 2)$ equals
$\binom{2 + a_1 + a_2 + a_3}{2} - \binom{a_2 + 1}{2} - \binom{a_3 + 1}{2}$. -/
theorem betaCount_two_fundamentalPoint_zero_of_subset_simplexEdges
    {F : Type*} [Field F] [Fintype F] {S : Set (PG 2 F)} {a₁ a₂ a₃ : ℕ}
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (ha₁ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 1 2) = a₁)
    (ha₂ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 2) = a₂)
    (ha₃ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 1) = a₃) :
    betaCount (fundamentalPoint 2 F 0) (setMultiset S) 2 =
      (2 + a₁ + a₂ + a₃).choose 2 - (a₂ + 1).choose 2 - (a₃ + 1).choose 2 := by
  classical
  let P := fundamentalPoint 2 F
  let Sfin : Finset (PG 2 F) := (Set.toFinite S).toFinset
  have hSfin_coe : (Sfin : Set (PG 2 F)) = S := Set.Finite.coe_toFinset _
  rw [setMultiset_def, betaCount_coe_finset]
  let S' : Finset (PG 2 F) := Sfin.erase (P 0)
  have hS'_card : S'.card = 2 + a₁ + a₂ + a₃ := by
    rw [Finset.card_erase_of_mem ((Set.Finite.mem_toFinset _).mpr (hP 0)),
      ← Set.ncard_coe_finset, hSfin_coe,
      ncard_triangle_sides_of_edgeInterior_counts hP hS ha₁ ha₂ ha₃]
    omega
  have hfilt_sub : (Sfin.powersetCard 2).filter
      (fun A : Finset (PG 2 F) ↦ P 0 ∉ Projectivization.Subspace.span (A : Set (PG 2 F))) =
      (S'.powersetCard 2).filter
      (fun A : Finset (PG 2 F) ↦ P 0 ∉ Projectivization.Subspace.span (A : Set (PG 2 F))) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard, S', Finset.subset_erase]
    exact ⟨fun ⟨⟨hAS, hc⟩, hn⟩ ↦ ⟨⟨⟨hAS, fun h0 ↦ hn
        (Projectivization.Subspace.subset_span _ h0)⟩, hc⟩, hn⟩,
      fun ⟨⟨⟨hAS, _⟩, hc⟩, hn⟩ ↦ ⟨⟨hAS, hc⟩, hn⟩⟩
  rw [hfilt_sub]
  let U01 : Finset (PG 2 F) := S'.filter (fun Q ↦ Q ∈ Projectivization.joinLine (P 0) (P 1))
  let U02 : Finset (PG 2 F) := S'.filter (fun Q ↦ Q ∈ Projectivization.joinLine (P 0) (P 2))
  have hU01_coe : (U01 : Set (PG 2 F)) = (S ∩ edgeInterior P 0 1) ∪ {P 1} := by
    ext Q; simp only [U01, S', Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
      Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hne0, hQS⟩, hQL⟩
      have hdiff : Q ∈ (Projectivization.joinLine (P 0) (P 1) : Set (PG 2 F)) \ {P 0} :=
        ⟨hQL, hne0⟩
      rw [joinLine_zero_one_sdiff_zero] at hdiff
      exact hdiff.imp_left (fun h ↦ ⟨(Set.Finite.mem_toFinset _).mp hQS, h⟩)
    · rintro (⟨hQS, hQE⟩ | rfl)
      · exact ⟨⟨(mem_edgeInterior_iff.mp hQE).2.1, (Set.Finite.mem_toFinset _).mpr hQS⟩,
          (mem_edgeInterior_iff.mp hQE).1⟩
      · exact ⟨⟨by rw [ne_eq, fundamentalPoint_inj]; decide,
          (Set.Finite.mem_toFinset _).mpr (hP 1)⟩, Projectivization.mem_joinLine_right _ _⟩
  have hU02_coe : (U02 : Set (PG 2 F)) = (S ∩ edgeInterior P 0 2) ∪ {P 2} := by
    ext Q; simp only [U02, S', Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
      Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hne0, hQS⟩, hQL⟩
      have hdiff : Q ∈ (Projectivization.joinLine (P 0) (P 2) : Set (PG 2 F)) \ {P 0} :=
        ⟨hQL, hne0⟩
      rw [joinLine_zero_two_sdiff_zero] at hdiff
      exact hdiff.imp_left (fun h ↦ ⟨(Set.Finite.mem_toFinset _).mp hQS, h⟩)
    · rintro (⟨hQS, hQE⟩ | rfl)
      · exact ⟨⟨(mem_edgeInterior_iff.mp hQE).2.1, (Set.Finite.mem_toFinset _).mpr hQS⟩,
          (mem_edgeInterior_iff.mp hQE).1⟩
      · exact ⟨⟨by rw [ne_eq, fundamentalPoint_inj]; decide,
          (Set.Finite.mem_toFinset _).mpr (hP 2)⟩, Projectivization.mem_joinLine_right _ _⟩
  have hU01_card : U01.card = a₃ + 1 := by
    rw [← Set.ncard_coe_finset, hU01_coe,
      Set.ncard_union_eq (Set.disjoint_singleton_right.mpr (by
        rintro ⟨_, h1⟩; exact (mem_edgeInterior_iff.mp h1).2.2 rfl))
        (Set.toFinite _) (Set.toFinite _), ha₃, Set.ncard_singleton]
  have hU02_card : U02.card = a₂ + 1 := by
    rw [← Set.ncard_coe_finset, hU02_coe,
      Set.ncard_union_eq (Set.disjoint_singleton_right.mpr (by
        rintro ⟨_, h2⟩; exact (mem_edgeInterior_iff.mp h2).2.2 rfl))
        (Set.toFinite _) (Set.toFinite _), ha₂, Set.ncard_singleton]
  have hU_disj : Disjoint U01 U02 := by
    rw [Finset.disjoint_left]
    intro Q h1 h2
    have hQ1 : Q ∈ coordHyperplane (![0, 0, 1] : Fin 3 → F) := by
      rw [← joinLine_fundamentalPoint_zero_one_eq_coordHyperplane]
      exact (Finset.mem_filter.mp h1).2
    have hQ2 : Q ∈ coordHyperplane (![0, 1, 0] : Fin 3 → F) := by
      rw [← joinLine_fundamentalPoint_zero_two_eq_coordHyperplane]
      exact (Finset.mem_filter.mp h2).2
    rw [mem_coordHyperplane_iff, Fin.sum_univ_three] at hQ1 hQ2
    have hr2 : Q.rep 2 = 0 := by simpa using hQ1
    have hr1 : Q.rep 1 = 0 := by simpa using hQ2
    have hQ_eq : Q = P 0 := by
      dsimp only [P]
      rw [← Q.mk_rep, fundamentalPoint_def, Projectivization.mk_eq_mk_iff']
      refine ⟨Q.rep 0, funext fun k ↦ ?_⟩
      fin_cases k
      · simp
      · simp [hr1]
      · simp [hr2]
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1 hQ_eq
  let bad : Finset (Finset (PG 2 F)) :=
    (S'.powersetCard 2).filter
      (fun A : Finset (PG 2 F) ↦ P 0 ∈ Projectivization.Subspace.span (A : Set (PG 2 F)))
  have hbad_eq : bad = U01.powersetCard 2 ∪ U02.powersetCard 2 := by
    ext A; simp only [bad, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union]
    constructor
    · rintro ⟨⟨hAS', hc⟩, hp0⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
      have hxS' : x ∈ S' := hAS' (Finset.mem_insert_self x {y})
      have hyS' : y ∈ S' := hAS' (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rw [Finset.coe_insert, Finset.coe_singleton, ← Projectivization.joinLine_def] at hp0
      have hiff := (fundamentalPoint_zero_mem_joinLine_simplexEdges_iff
        (hS ((Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hxS').2))
        (hS ((Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hyS').2))
        (Finset.mem_erase.mp hxS').1 (Finset.mem_erase.mp hyS').1 hxy).mp hp0
      rcases hiff with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
      · refine Or.inl ⟨fun z hz ↦ ?_, Finset.card_pair hxy⟩
        rcases Finset.mem_insert.mp hz with rfl | hzy
        · exact Finset.mem_filter.mpr ⟨hxS', hx1⟩
        · rw [Finset.mem_singleton.mp hzy]; exact Finset.mem_filter.mpr ⟨hyS', hy1⟩
      · refine Or.inr ⟨fun z hz ↦ ?_, Finset.card_pair hxy⟩
        rcases Finset.mem_insert.mp hz with rfl | hzy
        · exact Finset.mem_filter.mpr ⟨hxS', hx2⟩
        · rw [Finset.mem_singleton.mp hzy]; exact Finset.mem_filter.mpr ⟨hyS', hy2⟩
    · rintro (⟨hAU1, hc⟩ | ⟨hAU2, hc⟩)
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
        have hx1 := Finset.mem_filter.mp (hAU1 (Finset.mem_insert_self x {y}))
        have hy1 := Finset.mem_filter.mp
          (hAU1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
        refine ⟨⟨hAU1.trans (Finset.filter_subset _ _), Finset.card_pair hxy⟩, ?_⟩
        rw [Finset.coe_insert, Finset.coe_singleton, ← Projectivization.joinLine_def]
        exact (fundamentalPoint_zero_mem_joinLine_simplexEdges_iff
          (hS ((Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hx1.1).2))
          (hS ((Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hy1.1).2))
          (Finset.mem_erase.mp hx1.1).1 (Finset.mem_erase.mp hy1.1).1 hxy).mpr
          (Or.inl ⟨hx1.2, hy1.2⟩)
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
        have hx2 := Finset.mem_filter.mp (hAU2 (Finset.mem_insert_self x {y}))
        have hy2 := Finset.mem_filter.mp
          (hAU2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
        refine ⟨⟨hAU2.trans (Finset.filter_subset _ _), Finset.card_pair hxy⟩, ?_⟩
        rw [Finset.coe_insert, Finset.coe_singleton, ← Projectivization.joinLine_def]
        exact (fundamentalPoint_zero_mem_joinLine_simplexEdges_iff
          (hS ((Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hx2.1).2))
          (hS ((Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hy2.1).2))
          (Finset.mem_erase.mp hx2.1).1 (Finset.mem_erase.mp hy2.1).1 hxy).mpr
          (Or.inr ⟨hx2.2, hy2.2⟩)
  have hpow_disj : Disjoint (U01.powersetCard 2) (U02.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    obtain ⟨x, _, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp h1).2
    exact Finset.disjoint_left.mp hU_disj
      ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self x _))
      ((Finset.mem_powersetCard.mp h2).1 (Finset.mem_insert_self x _))
  have hbad_card : bad.card = (a₃ + 1).choose 2 + (a₂ + 1).choose 2 := by
    rw [hbad_eq, Finset.card_union_of_disjoint hpow_disj, Finset.card_powersetCard,
      Finset.card_powersetCard, hU01_card, hU02_card]
  have hcompl := congr_arg Finset.card (Finset.filter_union_filter_not_eq
    (s := S'.powersetCard 2)
    (p := fun A : Finset (PG 2 F) ↦ P 0 ∈ Projectivization.Subspace.span (A : Set (PG 2 F))))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
    Finset.card_powersetCard, hS'_card] at hcompl
  change bad.card + ((S'.powersetCard 2).filter
    (fun A : Finset (PG 2 F) ↦ P 0 ∉ Projectivization.Subspace.span (A : Set (PG 2 F)))).card =
    (2 + a₁ + a₂ + a₃).choose 2 at hcompl
  rw [hbad_card] at hcompl; omega

/-- If a finite set $A \subseteq \mathrm{PG}(2, F)$ has $|A| \ge 2$ and its span avoids a point
$P$, then $\mathrm{span}(A)$ is a projective line. -/
theorem isProjectiveLine_span_of_two_le_card_notMem {F : Type*} [Field F]
    {A : Finset (PG 2 F)} (hcard : 2 ≤ A.card) {P : PG 2 F}
    (hP : P ∉ Projectivization.Subspace.span (A : Set (PG 2 F))) :
    IsProjectiveLine (Projectivization.Subspace.span (A : Set (PG 2 F))) := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  let L := Projectivization.Subspace.span (A : Set (PG 2 F))
  have hxyL : Projectivization.joinLine x y ≤ L :=
    Projectivization.joinLine_le_iff.mpr
      ⟨Projectivization.Subspace.subset_span _ hx, Projectivization.Subspace.subset_span _ hy⟩
  have hge2 : 2 ≤ Module.finrank F L.submodule := by
    have := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hxyL)
    rwa [Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hxy] at this
  have hlt3 : Module.finrank F L.submodule < 3 := by
    have hle := Submodule.finrank_le L.submodule
    rw [Module.finrank_fin_fun] at hle
    refine lt_of_le_of_ne hle fun h3 ↦ hP ?_
    have htop : L.submodule = ⊤ := Submodule.eq_top_of_finrank_eq
      (h3.trans (Module.finrank_fin_fun (R := F) (n := 3)).symm)
    have hLtop : L = ⊤ := Projectivization.Subspace.submodule.injective
      (htop.trans Projectivization.Subspace.submodule.map_top.symm)
    change P ∈ (L : Set (PG 2 F))
    rw [hLtop, Projectivization.Subspace.coe_top]
    exact Set.mem_univ P
  rw [isProjectiveLine_iff]
  change Module.finrank F L.submodule = 2
  omega

/-- A projective line containing $P_1$ and avoiding $P_0, P_2$ meets the sides of the fundamental
triangle in at most $2$ points. -/
theorem ncard_inter_simplexEdges_le_two_of_mem_one_notMem {F : Type*} [Field F]
    {L : Projectivization.Subspace F (Fin 3 → F)} (hL : IsProjectiveLine L)
    (h0 : fundamentalPoint 2 F 0 ∉ L) (h1 : fundamentalPoint 2 F 1 ∈ L)
    (h2 : fundamentalPoint 2 F 2 ∉ L) :
    Set.ncard ((L : Set (PG 2 F)) ∩ simplexEdges (fundamentalPoint 2 F)) ≤ 2 := by
  obtain ⟨c, _, rfl⟩ := exists_coordHyperplane_of_isHyperplane
    (isProjectiveLine_iff_isHyperplane_pg_two.mp hL)
  rw [fundamentalPoint_mem_coordHyperplane_iff] at h0 h1 h2
  let γ : Fˣ := Units.mk0 (-(c 0 * (c 2)⁻¹))
    (neg_ne_zero.mpr (mul_ne_zero h0 (inv_ne_zero h2)))
  have hsub : ((coordHyperplane c : Set (PG 2 F)) ∩ simplexEdges (fundamentalPoint 2 F)) ⊆
      {fundamentalPoint 2 F 1, planarSidePoint13 γ} := by
    rintro Q ⟨hQL, hQE⟩
    rcases mem_simplexEdges_pg_two_iff.mp hQE with ⟨i, rfl⟩ | h01 | h12 | h02
    · fin_cases i
      · exact False.elim (h0 ((fundamentalPoint_mem_coordHyperplane_iff 0).mp hQL))
      · exact Set.mem_insert _ _
      · exact False.elim (h2 ((fundamentalPoint_mem_coordHyperplane_iff 2).mp hQL))
    · rw [← range_planarSidePoint12] at h01
      obtain ⟨a, rfl⟩ := h01
      rw [SetLike.mem_coe, planarSidePoint12_def, mem_coordHyperplane_mk_iff,
        Fin.sum_univ_three] at hQL
      exact False.elim (h0 (by simpa [h1] using hQL))
    · rw [← range_planarSidePoint23] at h12
      obtain ⟨b, rfl⟩ := h12
      rw [SetLike.mem_coe, planarSidePoint23_def, mem_coordHyperplane_mk_iff,
        Fin.sum_univ_three] at hQL
      have hcb : c 2 * (b : F) = 0 := by simpa [h1] using hQL
      exact False.elim ((mul_eq_zero.mp hcb).elim h2 b.ne_zero)
    · rw [← range_planarSidePoint13] at h02
      obtain ⟨u, rfl⟩ := h02
      rw [SetLike.mem_coe, planarSidePoint13_def, mem_coordHyperplane_mk_iff,
        Fin.sum_univ_three] at hQL
      have hu : u = γ := Units.ext (by
        simp only [γ, Units.val_mk0]
        have hrel : c 0 + c 2 * (u : F) = 0 := by simpa [h1] using hQL
        field_simp [h2]
        linear_combination hrel)
      exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (congr_arg planarSidePoint13 hu))
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))

/-- A projective line containing $P_2$ and avoiding $P_0, P_1$ meets the sides of the fundamental
triangle in at most $2$ points. -/
theorem ncard_inter_simplexEdges_le_two_of_mem_two_notMem {F : Type*} [Field F]
    {L : Projectivization.Subspace F (Fin 3 → F)} (hL : IsProjectiveLine L)
    (h0 : fundamentalPoint 2 F 0 ∉ L) (h1 : fundamentalPoint 2 F 1 ∉ L)
    (h2 : fundamentalPoint 2 F 2 ∈ L) :
    Set.ncard ((L : Set (PG 2 F)) ∩ simplexEdges (fundamentalPoint 2 F)) ≤ 2 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let e := permLinearEquiv F σ
  let L' := Projectivization.Subspace.map e.toLinearMap e.injective L
  have hL' : IsProjectiveLine L' := (isProjectiveLine_map_iff e).mpr hL
  have hmem_iff : ∀ i : Fin 3, fundamentalPoint 2 F (σ i) ∈ L' ↔ fundamentalPoint 2 F i ∈ L := by
    intro i
    rw [← mapEquiv_permLinearEquiv_fundamentalPoint σ i]
    change Projectivization.mapEquiv e (fundamentalPoint 2 F i) ∈ (L' : Set (PG 2 F)) ↔ _
    rw [Projectivization.Subspace.coe_map]
    change Projectivization.map e.toLinearMap e.injective (fundamentalPoint 2 F i) ∈
      Projectivization.map e.toLinearMap e.injective '' (L : Set (PG 2 F)) ↔ _
    exact (Projectivization.map_injective e.toLinearMap e.injective).mem_set_image
  have h0' : fundamentalPoint 2 F 0 ∉ L' := by
    have h := (hmem_iff 0).not.mpr h0
    rwa [show σ 0 = 0 from rfl] at h
  have h1' : fundamentalPoint 2 F 1 ∈ L' := by
    have h := (hmem_iff 2).mpr h2
    rwa [show σ 2 = 1 from rfl] at h
  have h2' : fundamentalPoint 2 F 2 ∉ L' := by
    have h := (hmem_iff 1).not.mpr h1
    rwa [show σ 1 = 2 from rfl] at h
  have him : ((L' : Set (PG 2 F)) ∩ simplexEdges (fundamentalPoint 2 F)) =
      Projectivization.mapEquiv e ''
        ((L : Set (PG 2 F)) ∩ simplexEdges (fundamentalPoint 2 F)) := by
    conv_lhs => rw [← image_permLinearEquiv_simplexEdges σ, Projectivization.Subspace.coe_map]
    change (Projectivization.mapEquiv e '' (L : Set (PG 2 F))) ∩
      (Projectivization.mapEquiv e '' simplexEdges (fundamentalPoint 2 F)) = _
    exact (Set.image_inter (Projectivization.mapEquiv e).injective).symm
  have hle := ncard_inter_simplexEdges_le_two_of_mem_one_notMem hL' h0' h1' h2'
  rwa [him, Set.ncard_image_of_injective _ (Projectivization.mapEquiv e).injective] at hle

/-- Cardinality of $S \cap P_1 P_2$ when $P_1, P_2 \in S$ and the open edge $P_1 P_2$ has $a_1$
points of $S$. -/
theorem side_inter_joinLine_one_two_card {F : Type*} [Field F] [Finite F]
    {S : Set (PG 2 F)} {a₁ : ℕ} (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (ha₁ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 1 2) = a₁) :
    Set.ncard (S ∩ (Projectivization.joinLine (fundamentalPoint 2 F 1)
      (fundamentalPoint 2 F 2) : Set (PG 2 F))) = a₁ + 2 := by
  let P := fundamentalPoint 2 F
  have heq : S ∩ (Projectivization.joinLine (P 1) (P 2) : Set (PG 2 F)) =
      (S ∩ edgeInterior P 1 2) ∪ {P 1, P 2} := by
    ext Q; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_union, mem_edgeInterior_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hQS, hQL⟩
      by_cases hQ1 : Q = P 1
      · exact Or.inr (Or.inl hQ1)
      · by_cases hQ2 : Q = P 2
        · exact Or.inr (Or.inr hQ2)
        · exact Or.inl ⟨hQS, hQL, hQ1, hQ2⟩
    · rintro (⟨hQS, hQL, _, _⟩ | rfl | rfl)
      · exact ⟨hQS, hQL⟩
      · exact ⟨hP 1, Projectivization.mem_joinLine_left _ _⟩
      · exact ⟨hP 2, Projectivization.mem_joinLine_right _ _⟩
  have hdisj : Disjoint (S ∩ edgeInterior P 1 2) ({P 1, P 2} : Set (PG 2 F)) := by
    rw [Set.disjoint_left]; rintro Q ⟨_, hQE⟩ (rfl | rfl)
    · exact (mem_edgeInterior_iff.mp hQE).2.1 rfl
    · exact (mem_edgeInterior_iff.mp hQE).2.2 rfl
  have _ : Finite (Fin 3 → F) := Module.finite_of_finite F
  rw [heq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ha₁,
    Set.ncard_pair (by rw [ne_eq, fundamentalPoint_inj]; decide)]

/-- For any point set $S$ on the sides of the fundamental triangle containing $P_0, P_1, P_2$ with
$a_1$ non-fundamental points on $P_1 P_2$ and any $s \ge 3$, $\beta_{P_0}(S, s)$ equals
$\binom{a_1 + 2}{s} + (\text{if } s = 3 \text{ then } \mathrm{generalThreeSecantCount}(S)$
else $0)$. -/
theorem betaCount_ge_three_fundamentalPoint_zero_of_subset_simplexEdges
    {F : Type*} [Field F] [Fintype F] {S : Set (PG 2 F)} {a₁ : ℕ}
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (ha₁ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 1 2) = a₁)
    {s : ℕ} (hs : 3 ≤ s) :
    betaCount (fundamentalPoint 2 F 0) (setMultiset S) s =
      (a₁ + 2).choose s + (if s = 3 then generalThreeSecantCount S else 0) := by
  classical
  let P := fundamentalPoint 2 F
  let Sfin : Finset (PG 2 F) := (Set.toFinite S).toFinset
  rw [setMultiset_def, betaCount_coe_finset]
  let L12 := Projectivization.joinLine (P 1) (P 2)
  let Side12 : Finset (PG 2 F) := Sfin.filter (· ∈ L12)
  have hSide12_card : Side12.card = a₁ + 2 := by
    rw [← Set.ncard_coe_finset]
    have hcoe : (Side12 : Set (PG 2 F)) = S ∩ (L12 : Set (PG 2 F)) := by
      ext Q; simp [Side12, Sfin, L12]
    rw [hcoe]
    exact side_inter_joinLine_one_two_card hP ha₁
  let good : Finset (Finset (PG 2 F)) :=
    (Sfin.powersetCard s).filter
      (fun A : Finset (PG 2 F) ↦ P 0 ∉ Projectivization.Subspace.span (A : Set (PG 2 F)))
  let partSide : Finset (Finset (PG 2 F)) := Side12.powersetCard s
  let partGen : Finset (Finset (PG 2 F)) :=
    good.filter (fun A : Finset (PG 2 F) ↦
      IsGeneralLine P (Projectivization.Subspace.span (A : Set (PG 2 F))))
  have hSide_sub_good : partSide ⊆ good := by
    intro A hA
    obtain ⟨hASide, hc⟩ := Finset.mem_powersetCard.mp hA
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hASide.trans (Finset.filter_subset _ _), hc⟩, ?_⟩
    have hle : Projectivization.Subspace.span (A : Set (PG 2 F)) ≤ L12 := by
      rw [Projectivization.Subspace.span_le_subspace_iff]
      intro Q hQ; exact (Finset.mem_filter.mp (hASide (Finset.mem_coe.mp hQ))).2
    exact fun h0 ↦ notMem_joinLine_one_two_fundamentalPoint_zero (hle h0)
  have hspan_partSide :
      ∀ A ∈ partSide, Projectivization.Subspace.span (A : Set (PG 2 F)) = L12 := by
    intro A hA
    obtain ⟨hASide, hc⟩ := Finset.mem_powersetCard.mp hA
    have hle : Projectivization.Subspace.span (A : Set (PG 2 F)) ≤ L12 := by
      rw [Projectivization.Subspace.span_le_subspace_iff]
      intro Q hQ; exact (Finset.mem_filter.mp (hASide (Finset.mem_coe.mp hQ))).2
    have hline : IsProjectiveLine (Projectivization.Subspace.span (A : Set (PG 2 F))) :=
      isProjectiveLine_span_of_two_le_card_notMem (by omega)
        (Finset.mem_filter.mp (hSide_sub_good hA)).2
    have hL12_dim : Module.finrank F L12.submodule = 2 :=
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
        (by rw [ne_eq, fundamentalPoint_inj]; decide)
    exact Projectivization.Subspace.submodule.injective
      (Submodule.eq_of_le_of_finrank_eq
        (Projectivization.Subspace.submodule.monotone hle)
        ((isProjectiveLine_iff.mp hline).trans hL12_dim.symm))
  have hgood_eq : good = partSide ∪ partGen := by
    ext A; simp only [Finset.mem_union]
    refine ⟨fun hA ↦ ?_, fun hA ↦ hA.elim (fun h ↦ hSide_sub_good h)
      (fun h ↦ (Finset.mem_filter.mp h).1)⟩
    obtain ⟨hApow, hn0⟩ := Finset.mem_filter.mp hA
    obtain ⟨hASfin, hc⟩ := Finset.mem_powersetCard.mp hApow
    let L := Projectivization.Subspace.span (A : Set (PG 2 F))
    have hline : IsProjectiveLine L :=
      isProjectiveLine_span_of_two_le_card_notMem (by omega) hn0
    have hAL_sub : (A : Set (PG 2 F)) ⊆ (L : Set (PG 2 F)) ∩ simplexEdges P := fun Q hQ ↦
      ⟨Projectivization.Subspace.subset_span _ hQ,
       hS ((Set.Finite.mem_toFinset _).mp (hASfin (Finset.mem_coe.mp hQ)))⟩
    have hcard_le_inter : s ≤ Set.ncard ((L : Set (PG 2 F)) ∩ simplexEdges P) := by
      rw [← hc, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hAL_sub (Set.toFinite _)
    by_cases h1 : P 1 ∈ L
    · by_cases h2 : P 2 ∈ L
      · left
        have hL12_le : L12 ≤ L := Projectivization.joinLine_le_iff.mpr ⟨h1, h2⟩
        have hL12_dim : Module.finrank F L12.submodule = 2 :=
          Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
            (by rw [ne_eq, fundamentalPoint_inj]; decide)
        have hL_eq : L12 = L := Projectivization.Subspace.submodule.injective
          (Submodule.eq_of_le_of_finrank_eq
            (Projectivization.Subspace.submodule.monotone hL12_le)
            (hL12_dim.trans (isProjectiveLine_iff.mp hline).symm))
        refine Finset.mem_powersetCard.mpr ⟨fun Q hQ ↦ Finset.mem_filter.mpr ⟨hASfin hQ, ?_⟩, hc⟩
        rw [hL_eq]; exact Projectivization.Subspace.subset_span _ hQ
      · have hle2 : Set.ncard ((L : Set (PG 2 F)) ∩ simplexEdges P) ≤ 2 :=
          ncard_inter_simplexEdges_le_two_of_mem_one_notMem hline hn0 h1 h2
        omega
    · by_cases h2 : P 2 ∈ L
      · have hle2 : Set.ncard ((L : Set (PG 2 F)) ∩ simplexEdges P) ≤ 2 :=
          ncard_inter_simplexEdges_le_two_of_mem_two_notMem hline hn0 h1 h2
        omega
      · right
        refine Finset.mem_filter.mpr ⟨hA, isGeneralLine_iff.mpr ⟨hline, fun i ↦ ?_⟩⟩
        fin_cases i <;> assumption
  have hdisj_parts : Disjoint partSide partGen := by
    rw [Finset.disjoint_left]; intro A hSide hGen
    have hL := hspan_partSide A hSide
    have hgen := (isGeneralLine_iff.mp (Finset.mem_filter.mp hGen).2).2 1
    rw [hL] at hgen; exact hgen (Projectivization.mem_joinLine_left _ _)
  change good.card = _
  rw [hgood_eq, Finset.card_union_of_disjoint hdisj_parts,
    show partSide.card = (a₁ + 2).choose s by rw [Finset.card_powersetCard, hSide12_card]]
  congr 1; split_ifs with hs3
  · subst hs3
    let secSet : Set (Projectivization.Subspace F (Fin 3 → F)) :=
      {L | IsGeneralLine P L ∧ Set.ncard ((L : Set (PG 2 F)) ∩ S) = 3}
    let secFin : Finset (Projectivization.Subspace F (Fin 3 → F)) := (Set.toFinite secSet).toFinset
    have hsec_card : secFin.card = generalThreeSecantCount S := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, generalThreeSecantCount_def]
    rw [← hsec_card]
    refine Finset.card_bij
      (fun A _ ↦ Projectivization.Subspace.span (A : Set (PG 2 F)))
      (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ hspan_eq ↦ ?_) (fun L hL ↦ ?_)
    · obtain ⟨hAgood, hgen⟩ := Finset.mem_filter.mp hA
      obtain ⟨hASfin, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAgood).1
      rw [Set.Finite.mem_toFinset]; refine ⟨hgen, ?_⟩
      let Ls := Projectivization.Subspace.span (A : Set (PG 2 F))
      have hsubLS : (A : Set (PG 2 F)) ⊆ (Ls : Set (PG 2 F)) ∩ S := fun Q hQ ↦
        ⟨Projectivization.Subspace.subset_span _ hQ,
         (Set.Finite.mem_toFinset _).mp (hASfin (Finset.mem_coe.mp hQ))⟩
      have hge3 : 3 ≤ Set.ncard ((Ls : Set (PG 2 F)) ∩ S) := by
        rw [← hc, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsubLS (Set.toFinite _)
      have hle3 : Set.ncard ((Ls : Set (PG 2 F)) ∩ S) ≤ 3 :=
        le_of_le_of_eq (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hS) (Set.toFinite _))
          (ncard_inter_simplexEdges_of_isGeneralLine hgen)
      exact le_antisymm hle3 hge3
    · obtain ⟨hA₁good, hgen₁⟩ := Finset.mem_filter.mp hA₁
      obtain ⟨hA₁Sfin, hc₁⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₁good).1
      obtain ⟨hA₂good, _⟩ := Finset.mem_filter.mp hA₂
      obtain ⟨hA₂Sfin, hc₂⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₂good).1
      let Ls := Projectivization.Subspace.span (A₁ : Set (PG 2 F))
      have hle3 : Set.ncard ((Ls : Set (PG 2 F)) ∩ S) ≤ 3 :=
        le_of_le_of_eq (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hS) (Set.toFinite _))
          (ncard_inter_simplexEdges_of_isGeneralLine hgen₁)
      have hsub₁ : (A₁ : Set (PG 2 F)) ⊆ (Ls : Set (PG 2 F)) ∩ S := fun Q hQ ↦
        ⟨Projectivization.Subspace.subset_span _ hQ,
         (Set.Finite.mem_toFinset _).mp (hA₁Sfin (Finset.mem_coe.mp hQ))⟩
      have hsub₂ : (A₂ : Set (PG 2 F)) ⊆ (Ls : Set (PG 2 F)) ∩ S := fun Q hQ ↦
        ⟨by dsimp only [Ls]; rw [hspan_eq]; exact Projectivization.Subspace.subset_span _ hQ,
         (Set.Finite.mem_toFinset _).mp (hA₂Sfin (Finset.mem_coe.mp hQ))⟩
      have heq₁ : (A₁ : Set (PG 2 F)) = (Ls : Set (PG 2 F)) ∩ S :=
        Set.eq_of_subset_of_ncard_le hsub₁
          (by rw [Set.ncard_coe_finset, hc₁]; exact hle3) (Set.toFinite _)
      have heq₂ : (A₂ : Set (PG 2 F)) = (Ls : Set (PG 2 F)) ∩ S :=
        Set.eq_of_subset_of_ncard_le hsub₂
          (by rw [Set.ncard_coe_finset, hc₂]; exact hle3) (Set.toFinite _)
      exact Finset.coe_injective (heq₁.trans heq₂.symm)
    · obtain ⟨hgen, hcL⟩ := (Set.Finite.mem_toFinset _).mp hL
      let AL : Finset (PG 2 F) := Sfin.filter (· ∈ L)
      have hAL_coe : (AL : Set (PG 2 F)) = (L : Set (PG 2 F)) ∩ S := by
        ext Q; simp [AL, Sfin, and_comm]
      have hAL_card : AL.card = 3 := by rw [← Set.ncard_coe_finset, hAL_coe, hcL]
      have hspan_le : Projectivization.Subspace.span (AL : Set (PG 2 F)) ≤ L := by
        rw [Projectivization.Subspace.span_le_subspace_iff, hAL_coe]; exact Set.inter_subset_left
      have h0_not : P 0 ∉ Projectivization.Subspace.span (AL : Set (PG 2 F)) :=
        fun h0 ↦ (isGeneralLine_iff.mp hgen).2 0 (hspan_le h0)
      have hline_AL : IsProjectiveLine (Projectivization.Subspace.span (AL : Set (PG 2 F))) :=
        isProjectiveLine_span_of_two_le_card_notMem (by omega) h0_not
      have hspan_eq : Projectivization.Subspace.span (AL : Set (PG 2 F)) = L :=
        Projectivization.Subspace.submodule.injective
          (Submodule.eq_of_le_of_finrank_eq
            (Projectivization.Subspace.submodule.monotone hspan_le)
            ((isProjectiveLine_iff.mp hline_AL).trans
              (isProjectiveLine_iff.mp (isGeneralLine_iff.mp hgen).1).symm))
      refine ⟨AL, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hAL_card⟩, h0_not⟩,
        hspan_eq ▸ hgen⟩, hspan_eq⟩
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun A hAgood hgen ↦ ?_)
    obtain ⟨hASfin, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAgood).1
    let Ls := Projectivization.Subspace.span (A : Set (PG 2 F))
    have hsub : (A : Set (PG 2 F)) ⊆ (Ls : Set (PG 2 F)) ∩ simplexEdges P := fun Q hQ ↦
      ⟨Projectivization.Subspace.subset_span _ hQ,
       hS ((Set.Finite.mem_toFinset _).mp (hASfin (Finset.mem_coe.mp hQ)))⟩
    have hge : s ≤ Set.ncard ((Ls : Set (PG 2 F)) ∩ simplexEdges P) := by
      rw [← hc, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have h3 : Set.ncard ((Ls : Set (PG 2 F)) ∩ simplexEdges P) = 3 :=
      ncard_inter_simplexEdges_of_isGeneralLine hgen
    omega

/-- Splitting $\sum_{s=1}^N f(s)$ into $f(1) + f(2) + \sum_{s=3}^N f(s)$ when $2 \le N$. -/
theorem sum_Icc_split_one_two_three {f : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N) :
    (∑ s ∈ Finset.Icc 1 N, f s) = f 1 + f 2 + ∑ s ∈ Finset.Icc 3 N, f s := by
  have h1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp), add_assoc]

/-- Elementary inequality $\binom{m}{2} + \binom{k}{2} \le \binom{m + k}{2}$. -/
theorem choose_two_add_choose_two_le_add_choose_two (m k : ℕ) :
    m.choose 2 + k.choose 2 ≤ (m + k).choose 2 := by
  have hmul : ∀ n : ℕ, 2 * n.choose 2 = n * n - n := fun n ↦ by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    cases n with
    | zero => simp
    | succ t => simp [Nat.mul_add, Nat.add_mul]
  have h : 2 * (m.choose 2 + k.choose 2) ≤ 2 * (m + k).choose 2 := by
    rw [mul_add, hmul m, hmul k, hmul (m + k)]
    have hm : m ≤ m * m := by cases m with | zero => simp | succ t => nlinarith
    have hk : k ≤ k * k := by cases k with | zero => simp | succ t => nlinarith
    have hmk : m + k ≤ (m + k) * (m + k) := by
      cases m + k with | zero => simp | succ t => nlinarith
    zify [hm, hk, hmk]
    nlinarith
  omega

/-- Exact recovery expectation at $P_0$ for any weak arc $S$ supported on the fundamental
triangle sides containing $P_0, P_1, P_2$ with edge-interior counts $a_1, a_2, a_3$. -/
theorem multisetRecoveryExpectation_fundamentalPoint_zero_of_weakArc_sides
    {F : Type*} [Field F] [Fintype F] {S : Set (PG 2 F)} {a₁ a₂ a₃ : ℕ}
    (hwa : IsWeakArc (fundamentalPoint 2 F) S)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (ha₁ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 1 2) = a₁)
    (ha₂ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 2) = a₂)
    (ha₃ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 1) = a₃) :
    let n := 3 + a₁ + a₂ + a₃
    multisetRecoveryExpectation (fundamentalPoint 2 F 0) (setMultiset S) =
      3 - (((a₂ + 1).choose 2 : ℝ) + ((a₃ + 1).choose 2 : ℝ)) / ((n - 1).choose 2 : ℝ) +
        binomialRatioSum n (a₁ + 2) := by
  intro n
  have hcard : (setMultiset S).card = n := by
    rw [card_setMultiset]
    exact ncard_triangle_sides_of_edgeInterior_counts hP hS ha₁ ha₂ ha₃
  rw [multisetRecoveryExpectation_eq_one_add_sum_beta
    (mem_span_setMultiset_of_fundamentalPoint_mem hP _), hcard]
  have hn1 : n - 1 = 2 + a₁ + a₂ + a₃ := by dsimp only [n]; omega
  rw [sum_Icc_split_one_two_three (by omega : 2 ≤ n - 1)]
  have hb1 : betaCount (fundamentalPoint 2 F 0) (setMultiset S) 1 = n - 1 := by
    rw [betaCount_setMultiset_one (hP 0),
      ncard_triangle_sides_of_edgeInterior_counts hP hS ha₁ ha₂ ha₃]
  have ht1 : (betaCount (fundamentalPoint 2 F 0) (setMultiset S) 1 : ℝ) /
      ((n - 1).choose 1 : ℝ) = 1 := by
    rw [hb1, Nat.choose_one_right, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hb2 := betaCount_two_fundamentalPoint_zero_of_subset_simplexEdges hP hS ha₁ ha₂ ha₃
  have hle_ch2 : (a₂ + 1).choose 2 + (a₃ + 1).choose 2 ≤ (n - 1).choose 2 := by
    rw [hn1]
    exact (choose_two_add_choose_two_le_add_choose_two (a₂ + 1) (a₃ + 1)).trans
      (Nat.choose_le_choose 2 (by omega))
  have ht2 : (betaCount (fundamentalPoint 2 F 0) (setMultiset S) 2 : ℝ) /
      ((n - 1).choose 2 : ℝ) =
      1 - (((a₂ + 1).choose 2 : ℝ) + ((a₃ + 1).choose 2 : ℝ)) / ((n - 1).choose 2 : ℝ) := by
    rw [hb2, ← hn1, Nat.sub_sub, Nat.cast_sub hle_ch2, Nat.cast_add, sub_div,
      div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 ≤ n - 1)).ne')]
  have ht0 : generalThreeSecantCount S = 0 :=
    (isWeakArc_iff_generalThreeSecantCount_eq_zero hS).mp hwa
  have hsum3 : (∑ s ∈ Finset.Icc 3 (n - 1),
      (betaCount (fundamentalPoint 2 F 0) (setMultiset S) s : ℝ) / ((n - 1).choose s : ℝ)) =
      binomialRatioSum n (a₁ + 2) := by
    rw [binomialRatioSum_def]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [betaCount_ge_three_fundamentalPoint_zero_of_subset_simplexEdges hP hS ha₁
      (Finset.mem_Icc.mp hs).1, ht0, ite_self, add_zero]
  rw [ht1, ht2, hsum3]
  ring

/-- For any planar balanced quasi-arc $S \subseteq \mathrm{PG}(2, F)$ of parameter $a$, the
recovery expectation at every fundamental point $P_i$ equals $3 + \phi_{3a+3}(a)$. -/
theorem multisetRecoveryExpectation_of_isBalancedQuasiArc {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 2 F)} (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) a S)
    (i : Fin 3) :
    multisetRecoveryExpectation (fundamentalPoint 2 F i) (setMultiset S) =
      3 + sidePhi (3 * a + 3) a := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap i 0
  rw [multisetRecoveryExpectation_perm σ i S, Equiv.swap_apply_left]
  have hS' : IsBalancedQuasiArc (fundamentalPoint 2 F) a
      (Projectivization.mapEquiv (permLinearEquiv F σ) '' S) :=
    (isBalancedQuasiArc_image_permLinearEquiv_iff σ).mpr hS
  rcases isBalancedQuasiArc_iff.mp hS' with ⟨hwa', hP', hsub', hbal'⟩
  have hexp := multisetRecoveryExpectation_fundamentalPoint_zero_of_weakArc_sides hwa' hP' hsub'
    (hbal' 1 2 (by decide)).2 (hbal' 0 2 (by decide)).2 (hbal' 0 1 (by decide)).2
  dsimp only at hexp
  rw [hexp, show 3 + a + a + a = 3 * a + 3 by omega, sidePhi_def]
  ring

/-- For any planar balanced quasi-arc $S \subseteq \mathrm{PG}(2, F)$ of parameter $a$, the
worst-case recovery expectation $M(S)$ equals $3 + \phi_{3a+3}(a)$. -/
theorem worstCaseRecoveryExpectation_of_isBalancedQuasiArc {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 2 F)} (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) a S) :
    worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset S) =
      3 + sidePhi (3 * a + 3) a :=
  worstCaseRecoveryExpectation_eq_of_const
    (multisetRecoveryExpectation_of_isBalancedQuasiArc hS)

end TriangleSideBetaCounts

end Papers.arxiv_2608_19550
