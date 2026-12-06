module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "A Calculus of
   Apartness over Separoids: Effective Convex Representation, Stratified Conservativity, and the
   Complexity of Entailment", arXiv:2606.12676, https://arxiv.org/abs/2606.12676. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12676.Defs
public import Papers.arxiv_2606_12676.Separation
public import Papers.arxiv_2606_12676.Representation
public import Papers.arxiv_2606_12676.Stability
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Exact Dimension Computations and the Dimension Hierarchy

This module formalizes Section 4.4 of Alpay and Basaran (`arXiv:2606.12676`):

## Main definitions

* `simplexVertex`, `simplexScene`: the standard `d`-simplex scene in `ℝ^d` realizing the
  `d`-dimensional simploid `σ^d`.
* `bipartitions`, `radonFormula`: the Radon-type witness formula `χ_S` over unordered nonempty
  bipartitions `S = A ⊔ B` of a subset `S ⊆ E`.

## Main results

* `geomDim_simploid` (Proposition 4.16, `prop:simploid`): `gd(σ^d) = d` for every `d ≥ 0`.
* `entailsDim_antitone`, `entailsDim_le`, `entailsGeo_iff_forall_entailsDim`,
  `radonFormula_entailsDim`, `not_radonFormula_entailsDim_succ`, `entailsDim_strict_below`, and
  `entailsDim_eq_entailsGeo_of_ge` (Theorem 4.17, `thm:hierarchy`): strictness of the
  fixed-dimension consequence hierarchy below `|E| - 1` and exact stabilization at `|E| - 1`.
-/

public section

namespace Papers.arxiv_2606_12676

/-! ### Proposition 4.16: Geometric dimension of the simploid (`prop:simploid`) -/

/-- The `j`-th vertex of the standard `d`-simplex in `ℝ^d`: `v_0 = 0`, and `v_{i+1} = e_i`. -/
noncomputable def simplexVertex (d : ℕ) (j : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ if i.succ = j then 1 else 0

/-- Two disjoint subsets of vertices of the standard `d`-simplex have disjoint convex hulls. -/
private lemma disjoint_convexHull_simplexVertex {d : ℕ} {A B : Finset (Fin (d + 1))}
    (hAB : Disjoint A B) :
    Disjoint (convexHull ℝ (simplexVertex d '' (A : Set (Fin (d + 1)))))
      (convexHull ℝ (simplexVertex d '' (B : Set (Fin (d + 1))))) := by
  have haux : ∀ {X Y : Finset (Fin (d + 1))}, Disjoint X Y → (0 : Fin (d + 1)) ∉ X →
      Disjoint (convexHull ℝ (simplexVertex d '' (X : Set (Fin (d + 1)))))
        (convexHull ℝ (simplexVertex d '' (Y : Set (Fin (d + 1))))) := by
    intro X Y hXY h0X
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ∑ i : Fin d, if i.succ ∈ X then x.ofLp i else 0
    have hf_cv_ge : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | 1 ≤ f x} := by
      intro x hx y hy s t hs ht hst
      simp only [Set.mem_ofPred_eq, f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      have hlin : (∑ i : Fin d, if i.succ ∈ X then s * x.ofLp i + t * y.ofLp i else 0) =
          s * (∑ i : Fin d, if i.succ ∈ X then x.ofLp i else 0) +
          t * (∑ i : Fin d, if i.succ ∈ X then y.ofLp i else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      rw [hlin]
      calc (1 : ℝ) = (s + t) * 1 := by rw [hst, one_mul]
        _ = s * 1 + t * 1 := add_mul s t 1
        _ ≤ s * f x + t * f y :=
          add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
    have hf_cv_le : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | f x ≤ 0} := by
      intro x hx y hy s t hs ht _
      simp only [Set.mem_ofPred_eq, f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      have hlin : (∑ i : Fin d, if i.succ ∈ X then s * x.ofLp i + t * y.ofLp i else 0) =
          s * (∑ i : Fin d, if i.succ ∈ X then x.ofLp i else 0) +
          t * (∑ i : Fin d, if i.succ ∈ X then y.ofLp i else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      rw [hlin]
      have h1 : s * f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hx
      have h2 : t * f y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hy
      linarith
    have hX : convexHull ℝ (simplexVertex d '' (X : Set (Fin (d + 1)))) ⊆ {x | 1 ≤ f x} := by
      refine convexHull_min ?_ hf_cv_ge
      rintro _ ⟨j, hj, rfl⟩
      have hj' : j ∈ X := hj
      have hj0 : j ≠ 0 := fun h0 ↦ h0X (h0 ▸ hj')
      obtain ⟨i₀, rfl⟩ := Fin.exists_succ_eq.mpr hj0
      change (1 : ℝ) ≤ ∑ i : Fin d, if i.succ ∈ X then (if i.succ = i₀.succ then 1 else 0) else 0
      have hsum : (∑ i : Fin d, if i.succ ∈ X then (if i.succ = i₀.succ then (1 : ℝ) else 0)
          else 0) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hj']
        · intro i _ hne
          split_ifs with h1 h2
          · exact absurd (Fin.succ_injective _ h2) hne
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ i₀) h
      linarith
    have hY : convexHull ℝ (simplexVertex d '' (Y : Set (Fin (d + 1)))) ⊆ {x | f x ≤ 0} := by
      refine convexHull_min ?_ hf_cv_le
      rintro _ ⟨j, hj, rfl⟩
      have hj' : j ∈ Y := hj
      have hjX : j ∉ X := Finset.disjoint_right.mp hXY hj'
      change (∑ i : Fin d, if i.succ ∈ X then (if i.succ = j then (1 : ℝ) else 0) else 0) ≤ 0
      have hsum : (∑ i : Fin d, if i.succ ∈ X then (if i.succ = j then (1 : ℝ) else 0)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with h1 h2
        · exact absurd (h2 ▸ h1) hjX
        · rfl
        · rfl
      linarith
    rw [Set.disjoint_left]
    intro x hx hy
    have h1 : 1 ≤ f x := hX hx
    have h2 : f x ≤ 0 := hY hy
    linarith
  by_cases h0A : (0 : Fin (d + 1)) ∈ A
  · exact (haux hAB.symm (Finset.disjoint_left.mp hAB h0A)).symm
  · exact haux hAB h0A

/-- The singleton scene of the standard `d`-simplex vertices in `ℝ^d`. -/
noncomputable def simplexScene (d : ℕ) : Scene (Fin (d + 1)) d where
  body j := {simplexVertex d j}
  nonempty _ := Set.singleton_nonempty _
  compact _ := isCompact_singleton
  convex _ := convex_singleton _

private lemma simplexScene_hull (d : ℕ) (A : Finset (Fin (d + 1))) :
    (simplexScene d).hull A = convexHull ℝ (simplexVertex d '' (A : Set (Fin (d + 1)))) := by
  apply subset_antisymm
  · refine (simplexScene d).hull_subset_of_convex (fun j hj ↦ ?_) (convex_convexHull ℝ _)
    rintro _ rfl
    exact subset_convexHull ℝ _ ⟨j, hj, rfl⟩
  · refine convexHull_min ?_ ((simplexScene d).hull_convex A)
    rintro _ ⟨j, hj, rfl⟩
    exact (simplexScene d).subset_hull hj rfl

theorem simplexScene_realizes_simploid (d : ℕ) :
    (simplexScene d).Realizes (ApartnessSeparoid.simploid d) := by
  rw [Scene.realizes_iff]
  intro p
  simp only [ApartnessSeparoid.simploid_apart, iff_true]
  rw [Scene.apart_iff_disjoint, simplexScene_hull, simplexScene_hull]
  exact disjoint_convexHull_simplexVertex p.disjoint

/-- Radon's theorem applied to any scene over `m + 2` sites in `ℝ^m`: some bilateral bipartition
of the sites crosses. -/
private lemma exists_radon_bipartition_in_scene {E : Type*} [DecidableEq E] {d : ℕ}
    (C : Scene E d) {S : Finset E} (hS : d + 2 ≤ S.card) :
    ∃ p : DisjointPair E, p.IsBilateral ∧ p.left ∪ p.right = S ∧ C.Cross p := by
  classical
  let pts : {x // x ∈ S} → EuclideanSpace ℝ (Fin d) := fun e ↦ (C.nonempty e.1).choose
  have hpts_mem : ∀ e : {x // x ∈ S}, pts e ∈ C.body e.1 := fun e ↦ (C.nonempty e.1).choose_spec
  have hnotAff : ¬ AffineIndependent ℝ pts := by
    intro haff
    have hcard := haff.card_le_finrank_succ
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range pts)) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    have hScard : Fintype.card {x // x ∈ S} = S.card := Fintype.card_coe S
    omega
  obtain ⟨I, w, hwL, hwR⟩ := Convex.radon_partition hnotAff
  let A : Finset E := S.filter fun x ↦ ∃ hx : x ∈ S, (⟨x, hx⟩ : {x // x ∈ S}) ∈ I
  let B : Finset E := S \ A
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hunion : A ∪ B = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ S)
  have hsubA : pts '' I ⊆ C.hull A := by
    rintro _ ⟨e, heI, rfl⟩
    have heA : e.1 ∈ A := Finset.mem_filter.mpr ⟨e.2, e.2, heI⟩
    exact C.subset_hull heA (hpts_mem e)
  have hsubB : pts '' Iᶜ ⊆ C.hull B := by
    rintro _ ⟨e, heIc, rfl⟩
    have henotA : e.1 ∉ A := by
      intro hmem
      obtain ⟨_, _, hI⟩ := Finset.mem_filter.mp hmem
      exact heIc hI
    have heB : e.1 ∈ B := Finset.mem_sdiff.mpr ⟨e.2, henotA⟩
    exact C.subset_hull heB (hpts_mem e)
  have hwA : w ∈ C.hull A := convexHull_min hsubA (C.hull_convex A) hwL
  have hwB : w ∈ C.hull B := convexHull_min hsubB (C.hull_convex B) hwR
  have hAne : A.Nonempty := by
    by_contra hAe
    rw [Finset.not_nonempty_iff_eq_empty.mp hAe, Scene.hull_empty] at hwA
    exact hwA
  have hBne : B.Nonempty := by
    by_contra hBe
    rw [Finset.not_nonempty_iff_eq_empty.mp hBe, Scene.hull_empty] at hwB
    exact hwB
  refine ⟨⟨A, B, hdisj⟩, DisjointPair.isBilateral_iff.mpr ⟨hAne, hBne⟩, hunion, ?_⟩
  exact (C.cross_iff_inter_nonempty _).mpr ⟨w, hwA, hwB⟩

/-- **Proposition 4.16 (`prop:simploid`)**: `gd(σ^d) = d` for every `d ≥ 0`. -/
theorem geomDim_simploid (d : ℕ) : geomDim (ApartnessSeparoid.simploid d) = d := by
  apply le_antisymm
  · exact geomDim_le_of_realizes (simplexScene_realizes_simploid d)
  · refine le_geomDim_of_forall ⟨d, simplexScene d, simplexScene_realizes_simploid d⟩ ?_
    rintro m ⟨C, hC⟩
    by_contra hlt
    push Not at hlt
    have hcard : m + 2 ≤ (Finset.univ : Finset (Fin (d + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨p, _, _, hcr⟩ := exists_radon_bipartition_in_scene C hcard
    have hap : C.Apart p :=
      ((C.realizes_iff _).mp hC p).mpr (ApartnessSeparoid.simploid_apart d p)
    exact (C.cross_iff_not_apart p).mp hcr hap

/-! ### Theorem 4.17: The dimension hierarchy and its threshold (`thm:hierarchy`) -/

/-- Linear isometric embedding `ℝ^d ↪ ℝ^{d + 1}` padding a zero final coordinate. -/
private noncomputable def embedDim (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun x := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
    (Fin.lastCases (0 : ℝ) (fun i ↦ x.ofLp i))
  map_add' x y := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  map_smul' c x := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

private lemma embedDim_injective (d : ℕ) : Function.Injective (embedDim d) := by
  intro x y hxy
  ext i
  have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v.ofLp i.castSucc) hxy
  simpa [embedDim] using this

private lemma embedDim_continuous (d : ℕ) : Continuous (embedDim d) :=
  (embedDim d).continuous_of_finiteDimensional

/-- Lift a scene in `ℝ^d` to an isometric hyperplane copy in `ℝ^{d + 1}`. -/
private noncomputable def liftScene {E : Type*} {d : ℕ} (C : Scene E d) : Scene E (d + 1) where
  body e := embedDim d '' C.body e
  nonempty e := (C.nonempty e).image (embedDim d)
  compact e := (C.compact e).image (embedDim_continuous d)
  convex e := (C.convex e).linear_image (embedDim d)

private lemma liftScene_hull {E : Type*} {d : ℕ} (C : Scene E d) (A : Finset E) :
    (liftScene C).hull A = embedDim d '' C.hull A := by
  apply subset_antisymm
  · refine (liftScene C).hull_subset_of_convex
      (fun a ha ↦ Set.image_mono (C.subset_hull ha))
      ((C.hull_convex A).linear_image (embedDim d))
  · rintro _ ⟨x, hx, rfl⟩
    have hcv : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | embedDim d z ∈ (liftScene C).hull A} := by
      intro u hu v hv s t hs ht hst
      simp only [Set.mem_ofPred_eq, map_add, map_smul] at hu hv ⊢
      exact (liftScene C).hull_convex A hu hv hs ht hst
    exact C.hull_subset_of_convex
      (fun a ha z hz ↦ (liftScene C).subset_hull ha ⟨z, hz, rfl⟩) hcv hx

private lemma liftScene_apart_iff {E : Type*} {d : ℕ} (C : Scene E d) (p : DisjointPair E) :
    (liftScene C).Apart p ↔ C.Apart p := by
  rw [Scene.apart_iff_disjoint, Scene.apart_iff_disjoint, liftScene_hull, liftScene_hull]
  exact Set.disjoint_image_iff (embedDim_injective d)

private lemma liftScene_models_iff {E : Type*} {d : ℕ} (C : Scene E d) (φ : Formula E) :
    (liftScene C).Models φ ↔ C.Models φ := by
  rw [Scene.models_iff, Scene.models_iff]
  induction φ with
  | atom p => exact liftScene_apart_iff C p
  | neg φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | imp φ ψ ih₁ ih₂ => exact imp_congr ih₁ ih₂

/-- **Theorem 4.17(i) (monotonicity, `thm:hierarchy`)**: `⊨_{d+1} ⊆ ⊨_d` for every `d ≥ 0`. -/
theorem entailsDim_antitone {E : Type*} {d : ℕ} {Γ : Set (Formula E)} {φ : Formula E}
    (h : EntailsDim (d + 1) Γ φ) : EntailsDim d Γ φ := by
  rw [entailsDim_iff] at h ⊢
  intro C hΓ
  exact (liftScene_models_iff C φ).mp
    (h (liftScene C) fun γ hγ ↦ (liftScene_models_iff C γ).mpr (hΓ γ hγ))

/-- Monotonicity across arbitrary dimension steps `d₁ ≤ d₂`. -/
theorem entailsDim_le {E : Type*} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {Γ : Set (Formula E)} {φ : Formula E} (h : EntailsDim d₂ Γ φ) : EntailsDim d₁ Γ φ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih (entailsDim_antitone h)

/-- **Theorem 4.17(i) (intersection formula, `thm:hierarchy`)**: `⊨_geo = ⋂_{d ≥ 0} ⊨_d`. -/
theorem entailsGeo_iff_forall_entailsDim {E : Type*} (Γ : Set (Formula E)) (φ : Formula E) :
    EntailsGeo Γ φ ↔ ∀ d : ℕ, EntailsDim d Γ φ := by
  simp only [entailsGeo_iff, entailsDim_iff]

/-- The finite set of unordered bipartitions `s(A, B)` of `S` into two nonempty parts. -/
def bipartitions {E : Type*} [DecidableEq E] (S : Finset E) : Finset (Sym2 (Finset E)) :=
  (S.powerset.filter fun A ↦ A.Nonempty ∧ (S \ A).Nonempty).image fun A ↦ s(A, S \ A)

theorem mem_bipartitions_iff {E : Type*} [DecidableEq E] {S : Finset E}
    {u : Sym2 (Finset E)} :
    u ∈ bipartitions S ↔
      ∃ p : DisjointPair E, p.IsBilateral ∧ p.left ∪ p.right = S ∧ p.toSym2 = u := by
  simp only [bipartitions, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨A, ⟨hAS, hAne, hBne⟩, rfl⟩
    exact ⟨⟨A, S \ A, Finset.disjoint_sdiff⟩, DisjointPair.isBilateral_iff.mpr ⟨hAne, hBne⟩,
      Finset.union_sdiff_of_subset hAS, rfl⟩
  · rintro ⟨p, hbi, hunion, rfl⟩
    have hbi' := DisjointPair.isBilateral_iff.mp hbi
    have hsub : p.left ⊆ S := hunion ▸ Finset.subset_union_left
    have hdiff : S \ p.left = p.right := by
      rw [← hunion, Finset.union_sdiff_cancel_left p.disjoint]
    exact ⟨p.left, ⟨hsub, hbi'.1, hdiff ▸ hbi'.2⟩, by rw [hdiff]; rfl⟩

/-- Chosen ordered representative of an unordered bipartition `u ∈ bipartitions S`. -/
private noncomputable def bipartitionRep {E : Type*} [DecidableEq E] (S : Finset E)
    (u : Sym2 (Finset E)) : DisjointPair E :=
  if h : u ∈ bipartitions S then ((mem_bipartitions_iff).mp h).choose
  else DisjointPair.emptyLeft ∅

private lemma bipartitionRep_spec {E : Type*} [DecidableEq E] {S : Finset E}
    {u : Sym2 (Finset E)} (hu : u ∈ bipartitions S) :
    (bipartitionRep S u).IsBilateral ∧
    (bipartitionRep S u).left ∪ (bipartitionRep S u).right = S ∧
    (bipartitionRep S u).toSym2 = u := by
  classical
  dsimp only [bipartitionRep]
  split_ifs
  exact ((mem_bipartitions_iff).mp hu).choose_spec

/-- The Radon witness formula `χ_S = ⋁_{S = A ⊔ B, A, B ≠ ∅} ¬⟨A ‡ B⟩` of Theorem 4.17
(`thm:hierarchy`), with disjunction running over unordered nonempty bipartitions of `S`. -/
noncomputable def radonFormula {E : Type*} [DecidableEq E] (S : Finset E) : Formula E :=
  Formula.bigOr
    ((bipartitions S).toList.map fun u ↦ Formula.neg (Formula.atom (bipartitionRep S u)))

theorem eval_radonFormula {E : Type*} [DecidableEq E] {S : Finset E} (hS : 2 ≤ S.card)
    {v : DisjointPair E → Prop} (hvsym : ∀ p, v p.swap ↔ v p) :
    (radonFormula S).eval v ↔
      ∃ p : DisjointPair E, p.IsBilateral ∧ p.left ∪ p.right = S ∧ ¬ v p := by
  have hne : (bipartitions S).Nonempty := by
    have hSpos : 0 < S.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hSpos
    have hBcard : 0 < (S \ {a}).card := by
      rw [Finset.card_sdiff, Finset.singleton_inter_of_mem ha, Finset.card_singleton]
      omega
    refine ⟨s({a}, S \ {a}), (mem_bipartitions_iff).mpr ?_⟩
    exact ⟨⟨{a}, S \ {a}, Finset.disjoint_sdiff⟩,
      DisjointPair.isBilateral_iff.mpr ⟨Finset.singleton_nonempty a, Finset.card_pos.mp hBcard⟩,
      Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha), rfl⟩
  have hlist_ne : ((bipartitions S).toList.map
      fun u ↦ Formula.neg (Formula.atom (bipartitionRep S u))) ≠ [] := by
    intro hnil
    obtain ⟨u, hu⟩ := hne
    have : Formula.neg (Formula.atom (bipartitionRep S u)) ∈ ([] : List (Formula E)) :=
      hnil ▸ List.mem_map_of_mem (Finset.mem_toList.mpr hu)
    exact List.not_mem_nil this
  rw [radonFormula, Formula.eval_bigOr_of_ne_nil v hlist_ne]
  constructor
  · rintro ⟨_, hmem, hval⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
    have hspec := bipartitionRep_spec (Finset.mem_toList.mp hu)
    exact ⟨bipartitionRep S u, hspec.1, hspec.2.1, hval⟩
  · rintro ⟨p, hbi, hunion, hnv⟩
    have hu : p.toSym2 ∈ bipartitions S :=
      (mem_bipartitions_iff).mpr ⟨p, hbi, hunion, rfl⟩
    have hspec := bipartitionRep_spec hu
    refine ⟨Formula.neg (Formula.atom (bipartitionRep S p.toSym2)),
      List.mem_map_of_mem (Finset.mem_toList.mpr hu), ?_⟩
    change ¬ v (bipartitionRep S p.toSym2)
    rcases DisjointPair.toSym2_eq_iff.mp hspec.2.2 with heq | hswap
    · rw [heq]; exact hnv
    · rw [hswap, hvsym]; exact hnv

/-- **Theorem 4.17(ii) (validity in `ℝ^d`, `thm:hierarchy`)**: for every `(d + 2)`-subset
`S ⊆ E`, `χ_S` is valid over all scenes in `ℝ^d`. -/
theorem radonFormula_entailsDim {E : Type*} [DecidableEq E] {d : ℕ} {S : Finset E}
    (hS : S.card = d + 2) :
    EntailsDim d ∅ (radonFormula S) := by
  rw [entailsDim_iff]
  intro C _
  rw [Scene.models_iff, eval_radonFormula (by omega)
    (fun p ↦ C.toApartnessSeparoid_apart p.swap |>.symm.trans
      (C.toApartnessSeparoid.apart_swap_iff p |>.trans (C.toApartnessSeparoid_apart p)))]
  obtain ⟨p, hbi, hunion, hcr⟩ := exists_radon_bipartition_in_scene C (S := S) (by omega)
  exact ⟨p, hbi, hunion, (C.cross_iff_not_apart p).mp hcr⟩

/-- **Theorem 4.17(ii) (refutation in `ℝ^{d + 1}`, `thm:hierarchy`)**: for every `(d + 2)`-subset
`S ⊆ E`, some scene in `ℝ^{d + 1}` refutes `χ_S`. -/
theorem not_radonFormula_entailsDim_succ {E : Type*} [DecidableEq E] {d : ℕ} {S : Finset E}
    (hS : S.card = d + 2) :
    ¬ EntailsDim (d + 1) ∅ (radonFormula S) := by
  intro hent
  let eqv : {x // x ∈ S} ≃ Fin (d + 2) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS]))
  let C : Scene E (d + 1) :=
    { body := fun e ↦ if h : e ∈ S then {simplexVertex (d + 1) (eqv ⟨e, h⟩)} else {0}
      nonempty := fun e ↦ by split_ifs <;> exact Set.singleton_nonempty _
      compact := fun e ↦ by split_ifs <;> exact isCompact_singleton
      convex := fun e ↦ by split_ifs <;> exact convex_singleton _ }
  have hmod := entailsDim_iff.mp hent C (by simp)
  rw [Scene.models_iff, eval_radonFormula (by omega)
    (fun p ↦ C.toApartnessSeparoid_apart p.swap |>.symm.trans
      (C.toApartnessSeparoid.apart_swap_iff p |>.trans (C.toApartnessSeparoid_apart p)))] at hmod
  obtain ⟨p, _, hunion, hnap⟩ := hmod
  have hA_sub : p.left ⊆ S := hunion ▸ Finset.subset_union_left
  have hB_sub : p.right ⊆ S := hunion ▸ Finset.subset_union_right
  let A' : Finset (Fin (d + 2)) :=
    Finset.univ.filter fun j ↦ (eqv.symm j).1 ∈ p.left
  let B' : Finset (Fin (d + 2)) :=
    Finset.univ.filter fun j ↦ (eqv.symm j).1 ∈ p.right
  have hdisj' : Disjoint A' B' := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact Finset.disjoint_left.mp p.disjoint h1 h2
  have hhull_sub : ∀ (X : Finset E) (X' : Finset (Fin (d + 2))) (hXS : X ⊆ S),
      (∀ e (he : e ∈ X), eqv ⟨e, hXS he⟩ ∈ X') →
      C.hull X ⊆ convexHull ℝ (simplexVertex (d + 1) '' (X' : Set (Fin (d + 2)))) := by
    intro X X' hXS hmap
    refine C.hull_subset_of_convex (fun e he ↦ ?_) (convex_convexHull ℝ _)
    have heS : e ∈ S := hXS he
    have hbody : C.body e = {simplexVertex (d + 1) (eqv ⟨e, heS⟩)} := by
      change (if h : e ∈ S then {simplexVertex (d + 1) (eqv ⟨e, h⟩)} else {0}) = _
      split_ifs
      rfl
    rw [hbody]
    rintro _ rfl
    exact subset_convexHull ℝ _ ⟨eqv ⟨e, heS⟩, hmap e he, rfl⟩
  have hLA : C.hull p.left ⊆ convexHull ℝ (simplexVertex (d + 1) '' (A' : Set (Fin (d + 2)))) :=
    hhull_sub p.left A' hA_sub fun e he ↦ by
      simp only [A', Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact he
  have hRB : C.hull p.right ⊆ convexHull ℝ (simplexVertex (d + 1) '' (B' : Set (Fin (d + 2)))) :=
    hhull_sub p.right B' hB_sub fun e he ↦ by
      simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact he
  have hap : C.Apart p :=
    (C.apart_iff_disjoint p).mpr ((disjoint_convexHull_simplexVertex hdisj').mono hLA hRB)
  exact hnap hap

/-- **Theorem 4.17(ii) (strict containment, `thm:hierarchy`)**: for every `0 ≤ d ≤ |E| - 2`,
`⊨_{d + 1} ⊊ ⊨_d`. -/
theorem entailsDim_strict_below {E : Type*} [Fintype E] {d : ℕ} (hd : d + 2 ≤ Fintype.card E) :
    {p : Set (Formula E) × Formula E | EntailsDim (d + 1) p.1 p.2} ⊂
      {p : Set (Formula E) × Formula E | EntailsDim d p.1 p.2} := by
  classical
  refine ⟨fun ⟨_, _⟩ h ↦ entailsDim_antitone h, fun hsub ↦ ?_⟩
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset E))
    (by simpa [Finset.card_univ] using hd)
  exact not_radonFormula_entailsDim_succ hScard
    (hsub (a := (∅, radonFormula S)) (radonFormula_entailsDim hScard))

/-- **Theorem 4.17(iii) (stabilization at `|E| - 1`, `thm:hierarchy`)**: for every `d ≥ |E| - 1`,
`⊨_d = ⊨_geo`. -/
theorem entailsDim_eq_entailsGeo_of_ge {E : Type*} [Fintype E] [Nonempty E] {d : ℕ}
    (hd : Fintype.card E - 1 ≤ d) (Γ : Set (Formula E)) (φ : Formula E) :
    EntailsDim d Γ φ ↔ EntailsGeo Γ φ := by
  constructor
  · intro hdim
    rw [entailsGeo_iff_entailsSep, entailsSep_iff]
    intro S hΓ
    have hpred : EntailsDim (Fintype.card E - 1) Γ φ := entailsDim_le hd hdim
    obtain ⟨C, hC⟩ := exists_scene_dim_pred_realizing S
    have hmodels : ∀ ψ : Formula E, C.Models ψ ↔ S.Models ψ := by
      intro ψ
      rw [Scene.models_iff, ApartnessSeparoid.models_iff]
      induction ψ with
      | atom p => exact (C.realizes_iff S).mp hC p
      | neg ψ ih => exact not_congr ih
      | and ψ₁ ψ₂ ih₁ ih₂ => exact and_congr ih₁ ih₂
      | or ψ₁ ψ₂ ih₁ ih₂ => exact or_congr ih₁ ih₂
      | imp ψ₁ ψ₂ ih₁ ih₂ => exact imp_congr ih₁ ih₂
    exact (hmodels φ).mp (entailsDim_iff.mp hpred C fun γ hγ ↦ (hmodels γ).mpr (hΓ γ hγ))
  · intro hgeo
    exact (entailsGeo_iff_forall_entailsDim Γ φ).mp hgeo d

attribute [nolint defsWithUnderscore]
  bipartitions
  radonFormula
  simplexScene
  simplexVertex

end Papers.arxiv_2606_12676
