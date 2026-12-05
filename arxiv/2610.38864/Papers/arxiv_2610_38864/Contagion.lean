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
public import PaperLib.Geometry.Euclidean.AllEven.Witnesses
public import Mathlib.Logic.Relation

import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.Order.Setoid.Basic

/-!
# Contagion Strategies for Height-Rigidity

Formalization of Sections 5.1–5.2 of Kalmanovich and Nivasch (*All-even sets in $\mathbb{R}^2$
and $\mathbb{R}^3$*), proving soundness, confluence, and equivalence results for propagation rules
certifying height-rigidity of finite non-collinear planar point sets under standard Lean axioms
(continued in `Papers.«arxiv-2610.38864».ContagionSeparation` for Sections 5.3–5.4):

* **Contagious triangles (`IsContagiousTriangle`, `HasContagiousTriangle`)**: the merge-closure
  relation `trianglePartitionRel`, termination and confluence (`trianglePartitionRel_confluence`),
  height-rigidity (`isHeightRigid_of_hasContagiousTriangle`), and monotonically contagious
  triangles (`IsMonotoneContagiousTriangle`) together with iterative single-point addition
  equivalence (`isMonotoneContagiousTriangle_iff_reflTransGen_monotoneAddStep`) and implication
  $M(A) \implies C(A)$.
* **Contagion of directions (`HasDirectionContagion`)**: the $k$-closure operator
  `directionClosure`, finite stabilization, monotonicity $P_k(A) \implies P_{k+1}(A)$,
  height-rigidity (`isHeightRigid_of_hasDirectionContagion`), and the four-point characterization
  (`fourPoint_isHeightRigid_iff`).
-/

public section

namespace Papers.arxiv_2610_38864

open EuclideanGeometry
open scoped LinearAlgebra.Projectivization

/-! ### Private Geometric and Affine Helpers -/

private theorem projectivization_mk_neg_sub (x y : EuclideanSpace ℝ (Fin 2)) (hxy : x ≠ y) :
    Projectivization.mk ℝ (x - y) (sub_ne_zero.mpr hxy) =
      Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr (Ne.symm hxy)) := by
  rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff]
  refine ⟨-1, by norm_num, ?_⟩
  rw [neg_one_smul, neg_sub]

private theorem card_three_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private theorem card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), card_three_of_ne hbc hbd hcd]

private theorem collinear_of_card_le_two {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : S.card ≤ 2) :
    Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  rcases Nat.le_succ_iff.mp hcard with hle1 | h2
  · rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨p, hp⟩
    exact (collinear_singleton ℝ p).subset (by simpa using Finset.coe_subset.mpr hp)
  · rcases Finset.card_eq_two.mp h2 with ⟨p, q, _, rfl⟩
    simpa using collinear_pair ℝ p q

private theorem not_collinear_third_ne {a b c : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact hcol (by simpa using collinear_pair ℝ a c)
  · rintro rfl; exact hcol (by simpa using collinear_pair ℝ b a)
  · rintro rfl; exact hcol (by simpa using collinear_pair ℝ a b)

private theorem exists_noncollinear_triple_of_not_collinear
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have h1lt : 1 < S.card := by
    by_contra hle
    exact hS (collinear_of_card_le_two (by omega))
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
  by_contra hnone
  push Not at hnone
  apply hS
  rw [collinear_iff_of_mem (Finset.mem_coe.mpr ha)]
  refine ⟨b - a, fun c hc ↦ ?_⟩
  have hcol := hnone a ha b hb c (Finset.mem_coe.mp hc)
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨r₁, hr₁⟩ := hv b (by simp)
  obtain ⟨r₂, hr₂⟩ := hv c (by simp)
  have hr₁_ne : r₁ ≠ 0 := by rintro rfl; apply hab; simpa using hr₁.symm
  refine ⟨r₂ / r₁, ?_⟩
  have hba : b - a = r₁ • v := by rw [hr₁, vadd_eq_add, add_sub_cancel_right]
  rw [hr₂, vadd_eq_add, vadd_eq_add, hba, smul_smul, div_mul_cancel₀ _ hr₁_ne]

private theorem exists_affineMap_eq_on_noncollinear_triple
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (za zb zc : ℝ) :
    ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, f a = za ∧ f b = zb ∧ f c = zc := by
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  have htop : affineSpan ℝ (Set.range ![a, b, c]) = ⊤ :=
    (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hind).mpr (by simp)
  let B : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![a, b, c], hind, htop⟩
  let w : Fin 3 → ℝ := ![za, zb, zc]
  refine ⟨(Fintype.linearCombination ℝ w).toAffineMap.comp B.coords, ?_⟩
  have heval : ∀ i : Fin 3, (∑ j : Fin 3, B.coords (B i) j • w j) = w i := by
    intro i
    simp only [AffineBasis.coords_apply, AffineBasis.coord_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨?_, ?_, ?_⟩
  · change ∑ j : Fin 3, B.coords (B 0) j • w j = za; rw [heval 0]; rfl
  · change ∑ j : Fin 3, B.coords (B 1) j • w j = zb; rw [heval 1]; rfl
  · change ∑ j : Fin 3, B.coords (B 2) j • w j = zc; rw [heval 2]; rfl

private theorem isAdmissibleHeight_sub_affine
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {z : A → ℝ}
    (hz : IsAdmissibleHeight A z) (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    IsAdmissibleHeight A (fun a ↦ z a - f a.1) := by
  rw [isAdmissibleHeight_iff] at hz ⊢
  intro p q r s c hc hvec
  have h1 := hz p q r s c hc hvec
  have hf : f q.1 - f p.1 = c * (f s.1 - f r.1) := by
    rw [← vsub_eq_sub, ← vsub_eq_sub, ← AffineMap.linear_apply_vsub,
      ← AffineMap.linear_apply_vsub, vsub_eq_sub, vsub_eq_sub, hvec, map_smul, smul_eq_mul]
  linarith

private theorem isAdmissibleHeight_mono
    {S A : Finset (EuclideanSpace ℝ (Fin 2))} (hSA : S ⊆ A) {z : A → ℝ}
    (hz : IsAdmissibleHeight A z) :
    IsAdmissibleHeight S (fun a ↦ z ⟨a.1, hSA a.2⟩) := by
  rw [isAdmissibleHeight_iff] at hz ⊢
  intro p q r s c hc hvec
  exact hz ⟨p.1, hSA p.2⟩ ⟨q.1, hSA q.2⟩ ⟨r.1, hSA r.2⟩ ⟨s.1, hSA s.2⟩ c hc hvec

private theorem linearIndependent_of_proj_ne
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv) :
    LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply hne
    rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff]
    have hg0 : g 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hg
      exact h1 ((smul_eq_zero.mp hg).resolve_right hv)
    refine ⟨-g 1 / g 0, div_ne_zero (neg_ne_zero.mpr h1) hg0, ?_⟩
    have h0 : g 0 • u = -(g 1 • v) := eq_neg_of_add_eq_zero_left hg
    calc u = (g 0)⁻¹ • (g 0 • u) := by rw [smul_smul, inv_mul_cancel₀ hg0, one_smul]
      _ = (g 0)⁻¹ • (-(g 1 • v)) := by rw [h0]
      _ = (-g 1 / g 0) • v := by rw [← neg_smul, smul_smul, div_eq_inv_mul, mul_comm]
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hg
    exact (smul_eq_zero.mp hg).resolve_right hu
  intro i; fin_cases i <;> assumption

private theorem linearMap_eq_zero_of_two_nonparallel
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv)
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (hLu : L u = 0) (hLv : L v = 0) :
    L = 0 := by
  have hind := linearIndependent_of_proj_ne hu hv hne
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hind hcard
  have hb0 : b 0 = u := by simp [b, basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : b 1 = v := by simp [b, basisOfLinearIndependentOfCardEqFinrank]
  apply b.ext
  intro i; fin_cases i
  · simp [hb0, hLu]
  · simp [hb1, hLv]

private theorem exists_linearMap_of_two_nonparallel
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv) (α β : ℝ) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ, L u = α ∧ L v = β := by
  have hind := linearIndependent_of_proj_ne hu hv hne
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hind hcard
  have hb0 : b 0 = u := by simp [b, basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : b 1 = v := by simp [b, basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨b.constr ℝ ![α, β], ?_, ?_⟩
  · rw [← hb0, Module.Basis.constr_basis]; rfl
  · rw [← hb1, Module.Basis.constr_basis]; rfl

private theorem secantDirections_card_ge_three_of_noncollinear_triple
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ d₁ d₂ d₃ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)),
      d₁ ∈ secantDirections (by classical exact ({a, b, c} : Finset _)) ∧
      d₂ ∈ secantDirections (by classical exact ({a, b, c} : Finset _)) ∧
      d₃ ∈ secantDirections (by classical exact ({a, b, c} : Finset _)) ∧
      d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ := by
  classical
  obtain ⟨hab, hac, hbc⟩ := not_collinear_third_ne hcol
  let d₁ := Projectivization.mk ℝ (b - a) (sub_ne_zero.mpr hab.symm)
  let d₂ := Projectivization.mk ℝ (c - a) (sub_ne_zero.mpr hac.symm)
  let d₃ := Projectivization.mk ℝ (c - b) (sub_ne_zero.mpr hbc.symm)
  have hnot_par : ∀ (x y z : EuclideanSpace ℝ (Fin 2)),
      Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) =
        Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ (hyx : y ≠ x) (hzx : z ≠ x),
      Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr hyx) ≠
        Projectivization.mk ℝ (z - x) (sub_ne_zero.mpr hzx) := by
    intro x y z hset _ _ h
    rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at h
    rcases h with ⟨r, _, hr⟩
    apply hcol; rw [← hset]
    rw [collinear_iff_of_mem (by simp : x ∈ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))))]
    refine ⟨z - x, fun p hp ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨r, by rw [vadd_eq_add, ← hr]; abel⟩
    · exact ⟨1, by simp⟩
  have hset_cba : Collinear ℝ ({c, b, a} : Set (EuclideanSpace ℝ (Fin 2))) =
      Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨d₁, d₂, d₃,
    mem_secantDirections_iff.mpr ⟨a, by simp, b, by simp, hab, rfl⟩,
    mem_secantDirections_iff.mpr ⟨a, by simp, c, by simp, hac, rfl⟩,
    mem_secantDirections_iff.mpr ⟨b, by simp, c, by simp, hbc, rfl⟩,
    hnot_par a b c rfl hab.symm hac.symm, ?_, fun h ↦ hnot_par c b a hset_cba hbc hac
      (by rw [projectivization_mk_neg_sub b c hbc, projectivization_mk_neg_sub a c hac]
          exact h.symm)⟩
  intro h
  rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at h
  rcases h with ⟨r, _, hr⟩
  apply hcol
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))]
  refine ⟨c - b, fun p hp ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨r, by rw [vadd_eq_add, ← hr]; abel⟩
  · exact ⟨r + 1, by rw [vadd_eq_add, add_smul, one_smul, ← hr]; abel⟩

/-! ### Section 5.1: Contagious Triangles -/

section ContagiousTriangles

/-- Reachable merge closure `trianglePartitionRel A T` on $\mathbb{R}^2$ starting from the
initial partition in which $T \cap A$ forms one class and all other points are singletons. -/
inductive trianglePartitionRel (A T : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop
  | refl (x : EuclideanSpace ℝ (Fin 2)) : trianglePartitionRel A T x x
  | base {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A) (hy : y ∈ A)
      (hxT : x ∈ T) (hyT : y ∈ T) : trianglePartitionRel A T x y
  | symm {x y : EuclideanSpace ℝ (Fin 2)} :
      trianglePartitionRel A T x y → trianglePartitionRel A T y x
  | trans {x y z : EuclideanSpace ℝ (Fin 2)} :
      trianglePartitionRel A T x y → trianglePartitionRel A T y z →
      trianglePartitionRel A T x z
  | merge {p q x y : EuclideanSpace ℝ (Fin 2)}
      (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q)
      (hrel : trianglePartitionRel A T p q)
      (hx : x ∈ A) (hy : y ∈ A) (hpar : AreParallelVec (y - x) (q - p)) :
      trianglePartitionRel A T x y

/-- `trianglePartitionRel A T` is an equivalence relation. -/
theorem trianglePartitionRel_equivalence (A T : Finset (EuclideanSpace ℝ (Fin 2))) :
    Equivalence (trianglePartitionRel A T) where
  refl := trianglePartitionRel.refl
  symm h := trianglePartitionRel.symm h
  trans h₁ h₂ := trianglePartitionRel.trans h₁ h₂

private theorem trianglePartitionRel_mem_iff {A T : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : trianglePartitionRel A T x y) :
    x ∈ A ↔ y ∈ A := by
  induction h with
  | refl _ => exact Iff.rfl
  | base hx hy _ _ => exact iff_of_true hx hy
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | merge _ _ _ _ hx hy _ => exact iff_of_true hx hy

/-- Initial partition of $A$ as a `Setoid A` in which $T \cap A$ forms one class and all other
points are singletons. -/
def initTriangleSetoid (A T : Finset (EuclideanSpace ℝ (Fin 2))) : Setoid A where
  r x y := x = y ∨ ((x : EuclideanSpace ℝ (Fin 2)) ∈ T ∧ (y : EuclideanSpace ℝ (Fin 2)) ∈ T)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨hx, hy⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hx⟩
      trans := by
        rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy', hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩ }

/-- Definitional unfolding of `initTriangleSetoid`. -/
theorem initTriangleSetoid_def (A T : Finset (EuclideanSpace ℝ (Fin 2))) :
    (initTriangleSetoid A T).r =
      fun x y : A ↦ x = y ∨ ((x : EuclideanSpace ℝ (Fin 2)) ∈ T ∧
        (y : EuclideanSpace ℝ (Fin 2)) ∈ T) := (rfl)

/-- Equivalence characterization of `initTriangleSetoid`. -/
theorem initTriangleSetoid_iff {A T : Finset (EuclideanSpace ℝ (Fin 2))} {x y : A} :
    initTriangleSetoid A T x y ↔
      x = y ∨ ((x : EuclideanSpace ℝ (Fin 2)) ∈ T ∧ (y : EuclideanSpace ℝ (Fin 2)) ∈ T) :=
  Iff.rfl

/-- Single strict partition-merge step on `Setoid A`, merging distinct classes containing
$x$ and $y$ whenever $xy \parallel pq$ for distinct points $p \neq q$ in a common class. -/
def PartitionMergeStep (A : Finset (EuclideanSpace ℝ (Fin 2))) (S₁ S₂ : Setoid A) : Prop :=
  ∃ p q x y : A, p ≠ q ∧ S₁ p q ∧ AreParallelVec (y.1 - x.1) (q.1 - p.1) ∧ ¬ S₁ x y ∧
    S₂ = Relation.EqvGen.setoid (fun u v : A ↦ S₁ u v ∨ (u = x ∧ v = y))

/-- Definitional unfolding of `PartitionMergeStep`. -/
theorem partitionMergeStep_def (A : Finset (EuclideanSpace ℝ (Fin 2))) (S₁ S₂ : Setoid A) :
    PartitionMergeStep A S₁ S₂ =
      (∃ p q x y : A, p ≠ q ∧ S₁ p q ∧ AreParallelVec (y.1 - x.1) (q.1 - p.1) ∧ ¬ S₁ x y ∧
        S₂ = Relation.EqvGen.setoid (fun u v : A ↦ S₁ u v ∨ (u = x ∧ v = y))) := (rfl)

/-- Equivalence characterization of `PartitionMergeStep`. -/
theorem partitionMergeStep_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} {S₁ S₂ : Setoid A} :
    PartitionMergeStep A S₁ S₂ ↔
      ∃ p q x y : A, p ≠ q ∧ S₁ p q ∧ AreParallelVec (y.1 - x.1) (q.1 - p.1) ∧ ¬ S₁ x y ∧
        S₂ = Relation.EqvGen.setoid (fun u v : A ↦ S₁ u v ∨ (u = x ∧ v = y)) :=
  Iff.rfl

/-- A partition `S : Setoid A` is terminal if no further strict merge step is possible. -/
def IsTerminalPartition (A : Finset (EuclideanSpace ℝ (Fin 2))) (S : Setoid A) : Prop :=
  ∀ p q x y : A, p ≠ q → S p q → AreParallelVec (y.1 - x.1) (q.1 - p.1) → S x y

/-- Definitional unfolding of `IsTerminalPartition`. -/
theorem isTerminalPartition_def (A : Finset (EuclideanSpace ℝ (Fin 2))) (S : Setoid A) :
    IsTerminalPartition A S =
      ∀ p q x y : A, p ≠ q → S p q → AreParallelVec (y.1 - x.1) (q.1 - p.1) → S x y := (rfl)

/-- Equivalence characterization of `IsTerminalPartition`. -/
theorem isTerminalPartition_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} {S : Setoid A} :
    IsTerminalPartition A S ↔
      ∀ p q x y : A, p ≠ q → S p q → AreParallelVec (y.1 - x.1) (q.1 - p.1) → S x y :=
  Iff.rfl

/-- Any partition of a finite set $A$ reaches a terminal partition after finitely many merge
steps. -/
theorem partitionMergeStep_terminates (A : Finset (EuclideanSpace ℝ (Fin 2))) (S : Setoid A) :
    ∃ S' : Setoid A, Relation.ReflTransGen (PartitionMergeStep A) S S' ∧
      IsTerminalPartition A S' := by
  classical
  let countRel : Setoid A → ℕ := fun R ↦
    (Finset.univ.filter fun uv : A × A ↦ R uv.1 uv.2).card
  let rank : Setoid A → ℕ := fun R ↦ Fintype.card (A × A) - countRel R
  suffices h : ∀ n (R : Setoid A), rank R ≤ n →
      ∃ S' : Setoid A, Relation.ReflTransGen (PartitionMergeStep A) R S' ∧
        IsTerminalPartition A S' from h (rank S) S le_rfl
  intro n
  induction n with
  | zero =>
    intro R hn
    refine ⟨R, Relation.ReflTransGen.refl, fun p q x y _ _ _ ↦ ?_⟩
    by_contra hxy
    have hlt : countRel R < Fintype.card (A × A) := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
          have hmem : (x, y) ∈ Finset.univ.filter fun uv : A × A ↦ R uv.1 uv.2 := by
            rw [heq]; exact Finset.mem_univ _
          exact hxy (Finset.mem_filter.mp hmem).2⟩)
    dsimp [rank] at hn
    omega
  | succ n ih =>
    intro R hn
    by_cases hterm : IsTerminalPartition A R
    · exact ⟨R, Relation.ReflTransGen.refl, hterm⟩
    · simp only [isTerminalPartition_iff] at hterm
      push Not at hterm
      rcases hterm with ⟨p, q, x, y, hpq, hRp, hpar, hnxy⟩
      let R' := Relation.EqvGen.setoid (fun u v : A ↦ R u v ∨ (u = x ∧ v = y))
      have hstep : PartitionMergeStep A R R' := ⟨p, q, x, y, hpq, hRp, hpar, hnxy, rfl⟩
      have hsub : (Finset.univ.filter fun uv : A × A ↦ R uv.1 uv.2) ⊂
          (Finset.univ.filter fun uv : A × A ↦ R' uv.1 uv.2) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun hmem ↦
            hnxy (Finset.mem_filter.mp hmem).2⟩
          exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
        · intro uv huv
          rw [Finset.mem_filter] at huv ⊢
          exact ⟨huv.1, Relation.EqvGen.rel _ _ (Or.inl huv.2)⟩
      have hlt : countRel R < countRel R' := Finset.card_lt_card hsub
      have hle_univ : countRel R' ≤ Fintype.card (A × A) := by
        rw [← Finset.card_univ]
        exact Finset.card_filter_le _ _
      have hrank : rank R' ≤ n := by
        dsimp [rank] at hn ⊢
        omega
      obtain ⟨S', hreach, hterm'⟩ := ih R' hrank
      exact ⟨S', Relation.ReflTransGen.head hstep hreach, hterm'⟩

private theorem partitionMergeStep_le {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {S₁ S₂ : Setoid A} (h : PartitionMergeStep A S₁ S₂) : ∀ u v : A, S₁ u v → S₂ u v := by
  rcases h with ⟨_, _, _, _, _, _, _, _, rfl⟩
  intro u v huv
  exact Relation.EqvGen.rel _ _ (Or.inl huv)

private theorem reflTransGen_partitionMergeStep_le {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {S₁ S₂ : Setoid A} (h : Relation.ReflTransGen (PartitionMergeStep A) S₁ S₂) :
    ∀ u v : A, S₁ u v → S₂ u v := by
  induction h with
  | refl => exact fun _ _ h ↦ h
  | tail _ hstep ih => exact fun u v huv ↦ partitionMergeStep_le hstep u v (ih u v huv)

/-- Confluence and order-independence of triangle contagion: every terminal partition reachable
from `initTriangleSetoid A T` coincides with `trianglePartitionRel A T` on `A`. -/
theorem trianglePartitionRel_confluence {A T : Finset (EuclideanSpace ℝ (Fin 2))}
    {S : Setoid A} (hreach : Relation.ReflTransGen (PartitionMergeStep A)
      (initTriangleSetoid A T) S)
    (hterm : IsTerminalPartition A S) :
    ∀ x y : A, S x y ↔ trianglePartitionRel A T x.1 y.1 := by
  have hle : ∀ x y : A, S x y → trianglePartitionRel A T x.1 y.1 := by
    suffices h : ∀ R : Setoid A,
        Relation.ReflTransGen (PartitionMergeStep A) (initTriangleSetoid A T) R →
        ∀ x y : A, R x y → trianglePartitionRel A T x.1 y.1 from h S hreach
    intro R hR
    induction hR with
    | refl =>
      rintro x y (rfl | ⟨hxT, hyT⟩)
      · exact trianglePartitionRel.refl _
      · exact trianglePartitionRel.base x.2 y.2 hxT hyT
    | tail _ hstep ih =>
      rcases hstep with ⟨p, q, x₀, y₀, hpq, hRp, hpar, _, rfl⟩
      intro u v huv
      induction huv with
      | rel u v h =>
        rcases h with huv | ⟨rfl, rfl⟩
        · exact ih u v huv
        · exact trianglePartitionRel.merge p.2 q.2 (fun h ↦ hpq (Subtype.ext h))
            (ih p q hRp) u.2 v.2 hpar
      | refl => exact trianglePartitionRel.refl _
      | symm _ _ _ ihs => exact trianglePartitionRel.symm ihs
      | trans _ _ _ _ _ ih₁ ih₂ => exact trianglePartitionRel.trans ih₁ ih₂
  have hge : ∀ u v : EuclideanSpace ℝ (Fin 2), trianglePartitionRel A T u v →
      ∀ (hu : u ∈ A) (hv : v ∈ A), S ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | refl _ => exact fun _ _ ↦ S.refl _
    | base hx hy hxT hyT =>
      intro hu hv
      exact reflTransGen_partitionMergeStep_le hreach ⟨_, hu⟩ ⟨_, hv⟩ (Or.inr ⟨hxT, hyT⟩)
    | symm _ ih => exact fun hu hv ↦ S.symm (ih hv hu)
    | trans h₁ _ ih₁ ih₂ =>
      intro hu hv
      have hw : _ ∈ A := (trianglePartitionRel_mem_iff h₁).mp hu
      exact S.trans (ih₁ hu hw) (ih₂ hw hv)
    | merge hp hq hpq _ hx hy hpar ih =>
      intro hu hv
      exact hterm ⟨_, hp⟩ ⟨_, hq⟩ ⟨_, hu⟩ ⟨_, hv⟩ (fun h ↦ hpq (congrArg Subtype.val h))
        (ih hp hq) hpar
  exact fun x y ↦ ⟨hle x y, fun h ↦ hge x.1 y.1 h x.2 y.2⟩

/-- Any two terminal partitions reachable from `initTriangleSetoid A T` are identical. -/
theorem partitionMergeStep_order_independent {A T : Finset (EuclideanSpace ℝ (Fin 2))}
    {S₁ S₂ : Setoid A}
    (hr₁ : Relation.ReflTransGen (PartitionMergeStep A) (initTriangleSetoid A T) S₁)
    (ht₁ : IsTerminalPartition A S₁)
    (hr₂ : Relation.ReflTransGen (PartitionMergeStep A) (initTriangleSetoid A T) S₂)
    (ht₂ : IsTerminalPartition A S₂) : S₁ = S₂ := by
  ext x y
  exact (trianglePartitionRel_confluence hr₁ ht₁ x y).trans
    (trianglePartitionRel_confluence hr₂ ht₂ x y).symm

/-- A non-collinear triple $T \subseteq A$ is *contagious* in $A$ if the terminal partition
under `trianglePartitionRel A T` consists of a single class. -/
def IsContagiousTriangle (A T : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  T ⊆ A ∧ T.card = 3 ∧ ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∀ x ∈ A, ∀ y ∈ A, trianglePartitionRel A T x y

/-- Definitional unfolding of `IsContagiousTriangle`. -/
theorem isContagiousTriangle_def (A T : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsContagiousTriangle A T =
      (T ⊆ A ∧ T.card = 3 ∧ ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ x ∈ A, ∀ y ∈ A, trianglePartitionRel A T x y) := (rfl)

/-- Equivalence characterization of `IsContagiousTriangle`. -/
theorem isContagiousTriangle_iff {A T : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsContagiousTriangle A T ↔
      T ⊆ A ∧ T.card = 3 ∧ ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ x ∈ A, ∀ y ∈ A, trianglePartitionRel A T x y :=
  Iff.rfl

/-- A planar finite set $A \subset \mathbb{R}^2$ satisfies property $C(A)$ if it contains a
contagious triangle. -/
def HasContagiousTriangle (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), IsContagiousTriangle A T

/-- Definitional unfolding of `HasContagiousTriangle`. -/
theorem hasContagiousTriangle_def (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    HasContagiousTriangle A =
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), IsContagiousTriangle A T := (rfl)

/-- Equivalence characterization of `HasContagiousTriangle`. -/
theorem hasContagiousTriangle_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} :
    HasContagiousTriangle A ↔
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), IsContagiousTriangle A T :=
  Iff.rfl

/-- Every point set admitting a contagious triangle is height-rigid. -/
theorem isHeightRigid_of_hasContagiousTriangle {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hC : HasContagiousTriangle A) : IsHeightRigid A := by
  classical
  rcases hC with ⟨T, hTA, hTcard, hTcol, hTall⟩
  rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, _, _, _, hTeq⟩
  have haT : a ∈ T := hTeq ▸ by simp
  have hbT : b ∈ T := hTeq ▸ by simp
  have hcT : c ∈ T := hTeq ▸ by simp
  have haA : a ∈ A := hTA haT
  have hbA : b ∈ A := hTA hbT
  have hcA : c ∈ A := hTA hcT
  have hcol3 : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [hTeq] using hTcol
  rw [isHeightRigid_iff]
  intro z hz
  obtain ⟨f, hfa, hfb, hfc⟩ := exists_affineMap_eq_on_noncollinear_triple hcol3
    (z ⟨a, haA⟩) (z ⟨b, hbA⟩) (z ⟨c, hcA⟩)
  let h : A → ℝ := fun x ↦ z x - f x.1
  have hadm : IsAdmissibleHeight A h := isAdmissibleHeight_sub_affine hz f
  have hvanish : ∀ x ∈ T, ∀ hx : x ∈ A, h ⟨x, hx⟩ = 0 := by
    intro x hx hxA
    rw [hTeq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact sub_eq_zero.mpr hfa.symm
    · exact sub_eq_zero.mpr hfb.symm
    · exact sub_eq_zero.mpr hfc.symm
  have hconst : ∀ u v : EuclideanSpace ℝ (Fin 2), trianglePartitionRel A T u v →
      ∀ (hu : u ∈ A) (hv : v ∈ A), h ⟨u, hu⟩ = h ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | refl _ => exact fun _ _ ↦ rfl
    | base hx hy hxT hyT =>
      intro hu hv
      rw [hvanish _ hxT hu, hvanish _ hyT hv]
    | symm _ ih => exact fun hu hv ↦ (ih hv hu).symm
    | trans h₁ _ ih₁ ih₂ =>
      intro hu hv
      have hw : _ ∈ A := (trianglePartitionRel_mem_iff h₁).mp hu
      exact (ih₁ hu hw).trans (ih₂ hw hv)
    | merge hp hq _ _ hx hy hpar ih =>
      intro hu hv
      rcases areParallelVec_iff.mp hpar with ⟨r, hr, hvec⟩
      have hdiff := (isAdmissibleHeight_iff.mp hadm) ⟨_, hu⟩ ⟨_, hv⟩ ⟨_, hp⟩ ⟨_, hq⟩ r hr hvec
      have hpq_eq := ih hp hq
      rw [hpq_eq, sub_self, mul_zero] at hdiff
      linarith
  refine ⟨f, fun x ↦ ?_⟩
  have hx0 : h x = 0 := by
    rw [hconst x.1 a (hTall x.1 x.2 a haA) x.2 haA]
    exact hvanish a haT haA
  exact sub_eq_zero.mp hx0

/-- A non-collinear triple $T \subseteq A$ is *monotonically contagious* in $A$ if the points of
$A$ can be ordered $a_0, \ldots, a_{n-1}$ starting with $T = \{a_0, a_1, a_2\}$ such that every
later point $a_r$ ($r \ge 3$) has a secant $a_r - a_k$ parallel to some earlier secant $a_j - a_i$
($i, j, k < r$, $i \ne j$). -/
def IsMonotoneContagiousTriangle (A T : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  T ⊆ A ∧ T.card = 3 ∧ ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∃ (a : Fin A.card ≃ A),
      (∀ i : Fin A.card, (i : ℕ) < 3 → (a i : EuclideanSpace ℝ (Fin 2)) ∈ T) ∧
      ∀ r : Fin A.card, 3 ≤ (r : ℕ) →
        ∃ i j k : Fin A.card, (i : ℕ) < (r : ℕ) ∧ (j : ℕ) < (r : ℕ) ∧ (k : ℕ) < (r : ℕ) ∧
          i ≠ j ∧ AreParallelVec ((a r : EuclideanSpace ℝ (Fin 2)) - (a k : _))
            ((a j : EuclideanSpace ℝ (Fin 2)) - (a i : _))

/-- Definitional unfolding of `IsMonotoneContagiousTriangle`. -/
theorem isMonotoneContagiousTriangle_def (A T : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsMonotoneContagiousTriangle A T =
      (T ⊆ A ∧ T.card = 3 ∧ ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∃ (a : Fin A.card ≃ A),
          (∀ i : Fin A.card, (i : ℕ) < 3 → (a i : EuclideanSpace ℝ (Fin 2)) ∈ T) ∧
          ∀ r : Fin A.card, 3 ≤ (r : ℕ) →
            ∃ i j k : Fin A.card, (i : ℕ) < (r : ℕ) ∧ (j : ℕ) < (r : ℕ) ∧ (k : ℕ) < (r : ℕ) ∧
              i ≠ j ∧ AreParallelVec ((a r : EuclideanSpace ℝ (Fin 2)) - (a k : _))
                ((a j : EuclideanSpace ℝ (Fin 2)) - (a i : _))) := (rfl)

/-- Equivalence characterization of `IsMonotoneContagiousTriangle`. -/
theorem isMonotoneContagiousTriangle_iff {A T : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsMonotoneContagiousTriangle A T ↔
      T ⊆ A ∧ T.card = 3 ∧ ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∃ (a : Fin A.card ≃ A),
          (∀ i : Fin A.card, (i : ℕ) < 3 → (a i : EuclideanSpace ℝ (Fin 2)) ∈ T) ∧
          ∀ r : Fin A.card, 3 ≤ (r : ℕ) →
            ∃ i j k : Fin A.card, (i : ℕ) < (r : ℕ) ∧ (j : ℕ) < (r : ℕ) ∧ (k : ℕ) < (r : ℕ) ∧
              i ≠ j ∧ AreParallelVec ((a r : EuclideanSpace ℝ (Fin 2)) - (a k : _))
                ((a j : EuclideanSpace ℝ (Fin 2)) - (a i : _)) :=
  Iff.rfl

/-- Property $M(A)$: existence of a monotonically contagious triangle in $A$. -/
def HasMonotoneContagiousTriangle (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), IsMonotoneContagiousTriangle A T

/-- Definitional unfolding of `HasMonotoneContagiousTriangle`. -/
theorem hasMonotoneContagiousTriangle_def (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    HasMonotoneContagiousTriangle A =
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), IsMonotoneContagiousTriangle A T := (rfl)

/-- Equivalence characterization of `HasMonotoneContagiousTriangle`. -/
theorem hasMonotoneContagiousTriangle_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} :
    HasMonotoneContagiousTriangle A ↔
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), IsMonotoneContagiousTriangle A T :=
  Iff.rfl

/-- Single-point iterative addition step $U \mapsto U \cup \{y\}$ where $y \in A \setminus U$ and
$y - x \parallel q - p$ for some $x, p, q \in U$ with $p \ne q$. -/
def MonotoneAddStep (A U₁ U₂ : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ y ∈ A, y ∉ U₁ ∧ ∃ x ∈ U₁, ∃ p ∈ U₁, ∃ q ∈ U₁, p ≠ q ∧
    AreParallelVec (y - x) (q - p) ∧ U₂ = insert y U₁

/-- Definitional unfolding of `MonotoneAddStep`. -/
theorem monotoneAddStep_def (A U₁ U₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
    MonotoneAddStep A U₁ U₂ =
      (∃ y ∈ A, y ∉ U₁ ∧ ∃ x ∈ U₁, ∃ p ∈ U₁, ∃ q ∈ U₁, p ≠ q ∧
        AreParallelVec (y - x) (q - p) ∧ U₂ = insert y U₁) := (rfl)

/-- Equivalence characterization of `MonotoneAddStep`. -/
theorem monotoneAddStep_iff {A U₁ U₂ : Finset (EuclideanSpace ℝ (Fin 2))} :
    MonotoneAddStep A U₁ U₂ ↔
      ∃ y ∈ A, y ∉ U₁ ∧ ∃ x ∈ U₁, ∃ p ∈ U₁, ∃ q ∈ U₁, p ≠ q ∧
        AreParallelVec (y - x) (q - p) ∧ U₂ = insert y U₁ :=
  Iff.rfl

/-- Equivalence between `IsMonotoneContagiousTriangle A T` and iterative single-point additions
from $T$ to $A$. -/
theorem isMonotoneContagiousTriangle_iff_reflTransGen_monotoneAddStep
    {A T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hTA : T ⊆ A) (hTcard : T.card = 3)
    (hTcol : ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsMonotoneContagiousTriangle A T ↔ Relation.ReflTransGen (MonotoneAddStep A) T A := by
  classical
  constructor
  · rintro ⟨_, _, _, a, haT, ha_step⟩
    let pref : ∀ m ≤ A.card, Finset (EuclideanSpace ℝ (Fin 2)) := fun m hm ↦
      (Finset.range m).attach.image fun i ↦
        (a ⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) hm⟩ : EuclideanSpace ℝ (Fin 2))
    have hmem_pref_iff : ∀ (m : ℕ) (hm : m ≤ A.card) (x : EuclideanSpace ℝ (Fin 2)),
        x ∈ pref m hm ↔ ∃ (idx : ℕ) (hidx : idx < m),
          (a ⟨idx, lt_of_lt_of_le hidx hm⟩ : EuclideanSpace ℝ (Fin 2)) = x := by
      intro m hm x
      simp only [pref, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range]
    have h3le : 3 ≤ A.card := hTcard ▸ Finset.card_le_card hTA
    have hpref_three : pref 3 h3le = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases (hmem_pref_iff 3 h3le x).mp hx with ⟨idx, hidx, rfl⟩
        exact haT ⟨idx, lt_of_lt_of_le hidx h3le⟩ hidx
      · rw [hTcard]
        have hinj : Set.InjOn (fun i : { i : ℕ // i ∈ Finset.range 3 } ↦
            (a ⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) h3le⟩ : EuclideanSpace ℝ (Fin 2)))
            (Finset.range 3).attach := fun i _ j _ hij ↦
          Subtype.ext (congrArg Fin.val (a.injective (Subtype.ext hij)))
        rw [Finset.card_image_of_injOn hinj, Finset.card_attach, Finset.card_range]
    have hpref_all : pref A.card le_rfl = A := by
      ext x
      rw [hmem_pref_iff A.card le_rfl x]
      refine ⟨fun ⟨idx, hidx, heq⟩ ↦ heq ▸ (a ⟨idx, hidx⟩).2, fun hx ↦ ?_⟩
      exact ⟨(a.symm ⟨x, hx⟩).1, (a.symm ⟨x, hx⟩).2, by simp⟩
    have hreach : ∀ (m : ℕ) (hm : m ≤ A.card), 3 ≤ m →
        Relation.ReflTransGen (MonotoneAddStep A) T (pref m hm) := by
      intro m
      induction m with
      | zero => intro _ h3; omega
      | succ m ih =>
        intro hm h3
        by_cases hm3 : m < 3
        · have heq3 : m + 1 = 3 := by omega
          have hpref_eq : pref (m + 1) hm = T := by
            calc pref (m + 1) hm = pref 3 h3le := by congr 1
              _ = T := hpref_three
          rw [hpref_eq]
        · have hm_ge : 3 ≤ m := by omega
          have hm_le : m ≤ A.card := by omega
          have hm_lt : m < A.card := by omega
          let r : Fin A.card := ⟨m, hm_lt⟩
          obtain ⟨i, j, k, hi, hj, hk, hij, hpar⟩ := ha_step r hm_ge
          have hnot_mem : (a r : EuclideanSpace ℝ (Fin 2)) ∉ pref m hm_le := by
            rw [hmem_pref_iff m hm_le]
            rintro ⟨idx, hidx, heq⟩
            have := congrArg Fin.val (a.injective (Subtype.ext heq))
            dsimp [r] at this
            omega
          have hsucc_eq : pref (m + 1) hm =
              insert (a r : EuclideanSpace ℝ (Fin 2)) (pref m hm_le) := by
            ext x
            rw [hmem_pref_iff (m + 1) hm x, Finset.mem_insert, hmem_pref_iff m hm_le x]
            constructor
            · rintro ⟨idx, hidx, rfl⟩
              by_cases hidxm : idx = m
              · left
                have hidx_eq : (⟨idx, lt_of_lt_of_le hidx hm⟩ : Fin A.card) = r := Fin.ext hidxm
                rw [hidx_eq]
              · right
                exact ⟨idx, by omega, rfl⟩
            · rintro (rfl | ⟨idx, hidx, rfl⟩)
              · exact ⟨m, Nat.lt_succ_self m, rfl⟩
              · exact ⟨idx, by omega, rfl⟩
          have hstep : MonotoneAddStep A (pref m hm_le) (pref (m + 1) hm) :=
            ⟨(a r : _), (a r).2, hnot_mem,
              (a k : _), (hmem_pref_iff m hm_le _).mpr ⟨k.1, hk, rfl⟩,
              (a i : _), (hmem_pref_iff m hm_le _).mpr ⟨i.1, hi, rfl⟩,
              (a j : _), (hmem_pref_iff m hm_le _).mpr ⟨j.1, hj, rfl⟩,
              fun h ↦ hij (a.injective (Subtype.ext h)), hpar, hsucc_eq⟩
          exact Relation.ReflTransGen.tail (ih hm_le hm_ge) hstep
    convert hreach A.card le_rfl h3le using 1
    exact hpref_all.symm
  · intro hreach
    refine ⟨hTA, hTcard, hTcol, ?_⟩
    suffices hex : ∀ U : Finset (EuclideanSpace ℝ (Fin 2)),
        Relation.ReflTransGen (MonotoneAddStep A) T U →
        T ⊆ U ∧ ∃ (L : List (EuclideanSpace ℝ (Fin 2))), L.Nodup ∧ L.toFinset = U ∧
          (∀ (m : ℕ) (hm : m < 3) (hm' : m < L.length), L[m] ∈ T) ∧
          (∀ (m : ℕ) (hm : 3 ≤ m) (hm' : m < L.length),
            ∃ (i j k : ℕ) (hi : i < m) (hj : j < m) (hk : k < m), i ≠ j ∧
              AreParallelVec (L[m] - L[k]'(lt_trans hk hm'))
                (L[j]'(lt_trans hj hm') - L[i]'(lt_trans hi hm'))) by
      obtain ⟨_, L, hnodup, htoFinset, hL3, hLstep⟩ := hex A hreach
      have hlen : L.length = A.card := by
        rw [← htoFinset, List.toFinset_card_of_nodup hnodup]
      let f : Fin A.card → A := fun i ↦
        ⟨L[i.1]'(lt_of_lt_of_eq i.2 hlen.symm),
          Eq.mpr (congrArg (L[i.1]'(lt_of_lt_of_eq i.2 hlen.symm) ∈ ·) htoFinset.symm)
            (List.mem_toFinset.mpr (List.getElem_mem _))⟩
      have hfinj : Function.Injective f := by
        intro i j hij
        have heq : L[i.1]'(lt_of_lt_of_eq i.2 hlen.symm) = L[j.1]'(lt_of_lt_of_eq j.2 hlen.symm) :=
          congrArg Subtype.val hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
      let e : Fin A.card ≃ A := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp⟩)
      refine ⟨e, fun i hi ↦ ?_, fun r hr ↦ ?_⟩
      · exact hL3 i.1 hi (lt_of_lt_of_eq i.2 hlen.symm)
      · obtain ⟨i, j, k, hi, hj, hk, hij, hpar⟩ := hLstep r.1 hr (lt_of_lt_of_eq r.2 hlen.symm)
        refine ⟨⟨i, lt_trans hi r.2⟩, ⟨j, lt_trans hj r.2⟩, ⟨k, lt_trans hk r.2⟩,
          hi, hj, hk, fun h ↦ hij (congrArg Fin.val h), hpar⟩
    intro U hU
    induction hU with
    | refl =>
      refine ⟨Finset.Subset.refl T, T.toList, T.nodup_toList, ?_, fun m _ hm' ↦ ?_,
        fun m hm hm' ↦ ?_⟩
      · ext x; simp
      · exact Finset.mem_toList.mp (List.getElem_mem _)
      · have hlen : T.toList.length = 3 := by rw [Finset.length_toList, hTcard]
        omega
    | tail _ hstep ih =>
      rcases ih with ⟨hTU, L, hnodup, htoFinset, hL3, hLstep⟩
      rcases hstep with ⟨y, _, hyU, x, hxU, p, hpU, q, hqU, hpq, hpar, rfl⟩
      rw [← htoFinset] at hyU hxU hpU hqU
      have hyL : y ∉ L := fun h ↦ hyU (List.mem_toFinset.mpr h)
      refine ⟨hTU.trans (Finset.subset_insert _ _), L ++ [y],
        List.nodup_append.mpr ⟨hnodup, List.nodup_singleton y, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; rintro rfl; exact hyL ha⟩, ?_, ?_, ?_⟩
      · ext z; simp [htoFinset]
      · intro m hm hm'
        have hmL : m < L.length := by
          have hlen3 : 3 ≤ L.length := by
            rw [← List.toFinset_card_of_nodup hnodup, htoFinset, ← hTcard]
            exact Finset.card_le_card hTU
          omega
        rw [List.getElem_append_left hmL]
        exact hL3 m hm hmL
      · intro m hm hm'
        rw [List.length_append, List.length_singleton] at hm'
        by_cases hmL : m < L.length
        · obtain ⟨i, j, k, hi, hj, hk, hij, hpar'⟩ := hLstep m hm hmL
          refine ⟨i, j, k, hi, hj, hk, hij, ?_⟩
          rw [List.getElem_append_left hmL, List.getElem_append_left (by omega : k < L.length),
            List.getElem_append_left (by omega : j < L.length),
            List.getElem_append_left (by omega : i < L.length)]
          exact hpar'
        · have hmeq : m = L.length := by omega
          subst hmeq
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxU)
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hpU)
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hqU)
          refine ⟨i, j, k, hi, hj, hk, fun h ↦ hpq (by subst h; rfl), ?_⟩
          rw [List.getElem_append_right (le_refl _),
            List.getElem_append_left hk, List.getElem_append_left hj,
            List.getElem_append_left hi]
          simpa using hpar

/-- Every monotonically contagious triangle is contagious ($M(A) \implies C(A)$). -/
theorem IsMonotoneContagiousTriangle.isContagiousTriangle
    {A T : Finset (EuclideanSpace ℝ (Fin 2))} (hM : IsMonotoneContagiousTriangle A T) :
    IsContagiousTriangle A T := by
  rcases hM with ⟨hTA, hTcard, hTcol, a, haT, ha_step⟩
  have hreach := (isMonotoneContagiousTriangle_iff_reflTransGen_monotoneAddStep hTA hTcard hTcol).mp
    ⟨hTA, hTcard, hTcol, a, haT, ha_step⟩
  refine ⟨hTA, hTcard, hTcol, ?_⟩
  suffices hU : ∀ U : Finset (EuclideanSpace ℝ (Fin 2)),
      Relation.ReflTransGen (MonotoneAddStep A) T U →
      U ⊆ A ∧ ∀ x ∈ U, ∀ y ∈ U, trianglePartitionRel A T x y from (hU A hreach).2
  intro U hU
  induction hU with
  | refl => exact ⟨hTA, fun x hx y hy ↦ trianglePartitionRel.base (hTA hx) (hTA hy) hx hy⟩
  | tail _ hstep ih =>
    rcases ih with ⟨hUA, hUrel⟩
    rcases hstep with ⟨y, hyA, _, x, hxU, p, hpU, q, hqU, hpq, hpar, rfl⟩
    refine ⟨Finset.insert_subset hyA hUA, fun u hu v hv ↦ ?_⟩
    have hyx : trianglePartitionRel A T x y :=
      trianglePartitionRel.merge (hUA hpU) (hUA hqU) hpq (hUrel p hpU q hqU)
        (hUA hxU) hyA hpar
    simp only [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact trianglePartitionRel.refl _
    · exact trianglePartitionRel.symm (trianglePartitionRel.trans (hUrel v hv x hxU) hyx)
    · exact trianglePartitionRel.trans (hUrel u hu x hxU) hyx
    · exact hUrel u hu v hv

/-- $M(A) \implies C(A)$ at the existential level. -/
theorem HasMonotoneContagiousTriangle.hasContagiousTriangle
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hM : HasMonotoneContagiousTriangle A) :
    HasContagiousTriangle A :=
  let ⟨T, hT⟩ := hM
  ⟨T, hT.isContagiousTriangle⟩

end ContagiousTriangles

/-! ### Section 5.2: Contagion of Directions -/

section DirectionContagion

/-- The family $\mathcal{R}_k(A)$ of non-collinear height-rigid subsets of $A$ of cardinality at
most $k$. -/
noncomputable def rigidSubsetsLe (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact A.powerset.filter fun S ↦
    ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsHeightRigid S ∧ S.card ≤ k

/-- Definitional unfolding of `rigidSubsetsLe`. -/
theorem rigidSubsetsLe_def (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    rigidSubsetsLe A k = by
      classical
      exact A.powerset.filter fun S ↦
        ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsHeightRigid S ∧ S.card ≤ k :=
  (rfl)

/-- Membership characterization of `rigidSubsetsLe`. -/
theorem mem_rigidSubsetsLe_iff {A S : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} :
    S ∈ rigidSubsetsLe A k ↔
      S ⊆ A ∧ ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsHeightRigid S ∧ S.card ≤ k := by
  classical
  simp [rigidSubsetsLe]

/-- Single direction-contagion step
$U \mapsto U \cup \bigcup_{S \in \mathcal{R}_k(A),\, |D(S) \cap U| \ge 2} D(S)$. -/
noncomputable def directionStep (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (U : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) :
    Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact U ∪ ((rigidSubsetsLe A k).filter fun S ↦ 1 < (secantDirections S ∩ U).card).biUnion
    secantDirections

/-- Definitional unfolding of `directionStep`. -/
theorem directionStep_def (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (U : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) :
    directionStep A k U = by
      classical
      exact U ∪ ((rigidSubsetsLe A k).filter fun S ↦ 1 < (secantDirections S ∩ U).card).biUnion
        secantDirections := (rfl)

/-- Membership characterization of `directionStep`. -/
theorem mem_directionStep_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {U : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))} {d : ℙ ℝ (EuclideanSpace ℝ (Fin 2))} :
    d ∈ directionStep A k U ↔
      d ∈ U ∨ ∃ S ∈ rigidSubsetsLe A k,
        (∃ d₁ ∈ secantDirections S, d₁ ∈ U ∧
          ∃ d₂ ∈ secantDirections S, d₂ ∈ U ∧ d₁ ≠ d₂) ∧
        d ∈ secantDirections S := by
  classical
  simp only [directionStep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.one_lt_card, Finset.mem_inter]
  constructor
  · rintro (hd | ⟨S, ⟨hS, d₁, ⟨hd₁S, hd₁U⟩, d₂, ⟨hd₂S, hd₂U⟩, hd12⟩, hdS⟩)
    · exact Or.inl hd
    · exact Or.inr ⟨S, hS, ⟨d₁, hd₁S, hd₁U, d₂, hd₂S, hd₂U, hd12⟩, hdS⟩
  · rintro (hd | ⟨S, hS, ⟨d₁, hd₁S, hd₁U, d₂, hd₂S, hd₂U, hd12⟩, hdS⟩)
    · exact Or.inl hd
    · exact Or.inr ⟨S, ⟨hS, d₁, ⟨hd₁S, hd₁U⟩, d₂, ⟨hd₂S, hd₂U⟩, hd12⟩, hdS⟩

/-- Iterated direction-contagion sets $U_t$ starting from $U_0 = L_0$. -/
noncomputable def directionIter (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) :
    ℕ → Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))
  | 0 => L₀
  | t + 1 => directionStep A k (directionIter A k L₀ t)

@[simp]
theorem directionIter_zero (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) :
    directionIter A k L₀ 0 = L₀ := (rfl)

@[simp]
theorem directionIter_succ (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) (t : ℕ) :
    directionIter A k L₀ (t + 1) = directionStep A k (directionIter A k L₀ t) := (rfl)

/-- The $k$-closure $\mathrm{cl}_k(L_0) = \bigcup_{t \ge 0} U_t$, realized as the finite union
over $0 \le t \le |D(A)|$. -/
noncomputable def directionClosure (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) :
    Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (Finset.range ((secantDirections A).card + 1)).biUnion (directionIter A k L₀)

/-- Definitional unfolding of `directionClosure`. -/
theorem directionClosure_def (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) :
    directionClosure A k L₀ = by
      classical
      exact (Finset.range ((secantDirections A).card + 1)).biUnion (directionIter A k L₀) := (rfl)

theorem directionIter_subset_succ (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) (t : ℕ) :
    directionIter A k L₀ t ⊆ directionIter A k L₀ (t + 1) := by
  intro d hd
  rw [directionIter_succ, mem_directionStep_iff]
  exact Or.inl hd

theorem directionIter_mono (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    directionIter A k L₀ t₁ ⊆ directionIter A k L₀ t₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (directionIter_subset_succ A k L₀ _)

private theorem secantDirections_mono {S A : Finset (EuclideanSpace ℝ (Fin 2))} (hSA : S ⊆ A) :
    secantDirections S ⊆ secantDirections A := by
  intro d hd
  rcases mem_secantDirections_iff.mp hd with ⟨p, hp, q, hq, hpq, rfl⟩
  exact mem_secantDirections_iff.mpr ⟨p, hSA hp, q, hSA hq, hpq, rfl⟩

theorem directionIter_subset_secantDirections {A : Finset (EuclideanSpace ℝ (Fin 2))} (k : ℕ)
    {L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))} (hL₀ : L₀ ⊆ secantDirections A) (t : ℕ) :
    directionIter A k L₀ t ⊆ secantDirections A := by
  induction t with
  | zero => exact hL₀
  | succ t ih =>
    intro d hd
    rw [directionIter_succ, mem_directionStep_iff] at hd
    rcases hd with hd | ⟨S, hS, _, hdS⟩
    · exact ih hd
    · exact secantDirections_mono (mem_rigidSubsetsLe_iff.mp hS).1 hdS

private theorem directionIter_fixpoint_of_eq {A : Finset (EuclideanSpace ℝ (Fin 2))} (k : ℕ)
    (L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) {t : ℕ}
    (heq : directionIter A k L₀ (t + 1) = directionIter A k L₀ t) (m : ℕ) :
    directionIter A k L₀ (t + m) = directionIter A k L₀ t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, directionIter_succ, ih, ← directionIter_succ, heq]

/-- Finite stabilization of $U_t$: for $L_0 \subseteq D(A)$, every iterate $U_t$ is contained in
$U_{|D(A)|}$. -/
theorem directionIter_subset_card {A : Finset (EuclideanSpace ℝ (Fin 2))} (k : ℕ)
    {L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))} (hL₀ : L₀ ⊆ secantDirections A) (t : ℕ) :
    directionIter A k L₀ t ⊆ directionIter A k L₀ (secantDirections A).card := by
  by_cases ht : t ≤ (secantDirections A).card
  · exact directionIter_mono A k L₀ ht
  · have hex : ∃ s ≤ (secantDirections A).card,
        directionIter A k L₀ (s + 1) = directionIter A k L₀ s := by
      by_contra hnone
      push Not at hnone
      have hcard_ge : ∀ m ≤ (secantDirections A).card + 1,
          m ≤ (directionIter A k L₀ m).card := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hsub := directionIter_subset_succ A k L₀ m
          have hne := hnone m (by omega)
          have hssub : directionIter A k L₀ m ⊂ directionIter A k L₀ (m + 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩
          have hlt := Finset.card_lt_card hssub
          have ihm := ih (by omega)
          omega
      have hbig := hcard_ge ((secantDirections A).card + 1) le_rfl
      have hle := Finset.card_le_card
        (directionIter_subset_secantDirections k hL₀ ((secantDirections A).card + 1))
      omega
    rcases hex with ⟨s, hs, hfix⟩
    have heq_t : directionIter A k L₀ t = directionIter A k L₀ s := by
      have : t = s + (t - s) := by omega
      rw [this, directionIter_fixpoint_of_eq k L₀ hfix (t - s)]
    rw [heq_t]
    exact directionIter_mono A k L₀ hs

/-- Membership characterization of `directionClosure` as the infinite union $\bigcup_{t \ge 0} U_t$.
-/
theorem mem_directionClosure_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))} (hL₀ : L₀ ⊆ secantDirections A)
    {d : ℙ ℝ (EuclideanSpace ℝ (Fin 2))} :
    d ∈ directionClosure A k L₀ ↔ ∃ t : ℕ, d ∈ directionIter A k L₀ t := by
  classical
  simp only [directionClosure, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨t, _, hd⟩
    exact ⟨t, hd⟩
  · rintro ⟨t, hd⟩
    exact ⟨(secantDirections A).card, Nat.lt_succ_self _, directionIter_subset_card k hL₀ t hd⟩

theorem directionClosure_subset_secantDirections {A : Finset (EuclideanSpace ℝ (Fin 2))} (k : ℕ)
    {L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))} (hL₀ : L₀ ⊆ secantDirections A) :
    directionClosure A k L₀ ⊆ secantDirections A := by
  intro d hd
  rcases (mem_directionClosure_iff hL₀).mp hd with ⟨t, hdt⟩
  exact directionIter_subset_secantDirections k hL₀ t hdt

/-- A pair of distinct directions $\{d_1, d_2\} \subseteq D(A)$ is *$k$-contagious* in $A$ if
$\mathrm{cl}_k(\{d_1, d_2\}) = D(A)$. -/
def IsKContagiousPair (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (d₁ d₂ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  d₁ ∈ secantDirections A ∧ d₂ ∈ secantDirections A ∧ d₁ ≠ d₂ ∧
    directionClosure A k (by classical exact ({d₁, d₂} : Finset _)) = secantDirections A

/-- Definitional unfolding of `IsKContagiousPair`. -/
theorem isKContagiousPair_def (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (d₁ d₂ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsKContagiousPair A k d₁ d₂ =
      (d₁ ∈ secantDirections A ∧ d₂ ∈ secantDirections A ∧ d₁ ≠ d₂ ∧
        directionClosure A k (by classical exact ({d₁, d₂} : Finset _)) = secantDirections A) :=
  (rfl)

/-- Equivalence characterization of `IsKContagiousPair`. -/
theorem isKContagiousPair_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {d₁ d₂ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsKContagiousPair A k d₁ d₂ ↔
      d₁ ∈ secantDirections A ∧ d₂ ∈ secantDirections A ∧ d₁ ≠ d₂ ∧
        directionClosure A k (by classical exact ({d₁, d₂} : Finset _)) = secantDirections A :=
  Iff.rfl

/-- Property $P_k(A)$: existence of a $k$-contagious pair of secant directions in $A$. -/
def HasDirectionContagion (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Prop :=
  ∃ d₁ d₂ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), IsKContagiousPair A k d₁ d₂

/-- Definitional unfolding of `HasDirectionContagion`. -/
theorem hasDirectionContagion_def (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    HasDirectionContagion A k =
      ∃ d₁ d₂ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), IsKContagiousPair A k d₁ d₂ := (rfl)

/-- Equivalence characterization of `HasDirectionContagion`. -/
theorem hasDirectionContagion_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} :
    HasDirectionContagion A k ↔
      ∃ d₁ d₂ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), IsKContagiousPair A k d₁ d₂ :=
  Iff.rfl

private theorem directionIter_le_k (A : Finset (EuclideanSpace ℝ (Fin 2))) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) (t : ℕ) :
    directionIter A k₁ L₀ t ⊆ directionIter A k₂ L₀ t := by
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih =>
    intro d hd
    rw [directionIter_succ, mem_directionStep_iff] at hd ⊢
    rcases hd with hd | ⟨S, hS, ⟨e₁, he₁S, he₁U, e₂, he₂S, he₂U, he12⟩, hdS⟩
    · exact Or.inl (ih hd)
    · right
      rcases mem_rigidSubsetsLe_iff.mp hS with ⟨hSA, hScol, hSrig, hScard⟩
      exact ⟨S, mem_rigidSubsetsLe_iff.mpr ⟨hSA, hScol, hSrig, le_trans hScard hk⟩,
        ⟨e₁, he₁S, ih he₁U, e₂, he₂S, ih he₂U, he12⟩, hdS⟩

/-- Monotonicity of direction contagion in $k$: $P_k(A) \implies P_{k+1}(A)$. -/
theorem HasDirectionContagion.mono {A : Finset (EuclideanSpace ℝ (Fin 2))} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hP : HasDirectionContagion A k₁) : HasDirectionContagion A k₂ := by
  classical
  rcases hP with ⟨d₁, d₂, hd₁, hd₂, hd12, hcl⟩
  have hL₀ : ({d₁, d₂} : Finset _) ⊆ secantDirections A := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact hd₁
    · have h := Finset.mem_singleton.mp hd'; rw [h]; exact hd₂
  refine ⟨d₁, d₂, hd₁, hd₂, hd12, Finset.Subset.antisymm
    (directionClosure_subset_secantDirections k₂ hL₀) fun d hd ↦ ?_⟩
  rw [← hcl, mem_directionClosure_iff hL₀] at hd
  rw [mem_directionClosure_iff hL₀]
  rcases hd with ⟨t, hdt⟩
  exact ⟨t, directionIter_le_k A hk _ t hdt⟩

/-- If $P_k(A)$ holds for some $k$, then $A$ is height-rigid. -/
theorem isHeightRigid_of_hasDirectionContagion {A : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hP : HasDirectionContagion A k) : IsHeightRigid A := by
  classical
  rcases hP with ⟨d₁, d₂, hd₁, hd₂, hd12, hcl⟩
  rcases mem_secantDirections_iff.mp hd₁ with ⟨p₁, hp₁, q₁, hq₁, hpq₁, rfl⟩
  rcases mem_secantDirections_iff.mp hd₂ with ⟨p₂, hp₂, q₂, hq₂, hpq₂, rfl⟩
  let u := q₁ - p₁
  let v := q₂ - p₂
  have hu : u ≠ 0 := sub_ne_zero.mpr hpq₁.symm
  have hv : v ≠ 0 := sub_ne_zero.mpr hpq₂.symm
  rw [isHeightRigid_iff]
  intro z hz
  obtain ⟨L, hLu, hLv⟩ := exists_linearMap_of_two_nonparallel hu hv hd12
    (z ⟨q₁, hq₁⟩ - z ⟨p₁, hp₁⟩) (z ⟨q₂, hq₂⟩ - z ⟨p₂, hp₂⟩)
  let h : A → ℝ := fun x ↦ z x - L.toAffineMap x.1
  have hadm : IsAdmissibleHeight A h := isAdmissibleHeight_sub_affine hz L.toAffineMap
  have hL₀ : ({Projectivization.mk ℝ u hu, Projectivization.mk ℝ v hv} : Finset _) ⊆
      secantDirections A := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact hd₁
    · have h := Finset.mem_singleton.mp hd'; rw [h]; exact hd₂
  have hzero_iter : ∀ (t : ℕ) (d : ℙ ℝ (EuclideanSpace ℝ (Fin 2))),
      d ∈ directionIter A k
        ({Projectivization.mk ℝ u hu, Projectivization.mk ℝ v hv} : Finset _) t →
      ∀ p (hp : p ∈ A) q (hq : q ∈ A) (hpq : p ≠ q),
        Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm) = d →
        h ⟨q, hq⟩ = h ⟨p, hp⟩ := by
    intro t
    induction t with
    | zero =>
      intro d hdt0 p hp q hq hpq hdir
      rw [directionIter_zero, Finset.mem_insert, Finset.mem_singleton] at hdt0
      rcases hdt0 with rfl | rfl
      · rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at hdir
        rcases hdir with ⟨c, hc, hvec⟩
        have hdiff := (isAdmissibleHeight_iff_mem.mp hadm)
          p hp q hq p₁ hp₁ q₁ hq₁ hpq hpq₁ c hc hvec
        have h10 : h ⟨q₁, hq₁⟩ - h ⟨p₁, hp₁⟩ = 0 := by
          change z ⟨q₁, hq₁⟩ - L q₁ - (z ⟨p₁, hp₁⟩ - L p₁) = 0
          have : L q₁ - L p₁ = L u := by rw [← map_sub]
          linarith
        rw [h10, mul_zero] at hdiff
        linarith
      · rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at hdir
        rcases hdir with ⟨c, hc, hvec⟩
        have hdiff := (isAdmissibleHeight_iff_mem.mp hadm)
          p hp q hq p₂ hp₂ q₂ hq₂ hpq hpq₂ c hc hvec
        have h20 : h ⟨q₂, hq₂⟩ - h ⟨p₂, hp₂⟩ = 0 := by
          change z ⟨q₂, hq₂⟩ - L q₂ - (z ⟨p₂, hp₂⟩ - L p₂) = 0
          have : L q₂ - L p₂ = L v := by rw [← map_sub]
          linarith
        rw [h20, mul_zero] at hdiff
        linarith
    | succ t ih =>
      intro d hd p hp q hq hpq hdir
      rw [directionIter_succ, mem_directionStep_iff] at hd
      rcases hd with hd | ⟨S, hS, ⟨e₁, he₁S, he₁U, e₂, he₂S, he₂U, he12⟩, hdS⟩
      · exact ih d hd p hp q hq hpq hdir
      · rcases mem_rigidSubsetsLe_iff.mp hS with ⟨hSA, _, hSrig, _⟩
        rcases mem_secantDirections_iff.mp he₁S with ⟨r₁, hr₁S, s₁, hs₁S, hrs₁, rfl⟩
        rcases mem_secantDirections_iff.mp he₂S with ⟨r₂, hr₂S, s₂, hs₂S, hrs₂, rfl⟩
        obtain ⟨f, hf⟩ := (isHeightRigid_iff.mp hSrig) (fun a : S ↦ h ⟨a.1, hSA a.2⟩)
          (isAdmissibleHeight_mono hSA hadm)
        have hf1 : f.linear (s₁ - r₁) = 0 := by
          have heq := ih _ he₁U r₁ (hSA hr₁S) s₁ (hSA hs₁S) hrs₁ rfl
          have hfs := hf ⟨s₁, hs₁S⟩; have hfr := hf ⟨r₁, hr₁S⟩
          have hlin : f.linear (s₁ - r₁) = f s₁ - f r₁ := by
            rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub]
          linarith
        have hf2 : f.linear (s₂ - r₂) = 0 := by
          have heq := ih _ he₂U r₂ (hSA hr₂S) s₂ (hSA hs₂S) hrs₂ rfl
          have hfs := hf ⟨s₂, hs₂S⟩; have hfr := hf ⟨r₂, hr₂S⟩
          have hlin : f.linear (s₂ - r₂) = f s₂ - f r₂ := by
            rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub]
          linarith
        have hflin0 : f.linear = 0 := linearMap_eq_zero_of_two_nonparallel
          (sub_ne_zero.mpr hrs₁.symm) (sub_ne_zero.mpr hrs₂.symm) he12 f.linear hf1 hf2
        rcases mem_secantDirections_iff.mp hdS with ⟨r, hrS, s, hsS, hrs, rfl⟩
        have hsr0 : h ⟨s, hSA hsS⟩ = h ⟨r, hSA hrS⟩ := by
          rw [hf ⟨s, hsS⟩, hf ⟨r, hrS⟩, ← sub_eq_zero, ← vsub_eq_sub,
            ← AffineMap.linear_apply_vsub, hflin0, LinearMap.zero_apply]
        have hpar : Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm) =
            Projectivization.mk ℝ (s - r) (sub_ne_zero.mpr hrs.symm) := hdir
        rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at hpar
        rcases hpar with ⟨c, hc, hvec⟩
        have hdiff := (isAdmissibleHeight_iff_mem.mp hadm) p hp q hq r (hSA hrS) s (hSA hsS)
          hpq hrs c hc hvec
        rw [hsr0, sub_self, mul_zero] at hdiff
        linarith
  refine ⟨L.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (h ⟨p₁, hp₁⟩), fun x ↦ ?_⟩
  change z x = L x.1 + h ⟨p₁, hp₁⟩
  suffices hconst : z x - L x.1 = z ⟨p₁, hp₁⟩ - L p₁ by dsimp [h]; linarith
  by_cases hxp : x.1 = p₁
  · exact congrArg (fun a : A ↦ z a - L a.1) (Subtype.ext hxp)
  · have hmem : Projectivization.mk ℝ (x.1 - p₁) (sub_ne_zero.mpr hxp) ∈ secantDirections A :=
      mem_secantDirections_iff.mpr ⟨p₁, hp₁, x.1, x.2, Ne.symm hxp, rfl⟩
    rw [← hcl, mem_directionClosure_iff hL₀] at hmem
    rcases hmem with ⟨t, hdt⟩
    have hres := hzero_iter t _ hdt p₁ hp₁ x.1 x.2 (Ne.symm hxp) rfl
    dsimp [h] at hres
    exact hres

private theorem collinear_four_of_intersecting_parallel
    {p q r s : EuclideanSpace ℝ (Fin 2)} (hpar : AreParallelVec (q - p) (s - r))
    (hinter : ¬ (p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s)) :
    Collinear ℝ ({p, q, r, s} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases areParallelVec_iff.mp hpar with ⟨c, _, hvec⟩
  rw [collinear_iff_of_mem (by simp : r ∈ ({p, q, r, s} : Set (EuclideanSpace ℝ (Fin 2))))]
  refine ⟨s - r, fun z hz ↦ ?_⟩
  have hr : ∃ t : ℝ, r = t • (s - r) +ᵥ r := ⟨0, by simp⟩
  have hs : ∃ t : ℝ, s = t • (s - r) +ᵥ r := ⟨1, by simp⟩
  have h_of_p : (∃ t : ℝ, p = t • (s - r) +ᵥ r) →
      (∃ t : ℝ, p = t • (s - r) +ᵥ r) ∧ (∃ t : ℝ, q = t • (s - r) +ᵥ r) := fun ⟨t, ht⟩ ↦
    ⟨⟨t, ht⟩, ⟨t + c, by
      calc q = (q - p) + p := by abel
        _ = (t + c) • (s - r) +ᵥ r := by rw [hvec, ht, add_smul, vadd_eq_add, vadd_eq_add]; abel⟩⟩
  have h_of_q : (∃ t : ℝ, q = t • (s - r) +ᵥ r) →
      (∃ t : ℝ, p = t • (s - r) +ᵥ r) ∧ (∃ t : ℝ, q = t • (s - r) +ᵥ r) := fun ⟨t, ht⟩ ↦
    ⟨⟨t - c, by
      calc p = q - (q - p) := by abel
        _ = (t - c) • (s - r) +ᵥ r := by rw [hvec, ht, sub_smul, vadd_eq_add, vadd_eq_add]; abel⟩,
     ⟨t, ht⟩⟩
  have hpq : (∃ t : ℝ, p = t • (s - r) +ᵥ r) ∧ (∃ t : ℝ, q = t • (s - r) +ᵥ r) := by
    by_cases hpr : p = r; · exact h_of_p (hpr ▸ hr)
    by_cases hps : p = s; · exact h_of_p (hps ▸ hs)
    by_cases hqr : q = r; · exact h_of_q (hqr ▸ hr)
    have hqs : q = s := by push Not at hinter; exact hinter hpr hps hqr
    exact h_of_q (hqs ▸ hs)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with hzp | hzq | hzr | hzs
  · exact hzp ▸ hpq.1
  · exact hzq ▸ hpq.2
  · exact hzr ▸ hr
  · exact hzs ▸ hs

/-- Characterization of height-rigid non-collinear four-point planar sets: $S$ ($|S| = 4$,
non-collinear) is height-rigid iff it contains three collinear points or two disjoint parallel
secants. -/
theorem fourPoint_isHeightRigid_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : S.card = 4) (hcol : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsHeightRigid S ↔
      (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, ∃ s ∈ S,
        p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧
        p ≠ q ∧ r ≠ s ∧ AreParallelVec (q - p) (s - r)) := by
  classical
  constructor
  · intro hrig
    by_contra hnone
    rw [not_or] at hnone
    rcases hnone with ⟨hnocol, hnopar⟩
    have huniq : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, p ≠ q → r ≠ s →
        AreParallelVec (q - p) (s - r) → (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
      intro p hp q hq r hr s hs hpq hrs hpar
      by_cases hdisj : p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s
      · exact False.elim (hnopar ⟨p, hp, q, hq, r, hr, s, hs,
          hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2, hpq, hrs, hpar⟩)
      · have hcol_all := collinear_four_of_intersecting_parallel hpar hdisj
        have hsub3 : ∀ a b c : EuclideanSpace ℝ (Fin 2),
            a ∈ ({p, q, r, s} : Set _) → b ∈ ({p, q, r, s} : Set _) →
            c ∈ ({p, q, r, s} : Set _) → Collinear ℝ ({a, b, c} : Set _) := by
          intro a b c ha hb hc
          refine hcol_all.subset fun x hx ↦ ?_
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        by_cases hpr : p = r
        · subst hpr
          by_cases hqs : q = s
          · exact Or.inl ⟨rfl, hqs⟩
          · exact False.elim (hnocol ⟨p, hp, q, hq, s, hs, hpq, hrs, hqs,
              hsub3 p q s (by simp) (by simp) (by simp)⟩)
        · by_cases hps : p = s
          · subst hps
            by_cases hqr : q = r
            · exact Or.inr ⟨rfl, hqr⟩
            · exact False.elim (hnocol ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr,
                hsub3 p q r (by simp) (by simp) (by simp)⟩)
          · by_cases hqr : q = r
            · subst hqr
              exact False.elim (hnocol ⟨p, hp, q, hq, s, hs, hpq, hps, hrs,
                hsub3 p q s (by simp) (by simp) (by simp)⟩)
            · exact False.elim (hnocol ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr,
                hsub3 p q r (by simp) (by simp) (by simp)⟩)
    obtain ⟨a, ha, b, hb, c, hc, hcol3⟩ := exists_noncollinear_triple_of_not_collinear hcol
    obtain ⟨hab, hac, hbc⟩ := not_collinear_third_ne hcol3
    have hsub_abc : ({a, b, c} : Finset _) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard_sdiff : (S \ {a, b, c}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub_abc, hcard, card_three_of_ne hab hac hbc]
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hd_mem : d ∈ S \ {a, b, c} := hd_eq ▸ Finset.mem_singleton_self d
    have hdS : d ∈ S := (Finset.mem_sdiff.mp hd_mem).1
    have hd_not : d ∉ ({a, b, c} : Finset _) := (Finset.mem_sdiff.mp hd_mem).2
    let z : S → ℝ := fun x ↦ if x.1 = d then 1 else 0
    have hadm : IsAdmissibleHeight S z := by
      rw [isAdmissibleHeight_iff_mem]
      intro p hp q hq r hr s hs hpq hrs c₀ hc₀ hvec
      rcases huniq p hp q hq r hr s hs hpq hrs ⟨c₀, hc₀, hvec⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : (1 : ℝ) • (q - p) = c₀ • (q - p) := by rw [one_smul]; exact hvec
        have hc1 : c₀ = 1 := (smul_left_injective ℝ (sub_ne_zero.mpr hpq.symm) h1).symm
        rw [hc1, one_mul]
      · have h1 : (-1 : ℝ) • (p - q) = c₀ • (p - q) := by
          rw [neg_one_smul, neg_sub]; exact hvec
        have hc1 : c₀ = -1 := (smul_left_injective ℝ (sub_ne_zero.mpr hpq) h1).symm
        rw [hc1]; ring
    obtain ⟨f, hf⟩ := (isHeightRigid_iff.mp hrig) z hadm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
    have hf_not_d : ∀ {x : EuclideanSpace ℝ (Fin 2)} (hxS : x ∈ S), x ≠ d → f x = 0 := by
      intro x hxS hxd
      have h1 := hf ⟨x, hxS⟩; dsimp [z] at h1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxd)] at h1; exact h1.symm
    have hfa : f a = 0 := hf_not_d ha (Ne.symm hd_not.1)
    have hfb : f b = 0 := hf_not_d hb (Ne.symm hd_not.2.1)
    have hfc : f c = 0 := hf_not_d hc (Ne.symm hd_not.2.2)
    have hfd : f d = 1 := by
      have h1 := hf ⟨d, hdS⟩; dsimp [z] at h1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h1; exact h1.symm
    have hlin0 : f.linear = 0 := by
      refine linearMap_eq_zero_of_two_nonparallel (sub_ne_zero.mpr hab.symm)
        (sub_ne_zero.mpr hac.symm) ?_ f.linear ?_ ?_
      · intro h
        rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at h
        rcases h with ⟨r, _, hr⟩
        apply hcol3
        rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set _))]
        refine ⟨c - a, fun p hp ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨r, by rw [vadd_eq_add, ← hr]; abel⟩
        · exact ⟨1, by simp⟩
      · rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub]; linarith
      · rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub]; linarith
    have hfda : f d = f a := by
      rw [← sub_eq_zero, ← vsub_eq_sub, ← AffineMap.linear_apply_vsub, hlin0, LinearMap.zero_apply]
    linarith
  · rintro (⟨p, hp, q, hq, r, hr, hpq, hpr, hqr, hcol3⟩ |
      ⟨p, hp, q, hq, r, hr, s, hs, hpr, hps, hqr, hqs, hpq, hrs, hpar⟩)
    · obtain ⟨a, ha, b, hb, c, hc, hcol_abc⟩ := exists_noncollinear_triple_of_not_collinear hcol
      have hnot_sub : ¬ (({p, q, r} : Finset _) ⊆ ({a, b, c} : Finset _)) := by
        intro hsub
        apply hcol_abc
        have heq_set : ({p, q, r} : Finset _) = {a, b, c} :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [card_three_of_ne hpq hpr hqr]; exact Finset.card_le_three)
        have hset : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) = ({p, q, r} : Set _) := by
          have hcoe := congrArg (fun t : Finset (EuclideanSpace ℝ (Fin 2)) ↦
            (t : Set (EuclideanSpace ℝ (Fin 2)))) heq_set.symm
          simpa only [Finset.coe_insert, Finset.coe_singleton] using hcoe
        rw [hset]; exact hcol3
      obtain ⟨w, hw_pqr, hw_not_abc⟩ := Finset.not_subset.mp hnot_sub
      have hwS : w ∈ S := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_pqr
        rcases hw_pqr with rfl | rfl | rfl <;> assumption
      obtain ⟨hab, hac, hbc⟩ := not_collinear_third_ne hcol_abc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not_abc
      have hS_eq : S = {a, b, c, w} := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · rw [hcard, card_four_of_ne hab hac (Ne.symm hw_not_abc.1) hbc
            (Ne.symm hw_not_abc.2.1) (Ne.symm hw_not_abc.2.2)]
      rw [isHeightRigid_iff]
      intro z hz
      obtain ⟨f, hfa, hfb, hfc⟩ := exists_affineMap_eq_on_noncollinear_triple hcol_abc
        (z ⟨a, ha⟩) (z ⟨b, hb⟩) (z ⟨c, hc⟩)
      let h : S → ℝ := fun x ↦ z x - f x.1
      have hadm : IsAdmissibleHeight S h := isAdmissibleHeight_sub_affine hz f
      have hcard_erase : (({p, q, r} : Finset _).erase w).card = 2 := by
        rw [Finset.card_erase_of_mem hw_pqr, card_three_of_ne hpq hpr hqr]
      obtain ⟨u, hu_er, v, hv_er, huv⟩ := Finset.one_lt_card.mp (by omega : 1 <
        (({p, q, r} : Finset _).erase w).card)
      have huw : u ≠ w := (Finset.mem_erase.mp hu_er).1
      have hvw : v ≠ w := (Finset.mem_erase.mp hv_er).1
      have hu_pqr : u ∈ ({p, q, r} : Finset _) := (Finset.mem_erase.mp hu_er).2
      have hv_pqr : v ∈ ({p, q, r} : Finset _) := (Finset.mem_erase.mp hv_er).2
      have huS : u ∈ S := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_pqr
        rcases hu_pqr with rfl | rfl | rfl <;> assumption
      have hvS : v ∈ S := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_pqr
        rcases hv_pqr with rfl | rfl | rfl <;> assumption
      have h_ne_w : ∀ {y : EuclideanSpace ℝ (Fin 2)} (hyS : y ∈ S), y ≠ w → h ⟨y, hyS⟩ = 0 := by
        intro y hyS hyw
        have hyS' := hyS; rw [hS_eq] at hyS'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyS'
        rcases hyS' with rfl | rfl | rfl | rfl
        · exact sub_eq_zero.mpr hfa.symm
        · exact sub_eq_zero.mpr hfb.symm
        · exact sub_eq_zero.mpr hfc.symm
        · exact False.elim (hyw rfl)
      have hu0 : h ⟨u, huS⟩ = 0 := h_ne_w huS huw
      have hv0 : h ⟨v, hvS⟩ = 0 := h_ne_w hvS hvw
      have hcol_uvw : Collinear ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) := by
        refine hcol3.subset fun x hx ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> simpa using ‹_ ∈ ({p, q, r} : Finset _)›
      rw [collinear_iff_of_mem (by simp : u ∈ ({u, v, w} : Set _))] at hcol_uvw
      rcases hcol_uvw with ⟨dir, hdir⟩
      obtain ⟨t₁, ht₁⟩ := hdir v (by simp)
      obtain ⟨t₂, ht₂⟩ := hdir w (by simp)
      have ht₁_ne : t₁ ≠ 0 := by rintro rfl; apply huv; simpa using ht₁.symm
      have ht₂_ne : t₂ ≠ 0 := by rintro rfl; apply huw; simpa using ht₂.symm
      have hvec : w - u = (t₂ / t₁) • (v - u) := by
        have hvu : v - u = t₁ • dir := by rw [ht₁, vadd_eq_add, add_sub_cancel_right]
        rw [ht₂, vadd_eq_add, add_sub_cancel_right, hvu, smul_smul, div_mul_cancel₀ _ ht₁_ne]
      have hdiff := (isAdmissibleHeight_iff_mem.mp hadm) u huS w hwS u huS v hvS
        huw huv (t₂ / t₁) (div_ne_zero ht₂_ne ht₁_ne) hvec
      rw [hu0, hv0, sub_self, mul_zero] at hdiff
      have hw0 : h ⟨w, hwS⟩ = 0 := by linarith
      refine ⟨f, fun ⟨x, hx⟩ ↦ ?_⟩
      rw [hS_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hfa.symm
      · exact hfb.symm
      · exact hfc.symm
      · exact sub_eq_zero.mp hw0
    · have hS_eq : S = {p, q, r, s} := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · rw [hcard, card_four_of_ne hpq hpr hps hqr hqs hrs]
      have hcol_pqr : ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro hcol3
        apply hcol
        have hSset : (S : Set (EuclideanSpace ℝ (Fin 2))) = {p, q, r, s} := by rw [hS_eq]; simp
        rw [hSset]
        rcases areParallelVec_iff.mp hpar with ⟨c, hc, hvec⟩
        rw [collinear_iff_of_mem (by simp : p ∈ ({p, q, r} : Set _))] at hcol3
        rcases hcol3 with ⟨v, hv⟩
        obtain ⟨t₁, ht₁⟩ := hv q (by simp)
        obtain ⟨t₂, ht₂⟩ := hv r (by simp)
        rw [collinear_iff_of_mem (by simp : p ∈ ({p, q, r, s} : Set _))]
        refine ⟨v, fun x hx ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | hxs
        · exact ⟨0, by simp⟩
        · exact ⟨t₁, ht₁⟩
        · exact ⟨t₂, ht₂⟩
        · rw [hxs]
          refine ⟨t₂ + c⁻¹ * t₁, ?_⟩
          have hqp : q - p = t₁ • v := by rw [ht₁, vadd_eq_add, add_sub_cancel_right]
          have hsr : s - r = c⁻¹ • (q - p) := by
            rw [hvec, smul_smul, inv_mul_cancel₀ hc, one_smul]
          calc s = (s - r) + r := by abel
            _ = (c⁻¹ * t₁) • v + (t₂ • v + p) := by rw [hsr, hqp, smul_smul, ht₂, vadd_eq_add]
            _ = (t₂ + c⁻¹ * t₁) • v +ᵥ p := by rw [add_smul, vadd_eq_add]; abel
      rw [isHeightRigid_iff]
      intro z hz
      obtain ⟨f, hfp, hfq, hfr⟩ := exists_affineMap_eq_on_noncollinear_triple hcol_pqr
        (z ⟨p, hp⟩) (z ⟨q, hq⟩) (z ⟨r, hr⟩)
      let h : S → ℝ := fun x ↦ z x - f x.1
      have hadm : IsAdmissibleHeight S h := isAdmissibleHeight_sub_affine hz f
      rcases areParallelVec_iff.mp hpar with ⟨c, hc, hvec⟩
      have hvec' : s - r = c⁻¹ • (q - p) := by
        rw [hvec, smul_smul, inv_mul_cancel₀ hc, one_smul]
      have hdiff := (isAdmissibleHeight_iff_mem.mp hadm) r hr s hs p hp q hq hrs hpq
        c⁻¹ (inv_ne_zero hc) hvec'
      have h0 : ∀ {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ S), f y = z ⟨y, hy⟩ → h ⟨y, hy⟩ = 0 :=
        fun _ hfy ↦ sub_eq_zero.mpr hfy.symm
      rw [h0 hp hfp, h0 hq hfq, sub_self, mul_zero] at hdiff
      have hs0 : h ⟨s, hs⟩ = 0 := by linarith
      refine ⟨f, fun ⟨x, hx⟩ ↦ ?_⟩
      rw [hS_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | hxs
      · exact hfp.symm
      · exact hfq.symm
      · exact hfr.symm
      · rw [(Subtype.ext hxs : (⟨x, hx⟩ : S) = ⟨s, hs⟩)]; exact sub_eq_zero.mp hs0
end DirectionContagion
end Papers.arxiv_2610_38864
