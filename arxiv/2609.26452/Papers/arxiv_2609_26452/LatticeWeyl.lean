module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suyoung Choi, Tao Gong, "On Sections of
   Quotient maps by Isometries", arXiv:2609.26452, https://arxiv.org/abs/2609.26452. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26452.Defs

import PaperLib.Geometry.Building.Euclidean
import PaperLib.Geometry.Riemannian.ReflectionChamber
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import Mathlib.Topology.Sequences
import Papers.arxiv_2609_26452.EuclideanAction

/-!
# Lattice Actions and Weyl Groups (Corollary 9)

Formalization of Corollary 9 of Suyoung Choi and Tao Gong,
*On Sections of Quotient maps by Isometries* (`arXiv:2609.26452`), characterizing finite Weyl groups
on `ℤⁿ` via discrete strict fundamental domains `D ∩ ℤⁿ` cut out by rational polyhedral cones.

## Main declarations

* `Papers.arxiv_2609_26452.instMulActionLinearIsometryEquiv`
* `Papers.arxiv_2609_26452.intLatticeSet`
* `Papers.arxiv_2609_26452.intLattice`
* `Papers.arxiv_2609_26452.ratLatticeSet`
* `Papers.arxiv_2609_26452.ratLattice`
* `Papers.arxiv_2609_26452.dense_rat_inter_of_isRationalPolyhedralCone`
* `Papers.arxiv_2609_26452.isWeylGroupOnLattice_of_exists_discreteStrictFundamentalDomain`
* `Papers.arxiv_2609_26452.exists_discreteStrictFundamentalDomain_of_isWeylGroupOnLattice`
* `Papers.arxiv_2609_26452.isWeylGroupOnLattice_iff_exists_discreteStrictFundamentalDomain`

## Source correspondence

* `main.tex`,  and
   (Corollary 9, lines 249–276).

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Metric Module Set Topology
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2609_26452

/-! ### 1. Scoped Linear Isometric Action and Invariant Lattice Subactions -/

section LatticeActions

/-- Canonical scalar action of `V ≃ₗᵢ[ℝ] V` on `V` by evaluation `e • x = e x`. Scoped to
`Papers.arxiv_2609_26452`. -/
scoped instance instMulActionLinearIsometryEquiv
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] :
    MulAction (V ≃ₗᵢ[ℝ] V) V where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Evaluation formula for the scoped action of `V ≃ₗᵢ[ℝ] V` on `V`. -/
@[simp] theorem linearIsometryEquiv_smul_apply
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (e : V ≃ₗᵢ[ℝ] V) (x : V) :
    e • x = e x := rfl

/-- Evaluation formula for the action of a subgroup `G ≤ (V ≃ₗᵢ[ℝ] V)` on `V`. -/
@[simp] theorem subgroup_linearIsometryEquiv_smul_apply
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (g : G) (x : V) :
    g • x = g.1 x := rfl

/-- The standard integer lattice `ℤⁿ ⊆ EuclideanSpace ℝ (Fin n)`. -/
@[expose] def intLatticeSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, ∃ z : ℤ, x.ofLp i = z}

/-- Definitional formula for `intLatticeSet`. -/
theorem intLatticeSet_def (n : ℕ) :
    intLatticeSet n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ∃ z : ℤ, x.ofLp i = z} := rfl

/-- Membership characterization for `intLatticeSet`. -/
@[simp] theorem mem_intLatticeSet_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ intLatticeSet n ↔ ∀ i : Fin n, ∃ z : ℤ, x.ofLp i = z := Iff.rfl

/-- The standard rational lattice `ℚⁿ ⊆ EuclideanSpace ℝ (Fin n)`. -/
@[expose] def ratLatticeSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, ∃ q : ℚ, x.ofLp i = q}

/-- Definitional formula for `ratLatticeSet`. -/
theorem ratLatticeSet_def (n : ℕ) :
    ratLatticeSet n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ∃ q : ℚ, x.ofLp i = q} := rfl

/-- Membership characterization for `ratLatticeSet`. -/
@[simp] theorem mem_ratLatticeSet_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ratLatticeSet n ↔ ∀ i : Fin n, ∃ q : ℚ, x.ofLp i = q := Iff.rfl

private lemma single_one_mem_intLatticeSet {n : ℕ} (k : Fin n) :
    (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ∈ intLatticeSet n := by
  classical
  exact fun i ↦ if hik : i = k then ⟨1, by simp [hik]⟩ else ⟨0, by simp [hik]⟩

private lemma neg_mem_intLatticeSet {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ intLatticeSet n) : -x ∈ intLatticeSet n :=
  fun i ↦ let ⟨z, hz⟩ := hx i; ⟨-z, by simp [hz]⟩

private lemma sub_mem_intLatticeSet {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ intLatticeSet n) (hy : y ∈ intLatticeSet n) : x - y ∈ intLatticeSet n :=
  fun i ↦ let ⟨z₁, hz₁⟩ := hx i; let ⟨z₂, hz₂⟩ := hy i; ⟨z₁ - z₂, by simp [hz₁, hz₂]⟩

private lemma exists_nat_pos_smul_mem_intLatticeSet {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ratLatticeSet n) : ∃ d : ℕ, 0 < d ∧ (d : ℝ) • x ∈ intLatticeSet n := by
  classical
  let q : Fin n → ℚ := fun i ↦ (hx i).choose
  let d : ℕ := ∏ i : Fin n, (q i).den
  refine ⟨d, Finset.prod_pos fun i _ ↦ (q i).pos, fun i ↦ ?_⟩
  let k : ℕ := ∏ j ∈ Finset.univ.erase i, (q j).den
  have hmul : d = k * (q i).den :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (q j).den) (Finset.mem_univ i)).symm.trans
      (mul_comm _ _)
  have hrat : (d : ℚ) * q i = (((k : ℤ) * (q i).num : ℤ) : ℚ) := by
    rw [show (d : ℚ) = (k : ℚ) * ((q i).den : ℚ) by exact_mod_cast hmul,
      mul_assoc, Rat.den_mul_eq_num]; push_cast; ring
  refine ⟨(k : ℤ) * (q i).num, ?_⟩
  rw [PiLp.smul_apply, smul_eq_mul, (hx i).choose_spec]; exact_mod_cast hrat

private lemma inv_nat_smul_mem_ratLatticeSet {n d : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ intLatticeSet n) : (d : ℝ)⁻¹ • y ∈ ratLatticeSet n := fun i ↦ by
  obtain ⟨z, hz⟩ := hy i; refine ⟨(z : ℚ) / (d : ℚ), ?_⟩
  rw [PiLp.smul_apply, smul_eq_mul, hz]; push_cast; ring

/-- The rational lattice `ℚⁿ` is preserved under any subgroup `G ≤ O(ℝⁿ)` preserving `ℤⁿ`. -/
theorem ratLatticeSet_smul_mem {n : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hlat : ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ intLatticeSet n → g • x ∈ intLatticeSet n)
    (g : G) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ratLatticeSet n) :
    g • x ∈ ratLatticeSet n := by
  obtain ⟨d, hd_pos, hdx⟩ := exists_nat_pos_smul_mem_intLatticeSet hx
  have hgdx : (d : ℝ) • (g • x) ∈ intLatticeSet n :=
    ((map_smul g.1 (d : ℝ) x).symm : (d : ℝ) • (g • x) = g • ((d : ℝ) • x)) ▸ hlat g _ hdx
  have hinv := inv_nat_smul_mem_ratLatticeSet (d := d) hgdx
  rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hd_pos.ne'), one_smul] at hinv

section
variable (n : ℕ) (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
  (hlat : ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)),
    x ∈ intLatticeSet n → g • x ∈ intLatticeSet n)

/-- The integer lattice `ℤⁿ` as a `G`-invariant `SubMulAction` of `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def intLattice : SubMulAction G (EuclideanSpace ℝ (Fin n)) where
  carrier := intLatticeSet n
  smul_mem' g _ hx := hlat g _ hx

/-- Carrier coercion for `intLattice`. -/
@[simp] theorem coe_intLattice :
    (intLattice n G hlat : Set (EuclideanSpace ℝ (Fin n))) = intLatticeSet n := rfl

/-- Membership characterization for `intLattice`. -/
@[simp] theorem mem_intLattice_iff (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ intLattice n G hlat ↔ x ∈ intLatticeSet n := Iff.rfl

/-- The rational lattice `ℚⁿ` as a `G`-invariant `SubMulAction` of `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def ratLattice : SubMulAction G (EuclideanSpace ℝ (Fin n)) where
  carrier := ratLatticeSet n
  smul_mem' g _ hx := ratLatticeSet_smul_mem G hlat g hx

/-- Carrier coercion for `ratLattice`. -/
@[simp] theorem coe_ratLattice :
    (ratLattice n G hlat : Set (EuclideanSpace ℝ (Fin n))) = ratLatticeSet n := rfl

/-- Membership characterization for `ratLattice`. -/
@[simp] theorem mem_ratLattice_iff (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ratLattice n G hlat ↔ x ∈ ratLatticeSet n := Iff.rfl

end

end LatticeActions

/-! ### 2. Rational Polyhedral Cones and Density of Rational Points -/

section ConeDensity

private lemma isClosed_of_isRationalPolyhedralCone {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsRationalPolyhedralCone n D) : IsClosed D := by
  obtain ⟨m, A, rfl⟩ := (isRationalPolyhedralCone_iff n D).1 hD
  let v : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
    (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ (A i j : ℝ)
  have hset : {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ ∑ j, (A i j : ℝ) * x.ofLp j} =
      ⋂ i : Fin m, (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v i, x⟫) ⁻¹' Set.Ici 0 := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]
    exact forall_congr' fun i ↦ by rw [show ∑ j, (A i j : ℝ) * x.ofLp j = ⟪v i, x⟫ from by
      simp [PiLp.inner_apply, v, mul_comm]]
  exact hset ▸ isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_const.inner continuous_id)

private lemma isRationalPolyhedralCone_univ (n : ℕ) :
    IsRationalPolyhedralCone n (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  (isRationalPolyhedralCone_iff n _).2 ⟨0, Fin.elim0, by ext x; simp⟩

private lemma isRationalPolyhedralCone_smul_mem {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsRationalPolyhedralCone n D)
    {c : ℝ} (hc : 0 ≤ c) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) : c • x ∈ D := by
  obtain ⟨m, A, rfl⟩ := (isRationalPolyhedralCone_iff n D).1 hD; intro i
  simpa [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] using mul_nonneg hc (hx i)

private lemma isRationalPolyhedralCone_inter {n : ℕ}
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hD₁ : IsRationalPolyhedralCone n D₁) (hD₂ : IsRationalPolyhedralCone n D₂) :
    IsRationalPolyhedralCone n (D₁ ∩ D₂) := by
  obtain ⟨m₁, A₁, rfl⟩ := (isRationalPolyhedralCone_iff n D₁).1 hD₁
  obtain ⟨m₂, A₂, rfl⟩ := (isRationalPolyhedralCone_iff n D₂).1 hD₂
  refine (isRationalPolyhedralCone_iff n _).2 ⟨m₁ + m₂, Fin.addCases A₁ A₂, ?_⟩
  ext x; simp [Fin.forall_fin_add]

private lemma isRationalPolyhedralCone_preimage_smul {n : ℕ}
    {G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
    (hlat : ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ intLatticeSet n → g • x ∈ intLatticeSet n)
    (g : G) {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsRationalPolyhedralCone n D) :
    IsRationalPolyhedralCone n {x : EuclideanSpace ℝ (Fin n) | g • x ∈ D} := by
  obtain ⟨m, A, rfl⟩ := (isRationalPolyhedralCone_iff n D).1 hD
  let M : Fin n → Fin n → ℤ := fun j k ↦
    (hlat g (EuclideanSpace.single k 1) (single_one_mem_intLatticeSet k) j).choose
  have hM : ∀ j k : Fin n, (g.1 (EuclideanSpace.single k (1 : ℝ))).ofLp j = (M j k : ℝ) :=
    fun j k ↦ (hlat g (EuclideanSpace.single k 1) (single_one_mem_intLatticeSet k) j).choose_spec
  let A' : Fin m → Fin n → ℚ := fun i k ↦ ∑ j : Fin n, A i j * (M j k : ℚ)
  refine (isRationalPolyhedralCone_iff n _).2 ⟨m, A', ?_⟩
  ext x; simp only [Set.mem_ofPred_eq, subgroup_linearIsometryEquiv_smul_apply]
  have hx_eq : x = ∑ k : Fin n, x.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' x).symm
  have hgx : ∀ j : Fin n, (g.1 x).ofLp j = ∑ k : Fin n, x.ofLp k * (M j k : ℝ) := fun j ↦ by
    change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ) (g.1 x)) j = _; conv_lhs => rw [hx_eq, map_sum]
    simp [map_smul, Finset.sum_apply, smul_eq_mul, ← hM j]
  refine forall_congr' fun i ↦ iff_of_eq (congrArg (0 ≤ ·) ?_)
  simp_rw [hgx, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [A', Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private def ratMatLinear {m n : ℕ} (B : Fin m → Fin n → ℚ) : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun v i := ∑ j : Fin n, B i j * v j
  map_add' _ _ := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; simp [Finset.mul_sum, mul_left_comm]

private def realMatLinear {m n : ℕ} (B : Fin m → Fin n → ℚ) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun v i := ∑ j : Fin n, (B i j : ℝ) * v j
  map_add' _ _ := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; simp [Finset.mul_sum, mul_left_comm]

private lemma linearIndependent_rat_cast_real {ι : Type*} {n : ℕ}
    {v : ι → Fin n → ℚ} (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun (a : ι) (j : Fin n) ↦ (v a j : ℝ)) := by
  classical
  rw [linearIndependent_iff'] at hv ⊢; intro s g hg a ha
  let M : Submodule ℚ ℝ := Submodule.span ℚ (s.image g : Set ℝ)
  have _ : Module.Finite ℚ M := Module.Finite.span_of_finite _ (s.image g).finite_toSet
  let b := Module.finBasis ℚ M
  let q : ι → Fin (Module.finrank ℚ M) → ℚ := fun i l ↦
    if hi : i ∈ s then b.repr ⟨g i, Submodule.subset_span (Finset.mem_image_of_mem g hi)⟩ l
    else 0
  have hg_repr : ∀ i ∈ s, g i = ∑ l, (q i l : ℝ) * (b l : ℝ) := fun i hi ↦ by
    have hval := (congrArg Subtype.val
      (b.sum_repr ⟨g i, Submodule.subset_span (Finset.mem_image_of_mem g hi)⟩)).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] at hval
    have hq_eq : ∀ l, q i l = b.repr ⟨g i, Submodule.subset_span
        (Finset.mem_image_of_mem g hi)⟩ l := fun l ↦ dite_eq_left hi
    simpa only [hq_eq] using hval
  have hcoeff_zero : ∀ l, ∑ i ∈ s, q i l • v i = 0 := fun l ↦ by
    ext j
    have hcoord : (∑ l', ((∑ i ∈ s, q i l' * v i j : ℚ) • (b l' : ℝ))) = 0 := by
      have hgj := congrFun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgj
      calc ∑ l', ((∑ i ∈ s, q i l' * v i j : ℚ) • (b l' : ℝ))
          = ∑ l', ∑ i ∈ s, (q i l' : ℝ) * (v i j : ℝ) * (b l' : ℝ) :=
            Finset.sum_congr rfl fun l' _ ↦ by rw [Rat.smul_def]; push_cast; rw [Finset.sum_mul]
        _ = ∑ i ∈ s, (∑ l', (q i l' : ℝ) * (b l' : ℝ)) * (v i j : ℝ) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l' _ ↦ by ring
        _ = ∑ i ∈ s, g i * (v i j : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [← hg_repr i hi]
        _ = 0 := hgj
    have hb_ind := b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    simpa [Finset.sum_apply, smul_eq_mul] using
      (linearIndependent_iff'.1 hb_ind) Finset.univ _ hcoord l (Finset.mem_univ l)
  rw [hg_repr a ha]; simp [fun l ↦ hv s (fun i ↦ q i l) (hcoeff_zero l) a ha]

private lemma ker_rat_spans_ker_real {m n : ℕ} (B : Fin m → Fin n → ℚ) :
    let b_ker := Module.finBasis ℚ (LinearMap.ker (ratMatLinear B))
    ∀ w : Fin n → ℝ, w ∈ LinearMap.ker (realMatLinear B) →
      ∃ c : Fin (Module.finrank ℚ (LinearMap.ker (ratMatLinear B))) → ℝ,
        w = ∑ a, c a • (fun j : Fin n ↦ ((b_ker a).1 j : ℝ)) := by
  intro b_ker w hw_ker
  let L_rat := ratMatLinear B; let L_real := realMatLinear B
  let k := Module.finrank ℚ (LinearMap.ker L_rat); let r := Module.finrank ℚ (LinearMap.range L_rat)
  let w_ker : Fin k → LinearMap.ker L_real := fun a ↦ ⟨fun j ↦ ((b_ker a).1 j : ℝ), by
    rw [LinearMap.mem_ker]; ext i
    have hq : (∑ j : Fin n, B i j * (b_ker a).1 j : ℚ) = 0 :=
      congrFun (LinearMap.mem_ker.1 (b_ker a).2) i
    simpa [L_real, realMatLinear] using (by exact_mod_cast hq :
      (∑ j : Fin n, (B i j : ℝ) * ((b_ker a).1 j : ℝ)) = 0)⟩
  have hw_ker_ind : LinearIndependent ℝ w_ker :=
    (linearIndependent_rat_cast_real (b_ker.linearIndependent.map' (LinearMap.ker L_rat).subtype
      (Submodule.ker_subtype _))).of_comp (LinearMap.ker L_real).subtype
  let b_rng := Module.finBasis ℚ (LinearMap.range L_rat)
  let y_rng : Fin r → LinearMap.range L_real := fun a ↦ ⟨fun i ↦ ((b_rng a).1 i : ℝ), by
    obtain ⟨u, hu⟩ := LinearMap.mem_range.1 (b_rng a).2; refine ⟨fun j ↦ (u j : ℝ), ?_⟩; ext i
    have hq : (∑ j : Fin n, B i j * u j : ℚ) = (b_rng a).1 i := congrFun hu i
    simpa [L_real, realMatLinear] using (by exact_mod_cast hq :
      (∑ j : Fin n, (B i j : ℝ) * (u j : ℝ)) = ((b_rng a).1 i : ℝ))⟩
  have hy_rng_ind : LinearIndependent ℝ y_rng :=
    (linearIndependent_rat_cast_real (b_rng.linearIndependent.map' (LinearMap.range L_rat).subtype
      (Submodule.ker_subtype _))).of_comp (LinearMap.range L_real).subtype
  have hr_le : r ≤ Module.finrank ℝ (LinearMap.range L_real) := by
    simpa [r] using hy_rng_ind.fintype_card_le_finrank
  have hk_le : k ≤ Module.finrank ℝ (LinearMap.ker L_real) := by
    simpa [k] using hw_ker_ind.fintype_card_le_finrank
  have hrk_rat : r + k = n := by simpa [r, k] using LinearMap.finrank_range_add_finrank_ker L_rat
  have hrk_real :
      Module.finrank ℝ (LinearMap.range L_real) + Module.finrank ℝ (LinearMap.ker L_real) = n := by
    simpa using LinearMap.finrank_range_add_finrank_ker L_real
  have hmem_span : (⟨w, hw_ker⟩ : LinearMap.ker L_real) ∈ Submodule.span ℝ (Set.range w_ker) := by
    rw [hw_ker_ind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin]; omega)]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span; obtain ⟨c, hc⟩ := hmem_span
  have hval := (congrArg Subtype.val hc).symm
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hval; exact ⟨c, hval⟩

/-- **Rational density in rational polyhedral cones.** For every rational polyhedral cone
`D ⊆ EuclideanSpace ℝ (Fin n)`, the rational points `D ∩ ratLatticeSet n` are dense in `D`. -/
theorem dense_rat_inter_of_isRationalPolyhedralCone {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsRationalPolyhedralCone n D) :
    D ⊆ closure (D ∩ ratLatticeSet n) := by
  classical
  obtain ⟨m, A, rfl⟩ := (isRationalPolyhedralCone_iff n D).1 hD
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
  let m_val : Fin m → ℝ := fun i ↦ ∑ j : Fin n, (A i j : ℝ) * x.ofLp j
  let I_eq := Finset.univ.filter fun i ↦ m_val i = 0
  let I_gt := Finset.univ.filter fun i ↦ 0 < m_val i
  have hI_split : ∀ i : Fin m, i ∈ I_eq ∨ i ∈ I_gt := fun i ↦
    (lt_or_eq_of_le (hx i)).elim (fun h ↦ Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩))
      (fun h ↦ Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ i, h.symm⟩))
  let B : Fin m → Fin n → ℚ := fun i j ↦ if i ∈ I_eq then A i j else 0
  have hx_ker : x.ofLp ∈ LinearMap.ker (realMatLinear B) := by
    rw [LinearMap.mem_ker]; ext i; by_cases hi : i ∈ I_eq
    · simpa [realMatLinear, B, hi, m_val] using (Finset.mem_filter.1 hi).2
    · simp [realMatLinear, B, hi]
  let b_ker := Module.finBasis ℚ (LinearMap.ker (ratMatLinear B))
  obtain ⟨c, hc⟩ := ker_rat_spans_ker_real B x.ofLp hx_ker
  let ev := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let w_E : Fin (Module.finrank ℚ (LinearMap.ker (ratMatLinear B))) →
      EuclideanSpace ℝ (Fin n) := fun a ↦ ev.symm (fun j ↦ ((b_ker a).1 j : ℝ))
  let M_norm : Fin m → ℝ := fun i ↦ ∑ j : Fin n, |(A i j : ℝ)|
  let S_bounds : Finset ℝ := insert ε (I_gt.image fun i ↦ m_val i / (M_norm i + 1))
  let δ : ℝ := S_bounds.min' (Finset.insert_nonempty ε _)
  have hM_nonneg : ∀ i, 0 ≤ M_norm i := fun i ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hδ_pos : 0 < δ := (Finset.lt_min'_iff S_bounds _).2 fun r hr ↦ by
    rcases Finset.mem_insert.1 hr with rfl | hr_img
    · exact hε
    · obtain ⟨i, hi_gt, rfl⟩ := Finset.mem_image.1 hr_img
      exact div_pos (Finset.mem_filter.1 hi_gt).2 (by linarith [hM_nonneg i])
  have hδ_le_ε : δ ≤ ε := Finset.min'_le S_bounds ε (Finset.mem_insert_self ε _)
  have hδ_gt : ∀ i ∈ I_gt, M_norm i * δ ≤ m_val i := fun i hi_gt ↦ by
    have hle : δ ≤ m_val i / (M_norm i + 1) :=
      Finset.min'_le S_bounds _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi_gt))
    have hden : 0 < M_norm i + 1 := by linarith [hM_nonneg i]
    calc M_norm i * δ ≤ M_norm i * (m_val i / (M_norm i + 1)) :=
          mul_le_mul_of_nonneg_left hle (hM_nonneg i)
      _ ≤ (M_norm i + 1) * (m_val i / (M_norm i + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (hx i) hden.le)
      _ = m_val i := mul_div_cancel₀ _ hden.ne'
  let W_tot : ℝ := (∑ a, (‖w_E a‖ + 1)) + 1
  have hW_pos : 0 < W_tot := by dsimp [W_tot]; positivity
  let η : ℝ := δ / W_tot; have hη_pos : 0 < η := div_pos hδ_pos hW_pos
  have hex_q : ∀ a, ∃ q : ℚ, c a - η < (q : ℝ) ∧ (q : ℝ) < c a + η :=
    fun a ↦ exists_rat_btwn (by linarith)
  let q := fun a ↦ (hex_q a).choose
  have hq_diff : ∀ a, |(q a : ℝ) - c a| < η := fun a ↦
    abs_sub_lt_iff.2 ⟨by linarith [(hex_q a).choose_spec.2], by linarith [(hex_q a).choose_spec.1]⟩
  let y : EuclideanSpace ℝ (Fin n) := ∑ a, (q a : ℝ) • w_E a
  have hy_rat : y ∈ ratLatticeSet n := fun j ↦ ⟨∑ a, q a * (b_ker a).1 j, by
    change (ev y) j = _; dsimp [y]; rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w_E,
      LinearEquiv.apply_symm_apply]; push_cast; rfl⟩
  have hx_sum : x = ∑ a, c a • w_E a := by
    ext j; change (ev x) j = (ev (∑ a, c a • w_E a)) j; rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, w_E,
      LinearEquiv.apply_symm_apply]
    have hj := congrFun hc j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    exact hj
  have hyx_dist : dist x y < δ := by
    rw [dist_comm, dist_eq_norm, show y - x = ∑ a, ((q a : ℝ) - c a) • w_E a from by
      dsimp [y]; rw [hx_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ (sub_smul _ _ _).symm]
    refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum (g := fun a ↦ η * (‖w_E a‖ + 1))
      fun a _ ↦ ?_).trans_lt ?_)
    · rw [norm_smul, Real.norm_eq_abs]; nlinarith [hη_pos, (hq_diff a).le, norm_nonneg (w_E a)]
    · rw [← Finset.mul_sum]; exact (mul_lt_mul_of_pos_left
        (by dsimp [W_tot]; linarith) hη_pos).trans_eq (div_mul_cancel₀ _ hW_pos.ne')
  refine ⟨y, ⟨fun i ↦ ?_, hy_rat⟩, hyx_dist.trans_le hδ_le_ε⟩
  rcases hI_split i with hi_eq | hi_gt
  · have hy_ker : ∀ a, (∑ j : Fin n, (A i j : ℝ) * (w_E a).ofLp j) = 0 := fun a ↦ by
      have hq0 : (∑ j : Fin n, A i j * (b_ker a).1 j : ℚ) = 0 := by
        simpa [ratMatLinear, B, hi_eq] using congrFun (LinearMap.mem_ker.1 (b_ker a).2) i
      simpa [w_E, ev] using (by exact_mod_cast hq0 :
        (∑ j : Fin n, (A i j : ℝ) * ((b_ker a).1 j : ℝ)) = 0)
    have hy_eval : ∀ j, y.ofLp j = ∑ a, (q a : ℝ) * (w_E a).ofLp j := fun j ↦ by
      change (ev y) j = _; dsimp [y]; rw [map_sum]
      simp [map_smul, Finset.sum_apply, smul_eq_mul]; rfl
    rw [show (∑ j : Fin n, (A i j : ℝ) * y.ofLp j) = 0 from by
      simp_rw [hy_eval, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun a _ ↦ by
        rw [show (∑ j, (A i j : ℝ) * ((q a : ℝ) * (w_E a).ofLp j)) = (q a : ℝ) * ∑ j,
            (A i j : ℝ) * (w_E a).ofLp j from by simp [Finset.mul_sum, mul_left_comm],
          hy_ker a, mul_zero]]
  · have hdiff_val : |(∑ j : Fin n, (A i j : ℝ) * y.ofLp j) - m_val i| ≤ M_norm i * dist x y := by
      rw [show (∑ j : Fin n, (A i j : ℝ) * y.ofLp j) - m_val i =
          ∑ j : Fin n, (A i j : ℝ) * (y - x).ofLp j from by
        simp [m_val, ← Finset.sum_sub_distrib, mul_sub]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [dist_comm, dist_eq_norm]
      exact (Finset.sum_le_sum fun j _ ↦ by
        simpa [abs_mul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left
          (PiLp.norm_apply_le (y - x) j) (abs_nonneg (A i j : ℝ))).trans (by rw [Finset.sum_mul])
    linarith [(abs_sub_le_iff.1 (hdiff_val.trans
      ((mul_le_mul_of_nonneg_left hyx_dist.le (hM_nonneg i)).trans (hδ_gt i hi_gt)))).2]

end ConeDensity

/-! ### 3. "If" Direction: Discrete Strict Fundamental Domain Implies Weyl Group -/

section IfDirection

private lemma ratLattice_dsf_of_intLattice_dsf {n : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hlat : ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ intLatticeSet n → g • x ∈ intLatticeSet n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_cone : IsRationalPolyhedralCone n D)
    (hD_dsf : IsDiscreteStrictFundamentalDomain G (intLattice n G hlat) {x | x.1 ∈ D}) :
    IsDiscreteStrictFundamentalDomain G (ratLattice n G hlat) {x | x.1 ∈ D} := by
  rw [isDiscreteStrictFundamentalDomain_iff] at hD_dsf ⊢; refine ⟨?_, ?_⟩
  · rintro ⟨x₁, hx₁D⟩ ⟨x₂, hx₂D⟩ heq
    obtain ⟨g, hg⟩ := Quotient.exact heq; have hgx : g • x₂.1 = x₁.1 := congrArg Subtype.val hg
    obtain ⟨d, hd_pos, hdx₂⟩ := exists_nat_pos_smul_mem_intLatticeSet x₂.2
    have hdx₁ : (d : ℝ) • x₁.1 ∈ intLatticeSet n := by
      have hsmul : (d : ℝ) • x₁.1 = g • ((d : ℝ) • x₂.1) := by
        rw [← hgx]; exact (map_smul g.1 (d : ℝ) x₂.1).symm
      exact hsmul ▸ hlat g _ hdx₂
    have hz_eq : Quotient.mk (MulAction.orbitRel G (intLattice n G hlat)) ⟨(d : ℝ) • x₁.1, hdx₁⟩ =
        Quotient.mk (MulAction.orbitRel G (intLattice n G hlat)) ⟨(d : ℝ) • x₂.1, hdx₂⟩ :=
      Quotient.sound ⟨g, Subtype.ext (by
        change g.1 ((d : ℝ) • x₂.1) = (d : ℝ) • x₁.1; rw [map_smul, ← hgx]; rfl)⟩
    exact Subtype.ext (Subtype.ext (smul_right_injective _ (Nat.cast_ne_zero.2 hd_pos.ne')
      (congrArg (fun z ↦ z.1.1) (hD_dsf.1
        (a₁ := ⟨⟨_, hdx₁⟩, isRationalPolyhedralCone_smul_mem hD_cone (Nat.cast_nonneg d) hx₁D⟩)
        (a₂ := ⟨⟨_, hdx₂⟩, isRationalPolyhedralCone_smul_mem hD_cone (Nat.cast_nonneg d) hx₂D⟩)
        hz_eq))))
  · intro q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨d, hd_pos, hdx⟩ := exists_nat_pos_smul_mem_intLatticeSet x.2
    obtain ⟨⟨y, hyD⟩, hy_eq⟩ :=
      hD_dsf.2 (Quotient.mk (MulAction.orbitRel G (intLattice n G hlat)) ⟨(d : ℝ) • x.1, hdx⟩)
    obtain ⟨g, hg⟩ := Quotient.exact hy_eq
    have hgy : g.1 ((d : ℝ) • x.1) = y.1 := congrArg Subtype.val hg
    refine ⟨⟨⟨(d : ℝ)⁻¹ • y.1, inv_nat_smul_mem_ratLatticeSet y.2⟩,
      isRationalPolyhedralCone_smul_mem hD_cone (inv_nonneg.2 (Nat.cast_nonneg d)) hyD⟩,
      Quotient.sound ⟨g, Subtype.ext ?_⟩⟩
    change g.1 x.1 = (d : ℝ)⁻¹ • y.1
    rw [← hgy, map_smul, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hd_pos.ne'), one_smul]

private lemma isStrictFundamentalDomain_of_ratLattice_dsf {n : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) [Finite G]
    (hlat : ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ intLatticeSet n → g • x ∈ intLatticeSet n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_cone : IsRationalPolyhedralCone n D)
    (hD_rat : IsDiscreteStrictFundamentalDomain G (ratLattice n G hlat) {x | x.1 ∈ D}) :
    IsStrictFundamentalDomain G D := by
  let E := EuclideanSpace ℝ (Fin n); rw [isDiscreteStrictFundamentalDomain_iff] at hD_rat
  have hD_closed : IsClosed D := isClosed_of_isRationalPolyhedralCone hD_cone
  have hrat_dense : Dense (ratLatticeSet n) := dense_iff_closure_eq.2
    (Set.eq_univ_of_forall fun x ↦ by simpa only [Set.univ_inter] using
      (dense_rat_inter_of_isRationalPolyhedralCone
        (isRationalPolyhedralCone_univ n) (Set.mem_univ x)))
  have _ : ContinuousConstSMul G E := ⟨fun g ↦ g.1.continuous⟩
  have hcov : ∀ x : E, ∃ g : G, g • x ∈ D := fun x ↦ by
    obtain ⟨seq, hseq_rat, hseq_tend⟩ := mem_closure_iff_seq_limit.1 (hrat_dense x)
    have hex_g : ∀ k : ℕ, ∃ g : G, g • seq k ∈ D := fun k ↦ by
      obtain ⟨⟨w, hwD⟩, hw⟩ := hD_rat.2
        (Quotient.mk (MulAction.orbitRel G (ratLattice n G hlat)) ⟨seq k, hseq_rat k⟩)
      obtain ⟨g, hg⟩ := Quotient.exact hw
      have hgw : g • seq k = w.1 := congrArg Subtype.val hg
      exact ⟨g, hgw.symm ▸ hwD⟩
    obtain ⟨g, hg_inf⟩ := Finite.exists_infinite_fiber (fun k ↦ (hex_g k).choose)
    exact ⟨g, hD_closed.mem_of_frequently_of_tendsto
      ((Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hg_inf)).mono
        fun k hk ↦ hk ▸ (hex_g k).choose_spec)
      ((continuous_const_smul g).continuousAt.tendsto.comp hseq_tend)⟩
  have huniq : ∀ g : G, ∀ x ∈ D, g • x ∈ D → g • x = x := fun g x hxD hgxD ↦ by
    have hD'_cone := isRationalPolyhedralCone_inter hD_cone
      (isRationalPolyhedralCone_preimage_smul hlat g hD_cone)
    have hsub : (D ∩ {y : E | g • y ∈ D}) ∩ ratLatticeSet n ⊆ {y : E | g • y = y} := by
      rintro y ⟨⟨hyD, hgyD⟩, hy_rat⟩
      have hq : Quotient.mk (MulAction.orbitRel G (ratLattice n G hlat))
          ⟨g • y, ratLatticeSet_smul_mem G hlat g hy_rat⟩ =
          Quotient.mk (MulAction.orbitRel G (ratLattice n G hlat)) ⟨y, hy_rat⟩ :=
        Quotient.sound ⟨g, rfl⟩
      exact congrArg (fun z ↦ z.1.1) (hD_rat.1 (a₁ := ⟨_, hgyD⟩) (a₂ := ⟨_, hyD⟩) hq)
    exact closure_minimal hsub (isClosed_eq (continuous_const_smul g) continuous_id)
      (dense_rat_inter_of_isRationalPolyhedralCone hD'_cone ⟨hxD, hgxD⟩)
  let q_D : D → MulAction.orbitRel.Quotient G E := fun d ↦ orbitProj G d.1
  have hq_inj : Function.Injective q_D := fun d₁ d₂ heq ↦ by
    obtain ⟨g, hg⟩ := Quotient.exact heq; have hgd : g • d₂.1 = d₁.1 := hg
    exact Subtype.ext (hgd.symm.trans (huniq g d₂.1 d₂.2 (hgd ▸ d₁.2)))
  have hq_surj : Function.Surjective q_D := fun q ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q; obtain ⟨g, hgx⟩ := hcov x
    exact ⟨⟨g • x, hgx⟩, Quotient.sound ⟨g, rfl⟩⟩
  have hq_closed : IsClosedMap q_D := fun S hS ↦ by
    have hA_closed : IsClosed (Subtype.val '' S) := hD_closed.isClosedMap_subtype_val S hS
    rw [show q_D '' S = orbitProj G '' (Subtype.val '' S) from by
        ext q; simp only [Set.mem_image, q_D]
        exact ⟨fun ⟨d, hd, hq⟩ ↦ ⟨d.1, ⟨d, hd, rfl⟩, hq⟩,
          fun ⟨x, ⟨d, hd, hdx⟩, hq⟩ ↦ ⟨d, hd, hdx ▸ hq⟩⟩,
      ← MulAction.isOpenQuotientMap_quotientMk.isQuotientMap.isClosed_preimage,
      show orbitProj G ⁻¹' (orbitProj G '' (Subtype.val '' S)) =
        ⋃ g : G, (fun y : E ↦ g • y) '' (Subtype.val '' S) from by
        ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
        refine ⟨fun ⟨a, haA, ha_eq⟩ ↦ ?_,
          fun ⟨g, a, haA, h⟩ ↦ h ▸ ⟨a, haA, Quotient.sound ⟨g⁻¹, by simp⟩⟩⟩
        obtain ⟨g, hg⟩ := Quotient.exact ha_eq
        exact ⟨g⁻¹, a, haA, by rw [← (hg : g • z = a), inv_smul_smul]⟩]
    exact isClosed_iUnion_of_finite fun g ↦ (Homeomorph.smul g).isClosed_image.2 hA_closed
  let eqv := Equiv.ofBijective q_D ⟨hq_inj, hq_surj⟩
  have hsymm_cont : Continuous eqv.symm := continuous_iff_isClosed.2 fun S hS ↦ by
    rw [show eqv.symm ⁻¹' S = q_D '' S from by
      ext q; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hq ↦ ⟨eqv.symm q, hq, eqv.apply_symm_apply q⟩,
        fun ⟨d, hd, hq⟩ ↦ hq ▸ (eqv.symm_apply_apply d).symm ▸ hd⟩]
    exact hq_closed S hS
  exact ⟨{ toEquiv := eqv, continuous_invFun := hsymm_cont
           continuous_toFun :=
             MulAction.isOpenQuotientMap_quotientMk.continuous.comp continuous_subtype_val },
    fun _ ↦ rfl⟩

private lemma hasContinuousSection_map_linearToIsometryEquiv {n : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hsec : HasContinuousSection G (EuclideanSpace ℝ (Fin n))) :
    HasContinuousSection (G.map EuclideanGeometry.linearToIsometryEquiv)
      (EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n); let G_aff := G.map EuclideanGeometry.linearToIsometryEquiv
  obtain ⟨s, hs_cont, hs_sec⟩ := (hasContinuousSection_iff G).1 hsec
  let φ : MulAction.orbitRel.Quotient G_aff E → MulAction.orbitRel.Quotient G E :=
    Quotient.lift (orbitProj G) fun _ _ ⟨⟨_, g, hg, rfl⟩, h⟩ ↦
      Quotient.sound ⟨⟨g, hg⟩, (h : g _ = _)⟩
  refine (hasContinuousSection_iff G_aff).2
    ⟨s ∘ φ, hs_cont.comp (continuous_quotient_mk'.quotient_lift _), fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact (hs_sec (orbitProj G x))
  exact Quotient.sound ⟨⟨EuclideanGeometry.linearToIsometryEquiv g, ⟨g, hg, rfl⟩⟩, hgx⟩

/-- **"If" direction of Corollary 9 (`cor:lattice version`).** Let `G ≤ O(ℝⁿ)` be a finite
subgroup preserving `ℤⁿ`. If the `G`-action on `ℤⁿ` admits a discrete strict fundamental domain of
the form `D ∩ ℤⁿ` where `D ⊆ ℝⁿ` is a rational polyhedral cone, then `G` is a Weyl group on `ℤⁿ`. -/
theorem isWeylGroupOnLattice_of_exists_discreteStrictFundamentalDomain {n : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) [Finite G]
    (hlat : ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ intLatticeSet n → g • x ∈ intLatticeSet n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_cone : IsRationalPolyhedralCone n D)
    (hD_dsf : IsDiscreteStrictFundamentalDomain G (intLattice n G hlat) {x | x.1 ∈ D}) :
    IsWeylGroupOnLattice n G := by
  let E := EuclideanSpace ℝ (Fin n); let G_aff := G.map EuclideanGeometry.linearToIsometryEquiv
  have hsec_aff := hasContinuousSection_map_linearToIsometryEquiv G
    (isStrictFundamentalDomain_of_ratLattice_dsf G hlat hD_cone
      (ratLattice_dsf_of_intLattice_dsf G hlat hD_cone hD_dsf)).hasContinuousSection
  have _ : Finite G_aff := Finite.of_surjective
    (fun g : G ↦ (⟨EuclideanGeometry.linearToIsometryEquiv g.1, ⟨g.1, g.2, rfl⟩⟩ : G_aff))
    fun ⟨_, g, hg, he⟩ ↦ ⟨⟨g, hg⟩, Subtype.ext he⟩
  have _ : ProperlyDiscontinuousSMul G_aff E := Finite.to_properlyDiscontinuousSMul
  have hlin_map := ((hasContinuousSection_euclidean_iff_of_properlyDiscontinuousSMul G_aff).1
    hsec_aff).isLinearReflectionGroup_map
  rw [EuclideanGeometry.map_linearToIsometryEquiv_isometryLinearPart G] at hlin_map
  exact (isWeylGroupOnLattice_iff n G).2 ⟨hlin_map, fun g x hx ↦
    (mem_intLatticeSet_iff n _).1 (hlat g x ((mem_intLatticeSet_iff n x).2 hx))⟩

end IfDirection

/-! ### 4. "Only If" Direction and Full Corollary 9 Equivalence -/

section OnlyIfDirection

private lemma exists_intNormal_of_dissectingReflection {n : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hlat : ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ intLatticeSet n → g • x ∈ intLatticeSet n)
    {r : G.map EuclideanGeometry.linearToIsometryEquiv}
    (hr : Riemannian.IsDissectingReflection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (G.map EuclideanGeometry.linearToIsometryEquiv) (EuclideanSpace ℝ (Fin n)) r) :
    ∃ v : EuclideanSpace ℝ (Fin n), v ∈ intLatticeSet n ∧ v ≠ 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ⟪v, x⟫ = 0 ↔ x ∈ MulAction.fixedBy (EuclideanSpace ℝ (Fin n)) r := by
  let E := EuclideanSpace ℝ (Fin n); let G_aff := G.map EuclideanGeometry.linearToIsometryEquiv
  obtain ⟨_, u, hu, hr_eq⟩ := (isReflectionOver_euclidean_iff_exists_affineReflection G_aff r).1
    ((isReflectionOver_iff _ _ _ r).2 (Riemannian.isReflection_iff.1
      (Riemannian.isDissectingReflection_iff.1 hr).1))
  obtain ⟨g, hg, hgr⟩ := r.2
  have hr_lin : r.1 = EuclideanGeometry.linearToIsometryEquiv
      (EuclideanGeometry.hyperplaneReflection u hu) := by
    have h1 := congrArg EuclideanGeometry.isometryLinearPart hgr
    rw [EuclideanGeometry.isometryLinearPart_linearToIsometryEquiv] at h1
    rw [← hgr, h1, hr_eq, EuclideanGeometry.isometryLinearPart_affineReflection]
  obtain ⟨k, hk⟩ : ∃ k : Fin n, u.ofLp k ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hu (PiLp.ext fun k ↦ hnone k)
  let e_k : E := EuclideanSpace.single k (1 : ℝ); let v : E := e_k - r • e_k
  have hv_int : v ∈ intLatticeSet n := sub_mem_intLatticeSet (single_one_mem_intLatticeSet k)
    ((show r • e_k = (⟨g, hg⟩ : G) • e_k from by change r.1 e_k = g e_k; rw [← hgr]; rfl) ▸
      hlat ⟨g, hg⟩ e_k (single_one_mem_intLatticeSet k))
  let c : ℝ := 2 * u.ofLp k / ‖u‖ ^ 2
  have hnorm_u : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hk) (pow_ne_zero 2 hnorm_u)
  have hv_eq : v = c • u := by
    rw [show v = e_k - r • e_k from rfl, show r • e_k = e_k - c • u from by
      change r.1 e_k = e_k - c • u; rw [hr_lin, EuclideanGeometry.linearToIsometryEquiv_apply,
        EuclideanGeometry.hyperplaneReflection_apply, show ⟪u, e_k⟫ = u.ofLp k from by
          simpa [e_k] using EuclideanSpace.inner_single_right k (1 : ℝ) u]]; abel
  refine ⟨v, hv_int, hv_eq ▸ smul_ne_zero hc_ne hu, fun x ↦ ?_⟩
  rw [hv_eq, real_inner_smul_left, mul_eq_zero, or_iff_right hc_ne, MulAction.mem_fixedBy]
  exact (show r • x = x ↔ ⟪u, x⟫ = 0 from by
    change r.1 x = x ↔ ⟪u, x⟫ = 0; rw [hr_lin, EuclideanGeometry.linearToIsometryEquiv_apply,
      EuclideanGeometry.hyperplaneReflection_apply, sub_eq_self, smul_eq_zero, or_iff_left hu,
      div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hnorm_u), mul_eq_zero,
      or_iff_right two_ne_zero]).symm

private lemma isRationalPolyhedralCone_of_intNormals {n m : ℕ}
    (nVec : Fin m → EuclideanSpace ℝ (Fin n)) (hn : ∀ i : Fin m, nVec i ∈ intLatticeSet n) :
    IsRationalPolyhedralCone n {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, 0 ≤ ⟪nVec i, x⟫} := by
  let A : Fin m → Fin n → ℚ := fun i j ↦ ((hn i j).choose : ℚ)
  refine (isRationalPolyhedralCone_iff n _).2 ⟨m, A, ?_⟩
  ext x; simp only [Set.mem_ofPred_eq]; refine forall_congr' fun i ↦ ?_
  rw [show ⟪nVec i, x⟫ = ∑ j : Fin n, (A i j : ℝ) * x.ofLp j from by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
      have hni := (hn i j).choose_spec; dsimp [A]
      rw [Rat.cast_intCast, starRingEnd_apply, star_trivial, mul_comm]; exact congrArg (· * _) hni]

/-- **"Only if" direction of Corollary 9 (`cor:lattice version`).** Let `G ≤ O(ℝⁿ)` be a finite
Weyl group on `ℤⁿ`. Then the `G`-action on `ℤⁿ` admits a discrete strict fundamental domain of
the form `D ∩ ℤⁿ` where `D ⊆ ℝⁿ` is a rational polyhedral cone. -/
theorem exists_discreteStrictFundamentalDomain_of_isWeylGroupOnLattice {n : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) [Finite G]
    (hW : IsWeylGroupOnLattice n G) :
    ∃ D : Set (EuclideanSpace ℝ (Fin n)), IsRationalPolyhedralCone n D ∧
      IsDiscreteStrictFundamentalDomain G
        (intLattice n G (fun g x hx ↦ ((isWeylGroupOnLattice_iff n G).1 hW).2 g x hx))
        {x | x.1 ∈ D} := by
  classical
  let hlat : ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ intLatticeSet n → g • x ∈ intLatticeSet n :=
    fun g x hx ↦ ((isWeylGroupOnLattice_iff n G).1 hW).2 g x hx
  let E := EuclideanSpace ℝ (Fin n); let G_aff := G.map EuclideanGeometry.linearToIsometryEquiv
  let _ : TopologicalSpace G_aff := ⊥; have _ : DiscreteTopology G_aff := ⟨rfl⟩
  have _ : Finite G_aff := Finite.of_surjective
    (fun g : G ↦ (⟨EuclideanGeometry.linearToIsometryEquiv g.1, ⟨g.1, g.2, rfl⟩⟩ : G_aff))
    fun ⟨_, g, hg, he⟩ ↦ ⟨⟨g, hg⟩, Subtype.ext he⟩
  have _ : FaithfulSMul G_aff E := ⟨fun h ↦ Subtype.ext (IsometryEquiv.ext h)⟩
  have hact := euclidean_isIsometricRiemannianAction G_aff
  have _ : ContinuousConstSMul G_aff E := hact.continuousConstSMul
  have _ : LocallyCompactSpace E := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have _ : ProperlyDiscontinuousSMul G_aff E := Finite.to_properlyDiscontinuousSMul
  have _ : ProperSMul G_aff E := properlyDiscontinuousSMul_iff_properSMul.1 inferInstance
  have hgen_over : IsGeneratedByReflections 𝓘(ℝ, E) G_aff E :=
    (isGeneratedByReflections_euclidean_iff_isAffineReflectionGroup G_aff).2
      ((isWeylGroupOnLattice_iff n G).1 hW).1.isAffineReflectionGroup_map
  have hgen : Subgroup.closure {r : G_aff | Riemannian.IsDissectingReflection 𝓘(ℝ, E) G_aff E r} =
      ⊤ := by
    have hsub : {r : G_aff | IsReflectionOver 𝓘(ℝ, E) G_aff E r} =
        {r : G_aff | Riemannian.IsDissectingReflection 𝓘(ℝ, E) G_aff E r} := Set.ext fun r ↦
      ⟨fun hr ↦ by
        have hd := isDissectingReflection_of_simplyConnectedSpace hact hr
        rw [isDissectingReflection_iff, isReflectionOver_iff] at hd
        exact Riemannian.isDissectingReflection_iff.2 ⟨Riemannian.isReflection_iff.2 hd.1, hd.2⟩,
       fun hr ↦ (isReflectionOver_iff _ _ _ r).2
        (Riemannian.isReflection_iff.1 (Riemannian.isDissectingReflection_iff.1 hr).1)⟩
    rw [← hsub]; rwa [isGeneratedByReflections_iff, reflectionSubgroup_def] at hgen_over
  have hfree_eq := Riemannian.freeLocus_eq_compl_biUnion_dissectingReflections
    hact.exists_riemannianIsometry hgen
  obtain ⟨x₀, hx₀⟩ := freeLocus_nonempty hact
  let R_aff := {r : G_aff | Riemannian.IsDissectingReflection 𝓘(ℝ, E) G_aff E r}
  have _ : Fintype R_aff := Fintype.ofFinite R_aff
  let e_R : Fin (Fintype.card R_aff) ≃ R_aff := (Fintype.equivFin R_aff).symm
  let vOf i := (exists_intNormal_of_dissectingReflection G hlat (e_R i).2).choose
  have hv_spec : ∀ i, vOf i ∈ intLatticeSet n ∧ vOf i ≠ 0 ∧
      ∀ x : E, ⟪vOf i, x⟫ = 0 ↔ x ∈ MulAction.fixedBy E (e_R i).1 :=
    fun i ↦ (exists_intNormal_of_dissectingReflection G hlat (e_R i).2).choose_spec
  have hv_x₀ : ∀ i, ⟪vOf i, x₀⟫ ≠ 0 := fun i h0 ↦ by
    have hx₀' : x₀ ∈ (TauCeti.freeLocus G_aff E : Set E) := hx₀; rw [hfree_eq] at hx₀'
    exact hx₀' (Set.mem_iUnion₂.2 ⟨(e_R i).1, (e_R i).2, ((hv_spec i).2.2 x₀).1 h0⟩)
  let nVec : Fin (Fintype.card R_aff) → E := fun i ↦ if 0 < ⟪vOf i, x₀⟫ then vOf i else -vOf i
  have hn_int : ∀ i, nVec i ∈ intLatticeSet n := fun i ↦ by
    dsimp [nVec]; split_ifs; exacts [(hv_spec i).1, neg_mem_intLatticeSet (hv_spec i).1]
  have hn_x₀ : ∀ i, 0 < ⟪nVec i, x₀⟫ := fun i ↦ by
    dsimp [nVec]; split_ifs with h
    · exact h
    · rw [inner_neg_left]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) (hv_x₀ i))
  have hn_fix : ∀ i, ∀ x : E, ⟪nVec i, x⟫ = 0 ↔ x ∈ MulAction.fixedBy E (e_R i).1 := fun i x ↦ by
    dsimp [nVec]; split_ifs <;> simp [inner_neg_left, (hv_spec i).2.2 x]
  let D : Set E := {x : E | ∀ i, 0 ≤ ⟪nVec i, x⟫}
  let D_open : Set E := {x : E | ∀ i, 0 < ⟪nVec i, x⟫}
  have hD_cone : IsRationalPolyhedralCone n D := isRationalPolyhedralCone_of_intNormals nVec hn_int
  have hDopen_sub_F : D_open ⊆ (TauCeti.freeLocus G_aff E : Set E) := fun x hx ↦ by
    rw [hfree_eq, Set.mem_compl_iff, Set.mem_iUnion₂]; rintro ⟨r, hr, hx_fix⟩
    exact (hx (e_R.symm ⟨r, hr⟩)).ne'
      ((hn_fix (e_R.symm ⟨r, hr⟩) x).2 (by simpa only [Equiv.apply_symm_apply] using hx_fix))
  have hDopen_conv : Convex ℝ D_open := fun x hx y hy a b ha hb _ i ↦ by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_mul, zero_add]; exact mul_pos (by linarith) (hy i)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)
  let C₀ : Set E := connectedComponentIn (TauCeti.freeLocus G_aff E : Set E) x₀
  have hC₀_eq : C₀ = D_open := by
    refine Set.Subset.antisymm (fun y hyC₀ i ↦ ?_)
      (hDopen_conv.isPreconnected.subset_connectedComponentIn hn_x₀ hDopen_sub_F)
    have hsub : (fun z : E ↦ ⟪nVec i, z⟫) '' C₀ ⊆ Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
      rintro _ ⟨z, hzC₀, rfl⟩
      have hzF := connectedComponentIn_subset _ _ hzC₀; rw [hfree_eq] at hzF
      exact (ne_iff_lt_or_gt.1 fun h0 ↦
        hzF (Set.mem_iUnion₂.2 ⟨(e_R i).1, (e_R i).2, (hn_fix i z).1 h0⟩)).symm
    exact (((isConnected_connectedComponentIn_iff.2 hx₀).isPreconnected.image _
        (continuous_const.inner continuous_id).continuousOn).subset_left_of_subset_union
      isOpen_Ioi isOpen_Iio (Set.disjoint_iff.2 fun _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2) hsub
      ⟨⟪nVec i, x₀⟫, ⟨x₀, mem_connectedComponentIn hx₀, rfl⟩, hn_x₀ i⟩) ⟨y, hyC₀, rfl⟩
  have hD_eq : D = closure C₀ := by
    rw [hC₀_eq]; refine Set.Subset.antisymm ?_
      (closure_minimal (fun _ hx i ↦ (hx i).le) (isClosed_of_isRationalPolyhedralCone hD_cone))
    intro x hxD; refine mem_closure_iff_seq_limit.2
      ⟨fun k ↦ (1 - (1 : ℝ) / ((k : ℝ) + 2)) • x + ((1 : ℝ) / ((k : ℝ) + 2)) • x₀, fun k i ↦ ?_, ?_⟩
    · have hk1 : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
      have hk2 : 0 ≤ 1 - (1 : ℝ) / ((k : ℝ) + 2) :=
        sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hk2 (hxD i)) (mul_pos hk1 (hn_x₀ i))
    · have ht0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun k ↦ by dsimp [Function.comp_apply]; push_cast; ring
      simpa only [sub_zero, one_smul, zero_smul, add_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ht0 |>.smul (tendsto_const_nhds (x := x))).add
          (ht0.smul (tendsto_const_nhds (x := x₀)))
  obtain ⟨_, _, _, hcov_aff, hrig_aff, _⟩ :=
    Riemannian.closure_freeLocus_component_homeomorph_quotient
      hact.exists_riemannianIsometry hgen hx₀
  rw [← hD_eq] at hcov_aff hrig_aff
  refine ⟨D, hD_cone, (isDiscreteStrictFundamentalDomain_iff _ _ _).2 ⟨?_, ?_⟩⟩
  · rintro ⟨x₁, hx₁D⟩ ⟨x₂, hx₂D⟩ heq; obtain ⟨g, hg⟩ := Quotient.exact heq
    have hga : (⟨EuclideanGeometry.linearToIsometryEquiv g.1, ⟨g.1, g.2, rfl⟩⟩ : G_aff) • x₂.1 =
        x₁.1 := congrArg Subtype.val hg
    exact Subtype.ext (Subtype.ext (hga.symm.trans (hrig_aff _ x₂.1 hx₂D (hga ▸ hx₁D))))
  · intro q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨g_aff, d, hdD, hgd⟩ := Set.mem_iUnion.1 (hcov_aff ▸ Set.mem_univ x.1)
    obtain ⟨g, hg, hge⟩ := g_aff.2; let g' : G := ⟨g, hg⟩
    have hd_eq : d = (g'⁻¹ • x).1 := by
      have hgd' : g d = x.1 := by change g_aff.1 d = x.1 at hgd; rwa [← hge] at hgd
      change d = g'⁻¹.1 x.1; rw [← hgd']; exact (LinearIsometryEquiv.symm_apply_apply g d).symm
    exact ⟨⟨⟨d, hd_eq ▸ (g'⁻¹ • x).2⟩, hdD⟩, Quotient.sound ⟨g'⁻¹, Subtype.ext hd_eq.symm⟩⟩

end OnlyIfDirection

/-! ### 5. Corollary 9 (`cor:lattice version`) -/

section Corollary9

/-- **Corollary 9 (`cor:lattice version`).** Let `G ≤ O(ℝⁿ)` be a finite subgroup preserving
`ℤⁿ`. Then `G` is a Weyl group on `ℤⁿ` (`IsWeylGroupOnLattice n G`) if and only if the `G`-action
on `ℤⁿ` has a discrete strict fundamental domain of the form `D ∩ ℤⁿ`, where `D ⊆ ℝⁿ` is a
rational polyhedral cone (`IsRationalPolyhedralCone n D`). -/
theorem isWeylGroupOnLattice_iff_exists_discreteStrictFundamentalDomain {n : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) [Finite G]
    (hlat : ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ intLatticeSet n → g • x ∈ intLatticeSet n) :
    IsWeylGroupOnLattice n G ↔
      ∃ D : Set (EuclideanSpace ℝ (Fin n)), IsRationalPolyhedralCone n D ∧
        IsDiscreteStrictFundamentalDomain G (intLattice n G hlat) {x | x.1 ∈ D} :=
  ⟨exists_discreteStrictFundamentalDomain_of_isWeylGroupOnLattice G, fun ⟨_, hD_cone, hD_dsf⟩ ↦
    isWeylGroupOnLattice_of_exists_discreteStrictFundamentalDomain G hlat hD_cone hD_dsf⟩

end Corollary9

end Papers.arxiv_2609_26452

end
