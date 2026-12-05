module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Jun Ge and Zixiang Xu,
   "The sharp asymptotic density of zero-sum-free spherical sets", arXiv:2607.05099 (v2),
   https://arxiv.org/abs/2607.05099v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import Papers.arxiv_2607_05099.Defs

/-!
# The Normalized $A_{q-1}$ Root Configuration and Directed-Triangle Encoding

Formalizes the zero-sum hyperplane $H_q \subseteq \mathbb{R}^q$, the normalized $A_{q-1}$ root
configuration $\mathcal{V}_q$ (`rootConfigA q`), its isometric unit-sphere realization
$\mathcal{V}_{d+1} \subseteq \mathbb{S}^{d-1}$ (`sphereRootConfigA d`), and the algebraic
balance correspondence equating zero-sum triples in $\mathcal{V}_q$ with directed triangles in the
arc digraph for Hong-Jun Ge and Zixiang Xu, *The sharp asymptotic density of zero-sum-free spherical
sets* (`arXiv:2607.05099v2`).

## Main declarations

* `Papers.arxiv_2607_05099.zeroSumHyperplane`,
  `Papers.arxiv_2607_05099.finrank_zeroSumHyperplane`,
  `Papers.arxiv_2607_05099.zeroSumHyperplaneEquiv`: the zero-sum hyperplane $H_q$ and its
  linear isometric identification with `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2607_05099.rootVecA`, `Papers.arxiv_2607_05099.rootConfigA`,
  `Papers.arxiv_2607_05099.ncard_rootConfigA`, `Papers.arxiv_2607_05099.sphereRootVecA`,
  `Papers.arxiv_2607_05099.sphereRootConfigA`,
  `Papers.arxiv_2607_05099.ncard_sphereRootConfigA`: normalized $A_{q-1}$ roots
  $\boldsymbol{v}_{ij}$ and spherical root configuration $\mathcal{V}_{d+1}$ of size $d(d + 1)$.
* `Papers.arxiv_2607_05099.rootVecA_add_eq_zero_iff`,
  `Papers.arxiv_2607_05099.arcDigraph`,
  `Papers.arxiv_2607_05099.exists_zeroSum_rootVecA_iff_exists_isCyclicTriangle`,
  `Papers.arxiv_2607_05099.isZeroSumFree_rootVecA_setOf_iff`,
  `Papers.arxiv_2607_05099.exists_zeroSum_sphereRootVecA_iff_exists_isCyclicTriangle`,
  `Papers.arxiv_2607_05099.isZeroSumFreeSphere_sphereRootVecA_setOf_iff`,
  `Papers.arxiv_2607_05099.not_exists_isCyclicTriangle_arcDigraph_of_isZeroSumFreeSphere`:
  algebraic balance equivalence between zero-sum triples and directed triangles.

## Source correspondence

* `v2v2.tex` (`arXiv:2607.05099v2`):
  - Section 2 ($H_q$, $\mathcal{V}_q$, and `\label{claim:zero-sum-directed-triangle}`):
    `zeroSumHyperplane`, `finrank_zeroSumHyperplane`, `zeroSumHyperplaneEquiv`, `rootVecA`,
    `rootConfigA`, `ncard_rootConfigA`, `sphereRootVecA`, `sphereRootConfigA`,
    `ncard_sphereRootConfigA`, `rootVecA_add_eq_zero_iff`, `arcDigraph`,
    `exists_zeroSum_rootVecA_iff_exists_isCyclicTriangle`, `isZeroSumFree_rootVecA_setOf_iff`,
    `exists_zeroSum_sphereRootVecA_iff_exists_isCyclicTriangle`,
    `isZeroSumFreeSphere_sphereRootVecA_setOf_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_05099

open Metric Set
open scoped InnerProductSpace

/-! ### 1. Zero-Sum Hyperplane $H_q$ and Isometric Embedding -/

section ZeroSumHyperplane

/-- The zero-sum hyperplane $H_q = \{x \in \mathbb{R}^q : \sum_i x_i = 0\}$ in
`EuclideanSpace ℝ (Fin q)`, defined as the kernel of the coordinate-sum linear functional. -/
def zeroSumHyperplane (q : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin q)) :=
  LinearMap.ker
    ({ toFun := fun x ↦ ∑ i : Fin q, x i
       map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
       map_smul' := fun c x ↦ by simp [Finset.mul_sum] } :
      EuclideanSpace ℝ (Fin q) →ₗ[ℝ] ℝ)

/-- Definitional unfolding of `zeroSumHyperplane`. -/
theorem zeroSumHyperplane_def (q : ℕ) :
    zeroSumHyperplane q =
      LinearMap.ker
        ({ toFun := fun x ↦ ∑ i : Fin q, x i
           map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
           map_smul' := fun c x ↦ by simp [Finset.mul_sum] } :
          EuclideanSpace ℝ (Fin q) →ₗ[ℝ] ℝ) := by
  rfl

/-- A vector `x : EuclideanSpace ℝ (Fin q)` lies in `zeroSumHyperplane q` if and only if the sum
of its coordinates is zero. -/
@[simp, grind =]
theorem mem_zeroSumHyperplane {q : ℕ} {x : EuclideanSpace ℝ (Fin q)} :
    x ∈ zeroSumHyperplane q ↔ ∑ i : Fin q, x i = 0 :=
  Iff.rfl

/-- For every `d : ℕ`, the zero-sum hyperplane `zeroSumHyperplane (d + 1)` in
`EuclideanSpace ℝ (Fin (d + 1))` has dimension `d`. -/
@[simp]
theorem finrank_zeroSumHyperplane (d : ℕ) :
    Module.finrank ℝ (zeroSumHyperplane (d + 1)) = d := by
  let φ : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin (d + 1), x i
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
  have hker : zeroSumHyperplane (d + 1) = LinearMap.ker φ := rfl
  have hsurj : Function.Surjective φ := fun r ↦
    ⟨r • EuclideanSpace.single 0 1, by simp [φ, PiLp.single_apply]⟩
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin, ← hker] at hdim
  omega

/-- Linear isometric equivalence identifying `zeroSumHyperplane (d + 1)` with
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def zeroSumHyperplaneEquiv (d : ℕ) :
    zeroSumHyperplane (d + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((stdOrthonormalBasis ℝ (zeroSumHyperplane (d + 1))).reindex
    (finCongr (finrank_zeroSumHyperplane d))).repr

/-- Definitional unfolding of `zeroSumHyperplaneEquiv`. -/
theorem zeroSumHyperplaneEquiv_def (d : ℕ) :
    zeroSumHyperplaneEquiv d =
      ((stdOrthonormalBasis ℝ (zeroSumHyperplane (d + 1))).reindex
        (finCongr (finrank_zeroSumHyperplane d))).repr := by
  rfl

end ZeroSumHyperplane

/-! ### 2. Normalized $A_{q-1}$ Root Configuration $\mathcal{V}_q$ -/

section RootConfiguration

/-- The normalized $A_{q-1}$ root vector $\boldsymbol{v}_{ij} = (\boldsymbol{e}_i -
\boldsymbol{e}_j) / \sqrt{2}$ in `EuclideanSpace ℝ (Fin q)`. -/
noncomputable def rootVecA {q : ℕ} (i j : Fin q) : EuclideanSpace ℝ (Fin q) :=
  (1 / Real.sqrt 2) • (EuclideanSpace.single i 1 - EuclideanSpace.single j 1)

/-- Definitional unfolding of `rootVecA`. -/
theorem rootVecA_def {q : ℕ} (i j : Fin q) :
    rootVecA i j =
      (1 / Real.sqrt 2) • (EuclideanSpace.single i 1 - EuclideanSpace.single j 1) := by
  rfl

/-- Coordinate evaluation of `rootVecA i j` at `k : Fin q`. -/
@[simp, grind =]
theorem rootVecA_apply {q : ℕ} (i j k : Fin q) :
    rootVecA i j k =
      (1 / Real.sqrt 2) * ((if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)) := by
  simp [rootVecA_def, PiLp.single_apply]

/-- At equal indices, `rootVecA i i = 0`. -/
@[simp]
theorem rootVecA_self {q : ℕ} (i : Fin q) : rootVecA i i = 0 := by
  simp [rootVecA_def]

/-- Swapping the indices of `rootVecA` negates the vector. -/
@[simp]
theorem rootVecA_neg {q : ℕ} (i j : Fin q) : -rootVecA i j = rootVecA j i := by
  rw [rootVecA_def, rootVecA_def, ← smul_neg, neg_sub]

/-- Every vector `rootVecA i j` lies in `zeroSumHyperplane q`. -/
theorem rootVecA_mem_zeroSumHyperplane {q : ℕ} (i j : Fin q) :
    rootVecA i j ∈ zeroSumHyperplane q := by
  rw [mem_zeroSumHyperplane]
  simp [rootVecA_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Exact inner product formula between any two vectors `rootVecA i j` and `rootVecA k l`. -/
theorem inner_rootVecA {q : ℕ} (i j k l : Fin q) :
    ⟪rootVecA i j, rootVecA k l⟫_ℝ =
      ((if i = k then (1 : ℝ) else 0) - (if i = l then 1 else 0) -
        (if j = k then 1 else 0) + (if j = l then 1 else 0)) / 2 := by
  rw [rootVecA_def, rootVecA_def, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hne]
  rw [h2]
  ring

/-- For distinct indices `i ≠ j`, `rootVecA i j` is a unit vector. -/
@[simp]
theorem norm_rootVecA {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    ‖rootVecA i j‖ = 1 := by
  have hsq : ‖rootVecA i j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_rootVecA]
    simp [hij, hij.symm]
  nlinarith [norm_nonneg (rootVecA i j)]

/-- Distinct-index root vectors `rootVecA i j` and `rootVecA k l` coincide if and only if both
their tails and heads coincide (`i = k ∧ j = l`). -/
@[simp]
theorem rootVecA_eq_rootVecA_iff {q : ℕ} {i j k l : Fin q} (hij : i ≠ j) (hkl : k ≠ l) :
    rootVecA i j = rootVecA k l ↔ i = k ∧ j = l := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hsqrt : 1 / Real.sqrt 2 ≠ 0 := one_div_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v i) h
  simp only [rootVecA_apply, ↓reduceIte, hij, sub_zero, mul_eq_mul_left_iff, hsqrt, or_false] at hi
  have hik : i = k := by
    by_contra hne
    simp only [hne, ↓reduceIte, zero_sub] at hi
    split_ifs at hi <;> norm_num at hi
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v j) h
  simp only [rootVecA_apply, hij.symm, ↓reduceIte, zero_sub, mul_eq_mul_left_iff, hsqrt,
    or_false] at hj
  have hjl : j = l := by
    by_contra hne
    simp only [hne, ↓reduceIte, sub_zero] at hj
    split_ifs at hj <;> norm_num at hj
  exact ⟨hik, hjl⟩

/-- The normalized $A_{q-1}$ root configuration $\mathcal{V}_q \subseteq \mathbb{R}^q$ consisting
of all unit vectors `rootVecA i j` with `i ≠ j`. -/
def rootConfigA (q : ℕ) : Set (EuclideanSpace ℝ (Fin q)) :=
  { rootVecA i j | (i : Fin q) (j : Fin q) (_ : i ≠ j) }

/-- Definitional unfolding of `rootConfigA`. -/
theorem rootConfigA_def (q : ℕ) :
    rootConfigA q = { rootVecA i j | (i : Fin q) (j : Fin q) (_ : i ≠ j) } := by
  rfl

/-- Membership characterization for `rootConfigA q`. -/
@[simp, grind =]
theorem mem_rootConfigA {q : ℕ} {v : EuclideanSpace ℝ (Fin q)} :
    v ∈ rootConfigA q ↔ ∃ i j : Fin q, i ≠ j ∧ rootVecA i j = v := by
  simp [rootConfigA_def]

/-- Every vector in `rootConfigA q` lies in `zeroSumHyperplane q`. -/
theorem rootConfigA_subset_zeroSumHyperplane (q : ℕ) :
    rootConfigA q ⊆ (zeroSumHyperplane q : Set (EuclideanSpace ℝ (Fin q))) := by
  rintro _ ⟨i, j, -, rfl⟩
  exact rootVecA_mem_zeroSumHyperplane i j

/-- `rootConfigA q` is a finite set. -/
theorem finite_rootConfigA (q : ℕ) : (rootConfigA q).Finite := by
  have heq : rootConfigA q =
      (fun p : Fin q × Fin q ↦ rootVecA p.1 p.2) '' {p : Fin q × Fin q | p.1 ≠ p.2} := by
    ext v
    simp [mem_rootConfigA, Prod.exists]
  rw [heq]
  exact (Set.toFinite _).image _

/-- Exact cardinality of `rootConfigA q`: $|\mathcal{V}_q| = q(q - 1)$. -/
@[simp]
theorem ncard_rootConfigA (q : ℕ) : (rootConfigA q).ncard = q * (q - 1) := by
  let S : Set (Fin q × Fin q) := {p : Fin q × Fin q | p.1 ≠ p.2}
  let D : Set (Fin q × Fin q) := Set.diagonal (Fin q)
  have heq : rootConfigA q = (fun p : Fin q × Fin q ↦ rootVecA p.1 p.2) '' S := by
    ext v
    simp [S, mem_rootConfigA, Prod.exists]
  have hinj : Set.InjOn (fun p : Fin q × Fin q ↦ rootVecA p.1 p.2) S := by
    rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl h
    obtain ⟨rfl, rfl⟩ := (rootVecA_eq_rootVecA_iff hij hkl).mp h
    rfl
  rw [heq, hinj.ncard_image]
  have hdisj : Disjoint S D := Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hp₁ hp₂
  have hunion : S ∪ D = Set.univ := by
    ext p
    simp only [S, D, mem_union, mem_ofPred_eq, mem_diagonal_iff, mem_univ, iff_true]
    exact ne_or_eq p.1 p.2
  have hsum : S.ncard + D.ncard = q * q := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite S) (Set.toFinite D), hunion, Set.ncard_univ,
      Nat.card_prod, Nat.card_fin]
  have hD : D.ncard = q := by
    have hD_img : D = (fun i : Fin q ↦ (i, i)) '' Set.univ := by
      ext ⟨i, j⟩
      simp [D, eq_comm]
    rw [hD_img, Set.ncard_image_of_injective Set.univ fun _ _ h ↦ (Prod.mk.inj h).1,
      Set.ncard_univ, Nat.card_fin]
  rw [hD] at hsum
  rcases q with _ | m
  · omega
  · have hm : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    rw [Nat.add_sub_cancel]
    rw [hm] at hsum
    omega

/-- Lifted unit-sphere root vector in `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` obtained by
mapping `rootVecA i j` (`i ≠ j` in `Fin (d + 1)`) along `zeroSumHyperplaneEquiv d`. -/
noncomputable def sphereRootVecA {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨zeroSumHyperplaneEquiv d ⟨rootVecA i j, rootVecA_mem_zeroSumHyperplane i j⟩,
    by simp [norm_rootVecA hij]⟩

/-- Definitional unfolding of `sphereRootVecA`. -/
theorem sphereRootVecA_def {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j) :
    sphereRootVecA i j hij =
      ⟨zeroSumHyperplaneEquiv d ⟨rootVecA i j, rootVecA_mem_zeroSumHyperplane i j⟩,
        by simp [norm_rootVecA hij]⟩ := by
  rfl

/-- Coercing `sphereRootVecA i j hij` to `EuclideanSpace ℝ (Fin d)` applies
`zeroSumHyperplaneEquiv d` to `rootVecA i j`. -/
@[simp, grind =]
theorem coe_sphereRootVecA {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j) :
    (sphereRootVecA i j hij : EuclideanSpace ℝ (Fin d)) =
      zeroSumHyperplaneEquiv d ⟨rootVecA i j, rootVecA_mem_zeroSumHyperplane i j⟩ := by
  rfl

/-- Swapping `i` and `j` sends `sphereRootVecA i j hij` to its antipode. -/
@[simp]
theorem sphereRootVecA_neg {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j) :
    -sphereRootVecA i j hij = sphereRootVecA j i hij.symm := by
  apply Subtype.ext
  simp only [coe_neg_sphere, coe_sphereRootVecA, ← map_neg]
  congr 1
  exact Subtype.ext (rootVecA_neg i j)

/-- `sphereRootVecA` preserves the inner product of `rootVecA`. -/
theorem inner_sphereRootVecA {d : ℕ} {i j k l : Fin (d + 1)} (hij : i ≠ j) (hkl : k ≠ l) :
    ⟪(sphereRootVecA i j hij : EuclideanSpace ℝ (Fin d)),
      (sphereRootVecA k l hkl : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      ⟪rootVecA i j, rootVecA k l⟫_ℝ := by
  rw [coe_sphereRootVecA, coe_sphereRootVecA, LinearIsometryEquiv.inner_map_map]
  rfl

/-- Injectivity of `sphereRootVecA` on ordered pairs of distinct indices. -/
@[simp]
theorem sphereRootVecA_eq_sphereRootVecA_iff {d : ℕ} {i j k l : Fin (d + 1)}
    (hij : i ≠ j) (hkl : k ≠ l) :
    sphereRootVecA i j hij = sphereRootVecA k l hkl ↔ i = k ∧ j = l := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := (zeroSumHyperplaneEquiv d).injective (congrArg Subtype.val h)
    exact (rootVecA_eq_rootVecA_iff hij hkl).mp (congrArg Subtype.val h1)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The normalized $A_d$ root configuration $\mathcal{V}_{d+1}$ embedded on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
def sphereRootConfigA (d : ℕ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  { sphereRootVecA i j hij | (i : Fin (d + 1)) (j : Fin (d + 1)) (hij : i ≠ j) }

/-- Definitional unfolding of `sphereRootConfigA`. -/
theorem sphereRootConfigA_def (d : ℕ) :
    sphereRootConfigA d =
      { sphereRootVecA i j hij | (i : Fin (d + 1)) (j : Fin (d + 1)) (hij : i ≠ j) } := by
  rfl

/-- Membership characterization for `sphereRootConfigA d`. -/
@[simp, grind =]
theorem mem_sphereRootConfigA {d : ℕ}
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    v ∈ sphereRootConfigA d ↔
      ∃ (i j : Fin (d + 1)) (hij : i ≠ j), sphereRootVecA i j hij = v := by
  simp [sphereRootConfigA_def]

/-- `sphereRootConfigA d` is a finite subset of the unit sphere. -/
theorem finite_sphereRootConfigA (d : ℕ) : (sphereRootConfigA d).Finite := by
  let S : Set {p : Fin (d + 1) × Fin (d + 1) // p.1 ≠ p.2} := Set.univ
  have heq : sphereRootConfigA d =
      (fun p : {p : Fin (d + 1) × Fin (d + 1) // p.1 ≠ p.2} ↦
        sphereRootVecA p.1.1 p.1.2 p.2) '' S := by
    ext v
    simp [S, mem_sphereRootConfigA, Subtype.exists, Prod.exists]
  rw [heq]
  exact (Set.toFinite S).image _

/-- Exact cardinality of `sphereRootConfigA d`: $|\mathcal{V}_{d+1}| = d(d + 1)$. -/
@[simp]
theorem ncard_sphereRootConfigA (d : ℕ) : (sphereRootConfigA d).ncard = d * (d + 1) := by
  let T := {p : Fin (d + 1) × Fin (d + 1) // p.1 ≠ p.2}
  let g : T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun p ↦ sphereRootVecA p.1.1 p.1.2 p.2
  have heq : sphereRootConfigA d = g '' Set.univ := by
    ext v
    simp [g, T, mem_sphereRootConfigA, Subtype.exists, Prod.exists]
  have hg_inj : Function.Injective g := by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ h
    obtain ⟨rfl, rfl⟩ := (sphereRootVecA_eq_sphereRootVecA_iff hij hkl).mp h
    rfl
  let S : Set (Fin (d + 1) × Fin (d + 1)) := {p | p.1 ≠ p.2}
  have hT : (Set.univ : Set T).ncard = S.ncard := by
    have hS : S = Subtype.val '' (Set.univ : Set T) := by
      ext p
      simp [S, T]
    rw [hS, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hroot : (rootConfigA (d + 1)).ncard = S.ncard := by
    have hr : rootConfigA (d + 1) =
        (fun p : Fin (d + 1) × Fin (d + 1) ↦ rootVecA p.1 p.2) '' S := by
      ext v
      simp [S, mem_rootConfigA, Prod.exists]
    have hinj : Set.InjOn (fun p : Fin (d + 1) × Fin (d + 1) ↦ rootVecA p.1 p.2) S := by
      rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl h
      obtain ⟨rfl, rfl⟩ := (rootVecA_eq_rootVecA_iff hij hkl).mp h
      rfl
    rw [hr, hinj.ncard_image]
  rw [heq, Set.ncard_image_of_injective _ hg_inj, hT, ← hroot, ncard_rootConfigA,
    Nat.add_sub_cancel, Nat.mul_comm]

end RootConfiguration

/-! ### 3. Directed-Triangle Characterization of Zero-Sum Root Triples -/

section DirectedTriangleEncoding

/-- Every directed `3`-cycle `u → v → w → u` gives a zero-sum triple of root vectors
`rootVecA u v + rootVecA v w + rootVecA w u = 0`. -/
@[simp]
theorem rootVecA_add_cyclic {q : ℕ} (u v w : Fin q) :
    rootVecA u v + rootVecA v w + rootVecA w u = 0 := by
  simp only [rootVecA_def, ← smul_add]
  have h0 : (EuclideanSpace.single u (1 : ℝ) - EuclideanSpace.single v 1) +
      (EuclideanSpace.single v 1 - EuclideanSpace.single w 1) +
      (EuclideanSpace.single w 1 - EuclideanSpace.single u 1) = 0 := by abel
  rw [h0, smul_zero]

private lemma directed_triangle_of_balance {q : ℕ} {a₁ b₁ a₂ b₂ a₃ b₃ : Fin q}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (h₃ : a₃ ≠ b₃)
    (hbal : ∀ t : Fin q,
      (if t = a₁ then (1 : ℝ) else 0) + (if t = a₂ then 1 else 0) + (if t = a₃ then 1 else 0) =
        (if t = b₁ then 1 else 0) + (if t = b₂ then 1 else 0) + (if t = b₃ then 1 else 0))
    (hb₁ : b₁ = a₂) :
    b₁ = a₂ ∧ b₂ = a₃ ∧ b₃ = a₁ ∧ a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₁ ≠ a₃ := by
  have ha₁_ne_a₂ : a₁ ≠ a₂ := hb₁ ▸ h₁
  have hb₂_ne_a₁ : b₂ ≠ a₁ := by
    intro heq
    have ha₃ := hbal a₃
    simp only [hb₁, heq, ↓reduceIte, h₃, add_zero] at ha₃
    linarith
  have hb₂ : b₂ = a₃ := by
    have h := hbal b₂
    simp only [hb₁, hb₂_ne_a₁, h₂.symm, ↓reduceIte, zero_add] at h
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    have hnonneg : (0 : ℝ) ≤ if b₂ = b₃ then 1 else 0 := by positivity
    linarith
  have ha₁_ne_a₃ : a₁ ≠ a₃ := hb₂ ▸ hb₂_ne_a₁.symm
  have ha₂_ne_a₃ : a₂ ≠ a₃ := hb₂ ▸ h₂
  have hb₃ : b₃ = a₁ := by
    have h := hbal a₁
    simp only [hb₁, hb₂, ↓reduceIte, ha₁_ne_a₂, ha₁_ne_a₃, add_zero, zero_add] at h
    by_contra hne
    have hne' : a₁ ≠ b₃ := fun heq ↦ hne heq.symm
    simp [hne'] at h
  exact ⟨hb₁, hb₂, hb₃, ha₁_ne_a₂, ha₂_ne_a₃, ha₁_ne_a₃⟩

/-- **Algebraic balance characterization of zero-sum triples in $\mathcal{V}_q$**: for three
loopless arcs `a₁ → b₁`, `a₂ → b₂`, `a₃ → b₃` in `Fin q`, the sum
`rootVecA a₁ b₁ + rootVecA a₂ b₂ + rootVecA a₃ b₃` vanishes if and only if the three arcs form a
directed triangle on three pairwise distinct vertices (either in cyclic order `(1, 2, 3)` or in
cyclic order `(1, 3, 2)`). -/
theorem rootVecA_add_eq_zero_iff {q : ℕ} {a₁ b₁ a₂ b₂ a₃ b₃ : Fin q}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (h₃ : a₃ ≠ b₃) :
    rootVecA a₁ b₁ + rootVecA a₂ b₂ + rootVecA a₃ b₃ = 0 ↔
      (b₁ = a₂ ∧ b₂ = a₃ ∧ b₃ = a₁ ∧ a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₁ ≠ a₃) ∨
        (b₁ = a₃ ∧ b₃ = a₂ ∧ b₂ = a₁ ∧ a₁ ≠ a₃ ∧ a₃ ≠ a₂ ∧ a₁ ≠ a₂) := by
  refine ⟨fun hsum ↦ ?_, ?_⟩
  · have hsqrt : 1 / Real.sqrt 2 ≠ 0 := one_div_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hbal : ∀ t : Fin q,
        (if t = a₁ then (1 : ℝ) else 0) + (if t = a₂ then 1 else 0) + (if t = a₃ then 1 else 0) =
          (if t = b₁ then 1 else 0) + (if t = b₂ then 1 else 0) + (if t = b₃ then 1 else 0) := by
      intro t
      have ht := congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v t) hsum
      simp only [PiLp.add_apply, PiLp.zero_apply, rootVecA_apply] at ht
      have ht' : (1 / Real.sqrt 2) *
          (((if t = a₁ then (1 : ℝ) else 0) + (if t = a₂ then 1 else 0) +
              (if t = a₃ then 1 else 0)) -
            ((if t = b₁ then 1 else 0) + (if t = b₂ then 1 else 0) +
              (if t = b₃ then 1 else 0))) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht').resolve_left hsqrt)
    have hb₁_or : b₁ = a₂ ∨ b₁ = a₃ := by
      have h := hbal b₁
      simp only [h₁.symm, ↓reduceIte, zero_add] at h
      by_contra hno
      push Not at hno
      simp only [hno.1, hno.2, ↓reduceIte, add_zero] at h
      have hnonneg : (0 : ℝ) ≤ (if b₁ = b₂ then 1 else 0) + (if b₁ = b₃ then 1 else 0) := by
        positivity
      linarith
    rcases hb₁_or with hb₁ | hb₁
    · exact Or.inl (directed_triangle_of_balance h₁ h₂ h₃ hbal hb₁)
    · have hbal' : ∀ t : Fin q,
          (if t = a₁ then (1 : ℝ) else 0) + (if t = a₃ then 1 else 0) +
              (if t = a₂ then 1 else 0) =
            (if t = b₁ then 1 else 0) + (if t = b₃ then 1 else 0) +
              (if t = b₂ then 1 else 0) := fun t ↦ by linarith [hbal t]
      exact Or.inr (directed_triangle_of_balance h₁ h₃ h₂ hbal' hb₁)
  · rintro (⟨hb₁, hb₂, hb₃, -, -, -⟩ | ⟨hb₁, hb₃, hb₂, -, -, -⟩)
    · rw [hb₁, hb₂, hb₃]
      exact rootVecA_add_cyclic a₁ a₂ a₃
    · rw [hb₁, hb₂, hb₃, add_right_comm]
      exact rootVecA_add_cyclic a₁ a₃ a₂

/-- Addition of lifted spherical root vectors vanishes if and only if addition of the underlying
`rootVecA` vectors vanishes. -/
theorem sphereRootVecA_add_eq_zero_iff {d : ℕ} {a₁ b₁ a₂ b₂ a₃ b₃ : Fin (d + 1)}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (h₃ : a₃ ≠ b₃) :
    (sphereRootVecA a₁ b₁ h₁ : EuclideanSpace ℝ (Fin d)) +
        (sphereRootVecA a₂ b₂ h₂ : EuclideanSpace ℝ (Fin d)) +
        (sphereRootVecA a₃ b₃ h₃ : EuclideanSpace ℝ (Fin d)) = 0 ↔
      rootVecA a₁ b₁ + rootVecA a₂ b₂ + rootVecA a₃ b₃ = 0 := by
  simp only [coe_sphereRootVecA, ← map_add]
  rw [LinearIsometryEquiv.map_eq_zero_iff]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- Every directed `3`-cycle `u → v → w → u` gives a zero-sum triple of spherical root vectors. -/
theorem sphereRootVecA_add_cyclic {d : ℕ} {u v w : Fin (d + 1)}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    (sphereRootVecA u v huv : EuclideanSpace ℝ (Fin d)) +
        (sphereRootVecA v w hvw : EuclideanSpace ℝ (Fin d)) +
        (sphereRootVecA w u hwu : EuclideanSpace ℝ (Fin d)) = 0 :=
  (sphereRootVecA_add_eq_zero_iff huv hvw hwu).mpr (rootVecA_add_cyclic u v w)

/-- Directed-triangle characterization of zero-sum triples among lifted spherical root vectors
`sphereRootVecA`. -/
theorem sphereRootVecA_add_eq_zero_iff_directedTriangle {d : ℕ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : Fin (d + 1)} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (h₃ : a₃ ≠ b₃) :
    (sphereRootVecA a₁ b₁ h₁ : EuclideanSpace ℝ (Fin d)) +
        (sphereRootVecA a₂ b₂ h₂ : EuclideanSpace ℝ (Fin d)) +
        (sphereRootVecA a₃ b₃ h₃ : EuclideanSpace ℝ (Fin d)) = 0 ↔
      (b₁ = a₂ ∧ b₂ = a₃ ∧ b₃ = a₁ ∧ a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₁ ≠ a₃) ∨
        (b₁ = a₃ ∧ b₃ = a₂ ∧ b₂ = a₁ ∧ a₁ ≠ a₃ ∧ a₃ ≠ a₂ ∧ a₁ ≠ a₂) :=
  (sphereRootVecA_add_eq_zero_iff h₁ h₂ h₃).trans (rootVecA_add_eq_zero_iff h₁ h₂ h₃)

/-- The loopless spanning subdigraph of the complete digraph on `Fin q` selecting ordered pairs
`(i, j)` with `i ≠ j ∧ P i j`. -/
def arcDigraph {q : ℕ} (P : Fin q → Fin q → Prop) : Digraph (Fin q) where
  Adj i j := i ≠ j ∧ P i j

/-- Definitional unfolding of `arcDigraph`. -/
theorem arcDigraph_def {q : ℕ} (P : Fin q → Fin q → Prop) :
    arcDigraph P = ⟨fun i j ↦ i ≠ j ∧ P i j⟩ := by
  rfl

/-- Adjacency in `arcDigraph P` is `i ≠ j ∧ P i j`. -/
@[simp, grind =]
theorem arcDigraph_adj {q : ℕ} (P : Fin q → Fin q → Prop) (i j : Fin q) :
    (arcDigraph P).Adj i j ↔ i ≠ j ∧ P i j :=
  Iff.rfl

/-- `arcDigraph P` is loopless for every relation `P`. -/
@[simp]
theorem isLoopless_arcDigraph {q : ℕ} (P : Fin q → Fin q → Prop) :
    (arcDigraph P).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- Three selected root vectors in `{rootVecA i j | i ≠ j ∧ P i j}` sum to zero if and only if
`arcDigraph P` contains a cyclic triangle (`Digraph.IsCyclicTriangle`). -/
theorem exists_zeroSum_rootVecA_iff_exists_isCyclicTriangle {q : ℕ} (P : Fin q → Fin q → Prop) :
    (∃ x ∈ { rootVecA i j | (i : Fin q) (j : Fin q) (_ : i ≠ j) (_ : P i j) },
      ∃ y ∈ { rootVecA i j | (i : Fin q) (j : Fin q) (_ : i ≠ j) (_ : P i j) },
        ∃ z ∈ { rootVecA i j | (i : Fin q) (j : Fin q) (_ : i ≠ j) (_ : P i j) },
          x + y + z = 0) ↔
      ∃ C : Set (Fin q), (arcDigraph P).IsCyclicTriangle C := by
  constructor
  · rintro ⟨_, ⟨a₁, b₁, h₁, hp₁, rfl⟩, _, ⟨a₂, b₂, h₂, hp₂, rfl⟩, _, ⟨a₃, b₃, h₃, hp₃, rfl⟩,
        hsum⟩
    rcases (rootVecA_add_eq_zero_iff h₁ h₂ h₃).mp hsum with
      ⟨hb₁, hb₂, hb₃, h12, h23, h13⟩ | ⟨hb₁, hb₃, hb₂, h13, h32, h12⟩
    · exact ⟨{a₁, a₂, a₃}, a₁, a₂, a₃, h12, h23, h13, rfl,
        ⟨h12, hb₁ ▸ hp₁⟩, ⟨h23, hb₂ ▸ hp₂⟩, ⟨h13.symm, hb₃ ▸ hp₃⟩⟩
    · exact ⟨{a₁, a₃, a₂}, a₁, a₃, a₂, h13, h32, h12, rfl,
        ⟨h13, hb₁ ▸ hp₁⟩, ⟨h32, hb₃ ▸ hp₃⟩, ⟨h12.symm, hb₂ ▸ hp₂⟩⟩
  · rintro ⟨_, u, v, w, huv, hvw, huw, rfl, ⟨-, hp_uv⟩, ⟨-, hp_vw⟩, ⟨hwu, hp_wu⟩⟩
    exact ⟨rootVecA u v, ⟨u, v, huv, hp_uv, rfl⟩,
      rootVecA v w, ⟨v, w, hvw, hp_vw, rfl⟩,
      rootVecA w u, ⟨w, u, hwu, hp_wu, rfl⟩,
      rootVecA_add_cyclic u v w⟩

/-- The root subset `{rootVecA i j | i ≠ j ∧ P i j}` is zero-sum-free if and only if
`arcDigraph P` contains no cyclic triangle. -/
theorem isZeroSumFree_rootVecA_setOf_iff {q : ℕ} (P : Fin q → Fin q → Prop) :
    IsZeroSumFree { rootVecA i j | (i : Fin q) (j : Fin q) (_ : i ≠ j) (_ : P i j) } ↔
      ¬ ∃ C : Set (Fin q), (arcDigraph P).IsCyclicTriangle C := by
  rw [← exists_zeroSum_rootVecA_iff_exists_isCyclicTriangle, isZeroSumFree_iff]
  push Not
  rfl

/-- Isometric spherical counterpart of `exists_zeroSum_rootVecA_iff_exists_isCyclicTriangle`:
three selected spherical root vectors in `{sphereRootVecA i j hij | i ≠ j ∧ P i j}` sum to zero in
`EuclideanSpace ℝ (Fin d)` if and only if `arcDigraph P` contains a cyclic triangle. -/
theorem exists_zeroSum_sphereRootVecA_iff_exists_isCyclicTriangle {d : ℕ}
    (P : Fin (d + 1) → Fin (d + 1) → Prop) :
    (∃ x ∈ { sphereRootVecA i j hij |
        (i : Fin (d + 1)) (j : Fin (d + 1)) (hij : i ≠ j) (_ : P i j) },
      ∃ y ∈ { sphereRootVecA i j hij |
          (i : Fin (d + 1)) (j : Fin (d + 1)) (hij : i ≠ j) (_ : P i j) },
        ∃ z ∈ { sphereRootVecA i j hij |
            (i : Fin (d + 1)) (j : Fin (d + 1)) (hij : i ≠ j) (_ : P i j) },
          (x : EuclideanSpace ℝ (Fin d)) + (y : EuclideanSpace ℝ (Fin d)) +
            (z : EuclideanSpace ℝ (Fin d)) = 0) ↔
      ∃ C : Set (Fin (d + 1)), (arcDigraph P).IsCyclicTriangle C := by
  rw [← exists_zeroSum_rootVecA_iff_exists_isCyclicTriangle]
  constructor
  · rintro ⟨_, ⟨a₁, b₁, h₁, hp₁, rfl⟩, _, ⟨a₂, b₂, h₂, hp₂, rfl⟩, _, ⟨a₃, b₃, h₃, hp₃, rfl⟩,
        hsum⟩
    exact ⟨rootVecA a₁ b₁, ⟨a₁, b₁, h₁, hp₁, rfl⟩,
      rootVecA a₂ b₂, ⟨a₂, b₂, h₂, hp₂, rfl⟩,
      rootVecA a₃ b₃, ⟨a₃, b₃, h₃, hp₃, rfl⟩,
      (sphereRootVecA_add_eq_zero_iff h₁ h₂ h₃).mp hsum⟩
  · rintro ⟨_, ⟨a₁, b₁, h₁, hp₁, rfl⟩, _, ⟨a₂, b₂, h₂, hp₂, rfl⟩, _, ⟨a₃, b₃, h₃, hp₃, rfl⟩,
        hsum⟩
    exact ⟨sphereRootVecA a₁ b₁ h₁, ⟨a₁, b₁, h₁, hp₁, rfl⟩,
      sphereRootVecA a₂ b₂ h₂, ⟨a₂, b₂, h₂, hp₂, rfl⟩,
      sphereRootVecA a₃ b₃ h₃, ⟨a₃, b₃, h₃, hp₃, rfl⟩,
      (sphereRootVecA_add_eq_zero_iff h₁ h₂ h₃).mpr hsum⟩

/-- The spherical root subset `{sphereRootVecA i j hij | i ≠ j ∧ P i j}` satisfies
`IsZeroSumFreeSphere` if and only if `arcDigraph P` contains no cyclic triangle. -/
theorem isZeroSumFreeSphere_sphereRootVecA_setOf_iff {d : ℕ}
    (P : Fin (d + 1) → Fin (d + 1) → Prop) :
    IsZeroSumFreeSphere
        { sphereRootVecA i j hij |
          (i : Fin (d + 1)) (j : Fin (d + 1)) (hij : i ≠ j) (_ : P i j) } ↔
      ¬ ∃ C : Set (Fin (d + 1)), (arcDigraph P).IsCyclicTriangle C := by
  rw [← exists_zeroSum_sphereRootVecA_iff_exists_isCyclicTriangle, isZeroSumFreeSphere_iff]
  push Not
  rfl

/-- For any zero-sum-free spherical subset `B` of `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`,
the arc digraph recording which spherical roots `sphereRootVecA i j hij` lie in `B` contains no
cyclic triangle. -/
theorem not_exists_isCyclicTriangle_arcDigraph_of_isZeroSumFreeSphere {d : ℕ}
    {B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hB : IsZeroSumFreeSphere B) :
    ¬ ∃ C : Set (Fin (d + 1)),
      (arcDigraph fun i j : Fin (d + 1) ↦
        ∃ hij : i ≠ j, sphereRootVecA i j hij ∈ B).IsCyclicTriangle C := by
  rw [← isZeroSumFreeSphere_sphereRootVecA_setOf_iff]
  refine hB.mono ?_
  rintro _ ⟨i, j, hij, ⟨_, hmem⟩, rfl⟩
  exact hmem

end DirectedTriangleEncoding

end Papers.arxiv_2607_05099
