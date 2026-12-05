module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "Diameter-Ramsey triangles
   below the $135^\circ$ threshold", arXiv:2604.22090, https://arxiv.org/abs/2604.22090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sort

/-!
# Weighted Subset Configurations and the Ordered Overlap Form

This module formalizes the first part of Section 2 of Yaping Mao, *Diameter-Ramsey triangles below
the $135^\circ$ threshold* (`arXiv:2604.22090`), establishing the ordered overlap form on
$k$-element subsets of linearly ordered sets and the Euclidean weighted $k$-subset model in
$\mathbb{R}^n$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_22090.orderedOverlapForm`: the ordered overlap form
  $\mu_\alpha(U, V) = \sum_{u_s = v_t} \alpha_s \alpha_t$ of two $k$-subsets $U, V$ of a
  linearly ordered type $\Omega$, together with symmetry, diagonal evaluation, non-negativity,
  disjointness vanishing, and order-embedding invariance (`mapKSubset`,
  `orderedOverlapForm_map_orderEmbedding`, `orderedOverlapForm_of_orderEmbedding`,
  `orderedOverlapForm_of_orderEmbedding_comp`).
- `Papers.arxiv_2604_22090.weightedSubsetVec`: the Euclidean vector
  $x_I = \sum_{j=1}^k \alpha_j e_{i_j} \in \mathbb{R}^n$ associated to a $k$-subset
  $I \subseteq \mathrm{Fin}\ n$.
- `Papers.arxiv_2604_22090.weightedSubsetConfig`: the finite Euclidean configuration
  $X_\alpha(n) = \{x_I : I \in \binom{[n]}{k}\} \subseteq \mathbb{R}^n$.
- `Papers.arxiv_2604_22090.inner_weightedSubsetVec`: the inner-product identity
  $\langle x_I, x_J \rangle = \mu_\alpha(I, J)$.
- `Papers.arxiv_2604_22090.diam_weightedSubsetConfig` and
  `Papers.arxiv_2604_22090.lem_model`: the diameter formula
  $\mathrm{diam}(X_\alpha(n)) = \sqrt{2 \sum_{j=1}^k \alpha_j^2}$ for $n \ge 2k$ when
  $\alpha_j \ge 0$ and $\sum_{j=1}^k \alpha_j^2 > 0$.

## Source correspondence

- Equation (1) (`diameter_ramsey_triangles_below_135_revised.tex`, lines 96–105):
  `orderedOverlapForm`.
- Lemma 2.1 and Equation (2) (`diameter_ramsey_triangles_below_135_revised.tex`, lines 107–133):
  `weightedSubsetVec`, `weightedSubsetConfig`, `inner_weightedSubsetVec`,
  `norm_sq_weightedSubsetVec`, `dist_sq_weightedSubsetVec`, `diam_weightedSubsetConfig`, and
  `lem_model`.
-/

public section

namespace Papers.arxiv_2604_22090

open scoped InnerProductSpace

/-! ### Ordered overlap form on `k`-subsets of a linearly ordered set -/

/-- The ordered overlap form `\mu_\alpha(U, V) = \sum_{u_s = v_t} \alpha_s \alpha_t` of two
`k`-element subsets `U, V` of a linearly ordered type `\Omega` with respect to a coefficient
vector `\alpha : Fin k \to \mathbb{R}`. -/
noncomputable def orderedOverlapForm {Ω : Type*} [LinearOrder Ω] {k : ℕ} (α : Fin k → ℝ)
    (U V : {S : Finset Ω // S.card = k}) : ℝ :=
  ∑ s : Fin k, ∑ t : Fin k,
    if U.1.orderEmbOfFin U.2 s = V.1.orderEmbOfFin V.2 t then α s * α t else 0

theorem orderedOverlapForm_def {Ω : Type*} [LinearOrder Ω] {k : ℕ} (α : Fin k → ℝ) :
    orderedOverlapForm (Ω := Ω) α = fun U V ↦ ∑ s : Fin k, ∑ t : Fin k,
      if U.1.orderEmbOfFin U.2 s = V.1.orderEmbOfFin V.2 t then α s * α t else 0 := by rfl

@[simp, grind =]
theorem orderedOverlapForm_apply {Ω : Type*} [LinearOrder Ω] {k : ℕ} (α : Fin k → ℝ)
    (U V : {S : Finset Ω // S.card = k}) :
    orderedOverlapForm α U V = ∑ s : Fin k, ∑ t : Fin k,
      if U.1.orderEmbOfFin U.2 s = V.1.orderEmbOfFin V.2 t then α s * α t else 0 := by rfl

/-- The ordered overlap form is symmetric in its two `k`-subset arguments. -/
theorem orderedOverlapForm_comm {Ω : Type*} [LinearOrder Ω] {k : ℕ} (α : Fin k → ℝ)
    (U V : {S : Finset Ω // S.card = k}) :
    orderedOverlapForm α U V = orderedOverlapForm α V U := by
  rw [orderedOverlapForm_apply, orderedOverlapForm_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : U.1.orderEmbOfFin U.2 t = V.1.orderEmbOfFin V.2 s
  · simp only [h, ↓reduceIte, mul_comm]
  · have h' : V.1.orderEmbOfFin V.2 s ≠ U.1.orderEmbOfFin U.2 t := Ne.symm h
    simp [h, h']

/-- On the diagonal `U = V`, the ordered overlap form equals `\sum_j \alpha_j^2`. -/
theorem orderedOverlapForm_self {Ω : Type*} [LinearOrder Ω] {k : ℕ} (α : Fin k → ℝ)
    (U : {S : Finset Ω // S.card = k}) :
    orderedOverlapForm α U U = ∑ j : Fin k, α j ^ 2 := by
  rw [orderedOverlapForm_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hinj : ∀ t : Fin k,
      (U.1.orderEmbOfFin U.2 s = U.1.orderEmbOfFin U.2 t) ↔ s = t :=
    fun t ↦ (U.1.orderEmbOfFin U.2).injective.eq_iff
  simp [hinj, sq]

/-- When all coefficients `\alpha_j` are non-negative, the ordered overlap form is non-negative. -/
theorem orderedOverlapForm_nonneg {Ω : Type*} [LinearOrder Ω] {k : ℕ} {α : Fin k → ℝ}
    (hα : ∀ j, 0 ≤ α j) (U V : {S : Finset Ω // S.card = k}) :
    0 ≤ orderedOverlapForm α U V := by
  rw [orderedOverlapForm_apply]
  refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hα s) (hα t)
  · exact le_rfl

/-- Disjoint `k`-subsets have zero ordered overlap form for every coefficient vector `\alpha`. -/
theorem orderedOverlapForm_eq_zero_of_disjoint {Ω : Type*} [LinearOrder Ω] {k : ℕ}
    (α : Fin k → ℝ) {U V : {S : Finset Ω // S.card = k}} (hdisj : Disjoint U.1 V.1) :
    orderedOverlapForm α U V = 0 := by
  rw [orderedOverlapForm_apply]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
  split_ifs with h
  · exfalso
    exact Finset.disjoint_left.mp hdisj (Finset.orderEmbOfFin_mem U.1 U.2 s)
      (h ▸ Finset.orderEmbOfFin_mem V.1 V.2 t)
  · rfl

/-! ### Transport of `k`-subsets and order-embedding invariance -/

/-- Transport a `k`-element finite subset along an injection
`f : \Omega \hookrightarrow \Omega'`. -/
def mapKSubset {Ω Ω' : Type*} (f : Ω ↪ Ω') {k : ℕ}
    (U : {S : Finset Ω // S.card = k}) : {S : Finset Ω' // S.card = k} :=
  ⟨U.1.map f, (Finset.card_map f).trans U.2⟩

theorem mapKSubset_def {Ω Ω' : Type*} (f : Ω ↪ Ω') {k : ℕ} :
    mapKSubset f (k := k) = fun U ↦ ⟨U.1.map f, (Finset.card_map f).trans U.2⟩ := by rfl

@[simp, grind =]
theorem coe_mapKSubset {Ω Ω' : Type*} (f : Ω ↪ Ω') {k : ℕ}
    (U : {S : Finset Ω // S.card = k}) :
    (mapKSubset f U).1 = U.1.map f := by rfl

private theorem orderEmbOfFin_map_orderEmbedding {Ω Ω' : Type*} [LinearOrder Ω] [LinearOrder Ω']
    (φ : Ω ↪o Ω') {k : ℕ} (U : {S : Finset Ω // S.card = k}) :
    (mapKSubset φ.toEmbedding U).1.orderEmbOfFin (mapKSubset φ.toEmbedding U).2 =
      (U.1.orderEmbOfFin U.2).trans φ := by
  symm
  refine Finset.orderEmbOfFin_unique' (mapKSubset φ.toEmbedding U).2 fun s ↦ ?_
  rw [coe_mapKSubset, Finset.mem_map]
  exact ⟨U.1.orderEmbOfFin U.2 s, Finset.orderEmbOfFin_mem U.1 U.2 s, rfl⟩

/-- The ordered overlap form is invariant under any order embedding
`\varphi : \Omega \hookrightarrow_o \Omega'`. -/
theorem orderedOverlapForm_map_orderEmbedding {Ω Ω' : Type*} [LinearOrder Ω] [LinearOrder Ω']
    (φ : Ω ↪o Ω') {k : ℕ} (α : Fin k → ℝ) (U V : {S : Finset Ω // S.card = k}) :
    orderedOverlapForm α (mapKSubset φ.toEmbedding U) (mapKSubset φ.toEmbedding V) =
      orderedOverlapForm α U V := by
  rw [orderedOverlapForm_apply, orderedOverlapForm_apply,
    orderEmbOfFin_map_orderEmbedding, orderEmbOfFin_map_orderEmbedding]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp [φ.injective.eq_iff]

private theorem orderEmbOfFin_univ_map_orderEmbedding_apply {ι Ω : Type*} [Fintype ι]
    [LinearOrder ι] [LinearOrder Ω] {k : ℕ} (hk : Fintype.card ι = k) (f : ι ↪o Ω)
    (hcard : (Finset.univ.map f.toEmbedding).card = k) (x : Fin k) :
    (Finset.univ.map f.toEmbedding).orderEmbOfFin hcard x =
      f (Fintype.orderIsoFinOfCardEq ι hk x) := by
  have h : (Finset.univ.map f.toEmbedding).orderEmbOfFin hcard =
      (Fintype.orderIsoFinOfCardEq ι hk).toOrderEmbedding.trans f := by
    symm
    refine Finset.orderEmbOfFin_unique' hcard fun y ↦ ?_
    rw [Finset.mem_map]
    exact ⟨Fintype.orderIsoFinOfCardEq ι hk y, Finset.mem_univ _, rfl⟩
  exact DFunLike.congr_fun h x

/-- Explicit evaluation of the ordered overlap form for images of two order embeddings
`f, g : \iota \hookrightarrow_o \Omega` from a finite linearly ordered index type `\iota` of
cardinality `k`. -/
theorem orderedOverlapForm_of_orderEmbedding {ι Ω : Type*} [Fintype ι] [LinearOrder ι]
    [LinearOrder Ω] {k : ℕ} (hk : Fintype.card ι = k) (α : Fin k → ℝ) (f g : ι ↪o Ω) :
    orderedOverlapForm α
      ⟨Finset.univ.map f.toEmbedding, (Finset.card_map _).trans (Finset.card_univ.trans hk)⟩
      ⟨Finset.univ.map g.toEmbedding, (Finset.card_map _).trans (Finset.card_univ.trans hk)⟩ =
      ∑ s : ι, ∑ t : ι,
        if f s = g t then
          α ((Fintype.orderIsoFinOfCardEq ι hk).symm s) *
            α ((Fintype.orderIsoFinOfCardEq ι hk).symm t)
        else 0 := by
  let e : Fin k ≃o ι := Fintype.orderIsoFinOfCardEq ι hk
  rw [orderedOverlapForm_apply]
  have hsum :
      (∑ x : Fin k, ∑ y : Fin k,
        if (Finset.univ.map f.toEmbedding).orderEmbOfFin
              ((Finset.card_map _).trans (Finset.card_univ.trans hk)) x =
            (Finset.univ.map g.toEmbedding).orderEmbOfFin
              ((Finset.card_map _).trans (Finset.card_univ.trans hk)) y
        then α x * α y else 0) =
      ∑ x : Fin k, ∑ y : Fin k,
        if f (e x) = g (e y) then α (e.symm (e x)) * α (e.symm (e y)) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [orderEmbOfFin_univ_map_orderEmbedding_apply hk f _ x,
      orderEmbOfFin_univ_map_orderEmbedding_apply hk g _ y]
    simp [e]
  rw [hsum]
  refine (e.toEquiv.sum_comp
    (fun s ↦ ∑ y : Fin k, if f s = g (e y) then α (e.symm s) * α (e.symm (e y)) else 0)).trans ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact e.toEquiv.sum_comp
    (fun t ↦ if f s = g t then α (e.symm s) * α (e.symm t) else 0)

/-- Specialization of `orderedOverlapForm_of_orderEmbedding` when the coefficient vector on
`Fin k` is pulled back from an `\iota`-indexed family `\beta : \iota \to \mathbb{R}` via
`Fintype.orderIsoFinOfCardEq`. -/
theorem orderedOverlapForm_of_orderEmbedding_comp {ι Ω : Type*} [Fintype ι] [LinearOrder ι]
    [LinearOrder Ω] {k : ℕ} (hk : Fintype.card ι = k) (β : ι → ℝ) (f g : ι ↪o Ω) :
    orderedOverlapForm (fun j ↦ β (Fintype.orderIsoFinOfCardEq ι hk j))
      ⟨Finset.univ.map f.toEmbedding, (Finset.card_map _).trans (Finset.card_univ.trans hk)⟩
      ⟨Finset.univ.map g.toEmbedding, (Finset.card_map _).trans (Finset.card_univ.trans hk)⟩ =
      ∑ s : ι, ∑ t : ι, if f s = g t then β s * β t else 0 := by
  rw [orderedOverlapForm_of_orderEmbedding hk]
  simp

/-- Canonical order embedding from a finite linearly ordered type `\Omega` onto a finite subset
`S` of a linearly ordered type `\alpha` having the same cardinality as `\Omega`. -/
noncomputable def orderEmbeddingOfFinsetCardEq {Ω α : Type*} [Fintype Ω] [LinearOrder Ω]
    [LinearOrder α] (S : Finset α) (hS : S.card = Fintype.card Ω) : Ω ↪o α :=
  (Fintype.orderIsoFinOfCardEq Ω rfl).symm.toOrderEmbedding.trans (S.orderEmbOfFin hS)

theorem orderEmbeddingOfFinsetCardEq_def {Ω α : Type*} [Fintype Ω] [LinearOrder Ω]
    [LinearOrder α] (S : Finset α) (hS : S.card = Fintype.card Ω) :
    orderEmbeddingOfFinsetCardEq S hS =
      (Fintype.orderIsoFinOfCardEq Ω rfl).symm.toOrderEmbedding.trans (S.orderEmbOfFin hS) := by
  rfl

@[simp]
theorem orderEmbeddingOfFinsetCardEq_mem {Ω α : Type*} [Fintype Ω] [LinearOrder Ω]
    [LinearOrder α] (S : Finset α) (hS : S.card = Fintype.card Ω) (x : Ω) :
    orderEmbeddingOfFinsetCardEq S hS x ∈ S := by
  exact Finset.orderEmbOfFin_mem S hS ((Fintype.orderIsoFinOfCardEq Ω rfl).symm x)

/-- Transporting any `k`-subset of `\Omega` along `orderEmbeddingOfFinsetCardEq S hS` produces a
`k`-subset contained in `S`. -/
theorem mapKSubset_orderEmbeddingOfFinsetCardEq_subset {Ω α : Type*} [Fintype Ω] [LinearOrder Ω]
    [LinearOrder α] (S : Finset α) (hS : S.card = Fintype.card Ω) {k : ℕ}
    (U : {T : Finset Ω // T.card = k}) :
    (mapKSubset (orderEmbeddingOfFinsetCardEq S hS).toEmbedding U).1 ⊆ S := by
  intro y hy
  rw [coe_mapKSubset, Finset.mem_map] at hy
  rcases hy with ⟨x, _, rfl⟩
  exact orderEmbeddingOfFinsetCardEq_mem S hS x

/-! ### Weighted `k`-subset vectors and configurations in `\mathbb{R}^n` -/

/-- The weighted `k`-subset vector `x_I = \sum_{j=1}^k \alpha_j e_{i_j} \in \mathbb{R}^n`
associated to `I \in \binom{[n]}{k}`, where `[n]` is represented by `Fin n` with its standard
linear order and `e_m` is the standard orthonormal basis vector `EuclideanSpace.single m 1`. -/
noncomputable def weightedSubsetVec {k n : ℕ} (α : Fin k → ℝ)
    (I : {S : Finset (Fin n) // S.card = k}) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin k, α j • EuclideanSpace.single (I.1.orderEmbOfFin I.2 j) (1 : ℝ)

theorem weightedSubsetVec_def {k n : ℕ} (α : Fin k → ℝ) :
    weightedSubsetVec (n := n) α = fun I ↦
      ∑ j : Fin k, α j • EuclideanSpace.single (I.1.orderEmbOfFin I.2 j) (1 : ℝ) := by rfl

theorem weightedSubsetVec_eq_sum {k n : ℕ} (α : Fin k → ℝ)
    (I : {S : Finset (Fin n) // S.card = k}) :
    weightedSubsetVec α I =
      ∑ j : Fin k, α j • EuclideanSpace.single (I.1.orderEmbOfFin I.2 j) (1 : ℝ) := by rfl

/-- The finite Euclidean configuration `X_\alpha(n) = \{x_I : I \in \binom{[n]}{k}\}` in
`\mathbb{R}^n`. -/
noncomputable def weightedSubsetConfig {k : ℕ} (α : Fin k → ℝ) (n : ℕ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  have := Classical.decEq (EuclideanSpace ℝ (Fin n))
  Finset.univ.image (weightedSubsetVec α (n := n))

theorem weightedSubsetConfig_def {k : ℕ} (α : Fin k → ℝ) :
    weightedSubsetConfig α = fun n ↦
      have := Classical.decEq (EuclideanSpace ℝ (Fin n))
      Finset.univ.image (weightedSubsetVec α (n := n)) := by rfl

@[simp, grind =]
theorem mem_weightedSubsetConfig_iff {k n : ℕ} {α : Fin k → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ weightedSubsetConfig α n ↔
      ∃ I : {S : Finset (Fin n) // S.card = k}, weightedSubsetVec α I = x := by
  classical
  change x ∈ @Finset.image _ _ (Classical.decEq _) (weightedSubsetVec α (n := n)) Finset.univ ↔ _
  simp

/-- Every weighted `k`-subset vector `x_I` belongs to `X_\alpha(n)`. -/
theorem weightedSubsetVec_mem_weightedSubsetConfig {k n : ℕ} (α : Fin k → ℝ)
    (I : {S : Finset (Fin n) // S.card = k}) :
    weightedSubsetVec α I ∈ weightedSubsetConfig α n :=
  mem_weightedSubsetConfig_iff.mpr ⟨I, rfl⟩

/-- The Euclidean inner product of two weighted `k`-subset vectors `x_I` and `x_J` equals their
ordered overlap form `\mu_\alpha(I, J)`. -/
theorem inner_weightedSubsetVec {k n : ℕ} (α : Fin k → ℝ)
    (I J : {S : Finset (Fin n) // S.card = k}) :
    ⟪weightedSubsetVec α I, weightedSubsetVec α J⟫_ℝ = orderedOverlapForm α I J := by
  rw [weightedSubsetVec_eq_sum, weightedSubsetVec_eq_sum, orderedOverlapForm_apply, sum_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have horth := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n))
    (I.1.orderEmbOfFin I.2 s) (J.1.orderEmbOfFin J.2 t)
  rw [real_inner_smul_left, real_inner_smul_right, horth]
  split_ifs <;> ring

/-- Every weighted `k`-subset vector `x_I` has squared Euclidean norm `\sum_j \alpha_j^2`. -/
theorem norm_sq_weightedSubsetVec {k n : ℕ} (α : Fin k → ℝ)
    (I : {S : Finset (Fin n) // S.card = k}) :
    ‖weightedSubsetVec α I‖ ^ 2 = ∑ j : Fin k, α j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_weightedSubsetVec, orderedOverlapForm_self]

/-- Squared Euclidean distance between two weighted `k`-subset vectors `x_I` and `x_J` in terms of
`\sum_j \alpha_j^2` and the ordered overlap form `\mu_\alpha(I, J)`. -/
theorem dist_sq_weightedSubsetVec {k n : ℕ} (α : Fin k → ℝ)
    (I J : {S : Finset (Fin n) // S.card = k}) :
    dist (weightedSubsetVec α I) (weightedSubsetVec α J) ^ 2 =
      2 * (∑ j : Fin k, α j ^ 2) - 2 * orderedOverlapForm α I J := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_sq_weightedSubsetVec, norm_sq_weightedSubsetVec,
    inner_weightedSubsetVec]
  ring

/-- Euclidean distance between two weighted `k`-subset vectors `x_I` and `x_J`. -/
theorem dist_weightedSubsetVec {k n : ℕ} (α : Fin k → ℝ)
    (I J : {S : Finset (Fin n) // S.card = k}) :
    dist (weightedSubsetVec α I) (weightedSubsetVec α J) =
      √(2 * (∑ j : Fin k, α j ^ 2) - 2 * orderedOverlapForm α I J) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_weightedSubsetVec]

/-- Inner product of weighted `k`-subset vectors transported from an ordered set `\Omega` into
`Fin n` along an order embedding `\varphi : \Omega \hookrightarrow_o Fin n`. -/
theorem inner_weightedSubsetVec_map_orderEmbedding {Ω : Type*} [LinearOrder Ω] {k n : ℕ}
    (φ : Ω ↪o Fin n) (α : Fin k → ℝ) (U V : {S : Finset Ω // S.card = k}) :
    ⟪weightedSubsetVec α (mapKSubset φ.toEmbedding U),
      weightedSubsetVec α (mapKSubset φ.toEmbedding V)⟫_ℝ = orderedOverlapForm α U V := by
  rw [inner_weightedSubsetVec, orderedOverlapForm_map_orderEmbedding]

/-- Squared distance between weighted `k`-subset vectors transported from an ordered set `\Omega`
into `Fin n` along an order embedding `\varphi : \Omega \hookrightarrow_o Fin n`. -/
theorem dist_sq_weightedSubsetVec_map_orderEmbedding {Ω : Type*} [LinearOrder Ω] {k n : ℕ}
    (φ : Ω ↪o Fin n) (α : Fin k → ℝ) (U V : {S : Finset Ω // S.card = k}) :
    dist (weightedSubsetVec α (mapKSubset φ.toEmbedding U))
        (weightedSubsetVec α (mapKSubset φ.toEmbedding V)) ^ 2 =
      2 * (∑ j : Fin k, α j ^ 2) - 2 * orderedOverlapForm α U V := by
  rw [dist_sq_weightedSubsetVec, orderedOverlapForm_map_orderEmbedding]

/-- Distance between weighted `k`-subset vectors transported from an ordered set `\Omega` into
`Fin n` along an order embedding `\varphi : \Omega \hookrightarrow_o Fin n`. -/
theorem dist_weightedSubsetVec_map_orderEmbedding {Ω : Type*} [LinearOrder Ω] {k n : ℕ}
    (φ : Ω ↪o Fin n) (α : Fin k → ℝ) (U V : {S : Finset Ω // S.card = k}) :
    dist (weightedSubsetVec α (mapKSubset φ.toEmbedding U))
        (weightedSubsetVec α (mapKSubset φ.toEmbedding V)) =
      √(2 * (∑ j : Fin k, α j ^ 2) - 2 * orderedOverlapForm α U V) := by
  rw [dist_weightedSubsetVec, orderedOverlapForm_map_orderEmbedding]

/-- Whenever `X_\alpha(n)` has non-negative coefficients `\alpha_j \ge 0` and admits at least one
pair of `k`-subsets `I, J` with zero ordered overlap `\mu_\alpha(I, J) = 0`, its Euclidean diameter
equals `\sqrt{2 \sum_j \alpha_j^2}`. -/
theorem diam_weightedSubsetConfig_of_exists_zero_overlap {k n : ℕ} {α : Fin k → ℝ}
    (hα : ∀ j, 0 ≤ α j)
    (hzero : ∃ I J : {S : Finset (Fin n) // S.card = k}, orderedOverlapForm α I J = 0) :
    Metric.diam (weightedSubsetConfig α n : Set (EuclideanSpace ℝ (Fin n))) =
      √(2 * ∑ j : Fin k, α j ^ 2) := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_
    intro x hx y hy
    rcases mem_weightedSubsetConfig_iff.mp hx with ⟨I, rfl⟩
    rcases mem_weightedSubsetConfig_iff.mp hy with ⟨J, rfl⟩
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_weightedSubsetVec]
    have hμ : 0 ≤ orderedOverlapForm α I J := orderedOverlapForm_nonneg hα I J
    linarith
  · rcases hzero with ⟨I, J, hIJ⟩
    have hdist : dist (weightedSubsetVec α I) (weightedSubsetVec α J) =
        √(2 * ∑ j : Fin k, α j ^ 2) := by
      rw [dist_weightedSubsetVec, hIJ, mul_zero, sub_zero]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (weightedSubsetConfig α n).finite_toSet.isBounded
      (weightedSubsetVec_mem_weightedSubsetConfig α I)
      (weightedSubsetVec_mem_weightedSubsetConfig α J)

private def firstKSubset {k n : ℕ} (hn : k ≤ n) : {S : Finset (Fin n) // S.card = k} :=
  ⟨Finset.univ.map ⟨fun j : Fin k ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩,
    (Finset.card_map _).trans (Finset.card_fin k)⟩

private def secondKSubset {k n : ℕ} (hn : 2 * k ≤ n) : {S : Finset (Fin n) // S.card = k} :=
  ⟨Finset.univ.map ⟨fun j : Fin k ↦ ⟨k + j.1, by omega⟩,
      fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩,
    (Finset.card_map _).trans (Finset.card_fin k)⟩

private theorem disjoint_firstKSubset_secondKSubset {k n : ℕ} (hn : 2 * k ≤ n) :
    Disjoint (firstKSubset (by omega : k ≤ n)).1 (secondKSubset hn).1 := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  dsimp [firstKSubset, secondKSubset] at hx₁ hx₂
  rw [Finset.mem_map] at hx₁ hx₂
  rcases hx₁ with ⟨i, _, rfl⟩
  rcases hx₂ with ⟨j, _, hj⟩
  have hval : k + j.1 = i.1 := congrArg Fin.val hj
  omega

/-- Whenever `k \le n`, the configuration `X_\alpha(n)` is nonempty. -/
theorem weightedSubsetConfig_nonempty {k n : ℕ} (α : Fin k → ℝ) (hn : k ≤ n) :
    (weightedSubsetConfig α n).Nonempty :=
  ⟨weightedSubsetVec α (firstKSubset hn),
    weightedSubsetVec_mem_weightedSubsetConfig α (firstKSubset hn)⟩

/-- When `\alpha_j \ge 0`, `L = \sum_{j=1}^k \alpha_j^2 > 0`, and `n \ge 2k`, the configuration
`X_\alpha(n)` has Euclidean diameter `\sqrt{2L}`. -/
theorem diam_weightedSubsetConfig {k n : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hL : 0 < ∑ j : Fin k, α j ^ 2) (hn : 2 * k ≤ n) :
    Metric.diam (weightedSubsetConfig α n : Set (EuclideanSpace ℝ (Fin n))) =
      √(2 * ∑ j : Fin k, α j ^ 2) := by
  have h2L_pos : 0 < 2 * ∑ j : Fin k, α j ^ 2 := mul_pos two_pos hL
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_pos.mpr h2L_pos).le ?_
    intro x hx y hy
    rcases mem_weightedSubsetConfig_iff.mp hx with ⟨I, rfl⟩
    rcases mem_weightedSubsetConfig_iff.mp hy with ⟨J, rfl⟩
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_weightedSubsetVec]
    have hμ : 0 ≤ orderedOverlapForm α I J := orderedOverlapForm_nonneg hα I J
    linarith
  · let I := firstKSubset (by omega : k ≤ n)
    let J := secondKSubset hn
    have hdisj : Disjoint I.1 J.1 := disjoint_firstKSubset_secondKSubset hn
    have hdist : dist (weightedSubsetVec α I) (weightedSubsetVec α J) =
        √(2 * ∑ j : Fin k, α j ^ 2) := by
      rw [dist_weightedSubsetVec, orderedOverlapForm_eq_zero_of_disjoint α hdisj, mul_zero,
        sub_zero]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (weightedSubsetConfig α n).finite_toSet.isBounded
      (weightedSubsetVec_mem_weightedSubsetConfig α I)
      (weightedSubsetVec_mem_weightedSubsetConfig α J)

/-- Combined statement of the weighted `k`-subset model: for non-negative coefficients `\alpha_j`
with `L = \sum_{j=1}^k \alpha_j^2 > 0` and `n \ge k`, the configuration `X_\alpha(n)` is nonempty,
satisfies `\langle x_I, x_J \rangle = \mu_\alpha(I, J)` for all `I, J \in \binom{[n]}{k}`, and has
diameter `\sqrt{2L}` whenever `n \ge 2k`. -/
theorem lem_model {k n : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hL : 0 < ∑ j : Fin k, α j ^ 2) (hn : k ≤ n) :
    (weightedSubsetConfig α n).Nonempty ∧
      (∀ I J : {S : Finset (Fin n) // S.card = k},
        ⟪weightedSubsetVec α I, weightedSubsetVec α J⟫_ℝ = orderedOverlapForm α I J) ∧
      (2 * k ≤ n →
        Metric.diam (weightedSubsetConfig α n : Set (EuclideanSpace ℝ (Fin n))) =
          √(2 * ∑ j : Fin k, α j ^ 2)) :=
  ⟨weightedSubsetConfig_nonempty α hn, inner_weightedSubsetVec α, diam_weightedSubsetConfig hα hL⟩

end Papers.arxiv_2604_22090
