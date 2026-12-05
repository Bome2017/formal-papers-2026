module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Yang Shu, Zixiang Xu, Wenjun
   Yu, "All simplices exhibit canonical Ramsey property", arXiv:2607.11782,
   https://arxiv.org/abs/2607.11782. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11782.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Tree-Like Simplex Construction and Product Position Synchronization

Formalizes the tree-like simplex construction and product position synchronization arguments for
`arXiv:2607.11782` ("All simplices exhibit canonical Ramsey property" by Gennian Ge, Yang Shu,
Zixiang Xu, and Wenjun Yu), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.11782».exists_tree_simplex_canonicalArrow_of_ordered`: for nondegenerate
  simplices `A` and `B` and an affinely independent ordered tuple `t : Fin k → ET` (`2 ≤ k`) with
  `B.EuclideanArrow (k - 1) A` and `crad B hB < minSuccessiveHeight t hk`, there exists a
  nondegenerate simplex `R` in a finite-dimensional Euclidean space `ℝ^d` satisfying
  `CanonicalArrow R A (Set.range t)`.
- `Papers.«arxiv-2607.11782».exists_tree_simplex_canonicalArrow`: companion set-level form for a
  nondegenerate simplex `T` (`2 ≤ T.ncard`) equipped with an affinely independent vertex ordering
  `t : Fin T.ncard → ET`.
- `Papers.«arxiv-2607.11782».exists_finite_canonicalArrow_euclidPow`: if `A` is nonempty,
  `2 ≤ T.ncard`, and a nondegenerate simplex `R` satisfies `CanonicalArrow R A T`, then for every
  `1 ≤ s` there exists a finite configuration `X` in `ℝ^n` satisfying
  `CanonicalArrow X (euclidPow A s) T`.

## Source correspondence

Corresponds to `all_simplices_canonical_ramsey.tex`:
- Subsection 2.2, `\label{claim:tree}`: `exists_tree_simplex_canonicalArrow_of_ordered`,
  `exists_tree_simplex_canonicalArrow`.
- Subsection 2.2, `\label{claim:product}`: `exists_finite_canonicalArrow_euclidPow`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_11782

/-! ### 1. Polarization and Congruence Helpers -/

private lemma inner_sub_eq_of_dist_eq_tree {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {p₁ : ι → E₁} {p₂ : ι → E₂}
    (hdist : ∀ i j, dist (p₁ i) (p₁ j) = dist (p₂ i) (p₂ j)) (i j k : ι) :
    ⟪p₁ i - p₁ k, p₁ j - p₁ k⟫ = ⟪p₂ i - p₂ k, p₂ j - p₂ k⟫ := by
  have hpol₁ : 2 * ⟪p₁ i - p₁ k, p₁ j - p₁ k⟫ =
      dist (p₁ i) (p₁ k) ^ 2 + dist (p₁ j) (p₁ k) ^ 2 - dist (p₁ i) (p₁ j) ^ 2 := by
    have hns := norm_sub_sq_real (p₁ i - p₁ k) (p₁ j - p₁ k)
    rw [sub_sub_sub_cancel_right] at hns; simp only [dist_eq_norm]; linarith
  have hpol₂ : 2 * ⟪p₂ i - p₂ k, p₂ j - p₂ k⟫ =
      dist (p₂ i) (p₂ k) ^ 2 + dist (p₂ j) (p₂ k) ^ 2 - dist (p₂ i) (p₂ j) ^ 2 := by
    have hns := norm_sub_sq_real (p₂ i - p₂ k) (p₂ j - p₂ k)
    rw [sub_sub_sub_cancel_right] at hns; simp only [dist_eq_norm]; linarith
  rw [hdist i k, hdist j k, hdist i j] at hpol₁; linarith

private lemma norm_sum_smul_sub_eq_of_dist_eq_tree {α ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {p₁ : ι → E₁} {p₂ : ι → E₂} (hdist : ∀ i j, dist (p₁ i) (p₁ j) = dist (p₂ i) (p₂ j))
    (s : Finset α) (f : α → ι) (w : α → ℝ) (k : ι) :
    ‖∑ a ∈ s, w a • (p₁ (f a) - p₁ k)‖ ^ 2 = ‖∑ a ∈ s, w a • (p₂ (f a) - p₂ k)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by
    simp only [real_inner_smul_left, real_inner_smul_right,
      inner_sub_eq_of_dist_eq_tree hdist (f a) (f b) k]

private lemma areCongruent_range_of_dist_eq {ι E₁ E₂ : Type*}
    [MetricSpace E₁] [MetricSpace E₂] {p₁ : ι → E₁} {p₂ : ι → E₂}
    (hinj₁ : Function.Injective p₁)
    (hdist : ∀ i j, dist (p₁ i) (p₁ j) = dist (p₂ i) (p₂ j)) :
    (Set.range p₁).AreCongruent (Set.range p₂) := by
  have hinj₂ : Function.Injective p₂ := fun i j hij ↦
    hinj₁ (dist_eq_zero.mp (by rw [hdist i j, hij, dist_self]))
  let e₁ := Equiv.ofInjective p₁ hinj₁
  let e₂ := Equiv.ofInjective p₂ hinj₂
  let e : Set.range p₁ ≃ Set.range p₂ := e₁.symm.trans e₂
  refine (Set.areCongruent_def _ _).mpr ⟨e, congruent_iff_dist_eq.mpr fun x y ↦ ?_⟩
  let i := e₁.symm x
  let j := e₁.symm y
  have hxi : p₁ i = x.1 := congrArg Subtype.val (e₁.apply_symm_apply x)
  have hyj : p₁ j = y.1 := congrArg Subtype.val (e₁.apply_symm_apply y)
  change dist x.1 y.1 = dist (p₂ i) (p₂ j)
  rw [← hxi, ← hyj, hdist i j]

private lemma piLp_sum_apply {ι α : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (s : Finset α) (f : α → PiLp 2 E) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-! ### 2. Tree-Like Simplex Construction -/

private abbrev TreeVert (k N : ℕ) : Type :=
  Σ m : Fin k, (Fin m.1 → Fin N)

private abbrev NonLeaf (k N : ℕ) : Type :=
  Σ m : Fin (k - 1), (Fin m.1 → Fin N)

private abbrev TreeSpace (k N : ℕ) : Type :=
  PiLp 2 (fun _ : NonLeaf k N ↦ EuclideanSpace ℝ (Fin N))

private def embedBlock {k N : ℕ} (u : NonLeaf k N) (vec : EuclideanSpace ℝ (Fin N)) :
    TreeSpace k N :=
  WithLp.toLp 2 (fun u' ↦ if u' = u then vec else 0)

@[simp]
private lemma embedBlock_apply_self {k N : ℕ} (u : NonLeaf k N)
    (vec : EuclideanSpace ℝ (Fin N)) :
    embedBlock u vec u = vec := by
  simp [embedBlock]

@[simp]
private lemma embedBlock_apply_ne {k N : ℕ} {u u' : NonLeaf k N} (hne : u' ≠ u)
    (vec : EuclideanSpace ℝ (Fin N)) :
    embedBlock u vec u' = 0 := by
  simp [embedBlock, hne]

private lemma norm_embedBlock {k N : ℕ} (u : NonLeaf k N) (vec : EuclideanSpace ℝ (Fin N)) :
    ‖embedBlock u vec‖ = ‖vec‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  have hzero : ∀ u' ∈ (Finset.univ : Finset (NonLeaf k N)), u' ∉ ({u} : Finset (NonLeaf k N)) →
      ‖embedBlock u vec u'‖ ^ 2 = 0 := fun u' _ hu' ↦ by
    rw [Finset.mem_singleton] at hu'
    simp [hu']
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_singleton,
    embedBlock_apply_self]

private lemma dist_add_embedBlock {k N : ℕ} (p : TreeSpace k N) (u : NonLeaf k N)
    (v₁ v₂ : EuclideanSpace ℝ (Fin N)) :
    dist (p + embedBlock u v₁) (p + embedBlock u v₂) = dist v₁ v₂ := by
  rw [dist_add_left, dist_eq_norm, dist_eq_norm]
  have hsub : embedBlock u v₁ - embedBlock u v₂ = embedBlock u (v₁ - v₂) := by
    apply PiLp.ext; intro u'
    by_cases h : u' = u <;> simp [embedBlock, h]
  rw [hsub, norm_embedBlock]

private lemma inner_embedBlock_eq_zero_of_apply_eq_zero {k N : ℕ}
    {x : TreeSpace k N} {u : NonLeaf k N} (hx : x u = 0) (vec : EuclideanSpace ℝ (Fin N)) :
    ⟪x, embedBlock u vec⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun u' _ ↦ ?_
  by_cases h : u' = u
  · subst h; simp [hx]
  · simp [h]

private def stepVec {N : ℕ} (hN : 1 ≤ N) (b : Fin N → EuclideanSpace ℝ (Fin (N - 1)))
    (c : ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  let eqv := finCongr (Nat.sub_add_cancel hN)
  WithLp.toLp 2 (fun j : Fin N ↦ EuclideanSpace.prodRealEquivSucc (N - 1)
    (WithLp.toLp 2 (b i, c)) (eqv.symm j))

private lemma stepVec_apply_eqv {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → EuclideanSpace ℝ (Fin (N - 1))) (c : ℝ) (i : Fin N)
    (q : Fin ((N - 1) + 1)) :
    stepVec hN b c i (finCongr (Nat.sub_add_cancel hN) q) =
      EuclideanSpace.prodRealEquivSucc (N - 1) (WithLp.toLp 2 (b i, c)) q := by
  change EuclideanSpace.prodRealEquivSucc (N - 1) (WithLp.toLp 2 (b i, c))
    ((finCongr (Nat.sub_add_cancel hN)).symm (finCongr (Nat.sub_add_cancel hN) q)) = _
  rw [Equiv.symm_apply_apply]

private lemma stepVec_norm_sq {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → EuclideanSpace ℝ (Fin (N - 1))) (c : ℝ) (i : Fin N) :
    ‖stepVec hN b c i‖ ^ 2 = ‖b i‖ ^ 2 + c ^ 2 := by
  let eqv := finCongr (Nat.sub_add_cancel hN)
  let v := EuclideanSpace.prodRealEquivSucc (N - 1) (WithLp.toLp 2 (b i, c))
  have hnorm_eq : ‖stepVec hN b c i‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv eqv.symm _ _ fun _ ↦ rfl
  rw [hnorm_eq, (EuclideanSpace.prodRealEquivSucc (N - 1)).norm_map,
    WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rfl

private lemma stepVec_dist_eq {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → EuclideanSpace ℝ (Fin (N - 1))) (c : ℝ) (i i' : Fin N) :
    dist (stepVec hN b c i) (stepVec hN b c i') = dist (b i) (b i') := by
  let eqv := finCongr (Nat.sub_add_cancel hN)
  let p₁ : WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × ℝ) := WithLp.toLp 2 (b i, c)
  let p₂ : WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × ℝ) := WithLp.toLp 2 (b i', c)
  let v₁ := EuclideanSpace.prodRealEquivSucc (N - 1) p₁
  let v₂ := EuclideanSpace.prodRealEquivSucc (N - 1) p₂
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsub : ‖stepVec hN b c i - stepVec hN b c i'‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv eqv.symm _ _ fun _ ↦ rfl
  rw [hsub, ← (EuclideanSpace.prodRealEquivSucc (N - 1)).map_sub,
    (EuclideanSpace.prodRealEquivSucc (N - 1)).norm_map, WithLp.prod_norm_sq_eq_of_L2]
  have hsnd : (p₁ - p₂).snd = 0 := by simp [p₁, p₂]
  have hfst : (p₁ - p₂).fst = b i - b i' := rfl
  rw [hfst, hsnd, norm_zero]
  ring

private lemma linearIndependent_stepVec {N : ℕ} (hN : 1 ≤ N)
    {b : Fin N → EuclideanSpace ℝ (Fin (N - 1))} (hb : AffineIndependent ℝ b)
    {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℝ (stepVec hN b c) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα
  let eqv := finCongr (Nat.sub_add_cancel hN)
  have heval : ∀ q : Fin ((N - 1) + 1),
      ∑ i : Fin N, α i * EuclideanSpace.prodRealEquivSucc (N - 1)
        (WithLp.toLp 2 (b i, c)) q = 0 := fun q ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x (eqv q)) hα
    rw [piLp_sum_apply, PiLp.zero_apply] at h0
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
    rw [PiLp.smul_apply, smul_eq_mul, stepVec_apply_eqv]
  have hlast := heval (Fin.last (N - 1))
  have hlast' : (∑ i : Fin N, α i) * c = 0 := by
    rw [Finset.sum_mul]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hlast
    rw [EuclideanSpace.prodRealEquivSucc_apply_last]
    rfl
  have hsum_zero : ∑ i : Fin N, α i = 0 := (mul_eq_zero.mp hlast').resolve_right hc
  have hsum_b : ∑ i : Fin N, α i • b i = 0 := by
    apply PiLp.ext; intro r
    have hcast := heval r.castSucc
    rw [piLp_sum_apply, PiLp.zero_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hcast
    rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.prodRealEquivSucc_apply_castSucc]
    rfl
  exact fun i ↦ affineIndependent_iff.mp hb Finset.univ α hsum_zero hsum_b i (Finset.mem_univ i)

private noncomputable def treeStepVec {ET : Type*} [NormedAddCommGroup ET]
    [InnerProductSpace ℝ ET] {k : ℕ} (t : Fin k → ET) {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → EuclideanSpace ℝ (Fin (N - 1))) (ρ : ℝ) (u : NonLeaf k N) :
    Fin N → EuclideanSpace ℝ (Fin N) :=
  let m := u.1.1 + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 u.1.1
  have hmk : m < k := by have := u.1.2; omega
  let cm := Real.sqrt (successiveHeight t m hm1 hmk ^ 2 - ρ ^ 2)
  stepVec hN b cm

private noncomputable def treePt {ET : Type*} [NormedAddCommGroup ET] [InnerProductSpace ℝ ET]
    {k : ℕ} (t : Fin k → ET) {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → EuclideanSpace ℝ (Fin (N - 1))) (ρ : ℝ) :
    ∀ (m : ℕ), m < k → (Fin m → Fin N) → TreeSpace k N
  | 0, _, _ => 0
  | m' + 1, hm, π =>
      let hm1 : 1 ≤ m' + 1 := Nat.le_add_left 1 m'
      let γ : Fin (m' + 1) → ℝ := (exists_affine_weights_successiveProj t hm1 hm).choose
      let π₀ : Fin m' → Fin N := fun s ↦ π s.castSucc
      let u : NonLeaf k N := ⟨⟨m', by omega⟩, π₀⟩
      let pv : TreeSpace k N :=
        ∑ r : Fin (m' + 1), γ r • treePt t hN b ρ r.1 (lt_trans r.2 hm)
          (fun s ↦ π ⟨s.1, lt_trans s.2 r.2⟩)
      pv + embedBlock u (treeStepVec t hN b ρ u (π (Fin.last m')))

private lemma treePt_zero {ET : Type*} [NormedAddCommGroup ET] [InnerProductSpace ℝ ET]
    {k : ℕ} (t : Fin k → ET) {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → EuclideanSpace ℝ (Fin (N - 1))) (ρ : ℝ) (h0 : 0 < k) (π : Fin 0 → Fin N) :
    treePt t hN b ρ 0 h0 π = 0 := by
  rw [treePt]

private lemma treePt_succ {ET : Type*} [NormedAddCommGroup ET] [InnerProductSpace ℝ ET]
    {k : ℕ} (t : Fin k → ET) {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → EuclideanSpace ℝ (Fin (N - 1))) (ρ : ℝ) (m' : ℕ) (hm : m' + 1 < k)
    (π : Fin (m' + 1) → Fin N) :
    treePt t hN b ρ (m' + 1) hm π =
      (∑ r : Fin (m' + 1),
        (exists_affine_weights_successiveProj t (Nat.le_add_left 1 m') hm).choose r •
          treePt t hN b ρ r.1 (lt_trans r.2 hm) (fun s ↦ π ⟨s.1, lt_trans s.2 r.2⟩)) +
        embedBlock ⟨⟨m', by omega⟩, fun s ↦ π s.castSucc⟩
          (treeStepVec t hN b ρ ⟨⟨m', by omega⟩, fun s ↦ π s.castSucc⟩ (π (Fin.last m'))) := by
  rw [treePt]

private lemma treePt_congr {ET : Type*} [NormedAddCommGroup ET] [InnerProductSpace ℝ ET]
    {k : ℕ} (t : Fin k → ET) {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → EuclideanSpace ℝ (Fin (N - 1))) (ρ : ℝ)
    {m : ℕ} (hm₁ hm₂ : m < k) {π₁ π₂ : Fin m → Fin N} (hπ : ∀ s, π₁ s = π₂ s) :
    treePt t hN b ρ m hm₁ π₁ = treePt t hN b ρ m hm₂ π₂ := by
  have hfun : π₁ = π₂ := funext hπ
  subst hfun
  rfl

private lemma treePt_support {ET : Type*} [NormedAddCommGroup ET] [InnerProductSpace ℝ ET]
    {k : ℕ} (t : Fin k → ET) {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → EuclideanSpace ℝ (Fin (N - 1))) (ρ : ℝ) :
    ∀ (m : ℕ) (hm : m < k) (π : Fin m → Fin N) (u : NonLeaf k N),
      m ≤ u.1.1 → treePt t hN b ρ m hm π u = 0
  | 0, hm, π, u, _ => by rw [treePt_zero]; rfl
  | m' + 1, hm, π, u, hle => by
      rw [treePt_succ, PiLp.add_apply, piLp_sum_apply]
      have hsum : ∑ r : Fin (m' + 1),
          ((exists_affine_weights_successiveProj t (Nat.le_add_left 1 m') hm).choose r •
            treePt t hN b ρ r.1 (lt_trans r.2 hm) (fun s ↦ π ⟨s.1, lt_trans s.2 r.2⟩)) u = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [PiLp.smul_apply, treePt_support t hN b ρ r.1 (lt_trans r.2 hm) _ u (by omega),
          smul_zero]
      have hne : u ≠ ⟨⟨m', by omega⟩, fun s ↦ π s.castSucc⟩ := by
        intro heq
        have hval : u.1.1 = m' := congrArg (fun w : NonLeaf k N ↦ w.1.1) heq
        omega
      rw [hsum, embedBlock_apply_ne hne, zero_add]

private lemma treePt_apply_self_level {ET : Type*} [NormedAddCommGroup ET]
    [InnerProductSpace ℝ ET] {k : ℕ} (t : Fin k → ET) {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → EuclideanSpace ℝ (Fin (N - 1))) (ρ : ℝ)
    (m' : ℕ) (hm : m' + 1 < k) (π : Fin (m' + 1) → Fin N) (u : NonLeaf k N)
    (hu_lvl : u.1.1 = m') :
    let u₀ : NonLeaf k N := ⟨⟨m', by omega⟩, fun s ↦ π s.castSucc⟩
    treePt t hN b ρ (m' + 1) hm π u =
      if u = u₀ then treeStepVec t hN b ρ u₀ (π (Fin.last m')) else 0 := by
  intro u₀
  rw [treePt_succ, PiLp.add_apply, piLp_sum_apply]
  have hsum : ∑ r : Fin (m' + 1),
      ((exists_affine_weights_successiveProj t (Nat.le_add_left 1 m') hm).choose r •
        treePt t hN b ρ r.1 (lt_trans r.2 hm) (fun s ↦ π ⟨s.1, lt_trans s.2 r.2⟩)) u = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [PiLp.smul_apply, treePt_support t hN b ρ r.1 (lt_trans r.2 hm) _ u (by omega), smul_zero]
  rw [hsum, zero_add]
  change embedBlock u₀ (treeStepVec t hN b ρ u₀ (π (Fin.last m'))) u =
    if u = u₀ then treeStepVec t hN b ρ u₀ (π (Fin.last m')) else 0
  split_ifs with h
  · rw [h, embedBlock_apply_self]
  · exact embedBlock_apply_ne h _

private lemma treePt_path_dist {ET : Type*} [NormedAddCommGroup ET] [InnerProductSpace ℝ ET]
    {k : ℕ} (hk : 2 ≤ k) {t : Fin k → ET} {N : ℕ} (hN : 1 ≤ N)
    {b : Fin N → EuclideanSpace ℝ (Fin (N - 1))} {ρ : ℝ}
    (hb_norm : ∀ i, ‖b i‖ = ρ) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < minSuccessiveHeight t hk) :
    ∀ (m : ℕ) (hm : m < k) (π : Fin m → Fin N) (r₁ r₂ : Fin (m + 1)),
      dist (treePt t hN b ρ r₁.1 (lt_of_le_of_lt (Nat.le_of_lt_succ r₁.2) hm)
          (fun s ↦ π ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_lt_succ r₁.2)⟩))
        (treePt t hN b ρ r₂.1 (lt_of_le_of_lt (Nat.le_of_lt_succ r₂.2) hm)
          (fun s ↦ π ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_lt_succ r₂.2)⟩)) =
      dist (t ⟨r₁.1, lt_of_le_of_lt (Nat.le_of_lt_succ r₁.2) hm⟩)
        (t ⟨r₂.1, lt_of_le_of_lt (Nat.le_of_lt_succ r₂.2) hm⟩)
  | 0, hm, π, r₁, r₂ => by
      have heq₁ : r₁ = 0 := Fin.ext (by omega)
      have heq₂ : r₂ = 0 := Fin.ext (by omega)
      subst heq₁ heq₂
      simp
  | m' + 1, hm, π, r₁, r₂ => by
      let x : Fin (m' + 2) → TreeSpace k N :=
        fun r ↦ treePt t hN b ρ r.1 (lt_of_le_of_lt (Nat.le_of_lt_succ r.2) hm)
          (fun s ↦ π ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_lt_succ r.2)⟩)
      change dist (x r₁) (x r₂) =
        dist (t ⟨r₁.1, lt_of_le_of_lt (Nat.le_of_lt_succ r₁.2) hm⟩)
          (t ⟨r₂.1, lt_of_le_of_lt (Nat.le_of_lt_succ r₂.2) hm⟩)
      let π₀ : Fin m' → Fin N := fun s ↦ π s.castSucc
      have hIH : ∀ a₁ a₂ : Fin (m' + 1),
          dist (x a₁.castSucc) (x a₂.castSucc) =
            dist (t ⟨a₁.1, lt_trans a₁.2 hm⟩) (t ⟨a₂.1, lt_trans a₂.2 hm⟩) := by
        intro a₁ a₂
        have hx₁ : x a₁.castSucc =
            treePt t hN b ρ a₁.1 (lt_trans a₁.2 hm)
              (fun s ↦ π₀ ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_lt_succ a₁.2)⟩) :=
          treePt_congr t hN b ρ _ _ fun s ↦ by
            change π ⟨s.1, _⟩ = π ⟨s.1, _⟩; rfl
        have hx₂ : x a₂.castSucc =
            treePt t hN b ρ a₂.1 (lt_trans a₂.2 hm)
              (fun s ↦ π₀ ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_lt_succ a₂.2)⟩) :=
          treePt_congr t hN b ρ _ _ fun s ↦ by
            change π ⟨s.1, _⟩ = π ⟨s.1, _⟩; rfl
        rw [hx₁, hx₂]
        exact treePt_path_dist hk hN hb_norm hρ_nn hρ_lt m' (Nat.lt_of_succ_lt hm) π₀ a₁ a₂
      suffices hstep : ∀ a : Fin (m' + 1),
          dist (x (Fin.last (m' + 1))) (x a.castSucc) =
            dist (t ⟨m' + 1, hm⟩) (t ⟨a.1, lt_trans a.2 hm⟩) by
        refine Fin.lastCases ?_ (fun a₁ ↦ ?_) r₁
        · refine Fin.lastCases (by simp) (fun a₂ ↦ ?_) r₂
          simpa [Fin.val_last, Fin.val_castSucc] using hstep a₂
        · refine Fin.lastCases ?_ (fun a₂ ↦ ?_) r₂
          · rw [dist_comm, hstep a₁, dist_comm]
            simp [Fin.val_last, Fin.val_castSucc]
          · simpa [Fin.val_castSucc] using hIH a₁ a₂
      intro a
      let hm1 : 1 ≤ m' + 1 := Nat.le_add_left 1 m'
      let γ : Fin (m' + 1) → ℝ := (exists_affine_weights_successiveProj t hm1 hm).choose
      have hγ_spec := (exists_affine_weights_successiveProj t hm1 hm).choose_spec
      have hγ_sum : ∑ r : Fin (m' + 1), γ r = 1 := hγ_spec.1
      have hγ_proj : successiveProj t (m' + 1) hm1 hm =
          ∑ r : Fin (m' + 1), γ r • t ⟨r.1, lt_trans r.2 hm⟩ := hγ_spec.2
      let u : NonLeaf k N := ⟨⟨m', by omega⟩, π₀⟩
      let wvec : EuclideanSpace ℝ (Fin N) := treeStepVec t hN b ρ u (π (Fin.last m'))
      let pv : TreeSpace k N := ∑ r : Fin (m' + 1), γ r • x r.castSucc
      have hx_last : x (Fin.last (m' + 1)) = pv + embedBlock u wvec := by
        have hlast_eq : x (Fin.last (m' + 1)) = treePt t hN b ρ (m' + 1) hm π :=
          treePt_congr t hN b ρ _ _ fun _ ↦ rfl
        rw [hlast_eq, treePt_succ]
        refine congrArg (· + embedBlock u wvec) ?_
        refine Finset.sum_congr rfl fun r _ ↦ congrArg (γ r • ·) ?_
        exact (treePt_congr t hN b ρ _ _ fun _ ↦ rfl).symm
      have hpv_supp : pv u = 0 := by
        dsimp only [pv]
        rw [piLp_sum_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hxr : (x r.castSucc) u = 0 :=
          treePt_support t hN b ρ r.1 _ _ u (by change r.1 ≤ m'; omega)
        rw [PiLp.smul_apply, hxr, smul_zero]
      have hxa_supp : (x a.castSucc) u = 0 :=
        treePt_support t hN b ρ a.1 _ _ u (by change a.1 ≤ m'; omega)
      have horth : ⟪pv - x a.castSucc, embedBlock u wvec⟫ = 0 :=
        inner_embedBlock_eq_zero_of_apply_eq_zero
          (by simp [hpv_supp, hxa_supp]) wvec
      have hw_norm_sq : ‖wvec‖ ^ 2 = successiveHeight t (m' + 1) hm1 hm ^ 2 := by
        have hlt_h : ρ < successiveHeight t (m' + 1) hm1 hm :=
          lt_of_lt_of_le hρ_lt (minSuccessiveHeight_le t hk hm1 hm)
        have hdiff_nn : 0 ≤ successiveHeight t (m' + 1) hm1 hm ^ 2 - ρ ^ 2 := by
          nlinarith [hρ_nn, hlt_h]
        dsimp only [wvec, treeStepVec]
        rw [stepVec_norm_sq, hb_norm, Real.sq_sqrt hdiff_nn]
        ring
      have hpv_norm_sq : ‖pv - x a.castSucc‖ ^ 2 =
          dist (successiveProj t (m' + 1) hm1 hm) (t ⟨a.1, lt_trans a.2 hm⟩) ^ 2 := by
        have hsub₁ : pv - x a.castSucc =
            ∑ r : Fin (m' + 1), γ r • (x r.castSucc - x a.castSucc) := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hγ_sum, one_smul]
          rfl
        have hsub₂ : successiveProj t (m' + 1) hm1 hm - t ⟨a.1, lt_trans a.2 hm⟩ =
            ∑ r : Fin (m' + 1), γ r • (t ⟨r.1, lt_trans r.2 hm⟩ - t ⟨a.1, lt_trans a.2 hm⟩) := by
          rw [hγ_proj]
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hγ_sum, one_smul]
        rw [hsub₁, dist_eq_norm, hsub₂]
        exact norm_sum_smul_sub_eq_of_dist_eq_tree
          (p₁ := fun r : Fin (m' + 1) ↦ x r.castSucc)
          (p₂ := fun r : Fin (m' + 1) ↦ t ⟨r.1, lt_trans r.2 hm⟩)
          hIH Finset.univ id γ a
      have hdecomp : pv + embedBlock u wvec - x a.castSucc =
          (pv - x a.castSucc) + embedBlock u wvec := by abel
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hx_last, dist_eq_norm, hdecomp,
        norm_add_sq_real, horth, mul_zero, add_zero, norm_embedBlock, hw_norm_sq, hpv_norm_sq]
      have ha_mem : t ⟨a.1, lt_trans a.2 hm⟩ ∈ affineSpan ℝ (prefixSet t (m' + 1)) :=
        subset_affineSpan ℝ _ ⟨⟨a.1, lt_trans a.2 hm⟩, a.2, rfl⟩
      rw [dist_sq_eq_dist_successiveProj_sq_add t hm1 hm ha_mem,
        ← successiveHeight_eq_dist_successiveProj]
      ring

private noncomputable def treeVertPt {ET : Type*} [NormedAddCommGroup ET] [InnerProductSpace ℝ ET]
    {k : ℕ} (t : Fin k → ET) {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → EuclideanSpace ℝ (Fin (N - 1))) (ρ : ℝ) (v : TreeVert k N) : TreeSpace k N :=
  treePt t hN b ρ v.1.1 v.1.2 v.2

private def childVert {k N : ℕ} (u : NonLeaf k N) (i : Fin N) : TreeVert k N :=
  ⟨⟨u.1.1 + 1, by have := u.1.2; omega⟩, Fin.snoc (α := fun _ ↦ Fin N) u.2 i⟩

private lemma childVert_injective {k N : ℕ} (u : NonLeaf k N) :
    Function.Injective (childVert u) := by
  intro i₁ i₂ h
  have h2 : HEq (Fin.snoc (α := fun _ ↦ Fin N) u.2 i₁)
      (Fin.snoc (α := fun _ ↦ Fin N) u.2 i₂) := (Sigma.ext_iff.mp h).2
  have heq_fn := eq_of_heq h2
  have hlast := congrFun heq_fn (Fin.last u.1.1)
  simpa using hlast

private lemma affineIndependent_treeVertPt {ET : Type*} [NormedAddCommGroup ET]
    [InnerProductSpace ℝ ET] {k : ℕ} (hk : 2 ≤ k) {t : Fin k → ET} {N : ℕ} (hN : 1 ≤ N)
    {b : Fin N → EuclideanSpace ℝ (Fin (N - 1))} (hb_indep : AffineIndependent ℝ b)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < minSuccessiveHeight t hk) :
    AffineIndependent ℝ (treeVertPt t hN b ρ) := by
  classical
  rw [affineIndependent_iff]
  intro s c hc_sum hc_comb
  let c' : TreeVert k N → ℝ := fun v ↦ if v ∈ s then c v else 0
  have hc'_sum : ∑ v : TreeVert k N, c' v = 0 := by
    have hsub : s ⊆ Finset.univ := Finset.subset_univ s
    have hzero : ∀ v ∈ (Finset.univ : Finset (TreeVert k N)), v ∉ s → c' v = 0 :=
      fun v _ hv ↦ by simp [c', hv]
    rw [← Finset.sum_subset hsub hzero]
    exact (Finset.sum_congr rfl fun v hv ↦ by simp [c', hv]).trans hc_sum
  have hc'_comb : ∑ v : TreeVert k N, c' v • treeVertPt t hN b ρ v = 0 := by
    have hsub : s ⊆ Finset.univ := Finset.subset_univ s
    have hzero : ∀ v ∈ (Finset.univ : Finset (TreeVert k N)), v ∉ s →
        c' v • treeVertPt t hN b ρ v = 0 := fun v _ hv ↦ by simp [c', hv]
    rw [← Finset.sum_subset hsub hzero]
    exact (Finset.sum_congr rfl fun v hv ↦ by simp [c', hv]).trans hc_comb
  have hvanish_pos : ∀ d : ℕ, ∀ v : TreeVert k N, k - d ≤ v.1.1 → 1 ≤ v.1.1 → c' v = 0 := by
    intro d
    induction d with
    | zero =>
      intro v hv _
      have := v.1.2
      omega
    | succ d ih =>
      intro v hv hv1
      by_cases hgt : k - d ≤ v.1.1
      · exact ih v hgt hv1
      · rcases v with ⟨⟨mv, hmv⟩, π_orig⟩
        dsimp only at hv hv1 hgt
        cases mv with
        | zero => omega
        | succ m' =>
          have hm'_lt : m' < k - 1 := by omega
          let u : NonLeaf k N := ⟨⟨m', hm'_lt⟩, fun q ↦ π_orig q.castSucc⟩
          let i₀ : Fin N := π_orig (Fin.last m')
          have hv_child : childVert u i₀ = ⟨⟨m' + 1, hmv⟩, π_orig⟩ := by
            dsimp only [childVert, u, i₀]
            refine Sigma.ext (Fin.ext rfl) (heq_of_eq ?_)
            ext q
            refine Fin.lastCases ?_ (fun r ↦ ?_) q <;> simp
          have heval_u := congrArg (fun x : TreeSpace k N ↦ x u) hc'_comb
          rw [piLp_sum_apply, PiLp.zero_apply] at heval_u
          let childEmb : Fin N ↪ TreeVert k N := ⟨childVert u, childVert_injective u⟩
          have hother_zero : ∀ w ∈ (Finset.univ : Finset (TreeVert k N)),
              w ∉ Finset.univ.map childEmb →
              (c' w • treeVertPt t hN b ρ w) u = 0 := by
            intro w _ hw_not
            rw [PiLp.smul_apply]
            rcases lt_trichotomy w.1.1 (m' + 1) with hlt | heq_lvl | hgt_lvl
            · have h0 : treeVertPt t hN b ρ w u = 0 :=
                treePt_support t hN b ρ w.1.1 w.1.2 w.2 u (by change w.1.1 ≤ m'; omega)
              rw [h0, smul_zero]
            · rcases w with ⟨⟨mw, hmw⟩, πw⟩
              dsimp only at heq_lvl
              subst heq_lvl
              have hval := treePt_apply_self_level t hN b ρ m' hmw πw u rfl
              have hne_u : u ≠ ⟨⟨m', by omega⟩, fun q ↦ πw q.castSucc⟩ := by
                intro hu_eq
                apply hw_not
                rw [Finset.mem_map]
                refine ⟨πw (Fin.last m'), Finset.mem_univ _, ?_⟩
                dsimp only [childEmb, Function.Embedding.coeFn_mk, childVert, u]
                have hπ_init : (fun q : Fin m' ↦ π_orig q.castSucc) = fun q ↦ πw q.castSucc :=
                  eq_of_heq (Sigma.ext_iff.mp hu_eq).2
                refine Sigma.ext (Fin.ext rfl) (heq_of_eq ?_)
                rw [hπ_init]
                ext q
                refine Fin.lastCases (by simp) (fun r ↦ by simp) q
              rw [treeVertPt, hval, ite_eq_right_iff.mpr fun h ↦ False.elim (hne_u h), smul_zero]
            · have hc0 : c' w = 0 := ih w (by omega) (by omega)
              rw [hc0, zero_smul]
          rw [← Finset.sum_subset (Finset.subset_univ _) hother_zero, Finset.sum_map] at heval_u
          have hchild_eval : ∀ i : Fin N,
              treeVertPt t hN b ρ (childEmb i) u = treeStepVec t hN b ρ u i := fun i ↦ by
            have hval :=
              treePt_apply_self_level t hN b ρ m' (childVert u i).1.2
                (Fin.snoc (α := fun _ ↦ Fin N) u.2 i) u rfl
            dsimp only at hval
            change treePt t hN b ρ (m' + 1) (childVert u i).1.2
              (Fin.snoc (α := fun _ ↦ Fin N) u.2 i) u = treeStepVec t hN b ρ u i
            rw [hval]
            have hu_eq : u =
                ⟨⟨m', by omega⟩, fun q ↦ (Fin.snoc (α := fun _ ↦ Fin N) u.2 i) q.castSucc⟩ := by
              refine Sigma.ext (Fin.ext rfl) (heq_of_eq ?_)
              exact funext fun q ↦ (Fin.snoc_castSucc (α := fun _ ↦ Fin N) i u.2 q).symm
            split_ifs with h
            · have hlast_eq : Fin.snoc (α := fun _ ↦ Fin N) u.2 i (Fin.last m') = i :=
                Fin.snoc_last (α := fun _ ↦ Fin N) i u.2
              rw [hlast_eq, ← hu_eq]
            · exact False.elim (h hu_eq)
          have heval_u' : ∑ i : Fin N, c' (childEmb i) • treeStepVec t hN b ρ u i = 0 := by
            refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans heval_u
            rw [PiLp.smul_apply, hchild_eval]
          have hcm_ne : Real.sqrt (successiveHeight t (m' + 1) (Nat.le_add_left 1 m')
              (by omega) ^ 2 - ρ ^ 2) ≠ 0 := by
            apply ne_of_gt
            apply Real.sqrt_pos.mpr
            have hlt_h : ρ < successiveHeight t (m' + 1) (Nat.le_add_left 1 m') (by omega) :=
              lt_of_lt_of_le hρ_lt (minSuccessiveHeight_le t hk (Nat.le_add_left 1 m') (by omega))
            nlinarith [hρ_nn, hlt_h]
          have hli : LinearIndependent ℝ (treeStepVec t hN b ρ u) :=
            linearIndependent_stepVec hN hb_indep hcm_ne
          have hi₀_zero :=
            Fintype.linearIndependent_iff.mp hli (fun i ↦ c' (childEmb i)) heval_u' i₀
          simpa [childEmb, hv_child] using hi₀_zero
  have hall_pos : ∀ v : TreeVert k N, 1 ≤ v.1.1 → c' v = 0 :=
    fun v hv1 ↦ hvanish_pos k v (by omega) hv1
  intro v hv_mem
  suffices hcv : c' v = 0 by simpa [c', hv_mem] using hcv
  by_cases hv1 : 1 ≤ v.1.1
  · exact hall_pos v hv1
  · have hv0 : v.1.1 = 0 := by omega
    let root : TreeVert k N := ⟨⟨0, by omega⟩, Fin.elim0⟩
    have hv_root : v = root := by
      rcases v with ⟨⟨mv, hmv⟩, πv⟩
      dsimp only at hv0
      subst hv0
      refine Sigma.ext (Fin.ext rfl) (heq_of_eq ?_)
      ext q; exact Fin.elim0 q
    rw [hv_root]
    have hother_root : ∀ w ∈ (Finset.univ : Finset (TreeVert k N)),
        w ∉ ({root} : Finset (TreeVert k N)) → c' w = 0 := by
      intro w _ hw
      rw [Finset.mem_singleton] at hw
      by_cases hw1 : 1 ≤ w.1.1
      · exact hall_pos w hw1
      · exfalso; apply hw
        rcases w with ⟨⟨mw, hmw⟩, πw⟩
        have hw0 : mw = 0 := by dsimp only at hw1; omega
        subst hw0
        refine Sigma.ext (Fin.ext rfl) (heq_of_eq ?_)
        ext q; exact Fin.elim0 q
    have hroot_sum := Finset.sum_subset (Finset.subset_univ {root}) hother_root
    rw [Finset.sum_singleton, hc'_sum] at hroot_sum
    exact hroot_sum

private noncomputable def treeSpaceEquivEuclidean (k N : ℕ) :
    TreeSpace k N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card (NonLeaf k N × Fin N))) :=
  let eqv := Fintype.equivFin (NonLeaf k N × Fin N)
  { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x (eqv.symm j).1 (eqv.symm j).2)
    invFun := fun y ↦ WithLp.toLp 2 (fun u ↦ WithLp.toLp 2 (fun i ↦ y (eqv (u, i))))
    left_inv := fun x ↦ PiLp.ext fun u ↦ PiLp.ext fun i ↦ by simp
    right_inv := fun y ↦ PiLp.ext fun j ↦ by simp
    map_add' := fun x₁ x₂ ↦ PiLp.ext fun j ↦ by simp
    map_smul' := fun c x ↦ PiLp.ext fun j ↦ by simp
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        PiLp.norm_sq_eq_of_L2]
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv eqv _ _ fun p ↦ by simp).symm }

private def ancestorVert {k N : ℕ} (u : NonLeaf k N) (r : Fin (u.1.1 + 1)) :
    TreeVert k N :=
  ⟨⟨r.1, lt_of_le_of_lt (Nat.le_of_lt_succ r.2) (lt_of_lt_of_le u.1.2 (Nat.sub_le k 1))⟩,
    fun s ↦ u.2 ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_lt_succ r.2)⟩⟩

private def prefixVert {k N m : ℕ} (hm : m < k) (π : Fin m → Fin N) (r : Fin (m + 1)) :
    TreeVert k N :=
  ⟨⟨r.1, lt_of_le_of_lt (Nat.le_of_lt_succ r.2) hm⟩,
    fun s ↦ π ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_lt_succ r.2)⟩⟩

/-- For nondegenerate simplices `A` and `B` and an affinely independent ordered tuple
`t : Fin k → ET` (`2 ≤ k`) satisfying `B.EuclideanArrow (k - 1) A` and
`crad B hB < minSuccessiveHeight t hk`, there exists a nondegenerate simplex `R` in `ℝ^d`
satisfying `CanonicalArrow R A (Set.range t)`. -/
theorem exists_tree_simplex_canonicalArrow_of_ordered
    {EA EB ET : Type*}
    [NormedAddCommGroup EA] [InnerProductSpace ℝ EA]
    [NormedAddCommGroup EB] [InnerProductSpace ℝ EB]
    [NormedAddCommGroup ET] [InnerProductSpace ℝ ET]
    {A : Set EA} {B : Set EB} {k : ℕ} (hk : 2 ≤ k)
    {t : Fin k → ET} (ht : AffineIndependent ℝ t)
    (hA : IsNondegenerateSimplex A) (hB : IsNondegenerateSimplex B)
    (hBA : B.EuclideanArrow (k - 1) A)
    (hcrad : crad B hB < minSuccessiveHeight t hk) :
    ∃ (d : ℕ) (R : Set (EuclideanSpace ℝ (Fin d))),
      IsNondegenerateSimplex R ∧ CanonicalArrow R A (Set.range t) := by
  classical
  let N : ℕ := B.ncard
  have hN : 1 ≤ N := hB.ncard_pos
  obtain ⟨b, hb_indep, hb_norm, hb_cong⟩ := exists_centered_simplex_coords hB
  let ρ : ℝ := crad B hB
  have hρ_nn : 0 ≤ ρ := crad_nonneg hB
  let ptV : TreeVert k N → TreeSpace k N := treeVertPt t hN b ρ
  have hptV_indep : AffineIndependent ℝ ptV :=
    affineIndependent_treeVertPt hk hN hb_indep hρ_nn hcrad
  have : Nonempty (TreeVert k N) := ⟨⟨⟨0, by omega⟩, Fin.elim0⟩⟩
  let R₀ : Set (TreeSpace k N) := Set.range ptV
  have hR₀_simplex : IsNondegenerateSimplex R₀ :=
    isNondegenerateSimplex_range_of_affineIndependent hptV_indep
  have hR₀_arrow : CanonicalArrow R₀ A (Set.range t) := by
    rw [canonicalArrow_iff]
    intro C χ
    by_cases hmono : HasMonoCopy R₀ χ A
    · exact Or.inl hmono
    · refine Or.inr ?_
      have hno_child_mono : ∀ u : NonLeaf k N,
          ∃ i : Fin N, ∀ r : Fin (u.1.1 + 1),
            χ ⟨ptV (childVert u i), Set.mem_range_self _⟩ ≠
              χ ⟨ptV (ancestorVert u r), Set.mem_range_self _⟩ := by
        intro u
        by_contra hall_used
        push Not at hall_used
        choose f hf using hall_used
        let childMap : Fin N → TreeSpace k N := fun i ↦ ptV (childVert u i)
        have hchild_dist : ∀ i i' : Fin N, dist (childMap i) (childMap i') = dist (b i) (b i') := by
          intro i i'
          have hm : u.1.1 + 1 < k := by have := u.1.2; omega
          let hm1 : 1 ≤ u.1.1 + 1 := Nat.le_add_left 1 u.1.1
          let γ := (exists_affine_weights_successiveProj t hm1 hm).choose
          let pv : TreeSpace k N := ∑ r : Fin (u.1.1 + 1),
            γ r • treePt t hN b ρ r.1 (lt_trans r.2 hm)
              (fun s ↦ u.2 ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_lt_succ r.2)⟩)
          have hci : ∀ j : Fin N, childMap j =
              pv + embedBlock u (treeStepVec t hN b ρ u j) := fun j ↦ by
            dsimp only [childMap, ptV, treeVertPt, childVert]
            rw [treePt_succ]
            let u' : NonLeaf k N :=
              ⟨⟨u.1.1, by omega⟩, fun s ↦ (Fin.snoc (α := fun _ ↦ Fin N) u.2 j) s.castSucc⟩
            have hu_eq : u' = u := by
              refine Sigma.ext (Fin.ext rfl) (heq_of_eq ?_)
              exact funext fun s ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin N) j u.2 s
            have hsum_eq : (∑ r : Fin (u.1.1 + 1),
                γ r • treePt t hN b ρ r.1 (lt_trans r.2 hm)
                  (fun s ↦
                    (Fin.snoc (α := fun _ ↦ Fin N) u.2 j) ⟨s.1, lt_trans s.2 r.2⟩)) = pv := by
              refine Finset.sum_congr rfl fun r _ ↦ congrArg (γ r • ·) ?_
              refine treePt_congr t hN b ρ _ _ fun s ↦ ?_
              have hlt_u : s.1 < u.1.1 := lt_of_lt_of_le s.2 (Nat.le_of_lt_succ r.2)
              have hidx : (⟨s.1, lt_trans s.2 r.2⟩ : Fin (u.1.1 + 1)) =
                  (⟨s.1, hlt_u⟩ : Fin u.1.1).castSucc := Fin.ext rfl
              rw [hidx, Fin.snoc_castSucc]
            have hlast_eq : (Fin.snoc (α := fun _ ↦ Fin N) u.2 j) (Fin.last u.1.1) = j := by simp
            change (∑ r : Fin (u.1.1 + 1),
                γ r • treePt t hN b ρ r.1 (lt_trans r.2 hm)
                  (fun s ↦ (Fin.snoc (α := fun _ ↦ Fin N) u.2 j) ⟨s.1, lt_trans s.2 r.2⟩)) +
                embedBlock u' (treeStepVec t hN b ρ u'
                  ((Fin.snoc (α := fun _ ↦ Fin N) u.2 j) (Fin.last u.1.1))) = _
            rw [hsum_eq, hlast_eq, hu_eq]
          rw [hci i, hci i', dist_add_embedBlock, treeStepVec, stepVec_dist_eq]
        have hb_inj : Function.Injective b := hb_indep.injective
        have hcong_Cu : B.AreCongruent (Set.range childMap) :=
          hb_cong.trans (areCongruent_range_of_dist_eq hb_inj fun i i' ↦ (hchild_dist i i').symm)
        have hCu_arrow : (Set.range childMap).EuclideanArrow (k - 1) A :=
          hBA.of_areCongruent_left hcong_Cu
        have hchild_inj : Function.Injective childMap := fun i i' hii' ↦
          hb_inj (dist_eq_zero.mp (by rw [← hchild_dist i i', hii', dist_self]))
        let eChild : Fin N ≃ Set.range childMap := Equiv.ofInjective childMap hchild_inj
        let colCu : Set.range childMap → Fin (k - 1) :=
          fun y ↦ ⟨(f (eChild.symm y)).1, by
            have hr := (f (eChild.symm y)).2
            have hu_lt := u.1.2
            omega⟩
        obtain ⟨c₀, A', hA'sub, hA'cong, hA'mono⟩ := hCu_arrow colCu
        apply hmono
        have hCu_sub : Set.range childMap ⊆ R₀ := by
          rintro _ ⟨i, rfl⟩; exact Set.mem_range_self _
        obtain ⟨a₀, ha₀⟩ := hA.nonempty
        have hA'_ne : A'.Nonempty := by
          have hcA := hA'cong
          rw [Set.areCongruent_def] at hcA
          obtain ⟨eA, _⟩ := hcA
          exact ⟨(eA ⟨a₀, ha₀⟩).1, (eA ⟨a₀, ha₀⟩).2⟩
        obtain ⟨x₀, hx₀⟩ := hA'_ne
        refine (hasMonoCopy_iff_exists_color_of_nonempty hA.nonempty).mpr
          ⟨χ ⟨x₀, (hA'sub.trans hCu_sub) hx₀⟩, A', hA'sub.trans hCu_sub, hA'cong, fun x hx ↦ ?_⟩
        let ix : Fin N := eChild.symm ⟨x, hA'sub hx⟩
        let iy : Fin N := eChild.symm ⟨x₀, hA'sub hx₀⟩
        have hcx : childMap ix = x := congrArg Subtype.val (eChild.apply_symm_apply ⟨x, hA'sub hx⟩)
        have hcy : childMap iy = x₀ :=
          congrArg Subtype.val (eChild.apply_symm_apply ⟨x₀, hA'sub hx₀⟩)
        have hcol_x : colCu ⟨x, hA'sub hx⟩ = c₀ := hA'mono x hx
        have hcol_y : colCu ⟨x₀, hA'sub hx₀⟩ = c₀ := hA'mono x₀ hx₀
        have hfx_eq : (f ix).1 = (f iy).1 := by
          have hval : (colCu ⟨x, hA'sub hx⟩).1 = (colCu ⟨x₀, hA'sub hx₀⟩).1 :=
            congrArg Fin.val (hcol_x.trans hcol_y.symm)
          exact hval
        have hf_eq : f ix = f iy := Fin.ext hfx_eq
        have hχx : χ ⟨x, (hA'sub.trans hCu_sub) hx⟩ =
            χ ⟨ptV (ancestorVert u (f ix)), Set.mem_range_self _⟩ := by
          have hsub_eq : (⟨x, (hA'sub.trans hCu_sub) hx⟩ : R₀) =
              ⟨childMap ix, Set.mem_range_self _⟩ := Subtype.ext hcx.symm
          rw [hsub_eq]
          exact hf ix
        have hχy : χ ⟨x₀, (hA'sub.trans hCu_sub) hx₀⟩ =
            χ ⟨ptV (ancestorVert u (f iy)), Set.mem_range_self _⟩ := by
          have hsub_eq : (⟨x₀, (hA'sub.trans hCu_sub) hx₀⟩ : R₀) =
              ⟨childMap iy, Set.mem_range_self _⟩ := Subtype.ext hcy.symm
          rw [hsub_eq]
          exact hf iy
        rw [hχx, hχy, hf_eq]
      choose nextChild hnextChild using hno_child_mono
      have hex_walk : ∀ (m : ℕ) (hm : m < k),
          ∃ π : Fin m → Fin N,
            ∀ r₁ r₂ : Fin (m + 1), r₁ ≠ r₂ →
              χ ⟨ptV (prefixVert hm π r₁), Set.mem_range_self _⟩ ≠
              χ ⟨ptV (prefixVert hm π r₂), Set.mem_range_self _⟩ := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨Fin.elim0, fun r₁ r₂ hne ↦ ?_⟩
          have hr₁ : r₁ = 0 := Fin.ext (by omega)
          have hr₂ : r₂ = 0 := Fin.ext (by omega)
          exact False.elim (hne (hr₁.trans hr₂.symm))
        | succ m' ih =>
          intro hm
          have hm₀ : m' < k := Nat.lt_of_succ_lt hm
          obtain ⟨π₀, hπ₀⟩ := ih hm₀
          let u : NonLeaf k N := ⟨⟨m', by omega⟩, π₀⟩
          let i_next : Fin N := nextChild u
          let π : Fin (m' + 1) → Fin N := Fin.snoc (α := fun _ ↦ Fin N) π₀ i_next
          refine ⟨π, ?_⟩
          have hrestr : ∀ a : Fin (m' + 1),
              ptV (prefixVert hm π a.castSucc) = ptV (prefixVert hm₀ π₀ a) := fun a ↦ by
            dsimp only [ptV, treeVertPt, prefixVert, π]
            refine treePt_congr t hN b ρ _ _ fun s ↦ ?_
            have hlt_m' : s.1 < m' := lt_of_lt_of_le s.2 (Nat.le_of_lt_succ a.2)
            have hidx : (⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_lt_succ a.castSucc.2)⟩ :
                Fin (m' + 1)) = (⟨s.1, hlt_m'⟩ : Fin m').castSucc := Fin.ext rfl
            rw [hidx, Fin.snoc_castSucc]
          have hanc : ∀ a : Fin (m' + 1),
              ptV (prefixVert hm₀ π₀ a) = ptV (ancestorVert u a) := fun a ↦
            treePt_congr t hN b ρ _ _ fun _ ↦ rfl
          have hlast_pt : ptV (prefixVert hm π (Fin.last (m' + 1))) =
              ptV (childVert u i_next) :=
            treePt_congr t hN b ρ _ _ fun _ ↦ rfl
          intro r₁ r₂
          refine Fin.lastCases ?_ (fun a₁ ↦ ?_) r₁
          · refine Fin.lastCases (fun hne ↦ False.elim (hne rfl)) (fun a₂ _ ↦ ?_) r₂
            intro heq
            apply hnextChild u a₂
            have hsub₁ : (⟨ptV (prefixVert hm π (Fin.last (m' + 1))),
                Set.mem_range_self _⟩ : R₀) =
                ⟨ptV (childVert u i_next), Set.mem_range_self _⟩ := Subtype.ext hlast_pt
            have hsub₂ : (⟨ptV (prefixVert hm π a₂.castSucc),
                Set.mem_range_self _⟩ : R₀) =
                ⟨ptV (ancestorVert u a₂), Set.mem_range_self _⟩ :=
              Subtype.ext ((hrestr a₂).trans (hanc a₂))
            exact hsub₁ ▸ hsub₂ ▸ heq
          · refine Fin.lastCases ?_ (fun a₂ hne ↦ ?_) r₂
            · intro _ heq
              apply hnextChild u a₁
              have hsub₁ : (⟨ptV (prefixVert hm π (Fin.last (m' + 1))),
                  Set.mem_range_self _⟩ : R₀) =
                  ⟨ptV (childVert u i_next), Set.mem_range_self _⟩ := Subtype.ext hlast_pt
              have hsub₂ : (⟨ptV (prefixVert hm π a₁.castSucc),
                  Set.mem_range_self _⟩ : R₀) =
                  ⟨ptV (ancestorVert u a₁), Set.mem_range_self _⟩ :=
                Subtype.ext ((hrestr a₁).trans (hanc a₁))
              exact hsub₁ ▸ hsub₂ ▸ heq.symm
            · have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg Fin.castSucc h)
              intro heq
              apply hπ₀ a₁ a₂ ha_ne
              have hsub₁ : (⟨ptV (prefixVert hm π a₁.castSucc),
                  Set.mem_range_self _⟩ : R₀) =
                  ⟨ptV (prefixVert hm₀ π₀ a₁), Set.mem_range_self _⟩ :=
                Subtype.ext (hrestr a₁)
              have hsub₂ : (⟨ptV (prefixVert hm π a₂.castSucc),
                  Set.mem_range_self _⟩ : R₀) =
                  ⟨ptV (prefixVert hm₀ π₀ a₂), Set.mem_range_self _⟩ :=
                Subtype.ext (hrestr a₂)
              exact hsub₁ ▸ hsub₂ ▸ heq
      have hkm1 : k - 1 < k := by omega
      obtain ⟨π_full, hπ_full⟩ := hex_walk (k - 1) hkm1
      let eqvK : Fin k ≃ Fin ((k - 1) + 1) := finCongr (by omega)
      let pathMap : Fin k → TreeSpace k N := fun r ↦ ptV (prefixVert hkm1 π_full (eqvK r))
      have hpath_dist : ∀ r₁ r₂ : Fin k, dist (pathMap r₁) (pathMap r₂) = dist (t r₁) (t r₂) := by
        intro r₁ r₂
        have hd := treePt_path_dist hk hN hb_norm hρ_nn hcrad (k - 1) hkm1 π_full
          (eqvK r₁) (eqvK r₂)
        have ht₁ : (⟨(eqvK r₁).1, _⟩ : Fin k) = r₁ := Fin.ext rfl
        have ht₂ : (⟨(eqvK r₂).1, _⟩ : Fin k) = r₂ := Fin.ext rfl
        exact hd.trans (by rw [ht₁, ht₂])
      have ht_inj : Function.Injective t := ht.injective
      have hcong_T : (Set.range t).AreCongruent (Set.range pathMap) :=
        areCongruent_range_of_dist_eq ht_inj fun r₁ r₂ ↦ (hpath_dist r₁ r₂).symm
      have hpath_sub : Set.range pathMap ⊆ R₀ := by
        rintro _ ⟨r, rfl⟩
        exact Set.mem_range_self _
      rw [hasRainbowCopy_iff]
      refine ⟨Set.range pathMap, hpath_sub, hcong_T, ?_⟩
      rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hcol_eq
      by_contra hpt_ne
      have hr_ne : eqvK r₁ ≠ eqvK r₂ := fun h ↦ hpt_ne (by rw [eqvK.injective h])
      exact hπ_full (eqvK r₁) (eqvK r₂) hr_ne hcol_eq
  let Φ := treeSpaceEquivEuclidean k N
  refine ⟨Fintype.card (NonLeaf k N × Fin N), Φ '' R₀,
    hR₀_simplex.image_isometry Φ.isometry,
    hR₀_arrow.of_areCongruent_host (Set.AreCongruent.of_isometry Φ.isometry Φ.injective)⟩

/-- Set-level form of the tree-like simplex construction: for nondegenerate simplices `A`, `B`,
and `T` (`2 ≤ T.ncard`) and an affinely independent vertex ordering `t : Fin T.ncard → ET` with
`Set.range t = T`, `B.EuclideanArrow (T.ncard - 1) A`, and
`crad B hB < minSuccessiveHeight t hk`, there exists a nondegenerate simplex `R` in `ℝ^d`
satisfying `CanonicalArrow R A T`. -/
theorem exists_tree_simplex_canonicalArrow
    {EA EB ET : Type*}
    [NormedAddCommGroup EA] [InnerProductSpace ℝ EA]
    [NormedAddCommGroup EB] [InnerProductSpace ℝ EB]
    [NormedAddCommGroup ET] [InnerProductSpace ℝ ET]
    {A : Set EA} {B : Set EB} {T : Set ET}
    (hT : IsNondegenerateSimplex T) (hk : 2 ≤ T.ncard)
    (t : Fin T.ncard → ET) (ht_range : Set.range t = T) (ht_indep : AffineIndependent ℝ t)
    (hA : IsNondegenerateSimplex A) (hB : IsNondegenerateSimplex B)
    (hBA : B.EuclideanArrow (T.ncard - 1) A)
    (hcrad : crad B hB < minSuccessiveHeight t hk) :
    ∃ (d : ℕ) (R : Set (EuclideanSpace ℝ (Fin d))),
      IsNondegenerateSimplex R ∧ CanonicalArrow R A T := by
  have hT_cong : (Set.range t).AreCongruent T := by
    rw [ht_range, ← hT.finite.coe_toFinset]
    exact Set.AreCongruent.refl _
  obtain ⟨d, R, hR_simplex, hR_arrow⟩ :=
    exists_tree_simplex_canonicalArrow_of_ordered hk ht_indep hA hB hBA hcrad
  exact ⟨d, R, hR_simplex, hR_arrow.of_areCongruent_rainbowTarget hT_cong⟩

/-! ### 3. Product Position Synchronization -/

private lemma not_hasRainbowCopy_const {E G C : Type*} [PseudoMetricSpace E] [PseudoMetricSpace G]
    {X : Set E} {T : Set G} (hT : 2 ≤ T.ncard) (c : C) :
    ¬ HasRainbowCopy X (fun _ ↦ c) T := by
  rw [hasRainbowCopy_iff]
  rintro ⟨T', _, hcong, hrain⟩
  obtain ⟨⟨t₁, ht₁, t₂, ht₂, hne⟩, _⟩ :=
    Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega : 1 < T.ncard)
  rw [Set.areCongruent_def] at hcong
  obtain ⟨e, _⟩ := hcong
  have heq := hrain (e ⟨t₁, ht₁⟩).1 (e ⟨t₁, ht₁⟩).2 (e ⟨t₂, ht₂⟩).1 (e ⟨t₂, ht₂⟩).2 rfl
  exact hne (Subtype.mk.inj (e.injective (Subtype.ext heq)))

/-- Product position synchronization: if `A` is nonempty, `2 ≤ T.ncard`, and a nondegenerate
simplex `R` satisfies `CanonicalArrow R A T`, then for every `1 ≤ s` there exists a finite
configuration `X` in `ℝ^n` satisfying `CanonicalArrow X (euclidPow A s) T`. -/
theorem exists_finite_canonicalArrow_euclidPow
    {EA ER ET : Type*}
    [PseudoMetricSpace EA]
    [NormedAddCommGroup ER] [InnerProductSpace ℝ ER]
    [PseudoMetricSpace ET]
    {A : Set EA} {R : Set ER} {T : Set ET}
    (hA : A.Nonempty) (hT : 2 ≤ T.ncard) (hR : IsNondegenerateSimplex R)
    (hR_arrow : CanonicalArrow R A T) {s : ℕ} (hs : 1 ≤ s) :
    ∃ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
      X.Finite ∧ CanonicalArrow X (euclidPow A s) T := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  induction k with
  | zero =>
    obtain ⟨n₀, X₀, hX₀_fin, hX₀_cong⟩ := exists_congruent_subset_euclideanSpace hR.finite
    refine ⟨n₀, X₀, hX₀_fin,
      (hR_arrow.of_areCongruent_host hX₀_cong).of_areCongruent_monoTarget
        (areCongruent_euclidPow_one A)⟩
  | succ k ih =>
    let s' : ℕ := k + 1
    obtain ⟨ns, Xs, hXs_fin, hXs_arrow⟩ := ih (Nat.le_add_left 1 k)
    let Pos : Type := {F : Set (EuclideanSpace ℝ (Fin ns)) //
      F ⊆ Xs ∧ (euclidPow A s').AreCongruent F}
    let Pset : Set (Set (EuclideanSpace ℝ (Fin ns))) := {F | F ⊆ Xs}
    have hPset_fin : Pset.Finite := hXs_fin.finite_subsets
    have hPos_fin : Finite Pos := by
      let emb : Pos → Pset := fun p ↦ ⟨p.1, p.2.1⟩
      have hemb_inj : Function.Injective emb := fun p₁ p₂ h ↦
        Subtype.ext (congrArg (fun q : Pset ↦ q.1) h)
      have : Finite Pset := hPset_fin.to_subtype
      exact Finite.of_injective emb hemb_inj
    have hPos_nonempty : Nonempty Pos := by
      rcases hXs_arrow.elim_coloring (fun _ : Xs ↦ ()) with hmono | hrain
      · rw [hasMonoCopy_iff] at hmono
        obtain ⟨F, hF_sub, hF_cong, _⟩ := hmono
        exact ⟨⟨F, hF_sub, hF_cong⟩⟩
      · exact False.elim (not_hasRainbowCopy_const hT () hrain)
    let Ms : ℕ := Nat.card Pos
    have hMs_pos : 1 ≤ Ms := Nat.card_pos
    let ePos : Pos ≃ Fin Ms := Finite.equivFin Pos
    have hR_ramsey : R.IsEuclideanRamsey :=
      Set.isEuclideanRamsey_of_affineIndependent hR.finite hR.affineIndependent
    obtain ⟨ms, hms_univ⟩ := hR_ramsey.exists_dim hMs_pos
    obtain ⟨Qs, _, hQs_fin, hQs_arrow⟩ :=
      Set.EuclideanArrow.exists_finite_subset hR.finite hms_univ
    let Y : Set (WithLp 2 (EuclideanSpace ℝ (Fin ms) × EuclideanSpace ℝ (Fin ns))) :=
      Qs.euclidProd Xs
    have hY_fin : Y.Finite := Set.euclidProd_finite hQs_fin hXs_fin
    have hY_arrow : CanonicalArrow Y (euclidPow A (s' + 1)) T := by
      rw [canonicalArrow_iff]
      intro C χ
      by_cases hrainY : HasRainbowCopy Y χ T
      · exact Or.inr hrainY
      · refine Or.inl ?_
        have hfiber_mono : ∀ u : Qs, ∃ F : Pos,
            ∀ x (hx : x ∈ F.1) y (hy : y ∈ F.1),
              χ ⟨WithLp.toLp 2 (u.1, x), Set.toLp_mem_euclidProd_iff.mpr ⟨u.2, F.2.1 hx⟩⟩ =
              χ ⟨WithLp.toLp 2 (u.1, y), Set.toLp_mem_euclidProd_iff.mpr ⟨u.2, F.2.1 hy⟩⟩ := by
          intro u
          let f_u : EuclideanSpace ℝ (Fin ns) →
              WithLp 2 (EuclideanSpace ℝ (Fin ms) × EuclideanSpace ℝ (Fin ns)) :=
            fun x ↦ WithLp.toLp 2 (u.1, x)
          have hfu_iso : Isometry f_u := Isometry.of_dist_eq fun x₁ x₂ ↦ by
            rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num),
              show (2 : ENNReal).toReal = (2 : ℝ) by norm_num]
            change (dist u.1 u.1 ^ (2 : ℝ) + dist x₁ x₂ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = dist x₁ x₂
            rw [dist_self, Real.zero_rpow (by norm_num), zero_add, one_div,
              Real.rpow_rpow_inv dist_nonneg (by norm_num)]
          let χ_u : Xs → C := fun x ↦
            χ ⟨f_u x.1, Set.toLp_mem_euclidProd_iff.mpr ⟨u.2, x.2⟩⟩
          rcases hXs_arrow.elim_coloring χ_u with hmono_u | hrain_u
          · rw [hasMonoCopy_iff] at hmono_u
            obtain ⟨F, hF_sub, hF_cong, hF_mono⟩ := hmono_u
            exact ⟨⟨F, hF_sub, hF_cong⟩, fun x hx y hy ↦ hF_mono x hx y hy⟩
          · exfalso
            apply hrainY
            rw [hasRainbowCopy_iff] at hrain_u ⊢
            obtain ⟨T', hT'sub, hT'cong, hT'rain⟩ := hrain_u
            have hfu_sub : f_u '' T' ⊆ Y := by
              rintro _ ⟨x, hx, rfl⟩
              exact Set.toLp_mem_euclidProd_iff.mpr ⟨u.2, hT'sub hx⟩
            have hfu_cong : T'.AreCongruent (f_u '' T') :=
              Set.AreCongruent.of_isometry hfu_iso hfu_iso.injective
            refine ⟨f_u '' T', hfu_sub, hT'cong.trans hfu_cong, ?_⟩
            rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hcol
            exact congrArg f_u (hT'rain x₁ hx₁ x₂ hx₂ hcol)
        choose Fu hFu using hfiber_mono
        obtain ⟨cPos, R', hR'sub, hR'cong, hR'mono⟩ := hQs_arrow (fun u ↦ ePos (Fu u))
        let F₀ : Pos := ePos.symm cPos
        have hFu_eq : ∀ u (hu : u ∈ R'), Fu ⟨u, hR'sub hu⟩ = F₀ := fun u hu ↦
          ePos.injective (by simpa [F₀] using hR'mono u hu)
        have hPow_ne : (euclidPow A s').Nonempty := euclidPow_nonempty hA s'
        obtain ⟨x₀, hx₀⟩ : F₀.1.Nonempty := by
          obtain ⟨p₀, hp₀⟩ := hPow_ne
          have hc₀ := F₀.2.2
          rw [Set.areCongruent_def] at hc₀
          obtain ⟨e₀, _⟩ := hc₀
          exact ⟨(e₀ ⟨p₀, hp₀⟩).1, (e₀ ⟨p₀, hp₀⟩).2⟩
        let χR' : R' → C := fun u ↦
          χ ⟨WithLp.toLp 2 (u.1, x₀), Set.toLp_mem_euclidProd_iff.mpr ⟨hR'sub u.2, F₀.2.1 hx₀⟩⟩
        have hR'_arrow : CanonicalArrow R' A T := hR_arrow.of_areCongruent_host hR'cong
        rcases hR'_arrow.elim_coloring χR' with hmono_R' | hrain_R'
        · rw [hasMonoCopy_iff] at hmono_R'
          obtain ⟨A', hA'sub, hA'cong, hA'mono⟩ := hmono_R'
          let Z : Set (WithLp 2 (EuclideanSpace ℝ (Fin ms) × EuclideanSpace ℝ (Fin ns))) :=
            A'.euclidProd F₀.1
          have hZ_sub : Z ⊆ Y := Set.euclidProd_mono (hA'sub.trans hR'sub) F₀.2.1
          have hZ_cong : (euclidPow A (s' + 1)).AreCongruent Z :=
            (areCongruent_euclidProd_euclidPow A s').symm.trans (hA'cong.euclidProd F₀.2.2)
          rw [hasMonoCopy_iff]
          refine ⟨Z, hZ_sub, hZ_cong, fun p hp q hq ↦ ?_⟩
          have hp_mem := Set.mem_euclidProd_iff.mp hp
          have hq_mem := Set.mem_euclidProd_iff.mp hq
          have hp_toLp : (⟨p, hZ_sub hp⟩ : Y) =
              ⟨WithLp.toLp 2 (p.fst, p.snd),
                Set.toLp_mem_euclidProd_iff.mpr ⟨hR'sub (hA'sub hp_mem.1), F₀.2.1 hp_mem.2⟩⟩ :=
            Subtype.ext ((WithLp.equiv 2 _).symm_apply_apply p).symm
          have hq_toLp : (⟨q, hZ_sub hq⟩ : Y) =
              ⟨WithLp.toLp 2 (q.fst, q.snd),
                Set.toLp_mem_euclidProd_iff.mpr ⟨hR'sub (hA'sub hq_mem.1), F₀.2.1 hq_mem.2⟩⟩ :=
            Subtype.ext ((WithLp.equiv 2 _).symm_apply_apply q).symm
          have hp_col : χ ⟨p, hZ_sub hp⟩ = χR' ⟨p.fst, hA'sub hp_mem.1⟩ := by
            rw [hp_toLp]
            have hFup := hFu ⟨p.fst, hR'sub (hA'sub hp_mem.1)⟩
            have hEqF : Fu ⟨p.fst, hR'sub (hA'sub hp_mem.1)⟩ = F₀ :=
              hFu_eq p.fst (hA'sub hp_mem.1)
            generalize hFgen : Fu ⟨p.fst, hR'sub (hA'sub hp_mem.1)⟩ = Fcur at hFup
            rw [hEqF] at hFgen
            subst hFgen
            exact hFup p.snd hp_mem.2 x₀ hx₀
          have hq_col : χ ⟨q, hZ_sub hq⟩ = χR' ⟨q.fst, hA'sub hq_mem.1⟩ := by
            rw [hq_toLp]
            have hFuq := hFu ⟨q.fst, hR'sub (hA'sub hq_mem.1)⟩
            have hEqF : Fu ⟨q.fst, hR'sub (hA'sub hq_mem.1)⟩ = F₀ :=
              hFu_eq q.fst (hA'sub hq_mem.1)
            generalize hFgen : Fu ⟨q.fst, hR'sub (hA'sub hq_mem.1)⟩ = Fcur at hFuq
            rw [hEqF] at hFgen
            subst hFgen
            exact hFuq q.snd hq_mem.2 x₀ hx₀
          rw [hp_col, hq_col]
          exact hA'mono p.fst hp_mem.1 q.fst hq_mem.1
        · exfalso
          apply hrainY
          rw [hasRainbowCopy_iff] at hrain_R' ⊢
          obtain ⟨T', hT'sub, hT'cong, hT'rain⟩ := hrain_R'
          let g₀ : EuclideanSpace ℝ (Fin ms) →
              WithLp 2 (EuclideanSpace ℝ (Fin ms) × EuclideanSpace ℝ (Fin ns)) :=
            fun u ↦ WithLp.toLp 2 (u, x₀)
          have hg₀_iso : Isometry g₀ := Isometry.of_dist_eq fun u₁ u₂ ↦ by
            rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num),
              show (2 : ENNReal).toReal = (2 : ℝ) by norm_num]
            change (dist u₁ u₂ ^ (2 : ℝ) + dist x₀ x₀ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = dist u₁ u₂
            rw [dist_self, Real.zero_rpow (by norm_num), add_zero, one_div,
              Real.rpow_rpow_inv dist_nonneg (by norm_num)]
          have hg₀_sub : g₀ '' T' ⊆ Y := by
            rintro _ ⟨u, hu, rfl⟩
            exact Set.toLp_mem_euclidProd_iff.mpr ⟨hR'sub (hT'sub hu), F₀.2.1 hx₀⟩
          have hg₀_cong : T'.AreCongruent (g₀ '' T') :=
            Set.AreCongruent.of_isometry hg₀_iso hg₀_iso.injective
          refine ⟨g₀ '' T', hg₀_sub, hT'cong.trans hg₀_cong, ?_⟩
          rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hcol
          exact congrArg g₀ (hT'rain u₁ hu₁ u₂ hu₂ hcol)
    let Φprod := EuclideanSpace.prodEquivSum ms ns
    refine ⟨ms + ns, Φprod '' Y, hY_fin.image Φprod,
      hY_arrow.of_areCongruent_host
        (Set.AreCongruent.of_isometry Φprod.isometry Φprod.injective)⟩

end Papers.arxiv_2607_11782
