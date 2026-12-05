module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "The Moran--Hutchinson
   formula in semimetric spaces", arXiv:2608.16817, https://arxiv.org/abs/2608.16817v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_16817.Attractor

/-!
# Symbolic Coding Map and Invariant Probability Measure on Semimetric Attractors

This module formalizes Section 3 of Kazuki Okamura, *The Moran--Hutchinson formula in semimetric
spaces* (`arXiv:2608.16817v1`):
- Finite-word compositions `wordMap`, prefix words `prefixWord`, and diameter contraction along
  cylinders $f_{\xi|_n}(K)$.
- Singleton cylinder intersection $\bigcap_{n \ge 1} f_{\xi|_n}(K) = \{\Psi(\xi)\}$
  (`Papers.arxiv_2608_16817.iInter_prefixWord_image_eq_singleton`) and continuity and
  surjectivity of the coding map $\Psi : (\mathbb{N} \to \mathrm{Fin}\,\ell) \to K$
  (`Papers.arxiv_2608_16817.codingMap_continuous_and_surjective`).
- Existence of an invariant Borel probability measure
  $\mu_{\mathbf{p}} = \sum_{j=1}^\ell p_j \mu_{\mathbf{p}} \circ f_j^{-1}$ supported on $K$
  (`Papers.arxiv_2608_16817.exists_invariant_borel_probMeasure`).
-/

public section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_16817

/-! ### Coding map and invariant probability measure (Section 3) -/

section InvariantMeasure

variable {X : Type*}

/-- Finite-word composition $f_w = f_{w_1} \circ \cdots \circ f_{w_m}$ with
$f_{[]} = \mathrm{id}$. -/
def wordMap {ℓ : ℕ} (f : Fin ℓ → X → X) : List (Fin ℓ) → X → X
  | [] => id
  | j :: w => f j ∘ wordMap f w

/-- Empty-word composition is the identity map. -/
@[simp]
theorem wordMap_nil {ℓ : ℕ} (f : Fin ℓ → X → X) : wordMap f [] = id := by rfl

/-- Prepending symbol `j` composes `f j` on the left of `wordMap f w`. -/
@[simp]
theorem wordMap_cons {ℓ : ℕ} (f : Fin ℓ → X → X) (j : Fin ℓ) (w : List (Fin ℓ)) :
    wordMap f (j :: w) = f j ∘ wordMap f w := by rfl

/-- Single-symbol word composition equals `f j`. -/
theorem wordMap_singleton {ℓ : ℕ} (f : Fin ℓ → X → X) (j : Fin ℓ) :
    wordMap f [j] = f j := by rfl

/-- Concatenation of finite words corresponds to composition of `wordMap`s. -/
theorem wordMap_append {ℓ : ℕ} (f : Fin ℓ → X → X) (w₁ w₂ : List (Fin ℓ)) :
    wordMap f (w₁ ++ w₂) = wordMap f w₁ ∘ wordMap f w₂ := by
  induction w₁ with
  | nil => simp
  | cons j w₁ ih =>
    ext x
    simp [ih]

/-- Length-$n$ prefix $\xi|_n = [\xi_0, \dots, \xi_{n-1}]$ of an infinite symbol sequence
$\xi : \mathbb{N} \to \mathrm{Fin}\,\ell$. -/
def prefixWord {ℓ : ℕ} (ξ : ℕ → Fin ℓ) (n : ℕ) : List (Fin ℓ) :=
  List.ofFn fun i : Fin n ↦ ξ i

/-- Equational unfolding of `prefixWord`. -/
theorem prefixWord_def {ℓ : ℕ} (ξ : ℕ → Fin ℓ) (n : ℕ) :
    prefixWord ξ n = List.ofFn fun i : Fin n ↦ ξ i := by rfl

/-- Length-zero prefix of `ξ` is the empty list. -/
@[simp]
theorem prefixWord_zero {ℓ : ℕ} (ξ : ℕ → Fin ℓ) : prefixWord ξ 0 = [] := by rfl

/-- Extending `prefixWord ξ n` to length `n + 1` appends `[ξ n]`. -/
theorem prefixWord_succ {ℓ : ℕ} (ξ : ℕ → Fin ℓ) (n : ℕ) :
    prefixWord ξ (n + 1) = prefixWord ξ n ++ [ξ n] := by
  rw [prefixWord_def, prefixWord_def, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- Head-tail decomposition of `prefixWord ξ (n + 1)`. -/
theorem prefixWord_succ_cons {ℓ : ℕ} (ξ : ℕ → Fin ℓ) (n : ℕ) :
    prefixWord ξ (n + 1) = ξ 0 :: prefixWord (fun i ↦ ξ (i + 1)) n := by
  simp [prefixWord_def, List.ofFn_succ]

/-- The length of `prefixWord ξ n` is `n`. -/
@[simp]
theorem prefixWord_length {ℓ : ℕ} (ξ : ℕ → Fin ℓ) (n : ℕ) :
    (prefixWord ξ n).length = n := by
  simp [prefixWord_def]

/-- Continuity of `wordMap f w` when each `f j` is a semimetric $\phi_j$-contraction. -/
theorem wordMap_continuous {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ}
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j)) (w : List (Fin ℓ)) :
    @Continuous X X (semimetricTopology c) (semimetricTopology c) (wordMap f w) := by
  let _ : TopologicalSpace X := semimetricTopology c
  induction w with
  | nil => exact continuous_id
  | cons j w ih => exact ((hf j).continuous hc.isSemimetric).comp ih

/-- Contraction estimate for `wordMap f w` under $\phi = \max_j \phi_j$. -/
theorem wordMap_contraction {c : X → X → ℝ} (hc : IsSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    (w : List (Fin ℓ)) (x y : X) :
    c (wordMap f w x) (wordMap f w y) ≤ (supComparisonFunction φ)^[w.length] (c x y) := by
  let ψ := supComparisonFunction φ
  have hψ : IsComparisonFunction ψ :=
    (isRightContinuousComparisonFunction_supComparisonFunction hφ).isComparisonFunction
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [wordMap_cons, Function.comp_apply, List.length_cons, Function.iterate_succ_apply']
    have h1 : c (f j (wordMap f w x)) (f j (wordMap f w y)) ≤
        ψ (c (wordMap f w x) (wordMap f w y)) := by
      refine ((isSemimetricPhiContraction_iff.mp (hf j)).2 _ _).trans ?_
      rw [show ψ (c (wordMap f w x) (wordMap f w y)) = _ from
        supComparisonFunction_apply φ (c (wordMap f w x) (wordMap f w y))]
      exact Finset.le_sup' (fun i : Fin ℓ ↦ φ i (c (wordMap f w x) (wordMap f w y)))
        (Finset.mem_univ j)
    exact h1.trans (hψ.monotoneOn (hc.nonneg _ _) (hψ.iterate_nonneg w.length (hc.nonneg x y)) ih)

/-- Diameter contraction of $f_w(A)$ for any subset $A \subseteq X$. -/
theorem semimetricDiam_wordMap_image_le {c : X → X → ℝ} (hc : IsSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    (w : List (Fin ℓ)) {A : Set X} (hA : semimetricDiam c A < ⊤) :
    semimetricDiam c (wordMap f w '' A) ≤
      ENNReal.ofReal ((supComparisonFunction φ)^[w.length] (semimetricDiam c A).toReal) := by
  let ψ := supComparisonFunction φ
  have hψ : IsComparisonFunction ψ :=
    (isRightContinuousComparisonFunction_supComparisonFunction hφ).isComparisonFunction
  refine semimetricDiam_le_iff.mpr ?_
  rintro _ ⟨x, hxA, rfl⟩ _ ⟨y, hyA, rfl⟩
  have hxy_le : c x y ≤ (semimetricDiam c A).toReal := by
    have h1 := ofReal_le_semimetricDiam (c := c) hxA hyA
    rw [← ENNReal.ofReal_toReal hA.ne] at h1
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
  have h1 := wordMap_contraction hc hφ hf w x y
  have h2 := hψ.monotoneOn_iterate w.length (hc.nonneg x y) ENNReal.toReal_nonneg hxy_le
  exact ENNReal.ofReal_le_ofReal (h1.trans h2)

/-- Inclusion $f_w(K) \subseteq K$ when $K = \bigcup_j f_j(K)$. -/
theorem wordMap_image_subset_attractor {ℓ : ℕ} {f : Fin ℓ → X → X} {K : Set X}
    (hK : K = ⋃ j : Fin ℓ, f j '' K) (w : List (Fin ℓ)) :
    wordMap f w '' K ⊆ K := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [wordMap_cons, image_comp]
    refine (image_mono ih).trans ?_
    exact (subset_iUnion (fun i : Fin ℓ ↦ f i '' K) j).trans hK.symm.subset

/-- Antitonicity $f_{\xi|_n}(K) \subseteq f_{\xi|_m}(K)$ for $m \le n$. -/
theorem prefixWord_image_antitone {ℓ : ℕ} {f : Fin ℓ → X → X} {K : Set X}
    (hK : K = ⋃ j : Fin ℓ, f j '' K) (ξ : ℕ → Fin ℓ) {m n : ℕ} (hmn : m ≤ n) :
    wordMap f (prefixWord ξ n) '' K ⊆ wordMap f (prefixWord ξ m) '' K := by
  induction hmn with
  | refl => exact Subset.rfl
  | @step k _ ih =>
    refine Subset.trans ?_ ih
    rw [prefixWord_succ, wordMap_append, image_comp]
    exact image_mono (wordMap_image_subset_attractor hK [ξ k])

/-- For every $\xi \in \{1, \dots, \ell\}^{\mathbb{N}}$, the intersection
$\bigcap_{n \ge 1} f_{\xi|_n}(K)$ is a singleton contained in $K$. -/
theorem iInter_prefixWord_image_eq_singleton {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) (ξ : ℕ → Fin ℓ) :
    ∃ x ∈ (K : Set X), (⋂ n : ℕ, wordMap f (prefixWord ξ (n + 1)) '' (K : Set X)) = {x} := by
  let _ : TopologicalSpace X := semimetricTopology c
  have _ : T2Space X := t2Space_semimetricTopology hc
  have hne_inter : (⋂ n : ℕ, wordMap f (prefixWord ξ (n + 1)) '' (K : Set X)).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ wordMap f (prefixWord ξ (n + 1)) '' (K : Set X))
      (fun n ↦ prefixWord_image_antitone hK ξ (Nat.le_succ (n + 1)))
      (fun _ ↦ K.nonempty.image _)
      (K.isCompact.image (wordMap_continuous hc hf _))
      (fun _ ↦ (K.isCompact.image (wordMap_continuous hc hf _)).isClosed)
  obtain ⟨x, hx_inter⟩ := hne_inter
  have hxK : x ∈ (K : Set X) :=
    wordMap_image_subset_attractor hK (prefixWord ξ 1) (mem_iInter.mp hx_inter 0)
  refine ⟨x, hxK, Subset.antisymm (fun y hy_inter ↦ ?_) (singleton_subset_iff.mpr hx_inter)⟩
  rw [mem_singleton_iff]
  have hdiamK : semimetricDiam c (K : Set X) < ⊤ :=
    semimetricDiam_lt_top_of_isCompact hc hnorm K.isCompact
  let ψ := supComparisonFunction φ
  have hψ : IsComparisonFunction ψ :=
    (isRightContinuousComparisonFunction_supComparisonFunction hφ).isComparisonFunction
  have hc_xy : c y x = 0 := by
    refine le_antisymm ?_ (hc.isSemimetric.nonneg y x)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hψ.tendsto_iterate_of_nonneg ENNReal.toReal_nonneg).eventually (Iio_mem_nhds hε))
    have hyN := mem_iInter.mp hy_inter N
    have hxN := mem_iInter.mp hx_inter N
    have hdiam_le := semimetricDiam_wordMap_image_le hc.isSemimetric hφ hf
      (prefixWord ξ (N + 1)) hdiamK
    rw [prefixWord_length] at hdiam_le
    have h1 : ENNReal.ofReal (c y x) ≤
        ENNReal.ofReal (ψ^[N + 1] (semimetricDiam c (K : Set X)).toReal) :=
      (ofReal_le_semimetricDiam hyN hxN).trans hdiam_le
    have h2 : c y x ≤ ψ^[N + 1] (semimetricDiam c (K : Set X)).toReal :=
      (ENNReal.ofReal_le_ofReal_iff (hψ.iterate_nonneg (N + 1) ENNReal.toReal_nonneg)).mp h1
    exact h2.trans (hN (N + 1) (Nat.le_add_right N 1)).le
  exact hc.isSemimetric.eq_of_eq_zero hc_xy

/-- The coding map $\Psi : (\mathbb{N} \to \mathrm{Fin}\,\ell) \to K$ sending $\xi$ to the unique
point of $\bigcap_{n \ge 1} f_{\xi|_n}(K)$. -/
noncomputable def codingMap {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (ξ : ℕ → Fin ℓ) : K :=
  ⟨(iInter_prefixWord_image_eq_singleton hc hnorm hφ hf hK ξ).choose,
    (iInter_prefixWord_image_eq_singleton hc hnorm hφ hf hK ξ).choose_spec.1⟩

/-- Equational unfolding of `codingMap`. -/
theorem codingMap_def {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (ξ : ℕ → Fin ℓ) :
    codingMap hc hnorm hφ hf hK ξ =
      ⟨(iInter_prefixWord_image_eq_singleton hc hnorm hφ hf hK ξ).choose,
        (iInter_prefixWord_image_eq_singleton hc hnorm hφ hf hK ξ).choose_spec.1⟩ := by
  rfl

/-- Every value of `codingMap` lies in the attractor `K`. -/
theorem codingMap_mem_attractor {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (ξ : ℕ → Fin ℓ) :
    (codingMap hc hnorm hφ hf hK ξ : X) ∈ (K : Set X) :=
  (codingMap hc hnorm hφ hf hK ξ).2

/-- Uniqueness characterization of `codingMap`: any point in $\bigcap_{n \ge 1} f_{\xi|_n}(K)$
equals $\Psi(\xi)$. -/
theorem codingMap_eq_of_mem_iInter {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (ξ : ℕ → Fin ℓ) {x : X}
    (hx : x ∈ ⋂ n : ℕ, wordMap f (prefixWord ξ (n + 1)) '' (K : Set X)) :
    (codingMap hc hnorm hφ hf hK ξ : X) = x := by
  have hsing := (iInter_prefixWord_image_eq_singleton hc hnorm hφ hf hK ξ).choose_spec.2
  rw [hsing] at hx
  rw [codingMap_def]
  exact (mem_singleton_iff.mp hx).symm

/-- For every $n \in \mathbb{N}$, $\Psi(\xi) \in f_{\xi|_n}(K)$. -/
theorem codingMap_mem_prefixWord_image {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (ξ : ℕ → Fin ℓ) (n : ℕ) :
    (codingMap hc hnorm hφ hf hK ξ : X) ∈ wordMap f (prefixWord ξ n) '' (K : Set X) := by
  have hsing := (iInter_prefixWord_image_eq_singleton hc hnorm hφ hf hK ξ).choose_spec.2
  have hmem : (codingMap hc hnorm hφ hf hK ξ : X) ∈
      ⋂ m : ℕ, wordMap f (prefixWord ξ (m + 1)) '' (K : Set X) := by
    rw [hsing, codingMap_def]; rfl
  cases n with
  | zero => simp
  | succ n => exact mem_iInter.mp hmem n

/-- Shift equivariance $\Psi(\xi) = f_{\xi_0}(\Psi(\tilde{\xi}))$ where
$\tilde{\xi}_i = \xi_{i+1}$. -/
theorem codingMap_shift {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (ξ : ℕ → Fin ℓ) :
    (codingMap hc hnorm hφ hf hK ξ : X) =
      f (ξ 0) (codingMap hc hnorm hφ hf hK (fun i ↦ ξ (i + 1)) : X) := by
  refine codingMap_eq_of_mem_iInter hc hnorm hφ hf hK ξ (mem_iInter.mpr fun n ↦ ?_)
  rw [prefixWord_succ_cons, wordMap_cons, image_comp]
  exact mem_image_of_mem _ (codingMap_mem_prefixWord_image hc hnorm hφ hf hK _ n)

/-- The coding map $\Psi : (\mathbb{N} \to \mathrm{Fin}\,\ell) \to K$ is a continuous surjection.
-/
theorem codingMap_continuous_and_surjective {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) :
    @Continuous (ℕ → Fin ℓ) K Pi.topologicalSpace
        (@instTopologicalSpaceSubtype X (· ∈ (K : Set X)) (semimetricTopology c))
        (codingMap hc hnorm hφ hf hK) ∧
      Function.Surjective (codingMap hc hnorm hφ hf hK) := by
  let _ : TopologicalSpace X := semimetricTopology c
  let ψ := supComparisonFunction φ
  have hψ : IsComparisonFunction ψ :=
    (isRightContinuousComparisonFunction_supComparisonFunction hφ).isComparisonFunction
  have hdiamK : semimetricDiam c (K : Set X) < ⊤ :=
    semimetricDiam_lt_top_of_isCompact hc hnorm K.isCompact
  refine ⟨?_, ?_⟩
  · rw [continuous_induced_rng, continuous_iff_continuousAt]
    intro ξ; rw [continuousAt_def]; intro U hU
    obtain ⟨ε, hε, hball⟩ := (mem_nhds_semimetricTopology_iff hc).mp hU
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hψ.tendsto_iterate_of_nonneg ENNReal.toReal_nonneg).eventually (Iio_mem_nhds hε))
    let V : Set (ℕ → Fin ℓ) := {η | ∀ i < N, η i = ξ i}
    have hV_open : IsOpen V := by
      have hEq : V = ⋂ i ∈ Finset.range N, {η : ℕ → Fin ℓ | η i = ξ i} := by ext η; simp [V]
      rw [hEq]
      exact isOpen_biInter_finset fun i _ ↦
        (isOpen_discrete ({ξ i} : Set (Fin ℓ))).preimage (f := fun η : ℕ → Fin ℓ ↦ η i)
          (continuous_apply i)
    refine Filter.mem_of_superset (hV_open.mem_nhds fun i _ ↦ rfl) fun η hηV ↦ hball ?_
    have hpref_eq : prefixWord η N = prefixWord ξ N := by
      rw [prefixWord_def, prefixWord_def, List.ofFn_inj]; funext ⟨i, hi⟩; exact hηV i hi
    have hξ_mem := codingMap_mem_prefixWord_image hc hnorm hφ hf hK ξ N
    have hη_mem := hpref_eq ▸ codingMap_mem_prefixWord_image hc hnorm hφ hf hK η N
    have hdiam_le := semimetricDiam_wordMap_image_le hc.isSemimetric hφ hf (prefixWord ξ N) hdiamK
    rw [prefixWord_length] at hdiam_le
    have h1 := (ofReal_le_semimetricDiam hξ_mem hη_mem).trans hdiam_le
    exact ((ENNReal.ofReal_le_ofReal_iff
      (hψ.iterate_nonneg N ENNReal.toReal_nonneg)).mp h1).trans_lt (hN N le_rfl)
  · rintro ⟨x, hxK⟩
    have hstep : ∀ y ∈ (K : Set X), ∃ p : Fin ℓ × X, p.2 ∈ (K : Set X) ∧ f p.1 p.2 = y := by
      intro y hyK; rw [hK, mem_iUnion] at hyK
      obtain ⟨j, z, hzK, rfl⟩ := hyK; exact ⟨(j, z), hzK, rfl⟩
    let chain : ℕ → {y : X // y ∈ (K : Set X)} := Nat.rec ⟨x, hxK⟩ fun _ prev ↦
      ⟨(hstep prev.1 prev.2).choose.2, (hstep prev.1 prev.2).choose_spec.1⟩
    let ξ : ℕ → Fin ℓ := fun n ↦ (hstep (chain n).1 (chain n).2).choose.1
    have hchain_eq : ∀ n : ℕ, f (ξ n) (chain (n + 1)).1 = (chain n).1 := fun n ↦
      (hstep (chain n).1 (chain n).2).choose_spec.2
    have h_iter : ∀ n : ℕ, (chain 0).1 = wordMap f (prefixWord ξ n) (chain n).1 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [prefixWord_succ, wordMap_append, Function.comp_apply, wordMap_singleton,
          hchain_eq n, ih]
    have hx_mem_pref : ∀ n : ℕ, x ∈ wordMap f (prefixWord ξ (n + 1)) '' (K : Set X) := fun n ↦ by
      rw [prefixWord_succ, wordMap_append, image_comp]
      exact ⟨(chain n).1, ⟨(chain (n + 1)).1, (chain (n + 1)).2, hchain_eq n⟩, (h_iter n).symm⟩
    exact ⟨ξ, Subtype.ext <| codingMap_eq_of_mem_iInter hc hnorm hφ hf hK ξ
      (mem_iInter.mpr hx_mem_pref)⟩

/-- Discrete probability measure $\iota_{\mathbf{p}}$ on `Fin ℓ` with
$\iota_{\mathbf{p}}(\{j\}) = p_j$. -/
noncomputable def probWeightsMeasure {ℓ : ℕ} (p : Fin ℓ → ℝ) : Measure (Fin ℓ) :=
  Measure.sum fun j : Fin ℓ ↦ ENNReal.ofReal (p j) • Measure.dirac j

/-- Equational unfolding of `probWeightsMeasure`. -/
theorem probWeightsMeasure_def {ℓ : ℕ} (p : Fin ℓ → ℝ) :
    probWeightsMeasure p =
      Measure.sum fun j : Fin ℓ ↦ ENNReal.ofReal (p j) • Measure.dirac j := by
  rfl

/-- Weight of singleton `{j}` under `probWeightsMeasure p`. -/
@[simp]
theorem probWeightsMeasure_singleton {ℓ : ℕ} (p : Fin ℓ → ℝ) (j : Fin ℓ) :
    probWeightsMeasure p {j} = ENNReal.ofReal (p j) := by
  rw [probWeightsMeasure_def, Measure.sum_apply _ (measurableSet_singleton j),
    tsum_fintype, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- `probWeightsMeasure p` is a probability measure whenever $p_j > 0$ and $\sum_j p_j = 1$. -/
theorem isProbabilityMeasure_probWeightsMeasure {ℓ : ℕ} {p : Fin ℓ → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j : Fin ℓ, p j = 1) :
    IsProbabilityMeasure (probWeightsMeasure p) := by
  refine ⟨?_⟩
  rw [probWeightsMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hp_pos j).le, hp_sum, ENNReal.ofReal_one]

/-- Product probability measure $\nu_{\mathbf{p}} = \iota_{\mathbf{p}}^{\otimes \mathbb{N}}$ on
$\Omega = \mathbb{N} \to \mathrm{Fin}\,\ell$. -/
noncomputable def symbolProductMeasure {ℓ : ℕ} (p : Fin ℓ → ℝ) : Measure (ℕ → Fin ℓ) :=
  Measure.infinitePi fun _ : ℕ ↦ probWeightsMeasure p

/-- Equational unfolding of `symbolProductMeasure`. -/
theorem symbolProductMeasure_def {ℓ : ℕ} (p : Fin ℓ → ℝ) :
    symbolProductMeasure p = Measure.infinitePi fun _ : ℕ ↦ probWeightsMeasure p := by
  rfl

/-- `symbolProductMeasure p` is a probability measure whenever $p_j > 0$ and $\sum_j p_j = 1$. -/
theorem isProbabilityMeasure_symbolProductMeasure {ℓ : ℕ} (p : Fin ℓ → ℝ)
    (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j : Fin ℓ, p j = 1) :
    IsProbabilityMeasure (symbolProductMeasure p) := by
  have _ : IsProbabilityMeasure (probWeightsMeasure p) :=
    isProbabilityMeasure_probWeightsMeasure hp_pos hp_sum
  rw [symbolProductMeasure_def]; infer_instance

/-- Factorization of `symbolProductMeasure` along the first coordinate $\xi_0$ and tail shift
$\tilde{\xi}_i = \xi_{i+1}$. -/
theorem symbolProductMeasure_head_shift {ℓ : ℕ} (p : Fin ℓ → ℝ) (hp_pos : ∀ j, 0 < p j)
    (hp_sum : ∑ j : Fin ℓ, p j = 1) (j : Fin ℓ) {E : Set (ℕ → Fin ℓ)} (hE : MeasurableSet E) :
    symbolProductMeasure p {ξ | ξ 0 = j ∧ (fun i ↦ ξ (i + 1)) ∈ E} =
      ENNReal.ofReal (p j) * symbolProductMeasure p E := by
  have _ : IsProbabilityMeasure (probWeightsMeasure p) :=
    isProbabilityMeasure_probWeightsMeasure hp_pos hp_sum
  let ν := symbolProductMeasure p
  let shift : (ℕ → Fin ℓ) → (ℕ → Fin ℓ) := fun ξ i ↦ ξ (i + 1)
  have hshift_meas : Measurable shift := Measurable.of_eval fun i ↦ measurable_pi_apply (i + 1)
  let A₀ : Set (ℕ → Fin ℓ) := {ξ | ξ 0 = j}
  have hpj_ne_zero : ENNReal.ofReal (p j) ≠ 0 := (ENNReal.ofReal_pos.mpr (hp_pos j)).ne'
  have hpj_ne_top : ENNReal.ofReal (p j) ≠ ⊤ := ENNReal.ofReal_ne_top
  let μ_j : Measure (ℕ → Fin ℓ) := (ENNReal.ofReal (p j))⁻¹ • (ν.restrict A₀).map shift
  have hμ_j_eq : μ_j = Measure.infinitePi fun _ : ℕ ↦ probWeightsMeasure p := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    have hcyl_meas : MeasurableSet ((s : Set ℕ).pi t) :=
      MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
    simp only [μ_j, smul_apply, Measure.map_apply hshift_meas hcyl_meas,
      Measure.restrict_apply (hcyl_meas.preimage hshift_meas), smul_eq_mul]
    let s' : Finset ℕ := insert 0 (s.image (· + 1))
    let u : ℕ → Set (Fin ℓ) := fun k ↦ if k = 0 then {j} else t (k - 1)
    have hpre_eq : shift ⁻¹' ((s : Set ℕ).pi t) ∩ A₀ = (s' : Set ℕ).pi u := by
      ext ξ
      simp only [mem_inter_iff, mem_preimage, Set.mem_pi, Finset.mem_coe, A₀, mem_ofPred_eq,
        s', Finset.mem_insert, Finset.mem_image, u, shift]
      constructor
      · rintro ⟨h1, h0⟩ k (rfl | ⟨i, hi, rfl⟩)
        · simp [h0]
        · simp [h1 i hi]
      · intro h
        refine ⟨fun i hi ↦ ?_, by simpa using h 0 (by simp)⟩
        have hmem : i + 1 ∈ s' := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
        simpa using h (i + 1) (by simpa [s'] using hmem)
    change (ENNReal.ofReal (p j))⁻¹ * ν (shift ⁻¹' ((s : Set ℕ).pi t) ∩ A₀) = _
    rw [hpre_eq, show ν = _ from symbolProductMeasure_def p, Measure.infinitePi_pi]
    · have h0_not_mem : (0 : ℕ) ∉ s.image (· + 1) := by simp
      have hprod : ∏ k ∈ s', probWeightsMeasure p (u k) =
          probWeightsMeasure p {j} * ∏ i ∈ s, probWeightsMeasure p (t i) := by
        dsimp [s']
        rw [Finset.prod_insert h0_not_mem, Finset.prod_image (fun a _ b _ h ↦ Nat.succ.inj h)]
        simp [u]
      rw [hprod, probWeightsMeasure_singleton p j, ← mul_assoc,
        ENNReal.inv_mul_cancel hpj_ne_zero hpj_ne_top, one_mul]
    · rintro k hk
      simp only [s', Finset.mem_insert, Finset.mem_image] at hk
      rcases hk with rfl | ⟨i, _, rfl⟩ <;> simp [u]
  have hval := congrArg (fun m : Measure (ℕ → Fin ℓ) ↦ m E) hμ_j_eq
  simp only [μ_j, smul_apply, Measure.map_apply hshift_meas hE,
    Measure.restrict_apply (hE.preimage hshift_meas), smul_eq_mul] at hval
  have hset_eq : shift ⁻¹' E ∩ A₀ = {ξ | ξ 0 = j ∧ (fun i ↦ ξ (i + 1)) ∈ E} := by
    ext ξ; simp [shift, A₀, and_comm]
  change (ENNReal.ofReal (p j))⁻¹ * ν (shift ⁻¹' E ∩ A₀) = _ at hval
  rw [hset_eq] at hval
  calc ν {ξ | ξ 0 = j ∧ (fun i ↦ ξ (i + 1)) ∈ E}
      = ENNReal.ofReal (p j) * ((ENNReal.ofReal (p j))⁻¹ *
          ν {ξ | ξ 0 = j ∧ (fun i ↦ ξ (i + 1)) ∈ E}) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hpj_ne_zero hpj_ne_top, one_mul]
    _ = ENNReal.ofReal (p j) * symbolProductMeasure p E := by
        rw [hval, symbolProductMeasure_def]

/-- The invariant Borel probability measure $\mu_{\mathbf{p}} = \Psi_*(\nu_{\mathbf{p}})$ on
$(X, \mathcal{B}(\sigma_c))$ supported on the attractor $K$. -/
noncomputable def invariantMeasure {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (p : Fin ℓ → ℝ) :
    @Measure X (@borel X (semimetricTopology c)) :=
  @Measure.map (ℕ → Fin ℓ) X _ (@borel X (semimetricTopology c))
    (Subtype.val ∘ codingMap hc hnorm hφ hf hK) (symbolProductMeasure p)

/-- Equational unfolding of `invariantMeasure`. -/
theorem invariantMeasure_def {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (p : Fin ℓ → ℝ) :
    invariantMeasure hc hnorm hφ hf hK p =
      @Measure.map (ℕ → Fin ℓ) X _ (@borel X (semimetricTopology c))
        (Subtype.val ∘ codingMap hc hnorm hφ hf hK) (symbolProductMeasure p) := by
  rfl

/-- Evaluation of `invariantMeasure` on a Borel measurable subset $A \subseteq X$. -/
theorem invariantMeasure_apply {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (p : Fin ℓ → ℝ) {A : Set X}
    (hA : @MeasurableSet X (@borel X (semimetricTopology c)) A) :
    invariantMeasure hc hnorm hφ hf hK p A =
      symbolProductMeasure p ((Subtype.val ∘ codingMap hc hnorm hφ hf hK) ⁻¹' A) := by
  let _ : TopologicalSpace X := semimetricTopology c
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hΨ_cont : Continuous (codingMap hc hnorm hφ hf hK) :=
    (codingMap_continuous_and_surjective hc hnorm hφ hf hK).1
  have hemb_meas : Measurable (Subtype.val ∘ codingMap hc hnorm hφ hf hK) :=
    (continuous_subtype_val.comp hΨ_cont).measurable
  rw [invariantMeasure_def]
  exact Measure.map_apply hemb_meas hA

/-- For positive weights $p_1, \dots, p_\ell > 0$ with $\sum_{j=1}^\ell p_j = 1$,
$\mu_{\mathbf{p}}$ is a Borel probability measure supported on $K$ ($\mu_{\mathbf{p}}(K^c) = 0$)
satisfying $\mu_{\mathbf{p}}(A) = \sum_{j=1}^\ell p_j \mu_{\mathbf{p}}(f_j^{-1}(A))$ for every
Borel measurable set $A \subseteq X$ and
$\mu_{\mathbf{p}} = \sum_{j=1}^\ell p_j \mu_{\mathbf{p}} \circ f_j^{-1}$. -/
theorem exists_invariant_borel_probMeasure {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (p : Fin ℓ → ℝ) (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j : Fin ℓ, p j = 1) :
    let _ : MeasurableSpace X := @borel X (semimetricTopology c)
    let μ := invariantMeasure hc hnorm hφ hf hK p
    IsProbabilityMeasure μ ∧ μ (K : Set X)ᶜ = 0 ∧
      (∀ A : Set X, MeasurableSet A →
        μ A = ∑ j : Fin ℓ, ENNReal.ofReal (p j) * μ (f j ⁻¹' A)) ∧
      μ = Measure.sum (fun j : Fin ℓ ↦ ENNReal.ofReal (p j) • Measure.map (f j) μ) := by
  let _ : TopologicalSpace X := semimetricTopology c
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have _ : T2Space X := t2Space_semimetricTopology hc
  let Ψ := codingMap hc hnorm hφ hf hK
  let μ := invariantMeasure hc hnorm hφ hf hK p
  have hΨ_cont : Continuous Ψ := (codingMap_continuous_and_surjective hc hnorm hφ hf hK).1
  have hemb_meas : Measurable (Subtype.val ∘ Ψ) :=
    (continuous_subtype_val.comp hΨ_cont).measurable
  have _ : IsProbabilityMeasure (symbolProductMeasure p) :=
    isProbabilityMeasure_symbolProductMeasure p hp_pos hp_sum
  have hprob : IsProbabilityMeasure μ := by
    rw [show μ = _ from invariantMeasure_def hc hnorm hφ hf hK p]
    exact (Measure.isProbabilityMeasure_map_iff hemb_meas.aemeasurable).mpr inferInstance
  have hsupp : μ (K : Set X)ᶜ = 0 := by
    have hKc_meas : MeasurableSet (K : Set X)ᶜ := K.isCompact.isClosed.measurableSet.compl
    change invariantMeasure hc hnorm hφ hf hK p (K : Set X)ᶜ = 0
    rw [invariantMeasure_apply hc hnorm hφ hf hK p hKc_meas]
    have hempty : (Subtype.val ∘ codingMap hc hnorm hφ hf hK) ⁻¹' (K : Set X)ᶜ = ∅ := by
      ext ξ
      simp
    rw [hempty, measure_empty]
  have hf_meas : ∀ j : Fin ℓ, Measurable (f j) := fun j ↦
    ((hf j).continuous hc.isSemimetric).measurable
  have hinv : ∀ A : Set X, MeasurableSet A →
      μ A = ∑ j : Fin ℓ, ENNReal.ofReal (p j) * μ (f j ⁻¹' A) := by
    intro A hA
    change invariantMeasure hc hnorm hφ hf hK p A =
      ∑ j : Fin ℓ, ENNReal.ofReal (p j) * invariantMeasure hc hnorm hφ hf hK p (f j ⁻¹' A)
    rw [invariantMeasure_apply hc hnorm hφ hf hK p hA]
    have hpart : (Subtype.val ∘ Ψ) ⁻¹' A =
        ⋃ j : Fin ℓ, ({ξ : ℕ → Fin ℓ | ξ 0 = j} ∩ ((Subtype.val ∘ Ψ) ⁻¹' A)) := by
      ext ξ; simp
    rw [hpart, measure_iUnion, tsum_fintype]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [invariantMeasure_apply hc hnorm hφ hf hK p (hf_meas j hA)]
      have hset : ({ξ : ℕ → Fin ℓ | ξ 0 = j} ∩ ((Subtype.val ∘ Ψ) ⁻¹' A)) =
          {ξ : ℕ → Fin ℓ | ξ 0 = j ∧
            (fun i ↦ ξ (i + 1)) ∈ (Subtype.val ∘ Ψ) ⁻¹' (f j ⁻¹' A)} := by
        ext ξ
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Function.comp_apply]
        constructor
        · rintro ⟨rfl, hAξ⟩
          refine ⟨rfl, ?_⟩
          rwa [← codingMap_shift hc hnorm hφ hf hK ξ]
        · rintro ⟨rfl, hAξ⟩
          refine ⟨rfl, ?_⟩
          rw [codingMap_shift hc hnorm hφ hf hK ξ]
          exact hAξ
      rw [hset]
      exact symbolProductMeasure_head_shift p hp_pos hp_sum j (hemb_meas (hf_meas j hA))
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro ξ ⟨hi, _⟩ ⟨hj, _⟩
      exact hij (hi.symm.trans hj)
    · intro j
      exact ((measurableSet_singleton j).preimage (measurable_pi_apply 0)).inter (hemb_meas hA)
  refine ⟨hprob, hsupp, hinv, ?_⟩
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_fintype, hinv A hA]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (hf_meas j) hA]

end InvariantMeasure

end Papers.arxiv_2608_16817
