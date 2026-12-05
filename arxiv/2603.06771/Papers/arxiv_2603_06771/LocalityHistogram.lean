module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo D. Viñambres, Miguel Yermo, Silvia R.
   Alcaraz, Oscar G. Lorenzo, Francisco F. Rivera, José C. Cabaleiro, "Efficient Neighbourhood
   Search in 3D Point Clouds Through Space-Filling Curves and Linear Octrees", arXiv:2603.06771,
   https://arxiv.org/abs/2603.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06771.KNNSearch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# kNN Locality Histograms, Fisher-Pearson Skewness, and Octree Memory Model

This module formalizes Section 5.2 (Definition 3, kNN locality histograms $H_k$, and Fisher-Pearson
skewness $G_1$) and Section 7.5 (Equation (1) and Table 4 analytical memory-overhead model) of
Viñambres et al. (`arXiv:2603.06771`).

## Main definitions

* `Papers.«arxiv-2603.06771».knnDistCount` — per-point count
  $D_k(i, d) = |\{j \in \mathcal{N}_k(i) : |i - j| = d\}|$ (`main.tex:590`).
* `Papers.«arxiv-2603.06771».knnLocalityHistogram` — kNN locality histogram
  $H_k(d) = \sum_{i=0}^{N-1} D_k(i, d)$ (`main.tex:592`).
* `Papers.«arxiv-2603.06771».IsKNNSet` — exact Euclidean $k$-nearest-neighbour set specification.
* `Papers.«arxiv-2603.06771».histWeight`, `Papers.«arxiv-2603.06771».histMean`,
  `Papers.«arxiv-2603.06771».histCentralMoment`, `Papers.«arxiv-2603.06771».histVar`,
  `Papers.«arxiv-2603.06771».histStd`, `Papers.«arxiv-2603.06771».fisherPearsonSkewness` —
  moments and Fisher-Pearson skewness $G_1$ of a finite frequency histogram (`main.tex:606`).
* `Papers.«arxiv-2603.06771».memoryOverhead`, `Papers.«arxiv-2603.06771».totalMemoryBytes` —
  analytical octree memory overhead $\omega = (T_p + \rho T_o) / 32$ (`main.tex:986-992`).

## Main results

* `Papers.«arxiv-2603.06771».knnDistCount_le_two` — $D_k(i, d) \in \{0, 1, 2\}$ (`main.tex:590`).
* `Papers.«arxiv-2603.06771».knnLocalityHistogram_zero` — $H_k(0) = N$ when every query contains
  its own index (`main.tex:598`).
* `Papers.«arxiv-2603.06771».sum_knnLocalityHistogram` — $\sum_{d=0}^{N-1} H_k(d) = kN$ when every
  neighbourhood has cardinality $k$ (`main.tex:599`).
* `Papers.«arxiv-2603.06771».knnLocalityHistogram_linOctKNN_properties` — end-to-end derivation of
  both histogram identities directly from `linOctKNN` on an injective point cloud.
* `Papers.«arxiv-2603.06771».fisherPearsonSkewness_eq_centralMoment_div` — equivalence of
  $E[((d - \mu)/\sigma)^3]$ with the standardized third central moment $\mu_3 / \sigma^3$.
* `Papers.«arxiv-2603.06771».memoryOverhead_table4_values` and
  `Papers.«arxiv-2603.06771».memoryOverhead_table4_order` — exact rational values and strict
  ordering for `ptrOctree`, `unibnOctree`, `linOctree`, and centre-free compressed `linOctree`.
-/

namespace Papers.arxiv_2603_06771

public section

/-! ### 1. kNN Locality Histogram (Section 5.2, Definition 3) -/

/-- Number of indices `j ∈ nbrs i` at index distance `|i - j| = d` (`D_k(i, d)` in Definition 3,
`main.tex:590`). -/
def knnDistCount {n : ℕ} (nbrs : Fin n → Finset (Fin n)) (i : Fin n) (d : ℕ) : ℕ :=
  ((nbrs i).filter fun j ↦ Nat.dist i.val j.val = d).card

/-- The kNN locality histogram `H_k(d) = ∑_{i=0}^{n-1} D_k(i, d)` (`main.tex:592`). -/
def knnLocalityHistogram {n : ℕ} (nbrs : Fin n → Finset (Fin n)) (d : ℕ) : ℕ :=
  ∑ i : Fin n, knnDistCount nbrs i d

/-- Equation lemma for `knnDistCount`. -/
theorem knnDistCount_eq {n : ℕ} (nbrs : Fin n → Finset (Fin n)) (i : Fin n) (d : ℕ) :
    knnDistCount nbrs i d = ((nbrs i).filter fun j ↦ Nat.dist i.val j.val = d).card := by rfl

/-- Equation lemma for `knnLocalityHistogram`. -/
theorem knnLocalityHistogram_eq {n : ℕ} (nbrs : Fin n → Finset (Fin n)) (d : ℕ) :
    knnLocalityHistogram nbrs d = ∑ i : Fin n, knnDistCount nbrs i d := by rfl

/-- In a 1D contiguous array, at most two indices `j` satisfy `|i - j| = d`, hence
`D_k(i, d) ∈ {0, 1, 2}` (`main.tex:590`). -/
theorem knnDistCount_le_two {n : ℕ} (nbrs : Fin n → Finset (Fin n)) (i : Fin n) (d : ℕ) :
    knnDistCount nbrs i d ≤ 2 := by
  rw [knnDistCount_eq]
  have hsub : ((nbrs i).filter fun j ↦ Nat.dist i.val j.val = d).image (fun j : Fin n ↦ j.val) ⊆
      ({i.val + d, i.val - d} : Finset ℕ) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_filter] at hj
    have hdist : Nat.dist i.val j.val = d := hj.2
    rw [Nat.dist] at hdist
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard_img : (((nbrs i).filter fun j ↦ Nat.dist i.val j.val = d).image
      (fun j : Fin n ↦ j.val)).card =
      ((nbrs i).filter fun j ↦ Nat.dist i.val j.val = d).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  calc ((nbrs i).filter fun j ↦ Nat.dist i.val j.val = d).card
      = (((nbrs i).filter fun j ↦ Nat.dist i.val j.val = d).image
          (fun j : Fin n ↦ j.val)).card := hcard_img.symm
    _ ≤ ({i.val + d, i.val - d} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- At distance `0`, `D_k(i, 0) = 1` when `i ∈ nbrs i` (`main.tex:598`). -/
theorem knnDistCount_zero_eq_one {n : ℕ} {nbrs : Fin n → Finset (Fin n)} {i : Fin n}
    (hi : i ∈ nbrs i) : knnDistCount nbrs i 0 = 1 := by
  rw [knnDistCount_eq]
  have hfilt : ((nbrs i).filter fun j ↦ Nat.dist i.val j.val = 0) = {i} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, Nat.dist]
    constructor
    · intro ⟨_, h⟩; omega
    · intro h
      have hji : j = i := Fin.ext h
      exact ⟨hji ▸ hi, by omega⟩
  rw [hfilt, Finset.card_singleton]

/-- At distance `0`, `D_k(i, 0) = 0` when `i ∉ nbrs i`. -/
theorem knnDistCount_zero_eq_zero {n : ℕ} {nbrs : Fin n → Finset (Fin n)} {i : Fin n}
    (hi : i ∉ nbrs i) : knnDistCount nbrs i 0 = 0 := by
  rw [knnDistCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj hdist
  rw [Nat.dist] at hdist
  have hij : j = i := Fin.ext (by omega)
  exact hi (hij ▸ hj)

/-- At distance `0`, `D_k(i, 0) ≤ 1`. -/
theorem knnDistCount_zero_le_one {n : ℕ} (nbrs : Fin n → Finset (Fin n)) (i : Fin n) :
    knnDistCount nbrs i 0 ≤ 1 := by
  by_cases hi : i ∈ nbrs i
  · rw [knnDistCount_zero_eq_one hi]
  · rw [knnDistCount_zero_eq_zero hi]; exact Nat.zero_le 1

/-- First histogram property (`main.tex:598`): if every point's neighbourhood contains itself,
then `H_k(0) = n`. -/
theorem knnLocalityHistogram_zero {n : ℕ} {nbrs : Fin n → Finset (Fin n)}
    (hself : ∀ i : Fin n, i ∈ nbrs i) :
    knnLocalityHistogram nbrs 0 = n := by
  rw [knnLocalityHistogram_eq]
  have h1 : ∀ i : Fin n, knnDistCount nbrs i 0 = 1 := fun i ↦ knnDistCount_zero_eq_one (hself i)
  simp [h1]

/-- For each index `i`, summing `D_k(i, d)` over `d ∈ {0, ..., n - 1}` recovers `|nbrs i|`. -/
theorem sum_knnDistCount {n : ℕ} (nbrs : Fin n → Finset (Fin n)) (i : Fin n) :
    ∑ d ∈ Finset.range n, knnDistCount nbrs i d = (nbrs i).card := by
  simp only [knnDistCount_eq]
  rw [← Finset.card_biUnion]
  · congr 1
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hj, _⟩; exact hj
    · intro hj
      refine ⟨Nat.dist i.val j.val, ?_, hj, rfl⟩
      rw [Nat.dist]
      have hi := i.isLt
      have hjl := j.isLt
      omega
  · intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_filter] at hj₁ hj₂
    exact hne (hj₁.2.symm.trans hj₂.2)

/-- Second histogram property (`main.tex:599`): if every point's neighbourhood has cardinality `k`,
then `∑_{d=0}^{n-1} H_k(d) = k * n`. -/
theorem sum_knnLocalityHistogram {n k : ℕ} {nbrs : Fin n → Finset (Fin n)}
    (hcard : ∀ i : Fin n, (nbrs i).card = k) :
    ∑ d ∈ Finset.range n, knnLocalityHistogram nbrs d = k * n := by
  simp only [knnLocalityHistogram_eq]
  rw [Finset.sum_comm]
  simp only [sum_knnDistCount, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm]

/-- No two indices in `Fin n` can be at distance `d ≥ n`, so `H_k(d) = 0` for `d ≥ n`. -/
theorem knnLocalityHistogram_eq_zero_of_ge {n d : ℕ} (nbrs : Fin n → Finset (Fin n))
    (hd : n ≤ d) : knnLocalityHistogram nbrs d = 0 := by
  rw [knnLocalityHistogram_eq]
  apply Finset.sum_eq_zero
  intro i _
  rw [knnDistCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hdist
  rw [Nat.dist] at hdist
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- Sharp boundary-capacity upper bound: at most `2 * (n - d)` ordered pairs `(i, j)` in `Fin n`
satisfy `|i - j| = d`, hence `H_k(d) ≤ 2 * (n - d)`. -/
theorem knnLocalityHistogram_le_two_mul_sub {n d : ℕ} (nbrs : Fin n → Finset (Fin n)) :
    knnLocalityHistogram nbrs d ≤ 2 * (n - d) := by
  rw [knnLocalityHistogram_eq]
  have hle : ∀ i : Fin n, knnDistCount nbrs i d ≤
      (if i.val + d < n then 1 else 0) + (if d ≤ i.val then 1 else 0) := by
    intro i
    rw [knnDistCount_eq]
    have hsplit : ((nbrs i).filter fun j ↦ Nat.dist i.val j.val = d) ⊆
        ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val = i.val + d) ∪
        ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val + d = i.val) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hdist := hj.2
      rw [Nat.dist] at hdist
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hc1 : ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val = i.val + d).card ≤
        if i.val + d < n then 1 else 0 := by
      split_ifs with hlt
      · have hsub : ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val = i.val + d) ⊆
            {⟨i.val + d, hlt⟩} := by
          intro j hj
          rw [Finset.mem_filter] at hj
          simp only [Finset.mem_singleton, Fin.ext_iff]
          exact hj.2
        exact (Finset.card_le_card hsub).trans (by simp)
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj
        exact hlt (hj ▸ j.isLt)
    have hc2 : ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val + d = i.val).card ≤
        if d ≤ i.val then 1 else 0 := by
      split_ifs with hle'
      · have hsub : ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val + d = i.val) ⊆
            {⟨i.val - d, by omega⟩} := by
          intro j hj
          rw [Finset.mem_filter] at hj
          simp only [Finset.mem_singleton, Fin.ext_iff]
          omega
        exact (Finset.card_le_card hsub).trans (by simp)
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj
        omega
    calc ((nbrs i).filter fun j ↦ Nat.dist i.val j.val = d).card
        ≤ (((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val = i.val + d) ∪
            ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val + d = i.val)).card :=
          Finset.card_le_card hsplit
      _ ≤ ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val = i.val + d).card +
          ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val + d = i.val).card :=
          Finset.card_union_le _ _
      _ ≤ (if i.val + d < n then 1 else 0) + (if d ≤ i.val then 1 else 0) :=
          Nat.add_le_add hc1 hc2
  have hsum1 : (∑ i : Fin n, if i.val + d < n then 1 else 0) = n - d := by
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ if x + d < n then 1 else 0)]
    rw [← Finset.card_filter]
    have heq : ((Finset.range n).filter fun x ↦ x + d < n) = Finset.range (n - d) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [heq, Finset.card_range]
  have hsum2 : (∑ i : Fin n, if d ≤ i.val then 1 else 0) = n - d := by
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ if d ≤ x then 1 else 0)]
    rw [← Finset.card_filter]
    have heq : ((Finset.range n).filter fun x ↦ d ≤ x) = Finset.Ico d n := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [heq, Nat.card_Ico]
  have hbound : (∑ i : Fin n, knnDistCount nbrs i d) ≤
      (∑ i : Fin n, if i.val + d < n then 1 else 0) +
      (∑ i : Fin n, if d ≤ i.val then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hle i
  omega

/-! ### 2. End-to-End Link with Euclidean kNN and `linOctKNN` -/

/-- Exact Euclidean `k`-nearest-neighbour set specification for a query point `c` in `pts`. -/
def IsKNNSet {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = min k n ∧ ∀ a ∈ S, ∀ b : Fin n, b ∉ S → ‖pts a - c‖ ≤ ‖pts b - c‖

/-- Unfolding characterization of `IsKNNSet`. -/
theorem isKNNSet_iff {n : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} {k : ℕ} {S : Finset (Fin n)} :
    IsKNNSet pts c k S ↔
      S.card = min k n ∧ ∀ a ∈ S, ∀ b : Fin n, b ∉ S → ‖pts a - c‖ ≤ ‖pts b - c‖ := by rfl

/-- The output of `linOctKNN` (as a `Finset`) satisfies `IsKNNSet`. -/
theorem linOctKNN_toFinset_isKNNSet {n : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin 3)}
    {root : LinearOctree} (hroot : ValidLinearOctree pts root)
    (hfull : root.range = ⟨0, n, Nat.zero_le n⟩)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    IsKNNSet pts c k (linOctKNN pts root c k).toFinset := by
  obtain ⟨hlen, hnodup, _, hopt⟩ := linOctKNN_correct hroot hfull c k
  rw [isKNNSet_iff]
  refine ⟨?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup, hlen]
  · intro a ha b hb
    rw [List.mem_toFinset] at ha hb
    exact hopt a ha b hb

/-- On a point cloud with distinct points (`Function.Injective pts`), every non-empty Euclidean kNN
set (`1 ≤ k`) centered at `pts i` necessarily contains `i` (`main.tex:598`). -/
theorem self_mem_of_isKNNSet {n k : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hinj : Function.Injective pts) (hk : 1 ≤ k) {i : Fin n} {S : Finset (Fin n)}
    (hknn : IsKNNSet pts (pts i) k S) : i ∈ S := by
  rw [isKNNSet_iff] at hknn
  by_contra hi
  have hlt := i.isLt
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := hknn.1
    rw [hemp, Finset.card_empty] at hcard
    omega
  obtain ⟨a, ha⟩ := hne
  have hle := hknn.2 a ha i hi
  rw [sub_self, norm_zero] at hle
  have hzero : ‖pts a - pts i‖ = 0 := le_antisymm hle (norm_nonneg _)
  rw [norm_eq_zero, sub_eq_zero] at hzero
  exact hi (hinj hzero ▸ ha)

/-- End-to-end locality histogram properties for neighbourhoods computed by `linOctKNN` on any
valid linear octree covering an injective 3D point cloud (`main.tex:598-599`). -/
theorem knnLocalityHistogram_linOctKNN_properties {n k : ℕ}
    {pts : Fin n → EuclideanSpace ℝ (Fin 3)} {root : LinearOctree}
    (hinj : Function.Injective pts) (hroot : ValidLinearOctree pts root)
    (hfull : root.range = ⟨0, n, Nat.zero_le n⟩)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let nbrs : Fin n → Finset (Fin n) := fun i ↦ (linOctKNN pts root (pts i) k).toFinset
    knnLocalityHistogram nbrs 0 = n ∧
    ∑ d ∈ Finset.range n, knnLocalityHistogram nbrs d = k * n ∧
    ∀ i d, knnDistCount nbrs i d ≤ 2 := by
  intro nbrs
  have hknn : ∀ i : Fin n, IsKNNSet pts (pts i) k (nbrs i) := fun i ↦
    linOctKNN_toFinset_isKNNSet hroot hfull (pts i) k
  have hself : ∀ i : Fin n, i ∈ nbrs i := fun i ↦
    self_mem_of_isKNNSet hinj hk1 (hknn i)
  have hcard : ∀ i : Fin n, (nbrs i).card = k := fun i ↦ by
    have hc := (isKNNSet_iff.mp (hknn i)).1
    omega
  exact ⟨knnLocalityHistogram_zero hself, sum_knnLocalityHistogram hcard,
    fun i d ↦ knnDistCount_le_two nbrs i d⟩

/-! ### 3. Moments and Fisher-Pearson Skewness (Section 5.2) -/

/-- Total sample weight `∑_{d=0}^{n-1} H(d)` of a histogram supported on `{0, ..., n - 1}`. -/
def histWeight (n : ℕ) (H : ℕ → ℕ) : ℝ :=
  ∑ d ∈ Finset.range n, (H d : ℝ)

/-- Mean index distance `μ` of a histogram `H` on `{0, ..., n - 1}` (`main.tex:606-609`). -/
noncomputable def histMean (n : ℕ) (H : ℕ → ℕ) : ℝ :=
  (∑ d ∈ Finset.range n, (d : ℝ) * (H d : ℝ)) / histWeight n H

/-- `r`-th central moment `E[(d - μ)^r]` of a histogram `H` on `{0, ..., n - 1}`. -/
noncomputable def histCentralMoment (n : ℕ) (H : ℕ → ℕ) (r : ℕ) : ℝ :=
  (∑ d ∈ Finset.range n, ((d : ℝ) - histMean n H) ^ r * (H d : ℝ)) / histWeight n H

/-- Variance `σ² = E[(d - μ)²]` of a histogram `H` on `{0, ..., n - 1}`. -/
noncomputable def histVar (n : ℕ) (H : ℕ → ℕ) : ℝ :=
  histCentralMoment n H 2

/-- Standard deviation `σ = √(σ²)` of a histogram `H` on `{0, ..., n - 1}` (`main.tex:606-609`). -/
noncomputable def histStd (n : ℕ) (H : ℕ → ℕ) : ℝ :=
  Real.sqrt (histVar n H)

/-- Fisher-Pearson skewness coefficient `G₁ = E[((d - μ) / σ)³]` (`main.tex:606`). -/
noncomputable def fisherPearsonSkewness (n : ℕ) (H : ℕ → ℕ) : ℝ :=
  (∑ d ∈ Finset.range n, (((d : ℝ) - histMean n H) / histStd n H) ^ 3 * (H d : ℝ)) /
    histWeight n H

/-- Equation lemma for `histWeight`. -/
theorem histWeight_eq (n : ℕ) (H : ℕ → ℕ) :
    histWeight n H = ∑ d ∈ Finset.range n, (H d : ℝ) := by rfl

/-- Equation lemma for `histMean`. -/
theorem histMean_eq (n : ℕ) (H : ℕ → ℕ) :
    histMean n H = (∑ d ∈ Finset.range n, (d : ℝ) * (H d : ℝ)) / histWeight n H := by rfl

/-- Equation lemma for `histCentralMoment`. -/
theorem histCentralMoment_eq (n : ℕ) (H : ℕ → ℕ) (r : ℕ) :
    histCentralMoment n H r =
      (∑ d ∈ Finset.range n, ((d : ℝ) - histMean n H) ^ r * (H d : ℝ)) / histWeight n H := by rfl

/-- Equation lemma for `histVar`. -/
theorem histVar_eq (n : ℕ) (H : ℕ → ℕ) : histVar n H = histCentralMoment n H 2 := by rfl

/-- Equation lemma for `histStd`. -/
theorem histStd_eq (n : ℕ) (H : ℕ → ℕ) : histStd n H = Real.sqrt (histVar n H) := by rfl

/-- Equation lemma for `fisherPearsonSkewness`. -/
theorem fisherPearsonSkewness_eq (n : ℕ) (H : ℕ → ℕ) :
    fisherPearsonSkewness n H =
      (∑ d ∈ Finset.range n, (((d : ℝ) - histMean n H) / histStd n H) ^ 3 * (H d : ℝ)) /
        histWeight n H := by rfl

/-- Total histogram weight is non-negative. -/
theorem histWeight_nonneg (n : ℕ) (H : ℕ → ℕ) : 0 ≤ histWeight n H := by
  rw [histWeight_eq]
  exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- For a kNN locality histogram where every neighbourhood has size `k`, the total weight is
`k * n` (`main.tex:599`). -/
theorem histWeight_knnLocalityHistogram {n k : ℕ} {nbrs : Fin n → Finset (Fin n)}
    (hcard : ∀ i : Fin n, (nbrs i).card = k) :
    histWeight n (knnLocalityHistogram nbrs) = (k * n : ℝ) := by
  rw [histWeight_eq]
  have hsum : (∑ d ∈ Finset.range n, (knnLocalityHistogram nbrs d : ℝ)) =
      ((∑ d ∈ Finset.range n, knnLocalityHistogram nbrs d : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hsum, sum_knnLocalityHistogram hcard]
  push_cast
  rfl

/-- Mean distance of a histogram is non-negative. -/
theorem histMean_nonneg (n : ℕ) (H : ℕ → ℕ) : 0 ≤ histMean n H := by
  rw [histMean_eq]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (histWeight_nonneg n H)

/-- First central moment vanishes whenever total histogram weight is positive. -/
theorem histCentralMoment_one_eq_zero {n : ℕ} {H : ℕ → ℕ} (hw : 0 < histWeight n H) :
    histCentralMoment n H 1 = 0 := by
  rw [histCentralMoment_eq]
  have hnum : (∑ d ∈ Finset.range n, ((d : ℝ) - histMean n H) ^ 1 * (H d : ℝ)) = 0 := by
    simp only [pow_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← histWeight_eq, histMean_eq, div_mul_cancel₀ _ (ne_of_gt hw), sub_self]
  rw [hnum, zero_div]

/-- Histogram variance is non-negative. -/
theorem histVar_nonneg (n : ℕ) (H : ℕ → ℕ) : 0 ≤ histVar n H := by
  rw [histVar_eq, histCentralMoment_eq]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (histWeight_nonneg n H)

/-- If a histogram puts positive mass on at least two distinct bins `d₁, d₂ < n`, then its
variance and standard deviation are strictly positive. -/
theorem histVar_pos_of_two_support {n d₁ d₂ : ℕ} {H : ℕ → ℕ}
    (hd₁ : d₁ < n) (hd₂ : d₂ < n) (hne : d₁ ≠ d₂)
    (hH₁ : 0 < H d₁) (hH₂ : 0 < H d₂) :
    0 < histVar n H ∧ 0 < histStd n H := by
  have hw : 0 < histWeight n H := by
    rw [histWeight_eq]
    have hmem : d₁ ∈ Finset.range n := Finset.mem_range.mpr hd₁
    have hle : (H d₁ : ℝ) ≤ ∑ d ∈ Finset.range n, (H d : ℝ) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hmem
    have hpos : (0 : ℝ) < (H d₁ : ℝ) := Nat.cast_pos.mpr hH₁
    linarith
  have hvar : 0 < histVar n H := by
    rw [histVar_eq, histCentralMoment_eq]
    refine div_pos ?_ hw
    have hneR : (d₁ : ℝ) ≠ (d₂ : ℝ) := by exact_mod_cast hne
    by_cases h1 : (d₁ : ℝ) = histMean n H
    · have h2 : (d₂ : ℝ) ≠ histMean n H := fun h ↦ hneR (h1.trans h.symm)
      have hterm : 0 < ((d₂ : ℝ) - histMean n H) ^ 2 * (H d₂ : ℝ) :=
        mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h2)) (Nat.cast_pos.mpr hH₂)
      have hle : ((d₂ : ℝ) - histMean n H) ^ 2 * (H d₂ : ℝ) ≤
          ∑ d ∈ Finset.range n, ((d : ℝ) - histMean n H) ^ 2 * (H d : ℝ) :=
        Finset.single_le_sum (f := fun d : ℕ ↦ ((d : ℝ) - histMean n H) ^ 2 * (H d : ℝ))
          (fun _ _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr hd₂)
      linarith
    · have hterm : 0 < ((d₁ : ℝ) - histMean n H) ^ 2 * (H d₁ : ℝ) :=
        mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)) (Nat.cast_pos.mpr hH₁)
      have hle : ((d₁ : ℝ) - histMean n H) ^ 2 * (H d₁ : ℝ) ≤
          ∑ d ∈ Finset.range n, ((d : ℝ) - histMean n H) ^ 2 * (H d : ℝ) :=
        Finset.single_le_sum (f := fun d : ℕ ↦ ((d : ℝ) - histMean n H) ^ 2 * (H d : ℝ))
          (fun _ _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr hd₁)
      linarith
  exact ⟨hvar, by rw [histStd_eq]; exact Real.sqrt_pos.mpr hvar⟩

/-- Every kNN locality histogram with `2 ≤ k ≤ n` where each query includes itself and returns `k`
neighbours has strictly positive variance and standard deviation (since both distance `0` and at
least one distance `d ≥ 1` receive positive counts). -/
theorem histVar_pos_of_knnLocalityHistogram {n k : ℕ} {nbrs : Fin n → Finset (Fin n)}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hself : ∀ i : Fin n, i ∈ nbrs i)
    (hcard : ∀ i : Fin n, (nbrs i).card = k) :
    0 < histVar n (knnLocalityHistogram nbrs) ∧ 0 < histStd n (knnLocalityHistogram nbrs) := by
  have hn0 : 0 < n := by omega
  have hH0 : knnLocalityHistogram nbrs 0 = n := knnLocalityHistogram_zero hself
  have hsum : ∑ d ∈ Finset.range n, knnLocalityHistogram nbrs d = k * n :=
    sum_knnLocalityHistogram hcard
  have hmem0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn0
  have hrest : ∑ d ∈ (Finset.range n).erase 0, knnLocalityHistogram nbrs d = (k - 1) * n := by
    have hadd := Finset.add_sum_erase (Finset.range n) (knnLocalityHistogram nbrs) hmem0
    rw [hH0, hsum] at hadd
    have hmul : k * n = n + (k - 1) * n := by
      cases k with
      | zero => omega
      | succ k' => simp [Nat.succ_mul]; omega
    omega
  have hex : ∃ d₂ ∈ (Finset.range n).erase 0, 0 < knnLocalityHistogram nbrs d₂ := by
    by_contra hno
    push Not at hno
    have hzero : ∑ d ∈ (Finset.range n).erase 0, knnLocalityHistogram nbrs d = 0 :=
      Finset.sum_eq_zero fun d hd ↦ Nat.eq_zero_of_le_zero (hno d hd)
    rw [hzero] at hrest
    have hpos : 0 < (k - 1) * n := Nat.mul_pos (by omega) hn0
    omega
  obtain ⟨d₂, hd₂mem, hHd₂⟩ := hex
  rw [Finset.mem_erase, Finset.mem_range] at hd₂mem
  exact histVar_pos_of_two_support hn0 hd₂mem.2 hd₂mem.1.symm (by omega) hHd₂

/-- Standardized form of Fisher-Pearson skewness: `G₁ = μ₃ / σ³` (`main.tex:606`). -/
theorem fisherPearsonSkewness_eq_centralMoment_div (n : ℕ) (H : ℕ → ℕ) :
    fisherPearsonSkewness n H = histCentralMoment n H 3 / histStd n H ^ 3 := by
  rw [fisherPearsonSkewness_eq, histCentralMoment_eq]
  have hsum : (∑ d ∈ Finset.range n, (((d : ℝ) - histMean n H) / histStd n H) ^ 3 * (H d : ℝ)) =
      (∑ d ∈ Finset.range n, ((d : ℝ) - histMean n H) ^ 3 * (H d : ℝ)) / histStd n H ^ 3 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [div_pow, div_mul_eq_mul_div]
  rw [hsum, div_right_comm]

/-- Scaling all histogram counts by a positive integer constant `c` leaves the Fisher-Pearson
skewness invariant (making `G₁` depend only on the normalized histogram density). -/
theorem fisherPearsonSkewness_scale_inv {n c : ℕ} (hc : 0 < c) (H : ℕ → ℕ) :
    fisherPearsonSkewness n (fun d ↦ c * H d) = fisherPearsonSkewness n H := by
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  have hw : histWeight n (fun d ↦ c * H d) = (c : ℝ) * histWeight n H := by
    simp only [histWeight_eq, Nat.cast_mul, ← Finset.mul_sum]
  have hmean : histMean n (fun d ↦ c * H d) = histMean n H := by
    simp only [histMean_eq, Nat.cast_mul, hw]
    have hnum : (∑ d ∈ Finset.range n, (d : ℝ) * ((c : ℝ) * (H d : ℝ))) =
        (c : ℝ) * ∑ d ∈ Finset.range n, (d : ℝ) * (H d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hnum, mul_div_mul_left _ _ hcR]
  have hmom : ∀ r : ℕ, histCentralMoment n (fun d ↦ c * H d) r = histCentralMoment n H r := by
    intro r
    simp only [histCentralMoment_eq, Nat.cast_mul, hw, hmean]
    have hnum : (∑ d ∈ Finset.range n, ((d : ℝ) - histMean n H) ^ r * ((c : ℝ) * (H d : ℝ))) =
        (c : ℝ) * ∑ d ∈ Finset.range n, ((d : ℝ) - histMean n H) ^ r * (H d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hnum, mul_div_mul_left _ _ hcR]
  rw [fisherPearsonSkewness_eq_centralMoment_div, fisherPearsonSkewness_eq_centralMoment_div,
    hmom 3, histStd_eq, histStd_eq, histVar_eq, histVar_eq, hmom 2]

/-! ### 4. Analytical Memory-Overhead Model (Section 7.5, Equation (1) & Table 4) -/

/-- Analytical octree memory overhead `ω = (T_p + ρ * T_o) / 32` relative to 32 bytes per 3D point
(Equation (1), `main.tex:991`). -/
noncomputable def memoryOverhead (T_o T_p ρ : ℝ) : ℝ :=
  (T_p + ρ * T_o) / 32

/-- Approximate total memory usage `N * (32 + T_p + ρ * T_o)` in bytes (`main.tex:986`). -/
def totalMemoryBytes (N T_o T_p ρ : ℝ) : ℝ :=
  N * (32 + T_p + ρ * T_o)

/-- Equation lemma for `memoryOverhead`. -/
theorem memoryOverhead_eq (T_o T_p ρ : ℝ) :
    memoryOverhead T_o T_p ρ = (T_p + ρ * T_o) / 32 := by rfl

/-- Equation lemma for `totalMemoryBytes`. -/
theorem totalMemoryBytes_eq (N T_o T_p ρ : ℝ) :
    totalMemoryBytes N T_o T_p ρ = N * (32 + T_p + ρ * T_o) := by rfl

/-- Total memory usage equals raw point-cloud size `32 * N` scaled by `1 + ω`
(`main.tex:986-992`). -/
theorem totalMemoryBytes_eq_mul_one_add_overhead (N T_o T_p ρ : ℝ) :
    totalMemoryBytes N T_o T_p ρ = (32 * N) * (1 + memoryOverhead T_o T_p ρ) := by
  rw [totalMemoryBytes_eq, memoryOverhead_eq]
  ring

/-- `memoryOverhead` is monotone in node size `T_o`, per-point overhead `T_p`, and node-to-point
ratio `ρ` when parameters are non-negative. -/
theorem memoryOverhead_mono {T_o₁ T_o₂ T_p₁ T_p₂ ρ₁ ρ₂ : ℝ}
    (hTo : T_o₁ ≤ T_o₂) (hTp : T_p₁ ≤ T_p₂) (hρ : ρ₁ ≤ ρ₂)
    (hTo₁ : 0 ≤ T_o₁) (hρ₂ : 0 ≤ ρ₂) :
    memoryOverhead T_o₁ T_p₁ ρ₁ ≤ memoryOverhead T_o₂ T_p₂ ρ₂ := by
  rw [memoryOverhead_eq, memoryOverhead_eq]
  have hmul : ρ₁ * T_o₁ ≤ ρ₂ * T_o₂ := by
    calc ρ₁ * T_o₁ ≤ ρ₂ * T_o₁ := mul_le_mul_of_nonneg_right hρ hTo₁
      _ ≤ ρ₂ * T_o₂ := mul_le_mul_of_nonneg_left hTo hρ₂
  linarith

/-- Exact rational values of Equation (1) for Table 4 (`main.tex:1003-1009`) and the centre-free
compressed linear octree (`main.tex:1043`):
* `ptrOctree`: `T_o = 120`, `T_p = 8`, `ρ = 0.045` → `67 / 160 = 41.875%` (`41.87%` in Table 4),
* `linOctree`: `T_o = 52`, `T_p = 0`, `ρ = 0.045` → `117 / 1600 = 7.3125%` (`7.31%` in Table 4),
* `unibnOctree`: `T_o = 128`, `T_p = 4`, `ρ = 0.029` → `241 / 1000 = 24.10%`,
* compressed `linOctree`: `T_o = 28`, `T_p = 0`, `ρ = 0.045` → `63 / 1600 = 3.9375%`. -/
theorem memoryOverhead_table4_values :
    memoryOverhead 120 8 (45 / 1000) = 67 / 160 ∧
    memoryOverhead 52 0 (45 / 1000) = 117 / 1600 ∧
    memoryOverhead 128 4 (29 / 1000) = 241 / 1000 ∧
    memoryOverhead 28 0 (45 / 1000) = 63 / 1600 := by
  simp only [memoryOverhead_eq]
  norm_num

/-- Strict compactness ordering from Table 4 and Section 7.5 (`main.tex:1003-1009, 1040-1043`),
including the > 3× overhead reduction of `linOctree` relative to `unibnOctree` and the exact
`7 / 13` compression factor obtained by dropping precomputed octant centres. -/
theorem memoryOverhead_table4_order :
    memoryOverhead 28 0 (45 / 1000) < memoryOverhead 52 0 (45 / 1000) ∧
    memoryOverhead 52 0 (45 / 1000) < memoryOverhead 128 4 (29 / 1000) ∧
    memoryOverhead 128 4 (29 / 1000) < memoryOverhead 120 8 (45 / 1000) ∧
    3 * memoryOverhead 52 0 (45 / 1000) < memoryOverhead 128 4 (29 / 1000) ∧
    memoryOverhead 28 0 (45 / 1000) = (7 / 13) * memoryOverhead 52 0 (45 / 1000) := by
  simp only [memoryOverhead_eq]
  norm_num

end

end Papers.arxiv_2603_06771
