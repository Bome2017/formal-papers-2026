module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poojan Shah, "Noisy k-means++ is Not too
   Noisy", arXiv:2608.02318, https://arxiv.org/abs/2608.02318. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02318.Defs

/-!
# Orthogonal Simplex Lower-Bound Instance (Section 5.1, Lemma 5.2)

Euclidean geometry, optimality of the $k$-simplex partition, and exact state-cost formula
(Lemma 5.2, `lem:cost`) for the well-separated simplex family of Section 5.1 of Poojan Shah,
*"Noisy $k$-means++ is Not too Noisy"* (`arXiv:2608.02318`).

## Main definitions

- `simplexPoint`, `simplexCluster`, `simplexDataset`: well-separated orthogonal simplex family
  $X_{k, m, \delta, \Delta} \subset \mathbb{R}^{km + k}$ (`main.tex:1074-1079`).
- `hitClusterCount`, `simplexHitPoints`, `simplexUnhitPoints`: covered/uncovered optimal cluster
  counts and point sets relative to a center subset $C$.

## Main results

- `simplexPoint_norm_sq`: exact intra-cluster ($\delta^2$) and inter-cluster ($\Delta^2$)
  squared distances (`main.tex:1076-1078`).
- `simplexPartition_isOptimal`: optimality of the $k$ simplex clusters for
  $\Delta^2 > k(m - 1)\delta^2$ (`main.tex:1074-1075`).
- `simplex_kmeansCost_eq`: **Lemma 5.2 (`lem:cost`, `main.tex:1095-1102`)**.
-/

public section

namespace Papers.arxiv_2608_02318

open scoped BigOperators ENNReal

section SimplexGeometry

/-- Point $x_{i, a} \in \mathbb{R}^{km + k}$ in the $i$-th simplex of side length $\delta$ placed
in mutually orthogonal subspaces with pairwise inter-cluster squared distance $\Delta^2$
(`main.tex:1074-1079`). -/
noncomputable def simplexPoint (k m : ℕ) (δ Δ : ℝ) (p : Fin k × Fin m) :
    EuclideanSpace ℝ (Fin (k * m + k)) :=
  (δ / Real.sqrt 2) • EuclideanSpace.single
      ⟨p.1.1 * m + p.2.1, by
        have h1 : p.1.1 * m + p.2.1 < (p.1.1 + 1) * m := by
          rw [add_mul, one_mul]; exact Nat.add_lt_add_left p.2.2 _
        have h2 : (p.1.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m p.1.2
        omega⟩ (1 : ℝ) +
    Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) • EuclideanSpace.single
      ⟨k * m + p.1.1, by omega⟩ (1 : ℝ)

/-- Optimal cluster $A_i = \{x_{i, a} : a \in \mathrm{Fin}\,m\}$ (`main.tex:1074`). -/
noncomputable def simplexCluster (k m : ℕ) (δ Δ : ℝ) (i : Fin k) :
    Finset (EuclideanSpace ℝ (Fin (k * m + k))) :=
  Finset.univ.image fun a : Fin m ↦ simplexPoint k m δ Δ (i, a)

/-- Full simplex dataset $X_{k, m, \delta, \Delta} = \bigcup_{i=1}^k A_i \subset
\mathbb{R}^{km + k}$ (`main.tex:1074-1079`). -/
noncomputable def simplexDataset (k m : ℕ) (δ Δ : ℝ) :
    Finset (EuclideanSpace ℝ (Fin (k * m + k))) :=
  Finset.univ.image (simplexPoint k m δ Δ)

/-- Exact squared Euclidean distance between any two points of the orthogonal simplex family
(`main.tex:1076-1078`). -/
theorem simplexPoint_norm_sq {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    (p q : Fin k × Fin m) :
    ‖simplexPoint k m δ Δ p - simplexPoint k m δ Δ q‖ ^ 2 =
      if p = q then 0 else if p.1 = q.1 then δ ^ 2 else Δ ^ 2 := by
  have hL : 0 ≤ (Δ ^ 2 - δ ^ 2) / 2 := by nlinarith
  have hLsq : Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) ^ 2 = (Δ ^ 2 - δ ^ 2) / 2 := Real.sq_sqrt hL
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hδ2 : (δ / Real.sqrt 2) ^ 2 = δ ^ 2 / 2 := by
    rw [div_pow, h2sq]
  let idx1 : Fin k × Fin m → Fin (k * m + k) := fun r ↦
    ⟨r.1.1 * m + r.2.1, by
      have h1 : r.1.1 * m + r.2.1 < (r.1.1 + 1) * m := by
        rw [add_mul, one_mul]; exact Nat.add_lt_add_left r.2.2 _
      have h2 : (r.1.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m r.1.2
      omega⟩
  let idx2 : Fin k → Fin (k * m + k) := fun i ↦ ⟨k * m + i.1, by omega⟩
  have hidx1_lt : ∀ r, (idx1 r).1 < k * m := fun r ↦ by
    have h1 : r.1.1 * m + r.2.1 < (r.1.1 + 1) * m := by
      rw [add_mul, one_mul]; exact Nat.add_lt_add_left r.2.2 _
    have h2 : (r.1.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m r.1.2
    exact lt_of_lt_of_le h1 h2
  have hidx1_ne_idx2 : ∀ r i, idx1 r ≠ idx2 i := fun r i heq ↦ by
    have hval := congrArg Fin.val heq
    have := hidx1_lt r
    dsimp only [idx2] at hval
    omega
  have hidx1_inj : Function.Injective idx1 := by
    intro r₁ r₂ heq
    have hval : m * r₁.1.1 + r₁.2.1 = m * r₂.1.1 + r₂.2.1 := by
      have h0 : r₁.1.1 * m + r₁.2.1 = r₂.1.1 * m + r₂.2.1 := congrArg Fin.val heq
      linarith [mul_comm r₁.1.1 m, mul_comm r₂.1.1 m]
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) r₁.2.2
    have hdiv : (m * r₁.1.1 + r₁.2.1) / m = (m * r₂.1.1 + r₂.2.1) / m := congrArg (· / m) hval
    have hmod : (m * r₁.1.1 + r₁.2.1) % m = (m * r₂.1.1 + r₂.2.1) % m := congrArg (· % m) hval
    rw [Nat.mul_add_div hm_pos, Nat.mul_add_div hm_pos,
      Nat.div_eq_of_lt r₁.2.2, Nat.div_eq_of_lt r₂.2.2, add_zero, add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt r₁.2.2, Nat.mod_eq_of_lt r₂.2.2] at hmod
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  have hidx2_inj : Function.Injective idx2 := fun i₁ i₂ heq ↦ by
    have hval := congrArg Fin.val heq
    dsimp only [idx2] at hval
    exact Fin.ext (by omega)
  by_cases hpq : p = q
  · subst hpq; simp
  · simp only [hpq, ↓reduceIte]
    have hne1 : idx1 p ≠ idx1 q := fun h ↦ hpq (hidx1_inj h)
    have hval_coord : ∀ r : Fin k × Fin m, ∀ t : Fin (k * m + k),
        (simplexPoint k m δ Δ r).ofLp t =
          (if t = idx1 r then δ / Real.sqrt 2 else 0) +
          (if t = idx2 r.1 then Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) else 0) := fun r t ↦ by
      simp [simplexPoint, idx1, idx2]
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ t : Fin (k * m + k),
        ((simplexPoint k m δ Δ p - simplexPoint k m δ Δ q).ofLp t) ^ 2 =
          ((if t = idx1 p then δ / Real.sqrt 2 else 0) -
            (if t = idx1 q then δ / Real.sqrt 2 else 0) +
           ((if t = idx2 p.1 then Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) else 0) -
            (if t = idx2 q.1 then Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) else 0))) ^ 2 := fun t ↦ by
      simp only [PiLp.sub_apply, hval_coord]
      ring
    simp_rw [hterm]
    by_cases h1 : p.1 = q.1
    · simp only [h1, ↓reduceIte, sub_self, add_zero]
      have hsum : ∑ t : Fin (k * m + k),
            ((if t = idx1 p then δ / Real.sqrt 2 else 0) -
              (if t = idx1 q then δ / Real.sqrt 2 else 0)) ^ 2 =
          ∑ t ∈ ({idx1 p, idx1 q} : Finset (Fin (k * m + k))),
            ((if t = idx1 p then δ / Real.sqrt 2 else 0) -
              (if t = idx1 q then δ / Real.sqrt 2 else 0)) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2]
      rw [hsum, Finset.sum_pair hne1]
      simp only [↓reduceIte, hne1, Ne.symm hne1, sub_zero, zero_sub, neg_sq]
      linarith [hδ2]
    · simp only [h1, ↓reduceIte]
      have hne2 : idx2 p.1 ≠ idx2 q.1 := fun h ↦ h1 (hidx2_inj h)
      let S : Finset (Fin (k * m + k)) := {idx1 p, idx1 q, idx2 p.1, idx2 q.1}
      have hsum : ∑ t : Fin (k * m + k),
            ((if t = idx1 p then δ / Real.sqrt 2 else 0) -
              (if t = idx1 q then δ / Real.sqrt 2 else 0) +
             ((if t = idx2 p.1 then Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) else 0) -
              (if t = idx2 q.1 then Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) else 0))) ^ 2 =
          ∑ t ∈ S,
            ((if t = idx1 p then δ / Real.sqrt 2 else 0) -
              (if t = idx1 q then δ / Real.sqrt 2 else 0) +
             ((if t = idx2 p.1 then Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) else 0) -
              (if t = idx2 q.1 then Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) else 0))) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ ?_
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
      rw [hsum]
      have hp_not : idx1 p ∉ ({idx1 q, idx2 p.1, idx2 q.1} : Finset _) := by
        simp [hne1, hidx1_ne_idx2]
      have hq_not : idx1 q ∉ ({idx2 p.1, idx2 q.1} : Finset _) := by
        simp [hidx1_ne_idx2]
      have h2_not : idx2 p.1 ∉ ({idx2 q.1} : Finset _) := by
        simp [hne2]
      simp only [S, Finset.sum_insert hp_not, Finset.sum_insert hq_not, Finset.sum_insert h2_not,
        Finset.sum_singleton]
      simp only [↓reduceIte, hne1, Ne.symm hne1, hne2, Ne.symm hne2, hidx1_ne_idx2,
        (hidx1_ne_idx2 _ _).symm, sub_zero, zero_sub, add_zero, zero_add, neg_sq]
      linarith [hδ2, hLsq]

theorem simplexPoint_injective {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ) :
    Function.Injective (simplexPoint k m δ Δ) := by
  intro p q heq
  by_contra hne
  have h0 : ‖simplexPoint k m δ Δ p - simplexPoint k m δ Δ q‖ ^ 2 = 0 := by
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [simplexPoint_norm_sq hδ hΔ p q] at h0
  simp only [hne, ↓reduceIte] at h0
  split_ifs at h0 <;> nlinarith

theorem simplexCluster_card {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ) (i : Fin k) :
    (simplexCluster k m δ Δ i).card = m := by
  unfold simplexCluster
  rw [Finset.card_image_of_injective _ (fun a b h ↦
    congrArg Prod.snd (simplexPoint_injective hδ hΔ h)), Finset.card_univ, Fintype.card_fin]

theorem simplexDataset_card {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ) :
    (simplexDataset k m δ Δ).card = k * m := by
  unfold simplexDataset
  rw [Finset.card_image_of_injective _ (simplexPoint_injective hδ hΔ), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem simplexCluster_pairwise_disjoint {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ) :
    Pairwise fun i j : Fin k ↦ Disjoint (simplexCluster k m δ Δ i) (simplexCluster k m δ Δ j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hxi
  obtain ⟨b, -, heq⟩ := Finset.mem_image.mp hxj
  exact hij (congrArg Prod.fst (simplexPoint_injective hδ hΔ heq)).symm

theorem simplexCluster_biUnion_eq (k m : ℕ) (δ Δ : ℝ) :
    Finset.univ.biUnion (simplexCluster k m δ Δ) = simplexDataset k m δ Δ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, simplexCluster, simplexDataset,
    Finset.mem_image, Prod.exists]

theorem simplexCluster_optCost_one {k m : ℕ} {δ Δ : ℝ} (hm : 1 ≤ m) (hδ : 0 < δ) (hΔ : δ < Δ)
    (i : Fin k) :
    optCost (simplexCluster k m δ Δ i) 1 = ((m - 1 : ℕ) : ℝ) * δ ^ 2 / 2 := by
  have hne : (simplexCluster k m δ Δ i).Nonempty :=
    Finset.card_pos.mp (by rw [simplexCluster_card hδ hΔ i]; omega)
  have htwo := sum_kmeansCost_singleton_eq_two_mul hne
  rw [← optCost_one_eq_centroid hne, simplexCluster_card hδ hΔ i] at htwo
  have hsum : ∑ y ∈ simplexCluster k m δ Δ i, kmeansCost (simplexCluster k m δ Δ i) {y} =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * δ ^ 2 := by
    have heach : ∀ y ∈ simplexCluster k m δ Δ i,
        kmeansCost (simplexCluster k m δ Δ i) {y} = ((m - 1 : ℕ) : ℝ) * δ ^ 2 := by
      intro y hy
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
      rw [kmeansCost_singleton_right, simplexCluster,
        Finset.sum_image (fun a₁ _ a₂ _ h ↦ congrArg Prod.snd (simplexPoint_injective hδ hΔ h))]
      have hterm : ∀ a : Fin m, ‖simplexPoint k m δ Δ (i, a) - simplexPoint k m δ Δ (i, b)‖ ^ 2 =
          if a = b then 0 else δ ^ 2 := fun a ↦ by
        rw [simplexPoint_norm_sq hδ hΔ (i, a) (i, b)]
        by_cases hab : a = b
        · simp [hab]
        · simp [hab]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfilt : (Finset.univ.filter fun a : Fin m ↦ a ≠ b) = Finset.univ.erase b := by
        ext a; simp [Finset.mem_erase]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, simplexCluster_card hδ hΔ i, nsmul_eq_mul]
    ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  nlinarith

/-- For sufficiently large separation $\Delta^2 > k(m-1)\delta^2$, the $k$ simplex clusters form an
optimal $k$-means partition of `simplexDataset k m δ Δ` (`main.tex:1074-1075`). -/
theorem simplexPartition_isOptimal {k m : ℕ} {δ Δ : ℝ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hδ : 0 < δ) (hΔ : δ < Δ) (hsep : (k : ℝ) * ((m - 1 : ℕ) : ℝ) * δ ^ 2 < Δ ^ 2) :
    IsOptimalPartition (simplexDataset k m δ Δ) k (simplexCluster k m δ Δ) := by
  classical
  have hne : ∀ i : Fin k, (simplexCluster k m δ Δ i).Nonempty := fun i ↦
    Finset.card_pos.mp (by rw [simplexCluster_card hδ hΔ i]; omega)
  have hdisj := simplexCluster_pairwise_disjoint (k := k) (m := m) hδ hΔ
  have hunion := simplexCluster_biUnion_eq k m δ Δ
  have hsum_opt : ∑ i : Fin k, optCost (simplexCluster k m δ Δ i) 1 =
      (k : ℝ) * ((m - 1 : ℕ) : ℝ) * δ ^ 2 / 2 := by
    have heq : ∀ i : Fin k, optCost (simplexCluster k m δ Δ i) 1 =
        ((m - 1 : ℕ) : ℝ) * δ ^ 2 / 2 := fun i ↦ simplexCluster_optCost_one hm hδ hΔ i
    rw [Finset.sum_congr rfl (fun i _ ↦ heq i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hle : optCost (simplexDataset k m δ Δ) k ≤
      ∑ i : Fin k, optCost (simplexCluster k m δ Δ i) 1 := by
    let C : Finset (EuclideanSpace ℝ (Fin (k * m + k))) :=
      Finset.univ.image fun i : Fin k ↦ centroid (simplexCluster k m δ Δ i)
    have hc_inj : Function.Injective (fun i : Fin k ↦ centroid (simplexCluster k m δ Δ i)) := by
      intro i j hij
      by_contra hne_ij
      have hcoord := congrFun (congrArg WithLp.ofLp hij) ⟨k * m + i.1, by omega⟩
      have hcent_coord : ∀ r : Fin k,
          (centroid (simplexCluster k m δ Δ r)).ofLp ⟨k * m + i.1, by omega⟩ =
            if r = i then Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) else 0 := fun r ↦ by
        rw [centroid_eq, simplexCluster_card hδ hΔ r, simplexCluster,
          Finset.sum_image (fun a₁ _ a₂ _ h ↦ congrArg Prod.snd (simplexPoint_injective hδ hΔ h))]
        simp only [PiLp.smul_apply, smul_eq_mul]
        have hsum_lp : (∑ a : Fin m, simplexPoint k m δ Δ (r, a)).ofLp ⟨k * m + i.1, by omega⟩ =
            ∑ a : Fin m, (simplexPoint k m δ Δ (r, a)).ofLp ⟨k * m + i.1, by omega⟩ := by
          simp
        rw [hsum_lp]
        have hterm : ∀ a : Fin m,
            (simplexPoint k m δ Δ (r, a)).ofLp ⟨k * m + i.1, by omega⟩ =
              if r = i then Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) else 0 := fun a ↦ by
          have h1 : r.1 * m + a.1 < k * m := by
            have hlt1 : r.1 * m + a.1 < (r.1 + 1) * m := by
              rw [add_mul, one_mul]; exact Nat.add_lt_add_left a.2 _
            exact lt_of_lt_of_le hlt1 (Nat.mul_le_mul_right m r.2)
          have hne_val : k * m + i.1 ≠ r.1 * m + a.1 := by omega
          simp [simplexPoint, hne_val, Fin.ext_iff, eq_comm]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        split_ifs <;> field_simp [hm0]
      rw [hcent_coord i, hcent_coord j] at hcoord
      simp only [↓reduceIte, Ne.symm hne_ij] at hcoord
      have hpos : 0 < Real.sqrt ((Δ ^ 2 - δ ^ 2) / 2) := Real.sqrt_pos.mpr (by nlinarith)
      linarith
    have hCcard : C.card = k := by
      rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
    refine le_trans (optCost_le_of_card_eq hCcard) ?_
    rw [← hunion, kmeansCost_biUnion _ _ (fun i _ j _ hij ↦ hdisj hij)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [optCost_one_eq_centroid (hne i)]
    exact kmeansCost_anti _ (Finset.singleton_nonempty _)
      (Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hge : ∑ i : Fin k, optCost (simplexCluster k m δ Δ i) 1 ≤
      optCost (simplexDataset k m δ Δ) k := by
    have hkk : k ≤ (simplexDataset k m δ Δ).card := by
      rw [simplexDataset_card hδ hΔ]
      exact Nat.le_mul_of_pos_right k hm
    apply le_optCost_of_forall_card_eq hkk
    intro C hCcard
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    have hpick : ∀ x ∈ simplexDataset k m δ Δ, ∃ c ∈ C, pointCost x C = ‖x - c‖ ^ 2 := fun x _ ↦
      exists_mem_pointCost_eq x hCne
    choose f hfC hfeq using hpick
    by_cases hcross : ∃ i j : Fin k, i ≠ j ∧ ∃ x : EuclideanSpace ℝ (Fin (k * m + k)),
        ∃ hx : x ∈ simplexCluster k m δ Δ i, ∃ y : EuclideanSpace ℝ (Fin (k * m + k)),
        ∃ hy : y ∈ simplexCluster k m δ Δ j,
        f x (by rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩) =
        f y (by rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩)
    · obtain ⟨i, j, hij, x, hx, y, hy, hfe⟩ := hcross
      have hxX : x ∈ simplexDataset k m δ Δ := by
        rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
      have hyX : y ∈ simplexDataset k m δ Δ := by
        rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩
      have hxy_ne : x ≠ y := fun h ↦ Finset.disjoint_left.mp (hdisj hij) hx (h ▸ hy)
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
      have hdist : ‖simplexPoint k m δ Δ (i, a) - simplexPoint k m δ Δ (j, b)‖ ^ 2 = Δ ^ 2 := by
        rw [simplexPoint_norm_sq hδ hΔ (i, a) (j, b)]
        have hpair : (i, a) ≠ (j, b) := fun h ↦ hij (congrArg Prod.fst h)
        simp [hpair, hij]
      have htri : Δ ^ 2 / 2 ≤
          ‖simplexPoint k m δ Δ (i, a) - f _ hxX‖ ^ 2 +
            ‖simplexPoint k m δ Δ (j, b) - f _ hyX‖ ^ 2 := by
        rw [← hfe, ← hdist]
        have h1 : ‖simplexPoint k m δ Δ (i, a) - simplexPoint k m δ Δ (j, b)‖ ≤
            ‖simplexPoint k m δ Δ (i, a) - f _ hxX‖ +
              ‖simplexPoint k m δ Δ (j, b) - f _ hxX‖ := by
          have : simplexPoint k m δ Δ (i, a) - simplexPoint k m δ Δ (j, b) =
              (simplexPoint k m δ Δ (i, a) - f _ hxX) -
                (simplexPoint k m δ Δ (j, b) - f _ hxX) := by abel
          rw [this]; exact norm_sub_le _ _
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖simplexPoint k m δ Δ (i, a) - f _ hxX‖ -
          ‖simplexPoint k m δ Δ (j, b) - f _ hxX‖)]
      have h2sum : pointCost (simplexPoint k m δ Δ (i, a)) C +
          pointCost (simplexPoint k m δ Δ (j, b)) C ≤ kmeansCost (simplexDataset k m δ Δ) C := by
        rw [kmeansCost_eq_sum]
        have hsub : ({simplexPoint k m δ Δ (i, a), simplexPoint k m δ Δ (j, b)} : Finset _) ⊆
            simplexDataset k m δ Δ := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun z _ _ ↦ pointCost_nonneg z C)
        rwa [Finset.sum_pair hxy_ne] at hle2
      rw [hfeq _ hxX, hfeq _ hyX] at h2sum
      rw [hsum_opt]
      linarith
    · push Not at hcross
      let rep : Fin k → EuclideanSpace ℝ (Fin (k * m + k)) := fun i ↦ (hne i).choose
      have hrep_mem : ∀ i, rep i ∈ simplexCluster k m δ Δ i := fun i ↦ (hne i).choose_spec
      have hrep_X : ∀ i, rep i ∈ simplexDataset k m δ Δ := fun i ↦ by
        rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hrep_mem i⟩
      let g : Fin k → C := fun i ↦ ⟨f (rep i) (hrep_X i), hfC _ _⟩
      have hg_inj : Function.Injective g := by
        intro i j hij
        by_contra hne_ij
        exact hcross i j hne_ij (rep i) (hrep_mem i) (rep j) (hrep_mem j)
          (congrArg Subtype.val hij)
      have hg_bij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hg_inj, by simp [Fintype.card_coe, hCcard]⟩
      rw [← hunion, kmeansCost_biUnion _ _ (fun i _ j _ hij ↦ hdisj hij)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcluster_eq : kmeansCost (simplexCluster k m δ Δ i) C =
          kmeansCost (simplexCluster k m δ Δ i) {(g i).1} := by
        rw [kmeansCost_eq_sum, kmeansCost_singleton_right]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxX : x ∈ simplexDataset k m δ Δ := by
          rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
        rw [hfeq x hxX]
        obtain ⟨j, hj⟩ := hg_bij.2 ⟨f x hxX, hfC x hxX⟩
        have hji : j = i := by
          by_contra hne_ji
          exact hcross i j (Ne.symm hne_ji) x hx (rep j) (hrep_mem j)
            (congrArg Subtype.val hj).symm
        rw [hji] at hj
        rw [congrArg Subtype.val hj]
      rw [hcluster_eq]
      exact optCost_le_of_card_eq (Finset.card_singleton _)
  exact ⟨hne, hdisj, hunion, le_antisymm hle hge⟩

end SimplexGeometry

section LemmaCost

/-- Number of optimal simplex clusters hit by a center subset `C`. -/
noncomputable def hitClusterCount (k m : ℕ) (δ Δ : ℝ)
    (C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin k ↦ (C ∩ simplexCluster k m δ Δ i).Nonempty).card

/-- Points in optimal simplex clusters hit by `C`. -/
noncomputable def simplexHitPoints (k m : ℕ) (δ Δ : ℝ)
    (C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))) :
    Finset (EuclideanSpace ℝ (Fin (k * m + k))) := by
  classical
  exact (Finset.univ.filter fun i : Fin k ↦ (C ∩ simplexCluster k m δ Δ i).Nonempty).biUnion
    (simplexCluster k m δ Δ)

/-- Points in optimal simplex clusters unhit by `C`. -/
noncomputable def simplexUnhitPoints (k m : ℕ) (δ Δ : ℝ)
    (C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))) :
    Finset (EuclideanSpace ℝ (Fin (k * m + k))) := by
  classical
  exact (Finset.univ.filter fun i : Fin k ↦ ¬ (C ∩ simplexCluster k m δ Δ i).Nonempty).biUnion
    (simplexCluster k m δ Δ)

/-- Exact cost of a hit cluster $A_i$ on `simplexDataset`:
$\varphi(A_i, C) = (m - |C \cap A_i|) \delta^2$. -/
theorem simplexCluster_cost_of_hit {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    {C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))} (hCsub : C ⊆ simplexDataset k m δ Δ)
    {i : Fin k} (hhit : (C ∩ simplexCluster k m δ Δ i).Nonempty) :
    kmeansCost (simplexCluster k m δ Δ i) C =
      ((m - (C ∩ simplexCluster k m δ Δ i).card : ℕ) : ℝ) * δ ^ 2 := by
  classical
  obtain ⟨c0, hc0⟩ := hhit
  have hc0C : c0 ∈ C := (Finset.mem_inter.mp hc0).1
  have hc0A : c0 ∈ simplexCluster k m δ Δ i := (Finset.mem_inter.mp hc0).2
  have hCne : C.Nonempty := ⟨c0, hc0C⟩
  have hpc : ∀ x ∈ simplexCluster k m δ Δ i,
      pointCost x C = if x ∈ C then 0 else δ ^ 2 := by
    intro x hxA
    by_cases hxC : x ∈ C
    · simp only [hxC, ↓reduceIte]
      exact pointCost_eq_zero_of_mem hxC
    · simp only [hxC, ↓reduceIte]
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨a0, -, rfl⟩ := Finset.mem_image.mp hc0A
      have hne0 : (i, a) ≠ (i, a0) := fun heq ↦ hxC (heq ▸ hc0C)
      apply le_antisymm
      · refine le_trans (pointCost_le _ hc0C) ?_
        rw [simplexPoint_norm_sq hδ hΔ (i, a) (i, a0)]
        simp [hne0]
      · rw [pointCost_eq_inf' _ hCne]
        refine Finset.le_inf' hCne _ fun c hcC ↦ ?_
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (hCsub hcC)
        have hneq : (i, a) ≠ q := fun heq ↦ hxC (heq ▸ hcC)
        rw [simplexPoint_norm_sq hδ hΔ (i, a) q]
        simp only [hneq, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · nlinarith
  rw [kmeansCost_eq_sum, Finset.sum_congr rfl hpc, Finset.sum_ite, Finset.sum_const_zero,
    zero_add, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : (simplexCluster k m δ Δ i).filter (fun x ↦ x ∉ C) =
      simplexCluster k m δ Δ i \ (C ∩ simplexCluster k m δ Δ i) := by
    ext x; simp [Finset.mem_sdiff]
  rw [hfilt, Finset.card_sdiff_of_subset Finset.inter_subset_right, simplexCluster_card hδ hΔ i]

/-- Exact cost of an unhit cluster $A_i$ on `simplexDataset`:
$\varphi(A_i, C) = m \Delta^2$. -/
theorem simplexCluster_cost_of_unhit {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    {C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))} (hCne : C.Nonempty)
    (hCsub : C ⊆ simplexDataset k m δ Δ)
    {i : Fin k} (hunhit : ¬ (C ∩ simplexCluster k m δ Δ i).Nonempty) :
    kmeansCost (simplexCluster k m δ Δ i) C = (m : ℝ) * Δ ^ 2 := by
  classical
  have hpc : ∀ x ∈ simplexCluster k m δ Δ i, pointCost x C = Δ ^ 2 := by
    intro x hxA
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hxA
    let c0 := hCne.choose
    have hc0 : c0 ∈ C := hCne.choose_spec
    have hdist : ∀ c ∈ C, ‖simplexPoint k m δ Δ (i, a) - c‖ ^ 2 = Δ ^ 2 := fun c hcC ↦ by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (hCsub hcC)
      have hne1 : i ≠ q.1 := by
        intro heq
        apply hunhit
        refine ⟨simplexPoint k m δ Δ q, Finset.mem_inter.mpr ⟨hcC, ?_⟩⟩
        rw [heq]
        exact Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, by cases q; rfl⟩
      have hneq : (i, a) ≠ q := fun heq ↦ hne1 (congrArg Prod.fst heq)
      rw [simplexPoint_norm_sq hδ hΔ (i, a) q]
      simp [hneq, hne1]
    apply le_antisymm
    · exact (hdist c0 hc0) ▸ pointCost_le _ hc0
    · rw [pointCost_eq_inf' _ hCne]
      exact Finset.le_inf' hCne _ fun c hcC ↦ le_of_eq (hdist c hcC).symm
  rw [kmeansCost_eq_sum, Finset.sum_congr rfl hpc, Finset.sum_const, simplexCluster_card hδ hΔ i,
    nsmul_eq_mul]

/-- Exact covered and uncovered costs on `simplexDataset`:
$\varphi(H, C) = (mh - |C|)\delta^2$ and $\varphi(U, C) = (k - h)m\Delta^2$. -/
theorem simplex_hit_unhit_costs {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    {C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))} (hCne : C.Nonempty)
    (hCsub : C ⊆ simplexDataset k m δ Δ) :
    kmeansCost (simplexHitPoints k m δ Δ C) C =
      ((m * hitClusterCount k m δ Δ C : ℝ) - (C.card : ℝ)) * δ ^ 2 ∧
    kmeansCost (simplexUnhitPoints k m δ Δ C) C =
      (((k : ℝ) - (hitClusterCount k m δ Δ C : ℝ)) * (m : ℝ)) * Δ ^ 2 := by
  classical
  have hdisj := simplexCluster_pairwise_disjoint (k := k) (m := m) hδ hΔ
  let Hidx : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ (C ∩ simplexCluster k m δ Δ i).Nonempty
  let Uidx : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ ¬ (C ∩ simplexCluster k m δ Δ i).Nonempty
  have hH_card : Hidx.card = hitClusterCount k m δ Δ C := rfl
  have hU_card : Uidx.card = k - hitClusterCount k m δ Δ C := by
    have hdj : Disjoint Hidx Uidx := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Hidx, Uidx, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact hi2 hi1
    have hun : Hidx ∪ Uidx = Finset.univ := by
      ext i; simp only [Hidx, Uidx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    have hsum := Finset.card_union_of_disjoint hdj
    rw [hun, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hh_le_k : hitClusterCount k m δ Δ C ≤ k := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin k))
      (fun i ↦ (C ∩ simplexCluster k m δ Δ i).Nonempty)
    simpa [hitClusterCount, Fintype.card_fin] using this
  have hsum_inter : ∑ i ∈ Hidx, (C ∩ simplexCluster k m δ Δ i).card = C.card := by
    have hCeq : C = Hidx.biUnion fun i ↦ C ∩ simplexCluster k m δ Δ i := by
      ext x
      simp only [Finset.mem_biUnion, Hidx, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · intro hxC
        have hxX := hCsub hxC
        rw [← simplexCluster_biUnion_eq] at hxX
        obtain ⟨i, -, hxA⟩ := Finset.mem_biUnion.mp hxX
        exact ⟨i, ⟨x, Finset.mem_inter.mpr ⟨hxC, hxA⟩⟩, hxC, hxA⟩
      · rintro ⟨_, -, hxC, -⟩; exact hxC
    conv_rhs => rw [hCeq]
    rw [Finset.card_biUnion]
    intro i _ j _ hij
    exact (hdisj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  constructor
  · unfold simplexHitPoints
    rw [kmeansCost_biUnion _ _ (fun i _ j _ hij ↦ hdisj hij)]
    have heach : ∀ i ∈ Hidx, kmeansCost (simplexCluster k m δ Δ i) C =
        ((m : ℝ) - ((C ∩ simplexCluster k m δ Δ i).card : ℝ)) * δ ^ 2 := fun i hi ↦ by
      have hhit := (Finset.mem_filter.mp hi).2
      rw [simplexCluster_cost_of_hit hδ hΔ hCsub hhit]
      have hle : (C ∩ simplexCluster k m δ Δ i).card ≤ m :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq (simplexCluster_card hδ hΔ i)
      rw [Nat.cast_sub hle]
    rw [Finset.sum_congr rfl heach, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hH_card, ← Nat.cast_sum, hsum_inter]
    ring
  · unfold simplexUnhitPoints
    rw [kmeansCost_biUnion _ _ (fun i _ j _ hij ↦ hdisj hij)]
    have heach : ∀ i ∈ Uidx, kmeansCost (simplexCluster k m δ Δ i) C = (m : ℝ) * Δ ^ 2 :=
      fun i hi ↦ simplexCluster_cost_of_unhit hδ hΔ hCne hCsub (Finset.mem_filter.mp hi).2
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, hU_card,
      Nat.cast_sub hh_le_k]
    ring

/-- **Lemma 5.2 (`lem:cost`, `main.tex:1095-1102`)**:
If $C \subseteq X_{k, m, \delta, \Delta}$ has $|C| = t \ge 1$ centers hitting $h$ optimal
clusters, then
$$\varphi(X, C) = (mh - t)\delta^2 + (k - h)m\Delta^2.$$ -/
theorem simplex_kmeansCost_eq {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    {C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))} (hCne : C.Nonempty)
    (hCsub : C ⊆ simplexDataset k m δ Δ) :
    kmeansCost (simplexDataset k m δ Δ) C =
      ((m * hitClusterCount k m δ Δ C : ℝ) - (C.card : ℝ)) * δ ^ 2 +
        (((k : ℝ) - (hitClusterCount k m δ Δ C : ℝ)) * (m : ℝ)) * Δ ^ 2 := by
  classical
  have hdisj_idx : Disjoint
      (Finset.univ.filter fun i : Fin k ↦ (C ∩ simplexCluster k m δ Δ i).Nonempty)
      (Finset.univ.filter fun i : Fin k ↦ ¬ (C ∩ simplexCluster k m δ Δ i).Nonempty) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2 h1
  have hunion : simplexHitPoints k m δ Δ C ∪ simplexUnhitPoints k m δ Δ C =
      simplexDataset k m δ Δ := by
    unfold simplexHitPoints simplexUnhitPoints
    rw [← Finset.union_biUnion]
    have hall : (Finset.univ.filter fun i : Fin k ↦ (C ∩ simplexCluster k m δ Δ i).Nonempty) ∪
        (Finset.univ.filter fun i : Fin k ↦ ¬ (C ∩ simplexCluster k m δ Δ i).Nonempty) =
        Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    rw [hall, simplexCluster_biUnion_eq]
  have hdisj_pts : Disjoint (simplexHitPoints k m δ Δ C) (simplexUnhitPoints k m δ Δ C) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx1
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx2
    have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj_idx hi (h ▸ hj)
    exact Finset.disjoint_left.mp (simplexCluster_pairwise_disjoint hδ hΔ hij) hxi hxj
  rw [← hunion, kmeansCost_union_disjoint hdisj_pts]
  obtain ⟨hH, hU⟩ := simplex_hit_unhit_costs hδ hΔ hCne hCsub
  rw [hH, hU]

end LemmaCost

section SimplexHitAPI

theorem simplexHitPoints_subset_dataset (k m : ℕ) (δ Δ : ℝ)
    (C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))) :
    simplexHitPoints k m δ Δ C ⊆ simplexDataset k m δ Δ := by
  classical
  unfold simplexHitPoints
  rw [← simplexCluster_biUnion_eq]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)

theorem hitClusterCount_le_card {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    (C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))) :
    hitClusterCount k m δ Δ C ≤ C.card := by
  classical
  have hpick : ∀ i : (Finset.univ.filter fun i : Fin k ↦
        (C ∩ simplexCluster k m δ Δ i).Nonempty),
      ∃ c ∈ C, c ∈ simplexCluster k m δ Δ i.1 := fun i ↦ by
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp i.2).2
    exact ⟨c, (Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hc).2⟩
  choose f hfC hfA using hpick
  have hinj : Function.Injective (fun i ↦ (⟨f i, hfC i⟩ : C)) := by
    intro i₁ i₂ h
    by_contra hne
    have hne' : i₁.1 ≠ i₂.1 := fun h1 ↦ hne (Subtype.ext h1)
    have hf_eq : f i₁ = f i₂ := congrArg Subtype.val h
    exact Finset.disjoint_left.mp (simplexCluster_pairwise_disjoint hδ hΔ hne')
      (hfA i₁) (hf_eq ▸ hfA i₂)
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa only [Fintype.card_coe, hitClusterCount] using hcard

theorem hitClusterCount_singleton {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    {x : EuclideanSpace ℝ (Fin (k * m + k))} (hx : x ∈ simplexDataset k m δ Δ) :
    hitClusterCount k m δ Δ {x} = 1 := by
  classical
  rw [← simplexCluster_biUnion_eq] at hx
  obtain ⟨i0, -, hi0⟩ := Finset.mem_biUnion.mp hx
  have hfilt : (Finset.univ.filter fun i : Fin k ↦
      (({x} : Finset _) ∩ simplexCluster k m δ Δ i).Nonempty) = {i0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨y, hy⟩
      rw [Finset.mem_inter, Finset.mem_singleton] at hy
      by_contra hne
      exact Finset.disjoint_left.mp (simplexCluster_pairwise_disjoint hδ hΔ hne)
        (hy.1 ▸ hy.2) hi0
    · rintro rfl
      exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hi0⟩⟩
  unfold hitClusterCount
  rw [hfilt, Finset.card_singleton]

theorem hitClusterCount_insert_of_mem_hit {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    {C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))}
    {x : EuclideanSpace ℝ (Fin (k * m + k))} (hxH : x ∈ simplexHitPoints k m δ Δ C) :
    hitClusterCount k m δ Δ (insert x C) = hitClusterCount k m δ Δ C := by
  classical
  unfold hitClusterCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy⟩
    rw [Finset.mem_inter, Finset.mem_insert] at hy
    rcases hy.1 with rfl | hyC
    · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxH
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (simplexCluster_pairwise_disjoint hδ hΔ hne) hy.2 hxj
      exact hij ▸ (Finset.mem_filter.mp hj).2
    · exact ⟨y, Finset.mem_inter.mpr ⟨hyC, hy.2⟩⟩
  · intro hne
    exact hne.mono (Finset.inter_subset_inter_right (Finset.subset_insert _ _))

theorem hitClusterCount_insert_of_not_mem_hit {k m : ℕ} {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    {C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))}
    {x : EuclideanSpace ℝ (Fin (k * m + k))} (hxX : x ∈ simplexDataset k m δ Δ)
    (hxH : x ∉ simplexHitPoints k m δ Δ C) :
    hitClusterCount k m δ Δ (insert x C) = hitClusterCount k m δ Δ C + 1 := by
  classical
  rw [← simplexCluster_biUnion_eq] at hxX
  obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hxX
  have hj_not : j ∉ Finset.univ.filter (fun i : Fin k ↦
      (C ∩ simplexCluster k m δ Δ i).Nonempty) := fun hj ↦
    hxH (Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩)
  have heq : (Finset.univ.filter fun i : Fin k ↦
        (insert x C ∩ simplexCluster k m δ Δ i).Nonempty) =
      insert j (Finset.univ.filter fun i : Fin k ↦
        (C ∩ simplexCluster k m δ Δ i).Nonempty) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨y, hy⟩
      rw [Finset.mem_inter, Finset.mem_insert] at hy
      rcases hy.1 with rfl | hyC
      · left
        by_contra hne
        exact Finset.disjoint_left.mp (simplexCluster_pairwise_disjoint hδ hΔ hne) hy.2 hxj
      · right; exact ⟨y, Finset.mem_inter.mpr ⟨hyC, hy.2⟩⟩
    · rintro (rfl | hne)
      · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hxj⟩⟩
      · exact hne.mono (Finset.inter_subset_inter_right (Finset.subset_insert _ _))
  unfold hitClusterCount
  rw [heq, Finset.card_insert_of_notMem hj_not]

end SimplexHitAPI

end Papers.arxiv_2608_02318

end
