module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Koshelev, "Modularity in planted
   partition model", arXiv:2609.07896, https://arxiv.org/abs/2609.07896, DOI:
   https://doi.org/10.1007/s10287-023-00466-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07896.PlantedSpectrum

/-!
# Modularity of the Expected Planted Partition Graph `H(n, k, p, q)`

This module formalizes the canonical cluster partition, modularity bounds, exact closed-form
modularity, and denominator comparison inequalities for the expected planted partition graph
`H(n, k, p, q)` from Mikhail Koshelev, *Modularity in planted partition model*
(`arXiv:2609.07896`):

1. **Planted Cluster Partition (`plantedClusterPartition`)**: canonical `k`-cluster partition of
   `Fin (n * k)` into clusters of size `n` and its exact partition modularity
   `(n - 1)p / d - 1 / k`.
2. **Modularity Bounds and Exact Closed Form (`modularity_plantedExpectedWeight_bounds`,
   `modularity_plantedExpectedWeight_eq`)**:
   `(n - 1)p / d - 1 / k ≤ q*(H(n, k, p, q)) ≤ max(p, |(n - 1)p - nq|) / d`, together with the
   exact evaluation `q*(H(n, k, p, q)) = max(0, (n - 1)p / d - 1 / k)`.
3. **Denominator Comparison Inequalities**: deterministic comparison bounds between the regular
   degree `d = (n - 1)p + (nk - n)q` and the Section 1 denominator `D₁ = (n - 1)p + (nk - k)q`.

## Main declarations

- `plantedClusterPart`, `plantedClusterPartition`, `subsetWeight_plantedClusterPart`,
  `partitionModularity_plantedClusterPartition`.
- `modularity_plantedExpectedWeight_bounds_of_deg_pos`, `plantedExpectedDeg_pos_of_sq_add_sq_pos`,
  `modularity_plantedExpectedWeight_bounds`, `modularity_plantedExpectedWeight_eq`.
- `plantedSectionOneDenom_le_two_mul_plantedExpectedDeg`,
  `plantedExpectedDeg_pos_of_sectionOneDenom_pos`,
  `modularity_plantedExpectedWeight_le_sectionOne`,
  `sectionOne_sub_le_modularity_plantedExpectedWeight`,
  `abs_modularity_plantedExpectedWeight_sub_sectionOne_le`.

## Source correspondence

`main.tex` (Section 4, lines 479–497, and Section 1 bridge):
- Theorem 4.2 (`\label{dmain}`, `main.tex:481-487`):
  `plantedClusterPartition`, `partitionModularity_plantedClusterPartition`,
  `modularity_plantedExpectedWeight_bounds_of_deg_pos`,
  `modularity_plantedExpectedWeight_bounds`, `modularity_plantedExpectedWeight_eq`.
- Section 1 vs. Section 4 denominator comparison (`main.tex:129-162`, `main.tex:481-497`):
  `plantedSectionOneDenom_le_two_mul_plantedExpectedDeg`,
  `plantedExpectedDeg_pos_of_sectionOneDenom_pos`,
  `modularity_plantedExpectedWeight_le_sectionOne`,
  `sectionOne_sub_le_modularity_plantedExpectedWeight`,
  `abs_modularity_plantedExpectedWeight_sub_sectionOne_le`.
  (Theorem 4.2's degenerate `n = 1` or `k = 1` zero-degree cases under `p ^ 2 + q ^ 2 > 0` are
  handled explicitly via `0 < plantedExpectedDeg n k p q` and automatic positivity for `2 ≤ n`,
  `2 ≤ k`.)
-/

public section

namespace Papers.arxiv_2609_07896

open Finset Matrix Polynomial WeightedGraph
open scoped BigOperators

/-! ### 1. Planted Cluster Partition, Modularity Bounds, and Exact Closed-Form Modularity -/

section Modularity

/-- The `c`-th planted cluster `{c * n, …, (c + 1) * n - 1}` in `Fin (n * k)`. -/
def plantedClusterPart (n k : ℕ) (c : Fin k) : Finset (Fin (n * k)) :=
  Finset.univ.map ⟨fun j : Fin n ↦ prodClusterEquiv n k (c, j),
    fun _ _ h ↦ (Prod.mk.inj ((prodClusterEquiv n k).injective h)).2⟩

/-- Definitional expansion of `plantedClusterPart`. -/
theorem plantedClusterPart_def (n k : ℕ) (c : Fin k) :
    plantedClusterPart n k c =
      Finset.univ.map ⟨fun j : Fin n ↦ prodClusterEquiv n k (c, j),
        fun _ _ h ↦ (Prod.mk.inj ((prodClusterEquiv n k).injective h)).2⟩ := by
  rfl

@[simp]
theorem card_plantedClusterPart (n k : ℕ) (c : Fin k) :
    (plantedClusterPart n k c).card = n := by
  simp [plantedClusterPart]

theorem mem_plantedClusterPart_iff {n k : ℕ} (hn : 1 ≤ n) {c : Fin k} {v : Fin (n * k)} :
    v ∈ plantedClusterPart n k c ↔ v.1 / n = c.1 := by
  simp only [plantedClusterPart, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨j, rfl⟩
    exact prodClusterEquiv_div hn (c, j)
  · let x := (prodClusterEquiv n k).symm v
    have hx : prodClusterEquiv n k x = v := (prodClusterEquiv n k).apply_symm_apply v
    have hxc : x.1 = c := Fin.ext (by rw [← prodClusterEquiv_div hn x, hx, hv])
    refine ⟨x.2, ?_⟩
    change prodClusterEquiv n k (c, x.2) = v
    rw [← hxc, Prod.mk.eta, hx]

theorem plantedClusterPart_nonempty {n k : ℕ} (hn : 1 ≤ n) (c : Fin k) :
    (plantedClusterPart n k c).Nonempty := by
  rw [← Finset.card_pos, card_plantedClusterPart]
  omega

theorem pairwiseDisjoint_plantedClusterPart {n k : ℕ} (hn : 1 ≤ n) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint (plantedClusterPart n k) := by
  intro c₁ _ c₂ _ hne
  change Disjoint (plantedClusterPart n k c₁) (plantedClusterPart n k c₂)
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_plantedClusterPart_iff hn] at hv₁ hv₂
  exact hne (Fin.ext (hv₁.symm.trans hv₂))

/-- Canonical `k`-cluster vertex partition `𝒜 = {A₁, …, Aₖ}` of `Fin (n * k)` for `n ≥ 1`. -/
def plantedClusterPartition {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Finpartition (Finset.univ : Finset (Fin (n * k))) where
  parts := Finset.univ.image (plantedClusterPart n k)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hB
    have hc : c₁ ≠ c₂ := fun h ↦ hAB (congrArg _ h)
    exact pairwiseDisjoint_plantedClusterPart hn (Set.mem_univ c₁) (Set.mem_univ c₂) hc
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and, iff_true]
    let x := (prodClusterEquiv n k).symm v
    refine ⟨x.1, Finset.mem_map.mpr ⟨x.2, Finset.mem_univ _, ?_⟩⟩
    change prodClusterEquiv n k (x.1, x.2) = v
    rw [Prod.mk.eta]
    exact (prodClusterEquiv n k).apply_symm_apply v
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro c hc
    exact (plantedClusterPart_nonempty hn c).ne_empty hc

theorem plantedClusterPart_injective {n k : ℕ} (hn : 1 ≤ n) :
    Function.Injective (plantedClusterPart n k) := by
  intro c₁ c₂ h
  obtain ⟨v, hv⟩ := plantedClusterPart_nonempty hn c₁
  have hv₂ : v ∈ plantedClusterPart n k c₂ := h ▸ hv
  rw [mem_plantedClusterPart_iff hn] at hv hv₂
  exact Fin.ext (hv.symm.trans hv₂)

private lemma sum_fin_ite_eq_zero {m : ℕ} (hm : 1 ≤ m) (i₀ : Fin m) (a : ℝ) :
    (∑ i : Fin m, if i = i₀ then (0 : ℝ) else a) = ((m : ℝ) - 1) * a := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
  have hzero : (if i₀ = i₀ then (0 : ℝ) else a) = 0 := by simp
  have hcongr : (∑ i ∈ Finset.univ.erase i₀, if i = i₀ then (0 : ℝ) else a) =
      ∑ _i ∈ Finset.univ.erase i₀, a :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hzero, hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one, add_zero]

theorem subsetWeight_plantedClusterPart {n k : ℕ} (hn : 1 ≤ n) (p q : ℝ) (c : Fin k) :
    subsetWeight (plantedExpectedWeight n k p q) (plantedClusterPart n k c) =
      (n : ℝ) * ((n : ℝ) - 1) * p / 2 := by
  rw [subsetWeight_def, interWeight_def]
  simp only [plantedClusterPart, Finset.sum_map]
  change (∑ i : Fin n, ∑ j : Fin n,
      plantedExpectedWeight n k p q
        (prodClusterEquiv n k (c, i)) (prodClusterEquiv n k (c, j))) / 2 = _
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, plantedExpectedWeight n k p q
          (prodClusterEquiv n k (c, i)) (prodClusterEquiv n k (c, j))) =
        ((n : ℝ) - 1) * p := by
    intro i
    have hpt : ∀ j : Fin n,
        plantedExpectedWeight n k p q
            (prodClusterEquiv n k (c, i)) (prodClusterEquiv n k (c, j)) =
          if j = i then 0 else p := fun j ↦ by
      rw [plantedExpectedWeight_prodClusterEquiv hn p q]
      simp [eq_comm]
    simp_rw [hpt]
    exact sum_fin_ite_eq_zero hn i p
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

@[simp]
theorem parts_plantedClusterPartition {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (plantedClusterPartition hn k).parts = Finset.univ.image (plantedClusterPart n k) := by
  rfl

/-- Exact modularity `(n - 1)p / d - 1 / k` of the planted `k`-cluster partition on
`H(n, k, p, q)` whenever `d > 0`. -/
theorem partitionModularity_plantedClusterPartition {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 < plantedExpectedDeg n k p q) :
    partitionModularity (plantedExpectedWeight n k p q) (plantedClusterPartition hn k) =
      ((n : ℝ) - 1) * p / plantedExpectedDeg n k p q - 1 / (k : ℝ) := by
  have hnk : 0 < n * k := Nat.mul_pos hn hk
  have : Nonempty (Fin (n * k)) := ⟨⟨0, hnk⟩⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hreg := isRegularWeight_plantedExpectedWeight hn hk hp hq
  have htot : totalWeight (plantedExpectedWeight n k p q) =
      plantedExpectedDeg n k p q * ((n : ℝ) * (k : ℝ)) / 2 := by
    rw [totalWeight_of_isRegularWeight hreg, Fintype.card_fin, Nat.cast_mul]
  have htot0 : totalWeight (plantedExpectedWeight n k p q) ≠ 0 := by
    rw [htot]; positivity
  rw [partitionModularity_def, edgeContribution_def, ite_eq_right_iff.mpr fun h ↦ (htot0 h).elim,
    degreeTax_of_isRegularWeight hreg hd, Fintype.card_fin, parts_plantedClusterPartition,
    Finset.sum_image (fun c₁ _ c₂ _ h ↦ plantedClusterPart_injective hn h),
    Finset.sum_image (fun c₁ _ c₂ _ h ↦ plantedClusterPart_injective hn h)]
  simp_rw [subsetWeight_plantedClusterPart hn p q, htot, card_plantedClusterPart, Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hd.ne', hn_pos.ne', hk_pos.ne']

/-- Modularity bounds for `H(n, k, p, q)`: for all positive integers `n, k ≥ 1` and `p, q ≥ 0`
with positive degree `d = (n - 1)p + (nk - n)q > 0`,
`(n - 1)p / d - 1 / k ≤ q*(H(n, k, p, q)) ≤ max(p, |(n - 1)p - nq|) / d`. -/
theorem modularity_plantedExpectedWeight_bounds_of_deg_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 < plantedExpectedDeg n k p q) :
    ((n : ℝ) - 1) * p / plantedExpectedDeg n k p q - 1 / (k : ℝ) ≤
        modularity (plantedExpectedWeight n k p q) ∧
      modularity (plantedExpectedWeight n k p q) ≤
        max p |((n : ℝ) - 1) * p - (n : ℝ) * q| / plantedExpectedDeg n k p q := by
  refine ⟨?_, ?_⟩
  · rw [← partitionModularity_plantedClusterPartition hn hk hp hq hd]
    exact partitionModularity_le_modularity _ _
  · exact (isNDLambdaGraph_plantedExpectedWeight hn hk hp hq).modularity_le_div
      (Nat.mul_pos hn hk) hd

/-- When `n, k ≥ 2` and `p, q ≥ 0`, `p ^ 2 + q ^ 2 > 0` implies strictly positive vertex degree
`plantedExpectedDeg n k p q > 0`. -/
theorem plantedExpectedDeg_pos_of_sq_add_sq_pos {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p ^ 2 + q ^ 2) :
    0 < plantedExpectedDeg n k p q := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnkn : (2 : ℝ) ≤ (n * k : ℝ) - n := by
    have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  rw [plantedExpectedDeg_def]
  by_cases hp0 : p = 0
  · subst hp0; have hq_pos : 0 < q := by nlinarith
    nlinarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0); nlinarith

/-- Modularity bounds for `H(n, k, p, q)` on non-degenerate cluster parameters `n, k ≥ 2` and
`p, q ≥ 0` satisfying `p ^ 2 + q ^ 2 > 0`. -/
theorem modularity_plantedExpectedWeight_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p ^ 2 + q ^ 2) :
    ((n : ℝ) - 1) * p / plantedExpectedDeg n k p q - 1 / (k : ℝ) ≤
        modularity (plantedExpectedWeight n k p q) ∧
      modularity (plantedExpectedWeight n k p q) ≤
        max p |((n : ℝ) - 1) * p - (n : ℝ) * q| / plantedExpectedDeg n k p q :=
  modularity_plantedExpectedWeight_bounds_of_deg_pos (by omega) (by omega) hp hq
    (plantedExpectedDeg_pos_of_sq_add_sq_pos hn hk hp hq hpq)

/-- Exact closed-form modularity of `H(n, k, p, q)`: for all `n, k ≥ 1` and `p, q ≥ 0` with
`d = (n - 1)p + (nk - n)q > 0`, the maximum modularity of `H(n, k, p, q)` is attained either by
the trivial one-part partition `⊤` (`q = 0`) or by the planted `k`-cluster partition
(`q = (n - 1)p / d - 1 / k`):
`q*(H(n, k, p, q)) = max 0 ((n - 1)p / d - 1 / k)`. -/
theorem modularity_plantedExpectedWeight_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 < plantedExpectedDeg n k p q) :
    modularity (plantedExpectedWeight n k p q) =
      max 0 (((n : ℝ) - 1) * p / plantedExpectedDeg n k p q - 1 / (k : ℝ)) := by
  refine le_antisymm ?_ (max_le (modularity_nonneg _)
    (modularity_plantedExpectedWeight_bounds_of_deg_pos hn hk hp hq hd).1)
  rw [modularity_le_iff]
  intro P
  have hnk : 0 < n * k := Nat.mul_pos hn hk
  have : Nonempty (Fin (n * k)) := ⟨⟨0, hnk⟩⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  set d := plantedExpectedDeg n k p q with hd_def
  have hreg : IsRegularWeight (plantedExpectedWeight n k p q) d :=
    isRegularWeight_plantedExpectedWeight hn hk hp hq
  have htot : totalWeight (plantedExpectedWeight n k p q) = d * ((n : ℝ) * (k : ℝ)) / 2 := by
    rw [totalWeight_of_isRegularWeight hreg, Fintype.card_fin, Nat.cast_mul]
  have htot0 : totalWeight (plantedExpectedWeight n k p q) ≠ 0 := by rw [htot]; positivity
  -- Cluster-intersection counts `a A c = |A ∩ C_c|`
  let a : Finset (Fin (n * k)) → Fin k → ℝ :=
    fun A c ↦ ((A ∩ plantedClusterPart n k c).card : ℝ)
  have ha_nn : ∀ A c, 0 ≤ a A c := fun A c ↦ Nat.cast_nonneg _
  have ha_le_n : ∀ A c, a A c ≤ n := fun A c ↦ by
    have hle : (A ∩ plantedClusterPart n k c).card ≤ (plantedClusterPart n k c).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [card_plantedClusterPart] at hle; dsimp only [a]; exact_mod_cast hle
  have hA_decomp : ∀ A : Finset (Fin (n * k)),
      Finset.univ.biUnion (fun c : Fin k ↦ A ∩ plantedClusterPart n k c) = A := by
    intro A; ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
    refine ⟨fun ⟨_, hvA, _⟩ ↦ hvA, fun hvA ↦ ?_⟩
    let x := (prodClusterEquiv n k).symm v
    refine ⟨x.1, hvA, ?_⟩
    simp only [plantedClusterPart, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨x.2, ?_⟩
    change prodClusterEquiv n k (x.1, x.2) = v
    rw [Prod.mk.eta]; exact (prodClusterEquiv n k).apply_symm_apply v
  have hA_disj : ∀ A : Finset (Fin (n * k)),
      ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun c : Fin k ↦ A ∩ plantedClusterPart n k c) := by
    intro A c₁ _ c₂ _ hne
    exact (pairwiseDisjoint_plantedClusterPart hn (Set.mem_univ c₁) (Set.mem_univ c₂) hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hsum_c : ∀ A : Finset (Fin (n * k)), ∑ c : Fin k, a A c = (A.card : ℝ) := by
    intro A; have hc := Finset.card_biUnion (hA_disj A)
    rw [hA_decomp A] at hc; dsimp only [a]; exact_mod_cast hc.symm
  have hsum_A : ∀ c : Fin k, ∑ A ∈ P.parts, a A c = (n : ℝ) := by
    intro c
    have hp_disj : (P.parts : Set (Finset (Fin (n * k)))).PairwiseDisjoint
        (fun A ↦ A ∩ plantedClusterPart n k c) := by
      intro A₁ hA₁ A₂ hA₂ hne
      exact (P.supIndep.pairwiseDisjoint hA₁ hA₂ hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
    have hp_union : P.parts.biUnion (fun A ↦ A ∩ plantedClusterPart n k c) =
        plantedClusterPart n k c := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_inter]
      refine ⟨fun ⟨_, _, _, hvc⟩ ↦ hvc, fun hvc ↦ ?_⟩
      obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.mp (P.biUnion_parts.symm ▸ Finset.mem_univ v)
      exact ⟨A, hA, hvA, hvc⟩
    have hc := Finset.card_biUnion hp_disj
    rw [hp_union, card_plantedClusterPart] at hc; dsimp only [a]; exact_mod_cast hc.symm
  -- Exact quadratic evaluation of `interWeight _ A A`
  have hinter_A : ∀ A : Finset (Fin (n * k)),
      interWeight (plantedExpectedWeight n k p q) A A =
        (p - q) * (∑ c : Fin k, a A c ^ 2) + q * (A.card : ℝ) ^ 2 - p * (A.card : ℝ) := by
    intro A
    have hbi1 : interWeight (plantedExpectedWeight n k p q) A A =
        ∑ c₁ : Fin k,
          interWeight (plantedExpectedWeight n k p q) (A ∩ plantedClusterPart n k c₁) A := by
      nth_rw 1 [← hA_decomp A]; exact interWeight_biUnion_left _ _ _ (hA_disj A) A
    rw [hbi1]
    have hblock : ∀ c₁ c₂ : Fin k,
        interWeight (plantedExpectedWeight n k p q)
          (A ∩ plantedClusterPart n k c₁) (A ∩ plantedClusterPart n k c₂) =
          if c₁ = c₂ then a A c₁ * (a A c₁ - 1) * p else a A c₁ * a A c₂ * q := by
      intro c₁ c₂; rw [interWeight_def]
      by_cases hcc : c₁ = c₂
      · subst hcc; simp only [↓reduceIte]
        let S := A ∩ plantedClusterPart n k c₁
        have hinner : ∀ u ∈ S,
            (∑ v ∈ S, plantedExpectedWeight n k p q u v) = ((S.card : ℝ) - 1) * p := by
          intro u hu
          have hu_cl := (mem_plantedClusterPart_iff hn).mp (Finset.mem_inter.mp hu).2
          rw [← Finset.sum_erase_add _ _ hu, plantedExpectedWeight_self, add_zero]
          have hcongr : (∑ v ∈ S.erase u, plantedExpectedWeight n k p q u v) =
              ∑ _v ∈ S.erase u, p := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hvu : u ≠ v := (Finset.ne_of_mem_erase hv).symm
            have hv_cl := (mem_plantedClusterPart_iff hn).mp
              (Finset.mem_inter.mp (Finset.mem_of_mem_erase hv)).2
            simp [plantedExpectedWeight_def, hvu, hu_cl, hv_cl]
          rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul,
            Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩), Nat.cast_one]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; dsimp only [a, S]; ring
      · simp only [hcc, ↓reduceIte]
        have hcongr : ∀ u ∈ A ∩ plantedClusterPart n k c₁,
            (∑ v ∈ A ∩ plantedClusterPart n k c₂, plantedExpectedWeight n k p q u v) =
              a A c₂ * q := by
          intro u hu
          have hu_cl := (mem_plantedClusterPart_iff hn).mp (Finset.mem_inter.mp hu).2
          have hv_eq : ∀ v ∈ A ∩ plantedClusterPart n k c₂,
              plantedExpectedWeight n k p q u v = q := by
            intro v hv
            have hv_cl := (mem_plantedClusterPart_iff hn).mp (Finset.mem_inter.mp hv).2
            have huv_div : u.1 / n ≠ v.1 / n := by
              rw [hu_cl, hv_cl]; exact fun h ↦ hcc (Fin.ext h)
            have huv : u ≠ v := fun h ↦ huv_div (h ▸ rfl)
            simp [plantedExpectedWeight_def, huv, huv_div]
          rw [Finset.sum_congr rfl hv_eq, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]; dsimp only [a]; ring
    have hrow : ∀ c₁ : Fin k,
        interWeight (plantedExpectedWeight n k p q) (A ∩ plantedClusterPart n k c₁) A =
          a A c₁ * (a A c₁ - 1) * p +
            ∑ c₂ ∈ Finset.univ.erase c₁, a A c₁ * a A c₂ * q := by
      intro c₁
      have hbi2 : interWeight (plantedExpectedWeight n k p q)
          (A ∩ plantedClusterPart n k c₁) A =
          ∑ c₂ : Fin k, interWeight (plantedExpectedWeight n k p q)
            (A ∩ plantedClusterPart n k c₂) (A ∩ plantedClusterPart n k c₁) := by
        rw [interWeight_comm (plantedExpectedWeight_comm n k p q)]
        nth_rw 1 [← hA_decomp A]; exact interWeight_biUnion_left _ _ _ (hA_disj A) _
      rw [hbi2]
      have hcomm : ∀ c₂ : Fin k,
          interWeight (plantedExpectedWeight n k p q)
              (A ∩ plantedClusterPart n k c₂) (A ∩ plantedClusterPart n k c₁) =
            if c₁ = c₂ then a A c₁ * (a A c₁ - 1) * p else a A c₁ * a A c₂ * q := by
        intro c₂; rw [interWeight_comm (plantedExpectedWeight_comm n k p q), hblock c₁ c₂]
      simp_rw [hcomm]; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c₁)]
      simp only [↓reduceIte, add_comm]; congr 1
      exact Finset.sum_congr rfl fun c₂ hc₂ ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hc₂).symm h).elim
    simp_rw [hrow]
    have hsplit : ∀ c₁ : Fin k,
        a A c₁ * (a A c₁ - 1) * p + (∑ c₂ ∈ Finset.univ.erase c₁, a A c₁ * a A c₂ * q) =
          (p - q) * a A c₁ ^ 2 + q * (a A c₁ * ∑ c₂ : Fin k, a A c₂) - p * a A c₁ := by
      intro c₁
      have herase : (∑ c₂ ∈ Finset.univ.erase c₁, a A c₁ * a A c₂ * q) =
          q * (a A c₁ * ∑ c₂ : Fin k, a A c₂) - q * a A c₁ ^ 2 := by
        have htot_c : (∑ c₂ : Fin k, a A c₁ * a A c₂ * q) =
            (∑ c₂ ∈ Finset.univ.erase c₁, a A c₁ * a A c₂ * q) + a A c₁ * a A c₁ * q :=
          (Finset.sum_erase_add _ _ (Finset.mem_univ c₁)).symm
        have hfac : (∑ c₂ : Fin k, a A c₁ * a A c₂ * q) =
            q * (a A c₁ * ∑ c₂ : Fin k, a A c₂) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c₂ _ ↦ by ring
        linarith
      rw [herase]; ring
    simp_rw [hsplit, hsum_c A, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsum_c A]; ring
  -- Assemble `d * n * k * partitionModularity`
  have hsum_card_P : ∑ A ∈ P.parts, (A.card : ℝ) = (n : ℝ) * (k : ℝ) := by
    have hc : (∑ A ∈ P.parts, A.card : ℕ) = n * k := by simpa using P.sum_card_parts
    exact_mod_cast hc
  have hdnk_pos : 0 < d * (n : ℝ) * (k : ℝ) := by positivity
  have hq_expand : d * (n : ℝ) * (k : ℝ) *
      partitionModularity (plantedExpectedWeight n k p q) P =
      (p - q) * (∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2) +
        ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ)) *
          (∑ A ∈ P.parts, (A.card : ℝ) ^ 2) -
        p * (n : ℝ) * (k : ℝ) := by
    rw [partitionModularity_def, edgeContribution_def,
      ite_eq_right_iff.mpr fun h ↦ (htot0 h).elim,
      degreeTax_of_isRegularWeight hreg hd, Fintype.card_fin]
    simp_rw [subsetWeight_def, hinter_A, htot, Nat.cast_mul]
    have hlin : ∑ A ∈ P.parts,
        (((p - q) * (∑ c : Fin k, a A c ^ 2) + q * (A.card : ℝ) ^ 2 - p * (A.card : ℝ)) / 2 /
          (d * ((n : ℝ) * (k : ℝ)) / 2)) =
        ((p - q) * (∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2) +
          q * (∑ A ∈ P.parts, (A.card : ℝ) ^ 2) -
          p * (∑ A ∈ P.parts, (A.card : ℝ))) / (d * (n : ℝ) * (k : ℝ)) := by
      have h1 : ∀ x : ℝ, x / 2 / (d * ((n : ℝ) * (k : ℝ)) / 2) = x / (d * (n : ℝ) * (k : ℝ)) :=
        fun x ↦ by field_simp [hd.ne', hn_pos.ne', hk_pos.ne']
      simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hlin, hsum_card_P, ← Finset.sum_div]
    have hd_eq : d = ((n : ℝ) - 1) * p + ((n : ℝ) * (k : ℝ) - n) * q := by
      rw [hd_def, plantedExpectedDeg_def]
    have hd_ne : d ≠ 0 := hd.ne'
    field_simp [hd_ne, hn_pos.ne', hk_pos.ne']; rw [hd_eq]; ring
  -- Elementary quadratic inequalities on `a A c` and `|A|`
  have hsum_sq_le_kn2 : (∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2) ≤ (k : ℝ) * (n : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    calc
      (∑ c : Fin k, ∑ A ∈ P.parts, a A c ^ 2)
          ≤ ∑ c : Fin k, ∑ A ∈ P.parts, (n : ℝ) * a A c := by
            refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun A _ ↦ ?_
            nlinarith [ha_nn A c, ha_le_n A c]
      _ = ∑ c : Fin k, (n : ℝ) * (n : ℝ) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← Finset.mul_sum, hsum_A c]
      _ = (k : ℝ) * (n : ℝ) ^ 2 := by simp [sq]
  have hsq_ge_sum_sq : (∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2) ≤
      ∑ A ∈ P.parts, (A.card : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun A _ ↦ ?_
    rw [← hsum_c A]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun c _ ↦ ha_nn A c
  have hsq_le_k_sum_sq : (∑ A ∈ P.parts, (A.card : ℝ) ^ 2) ≤
      (k : ℝ) * ∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun A _ ↦ ?_; rw [← hsum_c A]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) (a A) (fun _ ↦ 1)
    simpa [mul_comm] using hcs
  -- Exhaustive split on `(n - 1)p ≥ nq` vs `(n - 1)p < nq`
  by_cases hregime : (n : ℝ) * q ≤ ((n : ℝ) - 1) * p
  · refine le_trans ?_ (le_max_right 0 _)
    have hcoeff_nonpos : ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hregime) (by positivity)
    have hstep1 : ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ)) *
          (∑ A ∈ P.parts, (A.card : ℝ) ^ 2) ≤
        ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ)) *
          (∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2) :=
      mul_le_mul_of_nonpos_left hsq_ge_sum_sq hcoeff_nonpos
    have hcomb_nn : 0 ≤ (p - q) +
        ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ)) := by
      have hnum : 0 ≤ ((k : ℝ) - 1) * ((n : ℝ) * (p - q)) + p := by
        have hk1 : 0 ≤ (k : ℝ) - 1 := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        have hnpq : p ≤ (n : ℝ) * (p - q) := by linarith
        nlinarith
      have hid : (p - q) + ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ)) =
          (((k : ℝ) - 1) * ((n : ℝ) * (p - q)) + p) / ((n : ℝ) * (k : ℝ)) := by
        field_simp [hn_pos.ne', hk_pos.ne']; ring
      rw [hid]; exact div_nonneg hnum (by positivity)
    have hprod_le : d * (n : ℝ) * (k : ℝ) *
        partitionModularity (plantedExpectedWeight n k p q) P ≤
        d * (n : ℝ) * (k : ℝ) * (((n : ℝ) - 1) * p / d - 1 / (k : ℝ)) := by
      have hstep2 : ((p - q) + ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ))) *
            (∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2) ≤
          ((p - q) + ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ))) *
            ((k : ℝ) * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_sq_le_kn2 hcomb_nn
      have htarget :
          ((p - q) + ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ))) *
              ((k : ℝ) * (n : ℝ) ^ 2) - p * (n : ℝ) * (k : ℝ) =
            d * (n : ℝ) * (k : ℝ) * (((n : ℝ) - 1) * p / d - 1 / (k : ℝ)) := by
        have hd_eq : d = ((n : ℝ) - 1) * p + ((n : ℝ) * (k : ℝ) - n) * q := by
          rw [hd_def, plantedExpectedDeg_def]
        have hd_ne : d ≠ 0 := hd.ne'
        field_simp [hd_ne, hn_pos.ne', hk_pos.ne']; rw [hd_eq]; ring
      linarith [hq_expand, hstep1, hstep2, htarget]
    exact le_of_mul_le_mul_left hprod_le hdnk_pos
  · push Not at hregime
    refine le_trans ?_ (le_max_left 0 _)
    have hcoeff_nn : 0 ≤ ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ)) :=
      div_nonneg (sub_nonneg.mpr hregime.le) (by positivity)
    have hstep1 : ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ)) *
          (∑ A ∈ P.parts, (A.card : ℝ) ^ 2) ≤
        ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ)) *
          ((k : ℝ) * ∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2) :=
      mul_le_mul_of_nonneg_left hsq_le_k_sum_sq hcoeff_nn
    have hsimp_coeff :
        (p - q) * (∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2) +
          ((n : ℝ) * q - ((n : ℝ) - 1) * p) / ((n : ℝ) * (k : ℝ)) *
            ((k : ℝ) * ∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2) =
          (p / (n : ℝ)) * (∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2) := by
      field_simp [hn_pos.ne', hk_pos.ne']; ring
    have hstep2 : (p / (n : ℝ)) * (∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2) ≤
        p * (n : ℝ) * (k : ℝ) := by
      calc
        (p / (n : ℝ)) * (∑ A ∈ P.parts, ∑ c : Fin k, a A c ^ 2)
            ≤ (p / (n : ℝ)) * ((k : ℝ) * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_sq_le_kn2 (div_nonneg hp hn_pos.le)
        _ = p * (n : ℝ) * (k : ℝ) := by field_simp [hn_pos.ne']
    have hprod_nonpos : d * (n : ℝ) * (k : ℝ) *
        partitionModularity (plantedExpectedWeight n k p q) P ≤ d * (n : ℝ) * (k : ℝ) * 0 := by
      linarith [hq_expand, hstep1, hsimp_coeff, hstep2]
    exact le_of_mul_le_mul_left hprod_nonpos hdnk_pos

end Modularity

/-! ### 2. Denominator Comparison Inequalities -/

section DenominatorComparison

/-- For `n ≥ 1`, `k ≥ 2`, and `p, q ≥ 0`, the alternative denominator
`D₁ = (n - 1)p + (nk - k)q` satisfies `D₁ ≤ 2 d`, since
`2 d - D₁ = (n - 1)p + (n(k - 2) + k)q ≥ 0`. -/
theorem plantedSectionOneDenom_le_two_mul_plantedExpectedDeg {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    plantedSectionOneDenom n k p q ≤ 2 * plantedExpectedDeg n k p q := by
  rw [plantedSectionOneDenom_def, plantedExpectedDeg_def]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hid : 2 * (((n : ℝ) - 1) * p + ((n * k : ℝ) - n) * q) -
      (((n : ℝ) - 1) * p + ((n * k : ℝ) - k) * q) =
      ((n : ℝ) - 1) * p + ((n : ℝ) * ((k : ℝ) - 2) + k) * q := by
    ring
  have hp_term : 0 ≤ ((n : ℝ) - 1) * p := mul_nonneg (by linarith) hp
  have hq_term : 0 ≤ ((n : ℝ) * ((k : ℝ) - 2) + k) * q :=
    mul_nonneg (by nlinarith) hq
  linarith

/-- When `n, k ≥ 2` and `p, q ≥ 0`, positivity of the denominator
`plantedSectionOneDenom n k p q > 0` implies positivity of the true degree
`plantedExpectedDeg n k p q > 0`. -/
theorem plantedExpectedDeg_pos_of_sectionOneDenom_pos {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 < plantedSectionOneDenom n k p q) :
    0 < plantedExpectedDeg n k p q := by
  rw [plantedSectionOneDenom_def] at hD; rw [plantedExpectedDeg_def]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnkk_nn : 0 ≤ (n : ℝ) * (k : ℝ) - k := by nlinarith
  have hnkn_pos : (2 : ℝ) ≤ (n : ℝ) * (k : ℝ) - n := by nlinarith
  by_cases hp0 : p = 0
  · subst hp0
    have hq_pos : 0 < q := by nlinarith
    nlinarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    nlinarith

/-- Pointwise upper bound on `q*(H(n, k, p, q))` with denominator `D₁ = (n - 1)p + (nk - k)q`:
because `k * d - (k - 1) * D₁ = (n - 1)p + k(k - 1)q ≥ 0`,
`q*(H(n, k, p, q)) ≤ max(p, |(n - 1)p - nq|) / D₁` holds for all `n, k ≥ 2` and `p, q ≥ 0` with
`D₁ > 0`. -/
theorem modularity_plantedExpectedWeight_le_sectionOne {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 < plantedSectionOneDenom n k p q) :
    modularity (plantedExpectedWeight n k p q) ≤
      max p |((n : ℝ) - 1) * p - (n : ℝ) * q| / plantedSectionOneDenom n k p q := by
  have hd : 0 < plantedExpectedDeg n k p q :=
    plantedExpectedDeg_pos_of_sectionOneDenom_pos hn hk hp hq hD
  rw [modularity_plantedExpectedWeight_eq (by omega) (by omega) hp hq hd]
  refine max_le (div_nonneg (le_max_of_le_left hp) hD.le) ?_
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnum_id : ((n : ℝ) - 1) * p / plantedExpectedDeg n k p q - 1 / (k : ℝ) =
      ((k : ℝ) - 1) * (((n : ℝ) - 1) * p - (n : ℝ) * q) /
        ((k : ℝ) * plantedExpectedDeg n k p q) := by
    have hd_ne : plantedExpectedDeg n k p q ≠ 0 := hd.ne'
    field_simp [hd_ne, hk_pos.ne']; rw [plantedExpectedDeg_def]; ring
  rw [hnum_id]
  by_cases hdiff : ((n : ℝ) - 1) * p - (n : ℝ) * q ≤ 0
  · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
      (div_nonneg (le_max_of_le_left hp) hD.le)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hdiff
  · push Not at hdiff
    have hkd_ge : ((k : ℝ) - 1) * plantedSectionOneDenom n k p q ≤
        (k : ℝ) * plantedExpectedDeg n k p q := by
      rw [plantedSectionOneDenom_def, plantedExpectedDeg_def]
      have hrem : (k : ℝ) * (((n : ℝ) - 1) * p + ((n : ℝ) * (k : ℝ) - n) * q) -
          ((k : ℝ) - 1) * (((n : ℝ) - 1) * p + ((n : ℝ) * (k : ℝ) - k) * q) =
          ((n : ℝ) - 1) * p + (k : ℝ) * ((k : ℝ) - 1) * q := by ring
      have hnp_nn : 0 ≤ ((n : ℝ) - 1) * p := mul_nonneg (by linarith) hp
      have hkq_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * q :=
        mul_nonneg (mul_nonneg hk_pos.le (by linarith)) hq
      linarith
    have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
    calc
      ((k : ℝ) - 1) * (((n : ℝ) - 1) * p - (n : ℝ) * q) /
          ((k : ℝ) * plantedExpectedDeg n k p q)
          ≤ ((k : ℝ) - 1) * (((n : ℝ) - 1) * p - (n : ℝ) * q) /
              (((k : ℝ) - 1) * plantedSectionOneDenom n k p q) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hk1_pos hD) hkd_ge
      _ = (((n : ℝ) - 1) * p - (n : ℝ) * q) / plantedSectionOneDenom n k p q :=
            mul_div_mul_left _ _ hk1_pos.ne'
      _ ≤ max p |((n : ℝ) - 1) * p - (n : ℝ) * q| / plantedSectionOneDenom n k p q := by
            refine div_le_div_of_nonneg_right ?_ hD.le
            exact (le_abs_self _).trans (le_max_right _ _)

/-- Pointwise lower bound on `q*(H(n, k, p, q))` with denominator `D₁ = (n - 1)p + (nk - k)q`:
for all `n, k ≥ 2`, `p ∈ [0, 1]`, and `q ≥ 0` with `D₁ > 0`,
`(n - 1)p / D₁ - 1 / k - 2 / D₁ ≤ q*(H(n, k, p, q))`. -/
theorem sectionOne_sub_le_modularity_plantedExpectedWeight {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q)
    (hD : 0 < plantedSectionOneDenom n k p q) :
    ((n : ℝ) - 1) * p / plantedSectionOneDenom n k p q - 1 / (k : ℝ) -
        2 / plantedSectionOneDenom n k p q ≤
      modularity (plantedExpectedWeight n k p q) := by
  have hd : 0 < plantedExpectedDeg n k p q :=
    plantedExpectedDeg_pos_of_sectionOneDenom_pos hn hk hp hq hD
  refine le_trans ?_ (modularity_plantedExpectedWeight_bounds_of_deg_pos
    (by omega) (by omega) hp hq hd).1
  suffices hdiff : ((n : ℝ) - 1) * p / plantedSectionOneDenom n k p q -
      ((n : ℝ) - 1) * p / plantedExpectedDeg n k p q ≤ 2 / plantedSectionOneDenom n k p q by
    linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpoly : ((n : ℝ) - 1) * p *
      (plantedExpectedDeg n k p q - plantedSectionOneDenom n k p q) ≤
      2 * plantedExpectedDeg n k p q := by
    have hsub : plantedExpectedDeg n k p q - plantedSectionOneDenom n k p q =
        q * ((k : ℝ) - n) := by
      rw [plantedExpectedDeg_def, plantedSectionOneDenom_def]; ring
    rw [hsub, plantedExpectedDeg_def]
    have hnp_le : ((n : ℝ) - 1) * p ≤ n := by nlinarith
    have h1 : ((n : ℝ) - 1) * p * (q * ((k : ℝ) - n)) ≤
        ((n : ℝ) - 1) * p * (q * k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hq) (by nlinarith)
    have h2 : ((n : ℝ) - 1) * p * (q * k) ≤ (n : ℝ) * (q * k) :=
      mul_le_mul_of_nonneg_right hnp_le (by positivity)
    have h3 : (n : ℝ) * (q * k) ≤
        2 * (((n : ℝ) - 1) * p + ((n : ℝ) * (k : ℝ) - n) * q) := by
      have : (n : ℝ) * (k : ℝ) ≤ 2 * ((n : ℝ) * (k : ℝ) - n) := by nlinarith
      nlinarith
    linarith
  have hdiv : (((n : ℝ) - 1) * p *
      (plantedExpectedDeg n k p q - plantedSectionOneDenom n k p q)) /
        (plantedExpectedDeg n k p q * plantedSectionOneDenom n k p q) ≤
      (2 * plantedExpectedDeg n k p q) /
        (plantedExpectedDeg n k p q * plantedSectionOneDenom n k p q) :=
    div_le_div_of_nonneg_right hpoly (mul_pos hd hD).le
  have hlhs : ((n : ℝ) - 1) * p / plantedSectionOneDenom n k p q -
      ((n : ℝ) - 1) * p / plantedExpectedDeg n k p q =
      (((n : ℝ) - 1) * p *
        (plantedExpectedDeg n k p q - plantedSectionOneDenom n k p q)) /
        (plantedExpectedDeg n k p q * plantedSectionOneDenom n k p q) := by
    field_simp [hd.ne', hD.ne']
  have hrhs : (2 * plantedExpectedDeg n k p q) /
      (plantedExpectedDeg n k p q * plantedSectionOneDenom n k p q) =
      2 / plantedSectionOneDenom n k p q := by
    field_simp [hd.ne', hD.ne']
  linarith

/-- Quantitative approximation bridge between `q*(H(n, k, p, q))` and
`((n - 1)p - nq) / D₁`: whenever `k ≥ 2`, `p ∈ [0, 1]`, `q ≥ 0`, and `(n - 2)p > nq`
(forcing `n ≥ 3` and `D₁ > 0`),
`|q*(H(n, k, p, q)) - ((n - 1)p - nq) / D₁| ≤ 5 / k + 2 / D₁`. -/
theorem abs_modularity_plantedExpectedWeight_sub_sectionOne_le {n k : ℕ} (hk : 2 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q)
    (hgap : (n : ℝ) * q < ((n : ℝ) - 2) * p) :
    |modularity (plantedExpectedWeight n k p q) -
        (((n : ℝ) - 1) * p - (n : ℝ) * q) / plantedSectionOneDenom n k p q| ≤
      5 / (k : ℝ) + 2 / plantedSectionOneDenom n k p q := by
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpeq : p = 0 := le_antisymm (not_lt.mp hp0) hp
    subst hpeq
    have : 0 ≤ (n : ℝ) * q := by positivity
    linarith
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    have : ((n : ℝ) - 2) * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hp
    have : 0 ≤ (n : ℝ) * q := by positivity
    linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hD : 0 < plantedSectionOneDenom n k p q := by
    rw [plantedSectionOneDenom_def]
    have hnp_pos : 0 < ((n : ℝ) - 1) * p := mul_pos (by linarith) hp_pos
    have hnkk_nn : 0 ≤ ((n : ℝ) * (k : ℝ) - k) * q := mul_nonneg (by nlinarith) hq
    linarith
  have hupper := modularity_plantedExpectedWeight_le_sectionOne (by omega) hk hp hq hD
  have hmax_eq : max p |((n : ℝ) - 1) * p - (n : ℝ) * q| = ((n : ℝ) - 1) * p - (n : ℝ) * q := by
    have hgt : p < ((n : ℝ) - 1) * p - (n : ℝ) * q := by linarith
    rw [abs_of_pos (hp_pos.trans hgt), max_eq_right hgt.le]
  rw [hmax_eq] at hupper
  have hlower := sectionOne_sub_le_modularity_plantedExpectedWeight (by omega) hk hp hp1 hq hD
  have hsplit : (((n : ℝ) - 1) * p - (n : ℝ) * q) / plantedSectionOneDenom n k p q =
      ((n : ℝ) - 1) * p / plantedSectionOneDenom n k p q -
        (n : ℝ) * q / plantedSectionOneDenom n k p q := sub_div _ _ _
  have hnq_nn : 0 ≤ (n : ℝ) * q / plantedSectionOneDenom n k p q :=
    div_nonneg (by positivity) hD.le
  have h15 : 1 / (k : ℝ) ≤ 5 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) hk_pos.le
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith
  · linarith [hupper, (show (0 : ℝ) ≤ 5 / (k : ℝ) + 2 / plantedSectionOneDenom n k p q by
      positivity)]

end DenominatorComparison

end Papers.arxiv_2609_07896
