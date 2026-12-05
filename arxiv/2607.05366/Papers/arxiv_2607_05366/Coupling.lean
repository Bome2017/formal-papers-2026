module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05366.MainProfile

import Mathlib.Probability.Independence.InfinitePi

/-!
# Maximal-Overlap Tree Coupling: Section 4, Lemmas 4.1 and 4.2

This module formalizes the coupling construction and typical-depth transfer lemmas in the first
half of Section 4 ("A counterexample in the general case") of Emmanuel Kammerer
(`arXiv:2607.05366v1`), proved under standard Lean axioms:

1. **`{1, 3}`-valued weights and truncated weight profiles**: `IsOneOrThreeWeight` and
   `truncatedWeight f_inf n` agreeing with `f_inf` up to depth $2 \lfloor \log n \rfloor$ and equal
   to `1` above $2 \lfloor \log n \rfloor$.
2. **Lemma 4.1 (label `lemma coupling`)**: maximal-overlap interval coupling
   (`coupledTreeFirst`, `coupledTreeSecond`) on `(CanonicalTreeSample, canonicalTreeMeasure)` such
   that both marginals are genuine `IsDepthWeightedTreeProcess`es and every vertex of depth at most
   $2 \lfloor \log n \rfloor$ in $\mathcal{T}_m(f_\infty)$ has the exact same depth in
   $\mathcal{T}_m(f_n)$.
3. **Lemma 4.2 (label `lemme hauteur sommet typique`)**: under the coupling of Lemma 4.1, for
   every $\varepsilon > 0$, almost surely for all sufficiently large $n$ and all
   $m \in \llbracket \lfloor \log \log n \rfloor, n \rrbracket$, at least $(1 - \varepsilon) m$
   vertices of $\mathcal{T}_m(f_n)$ have depth in
   $[(1 - \varepsilon)\log m, (1 + \varepsilon)\log m]$.

## Main declarations

* `Papers.arxiv_2607_05366.IsOneOrThreeWeight`, `Papers.arxiv_2607_05366.truncatedWeight`.
* `Papers.arxiv_2607_05366.coupledTreeFirst`, `Papers.arxiv_2607_05366.coupledTreeSecond`,
  `Papers.arxiv_2607_05366.coupledTreeFirst_isDepthWeightedTreeProcess`,
  `Papers.arxiv_2607_05366.coupledTreeSecond_isDepthWeightedTreeProcess`.
* `Papers.arxiv_2607_05366.lemma_coupling`: Lemma 4.1.
* `Papers.arxiv_2607_05366.lemma_typical_depth_coupled`: Lemma 4.2.

## Source correspondence

* Section 4, Lemma 4.1 (`depth_weighted_trees.tex`, label `lemma coupling`, lines 979–1001).
* Section 4, Lemma 4.2 (`depth_weighted_trees.tex`, label `lemme hauteur sommet typique`,
  lines 1004–1016).
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### `{1, 3}`-valued weights and truncated weight functions -/

/-- Predicate asserting that a weight sequence `f : ℕ → ℝ` takes values exclusively in `{1, 3}`. -/
def IsOneOrThreeWeight (f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, f k = 1 ∨ f k = 3

theorem isOneOrThreeWeight_iff {f : ℕ → ℝ} :
    IsOneOrThreeWeight f ↔ ∀ k : ℕ, f k = 1 ∨ f k = 3 :=
  Iff.rfl

namespace IsOneOrThreeWeight

theorem one_le {f : ℕ → ℝ} (hf : IsOneOrThreeWeight f) (k : ℕ) : 1 ≤ f k := by
  rcases hf k with h | h <;> linarith

theorem le_three {f : ℕ → ℝ} (hf : IsOneOrThreeWeight f) (k : ℕ) : f k ≤ 3 := by
  rcases hf k with h | h <;> linarith

theorem pos {f : ℕ → ℝ} (hf : IsOneOrThreeWeight f) (k : ℕ) : 0 < f k :=
  zero_lt_one.trans_le (hf.one_le k)

theorem isBoundedWeight {f : ℕ → ℝ} (hf : IsOneOrThreeWeight f) :
    IsBoundedWeight f (1 / 3) := by
  refine isBoundedWeight_iff.mpr ⟨by norm_num, fun k ↦ ?_⟩
  exact ⟨(by norm_num : (1 / 3 : ℝ) ≤ 1).trans (hf.one_le k), by simpa using hf.le_three k⟩

end IsOneOrThreeWeight

/-- Truncated weight sequence $f_n$ from Section 4: agrees with $f_\infty$ on
$\{0, \ldots, 2 \lfloor \log n \rfloor\}$ and equals `1` above $2 \lfloor \log n \rfloor$. -/
noncomputable def truncatedWeight (f_inf : ℕ → ℝ) (n : ℕ) (k : ℕ) : ℝ :=
  if k ≤ 2 * ⌊Real.log (n : ℝ)⌋₊ then f_inf k else 1

theorem truncatedWeight_def (f_inf : ℕ → ℝ) (n k : ℕ) :
    truncatedWeight f_inf n k = if k ≤ 2 * ⌊Real.log (n : ℝ)⌋₊ then f_inf k else 1 := by
  rw [truncatedWeight]

theorem truncatedWeight_of_le (f_inf : ℕ → ℝ) {n k : ℕ} (hk : k ≤ 2 * ⌊Real.log (n : ℝ)⌋₊) :
    truncatedWeight f_inf n k = f_inf k := by
  simp only [truncatedWeight, hk, ↓reduceIte]

theorem truncatedWeight_of_gt (f_inf : ℕ → ℝ) {n k : ℕ} (hk : 2 * ⌊Real.log (n : ℝ)⌋₊ < k) :
    truncatedWeight f_inf n k = 1 := by
  have hnot : ¬(k ≤ 2 * ⌊Real.log (n : ℝ)⌋₊) := not_le.mpr hk
  simp only [truncatedWeight, hnot, ↓reduceIte]

theorem IsOneOrThreeWeight.truncatedWeight {f_inf : ℕ → ℝ} (hf : IsOneOrThreeWeight f_inf)
    (n : ℕ) : IsOneOrThreeWeight (truncatedWeight f_inf n) := fun k ↦ by
  by_cases hk : k ≤ 2 * ⌊Real.log (n : ℝ)⌋₊
  · rw [truncatedWeight_of_le f_inf hk]; exact hf k
  · rw [truncatedWeight_of_gt f_inf (lt_of_not_ge hk)]; exact Or.inl rfl

theorem truncatedWeight_le_of_one_le {f_inf : ℕ → ℝ} (hf : ∀ k, 1 ≤ f_inf k) (n k : ℕ) :
    truncatedWeight f_inf n k ≤ f_inf k := by
  by_cases hk : k ≤ 2 * ⌊Real.log (n : ℝ)⌋₊
  · rw [truncatedWeight_of_le f_inf hk]
  · rw [truncatedWeight_of_gt f_inf (lt_of_not_ge hk)]; exact hf k

/-! ### Maximal-overlap interval coupling on `CanonicalTreeSample` -/

section CouplingConstruction

private lemma setIntegral_comp_fintype_local {Ω α E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : Ω → α} (hX : Measurable X) {s : Set Ω} (g : α → E) :
    ∫ ω in s, g (X ω) ∂P = ∑ a : α, P.real (s ∩ X ⁻¹' {a}) • g a := by
  classical
  have hdecomp : ∀ ω : Ω, g (X ω) = ∑ a : α, (X ⁻¹' {a}).indicator (fun _ ↦ g a) ω := fun ω ↦ by
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro a _ hne; simp [Set.indicator, hne.symm]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp_rw [hdecomp]
  rw [integral_finsetSum _ fun a _ ↦
    (integrable_const (g a)).indicator (hX (measurableSet_singleton a))]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [setIntegral_indicator (hX (measurableSet_singleton a)), setIntegral_const]

private lemma isProb_unitIcc : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private noncomputable def probCumSum {m : ℕ} (π : Fin (m + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) ↦ w.val < k), π w

private lemma probCumSum_zero {m : ℕ} (π : Fin (m + 1) → ℝ) : probCumSum π 0 = 0 := by
  simp [probCumSum]

private lemma probCumSum_succ_sub {m : ℕ} (π : Fin (m + 1) → ℝ) (v : Fin (m + 1)) :
    probCumSum π (v.val + 1) - probCumSum π v.val = π v := by
  have hfilt : (Finset.univ.filter fun w : Fin (m + 1) ↦ w.val < v.val + 1) =
      insert v (Finset.univ.filter fun w : Fin (m + 1) ↦ w.val < v.val) := by
    ext w; simp [Fin.ext_iff, le_iff_eq_or_lt]
  rw [probCumSum, probCumSum, hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]

private lemma probCumSum_full {m : ℕ} {π : Fin (m + 1) → ℝ} (hsum : ∑ w, π w = 1) :
    probCumSum π (m + 1) = 1 := by
  have hfilt : (Finset.univ.filter fun w : Fin (m + 1) ↦ w.val < m + 1) = Finset.univ := by
    ext w; simp; omega
  rw [probCumSum, hfilt, hsum]

private lemma probCumSum_mono {m : ℕ} {π : Fin (m + 1) → ℝ} (hnn : ∀ w, 0 ≤ π w) :
    Monotone (probCumSum π) := fun _ _ hij ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      (Finset.mem_filter.mp hw).2.trans_le hij⟩)
    (fun w _ _ ↦ hnn w)

private lemma biUnion_Ico_probCumSum {m : ℕ} {π : Fin (m + 1) → ℝ} (hnn : ∀ w, 0 ≤ π w) :
    ∀ k : ℕ, (⋃ j < k, Set.Ico (probCumSum π j) (probCumSum π (j + 1))) =
      Set.Ico (probCumSum π 0) (probCumSum π k)
  | 0 => by simp
  | k + 1 => by
    have hmono := probCumSum_mono hnn
    rw [show (⋃ j < k + 1, Set.Ico (probCumSum π j) (probCumSum π (j + 1))) =
        (⋃ j < k, Set.Ico (probCumSum π j) (probCumSum π (j + 1))) ∪
          Set.Ico (probCumSum π k) (probCumSum π (k + 1)) by
      ext u; simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
      exact ⟨fun ⟨j, hj, hu⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
        (fun hlt ↦ Or.inl ⟨j, hlt, hu⟩) (fun heq ↦ Or.inr (heq ▸ hu)),
        fun h ↦ h.elim (fun ⟨j, hj, hu⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hu⟩)
          (fun hu ↦ ⟨k, Nat.lt_succ_self k, hu⟩)⟩,
      biUnion_Ico_probCumSum hnn k,
      Set.Ico_union_Ico_eq_Ico (hmono (Nat.zero_le k)) (hmono (Nat.le_succ k))]

private lemma iUnion_Ico_probCumSum {m : ℕ} {π : Fin (m + 1) → ℝ}
    (hnn : ∀ w, 0 ≤ π w) (hsum : ∑ w, π w = 1) :
    (⋃ w : Fin (m + 1), Set.Ico (probCumSum π w.val) (probCumSum π (w.val + 1))) =
      Set.Ico (0 : ℝ) 1 := by
  rw [← probCumSum_zero π, ← probCumSum_full hsum, ← biUnion_Ico_probCumSum hnn (m + 1)]
  ext u
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.val, w.isLt, hw⟩, fun ⟨k, hk, hu⟩ ↦ ⟨⟨k, hk⟩, hu⟩⟩

private noncomputable def pickProbAux {m : ℕ} (π : Fin (m + 1) → ℝ) (u : ℝ) : ℕ → Fin (m + 1)
  | 0 => 0
  | k + 1 => by
    classical
    exact if hk : k < m + 1 then
      if u ∈ Set.Ico (probCumSum π k) (probCumSum π (k + 1)) then ⟨k, hk⟩
      else pickProbAux π u k
    else pickProbAux π u k

private noncomputable def pickFromProb {m : ℕ} (π : Fin (m + 1) → ℝ) (u : ℝ) : Fin (m + 1) :=
  pickProbAux π u (m + 1)

private lemma measurable_pickProbAux {m : ℕ} (π : Fin (m + 1) → ℝ) (k : ℕ) :
    Measurable (fun u : ℝ ↦ pickProbAux π u k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    by_cases hk : k < m + 1
    · rw [show (fun u : ℝ ↦ pickProbAux π u (k + 1)) = fun u ↦ by
        classical
        exact if u ∈ Set.Ico (probCumSum π k) (probCumSum π (k + 1)) then ⟨k, hk⟩
          else pickProbAux π u k by ext u; simp [pickProbAux, hk]]
      classical
      exact Measurable.ite measurableSet_Ico measurable_const ih
    · rwa [show (fun u : ℝ ↦ pickProbAux π u (k + 1)) = fun u ↦ pickProbAux π u k by
        ext u; simp [pickProbAux, hk]]

private lemma measurable_pickFromProb {m : ℕ} (π : Fin (m + 1) → ℝ) :
    Measurable (pickFromProb π) :=
  measurable_pickProbAux π (m + 1)

private lemma pickFromProb_eq_of_mem_Ico {m : ℕ} {π : Fin (m + 1) → ℝ} (hnn : ∀ w, 0 ≤ π w)
    {v : Fin (m + 1)} {u : ℝ}
    (hu : u ∈ Set.Ico (probCumSum π v.val) (probCumSum π (v.val + 1))) :
    pickFromProb π u = v := by
  have hmono := probCumSum_mono hnn
  have haux : ∀ k ≤ m + 1, v.val < k → pickProbAux π u k = v := by
    intro k; induction k with
    | zero => intro _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk_le hlt; have hk : k < m + 1 := hk_le
      classical
      simp only [pickProbAux, hk, ↓reduceDIte]
      by_cases hkv : k = v.val
      · subst hkv; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hu hnot
      · have hnot : u ∉ Set.Ico (probCumSum π k) (probCumSum π (k + 1)) := fun ⟨hu1, hu2⟩ ↦ by
          rcases lt_or_gt_of_ne hkv with hlt_kv | hgt_kv
          · linarith [hu.1, hmono (Nat.succ_le_of_lt hlt_kv)]
          · linarith [hu.2, hmono (Nat.succ_le_of_lt hgt_kv)]
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
        exact ih (Nat.le_of_succ_le hk_le) (by omega)
  exact haux (m + 1) le_rfl v.isLt

private lemma pickFromProb_mem_Ico_iff {m : ℕ} {π : Fin (m + 1) → ℝ}
    (hnn : ∀ w, 0 ≤ π w) (hsum : ∑ w, π w = 1) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (w : Fin (m + 1)) :
    pickFromProb π u = w ↔ u ∈ Set.Ico (probCumSum π w.val) (probCumSum π (w.val + 1)) := by
  refine ⟨fun heq ↦ ?_, pickFromProb_eq_of_mem_Ico hnn⟩
  have hu' := hu
  rw [← iUnion_Ico_probCumSum hnn hsum, Set.mem_iUnion] at hu'
  obtain ⟨z, hz⟩ := hu'
  obtain rfl : z = w := (pickFromProb_eq_of_mem_Ico hnn hz).symm.trans heq
  exact hz

private lemma volume_Ico_pickFromProb_rescale {m : ℕ} {π : Fin (m + 1) → ℝ}
    (hnn : ∀ w, 0 ≤ π w) (hsum : ∑ w, π w = 1) {a b : ℝ} (hab : a ≤ b) (w : Fin (m + 1)) :
    volume {u : ℝ | u ∈ Set.Ico a b ∧ pickFromProb π ((u - a) / (b - a)) = w} =
      ENNReal.ofReal ((b - a) * π w) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    let c₀ := probCumSum π w.val
    let c₁ := probCumSum π (w.val + 1)
    have hc0 : 0 ≤ c₀ := by
      rw [← probCumSum_zero π]; exact probCumSum_mono hnn (Nat.zero_le _)
    have hc1 : c₁ ≤ 1 := by
      rw [← probCumSum_full hsum]; exact probCumSum_mono hnn (Nat.succ_le_of_lt w.isLt)
    have hset : {u : ℝ | u ∈ Set.Ico a b ∧ pickFromProb π ((u - a) / (b - a)) = w} =
        Set.Ico (a + (b - a) * c₀) (a + (b - a) * c₁) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_Ico]
      refine ⟨fun ⟨⟨hua, hub⟩, hp⟩ ↦ ?_, fun ⟨hu0, hu1⟩ ↦ ?_⟩
      · have hmem01 : (u - a) / (b - a) ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hua) hpos.le, (div_lt_one hpos).mpr (by linarith)⟩
        obtain ⟨h1, h2⟩ := (pickFromProb_mem_Ico_iff hnn hsum hmem01 w).mp hp
        exact ⟨by rw [le_div_iff₀ hpos] at h1; linarith,
          by rw [div_lt_iff₀ hpos] at h2; linarith⟩
      · have hua : a ≤ u := by
          have := mul_nonneg hpos.le hc0; linarith
        have hub : u < b := by
          have := mul_le_mul_of_nonneg_left hc1 hpos.le; linarith
        have hmem01 : (u - a) / (b - a) ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hua) hpos.le, (div_lt_one hpos).mpr (by linarith)⟩
        refine ⟨⟨hua, hub⟩, (pickFromProb_mem_Ico_iff hnn hsum hmem01 w).mpr ?_⟩
        exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_lt_iff₀ hpos).mpr (by linarith)⟩
    rw [hset, Real.volume_Ico]
    congr 1
    calc a + (b - a) * c₁ - (a + (b - a) * c₀)
        = (b - a) * (c₁ - c₀) := by ring
      _ = (b - a) * π w := by dsimp only [c₀, c₁]; rw [probCumSum_succ_sub]

private noncomputable def treeWeightProb (f : ℕ → ℝ) {m : ℕ} (t : RecursiveTree m)
    (v : Fin (m + 1)) : ℝ :=
  f (t.depth v) / t.totalWeight f

private lemma treeWeightProb_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) {m : ℕ}
    (t : RecursiveTree m) (v : Fin (m + 1)) : 0 ≤ treeWeightProb f t v :=
  div_nonneg (hf (t.depth v)).le (t.totalWeight_pos hf).le

private lemma sum_treeWeightProb {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) {m : ℕ} (t : RecursiveTree m) :
    ∑ v : Fin (m + 1), treeWeightProb f t v = 1 := by
  simp only [treeWeightProb, ← Finset.sum_div, ← RecursiveTree.totalWeight_def,
    div_self (t.totalWeight_pos hf).ne']

private noncomputable def coupledStepFirst {m : ℕ} (π₁ : Fin (m + 1) → ℝ) (u : ℝ) : Fin (m + 1) :=
  by
    classical
    exact if u ∈ Set.Ico (0 : ℝ) 1 then pickFromProb π₁ u else 0

private noncomputable def coupledStepSecond {m : ℕ} (π₁ π₂ : Fin (m + 1) → ℝ) (u : ℝ) :
    Fin (m + 1) := by
  classical
  let q : Fin (m + 1) → ℝ := fun v ↦ min (π₁ v) (π₂ v)
  let R : ℝ := 1 - ∑ v : Fin (m + 1), q v
  exact if u ∈ Set.Ico (0 : ℝ) 1 then
    if 0 < R then
      let v := pickFromProb π₁ u
      let a := probCumSum π₁ v.val + q v
      let b := probCumSum π₁ (v.val + 1)
      if u < a then v
      else pickFromProb (fun w ↦ (π₂ w - q w) / R) ((u - a) / (b - a))
    else pickFromProb π₁ u
  else 0

private lemma measurable_coupledStepFirst {m : ℕ} (π₁ : Fin (m + 1) → ℝ) :
    Measurable (coupledStepFirst π₁) := by
  classical
  have heq : coupledStepFirst π₁ = fun u : ℝ ↦
      if u ∈ Set.Ico (0 : ℝ) 1 then pickFromProb π₁ u else 0 :=
    funext fun _ ↦ rfl
  rw [heq]
  exact Measurable.ite measurableSet_Ico (measurable_pickFromProb π₁) measurable_const

private lemma measurable_coupledStepSecond {m : ℕ} (π₁ π₂ : Fin (m + 1) → ℝ) :
    Measurable (coupledStepSecond π₁ π₂) := by
  classical
  let q : Fin (m + 1) → ℝ := fun v ↦ min (π₁ v) (π₂ v)
  let R : ℝ := 1 - ∑ v : Fin (m + 1), q v
  by_cases hR : 0 < R
  · have hbranch : ∀ v : Fin (m + 1), Measurable (fun u : ℝ ↦
        if u < probCumSum π₁ v.val + q v then v
        else pickFromProb (fun w ↦ (π₂ w - q w) / R)
          ((u - (probCumSum π₁ v.val + q v)) /
            (probCumSum π₁ (v.val + 1) - (probCumSum π₁ v.val + q v)))) := fun v ↦
      Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        ((measurable_pickFromProb _).comp
          ((measurable_id.sub measurable_const).div_const _))
    have dinner : Measurable (fun u : ℝ ↦
        let v := pickFromProb π₁ u
        let a := probCumSum π₁ v.val + q v
        let b := probCumSum π₁ (v.val + 1)
        if u < a then v
        else pickFromProb (fun w ↦ (π₂ w - q w) / R) ((u - a) / (b - a))) := by
      intro s _
      have hpre : (fun u : ℝ ↦
          let v := pickFromProb π₁ u
          let a := probCumSum π₁ v.val + q v
          let b := probCumSum π₁ (v.val + 1)
          if u < a then v
          else pickFromProb (fun w ↦ (π₂ w - q w) / R) ((u - a) / (b - a))) ⁻¹' s =
          ⋃ v : Fin (m + 1), (pickFromProb π₁ ⁻¹' {v} ∩
            (fun u : ℝ ↦
              if u < probCumSum π₁ v.val + q v then v
              else pickFromProb (fun w ↦ (π₂ w - q w) / R)
                ((u - (probCumSum π₁ v.val + q v)) /
                  (probCumSum π₁ (v.val + 1) - (probCumSum π₁ v.val + q v)))) ⁻¹' s) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨pickFromProb π₁ u, rfl, h⟩, fun ⟨v, hv, hs⟩ ↦ hv.symm ▸ hs⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun v ↦
        (measurable_pickFromProb π₁ (measurableSet_singleton v)).inter (hbranch v trivial)
    have heq : coupledStepSecond π₁ π₂ = fun u : ℝ ↦
        if u ∈ Set.Ico (0 : ℝ) 1 then
          let v := pickFromProb π₁ u
          let a := probCumSum π₁ v.val + q v
          let b := probCumSum π₁ (v.val + 1)
          if u < a then v
          else pickFromProb (fun w ↦ (π₂ w - q w) / R) ((u - a) / (b - a))
        else 0 := by
      ext u; simp only [coupledStepSecond, q, R, hR, ↓reduceIte]
    rw [heq]
    exact Measurable.ite measurableSet_Ico dinner measurable_const
  · have heq : coupledStepSecond π₁ π₂ = fun u : ℝ ↦
        if u ∈ Set.Ico (0 : ℝ) 1 then pickFromProb π₁ u else 0 := by
      ext u; simp only [coupledStepSecond, q, R, hR, ↓reduceIte]
    rw [heq]
    exact Measurable.ite measurableSet_Ico (measurable_pickFromProb π₁) measurable_const

private lemma coupledStepSecond_eq_of_le {m : ℕ} {π₁ π₂ : Fin (m + 1) → ℝ}
    (hnn₁ : ∀ w, 0 ≤ π₁ w) (hsum₁ : ∑ w, π₁ w = 1) {u : ℝ}
    (hle : π₁ (coupledStepFirst π₁ u) ≤ π₂ (coupledStepFirst π₁ u)) :
    coupledStepSecond π₁ π₂ u = coupledStepFirst π₁ u := by
  classical
  by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
  · have hcf : coupledStepFirst π₁ u = pickFromProb π₁ u := by
      simp only [coupledStepFirst, hu, ↓reduceIte]
    rw [hcf] at hle ⊢
    have hv_mem : u ∈ Set.Ico (probCumSum π₁ (pickFromProb π₁ u).val)
        (probCumSum π₁ ((pickFromProb π₁ u).val + 1)) :=
      (pickFromProb_mem_Ico_iff hnn₁ hsum₁ hu (pickFromProb π₁ u)).mp rfl
    have hmin_eq : min (π₁ (pickFromProb π₁ u)) (π₂ (pickFromProb π₁ u)) =
        π₁ (pickFromProb π₁ u) := min_eq_left hle
    have hu_lt_a : u < probCumSum π₁ (pickFromProb π₁ u).val +
        min (π₁ (pickFromProb π₁ u)) (π₂ (pickFromProb π₁ u)) := by
      rw [hmin_eq, ← probCumSum_succ_sub π₁ (pickFromProb π₁ u)]
      linarith [hv_mem.2]
    simp only [coupledStepSecond, hu, ↓reduceIte]
    by_cases hR : 0 < 1 - ∑ v : Fin (m + 1), min (π₁ v) (π₂ v)
    · simp only [hR, ↓reduceIte]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hu_lt_a hnot
    · simp only [hR, ↓reduceIte]
  · simp only [coupledStepFirst, coupledStepSecond, hu, ↓reduceIte]

private lemma unitIcc_real_eq_volume_Ico_inter {S : Set ℝ} (hmS : MeasurableSet S) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real S =
      (volume (S ∩ Set.Ico (0 : ℝ) 1)).toReal := by
  have hvol_eq : volume (S ∩ Set.Icc (0 : ℝ) 1) = volume (S ∩ Set.Ico (0 : ℝ) 1) := by
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right S Set.Ico_subset_Icc_self))
    have hsub : S ∩ Set.Icc (0 : ℝ) 1 ⊆ (S ∩ Set.Ico (0 : ℝ) 1) ∪ {(1 : ℝ)} :=
      fun u ⟨huS, hu0, hu1⟩ ↦ by
        rcases eq_or_lt_of_le hu1 with rfl | hlt
        · exact Or.inr (Set.mem_singleton 1)
        · exact Or.inl ⟨huS, hu0, hlt⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp))
  rw [measureReal_def, Measure.restrict_apply hmS, hvol_eq]

private lemma unitIcc_real_coupledStepFirst {m : ℕ} {π₁ : Fin (m + 1) → ℝ}
    (hnn₁ : ∀ w, 0 ≤ π₁ w) (hsum₁ : ∑ w, π₁ w = 1) (w : Fin (m + 1)) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real {u : ℝ | coupledStepFirst π₁ u = w} = π₁ w := by
  have hmS : MeasurableSet {u : ℝ | coupledStepFirst π₁ u = w} :=
    measurable_coupledStepFirst π₁ (measurableSet_singleton w)
  rw [unitIcc_real_eq_volume_Ico_inter hmS]
  have hset : {u : ℝ | coupledStepFirst π₁ u = w} ∩ Set.Ico (0 : ℝ) 1 =
      {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ pickFromProb π₁ ((u - 0) / (1 - 0)) = w} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sub_zero, div_one]
    refine ⟨fun ⟨hc, hu⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, hp⟩ ↦ ⟨?_, hu⟩⟩
    · simpa only [coupledStepFirst, hu, ↓reduceIte] using hc
    · simp only [coupledStepFirst, hu, ↓reduceIte, hp]
  rw [hset, volume_Ico_pickFromProb_rescale hnn₁ hsum₁ zero_le_one w, sub_zero, one_mul,
    ENNReal.toReal_ofReal (hnn₁ w)]

private lemma unitIcc_real_coupledStepSecond {m : ℕ} {π₁ π₂ : Fin (m + 1) → ℝ}
    (hnn₁ : ∀ w, 0 ≤ π₁ w) (hsum₁ : ∑ w, π₁ w = 1)
    (hnn₂ : ∀ w, 0 ≤ π₂ w) (hsum₂ : ∑ w, π₂ w = 1) (w : Fin (m + 1)) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real {u : ℝ | coupledStepSecond π₁ π₂ u = w} =
      π₂ w := by
  classical
  let q : Fin (m + 1) → ℝ := fun v ↦ min (π₁ v) (π₂ v)
  let R : ℝ := 1 - ∑ v : Fin (m + 1), q v
  have hq_nn : ∀ v, 0 ≤ q v := fun v ↦ le_min (hnn₁ v) (hnn₂ v)
  have hq_le1 : ∀ v, q v ≤ π₁ v := fun v ↦ min_le_left _ _
  have hq_le2 : ∀ v, q v ≤ π₂ v := fun v ↦ min_le_right _ _
  have hR_nn : 0 ≤ R := by
    have hle : ∑ v, q v ≤ ∑ v, π₁ v := Finset.sum_le_sum fun v _ ↦ hq_le1 v
    dsimp only [R]; linarith
  have hmS : MeasurableSet {u : ℝ | coupledStepSecond π₁ π₂ u = w} :=
    measurable_coupledStepSecond π₁ π₂ (measurableSet_singleton w)
  by_cases hR : 0 < R
  · rw [unitIcc_real_eq_volume_Ico_inter hmS]
    let π_rem : Fin (m + 1) → ℝ := fun z ↦ (π₂ z - q z) / R
    have hrem_nn : ∀ z, 0 ≤ π_rem z := fun z ↦ div_nonneg (sub_nonneg.mpr (hq_le2 z)) hR.le
    have hrem_sum : ∑ z, π_rem z = 1 := by
      simp only [π_rem, ← Finset.sum_div, Finset.sum_sub_distrib, hsum₂]
      exact div_self hR.ne'
    let I_v : Fin (m + 1) → Set ℝ := fun v ↦
      Set.Ico (probCumSum π₁ v.val) (probCumSum π₁ (v.val + 1))
    have hdisj_I : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (m + 1))))
        (fun v ↦ {u : ℝ | coupledStepSecond π₁ π₂ u = w} ∩ I_v v) :=
      fun v₁ _ v₂ _ hne ↦ Set.disjoint_left.mpr fun u h1 h2 ↦ by
        have hm1 := pickFromProb_eq_of_mem_Ico hnn₁ h1.2
        have hm2 := pickFromProb_eq_of_mem_Ico hnn₁ h2.2
        exact hne (hm1.symm.trans hm2)
    have hcov : {u : ℝ | coupledStepSecond π₁ π₂ u = w} ∩ Set.Ico (0 : ℝ) 1 =
        ⋃ v ∈ (Finset.univ : Finset (Fin (m + 1))),
          ({u : ℝ | coupledStepSecond π₁ π₂ u = w} ∩ I_v v) := by
      rw [← iUnion_Ico_probCumSum hnn₁ hsum₁]
      ext u
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_univ, exists_true_left, I_v]
      exact ⟨fun ⟨h1, v, h2⟩ ↦ ⟨v, h1, h2⟩, fun ⟨v, h1, h2⟩ ↦ ⟨h1, v, h2⟩⟩
    have hmeas_piece : ∀ v : Fin (m + 1),
        MeasurableSet ({u : ℝ | coupledStepSecond π₁ π₂ u = w} ∩ I_v v) :=
      fun _ ↦ hmS.inter measurableSet_Ico
    have hvol_piece : ∀ v : Fin (m + 1),
        volume ({u : ℝ | coupledStepSecond π₁ π₂ u = w} ∩ I_v v) =
          ENNReal.ofReal ((if v = w then q w else 0) + (π₁ v - q v) * π_rem w) := fun v ↦ by
      let c₀ := probCumSum π₁ v.val
      let a := c₀ + q v
      let b := probCumSum π₁ (v.val + 1)
      have hc0_le_a : c₀ ≤ a := le_add_of_nonneg_right (hq_nn v)
      have hb_sub_a : b - a = π₁ v - q v := by
        dsimp only [a, b, c₀]; linarith [probCumSum_succ_sub π₁ v]
      have ha_le_b : a ≤ b := by linarith [hq_le1 v, hb_sub_a]
      have hIv_union : I_v v = Set.Ico c₀ a ∪ Set.Ico a b :=
        (Set.Ico_union_Ico_eq_Ico hc0_le_a ha_le_b).symm
      have hIv_sub01 : I_v v ⊆ Set.Ico (0 : ℝ) 1 := by
        rw [← iUnion_Ico_probCumSum hnn₁ hsum₁]
        exact Set.subset_iUnion I_v v
      let A_keep := {u : ℝ | coupledStepSecond π₁ π₂ u = w} ∩ Set.Ico c₀ a
      let A_rem := {u : ℝ | coupledStepSecond π₁ π₂ u = w} ∩ Set.Ico a b
      have hsplit_v : {u : ℝ | coupledStepSecond π₁ π₂ u = w} ∩ I_v v = A_keep ∪ A_rem := by
        rw [hIv_union, Set.inter_union_distrib_left]
      have hdisj_kr : Disjoint A_keep A_rem :=
        Set.disjoint_left.mpr fun u h1 h2 ↦ (not_le.mpr h1.2.2) h2.2.1
      have hkeep_eq : A_keep = if v = w then Set.Ico c₀ a else ∅ := by
        ext u
        simp only [A_keep, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hcs, hu_ca⟩ ↦ ?_, fun h ↦ ?_⟩
        · have hu_Iv : u ∈ I_v v := hIv_union ▸ Or.inl hu_ca
          have hu01 : u ∈ Set.Ico (0 : ℝ) 1 := hIv_sub01 hu_Iv
          have hp : pickFromProb π₁ u = v := pickFromProb_eq_of_mem_Ico hnn₁ hu_Iv
          have hlt_a : u < probCumSum π₁ v.val + q v := hu_ca.2
          have hval : coupledStepSecond π₁ π₂ u = v := by
            simp only [coupledStepSecond, q, R, hu01, hR, ↓reduceIte, hp]
            exact ite_eq_left_iff.mpr fun hnot ↦ absurd hlt_a hnot
          have hvw : v = w := hval.symm.trans hcs
          simp only [hvw, ↓reduceIte]; exact hu_ca
        · by_cases hvw : v = w
          · simp only [hvw, ↓reduceIte] at h
            have hu_Iv : u ∈ I_v v := hIv_union ▸ Or.inl h
            have hu01 : u ∈ Set.Ico (0 : ℝ) 1 := hIv_sub01 hu_Iv
            have hp : pickFromProb π₁ u = v := pickFromProb_eq_of_mem_Ico hnn₁ hu_Iv
            have hlt_a : u < probCumSum π₁ v.val + q v := h.2
            refine ⟨?_, h⟩
            simp only [coupledStepSecond, q, R, hu01, hR, ↓reduceIte, hp]
            rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt_a hnot, hvw]
          · simp only [hvw, ↓reduceIte, Set.mem_empty_iff_false] at h
      have hrem_eq : A_rem =
          {u : ℝ | u ∈ Set.Ico a b ∧ pickFromProb π_rem ((u - a) / (b - a)) = w} := by
        ext u
        simp only [A_rem, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hcs, hu_ab⟩ ↦ ⟨hu_ab, ?_⟩, fun ⟨hu_ab, hp_rem⟩ ↦ ⟨?_, hu_ab⟩⟩
        · have hu_Iv : u ∈ I_v v := hIv_union ▸ Or.inr hu_ab
          have hu01 : u ∈ Set.Ico (0 : ℝ) 1 := hIv_sub01 hu_Iv
          have hp : pickFromProb π₁ u = v := pickFromProb_eq_of_mem_Ico hnn₁ hu_Iv
          have hnot_lt : ¬(u < probCumSum π₁ v.val + q v) := not_lt.mpr hu_ab.1
          have hval : coupledStepSecond π₁ π₂ u = pickFromProb π_rem ((u - a) / (b - a)) := by
            simp only [coupledStepSecond, q, R, hu01, hR, ↓reduceIte, hp]
            exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnot_lt
          exact hval.symm.trans hcs
        · have hu_Iv : u ∈ I_v v := hIv_union ▸ Or.inr hu_ab
          have hu01 : u ∈ Set.Ico (0 : ℝ) 1 := hIv_sub01 hu_Iv
          have hp : pickFromProb π₁ u = v := pickFromProb_eq_of_mem_Ico hnn₁ hu_Iv
          have hnot_lt : ¬(u < probCumSum π₁ v.val + q v) := not_lt.mpr hu_ab.1
          simp only [coupledStepSecond, q, R, hu01, hR, ↓reduceIte, hp]
          rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnot_lt]
          exact hp_rem
      have hvol_keep : volume A_keep = ENNReal.ofReal (if v = w then q w else 0) := by
        rw [hkeep_eq]
        split_ifs with hvw
        · subst hvw
          rw [Real.volume_Ico]
          congr 1; dsimp only [a, c₀]; ring
        · simp
      have hvol_rem : volume A_rem = ENNReal.ofReal ((π₁ v - q v) * π_rem w) := by
        rw [hrem_eq, volume_Ico_pickFromProb_rescale hrem_nn hrem_sum ha_le_b w, hb_sub_a]
      rw [hsplit_v, measure_union hdisj_kr (hmS.inter measurableSet_Ico), hvol_keep, hvol_rem,
        ← ENNReal.ofReal_add (by split_ifs <;> [exact hq_nn w; exact le_rfl])
          (mul_nonneg (sub_nonneg.mpr (hq_le1 v)) (hrem_nn w))]
    rw [hcov, measure_biUnion_finset hdisj_I fun v _ ↦ hmeas_piece v]
    have hsum_enn : (∑ v : Fin (m + 1),
          ENNReal.ofReal ((if v = w then q w else 0) + (π₁ v - q v) * π_rem w)) =
        ENNReal.ofReal (π₂ w) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ add_nonneg
        (by split_ifs <;> [exact hq_nn w; exact le_rfl])
        (mul_nonneg (sub_nonneg.mpr (hq_le1 v)) (hrem_nn w))]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ w,
        ← Finset.sum_mul, Finset.sum_sub_distrib, hsum₁]
      simp only [Finset.mem_univ, ↓reduceIte]
      dsimp only [π_rem, R]
      rw [mul_div_cancel₀ _ hR.ne']
      ring
    rw [Finset.sum_congr rfl fun v _ ↦ hvol_piece v, hsum_enn, ENNReal.toReal_ofReal (hnn₂ w)]
  · have hR_zero : R = 0 := le_antisymm (not_lt.mp hR) hR_nn
    have hsum_q : ∑ v, q v = 1 := by dsimp only [R] at hR_zero; linarith
    have hq_eq1 : ∀ v, q v = π₁ v := fun v ↦
      (Finset.sum_eq_sum_iff_of_le fun z _ ↦ hq_le1 z).mp (hsum_q.trans hsum₁.symm) v
        (Finset.mem_univ v)
    have hq_eq2 : ∀ v, q v = π₂ v := fun v ↦
      (Finset.sum_eq_sum_iff_of_le fun z _ ↦ hq_le2 z).mp (hsum_q.trans hsum₂.symm) v
        (Finset.mem_univ v)
    have hπ_eq : π₁ w = π₂ w := (hq_eq1 w).symm.trans (hq_eq2 w)
    have hstep_eq : coupledStepSecond π₁ π₂ = coupledStepFirst π₁ := by
      ext u; simp only [coupledStepSecond, coupledStepFirst, q, R, hR, ↓reduceIte]
    rw [hstep_eq, unitIcc_real_coupledStepFirst hnn₁ hsum₁ w, hπ_eq]

/-- First marginal tree sequence of the Section 4 maximal-overlap coupling on
`CanonicalTreeSample`, evolving with weight function `f₁` independently of `f₂`. -/
noncomputable def coupledTreeFirst (f₁ : ℕ → ℝ) :
    (m : ℕ) → CanonicalTreeSample → RecursiveTree m
  | 0, _ => RecursiveTree.root
  | m + 1, ω =>
    let t₁ := coupledTreeFirst f₁ m ω
    t₁.attach (coupledStepFirst (treeWeightProb f₁ t₁) (ω m))

/-- Second marginal tree sequence of the Section 4 maximal-overlap coupling on
`CanonicalTreeSample`, coupled step-by-step with `coupledTreeFirst f₁` and evolving with weight
function `f₂`. -/
noncomputable def coupledTreeSecond (f₁ f₂ : ℕ → ℝ) :
    (m : ℕ) → CanonicalTreeSample → RecursiveTree m
  | 0, _ => RecursiveTree.root
  | m + 1, ω =>
    let t₁ := coupledTreeFirst f₁ m ω
    let t₂ := coupledTreeSecond f₁ f₂ m ω
    t₂.attach (coupledStepSecond (treeWeightProb f₁ t₁) (treeWeightProb f₂ t₂) (ω m))

@[simp]
theorem coupledTreeFirst_zero (f₁ : ℕ → ℝ) (ω : CanonicalTreeSample) :
    coupledTreeFirst f₁ 0 ω = RecursiveTree.root := by
  rw [coupledTreeFirst]

@[simp]
theorem coupledTreeSecond_zero (f₁ f₂ : ℕ → ℝ) (ω : CanonicalTreeSample) :
    coupledTreeSecond f₁ f₂ 0 ω = RecursiveTree.root := by
  rw [coupledTreeSecond]

@[simp]
theorem coupledTreeFirst_init_succ (f₁ : ℕ → ℝ) (m : ℕ) (ω : CanonicalTreeSample) :
    (coupledTreeFirst f₁ (m + 1) ω).init = coupledTreeFirst f₁ m ω := by
  rw [coupledTreeFirst, RecursiveTree.init_attach]

@[simp]
theorem coupledTreeSecond_init_succ (f₁ f₂ : ℕ → ℝ) (m : ℕ) (ω : CanonicalTreeSample) :
    (coupledTreeSecond f₁ f₂ (m + 1) ω).init = coupledTreeSecond f₁ f₂ m ω := by
  rw [coupledTreeSecond, RecursiveTree.init_attach]

private lemma coupledTreeFirst_congr (f₁ : ℕ → ℝ) : ∀ (m : ℕ) {ω₁ ω₂ : CanonicalTreeSample},
    (∀ k < m, ω₁ k = ω₂ k) → coupledTreeFirst f₁ m ω₁ = coupledTreeFirst f₁ m ω₂
  | 0, _, _, _ => rfl
  | m + 1, _, _, h => by
    have ih := coupledTreeFirst_congr f₁ m fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    simp only [coupledTreeFirst, ih, h m (Nat.lt_succ_self m)]

private lemma coupledTreeSecond_congr (f₁ f₂ : ℕ → ℝ) : ∀ (m : ℕ) {ω₁ ω₂ : CanonicalTreeSample},
    (∀ k < m, ω₁ k = ω₂ k) → coupledTreeSecond f₁ f₂ m ω₁ = coupledTreeSecond f₁ f₂ m ω₂
  | 0, _, _, _ => rfl
  | m + 1, _, _, h => by
    have ih₁ := coupledTreeFirst_congr f₁ m fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    have ih₂ := coupledTreeSecond_congr f₁ f₂ m fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    simp only [coupledTreeSecond, ih₁, ih₂, h m (Nat.lt_succ_self m)]

private lemma measurable_coupledTreeFirst (f₁ : ℕ → ℝ) :
    ∀ m : ℕ, Measurable (coupledTreeFirst f₁ m)
  | 0 => measurable_const
  | m + 1 => by
    have hstep : Measurable (fun p : RecursiveTree m × ℝ ↦
        p.1.attach (coupledStepFirst (treeWeightProb f₁ p.1) p.2)) := fun s _ ↦ by
      have hpre : (fun p : RecursiveTree m × ℝ ↦
          p.1.attach (coupledStepFirst (treeWeightProb f₁ p.1) p.2)) ⁻¹' s =
          ⋃ t : RecursiveTree m,
            ({t} ×ˢ {u : ℝ | t.attach (coupledStepFirst (treeWeightProb f₁ t) u) ∈ s}) := by
        ext ⟨t, u⟩; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun t ↦ (measurableSet_singleton t).prod
        (((measurable_of_countable t.attach).comp
          (measurable_coupledStepFirst (treeWeightProb f₁ t))) trivial)
    exact hstep.comp ((measurable_coupledTreeFirst f₁ m).prodMk (measurable_pi_apply m))

private lemma measurable_coupledTreeSecond (f₁ f₂ : ℕ → ℝ) :
    ∀ m : ℕ, Measurable (coupledTreeSecond f₁ f₂ m)
  | 0 => measurable_const
  | m + 1 => by
    have hstep : Measurable (fun p : (RecursiveTree m × RecursiveTree m) × ℝ ↦
        p.1.2.attach (coupledStepSecond
          (treeWeightProb f₁ p.1.1) (treeWeightProb f₂ p.1.2) p.2)) := fun s _ ↦ by
      have hpre : (fun p : (RecursiveTree m × RecursiveTree m) × ℝ ↦
          p.1.2.attach (coupledStepSecond
            (treeWeightProb f₁ p.1.1) (treeWeightProb f₂ p.1.2) p.2)) ⁻¹' s =
          ⋃ q : RecursiveTree m × RecursiveTree m,
            ({q} ×ˢ {u : ℝ | q.2.attach (coupledStepSecond
              (treeWeightProb f₁ q.1) (treeWeightProb f₂ q.2) u) ∈ s}) := by
        ext ⟨q, u⟩; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun q ↦ (measurableSet_singleton q).prod
        (((measurable_of_countable q.2.attach).comp
          (measurable_coupledStepSecond (treeWeightProb f₁ q.1) (treeWeightProb f₂ q.2))) trivial)
    exact hstep.comp
      (((measurable_coupledTreeFirst f₁ m).prodMk (measurable_coupledTreeSecond f₁ f₂ m)).prodMk
        (measurable_pi_apply m))

private lemma indepFun_coupledPair_coord (f₁ f₂ : ℕ → ℝ) (m : ℕ) :
    IndepFun (fun ω : CanonicalTreeSample ↦ (coupledTreeFirst f₁ m ω, coupledTreeSecond f₁ f₂ m ω))
      (fun ω : CanonicalTreeSample ↦ ω m) canonicalTreeMeasure := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isProb_unitIcc
  have hiid : iIndepFun (fun (k : ℕ) (ω : CanonicalTreeSample) ↦ ω k) canonicalTreeMeasure := by
    rw [canonicalTreeMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hfin := hiid.indepFun_finset (Finset.range m) ({m} : Finset ℕ)
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) (fun k ↦ measurable_pi_apply k)
  let extRange : (Finset.range m → ℝ) → CanonicalTreeSample := fun y k ↦
    if hk : k < m then y ⟨k, Finset.mem_range.mpr hk⟩ else 0
  have hext : Measurable extRange := measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k < m
    · simpa [extRange, hk] using
        measurable_pi_apply (⟨k, Finset.mem_range.mpr hk⟩ : Finset.range m)
    · simp [extRange, hk]
  let pairFn : CanonicalTreeSample → RecursiveTree m × RecursiveTree m :=
    fun ω ↦ (coupledTreeFirst f₁ m ω, coupledTreeSecond f₁ f₂ m ω)
  have hpair_meas : Measurable pairFn :=
    (measurable_coupledTreeFirst f₁ m).prodMk (measurable_coupledTreeSecond f₁ f₂ m)
  have hcomp := hfin.comp (hpair_meas.comp hext)
    (measurable_pi_apply (⟨m, Finset.mem_singleton_self m⟩ : ({m} : Finset ℕ)))
  rwa [show ((pairFn ∘ extRange) ∘
      fun (ω : CanonicalTreeSample) (i : Finset.range m) ↦ ω i.1) = pairFn from
    funext fun ω ↦ Prod.ext
      (coupledTreeFirst_congr f₁ m fun k hk ↦ by simp [extRange, hk])
      (coupledTreeSecond_congr f₁ f₂ m fun k hk ↦ by simp [extRange, hk])] at hcomp

private lemma canonicalTreeMeasure_coord_preimage {m : ℕ} {B : Set ℝ} (hmB : MeasurableSet B) :
    canonicalTreeMeasure ((fun ω : CanonicalTreeSample ↦ ω m) ⁻¹' B) =
      (volume.restrict (Set.Icc (0 : ℝ) 1)) B := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isProb_unitIcc
  rw [← Measure.map_apply (measurable_pi_apply m) hmB, canonicalTreeMeasure_def]
  exact congrArg (fun μ ↦ μ B)
    (Measure.infinitePi_map_eval (fun _ : ℕ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) m)

/-- `coupledTreeFirst f₁` is a genuine `IsDepthWeightedTreeProcess` with weight `f₁` on
`(CanonicalTreeSample, canonicalTreeMeasure)`. -/
theorem coupledTreeFirst_isDepthWeightedTreeProcess {f₁ : ℕ → ℝ} (hf₁ : ∀ k, 0 < f₁ k) :
    IsDepthWeightedTreeProcess f₁ canonicalTreeMeasure (coupledTreeFirst f₁) where
  measurable_tree := measurable_coupledTreeFirst f₁
  init_succ := coupledTreeFirst_init_succ f₁
  measure_attach m A hA v := by
    classical
    let T₁ := coupledTreeFirst f₁
    rw [treeFiltration_eq_comap_of_init (measurable_coupledTreeFirst f₁)
      (coupledTreeFirst_init_succ f₁) m] at hA
    obtain ⟨S, _, rfl⟩ := hA
    have hMt : ∀ t : RecursiveTree m, MeasurableSet (T₁ m ⁻¹' {t}) := fun t ↦
      measurable_coupledTreeFirst f₁ m (measurableSet_singleton t)
    have hMv : MeasurableSet {ω | (T₁ (m + 1) ω).attachedParent = v} :=
      ((measurable_of_countable RecursiveTree.attachedParent).comp
        (measurable_coupledTreeFirst f₁ (m + 1))) (measurableSet_singleton v)
    let F : Finset (RecursiveTree m) := Finset.univ.filter (· ∈ S)
    have hdisj : Set.PairwiseDisjoint (F : Set (RecursiveTree m))
        (fun t ↦ T₁ m ⁻¹' {t} ∩ {ω | (T₁ (m + 1) ω).attachedParent = v}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Set.mem_singleton_iff.mp (Set.mem_preimage.mp h1.1)).symm.trans
          (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h2.1)))
    rw [show (T₁ m ⁻¹' S) ∩ {ω | (T₁ (m + 1) ω).attachedParent = v} =
        ⋃ t ∈ F, (T₁ m ⁻¹' {t} ∩ {ω | (T₁ (m + 1) ω).attachedParent = v}) by
        rw [show T₁ m ⁻¹' S = ⋃ t ∈ F, T₁ m ⁻¹' {t} by ext ω; simp [F], Set.iUnion₂_inter],
      measureReal_biUnion_finset hdisj (fun t _ ↦ (hMt t).inter hMv),
      setIntegral_comp_fintype_local (measurable_coupledTreeFirst f₁ m)
        (fun t : RecursiveTree m ↦ f₁ (t.depth v) / t.totalWeight f₁)]
    have hterm : ∀ t : RecursiveTree m,
        canonicalTreeMeasure.real (T₁ m ⁻¹' {t} ∩ {ω | (T₁ (m + 1) ω).attachedParent = v}) =
          canonicalTreeMeasure.real (T₁ m ⁻¹' {t}) * (f₁ (t.depth v) / t.totalWeight f₁) :=
      fun t ↦ by
        let B := {u : ℝ | coupledStepFirst (treeWeightProb f₁ t) u = v}
        have hmB : MeasurableSet B :=
          measurable_coupledStepFirst (treeWeightProb f₁ t) (measurableSet_singleton v)
        have hevent : T₁ m ⁻¹' {t} ∩ {ω | (T₁ (m + 1) ω).attachedParent = v} =
            T₁ m ⁻¹' {t} ∩ (fun ω : CanonicalTreeSample ↦ ω m) ⁻¹' B := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_ofPred_eq, T₁, B, coupledTreeFirst, RecursiveTree.attachedParent_attach]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩
        have hind₁ : IndepFun (T₁ m) (fun ω : CanonicalTreeSample ↦ ω m) canonicalTreeMeasure :=
          (indepFun_coupledPair_coord f₁ f₁ m).comp measurable_fst measurable_id
        have hind := hind₁.measure_inter_preimage_eq_mul (s := {t}) (t := B) trivial hmB
        rw [measureReal_def, hevent, hind, canonicalTreeMeasure_coord_preimage hmB,
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
          unitIcc_real_coupledStepFirst (treeWeightProb_nonneg hf₁ t)
            (sum_treeWeightProb hf₁ t) v, treeWeightProb]
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Set.inter_eq_right.mpr fun ω hω ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff.mp (Set.mem_preimage.mp hω)]
        exact (Finset.mem_filter.mp ht).2, smul_eq_mul]
    · intro t _ htF
      rw [show T₁ m ⁻¹' S ∩ T₁ m ⁻¹' {t} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hS, ht⟩ ↦
          htF (Finset.mem_filter.mpr ⟨Finset.mem_univ t,
            (Set.mem_singleton_iff.mp (Set.mem_preimage.mp ht)) ▸ hS⟩)]
      simp

/-- `coupledTreeSecond f₁ f₂` is a genuine `IsDepthWeightedTreeProcess` with weight `f₂` on
`(CanonicalTreeSample, canonicalTreeMeasure)`. -/
theorem coupledTreeSecond_isDepthWeightedTreeProcess {f₁ f₂ : ℕ → ℝ}
    (hf₁ : ∀ k, 0 < f₁ k) (hf₂ : ∀ k, 0 < f₂ k) :
    IsDepthWeightedTreeProcess f₂ canonicalTreeMeasure (coupledTreeSecond f₁ f₂) where
  measurable_tree := measurable_coupledTreeSecond f₁ f₂
  init_succ := coupledTreeSecond_init_succ f₁ f₂
  measure_attach m A hA v := by
    classical
    let T₁ := coupledTreeFirst f₁
    let T₂ := coupledTreeSecond f₁ f₂
    let pairFn : CanonicalTreeSample → RecursiveTree m × RecursiveTree m :=
      fun ω ↦ (T₁ m ω, T₂ m ω)
    have hpair_meas : Measurable pairFn :=
      (measurable_coupledTreeFirst f₁ m).prodMk (measurable_coupledTreeSecond f₁ f₂ m)
    rw [treeFiltration_eq_comap_of_init (measurable_coupledTreeSecond f₁ f₂)
      (coupledTreeSecond_init_succ f₁ f₂) m] at hA
    obtain ⟨S, _, rfl⟩ := hA
    have hMt₂ : ∀ t₂ : RecursiveTree m, MeasurableSet (T₂ m ⁻¹' {t₂}) := fun t₂ ↦
      measurable_coupledTreeSecond f₁ f₂ m (measurableSet_singleton t₂)
    have hMpair : ∀ q : RecursiveTree m × RecursiveTree m, MeasurableSet (pairFn ⁻¹' {q}) :=
      fun q ↦ hpair_meas (measurableSet_singleton q)
    have hMv : MeasurableSet {ω | (T₂ (m + 1) ω).attachedParent = v} :=
      ((measurable_of_countable RecursiveTree.attachedParent).comp
        (measurable_coupledTreeSecond f₁ f₂ (m + 1))) (measurableSet_singleton v)
    let F : Finset (RecursiveTree m) := Finset.univ.filter (· ∈ S)
    have hdisj₂ : Set.PairwiseDisjoint (F : Set (RecursiveTree m))
        (fun t₂ ↦ T₂ m ⁻¹' {t₂} ∩ {ω | (T₂ (m + 1) ω).attachedParent = v}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Set.mem_singleton_iff.mp (Set.mem_preimage.mp h1.1)).symm.trans
          (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h2.1)))
    rw [show (T₂ m ⁻¹' S) ∩ {ω | (T₂ (m + 1) ω).attachedParent = v} =
        ⋃ t₂ ∈ F, (T₂ m ⁻¹' {t₂} ∩ {ω | (T₂ (m + 1) ω).attachedParent = v}) by
        rw [show T₂ m ⁻¹' S = ⋃ t₂ ∈ F, T₂ m ⁻¹' {t₂} by ext ω; simp [F], Set.iUnion₂_inter],
      measureReal_biUnion_finset hdisj₂ (fun t₂ _ ↦ (hMt₂ t₂).inter hMv),
      setIntegral_comp_fintype_local (measurable_coupledTreeSecond f₁ f₂ m)
        (fun t₂ : RecursiveTree m ↦ f₂ (t₂.depth v) / t₂.totalWeight f₂)]
    have hterm : ∀ t₂ : RecursiveTree m,
        canonicalTreeMeasure.real (T₂ m ⁻¹' {t₂} ∩ {ω | (T₂ (m + 1) ω).attachedParent = v}) =
          canonicalTreeMeasure.real (T₂ m ⁻¹' {t₂}) * (f₂ (t₂.depth v) / t₂.totalWeight f₂) :=
      fun t₂ ↦ by
        have hpart₁ : T₂ m ⁻¹' {t₂} ∩ {ω | (T₂ (m + 1) ω).attachedParent = v} =
            ⋃ t₁ ∈ (Finset.univ : Finset (RecursiveTree m)),
              (pairFn ⁻¹' {(t₁, t₂)} ∩ {ω | (T₂ (m + 1) ω).attachedParent = v}) := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
            Finset.mem_univ, exists_true_left, pairFn, Prod.mk.injEq]
          exact ⟨fun ⟨h2, hv_ω⟩ ↦ ⟨T₁ m ω, ⟨rfl, h2⟩, hv_ω⟩,
            fun ⟨_, ⟨_, h2⟩, hv_ω⟩ ↦ ⟨h2, hv_ω⟩⟩
        have hdisj₁ : Set.PairwiseDisjoint (↑(Finset.univ : Finset (RecursiveTree m)))
            (fun t₁ : RecursiveTree m ↦
              pairFn ⁻¹' {(t₁, t₂)} ∩ {ω | (T₂ (m + 1) ω).attachedParent = v}) :=
          fun a _ b _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
            hne ((Prod.mk.inj (Set.mem_singleton_iff.mp h1.1)).1.symm.trans
              (Prod.mk.inj (Set.mem_singleton_iff.mp h2.1)).1)
        have hpart_base : T₂ m ⁻¹' {t₂} =
            ⋃ t₁ ∈ (Finset.univ : Finset (RecursiveTree m)), pairFn ⁻¹' {(t₁, t₂)} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ,
            exists_true_left, pairFn, Prod.mk.injEq]
          exact ⟨fun h2 ↦ ⟨T₁ m ω, rfl, h2⟩, fun ⟨_, _, h2⟩ ↦ h2⟩
        have hdisj_base : Set.PairwiseDisjoint (↑(Finset.univ : Finset (RecursiveTree m)))
            (fun t₁ : RecursiveTree m ↦ pairFn ⁻¹' {(t₁, t₂)}) :=
          fun a _ b _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
            hne ((Prod.mk.inj (Set.mem_singleton_iff.mp h1)).1.symm.trans
              (Prod.mk.inj (Set.mem_singleton_iff.mp h2)).1)
        have hcell : ∀ t₁ : RecursiveTree m,
            canonicalTreeMeasure.real
                (pairFn ⁻¹' {(t₁, t₂)} ∩ {ω | (T₂ (m + 1) ω).attachedParent = v}) =
              canonicalTreeMeasure.real (pairFn ⁻¹' {(t₁, t₂)}) *
                (f₂ (t₂.depth v) / t₂.totalWeight f₂) := fun t₁ ↦ by
          let B := {u : ℝ |
            coupledStepSecond (treeWeightProb f₁ t₁) (treeWeightProb f₂ t₂) u = v}
          have hmB : MeasurableSet B :=
            measurable_coupledStepSecond _ _ (measurableSet_singleton v)
          have hevent : pairFn ⁻¹' {(t₁, t₂)} ∩ {ω | (T₂ (m + 1) ω).attachedParent = v} =
              pairFn ⁻¹' {(t₁, t₂)} ∩ (fun ω : CanonicalTreeSample ↦ ω m) ⁻¹' B := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_ofPred_eq, pairFn, T₁, T₂, B, coupledTreeSecond,
              RecursiveTree.attachedParent_attach, Prod.mk.injEq]
            exact ⟨fun ⟨⟨h1, h2⟩, hv_ω⟩ ↦ ⟨⟨h1, h2⟩, by rwa [← h1, ← h2]⟩,
              fun ⟨⟨h1, h2⟩, hv_ω⟩ ↦ ⟨⟨h1, h2⟩, by rwa [h1, h2]⟩⟩
          have hind := (indepFun_coupledPair_coord f₁ f₂ m).measure_inter_preimage_eq_mul
            (s := {(t₁, t₂)}) (t := B) (measurableSet_singleton (t₁, t₂)) hmB
          rw [measureReal_def, hevent, hind, canonicalTreeMeasure_coord_preimage hmB,
            ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
            unitIcc_real_coupledStepSecond (treeWeightProb_nonneg hf₁ t₁)
              (sum_treeWeightProb hf₁ t₁) (treeWeightProb_nonneg hf₂ t₂)
              (sum_treeWeightProb hf₂ t₂) v, treeWeightProb]
        rw [hpart₁, measureReal_biUnion_finset hdisj₁ (fun t₁ _ ↦ (hMpair (t₁, t₂)).inter hMv),
          Finset.sum_congr rfl fun t₁ _ ↦ hcell t₁, ← Finset.sum_mul]
        congr 1
        rw [hpart_base, measureReal_biUnion_finset hdisj_base fun t₁ _ ↦ hMpair (t₁, t₂)]
    rw [Finset.sum_congr rfl fun t₂ _ ↦ hterm t₂, ← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun t₂ ht₂ ↦ ?_
      rw [Set.inter_eq_right.mpr fun ω hω ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff.mp (Set.mem_preimage.mp hω)]
        exact (Finset.mem_filter.mp ht₂).2, smul_eq_mul]
    · intro t₂ _ htF
      rw [show T₂ m ⁻¹' S ∩ T₂ m ⁻¹' {t₂} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hS, ht⟩ ↦
          htF (Finset.mem_filter.mpr ⟨Finset.mem_univ t₂,
            (Set.mem_singleton_iff.mp (Set.mem_preimage.mp ht)) ▸ hS⟩)]
      simp

end CouplingConstruction

/-! ### Lemma 4.1 (label `lemma coupling`) and Lemma 4.2 -/

private lemma coupledTree_depth_eq_all_steps {A : ℕ} {f_inf : ℕ → ℝ}
    (hf : IsOneOrThreeWeight f_inf) (hA : ∀ k ≥ A, f_inf k = 3)
    {n : ℕ} (hnA : A ≤ 2 * ⌊Real.log (n : ℝ)⌋₊) (ω : CanonicalTreeSample) :
    ∀ (m : ℕ) (v : Fin (m + 1)),
      (coupledTreeFirst f_inf m ω).depth v ≤ 2 * ⌊Real.log (n : ℝ)⌋₊ →
      (coupledTreeSecond f_inf (truncatedWeight f_inf n) m ω).depth v =
        (coupledTreeFirst f_inf m ω).depth v
  | 0, v, _ => by fin_cases v; simp
  | m + 1, w, hw => by
    let L := 2 * ⌊Real.log (n : ℝ)⌋₊
    let f_n := truncatedWeight f_inf n
    let t₁ := coupledTreeFirst f_inf m ω
    let t₂ := coupledTreeSecond f_inf f_n m ω
    have ih := coupledTree_depth_eq_all_steps hf hA hnA ω m
    revert hw
    refine Fin.lastCases (fun hw ↦ ?_) (fun j hw ↦ ?_) w
    · let u_p := coupledStepFirst (treeWeightProb f_inf t₁) (ω m)
      have hd_last : (coupledTreeFirst f_inf (m + 1) ω).depth (Fin.last (m + 1)) =
          t₁.depth u_p + 1 := by
        simp only [coupledTreeFirst, RecursiveTree.depth_attach_last, t₁, u_p]
      have hu_le : t₁.depth u_p ≤ L := by
        have hw' : t₁.depth u_p + 1 ≤ L := hd_last ▸ hw
        omega
      have hdu_eq : t₂.depth u_p = t₁.depth u_p := ih u_p hu_le
      have hfn_eq : f_n (t₂.depth u_p) = f_inf (t₁.depth u_p) := by
        dsimp only [f_n]
        rw [hdu_eq, truncatedWeight_of_le f_inf hu_le]
      have htot_le : t₂.totalWeight f_n ≤ t₁.totalWeight f_inf := by
        rw [RecursiveTree.totalWeight_def, RecursiveTree.totalWeight_def]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : t₁.depth j ≤ L
        · rw [ih j hj]
          exact truncatedWeight_le_of_one_le hf.one_le n (t₁.depth j)
        · have hjA : A ≤ t₁.depth j := hnA.trans (Nat.le_of_lt (lt_of_not_ge hj))
          rw [hA (t₁.depth j) hjA]
          exact (hf.truncatedWeight n).le_three (t₂.depth j)
      have hprob_le : treeWeightProb f_inf t₁ u_p ≤ treeWeightProb f_n t₂ u_p := by
        dsimp only [treeWeightProb]
        rw [hfn_eq]
        exact div_le_div_of_nonneg_left (hf.pos (t₁.depth u_p)).le
          (t₂.totalWeight_pos (hf.truncatedWeight n).pos) htot_le
      have hstep_eq : coupledStepSecond (treeWeightProb f_inf t₁) (treeWeightProb f_n t₂) (ω m) =
          u_p :=
        coupledStepSecond_eq_of_le (treeWeightProb_nonneg hf.pos t₁)
          (sum_treeWeightProb hf.pos t₁) hprob_le
      have hd2_last : (coupledTreeSecond f_inf f_n (m + 1) ω).depth (Fin.last (m + 1)) =
          t₂.depth u_p + 1 := by
        simp only [coupledTreeSecond, t₁, t₂, hstep_eq, RecursiveTree.depth_attach_last]
      dsimp only [f_n] at hd2_last
      rw [hd2_last, hd_last, hdu_eq]
    · have hd1_cast : (coupledTreeFirst f_inf (m + 1) ω).depth j.castSucc = t₁.depth j := by
        simp only [coupledTreeFirst, RecursiveTree.depth_attach_castSucc, t₁]
      have hd2_cast : (coupledTreeSecond f_inf f_n (m + 1) ω).depth j.castSucc = t₂.depth j := by
        simp only [coupledTreeSecond, RecursiveTree.depth_attach_castSucc, t₂]
      dsimp only [f_n] at hd2_cast
      rw [hd2_cast, hd1_cast]
      exact ih j (hd1_cast ▸ hw)

/-- **Lemma 4.1 (label `lemma coupling`)**: for any `{1, 3}`-valued weight function `f_inf` equal
to `3` from depth `A` onward and any `n` with $2 \lfloor \log n \rfloor \ge A$, the coupling
`(coupledTreeFirst f_inf, coupledTreeSecond f_inf (truncatedWeight f_inf n))` on
`(CanonicalTreeSample, canonicalTreeMeasure)` realizes genuine depth-weighted recursive tree
processes for `f_inf` and `truncatedWeight f_inf n` such that for all $m \le n$ and every vertex
$v$ of depth at most $2 \lfloor \log n \rfloor$ in $\mathcal{T}_m(f_\infty)$, $v$ has the exact
same depth in $\mathcal{T}_m(f_n)$. -/
theorem lemma_coupling {A : ℕ} {f_inf : ℕ → ℝ} (hf : IsOneOrThreeWeight f_inf)
    (hA : ∀ k ≥ A, f_inf k = 3) {n : ℕ} (hnA : A ≤ 2 * ⌊Real.log (n : ℝ)⌋₊) :
    IsDepthWeightedTreeProcess f_inf canonicalTreeMeasure (coupledTreeFirst f_inf) ∧
    IsDepthWeightedTreeProcess (truncatedWeight f_inf n) canonicalTreeMeasure
      (coupledTreeSecond f_inf (truncatedWeight f_inf n)) ∧
    ∀ (ω : CanonicalTreeSample) {m : ℕ}, m ≤ n → ∀ v : Fin (m + 1),
      (coupledTreeFirst f_inf m ω).depth v ≤ 2 * ⌊Real.log (n : ℝ)⌋₊ →
      (coupledTreeSecond f_inf (truncatedWeight f_inf n) m ω).depth v =
        (coupledTreeFirst f_inf m ω).depth v :=
  ⟨coupledTreeFirst_isDepthWeightedTreeProcess hf.pos,
    coupledTreeSecond_isDepthWeightedTreeProcess hf.pos (hf.truncatedWeight n).pos,
    fun ω {_} _ v hv ↦ coupledTree_depth_eq_all_steps hf hA hnA ω _ v hv⟩

private lemma isBoundedWeight_div_three {f_inf : ℕ → ℝ} (hf : IsOneOrThreeWeight f_inf) :
    IsBoundedWeight (fun k ↦ (1 / 3 : ℝ) * f_inf k) (1 / 9) := by
  refine isBoundedWeight_iff.mpr ⟨by norm_num, fun k ↦ ?_⟩
  have h1 := hf.one_le k
  have h3 := hf.le_three k
  exact ⟨by linarith, by norm_num; linarith⟩

private lemma hasErgodicLogWeight_div_three {A : ℕ} {f_inf : ℕ → ℝ}
    (hA : ∀ k ≥ A, f_inf k = 3) :
    HasErgodicLogWeight (fun k ↦ (1 / 3 : ℝ) * f_inf k) 0 := by
  let g : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) * f_inf k
  have hconst : ∀ k ≥ A, logWeightSum g k = logWeightSum g A := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, logWeightSum_succ, ih (Nat.le_add_right A d),
        show g (A + d) = 1 by dsimp only [g]; rw [hA (A + d) (Nat.le_add_right A d)]; norm_num,
        Real.log_one, add_zero]
  rw [hasErgodicLogWeight_iff]
  have ht : Filter.Tendsto (fun n : ℕ ↦ logWeightSum g A / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ht.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop A] with n hn
  rw [hconst n hn]

/-- **Lemma 4.2 (label `lemme hauteur sommet typique`)**: for every $\varepsilon > 0$, under the
Section 4 coupling `(coupledTreeFirst f_inf, coupledTreeSecond f_inf (truncatedWeight f_inf n))`,
almost surely for all sufficiently large $n$ and all
$m \in \llbracket \lfloor \log \log n \rfloor, n \rrbracket$,
$$\#\{v \in \mathcal{T}_m(f_n) : (1 - \varepsilon)\log m \le d_n(v) \le (1 + \varepsilon)\log m\}
  \ge (1 - \varepsilon) m.$$ -/
theorem lemma_typical_depth_coupled {A : ℕ} {f_inf : ℕ → ℝ}
    (hf : IsOneOrThreeWeight f_inf) (hA : ∀ k ≥ A, f_inf k = 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂canonicalTreeMeasure, ∀ᶠ (n : ℕ) in Filter.atTop,
      ∀ m : ℕ, ⌊Real.log (Real.log (n : ℝ))⌋₊ ≤ m → m ≤ n →
        (1 - ε) * (m : ℝ) ≤
          (by
            classical
            exact ((Finset.univ.filter fun v : Fin (m + 1) ↦
              (1 - ε) * Real.log (m : ℝ) ≤
                ((coupledTreeSecond f_inf (truncatedWeight f_inf n) m ω).depth v : ℝ) ∧
              ((coupledTreeSecond f_inf (truncatedWeight f_inf n) m ω).depth v : ℝ) ≤
                (1 + ε) * Real.log (m : ℝ)).card : ℝ)) := by
  classical
  by_cases hε_ge1 : 1 ≤ ε
  · refine Filter.Eventually.of_forall fun ω ↦ Filter.Eventually.of_forall fun n m _ _ ↦ ?_
    have hnp : (1 - ε) * (m : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg m)
    exact hnp.trans (Nat.cast_nonneg _)
  · push Not at hε_ge1
    let ε' : ℝ := min (ε / 2) (1 / 2)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
    have hε'_le_ε : ε' ≤ ε := (min_le_left _ _).trans (by linarith)
    have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
    have hT_g : IsDepthWeightedTreeProcess (fun k ↦ (1 / 3 : ℝ) * f_inf k)
        canonicalTreeMeasure (coupledTreeFirst f_inf) :=
      (coupledTreeFirst_isDepthWeightedTreeProcess hf.pos).const_mul (by norm_num)
    have hae := hT_g.ae_tendsto_typical_depth_count_div
      (isBoundedWeight_div_three hf) (hasErgodicLogWeight_div_three hA) hε'_pos
    filter_upwards [hae] with ω hlim
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop 2).and ((tendsto_order.mp hlim).1 (1 - ε) (by linarith)))
    have ht_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have ht_llog : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
        Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp ht_log
    filter_upwards [ht_log.eventually_ge_atTop ((max A 3 : ℕ) : ℝ),
      ht_llog.eventually_ge_atTop (M₀ : ℝ)] with n hn_log hn_llog m hm_lo hm_hi
    have hfl_log : max A 3 ≤ ⌊Real.log (n : ℝ)⌋₊ := Nat.le_floor hn_log
    have hnA : A ≤ 2 * ⌊Real.log (n : ℝ)⌋₊ := by
      have : A ≤ ⌊Real.log (n : ℝ)⌋₊ := (le_max_left A 3).trans hfl_log
      omega
    have hfl_ge3 : 3 ≤ ⌊Real.log (n : ℝ)⌋₊ := (le_max_right A 3).trans hfl_log
    have hm_M0 : M₀ ≤ m := (Nat.le_floor hn_llog).trans hm_lo
    obtain ⟨hm2, hcnt_gt⟩ := hM₀ m hm_M0
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hsum_ge : (1 - ε) * (m : ℝ) ≤
        ∑ k ∈ (Finset.range (m + 1)).filter
            (fun k : ℕ ↦ (1 - ε') * Real.log (m : ℝ) ≤ (k : ℝ) ∧
              (k : ℝ) ≤ (1 + ε') * Real.log (m : ℝ)),
          ((coupledTreeFirst f_inf m ω).levelCount k : ℝ) :=
      ((lt_div_iff₀ hm_pos).mp hcnt_gt).le
    let S₁ := Finset.univ.filter fun v : Fin (m + 1) ↦
      (1 - ε') * Real.log (m : ℝ) ≤ ((coupledTreeFirst f_inf m ω).depth v : ℝ) ∧
        ((coupledTreeFirst f_inf m ω).depth v : ℝ) ≤ (1 + ε') * Real.log (m : ℝ)
    let S₂ := Finset.univ.filter fun v : Fin (m + 1) ↦
      (1 - ε) * Real.log (m : ℝ) ≤
          ((coupledTreeSecond f_inf (truncatedWeight f_inf n) m ω).depth v : ℝ) ∧
        ((coupledTreeSecond f_inf (truncatedWeight f_inf n) m ω).depth v : ℝ) ≤
          (1 + ε) * Real.log (m : ℝ)
    have hcard_S₁ : (S₁.card : ℝ) =
        ∑ k ∈ (Finset.range (m + 1)).filter
            (fun k : ℕ ↦ (1 - ε') * Real.log (m : ℝ) ≤ (k : ℝ) ∧
              (k : ℝ) ≤ (1 + ε') * Real.log (m : ℝ)),
          ((coupledTreeFirst f_inf m ω).levelCount k : ℝ) := by
      let g_ind : ℕ → ℝ := fun k ↦
        if (1 - ε') * Real.log (m : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 + ε') * Real.log (m : ℝ)
        then 1 else 0
      have h1 := (coupledTreeFirst f_inf m ω).sum_levelCount_mul g_ind
      have hlhs : ∑ k ∈ Finset.range (m + 1),
            ((coupledTreeFirst f_inf m ω).levelCount k : ℝ) * g_ind k =
          ∑ k ∈ (Finset.range (m + 1)).filter
              (fun k : ℕ ↦ (1 - ε') * Real.log (m : ℝ) ≤ (k : ℝ) ∧
                (k : ℝ) ≤ (1 + ε') * Real.log (m : ℝ)),
            ((coupledTreeFirst f_inf m ω).levelCount k : ℝ) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [g_ind]; split_ifs <;> ring
      have hrhs : ∑ v : Fin (m + 1), g_ind ((coupledTreeFirst f_inf m ω).depth v) =
          (S₁.card : ℝ) := by
        dsimp only [S₁, g_ind]
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      linarith
    have hsub : S₁ ⊆ S₂ := fun v hv ↦ by
      obtain ⟨hv_lo, hv_hi⟩ := (Finset.mem_filter.mp hv).2
      have hlog_m_nn : 0 ≤ Real.log (m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hlog_mn : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hm_pos (Nat.cast_le.mpr hm_hi)
      have hd_le_L : (coupledTreeFirst f_inf m ω).depth v ≤ 2 * ⌊Real.log (n : ℝ)⌋₊ := by
        have hlt_fl : Real.log (n : ℝ) < (⌊Real.log (n : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hfl_cast : (3 : ℝ) ≤ (⌊Real.log (n : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr hfl_ge3
        have hd_real : ((coupledTreeFirst f_inf m ω).depth v : ℝ) <
            ((2 * ⌊Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast
          have h1 : ((coupledTreeFirst f_inf m ω).depth v : ℝ) ≤ (3 / 2) * Real.log (n : ℝ) := by
            have hm1 := mul_le_mul_of_nonneg_right (by linarith : 1 + ε' ≤ 3 / 2) hlog_m_nn
            have hm2 := mul_le_mul_of_nonneg_left hlog_mn (by norm_num : (0 : ℝ) ≤ 3 / 2)
            linarith
          linarith
        exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hd_real)
      have hd_eq := coupledTree_depth_eq_all_steps hf hA hnA ω m v hd_le_L
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, ?_⟩
      · rw [hd_eq]
        have hm1 := mul_le_mul_of_nonneg_right (by linarith : 1 - ε ≤ 1 - ε') hlog_m_nn
        linarith
      · rw [hd_eq]
        have hm1 := mul_le_mul_of_nonneg_right (by linarith : 1 + ε' ≤ 1 + ε) hlog_m_nn
        linarith
    have hcard_le : (S₁.card : ℝ) ≤ (S₂.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith

end Papers.arxiv_2607_05366
