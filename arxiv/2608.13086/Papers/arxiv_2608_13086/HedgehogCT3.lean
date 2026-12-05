module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Papers.arxiv_2608_13086.Basic
import Papers.arxiv_2608_13086.CT4CompactCP
import Papers.arxiv_2608_13086.CT3NotCT4
import Papers.arxiv_2608_13086.MetricCT3Spaces

/-!
# Metric Hedgehog Spaces (`hedgehog`, §4b)

Formalizes Example `hedgehog` (`§4b`, L830–846) of Yang and Wu, *"Axioms of Continuous
Separation"* (`arXiv:2608.13086`), under standard Lean axioms:

- `Hedgehog I`: metric spine space $H(I) = \{\infty\} \cup (\mathbb{N} \times I)$ with
  `instMetricSpaceHedgehog`.
- `not_isOpen_singleton_apex_hedgehog`, `isOpen_singleton_spike_hedgehog`: `apex` is the unique
  non-isolated point when `[Nonempty I]`.
- `ct3Space_hedgehog`: `Hedgehog I` is $CT_3$ for every index type `I`.
- `not_ct4Space_hedgehog`: `Hedgehog I` is not $CT_4$ when `[Infinite I]`.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology

/-! ### Hedgehog Spaces (`hedgehog`) -/

section HedgehogExample

/-- The metric hedgehog spine space $H(I) = \{\infty\} \cup (\mathbb{N} \times I)$ from Example
`hedgehog`, where `apex` represents $\infty$ and `spike n i` represents the point at distance
$1 / (n + 1)$ from `apex` along spine $i \in I$. -/
inductive Hedgehog (I : Type*) : Type _
  | apex : Hedgehog I
  | spike (n : ℕ) (i : I) : Hedgehog I

noncomputable instance instMetricSpaceHedgehog {I : Type*} : MetricSpace (Hedgehog I) where
  dist x y := match x, y with
    | .apex, .apex => 0
    | .apex, .spike n _ => 1 / ((n : ℝ) + 1)
    | .spike n _, .apex => 1 / ((n : ℝ) + 1)
    | .spike n₁ i₁, .spike n₂ i₂ =>
      let _ := Classical.propDecidable
      if i₁ = i₂ then |1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1)|
      else 1 / ((n₁ : ℝ) + 1) + 1 / ((n₂ : ℝ) + 1)
  dist_self x := by cases x <;> simp
  dist_comm x y := by
    classical
    rcases x with _ | ⟨n₁, i₁⟩ <;> rcases y with _ | ⟨n₂, i₂⟩
    · rfl
    · rfl
    · rfl
    · dsimp only; by_cases h : i₁ = i₂ <;> simp [h, eq_comm, abs_sub_comm, add_comm]
  dist_triangle x y z := by
    classical
    have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
    rcases x with _ | ⟨n₁, i₁⟩ <;> rcases y with _ | ⟨n₂, i₂⟩ <;> rcases z with _ | ⟨n₃, i₃⟩
    · dsimp only; linarith
    · dsimp only; linarith [hpos n₃]
    · dsimp only; linarith [hpos n₂]
    · dsimp only; split_ifs
      · linarith [neg_le_abs (1 / ((n₂ : ℝ) + 1) - 1 / ((n₃ : ℝ) + 1)), hpos n₂, hpos n₃]
      · linarith [hpos n₂, hpos n₃]
    · dsimp only; linarith [hpos n₁]
    · dsimp only; split_ifs
      · rw [abs_le]; constructor <;> linarith [hpos n₁, hpos n₃]
      · exact le_rfl
    · dsimp only; split_ifs
      · linarith [le_abs_self (1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1)), hpos n₁, hpos n₂]
      · linarith [hpos n₁, hpos n₂]
    · dsimp only
      by_cases h12 : i₁ = i₂ <;> by_cases h23 : i₂ = i₃
      · subst h12 h23; simp only [↓reduceIte]; exact abs_sub_le _ _ _
      · subst h12; simp only [↓reduceIte, h23]
        linarith [le_abs_self (1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1)), hpos n₃]
      · subst h23; simp only [h12, ↓reduceIte]
        linarith [neg_le_abs (1 / ((n₂ : ℝ) + 1) - 1 / ((n₃ : ℝ) + 1)), hpos n₁]
      · by_cases h13 : i₁ = i₃
        · subst h13; simp only [h12, h23, ↓reduceIte]
          rw [abs_le]; constructor <;> linarith [hpos n₁, hpos n₂, hpos n₃]
        · simp only [h12, h23, h13, ↓reduceIte]; linarith [hpos n₂]
  eq_of_dist_eq_zero {x y} h := by
    classical
    have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
    rcases x with _ | ⟨n₁, i₁⟩ <;> rcases y with _ | ⟨n₂, i₂⟩
    · rfl
    · exfalso; dsimp only at h; linarith [hpos n₂]
    · exfalso; dsimp only at h; linarith [hpos n₁]
    · dsimp only at h; by_cases hi : i₁ = i₂
      · subst hi; simp only [↓reduceIte, abs_eq_zero, sub_eq_zero, one_div, inv_inj] at h
        have hn : n₁ = n₂ := by exact_mod_cast add_right_cancel h
        rw [hn]
      · simp only [hi, ↓reduceIte] at h; linarith [hpos n₁, hpos n₂]

/-- Distance from `Hedgehog.apex` to `Hedgehog.spike n i`. -/
@[simp]
theorem dist_hedgehog_apex_spike {I : Type*} (n : ℕ) (i : I) :
    dist (Hedgehog.apex : Hedgehog I) (Hedgehog.spike n i) = 1 / ((n : ℝ) + 1) :=
  rfl

/-- Distance from `Hedgehog.spike n i` to `Hedgehog.apex`. -/
@[simp]
theorem dist_hedgehog_spike_apex {I : Type*} (n : ℕ) (i : I) :
    dist (Hedgehog.spike n i) Hedgehog.apex = 1 / ((n : ℝ) + 1) :=
  rfl

/-- Distance between two points on the same spine of `Hedgehog I`. -/
@[simp]
theorem dist_hedgehog_spike_same {I : Type*} (n₁ n₂ : ℕ) (i : I) :
    dist (Hedgehog.spike n₁ i) (Hedgehog.spike n₂ i) =
      |1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1)| := by
  classical
  change (if i = i then _ else _) = _; simp

/-- Distance between points on distinct spines of `Hedgehog I`. -/
@[simp]
theorem dist_hedgehog_spike_ne {I : Type*} {i₁ i₂ : I} (h : i₁ ≠ i₂) (n₁ n₂ : ℕ) :
    dist (Hedgehog.spike n₁ i₁) (Hedgehog.spike n₂ i₂) =
      1 / ((n₁ : ℝ) + 1) + 1 / ((n₂ : ℝ) + 1) := by
  classical
  change (if i₁ = i₂ then _ else _) = _; simp [h]

/-- When $I$ is nonempty, `Hedgehog.apex` is not isolated in `Hedgehog I`. -/
theorem not_isOpen_singleton_apex_hedgehog (I : Type*) [Nonempty I] :
    ¬ IsOpen ({Hedgehog.apex} : Set (Hedgehog I)) := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen Hedgehog.apex (Set.mem_singleton _)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hmem : Hedgehog.spike n (Classical.arbitrary I) ∈ Metric.ball Hedgehog.apex ε := by
    rw [Metric.mem_ball, dist_comm, dist_hedgehog_apex_spike]; exact hn
  cases Set.mem_singleton_iff.mp (hball hmem)

/-- Every spine point `Hedgehog.spike n i` is isolated in `Hedgehog I`. -/
theorem isOpen_singleton_spike_hedgehog {I : Type*} (n : ℕ) (i : I) :
    IsOpen ({Hedgehog.spike n i} : Set (Hedgehog I)) := by
  rw [Metric.isOpen_iff]; rintro x hx; rw [Set.mem_singleton_iff.mp hx]
  let δ : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt : δ < 1 / ((n : ℝ) + 1) := by
    dsimp only [δ]; rw [one_div_lt_one_div (by positivity) (by positivity)]
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    nlinarith
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy; rw [Set.mem_singleton_iff]
  rcases y with _ | ⟨m, j⟩
  · rw [dist_hedgehog_apex_spike] at hy; exfalso; linarith
  · by_cases hij : j = i
    · subst hij; rw [dist_hedgehog_spike_same] at hy
      suffices hm : m = n by rw [hm]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hmn2 : (m : ℝ) + 1 < (n : ℝ) + 2 := by exact_mod_cast show m + 1 < n + 2 by omega
        have hinv : δ < 1 / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
          dsimp only [δ]
          exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
        have hnm : (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
          rw [← Nat.cast_sub hlt.le]
          exact_mod_cast Nat.sub_pos_of_lt hlt
        have hdiff : 1 / (((m : ℝ) + 1) * ((n : ℝ) + 1)) ≤
            1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
          rw [show 1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) =
            ((n : ℝ) - (m : ℝ)) / (((m : ℝ) + 1) * ((n : ℝ) + 1)) by field_simp; ring]
          exact div_le_div_of_nonneg_right hnm (by positivity)
        linarith [le_abs_self (1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1))]
      · have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast show n + 2 ≤ m + 1 by omega)
        have heq : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) = δ := by
          have h1' : (n : ℝ) + 1 ≠ 0 := by positivity
          have h2' : (n : ℝ) + 2 ≠ 0 := by positivity
          dsimp only [δ]; field_simp; ring
        linarith [neg_le_abs (1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1))]
    · rw [dist_hedgehog_spike_ne hij] at hy
      have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exfalso; linarith

/-- Example `hedgehog` (first part): Every metric hedgehog space `Hedgehog I` is $CT_3$. -/
theorem ct3Space_hedgehog (I : Type*) : CT3Space (Hedgehog I) := by
  by_cases hI : Nonempty I
  · exact ct3Space_of_metric_unique_nonIsolated Hedgehog.apex
      (not_isOpen_singleton_apex_hedgehog I) fun y hy ↦ by
        cases y with
        | apex => exact absurd rfl hy
        | spike n i => exact isOpen_singleton_spike_hedgehog n i
  · have : IsEmpty I := not_nonempty_iff.mp hI
    have : Subsingleton (Hedgehog I) := ⟨fun a b ↦ by
      cases a <;> cases b <;> first | rfl | exact (IsEmpty.false ‹I›).elim⟩
    have : Finite (Hedgehog I) := Finite.of_subsingleton
    exact @ct4Space_to_ct3Space (Hedgehog I) _ _ ct4Space_of_finite

/-- Example `hedgehog` (second part): When $I$ is infinite, `Hedgehog I` is not $CT_4$. -/
theorem not_ct4Space_hedgehog (I : Type*) [Infinite I] : ¬ CT4Space (Hedgehog I) := by
  intro hCT4
  have _ : CompactSpace (Hedgehog I) := compactSpace_of_metric_ct4Space _
  let f := Infinite.natEmbedding I
  let u : ℕ → Hedgehog I := fun k ↦ Hedgehog.spike 0 (f k)
  obtain ⟨z, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq
    (fun k ↦ Set.mem_univ (u k))
  have hcauchy : CauchySeq (u ∘ φ) := hφ_lim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy 1 one_pos
  have hdist := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : f (φ N) ≠ f (φ (N + 1)) := fun heq ↦
    (Nat.lt_succ_self N).ne (hφ_mono.injective (f.injective heq))
  change dist (Hedgehog.spike 0 (f (φ N))) (Hedgehog.spike 0 (f (φ (N + 1)))) < 1 at hdist
  rw [dist_hedgehog_spike_ne hne] at hdist
  norm_num at hdist

end HedgehogExample

end Papers.arxiv_2608_13086
