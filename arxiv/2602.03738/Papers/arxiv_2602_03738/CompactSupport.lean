module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.Model

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Compact-Support Interaction Functions and Gap Persistence

Formalizes the core definitions and gap-persistence theorems of Section 4
(`Interaction functions with compact support`) and Subsection 4.1 (`Memory weight dynamics`) of
Nugent, Calatayud Fernández, and Gomes (`arXiv:2602.03738v1`), covering smooth bounded confidence
interaction functions (Definition 4.1), $R$-chains (Definition 4.2), and persistence of opinion gaps
of size at least $R$. Eventual $R$-chain decomposition (Remark 4.1) and convergence under memory
weight dynamics (Proposition 4.1) are formalized in `CompactSupportMemory.lean`.

## Main declarations

- `IsSmoothBoundedConfidence`: smooth bounded confidence interaction function with radius
  $R \in (0, 2)$ (Definition 4.1, `main.tex:357-359`).
- `IsRChain`, `IsRChainOn`: $R$-chain ordering condition (Definition 4.2, `main.tex:369-371`).
- `gap_persistence_within`, `gap_persistence_of_boundedConfidence`: gaps of size $\ge R$ never
  close (`main.tex:373`).

## Source correspondence

- `main.tex`: Section 4 (`Section: Compact support`, lines 352–364),
  Definition 4.1 (lines 357–359), Subsection 4.1 (`Memory weight dynamics`, lines 365–380),
  Definition 4.2 (lines 369–371), and gap persistence (line 373).

## Formalization Notes

- None in this module; see `CompactSupportMemory.lean` and `ErrataCounterexamples.lean` regarding
  the normalization $\phi(0) = 1$ in Proposition 4.1 (`main.tex:376`).
-/

open Filter MeasureTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2602_03738

public section

/-- Smooth bounded confidence interaction function with confidence radius $R \in (0, 2)$
(Definition 4.1, `main.tex:357-359`). -/
structure IsSmoothBoundedConfidence (φ : ℝ → ℝ) (R : ℝ) : Prop where
  radius_pos : 0 < R
  radius_lt_two : R < 2
  continuousOn : ContinuousOn φ (Set.Icc (-2 : ℝ) 2)
  symm : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ (-r) = φ r
  pos_of_abs_lt : ∀ r ∈ Set.Icc (-2 : ℝ) 2, |r| < R → 0 < φ r
  zero_of_abs_ge : ∀ r ∈ Set.Icc (-2 : ℝ) 2, R ≤ |r| → φ r = 0

/-- A smooth bounded confidence interaction function is nonnegative on $[-2, 2]$. -/
theorem IsSmoothBoundedConfidence.nonneg {φ : ℝ → ℝ} {R : ℝ}
    (hbc : IsSmoothBoundedConfidence φ R) {r : ℝ} (hr : r ∈ Set.Icc (-2 : ℝ) 2) :
    0 ≤ φ r := by
  by_cases hlt : |r| < R
  · exact le_of_lt (hbc.pos_of_abs_lt r hr hlt)
  · rw [hbc.zero_of_abs_ge r hr (not_lt.mp hlt)]

/-- The interaction radius of a smooth bounded confidence function with radius $R$ equals $R$. -/
theorem IsSmoothBoundedConfidence.interactionRadius_eq {φ : ℝ → ℝ} {R : ℝ}
    (hbc : IsSmoothBoundedConfidence φ R) :
    interactionRadius φ = R := by
  have hR_mem : R ∈ interactionRoots φ := by
    rw [mem_interactionRoots_iff]
    refine ⟨⟨le_of_lt hbc.radius_pos, le_of_lt hbc.radius_lt_two⟩, ?_⟩
    rw [abs_of_pos hbc.radius_pos]
    exact hbc.zero_of_abs_ge R ⟨by linarith [hbc.radius_pos], le_of_lt hbc.radius_lt_two⟩
      (by rw [abs_of_pos hbc.radius_pos])
  have hne : (interactionRoots φ).Nonempty := ⟨R, hR_mem⟩
  rw [interactionRadius_eq_sInf hne]
  refine le_antisymm
    (csInf_le ⟨0, fun r hr => (mem_interactionRoots_iff.mp hr).1.1⟩ hR_mem)
    (le_csInf hne fun r hr => ?_)
  have hr' := mem_interactionRoots_iff.mp hr
  by_contra hlt; push Not at hlt
  have hpos := hbc.pos_of_abs_lt |r|
    ⟨by linarith [abs_nonneg r], by rw [abs_of_nonneg hr'.1.1]; exact hr'.1.2⟩
    (by rwa [abs_abs, abs_of_nonneg hr'.1.1])
  linarith [hr'.2]

/-- If $\phi(r(t)) \to 0$ for a smooth bounded confidence function of radius $R$, then
$|r(t)| > R - \varepsilon$ eventually for every $\varepsilon > 0$. -/
theorem IsSmoothBoundedConfidence.eventually_sub_lt_abs_of_tendsto_zero {φ : ℝ → ℝ} {R : ℝ}
    (hbc : IsSmoothBoundedConfidence φ R) {r : ℝ → ℝ}
    (hlim : Tendsto (fun t => φ (r t)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, R - ε < |r t| := by
  set ε' := min ε (R / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos hbc.radius_pos)
  have hε'R : ε' < R := lt_of_le_of_lt (min_le_right ε (R / 2)) (half_lt_self hbc.radius_pos)
  set δ := R - ε'
  have hδ_pos : 0 < δ := sub_pos.mpr hε'R
  set K : Set ℝ := Set.Icc (-δ) δ
  have hK_sub : K ⊆ Set.Icc (-2 : ℝ) 2 := fun u hu =>
    ⟨by linarith [hu.1, hbc.radius_lt_two, hε'], by linarith [hu.2, hbc.radius_lt_two, hε']⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨by linarith, by linarith⟩⟩
    (hbc.continuousOn.mono hK_sub)
  have hm_pos : 0 < φ u₀ := hbc.pos_of_abs_lt u₀ (hK_sub hu₀_mem)
    (lt_of_le_of_lt (abs_le.mpr hu₀_mem) (sub_lt_self R hε'))
  filter_upwards [hlim.eventually (Iio_mem_nhds hm_pos)] with t ht
  by_contra hle; push Not at hle
  have hle_δ : |r t| ≤ δ := by linarith [min_le_left ε (R / 2)]
  have hmin_le : φ u₀ ≤ φ (r t) := hu₀_min (abs_le.mp hle_δ)
  linarith

/-- If $|r(t)| > R - \varepsilon$ eventually for every $\varepsilon > 0$ with $r(t) \in [-2, 2]$,
then $\phi(r(t)) \to 0$. -/
theorem IsSmoothBoundedConfidence.tendsto_zero_of_eventually_ge {φ : ℝ → ℝ} {R : ℝ}
    (hbc : IsSmoothBoundedConfidence φ R) {r : ℝ → ℝ}
    (hr_mem : ∀ t ≥ 0, r t ∈ Set.Icc (-2 : ℝ) 2)
    (hge : ∀ ε > 0, ∀ᶠ t in atTop, R - ε < |r t|) :
    Tendsto (fun t => φ (r t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have huc : UniformContinuousOn φ (Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hbc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hge δ hδ_pos)
  refine ⟨max T₁ 0, fun t ht => ?_⟩
  have hrt : r t ∈ Set.Icc (-2 : ℝ) 2 := hr_mem t (le_trans (le_max_right T₁ 0) ht)
  have habs : R - δ < |r t| := hT₁ t (le_trans (le_max_left T₁ 0) ht)
  by_cases hR : R ≤ |r t|
  · rw [hbc.zero_of_abs_ge (r t) hrt hR, dist_self]; exact hη
  · push Not at hR
    rcases lt_or_ge (r t) 0 with hneg | hnonneg
    · have hmR : -R ∈ Set.Icc (-2 : ℝ) 2 :=
        ⟨by linarith [hbc.radius_lt_two], by linarith [hbc.radius_pos]⟩
      rw [← hbc.zero_of_abs_ge (-R) hmR (by rw [abs_neg, abs_of_pos hbc.radius_pos])]
      refine hδ (r t) hrt (-R) hmR ?_
      rw [Real.dist_eq, abs_lt]; rw [abs_of_neg hneg] at habs hR
      exact ⟨by linarith, by linarith⟩
    · have hpR : R ∈ Set.Icc (-2 : ℝ) 2 :=
        ⟨by linarith [hbc.radius_pos], le_of_lt hbc.radius_lt_two⟩
      rw [← hbc.zero_of_abs_ge R hpR (by rw [abs_of_pos hbc.radius_pos])]
      refine hδ (r t) hrt R hpR ?_
      rw [Real.dist_eq, abs_lt]; rw [abs_of_nonneg hnonneg] at habs hR
      exact ⟨by linarith, by linarith⟩

/-- A population $x \in \mathbb{R}^N$ forms an $R$-chain if, when ordered by opinion, the
distance between each pair of adjacent individuals is strictly less than $R$
(Definition 4.2, `main.tex:369-371`). -/
def IsRChain (R : ℝ) {N : ℕ} (x : Fin N → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin N), Monotone (x ∘ σ) ∧
    ∀ k (hk : k + 1 < N), x (σ ⟨k + 1, hk⟩) - x (σ ⟨k, Nat.lt_of_succ_lt hk⟩) < R

/-- Subset version of Definition 4.2: the individuals in `S` form an $R$-chain. -/
def IsRChainOn (R : ℝ) {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) : Prop :=
  ∃ (m : ℕ) (e : Fin m ≃ S), Monotone (fun k => x (e k)) ∧
    ∀ k (hk : k + 1 < m), x (e ⟨k + 1, hk⟩) - x (e ⟨k, Nat.lt_of_succ_lt hk⟩) < R

theorem isRChain_iff (R : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    IsRChain R x ↔ ∃ σ : Equiv.Perm (Fin N), Monotone (x ∘ σ) ∧
      ∀ k (hk : k + 1 < N), x (σ ⟨k + 1, hk⟩) - x (σ ⟨k, Nat.lt_of_succ_lt hk⟩) < R :=
  Iff.rfl

theorem isRChainOn_iff (R : ℝ) {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) :
    IsRChainOn R S x ↔ ∃ (m : ℕ) (e : Fin m ≃ S), Monotone (fun k => x (e k)) ∧
      ∀ k (hk : k + 1 < m), x (e ⟨k + 1, hk⟩) - x (e ⟨k, Nat.lt_of_succ_lt hk⟩) < R :=
  Iff.rfl

/-- `IsRChainOn R Finset.univ x` is equivalent to `IsRChain R x`. -/
theorem isRChainOn_univ_iff (R : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    IsRChainOn R Finset.univ x ↔ IsRChain R x := by
  let uEquiv : ↥(Finset.univ : Finset (Fin N)) ≃ Fin N :=
    ⟨fun a => a.1, fun a => ⟨a, Finset.mem_univ a⟩, fun _ => rfl, fun _ => rfl⟩
  constructor
  · rintro ⟨m, e, hmono, hgap⟩
    have hm : m = N := by simpa using Fintype.card_congr e
    subst hm
    exact ⟨e.trans uEquiv, fun a b hab => hmono hab, hgap⟩
  · rintro ⟨σ, hmono, hgap⟩
    exact ⟨N, σ.trans uEquiv.symm, fun a b hab => hmono hab, hgap⟩

/-- A subset `S` partitioned into nonempty `S₁` and `S₂` separated by a gap of at least $R$
cannot form an $R$-chain. -/
theorem not_isRChainOn_of_gap {R : ℝ} (hR : 0 < R) {N : ℕ} {S S₁ S₂ : Finset (Fin N)}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hunion : S₁ ∪ S₂ = S)
    {x : Fin N → ℝ} (hgap : ∀ i ∈ S₁, ∀ j ∈ S₂, R ≤ x j - x i) :
    ¬ IsRChainOn R S x := by
  rintro ⟨m, e, hmono, hadj⟩
  obtain ⟨i₀, hi₀⟩ := hS₁; obtain ⟨j₀, hj₀⟩ := hS₂
  have hi₀S : i₀ ∈ S := hunion ▸ Finset.mem_union_left _ hi₀
  have hj₀S : j₀ ∈ S := hunion ▸ Finset.mem_union_right _ hj₀
  let P : Fin m → Prop := fun k => (e k).1 ∈ S₂
  classical
  have hj_mem_filt : e.symm ⟨j₀, hj₀S⟩ ∈ Finset.univ.filter P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [P] using hj₀⟩
  let k₁ : Fin m := (Finset.univ.filter P).min' ⟨_, hj_mem_filt⟩
  have hk₁_mem : (e k₁).1 ∈ S₂ :=
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter P) _)).2
  have hk₁_min : ∀ k : Fin m, (e k).1 ∈ S₂ → k₁ ≤ k := fun k hk =>
    Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have hk₁_pos : 0 < k₁.1 := by
    by_contra h0
    have hk₁_le : k₁ ≤ e.symm ⟨i₀, hi₀S⟩ :=
      Fin.le_def.mpr (by have : k₁.1 = 0 := Nat.eq_zero_of_not_pos h0; omega)
    have ha_le : x (e k₁) ≤ x (e (e.symm ⟨i₀, hi₀S⟩)) := hmono hk₁_le
    simp only [Equiv.apply_symm_apply] at ha_le
    linarith [hgap i₀ hi₀ (e k₁).1 hk₁_mem]
  have hk_lt : (k₁.1 - 1) + 1 < m := by omega
  let k₀ : Fin m := ⟨k₁.1 - 1, Nat.lt_of_succ_lt hk_lt⟩
  have hk₀_not_S₂ : (e k₀).1 ∉ S₂ := fun hmem => by
    have hle := hk₁_min k₀ hmem; change k₁.1 ≤ k₁.1 - 1 at hle; omega
  have hk₀_S₁ : (e k₀).1 ∈ S₁ :=
    (Finset.mem_union.mp (hunion.symm ▸ (e k₀).2)).resolve_right hk₀_not_S₂
  have hk₁_eq : (⟨(k₁.1 - 1) + 1, hk_lt⟩ : Fin m) = k₁ := by ext; dsimp; omega
  have hstep := hadj (k₁.1 - 1) hk_lt
  rw [hk₁_eq] at hstep
  linarith [hgap (e k₀).1 hk₀_S₁ (e k₁).1 hk₁_mem]

/-- If `S` is not an $R$-chain, it admits a disjoint partition `S₁ ∪ S₂ = S` separated by an
opinion gap of at least $R$. -/
theorem exists_gap_of_not_isRChainOn {R : ℝ} {N : ℕ} {S : Finset (Fin N)}
    {x : Fin N → ℝ} (hnot : ¬ IsRChainOn R S x) :
    ∃ S₁ S₂ : Finset (Fin N), S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧
      ∀ i ∈ S₁, ∀ j ∈ S₂, R ≤ x j - x i := by
  let m := S.card
  let emb : Fin m ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let e : Fin m ≃ S := (Tuple.sort (fun k => x (emb k))).trans emb
  have hmono : Monotone (fun k => x (e k)) := Tuple.monotone_sort (fun k => x (emb k))
  have hex : ∃ k : ℕ, ∃ hk : k + 1 < m,
      R ≤ x (e ⟨k + 1, hk⟩) - x (e ⟨k, Nat.lt_of_succ_lt hk⟩) := by
    by_contra hall; push Not at hall; exact hnot ⟨m, e, hmono, hall⟩
  obtain ⟨k, hk, hgap⟩ := hex
  classical
  let S₁ := (Finset.univ.filter fun a : Fin m => a.1 ≤ k).image (fun a => (e a).1)
  let S₂ := (Finset.univ.filter fun a : Fin m => k < a.1).image (fun a => (e a).1)
  refine ⟨S₁, S₂,
    ⟨_, Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_succ_lt hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩,
    ⟨_, Finset.mem_image.mpr ⟨⟨k + 1, hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self k⟩, rfl⟩⟩, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    rintro i hi₁ hi₂
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi₁
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hi₂
    have hab : a = b := e.injective (Subtype.ext heq.symm)
    have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
  · ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨?_, fun hiS => ?_⟩
    · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact (e a).2
    · rcases le_or_gt (e.symm ⟨i, hiS⟩).1 k with hle | hgt
      · exact Or.inl ⟨_, hle, by simp⟩
      · exact Or.inr ⟨_, hgt, by simp⟩
  · intro i hi₁ j hi₂
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi₂
    exact le_trans hgap (sub_le_sub
      (hmono (Nat.succ_le_of_lt (Finset.mem_filter.mp hb).2))
      (hmono (Finset.mem_filter.mp ha).2))

private lemma partition_deriv_diff_le {N : ℕ} {φ : ℝ → ℝ} {R : ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hbc : IsSmoothBoundedConfidence φ R)
    {Lφ : NNReal} (hLφ : LipschitzOnWith Lφ φ (Set.Icc (-2 : ℝ) 2))
    {S S₁ S₂ : Finset (Fin N)}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hunion : S₁ ∪ S₂ = S)
    {s : ℝ} (hs0 : 0 ≤ s) (hiso : ∀ i ∈ S, ∀ j ∉ S, R ≤ |x s j - x s i|)
    {i₀ j₀ : Fin N} (hi₀ : i₀ ∈ S₁) (hj₀ : j₀ ∈ S₂)
    (hi₀_max : x s i₀ = S₁.sup' hS₁ (fun i => x s i))
    (hj₀_min : x s j₀ = S₂.inf' hS₂ (fun j => x s j)) :
    (1 / degree (w s) i₀) * ∑ j : Fin N, w s i₀ j * φ (x s j - x s i₀) * (x s j - x s i₀) -
      (1 / degree (w s) j₀) * ∑ j : Fin N, w s j₀ j * φ (x s j - x s j₀) * (x s j - x s j₀) ≤
      4 * (N : ℝ) * (Lφ : ℝ) *
        max 0 (R - (S₂.inf' hS₂ (fun j => x s j) - S₁.sup' hS₁ (fun i => x s i))) := by
  set y : ℝ := max 0 (R - (S₂.inf' hS₂ (fun j => x s j) - S₁.sup' hS₁ (fun i => x s i)))
  have hy_nn : 0 ≤ y := le_max_left 0 _
  have hφ_cross : ∀ a ∈ S₁, ∀ b ∈ S₂, φ (x s b - x s a) ≤ (Lφ : ℝ) * y := by
    intro a ha b hb
    have hdiff_ab := htraj.opinion_diff_mem_Icc hs0 a b
    by_cases hR_le : R ≤ |x s b - x s a|
    · rw [hbc.zero_of_abs_ge _ hdiff_ab hR_le]; positivity
    · push Not at hR_le
      have hR_mem : R ∈ Set.Icc (-2 : ℝ) 2 :=
        ⟨by linarith [hbc.radius_pos], le_of_lt hbc.radius_lt_two⟩
      have hdist := hLφ.dist_le_mul _ hdiff_ab _ hR_mem
      rw [hbc.zero_of_abs_ge R hR_mem (by rw [abs_of_pos hbc.radius_pos]),
        Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hbc.nonneg hdiff_ab)] at hdist
      have hlt_R : x s b - x s a < R := lt_of_le_of_lt (le_abs_self _) hR_le
      rw [abs_of_neg (sub_neg.mpr hlt_R), neg_sub] at hdist
      have hle_y : R - (x s b - x s a) ≤ y := le_trans (by
        have := Finset.le_sup' (fun i => x s i) ha
        have := Finset.inf'_le (fun j => x s j) hb
        linarith) (le_max_right 0 _)
      exact hdist.trans (mul_le_mul_of_nonneg_left hle_y (NNReal.coe_nonneg Lφ))
  have hdi₀_le : (1 / degree (w s) i₀) *
      ∑ j : Fin N, w s i₀ j * φ (x s j - x s i₀) * (x s j - x s i₀) ≤
      2 * (N : ℝ) * (Lφ : ℝ) * y := by
    have hdeg₀ := degree_pos (htraj.weight_mem_box s hs0) (htraj.diag_eq_one s hs0) i₀
    have hinv_le : 1 / degree (w s) i₀ ≤ 1 := by
      rw [div_le_one hdeg₀]
      exact degree_ge_one (htraj.weight_mem_box s hs0) (htraj.diag_eq_one s hs0) i₀
    have hsum_le : ∑ j : Fin N, w s i₀ j * φ (x s j - x s i₀) * (x s j - x s i₀) ≤
        ∑ _j : Fin N, 2 * (Lφ : ℝ) * y := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hw := htraj.weight_mem_box s hs0 i₀ j
      have hd := htraj.opinion_diff_mem_Icc hs0 i₀ j
      by_cases hjS : j ∈ S
      · rw [← hunion, Finset.mem_union] at hjS
        rcases hjS with hj₁ | hj₂
        · have hle0 : x s j - x s i₀ ≤ 0 := by
            linarith [Finset.le_sup' (fun i => x s i) hj₁, hi₀_max]
          have hnp := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw.1 (hbc.nonneg hd)) hle0
          have hrhs : 0 ≤ 2 * (Lφ : ℝ) * y := by positivity
          linarith
        · by_cases hneg_d : x s j - x s i₀ ≤ 0
          · have hnp := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw.1 (hbc.nonneg hd)) hneg_d
            have hrhs : 0 ≤ 2 * (Lφ : ℝ) * y := by positivity
            linarith
          · have hφ_le := hφ_cross i₀ hi₀ j hj₂
            have hφ_nn := hbc.nonneg hd
            have hdiff_nn : 0 ≤ x s j - x s i₀ := le_of_lt (not_le.mp hneg_d)
            calc w s i₀ j * φ (x s j - x s i₀) * (x s j - x s i₀)
                ≤ 1 * ((Lφ : ℝ) * y) * 2 := by
                  gcongr
                  · exact hw.2
                  · exact hd.2
              _ = 2 * (Lφ : ℝ) * y := by ring
      · rw [hbc.zero_of_abs_ge _ hd (hiso i₀ (hunion ▸ Finset.mem_union_left _ hi₀) j hjS)]
        simp only [mul_zero, zero_mul]; positivity
    have hinv_nn : 0 ≤ 1 / degree (w s) i₀ := one_div_nonneg.mpr hdeg₀.le
    have hrhs_nn : 0 ≤ ∑ _j : Fin N, 2 * (Lφ : ℝ) * y := by positivity
    calc (1 / degree (w s) i₀) *
          ∑ j : Fin N, w s i₀ j * φ (x s j - x s i₀) * (x s j - x s i₀)
        ≤ 1 * ∑ _j : Fin N, 2 * (Lφ : ℝ) * y := by
          nlinarith [mul_le_mul_of_nonneg_left hsum_le hinv_nn,
            mul_le_mul_of_nonneg_right hinv_le hrhs_nn]
      _ = 2 * (N : ℝ) * (Lφ : ℝ) * y := by simp; ring
  have hdj₀_ge : -(2 * (N : ℝ) * (Lφ : ℝ) * y) ≤
      (1 / degree (w s) j₀) *
        ∑ j : Fin N, w s j₀ j * φ (x s j - x s j₀) * (x s j - x s j₀) := by
    have hdeg₀ := degree_pos (htraj.weight_mem_box s hs0) (htraj.diag_eq_one s hs0) j₀
    have hinv_le : 1 / degree (w s) j₀ ≤ 1 := by
      rw [div_le_one hdeg₀]
      exact degree_ge_one (htraj.weight_mem_box s hs0) (htraj.diag_eq_one s hs0) j₀
    have hsum_ge : ∑ _j : Fin N, -(2 * (Lφ : ℝ) * y) ≤
        ∑ j : Fin N, w s j₀ j * φ (x s j - x s j₀) * (x s j - x s j₀) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hw := htraj.weight_mem_box s hs0 j₀ j
      have hd := htraj.opinion_diff_mem_Icc hs0 j₀ j
      by_cases hjS : j ∈ S
      · rw [← hunion, Finset.mem_union] at hjS
        rcases hjS with hj₁ | hj₂
        · have hopp := htraj.opinion_diff_mem_Icc hs0 j j₀
          have hφ_eq : φ (x s j - x s j₀) = φ (x s j₀ - x s j) := by
            have := hbc.symm (x s j₀ - x s j) hopp; simpa [neg_sub] using this
          have hφ_le : φ (x s j - x s j₀) ≤ (Lφ : ℝ) * y := hφ_eq ▸ hφ_cross j hj₁ j₀ hj₀
          have hφ_nn := hbc.nonneg hd
          have hmul1 : w s j₀ j * φ (x s j - x s j₀) ≤ (Lφ : ℝ) * y := by
            calc w s j₀ j * φ (x s j - x s j₀) ≤ 1 * ((Lφ : ℝ) * y) := by
                  gcongr; exact hw.2
              _ = (Lφ : ℝ) * y := one_mul _
          have hnn1 : 0 ≤ w s j₀ j * φ (x s j - x s j₀) := mul_nonneg hw.1 hφ_nn
          nlinarith [hd.1, hd.2]
        · have hge0 : 0 ≤ x s j - x s j₀ := by
            linarith [Finset.inf'_le (fun b => x s b) hj₂, hj₀_min]
          have hnn := mul_nonneg (mul_nonneg hw.1 (hbc.nonneg hd)) hge0
          have hrhs : 0 ≤ 2 * (Lφ : ℝ) * y := by positivity
          linarith
      · rw [hbc.zero_of_abs_ge _ hd (hiso j₀ (hunion ▸ Finset.mem_union_right _ hj₀) j hjS)]
        simp only [mul_zero, zero_mul]
        exact neg_nonpos.mpr (by positivity)
    have hsum_neg_le : ∑ _j : Fin N, -(2 * (Lφ : ℝ) * y) ≤ 0 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : 0 ≤ (N : ℝ) * (2 * (Lφ : ℝ) * y) := by positivity
      linarith
    have hinv_nn : 0 ≤ 1 / degree (w s) j₀ := one_div_nonneg.mpr hdeg₀.le
    have h1 := mul_le_mul_of_nonneg_left hsum_ge hinv_nn
    have h2 := mul_le_mul_of_nonpos_right hinv_le hsum_neg_le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
    linarith
  linarith

/-- Gap persistence within an isolated subpopulation `S` (`main.tex:373`). -/
theorem gap_persistence_within {N : ℕ} {φ : ℝ → ℝ} {R : ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hbc : IsSmoothBoundedConfidence φ R)
    {S S₁ S₂ : Finset (Fin N)}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hunion : S₁ ∪ S₂ = S)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hiso : ∀ t ≥ t₀, ∀ i ∈ S, ∀ j ∉ S, R ≤ |x t j - x t i|)
    (hgap₀ : ∀ i ∈ S₁, ∀ j ∈ S₂, R ≤ x t₀ j - x t₀ i) :
    ∀ t ≥ t₀, ∀ i ∈ S₁, ∀ j ∈ S₂, R ≤ x t j - x t i ∧ φ (x t j - x t i) = 0 := by
  obtain ⟨Lφ, hLφ⟩ := hstd.phi_lipschitz
  let max₁ : ℝ → ℝ := fun t => S₁.sup' hS₁ (fun i => x t i)
  let min₂ : ℝ → ℝ := fun t => S₂.inf' hS₂ (fun j => x t j)
  let y : ℝ → ℝ := fun t => max 0 (R - (min₂ t - max₁ t))
  have hcont_max₁ : ContinuousOn max₁ (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.finset_sup'_apply hS₁ fun i _ =>
      continuousOn_iff_continuous_domRestrict.mp (htraj.continuousOn_opinion i)
  have hcont_min₂ : ContinuousOn min₂ (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.finset_inf'_apply hS₂ fun j _ =>
      continuousOn_iff_continuous_domRestrict.mp (htraj.continuousOn_opinion j)
  have hcont_y : ContinuousOn y (Set.Ici 0) :=
    ContinuousOn.sup continuousOn_const (continuousOn_const.sub (hcont_min₂.sub hcont_max₁))
  let K : ℝ := 4 * (N : ℝ) * (Lφ : ℝ)
  have hy_bound : ∀ t ≥ t₀, y t ≤ 0 := by
    intro t ht
    have hy₀ : y t₀ = 0 := by
      dsimp [y]; rw [max_eq_left_iff, sub_nonpos]
      have hle : R + max₁ t₀ ≤ min₂ t₀ :=
        Finset.le_inf' hS₂ (fun b => x t₀ b) fun j hj => by
          obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hS₁ (fun i => x t₀ i)
          change R + S₁.sup' hS₁ (fun a => x t₀ a) ≤ x t₀ j
          rw [hmax]
          linarith [hgap₀ i hi j hj]
      linarith
    have hliminf : ∀ s ∈ Set.Ico t₀ t, ∀ r : ℝ, K * y s < r →
        ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (y z - y s) < r := by
      intro s hs r hr
      have hs0 : 0 ≤ s := le_trans ht₀ hs.1
      obtain ⟨u, _, hu_gt, hu_tendsto⟩ := exists_seq_strictAnti_tendsto s
      have h_ex₁ : ∀ k, ∃ i ∈ S₁, max₁ (u k) = x (u k) i := fun k => by
        obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' hS₁ (fun i => x (u k) i); exact ⟨i, hi, h⟩
      have h_ex₂ : ∀ k, ∃ j ∈ S₂, min₂ (u k) = x (u k) j := fun k => by
        obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' hS₂ (fun j => x (u k) j); exact ⟨j, hj, h⟩
      choose idx₁ hidx₁_mem hidx₁_eq using h_ex₁
      choose idx₂ hidx₂_mem hidx₂_eq using h_ex₂
      obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx₁
      obtain ⟨j₀, hj₀_inf⟩ := Finite.exists_infinite_fiber (fun k : idx₁ ⁻¹' {i₀} => idx₂ k.1)
      have hfreq₁₂ : ∃ᶠ k in atTop, idx₁ k = i₀ ∧ idx₂ k = j₀ := by
        rw [Filter.frequently_atTop]; intro N₀
        have hinf_set : Set.Infinite {k : ℕ | idx₁ k = i₀ ∧ idx₂ k = j₀} := by
          have hsub_inf : Set.Infinite ((fun k : idx₁ ⁻¹' {i₀} => idx₂ k.1) ⁻¹' {j₀}) :=
            Set.infinite_coe_iff.mp hj₀_inf
          refine (hsub_inf.image (f := Subtype.val) (fun a _ b _ h => Subtype.ext h)).mono ?_
          rintro _ ⟨⟨k, hk₁⟩, hk₂, rfl⟩; exact ⟨hk₁, hk₂⟩
        obtain ⟨k, hk_mem, hk_ge⟩ := hinf_set.exists_gt N₀; exact ⟨k, le_of_lt hk_ge, hk_mem⟩
      obtain ⟨kw, hkw₁, hkw₂⟩ := hfreq₁₂.exists
      have hi₀_max : x s i₀ = max₁ s :=
        tendsto_nhds_unique_of_frequently_eq
          ((htraj.hasDerivAt_opinion s hs0 i₀).continuousAt.tendsto.comp hu_tendsto)
          ((hcont_max₁.continuousWithinAt hs0).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
              (Eventually.of_forall fun k => le_trans hs0 (le_of_lt (hu_gt k)))))
          (hfreq₁₂.mono fun k ⟨hk, _⟩ => by change x (u k) i₀ = max₁ (u k); rw [hidx₁_eq k, hk])
      have hj₀_min : x s j₀ = min₂ s :=
        tendsto_nhds_unique_of_frequently_eq
          ((htraj.hasDerivAt_opinion s hs0 j₀).continuousAt.tendsto.comp hu_tendsto)
          ((hcont_min₂.continuousWithinAt hs0).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
              (Eventually.of_forall fun k => le_trans hs0 (le_of_lt (hu_gt k)))))
          (hfreq₁₂.mono fun k ⟨_, hk⟩ => by change x (u k) j₀ = min₂ (u k); rw [hidx₂_eq k, hk])
      set di₀ := (1 / degree (w s) i₀) *
        ∑ j : Fin N, w s i₀ j * φ (x s j - x s i₀) * (x s j - x s i₀)
      set dj₀ := (1 / degree (w s) j₀) *
        ∑ j : Fin N, w s j₀ j * φ (x s j - x s j₀) * (x s j - x s j₀)
      have hdiff_le := partition_deriv_diff_le htraj hbc hLφ hS₁ hS₂ hunion hs0 (hiso s hs.1)
        (hkw₁ ▸ hidx₁_mem kw) (hkw₂ ▸ hidx₂_mem kw) hi₀_max hj₀_min
      have hslopes : Tendsto
          (fun k => (u k - s)⁻¹ * ((R - (x (u k) j₀ - x (u k) i₀)) - (R - (x s j₀ - x s i₀))))
          atTop (𝓝 (di₀ - dj₀)) := by
        have hderiv : HasDerivAt (fun t => R - (x t j₀ - x t i₀)) (di₀ - dj₀) s := by
          convert (hasDerivAt_const s R).sub ((htraj.hasDerivAt_opinion_sum_univ hs0 j₀).sub
            (htraj.hasDerivAt_opinion_sum_univ hs0 i₀)) using 1; ring
        have hcomp := hderiv.tendsto_slope_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun k => u k - s)
            (by simpa using hu_tendsto.sub_const s)
            (Eventually.of_forall fun k => ne_of_gt (sub_pos.mpr (hu_gt k))))
        refine hcomp.congr fun k => ?_
        dsimp only [Function.comp_apply]
        rw [smul_eq_mul, add_sub_cancel]
      have hpos_r : 0 < r := lt_of_le_of_lt (mul_nonneg (by positivity) (le_max_left 0 _)) hr
      have hev_lt := hslopes.eventually (Iio_mem_nhds (lt_of_le_of_lt hdiff_le hr))
      exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Eventually.of_forall hu_gt)).frequently
        ((hfreq₁₂.and_eventually hev_lt).mono fun k ⟨⟨hk₁, hk₂⟩, hlt⟩ => by
          have hy_uk : y (u k) = max 0 (R - (x (u k) j₀ - x (u k) i₀)) := by
            dsimp [y]; rw [hidx₁_eq k, hk₁, hidx₂_eq k, hk₂]
          have hy_s : y s = max 0 (R - (x s j₀ - x s i₀)) := by dsimp [y]; rw [hi₀_max, hj₀_min]
          rw [hy_uk, hy_s]
          have hmax_le : max 0 (R - (x (u k) j₀ - x (u k) i₀)) - max 0 (R - (x s j₀ - x s i₀)) ≤
              max 0 ((R - (x (u k) j₀ - x (u k) i₀)) - (R - (x s j₀ - x s i₀))) := by
            rcases le_total 0 (R - (x (u k) j₀ - x (u k) i₀)) with h1 | h1 <;>
            rcases le_total 0 (R - (x s j₀ - x s i₀)) with h2 | h2
            · rw [max_eq_right h1, max_eq_right h2]; exact le_max_right 0 _
            · rw [max_eq_right h1, max_eq_left h2, sub_zero]
              exact le_trans (by linarith) (le_max_right 0 _)
            · rw [max_eq_left h1, max_eq_right h2, zero_sub]
              exact le_trans (by linarith) (le_max_left 0 _)
            · rw [max_eq_left h1, max_eq_left h2, sub_self]; exact le_max_left 0 _
          refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmax_le
            (inv_nonneg.mpr (le_of_lt (sub_pos.mpr (hu_gt k))))) ?_
          rcases le_total 0 ((R - (x (u k) j₀ - x (u k) i₀)) - (R - (x s j₀ - x s i₀))) with hp | hn
          · rwa [max_eq_right hp]
          · rw [max_eq_left hn, mul_zero]; exact hpos_r)
    have hgron := le_gronwallBound_of_liminf_deriv_right_le (K := K) (ε := 0)
      (hcont_y.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₀)))
      hliminf (by rw [hy₀]) (fun s _ => by simp only [add_zero, le_rfl]) t ⟨ht, le_rfl⟩
    have hzero : gronwallBound 0 K 0 (t - t₀) = 0 := by unfold gronwallBound; split_ifs <;> ring
    rwa [hzero] at hgron
  intro t ht i hi j hj
  have hy_le := hy_bound t ht
  have hmin_le : min₂ t ≤ x t j := Finset.inf'_le (fun b => x t b) hj
  have hle_max : x t i ≤ max₁ t := Finset.le_sup' (fun a => x t a) hi
  have hsub_le : R - (min₂ t - max₁ t) ≤ 0 := le_trans (le_max_right 0 _) hy_le
  have hgap_t : R ≤ x t j - x t i := by linarith
  exact ⟨hgap_t, hbc.zero_of_abs_ge _ (htraj.opinion_diff_mem_Icc (le_trans ht₀ ht) i j)
    (hgap_t.trans (le_abs_self _))⟩

/-- Persistence of opinion gaps of size $\ge R$ across the full population (`main.tex:373`). -/
theorem gap_persistence_of_boundedConfidence {N : ℕ} {φ : ℝ → ℝ} {R : ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hbc : IsSmoothBoundedConfidence φ R)
    (A : Set (Fin N)) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hgap₀ : ∀ i ∈ A, ∀ j ∈ Aᶜ, R ≤ x t₀ j - x t₀ i) :
    ∀ t ≥ t₀, ∀ i ∈ A, ∀ j ∈ Aᶜ, R ≤ x t j - x t i ∧ φ (x t j - x t i) = 0 := by
  classical
  let S₁ := Finset.univ.filter (fun i => i ∈ A)
  let S₂ := Finset.univ.filter (fun i => i ∈ Aᶜ)
  obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hAc
  have hres := gap_persistence_within htraj hstd hbc
    ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
    ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀⟩⟩
    (by ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      Set.mem_compl_iff, true_and]; tauto)
    ht₀
    (fun _ _ _ _ j hj => absurd (Finset.mem_univ j) hj)
    (fun i hi j hj => hgap₀ i (Finset.mem_filter.mp hi).2 j (Finset.mem_filter.mp hj).2)
  intro t ht i hi j hj
  exact hres t ht i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

end

end Papers.arxiv_2602_03738
