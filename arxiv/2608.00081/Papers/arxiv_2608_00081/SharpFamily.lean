module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform-Ball Inclusion, Spread Bounds, and Sharp-Family Inequality (`arXiv:2608.00081v1`)

This module establishes the geometric nonvacuity neighborhood around the uniform law, the derived
extremal-atom spread bound, and the properties of the one-parameter sharp boundary family for
Alexey Yashunsky and Dmitrii Tabalin, *Value distributions for read-once polynomials on finite
fields* (`arXiv:2608.00081v1`), under standard Lean axioms.

## Main Declarations

* `mem_body_of_norm_sub_uniformLaw_lt`, `mem_body_of_norm_sub_uniformLaw_lt_fractionRadius`,
  `body_mem_nhdsWithin_probSimplex`, and `uniformLaw_mem_interior_body_subtype`: any probability
  law within sup-norm distance `uniformSlack (card Q) / 2` of `uniformLaw Q` lies in `body Q`,
  making `uniformLaw Q` a relative-interior point of `body Q` in `probSimplex Q`.
* `spread_le_pow_of_mem_body` and `mem_body_iff_spread_of_card_eq_three`: every member of
  `body Q` satisfies `largestAtom μ - smallestAtom μ ≤ (1 - secondLargestAtom μ) ^ card Q`, which
  characterizes `body Q` when `card Q = 3`.
* `sharpProfile_mem_probSimplex`, `sharpProfile_mem_body_of_le_sharpComp`,
  `smallestAtom_sharpProfile_eq_psi_secondLargestAtom`, `psi_sharpComp_le_psi`,
  `min_self_sharpComp_le_capRoot`, and `psi_le_psi_of_le_and_le_sharpComp`: simplex and boundary
  properties of `sharpProfile`, the sharp-family inequality for `sharpComp`, and its
  cap-monotonicity consequences.

## Source Correspondence

* `sec:introduction` (`all_q_standalone.tex:207-212`): `spread_le_pow_of_mem_body`,
  `mem_body_iff_spread_of_card_eq_three`.
* `prop:B-interior` (`all_q_standalone.tex:515-525`): `mem_body_of_norm_sub_uniformLaw_lt`,
  `mem_body_of_norm_sub_uniformLaw_lt_fractionRadius`, `body_mem_nhdsWithin_probSimplex`,
  `uniformLaw_mem_interior_body_subtype`.
* `lem:sharp-family`, `eq:SF` (`all_q_standalone.tex:598-627`): `sharpProfile_mem_probSimplex`,
  `sharpProfile_mem_body_of_le_sharpComp`, `psi_sharpComp_le_psi`,
  `psi_le_psi_of_le_and_le_sharpComp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Uniform-ball inclusion and relative interior -/

private lemma psi_le_add_abs_sub {k : ℕ} (hk : 2 ≤ k) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    psi k s ≤ psi k t + |s - t| := by
  have htan := psi_le_add_psiDeriv hk hs ht
  have hmul : psiDeriv k t * (s - t) ≤ |s - t| := by
    calc
      psiDeriv k t * (s - t) ≤ |psiDeriv k t * (s - t)| := le_abs_self _
      _ = |psiDeriv k t| * |s - t| := abs_mul _ _
      _ ≤ 1 * |s - t| :=
        mul_le_mul_of_nonneg_right (abs_psiDeriv_le_one hk ht) (abs_nonneg _)
      _ = |s - t| := one_mul _
  linarith

/-- Every probability vector on `Q` within sup-norm distance `uniformSlack (card Q) / 2` of the
uniform law belongs to `body Q`. -/
theorem mem_body_of_norm_sub_uniformLaw_lt {Q : Type*} [Fintype Q]
    (hk : 2 ≤ Fintype.card Q) {p : Q → ℝ} (hp : p ∈ probSimplex Q)
    (hnorm : ‖p - uniformLaw Q‖ < uniformSlack (Fintype.card Q) / 2) :
    p ∈ body Q := by
  set k := Fintype.card Q
  set ε := ‖p - uniformLaw Q‖
  have hne : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  have hcoord : ∀ x : Q, |p x - 1 / (k : ℝ)| ≤ ε := by
    intro x
    have hx := norm_le_pi_norm (p - uniformLaw Q) x
    simpa [Real.norm_eq_abs, Pi.sub_apply, uniformLaw_apply, one_div, ε] using hx
  have hmin : 1 / (k : ℝ) - ε ≤ smallestAtom p := by
    rw [le_smallestAtom_iff]
    intro x
    linarith [(abs_le.mp (hcoord x)).1]
  have hsec_abs : |secondLargestAtom p - 1 / (k : ℝ)| ≤ ε := by
    obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms p
    rw [secondLargestAtom_eq_sortedAtoms p hk, hσ]
    exact hcoord (σ ⟨1, hk⟩)
  have hu_mem : 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact ⟨by positivity, div_le_one_of_le₀ hk1 (by positivity)⟩
  have hpsi : psi k (secondLargestAtom p) ≤ psi k (1 / (k : ℝ)) + ε :=
    (psi_le_add_abs_sub hk (secondLargestAtom_mem_Icc hp) hu_mem).trans (by linarith)
  have hslack := uniformSlack_def k
  rw [mem_body_iff]
  exact ⟨hp, by linarith⟩

/-- Every probability vector on `Q` within sup-norm distance `fractionRadius (card Q)` of the
uniform law belongs to `body Q`. -/
theorem mem_body_of_norm_sub_uniformLaw_lt_fractionRadius {Q : Type*} [Fintype Q]
    (hk : 2 ≤ Fintype.card Q) {p : Q → ℝ} (hp : p ∈ probSimplex Q)
    (hnorm : ‖p - uniformLaw Q‖ < fractionRadius (Fintype.card Q)) :
    p ∈ body Q := by
  rw [fractionRadius_eq_half_uniformSlack hk] at hnorm
  exact mem_body_of_norm_sub_uniformLaw_lt hk hp hnorm

/-- The invariant body `body Q` is a relative neighborhood of `uniformLaw Q` inside
`probSimplex Q`. -/
theorem body_mem_nhdsWithin_probSimplex {Q : Type*} [Fintype Q]
    (hk : 2 ≤ Fintype.card Q) :
    body Q ∈ nhdsWithin (uniformLaw Q) (probSimplex Q) := by
  rw [Metric.mem_nhdsWithin_iff]
  refine ⟨uniformSlack (Fintype.card Q) / 2, half_pos (uniformSlack_pos hk), ?_⟩
  rintro p ⟨hball, hp⟩
  rw [Metric.mem_ball, dist_eq_norm] at hball
  exact mem_body_of_norm_sub_uniformLaw_lt hk hp hball

/-- The uniform law lies in the topological interior of `{p : probSimplex Q | p.1 ∈ body Q}` in
the subspace topology on `probSimplex Q`. -/
theorem uniformLaw_mem_interior_body_subtype {Q : Type*} [Fintype Q]
    (hk : 2 ≤ Fintype.card Q) :
    (⟨uniformLaw Q, mem_probSimplex_of_mem_body (uniformLaw_mem_body hk)⟩ : probSimplex Q) ∈
      interior {p : probSimplex Q | p.1 ∈ body Q} := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨uniformSlack (Fintype.card Q) / 2, half_pos (uniformSlack_pos hk), ?_⟩
  intro p hp
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hp
  exact mem_body_of_norm_sub_uniformLaw_lt hk p.2 hp

/-! ## Derived extremal-atom spread inequality -/

private lemma largestAtom_add_secondLargestAtom_add_mul_smallestAtom_le_one
    {Q : Type*} [Fintype Q] {μ : Q → ℝ}
    (hk : 2 ≤ Fintype.card Q) (hμ : μ ∈ probSimplex Q) :
    largestAtom μ + secondLargestAtom μ +
      ((Fintype.card Q : ℝ) - 2) * smallestAtom μ ≤ 1 := by
  set k := Fintype.card Q
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, hk⟩
  have hi_ne : i₀ ≠ i₁ := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp [i₀, i₁] at hval
    omega
  let S : Finset (Fin k) := {i₀, i₁}
  have hcardSc : Sᶜ.card = k - 2 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hi_ne]
  have hsum_split : ∑ i ∈ S, sortedAtoms μ i + ∑ i ∈ Sᶜ, sortedAtoms μ i = 1 := by
    rw [Finset.sum_add_sum_compl, sum_sortedAtoms, (mem_probSimplex_iff.mp hμ).2]
  have hsum_S : ∑ i ∈ S, sortedAtoms μ i = largestAtom μ + secondLargestAtom μ := by
    rw [Finset.sum_pair hi_ne, ← largestAtom_eq_sortedAtoms μ (by omega),
      ← secondLargestAtom_eq_sortedAtoms μ hk]
  have hlow : ∀ i ∈ Sᶜ, smallestAtom μ ≤ sortedAtoms μ i := by
    intro i _
    obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
    simpa [hσ] using smallestAtom_le μ (σ i)
  have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub hk, Nat.cast_ofNat]
  have hsum_Sc : ((k : ℝ) - 2) * smallestAtom μ ≤ ∑ i ∈ Sᶜ, sortedAtoms μ i := by
    calc
      ((k : ℝ) - 2) * smallestAtom μ = (Sᶜ.card : ℝ) * smallestAtom μ := by
        rw [hcardSc, hcast]
      _ = ∑ _ ∈ Sᶜ, smallestAtom μ := by simp
      _ ≤ ∑ i ∈ Sᶜ, sortedAtoms μ i := Finset.sum_le_sum hlow
  linarith

/-- Every probability distribution in `body Q` satisfies the extremal-atom spread bound
`largestAtom μ - smallestAtom μ ≤ (1 - secondLargestAtom μ) ^ card Q`. -/
theorem spread_le_pow_of_mem_body {Q : Type*} [Fintype Q] {μ : Q → ℝ}
    (hk : 2 ≤ Fintype.card Q) (hμ : μ ∈ body Q) :
    largestAtom μ - smallestAtom μ ≤
      (1 - secondLargestAtom μ) ^ Fintype.card Q := by
  rcases mem_body_iff.mp hμ with ⟨hprob, hbody⟩
  have hsum := largestAtom_add_secondLargestAtom_add_mul_smallestAtom_le_one hk hprob
  have hk1_nonneg : 0 ≤ (Fintype.card Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card Q : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hmul :
      ((Fintype.card Q : ℝ) - 1) * psi (Fintype.card Q) (secondLargestAtom μ) ≤
        ((Fintype.card Q : ℝ) - 1) * smallestAtom μ :=
    mul_le_mul_of_nonneg_left hbody hk1_nonneg
  have hid := one_sub_sub_mul_psi hk (secondLargestAtom μ)
  linarith

/-- On a three-element carrier, membership in `body Q` is equivalent to belonging to
`probSimplex Q` and satisfying
`largestAtom μ - smallestAtom μ ≤ (largestAtom μ + smallestAtom μ) ^ 3`. -/
theorem mem_body_iff_spread_of_card_eq_three {Q : Type*} [Fintype Q]
    (hk : Fintype.card Q = 3) {μ : Q → ℝ} :
    μ ∈ body Q ↔
      μ ∈ probSimplex Q ∧
        largestAtom μ - smallestAtom μ ≤ (largestAtom μ + smallestAtom μ) ^ 3 := by
  rw [mem_body_iff]
  refine and_congr_right fun hprob ↦ ?_
  have hsum_atoms : largestAtom μ + secondLargestAtom μ + smallestAtom μ = 1 := by
    have htot : ∑ i : Fin (Fintype.card Q), sortedAtoms μ i = 1 := by
      rw [sum_sortedAtoms, (mem_probSimplex_iff.mp hprob).2]
    let e : Fin 3 ≃ Fin (Fintype.card Q) := finCongr hk.symm
    have htot3 : ∑ j : Fin 3, sortedAtoms μ (e j) = 1 := by
      simpa using (e.sum_comp (sortedAtoms μ)).trans htot
    rw [Fin.sum_univ_three] at htot3
    have h0 : sortedAtoms μ (e 0) = largestAtom μ := by
      rw [largestAtom_eq_sortedAtoms μ (by omega)]
      rfl
    have h1 : sortedAtoms μ (e 1) = secondLargestAtom μ := by
      rw [secondLargestAtom_eq_sortedAtoms μ (by omega)]
      rfl
    have h2 : sortedAtoms μ (e 2) = smallestAtom μ := by
      rw [smallestAtom_eq_sortedAtoms μ (by omega)]
      congr 1
      ext
      simp [e, hk]
    linarith
  rw [hk, psi_eq]
  have hmid : 1 - secondLargestAtom μ = largestAtom μ + smallestAtom μ := by linarith
  rw [hmid]
  norm_num
  constructor <;> intro h <;> linarith

/-! ## Cap-complement bounds and sharp boundary profiles -/

/-- For `2 ≤ k`, `sharpComp k` maps `[0, 1]` into `[0, 1]`. -/
theorem sharpComp_mem_Icc {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    sharpComp k t ∈ Set.Icc 0 1 := by
  have h0 : sharpComp k t ≤ sharpComp k 0 :=
    antitoneOn_sharpComp hk ⟨le_rfl, zero_le_one⟩ ht ht.1
  have h1 : sharpComp k 1 ≤ sharpComp k t :=
    antitoneOn_sharpComp hk ht ⟨zero_le_one, le_rfl⟩ ht.2
  rw [sharpComp_zero] at h0
  rw [sharpComp_one (by omega)] at h1
  exact ⟨h1, h0⟩

/-- On `[0, 1]`, `t ≤ sharpComp k t` holds if and only if `t ≤ capRoot k`. -/
theorem le_sharpComp_iff_le_capRoot {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    t ≤ sharpComp k t ↔ t ≤ capRoot k := by
  rw [le_capRoot_iff hk ht]
  have hsum := capFunc_add_sharpComp k t
  constructor <;> intro h <;> linarith

/-- On `[0, 1]`, `sharpComp k t ≤ t` holds if and only if `capRoot k ≤ t`. -/
theorem sharpComp_le_iff_capRoot_le {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    sharpComp k t ≤ t ↔ capRoot k ≤ t := by
  rw [capRoot_le_iff hk ht]
  have hsum := capFunc_add_sharpComp k t
  constructor <;> intro h <;> linarith

/-- Above the cap point `capRoot k`, `sharpComp k t` is bounded above by `capRoot k`. -/
theorem sharpComp_le_capRoot_of_capRoot_le {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hcap : capRoot k ≤ t) :
    sharpComp k t ≤ capRoot k :=
  (antitoneOn_sharpComp hk (capRoot_mem_Icc k) ht hcap).trans_eq (sharpComp_capRoot hk)

/-- For every `t ∈ [0, 1]`, `min t (sharpComp k t)` is at most `capRoot k`. -/
theorem min_self_sharpComp_le_capRoot {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    min t (sharpComp k t) ≤ capRoot k := by
  rcases le_total t (capRoot k) with hle | hge
  · exact (min_le_left t _).trans hle
  · exact (min_le_right t _).trans (sharpComp_le_capRoot_of_capRoot_le hk ht hge)

/-- For `2 ≤ k` and `u ∈ [0, 1]`, `sharpProfile k u` belongs to `probSimplex (Fin k)`. -/
theorem sharpProfile_mem_probSimplex {k : ℕ} (hk : 2 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) :
    sharpProfile k u ∈ probSimplex (Fin k) := by
  have h1u : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
  rw [mem_probSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi, sharpProfile_mk_zero]
      exact h1u.1
    · by_cases h1 : i.1 = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hi, sharpProfile_mk_one_eq_sharpComp hk]
        exact (sharpComp_mem_Icc hk h1u).1
      · rw [sharpProfile_eq_psi_of_two_le u (by omega)]
        exact psi_nonneg hk h1u
  · let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, hk⟩
    have hi_ne : i₀ ≠ i₁ := by
      intro h
      have hval := congr_arg Fin.val h
      dsimp [i₀, i₁] at hval
      omega
    let S : Finset (Fin k) := {i₀, i₁}
    have hcardSc : Sᶜ.card = k - 2 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hi_ne]
    have hsum_S : ∑ i ∈ S, sharpProfile k u i = (1 - u) + sharpComp k (1 - u) := by
      rw [Finset.sum_pair hi_ne, sharpProfile_mk_zero, sharpProfile_mk_one_eq_sharpComp hk]
    have hSc_eq : ∀ i ∈ Sᶜ, sharpProfile k u i = psi k (1 - u) := by
      intro i hi
      simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
      have h1 : i.1 ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
      exact sharpProfile_eq_psi_of_two_le u (by omega)
    have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub hk, Nat.cast_ofNat]
    have hsum_Sc : ∑ i ∈ Sᶜ, sharpProfile k u i = ((k : ℝ) - 2) * psi k (1 - u) := by
      rw [Finset.sum_congr rfl hSc_eq, Finset.sum_const, nsmul_eq_mul, hcardSc, hcast]
    rw [← Finset.sum_add_sum_compl S, hsum_S, hsum_Sc, sharpComp_eq]
    ring

/-- When `1 - u ≤ sharpComp k (1 - u)`, the largest atom of `sharpProfile k u` is
`sharpComp k (1 - u)`. -/
theorem largestAtom_sharpProfile_of_le_sharpComp {k : ℕ} (hk : 2 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hle : 1 - u ≤ sharpComp k (1 - u)) :
    largestAtom (sharpProfile k u) = sharpComp k (1 - u) := by
  have h1u : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
  have hne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · rw [largestAtom_le_iff]
    intro i
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      simpa [hi] using hle
    · by_cases h1 : i.1 = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hi, sharpProfile_mk_one_eq_sharpComp hk]
      · rw [sharpProfile_eq_psi_of_two_le u (by omega)]
        exact (psi_le_self hk h1u).trans hle
  · simpa [sharpProfile_mk_one_eq_sharpComp hk] using
      le_largestAtom (sharpProfile k u) ⟨1, hk⟩

/-- When `1 - u ≤ sharpComp k (1 - u)`, the second-largest atom of `sharpProfile k u` is
`1 - u`. -/
theorem secondLargestAtom_sharpProfile_of_le_sharpComp {k : ℕ} (hk : 2 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hle : 1 - u ≤ sharpComp k (1 - u)) :
    secondLargestAtom (sharpProfile k u) = 1 - u := by
  have h1u : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, hk⟩
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  have hne : i₁ ≠ i₀ := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp [i₀, i₁] at hval
    omega
  have h12 : sharpProfile k u i₀ ≤ sharpProfile k u i₁ := by
    simpa [i₀, i₁, sharpProfile_mk_one_eq_sharpComp hk] using hle
  have hrest : ∀ i : Fin k, i ≠ i₁ → i ≠ i₀ → sharpProfile k u i ≤ sharpProfile k u i₀ := by
    intro i hi1 hi0
    have hv0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have hv1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
    rw [sharpProfile_eq_psi_of_two_le u (by omega)]
    simpa [i₀] using psi_le_self hk h1u
  simpa [i₀] using secondLargestAtom_eq_of_top_two hcard hne h12 hrest

/-- When `1 - u ≤ sharpComp k (1 - u)`, the sharp profile `sharpProfile k u` belongs to
`body (Fin k)`. -/
theorem sharpProfile_mem_body_of_le_sharpComp {k : ℕ} (hk : 2 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hle : 1 - u ≤ sharpComp k (1 - u)) :
    sharpProfile k u ∈ body (Fin k) := by
  have h1u : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
  have hne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [mem_body_iff, Fintype.card_fin]
  refine ⟨sharpProfile_mem_probSimplex hk hu, ?_⟩
  rw [secondLargestAtom_sharpProfile_of_le_sharpComp hk hu hle, le_smallestAtom_iff]
  intro i
  by_cases h0 : i.1 = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi, sharpProfile_mk_zero]
    exact psi_le_self hk h1u
  · by_cases h1 : i.1 = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [hi, sharpProfile_mk_one_eq_sharpComp hk]
      exact (psi_le_self hk h1u).trans hle
    · rw [sharpProfile_eq_psi_of_two_le u (by omega)]

/-- For `3 ≤ k` and `1 - u ≤ sharpComp k (1 - u)`, the smallest atom of `sharpProfile k u` equals
`psi k (1 - u)`. -/
theorem smallestAtom_sharpProfile_of_le_sharpComp {k : ℕ} (hk : 3 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hle : 1 - u ≤ sharpComp k (1 - u)) :
    smallestAtom (sharpProfile k u) = psi k (1 - u) := by
  have hk2 : 2 ≤ k := by omega
  apply le_antisymm
  · have h2 := smallestAtom_le (sharpProfile k u) ⟨2, hk⟩
    rwa [sharpProfile_eq_psi_of_two_le u (show 2 ≤ (⟨2, hk⟩ : Fin k).1 from le_rfl)] at h2
  · have hmem := sharpProfile_mem_body_of_le_sharpComp hk2 hu hle
    rw [mem_body_iff, Fintype.card_fin,
      secondLargestAtom_sharpProfile_of_le_sharpComp hk2 hu hle] at hmem
    exact hmem.2

/-- Boundary tightness of the sharp family for `3 ≤ k`: when `1 - u ≤ sharpComp k (1 - u)`,
`sharpProfile k u` achieves equality in the defining inequality of `body (Fin k)`. -/
theorem smallestAtom_sharpProfile_eq_psi_secondLargestAtom {k : ℕ} (hk : 3 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hle : 1 - u ≤ sharpComp k (1 - u)) :
    smallestAtom (sharpProfile k u) = psi k (secondLargestAtom (sharpProfile k u)) := by
  rw [smallestAtom_sharpProfile_of_le_sharpComp hk hu hle,
    secondLargestAtom_sharpProfile_of_le_sharpComp (by omega) hu hle]

/-! ## Sharp-family inequality and cap monotonicity consequences -/

private noncomputable def sharpLogAux (n : ℕ) (u θ : ℝ) : ℝ :=
  (n : ℝ) * Real.log (1 - u * (1 + θ) / (n : ℝ)) + Real.log (1 + u * θ) - Real.log (1 - u)

private lemma sharpLogAux_theta_antitone {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (((n : ℝ) - 1) / ((n : ℝ) + 1))) :
    sharpLogAux n u (((n : ℝ) - 1) / ((n : ℝ) + 1)) ≤ sharpLogAux n u θ := by
  set θ₀ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ₀_lt_one : θ₀ < 1 := by
    dsimp [θ₀]
    rw [div_lt_one (by linarith)]
    linarith
  have hpos_v : ∀ x ∈ Set.Icc 0 θ₀, 0 < 1 - u * (1 + x) / (n : ℝ) := by
    intro x hx
    have hx1 : x < 1 := hx.2.trans_lt hθ₀_lt_one
    have hmul : u * (1 + x) < 2 := by nlinarith [hu.1, hu.2]
    have hdiv : u * (1 + x) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (hmul.trans_le hn2)
    linarith
  have hpos_b : ∀ x ∈ Set.Icc 0 θ₀, 0 < 1 + u * x := by
    intro x hx
    have : 0 ≤ u * x := mul_nonneg hu.1.le hx.1
    linarith
  have hderiv : ∀ x ∈ Set.Icc 0 θ₀,
      HasDerivAt (sharpLogAux n u)
        (-u / (1 - u * (1 + x) / (n : ℝ)) + u / (1 + u * x)) x := by
    intro x hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - u * (1 + y) / (n : ℝ)) (-u / (n : ℝ)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
      have hmul := (hlin.const_mul u).div_const (n : ℝ)
      exact ((hasDerivAt_const x (1 : ℝ)).fun_sub hmul).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ ↦ 1 + u * y) u x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).const_mul u)
    have hlog1 := (hd1.log (hpos_v x hx).ne').const_mul (n : ℝ)
    have hlog2 := hd2.log (hpos_b x hx).ne'
    have htot := (hlog1.fun_add hlog2).sub_const (Real.log (1 - u))
    refine htot.congr_deriv ?_
    field_simp [hn_pos.ne', (hpos_v x hx).ne', (hpos_b x hx).ne']
  have hanti : AntitoneOn (sharpLogAux n u) (Set.Icc 0 θ₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 θ₀)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have hv_le_one : 1 - u * (1 + x) / (n : ℝ) ≤ 1 := by
      have : 0 ≤ u * (1 + x) / (n : ℝ) :=
        div_nonneg (mul_nonneg hu.1.le (by linarith [hx'.1])) hn_pos.le
      linarith
    have hone_le_b : 1 ≤ 1 + u * x := by
      have : 0 ≤ u * x := mul_nonneg hu.1.le hx'.1
      linarith
    have hinv : 1 / (1 + u * x) ≤ 1 / (1 - u * (1 + x) / (n : ℝ)) :=
      one_div_le_one_div_of_le (hpos_v x hx') (hv_le_one.trans hone_le_b)
    have hmul := mul_le_mul_of_nonneg_left hinv hu.1.le
    simp only [mul_one_div] at hmul
    rw [neg_div]
    linarith
  have hθ₀_nonneg : 0 ≤ θ₀ := by
    dsimp [θ₀]
    exact div_nonneg (by linarith) (by linarith)
  exact hanti hθ ⟨hθ₀_nonneg, le_rfl⟩ hθ.2

private lemma sharpLogAux_thetaZero_nonneg {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu : u ∈ Set.Ico 0 1) :
    0 ≤ sharpLogAux n u (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
  set θ₀ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
  set L₀ : ℝ → ℝ := fun x ↦ sharpLogAux n x θ₀
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : 0 < (n : ℝ) + 1 := by linarith
  have hderiv : ∀ x ∈ Set.Icc 0 u,
      HasDerivAt L₀
        (2 * (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 /
          ((1 - x) * ((n : ℝ) + 1 - 2 * x) * ((n : ℝ) + 1 + ((n : ℝ) - 1) * x))) x := by
    intro x hx
    have hx_lt1 : x < 1 := hx.2.trans_lt hu.2
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
    have ha_pos : 0 < (n : ℝ) + 1 - 2 * x := by linarith
    have hb_pos : 0 < (n : ℝ) + 1 + ((n : ℝ) - 1) * x := by
      have : 0 ≤ ((n : ℝ) - 1) * x := mul_nonneg (by linarith) hx.1
      linarith
    have hv_eq : 1 - x * (1 + θ₀) / (n : ℝ) = ((n : ℝ) + 1 - 2 * x) / ((n : ℝ) + 1) := by
      dsimp [θ₀]
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    have hb_eq : 1 + x * θ₀ = ((n : ℝ) + 1 + ((n : ℝ) - 1) * x) / ((n : ℝ) + 1) := by
      dsimp [θ₀]
      field_simp [hn1_pos.ne']
    have hv_pos : 0 < 1 - x * (1 + θ₀) / (n : ℝ) := by
      rw [hv_eq]
      exact div_pos ha_pos hn1_pos
    have hb_pos' : 0 < 1 + x * θ₀ := by
      rw [hb_eq]
      exact div_pos hb_pos hn1_pos
    have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - y * (1 + θ₀) / (n : ℝ))
        (-(1 + θ₀) / (n : ℝ)) x := by
      have hmul := ((hasDerivAt_id x).mul_const (1 + θ₀)).div_const (n : ℝ)
      exact ((hasDerivAt_const x (1 : ℝ)).fun_sub hmul).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ ↦ 1 + y * θ₀) θ₀ x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).mul_const θ₀)
    have hd3 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have htot :=
      (((hd1.log hv_pos.ne').const_mul (n : ℝ)).fun_add (hd2.log hb_pos'.ne')).fun_sub
        (hd3.log h1x_pos.ne')
    refine htot.congr_deriv ?_
    rw [hv_eq, hb_eq]
    dsimp [θ₀]
    field_simp [hn_pos.ne', hn1_pos.ne', h1x_pos.ne', ha_pos.ne', hb_pos.ne']
    ring
  have hmono : MonotoneOn L₀ (Set.Icc 0 u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have hx_lt1 : x < 1 := hx'.2.trans_lt hu.2
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
    have ha_pos : 0 < (n : ℝ) + 1 - 2 * x := by linarith
    have hb_pos : 0 < (n : ℝ) + 1 + ((n : ℝ) - 1) * x := by
      have : 0 ≤ ((n : ℝ) - 1) * x := mul_nonneg (by linarith) hx'.1
      linarith
    have hn1_nonneg : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity
  have h0 : L₀ 0 = 0 := by simp [L₀, sharpLogAux]
  simpa [L₀, h0] using hmono ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1

private lemma sharpBracket_nonneg {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) (hpow : u ^ n ≤ ((n : ℝ) + 1)⁻¹) :
    1 - u ≤
      (1 - u * (1 + ((n : ℝ) - 1) * u ^ n) / (n : ℝ)) ^ n *
        (1 + u * (((n : ℝ) - 1) * u ^ n)) := by
  set θ := ((n : ℝ) - 1) * u ^ n
  set θ₀ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    exact mul_nonneg (by linarith) (pow_nonneg hu.1.le n)
  have hθ_le : θ ≤ θ₀ := by
    dsimp [θ, θ₀]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hpow (by linarith)
  have hL_nonneg : 0 ≤ sharpLogAux n u θ :=
    (sharpLogAux_thetaZero_nonneg hn ⟨hu.1.le, hu.2⟩).trans
      (sharpLogAux_theta_antitone hn hu ⟨hθ_nonneg, hθ_le⟩)
  have hθ_lt_one : θ < 1 := by
    have : θ₀ < 1 := by
      dsimp [θ₀]
      rw [div_lt_one (by linarith)]
      linarith
    exact hθ_le.trans_lt this
  set v := 1 - u * (1 + θ) / (n : ℝ)
  have hv_pos : 0 < v := by
    have hmul : u * (1 + θ) < 2 := by nlinarith [hu.1, hu.2]
    have hdiv : u * (1 + θ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (hmul.trans_le hn2)
    dsimp [v]
    linarith
  have hb_pos : 0 < 1 + u * θ := by
    have : 0 ≤ u * θ := mul_nonneg hu.1.le hθ_nonneg
    linarith
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have hlog_le : Real.log (1 - u) ≤ Real.log (v ^ n * (1 + u * θ)) := by
    rw [Real.log_mul (pow_pos hv_pos n).ne' hb_pos.ne', Real.log_pow]
    dsimp [sharpLogAux] at hL_nonneg
    linarith
  exact (Real.log_le_log_iff h1u_pos (mul_pos (pow_pos hv_pos n) hb_pos)).mp hlog_le

private noncomputable def sharpH (n : ℕ) (u : ℝ) : ℝ :=
  (u + ((n : ℝ) - 1) * u ^ (n + 1)) / (n : ℝ)

private noncomputable def sharpW (n : ℕ) (x : ℝ) : ℝ :=
  (1 - x) ^ (n + 1) - 1 + ((n : ℝ) + 1) * x

private noncomputable def sharpG (n : ℕ) (u : ℝ) : ℝ :=
  sharpW n (sharpH n u) / u ^ (n + 1)

private lemma sharpW_sharpH_sub_eq_psi_diff (n : ℕ) (hn : 2 ≤ n) (u : ℝ) :
    sharpW n (sharpH n u) - (n : ℝ) * u ^ (n + 1) =
      (n : ℝ) * (psi (n + 1) (1 - u) - psi (n + 1) (sharpH n u)) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [psi_one_sub, psi_eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  dsimp [sharpW, sharpH]
  field_simp [hn_ne]
  ring

private lemma psi_sharpH_le_psi_one_sub_of_le_alpha {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu0 : 0 < u) (hu_alpha : u ≤ 1 - branchEnd (n + 1)) :
    psi (n + 1) (sharpH n u) ≤ psi (n + 1) (1 - u) := by
  set α₀ := 1 - branchEnd (n + 1)
  have hk2 : 2 ≤ n + 1 := by omega
  have hb_mem := branchEnd_mem_Ioo hk2
  have hα_pos : 0 < α₀ := sub_pos.mpr hb_mem.2
  have hα_lt1 : α₀ < 1 := by
    dsimp [α₀]
    linarith [hb_mem.1]
  have hα_pow : α₀ ^ n = ((n : ℝ) + 1)⁻¹ := by
    have hpow := one_sub_branchEnd_pow hk2
    simpa [α₀, Nat.cast_add, Nat.cast_one] using hpow
  have hn_pos : (0 : ℝ) < n := by positivity
  have hderiv : ∀ x ∈ Set.Icc u α₀,
      HasDerivAt (sharpG n)
        (-(((n : ℝ) + 1) *
          ((1 - sharpH n x) ^ n * (1 + x * (((n : ℝ) - 1) * x ^ n)) - (1 - x))) /
            x ^ (n + 2)) x := by
    intro x hx
    have hx_pos : 0 < x := hu0.trans_le hx.1
    have hdH : HasDerivAt (sharpH n)
        ((1 + ((n : ℝ) - 1) * (((n : ℝ) + 1) * x ^ n)) / (n : ℝ)) x := by
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (n + 1) x
      exact ((hasDerivAt_id x).fun_add (hpow.const_mul ((n : ℝ) - 1))).div_const (n : ℝ)
    have hdW : HasDerivAt (sharpW n)
        (((n : ℝ) + 1) * (1 - (1 - sharpH n x) ^ n)) (sharpH n x) := by
      have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) (sharpH n x) := by
        simpa using (hasDerivAt_const (sharpH n x) (1 : ℝ)).fun_sub (hasDerivAt_id (sharpH n x))
      have hpow : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (n + 1))
          (((n : ℝ) + 1) * (1 - sharpH n x) ^ n * (-1)) (sharpH n x) :=
        (hsub.pow (n + 1)).congr_deriv (by push_cast; ring)
      have hlin : HasDerivAt (fun z : ℝ ↦ ((n : ℝ) + 1) * z) ((n : ℝ) + 1) (sharpH n x) := by
        simpa using (hasDerivAt_id (sharpH n x)).const_mul ((n : ℝ) + 1)
      exact ((hpow.sub_const 1).fun_add hlin).congr_deriv (by ring)
    have hd_num := hdW.comp x hdH
    have hd_den : HasDerivAt (fun y : ℝ ↦ y ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (n + 1) x
    have hdiv := hd_num.fun_div hd_den (pow_pos hx_pos (n + 1)).ne'
    refine hdiv.congr_deriv ?_
    dsimp [sharpW, sharpH]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hxn_ne : x ^ n ≠ 0 := (pow_pos hx_pos n).ne'
    rw [show x ^ (n + 2) = x ^ n * x ^ 2 by ring,
      show x ^ (n + 1) = x ^ n * x by ring]
    set X := x ^ n
    set V := 1 - (x + ((n : ℝ) - 1) * (X * x)) / (n : ℝ)
    have hV : (1 - (x + ((n : ℝ) - 1) * (X * x)) / (n : ℝ)) ^ (n + 1) = V ^ n * V :=
      pow_succ V n
    rw [hV]
    field_simp [hn_pos.ne', hx_ne, hxn_ne]
    dsimp [V]
    field_simp [hn_pos.ne', hx_ne, hxn_ne]
    ring
  have hanti : AntitoneOn (sharpG n) (Set.Icc u α₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u α₀)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have hx_pos : 0 < x := hu0.trans_le hx'.1
    have hx_lt1 : x < 1 := hx'.2.trans_lt hα_lt1
    have hx_pow : x ^ n ≤ ((n : ℝ) + 1)⁻¹ :=
      (pow_le_pow_left₀ hx_pos.le hx'.2 n).trans_eq hα_pow
    have hbr := sharpBracket_nonneg hn ⟨hx_pos, hx_lt1⟩ hx_pow
    have hv_eq : 1 - sharpH n x =
        1 - x * (1 + ((n : ℝ) - 1) * x ^ n) / (n : ℝ) := by
      dsimp [sharpH]
      field_simp [hn_pos.ne']
      ring
    rw [hv_eq]
    have hnonneg : 0 ≤
        ((n : ℝ) + 1) *
          ((1 - x * (1 + ((n : ℝ) - 1) * x ^ n) / (n : ℝ)) ^ n *
            (1 + x * (((n : ℝ) - 1) * x ^ n)) - (1 - x)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hbr)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnonneg) (pow_nonneg hx_pos.le (n + 2))
  have hG_le : sharpG n α₀ ≤ sharpG n u :=
    hanti ⟨le_rfl, hu_alpha⟩ ⟨hu_alpha, le_rfl⟩ hu_alpha
  have hH_eq_comp : ∀ y : ℝ, sharpH n y = sharpComp (n + 1) (1 - y) := by
    intro y
    rw [sharpComp_eq_psi_add_pow hk2 (1 - y), psi_one_sub,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    dsimp [sharpH]
    have : 1 - (1 - y) = y := by ring
    rw [this]
    field_simp [hn_pos.ne']
    ring
  have hpsi_α : psi (n + 1) (sharpH n α₀) ≤ psi (n + 1) (1 - α₀) := by
    have h1α : 1 - α₀ = branchEnd (n + 1) := by dsimp [α₀]; ring
    rw [hH_eq_comp α₀, h1α]
    have hcomp_mem : sharpComp (n + 1) (branchEnd (n + 1)) ∈ Set.Icc 0 1 :=
      sharpComp_mem_Icc hk2 (branchEnd_mem_Icc hk2)
    have htan := psi_le_add_psiDeriv hk2 hcomp_mem (branchEnd_mem_Icc hk2)
    simpa [psiDeriv_branchEnd hk2] using htan
  have hG_α_ge : (n : ℝ) ≤ sharpG n α₀ := by
    have hdiff := sharpW_sharpH_sub_eq_psi_diff n hn α₀
    have hnonneg : 0 ≤ (n : ℝ) * (psi (n + 1) (1 - α₀) - psi (n + 1) (sharpH n α₀)) :=
      mul_nonneg hn_pos.le (sub_nonneg.mpr hpsi_α)
    have hW_ge : (n : ℝ) * α₀ ^ (n + 1) ≤ sharpW n (sharpH n α₀) := by linarith
    dsimp [sharpG]
    rwa [le_div_iff₀ (pow_pos hα_pos (n + 1))]
  have hG_u_ge : (n : ℝ) ≤ sharpG n u := hG_α_ge.trans hG_le
  have hW_u_ge : (n : ℝ) * u ^ (n + 1) ≤ sharpW n (sharpH n u) := by
    dsimp [sharpG] at hG_u_ge
    rwa [le_div_iff₀ (pow_pos hu0 (n + 1))] at hG_u_ge
  have hdiff_u := sharpW_sharpH_sub_eq_psi_diff n hn u
  have hprod_nonneg : 0 ≤ (n : ℝ) * (psi (n + 1) (1 - u) - psi (n + 1) (sharpH n u)) := by
    linarith
  have hsub_nonneg : 0 ≤ psi (n + 1) (1 - u) - psi (n + 1) (sharpH n u) :=
    nonneg_of_mul_nonneg_right hprod_nonneg hn_pos
  linarith

/-- Sharp-family inequality: for `2 ≤ k` and `t ∈ [0, 1]`, if `sharpComp k t ≤ t`, then
`psi k (sharpComp k t) ≤ psi k t`. -/
theorem psi_sharpComp_le_psi {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hHt : sharpComp k t ≤ t) :
    psi k (sharpComp k t) ≤ psi k t := by
  by_cases hk2_eq : k = 2
  · subst hk2_eq
    rw [sharpComp_eq, psi_eq, psi_eq]
    norm_num
    ring_nf
    exact le_rfl
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hn : 2 ≤ n := by omega
    by_cases hbranch : t ≤ branchEnd (n + 1)
    · have hH_nonneg : 0 ≤ sharpComp (n + 1) t := (sharpComp_mem_Icc hk ht).1
      exact monotoneOn_psi_branchEnd hk ⟨hH_nonneg, hHt.trans hbranch⟩ ⟨ht.1, hbranch⟩ hHt
    · push Not at hbranch
      by_cases ht1 : t = 1
      · subst ht1
        rw [sharpComp_one (by omega), psi_zero, psi_one (by omega)]
      · have hu0 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
        have hu_alpha : 1 - t ≤ 1 - branchEnd (n + 1) := by linarith
        have hH_eq : sharpH n (1 - t) = sharpComp (n + 1) t := by
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          rw [sharpComp_eq_psi_add_pow hk t, psi_eq,
            Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          dsimp [sharpH]
          field_simp [hn_ne]
          ring
        have h := psi_sharpH_le_psi_one_sub_of_le_alpha hn hu0 hu_alpha
        have h1t : 1 - (1 - t) = t := by ring
        rwa [hH_eq, h1t] at h

/-- Combined cap and sharp-family bound: for `4 ≤ k`, `0 ≤ H`, and `z ∈ [0, 1]`, if `H ≤ z` and
`H ≤ sharpComp k z`, then `psi k H ≤ psi k z`. -/
theorem psi_le_psi_of_le_and_le_sharpComp {k : ℕ} (hk : 4 ≤ k) {H z : ℝ}
    (hH0 : 0 ≤ H) (hz : z ∈ Set.Icc 0 1) (hHz : H ≤ z)
    (hHsharp : H ≤ sharpComp k z) :
    psi k H ≤ psi k z := by
  have hk2 : 2 ≤ k := by omega
  rcases le_total z (sharpComp k z) with hz_le | hsharp_le
  · have hz_cap : z ≤ capRoot k := (le_sharpComp_iff_le_capRoot hk2 hz).mp hz_le
    exact monotoneOn_psi_capRoot hk ⟨hH0, hHz.trans hz_cap⟩ ⟨hz.1, hz_cap⟩ hHz
  · have hcap_z : capRoot k ≤ z := (sharpComp_le_iff_capRoot_le hk2 hz).mp hsharp_le
    have hsharp_cap : sharpComp k z ≤ capRoot k :=
      sharpComp_le_capRoot_of_capRoot_le hk2 hz hcap_z
    have hsharp_nonneg : 0 ≤ sharpComp k z := (sharpComp_mem_Icc hk2 hz).1
    have h1 : psi k H ≤ psi k (sharpComp k z) :=
      monotoneOn_psi_capRoot hk ⟨hH0, hHsharp.trans hsharp_cap⟩
        ⟨hsharp_nonneg, hsharp_cap⟩ hHsharp
    exact h1.trans (psi_sharpComp_le_psi hk2 hz hsharp_le)

end Papers.arxiv_2608_00081

end
