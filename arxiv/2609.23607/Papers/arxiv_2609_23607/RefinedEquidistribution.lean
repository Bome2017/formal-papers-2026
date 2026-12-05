module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma Recioui, Hacène Belbachir,
   Abdelhakim AitZai, "Circular s-choice parking functions: an exact closed formula via rotational
   symmetry", arXiv:2609.23607, https://arxiv.org/abs/2609.23607. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23607/README.md.
-/

public import Papers.arxiv_2609_23607.ClosedFormula

/-!
# Refined Equidistribution at Fixed Increment Matrix

Formalization of Section 4 of *Circular $s$-choice parking functions: an
exact closed formula via rotational symmetry* (`arXiv:2609.23607`), proving rotational
equidistribution within each fixed-increment anchor class $\mathcal{C}_\kappa$, deriving the
structural product explanation of the closed formula and its $s = 2, d = 1$ factorization, and
connecting admissible circular tuples to distance-independent sets in powers of cycles via
Kaplansky's lemma, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_23607.circularIncrementMatrices`,
  `Papers.arxiv_2609_23607.prefFromAnchors`, `Papers.arxiv_2609_23607.incrementClass`:
  admissible increment matrices $\kappa$, anchor-increment parametrization, and the class
  $\mathcal{C}_\kappa \subseteq \mathcal{C}_m^{s,d}$.
* `Papers.arxiv_2609_23607.card_incrementClass`,
  `Papers.arxiv_2609_23607.incrementClass_pairwiseDisjoint`,
  `Papers.arxiv_2609_23607.biUnion_incrementClass_eq_circularPreferences`: partition of
  $\mathcal{C}_m^{s,d}$ into $\binom{m-sd+s-1}{s-1}^n$ disjoint increment classes of size $m^n$.
* `card_incrementClass_emptySpot_eq`: refined equidistribution, proving $|\{A \in
  \mathcal{C}_\kappa : E(A) = j\}| = m^{n-1}$.
* `Papers.arxiv_2609_23607.card_circularPreferences_emptySpot_eq_sum_incrementClass`,
  `Papers.arxiv_2609_23607.card_circularPreferences_emptySpot_eq_of_refined`,
  `Papers.arxiv_2609_23607.card_circularPreferences_two_choices_d1_structural`: structural
  product explanation and factorization at $s = 2, d = 1$.
* `Papers.arxiv_2609_23607.card_circularGapTuples_eq_mul_ncard_indepSet`: Kaplansky's lemma and
  independent sets of powers of cycles (`cycleGraph m`).

## Source correspondence

* Source preprint: `ARXIV_Papier3.tex` (`arXiv:2609.23607`),
  Section 4: `\label{thm:refined}`, and the
  Kaplansky / cycle-power remark.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23607

open Combinatorics
open scoped Finset

/-! ### 1. Admissible increment matrices and anchor classes -/

section IncrementClasses

/-- The finite set of admissible increment matrices $\kappa = (\kappa_0, \dots, \kappa_{n-1})$,
where each car's increment vector lies in `circularGapIncrements m s d`. -/
def circularIncrementMatrices (m n s d : ℕ) : Finset (Fin n → Fin (s - 1) → ℕ) :=
  Fintype.piFinset fun _ : Fin n ↦ circularGapIncrements m s d

/-- Definitional unfolding of `circularIncrementMatrices`. -/
theorem circularIncrementMatrices_def (m n s d : ℕ) :
    circularIncrementMatrices m n s d =
      Fintype.piFinset fun _ : Fin n ↦ circularGapIncrements m s d := by
  rfl

/-- Componentwise membership characterization for `circularIncrementMatrices`. -/
theorem mem_circularIncrementMatrices_iff_forall {m n s d : ℕ}
    {κ : Fin n → Fin (s - 1) → ℕ} :
    κ ∈ circularIncrementMatrices m n s d ↔
      ∀ c : Fin n, κ c ∈ circularGapIncrements m s d := by
  simp [circularIncrementMatrices_def]

/-- Entrywise membership characterization for `circularIncrementMatrices`. -/
@[simp, grind =]
theorem mem_circularIncrementMatrices_iff {m n s d : ℕ}
    {κ : Fin n → Fin (s - 1) → ℕ} :
    κ ∈ circularIncrementMatrices m n s d ↔
      (∀ c : Fin n, ∀ i : Fin (s - 1), d ≤ κ c i) ∧
        ∀ c : Fin n, d + ∑ i : Fin (s - 1), κ c i ≤ m := by
  simp [circularIncrementMatrices_def, forall_and]

/-- Exact count of admissible increment matrices when `1 ≤ s`, `1 ≤ d`, and `s * d ≤ m`. -/
theorem card_circularIncrementMatrices_of_le {m n s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hmsd : s * d ≤ m) :
    (circularIncrementMatrices m n s d).card =
      ((m - s * d + s - 1).choose (s - 1)) ^ n := by
  rw [circularIncrementMatrices_def, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, card_circularGapIncrements_of_le hs hd hmsd]

/-- General count of admissible increment matrices for `1 ≤ s` and `1 ≤ d`. -/
theorem card_circularIncrementMatrices (m n s d : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d) :
    (circularIncrementMatrices m n s d).card =
      (if s * d ≤ m then (m - s * d + s - 1).choose (s - 1) else 0) ^ n := by
  rw [circularIncrementMatrices_def, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, card_circularGapIncrements hs hd]

/-- Preference constructed from an anchor vector `a : Fin n → Fin m` and an increment matrix
`κ : Fin n → Fin (s - 1) → ℕ`. -/
def prefFromAnchors {m n s : ℕ} [NeZero m] (a : Fin n → Fin m)
    (κ : Fin n → Fin (s - 1) → ℕ) : Fin n → Fin s → Fin m :=
  fun c ↦ circularGapTuple (a c) (κ c)

/-- Definitional unfolding of `prefFromAnchors`. -/
theorem prefFromAnchors_def {m n s : ℕ} [NeZero m] (a : Fin n → Fin m)
    (κ : Fin n → Fin (s - 1) → ℕ) :
    prefFromAnchors a κ = fun c ↦ circularGapTuple (a c) (κ c) := by
  rfl

/-- Per-car evaluation of `prefFromAnchors`. -/
@[simp, grind =]
theorem prefFromAnchors_apply {m n s : ℕ} [NeZero m] (a : Fin n → Fin m)
    (κ : Fin n → Fin (s - 1) → ℕ) (c : Fin n) :
    prefFromAnchors a κ c = circularGapTuple (a c) (κ c) := by
  rfl

/-- For `1 ≤ s` and fixed increment matrix `κ`, `a ↦ prefFromAnchors a κ` is injective. -/
theorem prefFromAnchors_inj {m n s : ℕ} [NeZero m] (hs : 1 ≤ s)
    (κ : Fin n → Fin (s - 1) → ℕ) :
    Function.Injective (fun a : Fin n → Fin m ↦ prefFromAnchors a κ) := by
  intro a₁ a₂ h
  funext c
  have hc := congrFun (congrFun h c) ⟨0, hs⟩
  simpa [prefFromAnchors_apply, circularGapTuple_zero hs] using hc

/-- Rotating `prefFromAnchors a κ` shifts every anchor by `1` and fixes `κ`. -/
theorem rotatePref_prefFromAnchors {m n s : ℕ} [NeZero m] (a : Fin n → Fin m)
    (κ : Fin n → Fin (s - 1) → ℕ) :
    rotatePref (prefFromAnchors a κ) = prefFromAnchors (fun c ↦ a c + 1) κ := by
  funext c
  rw [rotatePref_apply, prefFromAnchors_apply, prefFromAnchors_apply,
    rotateTuple_circularGapTuple]

/-- For an admissible increment matrix `κ`, every anchor vector yields a circular preference
in $\mathcal{C}_m^{s,d}$. -/
theorem prefFromAnchors_mem_circularPreferences {m n s d : ℕ} [NeZero m] (hd : 1 ≤ d)
    (a : Fin n → Fin m) {κ : Fin n → Fin (s - 1) → ℕ}
    (hκ : κ ∈ circularIncrementMatrices m n s d) :
    prefFromAnchors a κ ∈ circularPreferences m n s d := by
  rw [mem_circularPreferences_iff, isCircularPreference_def]
  intro c
  rw [← isAdmissibleTuple_iff_isCircularGapTuple, isAdmissibleTuple_iff_sub hd]
  have hmem := mem_circularIncrementMatrices_iff.mp hκ
  exact ⟨a c, κ c, hmem.1 c, by have := hmem.2 c; omega, by have := hmem.2 c; omega, rfl⟩

/-- The class $\mathcal{C}_\kappa := \{A \in \mathcal{C}_m^{s,d} : \text{$A$ has increment matrix
$\kappa$}\}$ of circular preferences realized by anchors with increment matrix `κ`. -/
def incrementClass (m n s d : ℕ) [NeZero m] (κ : Fin n → Fin (s - 1) → ℕ) :
    Finset (Fin n → Fin s → Fin m) :=
  (circularPreferences m n s d).filter fun A ↦ ∃ a : Fin n → Fin m, A = prefFromAnchors a κ

/-- Definitional unfolding of `incrementClass`. -/
theorem incrementClass_def (m n s d : ℕ) [NeZero m] (κ : Fin n → Fin (s - 1) → ℕ) :
    incrementClass m n s d κ =
      (circularPreferences m n s d).filter
        fun A ↦ ∃ a : Fin n → Fin m, A = prefFromAnchors a κ := by
  rfl

/-- Every increment class $\mathcal{C}_\kappa$ is a subset of $\mathcal{C}_m^{s,d}$. -/
theorem incrementClass_subset_circularPreferences (m n s d : ℕ) [NeZero m]
    (κ : Fin n → Fin (s - 1) → ℕ) :
    incrementClass m n s d κ ⊆ circularPreferences m n s d :=
  Finset.filter_subset _ _

/-- Membership characterization for `incrementClass` when `κ` is admissible. -/
theorem mem_incrementClass_iff {m n s d : ℕ} [NeZero m] (hd : 1 ≤ d)
    {κ : Fin n → Fin (s - 1) → ℕ} (hκ : κ ∈ circularIncrementMatrices m n s d)
    {A : Fin n → Fin s → Fin m} :
    A ∈ incrementClass m n s d κ ↔ ∃ a : Fin n → Fin m, A = prefFromAnchors a κ := by
  rw [incrementClass_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2,
    fun ⟨a, ha⟩ ↦ ⟨ha ▸ prefFromAnchors_mem_circularPreferences hd a hκ, a, ha⟩⟩

/-- For an admissible increment matrix `κ`, $\mathcal{C}_\kappa$ is the full image of
`a ↦ prefFromAnchors a κ`. -/
theorem incrementClass_eq_image_of_mem {m n s d : ℕ} [NeZero m] (hd : 1 ≤ d)
    {κ : Fin n → Fin (s - 1) → ℕ} (hκ : κ ∈ circularIncrementMatrices m n s d) :
    incrementClass m n s d κ = Finset.univ.image fun a : Fin n → Fin m ↦ prefFromAnchors a κ := by
  ext A
  rw [mem_incrementClass_iff hd hκ, Finset.mem_image]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, Finset.mem_univ a, rfl⟩
  · rintro ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩

/-- Every admissible increment class $\mathcal{C}_\kappa$ has cardinality `m ^ n`. -/
theorem card_incrementClass {m n s d : ℕ} [NeZero m] (hs : 1 ≤ s) (hd : 1 ≤ d)
    {κ : Fin n → Fin (s - 1) → ℕ} (hκ : κ ∈ circularIncrementMatrices m n s d) :
    (incrementClass m n s d κ).card = m ^ n := by
  rw [incrementClass_eq_image_of_mem hd hκ,
    Finset.card_image_of_injective _ (prefFromAnchors_inj hs κ), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Distinct admissible increment matrices in `circularIncrementMatrices m n s d` yield
pairwise disjoint increment classes. -/
theorem incrementClass_pairwiseDisjoint {m n s d : ℕ} [NeZero m] (hs : 1 ≤ s) (hd : 1 ≤ d) :
    (circularIncrementMatrices m n s d : Set (Fin n → Fin (s - 1) → ℕ)).PairwiseDisjoint
      (incrementClass m n s d) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro A hA₁ hA₂
  have hκ₁' : κ₁ ∈ circularIncrementMatrices m n s d := hκ₁
  have hκ₂' : κ₂ ∈ circularIncrementMatrices m n s d := hκ₂
  obtain ⟨a₁, rfl⟩ := (mem_incrementClass_iff hd hκ₁').mp hA₁
  obtain ⟨a₂, ha₂⟩ := (mem_incrementClass_iff hd hκ₂').mp hA₂
  apply hne
  funext c
  have htuple : circularGapTuple (a₁ c) (κ₁ c) = circularGapTuple (a₂ c) (κ₂ c) := by
    simpa [prefFromAnchors_apply] using congrFun ha₂ c
  have hp₁ : (a₁ c, κ₁ c) ∈
      ((Finset.univ : Finset (Fin m)) ×ˢ circularGapIncrements m s d :
        Set (Fin m × (Fin (s - 1) → ℕ))) := by
    rw [Set.mem_prod, Finset.mem_coe, Finset.mem_coe]
    exact ⟨Finset.mem_univ _, mem_circularIncrementMatrices_iff_forall.mp hκ₁' c⟩
  have hp₂ : (a₂ c, κ₂ c) ∈
      ((Finset.univ : Finset (Fin m)) ×ˢ circularGapIncrements m s d :
        Set (Fin m × (Fin (s - 1) → ℕ))) := by
    rw [Set.mem_prod, Finset.mem_coe, Finset.mem_coe]
    exact ⟨Finset.mem_univ _, mem_circularIncrementMatrices_iff_forall.mp hκ₂' c⟩
  exact congrArg Prod.snd (circularGapTuple_injOn m hs hd hp₁ hp₂ htuple)

/-- $\mathcal{C}_m^{s,d}$ is the union of the increment classes $\mathcal{C}_\kappa$ over all
admissible increment matrices `κ ∈ circularIncrementMatrices m n s d`. -/
theorem biUnion_incrementClass_eq_circularPreferences (m n s d : ℕ) [NeZero m] :
    (circularIncrementMatrices m n s d).biUnion (incrementClass m n s d) =
      circularPreferences m n s d := by
  ext A
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨κ, _, hA⟩
    exact incrementClass_subset_circularPreferences m n s d κ hA
  · intro hA
    have hA' := hA
    rw [mem_circularPreferences_iff, isCircularPreference_def] at hA'
    choose a κ hκmem htuple using fun c ↦ (isCircularGapTuple_def m s d (A c)).mp (hA' c)
    have hκ : κ ∈ circularIncrementMatrices m n s d :=
      mem_circularIncrementMatrices_iff_forall.mpr hκmem
    refine ⟨κ, hκ, Finset.mem_filter.mpr ⟨hA, a, ?_⟩⟩
    funext c
    exact htuple c

/-- Clockwise rotation `rotatePref` preserves each increment class $\mathcal{C}_\kappa$. -/
theorem rotatePref_mem_incrementClass_iff {m n s d : ℕ} [NeZero m]
    {κ : Fin n → Fin (s - 1) → ℕ} {A : Fin n → Fin s → Fin m} :
    rotatePref A ∈ incrementClass m n s d κ ↔ A ∈ incrementClass m n s d κ := by
  simp only [incrementClass_def, Finset.mem_filter, rotatePref_mem_circularPreferences_iff]
  constructor
  · rintro ⟨hA, a, ha⟩
    refine ⟨hA, fun c ↦ a c - 1, rotatePref_injective ?_⟩
    rw [ha, rotatePref_prefFromAnchors]
    simp [sub_add_cancel]
  · rintro ⟨hA, a, rfl⟩
    exact ⟨hA, fun c ↦ a c + 1, rotatePref_prefFromAnchors a κ⟩

end IncrementClasses

/-! ### 2. Refined equidistribution -/

section RefinedEquidistributionTheorems

/-- Rotating preferences bijectively maps `{A ∈ C_κ | E(A) = j}` to
`{A ∈ C_κ | E(A) = rotateSpot j}`. -/
theorem card_filter_incrementClass_emptySpot_eq_succ {m n s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hn : n = m - 1) (κ : Fin n → Fin (s - 1) → ℕ) (j : Fin m) :
    ((incrementClass m n s d κ).filter fun A ↦ emptySpot hs A = j).card =
      ((incrementClass m n s d κ).filter fun A ↦ emptySpot hs A = rotateSpot j).card := by
  refine Finset.card_bij (fun A _ ↦ rotatePref A) (fun A hA ↦ ?_)
    (fun _ _ _ _ h ↦ rotatePref_injective h) (fun B hB ↦ ?_)
  · simp only [Finset.mem_filter] at hA ⊢
    exact ⟨rotatePref_mem_incrementClass_iff.mpr hA.1,
      by rw [emptySpot_rotatePref hs A hn, hA.2]⟩
  · simp only [Finset.mem_filter] at hB
    obtain ⟨A, rfl⟩ := rotatePref_bijective.surjective B
    refine ⟨A, Finset.mem_filter.mpr ⟨rotatePref_mem_incrementClass_iff.mp hB.1, ?_⟩, rfl⟩
    exact rotateSpot_injective (by rw [← emptySpot_rotatePref hs A hn, hB.2])

/-- All spots `j₁, j₂ : Fin m` occur equally often as empty spots inside $\mathcal{C}_\kappa$
when `n = m - 1`. -/
theorem card_filter_incrementClass_emptySpot_eq_const {m n s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hn : n = m - 1) (κ : Fin n → Fin (s - 1) → ℕ) (j₁ j₂ : Fin m) :
    ((incrementClass m n s d κ).filter fun A ↦ emptySpot hs A = j₁).card =
      ((incrementClass m n s d κ).filter fun A ↦ emptySpot hs A = j₂).card := by
  have hshift : ∀ (k : ℕ) (j : Fin m),
      ((incrementClass m n s d κ).filter fun A ↦ emptySpot hs A = j).card =
        ((incrementClass m n s d κ).filter fun A ↦
          emptySpot hs A = j + Fin.ofNat m k).card := by
    intro k
    induction k with
    | zero =>
      intro j
      have h0 : Fin.ofNat m 0 = 0 := by
        ext
        simp
      rw [h0, add_zero]
    | succ k ih =>
      intro j
      rw [ih j,
        card_filter_incrementClass_emptySpot_eq_succ hs hn κ (j + Fin.ofNat m k)]
      have hsucc : rotateSpot (j + Fin.ofNat m k) = j + Fin.ofNat m (k + 1) := by
        rw [rotateSpot_apply, add_assoc]
        congr 1
        ext
        simp only [Fin.val_add, Fin.val_one', Fin.val_ofNat]
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
      rw [hsucc]
  have hcast : Fin.ofNat m (j₂ - j₁).val = j₂ - j₁ := by
    ext
    simp
  have hres := hshift (j₂ - j₁).val j₁
  rw [hcast, add_sub_cancel] at hres
  exact hres

/-- Partitioning $\mathcal{C}_\kappa$ by `emptySpot hs A` yields
`m * #{A ∈ C_κ | E(A) = j} = |C_κ|` when `n = m - 1`. -/
theorem mul_card_filter_incrementClass_emptySpot {m n s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hn : n = m - 1) (κ : Fin n → Fin (s - 1) → ℕ) (j : Fin m) :
    m * ((incrementClass m n s d κ).filter fun A ↦ emptySpot hs A = j).card =
      (incrementClass m n s d κ).card := by
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := emptySpot hs) (s := incrementClass m n s d κ)
    (t := (Finset.univ : Finset (Fin m))) (fun A _ ↦ Finset.mem_univ _)
  have hconst : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      ((incrementClass m n s d κ).filter fun A ↦ emptySpot hs A = k).card =
        ((incrementClass m n s d κ).filter fun A ↦ emptySpot hs A = j).card :=
    fun k _ ↦ card_filter_incrementClass_emptySpot_eq_const hs hn κ k j
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  exact hsum.symm

/-- **Refined equidistribution**: for every admissible increment matrix
`κ ∈ circularIncrementMatrices m n s d` and every spot `j : Fin m`, the number of preferences in
$\mathcal{C}_\kappa$ leaving `j` empty equals `m ^ (n - 1)` when `n = m - 1`. -/
theorem card_incrementClass_emptySpot_eq {m n s d : ℕ} [NeZero m] (hs : 1 ≤ s)
    (hd : 1 ≤ d) (hn : n = m - 1) {κ : Fin n → Fin (s - 1) → ℕ}
    (hκ : κ ∈ circularIncrementMatrices m n s d) (j : Fin m) :
    ((incrementClass m n s d κ).filter fun A ↦ emptySpot hs A = j).card = m ^ (n - 1) := by
  have hmul := mul_card_filter_incrementClass_emptySpot (d := d) hs hn κ j
  rw [card_incrementClass hs hd hκ] at hmul
  have hm_pos : 0 < m := NeZero.pos m
  have hrhs : m ^ n = m * m ^ (n - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hm1 : m = 1 := by omega
      simp [hm1]
    · rw [← pow_succ', Nat.sub_add_cancel hn_pos]
  rw [hrhs] at hmul
  exact Nat.eq_of_mul_eq_mul_left hm_pos hmul

end RefinedEquidistributionTheorems

/-! ### 3. Structural explanation and Kaplansky remark -/

section StructuralExplanation

/-- Decomposing the empty-spot fiber of $\mathcal{C}_m^{s,d}$ as a sum over admissible increment
matrices `κ ∈ circularIncrementMatrices m n s d`. -/
theorem card_circularPreferences_emptySpot_eq_sum_incrementClass {m n s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hd : 1 ≤ d) (j : Fin m) :
    ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = j).card =
      ∑ κ ∈ circularIncrementMatrices m n s d,
        ((incrementClass m n s d κ).filter fun A ↦ emptySpot hs A = j).card := by
  have hbi : (circularPreferences m n s d).filter (fun A ↦ emptySpot hs A = j) =
      (circularIncrementMatrices m n s d).biUnion
        fun κ ↦ (incrementClass m n s d κ).filter (fun A ↦ emptySpot hs A = j) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    rw [← biUnion_incrementClass_eq_circularPreferences m n s d, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨κ, hκ, hA⟩, hj⟩ ↦ ⟨κ, hκ, hA, hj⟩,
      fun ⟨κ, hκ, hA, hj⟩ ↦ ⟨⟨κ, hκ, hA⟩, hj⟩⟩
  have hdisj : (circularIncrementMatrices m n s d : Set (Fin n → Fin (s - 1) → ℕ)).PairwiseDisjoint
      fun κ ↦ (incrementClass m n s d κ).filter (fun A ↦ emptySpot hs A = j) := by
    intro κ₁ hκ₁ κ₂ hκ₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (incrementClass_pairwiseDisjoint hs hd hκ₁ hκ₂ hne)
  rw [hbi, Finset.card_biUnion hdisj]

/-- **Structural explanation**: summing `card_incrementClass_emptySpot_eq`
over all admissible increment matrices recovers the closed product formula as
`((m - s * d + s - 1).choose (s - 1)) ^ n * m ^ (n - 1)`. -/
theorem card_circularPreferences_emptySpot_eq_of_refined {m n s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hmsd : s * d ≤ m) (hn : n = m - 1) (j : Fin m) :
    ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = j).card =
      (m - s * d + s - 1).choose (s - 1) ^ n * m ^ (n - 1) := by
  rw [card_circularPreferences_emptySpot_eq_sum_incrementClass hs hd j]
  have hconst : ∀ κ ∈ circularIncrementMatrices m n s d,
      ((incrementClass m n s d κ).filter fun A ↦ emptySpot hs A = j).card = m ^ (n - 1) :=
    fun _ hκ ↦ card_incrementClass_emptySpot_eq hs hd hn hκ j
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    card_circularIncrementMatrices_of_le hs hd hmsd]

/-- Structural two-choice factorization at `s = 2`, `d = 1`: the total
count factors as `n ^ n * (parkingFunctions n).card`, and each increment class contributes
`(parkingFunctions n).card` preferences leaving `j` empty. -/
theorem card_circularPreferences_two_choices_d1_structural (n : ℕ) (hn : 1 ≤ n)
    (j : Fin (n + 1)) :
    ((circularPreferences (n + 1) n 2 1).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card =
      n ^ n * (parkingFunctions n).card ∧
    ∀ κ ∈ circularIncrementMatrices (n + 1) n 2 1,
      ((incrementClass (n + 1) n 2 1 κ).filter
          fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card =
        (parkingFunctions n).card := by
  refine ⟨?_, fun κ hκ ↦ ?_⟩
  · rw [card_circularPreferences_emptySpot_eq_of_refined (by decide : 1 ≤ 2)
      (by decide : 1 ≤ 1) (by omega : 2 * 1 ≤ n + 1) (Nat.add_sub_cancel n 1).symm j,
      card_parkingFunctions]
    have hchoose : (n + 1 - 2 * 1 + 2 - 1).choose (2 - 1) = n := by
      rw [show 2 - 1 = 1 by decide, Nat.choose_one_right]
      omega
    rw [hchoose]
  · rw [card_incrementClass_emptySpot_eq (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
      (Nat.add_sub_cancel n 1).symm hκ j, card_parkingFunctions]

/-- **Kaplansky's lemma and powers of cycles**: each `s`-element
`(d - 1)`-distance independent set in `SimpleGraph.cycleGraph m` supports `s` admissible circular
`d`-gapped `s`-tuples, so `(circularGapTuples m s d).card` equals both
`s * #{S | (cycleGraph m).IsNDistIndepSet (d - 1) s S}` and
`m * (m - s * d + s - 1).choose (s - 1)`. -/
theorem card_circularGapTuples_eq_mul_ncard_indepSet {m s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hmsd : s * d ≤ m) :
    (circularGapTuples m s d).card =
      s * {S : Finset (Fin m) | (SimpleGraph.cycleGraph m).IsNDistIndepSet (d - 1) s S}.ncard ∧
    (circularGapTuples m s d).card = m * (m - s * d + s - 1).choose (s - 1) := by
  rw [card_circularGapTuples_of_le hs hd hmsd,
    SimpleGraph.mul_ncard_isNDistIndepSet_cycleGraph hs hd hmsd]
  exact ⟨rfl, rfl⟩

end StructuralExplanation

end Papers.arxiv_2609_23607
