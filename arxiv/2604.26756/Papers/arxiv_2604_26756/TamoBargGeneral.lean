module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giulia Cavicchioni, Eleonora Guerrini, and Julien Lavauzelle, "Locality for codes over integers",
arXiv:2604.26756 (v1), https://arxiv.org/abs/2604.26756. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2604_26756.Preliminaries

import Mathlib.Tactic.FinCases

/-!
# General Integer Tamo--Barg Construction and 6-Modulus Example

This module formalizes in `namespace Papers.arxiv_2604_26756` the general integer Tamo--Barg
construction and Example 3 from Section 5 of Giulia Cavicchioni, Eleonora Guerrini, and Julien
Lavauzelle, *Locality for codes over integers* (`arXiv:2604.26756v1`), proved under standard Lean
axioms:
- the general integer Tamo--Barg polynomial evaluation `tamoBargEval`, message set
  `generalTamoBargMessages`, and code `generalTamoBargCode` (`main.tex` §5, lines 786–794),
  with Chinese Remainder code inclusion (`generalTamoBargCode_subset_image_range`), residue code
  structure (`isResidueCode_generalTamoBargCode`), minimum weighted distance bounds
  (`lt_minDist_generalTamoBargCode`, `le_minDist_generalTamoBargCode`), and a non-vacuity witness
  (`exists_nontrivial_generalTamoBargCode`);
- the 6-modulus construction of Example 3 (`\label{ex:tamo-barg}`, lines 795–835): block index sets
  `block1Indices`, `block2Indices`, block moduli `blockModulus1`, `blockModulus2`,
  `maxBlockModulus`, extremal coordinate moduli `maxCoordModulus`, `minCoordModulus`, Bézout
  identity `exists_bezout_blockModuli`, generator `tamoBargG` (Equation `\eqref{eq:G}`, line 811),
  modular reductions `tamoBargG_emod_blockModulus1` and `tamoBargG_emod_blockModulus2`, upper bound
  `tamoBargG_le_mul` ($G \le u \lambda Q$, line 813), and 6-modulus code `tamoBargCode6`
  (lines 825–831);
- a concrete counterexample (`tamoBargG_emod_blockModulus1_ne_lam1_counterexample`) to the swapped
  block congruence on line 821;
- arithmetic parameter verifications (`tbTableRow1Moduli_properties`,
  `tbTableRow2Moduli_properties`, `tbTableRow3Moduli_properties`) for all three rows of Table 1
  (`\label{tab:paramTB}`, lines 845–851).
-/

public section

open Function

namespace Papers.arxiv_2604_26756

/-! ### Section 5: General integer Tamo--Barg construction -/

/-- Evaluation $\sum_{j < s} a_j G^j$ of an integer polynomial with coefficients `a : Fin s → ℕ` at
the generator integer `G : ℕ`. -/
def tamoBargEval (G : ℕ) {s : ℕ} (a : Fin s → ℕ) : ℕ := ∑ j : Fin s, a j * G ^ (j : ℕ)
theorem tamoBargEval_def (G : ℕ) {s : ℕ} (a : Fin s → ℕ) :
    tamoBargEval G a = ∑ j : Fin s, a j * G ^ (j : ℕ) := by rfl

/-- The message set of the general integer Tamo--Barg code:
$\{c = (\sum_{j < s} a_j G^j) \bmod N \mid 0 \le c < N / D,\ 0 \le a_j < A_j\}$. -/
noncomputable def generalTamoBargMessages {ι : Type*} [Fintype ι] (q : ι → ℕ) {s : ℕ}
    (A : Fin s → ℕ) (G D : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun (c : ℕ) ↦ (c : ℝ) < (amplitude q : ℝ) / (D : ℝ)) (Classical.decPred _)
    ((Fintype.piFinset (fun j : Fin s ↦ Finset.range (A j))).image
      (fun a ↦ tamoBargEval G a % amplitude q))
theorem generalTamoBargMessages_def {ι : Type*} [Fintype ι] (q : ι → ℕ) {s : ℕ}
    (A : Fin s → ℕ) (G D : ℕ) :
    generalTamoBargMessages q A G D =
      @Finset.filter ℕ (fun (c : ℕ) ↦ (c : ℝ) < (amplitude q : ℝ) / (D : ℝ)) (Classical.decPred _)
        ((Fintype.piFinset (fun j : Fin s ↦ Finset.range (A j))).image
          (fun a ↦ tamoBargEval G a % amplitude q)) := by rfl

/-- The general integer Tamo--Barg code
$\mathrm{iTB}_A(q, G, D) \subseteq \prod_{i \in \iota} \mathbb{Z}/q_i\mathbb{Z}$, obtained by
applying `residueMap q` to `generalTamoBargMessages q A G D`. -/
noncomputable def generalTamoBargCode {ι : Type*} [Fintype ι] (q : ι → ℕ) {s : ℕ}
    (A : Fin s → ℕ) (G D : ℕ) : Finset (CodeSpace q) :=
  (generalTamoBargMessages q A G D).image (residueMap q)
theorem generalTamoBargCode_def {ι : Type*} [Fintype ι] (q : ι → ℕ) {s : ℕ}
    (A : Fin s → ℕ) (G D : ℕ) :
    generalTamoBargCode q A G D = (generalTamoBargMessages q A G D).image (residueMap q) := by rfl

@[simp, grind =]
theorem mem_generalTamoBargMessages_iff {ι : Type*} [Fintype ι] {q : ι → ℕ} {s : ℕ}
    {A : Fin s → ℕ} {G D c : ℕ} :
    c ∈ generalTamoBargMessages q A G D ↔
      (∃ a : Fin s → ℕ, (∀ j : Fin s, a j < A j) ∧ tamoBargEval G a % amplitude q = c) ∧
        (c : ℝ) < (amplitude q : ℝ) / (D : ℝ) := by
  simp [generalTamoBargMessages, Fintype.mem_piFinset]

@[simp, grind =]
theorem mem_generalTamoBargCode_iff {ι : Type*} [Fintype ι] {q : ι → ℕ} {s : ℕ}
    {A : Fin s → ℕ} {G D : ℕ} {u : CodeSpace q} :
    u ∈ generalTamoBargCode q A G D ↔
      ∃ c ∈ generalTamoBargMessages q A G D, residueMap q c = u := by
  simp [generalTamoBargCode]

/-- Any natural number `c` satisfying `(c : ℝ) < (amplitude q : ℝ) / (D : ℝ)` is strictly less than
`amplitude q`. -/
theorem lt_amplitude_of_cast_lt_div {ι : Type*} [Fintype ι] {q : ι → ℕ} {D c : ℕ}
    (hc : (c : ℝ) < (amplitude q : ℝ) / (D : ℝ)) : c < amplitude q := by
  have hpos : (0 : ℝ) < (amplitude q : ℝ) / (D : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg c) hc
  have hD0 : D ≠ 0 := by rintro rfl; simp at hpos
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD0
  exact_mod_cast lt_of_lt_of_le hc (div_le_self (Nat.cast_nonneg _) hD1)

/-- Every message integer `c ∈ generalTamoBargMessages q A G D` is strictly less than
`amplitude q`. -/
theorem lt_amplitude_of_mem_generalTamoBargMessages {ι : Type*} [Fintype ι] {q : ι → ℕ} {s : ℕ}
    {A : Fin s → ℕ} {G D c : ℕ} (hc : c ∈ generalTamoBargMessages q A G D) :
    c < amplitude q :=
  lt_amplitude_of_cast_lt_div (mem_generalTamoBargMessages_iff.mp hc).2

/-- `generalTamoBargMessages q A G D` is contained in `Finset.range (amplitude q)`. -/
theorem generalTamoBargMessages_subset_range_amplitude {ι : Type*} [Fintype ι] (q : ι → ℕ) {s : ℕ}
    (A : Fin s → ℕ) (G D : ℕ) :
    generalTamoBargMessages q A G D ⊆ Finset.range (amplitude q) := fun _ hc ↦
  Finset.mem_range.mpr (lt_amplitude_of_mem_generalTamoBargMessages hc)

/-- Whenever `(amplitude q : ℝ) / (D : ℝ) ≤ (K : ℝ)`, every message in
`generalTamoBargMessages q A G D` belongs to `Finset.range K`, so `generalTamoBargCode q A G D` is
contained in the Chinese Remainder image `(Finset.range K).image (residueMap q)`. -/
theorem generalTamoBargCode_subset_image_range {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {s : ℕ} {A : Fin s → ℕ} {G D K : ℕ}
    (hK : (amplitude q : ℝ) / (D : ℝ) ≤ (K : ℝ)) :
    generalTamoBargCode q A G D ⊆ (Finset.range K).image (residueMap q) := by
  rw [generalTamoBargCode_def]
  refine Finset.image_subset_image (fun c hc ↦ Finset.mem_range.mpr ?_)
  exact_mod_cast lt_of_lt_of_le (mem_generalTamoBargMessages_iff.mp hc).2 hK

/-- When the moduli `q` are pairwise coprime, `residueMap q` is injective on
`generalTamoBargMessages q A G D`. -/
theorem injOn_residueMap_generalTamoBargMessages {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {s : ℕ} (A : Fin s → ℕ) (G D : ℕ) (hcop : Pairwise (Nat.Coprime on q)) :
    Set.InjOn (residueMap q) (generalTamoBargMessages q A G D : Set ℕ) :=
  (injOn_residueMap_of_pairwise_coprime hcop).mono
    (Finset.coe_subset.mpr (generalTamoBargMessages_subset_range_amplitude q A G D))

/-- When the moduli `q` are pairwise coprime, `generalTamoBargCode q A G D` is a residue integer
code. -/
theorem isResidueCode_generalTamoBargCode {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {s : ℕ} (A : Fin s → ℕ) (G D : ℕ) (hcop : Pairwise (Nat.Coprime on q)) :
    IsResidueCode q (generalTamoBargCode q A G D) :=
  (isResidueCode_def q _).mpr
    ⟨generalTamoBargMessages q A G D, generalTamoBargMessages_subset_range_amplitude q A G D,
      injOn_residueMap_generalTamoBargMessages A G D hcop, rfl⟩

/-- When the moduli `q` are pairwise coprime, `generalTamoBargCode q A G D` has the same
cardinality as `generalTamoBargMessages q A G D`. -/
theorem card_generalTamoBargCode_eq_card_messages {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {s : ℕ} (A : Fin s → ℕ) (G D : ℕ) (hcop : Pairwise (Nat.Coprime on q)) :
    (generalTamoBargCode q A G D).card = (generalTamoBargMessages q A G D).card := by
  rw [generalTamoBargCode, Finset.card_image_of_injOn]
  exact injOn_residueMap_generalTamoBargMessages A G D hcop

/-- Distinct residue images of integers strictly below `amplitude q / D` have weighted distance
strictly greater than `D` when the moduli are pairwise coprime and at least `2`. -/
theorem lt_weightedDist_of_cast_lt_div {ι : Type*} [Fintype ι] {q : ι → ℕ} {D x y : ℕ}
    (hq : ∀ i, 2 ≤ q i) (hcop : Pairwise (Nat.Coprime on q))
    (hx : (x : ℝ) < (amplitude q : ℝ) / (D : ℝ))
    (hy : (y : ℝ) < (amplitude q : ℝ) / (D : ℝ))
    (hne : residueMap q x ≠ residueMap q y) :
    D < weightedDist q (residueMap q x) (residueMap q y) := by
  classical
  have hxy : x ≠ y := fun h ↦ hne (congrArg (residueMap q) h)
  let I := support (residueMap q x - residueMap q y)
  have hagree : ∀ i ∈ Iᶜ, residueMap q x i = residueMap q y i := by
    intro i hi; dsimp only [I] at hi
    rw [Finset.mem_compl, support_sub_eq_filter_ne, Finset.mem_filter, not_and, not_not] at hi
    exact hi (Finset.mem_univ i)
  have hmod : x % coordWeight q Iᶜ = y % coordWeight q Iᶜ :=
    (residueMap_eq_on_iff_mod_eq (hcop.set_pairwise _)).mp hagree
  have hwt_lt : (coordWeight q Iᶜ : ℝ) < (amplitude q : ℝ) / (D : ℝ) := by
    by_contra hge; push Not at hge
    have hx_lt : x < coordWeight q Iᶜ := by exact_mod_cast lt_of_lt_of_le hx hge
    have hy_lt : y < coordWeight q Iᶜ := by exact_mod_cast lt_of_lt_of_le hy hge
    rw [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt] at hmod
    exact hxy hmod
  have hpos_div : (0 : ℝ) < (amplitude q : ℝ) / (D : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg x) hx
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have hD0 : D ≠ 0 := by rintro rfl; simp at hpos_div
    exact_mod_cast Nat.pos_of_ne_zero hD0
  have hmul_lt : (coordWeight q Iᶜ : ℝ) * (D : ℝ) < (amplitude q : ℝ) :=
    (lt_div_iff₀ hD_pos).mp hwt_lt
  have hamp_eq : (amplitude q : ℝ) = (coordWeight q Iᶜ : ℝ) * (coordWeight q I : ℝ) := by
    exact_mod_cast (coordWeight_compl_mul q I).symm
  rw [hamp_eq] at hmul_lt
  have hIc_pos : (0 : ℝ) < (coordWeight q Iᶜ : ℝ) := by
    exact_mod_cast coordWeight_pos (fun i ↦ lt_of_lt_of_le (by decide : 0 < 2) (hq i)) Iᶜ
  rw [weightedDist_def, weight_def]
  exact_mod_cast lt_of_mul_lt_mul_left hmul_lt hIc_pos.le

/-- When the moduli `q` are pairwise coprime integers $\ge 2$ and `generalTamoBargCode q A G D`
has at least two codewords, its minimum weighted distance is strictly greater than `D`. -/
theorem lt_minDist_generalTamoBargCode {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {s : ℕ} {A : Fin s → ℕ} {G D : ℕ}
    (hq : ∀ i, 2 ≤ q i) (hcop : Pairwise (Nat.Coprime on q))
    (hC : 2 ≤ (generalTamoBargCode q A G D).card) :
    D < minDist q (generalTamoBargCode q A G D) := by
  obtain ⟨u, hu, v, hv, huv, hmin⟩ := exists_mem_minDist hC
  rcases mem_generalTamoBargCode_iff.mp hu with ⟨x, hx, rfl⟩
  rcases mem_generalTamoBargCode_iff.mp hv with ⟨y, hy, rfl⟩
  rw [← hmin]
  exact lt_weightedDist_of_cast_lt_div hq hcop
    (mem_generalTamoBargMessages_iff.mp hx).2 (mem_generalTamoBargMessages_iff.mp hy).2 huv

/-- Under the hypotheses of `lt_minDist_generalTamoBargCode`, the target distance parameter `D` is
a lower bound on `minDist q (generalTamoBargCode q A G D)`. -/
theorem le_minDist_generalTamoBargCode {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {s : ℕ} {A : Fin s → ℕ} {G D : ℕ}
    (hq : ∀ i, 2 ≤ q i) (hcop : Pairwise (Nat.Coprime on q))
    (hC : 2 ≤ (generalTamoBargCode q A G D).card) :
    D ≤ minDist q (generalTamoBargCode q A G D) :=
  (lt_minDist_generalTamoBargCode hq hcop hC).le

/-- Non-vacuity witness for `generalTamoBargCode` and `le_minDist_generalTamoBargCode`: for moduli
`q = ![3, 4, 5]` ($N = 60$), coefficient bounds `A = ![3, 2]`, generator `G = 3`, and target
distance `D = 6`, the code has at least two codewords and minimum weighted distance at least `6`. -/
theorem exists_nontrivial_generalTamoBargCode :
    let q : Fin 3 → ℕ := ![3, 4, 5]
    let A : Fin 2 → ℕ := ![3, 2]
    let C := generalTamoBargCode q A 3 6
    (∀ i, 2 ≤ q i) ∧ Pairwise (Nat.Coprime on q) ∧
      2 ≤ C.card ∧ 6 ≤ minDist q C := by
  dsimp only
  have hq : ∀ i : Fin 3, 2 ≤ (![3, 4, 5] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hcop : Pairwise (Nat.Coprime on (![3, 4, 5] : Fin 3 → ℕ)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hamp : amplitude (![3, 4, 5] : Fin 3 → ℕ) = 60 := by
    rw [amplitude_def, Fin.prod_univ_three]; rfl
  have h0 : 0 ∈ generalTamoBargMessages (![3, 4, 5] : Fin 3 → ℕ) ![3, 2] 3 6 := by
    rw [mem_generalTamoBargMessages_iff, hamp]
    refine ⟨⟨![0, 0], fun j ↦ by fin_cases j <;> decide, ?_⟩, by norm_num⟩
    rw [tamoBargEval_def, Fin.sum_univ_two]; rfl
  have h3 : 3 ∈ generalTamoBargMessages (![3, 4, 5] : Fin 3 → ℕ) ![3, 2] 3 6 := by
    rw [mem_generalTamoBargMessages_iff, hamp]
    refine ⟨⟨![0, 1], fun j ↦ by fin_cases j <;> decide, ?_⟩, by norm_num⟩
    rw [tamoBargEval_def, Fin.sum_univ_two]; rfl
  have hmsg_card : 2 ≤ (generalTamoBargMessages (![3, 4, 5] : Fin 3 → ℕ) ![3, 2] 3 6).card :=
    Finset.one_lt_card.mpr ⟨0, h0, 3, h3, by decide⟩
  have hcard : 2 ≤ (generalTamoBargCode (![3, 4, 5] : Fin 3 → ℕ) ![3, 2] 3 6).card := by
    rwa [card_generalTamoBargCode_eq_card_messages _ _ _ hcop]
  exact ⟨hq, hcop, hcard, le_minDist_generalTamoBargCode hq hcop hcard⟩

/-! ### Example 3: 6-modulus integer Tamo--Barg construction -/

/-- The first coordinate block $\{0, 1, 2\} \subseteq \mathrm{Fin}\ 6$ in Example 3. -/
def block1Indices : Finset (Fin 6) := {0, 1, 2}
theorem block1Indices_def : block1Indices = ({0, 1, 2} : Finset (Fin 6)) := by rfl

/-- The second coordinate block $\{3, 4, 5\} \subseteq \mathrm{Fin}\ 6$ in Example 3. -/
def block2Indices : Finset (Fin 6) := {3, 4, 5}
theorem block2Indices_def : block2Indices = ({3, 4, 5} : Finset (Fin 6)) := by rfl

/-- The first block modulus $Q_1 = q_0 q_1 q_2$. -/
def blockModulus1 (q : Fin 6 → ℕ) : ℕ := q 0 * q 1 * q 2
theorem blockModulus1_def (q : Fin 6 → ℕ) : blockModulus1 q = q 0 * q 1 * q 2 := by rfl

/-- The second block modulus $Q_2 = q_3 q_4 q_5$. -/
def blockModulus2 (q : Fin 6 → ℕ) : ℕ := q 3 * q 4 * q 5
theorem blockModulus2_def (q : Fin 6 → ℕ) : blockModulus2 q = q 3 * q 4 * q 5 := by rfl

/-- `blockModulus1 q` equals the coordinate weight of `block1Indices`. -/
theorem blockModulus1_eq_coordWeight (q : Fin 6 → ℕ) :
    blockModulus1 q = coordWeight q block1Indices := by
  rw [blockModulus1_def, coordWeight_def, block1Indices_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton]; ring

/-- `blockModulus2 q` equals the coordinate weight of `block2Indices`. -/
theorem blockModulus2_eq_coordWeight (q : Fin 6 → ℕ) :
    blockModulus2 q = coordWeight q block2Indices := by
  rw [blockModulus2_def, coordWeight_def, block2Indices_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton]; ring

/-- For `q : Fin 6 → ℕ`, the total amplitude factors as $N = Q_1 Q_2$. -/
theorem amplitude_fin6_eq (q : Fin 6 → ℕ) :
    amplitude q = blockModulus1 q * blockModulus2 q := by
  rw [← coordWeight_univ,
    show (Finset.univ : Finset (Fin 6)) = block1Indices ∪ block2Indices by decide,
    coordWeight_union_disjoint q (by decide), ← blockModulus1_eq_coordWeight,
    ← blockModulus2_eq_coordWeight]

/-- The maximum block modulus $Q = \max\{Q_1, Q_2\}$. -/
def maxBlockModulus (q : Fin 6 → ℕ) : ℕ := max (blockModulus1 q) (blockModulus2 q)
theorem maxBlockModulus_def (q : Fin 6 → ℕ) :
    maxBlockModulus q = max (blockModulus1 q) (blockModulus2 q) := by rfl

/-- The maximum coordinate modulus $q_{\max} = \max_{i \in \mathrm{Fin}\ 6} q_i$. -/
def maxCoordModulus (q : Fin 6 → ℕ) : ℕ := Finset.univ.sup' Finset.univ_nonempty q
theorem maxCoordModulus_def (q : Fin 6 → ℕ) :
    maxCoordModulus q = Finset.univ.sup' Finset.univ_nonempty q := by rfl

/-- The minimum coordinate modulus $q_{\min} = \min_{i \in \mathrm{Fin}\ 6} q_i$. -/
def minCoordModulus (q : Fin 6 → ℕ) : ℕ := Finset.univ.inf' Finset.univ_nonempty q
theorem minCoordModulus_def (q : Fin 6 → ℕ) :
    minCoordModulus q = Finset.univ.inf' Finset.univ_nonempty q := by rfl

theorem blockModulus1_le_maxBlockModulus (q : Fin 6 → ℕ) :
    blockModulus1 q ≤ maxBlockModulus q := le_max_left _ _
theorem blockModulus2_le_maxBlockModulus (q : Fin 6 → ℕ) :
    blockModulus2 q ≤ maxBlockModulus q := le_max_right _ _
theorem le_maxCoordModulus (q : Fin 6 → ℕ) (i : Fin 6) :
    q i ≤ maxCoordModulus q := Finset.le_sup' q (Finset.mem_univ i)
theorem minCoordModulus_le (q : Fin 6 → ℕ) (i : Fin 6) :
    minCoordModulus q ≤ q i := Finset.inf'_le q (Finset.mem_univ i)
theorem two_le_minCoordModulus {q : Fin 6 → ℕ} (hq : ∀ i, 2 ≤ q i) :
    2 ≤ minCoordModulus q := Finset.le_inf' Finset.univ_nonempty q (fun i _ ↦ hq i)
theorem two_le_maxCoordModulus {q : Fin 6 → ℕ} (hq : ∀ i, 2 ≤ q i) :
    2 ≤ maxCoordModulus q := (hq 0).trans (le_maxCoordModulus q 0)
theorem eight_le_blockModulus1 {q : Fin 6 → ℕ} (hq : ∀ i, 2 ≤ q i) : 8 ≤ blockModulus1 q := by
  rw [blockModulus1_def]; exact Nat.mul_le_mul (Nat.mul_le_mul (hq 0) (hq 1)) (hq 2)
theorem eight_le_blockModulus2 {q : Fin 6 → ℕ} (hq : ∀ i, 2 ≤ q i) : 8 ≤ blockModulus2 q := by
  rw [blockModulus2_def]; exact Nat.mul_le_mul (Nat.mul_le_mul (hq 3) (hq 4)) (hq 5)
theorem eight_le_maxBlockModulus {q : Fin 6 → ℕ} (hq : ∀ i, 2 ≤ q i) : 8 ≤ maxBlockModulus q :=
  (eight_le_blockModulus1 hq).trans (blockModulus1_le_maxBlockModulus q)

/-- If `q : Fin 6 → ℕ` is pairwise coprime, then `blockModulus1 q` and `blockModulus2 q` are
coprime. -/
theorem coprime_blockModulus1_blockModulus2 {q : Fin 6 → ℕ}
    (hcop : Pairwise (Nat.Coprime on q)) :
    Nat.Coprime (blockModulus1 q) (blockModulus2 q) := by
  rw [blockModulus1_def, blockModulus2_def]
  have h (i j : Fin 6) (hij : i ≠ j) : Nat.Coprime (q i) (q j) := hcop hij
  exact ((h 0 3 (by decide)).mul_left (h 1 3 (by decide)) |>.mul_left (h 2 3 (by decide))).mul_right
    ((h 0 4 (by decide)).mul_left (h 1 4 (by decide)) |>.mul_left (h 2 4 (by decide))) |>.mul_right
    ((h 0 5 (by decide)).mul_left (h 1 5 (by decide)) |>.mul_left (h 2 5 (by decide)))

/-- Bézout's identity for the two block moduli $Q_1$ and $Q_2$: when `q` is pairwise coprime,
there exist integers $u_1, u_2 \in \mathbb{Z}$ such that $u_1 Q_1 + u_2 Q_2 = 1$. -/
theorem exists_bezout_blockModuli {q : Fin 6 → ℕ} (hcop : Pairwise (Nat.Coprime on q)) :
    ∃ u₁ u₂ : ℤ, u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1 := by
  refine ⟨(blockModulus1 q).gcdA (blockModulus2 q),
    (blockModulus1 q).gcdB (blockModulus2 q), ?_⟩
  have hgcd := (coprime_blockModulus1_blockModulus2 hcop).gcd_eq_one
  have hab := Nat.gcd_eq_gcd_ab (blockModulus1 q) (blockModulus2 q)
  rw [hgcd, Nat.cast_one] at hab; linarith

/-- The integer Tamo--Barg generator $G = u_1 \lambda_1 Q_1 + u_2 \lambda_2 Q_2$. -/
def tamoBargG (q : Fin 6 → ℕ) (u₁ u₂ : ℤ) (lam₁ lam₂ : ℕ) : ℤ :=
  u₁ * (lam₁ : ℤ) * (blockModulus1 q : ℤ) + u₂ * (lam₂ : ℤ) * (blockModulus2 q : ℤ)
theorem tamoBargG_def (q : Fin 6 → ℕ) (u₁ u₂ : ℤ) (lam₁ lam₂ : ℕ) :
    tamoBargG q u₁ u₂ lam₁ lam₂ =
      u₁ * (lam₁ : ℤ) * (blockModulus1 q : ℤ) + u₂ * (lam₂ : ℤ) * (blockModulus2 q : ℤ) := by rfl

/-- When $u_1 Q_1 + u_2 Q_2 = 1$, reducing $G = u_1 \lambda_1 Q_1 + u_2 \lambda_2 Q_2$ modulo
$Q_1$ yields $\lambda_2 \bmod Q_1$. -/
theorem tamoBargG_emod_blockModulus1 {q : Fin 6 → ℕ} {u₁ u₂ : ℤ} (lam₁ lam₂ : ℕ)
    (hbez : u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1) :
    tamoBargG q u₁ u₂ lam₁ lam₂ % (blockModulus1 q : ℤ) =
      (lam₂ : ℤ) % (blockModulus1 q : ℤ) := by
  have heq : tamoBargG q u₁ u₂ lam₁ lam₂ =
      (lam₂ : ℤ) + (u₁ * ((lam₁ : ℤ) - (lam₂ : ℤ))) * (blockModulus1 q : ℤ) := by
    calc tamoBargG q u₁ u₂ lam₁ lam₂
        = u₁ * (lam₁ : ℤ) * (blockModulus1 q : ℤ) +
            (lam₂ : ℤ) * (u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ)) -
            (lam₂ : ℤ) * u₁ * (blockModulus1 q : ℤ) := by rw [tamoBargG_def]; ring
      _ = (lam₂ : ℤ) + (u₁ * ((lam₁ : ℤ) - (lam₂ : ℤ))) * (blockModulus1 q : ℤ) := by
            rw [hbez]; ring
  rw [heq, Int.add_mul_emod_self_right]

/-- When $u_1 Q_1 + u_2 Q_2 = 1$, reducing $G = u_1 \lambda_1 Q_1 + u_2 \lambda_2 Q_2$ modulo
$Q_2$ yields $\lambda_1 \bmod Q_2$. -/
theorem tamoBargG_emod_blockModulus2 {q : Fin 6 → ℕ} {u₁ u₂ : ℤ} (lam₁ lam₂ : ℕ)
    (hbez : u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1) :
    tamoBargG q u₁ u₂ lam₁ lam₂ % (blockModulus2 q : ℤ) =
      (lam₁ : ℤ) % (blockModulus2 q : ℤ) := by
  have heq : tamoBargG q u₁ u₂ lam₁ lam₂ =
      (lam₁ : ℤ) + (u₂ * ((lam₂ : ℤ) - (lam₁ : ℤ))) * (blockModulus2 q : ℤ) := by
    calc tamoBargG q u₁ u₂ lam₁ lam₂
        = (lam₁ : ℤ) * (u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ)) -
            (lam₁ : ℤ) * u₂ * (blockModulus2 q : ℤ) +
            u₂ * (lam₂ : ℤ) * (blockModulus2 q : ℤ) := by rw [tamoBargG_def]; ring
      _ = (lam₁ : ℤ) + (u₂ * ((lam₂ : ℤ) - (lam₁ : ℤ))) * (blockModulus2 q : ℤ) := by
            rw [hbez]; ring
  rw [heq, Int.add_mul_emod_self_right]

/-- Upper bound on the generator $G$: when $u_1 Q_1 + u_2 Q_2 = 1$ and $q_i \ge 2$, one of
$u_1, u_2$ is non-positive, so
$G \le \max(|u_1|, |u_2|) \cdot \max(\lambda_1, \lambda_2) \cdot Q$. -/
theorem tamoBargG_le_mul {q : Fin 6 → ℕ} {u₁ u₂ : ℤ} {lam₁ lam₂ : ℕ}
    (hq : ∀ i, 2 ≤ q i)
    (hbez : u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1) :
    tamoBargG q u₁ u₂ lam₁ lam₂ ≤
      max |u₁| |u₂| * (max lam₁ lam₂ : ℤ) * (maxBlockModulus q : ℤ) := by
  have hQ1 : (1 : ℤ) ≤ (blockModulus1 q : ℤ) := by
    exact_mod_cast (by decide : 1 ≤ 8).trans (eight_le_blockModulus1 hq)
  have hQ2 : (1 : ℤ) ≤ (blockModulus2 q : ℤ) := by
    exact_mod_cast (by decide : 1 ≤ 8).trans (eight_le_blockModulus2 hq)
  have hu : u₁ ≤ 0 ∨ u₂ ≤ 0 := by
    by_contra! hpos
    have h1 : (1 : ℤ) ≤ u₁ * (blockModulus1 q : ℤ) := by nlinarith [hpos.1]
    have h2 : (1 : ℤ) ≤ u₂ * (blockModulus2 q : ℤ) := by nlinarith [hpos.2]
    linarith
  have hmax_u_nonneg : (0 : ℤ) ≤ max |u₁| |u₂| := le_trans (abs_nonneg u₁) (le_max_left _ _)
  have hmax_lam_nonneg : (0 : ℤ) ≤ (max lam₁ lam₂ : ℤ) :=
    le_trans (Nat.cast_nonneg lam₁) (le_max_left _ _)
  rw [tamoBargG_def]
  rcases hu with hu₁ | hu₂
  · have hterm1 : u₁ * (lam₁ : ℤ) * (blockModulus1 q : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hu₁ (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have hterm2 := mul_le_mul (mul_le_mul ((le_abs_self u₂).trans (le_max_right _ _))
      (le_max_right (lam₁ : ℤ) (lam₂ : ℤ)) (Nat.cast_nonneg _) hmax_u_nonneg)
      (Int.ofNat_le.mpr (blockModulus2_le_maxBlockModulus q)) (Nat.cast_nonneg _)
      (mul_nonneg hmax_u_nonneg hmax_lam_nonneg)
    linarith
  · have hterm2 : u₂ * (lam₂ : ℤ) * (blockModulus2 q : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hu₂ (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have hterm1 := mul_le_mul (mul_le_mul ((le_abs_self u₁).trans (le_max_left _ _))
      (le_max_left (lam₁ : ℤ) (lam₂ : ℤ)) (Nat.cast_nonneg _) hmax_u_nonneg)
      (Int.ofNat_le.mpr (blockModulus1_le_maxBlockModulus q)) (Nat.cast_nonneg _)
      (mul_nonneg hmax_u_nonneg hmax_lam_nonneg)
    linarith

/-- The message set of the 6-modulus integer Tamo--Barg code in Example 3:
$\{c = a + b G \mid 0 \le a + b G < N / D,\ 0 \le a + b \lambda < N / (Q q_{\max})\}$. -/
noncomputable def tamoBargMessages6 (q : Fin 6 → ℕ) (G lam D : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun c ↦
    ∃ a b : ℕ, c = a + b * G ∧
      ((a + b * G : ℕ) : ℝ) < (amplitude q : ℝ) / (D : ℝ) ∧
      ((a + b * lam : ℕ) : ℝ) <
        (amplitude q : ℝ) / ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)))
    (Classical.decPred _) (Finset.range (amplitude q))
theorem tamoBargMessages6_def (q : Fin 6 → ℕ) (G lam D : ℕ) :
    tamoBargMessages6 q G lam D =
      @Finset.filter ℕ (fun c ↦
        ∃ a b : ℕ, c = a + b * G ∧
          ((a + b * G : ℕ) : ℝ) < (amplitude q : ℝ) / (D : ℝ) ∧
          ((a + b * lam : ℕ) : ℝ) <
            (amplitude q : ℝ) / ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)))
        (Classical.decPred _) (Finset.range (amplitude q)) := by rfl

/-- The 6-modulus integer Tamo--Barg code
$\mathcal{C} \subseteq \prod_{i < 6} \mathbb{Z}/q_i\mathbb{Z}$ from Example 3, defined as the image
of `tamoBargMessages6 q G lam D` under `residueMap q`. -/
noncomputable def tamoBargCode6 (q : Fin 6 → ℕ) (G lam D : ℕ) : Finset (CodeSpace q) :=
  (tamoBargMessages6 q G lam D).image (residueMap q)
theorem tamoBargCode6_def (q : Fin 6 → ℕ) (G lam D : ℕ) :
    tamoBargCode6 q G lam D = (tamoBargMessages6 q G lam D).image (residueMap q) := by rfl

@[simp, grind =]
theorem mem_tamoBargMessages6_iff {q : Fin 6 → ℕ} {G lam D c : ℕ} :
    c ∈ tamoBargMessages6 q G lam D ↔
      ∃ a b : ℕ, c = a + b * G ∧
        ((a + b * G : ℕ) : ℝ) < (amplitude q : ℝ) / (D : ℝ) ∧
        ((a + b * lam : ℕ) : ℝ) <
          (amplitude q : ℝ) / ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)) := by
  classical
  rw [tamoBargMessages6_def, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨a, b, rfl, hD, _⟩; exact lt_amplitude_of_cast_lt_div hD

@[simp, grind =]
theorem mem_tamoBargCode6_iff {q : Fin 6 → ℕ} {G lam D : ℕ} {u : CodeSpace q} :
    u ∈ tamoBargCode6 q G lam D ↔ ∃ c ∈ tamoBargMessages6 q G lam D, residueMap q c = u := by
  simp [tamoBargCode6]

theorem tamoBargMessages6_subset_range_amplitude (q : Fin 6 → ℕ) (G lam D : ℕ) :
    tamoBargMessages6 q G lam D ⊆ Finset.range (amplitude q) := by
  classical
  rw [tamoBargMessages6_def]; exact Finset.filter_subset _ _

/-- When the moduli `q : Fin 6 → ℕ` are pairwise coprime, `residueMap q` is injective on
`tamoBargMessages6 q G lam D`. -/
theorem injOn_residueMap_tamoBargMessages6 {q : Fin 6 → ℕ} (G lam D : ℕ)
    (hcop : Pairwise (Nat.Coprime on q)) :
    Set.InjOn (residueMap q) (tamoBargMessages6 q G lam D : Set ℕ) :=
  (injOn_residueMap_of_pairwise_coprime hcop).mono
    (Finset.coe_subset.mpr (tamoBargMessages6_subset_range_amplitude q G lam D))

/-- When the moduli `q : Fin 6 → ℕ` are pairwise coprime, `tamoBargCode6 q G lam D` is a residue
integer code. -/
theorem isResidueCode_tamoBargCode6 {q : Fin 6 → ℕ} (G lam D : ℕ)
    (hcop : Pairwise (Nat.Coprime on q)) :
    IsResidueCode q (tamoBargCode6 q G lam D) :=
  (isResidueCode_def q _).mpr
    ⟨tamoBargMessages6 q G lam D, tamoBargMessages6_subset_range_amplitude q G lam D,
      injOn_residueMap_tamoBargMessages6 G lam D hcop, rfl⟩

/-- When the moduli `q : Fin 6 → ℕ` are pairwise coprime, the cardinality of
`tamoBargCode6 q G lam D` equals the cardinality of `tamoBargMessages6 q G lam D`. -/
theorem card_tamoBargCode6_eq_card_messages {q : Fin 6 → ℕ}
    (G lam D : ℕ) (hcop : Pairwise (Nat.Coprime on q)) :
    (tamoBargCode6 q G lam D).card = (tamoBargMessages6 q G lam D).card := by
  rw [tamoBargCode6_def, Finset.card_image_of_injOn]
  exact injOn_residueMap_tamoBargMessages6 G lam D hcop

/-- When `q : Fin 6 → ℕ` are pairwise coprime integers $\ge 2$ and `tamoBargCode6 q G lam D` has at
least two codewords, its minimum weighted distance is strictly greater than `D`. -/
theorem lt_minDist_tamoBargCode6 {q : Fin 6 → ℕ}
    {G lam D : ℕ} (hq : ∀ i, 2 ≤ q i) (hcop : Pairwise (Nat.Coprime on q))
    (hC : 2 ≤ (tamoBargCode6 q G lam D).card) :
    D < minDist q (tamoBargCode6 q G lam D) := by
  obtain ⟨u, hu, v, hv, huv, hmin⟩ := exists_mem_minDist hC
  rcases mem_tamoBargCode6_iff.mp hu with ⟨x, hx, rfl⟩
  rcases mem_tamoBargCode6_iff.mp hv with ⟨y, hy, rfl⟩
  rcases mem_tamoBargMessages6_iff.mp hx with ⟨a₁, b₁, rfl, hxD, _⟩
  rcases mem_tamoBargMessages6_iff.mp hy with ⟨a₂, b₂, rfl, hyD, _⟩
  rw [← hmin]; exact lt_weightedDist_of_cast_lt_div hq hcop hxD hyD huv

/-- When `q : Fin 6 → ℕ` are pairwise coprime integers $\ge 2$ and `tamoBargCode6 q G lam D` has at
least two codewords, its minimum weighted distance is at least `D`. -/
theorem minDist_tamoBargCode6_ge {q : Fin 6 → ℕ}
    {G lam D : ℕ} (hq : ∀ i, 2 ≤ q i) (hcop : Pairwise (Nat.Coprime on q))
    (hC : 2 ≤ (tamoBargCode6 q G lam D).card) :
    D ≤ minDist q (tamoBargCode6 q G lam D) :=
  (lt_minDist_tamoBargCode6 hq hcop hC).le

/-! ### Erratum 5a: Concrete counterexample to the swapped block congruence -/

/-- The concrete 6-tuple of moduli `(5, 11, 13, 6, 7, 17)` witnessing that
$G = u_1 \lambda_1 Q_1 + u_2 \lambda_2 Q_2$ satisfies $c \equiv a + b \lambda_2 \pmod{Q_1}$ and
$c \equiv a + b \lambda_1 \pmod{Q_2}$ rather than $a + b \lambda_1 \pmod{Q_1}$. -/
def tbCounterexampleModuli : Fin 6 → ℕ := ![5, 11, 13, 6, 7, 17]
theorem tbCounterexampleModuli_def : tbCounterexampleModuli = ![5, 11, 13, 6, 7, 17] := by rfl

/-- Counterexample to the swapped block congruence $c \bmod Q_1 = a + \lambda_1 b$: for
`q = tbCounterexampleModuli`, $u_1 = 1$, $u_2 = -1$, $\lambda_1 = 2$, $\lambda_2 = 1$, $G = 716$,
$a = 0$, $b = 1$, $c = 716$, we have $c \bmod Q_1 = 1 = a + b \lambda_2 \ne 2 = a + b \lambda_1$ and
$c \bmod Q_2 = 2 = a + b \lambda_1 \ne 1 = a + b \lambda_2$. -/
theorem tamoBargG_emod_blockModulus1_ne_lam1_counterexample :
    let q := tbCounterexampleModuli
    let u₁ : ℤ := 1
    let u₂ : ℤ := -1
    let lam₁ : ℕ := 2
    let lam₂ : ℕ := 1
    let lam : ℕ := 2
    let G : ℕ := 716
    let D : ℕ := 1
    let a : ℕ := 0
    let b : ℕ := 1
    let c : ℕ := 716
    ((∀ i, 2 ≤ q i) ∧ Pairwise (Nat.Coprime on q)) ∧
      u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1 ∧
      tamoBargG q u₁ u₂ lam₁ lam₂ = (G : ℤ) ∧
      c ∈ tamoBargMessages6 q G lam D ∧
      (c % blockModulus1 q = a + b * lam₂ ∧ c % blockModulus1 q ≠ a + b * lam₁) ∧
      (c % blockModulus2 q = a + b * lam₁ ∧ c % blockModulus2 q ≠ a + b * lam₂) := by
  dsimp only
  have hq : ∀ i : Fin 6, 2 ≤ tbCounterexampleModuli i := fun i ↦ by fin_cases i <;> decide
  have hcop : Pairwise (Nat.Coprime on tbCounterexampleModuli) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hamp : amplitude tbCounterexampleModuli = 510510 := by rw [amplitude_fin6_eq]; decide
  have hmem : 716 ∈ tamoBargMessages6 tbCounterexampleModuli 716 2 1 := by
    rw [mem_tamoBargMessages6_iff, hamp,
      show maxBlockModulus tbCounterexampleModuli = 715 by decide,
      show maxCoordModulus tbCounterexampleModuli = 17 by decide]
    exact ⟨0, 1, by decide, by norm_num, by norm_num⟩
  exact ⟨⟨hq, hcop⟩, by decide, by decide, hmem, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-! ### Table 1: Arithmetic parameter verifications -/

/-- The concrete 6-tuple of moduli `(37, 41, 47, 23, 31, 50)` from the first row of Table 1. -/
def tbTableRow1Moduli : Fin 6 → ℕ := ![37, 41, 47, 23, 31, 50]
theorem tbTableRow1Moduli_def : tbTableRow1Moduli = ![37, 41, 47, 23, 31, 50] := by rfl

/-- Arithmetic parameters for Row 1 of Table 1 ($Q_1 = 71299$, $Q_2 = 35650$, $Q = 71299$,
$q_{\max} = 50$, $q_{\min} = 23$). -/
theorem tbTableRow1Moduli_properties :
    (∀ i, 2 ≤ tbTableRow1Moduli i) ∧ Pairwise (Nat.Coprime on tbTableRow1Moduli) ∧
      blockModulus1 tbTableRow1Moduli = 71299 ∧ blockModulus2 tbTableRow1Moduli = 35650 ∧
      maxBlockModulus tbTableRow1Moduli = 71299 ∧ maxCoordModulus tbTableRow1Moduli = 50 ∧
      minCoordModulus tbTableRow1Moduli = 23 :=
  ⟨fun i ↦ by fin_cases i <;> decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- The concrete 6-tuple of moduli `(59, 71, 79, 61, 67, 73)` from the second row of Table 1. -/
def tbTableRow2Moduli : Fin 6 → ℕ := ![59, 71, 79, 61, 67, 73]
theorem tbTableRow2Moduli_def : tbTableRow2Moduli = ![59, 71, 79, 61, 67, 73] := by rfl

/-- Arithmetic parameters for Row 2 of Table 1 ($Q_1 = 330931$, $Q_2 = 298351$, $Q = 330931$,
$q_{\max} = 79$, $q_{\min} = 59$). -/
theorem tbTableRow2Moduli_properties :
    (∀ i, 2 ≤ tbTableRow2Moduli i) ∧ Pairwise (Nat.Coprime on tbTableRow2Moduli) ∧
      blockModulus1 tbTableRow2Moduli = 330931 ∧ blockModulus2 tbTableRow2Moduli = 298351 ∧
      maxBlockModulus tbTableRow2Moduli = 330931 ∧ maxCoordModulus tbTableRow2Moduli = 79 ∧
      minCoordModulus tbTableRow2Moduli = 59 :=
  ⟨fun i ↦ by fin_cases i <;> decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- The concrete 6-tuple of moduli `(97, 107, 113, 101, 103, 109)` from the third row of Table 1. -/
def tbTableRow3Moduli : Fin 6 → ℕ := ![97, 107, 113, 101, 103, 109]
theorem tbTableRow3Moduli_def : tbTableRow3Moduli = ![97, 107, 113, 101, 103, 109] := by rfl

/-- Arithmetic parameters for Row 3 of Table 1 ($Q_1 = 1172827$, $Q_2 = 1133927$, $Q = 1172827$,
$q_{\max} = 113$, $q_{\min} = 97$). -/
theorem tbTableRow3Moduli_properties :
    (∀ i, 2 ≤ tbTableRow3Moduli i) ∧ Pairwise (Nat.Coprime on tbTableRow3Moduli) ∧
      blockModulus1 tbTableRow3Moduli = 1172827 ∧ blockModulus2 tbTableRow3Moduli = 1133927 ∧
      maxBlockModulus tbTableRow3Moduli = 1172827 ∧ maxCoordModulus tbTableRow3Moduli = 113 ∧
      minCoordModulus tbTableRow3Moduli = 97 :=
  ⟨fun i ↦ by fin_cases i <;> decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide,
    by decide, by decide, by decide, by decide, by decide⟩

end Papers.arxiv_2604_26756
