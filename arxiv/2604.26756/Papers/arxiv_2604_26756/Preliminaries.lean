module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giulia Cavicchioni, Eleonora Guerrini, and Julien Lavauzelle, "Locality for codes over integers",
arXiv:2604.26756 (v1), https://arxiv.org/abs/2604.26756. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic

/-!
# Preliminaries for Codes over the Integers

This module formalizes the foundational definitions and preliminary results from Section 2 of
Giulia Cavicchioni, Eleonora Guerrini, and Julien Lavauzelle, *Locality for codes over integers*
(`arXiv:2604.26756v1`):
- the ambient mixed-radix space `CodeSpace q := ∀ i : ι, ZMod (q i)`, amplitude `amplitude q`,
  and coordinate subset weight `coordWeight q I` (§2.1);
- codeword support `support`, codeword weight `weight`, weighted distance `weightedDist`, and
  minimum weighted distance `minDist` (Definitions 1 and 2);
- code puncturing `punctureCode`, coordinate restriction `restrictCode`, code shortening
  `shortenCode`, and punctured shortening `puncturedShortenCode` (§2.1);
- the Singleton bound for integer codes (`singleton_bound_mul`, `singleton_bound`,
  `minDist_le_sInf_coordWeight_gt`, `minDist_le_amplitude_mul_max_div_card`, Theorem 2.1);
- the residue map `residueMap`, residue integer codes `IsResidueCode` (Definition 3), Chinese
  Remainder codes `chineseRemainderCode` (Definition 4), and the exact minimum weighted distance
  formula for Chinese Remainder codes (`minDist_chineseRemainderCode`, Theorem 2.2).

## Main declarations

- `Papers.arxiv_2604_26756.CodeSpace`, `Papers.arxiv_2604_26756.amplitude`,
  `Papers.arxiv_2604_26756.coordWeight`
- `Papers.arxiv_2604_26756.support`, `Papers.arxiv_2604_26756.weight`,
  `Papers.arxiv_2604_26756.weightedDist`, `Papers.arxiv_2604_26756.minDist`
- `Papers.arxiv_2604_26756.puncture`, `Papers.arxiv_2604_26756.punctureCode`,
  `Papers.arxiv_2604_26756.restrict`, `Papers.arxiv_2604_26756.restrictCode`,
  `Papers.arxiv_2604_26756.shortenCode`, `Papers.arxiv_2604_26756.puncturedShortenCode`
- `Papers.arxiv_2604_26756.singleton_bound_mul`, `Papers.arxiv_2604_26756.singleton_bound`,
  `Papers.arxiv_2604_26756.minDist_le_coordWeight_of_gt`,
  `Papers.arxiv_2604_26756.minDist_le_sInf_coordWeight_gt`,
  `Papers.arxiv_2604_26756.minDist_le_amplitude_mul_max_div_card`
- `Papers.arxiv_2604_26756.residueMap`, `Papers.arxiv_2604_26756.IsResidueCode`,
  `Papers.arxiv_2604_26756.chineseRemainderCode`,
  `Papers.arxiv_2604_26756.minDist_chineseRemainderCode`,
  `Papers.arxiv_2604_26756.exists_chineseRemainderCode_minDist_gt_amplitude_div_card`

## Source correspondence

- §2.1 Definition 1 (`support`, `weight`, `weightedDist`) and Definition 2 (`minDist`)
- §2.1 Theorem 2.1: `singleton_bound_mul`, `singleton_bound`,
  `minDist_le_sInf_coordWeight_gt`, `minDist_le_amplitude_mul_max_div_card`
- §2.2 Definition 3 (`IsResidueCode`), Definition 4 (`chineseRemainderCode`), and Theorem 2.2
  (`minDist_chineseRemainderCode`)

## Formalization Notes

- In §2.1 line 212, the prose after Theorem 2.1 notes that
  $D \le \min\{\mathrm{wt}(I) \mid I \subseteq [1,n],\, \mathrm{wt}(I) > N/K\}$ "implies that
  $D < N/K$". Since the minimum ranges over subsets with $\mathrm{wt}(I) > N/K$, codes achieving
  the bound (including Chinese Remainder codes by Theorem 2.2) instead satisfy $D > N/K$
  (`exists_chineseRemainderCode_minDist_gt_amplitude_div_card`); the universal upper bound taking
  one additional coordinate factor is $D \le N q_{\max} / K$
  (`minDist_le_amplitude_mul_max_div_card`).
-/

public section

open Function

namespace Papers.arxiv_2604_26756

/-! ### Section 2.1: Ambient space, amplitude, and coordinate weight -/

/-- The ambient product space $\prod_{i \in \iota} \mathbb{Z}/q_i\mathbb{Z}$ of an integer code
with coordinate moduli $q : \iota \to \mathbb{N}$. -/
abbrev CodeSpace {ι : Type*} (q : ι → ℕ) : Type _ := ∀ i : ι, ZMod (q i)

/-- The amplitude $N = \prod_{i \in \iota} q_i$ of the ambient space `CodeSpace q`. -/
def amplitude {ι : Type*} [Fintype ι] (q : ι → ℕ) : ℕ := ∏ i : ι, q i

theorem amplitude_def {ι : Type*} [Fintype ι] (q : ι → ℕ) : amplitude q = ∏ i : ι, q i := by rfl

theorem amplitude_pos {ι : Type*} [Fintype ι] {q : ι → ℕ} (hq : ∀ i, 0 < q i) :
    0 < amplitude q := Finset.prod_pos (fun i _ ↦ hq i)

/-- The cardinality of the ambient space `CodeSpace q` equals `amplitude q` when all moduli are
nonzero. -/
theorem card_codeSpace {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) [∀ i, NeZero (q i)] :
    Fintype.card (CodeSpace q) = amplitude q := by simp [amplitude]

/-- The cardinality of any finite integer code `C` is at most `amplitude q`. -/
theorem card_code_le_amplitude {ι : Type*} [Fintype ι] {q : ι → ℕ} [∀ i, NeZero (q i)]
    (C : Finset (CodeSpace q)) : C.card ≤ amplitude q := by
  classical
  exact C.card_le_univ.trans_eq (card_codeSpace q)

/-- The multiplicative coordinate weight $\mathrm{wt}(I) = \prod_{i \in I} q_i$ of a subset of
coordinates $I$. -/
def coordWeight {ι : Type*} (q : ι → ℕ) (I : Finset ι) : ℕ := ∏ i ∈ I, q i

theorem coordWeight_def {ι : Type*} (q : ι → ℕ) (I : Finset ι) :
    coordWeight q I = ∏ i ∈ I, q i := by rfl

@[simp, grind =]
theorem coordWeight_empty {ι : Type*} (q : ι → ℕ) : coordWeight q (∅ : Finset ι) = 1 :=
  Finset.prod_empty

@[simp, grind =]
theorem coordWeight_singleton {ι : Type*} (q : ι → ℕ) (i : ι) :
    coordWeight q ({i} : Finset ι) = q i := Finset.prod_singleton q i

@[simp, grind =]
theorem coordWeight_univ {ι : Type*} [Fintype ι] (q : ι → ℕ) :
    coordWeight q (Finset.univ : Finset ι) = amplitude q := by rfl

theorem coordWeight_pos {ι : Type*} {q : ι → ℕ} (hq : ∀ i, 0 < q i) (I : Finset ι) :
    0 < coordWeight q I := Finset.prod_pos (fun i _ ↦ hq i)

theorem coordWeight_insert {ι : Type*} [DecidableEq ι] (q : ι → ℕ) {i : ι} {I : Finset ι}
    (hi : i ∉ I) : coordWeight q (insert i I) = q i * coordWeight q I :=
  Finset.prod_insert hi

theorem coordWeight_union_disjoint {ι : Type*} [DecidableEq ι] (q : ι → ℕ) {I J : Finset ι}
    (h : Disjoint I J) : coordWeight q (I ∪ J) = coordWeight q I * coordWeight q J :=
  Finset.prod_union h

theorem coordWeight_compl_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) (I : Finset ι) :
    coordWeight q Iᶜ * coordWeight q I = amplitude q :=
  Finset.prod_compl_mul_prod I q

theorem coordWeight_mono {ι : Type*} {q : ι → ℕ} {I J : Finset ι}
    (hq : ∀ i, 1 ≤ q i) (hIJ : I ⊆ J) : coordWeight q I ≤ coordWeight q J :=
  Finset.prod_le_prod_of_subset_of_one_le hIJ (fun i _ _ ↦ hq i)

/-! ### Definitions 1 and 2: Support, weight, weighted distance, and minimum distance -/

/-- The support $\mathrm{supp}(a) = \{i \in \iota \mid a_i \ne 0\}$ of a vector
`a : CodeSpace q`. -/
def support {ι : Type*} [Fintype ι] {q : ι → ℕ} (a : CodeSpace q) : Finset ι :=
  Finset.univ.filter (fun i ↦ a i ≠ 0)

theorem support_def {ι : Type*} [Fintype ι] {q : ι → ℕ} (a : CodeSpace q) :
    support a = Finset.univ.filter (fun i ↦ a i ≠ 0) := by rfl

@[simp, grind =]
theorem mem_support_iff {ι : Type*} [Fintype ι] {q : ι → ℕ} {a : CodeSpace q} {i : ι} :
    i ∈ support a ↔ a i ≠ 0 := by simp [support]

@[simp, grind =]
theorem support_zero {ι : Type*} [Fintype ι] {q : ι → ℕ} : support (0 : CodeSpace q) = ∅ := by
  ext i; simp

theorem support_eq_empty_iff {ι : Type*} [Fintype ι] {q : ι → ℕ} {a : CodeSpace q} :
    support a = ∅ ↔ a = 0 := by simp [Finset.ext_iff, funext_iff]

/-- The multiplicative weight
$\mathrm{wt}(a) = \mathrm{wt}(\mathrm{supp}(a)) = \prod_{a_i \ne 0} q_i$ of a vector
`a : CodeSpace q`. -/
def weight {ι : Type*} [Fintype ι] (q : ι → ℕ) (a : CodeSpace q) : ℕ :=
  coordWeight q (support a)

theorem weight_def {ι : Type*} [Fintype ι] (q : ι → ℕ) (a : CodeSpace q) :
    weight q a = coordWeight q (support a) := by rfl

@[simp, grind =]
theorem weight_zero {ι : Type*} [Fintype ι] (q : ι → ℕ) : weight q (0 : CodeSpace q) = 1 := by
  simp [weight]

/-- The weighted distance $D(a, b) = \mathrm{wt}(a - b) = \prod_{a_i \ne b_i} q_i$ between two
vectors `a b : CodeSpace q`. -/
def weightedDist {ι : Type*} [Fintype ι] (q : ι → ℕ) (a b : CodeSpace q) : ℕ :=
  weight q (a - b)

theorem weightedDist_def {ι : Type*} [Fintype ι] (q : ι → ℕ) (a b : CodeSpace q) :
    weightedDist q a b = weight q (a - b) := by rfl

theorem support_sub_eq_filter_ne {ι : Type*} [Fintype ι] {q : ι → ℕ} (a b : CodeSpace q) :
    support (a - b) = Finset.univ.filter (fun i ↦ a i ≠ b i) := by
  ext i; simp [sub_eq_zero]

theorem weightedDist_eq_prod_ne {ι : Type*} [Fintype ι] (q : ι → ℕ) (a b : CodeSpace q) :
    weightedDist q a b = ∏ i ∈ Finset.univ.filter (fun i ↦ a i ≠ b i), q i := by
  rw [weightedDist_def, weight_def, support_sub_eq_filter_ne, coordWeight_def]

@[simp, grind =]
theorem weightedDist_self {ι : Type*} [Fintype ι] (q : ι → ℕ) (a : CodeSpace q) :
    weightedDist q a a = 1 := by simp [weightedDist]

theorem weightedDist_comm {ι : Type*} [Fintype ι] (q : ι → ℕ) (a b : CodeSpace q) :
    weightedDist q a b = weightedDist q b a := by
  simp_rw [weightedDist_eq_prod_ne, ne_comm]

theorem weightedDist_pos {ι : Type*} [Fintype ι] {q : ι → ℕ} (hq : ∀ i, 0 < q i)
    (a b : CodeSpace q) : 0 < weightedDist q a b :=
  coordWeight_pos hq (support (a - b))

theorem one_lt_weightedDist_of_ne {ι : Type*} [Fintype ι] {q : ι → ℕ}
    (hq : ∀ i, 2 ≤ q i) {a b : CodeSpace q} (hab : a ≠ b) : 1 < weightedDist q a b := by
  classical
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hne)
  have hq1 : ∀ j, 1 ≤ q j := fun j ↦ (by decide : 1 ≤ 2).trans (hq j)
  have hle : q i ≤ weightedDist q a b := by
    simpa [weightedDist_def, weight_def] using
      coordWeight_mono hq1 (Finset.singleton_subset_iff.mpr hi)
  exact lt_of_lt_of_le (hq i) hle

theorem weightedDist_le_amplitude {ι : Type*} [Fintype ι] {q : ι → ℕ}
    (hq : ∀ i, 1 ≤ q i) (a b : CodeSpace q) : weightedDist q a b ≤ amplitude q := by
  rw [weightedDist_def, weight_def, ← coordWeight_univ q]
  exact coordWeight_mono hq (Finset.subset_univ _)

/-- The minimum weighted distance
$D(\mathcal{C}) = \min\{D(a, b) \mid (a, b) \in \mathcal{C}^2,\, a \ne b\}$ of an integer code
`C : Finset (CodeSpace q)`. -/
noncomputable def minDist {ι : Type*} [Fintype ι] (q : ι → ℕ) (C : Finset (CodeSpace q)) : ℕ :=
  sInf ((fun p : CodeSpace q × CodeSpace q ↦ weightedDist q p.1 p.2) '' ↑C.offDiag)

theorem minDist_def {ι : Type*} [Fintype ι] (q : ι → ℕ) (C : Finset (CodeSpace q)) :
    minDist q C =
      sInf ((fun p : CodeSpace q × CodeSpace q ↦ weightedDist q p.1 p.2) '' ↑C.offDiag) := by rfl

theorem minDist_le_weightedDist {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {a b : CodeSpace q}
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) : minDist q C ≤ weightedDist q a b :=
  Nat.sInf_le ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩

/-- Every code `C` with at least two codewords contains a pair of distinct codewords achieving
`minDist q C`. -/
theorem exists_mem_minDist {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} (hC : 2 ≤ C.card) :
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ weightedDist q a b = minDist q C := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have hne :
      ((fun p : CodeSpace q × CodeSpace q ↦ weightedDist q p.1 p.2) '' ↑C.offDiag).Nonempty :=
    ⟨weightedDist q a b, (a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
  obtain ⟨⟨a', b'⟩, hmem, heq⟩ := Nat.sInf_mem hne
  rcases Finset.mem_offDiag.mp hmem with ⟨ha', hb', hab'⟩
  exact ⟨a', ha', b', hb', hab', heq⟩

theorem le_minDist_iff {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} (hC : 2 ≤ C.card) {d : ℕ} :
    d ≤ minDist q C ↔ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → d ≤ weightedDist q a b := by
  refine ⟨fun hd a ha b hb hab ↦ hd.trans (minDist_le_weightedDist ha hb hab), fun h ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_mem_minDist hC
  exact heq ▸ h a ha b hb hab

theorem minDist_pos {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} (hC : 2 ≤ C.card) (hq : ∀ i, 0 < q i) : 0 < minDist q C := by
  obtain ⟨a, _, b, _, _, heq⟩ := exists_mem_minDist hC
  exact heq ▸ weightedDist_pos hq a b

theorem one_lt_minDist {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} (hC : 2 ≤ C.card) (hq : ∀ i, 2 ≤ q i) : 1 < minDist q C := by
  obtain ⟨a, _, b, _, hab, heq⟩ := exists_mem_minDist hC
  exact heq ▸ one_lt_weightedDist_of_ne hq hab

theorem minDist_le_amplitude {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} (hC : 2 ≤ C.card) (hq : ∀ i, 1 ≤ q i) :
    minDist q C ≤ amplitude q := by
  obtain ⟨a, _, b, _, _, heq⟩ := exists_mem_minDist hC
  exact heq ▸ weightedDist_le_amplitude hq a b

theorem minDist_mono {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C C' : Finset (CodeSpace q)} (hsub : C' ⊆ C) (hC' : 2 ≤ C'.card) :
    minDist q C ≤ minDist q C' := by
  obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_mem_minDist hC'
  exact heq ▸ minDist_le_weightedDist (hsub ha) (hsub hb) hab

/-! ### Puncturing, restriction, and shortening -/

/-- Puncturing a vector `c : CodeSpace q` on a coordinate set `I`, retaining the coordinates in
`{j : ι // j ∉ I}`. -/
def puncture {ι : Type*} {q : ι → ℕ} (I : Finset ι) (c : CodeSpace q) :
    CodeSpace (fun i : {j : ι // j ∉ I} ↦ q i.1) := fun i ↦ c i.1

@[simp, grind =]
theorem puncture_apply {ι : Type*} {q : ι → ℕ} (I : Finset ι) (c : CodeSpace q)
    (i : {j : ι // j ∉ I}) : puncture I c i = c i.1 := by rfl

/-- The punctured code
$\mathrm{Punct}(\mathcal{C}, I) = \{(c_i)_{i \notin I} \mid c \in \mathcal{C}\}$. -/
def punctureCode {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} (I : Finset ι)
    (C : Finset (CodeSpace q)) : Finset (CodeSpace (fun i : {j : ι // j ∉ I} ↦ q i.1)) :=
  C.image (puncture I)

theorem punctureCode_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} (I : Finset ι)
    (C : Finset (CodeSpace q)) : punctureCode I C = C.image (puncture I) := by rfl

@[simp, grind =]
theorem mem_punctureCode_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {I : Finset ι} {C : Finset (CodeSpace q)}
    {u : CodeSpace (fun i : {j : ι // j ∉ I} ↦ q i.1)} :
    u ∈ punctureCode I C ↔ ∃ c ∈ C, puncture I c = u := by
  exact Finset.mem_image

/-- Restricting a vector `c : CodeSpace q` to a coordinate subset `S : Finset ι`. -/
def restrict {ι : Type*} {q : ι → ℕ} (S : Finset ι) (c : CodeSpace q) :
    CodeSpace (fun i : S ↦ q i.1) := fun i ↦ c i.1

@[simp, grind =]
theorem restrict_apply {ι : Type*} {q : ι → ℕ} (S : Finset ι) (c : CodeSpace q) (i : S) :
    restrict S c i = c i.1 := by rfl

/-- The restriction of a code `C` to the coordinates in `S : Finset ι`. -/
def restrictCode {ι : Type*} {q : ι → ℕ} (S : Finset ι) (C : Finset (CodeSpace q)) :
    Finset (CodeSpace (fun i : S ↦ q i.1)) := C.image (restrict S)

theorem restrictCode_def {ι : Type*} {q : ι → ℕ} (S : Finset ι) (C : Finset (CodeSpace q)) :
    restrictCode S C = C.image (restrict S) := by rfl

@[simp, grind =]
theorem mem_restrictCode_iff {ι : Type*} {q : ι → ℕ} {S : Finset ι} {C : Finset (CodeSpace q)}
    {a : CodeSpace (fun i : S ↦ q i.1)} :
    a ∈ restrictCode S C ↔ ∃ c ∈ C, restrict S c = a := by
  exact Finset.mem_image

/-- Puncturing a code on the complement $S^c$ has the same cardinality as restricting it to $S$. -/
theorem card_punctureCode_compl_eq_card_restrictCode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} (S : Finset ι) (C : Finset (CodeSpace q)) :
    (punctureCode Sᶜ C).card = (restrictCode S C).card := by
  let e : CodeSpace (fun i : {j : ι // j ∉ Sᶜ} ↦ q i.1) ≃ CodeSpace (fun i : S ↦ q i.1) :=
    { toFun := fun f i ↦ f ⟨i.1, Finset.notMem_compl.mpr i.2⟩
      invFun := fun g i ↦ g ⟨i.1, Finset.notMem_compl.mp i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmap : restrictCode S C = (punctureCode Sᶜ C).map e.toEmbedding := by
    ext g
    simp only [mem_restrictCode_iff, mem_punctureCode_iff, Finset.mem_map,
      Equiv.toEmbedding_apply, exists_exists_and_eq_and]
    rfl
  rw [hmap, Finset.card_map]

/-- The cardinality of the restriction of `C` to `S` is at most `coordWeight q S`. -/
theorem card_restrictCode_le_coordWeight {ι : Type*} {q : ι → ℕ} [∀ i, NeZero (q i)]
    (S : Finset ι) (C : Finset (CodeSpace q)) : (restrictCode S C).card ≤ coordWeight q S := by
  have hle := card_code_le_amplitude (restrictCode S C)
  have hamp : amplitude (fun i : S ↦ q i.1) = coordWeight q S := by
    rw [amplitude_def, coordWeight_def, Finset.prod_coe_sort S q]
  exact hamp ▸ hle

/-- The cardinality of the punctured code `punctureCode I C` is at most `coordWeight q Iᶜ`. -/
theorem card_punctureCode_le_coordWeight_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} [∀ i, NeZero (q i)] (I : Finset ι) (C : Finset (CodeSpace q)) :
    (punctureCode I C).card ≤ coordWeight q Iᶜ := by
  rw [← compl_compl I, card_punctureCode_compl_eq_card_restrictCode, compl_compl]
  exact card_restrictCode_le_coordWeight Iᶜ C

/-- The shortened code $\mathrm{Short}(\mathcal{C}, I, a) = \{c \in \mathcal{C} \mid c|_I = a\}$. -/
def shortenCode {ι : Type*} {q : ι → ℕ} (C : Finset (CodeSpace q)) (I : Finset ι)
    (a : CodeSpace (fun i : I ↦ q i.1)) : Finset (CodeSpace q) :=
  C.filter (fun c ↦ restrict I c = a)

theorem shortenCode_def {ι : Type*} {q : ι → ℕ} (C : Finset (CodeSpace q)) (I : Finset ι)
    (a : CodeSpace (fun i : I ↦ q i.1)) :
    shortenCode C I a = C.filter (fun c ↦ restrict I c = a) := by rfl

@[simp, grind =]
theorem mem_shortenCode_iff {ι : Type*} {q : ι → ℕ} {C : Finset (CodeSpace q)} {I : Finset ι}
    {a : CodeSpace (fun i : I ↦ q i.1)} {c : CodeSpace q} :
    c ∈ shortenCode C I a ↔ c ∈ C ∧ restrict I c = a := by
  exact Finset.mem_filter

/-- The punctured shortened code
$\mathrm{Short}^*(\mathcal{C}, I, a) = \mathrm{Punct}(\mathrm{Short}(\mathcal{C}, I, a), I)$. -/
def puncturedShortenCode {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (I : Finset ι) (a : CodeSpace (fun i : I ↦ q i.1)) :
    Finset (CodeSpace (fun i : {j : ι // j ∉ I} ↦ q i.1)) :=
  punctureCode I (shortenCode C I a)

theorem puncturedShortenCode_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (I : Finset ι) (a : CodeSpace (fun i : I ↦ q i.1)) :
    puncturedShortenCode C I a = punctureCode I (shortenCode C I a) := by rfl

@[simp, grind =]
theorem mem_puncturedShortenCode_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {I : Finset ι} {a : CodeSpace (fun i : I ↦ q i.1)}
    {u : CodeSpace (fun i : {j : ι // j ∉ I} ↦ q i.1)} :
    u ∈ puncturedShortenCode C I a ↔ ∃ c ∈ C, restrict I c = a ∧ puncture I c = u := by
  simp [puncturedShortenCode_def, and_assoc]

theorem shortenCode_subset {ι : Type*} {q : ι → ℕ} (C : Finset (CodeSpace q)) (I : Finset ι)
    (a : CodeSpace (fun i : I ↦ q i.1)) : shortenCode C I a ⊆ C :=
  Finset.filter_subset _ _

private theorem injOn_puncture_shortenCode {ι : Type*} {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (I : Finset ι) (a : CodeSpace (fun i : I ↦ q i.1)) :
    Set.InjOn (puncture I) (shortenCode C I a : Set (CodeSpace q)) := by
  intro c₁ hc₁ c₂ hc₂ hp
  simp only [Finset.mem_coe, mem_shortenCode_iff] at hc₁ hc₂
  ext j
  by_cases hj : j ∈ I
  · exact (congr_fun hc₁.2 ⟨j, hj⟩).trans (congr_fun hc₂.2 ⟨j, hj⟩).symm
  · exact congr_fun hp ⟨j, hj⟩

/-- Puncturing a shortened code on its shortening coordinates preserves cardinality. -/
theorem card_puncturedShortenCode_eq_card_shortenCode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} (C : Finset (CodeSpace q)) (I : Finset ι) (a : CodeSpace (fun i : I ↦ q i.1)) :
    (puncturedShortenCode C I a).card = (shortenCode C I a).card :=
  Finset.card_image_of_injOn (injOn_puncture_shortenCode C I a)

/-- Shortening an integer code does not decrease its minimum weighted distance. -/
theorem minDist_le_minDist_shortenCode {ι : Type*} [Fintype ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (I : Finset ι) (a : CodeSpace (fun i : I ↦ q i.1))
    (hC : 2 ≤ (shortenCode C I a).card) : minDist q C ≤ minDist q (shortenCode C I a) :=
  minDist_mono (shortenCode_subset C I a) hC

private theorem weightedDist_puncture_of_eq_on {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {I : Finset ι} {c₁ c₂ : CodeSpace q} (hI : restrict I c₁ = restrict I c₂) :
    weightedDist (fun i : {j : ι // j ∉ I} ↦ q i.1) (puncture I c₁) (puncture I c₂) =
      weightedDist q c₁ c₂ := by
  rw [weightedDist_eq_prod_ne, weightedDist_eq_prod_ne]
  refine Finset.prod_bij (fun (i : {j : ι // j ∉ I}) _ ↦ i.1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i₁ _ i₂ _ h
    exact Subtype.ext h
  · intro j hj
    rw [Finset.mem_filter] at hj
    have hjI : j ∉ I := fun hmem ↦ hj.2 (congr_fun hI ⟨j, hmem⟩)
    exact ⟨⟨j, hjI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
  · intro _ _
    rfl

/-- Punctured shortening of an integer code does not decrease its minimum weighted distance. -/
theorem minDist_le_minDist_puncturedShortenCode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} (C : Finset (CodeSpace q)) (I : Finset ι) (a : CodeSpace (fun i : I ↦ q i.1))
    (hC : 2 ≤ (puncturedShortenCode C I a).card) :
    minDist q C ≤
      minDist (fun i : {j : ι // j ∉ I} ↦ q i.1) (puncturedShortenCode C I a) := by
  obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_mem_minDist hC
  rcases mem_puncturedShortenCode_iff.mp hu with ⟨c₁, hc₁, hrest₁, rfl⟩
  rcases mem_puncturedShortenCode_iff.mp hv with ⟨c₂, hc₂, hrest₂, rfl⟩
  have hne : c₁ ≠ c₂ := fun h ↦ huv (congrArg (puncture I) h)
  rw [← heq, weightedDist_puncture_of_eq_on (hrest₁.trans hrest₂.symm)]
  exact minDist_le_weightedDist hc₁ hc₂ hne

/-! ### Singleton bound for integer codes -/

/-- If restricting `C` to `S` strictly reduces its cardinality, then `minDist q C` is at most
`coordWeight q Sᶜ`. -/
theorem minDist_le_coordWeight_compl_of_card_restrictCode_lt {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q : ι → ℕ} {C : Finset (CodeSpace q)} {S : Finset ι}
    (hq : ∀ i, 1 ≤ q i) (hS : (restrictCode S C).card < C.card) :
    minDist q C ≤ coordWeight q Sᶜ := by
  have hnotinj : ¬ Set.InjOn (restrict S) (C : Set (CodeSpace q)) :=
    fun hinj ↦ (ne_of_lt hS) (Finset.card_image_of_injOn hinj)
  rw [Set.InjOn] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨a, ha, b, hb, hEq, hab⟩
  have hsub : support (a - b) ⊆ Sᶜ := by
    intro i hi
    rw [support_sub_eq_filter_ne, Finset.mem_filter] at hi
    exact Finset.mem_compl.mpr (fun hiS ↦ hi.2 (congr_fun hEq ⟨i, hiS⟩))
  exact (minDist_le_weightedDist ha hb hab).trans (coordWeight_mono hq hsub)

/-- Puncturing a code `C` on any coordinate set `I` of weight strictly less than `minDist q C`
is injective on `C` and preserves its cardinality. -/
theorem card_punctureCode_eq_card_of_coordWeight_lt_minDist {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q : ι → ℕ} {C : Finset (CodeSpace q)} {I : Finset ι}
    (hq : ∀ i, 1 ≤ q i) (hC : 2 ≤ C.card) (hI : coordWeight q I < minDist q C) :
    (punctureCode I C).card = C.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hp
  by_contra hab
  have hd : minDist q C ≤ weightedDist q a b := (le_minDist_iff hC).mp le_rfl a ha b hb hab
  have hsub : support (a - b) ⊆ I := by
    intro i hi
    rw [support_sub_eq_filter_ne, Finset.mem_filter] at hi
    by_contra hiI
    exact hi.2 (congr_fun hp ⟨i, hiI⟩)
  have hle : weightedDist q a b ≤ coordWeight q I := coordWeight_mono hq hsub
  omega

/-- Multiplicative form of the Singleton bound for integer codes: for any coordinate set `I` with
`coordWeight q I < minDist q C`, we have `coordWeight q I * C.card ≤ amplitude q`. -/
theorem singleton_bound_mul {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {I : Finset ι}
    (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card) (hI : coordWeight q I < minDist q C) :
    coordWeight q I * C.card ≤ amplitude q := by
  classical
  have hq1 : ∀ i, 1 ≤ q i := fun i ↦ (by decide : 1 ≤ 2).trans (hq i)
  have : ∀ i, NeZero (q i) := fun i ↦ ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (hq i))⟩
  calc coordWeight q I * C.card
      = C.card * coordWeight q I := mul_comm _ _
    _ = (punctureCode I C).card * coordWeight q I := by
        rw [card_punctureCode_eq_card_of_coordWeight_lt_minDist hq1 hC hI]
    _ ≤ coordWeight q Iᶜ * coordWeight q I :=
        Nat.mul_le_mul_right _ (card_punctureCode_le_coordWeight_compl I C)
    _ = amplitude q := coordWeight_compl_mul q I

/-- The Singleton bound for integer codes: for any coordinate set `I` of weight strictly less than
`minDist q C`, we have $\mathrm{wt}(I) \le N / K$. -/
theorem singleton_bound {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {I : Finset ι}
    (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card) (hI : coordWeight q I < minDist q C) :
    (coordWeight q I : ℝ) ≤ (amplitude q : ℝ) / (C.card : ℝ) := by
  have hK : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (by omega : 0 < C.card)
  rw [le_div_iff₀ hK]
  exact_mod_cast singleton_bound_mul hq hC hI

/-- Contrapositive form of the Singleton bound: any coordinate subset `I` with
$\mathrm{wt}(I) > N / K$ satisfies `minDist q C ≤ coordWeight q I`. -/
theorem minDist_le_coordWeight_of_gt {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {I : Finset ι}
    (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card)
    (hI : (amplitude q : ℝ) / (C.card : ℝ) < (coordWeight q I : ℝ)) :
    minDist q C ≤ coordWeight q I := by
  by_contra hlt
  have hle := singleton_bound hq hC (Nat.lt_of_not_le hlt)
  linarith

/-- Extremal form of the Singleton bound for integer codes:
$D \le \min\{\mathrm{wt}(I) \mid I \subseteq \iota,\, \mathrm{wt}(I) > N / K\}$. -/
theorem minDist_le_sInf_coordWeight_gt {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card) :
    minDist q C ≤
      sInf { w : ℕ | ∃ I : Finset ι,
        (amplitude q : ℝ) / (C.card : ℝ) < (coordWeight q I : ℝ) ∧ coordWeight q I = w } := by
  have hpos : (0 : ℝ) < (amplitude q : ℝ) := by
    exact_mod_cast amplitude_pos (fun i ↦ lt_of_lt_of_le (by decide : 0 < 2) (hq i))
  have hK1 : (1 : ℝ) < (C.card : ℝ) := by exact_mod_cast (by omega : 1 < C.card)
  have huniv : (amplitude q : ℝ) / (C.card : ℝ) < (coordWeight q Finset.univ : ℝ) := by
    rw [coordWeight_univ]
    exact div_lt_self hpos hK1
  refine le_csInf ⟨amplitude q, Finset.univ, huniv, coordWeight_univ q⟩ ?_
  rintro w ⟨I, hI, rfl⟩
  exact minDist_le_coordWeight_of_gt hq hC hI

private theorem exists_subset_coordWeight_gt_le_mul_sup {ι : Type*} [Fintype ι]
    [Nonempty ι] {q : ι → ℕ} {C : Finset (CodeSpace q)}
    (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card) (S : Finset ι)
    (hS : (amplitude q : ℝ) / (C.card : ℝ) < (coordWeight q S : ℝ)) :
    ∃ I ⊆ S,
      (amplitude q : ℝ) / (C.card : ℝ) < (coordWeight q I : ℝ) ∧
        (coordWeight q I : ℝ) ≤
          (amplitude q : ℝ) * ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) /
            (C.card : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exfalso
    have : ∀ i, NeZero (q i) := fun i ↦ ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (hq i))⟩
    have hle : (C.card : ℝ) ≤ (amplitude q : ℝ) := by exact_mod_cast card_code_le_amplitude C
    have hKpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (by omega : 0 < C.card)
    have hge1 : (1 : ℝ) ≤ (amplitude q : ℝ) / (C.card : ℝ) := (one_le_div hKpos).mpr hle
    rw [coordWeight_empty, Nat.cast_one] at hS
    linarith
  | insert i J hiJ ih =>
    by_cases hJ : (amplitude q : ℝ) / (C.card : ℝ) < (coordWeight q J : ℝ)
    · obtain ⟨I, hIJ, hIgt, hIle⟩ := ih hJ
      exact ⟨I, hIJ.trans (Finset.subset_insert i J), hIgt, hIle⟩
    · push Not at hJ
      refine ⟨insert i J, Finset.Subset.refl _, hS, ?_⟩
      rw [coordWeight_insert q hiJ, Nat.cast_mul]
      have hqi_le : (q i : ℝ) ≤ ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) := by
        exact_mod_cast Finset.le_sup' q (Finset.mem_univ i)
      calc (q i : ℝ) * (coordWeight q J : ℝ)
          ≤ ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) *
              ((amplitude q : ℝ) / (C.card : ℝ)) :=
            mul_le_mul hqi_le hJ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (amplitude q : ℝ) * ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) /
              (C.card : ℝ) := by ring

/-- Corollary of the Singleton bound for integer codes:
$D(\mathcal{C}) \le N \cdot q_{\max} / K$, where $q_{\max} = \max_{i \in \iota} q_i$. -/
theorem minDist_le_amplitude_mul_max_div_card {ι : Type*} [Fintype ι]
    [Nonempty ι] {q : ι → ℕ} {C : Finset (CodeSpace q)}
    (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card) :
    (minDist q C : ℝ) ≤
      (amplitude q : ℝ) * ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) / (C.card : ℝ) := by
  have hpos : (0 : ℝ) < (amplitude q : ℝ) := by
    exact_mod_cast amplitude_pos (fun i ↦ lt_of_lt_of_le (by decide : 0 < 2) (hq i))
  have hK1 : (1 : ℝ) < (C.card : ℝ) := by exact_mod_cast (by omega : 1 < C.card)
  have huniv : (amplitude q : ℝ) / (C.card : ℝ) < (coordWeight q Finset.univ : ℝ) := by
    rw [coordWeight_univ]
    exact div_lt_self hpos hK1
  obtain ⟨I, _, hIgt, hIle⟩ := exists_subset_coordWeight_gt_le_mul_sup hq hC Finset.univ huniv
  have hmin : (minDist q C : ℝ) ≤ (coordWeight q I : ℝ) := by
    exact_mod_cast minDist_le_coordWeight_of_gt hq hC hIgt
  exact hmin.trans hIle

/-! ### Section 2.2: Residue integer codes and Chinese Remainder codes -/

/-- The residue map $\phi(x) = (x \bmod q_i)_{i \in \iota}$ from $\mathbb{N}$ into `CodeSpace q`. -/
def residueMap {ι : Type*} (q : ι → ℕ) (x : ℕ) : CodeSpace q := fun i ↦ (x : ZMod (q i))

@[simp, grind =]
theorem residueMap_apply {ι : Type*} (q : ι → ℕ) (x : ℕ) (i : ι) :
    residueMap q x i = (x : ZMod (q i)) := by rfl

/-- An integer code `C` is a residue integer code if there exists a subset
$\mathcal{M} \subseteq [0, N - 1]$ on which `residueMap q` is injective with image `C`. -/
def IsResidueCode {ι : Type*} [Fintype ι] (q : ι → ℕ) (C : Finset (CodeSpace q)) : Prop :=
  ∃ M ⊆ Finset.range (amplitude q), Set.InjOn (residueMap q) (M : Set ℕ) ∧
    M.image (residueMap q) = C

theorem isResidueCode_def {ι : Type*} [Fintype ι] (q : ι → ℕ) (C : Finset (CodeSpace q)) :
    IsResidueCode q C ↔
      ∃ M ⊆ Finset.range (amplitude q), Set.InjOn (residueMap q) (M : Set ℕ) ∧
        M.image (residueMap q) = C := by rfl

/-- Two natural numbers `x` and `y` have the same residues modulo `q i` for all `i ∈ S` if and only
if `(q i : ℤ) ∣ (x : ℤ) - (y : ℤ)` for all `i ∈ S`. -/
theorem residueMap_eq_on_iff_dvd {ι : Type*} {q : ι → ℕ} (S : Finset ι) (x y : ℕ) :
    (∀ i ∈ S, residueMap q x i = residueMap q y i) ↔
      ∀ i ∈ S, (q i : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
  refine forall₂_congr (fun i _ ↦ ?_)
  simp only [residueMap_apply]
  rw [← Int.cast_natCast x, ← Int.cast_natCast y, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]

/-- If `m` is coprime to `q j` for every `j ∈ J`, then `m` is coprime to `coordWeight q J`. -/
theorem coprime_coordWeight_of_forall {ι : Type*} {q : ι → ℕ} {m : ℕ} {J : Finset ι}
    (h : ∀ j ∈ J, Nat.Coprime m (q j)) : Nat.Coprime m (coordWeight q J) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j K hjK ih =>
    rw [coordWeight_insert q hjK]
    exact (h j (Finset.mem_insert_self j K)).mul_right
      (ih (fun k hk ↦ h k (Finset.mem_insert_of_mem hk)))

private theorem coordWeight_dvd_of_forall_dvd {ι : Type*} {q : ι → ℕ} {S : Finset ι} {m : ℕ}
    (hcop : Set.Pairwise (S : Set ι) (Nat.Coprime on q)) (hdvd : ∀ i ∈ S, q i ∣ m) :
    coordWeight q S ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i J hiJ ih =>
    rw [coordWeight_insert q hiJ]
    have hcopJ : Set.Pairwise (J : Set ι) (Nat.Coprime on q) := hcop.mono (by simp)
    have hdvdJ : coordWeight q J ∣ m := ih hcopJ (fun j hj ↦ hdvd j (Finset.mem_insert_of_mem hj))
    have hcop_prod : Nat.Coprime (q i) (coordWeight q J) :=
      coprime_coordWeight_of_forall (fun j hj ↦ hcop (Finset.mem_insert_self i J)
        (Finset.mem_insert_of_mem hj) (fun h ↦ hiJ (h ▸ hj)))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd (hdvd i (Finset.mem_insert_self i J)) hdvdJ

/-- If the moduli `q` are pairwise coprime on `S` and `residueMap q x` agrees with `residueMap q y`
on `S`, then `coordWeight q S` divides `(x : ℤ) - (y : ℤ)`. -/
theorem coordWeight_dvd_sub_of_residueMap_eq_on {ι : Type*} {q : ι → ℕ} {S : Finset ι}
    {x y : ℕ} (hcop : Set.Pairwise (S : Set ι) (Nat.Coprime on q))
    (h : ∀ i ∈ S, residueMap q x i = residueMap q y i) :
    (coordWeight q S : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
  rw [Int.natCast_dvd]
  exact coordWeight_dvd_of_forall_dvd hcop
    (fun i hi ↦ Int.natCast_dvd.mp ((residueMap_eq_on_iff_dvd S x y).mp h i hi))

/-- Under pairwise coprimality on `S`, `residueMap q x` and `residueMap q y` agree on `S` if and
only if `x % coordWeight q S = y % coordWeight q S`. -/
theorem residueMap_eq_on_iff_mod_eq {ι : Type*} {q : ι → ℕ} {S : Finset ι} {x y : ℕ}
    (hcop : Set.Pairwise (S : Set ι) (Nat.Coprime on q)) :
    (∀ i ∈ S, residueMap q x i = residueMap q y i) ↔
      x % coordWeight q S = y % coordWeight q S := by
  rw [residueMap_eq_on_iff_dvd]
  constructor
  · intro h
    have hdvd := coordWeight_dvd_sub_of_residueMap_eq_on hcop
      ((residueMap_eq_on_iff_dvd S x y).mpr h)
    rw [dvd_sub_comm] at hdvd; exact Nat.modEq_iff_dvd.mpr hdvd
  · intro hmod i hi
    have hdvd_prod : (q i : ℤ) ∣ (coordWeight q S : ℤ) := by
      exact_mod_cast Finset.dvd_prod_of_mem q hi
    rw [dvd_sub_comm]
    exact dvd_trans hdvd_prod (Nat.modEq_iff_dvd.mp hmod)

/-- By the Chinese Remainder Theorem, when the moduli `q` are pairwise coprime, `residueMap q` is
injective on `[0, amplitude q - 1]`. -/
theorem injOn_residueMap_of_pairwise_coprime {ι : Type*} [Fintype ι] {q : ι → ℕ}
    (hcop : Pairwise (Nat.Coprime on q)) :
    Set.InjOn (residueMap q) (Finset.range (amplitude q) : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_range] at hx hy
  have hcop_univ : Set.Pairwise ((Finset.univ : Finset ι) : Set ι) (Nat.Coprime on q) :=
    hcop.set_pairwise _
  have hmod : x % coordWeight q Finset.univ = y % coordWeight q Finset.univ :=
    (residueMap_eq_on_iff_mod_eq hcop_univ).mp (fun i _ ↦ congr_fun hxy i)
  rwa [coordWeight_univ, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod

/-- The Chinese Remainder code
$\mathrm{CR}(q, K) = \{\phi(x) \mid 0 \le x < K\} \subseteq
\prod_{i \in \iota} \mathbb{Z}/q_i\mathbb{Z}$. -/
def chineseRemainderCode {ι : Type*} [Fintype ι] (q : ι → ℕ) (K : ℕ) :
    Finset (CodeSpace q) := (Finset.range K).image (residueMap q)

theorem chineseRemainderCode_def {ι : Type*} [Fintype ι] (q : ι → ℕ) (K : ℕ) :
    chineseRemainderCode q K = (Finset.range K).image (residueMap q) := by rfl

@[simp, grind =]
theorem mem_chineseRemainderCode_iff {ι : Type*} [Fintype ι] {q : ι → ℕ} {K : ℕ}
    {c : CodeSpace q} :
    c ∈ chineseRemainderCode q K ↔ ∃ x < K, residueMap q x = c := by
  simp [chineseRemainderCode_def]

/-- The cardinality of `chineseRemainderCode q K` is `K` when the moduli are pairwise coprime and
`K ≤ amplitude q`. -/
theorem card_chineseRemainderCode {ι : Type*} [Fintype ι] {q : ι → ℕ} {K : ℕ}
    (hcop : Pairwise (Nat.Coprime on q)) (hK : K ≤ amplitude q) :
    (chineseRemainderCode q K).card = K := by
  rw [chineseRemainderCode_def, Finset.card_image_of_injOn, Finset.card_range]
  exact (injOn_residueMap_of_pairwise_coprime hcop).mono
    (Finset.coe_subset.mpr (Finset.range_mono hK))

/-- Every Chinese Remainder code with pairwise coprime moduli and `K ≤ amplitude q` is a residue
integer code. -/
theorem isResidueCode_chineseRemainderCode {ι : Type*} [Fintype ι] {q : ι → ℕ} {K : ℕ}
    (hcop : Pairwise (Nat.Coprime on q)) (hK : K ≤ amplitude q) :
    IsResidueCode q (chineseRemainderCode q K) :=
  ⟨Finset.range K, Finset.range_mono hK,
    (injOn_residueMap_of_pairwise_coprime hcop).mono
      (Finset.coe_subset.mpr (Finset.range_mono hK)), rfl⟩

/-- The minimum weighted distance of the Chinese Remainder code `chineseRemainderCode q K` achieves
the extremal Singleton bound:
$D(\mathrm{CR}(q, K)) = \min\{\mathrm{wt}(I) \mid I \subseteq \iota,\, \mathrm{wt}(I) > N / K\}$. -/
theorem minDist_chineseRemainderCode {ι : Type*} [Fintype ι] {q : ι → ℕ} {K : ℕ}
    (hq : ∀ i, 2 ≤ q i) (hcop : Pairwise (Nat.Coprime on q))
    (hK2 : 2 ≤ K) (hKN : K ≤ amplitude q) :
    minDist q (chineseRemainderCode q K) =
      sInf { w : ℕ | ∃ I : Finset ι,
        (amplitude q : ℝ) / (K : ℝ) < (coordWeight q I : ℝ) ∧ coordWeight q I = w } := by
  classical
  have hcard : (chineseRemainderCode q K).card = K := card_chineseRemainderCode hcop hKN
  have hC2 : 2 ≤ (chineseRemainderCode q K).card := hcard.symm ▸ hK2
  apply le_antisymm
  · simpa [hcard] using minDist_le_sInf_coordWeight_gt hq hC2
  · obtain ⟨a, ha, b, hb, hab, hmin⟩ := exists_mem_minDist hC2
    rcases mem_chineseRemainderCode_iff.mp ha with ⟨x, hx, rfl⟩
    rcases mem_chineseRemainderCode_iff.mp hb with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ hab (congrArg (residueMap q) h)
    let I := support (residueMap q x - residueMap q y)
    have hagree : ∀ i ∈ Iᶜ, residueMap q x i = residueMap q y i := by
      intro i hi; dsimp only [I] at hi
      rw [Finset.mem_compl, support_sub_eq_filter_ne, Finset.mem_filter, not_and, not_not] at hi
      exact hi (Finset.mem_univ i)
    have hcop_compl : Set.Pairwise ((Iᶜ : Finset ι) : Set ι) (Nat.Coprime on q) :=
      hcop.set_pairwise _
    have hmod : x % coordWeight q Iᶜ = y % coordWeight q Iᶜ :=
      (residueMap_eq_on_iff_mod_eq hcop_compl).mp hagree
    have hwt_lt : coordWeight q Iᶜ < K := by
      by_contra hge; push Not at hge
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hx hge),
        Nat.mod_eq_of_lt (lt_of_lt_of_le hy hge)] at hmod
      exact hxy hmod
    have hI_pos : (0 : ℝ) < (coordWeight q I : ℝ) := by
      exact_mod_cast coordWeight_pos (fun i ↦ lt_of_lt_of_le (by decide : 0 < 2) (hq i)) I
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hamp_lt : (amplitude q : ℝ) < (K : ℝ) * (coordWeight q I : ℝ) := by
      have hmul : (amplitude q : ℝ) = (coordWeight q Iᶜ : ℝ) * (coordWeight q I : ℝ) := by
        exact_mod_cast (coordWeight_compl_mul q I).symm
      rw [hmul]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hwt_lt) hI_pos
    have hdiv_lt : (amplitude q : ℝ) / (K : ℝ) < (coordWeight q I : ℝ) :=
      (div_lt_iff₀ hK_pos).mpr (by linarith)
    exact Nat.sInf_le ⟨I, hdiv_lt, hmin⟩

/-- Concrete pairwise-coprime moduli `(3, 4, 5)` providing a counterexample to the literal
inequality $D < N / K$. -/
def crCounterexampleModuli : Fin 3 → ℕ := ![3, 4, 5]

theorem crCounterexampleModuli_def : crCounterexampleModuli = ![3, 4, 5] := by rfl

/-- For the Chinese Remainder code with moduli `crCounterexampleModuli = ![3, 4, 5]` and `K = 12`
(so $N = 60$ and $N / K = 5$), the minimum weighted distance equals $12$ and is strictly greater
than $N / K$ both in $\mathbb{N}$ and in $\mathbb{R}$. -/
theorem exists_chineseRemainderCode_minDist_gt_amplitude_div_card :
    let q := crCounterexampleModuli
    let C := chineseRemainderCode q 12
    (∀ i, 2 ≤ q i) ∧ Pairwise (Nat.Coprime on q) ∧
      amplitude q = 60 ∧ C.card = 12 ∧ minDist q C = 12 ∧
      amplitude q / C.card < minDist q C ∧
      (amplitude q : ℝ) / (C.card : ℝ) < (minDist q C : ℝ) := by
  dsimp only
  have hq : ∀ i : Fin 3, 2 ≤ crCounterexampleModuli i := fun i ↦ by fin_cases i <;> decide
  have hcop : Pairwise (Nat.Coprime on crCounterexampleModuli) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hamp : amplitude crCounterexampleModuli = 60 := by
    rw [amplitude_def, Fin.prod_univ_three]; rfl
  have hKN : 12 ≤ amplitude crCounterexampleModuli := by omega
  have hcard : (chineseRemainderCode crCounterexampleModuli 12).card = 12 :=
    card_chineseRemainderCode hcop hKN
  have hmin_eq := minDist_chineseRemainderCode hq hcop (by decide : 2 ≤ 12) hKN
  have hwt01 : coordWeight crCounterexampleModuli ({0, 1} : Finset (Fin 3)) = 12 := by decide
  have hmem12 :
      12 ∈ { w : ℕ | ∃ I : Finset (Fin 3),
        (amplitude crCounterexampleModuli : ℝ) / ((12 : ℕ) : ℝ) <
          (coordWeight crCounterexampleModuli I : ℝ) ∧
        coordWeight crCounterexampleModuli I = w } :=
    ⟨{0, 1}, by rw [hamp, hwt01]; norm_num, hwt01⟩
  have hmin12 :
      minDist crCounterexampleModuli (chineseRemainderCode crCounterexampleModuli 12) = 12 := by
    rw [hmin_eq]
    apply le_antisymm (Nat.sInf_le hmem12)
    refine le_csInf ⟨12, hmem12⟩ ?_
    rintro w ⟨I, hIgt, rfl⟩
    rw [hamp] at hIgt
    have h5_real : ((5 : ℕ) : ℝ) < (coordWeight crCounterexampleModuli I : ℝ) := by
      push_cast at hIgt ⊢; linarith
    have h5 : 5 < coordWeight crCounterexampleModuli I := by exact_mod_cast h5_real
    have hdec : ∀ J : Finset (Fin 3),
        5 < coordWeight crCounterexampleModuli J → 12 ≤ coordWeight crCounterexampleModuli J := by
      decide
    exact hdec I h5
  refine ⟨hq, hcop, hamp, hcard, hmin12, ?_, ?_⟩
  · rw [hamp, hcard, hmin12]; decide
  · rw [hamp, hcard, hmin12]; norm_num

end Papers.arxiv_2604_26756
