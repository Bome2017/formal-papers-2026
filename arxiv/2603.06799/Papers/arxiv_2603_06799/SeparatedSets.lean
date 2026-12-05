module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06799.BinaryTreeCombs
import Mathlib.Tactic

/-!
# Separated Index Sets, Ordered Family Restrictions, and Right-Comb Extension

This module formalizes Definition 2.9 (`\label{def: separated}`), the ordered subhypergraph
restriction argument (lines 2270–2283 and 2944–2950), and Fact 2.11 (`\label{fact: bigfact}`,
lines 1578–1714) of Ayush Basu, Daniel Dobak, Vojtěch Rödl, and Marcelo Sales, *"On Ramsey numbers
of Steiner systems"* (`arXiv:2603.06799`):

- Order-embedding and leaf-subset indexing helpers (`natSeqOrderEmb`,
  `card_image_Iic_of_strictMono_le`) for strictly increasing leaf sequences
  $y_0 < y_1 < \cdots < y_\ell$ in $\mathrm{Fin}(2^N)$.
- $(n, k)$-separated index sets $I \in [n]^{(k-1)}$ (`IsSeparatedSet`), their 1-indexed sequence
  interface (`sepSeq`), uniqueness $I = \{1, 2\}$ at $k = 3$, and explicit existence for all
  $k \ge 3$ and $n \ge 2k$ (`exists_isSeparatedSet`).
- Monotone gap-preserving ordered subhypergraph restriction from $\mathcal{F}_{I''}^{(m)}(t')$ to
  $\mathcal{F}_{I'}^{(m)}(t)$ (`exists_mem_FFamily_ordEmbeds_of_gaps` and its separated-set
  corollary `exists_mem_FFamily_ordEmbeds_of_isSeparatedSet_erase_max`).
- Fact 2.11 (`fact_bigFact`) and its inner split claim (`fact_bigFact_claim`), showing that
  avoiding $(1, k - 1)$-splits upgrades $\{y_1, y_2, y_\ell\}$ being a right comb to
  $\{y_0, y_2, \ldots, y_\ell\}$ being a right comb.

## Main declarations

- `Papers.«arxiv-2603.06799».IsSeparatedSet`: $(n, k)$-separated sets $I \in [n]^{(k-1)}$.
- `Papers.«arxiv-2603.06799».sepSeq`: 1-indexed elements $a_1 < \cdots < a_{k-1} < a_k = n$.
- `Papers.«arxiv-2603.06799».isSeparatedSet_three_iff`: uniqueness of $\{1, 2\}$ at $k = 3$.
- `Papers.«arxiv-2603.06799».exists_isSeparatedSet`: existence of $(n, k)$-separated sets.
- `Papers.«arxiv-2603.06799».exists_mem_FFamily_ordEmbeds_of_gaps`: ordered subhypergraph
  restriction between $\mathcal{F}$-families under gap dominance.
- `Papers.«arxiv-2603.06799».fact_bigFact_claim`, `fact_bigFact`: Fact 2.11 and its inner claim.

## Source correspondence

- `ramsey_steiner.tex`, lines 1522–1527 (`\label{def: separated}`): `IsSeparatedSet`, `sepSeq`,
  `isSeparatedSet_three_iff`, `exists_isSeparatedSet`.
- `ramsey_steiner.tex`, lines 2270–2283 & 2944–2950: `exists_mem_FFamily_ordEmbeds_of_gaps`,
  `exists_mem_FFamily_ordEmbeds_of_isSeparatedSet_erase_max`.
- `ramsey_steiner.tex`, lines 1578–1714 (`\label{fact: bigfact}`): `fact_bigFact_claim`,
  `fact_bigFact`.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset

universe u

/-! ### 1. Leaf-sequence indexing helpers -/

/-- Order embedding `Fin (ℓ + 1) ↪o α` induced by a function `y : ℕ → α` strictly increasing on
`{0, ..., ℓ}`. -/
def natSeqOrderEmb {α : Type*} [LinearOrder α] (ℓ : ℕ) {y : ℕ → α}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) : Fin (ℓ + 1) ↪o α :=
  OrderEmbedding.ofStrictMono (fun i ↦ y i.1) fun _ b hab ↦
    hy (Fin.lt_def.mp hab) (Nat.le_of_lt_succ b.2)

@[simp] lemma natSeqOrderEmb_apply {α : Type*} [LinearOrder α] (ℓ : ℕ) {y : ℕ → α}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) (i : Fin (ℓ + 1)) :
    natSeqOrderEmb ℓ hy i = y i.1 := by rfl

lemma le_of_strictMono_le {α : Type*} [LinearOrder α] {ℓ : ℕ} {y : ℕ → α}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ℓ) :
    y i ≤ y j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hy hlt hj).le

lemma injOn_Iic_of_strictMono_le {α : Type*} [LinearOrder α] {ℓ : ℕ} {y : ℕ → α}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) : Set.InjOn y (Finset.Iic ℓ : Set ℕ) := by
  intro i hi j hj hEq; rw [Finset.mem_coe, Finset.mem_Iic] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hEq (hy hlt hj).ne
  · rfl
  · exact absurd hEq (hy hgt hi).ne'

lemma image_Iic_eq_univ_image_natSeqOrderEmb {α : Type*} [LinearOrder α] (ℓ : ℕ) {y : ℕ → α}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) :
    (Finset.Iic ℓ).image y = Finset.univ.image (natSeqOrderEmb ℓ hy) := by
  ext z; simp only [Finset.mem_image, Finset.mem_Iic, Finset.mem_univ, true_and,
    natSeqOrderEmb_apply]
  exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, hEq⟩,
    fun ⟨i, hEq⟩ ↦ ⟨i.1, Nat.le_of_lt_succ i.2, hEq⟩⟩

lemma card_image_Iic_of_strictMono_le {α : Type*} [LinearOrder α] (ℓ : ℕ) {y : ℕ → α}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) : #((Finset.Iic ℓ).image y) = ℓ + 1 := by
  rw [Finset.card_image_of_injOn (injOn_Iic_of_strictMono_le hy), Nat.card_Iic]

lemma erase_zero_image_Iic {α : Type*} [LinearOrder α] {ℓ : ℕ} {y : ℕ → α}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) :
    ((Finset.Iic ℓ).image y).erase (y 0) = (Finset.Icc 1 ℓ).image y := by
  ext z; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_Iic, Finset.mem_Icc]
  constructor
  · rintro ⟨hne, i, hi, rfl⟩; refine ⟨i, ⟨?_, hi⟩, rfl⟩
    by_contra hi0; exact hne (congrArg y (by omega))
  · rintro ⟨i, ⟨hi1, hiℓ⟩, rfl⟩
    exact ⟨(hy (by omega) hiℓ).ne', i, hiℓ, rfl⟩

lemma erase_one_image_Iic {α : Type*} [LinearOrder α] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : ℕ → α}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) :
    ((Finset.Iic ℓ).image y).erase (y 1) = insert (y 0) ((Finset.Icc 2 ℓ).image y) := by
  ext z; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_Iic, Finset.mem_insert,
    Finset.mem_Icc]
  constructor
  · rintro ⟨hne, i, hi, rfl⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · exact Or.inl rfl
    · have hi1 : i ≠ 1 := fun h ↦ hne (congrArg y h)
      exact Or.inr ⟨i, ⟨by omega, hi⟩, rfl⟩
  · rintro (rfl | ⟨i, ⟨hi2, hiℓ⟩, rfl⟩)
    · exact ⟨(hy (by omega) hℓ).ne, 0, by omega, rfl⟩
    · exact ⟨(hy (by omega) hiℓ).ne', i, hiℓ, rfl⟩

lemma notMem_image_and_card_insert_of_le_one {α : Type*} [LinearOrder α] {ℓ m : ℕ} {y : ℕ → α}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) {J : Finset ℕ}
    (hJ : J ∈ (Finset.Icc 2 ℓ).powersetCard m) {z : α} (hz : z ≤ y 1) :
    z ∉ J.image y ∧ #(insert z (J.image y)) = m + 1 := by
  obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJ
  have hzNot : z ∉ J.image y := by
    rw [Finset.mem_image]; rintro ⟨j, hj, hEq⟩
    have hjIcc := Finset.mem_Icc.mp (hJsub hj)
    exact absurd hEq (lt_of_le_of_lt hz (hy (by omega) hjIcc.2)).ne'
  have hsubIic : (J : Set ℕ) ⊆ Finset.Iic ℓ := fun j hj ↦
    Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Finset.mem_Icc.mp (hJsub hj)).2)
  refine ⟨hzNot, ?_⟩
  rw [Finset.card_insert_of_notMem hzNot,
    Finset.card_image_of_injOn ((injOn_Iic_of_strictMono_le hy).mono hsubIic), hJcard]

lemma notMem_image_and_card_insert_of_lt_one {α : Type*} [LinearOrder α] {ℓ m : ℕ} {y : ℕ → α}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) {J : Finset ℕ}
    (hJ : J ∈ (Finset.Icc 1 ℓ).powersetCard m) {z : α} (hz : z < y 1) :
    z ∉ J.image y ∧ #(insert z (J.image y)) = m + 1 := by
  obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJ
  have hzNot : z ∉ J.image y := by
    rw [Finset.mem_image]; rintro ⟨j, hj, hEq⟩
    have hjIcc := Finset.mem_Icc.mp (hJsub hj)
    exact absurd hEq (lt_of_lt_of_le hz (le_of_strictMono_le hy hjIcc.1 hjIcc.2)).ne'
  have hsubIic : (J : Set ℕ) ⊆ Finset.Iic ℓ := fun j hj ↦
    Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Finset.mem_Icc.mp (hJsub hj)).2)
  refine ⟨hzNot, ?_⟩
  rw [Finset.card_insert_of_notMem hzNot,
    Finset.card_image_of_injOn ((injOn_Iic_of_strictMono_le hy).mono hsubIic), hJcard]

lemma card_insert_of_mem_omegaSet {α : Type*} [LinearOrder α] {k ℓ : ℕ} (hk : 1 ≤ k)
    {I : Finset ℕ} (hI : I ∈ (Finset.Icc 1 ℓ).powersetCard (k - 1))
    {y : ℕ → α} (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j)
    {yAux : Finset ℕ → α} (hyI : yAux I < y 1)
    (hyAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) → yAux J ≤ y 1)
    {J : Finset ℕ} (hJ : J ∈ omegaSet k ℓ I) :
    #(insert (yAux J) (J.image y)) = k := by
  rcases mem_omegaSet_iff.mp hJ with rfl | hJ2
  · have h := (notMem_image_and_card_insert_of_lt_one hy hI hyI).2; omega
  · have h := (notMem_image_and_card_insert_of_le_one hy hJ2 (hyAux hJ2)).2; omega

/-! ### 2. Separated sets (`\label{def: separated}`, lines 1522–1527) -/

/-- The 1-indexed sequence $a_1 < a_2 < \cdots < a_{|I|}$ of `I : Finset ℕ` extended by $a_0 = 0$
and $a_i = n$ for $i > |I|$ (so $a_k = n$ when $|I| = k - 1$). -/
def sepSeq (I : Finset ℕ) (n : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0
  else if hi : i - 1 < #I then I.orderEmbOfFin rfl ⟨i - 1, hi⟩
  else n

lemma sepSeq_zero (I : Finset ℕ) (n : ℕ) : sepSeq I n 0 = 0 := by rfl

lemma sepSeq_of_le_card {I : Finset ℕ} (n : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ #I) :
    sepSeq I n i = I.orderEmbOfFin rfl ⟨i - 1, by omega⟩ := by
  have h0 : i ≠ 0 := by omega
  have hlt : i - 1 < #I := by omega
  simp [sepSeq, h0, hlt]

lemma sepSeq_of_gt_card {I : Finset ℕ} (n : ℕ) {i : ℕ} (hi : #I < i) :
    sepSeq I n i = n := by
  have h0 : i ≠ 0 := by omega
  have hnlt : ¬ i - 1 < #I := by omega
  simp [sepSeq, h0, hnlt]

/-- Given $n \ge k \ge 3$, a subset $I \in [n]^{(k-1)}$ is *$(n, k)$-separated* if
$I = \{a_1 < a_2 < \cdots < a_{k-1}\}$ satisfies $a_1 = 1$, $a_2 = 2$, and
$a_{i+1} - a_i \ge n / (2k)$ for every $2 \le i \le k - 1$ where $a_k := n$. -/
def IsSeparatedSet (n k : ℕ) (I : Finset ℕ) : Prop :=
  3 ≤ k ∧ k ≤ n ∧ I ∈ (Finset.Icc 1 n).powersetCard (k - 1) ∧
    sepSeq I n 1 = 1 ∧ sepSeq I n 2 = 2 ∧
    ∀ ⦃i : ℕ⦄, 2 ≤ i → i ≤ k - 1 →
      (n : ℝ) / (2 * k) ≤ (sepSeq I n (i + 1) : ℝ) - (sepSeq I n i : ℝ)

lemma isSeparatedSet_iff {n k : ℕ} {I : Finset ℕ} :
    IsSeparatedSet n k I ↔
      3 ≤ k ∧ k ≤ n ∧ I ∈ (Finset.Icc 1 n).powersetCard (k - 1) ∧
        sepSeq I n 1 = 1 ∧ sepSeq I n 2 = 2 ∧
        ∀ ⦃i : ℕ⦄, 2 ≤ i → i ≤ k - 1 →
          (n : ℝ) / (2 * k) ≤ (sepSeq I n (i + 1) : ℝ) - (sepSeq I n i : ℝ) := Iff.rfl

lemma IsSeparatedSet.three_le {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) : 3 ≤ k := h.1
lemma IsSeparatedSet.le {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) : k ≤ n := h.2.1

lemma IsSeparatedSet.mem_powersetCard {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) :
    I ∈ (Finset.Icc 1 n).powersetCard (k - 1) := h.2.2.1

lemma IsSeparatedSet.subset_Icc {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) :
    I ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp h.mem_powersetCard).1

lemma IsSeparatedSet.card_eq {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) :
    #I = k - 1 := (Finset.mem_powersetCard.mp h.mem_powersetCard).2

lemma IsSeparatedSet.nonempty {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) :
    I.Nonempty := Finset.card_pos.mp (by have := h.three_le; have := h.card_eq; omega)

lemma IsSeparatedSet.sepSeq_one {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) :
    sepSeq I n 1 = 1 := h.2.2.2.1

lemma IsSeparatedSet.sepSeq_two {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) :
    sepSeq I n 2 = 2 := h.2.2.2.2.1

lemma IsSeparatedSet.sepSeq_last {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) :
    sepSeq I n k = n := sepSeq_of_gt_card n (by rw [h.card_eq]; have := h.three_le; omega)

lemma IsSeparatedSet.gap {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) {i : ℕ}
    (hi2 : 2 ≤ i) (hik : i ≤ k - 1) :
    (n : ℝ) / (2 * k) ≤ (sepSeq I n (i + 1) : ℝ) - (sepSeq I n i : ℝ) := h.2.2.2.2.2 hi2 hik

lemma IsSeparatedSet.sepSeq_mem {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k - 1) : sepSeq I n i ∈ I := by
  rw [sepSeq_of_le_card n hi1 (by rw [h.card_eq]; exact hik)]
  exact Finset.orderEmbOfFin_mem I rfl _

lemma IsSeparatedSet.one_mem {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) : 1 ∈ I :=
  h.sepSeq_one ▸ h.sepSeq_mem le_rfl (by have := h.three_le; omega)

lemma IsSeparatedSet.two_mem {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) : 2 ∈ I :=
  h.sepSeq_two ▸ h.sepSeq_mem (by decide) (by have := h.three_le; omega)

lemma IsSeparatedSet.sepSeq_strictMono {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k - 1) : sepSeq I n i < sepSeq I n j := by
  have hc := h.card_eq; have hk3 := h.three_le
  by_cases hi0 : i = 0
  · subst hi0; rw [sepSeq_zero]
    have hmem := h.subset_Icc (h.sepSeq_mem (by omega) hj)
    exact (Finset.mem_Icc.mp hmem).1
  · rw [sepSeq_of_le_card n (by omega) (by omega), sepSeq_of_le_card n (by omega) (by omega)]
    exact (I.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by dsimp; omega))

lemma IsSeparatedSet.sepSeq_max' {n k : ℕ} {I : Finset ℕ} (h : IsSeparatedSet n k I) :
    sepSeq I n (k - 1) = I.max' h.nonempty := by
  have hc := h.card_eq; have hk3 := h.three_le
  rw [sepSeq_of_le_card n (by omega) (by omega)]
  have he : (⟨k - 1 - 1, by omega⟩ : Fin #I) = ⟨#I - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [he, Finset.orderEmbOfFin_last rfl (by omega)]

/-- For $k = 3$ and any $n \ge 3$, `{1, 2}` is the unique `(n, 3)`-separated set. -/
theorem isSeparatedSet_three_iff {n : ℕ} (hn : 3 ≤ n) {I : Finset ℕ} :
    IsSeparatedSet n 3 I ↔ I = {1, 2} := by
  constructor
  · intro h
    have hsub : ({1, 2} : Finset ℕ) ⊆ I := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [h.one_mem, h.two_mem]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [h.card_eq]; decide)).symm
  · rintro rfl
    have hpow : ({1, 2} : Finset ℕ) ∈ (Finset.Icc 1 n).powersetCard 2 := by
      rw [Finset.mem_powersetCard]; refine ⟨?_, by decide⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]; rcases hx with rfl | rfl <;> omega
    have hcard : #({1, 2} : Finset ℕ) = 2 := by decide
    have ha0 : (({1, 2} : Finset ℕ).orderEmbOfFin rfl ⟨0, by rw [hcard]; omega⟩) = 1 := by
      have hmin := Finset.orderEmbOfFin_zero (s := ({1, 2} : Finset ℕ)) rfl (by rw [hcard]; omega)
      simpa using hmin
    have ha1 : (({1, 2} : Finset ℕ).orderEmbOfFin rfl ⟨1, by rw [hcard]; omega⟩) = 2 := by
      have hmax := Finset.orderEmbOfFin_last (s := ({1, 2} : Finset ℕ)) rfl (by rw [hcard]; omega)
      simpa using hmax
    refine ⟨le_rfl, hn, hpow, ?_, ?_, ?_⟩
    · rw [sepSeq_of_le_card n le_rfl (by rw [hcard]; omega)]; exact ha0
    · rw [sepSeq_of_le_card n (by omega) (by rw [hcard])]; exact ha1
    · intro i hi2 hik; have hiEq : i = 2 := by omega
      subst hiEq; rw [sepSeq_of_gt_card n (by rw [hcard]; omega),
        sepSeq_of_le_card n (by omega) (by rw [hcard]), ha1]
      have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith

/-- Explicit existence of an `(n, k)`-separated set for all `3 ≤ k` and `2 * k ≤ n`. -/
theorem exists_isSeparatedSet {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    ∃ I : Finset ℕ, IsSeparatedSet n k I := by
  let q := n / (2 * k)
  let d := q + 1
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hqmul : q * (2 * k) ≤ n := Nat.div_mul_le_self n (2 * k)
  have hd_pos : 1 ≤ d := by omega
  let f : Fin (k - 1) → ℕ := fun j ↦ if j.1 = 0 then 1 else 2 + (j.1 - 1) * d
  have hf_strict : StrictMono f := by
    refine fun a b hab ↦ ?_
    rw [Fin.lt_def] at hab
    by_cases ha0 : a.1 = 0
    · have hb0 : b.1 ≠ 0 := by omega
      simp only [f, ha0, hb0, ↓reduceIte]; omega
    · have hb0 : b.1 ≠ 0 := by omega
      simp only [f, ha0, hb0, ↓reduceIte]
      have : (a.1 - 1) * d < (b.1 - 1) * d := Nat.mul_lt_mul_of_pos_right (by omega) hd_pos
      omega
  have hlast_le : 2 + (k - 3) * d + d ≤ n := by
    have hk3 : (k - 3) + 3 = k := by omega
    calc 2 + (k - 3) * d + d
        = 2 + ((k - 3) + 1) * (q + 1) := by dsimp [d]; ring
      _ ≤ q * (2 * ((k - 3) + 3)) := by nlinarith
      _ = q * (2 * k) := by rw [hk3]
      _ ≤ n := hqmul
  let I := Finset.univ.image f
  have hIcard : #I = k - 1 :=
    (Finset.card_image_of_injective _ hf_strict.injective).trans (Finset.card_fin _)
  have hIsub : I ⊆ Finset.Icc 1 n := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rw [Finset.mem_Icc]
    by_cases hj0 : j.1 = 0
    · simp [f, hj0]; omega
    · simp only [f, hj0, ↓reduceIte]
      have hle : (j.1 - 1) * d ≤ (k - 3) * d := Nat.mul_le_mul_right d (by have := j.2; omega)
      omega
  have hf_emb : ∀ j : Fin #I, I.orderEmbOfFin rfl j = f ⟨j.1, by omega⟩ := fun j ↦ by
    let f' : Fin #I → ℕ := fun r ↦ f ⟨r.1, by omega⟩
    have hf' : StrictMono f' := fun a b hab ↦ hf_strict (Fin.lt_def.mpr (Fin.lt_def.mp hab))
    have hmem : ∀ r : Fin #I, f' r ∈ I := fun r ↦
      Finset.mem_image_of_mem f (Finset.mem_univ (⟨r.1, by omega⟩ : Fin (k - 1)))
    exact (congrArg (fun g ↦ g j) (Finset.orderEmbOfFin_unique rfl hmem hf')).symm
  have hd_real : (n : ℝ) / (2 * k) ≤ (d : ℝ) := by
    have hmod : 2 * k * q + n % (2 * k) = n := Nat.div_add_mod n (2 * k)
    have hlt : n % (2 * k) < 2 * k := Nat.mod_lt n (by positivity)
    have hn_le : (n : ℝ) ≤ (d : ℝ) * (2 * k) := by
      have hnat : n ≤ (q + 1) * (2 * k) := by
        calc n = 2 * k * q + n % (2 * k) := hmod.symm
          _ ≤ 2 * k * q + 2 * k := by omega
          _ = (q + 1) * (2 * k) := by ring
      exact_mod_cast hnat
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    exact (div_le_iff₀ hk_pos).mpr (by simpa [mul_comm] using hn_le)
  refine ⟨I, hk, by omega, Finset.mem_powersetCard.mpr ⟨hIsub, hIcard⟩, ?_, ?_, ?_⟩
  · rw [sepSeq_of_le_card n le_rfl (by omega), hf_emb]; simp [f]
  · rw [sepSeq_of_le_card n (by omega) (by omega), hf_emb]; simp [f]
  · intro i hi2 hik
    have hai : sepSeq I n i = 2 + (i - 2) * d := by
      rw [sepSeq_of_le_card n (by omega) (by omega), hf_emb]
      have hi1 : i - 1 ≠ 0 := by omega
      simp only [f, hi1, ↓reduceIte]; rw [show i - 1 - 1 = i - 2 by omega]
    by_cases hik' : i = k - 1
    · subst hik'
      rw [sepSeq_of_gt_card n (by omega), hai]
      have hk12 : k - 1 - 2 = k - 3 := by omega
      rw [hk12]
      have hcast : (d : ℝ) ≤ (n : ℝ) - ((2 + (k - 3) * d : ℕ) : ℝ) := by
        have h1' : ((2 + (k - 3) * d : ℕ) : ℝ) + (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlast_le
        linarith
      exact hd_real.trans hcast
    · have hai1 : sepSeq I n (i + 1) = 2 + (i - 1) * d := by
        rw [sepSeq_of_le_card n (by omega) (by omega), hf_emb]
        have hi0 : i + 1 - 1 ≠ 0 := by omega
        simp only [f, hi0, ↓reduceIte]; rw [show i + 1 - 1 - 1 = i - 1 by omega]
      rw [hai1, hai]
      have hdiff : ((2 + (i - 1) * d : ℕ) : ℝ) - ((2 + (i - 2) * d : ℕ) : ℝ) = (d : ℝ) := by
        have hEq : 2 + (i - 1) * d = (2 + (i - 2) * d) + d := by
          have : i - 1 = (i - 2) + 1 := by omega
          rw [this, Nat.succ_mul]; omega
        rw [hEq, Nat.cast_add]; ring
      rw [hdiff]; exact hd_real

/-! ### 3. Ordered subhypergraph restriction (`ramsey_steiner.tex`, lines 2270–2283 & 2944–2950) -/

/-- Monotone gap-preserving ordered subhypergraph restriction: if $3 \le m \le t$,
$I' \in [t]^{(m-1)}$ and $I'' \in [t']^{(m-1)}$ both contain $1$ and the consecutive gaps of $I'$
in $[t]$ are bounded by the corresponding gaps of $I''$ in $[t']$, then every ordered $m$-graph
$F'' \in \mathcal{F}_{I''}^{(m)}(t')$ contains some $F' \in \mathcal{F}_{I'}^{(m)}(t)$ as an
ordered subhypergraph. -/
theorem exists_mem_FFamily_ordEmbeds_of_gaps {m t t' : ℕ} {I' I'' : Finset ℕ}
    (hm : 3 ≤ m) (ht : m ≤ t)
    (hI' : I' ∈ (Finset.Icc 1 t).powersetCard (m - 1)) (h1' : 1 ∈ I')
    (hI'' : I'' ∈ (Finset.Icc 1 t').powersetCard (m - 1)) (h1'' : 1 ∈ I'')
    (hgap : ∀ ⦃r : ℕ⦄, r + 1 < m - 1 →
      sepSeq I' t (r + 2) - sepSeq I' t (r + 1) ≤
        sepSeq I'' t' (r + 2) - sepSeq I'' t' (r + 1))
    (hlast : t - sepSeq I' t (m - 1) ≤ t' - sepSeq I'' t' (m - 1))
    {F'' : OrderedHypergraph.{u} m} (hF'' : F'' ∈ FFamily.{u} m t' I'') :
    ∃ F' ∈ FFamily.{u} m t I', OrdEmbeds F' F'' := by
  classical
  obtain ⟨hI'sub, hI'card⟩ := Finset.mem_powersetCard.mp hI'
  obtain ⟨hI''sub, hI''card⟩ := Finset.mem_powersetCard.mp hI''
  let b : Fin (m - 1) ↪o ℕ := I'.orderEmbOfFin hI'card
  let a : Fin (m - 1) ↪o ℕ := I''.orderEmbOfFin hI''card
  have hb0 : b ⟨0, by omega⟩ = 1 := by
    rw [Finset.orderEmbOfFin_zero hI'card (by omega)]
    exact le_antisymm (Finset.min'_le _ _ h1')
      (Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_Icc.mp (hI'sub hx)).1)
  have ha0 : a ⟨0, by omega⟩ = 1 := by
    rw [Finset.orderEmbOfFin_zero hI''card (by omega)]
    exact le_antisymm (Finset.min'_le _ _ h1'')
      (Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_Icc.mp (hI''sub hx)).1)
  have hb_eq_sep : ∀ r : Fin (m - 1), b r = sepSeq I' t (r.1 + 1) := fun r ↦ by
    rw [sepSeq_of_le_card t (by omega) (by rw [hI'card]; omega)]
    exact (I'.orderEmbOfFin_unique hI'card (fun i ↦ Finset.orderEmbOfFin_mem I' rfl ⟨i.1, by omega⟩)
      (fun i j hij ↦ (I'.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hij)))
      |> congrArg (fun g ↦ g r))
  have ha_eq_sep : ∀ r : Fin (m - 1), a r = sepSeq I'' t' (r.1 + 1) := fun r ↦ by
    rw [sepSeq_of_le_card t' (by omega) (by rw [hI''card]; omega)]
    exact (I''.orderEmbOfFin_unique hI''card
      (fun i ↦ Finset.orderEmbOfFin_mem I'' rfl ⟨i.1, by omega⟩)
      (fun i j hij ↦ (I''.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hij)))
      |> congrArg (fun g ↦ g r))
  let idxSet (j : ℕ) : Finset (Fin (m - 1)) := Finset.univ.filter (fun r ↦ b r ≤ j)
  have hidx_ne : ∀ {j : ℕ}, 1 ≤ j → (idxSet j).Nonempty := fun {j} hj ↦
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  let σ : ℕ → ℕ := fun j ↦
    if hj : 1 ≤ j then
      let r := (idxSet j).max' (hidx_ne hj)
      a r + (j - b r)
    else 0
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ_at_b : ∀ s : Fin (m - 1), σ (b s) = a s := fun s ↦ by
    have hbs1 : 1 ≤ b s := (Finset.mem_Icc.mp (hI'sub (Finset.orderEmbOfFin_mem I' hI'card s))).1
    have hmax : (idxSet (b s)).max' (hidx_ne hbs1) = s := by
      refine le_antisymm (Finset.max'_le _ _ _ fun r hr ↦ ?_)
        (Finset.le_max' (idxSet (b s)) s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_rfl⟩))
      exact b.le_iff_le.mp (Finset.mem_filter.mp hr).2
    simp [σ, hbs1, hmax]
  have hσ1 : σ 1 = 1 := by have h := hσ_at_b ⟨0, by omega⟩; rwa [hb0, ha0] at h
  have hσ_step : ∀ j : ℕ, 1 ≤ j → σ j < σ (j + 1) := fun j hj ↦ by
    have hj1 : 1 ≤ j + 1 := by omega
    set r := (idxSet j).max' (hidx_ne hj)
    set r' := (idxSet (j + 1)).max' (hidx_ne hj1)
    have hr_le : b r ≤ j := (Finset.mem_filter.mp ((idxSet j).max'_mem (hidx_ne hj))).2
    have hr'_le : b r' ≤ j + 1 := (Finset.mem_filter.mp ((idxSet (j + 1)).max'_mem (hidx_ne hj1))).2
    have hrr' : r ≤ r' :=
      Finset.le_max' (idxSet (j + 1)) r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩)
    simp only [σ, hj, hj1, ↓reduceDIte]
    change a r + (j - b r) < a r' + (j + 1 - b r')
    rcases eq_or_lt_of_le hrr' with hEq | hlt
    · rw [← hEq]; omega
    · have hr'_le_succ : r'.1 ≤ r.1 + 1 := by
        by_contra! hgt
        have hmid : b ⟨r.1 + 1, by have := r'.2; omega⟩ < b r' :=
          b.strictMono (Fin.lt_def.mpr hgt)
        have hmem : (⟨r.1 + 1, by have := r'.2; omega⟩ : Fin (m - 1)) ∈ idxSet j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have := Fin.le_def.mp (Finset.le_max' (idxSet j) _ hmem)
        dsimp at this; omega
      have hr'Eq : r' = ⟨r.1 + 1, by have := r'.2; omega⟩ :=
        Fin.ext (by dsimp; have := Fin.lt_def.mp hlt; omega)
      have hbr' : b r' = j + 1 := by
        by_contra hne
        have hmem : r' ∈ idxSet j := Finset.mem_filter.mpr ⟨Finset.mem_univ r', by omega⟩
        have := Fin.le_def.mp (Finset.le_max' (idxSet j) r' hmem)
        have := Fin.lt_def.mp hlt; omega
      have hbgap : b r' - b r ≤ a r' - a r := by
        have hg := hgap (r := r.1) (by have := r'.2; omega)
        rw [← hb_eq_sep r, ← hb_eq_sep ⟨r.1 + 1, by have := r'.2; omega⟩, ← hr'Eq,
          ← ha_eq_sep r, ← ha_eq_sep ⟨r.1 + 1, by have := r'.2; omega⟩, ← hr'Eq] at hg
        exact hg
      have hab_lt : a r < a r' := a.strictMono hlt
      omega
  have hσ_strict : StrictMono σ := by
    intro i j hij
    obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
    induction d with
    | zero =>
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [hσ0, hσ1]
      · simpa using hσ_step i (by omega)
    | succ d ih =>
      exact (ih (by omega)).trans (by simpa [Nat.add_assoc] using hσ_step (i + 1 + d) (by omega))
  have hσt_le : σ t ≤ t' := by
    have ht1 : 1 ≤ t := by omega
    have hbm_le : b ⟨m - 2, by omega⟩ ≤ t :=
      (Finset.mem_Icc.mp (hI'sub (Finset.orderEmbOfFin_mem I' hI'card _))).2
    have hmax : (idxSet t).max' (hidx_ne ht1) = ⟨m - 2, by omega⟩ :=
      le_antisymm (Finset.max'_le _ _ _ fun r _ ↦ Fin.le_def.mpr (by dsimp; have := r.2; omega))
        (Finset.le_max' (idxSet t) ⟨m - 2, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbm_le⟩))
    simp only [σ, ht1, ↓reduceDIte, hmax]
    have ham_le : a ⟨m - 2, by omega⟩ ≤ t' :=
      (Finset.mem_Icc.mp (hI''sub (Finset.orderEmbOfFin_mem I'' hI''card _))).2
    have hb_sep := hb_eq_sep ⟨m - 2, by omega⟩
    have ha_sep := ha_eq_sep ⟨m - 2, by omega⟩
    have hm1 : m - 2 + 1 = m - 1 := by omega
    rw [hm1] at hb_sep ha_sep
    omega
  have hσ_image_I' : I'.image σ = I'' := by
    ext z; simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have huRange : u ∈ Set.range b := by rw [Finset.range_orderEmbOfFin]; exact hu
      rcases huRange with ⟨s, rfl⟩
      rw [hσ_at_b s]; exact Finset.orderEmbOfFin_mem I'' hI''card s
    · intro hz
      have hzRange : z ∈ Set.range a := by rw [Finset.range_orderEmbOfFin]; exact hz
      rcases hzRange with ⟨s, rfl⟩
      exact ⟨b s, Finset.orderEmbOfFin_mem I' hI'card s, hσ_at_b s⟩
  have hσ_powerset : ∀ {J : Finset ℕ}, J ∈ (Finset.Icc 2 t).powersetCard (m - 1) →
      J.image σ ∈ (Finset.Icc 2 t').powersetCard (m - 1) := by
    intro J hJ; obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.mem_powersetCard]
    refine ⟨?_, (Finset.card_image_of_injective _ hσ_strict.injective).trans hJcard⟩
    intro z hz; rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    obtain ⟨hj2, hjt⟩ := Finset.mem_Icc.mp (hJsub hj)
    have h1lt : 1 < σ j := hσ1 ▸ hσ_strict (by omega : 1 < j)
    have hjle : σ j ≤ t' := (hσ_strict.monotone hjt).trans hσt_le
    exact Finset.mem_Icc.mpr ⟨by omega, hjle⟩
  have hσ_omega : ∀ {J : Finset ℕ}, J ∈ omegaSet m t I' → J.image σ ∈ omegaSet m t' I'' := by
    intro J hJ; rcases mem_omegaSet_iff.mp hJ with rfl | hJ2
    · exact hσ_image_I' ▸ self_mem_omegaSet m t' I''
    · exact mem_omegaSet_iff.mpr (Or.inr (hσ_powerset hJ2))
  rcases mem_FFamily_iff.mp hF'' with ⟨x, xAux, hxMono, hxI'', hxAux, _, hedges⟩
  let S : Finset F''.V :=
    (Finset.Iic t).image (fun i ↦ x (σ i)) ∪
      (omegaSet m t I').image (fun J ↦ xAux (J.image σ))
  have hxMemS : ∀ {i : ℕ}, i ≤ t → x (σ i) ∈ S := fun {i} hi ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr hi))
  have hAuxMemS : ∀ {J : Finset ℕ}, J ∈ omegaSet m t I' → xAux (J.image σ) ∈ S := fun {J} hJ ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hJ)
  let x' : ℕ → {v : F''.V // v ∈ S} := fun i ↦
    if hi : i ≤ t then ⟨x (σ i), hxMemS hi⟩ else ⟨x (σ 0), hxMemS (Nat.zero_le t)⟩
  let xAux' : Finset ℕ → {v : F''.V // v ∈ S} := fun J ↦
    if hJ : J ∈ omegaSet m t I' then ⟨xAux (J.image σ), hAuxMemS hJ⟩
    else ⟨x (σ 0), hxMemS (Nat.zero_le t)⟩
  let valEmb : {v : F''.V // v ∈ S} ↪ F''.V := Function.Embedding.subtype (· ∈ S)
  have hedge_map : ∀ {J : Finset ℕ}, J ∈ omegaSet m t I' →
      (insert (xAux' J) (J.image x')).map valEmb =
        insert (xAux (J.image σ)) ((J.image σ).image x) := by
    intro J hJ
    have hJsub := subset_Icc_one_of_mem_omegaSet hI'sub hJ
    rw [Finset.map_insert, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    have hhead : valEmb (xAux' J) = xAux (J.image σ) := by
      simp only [xAux', hJ, ↓reduceDIte]; rfl
    rw [hhead]; congr 1; refine Finset.image_congr fun j hj ↦ ?_
    have hjt : j ≤ t := (Finset.mem_Icc.mp (hJsub hj)).2
    dsimp only [Function.comp_apply]; simp only [x', hjt, ↓reduceDIte]; rfl
  let F' : OrderedHypergraph.{u} m :=
    { V := {v : F''.V // v ∈ S}
      toUniformHypergraph :=
        { edges := (omegaSet m t I').image (fun J ↦ insert (xAux' J) (J.image x'))
          edge_card := by
            intro e he; rcases Finset.mem_image.mp he with ⟨J, hJ, rfl⟩
            have hmemE : (insert (xAux' J) (J.image x')).map valEmb ∈ F''.edges := by
              rw [hedge_map hJ, hedges]
              exact Finset.mem_image_of_mem _ (hσ_omega hJ)
            exact (Finset.card_map valEmb).symm.trans (F''.edge_card _ hmemE) } }
  refine ⟨F', ?_, ordEmbeds_iff.mpr ⟨OrderEmbedding.subtype (· ∈ S), ?_⟩⟩
  · rw [mem_FFamily_iff]
    refine ⟨x', xAux', ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij hjt
      have hit : i ≤ t := by omega
      simp only [x', hit, hjt, ↓reduceDIte]
      exact hxMono (hσ_strict hij) ((hσ_strict.monotone hjt).trans hσt_le)
    · have hI'mem : I' ∈ omegaSet m t I' := self_mem_omegaSet m t I'
      ext1; simp only [xAux', x', hI'mem, Nat.zero_le t, ↓reduceDIte, hσ_image_I', hxI'', hσ0]
    · intro J hJ2
      have hJom : J ∈ omegaSet m t I' := mem_omegaSet_iff.mpr (Or.inr hJ2)
      have ht1 : 1 ≤ t := by omega
      obtain ⟨h1, h2⟩ := hxAux (hσ_powerset hJ2)
      simp only [xAux', x', hJom, Nat.zero_le t, ht1, ↓reduceDIte]
      change x (σ 0) ≤ xAux (J.image σ) ∧ xAux (J.image σ) ≤ x (σ 1)
      rw [hσ0, hσ1]; exact ⟨h1, h2⟩
    · ext ⟨v, hv⟩
      simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image, Finset.mem_Iic]
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_image.mp hv1 with ⟨i, hi, rfl⟩
        rw [Finset.mem_Iic] at hi
        exact Or.inl ⟨i, hi, by simp only [x', hi, ↓reduceDIte]⟩
      · rcases Finset.mem_image.mp hv2 with ⟨J, hJ, rfl⟩
        exact Or.inr ⟨J, hJ, by simp only [xAux', hJ, ↓reduceDIte]⟩
    · ext e
      change e ∈ (omegaSet m t I').image (fun J ↦ insert (xAux' J) (J.image x')) ↔ _
      simp only [Finset.mem_image]
      refine exists_congr fun J ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        (subst h; ext a; simp only [Finset.mem_insert, Finset.mem_image])
  · rw [isOrdEmbed_iff]; intro e he
    change e ∈ (omegaSet m t I').image (fun J ↦ insert (xAux' J) (J.image x')) at he
    rcases Finset.mem_image.mp he with ⟨J, hJ, rfl⟩
    have hmEq : (insert (xAux' J) (J.image x')).map (OrderEmbedding.subtype (· ∈ S)).toEmbedding =
        (insert (xAux' J) (J.image x')).map valEmb := rfl
    rw [hmEq, hedge_map hJ, hedges]
    exact Finset.mem_image_of_mem _ (hσ_omega hJ)

/-- Separated-set specialization of `exists_mem_FFamily_ordEmbeds_of_gaps`: if $I \in [n]^{(k-1)}$
is $(n, k)$-separated ($k \ge 4$), $I' \in [t]^{(k-2)}$ is $(t, k - 1)$-separated, and
$t + 1 \le n / (2k)$, then every $F'' \in \mathcal{F}_{I \setminus \{\max I\}}^{(k-1)}(\max I - 1)$
contains some $F' \in \mathcal{F}_{I'}^{(k-1)}(t)$ as an ordered subhypergraph. -/
theorem exists_mem_FFamily_ordEmbeds_of_isSeparatedSet_erase_max {n k t : ℕ} {I I' : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I) (hI' : IsSeparatedSet t (k - 1) I')
    (ht_gap : (t : ℝ) + 1 ≤ (n : ℝ) / (2 * k))
    {F'' : OrderedHypergraph.{u} (k - 1)}
    (hF'' : F'' ∈ FFamily.{u} (k - 1) (I.max' hI.nonempty - 1) (I.erase (I.max' hI.nonempty))) :
    ∃ F' ∈ FFamily.{u} (k - 1) t I', OrdEmbeds F' F'' := by
  set M := I.max' hI.nonempty
  set I'' := I.erase M
  have hM_eq : sepSeq I n (k - 1) = M := hI.sepSeq_max'
  have h2_lt_M : 2 < M := by
    have := hI.sepSeq_strictMono (i := 2) (j := k - 1) (by omega) le_rfl
    rw [hI.sepSeq_two, hM_eq] at this; exact this
  have hI''_card : #I'' = k - 2 := by
    rw [Finset.card_erase_of_mem (I.max'_mem hI.nonempty), hI.card_eq]; omega
  have hI''_sub : I'' ⊆ Finset.Icc 1 (M - 1) := by
    intro x hx; obtain ⟨hne, hxI⟩ := Finset.mem_erase.mp hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hI.subset_Icc hxI)).1
    have hxle : x ≤ M := I.le_max' x hxI
    exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
  have h1'' : 1 ∈ I'' := Finset.mem_erase.mpr ⟨by omega, hI.one_mem⟩
  have hsep_I'' : ∀ i : ℕ, 1 ≤ i → i ≤ k - 2 → sepSeq I'' (M - 1) i = sepSeq I n i := by
    intro i hi1 hik
    have hcI := hI.card_eq
    rw [sepSeq_of_le_card (M - 1) hi1 (by rw [hI''_card]; omega),
      sepSeq_of_le_card n hi1 (by omega)]
    let g : Fin #I'' → ℕ := fun r ↦ I.orderEmbOfFin rfl ⟨r.1, by have := r.2; omega⟩
    have hg_strict : StrictMono g := fun a b hab ↦
      (I.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hab))
    have hg_mem : ∀ r : Fin #I'', g r ∈ I'' := fun r ↦ by
      refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem I rfl _⟩
      have hrlt : r.1 < k - 2 := by have := r.2; omega
      have hltM : g r < sepSeq I n (k - 1) := by
        rw [sepSeq_of_le_card n (by omega) (by rw [hcI])]
        exact (I.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by dsimp; omega))
      rw [hM_eq] at hltM; exact hltM.ne
    exact congrArg (fun f ↦ f ⟨i - 1, by omega⟩)
      (Finset.orderEmbOfFin_unique rfl hg_mem hg_strict).symm
  have hgap_nat : ∀ i : ℕ, 2 ≤ i → i ≤ k - 2 →
      t + 1 ≤ sepSeq I n (i + 1) - sepSeq I n i := by
    intro i hi2 hik
    have hle_i : sepSeq I n i ≤ sepSeq I n (i + 1) :=
      (hI.sepSeq_strictMono (by omega) (by omega)).le
    have hreal := ht_gap.trans (hI.gap hi2 (by omega))
    have hcast : ((t + 1 : ℕ) : ℝ) ≤ ((sepSeq I n (i + 1) - sepSeq I n i : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle_i]; exact hreal
    exact_mod_cast hcast
  have hlast_I'' : t ≤ (M - 1) - sepSeq I'' (M - 1) (k - 2) := by
    rw [hsep_I'' (k - 2) (by omega) le_rfl]
    have hg := hgap_nat (k - 2) (by omega) le_rfl
    have hk1 : k - 2 + 1 = k - 1 := by omega
    rw [hk1, hM_eq] at hg; omega
  refine exists_mem_FFamily_ordEmbeds_of_gaps (m := k - 1) (by omega) hI'.le
    hI'.mem_powersetCard hI'.one_mem
    (Finset.mem_powersetCard.mpr ⟨hI''_sub, by rw [hI''_card]; omega⟩) h1'' ?_ ?_ hF''
  · intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [hI'.sepSeq_two, hI'.sepSeq_one, hsep_I'' 2 (by omega) (by omega),
        hsep_I'' 1 (by omega) (by omega), hI.sepSeq_two, hI.sepSeq_one]
    · rw [hsep_I'' (r + 2) (by omega) (by omega), hsep_I'' (r + 1) (by omega) (by omega)]
      have hg := hgap_nat (r + 1) (by omega) (by omega)
      have hr2 : r + 1 + 1 = r + 2 := by omega
      rw [hr2] at hg
      have hb_le : sepSeq I' t (r + 2) ≤ t :=
        (Finset.mem_Icc.mp (hI'.subset_Icc (hI'.sepSeq_mem (by omega) (by omega)))).2
      omega
  · have hm1 : k - 1 - 1 = k - 2 := by omega
    rw [hm1]; omega

/-! ### 4. Right-comb extension from non-split auxiliary edges -/

/-- If `4 ≤ k ≤ ℓ`, `y 0 < y 1 < ... < y ℓ`, `{y 1, y 2, y ℓ}` forms a right comb,
`J ∈ {2, ..., ℓ}^{(k-1)}` contains `ℓ`, and `yJ ≤ y 1`, then `YJ := insert yJ (J.image y)`
satisfies `leftPart YJ = {yJ}` and `rightPart YJ = J.image y`. -/
theorem fact_bigFact_claim {N k ℓ : ℕ} (hk : 4 ≤ k) (hkℓ : k ≤ ℓ)
    {y : ℕ → Fin (2 ^ N)} (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j)
    (h12ℓ : IsRightComb ({y 1, y 2, y ℓ} : Finset (Fin (2 ^ N))))
    {J : Finset ℕ} (hJ : J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1)) (hℓJ : ℓ ∈ J)
    {yJ : Fin (2 ^ N)} (hyJ1 : yJ ≤ y 1) :
    leftPart (insert yJ (J.image y)) = {yJ} ∧
      rightPart (insert yJ (J.image y)) = J.image y := by
  obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJ
  obtain ⟨_, hcardYJ⟩ := notMem_image_and_card_insert_of_le_one hy hJ hyJ1
  set YJ := insert yJ (J.image y)
  have hcard : #YJ = k := by rw [hcardYJ]; omega
  have hne : YJ.Nonempty := ⟨yJ, Finset.mem_insert_self _ _⟩
  have hmin : YJ.min' hne = yJ := by
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
      (Finset.le_min' _ _ _ fun z hz ↦ ?_)
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact le_rfl
    · rcases Finset.mem_image.mp hz' with ⟨i, hi, rfl⟩
      obtain ⟨hi2, hiℓ⟩ := Finset.mem_Icc.mp (hJsub hi)
      exact hyJ1.trans (hy (by omega) hiℓ).le
  have hmax : YJ.max' hne = y ℓ := by
    refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_)
      (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y hℓJ)))
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hyJ1.trans (hy (by omega) le_rfl).le
    · rcases Finset.mem_image.mp hz' with ⟨i, hi, rfl⟩
      exact le_of_strictMono_le hy (Finset.mem_Icc.mp (hJsub hi)).2 le_rfl
  obtain ⟨hminL, hmaxR⟩ := min'_mem_leftPart_and_max'_mem_rightPart (X := YJ) (by omega) hne
  rw [hmin] at hminL; rw [hmax] at hmaxR
  have hgca : setGca YJ = gca yJ (y ℓ) := by rw [setGca_of_nonempty hne, hmin, hmax]
  have hdel12ℓ : delta (y 1) (y 2) < delta (y 2) (y ℓ) :=
    (isLeftComb_and_isRightComb_triple_iff (hy (by omega) (by omega))
      (hy (by omega) le_rfl)).2.mp h12ℓ
  have himg_sub_R : J.image y ⊆ rightPart YJ := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    rcases eq_or_ne i ℓ with rfl | hi_ne
    · exact hmaxR
    · obtain ⟨hi2, hiℓ⟩ := Finset.mem_Icc.mp (hJsub hi)
      have hyJi : yJ < y i := lt_of_le_of_lt hyJ1 (hy (by omega) hiℓ)
      have hyiℓ : y i < y ℓ := hy (by omega) le_rfl
      have hle1 : delta yJ (y i) ≤ delta (y 1) (y 2) :=
        delta_le_delta_of_interval hyJ1 (hy (by omega) (by omega)).le
          (le_of_strictMono_le hy hi2 hiℓ)
      have hle2 : delta (y 2) (y ℓ) ≤ delta (y i) (y ℓ) :=
        delta_le_delta_of_interval (le_of_strictMono_le hy hi2 hiℓ) hyiℓ.le le_rfl
      have hlt_del : delta yJ (y i) < delta (y i) (y ℓ) := by omega
      rcases delta_trichotomy_of_lt hyJi hyiℓ with ⟨hgt, _, _⟩ | ⟨_, _, hRi⟩
      · omega
      · exact mem_rightPart_iff.mpr ⟨Finset.mem_insert_of_mem hz, hgca ▸ hRi⟩
  have hdisj := Finset.disjoint_left.mp (disjoint_leftPart_rightPart YJ)
  have hR_eq : rightPart YJ = J.image y := by
    refine Finset.Subset.antisymm (fun z hz ↦ ?_) himg_sub_R
    rcases Finset.mem_insert.mp (rightPart_subset YJ hz) with rfl | hz'
    · exact False.elim (hdisj hminL hz)
    · exact hz'
  have hL_eq : leftPart YJ = {yJ} := by
    ext z; simp only [Finset.mem_singleton]
    refine ⟨fun hz ↦ ?_, fun hEq ↦ hEq ▸ hminL⟩
    rcases Finset.mem_insert.mp (leftPart_subset YJ hz) with rfl | hz'
    · rfl
    · exact False.elim (hdisj hz (himg_sub_R hz'))
  exact ⟨hL_eq, hR_eq⟩

/-- Let $4 \le k \le \ell$ and $y_0 < y_1 < \cdots < y_\ell$ in $\mathrm{Fin}(2^N)$. If
`{y 1, y 2, y ℓ}` forms a right comb and for every $J \in \{2, \ldots, \ell\}^{(k-1)}$ there exists
$y_J$ with $y_0 \le y_J \le y_1$ such that $\{y_J\} \cup \{y_j : j \in J\}$ does not form a
$(1, k - 1)$-split, then $\{y_0, y_1, \ldots, y_\ell\} \setminus \{y_1\} =
\{y_0, y_2, \ldots, y_\ell\}$ forms a right comb. -/
theorem fact_bigFact {N k ℓ : ℕ} (hk : 4 ≤ k) (hkℓ : k ≤ ℓ)
    {y : ℕ → Fin (2 ^ N)} (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j)
    (h12ℓ : IsRightComb ({y 1, y 2, y ℓ} : Finset (Fin (2 ^ N))))
    (hnoSplit : ∀ J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1),
      ∃ yJ : Fin (2 ^ N), y 0 ≤ yJ ∧ yJ ≤ y 1 ∧ ¬ IsSplit 1 (k - 1) (insert yJ (J.image y))) :
    IsRightComb (((Finset.Iic ℓ).image y).erase (y 1)) := by
  let z : Fin ℓ → Fin (2 ^ N) := fun m ↦ if m.1 = 0 then y 0 else y (m.1 + 1)
  have hz_strict : StrictMono z := by
    intro a b hab; rw [Fin.lt_def] at hab
    by_cases ha0 : a.1 = 0
    · have hb0 : b.1 ≠ 0 := by omega
      simp only [z, ha0, hb0, ↓reduceIte]; exact hy (by omega) (by have := b.2; omega)
    · have hb0 : b.1 ≠ 0 := by omega
      simp only [z, ha0, hb0, ↓reduceIte]; exact hy (by omega) (by have := b.2; omega)
  have hz_img : Finset.univ.image z = ((Finset.Iic ℓ).image y).erase (y 1) := by
    rw [erase_one_image_Iic (by omega) hy]
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_Icc]
    constructor
    · rintro ⟨m, rfl⟩
      by_cases hm0 : m.1 = 0
      · exact Or.inl (by simp [z, hm0])
      · exact Or.inr ⟨m.1 + 1, ⟨by omega, by have := m.2; omega⟩, by simp [z, hm0]⟩
    · rintro (rfl | ⟨j, ⟨hj2, hjℓ⟩, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [z]⟩
      · refine ⟨⟨j - 1, by omega⟩, ?_⟩
        have hne : j - 1 ≠ 0 := by omega
        simp only [z, hne, ↓reduceIte]; congr 1; omega
  rw [← hz_img, isRightComb_image_iff_of_strictMono hz_strict]
  refine ⟨by omega, fun m hm ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have h01 : z ⟨0, by omega⟩ = y 0 := rfl
    have h12 : z ⟨1, by omega⟩ = y 2 := rfl
    have h23 : z ⟨2, hm⟩ = y 3 := rfl
    rw [h01, h12, h23]
    have hdel12ℓ : delta (y 1) (y 2) < delta (y 2) (y ℓ) :=
      (isLeftComb_and_isRightComb_triple_iff (hy (by omega) (by omega))
        (hy (by omega) le_rfl)).2.mp h12ℓ
    have hle1 : delta (y 0) (y 2) ≤ delta (y 1) (y 2) :=
      delta_le_delta_of_interval (hy (by omega) (by omega)).le
        (hy (by omega) (by omega)).le le_rfl
    have hle2 : delta (y 2) (y ℓ) ≤ delta (y 2) (y 3) :=
      delta_le_delta_of_interval le_rfl (hy (by omega) (by omega)).le
        (le_of_strictMono_le hy (by omega) le_rfl)
    omega
  · set j := m + 1
    have hj_eq0 : z ⟨m, by omega⟩ = y j := by simp [z, hm0, j]
    have hj_eq1 : z ⟨m + 1, by omega⟩ = y (j + 1) := by simp [z, j]
    have hj_eq2 : z ⟨m + 2, hm⟩ = y (j + 2) := by simp [z, j]
    rw [hj_eq0, hj_eq1, hj_eq2]
    let T : Finset ℕ := {j, j + 1, ℓ}
    have hTsub : T ⊆ Finset.Icc 2 ℓ := by
      intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]; rcases hx with rfl | rfl | rfl <;> omega
    have hTcard : #T = 3 := by
      have h1 : j ∉ ({j + 1, ℓ} : Finset ℕ) := by simp; omega
      have h2 : j + 1 ≠ ℓ := by omega
      simp [T, h1, h2]
    have hcardIcc : #(Finset.Icc 2 ℓ) = ℓ - 1 := by rw [Nat.card_Icc]; omega
    have hsdiff : k - 4 ≤ #(Finset.Icc 2 ℓ \ T) := by
      rw [Finset.card_sdiff_of_subset hTsub, hcardIcc, hTcard]; omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hsdiff
    let J := T ∪ S
    have hTJ : T ⊆ J := Finset.subset_union_left
    have hJsub : J ⊆ Finset.Icc 2 ℓ := Finset.union_subset hTsub (hSsub.trans Finset.sdiff_subset)
    have hJcard : #J = k - 1 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hSsub), hTcard, hScard]
      omega
    have hJpow : J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) :=
      Finset.mem_powersetCard.mpr ⟨hJsub, hJcard⟩
    have hℓJ : ℓ ∈ J := hTJ (by simp [T])
    obtain ⟨yJ, _, hyJ1, hnSplit⟩ := hnoSplit J hJpow
    obtain ⟨hL_eq, _⟩ := fact_bigFact_claim hk hkℓ hy h12ℓ hJpow hℓJ hyJ1
    obtain ⟨_, hcardYJ⟩ := notMem_image_and_card_insert_of_le_one hy hJpow hyJ1
    set YJ := insert yJ (J.image y)
    have hcard_eq : #YJ = k := by rw [hcardYJ]; omega
    have hLcard : #(leftPart YJ) = 1 := by simp [hL_eq]
    have hRYJ : IsRightComb YJ := by
      rcases shape_classification_of_card_eq hk hcard_eq with hL | hR | hB | hS1 | hS2
      · have := (hL.leftPart_and_rightPart).2.2.1; omega
      · exact hR
      · have := (isBalancedSplit_iff.mp hB).2.2.2.1; omega
      · have := (isSplit_iff.mp hS1).2.2.2.2.2.1; omega
      · exact False.elim (hnSplit hS2)
    have hsub3 : ({y j, y (j + 1), y ℓ} : Finset (Fin (2 ^ N))) ⊆ YJ := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      rcases hv with rfl | rfl | rfl
      · exact ⟨j, hTJ (by simp [T]), rfl⟩
      · exact ⟨j + 1, hTJ (by simp [T]), rfl⟩
      · exact ⟨ℓ, hℓJ, rfl⟩
    have hcard3 : #({y j, y (j + 1), y ℓ} : Finset (Fin (2 ^ N))) = 3 := by
      have hyj1 : y j < y (j + 1) := hy (by omega) (by omega)
      have hyj2 : y (j + 1) < y ℓ := hy (by omega) le_rfl
      have h1 : y j ∉ ({y (j + 1), y ℓ} : Finset (Fin (2 ^ N))) := by
        simp [hyj1.ne, (hyj1.trans hyj2).ne]
      simp [h1, hyj2.ne]
    have hR3 : IsRightComb ({y j, y (j + 1), y ℓ} : Finset (Fin (2 ^ N))) :=
      hRYJ.subset hsub3 hcard3.ge
    have hlt_j : delta (y j) (y (j + 1)) < delta (y (j + 1)) (y ℓ) :=
      (isLeftComb_and_isRightComb_triple_iff (hy (by omega) (by omega))
        (hy (by omega) le_rfl)).2.mp hR3
    have hle_j : delta (y (j + 1)) (y ℓ) ≤ delta (y (j + 1)) (y (j + 2)) :=
      delta_le_delta_of_interval le_rfl (hy (by omega) (by omega)).le
        (le_of_strictMono_le hy (by omega) le_rfl)
    omega

end Papers.arxiv_2603_06799
