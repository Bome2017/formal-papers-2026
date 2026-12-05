module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Mingyu Liu, "Refinements of
   Alon-Babai-Suzuki-type intersection theorems via non-shadows and binomial support",
   arXiv:2603.10309, https://arxiv.org/abs/2603.10309. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10309.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Binomial-Support Modular and Nonmodular Intersection Bounds

Coefficient-sensitive modular and real binomial-support intersection bounds from Jiangdong Ai and
Mingyu Liu, *Refinements of Alon–Babai–Suzuki-type intersection theorems via non-shadows and
binomial support* (`arXiv:2603.10309`), covering the active support-space bilinear pairing,
modular $\mathrm{bsupp}(L)$ bounds, falling-factorial localization for almost-initial and
consecutive residues, strict non-attainability of $N(n, s, r)$, and real $\mathrm{bsupp}(L)$ bounds.

## Main declarations

* `Papers.«arxiv-2603.10309».levelIncidenceVec`, `Papers.«arxiv-2603.10309».SupportSpace`,
  `Papers.«arxiv-2603.10309».supportIncidenceVec`, `Papers.«arxiv-2603.10309».supportBasisVec`,
  `Papers.«arxiv-2603.10309».supportPairing`,
  `Papers.«arxiv-2603.10309».supportPairing_supportIncidenceVec`,
  `Papers.«arxiv-2603.10309».linearIndependent_supportIncidenceVec_sum_nonShadow`.
* `Papers.«arxiv-2603.10309».card_le_sum_choose_modBinomSupport`,
  `Papers.«arxiv-2603.10309».card_add_sum_nonShadow_le_sum_choose_modBinomSupport`,
  `Papers.«arxiv-2603.10309».card_le_sum_levelShadow_modBinomSupport`,
  `Papers.«arxiv-2603.10309».modBinomSupport_almostInitial_subset`,
  `Papers.«arxiv-2603.10309».card_add_sum_nonShadow_le_sum_choose_of_almostInitial`,
  `Papers.«arxiv-2603.10309».card_le_sum_choose_of_almostInitial`.
* `Papers.«arxiv-2603.10309».modBinomSupport_consecutive`,
  `Papers.«arxiv-2603.10309».card_le_choose_of_consecutive`,
  `Papers.«arxiv-2603.10309».powersetCard_attains_consecutive_bound`,
  `Papers.«arxiv-2603.10309».card_lt_absBound_of_consecutive`,
  `Papers.«arxiv-2603.10309».card_add_sum_nonShadow_le_sum_choose_realBinomSupport`,
  `Papers.«arxiv-2603.10309».card_le_sum_levelShadow_realBinomSupport`,
  `Papers.«arxiv-2603.10309».card_le_sum_choose_realBinomSupport`.

## Source correspondence

From `new.tex` (`arXiv:2603.10309`):
- `\label{thm:coeffbound}` (`new.tex:500-546`) and `\label{thm:coeffbound-nonshadow}`
  (`new.tex:550-577`): `levelIncidenceVec`, `SupportSpace`, `supportIncidenceVec`,
  `supportBasisVec`, `supportPairing`, `supportPairing_supportIncidenceVec`,
  `linearIndependent_supportIncidenceVec_sum_nonShadow`, `card_le_sum_choose_modBinomSupport`,
  `card_add_sum_nonShadow_le_sum_choose_modBinomSupport`,
  `card_le_sum_levelShadow_modBinomSupport`, `card_add_sum_nonShadow_le_sum_choose_iff`.
- `\label{cor:almost-initial}` (`new.tex:582-622`): `descPochhammer_mul_X_sub_C`,
  `exists_descPochhammer_mul_prod_eq_sum_Icc`, `modBinomSupport_almostInitial_subset`,
  `card_add_sum_nonShadow_le_sum_choose_of_almostInitial`, `card_le_sum_choose_of_almostInitial`,
  `card_add_sum_nonShadow_le_sum_choose_of_almostInitial_zmod`,
  `card_le_sum_choose_of_almostInitial_zmod`.
- `\label{cor:consecutive}` (`new.tex:624-648`): `modBinomSupport_consecutive`,
  `card_add_nonShadow_le_choose_of_consecutive`, `card_le_choose_of_consecutive`,
  `powersetCard_attains_consecutive_bound`, `card_lt_absBound_of_consecutive`,
  `exists_consecutive_modular_witness_fin_five`.
- Nonmodular support-sensitive theorem (`new.tex:672-688`):
  `card_add_sum_nonShadow_le_sum_choose_realBinomSupport`,
  `card_le_sum_levelShadow_realBinomSupport`, `card_le_sum_choose_realBinomSupport`,
  `realBinomSupport_range`, `exists_nonmodular_support_witness_fin_five`.
-/

public section

namespace Papers.arxiv_2603_10309

open Finset Polynomial

/-! ### 1. Incidence Vectors, Ambient Support Space, and Symmetric Bilinear Pairing -/

/-- The $j$-incidence vector $u_A^{(j)} \in F^{\binom{X}{j}}$ of $A \subseteq X$. -/
def levelIncidenceVec (F : Type*) [Semiring F] {α : Type*} [DecidableEq α] [Fintype α]
    (j : ℕ) (A : Finset α) : ↥((univ : Finset α).powersetCard j) → F :=
  fun S ↦ if S.1 ⊆ A then 1 else 0

/-- Definitional unfolding of `levelIncidenceVec`. -/
theorem levelIncidenceVec_def (F : Type*) [Semiring F] {α : Type*} [DecidableEq α] [Fintype α]
    (j : ℕ) (A : Finset α) :
    levelIncidenceVec F j A = fun S ↦ if S.1 ⊆ A then 1 else 0 := by rfl

@[simp]
theorem levelIncidenceVec_apply (F : Type*) [Semiring F] {α : Type*} [DecidableEq α] [Fintype α]
    (j : ℕ) (A : Finset α) (S : ↥((univ : Finset α).powersetCard j)) :
    levelIncidenceVec F j A S = if S.1 ⊆ A then 1 else 0 := by rfl

/-- Dot product identity $\langle u_A^{(j)}, u_B^{(j)} \rangle = \binom{|A \cap B|}{j}$ in $F$. -/
theorem sum_levelIncidenceVec_mul (F : Type*) [Semiring F] {α : Type*} [DecidableEq α]
    [Fintype α] (j : ℕ) (A B : Finset α) :
    ∑ S : ↥((univ : Finset α).powersetCard j),
      levelIncidenceVec F j A S * levelIncidenceVec F j B S = ((#(A ∩ B)).choose j : F) := by
  have hterm : ∀ S : ↥((univ : Finset α).powersetCard j),
      levelIncidenceVec F j A S * levelIncidenceVec F j B S =
        if S.1 ⊆ A ∩ B then (1 : F) else 0 := by
    intro S
    rw [levelIncidenceVec_apply, levelIncidenceVec_apply]
    by_cases hA : S.1 ⊆ A <;> by_cases hB : S.1 ⊆ B <;> simp [subset_inter_iff, hA, hB]
  simp_rw [hterm]
  rw [sum_coe_sort ((univ : Finset α).powersetCard j) (fun S ↦ if S ⊆ A ∩ B then (1 : F) else 0),
    sum_boole]
  have hfilt : ((univ : Finset α).powersetCard j).filter (· ⊆ A ∩ B) = (A ∩ B).powersetCard j := by
    ext S
    rw [mem_filter, mem_powersetCard_univ, mem_powersetCard]
    exact and_comm
  rw [hfilt, card_powersetCard]

/-- Direct-sum ambient space $\bigoplus_{j \in S} F^{\binom{X}{j}}$ over a level set $S$. -/
abbrev SupportSpace (F α : Type*) [Fintype α] (S : Finset ℕ) : Type _ :=
  ∀ j : ↥S, ↥((univ : Finset α).powersetCard j.1) → F

/-- Dimension of `SupportSpace F α S` over $F$: $\sum_{j \in S} \binom{|X|}{j}$. -/
theorem finrank_supportSpace (F α : Type*) [Field F] [Fintype α] (S : Finset ℕ) :
    Module.finrank F (SupportSpace F α S) = ∑ j ∈ S, (Fintype.card α).choose j := by
  rw [Module.finrank_pi_fintype]
  have hblock : ∀ j : ↥S,
      Module.finrank F (↥((univ : Finset α).powersetCard j.1) → F) =
        (Fintype.card α).choose j.1 := fun j ↦ by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_powersetCard, card_univ]
  simp_rw [hblock]
  exact sum_coe_sort S fun j ↦ (Fintype.card α).choose j

/-- Bundled incidence vector $w_A = \bigoplus_{j \in S} u_A^{(j)}$ in `SupportSpace F α S`. -/
def supportIncidenceVec (F : Type*) [Semiring F] {α : Type*} [DecidableEq α] [Fintype α]
    (S : Finset ℕ) (A : Finset α) : SupportSpace F α S :=
  fun j ↦ levelIncidenceVec F j.1 A

/-- Definitional unfolding of `supportIncidenceVec`. -/
theorem supportIncidenceVec_def (F : Type*) [Semiring F] {α : Type*} [DecidableEq α] [Fintype α]
    (S : Finset ℕ) (A : Finset α) :
    supportIncidenceVec F S A = fun j : ↥S ↦ levelIncidenceVec F j.1 A := by rfl

@[simp]
theorem supportIncidenceVec_apply (F : Type*) [Semiring F] {α : Type*} [DecidableEq α]
    [Fintype α] (S : Finset ℕ) (A : Finset α) (j : ↥S)
    (T : ↥((univ : Finset α).powersetCard j.1)) :
    supportIncidenceVec F S A j T = if T.1 ⊆ A then 1 else 0 := by rfl

/-- Coordinate basis vector $e_T^{(j)}$ in `SupportSpace F α S` at level $j \in S$ and set $T$. -/
def supportBasisVec (F : Type*) [Semiring F] {α : Type*} [DecidableEq α] [Fintype α]
    (S : Finset ℕ) (j : ↥S) (T : Finset α) : SupportSpace F α S :=
  fun i U ↦ if i = j ∧ U.1 = T then 1 else 0

/-- Definitional unfolding of `supportBasisVec`. -/
theorem supportBasisVec_def (F : Type*) [Semiring F] {α : Type*} [DecidableEq α] [Fintype α]
    (S : Finset ℕ) (j : ↥S) (T : Finset α) :
    supportBasisVec F S j T = fun i U ↦ if i = j ∧ U.1 = T then 1 else 0 := by rfl

@[simp]
theorem supportBasisVec_apply (F : Type*) [Semiring F] {α : Type*} [DecidableEq α] [Fintype α]
    (S : Finset ℕ) (j i : ↥S) (T : Finset α) (U : ↥((univ : Finset α).powersetCard i.1)) :
    supportBasisVec F S j T i U = if i = j ∧ U.1 = T then 1 else 0 := by rfl

/-- Symmetric bilinear pairing $B(x, y) = \sum_{j \in \mathrm{bsupp}(L)} c_j(L)
\langle x^{(j)}, y^{(j)} \rangle$ on the active support space. -/
noncomputable def supportPairing {F : Type*} [Field F] {α : Type*} [Fintype α]
    (L : Finset F) (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0)
    (x y : SupportSpace F α (fieldBinomSupport L hs)) : F :=
  ∑ j : ↥(fieldBinomSupport L hs),
    fieldBinomCoeff L hs j.1 * ∑ S : ↥((univ : Finset α).powersetCard j.1), x j S * y j S

/-- Definitional unfolding of `supportPairing`. -/
theorem supportPairing_def {F : Type*} [Field F] {α : Type*} [Fintype α]
    (L : Finset F) (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0)
    (x y : SupportSpace F α (fieldBinomSupport L hs)) :
    supportPairing L hs x y =
      ∑ j : ↥(fieldBinomSupport L hs),
        fieldBinomCoeff L hs j.1 * ∑ S : ↥((univ : Finset α).powersetCard j.1), x j S * y j S := by
  rfl

/-- Symmetry of the support-space bilinear pairing: $B(x, y) = B(y, x)$. -/
theorem supportPairing_comm {F : Type*} [Field F] {α : Type*} [Fintype α]
    (L : Finset F) (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0)
    (x y : SupportSpace F α (fieldBinomSupport L hs)) :
    supportPairing L hs x y = supportPairing L hs y x := by
  unfold supportPairing
  exact sum_congr rfl fun j _ ↦ congr_arg _ (sum_congr rfl fun S _ ↦ mul_comm (x j S) (y j S))

@[simp]
theorem supportPairing_zero_left {F : Type*} [Field F] {α : Type*} [Fintype α]
    (L : Finset F) (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0)
    (y : SupportSpace F α (fieldBinomSupport L hs)) :
    supportPairing L hs 0 y = 0 := by simp [supportPairing]

/-- Left additivity of `supportPairing`. -/
theorem supportPairing_add_left {F : Type*} [Field F] {α : Type*} [Fintype α]
    (L : Finset F) (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0)
    (x₁ x₂ y : SupportSpace F α (fieldBinomSupport L hs)) :
    supportPairing L hs (x₁ + x₂) y = supportPairing L hs x₁ y + supportPairing L hs x₂ y := by
  simp only [supportPairing, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

/-- Left scalar linearity of `supportPairing`. -/
theorem supportPairing_smul_left {F : Type*} [Field F] {α : Type*} [Fintype α]
    (L : Finset F) (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) (c : F)
    (x y : SupportSpace F α (fieldBinomSupport L hs)) :
    supportPairing L hs (c • x) y = c * supportPairing L hs x y := by
  simp only [supportPairing, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun S _ ↦ by ring

private lemma supportPairing_sum_left {F : Type*} [Field F] {α : Type*} [Fintype α]
    {ι : Type*} (L : Finset F) (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) (I : Finset ι)
    (f : ι → SupportSpace F α (fieldBinomSupport L hs))
    (y : SupportSpace F α (fieldBinomSupport L hs)) :
    supportPairing L hs (∑ i ∈ I, f i) y = ∑ i ∈ I, supportPairing L hs (f i) y := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => rw [sum_insert hi, supportPairing_add_left, ih, sum_insert hi]

/-- Fundamental evaluation identity $B(w_A, w_B) = P_L(|A \cap B|)$ on bundled incidence vectors. -/
theorem supportPairing_supportIncidenceVec {F : Type*} [Field F] {α : Type*} [DecidableEq α]
    [Fintype α] (L : Finset F) (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) (A B : Finset α) :
    supportPairing L hs (supportIncidenceVec F (fieldBinomSupport L hs) A)
      (supportIncidenceVec F (fieldBinomSupport L hs) B) =
        (annihilatorPoly L).eval (#(A ∩ B) : F) := by
  unfold supportPairing supportIncidenceVec
  simp_rw [sum_levelIncidenceVec_mul]
  rw [sum_coe_sort (fieldBinomSupport L hs)
    (fun j ↦ fieldBinomCoeff L hs j * ((#(A ∩ B)).choose j : F)),
    eval_natCast_annihilatorPoly_eq_sum_fieldBinomSupport L hs #(A ∩ B)]

/-- Linear independence of $\{w_A : A \in \mathcal{F}\}$ from pairwise $B$-orthogonality. -/
theorem linearIndependent_supportIncidenceVec {F : Type*} [Field F] {α : Type*} [DecidableEq α]
    [Fintype α] {L : Finset F} (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) {𝓕 : Finset (Finset α)}
    (hdiag : ∀ A ∈ 𝓕, (#A : F) ∉ L) (hoff : ∀ E ∈ 𝓕, ∀ A ∈ 𝓕, E ≠ A → (#(E ∩ A) : F) ∈ L) :
    LinearIndependent F (fun A : ↥𝓕 ↦ supportIncidenceVec F (fieldBinomSupport L hs) A.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc B
  have hpair : supportPairing L hs
      (∑ A : ↥𝓕, c A • supportIncidenceVec F (fieldBinomSupport L hs) A.1)
      (supportIncidenceVec F (fieldBinomSupport L hs) B.1) = 0 := by
    rw [hc, supportPairing_zero_left]
  rw [supportPairing_sum_left, Finset.sum_eq_single B] at hpair
  · rw [supportPairing_smul_left, supportPairing_supportIncidenceVec, inter_self] at hpair
    have hne : (annihilatorPoly L).eval (#B.1 : F) ≠ 0 :=
      mt (eval_annihilatorPoly_eq_zero_iff L (#B.1 : F)).mp (hdiag B.1 B.2)
    exact (mul_eq_zero.mp hpair).resolve_right hne
  · intro A _ hAB
    have hzero : (annihilatorPoly L).eval (#(A.1 ∩ B.1) : F) = 0 :=
      (eval_annihilatorPoly_eq_zero_iff L _).mpr (hoff A.1 A.2 B.1 B.2 fun h ↦ hAB (Subtype.ext h))
    rw [supportPairing_smul_left, supportPairing_supportIncidenceVec, hzero, mul_zero]
  · exact fun hmem ↦ absurd (mem_univ B) hmem

/-- Joint linear independence of $\{w_A : A \in \mathcal{F}\}$ and
$\{e_T^{(j)} : j \in \mathrm{bsupp}(L),\, T \in \mathcal{N}_j(\mathcal{F})\}$. -/
theorem linearIndependent_supportIncidenceVec_sum_nonShadow {F : Type*} [Field F] {α : Type*}
    [DecidableEq α] [Fintype α] {L : Finset F} (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0)
    {𝓕 : Finset (Finset α)} (hdiag : ∀ A ∈ 𝓕, (#A : F) ∉ L)
    (hoff : ∀ E ∈ 𝓕, ∀ A ∈ 𝓕, E ≠ A → (#(E ∩ A) : F) ∈ L) :
    LinearIndependent F
      (Sum.elim
        (fun A : ↥𝓕 ↦ supportIncidenceVec F (fieldBinomSupport L hs) A.1)
        (fun p : (Σ j : ↥(fieldBinomSupport L hs), ↥(nonShadow j.1 𝓕)) ↦
          supportBasisVec F (fieldBinomSupport L hs) p.1 p.2.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hc
  have hb : ∀ p : (Σ j : ↥(fieldBinomSupport L hs), ↥(nonShadow j.1 𝓕)), c (Sum.inr p) = 0 := by
    intro p
    let Up : ↥((univ : Finset α).powersetCard p.1.1) :=
      ⟨p.2.1, nonShadow_subset_powersetCard p.1.1 𝓕 p.2.2⟩
    have heval := congr_fun (congr_fun hc p.1) Up
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hleft : (∑ A : ↥𝓕, c (Sum.inl A) *
        supportIncidenceVec F (fieldBinomSupport L hs) A.1 p.1 Up) = 0 :=
      sum_eq_zero fun A _ ↦ by simp [Up, (mem_nonShadow_iff.mp p.2.2).2 A.1 A.2]
    rw [hleft, zero_add, Finset.sum_eq_single p] at heval
    · simpa [Up] using heval
    · intro q _ hqp
      have hcond : ¬ (p.1 = q.1 ∧ p.2.1 = q.2.1) := by
        rintro ⟨h1, h2⟩
        rcases p with ⟨pj, pT, ph⟩
        rcases q with ⟨qj, qT, qh⟩
        dsimp only at h1 h2
        subst h1; subst h2
        exact hqp rfl
      simp [Up, hcond]
    · exact fun hmem ↦ absurd (mem_univ p) hmem
  have hright : (∑ q : (Σ j : ↥(fieldBinomSupport L hs), ↥(nonShadow j.1 𝓕)),
      c (Sum.inr q) • supportBasisVec F (fieldBinomSupport L hs) q.1 q.2.1) = 0 :=
    sum_eq_zero fun q _ ↦ by rw [hb q, zero_smul]
  rw [hright, add_zero] at hc
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_supportIncidenceVec hs hdiag hoff)
  rintro (A | p)
  · exact hli (fun A ↦ c (Sum.inl A)) hc A
  · exact hb p

/-- Equivalence between the non-shadow refinement and level-shadow bound on any level set $S$. -/
theorem card_add_sum_nonShadow_le_sum_choose_iff {α : Type*} [DecidableEq α] [Fintype α]
    (S : Finset ℕ) (𝓕 : Finset (Finset α)) :
    #𝓕 + ∑ j ∈ S, #(nonShadow j 𝓕) ≤ ∑ j ∈ S, (Fintype.card α).choose j ↔
      #𝓕 ≤ ∑ j ∈ S, #(levelShadow j 𝓕) := by
  have hpart : (∑ j ∈ S, #(nonShadow j 𝓕)) + ∑ j ∈ S, #(levelShadow j 𝓕) =
      ∑ j ∈ S, (Fintype.card α).choose j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ card_nonShadow_add_card_levelShadow j 𝓕
  omega

/-- Field-polymorphic non-shadow binomial-support bound. -/
theorem card_add_sum_nonShadow_le_sum_choose_fieldBinomSupport {F : Type*} [Field F]
    {α : Type*} [DecidableEq α] [Fintype α] {L : Finset F}
    (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) {𝓕 : Finset (Finset α)}
    (hdiag : ∀ A ∈ 𝓕, (#A : F) ∉ L) (hoff : ∀ E ∈ 𝓕, ∀ A ∈ 𝓕, E ≠ A → (#(E ∩ A) : F) ∈ L) :
    #𝓕 + ∑ j ∈ fieldBinomSupport L hs, #(nonShadow j 𝓕) ≤
      ∑ j ∈ fieldBinomSupport L hs, (Fintype.card α).choose j := by
  have hcard := (linearIndependent_supportIncidenceVec_sum_nonShadow hs hdiag
    hoff).fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma,
    finrank_supportSpace F α (fieldBinomSupport L hs)] at hcard
  simp_rw [Fintype.card_coe] at hcard
  rwa [sum_coe_sort (fieldBinomSupport L hs) (fun j ↦ #(nonShadow j 𝓕))] at hcard

/-- Field-polymorphic level-shadow binomial-support bound. -/
theorem card_le_sum_levelShadow_fieldBinomSupport {F : Type*} [Field F]
    {α : Type*} [DecidableEq α] [Fintype α] {L : Finset F}
    (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) {𝓕 : Finset (Finset α)}
    (hdiag : ∀ A ∈ 𝓕, (#A : F) ∉ L) (hoff : ∀ E ∈ 𝓕, ∀ A ∈ 𝓕, E ≠ A → (#(E ∩ A) : F) ∈ L) :
    #𝓕 ≤ ∑ j ∈ fieldBinomSupport L hs, #(levelShadow j 𝓕) :=
  (card_add_sum_nonShadow_le_sum_choose_iff _ _).mp
    (card_add_sum_nonShadow_le_sum_choose_fieldBinomSupport hs hdiag hoff)

/-- Field-polymorphic binomial-support bound. -/
theorem card_le_sum_choose_fieldBinomSupport {F : Type*} [Field F]
    {α : Type*} [DecidableEq α] [Fintype α] {L : Finset F}
    (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) {𝓕 : Finset (Finset α)}
    (hdiag : ∀ A ∈ 𝓕, (#A : F) ∉ L) (hoff : ∀ E ∈ 𝓕, ∀ A ∈ 𝓕, E ≠ A → (#(E ∩ A) : F) ∈ L) :
    #𝓕 ≤ ∑ j ∈ fieldBinomSupport L hs, (Fintype.card α).choose j :=
  Nat.le_of_add_right_le (card_add_sum_nonShadow_le_sum_choose_fieldBinomSupport hs hdiag hoff)

/-! ### 2. Support-Sensitive Modular Bounds -/

/-- Support-sensitive modular non-shadow bound over $\mathbb{F}_p$. -/
theorem card_add_sum_nonShadow_le_sum_choose_modBinomSupport {α : Type*} [DecidableEq α]
    [Fintype α] {p : ℕ} [Fact p.Prime] {L K : Finset (ZMod p)} {𝓕 : Finset (Finset α)}
    (hLp : #L ≤ p - 1) (hKL : K ⊆ univ \ L) (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ K)
    (h𝓕L : Set.IsModIntersectingOf p (L : Set (ZMod p)) (𝓕 : Set (Finset α))) :
    #𝓕 + ∑ j ∈ modBinomSupport L, #(nonShadow j 𝓕) ≤
      ∑ j ∈ modBinomSupport L, (Fintype.card α).choose j := by
  have hp : p.Prime := Fact.out
  have hLlt : #L < p := Nat.lt_of_le_of_lt hLp (Nat.sub_lt hp.pos Nat.one_pos)
  rw [modBinomSupport_eq_fieldBinomSupport hLlt]
  refine card_add_sum_nonShadow_le_sum_choose_fieldBinomSupport
    (forall_factorial_zmod_ne_zero_of_lt hp hLlt)
    (fun A hA ↦ (mem_sdiff.mp (hKL (h𝓕K A hA))).2)
    (fun E hE A hA hne ↦ Set.isModIntersectingOf_iff.mp h𝓕L hE hA hne)

/-- Equivalent level-shadow form of the support-sensitive modular bound. -/
theorem card_le_sum_levelShadow_modBinomSupport {α : Type*} [DecidableEq α] [Fintype α]
    {p : ℕ} [Fact p.Prime] {L K : Finset (ZMod p)} {𝓕 : Finset (Finset α)}
    (hLp : #L ≤ p - 1) (hKL : K ⊆ univ \ L) (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ K)
    (h𝓕L : Set.IsModIntersectingOf p (L : Set (ZMod p)) (𝓕 : Set (Finset α))) :
    #𝓕 ≤ ∑ j ∈ modBinomSupport L, #(levelShadow j 𝓕) :=
  (card_add_sum_nonShadow_le_sum_choose_iff _ _).mp
    (card_add_sum_nonShadow_le_sum_choose_modBinomSupport hLp hKL h𝓕K h𝓕L)

/-- Support-sensitive modular cardinality bound over $\mathbb{F}_p$. -/
theorem card_le_sum_choose_modBinomSupport {α : Type*} [DecidableEq α] [Fintype α]
    {p : ℕ} [Fact p.Prime] {L K : Finset (ZMod p)} {𝓕 : Finset (Finset α)}
    (hLp : #L ≤ p - 1) (hKL : K ⊆ univ \ L) (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ K)
    (h𝓕L : Set.IsModIntersectingOf p (L : Set (ZMod p)) (𝓕 : Set (Finset α))) :
    #𝓕 ≤ ∑ j ∈ modBinomSupport L, (Fintype.card α).choose j :=
  Nat.le_of_add_right_le (card_add_sum_nonShadow_le_sum_choose_modBinomSupport hLp hKL h𝓕K h𝓕L)

/-! ### 3. Falling-Factorial Support Localization and Almost-Initial Residue Sets -/

/-- Falling-factorial recurrence $(X)_k (X - r) = (X)_{k + 1} + (k - r) (X)_k$ in $R[X]$. -/
theorem descPochhammer_mul_X_sub_C {R : Type*} [CommRing R] (k : ℕ) (r : R) :
    descPochhammer R k * (X - C r) =
      descPochhammer R (k + 1) + C ((k : R) - r) * descPochhammer R k := by
  rw [descPochhammer_succ_right, map_sub, map_natCast]
  ring

private lemma exists_descPochhammer_mul_prod_eq_sum_range {R₀ : Type*} [CommRing R₀] (d : ℕ)
    (R : Finset R₀) :
    ∃ c : ℕ → R₀, descPochhammer R₀ d * (∏ r ∈ R, (X - C r)) =
      ∑ i ∈ range (#R + 1), c i • descPochhammer R₀ (d + i) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, by simp⟩
  | insert r R hr ih =>
    rcases ih with ⟨c, hc⟩
    rw [prod_insert hr, card_insert_of_notMem hr]
    have hmul : descPochhammer R₀ d * ((X - C r) * ∏ x ∈ R, (X - C x)) =
        (descPochhammer R₀ d * ∏ x ∈ R, (X - C x)) * (X - C r) := by ring
    rw [hmul, hc, sum_mul]
    have hstep : ∀ i : ℕ, (c i • descPochhammer R₀ (d + i)) * (X - C r) =
        c i • descPochhammer R₀ (d + (i + 1)) +
          (c i * ((↑(d + i) : R₀) - r)) • descPochhammer R₀ (d + i) := fun i ↦ by
      rw [smul_mul_assoc, descPochhammer_mul_X_sub_C, Nat.add_assoc, smul_add, ← smul_eq_C_mul,
        smul_smul]
    simp_rw [hstep]
    rw [sum_add_distrib]
    let c₁ : ℕ → R₀ := fun j ↦ if j = 0 then 0 else c (j - 1)
    let c₂ : ℕ → R₀ := fun j ↦ if j ≤ #R then c j * ((↑(d + j) : R₀) - r) else 0
    have hs₁ : ∑ j ∈ range (#R + 1 + 1), c₁ j • descPochhammer R₀ (d + j) =
        ∑ i ∈ range (#R + 1), c i • descPochhammer R₀ (d + (i + 1)) := by
      rw [sum_range_succ']
      simp [c₁]
    have hs₂ : ∑ j ∈ range (#R + 1 + 1), c₂ j • descPochhammer R₀ (d + j) =
        ∑ i ∈ range (#R + 1), (c i * ((↑(d + i) : R₀) - r)) • descPochhammer R₀ (d + i) := by
      rw [sum_range_succ]
      have hbody : ∀ i ∈ range (#R + 1), c₂ i • descPochhammer R₀ (d + i) =
          (c i * ((↑(d + i) : R₀) - r)) • descPochhammer R₀ (d + i) := fun i hi ↦ by
        simp [c₂, Nat.lt_succ_iff.mp (mem_range.mp hi)]
      rw [sum_congr rfl hbody]
      simp [c₂]
    refine ⟨fun j ↦ c₁ j + c₂ j, ?_⟩
    rw [← hs₁, ← hs₂, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ (add_smul _ _ _).symm

/-- Multiplying $(X)_d$ by $\prod_{r \in R} (X - r)$ lies in the $R_0$-span of $(X)_j$ for
$d \le j \le d + |R|$. -/
theorem exists_descPochhammer_mul_prod_eq_sum_Icc {R₀ : Type*} [CommRing R₀] (d : ℕ)
    (R : Finset R₀) :
    ∃ c : ℕ → R₀, descPochhammer R₀ d * (∏ r ∈ R, (X - C r)) =
      ∑ j ∈ Icc d (d + #R), c j • descPochhammer R₀ j := by
  rcases exists_descPochhammer_mul_prod_eq_sum_range d R with ⟨c, hc⟩
  refine ⟨fun j ↦ c (j - d), hc.trans ?_⟩
  refine sum_bij (fun i _ ↦ d + i)
    (fun i hi ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩)
    (fun i₁ _ i₂ _ heq ↦ by omega)
    (fun j hj ↦ ⟨j - d, mem_range.mpr (by have := mem_Icc.mp hj; omega),
      by have := (mem_Icc.mp hj).1; omega⟩)
    (fun i _ ↦ by simp)

private lemma injOn_natCast_zmod_of_le {p k : ℕ} (hkp : k ≤ p) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) (range k : Set ℕ) := by
  intro a ha b hb hab
  have ha_lt : a < p := lt_of_lt_of_le (mem_range.mp ha) hkp
  have hb_lt : b < p := lt_of_lt_of_le (mem_range.mp hb) hkp
  have : NeZero p := ⟨by omega⟩
  have hval := congr_arg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval

private lemma annihilatorPoly_image_range {R : Type*} [CommRing R] [DecidableEq R] {k : ℕ}
    (hinj : Set.InjOn (Nat.cast : ℕ → R) (range k : Set ℕ)) :
    annihilatorPoly ((range k).image (Nat.cast : ℕ → R)) = descPochhammer R k := by
  rw [annihilatorPoly_def, prod_image hinj, descPochhammer_eq_prod_range]

/-- Localization of $\mathrm{bsupp}(L)$ to $\{s - m, \dots, s\}$ for almost-initial
$L = \{0, \dots, s - m - 1\} \cup R \subseteq \mathbb{F}_p$. -/
theorem modBinomSupport_almostInitial_subset {p s m : ℕ} [Fact p.Prime]
    (hsp : s ≤ p - 1) (hms : m ≤ s) {R : Finset (ZMod p)} (hRm : #R = m)
    (hRdisj : Disjoint ((range (s - m)).image (Nat.cast : ℕ → ZMod p)) R) :
    #((range (s - m)).image (Nat.cast : ℕ → ZMod p) ∪ R) = s ∧
      modBinomSupport ((range (s - m)).image (Nat.cast : ℕ → ZMod p) ∪ R) ⊆
        Icc (s - m) s := by
  have hp : p.Prime := Fact.out
  have hs_lt : s < p := Nat.lt_of_le_of_lt hsp (Nat.sub_lt hp.pos Nat.one_pos)
  have hsm_le : s - m ≤ p := by omega
  let L : Finset (ZMod p) := (range (s - m)).image (Nat.cast : ℕ → ZMod p) ∪ R
  have hcard_L : #L = s := by
    rw [card_union_of_disjoint hRdisj, card_image_of_injOn (injOn_natCast_zmod_of_le hsm_le),
      card_range, hRm, Nat.sub_add_cancel hms]
  refine ⟨hcard_L, ?_⟩
  have hL_lt : #L < p := hcard_L ▸ hs_lt
  rcases exists_descPochhammer_mul_prod_eq_sum_Icc (s - m) R with ⟨c, hc⟩
  have htop : s - m + #R = s := by omega
  rw [htop] at hc
  have hpoly : annihilatorPoly L = ∑ j ∈ Icc (s - m) s, c j • descPochhammer (ZMod p) j := by
    rw [annihilatorPoly_def, prod_union hRdisj, ← annihilatorPoly_def,
      annihilatorPoly_image_range (injOn_natCast_zmod_of_le hsm_le), hc]
  have hexp : annihilatorPoly L = ∑ j ∈ range (#L + 1),
      (if s - m ≤ j then c j * (j.factorial : ZMod p) else 0) • binomPoly (ZMod p) j := by
    rw [hpoly, hcard_L]
    have hsub : Icc (s - m) s ⊆ range (s + 1) := fun j hj ↦
      mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
    symm
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun j hj ↦ ?_
      rcases mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
      have hj_fac := factorial_natCast_zmod_ne_zero hp (lt_of_le_of_lt hj_hi hs_lt)
      simp only [hj_lo, ↓reduceIte, mul_smul, factorial_smul_binomPoly hj_fac]
    · intro j hj hnot
      have hj_lo : ¬ s - m ≤ j := fun hle ↦
        hnot (mem_Icc.mpr ⟨hle, Nat.lt_succ_iff.mp (mem_range.mp hj)⟩)
      simp [hj_lo]
  have huniq := modBinomCoeff_unique hL_lt hexp
  intro j hj
  rcases mem_modBinomSupport_iff.mp hj with ⟨hj_le, hj_ne⟩
  rw [← huniq j hj_le] at hj_ne
  exact mem_Icc.mpr ⟨by by_contra hlt; simp [hlt] at hj_ne, hcard_L ▸ hj_le⟩

private lemma sum_Icc_choose_eq_sum_range_sub (n : ℕ) {s m : ℕ} (hms : m ≤ s) :
    ∑ j ∈ Icc (s - m) s, n.choose j = ∑ i ∈ range (m + 1), n.choose (s - i) := by
  refine sum_bij (fun j _ ↦ s - j)
    (fun j hj ↦ by rw [mem_Icc] at hj; rw [mem_range]; omega)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
    (fun i hi ↦ by rw [mem_range] at hi; exact ⟨s - i, mem_Icc.mpr (by omega), by omega⟩)
    (fun j hj ↦ by rw [mem_Icc] at hj; congr 1; omega)

/-- Almost-initial modular non-shadow bound for $R \subseteq \mathbb{F}_p$. -/
theorem card_add_sum_nonShadow_le_sum_choose_of_almostInitial_zmod {α : Type*} [DecidableEq α]
    [Fintype α] {p s m : ℕ} [Fact p.Prime] (hsp : s ≤ p - 1) (hms : m ≤ s)
    {R K : Finset (ZMod p)} (hRm : #R = m)
    (hRdisj : Disjoint ((range (s - m)).image (Nat.cast : ℕ → ZMod p)) R)
    (hKL : K ⊆ univ \ ((range (s - m)).image (Nat.cast : ℕ → ZMod p) ∪ R))
    {𝓕 : Finset (Finset α)} (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ K)
    (h𝓕L : Set.IsModIntersectingOf p
      (((range (s - m)).image (Nat.cast : ℕ → ZMod p) ∪ R : Finset (ZMod p)) : Set (ZMod p))
      (𝓕 : Set (Finset α))) :
    #𝓕 + ∑ j ∈ modBinomSupport ((range (s - m)).image (Nat.cast : ℕ → ZMod p) ∪ R),
        #(nonShadow j 𝓕) ≤
      ∑ i ∈ range (m + 1), (Fintype.card α).choose (s - i) := by
  rcases modBinomSupport_almostInitial_subset hsp hms hRm hRdisj with ⟨hcard_L, hsupp⟩
  have hLp : #((range (s - m)).image (Nat.cast : ℕ → ZMod p) ∪ R) ≤ p - 1 := by omega
  have hmain := card_add_sum_nonShadow_le_sum_choose_modBinomSupport hLp hKL h𝓕K h𝓕L
  rw [← sum_Icc_choose_eq_sum_range_sub (Fintype.card α) hms]
  exact le_trans hmain (sum_le_sum_of_subset hsupp)

/-- Almost-initial modular cardinality bound for $R \subseteq \mathbb{F}_p$. -/
theorem card_le_sum_choose_of_almostInitial_zmod {α : Type*} [DecidableEq α] [Fintype α]
    {p s m : ℕ} [Fact p.Prime] (hsp : s ≤ p - 1) (hms : m ≤ s)
    {R K : Finset (ZMod p)} (hRm : #R = m)
    (hRdisj : Disjoint ((range (s - m)).image (Nat.cast : ℕ → ZMod p)) R)
    (hKL : K ⊆ univ \ ((range (s - m)).image (Nat.cast : ℕ → ZMod p) ∪ R))
    {𝓕 : Finset (Finset α)} (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ K)
    (h𝓕L : Set.IsModIntersectingOf p
      (((range (s - m)).image (Nat.cast : ℕ → ZMod p) ∪ R : Finset (ZMod p)) : Set (ZMod p))
      (𝓕 : Set (Finset α))) :
    #𝓕 ≤ ∑ i ∈ range (m + 1), (Fintype.card α).choose (s - i) :=
  Nat.le_of_add_right_le
    (card_add_sum_nonShadow_le_sum_choose_of_almostInitial_zmod hsp hms hRm hRdisj hKL h𝓕K h𝓕L)

/-- Almost-initial modular non-shadow bound for $R \subseteq \{0, \dots, p - 1\}$ disjoint from
$\{0, \dots, s - m - 1\}$ with $L = (\{0, \dots, s - m - 1\} \cup R) \bmod p$. -/
theorem card_add_sum_nonShadow_le_sum_choose_of_almostInitial {α : Type*} [DecidableEq α]
    [Fintype α] {p s m : ℕ} [Fact p.Prime] (hsp : s ≤ p - 1) (hms : m ≤ s)
    {R : Finset ℕ} (hRp : R ⊆ range p) (hRm : #R = m) (hRdisj : Disjoint (range (s - m)) R)
    {K : Finset (ZMod p)}
    (hKL : K ⊆ univ \ ((range (s - m) ∪ R).image (Nat.cast : ℕ → ZMod p)))
    {𝓕 : Finset (Finset α)} (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ K)
    (h𝓕L : Set.IsModIntersectingOf p
      (((range (s - m) ∪ R).image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p))
      (𝓕 : Set (Finset α))) :
    #𝓕 + ∑ j ∈ modBinomSupport ((range (s - m) ∪ R).image (Nat.cast : ℕ → ZMod p)),
        #(nonShadow j 𝓕) ≤
      ∑ i ∈ range (m + 1), (Fintype.card α).choose (s - i) := by
  have hp : p.Prime := Fact.out
  have hinj := injOn_natCast_zmod_of_le (le_rfl : p ≤ p)
  have hIp : range (s - m) ⊆ range p := fun a ha ↦ by
    rw [mem_range] at ha ⊢; have := hp.pos; omega
  have hRm' : #(R.image (Nat.cast : ℕ → ZMod p)) = m := by
    rw [card_image_of_injOn (hinj.mono hRp), hRm]
  have hdisj' : Disjoint ((range (s - m)).image (Nat.cast : ℕ → ZMod p))
      (R.image (Nat.cast : ℕ → ZMod p)) := by
    rw [disjoint_left]
    intro x hxI hxR
    rcases mem_image.mp hxI with ⟨a, ha, rfl⟩
    rcases mem_image.mp hxR with ⟨b, hb, hab⟩
    exact disjoint_left.mp hRdisj ha (hinj (hIp ha) (hRp hb) hab.symm ▸ hb)
  rw [image_union] at hKL h𝓕L ⊢
  exact card_add_sum_nonShadow_le_sum_choose_of_almostInitial_zmod
    hsp hms hRm' hdisj' hKL h𝓕K h𝓕L

/-- Almost-initial modular cardinality bound for $R \subseteq \{0, \dots, p - 1\}$ disjoint from
$\{0, \dots, s - m - 1\}$ with $L = (\{0, \dots, s - m - 1\} \cup R) \bmod p$. -/
theorem card_le_sum_choose_of_almostInitial {α : Type*} [DecidableEq α] [Fintype α]
    {p s m : ℕ} [Fact p.Prime] (hsp : s ≤ p - 1) (hms : m ≤ s)
    {R : Finset ℕ} (hRp : R ⊆ range p) (hRm : #R = m) (hRdisj : Disjoint (range (s - m)) R)
    {K : Finset (ZMod p)}
    (hKL : K ⊆ univ \ ((range (s - m) ∪ R).image (Nat.cast : ℕ → ZMod p)))
    {𝓕 : Finset (Finset α)} (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ K)
    (h𝓕L : Set.IsModIntersectingOf p
      (((range (s - m) ∪ R).image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p))
      (𝓕 : Set (Finset α))) :
    #𝓕 ≤ ∑ i ∈ range (m + 1), (Fintype.card α).choose (s - i) :=
  Nat.le_of_add_right_le
    (card_add_sum_nonShadow_le_sum_choose_of_almostInitial hsp hms hRp hRm hRdisj hKL h𝓕K h𝓕L)

/-! ### 4. Consecutive Residues and Strict Non-Attainability of $N(n, s, r)$ -/

private lemma fieldBinomSupport_image_range {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    (hinj : Set.InjOn (Nat.cast : ℕ → F) (range s : Set ℕ))
    (hs : ∀ j ≤ #((range s).image (Nat.cast : ℕ → F)), (j.factorial : F) ≠ 0) :
    fieldBinomSupport ((range s).image (Nat.cast : ℕ → F)) hs = {s} := by
  let L : Finset F := (range s).image (Nat.cast : ℕ → F)
  have hcard : #L = s := by rw [card_image_of_injOn hinj, card_range]
  have hs_fac : (s.factorial : F) ≠ 0 := hs s (hcard.symm ▸ le_rfl)
  have hexp : annihilatorPoly L =
      ∑ j ∈ range (#L + 1), (if j = s then (s.factorial : F) else 0) • binomPoly F j := by
    rw [annihilatorPoly_image_range hinj, ← factorial_smul_binomPoly hs_fac, hcard]
    symm
    rw [sum_eq_single s]
    · simp
    · intro j _ hjs; simp [hjs]
    · exact fun hmem ↦ absurd (mem_range.mpr (Nat.lt_succ_self s)) hmem
  have huniq := fieldBinomCoeff_unique hs hexp
  ext j
  rw [mem_fieldBinomSupport_iff, mem_singleton]
  constructor
  · rintro ⟨hj_le, hj_ne⟩
    rw [← huniq j hj_le] at hj_ne
    by_contra hjs; simp [hjs] at hj_ne
  · intro hjs
    rw [hjs]
    refine ⟨hcard.symm ▸ le_rfl, ?_⟩
    rw [← huniq s (hcard.symm ▸ le_rfl)]
    simpa using hs_fac

/-- For prime $p$ and $s \le p - 1$, $L = \{0, 1, \dots, s - 1\} \subseteq \mathbb{F}_p$ satisfies
$\mathrm{bsupp}(L) = \{s\}$. -/
theorem modBinomSupport_consecutive {p s : ℕ} [Fact p.Prime] (hsp : s ≤ p - 1) :
    modBinomSupport ((range s).image (Nat.cast : ℕ → ZMod p)) = {s} := by
  have hp : p.Prime := Fact.out
  have hs_lt : s < p := Nat.lt_of_le_of_lt hsp (Nat.sub_lt hp.pos Nat.one_pos)
  have hinj := injOn_natCast_zmod_of_le (le_of_lt hs_lt)
  have hL_lt : #((range s).image (Nat.cast : ℕ → ZMod p)) < p := by
    rwa [card_image_of_injOn hinj, card_range]
  rw [modBinomSupport_eq_fieldBinomSupport hL_lt]
  exact fieldBinomSupport_image_range hinj _

/-- Consecutive-residue modular non-shadow bound $|\mathcal{F}| + |\mathcal{N}_s(\mathcal{F})| \le
\binom{|X|}{s}$. -/
theorem card_add_nonShadow_le_choose_of_consecutive {α : Type*} [DecidableEq α] [Fintype α]
    {p s : ℕ} [Fact p.Prime] (hsp : s ≤ p - 1) {K : Finset (ZMod p)}
    (hKL : K ⊆ univ \ (range s).image (Nat.cast : ℕ → ZMod p))
    {𝓕 : Finset (Finset α)} (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ K)
    (h𝓕L : Set.IsModIntersectingOf p
      (((range s).image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p))
      (𝓕 : Set (Finset α))) :
    #𝓕 + #(nonShadow s 𝓕) ≤ (Fintype.card α).choose s := by
  have hp : p.Prime := Fact.out
  have hs_lt : s < p := Nat.lt_of_le_of_lt hsp (Nat.sub_lt hp.pos Nat.one_pos)
  have hcard_L : #((range s).image (Nat.cast : ℕ → ZMod p)) ≤ p - 1 := by
    rwa [card_image_of_injOn (injOn_natCast_zmod_of_le (le_of_lt hs_lt)), card_range]
  have h := card_add_sum_nonShadow_le_sum_choose_modBinomSupport hcard_L hKL h𝓕K h𝓕L
  rwa [modBinomSupport_consecutive hsp, sum_singleton, sum_singleton] at h

/-- Consecutive-residue modular cardinality bound $|\mathcal{F}| \le \binom{|X|}{s}$. -/
theorem card_le_choose_of_consecutive {α : Type*} [DecidableEq α] [Fintype α]
    {p s : ℕ} [Fact p.Prime] (hsp : s ≤ p - 1) {K : Finset (ZMod p)}
    (hKL : K ⊆ univ \ (range s).image (Nat.cast : ℕ → ZMod p))
    {𝓕 : Finset (Finset α)} (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ K)
    (h𝓕L : Set.IsModIntersectingOf p
      (((range s).image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p))
      (𝓕 : Set (Finset α))) :
    #𝓕 ≤ (Fintype.card α).choose s :=
  Nat.le_of_add_right_le (card_add_nonShadow_le_choose_of_consecutive hsp hKL h𝓕K h𝓕L)

/-- Attainment of the consecutive-residue bound by the full uniform layer $\binom{X}{s}$ whenever
$(s : \mathrm{ZMod}\ p) \in K$. -/
theorem powersetCard_attains_consecutive_bound {α : Type*} [DecidableEq α] [Fintype α]
    {p s : ℕ} {K : Finset (ZMod p)} (hsK : (s : ZMod p) ∈ K) :
    (∀ F ∈ (univ : Finset α).powersetCard s, (#F : ZMod p) ∈ K) ∧
      Set.IsModIntersectingOf p
        (((range s).image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p))
        ((univ : Finset α).powersetCard s : Set (Finset α)) ∧
      #((univ : Finset α).powersetCard s) = (Fintype.card α).choose s := by
  refine ⟨fun F hF ↦ by rwa [mem_powersetCard_univ.mp hF], ?_, by rw [card_powersetCard, card_univ]⟩
  rw [Set.isModIntersectingOf_iff]
  intro E hE F hF hne
  have hE_card : #E = s := mem_powersetCard_univ.mp hE
  have hF_card : #F = s := mem_powersetCard_univ.mp hF
  have hlt : #(E ∩ F) < s := by
    refine lt_of_le_of_ne (hE_card ▸ card_le_card inter_subset_left) fun heq ↦ hne ?_
    have hEF : E ∩ F = E := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact eq_of_subset_of_card_le (hEF ▸ inter_subset_right) (by omega)
  exact mem_coe.mpr (mem_image_of_mem _ (mem_range.mpr hlt))

/-- Strict non-attainability of the modular Alon–Babai–Suzuki bound $N(n, s, r)$ for consecutive
residues $L = \{0, \dots, s - 1\} \subseteq \mathbb{F}_p$ whenever $2 \le |K| \le s \le p - 1$
and $s \le |X|$. -/
theorem card_lt_absBound_of_consecutive {α : Type*} [DecidableEq α] [Fintype α]
    {p s : ℕ} [Fact p.Prime] (hsp : s ≤ p - 1) {K : Finset (ZMod p)}
    (hKL : K ⊆ univ \ (range s).image (Nat.cast : ℕ → ZMod p))
    (hK2 : 2 ≤ #K) (hKs : #K ≤ s) (hsn : s ≤ Fintype.card α)
    {𝓕 : Finset (Finset α)} (h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod p) ∈ K)
    (h𝓕L : Set.IsModIntersectingOf p
      (((range s).image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p))
      (𝓕 : Set (Finset α))) :
    #𝓕 < absBound (Fintype.card α) s #K :=
  lt_of_le_of_lt (card_le_choose_of_consecutive hsp hKL h𝓕K h𝓕L)
    (choose_lt_absBound hK2 hKs hsn)

/-! ### 5. Nonmodular Support-Sensitive Bounds over $\mathbb{R}$ and Concrete Witnesses -/

/-- Nonmodular support-sensitive non-shadow bound over $\mathbb{R}$ for disjoint $K, L \subseteq
\mathbb{N}$. -/
theorem card_add_sum_nonShadow_le_sum_choose_realBinomSupport {α : Type*} [DecidableEq α]
    [Fintype α] {K L : Finset ℕ} {𝓕 : Finset (Finset α)} (hKL : Disjoint K L)
    (h𝓕K : ∀ F ∈ 𝓕, #F ∈ K) (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α))) :
    #𝓕 + ∑ j ∈ realBinomSupport L, #(nonShadow j 𝓕) ≤
      ∑ j ∈ realBinomSupport L, (Fintype.card α).choose j := by
  rw [realBinomSupport_eq_fieldBinomSupport L]
  refine card_add_sum_nonShadow_le_sum_choose_fieldBinomSupport
    (forall_factorial_real_ne_zero #(L.image (Nat.cast : ℕ → ℝ))) ?_
    (fun E hE A hA hne ↦ mem_image_of_mem _ (Set.isIntersectingOf_iff.mp h𝓕L hE hA hne))
  intro A hA hmem
  rcases mem_image.mp hmem with ⟨l, hl, hcast⟩
  exact disjoint_left.mp hKL (h𝓕K A hA) (Nat.cast_injective hcast ▸ hl)

/-- Equivalent level-shadow form of the nonmodular support-sensitive bound over $\mathbb{R}$. -/
theorem card_le_sum_levelShadow_realBinomSupport {α : Type*} [DecidableEq α] [Fintype α]
    {K L : Finset ℕ} {𝓕 : Finset (Finset α)} (hKL : Disjoint K L)
    (h𝓕K : ∀ F ∈ 𝓕, #F ∈ K) (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α))) :
    #𝓕 ≤ ∑ j ∈ realBinomSupport L, #(levelShadow j 𝓕) :=
  (card_add_sum_nonShadow_le_sum_choose_iff _ _).mp
    (card_add_sum_nonShadow_le_sum_choose_realBinomSupport hKL h𝓕K h𝓕L)

/-- Nonmodular support-sensitive cardinality bound over $\mathbb{R}$. -/
theorem card_le_sum_choose_realBinomSupport {α : Type*} [DecidableEq α] [Fintype α]
    {K L : Finset ℕ} {𝓕 : Finset (Finset α)} (hKL : Disjoint K L)
    (h𝓕K : ∀ F ∈ 𝓕, #F ∈ K) (h𝓕L : Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset α))) :
    #𝓕 ≤ ∑ j ∈ realBinomSupport L, (Fintype.card α).choose j :=
  Nat.le_of_add_right_le
    (card_add_sum_nonShadow_le_sum_choose_realBinomSupport hKL h𝓕K h𝓕L)

/-- Singleton real binomial support $\mathrm{bsupp}(\{0, \dots, s - 1\}) = \{s\}$ for $s \in
\mathbb{N}$. -/
theorem realBinomSupport_range (s : ℕ) : realBinomSupport (range s) = {s} := by
  rw [realBinomSupport_eq_fieldBinomSupport]
  exact fieldBinomSupport_image_range (Nat.cast_injective (R := ℝ)).injOn _

/-- Concrete modular witness on `Fin 5` ($p = 5$, $s = 2$, $L = \{0, 1\}$, $K = \{2, 3\}$):
$\binom{\mathrm{Fin}\ 5}{2}$ attains $\binom{5}{2} = 10 < 15 = N(5, 2, 2)$. -/
theorem exists_consecutive_modular_witness_fin_five :
    let L : Finset (ZMod 5) := (range 2).image (Nat.cast : ℕ → ZMod 5)
    let K : Finset (ZMod 5) := {2, 3}
    let 𝓕 : Finset (Finset (Fin 5)) := (univ : Finset (Fin 5)).powersetCard 2
    K ⊆ univ \ L ∧
      (∀ F ∈ 𝓕, (#F : ZMod 5) ∈ K) ∧
      Set.IsModIntersectingOf 5 (L : Set (ZMod 5)) (𝓕 : Set (Finset (Fin 5))) ∧
      modBinomSupport L = {2} ∧
      #𝓕 = 10 ∧
      absBound (Fintype.card (Fin 5)) 2 #K = 15 ∧
      #𝓕 < absBound (Fintype.card (Fin 5)) 2 #K := by
  dsimp only
  have hKL : ({2, 3} : Finset (ZMod 5)) ⊆ univ \ (range 2).image (Nat.cast : ℕ → ZMod 5) := by
    decide
  have hsK : ((2 : ℕ) : ZMod 5) ∈ ({2, 3} : Finset (ZMod 5)) := by decide
  rcases powersetCard_attains_consecutive_bound (α := Fin 5) hsK with ⟨h𝓕K, h𝓕L, hcard⟩
  have hcard10 : #((univ : Finset (Fin 5)).powersetCard 2) = 10 := by
    rw [hcard, Fintype.card_fin]
    decide
  have habs15 : absBound (Fintype.card (Fin 5)) 2 #({2, 3} : Finset (ZMod 5)) = 15 := by
    rw [absBound_def, Fintype.card_fin]
    decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsupp : modBinomSupport ((range 2).image (Nat.cast : ℕ → ZMod 5)) = {2} :=
    modBinomSupport_consecutive (by decide)
  exact ⟨hKL, h𝓕K, h𝓕L, hsupp, hcard10, habs15, by omega⟩

/-- Concrete nonmodular witness on `Fin 5` ($K = \{2, 3\}$, $L = \{0, 1\}$) attaining $6 + 4 = 10$
with nonempty $2$-non-shadow of size $4$ and $\mathrm{bsupp}(L) = \{2\}$. -/
theorem exists_nonmodular_support_witness_fin_five :
    let K : Finset ℕ := {2, 3}
    let L : Finset ℕ := {0, 1}
    let 𝓕 : Finset (Finset (Fin 5)) := ((univ : Finset (Fin 5)).erase 4).powersetCard 2
    Disjoint K L ∧
      (∀ F ∈ 𝓕, #F ∈ K) ∧
      Set.IsIntersectingOf (L : Set ℕ) (𝓕 : Set (Finset (Fin 5))) ∧
      realBinomSupport L = {2} ∧
      #𝓕 = 6 ∧
      #(nonShadow 2 𝓕) = 4 ∧
      #𝓕 + ∑ j ∈ realBinomSupport L, #(nonShadow j 𝓕) =
        ∑ j ∈ realBinomSupport L, (Fintype.card (Fin 5)).choose j := by
  dsimp only
  have hL : ({0, 1} : Finset ℕ) = range 2 := by decide
  have hsupp : realBinomSupport ({0, 1} : Finset ℕ) = {2} := by rw [hL, realBinomSupport_range]
  have hKL : Disjoint ({2, 3} : Finset ℕ) {0, 1} := by decide
  have h𝓕K :
      ∀ F ∈ ((univ : Finset (Fin 5)).erase 4).powersetCard 2, #F ∈ ({2, 3} : Finset ℕ) := by
    decide
  have h𝓕L :
      Set.IsIntersectingOf (({0, 1} : Finset ℕ) : Set ℕ)
        (((univ : Finset (Fin 5)).erase 4).powersetCard 2 : Set (Finset (Fin 5))) := by
    rw [Set.isIntersectingOf_iff]
    decide
  have hcard6 : #(((univ : Finset (Fin 5)).erase 4).powersetCard 2) = 6 := by decide
  have hns4 : #(nonShadow 2 (((univ : Finset (Fin 5)).erase 4).powersetCard 2)) = 4 := by
    rw [nonShadow_def, levelShadow_def]
    decide
  refine ⟨hKL, h𝓕K, h𝓕L, hsupp, hcard6, hns4, ?_⟩
  rw [hsupp, sum_singleton, sum_singleton, hcard6, hns4, Fintype.card_fin]
  decide

end Papers.arxiv_2603_10309
