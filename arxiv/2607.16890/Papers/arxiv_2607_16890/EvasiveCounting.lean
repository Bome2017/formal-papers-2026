module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import Papers.arxiv_2607_16890.QuotientEvasiveness
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Counting Evasive Subspaces and Lower Bound Tightness

Formalizes the subspace-intersection counting formula, the union-bound lower bound on the number of
$(\mathcal{G}, \eta)$-evasive and $(\boldsymbol{\mathcal{D}}, \eta)$-evasive subspaces together
with its exact tightness characterization, and the Bartoli dimension vanishing result from
Section 6 of Ermes Franch, Chunlei Li, and Angelica Piccirillo, *"Decoding Desarguesian spread
codes beyond half minimum distance"* (`arXiv:2607.16890v1`).

## Main declarations

* **Intersection slice and excess counts**: `evasiveSliceCount`, `evasiveSliceCount_def`,
  `evasiveSliceCount_of_le`, `evasiveSliceCount_of_gt`,
  `natCard_finrank_eq_and_finrank_inf_eq_paper`, `natCard_finrank_eq_and_finrank_inf_eq_of_le`,
  `deltaQ`, `deltaQ_def`, `sum_evasiveSliceCount_le_qBinom`,
  `natCard_finrank_eq_and_le_finrank_inf`, `natCard_finrank_eq_and_le_finrank_inf_scaledSubspace`.
* **Partial-spread evasive counting and tightness**: `natCard_not_isEvasive_le`,
  `natCard_not_isEvasive_eq_of_le`, `natCard_not_isEvasive_lt_of_gt`,
  `partialSpread_evasiveLowerBound_le`, `partialSpread_evasiveLowerBound_eq_of_le`,
  `partialSpread_evasiveLowerBound_lt_of_gt`, `partialSpread_evasiveLowerBound_eq_iff`.
* **Desarguesian spread lower bound and vanishing**: `evasiveLowerBound`, `evasiveLowerBound_def`,
  `evasiveLowerBound_le_natCard_isDesarguesianEvasive`,
  `evasiveLowerBound_eq_natCard_isDesarguesianEvasive_of_le`,
  `evasiveLowerBound_eq_natCard_isDesarguesianEvasive_iff`,
  `natCard_isDesarguesianEvasive_eq_zero_of_div_lt`.

## Source correspondence

* `ProbabiltyAnalysis.tex`:
  * lines 191–205: `natCard_isDesarguesianEvasive_eq_zero_of_div_lt`.
  * Lemma 4 (`\label{lemma: counting intersections}`, lines 206–226):
    `evasiveSliceCount`, `natCard_finrank_eq_and_finrank_inf_eq_paper`,
    `natCard_finrank_eq_and_finrank_inf_eq_of_le`.
  * Proposition 6 (`\label{ref: our lower bound}`, lines 227–283):
    `natCard_not_isEvasive_le`, `natCard_not_isEvasive_eq_of_le`,
    `natCard_not_isEvasive_lt_of_gt`, `partialSpread_evasiveLowerBound_le`,
    `partialSpread_evasiveLowerBound_eq_iff`, `evasiveLowerBound`,
    `evasiveLowerBound_le_natCard_isDesarguesianEvasive`,
    `evasiveLowerBound_eq_natCard_isDesarguesianEvasive_iff`.
  * Proposition 7 (lines 311–325): `deltaQ`, `natCard_finrank_eq_and_le_finrank_inf`,
    `natCard_finrank_eq_and_le_finrank_inf_scaledSubspace`.

## Formalization Notes

None (see `Papers/arxiv_2607_16890/EvasiveExistence.lean` for Equation (19) positivity erratum).
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Subspace intersection slice counts and excess counts -/

section SliceAndDeltaCounts

/-- Guarded count of $i$-dimensional subspaces of an $n$-dimensional $\mathbb{F}_q$-vector space
meeting a fixed $k$-dimensional subspace in dimension exactly $h$, equal to
$q^{(k - h)(i - h)} \binom{n - k}{i - h}_q \binom{k}{h}_q$ for $h \le i$ and $0$ for $h > i$. -/
def evasiveSliceCount (q n i k h : ℕ) : ℕ :=
  if h ≤ i then q ^ ((k - h) * (i - h)) * qBinom q (n - k) (i - h) * qBinom q k h else 0

/-- Definitional expansion of `evasiveSliceCount`. -/
lemma evasiveSliceCount_def (q n i k h : ℕ) :
    evasiveSliceCount q n i k h =
      if h ≤ i then q ^ ((k - h) * (i - h)) * qBinom q (n - k) (i - h) * qBinom q k h
      else 0 := by rfl

/-- Evaluation of `evasiveSliceCount` when $h \le i$. -/
@[simp, grind =] lemma evasiveSliceCount_of_le (q n i k : ℕ) {h : ℕ} (hh : h ≤ i) :
    evasiveSliceCount q n i k h =
      q ^ ((k - h) * (i - h)) * qBinom q (n - k) (i - h) * qBinom q k h := by
  rw [evasiveSliceCount_def, ite_eq_left_iff]; exact fun hn ↦ (hn hh).elim

/-- Vanishing of `evasiveSliceCount` when $i < h$. -/
@[simp, grind =] lemma evasiveSliceCount_of_gt (q n i k : ℕ) {h : ℕ} (hh : i < h) :
    evasiveSliceCount q n i k h = 0 := by
  rw [evasiveSliceCount_def, ite_eq_right_iff]; intro hle; omega

/-- Number of $i$-dimensional subspaces of an $n$-dimensional $\mathbb{F}_q$-vector space
meeting a fixed $k$-dimensional subspace in dimension at least $\eta + 1$. -/
def deltaQ (q n i k η : ℕ) : ℕ :=
  qBinom q n i - ∑ h ∈ Finset.range (η + 1), evasiveSliceCount q n i k h

/-- Definitional expansion of `deltaQ`. -/
lemma deltaQ_def (q n i k η : ℕ) :
    deltaQ q n i k η =
      qBinom q n i - ∑ h ∈ Finset.range (η + 1), evasiveSliceCount q n i k h := by rfl

section VectorSpaceCounts

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- For a fixed subspace $V_1 \le V$ and any $d_2, h \in \mathbb{N}$, the number of
$d_2$-dimensional subspaces $V_2 \le V$ satisfying $\dim_F(V_2 \cap V_1) = h$ equals
`evasiveSliceCount |F| (finrank F V) d₂ (finrank F V₁) h`. -/
theorem natCard_finrank_eq_and_finrank_inf_eq_paper (V₁ : Submodule F V) (d₂ h : ℕ) :
    Nat.card {V₂ : Submodule F V //
        Module.finrank F V₂ = d₂ ∧ Module.finrank F ↥(V₂ ⊓ V₁) = h} =
      evasiveSliceCount (Nat.card F) (Module.finrank F V) d₂ (Module.finrank F V₁) h := by
  by_cases hh : h ≤ d₂
  · rw [evasiveSliceCount_of_le _ _ _ _ hh, Submodule.natCard_finrank_eq_and_finrank_inf_eq V₁ hh]
    ring
  · have hlt : d₂ < h := Nat.lt_of_not_ge hh
    rw [evasiveSliceCount_of_gt _ _ _ _ hlt]
    have : IsEmpty {V₂ : Submodule F V //
        Module.finrank F V₂ = d₂ ∧ Module.finrank F ↥(V₂ ⊓ V₁) = h} :=
      ⟨fun ⟨V₂, hdim, hinf⟩ ↦ by
        have hle : Module.finrank F ↥(V₂ ⊓ V₁) ≤ Module.finrank F V₂ :=
          Submodule.finrank_mono inf_le_left
        omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl ‹_›)

/-- Explicit formula for the number of $d_2$-dimensional subspaces $V_2 \le V$ meeting a fixed
subspace $V_1 \le V$ in dimension $h \le d_2$. -/
theorem natCard_finrank_eq_and_finrank_inf_eq_of_le (V₁ : Submodule F V) {d₂ h : ℕ}
    (hh : h ≤ d₂) :
    Nat.card {V₂ : Submodule F V //
        Module.finrank F V₂ = d₂ ∧ Module.finrank F ↥(V₂ ⊓ V₁) = h} =
      Nat.card F ^ ((Module.finrank F V₁ - h) * (d₂ - h)) *
        qBinom (Nat.card F) (Module.finrank F V - Module.finrank F V₁) (d₂ - h) *
        qBinom (Nat.card F) (Module.finrank F V₁) h := by
  rw [natCard_finrank_eq_and_finrank_inf_eq_paper, evasiveSliceCount_of_le _ _ _ _ hh]

/-- The partial sum of intersection slice counts for $0 \le h \le \eta$ never exceeds the total
number of $i$-dimensional subspaces of $V$. -/
theorem sum_evasiveSliceCount_le_qBinom (S : Submodule F V) (i η : ℕ) :
    ∑ h ∈ Finset.range (η + 1),
        evasiveSliceCount (Nat.card F) (Module.finrank F V) i (Module.finrank F S) h ≤
      qBinom (Nat.card F) (Module.finrank F V) i := by
  have hfull : ∑ h ∈ Finset.range (i + 1),
      evasiveSliceCount (Nat.card F) (Module.finrank F V) i (Module.finrank F S) h =
      qBinom (Nat.card F) (Module.finrank F V) i := by
    rw [Submodule.qBinom_eq_sum_finrank_inf S i]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [evasiveSliceCount_of_le _ _ _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))]
    ring
  rw [← hfull]
  by_cases hηi : η ≤ i
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hηi))
  · have hiη : i + 1 ≤ η + 1 := by omega
    rw [Finset.sum_subset (Finset.range_mono hiη)]
    intro h _ hnot
    rw [Finset.mem_range, not_lt] at hnot
    exact evasiveSliceCount_of_gt _ _ _ _ (Nat.lt_of_succ_le hnot)

/-- For any subspace $S \le V$, the number of $i$-dimensional subspaces $B \le V$ satisfying
$\dim_F(B \cap S) \ge \eta + 1$ equals `deltaQ |F| (finrank F V) i (finrank F S) η`. -/
theorem natCard_finrank_eq_and_le_finrank_inf (S : Submodule F V) (i η : ℕ) :
    Nat.card {B : Submodule F V //
        Module.finrank F B = i ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S)} =
      deltaQ (Nat.card F) (Module.finrank F V) i (Module.finrank F S) η := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  let allI : Finset (Submodule F V) :=
    Finset.univ.filter fun B : Submodule F V ↦ Module.finrank F B = i
  let good : Finset (Submodule F V) :=
    Finset.univ.filter fun B : Submodule F V ↦
      Module.finrank F B = i ∧ Module.finrank F ↥(B ⊓ S) ≤ η
  let bad : Finset (Submodule F V) :=
    Finset.univ.filter fun B : Submodule F V ↦
      Module.finrank F B = i ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S)
  have hpart : allI = bad ∪ good := by
    ext B; simp only [allI, bad, good, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hB; by_cases hle : Module.finrank F ↥(B ⊓ S) ≤ η
      · exact Or.inr ⟨hB, hle⟩
      · exact Or.inl ⟨hB, by omega⟩
    · rintro (⟨hB, _⟩ | ⟨hB, _⟩) <;> exact hB
  have hdisj : Disjoint bad good := by
    refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    simp only [bad, good, Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
    omega
  have hgood_part : good = (Finset.range (η + 1)).biUnion fun h ↦
      Finset.univ.filter fun B : Submodule F V ↦
        Module.finrank F B = i ∧ Module.finrank F ↥(B ⊓ S) = h := by
    ext B
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    exact ⟨fun ⟨hB, hle⟩ ↦ ⟨Module.finrank F ↥(B ⊓ S), Nat.lt_succ_of_le hle, hB, rfl⟩,
      fun ⟨_, hh, hB, hinf⟩ ↦ ⟨hB, hinf ▸ Nat.lt_succ_iff.mp hh⟩⟩
  have hgood_disj : (↑(Finset.range (η + 1)) : Set ℕ).PairwiseDisjoint fun h ↦
      Finset.univ.filter fun B : Submodule F V ↦
        Module.finrank F B = i ∧ Module.finrank F ↥(B ⊓ S) = h := by
    intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
    exact hne (hB₁.2.symm.trans hB₂.2)
  have hgood_card : good.card = ∑ h ∈ Finset.range (η + 1),
      evasiveSliceCount (Nat.card F) (Module.finrank F V) i (Module.finrank F S) h := by
    rw [hgood_part, Finset.card_biUnion hgood_disj]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← natCard_finrank_eq_and_finrank_inf_eq_paper S i h, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hall_card : allI.card = qBinom (Nat.card F) (Module.finrank F V) i := by
    rw [← Submodule.natCard_finrank_eq (F := F) (V := V) i, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hbad_card : Nat.card {B : Submodule F V //
      Module.finrank F B = i ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S)} = bad.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, hall_card, hgood_card] at hsum
  rw [hbad_card, deltaQ_def]
  omega

end VectorSpaceCounts

/-- Specialization of `natCard_finrank_eq_and_le_finrank_inf` to a codeword $a K$ ($a \neq 0$) of
the Desarguesian spread. -/
theorem natCard_finrank_eq_and_le_finrank_inf_scaledSubspace {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {K : IntermediateField F E} {a : E}
    (ha : a ≠ 0) (i η : ℕ) :
    Nat.card {B : Submodule F E //
        Module.finrank F B = i ∧
          η + 1 ≤ Module.finrank F ↥(B ⊓ scaledSubspace F a K.toSubmodule)} =
      deltaQ (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η := by
  rw [natCard_finrank_eq_and_le_finrank_inf, finrank_scaledSubspace_toSubmodule ha]

end SliceAndDeltaCounts

/-! ### 2. General partial-spread evasive counting and tightness -/

section PartialSpreadCounting

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma natCard_isEvasive_add_not_isEvasive (G : Set (Submodule F V)) (i η : ℕ) :
    Nat.card {B : Submodule F V // Module.finrank F B = i ∧ IsEvasive G η B} +
        Nat.card {B : Submodule F V // Module.finrank F B = i ∧ ¬ IsEvasive G η B} =
      qBinom (Nat.card F) (Module.finrank F V) i := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  rw [← Submodule.natCard_finrank_eq (F := F) (V := V) i]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext B; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
      by_cases hev : IsEvasive G η B
      · exact Or.inl ⟨h, hev⟩
      · exact Or.inr ⟨h, hev⟩⟩
  · refine Finset.disjoint_left.mpr fun B h₁ h₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact h₂.2 h₁.2

omit [Finite F] [FiniteDimensional F V] in
private lemma not_isEvasive_iff_exists_le_finrank_inf {G : Set (Submodule F V)} {η : ℕ}
    {B : Submodule F V} :
    ¬ IsEvasive G η B ↔ ∃ S ∈ G, η + 1 ≤ Module.finrank F ↥(B ⊓ S) := by
  rw [isEvasive_iff]; push Not
  exact ⟨fun ⟨S, hS, hlt⟩ ↦ ⟨S, hS, Nat.succ_le_of_lt hlt⟩,
    fun ⟨S, hS, hle⟩ ↦ ⟨S, hS, Nat.lt_of_succ_le hle⟩⟩

private noncomputable def badSubspaces [Fintype (Submodule F V)] (i η : ℕ)
    (S : Submodule F V) : Finset (Submodule F V) :=
  by classical
  exact Finset.univ.filter fun B : Submodule F V ↦
    Module.finrank F B = i ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S)

omit [Finite F] [FiniteDimensional F V] in
private lemma natCard_not_isEvasive_eq_card_biUnion [Fintype (Submodule F V)]
    {G : Set (Submodule F V)} (hGfin : G.Finite) (i η : ℕ) :
    Nat.card {B : Submodule F V // Module.finrank F B = i ∧ ¬ IsEvasive G η B} =
      (hGfin.toFinset.biUnion (badSubspaces i η)).card := by
  classical
  have hbad_eq : Finset.univ.filter (fun B : Submodule F V ↦
      Module.finrank F B = i ∧ ¬ IsEvasive G η B) =
      hGfin.toFinset.biUnion (badSubspaces i η) := by
    ext B
    simp only [badSubspaces, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Set.Finite.mem_toFinset, not_isEvasive_iff_exists_le_finrank_inf]
    exact ⟨fun ⟨hB, S, hS, hinf⟩ ↦ ⟨S, hS, hB, hinf⟩, fun ⟨S, hS, hB, hinf⟩ ↦ ⟨hB, S, hS, hinf⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hbad_eq]

private lemma sum_badSubspaces_card_eq [Fintype (Submodule F V)] {G : Set (Submodule F V)}
    {k : ℕ} (hG : Projectivization.IsPartialSpread k G) (hGfin : G.Finite) (i η : ℕ) :
    ∑ S ∈ hGfin.toFinset, (badSubspaces i η S).card =
      G.ncard * deltaQ (Nat.card F) (Module.finrank F V) i k η := by
  classical
  rw [Set.ncard_eq_toFinset_card G hGfin]
  calc ∑ S ∈ hGfin.toFinset, (badSubspaces i η S).card
      = ∑ _S ∈ hGfin.toFinset, deltaQ (Nat.card F) (Module.finrank F V) i k η := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSmem : S ∈ G := hGfin.mem_toFinset.mp hS
        rw [badSubspaces, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          natCard_finrank_eq_and_le_finrank_inf S i η, hG.1 S hSmem]
    _ = hGfin.toFinset.card * deltaQ (Nat.card F) (Module.finrank F V) i k η := by
        simp [Finset.sum_const, smul_eq_mul]

/-- For any partial $k$-spread $\mathcal{G}$ of $V$, the number of non-$(\mathcal{G}, \eta)$-evasive
$i$-dimensional subspaces of $V$ is at most $|\mathcal{G}| \cdot \delta_q(n, i, k, \eta)$. -/
theorem natCard_not_isEvasive_le {G : Set (Submodule F V)} {k : ℕ}
    (hG : Projectivization.IsPartialSpread k G) (i η : ℕ) :
    Nat.card {B : Submodule F V // Module.finrank F B = i ∧ ¬ IsEvasive G η B} ≤
      G.ncard * deltaQ (Nat.card F) (Module.finrank F V) i k η := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype (Submodule F V)
  have hGfin : G.Finite := Set.toFinite G
  rw [natCard_not_isEvasive_eq_card_biUnion hGfin, ← sum_badSubspaces_card_eq hG hGfin]
  exact Finset.card_biUnion_le

/-- When $i \le 2 \eta + 1$, the bad sets for distinct members of a partial $k$-spread $\mathcal{G}$
are pairwise disjoint, so the number of non-$(\mathcal{G}, \eta)$-evasive $i$-dimensional subspaces
equals $|\mathcal{G}| \cdot \delta_q(n, i, k, \eta)$. -/
theorem natCard_not_isEvasive_eq_of_le {G : Set (Submodule F V)} {k : ℕ}
    (hG : Projectivization.IsPartialSpread k G) {i η : ℕ} (hi : i ≤ 2 * η + 1) :
    Nat.card {B : Submodule F V // Module.finrank F B = i ∧ ¬ IsEvasive G η B} =
      G.ncard * deltaQ (Nat.card F) (Module.finrank F V) i k η := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype (Submodule F V)
  have hGfin : G.Finite := Set.toFinite G
  have hpw : (hGfin.toFinset : Set (Submodule F V)).PairwiseDisjoint (badSubspaces i η) := by
    intro S₁ hS₁ S₂ hS₂ hne
    refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    simp only [badSubspaces, Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
    have hdisj : Disjoint S₁ S₂ := hG.2 (hGfin.mem_toFinset.mp hS₁) (hGfin.mem_toFinset.mp hS₂) hne
    have hinf_bot : (B ⊓ S₁) ⊓ (B ⊓ S₂) = ⊥ := (hdisj.mono inf_le_right inf_le_right).eq_bot
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (B ⊓ S₁) (B ⊓ S₂)
    rw [hinf_bot, finrank_bot, add_zero] at hgrass
    have hsup_le : Module.finrank F ↥((B ⊓ S₁) ⊔ (B ⊓ S₂)) ≤ i :=
      hB₁.1 ▸ Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
    omega
  rw [natCard_not_isEvasive_eq_card_biUnion hGfin, Finset.card_biUnion hpw,
    sum_badSubspaces_card_eq hG hGfin]

/-- When $|\mathcal{G}| \ge 2$, $\eta + 1 \le k$, and $2(\eta + 1) \le i \le \dim_F V$, two distinct
members of $\mathcal{G}$ share a common $i$-dimensional subspace meeting each in dimension at least
$\eta + 1$, making the union bound strictly loose. -/
theorem natCard_not_isEvasive_lt_of_gt {G : Set (Submodule F V)} {k : ℕ}
    (hG : Projectivization.IsPartialSpread k G) (hG2 : 2 ≤ G.ncard) {i η : ℕ}
    (hηk : η + 1 ≤ k) (hi_lo : 2 * (η + 1) ≤ i) (hi_hi : i ≤ Module.finrank F V) :
    Nat.card {B : Submodule F V // Module.finrank F B = i ∧ ¬ IsEvasive G η B} <
      G.ncard * deltaQ (Nat.card F) (Module.finrank F V) i k η := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype (Submodule F V)
  classical
  have hGfin : G.Finite := Set.toFinite G
  let Gs : Finset (Submodule F V) := hGfin.toFinset
  have hGs2 : 1 < Gs.card := by
    rw [← Set.ncard_eq_toFinset_card G hGfin]; omega
  obtain ⟨S₁, hS₁, S₂, hS₂, hne⟩ := Finset.one_lt_card.mp hGs2
  have hS₁G : S₁ ∈ G := hGfin.mem_toFinset.mp hS₁
  have hS₂G : S₂ ∈ G := hGfin.mem_toFinset.mp hS₂
  obtain ⟨W₁, hW₁_le, hW₁_dim⟩ :=
    Submodule.exists_le_and_finrank_eq S₁ (hG.1 S₁ hS₁G ▸ hηk)
  obtain ⟨W₂, hW₂_le, hW₂_dim⟩ :=
    Submodule.exists_le_and_finrank_eq S₂ (hG.1 S₂ hS₂G ▸ hηk)
  have hW_disj : Disjoint W₁ W₂ := (hG.2 hS₁G hS₂G hne).mono hW₁_le hW₂_le
  have hW_dim : Module.finrank F ↥(W₁ ⊔ W₂) = 2 * (η + 1) := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hW_disj.eq_bot, finrank_bot, add_zero, hW₁_dim, hW₂_dim] at hgrass; omega
  obtain ⟨B, hB_dim, hB_inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq (W₁ ⊔ W₂) (W₁ ⊔ W₂)
    le_rfl (d := i - 2 * (η + 1)) (by omega)
  have hB_i : Module.finrank F B = i := by omega
  have hW_le_B : W₁ ⊔ W₂ ≤ B := inf_eq_right.mp hB_inf
  have hB_bad₁ : B ∈ badSubspaces i η S₁ := by
    simp only [badSubspaces, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hB_i, hW₁_dim ▸ Submodule.finrank_mono (le_inf (le_sup_left.trans hW_le_B) hW₁_le)⟩
  have hB_bad₂ : B ∈ badSubspaces i η S₂ := by
    simp only [badSubspaces, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hB_i, hW₂_dim ▸ Submodule.finrank_mono (le_inf (le_sup_right.trans hW_le_B) hW₂_le)⟩
  rw [natCard_not_isEvasive_eq_card_biUnion hGfin, ← sum_badSubspaces_card_eq hG hGfin]
  have hsplit : Gs.biUnion (badSubspaces i η) =
      badSubspaces i η S₁ ∪ (Gs.erase S₁).biUnion (badSubspaces i η) := by
    rw [← Finset.biUnion_insert, Finset.insert_erase hS₁]
  have hinter_pos : 0 < (badSubspaces i η S₁ ∩ (Gs.erase S₁).biUnion (badSubspaces i η)).card :=
    Finset.card_pos.mpr ⟨B, Finset.mem_inter.mpr ⟨hB_bad₁,
      Finset.mem_biUnion.mpr ⟨S₂, Finset.mem_erase.mpr ⟨hne.symm, hS₂⟩, hB_bad₂⟩⟩⟩
  have hunion_add := Finset.card_union_add_card_inter
    (badSubspaces i η S₁) ((Gs.erase S₁).biUnion (badSubspaces i η))
  have hrest_le : ((Gs.erase S₁).biUnion (badSubspaces i η)).card ≤
      ∑ S ∈ Gs.erase S₁, (badSubspaces i η S).card := Finset.card_biUnion_le
  have hsum_split : (badSubspaces i η S₁).card + ∑ S ∈ Gs.erase S₁, (badSubspaces i η S).card =
      ∑ S ∈ Gs, (badSubspaces i η S).card :=
    Finset.add_sum_erase Gs (fun S ↦ (badSubspaces i η S).card) hS₁
  change (Gs.biUnion (badSubspaces i η)).card < ∑ S ∈ Gs, (badSubspaces i η S).card
  rw [hsplit]
  omega

/-- Lower bound on the number of $(\mathcal{G}, \eta)$-evasive $i$-dimensional subspaces of $V$
for any partial $k$-spread $\mathcal{G}$. -/
theorem partialSpread_evasiveLowerBound_le {G : Set (Submodule F V)} {k : ℕ}
    (hG : Projectivization.IsPartialSpread k G) (i η : ℕ) :
    ((qBinom (Nat.card F) (Module.finrank F V) i : ℕ) : ℤ) -
        (G.ncard : ℤ) * (deltaQ (Nat.card F) (Module.finrank F V) i k η : ℤ) ≤
      (Nat.card {B : Submodule F V // Module.finrank F B = i ∧ IsEvasive G η B} : ℤ) := by
  have hsum := natCard_isEvasive_add_not_isEvasive G i η
  have hle := natCard_not_isEvasive_le hG i η
  omega

/-- Exactness of the partial-spread lower bound when $i \le 2 \eta + 1$. -/
theorem partialSpread_evasiveLowerBound_eq_of_le {G : Set (Submodule F V)} {k : ℕ}
    (hG : Projectivization.IsPartialSpread k G) {i η : ℕ} (hi : i ≤ 2 * η + 1) :
    ((qBinom (Nat.card F) (Module.finrank F V) i : ℕ) : ℤ) -
        (G.ncard : ℤ) * (deltaQ (Nat.card F) (Module.finrank F V) i k η : ℤ) =
      (Nat.card {B : Submodule F V // Module.finrank F B = i ∧ IsEvasive G η B} : ℤ) := by
  have hsum := natCard_isEvasive_add_not_isEvasive G i η
  have heq := natCard_not_isEvasive_eq_of_le hG hi
  omega

/-- Strictness of the partial-spread lower bound when $|\mathcal{G}| \ge 2$, $\eta + 1 \le k$, and
$2(\eta + 1) \le i \le \dim_F V$. -/
theorem partialSpread_evasiveLowerBound_lt_of_gt {G : Set (Submodule F V)} {k : ℕ}
    (hG : Projectivization.IsPartialSpread k G) (hG2 : 2 ≤ G.ncard) {i η : ℕ}
    (hηk : η + 1 ≤ k) (hi_lo : 2 * (η + 1) ≤ i) (hi_hi : i ≤ Module.finrank F V) :
    ((qBinom (Nat.card F) (Module.finrank F V) i : ℕ) : ℤ) -
        (G.ncard : ℤ) * (deltaQ (Nat.card F) (Module.finrank F V) i k η : ℤ) <
      (Nat.card {B : Submodule F V // Module.finrank F B = i ∧ IsEvasive G η B} : ℤ) := by
  have hsum := natCard_isEvasive_add_not_isEvasive G i η
  have hlt := natCard_not_isEvasive_lt_of_gt hG hG2 hηk hi_lo hi_hi
  omega

/-- Tightness characterization for a partial $k$-spread $\mathcal{G}$ with $|\mathcal{G}| \ge 2$:
for $\eta + 1 \le k$ and $i \le \dim_F V$, the union-bound lower bound is tight if and only if
$i \le 2 \eta + 1$. -/
theorem partialSpread_evasiveLowerBound_eq_iff {G : Set (Submodule F V)} {k : ℕ}
    (hG : Projectivization.IsPartialSpread k G) (hG2 : 2 ≤ G.ncard) {i η : ℕ}
    (hηk : η + 1 ≤ k) (hi_hi : i ≤ Module.finrank F V) :
    ((qBinom (Nat.card F) (Module.finrank F V) i : ℕ) : ℤ) -
        (G.ncard : ℤ) * (deltaQ (Nat.card F) (Module.finrank F V) i k η : ℤ) =
        (Nat.card {B : Submodule F V // Module.finrank F B = i ∧ IsEvasive G η B} : ℤ) ↔
      i ≤ 2 * η + 1 := by
  refine ⟨fun heq ↦ ?_, fun hi ↦ partialSpread_evasiveLowerBound_eq_of_le hG hi⟩
  by_contra hnot
  have hlt := partialSpread_evasiveLowerBound_lt_of_gt hG hG2 hηk (by omega) hi_hi
  omega

end PartialSpreadCounting

/-! ### 3. Desarguesian spread lower bound, tightness, and vanishing -/

section DesarguesianLowerBound

/-- Union-bound lower bound $\mathrm{LB}_\eta = \binom{n}{i}_q - \frac{q^n - 1}{q^k - 1}
\delta_q(n, i, k, \eta)$ on the number of $(\boldsymbol{\mathcal{D}}, \eta)$-evasive
$i$-dimensional subspaces of $\mathbb{F}_{q^n}$. -/
def evasiveLowerBound (q n i k η : ℕ) : ℤ :=
  ((qBinom q n i : ℕ) : ℤ) - (((q ^ n - 1) / (q ^ k - 1) : ℕ) : ℤ) * (deltaQ q n i k η : ℤ)

/-- Definitional expansion of `evasiveLowerBound`. -/
lemma evasiveLowerBound_def (q n i k η : ℕ) :
    evasiveLowerBound q n i k η =
      ((qBinom q n i : ℕ) : ℤ) -
        (((q ^ n - 1) / (q ^ k - 1) : ℕ) : ℤ) * (deltaQ q n i k η : ℤ) := by rfl

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E]

private lemma two_le_ncard_desarguesianSpread {K : IntermediateField F E}
    (hr : 2 ≤ Module.finrank K E) :
    2 ≤ (desarguesianSpread K).ncard := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have hmul := ncard_desarguesianSpread_mul_eq K
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hk_pos : 0 < Module.finrank F K := Module.finrank_pos
  have hkn : Module.finrank F K < Module.finrank F E := by
    rw [← Module.finrank_mul_finrank F K E]
    exact lt_mul_of_one_lt_right hk_pos (by omega)
  have hpow : Nat.card F ^ Module.finrank F K < Nat.card F ^ Module.finrank F E :=
    Nat.pow_lt_pow_right hq hkn
  by_contra hlt
  have hle1 : (desarguesianSpread K).ncard ≤ 1 := by omega
  have hle2 : (desarguesianSpread K).ncard * (Nat.card F ^ Module.finrank F K - 1) ≤
      1 * (Nat.card F ^ Module.finrank F K - 1) := Nat.mul_le_mul_right _ hle1
  rw [hmul, one_mul] at hle2
  have hsub : Nat.card F ^ Module.finrank F K - 1 < Nat.card F ^ Module.finrank F E - 1 :=
    Nat.sub_lt_sub_right (Nat.one_le_pow _ _ (by omega)) hpow
  omega

omit [Finite F] [FiniteDimensional F E] in
private lemma natCard_isDesarguesianEvasive_eq (K : IntermediateField F E) (i η : ℕ) :
    Nat.card {B : Submodule F E // Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} =
      Nat.card {B : Submodule F E //
        Module.finrank F B = i ∧ IsEvasive (desarguesianSpread K) η B} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦
    isDesarguesianEvasive_def K η _)

/-- Lower bound $\mathrm{LB}_\eta \le |S_{i, \eta}|$ on the number of
$(\boldsymbol{\mathcal{D}}, \eta)$-evasive $i$-dimensional subspaces of $E$. -/
theorem evasiveLowerBound_le_natCard_isDesarguesianEvasive (K : IntermediateField F E) (i η : ℕ) :
    evasiveLowerBound (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η ≤
      (Nat.card {B : Submodule F E //
        Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℤ) := by
  rw [evasiveLowerBound_def, ← ncard_desarguesianSpread K, natCard_isDesarguesianEvasive_eq]
  exact partialSpread_evasiveLowerBound_le (isPartialSpread_desarguesianSpread K) i η

/-- Exactness $\mathrm{LB}_\eta = |S_{i, \eta}|$ whenever $i \le 2 \eta + 1$. -/
theorem evasiveLowerBound_eq_natCard_isDesarguesianEvasive_of_le (K : IntermediateField F E)
    {i η : ℕ} (hi : i ≤ 2 * η + 1) :
    evasiveLowerBound (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η =
      (Nat.card {B : Submodule F E //
        Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℤ) := by
  rw [evasiveLowerBound_def, ← ncard_desarguesianSpread K, natCard_isDesarguesianEvasive_eq]
  exact partialSpread_evasiveLowerBound_eq_of_le (isPartialSpread_desarguesianSpread K) hi

/-- Tightness characterization for the Desarguesian spread: when $[E : K] \ge 2$, $\eta + 1 \le
\dim_F K$, and $i \le \dim_F E$, one has $\mathrm{LB}_\eta = |S_{i, \eta}|$ if and only if
$i \le 2 \eta + 1$. -/
theorem evasiveLowerBound_eq_natCard_isDesarguesianEvasive_iff {K : IntermediateField F E}
    (hr : 2 ≤ Module.finrank K E) {i η : ℕ} (hηk : η + 1 ≤ Module.finrank F K)
    (hi : i ≤ Module.finrank F E) :
    evasiveLowerBound (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η =
        (Nat.card {B : Submodule F E //
          Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℤ) ↔
      i ≤ 2 * η + 1 := by
  rw [evasiveLowerBound_def, ← ncard_desarguesianSpread K, natCard_isDesarguesianEvasive_eq]
  exact partialSpread_evasiveLowerBound_eq_iff (isPartialSpread_desarguesianSpread K)
    (two_le_ncard_desarguesianSpread hr) hηk hi

omit [Finite F] in
/-- Above the Bartoli dimension bound $\lfloor \eta \dim_F E / (\eta + 1) \rfloor$ (for
$\eta < \dim_F K$), no $(\boldsymbol{\mathcal{D}}, \eta)$-evasive $i$-dimensional subspaces
exist. -/
theorem natCard_isDesarguesianEvasive_eq_zero_of_div_lt {K : IntermediateField F E} {i η : ℕ}
    (hηk : η < Module.finrank F K) (hi : (η * Module.finrank F E) / (η + 1) < i) :
    Nat.card {B : Submodule F E //
        Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} = 0 := by
  have : IsEmpty {B : Submodule F E //
      Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} :=
    ⟨fun ⟨B, hdim, hev⟩ ↦ by
      have hle := hev.finrank_le_div hηk
      omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl ‹_›)

end DesarguesianLowerBound

end Papers.arxiv_2607_16890
