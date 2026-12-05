module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Miller, "Primary decompositions via
   exponent matrices", arXiv:2609.25409, https://arxiv.org/abs/2609.25409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25409.IrreducibleDecomposition

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Maximal Standard Monomials and the Slice Bijection for Monomial Ideals

This module formalizes Section 2.1.3 (maximal standard monomials and the slice-algorithm bijection
onto minimal monomial irreducible factors) and Example `\ref{exm-msm}` from Jacob Miller's
*Primary decompositions via exponent matrices* (`arXiv:2609.25409`), under standard Lean axioms.

For an ideal `I` in `MvPolynomial V K`, `msm I` consists of all exponent vectors `m` whose monomial
lies outside `I` while `monomial (m + single i 1) 1 ∈ I` for every coordinate `i : V`. Over a
finite variable set `V` and nontrivial `K`, every monomial ideal `I` has a canonical set
`IrreduciblePureFactors I` of minimal pure variable-power ideals containing `I`, realized as the
unique underlying set of every irredundant pure-power decomposition (and, over an integral domain,
of every minimal monomial irreducible decomposition). Whenever `t` strictly exceeds every minimal
monomial generator exponent of `I` (in particular, whenever `∀ i : V, iDegree I i < t` on a
nonempty variable set `V`), `msmToPureIdeal K t` restricts to a bijection from
`msm (I ⊔ purePowerIdeal K (uniformBound t))` onto `IrreduciblePureFactors I` whose image
intersects to `I`.

## Main declarations

- **Maximal standard monomials**: `msm`, `msm_def`, `mem_msm_iff`.
- **Canonical minimal pure-power factors and uniqueness**: `IrreduciblePureFactors`,
  `irreduciblePureFactors_def`, `mem_irreduciblePureFactors_iff`,
  `irreduciblePureFactors_eq_minimal_infIrred`, `irredPurePowerDecomp_eq_irreduciblePureFactors`,
  `eq_irreduciblePureFactors_of_isMinimalIrreducibleDecomposition`,
  `monomial_isMinimalIrreducibleDecomposition_unique`, and
  `exists_irredundant_purePower_decomposition`.
- **Slice-algorithm map and bijection**: `uniformBound`, `uniformBound_def`, `uniformBound_apply`,
  `msmToPureExp`, `msmToPureExp_def`, `msmToPureExp_apply`, `msmToPureIdeal`,
  `msmToPureIdeal_def`, `bijOn_msmToPureIdeal_msm`, `eq_iInf_msmToPureIdeal_msm`,
  `msm_bijection`, and `msm_bijection_of_iDegree_lt`.
- **Worked example**: `exm_msm`.

## Source correspondence

- Section 2.1.3 (`Primary_decompositions_via_exponent_matrices.tex:137-143, 152`):
  `msm`, `IrreduciblePureFactors`, `irreduciblePureFactors_eq_minimal_infIrred`,
  `irredPurePowerDecomp_eq_irreduciblePureFactors`,
  `monomial_isMinimalIrreducibleDecomposition_unique`,
  `exists_irredundant_purePower_decomposition`, `uniformBound`, `msmToPureExp`, `msmToPureIdeal`,
  `bijOn_msmToPureIdeal_msm`, `eq_iInf_msmToPureIdeal_msm`, `msm_bijection`,
  `msm_bijection_of_iDegree_lt`.
- Example `\label{exm-msm}` (`Primary_decompositions_via_exponent_matrices.tex:144-150`):
  `exm_msm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25409

open MvPolynomial

/-! ### 1. Private monomial and two-variable helpers -/

section Helpers

private lemma support_monomial_one {V K : Type*} [CommSemiring K] [Nontrivial K] (α : V →₀ ℕ) :
    (monomial α (1 : K)).support = {α} := by
  classical
  rw [support_monomial, ite_eq_right_iff.mpr fun h ↦ False.elim (one_ne_zero h)]

private lemma monomial_one_mem_span_monomial_image_iff {V K : Type*} [CommSemiring K]
    [Nontrivial K] {S : Set (V →₀ ℕ)} {β : V →₀ ℕ} :
    monomial β (1 : K) ∈ Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' S) ↔
      ∃ α ∈ S, α ≤ β := by
  rw [mem_ideal_span_monomial_image, support_monomial_one]
  simp

private lemma purePowerIdeal_single {V K : Type*} [CommSemiring K]
    (i : V) {m : ℕ} (hm : m ≠ 0) :
    purePowerIdeal K (Finsupp.single i m) = Ideal.span {X i ^ m} := by
  classical
  have hs : (Finsupp.single i m).support = {i} := by
    ext k; simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
    by_cases hki : k = i <;> simp_all
  rw [purePowerIdeal_def, hs, Finset.coe_singleton, Set.image_singleton, Finsupp.single_eq_same]

private lemma purePowerIdeal_single_add_single {V K : Type*} [CommSemiring K]
    {i j : V} (hij : i ≠ j) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    purePowerIdeal K (Finsupp.single i m + Finsupp.single j n) =
      Ideal.span {X i ^ m, X j ^ n} := by
  classical
  have hs : (Finsupp.single i m + Finsupp.single j n).support = {i, j} := by
    ext k
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
  rw [purePowerIdeal_def, hs, Finset.coe_insert, Finset.coe_singleton, Set.image_pair]
  simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm]

private lemma span_two_eq_monomial_image {V K : Type*} [CommSemiring K]
    {p₁ p₂ : MvPolynomial V K} {a₁ a₂ : V →₀ ℕ}
    (h1 : p₁ = monomial a₁ 1) (h2 : p₂ = monomial a₂ 1) :
    Ideal.span {p₁, p₂} =
      Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' {a₁, a₂}) := by
  rw [h1, h2, Set.image_pair]

private lemma span_three_eq_monomial_image {V K : Type*} [CommSemiring K]
    {p₁ p₂ p₃ : MvPolynomial V K} {a₁ a₂ a₃ : V →₀ ℕ}
    (h1 : p₁ = monomial a₁ 1) (h2 : p₂ = monomial a₂ 1) (h3 : p₃ = monomial a₃ 1) :
    Ideal.span {p₁, p₂, p₃} =
      Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' {a₁, a₂, a₃}) := by
  rw [h1, h2, h3, Set.image_insert_eq, Set.image_pair]

private noncomputable def vec2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma vec2_le_iff {a b : ℕ} {β : Fin 2 →₀ ℕ} :
    vec2 a b ≤ β ↔ a ≤ β 0 ∧ b ≤ β 1 := by
  refine ⟨fun h ↦ ⟨by simpa [vec2] using h 0, by simpa [vec2] using h 1⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩
  fin_cases i <;> simp [vec2, h0, h1]

private lemma mem_purePowerIdeal_vec2_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {a b : ℕ} {β : Fin 2 →₀ ℕ} :
    monomial β (1 : K) ∈ purePowerIdeal K (vec2 a b) ↔
      (a ≠ 0 ∧ a ≤ β 0) ∨ (b ≠ 0 ∧ b ≤ β 1) := by
  rw [monomial_one_mem_purePowerIdeal_iff]
  simp only [Finsupp.mem_support_iff]
  constructor
  · rintro ⟨i, hi, hle⟩
    fin_cases i
    · left; exact ⟨by simpa [vec2] using hi, by simpa [vec2] using hle⟩
    · right; exact ⟨by simpa [vec2] using hi, by simpa [vec2] using hle⟩
  · rintro (⟨h, hle⟩ | ⟨h, hle⟩)
    · exact ⟨0, by simpa [vec2] using h, by simpa [vec2] using hle⟩
    · exact ⟨1, by simpa [vec2] using h, by simpa [vec2] using hle⟩

private lemma monomial_vec2_one {K : Type*} [CommSemiring K] (a b : ℕ) :
    monomial (vec2 a b) (1 : K) = X 0 ^ a * X 1 ^ b := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one, vec2]

end Helpers

/-! ### 2. Maximal standard monomials and canonical minimal pure-power factors -/

section MaximalStandardMonomials

/-- Maximal standard monomials `msm I` of an ideal `I : Ideal (MvPolynomial V K)`: exponent vectors
`m` with `monomial m 1 ∉ I` and `monomial (m + single i 1) 1 ∈ I` for every `i : V`. -/
def msm {V K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial V K)) : Set (V →₀ ℕ) :=
  {m | monomial m (1 : K) ∉ I ∧ ∀ i : V, monomial (m + Finsupp.single i 1) (1 : K) ∈ I}

/-- Definitional unfolding of `msm`. -/
lemma msm_def {V K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial V K)) :
    msm I =
      {m | monomial m (1 : K) ∉ I ∧
        ∀ i : V, monomial (m + Finsupp.single i 1) (1 : K) ∈ I} := rfl

/-- Membership criterion for `msm I`. -/
@[simp, grind =] lemma mem_msm_iff {V K : Type*} [CommSemiring K] {I : Ideal (MvPolynomial V K)}
    {m : V →₀ ℕ} :
    m ∈ msm I ↔
      monomial m (1 : K) ∉ I ∧ ∀ i : V, monomial (m + Finsupp.single i 1) (1 : K) ∈ I :=
  Iff.rfl

/-- Minimal pure variable-power ideals containing `I`. Over `[Nontrivial K]` and `[Finite V]`,
this is the unique set of irreducible factors in every irredundant monomial irreducible
decomposition of `I`. -/
def IrreduciblePureFactors {V K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial V K)) :
    Set (Ideal (MvPolynomial V K)) :=
  {Q | Minimal (fun J ↦ (∃ a : V →₀ ℕ, J = purePowerIdeal K a) ∧ I ≤ J) Q}

/-- Definitional unfolding of `IrreduciblePureFactors`. -/
lemma irreduciblePureFactors_def {V K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial V K)) :
    IrreduciblePureFactors I =
      {Q | Minimal (fun J ↦ (∃ a : V →₀ ℕ, J = purePowerIdeal K a) ∧ I ≤ J) Q} := rfl

/-- Membership criterion for `IrreduciblePureFactors`. -/
@[simp, grind =] lemma mem_irreduciblePureFactors_iff {V K : Type*} [CommSemiring K]
    {I Q : Ideal (MvPolynomial V K)} :
    Q ∈ IrreduciblePureFactors I ↔
      Minimal (fun J ↦ (∃ a : V →₀ ℕ, J = purePowerIdeal K a) ∧ I ≤ J) Q := Iff.rfl

/-- Over `[CommRing K] [IsDomain K] [Finite V]`, `IrreduciblePureFactors I` coincides with the
minimal monomial inf-irreducible ideals containing `I`. -/
theorem irreduciblePureFactors_eq_minimal_infIrred {V K : Type*} [CommRing K] [IsDomain K]
    [Finite V] (I : Ideal (MvPolynomial V K)) :
    IrreduciblePureFactors I =
      {Q | Minimal (fun J ↦ IsMonomialIdeal J ∧ InfIrred J ∧ I ≤ J) Q} := by
  ext Q
  simp only [mem_irreduciblePureFactors_iff, Set.mem_ofPred_eq, Minimal]
  constructor
  · rintro ⟨⟨⟨a, rfl⟩, hIQ⟩, hmin⟩
    refine ⟨⟨isMonomialIdeal_purePowerIdeal K a, infIrred_purePowerIdeal a, hIQ⟩,
      fun J ⟨hJ_mon, hJ_irr, hIJ⟩ hJQ ↦ ?_⟩
    obtain ⟨b, hb⟩ := isMonomialIdeal_infIrred_iff_exists_purePowerIdeal.mp ⟨hJ_mon, hJ_irr⟩
    subst hb; exact hmin ⟨⟨b, rfl⟩, hIJ⟩ hJQ
  · rintro ⟨⟨hQ_mon, hQ_irr, hIQ⟩, hmin⟩
    obtain ⟨a, ha⟩ := isMonomialIdeal_infIrred_iff_exists_purePowerIdeal.mp ⟨hQ_mon, hQ_irr⟩
    subst ha; refine ⟨⟨⟨a, rfl⟩, hIQ⟩, fun J ⟨⟨b, hb⟩, hIJ⟩ hJQ ↦ ?_⟩
    subst hb; exact hmin ⟨isMonomialIdeal_purePowerIdeal K b, infIrred_purePowerIdeal b, hIJ⟩ hJQ

/-- **Uniqueness of minimal pure-power decompositions.** Over `[Nontrivial K]`, any irredundant
finite intersection `s` of pure variable-power ideals equal to `I` has underlying set equal to
`IrreduciblePureFactors I`. -/
theorem irredPurePowerDecomp_eq_irreduciblePureFactors {V K : Type*} [CommSemiring K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} {s : Finset (Ideal (MvPolynomial V K))}
    (hs_inf : s.inf id = I) (hs_pure : ∀ Q ∈ s, ∃ a : V →₀ ℕ, Q = purePowerIdeal K a)
    (hs_min : ∀ Q ∈ s, ¬ (s.erase Q).inf id ≤ Q) :
    (s : Set (Ideal (MvPolynomial V K))) = IrreduciblePureFactors I := by
  classical
  have hs_mon : ∀ Q ∈ s, IsMonomialIdeal Q := fun Q hQ ↦ by
    obtain ⟨a, rfl⟩ := hs_pure Q hQ; exact isMonomialIdeal_purePowerIdeal K a
  ext Q
  simp only [Finset.mem_coe, mem_irreduciblePureFactors_iff]
  constructor
  · intro hQs
    refine ⟨⟨hs_pure Q hQs, hs_inf ▸ Finset.inf_le hQs⟩, fun J ⟨⟨b, hb⟩, hIJ⟩ hJQ ↦ ?_⟩
    subst hb
    obtain ⟨Q', hQ's, hQ'le⟩ := (finsetInf_le_purePowerIdeal_iff hs_mon).mp (hs_inf.symm ▸ hIJ)
    by_cases heq : Q' = Q
    · exact heq ▸ hQ'le
    · exact False.elim (hs_min Q hQs ((Finset.inf_le (Finset.mem_erase.mpr ⟨heq, hQ's⟩)).trans
        (hQ'le.trans hJQ)))
  · rintro ⟨⟨⟨a, ha⟩, hIQ⟩, hmin⟩
    subst ha
    obtain ⟨Q', hQ's, hQ'le⟩ := (finsetInf_le_purePowerIdeal_iff hs_mon).mp (hs_inf.symm ▸ hIQ)
    have hQ'eq : Q' = purePowerIdeal K a :=
      le_antisymm hQ'le (hmin ⟨hs_pure Q' hQ's, hs_inf ▸ Finset.inf_le hQ's⟩ hQ'le)
    exact hQ'eq ▸ hQ's

/-- Over an integral domain `K` and finite variable set `V`, any minimal irreducible decomposition
`t` of `I` consisting of monomial ideals has underlying set equal to `IrreduciblePureFactors I`. -/
theorem eq_irreduciblePureFactors_of_isMinimalIrreducibleDecomposition {V K : Type*} [CommRing K]
    [IsDomain K] [Finite V] {I : Ideal (MvPolynomial V K)} {t : Finset (Ideal (MvPolynomial V K))}
    (ht : IsMinimalIrreducibleDecomposition I t) (hmon : ∀ Q ∈ t, IsMonomialIdeal Q) :
    (t : Set (Ideal (MvPolynomial V K))) = IrreduciblePureFactors I :=
  irredPurePowerDecomp_eq_irreduciblePureFactors ht.1
    (fun Q hQ ↦ isMonomialIdeal_infIrred_iff_exists_purePowerIdeal.mp ⟨hmon Q hQ, ht.2.1 hQ⟩)
    (fun _ hQ ↦ ht.2.2 hQ)

/-- **Uniqueness of monomial minimal irreducible decompositions.** Over an integral domain `K` and
finite variable set `V`, any two minimal irreducible decompositions of `I` whose components are
monomial ideals coincide as finite sets. -/
theorem monomial_isMinimalIrreducibleDecomposition_unique {V K : Type*} [CommRing K] [IsDomain K]
    [Finite V] {I : Ideal (MvPolynomial V K)} {t₁ t₂ : Finset (Ideal (MvPolynomial V K))}
    (ht₁ : IsMinimalIrreducibleDecomposition I t₁) (hmon₁ : ∀ Q ∈ t₁, IsMonomialIdeal Q)
    (ht₂ : IsMinimalIrreducibleDecomposition I t₂) (hmon₂ : ∀ Q ∈ t₂, IsMonomialIdeal Q) :
    t₁ = t₂ :=
  Finset.coe_inj.mp
    ((eq_irreduciblePureFactors_of_isMinimalIrreducibleDecomposition ht₁ hmon₁).trans
      (eq_irreduciblePureFactors_of_isMinimalIrreducibleDecomposition ht₂ hmon₂).symm)

/-- Existential irredundant pure-power decomposition realized on `IrreduciblePureFactors I`. -/
theorem exists_irredundant_purePower_decomposition {V K : Type*} [CommSemiring K] [Nontrivial K]
    [Finite V] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    ∃ s : Finset (Ideal (MvPolynomial V K)), s.inf id = I ∧
      (∀ Q ∈ s, ∃ a : V →₀ ℕ, Q = purePowerIdeal K a) ∧
      (∀ Q ∈ s, ¬ (s.erase Q).inf id ≤ Q) ∧ (s : Set _) = IrreduciblePureFactors I := by
  classical
  by_cases htop : I = ⊤
  · subst htop
    refine ⟨∅, by simp, by simp, by simp, ?_⟩
    ext Q; simp only [Finset.coe_empty, Set.mem_empty_iff_false, mem_irreduciblePureFactors_iff,
      false_iff]
    rintro ⟨⟨⟨a, rfl⟩, hle⟩, _⟩; exact purePowerIdeal_ne_top K a (top_unique hle)
  obtain ⟨s₀, _, hs₀⟩ := hI.exists_finset_inf_purePowerIdeal htop
  let s₁ := s₀.image (purePowerIdeal K)
  have hs₁_inf : s₁.inf id = I := by rw [hs₀, Finset.inf_image]; rfl
  have hs₁_pure : ∀ Q ∈ s₁, ∃ a : V →₀ ℕ, Q = purePowerIdeal K a := fun Q hQ ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hQ; exact ⟨a, rfl⟩
  have hred : ∀ s : Finset (Ideal (MvPolynomial V K)),
      s.inf id = I → (∀ Q ∈ s, ∃ a : V →₀ ℕ, Q = purePowerIdeal K a) →
      ∃ t : Finset (Ideal (MvPolynomial V K)), t.inf id = I ∧
        (∀ Q ∈ t, ∃ a : V →₀ ℕ, Q = purePowerIdeal K a) ∧
        (∀ Q ∈ t, ¬ (t.erase Q).inf id ≤ Q) := by
    intro s
    induction s using Finset.eraseInduction with
    | H s ih =>
      intro hs_inf hs_pure
      by_cases hmin : ∀ Q ∈ s, ¬ (s.erase Q).inf id ≤ Q
      · exact ⟨s, hs_inf, hs_pure, hmin⟩
      · push Not at hmin; obtain ⟨Q, hQs, hQle⟩ := hmin
        have herase_inf : (s.erase Q).inf id = I := by
          rw [← Finset.insert_erase hQs, Finset.inf_insert, id_eq] at hs_inf
          rw [← hs_inf]; exact le_antisymm (le_inf hQle le_rfl) inf_le_right
        exact ih Q hQs herase_inf fun Q' hQ' ↦ hs_pure Q' (Finset.erase_subset Q s hQ')
  obtain ⟨t, ht_inf, ht_pure, ht_min⟩ := hred s₁ hs₁_inf hs₁_pure
  exact ⟨t, ht_inf, ht_pure, ht_min,
    irredPurePowerDecomp_eq_irreduciblePureFactors ht_inf ht_pure ht_min⟩

end MaximalStandardMonomials

/-! ### 3. Slice-algorithm map and bijection -/

section SliceBijection

/-- Uniform exponent vector `(t, ..., t)` on a finite variable type `V`. -/
noncomputable def uniformBound {V : Type*} [Finite V] (t : ℕ) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ ↦ t)

/-- Definitional unfolding of `uniformBound`. -/
lemma uniformBound_def {V : Type*} [Finite V] (t : ℕ) :
    uniformBound (V := V) t = Finsupp.equivFunOnFinite.symm (fun _ ↦ t) := rfl

/-- Coordinatewise evaluation of `uniformBound`. -/
@[simp, grind =] lemma uniformBound_apply {V : Type*} [Finite V] (t : ℕ) (i : V) :
    uniformBound t i = t := rfl

/-- Exponent map associated to the slice-algorithm bijection: coordinate `i` maps to `e i + 1`
when `e i + 1 < t`, and `0` otherwise. -/
noncomputable def msmToPureExp {V : Type*} [Finite V] (t : ℕ) (e : V →₀ ℕ) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ if e i + 1 < t then e i + 1 else 0)

/-- Definitional unfolding of `msmToPureExp`. -/
lemma msmToPureExp_def {V : Type*} [Finite V] (t : ℕ) (e : V →₀ ℕ) :
    msmToPureExp t e =
      Finsupp.equivFunOnFinite.symm (fun i ↦ if e i + 1 < t then e i + 1 else 0) := rfl

/-- Coordinatewise evaluation of `msmToPureExp`. -/
@[simp, grind =] lemma msmToPureExp_apply {V : Type*} [Finite V] (t : ℕ) (e : V →₀ ℕ) (i : V) :
    msmToPureExp t e i = if e i + 1 < t then e i + 1 else 0 := rfl

/-- Ideal map of the slice algorithm: `purePowerIdeal K (msmToPureExp t e)`. -/
noncomputable def msmToPureIdeal {V : Type*} (K : Type*) [CommSemiring K] [Finite V]
    (t : ℕ) (e : V →₀ ℕ) : Ideal (MvPolynomial V K) :=
  purePowerIdeal K (msmToPureExp t e)

/-- Definitional unfolding of `msmToPureIdeal`. -/
lemma msmToPureIdeal_def {V : Type*} (K : Type*) [CommSemiring K] [Finite V]
    (t : ℕ) (e : V →₀ ℕ) :
    msmToPureIdeal K t e = purePowerIdeal K (msmToPureExp t e) := rfl

private lemma lt_of_notMem_uniformBound {V K : Type*} [CommSemiring K] [Nontrivial K] [Finite V]
    {I : Ideal (MvPolynomial V K)} {t : ℕ} (ht_pos : 0 < t) {e : V →₀ ℕ}
    (he : monomial e (1 : K) ∉ I ⊔ purePowerIdeal K (uniformBound t)) (i : V) : e i < t := by
  by_contra! hge
  apply he
  refine Ideal.mem_sup_right ?_
  rw [← mem_monomialUpperSet_iff, mem_monomialUpperSet_purePowerIdeal_iff]
  have ht0 : uniformBound t i ≠ 0 := by rw [uniformBound_apply]; omega
  exact ⟨i, Finsupp.mem_support_iff.mpr ht0, by simpa using hge⟩

private lemma mem_irreduciblePureFactors_msmToPureIdeal {V K : Type*} [CommSemiring K]
    [Nontrivial K] [Finite V] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    {t : ℕ} (ht_pos : 0 < t) (ht : ∀ b ∈ minimalMonomialExponents I, ∀ i, b i < t)
    {e : V →₀ ℕ} (he : e ∈ msm (I ⊔ purePowerIdeal K (uniformBound t))) :
    msmToPureIdeal K t e ∈ IrreduciblePureFactors I := by
  obtain ⟨he_not, he_succ⟩ := mem_msm_iff.mp he
  have he_lt : ∀ i, e i < t := lt_of_notMem_uniformBound ht_pos he_not
  have hle_Q : I ≤ msmToPureIdeal K t e := by
    rw [hI.eq_span_minimalMonomialExponents, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    by_contra hb_not
    have hbe : b ≤ e := fun i ↦ by
      by_cases hlt : e i + 1 < t
      · by_contra! hgt
        apply hb_not
        rw [SetLike.mem_coe, msmToPureIdeal_def, monomial_one_mem_purePowerIdeal_iff]
        have hpos : msmToPureExp t e i ≠ 0 := by
          rw [msmToPureExp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; omega
        refine ⟨i, Finsupp.mem_support_iff.mpr hpos, ?_⟩
        rw [msmToPureExp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; omega
      · have := ht b hb i; omega
    exact he_not (Ideal.mem_sup_left (monomial_one_mem_of_le hbe hb.prop))
  refine ⟨⟨⟨msmToPureExp t e, rfl⟩, hle_Q⟩, fun J ⟨⟨c, hc⟩, hIJ⟩ hJQ ↦ ?_⟩
  subst hc
  refine purePowerIdeal_le_purePowerIdeal_iff.mpr fun i hi ↦ ?_
  have hci_cond := purePowerIdeal_le_purePowerIdeal_iff.mp hJQ
  have hlt_i : e i + 1 < t := by
    by_contra hnot
    rw [msmToPureExp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hi
    exact hi rfl
  have hdei : msmToPureExp t e i = e i + 1 := by simp [msmToPureExp_apply, hlt_i]
  have hsucc_mem : monomial (e + Finsupp.single i 1) (1 : K) ∈ I := by
    have hsup := he_succ i
    rw [hI.monomial_mem_sup_iff (isMonomialIdeal_purePowerIdeal K (uniformBound t))] at hsup
    rcases hsup with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨j, _, hle_j⟩ := monomial_one_mem_purePowerIdeal_iff.mp h2
      rw [uniformBound_apply] at hle_j
      by_cases hji : j = i
      · subst hji; rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle_j; omega
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero] at hle_j
        exact absurd hle_j (not_le_of_gt (he_lt j))
  obtain ⟨j, hj, hle_j⟩ := monomial_one_mem_purePowerIdeal_iff.mp (hIJ hsucc_mem)
  have hcj_ne : c j ≠ 0 := Finsupp.mem_support_iff.mp hj
  obtain ⟨hdj_ne, _⟩ := hci_cond j hcj_ne
  have hji : j = i := by
    by_contra hne
    have hlt_j : e j + 1 < t := by
      by_contra hnot
      rw [msmToPureExp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hdj_ne
      exact hdj_ne rfl
    have hdej : msmToPureExp t e j = e j + 1 := by simp [msmToPureExp_apply, hlt_j]
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero] at hle_j; omega
  subst hji; rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle_j
  exact ⟨hcj_ne, by omega⟩

private lemma exists_msm_of_mem_irreduciblePureFactors {V K : Type*} [CommSemiring K] [Nontrivial K]
    [Finite V] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {t : ℕ} (ht_pos : 0 < t)
    (ht : ∀ b ∈ minimalMonomialExponents I, ∀ i, b i < t)
    {Q : Ideal (MvPolynomial V K)} (hQ : Q ∈ IrreduciblePureFactors I) :
    ∃ e ∈ msm (I ⊔ purePowerIdeal K (uniformBound t)), msmToPureIdeal K t e = Q := by
  classical
  obtain ⟨⟨⟨d, rfl⟩, hIQ⟩, hmin⟩ := hQ
  have hd_lt : ∀ i : V, d i < t := fun i ↦ by
    by_contra! hge
    let d' : V →₀ ℕ := d.update i 0
    have hId' : I ≤ purePowerIdeal K d' := by
      rw [hI.eq_span_minimalMonomialExponents, Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨j, hj, hle_j⟩ := monomial_one_mem_purePowerIdeal_iff.mp (hIQ hb.prop)
      have hji : j ≠ i := fun heq ↦ by subst heq; have := ht b hb j; omega
      rw [SetLike.mem_coe, monomial_one_mem_purePowerIdeal_iff]
      refine ⟨j, Finsupp.mem_support_iff.mpr ?_, ?_⟩
      · dsimp only [d']; rw [Finsupp.update_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        exact Finsupp.mem_support_iff.mp hj
      · dsimp only [d']; rw [Finsupp.update_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        exact hle_j
    have hd'_le : purePowerIdeal K d' ≤ purePowerIdeal K d :=
      purePowerIdeal_le_purePowerIdeal_iff.mpr fun j hj ↦ by
        dsimp only [d'] at hj ⊢; rw [Finsupp.update_apply] at hj ⊢
        split_ifs at hj ⊢ with hji
        · exact absurd rfl hj
        · exact ⟨hj, le_rfl⟩
    have hcond := purePowerIdeal_le_purePowerIdeal_iff.mp
      (hmin ⟨⟨d', rfl⟩, hId'⟩ hd'_le) i (by omega)
    dsimp only [d'] at hcond
    simp only [Finsupp.update_apply, ↓reduceIte] at hcond
    exact hcond.1 rfl
  let e : V →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ if d i = 0 then t - 1 else d i - 1)
  have he_apply (i : V) : e i = if d i = 0 then t - 1 else d i - 1 := rfl
  have he_exp : msmToPureExp t e = d := by
    ext i; rw [msmToPureExp_apply, he_apply]; have := hd_lt i; split_ifs <;> omega
  have he_not_sup : monomial e (1 : K) ∉ I ⊔ purePowerIdeal K (uniformBound t) := by
    rw [hI.monomial_mem_sup_iff (isMonomialIdeal_purePowerIdeal K (uniformBound t))]
    rintro (h1 | h2)
    · obtain ⟨i, hi, hle_i⟩ := monomial_one_mem_purePowerIdeal_iff.mp (hIQ h1)
      have hdi_pos : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
      rw [he_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hdi_pos] at hle_i; omega
    · obtain ⟨i, _, hle_i⟩ := monomial_one_mem_purePowerIdeal_iff.mp h2
      rw [uniformBound_apply, he_apply] at hle_i; have := hd_lt i; split_ifs at hle_i <;> omega
  have he_succ (i : V) :
      monomial (e + Finsupp.single i 1) (1 : K) ∈ I ⊔ purePowerIdeal K (uniformBound t) := by
    by_cases hdi : d i = 0
    · refine Ideal.mem_sup_right ?_
      rw [← mem_monomialUpperSet_iff, mem_monomialUpperSet_purePowerIdeal_iff]
      refine ⟨i, Finsupp.mem_support_iff.mpr (by rw [uniformBound_apply]; omega), ?_⟩
      rw [uniformBound_apply, Finsupp.add_apply, Finsupp.single_eq_same, he_apply]
      simp only [hdi, ↓reduceIte]; omega
    · refine Ideal.mem_sup_left ?_
      by_contra hnot
      let d' : V →₀ ℕ := d.update i (d i + 1)
      have hId' : I ≤ purePowerIdeal K d' := by
        rw [hI.eq_span_minimalMonomialExponents, Ideal.span_le]
        rintro _ ⟨b, hb, rfl⟩
        have hnot_le : ¬ ∀ k : V, b k ≤ (e + Finsupp.single i 1 : V →₀ ℕ) k := fun hle ↦
          hnot (monomial_one_mem_of_le hle hb.prop)
        push Not at hnot_le
        obtain ⟨k, hlt⟩ := hnot_le
        rw [Finsupp.add_apply, he_apply] at hlt
        have hbk := ht b hb k
        have hdk_ne : d k ≠ 0 := fun hdk0 ↦ by
          simp only [hdk0, ↓reduceIte] at hlt; omega
        rw [SetLike.mem_coe, monomial_one_mem_purePowerIdeal_iff]
        refine ⟨k, Finsupp.mem_support_iff.mpr ?_, ?_⟩
        · dsimp only [d']; rw [Finsupp.update_apply]; split_ifs <;> [omega; exact hdk_ne]
        · dsimp only [d']; rw [Finsupp.update_apply]
          simp only [hdk_ne, ↓reduceIte] at hlt
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte]; rw [Finsupp.single_eq_same] at hlt; omega
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hki]
            rw [Finsupp.single_eq_of_ne hki, add_zero] at hlt; omega
      have hd'_le : purePowerIdeal K d' ≤ purePowerIdeal K d :=
        purePowerIdeal_le_purePowerIdeal_iff.mpr fun j hj ↦ by
          dsimp only [d'] at hj ⊢; rw [Finsupp.update_apply] at hj ⊢
          split_ifs at hj ⊢ with hji
          · subst hji; exact ⟨hdi, Nat.le_succ _⟩
          · exact ⟨hj, le_rfl⟩
      have hcond := purePowerIdeal_le_purePowerIdeal_iff.mp
        (hmin ⟨⟨d', rfl⟩, hId'⟩ hd'_le) i hdi
      dsimp only [d'] at hcond
      simp only [Finsupp.update_apply, ↓reduceIte] at hcond
      omega
  exact ⟨e, mem_msm_iff.mpr ⟨he_not_sup, he_succ⟩, by rw [msmToPureIdeal_def, he_exp]⟩

/-- **Slice-algorithm bijection.** For a monomial ideal `I` and an integer `t > 0` strictly
exceeding every exponent in `minimalMonomialExponents I`, `msmToPureIdeal K t` restricts to a
bijection from `msm (I ⊔ purePowerIdeal K (uniformBound t))` onto `IrreduciblePureFactors I`. -/
theorem bijOn_msmToPureIdeal_msm {V K : Type*} [CommSemiring K] [Nontrivial K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {t : ℕ} (ht_pos : 0 < t)
    (ht : ∀ b ∈ minimalMonomialExponents I, ∀ i, b i < t) :
    Set.BijOn (msmToPureIdeal K t)
      (msm (I ⊔ purePowerIdeal K (uniformBound t))) (IrreduciblePureFactors I) := by
  refine ⟨fun e he ↦ mem_irreduciblePureFactors_msmToPureIdeal hI ht_pos ht he,
    fun e₁ he₁ e₂ he₂ heq ↦ ?_,
    fun Q hQ ↦ exists_msm_of_mem_irreduciblePureFactors hI ht_pos ht hQ⟩
  have h1 := lt_of_notMem_uniformBound ht_pos he₁.1
  have h2 := lt_of_notMem_uniformBound ht_pos he₂.1
  have hexp : msmToPureExp t e₁ = msmToPureExp t e₂ := purePowerIdeal_inj.mp heq
  ext i
  have hi := congrArg (· i) hexp
  rw [msmToPureExp_apply, msmToPureExp_apply] at hi
  have h1i := h1 i; have h2i := h2 i
  split_ifs at hi <;> omega

/-- **Slice-algorithm intersection formula.** For any monomial ideal `I` and `t > 0` strictly
exceeding every minimal generator exponent, `I` equals the intersection of `msmToPureIdeal K t m`
over `m ∈ msm (I ⊔ purePowerIdeal K (uniformBound t))`. -/
theorem eq_iInf_msmToPureIdeal_msm {V K : Type*} [CommSemiring K] [Nontrivial K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {t : ℕ} (ht_pos : 0 < t)
    (ht : ∀ b ∈ minimalMonomialExponents I, ∀ i, b i < t) :
    I = ⨅ m ∈ msm (I ⊔ purePowerIdeal K (uniformBound t)), msmToPureIdeal K t m := by
  obtain ⟨s, hs_inf, _, _, hs_set⟩ := exists_irredundant_purePower_decomposition hI
  refine le_antisymm (le_iInf₂ fun e he ↦ ?_) ?_
  · exact (mem_irreduciblePureFactors_msmToPureIdeal hI ht_pos ht he).1.2
  · refine (Finset.le_inf fun Q hQs ↦ ?_).trans_eq hs_inf
    have hQ : Q ∈ IrreduciblePureFactors I := hs_set ▸ Finset.mem_coe.mpr hQs
    obtain ⟨e, he, hQe⟩ := exists_msm_of_mem_irreduciblePureFactors hI ht_pos ht hQ
    exact (iInf_le_of_le e (iInf_le _ he)).trans_eq hQe

/-- **Maximal standard monomial theorem.** For a monomial ideal `I` and `t > 0` strictly exceeding
every minimal monomial exponent of `I`, `msmToPureIdeal K t` restricts to a bijection from
`msm (I ⊔ purePowerIdeal K (uniformBound t))` onto `IrreduciblePureFactors I` whose image
intersects to `I`. -/
theorem msm_bijection {V K : Type*} [CommSemiring K] [Nontrivial K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {t : ℕ} (ht_pos : 0 < t)
    (ht : ∀ b ∈ minimalMonomialExponents I, ∀ i, b i < t) :
    Set.BijOn (msmToPureIdeal K t)
      (msm (I ⊔ purePowerIdeal K (uniformBound t))) (IrreduciblePureFactors I) ∧
      I = ⨅ m ∈ msm (I ⊔ purePowerIdeal K (uniformBound t)), msmToPureIdeal K t m :=
  ⟨bijOn_msmToPureIdeal_msm hI ht_pos ht, eq_iInf_msmToPureIdeal_msm hI ht_pos ht⟩

/-- **Maximal standard monomial bijection from coordinate degree bounds.** Over a finite nonempty
variable set `V` and nontrivial `K`, if `I` is a monomial ideal and `t` strictly exceeds
`iDegree I i` for every `i : V`, then `msmToPureIdeal K t` maps
`msm (I ⊔ purePowerIdeal K (uniformBound t))` bijectively onto `IrreduciblePureFactors I` and
their intersection equals `I`. -/
theorem msm_bijection_of_iDegree_lt {V K : Type*} [CommSemiring K] [Nontrivial K] [Finite V]
    [Nonempty V] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {t : ℕ}
    (ht : ∀ i : V, iDegree I i < t) :
    Set.BijOn (msmToPureIdeal K t)
      (msm (I ⊔ purePowerIdeal K (uniformBound t))) (IrreduciblePureFactors I) ∧
      I = ⨅ m ∈ msm (I ⊔ purePowerIdeal K (uniformBound t)), msmToPureIdeal K t m := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have ht_pos : 0 < t := (Nat.zero_le (iDegree I i₀)).trans_lt (ht i₀)
  exact msm_bijection hI ht_pos fun b hb i ↦
    (le_iDegree_of_mem_minimalMonomialExponents hb i).trans_lt (ht i)

end SliceBijection

/-! ### 4. Worked maximal-standard-monomial example -/

section SliceExample

/-- Worked maximal-standard-monomial calculation in `K[x, y]` over any field `K`:
for `I = ⟨x^2, x y⟩` and `t = 3`, `I ⊔ ⟨x^3, y^3⟩ = ⟨x^2, x y, y^3⟩`, its maximal standard
monomials are `{x, y^2}`, mapping to `{⟨x^2, y⟩, ⟨x⟩}`, giving a minimal irreducible
decomposition `I = ⟨x^2, y⟩ ⊓ ⟨x⟩`. -/
theorem exm_msm (K : Type*) [Field K] :
    let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X 0 ^ 2, X 0 * X 1}
    I ⊔ Ideal.span {X 0 ^ 3, X 1 ^ 3} = Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 3} ∧
      msm (I ⊔ purePowerIdeal K (uniformBound 3)) =
        {Finsupp.single (0 : Fin 2) 1, Finsupp.single (1 : Fin 2) 2} ∧
      msmToPureIdeal K 3 (Finsupp.single (0 : Fin 2) 1) = Ideal.span {X 0 ^ 2, X 1} ∧
      msmToPureIdeal K 3 (Finsupp.single (1 : Fin 2) 2) = Ideal.span {X 0} ∧
      I = Ideal.span {X 0 ^ 2, X 1} ⊓ Ideal.span {X 0} ∧
      IsMinimalIrreducibleDecomposition I {Ideal.span {X 0 ^ 2, X 1}, Ideal.span {X 0}} := by
  classical
  intro I
  have hI_eq : I = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec2 2 0, vec2 1 1}) :=
    span_two_eq_monomial_image
      (by simpa [vec2] using (monomial_vec2_one (K := K) 2 0).symm)
      (by simpa [vec2] using (monomial_vec2_one (K := K) 1 1).symm)
  have hI_mon : IsMonomialIdeal I := hI_eq ▸ isMonomialIdeal_span_monomial_image _
  have hub_eq : uniformBound (V := Fin 2) 3 = vec2 3 3 := by
    ext i; fin_cases i <;> simp [vec2]
  have hpur_eq : purePowerIdeal K (uniformBound (V := Fin 2) 3) =
      Ideal.span {X 0 ^ 3, X 1 ^ 3} := by
    rw [hub_eq, vec2]
    exact purePowerIdeal_single_add_single (by decide : (0 : Fin 2) ≠ 1) (by decide) (by decide)
  have hB_mon :
      IsMonomialIdeal (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 3, X 1 ^ 3}) :=
    hpur_eq ▸ isMonomialIdeal_purePowerIdeal K _
  have hJ_eq : Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2, X 0 * X 1, X 1 ^ 3} =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : K)) ''
        {vec2 2 0, vec2 1 1, vec2 0 3}) :=
    span_three_eq_monomial_image
      (by simpa [vec2] using (monomial_vec2_one (K := K) 2 0).symm)
      (by simpa [vec2] using (monomial_vec2_one (K := K) 1 1).symm)
      (by simpa [vec2] using (monomial_vec2_one (K := K) 0 3).symm)
  have hJ_mon : IsMonomialIdeal
      (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2, X 0 * X 1, X 1 ^ 3}) :=
    hJ_eq ▸ isMonomialIdeal_span_monomial_image _
  have hsup_eq : I ⊔ Ideal.span {X 0 ^ 3, X 1 ^ 3} =
      Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 3} := by
    refine ((hI_mon.sup hB_mon).ext_iff hJ_mon).mpr fun β ↦ ?_
    rw [hI_mon.monomial_mem_sup_iff hB_mon, hI_eq, ← hpur_eq, hub_eq, mem_purePowerIdeal_vec2_iff,
      hJ_eq, monomial_one_mem_span_monomial_image_iff, monomial_one_mem_span_monomial_image_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec2_le_iff]
    omega
  have hJ_mem (m : Fin 2 →₀ ℕ) :
      monomial m (1 : K) ∈
        Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2, X 0 * X 1, X 1 ^ 3} ↔
        2 ≤ m 0 ∨ (1 ≤ m 0 ∧ 1 ≤ m 1) ∨ 3 ≤ m 1 := by
    rw [hJ_eq, monomial_one_mem_span_monomial_image_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec2_le_iff, Nat.zero_le, and_true, true_and]
  have hmsm_eq :
      msm (I ⊔ purePowerIdeal K (uniformBound 3)) =
        {Finsupp.single (0 : Fin 2) 1, Finsupp.single (1 : Fin 2) 2} := by
    rw [hpur_eq, hsup_eq]
    ext m
    rw [mem_msm_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm_not, hm_succ⟩
      rw [hJ_mem] at hm_not
      have h0 := hm_succ 0
      have h1 := hm_succ 1
      rw [hJ_mem] at h0 h1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero] at h0 h1
      have hcases : (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 2) := by omega
      rcases hcases with ⟨hm0, hm1⟩ | ⟨hm0, hm1⟩
      · left; ext i; fin_cases i <;> simp [hm0, hm1]
      · right; ext i; fin_cases i <;> simp [hm0, hm1]
    · rintro (rfl | rfl)
      · refine ⟨?_, fun i ↦ ?_⟩
        · rw [hJ_mem]; simp
        · rw [hJ_mem]; fin_cases i <;> simp
      · refine ⟨?_, fun i ↦ ?_⟩
        · rw [hJ_mem]; simp
        · rw [hJ_mem]; fin_cases i <;> simp
  have hQ1_pure : Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2, X 1} =
      purePowerIdeal K (vec2 2 1) := by
    rw [vec2, purePowerIdeal_single_add_single (by decide : (0 : Fin 2) ≠ 1) (by decide)
      (by decide), pow_one]
  have hQ2_pure : Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K)} =
      purePowerIdeal K (vec2 1 0) := by
    rw [vec2, Finsupp.single_zero, add_zero, purePowerIdeal_single 0 (by decide), pow_one]
  have hmap1 :
      msmToPureIdeal K 3 (Finsupp.single (0 : Fin 2) 1) = Ideal.span {X 0 ^ 2, X 1} := by
    have hexp : msmToPureExp 3 (Finsupp.single (0 : Fin 2) 1) = vec2 2 1 := by
      ext i; fin_cases i <;> simp [vec2]
    rw [msmToPureIdeal_def, hexp, hQ1_pure]
  have hmap2 : msmToPureIdeal K 3 (Finsupp.single (1 : Fin 2) 2) = Ideal.span {X 0} := by
    have hexp : msmToPureExp 3 (Finsupp.single (1 : Fin 2) 2) = vec2 1 0 := by
      ext i; fin_cases i <;> simp [vec2]
    rw [msmToPureIdeal_def, hexp, hQ2_pure]
  have hI_inf : I = Ideal.span {X 0 ^ 2, X 1} ⊓ Ideal.span {X 0} := by
    have hQ1_mon :
        IsMonomialIdeal (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2, X 1}) :=
      hQ1_pure ▸ isMonomialIdeal_purePowerIdeal K _
    have hQ2_mon : IsMonomialIdeal (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K)}) :=
      hQ2_pure ▸ isMonomialIdeal_purePowerIdeal K _
    refine (hI_mon.ext_iff (hQ1_mon.inf hQ2_mon)).mpr fun β ↦ ?_
    rw [Submodule.mem_inf, hI_eq, monomial_one_mem_span_monomial_image_iff, hQ1_pure, hQ2_pure,
      mem_purePowerIdeal_vec2_iff, mem_purePowerIdeal_vec2_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec2_le_iff]
    omega
  have hX0_not_Q1 : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∉
      Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2, X 1} := by
    rw [hQ1_pure, X, mem_purePowerIdeal_vec2_iff]
    simp
  have hX1_not_Q2 : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ∉
      Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K)} := by
    rw [hQ2_pure, X, mem_purePowerIdeal_vec2_iff]
    simp
  have hne_Q :
      (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2, X 1} :
          Ideal (MvPolynomial (Fin 2) K)) ≠
        Ideal.span {X 0} :=
    fun heq ↦ hX0_not_Q1 (heq ▸ Ideal.subset_span (Set.mem_singleton _))
  have hirr : IsMinimalIrreducibleDecomposition I
      {Ideal.span {X 0 ^ 2, X 1}, Ideal.span {X 0}} := by
    refine isMinimalIrreducibleDecomposition_iff.mpr ⟨?_, ?_, ?_⟩
    · simp only [Finset.inf_insert, Finset.inf_singleton, id_eq, ← hI_inf]
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · exact hQ1_pure ▸ infIrred_purePowerIdeal _
      · rw [Finset.mem_singleton.mp hQ', hQ2_pure]
        exact infIrred_purePowerIdeal _
    · intro Q hQ hle
      rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · rw [Finset.erase_insert (Finset.notMem_singleton.mpr hne_Q), Finset.inf_singleton,
          id_eq] at hle
        exact hX0_not_Q1 (hle (Ideal.subset_span (Set.mem_singleton _)))
      · rw [Finset.mem_singleton.mp hQ', Finset.erase_insert_of_ne hne_Q, Finset.erase_singleton,
          Finset.insert_empty, Finset.inf_singleton, id_eq] at hle
        exact hX1_not_Q2 (hle (Ideal.subset_span (Or.inr rfl)))
  exact ⟨hsup_eq, hmsm_eq, hmap1, hmap2, hI_inf, hirr⟩

end SliceExample

end Papers.arxiv_2609_25409

end
