module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Papers.arxiv_2606_03429.FourierAnalysis
public import Papers.arxiv_2606_03429.MCMClasses
public import Papers.arxiv_2606_03429.ModelSymmetries
public import TauCeti.Probability.Distributions.Dirichlet.Density
import Mathlib.Combinatorics.Enumerative.Bell

/-!
# Factorization, Preferred-Basis Counting, and Simplex Parametrization of MCMs

This module formalizes Section 5.3 (`Ppty:Factorization`, `Ppty:ICC:re-parametrization`, Eqs.
`eq:factorization`–`eq:ICC_PDF`, and the Bell-number preferred-basis count
$\mathcal{N}_{\mathrm{MCM}^*}(n)$) and Appendix D.4–D.5 (`app:ICC:notation`,
`app:equivalent-param`, Eqs. `app:def:ICC`–`app:eq:ICC_PDF`) of Aaron De Clercq, Merijn Moody,
and Clélia de Mulatier, *"Modeling Discrete Data with High-Order Vector Potts Models"*
(`arXiv:2606.03429v1`).

## Main declarations

* `FixedBasisMCM`, `fixedBasisMCMToMCM`, `fixedBasisMCMToMCM_isMCM`,
  `fixedBasisMCMToMCM_injective`, `card_fixedBasisMCM_eq`: MCMs sharing a fixed preferred basis
  correspond bijectively to set partitions of subsets of $\{1, \dots, n\}$, giving the
  $q$-independent count $\mathcal{N}_{\mathrm{MCM}^*}(n) = \sum_{r=0}^n \binom{n}{r} B_r = B_{n+1}$.
* `coordRestrict`, `coordEmbed`, `subModelParam`, `realEnergy_completeBlock_eq`,
  `realPartitionFunction_completeBlock_union_eq`, `realSpinModelProb_completeBlock_union_eq`:
  coordinate restriction $\boldsymbol{B}_A(\boldsymbol{\alpha})$ to a subset $A \subseteq
  \mathrm{Fin}\,n$, sub-model parameter projection, and exact factorization of energies, partition
  functions, and model probabilities over disjoint coordinate blocks.
* `preferredBasis_mcm_prob_factorization`: `Ppty:Factorization` (Eqs. `eq:factorization`,
  `eq:factorization:2`), proving that in any preferred basis $T$ of an MCM $\mathcal{M} =
  \bigcup_{C \in \mathrm{parts}} C$ of total rank $r$,
  $p(\boldsymbol{\alpha} \mid \boldsymbol{g}, \mathcal{M}) = q^{-(n - r)}
  \prod_{C \in \mathrm{parts}} p_C(\boldsymbol{B}_C(\boldsymbol{\alpha}) \mid
  \boldsymbol{g}'_C, \mathcal{M}'_C)$.
* `iccProb`, `iccProb_apply_zero`, `iccProb_apply_of_ne`, `iccProb_eq_sum_delta`,
  `iccProb_pos`, `sum_iccProb`, `iccParamSet`, `iccParamToChart`, `iccChartToParam`,
  `iccParamEquivChart`: `Ppty:ICC:re-parametrization` (Eqs. `eq:ICC_PDF`,
  `app:def:ICC`–`app:eq:ICC_PDF`), establishing the state-probability re-parametrization on
  `TauCeti.Probability.dirichletChartRegion` and the exact Fourier–Dirichlet bijection between
  $(q^r - 1)$ conjugate-symmetric interaction parameters $\boldsymbol{g}$ and $(q^r - 1)$ positive
  simplex coordinates $\boldsymbol{\eta}$.

## Source correspondence

* Section 5.3 (`Ppty:Factorization`, `eq:factorization`, `eq:factorization:2`):
  `coordRestrict`, `coordEmbed`, `subModelParam`, `realSpinModelProb_completeBlock_union_eq`,
  `preferredBasis_mcm_prob_factorization`.
* Section 5.3 (`Ppty:ICC:re-parametrization`, `eq:ICC_PDF`, Eq. `(674)`) & Appendix D.5
  (`app:def:ICC`, `eq:normalisation`, `app:eq:ICC_PDF`):
  `iccProb`, `iccProb_eq_sum_delta`, `iccParamEquivChart`, `FixedBasisMCM`, `card_fixedBasisMCM_eq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open TauCeti.Probability

namespace Papers.arxiv_2606_03429

/-! ### Section 5.3: Counting MCMs in a fixed preferred basis (`MCM*`) -/

/-- The type of MCMs factorizing in a fixed preferred spin basis of $n$ variables (Section 5.3,
Eq. `(674)`): specified by choosing a subset $S \subseteq \mathrm{Fin}\,n$ of active basis
variables and a `Finpartition S` into nonempty disjoint ICC coordinate blocks. -/
abbrev FixedBasisMCM (n : ℕ) : Type := Σ S : Finset (Fin n), Finpartition S

/-- Realization of a `FixedBasisMCM n` as an operator-set MCM in `InteractionVec q n` with respect
to the standard preferred basis. -/
def fixedBasisMCMToMCM (q : ℕ) [NeZero q] {n : ℕ} (P : FixedBasisMCM n) :
    Finset (InteractionVec q n) :=
  P.2.parts.biUnion fun A ↦ completeBlock (q := q) A

theorem fixedBasisMCMToMCM_def (q : ℕ) [NeZero q] {n : ℕ} (P : FixedBasisMCM n) :
    fixedBasisMCMToMCM q P = P.2.parts.biUnion fun A ↦ completeBlock (q := q) A := by
  rfl

/-- Every `FixedBasisMCM n` realizes a genuine MCM for any $q \ge 2$. -/
theorem fixedBasisMCMToMCM_isMCM {q n : ℕ} [NeZero q] (hq : 2 ≤ q) (P : FixedBasisMCM n) :
    IsMCM (fixedBasisMCMToMCM q P) := by
  classical
  let block : P.2.parts → Finset (Fin n) := fun A ↦ A.1
  have hdisj : (Set.univ : Set P.2.parts).PairwiseDisjoint block := by
    intro A₁ _ A₂ _ hne
    exact P.2.supIndep.pairwiseDisjoint A₁.2 A₂.2 (fun h ↦ hne (Subtype.ext h))
  have hne : ∀ A : P.2.parts, (block A).Nonempty := fun A ↦ P.2.nonempty_of_mem_parts A.2
  have hmcm := (isMCMPartition_completeBlocks (q := q) hq block hdisj hne).2.1
  rw [IsMCM_def]
  refine ⟨Finset.univ.image fun A : P.2.parts ↦ completeBlock (q := q) (block A), hmcm, ?_⟩
  ext v
  simp [fixedBasisMCMToMCM_def, block]

/-- Distinct subset partitions `FixedBasisMCM n` realize distinct MCMs in `InteractionVec q n` for
every $q \ge 2$. -/
theorem fixedBasisMCMToMCM_injective {q n : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Function.Injective (fixedBasisMCMToMCM q (n := n)) := by
  classical
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  intro ⟨S₁, P₁⟩ ⟨S₂, P₂⟩ heq
  have hmem_sing : ∀ (P : FixedBasisMCM n) (i : Fin n),
      (Pi.single i (1 : ZMod q) : InteractionVec q n) ∈ fixedBasisMCMToMCM q P ↔ i ∈ P.1 := by
    intro ⟨S, P⟩ i
    simp only [fixedBasisMCMToMCM_def, Finset.mem_biUnion, mem_completeBlock_iff]
    constructor
    · rintro ⟨A, hA, _, hsupp⟩
      exact P.le hA (hsupp i (by simp [one_ne_zero]))
    · intro hiS
      refine ⟨P.part i, P.part_mem.mpr hiS, ?_, ?_⟩
      · intro h0
        have hi0 := congrFun h0 i
        simp [one_ne_zero] at hi0
      · intro j hj
        by_cases hji : j = i
        · subst hji; exact P.mem_part hiS
        · exfalso; exact hj (Pi.single_eq_of_ne hji 1)
  have hS : S₁ = S₂ := by
    ext i
    rw [← hmem_sing ⟨S₁, P₁⟩ i, heq, hmem_sing ⟨S₂, P₂⟩ i]
  subst hS
  congr 1
  ext A
  have hmcm₁ : IsMCMPartition (P₁.parts.image fun B ↦ completeBlock (q := q) B) := by
    have hm := (isMCMPartition_completeBlocks (q := q) hq (fun B : P₁.parts ↦ B.1)
      (fun B₁ _ B₂ _ hne ↦ P₁.supIndep.pairwiseDisjoint B₁.2 B₂.2 (fun h ↦ hne (Subtype.ext h)))
      (fun B ↦ P₁.nonempty_of_mem_parts B.2)).2.1
    have himg : (Finset.univ.image fun B : P₁.parts ↦ completeBlock (q := q) B.1) =
        P₁.parts.image fun B ↦ completeBlock (q := q) B := by ext C; simp
    rwa [himg] at hm
  have hmcm₂ : IsMCMPartition (P₂.parts.image fun B ↦ completeBlock (q := q) B) := by
    have hm := (isMCMPartition_completeBlocks (q := q) hq (fun B : P₂.parts ↦ B.1)
      (fun B₁ _ B₂ _ hne ↦ P₂.supIndep.pairwiseDisjoint B₁.2 B₂.2 (fun h ↦ hne (Subtype.ext h)))
      (fun B ↦ P₂.nonempty_of_mem_parts B.2)).2.1
    have himg : (Finset.univ.image fun B : P₂.parts ↦ completeBlock (q := q) B.1) =
        P₂.parts.image fun B ↦ completeBlock (q := q) B := by ext C; simp
    rwa [himg] at hm
  have hunion : (P₁.parts.image fun B ↦ completeBlock (q := q) B).biUnion id =
      (P₂.parts.image fun B ↦ completeBlock (q := q) B).biUnion id := by
    have h1 : (P₁.parts.image fun B ↦ completeBlock (q := q) B).biUnion id =
        fixedBasisMCMToMCM q ⟨S₁, P₁⟩ := by ext v; simp [fixedBasisMCMToMCM_def]
    have h2 : (P₂.parts.image fun B ↦ completeBlock (q := q) B).biUnion id =
        fixedBasisMCMToMCM q ⟨S₁, P₂⟩ := by ext v; simp [fixedBasisMCMToMCM_def]
    rw [h1, h2, heq]
  have hparts_eq := IsMCMPartition.unique hq hmcm₁ hmcm₂ hunion
  have hrec : ∀ {B₁ B₂ : Finset (Fin n)}, B₁.Nonempty →
      completeBlock (q := q) B₁ = completeBlock (q := q) B₂ → B₁ = B₂ := by
    intro B₁ B₂ _ hB
    ext x
    have hx_iff : ∀ B : Finset (Fin n),
        (Pi.single x (1 : ZMod q) : InteractionVec q n) ∈ completeBlock (q := q) B ↔ x ∈ B := by
      intro B
      rw [mem_completeBlock_iff]
      refine ⟨fun h ↦ h.2 x (by simp [one_ne_zero]), fun hxB ↦ ⟨fun h0 ↦ ?_, fun y hy ↦ ?_⟩⟩
      · have hx0 := congrFun h0 x; simp [one_ne_zero] at hx0
      · by_cases hyx : y = x
        · subst hyx; exact hxB
        · exfalso; exact hy (Pi.single_eq_of_ne hyx 1)
    rw [← hx_iff B₁, hB, hx_iff B₂]
  constructor
  · intro hA
    have hmem : completeBlock (q := q) A ∈ P₂.parts.image (fun B ↦ completeBlock (q := q) B) := by
      rw [← hparts_eq]; exact Finset.mem_image_of_mem _ hA
    rcases Finset.mem_image.mp hmem with ⟨B, hB, hBA⟩
    exact hrec (P₁.nonempty_of_mem_parts hA) hBA.symm ▸ hB
  · intro hA
    have hmem : completeBlock (q := q) A ∈ P₁.parts.image (fun B ↦ completeBlock (q := q) B) := by
      rw [hparts_eq]; exact Finset.mem_image_of_mem _ hA
    rcases Finset.mem_image.mp hmem with ⟨B, hB, hBA⟩
    exact hrec (P₂.nonempty_of_mem_parts hA) hBA.symm ▸ hB

/-- Counting theorem for MCMs sharing a common preferred basis (Section 5.3, Eq. `(674)`):
$\mathcal{N}_{\mathrm{MCM}^*}(n) = \sum_{r=0}^n \binom{n}{r} B_r = B_{n+1}$, independent of $q$. -/
theorem card_fixedBasisMCM_eq (n : ℕ) :
    Fintype.card (FixedBasisMCM n) = ∑ r ∈ Finset.range (n + 1), n.choose r * Nat.bell r ∧
      ∑ r ∈ Finset.range (n + 1), n.choose r * Nat.bell r = Nat.bell (n + 1) := by
  classical
  have h1 : Fintype.card (FixedBasisMCM n) =
      ∑ r ∈ Finset.range (n + 1), n.choose r * Nat.bell r := by
    rw [Fintype.card_sigma]
    simp_rw [Finpartition.card_finpartition]
    have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        S.card ∈ Finset.range (n + 1) := fun S _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hfilt : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = r) =
        (Finset.univ : Finset (Fin n)).powersetCard r := by
      ext S; simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  refine ⟨h1, ?_⟩
  rw [Nat.bell_succ]
  have hrange : Finset.Iic n = Finset.range (n + 1) := by ext k; simp
  rw [hrange]
  conv_rhs => rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Nat.choose_symm hrn, Nat.sub_sub_self hrn]

/-! ### Section 5.3: Coordinate restriction and `Ppty:Factorization` -/

/-- Restriction $\boldsymbol{\alpha}_A \in (\mathbb{Z}/q\mathbb{Z})^{|A|}$ of an $n$-spin color
state $\boldsymbol{\alpha}$ to the ordered subset $A \subseteq \mathrm{Fin}\,n$ via
`A.orderEmbOfFin rfl`. -/
def coordRestrict {q n : ℕ} (A : Finset (Fin n)) (α : ColorState q n) : ColorState q A.card :=
  fun i ↦ α (A.orderEmbOfFin rfl i)

theorem coordRestrict_def {q n : ℕ} (A : Finset (Fin n)) (α : ColorState q n) :
    coordRestrict A α = fun i ↦ α (A.orderEmbOfFin rfl i) := by
  rfl

@[simp] theorem coordRestrict_apply {q n : ℕ} (A : Finset (Fin n)) (α : ColorState q n)
    (i : Fin A.card) :
    coordRestrict A α i = α (A.orderEmbOfFin rfl i) := by
  rfl

/-- Zero-padded embedding of a sub-system interaction vector $\boldsymbol{\nu} \in
(\mathbb{Z}/q\mathbb{Z})^{|A|}$ into $(\mathbb{Z}/q\mathbb{Z})^n$ supported on $A$. -/
def coordEmbed {q n : ℕ} (A : Finset (Fin n)) (ν : InteractionVec q A.card) :
    InteractionVec q n :=
  ∑ i : Fin A.card, ν i • Pi.single (A.orderEmbOfFin rfl i) 1

theorem coordEmbed_def {q n : ℕ} (A : Finset (Fin n)) (ν : InteractionVec q A.card) :
    coordEmbed A ν = ∑ i : Fin A.card, ν i • Pi.single (A.orderEmbOfFin rfl i) 1 := by
  rfl

@[simp] theorem coordEmbed_apply_orderEmb {q n : ℕ} (A : Finset (Fin n))
    (ν : InteractionVec q A.card) (i : Fin A.card) :
    coordEmbed A ν (A.orderEmbOfFin rfl i) = ν i := by
  rw [coordEmbed_def, Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : A.orderEmbOfFin rfl j ≠ A.orderEmbOfFin rfl i :=
      fun h ↦ hji ((A.orderEmbOfFin rfl).injective h)
    simp [Pi.single_eq_of_ne hne.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem coordEmbed_apply_of_notMem {q n : ℕ} (A : Finset (Fin n))
    (ν : InteractionVec q A.card) {k : Fin n} (hk : k ∉ A) :
    coordEmbed A ν k = 0 := by
  rw [coordEmbed_def, Finset.sum_apply, Finset.sum_eq_zero]
  intro i _
  have hne : k ≠ A.orderEmbOfFin rfl i := fun h ↦ hk (h ▸ A.orderEmbOfFin_mem rfl i)
  simp [Pi.single_eq_of_ne hne]

@[simp] theorem coordRestrict_coordEmbed {q n : ℕ} (A : Finset (Fin n))
    (ν : InteractionVec q A.card) :
    coordRestrict A (coordEmbed A ν) = ν := by
  ext i; simp

theorem coordEmbed_coordRestrict_of_supp {q n : ℕ} (A : Finset (Fin n))
    {μ : InteractionVec q n} (hsupp : ∀ k : Fin n, μ k ≠ 0 → k ∈ A) :
    coordEmbed A (coordRestrict A μ) = μ := by
  ext k
  by_cases hk : k ∈ A
  · have hk_range : k ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hk
    rcases hk_range with ⟨i, rfl⟩
    simp
  · rw [coordEmbed_apply_of_notMem A _ hk]
    symm
    by_contra hne
    exact hk (hsupp k hne)

theorem coordEmbed_injective {q n : ℕ} (A : Finset (Fin n)) :
    Function.Injective (coordEmbed (q := q) A) := fun ν₁ ν₂ h ↦ by
  rw [← coordRestrict_coordEmbed A ν₁, h, coordRestrict_coordEmbed]

@[simp] theorem coordEmbed_zero {q n : ℕ} (A : Finset (Fin n)) :
    coordEmbed A (0 : InteractionVec q A.card) = 0 := by
  ext k; simp [coordEmbed_def]

@[simp] theorem coordEmbed_neg {q n : ℕ} (A : Finset (Fin n)) (ν : InteractionVec q A.card) :
    coordEmbed A (-ν) = -coordEmbed A ν := by
  ext k; simp [coordEmbed_def, neg_smul, Finset.sum_neg_distrib]

theorem coordEmbed_mem_completeBlock_iff {q n : ℕ} [NeZero q] (A : Finset (Fin n))
    (ν : InteractionVec q A.card) :
    coordEmbed A ν ∈ completeBlock A ↔ ν ≠ 0 := by
  rw [mem_completeBlock_iff]
  refine ⟨fun h h0 ↦ h.1 (by rw [h0, coordEmbed_zero]), fun hν ↦ ⟨?_, ?_⟩⟩
  · intro h0; exact hν (coordEmbed_injective A (h0.trans (coordEmbed_zero A).symm))
  · intro k hk
    by_contra hkA
    exact hk (coordEmbed_apply_of_notMem A ν hkA)

@[simp] theorem colorDot_coordEmbed {q n : ℕ} (A : Finset (Fin n)) (α : ColorState q n)
    (ν : InteractionVec q A.card) :
    colorDot α (coordEmbed A ν) = colorDot (coordRestrict A α) ν := by
  rw [coordEmbed_def, colorDot_def, colorDot_def]
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (A.orderEmbOfFin rfl i)]
  · simp [coordRestrict_apply]
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem spinOp_coordEmbed {q n : ℕ} (A : Finset (Fin n)) (ν : InteractionVec q A.card)
    (α : ColorState q n) :
    spinOp (coordEmbed A ν) α = spinOp ν (coordRestrict A α) := by
  rw [spinOp_def, spinOp_def, colorDot_coordEmbed]

/-- Restriction $\boldsymbol{g}_A : (\mathbb{Z}/q\mathbb{Z})^{|A|} \to \mathbb{C}$ of a parameter
vector $\boldsymbol{g}$ to the complete sub-model on coordinates $A$ (with zero mode set to $0$). -/
def subModelParam {q n : ℕ} (A : Finset (Fin n)) (g : InteractionVec q n → ℂ) :
    InteractionVec q A.card → ℂ :=
  fun ν ↦ if ν = 0 then 0 else g (coordEmbed A ν)

theorem subModelParam_def {q n : ℕ} (A : Finset (Fin n)) (g : InteractionVec q n → ℂ) :
    subModelParam A g = fun ν ↦ if ν = 0 then 0 else g (coordEmbed A ν) := by
  rfl

theorem subModelParam_zero {q n : ℕ} (A : Finset (Fin n)) (g : InteractionVec q n → ℂ) :
    subModelParam A g 0 = 0 := by
  simp [subModelParam]

theorem IsConjugateParam.subModelParam {q n : ℕ} {g : InteractionVec q n → ℂ}
    (hg : IsConjugateParam g) (A : Finset (Fin n)) :
    IsConjugateParam (Papers.arxiv_2606_03429.subModelParam A g) := by
  rw [IsConjugateParam_def] at hg ⊢
  intro ν
  by_cases hν : ν = 0
  · subst hν; simp [Papers.arxiv_2606_03429.subModelParam]
  · have hneg : -ν ≠ 0 := neg_ne_zero.mpr hν
    simp [Papers.arxiv_2606_03429.subModelParam, hν, hneg, hg]

/-- The real energy of `completeBlock A` equals the complete sub-model energy on the restricted
coordinates `coordRestrict A α`. -/
theorem realEnergy_completeBlock_eq {q n : ℕ} [NeZero q] (A : Finset (Fin n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    realEnergy (completeBlock A) g α =
      realEnergy (Finset.univ.erase 0) (subModelParam A g) (coordRestrict A α) := by
  rw [realEnergy_def, realEnergy_def, complexEnergy_def, complexEnergy_def]
  congr 1
  symm
  refine Finset.sum_bij (fun ν _ ↦ coordEmbed A ν) ?_ ?_ ?_ ?_
  · intro ν hν
    exact (coordEmbed_mem_completeBlock_iff A ν).mpr (Finset.mem_erase.mp hν).1
  · intro ν₁ _ ν₂ _ h; exact coordEmbed_injective A h
  · intro μ hμ
    rcases (mem_completeBlock_iff A μ).mp hμ with ⟨hμ0, hsupp⟩
    refine ⟨coordRestrict A μ, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
      coordEmbed_coordRestrict_of_supp A hsupp⟩
    intro h0
    apply hμ0
    rw [← coordEmbed_coordRestrict_of_supp A hsupp, h0, coordEmbed_zero]
  · intro ν hν
    have hν0 : ν ≠ 0 := (Finset.mem_erase.mp hν).1
    simp [subModelParam, hν0]

/-- Coordinate splitting equivalence between $(\mathbb{Z}/q\mathbb{Z})^n$ and the product of block
subspaces $\prod_{i} (\mathbb{Z}/q\mathbb{Z})^{|A_i|}$ with the unmodeled complement coordinates. -/
noncomputable def disjointBlocksStateEquiv {q n : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → Finset (Fin n)) (hdisj : (Set.univ : Set ι).PairwiseDisjoint A) :
    ColorState q n ≃
      (∀ i : ι, ColorState q (A i).card) ×
        ((Finset.univ \ Finset.univ.biUnion A : Finset (Fin n)) → ZMod q) := by
  classical
  let U : Finset (Fin n) := Finset.univ.biUnion A
  let R : Finset (Fin n) := Finset.univ \ U
  let idxEquiv : ((Σ i : ι, Fin (A i).card) ⊕ R) ≃ Fin n :=
    Equiv.ofBijective
      (Sum.elim (fun p ↦ (A p.1).orderEmbOfFin rfl p.2) Subtype.val)
      ⟨by
        rintro (⟨i₁, j₁⟩ | ⟨k₁, hk₁⟩) (⟨i₂, j₂⟩ | ⟨k₂, hk₂⟩) h
        · dsimp only [Sum.elim_inl] at h
          have hm₁ : (A i₁).orderEmbOfFin rfl j₁ ∈ A i₁ := (A i₁).orderEmbOfFin_mem rfl j₁
          have hm₂ : (A i₂).orderEmbOfFin rfl j₂ ∈ A i₂ := (A i₂).orderEmbOfFin_mem rfl j₂
          have hi : i₁ = i₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne)
              hm₁ (h ▸ hm₂)
          subst hi
          have hj : j₁ = j₂ := ((A i₁).orderEmbOfFin rfl).injective h
          subst hj
          rfl
        · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
          exfalso
          have hm : k₂ ∈ U := Finset.mem_biUnion.mpr
            ⟨i₁, Finset.mem_univ i₁, h ▸ (A i₁).orderEmbOfFin_mem rfl j₁⟩
          exact (Finset.mem_sdiff.mp hk₂).2 hm
        · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
          exfalso
          have hm : k₁ ∈ U := Finset.mem_biUnion.mpr
            ⟨i₂, Finset.mem_univ i₂, h.symm ▸ (A i₂).orderEmbOfFin_mem rfl j₂⟩
          exact (Finset.mem_sdiff.mp hk₁).2 hm
        · dsimp only [Sum.elim_inr] at h
          exact congrArg Sum.inr (Subtype.ext h),
       fun k ↦ by
        by_cases hk : k ∈ U
        · rcases Finset.mem_biUnion.mp hk with ⟨i, _, hkA⟩
          have hrng : k ∈ Set.range ((A i).orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hkA
          rcases hrng with ⟨j, rfl⟩
          exact ⟨Sum.inl ⟨i, j⟩, rfl⟩
        · exact ⟨Sum.inr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩, rfl⟩⟩
  let sigmaCurry : ((Σ i : ι, Fin (A i).card) → ZMod q) ≃ (∀ i : ι, ColorState q (A i).card) :=
    { toFun := fun f i j ↦ f ⟨i, j⟩
      invFun := fun g p ↦ g p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Equiv.arrowCongr idxEquiv (Equiv.refl (ZMod q))).symm.trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr sigmaCurry (Equiv.refl _)))

@[simp] theorem disjointBlocksStateEquiv_fst {q n : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → Finset (Fin n)) (hdisj : (Set.univ : Set ι).PairwiseDisjoint A)
    (α : ColorState q n) (i : ι) :
    (disjointBlocksStateEquiv (q := q) A hdisj α).1 i = coordRestrict (A i) α := by
  ext j; rfl

/-- Partition function factorization over pairwise disjoint coordinate complete blocks. -/
theorem realPartitionFunction_completeBlock_union_eq {q n : ℕ} [NeZero q]
    {ι : Type*} [Fintype ι]
    (A : ι → Finset (Fin n)) (hdisj : (Set.univ : Set ι).PairwiseDisjoint A)
    (g : InteractionVec q n → ℂ) :
    realPartitionFunction (Finset.univ.biUnion fun i ↦ completeBlock (A i)) g =
      (q : ℝ) ^ (n - ∑ i : ι, (A i).card) *
        ∏ i : ι, realPartitionFunction (Finset.univ.erase 0) (subModelParam (A i) g) := by
  classical
  have hdisj_blk : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun i ↦ completeBlock (q := q) (A i)) := by
    intro i₁ _ i₂ _ hne_i
    rw [Function.onFun, Finset.disjoint_left]
    intro μ hμ₁ hμ₂
    rcases (mem_completeBlock_iff (A i₁) μ).mp hμ₁ with ⟨hμ0, hs₁⟩
    rcases (mem_completeBlock_iff (A i₂) μ).mp hμ₂ with ⟨_, hs₂⟩
    have hex : ∃ k : Fin n, μ k ≠ 0 := by
      by_contra hall; push Not at hall; exact hμ0 (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.disjoint_left.mp (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne_i)
      (hs₁ k hk) (hs₂ k hk)
  have henergy : ∀ α : ColorState q n,
      realEnergy (Finset.univ.biUnion fun i ↦ completeBlock (A i)) g α =
        ∑ i : ι, realEnergy (Finset.univ.erase 0) (subModelParam (A i) g)
          (coordRestrict (A i) α) := fun α ↦ by
    rw [realEnergy_def, complexEnergy_def, Finset.sum_biUnion hdisj_blk, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← complexEnergy_def, ← realEnergy_def, realEnergy_completeBlock_eq]
  rw [realPartitionFunction_def]
  simp_rw [henergy, Real.exp_sum]
  let e := disjointBlocksStateEquiv (q := q) A hdisj
  have he_fst : ∀ (α : ColorState q n) (i : ι), (e α).1 i = coordRestrict (A i) α := fun α i ↦ by
    ext j; rfl
  rw [← Equiv.sum_comp e.symm]
  have hterm : ∀ p : (∀ i : ι, ColorState q (A i).card) ×
      ((Finset.univ \ Finset.univ.biUnion A : Finset (Fin n)) → ZMod q),
      (∏ i : ι, Real.exp (realEnergy (Finset.univ.erase 0) (subModelParam (A i) g)
        (coordRestrict (A i) (e.symm p)))) =
        ∏ i : ι, Real.exp (realEnergy (Finset.univ.erase 0) (subModelParam (A i) g) (p.1 i)) := by
    intro p
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp : coordRestrict (A i) (e.symm p) = p.1 i := by
      rw [← he_fst (e.symm p) i, e.apply_symm_apply]
    rw [hp]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  dsimp only
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hcard_bi : (Finset.univ.biUnion A).card = ∑ i : ι, (A i).card :=
    Finset.card_biUnion fun i₁ _ i₂ _ hne_i ↦ hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne_i
  have hcard_sdiff : (Finset.univ \ Finset.univ.biUnion A).card = n - ∑ i : ι, (A i).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard_bi]
  rw [hcard_sdiff, Nat.cast_pow]
  congr 1
  simp_rw [realPartitionFunction_def]
  exact (Fintype.prod_sum fun (i : ι) (x : ColorState q (A i).card) ↦
    Real.exp (realEnergy (Finset.univ.erase 0) (subModelParam (A i) g) x)).symm

/-- Probability factorization over pairwise disjoint coordinate complete blocks. -/
theorem realSpinModelProb_completeBlock_union_eq {q n : ℕ} [NeZero q]
    {ι : Type*} [Fintype ι]
    (A : ι → Finset (Fin n)) (hdisj : (Set.univ : Set ι).PairwiseDisjoint A)
    (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    realSpinModelProb (Finset.univ.biUnion fun i ↦ completeBlock (A i)) g α =
      (1 / (q : ℝ) ^ (n - ∑ i : ι, (A i).card)) *
        ∏ i : ι, realSpinModelProb (Finset.univ.erase 0) (subModelParam (A i) g)
          (coordRestrict (A i) α) := by
  classical
  have hdisj_blk : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun i ↦ completeBlock (q := q) (A i)) := by
    intro i₁ _ i₂ _ hne_i
    rw [Function.onFun, Finset.disjoint_left]
    intro μ hμ₁ hμ₂
    rcases (mem_completeBlock_iff (A i₁) μ).mp hμ₁ with ⟨hμ0, hs₁⟩
    rcases (mem_completeBlock_iff (A i₂) μ).mp hμ₂ with ⟨_, hs₂⟩
    have hex : ∃ k : Fin n, μ k ≠ 0 := by
      by_contra hall; push Not at hall; exact hμ0 (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.disjoint_left.mp (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne_i)
      (hs₁ k hk) (hs₂ k hk)
  have henergy : realEnergy (Finset.univ.biUnion fun i ↦ completeBlock (A i)) g α =
      ∑ i : ι, realEnergy (Finset.univ.erase 0) (subModelParam (A i) g)
        (coordRestrict (A i) α) := by
    rw [realEnergy_def, complexEnergy_def, Finset.sum_biUnion hdisj_blk, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← complexEnergy_def, ← realEnergy_def, realEnergy_completeBlock_eq]
  rw [realSpinModelProb_def, henergy, Real.exp_sum,
    realPartitionFunction_completeBlock_union_eq A hdisj g]
  simp_rw [realSpinModelProb_def]
  rw [Finset.prod_div_distrib]
  ring

/-- `Ppty:Factorization` (Section 5.3, Eqs. `eq:factorization` and `eq:factorization:2`):
for any MCM $\mathcal{M} = \bigcup_{C \in \mathrm{parts}} C$ and any preferred basis
$T \in \mathcal{G}_q(n)$ mapping each ICC $C$ to `completeBlock (block C)` with $|block\,C| = r_C$,
the state probability factorizes over the ICC sub-models in the transformed coordinates:
$p(\boldsymbol{\alpha} \mid \boldsymbol{g}, \mathcal{M}) =
\frac{1}{q^{n - r}} \prod_{C \in \mathrm{parts}} p_C(\boldsymbol{B}_C(\boldsymbol{\alpha}) \mid
\boldsymbol{g}'_C, \mathcal{M}'_C)$ where $r = \mathrm{rank}(\mathcal{M}) = \sum_C r_C$. -/
theorem preferredBasis_mcm_prob_factorization {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts)
    {T : GaugeTransform q n} {block : Finset (InteractionVec q n) → Finset (Fin n)}
    (hdisj : (parts : Set (Finset (InteractionVec q n))).PairwiseDisjoint block)
    (hblock : ∀ C ∈ parts, (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    realSpinModelProb (parts.biUnion id) g α =
      (1 / (q : ℝ) ^ (n - modelRank (parts.biUnion id))) *
        ∏ C : parts, realSpinModelProb (Finset.univ.erase 0)
          (subModelParam (block C.1) (gtParam T g))
          (coordRestrict (block C.1) (gtColor T α)) := by
  classical
  rw [← realSpinModelProb_gtModel T (parts.biUnion id) g α]
  have hgt_union : gtModel T (parts.biUnion id) =
      Finset.univ.biUnion fun C : parts ↦ completeBlock (block C.1) := by
    ext v
    simp only [mem_gtModel_iff, Finset.mem_biUnion, id_eq, Finset.mem_univ, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨C, hC, hv⟩
      refine ⟨C, hC, ?_⟩
      rw [← (hblock C hC).2, mem_gtModel_iff]; exact hv
    · rintro ⟨C, hC, hv⟩
      refine ⟨C, hC, ?_⟩
      rw [← mem_gtModel_iff T C, (hblock C hC).2]; exact hv
  have hdisj_sub : (Set.univ : Set parts).PairwiseDisjoint (fun C : parts ↦ block C.1) :=
    fun C₁ _ C₂ _ hne ↦ hdisj C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h))
  rw [hgt_union, realSpinModelProb_completeBlock_union_eq (fun C : parts ↦ block C.1)
    hdisj_sub (gtParam T g) (gtColor T α)]
  have hsum_rank : (∑ C : parts, (block C.1).card) = modelRank (parts.biUnion id) := by
    rw [(hparts.modelRank_eq_sum_and_dim hq).1, ← Finset.sum_coe_sort parts]
    exact Finset.sum_congr rfl fun C _ ↦ (hblock C.1 C.2).1
  rw [hsum_rank]

/-! ### Section 5.3 & Appendix D.5: Simplex re-parametrization of an ICC -/

/-- State probability distribution
$p(\boldsymbol{\alpha} \mid \boldsymbol{\eta}, \mathcal{M}_{\mathrm{icc}})$ of a rank-$r$ ICC
parametrized by $(q^r - 1)$ state probabilities
$\boldsymbol{\eta} : \{\boldsymbol{\nu} \in (\mathbb{Z}/q\mathbb{Z})^r \mid
\boldsymbol{\nu} \neq \boldsymbol{0}\} \to \mathbb{R}$, built directly on
`TauCeti.Probability.dirichletChart 0` (Section 5.3 Eq. `eq:ICC_PDF`, Appendix D.5 Eqs.
`app:def:ICC`–`app:eq:ICC_PDF`). -/
noncomputable def iccProb {q r : ℕ} [NeZero q]
    (η : {ν : ColorState q r // ν ≠ 0} → ℝ) (α : ColorState q r) : ℝ :=
  dirichletChart (0 : ColorState q r) η α

theorem iccProb_def {q r : ℕ} [NeZero q]
    (η : {ν : ColorState q r // ν ≠ 0} → ℝ) (α : ColorState q r) :
    iccProb η α = dirichletChart (0 : ColorState q r) η α := by
  rfl

/-- Normalization equation `eq:normalisation` (Appendix D.5):
$p(\boldsymbol{0} \mid \boldsymbol{\eta}, \mathcal{M}_{\mathrm{icc}}) =
1 - \sum_{\boldsymbol{\nu} \neq \boldsymbol{0}} \eta_{\boldsymbol{\nu}}$. -/
@[simp] theorem iccProb_apply_zero {q r : ℕ} [NeZero q]
    (η : {ν : ColorState q r // ν ≠ 0} → ℝ) :
    iccProb η 0 = 1 - ∑ ν : {ν : ColorState q r // ν ≠ 0}, η ν :=
  dirichletChart_apply_self (0 : ColorState q r) η

/-- For $\boldsymbol{\alpha} \neq \boldsymbol{0}$, $p(\boldsymbol{\alpha} \mid \boldsymbol{\eta},
\mathcal{M}_{\mathrm{icc}}) = \eta_{\boldsymbol{\alpha}}$. -/
@[simp] theorem iccProb_apply_of_ne {q r : ℕ} [NeZero q]
    (η : {ν : ColorState q r // ν ≠ 0} → ℝ) {α : ColorState q r} (hα : α ≠ 0) :
    iccProb η α = η ⟨α, hα⟩ :=
  dirichletChart_apply_of_ne (0 : ColorState q r) η hα

/-- Explicit indicator-sum formula matching Section 5.3 Eq. `eq:ICC_PDF` and Appendix D.5
Eq. `app:eq:ICC_PDF`:
$p(\boldsymbol{\alpha} \mid \boldsymbol{\eta}, \mathcal{M}_{\mathrm{icc}}) =
\sum_{\boldsymbol{\nu} \neq \boldsymbol{0}} \eta_{\boldsymbol{\nu}}\,
\delta_{\boldsymbol{\alpha}, \boldsymbol{\nu}} +
\bigl(1 - \sum_{\boldsymbol{\nu} \neq \boldsymbol{0}} \eta_{\boldsymbol{\nu}}\bigr)\,
\delta_{\boldsymbol{\alpha}, \boldsymbol{0}}$. -/
theorem iccProb_eq_sum_delta {q r : ℕ} [NeZero q]
    (η : {ν : ColorState q r // ν ≠ 0} → ℝ) (α : ColorState q r) :
    iccProb η α =
      (∑ ν : {ν : ColorState q r // ν ≠ 0}, if α = ν.1 then η ν else 0) +
        (1 - ∑ ν : {ν : ColorState q r // ν ≠ 0}, η ν) * (if α = 0 then 1 else 0) := by
  by_cases hα : α = 0
  · subst hα
    have hsum0 : (∑ ν : {ν : ColorState q r // ν ≠ 0},
        if (0 : ColorState q r) = ν.1 then η ν else 0) = 0 :=
      Finset.sum_eq_zero fun ν _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm ν.2
    rw [iccProb_apply_zero, hsum0, zero_add]
    simp
  · rw [iccProb_apply_of_ne η hα, ite_eq_right_iff.mpr fun h ↦ absurd h hα, mul_zero, add_zero,
      Finset.sum_eq_single ⟨α, hα⟩]
    · simp
    · intro ν _ hne
      have hne_val : α ≠ ν.1 := fun h ↦ hne (Subtype.ext h.symm)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne_val
    · intro h; exact absurd (Finset.mem_univ _) h

/-- On the open simplex `dirichletChartRegion 0`, every state probability `iccProb η α` is
strictly positive. -/
theorem iccProb_pos {q r : ℕ} [NeZero q]
    {η : {ν : ColorState q r // ν ≠ 0} → ℝ}
    (hη : η ∈ dirichletChartRegion (0 : ColorState q r)) (α : ColorState q r) :
    0 < iccProb η α :=
  dirichletChart_pos hη α

/-- The ICC state probabilities sum to $1$ across $(\mathbb{Z}/q\mathbb{Z})^r$. -/
@[simp] theorem sum_iccProb {q r : ℕ} [NeZero q]
    (η : {ν : ColorState q r // ν ≠ 0} → ℝ) :
    (∑ α : ColorState q r, iccProb η α) = 1 :=
  sum_dirichletChart (0 : ColorState q r) η

/-- The space of conjugate-symmetric parameter assignments $\boldsymbol{g}$ on the complete
rank-$r$ ICC $(\mathbb{Z}/q\mathbb{Z})^r \setminus \{\boldsymbol{0}\}$ (with
$g_{\boldsymbol{0}} = 0$). -/
def iccParamSet (q r : ℕ) : Set (InteractionVec q r → ℂ) :=
  {g | g 0 = 0 ∧ IsConjugateParam g}

theorem mem_iccParamSet_iff {q r : ℕ} (g : InteractionVec q r → ℂ) :
    g ∈ iccParamSet q r ↔ g 0 = 0 ∧ IsConjugateParam g :=
  Iff.rfl

/-- Forward map $\boldsymbol{g} \mapsto \boldsymbol{\eta}$ sending an ICC interaction-parameter
vector $\boldsymbol{g}$ to its $(q^r - 1)$ nonzero-state probabilities
$\eta_{\boldsymbol{\nu}} = p(\boldsymbol{\nu} \mid \boldsymbol{g}, \mathcal{M}_{\mathrm{icc}})$. -/
noncomputable def iccParamToChart {q r : ℕ} [NeZero q]
    (g : iccParamSet q r) : dirichletChartRegion (0 : ColorState q r) :=
  ⟨fun ν ↦ realSpinModelProb (Finset.univ.erase 0) g.1 ν.1, by
    rw [mem_dirichletChartRegion_iff]
    refine ⟨fun ν ↦ realSpinModelProb_pos _ g.1 ν.1, ?_⟩
    have hsum := sum_realSpinModelProb (Finset.univ.erase 0) g.1
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : ColorState q r)] at hsum
    have h0 : 0 < realSpinModelProb (Finset.univ.erase 0) g.1 0 :=
      realSpinModelProb_pos _ g.1 0
    linarith⟩

/-- Inverse map $\boldsymbol{\eta} \mapsto \boldsymbol{g}$ recovering the unique conjugate-symmetric
ICC interaction parameters from simplex coordinates $\boldsymbol{\eta}$ via the discrete Fourier
transform of $\log p(\cdot \mid \boldsymbol{\eta})$ (Eq. `eq:pdf:FT:1`). -/
noncomputable def iccChartToParam {q r : ℕ} [NeZero q]
    (η : dirichletChartRegion (0 : ColorState q r)) : iccParamSet q r :=
  ⟨fun μ ↦ if μ = 0 then 0 else logProbFourierCoeff (iccProb η.1) μ, by
    rw [mem_iccParamSet_iff]
    refine ⟨by simp, ?_⟩
    rw [IsConjugateParam_def]
    intro μ
    by_cases hμ : μ = 0
    · subst hμ; simp
    · have hneg : -μ ≠ 0 := neg_ne_zero.mpr hμ
      simp only [hμ, hneg, ↓reduceIte]
      exact fourierCoeff_logProb_conj (iccProb η.1) μ⟩

/-- `Ppty:ICC:re-parametrization` (Section 5.3 & Appendix D.5): exact bijection between the
$(q^r - 1)$-dimensional conjugate-symmetric Fourier parameter space `iccParamSet q r` of a rank-$r$
ICC and the open simplex `dirichletChartRegion 0` of $(q^r - 1)$ state probabilities
$\boldsymbol{\eta}$, intertwining `realSpinModelProb (Finset.univ.erase 0)` with `iccProb`. -/
noncomputable def iccParamEquivChart (q r : ℕ) [NeZero q] :
    iccParamSet q r ≃ dirichletChartRegion (0 : ColorState q r) where
  toFun := iccParamToChart
  invFun := iccChartToParam
  left_inv g := by
    apply Subtype.ext; ext μ
    dsimp only [iccChartToParam, iccParamToChart]
    by_cases hμ : μ = 0
    · subst hμ; simpa using g.2.1.symm
    · simp only [hμ, ↓reduceIte]
      have hprob_eq : iccProb (fun ν : {ν : ColorState q r // ν ≠ 0} ↦
          realSpinModelProb (Finset.univ.erase 0) g.1 ν.1) =
          realSpinModelProb (Finset.univ.erase 0) g.1 := by
        ext α
        by_cases hα : α = 0
        · subst hα
          rw [iccProb_apply_zero]
          have hsum := sum_realSpinModelProb (Finset.univ.erase 0) g.1
          rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : ColorState q r)] at hsum
          linarith
        · rw [iccProb_apply_of_ne _ hα]
      rw [hprob_eq]
      exact logProbFourierCoeff_realSpinModelProb g.2.2 hμ
  right_inv η := by
    apply Subtype.ext; ext ν
    dsimp only [iccParamToChart, iccChartToParam]
    have hsame_prob : realSpinModelProb (Finset.univ.erase 0)
        (fun μ ↦ if μ = 0 then 0 else logProbFourierCoeff (iccProb η.1) μ) =
        realSpinModelProb (Finset.univ.erase 0) (logProbFourierCoeff (iccProb η.1)) := by
      have henergy : ∀ α : ColorState q r,
          realEnergy (Finset.univ.erase 0)
            (fun μ ↦ if μ = 0 then 0 else logProbFourierCoeff (iccProb η.1) μ) α =
          realEnergy (Finset.univ.erase 0) (logProbFourierCoeff (iccProb η.1)) α := fun α ↦ by
        rw [realEnergy_def, realEnergy_def, complexEnergy_def, complexEnergy_def]
        congr 1
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hμ0 : μ ≠ 0 := (Finset.mem_erase.mp hμ).1
        simp [hμ0]
      ext α
      rw [realSpinModelProb_def, realSpinModelProb_def, henergy α,
        realPartitionFunction_def, realPartitionFunction_def]
      simp_rw [henergy]
    rw [hsame_prob, ← eq_realSpinModelProb_of_logProbFourierCoeff (iccProb η.1)
      (iccProb_pos η.2) (sum_iccProb η.1) ν.1, iccProb_apply_of_ne η.1 ν.2]

/-- Under `iccParamEquivChart`, the complete spin-model probability distribution coincides on all
$q^r$ states with `iccProb`. -/
theorem realSpinModelProb_eq_iccProb_of_equiv {q r : ℕ} [NeZero q]
    (g : iccParamSet q r) (α : ColorState q r) :
    realSpinModelProb (Finset.univ.erase 0) g.1 α =
      iccProb ((iccParamEquivChart q r g).1) α := by
  by_cases hα : α = 0
  · subst hα
    rw [iccProb_apply_zero]
    have hsum := sum_realSpinModelProb (Finset.univ.erase 0) g.1
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : ColorState q r)] at hsum
    change realSpinModelProb (Finset.univ.erase 0) g.1 0 =
      1 - ∑ ν : {ν : ColorState q r // ν ≠ 0}, realSpinModelProb (Finset.univ.erase 0) g.1 ν.1
    linarith
  · rw [iccProb_apply_of_ne _ hα]; rfl

end Papers.arxiv_2606_03429
