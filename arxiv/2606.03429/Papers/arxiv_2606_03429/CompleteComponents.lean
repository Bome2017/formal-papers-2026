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

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Papers.arxiv_2606_03429.ModelSymmetries
public import Papers.arxiv_2606_03429.OperatorIndependence
import Mathlib.Tactic.FinCases

/-!
# Complete Components and Independent Components

This module formalizes the definitions and structural properties of complete components (CCs),
component bases, and independent components (ICs) from Section 5.1 of Aaron De Clercq, Merijn Moody,
and Clélia de Mulatier, *"Modeling Discrete Data with High-Order Vector Potts Models"*
(`arXiv:2606.03429v1`).

## Main declarations

* `IsPrimeCompleteComponent`, `isPrimeCompleteComponent_iff_submodule`,
  `primeCompleteComponent_four_counterexample`: prime-only closure characterization of complete
  components (`def:CC:q-prime`, Eq. `eq:CC`) and the $q = 4$ counterexample $\{(2, 2)\}$.
* `IsCompleteComponent`, `IsCompleteComponent.card_eq_q_pow_rank_sub_one`,
  `IsCompleteComponent.maximal_isIndependentOpSet`, `IsCompleteComponent.modelDim_eq_modelRank`,
  `isCompleteComponent_iff_isPrimeCompleteComponent_of_prime`, `IsCompleteComponent.gtModel`:
  general complete components (`def:CC`), operator count $q^{r_a} - 1$ (`ppty:CC:nb-operators`),
  rank-dimension equality for all $q \ge 2$ (`ppty:CC:dim-rank`), equivalence with
  `IsPrimeCompleteComponent` for prime $q$, and gauge-transformation invariance.
* `IsComponentBasis`, `exists_isComponentBasis`, `IsIndependentWithBases`,
  `IsIndependentComponents`, `isIndependentWithBases_iff_linearIndependent_sigma`,
  `ppty_ICs_glued_independent`, `ppty_ICs_basis_dim_prime`, `ic_basis_dim_q_six_counterexample`:
  component bases (`def:basis-component`), independent components (`def:ICs`, Eq. `eq:def:IC`),
  glued basis independence and dimension additivity for prime $q$ (`ppty:MCM:basis-of-ICs`), and
  the $q = 6$ counterexample for non-complete independent components.

## Source correspondence

* Section 5.1 (`def:CC:q-prime`, `eq:CC`, `def:CC`, `ppty:CC:nb-operators`, `def:basis-component`,
  `eq:def:basis:M`, `ppty:CC:dim-rank`, `def:ICs`, `eq:def:IC`, `ppty:MCM:basis-of-ICs`): all
  declarations in this module.

## Formalization Notes

* For non-complete independent components over composite $q$, `ppty:MCM:basis-of-ICs` fails:
  for $q = 6, n = 2$, $\mathcal{M}_1 = \{(2, 0)\}$ and $\mathcal{M}_2 = \{(0, 3)\}$ satisfy
  `def:ICs` with bases $\{(1, 0)\}$ and $\{(0, 1)\}$, yet $\mathcal{M}_1 \cup \mathcal{M}_2
  \subseteq \langle \{(2, 3)\} \rangle_{\mathrm{gen}}$ has $\dim(\mathcal{M}_1 \cup
  \mathcal{M}_2) = 1 < 2 = \dim(\mathcal{M}_1) + \dim(\mathcal{M}_2)$
  (`ic_basis_dim_q_six_counterexample`). The property holds unconditionally when $q$ is prime
  (`ppty_ICs_basis_dim_prime`) or when all components are complete (proved in
  `MinimallyComplexModels.lean`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-! ### Section 5.1: Complete components (`def:CC:q-prime`, `def:CC`, `ppty:CC:nb-operators`) -/

/-- Prime-spin closure condition for a complete component (`def:CC:q-prime`, Eq. `eq:CC`):
$\boldsymbol{0} \notin \mathcal{M}_a$ and every $\mathbb{Z}/q\mathbb{Z}$-linear combination of two
operators in $\mathcal{M}_a$ belongs to $\mathcal{M}_a \cup \{\boldsymbol{0}\}$. -/
def IsPrimeCompleteComponent {q n : ℕ} (M_a : Finset (InteractionVec q n)) : Prop :=
  (0 : InteractionVec q n) ∉ M_a ∧
    ∀ μ ∈ M_a, ∀ ν ∈ M_a, ∀ c d : ZMod q, c • μ + d • ν = 0 ∨ c • μ + d • ν ∈ M_a

theorem IsPrimeCompleteComponent_def {q n : ℕ} (M_a : Finset (InteractionVec q n)) :
    IsPrimeCompleteComponent M_a ↔
      (0 : InteractionVec q n) ∉ M_a ∧
        ∀ μ ∈ M_a, ∀ ν ∈ M_a, ∀ c d : ZMod q, c • μ + d • ν = 0 ∨ c • μ + d • ν ∈ M_a :=
  Iff.rfl

/-- Characterization of `IsPrimeCompleteComponent`: $\mathcal{M}_a \cup \{\boldsymbol{0}\}$ is a
$\mathbb{Z}/q\mathbb{Z}$-submodule of $(\mathbb{Z}/q\mathbb{Z})^n$ with $\boldsymbol{0} \notin
\mathcal{M}_a$. -/
theorem isPrimeCompleteComponent_iff_submodule {q n : ℕ} (M_a : Finset (InteractionVec q n)) :
    IsPrimeCompleteComponent M_a ↔
      (0 : InteractionVec q n) ∉ M_a ∧
        ∃ V : Submodule (ZMod q) (InteractionVec q n),
          (M_a : Set (InteractionVec q n)) = {v | v ∈ V ∧ v ≠ 0} := by
  constructor
  · rintro ⟨h0, hclosed⟩
    refine ⟨h0, Submodule.span (ZMod q) (M_a : Set (InteractionVec q n)), ?_⟩
    have hmem_span : ∀ v ∈ Submodule.span (ZMod q) (M_a : Set (InteractionVec q n)),
        v = 0 ∨ v ∈ M_a := by
      intro v hv
      refine Submodule.span_induction (fun x hx ↦ Or.inr hx) (Or.inl rfl)
        (fun x y _ _ hx hy ↦ ?_) (fun c x _ hx ↦ ?_) hv
      · rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact Or.inl (zero_add 0)
        · exact Or.inr (by simpa using hy)
        · exact Or.inr (by simpa using hx)
        · have h := hclosed x hx y hy 1 1; simpa using h
      · rcases hx with rfl | hx
        · exact Or.inl (smul_zero c)
        · have h := hclosed x hx x hx c 0; simpa using h
    ext v; simp only [Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hv
      exact ⟨Submodule.subset_span hv, fun h0v ↦ h0 (h0v ▸ hv)⟩
    · rintro ⟨hv, hne⟩
      exact (hmem_span v hv).resolve_left hne
  · rintro ⟨h0, V, hV⟩
    refine ⟨h0, fun μ hμ ν hν c d ↦ ?_⟩
    have hμV : μ ∈ V := by
      have h : μ ∈ (M_a : Set (InteractionVec q n)) := hμ
      rw [hV] at h; exact h.1
    have hνV : ν ∈ V := by
      have h : ν ∈ (M_a : Set (InteractionVec q n)) := hν
      rw [hV] at h; exact h.1
    have hsum : c • μ + d • ν ∈ V := V.add_mem (V.smul_mem c hμV) (V.smul_mem d hνV)
    by_cases hzero : c • μ + d • ν = 0
    · exact Or.inl hzero
    · refine Or.inr ?_
      change c • μ + d • ν ∈ (M_a : Set (InteractionVec q n))
      rw [hV]; exact ⟨hsum, hzero⟩

/-- General definition of a complete component (`def:CC`), valid for every $q \ge 2$:
there exists an independent set of operators $I \subseteq \mathcal{M}_a$ whose nonzero linear
combinations coincide with $\mathcal{M}_a$. -/
def IsCompleteComponent {q n : ℕ} (M_a : Finset (InteractionVec q n)) : Prop :=
  ∃ I ⊆ M_a, IsIndependentOpSet I ∧
    (M_a : Set (InteractionVec q n)) =
      {v | v ∈ Submodule.span (ZMod q) (I : Set (InteractionVec q n)) ∧ v ≠ 0}

theorem IsCompleteComponent_def {q n : ℕ} (M_a : Finset (InteractionVec q n)) :
    IsCompleteComponent M_a ↔
      ∃ I ⊆ M_a, IsIndependentOpSet I ∧
        (M_a : Set (InteractionVec q n)) =
          {v | v ∈ Submodule.span (ZMod q) (I : Set (InteractionVec q n)) ∧ v ≠ 0} :=
  Iff.rfl

theorem zero_notMem_of_isCompleteComponent {q n : ℕ} {M_a : Finset (InteractionVec q n)}
    (h : IsCompleteComponent M_a) : (0 : InteractionVec q n) ∉ M_a := by
  rcases h with ⟨I, _, _, hM⟩
  intro h0
  change (0 : InteractionVec q n) ∈ (M_a : Set (InteractionVec q n)) at h0
  rw [hM] at h0
  exact h0.2 rfl

/-- Any complete component satisfies `IsPrimeCompleteComponent`. -/
theorem IsCompleteComponent.isPrimeCompleteComponent {q n : ℕ}
    {M_a : Finset (InteractionVec q n)} (h : IsCompleteComponent M_a) :
    IsPrimeCompleteComponent M_a := by
  rw [isPrimeCompleteComponent_iff_submodule]
  rcases h with ⟨I, _, _, hM⟩
  exact ⟨zero_notMem_of_isCompleteComponent ⟨I, ‹_›, ‹_›, hM⟩,
    Submodule.span (ZMod q) (I : Set (InteractionVec q n)), hM⟩

/-- Submodule span of a complete component equals $\mathcal{M}_a \cup \{\boldsymbol{0}\}$. -/
theorem IsCompleteComponent.mem_span_iff {q n : ℕ} {M_a : Finset (InteractionVec q n)}
    (h : IsCompleteComponent M_a) (μ : InteractionVec q n) :
    μ ∈ Submodule.span (ZMod q) (M_a : Set (InteractionVec q n)) ↔ μ = 0 ∨ μ ∈ M_a := by
  rcases h with ⟨I, hIM, _, hM⟩
  have hspan : Submodule.span (ZMod q) (M_a : Set (InteractionVec q n)) =
      Submodule.span (ZMod q) (I : Set (InteractionVec q n)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      change x ∈ (M_a : Set (InteractionVec q n)) at hx
      rw [hM] at hx; exact hx.1
    · exact Submodule.span_mono (Finset.coe_subset.mpr hIM)
  rw [hspan]
  by_cases h0 : μ = 0
  · subst h0; simp
  · have hmem : μ ∈ M_a ↔ μ ∈ (M_a : Set (InteractionVec q n)) := Finset.mem_coe.symm
    rw [hmem, hM]; simp [h0]

/-- Non-degenerate prime-only failure example from Section 5.1: for $q = 4, n = 2$,
$\mathcal{M}_a = \{(2, 2)\}$ satisfies Eq. (`eq:CC`), yet is not a general complete component
(`def:CC`) because $|\mathcal{M}_a| = 1$ rather than $4^r - 1$. -/
theorem primeCompleteComponent_four_counterexample :
    let M_a : Finset (InteractionVec 4 2) := {![2, 2]}
    IsPrimeCompleteComponent M_a ∧ ¬ IsCompleteComponent M_a := by
  intro M_a
  refine ⟨⟨?_, fun μ hμ ν hν c d ↦ ?_⟩, fun ⟨I, hIM, hI, hspan⟩ ↦ ?_⟩
  · intro h0
    simp only [M_a, Finset.mem_singleton] at h0
    revert h0; decide
  · rw [Finset.mem_singleton] at hμ hν; subst hμ; subst hν
    fin_cases c <;> fin_cases d <;>
      (first | left; decide | right; rw [Finset.mem_singleton]; decide)
  · have hIsub : I = ∅ ∨ I = M_a := Finset.subset_singleton_iff.mp hIM
    rcases hIsub with rfl | rfl
    · have h22 : (![2, 2] : InteractionVec 4 2) ∈ (M_a : Set (InteractionVec 4 2)) := by
        simp [M_a]
      rw [hspan] at h22
      simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot, Set.mem_ofPred_eq]
        at h22
      exact absurd h22.1 (by decide)
    · rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff] at hI
      let g : M_a → ZMod 4 := fun _ ↦ 2
      have hg : ∑ x : M_a, g x • (x : InteractionVec 4 2) = 0 := by
        rw [Finset.univ_unique, Unique.default_eq ⟨![2, 2], by simp [M_a]⟩, Finset.sum_singleton]
        decide
      have h20 : (2 : ZMod 4) = 0 := hI g hg ⟨![2, 2], by simp [M_a]⟩
      revert h20; decide

/-- For any independent set $I$, the span $\mathrm{span}_{\mathbb{Z}/q\mathbb{Z}}(I)$ has
cardinality $q^{|I|}$. -/
private theorem card_span_of_isIndependent {q n : ℕ} [NeZero q]
    {I : Finset (InteractionVec q n)}
    [DecidablePred (· ∈ Submodule.span (ZMod q) (I : Set (InteractionVec q n)))]
    (hI : IsIndependentOpSet I) :
    (Finset.univ.filter fun v : InteractionVec q n ↦
      v ∈ Submodule.span (ZMod q) (I : Set (InteractionVec q n))).card = q ^ I.card := by
  let V := Submodule.span (ZMod q) (I : Set (InteractionVec q n))
  let S : Finset (InteractionVec q n) := Finset.univ.filter (fun v ↦ v ∈ V)
  let φ : (I → ZMod q) → S := fun c ↦
    ⟨∑ x : I, c x • (x : InteractionVec q n),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ (c x) (Submodule.subset_span x.2)⟩⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun c₁ c₂ hEq ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · have hval : (φ c₁).1 = (φ c₂).1 := congrArg Subtype.val hEq
      have hsub : ∑ x : I, (c₁ x - c₂ x) • (x : InteractionVec q n) = 0 := by
        calc ∑ x : I, (c₁ x - c₂ x) • (x : InteractionVec q n)
            = (φ c₁).1 - (φ c₂).1 := by simp [φ, sub_smul, Finset.sum_sub_distrib]
          _ = 0 := by rw [hval, sub_self]
      rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff] at hI
      ext x; exact sub_eq_zero.mp (hI (fun x ↦ c₁ x - c₂ x) hsub x)
    · have hvV : v ∈ V := (Finset.mem_filter.mp hv).2
      have hv' : v ∈ Submodule.span (ZMod q) (Set.range fun x : I ↦ (x : InteractionVec q n)) := by
        simpa [V, Subtype.range_coe] using hvV
      rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hv' with ⟨c, rfl⟩
      exact ⟨fun x ↦ c x, Subtype.ext (by simp [φ, Finsupp.sum_fintype])⟩
  rw [← Fintype.card_coe S, ← Fintype.card_of_bijective hφ_bij,
    Fintype.card_fun, ZMod.card, Fintype.card_coe]

/-- Any complete component generated by an independent set $I \subseteq \mathcal{M}_a$ satisfies
$|\mathcal{M}_a| = q^{|I|} - 1$. -/
private theorem IsCompleteComponent.card_eq_pow_sub_one_of_gen {q n : ℕ} [NeZero q]
    {M_a I : Finset (InteractionVec q n)} (hI : IsIndependentOpSet I)
    (hspan : (M_a : Set (InteractionVec q n)) =
      {v | v ∈ Submodule.span (ZMod q) (I : Set (InteractionVec q n)) ∧ v ≠ 0}) :
    M_a.card = q ^ I.card - 1 := by
  classical
  let V := Submodule.span (ZMod q) (I : Set (InteractionVec q n))
  let S : Finset (InteractionVec q n) := Finset.univ.filter (fun v ↦ v ∈ V)
  have hMa : M_a = S.erase 0 := by
    ext v
    rw [← Finset.mem_coe, hspan, Finset.mem_erase, Finset.mem_filter, Set.mem_ofPred_eq]
    simp [V, and_comm]
  rw [hMa, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.zero_mem⟩)]
  exact congrArg (· - 1) (card_span_of_isIndependent hI)

/-! ### Section 5.1: Bases, dimension-rank equality, and independent components -/

/-- A basis of a component $\mathcal{M}_a$ (`def:basis-component`, Eq. `eq:def:basis:M`):
a minimal independent set of operators $B$ generating $\mathcal{M}_a$
(so $|B| = \dim(\mathcal{M}_a)$). -/
def IsComponentBasis {q n : ℕ} (M_a B : Finset (InteractionVec q n)) : Prop :=
  IsIndependentOpSet B ∧
    (M_a : Set (InteractionVec q n)) ⊆ Submodule.span (ZMod q) (B : Set (InteractionVec q n)) ∧
    B.card = modelDim M_a

theorem IsComponentBasis_def {q n : ℕ} (M_a B : Finset (InteractionVec q n)) :
    IsComponentBasis M_a B ↔
      IsIndependentOpSet B ∧
        (M_a : Set (InteractionVec q n)) ⊆ Submodule.span (ZMod q) (B : Set (InteractionVec q n)) ∧
        B.card = modelDim M_a :=
  Iff.rfl

/-- Every spin component admits a minimal independent generating set (a basis). -/
theorem exists_isComponentBasis {q n : ℕ} (M_a : Finset (InteractionVec q n)) :
    ∃ B : Finset (InteractionVec q n), IsComponentBasis M_a B := by
  have hne : {k : ℕ | ∃ B : Finset (InteractionVec q n), IsIndependentOpSet B ∧
      (M_a : Set (InteractionVec q n)) ⊆ Submodule.span (ZMod q) (B : Set (InteractionVec q n)) ∧
      B.card = k}.Nonempty :=
    ⟨(stdBasisOpSet q n).card, stdBasisOpSet q n, isIndependentOpSet_stdBasisOpSet,
      by rw [span_stdBasisOpSet_eq_top]; exact Set.subset_univ _, rfl⟩
  rcases Nat.sInf_mem hne with ⟨B, hB_ind, hB_span, hB_card⟩
  exact ⟨B, hB_ind, hB_span, hB_card.trans (modelDim_def M_a).symm⟩

/-- Rank-dimension equality and maximal independent sets for a complete component
(`ppty:CC:dim-rank`): for every $q \ge 2$ and every complete component $\mathcal{M}_a$, any maximal
independent subset $J \subseteq \mathcal{M}_a$ has cardinality $\mathrm{rank}(\mathcal{M}_a)$,
generates $\mathcal{M}_a$, is a component basis of $\mathcal{M}_a$, and satisfies
$\dim(\mathcal{M}_a) = \mathrm{rank}(\mathcal{M}_a)$. -/
theorem IsCompleteComponent.maximal_isIndependentOpSet {q n : ℕ} (hq : 2 ≤ q)
    {M_a : Finset (InteractionVec q n)} (hM : IsCompleteComponent M_a)
    {J : Finset (InteractionVec q n)} (hJM : J ⊆ M_a) (hJind : IsIndependentOpSet J)
    (hJmax : ∀ μ ∈ M_a, μ ∉ J → ¬IsIndependentOpSet (insert μ J)) :
    J.card = modelRank M_a ∧
      (M_a : Set (InteractionVec q n)) =
        {v | v ∈ Submodule.span (ZMod q) (J : Set (InteractionVec q n)) ∧ v ≠ 0} ∧
      IsComponentBasis M_a J ∧
      modelDim M_a = modelRank M_a := by
  have _ : NeZero q := ⟨by omega⟩
  rcases hM with ⟨I, hIM, hIind, hIspan⟩
  let eI : Fin I.card ≃ I := (Finset.equivFin I).symm
  let fI : Fin I.card → InteractionVec q n := fun j ↦ (eI j : InteractionVec q n)
  have hfI_li : LinearIndependent (ZMod q) fI := by
    rw [IsIndependentOpSet_def] at hIind
    exact hIind.comp eI eI.injective
  have hfI_range : Set.range fI = (I : Set (InteractionVec q n)) := by
    ext x; constructor
    · rintro ⟨j, rfl⟩; exact (eI j).2
    · intro hx; exact ⟨eI.symm ⟨x, hx⟩, by simp [fI]⟩
  have hJsub : (J : Set (InteractionVec q n)) ⊆ Submodule.span (ZMod q) (Set.range fI) := by
    rw [hfI_range]
    intro v hv
    have hvM : v ∈ (M_a : Set (InteractionVec q n)) := hJM hv
    rw [hIspan] at hvM
    exact hvM.1
  have hJmax_span : ∀ μ ∈ Submodule.span (ZMod q) (Set.range fI), μ ≠ 0 → μ ∉ J →
      ¬IsIndependentOpSet (insert μ J) := by
    intro μ hμ hμ0 hμJ
    rw [hfI_range] at hμ
    have hμM : μ ∈ M_a := by
      change μ ∈ (M_a : Set (InteractionVec q n))
      rw [hIspan]; exact ⟨hμ, hμ0⟩
    exact hJmax μ hμM hμJ
  rcases maximal_isIndependentOpSet_of_span hq hfI_li hJind hJsub hJmax_span
    with ⟨hcard_eq, hspan_eq⟩
  rw [hfI_range] at hspan_eq
  have hrank : modelRank M_a = I.card := by
    apply le_antisymm
    · rw [modelRank_def]
      refine csSup_le ⟨0, ∅, Finset.empty_subset M_a, isIndependentOpSet_empty,
        Finset.card_empty⟩ ?_
      rintro k ⟨S, hSM, hS, rfl⟩
      refine card_le_card_of_isIndependentOpSet_le_span hq hS ?_
      intro v hv
      have hvM : v ∈ (M_a : Set (InteractionVec q n)) := hSM hv
      rw [hIspan] at hvM; exact hvM.1
    · rw [modelRank_def]
      refine le_csSup ⟨M_a.card, by rintro k ⟨S, hSM, _, rfl⟩; exact Finset.card_le_card hSM⟩
        ⟨I, hIM, hIind, rfl⟩
  have hdim_I : modelDim M_a = I.card := by
    rw [modelDim_def]
    apply le_antisymm
    · refine Nat.sInf_le ⟨I, hIind, ?_, rfl⟩
      intro v hv; change v ∈ (M_a : Set (InteractionVec q n)) at hv
      rw [hIspan] at hv; exact hv.1
    · refine le_csInf
        ⟨(stdBasisOpSet q n).card, stdBasisOpSet q n, isIndependentOpSet_stdBasisOpSet,
          by rw [span_stdBasisOpSet_eq_top]; exact Set.subset_univ _, rfl⟩ ?_
      rintro k ⟨B, _, hMB, rfl⟩
      exact card_le_card_of_isIndependentOpSet_le_span hq hIind
        (Set.Subset.trans (Finset.coe_subset.mpr hIM) hMB)
  have hJspan : (M_a : Set (InteractionVec q n)) =
      {v | v ∈ Submodule.span (ZMod q) (J : Set (InteractionVec q n)) ∧ v ≠ 0} := by
    rw [hIspan, hspan_eq]
  refine ⟨hcard_eq.trans hrank.symm, hJspan, ⟨hJind, ?_, hcard_eq.trans hdim_I.symm⟩,
    hdim_I.trans hrank.symm⟩
  intro v hv; change v ∈ (M_a : Set (InteractionVec q n)) at hv; rw [hJspan] at hv; exact hv.1

private theorem complete_gen_maximal {q n : ℕ} (hq : 2 ≤ q)
    {M_a I : Finset (InteractionVec q n)}
    (hIspan : (M_a : Set (InteractionVec q n)) =
      {v | v ∈ Submodule.span (ZMod q) (I : Set (InteractionVec q n)) ∧ v ≠ 0}) :
    ∀ μ ∈ M_a, μ ∉ I → ¬IsIndependentOpSet (insert μ I) := fun μ hμ hμI hind ↦ by
  have hle := card_le_card_of_isIndependentOpSet_le_span hq hind (by
    intro v hv
    rcases Finset.mem_insert.mp hv with hv_eq | hvI
    · rw [hv_eq]
      have h1 : μ ∈ (M_a : Set (InteractionVec q n)) := hμ
      rw [hIspan] at h1; exact h1.1
    · exact Submodule.subset_span hvI)
  rw [Finset.card_insert_of_notMem hμI] at hle; omega

/-- For any complete component $\mathcal{M}_a$ and $q \ge 2$, $\dim(\mathcal{M}_a) =
\mathrm{rank}(\mathcal{M}_a)$ (`ppty:CC:dim-rank`). -/
theorem IsCompleteComponent.modelDim_eq_modelRank {q n : ℕ} (hq : 2 ≤ q)
    {M_a : Finset (InteractionVec q n)} (hM : IsCompleteComponent M_a) :
    modelDim M_a = modelRank M_a := by
  rcases hM with ⟨I, hIM, hIind, hIspan⟩
  exact (IsCompleteComponent.maximal_isIndependentOpSet hq ⟨I, hIM, hIind, hIspan⟩ hIM hIind
    (complete_gen_maximal hq hIspan)).2.2.2

/-- Every complete component $\mathcal{M}_a$ has $|\mathcal{M}_a| = q^{\mathrm{rank}(\mathcal{M}_a)}
- 1$ for $q \ge 2$ (`ppty:CC:nb-operators`). -/
theorem IsCompleteComponent.card_eq_q_pow_rank_sub_one {q n : ℕ} (hq : 2 ≤ q)
    {M_a : Finset (InteractionVec q n)} (hM : IsCompleteComponent M_a) :
    M_a.card = q ^ modelRank M_a - 1 := by
  have _ : NeZero q := ⟨by omega⟩
  rcases hM with ⟨I, hIM, hIind, hIspan⟩
  have hrank : I.card = modelRank M_a :=
    (IsCompleteComponent.maximal_isIndependentOpSet hq ⟨I, hIM, hIind, hIspan⟩ hIM hIind
      (complete_gen_maximal hq hIspan)).1
  rw [← hrank]
  exact IsCompleteComponent.card_eq_pow_sub_one_of_gen hIind hIspan

/-- Every complete component admits a basis consisting of a subset of itself
($B_C \subseteq C$). -/
theorem IsCompleteComponent.exists_basis_subset {q n : ℕ} (hq : 2 ≤ q)
    {C : Finset (InteractionVec q n)} (hC : IsCompleteComponent C) :
    ∃ I ⊆ C, IsComponentBasis C I ∧ I.card = modelRank C := by
  rcases hC with ⟨I, hIC, hIind, hIspan⟩
  have hmax := IsCompleteComponent.maximal_isIndependentOpSet hq ⟨I, hIC, hIind, hIspan⟩ hIC hIind
    (complete_gen_maximal hq hIspan)
  exact ⟨I, hIC, hmax.2.2.1, hmax.1⟩

/-- For a complete component $\mathcal{M}_a$ ($q \ge 2$), every component basis $B$ spans the exact
same submodule $\mathrm{span}(\mathcal{M}_a)$ and is contained in $\mathcal{M}_a$. -/
theorem IsCompleteComponent.span_basis_eq_and_subset {q n : ℕ} (hq : 2 ≤ q)
    {M_a B : Finset (InteractionVec q n)} (hM : IsCompleteComponent M_a)
    (hB : IsComponentBasis M_a B) :
    Submodule.span (ZMod q) (B : Set (InteractionVec q n)) =
      Submodule.span (ZMod q) (M_a : Set (InteractionVec q n)) ∧ B ⊆ M_a := by
  classical
  have _ : NeZero q := ⟨by omega⟩
  rcases hM with ⟨I, hIM, hIind, hIspan⟩
  rcases hB with ⟨hBind, hMB_sub, hBcard⟩
  have hdim_rank := IsCompleteComponent.modelDim_eq_modelRank hq ⟨I, hIM, hIind, hIspan⟩
  have hrank : modelRank M_a = I.card :=
    (IsCompleteComponent.maximal_isIndependentOpSet hq ⟨I, hIM, hIind, hIspan⟩
      hIM hIind (complete_gen_maximal hq hIspan)).1.symm
  have hBI_card : B.card = I.card := by rw [hBcard, hdim_rank, hrank]
  have hspan_I_le : Submodule.span (ZMod q) (I : Set (InteractionVec q n)) ≤
      Submodule.span (ZMod q) (B : Set (InteractionVec q n)) :=
    Submodule.span_le.mpr (Set.Subset.trans (Finset.coe_subset.mpr hIM) hMB_sub)
  have hspan_I_eq_B : Submodule.span (ZMod q) (B : Set (InteractionVec q n)) =
      Submodule.span (ZMod q) (I : Set (InteractionVec q n)) := by
    let SI : Finset (InteractionVec q n) :=
      Finset.univ.filter fun v ↦ v ∈ Submodule.span (ZMod q) (I : Set (InteractionVec q n))
    let SB : Finset (InteractionVec q n) :=
      Finset.univ.filter fun v ↦ v ∈ Submodule.span (ZMod q) (B : Set (InteractionVec q n))
    have hsub_fin : SI ⊆ SB := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspan_I_le (Finset.mem_filter.mp hv).2⟩
    have hcard_eq : SB.card ≤ SI.card := by
      rw [card_span_of_isIndependent hBind, card_span_of_isIndependent hIind, hBI_card]
    have hfin_eq : SI = SB := Finset.eq_of_subset_of_card_le hsub_fin hcard_eq
    ext v
    have hv_iff : v ∈ SI ↔ v ∈ SB := by rw [hfin_eq]
    simpa [SI, SB] using hv_iff.symm
  have hspan_M : Submodule.span (ZMod q) (M_a : Set (InteractionVec q n)) =
      Submodule.span (ZMod q) (I : Set (InteractionVec q n)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv; change v ∈ (M_a : Set (InteractionVec q n)) at hv; rw [hIspan] at hv; exact hv.1
    · exact Submodule.span_mono (Finset.coe_subset.mpr hIM)
  refine ⟨hspan_I_eq_B.trans hspan_M.symm, fun b hb ↦ ?_⟩
  have hb0 : b ≠ 0 := by
    intro hb0; subst hb0
    rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff] at hBind
    have hzero : (∑ x : B, (if x.1 = (0 : InteractionVec q n) then (1 : ZMod q) else 0) •
        (x : InteractionVec q n)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by split_ifs with hx0 <;> simp [hx0]
    have h10 := hBind (fun x ↦ if x.1 = (0 : InteractionVec q n) then 1 else 0) hzero ⟨0, hb⟩
    simp only [↓reduceIte] at h10
    have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero h10
  have hb_span : b ∈ Submodule.span (ZMod q) (I : Set (InteractionVec q n)) := by
    rw [← hspan_I_eq_B]; exact Submodule.subset_span hb
  change b ∈ (M_a : Set (InteractionVec q n))
  rw [hIspan]; exact ⟨hb_span, hb0⟩

/-- Equivalence of `def:CC:q-prime` (`eq:CC`) and `def:CC` when $q$ is prime. -/
theorem isCompleteComponent_iff_isPrimeCompleteComponent_of_prime {q n : ℕ}
    [Fact (Nat.Prime q)] (M_a : Finset (InteractionVec q n)) :
    IsCompleteComponent M_a ↔ IsPrimeCompleteComponent M_a := by
  have _ : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  constructor
  · exact IsCompleteComponent.isPrimeCompleteComponent
  · intro hprime
    rw [isPrimeCompleteComponent_iff_submodule] at hprime
    rcases hprime with ⟨h0, V, hV⟩
    obtain ⟨b, hbM, hbspan, hbli⟩ :=
      exists_linearIndependent (ZMod q) (M_a : Set (InteractionVec q n))
    have hbFin : b.Finite := Set.toFinite b
    let I : Finset (InteractionVec q n) := hbFin.toFinset
    have hIM : I ⊆ M_a := fun x hx ↦ Finset.mem_coe.mp (hbM (hbFin.mem_toFinset.mp hx))
    have hIind : IsIndependentOpSet I := by
      rw [IsIndependentOpSet_def]
      exact hbli.comp (fun x : I ↦ ⟨x.1, hbFin.mem_toFinset.mp x.2⟩)
        (fun _ _ h ↦ Subtype.ext (congrArg (fun z : b ↦ (z : InteractionVec q n)) h))
    have hspan_I : Submodule.span (ZMod q) (I : Set (InteractionVec q n)) = V := by
      have hb_eq : (I : Set (InteractionVec q n)) = b := hbFin.coe_toFinset
      rw [hb_eq, hbspan]
      apply le_antisymm
      · rw [Submodule.span_le]; intro x hx
        have hx' : x ∈ (M_a : Set (InteractionVec q n)) := hx
        rw [hV] at hx'; exact hx'.1
      · intro v hv
        by_cases hv0 : v = 0
        · subst hv0; exact Submodule.zero_mem _
        · refine Submodule.subset_span ?_
          rw [hV]; exact ⟨hv, hv0⟩
    refine ⟨I, hIM, hIind, ?_⟩
    rw [hV, hspan_I]

/-- Gauge transformations preserve complete components (`app:proof:GT:MCM`). -/
theorem IsCompleteComponent.gtModel {q n : ℕ} {M_a : Finset (InteractionVec q n)}
    (h : IsCompleteComponent M_a) (T : GaugeTransform q n) :
    IsCompleteComponent (Papers.arxiv_2606_03429.gtModel T M_a) := by
  rcases h with ⟨I, hIM, hIind, hIspan⟩
  refine ⟨Papers.arxiv_2606_03429.gtModel T I, ?_,
    (isIndependentOpSet_gtModel_iff T I).mpr hIind, ?_⟩
  · rw [gtModel_def, gtModel_def]; exact Finset.image_subset_image hIM
  · have hcoe_I : (Papers.arxiv_2606_03429.gtModel T I : Set (InteractionVec q n)) =
        (gtOpVecLinearEquiv T).toLinearMap '' (I : Set (InteractionVec q n)) := by
      ext x
      simp only [gtModel_def, Finset.coe_image, Set.mem_image, LinearEquiv.coe_coe,
        gtOpVecLinearEquiv_apply]
    ext v; simp only [Finset.mem_coe, Set.mem_ofPred_eq, mem_gtModel_iff]
    have hv_coe : gtOpVec T⁻¹ v ∈ (M_a : Set (InteractionVec q n)) ↔ gtOpVec T⁻¹ v ∈ M_a :=
      Finset.mem_coe
    rw [← hv_coe, hIspan, hcoe_I, ← LinearMap.map_span]
    simp only [Set.mem_ofPred_eq, Submodule.mem_map, LinearEquiv.coe_coe, gtOpVecLinearEquiv_apply]
    constructor
    · rintro ⟨hv_span, hv_ne⟩
      refine ⟨⟨gtOpVec T⁻¹ v, hv_span, gtOpVec_gtOpVec_inv T v⟩, fun h0 ↦ hv_ne ?_⟩
      subst h0; simp
    · rintro ⟨⟨u, hu, hu_eq⟩, hv_ne⟩
      have hu' : u = gtOpVec T⁻¹ v := by rw [← hu_eq, gtOpVec_inv_gtOpVec]
      refine ⟨hu' ▸ hu, fun h0 ↦ hv_ne ?_⟩
      have hv0 : v = gtOpVec T (gtOpVec T⁻¹ v) := (gtOpVec_gtOpVec_inv T v).symm
      rw [hv0, h0, gtOpVec_zero]

/-! ### Section 5.1: Independent components (`def:ICs`, Eq. `eq:def:IC`, `ppty:MCM:basis-of-ICs`) -/

/-- Independence of a family of disjoint components `parts` equipped with component bases `B`
(`def:ICs`, Eq. `eq:def:IC`): each `B C` is a basis of `C`, and no nonzero operator in
$\mathrm{span}(B_C)$ lies in $\mathrm{span}(\bigcup_{C' \neq C} B_{C'})$. -/
def IsIndependentWithBases {q n : ℕ}
    (parts : Finset (Finset (InteractionVec q n)))
    (B : Finset (InteractionVec q n) → Finset (InteractionVec q n)) : Prop :=
  (parts : Set (Finset (InteractionVec q n))).Pairwise Disjoint ∧
    (∀ C ∈ parts, IsComponentBasis C (B C)) ∧
    ∀ C ∈ parts, ∀ μ ∈ Submodule.span (ZMod q) (B C : Set (InteractionVec q n)), μ ≠ 0 →
      μ ∉ Submodule.span (ZMod q)
        (⋃ C' ∈ parts.erase C, (B C' : Set (InteractionVec q n)))

theorem IsIndependentWithBases_def {q n : ℕ}
    (parts : Finset (Finset (InteractionVec q n)))
    (B : Finset (InteractionVec q n) → Finset (InteractionVec q n)) :
    IsIndependentWithBases parts B ↔
      (parts : Set (Finset (InteractionVec q n))).Pairwise Disjoint ∧
        (∀ C ∈ parts, IsComponentBasis C (B C)) ∧
        ∀ C ∈ parts, ∀ μ ∈ Submodule.span (ZMod q) (B C : Set (InteractionVec q n)), μ ≠ 0 →
          μ ∉ Submodule.span (ZMod q)
            (⋃ C' ∈ parts.erase C, (B C' : Set (InteractionVec q n))) :=
  Iff.rfl

/-- A family of components is independent (`def:ICs`) if it admits component bases satisfying
Eq. (`eq:def:IC`). -/
def IsIndependentComponents {q n : ℕ}
    (parts : Finset (Finset (InteractionVec q n))) : Prop :=
  ∃ B : Finset (InteractionVec q n) → Finset (InteractionVec q n),
    IsIndependentWithBases parts B

theorem IsIndependentComponents_def {q n : ℕ}
    (parts : Finset (Finset (InteractionVec q n))) :
    IsIndependentComponents parts ↔
      ∃ B : Finset (InteractionVec q n) → Finset (InteractionVec q n),
        IsIndependentWithBases parts B :=
  Iff.rfl

/-- Equivalence between Eq. (`eq:def:IC`) and linear independence of the concatenated family of
component bases `(C : parts) × (B C.1)` over $\mathbb{Z}/q\mathbb{Z}$. -/
theorem isIndependentWithBases_iff_linearIndependent_sigma {q n : ℕ}
    {parts : Finset (Finset (InteractionVec q n))}
    {B : Finset (InteractionVec q n) → Finset (InteractionVec q n)}
    (hdisj : (parts : Set (Finset (InteractionVec q n))).Pairwise Disjoint)
    (hB : ∀ C ∈ parts, IsComponentBasis C (B C)) :
    IsIndependentWithBases parts B ↔
      LinearIndependent (ZMod q)
        (fun p : (C : parts) × (B C.1) ↦ (p.2 : InteractionVec q n)) := by
  classical
  constructor
  · rintro ⟨_, _, hind⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc p₀
    have hsplit :
        ∑ x : B p₀.1.1, c ⟨p₀.1, x⟩ • (x : InteractionVec q n) =
          -(∑ D ∈ (Finset.univ : Finset parts).erase p₀.1,
            ∑ x : B D.1, c ⟨D, x⟩ • (x : InteractionVec q n)) := by
      have htot := Fintype.sum_sigma (fun p : (D : parts) × (B D.1) ↦
        c p • (p.2 : InteractionVec q n))
      rw [htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀.1)] at hc
      exact eq_neg_of_add_eq_zero_left hc
    let μ := ∑ x : B p₀.1.1, c ⟨p₀.1, x⟩ • (x : InteractionVec q n)
    have hμ_in : μ ∈ Submodule.span (ZMod q) (B p₀.1.1 : Set (InteractionVec q n)) :=
      Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span x.2)
    have hμ_out : μ ∈ Submodule.span (ZMod q)
        (⋃ C' ∈ parts.erase p₀.1.1, (B C' : Set (InteractionVec q n))) := by
      change μ = _ at hsplit
      rw [hsplit]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun D hD ↦ Submodule.sum_mem _ fun x _ ↦ ?_)
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hDne : D.1 ≠ p₀.1.1 := fun heq ↦ (Finset.mem_erase.mp hD).1 (Subtype.ext heq)
      exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hDne, D.2⟩) x.2
    have hμ0 : μ = 0 := by
      by_contra hne
      exact hind p₀.1.1 p₀.1.2 μ hμ_in hne hμ_out
    have hB0 : IsIndependentOpSet (B p₀.1.1) := (hB p₀.1.1 p₀.1.2).1
    rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff] at hB0
    exact hB0 (fun x ↦ c ⟨p₀.1, x⟩) hμ0 p₀.2
  · intro hli
    refine ⟨hdisj, hB, fun C hC μ hμ_in hμ0 hμ_out ↦ ?_⟩
    have h1 : (B C : Set (InteractionVec q n)) =
        Set.range (fun x : B C ↦ (x : InteractionVec q n)) := Subtype.range_coe.symm
    rw [h1, Finsupp.mem_span_range_iff_exists_finsupp] at hμ_in
    rcases hμ_in with ⟨c₁, hc₁⟩
    let S := parts.erase C
    have h2 : (⋃ C' ∈ S, (B C' : Set (InteractionVec q n))) =
        Set.range (fun p : (C' : S) × (B C'.1) ↦ (p.2 : InteractionVec q n)) := by
      ext v; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_range, Sigma.exists, Subtype.exists]
      constructor
      · rintro ⟨C', hC', hv⟩; exact ⟨C', hC', v, hv, rfl⟩
      · rintro ⟨C', hC', _, hv, rfl⟩; exact ⟨C', hC', hv⟩
    rw [h2, Finsupp.mem_span_range_iff_exists_finsupp] at hμ_out
    rcases hμ_out with ⟨c₂, hc₂⟩
    let c : (D : parts) × (B D.1) → ZMod q := fun ⟨⟨D, hD⟩, x⟩ ↦
      if hDC : D = C then c₁ ⟨x.1, hDC ▸ x.2⟩
      else -c₂ ⟨⟨D, Finset.mem_erase.mpr ⟨hDC, hD⟩⟩, x⟩
    have hsum_zero : ∑ p : (D : parts) × (B D.1), c p • (p.2 : InteractionVec q n) = 0 := by
      rw [Fintype.sum_sigma (fun p : (D : parts) × (B D.1) ↦ c p • (p.2 : InteractionVec q n)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨C, hC⟩ : parts))]
      have hfirst : (∑ x : B C, c ⟨⟨C, hC⟩, x⟩ • (x : InteractionVec q n)) = μ := by
        rw [← hc₁, Finsupp.sum_fintype c₁ (fun x r ↦ r • (x : InteractionVec q n))
          (fun _ ↦ zero_smul _ _)]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [c]
      let heqv : ((Finset.univ : Finset parts).erase ⟨C, hC⟩) ≃ S :=
        { toFun := fun ⟨D, hD⟩ ↦
            ⟨D.1, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hD).1 (Subtype.ext h), D.2⟩⟩
          invFun := fun ⟨D, hD⟩ ↦
            ⟨⟨D, (Finset.mem_erase.mp hD).2⟩,
              Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hD).1 (congrArg Subtype.val h),
                Finset.mem_univ _⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hsecond :
          (∑ D ∈ (Finset.univ : Finset parts).erase ⟨C, hC⟩,
            ∑ x : B D.1, c ⟨D, x⟩ • (x : InteractionVec q n)) = -μ := by
        rw [← Finset.sum_coe_sort ((Finset.univ : Finset parts).erase ⟨C, hC⟩)
          (fun D ↦ ∑ x : B D.1, c ⟨D, x⟩ • (x : InteractionVec q n)),
          ← Equiv.sum_comp heqv.symm]
        have hS_eq :
            (∑ D : S, ∑ x : B (heqv.symm D).1.1,
              c ⟨(heqv.symm D).1, x⟩ • (x : InteractionVec q n)) =
              ∑ D : S, ∑ x : B D.1, -(c₂ ⟨D, x⟩ • (x : InteractionVec q n)) := by
          refine Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          have hDc : (heqv.symm D).1.1 ≠ C := (Finset.mem_erase.mp D.2).1
          have hc_eq : c ⟨(heqv.symm D).1, x⟩ = -c₂ ⟨D, x⟩ := by
            dsimp only [c]
            split_ifs with h
            · exact absurd h hDc
            · rfl
          rw [hc_eq, neg_smul]
        rw [hS_eq]
        simp_rw [Finset.sum_neg_distrib]
        rw [← Fintype.sum_sigma (fun p : (D : S) × (B D.1) ↦ c₂ p • (p.2 : InteractionVec q n)),
          ← hc₂, Finsupp.sum_fintype c₂ (fun p r ↦ r • (p.2 : InteractionVec q n))
            (fun _ ↦ zero_smul _ _)]
      rw [hfirst, hsecond, add_neg_cancel]
    have hc_zero := Fintype.linearIndependent_iff.mp hli c hsum_zero
    have hμ_eq0 : μ = 0 := by
      rw [← hc₁, Finsupp.sum_fintype c₁ (fun x r ↦ r • (x : InteractionVec q n))
        (fun _ ↦ zero_smul _ _)]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx := hc_zero ⟨⟨C, hC⟩, x⟩
      simp only [c, ↓reduceDIte] at hx
      rw [hx, zero_smul]
    exact hμ0 hμ_eq0

/-- For $q \ge 2$ and independent components `(parts, B)`, the bases `B C` are pairwise disjoint,
their union $B_{\mathcal{M}} = \bigcup_{C \in \mathrm{parts}} B_C$ is an independent generating set
for $\mathcal{M} = \bigcup_{C \in \mathrm{parts}} C$, and
$\dim(\mathcal{M}) \le \sum_{C \in \mathrm{parts}} \dim(C)$. -/
theorem ppty_ICs_glued_independent {q n : ℕ} (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))}
    {B : Finset (InteractionVec q n) → Finset (InteractionVec q n)}
    (hind : IsIndependentWithBases parts B) :
    (parts : Set (Finset (InteractionVec q n))).PairwiseDisjoint B ∧
      IsIndependentOpSet (parts.biUnion B) ∧
      ((parts.biUnion id : Finset (InteractionVec q n)) : Set (InteractionVec q n)) ⊆
        Submodule.span (ZMod q) ((parts.biUnion B : Finset (InteractionVec q n)) :
          Set (InteractionVec q n)) ∧
      (parts.biUnion B).card = ∑ C ∈ parts, modelDim C ∧
      modelDim (parts.biUnion id) ≤ ∑ C ∈ parts, modelDim C := by
  classical
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hli : LinearIndependent (ZMod q)
      (fun p : (C : parts) × (B C.1) ↦ (p.2 : InteractionVec q n)) :=
    (isIndependentWithBases_iff_linearIndependent_sigma hind.1 hind.2.1).mp hind
  have hdisjB : (parts : Set (Finset (InteractionVec q n))).PairwiseDisjoint B := by
    intro C₁ hC₁ C₂ hC₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hneq : (⟨⟨C₁, hC₁⟩, ⟨v, hv₁⟩⟩ : (C : parts) × (B C.1)) ≠ ⟨⟨C₂, hC₂⟩, ⟨v, hv₂⟩⟩ :=
      fun heq ↦ hne (congrArg (fun p : (C : parts) × (B C.1) ↦ p.1.1) heq)
    let c : (C : parts) × (B C.1) → ZMod q := fun p ↦
      if p = ⟨⟨C₁, hC₁⟩, ⟨v, hv₁⟩⟩ then 1 else if p = ⟨⟨C₂, hC₂⟩, ⟨v, hv₂⟩⟩ then -1 else 0
    have hsum0 : ∑ p : (C : parts) × (B C.1), c p • (p.2 : InteractionVec q n) = 0 := by
      have he1 := Finset.add_sum_erase (Finset.univ : Finset ((C : parts) × (B C.1)))
        (fun p ↦ c p • (p.2 : InteractionVec q n)) (Finset.mem_univ ⟨⟨C₁, hC₁⟩, ⟨v, hv₁⟩⟩)
      have hmem2 : (⟨⟨C₂, hC₂⟩, ⟨v, hv₂⟩⟩ : (C : parts) × (B C.1)) ∈
          (Finset.univ : Finset ((C : parts) × (B C.1))).erase ⟨⟨C₁, hC₁⟩, ⟨v, hv₁⟩⟩ :=
        Finset.mem_erase.mpr ⟨hneq.symm, Finset.mem_univ _⟩
      have he2 := Finset.add_sum_erase _ (fun p ↦ c p • (p.2 : InteractionVec q n)) hmem2
      rw [← he1, ← he2]
      have hrest : ∑ p ∈ ((Finset.univ : Finset ((C : parts) × (B C.1))).erase
          ⟨⟨C₁, hC₁⟩, ⟨v, hv₁⟩⟩).erase ⟨⟨C₂, hC₂⟩, ⟨v, hv₂⟩⟩,
          c p • (p.2 : InteractionVec q n) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp2 := (Finset.mem_erase.mp hp).1
        have hp1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        simp [c, hp1, hp2]
      rw [hrest, add_zero]
      simp [c, hneq.symm]
    have hc1 := Fintype.linearIndependent_iff.mp hli c hsum0 ⟨⟨C₁, hC₁⟩, ⟨v, hv₁⟩⟩
    simp only [c, ↓reduceIte] at hc1
    exact one_ne_zero hc1
  let e : (parts.biUnion B : Finset (InteractionVec q n)) ≃ (C : parts) × (B C.1) :=
    { toFun := fun v ↦
        let C := Classical.choose (Finset.mem_biUnion.mp v.2)
        have hC := Classical.choose_spec (Finset.mem_biUnion.mp v.2)
        ⟨⟨C, hC.1⟩, ⟨v.1, hC.2⟩⟩
      invFun := fun p ↦ ⟨p.2.1, Finset.mem_biUnion.mpr ⟨p.1.1, p.1.2, p.2.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨C, hC⟩, ⟨v, hv⟩⟩ ↦ by
        dsimp
        set hmem := Finset.mem_biUnion.mp (Finset.mem_biUnion.mpr ⟨C, hC, hv⟩)
        set C' := Classical.choose hmem
        have hspec := Classical.choose_spec hmem
        have hCeq : C' = C := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisjB hspec.1 hC hne) hspec.2 hv
        refine Sigma.ext (Subtype.ext hCeq) ?_
        have hheq : ∀ {A₁ A₂ : Finset (InteractionVec q n)} (hA : A₁ = A₂)
            (h₁ : v ∈ B A₁) (h₂ : v ∈ B A₂),
            (⟨v, h₁⟩ : B A₁) ≍ (⟨v, h₂⟩ : B A₂) := by
          rintro A₁ _ rfl _ _; rfl
        exact hheq hCeq hspec.2 hv }
  have hglued_ind : IsIndependentOpSet (parts.biUnion B) := by
    rw [IsIndependentOpSet_def]
    exact hli.comp e e.injective
  have hglued_span : ((parts.biUnion id : Finset (InteractionVec q n)) : Set (InteractionVec q n)) ⊆
      Submodule.span (ZMod q) ((parts.biUnion B : Finset (InteractionVec q n)) :
        Set (InteractionVec q n)) := by
    intro v hv
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hv) with ⟨C, hC, hvC⟩
    have hsubC : (C : Set (InteractionVec q n)) ⊆
        Submodule.span (ZMod q) (B C : Set (InteractionVec q n)) := (hind.2.1 C hC).2.1
    have hspan_mono : Submodule.span (ZMod q) (B C : Set (InteractionVec q n)) ≤
        Submodule.span (ZMod q) ((parts.biUnion B : Finset (InteractionVec q n)) :
          Set (InteractionVec q n)) :=
      Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem B hC))
    exact hspan_mono (hsubC hvC)
  have hcard : (parts.biUnion B).card = ∑ C ∈ parts, modelDim C := by
    rw [Finset.card_biUnion hdisjB]
    exact Finset.sum_congr rfl fun C hC ↦ (hind.2.1 C hC).2.2
  have hdim_le : modelDim (parts.biUnion id) ≤ ∑ C ∈ parts, modelDim C := by
    rw [← hcard, modelDim_def]
    exact Nat.sInf_le ⟨parts.biUnion B, hglued_ind, hglued_span, rfl⟩
  exact ⟨hdisjB, hglued_ind, hglued_span, hcard, hdim_le⟩

/-- For prime $q$, `ppty:MCM:basis-of-ICs` holds unconditionally for all independent components:
$\boldsymbol{B} = \bigcup_{C} \boldsymbol{B}_C$ is a component basis of
$\mathcal{M} = \bigcup_{C} C$, and $\dim(\mathcal{M}) = \sum_{C} \dim(C)$. -/
theorem ppty_ICs_basis_dim_prime {q n : ℕ} [Fact (Nat.Prime q)]
    {parts : Finset (Finset (InteractionVec q n))}
    {B : Finset (InteractionVec q n) → Finset (InteractionVec q n)}
    (hind : IsIndependentWithBases parts B) :
    IsComponentBasis (parts.biUnion id) (parts.biUnion B) ∧
      modelDim (parts.biUnion id) = ∑ C ∈ parts, modelDim C := by
  classical
  have hq : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  have _ : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  rcases ppty_ICs_glued_independent hq hind with ⟨_, hglued_ind, hglued_span, hcard, hdim_le⟩
  have hspan_C : ∀ C ∈ parts, Submodule.span (ZMod q) (C : Set (InteractionVec q n)) =
      Submodule.span (ZMod q) (B C : Set (InteractionVec q n)) := by
    intro C hC
    rcases hind.2.1 C hC with ⟨hBind, hCB, hBcard⟩
    have hle : Submodule.span (ZMod q) (C : Set (InteractionVec q n)) ≤
        Submodule.span (ZMod q) (B C : Set (InteractionVec q n)) := Submodule.span_le.mpr hCB
    have hfin_B : Module.finrank (ZMod q)
        (Submodule.span (ZMod q) (B C : Set (InteractionVec q n))) = (B C).card := by
      rw [IsIndependentOpSet_def] at hBind
      have hfin := finrank_span_eq_card (R := ZMod q) hBind
      have hrg : Set.range (fun x : B C ↦ (x : InteractionVec q n)) =
          (B C : Set (InteractionVec q n)) := Subtype.range_coe
      rw [hrg, Fintype.card_coe] at hfin
      exact hfin
    have hfin_eq : Module.finrank (ZMod q)
        (Submodule.span (ZMod q) (C : Set (InteractionVec q n))) = (B C).card := by
      apply le_antisymm
      · exact (Submodule.finrank_mono hle).trans hfin_B.le
      · obtain ⟨b, _, hbspan, hbli⟩ :=
          exists_linearIndependent (ZMod q)
            (Submodule.span (ZMod q) (C : Set (InteractionVec q n)) :
              Set (InteractionVec q n))
        rw [Submodule.span_span] at hbspan
        have hbFin : b.Finite := Set.toFinite b
        let B' : Finset (InteractionVec q n) := hbFin.toFinset
        have hB'ind : IsIndependentOpSet B' := by
          rw [IsIndependentOpSet_def]
          exact hbli.comp (fun x : B' ↦ ⟨x.1, hbFin.mem_toFinset.mp x.2⟩)
            (fun _ _ h ↦ Subtype.ext (congrArg (fun z : b ↦ (z : InteractionVec q n)) h))
        have hb_eq : (B' : Set (InteractionVec q n)) = b := hbFin.coe_toFinset
        have hB'span : (C : Set (InteractionVec q n)) ⊆
            Submodule.span (ZMod q) (B' : Set (InteractionVec q n)) := by
          rw [hb_eq, hbspan]; exact Submodule.subset_span
        have hdim_le' : modelDim C ≤ B'.card := by
          rw [modelDim_def]; exact Nat.sInf_le ⟨B', hB'ind, hB'span, rfl⟩
        have hfin_B' : B'.card = Module.finrank (ZMod q)
            (Submodule.span (ZMod q) (C : Set (InteractionVec q n))) := by
          rw [IsIndependentOpSet_def] at hB'ind
          have hfin := finrank_span_eq_card (R := ZMod q) hB'ind
          have hrg : Set.range (fun x : B' ↦ (x : InteractionVec q n)) =
              (B' : Set (InteractionVec q n)) := Subtype.range_coe
          rw [hrg, hb_eq, hbspan, Fintype.card_coe] at hfin
          exact hfin.symm
        calc (B C).card = modelDim C := hBcard
          _ ≤ B'.card := hdim_le'
          _ = Module.finrank (ZMod q) (Submodule.span (ZMod q) (C : Set (InteractionVec q n))) :=
            hfin_B'
    exact Submodule.eq_of_le_of_finrank_eq hle (hfin_eq.trans hfin_B.symm)
  have hspan_M : Submodule.span (ZMod q) ((parts.biUnion B : Finset _) :
      Set (InteractionVec q n)) ≤
      Submodule.span (ZMod q) ((parts.biUnion id : Finset _) : Set (InteractionVec q n)) := by
    rw [Submodule.span_le]
    intro v hv
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hv) with ⟨C, hC, hvB⟩
    have hvC : v ∈ Submodule.span (ZMod q) (C : Set (InteractionVec q n)) := by
      rw [hspan_C C hC]; exact Submodule.subset_span hvB
    exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem id hC)) hvC
  have hdim_ge : ∑ C ∈ parts, modelDim C ≤ modelDim (parts.biUnion id) := by
    rw [← hcard, modelDim_def]
    refine le_csInf ⟨(stdBasisOpSet q n).card, stdBasisOpSet q n, isIndependentOpSet_stdBasisOpSet,
      by rw [span_stdBasisOpSet_eq_top]; exact Set.subset_univ _, rfl⟩ ?_
    rintro k ⟨B₀, _, hMB₀, rfl⟩
    refine card_le_card_of_isIndependentOpSet_le_span hq hglued_ind ?_
    intro v hv
    have hv_span : v ∈ Submodule.span (ZMod q)
        ((parts.biUnion B : Finset _) : Set (InteractionVec q n)) := Submodule.subset_span hv
    exact (Submodule.span_le.mpr hMB₀) (hspan_M hv_span)
  have hdim_eq : modelDim (parts.biUnion id) = ∑ C ∈ parts, modelDim C :=
    le_antisymm hdim_le hdim_ge
  exact ⟨⟨hglued_ind, hglued_span, hcard.trans hdim_eq.symm⟩, hdim_eq⟩

/-- Counterexample showing `ppty:MCM:basis-of-ICs` fails for non-complete independent components
over composite $q$: for $q = 6, n = 2$, $\mathcal{M}_1 = \{(2, 0)\}$ and
$\mathcal{M}_2 = \{(0, 3)\}$ form independent components (`def:ICs`) with bases $\{(1, 0)\}$ and
$\{(0, 1)\}$, yet $\mathcal{M}_1 \cup \mathcal{M}_2 \subseteq \langle \{(2, 3)\} \rangle$, so
$\dim(\mathcal{M}_1 \cup \mathcal{M}_2) = 1 < 2 = \dim(\mathcal{M}_1) + \dim(\mathcal{M}_2)$. -/
theorem ic_basis_dim_q_six_counterexample :
    let C₁ : Finset (InteractionVec 6 2) := {![2, 0]}
    let C₂ : Finset (InteractionVec 6 2) := {![0, 3]}
    let parts : Finset (Finset (InteractionVec 6 2)) := {C₁, C₂}
    let B : Finset (InteractionVec 6 2) → Finset (InteractionVec 6 2) :=
      fun C ↦ if C = C₁ then {![1, 0]} else {![0, 1]}
    C₁ ≠ C₂ ∧ IsIndependentWithBases parts B ∧
      modelDim (parts.biUnion id) = 1 ∧ modelDim C₁ + modelDim C₂ = 2 := by
  intro C₁ C₂ parts B
  have hne : C₁ ≠ C₂ := by decide
  have hdim1 : modelDim C₁ = 1 := by
    rw [modelDim_def]
    refine le_antisymm (Nat.sInf_le ⟨{![1, 0]}, ?_, ?_, rfl⟩) ?_
    · rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff]; intro g hg ⟨x, hx⟩
      have hx1 : x = ![1, 0] := Finset.mem_singleton.mp hx
      have hg_s : g ⟨x, hx⟩ • x = 0 := by
        rw [Finset.univ_unique, Subsingleton.elim default ⟨x, hx⟩, Finset.sum_singleton] at hg
        exact hg
      have h0 := congrFun hg_s 0
      simpa [hx1] using h0
    · intro v hv; rw [Finset.mem_coe, Finset.mem_singleton] at hv; subst hv
      rw [SetLike.mem_coe, Finset.coe_singleton, Submodule.mem_span_singleton]
      exact ⟨2, by decide⟩
    · refine le_csInf ⟨(stdBasisOpSet 6 2).card, stdBasisOpSet 6 2,
        isIndependentOpSet_stdBasisOpSet,
        by rw [span_stdBasisOpSet_eq_top]; exact Set.subset_univ _, rfl⟩ ?_
      rintro k ⟨B₀, _, hCB₀, rfl⟩
      by_contra hk
      have h0 : B₀ = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h0
      have h20 : (![2, 0] : InteractionVec 6 2) ∈
          Submodule.span (ZMod 6) ((∅ : Finset (InteractionVec 6 2)) : Set _) :=
        SetLike.mem_coe.mp (hCB₀ (Finset.mem_coe.mpr (show (![2, 0] : InteractionVec 6 2) ∈ C₁ from
          Finset.mem_singleton_self _)))
      rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at h20
      exact absurd h20 (by decide)
  have hdim2 : modelDim C₂ = 1 := by
    rw [modelDim_def]
    refine le_antisymm (Nat.sInf_le ⟨{![0, 1]}, ?_, ?_, rfl⟩) ?_
    · rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff]; intro g hg ⟨x, hx⟩
      have hx1 : x = ![0, 1] := Finset.mem_singleton.mp hx
      have hg_s : g ⟨x, hx⟩ • x = 0 := by
        rw [Finset.univ_unique, Subsingleton.elim default ⟨x, hx⟩, Finset.sum_singleton] at hg
        exact hg
      have h1 := congrFun hg_s 1
      simpa [hx1] using h1
    · intro v hv; rw [Finset.mem_coe, Finset.mem_singleton] at hv; subst hv
      rw [SetLike.mem_coe, Finset.coe_singleton, Submodule.mem_span_singleton]
      exact ⟨3, by decide⟩
    · refine le_csInf ⟨(stdBasisOpSet 6 2).card, stdBasisOpSet 6 2,
        isIndependentOpSet_stdBasisOpSet,
        by rw [span_stdBasisOpSet_eq_top]; exact Set.subset_univ _, rfl⟩ ?_
      rintro k ⟨B₀, _, hCB₀, rfl⟩
      by_contra hk
      have h0 : B₀ = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h0
      have h03 : (![0, 3] : InteractionVec 6 2) ∈
          Submodule.span (ZMod 6) ((∅ : Finset (InteractionVec 6 2)) : Set _) :=
        SetLike.mem_coe.mp (hCB₀ (Finset.mem_coe.mpr (show (![0, 3] : InteractionVec 6 2) ∈ C₂ from
          Finset.mem_singleton_self _)))
      rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at h03
      exact absurd h03 (by decide)
  have hind : IsIndependentWithBases parts B := by
    refine ⟨?_, ?_, ?_⟩
    · intro X hX Y hY hXY
      simp only [parts, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact absurd rfl hXY
      · rw [Finset.disjoint_singleton]; decide
      · rw [Finset.disjoint_singleton]; decide
      · exact absurd rfl hXY
    · intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC2
      · refine ⟨?_, ?_, ?_⟩
        · simp only [B, ↓reduceIte, IsIndependentOpSet_def, Fintype.linearIndependent_iff]
          intro g hg ⟨x, hx⟩
          have hx1 : x = ![1, 0] := Finset.mem_singleton.mp hx
          have hg_s : g ⟨x, hx⟩ • x = 0 := by
            rw [Finset.univ_unique, Subsingleton.elim default ⟨x, hx⟩, Finset.sum_singleton] at hg
            exact hg
          have h0 := congrFun hg_s 0
          simpa [hx1] using h0
        · intro v hv; rw [Finset.mem_coe, Finset.mem_singleton] at hv; subst hv
          simp only [B, ↓reduceIte, SetLike.mem_coe, Finset.coe_singleton]
          rw [Submodule.mem_span_singleton]
          exact ⟨2, by decide⟩
        · simp [B, hdim1]
      · rw [Finset.mem_singleton] at hC2; subst hC2
        refine ⟨?_, ?_, ?_⟩
        · simp only [B, hne.symm, ↓reduceIte, IsIndependentOpSet_def, Fintype.linearIndependent_iff]
          intro g hg ⟨x, hx⟩
          have hx1 : x = ![0, 1] := Finset.mem_singleton.mp hx
          have hg_s : g ⟨x, hx⟩ • x = 0 := by
            rw [Finset.univ_unique, Subsingleton.elim default ⟨x, hx⟩, Finset.sum_singleton] at hg
            exact hg
          have h1 := congrFun hg_s 1
          simpa [hx1] using h1
        · intro v hv; rw [Finset.mem_coe, Finset.mem_singleton] at hv; subst hv
          simp only [B, hne.symm, ↓reduceIte, SetLike.mem_coe, Finset.coe_singleton]
          rw [Submodule.mem_span_singleton]
          exact ⟨3, by decide⟩
        · simp [B, hne.symm, hdim2]
    · intro C hC μ hμ_in hμ0 hμ_out
      rcases Finset.mem_insert.mp hC with rfl | hC2
      · have hB1 : B C₁ = {![1, 0]} := by simp [B]
        have hEr : parts.erase C₁ = {C₂} := by
          ext X; simp only [parts, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hX, rfl | rfl⟩
            · exact absurd rfl hX
            · rfl
          · rintro rfl; exact ⟨hne.symm, Or.inr rfl⟩
        have hU : (⋃ C' ∈ parts.erase C₁, (B C' : Set (InteractionVec 6 2))) = {![0, 1]} := by
          rw [hEr]; simp [B, hne.symm]
        rw [hB1, Finset.coe_singleton, Submodule.mem_span_singleton] at hμ_in
        rw [hU, Submodule.mem_span_singleton] at hμ_out
        rcases hμ_in with ⟨c, rfl⟩; rcases hμ_out with ⟨d, hd⟩
        have hc_eq : d * (0 : ZMod 6) = c * (1 : ZMod 6) := by
          simpa [smul_eq_mul] using congrFun hd 0
        have hc0 : c = 0 := by simpa using hc_eq.symm
        exact hμ0 (by rw [hc0, zero_smul])
      · rw [Finset.mem_singleton] at hC2; subst hC2
        have hB2 : B C₂ = {![0, 1]} := by simp [B, hne.symm]
        have hEr : parts.erase C₂ = {C₁} := by
          ext X; simp only [parts, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hX, rfl | rfl⟩
            · rfl
            · exact absurd rfl hX
          · rintro rfl; exact ⟨hne, Or.inl rfl⟩
        have hU : (⋃ C' ∈ parts.erase C₂, (B C' : Set (InteractionVec 6 2))) = {![1, 0]} := by
          rw [hEr]; simp [B]
        rw [hB2, Finset.coe_singleton, Submodule.mem_span_singleton] at hμ_in
        rw [hU, Submodule.mem_span_singleton] at hμ_out
        rcases hμ_in with ⟨c, rfl⟩; rcases hμ_out with ⟨d, hd⟩
        have hc_eq : d * (0 : ZMod 6) = c * (1 : ZMod 6) := by
          simpa [smul_eq_mul] using congrFun hd 1
        have hc0 : c = 0 := by simpa using hc_eq.symm
        exact hμ0 (by rw [hc0, zero_smul])
  have hdim_union : modelDim (parts.biUnion id) = 1 := by
    rw [modelDim_def]
    refine le_antisymm (Nat.sInf_le ⟨{![2, 3]}, ?_, ?_, rfl⟩) ?_
    · rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff]; intro g hg ⟨x, hx⟩
      have hx1 : x = ![2, 3] := Finset.mem_singleton.mp hx
      have hg_s : g ⟨x, hx⟩ • x = 0 := by
        rw [Finset.univ_unique, Subsingleton.elim default ⟨x, hx⟩, Finset.sum_singleton] at hg
        exact hg
      have h0 : g ⟨x, hx⟩ * (2 : ZMod 6) = 0 := by simpa [hx1] using congrFun hg_s 0
      have h1 : g ⟨x, hx⟩ * (3 : ZMod 6) = 0 := by simpa [hx1] using congrFun hg_s 1
      have hsub : g ⟨x, hx⟩ * (1 : ZMod 6) = 0 := by
        calc g ⟨x, hx⟩ * 1 = g ⟨x, hx⟩ * 3 - g ⟨x, hx⟩ * 2 := by ring
          _ = 0 := by rw [h1, h0, sub_zero]
      simpa using hsub
    · intro v hv
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hv) with ⟨C, hC, hvC⟩
      rcases Finset.mem_insert.mp hC with rfl | hC2
      · have hv1 : v = ![2, 0] := Finset.mem_singleton.mp hvC
        subst hv1
        rw [SetLike.mem_coe, Finset.coe_singleton, Submodule.mem_span_singleton]
        exact ⟨4, by decide⟩
      · rw [Finset.mem_singleton] at hC2; subst hC2
        have hv2 : v = ![0, 3] := Finset.mem_singleton.mp hvC
        subst hv2
        rw [SetLike.mem_coe, Finset.coe_singleton, Submodule.mem_span_singleton]
        exact ⟨3, by decide⟩
    · refine le_csInf ⟨(stdBasisOpSet 6 2).card, stdBasisOpSet 6 2,
        isIndependentOpSet_stdBasisOpSet,
        by rw [span_stdBasisOpSet_eq_top]; exact Set.subset_univ _, rfl⟩ ?_
      rintro k ⟨B₀, _, hUB₀, rfl⟩
      by_contra hk
      have h0 : B₀ = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h0
      have hmem20 : (![2, 0] : InteractionVec 6 2) ∈ parts.biUnion id :=
        Finset.mem_biUnion.mpr ⟨C₁, Finset.mem_insert_self _ _,
          show (![2, 0] : InteractionVec 6 2) ∈ id C₁ from Finset.mem_singleton_self _⟩
      have h20 : (![2, 0] : InteractionVec 6 2) ∈
          Submodule.span (ZMod 6) ((∅ : Finset (InteractionVec 6 2)) : Set _) :=
        SetLike.mem_coe.mp (hUB₀ (Finset.mem_coe.mpr hmem20))
      rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at h20
      exact absurd h20 (by decide)
  exact ⟨hne, hind, hdim_union, by omega⟩

end Papers.arxiv_2606_03429
