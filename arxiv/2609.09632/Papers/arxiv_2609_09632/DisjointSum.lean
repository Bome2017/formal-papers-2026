module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu,
"Stabilization index of V-number of powers of edge ideals of graphs",
arXiv:2609.09632 (v1), https://arxiv.org/abs/2609.09632v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_09632.MonomialVNumber

/-!
# Disjoint Sum of Monomial Ideals and the Ficarra–Marques Sum Formula

This module develops the disjoint-variable sum `sumLift J K` on `MvPolynomial (V₁ ⊕ V₂) R`,
inert-variable invariance (`K = ⊥`) and `renameEquiv` invariance for `vNumber` and `vStabIndex`,
and the Ficarra–Marques sum formula (`[FM, Theorem 4.1]`) for associated primes, local
`v`-numbers, and global `v`-numbers of powers of sums of monomial ideals in disjoint variable sets.

## Main declarations

- `Papers.arxiv_2609_09632.sumLift`, `Papers.arxiv_2609_09632.splitLeft`,
  `Papers.arxiv_2609_09632.splitRight`, `Papers.arxiv_2609_09632.combineExp`,
  `Papers.arxiv_2609_09632.isMonomialIdeal_sumLift`,
  `Papers.arxiv_2609_09632.sumLift_coordVarIdeal`,
  `Papers.arxiv_2609_09632.monomial_one_mem_sumLift_pow_iff`
- `Papers.arxiv_2609_09632.localVNumber_renameEquiv`,
  `Papers.arxiv_2609_09632.vNumber_renameEquiv`,
  `Papers.arxiv_2609_09632.vStabIndex_renameEquiv`,
  `Papers.arxiv_2609_09632.sumLift_bot_right_pow`,
  `Papers.arxiv_2609_09632.vNumber_sumLift_bot_right`,
  `Papers.arxiv_2609_09632.vStabIndex_sumLift_bot_right`,
  `Papers.arxiv_2609_09632.sumLift_bot_left_pow`,
  `Papers.arxiv_2609_09632.vNumber_sumLift_bot_left`,
  `Papers.arxiv_2609_09632.vStabIndex_sumLift_bot_left`
- `Papers.arxiv_2609_09632.sumLift_pow_colon_rename_mul`,
  `Papers.arxiv_2609_09632.sumLift_pow_colon_rename_monomial_mul`,
  `Papers.arxiv_2609_09632.sumLift_mem_associatedPrimes_pow_of_mem`,
  `Papers.arxiv_2609_09632.mem_associatedPrimes_sumLift_pow_iff`,
  `Papers.arxiv_2609_09632.localVNumber_sumLift_pow`,
  `Papers.arxiv_2609_09632.vNumber_sumLift_pow`

## Source correspondence

- `stablizationVNumber.tex` (Section 4, lines 597–620; invoking
  Ficarra–Marques `[FM, Theorem 4.1]` for disjoint sums of monomial ideals).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09632

open MvPolynomial

/-! ### 1. Disjoint Sum of Ideals (`sumLift`) and Exponent Splitting -/

section SumLiftAndSplitting

/-- Disjoint sum of ideals `J : Ideal (MvPolynomial V₁ R)` and `K : Ideal (MvPolynomial V₂ R)`
inside `MvPolynomial (V₁ ⊕ V₂) R`. -/
noncomputable def sumLift {V₁ V₂ R : Type*} [CommSemiring R]
    (J : Ideal (MvPolynomial V₁ R)) (K : Ideal (MvPolynomial V₂ R)) :
    Ideal (MvPolynomial (V₁ ⊕ V₂) R) :=
  J.map (rename Sum.inl).toRingHom ⊔ K.map (rename Sum.inr).toRingHom

/-- Definitional unfolding of `sumLift`. -/
lemma sumLift_def {V₁ V₂ R : Type*} [CommSemiring R]
    (J : Ideal (MvPolynomial V₁ R)) (K : Ideal (MvPolynomial V₂ R)) :
    sumLift J K = J.map (rename Sum.inl).toRingHom ⊔ K.map (rename Sum.inr).toRingHom := (rfl)

/-- Left component of an exponent tuple `α : V₁ ⊕ V₂ →₀ ℕ`. -/
noncomputable def splitLeft {V₁ V₂ : Type*} (α : V₁ ⊕ V₂ →₀ ℕ) : V₁ →₀ ℕ :=
  α.comapDomain Sum.inl Sum.inl_injective.injOn

/-- Definitional unfolding of `splitLeft`. -/
lemma splitLeft_def {V₁ V₂ : Type*} (α : V₁ ⊕ V₂ →₀ ℕ) :
    splitLeft α = α.comapDomain Sum.inl Sum.inl_injective.injOn := (rfl)

/-- Evaluation of `splitLeft α` at `v : V₁`. -/
@[simp]
lemma splitLeft_apply {V₁ V₂ : Type*} (α : V₁ ⊕ V₂ →₀ ℕ) (v : V₁) :
    splitLeft α v = α (Sum.inl v) :=
  Finsupp.comapDomain_apply _ _ _ _

/-- Right component of an exponent tuple `α : V₁ ⊕ V₂ →₀ ℕ`. -/
noncomputable def splitRight {V₁ V₂ : Type*} (α : V₁ ⊕ V₂ →₀ ℕ) : V₂ →₀ ℕ :=
  α.comapDomain Sum.inr Sum.inr_injective.injOn

/-- Definitional unfolding of `splitRight`. -/
lemma splitRight_def {V₁ V₂ : Type*} (α : V₁ ⊕ V₂ →₀ ℕ) :
    splitRight α = α.comapDomain Sum.inr Sum.inr_injective.injOn := (rfl)

/-- Evaluation of `splitRight α` at `v : V₂`. -/
@[simp]
lemma splitRight_apply {V₁ V₂ : Type*} (α : V₁ ⊕ V₂ →₀ ℕ) (v : V₂) :
    splitRight α v = α (Sum.inr v) :=
  Finsupp.comapDomain_apply _ _ _ _

/-- Disjoint combination of exponent tuples `α₁ : V₁ →₀ ℕ` and `α₂ : V₂ →₀ ℕ`. -/
noncomputable def combineExp {V₁ V₂ : Type*} (α₁ : V₁ →₀ ℕ) (α₂ : V₂ →₀ ℕ) :
    V₁ ⊕ V₂ →₀ ℕ :=
  α₁.mapDomain Sum.inl + α₂.mapDomain Sum.inr

/-- Definitional unfolding of `combineExp`. -/
lemma combineExp_def {V₁ V₂ : Type*} (α₁ : V₁ →₀ ℕ) (α₂ : V₂ →₀ ℕ) :
    combineExp α₁ α₂ = α₁.mapDomain Sum.inl + α₂.mapDomain Sum.inr := (rfl)

/-- Evaluation of `combineExp α₁ α₂` on the left summand. -/
@[simp]
lemma combineExp_apply_inl {V₁ V₂ : Type*} (α₁ : V₁ →₀ ℕ) (α₂ : V₂ →₀ ℕ) (v : V₁) :
    combineExp α₁ α₂ (Sum.inl v) = α₁ v := by
  classical
  rw [combineExp_def, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨w, h⟩; cases h), add_zero]

/-- Evaluation of `combineExp α₁ α₂` on the right summand. -/
@[simp]
lemma combineExp_apply_inr {V₁ V₂ : Type*} (α₁ : V₁ →₀ ℕ) (α₂ : V₂ →₀ ℕ) (v : V₂) :
    combineExp α₁ α₂ (Sum.inr v) = α₂ v := by
  classical
  rw [combineExp_def, Finsupp.add_apply,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨w, h⟩; cases h),
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]

/-- Left projection recovers the left exponent of `combineExp α₁ α₂`. -/
@[simp]
lemma splitLeft_combineExp {V₁ V₂ : Type*} (α₁ : V₁ →₀ ℕ) (α₂ : V₂ →₀ ℕ) :
    splitLeft (combineExp α₁ α₂) = α₁ := by
  ext v; simp

/-- Right projection recovers the right exponent of `combineExp α₁ α₂`. -/
@[simp]
lemma splitRight_combineExp {V₁ V₂ : Type*} (α₁ : V₁ →₀ ℕ) (α₂ : V₂ →₀ ℕ) :
    splitRight (combineExp α₁ α₂) = α₂ := by
  ext v; simp

/-- Combining `splitLeft α` and `splitRight α` reconstructs `α`. -/
@[simp]
lemma combineExp_splitLeft_splitRight {V₁ V₂ : Type*} (α : V₁ ⊕ V₂ →₀ ℕ) :
    combineExp (splitLeft α) (splitRight α) = α := by
  ext (v | v) <;> simp

/-- `splitLeft` of `0` is `0`. -/
@[simp]
lemma splitLeft_zero {V₁ V₂ : Type*} : splitLeft (0 : V₁ ⊕ V₂ →₀ ℕ) = 0 := by
  ext v; simp

/-- `splitRight` of `0` is `0`. -/
@[simp]
lemma splitRight_zero {V₁ V₂ : Type*} : splitRight (0 : V₁ ⊕ V₂ →₀ ℕ) = 0 := by
  ext v; simp

/-- `combineExp 0 0 = 0`. -/
@[simp]
lemma combineExp_zero {V₁ V₂ : Type*} :
    combineExp (0 : V₁ →₀ ℕ) (0 : V₂ →₀ ℕ) = 0 := by
  ext (v | v) <;> simp

/-- `splitLeft` distributes over addition. -/
@[simp]
lemma splitLeft_add {V₁ V₂ : Type*} (α β : V₁ ⊕ V₂ →₀ ℕ) :
    splitLeft (α + β) = splitLeft α + splitLeft β := by
  ext v; simp

/-- `splitRight` distributes over addition. -/
@[simp]
lemma splitRight_add {V₁ V₂ : Type*} (α β : V₁ ⊕ V₂ →₀ ℕ) :
    splitRight (α + β) = splitRight α + splitRight β := by
  ext v; simp

/-- `combineExp` is additive in both arguments. -/
lemma combineExp_add {V₁ V₂ : Type*} (α₁ β₁ : V₁ →₀ ℕ) (α₂ β₂ : V₂ →₀ ℕ) :
    combineExp (α₁ + β₁) (α₂ + β₂) = combineExp α₁ α₂ + combineExp β₁ β₂ := by
  ext (v | v) <;> simp

/-- Componentwise order on `combineExp`. -/
lemma combineExp_le_iff {V₁ V₂ : Type*} {α₁ β₁ : V₁ →₀ ℕ} {α₂ β₂ : V₂ →₀ ℕ} :
    combineExp α₁ α₂ ≤ combineExp β₁ β₂ ↔ α₁ ≤ β₁ ∧ α₂ ≤ β₂ := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩, fun ⟨h₁, h₂⟩ x ↦ ?_⟩
  · simpa using h (Sum.inl v)
  · simpa using h (Sum.inr v)
  · rcases x with v | v
    · simp [h₁ v]
    · simp [h₂ v]

/-- Monomial splitting: `monomial (combineExp α₁ α₂) 1` factors as a product of renamed
monomials from `V₁` and `V₂`. -/
theorem monomial_combineExp_eq_mul {V₁ V₂ R : Type*} [CommSemiring R]
    (α₁ : V₁ →₀ ℕ) (α₂ : V₂ →₀ ℕ) :
    monomial (combineExp α₁ α₂) (1 : R) =
      rename Sum.inl (monomial α₁ (1 : R)) * rename Sum.inr (monomial α₂ (1 : R)) := by
  rw [combineExp_def, rename_monomial, rename_monomial, monomial_mul_monomial, one_mul]

/-- Total exponent sum of `combineExp α₁ α₂` equals the sum of component exponent sums. -/
theorem sum_combineExp {V₁ V₂ : Type*} (α₁ : V₁ →₀ ℕ) (α₂ : V₂ →₀ ℕ) :
    ((combineExp α₁ α₂).sum fun _ e ↦ e) = (α₁.sum fun _ e ↦ e) + (α₂.sum fun _ e ↦ e) := by
  classical
  rw [combineExp_def, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

/-- Over `[Nontrivial R]`, total degree of `monomial (combineExp α₁ α₂) 1` adds component
degrees. -/
theorem totalDegree_monomial_combineExp {V₁ V₂ R : Type*} [CommSemiring R] [Nontrivial R]
    (α₁ : V₁ →₀ ℕ) (α₂ : V₂ →₀ ℕ) :
    (monomial (combineExp α₁ α₂) (1 : R)).totalDegree =
      (monomial α₁ (1 : R)).totalDegree + (monomial α₂ (1 : R)).totalDegree := by
  rw [totalDegree_monomial _ (one_ne_zero : (1 : R) ≠ 0),
    totalDegree_monomial _ (one_ne_zero : (1 : R) ≠ 0),
    totalDegree_monomial _ (one_ne_zero : (1 : R) ≠ 0), sum_combineExp]

private lemma support_monomial_one_ds {V R : Type*} [CommSemiring R] [Nontrivial R]
    (α : V →₀ ℕ) : (monomial α (1 : R)).support = {α} := by
  classical rw [support_monomial, ite_eq_right_iff.mpr (fun h ↦ (one_ne_zero h).elim)]

/-- Mapping a monomial ideal along any variable renaming `rename f` yields a monomial ideal. -/
theorem isMonomialIdeal_map_rename {V₁ V₂ R : Type*} [CommSemiring R] (f : V₁ → V₂)
    {J : Ideal (MvPolynomial V₁ R)} (hJ : IsMonomialIdeal J) :
    IsMonomialIdeal (J.map (rename f).toRingHom) := by
  rw [hJ.eq_span_monomial, Ideal.map_span]
  have him : (rename f).toRingHom '' ((fun α : V₁ →₀ ℕ ↦ monomial α (1 : R)) ''
        {α : V₁ →₀ ℕ | monomial α (1 : R) ∈ J}) =
      (fun β : V₂ →₀ ℕ ↦ monomial β (1 : R)) ''
        (Finsupp.mapDomain f '' {α : V₁ →₀ ℕ | monomial α (1 : R) ∈ J}) := by
    ext p
    simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      exact ⟨α.mapDomain f, ⟨α, hα, rfl⟩, (rename_monomial f α 1).symm⟩
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      exact ⟨monomial α 1, ⟨α, hα, rfl⟩, rename_monomial f α 1⟩
  rw [him]
  exact isMonomialIdeal_span_monomial_image _

/-- The disjoint sum `sumLift J K` of two monomial ideals is a monomial ideal. -/
theorem isMonomialIdeal_sumLift {V₁ V₂ R : Type*} [CommSemiring R]
    {J : Ideal (MvPolynomial V₁ R)} {K : Ideal (MvPolynomial V₂ R)}
    (hJ : IsMonomialIdeal J) (hK : IsMonomialIdeal K) :
    IsMonomialIdeal (sumLift J K) := by
  rw [sumLift_def]
  exact (isMonomialIdeal_map_rename Sum.inl hJ).sup (isMonomialIdeal_map_rename Sum.inr hK)

/-- Disjoint sum of coordinate variable ideals is the coordinate variable ideal on the disjoint
union of variable subsets. -/
theorem sumLift_coordVarIdeal {V₁ V₂ R : Type*} [CommSemiring R] (S₁ : Set V₁) (S₂ : Set V₂) :
    sumLift (coordVarIdeal R S₁) (coordVarIdeal R S₂) =
      coordVarIdeal R (Sum.inl '' S₁ ∪ Sum.inr '' S₂) := by
  rw [sumLift_def, coordVarIdeal_def, coordVarIdeal_def, coordVarIdeal_def,
    Ideal.map_span, Ideal.map_span, ← Ideal.span_union]
  congr 1
  ext p
  simp only [Set.mem_union, Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · rintro (⟨_, ⟨v, hv, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl v, Or.inl ⟨v, hv, rfl⟩, (rename_X Sum.inl v).symm⟩
    · exact ⟨Sum.inr w, Or.inr ⟨w, hw, rfl⟩, (rename_X Sum.inr w).symm⟩
  · rintro ⟨x, (⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩), rfl⟩
    · exact Or.inl ⟨X v, ⟨v, hv, rfl⟩, rename_X Sum.inl v⟩
    · exact Or.inr ⟨X w, ⟨w, hw, rfl⟩, rename_X Sum.inr w⟩

/-- Over `[Nontrivial R]`, a monic monomial `monomial α 1` lies in `J.map (rename Sum.inl)`
for a monomial ideal `J` iff `monomial (splitLeft α) 1 ∈ J`. -/
theorem monomial_one_mem_map_rename_inl_iff {V₁ V₂ R : Type*} [CommSemiring R] [Nontrivial R]
    {J : Ideal (MvPolynomial V₁ R)} (hJ : IsMonomialIdeal J) {α : V₁ ⊕ V₂ →₀ ℕ} :
    monomial α (1 : R) ∈ J.map (rename Sum.inl).toRingHom ↔
      monomial (splitLeft α) (1 : R) ∈ J := by
  constructor
  · intro hmem
    rw [hJ.eq_span_monomial, Ideal.map_span] at hmem
    have him : (rename Sum.inl).toRingHom '' ((fun γ : V₁ →₀ ℕ ↦ monomial γ (1 : R)) ''
          {γ : V₁ →₀ ℕ | monomial γ (1 : R) ∈ J}) =
        (fun δ : V₁ ⊕ V₂ →₀ ℕ ↦ monomial δ (1 : R)) ''
          (Finsupp.mapDomain Sum.inl '' {γ : V₁ →₀ ℕ | monomial γ (1 : R) ∈ J}) := by
      ext p
      simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      constructor
      · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
        exact ⟨γ.mapDomain Sum.inl, ⟨γ, hγ, rfl⟩, (rename_monomial Sum.inl γ 1).symm⟩
      · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
        exact ⟨monomial γ 1, ⟨γ, hγ, rfl⟩, rename_monomial Sum.inl γ 1⟩
    rw [him, mem_ideal_span_monomial_image, support_monomial_one_ds] at hmem
    obtain ⟨_, ⟨γ, hγ, rfl⟩, hle⟩ := hmem α (Finset.mem_singleton_self α)
    refine monomial_one_mem_of_le (fun v ↦ ?_) hγ
    have hv := hle (Sum.inl v)
    classical
    rwa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at hv
  · intro hmem
    rw [← combineExp_splitLeft_splitRight α, monomial_combineExp_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hmem)

/-- Over `[Nontrivial R]`, a monic monomial `monomial α 1` lies in `K.map (rename Sum.inr)`
for a monomial ideal `K` iff `monomial (splitRight α) 1 ∈ K`. -/
theorem monomial_one_mem_map_rename_inr_iff {V₁ V₂ R : Type*} [CommSemiring R] [Nontrivial R]
    {K : Ideal (MvPolynomial V₂ R)} (hK : IsMonomialIdeal K) {α : V₁ ⊕ V₂ →₀ ℕ} :
    monomial α (1 : R) ∈ K.map (rename Sum.inr).toRingHom ↔
      monomial (splitRight α) (1 : R) ∈ K := by
  constructor
  · intro hmem
    rw [hK.eq_span_monomial, Ideal.map_span] at hmem
    have him : (rename Sum.inr).toRingHom '' ((fun γ : V₂ →₀ ℕ ↦ monomial γ (1 : R)) ''
          {γ : V₂ →₀ ℕ | monomial γ (1 : R) ∈ K}) =
        (fun δ : V₁ ⊕ V₂ →₀ ℕ ↦ monomial δ (1 : R)) ''
          (Finsupp.mapDomain Sum.inr '' {γ : V₂ →₀ ℕ | monomial γ (1 : R) ∈ K}) := by
      ext p
      simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      constructor
      · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
        exact ⟨γ.mapDomain Sum.inr, ⟨γ, hγ, rfl⟩, (rename_monomial Sum.inr γ 1).symm⟩
      · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
        exact ⟨monomial γ 1, ⟨γ, hγ, rfl⟩, rename_monomial Sum.inr γ 1⟩
    rw [him, mem_ideal_span_monomial_image, support_monomial_one_ds] at hmem
    obtain ⟨_, ⟨γ, hγ, rfl⟩, hle⟩ := hmem α (Finset.mem_singleton_self α)
    refine monomial_one_mem_of_le (fun v ↦ ?_) hγ
    have hv := hle (Sum.inr v)
    classical
    rwa [Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hv
  · intro hmem
    rw [← combineExp_splitLeft_splitRight α, monomial_combineExp_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hmem)

private lemma sup_pow_eq_iSup_range {A : Type*} [CommSemiring A] (I₁ I₂ : Ideal A) (t : ℕ) :
    (I₁ ⊔ I₂) ^ t = ⨆ i ∈ Finset.range (t + 1), I₁ ^ i * I₂ ^ (t - i) := by
  induction t with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    refine le_antisymm ?_ le_top
    have h0 : (⊤ : Ideal A) = I₁ ^ 0 * I₂ ^ (0 - 0) := by
      rw [Nat.sub_zero, pow_zero, pow_zero, Ideal.one_eq_top, Ideal.top_mul]
    rw [h0]
    exact le_iSup₂ (f := fun i _ ↦ I₁ ^ i * I₂ ^ (0 - i)) 0 (Finset.mem_range.mpr Nat.one_pos)
  | succ t ih =>
    have hdist (C : Ideal A) :
        (⨆ i ∈ Finset.range (t + 1), I₁ ^ i * I₂ ^ (t - i)) * C =
          ⨆ i ∈ Finset.range (t + 1), (I₁ ^ i * I₂ ^ (t - i)) * C := by
      simp only [Ideal.iSup_mul]
    rw [pow_succ, ih, Ideal.mul_sup, hdist I₁, hdist I₂]
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · refine iSup₂_le fun i hi ↦ ?_
        have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : t - i = t + 1 - (i + 1) := by omega
        calc
          I₁ ^ i * I₂ ^ (t - i) * I₁ = I₁ ^ (i + 1) * I₂ ^ (t + 1 - (i + 1)) := by
            rw [mul_right_comm, ← pow_succ, hsub]
          _ ≤ ⨆ j ∈ Finset.range (t + 2), I₁ ^ j * I₂ ^ (t + 1 - j) :=
            le_iSup₂ (f := fun j _ ↦ I₁ ^ j * I₂ ^ (t + 1 - j)) (i + 1)
              (Finset.mem_range.mpr (by omega))
      · refine iSup₂_le fun i hi ↦ ?_
        have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : t - i + 1 = t + 1 - i := by omega
        calc
          I₁ ^ i * I₂ ^ (t - i) * I₂ = I₁ ^ i * I₂ ^ (t + 1 - i) := by
            rw [mul_assoc, ← pow_succ, hsub]
          _ ≤ ⨆ j ∈ Finset.range (t + 2), I₁ ^ j * I₂ ^ (t + 1 - j) :=
            le_iSup₂ (f := fun j _ ↦ I₁ ^ j * I₂ ^ (t + 1 - j)) i
              (Finset.mem_range.mpr (by omega))
    · refine iSup₂_le fun j hj ↦ ?_
      have hj' : j ≤ t + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      cases j with
      | zero =>
        have hle : I₁ ^ 0 * I₂ ^ t ≤
            ⨆ i ∈ Finset.range (t + 1), (I₁ ^ i * I₂ ^ (t - i)) :=
          le_iSup₂ (f := fun i _ ↦ I₁ ^ i * I₂ ^ (t - i)) 0 (Finset.mem_range.mpr (by omega))
        calc
          I₁ ^ 0 * I₂ ^ (t + 1) = (I₁ ^ 0 * I₂ ^ t) * I₂ := by
            rw [pow_succ, mul_assoc]
          _ ≤ (⨆ i ∈ Finset.range (t + 1), I₁ ^ i * I₂ ^ (t - i)) * I₂ :=
            Ideal.mul_mono_left hle
          _ = ⨆ i ∈ Finset.range (t + 1), I₁ ^ i * I₂ ^ (t - i) * I₂ := hdist I₂
          _ ≤ _ := le_sup_right
      | succ i =>
        have hit : i ≤ t := by omega
        have hsub : t + 1 - (i + 1) = t - i := by omega
        have hle : I₁ ^ i * I₂ ^ (t - i) ≤
            ⨆ m ∈ Finset.range (t + 1), I₁ ^ m * I₂ ^ (t - m) :=
          le_iSup₂ (f := fun m _ ↦ I₁ ^ m * I₂ ^ (t - m)) i (Finset.mem_range.mpr (by omega))
        calc
          I₁ ^ (i + 1) * I₂ ^ (t + 1 - (i + 1)) = (I₁ ^ i * I₂ ^ (t - i)) * I₁ := by
            rw [pow_succ, hsub, mul_right_comm]
          _ ≤ (⨆ m ∈ Finset.range (t + 1), I₁ ^ m * I₂ ^ (t - m)) * I₁ :=
            Ideal.mul_mono_left hle
          _ = ⨆ m ∈ Finset.range (t + 1), I₁ ^ m * I₂ ^ (t - m) * I₁ := hdist I₁
          _ ≤ _ := le_sup_left

private lemma monomial_one_mem_iSup_range_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {M : ℕ → Ideal (MvPolynomial V R)} (hM : ∀ i, IsMonomialIdeal (M i))
    {t : ℕ} {α : V →₀ ℕ} :
    monomial α (1 : R) ∈ ⨆ i ∈ Finset.range (t + 1), M i ↔
      ∃ i ≤ t, monomial α (1 : R) ∈ M i := by
  have heq : (⨆ i ∈ Finset.range (t + 1), M i) =
      Ideal.span ((fun m ↦ monomial m (1 : R)) ''
        ⋃ i ∈ Finset.range (t + 1), {m : V →₀ ℕ | monomial m (1 : R) ∈ M i}) := by
    simp only [Set.image_iUnion, Ideal.span_iUnion]
    exact iSup_congr fun i ↦ iSup_congr fun _ ↦ (hM i).eq_span_monomial
  rw [heq, mem_ideal_span_monomial_image, support_monomial_one_ds]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_iUnion, Set.mem_ofPred_eq,
    Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨m, ⟨i, hi, hm⟩, hle⟩ ↦ ⟨i, hi, monomial_one_mem_of_le hle hm⟩,
    fun ⟨i, hi, hα⟩ ↦ ⟨α, ⟨i, hi, hα⟩, le_rfl⟩⟩

private lemma monomial_one_mem_map_inl_mul_map_inr_iff {V₁ V₂ R : Type*} [CommSemiring R]
    [Nontrivial R] {A : Ideal (MvPolynomial V₁ R)} {B : Ideal (MvPolynomial V₂ R)}
    (hA : IsMonomialIdeal A) (hB : IsMonomialIdeal B)
    (α₁ : V₁ →₀ ℕ) (α₂ : V₂ →₀ ℕ) :
    monomial (combineExp α₁ α₂) (1 : R) ∈
        A.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom *
          B.map (rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom ↔
      monomial α₁ (1 : R) ∈ A ∧ monomial α₂ (1 : R) ∈ B := by
  have hA' : IsMonomialIdeal (A.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom) :=
    isMonomialIdeal_map_rename Sum.inl hA
  have hB' : IsMonomialIdeal (B.map (rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom) :=
    isMonomialIdeal_map_rename Sum.inr hB
  rw [← mem_monomialUpperSet_iff, hA'.mem_monomialUpperSet_mul_iff hB']
  constructor
  · rintro ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩
    rw [mem_monomialUpperSet_iff, monomial_one_mem_map_rename_inl_iff hA] at hγ₁
    rw [mem_monomialUpperSet_iff, monomial_one_mem_map_rename_inr_iff hB] at hγ₂
    refine ⟨monomial_one_mem_of_le (fun v ↦ ?_) hγ₁, monomial_one_mem_of_le (fun v ↦ ?_) hγ₂⟩
    · have h1 := hle (Sum.inl v)
      rw [Finsupp.add_apply, combineExp_apply_inl] at h1
      exact (Nat.le_add_right _ _).trans h1
    · have h2 := hle (Sum.inr v)
      rw [Finsupp.add_apply, combineExp_apply_inr] at h2
      exact (Nat.le_add_left _ _).trans h2
  · rintro ⟨h1, h2⟩
    refine ⟨α₁.mapDomain Sum.inl, ?_, α₂.mapDomain Sum.inr, ?_, le_rfl⟩
    · rw [mem_monomialUpperSet_iff, ← rename_monomial]
      exact Ideal.mem_map_of_mem _ h1
    · rw [mem_monomialUpperSet_iff, ← rename_monomial]
      exact Ideal.mem_map_of_mem _ h2

/-- Over `[Nontrivial R]`, a monic monomial `monomial (combineExp α₁ α₂) 1` belongs to
`(sumLift J K) ^ t` iff `monomial α₁ 1 ∈ J ^ i` and `monomial α₂ 1 ∈ K ^ (t - i)` for some
`i ≤ t`. -/
theorem monomial_one_mem_sumLift_pow_iff {V₁ V₂ R : Type*} [CommSemiring R] [Nontrivial R]
    {J : Ideal (MvPolynomial V₁ R)} {K : Ideal (MvPolynomial V₂ R)}
    (hJ : IsMonomialIdeal J) (hK : IsMonomialIdeal K)
    {α₁ : V₁ →₀ ℕ} {α₂ : V₂ →₀ ℕ} {t : ℕ} :
    monomial (combineExp α₁ α₂) (1 : R) ∈ (sumLift J K) ^ t ↔
      ∃ i ≤ t, monomial α₁ (1 : R) ∈ J ^ i ∧ monomial α₂ (1 : R) ∈ K ^ (t - i) := by
  rw [sumLift_def, sup_pow_eq_iSup_range]
  have hM : ∀ i : ℕ, IsMonomialIdeal
      ((J.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom) ^ i *
        (K.map (rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom) ^ (t - i)) := fun i ↦
    ((isMonomialIdeal_map_rename Sum.inl hJ).pow i).mul
      ((isMonomialIdeal_map_rename Sum.inr hK).pow (t - i))
  rw [monomial_one_mem_iSup_range_iff hM]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [← Ideal.map_pow, ← Ideal.map_pow]
  exact monomial_one_mem_map_inl_mul_map_inr_iff (hJ.pow i) (hK.pow (t - i)) α₁ α₂

end SumLiftAndSplitting

/-! ### 2. Variable-Renaming Equivalence and Inert-Variable Invariance -/

section RenameAndInertInvariance

private lemma mem_map_ringEquiv_iff {A B : Type*} [CommSemiring A] [CommSemiring B]
    (e : A ≃+* B) {I : Ideal A} {y : B} :
    y ∈ I.map e.toRingHom ↔ e.symm y ∈ I := by
  constructor
  · intro hy
    have hmem : e.symm y ∈ (I.map e.toRingHom).map e.symm.toRingHom :=
      Ideal.mem_map_of_mem _ hy
    rw [Ideal.map_map] at hmem
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id A :=
      RingHom.ext fun x ↦ e.symm_apply_apply x
    rwa [hcomp, Ideal.map_id] at hmem
  · intro hy
    have hmem : e (e.symm y) ∈ I.map e.toRingHom := Ideal.mem_map_of_mem _ hy
    rwa [e.apply_symm_apply] at hmem

private lemma isPrime_map_ringEquiv_iff {A B : Type*} [CommSemiring A] [CommSemiring B]
    (e : A ≃+* B) {P : Ideal A} :
    (P.map e.toRingHom).IsPrime ↔ P.IsPrime := by
  constructor
  · intro hQ
    have hcomap : (P.map e.toRingHom).comap e.toRingHom = P := by
      ext x
      rw [Ideal.mem_comap, mem_map_ringEquiv_iff]
      change e.symm (e x) ∈ P ↔ x ∈ P
      rw [e.symm_apply_apply]
    exact hcomap ▸ hQ.comap e.toRingHom
  · intro hP
    refine ⟨fun htop ↦ hP.ne_top ?_, fun {x y} hxy ↦ ?_⟩
    · rw [Ideal.eq_top_iff_one, mem_map_ringEquiv_iff, map_one] at htop
      exact (Ideal.eq_top_iff_one P).mpr htop
    · rw [mem_map_ringEquiv_iff, map_mul] at hxy
      rcases hP.mem_or_mem hxy with hx | hy
      · exact Or.inl ((mem_map_ringEquiv_iff e).mpr hx)
      · exact Or.inr ((mem_map_ringEquiv_iff e).mpr hy)

private lemma colon_singleton_map_ringEquiv {A B : Type*} [CommSemiring A] [CommSemiring B]
    (e : A ≃+* B) (I : Ideal A) (f : A) :
    (I.map e.toRingHom).colon {e f} = (I.colon {f}).map e.toRingHom := by
  ext y
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_map_ringEquiv_iff,
    mem_map_ringEquiv_iff, Submodule.mem_colon_singleton, smul_eq_mul, map_mul,
    e.symm_apply_apply]

private lemma radical_map_ringEquiv {A B : Type*} [CommSemiring A] [CommSemiring B]
    (e : A ≃+* B) (I : Ideal A) :
    (I.map e.toRingHom).radical = I.radical.map e.toRingHom := by
  ext y
  rw [Ideal.mem_radical_iff, mem_map_ringEquiv_iff, Ideal.mem_radical_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [mem_map_ringEquiv_iff, map_pow] at hn
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (mem_map_ringEquiv_iff e).mpr (by rwa [map_pow])⟩

private lemma mem_associatedPrimes_map_ringEquiv_iff {A B : Type*} [CommSemiring A]
    [CommSemiring B] (e : A ≃+* B) {I P : Ideal A} :
    P.map e.toRingHom ∈ (I.map e.toRingHom).associatedPrimes ↔ P ∈ I.associatedPrimes := by
  change (I.map e.toRingHom).IsAssociatedPrime (P.map e.toRingHom) ↔ I.IsAssociatedPrime P
  rw [Submodule.isAssociatedPrime_def, Submodule.isAssociatedPrime_def,
    isPrime_map_ringEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, ?_⟩
    have hy' : P.map e.toRingHom = (I.colon {e.symm y}).radical.map e.toRingHom := by
      rw [← radical_map_ringEquiv, ← colon_singleton_map_ringEquiv, e.apply_symm_apply]
      exact hy
    ext x
    have hx := congrArg (e x ∈ ·) hy'
    simp only [mem_map_ringEquiv_iff, e.symm_apply_apply] at hx
    exact eq_iff_iff.mp hx
  · rintro ⟨f, hf⟩
    refine ⟨e f, ?_⟩
    rw [colon_singleton_map_ringEquiv, radical_map_ringEquiv, ← hf]

/-- Local `v`-number is invariant under variable equivalence `rename e`. -/
theorem localVNumber_renameEquiv {V₁ V₂ R : Type*} [CommSemiring R] (e : V₁ ≃ V₂)
    (I P : Ideal (MvPolynomial V₁ R)) :
    localVNumber (I.map (rename e).toRingHom) (P.map (rename e).toRingHom) =
      localVNumber I P := by
  let φ : MvPolynomial V₁ R ≃+* MvPolynomial V₂ R := (renameEquiv R e).toRingEquiv
  have hφ : φ.toRingHom = (rename e).toRingHom := (rfl)
  rw [localVNumber_def, localVNumber_def, ← hφ]
  congr 1
  ext d
  simp only [MvPolynomial.mem_vNumberSet_iff]
  constructor
  · rintro ⟨g, hg_hom, hg⟩
    refine ⟨φ.symm g, hg_hom.rename_isHomogeneous (f := e.symm), ?_⟩
    have hcol : (I.colon {φ.symm g}).map φ.toRingHom = P.map φ.toRingHom := by
      rw [← colon_singleton_map_ringEquiv, φ.apply_symm_apply, hg]
    ext x
    have hx := congrArg (φ x ∈ ·) hcol
    simp only [mem_map_ringEquiv_iff, φ.symm_apply_apply] at hx
    exact eq_iff_iff.mp hx
  · rintro ⟨f, hf_hom, hf⟩
    refine ⟨φ f, hf_hom.rename_isHomogeneous (f := e), ?_⟩
    rw [colon_singleton_map_ringEquiv, hf]

/-- Global `v`-number is invariant under variable equivalence `rename e`. -/
theorem vNumber_renameEquiv {V₁ V₂ R : Type*} [CommSemiring R] (e : V₁ ≃ V₂)
    (I : Ideal (MvPolynomial V₁ R)) :
    vNumber (I.map (rename e).toRingHom) = vNumber I := by
  let φ : MvPolynomial V₁ R ≃+* MvPolynomial V₂ R := (renameEquiv R e).toRingEquiv
  have hφ : φ.toRingHom = (rename e).toRingHom := (rfl)
  rw [vNumber_def, vNumber_def, ← hφ]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, hQ, g, hg_hom, hg⟩
    have hQmap : (Q.comap φ.toRingHom).map φ.toRingHom = Q := by
      ext y
      rw [mem_map_ringEquiv_iff, Ideal.mem_comap]
      change φ (φ.symm y) ∈ Q ↔ y ∈ Q
      rw [φ.apply_symm_apply]
    have hP : Q.comap φ.toRingHom ∈ I.associatedPrimes := by
      rw [← mem_associatedPrimes_map_ringEquiv_iff φ, hQmap]
      exact hQ
    refine ⟨Q.comap φ.toRingHom, hP, φ.symm g, hg_hom.rename_isHomogeneous (f := e.symm), ?_⟩
    have hcol : (I.colon {φ.symm g}).map φ.toRingHom =
        (Q.comap φ.toRingHom).map φ.toRingHom := by
      rw [← colon_singleton_map_ringEquiv, φ.apply_symm_apply, hQmap, hg]
    ext x
    have hx := congrArg (φ x ∈ ·) hcol
    simp only [mem_map_ringEquiv_iff, φ.symm_apply_apply] at hx
    exact eq_iff_iff.mp hx
  · rintro ⟨P, hP, f, hf_hom, hf⟩
    refine ⟨P.map φ.toRingHom, (mem_associatedPrimes_map_ringEquiv_iff φ).mpr hP,
      φ f, hf_hom.rename_isHomogeneous (f := e), ?_⟩
    rw [colon_singleton_map_ringEquiv, hf]

/-- The `v`-stabilization index is invariant under variable equivalence `rename e`. -/
theorem vStabIndex_renameEquiv {V₁ V₂ R : Type*} [CommSemiring R] (e : V₁ ≃ V₂)
    (I : Ideal (MvPolynomial V₁ R)) :
    vStabIndex (I.map (rename e).toRingHom) = vStabIndex I := by
  rw [vStabIndex_def, vStabIndex_def]
  have hpow (t : ℕ) : vNumber ((I.map (rename e).toRingHom) ^ t) = vNumber (I ^ t) := by
    rw [← Ideal.map_pow, vNumber_renameEquiv]
  simp only [hpow]

/-- Swapping the two summands via `Equiv.sumComm` sends `sumLift J K` to `sumLift K J`. -/
theorem sumLift_map_sumComm {V₁ V₂ R : Type*} [CommSemiring R]
    (J : Ideal (MvPolynomial V₁ R)) (K : Ideal (MvPolynomial V₂ R)) :
    (sumLift J K).map (rename (Equiv.sumComm V₁ V₂)).toRingHom = sumLift K J := by
  rw [sumLift_def, sumLift_def, Ideal.map_sup, Ideal.map_map, Ideal.map_map, sup_comm]
  have hinl : (rename (Equiv.sumComm V₁ V₂)).toRingHom.comp (rename Sum.inl).toRingHom =
      (rename (R := R) Sum.inr).toRingHom := by
    ext r <;> simp
  have hinr : (rename (Equiv.sumComm V₁ V₂)).toRingHom.comp (rename Sum.inr).toRingHom =
      (rename (R := R) Sum.inl).toRingHom := by
    ext r <;> simp
  rw [hinl, hinr]

/-- Powers of `sumLift J ⊥` coincide with renamed powers of `J`. -/
theorem sumLift_bot_right_pow {V₁ V₂ R : Type*} [CommSemiring R]
    (J : Ideal (MvPolynomial V₁ R)) (t : ℕ) :
    (sumLift J (⊥ : Ideal (MvPolynomial V₂ R))) ^ t =
      (J ^ t).map (rename Sum.inl).toRingHom := by
  rw [sumLift_def, Ideal.map_bot, sup_bot_eq, Ideal.map_pow]

/-- Powers of `sumLift ⊥ K` coincide with renamed powers of `K`. -/
theorem sumLift_bot_left_pow {V₁ V₂ R : Type*} [CommSemiring R]
    (K : Ideal (MvPolynomial V₂ R)) (t : ℕ) :
    (sumLift (⊥ : Ideal (MvPolynomial V₁ R)) K) ^ t =
      (K ^ t).map (rename Sum.inr).toRingHom := by
  rw [sumLift_def, Ideal.map_bot, bot_sup_eq, Ideal.map_pow]

private lemma colon_map_rename_inl_eq {V₁ V₂ R : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial V₁ R)} (hI : IsMonomialIdeal I) (β : V₁ ⊕ V₂ →₀ ℕ) :
    (I.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom).colon {monomial β (1 : R)} =
      (I.colon {monomial (splitLeft β) (1 : R)}).map
        (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom := by
  have hI' : IsMonomialIdeal (I.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom) :=
    isMonomialIdeal_map_rename Sum.inl hI
  have hL : IsMonomialIdeal
      ((I.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom).colon {monomial β (1 : R)}) :=
    hI'.isMonomialIdeal_colon_singleton_monomial β
  have hR : IsMonomialIdeal
      ((I.colon {monomial (splitLeft β) (1 : R)}).map
        (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom) :=
    isMonomialIdeal_map_rename Sum.inl (hI.isMonomialIdeal_colon_singleton_monomial (splitLeft β))
  refine (hL.ext_iff hR).mpr fun γ ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul,
    monomial_one_mem_map_rename_inl_iff hI,
    monomial_one_mem_map_rename_inl_iff (hI.isMonomialIdeal_colon_singleton_monomial _),
    splitLeft_add, Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul]

private lemma comap_map_rename_inl {V₁ : Type*} (V₂ : Type*) {R : Type*} [CommSemiring R]
    (Q : Ideal (MvPolynomial V₁ R)) :
    (Q.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom).comap
        (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom = Q := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ Ideal.mem_map_of_mem _ hx)
  rw [Ideal.mem_comap] at hx
  have hmem := Ideal.mem_map_of_mem
    (killCompl (R := R) (Sum.inl_injective : Function.Injective (Sum.inl : V₁ → V₁ ⊕ V₂))).toRingHom
    hx
  rw [Ideal.map_map] at hmem
  have hcomp :
      (killCompl (R := R)
          (Sum.inl_injective : Function.Injective (Sum.inl : V₁ → V₁ ⊕ V₂))).toRingHom.comp
        (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom = RingHom.id _ :=
    RingHom.ext fun p ↦ killCompl_rename_app Sum.inl_injective p
  rw [← RingHom.comp_apply, hcomp, Ideal.map_id, RingHom.id_apply] at hmem
  exact hmem

/-- `vNumber` of a proper monomial ideal is invariant under adding inert variables (`rename inl`).
-/
theorem vNumber_map_rename_inl {V₁ V₂ k : Type*} [Finite V₁] [Finite V₂] [Field k]
    {I : Ideal (MvPolynomial V₁ k)} (hI : IsMonomialIdeal I) (hIne : I ≠ ⊤) :
    vNumber (I.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom) = vNumber I := by
  let I' := I.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom
  have hI' : IsMonomialIdeal I' := isMonomialIdeal_map_rename Sum.inl hI
  have hI'ne : I' ≠ ⊤ := fun htop ↦ hIne (by
    have hcom := congrArg (Ideal.comap (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom) htop
    rwa [comap_map_rename_inl V₂, Ideal.comap_top] at hcom)
  refine le_antisymm ?_ ?_
  · obtain ⟨S, α, hP, hcol, hdeg⟩ := exists_monomial_witness_vNumber hI hIne
    have hcol' : I'.colon {monomial (combineExp α (0 : V₂ →₀ ℕ)) (1 : k)} =
        coordVarIdeal k (Sum.inl '' S) := by
      rw [colon_map_rename_inl_eq hI, splitLeft_combineExp, hcol, coordVarIdeal_def,
        coordVarIdeal_def, Ideal.map_span]
      congr 1
      ext p
      simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨Sum.inl v, ⟨v, hv, rfl⟩, (rename_X Sum.inl v).symm⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨X v, ⟨v, hv, rfl⟩, rename_X Sum.inl v⟩
    have hP' : coordVarIdeal k (Sum.inl '' S) ∈ I'.associatedPrimes :=
      mem_associatedPrimes_of_colon_eq (isPrime_coordVarIdeal k _) hcol'
    have hdeg' : (monomial (combineExp α (0 : V₂ →₀ ℕ)) (1 : k)).totalDegree = vNumber I := by
      rw [totalDegree_monomial_combineExp, ← one_def, totalDegree_one, add_zero, hdeg]
    exact hdeg' ▸ vNumber_le_totalDegree_of_monomial hP' hcol'
  · obtain ⟨T, β, hP', hcol', hdeg'⟩ := exists_monomial_witness_vNumber hI' hI'ne
    have hcolQ : (I.colon {monomial (splitLeft β) (1 : k)}).map
        (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom = coordVarIdeal k T := by
      rw [← colon_map_rename_inl_eq hI β, hcol']
    have hQeq : I.colon {monomial (splitLeft β) (1 : k)} =
        (coordVarIdeal k T).comap (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom := by
      rw [← hcolQ, comap_map_rename_inl V₂]
    have hQprime : (I.colon {monomial (splitLeft β) (1 : k)}).IsPrime :=
      hQeq ▸ (isPrime_coordVarIdeal k T).comap (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom
    have hQass : I.colon {monomial (splitLeft β) (1 : k)} ∈ I.associatedPrimes :=
      mem_associatedPrimes_of_colon_eq hQprime rfl
    have hle_deg : (monomial (splitLeft β) (1 : k)).totalDegree ≤
        (monomial β (1 : k)).totalDegree := by
      conv_rhs => rw [← combineExp_splitLeft_splitRight β, totalDegree_monomial_combineExp]
      exact Nat.le_add_right _ _
    exact (vNumber_le_totalDegree_of_monomial hQass rfl).trans (hle_deg.trans hdeg'.le)

/-- `vNumber` of powers of `sumLift J ⊥` equals `vNumber (J ^ t)` for `1 ≤ t`. -/
theorem vNumber_sumLift_bot_right {V₁ V₂ k : Type*} [Finite V₁] [Finite V₂] [Field k]
    {J : Ideal (MvPolynomial V₁ k)} (hJ : IsMonomialIdeal J) (hJne : J ≠ ⊤)
    {t : ℕ} (ht : 1 ≤ t) :
    vNumber ((sumLift J (⊥ : Ideal (MvPolynomial V₂ k))) ^ t) = vNumber (J ^ t) := by
  have hpow_ne : J ^ t ≠ ⊤ := fun htop ↦
    hJne (eq_top_iff.mpr (htop ▸ Ideal.pow_le_self (by omega)))
  rw [sumLift_bot_right_pow]
  exact vNumber_map_rename_inl (hJ.pow t) hpow_ne

/-- `vStabIndex` of `sumLift J ⊥` equals `vStabIndex J`. -/
theorem vStabIndex_sumLift_bot_right {V₁ V₂ k : Type*} [Finite V₁] [Finite V₂] [Field k]
    {J : Ideal (MvPolynomial V₁ k)} (hJ : IsMonomialIdeal J) (hJne : J ≠ ⊤) :
    vStabIndex (sumLift J (⊥ : Ideal (MvPolynomial V₂ k))) = vStabIndex J := by
  rw [vStabIndex_def, vStabIndex_def]
  congr 1
  ext t₀
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun ht₀ ↦ ?_
  exact exists₂_congr fun a b ↦ forall₂_congr fun t ht ↦ by
    rw [vNumber_sumLift_bot_right hJ hJne (ht₀.trans ht)]

/-- `vNumber` of powers of `sumLift ⊥ K` equals `vNumber (K ^ t)` for `1 ≤ t`. -/
theorem vNumber_sumLift_bot_left {V₁ V₂ k : Type*} [Finite V₁] [Finite V₂] [Field k]
    {K : Ideal (MvPolynomial V₂ k)} (hK : IsMonomialIdeal K) (hKne : K ≠ ⊤)
    {t : ℕ} (ht : 1 ≤ t) :
    vNumber ((sumLift (⊥ : Ideal (MvPolynomial V₁ k)) K) ^ t) = vNumber (K ^ t) := by
  have heq : vNumber ((sumLift (⊥ : Ideal (MvPolynomial V₁ k)) K) ^ t) =
      vNumber ((sumLift K (⊥ : Ideal (MvPolynomial V₁ k))) ^ t) := by
    rw [← vNumber_renameEquiv (Equiv.sumComm V₁ V₂), Ideal.map_pow, sumLift_map_sumComm]
  exact heq.trans (vNumber_sumLift_bot_right hK hKne ht)

/-- `vStabIndex` of `sumLift ⊥ K` equals `vStabIndex K`. -/
theorem vStabIndex_sumLift_bot_left {V₁ V₂ k : Type*} [Finite V₁] [Finite V₂] [Field k]
    {K : Ideal (MvPolynomial V₂ k)} (hK : IsMonomialIdeal K) (hKne : K ≠ ⊤) :
    vStabIndex (sumLift (⊥ : Ideal (MvPolynomial V₁ k)) K) = vStabIndex K := by
  have heq : vStabIndex (sumLift (⊥ : Ideal (MvPolynomial V₁ k)) K) =
      vStabIndex (sumLift K (⊥ : Ideal (MvPolynomial V₁ k))) := by
    rw [← vStabIndex_renameEquiv (Equiv.sumComm V₁ V₂), sumLift_map_sumComm]
  exact heq.trans (vStabIndex_sumLift_bot_right hK hKne)

end RenameAndInertInvariance

/-! ### 3. Ficarra–Marques Sum Formula (`[FM, Theorem 4.1]`) for Monomial Ideals -/

section FicarraMarques

private lemma exists_X_mem_of_monomial_colon_eq_prime {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (hIbot : I ≠ ⊥)
    {α : V →₀ ℕ} {p : Ideal (MvPolynomial V k)} (hp : p.IsPrime)
    (hcol : I.colon {monomial α 1} = p) :
    ∃ v : V, (X v : MvPolynomial V k) ∈ p := by
  have hI_le_p : I ≤ p := fun g hg ↦ by
    rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul]
    exact I.mul_mem_right _ hg
  have hex : ∃ g ∈ I, g ≠ 0 := by
    by_contra! hall
    apply hIbot
    rw [eq_bot_iff]
    exact fun g hg ↦ Ideal.mem_bot.mpr (hall g hg)
  obtain ⟨g, hgI, hgne⟩ := hex
  obtain ⟨β, hβ⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hgne)
  have hβp : monomial β (1 : k) ∈ p := hI_le_p (hI.mem_iff.mp hgI β hβ)
  rw [monomial_eq, map_one, one_mul, Finsupp.prod] at hβp
  obtain ⟨v, _, hv⟩ := hp.prod_mem_iff.mp hβp
  exact ⟨v, hp.mem_of_pow_mem (β v) hv⟩

private lemma pow_ne_bot_of_ne_bot {A : Type*} [CommRing A] [IsDomain A]
    {I : Ideal A} (hI : I ≠ ⊥) (t : ℕ) : I ^ t ≠ ⊥ := by
  induction t with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact top_ne_bot
  | succ t ih =>
    rw [pow_succ]
    intro hbot
    have hex₁ : ∃ x ∈ I ^ t, x ≠ 0 := by
      by_contra! hall
      exact ih (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx))
    have hex₂ : ∃ y ∈ I, y ≠ 0 := by
      by_contra! hall
      exact hI (eq_bot_iff.mpr fun y hy ↦ Ideal.mem_bot.mpr (hall y hy))
    obtain ⟨x, hx, hxne⟩ := hex₁
    obtain ⟨y, hy, hyne⟩ := hex₂
    have hxy : x * y ∈ I ^ t * I := Ideal.mul_mem_mul hx hy
    rw [hbot, Ideal.mem_bot] at hxy
    exact mul_ne_zero hxne hyne hxy

private lemma pow_ne_top_of_ne_top {A : Type*} [CommSemiring A]
    {I : Ideal A} (hI : I ≠ ⊤) {t : ℕ} (ht : 1 ≤ t) : I ^ t ≠ ⊤ :=
  fun htop ↦ hI (eq_top_iff.mpr (htop ▸ Ideal.pow_le_self (by omega)))

private lemma ideal_pow_mono_base {A : Type*} [CommSemiring A] {I₁ I₂ : Ideal A}
    (h : I₁ ≤ I₂) (n : ℕ) : I₁ ^ n ≤ I₂ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using Ideal.mul_mono ih h

/-- Colon formula for a product of component monomial witnesses in `(sumLift J K) ^ t`. -/
theorem sumLift_pow_colon_rename_mul {V₁ V₂ k : Type*} [Field k]
    {J : Ideal (MvPolynomial V₁ k)} {K : Ideal (MvPolynomial V₂ k)}
    (hJ : IsMonomialIdeal J) (hJbot : J ≠ ⊥)
    (hK : IsMonomialIdeal K) (hKbot : K ≠ ⊥)
    {t k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hkt : k₀ ≤ t)
    {p : Ideal (MvPolynomial V₁ k)} {q : Ideal (MvPolynomial V₂ k)}
    (hp : p.IsPrime) (hq : q.IsPrime)
    {α₁ : V₁ →₀ ℕ} {α₂ : V₂ →₀ ℕ}
    (hf₁ : (J ^ k₀).colon {monomial α₁ (1 : k)} = p)
    (hf₂ : (K ^ (t + 1 - k₀)).colon {monomial α₂ (1 : k)} = q) :
    ((sumLift J K) ^ t).colon
        {rename Sum.inl (monomial α₁ (1 : k)) * rename Sum.inr (monomial α₂ (1 : k))} =
      sumLift p q := by
  obtain ⟨v₁, hv₁⟩ := exists_X_mem_of_monomial_colon_eq_prime
    (hJ.pow k₀) (pow_ne_bot_of_ne_bot hJbot k₀) hp hf₁
  obtain ⟨v₂, hv₂⟩ := exists_X_mem_of_monomial_colon_eq_prime
    (hK.pow (t + 1 - k₀)) (pow_ne_bot_of_ne_bot hKbot (t + 1 - k₀)) hq hf₂
  have hX₁ : X v₁ * monomial α₁ (1 : k) ∈ J ^ k₀ := by
    rw [← smul_eq_mul, ← Submodule.mem_colon_singleton, hf₁]
    exact hv₁
  have hX₂ : X v₂ * monomial α₂ (1 : k) ∈ K ^ (t + 1 - k₀) := by
    rw [← smul_eq_mul, ← Submodule.mem_colon_singleton, hf₂]
    exact hv₂
  have hα₁_drop : monomial α₁ (1 : k) ∈ J ^ (k₀ - 1) :=
    colon_pow_drop_one_of_X_mul_mem hJ hk₀ hX₁
  have hα₂_drop : monomial α₂ (1 : k) ∈ K ^ (t - k₀) := by
    have hdrop := colon_pow_drop_one_of_X_mul_mem hK (by omega : 1 ≤ t + 1 - k₀) hX₂
    rwa [show t + 1 - k₀ - 1 = t - k₀ by omega] at hdrop
  rw [← monomial_combineExp_eq_mul]
  refine le_antisymm ?_ ?_
  · have hcol_mon : IsMonomialIdeal
        (((sumLift J K) ^ t).colon {monomial (combineExp α₁ α₂) (1 : k)}) :=
      ((isMonomialIdeal_sumLift hJ hK).pow t).isMonomialIdeal_colon_singleton_monomial _
    rw [hcol_mon.eq_span_monomial, Ideal.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    change monomial γ (1 : k) ∈
      ((sumLift J K) ^ t).colon {monomial (combineExp α₁ α₂) (1 : k)} at hγ
    rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial,
      one_mul, ← combineExp_splitLeft_splitRight γ, ← combineExp_add,
      monomial_one_mem_sumLift_pow_iff hJ hK] at hγ
    obtain ⟨i, _, hiJ, hiK⟩ := hγ
    dsimp only
    rw [← combineExp_splitLeft_splitRight γ, monomial_combineExp_eq_mul]
    by_cases hik : k₀ ≤ i
    · have hiJ' : monomial (splitLeft γ + α₁) (1 : k) ∈ J ^ k₀ := Ideal.pow_le_pow_right hik hiJ
      have hmem_p : monomial (splitLeft γ) (1 : k) ∈ p := by
        rw [← hf₁, Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul]
        exact hiJ'
      exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hmem_p))
    · have hli : t + 1 - k₀ ≤ t - i := by omega
      have hiK' : monomial (splitRight γ + α₂) (1 : k) ∈ K ^ (t + 1 - k₀) :=
        Ideal.pow_le_pow_right hli hiK
      have hmem_q : monomial (splitRight γ) (1 : k) ∈ q := by
        rw [← hf₂, Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul]
        exact hiK'
      exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hmem_q))
  · rw [sumLift_def, sup_le_iff]
    constructor
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul,
        monomial_combineExp_eq_mul, ← mul_assoc]
      change rename Sum.inl g * rename Sum.inl (monomial α₁ (1 : k)) *
        rename Sum.inr (monomial α₂ (1 : k)) ∈ (sumLift J K) ^ t
      rw [← map_mul]
      have hg1 : g * monomial α₁ (1 : k) ∈ J ^ k₀ := by
        rw [← smul_eq_mul, ← Submodule.mem_colon_singleton, hf₁]
        exact hg
      have h1 : rename Sum.inl (g * monomial α₁ (1 : k)) ∈
          (J.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom) ^ k₀ := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hg1
      have h2 : rename Sum.inr (monomial α₂ (1 : k)) ∈
          (K.map (rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom) ^ (t - k₀) := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hα₂_drop
      have hprod : rename Sum.inl (g * monomial α₁ (1 : k)) *
          rename Sum.inr (monomial α₂ (1 : k)) ∈
          (sumLift J K) ^ k₀ * (sumLift J K) ^ (t - k₀) :=
        Ideal.mul_mem_mul (ideal_pow_mono_base le_sup_left k₀ h1)
          (ideal_pow_mono_base le_sup_right (t - k₀) h2)
      rwa [← pow_add, show k₀ + (t - k₀) = t by omega] at hprod
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul,
        monomial_combineExp_eq_mul, mul_left_comm]
      change rename Sum.inl (monomial α₁ (1 : k)) *
        (rename Sum.inr g * rename Sum.inr (monomial α₂ (1 : k))) ∈ (sumLift J K) ^ t
      rw [← map_mul]
      have hg2 : g * monomial α₂ (1 : k) ∈ K ^ (t + 1 - k₀) := by
        rw [← smul_eq_mul, ← Submodule.mem_colon_singleton, hf₂]
        exact hg
      have h1 : rename Sum.inl (monomial α₁ (1 : k)) ∈
          (J.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom) ^ (k₀ - 1) := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hα₁_drop
      have h2 : rename Sum.inr (g * monomial α₂ (1 : k)) ∈
          (K.map (rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom) ^ (t + 1 - k₀) := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hg2
      have hprod : rename Sum.inl (monomial α₁ (1 : k)) *
          rename Sum.inr (g * monomial α₂ (1 : k)) ∈
          (sumLift J K) ^ (k₀ - 1) * (sumLift J K) ^ (t + 1 - k₀) :=
        Ideal.mul_mem_mul (ideal_pow_mono_base le_sup_left (k₀ - 1) h1)
          (ideal_pow_mono_base le_sup_right (t + 1 - k₀) h2)
      rwa [← pow_add, show (k₀ - 1) + (t + 1 - k₀) = t by omega] at hprod

private lemma colon_singleton_C_mul_eq {V k : Type*} [Field k] (I : Ideal (MvPolynomial V k))
    {c : k} (hc : c ≠ 0) (f : MvPolynomial V k) :
    I.colon {C c * f} = I.colon {f} := by
  ext g
  simp only [Submodule.mem_colon_singleton, smul_eq_mul]
  constructor
  · intro h
    have hinv := I.mul_mem_left (C c⁻¹) h
    rwa [mul_left_comm g (C c) f, ← mul_assoc (C c⁻¹), ← map_mul, inv_mul_cancel₀ hc, map_one,
      one_mul] at hinv
  · intro h
    have hmul := I.mul_mem_left (C c) h
    rwa [mul_left_comm] at hmul

/-- Colon formula for a product of general nonzero-coefficient component monomial witnesses in
`(sumLift J K) ^ t`. -/
theorem sumLift_pow_colon_rename_monomial_mul {V₁ V₂ k : Type*} [Field k]
    {J : Ideal (MvPolynomial V₁ k)} {K : Ideal (MvPolynomial V₂ k)}
    (hJ : IsMonomialIdeal J) (hJbot : J ≠ ⊥)
    (hK : IsMonomialIdeal K) (hKbot : K ≠ ⊥)
    {t k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hkt : k₀ ≤ t)
    {p : Ideal (MvPolynomial V₁ k)} {q : Ideal (MvPolynomial V₂ k)}
    (hp : p.IsPrime) (hq : q.IsPrime)
    {α₁ : V₁ →₀ ℕ} {α₂ : V₂ →₀ ℕ} {c₁ c₂ : k} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hf₁ : (J ^ k₀).colon {monomial α₁ c₁} = p)
    (hf₂ : (K ^ (t + 1 - k₀)).colon {monomial α₂ c₂} = q) :
    ((sumLift J K) ^ t).colon
        {rename Sum.inl (monomial α₁ c₁) * rename Sum.inr (monomial α₂ c₂)} =
      sumLift p q := by
  have h1 : (J ^ k₀).colon {monomial α₁ (1 : k)} = p := by
    rwa [← colon_singleton_C_mul_eq (J ^ k₀) hc₁ (monomial α₁ (1 : k)), C_mul_monomial, mul_one]
  have h2 : (K ^ (t + 1 - k₀)).colon {monomial α₂ (1 : k)} = q := by
    rwa [← colon_singleton_C_mul_eq (K ^ (t + 1 - k₀)) hc₂ (monomial α₂ (1 : k)),
      C_mul_monomial, mul_one]
  have heq : rename (Sum.inl : V₁ → V₁ ⊕ V₂) (monomial α₁ c₁) *
        rename (Sum.inr : V₂ → V₁ ⊕ V₂) (monomial α₂ c₂) =
      C (c₁ * c₂) * (rename (Sum.inl : V₁ → V₁ ⊕ V₂) (monomial α₁ (1 : k)) *
        rename (Sum.inr : V₂ → V₁ ⊕ V₂) (monomial α₂ (1 : k))) := by
    rw [show monomial α₁ c₁ = C c₁ * monomial α₁ (1 : k) by rw [C_mul_monomial, mul_one],
      show monomial α₂ c₂ = C c₂ * monomial α₂ (1 : k) by rw [C_mul_monomial, mul_one],
      map_mul, map_mul, rename_C, rename_C, map_mul]
    ring
  rw [heq, colon_singleton_C_mul_eq _ (mul_ne_zero hc₁ hc₂)]
  exact sumLift_pow_colon_rename_mul hJ hJbot hK hKbot hk₀ hkt hp hq h1 h2

/-- Forward part of `[FM, Theorem 4.1]`: if `p ∈ (J ^ k₀).associatedPrimes` and
`q ∈ (K ^ (t + 1 - k₀)).associatedPrimes` with `1 ≤ k₀ ≤ t`, then
`sumLift p q ∈ ((sumLift J K) ^ t).associatedPrimes`. -/
theorem sumLift_mem_associatedPrimes_pow_of_mem {V₁ V₂ k : Type*} [Finite V₁] [Finite V₂]
    [Field k] {J : Ideal (MvPolynomial V₁ k)} {K : Ideal (MvPolynomial V₂ k)}
    (hJ : IsMonomialIdeal J) (hJbot : J ≠ ⊥)
    (hK : IsMonomialIdeal K) (hKbot : K ≠ ⊥)
    {t k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hkt : k₀ ≤ t)
    {p : Ideal (MvPolynomial V₁ k)} {q : Ideal (MvPolynomial V₂ k)}
    (hp : p ∈ (J ^ k₀).associatedPrimes)
    (hq : q ∈ (K ^ (t + 1 - k₀)).associatedPrimes) :
    sumLift p q ∈ ((sumLift J K) ^ t).associatedPrimes := by
  obtain ⟨S₁, rfl⟩ := exists_coordVarIdeal_of_mem_associatedPrimes (hJ.pow k₀) hp
  obtain ⟨S₂, rfl⟩ := exists_coordVarIdeal_of_mem_associatedPrimes (hK.pow (t + 1 - k₀)) hq
  obtain ⟨α₁, hα₁, -⟩ := exists_monomial_witness_localVNumber (hJ.pow k₀) hp
  obtain ⟨α₂, hα₂, -⟩ := exists_monomial_witness_localVNumber (hK.pow (t + 1 - k₀)) hq
  have hcol := sumLift_pow_colon_rename_mul hJ hJbot hK hKbot hk₀ hkt
    (isPrime_coordVarIdeal k S₁) (isPrime_coordVarIdeal k S₂) hα₁ hα₂
  have hprime : (sumLift (coordVarIdeal k S₁) (coordVarIdeal k S₂)).IsPrime := by
    rw [sumLift_coordVarIdeal]
    exact isPrime_coordVarIdeal k _
  exact mem_associatedPrimes_of_colon_eq hprime hcol

private lemma exists_splitting_of_sumLift_pow_colon_eq {V₁ V₂ k : Type*} [Field k]
    {J : Ideal (MvPolynomial V₁ k)} {K : Ideal (MvPolynomial V₂ k)}
    (hJ : IsMonomialIdeal J) (hJbot : J ≠ ⊥)
    (hK : IsMonomialIdeal K)
    {t : ℕ} (ht : 1 ≤ t) {T : Set (V₁ ⊕ V₂)} {α : V₁ ⊕ V₂ →₀ ℕ}
    (hcol : ((sumLift J K) ^ t).colon {monomial α (1 : k)} = coordVarIdeal k T) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≤ t ∧
      (J ^ k₀).colon {monomial (splitLeft α) (1 : k)} = coordVarIdeal k (Sum.inl ⁻¹' T) ∧
      (K ^ (t + 1 - k₀)).colon {monomial (splitRight α) (1 : k)} =
        coordVarIdeal k (Sum.inr ⁻¹' T) := by
  classical
  set α₁ : V₁ →₀ ℕ := splitLeft α
  set α₂ : V₂ →₀ ℕ := splitRight α
  have hα_eq : α = combineExp α₁ α₂ := (combineExp_splitLeft_splitRight α).symm
  have hnot_mem : monomial α (1 : k) ∉ (sumLift J K) ^ t := by
    intro hmem
    have h1 : (1 : MvPolynomial (V₁ ⊕ V₂) k) ∈ coordVarIdeal k T := by
      rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, one_mul]
      exact hmem
    exact (isPrime_coordVarIdeal k T).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hnot_pair :
      ∀ i ≤ t, ¬ (monomial α₁ (1 : k) ∈ J ^ i ∧ monomial α₂ (1 : k) ∈ K ^ (t - i)) := by
    intro i hi hboth
    apply hnot_mem
    rw [hα_eq, monomial_one_mem_sumLift_pow_iff hJ hK]
    exact ⟨i, hi, hboth⟩
  have hnot_Jt : monomial α₁ (1 : k) ∉ J ^ t := fun hmem ↦
    hnot_pair t le_rfl
      ⟨hmem, by rw [Nat.sub_self, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
  have hnot_Kt : monomial α₂ (1 : k) ∉ K ^ t := fun hmem ↦
    hnot_pair 0 (Nat.zero_le t)
      ⟨by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, by simpa⟩
  have hex_r₁ : ∃ r₁ : ℕ, r₁ < t ∧ monomial α₁ (1 : k) ∈ J ^ r₁ ∧
      monomial α₁ (1 : k) ∉ J ^ (r₁ + 1) := by
    let S₁ : Finset ℕ := (Finset.range t).filter fun i ↦ monomial α₁ (1 : k) ∈ J ^ i
    have h0S₁ : 0 ∈ S₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ht, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    obtain ⟨r₁, hr₁S, hr₁_max⟩ := S₁.exists_max_image id ⟨0, h0S₁⟩
    obtain ⟨hr₁_rng, hr₁_mem⟩ := Finset.mem_filter.mp hr₁S
    have hr₁_lt : r₁ < t := Finset.mem_range.mp hr₁_rng
    refine ⟨r₁, hr₁_lt, hr₁_mem, fun hsucc ↦ ?_⟩
    by_cases hlt : r₁ + 1 < t
    · have hle := hr₁_max (r₁ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hsucc⟩)
      exact (Nat.lt_succ_self r₁).not_ge hle
    · have heq : r₁ + 1 = t := by omega
      exact hnot_Jt (heq ▸ hsucc)
  have hex_r₂ : ∃ r₂ : ℕ, r₂ < t ∧ monomial α₂ (1 : k) ∈ K ^ r₂ ∧
      monomial α₂ (1 : k) ∉ K ^ (r₂ + 1) := by
    let S₂ : Finset ℕ := (Finset.range t).filter fun j ↦ monomial α₂ (1 : k) ∈ K ^ j
    have h0S₂ : 0 ∈ S₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ht, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    obtain ⟨r₂, hr₂S, hr₂_max⟩ := S₂.exists_max_image id ⟨0, h0S₂⟩
    obtain ⟨hr₂_rng, hr₂_mem⟩ := Finset.mem_filter.mp hr₂S
    have hr₂_lt : r₂ < t := Finset.mem_range.mp hr₂_rng
    refine ⟨r₂, hr₂_lt, hr₂_mem, fun hsucc ↦ ?_⟩
    by_cases hlt : r₂ + 1 < t
    · have hle := hr₂_max (r₂ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hsucc⟩)
      exact (Nat.lt_succ_self r₂).not_ge hle
    · have heq : r₂ + 1 = t := by omega
      exact hnot_Kt (heq ▸ hsucc)
  obtain ⟨r₁, hr₁_lt, hr₁_mem, hr₁_not⟩ := hex_r₁
  obtain ⟨r₂, hr₂_lt, hr₂_mem, hr₂_not⟩ := hex_r₂
  have hr_upper : r₁ + r₂ ≤ t - 1 := by
    by_contra! hge
    have hle_r₂ : t - r₁ ≤ r₂ := by omega
    exact hnot_pair r₁ hr₁_lt.le ⟨hr₁_mem, Ideal.pow_le_pow_right hle_r₂ hr₂_mem⟩
  have hS₁_ne : ∃ v₁ : V₁, Sum.inl v₁ ∈ T := by
    have hex_g : ∃ g ∈ J, g ≠ 0 := by
      by_contra! hall
      exact hJbot (eq_bot_iff.mpr fun g hg ↦ Ideal.mem_bot.mpr (hall g hg))
    obtain ⟨g, hgJ, hgne⟩ := hex_g
    obtain ⟨β₁, hβ₁⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hgne)
    have hβ₁J : monomial β₁ (1 : k) ∈ J := hJ.mem_iff.mp hgJ β₁ hβ₁
    have hpow_mem : (rename (Sum.inl : V₁ → V₁ ⊕ V₂) (monomial β₁ (1 : k))) ^ t ∈
        (sumLift J K) ^ t :=
      Ideal.pow_mem_pow (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hβ₁J)) t
    have hpow_T : (rename (Sum.inl : V₁ → V₁ ⊕ V₂) (monomial β₁ (1 : k))) ^ t ∈
        coordVarIdeal k T := by
      rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hpow_mem
    have hmem_T : rename (Sum.inl : V₁ → V₁ ⊕ V₂) (monomial β₁ (1 : k)) ∈ coordVarIdeal k T :=
      (isPrime_coordVarIdeal k T).mem_of_pow_mem t hpow_T
    rw [rename_monomial, mem_coordVarIdeal_iff, support_monomial_one_ds] at hmem_T
    obtain ⟨x, hxT, hxne⟩ := hmem_T (β₁.mapDomain Sum.inl) (Finset.mem_singleton_self _)
    rcases x with v₁ | v₂
    · exact ⟨v₁, hxT⟩
    · exact (hxne (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨w, h⟩; cases h))).elim
  obtain ⟨v₁, hv₁T⟩ := hS₁_ne
  have hX₁_mem : X (Sum.inl v₁) * monomial α (1 : k) ∈ (sumLift J K) ^ t := by
    have hmem : (X (Sum.inl v₁) : MvPolynomial (V₁ ⊕ V₂) k) ∈ coordVarIdeal k T :=
      X_mem_coordVarIdeal_iff.mpr hv₁T
    rwa [← hcol, Submodule.mem_colon_singleton, smul_eq_mul] at hmem
  have hX₁_exp : X (Sum.inl v₁) * monomial α (1 : k) =
      monomial (combineExp (α₁ + Finsupp.single v₁ 1) α₂) (1 : k) := by
    rw [hα_eq, X, monomial_mul_monomial, one_mul]
    refine congrArg (fun β ↦ monomial β (1 : k)) (Finsupp.ext fun x ↦ ?_)
    rcases x with v | v <;> simp [Finsupp.single_apply, add_comm]
  rw [hX₁_exp, monomial_one_mem_sumLift_pow_iff hJ hK] at hX₁_mem
  obtain ⟨i₀, _, hi₀J, hi₀K⟩ := hX₁_mem
  have hi₀_pos : 1 ≤ i₀ := by
    by_contra! hi₀_0
    have heq0 : i₀ = 0 := by omega
    rw [heq0, Nat.sub_zero] at hi₀K
    exact hnot_Kt hi₀K
  have hi₀_drop : monomial α₁ (1 : k) ∈ J ^ (i₀ - 1) := by
    refine colon_pow_drop_one_of_X_mul_mem hJ (s := v₁) hi₀_pos ?_
    rwa [X, monomial_mul_monomial, one_mul, add_comm]
  have hi₀_le_r₁ : i₀ - 1 ≤ r₁ := by
    by_contra! hgt
    exact hr₁_not (Ideal.pow_le_pow_right (by omega : r₁ + 1 ≤ i₀ - 1) hi₀_drop)
  have hti₀_le_r₂ : t - i₀ ≤ r₂ := by
    by_contra! hgt
    exact hr₂_not (Ideal.pow_le_pow_right (by omega : r₂ + 1 ≤ t - i₀) hi₀K)
  have hr_sum : r₁ + r₂ = t - 1 := by omega
  refine ⟨r₁ + 1, by omega, by omega, ?_, ?_⟩
  · have hcol₁_mon : IsMonomialIdeal ((J ^ (r₁ + 1)).colon {monomial α₁ (1 : k)}) :=
      (hJ.pow (r₁ + 1)).isMonomialIdeal_colon_singleton_monomial α₁
    refine le_antisymm ?_ ?_
    · rw [hcol₁_mon.eq_span_monomial, Ideal.span_le]
      rintro _ ⟨γ₁, hγ₁, rfl⟩
      change monomial γ₁ (1 : k) ∈ (J ^ (r₁ + 1)).colon {monomial α₁ (1 : k)} at hγ₁
      rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul] at hγ₁
      have hmem_sum : monomial (combineExp (γ₁ + α₁) α₂) (1 : k) ∈ (sumLift J K) ^ t := by
        rw [monomial_one_mem_sumLift_pow_iff hJ hK]
        refine ⟨r₁ + 1, by omega, hγ₁, ?_⟩
        rwa [show t - (r₁ + 1) = r₂ by omega]
      have hren : rename (Sum.inl : V₁ → V₁ ⊕ V₂) (monomial γ₁ (1 : k)) ∈ coordVarIdeal k T := by
        rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, hα_eq,
          monomial_combineExp_eq_mul, ← mul_assoc, ← map_mul, monomial_mul_monomial, one_mul,
          ← monomial_combineExp_eq_mul]
        exact hmem_sum
      rw [rename_monomial, mem_coordVarIdeal_iff, support_monomial_one_ds] at hren
      obtain ⟨x, hxT, hxne⟩ := hren (γ₁.mapDomain Sum.inl) (Finset.mem_singleton_self _)
      rcases x with v₁' | v₂'
      · dsimp only
        rw [SetLike.mem_coe, mem_coordVarIdeal_iff, support_monomial_one_ds]
        intro _ h0
        rw [Finset.mem_singleton.mp h0]
        rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at hxne
        exact ⟨v₁', hxT, hxne⟩
      · exact (hxne (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨w, h⟩; cases h))).elim
    · rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
      have hv_col : X (Sum.inl v) * monomial α (1 : k) ∈ (sumLift J K) ^ t := by
        have hmem : (X (Sum.inl v) : MvPolynomial (V₁ ⊕ V₂) k) ∈ coordVarIdeal k T :=
          X_mem_coordVarIdeal_iff.mpr hv
        rwa [← hcol, Submodule.mem_colon_singleton, smul_eq_mul] at hmem
      have hv_exp : X (Sum.inl v) * monomial α (1 : k) =
          monomial (combineExp (α₁ + Finsupp.single v 1) α₂) (1 : k) := by
        rw [hα_eq, X, monomial_mul_monomial, one_mul]
        refine congrArg (fun β ↦ monomial β (1 : k)) (Finsupp.ext fun x ↦ ?_)
        rcases x with w | w <;> simp [Finsupp.single_apply, add_comm]
      rw [hv_exp, monomial_one_mem_sumLift_pow_iff hJ hK] at hv_col
      obtain ⟨i, _, hiJ, hiK⟩ := hv_col
      have hti_le_r₂ : t - i ≤ r₂ := by
        by_contra! hgt
        exact hr₂_not (Ideal.pow_le_pow_right (by omega : r₂ + 1 ≤ t - i) hiK)
      have hr1_le_i : r₁ + 1 ≤ i := by omega
      have hres : monomial (α₁ + Finsupp.single v 1) (1 : k) ∈ J ^ (r₁ + 1) :=
        Ideal.pow_le_pow_right hr1_le_i hiJ
      rwa [X, monomial_mul_monomial, one_mul, add_comm (Finsupp.single v 1)]
  · have hcol₂_mon : IsMonomialIdeal
        ((K ^ (t + 1 - (r₁ + 1))).colon {monomial α₂ (1 : k)}) :=
      (hK.pow (t + 1 - (r₁ + 1))).isMonomialIdeal_colon_singleton_monomial α₂
    have hpow_eq : t + 1 - (r₁ + 1) = r₂ + 1 := by omega
    rw [hpow_eq]
    refine le_antisymm ?_ ?_
    · rw [hpow_eq] at hcol₂_mon
      rw [hcol₂_mon.eq_span_monomial, Ideal.span_le]
      rintro _ ⟨γ₂, hγ₂, rfl⟩
      change monomial γ₂ (1 : k) ∈ (K ^ (r₂ + 1)).colon {monomial α₂ (1 : k)} at hγ₂
      rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul] at hγ₂
      have hmem_sum : monomial (combineExp α₁ (γ₂ + α₂)) (1 : k) ∈ (sumLift J K) ^ t := by
        rw [monomial_one_mem_sumLift_pow_iff hJ hK]
        refine ⟨r₁, hr₁_lt.le, hr₁_mem, ?_⟩
        rwa [show t - r₁ = r₂ + 1 by omega]
      have hren : rename (Sum.inr : V₂ → V₁ ⊕ V₂) (monomial γ₂ (1 : k)) ∈ coordVarIdeal k T := by
        rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, hα_eq,
          monomial_combineExp_eq_mul, mul_left_comm, ← map_mul, monomial_mul_monomial, one_mul,
          ← monomial_combineExp_eq_mul]
        exact hmem_sum
      rw [rename_monomial, mem_coordVarIdeal_iff, support_monomial_one_ds] at hren
      obtain ⟨x, hxT, hxne⟩ := hren (γ₂.mapDomain Sum.inr) (Finset.mem_singleton_self _)
      rcases x with v₁' | v₂'
      · exact (hxne (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨w, h⟩; cases h))).elim
      · dsimp only
        rw [SetLike.mem_coe, mem_coordVarIdeal_iff, support_monomial_one_ds]
        intro _ h0
        rw [Finset.mem_singleton.mp h0]
        rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hxne
        exact ⟨v₂', hxT, hxne⟩
    · rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨w, hw, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
      have hw_col : X (Sum.inr w) * monomial α (1 : k) ∈ (sumLift J K) ^ t := by
        have hmem : (X (Sum.inr w) : MvPolynomial (V₁ ⊕ V₂) k) ∈ coordVarIdeal k T :=
          X_mem_coordVarIdeal_iff.mpr hw
        rwa [← hcol, Submodule.mem_colon_singleton, smul_eq_mul] at hmem
      have hw_exp : X (Sum.inr w) * monomial α (1 : k) =
          monomial (combineExp α₁ (α₂ + Finsupp.single w 1)) (1 : k) := by
        rw [hα_eq, X, monomial_mul_monomial, one_mul]
        refine congrArg (fun β ↦ monomial β (1 : k)) (Finsupp.ext fun x ↦ ?_)
        rcases x with u | u <;> simp [Finsupp.single_apply, add_comm]
      rw [hw_exp, monomial_one_mem_sumLift_pow_iff hJ hK] at hw_col
      obtain ⟨i, _, hiJ, hiK⟩ := hw_col
      have hi_le_r₁ : i ≤ r₁ := by
        by_contra! hgt
        exact hr₁_not (Ideal.pow_le_pow_right (by omega : r₁ + 1 ≤ i) hiJ)
      have hr2_le_ti : r₂ + 1 ≤ t - i := by omega
      have hres : monomial (α₂ + Finsupp.single w 1) (1 : k) ∈ K ^ (r₂ + 1) :=
        Ideal.pow_le_pow_right hr2_le_ti hiK
      rwa [X, monomial_mul_monomial, one_mul, add_comm (Finsupp.single w 1)]

/-- Associated primes of `(sumLift J K) ^ t` (`t ≥ 1`) are precisely sums `sumLift p q` with
`p ∈ (J ^ k₀).associatedPrimes` and `q ∈ (K ^ (t + 1 - k₀)).associatedPrimes` for some
`1 ≤ k₀ ≤ t`. -/
theorem mem_associatedPrimes_sumLift_pow_iff {V₁ V₂ k : Type*} [Finite V₁] [Finite V₂] [Field k]
    {J : Ideal (MvPolynomial V₁ k)} {K : Ideal (MvPolynomial V₂ k)}
    (hJ : IsMonomialIdeal J) (hJbot : J ≠ ⊥)
    (hK : IsMonomialIdeal K) (hKbot : K ≠ ⊥)
    {t : ℕ} (ht : 1 ≤ t) {P : Ideal (MvPolynomial (V₁ ⊕ V₂) k)} :
    P ∈ ((sumLift J K) ^ t).associatedPrimes ↔
      ∃ p q, P = sumLift p q ∧ ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ t ∧
        p ∈ (J ^ k₀).associatedPrimes ∧ q ∈ (K ^ (t + 1 - k₀)).associatedPrimes := by
  constructor
  · intro hP
    have hpow_mon : IsMonomialIdeal ((sumLift J K) ^ t) := (isMonomialIdeal_sumLift hJ hK).pow t
    obtain ⟨T, rfl⟩ := exists_coordVarIdeal_of_mem_associatedPrimes hpow_mon hP
    obtain ⟨α, hcol, -⟩ := exists_monomial_witness_localVNumber hpow_mon hP
    obtain ⟨k₀, hk₀, hkt, hcol₁, hcol₂⟩ :=
      exists_splitting_of_sumLift_pow_colon_eq hJ hJbot hK ht hcol
    refine ⟨coordVarIdeal k (Sum.inl ⁻¹' T), coordVarIdeal k (Sum.inr ⁻¹' T), ?_,
      k₀, hk₀, hkt,
      mem_associatedPrimes_of_colon_eq (isPrime_coordVarIdeal k _) hcol₁,
      mem_associatedPrimes_of_colon_eq (isPrime_coordVarIdeal k _) hcol₂⟩
    rw [sumLift_coordVarIdeal]
    congr 1
    ext (v₁ | v₂) <;> simp
  · rintro ⟨p, q, rfl, k₀, hk₀, hkt, hp, hq⟩
    exact sumLift_mem_associatedPrimes_pow_of_mem hJ hJbot hK hKbot hk₀ hkt hp hq

/-- Local Ficarra–Marques formula (`[FM, Theorem 4.1]`): for any associated prime `sumLift p q`
of `(sumLift J K) ^ t`, `localVNumber ((sumLift J K) ^ t) (sumLift p q)` equals the minimum of
`localVNumber (J ^ k₀) p + localVNumber (K ^ (t + 1 - k₀)) q` over all `1 ≤ k₀ ≤ t` where
`p ∈ (J ^ k₀).associatedPrimes` and `q ∈ (K ^ (t + 1 - k₀)).associatedPrimes`. -/
theorem localVNumber_sumLift_pow {V₁ V₂ k : Type*} [Finite V₁] [Finite V₂] [Field k]
    {J : Ideal (MvPolynomial V₁ k)} {K : Ideal (MvPolynomial V₂ k)}
    (hJ : IsMonomialIdeal J) (hJbot : J ≠ ⊥)
    (hK : IsMonomialIdeal K) (hKbot : K ≠ ⊥)
    {t : ℕ} {p : Ideal (MvPolynomial V₁ k)} {q : Ideal (MvPolynomial V₂ k)}
    (hex : ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ t ∧
      p ∈ (J ^ k₀).associatedPrimes ∧ q ∈ (K ^ (t + 1 - k₀)).associatedPrimes) :
    localVNumber ((sumLift J K) ^ t) (sumLift p q) =
      sInf {d : ℕ | ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ t ∧
        p ∈ (J ^ k₀).associatedPrimes ∧ q ∈ (K ^ (t + 1 - k₀)).associatedPrimes ∧
        d = localVNumber (J ^ k₀) p + localVNumber (K ^ (t + 1 - k₀)) q} := by
  obtain ⟨k₀', hk₀', hkt', hp', hq'⟩ := hex
  have ht : 1 ≤ t := hk₀'.trans hkt'
  obtain ⟨S₁, rfl⟩ := exists_coordVarIdeal_of_mem_associatedPrimes (hJ.pow k₀') hp'
  obtain ⟨S₂, rfl⟩ := exists_coordVarIdeal_of_mem_associatedPrimes (hK.pow (t + 1 - k₀')) hq'
  let S : Set ℕ := {d : ℕ | ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ t ∧
    coordVarIdeal k S₁ ∈ (J ^ k₀).associatedPrimes ∧
    coordVarIdeal k S₂ ∈ (K ^ (t + 1 - k₀)).associatedPrimes ∧
    d = localVNumber (J ^ k₀) (coordVarIdeal k S₁) +
      localVNumber (K ^ (t + 1 - k₀)) (coordVarIdeal k S₂)}
  have hS_ne : S.Nonempty := ⟨_, k₀', hk₀', hkt', hp', hq', rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨k₀, hk₀, hkt, hp, hq, rfl⟩
    obtain ⟨α₁, hα₁, hdeg₁⟩ := exists_monomial_witness_localVNumber (hJ.pow k₀) hp
    obtain ⟨α₂, hα₂, hdeg₂⟩ := exists_monomial_witness_localVNumber (hK.pow (t + 1 - k₀)) hq
    have hcol := sumLift_pow_colon_rename_mul hJ hJbot hK hKbot hk₀ hkt
      (isPrime_coordVarIdeal k S₁) (isPrime_coordVarIdeal k S₂) hα₁ hα₂
    rw [← monomial_combineExp_eq_mul] at hcol
    have hle := localVNumber_le_totalDegree_of_monomial hcol
    rwa [totalDegree_monomial_combineExp, hdeg₁, hdeg₂] at hle
  · have hP : sumLift (coordVarIdeal k S₁) (coordVarIdeal k S₂) ∈
        ((sumLift J K) ^ t).associatedPrimes :=
      sumLift_mem_associatedPrimes_pow_of_mem hJ hJbot hK hKbot hk₀' hkt' hp' hq'
    have hpow_mon : IsMonomialIdeal ((sumLift J K) ^ t) := (isMonomialIdeal_sumLift hJ hK).pow t
    obtain ⟨α, hcol, hdeg⟩ := exists_monomial_witness_localVNumber hpow_mon hP
    rw [sumLift_coordVarIdeal] at hcol
    obtain ⟨k₀, hk₀, hkt, hcol₁, hcol₂⟩ :=
      exists_splitting_of_sumLift_pow_colon_eq hJ hJbot hK ht hcol
    have hinl : Sum.inl ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂) = S₁ := by
      ext v; simp
    have hinr : Sum.inr ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂) = S₂ := by
      ext w; simp
    rw [hinl] at hcol₁
    rw [hinr] at hcol₂
    have hp : coordVarIdeal k S₁ ∈ (J ^ k₀).associatedPrimes :=
      mem_associatedPrimes_of_colon_eq (isPrime_coordVarIdeal k S₁) hcol₁
    have hq : coordVarIdeal k S₂ ∈ (K ^ (t + 1 - k₀)).associatedPrimes :=
      mem_associatedPrimes_of_colon_eq (isPrime_coordVarIdeal k S₂) hcol₂
    have hmem : localVNumber (J ^ k₀) (coordVarIdeal k S₁) +
        localVNumber (K ^ (t + 1 - k₀)) (coordVarIdeal k S₂) ∈ S :=
      ⟨k₀, hk₀, hkt, hp, hq, rfl⟩
    have hle_sum : localVNumber (J ^ k₀) (coordVarIdeal k S₁) +
        localVNumber (K ^ (t + 1 - k₀)) (coordVarIdeal k S₂) ≤
        (monomial α (1 : k)).totalDegree := by
      have h1 := localVNumber_le_totalDegree_of_monomial hcol₁
      have h2 := localVNumber_le_totalDegree_of_monomial hcol₂
      have hdeg_eq : (monomial α (1 : k)).totalDegree =
          (monomial (splitLeft α) (1 : k)).totalDegree +
            (monomial (splitRight α) (1 : k)).totalDegree := by
        conv_lhs => rw [← combineExp_splitLeft_splitRight α, totalDegree_monomial_combineExp]
      omega
    exact (Nat.sInf_le hmem).trans (hle_sum.trans hdeg.le)

/-- Global Ficarra–Marques sum formula (`[FM, Theorem 4.1]`):
`vNumber ((sumLift J K) ^ t) = min_{1 ≤ k₀ ≤ t} (vNumber (J ^ k₀) + vNumber (K ^ (t + 1 - k₀)))`.
-/
theorem vNumber_sumLift_pow {V₁ V₂ k : Type*} [Finite V₁] [Finite V₂] [Field k]
    {J : Ideal (MvPolynomial V₁ k)} {K : Ideal (MvPolynomial V₂ k)}
    (hJ : IsMonomialIdeal J) (hJne : J ≠ ⊤) (hJbot : J ≠ ⊥)
    (hK : IsMonomialIdeal K) (hKne : K ≠ ⊤) (hKbot : K ≠ ⊥)
    {t : ℕ} (ht : 1 ≤ t) :
    vNumber ((sumLift J K) ^ t) =
      sInf {d : ℕ | ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ t ∧ d = vNumber (J ^ k₀) + vNumber (K ^ (t + 1 - k₀))} := by
  let S : Set ℕ :=
    {d : ℕ | ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ t ∧ d = vNumber (J ^ k₀) + vNumber (K ^ (t + 1 - k₀))}
  have hS_ne : S.Nonempty := ⟨_, 1, le_rfl, ht, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨k₀, hk₀, hkt, rfl⟩
    have hJk_ne : J ^ k₀ ≠ ⊤ := pow_ne_top_of_ne_top hJne hk₀
    have hKl_ne : K ^ (t + 1 - k₀) ≠ ⊤ := pow_ne_top_of_ne_top hKne (by omega)
    obtain ⟨S₁, α₁, hp, hcol₁, hdeg₁⟩ := exists_monomial_witness_vNumber (hJ.pow k₀) hJk_ne
    obtain ⟨S₂, α₂, hq, hcol₂, hdeg₂⟩ :=
      exists_monomial_witness_vNumber (hK.pow (t + 1 - k₀)) hKl_ne
    have hP := sumLift_mem_associatedPrimes_pow_of_mem hJ hJbot hK hKbot hk₀ hkt hp hq
    have hcol := sumLift_pow_colon_rename_mul hJ hJbot hK hKbot hk₀ hkt
      (isPrime_coordVarIdeal k S₁) (isPrime_coordVarIdeal k S₂) hcol₁ hcol₂
    rw [← monomial_combineExp_eq_mul] at hcol
    have hle := vNumber_le_totalDegree_of_monomial hP hcol
    rwa [totalDegree_monomial_combineExp, hdeg₁, hdeg₂] at hle
  · have hsum_ne : sumLift J K ≠ ⊤ := by
      intro htop
      have h1 : monomial (0 : V₁ ⊕ V₂ →₀ ℕ) (1 : k) ∈ sumLift J K := htop ▸ Submodule.mem_top
      rw [sumLift_def,
        (isMonomialIdeal_map_rename Sum.inl hJ).monomial_mem_sup_iff
          (isMonomialIdeal_map_rename Sum.inr hK),
        monomial_one_mem_map_rename_inl_iff hJ, monomial_one_mem_map_rename_inr_iff hK,
        splitLeft_zero, splitRight_zero, ← one_def] at h1
      rcases h1 with h1J | h1K
      · exact hJne ((Ideal.eq_top_iff_one J).mpr h1J)
      · exact hKne ((Ideal.eq_top_iff_one K).mpr h1K)
    have hpow_ne : (sumLift J K) ^ t ≠ ⊤ := pow_ne_top_of_ne_top hsum_ne ht
    have hpow_mon : IsMonomialIdeal ((sumLift J K) ^ t) := (isMonomialIdeal_sumLift hJ hK).pow t
    obtain ⟨T, α, -, hcol, hdeg⟩ := exists_monomial_witness_vNumber hpow_mon hpow_ne
    obtain ⟨k₀, hk₀, hkt, hcol₁, hcol₂⟩ :=
      exists_splitting_of_sumLift_pow_colon_eq hJ hJbot hK ht hcol
    have hp : coordVarIdeal k (Sum.inl ⁻¹' T) ∈ (J ^ k₀).associatedPrimes :=
      mem_associatedPrimes_of_colon_eq (isPrime_coordVarIdeal k _) hcol₁
    have hq : coordVarIdeal k (Sum.inr ⁻¹' T) ∈ (K ^ (t + 1 - k₀)).associatedPrimes :=
      mem_associatedPrimes_of_colon_eq (isPrime_coordVarIdeal k _) hcol₂
    have hmem : vNumber (J ^ k₀) + vNumber (K ^ (t + 1 - k₀)) ∈ S := ⟨k₀, hk₀, hkt, rfl⟩
    have hle_sum : vNumber (J ^ k₀) + vNumber (K ^ (t + 1 - k₀)) ≤
        (monomial α (1 : k)).totalDegree := by
      have h1 := vNumber_le_totalDegree_of_monomial hp hcol₁
      have h2 := vNumber_le_totalDegree_of_monomial hq hcol₂
      have hdeg_eq : (monomial α (1 : k)).totalDegree =
          (monomial (splitLeft α) (1 : k)).totalDegree +
            (monomial (splitRight α) (1 : k)).totalDegree := by
        conv_lhs => rw [← combineExp_splitLeft_splitRight α, totalDegree_monomial_combineExp]
      omega
    exact (Nat.sInf_le hmem).trans (hle_sum.trans hdeg.le)

end FicarraMarques

end Papers.arxiv_2609_09632
