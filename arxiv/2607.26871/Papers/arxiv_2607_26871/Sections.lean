module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Rigidity and
   stability for biased cross-intersecting families", arXiv:2607.26871,
   https://arxiv.org/abs/2607.26871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26871.Defs

/-!
# Coordinate Sections, Influences, Marginalization, and Product-Maximizing Pairs

Coordinate absence/presence sections, single-coordinate conditioning, coordinatewise monotonicity,
influential sets and coordinate influences, marginalization over subsets $I \subseteq \iota$, and
the concluding product-maximizing-pair predicate for `arXiv:2607.26871` (`arXiv:2607.26871v1`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_26871.sectionAbsent`, `Papers.arxiv_2607_26871.sectionPresent`,
  `Papers.arxiv_2607_26871.deleteCoord`: coordinate sections $\mathcal{A}(\bar i)$,
  $\mathcal{A}(i)$ and punctured vector $\mathbf{p}_{-i}$.
- `Papers.arxiv_2607_26871.biasedMeasure_eq_add_sections`,
  `Papers.arxiv_2607_26871.biasedMeasure_mono_coord`: conditioning along a coordinate and
  coordinatewise monotonicity for increasing families.
- `Papers.arxiv_2607_26871.influentialSet`, `Papers.arxiv_2607_26871.coordInf`,
  `Papers.arxiv_2607_26871.coordInf_eq_section_diff`: influential sets and section-difference
  characterization of influences.
- `Papers.arxiv_2607_26871.restrictTo`,
  `Papers.arxiv_2607_26871.biasedMeasure_preimage_restrictTo`: subset projection $A \cap I$ and
  marginalization of $\mu_{\mathbf{p}}$.
- `Papers.arxiv_2607_26871.IsProductMaximizerPair`: predicate for the concluding problem on
  probability-vector pairs in $(0, 1)^n$.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 1 star measure $\mu_{\mathbf{p}}(\mathcal{S}_j) = p_j$ (lines 118–120).
  - Section 2.2 (`\mathcal{I}_i(\mathcal{A})`, `I_i^{\mathbf{p}}(\mathcal{A})`,
    `\mathcal{A}(\bar i)`, `\mathcal{A}(i)`) (lines 442–500).
  - Section 2.5 coordinate monotonicity and restriction to $J$ (lines 2762–2935).
  - Section 4 concluding Problem (lines 6208–6237).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

open scoped symmDiff

/-! ### Coordinate Sections and Conditioning -/

/-- Embedding of a subset of $\{j : \iota // j \neq i\}$ into $\iota$. -/
def embedWithout {ι : Type*} (i : ι) (S : Finset {j : ι // j ≠ i}) : Finset ι :=
  S.map (Function.Embedding.subtype _)

theorem embedWithout_def {ι : Type*} (i : ι) (S : Finset {j : ι // j ≠ i}) :
    embedWithout i S = S.map (Function.Embedding.subtype _) := by rfl

@[simp] theorem mem_embedWithout {ι : Type*} {i : ι} {S : Finset {j : ι // j ≠ i}} {x : ι} :
    x ∈ embedWithout i S ↔ ∃ h : x ≠ i, ⟨x, h⟩ ∈ S := by
  simp [embedWithout]

theorem notMem_embedWithout_self {ι : Type*} (i : ι) (S : Finset {j : ι // j ≠ i}) :
    i ∉ embedWithout i S := by
  simp

theorem embedWithout_mono {ι : Type*} (i : ι) {S T : Finset {j : ι // j ≠ i}} (h : S ⊆ T) :
    embedWithout i S ⊆ embedWithout i T :=
  Finset.map_subset_map.mpr h

/-- Restriction of $A \subseteq \iota$ to coordinates different from $i$. -/
def eraseCoord {ι : Type*} [DecidableEq ι] (i : ι) (A : Finset ι) :
    Finset {j : ι // j ≠ i} :=
  let emb : ↥(A.erase i) ↪ {j : ι // j ≠ i} :=
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z : {j : ι // j ≠ i} ↦ z.1) h) }
  (A.erase i).attach.map emb

@[simp] theorem mem_eraseCoord {ι : Type*} [DecidableEq ι] {i : ι} {A : Finset ι}
    {j : {j : ι // j ≠ i}} :
    j ∈ eraseCoord i A ↔ (j : ι) ∈ A := by
  obtain ⟨j, hj⟩ := j
  simp only [eraseCoord, Finset.mem_map, Finset.mem_attach, true_and]
  refine ⟨by rintro ⟨⟨x, hx⟩, h⟩; cases h; exact (Finset.mem_erase.mp hx).2,
    fun hA ↦ ⟨⟨j, Finset.mem_erase.mpr ⟨hj, hA⟩⟩, rfl⟩⟩

@[simp] theorem eraseCoord_embedWithout {ι : Type*} [DecidableEq ι] (i : ι)
    (S : Finset {j : ι // j ≠ i}) :
    eraseCoord i (embedWithout i S) = S := by
  ext ⟨j, hj⟩
  simp [hj]

@[simp] theorem eraseCoord_insert_embedWithout {ι : Type*} [DecidableEq ι] (i : ι)
    (S : Finset {j : ι // j ≠ i}) :
    eraseCoord i (insert i (embedWithout i S)) = S := by
  ext ⟨j, hj⟩
  simp [hj]

theorem embedWithout_eraseCoord_of_notMem {ι : Type*} [DecidableEq ι] {i : ι} {A : Finset ι}
    (hi : i ∉ A) :
    embedWithout i (eraseCoord i A) = A := by
  ext x
  by_cases hxi : x = i
  · subst hxi; simp [hi]
  · simp [hxi]

theorem insert_embedWithout_eraseCoord_of_mem {ι : Type*} [DecidableEq ι] {i : ι}
    {A : Finset ι} (hi : i ∈ A) :
    insert i (embedWithout i (eraseCoord i A)) = A := by
  ext x
  by_cases hxi : x = i
  · subst hxi; simp [hi]
  · simp [hxi]

/-- Punctured probability vector $\mathbf{p}_{-i}$ obtained by deleting coordinate $i$. -/
def deleteCoord {ι : Type*} (p : ι → ℝ) (i : ι) : {j : ι // j ≠ i} → ℝ :=
  fun j ↦ p j.1

theorem deleteCoord_def {ι : Type*} (p : ι → ℝ) (i : ι) :
    deleteCoord p i = fun j ↦ p j.1 := by rfl

@[simp, grind =] theorem deleteCoord_apply {ι : Type*} (p : ι → ℝ) (i : ι)
    (j : {j : ι // j ≠ i}) :
    deleteCoord p i j = p j.1 := by rfl

@[simp] theorem deleteCoord_complVec {ι : Type*} (q : ι → ℝ) (i : ι) :
    deleteCoord (complVec q) i = complVec (deleteCoord q i) := by
  ext j; simp

/-- Absence section
$\mathcal{A}(\bar i) = \{S \subseteq \iota \setminus \{i\} : S \in \mathcal{A}\}$. -/
def sectionAbsent {ι : Type*} (𝒜 : Set (Finset ι)) (i : ι) :
    Set (Finset {j : ι // j ≠ i}) :=
  {S | embedWithout i S ∈ 𝒜}

theorem sectionAbsent_def {ι : Type*} (𝒜 : Set (Finset ι)) (i : ι) :
    sectionAbsent 𝒜 i = {S | embedWithout i S ∈ 𝒜} := by rfl

@[simp, grind =] theorem mem_sectionAbsent {ι : Type*} {𝒜 : Set (Finset ι)} {i : ι}
    {S : Finset {j : ι // j ≠ i}} :
    S ∈ sectionAbsent 𝒜 i ↔ embedWithout i S ∈ 𝒜 := by rfl

/-- Presence section
$\mathcal{A}(i) = \{S \subseteq \iota \setminus \{i\} : S \cup \{i\} \in \mathcal{A}\}$. -/
def sectionPresent {ι : Type*} [DecidableEq ι] (𝒜 : Set (Finset ι)) (i : ι) :
    Set (Finset {j : ι // j ≠ i}) :=
  {S | insert i (embedWithout i S) ∈ 𝒜}

theorem sectionPresent_def {ι : Type*} [DecidableEq ι] (𝒜 : Set (Finset ι)) (i : ι) :
    sectionPresent 𝒜 i = {S | insert i (embedWithout i S) ∈ 𝒜} := by rfl

@[simp, grind =] theorem mem_sectionPresent {ι : Type*} [DecidableEq ι] {𝒜 : Set (Finset ι)}
    {i : ι} {S : Finset {j : ι // j ≠ i}} :
    S ∈ sectionPresent 𝒜 i ↔ insert i (embedWithout i S) ∈ 𝒜 := by rfl

theorem isUpperSet_sectionAbsent {ι : Type*} {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜)
    (i : ι) : IsUpperSet (sectionAbsent 𝒜 i) :=
  fun _ _ hST hS ↦ h𝒜 (embedWithout_mono i hST) hS

theorem isUpperSet_sectionPresent {ι : Type*} [DecidableEq ι] {𝒜 : Set (Finset ι)}
    (h𝒜 : IsUpperSet 𝒜) (i : ι) :
    IsUpperSet (sectionPresent 𝒜 i) :=
  fun _ _ hST hS ↦ h𝒜 (Finset.insert_subset_insert i (embedWithout_mono i hST)) hS

theorem sectionAbsent_subset_sectionPresent {ι : Type*} [DecidableEq ι] {𝒜 : Set (Finset ι)}
    (h𝒜 : IsUpperSet 𝒜) (i : ι) :
    sectionAbsent 𝒜 i ⊆ sectionPresent 𝒜 i :=
  fun S hS ↦ h𝒜 (Finset.subset_insert i (embedWithout i S)) hS

section SectionMeasure
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem biasedWeight_embedWithout (p : ι → ℝ) (i : ι) (S : Finset {j : ι // j ≠ i}) :
    biasedWeight p (embedWithout i S) = (1 - p i) * biasedWeight (deleteCoord p i) S := by
  rw [biasedWeight_eq_prod_ite, biasedWeight_eq_prod_ite]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [notMem_embedWithout_self, ↓reduceIte]
  congr 1
  let e : {j : ι // j ≠ i} ≃ ↥(Finset.univ.erase i) :=
    { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
      invFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.prod_attach (Finset.univ.erase i), Finset.attach_eq_univ,
    ← Equiv.prod_comp e (fun x : ↥(Finset.univ.erase i) ↦
      if (x : ι) ∈ embedWithout i S then p x else 1 - p x)]
  refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
  simp [e, hj]

theorem biasedWeight_insert_embedWithout (p : ι → ℝ) (i : ι)
    (S : Finset {j : ι // j ≠ i}) :
    biasedWeight p (insert i (embedWithout i S)) =
      p i * biasedWeight (deleteCoord p i) S := by
  rw [biasedWeight_eq_prod_ite, biasedWeight_eq_prod_ite]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Finset.mem_insert_self, ↓reduceIte]
  congr 1
  let e : {j : ι // j ≠ i} ≃ ↥(Finset.univ.erase i) :=
    { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
      invFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.prod_attach (Finset.univ.erase i), Finset.attach_eq_univ,
    ← Equiv.prod_comp e (fun x : ↥(Finset.univ.erase i) ↦
      if (x : ι) ∈ insert i (embedWithout i S) then p x else 1 - p x)]
  refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
  simp [e, hj]

/-- Conditioning decomposition along coordinate $i$:
$\mu_{\mathbf{p}}(\mathcal{A}) = (1 - p_i) \mu_{\mathbf{p}_{-i}}(\mathcal{A}(\bar i)) +
p_i \mu_{\mathbf{p}_{-i}}(\mathcal{A}(i))$. -/
theorem biasedMeasure_eq_add_sections (p : ι → ℝ) (𝒜 : Set (Finset ι)) (i : ι) :
    biasedMeasure p 𝒜 =
      (1 - p i) * biasedMeasure (deleteCoord p i) (sectionAbsent 𝒜 i) +
        p i * biasedMeasure (deleteCoord p i) (sectionPresent 𝒜 i) := by
  classical
  let e : Bool × Finset {j : ι // j ≠ i} ≃ Finset ι :=
    { toFun := fun bs ↦ if bs.1 then insert i (embedWithout i bs.2) else embedWithout i bs.2
      invFun := fun A ↦ (decide (i ∈ A), eraseCoord i A)
      left_inv := fun ⟨b, S⟩ ↦ by cases b <;> simp
      right_inv := fun A ↦ by
        by_cases hi : i ∈ A
        · simp [hi, insert_embedWithout_eraseCoord_of_mem hi]
        · simp [hi, embedWithout_eraseCoord_of_notMem hi] }
  rw [biasedMeasure_def, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rw [biasedMeasure_def, biasedMeasure_def, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    change (if embedWithout i S ∈ 𝒜 then biasedWeight p (embedWithout i S) else 0) =
      (1 - p i) * if S ∈ sectionAbsent 𝒜 i then biasedWeight (deleteCoord p i) S else 0
    by_cases hS : embedWithout i S ∈ 𝒜
    · simp [hS, biasedWeight_embedWithout]
    · simp [hS]
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    change (if insert i (embedWithout i S) ∈ 𝒜 then
        biasedWeight p (insert i (embedWithout i S)) else 0) =
      p i * if S ∈ sectionPresent 𝒜 i then biasedWeight (deleteCoord p i) S else 0
    by_cases hS : insert i (embedWithout i S) ∈ 𝒜
    · simp [hS, biasedWeight_insert_embedWithout]
    · simp [hS]

/-- Single-coordinate difference identity for updating coordinate $i$ from $r_i$ to $s_i$. -/
theorem biasedMeasure_update_sub (r : ι → ℝ) (i : ι) (s : ℝ) (𝒜 : Set (Finset ι)) :
    biasedMeasure (Function.update r i s) 𝒜 - biasedMeasure r 𝒜 =
      (s - r i) * (biasedMeasure (deleteCoord r i) (sectionPresent 𝒜 i) -
        biasedMeasure (deleteCoord r i) (sectionAbsent 𝒜 i)) := by
  have hdel : deleteCoord (Function.update r i s) i = deleteCoord r i := by
    ext ⟨j, hj⟩; simp [hj]
  rw [biasedMeasure_eq_add_sections (Function.update r i s) 𝒜 i,
    biasedMeasure_eq_add_sections r 𝒜 i, hdel, Function.update_self]
  ring

end SectionMeasure

@[simp] theorem biasedMeasure_starFamily {ι : Type*} [Fintype ι] (p : ι → ℝ) (j : ι) :
    biasedMeasure p (starFamily j) = p j := by
  classical
  rw [biasedMeasure_eq_add_sections p (starFamily j) j]
  have habs : sectionAbsent (starFamily j) j = ∅ := by ext S; simp
  have hpres : sectionPresent (starFamily j) j = Set.univ := by ext S; simp
  rw [habs, hpres, biasedMeasure_empty, biasedMeasure_univ]
  ring

@[simp] theorem biasedMeasure_antiStarFamily {ι : Type*} [Fintype ι] (p : ι → ℝ) (j : ι) :
    biasedMeasure p (antiStarFamily j) = 1 - p j := by
  rw [antiStarFamily_def, biasedMeasure_compl, biasedMeasure_starFamily]

/-- Coordinatewise monotonicity of $\mu_{\mathbf{r}}(\mathcal{A})$ for an increasing family
$\mathcal{A}$. -/
theorem biasedMeasure_mono_coord {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, p i ≤ q i) {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) :
    biasedMeasure p 𝒜 ≤ biasedMeasure q 𝒜 := by
  classical
  suffices ∀ (S : Finset ι) (r : ι → ℝ), (∀ k, 0 ≤ r k) → (∀ k, r k ≤ 1) →
      (∀ k ∈ S, r k ≤ q k) →
      biasedMeasure r 𝒜 ≤ biasedMeasure (fun k ↦ if k ∈ S then q k else r k) 𝒜 by
    simpa using this Finset.univ p hp0 (fun k ↦ (hpq k).trans (hq1 k)) (fun k _ ↦ hpq k)
  intro S
  induction S using Finset.induction_on with
  | empty => intro r _ _ _; simp
  | insert i S hiS ih =>
    intro r hr0 hr1 hrq
    set r' : ι → ℝ := Function.update r i (q i)
    have hr'0 : ∀ j, 0 ≤ r' j := fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simpa [r'] using (hr0 j).trans (hrq j (Finset.mem_insert_self j S))
      · simpa [r', hj] using hr0 j
    have hr'1 : ∀ j, r' j ≤ 1 := fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simpa [r'] using hq1 j
      · simpa [r', hj] using hr1 j
    have hstep1 : biasedMeasure r 𝒜 ≤ biasedMeasure r' 𝒜 := by
      have hdiff := biasedMeasure_update_sub r i (q i) 𝒜
      have hsub := biasedMeasure_mono
        (fun j ↦ ⟨hr0 j.1, hr1 j.1⟩) (sectionAbsent_subset_sectionPresent h𝒜 i)
      have hqi : 0 ≤ q i - r i := sub_nonneg.mpr (hrq i (Finset.mem_insert_self i S))
      have hnonneg : 0 ≤ (q i - r i) *
          (biasedMeasure (deleteCoord r i) (sectionPresent 𝒜 i) -
            biasedMeasure (deleteCoord r i) (sectionAbsent 𝒜 i)) :=
        mul_nonneg hqi (sub_nonneg.mpr hsub)
      linarith
    have hstep2 : biasedMeasure r' 𝒜 ≤
        biasedMeasure (fun j ↦ if j ∈ S then q j else r' j) 𝒜 :=
      ih r' hr'0 hr'1 fun j hjS ↦ by
        have hji : j ≠ i := fun h ↦ hiS (h ▸ hjS)
        simpa [r', hji] using hrq j (Finset.mem_insert_of_mem hjS)
    have hfun : (fun j ↦ if j ∈ S then q j else r' j) =
        fun j ↦ if j ∈ insert i S then q j else r j := by
      ext j
      rcases eq_or_ne j i with rfl | hji
      · simp [r', hiS]
      · simp [r', hji]
    exact hstep1.trans (hfun ▸ hstep2)

/-! ### Coordinate Influences and Subset Restrictions -/

/-- The $i$-influential set
$\mathcal{I}_i(\mathcal{A}) = \{S : |\{S, S \triangle \{i\}\} \cap \mathcal{A}| = 1\}$. -/
def influentialSet {ι : Type*} [DecidableEq ι] (𝒜 : Set (Finset ι)) (i : ι) :
    Set (Finset ι) :=
  {S | (S ∈ 𝒜) ≠ (S ∆ ({i} : Finset ι) ∈ 𝒜)}

theorem influentialSet_def {ι : Type*} [DecidableEq ι] (𝒜 : Set (Finset ι)) (i : ι) :
    influentialSet 𝒜 i = {S | (S ∈ 𝒜) ≠ (S ∆ ({i} : Finset ι) ∈ 𝒜)} := by rfl

@[simp, grind =] theorem mem_influentialSet {ι : Type*} [DecidableEq ι]
    {𝒜 : Set (Finset ι)} {i : ι} {S : Finset ι} :
    S ∈ influentialSet 𝒜 i ↔ ((S ∈ 𝒜) ≠ (S ∆ ({i} : Finset ι) ∈ 𝒜)) := by rfl

/-- Equivalence of `influentialSet` with the cardinality-one condition
$|\{S, S \triangle \{i\}\} \cap \mathcal{A}| = 1$ from the source definition. -/
theorem mem_influentialSet_iff_ncard_eq_one {ι : Type*} [DecidableEq ι]
    {𝒜 : Set (Finset ι)} {i : ι} {S : Finset ι} :
    S ∈ influentialSet 𝒜 i ↔
      (({S, S ∆ ({i} : Finset ι)} : Set (Finset ι)) ∩ 𝒜).ncard = 1 := by
  have hne : S ≠ S ∆ ({i} : Finset ι) := fun h ↦ by
    have hi := congrArg (i ∈ ·) h
    by_cases hm : i ∈ S <;> simp [Finset.mem_symmDiff, hm] at hi
  rw [mem_influentialSet]
  by_cases hS : S ∈ 𝒜 <;> by_cases hT : S ∆ ({i} : Finset ι) ∈ 𝒜
  · have hint : (({S, S ∆ ({i} : Finset ι)} : Set (Finset ι)) ∩ 𝒜) =
        {S, S ∆ ({i} : Finset ι)} := by
      ext X; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
    simp [hS, hT, hint, Set.ncard_pair hne]
  · have hint : (({S, S ∆ ({i} : Finset ι)} : Set (Finset ι)) ∩ 𝒜) = {S} := by
      ext X; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨rfl | rfl, hX⟩; exacts [rfl, (hT hX).elim],
        by rintro rfl; exact ⟨Or.inl rfl, hS⟩⟩
    simp [hS, hT, hint]
  · have hint : (({S, S ∆ ({i} : Finset ι)} : Set (Finset ι)) ∩ 𝒜) =
        {S ∆ ({i} : Finset ι)} := by
      ext X; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨rfl | rfl, hX⟩; exacts [(hS hX).elim, rfl],
        by rintro rfl; exact ⟨Or.inr rfl, hT⟩⟩
    simp [hS, hT, hint]
  · have hint : (({S, S ∆ ({i} : Finset ι)} : Set (Finset ι)) ∩ 𝒜) = ∅ := by
      ext X; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, hX⟩
      · exact hS hX
      · exact hT hX
    simp [hS, hT, hint]

/-- The $i$-influence
$I_i^{\mathbf{p}}(\mathcal{A}) = \mu_{\mathbf{p}}(\mathcal{I}_i(\mathcal{A}))$. -/
def coordInf {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (𝒜 : Set (Finset ι))
    (i : ι) : ℝ :=
  biasedMeasure p (influentialSet 𝒜 i)

theorem coordInf_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (𝒜 : Set (Finset ι)) (i : ι) :
    coordInf p 𝒜 i = biasedMeasure p (influentialSet 𝒜 i) := by rfl

theorem coordInf_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ j, p j ∈ Set.Icc 0 1) (𝒜 : Set (Finset ι)) (i : ι) :
    0 ≤ coordInf p 𝒜 i :=
  biasedMeasure_nonneg hp (influentialSet 𝒜 i)

/-- For an increasing family $\mathcal{A}$, the $i$-influence equals
$\mu_{\mathbf{p}_{-i}}(\mathcal{A}(i) \setminus \mathcal{A}(\bar i))$. -/
theorem coordInf_eq_section_diff {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) (i : ι) :
    coordInf p 𝒜 i =
      biasedMeasure (deleteCoord p i) (sectionPresent 𝒜 i \ sectionAbsent 𝒜 i) := by
  rw [coordInf_def, biasedMeasure_eq_add_sections p (influentialSet 𝒜 i) i]
  have h1 : sectionAbsent (influentialSet 𝒜 i) i = sectionPresent 𝒜 i \ sectionAbsent 𝒜 i := by
    ext S
    simp only [mem_sectionAbsent, mem_influentialSet, Set.mem_sdiff, mem_sectionPresent, ne_eq]
    have hsym : embedWithout i S ∆ ({i} : Finset ι) = insert i (embedWithout i S) := by
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [Finset.mem_symmDiff]
      · simp [Finset.mem_symmDiff, hxi]
    rw [hsym]
    have hsub : embedWithout i S ∈ 𝒜 → insert i (embedWithout i S) ∈ 𝒜 :=
      fun h ↦ sectionAbsent_subset_sectionPresent h𝒜 i h
    tauto
  have h2 : sectionPresent (influentialSet 𝒜 i) i = sectionPresent 𝒜 i \ sectionAbsent 𝒜 i := by
    ext S
    simp only [mem_sectionPresent, mem_influentialSet, Set.mem_sdiff, mem_sectionAbsent, ne_eq]
    have hsym : insert i (embedWithout i S) ∆ ({i} : Finset ι) = embedWithout i S := by
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [Finset.mem_symmDiff]
      · simp [Finset.mem_symmDiff, hxi]
    rw [hsym]
    have hsub : embedWithout i S ∈ 𝒜 → insert i (embedWithout i S) ∈ 𝒜 :=
      fun h ↦ sectionAbsent_subset_sectionPresent h𝒜 i h
    tauto
  rw [h1, h2]
  ring

theorem coordInf_eq_section_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) (i : ι) :
    coordInf p 𝒜 i =
      biasedMeasure (deleteCoord p i) (sectionPresent 𝒜 i) -
        biasedMeasure (deleteCoord p i) (sectionAbsent 𝒜 i) := by
  rw [coordInf_eq_section_diff p h𝒜 i,
    biasedMeasure_diff_of_subset _ (sectionAbsent_subset_sectionPresent h𝒜 i)]

/-- Restriction $A \cap I$ of a finite set $A \subseteq \iota$ viewed inside `Finset ↥I`. -/
def restrictTo {ι : Type*} (I : Finset ι) (A : Finset ι) : Finset ↥I :=
  by classical exact Finset.filter (fun x : ↥I ↦ x.1 ∈ A) I.attach

theorem restrictTo_def {ι : Type*} [DecidableEq ι] (I : Finset ι) (A : Finset ι) :
    restrictTo I A = Finset.filter (fun x : ↥I ↦ x.1 ∈ A) I.attach := by
  ext x
  rw [restrictTo]
  simp

@[simp, grind =] theorem mem_restrictTo {ι : Type*} {I A : Finset ι} {x : ↥I} :
    x ∈ restrictTo I A ↔ (x : ι) ∈ A := by
  classical simp [restrictTo_def]

theorem restrictTo_mono {ι : Type*} (I : Finset ι) {A B : Finset ι} (h : A ⊆ B) :
    restrictTo I A ⊆ restrictTo I B :=
  fun _ hx ↦ mem_restrictTo.mpr (h (mem_restrictTo.mp hx))

@[simp] theorem map_subtype_restrictTo {ι : Type*} [DecidableEq ι] (I A : Finset ι) :
    (restrictTo I A).map (Function.Embedding.subtype _) = A ∩ I := by
  ext x
  simp [and_comm]

/-- Marginalization of $\mu_{\mathbf{p}}$ under projection onto a coordinate subset $I$:
$\mu_{\mathbf{p}}(\{A : A \cap I \in \mathcal{H}\}) = \mu_{\mathbf{p}|_I}(\mathcal{H})$. -/
theorem biasedMeasure_preimage_restrictTo {ι : Type*} [Fintype ι] (p : ι → ℝ) (I : Finset ι)
    (ℋ : Set (Finset ↥I)) :
    biasedMeasure p {A : Finset ι | restrictTo I A ∈ ℋ} =
      biasedMeasure (fun x : ↥I ↦ p x.1) ℋ := by
  classical
  let e : Finset ↥I × Finset ↥Iᶜ ≃ Finset ι :=
    { toFun := fun uv ↦
        uv.1.map (Function.Embedding.subtype _) ∪ uv.2.map (Function.Embedding.subtype _)
      invFun := fun A ↦ (restrictTo I A, restrictTo Iᶜ A)
      left_inv := fun ⟨u, v⟩ ↦ by
        ext x
        · obtain ⟨x, hxI⟩ := x; simp [hxI]
        · obtain ⟨x, hxIc⟩ := x
          have hnot : x ∉ I := Finset.mem_compl.mp hxIc
          simp [hnot]
      right_inv := fun A ↦ by
        ext x
        by_cases hx : x ∈ I <;> simp }
  have hw : ∀ (u : Finset ↥I) (v : Finset ↥Iᶜ),
      biasedWeight p (e (u, v)) =
        biasedWeight (fun x : ↥I ↦ p x.1) u * biasedWeight (fun y : ↥Iᶜ ↦ p y.1) v := by
    intro u v
    rw [biasedWeight_eq_prod_ite, biasedWeight_eq_prod_ite, biasedWeight_eq_prod_ite]
    rw [← Finset.prod_compl_mul_prod I, mul_comm]
    congr 1
    · rw [← Finset.prod_attach I]
      refine Finset.prod_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
      simp [e, hx]
    · rw [← Finset.prod_attach Iᶜ]
      refine Finset.prod_congr rfl fun ⟨y, hy⟩ _ ↦ ?_
      have hnot : y ∉ I := Finset.mem_compl.mp hy
      simp [e, hnot]
  have hmem : ∀ (u : Finset ↥I) (v : Finset ↥Iᶜ), restrictTo I (e (u, v)) = u := fun u v ↦ by
    ext ⟨x, hx⟩
    simp [e, hx]
  rw [biasedMeasure_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ u : Finset ↥I,
      (∑ v : Finset ↥Iᶜ,
        if e (u, v) ∈ {A | restrictTo I A ∈ ℋ} then biasedWeight p (e (u, v)) else 0) =
        if u ∈ ℋ then biasedWeight (fun x : ↥I ↦ p x.1) u else 0 := by
    intro u
    by_cases hu : u ∈ ℋ
    · simp only [Set.mem_ofPred_eq, hmem, hu, ↓reduceIte, hw, ← Finset.mul_sum,
        sum_biasedWeight, mul_one]
    · simp [Set.mem_ofPred_eq, hmem, hu]
  simp_rw [hinner, ← biasedMeasure_def]

/-! ### Product-Maximizing Probability Pairs -/

/-- Predicate for the concluding open problem: a pair of probability vectors
$\mathbf{p}, \mathbf{q} \in (0, 1)^\iota$ satisfies `IsProductMaximizerPair p q` if every pair of
cross-intersecting families $\mathcal{A}, \mathcal{B} \subseteq 2^\iota$ satisfies
$\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) \le \max_{i \in \iota} p_i q_i$. -/
def IsProductMaximizerPair {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p q : ι → ℝ) : Prop :=
  (∀ i, p i ∈ Set.Ioo 0 1) ∧ (∀ i, q i ∈ Set.Ioo 0 1) ∧
    ∀ 𝒜 ℬ : Set (Finset ι), Set.CrossIntersecting 𝒜 ℬ →
      biasedMeasure p 𝒜 * biasedMeasure q ℬ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ p i * q i)

theorem isProductMaximizerPair_def {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p q : ι → ℝ) :
    IsProductMaximizerPair p q ↔
      (∀ i, p i ∈ Set.Ioo 0 1) ∧ (∀ i, q i ∈ Set.Ioo 0 1) ∧
        ∀ 𝒜 ℬ : Set (Finset ι), Set.CrossIntersecting 𝒜 ℬ →
          biasedMeasure p 𝒜 * biasedMeasure q ℬ ≤
            Finset.univ.sup' Finset.univ_nonempty (fun i ↦ p i * q i) := by rfl

/-- For every $\mathbf{p}, \mathbf{q}$ on a nonempty finite ground set, a common star attains
$\max_{i \in \iota} p_i q_i$. -/
theorem exists_crossIntersecting_star_eq_max_prod {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (p q : ι → ℝ) :
    ∃ j : ι, Set.CrossIntersecting (starFamily j) (starFamily j) ∧
      biasedMeasure p (starFamily j) * biasedMeasure q (starFamily j) =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ p i * q i) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ p i * q i)
  exact ⟨j, crossIntersecting_starFamily j, by simp [hj]⟩

/-- Not all pairs in $(0, 1)^2$ satisfy `IsProductMaximizerPair`. -/
theorem not_isProductMaximizerPair_rem1 : ¬ IsProductMaximizerPair rem1P rem1Q := by
  intro h
  rw [isProductMaximizerPair_def] at h
  obtain ⟨_, _, _, hmax, hcross, _, _, hgt⟩ := rem1_counterexample
  have hle := h.2.2 rem1A rem1B hcross
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ rem1P i * rem1Q i) ≤
      rem1P 0 * rem1Q 0 := by
    rw [Finset.sup'_le_iff]
    intro i _
    fin_cases i
    · exact le_rfl
    · exact hmax.le
  linarith

end Papers.arxiv_2607_26871
