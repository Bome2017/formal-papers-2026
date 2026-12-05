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

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.SetFamily.Shifting
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Data.Set.Card
public import Mathlib.Order.UpperLower.Closure

/-!
# Biased Product Measures, Stars, Upsets, and Transversals

Core definitions, canonical upstream bridges, monotone-upset and transversal reductions, and the
boundary counterexample for unrestricted first-coordinate weights in `arXiv:2607.26871`
(`arXiv:2607.26871v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_26871.biasedWeight`, `Papers.arxiv_2607_26871.biasedMeasure`:
  inhomogeneous $\mathbf{p}$-biased product weight and measure on `Set (Finset ι)`, with bridges to
  `BooleanFunction.pBiasedMeasure` and `ProbabilityTheory.bernoulliProdMeasure`.
- `Papers.arxiv_2607_26871.starFamily`, `Papers.arxiv_2607_26871.antiStarFamily`:
  principal coordinate stars $\mathcal{S}_j$ (built on `BooleanFunction.principalUpper`) and
  complementary antistars $\overline{\mathcal{S}}_j$.
- `Papers.arxiv_2607_26871.upset`, `Papers.arxiv_2607_26871.crossIntersecting_upset`,
  `Papers.arxiv_2607_26871.biasedMeasure_upset_eq_iff_isUpperSet`: upward closure
  $\mathcal{A}^\uparrow$ and monotone reduction.
- `Papers.arxiv_2607_26871.transversal`, `Papers.arxiv_2607_26871.transversal_eq_compl_notMem`,
  `Papers.arxiv_2607_26871.biasedMeasure_transversal`: transversal family $\mathcal{A}^*$ and
  complemented-measure identity
  $\mu_{\mathbf{q}}(\mathcal{A}^*) = 1 - \mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A})$.
- `Papers.arxiv_2607_26871.bellmanUpper`: rational log-odds comparison envelope
  $h_K(t) = \frac{1 - t}{1 + (K - 1) t}$.
- `Papers.arxiv_2607_26871.rem1_counterexample`,
  `Papers.arxiv_2607_26871.not_unrestrictedFirstCoordBound`: explicit counterexample on `Fin 2`
  refuting the unrestricted-$q_1$ variant.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 1 definitions (`\mu_{\mathbf{p}}`, `\mathcal{S}_j`),  (lines 87–195).
  - Section 2.1 (`\mathcal{A}^\uparrow`, `\mathcal{A}^*`), ,
    ,  (lines 368–437).
  - Section 2.2 rational envelope `h_K` (line 827).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

open MeasureTheory ProbabilityTheory
open scoped symmDiff

/-! ### Complemented vectors and log-odds rational envelope -/

/-- Coordinatewise complement $(\mathbf{1} - \mathbf{p})_i = 1 - p_i$ of a weight vector. -/
def complVec {ι : Type*} (p : ι → ℝ) : ι → ℝ := fun i ↦ 1 - p i

theorem complVec_def {ι : Type*} (p : ι → ℝ) : complVec p = fun i ↦ 1 - p i := by rfl

@[simp, grind =] theorem complVec_apply {ι : Type*} (p : ι → ℝ) (i : ι) :
    complVec p i = 1 - p i := by rfl

@[simp] theorem complVec_complVec {ι : Type*} (p : ι → ℝ) :
    complVec (complVec p) = p := by
  ext i; simp

/-- Rational log-odds comparison envelope $h_K(t) = \frac{1 - t}{1 + (K - 1) t}$. -/
def bellmanUpper (K t : ℝ) : ℝ := (1 - t) / (1 + (K - 1) * t)

theorem bellmanUpper_def (K t : ℝ) :
    bellmanUpper K t = (1 - t) / (1 + (K - 1) * t) := by rfl

@[simp] theorem bellmanUpper_zero (K : ℝ) : bellmanUpper K 0 = 1 := by
  simp [bellmanUpper]

@[simp] theorem bellmanUpper_one (K : ℝ) : bellmanUpper K 1 = 0 := by
  simp [bellmanUpper]

/-! ### Inhomogeneous $\mathbf{p}$-biased product weight and measure -/

section BiasedMeasure
variable {ι : Type*} [Fintype ι]

/-- The inhomogeneous $\mathbf{p}$-biased product weight
$\prod_{i \in A} p_i \prod_{i \notin A} (1 - p_i)$ of a finite subset $A \subseteq \iota$. -/
def biasedWeight (p : ι → ℝ) (A : Finset ι) : ℝ :=
  by classical exact ∏ i : ι, if i ∈ A then p i else 1 - p i

theorem biasedWeight_def (p : ι → ℝ) (A : Finset ι) :
    biasedWeight p A = (by classical exact ∏ i : ι, if i ∈ A then p i else 1 - p i) := by rfl

theorem biasedWeight_eq_prod_ite (p : ι → ℝ) (A : Finset ι) [DecidablePred (· ∈ A)] :
    biasedWeight p A = ∏ i : ι, if i ∈ A then p i else 1 - p i := by
  rw [biasedWeight_def]
  exact Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ A <;> simp [hi]

theorem biasedWeight_eq_prod_mul_prod [DecidableEq ι] (p : ι → ℝ) (A : Finset ι) :
    biasedWeight p A = (∏ i ∈ A, p i) * ∏ i ∈ Finset.univ \ A, (1 - p i) := by
  rw [biasedWeight_eq_prod_ite, Finset.prod_ite]
  have h1 : Finset.univ.filter (· ∈ A) = A := by ext i; simp
  have h2 : Finset.univ.filter (· ∉ A) = Finset.univ \ A := by ext i; simp
  rw [h1, h2]

@[simp] theorem biasedWeight_const (r : ℝ) (A : Finset ι) :
    biasedWeight (fun _ : ι ↦ r) A = BooleanFunction.pBiasedWeight r A := by
  classical
  rw [biasedWeight_eq_prod_mul_prod, BooleanFunction.pBiasedWeight_def, Finset.prod_const,
    Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A),
    Finset.card_univ]

theorem biasedWeight_nonneg {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (A : Finset ι) :
    0 ≤ biasedWeight p A := by
  classical
  rw [biasedWeight_eq_prod_ite]
  exact Finset.prod_nonneg fun i _ ↦ by
    split_ifs
    · exact (hp i).1
    · linarith [(hp i).2]

theorem biasedWeight_pos {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (A : Finset ι) :
    0 < biasedWeight p A := by
  classical
  rw [biasedWeight_eq_prod_ite]
  exact Finset.prod_pos fun i _ ↦ by
    split_ifs
    · exact (hp i).1
    · linarith [(hp i).2]

@[simp] theorem biasedWeight_compl [DecidableEq ι] (p : ι → ℝ) (A : Finset ι) :
    biasedWeight (complVec p) (Finset.univ \ A) = biasedWeight p A := by
  rw [biasedWeight_eq_prod_ite, biasedWeight_eq_prod_ite]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ A <;> simp [hi]

/-- Sum of inhomogeneous $\mathbf{p}$-biased weights over all subsets equals $1$. -/
@[simp] theorem sum_biasedWeight (p : ι → ℝ) : ∑ A : Finset ι, biasedWeight p A = 1 := by
  classical
  have h := Finset.prod_add p (fun i ↦ 1 - p i) (Finset.univ : Finset ι)
  have h1 : (∏ i : ι, (p i + (1 - p i))) = 1 := by simp
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [biasedWeight_eq_prod_mul_prod]

/-- The inhomogeneous $\mathbf{p}$-biased measure
$\mu_{\mathbf{p}}(\mathcal{A}) = \sum_{A \in \mathcal{A}} \mathrm{biasedWeight}(\mathbf{p}, A)$
of a set family $\mathcal{A} \subseteq 2^\iota$. -/
def biasedMeasure (p : ι → ℝ) (𝒜 : Set (Finset ι)) : ℝ :=
  by classical exact ∑ A : Finset ι, if A ∈ 𝒜 then biasedWeight p A else 0

theorem biasedMeasure_def (p : ι → ℝ) (𝒜 : Set (Finset ι)) [DecidablePred (· ∈ 𝒜)] :
    biasedMeasure p 𝒜 = ∑ A : Finset ι, if A ∈ 𝒜 then biasedWeight p A else 0 := by
  rw [biasedMeasure]
  exact Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A ∈ 𝒜 <;> simp [hA]

theorem biasedMeasure_eq_sum_indicator (p : ι → ℝ) (𝒜 : Set (Finset ι)) :
    biasedMeasure p 𝒜 = ∑ A : Finset ι, 𝒜.indicator (biasedWeight p) A := by
  classical
  rw [biasedMeasure_def]
  exact Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A ∈ 𝒜 <;> simp [hA]

/-- Homogeneous specialization of `biasedMeasure` to `BooleanFunction.pBiasedMeasure`. -/
@[simp] theorem biasedMeasure_const (r : ℝ) (𝒜 : Set (Finset ι)) :
    biasedMeasure (fun _ : ι ↦ r) 𝒜 = BooleanFunction.pBiasedMeasure r 𝒜 := by
  classical
  rw [biasedMeasure_def, BooleanFunction.pBiasedMeasure_def]
  simp

@[simp] theorem biasedMeasure_empty (p : ι → ℝ) :
    biasedMeasure p (∅ : Set (Finset ι)) = 0 := by
  classical simp [biasedMeasure_def]

@[simp] theorem biasedMeasure_univ (p : ι → ℝ) :
    biasedMeasure p (Set.univ : Set (Finset ι)) = 1 := by
  classical simp [biasedMeasure_def]

@[simp] theorem biasedMeasure_singleton (p : ι → ℝ) (A : Finset ι) :
    biasedMeasure p ({A} : Set (Finset ι)) = biasedWeight p A := by
  classical simp [biasedMeasure_def]

theorem biasedMeasure_compl (p : ι → ℝ) (𝒜 : Set (Finset ι)) :
    biasedMeasure p 𝒜ᶜ = 1 - biasedMeasure p 𝒜 := by
  classical
  have h : biasedMeasure p 𝒜 + biasedMeasure p 𝒜ᶜ = 1 := by
    rw [biasedMeasure_def, biasedMeasure_def, ← Finset.sum_add_distrib]
    have hsum : (∑ A : Finset ι,
        ((if A ∈ 𝒜 then biasedWeight p A else 0) +
          if A ∈ 𝒜ᶜ then biasedWeight p A else 0)) = ∑ A : Finset ι, biasedWeight p A :=
      Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A ∈ 𝒜 <;> simp [hA]
    rw [hsum, sum_biasedWeight]
  linarith

theorem biasedMeasure_nonneg {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (𝒜 : Set (Finset ι)) :
    0 ≤ biasedMeasure p 𝒜 := by
  classical
  rw [biasedMeasure_def]
  exact Finset.sum_nonneg fun A _ ↦ by
    split_ifs
    · exact biasedWeight_nonneg hp A
    · exact le_rfl

theorem biasedMeasure_mono {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) {𝒜 ℬ : Set (Finset ι)}
    (h : 𝒜 ⊆ ℬ) : biasedMeasure p 𝒜 ≤ biasedMeasure p ℬ := by
  classical
  rw [biasedMeasure_def, biasedMeasure_def]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  by_cases hA : A ∈ 𝒜
  · simp [hA, h hA]
  · simp only [hA, ↓reduceIte]
    split_ifs
    · exact biasedWeight_nonneg hp A
    · exact le_rfl

theorem biasedMeasure_le_one {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (𝒜 : Set (Finset ι)) :
    biasedMeasure p 𝒜 ≤ 1 :=
  (biasedMeasure_mono hp (Set.subset_univ 𝒜)).trans_eq (biasedMeasure_univ p)

theorem biasedMeasure_union_add_inter (p : ι → ℝ) (𝒜 ℬ : Set (Finset ι)) :
    biasedMeasure p (𝒜 ∪ ℬ) + biasedMeasure p (𝒜 ∩ ℬ) =
      biasedMeasure p 𝒜 + biasedMeasure p ℬ := by
  classical
  simp only [biasedMeasure_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hA : A ∈ 𝒜 <;> by_cases hB : A ∈ ℬ <;> simp [hA, hB, add_comm]

theorem biasedMeasure_union_le {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (𝒜 ℬ : Set (Finset ι)) :
    biasedMeasure p (𝒜 ∪ ℬ) ≤ biasedMeasure p 𝒜 + biasedMeasure p ℬ := by
  have h := biasedMeasure_union_add_inter p 𝒜 ℬ
  have h0 := biasedMeasure_nonneg hp (𝒜 ∩ ℬ)
  linarith

theorem biasedMeasure_diff_of_subset (p : ι → ℝ) {𝒜 ℬ : Set (Finset ι)} (h : 𝒜 ⊆ ℬ) :
    biasedMeasure p (ℬ \ 𝒜) = biasedMeasure p ℬ - biasedMeasure p 𝒜 := by
  classical
  have hadd : biasedMeasure p (ℬ \ 𝒜) + biasedMeasure p 𝒜 = biasedMeasure p ℬ := by
    simp only [biasedMeasure_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : A ∈ 𝒜
    · simp [hA, h hA]
    · by_cases hB : A ∈ ℬ <;> simp [hA, hB]
  linarith

theorem abs_biasedMeasure_sub_le_symmDiff {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (𝒜 ℬ : Set (Finset ι)) :
    |biasedMeasure p 𝒜 - biasedMeasure p ℬ| ≤ biasedMeasure p (𝒜 ∆ ℬ) := by
  have h1 : 𝒜 ⊆ ℬ ∪ (𝒜 ∆ ℬ) := fun A hA ↦ by
    by_cases hB : A ∈ ℬ
    · exact Or.inl hB
    · exact Or.inr (Or.inl ⟨hA, hB⟩)
  have h2 : ℬ ⊆ 𝒜 ∪ (𝒜 ∆ ℬ) := fun A hB ↦ by
    by_cases hA : A ∈ 𝒜
    · exact Or.inl hA
    · exact Or.inr (Or.inr ⟨hB, hA⟩)
  have u1 := (biasedMeasure_mono hp h1).trans (biasedMeasure_union_le hp ℬ (𝒜 ∆ ℬ))
  have u2 := (biasedMeasure_mono hp h2).trans (biasedMeasure_union_le hp 𝒜 (𝒜 ∆ ℬ))
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem biasedMeasure_eq_zero_iff {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {𝒜 : Set (Finset ι)} : biasedMeasure p 𝒜 = 0 ↔ 𝒜 = ∅ := by
  classical
  refine ⟨fun h0 ↦ Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦ ?_, fun h ↦ by simp [h]⟩
  rw [biasedMeasure_def] at h0
  have hnonneg : ∀ B ∈ (Finset.univ : Finset (Finset ι)),
      0 ≤ (if B ∈ 𝒜 then biasedWeight p B else 0) := fun B _ ↦ by
    split_ifs
    · exact (biasedWeight_pos hp B).le
    · exact le_rfl
  have hA0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 A (Finset.mem_univ A)
  simp only [hA, ↓reduceIte] at hA0
  exact (biasedWeight_pos hp A).ne' hA0

theorem biasedMeasure_eq_one_iff {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {𝒜 : Set (Finset ι)} : biasedMeasure p 𝒜 = 1 ↔ 𝒜 = Set.univ := by
  have h := biasedMeasure_compl p 𝒜
  refine ⟨fun h1 ↦ ?_, fun hu ↦ by simp [hu]⟩
  have hc : biasedMeasure p 𝒜ᶜ = 0 := by linarith
  have hemp : 𝒜ᶜ = ∅ := (biasedMeasure_eq_zero_iff hp).mp hc
  ext A
  simp only [Set.mem_univ, iff_true]
  by_contra hA
  exact Set.eq_empty_iff_forall_notMem.mp hemp A hA

theorem biasedMeasure_eq_of_subset_iff {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {𝒜 ℬ : Set (Finset ι)} (hsub : 𝒜 ⊆ ℬ) :
    biasedMeasure p 𝒜 = biasedMeasure p ℬ ↔ 𝒜 = ℬ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdiff : biasedMeasure p (ℬ \ 𝒜) = 0 := by
    rw [biasedMeasure_diff_of_subset p hsub, heq, sub_self]
  have hemp : ℬ \ 𝒜 = ∅ := (biasedMeasure_eq_zero_iff hp).mp hdiff
  refine Set.Subset.antisymm hsub fun A hB ↦ ?_
  by_contra hA
  exact Set.eq_empty_iff_forall_notMem.mp hemp A ⟨hB, hA⟩

theorem biasedMeasure_half (𝒜 : Set (Finset ι)) :
    biasedMeasure (fun _ : ι ↦ (1 / 2 : ℝ)) 𝒜 = (𝒜.ncard : ℝ) / 2 ^ Fintype.card ι := by
  classical
  rw [biasedMeasure_const, BooleanFunction.pBiasedMeasure_half]
  congr 2
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simp

private lemma continuous_finset_prod_aux {α X : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun p : X ↦ ∏ a ∈ s, f a p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_sum_aux {α X : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun p : X ↦ ∑ a ∈ s, f a p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

theorem continuous_biasedWeight (A : Finset ι) :
    Continuous (fun p : ι → ℝ ↦ biasedWeight p A) := by
  classical
  simp_rw [biasedWeight_eq_prod_ite]
  refine continuous_finset_prod_aux Finset.univ _ fun i _ ↦ ?_
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte]; exact continuous_apply i
  · simp only [hi, ↓reduceIte]; exact continuous_const.sub (continuous_apply i)

theorem continuous_biasedMeasure (𝒜 : Set (Finset ι)) :
    Continuous (fun p : ι → ℝ ↦ biasedMeasure p 𝒜) := by
  classical
  simp_rw [biasedMeasure_def]
  refine continuous_finset_sum_aux Finset.univ _ fun A _ ↦ ?_
  by_cases hA : A ∈ 𝒜
  · simp only [hA, ↓reduceIte]; exact continuous_biasedWeight A
  · simp only [hA, ↓reduceIte]; exact continuous_const

/-! ### Canonical bridge to `ProbabilityTheory.bernoulliProdMeasure` -/

/-- Bijection sending a Boolean configuration $\omega : \iota \to \mathrm{Bool}$ to the finite set
$\{i \in \iota : \omega_i = \mathrm{true}\}$. -/
def boolToFinset (ω : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ ω i = true

theorem boolToFinset_def (ω : ι → Bool) :
    boolToFinset ω = Finset.univ.filter fun i ↦ ω i = true := by rfl

@[simp, grind =] theorem mem_boolToFinset {ω : ι → Bool} {i : ι} :
    i ∈ boolToFinset ω ↔ ω i = true := by
  simp [boolToFinset]

/-- Equivalence between Boolean configurations $\iota \to \mathrm{Bool}$ and `Finset ι`. -/
def boolToFinsetEquiv : (ι → Bool) ≃ Finset ι where
  toFun := boolToFinset
  invFun A i := by classical exact decide (i ∈ A)
  left_inv ω := by ext i; classical simp [boolToFinset]
  right_inv A := by ext i; classical simp [boolToFinset]

@[simp] theorem boolToFinsetEquiv_apply (ω : ι → Bool) :
    boolToFinsetEquiv ω = boolToFinset ω := by rfl

@[simp] theorem boolToFinsetEquiv_symm_apply (A : Finset ι) (i : ι) :
    (boolToFinsetEquiv.symm A i = true) ↔ i ∈ A := by
  classical simp [boolToFinsetEquiv]

/-- Bridge identifying `(bernoulliProdMeasure p).real (boolToFinset ⁻¹' 𝒜)` with
`biasedMeasure (fun i ↦ (p i : ℝ)) 𝒜`. -/
theorem bernoulliProdMeasure_real_preimage_boolToFinset (p : ι → unitInterval)
    (𝒜 : Set (Finset ι)) :
    (bernoulliProdMeasure p).real (boolToFinset ⁻¹' 𝒜) =
      biasedMeasure (fun i ↦ (p i : ℝ)) 𝒜 := by
  classical
  rw [bernoulliProdMeasure_real_apply, tsum_fintype, biasedMeasure_eq_sum_indicator,
    ← Equiv.sum_comp boolToFinsetEquiv
      (fun A ↦ 𝒜.indicator (biasedWeight fun i ↦ (p i : ℝ)) A)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : boolToFinset ω ∈ 𝒜
  · simp only [Set.mem_preimage, hω, Set.indicator_of_mem, boolToFinsetEquiv_apply,
      biasedWeight_eq_prod_ite, mem_boolToFinset]
  · simp [hω]

/-- Expectation under `bernoulliProdMeasure p` of $g \circ \mathrm{boolToFinset}$ equals the
$\mathbf{p}$-biased finite sum $\sum_A \mu_{\mathbf{p}}(\{A\}) g(A)$. -/
theorem integral_bernoulliProdMeasure_boolToFinset (p : ι → unitInterval)
    (g : Finset ι → ℝ) :
    ∫ ω, g (boolToFinset ω) ∂bernoulliProdMeasure p =
      ∑ A : Finset ι, biasedWeight (fun i ↦ (p i : ℝ)) A * g A := by
  classical
  rw [integral_bernoulliProdMeasure_fintype, tsum_fintype]
  rw [← Equiv.sum_comp boolToFinsetEquiv (fun A ↦ biasedWeight (fun i ↦ (p i : ℝ)) A * g A)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [boolToFinsetEquiv_apply, biasedWeight_eq_prod_ite, mem_boolToFinset]

end BiasedMeasure

/-! ### Stars, Antistars, Upsets, and Transversals -/

/-- The principal star $\mathcal{S}_j = \{A \subseteq \iota : j \in A\}$, defined via
`BooleanFunction.principalUpper {j}`. -/
def starFamily {ι : Type*} (j : ι) : Set (Finset ι) :=
  BooleanFunction.principalUpper {j}

theorem starFamily_def {ι : Type*} (j : ι) :
    starFamily j = BooleanFunction.principalUpper {j} := by rfl

@[simp, grind =] theorem mem_starFamily {ι : Type*} {j : ι} {A : Finset ι} :
    A ∈ starFamily j ↔ j ∈ A := by
  simp [starFamily]

theorem isUpperSet_starFamily {ι : Type*} (j : ι) : IsUpperSet (starFamily j) :=
  BooleanFunction.isUpperSet_principalUpper {j}

/-- The complementary antistar $\overline{\mathcal{S}}_j = \{A \subseteq \iota : j \notin A\}$. -/
def antiStarFamily {ι : Type*} (j : ι) : Set (Finset ι) :=
  (starFamily j)ᶜ

theorem antiStarFamily_def {ι : Type*} (j : ι) :
    antiStarFamily j = (starFamily j)ᶜ := by rfl

@[simp, grind =] theorem mem_antiStarFamily {ι : Type*} {j : ι} {A : Finset ι} :
    A ∈ antiStarFamily j ↔ j ∉ A := by
  simp [antiStarFamily]

theorem crossIntersecting_starFamily {ι : Type*} [DecidableEq ι] (j : ι) :
    Set.CrossIntersecting (starFamily j) (starFamily j) := by
  intro A hA B hB hdisj
  exact Finset.disjoint_left.mp hdisj (mem_starFamily.mp hA) (mem_starFamily.mp hB)

/-- Upward closure $\mathcal{A}^\uparrow = \{B : \exists A \in \mathcal{A}, A \subseteq B\}$,
wrapping Mathlib's `upperClosure`. -/
def upset {α : Type*} [Preorder α] (𝒜 : Set α) : Set α :=
  (upperClosure 𝒜 : Set α)

theorem upset_def {α : Type*} [Preorder α] (𝒜 : Set α) :
    upset 𝒜 = (upperClosure 𝒜 : Set α) := by rfl

@[simp, grind =] theorem mem_upset {α : Type*} [Preorder α] {𝒜 : Set α} {B : α} :
    B ∈ upset 𝒜 ↔ ∃ A ∈ 𝒜, A ≤ B :=
  mem_upperClosure

theorem subset_upset {α : Type*} [Preorder α] (𝒜 : Set α) : 𝒜 ⊆ upset 𝒜 :=
  subset_upperClosure

theorem isUpperSet_upset {α : Type*} [Preorder α] (𝒜 : Set α) : IsUpperSet (upset 𝒜) :=
  (upperClosure 𝒜).upper

@[simp] theorem upset_eq_self_iff {α : Type*} [Preorder α] {𝒜 : Set α} :
    upset 𝒜 = 𝒜 ↔ IsUpperSet 𝒜 :=
  upperClosure_eq

/-- Upward closures of cross-intersecting set families remain cross-intersecting. -/
theorem crossIntersecting_upset {α : Type*} [DecidableEq α] {𝒜 ℬ : Set (Finset α)}
    (hcross : Set.CrossIntersecting 𝒜 ℬ) :
    Set.CrossIntersecting (upset 𝒜) (upset ℬ) := by
  intro A' hA' B' hB' hdisj
  obtain ⟨A, hA, hAA'⟩ := mem_upset.mp hA'
  obtain ⟨B, hB, hBB'⟩ := mem_upset.mp hB'
  exact hcross hA hB (hdisj.mono hAA' hBB')

/-- Monotonicity of $\mu_{\mathbf{p}}$ under upward closure. -/
theorem biasedMeasure_le_upset {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (𝒜 : Set (Finset ι)) :
    biasedMeasure p 𝒜 ≤ biasedMeasure p (upset 𝒜) :=
  biasedMeasure_mono hp (subset_upset 𝒜)

/-- Under $\mathbf{p} \in (0, 1)^\iota$,
$\mu_{\mathbf{p}}(\mathcal{A}^\uparrow) = \mu_{\mathbf{p}}(\mathcal{A})$ holds if and only if
$\mathcal{A}$ is increasing. -/
theorem biasedMeasure_upset_eq_iff_isUpperSet {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {𝒜 : Set (Finset ι)} :
    biasedMeasure p (upset 𝒜) = biasedMeasure p 𝒜 ↔ IsUpperSet 𝒜 := by
  rw [eq_comm, biasedMeasure_eq_of_subset_iff hp (subset_upset 𝒜), eq_comm, upset_eq_self_iff]

/-- The transversal $\mathcal{A}^* = \{B : \forall A \in \mathcal{A}, B \cap A \neq \emptyset\}$
of a set family $\mathcal{A}$. -/
def transversal {α : Type*} (𝒜 : Set (Finset α)) : Set (Finset α) :=
  {B | ∀ A ∈ 𝒜, ¬ Disjoint B A}

theorem transversal_def {α : Type*} (𝒜 : Set (Finset α)) :
    transversal 𝒜 = {B | ∀ A ∈ 𝒜, ¬ Disjoint B A} := by rfl

@[simp, grind =] theorem mem_transversal {α : Type*} {𝒜 : Set (Finset α)}
    {B : Finset α} :
    B ∈ transversal 𝒜 ↔ ∀ A ∈ 𝒜, ¬ Disjoint B A := by rfl

theorem crossIntersecting_iff_subset_transversal {α : Type*} [DecidableEq α]
    {𝒜 ℬ : Set (Finset α)} :
    Set.CrossIntersecting 𝒜 ℬ ↔ ℬ ⊆ transversal 𝒜 :=
  ⟨fun h _ hB _ hA hBA ↦ h hA hB hBA.symm, fun h _ hA _ hB hAB ↦ h hB _ hA hAB.symm⟩

theorem isUpperSet_transversal {α : Type*} (𝒜 : Set (Finset α)) :
    IsUpperSet (transversal 𝒜) :=
  fun _ _ hB h1 A hA hdisj ↦ h1 A hA (hdisj.mono_left hB)

/-- For an increasing family $\mathcal{A}$, the transversal equals
$\{B : \iota \setminus B \notin \mathcal{A}\}$. -/
theorem transversal_eq_compl_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) :
    transversal 𝒜 = {B : Finset ι | Finset.univ \ B ∉ 𝒜} := by
  ext B
  simp only [mem_transversal, Set.mem_ofPred_eq]
  refine ⟨fun h hmem ↦ h (Finset.univ \ B) hmem disjoint_sdiff_self_right,
    fun hnot A hA hdisj ↦ ?_⟩
  have hsub : A ⊆ Finset.univ \ B := fun x hxA ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj.symm hxA⟩
  exact hnot (h𝒜 hsub hA)

/-- Transversal measure identity
$\mu_{\mathbf{q}}(\mathcal{A}^*) = 1 - \mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A})$
for any increasing family $\mathcal{A}$ and weight vector $\mathbf{q}$. -/
theorem biasedMeasure_transversal {ι : Type*} [Fintype ι]
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) (q : ι → ℝ) :
    biasedMeasure q (transversal 𝒜) = 1 - biasedMeasure (complVec q) 𝒜 := by
  classical
  rw [transversal_eq_compl_notMem h𝒜, ← biasedMeasure_compl (complVec q) 𝒜,
    biasedMeasure_def, biasedMeasure_def]
  let e : Finset ι ≃ Finset ι :=
    { toFun := fun B ↦ Finset.univ \ B
      invFun := fun B ↦ Finset.univ \ B
      left_inv := fun B ↦ by simp
      right_inv := fun B ↦ by simp }
  rw [← Equiv.sum_comp e (fun A ↦ if A ∈ 𝒜ᶜ then biasedWeight (complVec q) A else 0)]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hB : biasedWeight (complVec q) (Finset.univ \ B) = biasedWeight q B :=
    biasedWeight_compl q B
  by_cases hm : Finset.univ \ B ∈ 𝒜
  · simp [e, hm]
  · simp [e, hm, hB]

@[simp] theorem transversal_starFamily {ι : Type*} (j : ι) :
    transversal (starFamily j) = starFamily j := by
  ext B
  simp only [mem_transversal, mem_starFamily]
  refine ⟨fun h ↦ ?_, fun hj A hA hdisj ↦ Finset.disjoint_left.mp hdisj hj hA⟩
  by_contra hnot
  exact h {j} (Finset.mem_singleton_self j) (Finset.disjoint_singleton_right.mpr hnot)

/-- Monotone transversal reduction: if $\mathcal{A}, \mathcal{B}$ are cross-intersecting and
$\mathcal{A}$ is increasing, then
$\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) \le
\mu_{\mathbf{p}}(\mathcal{A}) (1 - \mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A}))$. -/
theorem biasedMeasure_mul_le_separation {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    {𝒜 ℬ : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) (hcross : Set.CrossIntersecting 𝒜 ℬ) :
    biasedMeasure p 𝒜 * biasedMeasure q ℬ ≤
      biasedMeasure p 𝒜 * (1 - biasedMeasure (complVec q) 𝒜) := by
  rw [← biasedMeasure_transversal h𝒜 q]
  exact mul_le_mul_of_nonneg_left
    (biasedMeasure_mono hq (crossIntersecting_iff_subset_transversal.mp hcross))
    (biasedMeasure_nonneg hp 𝒜)

/-! ### Counterexample to the Unrestricted First-Coordinate Variant -/

/-- First probability vector $\mathbf{p} = (1/10, 1/5)$ in the two-coordinate counterexample. -/
def rem1P : Fin 2 → ℝ := ![1 / 10, 1 / 5]

/-- Second probability vector $\mathbf{q} = (4/5, 3/8)$ in the two-coordinate counterexample. -/
def rem1Q : Fin 2 → ℝ := ![4 / 5, 3 / 8]

/-- Nonempty-subset family $\mathcal{A} = 2^{[2]} \setminus \{\emptyset\}$ on `Fin 2`. -/
def rem1A : Set (Finset (Fin 2)) := {A | A ≠ ∅}

/-- Singleton family $\mathcal{B} = \{\{0, 1\}\}$ on `Fin 2`. -/
def rem1B : Set (Finset (Fin 2)) := {Finset.univ}

/-- Explicit verification of the two-coordinate counterexample: $\mathcal{A}, \mathcal{B}$ are
cross-intersecting, coordinate $0$ uniquely maximizes $p_i q_i$ with $p_1, q_1 \le 1/2$ on
coordinate $1$, yet
$\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) = 21/250 > 2/25 = p_0 q_0$. -/
theorem rem1_counterexample :
    (∀ i : Fin 2, rem1P i ∈ Set.Ioo 0 1 ∧ rem1Q i ∈ Set.Ioo 0 1) ∧
    rem1P 1 ≤ 1 / 2 ∧ rem1Q 1 ≤ 1 / 2 ∧
    rem1P 1 * rem1Q 1 < rem1P 0 * rem1Q 0 ∧
    Set.CrossIntersecting rem1A rem1B ∧
    biasedMeasure rem1P rem1A = 7 / 25 ∧
    biasedMeasure rem1Q rem1B = 3 / 10 ∧
    rem1P 0 * rem1Q 0 < biasedMeasure rem1P rem1A * biasedMeasure rem1Q rem1B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [rem1P, rem1Q] <;> norm_num
  · simp [rem1P]; norm_num
  · simp [rem1Q]; norm_num
  · simp [rem1P, rem1Q]; norm_num
  · intro A hA B hB hdisj
    have hBu : B = Finset.univ := hB
    subst hBu
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_univ x)
  · have hcomp : rem1A = ({∅} : Set (Finset (Fin 2)))ᶜ := by ext A; simp [rem1A]
    rw [hcomp, biasedMeasure_compl, biasedMeasure_singleton, biasedWeight_eq_prod_mul_prod]
    simp [Fin.prod_univ_two, rem1P]
    norm_num
  · rw [rem1B, biasedMeasure_singleton, biasedWeight_eq_prod_mul_prod]
    simp [Fin.prod_univ_two, rem1Q]
    norm_num
  · have hcomp : rem1A = ({∅} : Set (Finset (Fin 2)))ᶜ := by ext A; simp [rem1A]
    have hA : biasedMeasure rem1P rem1A = 7 / 25 := by
      rw [hcomp, biasedMeasure_compl, biasedMeasure_singleton, biasedWeight_eq_prod_mul_prod]
      simp [Fin.prod_univ_two, rem1P]; norm_num
    have hB : biasedMeasure rem1Q rem1B = 3 / 10 := by
      rw [rem1B, biasedMeasure_singleton, biasedWeight_eq_prod_mul_prod]
      simp [Fin.prod_univ_two, rem1Q]; norm_num
    rw [hA, hB]
    simp [rem1P, rem1Q]
    norm_num

/-- The original Suda–Tanaka–Tokushige formulation imposing $p_i, q_i \le 1/2$ only for $i \ge 2$
is false. -/
theorem not_unrestrictedFirstCoordBound :
    ¬ (∀ (n : ℕ) (hn : 2 ≤ n) (p q : Fin n → ℝ),
        (∀ i, p i ∈ Set.Ioo 0 1) → (∀ i, q i ∈ Set.Ioo 0 1) →
        (∀ i : Fin n, i ≠ ⟨0, by omega⟩ → p i ≤ 1 / 2 ∧ q i ≤ 1 / 2) →
        (∀ i : Fin n, p i * q i ≤ p ⟨0, by omega⟩ * q ⟨0, by omega⟩) →
        ∀ 𝒜 ℬ : Set (Finset (Fin n)), Set.CrossIntersecting 𝒜 ℬ →
          biasedMeasure p 𝒜 * biasedMeasure q ℬ ≤ p ⟨0, by omega⟩ * q ⟨0, by omega⟩) := by
  intro hall
  obtain ⟨h01, hp1, hq1, hmax, hcross, _, _, hgt⟩ := rem1_counterexample
  have hle := hall 2 le_rfl rem1P rem1Q (fun i ↦ (h01 i).1) (fun i ↦ (h01 i).2)
    (fun i hi ↦ by fin_cases i; exacts [(hi rfl).elim, ⟨hp1, hq1⟩])
    (fun i ↦ by fin_cases i; exacts [le_rfl, hmax.le]) rem1A rem1B hcross
  change biasedMeasure rem1P rem1A * biasedMeasure rem1Q rem1B ≤ rem1P 0 * rem1Q 0 at hle
  linarith

end Papers.arxiv_2607_26871
