module

public import PaperLib.Combinatorics.Additive.AdditiveDimension
public import PaperLib.Probability.Combinatorics.SubsetSumEntropy

/-!
# Dissociated Multisets and Abelian-Group Zeroth-Order Rényi Entropy Bounds

This module formalizes the additive-combinatorial dissociated multiset theory and the zeroth-order
Rényi entropy comparison bounds from Section 3 of Jiange Li, *Multiplicative comparisons of Rényi
entropies for weighted Bernoulli sums* (`main.tex`):

1. **Dissociated lists and multisets**: `List.IsAddDissociated` and `Multiset.IsAddDissociated`
   formulate dissociativity via triviality of `{-1, 0, 1}`-combinations, proved equivalent to
   distinctness of all submultiset sums (`Multiset.isAddDissociated_iff_nodup_powerset_sum`) and to
   `Nodup ∧ AddDissociated` (`Multiset.isAddDissociated_iff_nodup_and_addDissociated`).
2. **Maximal dissociated submultisets and `{-1, 0, 1}` representations**:
   `Multiset.IsMaximalAddDissociated`, unconditional existence
   (`Multiset.exists_isMaximalAddDissociated`), and the signed representation lemma
   (`Multiset.IsMaximalAddDissociated.exists_coeff_sum_eq`,
   `Multiset.IsMaximalAddDissociated.exists_finset_coeff_sum_eq`,
   `Multiset.IsMaximalAddDissociated.exists_real_coeff_sum_eq`).
3. **Abelian-group biased Bernoulli zeroth-order comparison**: `ProbabilityTheory.IsBernoulliRV`,
   measurable discrete fiber summability without topological or decidability assumptions on `G`,
   the maximal-dissociated support bound $H_0(S_g) \le |J| \log(m + 1)$, the dissociated
   min-entropy lower bound $H_\infty(S_g) \ge -|J| \log(1 - p)$, and the general comparison
   `ProbabilityTheory.renyiEntropyRVReal_zero_le_mul_top_abelian`.
4. **Symmetric real specialization and mixed torsion/free witness**: specialization to uniform
   weighted subset sums (`ProbabilityTheory.pmfRenyiEntropyReal_zero_le_logb_mul_top`) and a
   concrete heterogeneous biased Bernoulli witness on `ZMod 6 × ℤ`
   (`ProbabilityTheory.exists_heterogeneous_bernoulli_zmod_prod_int_witness`).

## Main declarations

- `List.IsAddDissociated`, `List.Perm.isAddDissociated_iff`, `Multiset.IsAddDissociated`,
  `Multiset.isAddDissociated_ofList_iff`, `Multiset.isAddDissociated_iff_nodup_powerset_sum`,
  `Multiset.isAddDissociated_iff_nodup_and_addDissociated`.
- `Multiset.IsMaximalAddDissociated`, `Multiset.exists_isMaximalAddDissociated`,
  `Multiset.IsMaximalAddDissociated.exists_coeff_sum_eq`,
  `Multiset.IsMaximalAddDissociated.exists_finset_coeff_sum_eq`,
  `Multiset.IsMaximalAddDissociated.exists_real_coeff_sum_eq`.
- `ProbabilityTheory.IsBernoulliRV`, `ProbabilityTheory.hasSum_measure_fiber_zsmul_bernoulli`,
  `ProbabilityTheory.renyiEntropyRVReal_zero_le_card_mul_log_of_isMaximalAddDissociated`,
  `ProbabilityTheory.card_mul_neg_log_le_renyiEntropyRVReal_top_of_isAddDissociated`,
  `ProbabilityTheory.renyiEntropyRVReal_zero_le_mul_top_abelian`.
- `ProbabilityTheory.pmfRenyiEntropyReal_zero_le_logb_mul_top`,
  `ProbabilityTheory.exists_heterogeneous_bernoulli_zmod_prod_int_witness`.

## Source correspondence

In `main.tex`:
- `\label{def:dissociativity}`: `List.IsAddDissociated`, `List.Perm.isAddDissociated_iff`,
  `Multiset.IsAddDissociated`, `Multiset.isAddDissociated_coe`,
  `Multiset.isAddDissociated_ofList_iff`, `Multiset.isAddDissociated_iff_nodup_powerset_sum`,
  `Multiset.isAddDissociated_iff_nodup_and_addDissociated`, `Multiset.IsMaximalAddDissociated`,
  `Multiset.exists_isMaximalAddDissociated`, `Multiset.isAddDissociated_pair_int`,
  `Multiset.not_isAddDissociated_dup_int`, `Multiset.not_isAddDissociated_triple_int`.
- `\label{lem:dissociated rep}`: `Multiset.IsMaximalAddDissociated.exists_coeff_sum_eq`,
  `Multiset.IsMaximalAddDissociated.exists_finset_coeff_sum_eq`,
  `Multiset.IsMaximalAddDissociated.exists_real_coeff_sum_eq`.
- `\label{eq:h_0 upper}`:
  `ProbabilityTheory.renyiEntropyRVReal_zero_le_card_mul_log_of_isMaximalAddDissociated`.
- `\label{thm:zero-order-abelian}`, `\label{eq:extension}`: `ProbabilityTheory.IsBernoulliRV`,
  `ProbabilityTheory.hasSum_measure_fiber_zsmul_bernoulli`,
  `ProbabilityTheory.card_mul_neg_log_le_renyiEntropyRVReal_top_of_isAddDissociated`,
  `ProbabilityTheory.renyiEntropyRVReal_zero_le_mul_top_abelian`,
  `ProbabilityTheory.exists_heterogeneous_bernoulli_zmod_prod_int_witness`.
- `\label{thm:zero-order-b}`, `\label{eq:zero-order-a}`:
  `ProbabilityTheory.pmfRenyiEntropyReal_zero_le_logb_mul_top`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Finset
open MeasureTheory Set

namespace Papers.arxiv_2609_01529

namespace List
open _root_.List
section DissociatedList
variable {G : Type*} [AddCommGroup G]

/-- A list `L : List G` in an additive commutative group is additively dissociated if the only
`{-1, 0, 1}`-valued linear combination of its indexed entries summing to `0` is identically zero. -/
def IsAddDissociated (L : List G) : Prop :=
  ∀ ε : Fin L.length → ℤ, (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) →
    (∑ i : Fin L.length, ε i • L[i]) = 0 → ∀ i, ε i = 0

lemma isAddDissociated_def (L : List G) : IsAddDissociated L =
    ∀ ε : Fin L.length → ℤ, (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) →
      (∑ i : Fin L.length, ε i • L[i]) = 0 → ∀ i, ε i = 0 := rfl

@[simp] theorem isAddDissociated_iff {L : List G} : IsAddDissociated L ↔
    ∀ ε : Fin L.length → ℤ, (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) →
      (∑ i : Fin L.length, ε i • L[i]) = 0 → ∀ i, ε i = 0 := Iff.rfl

/-- The empty list is additively dissociated. -/
theorem isAddDissociated_nil : IsAddDissociated ([] : List G) := fun _ _ _ i ↦ Fin.elim0 i

private lemma Perm.exists_finEquiv {α : Type*} {L₁ L₂ : List α} (hp : L₁.Perm L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i, L₂[e i] = L₁[i] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨{
      toFun := Fin.cases 0 (fun i ↦ (e i).succ)
      invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
      left_inv := fun i ↦ Fin.cases rfl (fun k ↦ by simp) i
      right_inv := fun j ↦ Fin.cases rfl (fun k ↦ by simp) j },
      fun i ↦ Fin.cases rfl (fun k ↦ by simpa using he k) i⟩
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun i ↦ Fin.cases (by simp) (fun j ↦ Fin.cases
      (by simp [Fin.succ_zero_eq_one]) (fun k ↦ ?_) j) i⟩
    have h0 : (k.succ.succ : Fin (l.length + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (k.succ.succ : Fin (l.length + 2)) ≠ 1 := by
      rw [← Fin.succ_zero_eq_one, ne_eq, Fin.succ_inj]; exact Fin.succ_ne_zero _
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁; obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

private lemma Perm.isAddDissociated_imp {L₁ L₂ : List G} (hp : L₁.Perm L₂)
    (h₁ : IsAddDissociated L₁) : IsAddDissociated L₂ := by
  obtain ⟨e, he⟩ := Papers.arxiv_2609_01529.List.Perm.exists_finEquiv hp
  intro ε hε hsum j
  have hsum' : (∑ i : Fin L₁.length, ε (e i) • L₁[i]) = 0 := by
    have hcomp : (∑ i : Fin L₁.length, ε (e i) • L₁[i]) =
        ∑ i : Fin L₁.length, ε (e i) • L₂[e i] :=
      Finset.sum_congr rfl fun i _ ↦ by rw [he i]
    rw [hcomp, e.sum_comp (fun k ↦ ε k • L₂[k]), hsum]
  simpa using h₁ (fun i ↦ ε (e i)) (fun i ↦ hε (e i)) hsum' (e.symm j)

/-- Additive dissociativity of a list is invariant under list permutations. -/
theorem Perm.isAddDissociated_iff {L₁ L₂ : List G} (hp : L₁.Perm L₂) :
    IsAddDissociated L₁ ↔ IsAddDissociated L₂ :=
  ⟨Papers.arxiv_2609_01529.List.Perm.isAddDissociated_imp hp,
    Papers.arxiv_2609_01529.List.Perm.isAddDissociated_imp hp.symm⟩

private lemma isAddDissociated_iff_nodup_and_addDissociated [DecidableEq G] {L : List G} :
    IsAddDissociated L ↔ L.Nodup ∧ AddDissociated (L.toFinset : Set G) := by
  have himg : (Finset.univ.image fun i : Fin L.length ↦ L[i]) = L.toFinset := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_iff_getElem, Fin.exists_iff]; rfl
  constructor
  · intro hL
    have hinj : Function.Injective (fun i : Fin L.length ↦ L[i]) := by
      intro i j hij; by_contra hne
      let ε : Fin L.length → ℤ := fun k ↦ (if k = i then 1 else 0) - if k = j then 1 else 0
      have hε : ∀ k, ε k = -1 ∨ ε k = 0 ∨ ε k = 1 := fun k ↦ by
        dsimp only [ε]; split_ifs <;> norm_num
      have hterm : ∀ k : Fin L.length,
          ε k • L[k] = (if k = i then L[k] else 0) - if k = j then L[k] else 0 := fun k ↦ by
        dsimp only [ε]; split_ifs <;> simp
      have hsum : (∑ k : Fin L.length, ε k • L[k]) = 0 := by
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq']; simp [hij]
      have hi0 := hL ε hε hsum i; dsimp only [ε] at hi0; split_ifs at hi0 <;> omega
    refine ⟨nodup_iff_injective_get.mpr fun i j h ↦ hinj h,
      addDissociated_iff_forall_coeff.mpr fun μ hμ hsum x hx ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    have hsum' : (∑ j : Fin L.length, μ L[j] • L[j]) = 0 := by
      rw [← Finset.sum_image (f := fun y ↦ μ y • y) fun a _ b _ hab ↦ hinj hab, himg, hsum]
    exact hL (fun j ↦ μ L[j]) (fun j ↦ hμ L[j] (List.mem_toFinset.mpr (List.getElem_mem _)))
      hsum' ⟨k, hk⟩
  · rintro ⟨hnodup, hdiss⟩ ε hε hsum i
    have hinj : Function.Injective (fun j : Fin L.length ↦ L[j]) := fun a b hab ↦
      nodup_iff_injective_get.mp hnodup hab
    classical
    let μ : G → ℤ := fun x ↦ if h : ∃ j : Fin L.length, L[j] = x then ε h.choose else 0
    have hμ_eval : ∀ j : Fin L.length, μ L[j] = ε j := fun j ↦ by
      dsimp only [μ]; split_ifs with hex
      · exact congrArg ε (hinj hex.choose_spec)
      · exact absurd ⟨j, rfl⟩ hex
    have hμ_vals : ∀ x ∈ L.toFinset, μ x = -1 ∨ μ x = 0 ∨ μ x = 1 := fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      rw [show L[k] = L[(⟨k, hk⟩ : Fin L.length)] from rfl, hμ_eval]; exact hε ⟨k, hk⟩
    have hμ_sum : ∑ x ∈ L.toFinset, μ x • x = 0 := by
      rw [← himg, Finset.sum_image fun a _ b _ hab ↦ hinj hab]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
      change μ L[j] • L[j] = ε j • L[j]; rw [hμ_eval]
    have hzero := addDissociated_iff_forall_coeff.mp hdiss μ hμ_vals hμ_sum L[i]
      (List.mem_toFinset.mpr (List.getElem_mem _))
    rwa [hμ_eval] at hzero

end DissociatedList
end List

namespace Multiset
open _root_.Multiset
section DissociatedMultiset
variable {G : Type*} [AddCommGroup G]

/-- A finite multiset `Λ : Multiset G` in an additive commutative group is additively dissociated
if any list representative `L` of `Λ` has only the trivial `{-1, 0, 1}` linear relation summing to
`0`. -/
def IsAddDissociated (Λ : Multiset G) : Prop :=
  Quot.liftOn Λ List.IsAddDissociated
    fun _ _ hp ↦ propext (Papers.arxiv_2609_01529.List.Perm.isAddDissociated_iff hp)

lemma isAddDissociated_def (Λ : Multiset G) : IsAddDissociated Λ =
    Quot.liftOn Λ List.IsAddDissociated
      fun _ _ hp ↦ propext (Papers.arxiv_2609_01529.List.Perm.isAddDissociated_iff hp) := rfl

/-- Coercing a list `L` to a multiset preserves `IsAddDissociated`. -/
@[simp] theorem isAddDissociated_coe {L : List G} :
    IsAddDissociated (L : Multiset G) ↔ List.IsAddDissociated L := Iff.rfl

/-- Explicit `{-1, 0, 1}` linear-combination characterization of `Multiset.IsAddDissociated` on any
list enumeration `L : List G`. -/
theorem isAddDissociated_ofList_iff {L : List G} :
    IsAddDissociated (L : Multiset G) ↔
      ∀ ε : Fin L.length → ℤ, (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) →
        (∑ i : Fin L.length, ε i • L[i]) = 0 → ∀ i, ε i = 0 := Iff.rfl

@[simp] theorem isAddDissociated_zero : IsAddDissociated (0 : Multiset G) :=
  List.isAddDissociated_nil

/-- A multiset `Λ` is additively dissociated if and only if it has no duplicate elements and its
underlying support finset is `AddDissociated`. -/
theorem isAddDissociated_iff_nodup_and_addDissociated [DecidableEq G] {Λ : Multiset G} :
    IsAddDissociated Λ ↔ Λ.Nodup ∧ AddDissociated (Λ.toFinset : Set G) :=
  Quotient.inductionOn Λ fun L ↦ by
    have hfin : (L : Multiset G).toFinset = L.toFinset := by ext; simp
    rw [quot_mk_to_coe, isAddDissociated_coe, coe_nodup, hfin]
    exact List.isAddDissociated_iff_nodup_and_addDissociated

/-- A multiset `Λ` in an additive commutative group is additively dissociated if and only if all
`2 ^ Λ.card` of its submultisets have pairwise distinct sums. -/
theorem isAddDissociated_iff_nodup_powerset_sum {Λ : Multiset G} :
    IsAddDissociated Λ ↔ (Λ.powerset.map Multiset.sum).Nodup := by
  classical
  exact isAddDissociated_iff_nodup_and_addDissociated.trans nodup_powerset_map_sum_iff.symm

/-- Every additively dissociated multiset has no duplicate elements. -/
theorem IsAddDissociated.nodup {Λ : Multiset G} (h : IsAddDissociated Λ) : Λ.Nodup :=
  nodup_of_addDissociated (isAddDissociated_iff_nodup_powerset_sum.mp h)

/-- Any submultiset of an additively dissociated multiset is additively dissociated. -/
theorem IsAddDissociated.mono {Λ₁ Λ₂ : Multiset G} (hle : Λ₁ ≤ Λ₂)
    (h₂ : IsAddDissociated Λ₂) : IsAddDissociated Λ₁ := by
  classical
  obtain ⟨hnodup, hdiss⟩ := isAddDissociated_iff_nodup_and_addDissociated.mp h₂
  exact isAddDissociated_iff_nodup_and_addDissociated.mpr ⟨nodup_of_le hle hnodup,
    hdiss.subset (Finset.coe_subset.mpr (toFinset_subset.mpr (subset_of_le hle)))⟩

/-- Positive benchmark check: `([1, 2] : Multiset ℤ)` is additively dissociated. -/
theorem isAddDissociated_pair_int : IsAddDissociated ([(1 : ℤ), 2] : Multiset ℤ) := by
  rw [isAddDissociated_iff_nodup_powerset_sum]; decide

/-- Negative benchmark check: duplicate elements prevent `([1, 1] : Multiset ℤ)` from being
additively dissociated. -/
theorem not_isAddDissociated_dup_int : ¬ IsAddDissociated ([(1 : ℤ), 1] : Multiset ℤ) := by
  rw [isAddDissociated_iff_nodup_powerset_sum]; decide

/-- Negative benchmark check: `([1, 2, 3] : Multiset ℤ)` is not additively dissociated because
`1 + 2 - 3 = 0`. -/
theorem not_isAddDissociated_triple_int : ¬ IsAddDissociated ([(1 : ℤ), 2, 3] : Multiset ℤ) := by
  rw [isAddDissociated_iff_nodup_powerset_sum]; decide

/-- A submultiset `Λ' ≤ Λ` is a maximal additively dissociated submultiset of `Λ` if `Λ'` is
additively dissociated and adjoining any remaining element `x ∈ Λ - Λ'` destroys dissociativity. -/
def IsMaximalAddDissociated (Λ' Λ : Multiset G) : Prop :=
  let _ : DecidableEq G := Classical.decEq G
  Λ' ≤ Λ ∧ IsAddDissociated Λ' ∧ ∀ x ∈ Λ - Λ', ¬ IsAddDissociated (x ::ₘ Λ')

lemma isMaximalAddDissociated_def [DecidableEq G] (Λ' Λ : Multiset G) :
    IsMaximalAddDissociated Λ' Λ =
      (Λ' ≤ Λ ∧ IsAddDissociated Λ' ∧ ∀ x ∈ Λ - Λ', ¬ IsAddDissociated (x ::ₘ Λ')) := by
  obtain rfl : ‹DecidableEq G› = Classical.decEq G := Subsingleton.elim _ _; rfl

@[simp, grind =]
theorem isMaximalAddDissociated_iff [DecidableEq G] {Λ' Λ : Multiset G} :
    IsMaximalAddDissociated Λ' Λ ↔
      Λ' ≤ Λ ∧ IsAddDissociated Λ' ∧ ∀ x ∈ Λ - Λ', ¬ IsAddDissociated (x ::ₘ Λ') := by
  rw [isMaximalAddDissociated_def]

/-- Every finite multiset `Λ` in an additive commutative group admits a maximal additively
dissociated submultiset `Λ' ≤ Λ`. -/
theorem exists_isMaximalAddDissociated (Λ : Multiset G) :
    ∃ Λ' : Multiset G, IsMaximalAddDissociated Λ' Λ := by
  classical
  obtain ⟨D, hDS, hD, hcard⟩ := Λ.toFinset.exists_addDissociated_card_eq_addDim
  have hval_toFinset : D.val.toFinset = D := by ext x; simp
  refine ⟨D.val, isMaximalAddDissociated_iff.mpr
    ⟨(le_iff_subset D.nodup).mpr fun x hx ↦ mem_toFinset.mp (hDS (Finset.mem_val.mp hx)),
      isAddDissociated_iff_nodup_and_addDissociated.mpr ⟨D.nodup, by rwa [hval_toFinset]⟩, ?_⟩⟩
  intro x hx hcons
  have hxΛ : x ∈ Λ.toFinset := mem_toFinset.mpr (subset_of_le (Multiset.sub_le_self Λ D.val) hx)
  obtain ⟨hnodup_cons, hdiss_cons⟩ := isAddDissociated_iff_nodup_and_addDissociated.mp hcons
  have hxD : x ∉ D := fun hxD ↦ (nodup_cons.mp hnodup_cons).1 (Finset.mem_val.mpr hxD)
  rw [toFinset_cons, hval_toFinset] at hdiss_cons
  have hle := Finset.card_le_addDim_of_addDissociated
    (Finset.insert_subset_iff.mpr ⟨hxΛ, hDS⟩) hdiss_cons
  rw [Finset.card_insert_of_notMem hxD, hcard] at hle; omega

/-- Every element `x ∈ Λ` is a `{-1, 0, 1}`-valued linear combination of any enumeration `L'` of a
maximal additively dissociated submultiset `Λ'` of `Λ`. -/
theorem IsMaximalAddDissociated.exists_coeff_sum_eq {Λ' Λ : Multiset G}
    (hmax : IsMaximalAddDissociated Λ' Λ) {L' : List G} (hL' : (L' : Multiset G) = Λ')
    {x : G} (hx : x ∈ Λ) :
    ∃ ε : Fin L'.length → ℤ,
      (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) ∧ x = ∑ i : Fin L'.length, ε i • L'[i] := by
  classical
  obtain ⟨_, hΛ'_diss, hmax_not⟩ := isMaximalAddDissociated_iff.mp hmax
  by_cases hx' : x ∈ Λ'
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (show x ∈ L' by rwa [← mem_coe, hL'])
    let i₀ : Fin L'.length := ⟨k, hk⟩
    exact ⟨fun i ↦ if i = i₀ then 1 else 0, fun i ↦ by by_cases hi : i = i₀ <;> simp [hi],
      by simp [i₀]⟩
  · have hxdiff : x ∈ Λ - Λ' := by
      rw [← count_pos, count_sub, count_eq_zero.mpr hx', Nat.sub_zero]; exact count_pos.mpr hx
    have hnot_cons : ¬ List.IsAddDissociated (x :: L') := by
      have hcoe : ((x :: L' : List G) : Multiset G) = x ::ₘ Λ' := by rw [← hL']; rfl
      exact fun h ↦ hmax_not x hxdiff (hcoe ▸ isAddDissociated_coe.mpr h)
    have hL'_diss : List.IsAddDissociated L' := isAddDissociated_coe.mp (hL' ▸ hΛ'_diss)
    rw [List.isAddDissociated_iff] at hnot_cons; push Not at hnot_cons
    obtain ⟨δ, hδ_vals, hδ_sum, k₀, hk₀⟩ := hnot_cons
    have hsplit : δ 0 • x + ∑ i : Fin L'.length, δ i.succ • L'[i] = 0 := by
      simpa [Fin.sum_univ_succ] using hδ_sum
    have hδ0_ne : δ 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, zero_add] at hsplit
      exact hk₀ (Fin.cases h0 (hL'_diss (fun i ↦ δ i.succ) (fun i ↦ hδ_vals i.succ) hsplit) k₀)
    rcases hδ_vals 0 with hneg | hzero | hpos
    · refine ⟨fun i ↦ δ i.succ, fun i ↦ hδ_vals i.succ, ?_⟩
      rwa [hneg, neg_one_zsmul, neg_add_eq_zero] at hsplit
    · exact absurd hzero hδ0_ne
    · refine ⟨fun i ↦ -δ i.succ, fun i ↦ by rcases hδ_vals i.succ with h | h | h <;> simp [h], ?_⟩
      rw [hpos, one_zsmul, add_eq_zero_iff_eq_neg] at hsplit
      rw [hsplit, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (neg_zsmul L'[i] (δ i.succ)).symm

/-- Finset-indexed `{-1, 0, 1}` representation over a maximal additively dissociated submultiset
`Λ'` of `Λ`. -/
theorem IsMaximalAddDissociated.exists_finset_coeff_sum_eq [DecidableEq G] {Λ' Λ : Multiset G}
    (hmax : IsMaximalAddDissociated Λ' Λ) {x : G} (hx : x ∈ Λ) :
    ∃ ε : G → ℤ,
      (∀ y, ε y = -1 ∨ ε y = 0 ∨ ε y = 1) ∧ x = ∑ y ∈ Λ'.toFinset, ε y • y := by
  obtain ⟨L', hL'⟩ := Quot.exists_rep Λ'
  have hL' : (L' : Multiset G) = Λ' := hL'
  obtain ⟨ε₀, hε₀_vals, hx_eq⟩ := hmax.exists_coeff_sum_eq hL' hx
  have hnodup : L'.Nodup := coe_nodup.mp (hL' ▸ (isMaximalAddDissociated_iff.mp hmax).2.1.nodup)
  have hinj : Function.Injective (fun i : Fin L'.length ↦ L'[i]) := fun a b hab ↦
    List.nodup_iff_injective_get.mp hnodup hab
  have himg : (Finset.univ.image fun i : Fin L'.length ↦ L'[i]) = Λ'.toFinset := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, ← hL',
      _root_.Multiset.mem_toFinset, _root_.Multiset.mem_coe, List.mem_iff_getElem,
      Fin.exists_iff]; rfl
  let ε : G → ℤ := fun y ↦ if h : ∃ i : Fin L'.length, L'[i] = y then ε₀ h.choose else 0
  have hε_eval : ∀ i : Fin L'.length, ε L'[i] = ε₀ i := fun i ↦ by
    dsimp only [ε]; split_ifs with hex
    · exact congrArg ε₀ (hinj hex.choose_spec)
    · exact absurd ⟨i, rfl⟩ hex
  refine ⟨ε, fun y ↦ ?_, ?_⟩
  · dsimp only [ε]; split_ifs with hy
    · exact hε₀_vals hy.choose
    · exact Or.inr (Or.inl rfl)
  · rw [← himg, Finset.sum_image fun a _ b _ hab ↦ hinj hab]
    refine hx_eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    change ε₀ i • L'[i] = ε L'[i] • L'[i]; rw [hε_eval]

/-- Real-valued specialization of maximal dissociated representation: every `x ∈ Λ` in `ℝ` is a
`{-1, 0, 1}` linear combination `∑ i, (ε i : ℝ) * L'[i]`. -/
theorem IsMaximalAddDissociated.exists_real_coeff_sum_eq {Λ' Λ : Multiset ℝ}
    (hmax : IsMaximalAddDissociated Λ' Λ) {L' : List ℝ} (hL' : (L' : Multiset ℝ) = Λ')
    {x : ℝ} (hx : x ∈ Λ) :
    ∃ ε : Fin L'.length → ℤ,
      (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) ∧ x = ∑ i : Fin L'.length, (ε i : ℝ) * L'[i] := by
  obtain ⟨ε, hε, hx_eq⟩ := hmax.exists_coeff_sum_eq hL' hx
  exact ⟨ε, hε, by simpa only [zsmul_eq_mul] using hx_eq⟩

end DissociatedMultiset
end Multiset

namespace ProbabilityTheory
open _root_.ProbabilityTheory
section AbelianBernoulliZeroOrder

/-- An integer-valued random variable `X : Ω → ℤ` is a Bernoulli random variable under `ℙ` if `X`
is measurable and takes values in `{0, 1}` with probability `1`. -/
def IsBernoulliRV {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℤ) («ℙ» : Measure Ω) : Prop :=
  Measurable X ∧ «ℙ» {ω | X ω = 0 ∨ X ω = 1} = 1

lemma isBernoulliRV_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℤ) («ℙ» : Measure Ω) :
    IsBernoulliRV X «ℙ» = (Measurable X ∧ «ℙ» {ω | X ω = 0 ∨ X ω = 1} = 1) := rfl

@[simp, grind =]
theorem isBernoulliRV_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℤ} {«ℙ» : Measure Ω} :
    IsBernoulliRV X «ℙ» ↔ Measurable X ∧ «ℙ» {ω | X ω = 0 ∨ X ω = 1} = 1 := Iff.rfl

private lemma measurableSet_fiber_zsmul {G : Type*} [AddCommGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℤ}
    (hmeas : ∀ i, Measurable (X i)) (g : Fin n → G) (y : G) :
    MeasurableSet {ω : Ω | (∑ i : Fin n, X i ω • g i) = y} :=
  show MeasurableSet ((fun ω (i : Fin n) ↦ X i ω) ⁻¹' {z : Fin n → ℤ | (∑ i, z i • g i) = y}) from
    (measurable_pi_iff.mpr hmeas) .of_discrete

private lemma measure_all_zero_or_one_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℤ} (hBern : ∀ i, IsBernoulliRV (X i) P) :
    MeasurableSet {ω : Ω | ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1} ∧
      P {ω : Ω | ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1} = 1 ∧
      P ({ω : Ω | ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1}ᶜ) = 0 := by
  have hm_i : ∀ i : Fin n, MeasurableSet {ω : Ω | X i ω = 0 ∨ X i ω = 1} := fun i ↦
    ((hBern i).1 (MeasurableSet.singleton 0)).union ((hBern i).1 (MeasurableSet.singleton 1))
  have hmE : MeasurableSet {ω : Ω | ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1} :=
    (show {ω : Ω | ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1} = ⋂ i, {ω | X i ω = 0 ∨ X i ω = 1} by
      ext ω; simp) ▸ MeasurableSet.iInter hm_i
  have hcompl_i : ∀ i : Fin n, P ({ω : Ω | X i ω = 0 ∨ X i ω = 1}ᶜ) = 0 := fun i ↦ by
    rw [measure_compl (hm_i i) (measure_ne_top P _), measure_univ, (hBern i).2, tsub_self]
  have hnull : P ({ω : Ω | ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1}ᶜ) = 0 :=
    (show ({ω : Ω | ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1}ᶜ) =
      ⋃ i : Fin n, {ω : Ω | X i ω = 0 ∨ X i ω = 1}ᶜ by ext ω; simp) ▸ measure_iUnion_null hcompl_i
  exact ⟨hmE, (prob_compl_eq_zero_iff hmE).mp hnull, hnull⟩

private lemma hasSum_and_finite_support_fiber_zsmul_bernoulli {G : Type*} [AddCommGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℤ} (hBern : ∀ i, IsBernoulliRV (X i) P) (g : Fin n → G) :
    ∃ hsum : HasSum (fun y : G ↦ P {ω | (∑ i, X i ω • g i) = y}) 1,
      (show PMF G from ⟨fun y ↦ P {ω | (∑ i, X i ω • g i) = y}, hsum⟩).support.Finite := by
  classical
  let R : Finset G := Finset.univ.image (boolCubeSubsetSum g)
  have hsub : {ω : Ω | ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1} ⊆
      {ω : Ω | (∑ i, X i ω • g i) ∈ R} := fun ω hω ↦
    Finset.mem_image.mpr ⟨fun i ↦ decide (X i ω = 1), Finset.mem_univ _, by
      rw [boolCubeSubsetSum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rcases hω i with h | h <;> simp [h]⟩
  have hR : P {ω : Ω | (∑ i, X i ω • g i) ∈ R} = 1 :=
    le_antisymm prob_le_one ((measure_all_zero_or_one_eq_one hBern).2.1 ▸ measure_mono hsub)
  obtain ⟨hsum, hsupp⟩ := InformationTheory.hasSum_measure_fiber_of_ae_mem_finset
    (measurableSet_fiber_zsmul (fun i ↦ (hBern i).1) g) hR
  exact ⟨hsum, R.finite_toSet.subset hsupp⟩

/-- For any family of `{0, 1}`-valued Bernoulli random variables `X` and any weights
`g : Fin n → G` in an additive commutative group `G` (without measurable or decidable structure on
`G`), the fiber measures `y ↦ ℙ {ω | ∑ i, X i ω • g i = y}` sum to `1`. -/
theorem hasSum_measure_fiber_zsmul_bernoulli {G : Type*} [AddCommGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {«ℙ» : Measure Ω} [IsProbabilityMeasure «ℙ»]
    {n : ℕ} {X : Fin n → Ω → ℤ} (hBern : ∀ i, IsBernoulliRV (X i) «ℙ») (g : Fin n → G) :
    HasSum (fun y : G ↦ «ℙ» {ω | (∑ i, X i ω • g i) = y}) 1 :=
  (hasSum_and_finite_support_fiber_zsmul_bernoulli hBern g).1

private lemma exists_finset_subset_map_eq_of_le_map {ι α : Type*} (s : Finset ι) (f : ι → α) :
    ∀ {t : Multiset α}, t ≤ s.val.map f → ∃ J ⊆ s, J.val.map f = t := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro t ht; rw [Finset.empty_val, Multiset.map_zero, Multiset.le_zero] at ht
    exact ⟨∅, Finset.Subset.refl ∅, by simp [ht]⟩
  | @insert a s ha ih =>
    intro t ht; rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at ht
    by_cases hts : t ≤ s.val.map f
    · obtain ⟨J, hJs, hJmap⟩ := ih hts
      exact ⟨J, hJs.trans (Finset.subset_insert a s), hJmap⟩
    · have hmem : f a ∈ t := by
        by_contra hnot; refine hts (Multiset.le_iff_count.mpr fun y ↦ ?_)
        by_cases hya : y = f a
        · subst hya; simp [Multiset.count_eq_zero.mpr hnot]
        · simpa [Multiset.count_cons_of_ne hya] using Multiset.le_iff_count.mp ht y
      have herase : t.erase (f a) ≤ s.val.map f :=
        (Multiset.cons_le_cons_iff (f a)).mp (by rwa [Multiset.cons_erase hmem])
      obtain ⟨J₀, hJ₀s, hJ₀map⟩ := ih herase
      refine ⟨insert a J₀, Finset.insert_subset_insert a hJ₀s, ?_⟩
      rw [Finset.insert_val_of_notMem (fun h ↦ ha (hJ₀s h)), Multiset.map_cons, hJ₀map,
        Multiset.cons_erase hmem]

private lemma signed_zero_one_sum_mem_Icc {ι : Type*} (M : Finset ι)
    (ε : ι → ℤ) (hε : ∀ i ∈ M, ε i = -1 ∨ ε i = 0 ∨ ε i = 1)
    {x : ι → ℤ} (hx : ∀ i ∈ M, x i = 0 ∨ x i = 1) :
    ∑ i ∈ M, ε i * x i ∈
      Finset.Icc (-((M.filter (fun i ↦ ε i = -1)).card : ℤ))
        ((M.filter (fun i ↦ ε i = 1)).card : ℤ) := by
  classical
  let P := M.filter fun i ↦ ε i = 1; let N := M.filter fun i ↦ ε i = -1
  have hlo : -((N.card : ℤ)) ≤ ∑ i ∈ M, ε i * x i := by
    have hterm : ∀ i ∈ M, (if i ∈ N then (-1 : ℤ) else 0) ≤ ε i * x i := fun i hi ↦ by
      rcases hε i hi with h1 | h1 | h1 <;> rcases hx i hi with h2 | h2 <;> simp [N, hi, h1, h2]
    refine (?_ : -((N.card : ℤ)) = ∑ i ∈ M, if i ∈ N then (-1 : ℤ) else 0).trans_le
      (Finset.sum_le_sum hterm)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const]; simp [N]
  have hhi : ∑ i ∈ M, ε i * x i ≤ (P.card : ℤ) := by
    have hterm : ∀ i ∈ M, ε i * x i ≤ if i ∈ P then (1 : ℤ) else 0 := fun i hi ↦ by
      rcases hε i hi with h1 | h1 | h1 <;> rcases hx i hi with h2 | h2 <;> simp [P, hi, h1, h2]
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const]; simp [P]
  exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩

private lemma card_Icc_signed_filter_le {ι : Type*} (M : Finset ι) (ε : ι → ℤ) :
    (Finset.Icc (-((M.filter (fun i ↦ ε i = -1)).card : ℤ))
      ((M.filter (fun i ↦ ε i = 1)).card : ℤ)).card ≤ M.card + 1 := by
  classical
  let P := M.filter fun i ↦ ε i = 1; let N := M.filter fun i ↦ ε i = -1
  have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun i hiP hiN ↦ by
    have h1 := (Finset.mem_filter.mp hiP).2; have h2 := (Finset.mem_filter.mp hiN).2; omega
  have hunion : (P ∪ N).card ≤ M.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  change (Finset.Icc (-(N.card : ℤ)) (P.card : ℤ)).card ≤ M.card + 1
  rw [Int.card_Icc]; omega

/-- Zeroth-order Rényi entropy upper bound $H_0(S_g) \le |J| \log(m + 1)$ for a weighted sum
$S_g = \sum_i X_i g_i$ of `{0, 1}`-valued Bernoulli random variables whenever `(g_j)_{j ∈ J}` is a
maximal additively dissociated submultiset of the nonzero weights `(g_i)_{i ∈ M}` ($m = |M|$). -/
theorem renyiEntropyRVReal_zero_le_card_mul_log_of_isMaximalAddDissociated
    {G : Type*} [AddCommGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {«ℙ» : Measure Ω} [IsProbabilityMeasure «ℙ»]
    {n : ℕ} {X : Fin n → Ω → ℤ} (hBern : ∀ i, IsBernoulliRV (X i) «ℙ»)
    {g : Fin n → G} {M J : Finset (Fin n)} (hM : ∀ i, i ∈ M ↔ g i ≠ 0)
    (hmax : Multiset.IsMaximalAddDissociated (J.val.map g) (M.val.map g)) :
    InformationTheory.renyiEntropyRVReal 0 (fun ω ↦ ∑ i, X i ω • g i) «ℙ» ≤
      (J.card : ℝ) * Real.log (M.card + 1) := by
  classical
  let L' : List G := J.toList.map g
  have hL'_eq : (L' : Multiset G) = J.val.map g := by
    rw [show (L' : Multiset G) = (J.toList : Multiset (Fin n)).map g from rfl, Finset.coe_toList]
  have hL'_len : L'.length = J.card := by simp [L']
  have hrep : ∀ i : Fin n, ∃ ε : Fin L'.length → ℤ,
      (∀ r, ε r = -1 ∨ ε r = 0 ∨ ε r = 1) ∧
        (i ∈ M → g i = ∑ r : Fin L'.length, ε r • L'[r]) := fun i ↦ by
    by_cases hi : i ∈ M
    · obtain ⟨ε, hε, hsum⟩ := hmax.exists_coeff_sum_eq hL'_eq
        (Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr hi, rfl⟩)
      exact ⟨ε, hε, fun _ ↦ hsum⟩
    · exact ⟨0, fun _ ↦ Or.inr (Or.inl rfl), fun h ↦ absurd h hi⟩
  let ε : Fin n → Fin L'.length → ℤ := fun i ↦ (hrep i).choose
  let I : Fin L'.length → Finset ℤ := fun r ↦
    Finset.Icc (-((M.filter (fun i ↦ ε i r = -1)).card : ℤ))
      ((M.filter (fun i ↦ ε i r = 1)).card : ℤ)
  let box : Finset (Fin L'.length → ℤ) := Fintype.piFinset I
  let S : Finset G := box.image fun c : Fin L'.length → ℤ ↦ ∑ r : Fin L'.length, c r • L'[r]
  have hcardS : S.card ≤ (M.card + 1) ^ J.card :=
    Finset.card_image_le.trans <| (Fintype.card_piFinset I).trans_le <|
      (Finset.prod_le_prod fun _ _ ↦ card_Icc_signed_filter_le M (fun i ↦ ε i _)).trans_eq
        (by simp [hL'_len])
  have hsub : {ω : Ω | ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1} ⊆
      {ω : Ω | (∑ i, X i ω • g i) ∈ S} := fun ω hω ↦ by
    let c : Fin L'.length → ℤ := fun r ↦ ∑ i ∈ M, ε i r * X i ω
    refine Finset.mem_image.mpr ⟨c, Fintype.mem_piFinset.mpr fun r ↦ signed_zero_one_sum_mem_Icc M
      (fun i ↦ ε i r) (fun i _ ↦ (hrep i).choose_spec.1 r) (fun i _ ↦ hω i), ?_⟩
    rw [← Finset.sum_subset (Finset.subset_univ M) fun i _ hiM ↦ by
      simp [not_not.mp (mt (hM i).mpr hiM)]]
    calc
      (∑ r : Fin L'.length, c r • L'[r])
        = ∑ r : Fin L'.length, ∑ i ∈ M, (ε i r * X i ω) • L'[r] :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_smul
      _ = ∑ i ∈ M, ∑ r : Fin L'.length, (X i ω * ε i r) • L'[r] := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm]
      _ = ∑ i ∈ M, X i ω • ∑ r : Fin L'.length, ε i r • L'[r] :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ mul_smul (X i ω) (ε i r) L'[r]
      _ = ∑ i ∈ M, X i ω • g i :=
          Finset.sum_congr rfl fun i hi ↦ by rw [← (hrep i).choose_spec.2 hi]
  have hS_prob : «ℙ» {ω : Ω | (∑ i, X i ω • g i) ∈ S} = 1 :=
    le_antisymm prob_le_one ((measure_all_zero_or_one_eq_one hBern).2.1 ▸ measure_mono hsub)
  obtain ⟨hsum, hsupp_sub⟩ := InformationTheory.hasSum_measure_fiber_of_ae_mem_finset
    (measurableSet_fiber_zsmul (fun i ↦ (hBern i).1) g) hS_prob
  let q : PMF G := ⟨fun y ↦ «ℙ» {ω | (∑ i, X i ω • g i) = y}, hsum⟩
  have hq_fin : q.support.Finite := S.finite_toSet.subset hsupp_sub
  have hncard_le : q.support.ncard ≤ (M.card + 1) ^ J.card :=
    (Set.ncard_le_ncard hsupp_sub S.finite_toSet).trans ((Set.ncard_coe_finset S).trans_le hcardS)
  have hncard_pos : 0 < (q.support.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos hq_fin).mpr q.support_nonempty)
  rw [InformationTheory.renyiEntropyRVReal_of_hasSum 0 hsum,
    InformationTheory.pmfRenyiEntropyReal_zero_of_finite hq_fin]
  exact (Real.log_le_log hncard_pos (Nat.cast_le.mpr hncard_le)).trans_eq
    (by rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow])

private lemma measureReal_fiber_zsmul_eq_sum_boolCube
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℤ}
    (hBern : ∀ i, IsBernoulliRV (X i) P) (hIndep : iIndepFun X P) (g : Fin n → G) (t : G) :
    P.real {ω | (∑ i, X i ω • g i) = t} =
      ∑ b : Fin n → Bool, if boolCubeSubsetSum g b = t then
        ∏ i : Fin n, P.real {ω | X i ω = if b i then 1 else 0} else 0 := by
  let Eall : Set Ω := {ω : Ω | ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1}
  obtain ⟨hmE, _, hE_null⟩ := measure_all_zero_or_one_eq_one hBern
  let cyl : (Fin n → Bool) → Set Ω := fun b ↦ ⋂ i : Fin n, {ω : Ω | X i ω = if b i then 1 else 0}
  have hcyl_meas : ∀ b : Fin n → Bool, MeasurableSet (cyl b) := fun b ↦
    MeasurableSet.iInter fun i ↦
      show MeasurableSet (X i ⁻¹' {if b i then 1 else 0}) from (hBern i).1 .of_discrete
  have hcyl_disj : ∀ b₁ b₂ : Fin n → Bool, b₁ ≠ b₂ → Disjoint (cyl b₁) (cyl b₂) :=
    fun b₁ b₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne <| funext fun i ↦ by
      have heq := (Set.mem_iInter.mp h₁ i).symm.trans (Set.mem_iInter.mp h₂ i)
      cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp_all
  have hcyl_prob : ∀ b : Fin n → Bool,
      P.real (cyl b) = ∏ i : Fin n, P.real {ω | X i ω = if b i then 1 else 0} := fun b ↦ by
    have hind := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hIndep Finset.univ
      (sets := fun i ↦ {if b i then (1 : ℤ) else 0}) (fun _ _ ↦ .of_discrete)
    have hcyl_eq : cyl b = ⋂ i ∈ (Finset.univ : Finset (Fin n)),
        X i ⁻¹' {if b i then (1 : ℤ) else 0} := by ext ω; simp [cyl]
    rw [measureReal_def, hcyl_eq, hind, ENNReal.toReal_prod]; simp only [measureReal_def]; rfl
  let F : Set Ω := {ω : Ω | (∑ i, X i ω • g i) = t}
  have hF_inter : P F = P (F ∩ Eall) := by
    have hdiff : P (F \ Eall) = 0 := measure_mono_null (fun _ h ↦ h.2) hE_null
    rw [← measure_inter_add_sdiff F hmE, hdiff, add_zero]
  let B_t : Finset (Fin n → Bool) := Finset.univ.filter fun b ↦ boolCubeSubsetSum g b = t
  have hFE_eq : F ∩ Eall = ⋃ b ∈ B_t, cyl b := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, B_t, Finset.mem_filter, Finset.mem_univ,
      true_and, F, Eall, Set.mem_ofPred_eq]
    refine ⟨fun ⟨ht_eq, h01⟩ ↦ ⟨fun i ↦ decide (X i ω = 1), ?_,
      Set.mem_iInter.mpr fun i ↦ by rcases h01 i with h | h <;> simp [h]⟩, fun ⟨b, hbt, hωb⟩ ↦ ?_⟩
    · rw [boolCubeSubsetSum_apply, ← ht_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rcases h01 i with h | h <;> simp [h]
    · have hb_eval : ∀ i, X i ω = if b i then 1 else 0 := fun i ↦ Set.mem_iInter.mp hωb i
      refine ⟨?_, fun i ↦ by cases b i <;> simp [hb_eval i]⟩
      rw [← hbt, boolCubeSubsetSum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by cases hb : b i <;> simp [hb_eval i, hb]
  rw [measureReal_def, hF_inter, hFE_eq,
    measure_biUnion_finset (fun b₁ _ b₂ _ hne ↦ hcyl_disj b₁ b₂ hne) (fun b _ ↦ hcyl_meas b),
    ENNReal.toReal_sum fun b _ ↦ measure_ne_top P _]
  simp_rw [← measureReal_def, hcyl_prob]; rw [← Finset.sum_filter]

private lemma point_prob_zsmul_le_pow_of_isAddDissociated
    {G : Type*} [AddCommGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℤ}
    (hBern : ∀ i, IsBernoulliRV (X i) P) (hIndep : iIndepFun X P)
    {p : ℝ} (hp0 : 0 < p) (hphalf : p ≤ 1 / 2)
    (hp_bounds : ∀ i, p ≤ P.real {ω | X i ω = 1} ∧ P.real {ω | X i ω = 1} ≤ 1 - p)
    {g : Fin n → G} {J : Finset (Fin n)}
    (hJ : Multiset.IsAddDissociated (J.val.map g)) (t : G) :
    P.real {ω | (∑ i, X i ω • g i) = t} ≤ (1 - p) ^ J.card := by
  classical
  let q : Fin n → Bool → ℝ := fun i b ↦ P.real {ω : Ω | X i ω = if b then 1 else 0}
  have hq_sum : ∀ i : Fin n, q i true + q i false = 1 := fun i ↦ by
    have hm0 : MeasurableSet {ω : Ω | X i ω = 0} := (hBern i).1 (MeasurableSet.singleton 0)
    have hdisj : Disjoint {ω : Ω | X i ω = 1} {ω : Ω | X i ω = 0} :=
      Set.disjoint_left.mpr fun ω (h1 : X i ω = 1) (h0 : X i ω = 0) ↦ by omega
    have hunion : {ω : Ω | X i ω = 1} ∪ {ω : Ω | X i ω = 0} = {ω : Ω | X i ω = 0 ∨ X i ω = 1} := by
      ext ω; simp [or_comm]
    simp only [q, Bool.false_eq_true, ↓reduceIte]
    rw [← measureReal_union (μ := P) hdisj hm0, hunion, measureReal_def,
      (hBern i).2, ENNReal.toReal_one]
  have hq_le : ∀ (i : Fin n) (b : Bool), q i b ≤ 1 - p := fun i b ↦ by
    cases b
    · have hsum := hq_sum i; have hlo := (hp_bounds i).1
      simp only [q, Bool.false_eq_true, ↓reduceIte] at hsum ⊢; linarith
    · exact (hp_bounds i).2
  let glue : (J → Bool) → ((Jᶜ : Finset (Fin n)) → Bool) → (Fin n → Bool) :=
    fun u v i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else v ⟨i, Finset.mem_compl.mpr hi⟩
  let splitEquiv : ((J → Bool) × ((Jᶜ : Finset (Fin n)) → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun pair ↦ glue pair.1 pair.2
      invFun := fun b ↦ (fun j ↦ b j.1, fun k ↦ b k.1)
      left_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun ⟨i, hi⟩ ↦ by simp [glue, hi])
        (funext fun ⟨i, hi⟩ ↦ by simp [glue, Finset.mem_compl.mp hi])
      right_inv := fun b ↦ funext fun i ↦ by by_cases hi : i ∈ J <;> simp [glue, hi] }
  let sumJ : (J → Bool) → G := boolCubeSubsetSum (fun j : J ↦ g j.1)
  let sumJc : ((Jᶜ : Finset (Fin n)) → Bool) → G :=
    boolCubeSubsetSum (fun k : (Jᶜ : Finset (Fin n)) ↦ g k.1)
  obtain ⟨hnodup_map, hdiss_map⟩ := Multiset.isAddDissociated_iff_nodup_and_addDissociated.mp hJ
  have hinj_gJ : Function.Injective (fun j : J ↦ g j.1) := fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hgi ↦
    Subtype.ext <| (Multiset.nodup_map_iff_inj_on J.nodup).mp hnodup_map
      i₁ (Finset.mem_val.mpr hi₁) i₂ (Finset.mem_val.mpr hi₂) hgi
  have hrange_gJ : Set.range (fun j : J ↦ g j.1) = ((J.val.map g).toFinset : Set G) := by
    ext y; simp
  have hinj_sumJ : Function.Injective sumJ :=
    injective_boolCubeSubsetSum_of_addDissociated hinj_gJ (hrange_gJ.symm ▸ hdiss_map)
  have hinner_le : ∀ v : (Jᶜ : Finset (Fin n)) → Bool,
      (∑ u : J → Bool, if sumJ u + sumJc v = t then ∏ j : J, q j.1 (u j) else 0) ≤
        (1 - p) ^ J.card := fun v ↦ by
    let S_v : Finset (J → Bool) := Finset.univ.filter fun u ↦ sumJ u + sumJc v = t
    have hcard_le_one : S_v.card ≤ 1 := Finset.card_le_one_iff.mpr fun {u₁ u₂} hu₁ hu₂ ↦
      hinj_sumJ (add_right_cancel ((Finset.mem_filter.mp hu₁).2.trans
        (Finset.mem_filter.mp hu₂).2.symm))
    rw [← Finset.sum_filter]
    calc
      (∑ u ∈ S_v, ∏ j : J, q j.1 (u j))
        ≤ ∑ _u ∈ S_v, (1 - p) ^ J.card := Finset.sum_le_sum fun u _ ↦
          (show (∏ j : J, q j.1 (u j)) ≤ ∏ _j : J, (1 - p) by
            gcongr with j; exact hq_le j.1 (u j)).trans_eq (by simp)
      _ = (S_v.card : ℝ) * (1 - p) ^ J.card := by simp
      _ ≤ 1 * (1 - p) ^ J.card :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le_one) (pow_nonneg (by linarith) _)
      _ = (1 - p) ^ J.card := one_mul _
  have houter_sum : (∑ v : (Jᶜ : Finset (Fin n)) → Bool,
      ∏ k : (Jᶜ : Finset (Fin n)), q k.1 (v k)) = 1 := by
    rw [← Fintype.prod_sum (fun (k : (Jᶜ : Finset (Fin n))) (b : Bool) ↦ q k.1 b)]
    exact Finset.prod_eq_one fun k _ ↦ by rw [Fintype.sum_bool, hq_sum k.1]
  rw [measureReal_fiber_zsmul_eq_sum_boolCube hBern hIndep g t]
  change (∑ b : Fin n → Bool, if boolCubeSubsetSum g b = t then ∏ i, q i (b i) else 0) ≤ _
  rw [← splitEquiv.sum_comp, Fintype.sum_prod_type_right]
  have hfactor : ∀ v : (Jᶜ : Finset (Fin n)) → Bool,
      (∑ u : J → Bool, if boolCubeSubsetSum g (splitEquiv (u, v)) = t
        then ∏ i : Fin n, q i (splitEquiv (u, v) i) else 0) =
      (∑ u : J → Bool, if sumJ u + sumJc v = t then ∏ j : J, q j.1 (u j) else 0) *
        ∏ k : (Jᶜ : Finset (Fin n)), q k.1 (v k) := fun v ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hgs : boolCubeSubsetSum g (glue u v) = sumJ u + sumJc v := by
      rw [boolCubeSubsetSum_apply, ← Finset.sum_add_sum_compl J, ← Finset.sum_coe_sort J,
        ← Finset.sum_coe_sort Jᶜ]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [glue, hi])
        (Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [glue, Finset.mem_compl.mp hi])
    have hgp : (∏ i : Fin n, q i (glue u v i)) =
        (∏ j : J, q j.1 (u j)) * ∏ k : (Jᶜ : Finset (Fin n)), q k.1 (v k) := by
      rw [← Finset.prod_mul_prod_compl J, ← Finset.prod_coe_sort J, ← Finset.prod_coe_sort Jᶜ]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [glue, hi])
        (Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [glue, Finset.mem_compl.mp hi])
    change (if boolCubeSubsetSum g (glue u v) = t then ∏ i, q i (glue u v i) else 0) = _
    rw [hgs, hgp]; split_ifs <;> ring
  simp_rw [hfactor]
  exact (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hinner_le v)
    (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)).trans_eq
      (by rw [← Finset.mul_sum, houter_sum, mul_one])

/-- Min-entropy lower bound $H_\infty(S_g) \ge |J| (-\log(1 - p))$ for a weighted sum
$S_g = \sum_i X_i g_i$ of independent `{0, 1}`-valued Bernoulli random variables with edge
marginals in $[p, 1 - p]$ ($0 < p \le 1/2$) whenever `(g_j)_{j ∈ J}` is additively dissociated. -/
theorem card_mul_neg_log_le_renyiEntropyRVReal_top_of_isAddDissociated
    {G : Type*} [AddCommGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {«ℙ» : Measure Ω} [IsProbabilityMeasure «ℙ»]
    {n : ℕ} {X : Fin n → Ω → ℤ}
    (hBern : ∀ i, IsBernoulliRV (X i) «ℙ») (hIndep : iIndepFun X «ℙ»)
    {p : ℝ} (hp0 : 0 < p) (hphalf : p ≤ 1 / 2)
    (hp_bounds : ∀ i, p ≤ «ℙ».real {ω | X i ω = 1} ∧ «ℙ».real {ω | X i ω = 1} ≤ 1 - p)
    {g : Fin n → G} {J : Finset (Fin n)}
    (hJ : Multiset.IsAddDissociated (J.val.map g)) :
    (J.card : ℝ) * (-Real.log (1 - p)) ≤
      InformationTheory.renyiEntropyRVReal ∞ (fun ω ↦ ∑ i, X i ω • g i) «ℙ» := by
  obtain ⟨hsum, hq_fin⟩ := hasSum_and_finite_support_fiber_zsmul_bernoulli hBern g
  let q : PMF G := ⟨fun y ↦ «ℙ» {ω | (∑ i, X i ω • g i) = y}, hsum⟩
  obtain ⟨y₀, hy₀_supp, hy₀_max⟩ := InformationTheory.exists_mem_support_toReal_eq_iSup hq_fin
  have hy₀_pos : 0 < (q y₀).toReal :=
    ENNReal.toReal_pos ((q.mem_support_iff y₀).mp hy₀_supp) (q.apply_ne_top y₀)
  have hy₀_le : (q y₀).toReal ≤ (1 - p) ^ J.card := by
    change («ℙ» {ω | (∑ i, X i ω • g i) = y₀}).toReal ≤ (1 - p) ^ J.card; rw [← measureReal_def]
    exact point_prob_zsmul_le_pow_of_isAddDissociated hBern hIndep hp0 hphalf hp_bounds hJ y₀
  have hlog_le : Real.log (⨆ y : G, (q y).toReal) ≤ (J.card : ℝ) * Real.log (1 - p) := by
    rw [← hy₀_max, ← Real.log_pow]; exact Real.log_le_log hy₀_pos hy₀_le
  rw [InformationTheory.renyiEntropyRVReal_of_hasSum ∞ hsum,
    InformationTheory.pmfRenyiEntropyReal_top q]
  linarith

/-- **Abelian-group biased Bernoulli zeroth-order Rényi entropy comparison**: for independent
`{0, 1}`-valued Bernoulli random variables $X_1, \dots, X_n$ with $\mathbb{P}(X_i = 1) \in [p, 1-p]$
($0 < p \le 1/2$) and weights $g_1, \dots, g_n$ in any additive commutative group $G$,
$H_0(S_g) \le \frac{\log(m + 1)}{-\log(1 - p)} H_\infty(S_g)$, where $m = |\{i : g_i \ne 0\}|$. -/
theorem renyiEntropyRVReal_zero_le_mul_top_abelian
    {G : Type*} [AddCommGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {«ℙ» : Measure Ω} [IsProbabilityMeasure «ℙ»]
    {n : ℕ} {X : Fin n → Ω → ℤ}
    (hBern : ∀ i, IsBernoulliRV (X i) «ℙ»)
    (hIndep : iIndepFun X «ℙ»)
    {p : ℝ} (hp0 : 0 < p) (hphalf : p ≤ 1 / 2)
    (hp_bounds : ∀ i, p ≤ «ℙ».real {ω | X i ω = 1} ∧ «ℙ».real {ω | X i ω = 1} ≤ 1 - p)
    (g : Fin n → G) :
    InformationTheory.renyiEntropyRVReal 0 (fun ω ↦ ∑ i, X i ω • g i) «ℙ» ≤
      Real.log ({i : Fin n | g i ≠ 0}.ncard + 1) / (-Real.log (1 - p)) *
        InformationTheory.renyiEntropyRVReal ∞ (fun ω ↦ ∑ i, X i ω • g i) «ℙ» := by
  classical
  let M : Finset (Fin n) := Finset.univ.filter fun i ↦ g i ≠ 0
  have hM_card : {i : Fin n | g i ≠ 0}.ncard = M.card := by
    rw [← (show (M : Set (Fin n)) = {i : Fin n | g i ≠ 0} by ext i; simp [M]), Set.ncard_coe_finset]
  obtain ⟨Λ', hmaxΛ⟩ := Multiset.exists_isMaximalAddDissociated (M.val.map g)
  obtain ⟨J, _hJM, hJmap⟩ := exists_finset_subset_map_eq_of_le_map M g
    (Multiset.isMaximalAddDissociated_iff.mp hmaxΛ).1
  have hmaxJ : Multiset.IsMaximalAddDissociated (J.val.map g) (M.val.map g) := hJmap ▸ hmaxΛ
  have hH0 := renyiEntropyRVReal_zero_le_card_mul_log_of_isMaximalAddDissociated hBern
    (fun i ↦ by simp [M]) hmaxJ
  have hHtop := card_mul_neg_log_le_renyiEntropyRVReal_top_of_isAddDissociated hBern hIndep
    hp0 hphalf hp_bounds (Multiset.isMaximalAddDissociated_iff.mp hmaxJ).2.1
  have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
  have hneg_log_pos : 0 < -Real.log (1 - p) := neg_pos.mpr hlog_neg
  have hlog_nonneg : 0 ≤ Real.log ((M.card : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M.card])
  rw [hM_card]
  exact hH0.trans <| (show (J.card : ℝ) * Real.log ((M.card : ℝ) + 1) =
      Real.log ((M.card : ℝ) + 1) / (-Real.log (1 - p)) * ((J.card : ℝ) * (-Real.log (1 - p))) by
    field_simp [hlog_neg.ne, hneg_log_pos.ne']).trans_le
      (mul_le_mul_of_nonneg_left hHtop (div_nonneg hlog_nonneg hneg_log_pos.le))

end AbelianBernoulliZeroOrder

section SymmetricSpecializationAndWitness

/-- **Logarithmic zeroth-order Rényi entropy bound for symmetric weighted Bernoulli sums**: for
every $w : \mathrm{Fin}\,n \to \mathbb{R}$ with $m = |\{i : w_i \ne 0\}|$,
$H_0(S_w) \le \log_2(m + 1) H_\infty(S_w)$. -/
theorem pmfRenyiEntropyReal_zero_le_logb_mul_top {n : ℕ} (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
      Real.logb 2 ({i : Fin n | w i ≠ 0}.ncard + 1) *
        InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
  let X : Fin n → (Fin n → Bool) → ℤ := fun i x ↦ if x i then 1 else 0
  have hBern : ∀ i, IsBernoulliRV (X i) (uniformBoolCubeMeasure (Fin n)) := fun i ↦
    ⟨.of_discrete, by
      rw [show {x : Fin n → Bool | X i x = 0 ∨ X i x = 1} = Set.univ by
        ext x; dsimp only [X]; cases x i <;> simp, measure_univ]⟩
  have hIndep : iIndepFun X (uniformBoolCubeMeasure (Fin n)) :=
    (iIndepFun_eval_uniformBoolCubeMeasure (Fin n)).comp
      (fun _ (b : Bool) ↦ if b then (1 : ℤ) else 0) (fun _ ↦ .of_discrete)
  have hp_bounds : ∀ i, (1 / 2 : ℝ) ≤ (uniformBoolCubeMeasure (Fin n)).real {x | X i x = 1} ∧
      (uniformBoolCubeMeasure (Fin n)).real {x | X i x = 1} ≤ 1 - 1 / 2 := fun i ↦ by
    rw [show {x : Fin n → Bool | X i x = 1} = {x : Fin n → Bool | x i = true} by
      ext x; dsimp only [X]; cases x i <;> simp, uniformBoolCubeMeasure_real_eval_singleton]
    norm_num
  have hsum_eq : (fun x : Fin n → Bool ↦ ∑ i : Fin n, X i x • w i) = boolCubeSubsetSum w := by
    ext x; rw [boolCubeSubsetSum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [X]; cases x i <;> simp
  have hab := renyiEntropyRVReal_zero_le_mul_top_abelian hBern hIndep
    (p := 1 / 2) (by norm_num) (le_refl _) hp_bounds w
  rwa [hsum_eq, renyiEntropyRVReal_boolCubeSubsetSum, renyiEntropyRVReal_boolCubeSubsetSum,
    show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg, ← Real.logb] at hab

private def bernoulliProdPMF {n : ℕ} (q : Fin n → ℝ) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun b : Fin n → Bool ↦ ∏ i : Fin n, InformationTheory.bernoulliPMF (q i) (b i))
    (by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ ↦
      (tsum_fintype _).symm.trans (InformationTheory.bernoulliPMF (q i)).tsum_coe)

private lemma toMeasure_bernoulliProdPMF_eq_pi {n : ℕ} (q : Fin n → ℝ) :
    (bernoulliProdPMF q).toMeasure =
      Measure.pi fun i : Fin n ↦ (InformationTheory.bernoulliPMF (q i)).toMeasure := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton b), bernoulliProdPMF,
    PMF.ofFintype_apply, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ ↦
    (PMF.toMeasure_apply_singleton _ (b i) (MeasurableSet.singleton (b i))).symm

/-- Non-degenerate intended-domain witness for `renyiEntropyRVReal_zero_le_mul_top_abelian` on
`G = ZMod 6 × ℤ` (`n = 3`), constructed from the finite product PMF of three heterogeneous biased
Bernoullis (`p_0 = 1/3`, `p_1 = 2/5`, `p_2 = 1/2`, `p = 1/3`) and weights combining nontrivial
torsion and infinite order with strictly positive min-entropy. -/
theorem exists_heterogeneous_bernoulli_zmod_prod_int_witness :
    ∃ (P : Measure (Fin 3 → Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin 3 → (Fin 3 → Bool) → ℤ) (g : Fin 3 → ZMod 6 × ℤ),
      (∀ i, IsBernoulliRV (X i) P) ∧ iIndepFun X P ∧
      P.real {b | X 0 b = 1} = 1 / 3 ∧ P.real {b | X 1 b = 1} = 2 / 5 ∧
      P.real {b | X 2 b = 1} = 1 / 2 ∧
      (∀ i, 1 / 3 ≤ P.real {b | X i b = 1} ∧ P.real {b | X i b = 1} ≤ 1 - 1 / 3) ∧
      (g 2 ≠ 0 ∧ (2 : ℕ) • g 2 = 0) ∧ (∀ k : ℕ, 0 < k → k • g 1 ≠ 0) ∧
      {i : Fin 3 | g i ≠ 0}.ncard = 3 ∧
      0 < InformationTheory.renyiEntropyRVReal ∞ (fun b ↦ ∑ i, X i b • g i) P ∧
      InformationTheory.renyiEntropyRVReal 0 (fun b ↦ ∑ i, X i b • g i) P ≤
        Real.log ({i : Fin 3 | g i ≠ 0}.ncard + 1) / (-Real.log (1 - 1 / 3)) *
          InformationTheory.renyiEntropyRVReal ∞ (fun b ↦ ∑ i, X i b • g i) P := by
  let q : Fin 3 → ℝ := ![1 / 3, 2 / 5, 1 / 2]
  let P : Measure (Fin 3 → Bool) := (bernoulliProdPMF q).toMeasure
  let X : Fin 3 → (Fin 3 → Bool) → ℤ := fun i b ↦ if b i then 1 else 0
  let g : Fin 3 → ZMod 6 × ℤ := ![(1, 0), (2, 1), (3, 0)]
  have hpi : P = Measure.pi fun i : Fin 3 ↦ (InformationTheory.bernoulliPMF (q i)).toMeasure :=
    toMeasure_bernoulliProdPMF_eq_pi q
  have hq01 : ∀ i : Fin 3, 0 ≤ q i ∧ q i ≤ 1 := fun i ↦ by fin_cases i <;> simp [q] <;> norm_num
  have hBern : ∀ i, IsBernoulliRV (X i) P := fun i ↦ ⟨.of_discrete, by
    rw [show {b : Fin 3 → Bool | X i b = 0 ∨ X i b = 1} = Set.univ by
      ext b; cases b i <;> simp [X], measure_univ]⟩
  have hIndep : iIndepFun X P := by
    rw [hpi]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun _ (b : Bool) ↦ if b then (1 : ℤ) else 0) (fun _ ↦ .of_discrete)
  have hprob : ∀ i : Fin 3, P.real {b | X i b = 1} = q i := fun i ↦ by
    rw [measureReal_def, show {b : Fin 3 → Bool | X i b = 1} =
      (fun b : Fin 3 → Bool ↦ b i) ⁻¹' {true} by ext b; cases b i <;> simp [X], hpi,
      (measurePreserving_eval (fun j ↦ (InformationTheory.bernoulliPMF (q j)).toMeasure)
        i).measure_preimage (MeasurableSet.singleton true).nullMeasurableSet,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton true),
      InformationTheory.bernoulliPMF_apply_true (hq01 i).1 (hq01 i).2,
      ENNReal.toReal_ofReal (hq01 i).1]
  have hp_bounds : ∀ i, 1 / 3 ≤ P.real {b | X i b = 1} ∧
      P.real {b | X i b = 1} ≤ 1 - 1 / 3 := fun i ↦ by
    rw [hprob i]; fin_cases i <;> simp [q] <;> norm_num
  have htors : g 2 ≠ 0 ∧ (2 : ℕ) • g 2 = 0 := ⟨fun h ↦ by
    have hfst : (3 : ZMod 6) = 0 := congrArg Prod.fst h; revert hfst; decide, by ext <;> decide⟩
  have hinf : ∀ k : ℕ, 0 < k → k • g 1 ≠ 0 := fun k hk h0 ↦ by
    have hsnd : (k : ℤ) = 0 := by simpa [g] using congrArg Prod.snd h0
    omega
  have hg_ne : ∀ i : Fin 3, g i ≠ 0 := fun i ↦ by
    fin_cases i
    · intro h; have hfst : (1 : ZMod 6) = 0 := congrArg Prod.fst h; revert hfst; decide
    · simpa using hinf 1 Nat.one_pos
    · exact htors.1
  have hncard : {i : Fin 3 | g i ≠ 0}.ncard = 3 := by
    rw [Set.eq_univ_of_forall (s := {i : Fin 3 | g i ≠ 0}) hg_ne, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hJ0 : Multiset.IsAddDissociated (({0} : Finset (Fin 3)).val.map g) := by
    rw [show ({0} : Finset (Fin 3)).val.map g = ([g 0] : List (ZMod 6 × ℤ)) from rfl,
      Multiset.isAddDissociated_ofList_iff]
    intro ε hε hsum i; fin_cases i
    have hsum0 : ε 0 • g 0 = 0 := by simpa using hsum
    rcases hε 0 with hm1 | h0 | hp1
    · exfalso; rw [hm1, neg_one_zsmul, neg_eq_zero] at hsum0; exact hg_ne 0 hsum0
    · exact h0
    · exfalso; rw [hp1, one_zsmul] at hsum0; exact hg_ne 0 hsum0
  have hpos_top : 0 < InformationTheory.renyiEntropyRVReal ∞ (fun b ↦ ∑ i, X i b • g i) P := by
    have hlow := card_mul_neg_log_le_renyiEntropyRVReal_top_of_isAddDissociated hBern hIndep
      (p := 1 / 3) (by norm_num) (by norm_num) hp_bounds hJ0
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at hlow
    exact (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))).trans_le hlow
  exact ⟨P, inferInstance, X, g, hBern, hIndep, by simpa [q] using hprob 0,
    by simpa [q] using hprob 1, by simpa [q] using hprob 2, hp_bounds, htors, hinf, hncard,
    hpos_top, renyiEntropyRVReal_zero_le_mul_top_abelian hBern hIndep
      (p := 1 / 3) (by norm_num) (by norm_num) hp_bounds g⟩

end SymmetricSpecializationAndWitness
end ProbabilityTheory

end Papers.arxiv_2609_01529
end
