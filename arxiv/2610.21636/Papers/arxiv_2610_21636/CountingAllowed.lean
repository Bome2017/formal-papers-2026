module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee and Abisek Dewan,
   "An Eventown Result for Multisets", arXiv:2610.21636 (v1),
   https://arxiv.org/abs/2610.21636. Original paper copyright (c) 2026 Anirban Banerjee and
   Abisek Dewan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21636.Defs

import Papers.arxiv_2610_21636.LinearAlgebra

/-!
# Counting Eventown Families with Restricted Coordinate Multiplicities

Upper bound and extremal characterization for `(2q + 1)`-bounded multiset Eventown families on
`Fin n` whose coordinate multiplicities lie in either `allowedEven q` ($Q_e$) or `allowedOdd q`
($Q_o$) in each coordinate (`arXiv:2610.21636v1`).

## Main declarations

- `card_le_of_isMultisetEventown_allowed`: every `(2q + 1)`-bounded multiset Eventown family
  `𝒢` on `Fin n` with each coordinate restricted to `allowedEven q` or `allowedOdd q` satisfies
  `#𝒢 ≤ (q + 1) ^ (n - 2 * (n / 2)) * (1 + (q + 1) ^ 2) ^ (n / 2)`.
- `card_le_of_isMultisetEventown_allowed'`: commuted-addition form
  `#𝒢 ≤ (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2)`.
- `eq_permuteCoords_oddExtremalFamily_iff`: for `1 ≤ q` ($m = 2q + 1 \ge 3$), equality holds
  if and only if `𝒢 = permuteCoords σ (oddExtremalFamily q n t)` for some `σ : Equiv.Perm (Fin n)`
  and `t ≤ n / 2`.
- `isMultisetEventown_allowed_and_card_eq_iff`: combined iff characterizing
  `(2q + 1)`-bounded coordinate-restricted Eventown families of maximum cardinality for `1 ≤ q`.

## Source correspondence

- `main.tex`, §2, Lemma 2.3 (lines 300–410).
-/

public section

namespace Papers.arxiv_2610_21636

open scoped Finset

/-! ### Parity vectors, coordinate modes, and allowed slices -/

section ParityAndSlices

private def parityVec {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : ZMod 2 := (x i : ZMod 2)

@[simp] private lemma parityVec_apply {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    parityVec x i = (x i : ZMod 2) := rfl

private lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma natCast_zmod2_eq_one_iff_odd {s : ℕ} : (s : ZMod 2) = 1 ↔ Odd s := by
  rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
  rcases zmod2_eq_zero_or_one (s : ZMod 2) with h | h <;> simp [h]

private def allowedSet (q : ℕ) (m : ZMod 2) : Finset ℕ :=
  if m = 0 then allowedEven q else allowedOdd q

private lemma cast_min_eq_mul_of_mem_allowedSet {q s t : ℕ} {m : ZMod 2}
    (hs : s ∈ allowedSet q m) (ht : t ∈ allowedSet q m) :
    ((min s t : ℕ) : ZMod 2) = (s : ZMod 2) * (t : ZMod 2) := by
  rcases zmod2_eq_zero_or_one m with rfl | rfl
  · exact cast_min_eq_mul_of_mem_allowedEven hs ht
  · exact cast_min_eq_mul_of_mem_allowedOdd hs ht

private lemma parityVec_dotProduct_eq_zero {q n : ℕ} {𝒢 : Finset (Fin n → ℕ)}
    (h𝒢 : IsMultisetEventown (2 * q + 1) 𝒢) {μ : Fin n → ZMod 2}
    (hμ : ∀ x ∈ 𝒢, ∀ i : Fin n, x i ∈ allowedSet q (μ i))
    {x y : Fin n → ℕ} (hx : x ∈ 𝒢) (hy : y ∈ 𝒢) :
    parityVec x ⬝ᵥ parityVec y = 0 := by
  have hzero : ((multisetInterCard x y : ℕ) : ZMod 2) = 0 :=
    ZMod.natCast_eq_zero_iff_even.mpr ((isMultisetEventown_iff.mp h𝒢).2 x hx y hy)
  rw [multisetInterCard_def, Nat.cast_sum] at hzero
  change (∑ i : Fin n, parityVec x i * parityVec y i) = 0
  rw [← hzero]
  exact Finset.sum_congr rfl fun i _ ↦
    (cast_min_eq_mul_of_mem_allowedSet (hμ x hx i) (hμ y hy i)).symm

private lemma isSelfOrthogonal_span_parityVec {q n : ℕ} {𝒢 : Finset (Fin n → ℕ)}
    (h𝒢 : IsMultisetEventown (2 * q + 1) 𝒢) {μ : Fin n → ZMod 2}
    (hμ : ∀ x ∈ 𝒢, ∀ i : Fin n, x i ∈ allowedSet q (μ i)) :
    (Submodule.span (ZMod 2) (parityVec '' (𝒢 : Set (Fin n → ℕ)))).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff_le, Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
  rintro _ ⟨x, hx, rfl⟩; exact parityVec_dotProduct_eq_zero h𝒢 hμ hx hy

private def allowedSlice (q : ℕ) (m b : ZMod 2) : Finset ℕ :=
  (allowedSet q m).filter fun s ↦ (s : ZMod 2) = b
private lemma allowedSlice_zero_zero (q : ℕ) : allowedSlice q 0 0 = evenMults q := by
  simp only [allowedSlice, allowedSet, ↓reduceIte]; rw [← filter_even_allowedEven q]
  exact Finset.filter_congr fun _ _ ↦ ZMod.natCast_eq_zero_iff_even
private lemma allowedSlice_zero_one (q : ℕ) : allowedSlice q 0 1 = {2 * q + 1} := by
  simp only [allowedSlice, allowedSet, ↓reduceIte]; rw [← filter_odd_allowedEven q]
  exact Finset.filter_congr fun _ _ ↦ natCast_zmod2_eq_one_iff_odd
private lemma allowedSlice_one_zero (q : ℕ) : allowedSlice q 1 0 = {0} := by
  simp only [allowedSlice, allowedSet, one_ne_zero, ↓reduceIte]; rw [← filter_even_allowedOdd q]
  exact Finset.filter_congr fun _ _ ↦ ZMod.natCast_eq_zero_iff_even
private lemma allowedSlice_one_one (q : ℕ) : allowedSlice q 1 1 = oddMults q := by
  simp only [allowedSlice, allowedSet, one_ne_zero, ↓reduceIte]; rw [← filter_odd_allowedOdd q]
  exact Finset.filter_congr fun _ _ ↦ natCast_zmod2_eq_one_iff_odd
private lemma card_allowedSlice (q : ℕ) (m b : ZMod 2) :
    #(allowedSlice q m b) = if b = m then q + 1 else 1 := by
  rcases zmod2_eq_zero_or_one m with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [allowedSlice_zero_zero, allowedSlice_zero_one, allowedSlice_one_zero,
      allowedSlice_one_one]
private lemma card_allowedSlice_le (q : ℕ) (m b : ZMod 2) : #(allowedSlice q m b) ≤ q + 1 := by
  rw [card_allowedSlice]; split_ifs <;> omega
private lemma one_le_card_allowedSlice (q : ℕ) (m b : ZMod 2) : 1 ≤ #(allowedSlice q m b) := by
  rw [card_allowedSlice]; split_ifs <;> omega
private lemma eq_of_card_allowedSlice_eq {q : ℕ} (hq : 1 ≤ q) {m b : ZMod 2}
    (h : #(allowedSlice q m b) = q + 1) : b = m := by
  rw [card_allowedSlice] at h; split_ifs at h with hbm <;> [exact hbm; omega]
private lemma mem_allowedSlice_parityVec {q n : ℕ} {μ : Fin n → ZMod 2} {x : Fin n → ℕ}
    (hx : ∀ i : Fin n, x i ∈ allowedSet q (μ i)) (i : Fin n) :
    x i ∈ allowedSlice q (μ i) (parityVec x i) :=
  Finset.mem_filter.mpr ⟨hx i, rfl⟩

private lemma slice_pair_mode_one_iff {q n : ℕ} {x : Fin n → ℕ} (i j : Fin n) :
    (x i ∈ allowedSlice q 1 (parityVec x i) ∧
      x j ∈ allowedSlice q 1 (parityVec x j) ∧
      parityVec x j = parityVec x i) ↔ (x i, x j) ∈ pairFamilyA q := by
  rw [mem_pairFamilyA]; constructor
  · rintro ⟨hi, hj, hpar⟩; rw [hpar] at hj
    rcases zmod2_eq_zero_or_one (parityVec x i) with hb | hb
    · rw [hb, allowedSlice_one_zero, Finset.mem_singleton] at hi hj; exact Or.inl (Prod.ext hi hj)
    · rw [hb, allowedSlice_one_one] at hi hj; exact Or.inr ⟨hi, hj⟩
  · rintro (hp | ⟨hi, hj⟩)
    · have hxi : x i = 0 := congr_arg Prod.fst hp; have hxj : x j = 0 := congr_arg Prod.snd hp
      simp [parityVec, hxi, hxj, allowedSlice_one_zero]
    · rw [show parityVec x i = 1 from natCast_zmod2_eq_one_iff_odd.mpr (mem_oddMults.mp hi).2,
        show parityVec x j = 1 from natCast_zmod2_eq_one_iff_odd.mpr (mem_oddMults.mp hj).2,
        allowedSlice_one_one]
      exact ⟨hi, hj, rfl⟩

private lemma slice_pair_mode_zero_iff {q n : ℕ} {x : Fin n → ℕ} (i j : Fin n) :
    (x i ∈ allowedSlice q 0 (parityVec x i) ∧
      x j ∈ allowedSlice q 0 (parityVec x j) ∧
      parityVec x j = parityVec x i) ↔ (x i, x j) ∈ pairFamilyB q := by
  rw [mem_pairFamilyB]; constructor
  · rintro ⟨hi, hj, hpar⟩; rw [hpar] at hj
    rcases zmod2_eq_zero_or_one (parityVec x i) with hb | hb
    · rw [hb, allowedSlice_zero_zero] at hi hj; exact Or.inr ⟨hi, hj⟩
    · rw [hb, allowedSlice_zero_one, Finset.mem_singleton] at hi hj; exact Or.inl (Prod.ext hi hj)
  · rintro (hp | ⟨hi, hj⟩)
    · have hxi : x i = 2 * q + 1 := congr_arg Prod.fst hp
      have hxj : x j = 2 * q + 1 := congr_arg Prod.snd hp
      have hod : ((2 * q + 1 : ℕ) : ZMod 2) = 1 := natCast_zmod2_eq_one_iff_odd.mpr ⟨q, rfl⟩
      simp [parityVec, hxi, hxj, hod, allowedSlice_zero_one]
    · rw [show parityVec x i = 0 from ZMod.natCast_eq_zero_iff_even.mpr (mem_evenMults.mp hi).2,
        show parityVec x j = 0 from ZMod.natCast_eq_zero_iff_even.mpr (mem_evenMults.mp hj).2,
        allowedSlice_zero_zero]
      exact ⟨hi, hj, rfl⟩

private lemma slice_single_mode_zero_iff {q n : ℕ} {x : Fin n → ℕ} (l : Fin n) :
    (x l ∈ allowedSlice q 0 (parityVec x l) ∧ parityVec x l = 0) ↔ x l ∈ evenMults q := by
  refine ⟨fun ⟨hl, hpar⟩ ↦ by rwa [hpar, allowedSlice_zero_zero] at hl, fun hl ↦ ?_⟩
  rw [show parityVec x l = 0 from ZMod.natCast_eq_zero_iff_even.mpr (mem_evenMults.mp hl).2,
    allowedSlice_zero_zero]
  exact ⟨hl, rfl⟩

end ParityAndSlices

/-! ### Allowed fibers, square-sum identities, and arithmetic inequalities -/

section FiberAndSums

private def allowedFiber (q : ℕ) {n : ℕ} (μ c : Fin n → ZMod 2) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i ↦ allowedSlice q (μ i) (c i)
private lemma mem_allowedFiber {q n : ℕ} {μ c : Fin n → ZMod 2} {x : Fin n → ℕ} :
    x ∈ allowedFiber q μ c ↔ ∀ i : Fin n, x i ∈ allowedSlice q (μ i) (c i) :=
  Fintype.mem_piFinset
private lemma filter_parityVec_subset_allowedFiber {q n : ℕ} {𝒢 : Finset (Fin n → ℕ)}
    {μ : Fin n → ZMod 2} (hμ : ∀ x ∈ 𝒢, ∀ i : Fin n, x i ∈ allowedSet q (μ i))
    (c : Fin n → ZMod 2) :
    (𝒢.filter fun x ↦ parityVec x = c) ⊆ allowedFiber q μ c := fun x hx ↦
  let ⟨hx𝒢, heq⟩ := Finset.mem_filter.mp hx
  heq ▸ mem_allowedFiber.mpr (mem_allowedSlice_parityVec (hμ x hx𝒢))
private lemma card_allowedFiber_split {q n : ℕ} (μ c : Fin n → ZMod 2)
    {I J : Finset (Fin n)} (hdisj : Disjoint I J) :
    #(allowedFiber q μ c) =
      (∏ i ∈ I, #(allowedSlice q (μ i) (c i))) *
      (∏ j ∈ J, #(allowedSlice q (μ j) (c j))) *
      (∏ l ∈ (I ∪ J)ᶜ, #(allowedSlice q (μ l) (c l))) := by
  rw [allowedFiber, Fintype.card_piFinset, ← Finset.union_compl (I ∪ J),
    Finset.prod_union disjoint_compl_right, Finset.prod_union hdisj]
private lemma card_compl_union_eq {n d : ℕ} {I J : Finset (Fin n)} (hdisj : Disjoint I J)
    (hI : #I = d) (hJ : #J = d) : #((I ∪ J)ᶜ) = n - 2 * d := by
  rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, Fintype.card_fin, hI, hJ]; omega
private lemma prod_compl_allowedSlice_le {q n d : ℕ} (μ c : Fin n → ZMod 2)
    {I J : Finset (Fin n)} (hdisj : Disjoint I J) (hI : #I = d) (hJ : #J = d) :
    (∏ l ∈ (I ∪ J)ᶜ, #(allowedSlice q (μ l) (c l))) ≤ (q + 1) ^ (n - 2 * d) := by
  rw [← card_compl_union_eq hdisj hI hJ, ← Finset.prod_const]
  exact Finset.prod_le_prod fun l _ ↦ card_allowedSlice_le q (μ l) (c l)
private lemma card_filter_add_card_filter_not_eq {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : #(s.filter p) + #(s.filter fun x ↦ ¬ p x) = #s := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp)]
  congr 1; ext x; by_cases hx : p x <;> simp [hx]

private lemma sum_sq_prod_allowedSlice {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (μ : ι → ZMod 2) :
    (∑ u : ι → ZMod 2, (∏ i : ι, #(allowedSlice q (μ i) (u i))) ^ 2) =
      (1 + (q + 1) ^ 2) ^ Fintype.card ι := by
  simp_rw [← Finset.prod_pow, ← Fintype.prod_sum (fun (i : ι) (b : ZMod 2) ↦
    #(allowedSlice q (μ i) b) ^ 2)]
  have hterm : ∀ i : ι, (∑ b : ZMod 2, #(allowedSlice q (μ i) b) ^ 2) = 1 + (q + 1) ^ 2 := by
    intro i
    have htwo : (∑ b : ZMod 2, #(allowedSlice q (μ i) b) ^ 2) =
        #(allowedSlice q (μ i) 0) ^ 2 + #(allowedSlice q (μ i) 1) ^ 2 :=
      Fin.sum_univ_two fun b : Fin 2 ↦ #(allowedSlice q (μ i) b) ^ 2
    rw [htwo]
    rcases zmod2_eq_zero_or_one (μ i) with h | h <;> simp [h, card_allowedSlice, add_comm]
  simp [hterm]

private lemma sum_sq_infoSet {q n : ℕ} (μ : Fin n → ZMod 2)
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)} [DecidablePred (· ∈ C)]
    {S : Finset (Fin n)} (hS : TauCeti.IsInformationSet C (S : Set (Fin n))) :
    (∑ c ∈ Finset.univ.filter (· ∈ C), (∏ i ∈ S, #(allowedSlice q (μ i) (c i))) ^ 2) =
      (1 + (q + 1) ^ 2) ^ #S := by
  classical
  have hbij : (∑ c ∈ Finset.univ.filter (· ∈ C), (∏ i ∈ S, #(allowedSlice q (μ i) (c i))) ^ 2) =
      ∑ c : C, (∏ i : ↥(S : Set (Fin n)), #(allowedSlice q (μ i.1) (hS.equiv c i))) ^ 2 := by
    refine (Finset.sum_bij (fun (c : C) _ ↦ (c : Fin n → ZMod 2))
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun c hc ↦ ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
      (fun c _ ↦ ?_)).symm
    congr 1; rw [← Finset.prod_coe_sort S]
    change (∏ i : ↥(S : Set (Fin n)), #(allowedSlice q (μ i.1) (hS.equiv c i))) =
      ∏ i : ↥(S : Set (Fin n)), #(allowedSlice q (μ i.1) ((c : Fin n → ZMod 2) i.1))
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hS.equiv_apply c i]
  have hequiv : (∑ c : C,
      (∏ i : ↥(S : Set (Fin n)), #(allowedSlice q (μ i.1) (hS.equiv c i))) ^ 2) =
      ∑ u : ↥(S : Set (Fin n)) → ZMod 2,
        (∏ i : ↥(S : Set (Fin n)), #(allowedSlice q (μ i.1) (u i))) ^ 2 :=
    Fintype.sum_equiv hS.equiv.toEquiv _ _ fun _ ↦ rfl
  rw [hbij, hequiv, sum_sq_prod_allowedSlice]; congr 1; exact Fintype.card_coe S

private lemma prod_allowedSlice_eq_pow_sub_hammingNorm {ι : Type*} [Fintype ι]
    (q : ℕ) (w v : ι → ZMod 2) :
    (∏ i : ι, #(allowedSlice q (w i) (v i))) =
      (q + 1) ^ (Fintype.card ι - hammingNorm (v + w)) := by
  classical
  have hadd_eq : ∀ i : ι, v i = w i ↔ ¬ (v + w) i ≠ 0 := fun i ↦ by
    simp only [Pi.add_apply, not_not]
    rcases zmod2_eq_zero_or_one (v i) with hv | hv <;>
      rcases zmod2_eq_zero_or_one (w i) with hw | hw <;> rw [hv, hw] <;> decide
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι ↦ (v + w) i ≠ 0)]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : ι ↦ (v + w) i ≠ 0),
      #(allowedSlice q (w i) (v i))) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hne : v i ≠ w i := fun heq ↦ ((hadd_eq i).mp heq) (Finset.mem_filter.mp hi).2
      simp only [card_allowedSlice, hne, ↓reduceIte]
  have h2 : (∏ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ (v + w) i ≠ 0),
      #(allowedSlice q (w i) (v i))) =
      (q + 1) ^ #(Finset.univ.filter (fun i : ι ↦ ¬ (v + w) i ≠ 0)) := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [card_allowedSlice, (hadd_eq i).mpr (Finset.mem_filter.mp hi).2, ↓reduceIte]
  rw [h1, one_mul, h2]; congr 1
  have hsum := card_filter_add_card_filter_not_eq Finset.univ (fun i : ι ↦ (v + w) i ≠ 0)
  rw [Finset.card_univ] at hsum
  change #(Finset.univ.filter (fun i : ι ↦ ¬ (v + w) i ≠ 0)) =
    Fintype.card ι - #(Finset.univ.filter (fun i : ι ↦ (v + w) i ≠ 0))
  omega

private lemma two_mul_le_add_sq (a b : ℕ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  zify; linarith [sq_nonneg ((a : ℤ) - b)]

private lemma eq_of_two_mul_eq_add_sq {a b : ℕ} (h : 2 * (a * b) = a ^ 2 + b ^ 2) : a = b := by
  have hz : ((a : ℤ) - b) ^ 2 = 0 := by
    have h1 : (2 : ℤ) * ((a : ℤ) * b) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast h
    linarith [sq_nonneg ((a : ℤ) - b)]
  exact Int.ofNat.inj (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))

private lemma pow_step_le (q n d : ℕ) (hd : d ≤ n / 2) :
    (q + 1) ^ (n - 2 * d) * (1 + (q + 1) ^ 2) ^ d ≤
      (q + 1) ^ (n - 2 * (n / 2)) * (1 + (q + 1) ^ 2) ^ (n / 2) := by
  let k := n / 2
  have hexp : n - 2 * d = (n - 2 * k) + 2 * (k - d) := by omega
  calc
    (q + 1) ^ (n - 2 * d) * (1 + (q + 1) ^ 2) ^ d
      = (q + 1) ^ (n - 2 * k) * ((q + 1) ^ 2) ^ (k - d) * (1 + (q + 1) ^ 2) ^ d := by
        rw [hexp, pow_add, pow_mul]
    _ ≤ (q + 1) ^ (n - 2 * k) * (1 + (q + 1) ^ 2) ^ (k - d) * (1 + (q + 1) ^ 2) ^ d := by
        gcongr; omega
    _ = (q + 1) ^ (n - 2 * k) * (1 + (q + 1) ^ 2) ^ k := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd]

private lemma eq_div_two_of_pow_step_eq {q n d : ℕ} (hd : d ≤ n / 2)
    (heq : (q + 1) ^ (n - 2 * d) * (1 + (q + 1) ^ 2) ^ d =
      (q + 1) ^ (n - 2 * (n / 2)) * (1 + (q + 1) ^ 2) ^ (n / 2)) :
    d = n / 2 := by
  by_contra hne
  let k := n / 2
  have hexp : n - 2 * d = (n - 2 * k) + 2 * (k - d) := by omega
  have hstrict : ((q + 1) ^ 2) ^ (k - d) < (1 + (q + 1) ^ 2) ^ (k - d) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have hpos1 : 0 < (q + 1) ^ (n - 2 * k) := Nat.pos_of_ne_zero (by positivity)
  have hpos2 : 0 < (1 + (q + 1) ^ 2) ^ d := Nat.pos_of_ne_zero (by positivity)
  have hlt : (q + 1) ^ (n - 2 * d) * (1 + (q + 1) ^ 2) ^ d <
      (q + 1) ^ (n - 2 * k) * (1 + (q + 1) ^ 2) ^ k := by
    calc
      (q + 1) ^ (n - 2 * d) * (1 + (q + 1) ^ 2) ^ d
        = (q + 1) ^ (n - 2 * k) * ((q + 1) ^ 2) ^ (k - d) * (1 + (q + 1) ^ 2) ^ d := by
          rw [hexp, pow_add, pow_mul]
      _ < (q + 1) ^ (n - 2 * k) * (1 + (q + 1) ^ 2) ^ (k - d) * (1 + (q + 1) ^ 2) ^ d :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hstrict hpos1) hpos2
      _ = (q + 1) ^ (n - 2 * k) * (1 + (q + 1) ^ 2) ^ k := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  exact hlt.ne heq

private lemma card_eq_sum_filter_image {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) :
    #s = ∑ b ∈ s.image f, #(s.filter fun x ↦ f x = b) := by
  classical
  have hu : s = (s.image f).biUnion (fun b ↦ s.filter fun x ↦ f x = b) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  conv_lhs => rw [hu]
  exact Finset.card_biUnion fun _ _ _ _ hne ↦
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

private lemma exists_mode_of_allowed {q n : ℕ} {𝒢 : Finset (Fin n → ℕ)}
    (hallow : ∀ i : Fin n, (∀ x ∈ 𝒢, x i ∈ allowedEven q) ∨ (∀ x ∈ 𝒢, x i ∈ allowedOdd q)) :
    ∃ μ : Fin n → ZMod 2, ∀ x ∈ 𝒢, ∀ i : Fin n, x i ∈ allowedSet q (μ i) := by
  classical
  refine ⟨fun i ↦ if ∀ x ∈ 𝒢, x i ∈ allowedEven q then 0 else 1, fun x hx i ↦ ?_⟩
  dsimp only [allowedSet]; split_ifs with h h0 h1
  · exact h x hx
  · exact absurd rfl h0
  · exact absurd h1 one_ne_zero
  · exact (hallow i).resolve_left h x hx

end FiberAndSums

/-! ### Core upper bound and equality extraction -/

section CoreProof

private lemma card_le_at_dim {q n : ℕ} {𝒢 : Finset (Fin n → ℕ)} {μ : Fin n → ZMod 2}
    (hμ : ∀ x ∈ 𝒢, ∀ i : Fin n, x i ∈ allowedSet q (μ i))
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hPC : ∀ x ∈ 𝒢, parityVec x ∈ C)
    {I J : Finset (Fin n)} (hdisj : Disjoint I J) {d : ℕ}
    (hI_card : #I = d) (hJ_card : #J = d)
    (hI : TauCeti.IsInformationSet C (I : Set (Fin n)))
    (hJ : TauCeti.IsInformationSet C (J : Set (Fin n))) :
    #𝒢 ≤ (q + 1) ^ (n - 2 * d) * (1 + (q + 1) ^ 2) ^ d := by
  classical
  let P : Finset (Fin n → ZMod 2) := 𝒢.image parityVec
  let Cset : Finset (Fin n → ZMod 2) := Finset.univ.filter (· ∈ C)
  let a : (Fin n → ZMod 2) → ℕ := fun c ↦ ∏ i ∈ I, #(allowedSlice q (μ i) (c i))
  let b : (Fin n → ZMod 2) → ℕ := fun c ↦ ∏ j ∈ J, #(allowedSlice q (μ j) (c j))
  have hP_sub : P ⊆ Cset := fun c hc ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPC x hx⟩
  have hstep1 : #𝒢 ≤ (q + 1) ^ (n - 2 * d) * ∑ c ∈ P, a c * b c := by
    rw [card_eq_sum_filter_image 𝒢 parityVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    calc
      #(𝒢.filter fun x ↦ parityVec x = c) ≤ #(allowedFiber q μ c) :=
        Finset.card_le_card (filter_parityVec_subset_allowedFiber hμ c)
      _ = a c * b c * ∏ l ∈ (I ∪ J)ᶜ, #(allowedSlice q (μ l) (c l)) :=
        card_allowedFiber_split μ c hdisj
      _ ≤ a c * b c * (q + 1) ^ (n - 2 * d) :=
        Nat.mul_le_mul_left _ (prod_compl_allowedSlice_le μ c hdisj hI_card hJ_card)
      _ = (q + 1) ^ (n - 2 * d) * (a c * b c) := mul_comm _ _
  have hstep2 : 2 * ∑ c ∈ P, a c * b c ≤ 2 * (1 + (q + 1) ^ 2) ^ d := by
    calc
      2 * ∑ c ∈ P, a c * b c = ∑ c ∈ P, 2 * (a c * b c) := Finset.mul_sum ..
      _ ≤ ∑ c ∈ P, (a c ^ 2 + b c ^ 2) := Finset.sum_le_sum fun c _ ↦ two_mul_le_add_sq (a c) (b c)
      _ ≤ ∑ c ∈ Cset, (a c ^ 2 + b c ^ 2) := Finset.sum_le_sum_of_subset hP_sub
      _ = (∑ c ∈ Cset, a c ^ 2) + ∑ c ∈ Cset, b c ^ 2 := Finset.sum_add_distrib
      _ = 2 * (1 + (q + 1) ^ 2) ^ d := by
          rw [sum_sq_infoSet μ hI, sum_sq_infoSet μ hJ, hI_card, hJ_card, two_mul]
  have h2 : 2 * #𝒢 ≤ 2 * ((q + 1) ^ (n - 2 * d) * (1 + (q + 1) ^ 2) ^ d) := by
    calc
      2 * #𝒢 ≤ 2 * ((q + 1) ^ (n - 2 * d) * ∑ c ∈ P, a c * b c) := Nat.mul_le_mul_left 2 hstep1
      _ = (q + 1) ^ (n - 2 * d) * (2 * ∑ c ∈ P, a c * b c) := by ring
      _ ≤ (q + 1) ^ (n - 2 * d) * (2 * (1 + (q + 1) ^ 2) ^ d) := Nat.mul_le_mul_left _ hstep2
      _ = 2 * ((q + 1) ^ (n - 2 * d) * (1 + (q + 1) ^ 2) ^ d) := by ring
  exact Nat.le_of_mul_le_mul_left h2 two_pos

/-- Every `(2 * q + 1)`-bounded multiset Eventown family `𝒢` on `Fin n` whose members take values
exclusively in `allowedEven q` or exclusively in `allowedOdd q` in each coordinate satisfies
`#𝒢 ≤ (q + 1) ^ (n - 2 * (n / 2)) * (1 + (q + 1) ^ 2) ^ (n / 2)`. -/
theorem card_le_of_isMultisetEventown_allowed {q n : ℕ} {𝒢 : Finset (Fin n → ℕ)}
    (h𝒢 : IsMultisetEventown (2 * q + 1) 𝒢)
    (hallow : ∀ i : Fin n, (∀ x ∈ 𝒢, x i ∈ allowedEven q) ∨ (∀ x ∈ 𝒢, x i ∈ allowedOdd q)) :
    #𝒢 ≤ (q + 1) ^ (n - 2 * (n / 2)) * (1 + (q + 1) ^ 2) ^ (n / 2) := by
  classical
  obtain ⟨μ, hμ⟩ := exists_mode_of_allowed hallow
  let C : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (parityVec '' (𝒢 : Set (Fin n → ℕ)))
  have hC : C.IsSelfOrthogonal := isSelfOrthogonal_span_parityVec h𝒢 hμ
  let d := Module.finrank (ZMod 2) C
  have h2d : 2 * d ≤ n := by simpa [d] using hC.two_mul_finrank_le_card
  obtain ⟨I, J, hdisj, hI_card, hJ_card, hI, hJ⟩ := exists_disjoint_finset_isInformationSet hC
  have hPC : ∀ x ∈ 𝒢, parityVec x ∈ C := fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩
  exact (card_le_at_dim hμ hPC hdisj hI_card hJ_card hI hJ).trans (pow_step_le q n d (by omega))

/-- Commuted-addition form of `card_le_of_isMultisetEventown_allowed`: every
`(2 * q + 1)`-bounded coordinate-restricted multiset Eventown family `𝒢` on `Fin n` satisfies
`#𝒢 ≤ (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2)`. -/
theorem card_le_of_isMultisetEventown_allowed' {q n : ℕ} {𝒢 : Finset (Fin n → ℕ)}
    (h𝒢 : IsMultisetEventown (2 * q + 1) 𝒢)
    (hallow : ∀ i : Fin n, (∀ x ∈ 𝒢, x i ∈ allowedEven q) ∨ (∀ x ∈ 𝒢, x i ∈ allowedOdd q)) :
    #𝒢 ≤ (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2) := by
  simpa [add_comm] using card_le_of_isMultisetEventown_allowed h𝒢 hallow

private lemma extract_equalities_at_max {q n : ℕ} {𝒢 : Finset (Fin n → ℕ)} {μ : Fin n → ZMod 2}
    (hμ : ∀ x ∈ 𝒢, ∀ i : Fin n, x i ∈ allowedSet q (μ i))
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hPC : ∀ x ∈ 𝒢, parityVec x ∈ C)
    {I J : Finset (Fin n)} (hdisj : Disjoint I J)
    (hI_card : #I = n / 2) (hJ_card : #J = n / 2)
    (hI : TauCeti.IsInformationSet C (I : Set (Fin n)))
    (hJ : TauCeti.IsInformationSet C (J : Set (Fin n)))
    (hcard : #𝒢 = (q + 1) ^ (n - 2 * (n / 2)) * (1 + (q + 1) ^ 2) ^ (n / 2)) :
    (∀ c ∈ C, (∏ i ∈ I, #(allowedSlice q (μ i) (c i))) =
      ∏ j ∈ J, #(allowedSlice q (μ j) (c j))) ∧
    (∀ c ∈ C, (∏ l ∈ (I ∪ J)ᶜ, #(allowedSlice q (μ l) (c l))) =
      (q + 1) ^ (n - 2 * (n / 2))) ∧
    (∀ x : Fin n → ℕ, x ∈ 𝒢 ↔
      parityVec x ∈ C ∧ ∀ i : Fin n, x i ∈ allowedSlice q (μ i) (parityVec x i)) := by
  classical
  let k := n / 2
  let P : Finset (Fin n → ZMod 2) := 𝒢.image parityVec
  let Cset : Finset (Fin n → ZMod 2) := Finset.univ.filter (· ∈ C)
  let a : (Fin n → ZMod 2) → ℕ := fun c ↦ ∏ i ∈ I, #(allowedSlice q (μ i) (c i))
  let b : (Fin n → ZMod 2) → ℕ := fun c ↦ ∏ j ∈ J, #(allowedSlice q (μ j) (c j))
  let rem : (Fin n → ZMod 2) → ℕ := fun c ↦ ∏ l ∈ (I ∪ J)ᶜ, #(allowedSlice q (μ l) (c l))
  have hrem_le : ∀ c, rem c ≤ (q + 1) ^ (n - 2 * k) := fun c ↦
    prod_compl_allowedSlice_le μ c hdisj hI_card hJ_card
  have ha_pos : ∀ c, 0 < a c := fun c ↦
    Finset.prod_pos fun i _ ↦ one_le_card_allowedSlice q (μ i) (c i)
  have hb_pos : ∀ c, 0 < b c := fun c ↦
    Finset.prod_pos fun j _ ↦ one_le_card_allowedSlice q (μ j) (c j)
  have hP_sub : P ⊆ Cset := fun c hc ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPC x hx⟩
  have hfib_le : ∀ c ∈ P, #(𝒢.filter fun x ↦ parityVec x = c) ≤
      (q + 1) ^ (n - 2 * k) * (a c * b c) := fun c _ ↦ by
    calc
      #(𝒢.filter fun x ↦ parityVec x = c) ≤ #(allowedFiber q μ c) :=
        Finset.card_le_card (filter_parityVec_subset_allowedFiber hμ c)
      _ = a c * b c * rem c := card_allowedFiber_split μ c hdisj
      _ ≤ a c * b c * (q + 1) ^ (n - 2 * k) := Nat.mul_le_mul_left _ (hrem_le c)
      _ = (q + 1) ^ (n - 2 * k) * (a c * b c) := mul_comm _ _
  have hstep1 : #𝒢 ≤ (q + 1) ^ (n - 2 * k) * ∑ c ∈ P, a c * b c := by
    rw [card_eq_sum_filter_image 𝒢 parityVec, Finset.mul_sum]; exact Finset.sum_le_sum hfib_le
  have hsum_P_le : 2 * ∑ c ∈ P, a c * b c ≤ ∑ c ∈ P, (a c ^ 2 + b c ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ ↦ two_mul_le_add_sq (a c) (b c)
  have hsum_Cset_eq : ∑ c ∈ Cset, (a c ^ 2 + b c ^ 2) = 2 * (1 + (q + 1) ^ 2) ^ k := by
    rw [Finset.sum_add_distrib, sum_sq_infoSet μ hI, sum_sq_infoSet μ hJ, hI_card, hJ_card, two_mul]
  have hsum_ab_eq : ∑ c ∈ P, a c * b c = (1 + (q + 1) ^ 2) ^ k := by
    have hpos_pow : 0 < (q + 1) ^ (n - 2 * k) := Nat.pos_of_ne_zero (by positivity)
    have h2 : (q + 1) ^ (n - 2 * k) * (2 * (1 + (q + 1) ^ 2) ^ k) ≤
        (q + 1) ^ (n - 2 * k) * (2 * ∑ c ∈ P, a c * b c) := by
      have := Nat.mul_le_mul_left 2 hstep1; rw [hcard] at this; linarith
    have hge := Nat.le_of_mul_le_mul_left h2 hpos_pow
    have hle := hsum_P_le.trans ((Finset.sum_le_sum_of_subset hP_sub).trans_eq hsum_Cset_eq)
    omega
  have hPC_eq : P = Cset := by
    by_contra hne
    obtain ⟨c₀, hc₀C, hc₀P⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hP_sub, hne⟩)
    have hpos_c₀ : 0 < a c₀ ^ 2 + b c₀ ^ 2 := by have := ha_pos c₀; nlinarith
    have hlt := Finset.sum_lt_sum_of_subset (f := fun c ↦ a c ^ 2 + b c ^ 2)
      hP_sub hc₀C hc₀P hpos_c₀ fun _ _ _ ↦ Nat.zero_le _
    linarith
  have hab_eq : ∀ c ∈ C, a c = b c := by
    have hsum_eq : ∑ c ∈ Cset, 2 * (a c * b c) = ∑ c ∈ Cset, (a c ^ 2 + b c ^ 2) := by
      rw [hsum_Cset_eq, ← Finset.mul_sum, ← hPC_eq, hsum_ab_eq]
    have hpt := (Finset.sum_eq_sum_iff_of_le fun c _ ↦ two_mul_le_add_sq (a c) (b c)).mp hsum_eq
    exact fun c hc ↦ eq_of_two_mul_eq_add_sq (hpt c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
  have hfib_tight : ∀ c ∈ C, #(𝒢.filter fun x ↦ parityVec x = c) =
      (q + 1) ^ (n - 2 * k) * (a c * b c) := by
    have hsum_eq : ∑ c ∈ P, #(𝒢.filter fun x ↦ parityVec x = c) =
        ∑ c ∈ P, (q + 1) ^ (n - 2 * k) * (a c * b c) := by
      rw [← card_eq_sum_filter_image 𝒢 parityVec, ← Finset.mul_sum, hsum_ab_eq, hcard]
    have hpt := (Finset.sum_eq_sum_iff_of_le hfib_le).mp hsum_eq
    exact fun c hc ↦ hpt c (hPC_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  have hrem_eq : ∀ c ∈ C, rem c = (q + 1) ^ (n - 2 * k) := fun c hc ↦ by
    have h1 := hfib_tight c hc
    have h2 : #(𝒢.filter fun x ↦ parityVec x = c) ≤ a c * b c * rem c :=
      (Finset.card_le_card (filter_parityVec_subset_allowedFiber hμ c)).trans_eq
        (card_allowedFiber_split μ c hdisj)
    have h3 := Nat.mul_le_mul_left (a c * b c) (hrem_le c)
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (ha_pos c) (hb_pos c)) (by linarith)
  refine ⟨hab_eq, hrem_eq, fun x ↦ ⟨fun hx ↦ ⟨hPC x hx, mem_allowedSlice_parityVec (hμ x hx)⟩, ?_⟩⟩
  rintro ⟨hxC, hslice⟩
  have hcard_fib : #(allowedFiber q μ (parityVec x)) ≤
      #(𝒢.filter fun y ↦ parityVec y = parityVec x) := by
    rw [card_allowedFiber_split μ (parityVec x) hdisj]
    change a (parityVec x) * b (parityVec x) * rem (parityVec x) ≤ _
    rw [hrem_eq _ hxC, hfib_tight _ hxC, mul_comm]
  have heq_fib := Finset.eq_of_subset_of_card_le
    (filter_parityVec_subset_allowedFiber hμ (parityVec x)) hcard_fib
  exact (Finset.mem_filter.mp (heq_fib ▸ mem_allowedFiber.mpr hslice)).1

private lemma unpaired_mode_and_code_eq_zero {q n : ℕ} (hq : 1 ≤ q) {μ : Fin n → ZMod 2}
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {I J : Finset (Fin n)} (hdisj : Disjoint I J)
    (hI_card : #I = n / 2) (hJ_card : #J = n / 2)
    (hrem : ∀ c ∈ C, (∏ l ∈ (I ∪ J)ᶜ, #(allowedSlice q (μ l) (c l))) =
      (q + 1) ^ (n - 2 * (n / 2))) :
    ∀ l ∈ (I ∪ J)ᶜ, μ l = 0 ∧ ∀ c ∈ C, c l = 0 := by
  intro l hl
  have hcard_L := card_compl_union_eq hdisj hI_card hJ_card
  have hpos : 0 < #((I ∪ J)ᶜ) := Finset.card_pos.mpr ⟨l, hl⟩
  have hone : n - 2 * (n / 2) = 1 := by omega
  obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp (hcard_L.trans hone)
  have hL_eq : (I ∪ J)ᶜ = {l} := (Finset.mem_singleton.mp (hl₀ ▸ hl)) ▸ hl₀
  have hcl_eq_μ : ∀ c ∈ C, c l = μ l := fun c hc ↦ by
    have h := hrem c hc; rw [hL_eq, Finset.prod_singleton, hone, pow_one] at h
    exact eq_of_card_allowedSlice_eq hq h
  have hμ0 : μ l = 0 := (hcl_eq_μ 0 C.zero_mem).symm
  exact ⟨hμ0, fun c hc ↦ (hcl_eq_μ c hc).trans hμ0⟩

private lemma exists_coord_pairing_of_slice_eq {q n : ℕ} (hq : 1 ≤ q) {μ : Fin n → ZMod 2}
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {I J : Finset (Fin n)}
    (hI_card : #I = n / 2) (hJ_card : #J = n / 2)
    (hI : TauCeti.IsInformationSet C (I : Set (Fin n)))
    (hJ : TauCeti.IsInformationSet C (J : Set (Fin n)))
    (hab : ∀ c ∈ C, (∏ i ∈ I, #(allowedSlice q (μ i) (c i))) =
      ∏ j ∈ J, #(allowedSlice q (μ j) (c j)))
    (hL_zero : ∀ l ∈ (I ∪ J)ᶜ, μ l = 0 ∧ ∀ c ∈ C, c l = 0) :
    ∃ τ : ↥(I : Set (Fin n)) ≃ ↥(J : Set (Fin n)),
      (∀ i : ↥(I : Set (Fin n)), μ (τ i).1 = μ i.1) ∧
      (∀ c : Fin n → ZMod 2, c ∈ C ↔
        (∀ i : ↥(I : Set (Fin n)), c (τ i).1 = c i.1) ∧ ∀ l ∈ (I ∪ J)ᶜ, c l = 0) := by
  classical
  let T : (↥(I : Set (Fin n)) → ZMod 2) ≃ₗ[ZMod 2] (↥(J : Set (Fin n)) → ZMod 2) :=
    hI.equiv.symm.trans hJ.equiv
  let α : ↥(I : Set (Fin n)) → ZMod 2 := fun i ↦ μ i.1
  let β : ↥(J : Set (Fin n)) → ZMod 2 := fun j ↦ μ j.1
  have hcardI : Fintype.card ↥(I : Set (Fin n)) = n / 2 := (Fintype.card_coe I).trans hI_card
  have hcardJ : Fintype.card ↥(J : Set (Fin n)) = n / 2 := (Fintype.card_coe J).trans hJ_card
  have hwt : ∀ u : ↥(I : Set (Fin n)) → ZMod 2,
      hammingNorm (u + α) = hammingNorm (T u + β) := fun u ↦ by
    let c : C := hI.equiv.symm u
    have ha : (∏ i ∈ I, #(allowedSlice q (μ i) ((c : Fin n → ZMod 2) i))) =
        (q + 1) ^ (n / 2 - hammingNorm (u + α)) := by
      rw [← Finset.prod_coe_sort I]
      change (∏ i : ↥(I : Set (Fin n)), #(allowedSlice q (α i) ((c : Fin n → ZMod 2) i.1))) = _
      have hcongr : (∏ i : ↥(I : Set (Fin n)),
          #(allowedSlice q (α i) ((c : Fin n → ZMod 2) i.1))) =
          ∏ i : ↥(I : Set (Fin n)), #(allowedSlice q (α i) (u i)) :=
        Finset.prod_congr rfl fun i _ ↦ by
          have hi : (c : Fin n → ZMod 2) i.1 = u i := hI.equiv_symm_apply u i; rw [hi]
      rw [hcongr, prod_allowedSlice_eq_pow_sub_hammingNorm, hcardI]
    have hb : (∏ j ∈ J, #(allowedSlice q (μ j) ((c : Fin n → ZMod 2) j))) =
        (q + 1) ^ (n / 2 - hammingNorm (T u + β)) := by
      rw [← Finset.prod_coe_sort J]
      change (∏ j : ↥(J : Set (Fin n)), #(allowedSlice q (β j) ((c : Fin n → ZMod 2) j.1))) = _
      have hcongr : (∏ j : ↥(J : Set (Fin n)),
          #(allowedSlice q (β j) ((c : Fin n → ZMod 2) j.1))) =
          ∏ j : ↥(J : Set (Fin n)), #(allowedSlice q (β j) (T u j)) :=
        Finset.prod_congr rfl fun j _ ↦ by
          have hj : (c : Fin n → ZMod 2) j.1 = T u j := (hJ.equiv_apply c j).symm; rw [hj]
      rw [hcongr, prod_allowedSlice_eq_pow_sub_hammingNorm, hcardJ]
    have hsub := Nat.pow_right_injective (by omega) ((ha.symm.trans (hab c.1 c.2)).trans hb)
    have hle1 := (Finset.card_le_univ (Finset.univ.filter fun i ↦ (u + α) i ≠ 0)).trans_eq hcardI
    have hle2 := (Finset.card_le_univ (Finset.univ.filter fun j ↦ (T u + β) j ≠ 0)).trans_eq hcardJ
    change hammingNorm (u + α) ≤ n / 2 at hle1; change hammingNorm (T u + β) ≤ n / 2 at hle2
    omega
  obtain ⟨_, τ, hτ_mode, hτ_T⟩ := exists_equiv_of_hammingNorm_add_eq T α β hwt
  refine ⟨τ, hτ_mode, fun c ↦ ⟨fun hc ↦ ⟨fun i ↦ ?_, fun l hl ↦ (hL_zero l hl).2 c hc⟩, ?_⟩⟩
  · have h1 : T (hI.equiv ⟨c, hc⟩) (τ i) = c (τ i).1 := by
      change hJ.equiv (hI.equiv.symm (hI.equiv ⟨c, hc⟩)) (τ i) = c (τ i).1
      rw [LinearEquiv.symm_apply_apply]; exact hJ.equiv_apply ⟨c, hc⟩ (τ i)
    exact h1.symm.trans ((hτ_T (hI.equiv ⟨c, hc⟩) i).trans (hI.equiv_apply ⟨c, hc⟩ i))
  · rintro ⟨hpair, hzero⟩
    let c' : C := hI.equiv.symm fun i ↦ c i.1
    have hc'_pair : ∀ i : ↥(I : Set (Fin n)), (c' : Fin n → ZMod 2) (τ i).1 = c i.1 := fun i ↦
      (hJ.equiv_apply c' (τ i)).symm.trans (hτ_T (fun k ↦ c k.1) i)
    have heq : c = (c' : Fin n → ZMod 2) := by
      ext x; by_cases hxI : x ∈ I
      · exact (hI.equiv_symm_apply (fun i ↦ c i.1) ⟨x, hxI⟩).symm
      · by_cases hxJ : x ∈ J
        · let i := τ.symm ⟨x, hxJ⟩
          have hτi : (τ i).1 = x := congr_arg Subtype.val (τ.apply_symm_apply ⟨x, hxJ⟩)
          rw [← hτi, hc'_pair i, hpair i]
        · have hxL : x ∈ (I ∪ J)ᶜ := Finset.mem_compl.mpr (Finset.notMem_union.mpr ⟨hxI, hxJ⟩)
          rw [hzero x hxL, (hL_zero x hxL).2 c'.1 c'.2]
    exact heq ▸ c'.2

private lemma exists_paired_index_perm {n : ℕ} (μ : Fin n → ZMod 2)
    {I J : Finset (Fin n)} (hdisj : Disjoint I J)
    (hI_card : #I = n / 2) (hJ_card : #J = n / 2)
    (τ : ↥(I : Set (Fin n)) ≃ ↥(J : Set (Fin n))) :
    ∃ (t : ℕ) (_ : t ≤ n / 2) (eI : Fin (n / 2) ≃ ↥(I : Set (Fin n))) (e : Equiv.Perm (Fin n)),
      (∀ p : Fin (n / 2), (μ (eI p).1 = 1) ↔ p.val < t) ∧
      (∀ p : Fin (n / 2), e ⟨2 * p.val, by omega⟩ = (eI p).1) ∧
      (∀ p : Fin (n / 2), e ⟨2 * p.val + 1, by omega⟩ = (τ (eI p)).1) ∧
      (∀ idx : Fin n, 2 * (n / 2) ≤ idx.val → e idx ∈ (I ∪ J)ᶜ) ∧
      (∀ l ∈ (I ∪ J)ᶜ, ∃ idx : Fin n, 2 * (n / 2) ≤ idx.val ∧ e idx = l) := by
  classical
  let k := n / 2
  let I_odd := I.filter fun x ↦ μ x = 1
  let I_even := I.filter fun x ↦ ¬ μ x = 1
  let t := #I_odd
  have ht_add : t + #I_even = k :=
    (card_filter_add_card_filter_not_eq I (fun x ↦ μ x = 1)).trans hI_card
  have ht : t ≤ k := by omega
  have hcard_L : #((I ∪ J)ᶜ) = n - 2 * k := card_compl_union_eq hdisj hI_card hJ_card
  let e_odd : Fin t ≃ ↥I_odd := (Fintype.equivFinOfCardEq (Fintype.card_coe I_odd)).symm
  let e_even : Fin (k - t) ≃ ↥I_even :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe I_even).trans (by omega))).symm
  let eL : Fin (n - 2 * k) ≃ ↥((I ∪ J)ᶜ) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (I ∪ J)ᶜ).trans hcard_L)).symm
  let fI : Fin k → ↥(I : Set (Fin n)) := fun p ↦
    if hp : p.val < t then ⟨(e_odd ⟨p.val, hp⟩).1, (Finset.mem_filter.mp (e_odd ⟨p.val, hp⟩).2).1⟩
    else ⟨(e_even ⟨p.val - t, by omega⟩).1,
      (Finset.mem_filter.mp (e_even ⟨p.val - t, by omega⟩).2).1⟩
  have hfI_mode : ∀ p : Fin k, μ (fI p).1 = 1 ↔ p.val < t := fun p ↦ by
    dsimp only [fI]; split_ifs with hp
    · exact ⟨fun _ ↦ hp, fun _ ↦ (Finset.mem_filter.mp (e_odd ⟨p.val, hp⟩).2).2⟩
    · exact ⟨fun h1 ↦ absurd h1 (Finset.mem_filter.mp (e_even ⟨p.val - t, by omega⟩).2).2,
        fun hlt ↦ absurd hlt hp⟩
  have hfI_inj : Function.Injective fI := fun p₁ p₂ h ↦ by
    have hm : p₁.val < t ↔ p₂.val < t := by
      rw [← hfI_mode, ← hfI_mode, h]
    by_cases hp₁ : p₁.val < t
    · have hp₂ := hm.mp hp₁
      dsimp only [fI] at h; simp only [hp₁, hp₂, ↓reduceDIte, Subtype.mk.injEq] at h
      exact Fin.ext (Fin.mk.inj (e_odd.injective (Subtype.ext h)))
    · have hp₂ := mt hm.mpr hp₁
      dsimp only [fI] at h; simp only [hp₁, hp₂, ↓reduceDIte, Subtype.mk.injEq] at h
      have heq := Fin.mk.inj (e_even.injective (Subtype.ext h)); ext; omega
  have hcardI_eq : Fintype.card ↥(I : Set (Fin n)) = k := (Fintype.card_coe I).trans hI_card
  let eI : Fin k ≃ ↥(I : Set (Fin n)) := Equiv.ofBijective fI
    ((Fintype.bijective_iff_injective_and_card fI).mpr
      ⟨hfI_inj, by rw [Fintype.card_fin, hcardI_eq]⟩)
  let f : Fin n → Fin n := fun idx ↦
    if hlt : idx.val < 2 * k then
      if idx.val % 2 = 0 then (eI ⟨idx.val / 2, by omega⟩).1 else (τ (eI ⟨idx.val / 2, by omega⟩)).1
    else (eL ⟨idx.val - 2 * k, by omega⟩).1
  have hf_mem : ∀ idx : Fin n,
      (idx.val < 2 * k ∧ idx.val % 2 = 0 → f idx ∈ I) ∧
      (idx.val < 2 * k ∧ idx.val % 2 ≠ 0 → f idx ∈ J) ∧
      (¬ idx.val < 2 * k → f idx ∈ (I ∪ J)ᶜ) := fun idx ↦
    ⟨fun ⟨h1, h2⟩ ↦ by simp only [f, h1, h2, ↓reduceDIte, ↓reduceIte]; exact (eI _).2,
     fun ⟨h1, h2⟩ ↦ by simp only [f, h1, h2, ↓reduceDIte, ↓reduceIte]; exact (τ (eI _)).2,
     fun h1 ↦ by simp only [f, h1, ↓reduceDIte]; exact (eL _).2⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    by_cases ha : a.val < 2 * k
    · by_cases hb : b.val < 2 * k
      · by_cases ha2 : a.val % 2 = 0 <;> by_cases hb2 : b.val % 2 = 0
        · simp only [f, ha, hb, ha2, hb2, ↓reduceDIte, ↓reduceIte] at hab
          have hp := Fin.mk.inj (eI.injective (Subtype.ext hab)); ext; omega
        · exact absurd (hab ▸ (hf_mem b).2.1 ⟨hb, hb2⟩)
            (Finset.disjoint_left.mp hdisj ((hf_mem a).1 ⟨ha, ha2⟩))
        · exact absurd ((hf_mem a).2.1 ⟨ha, ha2⟩)
            (Finset.disjoint_left.mp hdisj (hab.symm ▸ (hf_mem b).1 ⟨hb, hb2⟩))
        · simp only [f, ha, hb, ha2, hb2, ↓reduceDIte, ↓reduceIte] at hab
          have hp := Fin.mk.inj (eI.injective (τ.injective (Subtype.ext hab))); ext; omega
      · exfalso; have hL_mem := Finset.mem_compl.mp (hab ▸ (hf_mem b).2.2 hb)
        by_cases ha2 : a.val % 2 = 0
        · exact hL_mem (Finset.mem_union_left J ((hf_mem a).1 ⟨ha, ha2⟩))
        · exact hL_mem (Finset.mem_union_right I ((hf_mem a).2.1 ⟨ha, ha2⟩))
    · by_cases hb : b.val < 2 * k
      · exfalso; have hL_mem := Finset.mem_compl.mp (hab.symm ▸ (hf_mem a).2.2 ha)
        by_cases hb2 : b.val % 2 = 0
        · exact hL_mem (Finset.mem_union_left J ((hf_mem b).1 ⟨hb, hb2⟩))
        · exact hL_mem (Finset.mem_union_right I ((hf_mem b).2.1 ⟨hb, hb2⟩))
      · simp only [f, ha, hb, ↓reduceDIte] at hab
        have hr := Fin.mk.inj (eL.injective (Subtype.ext hab)); ext; omega
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨t, ht, eI, e, hfI_mode, fun p ↦ ?_, fun p ↦ ?_, fun idx hidx ↦ ?_, fun l hl ↦ ?_⟩
  · change f ⟨2 * p.val, by omega⟩ = (eI p).1
    simp only [f, show 2 * p.val < 2 * k by omega, show (2 * p.val) % 2 = 0 by omega,
      ↓reduceDIte, ↓reduceIte]
    exact congr_arg (fun q ↦ (eI q).1) (Fin.ext (by dsimp; omega))
  · change f ⟨2 * p.val + 1, by omega⟩ = (τ (eI p)).1
    simp only [f, show 2 * p.val + 1 < 2 * k by omega, show (2 * p.val + 1) % 2 ≠ 0 by omega,
      ↓reduceDIte, ↓reduceIte]
    exact congr_arg (fun q ↦ (τ (eI q)).1) (Fin.ext (by dsimp; omega))
  · exact (hf_mem idx).2.2 (by omega)
  · let r := eL.symm ⟨l, hl⟩
    refine ⟨⟨2 * k + r.val, by omega⟩, by dsimp; omega, ?_⟩
    change f ⟨2 * k + r.val, by omega⟩ = l
    simp only [f, show ¬ 2 * k + r.val < 2 * k by omega, ↓reduceDIte]
    have hsub : (⟨2 * k + r.val - 2 * k, by omega⟩ : Fin (n - 2 * k)) = r :=
      Fin.ext (by dsimp; omega)
    rw [hsub]
    exact congr_arg Subtype.val (eL.apply_symm_apply ⟨l, hl⟩)

private lemma exists_perm_of_paired_structure {q n : ℕ} {𝒢 : Finset (Fin n → ℕ)}
    {μ : Fin n → ZMod 2} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {I J : Finset (Fin n)} (hdisj : Disjoint I J)
    (hI_card : #I = n / 2) (hJ_card : #J = n / 2)
    (hmem : ∀ x : Fin n → ℕ, x ∈ 𝒢 ↔
      parityVec x ∈ C ∧ ∀ i : Fin n, x i ∈ allowedSlice q (μ i) (parityVec x i))
    (hL_zero : ∀ l ∈ (I ∪ J)ᶜ, μ l = 0 ∧ ∀ c ∈ C, c l = 0)
    (τ : ↥(I : Set (Fin n)) ≃ ↥(J : Set (Fin n)))
    (hτ_mode : ∀ i : ↥(I : Set (Fin n)), μ (τ i).1 = μ i.1)
    (hC_iff : ∀ c : Fin n → ZMod 2, c ∈ C ↔
      (∀ i : ↥(I : Set (Fin n)), c (τ i).1 = c i.1) ∧ ∀ l ∈ (I ∪ J)ᶜ, c l = 0) :
    ∃ σ : Equiv.Perm (Fin n), ∃ t ≤ n / 2, 𝒢 = permuteCoords σ (oddExtremalFamily q n t) := by
  classical
  obtain ⟨t, ht, eI, e, hfI_mode, he0, he1, he_rem, he_surj⟩ :=
    exists_paired_index_perm μ hdisj hI_card hJ_card τ
  refine ⟨e.symm, t, ht, ?_⟩
  ext x; rw [mem_permuteCoords, Equiv.symm_symm, mem_oddExtremalFamily, hmem, hC_iff]
  have hx_iff :
      ((∀ i : ↥(I : Set (Fin n)), parityVec x (τ i).1 = parityVec x i.1) ∧
        ∀ l ∈ (I ∪ J)ᶜ, parityVec x l = 0) ∧
      (∀ idx : Fin n, x idx ∈ allowedSlice q (μ idx) (parityVec x idx)) ↔
      (∀ i : ↥(I : Set (Fin n)),
        if μ i.1 = 1 then (x i.1, x (τ i).1) ∈ pairFamilyA q
        else (x i.1, x (τ i).1) ∈ pairFamilyB q) ∧
      ∀ l ∈ (I ∪ J)ᶜ, x l ∈ evenMults q := by
    constructor
    · rintro ⟨⟨hpair, hzero⟩, hslice⟩
      refine ⟨fun i ↦ ?_, fun l hl ↦
        (slice_single_mode_zero_iff l).mp ⟨(hL_zero l hl).1 ▸ hslice l, hzero l hl⟩⟩
      rcases zmod2_eq_zero_or_one (μ i.1) with hμ0 | hμ1
      · have hμτ : μ (τ i).1 = 0 := (hτ_mode i).trans hμ0
        simp only [hμ0, zero_ne_one, ↓reduceIte]
        exact (slice_pair_mode_zero_iff i.1 (τ i).1).mp
          ⟨hμ0 ▸ hslice i.1, hμτ ▸ hslice (τ i).1, hpair i⟩
      · have hμτ : μ (τ i).1 = 1 := (hτ_mode i).trans hμ1
        simp only [hμ1, ↓reduceIte]
        exact (slice_pair_mode_one_iff i.1 (τ i).1).mp
          ⟨hμ1 ▸ hslice i.1, hμτ ▸ hslice (τ i).1, hpair i⟩
    · rintro ⟨hpairs, hevenL⟩
      have hIJ : ∀ i : ↥(I : Set (Fin n)),
          x i.1 ∈ allowedSlice q (μ i.1) (parityVec x i.1) ∧
          x (τ i).1 ∈ allowedSlice q (μ (τ i).1) (parityVec x (τ i).1) ∧
          parityVec x (τ i).1 = parityVec x i.1 := fun i ↦ by
        have hp := hpairs i
        rcases zmod2_eq_zero_or_one (μ i.1) with hμ0 | hμ1
        · simp only [hμ0, zero_ne_one, ↓reduceIte] at hp; rw [hτ_mode i, hμ0]
          exact (slice_pair_mode_zero_iff i.1 (τ i).1).mpr hp
        · simp only [hμ1, ↓reduceIte] at hp; rw [hτ_mode i, hμ1]
          exact (slice_pair_mode_one_iff i.1 (τ i).1).mpr hp
      refine ⟨⟨fun i ↦ (hIJ i).2.2,
        fun l hl ↦ ((slice_single_mode_zero_iff l).mpr (hevenL l hl)).2⟩, fun idx ↦ ?_⟩
      by_cases hI_idx : idx ∈ I
      · exact (hIJ ⟨idx, hI_idx⟩).1
      · by_cases hJ_idx : idx ∈ J
        · let i := τ.symm ⟨idx, hJ_idx⟩
          have hτi : (τ i).1 = idx := congr_arg Subtype.val (τ.apply_symm_apply ⟨idx, hJ_idx⟩)
          exact hτi ▸ (hIJ i).2.1
        · have hL_idx : idx ∈ (I ∪ J)ᶜ :=
            Finset.mem_compl.mpr (Finset.notMem_union.mpr ⟨hI_idx, hJ_idx⟩)
          rw [(hL_zero idx hL_idx).1]
          exact ((slice_single_mode_zero_iff idx).mpr (hevenL idx hL_idx)).1
  rw [hx_iff]
  have hpair_p : ∀ p : Fin (n / 2),
      (if μ (eI p).1 = 1 then (x (eI p).1, x (τ (eI p)).1) ∈ pairFamilyA q
        else (x (eI p).1, x (τ (eI p)).1) ∈ pairFamilyB q) ↔
      (if p.val < t then ((x ∘ e) ⟨2 * p.val, by omega⟩, (x ∘ e) ⟨2 * p.val + 1, by omega⟩) ∈
          pairFamilyA q
        else ((x ∘ e) ⟨2 * p.val, by omega⟩, (x ∘ e) ⟨2 * p.val + 1, by omega⟩) ∈
          pairFamilyB q) := fun p ↦ by
    simp only [Function.comp_apply, he0 p, he1 p]
    by_cases hpt : p.val < t <;>
      [simp only [hpt, (hfI_mode p).mpr hpt, ↓reduceIte];
       simp only [hpt, mt (hfI_mode p).mp hpt, ↓reduceIte]]
  refine and_congr ⟨fun hi p ↦ (hpair_p p).mp (hi (eI p)), fun hp i ↦ ?_⟩
    ⟨fun hL idx hidx ↦ hL (e idx) (he_rem idx hidx), fun hrem l hl ↦ ?_⟩
  · have h := (hpair_p (eI.symm i)).mpr (hp (eI.symm i))
    rwa [eI.apply_symm_apply] at h
  · obtain ⟨idx, hidx, rfl⟩ := he_surj l hl
    exact hrem idx hidx

private lemma permuteCoords_oddExtremalFamily_props {q n t : ℕ} (ht : t ≤ n / 2)
    (σ : Equiv.Perm (Fin n)) :
    IsMultisetEventown (2 * q + 1) (permuteCoords σ (oddExtremalFamily q n t)) ∧
    (∀ i : Fin n,
      (∀ x ∈ permuteCoords σ (oddExtremalFamily q n t), x i ∈ allowedEven q) ∨
      (∀ x ∈ permuteCoords σ (oddExtremalFamily q n t), x i ∈ allowedOdd q)) ∧
    #(permuteCoords σ (oddExtremalFamily q n t)) =
      (q + 1) ^ (n - 2 * (n / 2)) * (1 + (q + 1) ^ 2) ^ (n / 2) := by
  refine ⟨(isMultisetEventown_oddExtremalFamily ht).permuteCoords σ, fun i ↦ ?_, ?_⟩
  · refine (forall_mem_allowedEven_or_allowedOdd_oddExtremalFamily q n t (σ i)).imp
      (fun h x hx ↦ ?_) (fun h x hx ↦ ?_)
    · simpa using h (x ∘ σ.symm) (mem_permuteCoords.mp hx)
    · simpa using h (x ∘ σ.symm) (mem_permuteCoords.mp hx)
  · rw [card_permuteCoords, card_oddExtremalFamily ht, add_comm ((q + 1) ^ 2) 1]

/-- For `1 ≤ q` ($m = 2q + 1 \ge 3$), a `(2 * q + 1)`-bounded multiset Eventown family `𝒢` on
`Fin n` whose coordinate multiplicities lie in either `allowedEven q` or `allowedOdd q` in each
coordinate attains the upper bound `(q + 1) ^ (n - 2 * (n / 2)) * (1 + (q + 1) ^ 2) ^ (n / 2)` if
and only if `𝒢 = permuteCoords σ (oddExtremalFamily q n t)` for some coordinate permutation `σ` and
some `t ≤ n / 2`. -/
theorem eq_permuteCoords_oddExtremalFamily_iff {q n : ℕ} (hq : 1 ≤ q)
    {𝒢 : Finset (Fin n → ℕ)} (h𝒢 : IsMultisetEventown (2 * q + 1) 𝒢)
    (hallow : ∀ i : Fin n, (∀ x ∈ 𝒢, x i ∈ allowedEven q) ∨ (∀ x ∈ 𝒢, x i ∈ allowedOdd q)) :
    #𝒢 = (q + 1) ^ (n - 2 * (n / 2)) * (1 + (q + 1) ^ 2) ^ (n / 2) ↔
      ∃ σ : Equiv.Perm (Fin n), ∃ t ≤ n / 2, 𝒢 = permuteCoords σ (oddExtremalFamily q n t) := by
  classical
  refine ⟨fun hcard ↦ ?_, ?_⟩
  · obtain ⟨μ, hμ⟩ := exists_mode_of_allowed hallow
    let C : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      Submodule.span (ZMod 2) (parityVec '' (𝒢 : Set (Fin n → ℕ)))
    have hC : C.IsSelfOrthogonal := isSelfOrthogonal_span_parityVec h𝒢 hμ
    let d := Module.finrank (ZMod 2) C
    have h2d : 2 * d ≤ n := by simpa [d] using hC.two_mul_finrank_le_card
    have hd_le : d ≤ n / 2 := by omega
    obtain ⟨I, J, hdisj, hI_card, hJ_card, hI, hJ⟩ := exists_disjoint_finset_isInformationSet hC
    have hPC : ∀ x ∈ 𝒢, parityVec x ∈ C := fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩
    have hle_d := card_le_at_dim hμ hPC hdisj hI_card hJ_card hI hJ
    have hpow_eq := le_antisymm (pow_step_le q n d hd_le) (hcard ▸ hle_d)
    have hd_eq : d = n / 2 := eq_div_two_of_pow_step_eq hd_le hpow_eq
    have hI_k : #I = n / 2 := hI_card.trans hd_eq
    have hJ_k : #J = n / 2 := hJ_card.trans hd_eq
    obtain ⟨hab, hrem, hmem⟩ :=
      extract_equalities_at_max hμ hPC hdisj hI_k hJ_k hI hJ hcard
    have hL_zero := unpaired_mode_and_code_eq_zero hq hdisj hI_k hJ_k hrem
    obtain ⟨τ, hτ_mode, hC_iff⟩ :=
      exists_coord_pairing_of_slice_eq hq hI_k hJ_k hI hJ hab hL_zero
    exact exists_perm_of_paired_structure hdisj hI_k hJ_k hmem hL_zero τ hτ_mode hC_iff
  · rintro ⟨σ, t, ht, rfl⟩
    exact (permuteCoords_oddExtremalFamily_props ht σ).2.2

/-- Combined characterization of maximum-size coordinate-restricted `(2 * q + 1)`-bounded multiset
Eventown families on `Fin n` for `1 ≤ q`: a family `𝒢` is `(2 * q + 1)`-bounded Eventown, restricts
each coordinate to `allowedEven q` or `allowedOdd q`, and has cardinality
`(q + 1) ^ (n - 2 * (n / 2)) * (1 + (q + 1) ^ 2) ^ (n / 2)` if and only if
`𝒢 = permuteCoords σ (oddExtremalFamily q n t)` for some `σ : Equiv.Perm (Fin n)` and
`t ≤ n / 2`. -/
theorem isMultisetEventown_allowed_and_card_eq_iff {q n : ℕ} (hq : 1 ≤ q)
    {𝒢 : Finset (Fin n → ℕ)} :
    (IsMultisetEventown (2 * q + 1) 𝒢 ∧
      (∀ i : Fin n, (∀ x ∈ 𝒢, x i ∈ allowedEven q) ∨ (∀ x ∈ 𝒢, x i ∈ allowedOdd q)) ∧
      #𝒢 = (q + 1) ^ (n - 2 * (n / 2)) * (1 + (q + 1) ^ 2) ^ (n / 2)) ↔
      ∃ σ : Equiv.Perm (Fin n), ∃ t ≤ n / 2, 𝒢 = permuteCoords σ (oddExtremalFamily q n t) := by
  refine ⟨fun ⟨h𝒢, hallow, hcard⟩ ↦
    (eq_permuteCoords_oddExtremalFamily_iff hq h𝒢 hallow).mp hcard, ?_⟩
  rintro ⟨σ, t, ht, rfl⟩
  exact permuteCoords_oddExtremalFamily_props ht σ

end CoreProof

end Papers.arxiv_2610_21636

end
