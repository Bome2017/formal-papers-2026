module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Aksenov, Eve Bodnia, Michael H.
   Freedman, Michael Mulligan, "Compression is all you need: Modeling Mathematics",
   arXiv:2603.20396 (v1), https://arxiv.org/abs/2603.20396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2603_20396.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum

/-!
# Polynomial Macro Density Gives Linear Expansion in Free Monoids

This module formalizes the free ball cardinality formula (Section 2), Theorem 4, and Remark 3 of
*Compression is all you need: Modeling Mathematics* (`arXiv:2603.20396v1`):

- **Free sphere and ball cardinalities**: `(freeSphere n r).ncard = n ^ r`,
  `(freeBall n r).ncard = ∑ k ∈ Finset.range (r + 1), n ^ k`, and
  `((freeBall n r).ncard : ℝ) = ((n : ℝ) ^ (r + 1) - 1) / ((n : ℝ) - 1)` for `n ≥ 2`.
- **Positive composition count**: the number of compositions `(l_1, ..., l_k)` of `m ≥ 1` into
  `k ≥ 1` positive integer parts is `Nat.choose (m - 1) (k - 1)`.
- **AM-GM product bound**: if `∑ i : Fin k, l i = m` with `1 ≤ k`, then
  `(∏ i, (l i : ℝ)) ≤ ((m : ℝ) / k) ^ k`.
- **Linear expansion for polynomial macro density (`free_polynomial_linear_expansion`)**:
  for `n ≥ 2`, `c > 0`, and `p ≥ 0`, if `M ⊆ F_n` contains at most `c * l ^ p` words of each
  primitive length `l ≥ 2`, then there exists an integer `d ≥ 3` satisfying
  `(n : ℝ) ^ d > 4 * Real.exp 1 * (n + c) * (d : ℝ) ^ (p + 1)`, and for every such `d` and
  every `s ≥ 1`, `freeExpansion n M s` is a natural number `fVal < d * s`.
- **Constant density specialization (`free_constant_density_linear_expansion`)**: the `p = 0`
  case of Remark 3, where `n ^ d > 4 * e * (n + c) * d` implies `freeExpansion n M s < d * s`.

All proofs are formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_20396.freeSphere_finite`
- `Papers.arxiv_2603_20396.freeSphere_ncard`
- `Papers.arxiv_2603_20396.freeBall_ncard_eq_sum`
- `Papers.arxiv_2603_20396.freeBall_ncard`
- `Papers.arxiv_2603_20396.posCompositions_ncard`
- `Papers.arxiv_2603_20396.prod_le_div_pow`
- `Papers.arxiv_2603_20396.free_polynomial_linear_expansion`
- `Papers.arxiv_2603_20396.free_constant_density_linear_expansion`

## Source correspondence

- Section 2 (`\label{monoid_models_section}`, `arxiv_version.tex:355`):
  `freeBall_ncard_eq_sum`, `freeBall_ncard`.
- Theorem 4 (`\label{thm:free-polynomial}`, `arxiv_version.tex:547-608`):
  `freeSphere_ncard`, `posCompositions_ncard`, `prod_le_div_pow`,
  `free_polynomial_linear_expansion`.
- Remark 3 (`arxiv_version.tex:610-612`): `free_constant_density_linear_expansion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_20396

/-! ### 1. Sphere Cardinality in `F_n` -/

private def wordOfFin (n r : ℕ) (f : Fin r → Fin n) : FreeMonoid (Fin n) :=
  FreeMonoid.ofList (List.ofFn f)

private theorem wordOfFin_injective (n r : ℕ) : Function.Injective (wordOfFin n r) := by
  intro f g h
  apply List.ofFn_injective
  exact congrArg FreeMonoid.toList h

private theorem range_wordOfFin (n r : ℕ) :
    Set.range (wordOfFin n r) = freeSphere n r := by
  ext w
  simp only [Set.mem_range, mem_freeSphere_iff, freeLength_def, wordOfFin]
  constructor
  · rintro ⟨f, rfl⟩
    simp
  · intro hw
    refine ⟨fun i ↦ w.toList[i.1]'(by omega), ?_⟩
    ext1
    apply List.ext_getElem
    · simp [hw]
    · intro i hi₁ hi₂
      simp

/-- Every primitive sphere `freeSphere n r` in `F_n` is finite. -/
theorem freeSphere_finite (n r : ℕ) : (freeSphere n r).Finite := by
  rw [← range_wordOfFin]
  exact Set.finite_range _

/-- The primitive sphere `freeSphere n r` in `F_n` has cardinality `n ^ r`. -/
theorem freeSphere_ncard (n r : ℕ) : (freeSphere n r).ncard = n ^ r := by
  rw [← range_wordOfFin, Set.ncard_range_of_injective (wordOfFin_injective n r),
    Nat.card_fun, Nat.card_fin, Nat.card_fin]

private theorem finset_biUnion_ncard {α β : Type*} (s : Finset α) (f : α → Set β)
    (hf : ∀ a ∈ s, (f a).Finite) (hdisj : (↑s : Set α).PairwiseDisjoint f) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_a : Disjoint (f a) (⋃ b ∈ s, f b) := by
      rw [Set.disjoint_iUnion_right]
      intro b
      rw [Set.disjoint_iUnion_right]
      intro hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (ne_of_mem_of_not_mem hb ha).symm
    have hfin_s : (⋃ b ∈ s, f b).Finite :=
      (Finset.finite_toSet s).biUnion fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      Set.ncard_union_eq hdisj_a (hf a (Finset.mem_insert_self a s)) hfin_s,
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

/-- The primitive ball `freeBall n r` in `F_n` has cardinality
`∑ k ∈ Finset.range (r + 1), n ^ k`. -/
theorem freeBall_ncard_eq_sum (n r : ℕ) :
    (freeBall n r).ncard = ∑ k ∈ Finset.range (r + 1), n ^ k := by
  have hball : freeBall n r = ⋃ k ∈ Finset.range (r + 1), freeSphere n k := by
    ext w
    simp only [mem_freeBall_iff, Set.mem_iUnion, Finset.mem_range, mem_freeSphere_iff,
      Nat.lt_succ_iff, exists_prop, exists_eq_right']
  have hdisj :
      (↑(Finset.range (r + 1)) : Set ℕ).PairwiseDisjoint (freeSphere n) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw₁ hw₂
    rw [mem_freeSphere_iff] at hw₁ hw₂
    exact hne (hw₁.symm.trans hw₂)
  rw [hball, finset_biUnion_ncard _ _ (fun k _ ↦ freeSphere_finite n k) hdisj]
  simp [freeSphere_ncard]

/-- Geometric-series cardinality formula for the primitive ball `freeBall n r` in `F_n`
when `2 ≤ n`: `|(freeBall n r)| = (n ^ (r + 1) - 1) / (n - 1)`. -/
theorem freeBall_ncard {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ((freeBall n r).ncard : ℝ) = ((n : ℝ) ^ (r + 1) - 1) / ((n : ℝ) - 1) := by
  rw [freeBall_ncard_eq_sum, Nat.cast_sum]
  simp only [Nat.cast_pow]
  refine geom_sum_eq ?_ (r + 1)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  linarith

/-! ### 2. Positive Compositions and AM-GM Product Inequality -/

private def posCompositions (m k : ℕ) : Set (Fin k → ℕ) :=
  {l | (∀ i, 1 ≤ l i) ∧ ∑ i, l i = m}

private theorem posCompositions_succ_succ (m' k' : ℕ) :
    posCompositions (m' + 1) (k' + 2) =
      ⋃ x ∈ Finset.Icc 1 m',
        Set.image (fun l' : Fin (k' + 1) → ℕ ↦ @Fin.cons (k' + 1) (fun _ ↦ ℕ) x l')
          (posCompositions (m' + 1 - x) (k' + 1)) := by
  ext l
  simp only [posCompositions, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc,
    Set.mem_image, exists_prop]
  constructor
  · rintro ⟨hpos, hsum⟩
    have hx1 : 1 ≤ l 0 := hpos 0
    have htail_pos : ∀ i : Fin (k' + 1), 1 ≤ Fin.tail l i := fun i ↦ hpos i.succ
    rw [Fin.sum_univ_succ] at hsum
    have htail_ge : k' + 1 ≤ ∑ i : Fin (k' + 1), l i.succ := by
      calc
        k' + 1 = ∑ _i : Fin (k' + 1), 1 := by simp
        _ ≤ ∑ i : Fin (k' + 1), l i.succ := Finset.sum_le_sum fun i _ ↦ hpos i.succ
    refine ⟨l 0, ⟨hx1, by omega⟩, Fin.tail l, ⟨htail_pos, ?_⟩, Fin.cons_self_tail l⟩
    change ∑ i : Fin (k' + 1), l i.succ = m' + 1 - l 0
    omega
  · rintro ⟨x, ⟨hx1, hxm⟩, l', ⟨hl'_pos, hl'_sum⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hx1
      · intro j
        simpa using hl'_pos j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hl'_sum]
      omega

private theorem posCompositions_finite : ∀ (k m : ℕ), (posCompositions m k).Finite
  | 0, m => Set.Subsingleton.finite fun _ _ _ _ ↦ funext fun i ↦ Fin.elim0 i
  | 1, m => by
    refine Set.Subsingleton.finite fun l₁ hl₁ l₂ hl₂ ↦ funext fun i ↦ ?_
    fin_cases i
    have h1 : l₁ 0 = m := by simpa using hl₁.2
    have h2 : l₂ 0 = m := by simpa using hl₂.2
    exact h1.trans h2.symm
  | k' + 2, 0 => by
    have hempty : posCompositions 0 (k' + 2) = ∅ := by
      ext l
      simp only [posCompositions, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hpos _
      have h0 := hpos 0
      have hle : l 0 ≤ ∑ i : Fin (k' + 2), l i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
      omega
    simp [hempty]
  | k' + 2, m' + 1 => by
    rw [posCompositions_succ_succ]
    refine (Finset.finite_toSet _).biUnion fun x _ ↦ ?_
    exact (posCompositions_finite (k' + 1) (m' + 1 - x)).image _

private theorem posCompositions_ncard_succ :
    ∀ (k' m' : ℕ), (posCompositions (m' + 1) (k' + 1)).ncard = Nat.choose m' k'
  | 0, m' => by
    have heq : posCompositions (m' + 1) 1 = {fun _ ↦ m' + 1} := by
      ext l
      simp only [posCompositions, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hsum⟩
        ext i
        fin_cases i
        simpa using hsum
      · rintro rfl
        simp
    simp [heq]
  | k' + 1, m' => by
    rw [posCompositions_succ_succ]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 m') : Set ℕ)
        (fun x ↦ Set.image (fun l' : Fin (k' + 1) → ℕ ↦ @Fin.cons (k' + 1) (fun _ ↦ ℕ) x l')
          (posCompositions (m' + 1 - x) (k' + 1))) := by
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro _ ⟨lx, _, rfl⟩ ⟨ly, _, heq⟩
      exact hxy (congrFun heq.symm 0)
    rw [finset_biUnion_ncard _ _
      (fun x _ ↦ (posCompositions_finite (k' + 1) (m' + 1 - x)).image _) hdisj]
    have hterm : ∀ x ∈ Finset.Icc 1 m',
        (Set.image (fun l' : Fin (k' + 1) → ℕ ↦ @Fin.cons (k' + 1) (fun _ ↦ ℕ) x l')
          (posCompositions (m' + 1 - x) (k' + 1))).ncard =
          Nat.choose (m' - x) k' := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      have hinj : Function.Injective
          (fun l' : Fin (k' + 1) → ℕ ↦ @Fin.cons (k' + 1) (fun _ ↦ ℕ) x l') := by
        intro l₁ l₂ h
        ext i
        simpa using congrFun h i.succ
      rw [Set.ncard_image_of_injective _ hinj]
      have hsub : m' + 1 - x = (m' - x) + 1 := by omega
      rw [hsub, posCompositions_ncard_succ k' (m' - x)]
    rw [Finset.sum_congr rfl hterm]
    have hreindex :
        ∑ x ∈ Finset.Icc 1 m', Nat.choose (m' - x) k' =
          ∑ r ∈ Finset.range m', Nat.choose r k' := by
      refine Finset.sum_nbij' (fun x ↦ m' - x) (fun r ↦ m' - r) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_Icc] at hx
        rw [Finset.mem_range]
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_Icc]
        omega
      · intro x hx
        rw [Finset.mem_Icc] at hx
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        omega
      · intro _ _
        rfl
    rw [hreindex]
    clear hdisj hterm hreindex
    induction m' with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- The number of compositions of `m ≥ 1` into `k ≥ 1` positive integer parts is
`Nat.choose (m - 1) (k - 1)`. -/
theorem posCompositions_ncard {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ({l : Fin k → ℕ | (∀ i, 1 ≤ l i) ∧ ∑ i, l i = m}).ncard = Nat.choose (m - 1) (k - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa [posCompositions] using posCompositions_ncard_succ k' m'

/-- AM-GM product inequality: if `∑ i : Fin k, l i = m` with `1 ≤ k`, then
`(∏ i, (l i : ℝ)) ≤ ((m : ℝ) / k) ^ k`. -/
theorem prod_le_div_pow {k : ℕ} (hk : 1 ≤ k) (l : Fin k → ℕ) (m : ℕ)
    (hsum : ∑ i, l i = m) :
    (∏ i, (l i : ℝ)) ≤ ((m : ℝ) / k) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have h_amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin k ↦ (1 : ℝ) / k) (fun i ↦ (l i : ℝ))
    (fun _ _ ↦ by positivity)
    (by simp [hk_ne])
    (fun _ _ ↦ Nat.cast_nonneg _)
  have h_arith : ∑ i : Fin k, ((1 : ℝ) / k) * (l i : ℝ) = (m : ℝ) / k := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, hsum]
    ring
  rw [h_arith] at h_amgm
  have hpow :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      h_amgm k
  have hprod_pow : (∏ i : Fin k, (l i : ℝ) ^ ((1 : ℝ) / k)) ^ k = ∏ i : Fin k, (l i : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), one_div_mul_cancel hk_ne, Real.rpow_one]
  rwa [hprod_pow] at hpow

/-! ### 3. Counting Representations of Words in `S_{ds}` -/

private def augSphere (n : ℕ) (M : Set (FreeMonoid (Fin n))) (l : ℕ) :
    Set (FreeMonoid (Fin n)) :=
  freeAugSet n M ∩ freeSphere n l

private theorem augSphere_finite (n : ℕ) (M : Set (FreeMonoid (Fin n))) (l : ℕ) :
    (augSphere n M l).Finite :=
  (freeSphere_finite n l).subset Set.inter_subset_right

private theorem augSphere_ncard_le {n : ℕ} {M : Set (FreeMonoid (Fin n))} {c p : ℝ}
    (hc : 0 < c)
    (hM : ∀ l ≥ 2, ((M ∩ freeSphere n l).ncard : ℝ) ≤ c * (l : ℝ) ^ p)
    {l : ℕ} (hl : 1 ≤ l) :
    ((augSphere n M l).ncard : ℝ) ≤ (n + c) * (l : ℝ) ^ p := by
  by_cases hl1 : l = 1
  · subst hl1
    have hsub : augSphere n M 1 ⊆ freeSphere n 1 := Set.inter_subset_right
    have hncard : (augSphere n M 1).ncard ≤ n := by
      calc
        (augSphere n M 1).ncard ≤ (freeSphere n 1).ncard :=
          Set.ncard_le_ncard hsub (freeSphere_finite n 1)
        _ = n ^ 1 := freeSphere_ncard n 1
        _ = n := pow_one n
    have hcast : ((augSphere n M 1).ncard : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hncard
    have hlp : (1 : ℝ) ^ p = 1 := Real.one_rpow p
    simp only [Nat.cast_one, hlp, mul_one]
    linarith
  · have hl2 : 2 ≤ l := by omega
    have hdisj : Disjoint (freeGenSet n) (freeSphere n l) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ hw
      rw [mem_freeSphere_iff, freeLength_freeGen] at hw
      omega
    have heq : augSphere n M l = M ∩ freeSphere n l := by
      rw [augSphere, freeAugSet_def, Set.union_inter_distrib_right,
        Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.empty_union]
    rw [heq]
    have hlp_nonneg : 0 ≤ (l : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg l) p
    calc
      ((M ∩ freeSphere n l).ncard : ℝ) ≤ c * (l : ℝ) ^ p := hM l hl2
      _ ≤ (n + c) * (l : ℝ) ^ p := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

private theorem exists_nonempty_aug_rep {n : ℕ} {M : Set (FreeMonoid (Fin n))} {s : ℕ}
    {w : FreeMonoid (Fin n)} (hw : w ∈ freeAugBall n M s) (hw_ne : w ≠ 1) :
    ∃ (k : ℕ) (l : Fin k → ℕ) (f : Fin k → FreeMonoid (Fin n)),
      1 ≤ k ∧ k ≤ s ∧ l ∈ posCompositions (freeLength w) k ∧
      (∀ i, f i ∈ augSphere n M (l i)) ∧ (List.ofFn f).prod = w := by
  classical
  rw [mem_freeAugBall_iff] at hw
  obtain ⟨ys₀, hys₀_mem, hys₀_prod, hys₀_len⟩ := hw
  let ys := ys₀.filter (fun y ↦ decide (y ≠ 1))
  have hys_mem : ∀ y ∈ ys, y ∈ freeAugSet n M := fun y hy ↦
    hys₀_mem y (List.mem_of_mem_filter hy)
  have hys_ne : ∀ y ∈ ys, y ≠ 1 := fun y hy ↦
    of_decide_eq_true (List.mem_filter.mp hy).2
  have hys_prod : ys.prod = w := by
    have hfilt : ∀ xs : List (FreeMonoid (Fin n)),
        (xs.filter (fun y ↦ decide (y ≠ 1))).prod = xs.prod := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a t ih =>
        by_cases ha : a = 1
        · subst ha
          rw [List.filter_cons_of_neg (by simp), ih]
          simp
        · rw [List.filter_cons_of_pos (by simp [ha]), List.prod_cons, ih]
          simp
    exact (hfilt ys₀).trans hys₀_prod
  have hys_len_le : ys.length ≤ s := (List.length_filter_le _ _).trans hys₀_len
  have hys_len_pos : 1 ≤ ys.length := by
    by_contra h0
    have hnil : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, List.prod_nil] at hys_prod
    exact hw_ne hys_prod.symm
  let k := ys.length
  let f : Fin k → FreeMonoid (Fin n) := fun i ↦ ys[i.1]
  let l : Fin k → ℕ := fun i ↦ freeLength (f i)
  refine ⟨k, l, f, hys_len_pos, hys_len_le, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    have hne : f i ≠ 1 := hys_ne (f i) (List.getElem_mem _)
    have h0 : freeLength (f i) ≠ 0 := mt freeLength_eq_zero_iff.mp hne
    exact Nat.pos_of_ne_zero h0
  · have hlen_sum : ∑ i : Fin k, freeLength (f i) = (ys.map freeLength).sum := by
      rw [← Fin.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp [k]
      · intro i hi₁ hi₂
        simp [f]
    rw [hlen_sum, ← freeLength_list_prod, hys_prod]
  · intro i
    exact ⟨hys_mem (f i) (List.getElem_mem _), rfl⟩
  · have hofFn : List.ofFn f = ys := List.ofFn_getElem (xs := ys)
    rw [hofFn, hys_prod]

private theorem finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    ∏ i ∈ s, (f i) ^ p = (∏ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem sphere_inter_augBall_ncard_le {n d s : ℕ} {M : Set (FreeMonoid (Fin n))}
    {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hd : 3 ≤ d) (hs : 1 ≤ s)
    (hM : ∀ l ≥ 2, ((M ∩ freeSphere n l).ncard : ℝ) ≤ c * (l : ℝ) ^ p) :
    ((freeSphere n (d * s) ∩ freeAugBall n M s).ncard : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 s,
        ((d * s - 1).choose (k - 1) : ℝ) *
          ((n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k))) := by
  let idxType := Σ k : ℕ, Σ l : Fin k → ℕ, (Fin k → FreeMonoid (Fin n))
  let F : Finset idxType :=
    (Finset.Icc 1 s).sigma fun k ↦
      (posCompositions_finite k (d * s)).toFinset.sigma fun l ↦
        Fintype.piFinset fun i ↦ (augSphere_finite n M (l i)).toFinset
  let eval : idxType → FreeMonoid (Fin n) := fun x ↦ (List.ofFn x.2.2).prod
  have hsub : freeSphere n (d * s) ∩ freeAugBall n M s ⊆ Set.image eval (↑F : Set idxType) := by
    intro w ⟨hw_sph, hw_ball⟩
    have hw_ne : w ≠ 1 := by
      intro h1
      rw [mem_freeSphere_iff, h1, freeLength_one] at hw_sph
      nlinarith
    obtain ⟨k, l, f, hk1, hks, hl_comp, hf_mem, hf_prod⟩ :=
      exists_nonempty_aug_rep hw_ball hw_ne
    rw [mem_freeSphere_iff] at hw_sph
    rw [hw_sph] at hl_comp
    refine ⟨⟨k, l, f⟩, ?_, hf_prod⟩
    dsimp only [F]
    rw [Finset.mem_coe, Finset.mem_sigma]
    refine ⟨Finset.mem_Icc.mpr ⟨hk1, hks⟩, ?_⟩
    rw [Finset.mem_sigma]
    refine ⟨(Set.Finite.mem_toFinset _).mpr hl_comp, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact (Set.Finite.mem_toFinset _).mpr (hf_mem i)
  have hncard_le : (freeSphere n (d * s) ∩ freeAugBall n M s).ncard ≤ F.card := by
    calc
      (freeSphere n (d * s) ∩ freeAugBall n M s).ncard
        ≤ (Set.image eval (↑F : Set idxType)).ncard :=
          Set.ncard_le_ncard hsub ((Finset.finite_toSet F).image eval)
      _ ≤ (↑F : Set idxType).ncard := Set.ncard_image_le (Finset.finite_toSet F)
      _ = F.card := Set.ncard_coe_finset F
  have hF_card : (F.card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 s,
        ((d * s - 1).choose (k - 1) : ℝ) *
          ((n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k))) := by
    dsimp only [F]
    rw [Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.card_sigma, Nat.cast_sum]
    have hcomp_bound : ∀ l ∈ (posCompositions_finite k (d * s)).toFinset,
        ((Fintype.piFinset fun i ↦ (augSphere_finite n M (l i)).toFinset).card : ℝ) ≤
          (n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k)) := by
      intro l hl
      rw [Set.Finite.mem_toFinset] at hl
      rw [Fintype.card_piFinset, Nat.cast_prod]
      have hprod1 :
          ∏ i : Fin k, (((augSphere_finite n M (l i)).toFinset.card : ℝ)) ≤
            ∏ i : Fin k, ((n + c) * (l i : ℝ) ^ p) := by
        gcongr with i _
        rw [← Set.ncard_eq_toFinset_card _ (augSphere_finite n M (l i))]
        exact augSphere_ncard_le hc hM (hl.1 i)
      have hprod2 :
          ∏ i : Fin k, ((n + c) * (l i : ℝ) ^ p) =
            (n + c) ^ k * (∏ i : Fin k, (l i : ℝ)) ^ p := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          finset_prod_rpow_eq _ _ (fun _ _ ↦ Nat.cast_nonneg _)]
      have hprod3 :
          (∏ i : Fin k, (l i : ℝ)) ^ p ≤ (((d * s : ℝ) / k) ^ k) ^ p := by
        refine Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) ?_ hp
        simpa [Nat.cast_mul] using prod_le_div_pow hk.1 l (d * s) hl.2
      have hrpow : (((d * s : ℝ) / k) ^ k) ^ p = ((d * s : ℝ) / k) ^ (p * k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) p]
      calc
        ∏ i : Fin k, (((augSphere_finite n M (l i)).toFinset.card : ℝ))
          ≤ (n + c) ^ k * (∏ i : Fin k, (l i : ℝ)) ^ p := hprod1.trans_eq hprod2
        _ ≤ (n + c) ^ k * (((d * s : ℝ) / k) ^ k) ^ p := by gcongr
        _ = (n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k)) := by rw [hrpow]
    calc
      ∑ l ∈ (posCompositions_finite k (d * s)).toFinset,
          ((Fintype.piFinset fun i ↦ (augSphere_finite n M (l i)).toFinset).card : ℝ)
        ≤ ∑ _l ∈ (posCompositions_finite k (d * s)).toFinset,
            ((n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k))) :=
          Finset.sum_le_sum hcomp_bound
      _ = ((posCompositions_finite k (d * s)).toFinset.card : ℝ) *
            ((n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k))) := by simp
      _ = ((d * s - 1).choose (k - 1) : ℝ) *
            ((n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k))) := by
          rw [← Set.ncard_eq_toFinset_card _ (posCompositions_finite k (d * s))]
          unfold posCompositions
          rw [posCompositions_ncard (by nlinarith) hk.1]
  exact (Nat.cast_le.mpr hncard_le).trans hF_card

/-! ### 4. Binomial and Exponential Sum Bounds -/

private theorem choose_le_of_le_half {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m / 2) :
    m.choose a ≤ m.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem choose_pred_le_exp_mul_pow {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    ((d * s - 1).choose (s - 1) : ℝ) ≤ (Real.exp 1 * (d : ℝ)) ^ s := by
  have hchoose_le : (d * s - 1).choose (s - 1) ≤ (d * s).choose s := by
    have hpos : 0 < d * s := Nat.mul_pos (by omega) (by omega)
    have hchoose_eq : (d * s).choose s = ((d * s - 1) + 1).choose ((s - 1) + 1) := by
      congr 1 <;> omega
    rw [hchoose_eq, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _
  have hfact_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hdesc : ((d * s).choose s : ℝ) * (s.factorial : ℝ) ≤ ((d * s : ℕ) : ℝ) ^ s := by
    have hnat : (d * s).choose s * s.factorial ≤ (d * s) ^ s := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (d * s) s
    exact_mod_cast hnat
  have hexp_term : ((s : ℝ)) ^ s / (s.factorial : ℝ) ≤ Real.exp (s : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg s) (s + 1)
    exact (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.self_mem_range_succ s)).trans hsum
  have hspow : ((s : ℝ)) ^ s ≤ (Real.exp 1) ^ s * (s.factorial : ℝ) := by
    have hmul := (div_le_iff₀ hfact_pos).mp hexp_term
    have hexp_nat : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
      rw [← Real.exp_nat_mul, mul_one]
    rwa [hexp_nat] at hmul
  have hmain : ((d * s).choose s : ℝ) * (s.factorial : ℝ) ≤
      (Real.exp 1 * (d : ℝ)) ^ s * (s.factorial : ℝ) := by
    calc
      ((d * s).choose s : ℝ) * (s.factorial : ℝ) ≤ ((d * s : ℕ) : ℝ) ^ s := hdesc
      _ = (d : ℝ) ^ s * ((s : ℝ)) ^ s := by rw [Nat.cast_mul, mul_pow]
      _ ≤ (d : ℝ) ^ s * ((Real.exp 1) ^ s * (s.factorial : ℝ)) := by gcongr
      _ = (Real.exp 1 * (d : ℝ)) ^ s * (s.factorial : ℝ) := by ring
  exact (Nat.cast_le.mpr hchoose_le).trans (le_of_mul_le_mul_right hmain hfact_pos)

private theorem term_le_end_term {n d s k : ℕ} {c p : ℝ} (hn : 2 ≤ n) (hc : 0 < c)
    (hp : 0 ≤ p) (hd : 3 ≤ d) (hk1 : 1 ≤ k) (hks : k ≤ s) :
    (n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k)) ≤ ((n + c) * (d : ℝ) ^ p) ^ s := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hbase_ge : Real.exp p ≤ (n + c) * (d : ℝ) ^ p := by
    have hexp1_le : Real.exp 1 ≤ (d : ℝ) := by
      have hlt := Real.exp_one_lt_d9
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      linarith
    have hexp_p : Real.exp p ≤ (d : ℝ) ^ p := by
      have : Real.exp p = (Real.exp 1) ^ p := by rw [← Real.exp_mul, one_mul]
      rw [this]
      exact Real.rpow_le_rpow (Real.exp_nonneg 1) hexp1_le hp
    have hnc_ge2 : (2 : ℝ) ≤ n + c := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    nlinarith [Real.rpow_nonneg hd_pos.le p]
  let m := s - k
  have hsk : s = k + m := (Nat.add_sub_of_le hks).symm
  have hratio_pow : (((s : ℝ) / k) ^ k) ^ p ≤ (Real.exp p) ^ m := by
    have h1 : (s : ℝ) / k ≤ Real.exp ((m : ℝ) / k) := by
      have hstep : (s : ℝ) / k = (m : ℝ) / k + 1 := by
        rw [hsk, Nat.cast_add]
        field_simp [hk_pos.ne']
        ring
      rw [hstep]
      exact Real.add_one_le_exp _
    have h2 : ((s : ℝ) / k) ^ k ≤ Real.exp (m : ℝ) := by
      calc
        ((s : ℝ) / k) ^ k ≤ (Real.exp ((m : ℝ) / k)) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp (k * ((m : ℝ) / k)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (m : ℝ) := by field_simp [hk_pos.ne']
    calc
      (((s : ℝ) / k) ^ k) ^ p ≤ (Real.exp (m : ℝ)) ^ p :=
        Real.rpow_le_rpow (by positivity) h2 hp
      _ = (Real.exp p) ^ m := by
        rw [← Real.exp_mul, ← Real.exp_nat_mul]
  have hsplit :
      (n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k)) =
        ((n + c) * (d : ℝ) ^ p) ^ k * (((s : ℝ) / k) ^ k) ^ p := by
    have hdiv : (d * s : ℝ) / k = (d : ℝ) * ((s : ℝ) / k) := by ring
    rw [hdiv, Real.mul_rpow hd_pos.le (by positivity), mul_pow,
      ← Real.rpow_natCast ((d : ℝ) ^ p) k, ← Real.rpow_mul hd_pos.le,
      ← Real.rpow_natCast ((s : ℝ) / k) k, ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [hsplit, hsk, pow_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← hsk]
  exact hratio_pow.trans (pow_le_pow_left₀ (Real.exp_nonneg p) hbase_ge m)

private theorem sum_terms_le_two_mul_pow {n d s : ℕ} {c p : ℝ} (hn : 2 ≤ n) (hc : 0 < c)
    (hp : 0 ≤ p) (hd : 3 ≤ d) :
    (∑ k ∈ Finset.Icc 1 s, (n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k))) ≤
      (2 * (n + c) * (d : ℝ) ^ p) ^ s := by
  calc
    (∑ k ∈ Finset.Icc 1 s, (n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k)))
      ≤ ∑ _k ∈ Finset.Icc 1 s, ((n + c) * (d : ℝ) ^ p) ^ s := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        exact term_le_end_term hn hc hp hd hk.1 hk.2
    _ = (s : ℝ) * ((n + c) * (d : ℝ) ^ p) ^ s := by
        simp [Nat.card_Icc]
    _ ≤ (2 : ℝ) ^ s * ((n + c) * (d : ℝ) ^ p) ^ s := by
        have hs2 : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self.le
        exact mul_le_mul_of_nonneg_right hs2 (by positivity)
    _ = (2 * (n + c) * (d : ℝ) ^ p) ^ s := by
        rw [← mul_pow]
        congr 1
        ring

/-! ### 5. Main Theorems: Polynomial and Constant Density Linear Expansion -/

/-- Linear expansion under polynomial macro density: for the free monoid `F_n` with `n ≥ 2`,
if a macro set `M ⊆ F_n` has at most `c * l ^ p` words of each primitive length `l ≥ 2`
(`c > 0`, `p ≥ 0`), then:
1. there exists an integer `d ≥ 3` satisfying
   `(n : ℝ) ^ d > 4 * Real.exp 1 * (n + c) * (d : ℝ) ^ (p + 1)`, and
2. for every such integer `d ≥ 3` and every `s ≥ 1`, `freeExpansion n M s` is a natural number
   `fVal < d * s`. -/
theorem free_polynomial_linear_expansion {n : ℕ} {M : Set (FreeMonoid (Fin n))}
    {c p : ℝ} (hn : 2 ≤ n) (hc : 0 < c) (hp : 0 ≤ p)
    (hM : ∀ l ≥ 2, ((M ∩ freeSphere n l).ncard : ℝ) ≤ c * (l : ℝ) ^ p) :
    (∃ d : ℕ, 3 ≤ d ∧ (n : ℝ) ^ d > 4 * Real.exp 1 * (n + c) * (d : ℝ) ^ (p + 1)) ∧
    (∀ d : ℕ, 3 ≤ d →
      (n : ℝ) ^ d > 4 * Real.exp 1 * (n + c) * (d : ℝ) ^ (p + 1) →
      ∀ s ≥ 1, ∃ fVal : ℕ, freeExpansion n M s = fVal ∧ fVal < d * s) := by
  constructor
  · obtain ⟨m, hm⟩ := exists_nat_ge (p + 1)
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    let A : ℝ := 4 * Real.exp 1 * (n + c)
    have hA_pos : 0 < A := by positivity
    have htend : Filter.Tendsto
        (fun x : ℝ ↦ A * x ^ m * Real.exp (-(Real.log (n : ℝ)) * x))
        Filter.atTop (nhds 0) := by
      have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
      have hcomp := hbase.comp (Filter.tendsto_id.const_mul_atTop hlog_pos)
      have hscale : Filter.Tendsto
          (fun x : ℝ ↦ (A / (Real.log (n : ℝ)) ^ m) *
            ((Real.log (n : ℝ) * x) ^ m * Real.exp (-(Real.log (n : ℝ) * x))))
          Filter.atTop (nhds ((A / (Real.log (n : ℝ)) ^ m) * 0)) :=
        tendsto_const_nhds.mul hcomp
      rw [mul_zero] at hscale
      refine hscale.congr fun x ↦ ?_
      have hlog_ne : (Real.log (n : ℝ)) ^ m ≠ 0 := pow_ne_zero m hlog_pos.ne'
      rw [mul_pow]
      field_simp [hlog_ne]
    have hev_lt : ∀ᶠ d : ℕ in Filter.atTop,
        A * (d : ℝ) ^ m * Real.exp (-(Real.log (n : ℝ)) * (d : ℝ)) < 1 :=
      (htend.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨d, hd3, hd_lt⟩ := ((Filter.eventually_ge_atTop 3).and hev_lt).exists
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
      have : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd3
      linarith
    have hrpow_le : (d : ℝ) ^ (p + 1) ≤ (d : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hd_ge1 hm
    have hexp_eq : Real.exp (-(Real.log (n : ℝ)) * (d : ℝ)) = ((n : ℝ) ^ d)⁻¹ := by
      rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul,
        Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ))]
    have hmul : A * (d : ℝ) ^ m < (n : ℝ) ^ d := by
      rw [hexp_eq, ← div_eq_mul_inv, div_lt_one (by positivity)] at hd_lt
      exact hd_lt
    refine ⟨d, hd3, ?_⟩
    dsimp only [A] at hmul
    have hmono : 4 * Real.exp 1 * (n + c) * (d : ℝ) ^ (p + 1) ≤
        4 * Real.exp 1 * (n + c) * (d : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left hrpow_le hA_pos.le
    exact hmono.trans_lt hmul
  · intro d hd3 hd_cond s hs1
    have hA_pos : 0 < 2 * Real.exp 1 * (n + c) * (d : ℝ) ^ (p + 1) := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      positivity
    have hcount_real :
        ((freeSphere n (d * s) ∩ freeAugBall n M s).ncard : ℝ) ≤
          (2 * Real.exp 1 * (n + c) * (d : ℝ) ^ (p + 1)) ^ s := by
      calc
        ((freeSphere n (d * s) ∩ freeAugBall n M s).ncard : ℝ)
          ≤ ∑ k ∈ Finset.Icc 1 s,
              ((d * s - 1).choose (k - 1) : ℝ) *
                ((n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k))) :=
            sphere_inter_augBall_ncard_le hc hp hd3 hs1 hM
        _ ≤ ∑ k ∈ Finset.Icc 1 s,
              ((d * s - 1).choose (s - 1) : ℝ) *
                ((n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k))) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine Nat.cast_le.mpr (choose_le_of_le_half (Nat.sub_le_sub_right hk.2 1) ?_)
            have hds_ge : 3 * s ≤ d * s := Nat.mul_le_mul_right s hd3
            omega
        _ = ((d * s - 1).choose (s - 1) : ℝ) *
              ∑ k ∈ Finset.Icc 1 s, (n + c) ^ k * (((d * s : ℝ) / k) ^ (p * k)) := by
            rw [Finset.mul_sum]
        _ ≤ (Real.exp 1 * (d : ℝ)) ^ s * (2 * (n + c) * (d : ℝ) ^ p) ^ s := by
            exact mul_le_mul (choose_pred_le_exp_mul_pow (by omega) hs1)
              (sum_terms_le_two_mul_pow hn hc hp hd3)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (2 * Real.exp 1 * (n + c) * (d : ℝ) ^ (p + 1)) ^ s := by
            rw [← mul_pow]
            congr 1
            have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
            rw [Real.rpow_add_one hd_pos.ne']
            ring
    have hlt_pow : (2 * Real.exp 1 * (n + c) * (d : ℝ) ^ (p + 1)) ^ s < ((n : ℝ) ^ d) ^ s :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by omega : s ≠ 0)
    have hcard_lt : (freeSphere n (d * s) ∩ freeAugBall n M s).ncard < n ^ (d * s) := by
      have hcast : ((freeSphere n (d * s) ∩ freeAugBall n M s).ncard : ℝ) <
          ((n ^ (d * s) : ℕ) : ℝ) := by
        rw [pow_mul, Nat.cast_pow, Nat.cast_pow]
        exact hcount_real.trans_lt hlt_pow
      exact Nat.cast_lt.mp hcast
    have hnot_sub : ¬ freeBall n (d * s) ⊆ freeAugBall n M s := by
      intro hsub
      have heq : freeSphere n (d * s) ∩ freeAugBall n M s = freeSphere n (d * s) :=
        Set.inter_eq_left.mpr ((freeSphere_subset_freeBall n (d * s)).trans hsub)
      rw [heq, freeSphere_ncard] at hcard_lt
      exact lt_irrefl _ hcard_lt
    have hexp_lt : freeExpansion n M s < ((d * s : ℕ) : ℕ∞) :=
      freeExpansion_lt_of_not_subset hnot_sub
    obtain ⟨fVal, hfVal⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hexp_lt)
    refine ⟨fVal, hfVal.symm, ?_⟩
    rw [← hfVal] at hexp_lt
    exact Nat.cast_lt.mp hexp_lt

/-- Constant-density specialization (`p = 0`): if `M ⊆ F_n` (`n ≥ 2`) has at most `c > 0`
macros of each primitive length `l ≥ 2`, then there exists an integer `d ≥ 3` satisfying
`(n : ℝ) ^ d > 4 * Real.exp 1 * (n + c) * (d : ℝ)`, and every such `d` gives
`freeExpansion n M s < d * s` for all `s ≥ 1`. -/
theorem free_constant_density_linear_expansion {n : ℕ} {M : Set (FreeMonoid (Fin n))}
    {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c)
    (hM : ∀ l ≥ 2, ((M ∩ freeSphere n l).ncard : ℝ) ≤ c) :
    (∃ d : ℕ, 3 ≤ d ∧ (n : ℝ) ^ d > 4 * Real.exp 1 * (n + c) * (d : ℝ)) ∧
    (∀ d : ℕ, 3 ≤ d →
      (n : ℝ) ^ d > 4 * Real.exp 1 * (n + c) * (d : ℝ) →
      ∀ s ≥ 1, ∃ fVal : ℕ, freeExpansion n M s = fVal ∧ fVal < d * s) := by
  have hmain := free_polynomial_linear_expansion (p := 0) hn hc le_rfl
    (fun l hl ↦ by simpa using hM l hl)
  simpa [Real.rpow_one] using hmain

end Papers.arxiv_2603_20396
