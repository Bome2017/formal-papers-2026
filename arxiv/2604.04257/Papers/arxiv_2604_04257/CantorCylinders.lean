module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Bernoulli cylinder frame
   operators: filtration, Haar structure, and self-similarity", arXiv:2604.04257,
   https://arxiv.org/abs/2604.04257. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.CantorMeasure
public import Mathlib.Topology.Instances.CantorSet

/-!
# Triadic Cantor Contractions, Binary Words, and Cylinders (`arxiv-2604.04257`)

Formalization of Section 2.1's triadic contractions, finite binary words, iterated word
contractions, triadic cylinder intervals, and Cantor cylinder sets, together with bridge
identities connecting them to `MeasureTheory.cantorWordVal` and `MeasureTheory.cantorCylinder`.

## Main declarations

* `Papers.arxiv_2604_04257.cantorContraction`, `Papers.arxiv_2604_04257.cantorInv`:
  triadic affine contractions $S_0(x) = x / 3$ (`false`) and $S_2(x) = (x + 2) / 3$ (`true`) and
  their global inverses.
* `Papers.arxiv_2604_04257.cantorWordsOfLen`, `Papers.arxiv_2604_04257.cantorWordsUpTo`:
  finite `Finset (List Bool)` enumerations of words of length `n` and length at most `m`.
* `Papers.arxiv_2604_04257.cantorWordMap`, `Papers.arxiv_2604_04257.cantorInterval`,
  `Papers.arxiv_2604_04257.cantorCylinder`: iterated contractions $S_w$, triadic cylinder
  intervals $I_w$, and Cantor cylinder sets $C_w$.
* `Papers.arxiv_2604_04257.cantorInterval_eq_horizon_cantorCylinder`,
  `Papers.arxiv_2604_04257.cantorCylinder_eq_inter_horizon_cantorCylinder`: identification of
  $I_w$ and $C_w$ with `MeasureTheory.cantorCylinder`.

## Source correspondence

* Source: `cantor.tex` (`arXiv:2604.04257`), Section 2.1.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2604_04257

section Contractions

/-- The triadic affine contraction `S₀(x) = x / 3` (`false`) or `S₂(x) = (x + 2) / 3` (`true`)
on `ℝ`. -/
noncomputable def cantorContraction (b : Bool) (x : ℝ) : ℝ :=
  if b then (x + 2) / 3 else x / 3

/-- The global affine inverse of `cantorContraction b` on `ℝ`. -/
noncomputable def cantorInv (b : Bool) (x : ℝ) : ℝ :=
  if b then 3 * x - 2 else 3 * x

/-- Definitional formula for `cantorContraction`. -/
lemma cantorContraction_def (b : Bool) (x : ℝ) :
    cantorContraction b x = if b then (x + 2) / 3 else x / 3 := by rfl

/-- Definitional formula for `cantorInv`. -/
lemma cantorInv_def (b : Bool) (x : ℝ) :
    cantorInv b x = if b then 3 * x - 2 else 3 * x := by rfl

@[simp] lemma cantorContraction_false (x : ℝ) : cantorContraction false x = x / 3 := by rfl
@[simp] lemma cantorContraction_true (x : ℝ) : cantorContraction true x = (x + 2) / 3 := by rfl
@[simp] lemma cantorInv_false (x : ℝ) : cantorInv false x = 3 * x := by rfl
@[simp] lemma cantorInv_true (x : ℝ) : cantorInv true x = 3 * x - 2 := by rfl

@[simp]
lemma cantorInv_cantorContraction (b : Bool) (x : ℝ) :
    cantorInv b (cantorContraction b x) = x := by cases b <;> simp <;> ring

@[simp]
lemma cantorContraction_cantorInv (b : Bool) (x : ℝ) :
    cantorContraction b (cantorInv b x) = x := by cases b <;> simp

/-- Continuity of `cantorContraction b`. -/
@[fun_prop]
lemma continuous_cantorContraction (b : Bool) : Continuous (cantorContraction b) := by
  change Continuous (fun x ↦ cantorContraction b x)
  cases b <;> simp only [cantorContraction_false, cantorContraction_true] <;> fun_prop

/-- Measurability of `cantorContraction b`. -/
@[fun_prop]
lemma measurable_cantorContraction (b : Bool) : Measurable (cantorContraction b) :=
  (continuous_cantorContraction b).measurable

/-- Continuity of `cantorInv b`. -/
@[fun_prop]
lemma continuous_cantorInv (b : Bool) : Continuous (cantorInv b) := by
  change Continuous (fun x ↦ cantorInv b x)
  cases b <;> simp only [cantorInv_false, cantorInv_true] <;> fun_prop

/-- Measurability of `cantorInv b`. -/
@[fun_prop]
lemma measurable_cantorInv (b : Bool) : Measurable (cantorInv b) :=
  (continuous_cantorInv b).measurable

/-- Injectivity of `cantorContraction b`. -/
lemma injective_cantorContraction (b : Bool) : Function.Injective (cantorContraction b) :=
  Function.LeftInverse.injective (cantorInv_cantorContraction b)

/-- Image equality `cantorContraction b '' s = cantorInv b ⁻¹' s`. -/
lemma cantorContraction_image_eq_preimage (b : Bool) (s : Set ℝ) :
    cantorContraction b '' s = cantorInv b ⁻¹' s := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy,
    fun hx ↦ ⟨cantorInv b x, hx, cantorContraction_cantorInv b x⟩⟩

/-- `cantorContraction b` is a measurable embedding on `ℝ`. -/
lemma measurableEmbedding_cantorContraction (b : Bool) :
    MeasurableEmbedding (cantorContraction b) where
  injective := injective_cantorContraction b
  measurable := measurable_cantorContraction b
  measurableSet_image' s hs := by
    rw [cantorContraction_image_eq_preimage]
    exact hs.preimage (measurable_cantorInv b)

/-- `cantorContraction b` maps `[0, 1]` into `[0, 1]`. -/
lemma cantorContraction_mapsTo_unitInterval (b : Bool) :
    Set.MapsTo (cantorContraction b) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  cases b <;> simp only [cantorContraction_false, cantorContraction_true, Set.mem_Icc] at hx ⊢ <;>
    constructor <;> linarith

/-- The middle-third Cantor set equals the union of its two triadic contractions. -/
theorem cantorSet_eq_union_cantorContraction :
    cantorSet =
      cantorContraction false '' cantorSet ∪ cantorContraction true '' cantorSet := by
  nth_rw 1 [cantorSet_eq_union_halves]
  congr 1
  ext x
  simp only [Set.mem_image, cantorContraction_true]
  constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by ring⟩

/-- `cantorContraction b` maps `cantorSet` into `cantorSet`. -/
lemma cantorContraction_mapsTo_cantorSet (b : Bool) :
    Set.MapsTo (cantorContraction b) cantorSet cantorSet := by
  intro x hx
  rw [cantorSet_eq_union_cantorContraction]
  cases b
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr ⟨x, hx, rfl⟩

/-- Distinct first-level contracted images of `[0, 1]` are disjoint. -/
lemma disjoint_cantorContraction_unitInterval {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    Disjoint (cantorContraction b₁ '' Set.Icc 0 1) (cantorContraction b₂ '' Set.Icc 0 1) := by
  rw [Set.disjoint_iff_forall_ne]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  cases b₁ <;> cases b₂
  · exact h rfl
  · simp only [cantorContraction_false, cantorContraction_true] at hxy; linarith [hx.2, hy.1]
  · simp only [cantorContraction_false, cantorContraction_true] at hxy; linarith [hx.1, hy.2]
  · exact h rfl

/-- The two first-level Cantor pieces are disjoint. -/
theorem disjoint_cantorContraction_cantorSet :
    Disjoint (cantorContraction false '' cantorSet) (cantorContraction true '' cantorSet) :=
  (disjoint_cantorContraction_unitInterval Bool.false_ne_true).mono
    (Set.image_mono cantorSet_subset_unitInterval)
    (Set.image_mono cantorSet_subset_unitInterval)

/-- Distinct first-level Cantor pieces are disjoint. -/
lemma disjoint_cantorContraction_cantorSet_of_ne {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    Disjoint (cantorContraction b₁ '' cantorSet) (cantorContraction b₂ '' cantorSet) :=
  (disjoint_cantorContraction_unitInterval h).mono
    (Set.image_mono cantorSet_subset_unitInterval)
    (Set.image_mono cantorSet_subset_unitInterval)

end Contractions

section Words

/-- Finite binary words of length `n`, represented as `List Bool`. -/
def cantorWordsOfLen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (cantorWordsOfLen n).biUnion fun w ↦ {w ++ [false], w ++ [true]}

@[simp] lemma cantorWordsOfLen_zero : cantorWordsOfLen 0 = {[]} := by rfl

lemma cantorWordsOfLen_succ (n : ℕ) :
    cantorWordsOfLen (n + 1) =
      (cantorWordsOfLen n).biUnion fun w ↦ {w ++ [false], w ++ [true]} := by rfl

/-- Membership in `cantorWordsOfLen n` characterizes words of length `n`. -/
@[simp]
theorem mem_cantorWordsOfLen {n : ℕ} {w : List Bool} :
    w ∈ cantorWordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [cantorWordsOfLen_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hwu⟩
      rw [ih] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwu
      rcases hwu with rfl | rfl <;> simp [hu]
    · intro hw
      have hne : w ≠ [] := by intro h; simp [h] at hw
      refine ⟨w.dropLast, ih.mpr ?_, ?_⟩
      · have hlen := congrArg List.length (List.dropLast_append_getLast hne)
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      · have hlast := List.dropLast_append_getLast hne
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases hb : w.getLast hne <;> [left; right] <;> simpa [hb] using hlast.symm

/-- Prepend-style recursive characterization of `cantorWordsOfLen (n + 1)`. -/
lemma cantorWordsOfLen_succ_cons (n : ℕ) :
    cantorWordsOfLen (n + 1) =
      (cantorWordsOfLen n).biUnion fun w ↦ {false :: w, true :: w} := by
  ext w
  simp only [mem_cantorWordsOfLen, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    cases w with
    | nil => simp at hw
    | cons b ws => refine ⟨ws, by simpa using hw, ?_⟩; cases b <;> simp
  · rintro ⟨u, hu, rfl | rfl⟩ <;> simp [hu]

/-- Splitting a sum over `cantorWordsOfLen (n + 1)` into two child extensions. -/
lemma sum_cantorWordsOfLen_succ {M : Type*} [AddCommMonoid M]
    (f : List Bool → M) (n : ℕ) :
    ∑ w ∈ cantorWordsOfLen (n + 1), f w =
      ∑ w ∈ cantorWordsOfLen n, (f (w ++ [false]) + f (w ++ [true])) := by
  rw [cantorWordsOfLen_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_pair (by intro h; simp at h)
  · intro u _ v _ huv
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwu hwv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwu hwv
    rcases hwu with rfl | rfl <;> rcases hwv with h | h
    all_goals
      have hd := congrArg List.dropLast h
      simp only [List.dropLast_concat] at hd
      exact huv hd

/-- There are `2 ^ n` binary words of length `n`. -/
theorem card_cantorWordsOfLen (n : ℕ) : (cantorWordsOfLen n).card = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.card_eq_sum_ones, sum_cantorWordsOfLen_succ, Finset.sum_const, smul_eq_mul, ih,
      pow_succ]

/-- Finite binary words of length at most `m`. -/
def cantorWordsUpTo (m : ℕ) : Finset (List Bool) :=
  (Finset.range (m + 1)).biUnion cantorWordsOfLen

/-- Definitional formula for `cantorWordsUpTo`. -/
lemma cantorWordsUpTo_def (m : ℕ) :
    cantorWordsUpTo m = (Finset.range (m + 1)).biUnion cantorWordsOfLen := by rfl

/-- Membership in `cantorWordsUpTo m` characterizes words of length at most `m`. -/
@[simp]
theorem mem_cantorWordsUpTo {m : ℕ} {w : List Bool} :
    w ∈ cantorWordsUpTo m ↔ w.length ≤ m := by
  simp [cantorWordsUpTo_def]

@[simp] lemma cantorWordsUpTo_zero : cantorWordsUpTo 0 = {[]} := by ext w; simp

lemma cantorWordsUpTo_succ (m : ℕ) :
    cantorWordsUpTo (m + 1) = cantorWordsUpTo m ∪ cantorWordsOfLen (m + 1) := by
  rw [cantorWordsUpTo_def, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
  rfl

lemma disjoint_cantorWordsUpTo_cantorWordsOfLen (m : ℕ) :
    Disjoint (cantorWordsUpTo m) (cantorWordsOfLen (m + 1)) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rw [mem_cantorWordsUpTo] at hw1; rw [mem_cantorWordsOfLen] at hw2; omega

/-- There are `2 ^ (m + 1) - 1` binary words of length at most `m`. -/
theorem card_cantorWordsUpTo (m : ℕ) : (cantorWordsUpTo m).card = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cantorWordsUpTo_succ, Finset.card_union_of_disjoint
      (disjoint_cantorWordsUpTo_cantorWordsOfLen m), ih, card_cantorWordsOfLen]
    have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ']
    omega

/-- Splitting a sum over `cantorWordsUpTo m` by word length. -/
lemma sum_cantorWordsUpTo_eq_sum_range {M : Type*} [AddCommMonoid M]
    (m : ℕ) (f : List Bool → M) :
    ∑ w ∈ cantorWordsUpTo m, f w =
      ∑ n ∈ Finset.range (m + 1), ∑ w ∈ cantorWordsOfLen n, f w := by
  rw [cantorWordsUpTo_def, Finset.sum_biUnion]
  intro i _ j _ hij
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hwi hwj
  rw [mem_cantorWordsOfLen] at hwi hwj
  exact hij (hwi.symm.trans hwj)

/-- Decendant words of `z` at depth `|z| + n` are obtained by appending words of length `n`. -/
lemma cantorWordsOfLen_filter_prefix (z : List Bool) (n : ℕ) :
    (cantorWordsOfLen (z.length + n)).filter (fun u ↦ z <+: u) =
      (cantorWordsOfLen n).image (fun t ↦ z ++ t) := by
  ext u
  simp only [Finset.mem_filter, mem_cantorWordsOfLen, Finset.mem_image]
  constructor
  · rintro ⟨hu, ⟨t, rfl⟩⟩; exact ⟨t, by rw [List.length_append] at hu; omega, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨by simp [ht], List.prefix_append z t⟩

end Words

section WordMapsAndCylinders

/-- Iterated triadic contraction `S_w = S_{w₁} ∘ ⋯ ∘ S_{wₘ}` associated with a word `w`. -/
noncomputable def cantorWordMap : List Bool → ℝ → ℝ
  | [], x => x
  | b :: ws, x => cantorContraction b (cantorWordMap ws x)

@[simp] lemma cantorWordMap_nil (x : ℝ) : cantorWordMap [] x = x := by rfl

@[simp]
lemma cantorWordMap_cons (b : Bool) (w : List Bool) (x : ℝ) :
    cantorWordMap (b :: w) x = cantorContraction b (cantorWordMap w x) := by rfl

lemma cantorWordMap_nil_eq : cantorWordMap [] = id := funext cantorWordMap_nil

lemma cantorWordMap_cons_eq (b : Bool) (w : List Bool) :
    cantorWordMap (b :: w) = cantorContraction b ∘ cantorWordMap w :=
  funext (cantorWordMap_cons b w)

/-- Word concatenation corresponds to composition of `cantorWordMap`. -/
theorem cantorWordMap_append (u v : List Bool) (x : ℝ) :
    cantorWordMap (u ++ v) x = cantorWordMap u (cantorWordMap v x) := by
  induction u with
  | nil => simp
  | cons b us ih => simp [ih]

/-- Continuity of `cantorWordMap w`. -/
@[fun_prop]
lemma continuous_cantorWordMap (w : List Bool) : Continuous (cantorWordMap w) := by
  induction w with
  | nil => rw [cantorWordMap_nil_eq]; exact continuous_id
  | cons b ws ih => rw [cantorWordMap_cons_eq]; exact (continuous_cantorContraction b).comp ih

/-- Measurability of `cantorWordMap w`. -/
@[fun_prop]
lemma measurable_cantorWordMap (w : List Bool) : Measurable (cantorWordMap w) :=
  (continuous_cantorWordMap w).measurable

/-- Injectivity of `cantorWordMap w`. -/
lemma injective_cantorWordMap (w : List Bool) : Function.Injective (cantorWordMap w) := by
  induction w with
  | nil => intro x y h; simpa using h
  | cons b ws ih => intro x y h; exact ih (injective_cantorContraction b h)

/-- `cantorWordMap w` is a measurable embedding on `ℝ`. -/
lemma measurableEmbedding_cantorWordMap (w : List Bool) :
    MeasurableEmbedding (cantorWordMap w) := by
  induction w with
  | nil => rw [cantorWordMap_nil_eq]; exact MeasurableEmbedding.id
  | cons b ws ih =>
    rw [cantorWordMap_cons_eq]
    exact (measurableEmbedding_cantorContraction b).comp ih

/-- `cantorWordMap w` maps `[0, 1]` into `[0, 1]`. -/
lemma cantorWordMap_mapsTo_unitInterval (w : List Bool) :
    Set.MapsTo (cantorWordMap w) (Set.Icc 0 1) (Set.Icc 0 1) := by
  induction w with
  | nil => exact Set.mapsTo_id _
  | cons b ws ih => intro x hx; exact cantorContraction_mapsTo_unitInterval b (ih hx)

/-- `cantorWordMap w` maps `cantorSet` into `cantorSet`. -/
lemma cantorWordMap_mapsTo_cantorSet (w : List Bool) :
    Set.MapsTo (cantorWordMap w) cantorSet cantorSet := by
  induction w with
  | nil => exact Set.mapsTo_id _
  | cons b ws ih => intro x hx; exact cantorContraction_mapsTo_cantorSet b (ih hx)

/-- Image of a `cantorContraction`-invariant set under `cantorWordMap w` stays in the set. -/
lemma cantorWordMap_image_subset {S : Set ℝ}
    (hMap : ∀ b, Set.MapsTo (cantorContraction b) S S) (w : List Bool) :
    cantorWordMap w '' S ⊆ S := by
  induction w with
  | nil => rw [cantorWordMap_nil_eq]; simp
  | cons b ws ih => rintro _ ⟨y, hy, rfl⟩; exact hMap b (ih ⟨y, hy, rfl⟩)

/-- Disjointness of `cantorWordMap u '' S` and `cantorWordMap v '' S` for incomparable words. -/
lemma disjoint_cantorWordMap_image_of_incomparable {S : Set ℝ}
    (hMap : ∀ b, Set.MapsTo (cantorContraction b) S S)
    (hS : ∀ ⦃b₁ b₂ : Bool⦄, b₁ ≠ b₂ →
      Disjoint (cantorContraction b₁ '' S) (cantorContraction b₂ '' S))
    {u v : List Bool} (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    Disjoint (cantorWordMap u '' S) (cantorWordMap v '' S) := by
  induction u generalizing v with
  | nil => exact (h1 List.nil_prefix).elim
  | cons a us ih =>
    cases v with
    | nil => exact (h2 List.nil_prefix).elim
    | cons b vs =>
      by_cases hab : a = b
      · subst hab
        rw [cantorWordMap_cons_eq, cantorWordMap_cons_eq, Set.image_comp, Set.image_comp]
        exact Set.disjoint_image_of_injective (injective_cantorContraction a)
          (ih (fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            (fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)))
      · refine (hS hab).mono ?_ ?_ <;> rw [cantorWordMap_cons_eq, Set.image_comp]
        · exact Set.image_mono (cantorWordMap_image_subset hMap us)
        · exact Set.image_mono (cantorWordMap_image_subset hMap vs)

/-- Pairwise disjointness of level-`n` `cantorWordMap` images of an invariant set. -/
lemma pairwiseDisjoint_cantorWordMap_len {S : Set ℝ}
    (hMap : ∀ b, Set.MapsTo (cantorContraction b) S S)
    (hS : ∀ ⦃b₁ b₂ : Bool⦄, b₁ ≠ b₂ →
      Disjoint (cantorContraction b₁ '' S) (cantorContraction b₂ '' S)) (n : ℕ) :
    (cantorWordsOfLen n : Set (List Bool)).PairwiseDisjoint (fun w ↦ cantorWordMap w '' S) := by
  intro u hu v hv huv
  simp only [Finset.mem_coe, mem_cantorWordsOfLen] at hu hv
  exact disjoint_cantorWordMap_image_of_incomparable hMap hS
    (fun h ↦ huv (h.eq_of_length (hu.trans hv.symm)))
    (fun h ↦ huv (h.eq_of_length (hv.trans hu.symm)).symm)

/-- Distance scaling of `cantorWordMap w`. -/
lemma abs_cantorWordMap_sub (w : List Bool) (a b : ℝ) :
    |cantorWordMap w a - cantorWordMap w b| = (1 / 3 : ℝ) ^ w.length * |a - b| := by
  induction w with
  | nil => simp
  | cons c ws ih =>
    simp only [cantorWordMap_cons, List.length_cons, pow_succ']
    have hc : |cantorContraction c (cantorWordMap ws a) -
        cantorContraction c (cantorWordMap ws b)| =
        (1 / 3 : ℝ) * |cantorWordMap ws a - cantorWordMap ws b| := by
      cases c <;> simp only [cantorContraction_false, cantorContraction_true]
      · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring
      · have hsub : (cantorWordMap ws a + 2) / 3 - (cantorWordMap ws b + 2) / 3 =
            (cantorWordMap ws a - cantorWordMap ws b) / 3 := by ring
        rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring
    rw [hc, ih, mul_assoc]

/-- Explicit affine formula `S_w(x) = \mathrm{val}(w) + 3^{-|w|} x` connecting
`cantorWordMap` with `MeasureTheory.cantorWordVal`. -/
theorem cantorWordMap_eq_cantorWordVal_add (w : List Bool) (x : ℝ) :
    cantorWordMap w x =
      MeasureTheory.cantorWordVal (fun i : Fin w.length ↦ w[i.1]) +
        ((3 : ℝ) ^ w.length)⁻¹ * x := by
  induction w with
  | nil => simp [MeasureTheory.cantorWordVal_zero]
  | cons b ws ih =>
    have hval : MeasureTheory.cantorWordVal (fun i : Fin (b :: ws).length ↦ (b :: ws)[i.1]) =
        (if b then (2 : ℝ) else 0) / 3 +
          (1 / 3 : ℝ) * MeasureTheory.cantorWordVal (fun i : Fin ws.length ↦ ws[i.1]) := by
      rw [MeasureTheory.cantorWordVal_def, MeasureTheory.cantorWordVal_def]
      let f : Fin (ws.length + 1) → ℝ :=
        fun i ↦ (if (b :: ws)[i.1] then (2 : ℝ) else 0) / (3 : ℝ) ^ (i.1 + 1)
      change ∑ i, f i = _
      rw [Fin.sum_univ_succ]
      simp only [f, Fin.val_zero, zero_add, pow_one, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show i.1 + 1 + 1 = (i.1 + 1) + 1 by ring, pow_succ']
      ring
    rw [cantorWordMap_cons, ih, hval, List.length_cons, pow_succ', mul_inv]
    cases b <;> simp only [cantorContraction_false, cantorContraction_true, Bool.false_eq_true,
      ↓reduceIte] <;> ring

/-- The triadic cylinder interval `I_w = S_w([0, 1])`. -/
noncomputable def cantorInterval (w : List Bool) : Set ℝ :=
  cantorWordMap w '' Set.Icc 0 1

/-- The Cantor cylinder subset `C_w = S_w(C)`. -/
noncomputable def cantorCylinder (w : List Bool) : Set ℝ :=
  cantorWordMap w '' cantorSet

lemma cantorInterval_def (w : List Bool) :
    cantorInterval w = cantorWordMap w '' Set.Icc 0 1 := by rfl

lemma cantorCylinder_def (w : List Bool) :
    cantorCylinder w = cantorWordMap w '' cantorSet := by rfl

lemma mem_cantorCylinder_iff {w : List Bool} {x : ℝ} :
    x ∈ cantorCylinder w ↔ ∃ y ∈ cantorSet, cantorWordMap w y = x := by
  rw [cantorCylinder_def]; exact Iff.rfl

@[simp]
lemma cantorCylinder_nil : cantorCylinder [] = cantorSet := by
  rw [cantorCylinder_def, cantorWordMap_nil_eq, Set.image_id]

@[simp]
lemma cantorCylinder_cons (b : Bool) (w : List Bool) :
    cantorCylinder (b :: w) = cantorContraction b '' cantorCylinder w := by
  rw [cantorCylinder_def, cantorWordMap_cons_eq, Set.image_comp, cantorCylinder_def]

lemma cantorCylinder_append (u v : List Bool) :
    cantorCylinder (u ++ v) = cantorWordMap u '' cantorCylinder v := by
  simp [cantorCylinder_def, cantorWordMap_append, Set.image_image]

lemma cantorInterval_cons (b : Bool) (w : List Bool) :
    cantorInterval (b :: w) = cantorContraction b '' cantorInterval w := by
  rw [cantorInterval_def, cantorWordMap_cons_eq, Set.image_comp, cantorInterval_def]

lemma cantorInterval_subset_unitInterval (w : List Bool) :
    cantorInterval w ⊆ Set.Icc 0 1 := by
  rw [cantorInterval_def]
  exact Set.image_subset_iff.mpr (cantorWordMap_mapsTo_unitInterval w)

/-- Bridge identifying the paper's triadic cylinder interval `cantorInterval w` with
`PaperLib`'s canonical closed ternary cylinder `MeasureTheory.cantorCylinder`. -/
theorem cantorInterval_eq_horizon_cantorCylinder (w : List Bool) :
    cantorInterval w = MeasureTheory.cantorCylinder (fun i : Fin w.length ↦ w[i.1]) := by
  rw [cantorInterval_def, MeasureTheory.cantorCylinder_def]
  ext y
  simp only [Set.mem_image, Set.mem_Icc, cantorWordMap_eq_cantorWordVal_add]
  have hpos : (0 : ℝ) < ((3 : ℝ) ^ w.length)⁻¹ := by positivity
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨le_add_of_nonneg_right (mul_nonneg hpos.le hx0),
      add_le_add_right (mul_le_of_le_one_right hpos.le hx1) _⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨(y - MeasureTheory.cantorWordVal (fun i : Fin w.length ↦ w[i.1])) *
        (3 : ℝ) ^ w.length, ⟨?_, ?_⟩, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr hlo) (by positivity)
    · have hsub : y - MeasureTheory.cantorWordVal (fun i : Fin w.length ↦ w[i.1]) ≤
          ((3 : ℝ) ^ w.length)⁻¹ := by linarith
      calc (y - MeasureTheory.cantorWordVal (fun i : Fin w.length ↦ w[i.1])) *
            (3 : ℝ) ^ w.length
          ≤ ((3 : ℝ) ^ w.length)⁻¹ * (3 : ℝ) ^ w.length := by gcongr
        _ = 1 := inv_mul_cancel₀ (by positivity)
    · have hne : (3 : ℝ) ^ w.length ≠ 0 := by positivity
      calc MeasureTheory.cantorWordVal (fun i : Fin w.length ↦ w[i.1]) +
            ((3 : ℝ) ^ w.length)⁻¹ *
              ((y - MeasureTheory.cantorWordVal (fun i : Fin w.length ↦ w[i.1])) *
                (3 : ℝ) ^ w.length)
          = MeasureTheory.cantorWordVal (fun i : Fin w.length ↦ w[i.1]) +
              (y - MeasureTheory.cantorWordVal (fun i : Fin w.length ↦ w[i.1])) *
                (((3 : ℝ) ^ w.length)⁻¹ * (3 : ℝ) ^ w.length) := by ring
        _ = y := by rw [inv_mul_cancel₀ hne]; ring

/-- Each Cantor cylinder equals the intersection of `cantorSet` with `cantorInterval w`. -/
theorem cantorCylinder_eq_inter_interval (w : List Bool) :
    cantorCylinder w = cantorSet ∩ cantorInterval w := by
  induction w with
  | nil =>
    simpa [cantorInterval_def, cantorWordMap_nil_eq] using
      (Set.inter_eq_left.mpr cantorSet_subset_unitInterval).symm
  | cons b ws ih =>
    rw [cantorCylinder_cons, ih, Set.image_inter (injective_cantorContraction b),
      ← cantorInterval_cons]
    have hsub : cantorInterval (b :: ws) ⊆ cantorContraction b '' Set.Icc 0 1 := by
      rw [cantorInterval_cons]
      exact Set.image_mono (Set.image_subset_iff.mpr (cantorWordMap_mapsTo_unitInterval ws))
    ext x
    refine ⟨by rintro ⟨⟨y, hy, rfl⟩, hxI⟩; exact ⟨cantorContraction_mapsTo_cantorSet b hy, hxI⟩,
      ?_⟩
    rintro ⟨hxC, hxI⟩
    rw [cantorSet_eq_union_cantorContraction] at hxC
    refine ⟨?_, hxI⟩
    rcases hxC with h0 | h1
    · cases b
      · exact h0
      · exact False.elim ((disjoint_cantorContraction_unitInterval Bool.false_ne_true).le_bot
          ⟨Set.image_mono cantorSet_subset_unitInterval h0, hsub hxI⟩)
    · cases b
      · exact False.elim ((disjoint_cantorContraction_unitInterval Bool.false_ne_true).le_bot
          ⟨hsub hxI, Set.image_mono cantorSet_subset_unitInterval h1⟩)
      · exact h1

/-- Bridge identifying `cantorCylinder w` with `cantorSet ∩ MeasureTheory.cantorCylinder`. -/
theorem cantorCylinder_eq_inter_horizon_cantorCylinder (w : List Bool) :
    cantorCylinder w =
      cantorSet ∩ MeasureTheory.cantorCylinder (fun i : Fin w.length ↦ w[i.1]) := by
  rw [cantorCylinder_eq_inter_interval, cantorInterval_eq_horizon_cantorCylinder]

/-- Every Cantor cylinder is contained in `cantorSet`. -/
lemma cantorCylinder_subset_cantorSet (w : List Bool) : cantorCylinder w ⊆ cantorSet := by
  rw [cantorCylinder_eq_inter_interval]; exact Set.inter_subset_left

/-- Every Cantor cylinder is compact. -/
lemma isCompact_cantorCylinder (w : List Bool) : IsCompact (cantorCylinder w) :=
  isCompact_cantorSet.image (continuous_cantorWordMap w)

/-- Every Cantor cylinder is closed. -/
lemma isClosed_cantorCylinder (w : List Bool) : IsClosed (cantorCylinder w) :=
  (isCompact_cantorCylinder w).isClosed

/-- Every Cantor cylinder is Borel measurable. -/
@[measurability]
lemma measurableSet_cantorCylinder (w : List Bool) : MeasurableSet (cantorCylinder w) :=
  (isClosed_cantorCylinder w).measurableSet

/-- Every triadic cylinder interval is Borel measurable. -/
lemma measurableSet_cantorInterval (w : List Bool) : MeasurableSet (cantorInterval w) := by
  rw [cantorInterval_eq_horizon_cantorCylinder]
  exact MeasureTheory.measurableSet_cantorCylinder _

/-- Each Cantor cylinder splits as the union of its two children. -/
theorem cantorCylinder_eq_union_children (w : List Bool) :
    cantorCylinder w = cantorCylinder (w ++ [false]) ∪ cantorCylinder (w ++ [true]) := by
  rw [cantorCylinder_append, cantorCylinder_append, ← Set.image_union]
  simp only [cantorCylinder_cons, cantorCylinder_nil]
  rw [← cantorSet_eq_union_cantorContraction]
  rfl

/-- The two children of any Cantor cylinder are disjoint. -/
theorem disjoint_cantorCylinder_children (w : List Bool) :
    Disjoint (cantorCylinder (w ++ [false])) (cantorCylinder (w ++ [true])) := by
  rw [cantorCylinder_append, cantorCylinder_append]
  simp only [cantorCylinder_cons, cantorCylinder_nil]
  exact Set.disjoint_image_of_injective (injective_cantorWordMap w)
    disjoint_cantorContraction_cantorSet

/-- Extension of words reverses inclusion of Cantor cylinders. -/
theorem cantorCylinder_subset_of_prefix {u v : List Bool} (h : u <+: v) :
    cantorCylinder v ⊆ cantorCylinder u := by
  obtain ⟨t, rfl⟩ := h
  rw [cantorCylinder_append, cantorCylinder_def]
  exact Set.image_mono (cantorCylinder_subset_cantorSet t)

/-- Incomparable words define disjoint Cantor cylinders. -/
theorem disjoint_cantorCylinder_of_incomparable {u v : List Bool}
    (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    Disjoint (cantorCylinder u) (cantorCylinder v) :=
  disjoint_cantorWordMap_image_of_incomparable cantorContraction_mapsTo_cantorSet
    (fun _ _ h ↦ disjoint_cantorContraction_cantorSet_of_ne h) h1 h2

lemma cantorCylinder_inter_of_prefix {u v : List Bool} (h : u <+: v) :
    cantorCylinder u ∩ cantorCylinder v = cantorCylinder v :=
  Set.inter_eq_right.mpr (cantorCylinder_subset_of_prefix h)

lemma cantorCylinder_inter_of_prefix_symm {u v : List Bool} (h : v <+: u) :
    cantorCylinder u ∩ cantorCylinder v = cantorCylinder u :=
  Set.inter_eq_left.mpr (cantorCylinder_subset_of_prefix h)

lemma cantorCylinder_inter_of_incomparable {u v : List Bool}
    (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    cantorCylinder u ∩ cantorCylinder v = ∅ :=
  (disjoint_cantorCylinder_of_incomparable h1 h2).inter_eq

/-- Level-`n` Cantor cylinders are pairwise disjoint. -/
theorem pairwiseDisjoint_cantorCylinder_len (n : ℕ) :
    (cantorWordsOfLen n : Set (List Bool)).PairwiseDisjoint cantorCylinder :=
  pairwiseDisjoint_cantorWordMap_len cantorContraction_mapsTo_cantorSet
    (fun _ _ h ↦ disjoint_cantorContraction_cantorSet_of_ne h) n

/-- Level-`n` triadic cylinder intervals are pairwise disjoint. -/
theorem pairwiseDisjoint_cantorInterval_len (n : ℕ) :
    (cantorWordsOfLen n : Set (List Bool)).PairwiseDisjoint cantorInterval := by
  rw [show cantorInterval = fun w ↦ cantorWordMap w '' Set.Icc 0 1 from funext cantorInterval_def]
  exact pairwiseDisjoint_cantorWordMap_len cantorContraction_mapsTo_unitInterval
    (fun _ _ h ↦ disjoint_cantorContraction_unitInterval h) n

/-- Level-`n` Cantor cylinders cover `cantorSet`. -/
theorem biUnion_cantorCylinder_len (n : ℕ) :
    (⋃ w ∈ cantorWordsOfLen n, cantorCylinder w) = cantorSet := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, cantorWordsOfLen_succ]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion,
      exists_prop]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl | rfl⟩, hxw⟩
      · exact ⟨u, hu, by rw [cantorCylinder_eq_union_children]; exact Or.inl hxw⟩
      · exact ⟨u, hu, by rw [cantorCylinder_eq_union_children]; exact Or.inr hxw⟩
    · rintro ⟨u, hu, hxu⟩
      rw [cantorCylinder_eq_union_children] at hxu
      rcases hxu with h0 | h1
      · exact ⟨u ++ [false], ⟨u, hu, Or.inl rfl⟩, h0⟩
      · exact ⟨u ++ [true], ⟨u, hu, Or.inr rfl⟩, h1⟩

/-- The image of `cantorCylinder (b :: w)` under `cantorInv b` is `cantorCylinder w`. -/
theorem cantorInv_image_cantorCylinder_cons (b : Bool) (w : List Bool) :
    cantorInv b '' cantorCylinder (b :: w) = cantorCylinder w := by
  rw [cantorCylinder_cons, ← Set.image_comp]; simp

/-- Membership in `cantorCylinder (b :: w)` is equivalent to `cantorInv b x ∈ cantorCylinder w`. -/
theorem cantorInv_mem_cantorCylinder_iff (b : Bool) (w : List Bool) (x : ℝ) :
    cantorInv b x ∈ cantorCylinder w ↔ x ∈ cantorCylinder (b :: w) := by
  rw [cantorCylinder_cons, cantorContraction_image_eq_preimage, Set.mem_preimage]

/-- Preimage of `cantorCylinder (b :: w)` under `cantorContraction b` is `cantorCylinder w`. -/
theorem cantorContraction_preimage_cantorCylinder_cons (b : Bool) (w : List Bool) :
    cantorContraction b ⁻¹' cantorCylinder (b :: w) = cantorCylinder w := by
  rw [cantorCylinder_cons, Set.preimage_image_eq _ (injective_cantorContraction b)]

/-- For `b₁ ≠ b₂`, the preimage of `cantorCylinder (b₂ :: w)` under `cantorContraction b₁` is
disjoint from `cantorSet`. -/
theorem cantorContraction_preimage_cantorCylinder_cons_of_ne {b₁ b₂ : Bool} (h : b₁ ≠ b₂)
    (w : List Bool) :
    cantorContraction b₁ ⁻¹' cantorCylinder (b₂ :: w) ∩ cantorSet = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx1, hxC⟩
  rw [cantorCylinder_cons] at hx1
  exact (disjoint_cantorContraction_cantorSet_of_ne h).le_bot
    ⟨⟨x, hxC, rfl⟩, Set.image_mono (cantorCylinder_subset_cantorSet w) hx1⟩

/-- `preCantorSet n` equals the union of level-`n` triadic cylinder intervals. -/
lemma preCantorSet_eq_biUnion_cantorInterval (n : ℕ) :
    preCantorSet n = ⋃ w ∈ cantorWordsOfLen n, cantorInterval w := by
  induction n with
  | zero => simp [cantorInterval_def]
  | succ n ih =>
    rw [preCantorSet_succ, ih, cantorWordsOfLen_succ_cons]
    ext x
    simp only [Set.mem_union, Set.mem_image, Set.mem_iUnion, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton, exists_prop]
    constructor
    · rintro (⟨y, ⟨u, hu, hyu⟩, rfl⟩ | ⟨y, ⟨u, hu, hyu⟩, rfl⟩)
      · exact ⟨false :: u, ⟨u, hu, Or.inl rfl⟩,
          by rw [cantorInterval_cons]; exact ⟨y, hyu, rfl⟩⟩
      · exact ⟨true :: u, ⟨u, hu, Or.inr rfl⟩,
          by rw [cantorInterval_cons]; exact ⟨y, hyu, by simp [add_comm]⟩⟩
    · rintro ⟨_, ⟨u, hu, rfl | rfl⟩, hxw⟩
      · rw [cantorInterval_cons] at hxw
        rcases hxw with ⟨y, hyu, rfl⟩
        exact Or.inl ⟨y, ⟨u, hu, hyu⟩, rfl⟩
      · rw [cantorInterval_cons] at hxw; rcases hxw with ⟨y, hyu, rfl⟩
        exact Or.inr ⟨y, ⟨u, hu, hyu⟩, by simp [add_comm]⟩

end WordMapsAndCylinders

end Papers.arxiv_2604_04257
