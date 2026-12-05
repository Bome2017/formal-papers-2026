module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Helmut Prodinger, "Letters of a given type in Catalan words: A continued fraction approach",
arXiv:2603.23378 (v2, 2026), https://arxiv.org/abs/2603.23378. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2603_23378.ContinuedFractions

/-!
# Contiguous Subwords in Catalan Words and Generating Series

Shared definitions and elementary combinatorics base for Section 3 (*Counting subwords 12 and
variations*, `catalan-words-extended.tex` lines 250–320) of Helmut Prodinger, *"Letters of a given
type in Catalan words: A continued fraction approach"* (`arXiv:2603.23378v2`), formalized under
standard Lean axioms:

* **Prefix words `12…h`** (`prefixWord`): `[1, …, h]` for `h : ℕ`.
* **Contiguous subword counter** (`countSubword`): counts contiguous occurrences of a pattern
  `pat : List ℕ` inside a word `l : List ℕ`, with shift invariance (`countSubword_map_add`) and
  excursion splitting (`countSubword_append_of_head_eq_one`).
* **Subword generating series** (`subwordGF`): formal power series
  `F_{pat}(z, w) = ∑_{n ≥ 0} (∑_{u ∈ CatalanWord n} w^{countSubword pat u}) z^n` in `A⟦X⟧`,
  with unitness, specialization `F_{pat}(z, 1) = C(z)`, and computable list/polynomial extraction.
-/

public section

namespace Papers.arxiv_2603_23378

open scoped PowerSeries

/-! ### Prefix words `12…h` -/

/-- The prefix word `[1, 2, …, h]` of length `h`. -/
@[expose] def prefixWord (h : ℕ) : List ℕ :=
  (List.range h).map (· + 1)

@[simp]
theorem prefixWord_zero : prefixWord 0 = [] := rfl

@[simp]
theorem prefixWord_one : prefixWord 1 = [1] := rfl

theorem prefixWord_two : prefixWord 2 = [1, 2] := rfl

theorem prefixWord_three : prefixWord 3 = [1, 2, 3] := rfl

theorem prefixWord_four : prefixWord 4 = [1, 2, 3, 4] := rfl

theorem prefixWord_succ (h : ℕ) : prefixWord (h + 1) = 1 :: (prefixWord h).map (· + 1) := by
  simp only [prefixWord, List.range_succ_eq_map, List.map_cons, List.map_map]

theorem mem_prefixWord {h a : ℕ} : a ∈ prefixWord h ↔ 1 ≤ a ∧ a ≤ h := by
  simp only [prefixWord, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨ha1, hah⟩
    exact ⟨a - 1, by omega, by omega⟩

theorem prefixWord_ne_nil {h : ℕ} (hh : 1 ≤ h) : prefixWord h ≠ [] := by
  intro heq
  have hmem : 1 ∈ prefixWord h := mem_prefixWord.mpr ⟨le_refl 1, hh⟩
  simp [heq] at hmem

/-! ### Contiguous subword counter and splitting lemmas -/

/-- Counts the number of contiguous occurrences of `pat` in `l`. -/
@[expose] def countSubword : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | p :: ps, a :: rest =>
    (if (p :: ps) <+: (a :: rest) then 1 else 0) + countSubword (p :: ps) rest

@[simp]
theorem countSubword_nil_left (l : List ℕ) : countSubword [] l = 0 := by
  cases l <;> rfl

@[simp]
theorem countSubword_nil_right (pat : List ℕ) : countSubword pat [] = 0 := by
  cases pat <;> rfl

theorem countSubword_cons (p : ℕ) (ps : List ℕ) (a : ℕ) (rest : List ℕ) :
    countSubword (p :: ps) (a :: rest) =
      (if (p :: ps) <+: a :: rest then 1 else 0) + countSubword (p :: ps) rest := rfl

private lemma prefix_map_add_iff (m : ℕ) :
    ∀ (l₁ l₂ : List ℕ), l₁.map (· + m) <+: l₂.map (· + m) ↔ l₁ <+: l₂
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by
    simp only [List.map_cons, List.cons_prefix_cons, Nat.add_right_cancel_iff]
    exact and_congr_right fun _ ↦ prefix_map_add_iff m as bs

theorem countSubword_map_add (pat l : List ℕ) (m : ℕ) :
    countSubword (pat.map (· + m)) (l.map (· + m)) = countSubword pat l := by
  cases pat with
  | nil => simp
  | cons p ps =>
    induction l with
    | nil => simp
    | cons a rest ih =>
      have hmapL : (a :: rest).map (· + m) = (a + m) :: rest.map (· + m) := rfl
      have hmapP : (p :: ps).map (· + m) = (p + m) :: ps.map (· + m) := rfl
      rw [hmapL, hmapP, countSubword_cons, countSubword_cons, ← hmapP, ih]
      have hiff : ((p + m) :: ps.map (· + m)) <+: ((a + m) :: rest.map (· + m)) ↔
          (p :: ps) <+: (a :: rest) := by
        simpa [List.map_cons] using prefix_map_add_iff m (p :: ps) (a :: rest)
      simp [hiff]

theorem prefix_append_of_ge_two {ps u t : List ℕ} (hps : ∀ b ∈ ps, 2 ≤ b)
    (ht : ∀ h : t ≠ [], t.head h = 1) : ps <+: u ++ t ↔ ps <+: u := by
  induction u generalizing ps with
  | nil =>
    cases ps with
    | nil => simp
    | cons b bs =>
      simp only [List.nil_append, List.prefix_nil, List.cons_ne_nil, iff_false]
      intro hpre
      cases t with
      | nil => simp at hpre
      | cons t₀ ts =>
        simp only [List.cons_prefix_cons] at hpre
        have ht1 : t₀ = 1 := ht (List.cons_ne_nil t₀ ts)
        have hb2 : 2 ≤ b := hps b List.mem_cons_self
        omega
  | cons a us ih =>
    cases ps with
    | nil => simp
    | cons b bs =>
      simp only [List.cons_append, List.cons_prefix_cons]
      exact and_congr_right fun _ ↦ ih fun c hc ↦ hps c (List.mem_cons_of_mem b hc)

theorem countSubword_append_of_head_eq_one {p₀ : ℕ} {ps u t : List ℕ}
    (hps : ∀ b ∈ ps, 2 ≤ b) (ht : ∀ h : t ≠ [], t.head h = 1) :
    countSubword (p₀ :: ps) (u ++ t) = countSubword (p₀ :: ps) u + countSubword (p₀ :: ps) t := by
  induction u with
  | nil => simp
  | cons a us ih =>
    simp only [List.cons_append]
    rw [countSubword_cons, countSubword_cons, ih]
    have hpre : ((p₀ :: ps) <+: a :: (us ++ t)) ↔ ((p₀ :: ps) <+: a :: us) := by
      simp only [List.cons_prefix_cons]
      exact and_congr_right fun _ ↦ prefix_append_of_ge_two hps ht
    simp only [hpre]
    omega

theorem countSubword_cons_of_ne_head {p₀ a : ℕ} {ps rest : List ℕ} (hne : p₀ ≠ a) :
    countSubword (p₀ :: ps) (a :: rest) = countSubword (p₀ :: ps) rest := by
  rw [countSubword_cons]
  have hnp : ¬ (p₀ :: ps) <+: a :: rest := by
    intro h
    simp only [List.cons_prefix_cons] at h
    exact hne h.1
  simp [hnp]

theorem countSubword_cons_of_forall_mem_ne {p₀ : ℕ} {ps u : List ℕ}
    (hp₀ : ∀ b ∈ u, p₀ ≠ b) : countSubword (p₀ :: ps) u = 0 := by
  induction u with
  | nil => simp
  | cons a rest ih =>
    rw [countSubword_cons_of_ne_head (hp₀ a List.mem_cons_self)]
    exact ih fun b hb ↦ hp₀ b (List.mem_cons_of_mem a hb)

/-! ### Subword generating series `F_{pat}(z, w)` -/

/-- Generating series `∑_{n ≥ 0} (∑_{u ∈ CatalanWord n} w^{countSubword pat u}) z^n`
tracking contiguous occurrences of `pat` in Catalan words with formal weight `w`. -/
noncomputable def subwordGF {A : Type*} [CommRing A] (pat : List ℕ) (w : A) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ u : CatalanWord n, w ^ countSubword pat u.letters

theorem subwordGF_def {A : Type*} [CommRing A] (pat : List ℕ) (w : A) :
    subwordGF pat w =
      PowerSeries.mk fun n ↦ ∑ u : CatalanWord n, w ^ countSubword pat u.letters := by
  unfold subwordGF
  rfl

@[simp]
theorem coeff_subwordGF {A : Type*} [CommRing A] (pat : List ℕ) (w : A) (n : ℕ) :
    PowerSeries.coeff n (subwordGF pat w) = ∑ u : CatalanWord n, w ^ countSubword pat u.letters :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_subwordGF {A : Type*} [CommRing A] (pat : List ℕ) (w : A) :
    PowerSeries.constantCoeff (subwordGF pat w) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subwordGF]
  have hsum : (∑ u : CatalanWord 0, w ^ countSubword pat u.letters) =
      ∑ _ : CatalanWord 0, (1 : A) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hnil : u.letters = [] := List.length_eq_zero_iff.mp u.length_eq
    rw [hnil, countSubword_nil_right, pow_zero]
  rw [hsum, Finset.sum_const, Finset.card_univ, card_catalanWord, catalan_zero]
  simp

theorem isUnit_subwordGF {A : Type*} [CommRing A] (pat : List ℕ) (w : A) :
    IsUnit (subwordGF pat w) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_subwordGF]
  exact isUnit_one

@[simp]
theorem subwordGF_at_one {A : Type*} [CommRing A] (pat : List ℕ) :
    subwordGF pat (1 : A) = catalanGF A := by
  ext n
  rw [coeff_subwordGF, coeff_catalanGF]
  simp [card_catalanWord]

theorem coeff_subwordGF_eq_list_sum {A : Type*} [CommRing A] (pat : List ℕ) (w : A) (n : ℕ) :
    PowerSeries.coeff n (subwordGF pat w) =
      ((catalanWordListsFrom 0 n).map fun l ↦ w ^ countSubword pat l).sum := by
  rw [coeff_subwordGF]
  have himg : (Finset.univ : Finset (CatalanWord n)).image CatalanWord.letters =
      (catalanWordListsFrom 0 n).toFinset := by
    ext l
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
      mem_catalanWordListsFrom, isCatalanWordFrom_zero_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨u.length_eq, u.one_le_of_mem, u.head_eq_one, u.step_le⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨l, h1, h2, h3, h4⟩, rfl⟩⟩
  have hinj : Function.Injective (CatalanWord.letters (n := n)) :=
    fun _ _ h ↦ CatalanWord.ext h
  calc
    ∑ u : CatalanWord n, w ^ countSubword pat u.letters =
        ∑ l ∈ (Finset.univ : Finset (CatalanWord n)).image CatalanWord.letters,
          w ^ countSubword pat l := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    _ = ∑ l ∈ (catalanWordListsFrom 0 n).toFinset, w ^ countSubword pat l := by rw [himg]
    _ = ((catalanWordListsFrom 0 n).map fun l ↦ w ^ countSubword pat l).sum :=
      List.sum_toFinset _ (nodup_catalanWordListsFrom 0 n)

theorem sum_pow_map_eq_sum_count {A : Type*} [CommRing A] (f : List ℕ → ℕ) (w : A)
    (L : List (List ℕ)) (m : ℕ) (hm : ∀ l ∈ L, f l ≤ m) :
    (L.map fun l ↦ w ^ f l).sum =
      ∑ k ∈ Finset.range (m + 1), ((L.map f).count k : A) * w ^ k := by
  induction L with
  | nil => simp
  | cons l rest ih =>
    have hm' : ∀ l' ∈ rest, f l' ≤ m := fun l' hl' ↦ hm l' (List.mem_cons_of_mem l hl')
    have hlmem : f l ∈ Finset.range (m + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hm l List.mem_cons_self))
    rw [List.map_cons, List.sum_cons, ih hm', List.map_cons]
    have hsplit : ∀ k : ℕ, ((f l :: rest.map f).count k : A) * w ^ k =
        ((rest.map f).count k : A) * w ^ k + (if f l = k then w ^ k else 0) := by
      intro k
      simp only [List.count_cons, beq_iff_eq]
      split_ifs with h
      · subst h
        simp [add_mul]
      · simp
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, hlmem, ite_true]
    exact add_comm _ _

end Papers.arxiv_2603_23378
