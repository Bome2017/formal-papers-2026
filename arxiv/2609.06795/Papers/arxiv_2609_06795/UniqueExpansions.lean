module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "Generalized Zeckendorf
   expansions of the 2nd order", arXiv:2609.06795, https://arxiv.org/abs/2609.06795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06795.LexOrder

/-!
# Unique Expansions, Canonical Sequence `H`, and Splitting on `Eo`

This module formalizes unique expansion criteria under `g * G 0 < G 1`, partial uniqueness of
evaluations restricted to `Eo`, the characterization of `HSeq g h` as the unique increasing
fundamental sequence for `E g h`, the body-tail splitting lemma for non-unique expansions, the
order-preserving bijection `shiftLeft : Eo g h → E g h`, immediate successors in `Eo`, and
worked example `exm:lub-o` (`arXiv:2609.06795`).

## Main declarations

* `Papers.arxiv_2609_06795.evalSeq_lt_lub_e`: strict evaluation increase at `lub (E g h)` when
  `g * G 0 < G 1`.
* `Papers.arxiv_2609_06795.toColex_lt_iff_evalSeq_lt_of_initial_lt`,
  `Papers.arxiv_2609_06795.hasUniqueExpansion_of_initial_lt`: unique expansion theorem when
  `g * G 0 < G 1`.
* `Papers.arxiv_2609_06795.toColex_lt_iff_evalSeq_lt_on_eo`,
  `Papers.arxiv_2609_06795.evalSeq_strictMonoOn_eo`,
  `Papers.arxiv_2609_06795.evalSeq_injOn_eo`: unconditional order-isomorphism and injectivity of
  `evalSeq G` on `Eo g h`.
* `Papers.arxiv_2609_06795.evalSeq_lub_e_HSeq`,
  `Papers.arxiv_2609_06795.evalSeq_HSeq_iterate_lub`,
  `Papers.arxiv_2609_06795.strictMono_HSeq`,
  `Papers.arxiv_2609_06795.isFundamentalSeq_HSeq`,
  `Papers.arxiv_2609_06795.evalSeq_HSeq_lt_iff_ord_le`,
  `Papers.arxiv_2609_06795.eq_HSeq_of_monotone_isFundamentalSeq`: fundamental sequence property
  and uniqueness of `HSeq g h`.
* `Papers.arxiv_2609_06795.tailTuple_mem_eo`,
  `Papers.arxiv_2609_06795.split_of_evalSeq_eq`: body-tail splitting for distinct tuples with
  equal evaluation.
* `Papers.arxiv_2609_06795.shiftLeft_bijOn_eo`,
  `Papers.arxiv_2609_06795.toColex_lt_iff_shiftLeft_of_eo`,
  `Papers.arxiv_2609_06795.shiftLeft_lub_eo`,
  `Papers.arxiv_2609_06795.lub_eo_eq_prependList_lub_e`,
  `Papers.arxiv_2609_06795.evalSeq_lub_eo_of_ep`,
  `Papers.arxiv_2609_06795.evalSeq_lub_eo_of_em`,
  `Papers.arxiv_2609_06795.exists_iterate_lub_e_eq_lub_eo`,
  `Papers.arxiv_2609_06795.example_lub_eo_2_1`: shift bijection, immediate successors in `Eo`,
  evaluation transitions, and worked example.

## Source correspondence

* `Zec-Expansions-2nd-Order-6-arXiv.tex` (`arXiv:2609.06795`):
  * Theorem (`chang-2021`) (`isFundamentalSeq_HSeq`, `strictMono_HSeq`,
    `eq_HSeq_of_monotone_isFundamentalSeq`)
  * `thm:initial-unique` (`toColex_lt_iff_evalSeq_lt_of_initial_lt`)
  * `cor:initial-unique` (`hasUniqueExpansion_of_initial_lt`)
  * `thm:partial-unique` (`toColex_lt_iff_evalSeq_lt_on_eo`)
  * `cor:eval` (`evalSeq_strictMonoOn_eo`, `evalSeq_injOn_eo`)
  * `lem:split`, `eq:body-tail` (`split_of_evalSeq_eq`)
  * `lem:find-lub-o` (`exists_iterate_lub_e_eq_lub_eo`)
  * `lem:s-function` (`shiftLeft_mem_e_of_eo`, `prependList_zero_mem_eo`, `shiftLeft_bijOn_eo`,
    `toColex_lt_iff_shiftLeft_of_eo`, `shiftLeft_lub_eo`, `lub_eo_eq_prependList_lub_e`)
  * `exm:lub-o` (`example_lub_eo_2_1`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06795

/-! ### Basic membership and shift helpers -/

private theorem isRecurrenceSeq_shift {g h : ℕ} {G : ℕ → ℕ}
    (hG : IsRecurrenceSeq g h G) (m : ℕ) :
    IsRecurrenceSeq g h (fun k ↦ G (k + m)) :=
  isRecurrenceSeq_iff.mpr fun k ↦ by
    simpa [Nat.add_assoc, Nat.add_comm 2 m, Nat.add_comm 1 m] using
      isRecurrenceSeq_iff.mp hG (k + m)

private theorem evalSeq_prepend_zero (G : ℕ → ℕ) (w : ℕ →₀ ℕ) :
    evalSeq G (prependList [0] w) = evalSeq (fun k ↦ G (k + 1)) w := by
  rw [evalSeq_cons, zero_mul, zero_add]

private theorem toColex_lt_iff_shiftLeft_of_head_eq {ε δ : ℕ →₀ ℕ} (hhead : ε 0 = δ 0) :
    toColex ε < toColex δ ↔ toColex (shiftLeft ε) < toColex (shiftLeft δ) := by
  constructor
  · intro hlt
    rcases toColex_lt_iff.mp hlt with ⟨m, hm, hgt⟩
    rcases m with _ | m
    · omega
    · refine toColex_lt_iff.mpr ⟨m, ?_, fun k hk ↦ ?_⟩
      · simpa [shiftLeft_apply] using hm
      · simpa [shiftLeft_apply] using hgt (k + 1) (by omega)
  · intro hlt
    conv_lhs => rw [← prependList_head_shiftLeft ε]
    conv_rhs => rw [← prependList_head_shiftLeft δ, ← hhead]
    exact toColex_prependList_lt_right hlt

/-- Zero belongs to `Ep g h` whenever `0 < g` and `0 < h`. -/
theorem zero_mem_ep {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : (0 : ℕ →₀ ℕ) ∈ Ep g h :=
  mem_ep_def.mpr ⟨hg, hh, by rw [toList_zero]; exact .nil⟩

/-- Zero belongs to `E g h` whenever `0 < g` and `0 < h`. -/
theorem zero_mem_e {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : (0 : ℕ →₀ ℕ) ∈ E g h :=
  mem_e_iff.mpr (.inl (zero_mem_ep hg hh))

/-- Zero belongs to `Eo g h` whenever `0 < g` and `0 < h`. -/
theorem zero_mem_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : (0 : ℕ →₀ ℕ) ∈ Eo g h :=
  mem_eo_iff.mpr ⟨zero_mem_e hg hh, by simp⟩

/-- Every tuple in `Eo g h` lies in `Ep g h`. -/
theorem eo_subset_ep {g h : ℕ} : Eo g h ⊆ Ep g h := fun ε hε ↦ by
  rcases mem_eo_iff.mp hε with ⟨hE, h0⟩
  rcases mem_e_iff.mp hE with hEp | hEm
  · exact hEp
  · rcases mem_em_def.mp hEm with ⟨hg, _, h0g, _⟩
    omega

/-- `Eo g h` is contained in `NNB (baseBound g h)`. -/
theorem eo_subset_nnb (g h : ℕ) : Eo g h ⊆ NNB (baseBound g h) :=
  fun _ hε ↦ mem_e_mem_nnb (mem_eo_iff.mp hε).1

/-- Iterating `lub (E g h)` stays inside `E g h`. -/
theorem iterate_lub_e_mem {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    ∀ n : ℕ, (lub (E g h))^[n] ε ∈ E g h
  | 0 => hε
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact lub_mem (e_subset_nnb g h) (e_infinite hg hh) _

/-! ### Unique expansions under `g * G 0 < G 1` and partial uniqueness on `Eo` -/

/-- When `g * G 0 < G 1`, `evalSeq G` strictly increases under `lub (E g h)`. -/
theorem evalSeq_lt_lub_e {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hGpos : ∀ k, 0 < G k) (hG : IsRecurrenceSeq g h G) (hinit : g * G 0 < G 1)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    evalSeq G ε < evalSeq G (lub (E g h) ε) := by
  rcases e_cases_left hε with hEp | ⟨w, hw, rfl⟩
  · rw [evalSeq_lub_ep hg hh hG hEp]
    exact Nat.lt_add_of_pos_left (hGpos 0)
  · rw [lub_em_eq hg hh hw, evalSeq_prepend_zero, evalSeq_cons,
      evalSeq_lub_ep hg hh (isRecurrenceSeq_shift hG 1) hw]
    exact Nat.add_lt_add_right hinit _

private theorem evalSeq_lt_of_toColex_lt_of_initial_lt {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hGpos : ∀ k, 0 < G k) (hG : IsRecurrenceSeq g h G) (hinit : g * G 0 < G 1)
    {ε δ : ℕ →₀ ℕ} (hε : ε ∈ E g h) (hδ : δ ∈ E g h) (hlt : toColex ε < toColex δ) :
    evalSeq G ε < evalSeq G δ := by
  let B := baseBound g h
  induction hn : evalB B δ - evalB B ε using Nat.strong_induction_on generalizing ε with
  | ind n ih =>
    have hεB : ε ∈ NNB B := mem_e_mem_nnb hε
    have hδB : δ ∈ NNB B := mem_e_mem_nnb hδ
    let ε' := lub (E g h) ε
    have hε' : ε' ∈ E g h := lub_mem (e_subset_nnb g h) (e_infinite hg hh) ε
    have hε'B : ε' ∈ NNB B := mem_e_mem_nnb hε'
    have hlt1 : toColex ε < toColex ε' := lt_lub (e_subset_nnb g h) (e_infinite hg hh) ε
    have hle2 : toColex ε' ≤ toColex δ := lub_le hδ hlt
    have hev1 : evalB B ε < evalB B ε' := evalB_lt_of_toColex_lt hεB hlt1
    have hev2 : evalB B ε' ≤ evalB B δ := (toColex_le_iff_evalB_le hε'B hδB).mp hle2
    have hstep : evalSeq G ε < evalSeq G ε' := evalSeq_lt_lub_e hg hh hGpos hG hinit hε
    rcases eq_or_lt_of_le hle2 with heq | hlt'
    · rwa [toColex.injective heq] at hstep
    · have ih' := ih (evalB B δ - evalB B ε') (by omega) hε' hlt' rfl
      exact lt_trans hstep ih'

/-- If `g * G 0 < G 1`, `toColex` order on `E g h` agrees strictly with `evalSeq G`. -/
theorem toColex_lt_iff_evalSeq_lt_of_initial_lt {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hGpos : ∀ k, 0 < G k) (hG : IsRecurrenceSeq g h G) (hinit : g * G 0 < G 1)
    {ε δ : ℕ →₀ ℕ} (hε : ε ∈ E g h) (hδ : δ ∈ E g h) :
    toColex ε < toColex δ ↔ evalSeq G ε < evalSeq G δ := by
  refine ⟨evalSeq_lt_of_toColex_lt_of_initial_lt hg hh hGpos hG hinit hε hδ, fun hlt ↦ ?_⟩
  rcases lt_trichotomy (toColex ε) (toColex δ) with h | h | h
  · exact h
  · rw [toColex.injective h] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact absurd (evalSeq_lt_of_toColex_lt_of_initial_lt hg hh hGpos hG hinit hδ hε h) (asymm hlt)

/-- If `g * G 0 < G 1`, non-strict `toColex` order on `E g h` agrees with `evalSeq G`. -/
theorem toColex_le_iff_evalSeq_le_of_initial_lt {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hGpos : ∀ k, 0 < G k) (hG : IsRecurrenceSeq g h G) (hinit : g * G 0 < G 1)
    {ε δ : ℕ →₀ ℕ} (hε : ε ∈ E g h) (hδ : δ ∈ E g h) :
    toColex ε ≤ toColex δ ↔ evalSeq G ε ≤ evalSeq G δ := by
  rw [← not_lt, toColex_lt_iff_evalSeq_lt_of_initial_lt hg hh hGpos hG hinit hδ hε, not_lt]

/-- Any positive recurrence sequence with `g * G 0 < G 1` has the unique expansion property. -/
theorem hasUniqueExpansion_of_initial_lt {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hGpos : ∀ k, 0 < G k) (hG : IsRecurrenceSeq g h G) (hinit : g * G 0 < G 1) :
    HasUniqueExpansion g h G := by
  rw [hasUniqueExpansion_def]
  intro ε hε δ hδ heq
  exact toColex.injective (le_antisymm
    ((toColex_le_iff_evalSeq_le_of_initial_lt hg hh hGpos hG hinit hε hδ).mpr heq.le)
    ((toColex_le_iff_evalSeq_le_of_initial_lt hg hh hGpos hG hinit hδ hε).mpr heq.ge))

/-- Unconditionally for any positive recurrence sequence `G`, `toColex` order on `Eo g h` agrees
with `evalSeq G`. -/
theorem toColex_lt_iff_evalSeq_lt_on_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hGpos : ∀ k, 0 < G k) (hG : IsRecurrenceSeq g h G) {ε δ : ℕ →₀ ℕ}
    (hε : ε ∈ Eo g h) (hδ : δ ∈ Eo g h) :
    toColex ε < toColex δ ↔ evalSeq G ε < evalSeq G δ := by
  have hε0 : ε 0 = 0 := (mem_eo_iff.mp hε).2
  have hδ0 : δ 0 = 0 := (mem_eo_iff.mp hδ).2
  have hεs : shiftLeft ε ∈ E g h := shiftLeft_mem_e (mem_eo_iff.mp hε).1
  have hδs : shiftLeft δ ∈ E g h := shiftLeft_mem_e (mem_eo_iff.mp hδ).1
  have hinit : g * G 1 < G 2 := by
    have hrec0 : G 2 = g * G 1 + h * G 0 := by simpa using isRecurrenceSeq_iff.mp hG 0
    rw [hrec0]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hh (hGpos 0))
  have heq_e : evalSeq G ε = evalSeq (fun k ↦ G (k + 1)) (shiftLeft ε) := by
    conv_lhs => rw [← prependList_head_shiftLeft ε, hε0, evalSeq_prepend_zero]
  have heq_d : evalSeq G δ = evalSeq (fun k ↦ G (k + 1)) (shiftLeft δ) := by
    conv_lhs => rw [← prependList_head_shiftLeft δ, hδ0, evalSeq_prepend_zero]
  rw [toColex_lt_iff_shiftLeft_of_head_eq (hε0.trans hδ0.symm), heq_e, heq_d]
  exact toColex_lt_iff_evalSeq_lt_of_initial_lt hg hh (fun k ↦ hGpos (k + 1))
    (isRecurrenceSeq_shift hG 1) hinit hεs hδs

/-- Non-strict `toColex` order on `Eo g h` agrees with `evalSeq G`. -/
theorem toColex_le_iff_evalSeq_le_on_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hGpos : ∀ k, 0 < G k) (hG : IsRecurrenceSeq g h G) {ε δ : ℕ →₀ ℕ}
    (hε : ε ∈ Eo g h) (hδ : δ ∈ Eo g h) :
    toColex ε ≤ toColex δ ↔ evalSeq G ε ≤ evalSeq G δ := by
  rw [← not_lt, toColex_lt_iff_evalSeq_lt_on_eo hg hh hGpos hG hδ hε, not_lt]

/-- `evalSeq G` is strictly monotone on `Eo g h` with respect to the `Colex` order. -/
theorem evalSeq_strictMonoOn_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hGpos : ∀ k, 0 < G k) (hG : IsRecurrenceSeq g h G) :
    StrictMonoOn (fun x : Colex (ℕ →₀ ℕ) ↦ evalSeq G (ofColex x)) {x | ofColex x ∈ Eo g h} :=
  fun x hx y hy hxy ↦
    (toColex_lt_iff_evalSeq_lt_on_eo hg hh hGpos hG hx hy).mp (by convert hxy <;> rfl)

/-- `evalSeq G` is injective on `Eo g h`. -/
theorem evalSeq_injOn_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hGpos : ∀ k, 0 < G k) (hG : IsRecurrenceSeq g h G) :
    Set.InjOn (evalSeq G) (Eo g h) := fun _ hε _ hδ heq ↦
  toColex.injective (le_antisymm
    ((toColex_le_iff_evalSeq_le_on_eo hg hh hGpos hG hε hδ).mpr heq.le)
    ((toColex_le_iff_evalSeq_le_on_eo hg hh hGpos hG hδ hε).mpr heq.ge))

/-! ### `HSeq` as the unique increasing fundamental sequence (`chang-2021`) -/

private theorem hseq_pos {g h : ℕ} (hg : 0 < g) (k : ℕ) : 0 < HSeq g h k :=
  (inHClass_def.mp (inHClass_HSeq hg)).1 k

private theorem isRecurrenceSeq_HSeq (g h : ℕ) : IsRecurrenceSeq g h (HSeq g h) := by
  rw [HSeq_def]
  exact isRecurrenceSeq_recSeq g h 1 (g + 1)

/-- Taking `lub (E g h)` increments `evalSeq (HSeq g h)` by `1`. -/
theorem evalSeq_lub_e_HSeq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    evalSeq (HSeq g h) (lub (E g h) ε) = evalSeq (HSeq g h) ε + 1 := by
  have hHrec : IsRecurrenceSeq g h (HSeq g h) := isRecurrenceSeq_HSeq g h
  rcases e_cases_left hε with hEp | ⟨w, hw, rfl⟩
  · rw [evalSeq_lub_ep hg hh hHrec hEp, HSeq_zero, Nat.add_comm]
  · rw [lub_em_eq hg hh hw, evalSeq_prepend_zero, evalSeq_cons,
      evalSeq_lub_ep hg hh (isRecurrenceSeq_shift hHrec 1) hw]
    simp only [zero_add, HSeq_zero, HSeq_one]
    ring

/-- Iterating `lub (E g h)` shifts `evalSeq (HSeq g h)` by `n`. -/
theorem evalSeq_HSeq_iterate_lub_of_mem {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {ε : ℕ →₀ ℕ}
    (hε : ε ∈ E g h) :
    ∀ n : ℕ, evalSeq (HSeq g h) ((lub (E g h))^[n] ε) = evalSeq (HSeq g h) ε + n
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply',
      evalSeq_lub_e_HSeq hg hh (iterate_lub_e_mem hg hh hε n),
      evalSeq_HSeq_iterate_lub_of_mem hg hh hε n, Nat.add_assoc]

/-- The `n`-th iterate `(lub (E g h))^[n] 0` evaluates under `HSeq g h` to `n`. -/
theorem evalSeq_HSeq_iterate_lub {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (n : ℕ) :
    evalSeq (HSeq g h) ((lub (E g h))^[n] 0) = n := by
  rw [evalSeq_HSeq_iterate_lub_of_mem hg hh (zero_mem_e hg hh) n, evalSeq_zero, zero_add]

/-- For `0 < g` and `0 < h`, `HSeq g h` is strictly increasing. -/
theorem strictMono_HSeq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : StrictMono (HSeq g h) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases k with _ | k
  · rw [HSeq_zero, HSeq_one]
    omega
  · rw [HSeq_add_two]
    have hg1 : HSeq g h (k + 1) ≤ g * HSeq g h (k + 1) :=
      Nat.le_mul_of_pos_left _ hg
    have hpos : 0 < h * HSeq g h k := Nat.mul_pos hh (hseq_pos hg k)
    omega

/-- For `0 < g` and `0 < h`, `HSeq g h` is a fundamental sequence for `E g h`. -/
theorem isFundamentalSeq_HSeq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    IsFundamentalSeq g h (HSeq g h) := by
  rw [isFundamentalSeq_def]
  have hinj : Set.InjOn (evalSeq (HSeq g h)) (E g h) :=
    hasUniqueExpansion_def.mp
      (hasUniqueExpansion_of_initial_lt hg hh (hseq_pos hg) (isRecurrenceSeq_HSeq g h) (by simp))
  refine ⟨fun _ _ ↦ Set.mem_univ _, hinj, fun n _ ↦ ?_⟩
  exact ⟨(lub (E g h))^[n] 0, iterate_lub_e_mem hg hh (zero_mem_e hg hh) n,
    evalSeq_HSeq_iterate_lub hg hh n⟩

/-- For `ε ∈ E g h`, `evalSeq (HSeq g h) ε < HSeq g h n` if and only if `ord ε ≤ n`. -/
theorem evalSeq_HSeq_lt_iff_ord_le {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {ε : ℕ →₀ ℕ}
    (hε : ε ∈ E g h) {n : ℕ} :
    evalSeq (HSeq g h) ε < HSeq g h n ↔ ord ε ≤ n := by
  constructor
  · intro hlt
    by_contra hgt
    have hlt_ord : n < ord ε := Nat.lt_of_not_le hgt
    have hne : ε ≠ 0 := ord_pos_iff.mp (by omega)
    let m := ord ε - 1
    have hnm : n ≤ m := by omega
    have hm_pos : 1 ≤ ε m := Nat.pos_of_ne_zero (ne_zero_ord_sub_one hne)
    have hH_le : HSeq g h n ≤ HSeq g h m := (strictMono_HSeq hg hh).monotone hnm
    have hm_le : HSeq g h m ≤ ε m * HSeq g h m := Nat.le_mul_of_pos_left _ hm_pos
    have hsum_le : ε m * HSeq g h m ≤ evalSeq (HSeq g h) ε := by
      rw [evalSeq_eq_sum_range (le_refl (ord ε))]
      exact Finset.single_le_sum (f := fun k ↦ ε k * HSeq g h k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : m < ord ε))
    omega
  · intro hord
    have hsing : Finsupp.single n 1 ∈ E g h := mem_e_single hg hh
    have hcolex : toColex ε < toColex (Finsupp.single n 1) :=
      toColex_lt_of_ord_lt (by rw [ord_single one_ne_zero]; omega)
    have hlt := (toColex_lt_iff_evalSeq_lt_of_initial_lt hg hh (hseq_pos hg)
      (isRecurrenceSeq_HSeq g h) (by simp) hε hsing).mp hcolex
    simpa using hlt

/-- For `ε ∈ E g h`, `evalSeq (HSeq g h) ε ≤ HSeq g h n - 1` if and only if `ord ε ≤ n`. -/
theorem evalSeq_HSeq_le_sub_one_iff_ord_le {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {ε : ℕ →₀ ℕ}
    (hε : ε ∈ E g h) {n : ℕ} :
    evalSeq (HSeq g h) ε ≤ HSeq g h n - 1 ↔ ord ε ≤ n := by
  have hpos : 0 < HSeq g h n := hseq_pos hg n
  rw [← evalSeq_HSeq_lt_iff_ord_le hg hh hε]
  omega

/-- Every fundamental sequence for `E g h` is strictly positive termwise. -/
theorem pos_of_isFundamentalSeq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : IsFundamentalSeq g h G) (k : ℕ) : 0 < G k := by
  by_contra h0
  have hGk : G k = 0 := by omega
  have heq : evalSeq G (Finsupp.single k 1) = evalSeq G 0 := by
    simp [hGk]
  have hinj := (isFundamentalSeq_def.mp hG).injOn
  have hsing := hinj (mem_e_single hg hh) (zero_mem_e hg hh) heq
  exact Finsupp.single_ne_zero.mpr one_ne_zero hsing

/-- `HSeq g h` is the unique nondecreasing fundamental sequence for `E g h`. -/
theorem eq_HSeq_of_monotone_isFundamentalSeq {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hGmono : Monotone G) (hG : IsFundamentalSeq g h G) :
    G = HSeq g h := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have heval_eq : ∀ ε, ord ε ≤ n → evalSeq G ε = evalSeq (HSeq g h) ε := by
      intro ε hord
      rw [evalSeq_eq_sum_range hord, evalSeq_eq_sum_range hord]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
    have hge_of_ord : ∀ δ, n < ord δ → G n ≤ evalSeq G δ := by
      intro δ hord
      have hne : δ ≠ 0 := ord_pos_iff.mp (by omega)
      let k := ord δ - 1
      have hk_ge : n ≤ k := by omega
      have hdk : 1 ≤ δ k := Nat.pos_of_ne_zero (ne_zero_ord_sub_one hne)
      have hsum : δ k * G k ≤ evalSeq G δ := by
        rw [evalSeq_eq_sum_range (le_refl (ord δ))]
        exact Finset.single_le_sum (f := fun j ↦ δ j * G j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : k < ord δ))
      exact le_trans (hGmono hk_ge) (le_trans (Nat.le_mul_of_pos_left _ hdk) hsum)
    have hG_le_H : G n ≤ HSeq g h n := by
      rcases (isFundamentalSeq_def.mp hG).surjOn (Set.mem_univ (HSeq g h n)) with
        ⟨δ, hδ, hδ_eval⟩
      have hord_gt : n < ord δ := by
        by_contra hle
        have hord_le : ord δ ≤ n := Nat.le_of_not_lt hle
        have hlt := (evalSeq_HSeq_lt_iff_ord_le hg hh hδ).mpr hord_le
        rw [← heval_eq δ hord_le, hδ_eval] at hlt
        exact lt_irrefl _ hlt
      simpa [hδ_eval] using hge_of_ord δ hord_gt
    have hH_le_G : HSeq g h n ≤ G n := by
      by_contra hlt
      have hlt' : G n < HSeq g h n := Nat.lt_of_not_le hlt
      have hHfund := isFundamentalSeq_HSeq (g := g) (h := h) hg hh
      rcases (isFundamentalSeq_def.mp hHfund).surjOn (Set.mem_univ (G n)) with ⟨ε, hε, hε_eval⟩
      have hord_le : ord ε ≤ n :=
        (evalSeq_HSeq_lt_iff_ord_le hg hh hε).mp (hε_eval ▸ hlt')
      have hG_eq : evalSeq G ε = G n := by rw [heval_eq ε hord_le, hε_eval]
      have hsing : Finsupp.single n 1 ∈ E g h := mem_e_single hg hh
      have hsing_eval : evalSeq G (Finsupp.single n 1) = G n := by simp
      have hne : ε ≠ Finsupp.single n 1 := by
        intro heq
        have := congrArg ord heq
        rw [ord_single one_ne_zero] at this
        omega
      exact hne ((isFundamentalSeq_def.mp hG).injOn hε hsing (hG_eq.trans hsing_eval.symm))
    exact le_antisymm hG_le_H hH_le_G

/-- `HSeq g h` is the unique strictly increasing fundamental sequence for `E g h`. -/
theorem eq_HSeq_of_strictMono_isFundamentalSeq {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hGmono : StrictMono G) (hG : IsFundamentalSeq g h G) :
    G = HSeq g h :=
  eq_HSeq_of_monotone_isFundamentalSeq hg hh hGmono.monotone hG

/-! ### Splitting, shift bijection `s`, and `lub` on `Eo` (`lem:split`, `lem:s-function`,
`lem:find-lub-o`, `exm:lub-o`) -/

/-- Shifting any tuple in `Eo g h` left lands in `E g h`. -/
theorem shiftLeft_mem_e_of_eo {g h : ℕ} {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) :
    shiftLeft ε ∈ E g h :=
  shiftLeft_mem_e (mem_eo_iff.mp hε).1

/-- Prepending `0` to any tuple in `E g h` yields a tuple in `Eo g h`. -/
theorem prependList_zero_mem_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {w : ℕ →₀ ℕ}
    (hw : w ∈ E g h) : prependList [0] w ∈ Eo g h := by
  refine mem_eo_iff.mpr ⟨mem_e_iff.mpr (.inl ?_), by simp⟩
  rcases e_cases_left hw with hEp | ⟨v, hv, rfl⟩
  · exact prependList_mem_ep (isEpList_cons_single hg .nil) hEp
  · rw [← prependList_append]
    exact prependList_mem_ep (isEpList_cons_pair hh .nil) hv

/-- Taking the tail tuple `tailTuple ε` of any `ε ∈ E g h` lands in `Eo g h`. -/
theorem tailTuple_mem_eo {g h : ℕ} {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    tailTuple ε ∈ Eo g h := by
  have hg : 0 < g := by
    rcases mem_e_iff.mp hε with hEp | hEm
    · exact (mem_ep_def.mp hEp).1
    · exact (mem_em_def.mp hEm).1
  have hh : 0 < h := by
    rcases mem_e_iff.mp hε with hEp | hEm
    · exact (mem_ep_def.mp hEp).2.1
    · exact (mem_em_def.mp hEm).2.1
  rw [tailTuple_def]
  exact prependList_zero_mem_eo hg hh (shiftLeft_mem_e hε)

/-- Body-tail splitting for distinct tuples in `E g h` with equal `evalSeq G` evaluation. -/
theorem split_of_evalSeq_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hGpos : ∀ k, 0 < G k) (hG : IsRecurrenceSeq g h G) {ε δ : ℕ →₀ ℕ}
    (hε : ε ∈ E g h) (hδ : δ ∈ E g h) (hlt : toColex ε < toColex δ)
    (heq : evalSeq G ε = evalSeq G δ) :
    tailTuple ε ∈ Eo g h ∧
      tailTuple δ ∈ Eo g h ∧
      toColex (tailTuple ε) < toColex (tailTuple δ) ∧
      δ 0 < ε 0 ∧
      (ε 0 - δ 0) * G 0 = evalSeq G (tailTuple δ) - evalSeq G (tailTuple ε) ∧
      0 < evalSeq G (tailTuple δ) - evalSeq G (tailTuple ε) := by
  have hε_tail : tailTuple ε ∈ Eo g h := tailTuple_mem_eo hε
  have hδ_tail : tailTuple δ ∈ Eo g h := tailTuple_mem_eo hδ
  have hle_tail : toColex (tailTuple ε) ≤ toColex (tailTuple δ) := by
    rcases toColex_lt_iff.mp hlt with ⟨m, hm, hgt⟩
    rcases m with _ | m
    · have hteq : tailTuple ε = tailTuple δ := by
        ext k
        cases k with
        | zero => simp
        | succ k => simp [hgt (k + 1) (Nat.succ_pos k)]
      rw [hteq]
    · refine le_of_lt (toColex_lt_iff.mpr ⟨m + 1, by simpa using hm, fun k hk ↦ ?_⟩)
      rcases k with _ | k
      · omega
      · simpa using hgt (k + 1) hk
  have hdecomp : ∀ τ : ℕ →₀ ℕ, evalSeq G τ = τ 0 * G 0 + evalSeq G (tailTuple τ) := by
    intro τ
    conv_lhs => rw [← headTuple_add_tailTuple τ, evalSeq_add, headTuple_def, evalSeq_single]
  have heq_sum : ε 0 * G 0 + evalSeq G (tailTuple ε) =
      δ 0 * G 0 + evalSeq G (tailTuple δ) := by
    rw [← hdecomp ε, ← hdecomp δ, heq]
  have hlt_tail : toColex (tailTuple ε) < toColex (tailTuple δ) := by
    rcases eq_or_lt_of_le hle_tail with hteq | htlt
    · exfalso
      have hteq' : tailTuple ε = tailTuple δ := toColex.injective hteq
      rw [hteq'] at heq_sum
      have h0eq : ε 0 = δ 0 := mul_right_cancel₀ (hGpos 0).ne' (by omega)
      have hfull : ε = δ := by
        rw [← headTuple_add_tailTuple ε, ← headTuple_add_tailTuple δ, headTuple_def,
          headTuple_def, h0eq, hteq']
      rw [hfull] at hlt
      exact lt_irrefl _ hlt
    · exact htlt
  have heval_lt : evalSeq G (tailTuple ε) < evalSeq G (tailTuple δ) :=
    (toColex_lt_iff_evalSeq_lt_on_eo hg hh hGpos hG hε_tail hδ_tail).mp hlt_tail
  have h0_lt : δ 0 < ε 0 := by
    have hmul_lt : δ 0 * G 0 < ε 0 * G 0 := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hdiff : (ε 0 - δ 0) * G 0 = evalSeq G (tailTuple δ) - evalSeq G (tailTuple ε) := by
    rw [Nat.sub_mul]
    omega
  exact ⟨hε_tail, hδ_tail, hlt_tail, h0_lt, hdiff, by omega⟩

/-- `shiftLeft` is a bijection from `Eo g h` onto `E g h`. -/
theorem shiftLeft_bijOn_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    Set.BijOn shiftLeft (Eo g h) (E g h) := by
  refine ⟨fun _ hε ↦ shiftLeft_mem_e_of_eo hε, fun ε hε δ hδ heq ↦ ?_, fun w hw ↦ ?_⟩
  · rw [← prependList_head_shiftLeft ε, ← prependList_head_shiftLeft δ,
      (mem_eo_iff.mp hε).2, (mem_eo_iff.mp hδ).2, heq]
  · refine ⟨prependList [0] w, prependList_zero_mem_eo hg hh hw, ?_⟩
    simp

/-- `shiftLeft` preserves and reflects `Colex` order on `Eo g h`. -/
theorem toColex_lt_iff_shiftLeft_of_eo {g h : ℕ} {ε δ : ℕ →₀ ℕ}
    (hε : ε ∈ Eo g h) (hδ : δ ∈ Eo g h) :
    toColex ε < toColex δ ↔ toColex (shiftLeft ε) < toColex (shiftLeft δ) :=
  toColex_lt_iff_shiftLeft_of_head_eq ((mem_eo_iff.mp hε).2.trans (mem_eo_iff.mp hδ).2.symm)

/-- Non-strict `Colex` order is preserved and reflected by `shiftLeft` on `Eo g h`. -/
theorem toColex_le_iff_shiftLeft_of_eo {g h : ℕ} {ε δ : ℕ →₀ ℕ}
    (hε : ε ∈ Eo g h) (hδ : δ ∈ Eo g h) :
    toColex ε ≤ toColex δ ↔ toColex (shiftLeft ε) ≤ toColex (shiftLeft δ) := by
  rw [← not_lt, toColex_lt_iff_shiftLeft_of_eo hδ hε, not_lt]

/-- `lub (Eo g h) ε` lies in `Eo g h`. -/
theorem lub_eo_mem {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (ε : ℕ →₀ ℕ) :
    lub (Eo g h) ε ∈ Eo g h :=
  lub_mem (eo_subset_nnb g h) (eo_infinite hg hh) ε

/-- `ε < lub (Eo g h) ε` in `Colex` order. -/
theorem lt_lub_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (ε : ℕ →₀ ℕ) :
    toColex ε < toColex (lub (Eo g h) ε) :=
  lt_lub (eo_subset_nnb g h) (eo_infinite hg hh) ε

/-- Iterating `lub (Eo g h)` stays inside `Eo g h`. -/
theorem iterate_lub_eo_mem {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {ε : ℕ →₀ ℕ}
    (hε : ε ∈ Eo g h) : ∀ n : ℕ, (lub (Eo g h))^[n] ε ∈ Eo g h
  | 0 => hε
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact lub_eo_mem hg hh _

/-- `shiftLeft` commutes with `lub` from `Eo g h` to `E g h`. -/
theorem shiftLeft_lub_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {ε : ℕ →₀ ℕ}
    (hε : ε ∈ Eo g h) :
    shiftLeft (lub (Eo g h) ε) = lub (E g h) (shiftLeft ε) := by
  have hlub_eo : lub (Eo g h) ε ∈ Eo g h := lub_eo_mem hg hh ε
  have hlub_e : lub (E g h) (shiftLeft ε) ∈ E g h :=
    lub_mem (e_subset_nnb g h) (e_infinite hg hh) (shiftLeft ε)
  have h1 : toColex (lub (E g h) (shiftLeft ε)) ≤ toColex (shiftLeft (lub (Eo g h) ε)) := by
    refine lub_le (shiftLeft_mem_e_of_eo hlub_eo) ?_
    exact (toColex_lt_iff_shiftLeft_of_eo hε hlub_eo).mp (lt_lub_eo hg hh ε)
  have h2 : toColex (shiftLeft (lub (Eo g h) ε)) ≤ toColex (lub (E g h) (shiftLeft ε)) := by
    let v' := prependList [0] (lub (E g h) (shiftLeft ε))
    have hv' : v' ∈ Eo g h := prependList_zero_mem_eo hg hh hlub_e
    have hshv' : shiftLeft v' = lub (E g h) (shiftLeft ε) := by simp [v']
    have hεv' : toColex ε < toColex v' := by
      rw [toColex_lt_iff_shiftLeft_of_eo hε hv', hshv']
      exact lt_lub (e_subset_nnb g h) (e_infinite hg hh) (shiftLeft ε)
    have hle := (toColex_le_iff_shiftLeft_of_eo hlub_eo hv').mp (lub_le hv' hεv')
    rwa [hshv'] at hle
  exact toColex.injective (le_antisymm h2 h1)

/-- `lub (Eo g h) ε` equals `prependList [0] (lub (E g h) (shiftLeft ε))`. -/
theorem lub_eo_eq_prependList_lub_e {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {ε : ℕ →₀ ℕ}
    (hε : ε ∈ Eo g h) :
    lub (Eo g h) ε = prependList [0] (lub (E g h) (shiftLeft ε)) := by
  have hlub_eo : lub (Eo g h) ε ∈ Eo g h := lub_eo_mem hg hh ε
  rw [← prependList_head_shiftLeft (lub (Eo g h) ε), (mem_eo_iff.mp hlub_eo).2,
    shiftLeft_lub_eo hg hh hε]

/-- When `ε ∈ Eo g h` and `shiftLeft ε ∈ Ep g h`, `lub (Eo g h)` adds `G 1` to `evalSeq G ε`. -/
theorem evalSeq_lub_eo_of_ep {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : IsRecurrenceSeq g h G) {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h)
    (hsh : shiftLeft ε ∈ Ep g h) :
    evalSeq G (lub (Eo g h) ε) = G 1 + evalSeq G ε := by
  have hε0 : ε 0 = 0 := (mem_eo_iff.mp hε).2
  have heq_ε : evalSeq G ε = evalSeq (fun k ↦ G (k + 1)) (shiftLeft ε) := by
    conv_lhs => rw [← prependList_head_shiftLeft ε, hε0, evalSeq_prepend_zero]
  rw [lub_eo_eq_prependList_lub_e hg hh hε, evalSeq_prepend_zero,
    evalSeq_lub_ep hg hh (isRecurrenceSeq_shift hG 1) hsh, heq_ε]

/-- When `ε ∈ Eo g h` and `shiftLeft ε ∈ Em g h`, `lub (Eo g h)` adds `h * G 0` to `evalSeq G ε`.
-/
theorem evalSeq_lub_eo_of_em {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : IsRecurrenceSeq g h G) {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h)
    (hsh : shiftLeft ε ∈ Em g h) :
    evalSeq G (lub (Eo g h) ε) = h * G 0 + evalSeq G ε := by
  rcases mem_em_def.mp hsh with ⟨_, _, hsh0, hw⟩
  let w := shiftLeft (shiftLeft ε)
  have hsh_eq : shiftLeft ε = prependList [g] w := by
    rw [← prependList_head_shiftLeft (shiftLeft ε), hsh0]
  have hε_eq : ε = prependList [0] (prependList [g] w) := by
    rw [← prependList_head_shiftLeft ε, (mem_eo_iff.mp hε).2, hsh_eq]
  have hrec0 : G 2 = g * G 1 + h * G 0 := by
    simpa using isRecurrenceSeq_iff.mp hG 0
  have hev_lhs : evalSeq G (lub (Eo g h) ε) =
      G 2 + evalSeq (fun k ↦ G (k + 2)) w := by
    rw [lub_eo_eq_prependList_lub_e hg hh hε, hsh_eq, lub_em_eq hg hh hw,
      evalSeq_prepend_zero, evalSeq_prepend_zero]
    simpa only [Nat.add_assoc] using evalSeq_lub_ep hg hh (isRecurrenceSeq_shift hG 2) hw
  have hev_rhs : evalSeq G ε = g * G 1 + evalSeq (fun k ↦ G (k + 2)) w := by
    conv_lhs => rw [hε_eq]
    rw [evalSeq_prepend_zero, evalSeq_cons]
  rw [hev_lhs, hev_rhs, hrec0]
  ring

/-- `lub (Eo g h) ε` is the first positive `lub (E g h)`-iterate of `ε` landing back in `Eo g h`.
-/
theorem exists_iterate_lub_e_eq_lub_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {ε : ℕ →₀ ℕ}
    (hε : ε ∈ Eo g h) :
    ∃ n : ℕ, 0 < n ∧ (∀ k, 0 < k → k < n → (lub (E g h))^[k] ε ∉ Eo g h) ∧
      lub (Eo g h) ε = (lub (E g h))^[n] ε := by
  classical
  have hεE : ε ∈ E g h := (mem_eo_iff.mp hε).1
  let τ := lub (Eo g h) ε
  have hτ : τ ∈ Eo g h := lub_eo_mem hg hh ε
  have hτE : τ ∈ E g h := (mem_eo_iff.mp hτ).1
  have heval_lt : evalSeq (HSeq g h) ε < evalSeq (HSeq g h) τ :=
    (toColex_lt_iff_evalSeq_lt_of_initial_lt hg hh (hseq_pos hg)
      (isRecurrenceSeq_HSeq g h) (by simp) hεE hτE).mp (lt_lub_eo hg hh ε)
  let m := evalSeq (HSeq g h) τ - evalSeq (HSeq g h) ε
  have hm_eq : (lub (E g h))^[m] ε = τ :=
    (isFundamentalSeq_def.mp (isFundamentalSeq_HSeq hg hh)).injOn
      (iterate_lub_e_mem hg hh hεE m) hτE
      (by rw [evalSeq_HSeq_iterate_lub_of_mem hg hh hεE m]; omega)
  have hex : ∃ n, 0 < n ∧ (lub (E g h))^[n] ε ∈ Eo g h := ⟨m, by omega, hm_eq ▸ hτ⟩
  let n := Nat.find hex
  obtain ⟨hn_pos, hn_eo⟩ := Nat.find_spec hex
  have hn_le_m : n ≤ m := Nat.find_min' hex ⟨by omega, hm_eq ▸ hτ⟩
  have hn_le_τ : toColex ((lub (E g h))^[n] ε) ≤ toColex τ := by
    rw [toColex_le_iff_evalSeq_le_of_initial_lt hg hh (hseq_pos hg)
        (isRecurrenceSeq_HSeq g h) (by simp) (iterate_lub_e_mem hg hh hεE n) hτE,
      evalSeq_HSeq_iterate_lub_of_mem hg hh hεE n]
    omega
  have hε_lt_n : toColex ε < toColex ((lub (E g h))^[n] ε) := by
    rw [toColex_lt_iff_evalSeq_lt_of_initial_lt hg hh (hseq_pos hg)
        (isRecurrenceSeq_HSeq g h) (by simp) hεE (iterate_lub_e_mem hg hh hεE n),
      evalSeq_HSeq_iterate_lub_of_mem hg hh hεE n]
    omega
  refine ⟨n, hn_pos, fun k hk1 hk2 heok ↦ Nat.find_min hex hk2 ⟨hk1, heok⟩,
    toColex.injective (le_antisymm (lub_le hn_eo hε_lt_n) hn_le_τ)⟩

private theorem ofList_cons_eq_prependList (a : ℕ) (l : List ℕ) :
    ofList (a :: l) = prependList [a] (ofList l) := by
  ext i
  cases i with
  | zero => simp
  | succ i => simp

/-- Worked successor evaluation example for `(g, h) = (2, 1)` on
`ε = ofList [0, 2, 0, 2, 0, 2, 0, 1, 1]`. -/
theorem example_lub_eo_2_1 :
    let ε := ofList [0, 2, 0, 2, 0, 2, 0, 1, 1]
    ε ∈ Eo 2 1 ∧
      shiftLeft ε = ofList [2, 0, 2, 0, 2, 0, 1, 1] ∧
      lub (E 2 1) (shiftLeft ε) = ofList [0, 0, 0, 0, 0, 1, 1, 1] ∧
      lub (Eo 2 1) ε = ofList [0, 0, 0, 0, 0, 0, 1, 1, 1] := by
  intro ε
  have h2 : 0 < (2 : ℕ) := Nat.zero_lt_two
  have h1 : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hsuf_list : IsEpList 2 1 [0, 2, 0, 2, 0, 1, 1] :=
    isEpList_cons_pair h1 (isEpList_cons_pair h1
      (isEpList_cons_single h2 (isEpList_cons_single Nat.one_lt_two
        (isEpList_cons_single Nat.one_lt_two .nil))))
  have hsuf : ofList [0, 2, 0, 2, 0, 1, 1] ∈ Ep 2 1 :=
    (ofList_mem_ep_iff h2 h1 _).mpr hsuf_list
  have hsh_em : ofList [2, 0, 2, 0, 2, 0, 1, 1] ∈ E 2 1 := by
    rw [ofList_cons_eq_prependList, mem_e_iff]
    exact .inr (prependList_mem_em hsuf)
  have hε_eq : ε = prependList [0] (ofList [2, 0, 2, 0, 2, 0, 1, 1]) :=
    ofList_cons_eq_prependList 0 [2, 0, 2, 0, 2, 0, 1, 1]
  have hε_eo : ε ∈ Eo 2 1 := by
    rw [hε_eq]
    exact prependList_zero_mem_eo h2 h1 hsh_em
  have hsh_eq : shiftLeft ε = ofList [2, 0, 2, 0, 2, 0, 1, 1] := by
    rw [hε_eq, shiftLeft_prependList_cons, prependList_nil]
  have hlub_sh : lub (E 2 1) (shiftLeft ε) = ofList [0, 0, 0, 0, 0, 1, 1, 1] := by
    rw [hsh_eq]
    exact example_lub_2_1.2.2.2.2.2.1
  have hlub_eo : lub (Eo 2 1) ε = ofList [0, 0, 0, 0, 0, 0, 1, 1, 1] := by
    rw [lub_eo_eq_prependList_lub_e h2 h1 hε_eo, hlub_sh, ← ofList_cons_eq_prependList]
  exact ⟨hε_eo, hsh_eq, hlub_sh, hlub_eo⟩

end Papers.arxiv_2609_06795
