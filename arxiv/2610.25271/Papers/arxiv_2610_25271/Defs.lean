module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, Xiangneng Zeng, "Inverse
   Zero-Sum Problems of Erdős--Ginzburg--Ziv constant: Property C and Property D conjectures",
   arXiv:2610.25271, https://arxiv.org/abs/2610.25271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent

import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv

/-!
# Zero-Sum Constants, Short Zero-Sum Sequences, and Property C / Property D

This module develops the foundational zero-sum sequence operations, extremal constants, and
inverse multiplicity predicates over finite abelian groups formalized under standard Lean axioms
for `arXiv:2610.25271` (*Inverse Zero-Sum Problems of Erdős--Ginzburg--Ziv constant: Property C
and Property D conjectures*, by Guoqing Wang and Xiangneng Zeng).

Sequences over an additive group `G` (elements of the free abelian monoid $\mathcal{F}(G)$) are
modeled canonically as `Multiset G`, with core operations defined without requiring
`[DecidableEq G]` on signatures. Over finite abelian groups, we define the Erdős--Ginzburg--Ziv
constant $\mathsf{s}(G)$ (`egzConstant`) and short zero-sum constant $\eta(G)$ (`etaConstant`),
formulate `HasPropertyC`, `HasPropertyD`, `PropertyCConjecture`, and `PropertyDConjecture`,
establish the zero-padding inequality $\eta(G) \le \mathsf{s}(G) - \exp(G) + 1$, the
translation-deletion lower bound for $\eta(G)$, the general implication from Property D to
$\mathsf{s}(G) = \eta(G) + \exp(G) - 1$ and Property C, and the exponent and cyclic
Erdős--Ginzburg--Ziv evaluations on `ZMod n` and `Fin r → ZMod n`.

## Main declarations

* `Papers.arxiv_2610_25271.seqMult`, `Papers.arxiv_2610_25271.seqSupport`,
  `Papers.arxiv_2610_25271.seqErase`: multiplicity $\mathsf{v}_g(S)$, support $\mathrm{supp}(S)$,
  and complementary sequence $T^{-1} S$ on `Multiset G` without `[DecidableEq G]`.
* `Papers.arxiv_2610_25271.subseqSumSet`, `Papers.arxiv_2610_25271.HasZeroSumSubseq`,
  `Papers.arxiv_2610_25271.IsZeroSumSeq`, `Papers.arxiv_2610_25271.IsMinimalZeroSumSeq`,
  `Papers.arxiv_2610_25271.IsShortZeroSum`, `Papers.arxiv_2610_25271.HasShortZeroSumSubseq`:
  $k$-term subsequence sumset $\Sigma_k(S)$, $k$-term zero-sum subsequences, minimal zero-sum
  sequences, short zero-sum sequences, and zero-padding equivalence.
* `Papers.arxiv_2610_25271.egzConstant`, `Papers.arxiv_2610_25271.etaConstant`: the
  Erdős--Ginzburg--Ziv constant $\mathsf{s}(G)$ and short zero-sum constant $\eta(G)$.
* `Papers.arxiv_2610_25271.HasPropertyC`, `Papers.arxiv_2610_25271.HasPropertyD`,
  `Papers.arxiv_2610_25271.PropertyCConjecture`, `Papers.arxiv_2610_25271.PropertyDConjecture`:
  uniform $(n - 1)$-multiplicity extremal predicates and conjectures on $C_n^r$.
* `Papers.arxiv_2610_25271.etaConstant_le_egzConstant_sub_exponent_add_one`,
  `Papers.arxiv_2610_25271.not_hasShortZeroSumSubseq_erase_zero_translate`,
  `Papers.arxiv_2610_25271.HasPropertyD.egzConstant_eq_etaConstant_add`,
  `Papers.arxiv_2610_25271.HasPropertyD.hasPropertyC`: zero-padding inequality, translation and
  zero-deletion lemma, and general implication from Property D to Property C.
* `Papers.arxiv_2610_25271.exponent_pos_of_finite`,
  `Papers.arxiv_2610_25271.exponent_zmod`, `Papers.arxiv_2610_25271.exponent_pi_zmod`,
  `Papers.arxiv_2610_25271.egzConstant_zmod`: positivity of exponent on finite abelian groups,
  exponent of `ZMod n` and `Fin r → ZMod n`, and evaluation $\mathsf{s}(C_n) = 2n - 1$.

## Source correspondence

* Section 1 (Introduction, lines 73--90): `egzConstant`, `etaConstant`, `egzConstant_zmod`.
* Conjecture A (, lines 109--115) & Conjecture B (, lines 122--128):
  `HasPropertyC`, `HasPropertyD`, `PropertyCConjecture`, `PropertyDConjecture`.
* Section 1 (lines 131--136, 161--165): `HasPropertyD.exists_nodup`,
  `HasPropertyC.exists_nodup_and_zero_notMem`, `HasPropertyD.egzConstant_eq_etaConstant_add`,
  `HasPropertyD.hasPropertyC`.
* Section 2 (, lines 229--248): `seqMult`, `seqSupport`, `seqErase`,
  `subseqSumSet`, `HasZeroSumSubseq`, `IsZeroSumSeq`, `IsMinimalZeroSumSeq`, `IsShortZeroSum`,
  `HasShortZeroSumSubseq`, `hasZeroSumSubseq_exponent_map_add_iff`.
* Equation (2) (, lines 302--306):
  `hasZeroSumSubseq_exponent_add_replicate_zero_iff`,
  `etaConstant_le_egzConstant_sub_exponent_add_one`,
  `etaConstant_add_exponent_sub_one_le_egzConstant`.
* Lemma 3.4 (, lines 311--328):
  `not_hasShortZeroSumSubseq_erase_zero_translate`,
  `int_le_etaConstant_of_seqMult_eq_exponent_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25271

/-! ### Sequence multiplicity, support, complementary erasure, and multiset decompositions -/

/-- The multiplicity $\mathsf{v}_g(S)$ of an element `g` in a sequence `S : Multiset G`, defined
classically without requiring a `[DecidableEq G]` instance on signatures. -/
noncomputable def seqMult {G : Type*} (g : G) (S : Multiset G) : ℕ :=
  @Multiset.count G (Classical.decEq G) g S

/-- Definitional expansion of `seqMult`. -/
theorem seqMult_def {G : Type*} (g : G) (S : Multiset G) :
    seqMult g S = @Multiset.count G (Classical.decEq G) g S := by rfl

/-- Whenever `[DecidableEq G]` is available, `seqMult g S` coincides with `Multiset.count g S`. -/
@[simp, grind =]
theorem seqMult_eq_count {G : Type*} [DecidableEq G] (g : G) (S : Multiset G) :
    seqMult g S = Multiset.count g S := by
  rw [seqMult_def]
  congr 1

/-- Every element has multiplicity `0` in the empty sequence `0`. -/
@[simp]
theorem seqMult_zero {G : Type*} (g : G) : seqMult g (0 : Multiset G) = 0 := by
  classical simp

/-- The multiplicity of `g` in the singleton sequence `{g}` is `1`. -/
@[simp]
theorem seqMult_singleton_self {G : Type*} (g : G) : seqMult g ({g} : Multiset G) = 1 := by
  classical simp

/-- The multiplicity of `g` in `{h}` is `0` when `g ≠ h`. -/
theorem seqMult_singleton_of_ne {G : Type*} {g h : G} (hne : g ≠ h) :
    seqMult g ({h} : Multiset G) = 0 := by
  classical simp [hne]

/-- Adding an occurrence of `g` increments `seqMult g` by `1`. -/
@[simp]
theorem seqMult_cons_self {G : Type*} (g : G) (S : Multiset G) :
    seqMult g (g ::ₘ S) = seqMult g S + 1 := by
  classical simp

/-- Adding an occurrence of `h ≠ g` leaves `seqMult g` unchanged. -/
theorem seqMult_cons_of_ne {G : Type*} {g h : G} (hne : g ≠ h) (S : Multiset G) :
    seqMult g (h ::ₘ S) = seqMult g S := by
  classical simp [Multiset.count_cons_of_ne hne]

/-- Multiplicity is additive under sequence concatenation `S + T`. -/
@[simp]
theorem seqMult_add {G : Type*} (g : G) (S T : Multiset G) :
    seqMult g (S + T) = seqMult g S + seqMult g T := by
  classical simp

/-- Repeating a sequence `S` `k` times scales every multiplicity by `k`. -/
@[simp]
theorem seqMult_nsmul {G : Type*} (g : G) (k : ℕ) (S : Multiset G) :
    seqMult g (k • S) = k * seqMult g S := by
  classical simp

/-- The multiplicity of `g` in `Multiset.replicate k g` is `k`. -/
@[simp]
theorem seqMult_replicate_self {G : Type*} (g : G) (k : ℕ) :
    seqMult g (Multiset.replicate k g) = k := by
  classical simp

/-- The multiplicity of `g` in `Multiset.replicate k h` is `0` when `g ≠ h`. -/
theorem seqMult_replicate_of_ne {G : Type*} {g h : G} (hne : g ≠ h) (k : ℕ) :
    seqMult g (Multiset.replicate k h) = 0 := by
  classical simp [Multiset.count_replicate, hne.symm]

/-- An element `g` has positive multiplicity in `S` if and only if `g ∈ S`. -/
theorem seqMult_pos_iff {G : Type*} {g : G} {S : Multiset G} :
    0 < seqMult g S ↔ g ∈ S := by
  classical simp [Multiset.count_pos]

/-- An element `g` has multiplicity `0` in `S` if and only if `g ∉ S`. -/
theorem seqMult_eq_zero_iff {G : Type*} {g : G} {S : Multiset G} :
    seqMult g S = 0 ↔ g ∉ S := by
  classical simp

/-- Monotonicity of `seqMult` with respect to subsequence inclusion `≤`. -/
theorem seqMult_le_of_le {G : Type*} (g : G) {S T : Multiset G} (h : S ≤ T) :
    seqMult g S ≤ seqMult g T := by
  classical simpa using Multiset.count_le_of_le g h

/-- Characterization of subsequence inclusion `T ≤ S` via pointwise multiplicity bounds. -/
theorem le_iff_forall_seqMult_le {G : Type*} {T S : Multiset G} :
    T ≤ S ↔ ∀ g : G, seqMult g T ≤ seqMult g S := by
  classical simpa using Multiset.le_iff_count

/-- Extensionality of sequences via pointwise multiplicities. -/
theorem eq_iff_forall_seqMult_eq {G : Type*} {S T : Multiset G} :
    S = T ↔ ∀ g : G, seqMult g S = seqMult g T := by
  classical simpa using Multiset.ext

/-- `Multiset.replicate k g` is a subsequence of `S` if and only if `k ≤ seqMult g S`. -/
theorem replicate_le_iff_le_seqMult {G : Type*} {k : ℕ} {g : G} {S : Multiset G} :
    Multiset.replicate k g ≤ S ↔ k ≤ seqMult g S := by
  classical
  simpa [eq_comm] using (Multiset.le_count_iff_replicate_le (a := g) (s := S) (n := k)).symm

/-- A sequence `S` is squarefree (`Nodup`) if and only if every element has multiplicity at most
`1`. -/
theorem nodup_iff_seqMult_le_one {G : Type*} {S : Multiset G} :
    S.Nodup ↔ ∀ g : G, seqMult g S ≤ 1 := by
  classical simpa using Multiset.nodup_iff_count_le_one (s := S)

/-- Any element belonging to a squarefree sequence `S` has multiplicity `1` in `S`. -/
theorem seqMult_eq_one_of_mem_of_nodup {G : Type*} {g : G} {S : Multiset G}
    (hnd : S.Nodup) (hg : g ∈ S) : seqMult g S = 1 := by
  have hle : seqMult g S ≤ 1 := nodup_iff_seqMult_le_one.mp hnd g
  have hpos : 0 < seqMult g S := seqMult_pos_iff.mpr hg
  omega

/-- The multiplicity of any element in `S` is at most `S.card`. -/
theorem seqMult_le_card {G : Type*} (g : G) (S : Multiset G) : seqMult g S ≤ S.card := by
  classical simpa using Multiset.count_le_card g S

/-- Injective maps preserve sequence multiplicities. -/
theorem seqMult_map_injective {G H : Type*} {f : G → H} (hf : Function.Injective f) (g : G)
    (S : Multiset G) : seqMult (f g) (S.map f) = seqMult g S := by
  classical simpa using Multiset.count_map_eq_count' f S hf g

/-- If `b` is outside the image of `S` under `f`, its multiplicity in `S.map f` is `0`. -/
theorem seqMult_map_eq_zero_of_forall_ne {G H : Type*} (f : G → H) {S : Multiset G} {b : H}
    (hb : ∀ x ∈ S, f x ≠ b) : seqMult b (S.map f) = 0 := by
  rw [seqMult_eq_zero_iff, Multiset.mem_map]
  rintro ⟨x, hx, rfl⟩
  exact hb x hx rfl

/-- The support $\mathrm{supp}(S)$ of a sequence `S : Multiset G`, consisting of all group elements
occurring in `S` with positive multiplicity. -/
def seqSupport {G : Type*} (S : Multiset G) : Set G :=
  {g : G | g ∈ S}

/-- Definitional expansion of `seqSupport`. -/
theorem seqSupport_def {G : Type*} (S : Multiset G) : seqSupport S = {g : G | g ∈ S} := by rfl

/-- Membership in `seqSupport S` is equivalent to multiset membership in `S`. -/
@[simp, grind =]
theorem mem_seqSupport_iff {G : Type*} {S : Multiset G} {g : G} :
    g ∈ seqSupport S ↔ g ∈ S := by rfl

/-- An element belongs to `seqSupport S` if and only if its multiplicity in `S` is positive. -/
theorem mem_seqSupport_iff_seqMult_pos {G : Type*} {S : Multiset G} {g : G} :
    g ∈ seqSupport S ↔ 0 < seqMult g S := by
  rw [mem_seqSupport_iff, seqMult_pos_iff]

/-- The support of the empty sequence `0` is empty. -/
@[simp]
theorem seqSupport_zero {G : Type*} : seqSupport (0 : Multiset G) = ∅ := by ext g; simp

/-- The support of a singleton sequence `{g}` is `{g}`. -/
@[simp]
theorem seqSupport_singleton {G : Type*} (g : G) : seqSupport ({g} : Multiset G) = {g} := by
  ext x; simp

/-- The support of a concatenated sequence `S + T` is the union of their supports. -/
@[simp]
theorem seqSupport_add {G : Type*} (S T : Multiset G) :
    seqSupport (S + T) = seqSupport S ∪ seqSupport T := by ext g; simp

/-- Repeating a sequence `S` a nonzero number of times `k ≠ 0` preserves its support. -/
theorem seqSupport_nsmul {G : Type*} {k : ℕ} (hk : k ≠ 0) (S : Multiset G) :
    seqSupport (k • S) = seqSupport S := by
  ext g
  simp [Multiset.mem_nsmul.trans (and_iff_right_of_imp fun _ ↦ hk)]

/-- Mapping a sequence by `f` maps its support to the image `f '' seqSupport S`. -/
@[simp]
theorem seqSupport_map {G H : Type*} (f : G → H) (S : Multiset G) :
    seqSupport (S.map f) = f '' seqSupport S := by ext h; simp

/-- The complementary sequence $T^{-1} S$ obtained by erasing `T` from `S`, defined classically
via multiset subtraction without requiring `[DecidableEq G]` on signatures. -/
noncomputable def seqErase {G : Type*} (T S : Multiset G) : Multiset G :=
  @Multiset.sub G (Classical.decEq G) S T

/-- Definitional expansion of `seqErase`. -/
theorem seqErase_def {G : Type*} (T S : Multiset G) :
    seqErase T S = @Multiset.sub G (Classical.decEq G) S T := by rfl

/-- Whenever `[DecidableEq G]` is available, `seqErase T S` coincides with `S - T`. -/
@[simp, grind =]
theorem seqErase_eq_sub {G : Type*} [DecidableEq G] (T S : Multiset G) :
    seqErase T S = S - T := by
  rw [seqErase_def]
  change @Multiset.sub G (Classical.decEq G) S T = @Multiset.sub G _ S T
  rw [Subsingleton.elim (Classical.decEq G) _]

/-- Erasing the empty sequence leaves `S` unchanged. -/
@[simp]
theorem seqErase_zero_left {G : Type*} (S : Multiset G) : seqErase 0 S = S := by
  classical simp

/-- Erasing from the empty sequence yields `0`. -/
@[simp]
theorem seqErase_zero_right {G : Type*} (T : Multiset G) : seqErase T 0 = 0 := by
  classical simp

/-- If `T ≤ S`, concatenating `seqErase T S` with `T` recovers `S`. -/
theorem seqErase_add_cancel {G : Type*} {T S : Multiset G} (h : T ≤ S) :
    seqErase T S + T = S := by
  classical simpa using Multiset.sub_add_cancel h

/-- If `T ≤ S`, concatenating `T` with `seqErase T S` recovers `S`. -/
theorem add_seqErase_cancel {G : Type*} {T S : Multiset G} (h : T ≤ S) :
    T + seqErase T S = S := by
  rw [add_comm, seqErase_add_cancel h]

/-- If `T ≤ S`, the length of `seqErase T S` equals `S.card - T.card`. -/
theorem card_seqErase_of_le {G : Type*} {T S : Multiset G} (h : T ≤ S) :
    (seqErase T S).card = S.card - T.card := by
  have hcard : (seqErase T S + T).card = S.card := congrArg Multiset.card (seqErase_add_cancel h)
  rw [Multiset.card_add] at hcard
  omega

/-- `seqErase T S` is always a subsequence of `S`. -/
theorem seqErase_le {G : Type*} (T S : Multiset G) : seqErase T S ≤ S := by
  classical simp

/-- Multiplicity in the complementary sequence `seqErase T S` equals `seqMult g S - seqMult g T`. -/
@[simp]
theorem seqMult_seqErase {G : Type*} (g : G) (T S : Multiset G) :
    seqMult g (seqErase T S) = seqMult g S - seqMult g T := by
  classical simp

/-- Decomposition of a subsequence `T ≤ A + B` into subsequences `T₁ ≤ A` and `T₂ ≤ B` without
requiring `[DecidableEq α]`. -/
theorem le_add_decomp {α : Type*} {T A B : Multiset α} (h : T ≤ A + B) :
    ∃ T₁ ≤ A, ∃ T₂ ≤ B, T = T₁ + T₂ := by
  classical
  induction T using Multiset.induction_on generalizing A B with
  | empty => exact ⟨0, Multiset.zero_le A, 0, Multiset.zero_le B, rfl⟩
  | cons x T ih =>
    have hx : x ∈ A + B := Multiset.mem_of_le h (Multiset.mem_cons_self x T)
    rcases Multiset.mem_add.mp hx with hxA | hxB
    · rcases Multiset.exists_cons_of_mem hxA with ⟨A', rfl⟩
      rw [Multiset.cons_add, Multiset.cons_le_cons_iff] at h
      rcases ih h with ⟨T₁, hT₁, T₂, hT₂, rfl⟩
      exact ⟨x ::ₘ T₁, Multiset.cons_le_cons x hT₁, T₂, hT₂, (Multiset.cons_add x T₁ T₂).symm⟩
    · rcases Multiset.exists_cons_of_mem hxB with ⟨B', rfl⟩
      rw [Multiset.add_cons, Multiset.cons_le_cons_iff] at h
      rcases ih h with ⟨T₁, hT₁, T₂, hT₂, rfl⟩
      exact ⟨T₁, hT₁, x ::ₘ T₂, Multiset.cons_le_cons x hT₂, (Multiset.add_cons x T₁ T₂).symm⟩

/-- Any subsequence `T' ≤ S.map f` lifts to a subsequence `T ≤ S` mapping onto `T'`. -/
theorem exists_le_of_le_map {α β : Type*} (f : α → β) {S : Multiset α} {T' : Multiset β}
    (h : T' ≤ S.map f) : ∃ T ≤ S, T.map f = T' := by
  classical
  induction T' using Multiset.induction_on generalizing S with
  | empty => exact ⟨0, Multiset.zero_le S, Multiset.map_zero f⟩
  | cons b T' ih =>
    rcases Multiset.mem_map.mp (Multiset.mem_of_le h (Multiset.mem_cons_self b T')) with
      ⟨a, ha, rfl⟩
    rcases Multiset.exists_cons_of_mem ha with ⟨S₁, rfl⟩
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    rcases ih h with ⟨T₁, hT₁, hmap⟩
    exact ⟨a ::ₘ T₁, Multiset.cons_le_cons a hT₁, by simp [hmap]⟩

/-- Any sequence `S` of length at least `k` contains a subsequence of length `k`. -/
theorem exists_submultiset_card_eq {α : Type*} {S : Multiset α} {k : ℕ} (hk : k ≤ S.card) :
    ∃ T ≤ S, T.card = k := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep S
  have hkl : k ≤ l.length := hk
  exact ⟨(l.take k : List α), Multiset.coe_le.mpr ((List.take_sublist k l).subperm),
    by simp [List.length_take, Nat.min_eq_left hkl]⟩

private lemma eq_replicate_of_le_replicate {α : Type*} {k : ℕ} {a : α} {T : Multiset α}
    (h : T ≤ Multiset.replicate k a) : T = Multiset.replicate T.card a :=
  Multiset.eq_replicate.mpr ⟨rfl, fun _ hx ↦ Multiset.eq_of_mem_replicate (Multiset.mem_of_le h hx)⟩

/-! ### Zero-sum subsequences, short zero-sum subsequences, and zero-padding -/

/-- The set $\Sigma_k(S)$ of all sums of $k$-term subsequences of `S`. -/
def subseqSumSet {G : Type*} [AddCommMonoid G] (k : ℕ) (S : Multiset G) : Set G :=
  {x : G | ∃ T ≤ S, T.card = k ∧ T.sum = x}

/-- Definitional expansion of `subseqSumSet`. -/
theorem subseqSumSet_def {G : Type*} [AddCommMonoid G] (k : ℕ) (S : Multiset G) :
    subseqSumSet k S = {x : G | ∃ T ≤ S, T.card = k ∧ T.sum = x} := by rfl

/-- An element `x` lies in `subseqSumSet k S` if and only if some $k$-term subsequence of `S` sums
to `x`. -/
@[simp, grind =]
theorem mem_subseqSumSet_iff {G : Type*} [AddCommMonoid G] {k : ℕ} {S : Multiset G} {x : G} :
    x ∈ subseqSumSet k S ↔ ∃ T ≤ S, T.card = k ∧ T.sum = x := by rfl

/-- Predicate asserting that `S` contains a zero-sum subsequence of length `k`. -/
def HasZeroSumSubseq {G : Type*} [AddCommMonoid G] (k : ℕ) (S : Multiset G) : Prop :=
  ∃ T ≤ S, T.card = k ∧ T.sum = 0

/-- Definitional expansion of `HasZeroSumSubseq`. -/
theorem hasZeroSumSubseq_def {G : Type*} [AddCommMonoid G] (k : ℕ) (S : Multiset G) :
    HasZeroSumSubseq k S = (∃ T ≤ S, T.card = k ∧ T.sum = 0) := by rfl

-- `@[simp]` omitted on `hasZeroSumSubseq_iff` so derived `@[simp]` lemmas on `HasZeroSumSubseq`
-- remain in `simpNF`.
/-- Logical characterization of `HasZeroSumSubseq`. -/
@[grind =]
theorem hasZeroSumSubseq_iff {G : Type*} [AddCommMonoid G] {k : ℕ} {S : Multiset G} :
    HasZeroSumSubseq k S ↔ ∃ T ≤ S, T.card = k ∧ T.sum = 0 := by rfl

-- `@[simp]` omitted: `mem_subseqSumSet_iff` already rewrites the left-hand side (`simpNF`).
/-- Zero belongs to `subseqSumSet k S` if and only if `S` has a $k$-term zero-sum subsequence. -/
@[grind =]
theorem zero_mem_subseqSumSet_iff {G : Type*} [AddCommMonoid G] {k : ℕ} {S : Multiset G} :
    (0 : G) ∈ subseqSumSet k S ↔ HasZeroSumSubseq k S := by rfl

/-- Every sequence contains the empty `0`-term zero-sum subsequence. -/
@[simp]
theorem hasZeroSumSubseq_zero_left {G : Type*} [AddCommMonoid G] (S : Multiset G) :
    HasZeroSumSubseq 0 S :=
  ⟨0, Multiset.zero_le S, Multiset.card_zero, Multiset.sum_zero⟩

/-- The empty sequence `0` has a $k$-term zero-sum subsequence if and only if `k = 0`. -/
@[simp]
theorem zero_hasZeroSumSubseq_iff {G : Type*} [AddCommMonoid G] {k : ℕ} :
    HasZeroSumSubseq k (0 : Multiset G) ↔ k = 0 := by
  refine ⟨?_, by rintro rfl; exact hasZeroSumSubseq_zero_left 0⟩
  rintro ⟨T, hT, rfl, -⟩
  simpa using hT

/-- No sequence of length strictly less than `k` has a $k$-term zero-sum subsequence. -/
theorem not_hasZeroSumSubseq_of_card_lt {G : Type*} [AddCommMonoid G] {k : ℕ} {S : Multiset G}
    (h : S.card < k) : ¬ HasZeroSumSubseq k S := by
  rintro ⟨T, hTS, rfl, -⟩
  exact Nat.not_le_of_gt h (Multiset.card_le_card hTS)

/-- Monotonicity of `HasZeroSumSubseq` with respect to subsequence inclusion. -/
theorem HasZeroSumSubseq.mono {G : Type*} [AddCommMonoid G] {k : ℕ} {S₁ S₂ : Multiset G}
    (h : S₁ ≤ S₂) (hS₁ : HasZeroSumSubseq k S₁) : HasZeroSumSubseq k S₂ := by
  rcases hS₁ with ⟨T, hT, hcard, hsum⟩
  exact ⟨T, hT.trans h, hcard, hsum⟩

/-- Any additive monoid homomorphism maps a $k$-term zero-sum subsequence to a $k$-term zero-sum
subsequence. -/
theorem HasZeroSumSubseq.map {G H : Type*} [AddCommMonoid G] [AddCommMonoid H] {k : ℕ}
    {S : Multiset G} (hS : HasZeroSumSubseq k S) (f : G →+ H) :
    HasZeroSumSubseq k (S.map f) := by
  rcases hS with ⟨T, hTS, hcard, hsum⟩
  refine ⟨T.map f, Multiset.map_le_map hTS, by simp [hcard], ?_⟩
  rw [← f.map_multiset_sum, hsum, map_zero]

/-- Additive equivalences preserve $k$-term zero-sum subsequences. -/
@[simp]
theorem hasZeroSumSubseq_map_addEquiv_iff {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (e : G ≃+ H) {k : ℕ} {S : Multiset G} :
    HasZeroSumSubseq k (S.map e) ↔ HasZeroSumSubseq k S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.toAddMonoidHom⟩
  have h' := h.map e.symm.toAddMonoidHom
  simpa [Multiset.map_map, Function.comp_def] using h'

/-- If `k • g = 0` (`k ≥ 1`) and `S` has no $k$-term zero-sum subsequence, then `g` occurs at most
`k - 1` times in `S`. -/
theorem seqMult_le_pred_of_not_hasZeroSumSubseq {G : Type*} [AddCommMonoid G] {k : ℕ} (hk : 1 ≤ k)
    {g : G} (hg : k • g = 0) {S : Multiset G} (hS : ¬ HasZeroSumSubseq k S) :
    seqMult g S ≤ k - 1 := by
  by_contra hlt
  have hle : k ≤ seqMult g S := by omega
  exact hS ⟨Multiset.replicate k g, replicate_le_iff_le_seqMult.mpr hle,
    Multiset.card_replicate k g, by simp [hg]⟩

/-- If `2 ≤ k`, every element of `T` is $k$-torsion, and `(k - 1) • T` has no $k$-term zero-sum
subsequence, then `T` is squarefree (`Nodup`). -/
theorem nodup_of_not_hasZeroSumSubseq_nsmul {G : Type*} [AddCommMonoid G] {k : ℕ} (hk : 2 ≤ k)
    {T : Multiset G} (hT : ∀ g ∈ T, k • g = 0) (hS : ¬ HasZeroSumSubseq k ((k - 1) • T)) :
    T.Nodup := by
  rw [nodup_iff_seqMult_le_one]
  intro g
  by_cases hg : g ∈ T
  · have hmul : seqMult g ((k - 1) • T) ≤ k - 1 :=
      seqMult_le_pred_of_not_hasZeroSumSubseq (by omega) (hT g hg) hS
    rw [seqMult_nsmul] at hmul
    have hk1 : 0 < k - 1 := by omega
    exact Nat.le_of_mul_le_mul_left (by simpa using hmul) hk1
  · rw [seqMult_eq_zero_iff.mpr hg]
    omega

private lemma sum_map_add_left {G : Type*} [AddCommMonoid G] (a : G) (T : Multiset G) :
    (T.map (a + ·)).sum = T.card • a + T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons, Multiset.sum_cons,
      add_nsmul, one_nsmul]
    ac_rfl

/-- Translation by any group element `a : G` preserves the existence of an `AddMonoid.exponent G`
zero-sum subsequence. -/
@[simp]
theorem hasZeroSumSubseq_exponent_map_add_iff {G : Type*} [AddCommGroup G] (a : G)
    (S : Multiset G) :
    HasZeroSumSubseq (AddMonoid.exponent G) (S.map (a + ·)) ↔
      HasZeroSumSubseq (AddMonoid.exponent G) S := by
  constructor
  · rintro ⟨T', hT'S, hcard, hsum⟩
    rcases exists_le_of_le_map (a + ·) hT'S with ⟨T, hTS, rfl⟩
    rw [Multiset.card_map] at hcard
    rw [sum_map_add_left, hcard, AddMonoid.exponent_nsmul_eq_zero, zero_add] at hsum
    exact ⟨T, hTS, hcard, hsum⟩
  · rintro ⟨T, hTS, hcard, hsum⟩
    refine ⟨T.map (a + ·), Multiset.map_le_map hTS, by simp [hcard], ?_⟩
    rw [sum_map_add_left, hcard, AddMonoid.exponent_nsmul_eq_zero, zero_add, hsum]

/-- Predicate asserting that `S` is a nonempty zero-sum sequence. -/
def IsZeroSumSeq {G : Type*} [AddCommMonoid G] (S : Multiset G) : Prop :=
  S ≠ 0 ∧ S.sum = 0

/-- Definitional expansion of `IsZeroSumSeq`. -/
theorem isZeroSumSeq_def {G : Type*} [AddCommMonoid G] (S : Multiset G) :
    IsZeroSumSeq S = (S ≠ 0 ∧ S.sum = 0) := by rfl

/-- Logical characterization of `IsZeroSumSeq`. -/
@[simp, grind =]
theorem isZeroSumSeq_iff {G : Type*} [AddCommMonoid G] {S : Multiset G} :
    IsZeroSumSeq S ↔ S ≠ 0 ∧ S.sum = 0 := by rfl

/-- Predicate asserting that `S` is a minimal zero-sum sequence: a nonempty zero-sum sequence
having no proper nonempty zero-sum subsequence. -/
def IsMinimalZeroSumSeq {G : Type*} [AddCommMonoid G] (S : Multiset G) : Prop :=
  S ≠ 0 ∧ S.sum = 0 ∧ ∀ T ≤ S, T ≠ 0 → T ≠ S → T.sum ≠ 0

/-- Definitional expansion of `IsMinimalZeroSumSeq`. -/
theorem isMinimalZeroSumSeq_def {G : Type*} [AddCommMonoid G] (S : Multiset G) :
    IsMinimalZeroSumSeq S = (S ≠ 0 ∧ S.sum = 0 ∧ ∀ T ≤ S, T ≠ 0 → T ≠ S → T.sum ≠ 0) := by rfl

/-- Logical characterization of `IsMinimalZeroSumSeq`. -/
@[simp, grind =]
theorem isMinimalZeroSumSeq_iff {G : Type*} [AddCommMonoid G] {S : Multiset G} :
    IsMinimalZeroSumSeq S ↔ S ≠ 0 ∧ S.sum = 0 ∧ ∀ T ≤ S, T ≠ 0 → T ≠ S → T.sum ≠ 0 := by rfl

/-- Predicate asserting that `S` is a short zero-sum sequence over `G`: a nonempty zero-sum
sequence of length at most `AddMonoid.exponent G`. -/
def IsShortZeroSum {G : Type*} [AddCommMonoid G] (S : Multiset G) : Prop :=
  1 ≤ S.card ∧ S.card ≤ AddMonoid.exponent G ∧ S.sum = 0

/-- Definitional expansion of `IsShortZeroSum`. -/
theorem isShortZeroSum_def {G : Type*} [AddCommMonoid G] (S : Multiset G) :
    IsShortZeroSum S = (1 ≤ S.card ∧ S.card ≤ AddMonoid.exponent G ∧ S.sum = 0) := by rfl

/-- Logical characterization of `IsShortZeroSum`. -/
@[simp, grind =]
theorem isShortZeroSum_iff {G : Type*} [AddCommMonoid G] {S : Multiset G} :
    IsShortZeroSum S ↔ 1 ≤ S.card ∧ S.card ≤ AddMonoid.exponent G ∧ S.sum = 0 := by rfl

/-- Predicate asserting that `S` contains a short zero-sum subsequence (a zero-sum subsequence `T`
with `1 ≤ T.card ≤ AddMonoid.exponent G`). -/
def HasShortZeroSumSubseq {G : Type*} [AddCommMonoid G] (S : Multiset G) : Prop :=
  ∃ T ≤ S, 1 ≤ T.card ∧ T.card ≤ AddMonoid.exponent G ∧ T.sum = 0

/-- Definitional expansion of `HasShortZeroSumSubseq`. -/
theorem hasShortZeroSumSubseq_def {G : Type*} [AddCommMonoid G] (S : Multiset G) :
    HasShortZeroSumSubseq S =
      (∃ T ≤ S, 1 ≤ T.card ∧ T.card ≤ AddMonoid.exponent G ∧ T.sum = 0) := by rfl

-- `@[simp]` omitted on `hasShortZeroSumSubseq_iff` so derived `@[simp]` lemmas on
-- `HasShortZeroSumSubseq` remain in `simpNF`.
/-- Logical characterization of `HasShortZeroSumSubseq`. -/
@[grind =]
theorem hasShortZeroSumSubseq_iff {G : Type*} [AddCommMonoid G] {S : Multiset G} :
    HasShortZeroSumSubseq S ↔
      ∃ T ≤ S, 1 ≤ T.card ∧ T.card ≤ AddMonoid.exponent G ∧ T.sum = 0 := by rfl

/-- The empty sequence `0` has no short zero-sum subsequence. -/
@[simp]
theorem not_hasShortZeroSumSubseq_zero {G : Type*} [AddCommMonoid G] :
    ¬ HasShortZeroSumSubseq (0 : Multiset G) := by
  rintro ⟨T, hT, h1, -⟩
  have hT0 : T = 0 := by simpa using hT
  simp [hT0] at h1

/-- Monotonicity of `HasShortZeroSumSubseq` with respect to subsequence inclusion. -/
theorem HasShortZeroSumSubseq.mono {G : Type*} [AddCommMonoid G] {S₁ S₂ : Multiset G}
    (h : S₁ ≤ S₂) (hS₁ : HasShortZeroSumSubseq S₁) : HasShortZeroSumSubseq S₂ := by
  rcases hS₁ with ⟨T, hT, h1, hle, hsum⟩
  exact ⟨T, hT.trans h, h1, hle, hsum⟩

/-- Additive equivalences preserve short zero-sum subsequences. -/
@[simp]
theorem hasShortZeroSumSubseq_map_addEquiv_iff {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (e : G ≃+ H) {S : Multiset G} :
    HasShortZeroSumSubseq (S.map e) ↔ HasShortZeroSumSubseq S := by
  have hexp : AddMonoid.exponent G = AddMonoid.exponent H := AddMonoid.exponent_eq_of_addEquiv e
  constructor
  · rintro ⟨T', hT'S, h1, hle, hsum⟩
    rcases exists_le_of_le_map e hT'S with ⟨T, hTS, rfl⟩
    refine ⟨T, hTS, by simpa using h1, by simpa [hexp] using hle, ?_⟩
    apply e.injective
    rw [map_multiset_sum e T, map_zero]
    exact hsum
  · rintro ⟨T, hTS, h1, hle, hsum⟩
    refine ⟨T.map e, Multiset.map_le_map hTS, by simpa using h1, by simpa [hexp] using hle, ?_⟩
    rw [← map_multiset_sum e T, hsum, map_zero]

/-- When `1 ≤ AddMonoid.exponent G`, any sequence avoiding short zero-sum subsequences cannot
contain `0`. -/
theorem zero_notMem_of_not_hasShortZeroSumSubseq {G : Type*} [AddCommMonoid G]
    (hn : 1 ≤ AddMonoid.exponent G) {S : Multiset G} (hS : ¬ HasShortZeroSumSubseq S) :
    (0 : G) ∉ S := by
  intro h0
  exact hS ⟨{0}, Multiset.singleton_le.mpr h0, by simp, by simpa using hn, by simp⟩

/-- When `1 ≤ AddMonoid.exponent G`, any zero-sum subsequence of length `AddMonoid.exponent G` is a
short zero-sum subsequence. -/
theorem HasZeroSumSubseq.hasShortZeroSumSubseq {G : Type*} [AddCommMonoid G]
    (hn : 1 ≤ AddMonoid.exponent G) {S : Multiset G}
    (hS : HasZeroSumSubseq (AddMonoid.exponent G) S) : HasShortZeroSumSubseq S := by
  rcases hS with ⟨T, hTS, hcard, hsum⟩
  exact ⟨T, hTS, hcard ▸ hn, hcard.le, hsum⟩

/-- When `2 ≤ AddMonoid.exponent G`, if `(AddMonoid.exponent G - 1) • T` avoids short zero-sum
subsequences, then `T` is squarefree (`Nodup`) and `(0 : G) ∉ T`. -/
theorem nodup_and_zero_notMem_of_not_hasShortZeroSumSubseq_nsmul {G : Type*} [AddCommMonoid G]
    (hn : 2 ≤ AddMonoid.exponent G) {T : Multiset G}
    (hS : ¬ HasShortZeroSumSubseq ((AddMonoid.exponent G - 1) • T)) :
    T.Nodup ∧ (0 : G) ∉ T := by
  have hn1 : 1 ≤ AddMonoid.exponent G := by omega
  have hnot_exp : ¬ HasZeroSumSubseq (AddMonoid.exponent G) ((AddMonoid.exponent G - 1) • T) :=
    fun h ↦ hS (h.hasShortZeroSumSubseq hn1)
  refine ⟨nodup_of_not_hasZeroSumSubseq_nsmul hn (fun g _ ↦ AddMonoid.exponent_nsmul_eq_zero g)
    hnot_exp, ?_⟩
  have h0 : (0 : G) ∉ (AddMonoid.exponent G - 1) • T :=
    zero_notMem_of_not_hasShortZeroSumSubseq hn1 hS
  intro h0T
  exact h0 (Multiset.mem_nsmul.mpr ⟨by omega, h0T⟩)

/-- Every finite abelian group has strictly positive exponent. -/
theorem exponent_pos_of_finite (G : Type*) [AddCommGroup G] [Finite G] :
    0 < AddMonoid.exponent G :=
  AddMonoid.exponent_pos_of_exists (Nat.card G) Nat.card_pos fun _ ↦ card_nsmul_eq_zero'

private lemma hasZeroSumSubseq_exponent_add_replicate_zero_iff_of_pos {G : Type*} [AddCommMonoid G]
    (hn : 1 ≤ AddMonoid.exponent G) (R : Multiset G) :
    HasZeroSumSubseq (AddMonoid.exponent G)
        (R + Multiset.replicate (AddMonoid.exponent G - 1) 0) ↔
      HasShortZeroSumSubseq R := by
  constructor
  · rintro ⟨W, hW, hcard, hsum⟩
    rcases le_add_decomp hW with ⟨T, hTR, Z, hZ, rfl⟩
    have hZeq : Z = Multiset.replicate Z.card 0 := eq_replicate_of_le_replicate hZ
    have hZcard : Z.card ≤ AddMonoid.exponent G - 1 := by simpa using Multiset.card_le_card hZ
    rw [Multiset.card_add] at hcard
    have hZsum : Z.sum = 0 := by rw [hZeq]; simp
    rw [Multiset.sum_add, hZsum, add_zero] at hsum
    exact ⟨T, hTR, by omega, by omega, hsum⟩
  · rintro ⟨T, hTR, h1, hle, hsum⟩
    let k := AddMonoid.exponent G - T.card
    have hk : Multiset.replicate k (0 : G) ≤ Multiset.replicate (AddMonoid.exponent G - 1) 0 := by
      rw [replicate_le_iff_le_seqMult, seqMult_replicate_self]
      omega
    refine ⟨T + Multiset.replicate k 0, add_le_add hTR hk, ?_, by simp [hsum]⟩
    rw [Multiset.card_add, Multiset.card_replicate]
    omega

/-- Zero-padding equivalence: over any finite abelian group `G`, adjoining
`AddMonoid.exponent G - 1` copies of `0` to `R` yields an `AddMonoid.exponent G`-term zero-sum
subsequence if and only if `R` has a short zero-sum subsequence. -/
@[simp]
theorem hasZeroSumSubseq_exponent_add_replicate_zero_iff {G : Type*} [AddCommGroup G] [Finite G]
    (R : Multiset G) :
    HasZeroSumSubseq (AddMonoid.exponent G)
        (R + Multiset.replicate (AddMonoid.exponent G - 1) 0) ↔
      HasShortZeroSumSubseq R :=
  hasZeroSumSubseq_exponent_add_replicate_zero_iff_of_pos (exponent_pos_of_finite G) R

/-! ### Erdős--Ginzburg--Ziv constant $\mathsf{s}(G)$ and short zero-sum constant $\eta(G)$ -/

/-- The Erdős--Ginzburg--Ziv constant $\mathsf{s}(G)$ of an additive abelian group `G` (intended
for finite `G`): the smallest natural number `ℓ` such that every sequence over `G` of length at
least `ℓ` contains a zero-sum subsequence of length `AddMonoid.exponent G`. -/
noncomputable def egzConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {ℓ : ℕ | ∀ S : Multiset G, ℓ ≤ S.card → HasZeroSumSubseq (AddMonoid.exponent G) S}

/-- Definitional expansion of `egzConstant`. -/
theorem egzConstant_def (G : Type*) [AddCommGroup G] :
    egzConstant G =
      sInf {ℓ : ℕ | ∀ S : Multiset G, ℓ ≤ S.card → HasZeroSumSubseq (AddMonoid.exponent G) S} := by
  rfl

/-- The short zero-sum constant $\eta(G)$ of an additive abelian group `G` (intended for finite
`G`): the smallest natural number `ℓ` such that every sequence over `G` of length at least `ℓ`
contains a nonempty zero-sum subsequence of length at most `AddMonoid.exponent G`. -/
noncomputable def etaConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {ℓ : ℕ | ∀ S : Multiset G, ℓ ≤ S.card → HasShortZeroSumSubseq S}

/-- Definitional expansion of `etaConstant`. -/
theorem etaConstant_def (G : Type*) [AddCommGroup G] :
    etaConstant G = sInf {ℓ : ℕ | ∀ S : Multiset G, ℓ ≤ S.card → HasShortZeroSumSubseq S} := by rfl

section FiniteGroupConstants

private lemma egzConstant_mem_pigeonhole (G : Type*) [AddCommGroup G] [Finite G] :
    (Nat.card G * (AddMonoid.exponent G - 1) + 1) ∈
      {ℓ : ℕ | ∀ S : Multiset G, ℓ ≤ S.card → HasZeroSumSubseq (AddMonoid.exponent G) S} := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hn : 1 ≤ AddMonoid.exponent G := exponent_pos_of_finite G
  intro S hS
  by_contra hnot
  have hcnt : ∀ g : G, S.count g ≤ AddMonoid.exponent G - 1 := fun g ↦ by
    rw [← seqMult_eq_count]
    exact seqMult_le_pred_of_not_hasZeroSumSubseq hn (AddMonoid.exponent_nsmul_eq_zero g) hnot
  have hsum : S.card ≤ Nat.card G * (AddMonoid.exponent G - 1) := by
    calc
      S.card = ∑ g : G, S.count g := by simp
      _ ≤ ∑ _ : G, (AddMonoid.exponent G - 1) := Finset.sum_le_sum fun g _ ↦ hcnt g
      _ = Fintype.card G * (AddMonoid.exponent G - 1) := by simp
      _ = Nat.card G * (AddMonoid.exponent G - 1) := by rw [Nat.card_eq_fintype_card]
  omega

private lemma egzConstant_mem_self (G : Type*) [AddCommGroup G] [Finite G] :
    ∀ S : Multiset G, egzConstant G ≤ S.card → HasZeroSumSubseq (AddMonoid.exponent G) S :=
  Nat.sInf_mem ⟨_, egzConstant_mem_pigeonhole G⟩

/-- Pigeonhole upper bound $\mathsf{s}(G) \le |G|(\exp(G) - 1) + 1$ for any finite abelian group
`G`. -/
theorem egzConstant_le_card_mul_pred_add_one (G : Type*) [AddCommGroup G] [Finite G] :
    egzConstant G ≤ Nat.card G * (AddMonoid.exponent G - 1) + 1 :=
  Nat.sInf_le (egzConstant_mem_pigeonhole G)

/-- Every sequence over `G` of length at least `egzConstant G` contains a zero-sum subsequence of
length `AddMonoid.exponent G`. -/
theorem hasZeroSumSubseq_of_egzConstant_le {G : Type*} [AddCommGroup G] [Finite G]
    {S : Multiset G} (h : egzConstant G ≤ S.card) :
    HasZeroSumSubseq (AddMonoid.exponent G) S :=
  egzConstant_mem_self G S h

/-- Because no sequence of length `< AddMonoid.exponent G` can have an `AddMonoid.exponent G`-term
subsequence, `AddMonoid.exponent G ≤ egzConstant G`. -/
theorem exponent_le_egzConstant (G : Type*) [AddCommGroup G] [Finite G] :
    AddMonoid.exponent G ≤ egzConstant G := by
  by_contra hlt
  have hn : 0 < AddMonoid.exponent G := exponent_pos_of_finite G
  let S : Multiset G := Multiset.replicate (AddMonoid.exponent G - 1) 0
  have hS : egzConstant G ≤ S.card := by simp [S]; omega
  exact not_hasZeroSumSubseq_of_card_lt (by simp [S]; omega) (hasZeroSumSubseq_of_egzConstant_le hS)

/-- The Erdős--Ginzburg--Ziv constant of any finite abelian group is positive. -/
theorem egzConstant_pos (G : Type*) [AddCommGroup G] [Finite G] : 0 < egzConstant G :=
  (exponent_pos_of_finite G).trans_le (exponent_le_egzConstant G)

/-- Upper-bound characterization of `egzConstant G ≤ ℓ`. -/
theorem egzConstant_le_iff {G : Type*} [AddCommGroup G] [Finite G] {ℓ : ℕ} :
    egzConstant G ≤ ℓ ↔
      ∀ S : Multiset G, ℓ ≤ S.card → HasZeroSumSubseq (AddMonoid.exponent G) S :=
  ⟨fun h _ hS ↦ hasZeroSumSubseq_of_egzConstant_le (h.trans hS), fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization `ℓ < egzConstant G` via a witness sequence of exact length
`ℓ` avoiding `AddMonoid.exponent G`-term zero-sum subsequences. -/
theorem lt_egzConstant_iff {G : Type*} [AddCommGroup G] [Finite G] {ℓ : ℕ} :
    ℓ < egzConstant G ↔
      ∃ S : Multiset G, S.card = ℓ ∧ ¬ HasZeroSumSubseq (AddMonoid.exponent G) S := by
  rw [← not_le, egzConstant_le_iff]
  push Not
  refine ⟨fun ⟨S₀, hS₀, hnot⟩ ↦ ?_, fun ⟨S, hcard, hnot⟩ ↦ ⟨S, hcard.ge, hnot⟩⟩
  rcases exists_submultiset_card_eq hS₀ with ⟨S, hSS₀, hcard⟩
  exact ⟨S, hcard, fun hsub ↦ hnot (hsub.mono hSS₀)⟩

/-- Exact value characterization of `egzConstant G = ℓ`. -/
theorem egzConstant_eq_iff {G : Type*} [AddCommGroup G] [Finite G] {ℓ : ℕ} :
    egzConstant G = ℓ ↔
      0 < ℓ ∧
        (∀ S : Multiset G, ℓ ≤ S.card → HasZeroSumSubseq (AddMonoid.exponent G) S) ∧
        (∃ S : Multiset G, S.card = ℓ - 1 ∧ ¬ HasZeroSumSubseq (AddMonoid.exponent G) S) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨egzConstant_pos G, fun _ ↦ hasZeroSumSubseq_of_egzConstant_le, ?_⟩
    rw [← lt_egzConstant_iff]
    have hpos := egzConstant_pos G
    omega
  · rintro ⟨hpos, hall, hex⟩
    have hle : egzConstant G ≤ ℓ := egzConstant_le_iff.mpr hall
    have hlt : ℓ - 1 < egzConstant G := lt_egzConstant_iff.mpr hex
    omega

/-- Extremal witness below `egzConstant G`: there exists a sequence over `G` of length
`egzConstant G - 1` avoiding `AddMonoid.exponent G`-term zero-sum subsequences. -/
theorem exists_not_hasZeroSumSubseq_egzConstant_sub_one (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ S : Multiset G, S.card = egzConstant G - 1 ∧ ¬ HasZeroSumSubseq (AddMonoid.exponent G) S :=
  ((egzConstant_eq_iff (G := G)).mp rfl).2.2

/-- Additively isomorphic finite abelian groups have equal Erdős--Ginzburg--Ziv constants. -/
theorem egzConstant_congr {G H : Type*} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
    (e : G ≃+ H) : egzConstant G = egzConstant H := by
  have hexp : AddMonoid.exponent G = AddMonoid.exponent H := AddMonoid.exponent_eq_of_addEquiv e
  apply le_antisymm
  · rw [egzConstant_le_iff]
    intro S hS
    rw [← hasZeroSumSubseq_map_addEquiv_iff e, hexp]
    exact hasZeroSumSubseq_of_egzConstant_le (by simpa using hS)
  · rw [egzConstant_le_iff]
    intro S hS
    rw [← hasZeroSumSubseq_map_addEquiv_iff e.symm, ← hexp]
    exact hasZeroSumSubseq_of_egzConstant_le (by simpa using hS)

private lemma etaConstant_mem_egz (G : Type*) [AddCommGroup G] [Finite G] :
    egzConstant G ∈ {ℓ : ℕ | ∀ S : Multiset G, ℓ ≤ S.card → HasShortZeroSumSubseq S} :=
  fun _ hS ↦
    (hasZeroSumSubseq_of_egzConstant_le hS).hasShortZeroSumSubseq (exponent_pos_of_finite G)

private lemma etaConstant_mem_self (G : Type*) [AddCommGroup G] [Finite G] :
    ∀ S : Multiset G, etaConstant G ≤ S.card → HasShortZeroSumSubseq S :=
  Nat.sInf_mem ⟨_, etaConstant_mem_egz G⟩

/-- Since every `AddMonoid.exponent G`-term zero-sum subsequence is short, `etaConstant G ≤
egzConstant G`. -/
theorem etaConstant_le_egzConstant (G : Type*) [AddCommGroup G] [Finite G] :
    etaConstant G ≤ egzConstant G :=
  Nat.sInf_le (etaConstant_mem_egz G)

/-- Every sequence over `G` of length at least `etaConstant G` contains a short zero-sum
subsequence. -/
theorem hasShortZeroSumSubseq_of_etaConstant_le {G : Type*} [AddCommGroup G] [Finite G]
    {S : Multiset G} (h : etaConstant G ≤ S.card) : HasShortZeroSumSubseq S :=
  etaConstant_mem_self G S h

/-- The short zero-sum constant $\eta(G)$ of any finite abelian group is positive. -/
theorem etaConstant_pos (G : Type*) [AddCommGroup G] [Finite G] : 0 < etaConstant G := by
  by_contra hle
  have h0 : etaConstant G = 0 := by omega
  exact not_hasShortZeroSumSubseq_zero
    (hasShortZeroSumSubseq_of_etaConstant_le (S := (0 : Multiset G)) (by simp [h0]))

/-- Whenever `2 ≤ AddMonoid.exponent G`, `G` contains a nonzero element and hence `2 ≤
etaConstant G`. -/
theorem two_le_etaConstant {G : Type*} [AddCommGroup G] [Finite G]
    (hn : 2 ≤ AddMonoid.exponent G) : 2 ≤ etaConstant G := by
  have hns : ¬ Subsingleton G := by
    rw [← AddMonoid.exp_eq_one_iff]
    omega
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  by_contra hlt
  have hle1 : etaConstant G ≤ ({g} : Multiset G).card := by simp; omega
  rcases hasShortZeroSumSubseq_of_etaConstant_le hle1 with ⟨T, hT, h1, -, hsum⟩
  rcases Multiset.le_singleton.mp hT with rfl | rfl
  · simp at h1
  · exact hg (by simpa using hsum)

/-- Upper-bound characterization of `etaConstant G ≤ ℓ`. -/
theorem etaConstant_le_iff {G : Type*} [AddCommGroup G] [Finite G] {ℓ : ℕ} :
    etaConstant G ≤ ℓ ↔ ∀ S : Multiset G, ℓ ≤ S.card → HasShortZeroSumSubseq S :=
  ⟨fun h _ hS ↦ hasShortZeroSumSubseq_of_etaConstant_le (h.trans hS), fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization `ℓ < etaConstant G` via a witness sequence of exact length
`ℓ` avoiding short zero-sum subsequences. -/
theorem lt_etaConstant_iff {G : Type*} [AddCommGroup G] [Finite G] {ℓ : ℕ} :
    ℓ < etaConstant G ↔ ∃ S : Multiset G, S.card = ℓ ∧ ¬ HasShortZeroSumSubseq S := by
  rw [← not_le, etaConstant_le_iff]
  push Not
  refine ⟨fun ⟨S₀, hS₀, hnot⟩ ↦ ?_, fun ⟨S, hcard, hnot⟩ ↦ ⟨S, hcard.ge, hnot⟩⟩
  rcases exists_submultiset_card_eq hS₀ with ⟨S, hSS₀, hcard⟩
  exact ⟨S, hcard, fun hsub ↦ hnot (hsub.mono hSS₀)⟩

/-- Exact value characterization of `etaConstant G = ℓ`. -/
theorem etaConstant_eq_iff {G : Type*} [AddCommGroup G] [Finite G] {ℓ : ℕ} :
    etaConstant G = ℓ ↔
      0 < ℓ ∧
        (∀ S : Multiset G, ℓ ≤ S.card → HasShortZeroSumSubseq S) ∧
        (∃ S : Multiset G, S.card = ℓ - 1 ∧ ¬ HasShortZeroSumSubseq S) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨etaConstant_pos G, fun _ ↦ hasShortZeroSumSubseq_of_etaConstant_le, ?_⟩
    rw [← lt_etaConstant_iff]
    have hpos := etaConstant_pos G
    omega
  · rintro ⟨hpos, hall, hex⟩
    have hle : etaConstant G ≤ ℓ := etaConstant_le_iff.mpr hall
    have hlt : ℓ - 1 < etaConstant G := lt_etaConstant_iff.mpr hex
    omega

/-- Extremal witness below `etaConstant G`: there exists a sequence over `G` of length
`etaConstant G - 1` avoiding short zero-sum subsequences. -/
theorem exists_not_hasShortZeroSumSubseq_etaConstant_sub_one (G : Type*) [AddCommGroup G]
    [Finite G] :
    ∃ S : Multiset G, S.card = etaConstant G - 1 ∧ ¬ HasShortZeroSumSubseq S :=
  ((etaConstant_eq_iff (G := G)).mp rfl).2.2

/-- Additively isomorphic finite abelian groups have equal short zero-sum constants. -/
theorem etaConstant_congr {G H : Type*} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
    (e : G ≃+ H) : etaConstant G = etaConstant H := by
  apply le_antisymm
  · rw [etaConstant_le_iff]
    intro S hS
    rw [← hasShortZeroSumSubseq_map_addEquiv_iff e]
    exact hasShortZeroSumSubseq_of_etaConstant_le (by simpa using hS)
  · rw [etaConstant_le_iff]
    intro S hS
    rw [← hasShortZeroSumSubseq_map_addEquiv_iff e.symm]
    exact hasShortZeroSumSubseq_of_etaConstant_le (by simpa using hS)

end FiniteGroupConstants

/-! ### Property C, Property D, and the Property C / Property D conjectures -/

/-- Property C for an additive abelian group `G`: every sequence `S` over `G` of length
`etaConstant G - 1` avoiding short zero-sum subsequences has the uniform multiplicity form
`(AddMonoid.exponent G - 1) • T` for some sequence `T`. -/
def HasPropertyC (G : Type*) [AddCommGroup G] : Prop :=
  ∀ S : Multiset G, S.card = etaConstant G - 1 → ¬ HasShortZeroSumSubseq S →
    ∃ T : Multiset G, S = (AddMonoid.exponent G - 1) • T

/-- Definitional expansion of `HasPropertyC`. -/
theorem hasPropertyC_def (G : Type*) [AddCommGroup G] :
    HasPropertyC G =
      (∀ S : Multiset G, S.card = etaConstant G - 1 → ¬ HasShortZeroSumSubseq S →
        ∃ T : Multiset G, S = (AddMonoid.exponent G - 1) • T) := by rfl

/-- Logical characterization of `HasPropertyC`. -/
@[simp, grind =]
theorem hasPropertyC_iff {G : Type*} [AddCommGroup G] :
    HasPropertyC G ↔
      ∀ S : Multiset G, S.card = etaConstant G - 1 → ¬ HasShortZeroSumSubseq S →
        ∃ T : Multiset G, S = (AddMonoid.exponent G - 1) • T := by rfl

/-- Property D for an additive abelian group `G`: every sequence `S` over `G` of length
`egzConstant G - 1` avoiding `AddMonoid.exponent G`-term zero-sum subsequences has the uniform
multiplicity form `(AddMonoid.exponent G - 1) • T` for some sequence `T`. -/
def HasPropertyD (G : Type*) [AddCommGroup G] : Prop :=
  ∀ S : Multiset G, S.card = egzConstant G - 1 →
    ¬ HasZeroSumSubseq (AddMonoid.exponent G) S →
    ∃ T : Multiset G, S = (AddMonoid.exponent G - 1) • T

/-- Definitional expansion of `HasPropertyD`. -/
theorem hasPropertyD_def (G : Type*) [AddCommGroup G] :
    HasPropertyD G =
      (∀ S : Multiset G, S.card = egzConstant G - 1 →
        ¬ HasZeroSumSubseq (AddMonoid.exponent G) S →
        ∃ T : Multiset G, S = (AddMonoid.exponent G - 1) • T) := by rfl

/-- Logical characterization of `HasPropertyD`. -/
@[simp, grind =]
theorem hasPropertyD_iff {G : Type*} [AddCommGroup G] :
    HasPropertyD G ↔
      ∀ S : Multiset G, S.card = egzConstant G - 1 →
        ¬ HasZeroSumSubseq (AddMonoid.exponent G) S →
        ∃ T : Multiset G, S = (AddMonoid.exponent G - 1) • T := by rfl

/-- Invariance of `HasPropertyC` under additive group isomorphism. -/
theorem hasPropertyC_congr {G H : Type*} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
    (e : G ≃+ H) : HasPropertyC G ↔ HasPropertyC H := by
  have hexp : AddMonoid.exponent G = AddMonoid.exponent H := AddMonoid.exponent_eq_of_addEquiv e
  have heta : etaConstant G = etaConstant H := etaConstant_congr e
  constructor
  · intro hC S hcard hnot
    have hnot' : ¬ HasShortZeroSumSubseq (S.map e.symm) := by
      rwa [hasShortZeroSumSubseq_map_addEquiv_iff]
    rcases hC (S.map e.symm) (by simpa [heta] using hcard) hnot' with ⟨T, hT⟩
    refine ⟨T.map e, ?_⟩
    have hmap := congrArg (Multiset.map e) hT
    simpa [Multiset.map_map, Function.comp_def, Multiset.map_nsmul, hexp] using hmap
  · intro hC S hcard hnot
    have hnot' : ¬ HasShortZeroSumSubseq (S.map e) := by
      rwa [hasShortZeroSumSubseq_map_addEquiv_iff]
    rcases hC (S.map e) (by simpa [heta] using hcard) hnot' with ⟨T, hT⟩
    refine ⟨T.map e.symm, ?_⟩
    have hmap := congrArg (Multiset.map e.symm) hT
    simpa [Multiset.map_map, Function.comp_def, Multiset.map_nsmul, hexp] using hmap

/-- Invariance of `HasPropertyD` under additive group isomorphism. -/
theorem hasPropertyD_congr {G H : Type*} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
    (e : G ≃+ H) : HasPropertyD G ↔ HasPropertyD H := by
  have hexp : AddMonoid.exponent G = AddMonoid.exponent H := AddMonoid.exponent_eq_of_addEquiv e
  have hegz : egzConstant G = egzConstant H := egzConstant_congr e
  constructor
  · intro hD S hcard hnot
    have hnot' : ¬ HasZeroSumSubseq (AddMonoid.exponent G) (S.map e.symm) := by
      rwa [hasZeroSumSubseq_map_addEquiv_iff, hexp]
    rcases hD (S.map e.symm) (by simpa [hegz] using hcard) hnot' with ⟨T, hT⟩
    refine ⟨T.map e, ?_⟩
    have hmap := congrArg (Multiset.map e) hT
    simpa [Multiset.map_map, Function.comp_def, Multiset.map_nsmul, hexp] using hmap
  · intro hD S hcard hnot
    have hnot' : ¬ HasZeroSumSubseq (AddMonoid.exponent H) (S.map e) := by
      rwa [hasZeroSumSubseq_map_addEquiv_iff, ← hexp]
    rcases hD (S.map e) (by simpa [hegz] using hcard) hnot' with ⟨T, hT⟩
    refine ⟨T.map e.symm, ?_⟩
    have hmap := congrArg (Multiset.map e.symm) hT
    simpa [Multiset.map_map, Function.comp_def, Multiset.map_nsmul, hexp] using hmap

/-- Under `HasPropertyD G` and `2 ≤ AddMonoid.exponent G`, the base sequence `T` of any extremal
sequence `S = (AddMonoid.exponent G - 1) • T` is squarefree (`Nodup`). -/
theorem HasPropertyD.exists_nodup {G : Type*} [AddCommGroup G]
    (hD : HasPropertyD G) (hn : 2 ≤ AddMonoid.exponent G) {S : Multiset G}
    (hcard : S.card = egzConstant G - 1) (hS : ¬ HasZeroSumSubseq (AddMonoid.exponent G) S) :
    ∃ T : Multiset G, T.Nodup ∧ S = (AddMonoid.exponent G - 1) • T := by
  rcases hD S hcard hS with ⟨T, rfl⟩
  exact ⟨T, nodup_of_not_hasZeroSumSubseq_nsmul hn
    (fun g _ ↦ AddMonoid.exponent_nsmul_eq_zero g) hS, rfl⟩

/-- Under `HasPropertyC G` and `2 ≤ AddMonoid.exponent G`, the base sequence `T` of any extremal
short-zero-sum-free sequence `S = (AddMonoid.exponent G - 1) • T` is squarefree (`Nodup`) and
does not contain `0`. -/
theorem HasPropertyC.exists_nodup_and_zero_notMem {G : Type*} [AddCommGroup G]
    (hC : HasPropertyC G) (hn : 2 ≤ AddMonoid.exponent G) {S : Multiset G}
    (hcard : S.card = etaConstant G - 1) (hS : ¬ HasShortZeroSumSubseq S) :
    ∃ T : Multiset G, T.Nodup ∧ (0 : G) ∉ T ∧ S = (AddMonoid.exponent G - 1) • T := by
  rcases hC S hcard hS with ⟨T, rfl⟩
  rcases nodup_and_zero_notMem_of_not_hasShortZeroSumSubseq_nsmul hn hS with ⟨hnd, h0⟩
  exact ⟨T, hnd, h0, rfl⟩

/-- The general Property C conjecture (Gao, Hou, Schmid, and Thangadurai, 2007): for all integers
`n ≥ 2` and `r ≥ 1`, the group $C_n^r$ (`Fin r → ZMod n`) satisfies `HasPropertyC`. -/
def PropertyCConjecture : Prop :=
  ∀ ⦃n r : ℕ⦄, 2 ≤ n → 1 ≤ r → HasPropertyC (Fin r → ZMod n)

/-- Definitional expansion of `PropertyCConjecture`. -/
theorem propertyCConjecture_def :
    PropertyCConjecture = (∀ ⦃n r : ℕ⦄, 2 ≤ n → 1 ≤ r → HasPropertyC (Fin r → ZMod n)) := by rfl

/-- Logical characterization of `PropertyCConjecture`. -/
@[simp, grind =]
theorem propertyCConjecture_iff :
    PropertyCConjecture ↔ ∀ ⦃n r : ℕ⦄, 2 ≤ n → 1 ≤ r → HasPropertyC (Fin r → ZMod n) := by rfl

/-- The general Property D conjecture (Gao and Geroldinger, 2006): for all integers `n ≥ 2` and
`r ≥ 1`, the group $C_n^r$ (`Fin r → ZMod n`) satisfies `HasPropertyD`. -/
def PropertyDConjecture : Prop :=
  ∀ ⦃n r : ℕ⦄, 2 ≤ n → 1 ≤ r → HasPropertyD (Fin r → ZMod n)

/-- Definitional expansion of `PropertyDConjecture`. -/
theorem propertyDConjecture_def :
    PropertyDConjecture = (∀ ⦃n r : ℕ⦄, 2 ≤ n → 1 ≤ r → HasPropertyD (Fin r → ZMod n)) := by rfl

/-- Logical characterization of `PropertyDConjecture`. -/
@[simp, grind =]
theorem propertyDConjecture_iff :
    PropertyDConjecture ↔ ∀ ⦃n r : ℕ⦄, 2 ≤ n → 1 ≤ r → HasPropertyD (Fin r → ZMod n) := by rfl

/-! ### Zero-padding inequality, translation-deletion bound, and Property D $\implies$ Property C -/

/-- Unconditional zero-padding inequality $\eta(G) + \exp(G) - 1 \le \mathsf{s}(G)$ for any finite
abelian group `G`. -/
theorem etaConstant_add_exponent_sub_one_le_egzConstant (G : Type*) [AddCommGroup G] [Finite G] :
    etaConstant G + AddMonoid.exponent G - 1 ≤ egzConstant G := by
  have hn : 0 < AddMonoid.exponent G := exponent_pos_of_finite G
  have heta : 0 < etaConstant G := etaConstant_pos G
  rcases exists_not_hasShortZeroSumSubseq_etaConstant_sub_one G with ⟨R, hRcard, hRnot⟩
  have hlt : (R + Multiset.replicate (AddMonoid.exponent G - 1) 0).card < egzConstant G :=
    lt_egzConstant_iff.mpr ⟨_, rfl,
      (hasZeroSumSubseq_exponent_add_replicate_zero_iff R).not.mpr hRnot⟩
  rw [Multiset.card_add, Multiset.card_replicate, hRcard] at hlt
  omega

/-- Zero-padding inequality $\eta(G) \le \mathsf{s}(G) - \exp(G) + 1$ for any finite abelian group
`G` of exponent at least `2`. -/
theorem etaConstant_le_egzConstant_sub_exponent_add_one {G : Type*} [AddCommGroup G] [Finite G]
    (hn : 2 ≤ AddMonoid.exponent G) :
    etaConstant G ≤ egzConstant G - AddMonoid.exponent G + 1 := by
  have hle := etaConstant_add_exponent_sub_one_le_egzConstant G
  have hexp := exponent_le_egzConstant G
  omega

/-- Translating a term `g` of multiplicity `AddMonoid.exponent G - 1` to `0` in an
`AddMonoid.exponent G`-zero-sum-free sequence `S` and erasing the resulting
`AddMonoid.exponent G - 1` zeros produces a short-zero-sum-free sequence, yielding
$\eta(G) \ge |S| - \exp(G) + 2$. -/
theorem not_hasShortZeroSumSubseq_erase_zero_translate {G : Type*} [AddCommGroup G] [Finite G]
    (hn : 2 ≤ AddMonoid.exponent G) {S : Multiset G}
    (hS : (0 : G) ∉ subseqSumSet (AddMonoid.exponent G) S)
    {g : G} (hg : seqMult g S = AddMonoid.exponent G - 1) :
    ¬ HasShortZeroSumSubseq
        (seqErase (Multiset.replicate (AddMonoid.exponent G - 1) 0) (S.map (-g + ·))) ∧
      S.card + 2 - AddMonoid.exponent G ≤ etaConstant G := by
  let Z : Multiset G := Multiset.replicate (AddMonoid.exponent G - 1) 0
  let R : Multiset G := seqErase Z (S.map (-g + ·))
  have hmult0 : seqMult (0 : G) (S.map (-g + ·)) = AddMonoid.exponent G - 1 := by
    have hinj : Function.Injective (-g + ·) := add_right_injective (-g)
    have hmap := seqMult_map_injective hinj g S
    rw [neg_add_cancel] at hmap
    exact hmap.trans hg
  have hZle : Z ≤ S.map (-g + ·) := replicate_le_iff_le_seqMult.mpr hmult0.ge
  have hRnot : ¬ HasShortZeroSumSubseq R := by
    rw [← hasZeroSumSubseq_exponent_add_replicate_zero_iff_of_pos (Nat.one_le_of_lt hn) R]
    change ¬ HasZeroSumSubseq (AddMonoid.exponent G) (R + Z)
    rw [seqErase_add_cancel hZle, hasZeroSumSubseq_exponent_map_add_iff,
      ← zero_mem_subseqSumSet_iff]
    exact hS
  have hRcard : R.card = S.card - (AddMonoid.exponent G - 1) := by
    rw [card_seqErase_of_le hZle, Multiset.card_map, Multiset.card_replicate]
  have hScard_ge : AddMonoid.exponent G - 1 ≤ S.card := hg ▸ seqMult_le_card g S
  have hlt : R.card < etaConstant G := lt_etaConstant_iff.mpr ⟨R, rfl, hRnot⟩
  exact ⟨hRnot, by omega⟩

/-- Integer-cast formulation of the translation-deletion lower bound
$(|S| : \mathbb{Z}) - \exp(G) + 2 \le \eta(G)$, free of natural-number subtraction truncation. -/
theorem int_le_etaConstant_of_seqMult_eq_exponent_sub_one {G : Type*} [AddCommGroup G] [Finite G]
    (hn : 2 ≤ AddMonoid.exponent G) {S : Multiset G}
    (hS : (0 : G) ∉ subseqSumSet (AddMonoid.exponent G) S)
    {g : G} (hg : seqMult g S = AddMonoid.exponent G - 1) :
    (S.card : ℤ) - (AddMonoid.exponent G : ℤ) + 2 ≤ (etaConstant G : ℤ) := by
  have h := (not_hasShortZeroSumSubseq_erase_zero_translate hn hS hg).2
  have hScard_ge : AddMonoid.exponent G - 1 ≤ S.card := hg ▸ seqMult_le_card g S
  omega

/-- Over any finite abelian group `G` of exponent at least `2`, `HasPropertyD G` implies Gao's
identity $\mathsf{s}(G) = \eta(G) + \exp(G) - 1$. -/
theorem HasPropertyD.egzConstant_eq_etaConstant_add {G : Type*} [AddCommGroup G] [Finite G]
    (hD : HasPropertyD G) (hn : 2 ≤ AddMonoid.exponent G) :
    egzConstant G = etaConstant G + AddMonoid.exponent G - 1 := by
  apply le_antisymm
  · rcases exists_not_hasZeroSumSubseq_egzConstant_sub_one G with ⟨S, hScard, hSnot⟩
    rcases hD.exists_nodup hn hScard hSnot with ⟨T, hTnd, hST⟩
    have hexp_le : AddMonoid.exponent G ≤ egzConstant G := exponent_le_egzConstant G
    have hSne : S ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hScard
      omega
    have hTne : T ≠ 0 := by
      intro h0
      apply hSne
      simp [hST, h0]
    obtain ⟨g, hgT⟩ := Multiset.exists_mem_of_ne_zero hTne
    have hgS : seqMult g S = AddMonoid.exponent G - 1 := by
      rw [hST, seqMult_nsmul, seqMult_eq_one_of_mem_of_nodup hTnd hgT, mul_one]
    have h0not : (0 : G) ∉ subseqSumSet (AddMonoid.exponent G) S := by
      rwa [zero_mem_subseqSumSet_iff]
    have hle := (not_hasShortZeroSumSubseq_erase_zero_translate hn h0not hgS).2
    omega
  · exact etaConstant_add_exponent_sub_one_le_egzConstant G

/-- Over any finite abelian group `G` of exponent at least `2`, `HasPropertyD G` implies
`HasPropertyC G`. -/
theorem HasPropertyD.hasPropertyC {G : Type*} [AddCommGroup G] [Finite G]
    (hD : HasPropertyD G) (hn : 2 ≤ AddMonoid.exponent G) : HasPropertyC G := by
  intro R hRcard hRnot
  let n := AddMonoid.exponent G
  have h0notR : (0 : G) ∉ R := zero_notMem_of_not_hasShortZeroSumSubseq (by omega) hRnot
  have hegz : egzConstant G = etaConstant G + n - 1 := hD.egzConstant_eq_etaConstant_add hn
  have heta_pos : 0 < etaConstant G := etaConstant_pos G
  let S : Multiset G := R + Multiset.replicate (n - 1) 0
  have hScard : S.card = egzConstant G - 1 := by
    simp only [S, Multiset.card_add, Multiset.card_replicate, hRcard, hegz]
    omega
  have hSnot : ¬ HasZeroSumSubseq n S :=
    (hasZeroSumSubseq_exponent_add_replicate_zero_iff R).not.mpr hRnot
  rcases hD.exists_nodup hn hScard hSnot with ⟨U, -, hSU⟩
  have h0mult : 0 < seqMult (0 : G) ((n - 1) • U) := by
    rw [← hSU]
    simp only [S, seqMult_add, seqMult_replicate_self, seqMult_eq_zero_iff.mpr h0notR, zero_add]
    omega
  have h0memU : (0 : G) ∈ U := (Multiset.mem_nsmul.mp (seqMult_pos_iff.mp h0mult)).2
  rcases Multiset.exists_cons_of_mem h0memU with ⟨T, rfl⟩
  refine ⟨T, ?_⟩
  rw [eq_iff_forall_seqMult_eq]
  intro x
  have hx := congrArg (seqMult x) hSU
  rw [← Multiset.singleton_add, smul_add] at hx
  simp only [S, seqMult_add, seqMult_nsmul] at hx
  by_cases hx0 : x = 0
  · subst hx0
    simp only [seqMult_replicate_self, seqMult_singleton_self, mul_one] at hx
    simp only [seqMult_nsmul]
    omega
  · simp only [seqMult_replicate_of_ne hx0, seqMult_singleton_of_ne hx0, mul_zero, add_zero,
      zero_add] at hx
    simpa only [seqMult_nsmul] using hx

/-! ### Exponents on `ZMod n` and `Fin r → ZMod n`, characterizations, and cyclic benchmark -/

private lemma finite_pi_zmod_of_one_le {n r : ℕ} (hn : 1 ≤ n) : Finite (Fin r → ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  infer_instance

/-- For `1 ≤ n`, the additive group `ZMod n` has exponent `n`. -/
theorem exponent_zmod {n : ℕ} (hn : 1 ≤ n) : AddMonoid.exponent (ZMod n) = n := by
  have hnsmul : ∀ x : ZMod n, n • x = 0 := fun x ↦ by simp [nsmul_eq_mul]
  apply le_antisymm
  · exact AddMonoid.exponent_min' n hn hnsmul
  · have hex : AddMonoid.ExponentExists (ZMod n) := ⟨n, hn, hnsmul⟩
    have hle := AddMonoid.addOrderOf_le_exponent hex (1 : ZMod n)
    rwa [ZMod.addOrderOf_one] at hle

/-- For `1 ≤ n` and `1 ≤ r`, the direct sum $C_n^r$ (`Fin r → ZMod n`) has exponent `n`. -/
theorem exponent_pi_zmod {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    AddMonoid.exponent (Fin r → ZMod n) = n := by
  rw [AddMonoid.exponent_pi]
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun _ _ ↦ by rw [exponent_zmod hn]
  · calc
      n = AddMonoid.exponent (ZMod n) := (exponent_zmod hn).symm
      _ ∣ Finset.univ.lcm (fun _ : Fin r ↦ AddMonoid.exponent (ZMod n)) :=
        Finset.dvd_lcm (Finset.mem_univ ⟨0, hr⟩)

/-- Explicit characterization of `HasShortZeroSumSubseq` on `Fin r → ZMod n` when `1 ≤ n` and
`1 ≤ r`. -/
theorem hasShortZeroSumSubseq_pi_zmod_iff {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {S : Multiset (Fin r → ZMod n)} :
    HasShortZeroSumSubseq S ↔ ∃ T ≤ S, 1 ≤ T.card ∧ T.card ≤ n ∧ T.sum = 0 := by
  simp only [hasShortZeroSumSubseq_iff, exponent_pi_zmod hn hr]

/-- Upper-bound characterization of `egzConstant (Fin r → ZMod n) ≤ ℓ` for `1 ≤ n` and `1 ≤ r`. -/
theorem egzConstant_pi_zmod_le_iff {n r ℓ : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    egzConstant (Fin r → ZMod n) ≤ ℓ ↔
      ∀ S : Multiset (Fin r → ZMod n), ℓ ≤ S.card → HasZeroSumSubseq n S := by
  have : Finite (Fin r → ZMod n) := finite_pi_zmod_of_one_le hn
  rw [egzConstant_le_iff, exponent_pi_zmod hn hr]

/-- Strict lower-bound characterization of `ℓ < egzConstant (Fin r → ZMod n)` for `1 ≤ n` and
`1 ≤ r`. -/
theorem lt_egzConstant_pi_zmod_iff {n r ℓ : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ℓ < egzConstant (Fin r → ZMod n) ↔
      ∃ S : Multiset (Fin r → ZMod n), S.card = ℓ ∧ ¬ HasZeroSumSubseq n S := by
  have : Finite (Fin r → ZMod n) := finite_pi_zmod_of_one_le hn
  rw [lt_egzConstant_iff, exponent_pi_zmod hn hr]

/-- Upper-bound characterization of `etaConstant (Fin r → ZMod n) ≤ ℓ` for `1 ≤ n` and `1 ≤ r`. -/
theorem etaConstant_pi_zmod_le_iff {n r ℓ : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    etaConstant (Fin r → ZMod n) ≤ ℓ ↔
      ∀ S : Multiset (Fin r → ZMod n), ℓ ≤ S.card →
        ∃ T ≤ S, 1 ≤ T.card ∧ T.card ≤ n ∧ T.sum = 0 := by
  have : Finite (Fin r → ZMod n) := finite_pi_zmod_of_one_le hn
  simp_rw [etaConstant_le_iff, hasShortZeroSumSubseq_pi_zmod_iff hn hr]

/-- Strict lower-bound characterization of `ℓ < etaConstant (Fin r → ZMod n)` for `1 ≤ n` and
`1 ≤ r`. -/
theorem lt_etaConstant_pi_zmod_iff {n r ℓ : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ℓ < etaConstant (Fin r → ZMod n) ↔
      ∃ S : Multiset (Fin r → ZMod n), S.card = ℓ ∧
        ¬ ∃ T ≤ S, 1 ≤ T.card ∧ T.card ≤ n ∧ T.sum = 0 := by
  have : Finite (Fin r → ZMod n) := finite_pi_zmod_of_one_le hn
  simp_rw [lt_etaConstant_iff, hasShortZeroSumSubseq_pi_zmod_iff hn hr]

/-- Explicit characterization of `HasPropertyD (Fin r → ZMod n)` for `1 ≤ n` and `1 ≤ r`. -/
theorem hasPropertyD_pi_zmod_iff {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    HasPropertyD (Fin r → ZMod n) ↔
      ∀ S : Multiset (Fin r → ZMod n), S.card = egzConstant (Fin r → ZMod n) - 1 →
        ¬ HasZeroSumSubseq n S → ∃ T : Multiset (Fin r → ZMod n), S = (n - 1) • T := by
  simp only [hasPropertyD_iff, exponent_pi_zmod hn hr]

/-- Explicit characterization of `HasPropertyC (Fin r → ZMod n)` for `1 ≤ n` and `1 ≤ r`. -/
theorem hasPropertyC_pi_zmod_iff {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    HasPropertyC (Fin r → ZMod n) ↔
      ∀ S : Multiset (Fin r → ZMod n), S.card = etaConstant (Fin r → ZMod n) - 1 →
        ¬ HasShortZeroSumSubseq S → ∃ T : Multiset (Fin r → ZMod n), S = (n - 1) • T := by
  simp only [hasPropertyC_iff, exponent_pi_zmod hn hr]

/-- Cyclic Erdős--Ginzburg--Ziv evaluation: for every `1 ≤ n`, the cyclic group `ZMod n` satisfies
$\mathsf{s}(C_n) = 2n - 1$. -/
theorem egzConstant_zmod {n : ℕ} (hn : 1 ≤ n) : egzConstant (ZMod n) = 2 * n - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hexp : AddMonoid.exponent (ZMod n) = n := exponent_zmod hn
  apply le_antisymm
  · rw [egzConstant_le_iff, hexp]
    intro S hS
    exact ZMod.erdos_ginzburg_ziv_multiset S hS
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · exact egzConstant_pos (ZMod 1)
    · have hlt : 2 * n - 2 < egzConstant (ZMod n) := by
        rw [lt_egzConstant_iff, hexp]
        let S : Multiset (ZMod n) :=
          Multiset.replicate (n - 1) 0 + Multiset.replicate (n - 1) 1
        refine ⟨S, ?_, ?_⟩
        · simp only [S, Multiset.card_add, Multiset.card_replicate]
          omega
        · rintro ⟨T, hTS, hTcard, hTsum⟩
          rcases le_add_decomp hTS with ⟨T₀, hT₀, T₁, hT₁, rfl⟩
          have hT₀eq : T₀ = Multiset.replicate T₀.card 0 := eq_replicate_of_le_replicate hT₀
          have hT₁eq : T₁ = Multiset.replicate T₁.card 1 := eq_replicate_of_le_replicate hT₁
          have hc₀ : T₀.card ≤ n - 1 := by simpa using Multiset.card_le_card hT₀
          have hc₁ : T₁.card ≤ n - 1 := by simpa using Multiset.card_le_card hT₁
          rw [Multiset.card_add] at hTcard
          have hsum₁ : (T₁.card : ZMod n) = 0 := by
            have h0 : T₀.sum = 0 := by rw [hT₀eq]; simp
            have h1 : T₁.sum = (T₁.card : ZMod n) := by rw [hT₁eq]; simp
            rw [Multiset.sum_add, h0, h1, zero_add] at hTsum
            exact hTsum
          have hdvd : n ∣ T₁.card := (ZMod.natCast_eq_zero_iff T₁.card n).mp hsum₁
          have hle : n ≤ T₁.card := Nat.le_of_dvd (by omega) hdvd
          omega
      omega

end Papers.arxiv_2610_25271
