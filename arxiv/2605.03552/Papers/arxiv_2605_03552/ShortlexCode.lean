module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Della Fiore, "Pareto-type
   finite-block optimality for source codes: a constrained Markov example", arXiv:2605.03552
   (v1), https://arxiv.org/abs/2605.03552. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Shortlex
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2605_03552.Combinatorics
public import Papers.arxiv_2605_03552.MarkovSource

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shortlex Source Code, Cost-Class Enumeration, Gap Identity, and Length Dichotomy

Formalization of the canonical shortlex source code $C : \mathcal A \to \{0, 1\}^+$ on
admissible strings of the constrained four-symbol Markov source, together with the cost-class
enumeration $S_k$, the exact shortlex gap identity $(2^k - 2) - T_{<k} = S_k / 2$, and the
codeword-length dichotomy $|C(u)| \in \{K(u) - 1, K(u)\}$ with balanced half-splits.

## Main declarations

- `NonemptyBinaryWord`, `nonemptyBinaryWord_lt_iff`, `nonemptyBinaryWord_le_iff`,
  `binWordsOfLength`, `mem_binWordsOfLength`, `card_binWordsOfLength`,
  `sum_card_binWordsOfLength`, `binFinIio`, `mem_binFinIio`,
  `two_pow_sub_two_le_card_binFinIio`, `card_binFinIio_lt_two_pow` — nonempty binary words
  $\{0, 1\}^+$, the shortlex order $\prec_{\mathrm{bin}}$, length slices, and rank bounds.
- `admissibleWord_lt_iff`, `admissibleWord_le_iff`, `admissibleFinIio`, `mem_admissibleFinIio` —
  the canonical order $\prec_{\mathcal X}$ on $\mathcal A$ and its finite initial segments.
- `IsInjectiveSourceCode`, `binRankEquiv`, `binRankEquiv_apply`, `binRankEquiv_length_iff`,
  `admissibleRankEquiv`, `admissibleRankEquiv_apply`, `shortlexCode`, `shortlexCode_def`,
  `binRankEquiv_shortlexCode`, `shortlexCode_injective`, `shortlexCode_length_iff` — rank
  order isomorphisms onto $\mathbb{N}$ and the injective shortlex source code $C$.
- `costClassWords`, `mem_costClassWords`, `costClassCard`, `costClassCard_def`,
  `costClassCard_eq_four_mul_sum`, `costClassCard_two`, `costClassCard_three`,
  `costClassCard_recurrence`, `costClassCard_closed_form_int`, `costClassCard_closed_form`,
  `even_costClassCard`, `two_mul_costClassCard_div_two`, `costClassCard_le_two_pow`,
  `cumCostClassCard`, `cumCostClassCard_def`, `exact_gap_identity`, `cumCostClassCard_eq`,
  `exact_gap_identity_real` — cost classes $S_k$, recurrence, closed form, and exact gap identity.
- `inClassRank`, `inClassRank_def`, `admissibleRankEquiv_eq_cum_add_inClassRank`,
  `inClassRank_lt_costClassCard`, `inClassRank_bijOn_range`,
  `shortlexCode_length_eq_sub_one_iff`, `shortlexCode_length_eq_iff`, `length_dichotomy`,
  `length_dichotomy_counts` — in-class ranking and the codeword-length dichotomy.

## Source correspondence

In `arXiv:2605.03552v1` (Stefano Della Fiore, Section 3):
- Definition 2 (`IsInjectiveSourceCode`), Definition 3 (`shortlexCode`):
  `NonemptyBinaryWord`, `binWordsOfLength`, `binFinIio`, `admissibleFinIio`, `binRankEquiv`,
  `admissibleRankEquiv`, `IsInjectiveSourceCode`, `shortlexCode`.
- Lemma 2 (`\ref{lem:Sk}`): `costClassWords`, `costClassCard`, `costClassCard_eq_four_mul_sum`,
  `costClassCard_two`, `costClassCard_three`, `costClassCard_recurrence`,
  `costClassCard_closed_form_int`, `costClassCard_closed_form`, `even_costClassCard`,
  `two_mul_costClassCard_div_two`, `costClassCard_le_two_pow`.
- Lemma 3 (`\ref{lem:gap}`): `cumCostClassCard`, `exact_gap_identity`, `cumCostClassCard_eq`,
  `exact_gap_identity_real`.
- Proposition 1 (`\ref{prop:dichotomy}`): `inClassRank`,
  `admissibleRankEquiv_eq_cum_add_inClassRank`, `inClassRank_lt_costClassCard`,
  `inClassRank_bijOn_range`, `shortlexCode_length_eq_sub_one_iff`, `shortlexCode_length_eq_iff`,
  `length_dichotomy`, `length_dichotomy_counts`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2605_03552

/-! ### Nonempty Binary Strings $\{0, 1\}^+$ and Shortlex Order $\prec_{\mathrm{bin}}$ -/

/-- Nonempty binary strings $\{0, 1\}^+$ represented as nonempty lists of Booleans
(`false` for $0$ and `true` for `1$). -/
@[ext]
structure NonemptyBinaryWord where
  /-- Underlying nonempty list of bits. -/
  bits : List Bool
  /-- Nonemptiness witness ensuring `bits ≠ []`. -/
  nonempty : bits ≠ []
  deriving DecidableEq

lemma nonemptyBinaryWord_length_pos (b : NonemptyBinaryWord) : 0 < b.bits.length :=
  List.length_pos_of_ne_nil b.nonempty

instance : Infinite NonemptyBinaryWord :=
  Infinite.of_injective
    (fun n : ℕ ↦ ⟨List.replicate (n + 1) false, by simp⟩)
    fun m n h ↦ by
      have hlen := congrArg (fun b : NonemptyBinaryWord ↦ b.bits.length) h
      simpa using hlen

/-- Shortlex key `(b.bits.length, b.bits)` in `ℕ ×ₗ List Bool` for `NonemptyBinaryWord`. -/
def NonemptyBinaryWord.toShortlexKey (b : NonemptyBinaryWord) : ℕ ×ₗ List Bool :=
  toLex (b.bits.length, b.bits)

/-- Definitional unfolding of `NonemptyBinaryWord.toShortlexKey`. -/
lemma NonemptyBinaryWord.toShortlexKey_def (b : NonemptyBinaryWord) :
    b.toShortlexKey = toLex (b.bits.length, b.bits) := rfl

lemma NonemptyBinaryWord.toShortlexKey_injective :
    Function.Injective NonemptyBinaryWord.toShortlexKey := by
  intro b₁ b₂ h
  exact NonemptyBinaryWord.ext (Prod.ext_iff.mp (toLex.injective h)).2

instance : LinearOrder NonemptyBinaryWord :=
  LinearOrder.lift' NonemptyBinaryWord.toShortlexKey NonemptyBinaryWord.toShortlexKey_injective

/-- Strict shortlex comparison on `NonemptyBinaryWord`. -/
@[simp]
theorem nonemptyBinaryWord_lt_iff (b₁ b₂ : NonemptyBinaryWord) :
    b₁ < b₂ ↔ List.Shortlex (· < ·) b₁.bits b₂.bits := by
  change b₁.toShortlexKey < b₂.toShortlexKey ↔ _
  rw [NonemptyBinaryWord.toShortlexKey_def, NonemptyBinaryWord.toShortlexKey_def,
    Prod.Lex.toLex_lt_toLex, List.shortlex_def]
  rfl

/-- Non-strict shortlex comparison on `NonemptyBinaryWord`. -/
@[simp]
theorem nonemptyBinaryWord_le_iff (b₁ b₂ : NonemptyBinaryWord) :
    b₁ ≤ b₂ ↔ b₁ = b₂ ∨ List.Shortlex (· < ·) b₁.bits b₂.bits := by
  rw [le_iff_eq_or_lt, nonemptyBinaryWord_lt_iff]

lemma nonemptyBinaryWord_lt_of_length_lt {b₁ b₂ : NonemptyBinaryWord}
    (h : b₁.bits.length < b₂.bits.length) : b₁ < b₂ :=
  (nonemptyBinaryWord_lt_iff b₁ b₂).mpr (List.Shortlex.of_length_lt h)

lemma nonemptyBinaryWord_length_le_of_lt {b₁ b₂ : NonemptyBinaryWord} (h : b₁ < b₂) :
    b₁.bits.length ≤ b₂.bits.length := by
  rcases List.shortlex_def.mp ((nonemptyBinaryWord_lt_iff b₁ b₂).mp h) with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Embedding of Boolean tuples `Fin m → Bool` (`1 ≤ m`) into `NonemptyBinaryWord`. -/
def binOfFnEmbedding (m : ℕ) (hm : 1 ≤ m) :
    (Fin m → Bool) ↪ NonemptyBinaryWord where
  toFun f := ⟨List.ofFn f, List.ne_nil_of_length_pos (by simp; omega)⟩
  inj' f₁ f₂ h := funext fun i ↦ by
    have hi := congrArg (fun b : NonemptyBinaryWord ↦ b.bits[i.1]?) h
    simpa using hi

/-- Definitional unfolding of `binOfFnEmbedding`. -/
lemma binOfFnEmbedding_def (m : ℕ) (hm : 1 ≤ m) :
    binOfFnEmbedding m hm =
      ⟨fun f ↦ ⟨List.ofFn f, List.ne_nil_of_length_pos (by simp; omega)⟩,
        fun f₁ f₂ h ↦ funext fun i ↦ by
          have hi := congrArg (fun b : NonemptyBinaryWord ↦ b.bits[i.1]?) h
          simpa using hi⟩ := rfl

@[simp, grind =]
lemma binOfFnEmbedding_apply (m : ℕ) (hm : 1 ≤ m) (f : Fin m → Bool) :
    (binOfFnEmbedding m hm f).bits = List.ofFn f := rfl

/-- Finite set of all nonempty binary words of length `m` (`∅` when `m = 0`). -/
def binWordsOfLength (m : ℕ) : Finset NonemptyBinaryWord :=
  if hm : 1 ≤ m then
    (Finset.univ : Finset (Fin m → Bool)).map (binOfFnEmbedding m hm)
  else ∅

/-- Definitional unfolding of `binWordsOfLength`. -/
lemma binWordsOfLength_def (m : ℕ) :
    binWordsOfLength m =
      if hm : 1 ≤ m then
        (Finset.univ : Finset (Fin m → Bool)).map (binOfFnEmbedding m hm)
      else ∅ := rfl

/-- Membership in `binWordsOfLength m` characterizes length `m`. -/
@[simp, grind =]
theorem mem_binWordsOfLength (m : ℕ) (b : NonemptyBinaryWord) :
    b ∈ binWordsOfLength m ↔ b.bits.length = m := by
  rw [binWordsOfLength_def]
  split_ifs with hm
  · rw [Finset.mem_map]
    constructor
    · rintro ⟨f, _, rfl⟩
      simp
    · intro hlen
      let f : Fin m → Bool := fun i ↦ b.bits[i.1]'(by omega)
      have hlist : List.ofFn f = b.bits :=
        List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp [f]
      exact ⟨f, Finset.mem_univ f, NonemptyBinaryWord.ext hlist⟩
  · have hpos := nonemptyBinaryWord_length_pos b
    simp only [Finset.notMem_empty, false_iff]
    omega

/-- Cardinality of `binWordsOfLength m`: `0` for `m = 0` and `2 ^ m` for `m ≥ 1`. -/
@[simp, grind =]
theorem card_binWordsOfLength (m : ℕ) :
    (binWordsOfLength m).card = if m = 0 then 0 else 2 ^ m := by
  rw [binWordsOfLength_def]
  split_ifs with hm h0 h0
  · omega
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · simp
  · omega

/-- Total number of nonempty binary words of lengths in `[1, m)` for `1 ≤ m`. -/
theorem sum_card_binWordsOfLength {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Ico 1 m, (binWordsOfLength r).card = 2 ^ m - 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih, card_binWordsOfLength k]
    split_ifs with h0
    · omega
    · have hpow : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      rw [pow_succ]
      omega

/-- Finite initial segment `{b' : NonemptyBinaryWord | b' < b}` under shortlex order. -/
def binFinIio (b : NonemptyBinaryWord) : Finset NonemptyBinaryWord :=
  ((Finset.Ico 1 (b.bits.length + 1)).biUnion binWordsOfLength).filter (fun b' ↦ b' < b)

/-- Definitional unfolding of `binFinIio`. -/
lemma binFinIio_def (b : NonemptyBinaryWord) :
    binFinIio b =
      ((Finset.Ico 1 (b.bits.length + 1)).biUnion binWordsOfLength).filter (fun b' ↦ b' < b) :=
  rfl

/-- Membership in `binFinIio b` is equivalent to `b' < b`. -/
@[simp, grind =]
theorem mem_binFinIio (b b' : NonemptyBinaryWord) : b' ∈ binFinIio b ↔ b' < b := by
  rw [binFinIio_def, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · exact fun h ↦ h.2
  · intro hlt
    refine ⟨⟨b'.bits.length, Finset.mem_Ico.mpr ?_, (mem_binWordsOfLength _ b').mpr rfl⟩, hlt⟩
    exact ⟨nonemptyBinaryWord_length_pos b',
      Nat.lt_succ_of_le (nonemptyBinaryWord_length_le_of_lt hlt)⟩

private lemma pairwiseDisjoint_binWordsOfLength (s : Set ℕ) :
    s.PairwiseDisjoint binWordsOfLength := by
  intro r₁ _ r₂ _ hne
  refine Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ ?_
  rw [mem_binWordsOfLength] at hb₁ hb₂
  exact hne (hb₁.symm.trans hb₂)

/-- Every binary word of length `m` has at least `2 ^ m - 2` predecessors in shortlex order. -/
theorem two_pow_sub_two_le_card_binFinIio (b : NonemptyBinaryWord) :
    2 ^ b.bits.length - 2 ≤ (binFinIio b).card := by
  let S := (Finset.Ico 1 b.bits.length).biUnion binWordsOfLength
  have hsub : S ⊆ binFinIio b := by
    intro b' hb'
    rw [Finset.mem_biUnion] at hb'
    rcases hb' with ⟨r, hr, hbr⟩
    rw [Finset.mem_Ico] at hr
    rw [mem_binWordsOfLength] at hbr
    exact (mem_binFinIio b b').mpr (nonemptyBinaryWord_lt_of_length_lt (by omega))
  have hcard : S.card = 2 ^ b.bits.length - 2 := by
    rw [Finset.card_biUnion (pairwiseDisjoint_binWordsOfLength _)]
    exact sum_card_binWordsOfLength (nonemptyBinaryWord_length_pos b)
  exact hcard ▸ Finset.card_le_card hsub

/-- Every binary word of length `m` has strictly fewer than `2 ^ (m + 1) - 2` predecessors
in shortlex order. -/
theorem card_binFinIio_lt_two_pow (b : NonemptyBinaryWord) :
    (binFinIio b).card < 2 ^ (b.bits.length + 1) - 2 := by
  let T := (Finset.Ico 1 (b.bits.length + 1)).biUnion binWordsOfLength
  have hsub : binFinIio b ⊂ T := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    have hbT : b ∈ T := Finset.mem_biUnion.mpr
      ⟨b.bits.length, Finset.mem_Ico.mpr ⟨nonemptyBinaryWord_length_pos b, Nat.lt_succ_self _⟩,
        (mem_binWordsOfLength _ b).mpr rfl⟩
    rw [← heq, mem_binFinIio] at hbT
    exact lt_irrefl b hbT
  have hcard : T.card = 2 ^ (b.bits.length + 1) - 2 := by
    rw [Finset.card_biUnion (pairwiseDisjoint_binWordsOfLength _)]
    exact sum_card_binWordsOfLength (by omega)
  exact hcard ▸ Finset.card_lt_card hsub

/-! ### Order $\prec_{\mathcal X}$ on Admissible Strings $\mathcal A$ -/

/-- Lexicographic order key `(infoCostNat u.1, (u.1.length, u.1))` for `AdmissibleWord`. -/
def AdmissibleWord.toOrderKey (u : AdmissibleWord) : ℕ ×ₗ (ℕ ×ₗ List Symbol) :=
  toLex (infoCostNat u.1, toLex (u.1.length, u.1))

/-- Definitional unfolding of `AdmissibleWord.toOrderKey`. -/
lemma AdmissibleWord.toOrderKey_def (u : AdmissibleWord) :
    u.toOrderKey = toLex (infoCostNat u.1, toLex (u.1.length, u.1)) := rfl

lemma AdmissibleWord.toOrderKey_injective :
    Function.Injective AdmissibleWord.toOrderKey := by
  intro u v h
  exact Subtype.ext (Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)).2

noncomputable instance (priority := high) : LinearOrder AdmissibleWord :=
  LinearOrder.lift' AdmissibleWord.toOrderKey AdmissibleWord.toOrderKey_injective

noncomputable instance (priority := high) : PartialOrder AdmissibleWord :=
  LinearOrder.toPartialOrder

noncomputable instance (priority := high) : Preorder AdmissibleWord :=
  PartialOrder.toPreorder

noncomputable instance (priority := high) : LE AdmissibleWord :=
  Preorder.toLE

noncomputable instance (priority := high) : LT AdmissibleWord :=
  Preorder.toLT

noncomputable instance (priority := high) : DecidableLE AdmissibleWord :=
  LinearOrder.toDecidableLE

noncomputable instance (priority := high) : DecidableLT AdmissibleWord :=
  LinearOrder.toDecidableLT

/-- Strict comparison $\prec_{\mathcal X}$ on `AdmissibleWord`: first by `infoCostNat`, then by
shortlex order over $A < B < C < D$. -/
@[simp]
theorem admissibleWord_lt_iff (u v : AdmissibleWord) :
    u < v ↔
      infoCostNat u.1 < infoCostNat v.1 ∨
        infoCostNat u.1 = infoCostNat v.1 ∧ List.Shortlex (· < ·) u.1 v.1 := by
  change u.toOrderKey < v.toOrderKey ↔ _
  rw [AdmissibleWord.toOrderKey_def, AdmissibleWord.toOrderKey_def, Prod.Lex.toLex_lt_toLex,
    Prod.Lex.toLex_lt_toLex, List.shortlex_def]
  rfl

/-- Non-strict comparison $\preceq_{\mathcal X}$ on `AdmissibleWord`. -/
@[simp]
theorem admissibleWord_le_iff (u v : AdmissibleWord) :
    u ≤ v ↔
      u = v ∨ infoCostNat u.1 < infoCostNat v.1 ∨
        infoCostNat u.1 = infoCostNat v.1 ∧ List.Shortlex (· < ·) u.1 v.1 := by
  rw [le_iff_eq_or_lt, admissibleWord_lt_iff]

private lemma admissibleWord_lt_of_infoCostNat_lt {u v : AdmissibleWord}
    (h : infoCostNat u.1 < infoCostNat v.1) : u < v :=
  (admissibleWord_lt_iff u v).mpr (Or.inl h)

private lemma infoCostNat_le_of_lt {u v : AdmissibleWord} (h : u < v) :
    infoCostNat u.1 ≤ infoCostNat v.1 := by
  rcases (admissibleWord_lt_iff u v).mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Finite initial segment `{v : AdmissibleWord | v < u}` under $\prec_{\mathcal X}$. -/
noncomputable def admissibleFinIio (u : AdmissibleWord) : Finset AdmissibleWord :=
  ((Finset.Ico 1 (infoCostNat u.1 + 1)).biUnion admissibleWordsOfLength).filter (fun v ↦ v < u)

/-- Definitional unfolding of `admissibleFinIio`. -/
lemma admissibleFinIio_def (u : AdmissibleWord) :
    admissibleFinIio u =
      ((Finset.Ico 1 (infoCostNat u.1 + 1)).biUnion admissibleWordsOfLength).filter
        (fun v ↦ v < u) :=
  rfl

/-- Membership in `admissibleFinIio u` is equivalent to `v < u`. -/
@[simp, grind =]
theorem mem_admissibleFinIio (u v : AdmissibleWord) : v ∈ admissibleFinIio u ↔ v < u := by
  rw [admissibleFinIio_def, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · exact fun h ↦ h.2
  · intro hlt
    have hcost : infoCostNat v.1 ≤ infoCostNat u.1 := infoCostNat_le_of_lt hlt
    have hlen : v.1.length ≤ infoCostNat v.1 := by
      rw [infoCostNat_def]
      omega
    refine ⟨⟨v.1.length, Finset.mem_Ico.mpr ?_, (mem_admissibleWordsOfLength _ v).mpr rfl⟩, hlt⟩
    exact ⟨isAdmissible_length_pos v.2, Nat.lt_succ_of_le (le_trans hlen hcost)⟩

/-! ### Rank Order Isomorphisms & Shortlex Source Code $C : \mathcal A \to \{0, 1\}^+$ -/

/-- A binary source code $C : \mathcal A \to \{0, 1\}^+$ is injective if it is one-to-one on
admissible strings. -/
def IsInjectiveSourceCode (C : AdmissibleWord → NonemptyBinaryWord) : Prop :=
  Function.Injective C

/-- Definitional unfolding of `IsInjectiveSourceCode`. -/
lemma isInjectiveSourceCode_def (C : AdmissibleWord → NonemptyBinaryWord) :
    IsInjectiveSourceCode C = Function.Injective C := rfl

/-- Characterization of `IsInjectiveSourceCode`. -/
@[simp, grind =]
theorem isInjectiveSourceCode_iff (C : AdmissibleWord → NonemptyBinaryWord) :
    IsInjectiveSourceCode C ↔ Function.Injective C := Iff.rfl

private theorem rank_strictMono_and_surjective {α : Type*} [LinearOrder α] [Infinite α]
    (finIio : α → Finset α) (hmem : ∀ a b : α, b ∈ finIio a ↔ b < a) :
    StrictMono (fun a ↦ (finIio a).card) ∧ Function.Surjective (fun a ↦ (finIio a).card) := by
  have hmono : StrictMono (fun a ↦ (finIio a).card) := by
    intro a b hab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ (hmem b x).mpr (lt_trans ((hmem a x).mp hx) hab), fun heq ↦ ?_⟩
    have ha : a ∈ finIio b := (hmem b a).mpr hab
    rw [← heq, hmem] at ha
    exact lt_irrefl a ha
  refine ⟨hmono, fun n ↦ ?_⟩
  induction n with
  | zero =>
    obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
    let S := insert x₀ (finIio x₀)
    let a := S.min' (Finset.insert_nonempty x₀ _)
    have ha_le : a ≤ x₀ := Finset.min'_le S x₀ (Finset.mem_insert_self x₀ _)
    have hempty : finIio a = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hya : y < a := (hmem a y).mp hy
      have hyS : y ∈ S := Finset.mem_insert_of_mem ((hmem x₀ y).mpr (lt_of_lt_of_le hya ha_le))
      exact not_lt_of_ge (Finset.min'_le S y hyS) hya
    exact ⟨a, by simp [hempty]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    have hex : ∃ b : α, a < b := by
      by_contra! hle
      have huniv : (Set.univ : Set α) ⊆ (insert a (finIio a) : Finset α) := by
        intro x _
        rcases eq_or_lt_of_le (hle x) with hxa | hlt
        · rw [hxa]
          exact Finset.mem_coe.mpr (Finset.mem_insert_self a _)
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem ((hmem a x).mpr hlt))
      exact Set.infinite_univ ((insert a (finIio a)).finite_toSet.subset huniv)
    obtain ⟨b, hab⟩ := hex
    let T := (insert b (finIio b)).filter (fun x ↦ a < x)
    have hbT : b ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_insert_self b _, hab⟩
    let c := T.min' ⟨b, hbT⟩
    have hac : a < c := (Finset.mem_filter.mp (Finset.min'_mem T ⟨b, hbT⟩)).2
    have hsucc : ∀ x : α, a < x → c ≤ x := by
      intro x hax
      rcases le_or_gt x b with hxb | hbx
      · have hxT : x ∈ T := by
          rw [Finset.mem_filter, Finset.mem_insert, hmem]
          exact ⟨le_iff_eq_or_lt.mp hxb, hax⟩
        exact Finset.min'_le T x hxT
      · exact le_trans (Finset.min'_le T b hbT) (le_of_lt hbx)
    have hfin : finIio c = insert a (finIio a) := by
      ext x
      rw [hmem, Finset.mem_insert, hmem]
      constructor
      · intro hxc
        by_contra! hnot
        have hax : a < x := lt_of_le_of_ne hnot.2 (Ne.symm hnot.1)
        exact not_lt_of_ge (hsucc x hax) hxc
      · rintro (rfl | hxa)
        · exact hac
        · exact lt_trans hxa hac
    have ha_not : a ∉ finIio a := by
      rw [hmem]
      exact lt_irrefl a
    exact ⟨c, by simp [hfin, Finset.card_insert_of_notMem ha_not, ha]⟩

lemma binRank_strictMono : StrictMono (fun b : NonemptyBinaryWord ↦ (binFinIio b).card) :=
  (rank_strictMono_and_surjective binFinIio mem_binFinIio).1

lemma binRank_surjective :
    Function.Surjective (fun b : NonemptyBinaryWord ↦ (binFinIio b).card) :=
  (rank_strictMono_and_surjective binFinIio mem_binFinIio).2

/-- Rank order isomorphism enumerating `NonemptyBinaryWord` in shortlex order
$\prec_{\mathrm{bin}}$. -/
noncomputable def binRankEquiv : NonemptyBinaryWord ≃o ℕ where
  toFun b := (binFinIio b).card
  invFun := Function.surjInv binRank_surjective
  left_inv b := binRank_strictMono.injective
    (Function.rightInverse_surjInv binRank_surjective (binFinIio b).card)
  right_inv := Function.rightInverse_surjInv binRank_surjective
  map_rel_iff' := binRank_strictMono.le_iff_le

/-- Evaluation of `binRankEquiv` as the cardinality of `binFinIio b`. -/
@[simp, grind =]
theorem binRankEquiv_apply (b : NonemptyBinaryWord) :
    binRankEquiv b = (binFinIio b).card := rfl

/-- Characterization of the length of a nonempty binary word via its shortlex rank. -/
theorem binRankEquiv_length_iff :
    ∀ (b : NonemptyBinaryWord) (m : ℕ), 1 ≤ m →
      (b.bits.length = m ↔ 2 ^ m - 2 ≤ binRankEquiv b ∧ binRankEquiv b < 2 ^ (m + 1) - 2) := by
  intro b m hm
  rw [binRankEquiv_apply]
  constructor
  · rintro rfl
    exact ⟨two_pow_sub_two_le_card_binFinIio b, card_binFinIio_lt_two_pow b⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' := two_pow_sub_two_le_card_binFinIio b
    have hhi' := card_binFinIio_lt_two_pow b
    rcases lt_trichotomy b.bits.length m with hlt | heq | hgt
    · have hpow : 2 ^ (b.bits.length + 1) ≤ 2 ^ m :=
        Nat.pow_le_pow_right (by omega) hlt
      omega
    · exact heq
    · have hpow : 2 ^ (m + 1) ≤ 2 ^ b.bits.length :=
        Nat.pow_le_pow_right (by omega) hgt
      omega

lemma admissibleRank_strictMono :
    StrictMono (fun u : AdmissibleWord ↦ (admissibleFinIio u).card) :=
  (rank_strictMono_and_surjective admissibleFinIio mem_admissibleFinIio).1

lemma admissibleRank_surjective :
    Function.Surjective (fun u : AdmissibleWord ↦ (admissibleFinIio u).card) :=
  (rank_strictMono_and_surjective admissibleFinIio mem_admissibleFinIio).2

/-- Rank order isomorphism enumerating `AdmissibleWord` in $\prec_{\mathcal X}$-order. -/
noncomputable def admissibleRankEquiv : AdmissibleWord ≃o ℕ where
  toFun u := (admissibleFinIio u).card
  invFun := Function.surjInv admissibleRank_surjective
  left_inv u := admissibleRank_strictMono.injective
    (Function.rightInverse_surjInv admissibleRank_surjective (admissibleFinIio u).card)
  right_inv := Function.rightInverse_surjInv admissibleRank_surjective
  map_rel_iff' := admissibleRank_strictMono.le_iff_le

/-- Evaluation of `admissibleRankEquiv` as the cardinality of `admissibleFinIio u`. -/
@[simp, grind =]
theorem admissibleRankEquiv_apply (u : AdmissibleWord) :
    admissibleRankEquiv u = (admissibleFinIio u).card := rfl

/-- Canonical shortlex source code $C : \mathcal A \to \{0, 1\}^+$ mapping the $j$-th admissible
word in $\prec_{\mathcal X}$-order to the $j$-th nonempty binary word in shortlex order
$\prec_{\mathrm{bin}}$. -/
noncomputable def shortlexCode : AdmissibleWord ≃o NonemptyBinaryWord :=
  admissibleRankEquiv.trans binRankEquiv.symm

/-- Definitional unfolding of `shortlexCode`. -/
lemma shortlexCode_def :
    shortlexCode = admissibleRankEquiv.trans binRankEquiv.symm := rfl

/-- `shortlexCode` preserves the rank under `binRankEquiv` and `admissibleRankEquiv`. -/
theorem binRankEquiv_shortlexCode (u : AdmissibleWord) :
    binRankEquiv (shortlexCode u) = admissibleRankEquiv u := by
  simp [shortlexCode_def]

/-- The canonical shortlex source code is injective on admissible strings. -/
theorem shortlexCode_injective : IsInjectiveSourceCode shortlexCode :=
  shortlexCode.injective

/-- Characterization of the codeword length `(shortlexCode u).bits.length` via the rank of `u`. -/
theorem shortlexCode_length_iff :
    ∀ (u : AdmissibleWord) (m : ℕ), 1 ≤ m →
      ((shortlexCode u).bits.length = m ↔
        2 ^ m - 2 ≤ admissibleRankEquiv u ∧ admissibleRankEquiv u < 2 ^ (m + 1) - 2) := by
  intro u m hm
  rw [binRankEquiv_length_iff (shortlexCode u) m hm, binRankEquiv_shortlexCode]

/-! ### Cost Classes $S_k$, Recurrence, Closed Form, and Exact Gap Identity -/

/-- Every admissible word has integer information cost at least `2`. -/
theorem two_le_infoCostNat (u : AdmissibleWord) : 2 ≤ infoCostNat u.1 := by
  have hpos := isAdmissible_length_pos u.2
  rw [infoCostNat_def]
  omega

/-- Finite set of all admissible words with integer information cost `k`. -/
def costClassWords (k : ℕ) : Finset AdmissibleWord :=
  ((Finset.Ico 1 (k + 1)).biUnion admissibleWordsOfLength).filter (fun u ↦ infoCostNat u.1 = k)

/-- Definitional unfolding of `costClassWords`. -/
lemma costClassWords_def (k : ℕ) :
    costClassWords k =
      ((Finset.Ico 1 (k + 1)).biUnion admissibleWordsOfLength).filter
        (fun u ↦ infoCostNat u.1 = k) :=
  rfl

/-- Membership in `costClassWords k` characterizes `infoCostNat u.1 = k`. -/
@[simp, grind =]
theorem mem_costClassWords (k : ℕ) (u : AdmissibleWord) :
    u ∈ costClassWords k ↔ infoCostNat u.1 = k := by
  rw [costClassWords_def, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · exact fun h ↦ h.2
  · intro hk
    have hlen : u.1.length ≤ infoCostNat u.1 := by
      rw [infoCostNat_def]
      omega
    refine ⟨⟨u.1.length, Finset.mem_Ico.mpr ?_, (mem_admissibleWordsOfLength _ u).mpr rfl⟩, hk⟩
    exact ⟨isAdmissible_length_pos u.2, Nat.lt_succ_of_le (hk ▸ hlen)⟩

/-- No admissible word has integer information cost strictly less than `2`. -/
theorem costClassWords_eq_empty_of_lt_two {k : ℕ} (hk : k < 2) : costClassWords k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_costClassWords] at hu
  have h2 := two_le_infoCostNat u
  omega

/-- Cardinality $S_k := \#\{u \in \mathcal A : K(u) = k\}$ of cost class `k`. -/
def costClassCard (k : ℕ) : ℕ := (costClassWords k).card

/-- Definitional unfolding of `costClassCard`. -/
lemma costClassCard_def (k : ℕ) : costClassCard k = (costClassWords k).card := rfl

/-- For `k < 2`, `costClassCard k = 0`. -/
theorem costClassCard_eq_zero_of_lt_two {k : ℕ} (hk : k < 2) : costClassCard k = 0 := by
  rw [costClassCard_def, costClassWords_eq_empty_of_lt_two hk, Finset.card_empty]

private lemma pairwiseDisjoint_admissibleWordsOfLength (s : Set ℕ) :
    s.PairwiseDisjoint admissibleWordsOfLength := by
  intro l₁ _ l₂ _ hne
  refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
  rw [mem_admissibleWordsOfLength] at hu₁ hu₂
  exact hne (hu₁.symm.trans hu₂)

/-- Weighted binomial sum formula for cost-class cardinality `costClassCard k` ($k \ge 2$). -/
theorem costClassCard_eq_four_mul_sum {k : ℕ} (hk : 2 ≤ k) :
    costClassCard k = 4 * ∑ j ∈ Finset.range (k - 1), uCoeff (k - 2) j := by
  have hpart : costClassWords k =
      (Finset.Ico 1 k).biUnion
        (fun l ↦ (admissibleWordsOfLength l).filter (fun u ↦ cdCount u.1 = k - 1 - l)) := by
    ext u
    rw [mem_costClassWords, Finset.mem_biUnion]
    constructor
    · intro hu
      have hpos := isAdmissible_length_pos u.2
      rw [infoCostNat_def] at hu
      refine ⟨u.1.length, Finset.mem_Ico.mpr ⟨hpos, by omega⟩, Finset.mem_filter.mpr ?_⟩
      exact ⟨(mem_admissibleWordsOfLength _ u).mpr rfl, by omega⟩
    · rintro ⟨l, hl, hu⟩
      rw [Finset.mem_Ico] at hl
      rw [Finset.mem_filter, mem_admissibleWordsOfLength] at hu
      rw [infoCostNat_def, hu.1, hu.2]
      omega
  have hdisj : (Finset.Ico 1 k : Set ℕ).PairwiseDisjoint
      (fun l ↦ (admissibleWordsOfLength l).filter (fun u ↦ cdCount u.1 = k - 1 - l)) := by
    intro l₁ hl₁ l₂ hl₂ hne
    exact (pairwiseDisjoint_admissibleWordsOfLength _ hl₁ hl₂ hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [costClassCard_def, hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ l ∈ Finset.Ico 1 k,
      ((admissibleWordsOfLength l).filter (fun u ↦ cdCount u.1 = k - 1 - l)).card =
        4 * uCoeff (k - 2) ((k - 1 - l : ℕ) : ℤ) := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    rw [card_admissibleWordsOfLength_cdCount_eq hl.1 (k - 1 - l), uCoeff_nat]
    split_ifs with hle
    · rw [show k - 2 - (k - 1 - l) = l - 1 by omega]
      ring
    · rw [mul_zero, Nat.choose_eq_zero_of_lt (by omega), mul_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun l _ ↦ k - 1 - l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Ico] at hl
    rw [Finset.mem_range]
    omega
  · intro l₁ hl₁ l₂ hl₂ heq
    simp only [Finset.mem_Ico] at hl₁ hl₂
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    refine ⟨k - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

/-- Closed form for `3 * costClassCard k` in `ℤ` for `k ≥ 2`. -/
theorem costClassCard_closed_form_int {k : ℕ} (hk : 2 ≤ k) :
    (3 * costClassCard k : ℤ) = 2 ^ (k + 1) + 4 * (-1 : ℤ) ^ k := by
  rw [costClassCard_eq_four_mul_sum hk]
  have h := four_mul_sum_uCoeff_eq (k - 2)
  rw [show k - 2 + 1 = k - 1 by omega, show k - 2 + 3 = k + 1 by omega,
    show k - 2 + 2 = k by omega] at h
  exact_mod_cast h

/-- Base value $S_2 = 4$. -/
theorem costClassCard_two : costClassCard 2 = 4 := by
  have h := costClassCard_closed_form_int (k := 2) (by omega)
  omega

/-- Base value $S_3 = 4$. -/
theorem costClassCard_three : costClassCard 3 = 4 := by
  have h := costClassCard_closed_form_int (k := 3) (by omega)
  omega

/-- Linear recurrence $S_k = S_{k-1} + 2 S_{k-2}$ for all $k \ge 4$. -/
theorem costClassCard_recurrence {k : ℕ} (hk : 4 ≤ k) :
    costClassCard k = costClassCard (k - 1) + 2 * costClassCard (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h0 := costClassCard_closed_form_int (k := 4 + m) (by omega)
  have h1 := costClassCard_closed_form_int (k := 4 + m - 1) (by omega)
  have h2 := costClassCard_closed_form_int (k := 4 + m - 2) (by omega)
  rw [show 4 + m - 1 = 3 + m by omega] at h1 ⊢
  rw [show 4 + m - 2 = 2 + m by omega] at h2 ⊢
  have hp : (2 : ℤ) ^ (4 + m + 1) = 2 ^ (3 + m + 1) + 2 * 2 ^ (2 + m + 1) := by
    ring
  have hs : (-1 : ℤ) ^ (4 + m) = (-1 : ℤ) ^ (3 + m) + 2 * (-1 : ℤ) ^ (2 + m) := by
    ring
  omega

/-- Real-valued closed form $S_k = (2^{k+1} + 4(-1)^k) / 3$ for all $k \ge 2$. -/
theorem costClassCard_closed_form {k : ℕ} (hk : 2 ≤ k) :
    (costClassCard k : ℝ) = ((2 : ℝ) ^ (k + 1) + 4 * (-1 : ℝ) ^ k) / 3 := by
  have h : (3 * (costClassCard k : ℝ)) = (2 : ℝ) ^ (k + 1) + 4 * (-1 : ℝ) ^ k := by
    exact_mod_cast costClassCard_closed_form_int hk
  linarith

/-- Every cost class $S_k$ ($k \ge 2$) has even cardinality. -/
theorem even_costClassCard {k : ℕ} (hk : 2 ≤ k) : 2 ∣ costClassCard k := by
  have h := costClassCard_closed_form_int hk
  have hp : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have hmod : ((3 * costClassCard k : ℕ) : ℤ) % 2 = 0 := by
    push_cast
    rw [h, hp]
    omega
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- Exact halving identity `2 * (costClassCard k / 2) = costClassCard k` for `k ≥ 2`. -/
theorem two_mul_costClassCard_div_two {k : ℕ} (hk : 2 ≤ k) :
    2 * (costClassCard k / 2) = costClassCard k :=
  Nat.mul_div_cancel' (even_costClassCard hk)

/-- Upper bound $S_k \le 2^k$ for all $k \ge 2$. -/
theorem costClassCard_le_two_pow {k : ℕ} (hk : 2 ≤ k) : costClassCard k ≤ 2 ^ k := by
  have h := costClassCard_closed_form_int hk
  have hsq : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hs : (-1 : ℤ) ^ k ≤ 1 := by nlinarith
  have hp : (4 : ℤ) ≤ 2 ^ k := by
    exact_mod_cast (by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk)
  have h3 : (3 * costClassCard k : ℤ) ≤ 3 * 2 ^ k := by
    rw [h, pow_succ]
    linarith
  exact_mod_cast (by linarith : (costClassCard k : ℤ) ≤ 2 ^ k)

/-- Cumulative count $T_{<k} := \sum_{j=2}^{k-1} S_j$ of admissible strings with cost strictly
less than `k`. -/
def cumCostClassCard (k : ℕ) : ℕ := ∑ j ∈ Finset.Ico 2 k, costClassCard j

/-- Definitional unfolding of `cumCostClassCard`. -/
lemma cumCostClassCard_def (k : ℕ) :
    cumCostClassCard k = ∑ j ∈ Finset.Ico 2 k, costClassCard j := rfl

/-- Base value `cumCostClassCard 2 = 0`. -/
@[simp, grind =]
theorem cumCostClassCard_two : cumCostClassCard 2 = 0 := by
  simp [cumCostClassCard_def]

/-- Step recurrence `cumCostClassCard (k + 1) = cumCostClassCard k + costClassCard k` for
`2 ≤ k`. -/
theorem cumCostClassCard_succ {k : ℕ} (hk : 2 ≤ k) :
    cumCostClassCard (k + 1) = cumCostClassCard k + costClassCard k := by
  rw [cumCostClassCard_def, cumCostClassCard_def, Finset.sum_Ico_succ_top hk]

private lemma cumCostClassCard_add_half_eq {k : ℕ} (hk : 2 ≤ k) :
    cumCostClassCard k + costClassCard k / 2 = 2 ^ k - 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [costClassCard_two]
  | succ k hk ih =>
    have hsucc : cumCostClassCard (k + 1) = cumCostClassCard k + costClassCard k :=
      cumCostClassCard_succ hk
    have h1 := costClassCard_closed_form_int hk
    have h2 := costClassCard_closed_form_int (k := k + 1) (by omega)
    have hd1 := two_mul_costClassCard_div_two hk
    have hd2 := two_mul_costClassCard_div_two (k := k + 1) (by omega)
    have hpow : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    have hihN : cumCostClassCard k + costClassCard k / 2 + 2 = 2 ^ k := by omega
    have hihZ : (cumCostClassCard k : ℤ) + (costClassCard k / 2 : ℤ) = 2 ^ k - 2 := by
      have htmp : (cumCostClassCard k : ℤ) + (costClassCard k / 2 : ℤ) + 2 = 2 ^ k := by
        exact_mod_cast hihN
      linarith
    have hsuccZ : (cumCostClassCard (k + 1) : ℤ) =
        (cumCostClassCard k : ℤ) + (costClassCard k : ℤ) := by
      exact_mod_cast hsucc
    have hd1Z : 2 * (costClassCard k / 2 : ℤ) = costClassCard k := by exact_mod_cast hd1
    have hd2Z : 2 * (costClassCard (k + 1) / 2 : ℤ) = costClassCard (k + 1) := by
      exact_mod_cast hd2
    have hp1 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ]
      ring
    have hp2 : (2 : ℤ) ^ (k + 1 + 1) = 4 * 2 ^ k := by
      rw [pow_succ, pow_succ]
      ring
    have hs : (-1 : ℤ) ^ (k + 1) = -(-1 : ℤ) ^ k := by
      rw [pow_succ]
      ring
    rw [hp1] at h1
    rw [hp2, hs] at h2
    have hnatZ : (cumCostClassCard (k + 1) : ℤ) + (costClassCard (k + 1) / 2 : ℤ) =
        2 ^ (k + 1) - 2 := by
      linarith
    have hpow2 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
    zify [hpow2]
    exact hnatZ

/-- Exact gap identity $2 \bigl((2^k - 2) - T_{<k}\bigr) = S_k$ for all $k \ge 2$. -/
theorem exact_gap_identity {k : ℕ} (hk : 2 ≤ k) :
    2 * ((2 ^ k - 2) - cumCostClassCard k) = costClassCard k := by
  have h := cumCostClassCard_add_half_eq hk
  have hd := two_mul_costClassCard_div_two hk
  omega

/-- Exact formula $T_{<k} = 2^k - 2 - S_k / 2$ for all $k \ge 2$. -/
theorem cumCostClassCard_eq {k : ℕ} (hk : 2 ≤ k) :
    cumCostClassCard k = 2 ^ k - 2 - costClassCard k / 2 := by
  have h := cumCostClassCard_add_half_eq hk
  omega

/-- Real-valued exact gap identity $(2^k - 2) - T_{<k} = S_k / 2$ for all $k \ge 2$. -/
theorem exact_gap_identity_real {k : ℕ} (hk : 2 ≤ k) :
    (2 ^ k - 2 : ℝ) - cumCostClassCard k = (costClassCard k : ℝ) / 2 := by
  have h := cumCostClassCard_add_half_eq hk
  have hd := two_mul_costClassCard_div_two hk
  have hpow : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  have hN : 2 * cumCostClassCard k + costClassCard k + 4 = 2 * 2 ^ k := by omega
  have hR : 2 * (cumCostClassCard k : ℝ) + (costClassCard k : ℝ) = 2 * ((2 : ℝ) ^ k - 2) := by
    have htmp : 2 * (cumCostClassCard k : ℝ) + (costClassCard k : ℝ) + 4 = 2 * (2 : ℝ) ^ k := by
      exact_mod_cast hN
    linarith
  linarith

/-! ### Length Dichotomy -/

/-- Position index (0-based) of `u` within its information-cost class
`costClassWords (infoCostNat u.1)` under the order $\prec_{\mathcal X}$. -/
noncomputable def inClassRank (u : AdmissibleWord) : ℕ :=
  ((costClassWords (infoCostNat u.1)).filter (fun v ↦ v < u)).card

/-- Definitional unfolding of `inClassRank`. -/
lemma inClassRank_def (u : AdmissibleWord) :
    inClassRank u = ((costClassWords (infoCostNat u.1)).filter (fun v ↦ v < u)).card := rfl

private lemma pairwiseDisjoint_costClassWords (s : Set ℕ) :
    s.PairwiseDisjoint costClassWords := by
  intro j₁ _ j₂ _ hne
  refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
  rw [mem_costClassWords] at hu₁ hu₂
  exact hne (hu₁.symm.trans hu₂)

/-- Decomposition of the global rank `admissibleRankEquiv u` into the cumulative prior cost-class
count `cumCostClassCard (infoCostNat u.1)` plus the in-class rank `inClassRank u`. -/
theorem admissibleRankEquiv_eq_cum_add_inClassRank (u : AdmissibleWord) :
    admissibleRankEquiv u = cumCostClassCard (infoCostNat u.1) + inClassRank u := by
  set k := infoCostNat u.1
  let prior := (Finset.Ico 2 k).biUnion costClassWords
  let same := (costClassWords k).filter (fun v ↦ v < u)
  have hdisj : Disjoint prior same := by
    rw [Finset.disjoint_left]
    intro v hvp hvs
    rw [Finset.mem_biUnion] at hvp
    rcases hvp with ⟨j, hj, hvj⟩
    rw [Finset.mem_Ico] at hj
    rw [mem_costClassWords] at hvj
    rw [Finset.mem_filter, mem_costClassWords] at hvs
    omega
  have hunion : admissibleFinIio u = prior ∪ same := by
    ext v
    rw [mem_admissibleFinIio, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      mem_costClassWords]
    constructor
    · intro hlt
      rcases (admissibleWord_lt_iff v u).mp hlt with hcost | ⟨hcost, _⟩
      · left
        refine ⟨infoCostNat v.1, Finset.mem_Ico.mpr ⟨two_le_infoCostNat v, hcost⟩,
          (mem_costClassWords _ v).mpr rfl⟩
      · right
        exact ⟨hcost, hlt⟩
    · rintro (⟨j, hj, hvj⟩ | ⟨_, hlt⟩)
      · rw [Finset.mem_Ico] at hj
        rw [mem_costClassWords] at hvj
        exact admissibleWord_lt_of_infoCostNat_lt (by omega)
      · exact hlt
  have hprior : prior.card = cumCostClassCard k := by
    rw [Finset.card_biUnion (pairwiseDisjoint_costClassWords _), cumCostClassCard_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [costClassCard_def]
  rw [admissibleRankEquiv_apply, hunion, Finset.card_union_of_disjoint hdisj, hprior,
    inClassRank_def]

/-- Strict upper bound `inClassRank u < costClassCard (infoCostNat u.1)`. -/
theorem inClassRank_lt_costClassCard (u : AdmissibleWord) :
    inClassRank u < costClassCard (infoCostNat u.1) := by
  rw [inClassRank_def, costClassCard_def]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
  have hu : u ∈ costClassWords (infoCostNat u.1) := (mem_costClassWords _ u).mpr rfl
  rw [← heq, Finset.mem_filter] at hu
  exact lt_irrefl u hu.2

/-- `inClassRank` maps `costClassWords k` bijectively onto `{0, ..., costClassCard k - 1}`. -/
theorem inClassRank_bijOn_range (k : ℕ) :
    Set.BijOn inClassRank (costClassWords k : Set AdmissibleWord)
      (Finset.range (costClassCard k) : Set ℕ) := by
  have hmaps : Set.MapsTo inClassRank (costClassWords k : Set AdmissibleWord)
      (Finset.range (costClassCard k) : Set ℕ) := by
    intro u hu
    rw [Finset.mem_coe, mem_costClassWords] at hu
    rw [Finset.mem_coe, Finset.mem_range, ← hu]
    exact inClassRank_lt_costClassCard u
  have hinj : Set.InjOn inClassRank (costClassWords k : Set AdmissibleWord) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, mem_costClassWords] at hu₁ hu₂
    apply admissibleRankEquiv.injective
    rw [admissibleRankEquiv_eq_cum_add_inClassRank, admissibleRankEquiv_eq_cum_add_inClassRank,
      hu₁, hu₂, heq]
  refine ⟨hmaps, hinj, ?_⟩
  have himg_sub : (costClassWords k).image inClassRank ⊆ Finset.range (costClassCard k) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    exact hmaps hu
  have himg_card : ((costClassWords k).image inClassRank).card =
      (Finset.range (costClassCard k)).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, costClassCard_def]
  have himg_eq : (costClassWords k).image inClassRank = Finset.range (costClassCard k) :=
    Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
  intro y hy
  rw [Finset.mem_coe, ← himg_eq, Finset.mem_image] at hy
  rcases hy with ⟨u, hu, rfl⟩
  exact ⟨u, hu, rfl⟩

private lemma shortlexCode_length_of_lt_half {u : AdmissibleWord}
    (hlt : inClassRank u < costClassCard (infoCostNat u.1) / 2) :
    (shortlexCode u).bits.length = infoCostNat u.1 - 1 := by
  have hk : 2 ≤ infoCostNat u.1 := two_le_infoCostNat u
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [shortlexCode_length_iff u (infoCostNat u.1 - 1) (by omega),
    admissibleRankEquiv_eq_cum_add_inClassRank, cumCostClassCard_eq hk]
  have hle : costClassCard (2 + m) ≤ 2 ^ (2 + m) := hm ▸ costClassCard_le_two_pow hk
  have hd : 2 * (costClassCard (2 + m) / 2) = costClassCard (2 + m) :=
    hm ▸ two_mul_costClassCard_div_two hk
  have hlt' : inClassRank u < costClassCard (2 + m) / 2 := hm ▸ hlt
  rw [hm, show 2 + m - 1 = 1 + m by omega, show 1 + m + 1 = 2 + m by omega]
  have hpow : 2 ^ (2 + m) = 2 * 2 ^ (1 + m) := by
    rw [show 2 + m = (1 + m) + 1 by omega, pow_succ]
    ring
  have hpow2 : 2 ≤ 2 ^ (1 + m) := Nat.le_self_pow (by omega) 2
  omega

private lemma shortlexCode_length_of_half_le {u : AdmissibleWord}
    (hle : costClassCard (infoCostNat u.1) / 2 ≤ inClassRank u) :
    (shortlexCode u).bits.length = infoCostNat u.1 := by
  set k := infoCostNat u.1
  have hk : 2 ≤ k := two_le_infoCostNat u
  rw [shortlexCode_length_iff u k (by omega), admissibleRankEquiv_eq_cum_add_inClassRank,
    cumCostClassCard_eq hk]
  have hlt : inClassRank u < costClassCard k := inClassRank_lt_costClassCard u
  have hle2 : costClassCard k ≤ 2 ^ k := costClassCard_le_two_pow hk
  have hd : 2 * (costClassCard k / 2) = costClassCard k := two_mul_costClassCard_div_two hk
  have hpow2 : 4 ≤ 2 ^ k := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  rw [pow_succ]
  omega

/-- An admissible word `u` receives codeword length `infoCostNat u.1 - 1` if and only if its
in-class rank is strictly less than `costClassCard (infoCostNat u.1) / 2`. -/
theorem shortlexCode_length_eq_sub_one_iff (u : AdmissibleWord) :
    (shortlexCode u).bits.length = infoCostNat u.1 - 1 ↔
      inClassRank u < costClassCard (infoCostNat u.1) / 2 := by
  have hk : 2 ≤ infoCostNat u.1 := two_le_infoCostNat u
  rcases lt_or_ge (inClassRank u) (costClassCard (infoCostNat u.1) / 2) with hlt | hle
  · simp [hlt, shortlexCode_length_of_lt_half hlt]
  · have hlen := shortlexCode_length_of_half_le hle
    have hnot : ¬ inClassRank u < costClassCard (infoCostNat u.1) / 2 := not_lt.mpr hle
    simp only [hnot, iff_false]
    omega

/-- An admissible word `u` receives codeword length `infoCostNat u.1` if and only if its
in-class rank is at least `costClassCard (infoCostNat u.1) / 2`. -/
theorem shortlexCode_length_eq_iff (u : AdmissibleWord) :
    (shortlexCode u).bits.length = infoCostNat u.1 ↔
      costClassCard (infoCostNat u.1) / 2 ≤ inClassRank u := by
  have hk : 2 ≤ infoCostNat u.1 := two_le_infoCostNat u
  rcases lt_or_ge (inClassRank u) (costClassCard (infoCostNat u.1) / 2) with hlt | hle
  · have hlen := shortlexCode_length_of_lt_half hlt
    have hnot : ¬ costClassCard (infoCostNat u.1) / 2 ≤ inClassRank u := not_le.mpr hlt
    simp only [hnot, iff_false]
    omega
  · simp [hle, shortlexCode_length_of_half_le hle]

/-- Every admissible word $u \in \mathcal A$ has shortlex codeword length
$|C(u)| \in \{K(u) - 1, K(u)\}$. -/
theorem length_dichotomy (u : AdmissibleWord) :
    (shortlexCode u).bits.length = infoCostNat u.1 - 1 ∨
      (shortlexCode u).bits.length = infoCostNat u.1 := by
  rcases lt_or_ge (inClassRank u) (costClassCard (infoCostNat u.1) / 2) with hlt | hle
  · exact Or.inl (shortlexCode_length_of_lt_half hlt)
  · exact Or.inr (shortlexCode_length_of_half_le hle)

/-- Within each cost class $k \ge 2$, exactly $S_k / 2$ admissible words receive codeword length
$k - 1$ and exactly $S_k / 2$ receive codeword length $k$. -/
theorem length_dichotomy_counts {k : ℕ} (hk : 2 ≤ k) :
    ((costClassWords k).filter (fun u ↦ (shortlexCode u).bits.length = k - 1)).card =
        costClassCard k / 2 ∧
      ((costClassWords k).filter (fun u ↦ (shortlexCode u).bits.length = k)).card =
        costClassCard k / 2 := by
  have hbij := inClassRank_bijOn_range k
  have hhalf : ((costClassWords k).filter (fun u ↦ (shortlexCode u).bits.length = k - 1)).card =
      costClassCard k / 2 := by
    rw [← Finset.card_range (costClassCard k / 2)]
    refine Finset.card_bij (fun u _ ↦ inClassRank u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter, mem_costClassWords] at hu
      rw [Finset.mem_range, ← hu.1]
      exact (shortlexCode_length_eq_sub_one_iff u).mp (hu.1 ▸ hu.2)
    · intro u₁ hu₁ u₂ hu₂ heq
      exact hbij.injOn (Finset.filter_subset _ _ hu₁) (Finset.filter_subset _ _ hu₂) heq
    · intro y hy
      rw [Finset.mem_range] at hy
      have hy' : y ∈ (Finset.range (costClassCard k) : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_lt_of_le hy (Nat.div_le_self _ 2)))
      obtain ⟨u, hu, rfl⟩ := hbij.surjOn hy'
      rw [Finset.mem_coe, mem_costClassWords] at hu
      refine ⟨u, Finset.mem_filter.mpr ⟨(mem_costClassWords k u).mpr hu, ?_⟩, rfl⟩
      rw [← hu]
      exact (shortlexCode_length_eq_sub_one_iff u).mpr (hu ▸ hy)
  have hpart : ((costClassWords k).filter (fun u ↦ (shortlexCode u).bits.length = k - 1)).card +
      ((costClassWords k).filter (fun u ↦ ¬ (shortlexCode u).bits.length = k - 1)).card =
      (costClassWords k).card :=
    Finset.card_filter_add_card_filter_not _
  have hcomp : (costClassWords k).filter (fun u ↦ ¬ (shortlexCode u).bits.length = k - 1) =
      (costClassWords k).filter (fun u ↦ (shortlexCode u).bits.length = k) := by
    refine Finset.filter_congr fun u hu ↦ ?_
    rw [mem_costClassWords] at hu
    have hdich := length_dichotomy u
    rw [hu] at hdich
    omega
  rw [hhalf, hcomp, ← costClassCard_def] at hpart
  have hd := two_mul_costClassCard_div_two hk
  exact ⟨hhalf, by omega⟩

/-! ### Non-vacuity Sanity Checks on Concrete Words -/

/-- Sanity check: the first admissible word `[Symbol.A]` has global rank `0`. -/
theorem admissibleRankEquiv_singleton_A :
    admissibleRankEquiv ⟨[Symbol.A], isAdmissible_singleton .A⟩ = 0 := by
  rw [admissibleRankEquiv_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_admissibleFinIio, admissibleWord_lt_iff] at hv
  have hcost : infoCostNat [Symbol.A] = 2 := infoCostNat_singleton .A
  have hvcost := two_le_infoCostNat v
  have hvpos := isAdmissible_length_pos v.2
  rcases hv with hlt | ⟨heq, hshort⟩
  · dsimp only at hlt
    omega
  · dsimp only at heq hshort
    rw [hcost] at heq
    have hvlen : v.1.length ≤ 1 := by
      rw [infoCostNat_def] at heq
      omega
    rcases List.shortlex_def.mp hshort with hlen | ⟨hlen, hlex⟩
    · simp only [List.length_singleton] at hlen
      omega
    · simp only [List.length_singleton] at hlen
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
      rw [hx, List.lex_singleton_iff] at hlex
      cases x <;> contradiction

/-- Sanity check: the first binary word `[false]` has shortlex rank `0`. -/
theorem binRankEquiv_singleton_false :
    binRankEquiv ⟨[false], by simp⟩ = 0 := by
  rw [binRankEquiv_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  rw [mem_binFinIio, nonemptyBinaryWord_lt_iff] at hb
  rcases List.shortlex_def.mp hb with hlen | ⟨hlen, hlex⟩
  · have hpos := nonemptyBinaryWord_length_pos b
    simp only [List.length_singleton] at hlen
    omega
  · simp only [List.length_singleton] at hlen
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    rw [hx, List.lex_singleton_iff] at hlex
    cases x <;> contradiction

/-- Sanity check: `shortlexCode` maps `[Symbol.A]` to `[false]`. -/
theorem shortlexCode_singleton_A :
    shortlexCode ⟨[Symbol.A], isAdmissible_singleton .A⟩ = ⟨[false], by simp⟩ := by
  apply binRankEquiv.injective
  rw [binRankEquiv_shortlexCode, admissibleRankEquiv_singleton_A, binRankEquiv_singleton_false]

/-- Sanity check: the shortlex codeword of `[Symbol.A]` has length `1 = K([A]) - 1`. -/
theorem shortlexCode_length_singleton_A :
    (shortlexCode ⟨[Symbol.A], isAdmissible_singleton .A⟩).bits.length = 1 := by
  rw [shortlexCode_singleton_A]
  rfl

end Papers.arxiv_2605_03552
