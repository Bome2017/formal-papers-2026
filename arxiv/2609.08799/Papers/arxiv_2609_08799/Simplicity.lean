module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Palindrome
public import Papers.arxiv_2609_08799.Generation

/-!
# Simple Partitions, Canonical Block Representations, and Palindrome Self-Conjugacy

This file formalizes Section 2.10–2.13 of Dietz, Flowers, and Lockard (2026), *A study of m-ary
partitions whose conjugates are q-ary* (`arXiv:2609.08799`), covering simple conjugate `(m, q)`-ary
partitions, canonical alternating `(M, R)` block decompositions, the repaired simplicity
characterization with the `(1)_m` counterexample, conjugation block reversal, and the palindrome
criterion for self-conjugate CMPs.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.IsSimple`: simplicity (`μ ≠ raise _ ν` and
  `μ ≠ shift _ ν`).
- `Papers.arxiv_2609_08799.ConjAryPartition.blocksToOps`,
  `Papers.arxiv_2609_08799.ConjAryPartition.IsCanonicalBlocks`,
  `Papers.arxiv_2609_08799.ConjAryPartition.opsToBlocks`,
  `Papers.arxiv_2609_08799.ConjAryPartition.applyRM_blocks_unique`: canonical alternating block
  decompositions and round-trip bijections.
- `Papers.arxiv_2609_08799.ConjAryPartition.trivial_isSimple_counterexample`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isSimple_iff_trivial_or_pos`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isSimple_iff_of_ne_trivial`: repaired simplicity
  characterization together with the `(1)_m` counterexample.
- `Papers.arxiv_2609_08799.ConjAryPartition.conjugate_applyRM_blocks`: conjugation reverses and
  swaps block exponents.
- `Papers.arxiv_2609_08799.ConjAryPartition.flattenBlocks`,
  `Papers.arxiv_2609_08799.ConjAryPartition.eq_conjugate_iff_palindrome`: self-conjugacy of
  `(m, m)`-ary partitions if and only if the flattened block exponent sequence is a palindrome.

## Source correspondence

- Definition 2.10: `IsSimple`.
- Corollary 2.11: `blocksToOps_opsToBlocks`, `isCanonicalBlocks_opsToBlocks`,
  `applyRM_blocks_unique`, `isSimple_iff_trivial_or_pos`, `isSimple_iff_of_ne_trivial`,
  `trivial_isSimple_counterexample`.
- Corollary 2.12: `conjugate_applyRM_blocks`.
- Corollary 2.13: `eq_conjugate_iff_palindrome`.

## Formalization Notes

- Corollary 2.11: the paper asserts that `λ` is simple iff `s_k, t_1 > 0`.
  However, the trivial partition `(1)_m` is simple (both `R` and `S` strictly increase partition
  size when `m, q ≥ 2`), while its unique block form is `[(0, 0)]`. See
  `trivial_isSimple_counterexample` and `isSimple_iff_trivial_or_pos`.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section SimplicityAndBlocks

/-- A conjugate `(m, q)`-ary partition is **simple** if it is neither a raise nor a shift of
another conjugate `(m, q)`-ary partition. -/
def IsSimple {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) : Prop :=
  (∀ ν : ConjAryPartition m q, μ ≠ raise hm hq ν) ∧
    (∀ ν : ConjAryPartition m q, μ ≠ shift hm ν)

/-- Expand a list of exponent pairs `[(s_k, t_k), ..., (s_1, t_1)]` to the operator list
`M^{s_k} R^{t_k} ... M^{s_1} R^{t_1}`. -/
def blocksToOps : List (ℕ × ℕ) → List RMOp
  | [] => []
  | (s, t) :: rest => List.replicate s .M ++ List.replicate t .R ++ blocksToOps rest

@[simp]
theorem blocksToOps_nil : blocksToOps [] = [] := by rw [blocksToOps]

@[simp]
theorem blocksToOps_cons (s t : ℕ) (rest : List (ℕ × ℕ)) :
    blocksToOps ((s, t) :: rest) =
      List.replicate s .M ++ List.replicate t .R ++ blocksToOps rest := by rw [blocksToOps]

/-- Composition of `blocksToOps` over concatenated block lists. -/
theorem blocksToOps_append (bs₁ bs₂ : List (ℕ × ℕ)) :
    blocksToOps (bs₁ ++ bs₂) = blocksToOps bs₁ ++ blocksToOps bs₂ := by
  induction bs₁ with
  | nil => simp
  | cons p bs₁ ih => rcases p with ⟨s, t⟩; simp [ih, List.append_assoc]

/-- Reversing and swapping exponent pairs corresponds to reversing and swapping `RMOp`s. -/
theorem blocksToOps_reverse_swap (bs : List (ℕ × ℕ)) :
    blocksToOps (bs.reverse.map Prod.swap) = (blocksToOps bs).reverse.map RMOp.swap := by
  induction bs with
  | nil => simp
  | cons p bs ih =>
    rcases p with ⟨s, t⟩
    simp only [List.reverse_cons, List.map_append, List.map_singleton, blocksToOps_append,
      Prod.swap_prod_mk, blocksToOps_cons, blocksToOps_nil, List.append_nil, ih,
      List.reverse_append, List.reverse_replicate, List.map_replicate, RMOp.swap_M, RMOp.swap_R,
      List.append_assoc]

/-- Canonical block condition (`s_k, t_1 ≥ 0` and all intermediate exponents `> 0`):
a nonempty list of `(s_i, t_i)` blocks where every adjacent pair `(s₂, t₂), (s₁, t₁)` satisfies
`0 < t₂` and `0 < s₁`. -/
def IsCanonicalBlocks : List (ℕ × ℕ) → Prop
  | [] => False
  | [_] => True
  | (_, t) :: (s', t') :: rest => 0 < t ∧ 0 < s' ∧ IsCanonicalBlocks ((s', t') :: rest)

@[simp]
theorem isCanonicalBlocks_singleton (p : ℕ × ℕ) : IsCanonicalBlocks [p] := by
  rw [IsCanonicalBlocks]; trivial

/-- Index-level characterization of `IsCanonicalBlocks`. -/
theorem isCanonicalBlocks_iff_forall (bs : List (ℕ × ℕ)) :
    IsCanonicalBlocks bs ↔
      bs ≠ [] ∧ ∀ i, (hi : i + 1 < bs.length) → 0 < bs[i].2 ∧ 0 < bs[i + 1].1 := by
  induction bs with
  | nil => simp [IsCanonicalBlocks]
  | cons p rest ih =>
    cases rest with
    | nil => simp [isCanonicalBlocks_singleton]
    | cons q rest' =>
      rcases p with ⟨s, t⟩; rcases q with ⟨s', t'⟩
      rw [IsCanonicalBlocks, ih]
      constructor
      · rintro ⟨ht, hs', _, hall⟩
        refine ⟨List.cons_ne_nil _ _, fun i hi ↦ ?_⟩
        cases i with
        | zero => exact ⟨ht, hs'⟩
        | succ i => exact hall i (by simpa using hi)
      · rintro ⟨_, hall⟩
        refine ⟨(hall 0 (by simp)).1, (hall 0 (by simp)).2, List.cons_ne_nil _ _,
          fun i hi ↦ hall (i + 1) (by simpa using hi)⟩

/-- Reversing and swapping preserves `IsCanonicalBlocks`. -/
theorem isCanonicalBlocks_reverse_swap {bs : List (ℕ × ℕ)} (h : IsCanonicalBlocks bs) :
    IsCanonicalBlocks (bs.reverse.map Prod.swap) := by
  rw [isCanonicalBlocks_iff_forall] at h ⊢
  refine ⟨by simp [h.1], fun i hi ↦ ?_⟩
  have hi' : i + 1 < bs.length := by simpa using hi
  let j := bs.length - 2 - i
  have hpair := h.2 j (by omega)
  have hrev1 : bs.length - 1 - i = j + 1 := by omega
  have hrev2 : bs.length - 1 - (i + 1) = j := by omega
  simp only [List.getElem_map, List.getElem_reverse, Prod.snd_swap, Prod.fst_swap, hrev1, hrev2]
  exact ⟨hpair.2, hpair.1⟩

private def splitLeadingM : List RMOp → ℕ × List RMOp
  | .M :: rest => ((splitLeadingM rest).1 + 1, (splitLeadingM rest).2)
  | rest => (0, rest)

private def splitLeadingR : List RMOp → ℕ × List RMOp
  | .R :: rest => ((splitLeadingR rest).1 + 1, (splitLeadingR rest).2)
  | rest => (0, rest)

private lemma splitLeadingM_spec (ops : List RMOp) :
    ops = List.replicate (splitLeadingM ops).1 .M ++ (splitLeadingM ops).2 ∧
      (splitLeadingM ops).2.length ≤ ops.length ∧
      ((splitLeadingM ops).2 = [] ∨ ∃ r, (splitLeadingM ops).2 = .R :: r) := by
  induction ops with
  | nil => simp [splitLeadingM]
  | cons op rest ih =>
    cases op with
    | M =>
      rw [splitLeadingM]
      refine ⟨?_, ?_, ih.2.2⟩
      · simpa [List.replicate_succ] using congrArg (RMOp.M :: ·) ih.1
      · simp; omega
    | R => simp [splitLeadingM]

private lemma splitLeadingR_spec (ops : List RMOp) :
    ops = List.replicate (splitLeadingR ops).1 .R ++ (splitLeadingR ops).2 ∧
      (splitLeadingR ops).2.length ≤ ops.length ∧
      ((splitLeadingR ops).2 = [] ∨ ∃ r, (splitLeadingR ops).2 = .M :: r) := by
  induction ops with
  | nil => simp [splitLeadingR]
  | cons op rest ih =>
    cases op with
    | R =>
      rw [splitLeadingR]
      refine ⟨?_, ?_, ih.2.2⟩
      · simpa [List.replicate_succ] using congrArg (RMOp.R :: ·) ih.1
      · simp; omega
    | M => simp [splitLeadingR]

private lemma splitLeadingM_replicate_M (s : ℕ) {rest : List RMOp}
    (hrest : rest = [] ∨ ∃ r, rest = .R :: r) :
    splitLeadingM (List.replicate s .M ++ rest) = (s, rest) := by
  induction s with
  | zero => rcases hrest with rfl | ⟨r, rfl⟩ <;> simp [splitLeadingM]
  | succ s ih => simp [List.replicate_succ, splitLeadingM, ih]

private lemma splitLeadingR_replicate_R (t : ℕ) {rest : List RMOp}
    (hrest : rest = [] ∨ ∃ r, rest = .M :: r) :
    splitLeadingR (List.replicate t .R ++ rest) = (t, rest) := by
  induction t with
  | zero => rcases hrest with rfl | ⟨r, rfl⟩ <;> simp [splitLeadingR]
  | succ t ih => simp [List.replicate_succ, splitLeadingR, ih]

private lemma splitBlock_lt (op : RMOp) (rest : List RMOp) :
    (splitLeadingR (splitLeadingM (op :: rest)).2).2.length < (op :: rest).length := by
  have hM := splitLeadingM_spec (op :: rest)
  have hR := splitLeadingR_spec (splitLeadingM (op :: rest)).2
  have hlenM : (splitLeadingM (op :: rest)).1 + (splitLeadingM (op :: rest)).2.length =
      (op :: rest).length := by
    have := congrArg List.length hM.1
    simpa [List.length_append, List.length_replicate] using this.symm
  have hlenR : (splitLeadingR (splitLeadingM (op :: rest)).2).1 +
      (splitLeadingR (splitLeadingM (op :: rest)).2).2.length =
      (splitLeadingM (op :: rest)).2.length := by
    have := congrArg List.length hR.1
    simpa [List.length_append, List.length_replicate] using this.symm
  cases op with
  | M =>
    have hm1 : 1 ≤ (splitLeadingM (.M :: rest)).1 := by rw [splitLeadingM]; omega
    omega
  | R =>
    have hm0 : (splitLeadingM (.R :: rest)).2 = .R :: rest := by simp [splitLeadingM]
    have hr1 : 1 ≤ (splitLeadingR (splitLeadingM (.R :: rest)).2).1 := by
      rw [hm0, splitLeadingR]; omega
    omega

private def opsToBlocksAux : List RMOp → List (ℕ × ℕ)
  | [] => []
  | op :: rest =>
    have _ := splitBlock_lt op rest
    ((splitLeadingM (op :: rest)).1, (splitLeadingR (splitLeadingM (op :: rest)).2).1) ::
      opsToBlocksAux (splitLeadingR (splitLeadingM (op :: rest)).2).2
termination_by ops => ops.length

/-- Convert any `List RMOp` into its canonical alternating block exponent list
`[(s_k, t_k), ..., (s_1, t_1)]` (with `[] ↦ [(0, 0)]`). -/
def opsToBlocks : List RMOp → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | op :: rest => opsToBlocksAux (op :: rest)

private lemma blocksToOps_opsToBlocksAux :
    ∀ n (ops : List RMOp), ops.length ≤ n → blocksToOps (opsToBlocksAux ops) = ops := by
  intro n
  induction n with
  | zero =>
    intro ops hlen
    cases ops with
    | nil => simp [opsToBlocksAux]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ops hlen
    cases ops with
    | nil => simp [opsToBlocksAux]
    | cons op rest =>
      rw [opsToBlocksAux]
      have hlt := splitBlock_lt op rest
      have hM := splitLeadingM_spec (op :: rest)
      have hR := splitLeadingR_spec (splitLeadingM (op :: rest)).2
      rw [blocksToOps_cons, ih _ (by omega), List.append_assoc, ← hR.1, ← hM.1]

/-- Round-trip: `blocksToOps (opsToBlocks ops) = ops` for every `ops : List RMOp`. -/
@[simp]
theorem blocksToOps_opsToBlocks (ops : List RMOp) :
    blocksToOps (opsToBlocks ops) = ops := by
  cases ops with
  | nil => simp [opsToBlocks]
  | cons op rest =>
    rw [opsToBlocks]
    exact blocksToOps_opsToBlocksAux (op :: rest).length (op :: rest) le_rfl

private lemma opsToBlocksAux_spec :
    ∀ n (ops : List RMOp), ops.length ≤ n → ops ≠ [] →
      IsCanonicalBlocks (opsToBlocksAux ops) ∧
        (∀ tail, ops = .M :: tail → ∃ s t rest, opsToBlocksAux ops = (s, t) :: rest ∧ 0 < s) := by
  intro n
  induction n with
  | zero =>
    intro ops hlen hne
    cases ops with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ops hlen hne
    cases ops with
    | nil => exact absurd rfl hne
    | cons op rest =>
      rw [opsToBlocksAux]
      have hlt := splitBlock_lt op rest
      have hM := splitLeadingM_spec (op :: rest)
      have hR := splitLeadingR_spec (splitLeadingM (op :: rest)).2
      have hheadM : ∀ tail, op :: rest = .M :: tail →
          ∃ s t bs, ((splitLeadingM (op :: rest)).1,
            (splitLeadingR (splitLeadingM (op :: rest)).2).1) ::
            opsToBlocksAux (splitLeadingR (splitLeadingM (op :: rest)).2).2 =
            (s, t) :: bs ∧ 0 < s := by
        intro tail htail
        refine ⟨_, _, _, rfl, ?_⟩
        rw [htail, splitLeadingM]; omega
      cases hr2 : (splitLeadingR (splitLeadingM (op :: rest)).2).2 with
      | nil =>
        refine ⟨by simp [opsToBlocksAux], fun tail htail ↦ by simpa [hr2] using hheadM tail htail⟩
      | cons op2 rest2 =>
        have hne2 : (splitLeadingR (splitLeadingM (op :: rest)).2).2 ≠ [] := by
          rw [hr2]; exact List.cons_ne_nil _ _
        have hr1_ne : (splitLeadingM (op :: rest)).2 ≠ [] := fun hnil ↦
          hne2 (by simp [hnil, splitLeadingR])
        have ht_pos : 0 < (splitLeadingR (splitLeadingM (op :: rest)).2).1 := by
          rcases hM.2.2 with hnil | ⟨r, hr⟩
          · exact absurd hnil hr1_ne
          · rw [hr, splitLeadingR]; omega
        have hop2 : op2 = .M := by
          rcases hR.2.2 with hnil | ⟨r, hr⟩
          · exact absurd hnil hne2
          · rw [hr2] at hr; exact (List.cons.inj hr).1
        obtain ⟨hcan2, hhead2⟩ := ih (op2 :: rest2) (by rw [← hr2]; omega) (List.cons_ne_nil _ _)
        obtain ⟨s', t', rest', heq2, hs'⟩ := hhead2 rest2 (by rw [hop2])
        rw [← hr2]
        refine ⟨?_, hheadM⟩
        rw [hr2, heq2, IsCanonicalBlocks]
        exact ⟨ht_pos, hs', heq2 ▸ hcan2⟩

/-- `opsToBlocks ops` always satisfies `IsCanonicalBlocks`. -/
theorem isCanonicalBlocks_opsToBlocks (ops : List RMOp) :
    IsCanonicalBlocks (opsToBlocks ops) := by
  cases ops with
  | nil => simp [opsToBlocks]
  | cons op rest =>
    rw [opsToBlocks]
    exact (opsToBlocksAux_spec (op :: rest).length (op :: rest) le_rfl (List.cons_ne_nil _ _)).1

private lemma blocksToOps_ne_nil_of_canonical_cons (s t s' t' : ℕ) (rest : List (ℕ × ℕ))
    (h : IsCanonicalBlocks ((s, t) :: (s', t') :: rest)) :
    ∃ tail, blocksToOps ((s', t') :: rest) = .M :: tail := by
  rw [IsCanonicalBlocks] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.2.1.ne'
  simp [List.replicate_succ]

/-- Round-trip: if `IsCanonicalBlocks bs`, then `opsToBlocks (blocksToOps bs) = bs`. -/
theorem opsToBlocks_blocksToOps {bs : List (ℕ × ℕ)} (h : IsCanonicalBlocks bs) :
    opsToBlocks (blocksToOps bs) = bs := by
  induction bs with
  | nil => exact absurd h (by simp [IsCanonicalBlocks])
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    cases rest with
    | nil =>
      by_cases hs : s = 0
      · by_cases ht : t = 0
        · subst hs; subst ht; simp [opsToBlocks]
        · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
          rw [blocksToOps_cons, blocksToOps_nil, List.append_nil, hs, List.replicate_zero,
            List.nil_append, List.replicate_succ, opsToBlocks, opsToBlocksAux]
          have hpM : splitLeadingM (.R :: List.replicate t' RMOp.R) =
              (0, .R :: List.replicate t' RMOp.R) := by simp [splitLeadingM]
          have hpR : splitLeadingR (.R :: List.replicate t' RMOp.R) = (t' + 1, []) := by
            simpa [List.replicate_succ] using
              splitLeadingR_replicate_R (t' + 1) (rest := []) (Or.inl rfl)
          simp [hpM, hpR, opsToBlocksAux]
      · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
        rw [blocksToOps_cons, blocksToOps_nil, List.append_nil, List.replicate_succ,
          List.cons_append, opsToBlocks, opsToBlocksAux]
        have hrest : List.replicate t RMOp.R = [] ∨ ∃ r, List.replicate t RMOp.R = .R :: r := by
          cases t with
          | zero => exact Or.inl rfl
          | succ t => exact Or.inr ⟨List.replicate t RMOp.R, List.replicate_succ⟩
        have hpM : splitLeadingM (.M :: (List.replicate s' .M ++ List.replicate t .R)) =
            (s' + 1, List.replicate t .R) := by
          simpa [List.replicate_succ, List.cons_append] using
            splitLeadingM_replicate_M (s' + 1) hrest
        have hpR : splitLeadingR (List.replicate t RMOp.R) = (t, []) := by
          simpa using splitLeadingR_replicate_R t (rest := []) (Or.inl rfl)
        simp [hpM, hpR, opsToBlocksAux]
    | cons q rest' =>
      rcases q with ⟨s', t'⟩
      have hcan := h
      rw [IsCanonicalBlocks] at hcan
      rcases hcan with ⟨ht_pos, _, hrest⟩
      obtain ⟨tail, htail⟩ := blocksToOps_ne_nil_of_canonical_cons s t s' t' rest' h
      obtain ⟨t₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
      have hsplit_r1 : List.replicate (t₀ + 1) RMOp.R ++ blocksToOps ((s', t') :: rest') = [] ∨
          ∃ r, List.replicate (t₀ + 1) .R ++ blocksToOps ((s', t') :: rest') = .R :: r :=
        Or.inr ⟨List.replicate t₀ .R ++ blocksToOps ((s', t') :: rest'),
          by simp [List.replicate_succ]⟩
      have hsplit_r2 : blocksToOps ((s', t') :: rest') = [] ∨
          ∃ r, blocksToOps ((s', t') :: rest') = .M :: r := Or.inr ⟨tail, htail⟩
      have hpM : splitLeadingM (blocksToOps ((s, t₀ + 1) :: (s', t') :: rest')) =
          (s, List.replicate (t₀ + 1) .R ++ blocksToOps ((s', t') :: rest')) := by
        rw [blocksToOps_cons, List.append_assoc]
        exact splitLeadingM_replicate_M s hsplit_r1
      have hpR : splitLeadingR (List.replicate (t₀ + 1) .R ++ blocksToOps ((s', t') :: rest')) =
          (t₀ + 1, blocksToOps ((s', t') :: rest')) :=
        splitLeadingR_replicate_R (t₀ + 1) hsplit_r2
      have hne_full : blocksToOps ((s, t₀ + 1) :: (s', t') :: rest') ≠ [] := by
        rw [blocksToOps_cons, List.append_assoc, List.replicate_succ]
        intro hemp
        rw [List.append_eq_nil_iff] at hemp
        simp at hemp
      obtain ⟨op, rest_full, hfull⟩ := List.exists_cons_of_ne_nil hne_full
      rw [hfull, opsToBlocks, opsToBlocksAux, ← hfull, hpM, hpR]
      have ih' := ih hrest
      rw [htail, opsToBlocks] at ih'
      simpa [htail] using ih'

/-- Every conjugate `(m, q)`-ary partition has a unique canonical block representation
`M^{s_k} R^{t_k} ... M^{s_1} R^{t_1} (1)_m`. -/
theorem applyRM_blocks_unique {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    ∃! bs : List (ℕ × ℕ),
      IsCanonicalBlocks bs ∧ applyRM hm hq (blocksToOps bs) (trivial m q) = μ := by
  refine ⟨opsToBlocks (genSeq hm hq μ),
    ⟨isCanonicalBlocks_opsToBlocks _, by rw [blocksToOps_opsToBlocks, applyRM_genSeq]⟩, ?_⟩
  rintro bs ⟨hcan, hbs⟩
  have heq : blocksToOps bs = genSeq hm hq μ := (genSeq_eq_of_applyRM hm hq hbs).symm
  rw [← opsToBlocks_blocksToOps hcan, heq]

/-- `μ` is a raise of another partition if and only if its `genSeq` starts with `RMOp.R`. -/
theorem exists_raise_eq_iff_head? {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (μ : ConjAryPartition m q) :
    (∃ ν : ConjAryPartition m q, μ = raise hm hq ν) ↔ (genSeq hm hq μ).head? = some .R := by
  constructor
  · rintro ⟨ν, rfl⟩; simp
  · intro hhead
    cases hseq : genSeq hm hq μ with
    | nil => simp [hseq] at hhead
    | cons op tail =>
      rw [hseq] at hhead
      have hop : op = .R := by simpa using hhead
      subst hop
      refine ⟨applyRM hm hq tail (trivial m q), ?_⟩
      rw [← applyRM_cons_R, ← hseq, applyRM_genSeq]

/-- `μ` is a shift of another partition if and only if its `genSeq` ends with `RMOp.M`. -/
theorem exists_shift_eq_iff_getLast? {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (μ : ConjAryPartition m q) :
    (∃ ν : ConjAryPartition m q, μ = shift hm ν) ↔ (genSeq hm hq μ).getLast? = some .M := by
  constructor
  · rintro ⟨ν, rfl⟩; simp
  · intro hlast
    have hne : genSeq hm hq μ ≠ [] := fun hnil ↦ by simp [hnil] at hlast
    cases hget : (genSeq hm hq μ).getLast hne with
    | R =>
      have hlast' := List.getLast?_eq_some_getLast hne
      rw [hget, hlast] at hlast'; simp at hlast'
    | M =>
      refine ⟨applyRM hm hq (genSeq hm hq μ).dropLast (trivial m q), ?_⟩
      rw [shift_applyRM_trivial, ← hget, List.dropLast_append_getLast hne, applyRM_genSeq]

/-- Characterization of simplicity in terms of the first and last operators of `genSeq`. -/
theorem isSimple_iff_genSeq {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    IsSimple hm hq μ ↔
      (genSeq hm hq μ).head? ≠ some .R ∧ (genSeq hm hq μ).getLast? ≠ some .M := by
  rw [IsSimple, ← not_exists, ← not_exists]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 ((exists_raise_eq_iff_head? hm hq μ).mpr h),
      fun h ↦ h2 ((exists_shift_eq_iff_getLast? hm hq μ).mpr h)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 ((exists_raise_eq_iff_head? hm hq μ).mp h),
      fun h ↦ h2 ((exists_shift_eq_iff_getLast? hm hq μ).mp h)⟩⟩

/-- Counterexample showing that for all `m, q ≥ 2`, the trivial partition `(1)_m` is simple by
definition while its unique canonical block decomposition is `[(0, 0)]`, violating
`0 < s_k ∧ 0 < t_1`. -/
theorem trivial_isSimple_counterexample {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) :
    IsSimple hm hq (trivial m q) ∧
      opsToBlocks (genSeq hm hq (trivial m q)) = [(0, 0)] := by
  refine ⟨?_, by simp [opsToBlocks]⟩
  rw [isSimple_iff_genSeq]
  simp

private lemma head?_blocksToOps_canonical {bs : List (ℕ × ℕ)} (hcan : IsCanonicalBlocks bs)
    (hne_ops : blocksToOps bs ≠ []) :
    (blocksToOps bs).head? ≠ some .R ↔ ∃ p rest, bs = p :: rest ∧ 0 < p.1 := by
  cases bs with
  | nil => exact absurd hcan (by simp [IsCanonicalBlocks])
  | cons p rest =>
    rcases p with ⟨s, t⟩
    cases rest with
    | nil =>
      by_cases hs : s = 0
      · subst hs
        have ht : 0 < t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          subst ht0; simp at hne_ops
        obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
        simp [List.replicate_succ]
      · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
        simp [List.replicate_succ]
    | cons q rest' =>
      rw [IsCanonicalBlocks] at hcan
      by_cases hs : s = 0
      · subst hs
        obtain ⟨t₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hcan.1.ne'
        simp [List.replicate_succ]
      · obtain ⟨s₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
        simp [List.replicate_succ]

private lemma getLast?_blocksToOps_canonical {bs : List (ℕ × ℕ)} (hcan : IsCanonicalBlocks bs)
    (hne_ops : blocksToOps bs ≠ []) :
    (blocksToOps bs).getLast? ≠ some .M ↔ ∃ p, bs.getLast? = some p ∧ 0 < p.2 := by
  induction bs with
  | nil => exact absurd hcan (by simp [IsCanonicalBlocks])
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    cases rest with
    | nil =>
      by_cases ht : t = 0
      · subst ht
        have hs : 0 < s := by
          by_contra h0
          have hs0 : s = 0 := by omega
          subst hs0; simp at hne_ops
        obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
        simp [List.getLast?_replicate]
      · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
        simp [List.getLast?_replicate]
    | cons q rest' =>
      have hcan' := hcan
      rw [IsCanonicalBlocks] at hcan'
      obtain ⟨tail, htail⟩ := blocksToOps_ne_nil_of_canonical_cons s t q.1 q.2 rest' hcan
      have hne_rest : blocksToOps (q :: rest') ≠ [] := by rw [htail]; exact List.cons_ne_nil _ _
      rw [blocksToOps_cons, List.getLast?_append_of_ne_nil _ hne_rest, List.getLast?_cons_cons]
      exact ih hcan'.2.2 hne_rest

/-- A conjugate `(m, q)`-ary partition `μ` with canonical block sequence `bs` is simple if and only
if either `μ = (1)_m` or both outer exponents `s_k` and `t_1` are strictly positive. -/
theorem isSimple_iff_trivial_or_pos {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (μ : ConjAryPartition m q) {bs : List (ℕ × ℕ)} (hcan : IsCanonicalBlocks bs)
    (hbs : applyRM hm hq (blocksToOps bs) (trivial m q) = μ) :
    IsSimple hm hq μ ↔
      μ = trivial m q ∨
        (match bs.head?, bs.getLast? with
          | some p, some q' => 0 < p.1 ∧ 0 < q'.2
          | _, _ => False) := by
  have hseq : genSeq hm hq μ = blocksToOps bs := genSeq_eq_of_applyRM hm hq hbs
  rw [isSimple_iff_genSeq, hseq]
  by_cases hnil : blocksToOps bs = []
  · have hμ : μ = trivial m q := by rw [← hbs, hnil, applyRM_nil]
    simp [hnil, hμ]
  · have hne_triv : μ ≠ trivial m q := fun htriv ↦ by
      rw [htriv, genSeq_trivial] at hseq; exact hnil hseq.symm
    have hhead := head?_blocksToOps_canonical hcan hnil
    have hlast := getLast?_blocksToOps_canonical hcan hnil
    simp only [hne_triv, false_or]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, rest, hcons, hp1⟩ := hhead.mp h1
      obtain ⟨q', hq', hq2⟩ := hlast.mp h2
      rw [hq', hcons]
      exact ⟨hp1, hq2⟩
    · intro hmatch
      cases hhd : bs.head? with
      | none => simp [hhd] at hmatch
      | some p =>
        cases htl : bs.getLast? with
        | none => simp [hhd, htl] at hmatch
        | some q' =>
          simp only [hhd, htl] at hmatch
          have hcons : ∃ rest, bs = p :: rest := by
            cases bs with
            | nil => simp at hhd
            | cons a rest => exact ⟨rest, by simp_all⟩
          obtain ⟨rest, hcons⟩ := hcons
          exact ⟨hhead.mpr ⟨p, rest, hcons, hmatch.1⟩, hlast.mpr ⟨q', htl, hmatch.2⟩⟩

/-- A non-trivial conjugate `(m, q)`-ary partition `μ ≠ (1)_m` with canonical block sequence `bs`
is simple if and only if both outer exponents `s_k` and `t_1` are strictly positive. -/
theorem isSimple_iff_of_ne_trivial {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {μ : ConjAryPartition m q} (hne : μ ≠ trivial m q) {bs : List (ℕ × ℕ)}
    (hcan : IsCanonicalBlocks bs) (hbs : applyRM hm hq (blocksToOps bs) (trivial m q) = μ) :
    IsSimple hm hq μ ↔
      (match bs.head?, bs.getLast? with
        | some p, some q' => 0 < p.1 ∧ 0 < q'.2
        | _, _ => False) := by
  simpa [hne] using isSimple_iff_trivial_or_pos hm hq μ hcan hbs

/-- Conjugating `M_{mq}^{s_k} R_{mq}^{t_k} ... M_{mq}^{s_1} R_{mq}^{t_1} (1)_m` yields
`M_{qm}^{t_1} R_{qm}^{s_1} ... M_{qm}^{t_k} R_{qm}^{s_k} (1)_q`. -/
theorem conjugate_applyRM_blocks {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (bs : List (ℕ × ℕ)) :
    (applyRM hm hq (blocksToOps bs) (trivial m q)).conjugate =
      applyRM hq hm (blocksToOps (bs.reverse.map Prod.swap)) (trivial q m) := by
  rw [conjugate_applyRM_trivial, blocksToOps_reverse_swap]

/-- Flatten block pairs `[(s_k, t_k), ..., (s_1, t_1)]` to `[s_k, t_k, ..., s_1, t_1]`. -/
def flattenBlocks (bs : List (ℕ × ℕ)) : List ℕ :=
  bs.flatMap fun p ↦ [p.1, p.2]

@[simp]
theorem flattenBlocks_nil : flattenBlocks [] = [] := by
  rw [flattenBlocks]; rfl

@[simp]
theorem flattenBlocks_cons (p : ℕ × ℕ) (bs : List (ℕ × ℕ)) :
    flattenBlocks (p :: bs) = [p.1, p.2] ++ flattenBlocks bs := by
  rw [flattenBlocks, List.flatMap_cons]; rfl

/-- `flattenBlocks` is injective. -/
theorem flattenBlocks_injective : Function.Injective flattenBlocks := by
  intro bs₁ bs₂ h
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons p bs₁ ih =>
    cases bs₂ with
    | nil => simp at h
    | cons q bs₂ =>
      rcases p with ⟨s₁, t₁⟩; rcases q with ⟨s₂, t₂⟩
      simp only [flattenBlocks_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      rw [show (s₁, t₁) = (s₂, t₂) from Prod.ext h.1 h.2.1, ih h.2.2]

/-- Flattening `bs.reverse.map Prod.swap` equals reversing `flattenBlocks bs`. -/
theorem flattenBlocks_reverse_swap (bs : List (ℕ × ℕ)) :
    flattenBlocks (bs.reverse.map Prod.swap) = (flattenBlocks bs).reverse := by
  induction bs with
  | nil => simp
  | cons p bs ih =>
    rcases p with ⟨s, t⟩
    simp only [List.reverse_cons, List.map_append, List.map_singleton, Prod.swap_prod_mk]
    rw [flattenBlocks, List.flatMap_append, ← flattenBlocks, ih]
    simp [flattenBlocks]

/-- A conjugate `(m, m)`-ary partition `μ` with canonical block representation `bs` is
self-conjugate (`μ = μ.conjugate`) if and only if its exponent list `[s_k, t_k, ..., s_1, t_1]` is
a palindrome. -/
theorem eq_conjugate_iff_palindrome {m : ℕ} (hm : 2 ≤ m) {bs : List (ℕ × ℕ)}
    (hcan : IsCanonicalBlocks bs) :
    let μ := applyRM hm hm (blocksToOps bs) (trivial m m)
    μ = μ.conjugate ↔ (flattenBlocks bs).Palindrome := by
  dsimp only
  rw [conjugate_applyRM_blocks, List.Palindrome.iff_reverse_eq, ← flattenBlocks_reverse_swap]
  constructor
  · intro h
    have hseq := applyRM_trivial_inj hm hm h
    have hbs1 : opsToBlocks (blocksToOps bs) = bs := opsToBlocks_blocksToOps hcan
    have hbs2 : opsToBlocks (blocksToOps (bs.reverse.map Prod.swap)) =
        bs.reverse.map Prod.swap :=
      opsToBlocks_blocksToOps (isCanonicalBlocks_reverse_swap hcan)
    have hbs_eq : bs = bs.reverse.map Prod.swap := by
      calc
        bs = opsToBlocks (blocksToOps bs) := hbs1.symm
        _ = opsToBlocks (blocksToOps (bs.reverse.map Prod.swap)) := congrArg opsToBlocks hseq
        _ = bs.reverse.map Prod.swap := hbs2
    exact congrArg flattenBlocks hbs_eq.symm
  · intro hpal
    have hbs_eq : bs.reverse.map Prod.swap = bs := flattenBlocks_injective hpal
    rw [hbs_eq]

end SimplicityAndBlocks

end Papers.arxiv_2609_08799.ConjAryPartition
