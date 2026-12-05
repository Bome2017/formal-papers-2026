module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debattam Das, Krishnendu Gongopadhyay,
   Khushi Mishra, "Combinatorial Structure of Inert and Ambiguous Classes in Modular Group",
   arXiv:2602.19176 (v1), https://arxiv.org/abs/2602.19176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Rotate
public import Papers.arxiv_2602_19176.ABWords

/-!
# Reduced Free-Product Words, Geodesic Length, and Cyclic Reduction in `PSL(2, ℤ)`

Canonical free-product word normal form `PSL(2, ℤ) ≃ Monoid.CoprodI.Word modFactor` for
`PSL(2, ℤ) ≃* (ℤ/2ℤ) * (ℤ/3ℤ)`, exact geodesic word length in `{A, B, B⁻¹}`, Lyndon–Schupp cyclic
reduction on reduced modular words, and the cyclic-rotation characterization of conjugacy in
`PSL(2, ℤ)` for `arXiv:2602.19176v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_19176.modFactor`, `Papers.arxiv_2602_19176.modCoprodIEquiv`,
  `Papers.arxiv_2602_19176.toModWord`, `Papers.arxiv_2602_19176.toModWord_one`: two-factor
  family `(ℤ/2ℤ, ℤ/3ℤ)` and canonical bijection between `PSL(2, ℤ)` and reduced words
  `Monoid.CoprodI.Word modFactor`.
* `Papers.arxiv_2602_19176.modWordLength_eq_toModWord_length`: exact equality between geodesic
  word length in `{A, B, B⁻¹}` and reduced syllable length.
* `Papers.arxiv_2602_19176.cycReduce`, `Papers.arxiv_2602_19176.cycReduce_empty`,
  `Papers.arxiv_2602_19176.cycReduce_spec`,
  `Papers.arxiv_2602_19176.isConj_iff_isRotated_cycReduce`: Lyndon–Schupp cyclic reduction on
  reduced words and cyclic-rotation criterion for conjugacy in `PSL(2, ℤ)`.

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`):
  - Free-product presentation `(ℤ/2ℤ) * (ℤ/3ℤ)`, reduced words, geodesic word length `‖γ‖`, and
    minimal conjugacy-class word length `‖[γ]‖` (Section 1.1, lines 156–165).
  - Cyclic reduction and conjugation via cyclic rotation of reduced words (Section 2,
    lines 312–332).
-/

public section

namespace Papers.arxiv_2602_19176

open scoped MatrixGroups Pointwise

/-! ### Free-product word equivalence `PSL(2, ℤ) ≃ Monoid.CoprodI.Word modFactor` -/

/-- Two-factor family sending `false` to `Multiplicative (ZMod 2)` and `true` to
`Multiplicative (ZMod 3)` for the free-product normal form of `PSL(2, ℤ)`. -/
@[expose]
def modFactor : Bool → Type
  | false => Multiplicative (ZMod 2)
  | true => Multiplicative (ZMod 3)

/-- Commutative group structure on each free-product factor `modFactor b`. -/
scoped instance instCommGroupModFactor : ∀ b : Bool, CommGroup (modFactor b)
  | false => inferInstanceAs (CommGroup (Multiplicative (ZMod 2)))
  | true => inferInstanceAs (CommGroup (Multiplicative (ZMod 3)))

/-- Decidable equality on each free-product factor `modFactor b`. -/
scoped instance instDecidableEqModFactor : ∀ b : Bool, DecidableEq (modFactor b)
  | false => inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))
  | true => inferInstanceAs (DecidableEq (Multiplicative (ZMod 3)))

/-- Multiplicative isomorphism between `PSL(2, ℤ)` and the indexed free product
`Monoid.CoprodI modFactor`. -/
noncomputable def modCoprodIEquiv : PSL(2, ℤ) ≃* Monoid.CoprodI modFactor :=
  modCoprodEquiv.symm.trans (Monoid.coprodIBoolEquiv modFactor).symm

/-- Canonical bijection between `PSL(2, ℤ)` and reduced words over `modFactor`. -/
noncomputable def toModWord : PSL(2, ℤ) ≃ Monoid.CoprodI.Word modFactor :=
  modCoprodIEquiv.toEquiv.trans Monoid.CoprodI.Word.equiv

/-- Evaluation formula expressing `toModWord γ` via `modCoprodIEquiv` and
`Monoid.CoprodI.Word.equiv`. -/
theorem toModWord_apply (γ : PSL(2, ℤ)) :
    toModWord γ = Monoid.CoprodI.Word.equiv (modCoprodIEquiv γ) := by
  rfl

/-- The identity `1 : PSL(2, ℤ)` maps to the empty reduced word. -/
@[simp, grind =]
theorem toModWord_one : toModWord 1 = .empty := by
  rw [toModWord_apply, map_one]
  rfl

/-- Every nontrivial element of `modFactor false` equals `Multiplicative.ofAdd (1 : ZMod 2)`. -/
theorem modFactor_false_eq_of_ne_one {x : modFactor false} (hx : x ≠ 1) :
    x = (Multiplicative.ofAdd (1 : ZMod 2) : modFactor false) := by
  have hx' : Multiplicative.ofAdd (Multiplicative.toAdd x) ≠
      (1 : Multiplicative (ZMod 2)) := hx
  change Multiplicative.ofAdd (Multiplicative.toAdd x) = Multiplicative.ofAdd (1 : ZMod 2)
  generalize Multiplicative.toAdd x = a at hx' ⊢
  fin_cases a
  · exact absurd rfl hx'
  · rfl

/-- Every nontrivial element of `modFactor true` is `Multiplicative.ofAdd 1` or
`Multiplicative.ofAdd 2` in `Multiplicative (ZMod 3)`. -/
theorem modFactor_true_eq_of_ne_one {y : modFactor true} (hy : y ≠ 1) :
    y = (Multiplicative.ofAdd (1 : ZMod 3) : modFactor true) ∨
      y = (Multiplicative.ofAdd (2 : ZMod 3) : modFactor true) := by
  have hy' : Multiplicative.ofAdd (Multiplicative.toAdd y) ≠
      (1 : Multiplicative (ZMod 3)) := hy
  change Multiplicative.ofAdd (Multiplicative.toAdd y) = Multiplicative.ofAdd (1 : ZMod 3) ∨
    Multiplicative.ofAdd (Multiplicative.toAdd y) = Multiplicative.ofAdd (2 : ZMod 3)
  generalize Multiplicative.toAdd y = a at hy' ⊢
  fin_cases a
  · exact absurd rfl hy'
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Image of the order-2 generator `modA` in `Monoid.CoprodI modFactor`. -/
theorem modCoprodIEquiv_modA :
    modCoprodIEquiv modA =
      Monoid.CoprodI.of (M := modFactor) (i := false)
        (Multiplicative.ofAdd (1 : ZMod 2) : modFactor false) := by
  change (Monoid.coprodIBoolEquiv modFactor).symm (modCoprodEquiv.symm modA) = _
  rw [modCoprodEquiv_symm_modA]
  exact Monoid.coprodIBoolEquiv_symm_apply_inl (M := modFactor)
    (Multiplicative.ofAdd (1 : ZMod 2) : modFactor false)

/-- Image of the order-3 generator `modB` in `Monoid.CoprodI modFactor`. -/
theorem modCoprodIEquiv_modB :
    modCoprodIEquiv modB =
      Monoid.CoprodI.of (M := modFactor) (i := true)
        (Multiplicative.ofAdd (1 : ZMod 3) : modFactor true) := by
  change (Monoid.coprodIBoolEquiv modFactor).symm (modCoprodEquiv.symm modB) = _
  rw [modCoprodEquiv_symm_modB]
  exact Monoid.coprodIBoolEquiv_symm_apply_inr (M := modFactor)
    (Multiplicative.ofAdd (1 : ZMod 3) : modFactor true)

/-- Image of `modB⁻¹` in `Monoid.CoprodI modFactor`. -/
theorem modCoprodIEquiv_modB_inv :
    modCoprodIEquiv modB⁻¹ =
      Monoid.CoprodI.of (M := modFactor) (i := true)
        (Multiplicative.ofAdd (2 : ZMod 3) : modFactor true) := by
  change (Monoid.coprodIBoolEquiv modFactor).symm (modCoprodEquiv.symm modB⁻¹) = _
  rw [modCoprodEquiv_symm_modB_inv]
  exact Monoid.coprodIBoolEquiv_symm_apply_inr (M := modFactor)
    (Multiplicative.ofAdd (2 : ZMod 3) : modFactor true)

private lemma symm_of_mem_modGenSet :
    ∀ {l : Σ b : Bool, modFactor b}, l.2 ≠ 1 →
      modCoprodIEquiv.symm (Monoid.CoprodI.of l.2) ∈ modGenSet
  | ⟨false, x⟩, hx => by
    dsimp only at hx ⊢
    rw [modFactor_false_eq_of_ne_one hx, ← modCoprodIEquiv_modA, MulEquiv.symm_apply_apply]
    simp
  | ⟨true, y⟩, hy => by
    dsimp only at hy ⊢
    rcases modFactor_true_eq_of_ne_one hy with rfl | rfl
    · rw [← modCoprodIEquiv_modB, MulEquiv.symm_apply_apply]; simp
    · rw [← modCoprodIEquiv_modB_inv, MulEquiv.symm_apply_apply]; simp

/-! ### Exact geodesic word length in `modGenSet = {modA, modB, modB⁻¹}` -/

private lemma length_of_smul_le {b : Bool} (m : modFactor b)
    (w : Monoid.CoprodI.Word modFactor) :
    (Monoid.CoprodI.of m • w).toList.length ≤ w.toList.length + 1 := by
  have htail : (Monoid.CoprodI.Word.equivPair b w).tail.toList.length ≤ w.toList.length := by
    have hw := congr_arg (fun u : Monoid.CoprodI.Word modFactor ↦ u.toList.length)
      ((Monoid.CoprodI.Word.equivPair b).symm_apply_apply w)
    rw [Monoid.CoprodI.Word.equivPair_symm, Monoid.CoprodI.Word.rcons] at hw
    split_ifs at hw <;> simp [← hw]
  rw [Monoid.CoprodI.Word.of_smul_def, Monoid.CoprodI.Word.rcons]
  split_ifs
  · exact htail.trans (Nat.le_succ _)
  · simpa using Nat.succ_le_succ htail

private lemma toModWord_of_mul_length_le {b : Bool} (m : modFactor b) (x : PSL(2, ℤ)) :
    (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of m * modCoprodIEquiv x)).toList.length ≤
      (toModWord x).toList.length + 1 := by
  have hsmul : Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of m * modCoprodIEquiv x) =
      Monoid.CoprodI.of m • toModWord x :=
    mul_smul (Monoid.CoprodI.of m) (modCoprodIEquiv x)
      (Monoid.CoprodI.Word.empty : Monoid.CoprodI.Word modFactor)
  exact hsmul ▸ length_of_smul_le m (toModWord x)

private lemma toModWord_length_le_of_isWordOver :
    ∀ {w : List PSL(2, ℤ)} {γ : PSL(2, ℤ)},
      Monoid.IsWordOver (Group.symmUnit modGenSet) w γ → (toModWord γ).toList.length ≤ w.length
  | [], _, hw => by
    have h1 := hw.2.symm
    rw [List.prod_nil] at h1; subst h1; simp
  | g :: tl, _, hw => by
    rw [Monoid.isWordOver_iff, List.prod_cons] at hw
    obtain ⟨hmem, rfl⟩ := hw
    have ih := toModWord_length_le_of_isWordOver
      ⟨fun a ha ↦ hmem a (List.mem_cons_of_mem g ha), rfl⟩
    have hg : (g = modA ∨ g = modB ∨ g = modB⁻¹) ∨ g = 1 := by
      rcases Group.mem_symmUnit_iff.mp (hmem g List.mem_cons_self) with h | h | rfl
      · exact Or.inl (mem_modGenSet_iff.mp h)
      · have hinv : g⁻¹⁻¹ ∈ modGenSet⁻¹ := Set.inv_mem_inv.mpr h
        rw [inv_inv, isSymmetricGeneratingSet_modGenSet.inv_eq] at hinv
        exact Or.inl (mem_modGenSet_iff.mp hinv)
      · exact Or.inr rfl
    rcases hg with (rfl | rfl | rfl) | rfl
    · have hle := toModWord_of_mul_length_le (b := false) (Multiplicative.ofAdd (1 : ZMod 2))
        tl.prod
      rw [← modCoprodIEquiv_modA, ← map_mul, ← toModWord_apply] at hle
      exact hle.trans (Nat.succ_le_succ ih)
    · have hle := toModWord_of_mul_length_le (b := true) (Multiplicative.ofAdd (1 : ZMod 3))
        tl.prod
      rw [← modCoprodIEquiv_modB, ← map_mul, ← toModWord_apply] at hle
      exact hle.trans (Nat.succ_le_succ ih)
    · have hle := toModWord_of_mul_length_le (b := true) (Multiplicative.ofAdd (2 : ZMod 3))
        tl.prod
      rw [← modCoprodIEquiv_modB_inv, ← map_mul, ← toModWord_apply] at hle
      exact hle.trans (Nat.succ_le_succ ih)
    · rw [one_mul]; exact ih.trans (Nat.le_succ _)

/-- The geodesic word length of `γ : PSL(2, ℤ)` in `{A, B, B⁻¹}` equals the syllable length of
its reduced free-product word `toModWord γ`. -/
theorem modWordLength_eq_toModWord_length (γ : PSL(2, ℤ)) :
    modWordLength γ = (toModWord γ).toList.length := by
  rw [modWordLength_def, Group.wordLength_def]
  apply le_antisymm
  · let w := toModWord γ
    let L : List PSL(2, ℤ) :=
      w.toList.map fun l ↦ modCoprodIEquiv.symm (Monoid.CoprodI.of l.2)
    have hword : Monoid.IsWordOver (Group.symmUnit modGenSet) L γ := by
      refine ⟨fun g hg ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hg with ⟨l, hl, rfl⟩
        exact Group.subset_symmUnit modGenSet (symm_of_mem_modGenSet (w.ne_one l hl))
      · have hprod : w.prod = modCoprodIEquiv γ :=
          Monoid.CoprodI.Word.equiv.symm_apply_apply (modCoprodIEquiv γ)
        have hsymm := congr_arg modCoprodIEquiv.symm hprod
        rw [MulEquiv.symm_apply_apply, Monoid.CoprodI.Word.prod, map_list_prod,
          List.map_map] at hsymm
        exact hsymm
    exact (Monoid.setWordLength_le_length hword).trans_eq (List.length_map _)
  · have hcl : γ ∈ Submonoid.closure (Group.symmUnit modGenSet) := by
      rw [← SetLike.mem_coe, Group.submonoid_closure_symmUnit_eq_subgroup_closure,
        isSymmetricGeneratingSet_modGenSet.closure_eq_top]
      trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
    exact (toModWord_length_le_of_isWordOver hw).trans_eq hlen

/-- Uniqueness of reduced-word normal forms: any alternating list of nontrivial syllables whose
coproduct product equals `x` is `(Monoid.CoprodI.Word.equiv x).toList`. -/
theorem word_equiv_toList_eq {x : Monoid.CoprodI modFactor}
    {L : List (Σ b : Bool, modFactor b)}
    (hne : ∀ s ∈ L, s.2 ≠ 1)
    (hch : L.IsChain fun s t ↦ s.1 ≠ t.1)
    (hprod : (L.map fun s ↦ Monoid.CoprodI.of s.2).prod = x) :
    (Monoid.CoprodI.Word.equiv x).toList = L := by
  let u : Monoid.CoprodI.Word modFactor := ⟨L, hne, hch⟩
  have heq : Monoid.CoprodI.Word.equiv x = u :=
    hprod ▸ Monoid.CoprodI.Word.equiv.apply_symm_apply u
  exact congr_arg Monoid.CoprodI.Word.toList heq

/-! ### Cyclically reduced core and conjugacy characterization in `PSL(2, ℤ)` -/

private abbrev ModSyl := Σ b : Bool, modFactor b

private def cycReduceList : List ModSyl → List ModSyl
  | [] => []
  | [a] => [a]
  | a :: b :: tl =>
    let last := (b :: tl).getLast (List.cons_ne_nil b tl)
    let mid := (b :: tl).dropLast
    if h : a.1 = last.1 then
      let c : modFactor last.1 := last.2 * (h ▸ a.2)
      if c = 1 then cycReduceList mid
      else cycReduceList (mid ++ [⟨last.1, c⟩])
    else a :: b :: tl
termination_by L => L.length
decreasing_by
  all_goals simp

private lemma cycReduceList_nil : cycReduceList [] = [] := by simp [cycReduceList]

private lemma cycReduceList_singleton (a : ModSyl) : cycReduceList [a] = [a] := by
  simp [cycReduceList]

/-- Lyndon–Schupp cyclically reduced syllable list of a reduced free-product word over
`modFactor`. -/
def cycReduce (w : Monoid.CoprodI.Word modFactor) : List (Σ b : Bool, modFactor b) :=
  cycReduceList w.toList

/-- Cyclic reduction of the empty word is `[]`. -/
@[simp, grind =]
theorem cycReduce_empty : cycReduce .empty = [] := by
  exact cycReduceList_nil

/-- If a reduced word has empty syllable list, its cyclic reduction is `[]`. -/
theorem cycReduce_of_toList_eq_nil {w : Monoid.CoprodI.Word modFactor} (hw : w.toList = []) :
    cycReduce w = [] := by
  rw [cycReduce, hw, cycReduceList_nil]

private lemma list_trichotomy (L : List ModSyl) :
    L = [] ∨ (∃ a, L = [a]) ∨ ∃ a b mid, L = a :: (mid ++ [b]) := by
  rcases L with _ | ⟨a, tl⟩
  · exact Or.inl rfl
  · rcases List.eq_nil_or_concat tl with rfl | ⟨mid, b, htl⟩
    · exact Or.inr (Or.inl ⟨a, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, b, mid, by rw [htl, List.concat_eq_append]⟩)

private lemma cycReduceList_cons_append (a b : ModSyl) (mid : List ModSyl) :
    cycReduceList (a :: (mid ++ [b])) =
      if h : a.1 = b.1 then
        let c : modFactor b.1 := b.2 * (h ▸ a.2)
        if c = 1 then cycReduceList mid
        else cycReduceList (mid ++ [⟨b.1, c⟩])
      else a :: (mid ++ [b]) := by
  cases mid with
  | nil =>
    conv_lhs => rw [List.nil_append, cycReduceList]
    rfl
  | cons x tl =>
    have hlast : (x :: (tl ++ [b])).getLast (List.cons_ne_nil x (tl ++ [b])) = b := by
      change ((x :: tl) ++ [b]).getLast _ = b
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b [])]; rfl
    have hdrop : (x :: (tl ++ [b])).dropLast = x :: tl := by
      change ((x :: tl) ++ [b]).dropLast = x :: tl
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b [])]; simp
    conv_lhs => rw [List.cons_append, cycReduceList]
    dsimp only; rw [hlast, hdrop]; rfl

private lemma cycReduceList_cons_append_of_ne {a b : ModSyl} {mid : List ModSyl}
    (hne : a.1 ≠ b.1) :
    cycReduceList (a :: (mid ++ [b])) = a :: (mid ++ [b]) := by
  rw [cycReduceList_cons_append]
  split_ifs with h
  · exact absurd h hne
  · rfl

/-- A reduced word whose first and last syllables lie in distinct free factors is already
cyclically reduced. -/
theorem cycReduce_of_ends_ne {w : Monoid.CoprodI.Word modFactor}
    {a b : Σ i : Bool, modFactor i} {mid : List (Σ i : Bool, modFactor i)}
    (hw : w.toList = a :: (mid ++ [b])) (hne : a.1 ≠ b.1) :
    cycReduce w = a :: (mid ++ [b]) := by
  rw [cycReduce, hw, cycReduceList_cons_append_of_ne hne]

private lemma cycReduceList_cons_append_same (i : Bool) (xa xb : modFactor i)
    (mid : List ModSyl) :
    cycReduceList (⟨i, xa⟩ :: (mid ++ [⟨i, xb⟩])) =
      if xb * xa = 1 then cycReduceList mid
      else cycReduceList (mid ++ [⟨i, xb * xa⟩]) := by
  rw [cycReduceList_cons_append]; simp

private lemma isChain_of_map_fst_eq {L₁ L₂ : List ModSyl}
    (hmap : L₁.map Sigma.fst = L₂.map Sigma.fst)
    (h₁ : L₁.IsChain fun s t ↦ s.1 ≠ t.1) :
    L₂.IsChain fun s t ↦ s.1 ≠ t.1 := by
  rw [← List.isChain_map Sigma.fst] at h₁ ⊢; rwa [← hmap]

private lemma ne_one_cons {a : ModSyl} {L : List ModSyl}
    (ha : a.2 ≠ 1) (hL : ∀ s ∈ L, s.2 ≠ 1) :
    ∀ s ∈ a :: L, s.2 ≠ 1 := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  exacts [ha, hL s hs]

private lemma ne_one_snoc {L : List ModSyl} {b : ModSyl}
    (hL : ∀ s ∈ L, s.2 ≠ 1) (hb : b.2 ≠ 1) :
    ∀ s ∈ L ++ [b], s.2 ≠ 1 := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact hL s hs
  · rcases List.mem_singleton.mp hs with rfl; exact hb

private lemma same_ends_mid_props {i : Bool} {xa xb : modFactor i} {mid : List ModSyl}
    (hch : ((⟨i, xa⟩ : ModSyl) :: (mid ++ [(⟨i, xb⟩ : ModSyl)])).IsChain
      fun s t ↦ s.1 ≠ t.1) :
    mid.IsChain (fun s t ↦ s.1 ≠ t.1) ∧
      (∀ c : modFactor i, (mid ++ [(⟨i, c⟩ : ModSyl)]).IsChain fun s t ↦ s.1 ≠ t.1) ∧
      (∀ c : modFactor i, ((⟨i, c⟩ : ModSyl) :: mid).IsChain fun s t ↦ s.1 ≠ t.1) ∧
      (∀ c : modFactor i, cycReduceList (mid ++ [(⟨i, c⟩ : ModSyl)]) = mid ++ [⟨i, c⟩]) ∧
      (∀ c : modFactor i, cycReduceList ((⟨i, c⟩ : ModSyl) :: mid) = ⟨i, c⟩ :: mid) := by
  have hmid_ne : mid ≠ [] := fun h ↦ by subst h; exact (List.isChain_cons_cons.mp hch).1 rfl
  have hch_mid : mid.IsChain fun s t ↦ s.1 ≠ t.1 := (List.isChain_append.mp hch.tail).1
  have hch_left : ((⟨i, xa⟩ : ModSyl) :: mid).IsChain fun s t ↦ s.1 ≠ t.1 :=
    (List.isChain_append.mp (by simpa using hch :
      (((⟨i, xa⟩ : ModSyl) :: mid) ++ [(⟨i, xb⟩ : ModSyl)]).IsChain _)).1
  refine ⟨hch_mid,
    fun c ↦ isChain_of_map_fst_eq (L₁ := mid ++ [(⟨i, xb⟩ : ModSyl)]) (by simp) hch.tail,
    fun c ↦ isChain_of_map_fst_eq (L₁ := (⟨i, xa⟩ : ModSyl) :: mid) (by simp) hch_left,
    fun c ↦ ?_, fun c ↦ ?_⟩
  · rcases mid with _ | ⟨y, tl⟩
    · exact absurd rfl hmid_ne
    · simpa using cycReduceList_cons_append_of_ne (a := y) (b := ⟨i, c⟩) (mid := tl)
        (List.isChain_cons_cons.mp hch).1.symm
  · rcases List.eq_nil_or_concat mid with rfl | ⟨init, z, hz⟩
    · exact absurd rfl hmid_ne
    · rw [hz, List.concat_eq_append]
      have ht := hch.tail; rw [hz, List.concat_eq_append] at ht
      exact cycReduceList_cons_append_of_ne
        ((List.isChain_append.mp ht).2.2 z (by simp) ⟨i, xb⟩ (by simp)).symm

private lemma getLast?_cons_append_singleton (a b : ModSyl) (mid : List ModSyl) :
    (a :: (mid ++ [b])).getLast? = some b := by
  change ((a :: mid) ++ [b]).getLast? = some b
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b [])]; rfl

private def coprodProd (L : List ModSyl) : Monoid.CoprodI modFactor :=
  (L.map fun s ↦ Monoid.CoprodI.of s.2).prod

private lemma word_equiv_coprodProd {L : List ModSyl}
    (hne : ∀ s ∈ L, s.2 ≠ 1) (hch : L.IsChain fun s t ↦ s.1 ≠ t.1) :
    (Monoid.CoprodI.Word.equiv (coprodProd L)).toList = L :=
  word_equiv_toList_eq hne hch rfl

private lemma cycReduceList_spec :
    ∀ (n : ℕ) (L : List ModSyl), L.length = n →
      (∀ s ∈ L, s.2 ≠ 1) → (L.IsChain fun s t ↦ s.1 ≠ t.1) →
      (cycReduceList L).length ≤ L.length ∧
        (∀ s ∈ cycReduceList L, s.2 ≠ 1) ∧
        ((cycReduceList L).IsChain fun s t ↦ s.1 ≠ t.1) ∧
        (∀ a b mid, cycReduceList L = a :: (mid ++ [b]) → a.1 ≠ b.1) ∧
        IsConj (coprodProd L) (coprodProd (cycReduceList L)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen hne hch
    rcases list_trichotomy L with rfl | ⟨a, rfl⟩ | ⟨a, b, mid, rfl⟩
    · simp [cycReduceList_nil, coprodProd]
    · rw [cycReduceList_singleton]
      refine ⟨le_rfl, hne, hch, fun x y m h ↦ by simp at h, IsConj.refl _⟩
    · by_cases hab : a.1 = b.1
      · rcases a with ⟨i, xa⟩; rcases b with ⟨ib, xb⟩
        dsimp at hab; subst hab
        obtain ⟨hch_mid, hch_app, _, _, _⟩ := same_ends_mid_props hch
        rw [cycReduceList_cons_append_same]
        have hne_mid : ∀ s ∈ mid, s.2 ≠ 1 := fun s hs ↦
          hne s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))
        have hconj_step :
            IsConj (coprodProd ((⟨i, xa⟩ : ModSyl) :: (mid ++ [(⟨i, xb⟩ : ModSyl)])))
              (coprodProd mid * Monoid.CoprodI.of (xb * xa)) := by
          simp only [coprodProd, List.map_cons, List.map_append, List.map_nil, List.prod_cons,
            List.prod_append, List.prod_nil, mul_one, Monoid.CoprodI.of.map_mul]
          exact isConj_iff.mpr ⟨(Monoid.CoprodI.of xa)⁻¹, by group⟩
        split_ifs with hc
        · obtain ⟨h1, h2, h3, h4, h5⟩ := ih mid.length (by rw [← hlen]; simp) mid rfl hne_mid
            hch_mid
          have hc1 : coprodProd mid * Monoid.CoprodI.of (xb * xa) = coprodProd mid := by
            rw [hc, map_one, mul_one]
          exact ⟨h1.trans (by simp; omega), h2, h3, h4, (hc1 ▸ hconj_step).trans h5⟩
        · let sc : ModSyl := ⟨i, xb * xa⟩
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih (mid ++ [sc]).length (by rw [← hlen]; simp)
            (mid ++ [sc]) rfl (ne_one_snoc hne_mid hc) (hch_app (xb * xa))
          have hprod_app : coprodProd (mid ++ [sc]) =
              coprodProd mid * Monoid.CoprodI.of (xb * xa) := by simp [coprodProd, sc]
          exact ⟨h1.trans (by simp), h2, h3, h4, (hprod_app ▸ hconj_step).trans h5⟩
      · rw [cycReduceList_cons_append_of_ne hab]
        refine ⟨le_rfl, hne, hch, fun x y m heq ↦ ?_, IsConj.refl _⟩
        injection heq with hx htl; subst hx
        have hlast := congr_arg List.getLast? htl
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []),
          List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast; exact hab

/-- Structural invariants of `cycReduce w`: length non-increase, non-triviality of syllables,
alternating factors, distinct first/last factor indices whenever length `≥ 2`, and conjugacy of
the coproduct evaluation. -/
theorem cycReduce_spec (w : Monoid.CoprodI.Word modFactor) :
    (cycReduce w).length ≤ w.toList.length ∧
      (∀ s ∈ cycReduce w, s.2 ≠ 1) ∧
      ((cycReduce w).IsChain fun s t ↦ s.1 ≠ t.1) ∧
      (∀ a b mid, cycReduce w = a :: (mid ++ [b]) → a.1 ≠ b.1) ∧
      IsConj w.prod (((cycReduce w).map fun s ↦ Monoid.CoprodI.of s.2).prod) := by
  exact cycReduceList_spec _ w.toList rfl w.ne_one w.chain_ne

/-- Every element `γ : PSL(2, ℤ)` is conjugate to the product of the cyclically reduced syllable
list `cycReduce (toModWord γ)`. -/
theorem isConj_toModWord_cycReduce (γ : PSL(2, ℤ)) :
    IsConj γ
      (modCoprodIEquiv.symm
        (((cycReduce (toModWord γ)).map fun s ↦ Monoid.CoprodI.of s.2).prod)) := by
  have hconj := (cycReduce_spec (toModWord γ)).2.2.2.2
  have hpx : (toModWord γ).prod = modCoprodIEquiv γ :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply (modCoprodIEquiv γ)
  rw [hpx] at hconj
  simpa using modCoprodIEquiv.symm.toMonoidHom.map_isConj hconj

/-- Cyclically rotated syllable lists evaluate to conjugate elements in
`Monoid.CoprodI modFactor`. -/
theorem isConj_prod_of_isRotated {L₁ L₂ : List (Σ b : Bool, modFactor b)}
    (h : List.IsRotated L₁ L₂) :
    IsConj ((L₁.map fun s ↦ Monoid.CoprodI.of s.2).prod)
      ((L₂.map fun s ↦ Monoid.CoprodI.of s.2).prod) := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  set k := n % L₁.length
  conv_lhs => rw [← List.take_append_drop k L₁]
  simp only [List.map_append, List.prod_append]
  exact isConj_iff.mpr ⟨(List.map (fun s ↦ Monoid.CoprodI.of s.2) (L₁.drop k)).prod, by group⟩

private lemma isRotated_cycReduce_conj_of {i : Bool} (m : modFactor i)
    (w : Monoid.CoprodI.Word modFactor) :
    List.IsRotated
      (cycReduce (Monoid.CoprodI.Word.equiv
        (Monoid.CoprodI.of m * w.prod * (Monoid.CoprodI.of m)⁻¹)))
      (cycReduce w) := by
  by_cases hm : m = 1
  · subst hm; simp only [map_one, one_mul, inv_one, mul_one]
    have hw' : Monoid.CoprodI.Word.equiv w.prod = w :=
      Monoid.CoprodI.Word.equiv.apply_symm_apply w
    rw [hw']
  have hminv : m⁻¹ ≠ 1 := inv_ne_one.mpr hm
  rcases w with ⟨L, hne, hch⟩
  change List.IsRotated
    (cycReduceList (Monoid.CoprodI.Word.equiv
      (Monoid.CoprodI.of m * coprodProd L * (Monoid.CoprodI.of m)⁻¹)).toList)
    (cycReduceList L)
  rcases list_trichotomy L with rfl | ⟨a, rfl⟩ | ⟨a, b, mid, rfl⟩
  · have h1 : (Monoid.CoprodI.Word.equiv (1 : Monoid.CoprodI modFactor)).toList = [] := rfl
    simp [coprodProd, h1, cycReduceList_nil]
  · by_cases hia : i = a.1
    · rcases a with ⟨ia, xa⟩; dsimp at hia; subst hia
      have heq : Monoid.CoprodI.of m * coprodProd [⟨i, xa⟩] * (Monoid.CoprodI.of m)⁻¹ =
          coprodProd [⟨i, xa⟩] := by
        simp only [coprodProd, List.map_singleton, List.prod_singleton, ← map_inv, ← map_mul]
        congr 1; rw [mul_right_comm, mul_inv_cancel, one_mul]
      rw [heq, word_equiv_coprodProd hne hch]
    · rw [word_equiv_toList_eq (L := ⟨i, m⟩ :: ([a] ++ [⟨i, m⁻¹⟩]))
          (ne_one_cons hm (ne_one_snoc hne hminv))
          (List.isChain_cons_cons.mpr
            ⟨hia, List.isChain_cons_cons.mpr ⟨Ne.symm hia, List.isChain_singleton _⟩⟩)
          (by simp [coprodProd, mul_assoc]),
        cycReduceList_cons_append_same, inv_mul_cancel]
      simp only [↓reduceIte]
      exact List.IsRotated.refl _
  · by_cases hia : i = a.1 <;> by_cases hib : i = b.1
    · rcases a with ⟨ia, xa⟩; rcases b with ⟨ib, xb⟩
      dsimp at hia hib; subst hia; subst hib
      obtain ⟨hch_mid, hch_app, hch_cons, hred_app, hred_cons⟩ := same_ends_mid_props hch
      have hne_mid : ∀ s ∈ mid, s.2 ≠ 1 := fun s hs ↦
        hne s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))
      have hprod_eq :
          Monoid.CoprodI.of m * coprodProd (⟨i, xa⟩ :: (mid ++ [⟨i, xb⟩])) *
              (Monoid.CoprodI.of m)⁻¹ =
            Monoid.CoprodI.of (m * xa) * coprodProd mid * Monoid.CoprodI.of (xb * m⁻¹) := by
        simp [coprodProd, mul_assoc]
      rw [hprod_eq, cycReduceList_cons_append_same]
      have hprod_c : (xb * m⁻¹) * (m * xa) = xb * xa := by group
      by_cases hx' : m * xa = 1 <;> by_cases hy' : xb * m⁻¹ = 1
      · have hc1 : xb * xa = 1 := by rw [← hprod_c, hx', hy', mul_one]
        rw [hx', hy', map_one, one_mul, mul_one, word_equiv_coprodProd hne_mid hch_mid]
        simp only [hc1, ↓reduceIte]; exact List.IsRotated.refl _
      · have hc : xb * xa = xb * m⁻¹ := by rw [← hprod_c, hx', mul_one]
        rw [hx', map_one, one_mul,
          word_equiv_toList_eq (ne_one_snoc hne_mid hy') (hch_app _) (by simp [coprodProd]), ← hc]
        split_ifs with hc0
        · exact absurd hc0 (hc ▸ hy')
        · rfl
      · have hc : xb * xa = m * xa := by rw [← hprod_c, hy', one_mul]
        rw [hy', map_one, mul_one,
          word_equiv_toList_eq (ne_one_cons hx' hne_mid) (hch_cons _) (by simp [coprodProd]),
          hred_cons, ← hc]
        split_ifs with hc0
        · exact absurd hc0 (hc ▸ hx')
        · rw [hred_app]
          exact (List.isRotated_concat (⟨i, xb * xa⟩ : ModSyl) mid).symm
      · rw [word_equiv_toList_eq (L := ⟨i, m * xa⟩ :: (mid ++ [⟨i, xb * m⁻¹⟩]))
            (ne_one_cons hx' (ne_one_snoc hne_mid hy'))
            (isChain_of_map_fst_eq
              (L₁ := (⟨i, xa⟩ : ModSyl) :: (mid ++ [(⟨i, xb⟩ : ModSyl)])) (by simp) hch)
            (by simp [coprodProd, mul_assoc]),
          cycReduceList_cons_append_same, hprod_c]
    · rcases a with ⟨ia, xa⟩; dsimp at hia; subst hia
      let sa : ModSyl := ⟨i, xa⟩
      have hxa : xa ≠ 1 := hne sa List.mem_cons_self
      have hne_mb : ∀ s ∈ mid ++ [b], s.2 ≠ 1 := fun s hs ↦ hne s (List.mem_cons_of_mem _ hs)
      rw [cycReduceList_cons_append_of_ne hib]
      have hprod_eq :
          Monoid.CoprodI.of m * coprodProd (sa :: (mid ++ [b])) * (Monoid.CoprodI.of m)⁻¹ =
            Monoid.CoprodI.of (m * xa) * coprodProd (mid ++ [b]) *
              Monoid.CoprodI.of m⁻¹ := by simp [coprodProd, sa, mul_assoc]
      rw [hprod_eq]
      have hred_rot : cycReduceList ((mid ++ [b]) ++ [sa]) = (mid ++ [b]) ++ [sa] := by
        rcases mid with _ | ⟨y, tl⟩
        · exact cycReduceList_cons_append_of_ne (Ne.symm hib)
        · simpa using cycReduceList_cons_append_of_ne
            (a := y) (b := sa) (mid := tl ++ [b]) (List.isChain_cons_cons.mp hch).1.symm
      have hch_rot : ((mid ++ [b]) ++ [sa]).IsChain fun s t ↦ s.1 ≠ t.1 := by
        refine List.isChain_append.mpr ⟨hch.tail, List.isChain_singleton _, fun z hz w hw ↦ ?_⟩
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []),
          List.getLast?_singleton, Option.mem_def, Option.some.injEq, List.head?_cons] at hz hw
        subst hz; subst hw; exact Ne.symm hib
      by_cases hx' : m * xa = 1
      · have hminv_eq : m⁻¹ = xa := by rw [← mul_one m⁻¹, ← hx', inv_mul_cancel_left]
        rw [hx', map_one, one_mul, hminv_eq,
          word_equiv_toList_eq (ne_one_snoc hne_mb hxa) hch_rot
            (by simp [coprodProd, sa, mul_assoc]),
          hred_rot]
        exact List.isRotated_concat sa (mid ++ [b])
      · have hch_full : (⟨i, m * xa⟩ :: ((mid ++ [b]) ++ [⟨i, m⁻¹⟩])).IsChain
            fun s t ↦ s.1 ≠ t.1 := by
          refine List.isChain_cons.mpr ⟨fun y hy ↦ ?_, isChain_of_map_fst_eq
            (L₁ := (mid ++ [b]) ++ [sa]) (by simp [sa]) hch_rot⟩
          rw [List.head?_append_of_ne_nil _ (by simp)] at hy
          exact (List.isChain_cons.mp hch).1 y hy
        rw [word_equiv_toList_eq (ne_one_cons hx' (ne_one_snoc hne_mb hminv)) hch_full
            (by simp [coprodProd, mul_assoc]),
          cycReduceList_cons_append_same, inv_mul_cancel_left m xa]
        split_ifs with hxa0
        · exact absurd hxa0 hxa
        · rw [hred_rot]; exact List.isRotated_concat sa (mid ++ [b])
    · rcases b with ⟨ib, xb⟩; dsimp at hib; subst hib
      let sb : ModSyl := ⟨i, xb⟩
      have hxb : xb ≠ 1 := hne sb (List.mem_cons_of_mem _ (by simp [sb]))
      rw [cycReduceList_cons_append_of_ne (Ne.symm hia)]
      have hprod_eq :
          Monoid.CoprodI.of m * coprodProd (a :: (mid ++ [sb])) * (Monoid.CoprodI.of m)⁻¹ =
            Monoid.CoprodI.of m * coprodProd (a :: mid) *
              Monoid.CoprodI.of (xb * m⁻¹) := by simp [coprodProd, sb, mul_assoc]
      rw [hprod_eq]
      have hch_am : (a :: mid).IsChain fun s t ↦ s.1 ≠ t.1 :=
        (List.isChain_append.mp (by simpa using hch : ((a :: mid) ++ [sb]).IsChain _)).1
      have hred_rot : cycReduceList (sb :: (a :: mid)) = sb :: (a :: mid) := by
        rcases List.eq_nil_or_concat mid with rfl | ⟨init, z, hz⟩
        · exact cycReduceList_cons_append_of_ne (a := sb) (b := a) (mid := []) hia
        · rw [hz, List.concat_eq_append, ← List.cons_append]
          have ht := hch.tail; rw [hz, List.concat_eq_append] at ht
          exact cycReduceList_cons_append_of_ne
            ((List.isChain_append.mp ht).2.2 z (by simp) sb (by simp [sb])).symm
      have hch_rot : (sb :: (a :: mid)).IsChain fun s t ↦ s.1 ≠ t.1 :=
        List.isChain_cons_cons.mpr ⟨hia, hch_am⟩
      have hne_am : ∀ s ∈ a :: mid, s.2 ≠ 1 :=
        ne_one_cons (hne _ List.mem_cons_self) fun s hs ↦
          hne s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))
      by_cases hy' : xb * m⁻¹ = 1
      · have hmeq : m = xb := (mul_inv_eq_one.mp hy').symm
        rw [hy', map_one, mul_one, hmeq,
          word_equiv_toList_eq (ne_one_cons hxb hne_am) hch_rot (by simp [coprodProd, sb]),
          hred_rot]
        simpa using (List.isRotated_concat sb (a :: mid)).symm
      · have hch_full : (⟨i, m⟩ :: ((a :: mid) ++ [⟨i, xb * m⁻¹⟩])).IsChain
            fun s t ↦ s.1 ≠ t.1 := by
          refine List.isChain_cons.mpr ⟨fun y hy ↦ ?_, isChain_of_map_fst_eq
            (L₁ := (a :: mid) ++ [sb]) (by simp [sb]) (by simpa using hch)⟩
          simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy; exact hia
        rw [word_equiv_toList_eq (ne_one_cons hm (ne_one_snoc hne_am hy')) hch_full
            (by simp [coprodProd, mul_assoc]),
          cycReduceList_cons_append_same, inv_mul_cancel_right xb m]
        split_ifs with hxb0
        · exact absurd hxb0 hxb
        · rw [List.cons_append, cycReduceList_cons_append_of_ne (Ne.symm hia)]
    · have hch_full : (⟨i, m⟩ :: ((a :: (mid ++ [b])) ++ [⟨i, m⁻¹⟩])).IsChain
          fun s t ↦ s.1 ≠ t.1 := by
        refine List.isChain_cons.mpr ⟨fun y hy ↦ ?_, List.isChain_append.mpr
          ⟨hch, List.isChain_singleton _, fun z hz y hy ↦ ?_⟩⟩
        · simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy; exact hia
        · rw [getLast?_cons_append_singleton, Option.mem_some_iff] at hz
          rw [List.head?_cons, Option.mem_some_iff] at hy
          subst hz; subst hy; exact Ne.symm hib
      rw [word_equiv_toList_eq (ne_one_cons hm (ne_one_snoc hne hminv)) hch_full
          (by simp [coprodProd, mul_assoc]),
        cycReduceList_cons_append_same, inv_mul_cancel]
      split_ifs with h1
      · exact List.IsRotated.refl _
      · exact absurd rfl h1

private lemma isRotated_cycReduce_conj (g u : Monoid.CoprodI modFactor) :
    List.IsRotated (cycReduce (Monoid.CoprodI.Word.equiv (g * u * g⁻¹)))
      (cycReduce (Monoid.CoprodI.Word.equiv u)) := by
  induction g using Monoid.CoprodI.induction_left with
  | one =>
    simp only [one_mul, inv_one, mul_one]
    exact List.IsRotated.refl _
  | mul m g' ih =>
    have hprod : (Monoid.CoprodI.Word.equiv (g' * u * g'⁻¹)).prod = g' * u * g'⁻¹ :=
      Monoid.CoprodI.Word.equiv.symm_apply_apply (g' * u * g'⁻¹)
    have hmul : (Monoid.CoprodI.of m * g') * u * (Monoid.CoprodI.of m * g')⁻¹ =
        Monoid.CoprodI.of m * (Monoid.CoprodI.Word.equiv (g' * u * g'⁻¹)).prod *
          (Monoid.CoprodI.of m)⁻¹ := by rw [hprod]; group
    rw [hmul]
    exact (isRotated_cycReduce_conj_of m _).trans ih

/-- Two elements `x, y : PSL(2, ℤ)` are conjugate if and only if the cyclically reduced syllable
lists `cycReduce (toModWord x)` and `cycReduce (toModWord y)` are cyclic rotations of one
another. -/
theorem isConj_iff_isRotated_cycReduce (x y : PSL(2, ℤ)) :
    IsConj x y ↔ List.IsRotated (cycReduce (toModWord x)) (cycReduce (toModWord y)) := by
  constructor
  · intro hxy
    obtain ⟨c, rfl⟩ := isConj_iff.mp hxy
    simp only [toModWord_apply, map_mul, map_inv]
    exact (isRotated_cycReduce_conj (modCoprodIEquiv c) (modCoprodIEquiv x)).symm
  · intro hrot
    exact (isConj_toModWord_cycReduce x).trans
      ((modCoprodIEquiv.symm.toMonoidHom.map_isConj
        (isConj_prod_of_isRotated hrot)).trans (isConj_toModWord_cycReduce y).symm)

end Papers.arxiv_2602_19176
