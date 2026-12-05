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

public import Papers.arxiv_2602_19176.CyclicReduction

/-!
# `(AB)`-Word Normal Form, Conjugacy Length, and Class Classification in `PSL(2, ℤ)`

Exact geodesic word length `2 * N` and injectivity of `(AB)`-words over `signSeqs N`, minimal
conjugacy-class word length `2 * N`, the `deltaShift` cyclic-shift characterization of conjugate
`(AB)`-words, and the complete classification of conjugacy classes (and hyperbolic conjugacy
classes) in `PSL(2, ℤ)` via `(AB)`-words for `arXiv:2602.19176v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_19176.modWordLength_abWord`,
  `Papers.arxiv_2602_19176.abWord_injOn_signSeqs`: exact geodesic length `2 * N` of `(AB)`-words
  over `signSeqs N`, and injectivity of `abWord N` on `signSeqs N` (`1 ≤ N`).
* `Papers.arxiv_2602_19176.conjWordLength_mk_abWord`,
  `Papers.arxiv_2602_19176.isConj_abWord_iff`,
  `Papers.arxiv_2602_19176.isConj_abWord_length_eq`: minimal conjugacy-class word length `2 * N`
  and cyclic-shift characterization of conjugate `(AB)`-words.
* `Papers.arxiv_2602_19176.eq_or_exists_abWord_of_conjClasses`,
  `Papers.arxiv_2602_19176.exists_abWord_of_isHyperbolicClass`: classification of all conjugacy
  classes and hyperbolic conjugacy classes in `PSL(2, ℤ)` via `(AB)`-words.

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`):
  - Geodesic word length `‖γ‖` and minimal conjugacy-class word length `‖[γ]‖` (Section 1.1,
    lines 156–165).
  - Cyclically reduced `(AB)`-word representatives of hyperbolic conjugacy classes and cyclic-shift
    equivalence under conjugation (Section 2, lines 312–332, 461–478).
-/

public section

namespace Papers.arxiv_2602_19176

open scoped MatrixGroups

private def syllableA : modFactor false := Multiplicative.ofAdd (1 : ZMod 2)
private def syllableBExp (s : ℤ) : modFactor true := Multiplicative.ofAdd (s : ZMod 3)

private lemma syllableA_ne_one : syllableA ≠ 1 := by
  change Multiplicative.ofAdd (1 : ZMod 2) ≠ 1
  decide

private lemma syllableBExp_ne_one {s : ℤ} (hs : s = 1 ∨ s = -1) : syllableBExp s ≠ 1 := by
  change Multiplicative.ofAdd (s : ZMod 3) ≠ 1
  rcases hs with rfl | rfl <;> decide

private lemma syllableBExp_inj {s₁ s₂ : ℤ} (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1)
    (heq : syllableBExp s₁ = syllableBExp s₂) : s₁ = s₂ := by
  have hcast : (s₁ : ZMod 3) = (s₂ : ZMod 3) := Multiplicative.ofAdd.injective heq
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · rfl
  · exfalso; revert hcast; decide
  · exfalso; revert hcast; decide
  · rfl

private lemma modCoprodIEquiv_modB_zpow (s : ℤ) :
    modCoprodIEquiv (modB ^ s) =
      Monoid.CoprodI.of (M := modFactor) (i := true) (syllableBExp s) := by
  rw [map_zpow, modCoprodIEquiv_modB]
  refine (map_zpow (Monoid.CoprodI.of (M := modFactor) (i := true)) _ s).symm.trans ?_
  congr 1
  change (Multiplicative.ofAdd (1 : ZMod 3)) ^ s = Multiplicative.ofAdd (s : ZMod 3)
  rw [← ofAdd_zsmul, zsmul_one]

private def abBlockList : List ℤ → List (Σ b : Bool, modFactor b)
  | [] => []
  | s :: tl => ⟨false, syllableA⟩ :: ⟨true, syllableBExp s⟩ :: abBlockList tl

private lemma abBlockList_length (es : List ℤ) :
    (abBlockList es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons _ tl ih => simp [abBlockList, ih]; omega

private lemma abBlockList_ne_one {es : List ℤ} (hes : ∀ s ∈ es, s = 1 ∨ s = -1) :
    ∀ l ∈ abBlockList es, l.2 ≠ 1 := by
  induction es with
  | nil => simp [abBlockList]
  | cons s tl ih =>
    intro l hl
    simp only [abBlockList, List.mem_cons] at hl
    rcases hl with rfl | rfl | hl
    · exact syllableA_ne_one
    · exact syllableBExp_ne_one (hes s List.mem_cons_self)
    · exact ih (fun t ht ↦ hes t (List.mem_cons_of_mem s ht)) l hl

private lemma abBlockList_isChain (es : List ℤ) :
    (abBlockList es).IsChain fun l l' ↦ l.1 ≠ l'.1 := by
  induction es with
  | nil => exact List.isChain_nil
  | cons s tl ih =>
    cases tl with
    | nil =>
      simp only [abBlockList]
      exact List.isChain_cons_cons.mpr ⟨Bool.false_ne_true, List.isChain_singleton _⟩
    | cons t tl' =>
      simp only [abBlockList] at ih ⊢
      exact List.isChain_cons_cons.mpr
        ⟨Bool.false_ne_true, List.isChain_cons_cons.mpr ⟨Bool.false_ne_true.symm, ih⟩⟩

private lemma abBlockList_prod (es : List ℤ) :
    ((abBlockList es).map fun l ↦ Monoid.CoprodI.of l.2).prod =
      modCoprodIEquiv ((es.map fun s ↦ modA * modB ^ s).prod) := by
  induction es with
  | nil => simp [abBlockList]
  | cons s tl ih =>
    simp only [abBlockList, List.map_cons, List.prod_cons, map_mul, ih, modCoprodIEquiv_modA,
      syllableA, modCoprodIEquiv_modB_zpow, mul_assoc]

private lemma abBlockList_inj {es₁ es₂ : List ℤ}
    (h₁ : ∀ s ∈ es₁, s = 1 ∨ s = -1) (h₂ : ∀ s ∈ es₂, s = 1 ∨ s = -1)
    (heq : abBlockList es₁ = abBlockList es₂) : es₁ = es₂ := by
  induction es₁ generalizing es₂ with
  | nil =>
    cases es₂ with
    | nil => rfl
    | cons _ _ => simp [abBlockList] at heq
  | cons s₁ tl₁ ih =>
    cases es₂ with
    | nil => simp [abBlockList] at heq
    | cons s₂ tl₂ =>
      simp only [abBlockList, List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at heq
      obtain ⟨hs, htl⟩ := heq
      rw [syllableBExp_inj (h₁ s₁ List.mem_cons_self) (h₂ s₂ List.mem_cons_self) hs,
        ih (fun t ht ↦ h₁ t (List.mem_cons_of_mem s₁ ht))
          (fun t ht ↦ h₂ t (List.mem_cons_of_mem s₂ ht)) htl]

private def seqToList (N : ℕ) (α : ZMod N → ℤ) : List ℤ :=
  List.ofFn fun j : Fin N ↦ α (j.val : ZMod N)

private lemma seqToList_mem_pm_one {N : ℕ} {α : ZMod N → ℤ} (hα : α ∈ signSeqs N) :
    ∀ s ∈ seqToList N α, s = 1 ∨ s = -1 := by
  intro s hs
  rw [seqToList, List.mem_ofFn] at hs
  obtain ⟨j, rfl⟩ := hs
  exact mem_signSeqs_iff.mp hα (j.val : ZMod N)

private lemma toModWord_abWord_toList {N : ℕ} {α : ZMod N → ℤ} (hα : α ∈ signSeqs N) :
    (toModWord (abWord N α)).toList = abBlockList (seqToList N α) := by
  rw [toModWord_apply]
  refine word_equiv_toList_eq (abBlockList_ne_one (seqToList_mem_pm_one hα))
    (abBlockList_isChain _) ?_
  rw [abBlockList_prod, seqToList, List.map_ofFn, abWord_def]
  rfl

/-- Every `(AB)`-word `abWord N α` with `α ∈ signSeqs N` has exact geodesic word length `2 * N`
in `{A, B, B⁻¹}`. -/
theorem modWordLength_abWord {N : ℕ} {α : ZMod N → ℤ} (hα : α ∈ signSeqs N) :
    modWordLength (abWord N α) = 2 * N := by
  rw [modWordLength_eq_toModWord_length, toModWord_abWord_toList hα, abBlockList_length,
    seqToList, List.length_ofFn]

/-- For `1 ≤ N`, `abWord N` is injective on `signSeqs N`. -/
theorem abWord_injOn_signSeqs {N : ℕ} (hN : 1 ≤ N) : Set.InjOn (abWord N) (signSeqs N) := by
  have : NeZero N := ⟨by omega⟩
  intro α hα β hβ hab
  have hlist : abBlockList (seqToList N α) = abBlockList (seqToList N β) := by
    rw [← toModWord_abWord_toList hα, ← toModWord_abWord_toList hβ, hab]
  have hseq : seqToList N α = seqToList N β :=
    abBlockList_inj (seqToList_mem_pm_one hα) (seqToList_mem_pm_one hβ) hlist
  ext i
  have hi : i.val < N := ZMod.val_lt i
  have hget := congr_arg (fun L : List ℤ ↦ L[i.val]?) hseq
  simp only [seqToList, List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq,
    ZMod.natCast_zmod_val] at hget
  exact hget

private lemma abBlockList_append (es₁ es₂ : List ℤ) :
    abBlockList (es₁ ++ es₂) = abBlockList es₁ ++ abBlockList es₂ := by
  induction es₁ with
  | nil => rfl
  | cons _ _ ih => simp [abBlockList, ih]

private lemma cycReduce_abWord {N : ℕ} {α : ZMod N → ℤ} (hα : α ∈ signSeqs N) :
    cycReduce (toModWord (abWord N α)) = abBlockList (seqToList N α) := by
  have hlist := toModWord_abWord_toList hα
  cases es : seqToList N α with
  | nil =>
    rw [es] at hlist
    exact cycReduce_of_toList_eq_nil hlist
  | cons s tl =>
    rw [es] at hlist
    rcases List.eq_nil_or_concat tl with rfl | ⟨init, t, htl⟩
    · exact cycReduce_of_ends_ne (mid := []) hlist Bool.false_ne_true
    · rw [htl, List.concat_eq_append] at hlist ⊢
      have hsplit : abBlockList (s :: (init ++ [t])) =
          ⟨false, syllableA⟩ ::
            ((⟨true, syllableBExp s⟩ :: abBlockList init ++ [⟨false, syllableA⟩]) ++
              [⟨true, syllableBExp t⟩]) := by
        simp [abBlockList, abBlockList_append, List.append_assoc]
      rw [hsplit] at hlist ⊢
      exact cycReduce_of_ends_ne hlist Bool.false_ne_true

/-- Every `(AB)`-word `abWord N α` with `α ∈ signSeqs N` realizes the minimal conjugacy-class
word length `2 * N` of its conjugacy class in `PSL(2, ℤ)`. -/
theorem conjWordLength_mk_abWord {N : ℕ} {α : ZMod N → ℤ} (hα : α ∈ signSeqs N) :
    conjWordLength (ConjClasses.mk (abWord N α)) = 2 * N := by
  apply le_antisymm
  · exact (conjWordLength_mk_le (abWord N α)).trans_eq (modWordLength_abWord hα)
  · obtain ⟨h, hh, hlen⟩ := exists_mem_carrier_modWordLength_eq (ConjClasses.mk (abWord N α))
    have hconj : IsConj (abWord N α) h :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hh).symm
    have hrot := (isConj_iff_isRotated_cycReduce _ _).mp hconj
    have hlen_eq : (cycReduce (toModWord (abWord N α))).length =
        (cycReduce (toModWord h)).length := hrot.perm.length_eq
    have hle := (cycReduce_spec (toModWord h)).1
    rw [← hlen, modWordLength_eq_toModWord_length]
    have hab_len : (cycReduce (toModWord (abWord N α))).length = 2 * N := by
      rw [cycReduce_abWord hα, abBlockList_length, seqToList, List.length_ofFn]
    exact hab_len ▸ hlen_eq.trans_le hle

private lemma abBlockList_rotate_two_mul (es : List ℤ) :
    ∀ m : ℕ, (abBlockList es).rotate (2 * m) = abBlockList (es.rotate m)
  | 0 => by simp
  | m + 1 => by
    have htwo : ∀ l : List ℤ, (abBlockList l).rotate 2 = abBlockList (l.rotate 1) := fun l ↦ by
      cases l with
      | nil => rfl
      | cons s tl =>
        change (⟨false, syllableA⟩ :: ⟨true, syllableBExp s⟩ :: abBlockList tl).rotate (1 + 1) =
          abBlockList ((s :: tl).rotate (0 + 1))
        rw [List.rotate_cons_succ, List.cons_append, List.rotate_cons_succ, List.rotate_zero,
          List.rotate_cons_succ, List.rotate_zero, abBlockList_append]
        simp [abBlockList]
    rw [Nat.mul_succ, ← List.rotate_rotate, abBlockList_rotate_two_mul es m, htwo,
      List.rotate_rotate]

/-- For `1 ≤ N` and `α, β ∈ signSeqs N`, `abWord N α` and `abWord N β` are conjugate in
`PSL(2, ℤ)` if and only if `β = deltaShift k α` for some `k : ℤ`. -/
theorem isConj_abWord_iff {N : ℕ} (hN : 1 ≤ N) {α β : ZMod N → ℤ}
    (hα : α ∈ signSeqs N) (hβ : β ∈ signSeqs N) :
    IsConj (abWord N α) (abWord N β) ↔ ∃ k : ℤ, β = deltaShift k α := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨fun hconj ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ isConj_abWord_deltaShift N k α⟩
  obtain ⟨r, hr⟩ := (isConj_iff_isRotated_cycReduce _ _).mp hconj
  rw [cycReduce_abWord hα, cycReduce_abWord hβ] at hr
  have hdiv : 2 * (r / 2) + r % 2 = r := Nat.div_add_mod r 2
  rw [← hdiv, ← List.rotate_rotate, abBlockList_rotate_two_mul] at hr
  have hrem : r % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · exact h0
    · exfalso
      rw [h1] at hr
      have hne₁ : (seqToList N α).rotate (r / 2) ≠ [] := by
        simp [seqToList, Nat.ne_of_gt hN]
      have hne₂ : seqToList N β ≠ [] := by
        simp [seqToList, Nat.ne_of_gt hN]
      rcases h1_eq : (seqToList N α).rotate (r / 2) with _ | ⟨s₁, tl₁⟩
      · exact hne₁ h1_eq
      rcases h2_eq : seqToList N β with _ | ⟨s₂, tl₂⟩
      · exact hne₂ h2_eq
      rw [h1_eq, h2_eq] at hr
      change (⟨false, syllableA⟩ :: ⟨true, syllableBExp s₁⟩ :: abBlockList tl₁).rotate (0 + 1) =
        ⟨false, syllableA⟩ :: ⟨true, syllableBExp s₂⟩ :: abBlockList tl₂ at hr
      rw [List.rotate_cons_succ, List.rotate_zero, List.cons_append] at hr
      have hfst := congr_arg Sigma.fst (List.cons.inj hr).1
      exact Bool.false_ne_true hfst.symm
  rw [hrem, List.rotate_zero] at hr
  set m := r / 2
  have hpm_rot : ∀ s ∈ (seqToList N α).rotate m, s = 1 ∨ s = -1 := fun s hs ↦
    seqToList_mem_pm_one hα s (List.mem_rotate.mp hs)
  have hrot_eq : (seqToList N α).rotate m = seqToList N β :=
    abBlockList_inj hpm_rot (seqToList_mem_pm_one hβ) hr
  refine ⟨-(m : ℤ), ?_⟩
  ext i
  have hi : i.val < N := ZMod.val_lt i
  have hi' : i.val < ((seqToList N α).rotate m).length := by simpa [seqToList] using hi
  have hget := congr_arg (fun L : List ℤ ↦ L[i.val]?) hrot_eq
  rw [List.getElem?_eq_getElem hi', List.getElem_rotate] at hget
  simp only [seqToList, List.length_ofFn, List.getElem_ofFn, List.getElem?_ofFn, hi,
    ↓reduceDIte, Option.some.injEq, ZMod.natCast_zmod_val] at hget
  rw [← hget, deltaShift_apply]
  congr 1
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, Int.cast_neg, Int.cast_natCast,
    sub_neg_eq_add]

/-- Conjugate `(AB)`-words over `signSeqs` have equal block lengths `N = M`. -/
theorem isConj_abWord_length_eq {N M : ℕ} {α : ZMod N → ℤ} {β : ZMod M → ℤ}
    (hα : α ∈ signSeqs N) (hβ : β ∈ signSeqs M) (h : IsConj (abWord N α) (abWord M β)) :
    N = M := by
  have heq : conjWordLength (ConjClasses.mk (abWord N α)) =
      conjWordLength (ConjClasses.mk (abWord M β)) :=
    congr_arg conjWordLength (ConjClasses.mk_eq_mk_iff_isConj.mpr h)
  rw [conjWordLength_mk_abWord hα, conjWordLength_mk_abWord hβ] at heq
  omega

private lemma getLast?_cons_append_singleton {α : Type*} (a b : α) (mid : List α) :
    (a :: (mid ++ [b])).getLast? = some b := by
  change ((a :: mid) ++ [b]).getLast? = some b
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b [])]
  rfl

private lemma exists_abBlockList_of_false_true :
    ∀ (k : ℕ) (L : List (Σ b : Bool, modFactor b)), L.length = k → L ≠ [] →
      (∀ s ∈ L, s.2 ≠ 1) → (L.IsChain fun s t ↦ s.1 ≠ t.1) →
      (∀ a ∈ L.head?, a.1 = false) → (∀ b ∈ L.getLast?, b.1 = true) →
      ∃ es : List ℤ, es ≠ [] ∧ (∀ s ∈ es, s = 1 ∨ s = -1) ∧ L = abBlockList es := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro L hlen hne_nil hne1 hch hhead hlast
    rcases L with _ | ⟨x, rest⟩
    · exact absurd rfl hne_nil
    have hx1 : x.1 = false := hhead x rfl
    rcases x with ⟨bx, vx⟩
    dsimp at hx1
    subst hx1
    have hvx : vx = syllableA := modFactor_false_eq_of_ne_one (hne1 _ List.mem_cons_self)
    subst hvx
    rcases rest with _ | ⟨y, rest'⟩
    · exfalso
      exact Bool.false_ne_true (hlast ⟨false, syllableA⟩ rfl)
    have hy1 : y.1 = true := by
      have hne_xy := (List.isChain_cons_cons.mp hch).1
      cases hyb : y.1
      · exact absurd hyb.symm hne_xy
      · rfl
    rcases y with ⟨by_, vy⟩
    dsimp at hy1
    subst hy1
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ vy = syllableBExp s := by
      rcases modFactor_true_eq_of_ne_one (hne1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
        with rfl | rfl
      · exact ⟨1, Or.inl rfl, rfl⟩
      · exact ⟨-1, Or.inr rfl, rfl⟩
    rcases rest' with _ | ⟨z, rest''⟩
    · exact ⟨[s], List.cons_ne_nil _ _, fun t ht ↦ List.mem_singleton.mp ht ▸ hs, rfl⟩
    · have hz1 : z.1 = false := by
        have hne_yz := (List.isChain_cons_cons.mp hch.tail).1
        cases hzb : z.1
        · rfl
        · exact absurd hzb.symm hne_yz
      have hlt : (z :: rest'').length < k := by rw [← hlen]; simp
      have hne1' : ∀ u ∈ z :: rest'', u.2 ≠ 1 := fun u hu ↦
        hne1 u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
      have hlast' : ∀ b ∈ (z :: rest'').getLast?, b.1 = true := fun b hb ↦ by
        apply hlast b
        simpa using hb
      obtain ⟨tl, _, htl_pm, htl_eq⟩ := ih _ hlt (z :: rest'') rfl (List.cons_ne_nil _ _)
        hne1' hch.tail.tail (fun a ha ↦ by injection ha with ha; subst ha; exact hz1) hlast'
      exact ⟨s :: tl, List.cons_ne_nil _ _,
        fun t ht ↦ (List.mem_cons.mp ht).elim (· ▸ hs) (htl_pm t),
        by simp [abBlockList, htl_eq]⟩

private lemma exists_abWord_of_abBlockList {es : List ℤ} (hes_ne : es ≠ [])
    (hpm : ∀ s ∈ es, s = 1 ∨ s = -1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ α ∈ signSeqs N,
      modCoprodIEquiv.symm (((abBlockList es).map fun s ↦ Monoid.CoprodI.of s.2).prod) =
        abWord N α := by
  let N := es.length
  have hN : 1 ≤ N := List.length_pos_iff.mpr hes_ne
  have : NeZero N := ⟨by omega⟩
  let α : ZMod N → ℤ := fun i ↦ es[i.val]'(ZMod.val_lt i)
  have hα : α ∈ signSeqs N := mem_signSeqs_iff.mpr fun i ↦ hpm _ (List.getElem_mem _)
  have hseq : seqToList N α = es := by
    refine List.ext_getElem (by simp [seqToList, N]) fun j hj₁ hj₂ ↦ ?_
    simp only [seqToList, List.length_ofFn] at hj₁
    simp only [seqToList, List.getElem_ofFn, α, ZMod.val_natCast_of_lt hj₁]
  refine ⟨N, hN, α, hα, ?_⟩
  rw [← hseq, abBlockList_prod, MulEquiv.symm_apply_apply, seqToList, List.map_ofFn, abWord_def]
  rfl

/-- Every conjugacy class in `PSL(2, ℤ)` is either `[1]`, `[A]`, `[B]`, `[B⁻¹]`, or `[abWord N α]`
for some `N ≥ 1` and `α ∈ signSeqs N`. -/
theorem eq_or_exists_abWord_of_conjClasses (c : ConjClasses PSL(2, ℤ)) :
    c = 1 ∨ c = ConjClasses.mk modA ∨ c = ConjClasses.mk modB ∨ c = ConjClasses.mk modB⁻¹ ∨
      ∃ N : ℕ, 1 ≤ N ∧ ∃ α ∈ signSeqs N, c = ConjClasses.mk (abWord N α) := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  obtain ⟨_, hne1, hch, hcyc, _⟩ := cycReduce_spec (toModWord γ)
  have hmk : ConjClasses.mk γ =
      ConjClasses.mk
        (modCoprodIEquiv.symm
          (((cycReduce (toModWord γ)).map fun s ↦ Monoid.CoprodI.of s.2).prod)) :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_toModWord_cycReduce γ)
  set L := cycReduce (toModWord γ)
  rcases hL : L with _ | ⟨s, tl⟩
  · left
    rw [hmk, hL]
    simp
    rfl
  · rcases List.eq_nil_or_concat tl with rfl | ⟨mid, b, htl⟩
    · rw [hL] at hmk hne1
      rcases s with ⟨bs, vs⟩
      have hvs : vs ≠ 1 := hne1 _ (List.mem_singleton.mpr rfl)
      cases bs
      · right; left
        rw [hmk, modFactor_false_eq_of_ne_one hvs]
        simp only [List.map_singleton, List.prod_singleton]
        rw [← modCoprodIEquiv_modA, MulEquiv.symm_apply_apply]
      · rcases modFactor_true_eq_of_ne_one hvs with rfl | rfl
        · right; right; left
          rw [hmk]
          simp only [List.map_singleton, List.prod_singleton]
          rw [← modCoprodIEquiv_modB, MulEquiv.symm_apply_apply]
        · right; right; right; left
          rw [hmk]
          simp only [List.map_singleton, List.prod_singleton]
          rw [← modCoprodIEquiv_modB_inv, MulEquiv.symm_apply_apply]
    · right; right; right; right
      have habm : L = s :: (mid ++ [b]) := by rw [hL, htl, List.concat_eq_append]
      have hab : s.1 ≠ b.1 := hcyc s b mid habm
      rw [habm] at hmk hne1 hch
      cases ha1 : s.1
      · have hb1 : b.1 = true := by
          cases hbb : b.1
          · exact absurd (ha1.trans hbb.symm) hab
          · rfl
        obtain ⟨es, hes_ne, hpm, hes_eq⟩ := exists_abBlockList_of_false_true _
          (s :: (mid ++ [b])) rfl (List.cons_ne_nil _ _) hne1 hch
          (fun x hx ↦ by injection hx with hx; subst hx; exact ha1)
          (fun y hy ↦ by
            rw [getLast?_cons_append_singleton, Option.mem_some_iff] at hy
            subst hy; exact hb1)
        obtain ⟨N, hN, α, hα, hprod⟩ := exists_abWord_of_abBlockList hes_ne hpm
        exact ⟨N, hN, α, hα, by rw [hmk, hes_eq, hprod]⟩
      · have hb1 : b.1 = false := by
          cases hbb : b.1
          · rfl
          · exact absurd (ha1.trans hbb.symm) hab
        let L' := b :: (s :: mid)
        have hrot : List.IsRotated (s :: (mid ++ [b])) L' := by
          simpa [L'] using List.isRotated_concat b (s :: mid)
        have hmk' :
            ConjClasses.mk
              (modCoprodIEquiv.symm
                ((((s :: (mid ++ [b])).map fun u ↦ Monoid.CoprodI.of u.2).prod))) =
              ConjClasses.mk
                (modCoprodIEquiv.symm (((L'.map fun u ↦ Monoid.CoprodI.of u.2).prod))) :=
          ConjClasses.mk_eq_mk_iff_isConj.mpr
            (modCoprodIEquiv.symm.toMonoidHom.map_isConj (isConj_prod_of_isRotated hrot))
        have hne1' : ∀ u ∈ L', u.2 ≠ 1 := fun u hu ↦ hne1 u (hrot.symm.mem_iff.mp hu)
        have hch_am : (s :: mid).IsChain fun u v ↦ u.1 ≠ v.1 := by
          have h1 : ((s :: mid) ++ [b]).IsChain fun u v ↦ u.1 ≠ v.1 := by simpa using hch
          exact (List.isChain_append.mp h1).1
        have hch' : L'.IsChain fun u v ↦ u.1 ≠ v.1 :=
          List.isChain_cons_cons.mpr ⟨by rw [hb1, ha1]; exact Bool.false_ne_true, hch_am⟩
        have hlast' : ∀ y ∈ L'.getLast?, y.1 = true := by
          rcases List.eq_nil_or_concat mid with rfl | ⟨init, z, hz⟩
          · intro y hy
            simp only [L', List.getLast?_cons_cons, List.getLast?_singleton,
              Option.mem_def, Option.some.injEq] at hy
            subst hy; exact ha1
          · intro y hy
            have hzb : z.1 ≠ b.1 := by
              have ht := hch.tail
              rw [hz, List.concat_eq_append] at ht
              exact (List.isChain_append.mp ht).2.2 z (by simp) b (by simp)
            have hl' : L' = b :: (s :: init ++ [z]) := by simp [L', hz, List.concat_eq_append]
            rw [hl', getLast?_cons_append_singleton, Option.mem_some_iff] at hy
            subst hy
            cases hzz : z.1
            · exact absurd (hzz.trans hb1.symm) hzb
            · rfl
        obtain ⟨es, hes_ne, hpm, hes_eq⟩ := exists_abBlockList_of_false_true _ L' rfl
          (List.cons_ne_nil _ _) hne1' hch'
          (fun x hx ↦ by injection hx with hx; subst hx; exact hb1) hlast'
        obtain ⟨N, hN, α, hα, hprod⟩ := exists_abWord_of_abBlockList hes_ne hpm
        exact ⟨N, hN, α, hα, by rw [hmk, hmk', hes_eq, hprod]⟩

/-- Every hyperbolic conjugacy class in `PSL(2, ℤ)` is represented by `abWord N α` for some
`N ≥ 1` and `α ∈ signSeqs N`. -/
theorem exists_abWord_of_isHyperbolicClass {c : ConjClasses PSL(2, ℤ)}
    (hc : IsHyperbolicClass c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ α ∈ signSeqs N, c = ConjClasses.mk (abWord N α) := by
  rcases eq_or_exists_abWord_of_conjClasses c with rfl | rfl | rfl | rfl | hab
  · exact absurd ((isHyperbolicClass_mk 1).mp hc) not_isHyperbolicPSL_one
  · exact absurd ((isHyperbolicClass_mk modA).mp hc) not_isHyperbolicPSL_modA
  · exact absurd ((isHyperbolicClass_mk modB).mp hc) not_isHyperbolicPSL_modB
  · exact absurd ((isHyperbolicPSL_inv_iff modB).mp ((isHyperbolicClass_mk modB⁻¹).mp hc))
      not_isHyperbolicPSL_modB
  · exact hab

end Papers.arxiv_2602_19176
