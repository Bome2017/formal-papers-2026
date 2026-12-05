module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie Cailler, Noé Delorme, Sophie Tourret,
   "Challenging Benchmarks for Diagrammatic Equivalence of Circuits in TPTP and SMT-LIB",
   arXiv:2608.27087, https://arxiv.org/abs/2608.27087. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27087.PermutationCircuits

/-!
# Completeness of SPCE and PCE, and Incompleteness of Left-to-Right Interchange

Completeness, expressiveness, and decidability of the Permutation Circuit Equivalence (PCE,
Problem 2, `main.tex:306–308`) and Simplified Permutation Circuit Equivalence (SPCE, Problem 3,
`main.tex:337–339`) problems, their full equivalence on $n \ge 1$ wires, and a formal proof of
the Section 3.2.2 Remark (`main.tex:654–661`) on orienting `(inter)` left-to-right, for
Julie Cailler, Noé Delorme, and Sophie Tourret,
*Challenging Benchmarks for Diagrammatic Equivalence of Circuits in TPTP and SMT-LIB*
(`arXiv:2608.27087`).

## Main definitions

* `CoxEquiv`, `wordPerm`, `CoxEquiv.ofPerm`: Coxeter presentation of $S_{n+1}$ by adjacent
  transpositions and constructive normal-form word extraction.
* `PermL2R` and `braidLen3`: semi-oriented simplified coherence relation (all Figure 3 rules
  bidirectional except `(inter)` strictly left-to-right) and its $3$-wire monotone invariant.

## Main results

* `CoxEquiv.iff_wordPerm_eq`: completeness of the Coxeter presentation for `Equiv.Perm (Fin (n+1))`.
* `spce_complete`, `spce_surjective`, `instDecidablePermEquiv`: soundness, completeness,
  surjectivity (`main.tex:312`), and decidability of SPCE (Problem 3).
* `circ_zero_equiv_id`, `exists_perm_of_pce`, `pce_complete`, `pce_surjective`,
  `permEquiv_iff_circEquiv_toCirc`, `instDecidablePceEquiv`: soundness, completeness, surjectivity,
  full faithfulness of SPCE in PCE on $n \ge 1$ wires, and decidability of PCE (Problem 2).
* `braidLen3_mono_of_permL2R` and `not_permL2R_complete`: orienting `(inter)` strictly
  left-to-right is incomplete even on $3$-wire simplified permutation circuits (`main.tex:654–661`).
-/

public section

namespace Papers.arxiv_2608_27087

universe u

/-! ### Coxeter Presentation of $S_{n+1}$ and Normal-Form Completeness -/

/-- Coxeter equivalence on words of adjacent transpositions in $S_{n+1}$. -/
inductive CoxEquiv {n : ℕ} : List (Fin n) → List (Fin n) → Prop
  | refl (w : List (Fin n)) : CoxEquiv w w
  | symm {w₁ w₂ : List (Fin n)} : CoxEquiv w₁ w₂ → CoxEquiv w₂ w₁
  | trans {w₁ w₂ w₃ : List (Fin n)} : CoxEquiv w₁ w₂ → CoxEquiv w₂ w₃ → CoxEquiv w₁ w₃
  | append_congr {u₁ u₂ v₁ v₂ : List (Fin n)} :
      CoxEquiv u₁ u₂ → CoxEquiv v₁ v₂ → CoxEquiv (u₁ ++ v₁) (u₂ ++ v₂)
  | inv (i : Fin n) : CoxEquiv [i, i] []
  | braid (i : Fin n) (hi : i.val + 1 < n) :
      CoxEquiv [i, ⟨i.val + 1, hi⟩, i] [⟨i.val + 1, hi⟩, i, ⟨i.val + 1, hi⟩]
  | comm (i j : Fin n) (hij : i.val + 1 < j.val) : CoxEquiv [i, j] [j, i]

/-- Permutation induced by an adjacent-swap word in `Equiv.Perm (Fin (n + 1))`
(left-to-right diagrammatic composition). -/
def wordPerm (n : ℕ) : List (Fin n) → Equiv.Perm (Fin (n + 1))
  | [] => Equiv.refl _
  | i :: w => (Equiv.swap i.castSucc i.succ).trans (wordPerm n w)

/-- `Perm.toPerm` of `Perm.idPow r` is the identity permutation. -/
theorem Perm.toPerm_idPow (r : ℕ) :
    (Perm.idPow r).toPerm = Equiv.refl (Fin (r + 1)) := by
  induction r with
  | zero => rfl
  | succ r ihr =>
    ext x
    simp only [Perm.idPow_succ, Perm.toPerm_par, Perm.toPerm_id, ihr, parEquiv_val,
      Equiv.refl_apply]
    split_ifs <;> omega

/-- `Perm.toPerm` of `Perm.adjSwap n i` is the adjacent transposition
`Equiv.swap i.castSucc i.succ`. -/
theorem Perm.toPerm_adjSwap (n : ℕ) (i : Fin n) :
    (Perm.adjSwap n i).toPerm = Equiv.swap i.castSucc i.succ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero =>
      ext x
      have hi : i = ⟨0, by omega⟩ := by ext; omega
      subst hi
      rw [Perm.adjSwap_one, Perm.toPerm_swap, blockSwap_val]
      simp only [Equiv.swap_apply_def]
      match x with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp [Fin.ext_iff]
    | succ k =>
      by_cases hlast : i.val = k + 1
      · rw [Perm.adjSwap_succ_last k i hlast]
        ext x
        simp only [Perm.toPerm_par, Perm.toPerm_swap, Perm.toPerm_idPow, parEquiv_val,
          Equiv.refl_apply, Equiv.swap_apply_def]
        by_cases hx : x.val < k + 1
        · have hne1 : x ≠ i.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne2 : x ≠ i.succ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp only [hx, ↓reduceDIte, hne1, hne2, ↓reduceIte]
        · by_cases h1 : x = i.castSucc
          · subst h1
            simp only [show ¬ (i.castSucc.val < k + 1) by simp [hlast], ↓reduceDIte, ↓reduceIte]
            rw [blockSwap_val]
            simp only [Fin.val_castSucc, Fin.val_succ, hlast]
            split_ifs <;> omega
          · have h2 : x = i.succ := by
              ext
              have hlt := x.isLt
              have hne : x.val ≠ k + 1 := fun hv ↦ h1 (Fin.ext (by simp [hlast, hv]))
              simp [hlast]; omega
            subst h2
            simp only [show ¬ (i.succ.val < k + 1) by simp [hlast], ↓reduceDIte, ↓reduceIte, h1]
            rw [blockSwap_val]
            simp only [Fin.val_castSucc, Fin.val_succ, hlast]
            split_ifs <;> omega
      · rw [Perm.adjSwap_succ_ne k i hlast]
        ext x
        simp only [Perm.toPerm_par, Perm.toPerm_id, ih ⟨i.val, by omega⟩, parEquiv_val,
          Equiv.refl_apply, Equiv.swap_apply_def]
        by_cases hx : x.val < k + 2
        · simp only [hx, ↓reduceDIte]
          split_ifs <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega
        · have hne1 : x ≠ i.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne2 : x ≠ i.succ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp only [hx, ↓reduceDIte, hne1, hne2, ↓reduceIte]
          omega

/-- `Perm.toPerm` of `Perm.ofWord n w` agrees with `wordPerm n w`. -/
theorem Perm.toPerm_ofWord (n : ℕ) (w : List (Fin n)) :
    (Perm.ofWord n w).toPerm = wordPerm n w := by
  induction w with
  | nil => exact Perm.toPerm_idPow n
  | cons i w ih =>
    simp only [Perm.ofWord_cons, Perm.toPerm_seq, wordPerm, Perm.toPerm_adjSwap, ih]

/-- Every Coxeter equivalence lifts to a `PermEquiv` on `Perm.ofWord`. -/
theorem PermEquiv.of_coxEquiv {n : ℕ} {w₁ w₂ : List (Fin n)} (h : CoxEquiv w₁ w₂) :
    PermEquiv (Perm.ofWord n w₁) (Perm.ofWord n w₂) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | append_congr _ _ ih₁ ih₂ =>
    exact .trans (.symm (ofWord_append _ _ _))
      (.trans (.seq_congr ih₁ ih₂) (ofWord_append _ _ _))
  | inv i =>
    exact .trans (.seq_congr (.refl _) (seqid_right _)) (adjSwap_inv n i)
  | braid i hi =>
    exact .trans (.seq_congr (.refl _) (.seq_congr (.refl _) (seqid_right _)))
      (.trans (adjSwap_braid n i hi)
        (.symm (.seq_congr (.refl _) (.seq_congr (.refl _) (seqid_right _)))))
  | comm i j hij =>
    exact .trans (.seq_congr (.refl _) (seqid_right _))
      (.trans (adjSwap_comm n i j hij) (.symm (.seq_congr (.refl _) (seqid_right _))))

namespace CoxEquiv

/-- `wordPerm` respects concatenation of words. -/
theorem wordPerm_append (n : ℕ) (w₁ w₂ : List (Fin n)) :
    wordPerm n (w₁ ++ w₂) = (wordPerm n w₁).trans (wordPerm n w₂) := by
  induction w₁ with
  | nil => rfl
  | cons i w₁ ih =>
    simp only [List.cons_append, wordPerm, ih, Equiv.trans_assoc]

/-- Soundness of `CoxEquiv`: Coxeter-equivalent words induce the same permutation. -/
theorem wordPerm_eq {n : ℕ} {w₁ w₂ : List (Fin n)} (h : CoxEquiv w₁ w₂) :
    wordPerm n w₁ = wordPerm n w₂ := by
  rw [← Perm.toPerm_ofWord, ← Perm.toPerm_ofWord]
  exact PermEquiv.toPerm_eq (PermEquiv.of_coxEquiv h)

/-- Lifting a word from `Fin n` to `Fin (n + 1)` preserves `CoxEquiv`. -/
theorem map_castSucc {n : ℕ} {w₁ w₂ : List (Fin n)} (h : CoxEquiv w₁ w₂) :
    CoxEquiv (w₁.map Fin.castSucc) (w₂.map Fin.castSucc) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | append_congr _ _ ih₁ ih₂ =>
    simpa only [List.map_append] using .append_congr ih₁ ih₂
  | inv i => exact .inv i.castSucc
  | braid i hi =>
    have hhi : i.castSucc.val + 1 < n + 1 := Nat.lt_succ_of_lt hi
    have hEq : (⟨i.val + 1, hi⟩ : Fin n).castSucc = ⟨i.castSucc.val + 1, hhi⟩ := by
      ext; simp
    simpa only [List.map_cons, List.map_nil, hEq] using .braid i.castSucc hhi
  | comm i j hij =>
    exact .comm i.castSucc j.castSucc hij

/-- `wordPerm` of a lifted word fixes `Fin.last (n + 1)`. -/
theorem wordPerm_map_castSucc_last {n : ℕ} (w : List (Fin n)) :
    wordPerm (n + 1) (w.map Fin.castSucc) (Fin.last (n + 1)) = Fin.last (n + 1) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, wordPerm, Equiv.trans_apply]
    have hne1 : Fin.last (n + 1) ≠ i.castSucc.castSucc := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hne2 : Fin.last (n + 1) ≠ i.castSucc.succ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ih]

/-- `wordPerm` of a lifted word acts as `wordPerm n w` on `Fin.castSucc x`. -/
theorem wordPerm_map_castSucc_castSucc {n : ℕ} (w : List (Fin n)) (x : Fin (n + 1)) :
    wordPerm (n + 1) (w.map Fin.castSucc) x.castSucc = (wordPerm n w x).castSucc := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, wordPerm, Equiv.trans_apply]
    have hsw : Equiv.swap i.castSucc.castSucc i.castSucc.succ x.castSucc =
        (Equiv.swap i.castSucc i.succ x).castSucc := by
      by_cases h1 : x = i.castSucc
      · subst h1; simp
      · by_cases h2 : x = i.succ
        · subst h2
          have : i.succ.castSucc = i.castSucc.succ := by ext; simp
          rw [this, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · have h1' : x.castSucc ≠ i.castSucc.castSucc := by
            intro h; apply h1; exact Fin.castSucc_injective _ h
          have h2' : x.castSucc ≠ i.castSucc.succ := by
            intro h; apply h2; ext
            have hv := congrArg Fin.val h
            simp only [Fin.val_castSucc, Fin.val_succ] at hv
            exact hv
          rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hsw, ih]

/-- Descending tail word $[m - 1, m - 2, \dots, k]$ of length $m - k$ in `List (Fin n)`
for $k \le m \le n$. -/
def descRange (n : ℕ) : (m k : ℕ) → m ≤ n → List (Fin n)
  | 0, _, _ => []
  | m + 1, k, hm =>
    if k ≤ m then ⟨m, by omega⟩ :: descRange n m k (by omega) else []

/-- A descending range with equal endpoints is empty. -/
theorem descRange_self {n m : ℕ} (hm : m ≤ n) : descRange n m m hm = [] := by
  cases m with
  | zero => rfl
  | succ r => simp [descRange]

/-- Splitting a descending range at an intermediate point `k ≤ j ≤ m`. -/
theorem descRange_split {n m j k : ℕ} (hm : m ≤ n) (hj : j ≤ m) (hk : k ≤ j) :
    descRange n m k hm = descRange n m j hm ++ descRange n j k (by omega) := by
  induction m with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ m ih =>
    by_cases hjm : j ≤ m
    · simp only [descRange, show k ≤ m by omega, ↓reduceIte, hjm, List.cons_append]
      congr 1
      exact ih (by omega) hjm
    · have hjeq : j = m + 1 := by omega
      subst hjeq
      simp only [descRange, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte, List.nil_append]

/-- A generator strictly below `k - 1` commutes past `descRange n m k`. -/
theorem descRange_comm_lt {n m k : ℕ} (hm : m ≤ n) (i : Fin n) (hi : i.val + 1 < k) :
    CoxEquiv (descRange n m k hm ++ [i]) ([i] ++ descRange n m k hm) := by
  induction m with
  | zero => exact .refl _
  | succ m ih =>
    by_cases hkm : k ≤ m
    · simp only [descRange, hkm, ↓reduceIte, List.cons_append]
      have h1 : CoxEquiv (⟨m, by omega⟩ :: (descRange n m k (by omega) ++ [i]))
          (⟨m, by omega⟩ :: (i :: descRange n m k (by omega))) :=
        .append_congr (.refl [⟨m, by omega⟩]) (ih (by omega))
      have h2 : CoxEquiv ([⟨m, by omega⟩, i] ++ descRange n m k (by omega))
          ([i, ⟨m, by omega⟩] ++ descRange n m k (by omega)) :=
        .append_congr (.symm (.comm i ⟨m, by omega⟩ (by dsimp; omega))) (.refl _)
      exact .trans h1 h2
    · simp only [descRange, hkm, ↓reduceIte, List.nil_append, List.append_nil]
      exact .refl _

/-- A generator strictly above `m` commutes past `descRange n m k`. -/
theorem descRange_comm_gt {n m k : ℕ} (hm : m ≤ n) (i : Fin n) (hi : m < i.val) :
    CoxEquiv (descRange n m k hm ++ [i]) ([i] ++ descRange n m k hm) := by
  induction m with
  | zero => exact .refl _
  | succ m ih =>
    by_cases hkm : k ≤ m
    · simp only [descRange, hkm, ↓reduceIte, List.cons_append]
      have h1 : CoxEquiv (⟨m, by omega⟩ :: (descRange n m k (by omega) ++ [i]))
          (⟨m, by omega⟩ :: (i :: descRange n m k (by omega))) :=
        .append_congr (.refl [⟨m, by omega⟩]) (ih (by omega) (by omega))
      have h2 : CoxEquiv ([⟨m, by omega⟩, i] ++ descRange n m k (by omega))
          ([i, ⟨m, by omega⟩] ++ descRange n m k (by omega)) :=
        .append_congr (.comm ⟨m, by omega⟩ i (by dsimp; omega)) (.refl _)
      exact .trans h1 h2
    · simp only [descRange, hkm, ↓reduceIte, List.nil_append, List.append_nil]
      exact .refl _

/-- Appending `k - 1` extends `descRange n m k` by one element. -/
theorem descRange_append_pred {n m k : ℕ} (hm : m ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m) :
    descRange n m k hm ++ [⟨k - 1, by omega⟩] = descRange n m (k - 1) hm := by
  have hsplit := descRange_split (n := n) (m := m) (j := k) (k := k - 1) hm hkm (by omega)
  rw [hsplit]
  congr 1
  cases k with
  | zero => omega
  | succ r =>
    simp only [Nat.add_sub_cancel, descRange, le_refl, ↓reduceIte, descRange_self]

/-- Coset representative moving `Fin.last n` to `k : Fin (n + 1)` via descending swaps. -/
def cosetTail (n : ℕ) (k : Fin (n + 1)) : List (Fin n) :=
  descRange n n k.val (le_refl n)

/-- `wordPerm n (cosetTail n k)` sends `Fin.last n` to `k`. -/
theorem wordPerm_cosetTail_last (n : ℕ) (k : Fin (n + 1)) :
    wordPerm n (cosetTail n k) (Fin.last n) = k := by
  suffices ∀ (m : ℕ) (hm : m ≤ n) (hkm : k.val ≤ m),
      wordPerm n (descRange n m k.val hm) ⟨m, by omega⟩ = k from
    this n (le_refl n) (Nat.le_of_lt_succ k.isLt)
  intro m hm hkm
  induction m with
  | zero =>
    ext
    simp only [descRange, wordPerm, Equiv.refl_apply]
    omega
  | succ m ih =>
    by_cases hk : k.val ≤ m
    · simp only [descRange, hk, ↓reduceIte, wordPerm, Equiv.trans_apply]
      have h1 : (⟨m + 1, by omega⟩ : Fin (n + 1)) = (⟨m, by omega⟩ : Fin n).succ := by ext; rfl
      have h2 : (⟨m, by omega⟩ : Fin n).castSucc = ⟨m, by omega⟩ := by ext; rfl
      rw [h1, Equiv.swap_apply_right, h2]
      exact ih (by omega) hk
    · have hkeq : k.val = m + 1 := by omega
      simp only [descRange, hk, ↓reduceIte, wordPerm, Equiv.refl_apply]
      ext; exact hkeq.symm

/-- Key four-case Coxeter absorption lemma: right-multiplying `cosetTail (n + 1) k` by any
generator `i : Fin (n + 1)` either updates `k` or pushes a generator left into `Fin n`. -/
theorem cosetTail_append_singleton (n : ℕ) (k : Fin (n + 2)) (i : Fin (n + 1)) :
    (∃ k' : Fin (n + 2), CoxEquiv (cosetTail (n + 1) k ++ [i]) (cosetTail (n + 1) k')) ∨
    (∃ j : Fin n,
      CoxEquiv (cosetTail (n + 1) k ++ [i]) ([j.castSucc] ++ cosetTail (n + 1) k)) := by
  by_cases h1 : i.val + 1 < k.val
  · right
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    exact descRange_comm_lt (le_refl (n + 1)) i h1
  · by_cases h2 : i.val + 1 = k.val
    · left
      let k' : Fin (n + 2) := ⟨k.val - 1, by omega⟩
      refine ⟨k', ?_⟩
      have hi : i = ⟨k.val - 1, by omega⟩ := by ext; dsimp; omega
      have hlist : cosetTail (n + 1) k ++ [i] = cosetTail (n + 1) k' := by
        rw [hi]
        exact descRange_append_pred (le_refl (n + 1)) (by omega) (by omega)
      rw [hlist]
      exact .refl _
    · by_cases h3 : i.val = k.val
      · left
        let k' : Fin (n + 2) := ⟨k.val + 1, by omega⟩
        refine ⟨k', ?_⟩
        unfold cosetTail
        have hsp := descRange_split (n := n + 1) (m := n + 1) (j := k.val + 1) (k := k.val)
          (le_refl _) (by omega) (by omega)
        rw [hsp]
        have htail : descRange (n + 1) (k.val + 1) k.val (by omega) = [i] := by
          simp only [descRange, le_refl, ↓reduceIte, descRange_self]
          congr 1; ext; exact h3.symm
        rw [htail, List.append_assoc]
        have hpair : ([i] ++ [i] : List (Fin (n + 1))) = [i, i] := rfl
        rw [hpair]
        simpa only [List.append_nil] using
          CoxEquiv.append_congr (.refl (descRange (n + 1) (n + 1) (k.val + 1) (le_refl _)))
            (.inv i)
      · right
        have hgt : k.val < i.val := by omega
        let j : Fin n := ⟨i.val - 1, by omega⟩
        refine ⟨j, ?_⟩
        unfold cosetTail
        have hsp1 := descRange_split (n := n + 1) (m := n + 1) (j := i.val + 1) (k := k.val)
          (le_refl _) (by omega) (by omega)
        have hsp2 := descRange_split (n := n + 1) (m := i.val + 1) (j := i.val - 1) (k := k.val)
          (by omega) (by omega) (by omega)
        have hmid : descRange (n + 1) (i.val + 1) (i.val - 1) (by omega) = [i, j.castSucc] := by
          obtain ⟨r, hr⟩ : ∃ r, i.val = r + 1 := ⟨i.val - 1, by omega⟩
          have hr1 : i.val + 1 = r + 2 := by omega
          have hr2 : i.val - 1 = r := by omega
          have hstep : ∀ (a b : ℕ) (ha : a = r + 2) (hb : b = r) (hle : a ≤ n + 1),
              descRange (n + 1) a b hle = [⟨r + 1, by omega⟩, ⟨r, by omega⟩] := by
            intro a b ha hb hle
            subst ha; subst hb
            simp only [descRange, show b ≤ b + 1 by omega, le_refl, ↓reduceIte, descRange_self]
          rw [hstep _ _ hr1 hr2 (by omega)]
          congr 1
          · ext; exact hr.symm
          · congr 1; ext; simp [j, hr]
        let A := descRange (n + 1) (n + 1) (i.val + 1) (le_refl _)
        let B := descRange (n + 1) (i.val - 1) k.val (by omega)
        have hdecomp : descRange (n + 1) (n + 1) k.val (le_refl _) =
            A ++ ([i, j.castSucc] ++ B) := by
          rw [hsp1, hsp2, hmid]
        rw [hdecomp]
        have hc1 : CoxEquiv (B ++ [i]) ([i] ++ B) :=
          descRange_comm_gt (by omega) i (by omega)
        have hbr : CoxEquiv [j.castSucc, i, j.castSucc] [i, j.castSucc, i] := by
          have hltj : j.castSucc.val + 1 < n + 1 := by simp [j]; omega
          have hiEq : (⟨j.castSucc.val + 1, hltj⟩ : Fin (n + 1)) = i := by
            ext; simp [j]; omega
          simpa only [hiEq] using CoxEquiv.braid j.castSucc hltj
        have hc2 : CoxEquiv (A ++ [j.castSucc]) ([j.castSucc] ++ A) :=
          descRange_comm_lt (le_refl _) j.castSucc (by simp [j]; omega)
        have s1 : CoxEquiv ((A ++ ([i, j.castSucc] ++ B)) ++ [i])
            (A ++ ([i, j.castSucc] ++ (B ++ [i]))) := by
          simp only [List.append_assoc]; exact .refl _
        have s2 : CoxEquiv (A ++ ([i, j.castSucc] ++ (B ++ [i])))
            (A ++ ([i, j.castSucc] ++ ([i] ++ B))) :=
          .append_congr (.refl _) (.append_congr (.refl _) hc1)
        have s3 : CoxEquiv (A ++ ([i, j.castSucc] ++ ([i] ++ B)))
            (A ++ (([i, j.castSucc, i]) ++ B)) := by
          simp only [List.cons_append, List.nil_append]; exact .refl _
        have s4 : CoxEquiv (A ++ (([i, j.castSucc, i]) ++ B))
            (A ++ (([j.castSucc, i, j.castSucc]) ++ B)) :=
          .append_congr (.refl _) (.append_congr (.symm hbr) (.refl _))
        have s5 : CoxEquiv (A ++ (([j.castSucc, i, j.castSucc]) ++ B))
            ((A ++ [j.castSucc]) ++ ([i, j.castSucc] ++ B)) := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]; exact .refl _
        have s6 : CoxEquiv ((A ++ [j.castSucc]) ++ ([i, j.castSucc] ++ B))
            (([j.castSucc] ++ A) ++ ([i, j.castSucc] ++ B)) :=
          .append_congr hc2 (.refl _)
        have s7 : CoxEquiv (([j.castSucc] ++ A) ++ ([i, j.castSucc] ++ B))
            ([j.castSucc] ++ (A ++ ([i, j.castSucc] ++ B))) := by
          simp only [List.append_assoc]; exact .refl _
        exact .trans s1 (.trans s2 (.trans s3 (.trans s4 (.trans s5 (.trans s6 s7)))))

private theorem exists_split_coset_acc (n : ℕ) (w : List (Fin (n + 1))) :
    ∀ (u : List (Fin n)) (k : Fin (n + 2)),
      ∃ (u' : List (Fin n)) (k' : Fin (n + 2)),
        CoxEquiv ((u.map Fin.castSucc ++ cosetTail (n + 1) k) ++ w)
          (u'.map Fin.castSucc ++ cosetTail (n + 1) k') := by
  induction w with
  | nil =>
    intro u k
    refine ⟨u, k, ?_⟩
    simp only [List.append_nil]
    exact .refl _
  | cons i w ih =>
    intro u k
    rcases cosetTail_append_singleton n k i with ⟨k₁, hk₁⟩ | ⟨j, hj⟩
    · obtain ⟨u', k', hrec⟩ := ih u k₁
      refine ⟨u', k', ?_⟩
      have s1 : CoxEquiv ((u.map Fin.castSucc ++ cosetTail (n + 1) k) ++ (i :: w))
          ((u.map Fin.castSucc ++ (cosetTail (n + 1) k ++ [i])) ++ w) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]; exact .refl _
      have s2 : CoxEquiv ((u.map Fin.castSucc ++ (cosetTail (n + 1) k ++ [i])) ++ w)
          ((u.map Fin.castSucc ++ cosetTail (n + 1) k₁) ++ w) :=
        .append_congr (.append_congr (.refl _) hk₁) (.refl _)
      exact .trans s1 (.trans s2 hrec)
    · obtain ⟨u', k', hrec⟩ := ih (u ++ [j]) k
      refine ⟨u', k', ?_⟩
      have s1 : CoxEquiv ((u.map Fin.castSucc ++ cosetTail (n + 1) k) ++ (i :: w))
          ((u.map Fin.castSucc ++ (cosetTail (n + 1) k ++ [i])) ++ w) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]; exact .refl _
      have s2 : CoxEquiv ((u.map Fin.castSucc ++ (cosetTail (n + 1) k ++ [i])) ++ w)
          ((u.map Fin.castSucc ++ ([j.castSucc] ++ cosetTail (n + 1) k)) ++ w) :=
        .append_congr (.append_congr (.refl _) hj) (.refl _)
      have hrew : u.map Fin.castSucc ++ ([j.castSucc] ++ cosetTail (n + 1) k) =
          (u ++ [j]).map Fin.castSucc ++ cosetTail (n + 1) k := by
        simp [List.append_assoc]
      rw [hrew] at s2
      exact .trans s1 (.trans s2 hrec)

/-- Every word in `List (Fin (n + 1))` splits modulo `CoxEquiv` into a lifted word on `Fin n`
followed by a `cosetTail`. -/
theorem exists_split_coset (n : ℕ) (w : List (Fin (n + 1))) :
    ∃ (w' : List (Fin n)) (k : Fin (n + 2)),
      CoxEquiv w (w'.map Fin.castSucc ++ cosetTail (n + 1) k) := by
  obtain ⟨u', k', h⟩ := exists_split_coset_acc n w [] (Fin.last (n + 1))
  have hempty : cosetTail (n + 1) (Fin.last (n + 1)) = [] := descRange_self (le_refl (n + 1))
  simp only [List.map_nil, hempty, List.nil_append] at h
  exact ⟨u', k', h⟩

/-- Completeness of the Coxeter presentation: two words are `CoxEquiv` iff they induce the same
permutation in `Equiv.Perm (Fin (n + 1))`. -/
theorem iff_wordPerm_eq {n : ℕ} {w₁ w₂ : List (Fin n)} :
    CoxEquiv w₁ w₂ ↔ wordPerm n w₁ = wordPerm n w₂ := by
  constructor
  · exact wordPerm_eq
  · induction n with
    | zero =>
      intro _
      cases w₁ with
      | nil =>
        cases w₂ with
        | nil => exact .refl []
        | cons i _ => exact Fin.elim0 i
      | cons i _ => exact Fin.elim0 i
    | succ m ih =>
      intro heq
      obtain ⟨u₁, k₁, h₁⟩ := exists_split_coset m w₁
      obtain ⟨u₂, k₂, h₂⟩ := exists_split_coset m w₂
      have hp₁ := wordPerm_eq h₁
      have hp₂ := wordPerm_eq h₂
      have hk : k₁ = k₂ := by
        have hv1 : wordPerm (m + 1) w₁ (Fin.last (m + 1)) = k₁ := by
          rw [hp₁, wordPerm_append, Equiv.trans_apply, wordPerm_map_castSucc_last,
            wordPerm_cosetTail_last]
        have hv2 : wordPerm (m + 1) w₂ (Fin.last (m + 1)) = k₂ := by
          rw [hp₂, wordPerm_append, Equiv.trans_apply, wordPerm_map_castSucc_last,
            wordPerm_cosetTail_last]
        rw [← hv1, ← hv2, heq]
      subst hk
      have hu : wordPerm m u₁ = wordPerm m u₂ := by
        ext x
        have hfull : (wordPerm (m + 1) (u₁.map Fin.castSucc)).trans
            (wordPerm (m + 1) (cosetTail (m + 1) k₁)) =
            (wordPerm (m + 1) (u₂.map Fin.castSucc)).trans
            (wordPerm (m + 1) (cosetTail (m + 1) k₁)) := by
          rw [← wordPerm_append, ← wordPerm_append, ← hp₁, ← hp₂, heq]
        have hcancel : wordPerm (m + 1) (u₁.map Fin.castSucc) =
            wordPerm (m + 1) (u₂.map Fin.castSucc) := by
          apply Equiv.ext
          intro y
          have hxy := Equiv.congr_fun hfull y
          simp only [Equiv.trans_apply] at hxy
          exact (wordPerm (m + 1) (cosetTail (m + 1) k₁)).injective hxy
        have hfx := Equiv.congr_fun hcancel x.castSucc
        rw [wordPerm_map_castSucc_castSucc, wordPerm_map_castSucc_castSucc] at hfx
        exact congrArg Fin.val (Fin.castSucc_injective _ hfx)
      have hcu : CoxEquiv u₁ u₂ := ih hu
      exact .trans h₁ (.trans (.append_congr (map_castSucc hcu) (.refl _)) (.symm h₂))

/-- Constructive word representing any permutation $\pi \in S_{n+1}$. -/
def ofPerm : (n : ℕ) → Equiv.Perm (Fin (n + 1)) → List (Fin n)
  | 0, _ => []
  | m + 1, π =>
    let k := π (Fin.last (m + 1))
    let c := wordPerm (m + 1) (cosetTail (m + 1) k)
    let τ := π.trans c.symm
    have hfix : τ (Fin.last (m + 1)) = Fin.last (m + 1) := by
      change c.symm k = Fin.last (m + 1)
      have hck : c (Fin.last (m + 1)) = k := wordPerm_cosetTail_last (m + 1) k
      rw [← hck, Equiv.symm_apply_apply]
    have hfix' : τ.symm (Fin.last (m + 1)) = Fin.last (m + 1) := by
      have := congrArg τ.symm hfix
      simpa only [Equiv.symm_apply_apply] using this.symm
    let π' : Equiv.Perm (Fin (m + 1)) :=
      { toFun := fun x ↦
          ⟨(τ x.castSucc).val, by
            have hlt := (τ x.castSucc).isLt
            have hne : τ x.castSucc ≠ Fin.last (m + 1) := by
              rw [← hfix]
              intro heq
              have := τ.injective heq
              have hval := congrArg Fin.val this
              simp at hval
              omega
            have : (τ x.castSucc).val ≠ m + 1 := fun hv ↦ hne (Fin.ext hv)
            omega⟩
        invFun := fun y ↦
          ⟨(τ.symm y.castSucc).val, by
            have hlt := (τ.symm y.castSucc).isLt
            have hne : τ.symm y.castSucc ≠ Fin.last (m + 1) := by
              rw [← hfix']
              intro heq
              have := τ.symm.injective heq
              have hval := congrArg Fin.val this
              simp at hval
              omega
            have : (τ.symm y.castSucc).val ≠ m + 1 := fun hv ↦ hne (Fin.ext hv)
            omega⟩
        left_inv := fun x ↦ by
          ext; dsimp
          rw [Equiv.symm_apply_apply]
          rfl
        right_inv := fun y ↦ by
          ext; dsimp
          rw [Equiv.apply_symm_apply]
          rfl }
    (ofPerm m π').map Fin.castSucc ++ cosetTail (m + 1) k

/-- `ofPerm n π` realizes the permutation `π`. -/
theorem wordPerm_ofPerm (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    wordPerm n (ofPerm n π) = π := by
  induction n with
  | zero =>
    ext x
    have hx : x.val = 0 := by omega
    have hpx : (π x).val = 0 := by omega
    simp only [ofPerm, wordPerm, Equiv.refl_apply]
    omega
  | succ m ih =>
    unfold ofPerm
    dsimp only
    rw [wordPerm_append]
    ext x
    simp only [Equiv.trans_apply]
    by_cases hx : x = Fin.last (m + 1)
    · subst hx
      rw [wordPerm_map_castSucc_last, wordPerm_cosetTail_last]
    · have hlt : x.val < m + 1 := by
        have := x.isLt
        have hne : x.val ≠ m + 1 := fun h ↦ hx (Fin.ext h)
        omega
      have hx' : x = (⟨x.val, hlt⟩ : Fin (m + 1)).castSucc := by ext; rfl
      rw [hx', wordPerm_map_castSucc_castSucc, ih]
      simp only [Equiv.coe_fn_mk]
      have hcast : ∀ (v : Fin (m + 2)) (hv : v.val < m + 1),
          (⟨v.val, hv⟩ : Fin (m + 1)).castSucc = v := fun _ _ ↦ Fin.ext rfl
      rw [hcast]
      simp only [Equiv.apply_symm_apply]

end CoxEquiv

/-! ### Completeness, Surjectivity, and Decidability of SPCE and PCE -/

/-- Computable decidable equality on `Equiv.Perm (Fin n)`. -/
@[expose]
def finPermDecEq {n : ℕ} (e₁ e₂ : Equiv.Perm (Fin n)) : Decidable (e₁ = e₂) :=
  decidable_of_iff (∀ i : Fin n, e₁ i = e₂ i) ⟨fun h ↦ Equiv.ext h, fun h i ↦ congrArg (· i) h⟩

/-- Soundness and completeness of SPCE (Problem 3, `main.tex:337–339`): two simplified permutation
circuits on $n$ wires are equivalent modulo Figure 3 iff they induce the same permutation in
`Equiv.Perm (Fin n)`. -/
theorem spce_complete {n : ℕ} (c₁ c₂ : Perm n) :
    PermEquiv c₁ c₂ ↔ c₁.toPerm = c₂.toPerm := by
  constructor
  · exact PermEquiv.toPerm_eq
  · intro hperm
    have hpos := c₁.pos
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨w₁, hw₁⟩ := PermEquiv.exists_word c₁
    obtain ⟨w₂, hw₂⟩ := PermEquiv.exists_word c₂
    have hwp : wordPerm m w₁ = wordPerm m w₂ := by
      rw [← Perm.toPerm_ofWord, ← Perm.toPerm_ofWord,
        ← PermEquiv.toPerm_eq hw₁, ← PermEquiv.toPerm_eq hw₂, hperm]
    exact .trans hw₁ (.trans (.of_coxEquiv (CoxEquiv.iff_wordPerm_eq.mpr hwp)) (.symm hw₂))

/-- Expressiveness / surjectivity of SPCE (`main.tex:312`): every permutation on $n + 1$ wires
is represented by a simplified permutation circuit in $\mathbf{Perm}(n + 1)$. -/
theorem spce_surjective (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    ∃ c : Perm (n + 1), c.toPerm = π :=
  ⟨Perm.ofWord n (CoxEquiv.ofPerm n π), by
    rw [Perm.toPerm_ofWord, CoxEquiv.wordPerm_ofPerm]⟩

/-- Decidability of the SPCE decision problem (Problem 3, `main.tex:337–339`). -/
instance instDecidablePermEquiv {n₁ n₂ : ℕ} (c₁ : Perm n₁) (c₂ : Perm n₂) :
    Decidable (PermEquiv c₁ c₂) :=
  if h : n₁ = n₂ then
    by
      subst h
      exact match finPermDecEq c₁.toPerm c₂.toPerm with
        | isTrue hp => isTrue ((spce_complete c₁ c₂).mpr hp)
        | isFalse hp => isFalse fun h' ↦ hp ((spce_complete c₁ c₂).mp h')
  else
    isFalse fun heq ↦ h heq.size_eq

/-- Every $0$-wire generator-free circuit is equivalent to $\mathrm{id}_0$. -/
theorem circ_zero_equiv_id (c : Circ emptySignature.{u} 0 0) :
    CircEquiv c (Circ.id 0) := by
  suffices ∀ {n m : ℕ} (c : Circ emptySignature.{u} n m), n = 0 → CircEquiv c (Circ.id 0) from
    this c rfl
  intro n m c hn
  induction c with
  | gen g => exact PEmpty.elim g
  | id k => subst hn; exact .refl _
  | swap a b =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    exact .symid_right 0
  | seq c₁ c₂ h ih₁ ih₂ =>
    have hdom := pce_dom_eq_cod c₁
    exact .trans (.seq_congr h rfl (ih₁ hn) (ih₂ (by omega))) (.seqid_left _)
  | par c₁ c₂ ih₁ ih₂ =>
    exact .trans (.par_congr (ih₁ (by omega)) (ih₂ (by omega))) (.parid_right _)

private theorem circ_id_equiv_idPow (k : ℕ) :
    CircEquiv (Circ.id (S := emptySignature.{u}) (k + 1))
      ((Perm.idPow k).toCirc.{u}) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    exact .trans (.symm (.sum (k + 1) 1)) (.par_congr ih (.refl _))

private theorem exists_perm_of_swap (a b : ℕ) (hab : 1 ≤ a + b) :
    ∃ p : Perm (a + b), CircEquiv (Circ.swap (S := emptySignature.{u}) a b)
      (p.toCirc.{u}) := by
  suffices ∀ (s a b : ℕ), a + b = s → 1 ≤ s →
      ∃ p : Perm (a + b), CircEquiv (Circ.swap (S := emptySignature.{u}) a b) (p.toCirc.{u}) from
    this (a + b) a b rfl hab
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hsum hs
    cases a with
    | zero =>
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      refine ⟨(Perm.idPow k).cast (by omega), ?_⟩
      exact .trans (.symid_left (k + 1))
        (.trans (circ_id_equiv_idPow k) (.symm (PermEquiv.toCirc (PermEquiv.cast_left _ _))))
    | succ a' =>
      cases b with
      | zero =>
        refine ⟨(Perm.idPow a').cast (by omega), ?_⟩
        exact .trans (.symid_right (a' + 1))
          (.trans (circ_id_equiv_idPow a') (.symm (PermEquiv.toCirc (PermEquiv.cast_left _ _))))
      | succ b' =>
        cases a' with
        | zero =>
          cases b' with
          | zero => exact ⟨.swap, .refl _⟩
          | succ b'' =>
            have hhex := CircEquiv.sym_hexagon_right emptySignature.{u} 1 1 (b'' + 1)
            obtain ⟨p₁, hp₁⟩ := ih (1 + (b'' + 1)) (by omega) 1 (b'' + 1) rfl (by omega)
            let lhs : Perm (1 + (b'' + 2)) :=
              (Perm.par Perm.swap (Perm.idPow b'')).cast (by omega)
            let rhs : Perm (1 + (b'' + 2)) :=
              (Perm.par Perm.id p₁).cast (by omega)
            refine ⟨Perm.seq lhs rhs, ?_⟩
            have hL : CircEquiv
                (Circ.par (Circ.swap (S := emptySignature.{u}) 1 1) (Circ.id (b'' + 1)))
                (lhs.toCirc.{u}) :=
              .trans (.par_congr (.refl _) (circ_id_equiv_idPow b''))
                (.symm (PermEquiv.toCirc (PermEquiv.cast_left _ _)))
            have hR : CircEquiv
                (Circ.par (Circ.id (S := emptySignature.{u}) 1) (Circ.swap 1 (b'' + 1)))
                (rhs.toCirc.{u}) :=
              .trans (.par_congr (.refl _) hp₁)
                (.symm (PermEquiv.toCirc (PermEquiv.cast_left _ _)))
            have hsw : CircEquiv (Circ.swap (S := emptySignature.{u}) 1 (b'' + 1 + 1))
                (Circ.swap 1 (1 + (b'' + 1))) := by
              have heq : b'' + 1 + 1 = 1 + (b'' + 1) := by omega
              exact heq ▸ .refl _
            exact .trans hsw (.trans hhex (.seq_congr (by omega) rfl hL hR))
        | succ a'' =>
          have hhex := CircEquiv.sym_hexagon_left emptySignature.{u} 1 (a'' + 1) (b' + 1)
          obtain ⟨p₁, hp₁⟩ := ih ((a'' + 1) + (b' + 1)) (by omega) (a'' + 1) (b' + 1) rfl (by omega)
          obtain ⟨p₂, hp₂⟩ := ih (1 + (b' + 1)) (by omega) 1 (b' + 1) rfl (by omega)
          let lhs : Perm ((a'' + 2) + (b' + 1)) := (Perm.par Perm.id p₁).cast (by omega)
          let rhs : Perm ((a'' + 2) + (b' + 1)) :=
            (Perm.par p₂ (Perm.idPow a'')).cast (by omega)
          refine ⟨Perm.seq lhs rhs, ?_⟩
          have hL : CircEquiv
              (Circ.par (Circ.id (S := emptySignature.{u}) 1) (Circ.swap (a'' + 1) (b' + 1)))
              (lhs.toCirc.{u}) :=
            .trans (.par_congr (.refl _) hp₁)
              (.symm (PermEquiv.toCirc (PermEquiv.cast_left _ _)))
          have hR : CircEquiv
              (Circ.par (Circ.swap (S := emptySignature.{u}) 1 (b' + 1)) (Circ.id (a'' + 1)))
              (rhs.toCirc.{u}) :=
            .trans (.par_congr hp₂ (circ_id_equiv_idPow a''))
              (.symm (PermEquiv.toCirc (PermEquiv.cast_left _ _)))
          have hsw : CircEquiv (Circ.swap (S := emptySignature.{u}) (a'' + 1 + 1) (b' + 1))
              (Circ.swap (1 + (a'' + 1)) (b' + 1)) := by
            have heq : a'' + 1 + 1 = 1 + (a'' + 1) := by omega
            exact heq ▸ .refl _
          exact .trans hsw (.trans hhex (.seq_congr (by omega) rfl hL hR))

/-- Every non-empty generator-free circuit (`1 ≤ n`) is diagrammatically equivalent to the
embedding of a simplified permutation circuit in $\mathbf{Perm}(n)$ (`main.tex:312`). -/
theorem exists_perm_of_pce {n : ℕ} (hn : 1 ≤ n) (c : Circ emptySignature.{u} n n) :
    ∃ p : Perm n, CircEquiv c (p.toCirc.{u}) := by
  suffices ∀ {a b : ℕ} (c : Circ emptySignature.{u} a b) (ha : 1 ≤ a),
      ∃ p : Perm a, CircEquiv c (p.toCirc.{u}) from
    this c hn
  intro a b c ha
  induction c with
  | gen g => exact PEmpty.elim g
  | id k =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact ⟨Perm.idPow m, circ_id_equiv_idPow m⟩
  | swap a b => exact exists_perm_of_swap a b ha
  | @seq n₁ m₁ n₂ m₂ c₁ c₂ h ih₁ ih₂ =>
    have h1 := pce_dom_eq_cod c₁
    have h2 := pce_dom_eq_cod c₂
    obtain ⟨p₁, hp₁⟩ := ih₁ ha
    obtain ⟨p₂, hp₂⟩ := ih₂ (by omega)
    have heq : n₁ = n₂ := by omega
    refine ⟨Perm.seq p₁ (p₂.cast heq.symm), ?_⟩
    exact .seq_congr h rfl hp₁
      (.trans hp₂ (.symm (PermEquiv.toCirc (PermEquiv.cast_left heq.symm p₂))))
  | @par n₁ m₁ n₂ m₂ c₁ c₂ ih₁ ih₂ =>
    have h1 := pce_dom_eq_cod c₁
    have h2 := pce_dom_eq_cod c₂
    by_cases hz₁ : n₁ = 0
    · subst hz₁
      subst h1
      obtain ⟨p₂, hp₂⟩ := ih₂ (by omega)
      refine ⟨p₂.cast (by omega), ?_⟩
      exact .trans (.par_congr (circ_zero_equiv_id c₁) (.refl _))
        (.trans (.parid_left c₂)
          (.trans hp₂ (.symm (PermEquiv.toCirc (PermEquiv.cast_left _ p₂)))))
    · by_cases hz₂ : n₂ = 0
      · subst hz₂
        subst h2
        obtain ⟨p₁, hp₁⟩ := ih₁ (by omega)
        refine ⟨p₁.cast (by omega), ?_⟩
        exact .trans (.par_congr (.refl _) (circ_zero_equiv_id c₂))
          (.trans (.parid_right c₁)
            (.trans hp₁ (.symm (PermEquiv.toCirc (PermEquiv.cast_left _ p₁)))))
      · obtain ⟨p₁, hp₁⟩ := ih₁ (by omega)
        obtain ⟨p₂, hp₂⟩ := ih₂ (by omega)
        exact ⟨Perm.par p₁ p₂, .par_congr hp₁ hp₂⟩

/-- Soundness and completeness of PCE (Problem 2, `main.tex:306–308`): two generator-free circuits
on $n$ wires are diagrammatically equivalent iff they define the same permutation in
`Equiv.Perm (Fin n)`. -/
theorem pce_complete {n : ℕ} (c₁ c₂ : Circ emptySignature.{u} n n) :
    CircEquiv c₁ c₂ ↔ pcePerm c₁ = pcePerm c₂ := by
  constructor
  · exact pcePerm_of_circEquiv
  · intro hperm
    cases n with
    | zero => exact .trans (circ_zero_equiv_id c₁) (.symm (circ_zero_equiv_id c₂))
    | succ m =>
      obtain ⟨p₁, hp₁⟩ := exists_perm_of_pce (by omega) c₁
      obtain ⟨p₂, hp₂⟩ := exists_perm_of_pce (by omega) c₂
      have hp : p₁.toPerm = p₂.toPerm := by
        rw [← p₁.pcePerm_toCirc.{u}, ← p₂.pcePerm_toCirc.{u},
          ← pcePerm_of_circEquiv hp₁, ← pcePerm_of_circEquiv hp₂, hperm]
      exact .trans hp₁ (.trans (PermEquiv.toCirc ((spce_complete p₁ p₂).mpr hp)) (.symm hp₂))

/-- Expressiveness / surjectivity of PCE (`main.tex:305`): every permutation on $n$ wires is
realized by a generator-free circuit in $\mathbf{Circ}_\varnothing(n, n)$. -/
theorem pce_surjective (n : ℕ) (π : Equiv.Perm (Fin n)) :
    ∃ c : Circ emptySignature.{u} n n, pcePerm c = π := by
  cases n with
  | zero =>
    refine ⟨Circ.id 0, ?_⟩
    ext x
    exact Fin.elim0 x
  | succ m =>
    obtain ⟨p, hp⟩ := spce_surjective m π
    exact ⟨p.toCirc.{u}, by rw [p.pcePerm_toCirc, hp]⟩

/-- Full faithfulness of embedding SPCE into PCE: two simplified permutation circuits are equivalent
in $\mathbf{Perm}$ iff their embeddings are equivalent in $\mathbf{Circ}_\varnothing$. -/
theorem permEquiv_iff_circEquiv_toCirc {n : ℕ} (p₁ p₂ : Perm n) :
    PermEquiv p₁ p₂ ↔ CircEquiv (p₁.toCirc.{u}) (p₂.toCirc.{u}) := by
  rw [spce_complete, pce_complete, p₁.pcePerm_toCirc, p₂.pcePerm_toCirc]

/-- Decidability of the PCE decision problem (Problem 2, `main.tex:306–308`). -/
instance instDecidablePceEquiv {n₁ m₁ n₂ m₂ : ℕ}
    (c₁ : Circ emptySignature.{u} n₁ m₁) (c₂ : Circ emptySignature.{u} n₂ m₂) :
    Decidable (CircEquiv c₁ c₂) :=
  if h : n₁ = n₂ ∧ m₁ = m₂ then
    by
      rcases h with ⟨rfl, rfl⟩
      have hnm := pce_dom_eq_cod c₁
      subst hnm
      exact match finPermDecEq (pcePerm c₁) (pcePerm c₂) with
        | isTrue hp => isTrue ((pce_complete c₁ c₂).mpr hp)
        | isFalse hp => isFalse fun h' ↦ hp ((pce_complete c₁ c₂).mp h')
  else
    isFalse fun heq ↦ h ⟨heq.dom_eq, heq.cod_eq⟩

/-! ### Incompleteness of Left-to-Right Oriented Interchange (`main.tex:654–661`, Remark) -/

/-- Semi-oriented simplified coherence relation in which all equations of Figure 3 are
bidirectional except `(inter)`, which is oriented strictly left-to-right:
$(C_1 \fatsemi C_2) \otimes (C_3 \fatsemi C_4) \to (C_1 \otimes C_3) \fatsemi (C_2 \otimes C_4)$
(`main.tex:654–661`). -/
inductive PermL2R : ∀ {n₁ n₂ : ℕ}, Perm n₁ → Perm n₂ → Prop
  | refl {n : ℕ} (c : Perm n) : PermL2R c c
  | trans {n₁ n₂ n₃ : ℕ} {c₁ : Perm n₁} {c₂ : Perm n₂} {c₃ : Perm n₃} :
      PermL2R c₁ c₂ → PermL2R c₂ c₃ → PermL2R c₁ c₃
  | seq_congr {n₁ n₂ : ℕ} {c₁ c₂ : Perm n₁} {c₁' c₂' : Perm n₂} :
      PermL2R c₁ c₁' → PermL2R c₂ c₂' → PermL2R (Perm.seq c₁ c₂) (Perm.seq c₁' c₂')
  | par_congr {n₁ n₂ n₁' n₂' : ℕ}
      {c₁ : Perm n₁} {c₁' : Perm n₁'} {c₂ : Perm n₂} {c₂' : Perm n₂'} :
      PermL2R c₁ c₁' → PermL2R c₂ c₂' → PermL2R (Perm.par c₁ c₂) (Perm.par c₁' c₂')
  | idid_lr : PermL2R (Perm.seq Perm.id Perm.id) Perm.id
  | idid_rl : PermL2R Perm.id (Perm.seq Perm.id Perm.id)
  | idswap_lr : PermL2R (Perm.seq (Perm.par Perm.id Perm.id) Perm.swap) Perm.swap
  | idswap_rl : PermL2R Perm.swap (Perm.seq (Perm.par Perm.id Perm.id) Perm.swap)
  | seqasso_lr {n : ℕ} (c₁ c₂ c₃ : Perm n) :
      PermL2R (Perm.seq (Perm.seq c₁ c₂) c₃) (Perm.seq c₁ (Perm.seq c₂ c₃))
  | seqasso_rl {n : ℕ} (c₁ c₂ c₃ : Perm n) :
      PermL2R (Perm.seq c₁ (Perm.seq c₂ c₃)) (Perm.seq (Perm.seq c₁ c₂) c₃)
  | parasso_lr {n₁ n₂ n₃ : ℕ} (c₁ : Perm n₁) (c₂ : Perm n₂) (c₃ : Perm n₃) :
      PermL2R (Perm.par (Perm.par c₁ c₂) c₃) (Perm.par c₁ (Perm.par c₂ c₃))
  | parasso_rl {n₁ n₂ n₃ : ℕ} (c₁ : Perm n₁) (c₂ : Perm n₂) (c₃ : Perm n₃) :
      PermL2R (Perm.par c₁ (Perm.par c₂ c₃)) (Perm.par (Perm.par c₁ c₂) c₃)
  | inter_lr {n₁ n₂ : ℕ} (c₁ c₂ : Perm n₁) (c₃ c₄ : Perm n₂) :
      PermL2R (Perm.par (Perm.seq c₁ c₂) (Perm.seq c₃ c₄))
        (Perm.seq (Perm.par c₁ c₃) (Perm.par c₂ c₄))
  | inv_lr : PermL2R (Perm.seq Perm.swap Perm.swap) (Perm.par Perm.id Perm.id)
  | inv_rl : PermL2R (Perm.par Perm.id Perm.id) (Perm.seq Perm.swap Perm.swap)
  | yaba_lr :
      PermL2R
        (Perm.seq (n := 3) (Perm.par Perm.swap Perm.id)
          (Perm.seq (n := 3) (Perm.par Perm.id Perm.swap) (Perm.par Perm.swap Perm.id)))
        (Perm.seq (n := 3) (Perm.par Perm.id Perm.swap)
          (Perm.seq (n := 3) (Perm.par Perm.swap Perm.id) (Perm.par Perm.id Perm.swap)))
  | yaba_rl :
      PermL2R
        (Perm.seq (n := 3) (Perm.par Perm.id Perm.swap)
          (Perm.seq (n := 3) (Perm.par Perm.swap Perm.id) (Perm.par Perm.id Perm.swap)))
        (Perm.seq (n := 3) (Perm.par Perm.swap Perm.id)
          (Perm.seq (n := 3) (Perm.par Perm.id Perm.swap) (Perm.par Perm.swap Perm.id)))

/-- Every `PermL2R` derivation is a valid `PermEquiv` derivation. -/
theorem PermL2R.toPermEquiv {n₁ n₂ : ℕ} {c₁ : Perm n₁} {c₂ : Perm n₂} (h : PermL2R c₁ c₂) :
    PermEquiv c₁ c₂ := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | seq_congr _ _ ih₁ ih₂ => exact .seq_congr ih₁ ih₂
  | par_congr _ _ ih₁ ih₂ => exact .par_congr ih₁ ih₂
  | idid_lr => exact .idid
  | idid_rl => exact .symm .idid
  | idswap_lr => exact .idswap
  | idswap_rl => exact .symm .idswap
  | seqasso_lr => exact .seqasso _ _ _
  | seqasso_rl => exact .symm (.seqasso _ _ _)
  | parasso_lr => exact .parasso _ _ _
  | parasso_rl => exact .symm (.parasso _ _ _)
  | inter_lr => exact .inter _ _ _ _
  | inv_lr => exact .inv
  | inv_rl => exact .symm .inv
  | yaba_lr => exact .yaba
  | yaba_rl => exact .symm .yaba

/-- Swap-layer count on $3$-wire circuits (and `0` on other arities): counts non-trivial $2$-wire
sub-blocks summed across sequential layers, which is invariant under all bidirectional rules of
`PermL2R` and non-decreasing under left-to-right `(inter)`. -/
def braidLen3 : {n : ℕ} → Perm n → ℕ
  | _, .id => 0
  | _, .swap => 0
  | 3, .seq c₁ c₂ => braidLen3 c₁ + braidLen3 c₂
  | _, .seq _ _ => 0
  | _, .par (n₁ := n₁) (n₂ := n₂) c₁ c₂ =>
    if h : n₁ = 2 ∧ n₂ = 1 then
      if ((h.1 ▸ c₁).toPerm ⟨0, by omega⟩).val = 0 then 0 else 1
    else if h' : n₁ = 1 ∧ n₂ = 2 then
      if ((h'.2 ▸ c₂).toPerm ⟨0, by omega⟩).val = 0 then 0 else 1
    else 0

private theorem braidLen3_par_two_one (c₁ : Perm 2) (c₂ : Perm 1) :
    braidLen3 (Perm.par c₁ c₂) = if (c₁.toPerm ⟨0, by omega⟩).val = 0 then 0 else 1 := by
  simp [braidLen3]

private theorem braidLen3_par_one_two (c₁ : Perm 1) (c₂ : Perm 2) :
    braidLen3 (Perm.par c₁ c₂) = if (c₂.toPerm ⟨0, by omega⟩).val = 0 then 0 else 1 := by
  simp [braidLen3]

private theorem braidLen3_seq_three (c₁ c₂ : Perm 3) :
    braidLen3 (Perm.seq c₁ c₂) = braidLen3 c₁ + braidLen3 c₂ := by
  rfl

private theorem fin2_perm_eq_refl_of_zero {e : Equiv.Perm (Fin 2)}
    (h0 : (e ⟨0, by omega⟩).val = 0) : e = Equiv.refl (Fin 2) := by
  ext x
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ =>
    have hlt := (e ⟨1, by omega⟩).isLt
    have hne : e ⟨1, by omega⟩ ≠ e ⟨0, by omega⟩ := fun h ↦ by
      have := e.injective h; simp at this
    have hv : (e ⟨1, by omega⟩).val ≠ 0 := fun hv ↦ hne (Fin.ext (by omega))
    change (e ⟨1, by omega⟩).val = 1
    omega

private theorem braidLen3_mono_aux {n₁ n₂ : ℕ} {c₁ : Perm n₁} {c₂ : Perm n₂}
    (h : PermL2R c₁ c₂) : braidLen3 c₁ ≤ braidLen3 c₂ := by
  induction h with
  | refl => exact le_refl _
  | trans _ _ ih₁ ih₂ => exact le_trans ih₁ ih₂
  | @seq_congr n₁ n₂ c₁ c₂ c₁' c₂' h₁ h₂ ih₁ ih₂ =>
    have hn : n₁ = n₂ := h₁.toPermEquiv.size_eq
    subst hn
    cases n₁ with
    | zero => exact False.elim (IsEmpty.false c₁)
    | succ a =>
      cases a with
      | zero => simp [braidLen3]
      | succ b =>
        cases b with
        | zero => simp [braidLen3]
        | succ d =>
          cases d with
          | zero =>
            rw [braidLen3_seq_three, braidLen3_seq_three]
            omega
          | succ _ => simp [braidLen3]
  | @par_congr n₁ n₂ n₁' n₂' c₁ c₁' c₂ c₂' h₁ h₂ _ _ =>
    have hn₁ : n₁ = n₁' := h₁.toPermEquiv.size_eq
    have hn₂ : n₂ = n₂' := h₂.toPermEquiv.size_eq
    subst hn₁; subst hn₂
    by_cases ha : n₁ = 2 ∧ n₂ = 1
    · rcases ha with ⟨rfl, rfl⟩
      rw [braidLen3_par_two_one, braidLen3_par_two_one, h₁.toPermEquiv.toPerm_eq]
    · by_cases hb : n₁ = 1 ∧ n₂ = 2
      · rcases hb with ⟨rfl, rfl⟩
        rw [braidLen3_par_one_two, braidLen3_par_one_two, h₂.toPermEquiv.toPerm_eq]
      · simp [braidLen3, ha, hb]
  | idid_lr => simp [braidLen3]
  | idid_rl => simp [braidLen3]
  | idswap_lr => simp [braidLen3]
  | idswap_rl => simp [braidLen3]
  | @seqasso_lr n c₁ c₂ c₃ =>
    match n, c₁, c₂, c₃ with
    | 3, c₁, c₂, c₃ => simp only [braidLen3_seq_three]; omega
    | 0, c₁, _, _ => exact False.elim (IsEmpty.false c₁)
    | 1, _, _, _ => simp [braidLen3]
    | 2, _, _, _ => simp [braidLen3]
    | _ + 4, _, _, _ => simp [braidLen3]
  | @seqasso_rl n c₁ c₂ c₃ =>
    match n, c₁, c₂, c₃ with
    | 3, c₁, c₂, c₃ => simp only [braidLen3_seq_three]; omega
    | 0, c₁, _, _ => exact False.elim (IsEmpty.false c₁)
    | 1, _, _, _ => simp [braidLen3]
    | 2, _, _, _ => simp [braidLen3]
    | _ + 4, _, _, _ => simp [braidLen3]
  | @parasso_lr n₁ n₂ n₃ c₁ c₂ c₃ =>
    have h1 := c₁.pos; have h2 := c₂.pos; have h3 := c₃.pos
    by_cases hall : n₁ = 1 ∧ n₂ = 1 ∧ n₃ = 1
    · rcases hall with ⟨rfl, rfl, rfl⟩
      rw [braidLen3_par_two_one, braidLen3_par_one_two]
      have hL : ((Perm.par c₁ c₂).toPerm ⟨0, by omega⟩).val = 0 := by
        simp only [Perm.toPerm_par, parEquiv_val]
        simp
      have hR : ((Perm.par c₂ c₃).toPerm ⟨0, by omega⟩).val = 0 := by
        simp only [Perm.toPerm_par, parEquiv_val]
        simp
      simp only [hL, hR, ↓reduceIte, le_refl]
    · simp only [braidLen3]
      split_ifs <;> omega
  | @parasso_rl n₁ n₂ n₃ c₁ c₂ c₃ =>
    have h1 := c₁.pos; have h2 := c₂.pos; have h3 := c₃.pos
    by_cases hall : n₁ = 1 ∧ n₂ = 1 ∧ n₃ = 1
    · rcases hall with ⟨rfl, rfl, rfl⟩
      rw [braidLen3_par_two_one, braidLen3_par_one_two]
      have hL : ((Perm.par c₁ c₂).toPerm ⟨0, by omega⟩).val = 0 := by
        simp only [Perm.toPerm_par, parEquiv_val]
        simp
      have hR : ((Perm.par c₂ c₃).toPerm ⟨0, by omega⟩).val = 0 := by
        simp only [Perm.toPerm_par, parEquiv_val]
        simp
      simp only [hL, hR, ↓reduceIte, le_refl]
    · simp only [braidLen3]
      split_ifs <;> omega
  | @inter_lr n₁ n₂ c₁ c₂ c₃ c₄ =>
    by_cases ha : n₁ = 2 ∧ n₂ = 1
    · rcases ha with ⟨rfl, rfl⟩
      rw [braidLen3_par_two_one, braidLen3_seq_three, braidLen3_par_two_one, braidLen3_par_two_one]
      simp only [Perm.toPerm_seq, Equiv.trans_apply]
      by_cases h1 : (c₁.toPerm ⟨0, by omega⟩).val = 0
      · have he1 := fin2_perm_eq_refl_of_zero h1
        simp [he1]
      · by_cases h2 : (c₂.toPerm ⟨0, by omega⟩).val = 0
        · have he2 := fin2_perm_eq_refl_of_zero h2
          simp [he2]
        · by_cases h12 : (c₂.toPerm (c₁.toPerm ⟨0, by omega⟩)).val = 0 <;>
            simp only [h1, h2, h12, ↓reduceIte] <;> omega
    · by_cases hb : n₁ = 1 ∧ n₂ = 2
      · rcases hb with ⟨rfl, rfl⟩
        rw [braidLen3_par_one_two, braidLen3_seq_three, braidLen3_par_one_two,
          braidLen3_par_one_two]
        simp only [Perm.toPerm_seq, Equiv.trans_apply]
        by_cases h3 : (c₃.toPerm ⟨0, by omega⟩).val = 0
        · have he3 := fin2_perm_eq_refl_of_zero h3
          simp [he3]
        · by_cases h4 : (c₄.toPerm ⟨0, by omega⟩).val = 0
          · have he4 := fin2_perm_eq_refl_of_zero h4
            simp [he4]
          · by_cases h34 : (c₄.toPerm (c₃.toPerm ⟨0, by omega⟩)).val = 0 <;>
              simp only [h3, h4, h34, ↓reduceIte] <;> omega
      · have hzero : braidLen3 (Perm.par (Perm.seq c₁ c₂) (Perm.seq c₃ c₄)) = 0 := by
          simp [braidLen3, ha, hb]
        rw [hzero]
        exact Nat.zero_le _
  | inv_lr => simp [braidLen3]
  | inv_rl => simp [braidLen3]
  | yaba_lr =>
    simp only [braidLen3_seq_three, braidLen3_par_two_one, braidLen3_par_one_two]
    exact le_refl _
  | yaba_rl =>
    simp only [braidLen3_seq_three, braidLen3_par_two_one, braidLen3_par_one_two]
    exact le_refl _

/-- Monotonicity of `braidLen3` along `PermL2R` derivations. -/
theorem braidLen3_mono_of_permL2R {c₁ c₂ : Perm 3} (h : PermL2R c₁ c₂) :
    braidLen3 c₁ ≤ braidLen3 c₂ :=
  braidLen3_mono_aux h

/-- Formal witness to the Remark in Section 3.2.2 (`main.tex:654–661`): orienting `(inter)`
strictly left-to-right is incomplete for SPCE, because
$(\sigma \otimes \mathrm{id}) \fatsemi (\sigma \otimes \mathrm{id})$ and
$(\mathrm{id} \otimes \mathrm{id}) \otimes \mathrm{id}$ are equivalent in $\mathbf{Perm}(3)$
yet no `PermL2R` derivation connects the former to the latter. -/
theorem not_permL2R_complete :
    let t₁ : Perm 3 := Perm.seq (Perm.par Perm.swap Perm.id) (Perm.par Perm.swap Perm.id)
    let t₂ : Perm 3 := Perm.par (Perm.par Perm.id Perm.id) Perm.id
    PermEquiv t₁ t₂ ∧ ¬ PermL2R t₁ t₂ := by
  intro t₁ t₂
  refine ⟨?_, ?_⟩
  · exact .trans (.symm (.inter Perm.swap Perm.swap Perm.id Perm.id))
      (.par_congr .inv .idid)
  · intro h
    have hle := braidLen3_mono_of_permL2R h
    have hsw : (Perm.swap.toPerm ⟨0, by omega⟩).val = 1 := by
      simp only [Perm.toPerm_swap]
      rfl
    have hid2 : ((Perm.par Perm.id Perm.id).toPerm ⟨0, by omega⟩).val = 0 := by
      simp only [Perm.toPerm_par, Perm.toPerm_id, parEquiv_val, Equiv.refl_apply]
      rfl
    have h1 : braidLen3 t₁ = 2 := by
      change braidLen3 (Perm.par Perm.swap Perm.id) + braidLen3 (Perm.par Perm.swap Perm.id) = 2
      rw [braidLen3_par_two_one, hsw]
      rfl
    have h2 : braidLen3 t₂ = 0 := by
      change braidLen3 (Perm.par (Perm.par Perm.id Perm.id) Perm.id) = 0
      rw [braidLen3_par_two_one, hid2]
      rfl
    omega

end Papers.arxiv_2608_27087

end
