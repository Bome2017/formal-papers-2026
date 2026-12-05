module

public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis
public import Papers.arxiv_2610_23478.MirrorWord
public import Papers.arxiv_2610_23478.MirrorWordChains

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Power Quotient Semirings and Finite Local Models (`§3.1`)

Formalizes Section 3.1 of `arXiv:2610.23478`: `PQuot X` (`overline{X^+}`),
`PowerQuot X` (`P_X`), `evalExtensionHom` (`ind:lem:evaluation`), and `LocalQuotient k X`
(`D_{k,X}`, `ind:lem:local`), along with basic length bounds such as `one_le_length`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Helper Lemmas -/

section Helpers

theorem listProd_cons {S : Type*} [Mul S] (a : S) {l : List S} (hl : l ≠ []) :
    listProd (a :: l) (List.cons_ne_nil a l) = a * listProd l hl := by
  cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl

theorem hom_map_add {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    [addIdempSemiring.Structure T] [CompatibleAddIdempSemiring T]
    (φ : S →[addIdempSemiring] T) (a b : S) : φ (a + b) = φ a + φ b := by
  simpa only [CompatibleAddIdempSemiring.funMap_add, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using φ.map_fun addIdempAddFunc ![a, b]

theorem hom_map_mul {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    [addIdempSemiring.Structure T] [CompatibleAddIdempSemiring T]
    (φ : S →[addIdempSemiring] T) (a b : S) : φ (a * b) = φ a * φ b := by
  simpa only [CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using φ.map_fun addIdempMulFunc ![a, b]

theorem hom_map_finsetSum {S T ι : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    [addIdempSemiring.Structure T] [CompatibleAddIdempSemiring T]
    (φ : S →[addIdempSemiring] T) (s : Finset ι) (hs : s.Nonempty) (f : ι → S) :
    φ (finsetSum s hs f) = finsetSum s hs (fun i ↦ φ (f i)) := by
  classical induction s using Finset.induction with
  | empty => cases hs with | intro _ h => exact (Finset.notMem_empty _ h).elim
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [finsetSum_insert hne, finsetSum_insert hne, hom_map_add, ih hne]

end Helpers

/-! ### Finite Quotient Semigroup `overline{X^+}` and Power Semiring `P_X` (`§3.1`) -/

section PowerQuotient

/-- Elements of `overline{X^+}`: short words of length `≤ 4` or long-word classes `λ_C`. -/
inductive PQuot (X : Type*) : Type _
  | short (w : FreeSemigroup X) (hw : w.length ≤ 4) : PQuot X
  | long (C : Finset X) (hne : C.Nonempty) : PQuot X

namespace PQuot
variable {X : Type*}

theorem short_inj {u v : FreeSemigroup X} {hu : u.length ≤ 4} {hv : v.length ≤ 4} :
    short u hu = short v hv ↔ u = v := ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; rfl⟩
theorem long_inj {C₁ C₂ : Finset X} {h₁ : C₁.Nonempty} {h₂ : C₂.Nonempty} :
    long C₁ h₁ = long C₂ h₂ ↔ C₁ = C₂ := ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; rfl⟩
@[simp] theorem short_ne_long (w : FreeSemigroup X) (hw : w.length ≤ 4)
    (C : Finset X) (hC : C.Nonempty) : short w hw ≠ long C hC := fun h ↦ by cases h
@[simp] theorem long_ne_short (C : Finset X) (hC : C.Nonempty)
    (w : FreeSemigroup X) (hw : w.length ≤ 4) : long C hC ≠ short w hw := fun h ↦ by cases h

theorem one_le_length (w : FreeSemigroup X) : 1 ≤ w.length := by
  rw [← FreeSemigroup.length_toList, FreeSemigroup.toList_def, List.length_cons]; omega

/-- Equivalence `PQuot X ≃ {w : List X // 1 ≤ w.length ∧ w.length ≤ 4} ⊕ {C // C.Nonempty}`. -/
def equivSum (X : Type*) :
    PQuot X ≃ { w : List X // 1 ≤ w.length ∧ w.length ≤ 4 } ⊕ { C : Finset X // C.Nonempty } where
  toFun | .short w hw => .inl ⟨w.toList, one_le_length w, by simpa using hw⟩
        | .long C h => .inr ⟨C, h⟩
  invFun | .inl ⟨l, h1, h4⟩ => .short (.ofList l (List.ne_nil_of_length_pos (by omega)))
             (by simpa using h4)
         | .inr ⟨C, h⟩ => .long C h
  left_inv x := by cases x <;> simp [FreeSemigroup.ofList_toList]
  right_inv y := by rcases y with ⟨l, h1, h4⟩ | ⟨C, h⟩ <;> simp [FreeSemigroup.toList_ofList]

instance instDecidableEq [DecidableEq X] : DecidableEq (PQuot X) :=
  have : DecidableEq { w : List X // 1 ≤ w.length ∧ w.length ≤ 4 } := Subtype.instDecidableEq
  have : DecidableEq { C : Finset X // C.Nonempty } := Subtype.instDecidableEq
  (equivSum X).decidableEq

/-- Equivalence between bounded lists of length `1..4` and tagged tuples. -/
def shortListEquiv (X : Type*) :
    { w : List X // 1 ≤ w.length ∧ w.length ≤ 4 } ≃
      (Fin 1 → X) ⊕ (Fin 2 → X) ⊕ (Fin 3 → X) ⊕ (Fin 4 → X) where
  toFun := fun ⟨w, h1, h4⟩ ↦ match w with
    | [a] => .inl ![a] | [a, b] => .inr (.inl ![a, b])
    | [a, b, c] => .inr (.inr (.inl ![a, b, c])) | [a, b, c, d] => .inr (.inr (.inr ![a, b, c, d]))
    | [] => False.elim (by dsimp at h1; omega)
    | _ :: _ :: _ :: _ :: _ :: _ => False.elim (by dsimp at h4; omega)
  invFun | .inl f => ⟨[f 0], by simp, by simp⟩ | .inr (.inl f) => ⟨[f 0, f 1], by simp, by simp⟩
         | .inr (.inr (.inl f)) => ⟨[f 0, f 1, f 2], by simp, by simp⟩
         | .inr (.inr (.inr f)) => ⟨[f 0, f 1, f 2, f 3], by simp, by simp⟩
  left_inv := fun ⟨w, h1, h4⟩ ↦ by
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
      first | rfl | (exfalso; dsimp at h1 h4; omega)
  right_inv x := by
    rcases x with f | f | f | f <;> dsimp only
    · congr 1; ext i; fin_cases i; rfl
    · congr 2; ext i; fin_cases i <;> rfl
    · congr 3; ext i; fin_cases i <;> rfl
    · congr 3; ext i; fin_cases i <;> rfl

instance instFintype [Fintype X] : Fintype (PQuot X) :=
  Fintype.ofEquiv _ ((equivSum X).trans (Equiv.sumCongr (shortListEquiv X) (Equiv.refl _))).symm
instance instFinite [Finite X] : Finite (PQuot X) := by
  classical have := Fintype.ofFinite X; exact Finite.of_fintype (PQuot X)

/-- Exact cardinality formula `|overline{X^+}| = r + r^2 + r^3 + r^4 + 2^r - 1`. -/
theorem card_pquot [Fintype X] :
    Fintype.card (PQuot X) =
      let r := Fintype.card X; r + r ^ 2 + r ^ 3 + r ^ 4 + 2 ^ r - 1 := by
  classical
  let eLong : Finset X ≃ Option { C : Finset X // C.Nonempty } :=
    { toFun := fun C ↦ if h : C.Nonempty then some ⟨C, h⟩ else none
      invFun := fun | none => ∅ | some C => C.1
      left_inv := fun C ↦ by
        by_cases h : C.Nonempty
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]; exact (Finset.not_nonempty_iff_eq_empty.mp h).symm
      right_inv := fun x ↦ by cases x with | none => rfl | some C => simp [C.2] }
  have hlong_add : Fintype.card { C : Finset X // C.Nonempty } + 1 = 2 ^ Fintype.card X := by
    have h := Fintype.card_congr eLong
    rwa [Fintype.card_finset, Fintype.card_option, eq_comm] at h
  have hsum := Fintype.card_congr
    ((equivSum X).trans (Equiv.sumCongr (shortListEquiv X) (Equiv.refl _)))
  simp only [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, pow_one] at hsum; dsimp only
  omega

/-- Variable content of an element of `PQuot X`. -/
def content [DecidableEq X] : PQuot X → Finset X | .short w _ => w.vars | .long C _ => C
@[simp] theorem content_short [DecidableEq X] (w : FreeSemigroup X) (hw : w.length ≤ 4) :
    (short w hw).content = w.vars := rfl
@[simp] theorem content_long [DecidableEq X] (C : Finset X) (hne : C.Nonempty) :
    (long C hne).content = C := rfl
theorem content_nonempty [DecidableEq X] (p : PQuot X) : p.content.Nonempty := by
  cases p with | short w _ => exact w.vars_nonempty | long _ hne => exact hne

/-- Truncated word length of an element of `PQuot X` (`5` for long classes). -/
def len : PQuot X → ℕ | .short w _ => w.length | .long _ _ => 5
@[simp] theorem len_short (w : FreeSemigroup X) (hw : w.length ≤ 4) :
    (short w hw).len = w.length := rfl
@[simp] theorem len_long (C : Finset X) (hne : C.Nonempty) : (long C hne).len = 5 := rfl
theorem content_card_le_len [DecidableEq X] {w : FreeSemigroup X} (hw : w.length ≤ 4) :
    (short w hw).content.card ≤ (short w hw).len := by
  rw [content_short, len_short, FreeSemigroup.vars_def, ← FreeSemigroup.length_toList]
  exact List.toFinset_card_le _

/-- Semigroup multiplication on `PQuot X`. -/
def mul [DecidableEq X] : PQuot X → PQuot X → PQuot X
  | .short u _, .short v _ => if h : (u * v).length ≤ 4 then .short (u * v) h
      else .long (u.vars ∪ v.vars) (u.vars_nonempty.mono Finset.subset_union_left)
  | p, q => .long (p.content ∪ q.content) (p.content_nonempty.mono Finset.subset_union_left)
instance instMul [DecidableEq X] : Mul (PQuot X) := ⟨mul⟩

@[simp] theorem content_mul [DecidableEq X] (p q : PQuot X) :
    (p * q).content = p.content ∪ q.content := by
  cases p with
  | short u hu => cases q with
    | short v hv =>
      change (mul (short u hu) (short v hv)).content = u.vars ∪ v.vars
      dsimp only [mul]; split_ifs <;> simp [FreeSemigroup.vars_mul]
    | long _ _ => rfl
  | long _ _ => cases q <;> rfl

/-- Canonical quotient map `X^+ → overline{X^+}`. -/
def ofWord [DecidableEq X] (w : FreeSemigroup X) : PQuot X :=
  if h : w.length ≤ 4 then .short w h else .long w.vars w.vars_nonempty
@[simp] theorem content_ofWord [DecidableEq X] (w : FreeSemigroup X) :
    (ofWord w).content = w.vars := by dsimp only [ofWord]; split_ifs <;> rfl
theorem ofWord_short [DecidableEq X] {w : FreeSemigroup X} (hw : w.length ≤ 4) :
    ofWord w = short w hw := by simp only [ofWord, hw, ↓reduceDIte]
theorem ofWord_long [DecidableEq X] {w : FreeSemigroup X} (hw : 5 ≤ w.length) :
    ofWord w = long w.vars w.vars_nonempty := by
  simp only [ofWord, show ¬ w.length ≤ 4 by omega, ↓reduceDIte]
@[simp] theorem ofWord_eq_short_iff [DecidableEq X] {u v : FreeSemigroup X}
    {hv : v.length ≤ 4} : ofWord u = short v hv ↔ u = v := by
  dsimp only [ofWord]; split_ifs with hu; · exact short_inj
  · simp only [false_iff]; rintro rfl; exact hu hv
@[simp] theorem ofWord_eq_long_iff [DecidableEq X] {u : FreeSemigroup X}
    {C : Finset X} {hC : C.Nonempty} :
    ofWord u = long C hC ↔ 5 ≤ u.length ∧ u.vars = C := by
  dsimp only [ofWord]; split_ifs with hu
  · simp only [false_iff, not_and]; intro h5; omega
  · rw [long_inj]; exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
theorem ofWord_inj_of_le_four [DecidableEq X] {u v : FreeSemigroup X}
    (hu : u.length ≤ 4) (h : ofWord u = ofWord v) : u = v := by
  rw [ofWord_short hu, eq_comm, ofWord_eq_short_iff] at h; exact h.symm
theorem len_ofWord [DecidableEq X] (w : FreeSemigroup X) : (ofWord w).len = min w.length 5 := by
  dsimp only [ofWord]; split_ifs with h <;> simp <;> omega

theorem ofWord_mul [DecidableEq X] (u v : FreeSemigroup X) :
    ofWord (u * v) = ofWord u * ofWord v := by
  change ofWord (u * v) = mul (ofWord u) (ofWord v); dsimp only [ofWord]
  have hu1 := one_le_length u; have hv1 := one_le_length v
  by_cases hu : u.length ≤ 4 <;> by_cases hv : v.length ≤ 4
  · simp only [hu, hv, ↓reduceDIte, mul, FreeSemigroup.vars_mul]
  all_goals
    have hlen : ¬ (u * v).length ≤ 4 := by rw [FreeSemigroup.length_mul]; omega
    simp only [hu, hv, hlen, ↓reduceDIte, mul, content, FreeSemigroup.vars_mul]

/-- Construct a concrete word of length `≥ 5` with support `C`. -/
noncomputable def longWord (C : Finset X) (hne : C.Nonempty) : FreeSemigroup X :=
  let l := C.toList
  FreeSemigroup.ofList (l ++ l ++ l ++ l ++ l) fun hnil ↦ by
    obtain ⟨x, hx⟩ := hne; have hm : x ∈ l ++ l ++ l ++ l ++ l := by simp [l, hx]
    rw [hnil] at hm; cases hm

theorem five_le_length_longWord (C : Finset X) (hne : C.Nonempty) :
    5 ≤ (longWord C hne).length := by
  obtain ⟨x, hx⟩ := hne
  have h1 : 1 ≤ C.toList.length := List.length_pos_of_mem (Finset.mem_toList.mpr hx)
  dsimp only [longWord]; rw [FreeSemigroup.length_ofList]; simp only [List.length_append]; omega
@[simp] theorem vars_longWord [DecidableEq X] (C : Finset X) (hne : C.Nonempty) :
    (longWord C hne).vars = C := by
  ext x; simp [longWord, FreeSemigroup.mem_vars, FreeSemigroup.toList_ofList]
@[simp] theorem ofWord_longWord [DecidableEq X] (C : Finset X) (hne : C.Nonempty) :
    ofWord (longWord C hne) = long C hne := by
  rw [ofWord_long (five_le_length_longWord C hne)]; exact long_inj.mpr (vars_longWord C hne)
theorem ofWord_surjective [DecidableEq X] : Function.Surjective (ofWord (X := X)) := fun p ↦ by
  cases p with
  | short w hw => exact ⟨w, ofWord_short hw⟩
  | long C h => exact ⟨longWord C h, by simp⟩

instance instSemigroup [DecidableEq X] : Semigroup (PQuot X) where
  mul := (· * ·)
  mul_assoc a b c := by
    obtain ⟨u, rfl⟩ := ofWord_surjective a; obtain ⟨v, rfl⟩ := ofWord_surjective b
    obtain ⟨w, rfl⟩ := ofWord_surjective c
    rw [← ofWord_mul, ← ofWord_mul, ← ofWord_mul, ← ofWord_mul, mul_assoc]

@[simp] theorem long_mul_left [DecidableEq X] (C : Finset X) (hC : C.Nonempty) (p : PQuot X) :
    long C hC * p = long (C ∪ p.content) (hC.mono Finset.subset_union_left) := by cases p <;> rfl
@[simp] theorem mul_long_right [DecidableEq X] (p : PQuot X) (C : Finset X) (hC : C.Nonempty) :
    p * long C hC = long (p.content ∪ C) (p.content_nonempty.mono Finset.subset_union_left) := by
  cases p <;> rfl

theorem mul_eq_short_decomp [DecidableEq X] {p q : PQuot X} {w : FreeSemigroup X}
    {hw : w.length ≤ 4} (heq : p * q = short w hw) :
    ∃ u hu v hv, p = short u hu ∧ q = short v hv ∧ u * v = w ∧
      u.length + v.length = w.length := by
  cases p with | long _ _ => simp at heq | short u hu => cases q with
    | long _ _ => simp at heq
    | short v hv =>
      change mul (short u hu) (short v hv) = short w hw at heq
      dsimp only [mul] at heq; split_ifs at heq; rw [short_inj] at heq
      exact ⟨u, hu, v, hv, rfl, rfl, heq, by rw [← heq, FreeSemigroup.length_mul]⟩

theorem listProd_eq_short_props [DecidableEq X] {gs : List (PQuot X)} (hne : gs ≠ [])
    {w : FreeSemigroup X} {hw : w.length ≤ 4} (heq : listProd gs hne = short w hw) :
    (∀ p ∈ gs, ∃ u hu, p = short u hu) ∧ (gs.map len).sum = w.length := by
  induction gs generalizing w with | nil => exact (hne rfl).elim | cons a t ih =>
    cases t with
    | nil => rw [listProd_singleton] at heq; subst heq
             exact ⟨fun p hp ↦ by rw [List.mem_singleton] at hp; exact hp ▸ ⟨w, hw, rfl⟩, by simp⟩
    | cons b t' =>
      rw [listProd_cons_cons] at heq
      obtain ⟨ua, hua, ut, hut, rfl, ht_eq, _, _⟩ := mul_eq_short_decomp heq
      obtain ⟨ht_mem, ht_len⟩ := ih (List.cons_ne_nil b t') ht_eq
      refine ⟨fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ⟨ua, hua, rfl⟩) (ht_mem p), ?_⟩
      rw [List.map_cons, List.sum_cons, len_short]; omega

theorem listProd_content_card_le [DecidableEq X] {gs : List (PQuot X)} (hne : gs ≠ [])
    (hshort : ∀ p ∈ gs, ∃ u hu, p = short u hu) :
    (listProd gs hne).content.card ≤ (gs.map len).sum := by
  induction gs with | nil => exact (hne rfl).elim | cons a t ih =>
    cases t with
    | nil => rw [listProd_singleton]; obtain ⟨u, hu, rfl⟩ := hshort a (by simp)
             simp only [List.map_singleton, List.sum_singleton]; exact content_card_le_len hu
    | cons b t' =>
      rw [listProd_cons_cons, content_mul]; obtain ⟨ua, hua, rfl⟩ := hshort a (by simp)
      have h1 := Finset.card_union_le (short ua hua).content
        (listProd (b :: t') (List.cons_ne_nil b t')).content
      have h2 := content_card_le_len hua
      have h3 := ih (List.cons_ne_nil b t') fun p hp ↦ hshort p (List.mem_cons_of_mem _ hp)
      simp only [List.map_cons, List.sum_cons] at h3 ⊢; omega

end PQuot

/-- The power semiring `P_X = (P(overline{X^+}), ∪, ·)` with empty subset `0`. -/
@[ext] structure PowerQuot (X : Type*) : Type _ where
  /-- Underlying finite set of quotient classes. -/
  toFinset : Finset (PQuot X)

namespace PowerQuot
variable {X : Type*}

instance instDecidableEq [DecidableEq X] : DecidableEq (PowerQuot X) :=
  fun U V ↦ decidable_of_iff (U.toFinset = V.toFinset) ⟨PowerQuot.ext, congrArg toFinset⟩
instance instFinite [Finite X] : Finite (PowerQuot X) := by
  classical have := Fintype.ofFinite (PQuot X)
  exact Finite.of_injective toFinset fun _ _ h ↦ PowerQuot.ext h
instance instMembership : Membership (PQuot X) (PowerQuot X) := ⟨fun U p ↦ p ∈ U.toFinset⟩
theorem mem_def {U : PowerQuot X} {p : PQuot X} : p ∈ U ↔ p ∈ U.toFinset := Iff.rfl
theorem mem_ext_iff {U V : PowerQuot X} : U = V ↔ ∀ p, p ∈ U ↔ p ∈ V :=
  PowerQuot.ext_iff.trans Finset.ext_iff

/-- Empty subset `∅ ∈ P_X`, acting as additive identity and multiplicative zero. -/
instance instZero : Zero (PowerQuot X) := ⟨⟨∅⟩⟩
@[simp] theorem zero_toFinset : (0 : PowerQuot X).toFinset = ∅ := rfl
@[simp] theorem notMem_zero (p : PQuot X) : p ∉ (0 : PowerQuot X) := Finset.notMem_empty p
theorem eq_zero_iff {U : PowerQuot X} : U = 0 ↔ U.toFinset = ∅ := ⟨congrArg toFinset, PowerQuot.ext⟩
theorem ne_zero_iff_nonempty {U : PowerQuot X} : U ≠ 0 ↔ U.toFinset.Nonempty := by
  rw [ne_eq, eq_zero_iff, Finset.nonempty_iff_ne_empty]

/-- Singleton element `{p} ∈ P_X`. -/
def singleton (p : PQuot X) : PowerQuot X := ⟨{p}⟩
@[simp] theorem singleton_toFinset (p : PQuot X) : (singleton p).toFinset = {p} := rfl
@[simp] theorem mem_singleton {p q : PQuot X} : q ∈ singleton p ↔ q = p := Finset.mem_singleton
@[simp] theorem singleton_ne_zero (p : PQuot X) : singleton p ≠ 0 :=
  fun h ↦ Finset.singleton_ne_empty p (congrArg toFinset h)

/-- Singleton variable generator `{x} ∈ P_X`. -/
def single (x : X) : PowerQuot X := singleton (.short (FreeSemigroup.of x) (by simp))
/-- Singleton word element `{overline{w}} ∈ P_X`. -/
def singleWord [DecidableEq X] (w : FreeSemigroup X) : PowerQuot X := singleton (PQuot.ofWord w)
theorem singleWord_def [DecidableEq X] (w : FreeSemigroup X) :
    singleWord w = singleton (PQuot.ofWord w) := rfl
@[simp] theorem mem_singleWord [DecidableEq X] {w : FreeSemigroup X} {p : PQuot X} :
    p ∈ singleWord w ↔ p = PQuot.ofWord w := Finset.mem_singleton
theorem single_eq_singleWord [DecidableEq X] (x : X) :
    single x = singleWord (FreeSemigroup.of x) := by
  rw [single, singleWord_def, PQuot.ofWord_short (by simp : (FreeSemigroup.of x).length ≤ 4)]
@[simp] theorem mem_single [DecidableEq X] {x : X} {p : PQuot X} :
    p ∈ single x ↔ p = PQuot.ofWord (FreeSemigroup.of x) := by
  rw [single_eq_singleWord]; exact mem_singleWord
@[simp] theorem single_ne_zero (x : X) : single x ≠ 0 := singleton_ne_zero _
@[simp] theorem singleWord_ne_zero [DecidableEq X] (w : FreeSemigroup X) : singleWord w ≠ 0 :=
  singleton_ne_zero _

instance instNonempty : Nonempty (PowerQuot X) := ⟨0⟩
instance instNontrivial [Nonempty X] : Nontrivial (PowerQuot X) :=
  let ⟨x⟩ := ‹Nonempty X›; ⟨0, single x, (singleton_ne_zero _).symm⟩
instance instAdd [DecidableEq X] : Add (PowerQuot X) := ⟨fun U V ↦ ⟨U.toFinset ∪ V.toFinset⟩⟩
instance instMul [DecidableEq X] : Mul (PowerQuot X) :=
  ⟨fun U V ↦ ⟨U.toFinset.biUnion fun p ↦ V.toFinset.image (p * ·)⟩⟩
@[simp] theorem mem_add [DecidableEq X] {U V : PowerQuot X} {p : PQuot X} :
    p ∈ U + V ↔ p ∈ U ∨ p ∈ V := Finset.mem_union
@[simp] theorem mem_mul [DecidableEq X] {U V : PowerQuot X} {p : PQuot X} :
    p ∈ U * V ↔ ∃ a ∈ U, ∃ b ∈ V, a * b = p := by
  change p ∈ U.toFinset.biUnion (fun a ↦ V.toFinset.image (a * ·)) ↔ _; simp [mem_def]
@[simp] theorem add_toFinset [DecidableEq X] (U V : PowerQuot X) :
    (U + V).toFinset = U.toFinset ∪ V.toFinset := rfl

instance instAddIdempSemiring [DecidableEq X] : AddIdempSemiring (PowerQuot X) where
  add_assoc _ _ _ := PowerQuot.ext (Finset.union_assoc _ _ _)
  add_comm _ _ := PowerQuot.ext (Finset.union_comm _ _)
  add_self _ := PowerQuot.ext (Finset.union_idempotent _)
  mul_assoc a b c := mem_ext_iff.mpr fun p ↦ by
    simp only [mem_mul]
    exact ⟨fun ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, eq⟩ ↦
        ⟨x, hx, y * z, ⟨y, hy, z, hz, rfl⟩, (mul_assoc x y z).symm.trans eq⟩,
      fun ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, eq⟩ ↦
        ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, (mul_assoc x y z).trans eq⟩⟩
  left_distrib a b c := mem_ext_iff.mpr fun p ↦ by
    simp only [mem_mul, mem_add]; aesop
  right_distrib a b c := mem_ext_iff.mpr fun p ↦ by
    simp only [mem_mul, mem_add]; aesop

@[simp] theorem zero_add_val [DecidableEq X] (U : PowerQuot X) : 0 + U = U :=
  PowerQuot.ext (Finset.empty_union _)
@[simp] theorem add_zero_val [DecidableEq X] (U : PowerQuot X) : U + 0 = U :=
  PowerQuot.ext (Finset.union_empty _)
@[simp] theorem zero_mul_val [DecidableEq X] (U : PowerQuot X) : 0 * U = 0 :=
  mem_ext_iff.mpr fun p ↦ by simp
@[simp] theorem mul_zero_val [DecidableEq X] (U : PowerQuot X) : U * 0 = 0 :=
  mem_ext_iff.mpr fun p ↦ by simp
@[simp] theorem add_eq_zero_iff [DecidableEq X] {U V : PowerQuot X} :
    U + V = 0 ↔ U = 0 ∧ V = 0 := by simp [eq_zero_iff, Finset.union_eq_empty]

@[simp] theorem mul_eq_zero_iff [DecidableEq X] {U V : PowerQuot X} :
    U * V = 0 ↔ U = 0 ∨ V = 0 := by
  rw [eq_zero_iff, eq_zero_iff, eq_zero_iff, ← not_iff_not, not_or]
  simp only [← Finset.nonempty_iff_ne_empty, Finset.Nonempty, ← mem_def]
  exact ⟨fun ⟨p, hp⟩ ↦ by rcases mem_mul.mp hp with ⟨a, ha, b, hb, _⟩; exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a * b, mem_mul.mpr ⟨a, ha, b, hb, rfl⟩⟩⟩

theorem natLE_iff_subset [DecidableEq X] {U V : PowerQuot X} :
    natLE U V ↔ U.toFinset ⊆ V.toFinset := by
  rw [natLE_iff, PowerQuot.ext_iff]; simp only [add_toFinset, Finset.union_eq_right]
theorem natLE_singleton_iff [DecidableEq X] {p : PQuot X} {U : PowerQuot X} :
    natLE (singleton p) U ↔ p ∈ U := natLE_iff_subset.trans Finset.singleton_subset_iff
@[simp] theorem singleton_mul_singleton [DecidableEq X] (p q : PQuot X) :
    singleton p * singleton q = singleton (p * q) := mem_ext_iff.mpr fun r ↦ by simp [eq_comm]

@[simp] theorem lift_single_eq [DecidableEq X] (w : FreeSemigroup X) :
    FreeSemigroup.lift (single (X := X)) w = singleWord w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => exact single_eq_singleWord a
  | ih2 a w _ ih =>
    rw [map_mul, FreeSemigroup.lift_of, ih, single_eq_singleWord]
    change singleton (PQuot.ofWord _) * singleton (PQuot.ofWord w) =
      singleton (PQuot.ofWord (FreeSemigroup.of a * w))
    rw [singleton_mul_singleton, PQuot.ofWord_mul]

theorem mem_finsetSum_iff [DecidableEq X] {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PowerQuot X) (p : PQuot X) : p ∈ finsetSum s hs f ↔ ∃ i ∈ s, p ∈ f i := by
  classical induction s using Finset.induction with
  | empty => cases hs with | intro _ h => exact (Finset.notMem_empty _ h).elim
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [Finset.mem_singleton]
    · rw [finsetSum_insert hne, mem_add, ih hne]; aesop

theorem eq_finsetSum_singleton [DecidableEq X] {U : PowerQuot X} (hU : U.toFinset.Nonempty) :
    U = finsetSum U.toFinset hU singleton := mem_ext_iff.mpr fun p ↦ by
  rw [mem_finsetSum_iff, mem_def]
  exact ⟨fun hp ↦ ⟨p, hp, by simp⟩, fun ⟨q, hq, eq⟩ ↦ (mem_singleton.mp eq) ▸ hq⟩

/-- Characterization of membership in `FreeSemigroup.lift σ w` for `σ : α → PowerQuot X`. -/
theorem mem_lift_iff [DecidableEq X] {α : Type*} (σ : α → PowerQuot X) (w : FreeSemigroup α)
    (p : PQuot X) : p ∈ FreeSemigroup.lift σ w ↔
      ∃ (gs : List (PQuot X)) (hne : gs ≠ []),
        List.Forall₂ (fun x q ↦ q ∈ σ x) w.toList gs ∧ listProd gs hne = p := by
  induction w using FreeSemigroup.recOnMul generalizing p with
  | ih1 a =>
    rw [FreeSemigroup.lift_of, FreeSemigroup.toList_of]; constructor
    · intro hp; exact ⟨[p], List.cons_ne_nil p [], List.Forall₂.cons hp List.Forall₂.nil, rfl⟩
    · rintro ⟨gs, _, hfor, rfl⟩; cases gs with | nil => cases hfor | cons q t => cases hfor with
        | cons hq ht => cases ht; exact hq
  | ih2 a w _ ih =>
    rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.toList_mul, FreeSemigroup.toList_of,
      List.singleton_append, mem_mul]; constructor
    · rintro ⟨q, hq, r, hr, rfl⟩; obtain ⟨gs, hne, hfor, rfl⟩ := (ih r).mp hr
      exact ⟨q :: gs, List.cons_ne_nil q gs, List.Forall₂.cons hq hfor, listProd_cons q hne⟩
    · rintro ⟨gs, _, hfor, rfl⟩; cases gs with | nil => cases hfor | cons q t => cases hfor with
        | cons hq ht =>
          have ht_ne : t ≠ [] := fun h ↦ by
            subst h; have hle := ht.length_eq; have := PQuot.one_le_length w
            rw [FreeSemigroup.length_toList] at hle; simp at hle; omega
          exact ⟨q, hq, listProd t ht_ne, (ih _).mpr ⟨t, ht_ne, ht, rfl⟩,
            (listProd_cons q ht_ne).symm⟩

theorem mem_realize_iff [DecidableEq X] {α : Type*} [DecidableEq α]
    (σ : α → PowerQuot X) (t : addIdempSemiring.Term α) (p : PQuot X) : p ∈ t.realize σ ↔
      ∃ w ∈ t.wordSupport, ∃ (gs : List (PQuot X)) (hne : gs ≠ []),
        List.Forall₂ (fun x q ↦ q ∈ σ x) w.toList gs ∧ listProd gs hne = p := by
  rw [realize_eq_finsetSum_wordSupport, mem_finsetSum_iff]
  exact exists_congr fun w ↦ and_congr Iff.rfl (mem_lift_iff σ w p)

private lemma forall₂_mem_of_mem {α β : Type*} {R : α → β → Prop} {l : List α}
    {gs : List β} (hfor : List.Forall₂ R l gs) {a : α} (ha : a ∈ l) : ∃ b ∈ gs, R a b := by
  induction hfor with | nil => cases ha | @cons x b _ _ hxb _ ih =>
    rcases List.mem_cons.mp ha with rfl | hl
    · exact ⟨b, by simp, hxb⟩
    · obtain ⟨b', hb', h⟩ := ih hl; exact ⟨b', List.mem_cons_of_mem b hb', h⟩

theorem lift_ne_zero_iff [DecidableEq X] {α : Type*} (σ : α → PowerQuot X)
    (w : FreeSemigroup α) : FreeSemigroup.lift σ w ≠ 0 ↔ ∀ a ∈ w.toList, σ a ≠ 0 := by
  constructor
  · intro hw a ha hzero; obtain ⟨p, hp⟩ := ne_zero_iff_nonempty.mp hw
    obtain ⟨gs, _, hfor, _⟩ := (mem_lift_iff σ w p).mp hp
    obtain ⟨q, _, hq⟩ := forall₂_mem_of_mem hfor ha; rw [hzero] at hq; exact notMem_zero q hq
  · intro hall
    have hfor_ex : ∀ l : List α, (∀ a ∈ l, σ a ≠ 0) → ∃ gs : List (PQuot X),
        List.Forall₂ (fun x q ↦ q ∈ σ x) l gs := fun l hl ↦ by
      induction l with | nil => exact ⟨[], List.Forall₂.nil⟩ | cons a t ih =>
        obtain ⟨q, hq⟩ := ne_zero_iff_nonempty.mp (hl a (by simp))
        obtain ⟨gs, hgs⟩ := ih fun b hb ↦ hl b (by simp [hb])
        exact ⟨q :: gs, List.Forall₂.cons hq hgs⟩
    obtain ⟨gs, hfor⟩ := hfor_ex w.toList hall
    have hne : gs ≠ [] := fun hnil ↦ by
      subst hnil; have hlen := hfor.length_eq; have := PQuot.one_le_length w
      rw [FreeSemigroup.length_toList] at hlen; simp at hlen; omega
    exact ne_zero_iff_nonempty.mpr ⟨listProd gs hne, (mem_lift_iff σ w _).mpr ⟨gs, hne, hfor, rfl⟩⟩

theorem realize_ne_zero_iff [DecidableEq X] {α : Type*} [DecidableEq α]
    (σ : α → PowerQuot X) (t : addIdempSemiring.Term α) :
    t.realize σ ≠ 0 ↔ ∃ w ∈ t.wordSupport, ∀ a ∈ w.toList, σ a ≠ 0 := by
  rw [ne_zero_iff_nonempty, realize_eq_finsetSum_wordSupport]
  simp only [Finset.Nonempty, ← mem_def, mem_finsetSum_iff]; constructor
  · rintro ⟨p, w, hw, hp⟩
    exact ⟨w, hw, (lift_ne_zero_iff σ w).mp (ne_zero_iff_nonempty.mpr ⟨p, hp⟩)⟩
  · rintro ⟨w, hw, hall⟩
    obtain ⟨p, hp⟩ := ne_zero_iff_nonempty.mp ((lift_ne_zero_iff σ w).mpr hall)
    exact ⟨p, w, hw, hp⟩

theorem mem_realize_single_id [DecidableEq X] (t : addIdempSemiring.Term X) (p : PQuot X) :
    p ∈ t.realize single ↔ ∃ w ∈ t.wordSupport, PQuot.ofWord w = p := by
  rw [realize_eq_finsetSum_wordSupport, mem_finsetSum_iff]
  refine exists_congr fun w ↦ and_congr Iff.rfl ?_
  rw [lift_single_eq, mem_singleWord, eq_comm]

end PowerQuot
end PowerQuotient

/-! ### Evaluation Extension (`ind:lem:evaluation`) and Finite Local Model (`ind:lem:local`) -/

section EvaluationAndLocalModel

/-- Absorbing top element `∞` in `Â_n = A_n^0`. -/
abbrev hatTop (n : ℕ) : HatMirrorWordSemiring n := ZeroAdjunction.of FlatWordSemiring.zero

/-- Non-top factor element in `Â_n = A_n^0`. -/
abbrev hatWord {n : ℕ} (w : FreeSemigroup ℕ)
    (hw : w ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))) : HatMirrorWordSemiring n :=
  ZeroAdjunction.of (FlatWordSemiring.word w hw)

theorem hatTop_def (n : ℕ) : hatTop n = ZeroAdjunction.of FlatWordSemiring.zero := rfl
theorem hatTop_ne_zero (n : ℕ) : hatTop n ≠ ZeroAdjunction.zero := ZeroAdjunction.of_ne_zero _
theorem hatWord_ne_zero {n : ℕ} (w : FreeSemigroup ℕ)
    (hw : w ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))) :
    hatWord w hw ≠ ZeroAdjunction.zero := ZeroAdjunction.of_ne_zero _
theorem hatWord_ne_hatTop {n : ℕ} (w : FreeSemigroup ℕ)
    (hw : w ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))) :
    hatWord w hw ≠ hatTop n :=
  fun h ↦ FlatWordSemiring.word_ne_zero w hw (zeroAdjunction_of_injective h)

private lemma flat_add_zero {n : ℕ} (y : MirrorWordFlatSemiring n) :
    y + (0 : MirrorWordFlatSemiring n) = 0 := by
  by_cases hy : y = 0; · subst hy; exact add_self _
  · exact FlatWordSemiring.add_eq_of_ne hy
private lemma flat_zero_add {n : ℕ} (y : MirrorWordFlatSemiring n) :
    (0 : MirrorWordFlatSemiring n) + y = 0 := by rw [add_comm, flat_add_zero]

@[simp] theorem hatTop_add_left {n : ℕ} (x : HatMirrorWordSemiring n) :
    hatTop n + x = hatTop n := by
  cases x with
  | zero => exact ZeroAdjunction.add_zero _
  | of y => rw [hatTop, ZeroAdjunction.of_add_of, ZeroAdjunction.of_inj, FlatWordSemiring.zero_eq,
      flat_zero_add]
@[simp] theorem add_hatTop_right {n : ℕ} (x : HatMirrorWordSemiring n) :
    x + hatTop n = hatTop n := by rw [add_comm, hatTop_add_left]
theorem hatTop_mul_of {n : ℕ} (y : MirrorWordFlatSemiring n) :
    hatTop n * ZeroAdjunction.of y = hatTop n := by
  rw [hatTop, ZeroAdjunction.of_mul_of, ZeroAdjunction.of_inj, FlatWordSemiring.zero_eq]
  exact @zero_mul _ _ y
theorem of_mul_hatTop {n : ℕ} (y : MirrorWordFlatSemiring n) :
    ZeroAdjunction.of y * hatTop n = hatTop n := by
  rw [hatTop, ZeroAdjunction.of_mul_of, ZeroAdjunction.of_inj, FlatWordSemiring.zero_eq]
  exact @mul_zero _ _ y
theorem hatTop_mul_hatTop (n : ℕ) : hatTop n * hatTop n = hatTop n := hatTop_mul_of _

/-- Evaluation of `overline{X^+}` into `Â_2` induced by `α : X → Â_2`. -/
noncomputable def evalPQuot {X : Type*} (α : X → HatMirrorWordSemiring 2) :
    PQuot X → HatMirrorWordSemiring 2
  | .short w _ => FreeSemigroup.lift α w
  | .long C _ => @ite _ (∃ x ∈ C, α x = ZeroAdjunction.zero) (Classical.propDecidable _)
      ZeroAdjunction.zero (hatTop 2)

theorem evalPQuot_long {X : Type*} (α : X → HatMirrorWordSemiring 2)
    (C : Finset X) (hne : C.Nonempty) : evalPQuot α (.long C hne) =
      @ite _ (∃ x ∈ C, α x = ZeroAdjunction.zero) (Classical.propDecidable _)
        ZeroAdjunction.zero (hatTop 2) := rfl
@[simp] theorem evalPQuot_short {X : Type*} (α : X → HatMirrorWordSemiring 2)
    (w : FreeSemigroup X) (hw : w.length ≤ 4) :
    evalPQuot α (.short w hw) = FreeSemigroup.lift α w := rfl

theorem evalPQuot_ofWord {X : Type*} [DecidableEq X] (α : X → HatMirrorWordSemiring 2)
    (w : FreeSemigroup X) : evalPQuot α (PQuot.ofWord w) = FreeSemigroup.lift α w := by
  classical dsimp only [PQuot.ofWord]; split_ifs with hw
  · rfl
  · rw [evalPQuot_long]
    by_cases hzero : ∃ x ∈ w.vars, α x = ZeroAdjunction.zero
    · obtain ⟨x, hx, hax⟩ := hzero
      simp only [show ∃ x ∈ w.vars, α x = ZeroAdjunction.zero from ⟨x, hx, hax⟩, ↓reduceIte]
      exact ((zeroAdjunction_lift_eq_zero_iff α w).mpr
        ⟨x, FreeSemigroup.mem_vars.mp hx, hax⟩).symm
    · simp only [hzero, ↓reduceIte]; push Not at hzero
      have hof : ∀ x : X, ∃ y : MirrorWordFlatSemiring 2, x ∈ w.vars → α x = ZeroAdjunction.of y :=
        fun x ↦ match h : α x with
          | .zero => ⟨FlatWordSemiring.zero, fun hx ↦ False.elim (hzero x hx h)⟩
          | .of y => ⟨y, fun _ ↦ rfl⟩
      choose g hg using hof
      have hlift :=
        zeroAdjunction_lift_eq_of (w := w) fun x hx ↦ hg x (FreeSemigroup.mem_vars.mpr hx)
      have hlen : 2 * 2 < w.toList.length := by rw [FreeSemigroup.length_toList]; omega
      rw [hlift, lift_mirrorWordFlat_eq_zero_of_length_gt (by decide : 1 ≤ 2) g w hlen]

theorem evalPQuot_mul {X : Type*} [DecidableEq X] (α : X → HatMirrorWordSemiring 2)
    (p q : PQuot X) : evalPQuot α (p * q) = evalPQuot α p * evalPQuot α q := by
  obtain ⟨u, rfl⟩ := PQuot.ofWord_surjective p; obtain ⟨v, rfl⟩ := PQuot.ofWord_surjective q
  rw [← PQuot.ofWord_mul, evalPQuot_ofWord, evalPQuot_ofWord, evalPQuot_ofWord, map_mul]

/-- Unique semiring extension `widehat{α} : P_X → Â_2` of `α : X → Â_2` (`ind:lem:evaluation`). -/
noncomputable def evalExtensionHom {X : Type*} [DecidableEq X] (α : X → HatMirrorWordSemiring 2) :
    PowerQuot X →[addIdempSemiring] HatMirrorWordSemiring 2 :=
  mkHom
    (fun U ↦ if h : U.toFinset.Nonempty then finsetSum U.toFinset h (evalPQuot α)
      else ZeroAdjunction.zero)
    (fun U V ↦ by
      classical by_cases hU : U.toFinset.Nonempty <;> by_cases hV : V.toFinset.Nonempty
      · have hUV : (U + V).toFinset.Nonempty := by
          rw [PowerQuot.add_toFinset]; exact hU.mono Finset.subset_union_left
        simp only [hUV, hU, hV, ↓reduceDIte]
        exact (finsetSum_congr hUV (hU.mono Finset.subset_union_left)
          (PowerQuot.add_toFinset U V) fun _ _ ↦ rfl).trans (finsetSum_union hU hV (evalPQuot α))
      · obtain rfl : V = 0 := PowerQuot.eq_zero_iff.mpr (Finset.not_nonempty_iff_eq_empty.mp hV)
        simp [hU]
      all_goals
        obtain rfl : U = 0 := PowerQuot.eq_zero_iff.mpr (Finset.not_nonempty_iff_eq_empty.mp hU)
        simp [hV])
    (fun U V ↦ by
      classical by_cases hU : U.toFinset.Nonempty <;> by_cases hV : V.toFinset.Nonempty
      · have hUV : (U * V).toFinset.Nonempty := by
          rw [← PowerQuot.ne_zero_iff_nonempty, ne_eq, PowerQuot.mul_eq_zero_iff]
          rw [← PowerQuot.ne_zero_iff_nonempty] at hU hV; push Not; exact ⟨hU, hV⟩
        simp only [hUV, hU, hV, ↓reduceDIte]; refine natLE_antisymm ?_ ?_
        · rw [finsetSum_natLE_iff]; intro p hp; change p ∈ U * V at hp
          rcases PowerQuot.mem_mul.mp hp with ⟨a, ha, b, hb, rfl⟩; rw [evalPQuot_mul]
          exact natLE_trans (mul_natLE_mul_right (natLE_finsetSum hU _ ha) _)
            (mul_natLE_mul_left _ (natLE_finsetSum hV _ hb))
        · rw [finsetSum_mul, finsetSum_natLE_iff]; intro a ha
          rw [mul_finsetSum, finsetSum_natLE_iff]; intro b hb; rw [← evalPQuot_mul]
          exact natLE_finsetSum hUV _ (PowerQuot.mem_mul.mpr ⟨a, ha, b, hb, rfl⟩)
      · obtain rfl : V = 0 := PowerQuot.eq_zero_iff.mpr (Finset.not_nonempty_iff_eq_empty.mp hV)
        simp
      all_goals
        obtain rfl : U = 0 := PowerQuot.eq_zero_iff.mpr (Finset.not_nonempty_iff_eq_empty.mp hU)
        simp)

@[simp] theorem evalExtensionHom_zero {X : Type*} [DecidableEq X]
    (α : X → HatMirrorWordSemiring 2) : evalExtensionHom α 0 = ZeroAdjunction.zero := by
  simp [evalExtensionHom]
@[simp] theorem evalExtensionHom_add {X : Type*} [DecidableEq X]
    (α : X → HatMirrorWordSemiring 2) (U V : PowerQuot X) :
    evalExtensionHom α (U + V) = evalExtensionHom α U + evalExtensionHom α V :=
  hom_map_add (evalExtensionHom α) U V
@[simp] theorem evalExtensionHom_mul {X : Type*} [DecidableEq X]
    (α : X → HatMirrorWordSemiring 2) (U V : PowerQuot X) :
    evalExtensionHom α (U * V) = evalExtensionHom α U * evalExtensionHom α V :=
  hom_map_mul (evalExtensionHom α) U V
@[simp] theorem evalExtensionHom_singleton {X : Type*} [DecidableEq X]
    (α : X → HatMirrorWordSemiring 2) (p : PQuot X) :
    evalExtensionHom α (PowerQuot.singleton p) = evalPQuot α p := by
  simp [evalExtensionHom, PowerQuot.singleton]
@[simp] theorem evalExtensionHom_single {X : Type*} [DecidableEq X]
    (α : X → HatMirrorWordSemiring 2) (x : X) :
    evalExtensionHom α (PowerQuot.single x) = α x := by
  rw [PowerQuot.single_eq_singleWord, PowerQuot.singleWord_def, evalExtensionHom_singleton,
    evalPQuot_ofWord, FreeSemigroup.lift_of]
@[simp] theorem evalExtensionHom_singleWord {X : Type*} [DecidableEq X]
    (α : X → HatMirrorWordSemiring 2) (w : FreeSemigroup X) :
    evalExtensionHom α (PowerQuot.singleWord w) = FreeSemigroup.lift α w := by
  rw [PowerQuot.singleWord_def, evalExtensionHom_singleton, evalPQuot_ofWord]

theorem evalExtensionHom_unique {X : Type*} [DecidableEq X]
    (α : X → HatMirrorWordSemiring 2)
    (φ : PowerQuot X →[addIdempSemiring] HatMirrorWordSemiring 2)
    (hzero : φ 0 = ZeroAdjunction.zero) (hsingle : ∀ x : X, φ (PowerQuot.single x) = α x) :
    φ = evalExtensionHom α := by
  ext U; by_cases hU : U.toFinset.Nonempty
  · have hsing : ∀ p : PQuot X, φ (PowerQuot.singleton p) = evalPQuot α p := fun p ↦ by
      obtain ⟨w, rfl⟩ := PQuot.ofWord_surjective p
      rw [← PowerQuot.singleWord_def, ← PowerQuot.lift_single_eq w, evalPQuot_ofWord]
      induction w using FreeSemigroup.recOnMul with
      | ih1 a => rw [FreeSemigroup.lift_of, FreeSemigroup.lift_of]; exact hsingle a
      | ih2 a w _ ih =>
        rw [map_mul, FreeSemigroup.lift_of, hom_map_mul φ, ih, hsingle a, map_mul,
          FreeSemigroup.lift_of]
    nth_rw 1 [PowerQuot.eq_finsetSum_singleton hU]
    rw [hom_map_finsetSum φ U.toFinset hU PowerQuot.singleton]
    have hRHS : evalExtensionHom α U = finsetSum U.toFinset hU (evalPQuot α) := by
      dsimp only [evalExtensionHom, mkHom_apply]; simp only [hU, ↓reduceDIte]
    rw [hRHS]; exact finsetSum_congr hU hU rfl fun p _ ↦ hsing p
  · rw [PowerQuot.eq_zero_iff.mpr (Finset.not_nonempty_iff_eq_empty.mp hU), hzero,
      evalExtensionHom_zero]

theorem evalExtensionHom_natLE_of_mem {X : Type*} [DecidableEq X]
    (α : X → HatMirrorWordSemiring 2) {U : PowerQuot X} {p : PQuot X} (hp : p ∈ U) :
    natLE (evalPQuot α p) (evalExtensionHom α U) := by
  have hU : U.toFinset.Nonempty := ⟨p, hp⟩
  have hRHS : evalExtensionHom α U = finsetSum U.toFinset hU (evalPQuot α) := by
    dsimp only [evalExtensionHom, mkHom_apply]; simp only [hU, ↓reduceDIte]
  rw [hRHS]; exact natLE_finsetSum hU (evalPQuot α) hp

theorem evalExtensionHom_const_hatTop {X : Type*} [DecidableEq X] (U : PowerQuot X) :
    evalExtensionHom (fun _ : X ↦ hatTop 2) U =
      if U = 0 then ZeroAdjunction.zero else hatTop 2 := by
  by_cases hU : U = 0
  · subst hU; simp
  · simp only [hU, ↓reduceIte]; obtain ⟨p, hp⟩ := PowerQuot.ne_zero_iff_nonempty.mp hU
    have hp_val : evalPQuot (fun _ : X ↦ hatTop 2) p = hatTop 2 := by
      obtain ⟨w, rfl⟩ := PQuot.ofWord_surjective p; clear hp; rw [evalPQuot_ofWord]
      induction w using FreeSemigroup.recOnMul with
      | ih1 a => rw [FreeSemigroup.lift_of]
      | ih2 a w _ ih => rw [map_mul, FreeSemigroup.lift_of, ih, hatTop_mul_hatTop]
    have hle := evalExtensionHom_natLE_of_mem (fun _ : X ↦ hatTop 2) hp
    rw [hp_val, natLE_iff, hatTop_add_left] at hle; exact hle.symm

@[simp] theorem evalExtensionHom_realize_single {X α : Type*} [DecidableEq X]
    (β : X → HatMirrorWordSemiring 2) (σ : α → X) (t : addIdempSemiring.Term α) :
    evalExtensionHom β (t.realize (PowerQuot.single ∘ σ)) = t.realize (β ∘ σ) :=
  (HomClass.realize_term (evalExtensionHom β)).symm.trans
    (congrArg (fun f ↦ t.realize f) (funext fun i ↦ evalExtensionHom_single β (σ i)))

/-- Generating relation of `Theta_{k, X}`: substitution instances of `≤ k`-var identities
of `Â_2`. -/
def localGenRel (k : ℕ) (X : Type*) [DecidableEq X] (U V : PowerQuot X) : Prop :=
  ∃ e ∈ finEquationsLe k (finEqTheory addIdempSemiring (HatMirrorWordSemiring 2)),
    ∃ σ : Fin e.1 → PowerQuot X, e.2.1.realize σ = U ∧ e.2.2.realize σ = V

theorem localGenRel_iff {k : ℕ} {X : Type*} [DecidableEq X] {U V : PowerQuot X} :
    localGenRel k X U V ↔
      ∃ e ∈ finEquationsLe k (finEqTheory addIdempSemiring (HatMirrorWordSemiring 2)),
        ∃ σ : Fin e.1 → PowerQuot X, e.2.1.realize σ = U ∧ e.2.2.realize σ = V := Iff.rfl

/-- The local congruence `Theta_{k, X}` on `P_X`. -/
def localCongruence (k : ℕ) (X : Type*) [DecidableEq X] :
    addIdempSemiring.Congruence (PowerQuot X) := Congruence.conGen (localGenRel k X)
theorem localCongruence_eq_conGen (k : ℕ) (X : Type*) [DecidableEq X] :
    localCongruence k X = Congruence.conGen (localGenRel k X) := rfl

/-- The finite local quotient semiring `D_{k, X} = P_X / Theta_{k, X}` (`ind:lem:local`). -/
def LocalQuotient (k : ℕ) (X : Type*) [DecidableEq X] : Type _ := (localCongruence k X).Quotient
theorem localQuotient_def (k : ℕ) (X : Type*) [DecidableEq X] :
    LocalQuotient k X = (localCongruence k X).Quotient := rfl

instance instStructureLocalQuotient (k : ℕ) (X : Type*) [DecidableEq X] :
    addIdempSemiring.Structure (LocalQuotient k X) := (localCongruence k X).instStructureQuotient
noncomputable instance instAddIdempSemiringLocalQuotient (k : ℕ) (X : Type*) [DecidableEq X] :
    AddIdempSemiring (LocalQuotient k X) := addIdempSemiringOfCongruence (localCongruence k X)
instance instCompatibleLocalQuotient (k : ℕ) (X : Type*) [DecidableEq X] :
    CompatibleAddIdempSemiring (LocalQuotient k X) :=
  compatible_addIdempSemiringOfCongruence (localCongruence k X)

theorem toStructure_localQuotient_eq (k : ℕ) (X : Type*) [DecidableEq X] :
    @toStructure (LocalQuotient k X) (instAddIdempSemiringLocalQuotient k X) =
      instStructureLocalQuotient k X := by
  ext n f xs
  · cases f with
    | add => change xs 0 + xs 1 = Structure.funMap addIdempAddFunc xs
             rw [CompatibleAddIdempSemiring.funMap_add]
    | mul => change xs 0 * xs 1 = Structure.funMap addIdempMulFunc xs
             rw [CompatibleAddIdempSemiring.funMap_mul]
  · exact Empty.elim f

theorem bundled_localQuotient_eq (k : ℕ) (X : Type*) [DecidableEq X] :
    bundled (LocalQuotient k X) =
      Bundled.of (c := addIdempSemiring.Structure) (LocalQuotient k X) :=
  congrArg (fun str ↦ (⟨LocalQuotient k X, str⟩ : Bundled.{_} addIdempSemiring.Structure))
    (toStructure_localQuotient_eq k X)

/-- `D_{k, X}` is finite whenever `X` is finite (`ind:lem:local`). -/
instance finite_localQuotient (k : ℕ) (X : Type*) [DecidableEq X] [Finite X] :
    Finite (LocalQuotient k X) :=
  Finite.of_surjective (localCongruence k X).quotMk (localCongruence k X).quotMk_surjective

/-- `D_{k, X}` satisfies every identity of `Â_2` using at most `k` variables (`ind:lem:local`). -/
theorem satisfiesEquation_localQuotient_of_mem {k : ℕ} {X : Type*} [DecidableEq X]
    {e : addIdempSemiring.FinEquation}
    (he : e ∈ finEquationsLe k (finEqTheory addIdempSemiring (HatMirrorWordSemiring 2))) :
    SatisfiesEquation (LocalQuotient k X) e.2.1 e.2.2 := by
  intro u; dsimp only [LocalQuotient] at u ⊢
  choose σ hσ using fun i ↦ (localCongruence k X).quotMk_surjective (u i)
  have hu : (localCongruence k X).quotMk ∘ σ = u := funext hσ
  change Term.realize u e.2.1 = Term.realize u e.2.2
  rw [← hu, Congruence.realize_term_quotMk, Congruence.realize_term_quotMk,
    Congruence.quotMk_eq_iff]
  exact Congruence.le_conGen_of_rel ⟨e, he, σ, rfl, rfl⟩

/-- Any `Theta_{k, X}`-congruent pair has equal value under `α : X → Â_2` (`ind:lem:local`). -/
theorem evalExtension_eq_of_localCongruence {k : ℕ} {X : Type*} [DecidableEq X]
    {U V : PowerQuot X} (h : localCongruence k X U V) (α : X → HatMirrorWordSemiring 2) :
    evalExtensionHom α U = evalExtensionHom α V := by
  have hle : localCongruence k X ≤ Congruence.ker (evalExtensionHom α) := by
    rw [localCongruence, Congruence.conGen_le_iff]
    rintro _ _ ⟨e, he, σ, rfl, rfl⟩
    rw [Congruence.ker_rel, ← HomClass.realize_term (evalExtensionHom α),
      ← HomClass.realize_term (evalExtensionHom α)]
    exact he.1 (evalExtensionHom α ∘ σ)
  exact hle h

end EvaluationAndLocalModel

end Papers.arxiv_2610_23478
