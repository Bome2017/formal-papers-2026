module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna D'Agostino, Andrea Paradiso,
   "Finite-State Transducers in the Wheeler Setting", arXiv:2606.29405,
   https://arxiv.org/abs/2606.29405. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.DFA
public import Mathlib.Computability.MyhillNerode
public import Papers.arxiv_2606_29405.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Myhill–Nerode Characterization of Wheeler Languages

This module connects `PartialDFA` to Mathlib's `DFA` / `Language.IsRegular` and Cslib's
`Language.NerodeCongruence`, and proves the monotone-sequence Myhill–Nerode characterization of
Wheeler languages used in Section 3.1 (`main.tex:369-372`, `511-512`) and Remark `rem:not_all`
(`main.tex:1186`, `1217`):

## Main definitions

- `PartialDFA.toDFA`: totalization of a partial DFA via an `Option Q` sink state.
- `nerodeEquiv`: universe-polymorphic Myhill–Nerode right congruence `L.leftQuotient u =
  L.leftQuotient v`.
- `convexNerodeSetoid`: the convex refinement of `nerodeEquiv` on `Pref(L)`.

## Main results

- `PartialDFA.accepts_isRegular`: every finite partial DFA recognizes a regular language.
- `isWheelerLanguage_iff_isRegular_and_monotone_eventually_nerode`: a language `L ⊆ α*` is
  Wheeler iff `L` is regular and every co-lexicographically monotone sequence in `Pref(L)` is
  eventually constant modulo Myhill–Nerode equivalence.
- `isWheelerLanguage_unary_iff_finite_or_cofinite`: over a unary alphabet, a language is Wheeler
  iff it is finite or cofinite (used in Remark `rem:not_all`, `main.tex:1217`).
-/

public section

namespace Papers.arxiv_2606_29405

universe u v

/-! ### Totalization of Partial DFAs and Regularity -/

namespace PartialDFA

variable {α : Type u} {Q : Type v}

/-- Totalize a partial DFA `A` into a Mathlib `DFA α (Option Q)` by adding a dead sink `none`. -/
def toDFA (A : PartialDFA α Q) : DFA α (Option Q) where
  step o a := o.bind (fun q ↦ A.step q a)
  start := some A.start
  accept := {o | ∃ q ∈ A.accept, o = some q}

theorem toDFA_evalFrom_none (A : PartialDFA α Q) (w : List α) :
    A.toDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    exact ih

theorem toDFA_evalFrom_some (A : PartialDFA α Q) (q : Q) (w : List α) :
    A.toDFA.evalFrom (some q) w = A.evalFrom q w := by
  induction w generalizing q with
  | nil => simp [DFA.evalFrom_nil]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, evalFrom_cons]
    change A.toDFA.evalFrom (A.step q a) w = _
    cases h : A.step q a with
    | none => simpa using A.toDFA_evalFrom_none w
    | some q' => simpa using ih q'

theorem toDFA_eval (A : PartialDFA α Q) (w : List α) :
    A.toDFA.eval w = A.eval w := by
  rw [PartialDFA.eval_eq_evalFrom]
  exact A.toDFA_evalFrom_some A.start w

theorem toDFA_accepts (A : PartialDFA α Q) :
    A.toDFA.accepts = A.accepts := by
  ext w
  rw [DFA.mem_accepts, PartialDFA.mem_accepts, toDFA_eval]
  change (∃ q ∈ A.accept, A.eval w = some q) ↔ ∃ q ∈ A.accept, A.eval w = some q
  rfl

/-- Every finite partial DFA recognizes a regular language in Mathlib's `Language.IsRegular`. -/
theorem accepts_isRegular [Finite Q] (A : PartialDFA α Q) : A.accepts.IsRegular := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let A' : PartialDFA α (Fin n) := A.reindex e
  have hacc : A'.accepts = A.accepts := A.reindex_accepts e
  rw [← hacc, ← A'.toDFA_accepts]
  exact ⟨Option (Fin n), inferInstance, A'.toDFA, rfl⟩

end PartialDFA

theorem IsWheelerLanguage.isRegular {α : Type u} [LinearOrder α] {L : Language α}
    (hW : IsWheelerLanguage L) : L.IsRegular := by
  obtain ⟨Q, A, hA, rfl⟩ := isWheelerLanguage_iff.mp hW
  have : Finite Q := (PartialDFA.isWheelerDFA_iff.mp hA).1
  exact A.accepts_isRegular

/-! ### Myhill–Nerode Equivalence and Convex Refinement on `Pref(L)` -/

/-- Universe-polymorphic Myhill–Nerode equivalence `u ≡_L v` via `Language.leftQuotient`. -/
def nerodeEquiv {α : Type u} (L : Language α) (u v : List α) : Prop :=
  L.leftQuotient u = L.leftQuotient v

theorem nerodeEquiv_iff {α : Type u} {L : Language α} {u v : List α} :
    nerodeEquiv L u v ↔ ∀ w : List α, u ++ w ∈ L ↔ v ++ w ∈ L := by
  rw [nerodeEquiv]
  constructor
  · intro h w
    rw [← Language.mem_leftQuotient, ← Language.mem_leftQuotient, h]
  · intro h
    ext w
    simpa [Language.mem_leftQuotient] using h w

/-- Agreement between `nerodeEquiv` and `Cslib`'s `Language.NerodeCongruence` on `Type 0`. -/
theorem nerodeEquiv_iff_cslib {α : Type} {L : Language α} {u v : List α} :
    nerodeEquiv L u v ↔ (L.NerodeCongruence).r u v := by
  rw [nerodeEquiv_iff]
  rfl

theorem nerodeEquiv_refl {α : Type u} (L : Language α) (u : List α) : nerodeEquiv L u u := by
  rw [nerodeEquiv]

theorem nerodeEquiv_symm {α : Type u} {L : Language α} {u v : List α}
    (h : nerodeEquiv L u v) : nerodeEquiv L v u := by
  rw [nerodeEquiv] at h ⊢; exact h.symm

theorem nerodeEquiv_trans {α : Type u} {L : Language α} {u v w : List α}
    (h1 : nerodeEquiv L u v) (h2 : nerodeEquiv L v w) : nerodeEquiv L u w := by
  rw [nerodeEquiv] at h1 h2 ⊢; exact h1.trans h2

theorem nerodeEquiv_append_right {α : Type u} {L : Language α} {u v : List α}
    (h : nerodeEquiv L u v) (w : List α) : nerodeEquiv L (u ++ w) (v ++ w) := by
  rw [nerodeEquiv, Language.leftQuotient_append, Language.leftQuotient_append, nerodeEquiv.mp h]
where
  nerodeEquiv.mp {x y : List α} (hxy : nerodeEquiv L x y) : L.leftQuotient x = L.leftQuotient y :=
    hxy

theorem nerodeEquiv_mem_prefSet_iff {α : Type u} {L : Language α} {u v : List α}
    (h : nerodeEquiv L u v) (a : α) :
    u ++ [a] ∈ prefSet (L : Set (List α)) ↔ v ++ [a] ∈ prefSet (L : Set (List α)) := by
  have h1 : u ++ [a] ∈ prefSet (L : Set (List α)) ↔ ∃ w, (u ++ [a]) ++ w ∈ L :=
    @mem_prefSet α (L : Set (List α)) (u ++ [a])
  have h2 : v ++ [a] ∈ prefSet (L : Set (List α)) ↔ ∃ w, (v ++ [a]) ++ w ∈ L :=
    @mem_prefSet α (L : Set (List α)) (v ++ [a])
  rw [h1, h2]
  refine exists_congr fun w ↦ ?_
  rw [List.append_assoc, List.append_assoc]
  exact nerodeEquiv_iff.mp h ([a] ++ w)

/-- Convex Myhill–Nerode relation on `Pref(L)`: `u ≈ v` iff every word in `[u, v]± ∩ Pref(L)` is
Myhill–Nerode equivalent to `u`. -/
def convexNerodeRel {α : Type u} [LinearOrder α] (L : Language α)
    (u v : prefSet (L : Set (List α))) : Prop :=
  ∀ w ∈ colexUIcc (prefSet (L : Set (List α))) u.1 v.1, nerodeEquiv L u.1 w

theorem convexNerodeRel_nerode {α : Type u} [LinearOrder α] {L : Language α}
    {u v : prefSet (L : Set (List α))} (h : convexNerodeRel L u v) :
    nerodeEquiv L u.1 v.1 :=
  h v.1 (right_mem_colexUIcc v.2)

theorem convexNerodeRel_equivalence {α : Type u} [LinearOrder α] (L : Language α) :
    Equivalence (convexNerodeRel L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u w hw
    have hw' := mem_colexUIcc.mp hw
    have huw : w = u.1 := by
      rcases hw'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact colexLE_antisymm h2 h1
    rw [huw]
    exact nerodeEquiv_refl L u.1
  · intro u v h w hw
    have huv : nerodeEquiv L u.1 v.1 := convexNerodeRel_nerode h
    have hw' : w ∈ colexUIcc (prefSet (L : Set (List α))) u.1 v.1 := mem_colexUIcc_comm.mp hw
    exact nerodeEquiv_trans (nerodeEquiv_symm huv) (h w hw')
  · intro u v x huv hvx w hw
    rcases colexUIcc_subset_union u.1 v.1 x.1 hw with hw1 | hw2
    · exact huv w hw1
    · exact nerodeEquiv_trans (convexNerodeRel_nerode huv) (hvx w hw2)

/-- Setoid induced by the convex Myhill–Nerode relation on `Pref(L)`. -/
def convexNerodeSetoid {α : Type u} [LinearOrder α] (L : Language α) :
    Setoid (prefSet (L : Set (List α))) where
  r := convexNerodeRel L
  iseqv := convexNerodeRel_equivalence L

private theorem convexNerodeRel_right_invariant {α : Type u} [LinearOrder α] {L : Language α}
    {u v : prefSet (L : Set (List α))} (h : convexNerodeRel L u v) (a : α)
    (hu : u.1 ++ [a] ∈ prefSet (L : Set (List α)))
    (hv : v.1 ++ [a] ∈ prefSet (L : Set (List α))) :
    convexNerodeRel L ⟨u.1 ++ [a], hu⟩ ⟨v.1 ++ [a], hv⟩ := by
  intro w hw
  have hw' := mem_colexUIcc.mp hw
  rcases hw'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨t, rfl, ht1, ht2⟩ := exists_append_right_of_colexLE_between h1 h2
    have htP : t ∈ prefSet (L : Set (List α)) := prefSet_prefix_closed hw'.1
    have htI : t ∈ colexUIcc (prefSet (L : Set (List α))) u.1 v.1 :=
      mem_colexUIcc.mpr ⟨htP, Or.inl ⟨ht1, ht2⟩⟩
    exact nerodeEquiv_append_right (h t htI) [a]
  · obtain ⟨t, rfl, ht1, ht2⟩ := exists_append_right_of_colexLE_between h1 h2
    have htP : t ∈ prefSet (L : Set (List α)) := prefSet_prefix_closed hw'.1
    have htI : t ∈ colexUIcc (prefSet (L : Set (List α))) u.1 v.1 :=
      mem_colexUIcc.mpr ⟨htP, Or.inr ⟨ht1, ht2⟩⟩
    exact nerodeEquiv_append_right (h t htI) [a]

private theorem convexNerode_finite_of_regular_and_monotone {α : Type u} [LinearOrder α]
    {L : Language α} (hreg : L.IsRegular)
    (hmono : ∀ s : ℕ → List α, (∀ n, s n ∈ prefSet (L : Set (List α))) →
      IsColexMonotoneSeq s → ∃ N, ∀ i ≥ N, ∀ j ≥ N, nerodeEquiv L (s i) (s j)) :
    Finite (Quotient (convexNerodeSetoid L)) := by
  classical
  by_contra hinf
  have : Infinite (Quotient (convexNerodeSetoid L)) := not_finite_iff_infinite.mp hinf
  have hrange_fin : (Set.range L.leftQuotient).Finite :=
    (Language.isRegular_iff_finite_range_leftQuotient).mp hreg
  let f : Quotient (convexNerodeSetoid L) → Set.range L.leftQuotient :=
    Quotient.lift (fun u ↦ ⟨L.leftQuotient u.1, u.1, rfl⟩) fun u v huv ↦ by
      ext1; exact convexNerodeRel_nerode huv
  have : Finite (Set.range L.leftQuotient) := hrange_fin
  obtain ⟨y, hy_inf⟩ := Finite.exists_infinite_fiber f
  have : Infinite {q : Quotient (convexNerodeSetoid L) // f q = y} := hy_inf
  let gEmb := Infinite.natEmbedding {q : Quotient (convexNerodeSetoid L) // f q = y}
  let g : ℕ → {q : Quotient (convexNerodeSetoid L) // f q = y} := gEmb
  have hg_inj : Function.Injective g := gEmb.injective
  let rep : ℕ → prefSet (L : Set (List α)) := fun n ↦ (Quotient.exists_rep (g n).1).choose
  have hrep_eq : ∀ n, Quotient.mk (convexNerodeSetoid L) (rep n) = (g n).1 :=
    fun n ↦ (Quotient.exists_rep (g n).1).choose_spec
  have hrep_inj : Function.Injective (fun n ↦ ColexWord.mk (rep n).1) := by
    intro i j hij
    have hval : rep i = rep j := Subtype.ext (ColexWord.mk.inj hij)
    apply hg_inj
    apply Subtype.ext
    rw [← hrep_eq i, ← hrep_eq j, hval]
  have hrep_ner : ∀ i j, nerodeEquiv L (rep i).1 (rep j).1 := by
    intro i j
    have hi : f (g i).1 = y := (g i).2
    have hj : f (g j).1 = y := (g j).2
    have hfi : (f (g i).1).1 = L.leftQuotient (rep i).1 := by rw [← hrep_eq i]; rfl
    have hfj : (f (g j).1).1 = L.leftQuotient (rep j).1 := by rw [← hrep_eq j]; rfl
    rw [nerodeEquiv, ← hfi, ← hfj, hi, hj]
  have hrep_not_conv : ∀ i j, i ≠ j → ¬ convexNerodeRel L (rep i) (rep j) := by
    intro i j hij hrel
    apply hij
    apply hg_inj
    apply Subtype.ext
    rw [← hrep_eq i, ← hrep_eq j]
    exact Quotient.sound hrel
  obtain ⟨φ, hφ_strict, hsub⟩ := exists_strictMono_or_strictAnti_subseq hrep_inj
  have hwitness : ∀ i : ℕ, ∃ b ∈ prefSet (L : Set (List α)),
      (colexLT (rep (φ i)).1 b ∧ colexLT b (rep (φ (i + 1))).1 ∨
       colexLT (rep (φ (i + 1))).1 b ∧ colexLT b (rep (φ i)).1) ∧
      ¬ nerodeEquiv L (rep (φ i)).1 b := by
    intro i
    have hne : φ i ≠ φ (i + 1) := (hφ_strict (Nat.lt_succ_self i)).ne
    have hnc := hrep_not_conv (φ i) (φ (i + 1)) hne
    unfold convexNerodeRel at hnc
    push Not at hnc
    obtain ⟨b, hbI, hbnot⟩ := hnc
    have hbI' := mem_colexUIcc.mp hbI
    have hneq1 : b ≠ (rep (φ i)).1 := fun h ↦ hbnot (h ▸ nerodeEquiv_refl L _)
    have hneq2 : b ≠ (rep (φ (i + 1))).1 := fun h ↦ hbnot (h ▸ hrep_ner (φ i) (φ (i + 1)))
    refine ⟨b, hbI'.1, ?_, hbnot⟩
    rcases hbI'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact ⟨(colexLE_iff_lt_or_eq.mp h1).resolve_right (Ne.symm hneq1),
        (colexLE_iff_lt_or_eq.mp h2).resolve_right hneq2⟩
    · right
      exact ⟨(colexLE_iff_lt_or_eq.mp h1).resolve_right (Ne.symm hneq2),
        (colexLE_iff_lt_or_eq.mp h2).resolve_right hneq1⟩
  choose b hbP hbbet hbnot using hwitness
  let seq : ℕ → List α := fun n ↦ if n % 2 = 0 then (rep (φ (n / 2))).1 else b (n / 2)
  have hseqP : ∀ n, seq n ∈ prefSet (L : Set (List α)) := by
    intro n
    dsimp only [seq]
    split_ifs
    · exact (rep (φ (n / 2))).2
    · exact hbP (n / 2)
  have hseq_mono : IsColexMonotoneSeq seq := by
    rw [isColexMonotoneSeq_iff]
    rcases hsub with hinc | hdec
    · left
      have hstep : ∀ n, colexLT (seq n) (seq (n + 1)) := by
        intro n
        have hlt_pair : colexLT (rep (φ (n / 2))).1 (rep (φ (n / 2 + 1))).1 :=
          colexWord_lt_iff.mp (hinc (Nat.lt_succ_self (n / 2)))
        have hbet_pos : colexLT (rep (φ (n / 2))).1 (b (n / 2)) ∧
            colexLT (b (n / 2)) (rep (φ (n / 2 + 1))).1 := by
          rcases hbbet (n / 2) with h | ⟨h1, h2⟩
          · exact h
          · exact (colexLT_asymm hlt_pair (colexLT_trans h1 h2)).elim
        by_cases hpar : n % 2 = 0
        · have hpar1 : (n + 1) % 2 ≠ 0 := by omega
          have hdiv : (n + 1) / 2 = n / 2 := by omega
          simp only [seq, hpar, hpar1, hdiv, ite_true, ite_false]
          exact hbet_pos.1
        · have hpar1 : (n + 1) % 2 = 0 := by omega
          have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
          simp only [seq, hpar, hpar1, hdiv, ite_true, ite_false]
          exact hbet_pos.2
      have hsm : StrictMono (fun n ↦ ColexWord.mk (seq n)) :=
        strictMono_nat_of_lt_succ fun n ↦ colexWord_lt_iff.mpr (hstep n)
      intro i j hij
      exact colexWord_le_iff.mp (hsm.monotone hij)
    · right
      have hstep : ∀ n, colexLT (seq (n + 1)) (seq n) := by
        intro n
        have hlt_pair : colexLT (rep (φ (n / 2 + 1))).1 (rep (φ (n / 2))).1 :=
          colexWord_lt_iff.mp (hdec (Nat.lt_succ_self (n / 2)))
        have hbet_neg : colexLT (rep (φ (n / 2 + 1))).1 (b (n / 2)) ∧
            colexLT (b (n / 2)) (rep (φ (n / 2))).1 := by
          rcases hbbet (n / 2) with ⟨h1, h2⟩ | h
          · exact (colexLT_asymm hlt_pair (colexLT_trans h1 h2)).elim
          · exact h
        by_cases hpar : n % 2 = 0
        · have hpar1 : (n + 1) % 2 ≠ 0 := by omega
          have hdiv : (n + 1) / 2 = n / 2 := by omega
          simp only [seq, hpar, hpar1, hdiv, ite_true, ite_false]
          exact hbet_neg.2
        · have hpar1 : (n + 1) % 2 = 0 := by omega
          have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
          simp only [seq, hpar, hpar1, hdiv, ite_true, ite_false]
          exact hbet_neg.1
      have hsa : StrictAnti (fun n ↦ ColexWord.mk (seq n)) :=
        strictAnti_nat_of_succ_lt fun n ↦ colexWord_lt_iff.mpr (hstep n)
      intro i j hij
      exact colexWord_le_iff.mp (hsa.antitone hij)
  obtain ⟨N, hN⟩ := hmono seq hseqP hseq_mono
  have h1 := hN (2 * N) (by omega) (2 * N + 1) (by omega)
  have hmod1 : (2 * N) % 2 = 0 := by omega
  have hmod2 : (2 * N + 1) % 2 ≠ 0 := by omega
  have hdiv1 : (2 * N) / 2 = N := by omega
  have hdiv2 : (2 * N + 1) / 2 = N := by omega
  simp only [seq, hmod1, hmod2, hdiv1, hdiv2, ite_true, ite_false] at h1
  exact hbnot N h1

/-- Quotient partial DFA built from the convex Myhill–Nerode congruence on `Pref(L)` for nonempty
`L`. -/
private noncomputable def convexNerodeDFA {α : Type u} [LinearOrder α] (L : Language α)
    (hne : L.Nonempty) : PartialDFA α (Quotient (convexNerodeSetoid L)) where
  start := Quotient.mk (convexNerodeSetoid L) ⟨[], nil_mem_prefSet_iff.mpr hne⟩
  step q a :=
    Quotient.liftOn q
      (fun u ↦ by
        classical
        exact if h : u.1 ++ [a] ∈ prefSet (L : Set (List α)) then
          some (Quotient.mk (convexNerodeSetoid L) ⟨u.1 ++ [a], h⟩)
        else none)
      (fun u v huv ↦ by
        classical
        have hiff : u.1 ++ [a] ∈ prefSet (L : Set (List α)) ↔
            v.1 ++ [a] ∈ prefSet (L : Set (List α)) :=
          nerodeEquiv_mem_prefSet_iff (convexNerodeRel_nerode huv) a
        by_cases hu : u.1 ++ [a] ∈ prefSet (L : Set (List α))
        · have hv : v.1 ++ [a] ∈ prefSet (L : Set (List α)) := hiff.mp hu
          simp only [hu, hv, ↓reduceDIte, Option.some.injEq]
          exact Quotient.sound (convexNerodeRel_right_invariant huv a hu hv)
        · have hv : v.1 ++ [a] ∉ prefSet (L : Set (List α)) := fun h ↦ hu (hiff.mpr h)
          simp only [hu, hv, ↓reduceDIte])
  accept := {q | Quotient.liftOn q (fun u ↦ u.1 ∈ L) fun u v huv ↦ by
    have h := nerodeEquiv_iff.mp (convexNerodeRel_nerode huv) []
    simpa using propext h}

private theorem convexNerodeDFA_eval {α : Type u} [LinearOrder α] (L : Language α)
    (hne : L.Nonempty) (w : List α) :
    (convexNerodeDFA L hne).eval w = by
      classical
      exact if h : w ∈ prefSet (L : Set (List α)) then
        some (Quotient.mk (convexNerodeSetoid L) ⟨w, h⟩)
      else none := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    have h0 : ([] : List α) ∈ prefSet (L : Set (List α)) := nil_mem_prefSet_iff.mpr hne
    simp [convexNerodeDFA, h0]
  | append_singleton w a ih =>
    rw [PartialDFA.eval_append_singleton, ih]
    by_cases hw : w ∈ prefSet (L : Set (List α))
    · simp only [hw, ↓reduceDIte, Option.bind_some]
      change (if h : w ++ [a] ∈ prefSet (L : Set (List α)) then _ else none) = _
      rfl
    · have hwa : w ++ [a] ∉ prefSet (L : Set (List α)) := fun h ↦ hw (prefSet_prefix_closed h)
      simp [hw, hwa]

private theorem convexNerodeDFA_accepts {α : Type u} [LinearOrder α] (L : Language α)
    (hne : L.Nonempty) : (convexNerodeDFA L hne).accepts = L := by
  classical
  ext w
  rw [PartialDFA.mem_accepts, convexNerodeDFA_eval L hne w]
  by_cases hw : w ∈ prefSet (L : Set (List α))
  · simp only [hw, ↓reduceDIte, Option.some.injEq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hwL
      exact ⟨Quotient.mk (convexNerodeSetoid L) ⟨w, hw⟩, hwL, rfl⟩
  · simp only [hw, ↓reduceDIte, reduceCtorEq, and_false, exists_false, false_iff]
    exact fun hwL ↦ hw (subset_prefSet hwL)

private theorem convexNerodeDFA_isWheeler {α : Type u} [LinearOrder α] (L : Language α)
    (hne : L.Nonempty) [Finite (Quotient (convexNerodeSetoid L))] :
    (convexNerodeDFA L hne).IsWheelerDFA := by
  classical
  rw [PartialDFA.isWheelerDFA_iff]
  refine ⟨inferInstance, PartialDFA.isAccessible_iff.mpr ?_, ?_⟩
  · intro q
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    refine ⟨u.1, ?_⟩
    rw [PartialDFA.mem_reachSet, convexNerodeDFA_eval L hne u.1]
    simp [u.2]
  · intro p q hpq
    obtain ⟨u, rfl⟩ := Quotient.exists_rep p
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    have hnot : ¬ convexNerodeRel L u v := fun h ↦ hpq (Quotient.sound h)
    have hneq : u.1 ≠ v.1 := fun h ↦ hnot (by
      have : u = v := Subtype.ext h
      subst this
      exact (convexNerodeRel_equivalence L).refl u)
    have hreach : ∀ (x : prefSet (L : Set (List α))) (w : List α),
        w ∈ (convexNerodeDFA L hne).reachSet (Quotient.mk (convexNerodeSetoid L) x) ↔
          ∃ hw : w ∈ prefSet (L : Set (List α)), convexNerodeRel L ⟨w, hw⟩ x := by
      intro x w
      rw [PartialDFA.mem_reachSet, convexNerodeDFA_eval L hne w]
      by_cases hw : w ∈ prefSet (L : Set (List α))
      · rw [dite_eq_left_of_eq_true (eq_true hw)]
        simp only [Option.some.injEq]
        exact ⟨fun h ↦ ⟨hw, Quotient.exact (s := convexNerodeSetoid L) h⟩,
          fun ⟨_, h⟩ ↦ Quotient.sound h⟩
      · simp [hw]
    have hconv_class : ∀ (x : prefSet (L : Set (List α))) (a b c : prefSet (L : Set (List α))),
        convexNerodeRel L a x → convexNerodeRel L b x →
        colexLE a.1 c.1 → colexLE c.1 b.1 → convexNerodeRel L c x := by
      intro x a b c hax hbx hac hcb
      have hab : convexNerodeRel L a b :=
        (convexNerodeRel_equivalence L).trans hax ((convexNerodeRel_equivalence L).symm hbx)
      have hac' : convexNerodeRel L a c := by
        intro w hw
        have hw0 := mem_colexUIcc.mp hw
        have hw' : w ∈ colexUIcc (prefSet (L : Set (List α))) a.1 b.1 := by
          rw [mem_colexUIcc]
          rcases hw0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hw0.1, Or.inl ⟨h1, colexLE_trans h2 hcb⟩⟩
          · exact ⟨hw0.1, Or.inl ⟨colexLE_trans hac h1, colexLE_trans h2 (colexLE_trans hac hcb)⟩⟩
        exact hab w hw'
      exact (convexNerodeRel_equivalence L).trans
        ((convexNerodeRel_equivalence L).symm hac') hax
    rcases colexLT_trichotomous u.1 v.1 with huv | heq | hvu
    · left
      rw [PartialDFA.stateLT_iff]
      intro a ha b hb
      obtain ⟨haP, hau⟩ := (hreach u a).mp ha
      obtain ⟨hbP, hbv⟩ := (hreach v b).mp hb
      by_contra hnotlt
      rw [not_colexLT_iff_le] at hnotlt
      rcases colexLE_total u.1 b with hub | hbu
      · have hbu' : convexNerodeRel L ⟨b, hbP⟩ u :=
          hconv_class u u ⟨a, haP⟩ ⟨b, hbP⟩ ((convexNerodeRel_equivalence L).refl u) hau hub hnotlt
        exact hnot ((convexNerodeRel_equivalence L).trans
          ((convexNerodeRel_equivalence L).symm hbu') hbv)
      · have huv' : convexNerodeRel L u v :=
          hconv_class v ⟨b, hbP⟩ v u hbv ((convexNerodeRel_equivalence L).refl v) hbu
            (colexLE_of_lt huv)
        exact hnot huv'
    · exact (hneq heq).elim
    · right
      rw [PartialDFA.stateLT_iff]
      intro b hb a ha
      obtain ⟨hbP, hbv⟩ := (hreach v b).mp hb
      obtain ⟨haP, hau⟩ := (hreach u a).mp ha
      by_contra hnotlt
      rw [not_colexLT_iff_le] at hnotlt
      rcases colexLE_total v.1 a with hva | hav
      · have hav' : convexNerodeRel L ⟨a, haP⟩ v :=
          hconv_class v v ⟨b, hbP⟩ ⟨a, haP⟩ ((convexNerodeRel_equivalence L).refl v) hbv hva hnotlt
        exact hnot ((convexNerodeRel_equivalence L).trans
          ((convexNerodeRel_equivalence L).symm hau) hav')
      · have hvu' : convexNerodeRel L v u :=
          hconv_class u ⟨a, haP⟩ u v hau ((convexNerodeRel_equivalence L).refl u) hav
            (colexLE_of_lt hvu)
        exact hnot ((convexNerodeRel_equivalence L).symm hvu')

/-- Characterization of Wheeler languages (`main.tex:369-372`, `511-512`, `1186`): a language `L`
is Wheeler if and only if `L` is regular and every co-lexicographically monotone sequence in
`Pref(L)` is eventually constant modulo Myhill–Nerode equivalence. -/
theorem isWheelerLanguage_iff_isRegular_and_monotone_eventually_nerode {α : Type u} [LinearOrder α]
    (L : Language α) :
    IsWheelerLanguage L ↔
      L.IsRegular ∧
        ∀ s : ℕ → List α, (∀ n, s n ∈ prefSet (L : Set (List α))) →
          IsColexMonotoneSeq s → ∃ N, ∀ i ≥ N, ∀ j ≥ N, nerodeEquiv L (s i) (s j) := by
  constructor
  · intro hW
    refine ⟨hW.isRegular, fun s hsP hmono ↦ ?_⟩
    obtain ⟨Q, A, hA, rfl⟩ := isWheelerLanguage_iff.mp hW
    have hdef : ∀ n, (A.eval (s n)).isSome := fun n ↦ by
      obtain ⟨q, hq⟩ := A.eval_isSome_of_mem_prefSet_accepts (hsP n)
      simp [hq]
    obtain ⟨N, q, hN⟩ := hA.eventually_const_eval hdef hmono
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [nerodeEquiv_iff]
    intro w
    simp only [PartialDFA.mem_accepts, PartialDFA.eval_append, hN i hi, hN j hj, Option.bind_some]
  · rintro ⟨hreg, hmono⟩
    by_cases hne : ∃ w, w ∈ L
    · have hne' : L.Nonempty := hne
      have : Finite (Quotient (convexNerodeSetoid L)) :=
        convexNerode_finite_of_regular_and_monotone hreg hmono
      have hW : (convexNerodeDFA L hne').IsWheelerDFA := convexNerodeDFA_isWheeler L hne'
      have hacc : (convexNerodeDFA L hne').accepts = L := convexNerodeDFA_accepts L hne'
      rw [← hacc]
      exact isWheelerLanguage_of_partialDFA hW
    · have h0 : L = (0 : Language α) := by
        ext w
        change w ∈ L ↔ False
        simpa using fun hw ↦ hne ⟨w, hw⟩
      rw [h0]
      exact isWheelerLanguage_empty

/-! ### Unary Wheeler Languages (used in Remark `rem:not_all`, `main.tex:1217`) -/

private theorem unary_list_eq_replicate {α : Type u} [Unique α] (w : List α) :
    w = List.replicate w.length default := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : a = default := Subsingleton.elim a default
    subst ha
    simpa [List.replicate_succ] using ih

private theorem colexLT_replicate_iff {α : Type u} [LinearOrder α] (a : α) (m n : ℕ) :
    colexLT (List.replicate m a) (List.replicate n a) ↔ m < n := by
  rw [colexLT_iff_reverse, List.reverse_replicate, List.reverse_replicate]
  change List.Lex (· < ·) (List.replicate m a) (List.replicate n a) ↔ m < n
  induction m generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [List.replicate_zero, lt_irrefl, iff_false]
      intro h; cases h
    | succ n =>
      simp only [List.replicate_zero, List.replicate_succ, Nat.zero_lt_succ, iff_true]
      exact List.Lex.nil
  | succ m ih =>
    cases n with
    | zero =>
      simp only [List.replicate_zero, List.replicate_succ, Nat.not_lt_zero, iff_false]
      intro h; cases h
    | succ n =>
      simp only [List.replicate_succ, List.lex_cons_iff, ih, Nat.succ_lt_succ_iff]

/-- Over a unary alphabet, a language is Wheeler if and only if it is finite or cofinite
(Remark `rem:not_all`, `main.tex:1217`). -/
theorem isWheelerLanguage_unary_iff_finite_or_cofinite {α : Type u} [Unique α] [LinearOrder α]
    (L : Language α) :
    IsWheelerLanguage L ↔ (L : Set (List α)).Finite ∨ (L : Set (List α))ᶜ.Finite := by
  classical
  constructor
  · intro hW
    by_cases hfin : (L : Set (List α)).Finite
    · exact Or.inl hfin
    · right
      have hpref : prefSet (L : Set (List α)) = Set.univ := by
        ext w
        simp only [Set.mem_univ, iff_true]
        rw [@mem_prefSet α (L : Set (List α)) w]
        by_contra hno
        push Not at hno
        apply hfin
        have hsub : ∀ u ∈ (L : Set (List α)),
            u ∈ (fun k : Fin w.length ↦ List.replicate k.1 default) '' Set.univ := by
          intro u hu
          have hlen : u.length < w.length := by
            by_contra hge
            push Not at hge
            have hu_eq : u = w ++ List.replicate (u.length - w.length) default := by
              conv_lhs => rw [unary_list_eq_replicate u]
              conv_rhs => rw [unary_list_eq_replicate w]
              rw [← List.replicate_add]
              congr 1; simp [Nat.add_sub_of_le hge]
            exact hno (List.replicate (u.length - w.length) default) (hu_eq ▸ hu)
          exact ⟨⟨u.length, hlen⟩, trivial, (unary_list_eq_replicate u).symm⟩
        exact (Set.finite_univ.image _).subset hsub
      have hmono_ner :=
        ((isWheelerLanguage_iff_isRegular_and_monotone_eventually_nerode L).mp hW).2
      let s : ℕ → List α := fun n ↦ List.replicate n default
      have hsP : ∀ n, s n ∈ prefSet (L : Set (List α)) := fun n ↦ by rw [hpref]; trivial
      have hsmono : IsColexMonotoneSeq s := by
        rw [isColexMonotoneSeq_iff]
        left
        intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact colexLE_refl _
        · exact colexLE_of_lt ((colexLT_replicate_iff default i j).mpr hlt)
      obtain ⟨N, hN⟩ := hmono_ner s hsP hsmono
      have hmemN : s N ∈ L := by
        by_contra hnotN
        apply hfin
        have hsub : ∀ u ∈ (L : Set (List α)), u ∈ (fun k : Fin N ↦ s k.1) '' Set.univ := by
          intro u hu
          have hlen : u.length < N := by
            by_contra hge
            push Not at hge
            have hner := nerodeEquiv_iff.mp (hN u.length hge N le_rfl) []
            simp only [List.append_nil] at hner
            have hu' : s u.length ∈ L := by
              change List.replicate u.length default ∈ L
              rwa [← unary_list_eq_replicate u]
            exact hnotN (hner.mp hu')
          exact ⟨⟨u.length, hlen⟩, trivial, (unary_list_eq_replicate u).symm⟩
        exact (Set.finite_univ.image _).subset hsub
      have hsubc : ∀ u ∈ (L : Set (List α))ᶜ, u ∈ (fun k : Fin N ↦ s k.1) '' Set.univ := by
        intro u hu
        have hlen : u.length < N := by
          by_contra hge
          push Not at hge
          have hner := nerodeEquiv_iff.mp (hN u.length hge N le_rfl) []
          simp only [List.append_nil] at hner
          have hu' : u ∈ L := by
            rw [unary_list_eq_replicate u]
            exact hner.mpr hmemN
          exact hu hu'
        exact ⟨⟨u.length, hlen⟩, trivial, (unary_list_eq_replicate u).symm⟩
      exact (Set.finite_univ.image _).subset hsubc
  · rintro (hfin | hcofin)
    · by_cases hne : ∃ w, w ∈ L
      · let F : Finset ℕ := (hfin.image List.length).toFinset
        have hFne : F.Nonempty := let ⟨w, hw⟩ := hne;
          ⟨w.length, (hfin.image List.length).mem_toFinset.mpr ⟨w, hw, rfl⟩⟩
        let M : ℕ := F.max' hFne
        let A : PartialDFA α (Fin (M + 1)) :=
          { start := ⟨0, Nat.zero_lt_succ M⟩
            step := fun k _ ↦ if h : k.1 < M then some ⟨k.1 + 1, by omega⟩ else none
            accept := {k | List.replicate k.1 default ∈ L} }
        have heval : ∀ w : List α,
            A.eval w = if h : w.length ≤ M then some ⟨w.length, by omega⟩ else none := by
          intro w
          induction w using List.reverseRecOn with
          | nil => simp [A]
          | append_singleton w a ih =>
            rw [PartialDFA.eval_append_singleton, ih]
            by_cases hw : w.length ≤ M
            · simp only [hw, ↓reduceDIte, Option.bind_some]
              by_cases hlt : w.length < M
              · have hstep : A.step ⟨w.length, by omega⟩ a = some ⟨w.length + 1, by omega⟩ := by
                  simp [A, hlt]
                rw [hstep]
                have hle : w.length + 1 ≤ M := by omega
                simp [hle]
              · have hstep : A.step ⟨w.length, by omega⟩ a = none := by simp [A, hlt]
                rw [hstep]
                have hnle : ¬ w.length + 1 ≤ M := by omega
                simp [hnle]
            · have hnle : ¬ w.length + 1 ≤ M := by omega
              simp [hw, hnle]
        have hW : A.IsWheelerDFA := by
          rw [PartialDFA.isWheelerDFA_iff]
          refine ⟨inferInstance, PartialDFA.isAccessible_iff.mpr fun k ↦
            ⟨List.replicate k.1 default, ?_⟩, fun p q hpq ↦ ?_⟩
          · rw [PartialDFA.mem_reachSet, heval]
            have hk : k.1 ≤ M := by omega
            simp [hk]
          · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
            · left
              rw [PartialDFA.stateLT_iff]
              intro u hu v hv
              rw [PartialDFA.mem_reachSet, heval] at hu hv
              split_ifs at hu with h1
              split_ifs at hv with h2
              have hu' : u.length = p.1 := congr_arg Fin.val (Option.some.inj hu)
              have hv' : v.length = q.1 := congr_arg Fin.val (Option.some.inj hv)
              rw [unary_list_eq_replicate u, unary_list_eq_replicate v, hu', hv']
              exact (colexLT_replicate_iff default p.1 q.1).mpr hlt
            · right
              rw [PartialDFA.stateLT_iff]
              intro v hv u hu
              rw [PartialDFA.mem_reachSet, heval] at hu hv
              split_ifs at hu with h1
              split_ifs at hv with h2
              have hu' : u.length = p.1 := congr_arg Fin.val (Option.some.inj hu)
              have hv' : v.length = q.1 := congr_arg Fin.val (Option.some.inj hv)
              rw [unary_list_eq_replicate u, unary_list_eq_replicate v, hu', hv']
              exact (colexLT_replicate_iff default q.1 p.1).mpr hgt
        have hacc : A.accepts = L := by
          ext w
          rw [PartialDFA.mem_accepts, heval]
          by_cases hw : w.length ≤ M
          · simp only [hw, ↓reduceDIte, Option.some.injEq]
            constructor
            · rintro ⟨k, hk, hk'⟩
              have hlen : w.length = k.1 := congr_arg Fin.val hk'
              rw [unary_list_eq_replicate w, hlen]
              exact hk
            · intro hwL
              refine ⟨⟨w.length, by omega⟩, ?_, rfl⟩
              change List.replicate w.length default ∈ L
              rwa [← unary_list_eq_replicate w]
          · simp only [hw, ↓reduceDIte, reduceCtorEq, and_false, exists_false, false_iff]
            intro hwL
            have hle : w.length ≤ M :=
              Finset.le_max' F w.length ((hfin.image List.length).mem_toFinset.mpr ⟨w, hwL, rfl⟩)
            exact hw hle
        rw [← hacc]
        exact isWheelerLanguage_of_partialDFA hW
      · have h0 : L = (0 : Language α) := by
          ext w
          change w ∈ L ↔ False
          simpa using fun hw ↦ hne ⟨w, hw⟩
        rw [h0]
        exact isWheelerLanguage_empty
    · let M : ℕ :=
        if hne : (L : Set (List α))ᶜ.Nonempty then
          let F : Finset ℕ := (hcofin.image List.length).toFinset
          have hFne : F.Nonempty := let ⟨w, hw⟩ := hne;
            ⟨w.length, (hcofin.image List.length).mem_toFinset.mpr ⟨w, hw, rfl⟩⟩
          F.max' hFne + 1
        else 0
      have hall_ge : ∀ w : List α, M ≤ w.length → w ∈ L := by
        intro w hw
        by_contra hnot
        have hne : (L : Set (List α))ᶜ.Nonempty := ⟨w, hnot⟩
        have hM : M = (hcofin.image List.length).toFinset.max'
            (let ⟨u, hu⟩ := hne;
              ⟨u.length, (hcofin.image List.length).mem_toFinset.mpr ⟨u, hu, rfl⟩⟩) + 1 := by
          simp [M, hne]
        have hle : w.length ≤ (hcofin.image List.length).toFinset.max'
            (let ⟨u, hu⟩ := hne;
              ⟨u.length, (hcofin.image List.length).mem_toFinset.mpr ⟨u, hu, rfl⟩⟩) :=
          Finset.le_max' _ w.length ((hcofin.image List.length).mem_toFinset.mpr ⟨w, hnot, rfl⟩)
        omega
      let A : PartialDFA α (Fin (M + 1)) :=
        { start := ⟨0, Nat.zero_lt_succ M⟩
          step := fun k _ ↦ if h : k.1 < M then some ⟨k.1 + 1, by omega⟩ else some ⟨M, by omega⟩
          accept := {k | List.replicate k.1 default ∈ L} }
      have heval : ∀ w : List α,
          A.eval w = some ⟨min w.length M, by omega⟩ := by
        intro w
        induction w using List.reverseRecOn with
        | nil => simp [A]
        | append_singleton w a ih =>
          rw [PartialDFA.eval_append_singleton, ih]
          simp only [Option.bind_some]
          by_cases hw : w.length < M
          · have hmin1 : min w.length M = w.length := Nat.min_eq_left hw.le
            have hstep : A.step ⟨min w.length M, by omega⟩ a = some ⟨w.length + 1, by omega⟩ := by
              simp [A, hmin1, hw]
            rw [hstep]
            have hmin2 : min (w.length + 1) M = w.length + 1 := by omega
            simp [hmin2]
          · have hmin1 : min w.length M = M := Nat.min_eq_right (by omega)
            have hstep : A.step ⟨min w.length M, by omega⟩ a = some ⟨M, by omega⟩ := by
              simp [A, hmin1]
            rw [hstep]
            have hmin2 : min (w.length + 1) M = M := by omega
            simp [hmin2]
      have hW : A.IsWheelerDFA := by
        rw [PartialDFA.isWheelerDFA_iff]
        refine ⟨inferInstance, PartialDFA.isAccessible_iff.mpr fun k ↦
          ⟨List.replicate k.1 default, ?_⟩, fun p q hpq ↦ ?_⟩
        · rw [PartialDFA.mem_reachSet, heval]
          have hmin : min k.1 M = k.1 := by omega
          simp [hmin]
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
          · left
            rw [PartialDFA.stateLT_iff]
            intro u hu v hv
            rw [PartialDFA.mem_reachSet, heval] at hu hv
            have hu' : min u.length M = p.1 := congr_arg Fin.val (Option.some.inj hu)
            have hv' : min v.length M = q.1 := congr_arg Fin.val (Option.some.inj hv)
            have hlen : u.length < v.length := by omega
            rw [unary_list_eq_replicate u, unary_list_eq_replicate v]
            exact (colexLT_replicate_iff default u.length v.length).mpr hlen
          · right
            rw [PartialDFA.stateLT_iff]
            intro v hv u hu
            rw [PartialDFA.mem_reachSet, heval] at hu hv
            have hu' : min u.length M = p.1 := congr_arg Fin.val (Option.some.inj hu)
            have hv' : min v.length M = q.1 := congr_arg Fin.val (Option.some.inj hv)
            have hlen : v.length < u.length := by omega
            rw [unary_list_eq_replicate u, unary_list_eq_replicate v]
            exact (colexLT_replicate_iff default v.length u.length).mpr hlen
      have hacc : A.accepts = L := by
        ext w
        rw [PartialDFA.mem_accepts, heval]
        simp only [Option.some.injEq]
        constructor
        · rintro ⟨q, hq, hqeq⟩
          rw [← hqeq] at hq
          change List.replicate (min w.length M) default ∈ L at hq
          by_cases hw : w.length < M
          · have hmin : min w.length M = w.length := Nat.min_eq_left hw.le
            rw [hmin, ← unary_list_eq_replicate w] at hq
            exact hq
          · exact hall_ge w (by omega)
        · intro hwL
          refine ⟨⟨min w.length M, by omega⟩, ?_, rfl⟩
          change List.replicate (min w.length M) default ∈ L
          by_cases hw : w.length < M
          · have hmin : min w.length M = w.length := Nat.min_eq_left hw.le
            rw [hmin, ← unary_list_eq_replicate w]
            exact hwL
          · have hmin : min w.length M = M := Nat.min_eq_right (by omega)
            rw [hmin]
            exact hall_ge (List.replicate M default) (by simp)
      rw [← hacc]
      exact isWheelerLanguage_of_partialDFA hW

end Papers.arxiv_2606_29405
