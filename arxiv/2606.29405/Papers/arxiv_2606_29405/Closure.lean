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

public import Papers.arxiv_2606_29405.Choffrut
public import Papers.arxiv_2606_29405.WheelerLanguage
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic

/-!
# Closure Properties of Wheeler Transducers

This module formalizes Section 3.1 (`main.tex:349-675`) of
*Finite-State Transducers in the Wheeler Setting* (`arXiv:2606.29405`):

## Main definitions

- `productTransducer`: the standard product transducer `T_f × T_g` realizing `g ∘ f`
  (`main.tex:535-548`).

## Main results

- `productTransducer_runFrom`, `productTransducer_eval`, `productTransducer_output`,
  `productTransducer_compute`: equations (`eq:1`) and (`eq:2`) and correctness `||T_f × T_g|| =
  ||T_g|| ∘ ||T_f||`.
- `quotientTransducer_isWheelerDFA_of_convex`: any finite-index right-invariant equivalence with
  co-lexicographically convex classes produces a quotient transducer with a Wheeler underlying DFA.
- `SubsequentialTransducer.IsWheeler.wheelerContinuous`, `IsWheelerFunction.wheelerContinuous`:
  every Wheeler transducer computes a Wheeler-continuous function (Lemma, `main.tex:357-517`).
- `IsWheelerFunction.comp`: Wheeler functions are closed under composition (Lemma,
  `main.tex:521-671`).
-/

public section

namespace Papers.arxiv_2606_29405

universe u v w u₁ u₂

/-! ### Convex Quotient Transducers Have Wheeler Underlying DFAs -/

/-- If a finite-index right-invariant equivalence `S` on `Pref(dom(||T||))` refines `~_T` and has
co-lexicographically convex equivalence classes, then the underlying DFA of `T_~` is Wheeler. -/
theorem quotientTransducer_isWheelerDFA_of_convex {α : Type u} {β : Type v} {Q : Type w}
    [LinearOrder α] (T : SubsequentialTransducer α β Q)
    (hne : (partDom T.compute).Nonempty)
    (S : Setoid (prefSet (partDom T.compute)))
    [Finite (Quotient S)]
    (hRI : ∀ (u v : prefSet (partDom T.compute)) (a : α)
      (hu : u.1 ++ [a] ∈ prefSet (partDom T.compute))
      (hv : v.1 ++ [a] ∈ prefSet (partDom T.compute)),
      S.r u v → S.r ⟨u.1 ++ [a], hu⟩ ⟨v.1 ++ [a], hv⟩)
    (hRef : ∀ u v : prefSet (partDom T.compute), S.r u v → T.stateEquiv u.1 v.1)
    (hConv : ∀ (u v z : prefSet (partDom T.compute)),
      S.r u v → colexLE u.1 z.1 → colexLE z.1 v.1 → S.r u z) :
    (quotientTransducer T hne S hRI hRef).toPartialDFA.IsWheelerDFA := by
  classical
  rw [PartialDFA.isWheelerDFA_iff]
  refine ⟨inferInstance, PartialDFA.isAccessible_iff.mpr ?_, ?_⟩
  · intro q
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    refine ⟨u.1, ?_⟩
    rw [PartialDFA.mem_reachSet, quotientTransducer_eval]
    simp [u.2]
  · intro p q hpq
    obtain ⟨u, rfl⟩ := Quotient.exists_rep p
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    have hnot : ¬ S.r u v := fun h ↦ hpq (Quotient.sound h)
    have hneq : u.1 ≠ v.1 := fun h ↦ hnot (by
      have : u = v := Subtype.ext h
      subst this
      exact S.iseqv.refl u)
    have hreach : ∀ (x : prefSet (partDom T.compute)) (w : List α),
        w ∈ (quotientTransducer T hne S hRI hRef).toPartialDFA.reachSet (Quotient.mk S x) ↔
          ∃ hw : w ∈ prefSet (partDom T.compute), S.r ⟨w, hw⟩ x := by
      intro x w
      rw [PartialDFA.mem_reachSet, quotientTransducer_eval]
      by_cases hw : w ∈ prefSet (partDom T.compute)
      · rw [dite_eq_left_of_eq_true (eq_true hw)]
        simp only [Option.some.injEq]
        exact ⟨fun h ↦ ⟨hw, Quotient.exact (s := S) h⟩, fun ⟨_, h⟩ ↦ Quotient.sound h⟩
      · simp [hw]
    have hconv_class : ∀ (x a b c : prefSet (partDom T.compute)),
        S.r a x → S.r b x → colexLE a.1 c.1 → colexLE c.1 b.1 → S.r c x := by
      intro x a b c hax hbx hac hcb
      have hab : S.r a b := S.iseqv.trans hax (S.iseqv.symm hbx)
      exact S.iseqv.trans (S.iseqv.symm (hConv a b c hab hac hcb)) hax
    rcases colexLT_trichotomous u.1 v.1 with huv | heq | hvu
    · left
      rw [PartialDFA.stateLT_iff]
      intro a ha b hb
      obtain ⟨haP, hau⟩ := (hreach u a).mp ha
      obtain ⟨hbP, hbv⟩ := (hreach v b).mp hb
      by_contra hnotlt
      rw [not_colexLT_iff_le] at hnotlt
      rcases colexLE_total u.1 b with hub | hbu
      · have hbu' : S.r ⟨b, hbP⟩ u :=
          hconv_class u u ⟨a, haP⟩ ⟨b, hbP⟩ (S.iseqv.refl u) hau hub hnotlt
        exact hnot (S.iseqv.trans (S.iseqv.symm hbu') hbv)
      · have huv' : S.r u v :=
          hconv_class v ⟨b, hbP⟩ v u hbv (S.iseqv.refl v) hbu (colexLE_of_lt huv)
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
      · have hav' : S.r ⟨a, haP⟩ v :=
          hconv_class v v ⟨b, hbP⟩ ⟨a, haP⟩ (S.iseqv.refl v) hbv hva hnotlt
        exact hnot (S.iseqv.trans (S.iseqv.symm hau) hav')
      · have hvu' : S.r v u :=
          hconv_class u ⟨a, haP⟩ u v hau (S.iseqv.refl u) hav (colexLE_of_lt hvu)
        exact hnot (S.iseqv.symm hvu')

/-! ### Product Transducer `T_f × T_g` (`main.tex:535-548`) -/

/-- Standard product transducer `T_f × T_g` computing `||T_g|| ∘ ||T_f||` (`main.tex:535-544`). -/
def productTransducer {α : Type u} {β : Type v} {γ : Type w} {Q₁ : Type u₁} {Q₂ : Type u₂}
    (Tf : SubsequentialTransducer α β Q₁) (Tg : SubsequentialTransducer β γ Q₂) :
    SubsequentialTransducer α γ (Q₁ × Q₂) where
  start := (Tf.start, Tg.start)
  trans qr a :=
    (Tf.trans qr.1 a).bind fun (q', out₁) ↦
      (Tg.runFrom qr.2 out₁).map fun (r', out₂) ↦ ((q', r'), out₂)
  term qr :=
    (Tf.term qr.1).bind fun t₁ ↦
      (Tg.runFrom qr.2 t₁).bind fun (r', out₁) ↦
        (Tg.term r').map fun t₂ ↦ out₁ ++ t₂

section ProductTransducer

variable {α : Type u} {β : Type v} {γ : Type w} {Q₁ : Type u₁} {Q₂ : Type u₂}

/-- Equations (`eq:1`) and (`eq:2`) (`main.tex:546-547`): extended run of the product transducer
`T_f × T_g`. -/
theorem productTransducer_runFrom (Tf : SubsequentialTransducer α β Q₁)
    (Tg : SubsequentialTransducer β γ Q₂) (q : Q₁) (r : Q₂) (w : List α) :
    (productTransducer Tf Tg).runFrom (q, r) w =
      (Tf.runFrom q w).bind fun (q', out₁) ↦
        (Tg.runFrom r out₁).map fun (r', out₂) ↦ ((q', r'), out₂) := by
  induction w generalizing q r with
  | nil => simp
  | cons a w ih =>
    rw [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_cons]
    change ((Tf.trans q a).bind fun (q₁, out₁) ↦
      (Tg.runFrom r out₁).map fun (r₁, out₂) ↦ ((q₁, r₁), out₂)).bind _ = _
    cases ht : Tf.trans q a with
    | none => simp
    | some p₁ =>
      rcases p₁ with ⟨q₁, out₁⟩
      simp only [Option.bind_some]
      cases hg₁ : Tg.runFrom r out₁ with
      | none =>
        simp only [Option.map_none, Option.bind_none]
        cases hr₁ : Tf.runFrom q₁ w with
        | none => rfl
        | some p₂ =>
          rcases p₂ with ⟨q₂, out₂⟩
          simp only [Option.map_some, Option.bind_some]
          rw [Tg.runFrom_append, hg₁]
          rfl
      | some g₁ =>
        rcases g₁ with ⟨r₁, gOut₁⟩
        simp only [Option.map_some, Option.bind_some]
        rw [ih q₁ r₁]
        cases hr₁ : Tf.runFrom q₁ w with
        | none => simp
        | some p₂ =>
          rcases p₂ with ⟨q₂, out₂⟩
          simp only [Option.map_some, Option.bind_some]
          rw [Tg.runFrom_append, hg₁, Option.bind_some]
          cases hg₂ : Tg.runFrom r₁ out₂ with
          | none => simp [hg₂]
          | some g₂ =>
            rcases g₂ with ⟨r₂, gOut₂⟩
            simp [hg₂]

/-- Equation (`eq:1`): state reached by `T_f × T_g` on `w`. -/
theorem productTransducer_eval (Tf : SubsequentialTransducer α β Q₁)
    (Tg : SubsequentialTransducer β γ Q₂) (w : List α) {p : Q₁} {r : Q₂} :
    (productTransducer Tf Tg).toPartialDFA.eval w = some (p, r) ↔
      ∃ out₁, Tf.runFrom Tf.start w = some (p, out₁) ∧ Tg.toPartialDFA.eval out₁ = some r := by
  rw [← (productTransducer Tf Tg).runFrom_start_fst_eq_eval]
  change ((productTransducer Tf Tg).runFrom (Tf.start, Tg.start) w).map Prod.fst = some (p, r) ↔ _
  rw [productTransducer_runFrom]
  cases hf : Tf.runFrom Tf.start w with
  | none => simp
  | some pf =>
    rcases pf with ⟨p', out₁⟩
    simp only [Option.bind_some, Option.map_map]
    cases hg : Tg.runFrom Tg.start out₁ with
    | none =>
      have hge : Tg.toPartialDFA.eval out₁ = none := by
        rw [← Tg.runFrom_start_fst_eq_eval, hg]; rfl
      simp [hge]
    | some pg =>
      rcases pg with ⟨r', out₂⟩
      have hge : Tg.toPartialDFA.eval out₁ = some r' := by
        rw [← Tg.runFrom_start_fst_eq_eval, hg]; rfl
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨out₁, ⟨rfl, rfl⟩, hge⟩
      · rintro ⟨out₁', ⟨rfl, rfl⟩, hge'⟩
        rw [hge] at hge'
        exact ⟨rfl, Option.some.inj hge'⟩

/-- Equation (`eq:2`): output emitted by `T_f × T_g` on `w` equals `ω_g(s_g, ω_f(s_f, w))`. -/
theorem productTransducer_output (Tf : SubsequentialTransducer α β Q₁)
    (Tg : SubsequentialTransducer β γ Q₂) (w : List α) :
    (productTransducer Tf Tg).output w = partComp Tg.output Tf.output w := by
  rw [SubsequentialTransducer.output_eq_outFrom, SubsequentialTransducer.outFrom_eq_map_snd,
    partComp_eq_bind]
  change ((productTransducer Tf Tg).runFrom (Tf.start, Tg.start) w).map Prod.snd = _
  rw [productTransducer_runFrom]
  cases hf : Tf.runFrom Tf.start w with
  | none =>
    have hfo : Tf.output w = none := by
      rw [Tf.output_eq_outFrom, Tf.outFrom_eq_map_snd, hf]; rfl
    rw [hfo]
    rfl
  | some pf =>
    rcases pf with ⟨p, out₁⟩
    have hfo : Tf.output w = some out₁ := by
      rw [Tf.output_eq_outFrom, Tf.outFrom_eq_map_snd, hf]; rfl
    rw [hfo, Option.bind_some, Option.bind_some, Tg.output_eq_outFrom, Tg.outFrom_eq_map_snd]
    cases hg : Tg.runFrom Tg.start out₁ <;> simp [hg]

/-- Correctness of the product transducer: `||T_f × T_g|| = ||T_g|| ∘ ||T_f||` (`main.tex:548`). -/
theorem productTransducer_compute (Tf : SubsequentialTransducer α β Q₁)
    (Tg : SubsequentialTransducer β γ Q₂) :
    (productTransducer Tf Tg).compute = partComp Tg.compute Tf.compute := by
  funext w
  rw [SubsequentialTransducer.compute_eq_bind, partComp_eq_bind]
  change ((productTransducer Tf Tg).runFrom (Tf.start, Tg.start) w).bind _ = _
  rw [productTransducer_runFrom]
  cases hf : Tf.runFrom Tf.start w with
  | none =>
    have hfc : Tf.compute w = none := by rw [Tf.compute_eq_bind, hf]; rfl
    rw [hfc]
    rfl
  | some pf =>
    rcases pf with ⟨p, out₁⟩
    simp only [Option.bind_some]
    cases htf : Tf.term p with
    | none =>
      have hfc : Tf.compute w = none := by simp [Tf.compute_eq_bind, hf, htf]
      rw [hfc, Option.bind_none]
      cases Tg.runFrom Tg.start out₁ <;> simp [productTransducer, htf]
    | some t₁ =>
      have hfc : Tf.compute w = some (out₁ ++ t₁) := by
        simp [Tf.compute_eq_bind, hf, htf]
      rw [hfc, Option.bind_some, Tg.compute_eq_bind, Tg.runFrom_append]
      cases hg₁ : Tg.runFrom Tg.start out₁ with
      | none => simp
      | some pg₁ =>
        rcases pg₁ with ⟨r₁, gout₁⟩
        simp only [productTransducer, htf, Option.map_some, Option.bind_some]
        cases hg₂ : Tg.runFrom r₁ t₁ with
        | none => simp
        | some pg₂ =>
          rcases pg₂ with ⟨r₂, gout₂⟩
          simp only [Option.bind_some, Option.map_some]
          cases Tg.term r₂ <;> simp [List.append_assoc]

/-- The preimage of any language recognized by a finite partial DFA under a finite subsequential
transducer is regular. -/
theorem partPreimage_isRegular [Finite Q₁] [Finite Q₂]
    (T : SubsequentialTransducer α β Q₁) (D : PartialDFA β Q₂) :
    Language.IsRegular (partPreimage T.compute D.accepts : Language α) := by
  classical
  let P := productTransducer T (identityTransducer D)
  let Lset : Set (List β) := D.accepts
  have hdom : partDom P.compute = partPreimage T.compute Lset := by
    ext w
    rw [mem_partDom, mem_partPreimage]
    dsimp only [P]
    rw [productTransducer_compute]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨y, hTy, hIdy⟩ := partComp_eq_some.mp hz
      rw [identityTransducer_compute] at hIdy
      by_cases hy : y ∈ D.accepts
      · exact ⟨y, hy, hTy⟩
      · simp [hy] at hIdy
    · rintro ⟨y, hy, hTy⟩
      have hy' : y ∈ D.accepts := hy
      refine ⟨y, partComp_eq_some.mpr ⟨y, hTy, ?_⟩⟩
      rw [identityTransducer_compute]
      simp [hy']
  have hacc : P.toPartialDFA.accepts = (partPreimage T.compute Lset : Language α) := by
    rw [← hdom, P.partDom_compute_eq_accepts]
  change Language.IsRegular (partPreimage T.compute Lset : Language α)
  rw [← hacc]
  exact P.toPartialDFA.accepts_isRegular

end ProductTransducer

/-! ### Wheeler-Continuity of Wheeler Transducers (Lemma, `main.tex:357-517`) -/

/-- Lemma (`main.tex:357-517`): if `T` is a Wheeler transducer, then `||T||` is
Wheeler-continuous (preserves Wheeler languages under preimage). -/
theorem SubsequentialTransducer.IsWheeler.wheelerContinuous {α : Type u} {β : Type v} {Q : Type w}
    [LinearOrder α] [LinearOrder β] {T : SubsequentialTransducer α β Q} (hW : T.IsWheeler) :
    IsWheelerContinuous T.compute := by
  classical
  rw [isWheelerContinuous_iff]
  intro L hL
  obtain ⟨hDFA, hPM⟩ := SubsequentialTransducer.isWheeler_iff.mp hW
  obtain ⟨QL, D, hD, rfl⟩ := isWheelerLanguage_iff.mp hL
  have : Finite Q := (PartialDFA.isWheelerDFA_iff.mp hDFA).1
  have : Finite QL := (PartialDFA.isWheelerDFA_iff.mp hD).1
  let Lset : Set (List β) := D.accepts
  let K : Language α := partPreimage T.compute Lset
  change IsWheelerLanguage K
  rw [isWheelerLanguage_iff_isRegular_and_monotone_eventually_nerode]
  refine ⟨partPreimage_isRegular T D, fun s hsP hmono ↦ ?_⟩
  -- Step 1: `s n ∈ Pref(K) ⊆ Pref(dom(||T||))`, so `s` eventually stays in a single state `q`.
  have hdef : ∀ n, (T.toPartialDFA.eval (s n)).isSome := by
    intro n
    have hsDom : s n ∈ prefSet (T.toPartialDFA.accepts : Set (List α)) := by
      let Kset : Set (List α) := K
      let Aset : Set (List α) := T.toPartialDFA.accepts
      have hsub : Kset ⊆ Aset := by
        intro w hw
        have hdom : w ∈ partDom T.compute := partPreimage_subset_partDom hw
        rw [T.partDom_compute_eq_accepts] at hdom
        exact hdom
      exact prefSet_mono hsub (hsP n)
    obtain ⟨q, hq⟩ := T.toPartialDFA.eval_isSome_of_mem_prefSet_accepts hsDom
    simp [hq]
  obtain ⟨N₁, q, hN₁⟩ := hDFA.eventually_const_eval hdef hmono
  -- Step 2: `ω(s, s (N₁ + k))` is eventually co-lexicographically monotone on `I_q`.
  let s₁ : ℕ → List α := fun k ↦ s (N₁ + k)
  have hs₁_reach : ∀ k, s₁ k ∈ T.toPartialDFA.reachSet q :=
    fun k ↦ PartialDFA.mem_reachSet.mpr (hN₁ (N₁ + k) (by omega))
  have hs₁_mono : IsColexMonotoneSeq s₁ := by
    rw [isColexMonotoneSeq_iff]
    rcases isColexMonotoneSeq_iff.mp hmono with hinc | hdec
    · exact Or.inl fun i j hij ↦ hinc (Nat.add_le_add_left hij N₁)
    · exact Or.inr fun i j hij ↦ hdec (Nat.add_le_add_left hij N₁)
  have hout_exists : ∀ k, ∃ y, T.output (s₁ k) = some y := by
    intro k
    have hev : T.toPartialDFA.eval (s₁ k) = some q := PartialDFA.mem_reachSet.mp (hs₁_reach k)
    rw [← T.runFrom_start_fst_eq_eval] at hev
    cases hr : T.runFrom T.start (s₁ k) with
    | none => simp [hr] at hev
    | some p => exact ⟨p.2, by rw [T.output_eq_outFrom, T.outFrom_eq_map_snd, hr]; rfl⟩
  choose out hout using hout_exists
  obtain ⟨N₂, hout_mono⟩ := (hPM q).eventually_monotone_seq hs₁_reach hs₁_mono hout
  -- Step 3: Each `out (N₂ + k)` lies in `Pref(L)`.
  let out₂ : ℕ → List β := fun k ↦ out (N₂ + k)
  have hout₂_pref : ∀ k, out₂ k ∈ prefSet (D.accepts : Set (List β)) := by
    intro k
    obtain ⟨v, hvK⟩ := (@mem_prefSet α (K : Set (List α)) (s₁ (N₂ + k))).mp (hsP (N₁ + (N₂ + k)))
    obtain ⟨y, hyL, hTy⟩ := mem_partPreimage.mp hvK
    obtain ⟨r, out_all, out_t, hrun_all, htr, rfl⟩ := T.compute_eq_some_iff.mp hTy
    have hrun_s : T.runFrom T.start (s₁ (N₂ + k)) = some (q, out₂ k) :=
      T.runFrom_eq_some_iff.mpr
        ⟨by
          rw [← T.toPartialDFA_start, ← PartialDFA.eval_eq_evalFrom]
          exact PartialDFA.mem_reachSet.mp (hs₁_reach (N₂ + k)),
         by rw [← T.output_eq_outFrom]; exact hout (N₂ + k)⟩
    rw [T.runFrom_append, hrun_s, Option.bind_some] at hrun_all
    obtain ⟨⟨r', outv⟩, _, hpair⟩ := Option.map_eq_some_iff.mp hrun_all
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact (@mem_prefSet β (D.accepts : Set (List β)) (out₂ k)).mpr
      ⟨outv ++ out_t, by simpa [List.append_assoc] using hyL⟩
  -- Step 4: Since `L = D.accepts` is Wheeler, `out₂` is eventually constant modulo `≡_L`.
  have hL_ner := ((isWheelerLanguage_iff_isRegular_and_monotone_eventually_nerode D.accepts).mp
    (isWheelerLanguage_of_partialDFA hD)).2
  obtain ⟨N₃, hN₃⟩ := hL_ner out₂ hout₂_pref hout_mono
  -- Step 5: Deduce `s i ≡_K s j` for all `i, j ≥ N₁ + N₂ + N₃`.
  refine ⟨N₁ + N₂ + N₃, fun i hi j hj ↦ ?_⟩
  rw [nerodeEquiv_iff]
  intro w
  let ki := i - N₁
  let kj := j - N₁
  have hi_eq : s i = s₁ ki := by simp [s₁, ki, Nat.add_sub_of_le (by omega : N₁ ≤ i)]
  have hj_eq : s j = s₁ kj := by simp [s₁, kj, Nat.add_sub_of_le (by omega : N₁ ≤ j)]
  have hrun_i : T.runFrom T.start (s i) = some (q, out ki) := by
    rw [hi_eq]
    exact T.runFrom_eq_some_iff.mpr
      ⟨by
        rw [← T.toPartialDFA_start, ← PartialDFA.eval_eq_evalFrom]
        exact PartialDFA.mem_reachSet.mp (hs₁_reach ki),
       by rw [← T.output_eq_outFrom]; exact hout ki⟩
  have hrun_j : T.runFrom T.start (s j) = some (q, out kj) := by
    rw [hj_eq]
    exact T.runFrom_eq_some_iff.mpr
      ⟨by
        rw [← T.toPartialDFA_start, ← PartialDFA.eval_eq_evalFrom]
        exact PartialDFA.mem_reachSet.mp (hs₁_reach kj),
       by rw [← T.output_eq_outFrom]; exact hout kj⟩
  have hner_out : nerodeEquiv D.accepts (out ki) (out kj) := by
    have hki : out ki = out₂ (ki - N₂) := by
      simp [out₂, Nat.add_sub_of_le (by omega : N₂ ≤ ki)]
    have hkj : out kj = out₂ (kj - N₂) := by
      simp [out₂, Nat.add_sub_of_le (by omega : N₂ ≤ kj)]
    rw [hki, hkj]
    exact hN₃ (ki - N₂) (by omega) (kj - N₂) (by omega)
  have hcomp_i : T.compute (s i ++ w) =
      (T.runFrom q w).bind fun (r, outw) ↦ (T.term r).map fun outt ↦ out ki ++ (outw ++ outt) := by
    rw [T.compute_eq_bind, T.runFrom_append, hrun_i, Option.bind_some]
    cases hr : T.runFrom q w with
    | none => simp [hr]
    | some pr =>
      rcases pr with ⟨r, outw⟩
      simp only [hr, Option.map_some, Option.bind_some]
      cases T.term r <;> simp [List.append_assoc]
  have hcomp_j : T.compute (s j ++ w) =
      (T.runFrom q w).bind fun (r, outw) ↦ (T.term r).map fun outt ↦ out kj ++ (outw ++ outt) := by
    rw [T.compute_eq_bind, T.runFrom_append, hrun_j, Option.bind_some]
    cases hr : T.runFrom q w with
    | none => simp [hr]
    | some pr =>
      rcases pr with ⟨r, outw⟩
      simp only [hr, Option.map_some, Option.bind_some]
      cases T.term r <;> simp [List.append_assoc]
  change s i ++ w ∈ partPreimage T.compute Lset ↔ s j ++ w ∈ partPreimage T.compute Lset
  simp only [mem_partPreimage, hcomp_i, hcomp_j]
  cases hrw : T.runFrom q w with
  | none => simp
  | some pr =>
    rcases pr with ⟨r, outw⟩
    simp only [Option.bind_some]
    cases htr : T.term r with
    | none => simp
    | some outt =>
      simp only [Option.map_some, Option.some.injEq, exists_eq_right']
      exact nerodeEquiv_iff.mp hner_out (outw ++ outt)

/-- Corollary: every Wheeler function is Wheeler-continuous. -/
theorem IsWheelerFunction.wheelerContinuous {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] {f : List α → Option (List β)}
    (hf : IsWheelerFunction f) : IsWheelerContinuous f := by
  obtain ⟨Q, T, hW, rfl⟩ := isWheelerFunction_iff.mp hf
  exact hW.wheelerContinuous

/-! ### Closure of Wheeler Functions Under Composition (Lemma, `main.tex:521-671`) -/

/-- Equivalence relation `~` on `P = Pref(dom(g ∘ f))` grouping words that belong to the same
maximal convex component of `K_{p,r}` in `P` (`main.tex:604-608`). -/
private def compConvRel {α : Type u} {β : Type v} {γ : Type w} {Q₁ : Type u₁} {Q₂ : Type u₂}
    [LinearOrder α]
    (Tf : SubsequentialTransducer α β Q₁) (Tg : SubsequentialTransducer β γ Q₂)
    (u v : prefSet (partDom (productTransducer Tf Tg).compute)) : Prop :=
  let PT := productTransducer Tf Tg
  let P := prefSet (partDom PT.compute)
  PT.stateEquiv u.1 v.1 ∧ ∀ w ∈ colexUIcc P u.1 v.1, PT.stateEquiv u.1 w

private theorem compConvRel_equivalence {α : Type u} {β : Type v} {γ : Type w}
    {Q₁ : Type u₁} {Q₂ : Type u₂} [LinearOrder α]
    (Tf : SubsequentialTransducer α β Q₁) (Tg : SubsequentialTransducer β γ Q₂) :
    Equivalence (compConvRel Tf Tg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    refine ⟨SubsequentialTransducer.stateEquiv_iff.mpr rfl, fun w hw ↦ ?_⟩
    have hw' := mem_colexUIcc.mp hw
    have huw : w = u.1 := by
      rcases hw'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact colexLE_antisymm h2 h1
    rw [huw, SubsequentialTransducer.stateEquiv_iff]
  · intro u v ⟨huv, hall⟩
    have huv' := SubsequentialTransducer.stateEquiv_iff.mp huv
    refine ⟨SubsequentialTransducer.stateEquiv_iff.mpr huv'.symm, fun w hw ↦ ?_⟩
    have hw' := mem_colexUIcc_comm.mp hw
    have huw' := SubsequentialTransducer.stateEquiv_iff.mp (hall w hw')
    exact SubsequentialTransducer.stateEquiv_iff.mpr (huv'.symm.trans huw')
  · intro u v x ⟨huv, hall1⟩ ⟨hvx, hall2⟩
    have huv' := SubsequentialTransducer.stateEquiv_iff.mp huv
    have hvx' := SubsequentialTransducer.stateEquiv_iff.mp hvx
    refine ⟨SubsequentialTransducer.stateEquiv_iff.mpr (huv'.trans hvx'), fun w hw ↦ ?_⟩
    rcases colexUIcc_subset_union u.1 v.1 x.1 hw with hw1 | hw2
    · exact hall1 w hw1
    · have hvw' := SubsequentialTransducer.stateEquiv_iff.mp (hall2 w hw2)
      exact SubsequentialTransducer.stateEquiv_iff.mpr (huv'.trans hvw')

private def compConvSetoid {α : Type u} {β : Type v} {γ : Type w}
    {Q₁ : Type u₁} {Q₂ : Type u₂} [LinearOrder α]
    (Tf : SubsequentialTransducer α β Q₁) (Tg : SubsequentialTransducer β γ Q₂) :
    Setoid (prefSet (partDom (productTransducer Tf Tg).compute)) where
  r := compConvRel Tf Tg
  iseqv := compConvRel_equivalence Tf Tg

/-- Lemma (`main.tex:521-671`): if `f : α* ⇀ β*` and `g : β* ⇀ γ*` are realized by Wheeler
transducers, then their composition `g ∘ f` is realized by a Wheeler transducer. -/
theorem IsWheelerFunction.comp {α : Type u} {β : Type v} {γ : Type w}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    {f : List α → Option (List β)} {g : List β → Option (List γ)}
    (hf : IsWheelerFunction f) (hg : IsWheelerFunction g) :
    IsWheelerFunction (partComp g f) := by
  classical
  obtain ⟨Q₁, Tf, hWf, rfl⟩ := isWheelerFunction_iff.mp hf
  obtain ⟨Q₂, Tg, hWg, rfl⟩ := isWheelerFunction_iff.mp hg
  obtain ⟨hDFAf, hPMf⟩ := SubsequentialTransducer.isWheeler_iff.mp hWf
  obtain ⟨hDFAg, hPMg⟩ := SubsequentialTransducer.isWheeler_iff.mp hWg
  have : Finite Q₁ := (PartialDFA.isWheelerDFA_iff.mp hDFAf).1
  have : Finite Q₂ := (PartialDFA.isWheelerDFA_iff.mp hDFAg).1
  let PT := productTransducer Tf Tg
  have hPTcomp : PT.compute = partComp Tg.compute Tf.compute := productTransducer_compute Tf Tg
  by_cases hne : (partDom PT.compute).Nonempty
  · let P := prefSet (partDom PT.compute)
    let S := compConvSetoid Tf Tg
    -- Every word in `P` is readable in `PT`, `Tf`, and its `Tf`-output is readable in `Tg`.
    have hP_eval : ∀ w ∈ P, ∃ p r out₁,
        PT.toPartialDFA.eval w = some (p, r) ∧
        Tf.runFrom Tf.start w = some (p, out₁) ∧
        Tg.toPartialDFA.eval out₁ = some r := by
      intro w hw
      obtain ⟨⟨p, r⟩, hpr⟩ := PT.toPartialDFA.eval_isSome_of_mem_prefSet_accepts
        (by rw [← PT.partDom_compute_eq_accepts]; exact hw)
      obtain ⟨out₁, hrun, hevg⟩ := (productTransducer_eval Tf Tg w).mp hpr
      exact ⟨p, r, out₁, hpr, hrun, hevg⟩
    -- Right-invariance of `S`.
    have hRI : ∀ (u v : P) (a : α) (hu : u.1 ++ [a] ∈ P) (hv : v.1 ++ [a] ∈ P),
        S.r u v → S.r ⟨u.1 ++ [a], hu⟩ ⟨v.1 ++ [a], hv⟩ := by
      intro u v a hu hv ⟨huv, hall⟩
      have huv_a : PT.stateEquiv (u.1 ++ [a]) (v.1 ++ [a]) := by
        rw [SubsequentialTransducer.stateEquiv_iff, PartialDFA.eval_append_singleton,
          PartialDFA.eval_append_singleton, SubsequentialTransducer.stateEquiv_iff.mp huv]
      refine ⟨huv_a, fun w hw ↦ ?_⟩
      have hw' := mem_colexUIcc.mp hw
      rcases hw'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨t, rfl, ht1, ht2⟩ := exists_append_right_of_colexLE_between h1 h2
        have htP : t ∈ P := prefSet_prefix_closed hw'.1
        have hut : PT.stateEquiv u.1 t := hall t (mem_colexUIcc.mpr ⟨htP, Or.inl ⟨ht1, ht2⟩⟩)
        rw [SubsequentialTransducer.stateEquiv_iff, PartialDFA.eval_append_singleton,
          PartialDFA.eval_append_singleton, SubsequentialTransducer.stateEquiv_iff.mp hut]
      · obtain ⟨t, rfl, ht1, ht2⟩ := exists_append_right_of_colexLE_between h1 h2
        have htP : t ∈ P := prefSet_prefix_closed hw'.1
        have hut : PT.stateEquiv u.1 t := hall t (mem_colexUIcc.mpr ⟨htP, Or.inr ⟨ht1, ht2⟩⟩)
        rw [SubsequentialTransducer.stateEquiv_iff, PartialDFA.eval_append_singleton,
          PartialDFA.eval_append_singleton, SubsequentialTransducer.stateEquiv_iff.mp hut]
    have hRef : ∀ u v : P, S.r u v → PT.stateEquiv u.1 v.1 := fun _ _ h ↦ h.1
    -- Convexity of `S`-classes in `P`.
    have hConv : ∀ (u v z : P), S.r u v → colexLE u.1 z.1 → colexLE z.1 v.1 → S.r u z := by
      intro u v z ⟨_, hall⟩ huz hzv
      have huz_eq : PT.stateEquiv u.1 z.1 :=
        hall z.1 (mem_colexUIcc.mpr ⟨z.2, Or.inl ⟨huz, hzv⟩⟩)
      refine ⟨huz_eq, fun w hw ↦ ?_⟩
      have hw0 := mem_colexUIcc.mp hw
      apply hall w
      rw [mem_colexUIcc]
      rcases hw0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hw0.1, Or.inl ⟨h1, colexLE_trans h2 hzv⟩⟩
      · exact ⟨hw0.1, Or.inl ⟨colexLE_trans huz h1, colexLE_trans h2 (colexLE_trans huz hzv)⟩⟩
    -- Finite index of `S` via the finite convex decomposition of each `I_p`.
    have hSfin : Finite (Quotient S) := by
      have hPMf' : ∀ p : Q₁, ∃ Fam : Set (Set (List α)), Fam.Finite ∧
          (∀ C ∈ Fam, IsColexConvexIn (Tf.toPartialDFA.reachSet p) C ∧
            IsColexMonotoneOn Tf.output C) ∧
          (∀ x ∈ Tf.toPartialDFA.reachSet p, ∃ C ∈ Fam, x ∈ C) ∧
          Fam.PairwiseDisjoint id := fun p ↦ isColexPiecewiseMonotoneOn_iff.mp (hPMf p)
      choose partOf hpart_fin hpart_prop hpart_cov _ using hPMf'
      let Idx := Σ p : Q₁, Q₂ × {C : Set (List α) // C ∈ partOf p}
      have : ∀ p : Q₁, Finite {C : Set (List α) // C ∈ partOf p} := fun p ↦ hpart_fin p
      have : Finite Idx := inferInstance
      let cell : Idx → Set (List α) := fun ⟨p, r, C, _⟩ ↦
        {w ∈ P | w ∈ C ∧ PT.toPartialDFA.eval w = some (p, r)}
      have hcell_convex : ∀ idx : Idx, ∀ u v : P,
          u.1 ∈ cell idx → v.1 ∈ cell idx → S.r u v := by
        rintro ⟨p, r, C, hCp⟩ u v ⟨_, huC, huev⟩ ⟨_, hvC, hvev⟩
        have hCconv := isColexConvexIn_iff.mp (hpart_prop p C hCp).1
        have hCmon := isColexMonotoneOn_iff.mp (hpart_prop p C hCp).2
        have hIp_conv := isColexConvexIn_iff.mp (hDFAf.reachSet_convex p)
        have hJr_conv := isColexConvexIn_iff.mp (hDFAg.reachSet_convex r)
        obtain ⟨outu, hrunu, hevgu⟩ := (productTransducer_eval Tf Tg u.1).mp huev
        obtain ⟨outv, hrunv, hevgv⟩ := (productTransducer_eval Tf Tg v.1).mp hvev
        have houtu : Tf.output u.1 = some outu := by
          rw [Tf.output_eq_outFrom, Tf.outFrom_eq_map_snd, hrunu]; rfl
        have houtv : Tf.output v.1 = some outv := by
          rw [Tf.output_eq_outFrom, Tf.outFrom_eq_map_snd, hrunv]; rfl
        have huIp : u.1 ∈ Tf.toPartialDFA.reachSet p := hCconv.1 huC
        have hvIp : v.1 ∈ Tf.toPartialDFA.reachSet p := hCconv.1 hvC
        refine ⟨by rw [SubsequentialTransducer.stateEquiv_iff, huev, hvev], fun w hw ↦ ?_⟩
        have hw0 := mem_colexUIcc.mp hw
        obtain ⟨pw, rw_, outw, hprw, hrunw, hevgw⟩ := hP_eval w hw0.1
        have houtw : Tf.output w = some outw := by
          rw [Tf.output_eq_outFrom, Tf.outFrom_eq_map_snd, hrunw]; rfl
        have hw_eval_f : Tf.toPartialDFA.eval w = some pw := by
          rw [PartialDFA.eval_eq_evalFrom, Tf.toPartialDFA_start]
          exact (Tf.runFrom_eq_some_iff.mp hrunw).1
        have hw_def_f : (Tf.toPartialDFA.eval w).isSome := by simp [hw_eval_f]
        have hwIp : w ∈ Tf.toPartialDFA.reachSet p := by
          rcases hw0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hIp_conv.2 huIp hvIp hw_def_f h1 h2
          · exact hIp_conv.2 hvIp huIp hw_def_f h1 h2
        have hwC : w ∈ C := by
          rcases hw0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hCconv.2 huC hvC hwIp h1 h2
          · exact hCconv.2 hvC huC hwIp h1 h2
        have hpw : pw = p := by
          have hw2 : Tf.toPartialDFA.eval w = some p := PartialDFA.mem_reachSet.mp hwIp
          rw [hw_eval_f] at hw2
          exact Option.some.inj hw2
        subst hpw
        have hw_def_g : (Tg.toPartialDFA.eval outw).isSome := by simp [hevgw]
        have hevgu' : outu ∈ Tg.toPartialDFA.reachSet r := PartialDFA.mem_reachSet.mpr hevgu
        have hevgv' : outv ∈ Tg.toPartialDFA.reachSet r := PartialDFA.mem_reachSet.mpr hevgv
        have houtw_Jr : outw ∈ Tg.toPartialDFA.reachSet r := by
          rcases hw0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hCmon with hinc | hdec
            · exact hJr_conv.2 hevgu' hevgv' hw_def_g
                (hinc huC hwC h1 outu outw houtu houtw) (hinc hwC hvC h2 outw outv houtw houtv)
            · exact hJr_conv.2 hevgv' hevgu' hw_def_g
                (hdec hwC hvC h2 outw outv houtw houtv) (hdec huC hwC h1 outu outw houtu houtw)
          · rcases hCmon with hinc | hdec
            · exact hJr_conv.2 hevgv' hevgu' hw_def_g
                (hinc hvC hwC h1 outv outw houtv houtw) (hinc hwC huC h2 outw outu houtw houtu)
            · exact hJr_conv.2 hevgu' hevgv' hw_def_g
                (hdec hwC huC h2 outw outu houtw houtu) (hdec hvC hwC h1 outv outw houtv houtw)
        have hrw : rw_ = r := by
          have h1 : Tg.toPartialDFA.eval outw = some r := PartialDFA.mem_reachSet.mp houtw_Jr
          rw [hevgw] at h1
          exact Option.some.inj h1
        subst hrw
        rw [SubsequentialTransducer.stateEquiv_iff, huev, hprw]
      have hcov_idx : ∀ u : P, ∃ idx : Idx, u.1 ∈ cell idx := by
        intro u
        obtain ⟨p, r, out₁, hpr, hrun, _⟩ := hP_eval u.1 u.2
        have huIp : u.1 ∈ Tf.toPartialDFA.reachSet p := by
          rw [PartialDFA.mem_reachSet, PartialDFA.eval_eq_evalFrom, Tf.toPartialDFA_start]
          exact (Tf.runFrom_eq_some_iff.mp hrun).1
        obtain ⟨C, hCp, huC⟩ := hpart_cov p u.1 huIp
        exact ⟨⟨p, r, C, hCp⟩, u.2, huC, hpr⟩
      let enc : Quotient S → Idx := fun c ↦
        let u := (Quotient.exists_rep c).choose
        (hcov_idx u).choose
      have henc_inj : Function.Injective enc := by
        intro c₁ c₂ hEq
        let u₁ := (Quotient.exists_rep c₁).choose
        let u₂ := (Quotient.exists_rep c₂).choose
        have hc₁ : Quotient.mk S u₁ = c₁ := (Quotient.exists_rep c₁).choose_spec
        have hc₂ : Quotient.mk S u₂ = c₂ := (Quotient.exists_rep c₂).choose_spec
        have hu₁ : u₁.1 ∈ cell (enc c₁) := (hcov_idx u₁).choose_spec
        have hu₂ : u₂.1 ∈ cell (enc c₂) := (hcov_idx u₂).choose_spec
        rw [← hEq] at hu₂
        rw [← hc₁, ← hc₂]
        exact Quotient.sound (s := S) (hcell_convex (enc c₁) u₁ u₂ hu₁ hu₂)
      exact Finite.of_injective enc henc_inj
    -- Build the quotient transducer `T_q = PT_~` and verify it is Wheeler and computes `g ∘ f`.
    let Tq := quotientTransducer PT hne S hRI hRef
    have hTq_dfa : Tq.toPartialDFA.IsWheelerDFA :=
      quotientTransducer_isWheelerDFA_of_convex PT hne S hRI hRef hConv
    have hTq_pm : ∀ c : Quotient S,
        IsColexPiecewiseMonotoneOn Tq.output (Tq.toPartialDFA.reachSet c) := by
      intro c
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c
      obtain ⟨p, r, _, hpr, _, _⟩ := hP_eval u.1 u.2
      have hreach_sub_P : Tq.toPartialDFA.reachSet (Quotient.mk S u) ⊆ P := by
        intro w hw
        rw [PartialDFA.mem_reachSet, quotientTransducer_eval] at hw
        by_cases hwp : w ∈ P
        · exact hwp
        · rw [dite_eq_right_of_eq_false (eq_false hwp)] at hw
          cases hw
      have hreach_eval : ∀ w ∈ Tq.toPartialDFA.reachSet (Quotient.mk S u),
          PT.toPartialDFA.eval w = some (p, r) := by
        intro w hw
        have hwp : w ∈ P := hreach_sub_P hw
        rw [PartialDFA.mem_reachSet, quotientTransducer_eval] at hw
        rw [dite_eq_left_of_eq_true (eq_true hwp)] at hw
        have hrel : S.r ⟨w, hwp⟩ u := Quotient.exact (s := S) (Option.some.inj hw)
        rw [SubsequentialTransducer.stateEquiv_iff.mp (hRef ⟨w, hwp⟩ u hrel), hpr]
      have hreach_sub_Ip :
          Tq.toPartialDFA.reachSet (Quotient.mk S u) ⊆ Tf.toPartialDFA.reachSet p := by
        intro w hw
        obtain ⟨out₁, hrun, _⟩ := (productTransducer_eval Tf Tg w).mp (hreach_eval w hw)
        rw [PartialDFA.mem_reachSet, PartialDFA.eval_eq_evalFrom, Tf.toPartialDFA_start]
        exact (Tf.runFrom_eq_some_iff.mp hrun).1
      have hmaps : ∀ w ∈ Tq.toPartialDFA.reachSet (Quotient.mk S u),
          ∃ y ∈ Tg.toPartialDFA.reachSet r, Tf.output w = some y := by
        intro w hw
        obtain ⟨out₁, hrun, hevg⟩ := (productTransducer_eval Tf Tg w).mp (hreach_eval w hw)
        exact ⟨out₁, PartialDFA.mem_reachSet.mpr hevg,
          by rw [Tf.output_eq_outFrom, Tf.outFrom_eq_map_snd, hrun]; rfl⟩
      have hgdef : ∀ y ∈ Tg.toPartialDFA.reachSet r, (Tg.output y).isSome := by
        intro y hy
        have hy' : Tg.toPartialDFA.eval y = some r := PartialDFA.mem_reachSet.mp hy
        rw [← Tg.runFrom_start_fst_eq_eval] at hy'
        cases hr : Tg.runFrom Tg.start y with
        | none => simp [hr] at hy'
        | some pg =>
          rw [Tg.output_eq_outFrom, Tg.outFrom_eq_map_snd, hr]
          rfl
      have hcomp_pm : IsColexPiecewiseMonotoneOn (partComp Tg.output Tf.output)
          (Tq.toPartialDFA.reachSet (Quotient.mk S u)) :=
        ((hPMf p).subset hreach_sub_Ip).comp_on (hPMg r) hmaps hgdef
      refine hcomp_pm.congr fun w hw ↦ ?_
      rw [← productTransducer_output Tf Tg w]
      exact (quotientTransducer_output PT hne S hRI hRef (hreach_sub_P hw)).symm
    have hTq_wheeler : Tq.IsWheeler := SubsequentialTransducer.isWheeler_iff.mpr ⟨hTq_dfa, hTq_pm⟩
    have hTq_comp : Tq.compute = partComp Tg.compute Tf.compute := by
      rw [quotientTransducer_compute PT hne S hRI hRef, hPTcomp]
    rw [← hTq_comp]
    exact isWheelerFunction_of_transducer hTq_wheeler
  · -- Empty domain case: `g ∘ f` is everywhere undefined, realized by `emptyTransducer`.
    have hnone : partComp Tg.compute Tf.compute = fun _ ↦ none := by
      funext w
      cases h : partComp Tg.compute Tf.compute w with
      | none => rfl
      | some y =>
        exact (hne ⟨w, by rw [hPTcomp]; exact mem_partDom.mpr ⟨y, h⟩⟩).elim
    rw [hnone]
    exact isWheelerFunction_none

end Papers.arxiv_2606_29405
