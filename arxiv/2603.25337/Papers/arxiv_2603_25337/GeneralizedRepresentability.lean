module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Matsuoka, "On Representability of
   Multiple-Valued Functions by Linear Lambda Terms Typed with Second-order Polymorphic Type
   System", arXiv:2603.25337, https://arxiv.org/abs/2603.25337. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25337.CircuitRepresentability
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.FinRange

/-!
# Generalized Multiple-Valued Functions (Section 3.3, `main.tex:407-419`)

This module formalizes Main Theorem 2: heterogeneous unary combinators
`unaryHeteroComb : T_r -> T_{r'}` and arbitrary generalized multi-valued functions
`genMultiComb : T_{r_1} -> ... -> T_{r_k} -> T_{r'}` reducing via `StepBeta`.
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Section 3.3: Generalized multiple-valued functions (`main.tex:407-419`, Main Theorem 2) -/

/-- Heterogeneous unary combinator `T_r -> T_{r'}` representing `g : Fin r → Fin r'`
(`main.tex:413-419`), obtained by instantiating `'a` in `T_r` with `T_{r'}`. -/
@[expose] public def unaryHeteroComb (r r' : ℕ) [NeZero r']
    (g : Fin r → Fin r') : Term :=
  .abs (.app (Term.appList (.bvar 0) (descArgs fun k ↦ constComb r' (g k)))
    (valComb r' ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩))

/-- `unaryHeteroComb r r' g` is pure lambda (pair-free). -/
public theorem isPureLambda_unaryHeteroComb (r r' : ℕ) [NeZero r']
    (g : Fin r → Fin r') : (unaryHeteroComb r r' g).IsPureLambda := by
  refine ⟨Term.isPureLambda_appList trivial ?_, isPureLambda_valComb r' _⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact isPureLambda_constComb r' (g k)

/-- `unaryHeteroComb r r' g` is locally closed. -/
public theorem lc_unaryHeteroComb (r r' : ℕ) [NeZero r']
    (g : Fin r → Fin r') : (unaryHeteroComb r r' g).LC := by
  refine ⟨lcAt_appList Nat.zero_lt_one ?_, Term.lcAt_mono (lc_valComb r' _) (Nat.zero_le 1)⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact Term.lcAt_mono (lc_constComb r' (g k)) (Nat.zero_le 1)

/-- `unaryHeteroComb r r' g` has type `T_r -> T_{r'}` (`main.tex:414`). -/
public theorem hasType_unaryHeteroComb (r r' : ℕ) [NeZero r']
    (g : Fin r → Fin r') :
    HasType [] (unaryHeteroComb r r' g) (.arr (Ty.baseType r) (Ty.baseType r')) := by
  refine HasTypeGen.abs ∅ (Ty.lc_baseType r) fun h _ ↦ ?_
  have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun k ↦ constComb r' (g k)))
      (valComb r' ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩)).openTm (.fvar h) =
      .app (Term.appList (.fvar h) (descArgs fun k ↦ constComb r' (g k)))
        (valComb r' ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩) := by
    simp [Term.openTm_appList, Term.openTm_of_lc (lc_valComb r' _),
      map_openTm_descArgs_of_lc (fun k ↦ lc_constComb r' (g k))]
  rw [hopen]
  have hh : HasType [(h, Ty.baseType r)] (.fvar h)
      (Ty.iterArr r (.arr (Ty.baseType r') (Ty.baseType r'))
        (.arr (Ty.baseType r') (Ty.baseType r'))) := by
    have h1 := HasTypeGen.id (mono := false) (x := h) (A := Ty.baseType r) (Ty.lc_baseType r)
    simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
      HasTypeGen.allInst h1 (B := Ty.baseType r') (Ty.lc_baseType r') (by simp)
  have happ : HasType [(h, Ty.baseType r)]
      (Term.appList (.fvar h) (descArgs fun k ↦ constComb r' (g k)))
      (.arr (Ty.baseType r') (Ty.baseType r')) := by
    refine hasTypeGen_appList_closed (A := .arr (Ty.baseType r') (Ty.baseType r'))
      (args := descArgs fun k ↦ constComb r' (g k)) (by simpa using hh) ?_
    intro s hs
    simp only [descArgs_eq_reverse_map, List.mem_map] at hs
    rcases hs with ⟨k, _, rfl⟩
    exact (hasMonoType_constComb r' (g k)).mono_to_poly
  exact HasTypeGen.app_closed_r happ (hasType_valComb r' _)

/-- `unaryHeteroComb r r' g` faithfully represents `g : Fin r → Fin r'` via `StepBeta1`
(`main.tex:413-419`). -/
public theorem unaryHeteroComb_beta1 (r r' : ℕ) [NeZero r']
    (g : Fin r → Fin r') (x : Fin r) :
    Relation.ReflTransGen StepBeta1 (.app (unaryHeteroComb r r' g) (valComb r x))
      (valComb r' (g x)) := by
  have hr_ne : r ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)
  have h1 : StepBeta1 (.app (unaryHeteroComb r r' g) (valComb r x))
      (.app (Term.appList (valComb r x) (descArgs fun k ↦ constComb r' (g k)))
        (valComb r' ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩)) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_unaryHeteroComb r r' g) (lc_valComb r x))
    have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun k ↦ constComb r' (g k)))
        (valComb r' ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩)).openTm (valComb r x) =
        .app (Term.appList (valComb r x) (descArgs fun k ↦ constComb r' (g k)))
          (valComb r' ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩) := by
      simp [Term.openTm_appList, Term.openTm_of_lc (lc_valComb r' _),
        map_openTm_descArgs_of_lc (fun k ↦ lc_constComb r' (g k))]
    rw [hopen] at hhead; exact hhead
  have h2 := (valComb_apply_steps r x (fun k ↦ constComb r' (g k))
    (fun k ↦ lc_constComb r' (g k)) (valComb r' ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩)
    (lc_valComb r' _)).reflTransGen
  have hfin_ne : ∀ (m : ℕ) (g' : Fin (m + 1) → Fin r') (x' : Fin (m + 1)),
      (List.finRange (m + 1)).map (fun k ↦ g' (finAddMod x' k)) =
      g' x' :: ((List.finRange (m + 1)).tail.map (fun k ↦ g' (finAddMod x' k))) := by
    intro m g' x'
    simp only [List.finRange_succ, List.map_cons, List.tail_cons]
    congr 2; ext; simp [finAddMod_val, Nat.mod_eq_of_lt x'.isLt]
  have hfin_ne' : (List.finRange r).map (fun k ↦ g (finAddMod x k)) =
      g x :: ((List.finRange r).tail.map (fun k ↦ g (finAddMod x k))) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne
    exact hfin_ne m g x
  have h3 : Relation.ReflTransGen StepBeta1
      (composeChain ((List.finRange r).map fun k ↦ constComb r' (g (finAddMod x k)))
        (valComb r' ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩))
      (valComb r' (g x)) := by
    have hmap : (List.finRange r).map (fun k ↦ constComb r' (g (finAddMod x k))) =
        ((List.finRange r).map fun k ↦ g (finAddMod x k)).map (constComb r') := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hfin_ne']
    exact composeChain_constComb_beta1 r' _ (g x) _
  exact (Relation.ReflTransGen.single h1).trans (h2.trans h3)

/-- Wraps a homogeneous `k`-ary combinator `core : U_{k, R}` with input embeddings `inMaps` and
an output projection `outMap` to form a generalized multi-valued combinator of type
`T_{r_1} -> ... -> T_{r_k} -> T_{r'}`. -/
@[expose] public def wrapHeteroComb (inMaps : List Term) (outMap core : Term) : Term :=
  Term.absN inMaps.length
    (.app outMap (Term.appList core
      ((List.finRange inMaps.length).map fun i ↦
        .app (inMaps[i.val]'i.isLt) (.bvar (inMaps.length - 1 - i.val)))))

/-- `wrapHeteroComb` is pure lambda whenever its components are. -/
public theorem isPureLambda_wrapHeteroComb {inMaps : List Term} {outMap core : Term}
    (hin : ∀ m ∈ inMaps, m.IsPureLambda) (hout : outMap.IsPureLambda) (hcore : core.IsPureLambda) :
    (wrapHeteroComb inMaps outMap core).IsPureLambda := by
  refine Term.isPureLambda_absN ⟨hout, Term.isPureLambda_appList hcore ?_⟩
  intro s hs
  simp only [List.mem_map] at hs
  rcases hs with ⟨i, _, rfl⟩
  exact ⟨hin _ (List.getElem_mem i.isLt), trivial⟩

/-- Typing for `wrapHeteroComb` (`main.tex:409`). -/
public theorem hasType_wrapHeteroComb {R r' : ℕ} {rs : List ℕ} {inMaps : List Term}
    {outMap core : Term}
    (hlen : inMaps.length = rs.length)
    (hin : ∀ (i : ℕ) (h1 : i < inMaps.length) (h2 : i < rs.length),
      HasType [] (inMaps[i]'h1) (.arr (Ty.baseType (rs[i]'h2)) (Ty.baseType R)))
    (hout : HasType [] outMap (.arr (Ty.baseType R) (Ty.baseType r')))
    (hcore : HasType [] core (Ty.arrowType rs.length R)) :
    HasType [] (wrapHeteroComb inMaps outMap core) (Ty.genArrowType rs r') := by
  have hty_eq : Ty.genArrowType rs r' = arrowList (rs.map Ty.baseType) (Ty.baseType r') := by
    clear hlen hin hcore
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [ih]
  rw [hty_eq]
  have hlen_ty : (rs.map Ty.baseType).length = inMaps.length := by simp [hlen]
  have habs_eq : wrapHeteroComb inMaps outMap core =
      Term.absN (rs.map Ty.baseType).length
        (.app outMap (Term.appList core
          ((List.finRange inMaps.length).map fun i ↦
            .app (inMaps[i.val]'i.isLt) (.bvar (inMaps.length - 1 - i.val))))) := by
    rw [wrapHeteroComb, hlen_ty]
  rw [habs_eq]
  refine hasTypeGen_absN ∅ _ ?_ ?_
  · intro A hA; simp only [List.mem_map] at hA; rcases hA with ⟨_, _, rfl⟩; exact Ty.lc_baseType _
  · intro xs hxs_len hnd _
    rw [hlen_ty] at hxs_len
    have hss_lc : ∀ s ∈ xs.map Term.fvar, s.LC := by
      intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
    have hopen : openListDesc (xs.map Term.fvar)
        (.app outMap (Term.appList core
          ((List.finRange inMaps.length).map fun i ↦
            .app (inMaps[i.val]'i.isLt) (.bvar (inMaps.length - 1 - i.val))))) =
        .app outMap (Term.appList core
          ((List.finRange inMaps.length).map fun i ↦
            .app (inMaps[i.val]'i.isLt) (.fvar (xs[i.val]'(by omega))))) := by
      simp only [openListDesc_app, openListDesc_appList, openListDesc_of_lc _ hout.lc_term,
        openListDesc_of_lc _ hcore.lc_term, List.map_map]
      congr 2
      apply List.ext_getElem (by simp)
      intro k hk₁ hk₂
      simp only [List.length_map, List.length_finRange] at hk₁
      simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange, Fin.val_cast,
        openListDesc_app]
      have hkin : (inMaps[k]'hk₁).LC := (hin k hk₁ (by omega)).lc_term
      rw [openListDesc_of_lc _ hkin]
      rw [openListDesc_bvar_lt hss_lc (by simp [hxs_len]; omega)]
      simp only [List.getElem_map, List.length_map, hxs_len]
      congr 3; omega
    rw [hopen]
    -- Type `appList core args` by induction on a prefix of `(inMaps.zip (xs.zip rs))`.
    have happ_args : ∀ (l : List (Term × ℕ × ℕ)) (A : Ty) (Γ₀ : Ctx) (t₀ : Term),
        HasType Γ₀ t₀ (Ty.iterArr l.length (Ty.baseType R) A) →
        (l.map fun p ↦ p.2.1).Nodup →
        (∀ p ∈ l, p.2.1 ∉ ctxDom Γ₀) →
        (∀ p ∈ l, HasType [] p.1 (.arr (Ty.baseType p.2.2) (Ty.baseType R))) →
        HasType (Γ₀ ++ l.map fun p ↦ (p.2.1, Ty.baseType p.2.2))
          (Term.appList t₀ (l.map fun p ↦ .app p.1 (.fvar p.2.1))) A := by
      intro l
      induction l with
      | nil => intro A Γ₀ t₀ ht₀ _ _ _; simpa using ht₀
      | cons p l ih =>
        intro A Γ₀ t₀ ht₀ hnd_l hdisj_l hmaps_l
        rw [List.map_cons, List.nodup_cons] at hnd_l
        have hp_map := hmaps_l p List.mem_cons_self
        have hp_app : HasType [(p.2.1, Ty.baseType p.2.2)] (.app p.1 (.fvar p.2.1))
            (Ty.baseType R) :=
          HasTypeGen.app_closed_l hp_map (HasTypeGen.id (Ty.lc_baseType _))
        have hdisj_p : Disjoint (ctxDom Γ₀) (ctxDom [(p.2.1, Ty.baseType p.2.2)]) := by
          simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
            Finset.disjoint_empty_right, and_true]
          exact hdisj_l p List.mem_cons_self
        have ht₁ := HasTypeGen.app ht₀ hp_app hdisj_p
        have hdisj' : ∀ q ∈ l, q.2.1 ∉ ctxDom (Γ₀ ++ [(p.2.1, Ty.baseType p.2.2)]) := by
          intro q hq hm
          simp only [ctxDom_append, ctxDom_cons, ctxDom_nil, Finset.mem_union, Finset.mem_insert,
            Finset.notMem_empty, or_false] at hm
          rcases hm with hG | heq
          · exact hdisj_l q (List.mem_cons_of_mem _ hq) hG
          · exact hnd_l.1 (heq ▸ List.mem_map_of_mem hq)
        simpa [List.append_assoc] using ih A (Γ₀ ++ [(p.2.1, Ty.baseType p.2.2)])
          (.app t₀ (.app p.1 (.fvar p.2.1))) ht₁ hnd_l.2 hdisj'
          (fun q hq ↦ hmaps_l q (List.mem_cons_of_mem _ hq))
    let triples : List (Term × ℕ × ℕ) :=
      (List.finRange inMaps.length).map fun i ↦
        (inMaps[i.val]'i.isLt, xs[i.val]'(by omega), rs[i.val]'(by omega))
    have hlen_tr : triples.length = rs.length := by simp [triples, hlen]
    have hmap_vars : (triples.map fun p ↦ p.2.1) = xs := by
      apply List.ext_getElem (by simp [triples, hxs_len])
      intro k _ _; simp [triples]
    have hmap_args : (triples.map fun p ↦ Term.app p.1 (.fvar p.2.1)) =
        (List.finRange inMaps.length).map fun i ↦
          Term.app (inMaps[i.val]'i.isLt) (.fvar (xs[i.val]'(by omega))) := by
      simp [triples, List.map_map, Function.comp_def]
    have hmap_ctx : (triples.map fun p ↦ (p.2.1, Ty.baseType p.2.2)) =
        xs.zip (rs.map Ty.baseType) := by
      apply List.ext_getElem (by simp [triples, hxs_len, hlen])
      intro k hk₁ hk₂
      simp [triples]
    have hcore' : HasType [] core (Ty.iterArr triples.length (Ty.baseType R) (Ty.baseType R)) := by
      rw [hlen_tr]; exact hcore
    have hder := happ_args triples (Ty.baseType R) [] core hcore' (hmap_vars ▸ hnd) (by simp)
      (fun p hp ↦ by
        simp only [triples, List.mem_map] at hp
        rcases hp with ⟨i, _, rfl⟩
        exact hin i.val i.isLt (by omega))
    rw [List.nil_append, hmap_args, hmap_ctx] at hder
    have houter := HasTypeGen.app_closed_l hout hder
    rw [List.append_nil]
    exact houter.perm (List.reverse_perm _).symm

/-- Common upper-bound radix `max r' (rs.foldl max 1)` used to embed heterogeneous inputs. -/
@[expose] public def commonRadix (rs : List ℕ) (r' : ℕ) : ℕ :=
  max r' (rs.foldl max 1)

/-- `commonRadix rs r'` is always nonzero (`≥ 1`). -/
public instance instNeZeroCommonRadix (rs : List ℕ) (r' : ℕ) : NeZero (commonRadix rs r') := by
  have h1 : ∀ (l : List ℕ) (m : ℕ), 1 ≤ m → 1 ≤ l.foldl max m := by
    intro l
    induction l with
    | nil => intro m hm; exact hm
    | cons a l ih => intro m hm; exact ih (max m a) (le_trans hm (le_max_left m a))
  exact ⟨by have := h1 rs 1 (le_refl 1); dsimp [commonRadix]; omega⟩

/-- Every input radix `r_i ∈ rs` satisfies `r_i ≤ commonRadix rs r'`. -/
public theorem le_commonRadix_of_mem {rs : List ℕ} {r' r : ℕ} (hr : r ∈ rs) :
    r ≤ commonRadix rs r' := by
  have hfold : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, x ≤ l.foldl max m) ∧ m ≤ l.foldl max m := by
    intro l
    induction l with
    | nil => intro m; exact ⟨by simp, le_refl m⟩
    | cons a l ih =>
      intro m
      rcases ih (max m a) with ⟨hmem, hle⟩
      refine ⟨fun x hx ↦ ?_, le_trans (le_max_left m a) hle⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right m x) hle
      · exact hmem x hx'
  exact le_trans ((hfold rs 1).1 r hr) (le_max_right r' _)

/-- Heterogeneous tuple of base values `[v_{xs 0}, ..., v_{xs (k-1)}]` for `rs : List ℕ`. -/
@[expose] public def genValArgs {rs : List ℕ} (xs : (i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) :
    List Term :=
  (List.finRange rs.length).map fun i ↦ valComb (rs[i.val]'i.isLt) (xs i)

/-- Length of `genValArgs xs` is `rs.length`. -/
@[simp] public theorem length_genValArgs {rs : List ℕ}
    (xs : (i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) :
    (genValArgs xs).length = rs.length := by
  simp [genValArgs]

/-- Characterization of `genValArgs xs` as a map over `List.finRange rs.length`. -/
public theorem genValArgs_eq_map_finRange {rs : List ℕ}
    (xs : (i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) :
    genValArgs xs = (List.finRange rs.length).map fun i ↦ valComb (rs[i.val]'i.isLt) (xs i) := rfl

/-- Main Theorem 2 combinator (Section 3.3, `main.tex:407-419`): generalized multi-valued
function combinator of type `T_{r_1} -> ... -> T_{r_k} -> T_{r'}` representing an arbitrary
function `f : ((i : Fin rs.length) → Fin rs[i]) → Fin r'`. -/
@[expose] public def genMultiComb (rs : List ℕ) (hrs : ∀ r ∈ rs, 1 ≤ r) (r' : ℕ) [NeZero r']
    (f : ((i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) → Fin r') : Term :=
  let R := commonRadix rs r'
  let inMaps : List Term :=
    List.ofFn fun i : Fin rs.length ↦
      unaryHeteroComb (rs[i.val]'i.isLt) R
        (Fin.castLE (le_commonRadix_of_mem (List.getElem_mem i.isLt)))
  let outMap : Term :=
    unaryHeteroComb R r' fun y ↦
      if h : y.val < r' then ⟨y.val, h⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩
  let fExt : (Fin rs.length → Fin R) → Fin R := fun ys ↦
    Fin.castLE (le_max_left r' _)
      (f fun i ↦
        if h : (ys i).val < rs[i.val]'i.isLt then ⟨(ys i).val, h⟩
        else ⟨0, hrs _ (List.getElem_mem i.isLt)⟩)
  wrapHeteroComb inMaps outMap (circuitComb rs.length R fExt)

/-- Main Theorem 2 (typing, `main.tex:409`): `genMultiComb rs hrs r' f` has type
`Ty.genArrowType rs r'`. -/
public theorem hasType_genMultiComb (rs : List ℕ) (hrs : ∀ r ∈ rs, 1 ≤ r) (r' : ℕ) [NeZero r']
    (f : ((i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) → Fin r') :
    HasType [] (genMultiComb rs hrs r' f) (Ty.genArrowType rs r') := by
  unfold genMultiComb
  refine hasType_wrapHeteroComb (R := commonRadix rs r') (by simp) ?_
    (hasType_unaryHeteroComb _ _ _) (hasType_circuitComb _ _ _)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  exact hasType_unaryHeteroComb (rs[i]'h2) (commonRadix rs r') _

/-- Main Theorem 2 (soundness, `main.tex:407-419`): `genMultiComb rs hrs r' f` faithfully
represents EVERY generalized multi-valued function `f` via `StepBeta`. -/
public theorem genMultiComb_represents (rs : List ℕ) (hrs : ∀ r ∈ rs, 1 ≤ r) (r' : ℕ) [NeZero r']
    (f : ((i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) → Fin r')
    (xs : (i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) :
    Relation.ReflTransGen StepBeta
      (Term.appList (genMultiComb rs hrs r' f) (genValArgs xs)) (valComb r' (f xs)) := by
  unfold genMultiComb
  dsimp only
  let R := commonRadix rs r'
  let inMaps : List Term :=
    List.ofFn fun i : Fin rs.length ↦
      unaryHeteroComb (rs[i.val]'i.isLt) R
        (Fin.castLE (le_commonRadix_of_mem (List.getElem_mem i.isLt)))
  let outMap : Term :=
    unaryHeteroComb R r' fun y ↦
      if h : y.val < r' then ⟨y.val, h⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩
  let fExt : (Fin rs.length → Fin R) → Fin R := fun ys ↦
    Fin.castLE (le_max_left r' _)
      (f fun i ↦
        if h : (ys i).val < rs[i.val]'i.isLt then ⟨(ys i).val, h⟩
        else ⟨0, hrs _ (List.getElem_mem i.isLt)⟩)
  let core := circuitComb rs.length R fExt
  have hlen_in : inMaps.length = rs.length := by simp [inMaps]
  have hlen_args : (genValArgs xs).length = inMaps.length := by simp [genValArgs, hlen_in]
  have hout_lc : outMap.LC := lc_unaryHeteroComb _ _ _
  have hcore_lc : core.LC := (hasType_circuitComb _ _ _).lc_term
  have hargs_lc : ∀ s ∈ genValArgs xs, s.LC := by
    intro s hs; simp only [genValArgs, List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩
    exact lc_valComb _ _
  have hmaps_lc : ∀ i : Fin inMaps.length, (inMaps[i.val]'i.isLt).LC := by
    intro i
    simp only [inMaps, List.getElem_ofFn]
    exact lc_unaryHeteroComb _ _ _
  have hbody_lc : (Term.app outMap (Term.appList core
      ((List.finRange inMaps.length).map fun i ↦
        .app (inMaps[i.val]'i.isLt) (.bvar (inMaps.length - 1 - i.val))))).LCAt
      inMaps.length := by
    refine ⟨Term.lcAt_mono hout_lc (Nat.zero_le _),
      lcAt_appList (Term.lcAt_mono hcore_lc (Nat.zero_le _)) ?_⟩
    intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨i, _, rfl⟩
    exact ⟨Term.lcAt_mono (hmaps_lc i) (Nat.zero_le _), Term.lcAt_bvar_of_lt (by omega)⟩
  have h1 := ReflTransGen.beta_of_beta1
    (absN_appList_steps hlen_args hbody_lc hargs_lc).reflTransGen
  let ys : Fin rs.length → Fin R :=
    fun i ↦ Fin.castLE (le_commonRadix_of_mem (List.getElem_mem i.isLt)) (xs i)
  have hopen : openListDesc (genValArgs xs)
      (.app outMap (Term.appList core
        ((List.finRange inMaps.length).map fun i ↦
          .app (inMaps[i.val]'i.isLt) (.bvar (inMaps.length - 1 - i.val))))) =
      .app outMap (Term.appList core
        ((List.finRange rs.length).map fun i ↦
          .app (inMaps[i.val]'(by rw [hlen_in]; exact i.isLt))
            (valComb (rs[i.val]'i.isLt) (xs i)))) := by
    simp only [openListDesc_app, openListDesc_appList,
      openListDesc_of_lc _ hout_lc, openListDesc_of_lc _ hcore_lc, List.map_map]
    congr 2
    apply List.ext_getElem (by simp [hlen_in])
    intro k hk₁ hk₂
    have hki : k < inMaps.length := by simpa [hlen_in] using hk₂
    simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange, Fin.val_cast,
      openListDesc_app]
    rw [openListDesc_of_lc _ (hmaps_lc ⟨k, hki⟩)]
    rw [openListDesc_bvar_lt hargs_lc (by simp [hlen_args]; omega)]
    congr 1
    have hsub : (genValArgs xs).length - 1 - (inMaps.length - 1 - k) = k := by omega
    simp only [hsub]
    simp only [genValArgs, List.getElem_map]
  rw [hopen] at h1
  -- Reduce each embedded argument `(inMaps[i]) (v_{xs i}) ⟶* valComb R (ys i)`.
  have hlift_args : ∀ (l₁ l₂ : List Term) (t₀ : Term), t₀.LC →
      (∀ a ∈ l₁, a.LC) → (∀ b ∈ l₂, b.LC) →
      List.Forall₂ (Relation.ReflTransGen StepBeta) l₁ l₂ →
      Relation.ReflTransGen StepBeta (Term.appList t₀ l₁) (Term.appList t₀ l₂) := by
    intro l₁ l₂
    induction l₁ generalizing l₂ with
    | nil =>
      intro t₀ _ _ _ hfa; cases hfa; exact Relation.ReflTransGen.refl
    | cons a l₁ ih =>
      intro t₀ ht₀ hl₁ hl₂ hfa
      cases hfa with
      | cons hab htail =>
        have hstep := ReflTransGen.cong_appR ht₀ hab
        have h1' := beta_appList_left l₁ (fun u hu ↦ hl₁ u (List.mem_cons_of_mem _ hu)) hstep
        exact h1'.trans (ih _ (.app t₀ _) ⟨ht₀, hl₂ _ List.mem_cons_self⟩
          (fun u hu ↦ hl₁ u (List.mem_cons_of_mem _ hu))
          (fun u hu ↦ hl₂ u (List.mem_cons_of_mem _ hu)) htail)
  have hfa : List.Forall₂ (Relation.ReflTransGen StepBeta)
      ((List.finRange rs.length).map fun i ↦
        .app (inMaps[i.val]'(by rw [hlen_in]; exact i.isLt)) (valComb (rs[i.val]'i.isLt) (xs i)))
      (valArgs ys) := by
    rw [valArgs_eq_map_finRange, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun i _ ↦ ?_
    simp only [inMaps, List.getElem_ofFn]
    exact ReflTransGen.beta_of_beta1 (unaryHeteroComb_beta1 _ _ _ (xs i))
  have hl1_lc : ∀ a ∈ ((List.finRange rs.length).map fun i ↦
      Term.app (inMaps[i.val]'(by rw [hlen_in]; exact i.isLt))
        (valComb (rs[i.val]'i.isLt) (xs i))), a.LC := by
    intro a ha; simp only [List.mem_map] at ha; rcases ha with ⟨i, _, rfl⟩
    exact ⟨hmaps_lc ⟨i.val, by rw [hlen_in]; exact i.isLt⟩, lc_valComb _ _⟩
  have h2 := ReflTransGen.cong_appR hout_lc
    (hlift_args _ _ core hcore_lc hl1_lc (lc_valArgs ys) hfa)
  have h3 := ReflTransGen.cong_appR hout_lc
    (circuitComb_represents rs.length R fExt ys)
  have h4 := ReflTransGen.beta_of_beta1 (unaryHeteroComb_beta1 R r'
    (fun y ↦ if h : y.val < r' then ⟨y.val, h⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩)
    (fExt ys))
  have hf_eq : (if h : (fExt ys).val < r' then ⟨(fExt ys).val, h⟩
      else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩) = f xs := by
    have hinner : (fun i : Fin rs.length ↦
        if h : (ys i).val < rs[i.val]'i.isLt then ⟨(ys i).val, h⟩
        else ⟨0, hrs _ (List.getElem_mem i.isLt)⟩) = xs := by
      ext i
      simp [ys, (xs i).isLt]
    simp [fExt, hinner, Fin.castLE, (f xs).isLt]
  rw [hf_eq] at h4
  exact h1.trans (h2.trans (h3.trans h4))

end Papers.arxiv_2603_25337
