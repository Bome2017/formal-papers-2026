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

public import Papers.arxiv_2603_25337.BinaryCombinators
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.FinRange

/-!
# Tuple Application and Base-Type Duplication (Section 3.1, `main.tex:339-358`)

This module formalizes `tpAppComb` (`tp_app`), the literal ascending `copy2CombLiteral` with its
counterexample at `r = 2, i = 0` (Discrepancy #4, `main.tex:348`), the repaired `copy2Comb`
(`copy_r`), and the generalized `n`-fold base-type duplicator `copyNComb` (`copy_{r,n}`).
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Tuple application `tp_app` and base-type duplication `copy_r`, `copy_{r,n}`
(`main.tex:339-358`, Discrepancy #4) -/

/-- Tuple application combinator `tp_app` (`main.tex:340-341`):
`fun tp_app h z = let val (f, g) = h in let val (x, y) = z in (f x, g y) end end`. -/
@[expose] public def tpAppComb : Term :=
  .abs (.abs (.letPair (.bvar 1) (.letPair (.bvar 2)
    (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0))))))

/-- `tpAppComb` is locally closed. -/
public theorem lc_tpAppComb : tpAppComb.LC :=
  ⟨Term.lcAt_bvar_of_lt (by omega),
    ⟨Term.lcAt_bvar_of_lt (by omega),
      ⟨⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_bvar_of_lt (by omega)⟩,
        ⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_bvar_of_lt (by omega)⟩⟩⟩⟩

/-- `tpAppComb` has type `(A -> B) * (C -> D) -> (A * C) -> (B * D)` for all locally closed types
`A, B, C, D`. -/
public theorem hasType_tpAppComb {A B C D : Ty} (hA : A.LC) (hB : B.LC) (hC : C.LC) (hD : D.LC) :
    HasType [] tpAppComb (.arr (.prod (.arr A B) (.arr C D)) (.arr (.prod A C) (.prod B D))) := by
  refine HasTypeGen.abs ∅ ⟨⟨hA, hB⟩, ⟨hC, hD⟩⟩ fun h _ ↦ ?_
  have hopenH : (Term.abs (.letPair (.bvar 1) (.letPair (.bvar 2)
      (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0)))))).openTm (.fvar h) =
      .abs (.letPair (.fvar h) (.letPair (.bvar 2)
        (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0))))) := by
    simp
  rw [hopenH]
  refine HasTypeGen.abs {h} ⟨hA, hC⟩ fun z hz ↦ ?_
  have hhz : h ≠ z := fun heq ↦ hz (heq ▸ Finset.mem_singleton_self h)
  have hopenZ : (Term.letPair (.fvar h) (.letPair (.bvar 2)
      (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0))))).openTm (.fvar z) =
      .letPair (.fvar h) (.letPair (.fvar z)
        (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0)))) := by
    simp
  rw [hopenZ]
  have hder : HasType ([(h, .prod (.arr A B) (.arr C D))] ++ [(z, .prod A C)])
      (.letPair (.fvar h) (.letPair (.fvar z)
        (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0)))))
      (.prod B D) := by
    refine HasTypeGen.letPair {h, z} (HasTypeGen.id ⟨⟨hA, hB⟩, ⟨hC, hD⟩⟩) ?_ ?_
    · intro f g hf hg hfg
      have hfz : f ≠ z :=
        fun heq ↦ hf (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
      have hgz : g ≠ z :=
        fun heq ↦ hg (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
      have hopenFG : (Term.letPair (.fvar z)
          (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0)))).openPair
          (.fvar f) (.fvar g) =
          .letPair (.fvar z) (.pair (.app (.fvar f) (.bvar 1)) (.app (.fvar g) (.bvar 0))) := by
        simp
      rw [hopenFG]
      have hder2 : HasType ([(z, .prod A C)] ++ [(f, .arr A B), (g, .arr C D)])
          (.letPair (.fvar z) (.pair (.app (.fvar f) (.bvar 1)) (.app (.fvar g) (.bvar 0))))
          (.prod B D) := by
        refine HasTypeGen.letPair {h, z, f, g} (HasTypeGen.id ⟨hA, hC⟩) ?_ ?_
        · intro x y hx hy hxy
          have hxf : x ≠ f := fun heq ↦
            hx (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_self f _)))
          have hxg : x ≠ g := fun heq ↦
            hx (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self g))))
          have hyf : y ≠ f := fun heq ↦
            hy (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_self f _)))
          have hyg : y ≠ g := fun heq ↦
            hy (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self g))))
          have hopenXY : (Term.pair (.app (.fvar f) (.bvar 1)) (.app (.fvar g) (.bvar 0))).openPair
              (.fvar x) (.fvar y) =
              .pair (.app (.fvar f) (.fvar x)) (.app (.fvar g) (.fvar y)) := by
            simp
          rw [hopenXY]
          have hfx : HasType [(f, .arr A B), (x, A)] (.app (.fvar f) (.fvar x)) B := by
            refine HasTypeGen.app (HasTypeGen.id ⟨hA, hB⟩) (HasTypeGen.id hA) ?_
            simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
              Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty,
              or_false]
            exact hxf
          have hgy : HasType [(g, .arr C D), (y, C)] (.app (.fvar g) (.fvar y)) D := by
            refine HasTypeGen.app (HasTypeGen.id ⟨hC, hD⟩) (HasTypeGen.id hC) ?_
            simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
              Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty,
              or_false]
            exact hyg
          have hpair : HasType ([(f, .arr A B), (x, A)] ++ [(g, .arr C D), (y, C)])
              (.pair (.app (.fvar f) (.fvar x)) (.app (.fvar g) (.fvar y))) (.prod B D) := by
            refine HasTypeGen.pair hfx hgy ?_
            simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
              Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty,
              or_false, not_or]
            exact ⟨⟨hfg.symm, hxg.symm⟩, ⟨hyf, hxy.symm⟩⟩
          have hp : ([(f, .arr A B), (x, A)] ++ [(g, .arr C D), (y, C)]).Perm
              [(x, A), (y, C), (f, .arr A B), (g, .arr C D)] := by
            have h1 : ([(f, .arr A B), (x, A), (g, .arr C D), (y, C)]).Perm
                ([(x, A), (f, .arr A B), (y, C), (g, .arr C D)]) :=
              (List.Perm.swap _ _ _).trans
                (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
            have h2 : ([(x, A), (f, .arr A B), (y, C), (g, .arr C D)]).Perm
                ([(x, A), (y, C), (f, .arr A B), (g, .arr C D)]) :=
              List.Perm.cons _ (List.Perm.swap _ _ _)
            exact h1.trans h2
          exact hpair.perm hp
        · simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
            Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
          exact ⟨hfz, hgz⟩
      have hp2 : ([(z, Ty.prod A C)] ++ [(f, Ty.arr A B), (g, Ty.arr C D)]).Perm
          [(f, Ty.arr A B), (g, Ty.arr C D), (z, Ty.prod A C)] :=
        List.perm_append_comm
      exact hder2.perm hp2
    · simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
      exact hhz.symm
  exact hder.perm (List.Perm.swap _ _ _)

/-- `tpAppComb (f, g) (x, y) ⟶* (f x, g y)` in 4 `StepBeta` steps (`β₁, β₁, β₂, β₂`). -/
public theorem tpAppComb_beta {f g x y : Term} (hf : f.LC) (hg : g.LC) (hx : x.LC) (hy : y.LC) :
    Relation.ReflTransGen StepBeta (.app (.app tpAppComb (.pair f g)) (.pair x y))
      (.pair (.app f x) (.app g y)) := by
  have hfg_lc : (Term.pair f g).LC := ⟨hf, hg⟩
  have hxy_lc : (Term.pair x y).LC := ⟨hx, hy⟩
  have h1 : StepBeta (.app tpAppComb (.pair f g))
      (.abs (.letPair (.pair f g) (.letPair (.bvar 2)
        (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0)))))) := by
    have hhead := StepBeta.of_beta1 (CongClosure.head (Beta1Head.beta1 lc_tpAppComb hfg_lc))
    have hopen : (Term.abs (.letPair (.bvar 1) (.letPair (.bvar 2)
        (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0)))))).openTm (.pair f g) =
        .abs (.letPair (.pair f g) (.letPair (.bvar 2)
          (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0))))) := by
      simp
    rw [hopen] at hhead; exact hhead
  have hlc1 := (CongClosure.lc (fun _ _ ↦ BetaHead.lc) h1).2
  have h2 : StepBeta
      (.app (.abs (.letPair (.pair f g) (.letPair (.bvar 2)
        (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0)))))) (.pair x y))
      (.letPair (.pair f g) (.letPair (.pair x y)
        (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0))))) := by
    have hhead := StepBeta.of_beta1 (CongClosure.head (Beta1Head.beta1 hlc1 hxy_lc))
    have hopen : (Term.letPair (.pair f g) (.letPair (.bvar 2)
        (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0))))).openTm (.pair x y) =
        .letPair (.pair f g) (.letPair (.pair x y)
          (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0)))) := by
      simp [Term.openTm_of_lc hf, Term.openTm_of_lc hg]
    rw [hopen] at hhead; exact hhead
  have h3 : StepBeta
      (.letPair (.pair f g) (.letPair (.pair x y)
        (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0)))))
      (.letPair (.pair x y) (.pair (.app f (.bvar 1)) (.app g (.bvar 0)))) := by
    have hlcw : (Term.letPair (.pair x y)
        (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0)))).LCAt 2 :=
      ⟨⟨Term.lcAt_mono hx (Nat.zero_le 2), Term.lcAt_mono hy (Nat.zero_le 2)⟩,
        ⟨⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_bvar_of_lt (by omega)⟩,
         ⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_bvar_of_lt (by omega)⟩⟩⟩
    have hhead := StepBeta.of_beta2 (CongClosure.head (Beta2Head.beta2 hf hg hlcw))
    have hopen : (Term.letPair (.pair x y)
        (.pair (.app (.bvar 3) (.bvar 1)) (.app (.bvar 2) (.bvar 0)))).openPair f g =
        .letPair (.pair x y) (.pair (.app f (.bvar 1)) (.app g (.bvar 0))) := by
      simp [Term.openPair_of_lc hx, Term.openPair_of_lc hy, Term.openTmRec_of_lc hf]
    rw [hopen] at hhead; exact hhead
  have h4 : StepBeta
      (.letPair (.pair x y) (.pair (.app f (.bvar 1)) (.app g (.bvar 0))))
      (.pair (.app f x) (.app g y)) := by
    have hlcw : (Term.pair (.app f (.bvar 1)) (.app g (.bvar 0))).LCAt 2 :=
      ⟨⟨Term.lcAt_mono hf (Nat.zero_le 2), Term.lcAt_bvar_of_lt (by omega)⟩,
       ⟨Term.lcAt_mono hg (Nat.zero_le 2), Term.lcAt_bvar_of_lt (by omega)⟩⟩
    have hhead := StepBeta.of_beta2 (CongClosure.head (Beta2Head.beta2 hx hy hlcw))
    have hopen : (Term.pair (.app f (.bvar 1)) (.app g (.bvar 0))).openPair x y =
        .pair (.app f x) (.app g y) := by
      simp [Term.openPair_of_lc hf, Term.openPair_of_lc hg, Term.openTm_of_lc hx]
    rw [hopen] at hhead; exact hhead
  exact (Relation.ReflTransGen.single (CongClosure.appL h1 hxy_lc)).trans
    ((Relation.ReflTransGen.single h2).trans
      ((Relation.ReflTransGen.single h3).trans (Relation.ReflTransGen.single h4)))

/-- Generalized `copy_r` parameterized by a list of `r` constant indices. -/
@[expose] public def copy2CombFrom (r : ℕ) [NeZero r] (cs : List (Fin r)) : Term :=
  .abs (.letPair
    (.app (Term.appList (.bvar 0)
      (cs.map fun k ↦ .app tpAppComb (.pair (constComb r k) (constComb r k))))
      (.pair (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
        (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
    (.pair (.bvar 1) (.bvar 0)))

private theorem lc_copy2CombFrom (r : ℕ) [NeZero r] (cs : List (Fin r)) :
    (copy2CombFrom r cs).LC := by
  have happ : ∀ (t : Term) (ss : List Term), t.LCAt 1 → (∀ s ∈ ss, s.LCAt 1) →
      (Term.appList t ss).LCAt 1 := by
    intro t ss ht hss
    induction ss generalizing t with
    | nil => exact ht
    | cons s ss ih =>
      exact ih (.app t s) ⟨ht, hss s List.mem_cons_self⟩
        (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
  refine ⟨⟨happ (.bvar 0) _ Nat.zero_lt_one ?_,
    ⟨Term.lcAt_mono (lc_valComb r _) (Nat.zero_le 1),
     Term.lcAt_mono (lc_valComb r _) (Nat.zero_le 1)⟩⟩,
    ⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_bvar_of_lt (by omega)⟩⟩
  intro s hs
  simp only [List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact ⟨Term.lcAt_mono lc_tpAppComb (Nat.zero_le 1),
    ⟨Term.lcAt_mono (lc_constComb r k) (Nat.zero_le 1),
     Term.lcAt_mono (lc_constComb r k) (Nat.zero_le 1)⟩⟩

private theorem hasType_copy2CombFrom (r : ℕ) [NeZero r] (cs : List (Fin r))
    (hlen : cs.length = r) :
    HasType [] (copy2CombFrom r cs)
      (.arr (Ty.baseType r) (.prod (Ty.baseType r) (Ty.baseType r))) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  have hlcP : (Ty.prod (Ty.baseType r) (Ty.baseType r)).LC := ⟨hlcT, hlcT⟩
  refine HasTypeGen.abs ∅ hlcT fun v _ ↦ ?_
  have hopenV : (Term.letPair
      (.app (Term.appList (.bvar 0)
        (cs.map fun k ↦ .app tpAppComb (.pair (constComb r k) (constComb r k))))
        (.pair (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
          (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
      (.pair (.bvar 1) (.bvar 0))).openTm (.fvar v) =
      .letPair
        (.app (Term.appList (.fvar v)
          (cs.map fun k ↦ .app tpAppComb (.pair (constComb r k) (constComb r k))))
          (.pair (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
            (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
        (.pair (.bvar 1) (.bvar 0)) := by
    rw [Term.openTm_eq_openTmRec]
    simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_tpAppComb,
      Term.openTmRec_of_lc (lc_constComb r _), Term.openTmRec_of_lc (lc_valComb r _),
      Function.comp_def]
  rw [hopenV]
  have hv_inst : HasType [(v, Ty.baseType r)] (.fvar v)
      (Ty.iterArr
        (cs.map fun k ↦ Term.app tpAppComb (.pair (constComb r k) (constComb r k))).length
        (.arr (.prod (Ty.baseType r) (Ty.baseType r)) (.prod (Ty.baseType r) (Ty.baseType r)))
        (.arr (.prod (Ty.baseType r) (Ty.baseType r))
          (.prod (Ty.baseType r) (Ty.baseType r)))) := by
    have h1 := HasTypeGen.id (mono := false) (x := v) (A := Ty.baseType r) hlcT
    simpa [List.length_map, hlen, Ty.baseType_eq_all, Ty.openTy_baseType_body] using
      HasTypeGen.allInst h1 (B := .prod (Ty.baseType r) (Ty.baseType r)) hlcP (by simp)
  have happ : HasType [(v, Ty.baseType r)]
      (Term.appList (.fvar v)
        (cs.map fun k ↦ .app tpAppComb (.pair (constComb r k) (constComb r k))))
      (.arr (.prod (Ty.baseType r) (Ty.baseType r)) (.prod (Ty.baseType r) (Ty.baseType r))) := by
    refine hasTypeGen_appList_closed
      (A := .arr (.prod (Ty.baseType r) (Ty.baseType r)) (.prod (Ty.baseType r) (Ty.baseType r)))
      hv_inst ?_
    intro s hs
    simp only [List.mem_map] at hs
    rcases hs with ⟨k, _, rfl⟩
    have hpair : HasType [] (.pair (constComb r k) (constComb r k))
        (.prod (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) :=
      HasTypeGen.pair (hasMonoType_constComb r k).mono_to_poly
        (hasMonoType_constComb r k).mono_to_poly (by simp)
    exact HasTypeGen.app_closed_r (hasType_tpAppComb hlcT hlcT hlcT hlcT) hpair
  have hv0pair : HasType []
      (.pair (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
        (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
      (.prod (Ty.baseType r) (Ty.baseType r)) :=
    HasTypeGen.pair (hasType_valComb r _) (hasType_valComb r _) (by simp)
  have hscrut := HasTypeGen.app_closed_r happ hv0pair
  have hres : HasType ([(v, Ty.baseType r)] ++ [])
      (.letPair
        (.app (Term.appList (.fvar v)
          (cs.map fun k ↦ .app tpAppComb (.pair (constComb r k) (constComb r k))))
          (.pair (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
            (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
        (.pair (.bvar 1) (.bvar 0)))
      (.prod (Ty.baseType r) (Ty.baseType r)) := by
    refine HasTypeGen.letPair ∅ hscrut (fun x y _ _ hxy ↦ ?_) (by simp)
    have hopenXY : (Term.pair (.bvar 1) (.bvar 0)).openPair (.fvar x) (.fvar y) =
        .pair (.fvar x) (.fvar y) := by
      simp
    rw [hopenXY]
    refine HasTypeGen.pair (HasTypeGen.id hlcT) (HasTypeGen.id hlcT) ?_
    simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
      Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
    exact hxy.symm
  simpa using hres

private theorem composeChain_tpApp_const_beta (r : ℕ) :
    ∀ (cs : List (Fin r)) (c₀ p q : Fin r),
      Relation.ReflTransGen StepBeta
        (composeChain
          ((c₀ :: cs).map fun k ↦ .app tpAppComb (.pair (constComb r k) (constComb r k)))
          (.pair (valComb r p) (valComb r q)))
        (.pair (valComb r c₀) (valComb r c₀)) := by
  intro cs
  induction cs with
  | nil =>
    intro c₀ p q
    have h1 := tpAppComb_beta (lc_constComb r c₀) (lc_constComb r c₀) (lc_valComb r p)
      (lc_valComb r q)
    have h2 : Relation.ReflTransGen StepBeta
        (.pair (.app (constComb r c₀) (valComb r p)) (.app (constComb r c₀) (valComb r q)))
        (.pair (valComb r c₀) (valComb r c₀)) :=
      (ReflTransGen.cong_pairL (ReflTransGen.beta_of_beta1 (constComb_beta1 r c₀ p))
        (show (Term.app (constComb r c₀) (valComb r q)).LC from
          ⟨lc_constComb r c₀, lc_valComb r q⟩)).trans
        (ReflTransGen.cong_pairR (lc_valComb r c₀)
          (ReflTransGen.beta_of_beta1 (constComb_beta1 r c₀ q)))
    exact h1.trans h2
  | cons c₁ cs ih =>
    intro c₀ p q
    have hinner := ih c₁ p q
    have h1 : Relation.ReflTransGen StepBeta
        (.app (.app tpAppComb (.pair (constComb r c₀) (constComb r c₀)))
          (composeChain
            ((c₁ :: cs).map fun k ↦ .app tpAppComb (.pair (constComb r k) (constComb r k)))
            (.pair (valComb r p) (valComb r q))))
        (.app (.app tpAppComb (.pair (constComb r c₀) (constComb r c₀)))
          (.pair (valComb r c₁) (valComb r c₁))) :=
      ReflTransGen.cong_appR
        (show (Term.app tpAppComb (.pair (constComb r c₀) (constComb r c₀))).LC from
          ⟨lc_tpAppComb, ⟨lc_constComb r c₀, lc_constComb r c₀⟩⟩) hinner
    have h2 := tpAppComb_beta (lc_constComb r c₀) (lc_constComb r c₀) (lc_valComb r c₁)
      (lc_valComb r c₁)
    have h3 : Relation.ReflTransGen StepBeta
        (.pair (.app (constComb r c₀) (valComb r c₁)) (.app (constComb r c₀) (valComb r c₁)))
        (.pair (valComb r c₀) (valComb r c₀)) :=
      (ReflTransGen.cong_pairL (ReflTransGen.beta_of_beta1 (constComb_beta1 r c₀ c₁))
        (show (Term.app (constComb r c₀) (valComb r c₁)).LC from
          ⟨lc_constComb r c₀, lc_valComb r c₁⟩)).trans
        (ReflTransGen.cong_pairR (lc_valComb r c₀)
          (ReflTransGen.beta_of_beta1 (constComb_beta1 r c₀ c₁)))
    exact h1.trans (h2.trans h3)

/-- Literal ascending `copy_r` from `main.tex:346-350` (Discrepancy #4): passes
`tp_app (const_0, const_0) ... tp_app (const_{r-1}, const_{r-1})` in ascending order. -/
@[expose] public def copy2CombLiteral (r : ℕ) [NeZero r] : Term :=
  copy2CombFrom r (List.finRange r)

/-- Repaired `copy_r` (`main.tex:346-353`): passes
`tp_app (const_{r-1}, const_{r-1}) ... tp_app (const_0, const_0)` in descending order. -/
@[expose] public def copy2Comb (r : ℕ) [NeZero r] : Term :=
  copy2CombFrom r (List.finRange r).reverse

/-- Discrepancy #4 (`main.tex:348`): the literal ascending `copy2CombLiteral 2` is well-typed
with `T_2 -> T_2 * T_2`, but on `v_0` it reduces via `StepBeta` to `(v_1, v_1) ≠ (v_0, v_0)`. -/
public theorem copy2CombLiteral_counterexample :
    HasType [] (copy2CombLiteral 2) (.arr (Ty.baseType 2) (.prod (Ty.baseType 2) (Ty.baseType 2))) ∧
    Relation.ReflTransGen StepBeta
      (.app (copy2CombLiteral 2) (valComb 2 ⟨0, by decide⟩))
      (.pair (valComb 2 ⟨1, by decide⟩) (valComb 2 ⟨1, by decide⟩)) ∧
    Term.pair (valComb 2 ⟨1, by decide⟩) (valComb 2 ⟨1, by decide⟩) ≠
      .pair (valComb 2 ⟨0, by decide⟩) (valComb 2 ⟨0, by decide⟩) := by
  refine ⟨hasType_copy2CombFrom 2 (List.finRange 2) (by simp), ?_, ?_⟩
  · have hstep1 : StepBeta (.app (copy2CombLiteral 2) (valComb 2 ⟨0, by decide⟩))
        (.letPair
          (.app (Term.appList (valComb 2 ⟨0, by decide⟩)
            ((List.finRange 2).map fun k ↦ .app tpAppComb (.pair (constComb 2 k) (constComb 2 k))))
            (.pair (valComb 2 ⟨0, by decide⟩) (valComb 2 ⟨0, by decide⟩)))
          (.pair (.bvar 1) (.bvar 0))) := by
      have hhead := StepBeta.of_beta1 (CongClosure.head
        (Beta1Head.beta1 (lc_copy2CombFrom 2 (List.finRange 2)) (lc_valComb 2 ⟨0, by decide⟩)))
      have hopen : (Term.letPair
          (.app (Term.appList (.bvar 0)
            ((List.finRange 2).map fun k ↦ .app tpAppComb (.pair (constComb 2 k) (constComb 2 k))))
            (.pair (valComb 2 ⟨0, by decide⟩) (valComb 2 ⟨0, by decide⟩)))
          (.pair (.bvar 1) (.bvar 0))).openTm (valComb 2 ⟨0, by decide⟩) =
          .letPair
            (.app (Term.appList (valComb 2 ⟨0, by decide⟩)
              ((List.finRange 2).map fun k ↦
                .app tpAppComb (.pair (constComb 2 k) (constComb 2 k))))
              (.pair (valComb 2 ⟨0, by decide⟩) (valComb 2 ⟨0, by decide⟩)))
            (.pair (.bvar 1) (.bvar 0)) := by
        rw [Term.openTm_eq_openTmRec]
        simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_tpAppComb,
          Term.openTmRec_of_lc (lc_constComb 2 _), Term.openTmRec_of_lc (lc_valComb 2 _),
          Function.comp_def]
      rw [hopen] at hhead; exact hhead
    let gs : Fin 2 → Term := fun k ↦
      .app tpAppComb (.pair (constComb 2 ⟨1 - k.val, by omega⟩) (constComb 2 ⟨1 - k.val, by omega⟩))
    have hdesc : descArgs gs =
        (List.finRange 2).map fun k ↦ .app tpAppComb (.pair (constComb 2 k) (constComb 2 k)) := by
      simp [descArgs_eq_reverse_map, List.finRange_succ, gs]
    have hval := ReflTransGen.beta_of_beta1
      (valComb_apply_steps 2 ⟨0, by decide⟩ gs
        (fun k ↦ ⟨lc_tpAppComb, ⟨lc_constComb 2 _, lc_constComb 2 _⟩⟩)
        (.pair (valComb 2 ⟨0, by decide⟩) (valComb 2 ⟨0, by decide⟩))
        ⟨lc_valComb 2 _, lc_valComb 2 _⟩).reflTransGen
    rw [hdesc] at hval
    have hchain_eq : ((List.finRange 2).map fun k ↦ gs (finAddMod ⟨0, by decide⟩ k)) =
        ([⟨1, by decide⟩, ⟨0, by decide⟩] : List (Fin 2)).map
          fun k ↦ .app tpAppComb (.pair (constComb 2 k) (constComb 2 k)) := by
      simp [List.finRange_succ, finAddMod_val, gs]
    rw [hchain_eq] at hval
    have hscrut := hval.trans
      (composeChain_tpApp_const_beta 2 [⟨0, by decide⟩] ⟨1, by decide⟩
        ⟨0, by decide⟩ ⟨0, by decide⟩)
    have hlet_lc : (Term.pair (.bvar 1) (.bvar 0)).LCAt 2 :=
      ⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_bvar_of_lt (by omega)⟩
    have hbeta2 : StepBeta
        (.letPair (.pair (valComb 2 ⟨1, by decide⟩) (valComb 2 ⟨1, by decide⟩))
          (.pair (.bvar 1) (.bvar 0)))
        (.pair (valComb 2 ⟨1, by decide⟩) (valComb 2 ⟨1, by decide⟩)) := by
      have hhead := StepBeta.of_beta2 (CongClosure.head
        (Beta2Head.beta2 (lc_valComb 2 ⟨1, by decide⟩) (lc_valComb 2 ⟨1, by decide⟩) hlet_lc))
      have hopen : (Term.pair (.bvar 1) (.bvar 0)).openPair
          (valComb 2 ⟨1, by decide⟩) (valComb 2 ⟨1, by decide⟩) =
          .pair (valComb 2 ⟨1, by decide⟩) (valComb 2 ⟨1, by decide⟩) := by
        simp [Term.openTm_of_lc (lc_valComb 2 _)]
      rw [hopen] at hhead; exact hhead
    exact (Relation.ReflTransGen.single hstep1).trans
      ((ReflTransGen.cong_letPairL hscrut hlet_lc).trans (Relation.ReflTransGen.single hbeta2))
  · intro heq
    have h1 := (Term.pair.inj heq).1
    simp [valComb_eq_permComb, permComb_eq_absN, permBody_eq_composeChain, List.finRange_succ,
      cyclicPerm_apply, finAddMod_val] at h1

/-- Repaired `copy2Comb r` is locally closed. -/
public theorem lc_copy2Comb (r : ℕ) [NeZero r] : (copy2Comb r).LC :=
  lc_copy2CombFrom r (List.finRange r).reverse

/-- Repaired `copy2Comb r` has type `T_r -> T_r * T_r` (`main.tex:353`). -/
public theorem hasType_copy2Comb (r : ℕ) [NeZero r] :
    HasType [] (copy2Comb r) (.arr (Ty.baseType r) (.prod (Ty.baseType r) (Ty.baseType r))) :=
  hasType_copy2CombFrom r (List.finRange r).reverse (by simp)

/-- Repaired `copy2Comb r` faithfully duplicates every `valComb r i` via `StepBeta` (`β₁, β₂`)
(`main.tex:342-353`). -/
public theorem copy2Comb_beta (r : ℕ) [NeZero r] (i : Fin r) :
    Relation.ReflTransGen StepBeta (.app (copy2Comb r) (valComb r i))
      (.pair (valComb r i) (valComb r i)) := by
  have hstep1 : StepBeta (.app (copy2Comb r) (valComb r i))
      (.letPair
        (.app (Term.appList (valComb r i)
          ((List.finRange r).reverse.map fun k ↦
            .app tpAppComb (.pair (constComb r k) (constComb r k))))
          (.pair (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
            (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
        (.pair (.bvar 1) (.bvar 0))) := by
    have hhead := StepBeta.of_beta1
      (CongClosure.head (Beta1Head.beta1 (lc_copy2Comb r) (lc_valComb r i)))
    have hopen : (Term.letPair
        (.app (Term.appList (.bvar 0)
          ((List.finRange r).reverse.map fun k ↦
            .app tpAppComb (.pair (constComb r k) (constComb r k))))
          (.pair (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
            (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
        (.pair (.bvar 1) (.bvar 0))).openTm (valComb r i) =
        .letPair
          (.app (Term.appList (valComb r i)
            ((List.finRange r).reverse.map fun k ↦
              .app tpAppComb (.pair (constComb r k) (constComb r k))))
            (.pair (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
              (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
          (.pair (.bvar 1) (.bvar 0)) := by
      rw [Term.openTm_eq_openTmRec]
      simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_tpAppComb,
        Term.openTmRec_of_lc (lc_constComb r _), Term.openTmRec_of_lc (lc_valComb r _),
        Function.comp_def]
    rw [hopen] at hhead; exact hhead
  let gs : Fin r → Term := fun k ↦ .app tpAppComb (.pair (constComb r k) (constComb r k))
  have hval := ReflTransGen.beta_of_beta1
    (valComb_apply_steps r i gs
      (fun k ↦ ⟨lc_tpAppComb, ⟨lc_constComb r k, lc_constComb r k⟩⟩)
      (.pair (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
        (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
      ⟨lc_valComb r _, lc_valComb r _⟩).reflTransGen
  have hfin_ne : ∀ (m : ℕ) (i' : Fin (m + 1)),
      (List.finRange (m + 1)).map (finAddMod i') =
      i' :: ((List.finRange (m + 1)).tail.map (finAddMod i')) := by
    intro m i'
    simp only [List.finRange_succ, List.map_cons, List.tail_cons]
    congr 1; ext; simp [finAddMod_val, Nat.mod_eq_of_lt i'.isLt]
  have hfin_ne' : (List.finRange r).map (finAddMod i) =
      i :: ((List.finRange r).tail.map (finAddMod i)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
    exact hfin_ne m i
  have hscrut : Relation.ReflTransGen StepBeta
      (.app (Term.appList (valComb r i) (descArgs gs))
        (.pair (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
          (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
      (.pair (valComb r i) (valComb r i)) := by
    refine hval.trans ?_
    have hmap : (List.finRange r).map (fun k ↦ gs (finAddMod i k)) =
        ((List.finRange r).map (finAddMod i)).map gs := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hfin_ne']
    exact composeChain_tpApp_const_beta r _ i _ _
  have hlet_lc : (Term.pair (.bvar 1) (.bvar 0)).LCAt 2 :=
    ⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_bvar_of_lt (by omega)⟩
  have hbeta2 : StepBeta
      (.letPair (.pair (valComb r i) (valComb r i)) (.pair (.bvar 1) (.bvar 0)))
      (.pair (valComb r i) (valComb r i)) := by
    have hhead := StepBeta.of_beta2
      (CongClosure.head (Beta2Head.beta2 (lc_valComb r i) (lc_valComb r i) hlet_lc))
    have hopen : (Term.pair (.bvar 1) (.bvar 0)).openPair (valComb r i) (valComb r i) =
        .pair (valComb r i) (valComb r i) := by
      simp [Term.openTm_of_lc (lc_valComb r i)]
    rw [hopen] at hhead; exact hhead
  exact (Relation.ReflTransGen.single hstep1).trans
    ((ReflTransGen.cong_letPairL hscrut hlet_lc).trans (Relation.ReflTransGen.single hbeta2))

/-- Generalized `n`-fold base-type duplication `copy_{r,n}` of type `T_r -> dupType n T_r`
(`main.tex:354-357`). -/
@[expose] public def copyNComb (r : ℕ) [NeZero r] : ℕ → Term
  | 0 => idComb
  | 1 => idComb
  | 2 => copy2Comb r
  | n + 3 =>
    .abs (.letPair (.app (copy2Comb r) (.bvar 0))
      (.pair (.bvar 1) (.app (copyNComb r (n + 2)) (.bvar 0))))

/-- `copyNComb r n` is locally closed. -/
public theorem lc_copyNComb (r : ℕ) [NeZero r] : ∀ n : ℕ, (copyNComb r n).LC
  | 0 => lc_idComb
  | 1 => lc_idComb
  | 2 => lc_copy2Comb r
  | n + 3 =>
    ⟨⟨Term.lcAt_mono (lc_copy2Comb r) (Nat.zero_le 1), Nat.zero_lt_one⟩,
      ⟨Term.lcAt_bvar_of_lt (by omega),
       ⟨Term.lcAt_mono (lc_copyNComb r (n + 2)) (Nat.zero_le 3), Term.lcAt_bvar_of_lt (by omega)⟩⟩⟩

/-- `copyNComb r n` has type `T_r -> dupType n T_r` (`main.tex:356`). -/
public theorem hasType_copyNComb (r : ℕ) [NeZero r] :
    ∀ n : ℕ, HasType [] (copyNComb r n) (.arr (Ty.baseType r) (Ty.dupType n (Ty.baseType r)))
  | 0 => hasType_idComb_inst (Ty.lc_baseType r)
  | 1 => hasType_idComb_inst (Ty.lc_baseType r)
  | 2 => hasType_copy2Comb r
  | n + 3 => by
    have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
    have hih := hasType_copyNComb r (n + 2)
    refine HasTypeGen.abs ∅ hlcT fun v _ ↦ ?_
    have hopenV : (Term.letPair (.app (copy2Comb r) (.bvar 0))
        (.pair (.bvar 1) (.app (copyNComb r (n + 2)) (.bvar 0)))).openTm (.fvar v) =
        .letPair (.app (copy2Comb r) (.fvar v))
          (.pair (.bvar 1) (.app (copyNComb r (n + 2)) (.bvar 0))) := by
      simp [Term.openTm_of_lc (lc_copy2Comb r), Term.openTmRec_of_lc (lc_copyNComb r (n + 2))]
    rw [hopenV]
    have hscrut : HasType [(v, Ty.baseType r)] (.app (copy2Comb r) (.fvar v))
        (.prod (Ty.baseType r) (Ty.baseType r)) :=
      HasTypeGen.app_closed_l (hasType_copy2Comb r) (HasTypeGen.id hlcT)
    have hres : HasType ([(v, Ty.baseType r)] ++ [])
        (.letPair (.app (copy2Comb r) (.fvar v))
          (.pair (.bvar 1) (.app (copyNComb r (n + 2)) (.bvar 0))))
        (.prod (Ty.baseType r) (Ty.dupType (n + 2) (Ty.baseType r))) := by
      refine HasTypeGen.letPair ∅ hscrut (fun x y _ _ hxy ↦ ?_) (by simp)
      have hopenXY : (Term.pair (.bvar 1) (.app (copyNComb r (n + 2)) (.bvar 0))).openPair
          (.fvar x) (.fvar y) = .pair (.fvar x) (.app (copyNComb r (n + 2)) (.fvar y)) := by
        simp [Term.openPair_of_lc (lc_copyNComb r (n + 2))]
      rw [hopenXY]
      have hy_app : HasType [(y, Ty.baseType r)] (.app (copyNComb r (n + 2)) (.fvar y))
          (Ty.dupType (n + 2) (Ty.baseType r)) :=
        HasTypeGen.app_closed_l hih (HasTypeGen.id hlcT)
      refine HasTypeGen.pair (HasTypeGen.id hlcT) hy_app ?_
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
      exact hxy.symm
    simpa using hres

/-- `copyNComb r n` applied to `v_i` reduces via `StepBeta` to `Term.dupTerm n (valComb r i)`
(`main.tex:354-357`). -/
public theorem copyNComb_beta (r : ℕ) [NeZero r] (i : Fin r) :
    ∀ n : ℕ, Relation.ReflTransGen StepBeta (.app (copyNComb r n) (valComb r i))
      (Term.dupTerm n (valComb r i))
  | 0 => Relation.ReflTransGen.single (StepBeta.of_beta1 (idComb_beta1_step (lc_valComb r i)))
  | 1 => Relation.ReflTransGen.single (StepBeta.of_beta1 (idComb_beta1_step (lc_valComb r i)))
  | 2 => copy2Comb_beta r i
  | n + 3 => by
    have hstep1 : StepBeta (.app (copyNComb r (n + 3)) (valComb r i))
        (.letPair (.app (copy2Comb r) (valComb r i))
          (.pair (.bvar 1) (.app (copyNComb r (n + 2)) (.bvar 0)))) := by
      have hhead := StepBeta.of_beta1 (CongClosure.head
        (Beta1Head.beta1 (lc_copyNComb r (n + 3)) (lc_valComb r i)))
      have hopen : (Term.letPair (.app (copy2Comb r) (.bvar 0))
          (.pair (.bvar 1) (.app (copyNComb r (n + 2)) (.bvar 0)))).openTm (valComb r i) =
          .letPair (.app (copy2Comb r) (valComb r i))
            (.pair (.bvar 1) (.app (copyNComb r (n + 2)) (.bvar 0))) := by
        simp [Term.openTm_of_lc (lc_copy2Comb r), Term.openTmRec_of_lc (lc_copyNComb r (n + 2))]
      rw [hopen] at hhead; exact hhead
    have hlcw : (Term.pair (.bvar 1) (.app (copyNComb r (n + 2)) (.bvar 0))).LCAt 2 :=
      ⟨Term.lcAt_bvar_of_lt (by omega),
       ⟨Term.lcAt_mono (lc_copyNComb r (n + 2)) (Nat.zero_le 2), Term.lcAt_bvar_of_lt (by omega)⟩⟩
    have h2 := ReflTransGen.cong_letPairL (copy2Comb_beta r i) hlcw
    have h3 : StepBeta
        (.letPair (.pair (valComb r i) (valComb r i))
          (.pair (.bvar 1) (.app (copyNComb r (n + 2)) (.bvar 0))))
        (.pair (valComb r i) (.app (copyNComb r (n + 2)) (valComb r i))) := by
      have hhead := StepBeta.of_beta2 (CongClosure.head
        (Beta2Head.beta2 (lc_valComb r i) (lc_valComb r i) hlcw))
      have hopen : (Term.pair (.bvar 1) (.app (copyNComb r (n + 2)) (.bvar 0))).openPair
          (valComb r i) (valComb r i) =
          .pair (valComb r i) (.app (copyNComb r (n + 2)) (valComb r i)) := by
        simp [Term.openPair_of_lc (lc_copyNComb r (n + 2)), Term.openTm_of_lc (lc_valComb r i)]
      rw [hopen] at hhead; exact hhead
    have h4 := ReflTransGen.cong_pairR (lc_valComb r i) (copyNComb_beta r i (n + 2))
    exact (Relation.ReflTransGen.single hstep1).trans
      (h2.trans ((Relation.ReflTransGen.single h3).trans h4))

end Papers.arxiv_2603_25337

