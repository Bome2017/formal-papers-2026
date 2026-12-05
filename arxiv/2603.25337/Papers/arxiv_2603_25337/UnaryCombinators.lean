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

public import Papers.arxiv_2603_25337.StepCounting
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.FinRange

/-!
# Unary Functions, Literals, and Cyclic Combinators (Section 3.1)

This module formalizes arbitrary unary functions `g` (`main.tex:237-247`), literals `C_i^p`
(`main.tex:249-259`), and the cyclic shift combinator `cyc_i` (`main.tex:261-267`), including
counterexamples to both errors in the literal source formula of `cyc_i` (Discrepancy #2) and
the monomorphically typed repaired version for `arXiv:2603.25337`.
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Unary functions `g` and literals `C_i^p` (`main.tex:237-259`) -/

/-- General unary combinator `fun g h = h const_{g(r-1)} ... const_{g(0)} v_0`
for any `r ≥ 1` (`main.tex:238-247`). -/
@[expose] public def unaryComb (r : ℕ) [NeZero r] (g : Fin r → Fin r) : Term :=
  .abs (.app (Term.appList (.bvar 0) (descArgs fun k ↦ constComb r (g k)))
    (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))

/-- `unaryComb r g` is pure lambda (pair-free). -/
public theorem isPureLambda_unaryComb (r : ℕ) [NeZero r] (g : Fin r → Fin r) :
    (unaryComb r g).IsPureLambda := by
  refine ⟨Term.isPureLambda_appList trivial ?_, isPureLambda_valComb r _⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact isPureLambda_constComb r (g k)

/-- `unaryComb r g` is locally closed. -/
public theorem lc_unaryComb (r : ℕ) [NeZero r] (g : Fin r → Fin r) :
    (unaryComb r g).LC := by
  have happ : ∀ (t : Term) (ss : List Term), t.LCAt 1 → (∀ s ∈ ss, s.LCAt 1) →
      (Term.appList t ss).LCAt 1 := by
    intro t ss ht hss
    induction ss generalizing t with
    | nil => exact ht
    | cons s ss ih =>
      exact ih (.app t s) ⟨ht, hss s List.mem_cons_self⟩
        (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
  refine ⟨happ (.bvar 0) _ Nat.zero_lt_one ?_, Term.lcAt_mono (lc_valComb r _) (Nat.zero_le 1)⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact Term.lcAt_mono (lc_constComb r (g k)) (Nat.zero_le 1)

/-- `unaryComb r g` has type `T_r -> T_r` (`main.tex:244`). -/
public theorem hasType_unaryComb (r : ℕ) [NeZero r] (g : Fin r → Fin r) :
    HasType [] (unaryComb r g) (.arr (Ty.baseType r) (Ty.baseType r)) := by
  refine HasTypeGen.abs ∅ (Ty.lc_baseType r) fun h _ ↦ ?_
  have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun k ↦ constComb r (g k)))
      (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).openTm (.fvar h) =
      .app (Term.appList (.fvar h) (descArgs fun k ↦ constComb r (g k)))
        (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩) := by
    simp [Term.openTm_appList, Term.openTm_of_lc (lc_valComb r _),
      map_openTm_descArgs_of_lc (fun k ↦ lc_constComb r (g k))]
  rw [hopen]
  have hh : HasType [(h, Ty.baseType r)] (.fvar h)
      (Ty.iterArr r (.arr (Ty.baseType r) (Ty.baseType r))
        (.arr (Ty.baseType r) (Ty.baseType r))) := by
    have h1 := HasTypeGen.id (mono := false) (x := h) (A := Ty.baseType r) (Ty.lc_baseType r)
    simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
      HasTypeGen.allInst h1 (Ty.lc_baseType r) (by simp)
  have happ : HasType [(h, Ty.baseType r)]
      (Term.appList (.fvar h) (descArgs fun k ↦ constComb r (g k)))
      (.arr (Ty.baseType r) (Ty.baseType r)) := by
    refine hasTypeGen_appList_closed (A := .arr (Ty.baseType r) (Ty.baseType r))
      (args := descArgs fun k ↦ constComb r (g k)) ?_ ?_
    · simpa using hh
    · intro s hs
      simp only [descArgs_eq_reverse_map, List.mem_map] at hs
      rcases hs with ⟨k, _, rfl⟩
      exact (hasMonoType_constComb r (g k)).mono_to_poly
  exact HasTypeGen.app_closed_r happ (hasType_valComb r _)

/-- Evaluating a chain of `constComb`s on any `v_q` produces the outermost constant `v_{c_0}`. -/
public theorem composeChain_constComb_beta1 (r : ℕ) :
    ∀ (cs : List (Fin r)) (c₀ q : Fin r),
      Relation.ReflTransGen StepBeta1
        (composeChain ((c₀ :: cs).map (constComb r)) (valComb r q)) (valComb r c₀) := by
  intro cs
  induction cs with
  | nil =>
    intro c₀ q
    exact constComb_beta1 r c₀ q
  | cons c₁ cs ih =>
    intro c₀ q
    have hinner := ih c₁ q
    exact (ReflTransGen.cong_appR (lc_constComb r c₀) hinner).trans (constComb_beta1 r c₀ c₁)

/-- `unaryComb r g` faithfully represents `g : Fin r → Fin r` via `StepBeta1` only
(`main.tex:238-243`). -/
public theorem unaryComb_beta1 (r : ℕ) [NeZero r] (g : Fin r → Fin r) (x : Fin r) :
    Relation.ReflTransGen StepBeta1 (.app (unaryComb r g) (valComb r x)) (valComb r (g x)) := by
  have h1 : StepBeta1 (.app (unaryComb r g) (valComb r x))
      (.app (Term.appList (valComb r x) (descArgs fun k ↦ constComb r (g k)))
        (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_unaryComb r g) (lc_valComb r x))
    have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun k ↦ constComb r (g k)))
        (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).openTm (valComb r x) =
        .app (Term.appList (valComb r x) (descArgs fun k ↦ constComb r (g k)))
          (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩) := by
      simp [Term.openTm_appList, Term.openTm_of_lc (lc_valComb r _),
        map_openTm_descArgs_of_lc (fun k ↦ lc_constComb r (g k))]
    rw [hopen] at hhead
    exact hhead
  have h2 := (valComb_apply_steps r x (fun k ↦ constComb r (g k))
    (fun k ↦ lc_constComb r (g k)) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
    (lc_valComb r _)).reflTransGen
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hfin_ne : ∀ (m : ℕ) (g' : Fin (m + 1) → Fin (m + 1)) (x' : Fin (m + 1)),
      (List.finRange (m + 1)).map (fun k ↦ g' (finAddMod x' k)) =
      g' x' :: ((List.finRange (m + 1)).tail.map (fun k ↦ g' (finAddMod x' k))) := by
    intro m g' x'
    simp only [List.finRange_succ, List.map_cons, List.tail_cons]
    congr 2
    ext
    simp [finAddMod_val, Nat.mod_eq_of_lt x'.isLt]
  have hfin_ne' : (List.finRange r).map (fun k ↦ g (finAddMod x k)) =
      g x :: ((List.finRange r).tail.map (fun k ↦ g (finAddMod x k))) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
    exact hfin_ne m g x
  have h3 : Relation.ReflTransGen StepBeta1
      (composeChain ((List.finRange r).map fun k ↦ constComb r (g (finAddMod x k)))
        (valComb r ⟨0, hrpos⟩))
      (valComb r (g x)) := by
    have hmap : (List.finRange r).map (fun k ↦ constComb r (g (finAddMod x k))) =
        ((List.finRange r).map (fun k ↦ g (finAddMod x k))).map (constComb r) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hfin_ne']
    exact composeChain_constComb_beta1 r _ (g x) ⟨0, hrpos⟩
  exact (Relation.ReflTransGen.single h1).trans (h2.trans h3)

/-- Literal function `C_i^p(x) = if x = i then p else 0` (`main.tex:251-256`). -/
@[expose] public def literalFn (r : ℕ) [NeZero r] (i p : Fin r) (x : Fin r) : Fin r :=
  if x = i then p else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩

/-- `literalFn r i p i = p`. -/
@[simp] public theorem literalFn_self (r : ℕ) [NeZero r] (i p : Fin r) :
    literalFn r i p i = p := by
  simp [literalFn]

/-- `literalFn r i p x = 0` when `x ≠ i`. -/
public theorem literalFn_ne (r : ℕ) [NeZero r] {i x : Fin r} (p : Fin r) (h : x ≠ i) :
    literalFn r i p x = ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ := by
  simp [literalFn, h]

/-- Literal combinator `C_i^p` of type `T_r -> T_r` (`main.tex:259`). -/
@[expose] public def literalComb (r : ℕ) [NeZero r] (i p : Fin r) : Term :=
  unaryComb r (literalFn r i p)

/-- `literalComb r i p` has type `T_r -> T_r`. -/
public theorem hasType_literalComb (r : ℕ) [NeZero r] (i p : Fin r) :
    HasType [] (literalComb r i p) (.arr (Ty.baseType r) (Ty.baseType r)) :=
  hasType_unaryComb r (literalFn r i p)

/-- `literalComb r i p` faithfully represents `C_i^p` via `StepBeta1`. -/
public theorem literalComb_beta1 (r : ℕ) [NeZero r] (i p x : Fin r) :
    Relation.ReflTransGen StepBeta1 (.app (literalComb r i p) (valComb r x))
      (valComb r (literalFn r i p x)) :=
  unaryComb_beta1 r (literalFn r i p) x

/-! ### Cyclic combinator `cyc_i` and Discrepancy #2 (`main.tex:261-267`) -/

/-- Repaired cyclic shift combinator `cyc_i` (`main.tex:263-267`):
`fun cyc_i h f_{r-1} ... f_0 x = h f_{(i+r-1) mod r} f_{(i+r-2) mod r} ... f_i x`,
fixing both the final `v_0 -> x` typo and the ascending-vs-descending argument order. -/
@[expose] public def cycComb (r : ℕ) (i : Fin r) : Term :=
  Term.absN (r + 2)
    (.app (Term.appList (.bvar (r + 1))
      (descArgs fun m : Fin r ↦ .bvar ((finAddMod m i).val + 1))) (.bvar 0))

/-- Literal `cyc_i` from `main.tex:263-266` ending in `v_0` instead of `x` (Discrepancy #2a). -/
@[expose] public def cycCombLiteralV0 (r : ℕ) [NeZero r] (i : Fin r) : Term :=
  Term.absN (r + 2)
    (.app (Term.appList (.bvar (r + 1))
      ((List.finRange r).map fun k : Fin r ↦ .bvar ((finAddMod i k).val + 1)))
      (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))

/-- Partially fixed `cyc_i` replacing `v_0` by `x` but retaining the literal ascending order
`f_i f_{i+1} ... f_{i+r-1}` from `main.tex:265` (Discrepancy #2b). -/
@[expose] public def cycCombLiteralAsc (r : ℕ) (i : Fin r) : Term :=
  Term.absN (r + 2)
    (.app (Term.appList (.bvar (r + 1))
      ((List.finRange r).map fun k : Fin r ↦ .bvar ((finAddMod i k).val + 1)))
      (.bvar 0))

/-- Discrepancy #2a (`main.tex:265`): `cycCombLiteralV0` cannot be given ANY type in the
linear type system because its bound variable `x` (`bvar 0`) never occurs in its body. -/
public theorem cycCombLiteralV0_not_typable (r : ℕ) [NeZero r] (i : Fin r) (A : Ty) :
    ¬ HasType [] (cycCombLiteralV0 r i) A := by
  -- Use `fv_eq_dom` directly after inverting `r + 2` abstractions (modulo `∀-Intro`/`∀-Inst`).
  have hinv_abs : ∀ {Γ : Ctx} {t : Term} {B : Ty},
      HasType Γ (.abs t) B → ∃ (L : Finset ℕ) (C D : Ty),
        ∀ x, x ∉ L → HasType ((x, C) :: Γ) (t.openTm (.fvar x)) D := by
    intro Γ t B hder
    generalize heq : Term.abs t = u at hder
    induction hder with
    | id _ => cases heq
    | ex _ ih =>
      rcases ih heq with ⟨L, C, D, hbody⟩
      exact ⟨L, C, D, fun x hx ↦ (hbody x hx).perm ((List.Perm.swap _ _ _).append_left _ |>.cons _)⟩
    | abs L _ hbody _ =>
      cases heq
      exact ⟨L, _, _, hbody⟩
    | app _ _ _ _ _ => cases heq
    | pair _ _ _ _ _ => cases heq
    | letPair _ _ _ _ _ _ => cases heq
    | allInst _ _ _ ih => exact ih heq
    | @allIntro L Γ' _ _ _ ih =>
      let a := freshNat (L ∪ ctxFtv Γ')
      have ha : a ∉ L ∪ ctxFtv Γ' := freshNat_not_mem _
      exact ih a (fun hm ↦ ha (Finset.mem_union_left _ hm))
        (fun hm ↦ ha (Finset.mem_union_right _ hm)) heq
  have hinv_absN : ∀ (n : ℕ) (Γ : Ctx) (body : Term) (B : Ty),
      HasType Γ (Term.absN n body) B →
      ∃ (xs : List ℕ) (As : List Ty) (D : Ty),
        xs.length = n ∧ As.length = n ∧ xs.Nodup ∧ (∀ x ∈ xs, x ∉ ctxDom Γ ∪ body.fv) ∧
        HasType ((xs.zip As).reverse ++ Γ) (openListDesc (xs.map Term.fvar) body) D := by
    intro n
    induction n with
    | zero =>
      intro Γ body B h
      exact ⟨[], [], B, rfl, rfl, List.nodup_nil, by simp,
        by simpa using h⟩
    | succ n ih =>
      intro Γ body B h
      rcases hinv_abs h with ⟨L, C, D', hbody⟩
      let x := freshNat (L ∪ ctxDom Γ ∪ body.fv)
      have hx : x ∉ L ∪ ctxDom Γ ∪ body.fv := freshNat_not_mem _
      have hxL : x ∉ L := fun hm ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      have hxG : x ∉ ctxDom Γ :=
        fun hm ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      have hxb : x ∉ body.fv := fun hm ↦ hx (Finset.mem_union_right _ hm)
      have h1 := hbody x hxL
      rw [openTm_absN] at h1
      rcases ih ((x, C) :: Γ) (body.openTmRec n (.fvar x)) D' h1 with
        ⟨xs, As, D, hxs_len, hAs_len, hnd, hfresh, hder⟩
      have hx_not_xs : x ∉ xs := fun hm ↦ hfresh x hm (Finset.mem_union_left _ (by simp))
      refine ⟨x :: xs, C :: As, D, by simp [hxs_len], by simp [hAs_len],
        List.nodup_cons.mpr ⟨hx_not_xs, hnd⟩, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact fun hm ↦ (Finset.mem_union.mp hm).elim hxG hxb
        · intro hm
          rcases Finset.mem_union.mp hm with hG | hb
          · exact hfresh y hy' (Finset.mem_union_left _ (by simp [hG]))
          · exact hfresh y hy'
              (Finset.mem_union_right _ (Term.fv_subset_openTmRec body (.fvar x) n hb))
      · simpa [List.zip_cons_cons, List.reverse_cons, List.append_assoc, hxs_len]
          using hder
  intro htyp
  rcases hinv_absN (r + 2) [] _ A htyp with ⟨xs, As, D, hxs_len, hAs_len, hnd, _, hder⟩
  have hfv := hder.fv_eq_dom
  have hne : xs ≠ [] := by intro h; simp [h] at hxs_len
  let xLast := xs.getLast hne
  have hxLast_in_dom : xLast ∈ ctxDom ((xs.zip As).reverse ++ []) := by
    rw [List.append_nil, ctxDom_perm (List.reverse_perm _), mem_ctxDom_iff]
    have hidx : xs.length - 1 < (xs.zip As).length := by simp [hxs_len, hAs_len]
    refine ⟨As[xs.length - 1]'(by omega), ?_⟩
    have hmem := List.getElem_mem hidx
    simpa [xLast, List.getLast_eq_getElem] using hmem
  rw [← hfv] at hxLast_in_dom
  -- Compute `fv` of the opened body: `xLast` does not occur because `bvar 0` does not occur!
  have hnot_in_open : xLast ∉ (openListDesc (xs.map Term.fvar)
      (.app (Term.appList (.bvar (r + 1))
        ((List.finRange r).map fun k : Fin r ↦ .bvar ((finAddMod i k).val + 1)))
        (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))).fv := by
    simp only [openListDesc_app, openListDesc_appList, openListDesc_of_lc _ (lc_valComb r _),
      Term.fv_app, fv_valComb, Finset.union_empty, List.map_map]
    have hss_lc : ∀ s ∈ xs.map Term.fvar, s.LC := by
      intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
    have hfv_appList : ∀ (t : Term) (ss : List Term),
        (Term.appList t ss).fv = t.fv ∪ ss.foldr (fun s acc ↦ s.fv ∪ acc) ∅ := by
      intro t ss
      induction ss generalizing t with
      | nil => simp
      | cons s ss ih =>
        simp [List.foldr_cons, ih, Finset.union_assoc]
    rw [hfv_appList]
    simp only [Finset.mem_union, not_or]
    have hget_ne : ∀ (m : ℕ) (hm : m < xs.length - 1), xs[m]'(by omega) ≠ xLast := by
      intro m hm heq
      have hlast : xLast = xs[xs.length - 1]'(by omega) := List.getLast_eq_getElem hne
      rw [hlast] at heq
      have hidx_eq := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨m, by omega⟩) (a₂ := ⟨xs.length - 1, by omega⟩) heq)
      dsimp only at hidx_eq
      omega
    constructor
    · rw [openListDesc_bvar_lt hss_lc (by simp [hxs_len])]
      simp only [List.length_map, List.getElem_map, Term.fv_fvar, Finset.mem_singleton]
      exact (hget_ne _ (by simp [hxs_len])).symm
    · intro hm
      have hmem_fold : ∀ (l : List Term), xLast ∈ l.foldr (fun s acc ↦ s.fv ∪ acc) ∅ →
          ∃ s ∈ l, xLast ∈ s.fv := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons s l ih =>
          simp only [List.foldr_cons, Finset.mem_union] at hl
          rcases hl with hs | hl'
          · exact ⟨s, List.mem_cons_self, hs⟩
          · rcases ih hl' with ⟨u, hu, hxu⟩
            exact ⟨u, List.mem_cons_of_mem _ hu, hxu⟩
      rcases hmem_fold _ hm with ⟨s, hs, hxs'⟩
      simp only [List.mem_map] at hs
      rcases hs with ⟨k, _, rfl⟩
      simp only [Function.comp_apply] at hxs'
      rw [openListDesc_bvar_lt hss_lc (by simp [hxs_len])] at hxs'
      simp only [List.getElem_map, Term.fv_fvar, Finset.mem_singleton] at hxs'
      exact hget_ne _ (by simp [hxs_len]) hxs'.symm
  exact hnot_in_open hxLast_in_dom

/-- Discrepancy #2b (`main.tex:265`): even after replacing `v_0` by `x`, the literal ascending
argument order `f_i f_{i+1} ... f_{i+r-1}` in `cycCombLiteralAsc 3 1` applied to `v_0` reduces
to `permComb 3 (Equiv.swap 1 2)`, which is not equal to ANY `valComb 3 k` (`k : Fin 3`). -/
public theorem cycCombLiteralAsc_counterexample :
    Relation.ReflTransGen StepBeta1
      (.app (cycCombLiteralAsc 3 ⟨1, by decide⟩) (valComb 3 ⟨0, by decide⟩))
      (permComb 3 (Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩)) ∧
    ∀ k : Fin 3, permComb 3 (Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩) ≠ valComb 3 k := by
  have hlc_body : (Term.absN 4
      (.app (Term.appList (.bvar 4)
        ((List.finRange 3).map fun k : Fin 3 ↦ .bvar ((finAddMod ⟨1, by decide⟩ k).val + 1)))
        (.bvar 0))).LCAt 1 := by
    refine lcAt_absN ⟨?_, Term.lcAt_bvar_of_lt (by omega)⟩
    have happ : ∀ (t : Term) (ss : List Term), t.LCAt 5 → (∀ s ∈ ss, s.LCAt 5) →
        (Term.appList t ss).LCAt 5 := by
      intro t ss ht hss
      induction ss generalizing t with
      | nil => exact ht
      | cons s ss ih =>
        exact ih (.app t s) ⟨ht, hss s List.mem_cons_self⟩
          (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
    refine happ _ _ (Term.lcAt_bvar_of_lt (by omega)) ?_
    intro s hs
    simp only [List.mem_map] at hs
    rcases hs with ⟨k, _, rfl⟩
    have := (finAddMod ⟨1, by decide⟩ k).isLt
    exact Term.lcAt_bvar_of_lt (by omega)
  constructor
  · have hstep1 : StepBeta1
        (.app (cycCombLiteralAsc 3 ⟨1, by decide⟩) (valComb 3 ⟨0, by decide⟩))
        (Term.absN 4 (.app (Term.appList (valComb 3 ⟨0, by decide⟩)
          [.bvar 2, .bvar 3, .bvar 1]) (.bvar 0))) := by
      have hhead := CongClosure.head (Beta1Head.beta1 hlc_body (lc_valComb 3 ⟨0, by decide⟩))
      have hopen : (Term.absN 4
          (.app (Term.appList (.bvar 4)
            ((List.finRange 3).map fun k : Fin 3 ↦ .bvar ((finAddMod ⟨1, by decide⟩ k).val + 1)))
            (.bvar 0))).openTm (valComb 3 ⟨0, by decide⟩) =
          Term.absN 4 (.app (Term.appList (valComb 3 ⟨0, by decide⟩)
            [.bvar 2, .bvar 3, .bvar 1]) (.bvar 0)) := by
        simp [List.finRange_succ, finAddMod_val]
      rw [hopen] at hhead
      exact hhead
    let xs : List ℕ := [0, 1, 2, 3]
    have hnd : xs.Nodup := by decide
    let gs : Fin 3 → Term := fun m ↦
      match m.val with
      | 0 => .fvar 2
      | 1 => .fvar 0
      | _ => .fvar 1
    have hdesc : descArgs gs = [.fvar 1, .fvar 0, .fvar 2] := by
      simp [descArgs_eq_reverse_map, List.finRange_succ, gs]
    have hinner := (valComb_apply_steps 3 ⟨0, by decide⟩ gs (fun m ↦ by
      rcases m with ⟨m, hm⟩
      match m, hm with
      | 0, _ => trivial
      | 1, _ => trivial
      | 2, _ => trivial) (.fvar 3) trivial).reflTransGen
    rw [hdesc] at hinner
    have hopen1 : openListDesc (xs.map Term.fvar)
        (.app (Term.appList (valComb 3 ⟨0, by decide⟩) [.bvar 2, .bvar 3, .bvar 1]) (.bvar 0)) =
        .app (Term.appList (valComb 3 ⟨0, by decide⟩) [.fvar 1, .fvar 0, .fvar 2]) (.fvar 3) := by
      rw [openListDesc_app, openListDesc_appList,
        openListDesc_of_lc _ (lc_valComb 3 ⟨0, by decide⟩)]
      simp [xs]
    have hopen2 : openListDesc (xs.map Term.fvar)
        (permBody 3 (Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩) (.bvar 0)) =
        composeChain ((List.finRange 3).map fun k ↦ gs (finAddMod ⟨0, by decide⟩ k)) (.fvar 3) := by
      simp [xs, permBody_eq_composeChain, List.finRange_succ, finAddMod_val, gs,
        Equiv.swap_apply_def]
    rw [← hopen1, ← hopen2] at hinner
    have hclose := ReflTransGen.beta1_closeListDesc xs hinner
    have hfv1 : (Term.app (Term.appList (valComb 3 ⟨0, by decide⟩) [.bvar 2, .bvar 3, .bvar 1])
        (.bvar 0)).fv = ∅ := by
      simp [fv_valComb]
    have hfv2 : (permBody 3 (Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩) (.bvar 0)).fv = ∅ := by
      simp
    rw [closeListDesc_openListDesc hnd (fun _ _ ↦ by rw [hfv1]; exact Finset.notMem_empty _),
      closeListDesc_openListDesc hnd (fun _ _ ↦ by rw [hfv2]; exact Finset.notMem_empty _)]
      at hclose
    exact (Relation.ReflTransGen.single hstep1).trans hclose
  · intro k heq
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      simp [permComb_eq_absN, valComb_eq_permComb, permBody_eq_composeChain, List.finRange_succ,
        cyclicPerm_apply, finAddMod_val, Equiv.swap_apply_def] at heq
    | 1, _ =>
      simp [permComb_eq_absN, valComb_eq_permComb, permBody_eq_composeChain, List.finRange_succ,
        cyclicPerm_apply, finAddMod_val, Equiv.swap_apply_def] at heq
    | 2, _ =>
      simp [permComb_eq_absN, valComb_eq_permComb, permBody_eq_composeChain, List.finRange_succ,
        cyclicPerm_apply, finAddMod_val, Equiv.swap_apply_def] at heq

/-- Repaired `cycComb r i` is pure lambda (pair-free). -/
public theorem isPureLambda_cycComb (r : ℕ) (i : Fin r) : (cycComb r i).IsPureLambda := by
  refine Term.isPureLambda_absN ⟨Term.isPureLambda_appList trivial ?_, trivial⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨m, _, rfl⟩
  trivial

/-- Repaired `cycComb r i` is locally closed. -/
public theorem lc_cycComb (r : ℕ) (i : Fin r) : (cycComb r i).LC := by
  apply lcAt_absN
  rw [Nat.zero_add]
  refine ⟨?_, Term.lcAt_bvar_of_lt (by omega)⟩
  have happ : ∀ (t : Term) (ss : List Term), t.LCAt (r + 2) → (∀ s ∈ ss, s.LCAt (r + 2)) →
      (Term.appList t ss).LCAt (r + 2) := by
    intro t ss ht hss
    induction ss generalizing t with
    | nil => exact ht
    | cons s ss ih =>
      exact ih (.app t s) ⟨ht, hss s List.mem_cons_self⟩
        (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
  refine happ _ _ (Nat.lt_succ_self (r + 1)) ?_
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨m, _, rfl⟩
  have := (finAddMod m i).isLt
  exact Term.lcAt_bvar_of_lt (by omega)

/-- Repaired `cycComb r i` is monomorphically typed with `T_r -> T_r` (`main.tex:261`). -/
public theorem hasMonoType_cycComb (r : ℕ) (i : Fin r) :
    HasMonoType [] (cycComb r i) (.arr (Ty.baseType r) (Ty.baseType r)) := by
  refine HasTypeGen.abs ∅ (Ty.lc_baseType r) fun h _ ↦ ?_
  refine .allIntro ∅ fun a _ _ ↦ ?_
  rw [Ty.openTy_baseType_body]
  have hty_eq : ∀ n : ℕ, Ty.iterArr n (.arr (.fvar a) (.fvar a)) (.arr (.fvar a) (.fvar a)) =
      arrowList (List.replicate n (.arr (.fvar a) (.fvar a)) ++ [.fvar a]) (.fvar a) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [List.replicate_succ, List.cons_append, ih]
  rw [hty_eq r]
  have hlen_ty : (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a]).length = r + 1 := by
    simp
  have hopen_h : (Term.absN (r + 1) (.app (Term.appList (.bvar (r + 1))
      (descArgs fun m : Fin r ↦ .bvar ((finAddMod m i).val + 1))) (.bvar 0))).openTm (.fvar h) =
      Term.absN (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a]).length
        (.app (Term.appList (.fvar h)
          (descArgs fun m : Fin r ↦ .bvar ((finAddMod m i).val + 1))) (.bvar 0)) := by
    rw [hlen_ty]
    rw [openTm_absN]
    congr 1
    simp only [Term.openTmRec_app, Term.openTmRec_appList, Term.openTmRec_bvar, ↓reduceIte,
      show (0 : ℕ) ≠ r + 1 by omega]
    have hmap : (descArgs fun m : Fin r ↦ Term.bvar ((finAddMod m i).val + 1)).map
        (fun s ↦ s.openTmRec (r + 1) (.fvar h)) =
        descArgs fun m : Fin r ↦ Term.bvar ((finAddMod m i).val + 1) := by
      apply List.ext_getElem (by simp)
      intro k hk₁ hk₂
      simp [List.getElem_map, descArgs_eq_reverse_map, List.getElem_reverse, List.length_finRange,
        List.getElem_finRange]
      have hk_lt : k < r := by simp only [List.length_map, length_descArgs] at hk₁; exact hk₁
      have hlt := (finAddMod ⟨r - 1 - k, by omega⟩ i).isLt
      omega
    rw [hmap]
  rw [show (Term.absN (r + 1) (.app (Term.appList (.bvar (r + 1))
      (descArgs fun m : Fin r ↦ .bvar ((finAddMod m i).val + 1))) (.bvar 0))).openTm (.fvar h) = _
    from hopen_h]
  refine hasTypeGen_absN {h} _ ?_ ?_
  · intro A hA
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hA
    rcases hA with ⟨_, rfl⟩ | rfl
    · exact ⟨trivial, trivial⟩
    · trivial
  · intro xs hlen hnd hnot_h
    rw [hlen_ty] at hlen
    have hsplit : ∃ (fs : List ℕ) (x : ℕ), fs.length = r ∧ xs = fs ++ [x] := by
      have hne : xs ≠ [] := by intro he; simp [he] at hlen
      refine ⟨xs.dropLast, xs.getLast hne, ?_, (List.dropLast_append_getLast hne).symm⟩
      simp [hlen]
    rcases hsplit with ⟨fs, x, hfs_len, rfl⟩
    rw [List.nodup_append] at hnd
    rcases hnd with ⟨hfs_nd, _, hfx_disj⟩
    have hx_not_fs : x ∉ fs := fun hm ↦ hfx_disj x hm x (List.mem_singleton_self x) rfl
    have hh_not_fs : h ∉ fs := fun hm ↦
      hnot_h h (List.mem_append_left _ hm) (Finset.mem_singleton_self h)
    have hh_ne_x : h ≠ x := fun heq ↦
      hnot_h x (List.mem_append_right _ (List.mem_singleton_self x))
        (heq ▸ Finset.mem_singleton_self h)
    let gs : Fin r → Term := fun k ↦ .fvar (fs[r - 1 - k.val]'(by omega))
    have hdesc : descArgs gs = fs.map Term.fvar := by
      apply List.ext_getElem (by simp [descArgs_eq_reverse_map, hfs_len])
      intro k hk₁ hk₂
      simp only [descArgs_eq_reverse_map, List.getElem_map, List.getElem_reverse,
        List.length_finRange, List.getElem_finRange, Fin.val_cast, gs]
      simp only [length_descArgs] at hk₁
      congr 2; omega
    let shfs : List ℕ := (List.finRange r).reverse.map
      fun m ↦ fs[r - 1 - (finAddMod m i).val]'(by omega)
    have hopen : openListDesc ((fs ++ [x]).map Term.fvar)
        (.app (Term.appList (.fvar h)
          (descArgs fun m : Fin r ↦ .bvar ((finAddMod m i).val + 1))) (.bvar 0)) =
        .app (Term.appList (.fvar h) (shfs.map Term.fvar)) (.fvar x) := by
      rw [List.map_append, List.map_singleton, ← hdesc]
      simp only [openListDesc_app, openListDesc_appList, openListDesc_fvar,
        openListDesc_descArgs_zero gs (fun _ ↦ trivial) (.fvar x) trivial]
      congr 2
      apply List.ext_getElem (by simp [shfs])
      intro k hk₁ hk₂
      simp only [List.getElem_map, descArgs_eq_reverse_map, shfs, List.getElem_reverse,
        List.length_finRange, List.getElem_finRange]
      exact openListDesc_descArgs_succ gs (fun _ ↦ trivial) (.fvar x) trivial _
    rw [hopen]
    let rev : Equiv.Perm (Fin r) :=
      { toFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
        invFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
        left_inv := fun k ↦ by ext; dsimp only; omega
        right_inv := fun k ↦ by ext; dsimp only; omega }
    let shift : Equiv.Perm (Fin r) :=
      { toFun := fun m ↦ finAddMod m i
        invFun := fun m ↦ ⟨(r - i.val + m.val) % r,
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
        left_inv := fun m ↦ by
          ext; have hi := i.isLt; have hm := m.isLt
          have h1 : (r - i.val + (m.val + i.val) % r) % r = (r - i.val + (m.val + i.val)) % r := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          simp only [finAddMod_val]
          rw [h1, show r - i.val + (m.val + i.val) = r + m.val by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hm]
        right_inv := fun m ↦ by
          ext; have hi := i.isLt; have hm := m.isLt
          have h1 : ((r - i.val + m.val) % r + i.val) % r = ((r - i.val + m.val) + i.val) % r := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          simp only [finAddMod_val]
          rw [h1, show r - i.val + m.val + i.val = r + m.val by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hm] }
    have hperm_fin : ((List.finRange r).reverse.map (shift.trans rev)).Perm (List.finRange r) := by
      have hrev_nd : (List.finRange r).reverse.Nodup :=
        (List.reverse_perm _).nodup_iff.mpr (List.nodup_finRange r)
      rw [List.perm_ext_iff_of_nodup (hrev_nd.map (shift.trans rev).injective)
        (List.nodup_finRange r)]
      intro k
      simp only [List.mem_map, List.mem_reverse, List.mem_finRange, true_and, iff_true]
      exact ⟨(shift.trans rev).symm k, (shift.trans rev).apply_symm_apply k⟩
    have hmap_fin : (List.finRange r).map (fun k : Fin r ↦ fs[k.val]'(by omega)) = fs := by
      apply List.ext_getElem (by simp [hfs_len])
      intro k _ _; simp
    have hperm_shfs : shfs.Perm fs := by
      have h1 := hperm_fin.map (fun k : Fin r ↦ fs[k.val]'(by omega))
      rw [hmap_fin, List.map_map] at h1
      exact h1
    have hnd_shfs : shfs.Nodup := hperm_shfs.nodup_iff.mpr hfs_nd
    have hh_inst : HasMonoType [(h, Ty.baseType r)] (.fvar h)
        (Ty.iterArr shfs.length (.arr (.fvar a) (.fvar a)) (.arr (.fvar a) (.fvar a))) := by
      have hlen_sh : shfs.length = r := by simp [shfs]
      rw [hlen_sh]
      have h1 := HasTypeGen.id (mono := true) (x := h) (A := Ty.baseType r) (Ty.lc_baseType r)
      simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
        HasTypeGen.allInst h1 (B := .fvar a) trivial (fun _ ↦ ⟨a, rfl⟩)
    -- Apply `h` linearly to each `fvar` in `shfs`.
    have happ_vars : ∀ (Γ₀ : Ctx) (t₀ : Term) (vs : List ℕ) (B : Ty),
        HasMonoType Γ₀ t₀ (Ty.iterArr vs.length (.arr (.fvar a) (.fvar a)) B) →
        vs.Nodup → (∀ v ∈ vs, v ∉ ctxDom Γ₀) →
        HasMonoType (Γ₀ ++ vs.map (fun v ↦ (v, Ty.arr (.fvar a) (.fvar a))))
          (Term.appList t₀ (vs.map Term.fvar)) B := by
      intro Γ₀ t₀ vs B ht₀ hvs_nd hvs_disj
      induction vs generalizing Γ₀ t₀ with
      | nil => simpa using ht₀
      | cons v vs ih =>
        rw [List.nodup_cons] at hvs_nd
        have hv_disj : Disjoint (ctxDom Γ₀) (ctxDom [(v, Ty.arr (.fvar a) (.fvar a))]) := by
          simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
            Finset.disjoint_empty_right, and_true]
          exact hvs_disj v List.mem_cons_self
        have ht₁ := HasTypeGen.app ht₀ (HasTypeGen.id (x := v) ⟨trivial, trivial⟩) hv_disj
        have hdisj' : ∀ w ∈ vs, w ∉ ctxDom (Γ₀ ++ [(v, Ty.arr (.fvar a) (.fvar a))]) := by
          intro w hw hm
          simp only [ctxDom_append, ctxDom_cons, ctxDom_nil, Finset.mem_union, Finset.mem_insert,
            Finset.notMem_empty, or_false] at hm
          rcases hm with hG | rfl
          · exact hvs_disj w (List.mem_cons_of_mem _ hw) hG
          · exact hvs_nd.1 hw
        simpa [List.append_assoc] using ih (Γ₀ ++ [(v, Ty.arr (.fvar a) (.fvar a))])
          (.app t₀ (.fvar v)) ht₁ hvs_nd.2 hdisj'
    have hsh_not_h : ∀ v ∈ shfs, v ∉ ctxDom [(h, Ty.baseType r)] := by
      intro v hv hm
      simp only [ctxDom_cons, ctxDom_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
      subst hm
      exact hh_not_fs (hperm_shfs.subset hv)
    have h1 := happ_vars [(h, Ty.baseType r)] (.fvar h) shfs (.arr (.fvar a) (.fvar a))
      hh_inst hnd_shfs hsh_not_h
    have hx_disj : Disjoint (ctxDom ([(h, Ty.baseType r)] ++
        shfs.map (fun v ↦ (v, Ty.arr (.fvar a) (.fvar a))))) (ctxDom [(x, .fvar a)]) := by
      simp only [ctxDom_append, ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_union, Finset.mem_insert,
        Finset.notMem_empty, or_false, not_or, ctxDom_map_pair, List.mem_toFinset]
      exact ⟨hh_ne_x.symm, fun hm ↦ hx_not_fs (hperm_shfs.subset hm)⟩
    have hder := HasTypeGen.app h1 (HasTypeGen.id (x := x) trivial) hx_disj
    have hzip : ((fs ++ [x]).zip (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a])) =
        fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)] := by
      have hlen_rep : fs.length = (List.replicate r (Ty.arr (.fvar a) (.fvar a))).length := by
        simp [hfs_len]
      rw [List.zip_append hlen_rep, ← hfs_len, zip_replicate_eq]
      rfl
    have hctx_perm :
        (([(h, Ty.baseType r)] ++ shfs.map (fun v ↦ (v, Ty.arr (.fvar a) (.fvar a)))) ++
          [(x, Ty.fvar a)]).Perm
        (((fs ++ [x]).zip (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a])).reverse ++
          [(h, Ty.baseType r)]) := by
      rw [hzip]
      have hA : (([(h, Ty.baseType r)] ++ shfs.map (fun v ↦ (v, Ty.arr (.fvar a) (.fvar a)))) ++
          [(x, Ty.fvar a)]).Perm
          ((shfs.map (fun v ↦ (v, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]) ++
            [(h, Ty.baseType r)]) := by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := [(h, Ty.baseType r)])
            (l₂ := shfs.map (fun v ↦ (v, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]))
      have hB : ((shfs.map (fun v ↦ (v, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]) ++
          [(h, Ty.baseType r)]).Perm
          ((fs.map (fun v ↦ (v, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]).reverse ++
            [(h, Ty.baseType r)]) :=
        (((hperm_shfs.map _).append_right _).trans (List.reverse_perm _).symm).append_right _
      exact hA.trans hB
    exact hder.perm hctx_perm

/-- Repaired `cycComb r i` faithfully represents `j ↦ (j + i) mod r` via `StepBeta1`
(`main.tex:267`). -/
public theorem cycComb_beta1 (r : ℕ) (i j : Fin r) :
    Relation.ReflTransGen StepBeta1 (.app (cycComb r i) (valComb r j))
      (valComb r (finAddMod j i)) := by
  have hstep1 : StepBeta1 (.app (cycComb r i) (valComb r j))
      (Term.absN (r + 1) (.app (Term.appList (valComb r j)
        (descArgs fun m : Fin r ↦ .bvar ((finAddMod m i).val + 1))) (.bvar 0))) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_cycComb r i) (lc_valComb r j))
    have hopen : (Term.absN (r + 1) (.app (Term.appList (.bvar (r + 1))
        (descArgs fun m : Fin r ↦ .bvar ((finAddMod m i).val + 1))) (.bvar 0))).openTm
        (valComb r j) =
        Term.absN (r + 1) (.app (Term.appList (valComb r j)
          (descArgs fun m : Fin r ↦ .bvar ((finAddMod m i).val + 1))) (.bvar 0)) := by
      rw [openTm_absN]
      congr 1
      simp only [Term.openTmRec_app, Term.openTmRec_appList, Term.openTmRec_bvar, ↓reduceIte,
        show (0 : ℕ) ≠ r + 1 by omega]
      have hmap : (descArgs fun m : Fin r ↦ Term.bvar ((finAddMod m i).val + 1)).map
          (fun s ↦ s.openTmRec (r + 1) (valComb r j)) =
          descArgs fun m : Fin r ↦ Term.bvar ((finAddMod m i).val + 1) := by
        apply List.ext_getElem (by simp)
        intro k hk₁ hk₂
        simp only [map_descArgs, getElem_descArgs, Term.openTmRec_bvar, Nat.add_right_cancel_iff]
        have hk_lt : k < r := by simp only [List.length_map, length_descArgs] at hk₁; exact hk₁
        have hlt := (finAddMod ⟨r - 1 - k, by omega⟩ i).isLt
        exact ite_eq_right_iff.mpr fun heq ↦ False.elim (by omega)
      rw [hmap]
    rw [hopen] at hhead
    exact hhead
  let xs : List ℕ := List.range (r + 1)
  have hnd : xs.Nodup := List.nodup_range
  let gs : Fin r → Term := fun m ↦ .fvar (r - 1 - (finAddMod m i).val)
  have hopen_inner : Relation.ReflTransGen StepBeta1
      (openListDesc (xs.map Term.fvar) (.app (Term.appList (valComb r j)
        (descArgs fun m : Fin r ↦ .bvar ((finAddMod m i).val + 1))) (.bvar 0)))
      (openListDesc (xs.map Term.fvar) (permBody r (cyclicPerm r (finAddMod j i)) (.bvar 0))) := by
    have hss_lc : ∀ s ∈ xs.map Term.fvar, s.LC := by
      intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
    have hx0 : openListDesc (xs.map Term.fvar) (.bvar 0) = .fvar r := by
      rw [openListDesc_bvar_lt hss_lc (by simp [xs])]; simp [xs]
    have hopenL : openListDesc (xs.map Term.fvar) (.app (Term.appList (valComb r j)
        (descArgs fun m : Fin r ↦ .bvar ((finAddMod m i).val + 1))) (.bvar 0)) =
        .app (Term.appList (valComb r j) (descArgs gs)) (.fvar r) := by
      simp only [openListDesc_app, openListDesc_appList,
        openListDesc_of_lc _ (lc_valComb r j), hx0]
      congr 2
      apply List.ext_getElem (by simp)
      intro k hk₁ hk₂
      simp only [List.getElem_map, descArgs_eq_reverse_map, List.getElem_reverse,
        List.length_finRange, List.getElem_finRange, gs]
      rw [openListDesc_bvar_lt hss_lc (by simp [xs])]
      simp only [List.getElem_map, List.length_map, List.length_range, List.getElem_range, xs]
      congr 1; omega
    have hopenR : openListDesc (xs.map Term.fvar)
        (permBody r (cyclicPerm r (finAddMod j i)) (.bvar 0)) =
        composeChain ((List.finRange r).map fun k ↦ gs (finAddMod j k)) (.fvar r) := by
      simp only [permBody_eq_composeChain, openListDesc_composeChain, List.map_map, hx0]
      congr 1
      apply List.ext_getElem (by simp)
      intro k hk₁ hk₂
      simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange, gs]
      rw [openListDesc_bvar_lt hss_lc (by simp [xs])]
      simp only [List.getElem_map, List.length_map, List.length_range, List.getElem_range, xs]
      congr 1
      simp only [cyclicPerm_apply, finAddMod_val, Fin.val_cast]
      have hmod : ((j.val + i.val) % r + k) % r = ((j.val + k) % r + i.val) % r := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((j.val + k) % r), Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      omega
    rw [hopenL, hopenR]
    exact (valComb_apply_steps r j gs (fun _ ↦ trivial) (.fvar r) trivial).reflTransGen
  have hclose := ReflTransGen.beta1_closeListDesc xs hopen_inner
  have hfv1 : (Term.app (Term.appList (valComb r j)
      (descArgs fun m : Fin r ↦ .bvar ((finAddMod m i).val + 1))) (.bvar 0)).fv = ∅ := by
    have happ : ∀ (t : Term) (ss : List Term), t.fv = ∅ → (∀ s ∈ ss, s.fv = ∅) →
        (Term.appList t ss).fv = ∅ := by
      intro t ss ht hss
      induction ss generalizing t with
      | nil => exact ht
      | cons s ss ih =>
        exact ih (.app t s) (by simp [ht, hss s List.mem_cons_self])
          (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
    refine by
      simp
      exact happ _ _ (fv_valComb r j) fun s hs ↦ by
        simp only [descArgs_eq_reverse_map, List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; rfl
  have hfv2 : (permBody r (cyclicPerm r (finAddMod j i)) (.bvar 0)).fv = ∅ := by simp
  rw [closeListDesc_openListDesc hnd (fun _ _ ↦ by simp [hfv1]),
    closeListDesc_openListDesc hnd (fun _ _ ↦ by simp [hfv2])] at hclose
  have hlen_xs : xs.length = r + 1 := List.length_range
  rw [hlen_xs] at hclose
  exact (Relation.ReflTransGen.single hstep1).trans hclose

end Papers.arxiv_2603_25337
