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

public import Papers.arxiv_2603_25337.CopyCombinators
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.FinRange

/-!
# Circuit-Style Representability and Constants/Projections (Sections 3.1–3.2)

This module formalizes:
* **Section 3.1 (Main Theorem 1, `main.tex:359-373`)**: `prependOpComb`, `pointwiseBinComb`,
  `monomialComb`, and the circuit-style combinator `circuitComb n r f : U_{n,r}` representing any
  `n`-ary `r`-valued function `f : (Fin n → Fin r) → Fin r` via `StepBeta` (`β₁, β₂` only);
* **Section 3.2 (`main.tex:377-406`)**: `constNComb` (`const_{n,c}`) and `projNComb` (`proj_{n,i}`)
  of type `U_{n,r}` reducing via `StepBeta1`.
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Helper: lifting reductions through `Term.appList` -/

/-- Lift multi-step `StepBeta1` into the head of `Term.appList`. -/
public theorem beta1_appList_left {a b : Term} (ss : List Term) (hss : ∀ s ∈ ss, s.LC)
    (hab : Relation.ReflTransGen StepBeta1 a b) :
    Relation.ReflTransGen StepBeta1 (Term.appList a ss) (Term.appList b ss) := by
  induction ss generalizing a b with
  | nil => exact hab
  | cons s ss ih =>
    exact ih (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
      (ReflTransGen.cong_appL hab (hss s List.mem_cons_self))

/-- Lift multi-step `StepBeta` into the head of `Term.appList`. -/
public theorem beta_appList_left {a b : Term} (ss : List Term) (hss : ∀ s ∈ ss, s.LC)
    (hab : Relation.ReflTransGen StepBeta a b) :
    Relation.ReflTransGen StepBeta (Term.appList a ss) (Term.appList b ss) := by
  induction ss generalizing a b with
  | nil => exact hab
  | cons s ss ih =>
    exact ih (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
      (ReflTransGen.cong_appL hab (hss s List.mem_cons_self))

/-- `Term.appList` preserves local closure. -/
public theorem lc_appList {t : Term} {ss : List Term} (ht : t.LC) (hss : ∀ s ∈ ss, s.LC) :
    (Term.appList t ss).LC := by
  induction ss generalizing t with
  | nil => exact ht
  | cons s ss ih =>
    exact ih ⟨ht, hss s List.mem_cons_self⟩ (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))

/-- `Term.appList` preserves `LCAt n`. -/
public theorem lcAt_appList {t : Term} {ss : List Term} {n : ℕ}
    (ht : t.LCAt n) (hss : ∀ s ∈ ss, s.LCAt n) :
    (Term.appList t ss).LCAt n := by
  induction ss generalizing t with
  | nil => exact ht
  | cons s ss ih =>
    exact ih ⟨ht, hss s List.mem_cons_self⟩ (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))

private theorem openListDesc_replicate_id' (ss : List Term) (r : ℕ) :
    (List.replicate r idComb).map (openListDesc ss) = List.replicate r idComb := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_map, List.getElem_replicate]
  exact openListDesc_of_lc ss lc_idComb

/-- List of base-value terms `[v_{xs 0}, ..., v_{xs (n-1)}]` for `xs : Fin n → Fin r`. -/
@[expose] public def valArgs {n r : ℕ} (xs : Fin n → Fin r) : List Term :=
  (List.finRange n).map fun i ↦ valComb r (xs i)

/-- Every element of `valArgs xs` is locally closed. -/
public theorem lc_valArgs {n r : ℕ} (xs : Fin n → Fin r) :
    ∀ s ∈ valArgs xs, s.LC := by
  intro s hs
  simp only [valArgs, List.mem_map] at hs
  rcases hs with ⟨_, _, rfl⟩
  exact lc_valComb r _

/-- `valArgs` for `Fin.cons x xs` splits as `valComb r x :: valArgs xs`. -/
public theorem valArgs_cons {n r : ℕ} (x : Fin r) (xs : Fin n → Fin r) :
    valArgs (Fin.cons x xs) = valComb r x :: valArgs xs := by
  simp [valArgs, List.finRange_succ, List.map_map, Function.comp_def]

/-- Length of `valArgs xs` is `n`. -/
@[simp] public theorem length_valArgs {n r : ℕ} (xs : Fin n → Fin r) :
    (valArgs xs).length = n := by
  simp [valArgs]

/-- Characterization of membership in `valArgs xs`. -/
public theorem mem_valArgs_iff {n r : ℕ} {xs : Fin n → Fin r} {s : Term} :
    s ∈ valArgs xs ↔ ∃ i : Fin n, valComb r (xs i) = s := by
  simp [valArgs]

/-- Characterization of `valArgs xs` as `(List.finRange n).map (fun i ↦ valComb r (xs i))`. -/
public theorem valArgs_eq_map_finRange {n r : ℕ} (xs : Fin n → Fin r) :
    valArgs xs = (List.finRange n).map (fun i ↦ valComb r (xs i)) := rfl

/-! ### Section 3.1: Pointwise binary combination and circuit-style representability
(`main.tex:359-373`) -/

/-- Prepends a disjoint input variable `x` transformed by `u : T_r -> T_r` and combined via
`op : T_r -> T_r -> T_r` to an `n`-ary combinator `t : U_{n, r}`:
`prependOpComb op n u t x y_1 ... y_n ⟶* op (u x) (t y_1 ... y_n)`. -/
@[expose] public def prependOpComb (op : Term) : ℕ → Term
  | 0 => .abs (.abs (.abs (.app (.app op (.app (.bvar 2) (.bvar 0))) (.bvar 1))))
  | n + 1 =>
    .abs (.abs (.abs (.abs
      (.app (.app (.app (prependOpComb op n) (.bvar 3)) (.app (.bvar 2) (.bvar 0))) (.bvar 1)))))

/-- `prependOpComb op n` is pure lambda whenever `op` is. -/
public theorem isPureLambda_prependOpComb {op : Term} (hop : op.IsPureLambda) :
    ∀ n : ℕ, (prependOpComb op n).IsPureLambda
  | 0 => ⟨⟨hop, ⟨trivial, trivial⟩⟩, trivial⟩
  | n + 1 => ⟨⟨⟨isPureLambda_prependOpComb hop n, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩

/-- `prependOpComb op n` is locally closed whenever `op` is. -/
public theorem lc_prependOpComb {op : Term} (hop : op.LC) :
    ∀ n : ℕ, (prependOpComb op n).LC
  | 0 =>
    ⟨⟨Term.lcAt_mono hop (Nat.zero_le 3), ⟨Term.lcAt_bvar_of_lt (by omega),
      Term.lcAt_bvar_of_lt (by omega)⟩⟩, Term.lcAt_bvar_of_lt (by omega)⟩
  | n + 1 =>
    ⟨⟨⟨Term.lcAt_mono (lc_prependOpComb hop n) (Nat.zero_le 4), Term.lcAt_bvar_of_lt (by omega)⟩,
      ⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_bvar_of_lt (by omega)⟩⟩,
        Term.lcAt_bvar_of_lt (by omega)⟩

/-- `prependOpComb op n` has type `(T_r -> T_r) -> U_{n,r} -> U_{n+1,r}` when
`op : T_r -> T_r -> T_r`. -/
public theorem hasType_prependOpComb {r : ℕ} {op : Term} (hop : HasType [] op (Ty.arrowType 2 r)) :
    ∀ n : ℕ, HasType [] (prependOpComb op n)
      (.arr (.arr (Ty.baseType r) (Ty.baseType r))
        (.arr (Ty.arrowType n r) (Ty.arrowType (n + 1) r)))
  | 0 => by
    have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
    have hlcOp : op.LC := hop.lc_term
    refine HasTypeGen.abs ∅ ⟨hlcT, hlcT⟩ fun u _ ↦ ?_
    have hopenU : (Term.abs (.abs (.app (.app op (.app (.bvar 2) (.bvar 0))) (.bvar 1)))).openTm
        (.fvar u) = .abs (.abs (.app (.app op (.app (.fvar u) (.bvar 0))) (.bvar 1))) := by
      simp [Term.openTmRec_of_lc hlcOp]
    rw [hopenU]
    refine HasTypeGen.abs {u} hlcT fun t ht ↦ ?_
    have hut : u ≠ t := fun heq ↦ ht (heq ▸ Finset.mem_singleton_self u)
    have hopenT : (Term.abs (.app (.app op (.app (.fvar u) (.bvar 0))) (.bvar 1))).openTm
        (.fvar t) = .abs (.app (.app op (.app (.fvar u) (.bvar 0))) (.fvar t)) := by
      simp [Term.openTmRec_of_lc hlcOp]
    rw [hopenT]
    refine HasTypeGen.abs {u, t} hlcT fun x hx ↦ ?_
    have hux : u ≠ x := fun heq ↦ hx (heq ▸ Finset.mem_insert_self u {t})
    have htx : t ≠ x := fun heq ↦
      hx (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
    have hopenX : (Term.app (.app op (.app (.fvar u) (.bvar 0))) (.fvar t)).openTm (.fvar x) =
        .app (.app op (.app (.fvar u) (.fvar x))) (.fvar t) := by
      simp [Term.openTm_of_lc hlcOp]
    rw [hopenX]
    have hux_der : HasType [(u, .arr (Ty.baseType r) (Ty.baseType r)), (x, Ty.baseType r)]
        (.app (.fvar u) (.fvar x)) (Ty.baseType r) := by
      refine HasTypeGen.app (HasTypeGen.id ⟨hlcT, hlcT⟩) (HasTypeGen.id hlcT) ?_
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
      exact hux.symm
    have hop_ux := HasTypeGen.app_closed_l hop hux_der
    have hres : HasType
        ([(u, .arr (Ty.baseType r) (Ty.baseType r)), (x, Ty.baseType r)] ++ [(t, Ty.baseType r)])
        (.app (.app op (.app (.fvar u) (.fvar x))) (.fvar t)) (Ty.baseType r) := by
      refine HasTypeGen.app hop_ux (HasTypeGen.id hlcT) ?_
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty,
        or_false, not_or]
      exact ⟨hut.symm, htx⟩
    have hp : ([(u, Ty.arr (Ty.baseType r) (Ty.baseType r)), (x, Ty.baseType r)] ++
        [(t, Ty.baseType r)]).Perm
        [(x, Ty.baseType r), (t, Ty.baseType r), (u, Ty.arr (Ty.baseType r) (Ty.baseType r))] := by
      have h1 : ([(u, Ty.arr (Ty.baseType r) (Ty.baseType r)), (x, Ty.baseType r),
          (t, Ty.baseType r)]).Perm
          ([(x, Ty.baseType r), (u, Ty.arr (Ty.baseType r) (Ty.baseType r)),
            (t, Ty.baseType r)]) := List.Perm.swap _ _ _
      exact h1.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    exact hres.perm hp
  | n + 1 => by
    have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
    have hlcUn : (Ty.arrowType (n + 1) r).LC := Ty.lc_arrowType (n + 1) r
    have hih := hasType_prependOpComb hop n
    have hlcRec := hih.lc_term
    refine HasTypeGen.abs ∅ ⟨hlcT, hlcT⟩ fun u _ ↦ ?_
    have hopenU : (Term.abs (.abs (.abs
        (.app (.app (.app (prependOpComb op n) (.bvar 3)) (.app (.bvar 2) (.bvar 0)))
          (.bvar 1))))).openTm (.fvar u) =
        .abs (.abs (.abs (.app (.app (.app (prependOpComb op n) (.fvar u))
          (.app (.bvar 2) (.bvar 0))) (.bvar 1)))) := by
      simp [Term.openTmRec_of_lc hlcRec]
    rw [hopenU]
    refine HasTypeGen.abs {u} hlcUn fun t ht ↦ ?_
    have hut : u ≠ t := fun heq ↦ ht (heq ▸ Finset.mem_singleton_self u)
    have hopenT : (Term.abs (.abs (.app (.app (.app (prependOpComb op n) (.fvar u))
        (.app (.bvar 2) (.bvar 0))) (.bvar 1)))).openTm (.fvar t) =
        .abs (.abs (.app (.app (.app (prependOpComb op n) (.fvar u))
          (.app (.fvar t) (.bvar 0))) (.bvar 1))) := by
      simp [Term.openTmRec_of_lc hlcRec]
    rw [hopenT]
    refine HasTypeGen.abs {u, t} hlcT fun x hx ↦ ?_
    have hux : u ≠ x := fun heq ↦ hx (heq ▸ Finset.mem_insert_self u {t})
    have htx : t ≠ x := fun heq ↦
      hx (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
    have hopenX : (Term.abs (.app (.app (.app (prependOpComb op n) (.fvar u))
        (.app (.fvar t) (.bvar 0))) (.bvar 1))).openTm (.fvar x) =
        .abs (.app (.app (.app (prependOpComb op n) (.fvar u))
          (.app (.fvar t) (.bvar 0))) (.fvar x)) := by
      simp [Term.openTmRec_of_lc hlcRec]
    rw [hopenX]
    refine HasTypeGen.abs {u, t, x} hlcT fun y hy ↦ ?_
    have huy : u ≠ y := fun heq ↦ hy (heq ▸ Finset.mem_insert_self u {t, x})
    have hty : t ≠ y := fun heq ↦
      hy (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self t {x}))
    have hxy : x ≠ y := fun heq ↦
      hy (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)))
    have hopenY : (Term.app (.app (.app (prependOpComb op n) (.fvar u))
        (.app (.fvar t) (.bvar 0))) (.fvar x)).openTm (.fvar y) =
        .app (.app (.app (prependOpComb op n) (.fvar u)) (.app (.fvar t) (.fvar y))) (.fvar x) := by
      simp [Term.openTm_of_lc hlcRec]
    rw [hopenY]
    have hru : HasType [(u, .arr (Ty.baseType r) (Ty.baseType r))]
        (.app (prependOpComb op n) (.fvar u))
        (.arr (Ty.arrowType n r) (Ty.arrowType (n + 1) r)) :=
      HasTypeGen.app_closed_l hih (HasTypeGen.id ⟨hlcT, hlcT⟩)
    have hty_der : HasType [(t, Ty.arrowType (n + 1) r), (y, Ty.baseType r)]
        (.app (.fvar t) (.fvar y)) (Ty.arrowType n r) := by
      refine HasTypeGen.app (HasTypeGen.id hlcUn) (HasTypeGen.id hlcT) ?_
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
      exact hty.symm
    have hrut : HasType
        ([(u, .arr (Ty.baseType r) (Ty.baseType r))] ++
          [(t, Ty.arrowType (n + 1) r), (y, Ty.baseType r)])
        (.app (.app (prependOpComb op n) (.fvar u)) (.app (.fvar t) (.fvar y)))
        (Ty.arrowType (n + 1) r) := by
      refine HasTypeGen.app hru hty_der ?_
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
      exact ⟨hut.symm, huy.symm⟩
    have hres : HasType
        (([(u, .arr (Ty.baseType r) (Ty.baseType r))] ++
          [(t, Ty.arrowType (n + 1) r), (y, Ty.baseType r)]) ++ [(x, Ty.baseType r)])
        (.app (.app (.app (prependOpComb op n) (.fvar u)) (.app (.fvar t) (.fvar y))) (.fvar x))
        (Ty.arrowType n r) := by
      refine HasTypeGen.app hrut (HasTypeGen.id hlcT) ?_
      simp only [List.cons_append, List.nil_append, ctxDom_cons, ctxDom_nil,
        Finset.disjoint_insert_right, Finset.disjoint_empty_right, and_true, Finset.mem_insert,
        Finset.notMem_empty, or_false, not_or]
      exact ⟨hux.symm, htx.symm, hxy⟩
    have hp : (([(u, Ty.arr (Ty.baseType r) (Ty.baseType r))] ++
        [(t, Ty.arrowType (n + 1) r), (y, Ty.baseType r)]) ++ [(x, Ty.baseType r)]).Perm
        [(y, Ty.baseType r), (x, Ty.baseType r), (t, Ty.arrowType (n + 1) r),
          (u, Ty.arr (Ty.baseType r) (Ty.baseType r))] := by
      change ([(u, Ty.arr (Ty.baseType r) (Ty.baseType r)), (t, Ty.arrowType (n + 1) r),
          (y, Ty.baseType r), (x, Ty.baseType r)]).Perm _
      have h1 : ([(u, Ty.arr (Ty.baseType r) (Ty.baseType r)), (t, Ty.arrowType (n + 1) r),
          (y, Ty.baseType r), (x, Ty.baseType r)]).Perm
          ([(y, Ty.baseType r), (x, Ty.baseType r),
            (u, Ty.arr (Ty.baseType r) (Ty.baseType r)), (t, Ty.arrowType (n + 1) r)]) :=
        List.perm_append_comm
          (l₁ := [(u, Ty.arr (Ty.baseType r) (Ty.baseType r)), (t, Ty.arrowType (n + 1) r)])
          (l₂ := [(y, Ty.baseType r), (x, Ty.baseType r)])
      exact h1.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
    exact hres.perm hp

/-- `prependOpComb op n u t x y_1 ... y_n ⟶* op (u x) (t y_1 ... y_n)` via `StepBeta1`. -/
public theorem prependOpComb_beta1 {op : Term} (hop : op.LC) :
    ∀ (n : ℕ) {u t x : Term} (ys : List Term),
      u.LC → t.LC → x.LC → (∀ y ∈ ys, y.LC) → ys.length = n →
      Relation.ReflTransGen StepBeta1
        (Term.appList (.app (.app (.app (prependOpComb op n) u) t) x) ys)
        (.app (.app op (.app u x)) (Term.appList t ys))
  | 0, u, t, x, ys, hu, ht, hx, _, hlen => by
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [Term.appList_nil]
      have h1 : StepBeta1 (.app (prependOpComb op 0) u)
          (.abs (.abs (.app (.app op (.app u (.bvar 0))) (.bvar 1)))) := by
        have hhead := CongClosure.head (Beta1Head.beta1 (lc_prependOpComb hop 0) hu)
        have hopen : (Term.abs (.abs (.app (.app op (.app (.bvar 2) (.bvar 0))) (.bvar 1)))).openTm
            u = .abs (.abs (.app (.app op (.app u (.bvar 0))) (.bvar 1))) := by
          simp [Term.openTmRec_of_lc hop]
        rw [hopen] at hhead; exact hhead
      have hlc1 := (CongClosure.lc (fun _ _ ↦ Beta1Head.lc) h1).2
      have h2 : StepBeta1
          (.app (.abs (.abs (.app (.app op (.app u (.bvar 0))) (.bvar 1)))) t)
          (.abs (.app (.app op (.app u (.bvar 0))) t)) := by
        have hhead := CongClosure.head (Beta1Head.beta1 hlc1 ht)
        have hopen : (Term.abs (.app (.app op (.app u (.bvar 0))) (.bvar 1))).openTm t =
            .abs (.app (.app op (.app u (.bvar 0))) t) := by
          simp [Term.openTmRec_of_lc hop, Term.openTmRec_of_lc hu]
        rw [hopen] at hhead; exact hhead
      have hlc2 := (CongClosure.lc (fun _ _ ↦ Beta1Head.lc) h2).2
      have h3 : StepBeta1 (.app (.abs (.app (.app op (.app u (.bvar 0))) t)) x)
          (.app (.app op (.app u x)) t) := by
        have hhead := CongClosure.head (Beta1Head.beta1 hlc2 hx)
        have hopen : (Term.app (.app op (.app u (.bvar 0))) t).openTm x =
            .app (.app op (.app u x)) t := by
          simp [Term.openTm_of_lc hop, Term.openTm_of_lc hu, Term.openTm_of_lc ht]
        rw [hopen] at hhead; exact hhead
      exact (Relation.ReflTransGen.single
        (CongClosure.appL (CongClosure.appL h1 ht) hx)).trans
        ((Relation.ReflTransGen.single (CongClosure.appL h2 hx)).trans
          (Relation.ReflTransGen.single h3))
  | n + 1, u, t, x, ys, hu, ht, hx, hys, hlen => by
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hy : y.LC := hys y List.mem_cons_self
      have hys' : ∀ z ∈ ys, z.LC := fun z hz ↦ hys z (List.mem_cons_of_mem _ hz)
      have hlen' : ys.length = n := by simpa using hlen
      have hlcRec : (prependOpComb op n).LC := lc_prependOpComb hop n
      have h1 : StepBeta1 (.app (prependOpComb op (n + 1)) u)
          (.abs (.abs (.abs (.app (.app (.app (prependOpComb op n) u)
            (.app (.bvar 2) (.bvar 0))) (.bvar 1))))) := by
        have hhead := CongClosure.head (Beta1Head.beta1 (lc_prependOpComb hop (n + 1)) hu)
        have hopen : (Term.abs (.abs (.abs (.app (.app (.app (prependOpComb op n) (.bvar 3))
            (.app (.bvar 2) (.bvar 0))) (.bvar 1))))).openTm u =
            .abs (.abs (.abs (.app (.app (.app (prependOpComb op n) u)
              (.app (.bvar 2) (.bvar 0))) (.bvar 1)))) := by
          simp [Term.openTmRec_of_lc hlcRec]
        rw [hopen] at hhead; exact hhead
      have hlc1 := (CongClosure.lc (fun _ _ ↦ Beta1Head.lc) h1).2
      have h2 : StepBeta1
          (.app (.abs (.abs (.abs (.app (.app (.app (prependOpComb op n) u)
            (.app (.bvar 2) (.bvar 0))) (.bvar 1))))) t)
          (.abs (.abs (.app (.app (.app (prependOpComb op n) u)
            (.app t (.bvar 0))) (.bvar 1)))) := by
        have hhead := CongClosure.head (Beta1Head.beta1 hlc1 ht)
        have hopen : (Term.abs (.abs (.app (.app (.app (prependOpComb op n) u)
            (.app (.bvar 2) (.bvar 0))) (.bvar 1)))).openTm t =
            .abs (.abs (.app (.app (.app (prependOpComb op n) u)
              (.app t (.bvar 0))) (.bvar 1))) := by
          simp [Term.openTmRec_of_lc hlcRec, Term.openTmRec_of_lc hu]
        rw [hopen] at hhead; exact hhead
      have hlc2 := (CongClosure.lc (fun _ _ ↦ Beta1Head.lc) h2).2
      have h3 : StepBeta1
          (.app (.abs (.abs (.app (.app (.app (prependOpComb op n) u)
            (.app t (.bvar 0))) (.bvar 1)))) x)
          (.abs (.app (.app (.app (prependOpComb op n) u) (.app t (.bvar 0))) x)) := by
        have hhead := CongClosure.head (Beta1Head.beta1 hlc2 hx)
        have hopen : (Term.abs (.app (.app (.app (prependOpComb op n) u)
            (.app t (.bvar 0))) (.bvar 1))).openTm x =
            .abs (.app (.app (.app (prependOpComb op n) u) (.app t (.bvar 0))) x) := by
          simp [Term.openTmRec_of_lc hlcRec, Term.openTmRec_of_lc hu, Term.openTmRec_of_lc ht]
        rw [hopen] at hhead; exact hhead
      have hlc3 := (CongClosure.lc (fun _ _ ↦ Beta1Head.lc) h3).2
      have h4 : StepBeta1
          (.app (.abs (.app (.app (.app (prependOpComb op n) u) (.app t (.bvar 0))) x)) y)
          (.app (.app (.app (prependOpComb op n) u) (.app t y)) x) := by
        have hhead := CongClosure.head (Beta1Head.beta1 hlc3 hy)
        have hopen : (Term.app (.app (.app (prependOpComb op n) u) (.app t (.bvar 0))) x).openTm y =
            .app (.app (.app (prependOpComb op n) u) (.app t y)) x := by
          simp [Term.openTm_of_lc hlcRec, Term.openTm_of_lc hu, Term.openTm_of_lc ht,
            Term.openTm_of_lc hx]
        rw [hopen] at hhead; exact hhead
      have hfour : Relation.ReflTransGen StepBeta1
          (.app (.app (.app (.app (prependOpComb op (n + 1)) u) t) x) y)
          (.app (.app (.app (prependOpComb op n) u) (.app t y)) x) :=
        (Relation.ReflTransGen.single
          (CongClosure.appL (CongClosure.appL (CongClosure.appL h1 ht) hx) hy)).trans
          ((Relation.ReflTransGen.single (CongClosure.appL (CongClosure.appL h2 hx) hy)).trans
            ((Relation.ReflTransGen.single (CongClosure.appL h3 hy)).trans
              (Relation.ReflTransGen.single h4)))
      simp only [Term.appList_cons]
      exact (beta1_appList_left ys hys' hfour).trans
        (prependOpComb_beta1 hop n ys hu ⟨ht, hy⟩ hx hys' hlen')

/-- Pointwise binary combinator of type `U_{n, r} -> U_{n, r} -> U_{n, r}` combining two `n`-ary
functions through `op : T_r -> T_r -> T_r` by duplicating each shared input via `copy_r`. -/
@[expose] public def pointwiseBinComb (r : ℕ) [NeZero r] (op : Term) : ℕ → Term
  | 0 => op
  | n + 1 =>
    .abs (.abs (.abs (.letPair (.app (copy2Comb r) (.bvar 0))
      (.app (.app (pointwiseBinComb r op n) (.app (.bvar 4) (.bvar 1)))
        (.app (.bvar 3) (.bvar 0))))))

/-- `pointwiseBinComb r op n` is locally closed whenever `op` is. -/
public theorem lc_pointwiseBinComb (r : ℕ) [NeZero r] {op : Term} (hop : op.LC) :
    ∀ n : ℕ, (pointwiseBinComb r op n).LC
  | 0 => hop
  | n + 1 =>
    ⟨⟨Term.lcAt_mono (lc_copy2Comb r) (Nat.zero_le 3), Term.lcAt_bvar_of_lt (by omega)⟩,
      ⟨⟨Term.lcAt_mono (lc_pointwiseBinComb r hop n) (Nat.zero_le 5),
        ⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_bvar_of_lt (by omega)⟩⟩,
       ⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_bvar_of_lt (by omega)⟩⟩⟩

/-- `pointwiseBinComb r op n` has type `U_{n, r} -> U_{n, r} -> U_{n, r}` when
`op : T_r -> T_r -> T_r`. -/
public theorem hasType_pointwiseBinComb (r : ℕ) [NeZero r] {op : Term}
    (hop : HasType [] op (Ty.arrowType 2 r)) :
    ∀ n : ℕ, HasType [] (pointwiseBinComb r op n)
      (.arr (Ty.arrowType n r) (.arr (Ty.arrowType n r) (Ty.arrowType n r)))
  | 0 => hop
  | n + 1 => by
    have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
    have hlcUn : (Ty.arrowType (n + 1) r).LC := Ty.lc_arrowType (n + 1) r
    have hih := hasType_pointwiseBinComb r hop n
    have hlcRec := hih.lc_term
    refine HasTypeGen.abs ∅ hlcUn fun f _ ↦ ?_
    have hopenF : (Term.abs (.abs (.letPair (.app (copy2Comb r) (.bvar 0))
        (.app (.app (pointwiseBinComb r op n) (.app (.bvar 4) (.bvar 1)))
          (.app (.bvar 3) (.bvar 0)))))).openTm (.fvar f) =
        .abs (.abs (.letPair (.app (copy2Comb r) (.bvar 0))
          (.app (.app (pointwiseBinComb r op n) (.app (.fvar f) (.bvar 1)))
            (.app (.bvar 3) (.bvar 0))))) := by
      simp [Term.openTmRec_of_lc (lc_copy2Comb r), Term.openTmRec_of_lc hlcRec]
    rw [hopenF]
    refine HasTypeGen.abs {f} hlcUn fun g hg ↦ ?_
    have hfg : f ≠ g := fun heq ↦ hg (heq ▸ Finset.mem_singleton_self f)
    have hopenG : (Term.abs (.letPair (.app (copy2Comb r) (.bvar 0))
        (.app (.app (pointwiseBinComb r op n) (.app (.fvar f) (.bvar 1)))
          (.app (.bvar 3) (.bvar 0))))).openTm (.fvar g) =
        .abs (.letPair (.app (copy2Comb r) (.bvar 0))
          (.app (.app (pointwiseBinComb r op n) (.app (.fvar f) (.bvar 1)))
            (.app (.fvar g) (.bvar 0)))) := by
      simp [Term.openTmRec_of_lc (lc_copy2Comb r), Term.openTmRec_of_lc hlcRec]
    rw [hopenG]
    refine HasTypeGen.abs {f, g} hlcT fun x hx ↦ ?_
    have hfx : f ≠ x := fun heq ↦ hx (heq ▸ Finset.mem_insert_self f {g})
    have hgx : g ≠ x := fun heq ↦
      hx (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self g))
    have hopenX : (Term.letPair (.app (copy2Comb r) (.bvar 0))
        (.app (.app (pointwiseBinComb r op n) (.app (.fvar f) (.bvar 1)))
          (.app (.fvar g) (.bvar 0)))).openTm (.fvar x) =
        .letPair (.app (copy2Comb r) (.fvar x))
          (.app (.app (pointwiseBinComb r op n) (.app (.fvar f) (.bvar 1)))
            (.app (.fvar g) (.bvar 0))) := by
      simp [Term.openTm_of_lc (lc_copy2Comb r), Term.openTmRec_of_lc hlcRec]
    rw [hopenX]
    have hscrut : HasType [(x, Ty.baseType r)] (.app (copy2Comb r) (.fvar x))
        (.prod (Ty.baseType r) (Ty.baseType r)) :=
      HasTypeGen.app_closed_l (hasType_copy2Comb r) (HasTypeGen.id hlcT)
    have hres : HasType
        ([(x, Ty.baseType r)] ++ [(g, Ty.arrowType (n + 1) r), (f, Ty.arrowType (n + 1) r)])
        (.letPair (.app (copy2Comb r) (.fvar x))
          (.app (.app (pointwiseBinComb r op n) (.app (.fvar f) (.bvar 1)))
            (.app (.fvar g) (.bvar 0))))
        (Ty.arrowType n r) := by
      refine HasTypeGen.letPair {f, g, x} hscrut ?_ ?_
      · intro x₁ x₂ hx₁ hx₂ hx12
        have hfx₁ : f ≠ x₁ := fun heq ↦ hx₁ (heq ▸ Finset.mem_insert_self f {g, x})
        have hgx₁ : g ≠ x₁ := fun heq ↦
          hx₁ (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self g {x}))
        have hfx₂ : f ≠ x₂ := fun heq ↦ hx₂ (heq ▸ Finset.mem_insert_self f {g, x})
        have hgx₂ : g ≠ x₂ := fun heq ↦
          hx₂ (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self g {x}))
        have hopen12 : (Term.app (.app (pointwiseBinComb r op n) (.app (.fvar f) (.bvar 1)))
            (.app (.fvar g) (.bvar 0))).openPair (.fvar x₁) (.fvar x₂) =
            .app (.app (pointwiseBinComb r op n) (.app (.fvar f) (.fvar x₁)))
              (.app (.fvar g) (.fvar x₂)) := by
          simp [Term.openPair_of_lc hlcRec]
        rw [hopen12]
        have hfx1 : HasType [(f, Ty.arrowType (n + 1) r), (x₁, Ty.baseType r)]
            (.app (.fvar f) (.fvar x₁)) (Ty.arrowType n r) := by
          refine HasTypeGen.app (HasTypeGen.id hlcUn) (HasTypeGen.id hlcT) ?_
          simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
            Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
          exact hfx₁.symm
        have hgx2 : HasType [(g, Ty.arrowType (n + 1) r), (x₂, Ty.baseType r)]
            (.app (.fvar g) (.fvar x₂)) (Ty.arrowType n r) := by
          refine HasTypeGen.app (HasTypeGen.id hlcUn) (HasTypeGen.id hlcT) ?_
          simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
            Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
          exact hgx₂.symm
        have hcomb1 := HasTypeGen.app_closed_l hih hfx1
        have hcomb2 : HasType
            ([(f, Ty.arrowType (n + 1) r), (x₁, Ty.baseType r)] ++
              [(g, Ty.arrowType (n + 1) r), (x₂, Ty.baseType r)])
            (.app (.app (pointwiseBinComb r op n) (.app (.fvar f) (.fvar x₁)))
              (.app (.fvar g) (.fvar x₂))) (Ty.arrowType n r) := by
          refine HasTypeGen.app hcomb1 hgx2 ?_
          simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
            Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty,
            or_false, not_or]
          exact ⟨⟨hfg.symm, hgx₁⟩, ⟨hfx₂.symm, hx12.symm⟩⟩
        have hp : ([(f, Ty.arrowType (n + 1) r), (x₁, Ty.baseType r)] ++
            [(g, Ty.arrowType (n + 1) r), (x₂, Ty.baseType r)]).Perm
            [(x₁, Ty.baseType r), (x₂, Ty.baseType r),
              (g, Ty.arrowType (n + 1) r), (f, Ty.arrowType (n + 1) r)] := by
          change ([(f, Ty.arrowType (n + 1) r), (x₁, Ty.baseType r),
            (g, Ty.arrowType (n + 1) r), (x₂, Ty.baseType r)]).Perm _
          have h1 : ([(f, Ty.arrowType (n + 1) r), (x₁, Ty.baseType r),
              (g, Ty.arrowType (n + 1) r), (x₂, Ty.baseType r)]).Perm
              ([(x₁, Ty.baseType r), (f, Ty.arrowType (n + 1) r),
                (x₂, Ty.baseType r), (g, Ty.arrowType (n + 1) r)]) :=
            (List.Perm.swap _ _ _).trans
              (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
          have h2 : ([(x₁, Ty.baseType r), (f, Ty.arrowType (n + 1) r),
              (x₂, Ty.baseType r), (g, Ty.arrowType (n + 1) r)]).Perm
              ([(x₁, Ty.baseType r), (x₂, Ty.baseType r),
                (f, Ty.arrowType (n + 1) r), (g, Ty.arrowType (n + 1) r)]) :=
            List.Perm.cons _ (List.Perm.swap _ _ _)
          exact (h1.trans h2).trans
            (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
        exact hcomb2.perm hp
      · simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
          Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
        exact ⟨hgx, hfx⟩
    exact hres

/-- `pointwiseBinComb r op n f g v_{xs}` reduces via `StepBeta` to `op (f v_{xs}) (g v_{xs})`. -/
public theorem pointwiseBinComb_beta (r : ℕ) [NeZero r] {op : Term} (hop : op.LC) :
    ∀ (n : ℕ) {f g : Term} (xs : Fin n → Fin r), f.LC → g.LC →
      Relation.ReflTransGen StepBeta
        (Term.appList (.app (.app (pointwiseBinComb r op n) f) g) (valArgs xs))
        (.app (.app op (Term.appList f (valArgs xs))) (Term.appList g (valArgs xs)))
  | 0, f, g, xs, _, _ => by
    simp only [pointwiseBinComb, valArgs, List.finRange_zero, List.map_nil, Term.appList_nil]
    exact Relation.ReflTransGen.refl
  | n + 1, f, g, xs, hf, hg => by
    have hxs_eq : xs = Fin.cons (xs 0) (fun i ↦ xs i.succ) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hxs_eq, valArgs_cons]
    simp only [Term.appList_cons]
    have hlcRec := lc_pointwiseBinComb r hop n
    have h1 : StepBeta (.app (pointwiseBinComb r op (n + 1)) f)
        (.abs (.abs (.letPair (.app (copy2Comb r) (.bvar 0))
          (.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
            (.app (.bvar 3) (.bvar 0)))))) := by
      have hhead := StepBeta.of_beta1 (CongClosure.head
        (Beta1Head.beta1 (lc_pointwiseBinComb r hop (n + 1)) hf))
      have hopen : (Term.abs (.abs (.letPair (.app (copy2Comb r) (.bvar 0))
          (.app (.app (pointwiseBinComb r op n) (.app (.bvar 4) (.bvar 1)))
            (.app (.bvar 3) (.bvar 0)))))).openTm f =
          .abs (.abs (.letPair (.app (copy2Comb r) (.bvar 0))
            (.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
              (.app (.bvar 3) (.bvar 0))))) := by
        simp [Term.openTmRec_of_lc (lc_copy2Comb r), Term.openTmRec_of_lc hlcRec]
      rw [hopen] at hhead; exact hhead
    have hlc1 := (CongClosure.lc (fun _ _ ↦ BetaHead.lc) h1).2
    have h2 : StepBeta
        (.app (.abs (.abs (.letPair (.app (copy2Comb r) (.bvar 0))
          (.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
            (.app (.bvar 3) (.bvar 0)))))) g)
        (.abs (.letPair (.app (copy2Comb r) (.bvar 0))
          (.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
            (.app g (.bvar 0))))) := by
      have hhead := StepBeta.of_beta1 (CongClosure.head (Beta1Head.beta1 hlc1 hg))
      have hopen : (Term.abs (.letPair (.app (copy2Comb r) (.bvar 0))
          (.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
            (.app (.bvar 3) (.bvar 0))))).openTm g =
          .abs (.letPair (.app (copy2Comb r) (.bvar 0))
            (.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
              (.app g (.bvar 0)))) := by
        simp [Term.openTmRec_of_lc (lc_copy2Comb r), Term.openTmRec_of_lc hlcRec,
          Term.openTmRec_of_lc hf]
      rw [hopen] at hhead; exact hhead
    have hlc2 := (CongClosure.lc (fun _ _ ↦ BetaHead.lc) h2).2
    have h3 : StepBeta
        (.app (.abs (.letPair (.app (copy2Comb r) (.bvar 0))
          (.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
            (.app g (.bvar 0))))) (valComb r (xs 0)))
        (.letPair (.app (copy2Comb r) (valComb r (xs 0)))
          (.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
            (.app g (.bvar 0)))) := by
      have hhead := StepBeta.of_beta1
        (CongClosure.head (Beta1Head.beta1 hlc2 (lc_valComb r (xs 0))))
      have hopen : (Term.letPair (.app (copy2Comb r) (.bvar 0))
          (.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
            (.app g (.bvar 0)))).openTm (valComb r (xs 0)) =
          .letPair (.app (copy2Comb r) (valComb r (xs 0)))
            (.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
              (.app g (.bvar 0))) := by
        simp [Term.openTm_of_lc (lc_copy2Comb r), Term.openTmRec_of_lc hlcRec,
          Term.openTmRec_of_lc hf, Term.openTmRec_of_lc hg]
      rw [hopen] at hhead; exact hhead
    have hlcw : (Term.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
        (.app g (.bvar 0))).LCAt 2 :=
      ⟨⟨Term.lcAt_mono hlcRec (Nat.zero_le 2),
        ⟨Term.lcAt_mono hf (Nat.zero_le 2), Term.lcAt_bvar_of_lt (by omega)⟩⟩,
       ⟨Term.lcAt_mono hg (Nat.zero_le 2), Term.lcAt_bvar_of_lt (by omega)⟩⟩
    have h4 := ReflTransGen.cong_letPairL (copy2Comb_beta r (xs 0)) hlcw
    have h5 : StepBeta
        (.letPair (.pair (valComb r (xs 0)) (valComb r (xs 0)))
          (.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
            (.app g (.bvar 0))))
        (.app (.app (pointwiseBinComb r op n) (.app f (valComb r (xs 0))))
          (.app g (valComb r (xs 0)))) := by
      have hhead := StepBeta.of_beta2 (CongClosure.head
        (Beta2Head.beta2 (lc_valComb r (xs 0)) (lc_valComb r (xs 0)) hlcw))
      have hopen : (Term.app (.app (pointwiseBinComb r op n) (.app f (.bvar 1)))
          (.app g (.bvar 0))).openPair (valComb r (xs 0)) (valComb r (xs 0)) =
          .app (.app (pointwiseBinComb r op n) (.app f (valComb r (xs 0))))
            (.app g (valComb r (xs 0))) := by
        simp [Term.openPair_of_lc hlcRec, Term.openPair_of_lc hf, Term.openPair_of_lc hg,
          Term.openTm_of_lc (lc_valComb r _)]
      rw [hopen] at hhead; exact hhead
    have hhead_steps : Relation.ReflTransGen StepBeta
        (.app (.app (.app (pointwiseBinComb r op (n + 1)) f) g) (valComb r (xs 0)))
        (.app (.app (pointwiseBinComb r op n) (.app f (valComb r (xs 0))))
          (.app g (valComb r (xs 0)))) :=
      (Relation.ReflTransGen.single
        (CongClosure.appL (CongClosure.appL h1 hg) (lc_valComb r _))).trans
        ((Relation.ReflTransGen.single (CongClosure.appL h2 (lc_valComb r _))).trans
          ((Relation.ReflTransGen.single h3).trans (h4.trans (Relation.ReflTransGen.single h5))))
    exact (beta_appList_left _ (lc_valArgs _) hhead_steps).trans
      (pointwiseBinComb_beta r hop n (fun i ↦ xs i.succ) ⟨hf, lc_valComb r _⟩ ⟨hg, lc_valComb r _⟩)

/-- Monomial combinator `&_n (C_{u_0}^v x_0) ... (C_{u_{n-1}}^v x_{n-1})` (`main.tex:367`),
returning `v` when every coordinate matches `u` and `0` otherwise. -/
@[expose] public def monomialComb (r : ℕ) [NeZero r] : (n : ℕ) → (Fin n → Fin r) → Fin r → Term
  | 0, _, v => valComb r v
  | n + 1, u, v =>
    .app (.app (prependOpComb (conj2Comb r) n) (literalComb r (u 0) v))
      (monomialComb r n (fun i ↦ u i.succ) v)

/-- `monomialComb r n u v` has type `U_{n, r}`. -/
public theorem hasType_monomialComb (r : ℕ) [NeZero r] :
    ∀ (n : ℕ) (u : Fin n → Fin r) (v : Fin r), HasType [] (monomialComb r n u v) (Ty.arrowType n r)
  | 0, _, v => hasType_valComb r v
  | n + 1, u, v =>
    HasTypeGen.app_closed_r
      (HasTypeGen.app_closed_r (hasType_prependOpComb (hasType_binaryComb r _) n)
        (hasType_literalComb r (u 0) v))
      (hasType_monomialComb r n (fun i ↦ u i.succ) v)

/-- `monomialComb r n u v` evaluates via `StepBeta1` to `v` if `xs = u` and `0` otherwise. -/
public theorem monomialComb_beta1 (r : ℕ) [NeZero r] :
    ∀ (n : ℕ) (u : Fin n → Fin r) (v : Fin r) (xs : Fin n → Fin r),
      Relation.ReflTransGen StepBeta1
        (Term.appList (monomialComb r n u v) (valArgs xs))
        (valComb r (if xs = u then v else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
  | 0, u, v, xs => by
    have hux : xs = u := funext fun i ↦ Fin.elim0 i
    simp only [monomialComb, valArgs, List.finRange_zero, List.map_nil, Term.appList_nil, hux,
      ↓reduceIte]
    exact Relation.ReflTransGen.refl
  | n + 1, u, v, xs => by
    have hxs_eq : xs = Fin.cons (xs 0) (fun i ↦ xs i.succ) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hxs_eq, valArgs_cons]
    simp only [monomialComb, Term.appList_cons]
    have hlen : (valArgs (fun i : Fin n ↦ xs i.succ)).length = n := by simp [valArgs]
    have h1 := prependOpComb_beta1 (op := conj2Comb r) (lc_binaryComb r _) n
      (valArgs fun i ↦ xs i.succ)
      (lc_unaryComb r (literalFn r (u 0) v))
      (hasType_monomialComb r n (fun i ↦ u i.succ) v).lc_term
      (lc_valComb r (xs 0))
      (lc_valArgs (fun i ↦ xs i.succ)) hlen
    have hlit := literalComb_beta1 r (u 0) v (xs 0)
    have hih := monomialComb_beta1 r n (fun i ↦ u i.succ) v (fun i ↦ xs i.succ)
    have hlc_arg2 : (Term.appList (monomialComb r n (fun i ↦ u i.succ) v)
        (valArgs fun i ↦ xs i.succ)).LC :=
      lc_appList (hasType_monomialComb r n _ v).lc_term (lc_valArgs _)
    have h2 : Relation.ReflTransGen StepBeta1
        (.app (.app (conj2Comb r) (.app (literalComb r (u 0) v) (valComb r (xs 0))))
          (Term.appList (monomialComb r n (fun i ↦ u i.succ) v) (valArgs fun i ↦ xs i.succ)))
        (.app (.app (conj2Comb r) (valComb r (literalFn r (u 0) v (xs 0))))
          (valComb r (if (fun i : Fin n ↦ xs i.succ) = (fun i : Fin n ↦ u i.succ) then v
            else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))) :=
      (ReflTransGen.cong_appL (ReflTransGen.cong_appR (lc_binaryComb r _) hlit) hlc_arg2).trans
        (ReflTransGen.cong_appR ⟨lc_binaryComb r _, lc_valComb r _⟩ hih)
    have h3 := binaryComb_beta1 r (fun x y : Fin r ↦ min x y)
      (literalFn r (u 0) v (xs 0))
      (if (fun i : Fin n ↦ xs i.succ) = (fun i : Fin n ↦ u i.succ) then v
        else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
    have hval_eq : min (literalFn r (u 0) v (xs 0))
        (if (fun i : Fin n ↦ xs i.succ) = (fun i : Fin n ↦ u i.succ) then v
          else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩) =
        if Fin.cons (xs 0) (fun i ↦ xs i.succ) = u then v
        else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ := by
      have hiff : Fin.cons (xs 0) (fun i ↦ xs i.succ) = u ↔
          xs 0 = u 0 ∧ (fun i : Fin n ↦ xs i.succ) = (fun i : Fin n ↦ u i.succ) := by
        constructor
        · intro heq
          refine ⟨by simpa using congrFun heq 0, funext fun i ↦ by simpa using congrFun heq i.succ⟩
        · rintro ⟨h0, hs⟩
          funext i
          refine Fin.cases ?_ ?_ i
          · simpa using h0
          · intro j; simpa using congrFun hs j
      by_cases h0 : xs 0 = u 0
      · by_cases hs : (fun i : Fin n ↦ xs i.succ) = (fun i : Fin n ↦ u i.succ)
        · have hall : Fin.cons (xs 0) (fun i ↦ xs i.succ) = u := hiff.mpr ⟨h0, hs⟩
          simp only [hall, ↓reduceIte]
          simp [h0, hs]
        · have hnot : Fin.cons (xs 0) (fun i ↦ xs i.succ) ≠ u := fun h ↦ hs (hiff.mp h).2
          simp only [hnot, ↓reduceIte]
          simp [h0, hs]
      · have hnot : Fin.cons (xs 0) (fun i ↦ xs i.succ) ≠ u := fun h ↦ h0 (hiff.mp h).1
        simp only [hnot, ↓reduceIte]
        simp [literalFn_ne r _ h0]
    rw [← hval_eq]
    exact h1.trans (h2.trans h3)

/-- Enumeration of all `r^n` tuples `Fin n → Fin r`. -/
@[expose] public def allTuples (r : ℕ) : (n : ℕ) → List (Fin n → Fin r)
  | 0 => [Fin.elim0]
  | n + 1 => (List.finRange r).flatMap fun a ↦ (allTuples r n).map fun xs ↦ Fin.cons a xs

/-- Every tuple `xs : Fin n → Fin r` appears in `allTuples r n`. -/
public theorem mem_allTuples (r : ℕ) : ∀ (n : ℕ) (xs : Fin n → Fin r), xs ∈ allTuples r n
  | 0, xs => by
    simp only [allTuples, List.mem_singleton]
    exact funext fun i ↦ Fin.elim0 i
  | n + 1, xs => by
    simp only [allTuples, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    refine ⟨xs 0, fun i ↦ xs i.succ, mem_allTuples r n _, ?_⟩
    ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

/-- `allTuples r n` is nonempty whenever `r ≥ 1`. -/
public theorem allTuples_ne_nil (r : ℕ) [NeZero r] (n : ℕ) : allTuples r n ≠ [] := by
  intro h
  have hmem := mem_allTuples r n (fun _ ↦ ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
  rw [h] at hmem
  cases hmem

/-- Disjunction-folding of a nonempty list of `n`-ary combinators via `pointwiseBinComb`. -/
@[expose] public def disjCircuitList (r : ℕ) [NeZero r] (n : ℕ) : Term → List Term → Term
  | acc, [] => acc
  | acc, t :: ts =>
    disjCircuitList r n (.app (.app (pointwiseBinComb r (disj2Comb r) n) acc) t) ts

private theorem hasType_disjCircuitList (r : ℕ) [NeZero r] (n : ℕ) :
    ∀ (ts : List Term) {acc : Term}, HasType [] acc (Ty.arrowType n r) →
      (∀ t ∈ ts, HasType [] t (Ty.arrowType n r)) →
      HasType [] (disjCircuitList r n acc ts) (Ty.arrowType n r)
  | [], _, hacc, _ => hacc
  | t :: ts, _, hacc, hts =>
    hasType_disjCircuitList r n ts
      (HasTypeGen.app_closed_r
        (HasTypeGen.app_closed_r (hasType_pointwiseBinComb r (hasType_binaryComb r _) n) hacc)
        (hts t List.mem_cons_self))
      (fun u hu ↦ hts u (List.mem_cons_of_mem _ hu))

private theorem disjCircuitList_beta (r : ℕ) [NeZero r] (n : ℕ) (xs : Fin n → Fin r) :
    ∀ (us : List (Fin n → Fin r)) (f : (Fin n → Fin r) → Fin r) {acc : Term} {v₀ : Fin r},
      acc.LC →
      Relation.ReflTransGen StepBeta (Term.appList acc (valArgs xs)) (valComb r v₀) →
      Relation.ReflTransGen StepBeta
        (Term.appList (disjCircuitList r n acc (us.map fun u ↦ monomialComb r n u (f u)))
          (valArgs xs))
        (valComb r (us.foldl (fun accV u ↦
          max accV (if xs = u then f u else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) v₀))
  | [], _, _, _, _, hacc => hacc
  | u :: us, f, acc, v₀, hacc_lc, hacc => by
    simp only [List.map_cons, disjCircuitList, List.foldl_cons]
    have hmon_lc : (monomialComb r n u (f u)).LC := (hasType_monomialComb r n u (f u)).lc_term
    have hstep1 := pointwiseBinComb_beta r (op := disj2Comb r) (lc_binaryComb r _) n xs hacc_lc
      hmon_lc
    have hmon_red := ReflTransGen.beta_of_beta1 (monomialComb_beta1 r n u (f u) xs)
    have hstep2 : Relation.ReflTransGen StepBeta
        (.app (.app (disj2Comb r) (Term.appList acc (valArgs xs)))
          (Term.appList (monomialComb r n u (f u)) (valArgs xs)))
        (.app (.app (disj2Comb r) (valComb r v₀))
          (valComb r (if xs = u then f u else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))) :=
      (ReflTransGen.cong_appL (ReflTransGen.cong_appR (lc_binaryComb r _) hacc)
        (lc_appList hmon_lc (lc_valArgs xs))).trans
        (ReflTransGen.cong_appR (show (Term.app (disj2Comb r) (valComb r v₀)).LC from
          ⟨lc_binaryComb r _, lc_valComb r v₀⟩) hmon_red)
    have hstep3 := ReflTransGen.beta_of_beta1
      (binaryComb_beta1 r (fun x y : Fin r ↦ max x y) v₀
        (if xs = u then f u else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
    have hnew_lc : (Term.app (.app (pointwiseBinComb r (disj2Comb r) n) acc)
        (monomialComb r n u (f u))).LC :=
      ⟨⟨lc_pointwiseBinComb r (lc_binaryComb r _) n, hacc_lc⟩, hmon_lc⟩
    exact disjCircuitList_beta r n xs us f hnew_lc (hstep1.trans (hstep2.trans hstep3))

/-- Main Theorem 1 combinator (Section 3.1, `main.tex:359-373`): Epstein-DNF circuit-style
linear lambda combinator representing an arbitrary `f : (Fin n → Fin r) → Fin r`. -/
@[expose] public def circuitComb (n r : ℕ) [NeZero r] (f : (Fin n → Fin r) → Fin r) : Term :=
  match allTuples r n with
  | [] => valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩
  | u₀ :: us =>
    disjCircuitList r n (monomialComb r n u₀ (f u₀)) (us.map fun u ↦ monomialComb r n u (f u))

/-- Main Theorem 1 (typing): `circuitComb n r f` has type `U_{n, r}` (`main.tex:371`). -/
public theorem hasType_circuitComb (n r : ℕ) [NeZero r] (f : (Fin n → Fin r) → Fin r) :
    HasType [] (circuitComb n r f) (Ty.arrowType n r) := by
  unfold circuitComb
  cases h : allTuples r n with
  | nil => exact False.elim (allTuples_ne_nil r n h)
  | cons u₀ us =>
    refine hasType_disjCircuitList r n _ (hasType_monomialComb r n u₀ (f u₀)) ?_
    intro t ht
    simp only [List.mem_map] at ht
    rcases ht with ⟨u, _, rfl⟩
    exact hasType_monomialComb r n u (f u)

/-- Main Theorem 1 (soundness, Section 3.1, `main.tex:359-373`): `circuitComb n r f` faithfully
represents EVERY `n`-ary `r`-valued function `f` using only `StepBeta` (`β₁, β₂`). -/
public theorem circuitComb_represents (n r : ℕ) [NeZero r] (f : (Fin n → Fin r) → Fin r)
    (xs : Fin n → Fin r) :
    Relation.ReflTransGen StepBeta
      (Term.appList (circuitComb n r f) (valArgs xs)) (valComb r (f xs)) := by
  unfold circuitComb
  cases hall : allTuples r n with
  | nil => exact False.elim (allTuples_ne_nil r n hall)
  | cons u₀ us =>
    have hacc := ReflTransGen.beta_of_beta1 (monomialComb_beta1 r n u₀ (f u₀) xs)
    have hred := disjCircuitList_beta r n xs us f (hasType_monomialComb r n u₀ (f u₀)).lc_term hacc
    let z0 : Fin r := ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩
    have hz0_le : ∀ a : Fin r, z0 ≤ a := fun a ↦ Nat.zero_le a.val
    have hfold_spec : ∀ (l : List (Fin n → Fin r)) (v : Fin r),
        (v = f xs ∨ v = z0) →
        l.foldl (fun accV u ↦ max accV (if xs = u then f u else z0)) v =
          if xs ∈ l ∨ v = f xs then f xs else z0 := by
      intro l
      induction l with
      | nil =>
        intro v hv
        rcases hv with rfl | rfl
        · simp
        · by_cases h0 : z0 = f xs
          · simp [h0]
          · simp [h0]
      | cons u l ih =>
        intro v hv
        simp only [List.foldl_cons, List.mem_cons]
        have hstep_val :
            max v (if xs = u then f u else z0) =
              if xs = u ∨ v = f xs then f xs else z0 := by
          rcases hv with rfl | rfl
          · by_cases hxu : xs = u
            · subst hxu; simp
            · simp only [hxu, ↓reduceIte, or_true, max_eq_left (hz0_le (f xs))]
          · by_cases hxu : xs = u
            · subst hxu; simp only [↓reduceIte, true_or, max_eq_right (hz0_le (f xs))]
            · by_cases h0 : z0 = f xs
              · simp [hxu, h0]
              · simp [hxu, h0]
        rw [hstep_val]
        have hnext : (if xs = u ∨ v = f xs then f xs else z0) = f xs ∨
            (if xs = u ∨ v = f xs then f xs else z0) = z0 := by
          split <;> simp
        rw [ih _ hnext]
        by_cases h1 : xs = u ∨ v = f xs
        · rcases h1 with rfl | rfl <;> simp
        · rcases not_or.mp h1 with ⟨h1a, h1b⟩
          simp only [h1a, h1b, or_self, ↓reduceIte, false_or]
          by_cases h0 : z0 = f xs
          · simp [h0]
          · simp [h0]
    have hv₀_ok : (if xs = u₀ then f u₀ else z0) = f xs ∨
        (if xs = u₀ then f u₀ else z0) = z0 := by
      by_cases h : xs = u₀
      · subst h; simp
      · simp [h]
    change Relation.ReflTransGen StepBeta _
      (valComb r (us.foldl (fun accV u ↦ max accV (if xs = u then f u else z0))
        (if xs = u₀ then f u₀ else z0))) at hred
    rw [hfold_spec us _ hv₀_ok] at hred
    have hmem : xs ∈ u₀ :: us := hall ▸ mem_allTuples r n xs
    have hcond : xs ∈ us ∨ (if xs = u₀ then f u₀ else z0) = f xs := by
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact Or.inr (by simp)
      · exact Or.inl hm
    simpa [hcond] using hred

/-! ### Section 3.2: Constant `const_{n,c}` and projection `proj_{n,i}` (`main.tex:377-406`) -/

/-- `n`-variable constant combinator `const_{n,c}` (`main.tex:384-389`):
`fun const_{n,c} h_1 ... h_n = (h_1 I...I) (... (h_n I...I v_c) ...)`. -/
@[expose] public def constNComb (r n : ℕ) (c : Fin r) : Term :=
  Term.absN n
    (composeChain
      ((List.finRange n).map fun k ↦ Term.appList (.bvar (n - 1 - k.val)) (List.replicate r idComb))
      (valComb r c))

/-- `constNComb r n c` is pure lambda (pair-free). -/
public theorem isPureLambda_constNComb (r n : ℕ) (c : Fin r) :
    (constNComb r n c).IsPureLambda := by
  refine Term.isPureLambda_absN (isPureLambda_composeChain ?_ (isPureLambda_valComb r c))
  intro s hs
  simp only [List.mem_map] at hs
  rcases hs with ⟨_, _, rfl⟩
  refine Term.isPureLambda_appList trivial fun u hu ↦ ?_
  rw [(List.mem_replicate.mp hu).2]; trivial

/-- `constNComb r n c` is locally closed. -/
public theorem lc_constNComb (r n : ℕ) (c : Fin r) : (constNComb r n c).LC := by
  apply lcAt_absN
  rw [Nat.zero_add]
  refine lcAt_composeChain ?_ (Term.lcAt_mono (lc_valComb r c) (Nat.zero_le n))
  intro s hs
  simp only [List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  refine lcAt_appList (Term.lcAt_bvar_of_lt (by omega)) fun u hu ↦ ?_
  rw [(List.mem_replicate.mp hu).2]
  exact Term.lcAt_mono lc_idComb (Nat.zero_le n)

/-- `constNComb r n c` has type `U_{n, r}` (`main.tex:379`). -/
public theorem hasType_constNComb (r n : ℕ) (c : Fin r) :
    HasType [] (constNComb r n c) (Ty.arrowType n r) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  have hty_eq : ∀ m : ℕ, Ty.arrowType m r = arrowList (List.replicate m (Ty.baseType r))
      (Ty.baseType r) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [Ty.arrowType_succ, List.replicate_succ, arrowList_cons, ih]
  rw [hty_eq n]
  have hlen_ty : (List.replicate n (Ty.baseType r)).length = n := by simp
  have habs_eq : constNComb r n c =
      Term.absN (List.replicate n (Ty.baseType r)).length
        (composeChain
          ((List.finRange n).map fun k ↦
            Term.appList (.bvar (n - 1 - k.val)) (List.replicate r idComb))
          (valComb r c)) := by
    rw [constNComb, hlen_ty]
  rw [habs_eq]
  refine hasTypeGen_absN ∅ _ (fun A hA ↦ (List.mem_replicate.mp hA).2 ▸ hlcT) ?_
  intro xs hlen hnd _
  rw [hlen_ty] at hlen
  have hss_lc : ∀ s ∈ xs.map Term.fvar, s.LC := by
    intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
  have hopen : openListDesc (xs.map Term.fvar)
      (composeChain
        ((List.finRange n).map fun k ↦
          Term.appList (.bvar (n - 1 - k.val)) (List.replicate r idComb))
        (valComb r c)) =
      composeChain (xs.map fun h ↦ Term.appList (.fvar h) (List.replicate r idComb))
        (valComb r c) := by
    simp only [openListDesc_composeChain, openListDesc_of_lc _ (lc_valComb r c), List.map_map]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro k hk₁ hk₂
    simp only [List.length_map, List.length_finRange] at hk₁
    simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange,
      openListDesc_appList, openListDesc_replicate_id']
    rw [openListDesc_bvar_lt hss_lc (by simp [hlen]; omega)]
    simp only [List.getElem_map, List.length_map, hlen]
    congr 3; simp only [Fin.val_cast]; omega
  rw [hopen]
  have hchain : ∀ (vs : List ℕ), vs.Nodup →
      HasType (vs.map fun h ↦ (h, Ty.baseType r))
        (composeChain (vs.map fun h ↦ Term.appList (.fvar h) (List.replicate r idComb))
          (valComb r c))
        (Ty.baseType r) := by
    intro vs hnd_vs
    induction vs with
    | nil => exact hasType_valComb r c
    | cons v vs ih =>
      rw [List.nodup_cons] at hnd_vs
      have hv_inst : HasType [(v, Ty.baseType r)] (.fvar v)
          (Ty.iterArr (List.replicate r idComb).length (.arr (Ty.baseType r) (Ty.baseType r))
            (.arr (Ty.baseType r) (Ty.baseType r))) := by
        have h1 := HasTypeGen.id (mono := false) (x := v) (A := Ty.baseType r) hlcT
        simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
          HasTypeGen.allInst h1 (B := Ty.baseType r) hlcT (by simp)
      have hv_ids : HasType [(v, Ty.baseType r)]
          (Term.appList (.fvar v) (List.replicate r idComb))
          (.arr (Ty.baseType r) (Ty.baseType r)) := by
        refine hasTypeGen_appList_closed (A := .arr (Ty.baseType r) (Ty.baseType r)) hv_inst ?_
        intro s hs; rw [(List.mem_replicate.mp hs).2]; exact hasType_idComb_inst hlcT
      refine HasTypeGen.app hv_ids (ih hnd_vs.2) ?_
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_left, Finset.disjoint_empty_left,
        and_true, ctxDom_map_pair, List.mem_toFinset]
      exact hnd_vs.1
  have hzip : xs.zip (List.replicate n (Ty.baseType r)) = xs.map fun h ↦ (h, Ty.baseType r) := by
    rw [← hlen, zip_replicate_eq]
  rw [hzip, List.append_nil]
  exact (hchain xs hnd).perm (List.reverse_perm _).symm

/-- `constNComb r n c` applied to any `n` base values reduces to `valComb r c` via `StepBeta1`
(`main.tex:381-389`). -/
public theorem constNComb_beta1 (r n : ℕ) (c : Fin r) (xs : Fin n → Fin r) :
    Relation.ReflTransGen StepBeta1
      (Term.appList (constNComb r n c) (valArgs xs)) (valComb r c) := by
  have hlen : (valArgs xs).length = n := by simp [valArgs]
  have hlc_body : (composeChain
      ((List.finRange n).map fun k ↦ Term.appList (.bvar (n - 1 - k.val)) (List.replicate r idComb))
      (valComb r c)).LCAt n := by
    refine lcAt_composeChain ?_ (Term.lcAt_mono (lc_valComb r c) (Nat.zero_le n))
    intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨k, _, rfl⟩
    refine lcAt_appList (Term.lcAt_bvar_of_lt (by omega)) fun u hu ↦ ?_
    rw [(List.mem_replicate.mp hu).2]; exact Term.lcAt_mono lc_idComb (Nat.zero_le n)
  have h1 := (absN_appList_steps hlen hlc_body (lc_valArgs xs)).reflTransGen
  have hopen : openListDesc (valArgs xs)
      (composeChain
        ((List.finRange n).map fun k ↦
          Term.appList (.bvar (n - 1 - k.val)) (List.replicate r idComb))
        (valComb r c)) =
      composeChain ((List.finRange n).map fun k ↦
        Term.appList (valComb r (xs k)) (List.replicate r idComb)) (valComb r c) := by
    simp only [openListDesc_composeChain, openListDesc_of_lc _ (lc_valComb r c), List.map_map]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk₁ hk₂
    simp only [List.length_map, List.length_finRange] at hk₁
    simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange,
      openListDesc_appList, openListDesc_replicate_id']
    rw [openListDesc_bvar_lt (lc_valArgs xs) (by simp [hlen]; omega)]
    simp only [valArgs, List.getElem_map, List.length_map, List.length_finRange,
      List.getElem_finRange]
    congr 3; ext; simp only [Fin.val_cast]; omega
  rw [hopen] at h1
  have hchain : ∀ (vs : List (Fin r)),
      Relation.ReflTransGen StepBeta1
        (composeChain (vs.map fun v ↦ Term.appList (valComb r v) (List.replicate r idComb))
          (valComb r c))
        (valComb r c) := by
    intro vs
    induction vs with
    | nil => exact Relation.ReflTransGen.refl
    | cons v vs ih =>
      have hlc_v : (Term.appList (valComb r v) (List.replicate r idComb)).LC :=
        lc_appList (lc_valComb r v) fun u hu ↦ by rw [(List.mem_replicate.mp hu).2]; exact lc_idComb
      exact (ReflTransGen.cong_appR hlc_v ih).trans
        (valComb_id_steps r v (lc_valComb r c)).reflTransGen
  have hmap : ((List.finRange n).map fun k ↦ Term.appList (valComb r (xs k))
      (List.replicate r idComb)) =
      ((List.finRange n).map xs).map fun v ↦
        Term.appList (valComb r v) (List.replicate r idComb) := by
    simp [List.map_map, Function.comp_def]
  rw [hmap] at h1
  exact h1.trans (hchain _)

/-- `n`-variable `i`-th projection combinator `proj_{n,i}` (`main.tex:397-405`). -/
@[expose] public def projNComb (r n : ℕ) (i : Fin n) : Term :=
  Term.absN n
    (composeChain
      (((List.finRange n).filter (· ≠ i)).map fun k ↦
        Term.appList (.bvar (n - 1 - k.val)) (List.replicate r idComb))
      (.bvar (n - 1 - i.val)))

/-- `projNComb r n i` is pure lambda (pair-free). -/
public theorem isPureLambda_projNComb (r n : ℕ) (i : Fin n) :
    (projNComb r n i).IsPureLambda := by
  refine Term.isPureLambda_absN (isPureLambda_composeChain ?_ trivial)
  intro s hs
  simp only [List.mem_map] at hs
  rcases hs with ⟨_, _, rfl⟩
  refine Term.isPureLambda_appList trivial fun u hu ↦ ?_
  rw [(List.mem_replicate.mp hu).2]; trivial

/-- `projNComb r n i` is locally closed. -/
public theorem lc_projNComb (r n : ℕ) (i : Fin n) : (projNComb r n i).LC := by
  apply lcAt_absN
  rw [Nat.zero_add]
  refine lcAt_composeChain ?_ (Term.lcAt_bvar_of_lt (by omega))
  intro s hs
  simp only [List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  refine lcAt_appList (Term.lcAt_bvar_of_lt (by omega)) fun u hu ↦ ?_
  rw [(List.mem_replicate.mp hu).2]
  exact Term.lcAt_mono lc_idComb (Nat.zero_le n)

/-- `projNComb r n i` has type `U_{n, r}` (`main.tex:392`). -/
public theorem hasType_projNComb (r n : ℕ) (i : Fin n) :
    HasType [] (projNComb r n i) (Ty.arrowType n r) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  have hty_eq : ∀ m : ℕ, Ty.arrowType m r = arrowList (List.replicate m (Ty.baseType r))
      (Ty.baseType r) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [Ty.arrowType_succ, List.replicate_succ, arrowList_cons, ih]
  rw [hty_eq n]
  have hlen_ty : (List.replicate n (Ty.baseType r)).length = n := by simp
  have habs_eq : projNComb r n i =
      Term.absN (List.replicate n (Ty.baseType r)).length
        (composeChain
          (((List.finRange n).filter (· ≠ i)).map fun k ↦
            Term.appList (.bvar (n - 1 - k.val)) (List.replicate r idComb))
          (.bvar (n - 1 - i.val))) := by
    rw [projNComb, hlen_ty]
  rw [habs_eq]
  refine hasTypeGen_absN ∅ _ (fun A hA ↦ (List.mem_replicate.mp hA).2 ▸ hlcT) ?_
  intro xs hlen hnd _
  rw [hlen_ty] at hlen
  have hss_lc : ∀ s ∈ xs.map Term.fvar, s.LC := by
    intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
  let otherIdxs : List (Fin n) := (List.finRange n).filter (· ≠ i)
  let otherVars : List ℕ := otherIdxs.map fun k ↦ xs[k.val]'(by omega)
  let targetVar : ℕ := xs[i.val]'(by omega)
  have hopen : openListDesc (xs.map Term.fvar)
      (composeChain
        (otherIdxs.map fun k ↦ Term.appList (.bvar (n - 1 - k.val)) (List.replicate r idComb))
        (.bvar (n - 1 - i.val))) =
      composeChain (otherVars.map fun h ↦ Term.appList (.fvar h) (List.replicate r idComb))
        (.fvar targetVar) := by
    simp only [openListDesc_composeChain, List.map_map]
    have hti : openListDesc (xs.map Term.fvar) (.bvar (n - 1 - i.val)) = .fvar targetVar := by
      rw [openListDesc_bvar_lt hss_lc (by simp [hlen]; omega)]
      simp only [List.getElem_map, List.length_map, hlen, targetVar]
      congr 2; omega
    rw [hti]
    congr 1
    apply List.ext_getElem (by simp [otherVars])
    intro k hk₁ hk₂
    simp only [List.getElem_map, Function.comp_apply, otherVars, openListDesc_appList,
      openListDesc_replicate_id']
    rw [openListDesc_bvar_lt hss_lc (by simp [hlen]; omega)]
    simp only [List.getElem_map, List.length_map, hlen]
    have hlt : (otherIdxs[k]'(by simpa [otherVars] using hk₂)).val < n :=
      (otherIdxs[k]'(by simpa [otherVars] using hk₂)).isLt
    congr 3; omega
  rw [hopen]
  have hperm_fin : (otherIdxs ++ [i]).Perm (List.finRange n) := by
    have hnd_other : otherIdxs.Nodup := (List.nodup_finRange n).filter _
    have hi_not : i ∉ otherIdxs := by simp [otherIdxs]
    have hnd_lhs : (otherIdxs ++ [i]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd_other, List.nodup_singleton i, fun a ha b hb heq ↦
        hi_not ((List.mem_singleton.mp hb ▸ heq) ▸ ha)⟩
    rw [List.perm_ext_iff_of_nodup hnd_lhs (List.nodup_finRange n)]
    intro k
    simp only [List.mem_append, List.mem_singleton, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, otherIdxs, iff_true]
    exact em' (k = i)
  have hmap_xs : (List.finRange n).map (fun k : Fin n ↦ xs[k.val]'(by omega)) = xs := by
    apply List.ext_getElem (by simp [hlen])
    intro k _ _; simp
  have hperm_vars : (otherVars ++ [targetVar]).Perm xs := by
    have h1 := hperm_fin.map (fun k : Fin n ↦ xs[k.val]'(by omega))
    simpa [List.map_append, otherVars, targetVar, hmap_xs] using h1
  have hnd_vars : (otherVars ++ [targetVar]).Nodup := hperm_vars.nodup_iff.mpr hnd
  rw [List.nodup_append] at hnd_vars
  have hchain : ∀ (vs : List ℕ), vs.Nodup → targetVar ∉ vs →
      HasType (vs.map (fun h ↦ (h, Ty.baseType r)) ++ [(targetVar, Ty.baseType r)])
        (composeChain (vs.map fun h ↦ Term.appList (.fvar h) (List.replicate r idComb))
          (.fvar targetVar))
        (Ty.baseType r) := by
    intro vs hnd_vs hnot_t
    induction vs with
    | nil => exact HasTypeGen.id hlcT
    | cons v vs ih =>
      rw [List.nodup_cons] at hnd_vs
      have hv_ne_t : v ≠ targetVar := fun heq ↦ hnot_t (heq ▸ List.mem_cons_self)
      have hv_inst : HasType [(v, Ty.baseType r)] (.fvar v)
          (Ty.iterArr (List.replicate r idComb).length (.arr (Ty.baseType r) (Ty.baseType r))
            (.arr (Ty.baseType r) (Ty.baseType r))) := by
        have h1 := HasTypeGen.id (mono := false) (x := v) (A := Ty.baseType r) hlcT
        simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
          HasTypeGen.allInst h1 (B := Ty.baseType r) hlcT (by simp)
      have hv_ids : HasType [(v, Ty.baseType r)]
          (Term.appList (.fvar v) (List.replicate r idComb))
          (.arr (Ty.baseType r) (Ty.baseType r)) := by
        refine hasTypeGen_appList_closed (A := .arr (Ty.baseType r) (Ty.baseType r)) hv_inst ?_
        intro s hs; rw [(List.mem_replicate.mp hs).2]; exact hasType_idComb_inst hlcT
      change HasType ([(v, Ty.baseType r)] ++
        (vs.map (fun h ↦ (h, Ty.baseType r)) ++ [(targetVar, Ty.baseType r)])) _ _
      refine HasTypeGen.app hv_ids (ih hnd_vs.2 fun hm ↦ hnot_t (List.mem_cons_of_mem _ hm)) ?_
      simp only [ctxDom_append, ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_left,
        Finset.disjoint_empty_left, and_true, Finset.mem_union, Finset.mem_insert,
        Finset.notMem_empty, or_false, not_or, ctxDom_map_pair, List.mem_toFinset]
      exact ⟨hnd_vs.1, hv_ne_t⟩
  have hnot_target : targetVar ∉ otherVars := fun hm ↦
    hnd_vars.2.2 targetVar hm targetVar (List.mem_singleton_self targetVar) rfl
  have hder := hchain otherVars hnd_vars.1 hnot_target
  have hzip : xs.zip (List.replicate n (Ty.baseType r)) = xs.map fun h ↦ (h, Ty.baseType r) := by
    rw [← hlen, zip_replicate_eq]
  rw [hzip, List.append_nil]
  have hctx_perm : (otherVars.map (fun h ↦ (h, Ty.baseType r)) ++ [(targetVar, Ty.baseType r)]).Perm
      (xs.map fun h ↦ (h, Ty.baseType r)).reverse := by
    have h1 : (otherVars.map (fun h ↦ (h, Ty.baseType r)) ++ [(targetVar, Ty.baseType r)]) =
        (otherVars ++ [targetVar]).map (fun h ↦ (h, Ty.baseType r)) := by simp
    rw [h1]
    exact (hperm_vars.map _).trans (List.reverse_perm _).symm
  exact hder.perm hctx_perm

/-- `projNComb r n i` applied to `v_{xs 0} ... v_{xs (n-1)}` reduces via `StepBeta1` to
`valComb r (xs i)` (`main.tex:394-405`). -/
public theorem projNComb_beta1 (r n : ℕ) (i : Fin n) (xs : Fin n → Fin r) :
    Relation.ReflTransGen StepBeta1
      (Term.appList (projNComb r n i) (valArgs xs)) (valComb r (xs i)) := by
  have hlen : (valArgs xs).length = n := by simp [valArgs]
  have hlc_body : (composeChain
      (((List.finRange n).filter (· ≠ i)).map fun k ↦
        Term.appList (.bvar (n - 1 - k.val)) (List.replicate r idComb))
      (.bvar (n - 1 - i.val))).LCAt n := by
    refine lcAt_composeChain ?_ (Term.lcAt_bvar_of_lt (by omega))
    intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨k, _, rfl⟩
    refine lcAt_appList (Term.lcAt_bvar_of_lt (by omega)) fun u hu ↦ ?_
    rw [(List.mem_replicate.mp hu).2]; exact Term.lcAt_mono lc_idComb (Nat.zero_le n)
  have h1 := (absN_appList_steps hlen hlc_body (lc_valArgs xs)).reflTransGen
  have hopen : openListDesc (valArgs xs)
      (composeChain
        (((List.finRange n).filter (· ≠ i)).map fun k ↦
          Term.appList (.bvar (n - 1 - k.val)) (List.replicate r idComb))
        (.bvar (n - 1 - i.val))) =
      composeChain (((List.finRange n).filter (· ≠ i)).map fun k ↦
        Term.appList (valComb r (xs k)) (List.replicate r idComb)) (valComb r (xs i)) := by
    simp only [openListDesc_composeChain, List.map_map]
    have hti : openListDesc (valArgs xs) (.bvar (n - 1 - i.val)) = valComb r (xs i) := by
      rw [openListDesc_bvar_lt (lc_valArgs xs) (by simp [hlen]; omega)]
      simp only [valArgs, List.getElem_map, List.length_map, List.length_finRange,
        List.getElem_finRange]
      congr 2; ext; simp only [Fin.val_cast]; omega
    rw [hti]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk₁ hk₂
    simp only [List.getElem_map, Function.comp_apply, openListDesc_appList,
      openListDesc_replicate_id']
    rw [openListDesc_bvar_lt (lc_valArgs xs) (by simp [hlen]; omega)]
    simp only [valArgs, List.getElem_map, List.length_map, List.length_finRange,
      List.getElem_finRange]
    have hlt := (((List.finRange n).filter (· ≠ i))[k]'(by simpa using hk₂)).isLt
    congr 3; ext; simp only [Fin.val_cast]; omega
  rw [hopen] at h1
  have hchain : ∀ (vs : List (Fin r)),
      Relation.ReflTransGen StepBeta1
        (composeChain (vs.map fun v ↦ Term.appList (valComb r v) (List.replicate r idComb))
          (valComb r (xs i)))
        (valComb r (xs i)) := by
    intro vs
    induction vs with
    | nil => exact Relation.ReflTransGen.refl
    | cons v vs ih =>
      have hlc_v : (Term.appList (valComb r v) (List.replicate r idComb)).LC :=
        lc_appList (lc_valComb r v) fun u hu ↦ by rw [(List.mem_replicate.mp hu).2]; exact lc_idComb
      exact (ReflTransGen.cong_appR hlc_v ih).trans
        (valComb_id_steps r v (lc_valComb r (xs i))).reflTransGen
  have hmap : (((List.finRange n).filter (· ≠ i)).map fun k ↦
      Term.appList (valComb r (xs k)) (List.replicate r idComb)) =
      (((List.finRange n).filter (· ≠ i)).map xs).map fun v ↦
        Term.appList (valComb r v) (List.replicate r idComb) := by
    simp [List.map_map, Function.comp_def]
  rw [hmap] at h1
  exact h1.trans (hchain _)

end Papers.arxiv_2603_25337
