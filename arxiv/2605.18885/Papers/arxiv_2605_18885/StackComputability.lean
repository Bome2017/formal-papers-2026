module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack is a
Minimal Sufficient Statistic for Rate-Independent Functionals: A Kolmogorov Complexity
Characterisation", arXiv:2605.18885 (v1), https://arxiv.org/abs/2605.18885v1.
Original paper copyright (c) 2026 Piotr Frydrych, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import Papers.arxiv_2605_18885.StackInvariants

/-!
# Stack Computability, Discrete Time-Reparameterization, and Functional Classes

This module proves computability and time-reparameterization invariance of `extremumStack` and
formalizes the classes $\mathcal{R}$ and $\mathcal{R}_{\mathbb{Q}}$ (`arXiv:2605.18885v1`,
Sections 2.2–2.3):

- **Primitive recursiveness and computability**: `primrec_runStack`, `primrec_extremumStack`,
  `computable_extremumStack`, `primrec_canonGridSeq`, and `computable_canonGridSeq`.
- **Discrete time-reparameterization and stuttering invariance**:
  rigidity of order-automorphisms on `Fin (n + 1)` (`orderIso_fin_eq_refl`), stuttering invariance
  (`extremumStack_stutter`, `extremumStack_stutter_mid`), and invariance under arbitrary monotone
  surjections (`runStack_comp_monotone_surjective`, `extremumStackFin_comp_monotone_surjective`).
- **Rate-independent functionals**: `IsRateIndependent`,
  `IsComputableRealFunctional`, `IsInClassR`, `IsInClassRRat`, and exact equivalence with
  `Computability.cauchyRepReal` (`isComputableRealFunctional_iff_cauchyRepReal`).

## Main declarations

- `Papers.arxiv_2605_18885.primrec_runStack`, `Papers.arxiv_2605_18885.primrec_extremumStack`,
  `Papers.arxiv_2605_18885.computable_extremumStack`,
  `Papers.arxiv_2605_18885.primrec_canonGridSeq`,
  `Papers.arxiv_2605_18885.computable_canonGridSeq`.
- `Papers.arxiv_2605_18885.orderIso_fin_eq_refl`,
  `Papers.arxiv_2605_18885.extremumStack_stutter`,
  `Papers.arxiv_2605_18885.extremumStack_stutter_mid`,
  `Papers.arxiv_2605_18885.runStack_comp_monotone_surjective`,
  `Papers.arxiv_2605_18885.extremumStackFin_comp_monotone_surjective`.
- `Papers.arxiv_2605_18885.IsRateIndependent`,
  `Papers.arxiv_2605_18885.IsComputableRealFunctional`, `Papers.arxiv_2605_18885.IsInClassR`,
  `Papers.arxiv_2605_18885.IsInClassRRat`,
  `Papers.arxiv_2605_18885.isComputableRealFunctional_iff_cauchyRepReal`.

## Source correspondence

- `preisach_letter_preprint.tex` (`arXiv:2605.18885v1`):
  `\label{def:ri}`, `\label{alg:stack}`.
-/

public section

namespace Papers.arxiv_2605_18885

/-! ### Primitive Recursiveness and Computability of the Stack Automaton -/

section StackComputability

private def popWhileMinAux {L : ℕ} (m : GridPoint L) :
    List (GridPoint L × GridPoint L) → Option (GridPoint L) × List (GridPoint L × GridPoint L)
  | [] => (none, [])
  | (M', m') :: rest =>
    if m ≤ m' then
      let r := popWhileMinAux m rest
      (some (r.1.getD M'), r.2)
    else
      (none, (M', m') :: rest)

private lemma popWhileMin_eq_aux {L : ℕ} (M m : GridPoint L)
    (s : List (GridPoint L × GridPoint L)) :
    popWhileMin M m s = let r := popWhileMinAux m s; (r.1.getD M, r.2) := by
  induction s generalizing M with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨M', m'⟩
    rw [popWhileMin_cons]
    dsimp only [popWhileMinAux]
    split_ifs with h
    · rw [ih M']; rfl
    · rfl

/-- Extracting the integer numerator `x.index.1` of `x : GridPoint L` is primitive recursive. -/
lemma primrec_gridPoint_val (L : ℕ) : Primrec (fun x : GridPoint L ↦ x.index.1) :=
  Primrec.fin_val.comp
    ((Primrec.encode_iff (f := gridPointEquivFin L)).mp
      (Primrec.encode : Primrec (Encodable.encode : GridPoint L → ℕ)))

/-- Order comparison `(· ≤ ·)` on `GridPoint L` is primitive recursive. -/
lemma primrecRel_gridPoint_le (L : ℕ) :
    PrimrecRel ((· ≤ ·) : GridPoint L → GridPoint L → Prop) :=
  Primrec.nat_le.comp
    ((primrec_gridPoint_val L).comp Primrec.fst)
    ((primrec_gridPoint_val L).comp Primrec.snd)

/-- Strict order comparison `(· < ·)` on `GridPoint L` is primitive recursive. -/
lemma primrecRel_gridPoint_lt (L : ℕ) :
    PrimrecRel ((· < ·) : GridPoint L → GridPoint L → Prop) :=
  Primrec.nat_lt.comp
    ((primrec_gridPoint_val L).comp Primrec.fst)
    ((primrec_gridPoint_val L).comp Primrec.snd)

/-- `popWhileMax` on `GridPoint L` is primitive recursive. -/
lemma primrec_popWhileMax (L : ℕ) : Primrec₂ (popWhileMax (L := L)) := by
  refine Primrec₂.mk ?_
  have hstep : Primrec₂ (fun (p : GridPoint L × List (GridPoint L × GridPoint L))
      (q : (GridPoint L × GridPoint L) ×
        List (GridPoint L × GridPoint L) × List (GridPoint L × GridPoint L)) ↦
      if q.1.1 ≤ p.1 then q.2.2 else q.1 :: q.2.1) :=
    Primrec₂.mk (Primrec.ite
      ((primrecRel_gridPoint_le L).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  refine (Primrec.list_rec Primrec.snd
    (Primrec.const ([] : List (GridPoint L × GridPoint L))) hstep).of_eq fun p ↦ ?_
  rcases p with ⟨M, s⟩
  induction s with
  | nil => rfl
  | cons q rest ih => rcases q with ⟨M', m'⟩; rw [popWhileMax_cons]; dsimp only at ih ⊢; rw [ih]

/-- `popWhileMin` on `GridPoint L` is primitive recursive in `((M, m), s)`. -/
lemma primrec_popWhileMin (L : ℕ) :
    Primrec (fun p : (GridPoint L × GridPoint L) × List (GridPoint L × GridPoint L) ↦
      popWhileMin p.1.1 p.1.2 p.2) := by
  have hstep : Primrec₂ (fun (p : GridPoint L × List (GridPoint L × GridPoint L))
      (q : (GridPoint L × GridPoint L) × List (GridPoint L × GridPoint L) ×
        (Option (GridPoint L) × List (GridPoint L × GridPoint L))) ↦
      if p.1 ≤ q.1.2 then (some (q.2.2.1.getD q.1.1), q.2.2.2) else (none, q.1 :: q.2.1)) :=
    Primrec₂.mk (Primrec.ite
      ((primrecRel_gridPoint_le L).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      ((Primrec.option_some.comp (Primrec.option_getD.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))).pair
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      ((Primrec.const (none : Option (GridPoint L))).pair
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  have haux : Primrec (fun p : GridPoint L × List (GridPoint L × GridPoint L) ↦
      popWhileMinAux p.1 p.2) :=
    (Primrec.list_rec Primrec.snd
      (Primrec.const ((none : Option (GridPoint L)), ([] : List (GridPoint L × GridPoint L))))
      hstep).of_eq fun p ↦ by rcases p with ⟨m, s⟩; induction s <;> simp_all [popWhileMinAux]
  have hr : Primrec (fun p : (GridPoint L × GridPoint L) × List (GridPoint L × GridPoint L) ↦
      popWhileMinAux p.1.2 p.2) :=
    haux.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact ((Primrec.option_getD.comp (Primrec.fst.comp hr)
    (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp hr)).of_eq fun p ↦
    (popWhileMin_eq_aux p.1.1 p.1.2 p.2).symm

/-- Encoding equivalence `stackStateEquiv L` is primitive recursive. -/
lemma primrec_stackState_equiv (L : ℕ) :
    Primrec (fun st : StackState L ↦ stackStateEquiv L st) :=
  (Primrec.encode_iff (f := stackStateEquiv L)).mp
    (Primrec.encode : Primrec (Encodable.encode : StackState L → ℕ))

/-- Decoding equivalence `(stackStateEquiv L).symm` is primitive recursive. -/
lemma primrec_stackState_equiv_symm (L : ℕ) :
    Primrec (fun y : (List (GridPoint L × GridPoint L) × Option (GridPoint L)) ×
      (GridPoint L × StackDir) ↦ (stackStateEquiv L).symm y) :=
  (Primrec.encode_iff (f := (stackStateEquiv L).symm)).mp
    (Primrec.encode : Primrec (Encodable.encode :
      ((List (GridPoint L × GridPoint L) × Option (GridPoint L)) ×
        (GridPoint L × StackDir)) → ℕ))

/-- Field projection `StackState.topPairs` is primitive recursive. -/
lemma primrec_stackState_topPairs (L : ℕ) : Primrec (StackState.topPairs (L := L)) :=
  (Primrec.fst.comp Primrec.fst).comp (primrec_stackState_equiv L)

/-- Field projection `StackState.pendingMax` is primitive recursive. -/
lemma primrec_stackState_pendingMax (L : ℕ) : Primrec (StackState.pendingMax (L := L)) :=
  (Primrec.snd.comp Primrec.fst).comp (primrec_stackState_equiv L)

/-- Field projection `StackState.ePrev` is primitive recursive. -/
lemma primrec_stackState_ePrev (L : ℕ) : Primrec (StackState.ePrev (L := L)) :=
  (Primrec.fst.comp Primrec.snd).comp (primrec_stackState_equiv L)

/-- Field projection `StackState.dir` is primitive recursive. -/
lemma primrec_stackState_dir (L : ℕ) : Primrec (StackState.dir (L := L)) :=
  (Primrec.snd.comp Primrec.snd).comp (primrec_stackState_equiv L)

private lemma primrec_st_fst (L : ℕ) :
    Primrec (fun x : StackState L × GridPoint L ↦ x.1) := Primrec.fst

private lemma primrec_const_st {L : ℕ} {β : Type*} [Primcodable β] (b : β) :
    Primrec (fun _ : StackState L × GridPoint L ↦ b) := Primrec.const b

private lemma primrec_stackStep_flat (L : ℕ) :
    Primrec (fun x : StackState L × GridPoint L ↦
      if x.1.ePrev < x.2 then { x.1 with ePrev := x.2, dir := .up }
      else { x.1 with pendingMax := some x.1.ePrev, ePrev := x.2, dir := .down }) :=
  Primrec.ite ((primrecRel_gridPoint_lt L).comp
    ((primrec_stackState_ePrev L).comp (primrec_st_fst L)) Primrec.snd)
    ((primrec_stackState_equiv_symm L).comp
      ((((primrec_stackState_topPairs L).comp (primrec_st_fst L)).pair
        ((primrec_stackState_pendingMax L).comp (primrec_st_fst L))).pair
        (Primrec.snd.pair (primrec_const_st StackDir.up))))
    ((primrec_stackState_equiv_symm L).comp
      ((((primrec_stackState_topPairs L).comp (primrec_st_fst L)).pair
        (Primrec.option_some.comp ((primrec_stackState_ePrev L).comp (primrec_st_fst L)))).pair
        (Primrec.snd.pair (primrec_const_st StackDir.down))))

private lemma primrec_stackStep_up (L : ℕ) :
    Primrec (fun x : StackState L × GridPoint L ↦
      if x.1.ePrev < x.2 then { x.1 with ePrev := x.2 }
      else
        { topPairs := popWhileMax x.1.ePrev x.1.topPairs
          pendingMax := some x.1.ePrev, ePrev := x.2, dir := .down }) :=
  Primrec.ite ((primrecRel_gridPoint_lt L).comp
    ((primrec_stackState_ePrev L).comp (primrec_st_fst L)) Primrec.snd)
    ((primrec_stackState_equiv_symm L).comp
      ((((primrec_stackState_topPairs L).comp (primrec_st_fst L)).pair
        ((primrec_stackState_pendingMax L).comp (primrec_st_fst L))).pair
        (Primrec.snd.pair ((primrec_stackState_dir L).comp (primrec_st_fst L)))))
    ((primrec_stackState_equiv_symm L).comp
      ((((primrec_popWhileMax L).comp
          ((primrec_stackState_ePrev L).comp (primrec_st_fst L))
          ((primrec_stackState_topPairs L).comp (primrec_st_fst L))).pair
        (Primrec.option_some.comp ((primrec_stackState_ePrev L).comp (primrec_st_fst L)))).pair
        (Primrec.snd.pair (primrec_const_st StackDir.down))))

private lemma primrec_stackStep_down (L : ℕ) :
    Primrec (fun x : StackState L × GridPoint L ↦
      if x.2 < x.1.ePrev then { x.1 with ePrev := x.2 }
      else match x.1.pendingMax with
        | none => { x.1 with ePrev := x.2, dir := .up }
        | some M =>
          let res := popWhileMin M x.1.ePrev x.1.topPairs
          { topPairs := (res.1, x.1.ePrev) :: res.2
            pendingMax := none, ePrev := x.2, dir := .up }) := by
  have hmk := primrec_stackState_equiv_symm L
  have htop := (primrec_stackState_topPairs L).comp (primrec_st_fst L)
  have hpm := (primrec_stackState_pendingMax L).comp (primrec_st_fst L)
  have hep := (primrec_stackState_ePrev L).comp (primrec_st_fst L)
  have hdir := (primrec_stackState_dir L).comp (primrec_st_fst L)
  have hres : Primrec (fun y : (StackState L × GridPoint L) × GridPoint L ↦
      popWhileMin y.2 y.1.1.ePrev y.1.1.topPairs) :=
    (primrec_popWhileMin L).comp
      ((Primrec.snd.pair (hep.comp Primrec.fst)).pair (htop.comp Primrec.fst))
  have hdownSome : Primrec₂ (fun (x : StackState L × GridPoint L) (M : GridPoint L) ↦
      let res := popWhileMin M x.1.ePrev x.1.topPairs
      ({ topPairs := (res.1, x.1.ePrev) :: res.2
         pendingMax := none, ePrev := x.2, dir := .up } : StackState L)) :=
    Primrec₂.mk (hmk.comp (((Primrec.list_cons.comp
      ((Primrec.fst.comp hres).pair (hep.comp Primrec.fst)) (Primrec.snd.comp hres)).pair
      (Primrec.const (none : Option (GridPoint L)))).pair
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.const StackDir.up))))
  exact (Primrec.ite ((primrecRel_gridPoint_lt L).comp Primrec.snd hep)
    (hmk.comp ((htop.pair hpm).pair (Primrec.snd.pair hdir)))
    (Primrec.option_casesOn hpm
      (hmk.comp ((htop.pair hpm).pair (Primrec.snd.pair (primrec_const_st StackDir.up))))
      hdownSome)).of_eq fun x ↦ by
    dsimp only
    split_ifs
    · rfl
    · cases x.1.pendingMax <;> rfl

private lemma primrec_stackStep (L : ℕ) : Primrec₂ (stackStep (L := L)) := by
  refine Primrec₂.mk ?_
  have hep := (primrec_stackState_ePrev L).comp (primrec_st_fst L)
  have hdir := (primrec_stackState_dir L).comp (primrec_st_fst L)
  have hcases := Primrec.ite (Primrec.eq.comp hdir (primrec_const_st StackDir.flat))
    (primrec_stackStep_flat L)
    (Primrec.ite (Primrec.eq.comp hdir (primrec_const_st StackDir.up))
      (primrec_stackStep_up L) (primrec_stackStep_down L))
  refine (Primrec.ite (Primrec.eq.comp Primrec.snd hep) (primrec_st_fst L) hcases).of_eq fun x ↦ ?_
  rcases x with ⟨st, u⟩
  dsimp only
  rw [stackStep_def]
  by_cases heq : u = st.ePrev
  · simp [heq]
  · cases st.dir
    · simp [heq]
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      by_cases hlt : u < st.ePrev
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        cases st.pendingMax <;> rfl

private lemma primrec_finalizeStack (L : ℕ) : Primrec (finalizeStack (L := L)) := by
  have htop := primrec_stackState_topPairs L
  have hpm := primrec_stackState_pendingMax L
  have hep := primrec_stackState_ePrev L
  have hres : Primrec (fun stM : StackState L × GridPoint L ↦
      popWhileMin stM.2 stM.1.ePrev stM.1.topPairs) :=
    (primrec_popWhileMin L).comp
      ((Primrec.snd.pair (hep.comp Primrec.fst)).pair (htop.comp Primrec.fst))
  have hsome : Primrec₂ (fun (st : StackState L) (M : GridPoint L) ↦
      let res := popWhileMin M st.ePrev st.topPairs
      (res.1, st.ePrev) :: res.2) :=
    Primrec₂.mk (Primrec.list_cons.comp
      ((Primrec.fst.comp hres).pair (hep.comp Primrec.fst)) (Primrec.snd.comp hres))
  exact (Primrec.option_casesOn hpm htop hsome).of_eq fun st ↦ by
    rw [finalizeStack_def]; cases st.pendingMax <;> rfl

/-- Executing the online automaton `runStack` is primitive recursive. -/
theorem primrec_runStack (L : ℕ) : Primrec (runStack (L := L)) := by
  have hpair : Primrec (fun u : GridSeq L ↦ gridSeqEquivProd L u) :=
    (Primrec.encode_iff (f := gridSeqEquivProd L)).mp
      (Primrec.encode : Primrec (Encodable.encode : GridSeq L → ℕ))
  have hmk : Primrec (fun x : GridPoint L ↦ (⟨[], none, x, .flat⟩ : StackState L)) :=
    (primrec_stackState_equiv_symm L).comp
      (((Primrec.const ([] : List (GridPoint L × GridPoint L))).pair
        (Primrec.const (none : Option (GridPoint L)))).pair
        (Primrec.id.pair (Primrec.const StackDir.flat)))
  have hstep : Primrec₂ (fun (_ : GridSeq L) (q : StackState L × GridPoint L) ↦
      stackStep q.1 q.2) :=
    Primrec₂.mk ((primrec_stackStep L).comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl ((Primrec.snd.comp hpair).of_eq fun _ ↦ rfl)
    (hmk.comp ((Primrec.fst.comp hpair).of_eq fun _ ↦ rfl)) hstep).of_eq fun u ↦
    (runStack_def u).symm

/-- The extremum-stack function `extremumStack` is primitive recursive. -/
theorem primrec_extremumStack (L : ℕ) : Primrec (extremumStack (L := L)) :=
  (Primrec.list_reverse.comp ((primrec_finalizeStack L).comp (primrec_runStack L))).of_eq fun u ↦
    (extremumStack_def u).symm

/-- The extremum-stack function `extremumStack` is computable. -/
theorem computable_extremumStack (L : ℕ) : Computable (extremumStack (L := L)) :=
  (primrec_extremumStack L).to_comp

/-- The canonical sequence realization `canonGridSeq L` is primitive recursive. -/
theorem primrec_canonGridSeq (L : ℕ) : Primrec (canonGridSeq L) := by
  have hpairs : Primrec (canonPairsList (L := L)) := by
    have hstep : Primrec₂ (fun (_ : List (GridPoint L × GridPoint L))
        (q : (GridPoint L × GridPoint L) ×
          List (GridPoint L × GridPoint L) × List (GridPoint L)) ↦
        q.1.1 :: q.1.2 :: q.2.2) :=
      Primrec₂.mk (Primrec.list_cons.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    refine (Primrec.list_rec Primrec.id
      (Primrec.const ([] : List (GridPoint L))) hstep).of_eq fun s ↦ ?_
    induction s with
    | nil => rfl
    | cons p rest ih => dsimp only [id] at ih ⊢; rw [canonPairsList_cons, ih]
  have hcons : Primrec₂ (fun (_ : List (GridPoint L × GridPoint L))
      (q : (GridPoint L × GridPoint L) × List (GridPoint L × GridPoint L)) ↦
      (q.1.1, q.1.2 :: canonPairsList q.2)) :=
    Primrec₂.mk ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.list_cons.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (hpairs.comp (Primrec.snd.comp Primrec.snd))))
  have hprod := Primrec.list_casesOn
    (Primrec.id : Primrec (id : List (GridPoint L × GridPoint L) → _))
    (Primrec.const ((⊥ : GridPoint L), ([] : List (GridPoint L)))) hcons
  have hmk : Primrec (fun y : GridPoint L × List (GridPoint L) ↦
      (gridSeqEquivProd L).symm y) :=
    (Primrec.encode_iff (f := (gridSeqEquivProd L).symm)).mp
      (Primrec.encode : Primrec (Encodable.encode : GridPoint L × List (GridPoint L) → ℕ))
  exact (hmk.comp hprod).of_eq fun s ↦ by cases s <;> rfl

/-- The canonical sequence realization `canonGridSeq L` is computable. -/
theorem computable_canonGridSeq (L : ℕ) : Computable (canonGridSeq L) :=
  (primrec_canonGridSeq L).to_comp

end StackComputability

/-! ### Discrete Time-Reparameterization and Rate-Independence -/

section TimeReparameterization

private lemma orderIso_fin_le_apply {n : ℕ} (φ : Fin (n + 1) ≃o Fin (n + 1))
    (i : Fin (n + 1)) : i.1 ≤ (φ i).1 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
    have hlt : (⟨k, hk'⟩ : Fin (n + 1)) < ⟨k + 1, hk⟩ := Nat.lt_succ_self k
    have hφ : (φ ⟨k, hk'⟩).1 < (φ ⟨k + 1, hk⟩).1 := φ.strictMono hlt
    have hih := ih hk'
    dsimp only at hφ hih ⊢
    omega

/-- Remark: in discrete time, any order-preserving bijection
`φ : Fin (n + 1) ≃o Fin (n + 1)` is the identity `OrderIso.refl (Fin (n + 1))`. -/
theorem orderIso_fin_eq_refl (n : ℕ) (φ : Fin (n + 1) ≃o Fin (n + 1)) :
    φ = OrderIso.refl (Fin (n + 1)) := by
  ext i
  have h1 : i.1 ≤ (φ i).1 := orderIso_fin_le_apply φ i
  have h2 : (φ i).1 ≤ (φ.symm (φ i)).1 := orderIso_fin_le_apply φ.symm (φ i)
  rw [φ.symm_apply_apply] at h2
  exact Nat.le_antisymm h2 h1

private lemma stackStep_ePrev {L : ℕ} (st : StackState L) (y : GridPoint L) :
    (stackStep st y).ePrev = y := by
  rw [stackStep_def]
  by_cases heq : y = st.ePrev
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    cases st.dir with
    | flat => dsimp only; split_ifs <;> rfl
    | up => dsimp only; split_ifs <;> rfl
    | down =>
      dsimp only
      split_ifs
      · rfl
      · cases st.pendingMax <;> rfl

/-- Stuttering invariance: repeating a consecutive equal sample `x` in `GridSeq L` leaves
`extremumStack` unchanged. -/
theorem extremumStack_stutter {L : ℕ} (x : GridPoint L) (xs : List (GridPoint L)) :
    extremumStack ⟨x :: x :: xs, List.cons_ne_nil x (x :: xs)⟩ =
      extremumStack ⟨x :: xs, List.cons_ne_nil x xs⟩ := by
  rw [extremumStack_def, extremumStack_def, runStack_def, runStack_def]
  simp only [GridSeq.head_def, GridSeq.tail_def, List.head_cons, List.tail_cons, List.foldl_cons]
  have hstep : stackStep ⟨[], none, x, .flat⟩ x = ⟨[], none, x, .flat⟩ := by
    rw [stackStep_def]; simp only [↓reduceIte]
  rw [hstep]

/-- Stuttering invariance anywhere inside a sequence: inserting a duplicate of `y` immediately
after `y` in `pref ++ [y] ++ suff` leaves `extremumStack` unchanged. -/
theorem extremumStack_stutter_mid {L : ℕ} (pref : List (GridPoint L)) (y : GridPoint L)
    (suff : List (GridPoint L)) :
    extremumStack ⟨pref ++ y :: y :: suff, by simp⟩ =
      extremumStack ⟨pref ++ y :: suff, by simp⟩ := by
  cases pref with
  | nil => simpa using extremumStack_stutter y suff
  | cons x rest =>
    rw [extremumStack_def, extremumStack_def, runStack_def, runStack_def]
    simp only [GridSeq.head_def, GridSeq.tail_def, List.cons_append, List.head_cons,
      List.tail_cons, List.foldl_append, List.foldl_cons]
    have hdup :
        stackStep (stackStep (rest.foldl stackStep ⟨[], none, x, .flat⟩) y) y =
          stackStep (rest.foldl stackStep ⟨[], none, x, .flat⟩) y := by
      rw [stackStep_def]
      simp only [stackStep_ePrev, ↓reduceIte]
    rw [hdup]

private def runUpTo {L n : ℕ} (u : Fin (n + 1) → GridPoint L) : ℕ → StackState L
  | 0 => ⟨[], none, u 0, .flat⟩
  | k + 1 =>
    if hk : k + 1 < n + 1 then stackStep (runUpTo u k) (u ⟨k + 1, hk⟩) else runUpTo u k

private lemma runUpTo_ePrev {L n : ℕ} (u : Fin (n + 1) → GridPoint L) {k : ℕ}
    (hk : k < n + 1) : (runUpTo u k).ePrev = u ⟨k, hk⟩ := by
  induction k with
  | zero => rfl
  | succ k _ => rw [runUpTo, dite_eq_left_of_eq_true (eq_true hk), stackStep_ePrev]

private lemma take_tail_ofFn_foldl {L n : ℕ} (u : Fin (n + 1) → GridPoint L) {k : ℕ}
    (hk : k ≤ n) :
    ((GridSeq.ofFn u).tail.take k).foldl stackStep ⟨[], none, u 0, .flat⟩ = runUpTo u k := by
  induction k with
  | zero => simp [runUpTo]
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    have hlen : k < (GridSeq.ofFn u).tail.length := by simpa using hkn
    have hitem : (GridSeq.ofFn u).tail[k]'hlen = u ⟨k + 1, Nat.succ_lt_succ hkn⟩ := by
      have htail : ((List.ofFn u).tail)[k]'hlen = (List.ofFn u)[k + 1]'(by simp [hkn]) :=
        List.getElem_tail hlen
      change ((List.ofFn u).tail)[k]'hlen = u ⟨k + 1, Nat.succ_lt_succ hkn⟩
      rw [htail, List.getElem_ofFn]
    rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih hkn.le, hitem, runUpTo,
      dite_eq_left_of_eq_true (eq_true (Nat.succ_lt_succ hkn))]

private lemma runStack_ofFn_eq_runUpTo {L n : ℕ} (u : Fin (n + 1) → GridPoint L) :
    runStack (GridSeq.ofFn u) = runUpTo u n := by
  have htake := take_tail_ofFn_foldl u (le_refl n)
  have hfull : (GridSeq.ofFn u).tail.take n = (GridSeq.ofFn u).tail :=
    List.take_of_length_le (by simp)
  have hhead : (GridSeq.ofFn u).head = u 0 := by
    have h0 : 0 < (List.ofFn u).length := by simp
    have h1 : (GridSeq.ofFn u).head = (List.ofFn u)[0]'h0 := by
      rw [GridSeq.head_def, GridSeq.ofFn_def]
      exact List.head_eq_getElem_zero _
    rw [h1, List.getElem_ofFn]
    rfl
  rw [runStack_def, hhead, ← hfull]
  exact htake

private lemma monotone_surjective_zero {m n : ℕ} {φ : Fin (m + 1) → Fin (n + 1)}
    (hmono : Monotone φ) (hsurj : Function.Surjective φ) : φ 0 = 0 := by
  obtain ⟨k, hk⟩ := hsurj 0
  exact Fin.le_zero_iff.mp (hk ▸ hmono (Fin.zero_le k))

private lemma monotone_surjective_last {m n : ℕ} {φ : Fin (m + 1) → Fin (n + 1)}
    (hmono : Monotone φ) (hsurj : Function.Surjective φ) :
    φ ⟨m, Nat.lt_succ_self m⟩ = ⟨n, Nat.lt_succ_self n⟩ := by
  obtain ⟨k, hk⟩ := hsurj ⟨n, Nat.lt_succ_self n⟩
  have hle1 : (φ ⟨m, Nat.lt_succ_self m⟩).1 ≤ n :=
    Nat.le_of_lt_succ (φ ⟨m, Nat.lt_succ_self m⟩).isLt
  have hk_le : k ≤ ⟨m, Nat.lt_succ_self m⟩ := Nat.le_of_lt_succ k.isLt
  have hle2 : n ≤ (φ ⟨m, Nat.lt_succ_self m⟩).1 := by
    have h := hmono hk_le; rw [hk] at h; exact h
  exact Fin.ext (Nat.le_antisymm hle1 hle2)

private lemma monotone_surjective_step {m n : ℕ} {φ : Fin (m + 1) → Fin (n + 1)}
    (hmono : Monotone φ) (hsurj : Function.Surjective φ) {k : ℕ} (hk : k + 1 < m + 1) :
    (φ ⟨k + 1, hk⟩).1 = (φ ⟨k, Nat.lt_of_succ_lt hk⟩).1 ∨
      (φ ⟨k + 1, hk⟩).1 = (φ ⟨k, Nat.lt_of_succ_lt hk⟩).1 + 1 := by
  have hk0 : k < m + 1 := Nat.lt_of_succ_lt hk
  have hle : (φ ⟨k, hk0⟩).1 ≤ (φ ⟨k + 1, hk⟩).1 :=
    hmono (show (⟨k, hk0⟩ : Fin (m + 1)) ≤ ⟨k + 1, hk⟩ by exact Nat.le_succ k)
  by_contra hnot
  push Not at hnot
  have hgt : (φ ⟨k, hk0⟩).1 + 1 < (φ ⟨k + 1, hk⟩).1 := by omega
  have hy_lt : (φ ⟨k, hk0⟩).1 + 1 < n + 1 := lt_trans hgt (φ ⟨k + 1, hk⟩).isLt
  obtain ⟨j, hj⟩ := hsurj ⟨(φ ⟨k, hk0⟩).1 + 1, hy_lt⟩
  rcases Nat.le_or_le j.1 k with hjk | hkj
  · have hφj : (φ j).1 ≤ (φ ⟨k, hk0⟩).1 := hmono (show j ≤ ⟨k, hk0⟩ from hjk)
    rw [hj] at hφj
    change (φ ⟨k, hk0⟩).1 + 1 ≤ (φ ⟨k, hk0⟩).1 at hφj
    omega
  · have hlt_j : k < j.1 ∨ k = j.1 := by omega
    have hsucc_j : k + 1 ≤ j.1 := by
      rcases hlt_j with hlt | heq
      · omega
      · exfalso
        have hjeq : j = ⟨k, hk0⟩ := Fin.ext heq.symm
        have := hj
        rw [hjeq] at this
        have hval := congrArg Fin.val this
        change (φ ⟨k, hk0⟩).1 = (φ ⟨k, hk0⟩).1 + 1 at hval
        omega
    have hφj : (φ ⟨k + 1, hk⟩).1 ≤ (φ j).1 := hmono (show ⟨k + 1, hk⟩ ≤ j from hsucc_j)
    rw [hj] at hφj
    change (φ ⟨k + 1, hk⟩).1 ≤ (φ ⟨k, hk0⟩).1 + 1 at hφj
    omega

private lemma runUpTo_comp_monotone_surjective {L m n : ℕ} (u : Fin (n + 1) → GridPoint L)
    {φ : Fin (m + 1) → Fin (n + 1)} (hmono : Monotone φ) (hsurj : Function.Surjective φ) :
    ∀ k (hk : k < m + 1), runUpTo (u ∘ φ) k = runUpTo u (φ ⟨k, hk⟩).1 := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : φ ⟨0, hk⟩ = 0 := monotone_surjective_zero hmono hsurj
    change φ 0 = 0 at h0
    simp [runUpTo, h0]
  | succ k ih =>
    intro hk
    have hk0 : k < m + 1 := Nat.lt_of_succ_lt hk
    rw [runUpTo, dite_eq_left_of_eq_true (eq_true hk), ih hk0]
    rcases monotone_surjective_step hmono hsurj hk with heq | hsucc
    · have heqFin : φ ⟨k + 1, hk⟩ = φ ⟨k, hk0⟩ := Fin.ext heq
      dsimp only [Function.comp_apply]
      rw [heqFin, stackStep_def]
      simp [runUpTo_ePrev u (φ ⟨k, hk0⟩).isLt]
    · have hlt : (φ ⟨k, hk0⟩).1 + 1 < n + 1 := hsucc ▸ (φ ⟨k + 1, hk⟩).isLt
      have hu_eq : (u ∘ φ) ⟨k + 1, hk⟩ = u ⟨(φ ⟨k, hk0⟩).1 + 1, hlt⟩ :=
        congrArg u (Fin.ext hsucc)
      rw [hu_eq, hsucc, runUpTo, dite_eq_left_of_eq_true (eq_true hlt)]

/-- Exact discrete-time reparameterization invariance: composing a discrete
input `u : Fin (n + 1) → GridPoint L` with any monotone surjection
`φ : Fin (m + 1) → Fin (n + 1)` leaves the automaton state `runStack` unchanged. -/
theorem runStack_comp_monotone_surjective {L m n : ℕ} (u : Fin (n + 1) → GridPoint L)
    {φ : Fin (m + 1) → Fin (n + 1)} (hmono : Monotone φ) (hsurj : Function.Surjective φ) :
    runStack (GridSeq.ofFn (u ∘ φ)) = runStack (GridSeq.ofFn u) := by
  rw [runStack_ofFn_eq_runUpTo, runStack_ofFn_eq_runUpTo,
    runUpTo_comp_monotone_surjective u hmono hsurj m (Nat.lt_succ_self m),
    monotone_surjective_last hmono hsurj]

/-- Discrete-time reparameterization invariance for `extremumStackFin`:
for every monotone surjection `φ : Fin (m + 1) → Fin (n + 1)`,
`extremumStackFin (u ∘ φ) = extremumStackFin u`. -/
theorem extremumStackFin_comp_monotone_surjective {L m n : ℕ} (u : Fin (n + 1) → GridPoint L)
    {φ : Fin (m + 1) → Fin (n + 1)} (hmono : Monotone φ) (hsurj : Function.Surjective φ) :
    extremumStackFin (u ∘ φ) = extremumStackFin u := by
  rw [extremumStackFin_def, extremumStackFin_def, extremumStack_def, extremumStack_def,
    runStack_comp_monotone_surjective u hmono hsurj]

end TimeReparameterization

/-! ### Rate-Independent Functionals and Class $\mathcal{R}$ -/

section FunctionalClasses

/-- Rate-independence: $F$ depends on $u \in \mathcal{G}_L^+$ only through its
extremum stack $\Pi_n(u)$. -/
@[expose]
def IsRateIndependent {L : ℕ} {β : Type*} (F : GridSeq L → β) : Prop :=
  ∀ u v : GridSeq L, extremumStack u = extremumStack v → F u = F v

/-- Definitional characterization of `IsRateIndependent`. -/
lemma isRateIndependent_def {L : ℕ} {β : Type*} (F : GridSeq L → β) :
    IsRateIndependent F =
      (∀ u v : GridSeq L, extremumStack u = extremumStack v → F u = F v) := rfl

/-- Unfolding equivalence for `IsRateIndependent`. -/
@[simp, grind =]
lemma isRateIndependent_iff {L : ℕ} {β : Type*} {F : GridSeq L → β} :
    IsRateIndependent F ↔ ∀ u v : GridSeq L, extremumStack u = extremumStack v → F u = F v :=
  Iff.rfl

/-- A real-valued functional $F : \mathcal{G}_L^+ \to \mathbb{R}$ is computable if there exists a
total computable approximation stream $g : \mathcal{G}_L^+ \times \mathbb{N} \to \mathbb{Q}$ with
$|F(u) - g(u, k)| \le 2^{-k}$. -/
@[expose]
def IsComputableRealFunctional {L : ℕ} (F : GridSeq L → ℝ) : Prop :=
  ∃ g : GridSeq L → ℕ → ℚ, Computable₂ g ∧
    ∀ (u : GridSeq L) (k : ℕ), |F u - (g u k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))

/-- Definitional characterization of `IsComputableRealFunctional`. -/
lemma isComputableRealFunctional_def {L : ℕ} (F : GridSeq L → ℝ) :
    IsComputableRealFunctional F =
      (∃ g : GridSeq L → ℕ → ℚ, Computable₂ g ∧
        ∀ (u : GridSeq L) (k : ℕ), |F u - (g u k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) := rfl

/-- Unfolding equivalence for `IsComputableRealFunctional`. -/
@[simp, grind =]
lemma isComputableRealFunctional_iff {L : ℕ} {F : GridSeq L → ℝ} :
    IsComputableRealFunctional F ↔
      ∃ g : GridSeq L → ℕ → ℚ, Computable₂ g ∧
        ∀ (u : GridSeq L) (k : ℕ), |F u - (g u k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := Iff.rfl

/-- Bridge to Type-2 computable analysis (`PaperLib.Computability.ComputableAnalysis`): every
`u : GridSeq L` is mapped by a computable real-valued functional `F` to a computable real point
under `Computability.cauchyRepReal`. -/
theorem IsComputableRealFunctional.cauchyRepReal_isComputablePoint {L : ℕ}
    {F : GridSeq L → ℝ} (hF : IsComputableRealFunctional F) (u : GridSeq L) :
    Computability.cauchyRepReal.IsComputablePoint (F u) := by
  rcases hF with ⟨g, hg_comp, hg_approx⟩
  refine Weihrauch.Representation.isComputablePoint_iff.mpr
    ⟨fun k ↦ @Encodable.encode ℚ Denumerable.toEncodable (g u (k + 1)), ?_, ?_⟩
  · exact (@Primrec.encode ℚ (Primcodable.ofDenumerable ℚ)).to_comp.comp
      ((hg_comp.comp (Computable.const u) Computable.id).comp Computable.succ)
  · refine Computability.mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_
    rw [@Denumerable.ofNat_encode ℚ _ (g u (m + 1))]
    simpa [neg_add] using hg_approx u (m + 1)

/-- Exact characterization of `IsComputableRealFunctional` via `Computability.cauchyRepReal`:
`F : GridSeq L → ℝ` is computable if and only if the decoded sequence `ℕ → ℝ` is a computable map
from `Weihrauch.Representation.natRep` to `Computability.cauchyRepReal`. -/
theorem isComputableRealFunctional_iff_cauchyRepReal {L : ℕ} (F : GridSeq L → ℝ) :
    IsComputableRealFunctional F ↔
      Computability.IsComputableMap Weihrauch.Representation.natRep Computability.cauchyRepReal
        (((fun n : ℕ ↦
          (Encodable.decode n : Option (GridSeq L)).elim (0 : ℝ) F) : ℕ → ℝ) : ℕ →. ℝ) := by
  let seq : ℕ → ℝ := fun n ↦ (Encodable.decode n : Option (GridSeq L)).elim (0 : ℝ) F
  change IsComputableRealFunctional F ↔
    Computability.IsComputableMap Weihrauch.Representation.natRep Computability.cauchyRepReal
      (seq : ℕ →. ℝ)
  rw [Computability.isComputableMap_nat_cauchyRepReal_iff]
  refine ⟨fun ⟨g, hg_comp, hg_approx⟩ ↦ ?_, fun ⟨μ, hμ_comp, hμ_approx⟩ ↦ ?_⟩
  · refine ⟨fun n k ↦ (Encodable.decode n : Option (GridSeq L)).elim 0 (fun u ↦ g u k), ?_, ?_⟩
    · refine Computable₂.mk ?_
      have hdec : Computable (fun p : ℕ × ℕ ↦ (Encodable.decode p.1 : Option (GridSeq L))) :=
        Primrec.decode.to_comp.comp Computable.fst
      have hbranch : Computable₂ (fun (p : ℕ × ℕ) (u : GridSeq L) ↦ g u p.2) :=
        Computable₂.mk (hg_comp.comp Computable.snd (Computable.snd.comp Computable.fst))
      exact (Computable.option_casesOn hdec (Computable.const (0 : ℚ)) hbranch).of_eq fun p ↦ by
        cases (Encodable.decode p.1 : Option (GridSeq L)) <;> rfl
    · intro n k
      dsimp only [seq]
      cases (Encodable.decode n : Option (GridSeq L)) with
      | none =>
        simp only [Option.elim_none, Rat.cast_zero, sub_self, abs_zero]
        exact zpow_nonneg (by norm_num) _
      | some u => exact hg_approx u k
  · refine ⟨fun u k ↦ μ (Encodable.encode u) k, ?_, fun u k ↦ ?_⟩
    · exact (hμ_comp.comp (Primrec.encode.to_comp.comp Computable.fst) Computable.snd).to₂
    · have hdec := hμ_approx (Encodable.encode u) k
      dsimp only [seq] at hdec
      rwa [Encodable.encodek, Option.elim_some] at hdec

/-- The class $\mathcal{R}$ of all computable, rate-independent real-valued
functionals on $\mathcal{G}_L^+$. -/
@[expose]
def IsInClassR (L : ℕ) (F : GridSeq L → ℝ) : Prop :=
  IsRateIndependent F ∧ IsComputableRealFunctional F

/-- Definitional characterization of `IsInClassR`. -/
lemma isInClassR_def (L : ℕ) (F : GridSeq L → ℝ) :
    IsInClassR L F = (IsRateIndependent F ∧ IsComputableRealFunctional F) := rfl

/-- Unfolding equivalence for `IsInClassR`. -/
@[simp, grind =]
lemma isInClassR_iff (L : ℕ) {F : GridSeq L → ℝ} :
    IsInClassR L F ↔ IsRateIndependent F ∧ IsComputableRealFunctional F := Iff.rfl

/-- Exact rational specialization $\mathcal{R}_{\mathbb{Q}}$ of computable rate-independent
functionals taking values in $\mathbb{Q}$. -/
@[expose]
def IsInClassRRat (L : ℕ) (F : GridSeq L → ℚ) : Prop :=
  IsRateIndependent F ∧ Computable F

/-- Definitional characterization of `IsInClassRRat`. -/
lemma isInClassRRat_def (L : ℕ) (F : GridSeq L → ℚ) :
    IsInClassRRat L F = (IsRateIndependent F ∧ Computable F) := rfl

/-- Unfolding equivalence for `IsInClassRRat`. -/
@[simp, grind =]
lemma isInClassRRat_iff (L : ℕ) {F : GridSeq L → ℚ} :
    IsInClassRRat L F ↔ IsRateIndependent F ∧ Computable F := Iff.rfl

/-- Every functional in $\mathcal{R}_{\mathbb{Q}}$ induces a functional in $\mathcal{R}$ via the
canonical embedding $\mathbb{Q} \hookrightarrow \mathbb{R}$. -/
lemma IsInClassRRat.toReal {L : ℕ} {F : GridSeq L → ℚ} (hF : IsInClassRRat L F) :
    IsInClassR L (fun u ↦ (F u : ℝ)) := by
  refine ⟨fun u v huv ↦ congrArg Rat.cast (hF.1 u v huv),
    fun u _ ↦ F u, (hF.2.comp Computable.fst).to₂, fun u k ↦ ?_⟩
  simp only [sub_self, abs_zero]
  exact zpow_nonneg (by norm_num) _

end FunctionalClasses

end Papers.arxiv_2605_18885

end
