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

public import Papers.arxiv_2603_25337.BaseValues
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.FinRange

/-!
# Linear Step-Count Invariance and Constant Combinators (Sections 3.1 & 4.1)

This module proves exact `β₁`-step count invariance for binder-linear terms (`absCount`),
formalizes the monomorphically typed constant combinator `const_i` (`main.tex:228-235`),
proves that `const_i v_j` reduces to `v_i` in exactly `2r + 2` `β₁`-steps, and refutes the
`2r + 1` figure stated at `main.tex:458` (Discrepancy #1) for `arXiv:2603.25337`.
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Exact `β₁`-step count invariance for binder-linear terms -/

/-- Number of lambda abstractions (`.abs`) in a term. -/
@[expose] public def Term.absCount : Term → ℕ
  | .bvar _ => 0
  | .fvar _ => 0
  | .app t s => t.absCount + s.absCount
  | .abs t => t.absCount + 1
  | .pair s t => s.absCount + t.absCount
  | .letPair s t => s.absCount + t.absCount

/-- Number of occurrences of bound variable `bvar k` in a term. -/
@[expose] public def Term.bvarCount : Term → ℕ → ℕ
  | .bvar i, k => if i = k then 1 else 0
  | .fvar _, _ => 0
  | .app t s, k => t.bvarCount k + s.bvarCount k
  | .abs t, k => t.bvarCount (k + 1)
  | .pair s t, k => s.bvarCount k + t.bvarCount k
  | .letPair s t, k => s.bvarCount k + t.bvarCount (k + 2)

/-- Number of occurrences of free variable `fvar z` in a term. -/
@[expose] public def Term.fvarCount : Term → ℕ → ℕ
  | .bvar _, _ => 0
  | .fvar y, z => if y = z then 1 else 0
  | .app t s, z => t.fvarCount z + s.fvarCount z
  | .abs t, z => t.fvarCount z
  | .pair s t, z => s.fvarCount z + t.fvarCount z
  | .letPair s t, z => s.fvarCount z + t.fvarCount z

/-- A term is binder-linear if every lambda abstraction uses its bound variable `bvar 0`
exactly once. -/
@[expose] public def Term.IsBinderLinear : Term → Prop
  | .bvar _ => True
  | .fvar _ => True
  | .app t s => t.IsBinderLinear ∧ s.IsBinderLinear
  | .abs t => t.bvarCount 0 = 1 ∧ t.IsBinderLinear
  | .pair s t => s.IsBinderLinear ∧ t.IsBinderLinear
  | .letPair s t => s.IsBinderLinear ∧ t.IsBinderLinear

/-- Opening `bvar k` with `u` adds `t.bvarCount k * u.absCount` to `absCount`. -/
public theorem absCount_openTmRec (t u : Term) (k : ℕ) :
    (t.openTmRec k u).absCount = t.absCount + t.bvarCount k * u.absCount := by
  induction t generalizing k with
  | bvar i =>
    simp only [Term.openTmRec_bvar, Term.absCount, Term.bvarCount]
    split <;> simp [Term.absCount]
  | fvar _ => simp [Term.absCount, Term.bvarCount]
  | app t s iht ihs =>
    simp only [Term.openTmRec_app, Term.absCount, Term.bvarCount, iht, ihs]
    rw [Nat.add_mul]
    omega
  | abs t ih =>
    simp only [Term.openTmRec_abs, Term.absCount, Term.bvarCount, ih]
    omega
  | pair s t ihs iht =>
    simp only [Term.openTmRec_pair, Term.absCount, Term.bvarCount, ihs, iht]
    rw [Nat.add_mul]
    omega
  | letPair s t ihs iht =>
    simp only [Term.openTmRec_letPair, Term.absCount, Term.bvarCount, ihs, iht]
    rw [Nat.add_mul]
    omega

/-- Opening `bvar k` with `u` adds `t.bvarCount k * u.fvarCount z` to `fvarCount z`. -/
public theorem fvarCount_openTmRec (t u : Term) (k z : ℕ) :
    (t.openTmRec k u).fvarCount z = t.fvarCount z + t.bvarCount k * u.fvarCount z := by
  induction t generalizing k with
  | bvar i =>
    simp only [Term.openTmRec_bvar, Term.fvarCount, Term.bvarCount]
    split <;> simp [Term.fvarCount]
  | fvar _ => simp [Term.fvarCount, Term.bvarCount]
  | app t s iht ihs =>
    simp only [Term.openTmRec_app, Term.fvarCount, Term.bvarCount, iht, ihs]
    rw [Nat.add_mul]
    omega
  | abs t ih => exact ih (k + 1)
  | pair s t ihs iht =>
    simp only [Term.openTmRec_pair, Term.fvarCount, Term.bvarCount, ihs, iht]
    rw [Nat.add_mul]
    omega
  | letPair s t ihs iht =>
    simp only [Term.openTmRec_letPair, Term.fvarCount, Term.bvarCount, ihs, iht]
    rw [Nat.add_mul]
    omega

/-- `fvarCount z t = 0` whenever `z ∉ t.fv`. -/
public theorem fvarCount_of_not_mem_fv {t : Term} {z : ℕ} (hz : z ∉ t.fv) :
    t.fvarCount z = 0 := by
  induction t with
  | bvar _ => rfl
  | fvar y =>
    simp only [Term.fv_fvar, Finset.mem_singleton] at hz
    simp [Term.fvarCount, Ne.symm hz]
  | app t s iht ihs =>
    simp only [Term.fv_app, Finset.mem_union, not_or] at hz
    simp [Term.fvarCount, iht hz.1, ihs hz.2]
  | abs t ih => exact ih hz
  | pair s t ihs iht =>
    simp only [Term.fv_pair, Finset.mem_union, not_or] at hz
    simp [Term.fvarCount, ihs hz.1, iht hz.2]
  | letPair s t ihs iht =>
    simp only [Term.fv_letPair, Finset.mem_union, not_or] at hz
    simp [Term.fvarCount, ihs hz.1, iht hz.2]

/-- `bvarCount` is invariant under opening a different index with a locally closed term. -/
public theorem bvarCount_openTmRec_ne {t u : Term} {j k : ℕ} (hjk : j ≠ k) (hu : u.LC) :
    (t.openTmRec k u).bvarCount j = t.bvarCount j := by
  have hu0 : ∀ m, u.bvarCount m = 0 := by
    have hgen : ∀ (v : Term) (n m : ℕ), v.LCAt n → n ≤ m → v.bvarCount m = 0 := by
      intro v
      induction v with
      | bvar i =>
        intro n m hlc hnm
        simp only [Term.lcAt_bvar_iff] at hlc
        simp [Term.bvarCount, Nat.ne_of_lt (lt_of_lt_of_le hlc hnm)]
      | fvar _ => intros; rfl
      | app a b iha ihb =>
        intro n m hlc hnm
        simp [Term.bvarCount, iha n m hlc.1 hnm, ihb n m hlc.2 hnm]
      | abs a ih =>
        intro n m hlc hnm
        exact ih (n + 1) (m + 1) hlc (Nat.add_le_add_right hnm 1)
      | pair a b iha ihb =>
        intro n m hlc hnm
        simp [Term.bvarCount, iha n m hlc.1 hnm, ihb n m hlc.2 hnm]
      | letPair a b iha ihb =>
        intro n m hlc hnm
        simp [Term.bvarCount, iha n m hlc.1 hnm,
          ihb (n + 2) (m + 2) hlc.2 (Nat.add_le_add_right hnm 2)]
    intro m; exact hgen u 0 m hu (Nat.zero_le m)
  induction t generalizing j k with
  | bvar i =>
    simp only [Term.openTmRec_bvar, Term.bvarCount]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, hu0, hjk.symm]
    · simp [hik, Term.bvarCount]
  | fvar _ => rfl
  | app t s iht ihs => simp [Term.bvarCount, iht hjk, ihs hjk]
  | abs t ih => exact ih (by omega)
  | pair s t ihs iht => simp [Term.bvarCount, ihs hjk, iht hjk]
  | letPair s t ihs iht =>
    have hjk2 : j + 2 ≠ k + 2 := by omega
    simp [Term.bvarCount, ihs hjk, iht hjk2]

/-- Opening preserves `IsBinderLinear` when both arguments are `IsBinderLinear` and `u.LC`. -/
public theorem isBinderLinear_openTmRec {t u : Term} {k : ℕ}
    (ht : t.IsBinderLinear) (hu : u.IsBinderLinear) (hulc : u.LC) :
    (t.openTmRec k u).IsBinderLinear := by
  induction t generalizing k with
  | bvar i =>
    simp only [Term.openTmRec_bvar]
    split
    · exact hu
    · trivial
  | fvar _ => trivial
  | app t s iht ihs => exact ⟨iht ht.1, ihs ht.2⟩
  | abs t ih =>
    refine ⟨?_, ih ht.2⟩
    rw [bvarCount_openTmRec_ne (Nat.zero_ne_add_one k) hulc]
    exact ht.1
  | pair s t ihs iht => exact ⟨ihs ht.1, iht ht.2⟩
  | letPair s t ihs iht => exact ⟨ihs ht.1, iht ht.2⟩

/-- Recovering `IsBinderLinear` from opening with a free variable. -/
public theorem isBinderLinear_of_openTmRec_fvar {t : Term} {k x : ℕ}
    (h : (t.openTmRec k (.fvar x)).IsBinderLinear) : t.IsBinderLinear := by
  induction t generalizing k with
  | bvar _ => trivial
  | fvar _ => trivial
  | app t s iht ihs => exact ⟨iht h.1, ihs h.2⟩
  | abs t ih =>
    refine ⟨?_, ih h.2⟩
    have hbc := bvarCount_openTmRec_ne (t := t) (u := .fvar x) (Nat.zero_ne_add_one k) trivial
    exact hbc.symm.trans h.1
  | pair s t ihs iht => exact ⟨ihs h.1, iht h.2⟩
  | letPair s t ihs iht => exact ⟨ihs h.1, iht h.2⟩

/-- Every `StepBeta1` step on a binder-linear term preserves `IsBinderLinear`, preserves
every `fvarCount z`, and decreases `absCount` by exactly `1`. -/
public theorem StepBeta1.absCount_and_linear {t t' : Term}
    (h : StepBeta1 t t') (hlin : t.IsBinderLinear) :
    t'.IsBinderLinear ∧ t.absCount = t'.absCount + 1 ∧ ∀ z, t.fvarCount z = t'.fvarCount z := by
  induction h with
  | head hr =>
    cases hr with
    | beta1 ht hs =>
      rcases hlin with ⟨⟨hcnt, hbody⟩, hs_lin⟩
      refine ⟨isBinderLinear_openTmRec hbody hs_lin hs, ?_, ?_⟩
      · simp only [Term.absCount, Term.openTm_eq_openTmRec, absCount_openTmRec, hcnt, Nat.one_mul]
        omega
      · intro z
        simp only [Term.fvarCount, Term.openTm_eq_openTmRec, fvarCount_openTmRec, hcnt, Nat.one_mul]
  | appL _ _ ih =>
    rcases ih hlin.1 with ⟨hl, hc, hf⟩
    exact ⟨⟨hl, hlin.2⟩, by simp only [Term.absCount]; omega,
      fun z ↦ by simp only [Term.fvarCount, hf z]⟩
  | appR _ _ ih =>
    rcases ih hlin.2 with ⟨hl, hc, hf⟩
    exact ⟨⟨hlin.1, hl⟩, by simp only [Term.absCount]; omega,
      fun z ↦ by simp only [Term.fvarCount, hf z]⟩
  | @abs L t t' _ ih =>
    let x := freshNat (L ∪ t.fv ∪ t'.fv)
    have hx : x ∉ L ∪ t.fv ∪ t'.fv := freshNat_not_mem _
    have hxL : x ∉ L := fun hm ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hxt : x ∉ t.fv := fun hm ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hxt' : x ∉ t'.fv := fun hm ↦ hx (Finset.mem_union_right _ hm)
    have hlin_open : (t.openTm (.fvar x)).IsBinderLinear :=
      isBinderLinear_openTmRec hlin.2 trivial trivial
    rcases ih x hxL hlin_open with ⟨hl', hc, hf⟩
    have hfx := hf x
    simp only [Term.openTm_eq_openTmRec, fvarCount_openTmRec, fvarCount_of_not_mem_fv hxt,
      fvarCount_of_not_mem_fv hxt', Term.fvarCount, ↓reduceIte, Nat.mul_one, Nat.zero_add] at hfx
    have hbc' : t'.bvarCount 0 = 1 := hfx.symm.trans hlin.1
    have h1 := absCount_openTmRec t (.fvar x) 0
    have h2 := absCount_openTmRec t' (.fvar x) 0
    simp only [Term.absCount, Nat.mul_zero, Nat.add_zero] at h1 h2
    refine ⟨⟨hbc', isBinderLinear_of_openTmRec_fvar hl'⟩, ?_, ?_⟩
    · simp only [Term.absCount, Term.openTm_eq_openTmRec] at hc ⊢
      omega
    · intro z
      let y := freshNat (insert z L)
      have hy : y ∉ insert z L := freshNat_not_mem _
      have hyz : y ≠ z := fun heq ↦ hy (heq ▸ Finset.mem_insert_self z L)
      have hyL : y ∉ L := fun hm ↦ hy (Finset.mem_insert_of_mem hm)
      have hfz := (ih y hyL (isBinderLinear_openTmRec hlin.2 trivial trivial)).2.2 z
      simpa [Term.openTm_eq_openTmRec, fvarCount_openTmRec, Term.fvarCount, hyz] using hfz
  | pairL _ _ ih =>
    rcases ih hlin.1 with ⟨hl, hc, hf⟩
    exact ⟨⟨hl, hlin.2⟩, by simp only [Term.absCount]; omega,
      fun z ↦ by simp only [Term.fvarCount, hf z]⟩
  | pairR _ _ ih =>
    rcases ih hlin.2 with ⟨hl, hc, hf⟩
    exact ⟨⟨hlin.1, hl⟩, by simp only [Term.absCount]; omega,
      fun z ↦ by simp only [Term.fvarCount, hf z]⟩
  | letPairL _ _ ih =>
    rcases ih hlin.1 with ⟨hl, hc, hf⟩
    exact ⟨⟨hl, hlin.2⟩, by simp only [Term.absCount]; omega,
      fun z ↦ by simp only [Term.fvarCount, hf z]⟩
  | @letPairR L s t t' _ _ ih =>
    let x := freshNat L
    have hxL : x ∉ L := freshNat_not_mem L
    let y := freshNat (insert x L)
    have hy' : y ∉ insert x L := freshNat_not_mem (insert x L)
    have hyL : y ∉ L := fun hm ↦ hy' (Finset.mem_insert_of_mem hm)
    have hxy : x ≠ y := fun heq ↦ hy' (heq ▸ Finset.mem_insert_self x L)
    have hlin_open : (t.openPair (.fvar x) (.fvar y)).IsBinderLinear :=
      isBinderLinear_openTmRec (isBinderLinear_openTmRec hlin.2 trivial trivial) trivial trivial
    rcases ih x y hxL hyL hxy hlin_open with ⟨hl', hc, _⟩
    have h1 : (t.openPair (.fvar x) (.fvar y)).absCount = t.absCount := by
      simp [Term.openPair_eq_openTmRec, absCount_openTmRec, Term.absCount]
    have h2 : (t'.openPair (.fvar x) (.fvar y)).absCount = t'.absCount := by
      simp [Term.openPair_eq_openTmRec, absCount_openTmRec, Term.absCount]
    refine ⟨⟨hlin.1, isBinderLinear_of_openTmRec_fvar (isBinderLinear_of_openTmRec_fvar hl')⟩,
      ?_, ?_⟩
    · simp only [Term.absCount]; omega
    · intro z
      let x' := freshNat (insert z L)
      have hx' : x' ∉ insert z L := freshNat_not_mem _
      have hx'z : x' ≠ z := fun heq ↦ hx' (heq ▸ Finset.mem_insert_self z L)
      have hx'L : x' ∉ L := fun hm ↦ hx' (Finset.mem_insert_of_mem hm)
      let y' := freshNat (insert x' (insert z L))
      have hy'' : y' ∉ insert x' (insert z L) := freshNat_not_mem _
      have hxy' : x' ≠ y' := fun heq ↦ hy'' (heq ▸ Finset.mem_insert_self x' _)
      have hy'z : y' ≠ z := fun heq ↦
        hy'' (by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self z L))
      have hy'L : y' ∉ L := fun hm ↦
        hy'' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      have hfz := (ih x' y' hx'L hy'L hxy'
        (isBinderLinear_openTmRec (isBinderLinear_openTmRec hlin.2 trivial trivial)
          trivial trivial)).2.2 z
      simp only [Term.openPair_eq_openTmRec, fvarCount_openTmRec, Term.fvarCount, hx'z, hy'z,
        ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hfz
      simp only [Term.fvarCount, hfz]

/-- Any `n`-step `StepBeta1` reduction from a binder-linear term satisfies
`t.absCount = t'.absCount + n`, so every reduction sequence to the same normal form has
the exact same length `t.absCount - t'.absCount`. -/
public theorem RelatesInSteps.absCount_eq {t t' : Term} {n : ℕ}
    (h : Relation.RelatesInSteps StepBeta1 t t' n) (hlin : t.IsBinderLinear) :
    t'.IsBinderLinear ∧ t.absCount = t'.absCount + n := by
  induction h with
  | refl => exact ⟨hlin, rfl⟩
  | tail _ _ _ _ hstep ih =>
    rcases ih with ⟨hl_mid, hc_mid⟩
    rcases hstep.absCount_and_linear hl_mid with ⟨hl_end, hc_end, _⟩
    exact ⟨hl_end, by omega⟩

private theorem sum_map_zero {α : Type*} (l : List α) :
    (l.map (fun _ ↦ (0 : ℕ))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ l _ => simp

private theorem sum_perm_indicator (r : ℕ) (π : Equiv.Perm (Fin r)) {j : ℕ}
    (hj0 : j ≠ 0) (hj_lt : j - 1 < r) :
    ((List.finRange r).map (fun k : Fin r ↦ if (π k).val + 1 = j then 1 else 0)).sum = 1 := by
  let target : Fin r := ⟨j - 1, hj_lt⟩
  have hcount : ∀ (l : List (Fin r)), l.Nodup → π.symm target ∈ l →
      (l.map (fun k ↦ if (π k).val + 1 = j then 1 else 0)).sum = 1 := by
    intro l hnd hmem
    induction l with
    | nil => simp at hmem
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases ha : a = π.symm target
      · subst ha
        have hrest : (l.map (fun k ↦ if (π k).val + 1 = j then 1 else 0)).sum = 0 := by
          have hall0 : ∀ k ∈ l, (if (π k).val + 1 = j then 1 else 0) = 0 := by
            intro k hk
            have hne : k ≠ π.symm target := fun heq ↦ hnd.1 (heq ▸ hk)
            have hne' : (π k).val + 1 ≠ j := by
              intro heq
              apply hne
              have hpk : π k = target := by ext; dsimp [target]; omega
              exact (π.eq_symm_apply).mpr hpk
            simp [hne']
          clear ih hnd hmem
          induction l with
          | nil => rfl
          | cons b l ih =>
            simp [hall0 b List.mem_cons_self, ih fun c hc ↦ hall0 c (List.mem_cons_of_mem _ hc)]
        have hval : (π (π.symm target)).val + 1 = j := by
          rw [π.apply_symm_apply]; dsimp [target]; omega
        simp only [hval, ↓reduceIte, hrest]
      · have hne' : (π a).val + 1 ≠ j := by
          intro heq
          apply ha
          have hpa : π a = target := by ext; dsimp [target]; omega
          exact (π.eq_symm_apply).mpr hpa
        have hmem' : π.symm target ∈ l := (List.mem_cons.mp hmem).resolve_left (Ne.symm ha)
        simp [hne', ih hnd.2 hmem']
  exact hcount (List.finRange r) (List.nodup_finRange r) (List.mem_finRange _)

/-- `absCount` of `absN n t` is `t.absCount + n`. -/
@[simp] public theorem absCount_absN (n : ℕ) (t : Term) :
    (Term.absN n t).absCount = t.absCount + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Term.absN_succ, Term.absCount, ih]
    omega

/-- `absCount` of `composeChain`. -/
public theorem absCount_composeChain (fs : List Term) (x : Term) :
    (composeChain fs x).absCount = (fs.map Term.absCount).sum + x.absCount := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [composeChain_cons, Term.absCount, List.map_cons, List.sum_cons, ih]
    omega

/-- `absCount` of `appList`. -/
public theorem absCount_appList (t : Term) (ss : List Term) :
    (Term.appList t ss).absCount = t.absCount + (ss.map Term.absCount).sum := by
  induction ss generalizing t with
  | nil => simp
  | cons s ss ih =>
    simp only [Term.appList_cons, List.map_cons, List.sum_cons, ih, Term.absCount]
    omega

/-- `absCount` of `valComb r i` is `r + 1`. -/
@[simp] public theorem absCount_valComb (r : ℕ) (i : Fin r) :
    (valComb r i).absCount = r + 1 := by
  simp only [valComb_eq_permComb, permComb_eq_absN, absCount_absN, permBody_eq_composeChain,
    absCount_composeChain, List.map_map, Term.absCount]
  have hmap : (List.finRange r).map (Term.absCount ∘ fun k ↦ Term.bvar ((cyclicPerm r i k).val + 1))
      = (List.finRange r).map (fun _ : Fin r ↦ (0 : ℕ)) := rfl
  rw [hmap, sum_map_zero]
  omega

/-- `bvarCount` of `composeChain`. -/
public theorem bvarCount_composeChain (fs : List Term) (x : Term) (k : ℕ) :
    (composeChain fs x).bvarCount k = (fs.map (fun f ↦ f.bvarCount k)).sum + x.bvarCount k := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [composeChain_cons, Term.bvarCount, List.map_cons, List.sum_cons, ih]
    omega

/-- `bvarCount` of `appList`. -/
public theorem bvarCount_appList (t : Term) (ss : List Term) (k : ℕ) :
    (Term.appList t ss).bvarCount k = t.bvarCount k + (ss.map (fun s ↦ s.bvarCount k)).sum := by
  induction ss generalizing t with
  | nil => simp
  | cons s ss ih =>
    simp only [Term.appList_cons, List.map_cons, List.sum_cons, ih, Term.bvarCount]
    omega

/-- `IsBinderLinear` for `absN n t` follows from `t.IsBinderLinear` and `t.bvarCount j = 1`
for every `j < n`. -/
public theorem isBinderLinear_absN {n : ℕ} {t : Term}
    (ht : t.IsBinderLinear) (hcnt : ∀ j < n, t.bvarCount j = 1) :
    (Term.absN n t).IsBinderLinear := by
  have hbvar_absN : ∀ (m k : ℕ), (Term.absN m t).bvarCount k = t.bvarCount (k + m) := by
    intro m
    induction m with
    | zero => intro k; rfl
    | succ m ih =>
      intro k
      simp only [Term.absN_succ, Term.bvarCount, ih]
      congr 1
      omega
  induction n with
  | zero => exact ht
  | succ n ih =>
    refine ⟨?_, ih fun j hj ↦ hcnt j (Nat.lt_succ_of_lt hj)⟩
    rw [hbvar_absN, Nat.zero_add]
    exact hcnt n (Nat.lt_succ_self n)

/-- Every permutation combinator `permComb r π` is binder-linear. -/
public theorem isBinderLinear_permComb (r : ℕ) (π : Equiv.Perm (Fin r)) :
    (permComb r π).IsBinderLinear := by
  refine isBinderLinear_absN ?_ ?_
  · refine (by
      have h : ∀ fs : List Term, (∀ f ∈ fs, f.IsBinderLinear) →
          (composeChain fs (.bvar 0)).IsBinderLinear := by
        intro fs hfs
        induction fs with
        | nil => trivial
        | cons f fs ih =>
          exact ⟨hfs f List.mem_cons_self, ih fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg)⟩
      exact h _ fun f hf ↦ by
        simp only [List.mem_map] at hf; rcases hf with ⟨k, _, rfl⟩; trivial)
  · intro j hj
    simp only [permBody_eq_composeChain, bvarCount_composeChain, List.map_map]
    have hmap : (List.finRange r).map
        ((fun f ↦ f.bvarCount j) ∘ fun k ↦ Term.bvar ((π k).val + 1)) =
        (List.finRange r).map (fun k : Fin r ↦ if (π k).val + 1 = j then 1 else 0) := rfl
    rw [hmap]
    by_cases hj0 : j = 0
    · subst hj0
      have hz : (List.finRange r).map (fun k : Fin r ↦ if (π k).val + 1 = 0 then 1 else 0) =
          (List.finRange r).map (fun _ : Fin r ↦ (0 : ℕ)) := by
        apply List.ext_getElem (by simp)
        intro k _ _; simp
      rw [hz, sum_map_zero]
      rfl
    · have hsum := sum_perm_indicator r π hj0 (by omega)
      rw [hsum]
      simp [Term.bvarCount, Ne.symm hj0]

/-- Every base value `v_i` is binder-linear. -/
public theorem isBinderLinear_valComb (r : ℕ) (i : Fin r) : (valComb r i).IsBinderLinear :=
  isBinderLinear_permComb r (cyclicPerm r i)

/-! ### Constant combinator `const_i` and exact `2r + 2` step count (`main.tex:228-236, 457-458`) -/

/-- Constant one-variable combinator `const_i` (`main.tex:230-235`):
`fun const_i h f_{r-1} ... f_0 x = f_i (... (f_{i+r-1 mod r} (h I ... I x))...)`.
Here `h` is at `bvar (r + 1)`, `f_k` is at `bvar (k + 1)`, and `x` is at `bvar 0`. -/
@[expose] public def constComb (r : ℕ) (i : Fin r) : Term :=
  Term.absN (r + 2)
    (permBody r (cyclicPerm r i)
      (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb)) (.bvar 0)))

/-- `constComb r i` is pure lambda (pair-free). -/
public theorem isPureLambda_constComb (r : ℕ) (i : Fin r) :
    (constComb r i).IsPureLambda := by
  refine Term.isPureLambda_absN (isPureLambda_composeChain ?_ ?_)
  · intro f hf
    simp only [List.mem_map] at hf
    rcases hf with ⟨k, _, rfl⟩
    trivial
  · refine ⟨Term.isPureLambda_appList trivial ?_, trivial⟩
    intro s hs
    rw [List.mem_replicate] at hs
    exact hs.2 ▸ isPureLambda_idComb

/-- `constComb r i` is locally closed. -/
public theorem lc_constComb (r : ℕ) (i : Fin r) : (constComb r i).LC := by
  apply lcAt_absN
  rw [Nat.zero_add]
  refine lcAt_composeChain (n := r + 2) ?_ ?_
  · intro f hf
    simp only [List.mem_map] at hf
    rcases hf with ⟨k, _, rfl⟩
    have hlt := (cyclicPerm r i k).isLt
    exact Term.lcAt_bvar_of_lt (by omega)
  · refine ⟨?_, Term.lcAt_bvar_of_lt (by omega)⟩
    have happ : ∀ (t : Term) (ss : List Term), t.LCAt (r + 2) → (∀ s ∈ ss, s.LCAt (r + 2)) →
        (Term.appList t ss).LCAt (r + 2) := by
      intro t ss ht hss
      induction ss generalizing t with
      | nil => exact ht
      | cons s ss ih =>
        exact ih (.app t s) ⟨ht, hss s List.mem_cons_self⟩
          (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
    refine happ (.bvar (r + 1)) (List.replicate r idComb) (Nat.lt_succ_self (r + 1)) ?_
    intro s hs
    rw [List.mem_replicate] at hs
    exact hs.2 ▸ Term.lcAt_mono lc_idComb (Nat.zero_le _)

/-- `constComb r i` is monomorphically typed with `T_r -> T_r` (`main.tex:235`). -/
public theorem hasMonoType_constComb (r : ℕ) (i : Fin r) :
    HasMonoType [] (constComb r i) (.arr (Ty.baseType r) (Ty.baseType r)) := by
  refine HasTypeGen.abs ∅ (Ty.lc_baseType r) fun h _ ↦ ?_
  refine .allIntro ∅ fun a _ _ ↦ ?_
  rw [Ty.openTy_baseType_body]
  have hty_eq : ∀ n, Ty.iterArr n (.arr (.fvar a) (.fvar a)) (.arr (.fvar a) (.fvar a)) =
      arrowList (List.replicate n (.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a]) (.fvar a) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Ty.iterArr_succ, List.replicate_succ, List.cons_append, arrowList_cons, ih]
  rw [hty_eq r]
  have hlen_ty : (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a]).length = r + 1 := by
    simp
  have hopen_h : (Term.absN (r + 1) (permBody r (cyclicPerm r i)
      (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb)) (.bvar 0)))).openTm (.fvar h) =
      Term.absN (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a]).length
        (permBody r (cyclicPerm r i)
          (.app (Term.appList (.fvar h) (List.replicate r idComb)) (.bvar 0))) := by
    rw [openTm_absN, hlen_ty, openTmRec_permBody_of_le r _ _ _ (le_refl _)]
    have hmap2 : (List.replicate r idComb).map (fun s ↦ s.openTmRec (r + 1) (.fvar h)) =
        List.replicate r idComb := by
      apply List.ext_getElem (by simp)
      intro k hk₁ hk₂
      simp [Term.openTmRec_of_lc lc_idComb]
    simp [Term.openTmRec_appList, hmap2]
  rw [hopen_h]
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
      apply List.ext_getElem (by simp [hfs_len])
      intro k hk₁ hk₂
      rw [getElem_descArgs gs hk₁]
      simp only [List.getElem_map, gs]
      congr 2
      simp only [length_descArgs] at hk₁
      omega
    have hopen : openListDesc ((fs ++ [x]).map Term.fvar)
        (permBody r (cyclicPerm r i)
          (.app (Term.appList (.fvar h) (List.replicate r idComb)) (.bvar 0))) =
        composeChain (((List.finRange r).map fun k ↦
          fs[r - 1 - (cyclicPerm r i k).val]'(by omega)).map Term.fvar)
          (.app (Term.appList (.fvar h) (List.replicate r idComb)) (.fvar x)) := by
      rw [List.map_append, List.map_singleton, ← hdesc]
      simp only [openListDesc_permBody, openListDesc_app, openListDesc_appList, openListDesc_fvar]
      rw [openListDesc_descArgs_zero gs (fun _ ↦ trivial) (.fvar x) trivial]
      have hrep : (List.replicate r idComb).map (openListDesc (descArgs gs ++ [.fvar x])) =
          List.replicate r idComb := by
        apply List.ext_getElem (by simp)
        intro k hk₁ hk₂
        simp [openListDesc_of_lc _ lc_idComb]
      rw [hrep]
      congr 1
      apply List.ext_getElem (by simp)
      intro k hk₁ hk₂
      simp only [List.getElem_map, List.getElem_finRange]
      exact openListDesc_descArgs_succ gs (fun _ ↦ trivial) (.fvar x) trivial _
    rw [hopen]
    have hh_inst : HasMonoType [(h, Ty.baseType r)] (.fvar h)
        (Ty.iterArr r (.arr (.fvar a) (.fvar a)) (.arr (.fvar a) (.fvar a))) :=
      (HasTypeGen.id (mono := true) (x := h) (A := Ty.baseType r)
        (Ty.lc_baseType r)).inst_baseType_fvar
    have hh_appI : HasMonoType [(h, Ty.baseType r)]
        (Term.appList (.fvar h) (List.replicate r idComb)) (.arr (.fvar a) (.fvar a)) := by
      refine hasTypeGen_appList_closed (A := .arr (.fvar a) (.fvar a))
        (args := List.replicate r idComb) ?_ ?_
      · simpa using hh_inst
      · intro s hs
        rw [List.mem_replicate] at hs
        exact hs.2 ▸ hasMonoType_idComb_fvar a
    have hh_appIx : HasMonoType [(h, Ty.baseType r), (x, Ty.fvar a)]
        (.app (Term.appList (.fvar h) (List.replicate r idComb)) (.fvar x)) (.fvar a) :=
      HasTypeGen.app hh_appI (HasTypeGen.id (x := x) (A := .fvar a) trivial) (by simp [hh_ne_x])
    let rev : Equiv.Perm (Fin r) :=
      { toFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
        invFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
        left_inv := fun k ↦ by ext; dsimp only; omega
        right_inv := fun k ↦ by ext; dsimp only; omega }
    let π := cyclicPerm r i
    let πfs : List ℕ := (List.finRange r).map fun k ↦ fs[r - 1 - (π k).val]'(by omega)
    have hperm_fin : ((List.finRange r).map (π.trans rev)).Perm (List.finRange r) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange r).map (π.trans rev).injective)
        (List.nodup_finRange r)]
      intro k
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨(π.trans rev).symm k, (π.trans rev).apply_symm_apply k⟩
    have hmap_fin : (List.finRange r).map (fun k : Fin r ↦ fs[k.val]'(by omega)) = fs := by
      apply List.ext_getElem (by simp [hfs_len])
      intro k hk₁ hk₂; simp
    have hperm_fs : πfs.Perm fs := by
      have h1 := hperm_fin.map (fun k : Fin r ↦ fs[k.val]'(by omega))
      rw [hmap_fin, List.map_map] at h1
      exact h1
    have hnd_πfs : πfs.Nodup := hperm_fs.nodup_iff.mpr hfs_nd
    have hdisj_πfs : ∀ f ∈ πfs, f ∉ ctxDom [(h, Ty.baseType r), (x, Ty.fvar a)] := by
      intro f hf hm
      simp only [ctxDom_cons, ctxDom_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
      have hfm : f ∈ fs := hperm_fs.subset hf
      rcases hm with rfl | rfl
      · exact hh_not_fs hfm
      · exact hx_not_fs hfm
    have hder := hasTypeGen_composeChain_fvars (mono := true) (A := .fvar a) trivial hnd_πfs
      hh_appIx hdisj_πfs
    have hzip : ((fs ++ [x]).zip (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a])) =
        fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)] := by
      have hlen_rep : fs.length = (List.replicate r (Ty.arr (.fvar a) (.fvar a))).length := by
        simp [hfs_len]
      rw [List.zip_append hlen_rep, ← hfs_len, zip_replicate_eq]
      rfl
    have hctx_perm : (πfs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++
          [(h, Ty.baseType r), (x, Ty.fvar a)]).Perm
        (((fs ++ [x]).zip (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a])).reverse ++
          [(h, Ty.baseType r)]) := by
      rw [hzip]
      have h1 : (πfs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++
          [(h, Ty.baseType r), (x, Ty.fvar a)]).Perm
          (fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++
            [(x, Ty.fvar a), (h, Ty.baseType r)]) :=
        (hperm_fs.map _).append (List.Perm.swap _ _ [])
      have h2 : (fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++
          [(x, Ty.fvar a), (h, Ty.baseType r)]).Perm
          ((fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]).reverse ++
            [(h, Ty.baseType r)]) := by
        have h3 : (fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++
            [(x, Ty.fvar a), (h, Ty.baseType r)]) =
            (fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]) ++
              [(h, Ty.baseType r)] := by simp [List.append_assoc]
        rw [h3]
        exact (List.reverse_perm _).symm.append_right _
      exact h1.trans h2
    exact hder.perm hctx_perm

/-- Applying `const_i` to `v_j` reduces to `v_i` in **exactly `2 * r + 2`** `β₁`-steps
(repairing the `2r + 1` figure at `main.tex:458`). -/
public theorem constComb_beta1_steps (r : ℕ) (i j : Fin r) :
    Relation.RelatesInSteps StepBeta1 (.app (constComb r i) (valComb r j))
      (valComb r i) (2 * r + 2) := by
  have hstep1 : StepBeta1 (.app (constComb r i) (valComb r j))
      (Term.absN (r + 1)
        (permBody r (cyclicPerm r i)
          (.app (Term.appList (valComb r j) (List.replicate r idComb)) (.bvar 0)))) := by
    have hlc1 : (Term.absN (r + 1)
        (permBody r (cyclicPerm r i)
          (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb)) (.bvar 0)))).LCAt 1 :=
      lc_constComb r i
    have hhead := CongClosure.head (Beta1Head.beta1 hlc1 (lc_valComb r j))
    have hopen : (Term.absN (r + 1)
        (permBody r (cyclicPerm r i)
          (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb)) (.bvar 0)))).openTm
        (valComb r j) =
        Term.absN (r + 1)
          (permBody r (cyclicPerm r i)
            (.app (Term.appList (valComb r j) (List.replicate r idComb)) (.bvar 0))) := by
      rw [openTm_absN, openTmRec_permBody_of_le r _ _ _ (le_refl _)]
      have hmap2 : (List.replicate r idComb).map (fun s ↦ s.openTmRec (r + 1) (valComb r j)) =
          List.replicate r idComb := by
        apply List.ext_getElem (by simp)
        intro k hk₁ hk₂
        simp [Term.openTmRec_of_lc lc_idComb]
      simp [Term.openTmRec_appList, hmap2]
    rw [hopen] at hhead
    exact hhead
  -- Reduce inside the `r + 1` binders using `closeListDesc` with `xs = List.range (r + 1)`.
  let xs : List ℕ := List.range (r + 1)
  have hnd : xs.Nodup := List.nodup_range
  let body₁ := permBody r (cyclicPerm r i)
    (.app (Term.appList (valComb r j) (List.replicate r idComb)) (.bvar 0))
  let body₂ := permBody r (cyclicPerm r i) (.bvar 0)
  have hfv₁ : body₁.fv = ∅ := by
    have hrep : ∀ s ∈ List.replicate r idComb, s.fv = ∅ := by
      intro s hs; rw [List.mem_replicate] at hs; exact hs.2 ▸ fv_idComb
    have happ : ∀ (t : Term) (ss : List Term), t.fv = ∅ → (∀ s ∈ ss, s.fv = ∅) →
        (Term.appList t ss).fv = ∅ := by
      intro t ss ht hss
      induction ss generalizing t with
      | nil => exact ht
      | cons s ss ih =>
        exact ih (.app t s) (by simp [ht, hss s List.mem_cons_self])
          (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
    simp [body₁, happ _ _ (fv_valComb r j) hrep]
  have hfv₂ : body₂.fv = ∅ := by simp [body₂]
  have hopen_inner : Relation.RelatesInSteps StepBeta1
      (openListDesc (xs.map Term.fvar) body₁) (openListDesc (xs.map Term.fvar) body₂)
      (2 * r + 1) := by
    simp only [body₁, body₂, openListDesc_permBody, openListDesc_app, openListDesc_appList]
    have hvj := openListDesc_of_lc (xs.map Term.fvar) (lc_valComb r j)
    have hrep : (List.replicate r idComb).map (openListDesc (xs.map Term.fvar)) =
        List.replicate r idComb := by
      apply List.ext_getElem (by simp)
      intro k hk₁ hk₂
      simp [openListDesc_of_lc _ lc_idComb]
    have hx0 : openListDesc (xs.map Term.fvar) (.bvar 0) = .fvar r := by
      rw [openListDesc_bvar_lt (fun s hs ↦ by
        simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial) (by simp [xs])]
      simp [xs]
    rw [hvj, hrep, hx0]
    refine RelatesInSteps.beta1_composeChain_arg ?_ (valComb_id_steps r j trivial)
    intro f hf
    simp only [List.mem_map] at hf
    rcases hf with ⟨k, _, rfl⟩
    have hlt : (cyclicPerm r i k).val + 1 < (xs.map Term.fvar).length := by simp [xs]
    rw [openListDesc_bvar_lt (fun s hs ↦ by
      simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial) hlt]
    simp only [List.getElem_map]
    trivial
  have hclose := RelatesInSteps.beta1_closeListDesc xs hopen_inner
  rw [closeListDesc_openListDesc hnd (fun _ _ ↦ by simp [hfv₁]),
    closeListDesc_openListDesc hnd (fun _ _ ↦ by simp [hfv₂])] at hclose
  have hlen_xs : xs.length = r + 1 := List.length_range
  rw [hlen_xs] at hclose
  have htot := Relation.RelatesInSteps.head _ _ _ (2 * r + 1) hstep1 hclose
  have harith : 2 * r + 1 + 1 = 2 * r + 2 := by omega
  simpa [valComb_eq_permComb, permComb_eq_absN, body₁, body₂, harith] using htot

/-- Multi-step `StepBeta1` reduction `const_i v_j ⟶* v_i`. -/
public theorem constComb_beta1 (r : ℕ) (i j : Fin r) :
    Relation.ReflTransGen StepBeta1 (.app (constComb r i) (valComb r j)) (valComb r i) :=
  (constComb_beta1_steps r i j).reflTransGen

/-- `constComb r i` is binder-linear. -/
public theorem isBinderLinear_constComb (r : ℕ) (i : Fin r) :
    (constComb r i).IsBinderLinear := by
  have hlin_id : idComb.IsBinderLinear := ⟨by simp [Term.bvarCount], trivial⟩
  have hlin_rep : ∀ s ∈ List.replicate r idComb, s.IsBinderLinear := by
    intro s hs; rw [List.mem_replicate] at hs; exact hs.2 ▸ hlin_id
  have hlin_appList : ∀ (t : Term) (ss : List Term), t.IsBinderLinear →
      (∀ s ∈ ss, s.IsBinderLinear) → (Term.appList t ss).IsBinderLinear := by
    intro t ss ht hss
    induction ss generalizing t with
    | nil => exact ht
    | cons s ss ih =>
      exact ih (.app t s) ⟨ht, hss s List.mem_cons_self⟩
        (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
  have hlin_chain : ∀ (fs : List Term) (x : Term), (∀ f ∈ fs, f.IsBinderLinear) →
      x.IsBinderLinear → (composeChain fs x).IsBinderLinear := by
    intro fs x hfs hx
    induction fs with
    | nil => exact hx
    | cons f fs ih =>
      exact ⟨hfs f List.mem_cons_self, ih fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg)⟩
  refine isBinderLinear_absN ?_ ?_
  · refine hlin_chain _ _ ?_ ⟨hlin_appList _ _ trivial hlin_rep, trivial⟩
    intro f hf
    simp only [List.mem_map] at hf
    rcases hf with ⟨k, _, rfl⟩
    trivial
  · intro j hj
    simp only [permBody_eq_composeChain, bvarCount_composeChain, List.map_map]
    have hrep0 : ((List.replicate r idComb).map (fun s ↦ s.bvarCount j)).sum = 0 := by
      have hzero : (List.replicate r idComb).map (fun s ↦ s.bvarCount j) =
          (List.replicate r idComb).map (fun _ ↦ (0 : ℕ)) := by
        apply List.ext_getElem (by simp)
        intro k _ _; simp [idComb_eq_abs, Term.bvarCount]
      rw [hzero, sum_map_zero]
    have hmap : (List.finRange r).map
        ((fun f ↦ f.bvarCount j) ∘ fun k ↦ Term.bvar ((cyclicPerm r i k).val + 1)) =
        (List.finRange r).map (fun k : Fin r ↦ if (cyclicPerm r i k).val + 1 = j then 1 else 0) :=
      rfl
    rw [Term.bvarCount, bvarCount_appList, hmap, hrep0, Nat.add_zero]
    by_cases hj0 : j = 0
    · subst hj0
      have hz : (List.finRange r).map
          (fun k : Fin r ↦ if (cyclicPerm r i k).val + 1 = 0 then 1 else 0) =
          (List.finRange r).map (fun _ : Fin r ↦ (0 : ℕ)) := by
        apply List.ext_getElem (by simp)
        intro k _ _; simp
      rw [hz, sum_map_zero]
      simp [Term.bvarCount]
    · by_cases hjr : j = r + 1
      · subst hjr
        have hz : (List.finRange r).map
            (fun k : Fin r ↦ if (cyclicPerm r i k).val + 1 = r + 1 then 1 else 0) =
            (List.finRange r).map (fun _ : Fin r ↦ (0 : ℕ)) := by
          apply List.ext_getElem (by simp)
          intro k hk₁ _
          have hlt := (cyclicPerm r i ⟨k, by simpa using hk₁⟩).isLt
          simp only [List.getElem_map, List.getElem_finRange]
          exact ite_eq_right_iff.mpr fun heq ↦ by omega
        rw [hz, sum_map_zero]
        simp [Term.bvarCount]
      · rw [sum_perm_indicator r (cyclicPerm r i) hj0 (by omega)]
        simp [Term.bvarCount, Ne.symm hj0, Ne.symm hjr]

/-- `absCount` of `constComb r i` is `2 * r + 2`. -/
@[simp] public theorem absCount_constComb (r : ℕ) (i : Fin r) :
    (constComb r i).absCount = 2 * r + 2 := by
  simp only [constComb, absCount_absN, permBody_eq_composeChain, absCount_composeChain,
    List.map_map, Term.absCount, absCount_appList]
  have hrep1 : ((List.replicate r idComb).map Term.absCount).sum = r := by
    have h1 : ∀ k, ((List.replicate k idComb).map Term.absCount).sum = k := by
      intro k
      induction k with
      | zero => rfl
      | succ k _ => simp [List.replicate_succ, idComb_eq_abs, Term.absCount, Nat.add_comm]
    exact h1 r
  have hmap : (List.finRange r).map
      (Term.absCount ∘ fun k ↦ Term.bvar ((cyclicPerm r i k).val + 1)) =
      (List.finRange r).map (fun _ : Fin r ↦ (0 : ℕ)) := rfl
  rw [hmap, sum_map_zero, hrep1]
  omega

/-- Discrepancy #1 (`main.tex:458`): EVERY `StepBeta1` reduction from `const_i v_j` to `v_i`
takes strictly `2 * r + 2` steps, never `2 * r + 1` steps as stated in `main.tex:458`. -/
public theorem constComb_beta1_exact_step_count (r : ℕ) (i j : Fin r) {n : ℕ}
    (h : Relation.RelatesInSteps StepBeta1 (.app (constComb r i) (valComb r j)) (valComb r i) n) :
    n = 2 * r + 2 := by
  have hlin : (Term.app (constComb r i) (valComb r j)).IsBinderLinear :=
    ⟨isBinderLinear_constComb r i, isBinderLinear_valComb r j⟩
  have hc := (RelatesInSteps.absCount_eq h hlin).2
  simp only [Term.absCount, absCount_constComb, absCount_valComb] at hc
  omega

/-- Direct refutation of the `2r + 1` step count claim at `main.tex:458` for all `r ≥ 1`. -/
public theorem constComb_not_two_r_add_one_steps (r : ℕ) (i j : Fin r) :
    ¬ Relation.RelatesInSteps StepBeta1
      (.app (constComb r i) (valComb r j)) (valComb r i) (2 * r + 1) := by
  intro h
  have := constComb_beta1_exact_step_count r i j h
  omega

end Papers.arxiv_2603_25337
