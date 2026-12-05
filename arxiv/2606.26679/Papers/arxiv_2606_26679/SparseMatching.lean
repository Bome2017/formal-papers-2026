module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berglund, Brink van der Merwe,
   Sicheol Sung, "Efficient Regex Matching with Sparse Counting-Sets", arXiv:2606.26679,
   https://arxiv.org/abs/2606.26679, DOI: https://doi.org/10.4204/EPTCS.446.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26679.Matching

/-!
# Sparse Counting-Set Matching Equivalence (Corollary 1)

This module proves **Corollary 1** (`main.tex:1142-1161`): running Algorithm 1 with sparse
counting-sets (`useSparse = true`) in parallel with standard counting-sets (`useSparse = false`)
preserves the statewise sandwich covering invariant `CConfigCovers` across every active transition,
pruning step, and input character, and therefore yields the exact same Boolean acceptance decision.

## Main definitions

- `OptionCovers`, `CConfigCovers`: entrywise and statewise sandwich covering invariants lifted from
  `CountingSet.Covers`.

## Main results

- `corollary_sparse_matching_equiv`: **Corollary 1** (`main.tex:1142-1156`).
- `matchSparseCountingSetM_ret_eq`, `matchSparseCountingSetM_ret_iff`: exact acceptance equivalence
  and language soundness/completeness of sparse Algorithm 1 on every flat c-regex.
-/

public section

namespace Papers.arxiv_2606_26679

open Cslib.Algorithms.Lean CRegex

universe u v

section SparseMatching

variable {A : Type u} {P : Type v}

private abbrev ScopeEntryInv (useSparse : Bool) (r : CRegex P) (c : CounterVar r)
    (s : CountingSet) : Prop :=
  s.WellFormed ∧ s.PosValues ∧ s.low = effLow r c ∧ s.high = effHigh r c ∧
    (useSparse = true → s.IsSparse)

/-- Entrywise sandwich covering on optional counting-sets. -/
@[expose]
def OptionCovers (o o' : Option CountingSet) : Prop :=
  match o, o' with
  | none, none => True
  | some s, some s' => s.Covers s'
  | _, _ => False

/-- Statewise sandwich covering invariant between a standard c-config `f` and its parallel sparse
counterpart `f'`. -/
@[expose]
def CConfigCovers (r : CRegex P) (f f' : CConfig (PosState r)) : Prop :=
  ∀ q : PosState r, OptionCovers (f q) (f' q)

theorem CConfigCovers.refl (r : CRegex P) (f : CConfig (PosState r)) :
    CConfigCovers r f f := fun q ↦ by
  cases f q with
  | none => trivial
  | some s => exact CountingSet.Covers.refl s

theorem isActiveTrans_eq_of_covers (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P}
    {f f' : CConfig (PosState r)}
    (hinv : CConfigInv false r f) (hinv' : CConfigInv true r f')
    (hcov : CConfigCovers r f f') (a : A) (t : Transition (PosState r) P (CounterVar r)) :
    isActiveTrans B r f a t = isActiveTrans B r f' a t := by
  have hq := hcov t.src
  cases hf : f t.src with
  | none =>
    cases hf' : f' t.src with
    | none => rw [isActiveTrans_none hf, isActiveTrans_none hf']
    | some _ => simp [OptionCovers, hf, hf'] at hq
  | some s =>
    cases hf' : f' t.src with
    | none => simp [OptionCovers, hf, hf'] at hq
    | some s' =>
      rw [isActiveTrans_some hf, isActiveTrans_some hf']
      simp only [OptionCovers, hf, hf'] at hq
      have hchk : s.check = s'.check := by
        have hs := hinv t.src s hf
        have hs' := hinv' t.src s' hf'
        cases ho : t.src.bind (owner r) with
        | none => simp only [ho] at hs hs'; rw [hs, hs']
        | some c =>
          simp only [ho] at hs hs'
          exact hq.check_eq hs.1 hs'.1
      rw [hchk]

private theorem mergeIntoM_covers {r : CRegex P} {c : CounterVar r}
    {cur cur' : Option CountingSet} {s s' : CountingSet}
    (hcur : ∀ x, cur = some x → ScopeEntryInv false r c x)
    (hcur' : ∀ x', cur' = some x' → ScopeEntryInv true r c x')
    (hs : ScopeEntryInv false r c s) (hs' : ScopeEntryInv true r c s')
    (hcov_c : OptionCovers cur cur') (hcov_s : s.Covers s') :
    (mergeIntoM false cur s).ret.Covers (mergeIntoM true cur' s').ret := by
  cases cur with
  | none =>
    cases cur' with
    | none => exact hcov_s
    | some _ => cases hcov_c
  | some x =>
    cases cur' with
    | none => cases hcov_c
    | some x' =>
      have hx := hcur x rfl
      have hx' := hcur' x' rfl
      rw [mergeIntoM_some_false, mergeIntoM_some_true]
      exact CountingSet.Covers.merge_sparseMerge hx'.1 hs'.1 (hx'.2.2.2.2 rfl)
        (hs'.2.2.2.2 rfl) (hx.2.2.1.trans hs.2.2.1.symm)
        (hx.2.2.2.1.trans hs.2.2.2.1.symm) hcov_c hcov_s

theorem applyTransM_covers (B : EffectiveBooleanAlgebra A P) {r : CRegex P} (hf : r.IsFlat)
    {f f' g g' : CConfig (PosState r)} {reps : PosState r → ℕ}
    {t : Transition (PosState r) P (CounterVar r)} (ht : t ∈ (positionCA B r).transitions)
    (hinv_f : CConfigInv false r f) (hinv_f' : CConfigInv true r f')
    (hinv_g : CConfigInv false r g) (hinv_g' : CConfigInv true r g')
    (hcov_f : CConfigCovers r f f') (hcov_g : CConfigCovers r g g') :
    CConfigCovers r (applyTransM false r f reps g t).ret
      (applyTransM true r f' reps g' t).ret := by
  intro q
  cases hdst : t.dst.bind (owner r) with
  | none =>
    rw [applyTransM_of_none _ _ _ _ _ hdst, applyTransM_of_none _ _ _ _ _ hdst]
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    by_cases heq : q = t.dst
    · subst heq; simp [OptionCovers, Function.update_self, CountingSet.Covers.refl]
    · simp only [Function.update_of_ne heq]; exact hcov_g q
  | some c =>
    have h1 : (1 : ℕ∞) ≤ effHigh r c := one_le_effHigh_of_bind_owner hdst
    have hg_e : ∀ x, g t.dst = some x → ScopeEntryInv false r c x := fun x hx ↦ by
      have h := hinv_g t.dst x hx; simp only [hdst] at h; exact h
    have hg'_e : ∀ x', g' t.dst = some x' → ScopeEntryInv true r c x' := fun x' hx' ↦ by
      have h := hinv_g' t.dst x' hx'; simp only [hdst] at h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ ↦ h.2.2.2.2 trivial⟩
    cases hta : t.action c with
    | inact =>
      rw [applyTransM_of_some_inact _ _ _ _ _ hdst hta,
        applyTransM_of_some_inact _ _ _ _ _ hdst hta]
      simp only [TimeM.ret_bind, TimeM.ret_pure]; exact hcov_g q
    | reset =>
      rw [applyTransM_of_some_reset _ _ _ _ _ hdst hta,
        applyTransM_of_some_reset _ _ _ _ _ hdst hta]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      by_cases heq : q = t.dst
      · subst heq
        simp only [OptionCovers, Function.update_self]
        have hgc := hcov_g t.dst
        cases hg : g t.dst with
        | none =>
          cases hg' : g' t.dst with
          | none => exact CountingSet.Covers.refl _
          | some _ => simp [OptionCovers, hg, hg'] at hgc
        | some cur =>
          cases hg' : g' t.dst with
          | none => simp [OptionCovers, hg, hg'] at hgc
          | some cur' =>
            simp only [OptionCovers, hg, hg'] at hgc
            have hc := hg_e cur hg
            have hc' := hg'_e cur' hg'
            exact hgc.addOne_sparseAddOne hc'.1 hc.2.1 hc'.2.1 (hc'.2.2.2.1 ▸ h1)
      · simp only [Function.update_of_ne heq]; exact hcov_g q
    | nop =>
      rw [applyTransM_of_some_nop _ _ _ _ _ hdst hta,
        applyTransM_of_some_nop _ _ _ _ _ hdst hta]
      have hsrc : t.src.bind (owner r) = some c :=
        trans_src_owner_of_copyOp B hf ht hdst (Or.inl hta)
      have hfc := hcov_f t.src
      cases hfs : f t.src with
      | none =>
        cases hfs' : f' t.src with
        | none => simp only [TimeM.ret_bind, TimeM.ret_pure]; exact hcov_g q
        | some _ => simp [OptionCovers, hfs, hfs'] at hfc
      | some s₀ =>
        cases hfs' : f' t.src with
        | none => simp [OptionCovers, hfs, hfs'] at hfc
        | some s₀' =>
          simp only [OptionCovers, hfs, hfs'] at hfc
          simp only [TimeM.ret_bind, TimeM.ret_pure]
          by_cases heq : q = t.dst
          · subst heq; simp only [OptionCovers, Function.update_self]
            have hs₀ : ScopeEntryInv false r c s₀ := by
              have h := hinv_f t.src s₀ hfs; simp only [hsrc] at h; exact h
            have hs₀' : ScopeEntryInv true r c s₀' := by
              have h := hinv_f' t.src s₀' hfs'; simp only [hsrc] at h
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ ↦ h.2.2.2.2 trivial⟩
            exact mergeIntoM_covers hg_e hg'_e hs₀ hs₀' (hcov_g t.dst) hfc
          · simp only [Function.update_of_ne heq]; exact hcov_g q
    | inc =>
      rw [applyTransM_of_some_inc _ _ _ _ _ hdst hta,
        applyTransM_of_some_inc _ _ _ _ _ hdst hta]
      have hsrc : t.src.bind (owner r) = some c :=
        trans_src_owner_of_copyOp B hf ht hdst (Or.inr hta)
      have hfc := hcov_f t.src
      cases hfs : f t.src with
      | none =>
        cases hfs' : f' t.src with
        | none => simp only [TimeM.ret_bind, TimeM.ret_pure]; exact hcov_g q
        | some _ => simp [OptionCovers, hfs, hfs'] at hfc
      | some s₀ =>
        cases hfs' : f' t.src with
        | none => simp [OptionCovers, hfs, hfs'] at hfc
        | some s₀' =>
          simp only [OptionCovers, hfs, hfs'] at hfc
          simp only [TimeM.ret_bind, TimeM.ret_pure]
          by_cases heq : q = t.dst
          · subst heq; simp only [OptionCovers, Function.update_self]
            have hs₀ : ScopeEntryInv false r c s₀ := by
              have h := hinv_f t.src s₀ hfs; simp only [hsrc] at h; exact h
            have hs₀' : ScopeEntryInv true r c s₀' := by
              have h := hinv_f' t.src s₀' hfs'; simp only [hsrc] at h
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ ↦ h.2.2.2.2 trivial⟩
            have hs₁ : ScopeEntryInv false r c s₀.inc :=
              ⟨CountingSet.inc_wellFormed hs₀.1, CountingSet.inc_posValues hs₀.1,
                hs₀.2.2.1, hs₀.2.2.2.1, fun h ↦ by cases h⟩
            have hs₁' : ScopeEntryInv true r c s₀'.inc :=
              ⟨CountingSet.inc_wellFormed hs₀'.1, CountingSet.inc_posValues hs₀'.1,
                hs₀'.2.2.1, hs₀'.2.2.2.1, fun _ ↦ CountingSet.inc_isSparse (hs₀'.2.2.2.2 rfl)⟩
            exact mergeIntoM_covers hg_e hg'_e hs₁ hs₁' (hcov_g t.dst) (hfc.inc hs₀.1 hs₀'.1)
          · simp only [Function.update_of_ne heq]; exact hcov_g q

theorem applyTransListM_covers (B : EffectiveBooleanAlgebra A P) {r : CRegex P} (hf : r.IsFlat)
    {f f' g g' : CConfig (PosState r)} {reps : PosState r → ℕ}
    {ts : List (Transition (PosState r) P (CounterVar r))}
    (hts : ∀ t ∈ ts, t ∈ (positionCA B r).transitions)
    (hinv_f : CConfigInv false r f) (hinv_f' : CConfigInv true r f')
    (hinv_g : CConfigInv false r g) (hinv_g' : CConfigInv true r g')
    (hcov_f : CConfigCovers r f f') (hcov_g : CConfigCovers r g g') :
    CConfigCovers r (applyTransListM false r f reps g ts).ret
      (applyTransListM true r f' reps g' ts).ret := by
  induction ts generalizing g g' with
  | nil => exact hcov_g
  | cons t ts ih =>
    simp only [applyTransListM_cons, TimeM.ret_bind]
    exact ih (fun t' ht' ↦ hts t' (List.mem_cons_of_mem _ ht'))
      (applyTransM_inv false B hf (hts t List.mem_cons_self) hinv_f hinv_g)
      (applyTransM_inv true B hf (hts t List.mem_cons_self) hinv_f' hinv_g')
      (applyTransM_covers B hf (hts t List.mem_cons_self) hinv_f hinv_f' hinv_g hinv_g'
        hcov_f hcov_g)

theorem prune_covers {r : CRegex P} {g g' : CConfig (PosState r)}
    (hinv : CConfigInv false r g) (hinv' : CConfigInv true r g')
    (hcov : CConfigCovers r g g') :
    CConfigCovers r (CConfig.prune g) (CConfig.prune g') := by
  intro q
  have hq := hcov q
  cases hg : g q with
  | none =>
    cases hg' : g' q with
    | none => rw [CConfig.prune_none hg, CConfig.prune_none hg']; trivial
    | some _ => simp [OptionCovers, hg, hg'] at hq
  | some s =>
    cases hg' : g' q with
    | none => simp [OptionCovers, hg, hg'] at hq
    | some s' =>
      rw [CConfig.prune_some hg, CConfig.prune_some hg']
      simp only [OptionCovers, hg, hg'] at hq
      have hemp_eq : s.list.isEmpty = s'.list.isEmpty := by
        have hs := hinv q s hg; have hs' := hinv' q s' hg'
        cases ho : q.bind (owner r) with
        | none => simp only [ho] at hs hs'; rw [hs, hs']
        | some c =>
          simp only [ho] at hs hs'
          have hne := hq.nonempty_iff hs.1 hs'.1
          cases hl : s.list <;> cases hl' : s'.list <;> simp [hl, hl'] at hne ⊢
      rw [hemp_eq]; split_ifs <;> [trivial; exact hq]

theorem stepCConfigM_covers (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    {f f' : CConfig (PosState r)}
    (hinv : CConfigInv false r f) (hinv' : CConfigInv true r f')
    (hcov : CConfigCovers r f f') (a : A) :
    CConfigCovers r (stepCConfigM false B r f a).ret (stepCConfigM true B r f' a).ret := by
  have hact_eq : (positionCA B r).transitions.filter (isActiveTrans B r f a) =
      (positionCA B r).transitions.filter (isActiveTrans B r f' a) :=
    List.filter_congr (fun t _ ↦ isActiveTrans_eq_of_covers B hinv hinv' hcov a t)
  rw [stepCConfigM_ret, stepCConfigM_ret, ← hact_eq]
  have hsub : ∀ t ∈ (positionCA B r).transitions.filter (isActiveTrans B r f a),
      t ∈ (positionCA B r).transitions := fun t ht ↦ (List.mem_filter.mp ht).1
  exact prune_covers
    (applyTransListM_inv false B hf hsub hinv (fun _ _ h ↦ by cases h))
    (applyTransListM_inv true B hf hsub hinv' (fun _ _ h ↦ by cases h))
    (applyTransListM_covers B hf hsub hinv hinv' (fun _ _ h ↦ by cases h)
      (fun _ _ h ↦ by cases h) hcov (CConfigCovers.refl r _))

theorem runCConfigLoopM_covers (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    {f f' : CConfig (PosState r)}
    (hinv : CConfigInv false r f) (hinv' : CConfigInv true r f')
    (hcov : CConfigCovers r f f') (w : List A) :
    CConfigCovers r (runCConfigLoopM false B r f w).ret
      (runCConfigLoopM true B r f' w).ret := by
  induction w generalizing f f' with
  | nil => exact hcov
  | cons a w ih =>
    simp only [runCConfigLoopM_cons, TimeM.ret_bind]
    exact ih (stepCConfigM_inv false B hf hinv a) (stepCConfigM_inv true B hf hinv' a)
      (stepCConfigM_covers B hf hinv hinv' hcov a)

theorem acceptsCConfigM_eq_of_covers (B : EffectiveBooleanAlgebra A P) {r : CRegex P}
    {f f' : CConfig (PosState r)}
    (hinv : CConfigInv false r f) (hinv' : CConfigInv true r f')
    (hcov : CConfigCovers r f f') :
    (acceptsCConfigM B r f).ret = (acceptsCConfigM B r f').ret := by
  rw [acceptsCConfigM_ret, acceptsCConfigM_ret]
  apply congrArg (List.any (allPosStateList r))
  funext q; congr 1
  have hq := hcov q
  cases hf : f q <;> cases hf' : f' q <;> simp only [OptionCovers, hf, hf'] at hq
  · rfl
  · have hs := hinv q _ hf; have hs' := hinv' q _ hf'
    cases ho : q.bind (owner r) with
    | none => simp only [ho] at hs hs'; rw [hs, hs']
    | some c => simp only [ho] at hs hs'; exact hq.check_eq hs.1 hs'.1

/-- **Corollary 1** (`main.tex:1142-1156`): running Algorithm 1 with standard counting-sets and in
parallel with sparse counting-sets on the position CA of a flat c-regex `r` yields c-configs
`g, g'` such that `initCConfig r ⇒_w g`, `g` and `g'` satisfy the statewise sandwich covering
invariant, and `g` represents a final super-configuration iff `g'` accepts. -/
theorem corollary_sparse_matching_equiv (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat) (w : List A) :
    let g := (runCConfigM false B r w).ret
    let g' := (runCConfigM true B r w).ret
    CConfig.StepRel (positionCA B r) (initCConfig r) w g ∧
    CConfigCovers r g g' ∧
    (acceptsCConfigM B r g).ret = (acceptsCConfigM B r g').ret := by
  have hrep := runCConfigM_standard_represents B hf w
  have hcov : CConfigCovers r (runCConfigM false B r w).ret (runCConfigM true B r w).ret := by
    rw [runCConfigM_ret, runCConfigM_ret]
    exact runCConfigLoopM_covers B hf (initCConfig_inv false r) (initCConfig_inv true r)
      (CConfigCovers.refl r _) w
  have hacc := acceptsCConfigM_eq_of_covers B (runCConfigM_inv false B hf w)
    (runCConfigM_inv true B hf w) hcov
  exact ⟨⟨(positionCA B r).initSuperConfig,
    (positionCA B r).superRun w (positionCA B r).initSuperConfig,
    rfl, initCConfig_represents B hf, hrep⟩, hcov, hacc⟩

/-- Sparse Algorithm 1 returns the exact same Boolean decision as standard Algorithm 1. -/
theorem matchSparseCountingSetM_ret_eq (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat) (w : List A) :
    (matchSparseCountingSetM B r w).ret = (matchCountingSetM B r w).ret := by
  rw [matchSparseCountingSetM_ret, matchCountingSetM_ret]
  exact (corollary_sparse_matching_equiv B hf w).2.2.symm

/-- Soundness and completeness of Algorithm 1 with sparse counting-sets on every flat c-regex
(`main.tex:1142-1156`, `1179-1184`). -/
theorem matchSparseCountingSetM_ret_iff (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat) (w : List A) :
    (matchSparseCountingSetM B r w).ret = true ↔ w ∈ r.language B := by
  rw [matchSparseCountingSetM_ret_eq B hf w, matchCountingSetM_ret_iff B hf w]

end SparseMatching

end Papers.arxiv_2606_26679
