module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Niederhauser, Aart Middeldorp,
   "Towards an HRS Category in TermCOMP", arXiv:2606.25448, https://arxiv.org/abs/2606.25448.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25448.Rewriting

/-! # Main Results: Lemmas 2–5, Theorem 1, and Corollary 1

This module proves all remaining formal claims of Niederhauser and Middeldorp,
*Towards an HRS Category in TermCOMP* (`arXiv:2606.25448`):

* **Lemma 2** (`lem:lhs`, `main.tex:837-887`): `lhs_metaSubst_mem_betaEtaLongNF`.
* **Lemma 3** (`lem:metasubstbelnf`, `main.tex:889-927`): `im_metaSubst_subset_betaEtaLongNF`.
* **Lemma 4** (`lem:minuslam`, `main.tex:929-978`): `lhs_toMetaSubst_toSubst_betaEtaLongNF` (and
  general `term_toMetaSubst_toSubst_betaEtaLongNF`).
* **Lemma 5** (`lem:both`, `main.tex:987-1066`): `metaSubst_betaNF_eq_toSubst_betaNF`.
* **Theorem 1** (`thm:main`, `main.tex:823-828, 1070-1102`): `stmrs_betaNorm_iff_eprs`.
* **Corollary 1** (`cor:result`, `main.tex:1115-1121`): `terminating_betaNorm_stmrs_iff_eprs`.
-/

public section

namespace Papers.arxiv_2606_25448

open Cslib.LambdaCalculus.LocallyNameless.Stlc

universe u v w

/-! ### Auxiliary Lemmas on Arity Congruence, Head-App Substitution, and `absList` -/

section Helpers

variable {S : Type u} {F : Type v} {V : Type w}

/-- `IsWellBehavedTerm` depends only on the values of `ar` on `W`. -/
theorem IsWellBehavedTerm.congr_ar [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar₁ ar₂ : V → ℕ} (har : ∀ x ∈ W, ar₁ x = ar₂ x) {t : TTerm S F V}
    (h : IsWellBehavedTerm sig W ar₁ t) : IsWellBehavedTerm sig W ar₂ t := by
  induction h with
  | abs σ τ M L ht _ ih => exact .abs σ τ M L ht ih
  | headApp h args ι hnot ht _ ih => exact .headApp h args ι hnot ht ih
  | varApp x args τ hxW ht h1 _ _ ih1 ih2 =>
    have heq := har x hxW
    exact .varApp x args τ hxW ht (fun i hi hlt ↦ h1 i hi (heq ▸ hlt))
      (fun i hi hlt t ht' ↦ ih1 i hi (heq ▸ hlt) t ht')
      (fun i hi hge ↦ ih2 i hi (heq ▸ hge))

/-- `IsQuasiWellBehavedTerm` depends only on the values of `ar` on `W`. -/
theorem IsQuasiWellBehavedTerm.congr_ar [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar₁ ar₂ : V → ℕ} (har : ∀ x ∈ W, ar₁ x = ar₂ x) {t : TTerm S F V}
    (h : IsQuasiWellBehavedTerm sig W ar₁ t) : IsQuasiWellBehavedTerm sig W ar₂ t := by
  induction h with
  | abs σ τ M L ht _ ih => exact .abs σ τ M L ht ih
  | headApp h args ι hnot ht _ ih => exact .headApp h args ι hnot ht ih
  | varAppAll x args τ hxW ht _ ih => exact .varAppAll x args τ hxW ht ih
  | varAppHead x args τ hxW ht h1 _ _ ih1 ih2 =>
    have heq := har x hxW
    exact .varAppHead x args τ hxW ht (fun i hi hlt ↦ h1 i hi (heq ▸ hlt))
      (fun i hi hlt t ht' ↦ ih1 i hi (heq ▸ hlt) t ht')
      (fun i hi hge ↦ ih2 i hi (heq ▸ hge))

/-- Substituting non-abstraction head applications whose arguments are in
$\mathrm{NF}(\beta\eta^{-1})$ preserves $\mathrm{NF}(\beta\eta^{-1})$. -/
private theorem psubst_headApps_isBetaEtaLongNF {sig : Signature S F V}
    {u : TTerm S F V} (hu : IsBetaEtaLongNF sig u) {σ : V → TTerm S F V}
    (hσty : ∀ z, HasType sig (σ z) (sig.tyV z))
    (hσhd : ∀ z, ∃ (hd : F ⊕ V) (ts : List (TTerm S F V)),
      σ z = (TTerm.fvar hd).multiApp ts ∧ ∀ t ∈ ts, IsBetaEtaLongNF sig t) :
    IsBetaEtaLongNF sig (u.psubst σ) := by
  classical
  have hσlc : ∀ z, (σ z).LC := fun z ↦ (hσty z).lc
  induction hn : u.size using Nat.strong_induction_on generalizing u σ with
  | ind n ih =>
    rcases hu.cases_spine with ⟨α, β, M, rfl, ht⟩ | ⟨hd, vs, ι, rfl, ht, hvs⟩
    · obtain ⟨z, hzτ, hznot⟩ := sig.exists_fresh_var α (M.fvVars ∪ (M.psubst σ).fvVars)
      have hzM : z ∉ M.fvVars := fun hm ↦ hznot (Finset.mem_union_left _ hm)
      have hzM' : z ∉ (M.psubst σ).fvVars := fun hm ↦ hznot (Finset.mem_union_right _ hm)
      let σ' : V → TTerm S F V := fun w ↦ if w = z then .fvar (.inr z) else σ w
      have hσ'ty : ∀ w, HasType sig (σ' w) (sig.tyV w) := fun w ↦ by
        by_cases hwz : w = z
        · subst hwz; simp only [σ', ↓reduceIte]; exact HasType.fvar (.inr w)
        · simp only [σ', hwz, ↓reduceIte]; exact hσty w
      have hσ'hd : ∀ w, ∃ (hd : F ⊕ V) (ts : List (TTerm S F V)),
          σ' w = (TTerm.fvar hd).multiApp ts ∧ ∀ t ∈ ts, IsBetaEtaLongNF sig t := fun w ↦ by
        by_cases hwz : w = z
        · subst hwz; exact ⟨.inr w, [], by simp [σ'], by simp⟩
        · simpa [σ', hwz] using hσhd w
      have hsz : (M.open' (.fvar (.inr z))).size < n := by
        rw [TTerm.size_open_fvar, ← hn]; simp
      have hbody := ih _ hsz (hu.abs_inv z hzτ hzM) hσ'ty hσ'hd (fun w ↦ (hσ'ty w).lc) rfl
      rw [TTerm.psubst_open_var σ' (fun w ↦ (hσ'ty w).lc) z (by simp [σ']) M] at hbody
      have hcongr : M.psubst σ' = M.psubst σ :=
        TTerm.psubst_congr fun w hw ↦ by simp [σ', show w ≠ z from fun h ↦ hzM (h ▸ hw)]
      rw [hcongr] at hbody
      have hbody_ty : HasType sig ((M.psubst σ).open' (.fvar (.inr z))) β := by
        obtain ⟨β', heq, hty_b⟩ := (ht.psubst hσty).abs_inv
        cases (Ty.arrow.inj heq).2
        exact hty_b z hzτ hzM'
      exact IsBetaEtaLongNF.abs_of_var hzτ hzM' hbody_ty hbody
    · rw [TTerm.psubst_multiApp]
      have ht' : HasType sig (((TTerm.fvar hd).psubst σ).multiApp (vs.map (·.psubst σ)))
          (.base ι) := by
        rw [← TTerm.psubst_multiApp]; exact ht.psubst hσty
      have hvs' : ∀ b ∈ vs.map (·.psubst σ), IsBetaEtaLongNF sig b := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
        exact ih a.size (by rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ ha) (hvs a ha)
          hσty hσhd hσlc rfl
      cases hd with
      | inl f =>
        exact IsBetaEtaLongNF.fvar_multiApp_iff.mpr ⟨⟨ι, ht'⟩, hvs'⟩
      | inr z =>
        obtain ⟨hd', ts, hzeq, hts⟩ := hσhd z
        simp only [TTerm.psubst_var, hzeq, ← TTerm.multiApp_append] at ht' ⊢
        refine IsBetaEtaLongNF.fvar_multiApp_iff.mpr ⟨⟨ι, ht'⟩, fun b hb ↦ ?_⟩
        rcases List.mem_append.mp hb with hbt | hbv
        · exact hts b hbt
        · exact hvs' b hbv

/-- Converse direction for Lemma 3: if substituting non-abstraction head applications for variables
in a well-typed term $u$ yields a term in $\mathrm{NF}(\beta\eta^{-1})$, then
$u \in \mathrm{NF}(\beta\eta^{-1})$. -/
private theorem isBetaEtaLongNF_of_psubst_headApps {sig : Signature S F V}
    {u : TTerm S F V} {τ : Ty S} (ht : HasType sig u τ) {σ : V → TTerm S F V}
    (hσty : ∀ z, HasType sig (σ z) (sig.tyV z))
    (hσhd : ∀ z, ∃ (hd : F ⊕ V) (ts : List (TTerm S F V)), σ z = (TTerm.fvar hd).multiApp ts)
    (hbel : IsBetaEtaLongNF sig (u.psubst σ)) :
    IsBetaEtaLongNF sig u := by
  classical
  have hσlc : ∀ z, (σ z).LC := fun z ↦ (hσty z).lc
  induction hn : u.size using Nat.strong_induction_on generalizing u τ σ with
  | ind n ih =>
    have hdecomp := u.multiApp_spineHead_spineArgs
    have hhd_is := u.isHeadTerm_spineHead
    generalize hsh : u.spineHead = sh at hdecomp hhd_is
    generalize hsa : u.spineArgs = sa at hdecomp
    rw [← hdecomp] at ht hbel hn ⊢
    cases sh with
    | bvar _ =>
      obtain ⟨_, hbad, _⟩ := HasType.multiApp_iff.mp ht
      cases hbad
    | app _ _ => exact hhd_is.elim
    | abs α M =>
      cases sa with
      | nil =>
        rw [TTerm.multiApp_nil] at ht hbel hn ⊢
        obtain ⟨β, rfl, hbody_ty⟩ := ht.abs_inv
        obtain ⟨z, hzτ, hznot⟩ := sig.exists_fresh_var α (M.fvVars ∪ (M.psubst σ).fvVars)
        have hzM : z ∉ M.fvVars := fun hm ↦ hznot (Finset.mem_union_left _ hm)
        have hzM' : z ∉ (M.psubst σ).fvVars := fun hm ↦ hznot (Finset.mem_union_right _ hm)
        let σ' : V → TTerm S F V := fun w ↦ if w = z then .fvar (.inr z) else σ w
        have hσ'ty : ∀ w, HasType sig (σ' w) (sig.tyV w) := fun w ↦ by
          by_cases hwz : w = z
          · subst hwz; simp only [σ', ↓reduceIte]; exact HasType.fvar (.inr w)
          · simp only [σ', hwz, ↓reduceIte]; exact hσty w
        have hσ'hd : ∀ w, ∃ (hd : F ⊕ V) (ts : List (TTerm S F V)),
            σ' w = (TTerm.fvar hd).multiApp ts := fun w ↦ by
          by_cases hwz : w = z
          · subst hwz; exact ⟨.inr w, [], by simp [σ']⟩
          · simpa [σ', hwz] using hσhd w
        have hbody_bel : IsBetaEtaLongNF sig ((M.open' (.fvar (.inr z))).psubst σ') := by
          rw [TTerm.psubst_open_var σ' (fun w ↦ (hσ'ty w).lc) z (by simp [σ']) M]
          have hcongr : M.psubst σ' = M.psubst σ :=
            TTerm.psubst_congr fun w hw ↦ by simp [σ', show w ≠ z from fun h ↦ hzM (h ▸ hw)]
          rw [hcongr]
          exact hbel.abs_inv z hzτ hzM'
        have hsz : (M.open' (.fvar (.inr z))).size < n := by
          rw [TTerm.size_open_fvar, ← hn]; simp
        have hres := ih _ hsz (hbody_ty z hzτ hzM) hσ'ty hσ'hd hbody_bel (fun w ↦ (hσ'ty w).lc) rfl
        exact IsBetaEtaLongNF.abs_of_var hzτ hzM (hbody_ty z hzτ hzM) hres
      | cons a as =>
        rw [TTerm.psubst_multiApp] at hbel
        exact (IsBetaNF.not_abs_multiApp (by simp) hbel.lc hbel.1).elim
    | fvar h =>
      rw [TTerm.psubst_multiApp] at hbel
      obtain ⟨σs, _, hfa⟩ := HasType.multiApp_iff.mp ht
      have ht_sub : HasType sig (((TTerm.fvar h).psubst σ).multiApp (sa.map (·.psubst σ))) τ := by
        rw [← TTerm.psubst_multiApp]; exact ht.psubst hσty
      have hsort_and_args : (∃ ι, τ = .base ι) ∧
          ∀ a ∈ sa, IsBetaEtaLongNF sig (a.psubst σ) := by
        cases h with
        | inl f =>
          obtain ⟨⟨ι, hι⟩, hargs_bel⟩ := IsBetaEtaLongNF.fvar_multiApp_iff.mp hbel
          exact ⟨⟨ι, ht_sub.unique hι⟩, fun a ha ↦ hargs_bel _ (List.mem_map_of_mem ha)⟩
        | inr z =>
          obtain ⟨hd', ts, hzeq⟩ := hσhd z
          simp only [TTerm.psubst_var, hzeq, ← TTerm.multiApp_append] at hbel ht_sub
          obtain ⟨⟨ι, hι⟩, hargs_bel⟩ := IsBetaEtaLongNF.fvar_multiApp_iff.mp hbel
          exact ⟨⟨ι, ht_sub.unique hι⟩, fun a ha ↦
            hargs_bel _ (List.mem_append_right _ (List.mem_map_of_mem ha))⟩
      obtain ⟨⟨ι, rfl⟩, hargs_bel⟩ := hsort_and_args
      refine IsBetaEtaLongNF.fvar_multiApp_iff.mpr ⟨⟨ι, ht⟩, fun a ha ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      have hti := (List.forall₂_iff_get.mp hfa).2 i hi (hfa.length_eq ▸ hi)
      have hsz : sa[i].size < n := by
        rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ (List.getElem_mem hi)
      exact ih _ hsz hti hσty hσhd (hargs_bel _ (List.getElem_mem hi)) hσlc rfl

/-- Closing back `openBvars ys u ∈ NF(βη⁻¹)` gives `absList σs u ∈ NF(βη⁻¹)`. -/
private theorem isBetaEtaLongNF_absList_of_openBvars [DecidableEq V] {sig : Signature S F V}
    {σs : List (Ty S)} {τ : Ty S} {u : TTerm S F V} {ys : List V}
    (hty : HasType sig (TTerm.absList σs u) (arrowList σs τ))
    (hlen : ys.length = σs.length)
    (hty_ys : ∀ i (hi : i < ys.length), sig.tyV ys[i] = σs[i]'(hlen ▸ hi))
    (hnodup : ys.Nodup) (hfresh : ∀ y ∈ ys, y ∉ u.fvVars)
    (hbel : IsBetaEtaLongNF sig (openBvars ys u)) :
    IsBetaEtaLongNF sig (TTerm.absList σs u) := by
  induction σs generalizing ys u with
  | nil =>
    cases ys with
    | nil => simpa using hbel
    | cons _ _ => simp at hlen
  | cons σ σs' ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [TTerm.absList_cons, arrowList_cons] at hty
      have hyτ : sig.tyV y = σ := hty_ys 0 (by simp)
      have hy_not_abs : y ∉ (TTerm.absList σs' u).fvVars := by
        have hfv : (TTerm.absList σs' u).fvVars = u.fvVars := by
          clear hty hlen hty_ys hnodup hfresh hbel ih
          induction σs' with
          | nil => rfl
          | cons _ _ _ => simp [TTerm.absList_cons, TTerm.fvVars_abs]
        rw [hfv]
        exact hfresh y List.mem_cons_self
      obtain ⟨τ', heq, hbody_ty⟩ := hty.abs_inv
      cases (Ty.arrow.inj heq).2
      have hbody_ty' := hbody_ty y hyτ hy_not_abs
      have hopen : (TTerm.absList σs' u).open' (.fvar (.inr y)) =
          TTerm.absList σs' (u.openRec σs'.length (.fvar (.inr y))) := by
        simpa [TTerm.open'_eq_openRec] using absList_openRec σs' u 0 (.fvar (.inr y))
      rw [hopen] at hbody_ty'
      have hnodup' : ys'.Nodup := (List.nodup_cons.mp hnodup).2
      have hynot_ys' : y ∉ ys' := (List.nodup_cons.mp hnodup).1
      have hfresh' : ∀ z ∈ ys', z ∉ (u.openRec σs'.length (.fvar (.inr y))).fvVars := by
        intro z hz hm
        have hsub := TTerm.fvVars_openRec_subset u (.fvar (.inr y)) σs'.length hm
        simp only [Finset.mem_union, TTerm.fvVars_var, Finset.mem_singleton] at hsub
        rcases hsub with hzu | rfl
        · exact hfresh z (List.mem_cons_of_mem _ hz) hzu
        · exact hynot_ys' hz
      have hty_ys' : ∀ i (hi : i < ys'.length), sig.tyV ys'[i] = σs'[i]'(hlen ▸ hi) :=
        fun i hi ↦ hty_ys (i + 1) (by simp [hi])
      have hu_lc : u.LcAt (0 + ys'.length + 1) = true := by
        have h1 := (lcAt_absList_iff (σ :: σs') u 0).mp hty.lc
        simpa [hlen] using h1
      have heq_open : openBvars (y :: ys') u =
          openBvars ys' (u.openRec σs'.length (.fvar (.inr y))) := by
        rw [openBvars_cons]
        have hsub := substBvars_cons_eq_openRec (TTerm.lc_fvar (.inr y))
          (ys'.map (fun z ↦ .fvar (.inr z))) 0 (by simpa using hu_lc)
        rw [Nat.zero_add, List.length_map, hlen] at hsub
        exact hsub
      rw [heq_open] at hbel
      have hrec := ih hbody_ty' hlen hty_ys' hnodup' hfresh' hbel
      rw [← hopen] at hrec hbody_ty'
      exact IsBetaEtaLongNF.abs_of_var hyτ hy_not_abs hbody_ty' hrec

/-- Helper building a finite variable assignment `V → TTerm S F V` mapping distinct `ys[i]` to
`vals[i]` and every other variable to itself. -/
private def mkSubstFun [DecidableEq V] :
    List V → List (TTerm S F V) → V → TTerm S F V
  | [], _, z => .fvar (.inr z)
  | _, [], z => .fvar (.inr z)
  | y :: ys, v :: vs, z => if z = y then v else mkSubstFun ys vs z

private theorem mkSubstFun_getElem [DecidableEq V] {ys : List V} {vals : List (TTerm S F V)}
    (hlen : vals.length = ys.length) (hnodup : ys.Nodup) :
    ∀ i (hi : i < ys.length), mkSubstFun ys vals ys[i] = vals[i]'(hlen ▸ hi) := by
  induction ys generalizing vals with
  | nil => intro i hi; simp at hi
  | cons y ys ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hynot, hnodup'⟩ := List.nodup_cons.mp hnodup
      intro i hi
      cases i with
      | zero => simp [mkSubstFun]
      | succ j =>
        have hj : j < ys.length := Nat.lt_of_succ_lt_succ hi
        have hne : ys[j] ≠ y := fun heq ↦ hynot (heq ▸ List.getElem_mem hj)
        simp only [List.getElem_cons_succ, mkSubstFun, hne, ↓reduceIte]
        exact ih hlen hnodup' j hj

private theorem mkSubstFun_notMem [DecidableEq V] {ys : List V} {vals : List (TTerm S F V)}
    {z : V} (hz : z ∉ ys) : mkSubstFun ys vals z = .fvar (.inr z) := by
  induction ys generalizing vals with
  | nil => rfl
  | cons y ys ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      have hne : z ≠ y := fun heq ↦ hz (heq ▸ List.mem_cons_self)
      have hz' : z ∉ ys := fun hm ↦ hz (List.mem_cons_of_mem _ hm)
      simp [mkSubstFun, hne, ih hz']

private theorem mkSubstFun_hasType [DecidableEq V] {sig : Signature S F V}
    {ys : List V} {vals : List (TTerm S F V)} {σs : List (Ty S)}
    (hlen : ys.length = σs.length)
    (hty_ys : ∀ i (hi : i < ys.length), sig.tyV ys[i] = σs[i]'(hlen ▸ hi))
    (hfa : List.Forall₂ (HasType sig) vals σs) :
    ∀ z : V, HasType sig (mkSubstFun ys vals z) (sig.tyV z) := by
  induction ys generalizing vals σs with
  | nil => intro z; exact HasType.fvar (.inr z)
  | cons y ys ih =>
    cases σs with
    | nil => simp at hlen
    | cons σ σs' =>
      cases hfa with
      | cons hv hfa' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        intro z
        by_cases hzy : z = y
        · subst hzy
          simp only [mkSubstFun, ↓reduceIte]
          have hyσ : sig.tyV z = σ := hty_ys 0 (by simp)
          rwa [hyσ]
        · simp only [mkSubstFun, hzy, ↓reduceIte]
          exact ih hlen (fun i hi ↦ hty_ys (i + 1) (by simp [hi])) hfa' z

private theorem mkSubstFun_mem_or_fvar [DecidableEq V] {ys : List V} {vals : List (TTerm S F V)}
    (z : V) : mkSubstFun ys vals z = .fvar (.inr z) ∨ mkSubstFun ys vals z ∈ vals := by
  induction ys generalizing vals with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    cases vals with
    | nil => exact Or.inl rfl
    | cons v vs =>
      by_cases hzy : z = y
      · subst hzy; exact Or.inr (by simp [mkSubstFun])
      · simp only [mkSubstFun, hzy, ↓reduceIte]
        rcases ih (vals := vs) with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Helper: variables of any subterm in `args` of a head application are contained in the free
variables of the head application. -/
private theorem fvVars_mem_multiApp_subset [DecidableEq V] {hd : TTerm S F V}
    {args : List (TTerm S F V)} {a : TTerm S F V} (ha : a ∈ args) :
    a.fvVars ⊆ (hd.multiApp args).fvVars := by
  induction args using List.reverseRecOn with
  | nil => cases ha
  | append_singleton ps p ih =>
    rw [TTerm.multiApp_tail, TTerm.fvVars_app]
    rcases List.mem_append.mp ha with hpa | hlast
    · exact Finset.Subset.trans (ih hpa) Finset.subset_union_left
    · rw [List.mem_singleton] at hlast; subst hlast
      exact Finset.subset_union_right

private theorem fvVars_fvar_multiApp_mem [DecidableEq V] {h : F ⊕ V}
    {args : List (TTerm S F V)} {x : V} (hx : x ∈ ((TTerm.fvar h).multiApp args).fvVars) :
    h = .inr x ∨ ∃ a ∈ args, x ∈ a.fvVars := by
  induction args using List.reverseRecOn with
  | nil =>
    rw [TTerm.multiApp_nil] at hx
    cases h with
    | inl _ => simp [TTerm.fvVars_fun] at hx
    | inr w =>
      simp only [TTerm.fvVars_var, Finset.mem_singleton] at hx
      exact Or.inl (congrArg Sum.inr hx.symm)
  | append_singleton ps p ih =>
    rw [TTerm.multiApp_tail, TTerm.fvVars_app, Finset.mem_union] at hx
    rcases hx with hxp | hxl
    · rcases ih hxp with rfl | ⟨a, ha, hxa⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, List.mem_append_left _ ha, hxa⟩
    · exact Or.inr ⟨p, List.mem_append_right _ (List.mem_singleton_self p), hxl⟩

end Helpers

/-! ### Lemma 2 (`lem:lhs`) and Lemma 3 (`lem:metasubstbelnf`) -/

section Lemmas23

variable {S : Type u} {F : Type v} {V : Type w}

private theorem lhs_metaSubst_mem_betaEtaLongNF_aux [DecidableEq V] {sig : Signature S F V}
    {W : Finset V} {ar : V → ℕ} {θ : MetaSubst sig W ar}
    (hθ : ∀ t ∈ θ.im, IsBetaEtaLongNF sig t)
    {s : TTerm S F V} (hwb : IsWellBehavedTerm sig W ar s)
    (hepat : IsEPATWith sig W s) (hexact : HasExactArity sig W ar s) :
    IsBetaEtaLongNF sig (metaSubst θ s) := by
  induction hwb with
  | abs σ τ M L ht _ ih =>
    obtain ⟨z, hzτ, hznot⟩ := sig.exists_fresh_var σ
      (L ∪ W ∪ M.fvVars ∪ (metaSubst θ M).fvVars)
    have hzL : z ∉ L := fun hm ↦ hznot (by simp [hm])
    have hzW : z ∉ W := fun hm ↦ hznot (by simp [hm])
    have hzM : z ∉ M.fvVars := fun hm ↦ hznot (by simp [hm])
    have hzM' : z ∉ (metaSubst θ M).fvVars := fun hm ↦ hznot (by simp [hm])
    have hbody := ih z hzτ hzL (hepat.abs_inv hzτ hzW hzM) (hexact.abs_inv hzτ hzW hzM)
    rw [metaSubst_open_var θ M hzW] at hbody
    obtain ⟨τ', heq, hbody_ty⟩ := (hasType_metaSubst θ ht hepat.1 hexact.toMinArity).abs_inv
    cases (Ty.arrow.inj heq).2
    rw [metaSubst_abs]
    exact IsBetaEtaLongNF.abs_of_var hzτ hzM' (hbody_ty z hzτ hzM') hbody
  | headApp h args ι hnot ht _ ih =>
    have ht' : HasType sig (metaSubst θ ((TTerm.fvar h).multiApp args)) (.base ι) :=
      hasType_metaSubst θ ht hepat.1 hexact.toMinArity
    have hargs_bel : ∀ b ∈ args.map (metaSubst θ), IsBetaEtaLongNF sig b := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact ih a ha (hepat.arg_inv ht.lc ha)
        (hexact.arg_inv (show (TTerm.fvar h).IsHeadTerm from trivial) ha)
    cases h with
    | inl f =>
      rw [metaSubst_fun_multiApp] at ht' ⊢
      exact IsBetaEtaLongNF.fvar_multiApp_iff.mpr ⟨⟨ι, ht'⟩, hargs_bel⟩
    | inr x =>
      have hxW : x ∉ W := hnot x rfl
      rw [metaSubst_var_multiApp_notMem θ hxW] at ht' ⊢
      exact IsBetaEtaLongNF.fvar_multiApp_iff.mpr ⟨⟨ι, ht'⟩, hargs_bel⟩
  | varApp x args τ hxW ht hheads _ _ ih1 _ =>
    have har_eq : ar x = args.length := hexact x hxW args (SubtermAvoiding.refl _)
    have hdisj : ∀ a ∈ args, Disjoint a.fvVars W :=
      fun a ha ↦ (hepat.2 x args hxW (SubtermAvoiding.refl _) a ha).2
    have hmap_id : args.map (metaSubst θ) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left fun a ha ↦ metaSubst_eq_self_of_disjoint θ (hdisj a ha)
    rw [metaSubst_var_multiApp_eq θ hxW har_eq, hmap_id]
    obtain ⟨σs, hhd_ty, hfa⟩ := HasType.multiApp_iff.mp ht
    have hty_x : sig.tyV x = arrowList σs τ := (HasType.fvar (sig := sig) (.inr x)).unique hhd_ty
    have htake_eq : (argTypes (sig.tyV x)).take (ar x) = σs := by
      rw [hty_x, argTypes_arrowList, har_eq, hfa.length_eq, List.take_left]
    have htoAbs_bel : IsBetaEtaLongNF sig (TTerm.absList σs (θ.body x)) := by
      have hmem : θ.toAbs x ∈ θ.im := ⟨x, hxW, rfl⟩
      have h1 := hθ _ hmem
      rwa [MetaSubst.toAbs_eq_absList, htake_eq] at h1
    have htoAbs_ty : HasType sig (TTerm.absList σs (θ.body x)) (arrowList σs τ) := by
      have h1 := θ.hasType x hxW
      rwa [htake_eq, hty_x] at h1
    obtain ⟨ys, hys_len, hys_nodup, hys_fa, hys_fresh⟩ :=
      sig.exists_fresh_vars σs (θ.body x).fvVars
    have hys_ty : ∀ i (hi : i < ys.length), sig.tyV ys[i] = σs[i]'(hys_len ▸ hi) :=
      fun i hi ↦ (List.forall₂_iff_get.mp hys_fa).2 i hi (hys_len ▸ hi)
    have hopen_bel : IsBetaEtaLongNF sig (openBvars ys (θ.body x)) :=
      (htoAbs_bel.openBvars_of_absList htoAbs_ty hys_len hys_ty hys_nodup hys_fresh).1
    let γf := mkSubstFun ys args
    have hlen_ay : args.length = ys.length := hfa.length_eq.trans hys_len.symm
    have hargs_lc : ∀ a ∈ args, a.LC := ((TTerm.lc_multiApp_iff _ _).mp ht.lc).2
    have hsub_eq : substBvars args 0 (θ.body x) = (openBvars ys (θ.body x)).psubst γf :=
      substBvars_eq_openBvars_psubst hlen_ay hargs_lc
        (mkSubstFun_getElem hlen_ay hys_nodup)
        (fun z hz ↦ mkSubstFun_notMem (fun hm ↦ hys_fresh z hm hz))
    rw [hsub_eq]
    refine psubst_headApps_isBetaEtaLongNF hopen_bel (mkSubstFun_hasType hys_len hys_ty hfa)
      fun z ↦ ?_
    rcases mkSubstFun_mem_or_fvar (ys := ys) (vals := args) z with hself | hmem
    · exact ⟨.inr z, [], hself, by simp⟩
    · obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hmem
      have hilt : i < ar x := har_eq.symm ▸ hi
      obtain ⟨hd_i, hsh_i⟩ := hheads i hi hilt
      have ha_decomp : args[i] = (TTerm.fvar hd_i).multiApp args[i].spineArgs := by
        rw [← hsh_i]; exact args[i].multiApp_spineHead_spineArgs.symm
      refine ⟨hd_i, args[i].spineArgs, hval.symm.trans ha_decomp, fun t ht_mem ↦ ?_⟩
      have ha_epat := hepat.arg_inv ht.lc (List.getElem_mem hi)
      have ha_exact := hexact.arg_inv (show (TTerm.fvar (.inr x)).IsHeadTerm from trivial)
        (List.getElem_mem hi)
      have ha_lc : ((TTerm.fvar hd_i).multiApp args[i].spineArgs).LC :=
        ha_decomp ▸ hargs_lc _ (List.getElem_mem hi)
      have ht_epat : IsEPATWith sig W t := (ha_decomp ▸ ha_epat).arg_inv ha_lc ht_mem
      have ht_exact : HasExactArity sig W ar t :=
        (ha_decomp ▸ ha_exact).arg_inv (show (TTerm.fvar hd_i).IsHeadTerm from trivial) ht_mem
      have ht_bel := ih1 i hi hilt t ht_mem ht_epat ht_exact
      have ht_disj : Disjoint t.fvVars W :=
        Finset.disjoint_of_subset_left (ha_decomp ▸ fvVars_mem_multiApp_subset ht_mem)
          (hdisj _ (List.getElem_mem hi))
      rwa [metaSubst_eq_self_of_disjoint θ ht_disj] at ht_bel

/-- **Lemma 2** (`lem:lhs`, `main.tex:837-842`):
Let $\ell \Rightarrow r$ be a well-behaved STMRS rule with consistent arity function $\mathrm{ar}$
and $\theta$ a corresponding meta-substitution. If
$\mathrm{Im}(\theta) \subseteq \mathrm{NF}(\beta\eta^{-1})$, then
$\ell\theta \in \mathrm{NF}(\beta\eta^{-1})$. -/
theorem lhs_metaSubst_mem_betaEtaLongNF [DecidableEq V] {sig : Signature S F V}
    {rule : Rule S F V} {ar : V → ℕ}
    (hwb : IsWellBehavedSTMRSRule sig rule) (har : IsConsistentArity sig rule ar)
    (θ : MetaSubst sig rule.lhs.fvVars ar)
    (hθ : ∀ t ∈ θ.im, IsBetaEtaLongNF sig t) :
    IsBetaEtaLongNF sig (metaSubst θ rule.lhs) := by
  rcases hwb with ⟨⟨_, hlnf, _, _, _, hepat, _⟩, ⟨ι, hlty, _⟩, ⟨ar₀, har₀, hwb_lhs, _⟩⟩
  have har_eq := har₀.unique_on_fvVars hlty hlnf har
  exact lhs_metaSubst_mem_betaEtaLongNF_aux hθ (hwb_lhs.congr_ar har_eq) hepat har.1

private theorem im_metaSubst_subset_betaEtaLongNF_aux [DecidableEq V] {sig : Signature S F V}
    {W : Finset V} {ar : V → ℕ} {θ : MetaSubst sig W ar}
    {s : TTerm S F V} (hwb : IsWellBehavedTerm sig W ar s)
    (hepat : IsEPATWith sig W s) (hexact : HasExactArity sig W ar s)
    (hbel : IsBetaEtaLongNF sig (metaSubst θ s)) :
    ∀ x ∈ W, x ∈ s.fvVars → IsBetaEtaLongNF sig (θ.toAbs x) := by
  induction hwb with
  | abs σ τ M L ht _ ih =>
    intro x hxW hxM_abs
    rw [TTerm.fvVars_abs] at hxM_abs
    obtain ⟨z, hzτ, hznot⟩ := sig.exists_fresh_var σ
      (L ∪ W ∪ M.fvVars ∪ (metaSubst θ M).fvVars)
    have hzL : z ∉ L := fun hm ↦ hznot (by simp [hm])
    have hzW : z ∉ W := fun hm ↦ hznot (by simp [hm])
    have hzM : z ∉ M.fvVars := fun hm ↦ hznot (by simp [hm])
    have hzM' : z ∉ (metaSubst θ M).fvVars := fun hm ↦ hznot (by simp [hm])
    have hbody_bel : IsBetaEtaLongNF sig (metaSubst θ (M.open' (.fvar (.inr z)))) := by
      rw [metaSubst_open_var θ M hzW]
      rw [metaSubst_abs] at hbel
      exact hbel.abs_inv z hzτ hzM'
    exact ih z hzτ hzL (hepat.abs_inv hzτ hzW hzM) (hexact.abs_inv hzτ hzW hzM) hbody_bel x hxW
      (TTerm.fvVars_subset_openRec M (.fvar (.inr z)) 0 hxM_abs)
  | headApp h args ι hnot ht _ ih =>
    intro x hxW hxin
    have hne : h ≠ .inr x := fun heq ↦ hnot x heq hxW
    obtain ⟨a, ha, hxa⟩ := (fvVars_fvar_multiApp_mem hxin).resolve_left hne
    have ha_bel : IsBetaEtaLongNF sig (metaSubst θ a) := by
      cases h with
      | inl f =>
        rw [metaSubst_fun_multiApp] at hbel
        exact (IsBetaEtaLongNF.fvar_multiApp_iff.mp hbel).2 _ (List.mem_map_of_mem ha)
      | inr w =>
        rw [metaSubst_var_multiApp_notMem θ (hnot w rfl)] at hbel
        exact (IsBetaEtaLongNF.fvar_multiApp_iff.mp hbel).2 _ (List.mem_map_of_mem ha)
    exact ih a ha (hepat.arg_inv ht.lc ha)
      (hexact.arg_inv (show (TTerm.fvar h).IsHeadTerm from trivial) ha) ha_bel x hxW hxa
  | varApp x args τ hxW ht hheads _ _ _ _ =>
    intro y hyW hyin
    have hdisj : ∀ a ∈ args, Disjoint a.fvVars W :=
      fun a ha ↦ (hepat.2 x args hxW (SubtermAvoiding.refl _) a ha).2
    have hyx : y = x := by
      rcases fvVars_fvar_multiApp_mem hyin with heq | ⟨a, ha, hya⟩
      · exact (Sum.inr.inj heq).symm
      · exact (Finset.disjoint_left.mp (hdisj a ha) hya hyW).elim
    subst hyx
    have har_eq : ar y = args.length := hexact y hyW args (SubtermAvoiding.refl _)
    have hmap_id : args.map (metaSubst θ) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left fun a ha ↦ metaSubst_eq_self_of_disjoint θ (hdisj a ha)
    rw [metaSubst_var_multiApp_eq θ hyW har_eq, hmap_id] at hbel
    obtain ⟨σs, hhd_ty, hfa⟩ := HasType.multiApp_iff.mp ht
    have hty_y : sig.tyV y = arrowList σs τ := (HasType.fvar (sig := sig) (.inr y)).unique hhd_ty
    have htake_eq : (argTypes (sig.tyV y)).take (ar y) = σs := by
      rw [hty_y, argTypes_arrowList, har_eq, hfa.length_eq, List.take_left]
    have htoAbs_ty : HasType sig (TTerm.absList σs (θ.body y)) (arrowList σs τ) := by
      have h1 := θ.hasType y hyW
      rwa [htake_eq, hty_y] at h1
    obtain ⟨ys, hys_len, hys_nodup, hys_fa, hys_fresh⟩ :=
      sig.exists_fresh_vars σs (θ.body y).fvVars
    have hys_ty : ∀ i (hi : i < ys.length), sig.tyV ys[i] = σs[i]'(hys_len ▸ hi) :=
      fun i hi ↦ (List.forall₂_iff_get.mp hys_fa).2 i hi (hys_len ▸ hi)
    have hopen_ty : HasType sig (openBvars ys (θ.body y)) τ := by
      have hys_fvar_ty : List.Forall₂ (HasType sig) (ys.map (fun w ↦ .fvar (.inr w))) σs := by
        rw [List.forall₂_map_left_iff]
        refine List.forall₂_iff_get.mpr ⟨hys_len, fun i hi hi' ↦ ?_⟩
        have h0 : HasType sig (.fvar (.inr ys[i])) (sig.tyV ys[i]) := HasType.fvar (.inr ys[i])
        rwa [hys_ty i hi] at h0
      have hmulti_ty : HasType sig
          ((TTerm.absList σs (θ.body y)).multiApp (ys.map (fun w ↦ .fvar (.inr w)))) τ :=
        HasType.multiApp_iff.mpr ⟨σs, htoAbs_ty, hys_fvar_ty⟩
      have hsteps := absList_multiApp_beta_steps
        (args := ys.map (fun w ↦ .fvar (.inr w))) (by simpa using hys_len) htoAbs_ty.lc
        (fun b hb ↦ by rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; exact TTerm.lc_fvar _)
      exact hmulti_ty.fullBeta_steps_preserves hsteps
    let γf := mkSubstFun ys args
    have hlen_ay : args.length = ys.length := hfa.length_eq.trans hys_len.symm
    have hargs_lc : ∀ a ∈ args, a.LC := ((TTerm.lc_multiApp_iff _ _).mp ht.lc).2
    have hsub_eq : substBvars args 0 (θ.body y) = (openBvars ys (θ.body y)).psubst γf :=
      substBvars_eq_openBvars_psubst hlen_ay hargs_lc
        (mkSubstFun_getElem hlen_ay hys_nodup)
        (fun z hz ↦ mkSubstFun_notMem (fun hm ↦ hys_fresh z hm hz))
    rw [hsub_eq] at hbel
    have hγhd : ∀ z, ∃ (hd : F ⊕ V) (ts : List (TTerm S F V)),
        γf z = (TTerm.fvar hd).multiApp ts := fun z ↦ by
      rcases mkSubstFun_mem_or_fvar (ys := ys) (vals := args) z with hself | hmem
      · exact ⟨.inr z, [], hself⟩
      · obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hmem
        obtain ⟨hd_i, hsh_i⟩ := hheads i hi (har_eq.symm ▸ hi)
        have ha_decomp : args[i] = (TTerm.fvar hd_i).multiApp args[i].spineArgs := by
          rw [← hsh_i]; exact args[i].multiApp_spineHead_spineArgs.symm
        exact ⟨hd_i, args[i].spineArgs, hval.symm.trans ha_decomp⟩
    have hopen_bel := isBetaEtaLongNF_of_psubst_headApps hopen_ty
      (mkSubstFun_hasType hys_len hys_ty hfa) hγhd hbel
    have hres := isBetaEtaLongNF_absList_of_openBvars htoAbs_ty hys_len hys_ty hys_nodup
      hys_fresh hopen_bel
    rwa [MetaSubst.toAbs_eq_absList, htake_eq]

/-- **Lemma 3** (`lem:metasubstbelnf`, `main.tex:889-894`):
Let $\ell \Rightarrow r$ be a well-behaved STMRS rule with consistent arity function $\mathrm{ar}$
and $\theta$ a corresponding meta-substitution. If $\ell\theta \in \mathrm{NF}(\beta\eta^{-1})$,
then $\mathrm{Im}(\theta) \subseteq \mathrm{NF}(\beta\eta^{-1})$. -/
theorem im_metaSubst_subset_betaEtaLongNF [DecidableEq V] {sig : Signature S F V}
    {rule : Rule S F V} {ar : V → ℕ}
    (hwb : IsWellBehavedSTMRSRule sig rule) (har : IsConsistentArity sig rule ar)
    (θ : MetaSubst sig rule.lhs.fvVars ar)
    (hbel : IsBetaEtaLongNF sig (metaSubst θ rule.lhs)) :
    ∀ t ∈ θ.im, IsBetaEtaLongNF sig t := by
  rcases hwb with ⟨⟨_, hlnf, _, _, _, hepat, _⟩, ⟨ι, hlty, _⟩, ⟨ar₀, har₀, hwb_lhs, _⟩⟩
  have har_eq := har₀.unique_on_fvVars hlty hlnf har
  rintro t ⟨x, hx, rfl⟩
  exact im_metaSubst_subset_betaEtaLongNF_aux (hwb_lhs.congr_ar har_eq) hepat har.1 hbel x hx hx

end Lemmas23

/-! ### Lemma 4 (`lem:minuslam`) and Lemma 5 (`lem:both`) -/

section Lemmas45

variable {S : Type u} {F : Type v} {V : Type w}

/-- General form of Lemma 4: for any well-typed term $t$ with $\mathrm{FV}(t) \subseteq W$ and
any substitution $\gamma$ with $\mathrm{Im}(\gamma) \subseteq \mathrm{NF}(\beta\eta^{-1})$,
$t(\gamma^{-\lambda})^\lambda{\updownarrow_\beta^\eta} = t\gamma{\updownarrow_\beta^\eta}$. -/
theorem term_toMetaSubst_toSubst_betaEtaLongNF [DecidableEq V] {sig : Signature S F V}
    {W : Finset V} {ar : V → ℕ} (har : ∀ x ∈ W, ar x ≤ typeArity (sig.tyV x))
    {γ : Subst sig} (hγ : ∀ u ∈ γ.im, IsBetaEtaLongNF sig u)
    {t : TTerm S F V} {τ : Ty S} (ht : HasType sig t τ) (hfv : t.fvVars ⊆ W) :
    betaEtaLongNF sig ((γ.toMetaSubst W ar har hγ).toSubst.apply t) =
      betaEtaLongNF sig (γ.apply t) := by
  have : Infinite V := sig.infinite_var
  refine betaEtaLongNF_eq_of_fullEta ((γ.toMetaSubst W ar har hγ).toSubst.apply_hasType ht) ?_
  exact FullEtaStep.steps_psubst_r (γ.toMetaSubst W ar har hγ).toSubst.toFun_lc γ.toFun_lc ht.lc
    fun x hx ↦ γ.toMetaSubst_toSubst_fullEta W ar har hγ (hfv hx)

/-- **Lemma 4** (`lem:minuslam`, `main.tex:929-934`):
Let $\ell \Rightarrow r$ be a well-behaved STMRS rule with consistent arity function $\mathrm{ar}$.
If $\mathrm{Im}(\gamma) \subseteq \mathrm{NF}(\beta\eta^{-1})$, then
$\ell(\gamma^{-\lambda})^\lambda{\updownarrow_\beta^\eta} =
\ell\gamma{\updownarrow_\beta^\eta}$. -/
theorem lhs_toMetaSubst_toSubst_betaEtaLongNF [DecidableEq V] {sig : Signature S F V}
    {rule : Rule S F V} {ar : V → ℕ}
    (hwb : IsWellBehavedSTMRSRule sig rule) (har : IsConsistentArity sig rule ar)
    {γ : Subst sig} (hγ : ∀ u ∈ γ.im, IsBetaEtaLongNF sig u) :
    betaEtaLongNF sig
        ((γ.toMetaSubst rule.lhs.fvVars ar (har.ar_le_typeArity hwb.2.1.choose_spec.1 hwb.1.2.1)
          hγ).toSubst.apply rule.lhs) =
      betaEtaLongNF sig (γ.apply rule.lhs) :=
  term_toMetaSubst_toSubst_betaEtaLongNF _ hγ hwb.2.1.choose_spec.1 (Finset.Subset.refl _)

/-- Helper for Lemma 5: head application of $x \in W$ under $\theta^\lambda$ normalizes into
$\mathrm{NF}(\beta\eta^{-1})$ whenever every argument normalizes to either an
$\mathrm{NF}(\eta^{-1})$ term or a head application with $\mathrm{NF}(\eta^{-1})$ arguments. -/
private theorem varApp_toSubst_betaNF_isBetaEtaLongNF [DecidableEq V] {sig : Signature S F V}
    {W : Finset V} {ar : V → ℕ} {θ : MetaSubst sig W ar}
    (hθ : ∀ u ∈ θ.im, IsBetaEtaLongNF sig u)
    {x : V} (hxW : x ∈ W) {args : List (TTerm S F V)} {τ : Ty S}
    (ht : HasType sig ((TTerm.fvar (.inr x)).multiApp args) τ)
    (hargs : ∀ a ∈ args,
      IsEtaLong sig (betaNF sig (θ.toSubst.apply a)) ∨
      ∃ (hd : F ⊕ V) (ts : List (TTerm S F V)),
        betaNF sig (θ.toSubst.apply a) = (TTerm.fvar hd).multiApp ts ∧
        ∀ u ∈ ts, IsEtaLong sig u) :
    IsBetaEtaLongNF sig (betaNF sig (θ.toSubst.apply ((TTerm.fvar (.inr x)).multiApp args))) := by
  have : Infinite V := sig.infinite_var
  obtain ⟨σs, hhd_ty, hfa⟩ := HasType.multiApp_iff.mp ht
  have hty_x : sig.tyV x = arrowList σs τ := (HasType.fvar (sig := sig) (.inr x)).unique hhd_ty
  have hx_bel : IsBetaEtaLongNF sig (θ.toAbs x) := hθ _ ⟨x, hxW, rfl⟩
  have hx_ty : HasType sig (θ.toAbs x) (arrowList σs τ) := hty_x ▸ θ.hasType x hxW
  obtain ⟨u, hu_eq⟩ := hx_bel.exists_absList hx_ty
  obtain ⟨ys, hys_len, hys_nodup, hys_fa, hys_fresh⟩ := sig.exists_fresh_vars σs u.fvVars
  have hys_ty : ∀ i (hi : i < ys.length), sig.tyV ys[i] = σs[i]'(hys_len ▸ hi) :=
    fun i hi ↦ (List.forall₂_iff_get.mp hys_fa).2 i hi (hys_len ▸ hi)
  have hopen_bel : IsBetaEtaLongNF sig (openBvars ys u) :=
    ((hu_eq ▸ hx_bel).openBvars_of_absList (hu_eq ▸ hx_ty) hys_len hys_ty hys_nodup hys_fresh).1
  let vals := args.map (fun a ↦ betaNF sig (θ.toSubst.apply a))
  have hvals_fa : List.Forall₂ (HasType sig) vals σs := by
    rw [List.forall₂_map_left_iff]
    refine List.forall₂_iff_get.mpr ⟨hfa.length_eq, fun i hi hi' ↦ ?_⟩
    exact hasType_betaNF (θ.toSubst.apply_hasType ((List.forall₂_iff_get.mp hfa).2 i hi hi'))
  have hvals_lc : ∀ v ∈ vals, v.LC := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ((List.forall₂_iff_get.mp hvals_fa).2 i hi (hvals_fa.length_eq ▸ hi)).lc
  let γf := mkSubstFun ys vals
  have hlen_vy : vals.length = ys.length := hvals_fa.length_eq.trans hys_len.symm
  have hsub_eq : substBvars vals 0 u = (openBvars ys u).psubst γf :=
    substBvars_eq_openBvars_psubst hlen_vy hvals_lc
      (mkSubstFun_getElem hlen_vy hys_nodup)
      (fun z hz ↦ mkSubstFun_notMem (fun hm ↦ hys_fresh z hm hz))
  have harg_steps : List.Forall₂ (Relation.ReflTransGen FullBetaStep)
      (args.map θ.toSubst.apply) vals := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ ↦ ?_⟩
    exact betaNF_steps (θ.toSubst.apply_hasType
      ((List.forall₂_iff_get.mp hfa).2 i hi (hfa.length_eq ▸ hi)))
  have hargs_app_lc : ∀ b ∈ args.map θ.toSubst.apply, b.LC := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact θ.toSubst.apply_lc (((TTerm.lc_multiApp_iff _ _).mp ht.lc).2 a ha)
  have hsteps_to_sub : Relation.ReflTransGen FullBetaStep
      (θ.toSubst.apply ((TTerm.fvar (.inr x)).multiApp args))
      ((openBvars ys u).psubst γf) := by
    rw [Subst.apply_multiApp, Subst.apply_var, θ.toSubst_toFun_of_mem hxW, hu_eq, ← hsub_eq]
    have h1 := FullBetaStep.steps_multiApp .refl (hu_eq ▸ hx_ty).lc harg_steps hargs_app_lc
    have h2 := absList_multiApp_beta_steps hvals_fa.length_eq (hu_eq ▸ hx_ty).lc hvals_lc
    exact h1.trans h2
  have hγel : ∀ z : V, IsEtaLong sig (γf z) ∨
      ∃ (hd : F ⊕ V) (ts : List (TTerm S F V)),
        γf z = (TTerm.fvar hd).multiApp ts ∧ ∀ t ∈ ts, IsEtaLong sig t := fun z ↦ by
    rcases mkSubstFun_mem_or_fvar (ys := ys) (vals := vals) z with hself | hmem
    · exact Or.inr ⟨.inr z, [], hself, by simp⟩
    · rcases List.mem_map.mp hmem with ⟨a, ha, hval⟩
      dsimp only [γf]
      rw [← hval]
      exact hargs a ha
  have hsub_el : IsEtaLong sig ((openBvars ys u).psubst γf) :=
    hopen_bel.2.psubst_gen (mkSubstFun_hasType hys_len hys_ty hvals_fa) hγel
  have hst_ty : HasType sig (θ.toSubst.apply ((TTerm.fvar (.inr x)).multiApp args)) τ :=
    θ.toSubst.apply_hasType ht
  have hsub_ty : HasType sig ((openBvars ys u).psubst γf) τ :=
    hst_ty.fullBeta_steps_preserves hsteps_to_sub
  rw [betaNF_eq_of_steps hst_ty hsteps_to_sub]
  exact ⟨isBetaNF_betaNF hsub_ty, hsub_el.fullBeta_steps (betaNF_steps hsub_ty)⟩

/-- Core induction for Lemma 5: for every quasi-well-behaved $\beta$-normal term $s$ with
consistent minimum arities, $s\theta^\lambda{\downarrow_\beta} \in \mathrm{NF}(\beta\eta^{-1})$. -/
private theorem betaNF_toSubst_apply_isBetaEtaLongNF_of_quasi [DecidableEq V]
    {sig : Signature S F V} {W : Finset V} {ar : V → ℕ} {θ : MetaSubst sig W ar}
    (hθ : ∀ u ∈ θ.im, IsBetaEtaLongNF sig u)
    {s : TTerm S F V} (hq : IsQuasiWellBehavedTerm sig W ar s)
    (hnf : IsBetaNF s) (hmin : HasMinArity sig W ar s) :
    IsBetaEtaLongNF sig (betaNF sig (θ.toSubst.apply s)) := by
  classical
  have : Infinite V := sig.infinite_var
  induction hn : s.size using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases hq with
    | abs σ τ M L ht hbody =>
      obtain ⟨z, hzτ, hznot⟩ := sig.exists_fresh_var σ
        (L ∪ W ∪ M.fvVars ∪ (θ.toSubst.apply M).fvVars)
      have hzL : z ∉ L := fun hm ↦ hznot (by simp [hm])
      have hzW : z ∉ W := fun hm ↦ hznot (by simp [hm])
      have hzM : z ∉ M.fvVars := fun hm ↦ hznot (by simp [hm])
      have hzM' : z ∉ (θ.toSubst.apply M).fvVars := fun hm ↦ hznot (by simp [hm])
      have hsz : (M.open' (.fvar (.inr z))).size < n := by
        rw [TTerm.size_open_fvar, ← hn]; simp
      have hrec := ih _ hsz (hbody z hzτ hzL) (IsBetaNF.abs_iff.mp hnf z hzM)
        (hmin.abs_inv hzτ hzW hzM) rfl
      rw [θ.toSubst.apply_open_var (by simpa using hzW) M] at hrec
      have hty_sub : HasType sig (θ.toSubst.apply (.abs σ M)) (σ ⤳ τ) := θ.toSubst.apply_hasType ht
      rw [Subst.apply_abs] at hty_sub ⊢
      obtain ⟨τ', heq, hsub_body_ty⟩ := hty_sub.abs_inv
      cases (Ty.arrow.inj heq).2
      rw [betaNF_abs hty_sub hzτ hzM']
      have hclose_not : z ∉ ((betaNF sig ((θ.toSubst.apply M).open' (.fvar (.inr z)))).close
          (.inr z)).fvVars := by
        rw [TTerm.fvVars_close_var]
        exact Finset.notMem_erase z _
      refine IsBetaEtaLongNF.abs_of_var (τ := τ) hzτ hclose_not ?_ ?_
      · rw [TTerm.close_open_var z hrec.lc]
        exact hasType_betaNF (hsub_body_ty z hzτ hzM')
      · rwa [TTerm.close_open_var z hrec.lc]
    | headApp h args ι hnot ht hargs =>
      have hsub_ty : HasType sig (θ.toSubst.apply ((TTerm.fvar h).multiApp args)) (.base ι) :=
        θ.toSubst.apply_hasType ht
      have hsub_eq : θ.toSubst.apply ((TTerm.fvar h).multiApp args) =
          (TTerm.fvar h).multiApp (args.map θ.toSubst.apply) := by
        rw [Subst.apply_multiApp]
        cases h with
        | inl _ => rfl
        | inr w =>
          rw [Subst.apply_var,
            θ.toSubst.map_notMem w (by simpa using hnot w rfl)]
      rw [hsub_eq] at hsub_ty ⊢
      rw [betaNF_fvar_multiApp hsub_ty]
      have hargs_nf := (IsBetaNF.fvar_multiApp_iff ht.lc).mp hnf
      refine IsBetaEtaLongNF.fvar_multiApp_iff.mpr ⟨⟨ι, ?_⟩, fun b hb ↦ ?_⟩
      · rw [← betaNF_fvar_multiApp hsub_ty]
        exact hasType_betaNF hsub_ty
      · rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
        rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
        exact ih a.size (by rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ ha)
          (hargs a ha) (hargs_nf a ha)
          (hmin.arg_inv (show (TTerm.fvar h).IsHeadTerm from trivial) ha) rfl
    | varAppAll x args τ hxW ht hargs =>
      have hargs_nf := (IsBetaNF.fvar_multiApp_iff ht.lc).mp hnf
      refine varApp_toSubst_betaNF_isBetaEtaLongNF hθ hxW ht fun a ha ↦ Or.inl ?_
      exact (ih a.size (by rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ ha)
        (hargs a ha) (hargs_nf a ha)
        (hmin.arg_inv (show (TTerm.fvar (.inr x)).IsHeadTerm from trivial) ha) rfl).2
    | varAppHead x args τ hxW ht hheads hspine htail =>
      have hargs_nf := (IsBetaNF.fvar_multiApp_iff ht.lc).mp hnf
      obtain ⟨σs, _, hfa⟩ := HasType.multiApp_iff.mp ht
      refine varApp_toSubst_betaNF_isBetaEtaLongNF hθ hxW ht fun a ha ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      by_cases hilt : i < ar x
      · obtain ⟨hd_i, hsh_i⟩ := hheads i hi hilt
        have ha_decomp : args[i] = (TTerm.fvar hd_i).multiApp args[i].spineArgs := by
          rw [← hsh_i]; exact args[i].multiApp_spineHead_spineArgs.symm
        have ha_ty : HasType sig args[i] (σs.get ⟨i, hfa.length_eq ▸ hi⟩) :=
          (List.forall₂_iff_get.mp hfa).2 i hi (hfa.length_eq ▸ hi)
        have ha_nf := hargs_nf _ (List.getElem_mem hi)
        have ha_min := hmin.arg_inv (show (TTerm.fvar (.inr x)).IsHeadTerm from trivial)
          (List.getElem_mem hi)
        cases hd_i with
        | inl f =>
          have hsub_ty : HasType sig
              ((TTerm.fvar (.inl f)).multiApp (args[i].spineArgs.map θ.toSubst.apply))
              (σs.get ⟨i, hfa.length_eq ▸ hi⟩) := by
            have h1 := θ.toSubst.apply_hasType ha_ty
            rwa [ha_decomp, Subst.apply_multiApp, Subst.apply_fun] at h1
          right
          refine ⟨.inl f, args[i].spineArgs.map (fun u ↦ betaNF sig (θ.toSubst.apply u)), ?_,
            fun b hb ↦ ?_⟩
          · conv_lhs => rw [ha_decomp, Subst.apply_multiApp, Subst.apply_fun]
            rw [betaNF_fvar_multiApp hsub_ty, List.map_map]
            rfl
          · rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
            have hu_sz : u.size < n := by
              have h1 := TTerm.size_lt_multiApp_of_mem (.fvar (.inl f)) hu
              have h2 := TTerm.size_lt_multiApp_of_mem (.fvar (.inr x)) (List.getElem_mem hi)
              rw [← ha_decomp] at h1
              rw [← hn]; omega
            have hu_nf : IsBetaNF u :=
              (IsBetaNF.fvar_multiApp_iff (ha_decomp ▸ ha_ty.lc)).mp (ha_decomp ▸ ha_nf) u hu
            have hu_min : HasMinArity sig W ar u :=
              (ha_decomp ▸ ha_min).arg_inv (show (TTerm.fvar (.inl f)).IsHeadTerm from trivial) hu
            exact (ih u.size hu_sz (hspine i hi hilt u hu) hu_nf hu_min rfl).2
        | inr y =>
          by_cases hyW : y ∈ W
          · left
            have ha_quasi : IsQuasiWellBehavedTerm sig W ar args[i] := by
              rw [ha_decomp]
              exact IsQuasiWellBehavedTerm.varAppAll y args[i].spineArgs _ hyW
                (ha_decomp ▸ ha_ty) (hspine i hi hilt)
            have ha_sz : args[i].size < n := by
              rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ (List.getElem_mem hi)
            exact (ih _ ha_sz ha_quasi ha_nf ha_min rfl).2
          · have hsub_ty : HasType sig
                ((TTerm.fvar (.inr y)).multiApp (args[i].spineArgs.map θ.toSubst.apply))
                (σs.get ⟨i, hfa.length_eq ▸ hi⟩) := by
              have h1 := θ.toSubst.apply_hasType ha_ty
              rw [ha_decomp, Subst.apply_multiApp, Subst.apply_var,
                  θ.toSubst.map_notMem y (by simpa using hyW)] at h1
              exact h1
            right
            refine ⟨.inr y, args[i].spineArgs.map (fun u ↦ betaNF sig (θ.toSubst.apply u)), ?_,
              fun b hb ↦ ?_⟩
            · conv_lhs =>
                rw [ha_decomp, Subst.apply_multiApp, Subst.apply_var,
                    θ.toSubst.map_notMem y (by simpa using hyW)]
              rw [betaNF_fvar_multiApp hsub_ty, List.map_map]
              rfl
            · rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
              have hu_sz : u.size < n := by
                have h1 := TTerm.size_lt_multiApp_of_mem (.fvar (.inr y)) hu
                have h2 := TTerm.size_lt_multiApp_of_mem (.fvar (.inr x)) (List.getElem_mem hi)
                rw [← ha_decomp] at h1
                rw [← hn]; omega
              have hu_nf : IsBetaNF u :=
                (IsBetaNF.fvar_multiApp_iff (ha_decomp ▸ ha_ty.lc)).mp (ha_decomp ▸ ha_nf) u hu
              have hu_min : HasMinArity sig W ar u :=
                (ha_decomp ▸ ha_min).arg_inv (show (TTerm.fvar (.inr y)).IsHeadTerm from trivial) hu
              exact (ih u.size hu_sz (hspine i hi hilt u hu) hu_nf hu_min rfl).2
      · left
        have hge : ar x ≤ i := Nat.le_of_not_lt hilt
        have ha_sz : args[i].size < n := by
          rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ (List.getElem_mem hi)
        exact (ih _ ha_sz (htail i hi hge) (hargs_nf _ (List.getElem_mem hi))
          (hmin.arg_inv (show (TTerm.fvar (.inr x)).IsHeadTerm from trivial)
            (List.getElem_mem hi)) rfl).2

/-- **Lemma 5** (`lem:both`, `main.tex:987-992`):
Let $\ell \Rightarrow r$ be a well-behaved STMRS rule with consistent arity function $\mathrm{ar}$
and $\theta$ a corresponding meta-substitution with
$\mathrm{Im}(\theta) \subseteq \mathrm{NF}(\beta\eta^{-1})$. Then for every
$t \in \{\ell, r\}$,
$t\theta^\lambda{\downarrow_\beta} = t\theta{\downarrow_\beta} \in \mathrm{NF}(\beta\eta^{-1})$.
-/
theorem metaSubst_betaNF_eq_toSubst_betaNF [DecidableEq V] {sig : Signature S F V}
    {rule : Rule S F V} {ar : V → ℕ}
    (hwb : IsWellBehavedSTMRSRule sig rule) (har : IsConsistentArity sig rule ar)
    (θ : MetaSubst sig rule.lhs.fvVars ar)
    (hθ : ∀ u ∈ θ.im, IsBetaEtaLongNF sig u)
    {t : TTerm S F V} (ht : t = rule.lhs ∨ t = rule.rhs) :
    betaNF sig (θ.toSubst.apply t) = betaNF sig (metaSubst θ t) ∧
      IsBetaEtaLongNF sig (betaNF sig (metaSubst θ t)) := by
  rcases hwb with ⟨⟨_, hlnf, hrnf, _, _, _, _⟩, ⟨ι, hlty, hrty⟩, ⟨ar₀, har₀, hwb_lhs, hq_rhs⟩⟩
  have har_eq := har₀.unique_on_fvVars hlty hlnf har
  rcases ht with rfl | rfl
  · have heq : betaNF sig (θ.toSubst.apply rule.lhs) = betaNF sig (metaSubst θ rule.lhs) :=
      betaNF_eq_of_steps (θ.toSubst.apply_hasType hlty)
        (toSubst_apply_fullBeta_metaSubst θ hlty hlnf har.1.toMinArity)
    have hbel := betaNF_toSubst_apply_isBetaEtaLongNF_of_quasi hθ
      (hwb_lhs.congr_ar har_eq).toQuasi hlnf har.1.toMinArity
    exact ⟨heq, heq ▸ hbel⟩
  · have heq : betaNF sig (θ.toSubst.apply rule.rhs) = betaNF sig (metaSubst θ rule.rhs) :=
      betaNF_eq_of_steps (θ.toSubst.apply_hasType hrty)
        (toSubst_apply_fullBeta_metaSubst θ hrty hrnf har.2)
    have hbel := betaNF_toSubst_apply_isBetaEtaLongNF_of_quasi hθ
      (hq_rhs.congr_ar har_eq) hrnf har.2
    exact ⟨heq, heq ▸ hbel⟩

end Lemmas45

/-! ### Theorem 1 (`thm:main`) and Corollary 1 (`cor:result`) -/

section MainTheorems

variable {S : Type u} {F : Type v} {V : Type w}

/-- **Theorem 1** (`thm:main`, `main.tex:823-828, 1070-1102`):
Let $\mathcal{R}$ be a well-behaved STMRS and $s \in \mathrm{NF}(\beta\eta^{-1})$. Then
$s \Rightarrow_{\mathcal{R}} \cdot \Rightarrow_\beta^! t$ if and only if $s \to_{\mathcal{R}} t$
when viewing $\mathcal{R}$ as an EPRS. -/
theorem stmrs_betaNorm_iff_eprs [DecidableEq F] [DecidableEq V] {sig : Signature S F V}
    {R : Set (Rule S F V)} (hR : IsWellBehavedSTMRS sig R)
    {s t : TTerm S F V} (hs : IsBetaEtaLongNF sig s) :
    RelComp (STMRSStep sig R) BetaNormStep s t ↔ HRSStep sig R s t := by
  constructor
  · rintro ⟨u, ⟨rule, hrule, ar, har, C, θ, hC, hs_eq, hu_eq⟩, ⟨hβ, ht_nf⟩⟩
    have hwb := hR rule hrule
    rcases hwb with ⟨⟨_, hlnf, hrnf, _, _, _, _⟩, ⟨ι, hlty, hrty⟩, _⟩
    have hl_meta_ty : HasType sig (metaSubst θ rule.lhs) (.base ι) :=
      hasType_metaSubst θ hlty hlnf har.1.toMinArity
    have hr_meta_ty : HasType sig (metaSubst θ rule.rhs) (.base ι) :=
      hasType_metaSubst θ hrty hrnf har.2
    have hl_meta_bel : IsBetaEtaLongNF sig (metaSubst θ rule.lhs) :=
      ctx_fill_betaEtaLongNF_extract hC hl_meta_ty (ws := []) (by simpa [hs_eq] using hs)
    have hθ : ∀ v ∈ θ.im, IsBetaEtaLongNF sig v :=
      im_metaSubst_subset_betaEtaLongNF (hR rule hrule) har θ hl_meta_bel
    obtain ⟨hl_bnf_eq, hl_bnf_bel⟩ :=
      metaSubst_betaNF_eq_toSubst_betaNF (hR rule hrule) har θ hθ (Or.inl rfl)
    obtain ⟨hr_bnf_eq, hr_bnf_bel⟩ :=
      metaSubst_betaNF_eq_toSubst_betaNF (hR rule hrule) har θ hθ (Or.inr rfl)
    have hl_bel_eq : betaEtaLongNF sig (θ.toSubst.apply rule.lhs) = metaSubst θ rule.lhs := by
      rw [betaEtaLongNF_eq_betaNF_of_isEtaLong (θ.toSubst.apply_hasType hlty)
            (hl_bnf_eq ▸ hl_bnf_bel.2),
          hl_bnf_eq, betaNF_eq_self hl_meta_ty hl_meta_bel.1]
    have hr_bel_eq : betaEtaLongNF sig (θ.toSubst.apply rule.rhs) =
        betaNF sig (metaSubst θ rule.rhs) := by
      rw [betaEtaLongNF_eq_betaNF_of_isEtaLong (θ.toSubst.apply_hasType hrty)
            (hr_bnf_eq ▸ hr_bnf_bel.2), hr_bnf_eq]
    let t' := C.fill sig (betaEtaLongNF sig (θ.toSubst.apply rule.rhs))
    have ht'_bel : IsBetaEtaLongNF sig t' :=
      ctx_fill_betaEtaLongNF_replace hC hl_meta_ty
        (hasType_betaEtaLongNF (θ.toSubst.apply_hasType hrty)) (ws := [])
        (by simpa [hs_eq] using hs) (isBetaEtaLongNF_betaEtaLongNF (θ.toSubst.apply_hasType hrty))
    have hu_steps_t' : Relation.ReflTransGen FullBetaStep u t' := by
      rw [hu_eq]
      dsimp only [t']
      rw [hr_bel_eq]
      exact Ctx.fullBeta_steps hC (betaNF_steps hr_meta_ty)
    obtain ⟨τs, hs_ty⟩ := hs.hasType
    have hu_ty : HasType sig u τs := by
      rw [hu_eq]
      exact Ctx.hasType_replace hC hl_meta_ty hr_meta_ty (hs_eq ▸ hs_ty)
    have ht_eq_t' : t = t' := by
      have h1 := betaNF_eq_of_steps_normal hu_ty hβ ht_nf
      have h2 := betaNF_eq_of_steps_normal hu_ty hu_steps_t' ht'_bel.1
      exact h1.symm.trans h2
    refine ⟨hs, ht_eq_t' ▸ ht'_bel, rule, hrule, C, θ.toSubst, hC, ?_, ?_, ?_⟩
    · rwa [θ.toSubst_im]
    · rw [hs_eq, hl_bel_eq]
    · exact ht_eq_t'
  · rintro ⟨_, ht_bel, rule, hrule, C, γ, hC, hγ, hs_eq, ht_eq⟩
    have hwb := hR rule hrule
    rcases hwb with ⟨⟨_, hlnf, hrnf, hfv, _, _, _⟩, ⟨ι, hlty, hrty⟩, ⟨ar, har, _, _⟩⟩
    have har_le := har.ar_le_typeArity hlty hlnf
    let θ := γ.toMetaSubst rule.lhs.fvVars ar har_le hγ
    have hθ : ∀ v ∈ θ.im, IsBetaEtaLongNF sig v :=
      γ.toMetaSubst_im_subset_betaEtaLongNF rule.lhs.fvVars ar har_le hγ
    have hl_meta_bel : IsBetaEtaLongNF sig (metaSubst θ rule.lhs) :=
      lhs_metaSubst_mem_betaEtaLongNF (hR rule hrule) har θ hθ
    have hl_meta_ty : HasType sig (metaSubst θ rule.lhs) (.base ι) :=
      hasType_metaSubst θ hlty hlnf har.1.toMinArity
    have hr_meta_ty : HasType sig (metaSubst θ rule.rhs) (.base ι) :=
      hasType_metaSubst θ hrty hrnf har.2
    obtain ⟨hl_bnf_eq, hl_bnf_bel⟩ :=
      metaSubst_betaNF_eq_toSubst_betaNF (hR rule hrule) har θ hθ (Or.inl rfl)
    obtain ⟨hr_bnf_eq, hr_bnf_bel⟩ :=
      metaSubst_betaNF_eq_toSubst_betaNF (hR rule hrule) har θ hθ (Or.inr rfl)
    have hl_eq : betaEtaLongNF sig (γ.apply rule.lhs) = metaSubst θ rule.lhs := by
      rw [← term_toMetaSubst_toSubst_betaEtaLongNF har_le hγ hlty (Finset.Subset.refl _),
          betaEtaLongNF_eq_betaNF_of_isEtaLong (θ.toSubst.apply_hasType hlty)
            (hl_bnf_eq ▸ hl_bnf_bel.2),
          hl_bnf_eq, betaNF_eq_self hl_meta_ty hl_meta_bel.1]
    have hr_eq : betaEtaLongNF sig (γ.apply rule.rhs) = betaNF sig (metaSubst θ rule.rhs) := by
      rw [← term_toMetaSubst_toSubst_betaEtaLongNF har_le hγ hrty hfv,
          betaEtaLongNF_eq_betaNF_of_isEtaLong (θ.toSubst.apply_hasType hrty)
            (hr_bnf_eq ▸ hr_bnf_bel.2),
          hr_bnf_eq]
    refine ⟨C.fill sig (metaSubst θ rule.rhs),
      ⟨rule, hrule, ar, har, C, θ, hC, by rw [hs_eq, hl_eq], rfl⟩, ⟨?_, ht_bel.1⟩⟩
    rw [ht_eq, hr_eq]
    exact Ctx.fullBeta_steps hC (betaNF_steps hr_meta_ty)

/-- **Corollary 1** (`cor:result`, `main.tex:1115-1121`):
Given a well-behaved STMRS $\mathcal{R}$, the normalized rewrite relation
$\Rightarrow_\beta^! \cdot \Rightarrow_{\mathcal{R}}$ is terminating on terms in
$\mathrm{NF}(\eta^{-1})$ if and only if $\to_{\mathcal{R}}$ is terminating when viewing
$\mathcal{R}$ as an EPRS. -/
theorem terminating_betaNorm_stmrs_iff_eprs [DecidableEq F] [DecidableEq V]
    {sig : Signature S F V} {R : Set (Rule S F V)} (hR : IsWellBehavedSTMRS sig R) :
    (∀ s, IsEtaLong sig s →
      Relation.SN (RelComp BetaNormStep (STMRSStep sig R)) s) ↔
    Relation.Terminating (HRSStep sig R) := by
  constructor
  · intro hsn
    rw [Relation.Terminating.iff_isEmpty_chain]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
    have hstep : ∀ n, ∃ g, STMRSStep sig R (f n) g ∧ BetaNormStep g (f (n + 1)) := fun n ↦
      (stmrs_betaNorm_iff_eprs hR (hf n).1).mpr (hf n)
    choose g hg_step hg_beta using hstep
    let c : ℕ → TTerm S F V := fun n ↦ match n with
      | 0 => f 0
      | k + 1 => g k
    have hc_chain : ∀ n, RelComp BetaNormStep (STMRSStep sig R) (c n) (c (n + 1)) := by
      intro n
      cases n with
      | zero => exact ⟨f 0, ⟨.refl, (hf 0).1.1⟩, hg_step 0⟩
      | succ k => exact ⟨f (k + 1), hg_beta k, hg_step (k + 1)⟩
    have hsn0 := (Relation.SN.iff_isEmpty_chain).mp (hsn (f 0) (hf 0).1.2)
    exact hsn0.false ⟨c, rfl, hc_chain⟩
  · intro hterm s hs
    rw [Relation.SN.iff_isEmpty_chain]
    refine ⟨fun ⟨c, hc0, hc⟩ ↦ ?_⟩
    choose u hu_beta hu_step using hc
    have hu_bel_and_hrs : ∀ n, IsBetaEtaLongNF sig (u n) ∧
        (∀ k < n, HRSStep sig R (u k) (u (k + 1))) := by
      intro n
      induction n with
      | zero =>
        have hc0_el : IsEtaLong sig (c 0) := hc0.symm ▸ hs
        exact ⟨⟨(hu_beta 0).2, hc0_el.fullBeta_steps (hu_beta 0).1⟩,
          fun _ hk ↦ absurd hk (by omega)⟩
      | succ k ih =>
        have hhrs_k : HRSStep sig R (u k) (u (k + 1)) :=
          (stmrs_betaNorm_iff_eprs hR ih.1).mp ⟨c (k + 1), hu_step k, hu_beta (k + 1)⟩
        refine ⟨hhrs_k.2.1, fun m hm ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact ih.2 m hlt
        · exact hhrs_k
    have hhrs_chain : ∀ n, HRSStep sig R (u n) (u (n + 1)) :=
      fun n ↦ (hu_bel_and_hrs (n + 1)).2 n (Nat.lt_succ_self n)
    have hempty := (Relation.Terminating.iff_isEmpty_chain).mp hterm
    exact hempty.false ⟨u, hhrs_chain⟩

end MainTheorems

end Papers.arxiv_2606_25448
