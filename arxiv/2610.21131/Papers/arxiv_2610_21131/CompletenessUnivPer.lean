module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.CompletenessPer

/-!
# Universe PER Properties, Subtyping Respect, and Realizability (`sec_comp.tex:483–1192`)

This module formalizes Sections 6.6–6.7 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `UnivPer.functional`, `UnivPer.symm`, `UnivPer.trans`, `UnivPer.isPer`: functionality, symmetry,
  transitivity, and PER structure of `𝒰_i` and its element relations.
* `SemSubty.respects`, `SemSubty.trans`, `UnivPer.implies_subty`, `UnivElem.implies_subty`:
  semantic subtyping compatibility and transitivity.
* `UnivPer.realizability`, `UnivPer.readback_nf`, `UnivPer.ne_in_rel`, `UnivPer.readback_ty`:
  mutual realizability (reflection, reification, and type readback).

## Source correspondence

* Universe PER properties: `\label{lem:univ-functional}` (`UnivPer.functional`),
  `\label{lem:univ-sym}` (`UnivPer.symm`, `UnivPer.isPer`), `\label{lem:univ-trans}`
  (`UnivPer.trans`), `\label{lem:subty-respects}` (`SemSubty.respects`), `\label{lem:subty-trans}`
  (`SemSubty.trans`), `\label{lem:univ-implies-subty}` (`UnivPer.implies_subty`).
* Realizability: `\label{lem:realizability}` (`UnivPer.realizability`, `UnivPer.ne_in_rel`,
  `UnivPer.readback_nf`, `UnivPer.readback_ty`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Properties of `𝒰_i` (`\label{sec:comp:univ-props}`, `sec_comp.tex:483–1025`) -/

/-- Right irrelevance (functionality) of `𝒰_i`:
if `A ≈ B ∈ 𝒰_i ↘ R` and `A ≈ B' ∈ 𝒰_j ↘ R'`, then `R ⇔ R'`. -/
theorem UnivPer.functional {i j : ℕ} {A B B' : D} {R R' : D → D → Prop}
    (h1 : UnivPer i A B R) (h2 : UnivPer j A B' R') : RelEquiv R R' := by
  rw [univPer_iff] at h1 h2
  induction h1 generalizing j B' R' with
  | uNe _ _ _ hR =>
    cases h2 with
    | uNe _ _ _ hR' => exact hR.trans hR'.symm
  | uUniv _ hR =>
    cases h2 with
    | uUniv _ hR' => exact hR.trans hR'.symm
  | uNat hR =>
    cases h2 with
    | uNat hR' => exact hR.trans hR'.symm
  | @uPi A₁ A₂ T₁ T₂ ρ₁ ρ₂ R_I B₁ B₂ R_O R₁ _ _ hBT1 _ _ hR ihA ihCod =>
    cases h2 with
    | @uPi _ A₃ _ T₃ _ ρ₃ R_I' B₁' B₃ R_O' R₂ hA' _ hBT1' _ hCod' hR' =>
      have hEqI : RelEquiv R_I R_I' := ihA hA'
      have hEqPi : RelEquiv (PiPer R_I R_O) (PiPer R_I' R_O') := by
        refine relEquiv_iff.mpr (fun f f' => ⟨fun hf => piPer_iff.mpr ?_,
          fun hf' => piPer_iff.mpr ?_⟩)
        · intro a a' ha'
          have ha : R_I a a' := (hEqI.iff a a').mpr ha'
          have hEqB : B₁ ha = B₁' ha' := (hBT1 ha).det (hBT1' ha')
          have hU' : UnivPerAt j (fun k _ => UnivElem k) (B₁ ha) (B₃ ha') (R_O' ha') :=
            hEqB ▸ hCod' ha'
          have hEqO : RelEquiv (R_O ha) (R_O' ha') := ihCod ha hU'
          rcases piPer_iff.mp hf ha with ⟨c, c', hc, hc', hcc'⟩
          exact ⟨c, c', hc, hc', (hEqO.iff c c').mp hcc'⟩
        · intro a a' ha
          have ha' : R_I' a a' := (hEqI.iff a a').mp ha
          have hEqB : B₁ ha = B₁' ha' := (hBT1 ha).det (hBT1' ha')
          have hU' : UnivPerAt j (fun k _ => UnivElem k) (B₁ ha) (B₃ ha') (R_O' ha') :=
            hEqB ▸ hCod' ha'
          have hEqO : RelEquiv (R_O ha) (R_O' ha') := ihCod ha hU'
          rcases piPer_iff.mp hf' ha' with ⟨c, c', hc, hc', hcc'⟩
          exact ⟨c, c', hc, hc', (hEqO.iff c c').mpr hcc'⟩
      exact hR.trans (hEqPi.trans hR'.symm)

/-- Symmetry of `𝒰_i` and of every returned relation `R`. -/
theorem UnivPer.symm_both {i : ℕ} :
    ∀ {A A' : D} {R : D → D → Prop}, UnivPer i A A' R →
      UnivPer i A' A R ∧ (∀ {a a' : D}, R a a' → R a' a) := by
  induction i using Nat.strongRecOn with
  | ind i ih_lvl =>
    intro A A' R h
    rw [univPer_iff] at h
    induction h with
    | uNe A₁ A₂ hb hR =>
      refine ⟨UnivPer.uNe A₂ A₁ hb.symm hR, fun ha => ?_⟩
      exact (hR.iff _ _).mpr ((hR.iff _ _).mp ha).symm
    | @uUniv j R₀ hj hR =>
      refine ⟨UnivPer.uUniv hj hR, fun {a a'} ha => ?_⟩
      have hElem : UnivElem j a a' := (hR.iff a a').mp ha
      rw [univElem_iff] at hElem
      rcases hElem with ⟨R_a, hU_a⟩
      have hElem_sym : UnivElem j a' a :=
        univElem_iff.mpr ⟨R_a, (ih_lvl j hj hU_a).1⟩
      exact (hR.iff a' a).mpr hElem_sym
    | uNat hR =>
      refine ⟨UnivPer.uNat hR, fun ha => ?_⟩
      exact (hR.iff _ _).mpr ((hR.iff _ _).mp ha).symm
    | @uPi A₁ A₂ T₁ T₂ ρ₁ ρ₂ R_I B₁ B₂ R_O R₀ _ hPerI hBT1 hBT2 hCod hR ihA ihCod =>
      let B₂' : ∀ {b b' : D}, R_I b b' → D := fun h => B₂ (hPerI.symm h)
      let B₁' : ∀ {b b' : D}, R_I b b' → D := fun h => B₁ (hPerI.symm h)
      let R_O' : ∀ {b b' : D}, R_I b b' → D → D → Prop := fun h => R_O (hPerI.symm h)
      have hBT2' : ∀ {b b' : D} (h : R_I b b'), Eval T₂ (envExt ρ₂ b) (B₂' h) :=
        fun h => hBT2 (hPerI.symm h)
      have hBT1' : ∀ {b b' : D} (h : R_I b b'), Eval T₁ (envExt ρ₁ b') (B₁' h) :=
        fun h => hBT1 (hPerI.symm h)
      have hCod' : ∀ {b b' : D} (h : R_I b b'), UnivPer i (B₂' h) (B₁' h) (R_O' h) :=
        fun h => (ihCod (hPerI.symm h)).1
      have hEqO_all : ∀ {b b' : D} (h : R_I b b'), RelEquiv (R_O h) (R_O' h) := by
        intro b b' h
        have h_rev : R_I b' b := hPerI.symm h
        have h_bb : R_I b b := hPerI.self_left h
        have hEqB1 : B₁ h = B₁ h_bb := (hBT1 h).det (hBT1 h_bb)
        have hU_bb_1 : UnivPer i (B₁ h) (B₂ h_bb) (R_O h_bb) :=
          hEqB1 ▸ univPer_iff.mpr (hCod h_bb)
        have hEq1 : RelEquiv (R_O h) (R_O h_bb) :=
          UnivPer.functional (univPer_iff.mpr (hCod h)) hU_bb_1
        have hEqB2 : B₂ h_bb = B₂ h_rev := (hBT2 h_bb).det (hBT2 h_rev)
        have hU_bb_sym : UnivPer i (B₂ h_bb) (B₁ h_bb) (R_O h_bb) := (ihCod h_bb).1
        have hU_rev_sym : UnivPer i (B₂ h_bb) (B₁ h_rev) (R_O h_rev) :=
          hEqB2 ▸ (ihCod h_rev).1
        have hEq2 : RelEquiv (R_O h_bb) (R_O h_rev) :=
          UnivPer.functional hU_bb_sym hU_rev_sym
        exact hEq1.trans hEq2
      have hEqPi : RelEquiv R₀ (PiPer R_I R_O') := by
        refine relEquiv_iff.mpr (fun f f' => (hR.iff f f').trans ⟨fun hf => piPer_iff.mpr ?_,
          fun hf' => piPer_iff.mpr ?_⟩)
        · intro b b' h
          rcases piPer_iff.mp hf h with ⟨c, c', hc, hc', hcc'⟩
          exact ⟨c, c', hc, hc', ((hEqO_all h).iff c c').mp hcc'⟩
        · intro b b' h
          rcases piPer_iff.mp hf' h with ⟨c, c', hc, hc', hcc'⟩
          exact ⟨c, c', hc, hc', ((hEqO_all h).iff c c').mpr hcc'⟩
      refine ⟨UnivPer.uPi ihA.1 hPerI hBT2' hBT1' hCod' hEqPi, fun {f f'} hff' => ?_⟩
      apply (hR.iff f' f).mpr
      refine piPer_iff.mpr (fun {b b'} h => ?_)
      have h_rev : R_I b' b := hPerI.symm h
      rcases piPer_iff.mp ((hR.iff f f').mp hff') h_rev with ⟨c', c, hc', hc, hcc'⟩
      have h_sym_c : R_O h_rev c c' := (ihCod h_rev).2 hcc'
      exact ⟨c, c', hc, hc', ((hEqO_all h).iff c c').mpr h_sym_c⟩

/-- Symmetry of the universe PER `A ≈ A' ∈ 𝒰_i ↘ R` in its type arguments. -/
@[symm]
theorem UnivPer.symm {i : ℕ} {A A' : D} {R : D → D → Prop}
    (h : UnivPer i A A' R) : UnivPer i A' A R :=
  h.symm_both.1

/-- Symmetry of any element relation `R` returned by `A ≈ A' ∈ 𝒰_i ↘ R`. -/
theorem UnivPer.rel_symm {i : ℕ} {A A' : D} {R : D → D → Prop}
    (h : UnivPer i A A' R) {a a' : D} (ha : R a a') : R a' a :=
  h.symm_both.2 ha

/-- Symmetry of type-level universe relatedness `A ≈ A' ∈ 𝒰_i`. -/
@[symm]
theorem UnivElem.symm {i : ℕ} {A A' : D} (h : UnivElem i A A') : UnivElem i A' A := by
  rw [univElem_iff] at h ⊢
  rcases h with ⟨R, hR⟩
  exact ⟨R, hR.symm⟩

/-- Transitivity of `𝒰_i` and of every returned
relation `R`. -/
theorem UnivPer.trans_both {i : ℕ} :
    ∀ {A₁ A₂ : D} {R : D → D → Prop}, UnivPer i A₁ A₂ R →
      (∀ {j : ℕ} {A₃ : D} {R' : D → D → Prop},
        UnivPer j A₂ A₃ R' → UnivPer i A₁ A₃ R) ∧
      (∀ {a₁ a₂ a₃ : D}, R a₁ a₂ → R a₂ a₃ → R a₁ a₃) := by
  induction i using Nat.strongRecOn with
  | ind i ih_lvl =>
    intro A₁ A₂ R h1
    rw [univPer_iff] at h1
    induction h1 with
    | uNe A₁ _ hb1 hR1 =>
      refine ⟨fun h2 => ?_, fun ha1 ha2 => ?_⟩
      · rw [univPer_iff] at h2
        cases h2 with
        | uNe _ A₃ hb2 _ => exact UnivPer.uNe A₁ A₃ (hb1.trans hb2) hR1
      · exact (hR1.iff _ _).mpr (((hR1.iff _ _).mp ha1).trans ((hR1.iff _ _).mp ha2))
    | @uUniv k R₀ hki hR1 =>
      refine ⟨fun h2 => ?_, fun {a₁ a₂ a₃} ha1 ha2 => ?_⟩
      · rw [univPer_iff] at h2
        cases h2 with
        | uUniv _ _ => exact UnivPer.uUniv hki hR1
      · have hE1 : UnivElem k a₁ a₂ := (hR1.iff a₁ a₂).mp ha1
        have hE2 : UnivElem k a₂ a₃ := (hR1.iff a₂ a₃).mp ha2
        rw [univElem_iff] at hE1 hE2
        rcases hE1 with ⟨R₁, hU₁⟩
        rcases hE2 with ⟨R₂, hU₂⟩
        exact (hR1.iff a₁ a₃).mpr (univElem_iff.mpr ⟨R₁, (ih_lvl k hki hU₁).1 hU₂⟩)
    | uNat hR1 =>
      refine ⟨fun h2 => ?_, fun ha1 ha2 => ?_⟩
      · rw [univPer_iff] at h2
        cases h2 with
        | uNat _ => exact UnivPer.uNat hR1
      · exact (hR1.iff _ _).mpr (((hR1.iff _ _).mp ha1).trans ((hR1.iff _ _).mp ha2))
    | @uPi A₁ A₂ T₁ T₂ ρ₁ ρ₂ R_I B₁ B₂ R_O R₀ hA1 hPerI hBT1 hBT2 hCod1 hR1 ihA ihCod =>
      refine ⟨fun {j A₃ R'} h2 => ?_, fun {f₁ f₂ f₃} hf12 hf23 => ?_⟩
      · rw [univPer_iff] at h2
        cases h2 with
        | @uPi _ A₃ _ T₃ _ ρ₃ R_I' B₂' B₃ R_O' R₁ hA2 _ hBT2' hBT3 hCod2 _ =>
          have hEqI : RelEquiv R_I R_I' :=
            UnivPer.functional (univPer_iff.mpr hA1).symm (univPer_iff.mpr hA2)
          let B₁'' : ∀ {a a' : D}, R_I a a' → D := fun h => B₁ (hPerI.self_left h)
          let B₃'' : ∀ {a a' : D}, R_I a a' → D := fun h => B₃ ((hEqI.iff _ _).mp h)
          let R_O'' : ∀ {a a' : D}, R_I a a' → D → D → Prop :=
            fun h => R_O (hPerI.self_left h)
          have hBT1'' : ∀ {a a' : D} (h : R_I a a'), Eval T₁ (envExt ρ₁ a) (B₁'' h) :=
            fun h => hBT1 (hPerI.self_left h)
          have hBT3'' : ∀ {a a' : D} (h : R_I a a'), Eval T₃ (envExt ρ₃ a') (B₃'' h) :=
            fun h => hBT3 ((hEqI.iff _ _).mp h)
          have hCod'' : ∀ {a a' : D} (h : R_I a a'), UnivPer i (B₁'' h) (B₃'' h) (R_O'' h) := by
            intro a a' h
            have h_aa : R_I a a := hPerI.self_left h
            have h' : R_I' a a' := (hEqI.iff a a').mp h
            have hEqB2 : B₂ h_aa = B₂' h' := (hBT2 h_aa).det (hBT2' h')
            have hU2 : UnivPer j (B₂ h_aa) (B₃ h') (R_O' h') :=
              hEqB2 ▸ univPer_iff.mpr (hCod2 h')
            exact (ihCod h_aa).1 hU2
          have hEqPi : RelEquiv R₀ (PiPer R_I R_O'') := by
            refine relEquiv_iff.mpr (fun f f' => (hR1.iff f f').trans
              ⟨fun hf => piPer_iff.mpr ?_, fun hf => piPer_iff.mpr ?_⟩)
            · intro a a' h
              have h_aa : R_I a a := hPerI.self_left h
              have hEqB1 : B₁ h = B₁ h_aa := (hBT1 h).det (hBT1 h_aa)
              have hU_aa : UnivPer i (B₁ h) (B₂ h_aa) (R_O h_aa) :=
                hEqB1 ▸ univPer_iff.mpr (hCod1 h_aa)
              have hEqO : RelEquiv (R_O h) (R_O h_aa) :=
                UnivPer.functional (univPer_iff.mpr (hCod1 h)) hU_aa
              rcases piPer_iff.mp hf h with ⟨c, c', hc, hc', hcc'⟩
              exact ⟨c, c', hc, hc', (hEqO.iff c c').mp hcc'⟩
            · intro a a' h
              have h_aa : R_I a a := hPerI.self_left h
              have hEqB1 : B₁ h = B₁ h_aa := (hBT1 h).det (hBT1 h_aa)
              have hU_aa : UnivPer i (B₁ h) (B₂ h_aa) (R_O h_aa) :=
                hEqB1 ▸ univPer_iff.mpr (hCod1 h_aa)
              have hEqO : RelEquiv (R_O h) (R_O h_aa) :=
                UnivPer.functional (univPer_iff.mpr (hCod1 h)) hU_aa
              rcases piPer_iff.mp hf h with ⟨c, c', hc, hc', hcc'⟩
              exact ⟨c, c', hc, hc', (hEqO.iff c c').mpr hcc'⟩
          exact UnivPer.uPi (ihA.1 (univPer_iff.mpr hA2)) hPerI hBT1'' hBT3'' hCod'' hEqPi
      · apply (hR1.iff f₁ f₃).mpr
        refine piPer_iff.mpr (fun {a a'} h => ?_)
        have h_aa : R_I a a := hPerI.self_left h
        rcases piPer_iff.mp ((hR1.iff f₁ f₂).mp hf12) h_aa with ⟨c₁, c₂, hc₁, hc₂, h12⟩
        rcases piPer_iff.mp ((hR1.iff f₂ f₃).mp hf23) h with ⟨c₂', c₃, hc₂', hc₃, h23⟩
        cases hc₂.det hc₂'
        have hEqB1 : B₁ h_aa = B₁ h := (hBT1 h_aa).det (hBT1 h)
        have hU_h : UnivPer i (B₁ h_aa) (B₂ h) (R_O h) := hEqB1 ▸ univPer_iff.mpr (hCod1 h)
        have hEqO : RelEquiv (R_O h_aa) (R_O h) :=
          UnivPer.functional (univPer_iff.mpr (hCod1 h_aa)) hU_h
        have h12' : R_O h c₁ c₂ := (hEqO.iff c₁ c₂).mp h12
        exact ⟨c₁, c₃, hc₁, hc₃, (ihCod h).2 h12' h23⟩

/-- Transitivity of the universe PER `A₁ ≈ A₂ ∈ 𝒰_i ↘ R` across `A₂ ≈ A₃ ∈ 𝒰_j ↘ R'`. -/
theorem UnivPer.trans {i j : ℕ} {A₁ A₂ A₃ : D} {R R' : D → D → Prop}
    (h1 : UnivPer i A₁ A₂ R) (h2 : UnivPer j A₂ A₃ R') :
    UnivPer i A₁ A₃ R :=
  h1.trans_both.1 h2

/-- Transitivity of any element relation `R` returned by `A₁ ≈ A₂ ∈ 𝒰_i ↘ R`. -/
theorem UnivPer.rel_trans {i : ℕ} {A₁ A₂ : D} {R : D → D → Prop}
    (h : UnivPer i A₁ A₂ R) {a₁ a₂ a₃ : D} (h12 : R a₁ a₂) (h23 : R a₂ a₃) :
    R a₁ a₃ :=
  h.trans_both.2 h12 h23

/-- Every relation `R` returned by `A ≈ A' ∈ 𝒰_i ↘ R` is a PER (`IsPer R`). -/
theorem UnivPer.isPer {i : ℕ} {A A' : D} {R : D → D → Prop}
    (h : UnivPer i A A' R) : IsPer R :=
  isPer_iff.mpr ⟨h.rel_symm, h.rel_trans⟩

/-- Left self-relatedness `A ≈ A ∈ 𝒰_i ↘ R` from `A ≈ A' ∈ 𝒰_i ↘ R`. -/
theorem UnivPer.self_left {i : ℕ} {A A' : D} {R : D → D → Prop}
    (h : UnivPer i A A' R) : UnivPer i A A R :=
  h.trans h.symm

/-- Right self-relatedness `A' ≈ A' ∈ 𝒰_i ↘ R` from `A ≈ A' ∈ 𝒰_i ↘ R`. -/
theorem UnivPer.self_right {i : ℕ} {A A' : D} {R : D → D → Prop}
    (h : UnivPer i A A' R) : UnivPer i A' A' R :=
  h.symm.trans h

/-- Transitivity of type-level universe relatedness `UnivElem i`. -/
@[trans]
theorem UnivElem.trans {i : ℕ} {A₁ A₂ A₃ : D}
    (h1 : UnivElem i A₁ A₂) (h2 : UnivElem i A₂ A₃) : UnivElem i A₁ A₃ := by
  rw [univElem_iff] at h1 h2 ⊢
  rcases h1 with ⟨R₁, hR₁⟩
  rcases h2 with ⟨_, hR₂⟩
  exact ⟨R₁, hR₁.trans hR₂⟩

/-- Left self-relatedness `A ≈ A ∈ 𝒰_i` from `A ≈ A' ∈ 𝒰_i`. -/
theorem UnivElem.self_left {i : ℕ} {A A' : D} (h : UnivElem i A A') : UnivElem i A A :=
  h.trans h.symm

/-- Right self-relatedness `A' ≈ A' ∈ 𝒰_i` from `A ≈ A' ∈ 𝒰_i`. -/
theorem UnivElem.self_right {i : ℕ} {A A' : D} (h : UnivElem i A A') : UnivElem i A' A' :=
  h.symm.trans h

/-! ## Properties of Semantic Subtyping `<:_i` (`sec_comp.tex:804–1025`) -/

/-- If `A <:_i A'`, `A ≈ B ∈ 𝒰_i ↘ R`, and
`A' ≈ B' ∈ 𝒰_i ↘ R'`, then `a ≈ a' ∈ R` implies `a ≈ a' ∈ R'`. -/
theorem SemSubty.respects {i : ℕ} {A A' B B' : D} {R R' : D → D → Prop}
    (hsub : SemSubty i A A') (hA : UnivPer i A B R) (hA' : UnivPer i A' B' R')
    {a a' : D} (ha : R a a') : R' a a' := by
  induction hsub generalizing B B' R R' a a' with
  | subNe _ _ _ =>
    rw [univPer_iff] at hA hA'
    cases hA with
    | uNe _ _ _ hR =>
      cases hA' with
      | uNe _ _ _ hR' => exact (hR'.iff a a').mpr ((hR.iff a a').mp ha)
  | subUniv hjk _ =>
    rw [univPer_iff] at hA hA'
    cases hA with
    | uUniv _ hR =>
      cases hA' with
      | uUniv _ hR' =>
        exact (hR'.iff a a').mpr (((hR.iff a a').mp ha).cumul hjk)
  | subNat =>
    rw [univPer_iff] at hA hA'
    cases hA with
    | uNat hR =>
      cases hA' with
      | uNat hR' => exact (hR'.iff a a').mpr ((hR.iff a a').mp ha)
  | @subPi A₁ A₂ T₁ T₂ ρ₁ ρ₂ R_I C₁ C₂ hDom hBT1 hBT2 _ _ _ ihCod =>
    rw [univPer_iff] at hA hA'
    cases hA with
    | @uPi _ _ _ _ _ _ R_I1 C₁' _ R_O1 _ hA1 _ hBT1' _ hCod1 hR1 =>
      cases hA' with
      | @uPi _ _ _ _ _ _ R_I2 C₂' _ R_O2 _ hA2 _ hBT2' _ hCod2 hR2 =>
        have hEq1 : RelEquiv R_I R_I1 := UnivPer.functional hDom (univPer_iff.mpr hA1)
        have hEq2 : RelEquiv R_I R_I2 := UnivPer.functional hDom.symm (univPer_iff.mpr hA2)
        apply (hR2.iff a a').mpr
        refine piPer_iff.mpr (fun {x x'} hx2 => ?_)
        have hx : R_I x x' := (hEq2.iff x x').mpr hx2
        have hx_self : R_I x x := hDom.isPer.self_left hx
        have hx1 : R_I1 x x' := (hEq1.iff x x').mp hx
        have hEqC1 : C₁ hx_self = C₁' hx1 := (hBT1 hx_self).det (hBT1' hx1)
        have hEqC2 : C₂ hx_self = C₂' hx2 := (hBT2 hx_self).det (hBT2' hx2)
        have hUC1 : UnivPer i (C₁ hx_self) _ (R_O1 hx1) :=
          hEqC1 ▸ univPer_iff.mpr (hCod1 hx1)
        have hUC2 : UnivPer i (C₂ hx_self) _ (R_O2 hx2) :=
          hEqC2 ▸ univPer_iff.mpr (hCod2 hx2)
        rcases piPer_iff.mp ((hR1.iff a a').mp ha) hx1 with ⟨c, c', hc, hc', hcc'⟩
        exact ⟨c, c', hc, hc', ihCod hx_self hUC1 hUC2 hcc'⟩

/-- Transitivity of `<:_i`:
if `A <:_i B` and `B <:_i C`, then `A <:_i C`. -/
theorem SemSubty.trans {i : ℕ} {A B C : D}
    (h1 : SemSubty i A B) (h2 : SemSubty i B C) : SemSubty i A C := by
  induction h1 generalizing C with
  | subNe A₁ _ hb1 =>
    cases h2 with
    | subNe _ C₁ hb2 => exact SemSubty.subNe A₁ C₁ (hb1.trans hb2)
  | subUniv hjk1 _ =>
    cases h2 with
    | subUniv hkl2 hli2 => exact SemSubty.subUniv (Nat.le_trans hjk1 hkl2) hli2
  | subNat => exact h2
  | @subPi A₁ B₁ T₁ T₂ ρ₁ ρ₂ R_I D₁ D₂ hDom1 hBT1 hBT2 _ hPi1 _ ihCod =>
    cases h2 with
    | @subPi _ C₁ _ T₃ _ ρ₃ R_I' D₂' D₃ hDom2 hBT2' hBT3 hCod2 _ hPi3 =>
      have hEqI : RelEquiv R_I R_I' := UnivPer.functional hDom1.symm hDom2
      have hPerI : IsPer R_I := hDom1.isPer
      let D₁'' : ∀ {a a' : D}, R_I a a' → D := fun h => D₁ (hPerI.self_left h)
      let D₃'' : ∀ {a a' : D}, R_I a a' → D := fun h => D₃ ((hEqI.iff _ _).mp h)
      have hBT1'' : ∀ {a a' : D} (h : R_I a a'), Eval T₁ (envExt ρ₁ a) (D₁'' h) :=
        fun h => hBT1 (hPerI.self_left h)
      have hBT3'' : ∀ {a a' : D} (h : R_I a a'), Eval T₃ (envExt ρ₃ a') (D₃'' h) :=
        fun h => hBT3 ((hEqI.iff _ _).mp h)
      refine SemSubty.subPi (hDom1.trans hDom2) hBT1'' hBT3'' ?_ hPi1 hPi3
      intro a a' ha
      have ha_self : R_I a a := hPerI.self_left ha
      have ha' : R_I' a a' := (hEqI.iff a a').mp ha
      have hEqD2 : D₂ ha_self = D₂' ha' := (hBT2 ha_self).det (hBT2' ha')
      have hSub23 : SemSubty i (D₂ ha_self) (D₃ ha') := hEqD2 ▸ hCod2 ha'
      exact ihCod ha_self hSub23

/-- Auxiliary structural recursion establishing that universe PER relatedness implies semantic
subtyping. -/
private theorem UnivPer.implies_subty_aux {i : ℕ} {A A' : D} {R : D → D → Prop}
    (h : UnivPer i A A' R) : SemSubty i A A' := by
  rw [univPer_iff] at h
  induction h with
  | uNe A₁ A₂ hb _ => exact SemSubty.subNe A₁ A₂ hb
  | uUniv hj _ => exact SemSubty.subUniv (Nat.le_refl _) hj
  | uNat _ => exact SemSubty.subNat
  | uPi hA hPerI hBT hBT' hCod hR _ ihCod =>
    have hPi : UnivPer i (.pi _ _ _) (.pi _ _ _) _ :=
      UnivPer.uPi (univPer_iff.mpr hA) hPerI hBT hBT' (fun h => univPer_iff.mpr (hCod h)) hR
    exact SemSubty.subPi (univPer_iff.mpr hA) hBT hBT' (fun h => ihCod h)
      (univElem_iff.mpr ⟨_, hPi.self_left⟩)
      (univElem_iff.mpr ⟨_, hPi.self_right⟩)

/-- If `A ≈ A' ∈ 𝒰_i ↘ R`, then `A <:_i A'`. -/
theorem UnivPer.implies_subty {i : ℕ} {A A' : D} {R : D → D → Prop}
    (h : UnivPer i A A' R) : SemSubty i A A' :=
  h.implies_subty_aux

/-- Type-level universe relatedness `A ≈ A' ∈ 𝒰_i` implies semantic subtyping `A <:_i A'`. -/
theorem UnivElem.implies_subty {i : ℕ} {A A' : D} (h : UnivElem i A A') :
    SemSubty i A A' := by
  rw [univElem_iff] at h
  rcases h with ⟨_, hR⟩
  exact hR.implies_subty

/-! ## Realizability (`\label{lem:realizability}`, `sec_comp.tex:1026–1192`) -/

/-- Realizability of the PER model:
given `A ≈ A' ∈ 𝒰_i ↘ R`:
1. if `a ≈ a' ∈ R`, then `↓^A(a) ≈ ↓^{A'}(a') ∈ Nf`;
2. if `e ≈ e' ∈ Ne`, then `↑^A(e) ≈ ↑^{A'}(e') ∈ R`;
3. `A ≈ A' ∈ Ty`. -/
theorem UnivPer.realizability {i : ℕ} :
    ∀ {A A' : D} {R : D → D → Prop}, UnivPer i A A' R →
      (∀ {a a' : D}, R a a' → PerNf (.down A a) (.down A' a')) ∧
      (∀ {e e' : Dn}, PerNe e e' → R (.up A e) (.up A' e')) ∧
      PerTy A A' := by
  induction i using Nat.strongRecOn with
  | ind i ih_lvl =>
    intro A A' R h
    rw [univPer_iff] at h
    induction h with
    | @uNe A₁ A₂ b b' R₀ hb hR =>
      refine ⟨fun {a a'} ha => ?_, fun {e e'} he => ?_, perTy_iff.mpr fun n => ?_⟩
      · have hNeu : PerNeu a a' := (hR.iff a a').mp ha
        cases hNeu with
        | mk B₁ B₂ he =>
          refine perNf_iff.mpr (fun n => ?_)
          rcases perNe_iff.mp he n with ⟨u, hu1, hu2⟩
          exact ⟨u, ReadNf.ne A₁ b B₁ hu1, ReadNf.ne A₂ b' B₂ hu2⟩
      · exact (hR.iff _ _).mpr (PerNeu.mk (.up A₁ b) (.up A₂ b') he)
      · rcases perNe_iff.mp hb n with ⟨u, hu1, hu2⟩
        exact ⟨u, ReadTy.ne A₁ hu1, ReadTy.ne A₂ hu2⟩
    | @uUniv j R₀ hj hR =>
      refine ⟨fun {a a'} ha => ?_, fun {e e'} he => ?_, perTy_iff.mpr fun n => ?_⟩
      · have hElem : UnivElem j a a' := (hR.iff a a').mp ha
        rw [univElem_iff] at hElem
        rcases hElem with ⟨R_a, hU_a⟩
        have hTy : PerTy a a' := (ih_lvl j hj hU_a).2.2
        refine perNf_iff.mpr (fun n => ?_)
        rcases perTy_iff.mp hTy n with ⟨W, hW1, hW2⟩
        exact ⟨W, ReadNf.ty j hW1, ReadNf.ty j hW2⟩
      · exact (hR.iff _ _).mpr
          (univElem_iff.mpr ⟨PerNeu, UnivPer.uNe (.u j) (.u j) he (RelEquiv.refl PerNeu)⟩)
      · exact ⟨.ty j, ReadTy.u n j, ReadTy.u n j⟩
    | @uNat R₀ hR =>
      refine ⟨fun {a a'} ha => ?_, fun {e e'} he => ?_, perTy_iff.mpr fun n => ?_⟩
      · exact ((hR.iff a a').mp ha).readback
      · exact (hR.iff _ _).mpr (PerNat.ne he)
      · exact ⟨.nat, ReadTy.n n, ReadTy.n n⟩
    | @uPi A₁ A₂ T₁ T₂ ρ₁ ρ₂ R_I B₁ B₂ R_O R₀ _ _ hBT1 hBT2 _ hR ihA ihCod =>
      refine ⟨fun {f f'} hff' => ?_, fun {e e'} he => ?_, perTy_iff.mpr fun n => ?_⟩
      · refine perNf_iff.mpr (fun n => ?_)
        have h_ln : R_I (.up A₁ (.var n)) (.up A₂ (.var n)) :=
          ihA.2.1 (PerNe.var n)
        rcases piPer_iff.mp ((hR.iff f f').mp hff') h_ln with ⟨c, c', hc, hc', hcc'⟩
        have hNfB : PerNf (.down (B₁ h_ln) c) (.down (B₂ h_ln) c') :=
          (ihCod h_ln).1 hcc'
        rcases perNf_iff.mp hNfB (n + 1) with ⟨w, hw1, hw2⟩
        exact ⟨.lam w,
          ReadNf.pi hc (hBT1 h_ln) hw1,
          ReadNf.pi hc' (hBT2 h_ln) hw2⟩
      · apply (hR.iff _ _).mpr
        refine piPer_iff.mpr (fun {a a'} ha => ?_)
        have hNf_a : PerNf (.down A₁ a) (.down A₂ a') := ihA.1 ha
        have hNe_app : PerNe (.app e (.down A₁ a)) (.app e' (.down A₂ a')) :=
          PerNe.app he hNf_a
        have hInO : R_O ha (.up (B₁ ha) (.app e (.down A₁ a)))
            (.up (B₂ ha) (.app e' (.down A₂ a'))) :=
          (ihCod ha).2.1 hNe_app
        exact ⟨.up (B₁ ha) (.app e (.down A₁ a)),
          .up (B₂ ha) (.app e' (.down A₂ a')),
          EvalApp.ne (hBT1 ha), EvalApp.ne (hBT2 ha), hInO⟩
      · rcases perTy_iff.mp ihA.2.2 n with ⟨W_A, hWA1, hWA2⟩
        have h_ln : R_I (.up A₁ (.var n)) (.up A₂ (.var n)) :=
          ihA.2.1 (PerNe.var n)
        have hTyB : PerTy (B₁ h_ln) (B₂ h_ln) := (ihCod h_ln).2.2
        rcases perTy_iff.mp hTyB (n + 1) with ⟨W_B, hWB1, hWB2⟩
        exact ⟨.pi W_A W_B,
          ReadTy.pi hWA1 (hBT1 h_ln) hWB1,
          ReadTy.pi hWA2 (hBT2 h_ln) hWB2⟩

/-- Elements of `R` read back to related normal forms. -/
theorem UnivPer.readback_nf {i : ℕ} {A A' : D} {R : D → D → Prop}
    (h : UnivPer i A A' R) {a a' : D} (ha : R a a') :
    PerNf (.down A a) (.down A' a') :=
  h.realizability.1 ha

/-- Related neutrals inhabit `R`. -/
theorem UnivPer.ne_in_rel {i : ℕ} {A A' : D} {R : D → D → Prop}
    (h : UnivPer i A A' R) {e e' : Dn} (he : PerNe e e') :
    R (.up A e) (.up A' e') :=
  h.realizability.2.1 he

/-- Related types in `𝒰_i` read back to the same
type normal form. -/
theorem UnivPer.readback_ty {i : ℕ} {A A' : D} {R : D → D → Prop}
    (h : UnivPer i A A' R) : PerTy A A' :=
  h.realizability.2.2

end Papers.arxiv_2610_21131
