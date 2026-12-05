module

/- Source paper attribution (adapted work):
   Adapted from: Lea Trogni, Gabriele Cecilia, and Alberto Momigliano,
   "Barbed Similarity for the pi-Calculus in Beluga: A Case Study in Coinductive Reasoning",
   arXiv:2607.12652 (v1), https://arxiv.org/abs/2607.12652v1, EPTCS 448, 2026, pp. 1-17,
   DOI: 10.4204/EPTCS.448.1.
   Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2607_12652.RawSyntax

/-!
# Capture-Avoiding Substitution on Raw $\pi$-Calculus Processes (`arXiv:2607.12652v1`)

This module defines capture-avoiding simultaneous substitution `RawProc.subst` on raw
$\pi$-calculus processes and establishes its compatibility with nominal $\alpha$-equivalence
(`AlphaEq.subst`, `AlphaEq.subst_id`, `AlphaEq.subst_comp`, `AlphaEq.subst_inp_fresh`,
`AlphaEq.subst_res_fresh`), providing the foundation for lifting simultaneous substitution to the
$\alpha$-quotient `Proc`.

## Main declarations

- `PiCalculus.RawProc.subst`: capture-avoiding simultaneous substitution on raw processes.
- `PiCalculus.RawProc.size_subst`, `PiCalculus.RawProc.freeNames_subst`: size and free-name
  behavior of raw substitution.
- `PiCalculus.RawProc.AlphaEq.subst`, `PiCalculus.RawProc.AlphaEq.subst_id`,
  `PiCalculus.RawProc.AlphaEq.subst_comp`: $\alpha$-invariance and monoid laws for raw
  substitution.
- `PiCalculus.RawProc.AlphaEq.subst_inp_fresh`, `PiCalculus.RawProc.AlphaEq.subst_res_fresh`:
  fresh-binder unfolding laws modulo $\alpha$-equivalence.

## Source correspondence

Supports simultaneous capture-avoiding substitutions $P\sigma$ in
`sections/pi.tex` and
`sections/context_lemma.tex` (Section 4).
-/

@[expose] public section

namespace Papers.arxiv_2607_12652.PiCalculus

namespace RawProc

/-- Capture-avoiding simultaneous substitution on raw $\pi$-calculus processes.
For bound names in `inp` and `res`, we rename to a fresh name avoiding the image of the
remaining free names under `σ`. -/
def subst (σ : Subst) : RawProc → RawProc
  | .zero => .zero
  | .inp x y P =>
      let w := freshName ((P.freeNames.erase y).image σ)
      .inp (σ x) w (P.subst (σ.update y w))
  | .out x y P => .out (σ x) (σ y) (P.subst σ)
  | .par P Q => .par (P.subst σ) (Q.subst σ)
  | .res y P =>
      let w := freshName ((P.freeNames.erase y).image σ)
      .res w (P.subst (σ.update y w))
  | .rep P => .rep (P.subst σ)

@[simp]
lemma size_subst (σ : Subst) (P : RawProc) : (P.subst σ).size = P.size := by
  induction P generalizing σ with
  | zero => rfl
  | inp x y P ih => simp [subst, ih]
  | out x y P ih => simp [subst, ih]
  | par P Q ihP ihQ => simp [subst, ihP, ihQ]
  | res y P ih => simp [subst, ih]
  | rep P ih => simp [subst, ih]

@[simp]
lemma subst_zero (σ : Subst) : RawProc.zero.subst σ = .zero := rfl

@[simp]
lemma subst_out (σ : Subst) (x y : Name) (P : RawProc) :
    (RawProc.out x y P).subst σ = .out (σ x) (σ y) (P.subst σ) := rfl

@[simp]
lemma subst_par (σ : Subst) (P Q : RawProc) :
    (RawProc.par P Q).subst σ = .par (P.subst σ) (Q.subst σ) := rfl

@[simp]
lemma subst_rep (σ : Subst) (P : RawProc) :
    (RawProc.rep P).subst σ = .rep (P.subst σ) := rfl

lemma freeNames_subst (σ : Subst) (P : RawProc) :
    (P.subst σ).freeNames = P.freeNames.image σ := by
  induction P generalizing σ with
  | zero => simp [subst]
  | inp x y P ih =>
      simp only [subst, freeNames_inp, ih]
      ext u
      simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, Finset.mem_image]
      set w := freshName ((P.freeNames.erase y).image σ)
      have hw : w ∉ (P.freeNames.erase y).image σ := freshName_notMem _
      constructor
      · rintro (rfl | ⟨huw, a, ha, haeq⟩)
        · exact ⟨x, Or.inl rfl, rfl⟩
        · have hay : a ≠ y := by
            rintro rfl
            simp only [Subst.update_self] at haeq
            exact huw haeq.symm
          rw [Subst.update_of_ne _ hay] at haeq
          exact ⟨a, Or.inr ⟨hay, ha⟩, haeq⟩
      · rintro ⟨a, (rfl | ⟨hay, ha⟩), rfl⟩
        · left; rfl
        · right
          refine ⟨?_, a, ha, ?_⟩
          · intro hweq
            exact hw (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hay, ha⟩, hweq⟩)
          · simp [hay]
  | out x y P ih =>
      simp only [subst, freeNames_out, ih, Finset.image_union, Finset.image_insert,
        Finset.image_singleton]
  | par P Q ihP ihQ =>
      simp only [subst, freeNames_par, ihP, ihQ, Finset.image_union]
  | res y P ih =>
      simp only [subst, freeNames_res, ih]
      ext u
      simp only [Finset.mem_erase, ne_eq, Finset.mem_image]
      set w := freshName ((P.freeNames.erase y).image σ)
      have hw : w ∉ (P.freeNames.erase y).image σ := freshName_notMem _
      constructor
      · rintro ⟨huw, a, ha, haeq⟩
        have hay : a ≠ y := by
          rintro rfl
          simp only [Subst.update_self] at haeq
          exact huw haeq.symm
        rw [Subst.update_of_ne _ hay] at haeq
        exact ⟨a, ⟨hay, ha⟩, haeq⟩
      · rintro ⟨a, ⟨hay, ha⟩, rfl⟩
        refine ⟨?_, a, ha, ?_⟩
        · intro hweq
          exact hw (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hay, ha⟩, hweq⟩)
        · simp [hay]
  | rep P ih =>
      simp [subst, ih]

lemma AlphaEq.subst_congr {P : RawProc} {σ₁ σ₂ : Subst}
    (h : ∀ x ∈ P.freeNames, σ₁ x = σ₂ x) :
    AlphaEq (P.subst σ₁) (P.subst σ₂) := by
  induction P generalizing σ₁ σ₂ with
  | zero => exact .zero
  | inp x y P ih =>
      simp only [subst]
      have hx : σ₁ x = σ₂ x := h x (by simp)
      have himg : (P.freeNames.erase y).image σ₁ = (P.freeNames.erase y).image σ₂ := by
        ext u
        simp only [Finset.mem_image, Finset.mem_erase, ne_eq]
        constructor <;> rintro ⟨a, ⟨hay, ha⟩, rfl⟩ <;> refine ⟨a, ⟨hay, ha⟩, ?_⟩
        · exact (h a (by simp [hay, ha])).symm
        · exact h a (by simp [hay, ha])
      set w₁ := freshName ((P.freeNames.erase y).image σ₁)
      set w₂ := freshName ((P.freeNames.erase y).image σ₂)
      have hw : w₁ = w₂ := by simp [w₁, w₂, himg]
      rw [hx, hw]
      refine .inp (z := w₂) (by simp) (by simp) ?_
      simp only [swap_self]
      refine ih ?_
      intro a ha
      by_cases hay : a = y
      · subst hay; simp
      · simp only [Subst.update_of_ne _ hay]
        exact h a (by simp [hay, ha])
  | out x y P ih =>
      simp only [subst]
      have hx : σ₁ x = σ₂ x := h x (by simp)
      have hy : σ₁ y = σ₂ y := h y (by simp)
      rw [hx, hy]
      exact .out (ih fun a ha ↦ h a (by simp [ha]))
  | par P Q ihP ihQ =>
      exact .par (ihP fun a ha ↦ h a (by simp [ha])) (ihQ fun a ha ↦ h a (by simp [ha]))
  | res y P ih =>
      simp only [subst]
      have himg : (P.freeNames.erase y).image σ₁ = (P.freeNames.erase y).image σ₂ := by
        ext u
        simp only [Finset.mem_image, Finset.mem_erase, ne_eq]
        constructor <;> rintro ⟨a, ⟨hay, ha⟩, rfl⟩ <;> refine ⟨a, ⟨hay, ha⟩, ?_⟩
        · exact (h a (by simp [hay, ha])).symm
        · exact h a (by simp [hay, ha])
      set w₁ := freshName ((P.freeNames.erase y).image σ₁)
      set w₂ := freshName ((P.freeNames.erase y).image σ₂)
      have hw : w₁ = w₂ := by simp [w₁, w₂, himg]
      rw [hw]
      refine .res (z := w₂) (by simp) (by simp) ?_
      simp only [swap_self]
      refine ih ?_
      intro a ha
      by_cases hay : a = y
      · subst hay; simp
      · simp only [Subst.update_of_ne _ hay]
        exact h a (by simp [hay, ha])
  | rep P ih =>
      exact .rep (ih h)

private lemma subst_swap_aux :
    ∀ n : ℕ, ∀ {P : RawProc}, P.size ≤ n → ∀ {σ : Subst} {a b : Name},
      AlphaEq ((P.swap a b).subst σ) (P.subst (σ.comp (Subst.ofSwap a b))) := by
  intro n
  induction n with
  | zero =>
      intro P hle
      have := P.size_pos
      omega
  | succ n ih =>
      intro P hle σ a b
      cases P with
      | zero => exact .zero
      | inp x y P =>
          simp only [size] at hle
          simp only [swap_inp, subst]
          set w₁ := freshName (((P.swap a b).freeNames.erase (Equiv.swap a b y)).image σ)
          set w₂ := freshName ((P.freeNames.erase y).image (σ.comp (Subst.ofSwap a b)))
          have himg : ((P.swap a b).freeNames.erase (Equiv.swap a b y)).image σ =
              (P.freeNames.erase y).image (σ.comp (Subst.ofSwap a b)) := by
            ext u
            simp only [Finset.mem_image, Finset.mem_erase, ne_eq, mem_freeNames_swap,
              Subst.comp_apply, Subst.ofSwap_apply]
            constructor
            · rintro ⟨c, ⟨hne, hc⟩, rfl⟩
              refine ⟨Equiv.swap a b c, ⟨?_, hc⟩, by simp⟩
              intro heq
              exact hne (Equiv.swap_apply_eq_iff.mp heq)
            · rintro ⟨c, ⟨hne, hc⟩, rfl⟩
              refine ⟨Equiv.swap a b c, ⟨?_, by simpa using hc⟩, by simp⟩
              intro heq
              exact hne (by simpa using congrArg (Equiv.swap a b) heq)
          have hw : w₁ = w₂ := by simp [w₁, w₂, himg]
          rw [hw]
          refine .inp (z := w₂) (by simp) (by simp) ?_
          simp only [swap_self]
          have h1 := ih (P := P) (by omega) (σ := σ.update (Equiv.swap a b y) w₂) (a := a) (b := b)
          refine AlphaEq.trans h1 (AlphaEq.subst_congr ?_)
          intro u _
          by_cases huy : u = y
          · subst huy; simp
          · have hne : Equiv.swap a b u ≠ Equiv.swap a b y :=
              fun h ↦ huy ((Equiv.swap a b).injective h)
            simp [hne, huy]
      | out x y P =>
          simp only [size] at hle
          simp only [swap_out, subst, Subst.comp_apply, Subst.ofSwap_apply]
          exact .out (ih (by omega))
      | par P Q =>
          simp only [size] at hle
          simp only [swap_par, subst]
          exact .par (ih (by omega)) (ih (by omega))
      | res y P =>
          simp only [size] at hle
          simp only [swap_res, subst]
          set w₁ := freshName (((P.swap a b).freeNames.erase (Equiv.swap a b y)).image σ)
          set w₂ := freshName ((P.freeNames.erase y).image (σ.comp (Subst.ofSwap a b)))
          have himg : ((P.swap a b).freeNames.erase (Equiv.swap a b y)).image σ =
              (P.freeNames.erase y).image (σ.comp (Subst.ofSwap a b)) := by
            ext u
            simp only [Finset.mem_image, Finset.mem_erase, ne_eq, mem_freeNames_swap,
              Subst.comp_apply, Subst.ofSwap_apply]
            constructor
            · rintro ⟨c, ⟨hne, hc⟩, rfl⟩
              refine ⟨Equiv.swap a b c, ⟨?_, hc⟩, by simp⟩
              intro heq
              exact hne (Equiv.swap_apply_eq_iff.mp heq)
            · rintro ⟨c, ⟨hne, hc⟩, rfl⟩
              refine ⟨Equiv.swap a b c, ⟨?_, by simpa using hc⟩, by simp⟩
              intro heq
              exact hne (by simpa using congrArg (Equiv.swap a b) heq)
          have hw : w₁ = w₂ := by simp [w₁, w₂, himg]
          rw [hw]
          refine .res (z := w₂) (by simp) (by simp) ?_
          simp only [swap_self]
          have h1 := ih (P := P) (by omega) (σ := σ.update (Equiv.swap a b y) w₂) (a := a) (b := b)
          refine AlphaEq.trans h1 (AlphaEq.subst_congr ?_)
          intro u _
          by_cases huy : u = y
          · subst huy; simp
          · have hne : Equiv.swap a b u ≠ Equiv.swap a b y :=
              fun h ↦ huy ((Equiv.swap a b).injective h)
            simp [hne, huy]
      | rep P =>
          simp only [size] at hle
          exact .rep (ih (by omega))

lemma AlphaEq.subst_swap {P : RawProc} {σ : Subst} {a b : Name} :
    AlphaEq ((P.swap a b).subst σ) (P.subst (σ.comp (Subst.ofSwap a b))) :=
  subst_swap_aux P.size le_rfl

lemma AlphaEq.swap_subst {P : RawProc} {σ : Subst} {a b : Name} :
    AlphaEq ((P.subst σ).swap a b) (P.subst ((Subst.ofSwap a b).comp σ)) := by
  induction P generalizing σ a b with
  | zero => exact .zero
  | inp x y P ih =>
      simp only [subst, swap_inp]
      set w₁ := freshName ((P.freeNames.erase y).image σ)
      set w₂ := freshName ((P.freeNames.erase y).image ((Subst.ofSwap a b).comp σ))
      have hw₁ : w₁ ∉ (P.freeNames.erase y).image σ := freshName_notMem _
      have hw₂ : w₂ ∉ (P.freeNames.erase y).image ((Subst.ofSwap a b).comp σ) := freshName_notMem _
      obtain ⟨u, hu⟩ := exists_freshName
        (((P.subst (σ.update y w₁)).swap a b).freeNames ∪
          (P.subst (((Subst.ofSwap a b).comp σ).update y w₂)).freeNames ∪
          (P.freeNames.erase y).image ((Subst.ofSwap a b).comp σ) ∪
            {a, b, w₁, Equiv.swap a b w₁, w₂})
      have huP : u ∉ (P.freeNames.erase y).image ((Subst.ofSwap a b).comp σ) :=
        fun h ↦ hu (by simp [h])
      have hup₁ : u ∉ ((P.subst (σ.update y w₁)).swap a b).freeNames := fun h ↦ hu (by simp [h])
      have hup₂ : u ∉ (P.subst (((Subst.ofSwap a b).comp σ).update y w₂)).freeNames :=
        fun h ↦ hu (by simp [h])
      refine .inp (z := u) (fun h ↦ hup₁ (Finset.mem_of_mem_erase h))
        (fun h ↦ hup₂ (Finset.mem_of_mem_erase h)) ?_
      have hL1 : AlphaEq (((P.subst (σ.update y w₁)).swap a b).swap (Equiv.swap a b w₁) u)
          ((P.subst (((Subst.ofSwap a b).comp (σ.update y w₁)))).swap (Equiv.swap a b w₁) u) :=
        ih.swap (Equiv.swap a b w₁) u
      have hL2 : AlphaEq ((P.subst (((Subst.ofSwap a b).comp (σ.update y w₁)))).swap
            (Equiv.swap a b w₁) u)
          (P.subst ((Subst.ofSwap (Equiv.swap a b w₁) u).comp
            ((Subst.ofSwap a b).comp (σ.update y w₁)))) :=
        ih
      have hR : AlphaEq ((P.subst (((Subst.ofSwap a b).comp σ).update y w₂)).swap w₂ u)
          (P.subst ((Subst.ofSwap w₂ u).comp (((Subst.ofSwap a b).comp σ).update y w₂))) :=
        ih
      refine (hL1.trans hL2).trans ((AlphaEq.subst_congr ?_).trans hR.symm)
      intro v hv
      simp only [Subst.comp_apply, Subst.ofSwap_apply]
      by_cases hvy : v = y
      · subst hvy; simp
      · have hv_mem : v ∈ P.freeNames.erase y := Finset.mem_erase.mpr ⟨hvy, hv⟩
        simp only [Subst.update_of_ne _ hvy]
        have h1 : σ v ≠ w₁ := fun heq ↦ hw₁ (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
        have h2 : Equiv.swap a b (σ v) ≠ Equiv.swap a b w₁ := fun heq ↦
          h1 ((Equiv.swap a b).injective heq)
        have h3 : Equiv.swap a b (σ v) ≠ u := fun heq ↦
          huP (Finset.mem_image.mpr ⟨v, hv_mem, by simpa using heq⟩)
        have h4 : Equiv.swap a b (σ v) ≠ w₂ := fun heq ↦
          hw₂ (Finset.mem_image.mpr ⟨v, hv_mem, by simpa using heq⟩)
        rw [Equiv.swap_apply_of_ne_of_ne h2 h3]
        exact (Equiv.swap_apply_of_ne_of_ne h4 h3).symm
  | out x y P ih => exact .out ih
  | par P Q ihP ihQ => exact .par ihP ihQ
  | res y P ih =>
      simp only [subst, swap_res]
      set w₁ := freshName ((P.freeNames.erase y).image σ)
      set w₂ := freshName ((P.freeNames.erase y).image ((Subst.ofSwap a b).comp σ))
      have hw₁ : w₁ ∉ (P.freeNames.erase y).image σ := freshName_notMem _
      have hw₂ : w₂ ∉ (P.freeNames.erase y).image ((Subst.ofSwap a b).comp σ) := freshName_notMem _
      obtain ⟨u, hu⟩ := exists_freshName
        (((P.subst (σ.update y w₁)).swap a b).freeNames ∪
          (P.subst (((Subst.ofSwap a b).comp σ).update y w₂)).freeNames ∪
          (P.freeNames.erase y).image ((Subst.ofSwap a b).comp σ) ∪
            {a, b, w₁, Equiv.swap a b w₁, w₂})
      have huP : u ∉ (P.freeNames.erase y).image ((Subst.ofSwap a b).comp σ) :=
        fun h ↦ hu (by simp [h])
      have hup₁ : u ∉ ((P.subst (σ.update y w₁)).swap a b).freeNames := fun h ↦ hu (by simp [h])
      have hup₂ : u ∉ (P.subst (((Subst.ofSwap a b).comp σ).update y w₂)).freeNames :=
        fun h ↦ hu (by simp [h])
      refine .res (z := u) (fun h ↦ hup₁ (Finset.mem_of_mem_erase h))
        (fun h ↦ hup₂ (Finset.mem_of_mem_erase h)) ?_
      have hL1 : AlphaEq (((P.subst (σ.update y w₁)).swap a b).swap (Equiv.swap a b w₁) u)
          ((P.subst (((Subst.ofSwap a b).comp (σ.update y w₁)))).swap (Equiv.swap a b w₁) u) :=
        ih.swap (Equiv.swap a b w₁) u
      have hL2 : AlphaEq ((P.subst (((Subst.ofSwap a b).comp (σ.update y w₁)))).swap
            (Equiv.swap a b w₁) u)
          (P.subst ((Subst.ofSwap (Equiv.swap a b w₁) u).comp
            ((Subst.ofSwap a b).comp (σ.update y w₁)))) :=
        ih
      have hR : AlphaEq ((P.subst (((Subst.ofSwap a b).comp σ).update y w₂)).swap w₂ u)
          (P.subst ((Subst.ofSwap w₂ u).comp (((Subst.ofSwap a b).comp σ).update y w₂))) :=
        ih
      refine (hL1.trans hL2).trans ((AlphaEq.subst_congr ?_).trans hR.symm)
      intro v hv
      simp only [Subst.comp_apply, Subst.ofSwap_apply]
      by_cases hvy : v = y
      · subst hvy; simp
      · have hv_mem : v ∈ P.freeNames.erase y := Finset.mem_erase.mpr ⟨hvy, hv⟩
        simp only [Subst.update_of_ne _ hvy]
        have h1 : σ v ≠ w₁ := fun heq ↦ hw₁ (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
        have h2 : Equiv.swap a b (σ v) ≠ Equiv.swap a b w₁ := fun heq ↦
          h1 ((Equiv.swap a b).injective heq)
        have h3 : Equiv.swap a b (σ v) ≠ u := fun heq ↦
          huP (Finset.mem_image.mpr ⟨v, hv_mem, by simpa using heq⟩)
        have h4 : Equiv.swap a b (σ v) ≠ w₂ := fun heq ↦
          hw₂ (Finset.mem_image.mpr ⟨v, hv_mem, by simpa using heq⟩)
        rw [Equiv.swap_apply_of_ne_of_ne h2 h3]
        exact (Equiv.swap_apply_of_ne_of_ne h4 h3).symm
  | rep P ih => exact .rep ih

private lemma subst_alphaEq_aux :
    ∀ n : ℕ, ∀ {P Q : RawProc}, P.size ≤ n → AlphaEq P Q → ∀ σ : Subst,
      AlphaEq (P.subst σ) (Q.subst σ) := by
  intro n
  induction n with
  | zero =>
      intro P _ hle
      have := P.size_pos
      omega
  | succ n ih =>
      intro P Q hle hPQ σ
      cases hPQ with
      | zero => exact .zero
      | @inp x y₁ y₂ P₁ P₂ z hz₁ hz₂ hsub =>
          simp only [size] at hle
          simp only [subst]
          have hfn : P₁.freeNames.erase y₁ = P₂.freeNames.erase y₂ := by
            have heq := hsub.freeNames_eq
            ext u
            simp only [Finset.mem_erase, ne_eq]
            constructor
            · rintro ⟨huy₁, hu⟩
              have huz : u ≠ z := fun hzu ↦
                hz₁ (Finset.mem_erase.mpr ⟨by rwa [← hzu], by simpa [hzu] using hu⟩)
              have hu1 : u ∈ (P₁.swap y₁ z).freeNames := by
                rw [mem_freeNames_swap, Equiv.swap_apply_of_ne_of_ne huy₁ huz]
                exact hu
              rw [heq, mem_freeNames_swap] at hu1
              by_cases huy₂ : u = y₂
              · subst huy₂
                exfalso
                by_cases hu'z : u = z
                · exact huz hu'z
                · exact hz₂ (Finset.mem_erase.mpr
                    ⟨fun h ↦ hu'z h.symm, by simpa [Equiv.swap_apply_left] using hu1⟩)
              · refine ⟨huy₂, ?_⟩
                rwa [Equiv.swap_apply_of_ne_of_ne huy₂ huz] at hu1
            · rintro ⟨huy₂, hu⟩
              have huz : u ≠ z := fun hzu ↦
                hz₂ (Finset.mem_erase.mpr ⟨by rwa [← hzu], by simpa [hzu] using hu⟩)
              have hu2 : u ∈ (P₂.swap y₂ z).freeNames := by
                rw [mem_freeNames_swap, Equiv.swap_apply_of_ne_of_ne huy₂ huz]
                exact hu
              rw [← heq, mem_freeNames_swap] at hu2
              by_cases huy₁ : u = y₁
              · subst huy₁
                exfalso
                by_cases hu'z : u = z
                · exact huz hu'z
                · exact hz₁ (Finset.mem_erase.mpr
                    ⟨fun h ↦ hu'z h.symm, by simpa [Equiv.swap_apply_left] using hu2⟩)
              · refine ⟨huy₁, ?_⟩
                rwa [Equiv.swap_apply_of_ne_of_ne huy₁ huz] at hu2
          set w := freshName ((P₂.freeNames.erase y₂).image σ)
          have hw_eq : freshName ((P₁.freeNames.erase y₁).image σ) = w := by rw [hfn]
          rw [hw_eq]
          refine .inp (z := w) (by simp) (by simp) ?_
          simp only [swap_self]
          have hsub' := ih (by simp; omega) hsub (σ.update z w)
          have hL := (AlphaEq.subst_swap (P := P₁) (σ := σ.update z w) (a := y₁) (b := z)).symm
          have hR := AlphaEq.subst_swap (P := P₂) (σ := σ.update z w) (a := y₂) (b := z)
          have hLc : AlphaEq (P₁.subst ((σ.update z w).comp (Subst.ofSwap y₁ z)))
              (P₁.subst (σ.update y₁ w)) := by
            refine AlphaEq.subst_congr ?_
            intro u hu
            simp only [Subst.comp_apply, Subst.ofSwap_apply]
            by_cases huy : u = y₁
            · subst huy; simp
            · have huz : u ≠ z := fun heq ↦
                hz₁ (Finset.mem_erase.mpr ⟨by rwa [← heq], by simpa [heq] using hu⟩)
              rw [Equiv.swap_apply_of_ne_of_ne huy huz]
              simp [huy, huz]
          have hRc : AlphaEq (P₂.subst ((σ.update z w).comp (Subst.ofSwap y₂ z)))
              (P₂.subst (σ.update y₂ w)) := by
            refine AlphaEq.subst_congr ?_
            intro u hu
            simp only [Subst.comp_apply, Subst.ofSwap_apply]
            by_cases huy : u = y₂
            · subst huy; simp
            · have huz : u ≠ z := fun heq ↦
                hz₂ (Finset.mem_erase.mpr ⟨by rwa [← heq], by simpa [heq] using hu⟩)
              rw [Equiv.swap_apply_of_ne_of_ne huy huz]
              simp [huy, huz]
          exact ((hLc.symm.trans hL).trans hsub').trans (hR.trans hRc)
      | out h => exact .out (ih (by simp only [size] at hle; omega) h σ)
      | par hP hQ =>
          exact .par (ih (by simp only [size] at hle; omega) hP σ)
            (ih (by simp only [size] at hle; omega) hQ σ)
      | @res y₁ y₂ P₁ P₂ z hz₁ hz₂ hsub =>
          simp only [size] at hle
          simp only [subst]
          have hfn : P₁.freeNames.erase y₁ = P₂.freeNames.erase y₂ :=
            AlphaEq.freeNames_eq (.res hz₁ hz₂ hsub)
          set w := freshName ((P₂.freeNames.erase y₂).image σ)
          have hw_eq : freshName ((P₁.freeNames.erase y₁).image σ) = w := by rw [hfn]
          rw [hw_eq]
          refine .res (z := w) (by simp) (by simp) ?_
          simp only [swap_self]
          have hsub' := ih (by simp; omega) hsub (σ.update z w)
          have hL := (AlphaEq.subst_swap (P := P₁) (σ := σ.update z w) (a := y₁) (b := z)).symm
          have hR := AlphaEq.subst_swap (P := P₂) (σ := σ.update z w) (a := y₂) (b := z)
          have hLc : AlphaEq (P₁.subst ((σ.update z w).comp (Subst.ofSwap y₁ z)))
              (P₁.subst (σ.update y₁ w)) := by
            refine AlphaEq.subst_congr ?_
            intro u hu
            simp only [Subst.comp_apply, Subst.ofSwap_apply]
            by_cases huy : u = y₁
            · subst huy; simp
            · have huz : u ≠ z := fun heq ↦
                hz₁ (Finset.mem_erase.mpr ⟨by rwa [← heq], by simpa [heq] using hu⟩)
              rw [Equiv.swap_apply_of_ne_of_ne huy huz]
              simp [huy, huz]
          have hRc : AlphaEq (P₂.subst ((σ.update z w).comp (Subst.ofSwap y₂ z)))
              (P₂.subst (σ.update y₂ w)) := by
            refine AlphaEq.subst_congr ?_
            intro u hu
            simp only [Subst.comp_apply, Subst.ofSwap_apply]
            by_cases huy : u = y₂
            · subst huy; simp
            · have huz : u ≠ z := fun heq ↦
                hz₂ (Finset.mem_erase.mpr ⟨by rwa [← heq], by simpa [heq] using hu⟩)
              rw [Equiv.swap_apply_of_ne_of_ne huy huz]
              simp [huy, huz]
          exact ((hLc.symm.trans hL).trans hsub').trans (hR.trans hRc)
      | rep h => exact .rep (ih (by simp only [size] at hle; omega) h σ)

lemma AlphaEq.subst {P Q : RawProc} (h : AlphaEq P Q) (σ : Subst) :
    AlphaEq (P.subst σ) (Q.subst σ) :=
  subst_alphaEq_aux P.size le_rfl h σ

lemma AlphaEq.subst_id (P : RawProc) : AlphaEq (P.subst Subst.id) P := by
  induction P with
  | zero => exact .zero
  | inp x y P ih =>
      rw [RawProc.subst]
      simp only [Subst.id_apply]
      set w := freshName ((P.freeNames.erase y).image Subst.id)
      have hw : w ∉ P.freeNames.erase y := by
        simpa [Finset.image_id] using freshName_notMem ((P.freeNames.erase y).image Subst.id)
      refine .inp (z := w) (by simp) hw ?_
      rw [swap_self]
      have h1 : AlphaEq (P.subst (Subst.id.update y w))
          (P.subst ((Subst.ofSwap y w).comp Subst.id)) := by
        refine AlphaEq.subst_congr ?_
        intro u hu
        simp only [Subst.comp_apply, Subst.ofSwap_apply, Subst.id_apply]
        by_cases huy : u = y
        · subst huy; simp
        · have huw : u ≠ w := fun heq ↦
            hw (Finset.mem_erase.mpr ⟨by rwa [← heq], by simpa [heq] using hu⟩)
          rw [Equiv.swap_apply_of_ne_of_ne huy huw, Subst.update_of_ne _ huy]
          rfl
      have hsub : (Subst.ofSwap y w).comp Subst.id = Subst.id.comp (Subst.ofSwap y w) := by
        ext u; rfl
      have h2 : AlphaEq (P.subst ((Subst.ofSwap y w).comp Subst.id))
          ((P.swap y w).subst Subst.id) := by
        rw [hsub]
        exact AlphaEq.subst_swap.symm
      have h4 : AlphaEq ((P.swap y w).subst Subst.id) ((P.subst Subst.id).swap y w) := by
        refine AlphaEq.subst_swap.trans ?_
        rw [← hsub]
        exact AlphaEq.swap_subst.symm
      exact (h1.trans (h2.trans h4)).trans (ih.swap y w)
  | out x y P ih => exact .out ih
  | par P Q ihP ihQ => exact .par ihP ihQ
  | res y P ih =>
      rw [RawProc.subst]
      set w := freshName ((P.freeNames.erase y).image Subst.id)
      have hw : w ∉ P.freeNames.erase y := by
        simpa [Finset.image_id] using freshName_notMem ((P.freeNames.erase y).image Subst.id)
      refine .res (z := w) (by simp) hw ?_
      rw [swap_self]
      have h1 : AlphaEq (P.subst (Subst.id.update y w))
          (P.subst ((Subst.ofSwap y w).comp Subst.id)) := by
        refine AlphaEq.subst_congr ?_
        intro u hu
        simp only [Subst.comp_apply, Subst.ofSwap_apply, Subst.id_apply]
        by_cases huy : u = y
        · subst huy; simp
        · have huw : u ≠ w := fun heq ↦
            hw (Finset.mem_erase.mpr ⟨by rwa [← heq], by simpa [heq] using hu⟩)
          rw [Equiv.swap_apply_of_ne_of_ne huy huw, Subst.update_of_ne _ huy]
          rfl
      have hsub : (Subst.ofSwap y w).comp Subst.id = Subst.id.comp (Subst.ofSwap y w) := by
        ext u; rfl
      have h2 : AlphaEq (P.subst ((Subst.ofSwap y w).comp Subst.id))
          ((P.swap y w).subst Subst.id) := by
        rw [hsub]
        exact AlphaEq.subst_swap.symm
      have h4 : AlphaEq ((P.swap y w).subst Subst.id) ((P.subst Subst.id).swap y w) := by
        refine AlphaEq.subst_swap.trans ?_
        rw [← hsub]
        exact AlphaEq.swap_subst.symm
      exact (h1.trans (h2.trans h4)).trans (ih.swap y w)
  | rep P ih => exact .rep ih

lemma AlphaEq.subst_comp (P : RawProc) (σ τ : Subst) :
    AlphaEq ((P.subst σ).subst τ) (P.subst (τ.comp σ)) := by
  induction P generalizing σ τ with
  | zero => exact .zero
  | inp x y P ih =>
      rw [RawProc.subst, RawProc.subst, RawProc.subst]
      set w₁ := freshName ((P.freeNames.erase y).image σ)
      set w₂ := freshName (((P.subst (σ.update y w₁)).freeNames.erase w₁).image τ)
      set w₃ := freshName ((P.freeNames.erase y).image (τ.comp σ))
      have hw₁ : w₁ ∉ (P.freeNames.erase y).image σ := freshName_notMem _
      have hw₂ : w₂ ∉ ((P.subst (σ.update y w₁)).freeNames.erase w₁).image τ := freshName_notMem _
      have hw₃ : w₃ ∉ (P.freeNames.erase y).image (τ.comp σ) := freshName_notMem _
      obtain ⟨u, hu⟩ := exists_freshName
        ((P.subst ((τ.update w₁ w₂).comp (σ.update y w₁))).freeNames ∪
          (P.subst ((τ.comp σ).update y w₃)).freeNames ∪
          (P.freeNames.erase y).image (τ.comp σ) ∪ {w₂, w₃})
      have huP : u ∉ (P.freeNames.erase y).image (τ.comp σ) := fun h ↦ hu (by simp [h])
      refine .inp (z := u) ?_ ?_ ?_
      · intro h
        apply hu
        have hfn : ((P.subst (σ.update y w₁)).subst (τ.update w₁ w₂)).freeNames =
            (P.subst ((τ.update w₁ w₂).comp (σ.update y w₁))).freeNames := by
          simp only [freeNames_subst]
          ext a; simp [Subst.comp_apply]
        have hmem := Finset.mem_of_mem_erase h
        rw [hfn] at hmem
        simp [hmem]
      · intro h
        apply hu
        simp [Finset.mem_of_mem_erase h]
      · have h1 : AlphaEq ((P.subst (σ.update y w₁)).subst (τ.update w₁ w₂))
            (P.subst ((τ.update w₁ w₂).comp (σ.update y w₁))) := ih _ _
        have hL := (h1.swap w₂ u).trans AlphaEq.swap_subst
        have hR' := AlphaEq.swap_subst (P := P) (σ := (τ.comp σ).update y w₃) (a := w₃) (b := u)
        refine hL.trans ((AlphaEq.subst_congr ?_).trans hR'.symm)
        intro v hv
        simp only [Subst.comp_apply, Subst.ofSwap_apply]
        by_cases hvy : v = y
        · subst hvy; simp
        · have hv_mem : v ∈ P.freeNames.erase y := Finset.mem_erase.mpr ⟨hvy, hv⟩
          have hv1 : σ v ≠ w₁ := fun heq ↦ hw₁ (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
          have hτv_w₂ : τ (σ v) ≠ w₂ := by
            intro heq
            apply hw₂
            refine Finset.mem_image.mpr ⟨σ v, Finset.mem_erase.mpr ⟨hv1, ?_⟩, heq⟩
            rw [freeNames_subst]
            exact Finset.mem_image.mpr ⟨v, hv, by simp [hvy]⟩
          have hτv_w₃ : τ (σ v) ≠ w₃ := fun heq ↦ hw₃ (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
          have hτv_u : τ (σ v) ≠ u := fun heq ↦ huP (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
          simp only [Subst.update_of_ne _ hvy, Subst.update_of_ne _ hv1]
          rw [Equiv.swap_apply_of_ne_of_ne hτv_w₂ hτv_u]
          exact (Equiv.swap_apply_of_ne_of_ne hτv_w₃ hτv_u).symm
  | out x y P ih => exact .out (ih σ τ)
  | par P Q ihP ihQ => exact .par (ihP σ τ) (ihQ σ τ)
  | res y P ih =>
      rw [RawProc.subst, RawProc.subst, RawProc.subst]
      set w₁ := freshName ((P.freeNames.erase y).image σ)
      set w₂ := freshName (((P.subst (σ.update y w₁)).freeNames.erase w₁).image τ)
      set w₃ := freshName ((P.freeNames.erase y).image (τ.comp σ))
      have hw₁ : w₁ ∉ (P.freeNames.erase y).image σ := freshName_notMem _
      have hw₂ : w₂ ∉ ((P.subst (σ.update y w₁)).freeNames.erase w₁).image τ := freshName_notMem _
      have hw₃ : w₃ ∉ (P.freeNames.erase y).image (τ.comp σ) := freshName_notMem _
      obtain ⟨u, hu⟩ := exists_freshName
        ((P.subst ((τ.update w₁ w₂).comp (σ.update y w₁))).freeNames ∪
          (P.subst ((τ.comp σ).update y w₃)).freeNames ∪
          (P.freeNames.erase y).image (τ.comp σ) ∪ {w₂, w₃})
      have huP : u ∉ (P.freeNames.erase y).image (τ.comp σ) := fun h ↦ hu (by simp [h])
      refine .res (z := u) ?_ ?_ ?_
      · intro h
        apply hu
        have hfn : ((P.subst (σ.update y w₁)).subst (τ.update w₁ w₂)).freeNames =
            (P.subst ((τ.update w₁ w₂).comp (σ.update y w₁))).freeNames := by
          simp only [freeNames_subst]
          ext a; simp [Subst.comp_apply]
        have hmem := Finset.mem_of_mem_erase h
        rw [hfn] at hmem
        simp [hmem]
      · intro h
        apply hu
        simp [Finset.mem_of_mem_erase h]
      · have h1 : AlphaEq ((P.subst (σ.update y w₁)).subst (τ.update w₁ w₂))
            (P.subst ((τ.update w₁ w₂).comp (σ.update y w₁))) := ih _ _
        have hL := (h1.swap w₂ u).trans AlphaEq.swap_subst
        have hR' := AlphaEq.swap_subst (P := P) (σ := (τ.comp σ).update y w₃) (a := w₃) (b := u)
        refine hL.trans ((AlphaEq.subst_congr ?_).trans hR'.symm)
        intro v hv
        simp only [Subst.comp_apply, Subst.ofSwap_apply]
        by_cases hvy : v = y
        · subst hvy; simp
        · have hv_mem : v ∈ P.freeNames.erase y := Finset.mem_erase.mpr ⟨hvy, hv⟩
          have hv1 : σ v ≠ w₁ := fun heq ↦ hw₁ (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
          have hτv_w₂ : τ (σ v) ≠ w₂ := by
            intro heq
            apply hw₂
            refine Finset.mem_image.mpr ⟨σ v, Finset.mem_erase.mpr ⟨hv1, ?_⟩, heq⟩
            rw [freeNames_subst]
            exact Finset.mem_image.mpr ⟨v, hv, by simp [hvy]⟩
          have hτv_w₃ : τ (σ v) ≠ w₃ := fun heq ↦ hw₃ (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
          have hτv_u : τ (σ v) ≠ u := fun heq ↦ huP (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
          simp only [Subst.update_of_ne _ hvy, Subst.update_of_ne _ hv1]
          rw [Equiv.swap_apply_of_ne_of_ne hτv_w₂ hτv_u]
          exact (Equiv.swap_apply_of_ne_of_ne hτv_w₃ hτv_u).symm
  | rep P ih => exact .rep (ih σ τ)

lemma AlphaEq.subst_inp_fresh {x y w : Name} {P : RawProc} {σ : Subst}
    (hw : w ∉ (P.freeNames.erase y).image σ) :
    AlphaEq ((RawProc.inp x y P).subst σ) (.inp (σ x) w (P.subst (σ.update y w))) := by
  rw [RawProc.subst]
  set w₁ := freshName ((P.freeNames.erase y).image σ)
  have hw₁ : w₁ ∉ (P.freeNames.erase y).image σ := freshName_notMem _
  obtain ⟨u, hu⟩ := exists_freshName
    ((P.subst (σ.update y w₁)).freeNames ∪ (P.subst (σ.update y w)).freeNames ∪
      (P.freeNames.erase y).image σ ∪ {w₁, w})
  have huP : u ∉ (P.freeNames.erase y).image σ := fun h ↦ hu (by simp [h])
  refine .inp (z := u) (fun h ↦ hu (by simp [Finset.mem_of_mem_erase h]))
    (fun h ↦ hu (by simp [Finset.mem_of_mem_erase h])) ?_
  refine AlphaEq.swap_subst.trans ((AlphaEq.subst_congr ?_).trans AlphaEq.swap_subst.symm)
  intro v hv
  simp only [Subst.comp_apply, Subst.ofSwap_apply]
  by_cases hvy : v = y
  · subst hvy; simp
  · have hv_mem : v ∈ P.freeNames.erase y := Finset.mem_erase.mpr ⟨hvy, hv⟩
    have hv1 : σ v ≠ w₁ := fun heq ↦ hw₁ (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
    have hvw : σ v ≠ w := fun heq ↦ hw (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
    have hvu : σ v ≠ u := fun heq ↦ huP (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
    simp only [Subst.update_of_ne _ hvy]
    rw [Equiv.swap_apply_of_ne_of_ne hv1 hvu]
    exact (Equiv.swap_apply_of_ne_of_ne hvw hvu).symm

lemma AlphaEq.subst_res_fresh {y w : Name} {P : RawProc} {σ : Subst}
    (hw : w ∉ (P.freeNames.erase y).image σ) :
    AlphaEq ((RawProc.res y P).subst σ) (.res w (P.subst (σ.update y w))) := by
  rw [RawProc.subst]
  set w₁ := freshName ((P.freeNames.erase y).image σ)
  have hw₁ : w₁ ∉ (P.freeNames.erase y).image σ := freshName_notMem _
  obtain ⟨u, hu⟩ := exists_freshName
    ((P.subst (σ.update y w₁)).freeNames ∪ (P.subst (σ.update y w)).freeNames ∪
      (P.freeNames.erase y).image σ ∪ {w₁, w})
  have huP : u ∉ (P.freeNames.erase y).image σ := fun h ↦ hu (by simp [h])
  refine .res (z := u) (fun h ↦ hu (by simp [Finset.mem_of_mem_erase h]))
    (fun h ↦ hu (by simp [Finset.mem_of_mem_erase h])) ?_
  refine AlphaEq.swap_subst.trans ((AlphaEq.subst_congr ?_).trans AlphaEq.swap_subst.symm)
  intro v hv
  simp only [Subst.comp_apply, Subst.ofSwap_apply]
  by_cases hvy : v = y
  · subst hvy; simp
  · have hv_mem : v ∈ P.freeNames.erase y := Finset.mem_erase.mpr ⟨hvy, hv⟩
    have hv1 : σ v ≠ w₁ := fun heq ↦ hw₁ (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
    have hvw : σ v ≠ w := fun heq ↦ hw (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
    have hvu : σ v ≠ u := fun heq ↦ huP (Finset.mem_image.mpr ⟨v, hv_mem, heq⟩)
    simp only [Subst.update_of_ne _ hvy]
    rw [Equiv.swap_apply_of_ne_of_ne hv1 hvu]
    exact (Equiv.swap_apply_of_ne_of_ne hvw hvu).symm

end RawProc

end Papers.arxiv_2607_12652.PiCalculus
