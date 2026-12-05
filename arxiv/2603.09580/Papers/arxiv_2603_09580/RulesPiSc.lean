module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.RulesBasic

/-!
# π-Commutation `(π)` and Strong Complementarity `(sc)` Rules

This module defines the concrete subdiagrams and proves exact linear-map semantics for the
π-commutation rule `(π)` (`piCommLhs` vs `piCommRhs`) and strong complementarity / bialgebra rule
`(sc)` (`bialgebraSmall` vs `bialgebraBig`) of Figure 2 in Kissinger & van de Wetering,
`arXiv:2603.09580`.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.1 (Figure 2) and Appendix D.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u

namespace ZXDiagram

/-! ### 1. Rule `(π)`: π-commutation -/

/-- LHS of `(π)`: a `col`-spider of phase `α` with a `col.flip`-spider of phase `π` on leg `b₀`. -/
@[expose]
noncomputable def piCommLhs (col : SpiderColor) (p q : ℕ) (b₀ : Fin p ⊕ Fin q) (α : ℝ) :
    ZXDiagram.{0} p q where
  Node := Bool
  Wire := Option (Fin p ⊕ Fin q)
  adj b w := match b, w with
    | false, none => True
    | false, some b' => b' ≠ b₀
    | true, none => True
    | true, some b' => b' = b₀
  decAdj b w := by cases b <;> cases w <;> infer_instance
  nodeType b := Bool.rec col.toNodeType col.flip.toNodeType b
  phase b := Bool.rec α Real.pi b
  inputs := ⟨fun i ↦ some (.inl i), fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)⟩
  outputs := ⟨fun j ↦ some (.inr j), fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)⟩
  scalar := 1
  phase_H b h := by cases b <;> cases col <;> cases h
  card_adj_H b h := by cases b <;> cases col <;> cases h
  wire_endpoints w := by
    classical
    cases w with
    | none =>
      have hnotI : (none : Option (Fin p ⊕ Fin q)) ∉ Set.range
          (⟨fun i : Fin p ↦ some (.inl i), fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)⟩ :
            Fin p ↪ Option (Fin p ⊕ Fin q)) := by rintro ⟨_, h⟩; cases h
      have hnotO : (none : Option (Fin p ⊕ Fin q)) ∉ Set.range
          (⟨fun j : Fin q ↦ some (.inr j), fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)⟩ :
            Fin q ↪ Option (Fin p ⊕ Fin q)) := by rintro ⟨_, h⟩; cases h
      simp only [hnotI, hnotO, ↓reduceIte]
      rw [Finset.card_eq_two.mpr ⟨false, true, by decide, by ext b; cases b <;> simp⟩]
    | some b =>
      cases b with
      | inl i =>
        have hI : (some (.inl i) : Option (Fin p ⊕ Fin q)) ∈ Set.range
            (⟨fun i : Fin p ↦ some (.inl i), fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)⟩ :
              Fin p ↪ Option (Fin p ⊕ Fin q)) := ⟨i, rfl⟩
        have hnotO : (some (.inl i) : Option (Fin p ⊕ Fin q)) ∉ Set.range
            (⟨fun j : Fin q ↦ some (.inr j), fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)⟩ :
              Fin q ↪ Option (Fin p ⊕ Fin q)) := by
          rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Option.some.inj h).symm
        simp only [hI, hnotO, ↓reduceIte]
        by_cases hb : Sum.inl i = b₀
        · rw [Finset.card_eq_one.mpr ⟨true, by ext t; cases t <;> simp [hb]⟩]
        · rw [Finset.card_eq_one.mpr ⟨false, by ext t; cases t <;> simp [hb]⟩]
      | inr j =>
        have hnotI : (some (.inr j) : Option (Fin p ⊕ Fin q)) ∉ Set.range
            (⟨fun i : Fin p ↦ some (.inl i), fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)⟩ :
              Fin p ↪ Option (Fin p ⊕ Fin q)) := by
          rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Option.some.inj h)
        have hO : (some (.inr j) : Option (Fin p ⊕ Fin q)) ∈ Set.range
            (⟨fun j : Fin q ↦ some (.inr j), fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)⟩ :
              Fin q ↪ Option (Fin p ⊕ Fin q)) := ⟨j, rfl⟩
        simp only [hnotI, hO, ↓reduceIte]
        by_cases hb : Sum.inr j = b₀
        · rw [Finset.card_eq_one.mpr ⟨true, by ext t; cases t <;> simp [hb]⟩]
        · rw [Finset.card_eq_one.mpr ⟨false, by ext t; cases t <;> simp [hb]⟩]

/-- RHS of `(π)`: a `col`-spider of phase `-α`, `col.flip`-spiders of phase `π` on all legs
`b ≠ b₀`, and global scalar `e^{iα}`. -/
@[expose]
noncomputable def piCommRhs (col : SpiderColor) (p q : ℕ) (b₀ : Fin p ⊕ Fin q) (α : ℝ) :
    ZXDiagram.{0} p q where
  Node := Unit ⊕ {b : Fin p ⊕ Fin q // b ≠ b₀}
  Wire := (Fin p ⊕ Fin q) ⊕ {b : Fin p ⊕ Fin q // b ≠ b₀}
  adj ν w := match ν, w with
    | .inl (), .inl b => b = b₀
    | .inl (), .inr _ => True
    | .inr b, .inl b' => b' = b.1
    | .inr b, .inr b' => b' = b
  decAdj ν w := by cases ν <;> cases w <;> infer_instance
  nodeType ν := match ν with
    | .inl () => col.toNodeType
    | .inr _ => col.flip.toNodeType
  phase ν := match ν with
    | .inl () => -α
    | .inr _ => Real.pi
  inputs := ⟨fun i ↦ .inl (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩
  outputs := ⟨fun j ↦ .inl (.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩
  scalar := Complex.exp (Complex.I * (α : ℂ))
  phase_H ν h := by cases ν <;> cases col <;> cases h
  card_adj_H ν h := by cases ν <;> cases col <;> cases h
  wire_endpoints w := by
    classical
    cases w with
    | inl b =>
      cases b with
      | inl i =>
        have hI : (Sum.inl (.inl i) : (Fin p ⊕ Fin q) ⊕ {b : Fin p ⊕ Fin q // b ≠ b₀}) ∈ Set.range
            (⟨fun i : Fin p ↦ .inl (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩ :
              Fin p ↪ _) := ⟨i, rfl⟩
        have hnotO : (Sum.inl (.inl i) : (Fin p ⊕ Fin q) ⊕ {b : Fin p ⊕ Fin q // b ≠ b₀}) ∉
            Set.range (⟨fun j : Fin q ↦ .inl (.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩ :
              Fin q ↪ _) := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Sum.inl.inj h).symm
        simp only [hI, hnotO, ↓reduceIte]
        by_cases h : Sum.inl i = b₀
        · rw [Finset.card_eq_one.mpr ⟨Sum.inl (), by
            ext ν; cases ν with | inl _ => simp [h] | inr b' => simp [h, b'.2.symm]⟩]
        · rw [Finset.card_eq_one.mpr ⟨Sum.inr ⟨Sum.inl i, h⟩, by
            ext ν; cases ν with
            | inl _ => simp [h]
            | inr b' =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Sum.inr.injEq, Subtype.ext_iff]
              exact eq_comm⟩]
      | inr j =>
        have hnotI : (Sum.inl (.inr j) : (Fin p ⊕ Fin q) ⊕ {b : Fin p ⊕ Fin q // b ≠ b₀}) ∉
            Set.range (⟨fun i : Fin p ↦ .inl (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩ :
              Fin p ↪ _) := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Sum.inl.inj h)
        have hO : (Sum.inl (.inr j) : (Fin p ⊕ Fin q) ⊕ {b : Fin p ⊕ Fin q // b ≠ b₀}) ∈ Set.range
            (⟨fun j : Fin q ↦ .inl (.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩ :
              Fin q ↪ _) := ⟨j, rfl⟩
        simp only [hnotI, hO, ↓reduceIte]
        by_cases h : Sum.inr j = b₀
        · rw [Finset.card_eq_one.mpr ⟨Sum.inl (), by
            ext ν; cases ν with | inl _ => simp [h] | inr b' => simp [h, b'.2.symm]⟩]
        · rw [Finset.card_eq_one.mpr ⟨Sum.inr ⟨Sum.inr j, h⟩, by
            ext ν; cases ν with
            | inl _ => simp [h]
            | inr b' =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Sum.inr.injEq, Subtype.ext_iff]
              exact eq_comm⟩]
    | inr b =>
      have hnotI : (Sum.inr b : (Fin p ⊕ Fin q) ⊕ {b : Fin p ⊕ Fin q // b ≠ b₀}) ∉ Set.range
          (⟨fun i : Fin p ↦ .inl (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩ :
            Fin p ↪ _) := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
      have hnotO : (Sum.inr b : (Fin p ⊕ Fin q) ⊕ {b : Fin p ⊕ Fin q // b ≠ b₀}) ∉ Set.range
          (⟨fun j : Fin q ↦ .inl (.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩ :
            Fin q ↪ _) := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
      simp only [hnotI, hnotO, ↓reduceIte]
      rw [Finset.card_eq_two.mpr ⟨Sum.inl (), Sum.inr b, by simp, by
        ext ν; cases ν <;> simp [eq_comm]⟩]

private theorem localAmp_twoLeg_pi_X {n m : ℕ} {D : ZXDiagram.{u} n m} {ν : D.Node}
    (ht : D.nodeType ν = .X) (hph : D.phase ν = Real.pi)
    {w₁ w₂ : D.Wire} (hne : w₁ ≠ w₂) (hpair : D.adjWires ν = {w₁, w₂})
    (c : D.Wire → ZMod 2) :
    D.localAmp ν c = if c w₁ ≠ c w₂ then (1 : ℂ) else 0 := by
  rw [D.localAmp_X ht, hpair, Finset.card_pair hne, Finset.sum_pair hne, hph,
    inv_sqrt_two_sq, mul_comm Complex.I, Complex.exp_pi_mul_I]
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : ((1 : ZMod 2) + 1).val = 0 := rfl
  generalize c w₁ = a; generalize c w₂ = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp only [zero_add, add_zero, ZMod.val_zero, hval1, h11, pow_zero, pow_one, ↓reduceIte,
      ne_eq, not_true_eq_false, (by decide : (0 : ZMod 2) ≠ 1),
      (by decide : (1 : ZMod 2) ≠ 0), not_false_eq_true] <;> norm_num

private theorem localAmp_twoLeg_pi_Z {n m : ℕ} {D : ZXDiagram.{u} n m} {ν : D.Node}
    (ht : D.nodeType ν = .Z) (hph : D.phase ν = Real.pi)
    {w₁ w₂ : D.Wire} (hpair : D.adjWires ν = {w₁, w₂})
    (c : D.Wire → ZMod 2) :
    D.localAmp ν c = if c w₁ = c w₂ then (-1 : ℂ) ^ (c w₁).val else 0 := by
  rw [D.localAmp_Z ht, hpair, hph, mul_comm Complex.I, Complex.exp_pi_mul_I]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  generalize c w₁ = a; generalize c w₂ = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp only [ZMod.val_zero, hval1, pow_zero, pow_one, ↓reduceIte,
      (by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0)] <;> norm_num

/-- Exact semantics of π-commutation `(π)` for any colour `col`, leg counts `p, q`, leg `b₀`,
and phase `α`. -/
theorem eval_piCommLhs_eq_rhs (col : SpiderColor) (p q : ℕ) (b₀ : Fin p ⊕ Fin q) (α : ℝ) :
    (piCommLhs col p q b₀ α).eval = (piCommRhs col p q b₀ α).eval := by
  ext y x
  let bVal : (Fin p ⊕ Fin q) → ZMod 2 := Sum.elim x y
  let mkL (a : ZMod 2) : (piCommLhs col p q b₀ α).Wire → ZMod 2 := fun w ↦ Option.rec a bVal w
  let mkR (g : {b : Fin p ⊕ Fin q // b ≠ b₀} → ZMod 2) :
      (piCommRhs col p q b₀ α).Wire → ZMod 2 := Sum.elim bVal g
  let νLF : (piCommLhs col p q b₀ α).Node := false
  let νLT : (piCommLhs col p q b₀ α).Node := true
  let νRC : (piCommRhs col p q b₀ α).Node := .inl ()
  have hL : (piCommLhs col p q b₀ α).eval y x =
      ∑ a : ZMod 2, (piCommLhs col p q b₀ α).localAmp νLF (mkL a) *
        (piCommLhs col p q b₀ α).localAmp νLT (mkL a) := by
    rw [eval_apply]
    have hsc : (piCommLhs col p q b₀ α).scalar = 1 := rfl
    rw [hsc, one_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun c _ ↦ c none) (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
        obtain ⟨hI₁, hO₁⟩ := (Finset.mem_filter.mp hc₁).2
        obtain ⟨hI₂, hO₂⟩ := (Finset.mem_filter.mp hc₂).2
        funext w; cases w with
        | none => exact hEq
        | some b => cases b with
          | inl i => exact (hI₁ i).trans (hI₂ i).symm
          | inr j => exact (hO₁ j).trans (hO₂ j).symm)
      (fun a _ ↦ ⟨mkL a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩, rfl⟩)
      (fun c hc ↦ by
        obtain ⟨hI, hO⟩ := (Finset.mem_filter.mp hc).2
        have hEq : c = mkL (c none) := by
          funext w; cases w with
          | none => rfl
          | some b => cases b with | inl i => exact hI i | inr j => exact hO j
        rw [hEq]
        exact (Fintype.prod_bool fun b : Bool ↦
          (piCommLhs col p q b₀ α).localAmp b (mkL (c none))).trans (mul_comm _ _))
  have hR : (piCommRhs col p q b₀ α).eval y x = Complex.exp (Complex.I * (α : ℂ)) *
      ∑ g : {b : Fin p ⊕ Fin q // b ≠ b₀} → ZMod 2,
        (piCommRhs col p q b₀ α).localAmp νRC (mkR g) *
          ∏ b : {b : Fin p ⊕ Fin q // b ≠ b₀},
            (piCommRhs col p q b₀ α).localAmp (.inr b) (mkR g) := by
    rw [eval_apply]
    have hsc : (piCommRhs col p q b₀ α).scalar = Complex.exp (Complex.I * (α : ℂ)) := rfl
    rw [hsc, ← Finset.sum_filter]
    congr 1
    refine Finset.sum_bij (fun c _ ↦ fun b ↦ c (.inr b)) (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
        obtain ⟨hI₁, hO₁⟩ := (Finset.mem_filter.mp hc₁).2
        obtain ⟨hI₂, hO₂⟩ := (Finset.mem_filter.mp hc₂).2
        funext w; cases w with
        | inl b => cases b with
          | inl i => exact (hI₁ i).trans (hI₂ i).symm
          | inr j => exact (hO₁ j).trans (hO₂ j).symm
        | inr b => exact congrFun hEq b)
      (fun g _ ↦ ⟨mkR g,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩, rfl⟩)
      (fun c hc ↦ by
        obtain ⟨hI, hO⟩ := (Finset.mem_filter.mp hc).2
        have hEq : c = mkR (fun b ↦ c (.inr b)) := by
          funext w; cases w with
          | inl b => cases b with | inl i => exact hI i | inr j => exact hO j
          | inr _ => rfl
        rw [hEq]
        exact (Fintype.prod_sum_type fun ν : Unit ⊕ {b : Fin p ⊕ Fin q // b ≠ b₀} ↦
          (piCommRhs col p q b₀ α).localAmp ν (mkR fun b ↦ c (.inr b))).trans
          (by rw [Fintype.prod_unique]; rfl))
  have hLpair : (piCommLhs col p q b₀ α).adjWires νLT = {none, some b₀} := by
    let w₀ : (piCommLhs col p q b₀ α).Wire := none
    let w₁ : (piCommLhs col p q b₀ α).Wire := some b₀
    change (piCommLhs col p q b₀ α).adjWires νLT = {w₀, w₁}
    ext w
    rw [mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | none => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ trivial⟩
    | some b =>
      change (b = b₀) ↔ some b = none ∨ some b = some b₀
      exact ⟨fun h ↦ Or.inr (congrArg some h), fun h ↦ h.elim (fun h ↦ by cases h) Option.some.inj⟩
  have hRpair : ∀ b : {b : Fin p ⊕ Fin q // b ≠ b₀},
      (piCommRhs col p q b₀ α).adjWires (.inr b) = {.inl b.1, .inr b} := by
    intro b
    let νb : (piCommRhs col p q b₀ α).Node := .inr b
    let w₀ : (piCommRhs col p q b₀ α).Wire := .inl b.1
    let w₁ : (piCommRhs col p q b₀ α).Wire := .inr b
    change (piCommRhs col p q b₀ α).adjWires νb = {w₀, w₁}
    ext w
    rw [mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | inl b' =>
      change (b' = b.1) ↔ Sum.inl b' = Sum.inl b.1 ∨ Sum.inl b' = Sum.inr b
      exact ⟨fun h ↦ Or.inl (congrArg Sum.inl h),
        fun h ↦ h.elim Sum.inl.inj (fun h ↦ (Sum.inl_ne_inr h).elim)⟩
    | inr b' =>
      change (b' = b) ↔ Sum.inr b' = Sum.inl b.1 ∨ Sum.inr b' = Sum.inr b
      exact ⟨fun h ↦ Or.inr (congrArg Sum.inr h),
        fun h ↦ h.elim (fun h ↦ (Sum.inr_ne_inl h).elim) Sum.inr.inj⟩
  rw [hL, hR]
  cases col with
  | Z =>
    have hLpi : ∀ a : ZMod 2,
        (piCommLhs .Z p q b₀ α).localAmp νLT (mkL a) = if a ≠ bVal b₀ then (1 : ℂ) else 0 :=
      fun a ↦ localAmp_twoLeg_pi_X rfl rfl (by intro h; cases h) hLpair (mkL a)
    have hRpi : ∀ g (b : {b : Fin p ⊕ Fin q // b ≠ b₀}),
        (piCommRhs .Z p q b₀ α).localAmp (.inr b) (mkR g) =
          if bVal b.1 ≠ g b then (1 : ℂ) else 0 :=
      fun g b ↦ localAmp_twoLeg_pi_X rfl rfl (fun h ↦ Sum.inl_ne_inr h) (hRpair b) (mkR g)
    simp_rw [hLpi, hRpi]
    have hLsingle : (∑ a : ZMod 2, (piCommLhs .Z p q b₀ α).localAmp νLF (mkL a) *
        (if a ≠ bVal b₀ then (1 : ℂ) else 0)) =
        (piCommLhs .Z p q b₀ α).localAmp νLF (mkL (bVal b₀ + 1)) := by
      rw [Fintype.sum_eq_single (bVal b₀ + 1)]
      · have hne : bVal b₀ + 1 ≠ bVal b₀ := by
          generalize bVal b₀ = v; rcases zmod2_eq_zero_or_one v with rfl | rfl <;> decide
        simp [hne]
      · intro a ha
        have heq : a = bVal b₀ := by
          generalize bVal b₀ = v at ha ⊢
          rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one a with rfl | rfl
          · rfl
          · exact (ha (by decide)).elim
          · exact (ha (by decide)).elim
          · rfl
        simp [heq]
    let g₀ : {b : Fin p ⊕ Fin q // b ≠ b₀} → ZMod 2 := fun b ↦ bVal b.1 + 1
    have hRsingle : (∑ g : {b : Fin p ⊕ Fin q // b ≠ b₀} → ZMod 2,
        (piCommRhs .Z p q b₀ α).localAmp νRC (mkR g) *
          ∏ b : {b : Fin p ⊕ Fin q // b ≠ b₀}, if bVal b.1 ≠ g b then (1 : ℂ) else 0) =
        (piCommRhs .Z p q b₀ α).localAmp νRC (mkR g₀) := by
      rw [Fintype.sum_eq_single g₀]
      · have hp : ∀ b : {b : Fin p ⊕ Fin q // b ≠ b₀}, bVal b.1 ≠ g₀ b := fun b ↦ by
          dsimp only [g₀]; generalize bVal b.1 = v
          rcases zmod2_eq_zero_or_one v with rfl | rfl <;> decide
        simp [hp]
      · intro g hg
        have hex : ∃ b, bVal b.1 = g b := by
          by_contra h; push Not at h; apply hg; funext b
          have hb := h b; dsimp only [g₀]
          generalize bVal b.1 = v at hb ⊢; generalize g b = u at hb ⊢
          rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one u with rfl | rfl
          · exact (hb rfl).elim
          · decide
          · decide
          · exact (hb rfl).elim
        obtain ⟨b, hb⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb]), mul_zero]
    rw [hLsingle, hRsingle, (piCommLhs .Z p q b₀ α).localAmp_Z (ν := νLF) rfl,
      (piCommRhs .Z p q b₀ α).localAmp_Z (ν := νRC) rfl]
    have hphL : (piCommLhs .Z p q b₀ α).phase νLF = α := rfl
    have hphR : (piCommRhs .Z p q b₀ α).phase νRC = -α := rfl
    rw [hphL, hphR]
    have hL0 : (∀ w ∈ (piCommLhs .Z p q b₀ α).adjWires νLF, mkL (bVal b₀ + 1) w = 0) ↔
        (bVal b₀ = 1 ∧ ∀ b ≠ b₀, bVal b = 0) := by
      have hz : bVal b₀ + 1 = 0 ↔ bVal b₀ = 1 := by
        generalize bVal b₀ = v; rcases zmod2_eq_zero_or_one v with rfl | rfl <;> decide
      constructor
      · intro h
        refine ⟨hz.mp (h none ((mem_adjWires_iff _ _ _).mpr trivial)), fun b hb ↦
          h (some b) ((mem_adjWires_iff _ _ _).mpr hb)⟩
      · rintro ⟨h0, hrest⟩ w hw
        have hw' := (mem_adjWires_iff _ _ _).mp hw
        cases w with | none => exact hz.mpr h0 | some b => exact hrest b hw'
    have hL1 : (∀ w ∈ (piCommLhs .Z p q b₀ α).adjWires νLF, mkL (bVal b₀ + 1) w = 1) ↔
        (bVal b₀ = 0 ∧ ∀ b ≠ b₀, bVal b = 1) := by
      have hz : bVal b₀ + 1 = 1 ↔ bVal b₀ = 0 := by
        generalize bVal b₀ = v; rcases zmod2_eq_zero_or_one v with rfl | rfl <;> decide
      constructor
      · intro h
        refine ⟨hz.mp (h none ((mem_adjWires_iff _ _ _).mpr trivial)), fun b hb ↦
          h (some b) ((mem_adjWires_iff _ _ _).mpr hb)⟩
      · rintro ⟨h0, hrest⟩ w hw
        have hw' := (mem_adjWires_iff _ _ _).mp hw
        cases w with | none => exact hz.mpr h0 | some b => exact hrest b hw'
    have hR0 : (∀ w ∈ (piCommRhs .Z p q b₀ α).adjWires νRC, mkR g₀ w = 0) ↔
        (bVal b₀ = 0 ∧ ∀ b ≠ b₀, bVal b = 1) := by
      have hz : ∀ v : ZMod 2, v + 1 = 0 ↔ v = 1 := fun v ↦ by
        rcases zmod2_eq_zero_or_one v with rfl | rfl <;> decide
      constructor
      · intro h
        refine ⟨h (.inl b₀) ((mem_adjWires_iff _ _ _).mpr rfl), fun b hb ↦
          (hz _).mp (h (.inr ⟨b, hb⟩) ((mem_adjWires_iff _ _ _).mpr trivial))⟩
      · rintro ⟨h0, hrest⟩ w hw
        have hw' := (mem_adjWires_iff _ _ _).mp hw
        cases w with
        | inl b => have hb : b = b₀ := hw'; subst hb; exact h0
        | inr b => exact (hz _).mpr (hrest b.1 b.2)
    have hR1 : (∀ w ∈ (piCommRhs .Z p q b₀ α).adjWires νRC, mkR g₀ w = 1) ↔
        (bVal b₀ = 1 ∧ ∀ b ≠ b₀, bVal b = 0) := by
      have hz : ∀ v : ZMod 2, v + 1 = 1 ↔ v = 0 := fun v ↦ by
        rcases zmod2_eq_zero_or_one v with rfl | rfl <;> decide
      constructor
      · intro h
        refine ⟨h (.inl b₀) ((mem_adjWires_iff _ _ _).mpr rfl), fun b hb ↦
          (hz _).mp (h (.inr ⟨b, hb⟩) ((mem_adjWires_iff _ _ _).mpr trivial))⟩
      · rintro ⟨h0, hrest⟩ w hw
        have hw' := (mem_adjWires_iff _ _ _).mp hw
        cases w with
        | inl b => have hb : b = b₀ := hw'; subst hb; exact h0
        | inr b => exact (hz _).mpr (hrest b.1 b.2)
    rw [ite_congr (propext hL0) (fun _ ↦ rfl) (fun _ ↦ rfl),
      ite_congr (propext hL1) (fun _ ↦ rfl) (fun _ ↦ rfl),
      ite_congr (propext hR0) (fun _ ↦ rfl) (fun _ ↦ rfl),
      ite_congr (propext hR1) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    have hexp :
        Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; push_cast; ring_nf; simp
    split_ifs with h1 h2
    · exact ((by decide : (1 : ZMod 2) ≠ 0) (h1.1.symm.trans h2.1)).elim
    · simp only [mul_zero, add_zero, zero_add, mul_one]; exact hexp.symm
    · simp only [mul_one, zero_add, mul_zero, add_zero]
    · simp
  | X =>
    have hLpi : ∀ a : ZMod 2,
        (piCommLhs .X p q b₀ α).localAmp νLT (mkL a) =
          if a = bVal b₀ then (-1 : ℂ) ^ a.val else 0 :=
      fun a ↦ localAmp_twoLeg_pi_Z rfl rfl hLpair (mkL a)
    have hRpi : ∀ g (b : {b : Fin p ⊕ Fin q // b ≠ b₀}),
        (piCommRhs .X p q b₀ α).localAmp (.inr b) (mkR g) =
          if bVal b.1 = g b then (-1 : ℂ) ^ (bVal b.1).val else 0 :=
      fun g b ↦ localAmp_twoLeg_pi_Z rfl rfl (hRpair b) (mkR g)
    simp_rw [hLpi, hRpi]
    have hLsingle : (∑ a : ZMod 2, (piCommLhs .X p q b₀ α).localAmp νLF (mkL a) *
        (if a = bVal b₀ then (-1 : ℂ) ^ a.val else 0)) =
        (piCommLhs .X p q b₀ α).localAmp νLF (mkL (bVal b₀)) * (-1 : ℂ) ^ (bVal b₀).val := by
      rw [Fintype.sum_eq_single (bVal b₀)]
      · simp
      · intro a ha; simp [ha]
    let g₀ : {b : Fin p ⊕ Fin q // b ≠ b₀} → ZMod 2 := fun b ↦ bVal b.1
    have hRsingle : (∑ g : {b : Fin p ⊕ Fin q // b ≠ b₀} → ZMod 2,
        (piCommRhs .X p q b₀ α).localAmp νRC (mkR g) *
          ∏ b : {b : Fin p ⊕ Fin q // b ≠ b₀},
            if bVal b.1 = g b then (-1 : ℂ) ^ (bVal b.1).val else 0) =
        (piCommRhs .X p q b₀ α).localAmp νRC (mkR g₀) *
          ∏ b : {b : Fin p ⊕ Fin q // b ≠ b₀}, (-1 : ℂ) ^ (bVal b.1).val := by
      rw [Fintype.sum_eq_single g₀]
      · simp [g₀]
      · intro g hg
        have hex : ∃ b, bVal b.1 ≠ g b := by
          by_contra h; push Not at h; exact hg (funext fun b ↦ (h b).symm)
        obtain ⟨b, hb⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb]), mul_zero]
    rw [hLsingle, hRsingle, (piCommLhs .X p q b₀ α).localAmp_X (ν := νLF) rfl,
      (piCommRhs .X p q b₀ α).localAmp_X (ν := νRC) rfl]
    have hphL : (piCommLhs .X p q b₀ α).phase νLF = α := rfl
    have hphR : (piCommRhs .X p q b₀ α).phase νRC = -α := rfl
    rw [hphL, hphR]
    let eL : (Fin p ⊕ Fin q) ≃ (piCommLhs .X p q b₀ α).adjWires νLF :=
      { toFun := fun b ↦ if h : b = b₀ then ⟨none, (mem_adjWires_iff _ _ _).mpr trivial⟩
          else ⟨some b, (mem_adjWires_iff _ _ _).mpr h⟩
        invFun := fun w ↦ match w with | ⟨none, _⟩ => b₀ | ⟨some b, _⟩ => b
        left_inv := fun b ↦ by by_cases h : b = b₀ <;> simp [h]
        right_inv := fun ⟨w, hw⟩ ↦ by
          cases w with
          | none => simp
          | some b =>
            have hb : b ≠ b₀ := (mem_adjWires_iff _ _ _).mp hw
            simp [hb] }
    let eR : (Fin p ⊕ Fin q) ≃ (piCommRhs .X p q b₀ α).adjWires νRC :=
      { toFun := fun b ↦ if h : b = b₀ then ⟨.inl b₀, (mem_adjWires_iff _ _ _).mpr rfl⟩
          else ⟨.inr ⟨b, h⟩, (mem_adjWires_iff _ _ _).mpr trivial⟩
        invFun := fun w ↦ match w with | ⟨.inl b, _⟩ => b | ⟨.inr b, _⟩ => b.1
        left_inv := fun b ↦ by by_cases h : b = b₀ <;> simp [h]
        right_inv := fun ⟨w, hw⟩ ↦ by
          cases w with
          | inl b =>
            have hb : b = b₀ := (mem_adjWires_iff _ _ _).mp hw
            subst hb; simp
          | inr b => simp [b.2] }
    have hcardL : ((piCommLhs .X p q b₀ α).adjWires νLF).card = p + q := by
      rw [← Fintype.card_coe, ← Fintype.card_congr eL]; simp
    have hcardR : ((piCommRhs .X p q b₀ α).adjWires νRC).card = p + q := by
      rw [← Fintype.card_coe, ← Fintype.card_congr eR]; simp
    have hsumL : (∑ w ∈ (piCommLhs .X p q b₀ α).adjWires νLF, mkL (bVal b₀) w) =
        ∑ b : Fin p ⊕ Fin q, bVal b := by
      rw [← Finset.sum_coe_sort, ← Equiv.sum_comp eL]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [eL, Equiv.coe_fn_mk]
      split_ifs with h
      · subst h; rfl
      · rfl
    have hsumR : (∑ w ∈ (piCommRhs .X p q b₀ α).adjWires νRC, mkR g₀ w) =
        ∑ b : Fin p ⊕ Fin q, bVal b := by
      rw [← Finset.sum_coe_sort, ← Equiv.sum_comp eR]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [eR, Equiv.coe_fn_mk]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [hcardL, hcardR, hsumL, hsumR]
    set S : ZMod 2 := ∑ b : Fin p ⊕ Fin q, bVal b
    have hprodR : (∏ b : {b : Fin p ⊕ Fin q // b ≠ b₀}, (-1 : ℂ) ^ (bVal b.1).val) =
        (-1 : ℂ) ^ S.val * (-1 : ℂ) ^ (bVal b₀).val := by
      have htot : (∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ (bVal b).val) =
          (-1 : ℂ) ^ (bVal b₀).val *
            ∏ b : {b : Fin p ⊕ Fin q // b ≠ b₀}, (-1 : ℂ) ^ (bVal b.1).val := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
        congr 1
        refine Finset.prod_bij (fun b hb ↦ ⟨b, (Finset.mem_erase.mp hb).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      have hsq : ((-1 : ℂ) ^ (bVal b₀).val) * ((-1 : ℂ) ^ (bVal b₀).val) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [neg_one_pow_zmod2_sum, htot]
      calc
        _ = (((-1 : ℂ) ^ (bVal b₀).val) * ((-1 : ℂ) ^ (bVal b₀).val)) *
            ∏ b : {b : Fin p ⊕ Fin q // b ≠ b₀}, (-1 : ℂ) ^ (bVal b.1).val := by
          rw [hsq, one_mul]
        _ = _ := by ring
    have hSsq : ((-1 : ℂ) ^ S.val) * ((-1 : ℂ) ^ S.val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hexp :
        Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; push_cast; ring_nf; simp
    rw [hprodR]
    calc _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) * (-1 : ℂ) ^ (bVal b₀).val *
          (1 + Complex.exp (Complex.I * (α : ℂ)) * (-1 : ℂ) ^ S.val) := by ring
      _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) * (-1 : ℂ) ^ (bVal b₀).val *
          ((Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ))) *
            (((-1 : ℂ) ^ S.val) * ((-1 : ℂ) ^ S.val)) +
            Complex.exp (Complex.I * (α : ℂ)) * (-1 : ℂ) ^ S.val) := by
          rw [hexp, hSsq, mul_one]
      _ = _ := by ring

/-! ### 2. Rule `(sc)`: Strong complementarity (bialgebra) -/

/-- Compact side of `(sc)`: a `col.flip(0)` spider on `p` inputs connected by one wire to a
`col(0)` spider on `q` outputs. -/
@[expose]
def bialgebraSmall (col : SpiderColor) (p q : ℕ) : ZXDiagram.{0} p q where
  Node := Bool
  Wire := Option (Fin p ⊕ Fin q)
  adj b w := match b, w with
    | false, none => True
    | false, some (.inl _) => True
    | true, none => True
    | true, some (.inr _) => True
    | _, _ => False
  decAdj b w := by
    cases b <;> cases w with
    | none => infer_instance
    | some s => cases s <;> infer_instance
  nodeType b := Bool.rec col.flip.toNodeType col.toNodeType b
  phase _ := 0
  inputs := ⟨fun i ↦ some (.inl i), fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)⟩
  outputs := ⟨fun j ↦ some (.inr j), fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)⟩
  scalar := 1
  phase_H b h := by cases b <;> cases col <;> cases h
  card_adj_H b h := by cases b <;> cases col <;> cases h
  wire_endpoints w := by
    classical
    cases w with
    | none =>
      have hnotI : (none : Option (Fin p ⊕ Fin q)) ∉ Set.range
          (⟨fun i : Fin p ↦ some (.inl i), fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)⟩ :
            Fin p ↪ Option (Fin p ⊕ Fin q)) := by rintro ⟨_, h⟩; cases h
      have hnotO : (none : Option (Fin p ⊕ Fin q)) ∉ Set.range
          (⟨fun j : Fin q ↦ some (.inr j), fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)⟩ :
            Fin q ↪ Option (Fin p ⊕ Fin q)) := by rintro ⟨_, h⟩; cases h
      simp only [hnotI, hnotO, ↓reduceIte]
      rw [Finset.card_eq_two.mpr ⟨false, true, by decide, by ext b; cases b <;> simp⟩]
    | some s => cases s with
      | inl i =>
        have hI : (some (.inl i) : Option (Fin p ⊕ Fin q)) ∈ Set.range
            (⟨fun i : Fin p ↦ some (.inl i), fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)⟩ :
              Fin p ↪ Option (Fin p ⊕ Fin q)) := ⟨i, rfl⟩
        have hnotO : (some (.inl i) : Option (Fin p ⊕ Fin q)) ∉ Set.range
            (⟨fun j : Fin q ↦ some (.inr j), fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)⟩ :
              Fin q ↪ Option (Fin p ⊕ Fin q)) := by
          rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Option.some.inj h).symm
        simp only [hI, hnotO, ↓reduceIte]
        rw [Finset.card_eq_one.mpr ⟨false, by ext b; cases b <;> simp⟩]
      | inr j =>
        have hnotI : (some (.inr j) : Option (Fin p ⊕ Fin q)) ∉ Set.range
            (⟨fun i : Fin p ↦ some (.inl i), fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)⟩ :
              Fin p ↪ Option (Fin p ⊕ Fin q)) := by
          rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Option.some.inj h)
        have hO : (some (.inr j) : Option (Fin p ⊕ Fin q)) ∈ Set.range
            (⟨fun j : Fin q ↦ some (.inr j), fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)⟩ :
              Fin q ↪ Option (Fin p ⊕ Fin q)) := ⟨j, rfl⟩
        simp only [hnotI, hO, ↓reduceIte]
        rw [Finset.card_eq_one.mpr ⟨true, by ext b; cases b <;> simp⟩]

/-- Expanded side of `(sc)`: complete bipartite `K_{p, q}` of `p` `col(0)` spiders and `q`
`col.flip(0)` spiders, with scalar `√2^{(p-1)(q-1)}`. -/
@[expose]
noncomputable def bialgebraBig (col : SpiderColor) (p q : ℕ) : ZXDiagram.{0} p q where
  Node := Fin p ⊕ Fin q
  Wire := (Fin p ⊕ Fin q) ⊕ (Fin p × Fin q)
  adj ν w := match ν, w with
    | .inl i, .inl (.inl i') => i' = i
    | .inl i, .inr (i', _) => i' = i
    | .inr j, .inl (.inr j') => j' = j
    | .inr j, .inr (_, j') => j' = j
    | _, _ => False
  decAdj ν w := by
    cases ν <;> cases w with
    | inl s => cases s <;> infer_instance
    | inr _ => infer_instance
  nodeType ν := match ν with
    | .inl _ => col.toNodeType
    | .inr _ => col.flip.toNodeType
  phase _ := 0
  inputs := ⟨fun i ↦ .inl (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩
  outputs := ⟨fun j ↦ .inl (.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩
  scalar := (Real.sqrt 2 : ℂ) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1))
  phase_H ν h := by cases ν <;> cases col <;> cases h
  card_adj_H ν h := by cases ν <;> cases col <;> cases h
  wire_endpoints w := by
    classical
    cases w with
    | inl s => cases s with
      | inl i =>
        have hI : (Sum.inl (.inl i) : (Fin p ⊕ Fin q) ⊕ (Fin p × Fin q)) ∈ Set.range
            (⟨fun i : Fin p ↦ .inl (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩ :
              Fin p ↪ _) := ⟨i, rfl⟩
        have hnotO : (Sum.inl (.inl i) : (Fin p ⊕ Fin q) ⊕ (Fin p × Fin q)) ∉ Set.range
            (⟨fun j : Fin q ↦ .inl (.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩ :
              Fin q ↪ _) := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Sum.inl.inj h).symm
        simp only [hI, hnotO, ↓reduceIte]
        rw [Finset.card_eq_one.mpr ⟨Sum.inl i, by ext ν; cases ν <;> simp [eq_comm]⟩]
      | inr j =>
        have hnotI : (Sum.inl (.inr j) : (Fin p ⊕ Fin q) ⊕ (Fin p × Fin q)) ∉ Set.range
            (⟨fun i : Fin p ↦ .inl (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩ :
              Fin p ↪ _) := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Sum.inl.inj h)
        have hO : (Sum.inl (.inr j) : (Fin p ⊕ Fin q) ⊕ (Fin p × Fin q)) ∈ Set.range
            (⟨fun j : Fin q ↦ .inl (.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩ :
              Fin q ↪ _) := ⟨j, rfl⟩
        simp only [hnotI, hO, ↓reduceIte]
        rw [Finset.card_eq_one.mpr ⟨Sum.inr j, by ext ν; cases ν <;> simp [eq_comm]⟩]
    | inr ij =>
      rcases ij with ⟨i, j⟩
      have hnotI : (Sum.inr (i, j) : (Fin p ⊕ Fin q) ⊕ (Fin p × Fin q)) ∉ Set.range
          (⟨fun i : Fin p ↦ .inl (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩ :
            Fin p ↪ _) := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
      have hnotO : (Sum.inr (i, j) : (Fin p ⊕ Fin q) ⊕ (Fin p × Fin q)) ∉ Set.range
          (⟨fun j : Fin q ↦ .inl (.inr j), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩ :
            Fin q ↪ _) := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
      simp only [hnotI, hnotO, ↓reduceIte]
      rw [Finset.card_eq_two.mpr ⟨Sum.inl i, Sum.inr j, by simp, by
        ext ν; cases ν <;> simp [eq_comm]⟩]

theorem isClifford_bialgebraSmall (col : SpiderColor) (p q : ℕ) :
    (bialgebraSmall col p q).IsClifford := by
  rw [isClifford_iff]; intro ν _; exact isCliffordPhase_zero

theorem isClifford_bialgebraBig (col : SpiderColor) (p q : ℕ) :
    (bialgebraBig col p q).IsClifford := by
  rw [isClifford_iff]; intro ν _; exact isCliffordPhase_zero

private theorem inv_sqrt_two_pow_mul_two (k : ℕ) :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ (k + 1) * 2 = (Real.sqrt 2 : ℂ) ^ (1 - (k : ℤ)) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ (2 : ℤ) = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [← hsq, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ sqrt_two_ne_zero]
  congr 1; push_cast; ring

/-- Exact semantics of strong complementarity `(sc)` for any colour `col` and `p, q : ℕ`. -/
theorem eval_bialgebraSmall_eq_big (col : SpiderColor) (p q : ℕ) :
    (bialgebraSmall col p q).eval = (bialgebraBig col p q).eval := by
  ext y x
  let mkS (a : ZMod 2) : (bialgebraSmall col p q).Wire → ZMod 2 :=
    fun w ↦ Option.rec a (Sum.elim x y) w
  let mkB (g : Fin p × Fin q → ZMod 2) : (bialgebraBig col p q).Wire → ZMod 2 :=
    Sum.elim (Sum.elim x y) g
  let νSF : (bialgebraSmall col p q).Node := false
  let νST : (bialgebraSmall col p q).Node := true
  have hS : (bialgebraSmall col p q).eval y x =
      ∑ a : ZMod 2, (bialgebraSmall col p q).localAmp νSF (mkS a) *
        (bialgebraSmall col p q).localAmp νST (mkS a) := by
    rw [eval_apply]
    have hsc : (bialgebraSmall col p q).scalar = 1 := rfl
    rw [hsc, one_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun c _ ↦ c none) (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
        obtain ⟨hI₁, hO₁⟩ := (Finset.mem_filter.mp hc₁).2
        obtain ⟨hI₂, hO₂⟩ := (Finset.mem_filter.mp hc₂).2
        funext w; cases w with
        | none => exact hEq
        | some s => cases s with
          | inl i => exact (hI₁ i).trans (hI₂ i).symm
          | inr j => exact (hO₁ j).trans (hO₂ j).symm)
      (fun a _ ↦ ⟨mkS a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩, rfl⟩)
      (fun c hc ↦ by
        obtain ⟨hI, hO⟩ := (Finset.mem_filter.mp hc).2
        have hEq : c = mkS (c none) := by
          funext w; cases w with
          | none => rfl
          | some s => cases s with | inl i => exact hI i | inr j => exact hO j
        rw [hEq]
        exact (Fintype.prod_bool fun b : Bool ↦
          (bialgebraSmall col p q).localAmp b (mkS (c none))).trans (mul_comm _ _))
  have hB : (bialgebraBig col p q).eval y x =
      (Real.sqrt 2 : ℂ) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)) *
      ∑ g : Fin p × Fin q → ZMod 2,
        (∏ i : Fin p, (bialgebraBig col p q).localAmp (.inl i) (mkB g)) *
        (∏ j : Fin q, (bialgebraBig col p q).localAmp (.inr j) (mkB g)) := by
    rw [eval_apply]
    have hsc : (bialgebraBig col p q).scalar =
        (Real.sqrt 2 : ℂ) ^ (((p : ℤ) - 1) * ((q : ℤ) - 1)) := rfl
    rw [hsc, ← Finset.sum_filter]
    congr 1
    refine Finset.sum_bij (fun c _ ↦ fun ij ↦ c (.inr ij)) (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
        obtain ⟨hI₁, hO₁⟩ := (Finset.mem_filter.mp hc₁).2
        obtain ⟨hI₂, hO₂⟩ := (Finset.mem_filter.mp hc₂).2
        funext w; cases w with
        | inl s => cases s with
          | inl i => exact (hI₁ i).trans (hI₂ i).symm
          | inr j => exact (hO₁ j).trans (hO₂ j).symm
        | inr ij => exact congrFun hEq ij)
      (fun g _ ↦ ⟨mkB g,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩, rfl⟩)
      (fun c hc ↦ by
        obtain ⟨hI, hO⟩ := (Finset.mem_filter.mp hc).2
        have hEq : c = mkB (fun ij ↦ c (.inr ij)) := by
          funext w; cases w with
          | inl s => cases s with | inl i => exact hI i | inr j => exact hO j
          | inr _ => rfl
        rw [hEq]
        exact Fintype.prod_sum_type fun ν : Fin p ⊕ Fin q ↦
          (bialgebraBig col p q).localAmp ν (mkB fun ij ↦ c (.inr ij)))
  let embSF : Option (Fin p) ↪ (bialgebraSmall col p q).Wire :=
    ⟨Option.map Sum.inl, Option.map_injective Sum.inl_injective⟩
  let embST : Option (Fin q) ↪ (bialgebraSmall col p q).Wire :=
    ⟨Option.map Sum.inr, Option.map_injective Sum.inr_injective⟩
  let embBL (i : Fin p) : Option (Fin q) ↪ (bialgebraBig col p q).Wire :=
    ⟨fun o ↦ Option.rec (.inl (.inl i)) (fun j ↦ .inr (i, j)) o, fun o₁ o₂ h ↦ by
      cases o₁ with
      | none => cases o₂ with | none => rfl | some _ => exact (Sum.inl_ne_inr h).elim
      | some j₁ => cases o₂ with
        | none => exact (Sum.inr_ne_inl h).elim
        | some j₂ => exact congrArg some (Prod.mk.inj (Sum.inr.inj h)).2⟩
  let embBR (j : Fin q) : Option (Fin p) ↪ (bialgebraBig col p q).Wire :=
    ⟨fun o ↦ Option.rec (.inl (.inr j)) (fun i ↦ .inr (i, j)) o, fun o₁ o₂ h ↦ by
      cases o₁ with
      | none => cases o₂ with | none => rfl | some _ => exact (Sum.inl_ne_inr h).elim
      | some i₁ => cases o₂ with
        | none => exact (Sum.inr_ne_inl h).elim
        | some i₂ => exact congrArg some (Prod.mk.inj (Sum.inr.inj h)).1⟩
  have hS_adjF : (bialgebraSmall col p q).adjWires νSF = Finset.univ.map embSF := by
    ext w; rw [mem_adjWires_iff, Finset.mem_map]
    cases w with
    | none => exact ⟨fun _ ↦ ⟨none, Finset.mem_univ _, rfl⟩, fun _ ↦ trivial⟩
    | some s => cases s with
      | inl i => exact ⟨fun _ ↦ ⟨some i, Finset.mem_univ _, rfl⟩, fun _ ↦ trivial⟩
      | inr j =>
        refine ⟨False.elim, ?_⟩
        rintro ⟨o, _, ho⟩; cases o with
        | none => cases ho
        | some i => exact (Sum.inl_ne_inr (Option.some.inj ho)).elim
  have hS_adjT : (bialgebraSmall col p q).adjWires νST = Finset.univ.map embST := by
    ext w; rw [mem_adjWires_iff, Finset.mem_map]
    cases w with
    | none => exact ⟨fun _ ↦ ⟨none, Finset.mem_univ _, rfl⟩, fun _ ↦ trivial⟩
    | some s => cases s with
      | inl i =>
        refine ⟨False.elim, ?_⟩
        rintro ⟨o, _, ho⟩; cases o with
        | none => cases ho
        | some j => exact (Sum.inr_ne_inl (Option.some.inj ho)).elim
      | inr j => exact ⟨fun _ ↦ ⟨some j, Finset.mem_univ _, rfl⟩, fun _ ↦ trivial⟩
  have hB_adjL : ∀ i : Fin p,
      (bialgebraBig col p q).adjWires (.inl i) = Finset.univ.map (embBL i) := by
    intro i
    let νi : (bialgebraBig col p q).Node := .inl i
    change (bialgebraBig col p q).adjWires νi = Finset.univ.map (embBL i)
    ext w; rw [mem_adjWires_iff, Finset.mem_map]
    cases w with
    | inl s => cases s with
      | inl i' =>
        change (i' = i) ↔ _
        constructor
        · rintro rfl; exact ⟨none, Finset.mem_univ _, rfl⟩
        · rintro ⟨o, _, ho⟩; cases o with
          | none => exact (Sum.inl.inj (Sum.inl.inj ho)).symm
          | some j => exact (Sum.inr_ne_inl ho).elim
      | inr j' =>
        change False ↔ _
        refine ⟨False.elim, ?_⟩
        rintro ⟨o, _, ho⟩; cases o with
        | none => exact Sum.inl_ne_inr (Sum.inl.inj ho)
        | some j => exact Sum.inr_ne_inl ho
    | inr ij =>
      rcases ij with ⟨i', j'⟩
      change (i' = i) ↔ _
      constructor
      · rintro rfl; exact ⟨some j', Finset.mem_univ _, rfl⟩
      · rintro ⟨o, _, ho⟩; cases o with
        | none => exact (Sum.inl_ne_inr ho).elim
        | some j => exact (Prod.mk.inj (Sum.inr.inj ho)).1.symm
  have hB_adjR : ∀ j : Fin q,
      (bialgebraBig col p q).adjWires (.inr j) = Finset.univ.map (embBR j) := by
    intro j
    let νj : (bialgebraBig col p q).Node := .inr j
    change (bialgebraBig col p q).adjWires νj = Finset.univ.map (embBR j)
    ext w; rw [mem_adjWires_iff, Finset.mem_map]
    cases w with
    | inl s => cases s with
      | inl i' =>
        change False ↔ _
        refine ⟨False.elim, ?_⟩
        rintro ⟨o, _, ho⟩; cases o with
        | none => exact Sum.inl_ne_inr (Sum.inl.inj ho).symm
        | some i => exact Sum.inr_ne_inl ho
      | inr j' =>
        change (j' = j) ↔ _
        constructor
        · rintro rfl; exact ⟨none, Finset.mem_univ _, rfl⟩
        · rintro ⟨o, _, ho⟩; cases o with
          | none => exact (Sum.inr.inj (Sum.inl.inj ho)).symm
          | some i => exact (Sum.inr_ne_inl ho).elim
    | inr ij =>
      rcases ij with ⟨i', j'⟩
      change (j' = j) ↔ _
      constructor
      · rintro rfl; exact ⟨some i', Finset.mem_univ _, rfl⟩
      · rintro ⟨o, _, ho⟩; cases o with
        | none => exact (Sum.inl_ne_inr ho).elim
        | some i => exact (Prod.mk.inj (Sum.inr.inj ho)).2.symm
  have hcardSF : ((bialgebraSmall col p q).adjWires νSF).card = p + 1 := by
    rw [hS_adjF, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  have hcardST : ((bialgebraSmall col p q).adjWires νST).card = q + 1 := by
    rw [hS_adjT, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  have hcardBL : ∀ i : Fin p, ((bialgebraBig col p q).adjWires (.inl i)).card = q + 1 := fun i ↦ by
    rw [hB_adjL i, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  have hcardBR : ∀ j : Fin q, ((bialgebraBig col p q).adjWires (.inr j)).card = p + 1 := fun j ↦ by
    rw [hB_adjR j, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  have h1p : ∀ u v : ZMod 2, (1 : ℂ) + (-1 : ℂ) ^ (u + v).val = if u = v then 2 else 0 := by
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    have h11 : ((1 : ZMod 2) + 1).val = 0 := rfl
    intro u v
    rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
      simp only [zero_add, add_zero, ZMod.val_zero, hval1, h11, pow_zero, pow_one, ↓reduceIte,
        (by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0)] <;> norm_num
  rw [hS, hB]
  cases col with
  | Z =>
    have hSF : ∀ a : ZMod 2, (bialgebraSmall .Z p q).localAmp νSF (mkS a) =
        if a = ∑ i : Fin p, x i then (Real.sqrt 2 : ℂ) ^ (1 - (p : ℤ)) else 0 := by
      intro a
      rw [(bialgebraSmall .Z p q).localAmp_X (ν := νSF) rfl (mkS a), hcardSF]
      have hph : (bialgebraSmall .Z p q).phase νSF = 0 := rfl
      rw [hph, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have hsum : (∑ w ∈ (bialgebraSmall .Z p q).adjWires νSF, mkS a w) = a + ∑ i : Fin p, x i := by
        rw [hS_adjF, Finset.sum_map, Fintype.sum_option]; rfl
      rw [hsum, h1p]
      split_ifs
      · exact inv_sqrt_two_pow_mul_two p
      · exact mul_zero _
    have hST : ∀ a : ZMod 2, (bialgebraSmall .Z p q).localAmp νST (mkS a) =
        if ∀ j : Fin q, y j = a then (1 : ℂ) else 0 := by
      intro a
      rw [(bialgebraSmall .Z p q).localAmp_Z (ν := νST) rfl (mkS a)]
      have hph : (bialgebraSmall .Z p q).phase νST = 0 := rfl
      rw [hph, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have h0 : (∀ w ∈ (bialgebraSmall .Z p q).adjWires νST, mkS a w = 0) ↔
          (a = 0 ∧ ∀ j, y j = 0) := by
        constructor
        · intro h
          exact ⟨h none (by rw [hS_adjT]; exact Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩),
            fun j ↦ h (some (.inr j))
              (by rw [hS_adjT]; exact Finset.mem_map.mpr ⟨some j, Finset.mem_univ _, rfl⟩)⟩
        · rintro ⟨ha, hy⟩ w hw
          rw [hS_adjT, Finset.mem_map] at hw
          rcases hw with ⟨o, _, rfl⟩
          cases o with | none => exact ha | some j => exact hy j
      have h1 : (∀ w ∈ (bialgebraSmall .Z p q).adjWires νST, mkS a w = 1) ↔
          (a = 1 ∧ ∀ j, y j = 1) := by
        constructor
        · intro h
          exact ⟨h none (by rw [hS_adjT]; exact Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩),
            fun j ↦ h (some (.inr j))
              (by rw [hS_adjT]; exact Finset.mem_map.mpr ⟨some j, Finset.mem_univ _, rfl⟩)⟩
        · rintro ⟨ha, hy⟩ w hw
          rw [hS_adjT, Finset.mem_map] at hw
          rcases hw with ⟨o, _, rfl⟩
          cases o with | none => exact ha | some j => exact hy j
      rw [ite_congr (propext h0) (fun _ ↦ rfl) (fun _ ↦ rfl),
        ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · have hne : (0 : ZMod 2) ≠ 1 := by decide
        simp [hne]
      · have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp [hne]
    simp_rw [hSF, hST]
    have hSval : (∑ a : ZMod 2,
        (if a = ∑ i : Fin p, x i then (Real.sqrt 2 : ℂ) ^ (1 - (p : ℤ)) else 0) *
        (if ∀ j : Fin q, y j = a then (1 : ℂ) else 0)) =
        if ∀ j : Fin q, y j = ∑ i : Fin p, x i then
          (Real.sqrt 2 : ℂ) ^ (1 - (p : ℤ)) else 0 := by
      rw [Fintype.sum_eq_single (∑ i : Fin p, x i)]
      · simp
      · intro a ha; simp [ha]
    have hBL : ∀ g (i : Fin p), (bialgebraBig .Z p q).localAmp (.inl i) (mkB g) =
        if ∀ j : Fin q, g (i, j) = x i then (1 : ℂ) else 0 := by
      intro g i
      rw [(bialgebraBig .Z p q).localAmp_Z (ν := .inl i) rfl (mkB g)]
      have hph : (bialgebraBig .Z p q).phase (.inl i) = 0 := rfl
      rw [hph, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have h0 : (∀ w ∈ (bialgebraBig .Z p q).adjWires (.inl i), mkB g w = 0) ↔
          (x i = 0 ∧ ∀ j, g (i, j) = 0) := by
        constructor
        · intro h
          exact ⟨h (.inl (.inl i))
              (by rw [hB_adjL i]; exact Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩),
            fun j ↦ h (.inr (i, j))
              (by rw [hB_adjL i]; exact Finset.mem_map.mpr ⟨some j, Finset.mem_univ _, rfl⟩)⟩
        · rintro ⟨hx, hg⟩ w hw
          rw [hB_adjL i, Finset.mem_map] at hw
          rcases hw with ⟨o, _, rfl⟩
          cases o with | none => exact hx | some j => exact hg j
      have h1 : (∀ w ∈ (bialgebraBig .Z p q).adjWires (.inl i), mkB g w = 1) ↔
          (x i = 1 ∧ ∀ j, g (i, j) = 1) := by
        constructor
        · intro h
          exact ⟨h (.inl (.inl i))
              (by rw [hB_adjL i]; exact Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩),
            fun j ↦ h (.inr (i, j))
              (by rw [hB_adjL i]; exact Finset.mem_map.mpr ⟨some j, Finset.mem_univ _, rfl⟩)⟩
        · rintro ⟨hx, hg⟩ w hw
          rw [hB_adjL i, Finset.mem_map] at hw
          rcases hw with ⟨o, _, rfl⟩
          cases o with | none => exact hx | some j => exact hg j
      rw [ite_congr (propext h0) (fun _ ↦ rfl) (fun _ ↦ rfl),
        ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      generalize x i = v
      rcases zmod2_eq_zero_or_one v with rfl | rfl
      · have hne : (0 : ZMod 2) ≠ 1 := by decide
        simp [hne]
      · have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp [hne]
    have hBR : ∀ g (j : Fin q), (bialgebraBig .Z p q).localAmp (.inr j) (mkB g) =
        if y j = ∑ i : Fin p, g (i, j) then (Real.sqrt 2 : ℂ) ^ (1 - (p : ℤ)) else 0 := by
      intro g j
      rw [(bialgebraBig .Z p q).localAmp_X (ν := .inr j) rfl (mkB g), hcardBR j]
      have hph : (bialgebraBig .Z p q).phase (.inr j) = 0 := rfl
      rw [hph, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have hsum : (∑ w ∈ (bialgebraBig .Z p q).adjWires (.inr j), mkB g w) =
          y j + ∑ i : Fin p, g (i, j) := by
        rw [hB_adjR j, Finset.sum_map, Fintype.sum_option]; rfl
      rw [hsum, h1p]
      split_ifs
      · exact inv_sqrt_two_pow_mul_two p
      · exact mul_zero _
    simp_rw [hBL, hBR]
    let g₀ : Fin p × Fin q → ZMod 2 := fun ij ↦ x ij.1
    have hBval : (∑ g : Fin p × Fin q → ZMod 2,
        (∏ i : Fin p, if ∀ j : Fin q, g (i, j) = x i then (1 : ℂ) else 0) *
        (∏ j : Fin q, if y j = ∑ i : Fin p, g (i, j) then
          (Real.sqrt 2 : ℂ) ^ (1 - (p : ℤ)) else 0)) =
        if ∀ j : Fin q, y j = ∑ i : Fin p, x i then
          ((Real.sqrt 2 : ℂ) ^ (1 - (p : ℤ))) ^ q else 0 := by
      rw [Fintype.sum_eq_single g₀]
      · simp only [g₀]
        by_cases hy : ∀ j : Fin q, y j = ∑ i : Fin p, x i
        · simp [hy]
        · simp only [hy, ↓reduceIte, implies_true, Finset.prod_const_one, one_mul]
          push Not at hy; obtain ⟨j₀, hj₀⟩ := hy
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      · intro g hg
        have hex : ∃ i : Fin p, ¬ ∀ j : Fin q, g (i, j) = x i := by
          by_contra h; push Not at h; exact hg (funext fun ⟨i, j⟩ ↦ h i j)
        obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), zero_mul]
    rw [hSval, hBval]
    split_ifs
    · rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ sqrt_two_ne_zero]; congr 1; ring
    · simp
  | X =>
    have hSF : ∀ a : ZMod 2, (bialgebraSmall .X p q).localAmp νSF (mkS a) =
        if ∀ i : Fin p, x i = a then (1 : ℂ) else 0 := by
      intro a
      rw [(bialgebraSmall .X p q).localAmp_Z (ν := νSF) rfl (mkS a)]
      have hph : (bialgebraSmall .X p q).phase νSF = 0 := rfl
      rw [hph, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have h0 : (∀ w ∈ (bialgebraSmall .X p q).adjWires νSF, mkS a w = 0) ↔
          (a = 0 ∧ ∀ i, x i = 0) := by
        constructor
        · intro h
          exact ⟨h none (by rw [hS_adjF]; exact Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩),
            fun i ↦ h (some (.inl i))
              (by rw [hS_adjF]; exact Finset.mem_map.mpr ⟨some i, Finset.mem_univ _, rfl⟩)⟩
        · rintro ⟨ha, hx⟩ w hw
          rw [hS_adjF, Finset.mem_map] at hw
          rcases hw with ⟨o, _, rfl⟩
          cases o with | none => exact ha | some i => exact hx i
      have h1 : (∀ w ∈ (bialgebraSmall .X p q).adjWires νSF, mkS a w = 1) ↔
          (a = 1 ∧ ∀ i, x i = 1) := by
        constructor
        · intro h
          exact ⟨h none (by rw [hS_adjF]; exact Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩),
            fun i ↦ h (some (.inl i))
              (by rw [hS_adjF]; exact Finset.mem_map.mpr ⟨some i, Finset.mem_univ _, rfl⟩)⟩
        · rintro ⟨ha, hx⟩ w hw
          rw [hS_adjF, Finset.mem_map] at hw
          rcases hw with ⟨o, _, rfl⟩
          cases o with | none => exact ha | some i => exact hx i
      rw [ite_congr (propext h0) (fun _ ↦ rfl) (fun _ ↦ rfl),
        ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · have hne : (0 : ZMod 2) ≠ 1 := by decide
        simp [hne]
      · have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp [hne]
    have hST : ∀ a : ZMod 2, (bialgebraSmall .X p q).localAmp νST (mkS a) =
        if a = ∑ j : Fin q, y j then (Real.sqrt 2 : ℂ) ^ (1 - (q : ℤ)) else 0 := by
      intro a
      rw [(bialgebraSmall .X p q).localAmp_X (ν := νST) rfl (mkS a), hcardST]
      have hph : (bialgebraSmall .X p q).phase νST = 0 := rfl
      rw [hph, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have hsum : (∑ w ∈ (bialgebraSmall .X p q).adjWires νST, mkS a w) = a + ∑ j : Fin q, y j := by
        rw [hS_adjT, Finset.sum_map, Fintype.sum_option]; rfl
      rw [hsum, h1p]
      split_ifs
      · exact inv_sqrt_two_pow_mul_two q
      · exact mul_zero _
    simp_rw [hSF, hST]
    have hSval : (∑ a : ZMod 2,
        (if ∀ i : Fin p, x i = a then (1 : ℂ) else 0) *
        (if a = ∑ j : Fin q, y j then (Real.sqrt 2 : ℂ) ^ (1 - (q : ℤ)) else 0)) =
        if ∀ i : Fin p, x i = ∑ j : Fin q, y j then
          (Real.sqrt 2 : ℂ) ^ (1 - (q : ℤ)) else 0 := by
      rw [Fintype.sum_eq_single (∑ j : Fin q, y j)]
      · simp
      · intro a ha; simp [ha]
    have hBL : ∀ g (i : Fin p), (bialgebraBig .X p q).localAmp (.inl i) (mkB g) =
        if x i = ∑ j : Fin q, g (i, j) then (Real.sqrt 2 : ℂ) ^ (1 - (q : ℤ)) else 0 := by
      intro g i
      rw [(bialgebraBig .X p q).localAmp_X (ν := .inl i) rfl (mkB g), hcardBL i]
      have hph : (bialgebraBig .X p q).phase (.inl i) = 0 := rfl
      rw [hph, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have hsum : (∑ w ∈ (bialgebraBig .X p q).adjWires (.inl i), mkB g w) =
          x i + ∑ j : Fin q, g (i, j) := by
        rw [hB_adjL i, Finset.sum_map, Fintype.sum_option]; rfl
      rw [hsum, h1p]
      split_ifs
      · exact inv_sqrt_two_pow_mul_two q
      · exact mul_zero _
    have hBR : ∀ g (j : Fin q), (bialgebraBig .X p q).localAmp (.inr j) (mkB g) =
        if ∀ i : Fin p, g (i, j) = y j then (1 : ℂ) else 0 := by
      intro g j
      rw [(bialgebraBig .X p q).localAmp_Z (ν := .inr j) rfl (mkB g)]
      have hph : (bialgebraBig .X p q).phase (.inr j) = 0 := rfl
      rw [hph, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have h0 : (∀ w ∈ (bialgebraBig .X p q).adjWires (.inr j), mkB g w = 0) ↔
          (y j = 0 ∧ ∀ i, g (i, j) = 0) := by
        constructor
        · intro h
          exact ⟨h (.inl (.inr j))
              (by rw [hB_adjR j]; exact Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩),
            fun i ↦ h (.inr (i, j))
              (by rw [hB_adjR j]; exact Finset.mem_map.mpr ⟨some i, Finset.mem_univ _, rfl⟩)⟩
        · rintro ⟨hy, hg⟩ w hw
          rw [hB_adjR j, Finset.mem_map] at hw
          rcases hw with ⟨o, _, rfl⟩
          cases o with | none => exact hy | some i => exact hg i
      have h1 : (∀ w ∈ (bialgebraBig .X p q).adjWires (.inr j), mkB g w = 1) ↔
          (y j = 1 ∧ ∀ i, g (i, j) = 1) := by
        constructor
        · intro h
          exact ⟨h (.inl (.inr j))
              (by rw [hB_adjR j]; exact Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩),
            fun i ↦ h (.inr (i, j))
              (by rw [hB_adjR j]; exact Finset.mem_map.mpr ⟨some i, Finset.mem_univ _, rfl⟩)⟩
        · rintro ⟨hy, hg⟩ w hw
          rw [hB_adjR j, Finset.mem_map] at hw
          rcases hw with ⟨o, _, rfl⟩
          cases o with | none => exact hy | some i => exact hg i
      rw [ite_congr (propext h0) (fun _ ↦ rfl) (fun _ ↦ rfl),
        ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      generalize y j = v
      rcases zmod2_eq_zero_or_one v with rfl | rfl
      · have hne : (0 : ZMod 2) ≠ 1 := by decide
        simp [hne]
      · have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp [hne]
    simp_rw [hBL, hBR]
    let g₀ : Fin p × Fin q → ZMod 2 := fun ij ↦ y ij.2
    have hBval : (∑ g : Fin p × Fin q → ZMod 2,
        (∏ i : Fin p, if x i = ∑ j : Fin q, g (i, j) then
          (Real.sqrt 2 : ℂ) ^ (1 - (q : ℤ)) else 0) *
        (∏ j : Fin q, if ∀ i : Fin p, g (i, j) = y j then (1 : ℂ) else 0)) =
        if ∀ i : Fin p, x i = ∑ j : Fin q, y j then
          ((Real.sqrt 2 : ℂ) ^ (1 - (q : ℤ))) ^ p else 0 := by
      rw [Fintype.sum_eq_single g₀]
      · simp only [g₀]
        by_cases hx : ∀ i : Fin p, x i = ∑ j : Fin q, y j
        · simp [hx]
        · simp only [hx, ↓reduceIte, implies_true, Finset.prod_const_one, mul_one]
          push Not at hx; obtain ⟨i₀, hi₀⟩ := hx
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      · intro g hg
        have hex : ∃ j : Fin q, ¬ ∀ i : Fin p, g (i, j) = y j := by
          by_contra h; push Not at h; exact hg (funext fun ⟨i, j⟩ ↦ h j i)
        obtain ⟨j₀, hj₀⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
    rw [hSval, hBval]
    split_ifs
    · rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ sqrt_two_ne_zero]; congr 1; ring
    · simp

theorem eval_bialgebraSmall_ne_zero (col : SpiderColor) (p q : ℕ) :
    (bialgebraSmall col p q).eval ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h (fun _ ↦ 0)) (fun _ ↦ 0)
  let νSF : (bialgebraSmall col p q).Node := false
  let νST : (bialgebraSmall col p q).Node := true
  let c₀ : (bialgebraSmall col p q).Wire → ZMod 2 := fun _ ↦ 0
  have hval : (bialgebraSmall col p q).eval (fun _ ↦ 0) (fun _ ↦ 0) =
      (Real.sqrt 2 : ℂ) ^ (match col with | .Z => 1 - (p : ℤ) | .X => 1 - (q : ℤ)) := by
    rw [eval_apply]
    have hsc : (bialgebraSmall col p q).scalar = 1 := rfl
    rw [hsc, one_mul]
    let embSF : Option (Fin p) ↪ (bialgebraSmall col p q).Wire :=
      ⟨Option.map Sum.inl, Option.map_injective Sum.inl_injective⟩
    let embST : Option (Fin q) ↪ (bialgebraSmall col p q).Wire :=
      ⟨Option.map Sum.inr, Option.map_injective Sum.inr_injective⟩
    have hS_adjF : (bialgebraSmall col p q).adjWires νSF = Finset.univ.map embSF := by
      ext w; rw [mem_adjWires_iff, Finset.mem_map]
      cases w with
      | none => exact ⟨fun _ ↦ ⟨none, Finset.mem_univ _, rfl⟩, fun _ ↦ trivial⟩
      | some s => cases s with
        | inl i => exact ⟨fun _ ↦ ⟨some i, Finset.mem_univ _, rfl⟩, fun _ ↦ trivial⟩
        | inr j =>
          refine ⟨False.elim, ?_⟩
          rintro ⟨o, _, ho⟩; cases o with
          | none => cases ho
          | some i => exact (Sum.inl_ne_inr (Option.some.inj ho)).elim
    have hS_adjT : (bialgebraSmall col p q).adjWires νST = Finset.univ.map embST := by
      ext w; rw [mem_adjWires_iff, Finset.mem_map]
      cases w with
      | none => exact ⟨fun _ ↦ ⟨none, Finset.mem_univ _, rfl⟩, fun _ ↦ trivial⟩
      | some s => cases s with
        | inl i =>
          refine ⟨False.elim, ?_⟩
          rintro ⟨o, _, ho⟩; cases o with
          | none => cases ho
          | some j => exact (Sum.inr_ne_inl (Option.some.inj ho)).elim
        | inr j => exact ⟨fun _ ↦ ⟨some j, Finset.mem_univ _, rfl⟩, fun _ ↦ trivial⟩
    cases col with
    | Z =>
      rw [Fintype.sum_eq_single c₀]
      · have hIO : (∀ i : Fin p, c₀ ((bialgebraSmall .Z p q).inputs i) = 0) ∧
            (∀ j : Fin q, c₀ ((bialgebraSmall .Z p q).outputs j) = 0) := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        simp only [hIO, implies_true, and_self, ↓reduceIte]
        have hprod : (∏ ν : (bialgebraSmall .Z p q).Node, (bialgebraSmall .Z p q).localAmp ν c₀) =
            (bialgebraSmall .Z p q).localAmp νSF c₀ * (bialgebraSmall .Z p q).localAmp νST c₀ :=
          (Fintype.prod_bool fun b : Bool ↦ (bialgebraSmall .Z p q).localAmp b c₀).trans
            (mul_comm _ _)
        rw [hprod]
        have hF : (bialgebraSmall .Z p q).localAmp νSF c₀ = (Real.sqrt 2 : ℂ) ^ (1 - (p : ℤ)) := by
          rw [(bialgebraSmall .Z p q).localAmp_X (ν := νSF) rfl c₀]
          have hcard : ((bialgebraSmall .Z p q).adjWires νSF).card = p + 1 := by
            rw [hS_adjF, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
          have hph : (bialgebraSmall .Z p q).phase νSF = 0 := rfl
          rw [hcard, hph]
          simp only [c₀, Finset.sum_const_zero, ZMod.val_zero, pow_zero, mul_one,
            Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_add_one_eq_two]
          exact inv_sqrt_two_pow_mul_two p
        have hT : (bialgebraSmall .Z p q).localAmp νST c₀ = 1 := by
          rw [(bialgebraSmall .Z p q).localAmp_Z (ν := νST) rfl c₀]
          have hph : (bialgebraSmall .Z p q).phase νST = 0 := rfl
          have h0 : ∀ w ∈ (bialgebraSmall .Z p q).adjWires νST, c₀ w = 0 := fun _ _ ↦ rfl
          have hnot1 : ¬ ∀ w ∈ (bialgebraSmall .Z p q).adjWires νST, c₀ w = 1 := fun h1 ↦
            (by decide : (0 : ZMod 2) ≠ 1) (h1 none ((mem_adjWires_iff _ _ _).mpr trivial))
          simp only [hph, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hnot1, ↓reduceIte,
            add_zero]
          split_ifs
          rfl
        rw [hF, hT, mul_one]
      · intro c hc
        by_cases hIO : (∀ i : Fin p, c ((bialgebraSmall .Z p q).inputs i) = 0) ∧
            (∀ j : Fin q, c ((bialgebraSmall .Z p q).outputs j) = 0)
        · simp only [hIO, implies_true, and_self, ↓reduceIte]
          have hprod : (∏ ν : (bialgebraSmall .Z p q).Node, (bialgebraSmall .Z p q).localAmp ν c) =
              (bialgebraSmall .Z p q).localAmp νSF c * (bialgebraSmall .Z p q).localAmp νST c :=
            (Fintype.prod_bool fun b : Bool ↦ (bialgebraSmall .Z p q).localAmp b c).trans
              (mul_comm _ _)
          rw [hprod]
          have hnone : c none = 1 := by
            by_contra h1; apply hc; funext w; cases w with
            | none =>
              generalize c none = v at h1 ⊢
              rcases zmod2_eq_zero_or_one v with rfl | rfl <;> simp_all [c₀]
            | some s => cases s with | inl i => exact hIO.1 i | inr j => exact hIO.2 j
          have hF : (bialgebraSmall .Z p q).localAmp νSF c = 0 := by
            rw [(bialgebraSmall .Z p q).localAmp_X (ν := νSF) rfl c]
            have hsum : (∑ w ∈ (bialgebraSmall .Z p q).adjWires νSF, c w) = 1 := by
              rw [hS_adjF, Finset.sum_map, Fintype.sum_option]
              have h0 : c (embSF none) = 1 := hnone
              have hz : ∀ i : Fin p, c (embSF (some i)) = 0 := hIO.1
              simp [h0, hz]
            have hph : (bialgebraSmall .Z p q).phase νSF = 0 := rfl
            have hv : (1 : ZMod 2).val = 1 := rfl
            rw [hsum, hph, hv]; norm_num
          rw [hF, zero_mul]
        · simp [hIO]
    | X =>
      rw [Fintype.sum_eq_single c₀]
      · have hIO : (∀ i : Fin p, c₀ ((bialgebraSmall .X p q).inputs i) = 0) ∧
            (∀ j : Fin q, c₀ ((bialgebraSmall .X p q).outputs j) = 0) := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        simp only [hIO, implies_true, and_self, ↓reduceIte]
        have hprod : (∏ ν : (bialgebraSmall .X p q).Node, (bialgebraSmall .X p q).localAmp ν c₀) =
            (bialgebraSmall .X p q).localAmp νSF c₀ * (bialgebraSmall .X p q).localAmp νST c₀ :=
          (Fintype.prod_bool fun b : Bool ↦ (bialgebraSmall .X p q).localAmp b c₀).trans
            (mul_comm _ _)
        rw [hprod]
        have hF : (bialgebraSmall .X p q).localAmp νSF c₀ = 1 := by
          rw [(bialgebraSmall .X p q).localAmp_Z (ν := νSF) rfl c₀]
          have hph : (bialgebraSmall .X p q).phase νSF = 0 := rfl
          have h0 : ∀ w ∈ (bialgebraSmall .X p q).adjWires νSF, c₀ w = 0 := fun _ _ ↦ rfl
          have hnot1 : ¬ ∀ w ∈ (bialgebraSmall .X p q).adjWires νSF, c₀ w = 1 := fun h1 ↦
            (by decide : (0 : ZMod 2) ≠ 1) (h1 none ((mem_adjWires_iff _ _ _).mpr trivial))
          simp only [hph, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hnot1, ↓reduceIte,
            add_zero]
          split_ifs
          rfl
        have hT : (bialgebraSmall .X p q).localAmp νST c₀ = (Real.sqrt 2 : ℂ) ^ (1 - (q : ℤ)) := by
          rw [(bialgebraSmall .X p q).localAmp_X (ν := νST) rfl c₀]
          have hcard : ((bialgebraSmall .X p q).adjWires νST).card = q + 1 := by
            rw [hS_adjT, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
          have hph : (bialgebraSmall .X p q).phase νST = 0 := rfl
          rw [hcard, hph]
          simp only [c₀, Finset.sum_const_zero, ZMod.val_zero, pow_zero, mul_one,
            Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_add_one_eq_two]
          exact inv_sqrt_two_pow_mul_two q
        rw [hF, hT, one_mul]
      · intro c hc
        by_cases hIO : (∀ i : Fin p, c ((bialgebraSmall .X p q).inputs i) = 0) ∧
            (∀ j : Fin q, c ((bialgebraSmall .X p q).outputs j) = 0)
        · simp only [hIO, implies_true, and_self, ↓reduceIte]
          have hprod : (∏ ν : (bialgebraSmall .X p q).Node, (bialgebraSmall .X p q).localAmp ν c) =
              (bialgebraSmall .X p q).localAmp νSF c * (bialgebraSmall .X p q).localAmp νST c :=
            (Fintype.prod_bool fun b : Bool ↦ (bialgebraSmall .X p q).localAmp b c).trans
              (mul_comm _ _)
          rw [hprod]
          have hnone : c none = 1 := by
            by_contra h1; apply hc; funext w; cases w with
            | none =>
              generalize c none = v at h1 ⊢
              rcases zmod2_eq_zero_or_one v with rfl | rfl <;> simp_all [c₀]
            | some s => cases s with | inl i => exact hIO.1 i | inr j => exact hIO.2 j
          have hT : (bialgebraSmall .X p q).localAmp νST c = 0 := by
            rw [(bialgebraSmall .X p q).localAmp_X (ν := νST) rfl c]
            have hsum : (∑ w ∈ (bialgebraSmall .X p q).adjWires νST, c w) = 1 := by
              rw [hS_adjT, Finset.sum_map, Fintype.sum_option]
              have h0 : c (embST none) = 1 := hnone
              have hz : ∀ j : Fin q, c (embST (some j)) = 0 := hIO.2
              simp [h0, hz]
            have hph : (bialgebraSmall .X p q).phase νST = 0 := rfl
            have hv : (1 : ZMod 2).val = 1 := rfl
            rw [hsum, hph, hv]; norm_num
          rw [hT, mul_zero]
        · simp [hIO]
  rw [hval] at h00
  exact zpow_ne_zero _ sqrt_two_ne_zero h00

end ZXDiagram

end Papers.arxiv_2603_09580
