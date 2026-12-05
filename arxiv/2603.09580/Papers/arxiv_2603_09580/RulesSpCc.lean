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
# Spider Fusion `(sp)` and Colour-Change `(cc)` Rules

This module defines the concrete subdiagrams and proves exact linear-map semantics for the
spider-fusion rule `(sp)` (`spiderPairDiagram` vs `spiderDiagram`) and colour-change rule `(cc)`
(`hSurroundedSpiderDiagram` vs `spiderDiagram`) of Figure 2 in Kissinger & van de Wetering,
`arXiv:2603.09580`.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.1 (Figure 2) and Appendix D.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

namespace ZXDiagram

/-! ### 1. Rule `(sp)`: Spider fusion (`k ≥ 1` connecting wires) -/

/-- LHS of spider fusion `(sp)`: two spiders of colour `col` (phases `α` and `β`) connected by
`k ≥ 1` plain wires, with `p₁ + p₂` inputs and `q₁ + q₂` outputs. -/
@[expose]
def spiderPairDiagram (col : SpiderColor) (p₁ q₁ p₂ q₂ k : ℕ) (α β : ℝ) :
    ZXDiagram.{0} (p₁ + p₂) (q₁ + q₂) where
  Node := Bool
  Wire := (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k
  adj b w := match b, w with
    | false, .inl (.inl _) => True
    | false, .inr (.inl (.inl _)) => True
    | false, .inr (.inr _) => True
    | true, .inl (.inr _) => True
    | true, .inr (.inl (.inr _)) => True
    | true, .inr (.inr _) => True
    | _, _ => False
  decAdj b w := by
    cases b <;> cases w with
    | inl s => cases s <;> infer_instance
    | inr s => cases s with
      | inl s' => cases s' <;> infer_instance
      | inr _ => infer_instance
  nodeType _ := col.toNodeType
  phase b := Bool.rec α β b
  inputs := finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.inl, Sum.inl_injective⟩
  outputs := finSumFinEquiv.symm.toEmbedding.trans
    ((⟨Sum.inl, Sum.inl_injective⟩ :
      Fin q₁ ⊕ Fin q₂ ↪ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k).trans ⟨Sum.inr, Sum.inr_injective⟩)
  scalar := 1
  phase_H _ h := by cases col <;> cases h
  card_adj_H _ h := by cases col <;> cases h
  wire_endpoints w := by
    classical
    have hIn : ∀ a : Fin p₁ ⊕ Fin p₂,
        (Sum.inl a : (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k) ∈
          Set.range (finSumFinEquiv.symm.toEmbedding.trans
            (⟨Sum.inl, Sum.inl_injective⟩ :
              Fin p₁ ⊕ Fin p₂ ↪ (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k)) := fun a ↦
      ⟨finSumFinEquiv a, by simp⟩
    have hOut : ∀ a : Fin q₁ ⊕ Fin q₂,
        (Sum.inr (.inl a) : (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k) ∈
          Set.range (finSumFinEquiv.symm.toEmbedding.trans
            ((⟨Sum.inl, Sum.inl_injective⟩ :
              Fin q₁ ⊕ Fin q₂ ↪ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k).trans
                ⟨Sum.inr, Sum.inr_injective⟩)) := fun a ↦
      ⟨finSumFinEquiv a, by simp⟩
    cases w with
    | inl s =>
      have hnotO : (Sum.inl s : (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k) ∉
          Set.range (finSumFinEquiv.symm.toEmbedding.trans
            ((⟨Sum.inl, Sum.inl_injective⟩ :
              Fin q₁ ⊕ Fin q₂ ↪ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k).trans
                ⟨Sum.inr, Sum.inr_injective⟩)) := by rintro ⟨_, h⟩; simp at h
      simp only [hIn, hnotO, ↓reduceIte]
      cases s with
      | inl _ => rw [Finset.card_eq_one.mpr ⟨false, by ext b; cases b <;> simp⟩]
      | inr _ => rw [Finset.card_eq_one.mpr ⟨true, by ext b; cases b <;> simp⟩]
    | inr s =>
      cases s with
      | inl s' =>
        have hnotI : (Sum.inr (.inl s') : (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k) ∉
            Set.range (finSumFinEquiv.symm.toEmbedding.trans
              (⟨Sum.inl, Sum.inl_injective⟩ :
                Fin p₁ ⊕ Fin p₂ ↪ (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k)) := by
          rintro ⟨_, h⟩; simp at h
        simp only [hnotI, hOut, ↓reduceIte]
        cases s' with
        | inl _ => rw [Finset.card_eq_one.mpr ⟨false, by ext b; cases b <;> simp⟩]
        | inr _ => rw [Finset.card_eq_one.mpr ⟨true, by ext b; cases b <;> simp⟩]
      | inr t =>
        have hnotI : (Sum.inr (.inr t) : (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k) ∉
            Set.range (finSumFinEquiv.symm.toEmbedding.trans
              (⟨Sum.inl, Sum.inl_injective⟩ :
                Fin p₁ ⊕ Fin p₂ ↪ (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k)) := by
          rintro ⟨_, h⟩; simp at h
        have hnotO : (Sum.inr (.inr t) : (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k) ∉
            Set.range (finSumFinEquiv.symm.toEmbedding.trans
              ((⟨Sum.inl, Sum.inl_injective⟩ :
                Fin q₁ ⊕ Fin q₂ ↪ (Fin q₁ ⊕ Fin q₂) ⊕ Fin k).trans
                  ⟨Sum.inr, Sum.inr_injective⟩)) := by rintro ⟨_, h⟩; simp at h
        simp only [hnotI, hnotO, ↓reduceIte]
        rw [Finset.card_eq_two.mpr ⟨false, true, by decide, by ext b; cases b <;> simp⟩]

/-- Exact semantics of spider fusion `(sp)` for any colour `col`, leg counts, `k ≥ 1`, and phases
`α, β`. -/
theorem eval_spiderPairDiagram (col : SpiderColor) (p₁ q₁ p₂ q₂ k : ℕ) (hk : 0 < k) (α β : ℝ) :
    (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).eval =
      (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).eval := by
  ext y x
  let x₁ : Fin p₁ → ZMod 2 := fun i ↦ x (finSumFinEquiv (.inl i))
  let x₂ : Fin p₂ → ZMod 2 := fun i ↦ x (finSumFinEquiv (.inr i))
  let y₁ : Fin q₁ → ZMod 2 := fun j ↦ y (finSumFinEquiv (.inl j))
  let y₂ : Fin q₂ → ZMod 2 := fun j ↦ y (finSumFinEquiv (.inr j))
  let mkC (t : Fin k → ZMod 2) : (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).Wire → ZMod 2 :=
    Sum.elim (Sum.elim x₁ x₂) (Sum.elim (Sum.elim y₁ y₂) t)
  let νF : (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).Node := false
  let νT : (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).Node := true
  have hIO_iff : ∀ c : (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).Wire → ZMod 2,
      ((∀ i, c ((spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).inputs i) = x i) ∧
       (∀ j, c ((spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).outputs j) = y j)) ↔
        ∃ t : Fin k → ZMod 2, c = mkC t := by
    intro c
    constructor
    · rintro ⟨hI, hO⟩
      refine ⟨fun r ↦ c (.inr (.inr r)), ?_⟩
      funext w
      cases w with
      | inl s => cases s with
        | inl i =>
          have hi := hI (finSumFinEquiv (.inl i))
          change c (Sum.inl (finSumFinEquiv.symm (finSumFinEquiv (.inl i)))) = _ at hi
          rw [Equiv.symm_apply_apply] at hi; exact hi
        | inr i =>
          have hi := hI (finSumFinEquiv (.inr i))
          change c (Sum.inl (finSumFinEquiv.symm (finSumFinEquiv (.inr i)))) = _ at hi
          rw [Equiv.symm_apply_apply] at hi; exact hi
      | inr s => cases s with
        | inl s' => cases s' with
          | inl j =>
            have hj := hO (finSumFinEquiv (.inl j))
            change c (Sum.inr (Sum.inl (finSumFinEquiv.symm (finSumFinEquiv (.inl j))))) = _ at hj
            rw [Equiv.symm_apply_apply] at hj; exact hj
          | inr j =>
            have hj := hO (finSumFinEquiv (.inr j))
            change c (Sum.inr (Sum.inl (finSumFinEquiv.symm (finSumFinEquiv (.inr j))))) = _ at hj
            rw [Equiv.symm_apply_apply] at hj; exact hj
        | inr r => rfl
    · rintro ⟨t, rfl⟩
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · change mkC t (Sum.inl (finSumFinEquiv.symm i)) = x i
        cases hi : finSumFinEquiv.symm i with
        | inl a =>
          have ha : finSumFinEquiv (.inl a) = i := by
            rw [← hi]; exact finSumFinEquiv.apply_symm_apply i
          dsimp only [mkC, Sum.elim_inl, x₁]; rw [ha]
        | inr a =>
          have ha : finSumFinEquiv (.inr a) = i := by
            rw [← hi]; exact finSumFinEquiv.apply_symm_apply i
          dsimp only [mkC, Sum.elim_inl, Sum.elim_inr, x₂]; rw [ha]
      · change mkC t (Sum.inr (Sum.inl (finSumFinEquiv.symm j))) = y j
        cases hj : finSumFinEquiv.symm j with
        | inl a =>
          have ha : finSumFinEquiv (.inl a) = j := by
            rw [← hj]; exact finSumFinEquiv.apply_symm_apply j
          dsimp only [mkC, Sum.elim_inr, Sum.elim_inl, y₁]; rw [ha]
        | inr a =>
          have ha : finSumFinEquiv (.inr a) = j := by
            rw [← hj]; exact finSumFinEquiv.apply_symm_apply j
          dsimp only [mkC, Sum.elim_inr, Sum.elim_inl, y₂]; rw [ha]
  have hsum_t : (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).eval y x =
      ∑ t : Fin k → ZMod 2,
        (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).localAmp νF (mkC t) *
        (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).localAmp νT (mkC t) := by
    rw [eval_apply]
    have hsc : (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).scalar = 1 := rfl
    rw [hsc, one_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun c _ ↦ fun r ↦ c (.inr (.inr r)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
        obtain ⟨t₁, rfl⟩ := (hIO_iff c₁).mp (Finset.mem_filter.mp hc₁).2
        obtain ⟨t₂, rfl⟩ := (hIO_iff c₂).mp (Finset.mem_filter.mp hc₂).2
        have ht : t₁ = t₂ := hEq
        rw [ht])
      (fun t _ ↦ ⟨mkC t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hIO_iff _).mpr ⟨t, rfl⟩⟩, rfl⟩)
      (fun c hc ↦ by
        obtain ⟨t, rfl⟩ := (hIO_iff c).mp (Finset.mem_filter.mp hc).2
        exact (Fintype.prod_bool fun b : Bool ↦
          (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).localAmp b (mkC t)).trans (mul_comm _ _))
  rw [hsum_t]
  cases col with
  | Z =>
    rw [spiderDiagram_Z, eval_zSpiderDiagram]
    have hZ0 : ∀ t : Fin k → ZMod 2,
        (spiderPairDiagram .Z p₁ q₁ p₂ q₂ k α β).localAmp νF (mkC t) =
          (if (∀ i, x₁ i = 0) ∧ (∀ j, y₁ j = 0) ∧ (∀ r, t r = 0) then (1 : ℂ) else 0) +
          Complex.exp (Complex.I * (α : ℂ)) *
            (if (∀ i, x₁ i = 1) ∧ (∀ j, y₁ j = 1) ∧ (∀ r, t r = 1) then (1 : ℂ) else 0) := by
      intro t
      rw [(spiderPairDiagram .Z p₁ q₁ p₂ q₂ k α β).localAmp_Z (ν := νF) rfl (mkC t)]
      have h0 : (∀ w ∈ (spiderPairDiagram .Z p₁ q₁ p₂ q₂ k α β).adjWires νF, mkC t w = 0) ↔
          (∀ i, x₁ i = 0) ∧ (∀ j, y₁ j = 0) ∧ (∀ r, t r = 0) := by
        constructor
        · intro h
          refine ⟨fun i ↦ h (.inl (.inl i)) ((mem_adjWires_iff _ _ _).mpr trivial),
            fun j ↦ h (.inr (.inl (.inl j))) ((mem_adjWires_iff _ _ _).mpr trivial),
            fun r ↦ h (.inr (.inr r)) ((mem_adjWires_iff _ _ _).mpr trivial)⟩
        · rintro ⟨hx1, hy1, ht1⟩ w hw
          have hw' := (mem_adjWires_iff _ _ _).mp hw
          cases w with
          | inl s => cases s with | inl i => exact hx1 i | inr _ => exact hw'.elim
          | inr s => cases s with
            | inl s' => cases s' with | inl j => exact hy1 j | inr _ => exact hw'.elim
            | inr r => exact ht1 r
      have h1 : (∀ w ∈ (spiderPairDiagram .Z p₁ q₁ p₂ q₂ k α β).adjWires νF, mkC t w = 1) ↔
          (∀ i, x₁ i = 1) ∧ (∀ j, y₁ j = 1) ∧ (∀ r, t r = 1) := by
        constructor
        · intro h
          refine ⟨fun i ↦ h (.inl (.inl i)) ((mem_adjWires_iff _ _ _).mpr trivial),
            fun j ↦ h (.inr (.inl (.inl j))) ((mem_adjWires_iff _ _ _).mpr trivial),
            fun r ↦ h (.inr (.inr r)) ((mem_adjWires_iff _ _ _).mpr trivial)⟩
        · rintro ⟨hx1, hy1, ht1⟩ w hw
          have hw' := (mem_adjWires_iff _ _ _).mp hw
          cases w with
          | inl s => cases s with | inl i => exact hx1 i | inr _ => exact hw'.elim
          | inr s => cases s with
            | inl s' => cases s' with | inl j => exact hy1 j | inr _ => exact hw'.elim
            | inr r => exact ht1 r
      have hph : (spiderPairDiagram .Z p₁ q₁ p₂ q₂ k α β).phase νF = α := rfl
      rw [hph, ite_congr (propext h0) (fun _ ↦ rfl) (fun _ ↦ rfl),
        ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    have hZ1 : ∀ t : Fin k → ZMod 2,
        (spiderPairDiagram .Z p₁ q₁ p₂ q₂ k α β).localAmp νT (mkC t) =
          (if (∀ i, x₂ i = 0) ∧ (∀ j, y₂ j = 0) ∧ (∀ r, t r = 0) then (1 : ℂ) else 0) +
          Complex.exp (Complex.I * (β : ℂ)) *
            (if (∀ i, x₂ i = 1) ∧ (∀ j, y₂ j = 1) ∧ (∀ r, t r = 1) then (1 : ℂ) else 0) := by
      intro t
      rw [(spiderPairDiagram .Z p₁ q₁ p₂ q₂ k α β).localAmp_Z (ν := νT) rfl (mkC t)]
      have h0 : (∀ w ∈ (spiderPairDiagram .Z p₁ q₁ p₂ q₂ k α β).adjWires νT, mkC t w = 0) ↔
          (∀ i, x₂ i = 0) ∧ (∀ j, y₂ j = 0) ∧ (∀ r, t r = 0) := by
        constructor
        · intro h
          refine ⟨fun i ↦ h (.inl (.inr i)) ((mem_adjWires_iff _ _ _).mpr trivial),
            fun j ↦ h (.inr (.inl (.inr j))) ((mem_adjWires_iff _ _ _).mpr trivial),
            fun r ↦ h (.inr (.inr r)) ((mem_adjWires_iff _ _ _).mpr trivial)⟩
        · rintro ⟨hx2, hy2, ht2⟩ w hw
          have hw' := (mem_adjWires_iff _ _ _).mp hw
          cases w with
          | inl s => cases s with | inl _ => exact hw'.elim | inr i => exact hx2 i
          | inr s => cases s with
            | inl s' => cases s' with | inl _ => exact hw'.elim | inr j => exact hy2 j
            | inr r => exact ht2 r
      have h1 : (∀ w ∈ (spiderPairDiagram .Z p₁ q₁ p₂ q₂ k α β).adjWires νT, mkC t w = 1) ↔
          (∀ i, x₂ i = 1) ∧ (∀ j, y₂ j = 1) ∧ (∀ r, t r = 1) := by
        constructor
        · intro h
          refine ⟨fun i ↦ h (.inl (.inr i)) ((mem_adjWires_iff _ _ _).mpr trivial),
            fun j ↦ h (.inr (.inl (.inr j))) ((mem_adjWires_iff _ _ _).mpr trivial),
            fun r ↦ h (.inr (.inr r)) ((mem_adjWires_iff _ _ _).mpr trivial)⟩
        · rintro ⟨hx2, hy2, ht2⟩ w hw
          have hw' := (mem_adjWires_iff _ _ _).mp hw
          cases w with
          | inl s => cases s with | inl _ => exact hw'.elim | inr i => exact hx2 i
          | inr s => cases s with
            | inl s' => cases s' with | inl _ => exact hw'.elim | inr j => exact hy2 j
            | inr r => exact ht2 r
      have hph : (spiderPairDiagram .Z p₁ q₁ p₂ q₂ k α β).phase νT = β := rfl
      rw [hph, ite_congr (propext h0) (fun _ ↦ rfl) (fun _ ↦ rfl),
        ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    simp_rw [hZ0, hZ1]
    have hall0 : ((∀ i, x i = 0) ∧ (∀ j, y j = 0)) ↔
        (∀ i, x₁ i = 0) ∧ (∀ j, y₁ j = 0) ∧ (∀ i, x₂ i = 0) ∧ (∀ j, y₂ j = 0) := by
      constructor
      · rintro ⟨hx, hy⟩; exact ⟨fun i ↦ hx _, fun j ↦ hy _, fun i ↦ hx _, fun j ↦ hy _⟩
      · rintro ⟨hx1, hy1, hx2, hy2⟩
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · cases hi : finSumFinEquiv.symm i with
          | inl a =>
            have ha : finSumFinEquiv (.inl a) = i := by rw [← hi]; simp
            rw [← ha]; exact hx1 a
          | inr a =>
            have ha : finSumFinEquiv (.inr a) = i := by rw [← hi]; simp
            rw [← ha]; exact hx2 a
        · cases hj : finSumFinEquiv.symm j with
          | inl a =>
            have ha : finSumFinEquiv (.inl a) = j := by rw [← hj]; simp
            rw [← ha]; exact hy1 a
          | inr a =>
            have ha : finSumFinEquiv (.inr a) = j := by rw [← hj]; simp
            rw [← ha]; exact hy2 a
    have hall1 : ((∀ i, x i = 1) ∧ (∀ j, y j = 1)) ↔
        (∀ i, x₁ i = 1) ∧ (∀ j, y₁ j = 1) ∧ (∀ i, x₂ i = 1) ∧ (∀ j, y₂ j = 1) := by
      constructor
      · rintro ⟨hx, hy⟩; exact ⟨fun i ↦ hx _, fun j ↦ hy _, fun i ↦ hx _, fun j ↦ hy _⟩
      · rintro ⟨hx1, hy1, hx2, hy2⟩
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · cases hi : finSumFinEquiv.symm i with
          | inl a =>
            have ha : finSumFinEquiv (.inl a) = i := by rw [← hi]; simp
            rw [← ha]; exact hx1 a
          | inr a =>
            have ha : finSumFinEquiv (.inr a) = i := by rw [← hi]; simp
            rw [← ha]; exact hx2 a
        · cases hj : finSumFinEquiv.symm j with
          | inl a =>
            have ha : finSumFinEquiv (.inl a) = j := by rw [← hj]; simp
            rw [← ha]; exact hy1 a
          | inr a =>
            have ha : finSumFinEquiv (.inr a) = j := by rw [← hj]; simp
            rw [← ha]; exact hy2 a
    have hterm : ∀ t : Fin k → ZMod 2,
        ((if (∀ i, x₁ i = 0) ∧ (∀ j, y₁ j = 0) ∧ (∀ r, t r = 0) then (1 : ℂ) else 0) +
          Complex.exp (Complex.I * (α : ℂ)) *
            (if (∀ i, x₁ i = 1) ∧ (∀ j, y₁ j = 1) ∧ (∀ r, t r = 1) then (1 : ℂ) else 0)) *
        ((if (∀ i, x₂ i = 0) ∧ (∀ j, y₂ j = 0) ∧ (∀ r, t r = 0) then (1 : ℂ) else 0) +
          Complex.exp (Complex.I * (β : ℂ)) *
            (if (∀ i, x₂ i = 1) ∧ (∀ j, y₂ j = 1) ∧ (∀ r, t r = 1) then (1 : ℂ) else 0)) =
        (if t = (fun _ ↦ 0) then
          (if (∀ i, x i = 0) ∧ (∀ j, y j = 0) then (1 : ℂ) else 0) else 0) +
        (if t = (fun _ ↦ 1) then
          Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) *
            (if (∀ i, x i = 1) ∧ (∀ j, y j = 1) then (1 : ℂ) else 0) else 0) := by
      intro t
      have hexp : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) =
          Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; push_cast; ring_nf
      by_cases ht0 : t = fun _ ↦ 0
      · subst ht0
        have hnot1 : ¬ ∀ r : Fin k, (0 : ZMod 2) = 1 := fun h ↦
          (by decide : (0 : ZMod 2) ≠ 1) (h ⟨0, hk⟩)
        have hne01 : (fun _ : Fin k ↦ (0 : ZMod 2)) ≠ (fun _ ↦ 1) := fun h ↦
          (by decide : (0 : ZMod 2) ≠ 1) (congrFun h ⟨0, hk⟩)
        simp only [hnot1, and_false, ↓reduceIte, mul_zero, add_zero, hne01, hall0]
        split_ifs <;> simp_all
      · by_cases ht1 : t = fun _ ↦ 1
        · subst ht1
          have hnot0 : ¬ ∀ r : Fin k, (1 : ZMod 2) = 0 := fun h ↦
            (by decide : (1 : ZMod 2) ≠ 0) (h ⟨0, hk⟩)
          simp only [hnot0, and_false, ↓reduceIte, zero_add, hall1]
          split_ifs <;> simp_all
        · have hnot0 : ¬ ∀ r : Fin k, t r = 0 := fun h ↦ ht0 (funext h)
          have hnot1 : ¬ ∀ r : Fin k, t r = 1 := fun h ↦ ht1 (funext h)
          simp [ht0, ht1, hnot0, hnot1]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | X =>
    rw [spiderDiagram_X, eval_xSpiderDiagram]
    let eF : (Fin p₁ ⊕ Fin q₁ ⊕ Fin k) ≃
        (spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).adjWires νF :=
      { toFun := fun s ↦ match s with
          | .inl i => ⟨.inl (.inl i), (mem_adjWires_iff _ _ _).mpr trivial⟩
          | .inr (.inl j) =>
            ⟨.inr (.inl (.inl j)), (mem_adjWires_iff _ _ _).mpr trivial⟩
          | .inr (.inr r) => ⟨.inr (.inr r), (mem_adjWires_iff _ _ _).mpr trivial⟩
        invFun := fun w ↦ match w with
          | ⟨.inl (.inl i), _⟩ => .inl i
          | ⟨.inl (.inr _), hw⟩ => (((mem_adjWires_iff _ _ _).mp hw) : False).elim
          | ⟨.inr (.inl (.inl j)), _⟩ => .inr (.inl j)
          | ⟨.inr (.inl (.inr _)), hw⟩ => (((mem_adjWires_iff _ _ _).mp hw) : False).elim
          | ⟨.inr (.inr r), _⟩ => .inr (.inr r)
        left_inv := fun s ↦ by rcases s with i | j | r <;> rfl
        right_inv := fun ⟨w, hw⟩ ↦ by
          cases w with
          | inl s => cases s with
            | inl i => rfl
            | inr _ => exact (((mem_adjWires_iff _ _ _).mp hw) : False).elim
          | inr s => cases s with
            | inl s' => cases s' with
              | inl j => rfl
              | inr _ => exact (((mem_adjWires_iff _ _ _).mp hw) : False).elim
            | inr r => rfl }
    let eT : (Fin p₂ ⊕ Fin q₂ ⊕ Fin k) ≃
        (spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).adjWires νT :=
      { toFun := fun s ↦ match s with
          | .inl i => ⟨.inl (.inr i), (mem_adjWires_iff _ _ _).mpr trivial⟩
          | .inr (.inl j) =>
            ⟨.inr (.inl (.inr j)), (mem_adjWires_iff _ _ _).mpr trivial⟩
          | .inr (.inr r) => ⟨.inr (.inr r), (mem_adjWires_iff _ _ _).mpr trivial⟩
        invFun := fun w ↦ match w with
          | ⟨.inl (.inl _), hw⟩ => (((mem_adjWires_iff _ _ _).mp hw) : False).elim
          | ⟨.inl (.inr i), _⟩ => .inl i
          | ⟨.inr (.inl (.inl _)), hw⟩ => (((mem_adjWires_iff _ _ _).mp hw) : False).elim
          | ⟨.inr (.inl (.inr j)), _⟩ => .inr (.inl j)
          | ⟨.inr (.inr r), _⟩ => .inr (.inr r)
        left_inv := fun s ↦ by rcases s with i | j | r <;> rfl
        right_inv := fun ⟨w, hw⟩ ↦ by
          cases w with
          | inl s => cases s with
            | inl _ => exact (((mem_adjWires_iff _ _ _).mp hw) : False).elim
            | inr i => rfl
          | inr s => cases s with
            | inl s' => cases s' with
              | inl _ => exact (((mem_adjWires_iff _ _ _).mp hw) : False).elim
              | inr j => rfl
            | inr r => rfl }
    have hcardF : ((spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).adjWires νF).card = p₁ + q₁ + k := by
      rw [← Fintype.card_coe, ← Fintype.card_congr eF]; simp [add_assoc]
    have hcardT : ((spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).adjWires νT).card = p₂ + q₂ + k := by
      rw [← Fintype.card_coe, ← Fintype.card_congr eT]; simp [add_assoc]
    have hsumF : ∀ t : Fin k → ZMod 2,
        (∑ w ∈ (spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).adjWires νF, mkC t w) =
          (∑ i : Fin p₁, x₁ i) + (∑ j : Fin q₁, y₁ j) + ∑ r : Fin k, t r := by
      intro t
      rw [← Finset.sum_coe_sort, ← Equiv.sum_comp eF]
      simp only [Fintype.sum_sum_type, eF, Equiv.coe_fn_mk, mkC, Sum.elim_inl, Sum.elim_inr]
      ring
    have hsumT : ∀ t : Fin k → ZMod 2,
        (∑ w ∈ (spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).adjWires νT, mkC t w) =
          (∑ i : Fin p₂, x₂ i) + (∑ j : Fin q₂, y₂ j) + ∑ r : Fin k, t r := by
      intro t
      rw [← Finset.sum_coe_sort, ← Equiv.sum_comp eT]
      simp only [Fintype.sum_sum_type, eT, Equiv.coe_fn_mk, mkC, Sum.elim_inl, Sum.elim_inr]
      ring
    set s₁ : ZMod 2 := (∑ i : Fin p₁, x₁ i) + ∑ j : Fin q₁, y₁ j
    set s₂ : ZMod 2 := (∑ i : Fin p₂, x₂ i) + ∑ j : Fin q₂, y₂ j
    have hs12 : s₁ + s₂ = (∑ i : Fin (p₁ + p₂), x i) + ∑ j : Fin (q₁ + q₂), y j := by
      have hx : (∑ i : Fin (p₁ + p₂), x i) = (∑ i : Fin p₁, x₁ i) + ∑ i : Fin p₂, x₂ i := by
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hy : (∑ j : Fin (q₁ + q₂), y j) = (∑ j : Fin q₁, y₁ j) + ∑ j : Fin q₂, y₂ j := by
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      rw [hx, hy]; ring
    have hX : ∀ t : Fin k → ZMod 2,
        (spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).localAmp νF (mkC t) *
        (spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).localAmp νT (mkC t) =
          (((Real.sqrt 2 : ℂ)⁻¹) ^ (p₁ + p₂ + (q₁ + q₂)) * ((2 : ℂ)⁻¹) ^ k) *
          (1 + Complex.exp (Complex.I * (α : ℂ)) * (-1 : ℂ) ^ s₁.val *
              (-1 : ℂ) ^ (∑ r : Fin k, t r).val +
            Complex.exp (Complex.I * (β : ℂ)) * (-1 : ℂ) ^ s₂.val *
              (-1 : ℂ) ^ (∑ r : Fin k, t r).val +
            Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) *
              (-1 : ℂ) ^ (s₁ + s₂).val) := by
      intro t
      rw [(spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).localAmp_X (ν := νF) rfl (mkC t),
        (spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).localAmp_X (ν := νT) rfl (mkC t),
        hcardF, hcardT, hsumF, hsumT]
      have hphF : (spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).phase νF = α := rfl
      have hphT : (spiderPairDiagram .X p₁ q₁ p₂ q₂ k α β).phase νT = β := rfl
      rw [hphF, hphT]
      have hpow : ((Real.sqrt 2 : ℂ)⁻¹) ^ (p₁ + q₁ + k) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (p₂ + q₂ + k) =
          ((Real.sqrt 2 : ℂ)⁻¹) ^ (p₁ + p₂ + (q₁ + q₂)) * ((2 : ℂ)⁻¹) ^ k := by
        rw [← pow_add]
        have heq : p₁ + q₁ + k + (p₂ + q₂ + k) = p₁ + p₂ + (q₁ + q₂) + 2 * k := by omega
        rw [heq, pow_add, pow_mul, inv_sqrt_two_sq]
      have ht2 : ((-1 : ℂ) ^ (∑ r : Fin k, t r).val) * ((-1 : ℂ) ^ (∑ r : Fin k, t r).val) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hexp : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) =
          Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; push_cast; ring_nf
      rw [neg_one_pow_zmod2_add s₁, neg_one_pow_zmod2_add s₂, neg_one_pow_zmod2_add s₁ s₂]
      calc _ = (((Real.sqrt 2 : ℂ)⁻¹) ^ (p₁ + q₁ + k) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (p₂ + q₂ + k)) *
            ((1 + Complex.exp (Complex.I * (α : ℂ)) *
                ((-1 : ℂ) ^ s₁.val * (-1 : ℂ) ^ (∑ r : Fin k, t r).val)) *
             (1 + Complex.exp (Complex.I * (β : ℂ)) *
                ((-1 : ℂ) ^ s₂.val * (-1 : ℂ) ^ (∑ r : Fin k, t r).val))) := by ring
        _ = _ := by
          rw [hpow]
          congr 1
          calc _ = 1 + Complex.exp (Complex.I * (α : ℂ)) * (-1 : ℂ) ^ s₁.val *
                  (-1 : ℂ) ^ (∑ r : Fin k, t r).val +
                Complex.exp (Complex.I * (β : ℂ)) * (-1 : ℂ) ^ s₂.val *
                  (-1 : ℂ) ^ (∑ r : Fin k, t r).val +
                (Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (β : ℂ))) *
                  ((-1 : ℂ) ^ s₁.val * (-1 : ℂ) ^ s₂.val) *
                  ((-1 : ℂ) ^ (∑ r : Fin k, t r).val * (-1 : ℂ) ^ (∑ r : Fin k, t r).val) := by
                ring
            _ = _ := by rw [hexp, ht2, mul_one]
    simp_rw [hX]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, sum_neg_one_pow_fin hk, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hs12]
    have hcancel : ((2 : ℂ)⁻¹) ^ k * (2 : ℂ) ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    calc _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ (p₁ + p₂ + (q₁ + q₂)) * (((2 : ℂ)⁻¹) ^ k * (2 : ℂ) ^ k) *
          (1 + Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) *
            (-1 : ℂ) ^ (∑ i, x i + ∑ j, y j).val) := by ring
      _ = _ := by rw [hcancel, mul_one]

/-! ### 2. Rule `(cc)`: Colour change -/

/-- LHS of colour-change `(cc)`: a spider of colour `col` and phase `α` surrounded by `H`-gates
on all `p + q` legs. -/
@[expose]
def hSurroundedSpiderDiagram (col : SpiderColor) (p q : ℕ) (α : ℝ) : ZXDiagram.{0} p q where
  Node := Unit ⊕ (Fin p ⊕ Fin q)
  Wire := Bool × (Fin p ⊕ Fin q)
  adj ν w := match ν with
    | .inl () => w.1 = true
    | .inr b => w.2 = b
  decAdj ν w := by cases ν <;> infer_instance
  nodeType ν := match ν with
    | .inl () => col.toNodeType
    | .inr _ => .H
  phase ν := match ν with
    | .inl () => α
    | .inr _ => 0
  inputs := ⟨fun i ↦ (false, .inl i), fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj h).2⟩
  outputs := ⟨fun j ↦ (false, .inr j), fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj h).2⟩
  scalar := 1
  phase_H ν h := by cases ν with
    | inl _ => cases col <;> cases h
    | inr _ => rfl
  card_adj_H ν h := by
    cases ν with
    | inl _ => cases col <;> cases h
    | inr b =>
      have hcard : (Finset.univ.filter fun w : Bool × (Fin p ⊕ Fin q) ↦ w.2 = b).card =
          (Finset.univ : Finset Bool).card :=
        Finset.card_bij (fun w _ ↦ w.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun w₁ hw₁ w₂ hw₂ hEq ↦ Prod.ext hEq
            ((Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm))
          (fun t _ ↦ ⟨(t, b), by simp, rfl⟩)
      exact hcard.trans (by decide)
  wire_endpoints w := by
    classical
    rcases w with ⟨t, b⟩
    cases t with
    | false =>
      have hcard : (Finset.univ.filter fun ν : Unit ⊕ (Fin p ⊕ Fin q) ↦
          match ν with | .inl () => false = true | .inr b' => b = b').card = 1 :=
        Finset.card_eq_one.mpr ⟨Sum.inr b, by ext ν; cases ν <;> simp [eq_comm]⟩
      cases b with
      | inl i =>
        have hI : (false, Sum.inl i) ∈ Set.range
            (⟨fun i : Fin p ↦ (false, Sum.inl i), fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj h).2⟩ :
              Fin p ↪ Bool × (Fin p ⊕ Fin q)) := ⟨i, rfl⟩
        have hnotO : (false, Sum.inl i) ∉ Set.range
            (⟨fun j : Fin q ↦ (false, Sum.inr j), fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj h).2⟩ :
              Fin q ↪ Bool × (Fin p ⊕ Fin q)) := by
          rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Prod.mk.inj h).2.symm
        simpa [hI, hnotO] using hcard
      | inr j =>
        have hnotI : (false, Sum.inr j) ∉ Set.range
            (⟨fun i : Fin p ↦ (false, Sum.inl i), fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj h).2⟩ :
              Fin p ↪ Bool × (Fin p ⊕ Fin q)) := by
          rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Prod.mk.inj h).2
        have hO : (false, Sum.inr j) ∈ Set.range
            (⟨fun j : Fin q ↦ (false, Sum.inr j), fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj h).2⟩ :
              Fin q ↪ Bool × (Fin p ⊕ Fin q)) := ⟨j, rfl⟩
        simpa [hnotI, hO] using hcard
    | true =>
      have hcard : (Finset.univ.filter fun ν : Unit ⊕ (Fin p ⊕ Fin q) ↦
          match ν with | .inl () => true = true | .inr b' => b = b').card = 2 :=
        Finset.card_eq_two.mpr ⟨Sum.inl (), Sum.inr b, by simp, by
          ext ν; cases ν <;> simp [eq_comm]⟩
      have hnotI : (true, b) ∉ Set.range
          (⟨fun i : Fin p ↦ (false, Sum.inl i), fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj h).2⟩ :
            Fin p ↪ Bool × (Fin p ⊕ Fin q)) := by
        rintro ⟨_, h⟩; exact Bool.false_ne_true (Prod.mk.inj h).1
      have hnotO : (true, b) ∉ Set.range
          (⟨fun j : Fin q ↦ (false, Sum.inr j), fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj h).2⟩ :
            Fin q ↪ Bool × (Fin p ⊕ Fin q)) := by
        rintro ⟨_, h⟩; exact Bool.false_ne_true (Prod.mk.inj h).1
      simpa [hnotI, hnotO] using hcard

/-- Adjacency of each surrounding `H`-gate in `hSurroundedSpiderDiagram`. -/
theorem hSurroundedSpiderDiagram_adj_H (col : SpiderColor) (p q : ℕ) (α : ℝ)
    (b : Fin p ⊕ Fin q) (w : (hSurroundedSpiderDiagram col p q α).Wire) :
    (hSurroundedSpiderDiagram col p q α).adj (.inr b) w ↔ w = (false, b) ∨ w = (true, b) := by
  rcases w with ⟨t, b'⟩
  cases t <;> simp [hSurroundedSpiderDiagram, eq_comm]

/-- Exact semantics of colour-change `(cc)` for any colour `col`, `p`, `q`, and phase `α`. -/
theorem eval_hSurroundedSpiderDiagram (col : SpiderColor) (p q : ℕ) (α : ℝ) :
    (hSurroundedSpiderDiagram col p q α).eval = (spiderDiagram col.flip p q α).eval := by
  ext y x
  let bVal : (Fin p ⊕ Fin q) → ZMod 2 := Sum.elim x y
  let mkC (a : (Fin p ⊕ Fin q) → ZMod 2) : (hSurroundedSpiderDiagram col p q α).Wire → ZMod 2 :=
    fun w ↦ Bool.rec (bVal w.2) (a w.2) w.1
  let νC : (hSurroundedSpiderDiagram col p q α).Node := .inl ()
  have hIO_iff : ∀ c : (hSurroundedSpiderDiagram col p q α).Wire → ZMod 2,
      ((∀ i, c ((hSurroundedSpiderDiagram col p q α).inputs i) = x i) ∧
       (∀ j, c ((hSurroundedSpiderDiagram col p q α).outputs j) = y j)) ↔
        ∃ a : (Fin p ⊕ Fin q) → ZMod 2, c = mkC a := by
    intro c
    constructor
    · rintro ⟨hI, hO⟩
      refine ⟨fun b ↦ c (true, b), ?_⟩
      funext ⟨t, b⟩
      cases t with
      | false => cases b with | inl i => exact hI i | inr j => exact hO j
      | true => rfl
    · rintro ⟨a, rfl⟩
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_a : (hSurroundedSpiderDiagram col p q α).eval y x =
      ∑ a : (Fin p ⊕ Fin q) → ZMod 2,
        (hSurroundedSpiderDiagram col p q α).localAmp νC (mkC a) *
          ∏ b : Fin p ⊕ Fin q, ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (bVal b * a b).val) := by
    rw [eval_apply]
    have hsc : (hSurroundedSpiderDiagram col p q α).scalar = 1 := rfl
    rw [hsc, one_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun c _ ↦ fun b ↦ c (true, b))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
        obtain ⟨a₁, rfl⟩ := (hIO_iff c₁).mp (Finset.mem_filter.mp hc₁).2
        obtain ⟨a₂, rfl⟩ := (hIO_iff c₂).mp (Finset.mem_filter.mp hc₂).2
        have ha : a₁ = a₂ := hEq
        rw [ha])
      (fun a _ ↦ ⟨mkC a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hIO_iff _).mpr ⟨a, rfl⟩⟩, rfl⟩)
      (fun c hc ↦ by
        obtain ⟨a, rfl⟩ := (hIO_iff c).mp (Finset.mem_filter.mp hc).2
        have hsplit : (∏ ν : (hSurroundedSpiderDiagram col p q α).Node,
            (hSurroundedSpiderDiagram col p q α).localAmp ν (mkC a)) =
            (hSurroundedSpiderDiagram col p q α).localAmp νC (mkC a) *
              ∏ b : Fin p ⊕ Fin q,
                (hSurroundedSpiderDiagram col p q α).localAmp (.inr b) (mkC a) := by
          exact (Fintype.prod_sum_type fun ν : Unit ⊕ (Fin p ⊕ Fin q) ↦
            (hSurroundedSpiderDiagram col p q α).localAmp ν (mkC a)).trans
            (by rw [Fintype.prod_unique])
        rw [hsplit]
        congr 1
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        let νH : (hSurroundedSpiderDiagram col p q α).Node := .inr b
        let wF : (hSurroundedSpiderDiagram col p q α).Wire := (false, b)
        let wT : (hSurroundedSpiderDiagram col p q α).Wire := (true, b)
        have hpair : (hSurroundedSpiderDiagram col p q α).adjWires νH = {wF, wT} := by
          ext w
          rw [mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
          rcases w with ⟨t, b'⟩
          cases t <;> simp [hSurroundedSpiderDiagram, νH, wF, wT, eq_comm]
        have hne : wF ≠ wT := fun h ↦ Bool.false_ne_true (Prod.mk.inj h).1
        exact (hSurroundedSpiderDiagram col p q α).localAmp_H_pair (h := νH) rfl hne hpair (mkC a))
  rw [hsum_a]
  have hprod_factor : ∀ a : (Fin p ⊕ Fin q) → ZMod 2,
      (∏ b : Fin p ⊕ Fin q, ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (bVal b * a b).val)) =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) * ∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ (bVal b * a b).val := by
    intro a
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  simp_rw [hprod_factor]
  cases col with
  | Z =>
    rw [SpiderColor.flip_Z, spiderDiagram_X, eval_xSpiderDiagram]
    have hZ : ∀ a : (Fin p ⊕ Fin q) → ZMod 2,
        (hSurroundedSpiderDiagram .Z p q α).localAmp νC (mkC a) =
          (if a = fun _ ↦ 0 then (1 : ℂ) else 0) +
          Complex.exp (Complex.I * (α : ℂ)) * (if a = fun _ ↦ 1 then (1 : ℂ) else 0) := by
      intro a
      rw [(hSurroundedSpiderDiagram .Z p q α).localAmp_Z (ν := νC) rfl (mkC a)]
      have h0 : (∀ w ∈ (hSurroundedSpiderDiagram .Z p q α).adjWires νC, mkC a w = 0) ↔
          a = fun _ ↦ 0 := by
        constructor
        · intro h; funext b
          exact h (true, b) ((mem_adjWires_iff _ _ _).mpr rfl)
        · rintro rfl ⟨t, b⟩ hw
          have ht : t = true := (mem_adjWires_iff _ _ _).mp hw
          subst ht; rfl
      have h1 : (∀ w ∈ (hSurroundedSpiderDiagram .Z p q α).adjWires νC, mkC a w = 1) ↔
          a = fun _ ↦ 1 := by
        constructor
        · intro h; funext b
          exact h (true, b) ((mem_adjWires_iff _ _ _).mpr rfl)
        · rintro rfl ⟨t, b⟩ hw
          have ht : t = true := (mem_adjWires_iff _ _ _).mp hw
          subst ht; rfl
      have hph : (hSurroundedSpiderDiagram .Z p q α).phase νC = α := rfl
      rw [hph, ite_congr (propext h0) (fun _ ↦ rfl) (fun _ ↦ rfl),
        ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    simp_rw [hZ, add_mul, Finset.sum_add_distrib]
    have h0term : (∑ a : (Fin p ⊕ Fin q) → ZMod 2,
        (if a = fun _ ↦ 0 then (1 : ℂ) else 0) *
          (((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) *
            ∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ (bVal b * a b).val)) =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) := by
      rw [Fintype.sum_eq_single (fun _ ↦ (0 : ZMod 2))]
      · simp
      · intro a ha; simp [ha]
    have h1term : (∑ a : (Fin p ⊕ Fin q) → ZMod 2,
        Complex.exp (Complex.I * (α : ℂ)) * (if a = fun _ ↦ 1 then (1 : ℂ) else 0) *
          (((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) *
            ∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ (bVal b * a b).val)) =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) *
          (Complex.exp (Complex.I * (α : ℂ)) * (-1 : ℂ) ^ (∑ i, x i + ∑ j, y j).val) := by
      rw [Fintype.sum_eq_single (fun _ ↦ (1 : ZMod 2))]
      · simp only [↓reduceIte, mul_one]
        have hprod : (∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ (bVal b).val) =
            (-1 : ℂ) ^ (∑ i : Fin p, x i + ∑ j : Fin q, y j).val := by
          rw [← neg_one_pow_zmod2_sum]
          congr 2; rw [Fintype.sum_sum_type]; rfl
        rw [hprod]; ring
      · intro a ha; simp [ha]
    rw [h0term, h1term]; ring
  | X =>
    rw [SpiderColor.flip_X, spiderDiagram_Z, eval_zSpiderDiagram]
    have hadj : (hSurroundedSpiderDiagram .X p q α).adjWires νC =
        Finset.univ.map (⟨fun b ↦ (true, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ :
          Fin p ⊕ Fin q ↪ (hSurroundedSpiderDiagram .X p q α).Wire) := by
      ext w
      rw [mem_adjWires_iff, Finset.mem_map]
      rcases w with ⟨t, b⟩
      cases t with
      | false =>
        constructor
        · intro h; exact (Bool.false_ne_true h).elim
        · rintro ⟨_, _, h⟩; exact (Bool.false_ne_true (Prod.mk.inj h).1.symm).elim
      | true =>
        constructor
        · intro _; exact ⟨b, Finset.mem_univ _, rfl⟩
        · intro _; rfl
    have hcard : ((hSurroundedSpiderDiagram .X p q α).adjWires νC).card = p + q := by
      rw [hadj, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
    have hX : ∀ a : (Fin p ⊕ Fin q) → ZMod 2,
        (hSurroundedSpiderDiagram .X p q α).localAmp νC (mkC a) =
          ((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) *
            (1 + Complex.exp (Complex.I * (α : ℂ)) *
              ∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ (a b).val) := by
      intro a
      rw [(hSurroundedSpiderDiagram .X p q α).localAmp_X (ν := νC) rfl (mkC a), hcard]
      have hph : (hSurroundedSpiderDiagram .X p q α).phase νC = α := rfl
      rw [hph, hadj, Finset.sum_map]
      simp only [neg_one_pow_zmod2_sum]
      rfl
    simp_rw [hX]
    have hpow : ((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) =
        ((2 : ℂ)⁻¹) ^ (p + q) := by
      rw [← pow_add, ← two_mul, pow_mul, inv_sqrt_two_sq]
    have hterm : ∀ a : (Fin p ⊕ Fin q) → ZMod 2,
        (((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) *
          (1 + Complex.exp (Complex.I * (α : ℂ)) *
            ∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ (a b).val)) *
        (((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) *
          ∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ (bVal b * a b).val) =
        ((2 : ℂ)⁻¹) ^ (p + q) * (∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ (bVal b * a b).val) +
        ((2 : ℂ)⁻¹) ^ (p + q) * Complex.exp (Complex.I * (α : ℂ)) *
          (∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ ((bVal b + 1) * a b).val) := by
      intro a
      have hmerge : (∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ (a b).val) *
          (∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ (bVal b * a b).val) =
          ∏ b : Fin p ⊕ Fin q, (-1 : ℂ) ^ ((bVal b + 1) * a b).val := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [← neg_one_pow_zmod2_add]; congr 2; ring
      calc _ = (((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (p + q)) *
            ((∏ b, (-1 : ℂ) ^ (bVal b * a b).val) +
              Complex.exp (Complex.I * (α : ℂ)) *
                ((∏ b, (-1 : ℂ) ^ (a b).val) * (∏ b, (-1 : ℂ) ^ (bVal b * a b).val))) := by ring
        _ = _ := by rw [hpow, hmerge]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_prod_neg_one_pow]
    have hcardS : Fintype.card (Fin p ⊕ Fin q) = p + q := by simp
    rw [hcardS]
    have hcancel : ((2 : ℂ)⁻¹) ^ (p + q) * (2 : ℂ) ^ (p + q) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    have hcancel2 : ((2 : ℂ)⁻¹) ^ (p + q) * Complex.exp (Complex.I * (α : ℂ)) * (2 : ℂ) ^ (p + q) =
        Complex.exp (Complex.I * (α : ℂ)) := by
      calc _ = (((2 : ℂ)⁻¹) ^ (p + q) * (2 : ℂ) ^ (p + q)) *
            Complex.exp (Complex.I * (α : ℂ)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    have hb0 : (∀ b : Fin p ⊕ Fin q, bVal b = 0) ↔ (∀ i, x i = 0) ∧ (∀ j, y j = 0) := by
      constructor
      · intro h; exact ⟨fun i ↦ h (.inl i), fun j ↦ h (.inr j)⟩
      · rintro ⟨hx, hy⟩ b; cases b with | inl i => exact hx i | inr j => exact hy j
    have hb1 : (∀ b : Fin p ⊕ Fin q, bVal b + 1 = 0) ↔ (∀ i, x i = 1) ∧ (∀ j, y j = 1) := by
      have h1 : ∀ z : ZMod 2, z + 1 = 0 ↔ z = 1 := fun z ↦ by
        rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide
      simp_rw [h1]
      constructor
      · intro h; exact ⟨fun i ↦ h (.inl i), fun j ↦ h (.inr j)⟩
      · rintro ⟨hx, hy⟩ b; cases b with | inl i => exact hx i | inr j => exact hy j
    rw [ite_congr (propext hb0) (fun _ ↦ rfl) (fun _ ↦ rfl),
      ite_congr (propext hb1) (fun _ ↦ rfl) (fun _ ↦ rfl),
      mul_ite, mul_zero, mul_ite, mul_zero, hcancel, hcancel2]
    split_ifs <;> simp

end ZXDiagram

end Papers.arxiv_2603_09580
