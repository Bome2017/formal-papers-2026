module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Constrained Nonnegative
   Gram Feasibility is $\exists\mathbb{R}$-Complete", arXiv:2603.19976,
   https://arxiv.org/abs/2603.19976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19976.NormalFormBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness and Completeness for $\exists\mathbb{R} \le_m^p \textsc{ETR-AMI}$

Proofs of forward soundness (`reduceETRToETRAMI_sound`), backward completeness
(`reduceETRToETRAMI_complete`), and satisfiability equivalence
(`reduceETRToETRAMI_isSatisfiable_iff`) for the normal-form compiler `reduceETRToETRAMI`.

## Main declarations

- `reduceETRToETRAMI_sound`
- `reduceETRToETRAMI_complete`
- `reduceETRToETRAMI_isSatisfiable_iff`

## Source correspondence

- `02_background.tex` (Subsection 2.2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

open Computability

namespace RawBuilder

/-! ### Forward Soundness (`ETRInstance.IsSatisfiable → (reduceETRToETRAMI E).IsSatisfiable`) -/

lemma compileMonomial_forward {m : ℕ} (t : PolyMonomial m) {b : RawBuilder} (hb : b.IsBounded)
    {x : Fin m → ℝ} {y : ℕ → ℝ} (hy : b.IsValidModel y) (hy0 : y 0 = 1) (hy1 : y 1 = 0)
    (hvars : ∀ v : Fin m, y (2 + v.val) - y (2 + m + v.val) = x v)
    (hvars_lt : 2 + 2 * m ≤ b.nextVar) :
    let r := b.compileMonomial t
    ∃ y' : ℕ → ℝ, r.2.IsBounded ∧ r.2.IsValidModel y' ∧
      (∀ u < b.nextVar, y' u = y u) ∧
      y' r.1.1 - y' r.1.2 = t.eval x ∧
      r.1.1 < r.2.nextVar ∧ r.1.2 < r.2.nextVar ∧ b.nextVar ≤ r.2.nextVar := by
  have hfold : ∀ (vs : List (Fin m)) (acc : (ℕ × ℕ) × RawBuilder),
      acc.2.IsBounded →
      acc.1.1 < acc.2.nextVar ∧ acc.1.2 < acc.2.nextVar →
      b.nextVar ≤ acc.2.nextVar →
      ∀ y₀ : ℕ → ℝ, acc.2.IsValidModel y₀ →
        (∀ u < b.nextVar, y₀ u = y u) →
        let rf := vs.foldl
          (fun (a : (ℕ × ℕ) × RawBuilder) (v : Fin m) ↦
            mulPair a.2 a.1 (2 + v.val, 2 + m + v.val)) acc
        ∃ y₁ : ℕ → ℝ, rf.2.IsBounded ∧ rf.2.IsValidModel y₁ ∧
          (∀ u < b.nextVar, y₁ u = y u) ∧
          y₁ rf.1.1 - y₁ rf.1.2 = (y₀ acc.1.1 - y₀ acc.1.2) * (vs.map x).prod ∧
          rf.1.1 < rf.2.nextVar ∧ rf.1.2 < rf.2.nextVar ∧ acc.2.nextVar ≤ rf.2.nextVar := by
    intro vs
    induction vs with
    | nil =>
      intro acc hacc_b hacc_p _ y₀ hy₀ hframe₀
      refine ⟨y₀, hacc_b, hy₀, hframe₀, by simp, hacc_p.1, hacc_p.2, le_rfl⟩
    | cons v vs ih =>
      intro acc hacc_b hacc_p hacc_m y₀ hy₀ hframe₀
      have hv_lt : (2 + v.val, 2 + m + v.val).1 < acc.2.nextVar ∧
          (2 + v.val, 2 + m + v.val).2 < acc.2.nextVar := ⟨by omega, by omega⟩
      rcases mulPair_spec hacc_b hacc_p hv_lt hy₀ with
        ⟨y₁, hb₁, hy₁, hframe₁, hval₁, hlt₁₁, hlt₁₂, hle₁⟩
      have hframe₁_b : ∀ u < b.nextVar, y₁ u = y u := fun u hu ↦ by
        rw [hframe₁ u (lt_of_lt_of_le hu hacc_m), hframe₀ u hu]
      rcases ih (mulPair acc.2 acc.1 (2 + v.val, 2 + m + v.val)) hb₁ ⟨hlt₁₁, hlt₁₂⟩
        (le_trans hacc_m hle₁) y₁ hy₁ hframe₁_b with
        ⟨y₂, hb₂, hy₂, hframe₂, hval₂, hlt₂₁, hlt₂₂, hle₂⟩
      refine ⟨y₂, hb₂, hy₂, hframe₂, ?_, hlt₂₁, hlt₂₂, le_trans hle₁ hle₂⟩
      have hv1 : y₀ (2 + v.val) = y (2 + v.val) := hframe₀ _ (by omega)
      have hv2 : y₀ (2 + m + v.val) = y (2 + m + v.val) := hframe₀ _ (by omega)
      dsimp only [List.foldl_cons]
      rw [hval₂, hval₁, hv1, hv2, hvars v, List.map_cons, List.prod_cons]
      ring
  have h01 : (0 : ℕ) < b.nextVar ∧ (1 : ℕ) < b.nextVar := ⟨by omega, by omega⟩
  rcases hfold t.vars ((0, 1), b) hb h01 le_rfl y hy (fun _ _ ↦ rfl) with
    ⟨y₁, hb₁, hy₁, hframe₁, hval₁, hlt₁₁, hlt₁₂, hle₁⟩
  have hy₁0 : y₁ 0 = 1 := by rw [hframe₁ 0 (by omega), hy0]
  have hy₁1 : y₁ 1 = 0 := by rw [hframe₁ 1 (by omega), hy1]
  rcases scalePair_spec t.coeff hb₁ ⟨hlt₁₁, hlt₁₂⟩ hy₁ hy₁0 hy₁1 with
    ⟨y₂, hb₂, hy₂, hframe₂, hval₂, hlt₂₁, hlt₂₂, hle₂⟩
  refine ⟨y₂, hb₂, hy₂, ?_, ?_, hlt₂₁, hlt₂₂, le_trans hle₁ hle₂⟩
  · intro u hu
    rw [hframe₂ u (lt_of_lt_of_le hu hle₁), hframe₁ u hu]
  · rw [compileMonomial_def, PolyMonomial.eval_def]
    dsimp only
    rw [hval₂, hval₁, hy0, hy1]
    ring

lemma compilePolyExpr_forward {m : ℕ} (p : PolyExpr m) {b : RawBuilder} (hb : b.IsBounded)
    {x : Fin m → ℝ} {y : ℕ → ℝ} (hy : b.IsValidModel y) (hy0 : y 0 = 1) (hy1 : y 1 = 0)
    (hvars : ∀ v : Fin m, y (2 + v.val) - y (2 + m + v.val) = x v)
    (hvars_lt : 2 + 2 * m ≤ b.nextVar) :
    let r := b.compilePolyExpr p
    ∃ y' : ℕ → ℝ, r.2.IsBounded ∧ r.2.IsValidModel y' ∧
      (∀ u < b.nextVar, y' u = y u) ∧
      y' r.1.1 - y' r.1.2 = PolyExpr.eval x p ∧
      r.1.1 < r.2.nextVar ∧ r.1.2 < r.2.nextVar ∧ b.nextVar ≤ r.2.nextVar := by
  have hfold : ∀ (ts : PolyExpr m) (acc : (ℕ × ℕ) × RawBuilder),
      acc.2.IsBounded →
      acc.1.1 < acc.2.nextVar ∧ acc.1.2 < acc.2.nextVar →
      b.nextVar ≤ acc.2.nextVar →
      ∀ y₀ : ℕ → ℝ, acc.2.IsValidModel y₀ →
        (∀ u < b.nextVar, y₀ u = y u) →
        let rf := ts.foldl
          (fun (a : (ℕ × ℕ) × RawBuilder) (t : PolyMonomial m) ↦
            let rt := compileMonomial a.2 t
            addPair rt.2 a.1 rt.1) acc
        ∃ y₁ : ℕ → ℝ, rf.2.IsBounded ∧ rf.2.IsValidModel y₁ ∧
          (∀ u < b.nextVar, y₁ u = y u) ∧
          y₁ rf.1.1 - y₁ rf.1.2 = (y₀ acc.1.1 - y₀ acc.1.2) + PolyExpr.eval x ts ∧
          rf.1.1 < rf.2.nextVar ∧ rf.1.2 < rf.2.nextVar ∧ acc.2.nextVar ≤ rf.2.nextVar := by
    intro ts
    induction ts with
    | nil =>
      intro acc hacc_b hacc_p _ y₀ hy₀ hframe₀
      refine ⟨y₀, hacc_b, hy₀, hframe₀, by simp, hacc_p.1, hacc_p.2, le_rfl⟩
    | cons t ts ih =>
      intro acc hacc_b hacc_p hacc_m y₀ hy₀ hframe₀
      have hy₀0 : y₀ 0 = 1 := by rw [hframe₀ 0 (by omega), hy0]
      have hy₀1 : y₀ 1 = 0 := by rw [hframe₀ 1 (by omega), hy1]
      have hvars₀ : ∀ v : Fin m, y₀ (2 + v.val) - y₀ (2 + m + v.val) = x v := fun v ↦ by
        rw [hframe₀ _ (by omega), hframe₀ _ (by omega), hvars v]
      rcases compileMonomial_forward t hacc_b hy₀ hy₀0 hy₀1 hvars₀ (le_trans hvars_lt hacc_m) with
        ⟨y₁, hb₁, hy₁, hframe₁, hval₁, hlt₁₁, hlt₁₂, hle₁⟩
      have hacc_p₁ : acc.1.1 < (compileMonomial acc.2 t).2.nextVar ∧
          acc.1.2 < (compileMonomial acc.2 t).2.nextVar :=
        ⟨lt_of_lt_of_le hacc_p.1 hle₁, lt_of_lt_of_le hacc_p.2 hle₁⟩
      rcases addPair_spec hb₁ hacc_p₁ ⟨hlt₁₁, hlt₁₂⟩ hy₁ with
        ⟨y₂, hb₂, hy₂, hframe₂, hval₂, hlt₂₁, hlt₂₂, hle₂⟩
      have hframe₂_b : ∀ u < b.nextVar, y₂ u = y u := fun u hu ↦ by
        have hu₁ : u < acc.2.nextVar := lt_of_lt_of_le hu hacc_m
        rw [hframe₂ u (lt_of_lt_of_le hu₁ hle₁), hframe₁ u hu₁, hframe₀ u hu]
      let nextAcc := addPair (compileMonomial acc.2 t).2 acc.1 (compileMonomial acc.2 t).1
      rcases ih nextAcc hb₂ ⟨hlt₂₁, hlt₂₂⟩ (le_trans hacc_m (le_trans hle₁ hle₂))
        y₂ hy₂ hframe₂_b with ⟨y₃, hb₃, hy₃, hframe₃, hval₃, hlt₃₁, hlt₃₂, hle₃⟩
      refine ⟨y₃, hb₃, hy₃, hframe₃, ?_, hlt₃₁, hlt₃₂, le_trans hle₁ (le_trans hle₂ hle₃)⟩
      have hy₁_acc : y₁ acc.1.1 - y₁ acc.1.2 = y₀ acc.1.1 - y₀ acc.1.2 := by
        rw [hframe₁ _ hacc_p.1, hframe₁ _ hacc_p.2]
      dsimp only [List.foldl_cons]
      rw [hval₃, hval₂, hval₁, hy₁_acc, PolyExpr.eval_cons]
      ring
  have h11 : (1 : ℕ) < b.nextVar ∧ (1 : ℕ) < b.nextVar := ⟨by omega, by omega⟩
  rcases hfold p ((1, 1), b) hb h11 le_rfl y hy (fun _ _ ↦ rfl) with
    ⟨y₁, hb₁, hy₁, hframe₁, hval₁, hlt₁₁, hlt₁₂, hle₁⟩
  refine ⟨y₁, hb₁, hy₁, hframe₁, ?_, hlt₁₁, hlt₁₂, hle₁⟩
  rw [compilePolyExpr_def]
  rw [hval₁]
  ring

lemma compileEq_forward {m : ℕ} (p : PolyExpr m) {b : RawBuilder} (hb : b.IsBounded)
    {x : Fin m → ℝ} (hp : PolyExpr.eval x p = 0) {y : ℕ → ℝ} (hy : b.IsValidModel y)
    (hy0 : y 0 = 1) (hy1 : y 1 = 0)
    (hvars : ∀ v : Fin m, y (2 + v.val) - y (2 + m + v.val) = x v)
    (hvars_lt : 2 + 2 * m ≤ b.nextVar) :
    ∃ y' : ℕ → ℝ, (b.compileEq p).IsBounded ∧ (b.compileEq p).IsValidModel y' ∧
      (∀ u < b.nextVar, y' u = y u) ∧ b.nextVar ≤ (b.compileEq p).nextVar := by
  rcases compilePolyExpr_forward p hb hy hy0 hy1 hvars hvars_lt with
    ⟨y₁, hb₁, hy₁, hframe₁, hval₁, hlt₁₁, hlt₁₂, hle₁⟩
  have h1_lt : 1 < (b.compilePolyExpr p).2.nextVar := by have := hb₁.1; omega
  have hcb : (RawAMIConstraint.add (b.compilePolyExpr p).1.1 (b.compilePolyExpr p).1.2 1).BoundedBy
      (b.compilePolyExpr p).2.nextVar := ⟨hlt₁₁, hlt₁₂, h1_lt⟩
  refine ⟨y₁, push_isBounded hb₁ hcb, ⟨hy₁.1, ?_⟩, hframe₁, hle₁⟩
  intro c hc
  simp only [compileEq_def, push_def, List.mem_cons] at hc
  rcases hc with rfl | hmem
  · simp only [RawAMIConstraint.satisfies_def]
    have hy₁1 : y₁ 1 = 0 := by rw [hframe₁ 1 (by omega), hy1]
    linarith
  · exact hy₁.2 c hmem

lemma compileGe_forward {m : ℕ} (q : PolyExpr m) {b : RawBuilder} (hb : b.IsBounded)
    {x : Fin m → ℝ} (hq : 0 ≤ PolyExpr.eval x q) {y : ℕ → ℝ} (hy : b.IsValidModel y)
    (hy0 : y 0 = 1) (hy1 : y 1 = 0)
    (hvars : ∀ v : Fin m, y (2 + v.val) - y (2 + m + v.val) = x v)
    (hvars_lt : 2 + 2 * m ≤ b.nextVar) :
    ∃ y' : ℕ → ℝ, (b.compileGe q).IsBounded ∧ (b.compileGe q).IsValidModel y' ∧
      (∀ u < b.nextVar, y' u = y u) ∧ b.nextVar ≤ (b.compileGe q).nextVar := by
  rcases compilePolyExpr_forward q hb hy hy0 hy1 hvars hvars_lt with
    ⟨y₁, hb₁, hy₁, hframe₁, hval₁, hlt₁₁, hlt₁₂, hle₁⟩
  rcases freshSlack_extends hb₁ hy₁ hq with ⟨y₂, hy₂, hframe₂, hval₂, hlt₂, hle₂⟩
  have hb₂ := freshSlack_isBounded hb₁
  have hcb : (RawAMIConstraint.add (b.compilePolyExpr q).1.1 (b.compilePolyExpr q).1.2
      (b.compilePolyExpr q).2.freshSlack.1).BoundedBy
      (b.compilePolyExpr q).2.freshSlack.2.nextVar :=
    ⟨lt_of_lt_of_le hlt₁₁ hle₂, lt_of_lt_of_le hlt₁₂ hle₂, hlt₂⟩
  refine ⟨y₂, push_isBounded hb₂ hcb, ⟨hy₂.1, ?_⟩, ?_, le_trans hle₁ hle₂⟩
  · intro c hc
    simp only [compileGe_def, push_def, List.mem_cons] at hc
    rcases hc with rfl | hmem
    · simp only [RawAMIConstraint.satisfies_def]
      rw [hframe₂ _ hlt₁₁, hframe₂ _ hlt₁₂, hval₂]
      linarith
    · exact hy₂.2 c hmem
  · intro u hu
    rw [hframe₂ u (lt_of_lt_of_le hu hle₁), hframe₁ u hu]

/-! ### Backward Evaluation (`(reduceETRToETRAMI E).IsSatisfiable → E.IsSatisfiable`) -/

lemma bitsConst_eval (bs : List Bool) (b : RawBuilder) {y : ℕ → ℝ}
    (hy : ∀ c ∈ (bitsConst bs b).2.constraints, c.Satisfies y) (hy0 : y 0 = 1) (hy1 : y 1 = 0) :
    y (bitsConst bs b).1 = (natOfBits bs : ℝ) ∧
      ∀ c ∈ b.constraints, c.Satisfies y := by
  induction bs generalizing b with
  | nil =>
    rw [bitsConst_nil] at hy ⊢
    exact ⟨by simpa using hy1, hy⟩
  | cons bit bs ih =>
    rw [bitsConst_cons] at hy ⊢
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, freshAdd_def, List.mem_cons] at hy ⊢
      have hdbl : y (bitsConst bs b).2.nextVar = y (bitsConst bs b).1 + y (bitsConst bs b).1 :=
        hy _ (Or.inl rfl)
      rcases ih b (fun c hc ↦ hy c (Or.inr hc)) with ⟨hbs, hrest⟩
      refine ⟨?_, hrest⟩
      rw [hdbl, hbs, natOfBits_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · simp only [↓reduceIte, freshAdd_def, List.mem_cons] at hy ⊢
      have hadd1 : y ((bitsConst bs b).2.nextVar + 1) = y (bitsConst bs b).2.nextVar + y 0 :=
        hy _ (Or.inl rfl)
      have hdbl : y (bitsConst bs b).2.nextVar = y (bitsConst bs b).1 + y (bitsConst bs b).1 :=
        hy _ (Or.inr (Or.inl rfl))
      rcases ih b (fun c hc ↦ hy c (Or.inr (Or.inr hc))) with ⟨hbs, hrest⟩
      refine ⟨?_, hrest⟩
      rw [hadd1, hdbl, hbs, hy0, natOfBits_cons]
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      ring

lemma natConst_eval (k : ℕ) (b : RawBuilder) {y : ℕ → ℝ}
    (hy : ∀ c ∈ (natConst k b).2.constraints, c.Satisfies y) (hy0 : y 0 = 1) (hy1 : y 1 = 0) :
    y (natConst k b).1 = (k : ℝ) ∧
      ∀ c ∈ b.constraints, c.Satisfies y := by
  simpa [natConst_def] using bitsConst_eval (encodeBinaryNat k) b hy hy0 hy1

lemma addPair_eval (b : RawBuilder) (p₁ p₂ : ℕ × ℕ) {y : ℕ → ℝ}
    (hy : ∀ c ∈ (b.addPair p₁ p₂).2.constraints, c.Satisfies y) :
    y (b.addPair p₁ p₂).1.1 - y (b.addPair p₁ p₂).1.2 =
      (y p₁.1 - y p₁.2) + (y p₂.1 - y p₂.2) ∧
      ∀ c ∈ b.constraints, c.Satisfies y := by
  simp only [addPair_def, freshAdd_def] at hy ⊢
  simp only [List.mem_cons] at hy
  have h1 := hy _ (Or.inr (Or.inl rfl))
  have h2 := hy _ (Or.inl rfl)
  simp only [RawAMIConstraint.satisfies_def] at h1 h2
  refine ⟨by linarith, fun c hc ↦ hy c (Or.inr (Or.inr hc))⟩

lemma mulPair_eval (b : RawBuilder) (p₁ p₂ : ℕ × ℕ) {y : ℕ → ℝ}
    (hy : ∀ c ∈ (b.mulPair p₁ p₂).2.constraints, c.Satisfies y) :
    y (b.mulPair p₁ p₂).1.1 - y (b.mulPair p₁ p₂).1.2 =
      (y p₁.1 - y p₁.2) * (y p₂.1 - y p₂.2) ∧
      ∀ c ∈ b.constraints, c.Satisfies y := by
  simp only [mulPair_def, freshMul_def, freshAdd_def] at hy ⊢
  simp only [List.mem_cons] at hy
  have h1 : y b.nextVar = y p₁.1 * y p₂.1 :=
    hy _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have h2 : y (b.nextVar + 1) = y p₁.2 * y p₂.2 :=
    hy _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h3 : y (b.nextVar + 1 + 1) = y b.nextVar + y (b.nextVar + 1) :=
    hy _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h4 : y (b.nextVar + 1 + 1 + 1) = y p₁.1 * y p₂.2 :=
    hy _ (Or.inr (Or.inr (Or.inl rfl)))
  have h5 : y (b.nextVar + 1 + 1 + 1 + 1) = y p₁.2 * y p₂.1 :=
    hy _ (Or.inr (Or.inl rfl))
  have h6 : y (b.nextVar + 1 + 1 + 1 + 1 + 1) =
      y (b.nextVar + 1 + 1 + 1) + y (b.nextVar + 1 + 1 + 1 + 1) :=
    hy _ (Or.inl rfl)
  refine ⟨?_, fun c hc ↦ hy c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))))⟩
  rw [h6, h5, h4, h3, h2, h1]
  ring

lemma scalePair_eval (c : ℤ) (b : RawBuilder) (p : ℕ × ℕ) {y : ℕ → ℝ}
    (hy : ∀ cr ∈ (b.scalePair c p).2.constraints, cr.Satisfies y)
    (hy0 : y 0 = 1) (hy1 : y 1 = 0) :
    y (b.scalePair c p).1.1 - y (b.scalePair c p).1.2 = (c : ℝ) * (y p.1 - y p.2) ∧
      ∀ cr ∈ b.constraints, cr.Satisfies y := by
  simp only [scalePair_def, freshMul_def] at hy ⊢
  by_cases hc : c < 0
  · simp only [hc, ↓reduceIte, List.mem_cons] at hy ⊢
    have ha : y (natConst c.natAbs b).2.nextVar = y p.1 * y (natConst c.natAbs b).1 :=
      hy _ (Or.inr (Or.inl rfl))
    have hb : y ((natConst c.natAbs b).2.nextVar + 1) = y p.2 * y (natConst c.natAbs b).1 :=
      hy _ (Or.inl rfl)
    rcases natConst_eval c.natAbs b (fun cr hcr ↦ hy cr (Or.inr (Or.inr hcr))) hy0 hy1 with
      ⟨hk, hrest⟩
    have habs : ((c.natAbs : ℕ) : ℝ) = -(c : ℝ) := by
      have hZ : ((c.natAbs : ℕ) : ℤ) = -c := Int.ofNat_natAbs_of_nonpos (le_of_lt hc)
      rw [← Int.cast_natCast, hZ, Int.cast_neg]
    refine ⟨?_, hrest⟩
    rw [hb, ha, hk, habs]
    ring
  · simp only [hc, ↓reduceIte, List.mem_cons] at hy ⊢
    have ha : y (natConst c.natAbs b).2.nextVar = y p.1 * y (natConst c.natAbs b).1 :=
      hy _ (Or.inr (Or.inl rfl))
    have hb : y ((natConst c.natAbs b).2.nextVar + 1) = y p.2 * y (natConst c.natAbs b).1 :=
      hy _ (Or.inl rfl)
    rcases natConst_eval c.natAbs b (fun cr hcr ↦ hy cr (Or.inr (Or.inr hcr))) hy0 hy1 with
      ⟨hk, hrest⟩
    have habs : ((c.natAbs : ℕ) : ℝ) = (c : ℝ) := by
      have hZ : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg (not_lt.mp hc)
      rw [← Int.cast_natCast, hZ]
    refine ⟨?_, hrest⟩
    rw [ha, hb, hk, habs]
    ring

lemma compileMonomial_eval {m : ℕ} (b : RawBuilder) (t : PolyMonomial m) {y : ℕ → ℝ}
    (hy : ∀ cr ∈ (b.compileMonomial t).2.constraints, cr.Satisfies y)
    (hy0 : y 0 = 1) (hy1 : y 1 = 0) :
    let x : Fin m → ℝ := fun v ↦ y (2 + v.val) - y (2 + m + v.val)
    y (b.compileMonomial t).1.1 - y (b.compileMonomial t).1.2 = t.eval x ∧
      ∀ cr ∈ b.constraints, cr.Satisfies y := by
  rw [compileMonomial_def] at hy ⊢
  dsimp only at hy ⊢
  rcases scalePair_eval t.coeff _ _ hy hy0 hy1 with ⟨hscale, hfold_cs⟩
  have hfold : ∀ (vs : List (Fin m)) (acc : (ℕ × ℕ) × RawBuilder),
      (∀ cr ∈ (vs.foldl (fun (a : (ℕ × ℕ) × RawBuilder) (v : Fin m) ↦
        mulPair a.2 a.1 (2 + v.val, 2 + m + v.val)) acc).2.constraints, cr.Satisfies y) →
      let x : Fin m → ℝ := fun v ↦ y (2 + v.val) - y (2 + m + v.val)
      y (vs.foldl (fun (a : (ℕ × ℕ) × RawBuilder) (v : Fin m) ↦
        mulPair a.2 a.1 (2 + v.val, 2 + m + v.val)) acc).1.1 -
      y (vs.foldl (fun (a : (ℕ × ℕ) × RawBuilder) (v : Fin m) ↦
        mulPair a.2 a.1 (2 + v.val, 2 + m + v.val)) acc).1.2 =
        (y acc.1.1 - y acc.1.2) * (vs.map x).prod ∧
      ∀ cr ∈ acc.2.constraints, cr.Satisfies y := by
    intro vs
    induction vs with
    | nil => intro acc hacc; exact ⟨by simp, hacc⟩
    | cons v vs ih =>
      intro acc hacc
      rcases ih (mulPair acc.2 acc.1 (2 + v.val, 2 + m + v.val)) hacc with ⟨hrest, hmul_cs⟩
      rcases mulPair_eval acc.2 acc.1 (2 + v.val, 2 + m + v.val) hmul_cs with ⟨hmul, hacc_cs⟩
      refine ⟨?_, hacc_cs⟩
      dsimp only [List.foldl_cons] at hrest ⊢
      rw [hrest, hmul, List.map_cons, List.prod_cons]
      ring
  rcases hfold t.vars ((0, 1), b) hfold_cs with ⟨hprod, hb_cs⟩
  refine ⟨?_, hb_cs⟩
  rw [PolyMonomial.eval_def]
  rw [hscale, hprod, hy0, hy1]
  ring

lemma compilePolyExpr_eval {m : ℕ} (b : RawBuilder) (p : PolyExpr m) {y : ℕ → ℝ}
    (hy : ∀ cr ∈ (b.compilePolyExpr p).2.constraints, cr.Satisfies y)
    (hy0 : y 0 = 1) (hy1 : y 1 = 0) :
    let x : Fin m → ℝ := fun v ↦ y (2 + v.val) - y (2 + m + v.val)
    y (b.compilePolyExpr p).1.1 - y (b.compilePolyExpr p).1.2 = PolyExpr.eval x p ∧
      ∀ cr ∈ b.constraints, cr.Satisfies y := by
  rw [compilePolyExpr_def] at hy ⊢
  have hfold : ∀ (ts : PolyExpr m) (acc : (ℕ × ℕ) × RawBuilder),
      (∀ cr ∈ (ts.foldl (fun (a : (ℕ × ℕ) × RawBuilder) (t : PolyMonomial m) ↦
        let rt := compileMonomial a.2 t
        addPair rt.2 a.1 rt.1) acc).2.constraints, cr.Satisfies y) →
      let x : Fin m → ℝ := fun v ↦ y (2 + v.val) - y (2 + m + v.val)
      y (ts.foldl (fun (a : (ℕ × ℕ) × RawBuilder) (t : PolyMonomial m) ↦
        let rt := compileMonomial a.2 t
        addPair rt.2 a.1 rt.1) acc).1.1 -
      y (ts.foldl (fun (a : (ℕ × ℕ) × RawBuilder) (t : PolyMonomial m) ↦
        let rt := compileMonomial a.2 t
        addPair rt.2 a.1 rt.1) acc).1.2 =
        (y acc.1.1 - y acc.1.2) + PolyExpr.eval x ts ∧
      ∀ cr ∈ acc.2.constraints, cr.Satisfies y := by
    intro ts
    induction ts with
    | nil => intro acc hacc; exact ⟨by simp, hacc⟩
    | cons t ts ih =>
      intro acc hacc
      let nextAcc := addPair (compileMonomial acc.2 t).2 acc.1 (compileMonomial acc.2 t).1
      rcases ih nextAcc hacc with ⟨hrest, hadd_cs⟩
      rcases addPair_eval (compileMonomial acc.2 t).2 acc.1 (compileMonomial acc.2 t).1 hadd_cs with
        ⟨hadd, hmon_cs⟩
      rcases compileMonomial_eval acc.2 t hmon_cs hy0 hy1 with ⟨hmon, hacc_cs⟩
      refine ⟨?_, hacc_cs⟩
      dsimp only [List.foldl_cons] at hrest ⊢
      rw [hrest, hadd, hmon, PolyExpr.eval_cons]
      ring
  rcases hfold p ((1, 1), b) hy with ⟨hsum, hb_cs⟩
  refine ⟨?_, hb_cs⟩
  rw [hsum]
  ring

end RawBuilder

/-- **Soundness** of `reduceETRToETRAMI`: if `E : ETRInstance` is satisfiable, then
`reduceETRToETRAMI E` is satisfiable. -/
theorem reduceETRToETRAMI_sound {E : ETRInstance} (hE : E.IsSatisfiable) :
    (reduceETRToETRAMI E).IsSatisfiable := by
  rcases hE with ⟨x, heq, hge⟩
  let m := E.numVars
  let y₀ : ℕ → ℝ := fun k ↦
    if k = 0 then 1
    else if k = 1 then 0
    else if hk₁ : k - 2 < m then max (x ⟨k - 2, hk₁⟩) 0
    else if hk₂ : k - 2 - m < m then max (-x ⟨k - 2 - m, hk₂⟩) 0
    else 0
  have hy₀_valid : (RawBuilder.init m).IsValidModel y₀ := by
    refine ⟨?_, ?_⟩
    · intro k _
      dsimp only [y₀]
      split_ifs
      · norm_num
      · norm_num
      · exact le_max_right _ _
      · exact le_max_right _ _
      · norm_num
    · intro c hc
      simp only [RawBuilder.init_def, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        simp only [RawAMIConstraint.satisfies_def, y₀, ↓reduceIte, one_ne_zero, add_zero]
  have hy₀0 : y₀ 0 = 1 := rfl
  have hy₀1 : y₀ 1 = 0 := rfl
  have hvars₀ : ∀ v : Fin m, y₀ (2 + v.val) - y₀ (2 + m + v.val) = x v := by
    intro v
    have h1 : y₀ (2 + v.val) = max (x v) 0 := by
      have hn0 : 2 + v.val ≠ 0 := by omega
      have hn1 : 2 + v.val ≠ 1 := by omega
      have hlt : 2 + v.val - 2 < m := by omega
      simp only [y₀, hn0, hn1, ↓reduceIte, hlt, ↓reduceDIte]
      congr 2
      ext; dsimp; omega
    have h2 : y₀ (2 + m + v.val) = max (-x v) 0 := by
      have hn0 : 2 + m + v.val ≠ 0 := by omega
      have hn1 : 2 + m + v.val ≠ 1 := by omega
      have hnlt : ¬ (2 + m + v.val - 2 < m) := by omega
      have hlt : 2 + m + v.val - 2 - m < m := by omega
      simp only [y₀, hn0, hn1, hnlt, ↓reduceIte, ↓reduceDIte, hlt]
      congr 3
      ext; dsimp; omega
    rw [h1, h2]
    rcases le_total 0 (x v) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  have heq_fold : ∀ (ps : List (PolyExpr m)) (b : RawBuilder),
      (∀ p ∈ ps, PolyExpr.eval x p = 0) →
      b.IsBounded → 2 + 2 * m ≤ b.nextVar →
      ∀ y : ℕ → ℝ, b.IsValidModel y → y 0 = 1 → y 1 = 0 →
        (∀ v : Fin m, y (2 + v.val) - y (2 + m + v.val) = x v) →
      ∃ y' : ℕ → ℝ, (ps.foldl RawBuilder.compileEq b).IsBounded ∧
        (ps.foldl RawBuilder.compileEq b).IsValidModel y' ∧ y' 0 = 1 ∧ y' 1 = 0 ∧
        (∀ v : Fin m, y' (2 + v.val) - y' (2 + m + v.val) = x v) ∧
        b.nextVar ≤ (ps.foldl RawBuilder.compileEq b).nextVar := by
    intro ps
    induction ps with
    | nil =>
      intro b _ hb _ y hy h0 h1 hv
      exact ⟨y, hb, hy, h0, h1, hv, le_rfl⟩
    | cons p ps ih =>
      intro b hps hb hm y hy h0 h1 hv
      rcases RawBuilder.compileEq_forward p hb (hps p (List.Mem.head _)) hy h0 h1 hv hm with
        ⟨y₁, hb₁, hy₁, hframe₁, hle₁⟩
      have h0₁ : y₁ 0 = 1 := by rw [hframe₁ 0 (by omega), h0]
      have h1₁ : y₁ 1 = 0 := by rw [hframe₁ 1 (by omega), h1]
      have hv₁ : ∀ v : Fin m, y₁ (2 + v.val) - y₁ (2 + m + v.val) = x v := fun v ↦ by
        rw [hframe₁ _ (by omega), hframe₁ _ (by omega), hv v]
      rcases ih (b.compileEq p) (fun q hq ↦ hps q (List.Mem.tail _ hq)) hb₁ (le_trans hm hle₁)
        y₁ hy₁ h0₁ h1₁ hv₁ with ⟨y₂, hb₂, hy₂, h0₂, h1₂, hv₂, hle₂⟩
      exact ⟨y₂, hb₂, hy₂, h0₂, h1₂, hv₂, le_trans hle₁ hle₂⟩
  have hge_fold : ∀ (qs : List (PolyExpr m)) (b : RawBuilder),
      (∀ q ∈ qs, 0 ≤ PolyExpr.eval x q) →
      b.IsBounded → 2 + 2 * m ≤ b.nextVar →
      ∀ y : ℕ → ℝ, b.IsValidModel y → y 0 = 1 → y 1 = 0 →
        (∀ v : Fin m, y (2 + v.val) - y (2 + m + v.val) = x v) →
      ∃ y' : ℕ → ℝ, (qs.foldl RawBuilder.compileGe b).IsBounded ∧
        (qs.foldl RawBuilder.compileGe b).IsValidModel y' := by
    intro qs
    induction qs with
    | nil =>
      intro b _ hb _ y hy _ _ _
      exact ⟨y, hb, hy⟩
    | cons q qs ih =>
      intro b hqs hb hm y hy h0 h1 hv
      rcases RawBuilder.compileGe_forward q hb (hqs q (List.Mem.head _)) hy h0 h1 hv hm with
        ⟨y₁, hb₁, hy₁, hframe₁, hle₁⟩
      have h0₁ : y₁ 0 = 1 := by rw [hframe₁ 0 (by omega), h0]
      have h1₁ : y₁ 1 = 0 := by rw [hframe₁ 1 (by omega), h1]
      have hv₁ : ∀ v : Fin m, y₁ (2 + v.val) - y₁ (2 + m + v.val) = x v := fun v ↦ by
        rw [hframe₁ _ (by omega), hframe₁ _ (by omega), hv v]
      exact ih (b.compileGe q) (fun r hr ↦ hqs r (List.Mem.tail _ hr)) hb₁ (le_trans hm hle₁)
        y₁ hy₁ h0₁ h1₁ hv₁
  rcases heq_fold E.eqPolys (RawBuilder.init m) heq (RawBuilder.init_isBounded m)
    (by simp only [RawBuilder.init_def, le_rfl]) y₀ hy₀_valid hy₀0 hy₀1 hvars₀ with
    ⟨y₁, hb₁, hy₁, h0₁, h1₁, hv₁, hle₁⟩
  rcases hge_fold E.gePolys (E.eqPolys.foldl RawBuilder.compileEq (RawBuilder.init m)) hge
    hb₁ (by simp only [RawBuilder.init_def] at hle₁; exact hle₁) y₁ hy₁ h0₁ h1₁ hv₁ with
    ⟨yf, hbf, hyf⟩
  have hpos : 0 < (RawBuilder.compileETR E).nextVar := by
    have := (RawBuilder.compileETR_bounded E).1.1; omega
  simp only [reduceETRToETRAMI_def, RawBuilder.toETRAMIInstance_def, hpos, ↓reduceDIte]
  refine ⟨fun i ↦ yf i.val, fun i ↦ hyf.1 i.val i.isLt, ?_⟩
  intro c hc
  rw [List.mem_map] at hc
  rcases hc with ⟨rc, hrc, rfl⟩
  rw [List.mem_reverse] at hrc
  rw [RawAMIConstraint.satisfies_toETRAMI hpos (hbf.2 rc hrc)]
  have hcs := hyf.2 rc hrc
  have hb_rc : rc.BoundedBy (RawBuilder.compileETR E).nextVar := hbf.2 rc hrc
  cases rc with
  | one i =>
    simp only [RawAMIConstraint.boundedBy_def] at hb_rc
    simp only [RawAMIConstraint.satisfies_def] at hcs ⊢
    split_ifs
    exact hcs
  | add i j k =>
    simp only [RawAMIConstraint.boundedBy_def] at hb_rc
    simp only [RawAMIConstraint.satisfies_def] at hcs ⊢
    split_ifs <;> first | exact hcs | omega
  | mul i j k =>
    simp only [RawAMIConstraint.boundedBy_def] at hb_rc
    simp only [RawAMIConstraint.satisfies_def] at hcs ⊢
    split_ifs <;> first | exact hcs | omega

/-- **Completeness** of `reduceETRToETRAMI`: if `reduceETRToETRAMI E` is satisfiable, then
`E : ETRInstance` is satisfiable. -/
theorem reduceETRToETRAMI_complete {E : ETRInstance}
    (hI : (reduceETRToETRAMI E).IsSatisfiable) : E.IsSatisfiable := by
  rcases RawBuilder.compileETR_bounded E with ⟨hbf, _, _⟩
  have hpos : 0 < (RawBuilder.compileETR E).nextVar := by have := hbf.1; omega
  simp only [reduceETRToETRAMI_def, RawBuilder.toETRAMIInstance_def, hpos, ↓reduceDIte] at hI
  rcases hI with ⟨yFin, hy_nonneg, hy_sat⟩
  let y : ℕ → ℝ := fun k ↦ if hk : k < (RawBuilder.compileETR E).nextVar then yFin ⟨k, hk⟩ else 0
  have hy_cs : ∀ cr ∈ (RawBuilder.compileETR E).constraints, cr.Satisfies y := by
    intro cr hcr
    have hmem : cr.toETRAMI (RawBuilder.compileETR E).nextVar hpos ∈
        (RawBuilder.compileETR E).constraints.reverse.map
          (RawAMIConstraint.toETRAMI (RawBuilder.compileETR E).nextVar hpos) :=
      List.mem_map_of_mem (List.mem_reverse.mpr hcr)
    exact (RawAMIConstraint.satisfies_toETRAMI hpos (hbf.2 cr hcr) yFin).mp (hy_sat _ hmem)
  have hy_nn : ∀ k, 0 ≤ y k := fun k ↦ by
    dsimp only [y]
    split_ifs with hk
    · exact hy_nonneg ⟨k, hk⟩
    · exact le_rfl
  have hsub_bitsConst : ∀ (bs : List Bool) (b : RawBuilder),
      ∀ cr ∈ b.constraints, cr ∈ (RawBuilder.bitsConst bs b).2.constraints := by
    intro bs
    induction bs with
    | nil => intro b cr hcr; exact hcr
    | cons bit bs ih =>
      intro b cr hcr
      rw [RawBuilder.bitsConst_cons]
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte, RawBuilder.freshAdd_def]
        exact List.Mem.tail _ (ih b cr hcr)
      · simp only [↓reduceIte, RawBuilder.freshAdd_def]
        exact List.Mem.tail _ (List.Mem.tail _ (ih b cr hcr))
  have hsub_natConst : ∀ (k : ℕ) (b : RawBuilder),
      ∀ cr ∈ b.constraints, cr ∈ (RawBuilder.natConst k b).2.constraints :=
    fun k b cr hcr ↦ hsub_bitsConst (encodeBinaryNat k) b cr hcr
  have hsub_mulPair : ∀ (b : RawBuilder) (p₁ p₂ : ℕ × ℕ),
      ∀ cr ∈ b.constraints, cr ∈ (b.mulPair p₁ p₂).2.constraints := fun b p₁ p₂ cr hcr ↦ by
    simp only [RawBuilder.mulPair_def, RawBuilder.freshMul_def, RawBuilder.freshAdd_def]
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hcr)))))
  have hsub_poly : ∀ (b : RawBuilder) (p : PolyExpr E.numVars),
      ∀ cr ∈ b.constraints, cr ∈ (b.compilePolyExpr p).2.constraints := by
    intro b p
    rw [RawBuilder.compilePolyExpr_def]
    have hfold : ∀ (ts : PolyExpr E.numVars) (acc : (ℕ × ℕ) × RawBuilder),
        ∀ cr ∈ acc.2.constraints, cr ∈ (ts.foldl (fun (a : (ℕ × ℕ) × RawBuilder)
          (t : PolyMonomial E.numVars) ↦
          let rt := RawBuilder.compileMonomial a.2 t
          RawBuilder.addPair rt.2 a.1 rt.1) acc).2.constraints := by
      intro ts
      induction ts with
      | nil => intro acc cr hcr; exact hcr
      | cons t ts ih =>
        intro acc cr hcr
        have hm1 : cr ∈ (RawBuilder.compileMonomial acc.2 t).2.constraints := by
          have hf : ∀ (vs : List (Fin E.numVars)) (a : (ℕ × ℕ) × RawBuilder),
              ∀ c ∈ a.2.constraints, c ∈ (vs.foldl (fun (x : (ℕ × ℕ) × RawBuilder)
                (v : Fin E.numVars) ↦
                RawBuilder.mulPair x.2 x.1 (2 + v.val, 2 + E.numVars + v.val))
                a).2.constraints := by
            intro vs
            induction vs with
            | nil => intro a c hc; exact hc
            | cons v vs ihv =>
              intro a c hc
              exact ihv _ c (hsub_mulPair a.2 a.1 _ c hc)
          simp only [RawBuilder.compileMonomial_def, RawBuilder.scalePair_def,
            RawBuilder.freshMul_def]
          split_ifs
          · exact List.Mem.tail _ (List.Mem.tail _ (hsub_natConst _ _ cr (hf _ _ cr hcr)))
          · exact List.Mem.tail _ (List.Mem.tail _ (hsub_natConst _ _ cr (hf _ _ cr hcr)))
        have hm2 : cr ∈ (RawBuilder.addPair (RawBuilder.compileMonomial acc.2 t).2 acc.1
            (RawBuilder.compileMonomial acc.2 t).1).2.constraints := by
          simp only [RawBuilder.addPair_def, RawBuilder.freshAdd_def]
          exact List.Mem.tail _ (List.Mem.tail _ hm1)
        exact ih _ cr hm2
    exact hfold p ((1, 1), b)
  have hsub_ge : ∀ (qs : List (PolyExpr E.numVars)) (b : RawBuilder),
      ∀ cr ∈ b.constraints, cr ∈ (qs.foldl RawBuilder.compileGe b).constraints := by
    intro qs
    induction qs with
    | nil => intro b cr hcr; exact hcr
    | cons q qs ih =>
      intro b cr hcr
      have h1 : cr ∈ (b.compileGe q).constraints := by
        simp only [RawBuilder.compileGe_def, RawBuilder.push_def, RawBuilder.freshSlack_def]
        exact List.Mem.tail _ (hsub_poly b q cr hcr)
      exact ih (b.compileGe q) cr h1
  have hsub_eq : ∀ (ps : List (PolyExpr E.numVars)) (b : RawBuilder),
      ∀ cr ∈ b.constraints, cr ∈ (ps.foldl RawBuilder.compileEq b).constraints := by
    intro ps
    induction ps with
    | nil => intro b cr hcr; exact hcr
    | cons p ps ih =>
      intro b cr hcr
      have h1 : cr ∈ (b.compileEq p).constraints := by
        simp only [RawBuilder.compileEq_def, RawBuilder.push_def]
        exact List.Mem.tail _ (hsub_poly b p cr hcr)
      exact ih (b.compileEq p) cr h1
  have hinit_cs : ∀ cr ∈ (RawBuilder.init E.numVars).constraints, cr.Satisfies y := fun cr hcr ↦
    hy_cs cr (hsub_ge E.gePolys _ cr (hsub_eq E.eqPolys _ cr hcr))
  simp only [RawBuilder.init_def] at hinit_cs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hinit_cs
  have hc0 := hinit_cs _ (Or.inr rfl)
  have hc1 := hinit_cs _ (Or.inl rfl)
  simp only [RawAMIConstraint.satisfies_def] at hc0 hc1
  have hy0 : y 0 = 1 := hc0
  have hy1 : y 1 = 0 := by linarith
  have hge_fold : ∀ (qs : List (PolyExpr E.numVars)) (b : RawBuilder),
      (∀ cr ∈ (qs.foldl RawBuilder.compileGe b).constraints, cr.Satisfies y) →
      (∀ cr ∈ b.constraints, cr.Satisfies y) ∧
        (∀ q ∈ qs, 0 ≤ PolyExpr.eval (fun v ↦ y (2 + v.val) - y (2 + E.numVars + v.val)) q) := by
    intro qs
    induction qs with
    | nil => intro b hb; exact ⟨hb, fun _ hq ↦ by cases hq⟩
    | cons q qs ih =>
      intro b hqs
      rcases ih (b.compileGe q) hqs with ⟨hge1, hrest⟩
      simp only [RawBuilder.compileGe_def, RawBuilder.push_def, RawBuilder.freshSlack_def] at hge1
      simp only [List.mem_cons] at hge1
      have hadd := hge1 _ (Or.inl rfl)
      simp only [RawAMIConstraint.satisfies_def] at hadd
      rcases RawBuilder.compilePolyExpr_eval b q (fun cr hcr ↦ hge1 cr (Or.inr hcr)) hy0 hy1 with
        ⟨hev, hb_cs⟩
      refine ⟨hb_cs, fun r hr ↦ ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with hEq | hmem
      · subst hEq
        have hslack := hy_nn (b.compilePolyExpr r).2.nextVar
        linarith
      · exact hrest r hmem
  have heq_fold : ∀ (ps : List (PolyExpr E.numVars)) (b : RawBuilder),
      (∀ cr ∈ (ps.foldl RawBuilder.compileEq b).constraints, cr.Satisfies y) →
      (∀ cr ∈ b.constraints, cr.Satisfies y) ∧
        (∀ p ∈ ps, PolyExpr.eval (fun v ↦ y (2 + v.val) - y (2 + E.numVars + v.val)) p = 0) := by
    intro ps
    induction ps with
    | nil => intro b hb; exact ⟨hb, fun _ hp ↦ by cases hp⟩
    | cons p ps ih =>
      intro b hps
      rcases ih (b.compileEq p) hps with ⟨heq1, hrest⟩
      simp only [RawBuilder.compileEq_def, RawBuilder.push_def] at heq1
      simp only [List.mem_cons] at heq1
      have hadd := heq1 _ (Or.inl rfl)
      simp only [RawAMIConstraint.satisfies_def] at hadd
      rcases RawBuilder.compilePolyExpr_eval b p (fun cr hcr ↦ heq1 cr (Or.inr hcr)) hy0 hy1 with
        ⟨hev, hb_cs⟩
      refine ⟨hb_cs, fun r hr ↦ ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with hEq | hmem
      · subst hEq
        linarith
      · exact hrest r hmem
  rcases hge_fold E.gePolys (E.eqPolys.foldl RawBuilder.compileEq (RawBuilder.init E.numVars))
    hy_cs with ⟨heq_cs, hge_sat⟩
  rcases heq_fold E.eqPolys (RawBuilder.init E.numVars) heq_cs with ⟨_, heq_sat⟩
  exact ⟨fun v ↦ y (2 + v.val) - y (2 + E.numVars + v.val), heq_sat, hge_sat⟩

/-- Equivalence characterization for `reduceETRToETRAMI`. -/
theorem reduceETRToETRAMI_isSatisfiable_iff (E : ETRInstance) :
    (reduceETRToETRAMI E).IsSatisfiable ↔ E.IsSatisfiable :=
  ⟨reduceETRToETRAMI_complete, reduceETRToETRAMI_sound⟩

end Papers.arxiv_2603_19976
