module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Beame, Glenn Sun, "Extending CDCL to
   disjunctions of parity equations", arXiv:2605.15002, https://arxiv.org/abs/2605.15002.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15002.AffineEq
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equation Sampling and CSIDS Clause-Activity Heuristics

This module formalizes the mathematical results in Section 5 of Beame and Sun (`arXiv:2605.15002`,
`extended.tex` lines 744–758):

* Proposition `prop:sample` (`extended.tex:744-749`): if `U` does not satisfy clause `C` and there
  exist watched equations `g, h ∈ neg(C)` with `g, h, g + h ∉ U`, then at least `3/4` of all
  equations `f ∈ neg(C)` satisfy `f ∉ U` and `f + 1 ∉ U`.
* The CSIDS (Clause State Independent Decaying Sum) activity recurrence (`extended.tex:755-758`),
  together with proofs that:
  - `A₀ = 1, Δ = 0, 0 < α < 1` recovers the BerkMin-like reverse-learning order (falling back to
    starting clauses of activity `0`), and
  - `A₀ = 1, Δ = 1, 0 < α < 1/2` recovers the CMTF-like move-to-front property (all clauses used
    in conflict analysis and the new asserting clause strictly exceed all unused older clauses).

## Main definitions

* `Papers.arxiv_2605_15002.CSIDSParams`
* `Papers.arxiv_2605_15002.csidsActivity`

## Main results

* `Papers.arxiv_2605_15002.not_satisfied_by_iff`
* `Papers.arxiv_2605_15002.prop_sample`, `Papers.arxiv_2605_15002.prop_sample_rat`,
  `Papers.arxiv_2605_15002.prop_sample_of_not_satisfied` (Proposition `prop:sample`).
* `Papers.arxiv_2605_15002.csids_berkmin_order`,
  `Papers.arxiv_2605_15002.csids_cmtf_order` (Section 5 CSIDS remarks).
-/

public section

namespace Papers.arxiv_2605_15002

section Sampling

variable {V : Type*} [Fintype V]

/-- A linear clause `C` is not satisfied by a subspace `U` (there exists an assignment satisfying
`U` that falsifies `C`) iff `1 ∉ U ⊔ neg(C)`. -/
theorem not_satisfied_by_iff (U : Submodule (ZMod 2) (AffineEq V)) (C : LinearClause V) :
    (∃ x : V → ZMod 2, (∀ u ∈ U, u.eval x) ∧ ¬ C.eval x) ↔
      AffineEq.eqFalse ∉ U ⊔ C.linneg := by
  constructor
  · rintro ⟨x, hxU, hxC⟩ hmem
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, c, hc, hsum⟩
    have hfalse : AffineEq.eqFalse.eval x := by
      rw [← hsum]
      exact AffineEq.eval_add_of_eval (hxU u hu)
        ((LinearClause.not_eval_iff_forall_linneg x C).mp hxC c hc)
    exact AffineEq.not_eval_eqFalse x hfalse
  · intro hnot
    have hnot_ent : ¬ ∀ x : V → ZMod 2,
        (∀ g ∈ U ⊔ C.linneg, g.eval x) → AffineEq.eqFalse.eval x := by
      rw [entails_iff_mem_of_consistent hnot]
      exact hnot
    push Not at hnot_ent
    rcases hnot_ent with ⟨x, hx, _⟩
    refine ⟨x, fun u hu ↦ hx u (Submodule.mem_sup_left hu), ?_⟩
    rw [LinearClause.not_eval_iff_forall_linneg]
    exact fun c hc ↦ hx c (Submodule.mem_sup_right hc)

/-- **Proposition `prop:sample` (`extended.tex:744-749`, cardinality form)**: Let `U` be a subspace
of units and `C` a clause not satisfied by `U` (`1 ∉ U ⊔ neg(C)`) having watched equations
`g, h ∈ neg(C)` with `g, h, g + h ∉ U`. Then at least `3/4` of the elements `f ∈ neg(C)` satisfy
both `f ∉ U` and `f + 1 ∉ U`. -/
theorem prop_sample {U : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V}
    (hnot_sat : AffineEq.eqFalse ∉ U ⊔ C.linneg)
    {g h : AffineEq V} (hg : g ∈ C.linneg) (hh : h ∈ C.linneg)
    (hgU : g ∉ U) (hhU : h ∉ U) (hghU : g + h ∉ U)
    [Fintype C.linneg] [Fintype {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U}] :
    3 * Fintype.card C.linneg ≤
      4 * Fintype.card {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U} := by
  classical
  have hno_add_one : ∀ f : C.linneg, f.1 + AffineEq.eqFalse ∉ U := by
    intro f hf1U
    have hmem : AffineEq.eqFalse ∈ U ⊔ C.linneg := by
      have h1 := Submodule.mem_sup_left (T := C.linneg) hf1U
      have h2 := Submodule.mem_sup_right (S := U) f.2
      have hsum := (U ⊔ C.linneg).add_mem h1 h2
      have heq : f.1 + AffineEq.eqFalse + f.1 = AffineEq.eqFalse := by
        rw [add_comm f.1 AffineEq.eqFalse, add_assoc, AffineEq.add_self, add_zero]
      exact heq ▸ hsum
    exact hnot_sat hmem
  let Sbad := {f : C.linneg // f.1 ∈ U}
  let Sgood := {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U}
  -- Inject `Fin 3 × Sbad` into `Sgood` via the three cosets `+ g`, `+ h`, `+ (g + h)`.
  let shift : Fin 3 → AffineEq V
    | ⟨0, _⟩ => g
    | ⟨1, _⟩ => h
    | ⟨2, _⟩ => g + h
  have hshift_mem : ∀ i : Fin 3, shift i ∈ C.linneg := by
    rintro ⟨_ | _ | _ | k, hk⟩
    · exact hg
    · exact hh
    · exact C.linneg.add_mem hg hh
    · omega
  have hshift_notU : ∀ i : Fin 3, shift i ∉ U := by
    rintro ⟨_ | _ | _ | k, hk⟩
    · exact hgU
    · exact hhU
    · exact hghU
    · omega
  have hshift_diff : ∀ i j : Fin 3, i ≠ j → shift i + shift j ∉ U := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hne
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by
      have : i ≠ j := fun h ↦ hne (Fin.ext h)
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hghU
    · simpa [shift, AffineEq.add_add_cancel_left] using hhU
    · simpa [shift, add_comm] using hghU
    · simpa [shift, add_comm g h, AffineEq.add_add_cancel_left] using hgU
    · simpa [shift, add_comm (g + h) g, AffineEq.add_add_cancel_left] using hhU
    · simpa [shift, add_comm g h, add_comm (h + g) h, AffineEq.add_add_cancel_left] using hgU
  let ψ : Fin 3 × Sbad → Sgood := fun ⟨i, k⟩ ↦
    ⟨⟨k.1.1 + shift i, C.linneg.add_mem k.1.2 (hshift_mem i)⟩,
      ⟨fun hm ↦ hshift_notU i (by
        have hsum := U.add_mem k.2 hm
        rwa [AffineEq.add_add_cancel_left] at hsum),
       hno_add_one ⟨k.1.1 + shift i, C.linneg.add_mem k.1.2 (hshift_mem i)⟩⟩⟩
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    have hval : k₁.1.1 + shift i₁ = k₂.1.1 + shift i₂ :=
      congrArg (fun z : Sgood ↦ z.1.1) heq
    have hi : i₁ = i₂ := by
      by_contra hne
      have hdiff : shift i₁ + shift i₂ ∈ U := by
        have hsum : shift i₁ + shift i₂ = k₁.1.1 + k₂.1.1 := by
          have h1 := congrArg (fun z ↦ k₁.1.1 + z + shift i₂) hval
          rw [AffineEq.add_add_cancel_left] at h1
          have h2 : k₁.1.1 + (k₂.1.1 + shift i₂) + shift i₂ = k₁.1.1 + k₂.1.1 := by
            rw [add_assoc, add_assoc, AffineEq.add_self, add_zero]
          rw [h2] at h1
          exact h1
        rw [hsum]
        exact U.add_mem k₁.2 k₂.2
      exact hshift_diff i₁ i₂ hne hdiff
    subst hi
    have hk : k₁.1.1 = k₂.1.1 := add_right_cancel hval
    exact Prod.ext rfl (Subtype.ext (Subtype.ext hk))
  have h3bad : 3 * Fintype.card Sbad ≤ Fintype.card Sgood := by
    have hle := Fintype.card_le_of_injective ψ hψ_inj
    simpa [Fintype.card_prod, Fintype.card_fin] using hle
  -- Partition `C.linneg` into `Sbad` and `Sgood`.
  have hpart : Fintype.card Sbad + Fintype.card Sgood = Fintype.card C.linneg := by
    let e : Sbad ⊕ Sgood ≃ C.linneg :=
      { toFun := Sum.elim (fun x ↦ x.1) (fun x ↦ x.1)
        invFun := fun f ↦
          if hf : f.1 ∈ U then Sum.inl ⟨f, hf⟩
          else Sum.inr ⟨f, ⟨hf, hno_add_one f⟩⟩
        left_inv := by
          rintro (⟨f, hf⟩ | ⟨f, hf, _⟩)
          · simp [hf]
          · simp [hf]
        right_inv := by
          intro f
          by_cases hf : f.1 ∈ U <;> simp [hf] }
    simpa [Fintype.card_sum] using Fintype.card_congr e
  have hcard_eq : Fintype.card Sgood =
      Fintype.card {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U} :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- **Proposition `prop:sample` (`extended.tex:744-749`, uniform probability form in `ℚ`)**:
For a uniformly random equation `f ∈ neg(C)`, the probability that `f ∉ U` and `f + 1 ∉ U` is
at least `3 / 4`. -/
theorem prop_sample_rat {U : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V}
    (hnot_sat : AffineEq.eqFalse ∉ U ⊔ C.linneg)
    {g h : AffineEq V} (hg : g ∈ C.linneg) (hh : h ∈ C.linneg)
    (hgU : g ∉ U) (hhU : h ∉ U) (hghU : g + h ∉ U)
    [Fintype C.linneg] [Fintype {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U}] :
    (3 : ℚ) / 4 ≤
      (Fintype.card {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U} : ℚ) /
        (Fintype.card C.linneg : ℚ) := by
  have hpos : 0 < Fintype.card C.linneg := Fintype.card_pos_iff.mpr ⟨⟨0, C.linneg.zero_mem⟩⟩
  have hnat := prop_sample hnot_sat hg hh hgU hhU hghU
  have hq : (3 : ℚ) * (Fintype.card C.linneg : ℚ) ≤
      4 * (Fintype.card {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U} : ℚ) := by
    exact_mod_cast hnat
  have hpos_q : (0 : ℚ) < (Fintype.card C.linneg : ℚ) := by exact_mod_cast hpos
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 4) hpos_q]
  linarith

/-- **Proposition `prop:sample` (`extended.tex:744-749`, semantic hypothesis form)**:
Directly takes an assignment satisfying `U` and falsifying `C`. -/
theorem prop_sample_of_not_satisfied {U : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V}
    (hnot_sat : ∃ x : V → ZMod 2, (∀ u ∈ U, u.eval x) ∧ ¬ C.eval x)
    {g h : AffineEq V} (hg : g ∈ C.linneg) (hh : h ∈ C.linneg)
    (hgU : g ∉ U) (hhU : h ∉ U) (hghU : g + h ∉ U)
    [Fintype C.linneg] [Fintype {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U}] :
    (3 : ℚ) / 4 ≤
      (Fintype.card {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U} : ℚ) /
        (Fintype.card C.linneg : ℚ) :=
  prop_sample_rat ((not_satisfied_by_iff U C).mp hnot_sat) hg hh hgU hhU hghU

end Sampling

/-! ### CSIDS Activity Heuristic (`extended.tex:755-758`) -/

section CSIDS

/-- Parameters `(A₀, Δ, α)` of the CSIDS (Clause State Independent Decaying Sum) clause-activity
heuristic (`extended.tex:755`). -/
structure CSIDSParams (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] where
  /-- Base activity `A₀ ≥ 0` assigned to each newly learned asserting clause. -/
  A0 : 𝕜
  /-- Activity bump `Δ ≥ 0` added to each clause used in conflict analysis. -/
  bump : 𝕜
  /-- Multiplicative decay factor `0 ≤ α ≤ 1` applied at every conflict. -/
  alpha : 𝕜
  /-- Nonnegativity of `A₀`. -/
  hA0 : 0 ≤ A0
  /-- Nonnegativity of `Δ`. -/
  hbump : 0 ≤ bump
  /-- Nonnegativity of `α`. -/
  halpha_nonneg : 0 ≤ alpha
  /-- Upper bound `α ≤ 1`. -/
  halpha_le_one : alpha ≤ 1

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Activity score after `t` conflicts for a clause `c : ι₀ ⊕ ℕ`, where `Sum.inl i` indexes
starting clauses (base activity `0`) and `Sum.inr s` indexes the asserting clause learned at
conflict `s + 1` (base activity `A₀`). At conflict `t + 1`, existing clauses decay by `α` and
clauses satisfying `used t c` receive `+ Δ` (`extended.tex:755`). -/
def csidsActivity {ι₀ : Type*} (p : CSIDSParams 𝕜) (used : ℕ → (ι₀ ⊕ ℕ) → Prop)
    [∀ t, DecidablePred (used t)] : ℕ → (ι₀ ⊕ ℕ) → 𝕜
  | 0, _ => 0
  | t + 1, Sum.inl i =>
      p.alpha * csidsActivity p used t (Sum.inl i) +
        if used t (Sum.inl i) then p.bump else 0
  | t + 1, Sum.inr s =>
      if s = t then p.A0
      else if s < t then
        p.alpha * csidsActivity p used t (Sum.inr s) +
          if used t (Sum.inr s) then p.bump else 0
      else 0

/-- **Section 5 BerkMin-like remark (`extended.tex:757`)**: With `A₀ = 1`, `Δ = 0`, and
`0 < α < 1`, starting clauses stay at activity `0`, every learned clause `s < t` has exact
activity `α ^ (t - 1 - s) > 0`, and more recently learned clauses strictly exceed older ones. -/
theorem csids_berkmin_order {ι₀ : Type*} (p : CSIDSParams 𝕜) (used : ℕ → (ι₀ ⊕ ℕ) → Prop)
    [∀ t, DecidablePred (used t)]
    (hA0 : p.A0 = 1) (hbump : p.bump = 0) (hα0 : 0 < p.alpha) (hα1 : p.alpha < 1) :
    (∀ (t : ℕ) (i : ι₀), csidsActivity p used t (Sum.inl i) = 0) ∧
    (∀ (t s : ℕ), s < t → csidsActivity p used t (Sum.inr s) = p.alpha ^ (t - 1 - s)) ∧
    (∀ (t s₁ s₂ : ℕ), s₁ < s₂ → s₂ < t →
      0 < csidsActivity p used t (Sum.inr s₁) ∧
      csidsActivity p used t (Sum.inr s₁) < csidsActivity p used t (Sum.inr s₂)) := by
  have hstart : ∀ (t : ℕ) (i : ι₀), csidsActivity p used t (Sum.inl i) = 0 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro i
      simp [csidsActivity, ih, hbump]
  have hlearned : ∀ (t s : ℕ), s < t →
      csidsActivity p used t (Sum.inr s) = p.alpha ^ (t - 1 - s) := by
    intro t
    induction t with
    | zero => intro s hs; omega
    | succ t ih =>
      intro s hs
      unfold csidsActivity
      by_cases hst : s = t
      · subst hst
        simp [hA0]
      · have hlt : s < t := by omega
        simp only [hst, ↓reduceIte, hlt, hbump, ite_self, add_zero]
        rw [ih s hlt, ← pow_succ']
        congr 1
        omega
  refine ⟨hstart, hlearned, fun t s₁ s₂ h12 h2t ↦ ?_⟩
  rw [hlearned t s₁ (lt_trans h12 h2t), hlearned t s₂ h2t]
  refine ⟨pow_pos hα0 _, ?_⟩
  exact pow_lt_pow_right_of_lt_one₀ hα0 hα1 (by omega)

/-- **Section 5 CMTF-like remark (`extended.tex:757`)**: With `A₀ = 1`, `Δ = 1`, and
`0 < α < 1 / 2`, after conflict `t + 1`, every clause used in conflict analysis at step `t`
(whether starting or previously learned) as well as the newly learned asserting clause `Sum.inr t`
has activity strictly greater than every existing clause not used at step `t`. -/
theorem csids_cmtf_order {ι₀ : Type*} (p : CSIDSParams 𝕜) (used : ℕ → (ι₀ ⊕ ℕ) → Prop)
    [∀ t, DecidablePred (used t)]
    (hA0 : p.A0 = 1) (hbump : p.bump = 1) (hα0 : 0 < p.alpha) (hα_half : p.alpha < 1 / 2) :
    (∀ (t : ℕ) (c : ι₀ ⊕ ℕ),
      0 ≤ csidsActivity p used t c ∧ csidsActivity p used t c < (1 - p.alpha)⁻¹) ∧
    (∀ (t : ℕ) (c_used c_unused : ι₀ ⊕ ℕ),
      ((c_used = Sum.inr t) ∨
        ((match c_used with | Sum.inl _ => True | Sum.inr s => s < t) ∧ used t c_used)) →
      ¬ used t c_unused →
      (match c_unused with | Sum.inl _ => True | Sum.inr s => s < t) →
      csidsActivity p used (t + 1) c_unused < csidsActivity p used (t + 1) c_used) := by
  have h1mα_pos : 0 < 1 - p.alpha := by linarith
  have hα_lt_1mα : p.alpha < 1 - p.alpha := by linarith
  have hα_div_lt_one : p.alpha * (1 - p.alpha)⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ h1mα_pos, one_mul]
    exact hα_lt_1mα
  have hone_lt_inv : (1 : 𝕜) < (1 - p.alpha)⁻¹ :=
    (one_lt_inv₀ h1mα_pos).mpr (by linarith)
  have hstep_ub : ∀ x : 𝕜, x < (1 - p.alpha)⁻¹ → p.alpha * x + 1 < (1 - p.alpha)⁻¹ := by
    intro x hx
    have hmul : p.alpha * x < p.alpha * (1 - p.alpha)⁻¹ := mul_lt_mul_of_pos_left hx hα0
    have hsum : p.alpha * (1 - p.alpha)⁻¹ + 1 = (1 - p.alpha)⁻¹ := by
      have hne : 1 - p.alpha ≠ 0 := ne_of_gt h1mα_pos
      field_simp [hne]
      ring
    linarith
  have hinv : ∀ (t : ℕ) (c : ι₀ ⊕ ℕ),
      0 ≤ csidsActivity p used t c ∧ csidsActivity p used t c < (1 - p.alpha)⁻¹ := by
    intro t
    induction t with
    | zero =>
      intro c
      exact ⟨le_rfl, lt_trans zero_lt_one hone_lt_inv⟩
    | succ t ih =>
      intro c
      cases c with
      | inl i =>
        unfold csidsActivity
        rcases ih (Sum.inl i) with ⟨h0, hub⟩
        split_ifs
        · rw [hbump]
          exact ⟨by nlinarith, hstep_ub _ hub⟩
        · rw [add_zero]
          refine ⟨by nlinarith, lt_trans ?_ hone_lt_inv⟩
          exact lt_trans (mul_lt_mul_of_pos_left hub hα0) hα_div_lt_one
      | inr s =>
        unfold csidsActivity
        by_cases hst : s = t
        · simp only [hst, ↓reduceIte, hA0]
          exact ⟨zero_le_one, hone_lt_inv⟩
        · by_cases hlt : s < t
          · simp only [hst, ↓reduceIte, hlt]
            rcases ih (Sum.inr s) with ⟨h0, hub⟩
            split_ifs
            · rw [hbump]
              exact ⟨by nlinarith, hstep_ub _ hub⟩
            · rw [add_zero]
              refine ⟨by nlinarith, lt_trans ?_ hone_lt_inv⟩
              exact lt_trans (mul_lt_mul_of_pos_left hub hα0) hα_div_lt_one
          · simp only [hst, ↓reduceIte, hlt]
            exact ⟨le_rfl, lt_trans zero_lt_one hone_lt_inv⟩
  refine ⟨hinv, fun t c_used c_unused hused hunused hexist_un ↦ ?_⟩
  have hun_lt_one : csidsActivity p used (t + 1) c_unused < 1 := by
    cases c_unused with
    | inl i =>
      unfold csidsActivity
      simp only [hunused, ↓reduceIte, add_zero]
      exact lt_trans (mul_lt_mul_of_pos_left (hinv t (Sum.inl i)).2 hα0) hα_div_lt_one
    | inr s =>
      dsimp only at hexist_un
      have hne : s ≠ t := by omega
      unfold csidsActivity
      simp only [hne, ↓reduceIte, hexist_un, hunused, add_zero]
      exact lt_trans (mul_lt_mul_of_pos_left (hinv t (Sum.inr s)).2 hα0) hα_div_lt_one
  have hused_ge_one : 1 ≤ csidsActivity p used (t + 1) c_used := by
    rcases hused with rfl | ⟨hexist_u, hu⟩
    · simp [csidsActivity, hA0]
    · cases c_used with
      | inl i =>
        unfold csidsActivity
        simp only [hu, ↓reduceIte, hbump]
        have h0 := (hinv t (Sum.inl i)).1
        nlinarith
      | inr s =>
        dsimp only at hexist_u
        have hne : s ≠ t := by omega
        unfold csidsActivity
        simp only [hne, ↓reduceIte, hexist_u, hu, hbump]
        have h0 := (hinv t (Sum.inr s)).1
        nlinarith
  exact lt_of_lt_of_le hun_lt_one hused_ge_one

end CSIDS

end Papers.arxiv_2605_15002
