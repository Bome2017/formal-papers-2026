module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aifa Wang and Lili Wang, "Finite identity bases
   for flat semirings of linear words", arXiv:2609.14349, https://arxiv.org/abs/2609.14349.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14349.IntervalSemirings
public import Papers.arxiv_2609_14349.ExpandedSignature
import TauCeti.ModelTheory.Term.Substitution

/-!
# Finite Identity Bases for Interval Flat Semirings in Signature `(+, *, 0)`

This module formalizes the finite equational identity sets in the expanded signature `(+, *, 0)`
(`aiZeroLang`) for `IntervalSemiringFin m` (`A_m`) and `IntervalSemiringInf` (`A_∞`), their
syntactic zero-reduction and word-context splicing derivation rules, and semantic soundness
(Lemma 2.2), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `zeroLaws`, `identitiesM`, `identityR`, `identitiesL`, `identitiesE`, `basisC`:
  absorbing zero laws `(Z)`, splicing identities `(M)` (16), transitivity `(R)`, boundary
  conflicts `(L)` and `(E)` (4 each), and their union `C`.
- `identityN`, `identityH`, `basisFin`, `identitiesJ`, `basisInf`:
  identities `(N_m)`, `(H_m)`, `B_m`, `(J)`, and `B_∞`.
- `derives_zeroTerm_of_hasZeroSym`, `derives_basisC_splice_M`, `derives_basisC_trans_R`,
  `derives_basisC_conflict_L`, `derives_basisC_conflict_E`,
  `derives_basisFin_word_zero_of_length_gt`, `derives_basisInf_word_zero_of_repeat`,
  `derives_basisFin_add_mix_choice`: syntactic derivation lemmas over `C`, `B_m`, and `B_∞`.
- `satisfies_basisC_intervalInf`, `satisfies_basisC_intervalFin`,
  `satisfies_basisFin_intervalFin`, `satisfies_basisInf_intervalInf`,
  `finEqTheory_aiZero_intervalInf_eq_iInter`: Lemma 2.2 and theory intersection.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.14349`):
- Section 2.2 (`\label{sec:bases}`): `\label{eq:Z}`, `\label{eq:M}`, `\label{eq:R}`,
  `\label{eq:L}`, `\label{eq:E}`, `\label{eq:N}`, `\label{eq:H}`, `\label{eq:J}`, and Lemma 2.2
  (`\label{lem:sound}`).
- Section 6 (`\label{sec:zero}`): `finEqTheory_aiZero_intervalInf_eq_iInter`.
-/

public section

universe u v

namespace Papers.arxiv_2609_14349

open FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### 1. Finite Identity Sets `C`, `B_m`, and `B_∞` -/

/-- Absorbing addition zero identity `0 + x ≈ 0` in `aiZeroLang`. -/
def zeroAddEq : aiZeroLang.FinEquation := ⟨1, addTerm₀ zeroTerm (.var 0), zeroTerm⟩
theorem zeroAddEq_def : zeroAddEq = ⟨1, addTerm₀ zeroTerm (.var 0), zeroTerm⟩ := (rfl)
/-- Left absorbing multiplication zero identity `0 * x ≈ 0` in `aiZeroLang`. -/
def zeroMulEq : aiZeroLang.FinEquation := ⟨1, mulTerm₀ zeroTerm (.var 0), zeroTerm⟩
theorem zeroMulEq_def : zeroMulEq = ⟨1, mulTerm₀ zeroTerm (.var 0), zeroTerm⟩ := (rfl)
/-- Right absorbing multiplication zero identity `x * 0 ≈ 0` in `aiZeroLang`. -/
def mulZeroEq : aiZeroLang.FinEquation := ⟨1, mulTerm₀ (.var 0) zeroTerm, zeroTerm⟩
theorem mulZeroEq_def : mulZeroEq = ⟨1, mulTerm₀ (.var 0) zeroTerm, zeroTerm⟩ := (rfl)
/-- The three absorbing zero identities `(Z)` (`0 + x ≈ 0`, `0 * x ≈ 0`, `x * 0 ≈ 0`). -/
def zeroLaws : Finset aiZeroLang.FinEquation := {zeroAddEq, zeroMulEq, mulZeroEq}
theorem zeroLaws_def : zeroLaws = {zeroAddEq, zeroMulEq, mulZeroEq} := (rfl)
@[simp, grind =] theorem mem_zeroLaws_iff {e : aiZeroLang.FinEquation} :
    e ∈ zeroLaws ↔ e = zeroAddEq ∨ e = zeroMulEq ∨ e = mulZeroEq := by simp [zeroLaws_def]

/-- Optional left/right context product around `x` in `addIdempSemiring`. -/
def optWrapTerm {α : Type*} (bl br : Bool) (l x r : addIdempSemiring.Term α) :
    addIdempSemiring.Term α := match bl, br with
  | false, false => x | true, false => mulTerm l x
  | false, true => mulTerm x r | true, true => mulTerm (mulTerm l x) r
theorem optWrapTerm_def {α : Type*} (bl br : Bool) (l x r : addIdempSemiring.Term α) :
    optWrapTerm bl br l x r = match bl, br with
      | false, false => x | true, false => mulTerm l x
      | false, true => mulTerm x r | true, true => mulTerm (mulTerm l x) r := (rfl)
@[simp, grind =] theorem optWrapTerm_ff {α : Type*} (l x r : addIdempSemiring.Term α) :
    optWrapTerm false false l x r = x := (rfl)
@[simp, grind =] theorem optWrapTerm_tf {α : Type*} (l x r : addIdempSemiring.Term α) :
    optWrapTerm true false l x r = mulTerm l x := (rfl)
@[simp, grind =] theorem optWrapTerm_ft {α : Type*} (l x r : addIdempSemiring.Term α) :
    optWrapTerm false true l x r = mulTerm x r := (rfl)
@[simp, grind =] theorem optWrapTerm_tt {α : Type*} (l x r : addIdempSemiring.Term α) :
    optWrapTerm true true l x r = mulTerm (mulTerm l x) r := (rfl)
@[simp, grind =] theorem subst_optWrapTerm {α β : Type*} (bl br : Bool)
    (l x r : addIdempSemiring.Term α) (σ : α → addIdempSemiring.Term β) :
    (optWrapTerm bl br l x r).subst σ =
      optWrapTerm bl br (l.subst σ) (x.subst σ) (r.subst σ) := by
  cases bl <;> cases br <;> simp [optWrapTerm_def]

private lemma lhs_eq_of_finEq {n : ℕ} {s₁ s₂ : addIdempSemiring.Term (Fin n)}
    {t₁ t₂ : aiZeroLang.Term (Fin n)}
    (h : (⟨n, liftTerm s₁, t₁⟩ : aiZeroLang.FinEquation) = ⟨n, liftTerm s₂, t₂⟩) : s₁ = s₂ :=
  liftTerm_injective (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
private lemma varFinset_optWrap {n : ℕ} (bl br : Bool) (i v j : Fin n) :
    (optWrapTerm bl br (.var i) (.var v) (.var j)).varFinset =
      (if bl then {i} else ∅) ∪ {v} ∪ (if br then {j} else ∅) := by
  have hv : ∀ a : Fin n, (Term.var a : addIdempSemiring.Term (Fin n)).varFinset = {a} :=
    fun _ ↦ rfl
  cases bl <;> cases br <;> simp [optWrapTerm_def, varFinset_mulTerm, hv]
private lemma bool_eq_of_var_mem {n : ℕ} {s₁ s₂ : addIdempSemiring.Term (Fin n)}
    (hs : s₁ = s₂) {b₁ b₂ : Bool} (k : Fin n)
    (h₁ : k ∈ s₁.varFinset ↔ b₁ = true) (h₂ : k ∈ s₂.varFinset ↔ b₂ = true) : b₁ = b₂ := by
  subst hs; exact Bool.eq_iff_iff.mpr (h₁.symm.trans h₂)

/-- Left-hand side of `(M)` on `Fin 5` (`0 = x`, `1 = u`, `2 = v`, `3 = p`, `4 = q`). -/
def aiIdentityMLhs (bu bv bp bq : Bool) : addIdempSemiring.Term (Fin 5) :=
  addTerm (optWrapTerm bu bv (.var 1) (.var 0) (.var 2))
    (optWrapTerm bp bq (.var 3) (.var 0) (.var 4))
theorem aiIdentityMLhs_def (bu bv bp bq : Bool) : aiIdentityMLhs bu bv bp bq =
    addTerm (optWrapTerm bu bv (.var 1) (.var 0) (.var 2))
      (optWrapTerm bp bq (.var 3) (.var 0) (.var 4)) := (rfl)
/-- Right-hand side of `(M)` on `Fin 5`. -/
def aiIdentityMRhs (bu bv bp bq : Bool) : addIdempSemiring.Term (Fin 5) :=
  addTerm (aiIdentityMLhs bu bv bp bq) (optWrapTerm bu bq (.var 1) (.var 0) (.var 4))
theorem aiIdentityMRhs_def (bu bv bp bq : Bool) : aiIdentityMRhs bu bv bp bq =
    addTerm (aiIdentityMLhs bu bv bp bq) (optWrapTerm bu bq (.var 1) (.var 0) (.var 4)) := (rfl)
/-- Constant-free splicing identity `uxv + pxq ≈ uxv + pxq + uxq` on `Fin 5`. -/
def aiIdentityM (bu bv bp bq : Bool) : addIdempSemiring.FinEquation :=
  ⟨5, aiIdentityMLhs bu bv bp bq, aiIdentityMRhs bu bv bp bq⟩
theorem aiIdentityM_def (bu bv bp bq : Bool) :
    aiIdentityM bu bv bp bq = ⟨5, aiIdentityMLhs bu bv bp bq, aiIdentityMRhs bu bv bp bq⟩ := (rfl)
/-- Splicing identity `(M)` lifted into `aiZeroLang`. -/
def identityM (bu bv bp bq : Bool) : aiZeroLang.FinEquation := liftFinEq (aiIdentityM bu bv bp bq)
theorem identityM_def (bu bv bp bq : Bool) :
    identityM bu bv bp bq = liftFinEq (aiIdentityM bu bv bp bq) := (rfl)
/-- The finite set of 16 splicing identities `(M)`. -/
def identitiesM : Finset aiZeroLang.FinEquation :=
  Finset.univ.image (fun p : Bool × Bool × Bool × Bool ↦ identityM p.1 p.2.1 p.2.2.1 p.2.2.2)
theorem identitiesM_def : identitiesM = Finset.univ.image
    (fun p : Bool × Bool × Bool × Bool ↦ identityM p.1 p.2.1 p.2.2.1 p.2.2.2) := (rfl)
theorem identityM_mem_identitiesM (bu bv bp bq : Bool) : identityM bu bv bp bq ∈ identitiesM :=
  Finset.mem_image.mpr ⟨(bu, bv, bp, bq), Finset.mem_univ _, rfl⟩
theorem mem_identitiesM_iff {e : aiZeroLang.FinEquation} :
    e ∈ identitiesM ↔ ∃ bu bv bp bq : Bool, e = identityM bu bv bp bq := by
  simp [identitiesM_def, eq_comm]

/-- `identitiesM` consists of 16 distinct identities. -/
theorem card_identitiesM : identitiesM.card = 16 := by
  rw [identitiesM_def, Finset.card_image_of_injective]; · decide
  rintro ⟨bu₁, bv₁, bp₁, bq₁⟩ ⟨bu₂, bv₂, bp₂, bq₂⟩ h
  have hl : aiIdentityMLhs bu₁ bv₁ bp₁ bq₁ = aiIdentityMLhs bu₂ bv₂ bp₂ bq₂ :=
    congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp (liftFinEq_injective h)).2)
  have hv : ∀ (b₁ b₂ b₃ b₄ : Bool) (k : Fin 5), k ∈ (aiIdentityMLhs b₁ b₂ b₃ b₄).varFinset ↔
      (b₁ = true ∧ k = 1) ∨ (b₂ = true ∧ k = 2) ∨ (b₃ = true ∧ k = 3) ∨ (b₄ = true ∧ k = 4) ∨
        k = 0 := fun b₁ b₂ b₃ b₄ k ↦ by
    rw [aiIdentityMLhs_def, varFinset_addTerm, Finset.mem_union, varFinset_optWrap,
      varFinset_optWrap]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp <;> tauto
  obtain rfl : bu₁ = bu₂ := bool_eq_of_var_mem hl 1 (by simp [hv]) (by simp [hv])
  obtain rfl : bv₁ = bv₂ := bool_eq_of_var_mem hl 2 (by simp [hv]) (by simp [hv])
  obtain rfl : bp₁ = bp₂ := bool_eq_of_var_mem hl 3 (by simp [hv]) (by simp [hv])
  obtain rfl : bq₁ = bq₂ := bool_eq_of_var_mem hl 4 (by simp [hv]) (by simp [hv]); rfl

/-- Left-hand side of `(R)` on `Fin 4` (`0 = u`, `1 = v`, `2 = p`, `3 = q`). -/
def aiIdentityRLhs : addIdempSemiring.Term (Fin 4) :=
  addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 2) (.var 1)))
    (mulTerm (.var 2) (.var 3))
theorem aiIdentityRLhs_def : aiIdentityRLhs =
    addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 2) (.var 1)))
      (mulTerm (.var 2) (.var 3)) := (rfl)
/-- Constant-free transitivity identity `uv + pv + pq ≈ uv + pv + pq + uq` on `Fin 4`. -/
def aiIdentityR : addIdempSemiring.FinEquation :=
  ⟨4, aiIdentityRLhs, addTerm aiIdentityRLhs (mulTerm (.var 0) (.var 3))⟩
theorem aiIdentityR_def :
    aiIdentityR = ⟨4, aiIdentityRLhs, addTerm aiIdentityRLhs (mulTerm (.var 0) (.var 3))⟩ := (rfl)
/-- Transitivity identity `(R)` lifted into `aiZeroLang`. -/
def identityR : aiZeroLang.FinEquation := liftFinEq aiIdentityR
theorem identityR_def : identityR = liftFinEq aiIdentityR := (rfl)

/-- Left-hand side of `(L)` on `Fin 4` (`0 = x`, `1 = u`, `2 = v`, `3 = z`). -/
def aiIdentityLLhs (bu bz : Bool) : addIdempSemiring.Term (Fin 4) :=
  addTerm (optWrapTerm false bu (.var 1) (.var 0) (.var 1))
    (optWrapTerm true bz (.var 2) (.var 0) (.var 3))
theorem aiIdentityLLhs_def (bu bz : Bool) : aiIdentityLLhs bu bz =
    addTerm (optWrapTerm false bu (.var 1) (.var 0) (.var 1))
      (optWrapTerm true bz (.var 2) (.var 0) (.var 3)) := (rfl)
/-- Left boundary conflict `(L)`: `xu + vxz ≈ 0` with `u` (`bu`) and `z` (`bz`) optional. -/
def identityL (bu bz : Bool) : aiZeroLang.FinEquation :=
  ⟨4, liftTerm (aiIdentityLLhs bu bz), zeroTerm⟩
theorem identityL_def (bu bz : Bool) :
    identityL bu bz = ⟨4, liftTerm (aiIdentityLLhs bu bz), zeroTerm⟩ := (rfl)
/-- The finite set of 4 left boundary conflict identities `(L)`. -/
def identitiesL : Finset aiZeroLang.FinEquation :=
  Finset.univ.image (fun p : Bool × Bool ↦ identityL p.1 p.2)
theorem identitiesL_def :
    identitiesL = Finset.univ.image (fun p : Bool × Bool ↦ identityL p.1 p.2) := (rfl)
theorem identityL_mem_identitiesL (bu bz : Bool) : identityL bu bz ∈ identitiesL :=
  Finset.mem_image.mpr ⟨(bu, bz), Finset.mem_univ _, rfl⟩
theorem mem_identitiesL_iff {e : aiZeroLang.FinEquation} :
    e ∈ identitiesL ↔ ∃ bu bz : Bool, e = identityL bu bz := by simp [identitiesL_def, eq_comm]

/-- Left-hand side of `(E)` on `Fin 4` (`0 = x`, `1 = u`, `2 = v`, `3 = z`). -/
def aiIdentityELhs (bu bv : Bool) : addIdempSemiring.Term (Fin 4) :=
  addTerm (optWrapTerm bu false (.var 1) (.var 0) (.var 1))
    (optWrapTerm bv true (.var 2) (.var 0) (.var 3))
theorem aiIdentityELhs_def (bu bv : Bool) : aiIdentityELhs bu bv =
    addTerm (optWrapTerm bu false (.var 1) (.var 0) (.var 1))
      (optWrapTerm bv true (.var 2) (.var 0) (.var 3)) := (rfl)
/-- Right boundary conflict `(E)`: `ux + vxz ≈ 0` with `u` (`bu`) and `v` (`bv`) optional. -/
def identityE (bu bv : Bool) : aiZeroLang.FinEquation :=
  ⟨4, liftTerm (aiIdentityELhs bu bv), zeroTerm⟩
theorem identityE_def (bu bv : Bool) :
    identityE bu bv = ⟨4, liftTerm (aiIdentityELhs bu bv), zeroTerm⟩ := (rfl)
/-- The finite set of 4 right boundary conflict identities `(E)`. -/
def identitiesE : Finset aiZeroLang.FinEquation :=
  Finset.univ.image (fun p : Bool × Bool ↦ identityE p.1 p.2)
theorem identitiesE_def :
    identitiesE = Finset.univ.image (fun p : Bool × Bool ↦ identityE p.1 p.2) := (rfl)
theorem identityE_mem_identitiesE (bu bv : Bool) : identityE bu bv ∈ identitiesE :=
  Finset.mem_image.mpr ⟨(bu, bv), Finset.mem_univ _, rfl⟩
theorem mem_identitiesE_iff {e : aiZeroLang.FinEquation} :
    e ∈ identitiesE ↔ ∃ bu bv : Bool, e = identityE bu bv := by simp [identitiesE_def, eq_comm]

private lemma card_finset_bool2 {f : Bool → Bool → aiZeroLang.FinEquation}
    (hinj : ∀ a₁ b₁ a₂ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (Finset.univ.image (fun p : Bool × Bool ↦ f p.1 p.2)).card = 4 := by
  rw [Finset.card_image_of_injective]; · decide
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; obtain ⟨rfl, rfl⟩ := hinj a₁ b₁ a₂ b₂ h; rfl

/-- `identitiesL` consists of 4 distinct identities. -/
theorem card_identitiesL : identitiesL.card = 4 := by
  refine card_finset_bool2 fun bu₁ bz₁ bu₂ bz₂ h ↦ ?_; have hl := lhs_eq_of_finEq h
  have hv : ∀ (bu bz : Bool) (k : Fin 4), k ∈ (aiIdentityLLhs bu bz).varFinset ↔
      (bu = true ∧ k = 1) ∨ (bz = true ∧ k = 3) ∨ k = 0 ∨ k = 2 := fun bu bz k ↦ by
    rw [aiIdentityLLhs_def, varFinset_addTerm, Finset.mem_union, varFinset_optWrap,
      varFinset_optWrap]; cases bu <;> cases bz <;> simp <;> tauto
  exact ⟨bool_eq_of_var_mem hl 1 (by simp [hv]) (by simp [hv]),
    bool_eq_of_var_mem hl 3 (by simp [hv]) (by simp [hv])⟩

/-- `identitiesE` consists of 4 distinct identities. -/
theorem card_identitiesE : identitiesE.card = 4 := by
  refine card_finset_bool2 fun bu₁ bv₁ bu₂ bv₂ h ↦ ?_; have hl := lhs_eq_of_finEq h
  have hv : ∀ (bu bv : Bool) (k : Fin 4), k ∈ (aiIdentityELhs bu bv).varFinset ↔
      (bu = true ∧ k = 1) ∨ (bv = true ∧ k = 2) ∨ k = 0 ∨ k = 3 := fun bu bv k ↦ by
    rw [aiIdentityELhs_def, varFinset_addTerm, Finset.mem_union, varFinset_optWrap,
      varFinset_optWrap]; cases bu <;> cases bv <;> simp <;> tauto
  exact ⟨bool_eq_of_var_mem hl 1 (by simp [hv]) (by simp [hv]),
    bool_eq_of_var_mem hl 2 (by simp [hv]) (by simp [hv])⟩

/-- Base finite identity set `C` (`aiZeroAiAxioms ∪ (Z) ∪ (M) ∪ {(R)} ∪ (L) ∪ (E)`). -/
def basisC : Finset aiZeroLang.FinEquation :=
  aiZeroAiAxioms ∪ zeroLaws ∪ identitiesM ∪ {identityR} ∪ identitiesL ∪ identitiesE
theorem basisC_def : basisC =
    aiZeroAiAxioms ∪ zeroLaws ∪ identitiesM ∪ {identityR} ∪ identitiesL ∪ identitiesE := (rfl)
theorem mem_basisC_iff {e : aiZeroLang.FinEquation} : e ∈ basisC ↔ e ∈ aiZeroAiAxioms ∨
    e ∈ zeroLaws ∨ e ∈ identitiesM ∨ e = identityR ∨ e ∈ identitiesL ∨ e ∈ identitiesE := by
  simp only [basisC_def, Finset.mem_union, Finset.mem_singleton]; tauto
theorem coe_aiZeroAiAxioms_subset_basisC :
    (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ (basisC : Set aiZeroLang.FinEquation) :=
  Finset.coe_subset.mpr fun _ h ↦ mem_basisC_iff.mpr (Or.inl h)
theorem coe_zeroLaws_subset_basisC :
    (zeroLaws : Set aiZeroLang.FinEquation) ⊆ (basisC : Set aiZeroLang.FinEquation) :=
  Finset.coe_subset.mpr fun _ h ↦ mem_basisC_iff.mpr (Or.inr (Or.inl h))
theorem identityM_mem_basisC (bu bv bp bq : Bool) : identityM bu bv bp bq ∈ basisC :=
  mem_basisC_iff.mpr (Or.inr (Or.inr (Or.inl (identityM_mem_identitiesM bu bv bp bq))))
theorem identityR_mem_basisC : identityR ∈ basisC :=
  mem_basisC_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
theorem identityL_mem_basisC (bu bz : Bool) : identityL bu bz ∈ basisC :=
  mem_basisC_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (identityL_mem_identitiesL bu bz))))))
theorem identityE_mem_basisC (bu bv : Bool) : identityE bu bv ∈ basisC :=
  mem_basisC_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (identityE_mem_identitiesE bu bv))))))

/-- Left-hand side `x_1 ⋯ x_{m+1}` of `(N_m)` in `addIdempSemiring`. -/
def aiIdentityNLhs (m : ℕ) : addIdempSemiring.Term (Fin (m + 1)) :=
  termListProd ((List.finRange (m + 1)).map Term.var) (List.ne_nil_of_length_pos (by simp))
theorem aiIdentityNLhs_def (m : ℕ) : aiIdentityNLhs m =
    termListProd ((List.finRange (m + 1)).map Term.var) (List.ne_nil_of_length_pos (by simp)) :=
  (rfl)
/-- Nilpotency identity `(N_m)`: `x_1 ⋯ x_{m+1} ≈ 0` in `aiZeroLang`. -/
def identityN (m : ℕ) : aiZeroLang.FinEquation := ⟨m + 1, liftTerm (aiIdentityNLhs m), zeroTerm⟩
theorem identityN_def (m : ℕ) :
    identityN m = ⟨m + 1, liftTerm (aiIdentityNLhs m), zeroTerm⟩ := (rfl)

/-- Left-hand side `x_1 ⋯ x_m + y_1 ⋯ y_m` of `(H_m)` on `Fin (2 * m)` (`1 ≤ m`). -/
def aiIdentityHLhs (m : ℕ) (hm : 1 ≤ m) : addIdempSemiring.Term (Fin (2 * m)) := addTerm
  (termListProd ((List.finRange m).map fun i ↦ .var ⟨i.1, by omega⟩) (by simp; omega))
  (termListProd ((List.finRange m).map fun i ↦ .var ⟨m + i.1, by omega⟩) (by simp; omega))
theorem aiIdentityHLhs_def (m : ℕ) (hm : 1 ≤ m) : aiIdentityHLhs m hm = addTerm
    (termListProd ((List.finRange m).map fun i ↦ .var ⟨i.1, by omega⟩) (by simp; omega))
    (termListProd ((List.finRange m).map fun i ↦ .var ⟨m + i.1, by omega⟩) (by simp; omega)) :=
  (rfl)
/-- Right-hand side `(x_1 + y_1) ⋯ (x_m + y_m)` of `(H_m)` on `Fin (2 * m)` (`1 ≤ m`). -/
def aiIdentityHRhs (m : ℕ) (hm : 1 ≤ m) : addIdempSemiring.Term (Fin (2 * m)) := termListProd
  ((List.finRange m).map fun i ↦ addTerm (.var ⟨i.1, by omega⟩) (.var ⟨m + i.1, by omega⟩))
  (by simp; omega)
theorem aiIdentityHRhs_def (m : ℕ) (hm : 1 ≤ m) : aiIdentityHRhs m hm = termListProd
    ((List.finRange m).map fun i ↦ addTerm (.var ⟨i.1, by omega⟩) (.var ⟨m + i.1, by omega⟩))
    (by simp; omega) := (rfl)
/-- Constant-free homogeneous mixing equation `(H_m)` on `Fin (2 * m)` for `1 ≤ m`. -/
def aiIdentityH (m : ℕ) (hm : 1 ≤ m) : addIdempSemiring.FinEquation :=
  ⟨2 * m, aiIdentityHLhs m hm, aiIdentityHRhs m hm⟩
theorem aiIdentityH_def (m : ℕ) (hm : 1 ≤ m) :
    aiIdentityH m hm = ⟨2 * m, aiIdentityHLhs m hm, aiIdentityHRhs m hm⟩ := (rfl)
/-- Homogeneous mixing identity `(H_m)` in `aiZeroLang` for `1 ≤ m` (`0 ≈ 0` when `m = 0`). -/
def identityH (m : ℕ) : aiZeroLang.FinEquation :=
  if hm : 1 ≤ m then liftFinEq (aiIdentityH m hm) else ⟨0, zeroTerm, zeroTerm⟩
theorem identityH_def (m : ℕ) : identityH m =
    if hm : 1 ≤ m then liftFinEq (aiIdentityH m hm) else ⟨0, zeroTerm, zeroTerm⟩ := (rfl)
@[simp, grind =] theorem identityH_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    identityH m = liftFinEq (aiIdentityH m hm) := by rw [identityH_def, dite_eq_left hm]
@[simp, grind =] theorem identityH_zero : identityH 0 = ⟨0, zeroTerm, zeroTerm⟩ := (rfl)

/-- Finite identity basis `B_m = C ∪ {(N_m), (H_m)}` for `IntervalSemiringFin m` (`m ≥ 1`). -/
def basisFin (m : ℕ) : Finset aiZeroLang.FinEquation := basisC ∪ {identityN m, identityH m}
theorem basisFin_def (m : ℕ) : basisFin m = basisC ∪ {identityN m, identityH m} := (rfl)
theorem mem_basisFin_iff {m : ℕ} {e : aiZeroLang.FinEquation} :
    e ∈ basisFin m ↔ e ∈ basisC ∨ e = identityN m ∨ e = identityH m := by simp [basisFin_def]; tauto
theorem basisC_subset_basisFin (m : ℕ) : basisC ⊆ basisFin m := Finset.subset_union_left
theorem coe_basisC_subset_basisFin (m : ℕ) :
    (basisC : Set aiZeroLang.FinEquation) ⊆ (basisFin m : Set aiZeroLang.FinEquation) :=
  Finset.coe_subset.mpr (basisC_subset_basisFin m)
theorem identityN_mem_basisFin (m : ℕ) : identityN m ∈ basisFin m := by simp [basisFin_def]
theorem identityH_mem_basisFin (m : ℕ) : identityH m ∈ basisFin m := by simp [basisFin_def]

/-- Square-zero identity `x^2 ≈ 0` in `(J)`. -/
def identityJ2 : aiZeroLang.FinEquation := ⟨1, liftTerm (mulTerm (.var 0) (.var 0)), zeroTerm⟩
theorem identityJ2_def : identityJ2 = ⟨1, liftTerm (mulTerm (.var 0) (.var 0)), zeroTerm⟩ := (rfl)
/-- Alternating-product identity `xyx ≈ 0` in `(J)`. -/
def identityJ3 : aiZeroLang.FinEquation :=
  ⟨2, liftTerm (mulTerm (mulTerm (.var 0) (.var 1)) (.var 0)), zeroTerm⟩
theorem identityJ3_def :
    identityJ3 = ⟨2, liftTerm (mulTerm (mulTerm (.var 0) (.var 1)) (.var 0)), zeroTerm⟩ := (rfl)
/-- Cycle-elimination identity pair `(J) = {x^2 ≈ 0, xyx ≈ 0}`. -/
def identitiesJ : Finset aiZeroLang.FinEquation := {identityJ2, identityJ3}
theorem identitiesJ_def : identitiesJ = {identityJ2, identityJ3} := (rfl)
@[simp, grind =] theorem mem_identitiesJ_iff {e : aiZeroLang.FinEquation} :
    e ∈ identitiesJ ↔ e = identityJ2 ∨ e = identityJ3 := by simp [identitiesJ_def]
/-- Finite identity basis `B_∞ = C ∪ (J)` for `IntervalSemiringInf`. -/
def basisInf : Finset aiZeroLang.FinEquation := basisC ∪ identitiesJ
theorem basisInf_def : basisInf = basisC ∪ identitiesJ := (rfl)
theorem mem_basisInf_iff {e : aiZeroLang.FinEquation} :
    e ∈ basisInf ↔ e ∈ basisC ∨ e = identityJ2 ∨ e = identityJ3 := by simp [basisInf_def]
theorem basisC_subset_basisInf : basisC ⊆ basisInf := Finset.subset_union_left
theorem coe_basisC_subset_basisInf :
    (basisC : Set aiZeroLang.FinEquation) ⊆ (basisInf : Set aiZeroLang.FinEquation) :=
  Finset.coe_subset.mpr basisC_subset_basisInf
theorem identityJ2_mem_basisInf : identityJ2 ∈ basisInf := by simp [basisInf_def]
theorem identityJ3_mem_basisInf : identityJ3 ∈ basisInf := by simp [basisInf_def]

/-! ### 2. Syntactic Zero-Reduction and Word-Context Derivation Lemmas -/

private lemma derives_subst_of_eq {E : Set aiZeroLang.FinEquation} {n : ℕ}
    {s t : aiZeroLang.Term (Fin n)} {e : aiZeroLang.FinEquation} (he : e ∈ E)
    (hdef : e = ⟨n, s, t⟩) {α : Type*} (σ : Fin n → aiZeroLang.Term α) :
    Derives E (s.subst σ) (t.subst σ) := by subst hdef; exact (Derives.of_mem_self he).subst σ

/-- Left zero-addition reduction `0 + t ≈ 0` from `zeroLaws`. -/
theorem derives_add_zero_left {α : Type*} {E : Set aiZeroLang.FinEquation}
    (hZ : (zeroLaws : Set aiZeroLang.FinEquation) ⊆ E) (t : aiZeroLang.Term α) :
    Derives E (addTerm₀ zeroTerm t) zeroTerm := by
  simpa using derives_subst_of_eq (hZ (Finset.mem_coe.mpr (by simp))) zeroAddEq_def ![t]
/-- Right zero-addition reduction `t + 0 ≈ 0` from `aiZeroAiAxioms` and `zeroLaws`. -/
theorem derives_add_zero_right {α : Type*} {E : Set aiZeroLang.FinEquation}
    (hAi : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E)
    (hZ : (zeroLaws : Set aiZeroLang.FinEquation) ⊆ E) (t : aiZeroLang.Term α) :
    Derives E (addTerm₀ t zeroTerm) zeroTerm :=
  ((derives_aiZeroAiAxioms_add_comm t zeroTerm).mono hAi).trans (derives_add_zero_left hZ t)
/-- Left zero-multiplication reduction `0 * t ≈ 0` from `zeroLaws`. -/
theorem derives_mul_zero_left {α : Type*} {E : Set aiZeroLang.FinEquation}
    (hZ : (zeroLaws : Set aiZeroLang.FinEquation) ⊆ E) (t : aiZeroLang.Term α) :
    Derives E (mulTerm₀ zeroTerm t) zeroTerm := by
  simpa using derives_subst_of_eq (hZ (Finset.mem_coe.mpr (by simp))) zeroMulEq_def ![t]
/-- Right zero-multiplication reduction `t * 0 ≈ 0` from `zeroLaws`. -/
theorem derives_mul_zero_right {α : Type*} {E : Set aiZeroLang.FinEquation}
    (hZ : (zeroLaws : Set aiZeroLang.FinEquation) ⊆ E) (t : aiZeroLang.Term α) :
    Derives E (mulTerm₀ t zeroTerm) zeroTerm := by
  simpa using derives_subst_of_eq (hZ (Finset.mem_coe.mpr (by simp))) mulZeroEq_def ![t]
theorem derives_basisC_add_zero_left {α : Type*} (t : aiZeroLang.Term α) :
    Derives (basisC : Set aiZeroLang.FinEquation) (addTerm₀ zeroTerm t) zeroTerm :=
  derives_add_zero_left coe_zeroLaws_subset_basisC t
theorem derives_basisC_add_zero_right {α : Type*} (t : aiZeroLang.Term α) :
    Derives (basisC : Set aiZeroLang.FinEquation) (addTerm₀ t zeroTerm) zeroTerm :=
  derives_add_zero_right coe_aiZeroAiAxioms_subset_basisC coe_zeroLaws_subset_basisC t
theorem derives_basisC_mul_zero_left {α : Type*} (t : aiZeroLang.Term α) :
    Derives (basisC : Set aiZeroLang.FinEquation) (mulTerm₀ zeroTerm t) zeroTerm :=
  derives_mul_zero_left coe_zeroLaws_subset_basisC t
theorem derives_basisC_mul_zero_right {α : Type*} (t : aiZeroLang.Term α) :
    Derives (basisC : Set aiZeroLang.FinEquation) (mulTerm₀ t zeroTerm) zeroTerm :=
  derives_mul_zero_right coe_zeroLaws_subset_basisC t

/-- Every term containing `0` reduces to `0` modulo `aiZeroAiAxioms` and `zeroLaws`. -/
theorem derives_zeroTerm_of_hasZeroSym {α : Type*} {E : Set aiZeroLang.FinEquation}
    (hAi : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E)
    (hZ : (zeroLaws : Set aiZeroLang.FinEquation) ⊆ E) {t : aiZeroLang.Term α}
    (ht : hasZeroSym t) : Derives E t zeroTerm := by
  induction t using term_ind₀ with
  | var a => exact (hasZeroSym_var a ht).elim
  | zero => exact Derives.refl zeroTerm
  | add t₁ t₂ ih₁ ih₂ =>
    rcases (hasZeroSym_addTerm₀ t₁ t₂).mp ht with h₁ | h₂
    · exact (derives_addTerm₀ (ih₁ h₁) (.refl t₂)).trans (derives_add_zero_left hZ t₂)
    · exact (derives_addTerm₀ (.refl t₁) (ih₂ h₂)).trans (derives_add_zero_right hAi hZ t₁)
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases (hasZeroSym_mulTerm₀ t₁ t₂).mp ht with h₁ | h₂
    · exact (derives_mulTerm₀ (ih₁ h₁) (.refl t₂)).trans (derives_mul_zero_left hZ t₂)
    · exact (derives_mulTerm₀ (.refl t₁) (ih₂ h₂)).trans (derives_mul_zero_right hZ t₁)
theorem derives_basisC_zeroTerm_of_hasZeroSym {α : Type*} {t : aiZeroLang.Term α}
    (ht : hasZeroSym t) : Derives (basisC : Set aiZeroLang.FinEquation) t zeroTerm :=
  derives_zeroTerm_of_hasZeroSym coe_aiZeroAiAxioms_subset_basisC coe_zeroLaws_subset_basisC ht

/-- If `t ≈ t + s` and `s ≈ 0`, then `t ≈ 0` modulo `aiZeroAiAxioms` and `zeroLaws`. -/
theorem derives_zero_of_absorb_zero {α : Type*} {E : Set aiZeroLang.FinEquation}
    (hAi : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E)
    (hZ : (zeroLaws : Set aiZeroLang.FinEquation) ⊆ E) {t s : aiZeroLang.Term α}
    (habs : Derives E t (addTerm₀ t s)) (hs0 : Derives E s zeroTerm) : Derives E t zeroTerm :=
  (habs.trans (derives_addTerm₀ (.refl t) hs0)).trans (derives_add_zero_right hAi hZ t)
/-- If `q ∈ P` and `wordZeroTerm q ≈ 0`, then `polyZeroTerm P hP ≈ 0`. -/
theorem derives_polyZeroTerm_zero_of_mem_zero {α : Type u} {E : Set aiZeroLang.FinEquation}
    (hAi : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E)
    (hZ : (zeroLaws : Set aiZeroLang.FinEquation) ⊆ E) {P : Finset (FreeSemigroup α)}
    (hP : P.Nonempty) {q : FreeSemigroup α} (hq : q ∈ P)
    (hq0 : Derives E (wordZeroTerm q) zeroTerm) : Derives E (polyZeroTerm P hP) zeroTerm :=
  derives_zero_of_absorb_zero hAi hZ
    ((derives_aiZeroAiAxioms_polyZeroTerm_add_of_mem hP hq).mono hAi) hq0
/-- If `p, q ∈ P` satisfy `wordZeroTerm p + wordZeroTerm q ≈ 0`, then `polyZeroTerm P hP ≈ 0`. -/
theorem derives_polyZeroTerm_zero_of_pair_zero {α : Type u} {E : Set aiZeroLang.FinEquation}
    (hAi : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E)
    (hZ : (zeroLaws : Set aiZeroLang.FinEquation) ⊆ E) {P : Finset (FreeSemigroup α)}
    (hP : P.Nonempty) {p q : FreeSemigroup α} (hp : p ∈ P) (hq : q ∈ P)
    (hpq0 : Derives E (addTerm₀ (wordZeroTerm p) (wordZeroTerm q)) zeroTerm) :
    Derives E (polyZeroTerm P hP) zeroTerm :=
  derives_zero_of_absorb_zero hAi hZ ((((derives_aiZeroAiAxioms_polyZeroTerm_add_of_mem hP hq).mono
    hAi).trans (derives_addTerm₀ ((derives_aiZeroAiAxioms_polyZeroTerm_add_of_mem hP hp).mono hAi)
    (.refl _))).trans ((derives_aiZeroAiAxioms_add_assoc _ _ _).mono hAi)) hpq0
/-- Combining two absorptions `t ≈ t + a` and `t ≈ t + b` yields `t ≈ t + (a + b)`. -/
theorem derives_absorb_add {α : Type*} {E : Set aiZeroLang.FinEquation}
    (hAi : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E) {t a b : aiZeroLang.Term α}
    (ha : Derives E t (addTerm₀ t a)) (hb : Derives E t (addTerm₀ t b)) :
    Derives E t (addTerm₀ t (addTerm₀ a b)) :=
  (hb.trans (derives_addTerm₀ ha (.refl b))).trans
    ((derives_aiZeroAiAxioms_add_assoc t a b).mono hAi)
/-- Chaining `t ≈ t + a` with `a ≈ a + b` yields `t ≈ t + b`. -/
theorem derives_absorb_of_absorb_step {α : Type*} {E : Set aiZeroLang.FinEquation}
    (hAi : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E) {t a b : aiZeroLang.Term α}
    (hta : Derives E t (addTerm₀ t a)) (hab : Derives E a (addTerm₀ a b)) :
    Derives E t (addTerm₀ t b) :=
  (hta.trans (derives_addTerm₀ (.refl t) hab)).trans
    (((derives_aiZeroAiAxioms_add_assoc t a b).symm.mono hAi).trans
      (derives_addTerm₀ hta.symm (.refl b)))

/-- Zero-reduction of a wrapped word: if `wordZeroTerm u ≈ 0`, then
`wordZeroTerm (wrapList l u r) ≈ 0` for all `l r : List α`. -/
theorem derives_wrapList_wordZeroTerm_zero {α : Type u} {E : Set aiZeroLang.FinEquation}
    (hAi : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E)
    (hZ : (zeroLaws : Set aiZeroLang.FinEquation) ⊆ E) {u : FreeSemigroup α}
    (hu : Derives E (wordZeroTerm u) zeroTerm) (l r : List α) :
    Derives E (wordZeroTerm (FreeSemigroup.wrapList l u r)) zeroTerm := by
  have hp : Derives E (wordZeroTerm (FreeSemigroup.prependList l u)) zeroTerm := by
    by_cases hl : l = []
    · subst hl; exact hu
    · rw [show FreeSemigroup.prependList l u = FreeSemigroup.ofList l hl * u from
        FreeSemigroup.toList_injective (by simp)]
      exact ((derives_aiZeroAiAxioms_wordZeroTerm_mul (.ofList l hl) u).mono hAi).trans
        ((derives_mulTerm₀ (.refl _) hu).trans (derives_mul_zero_right hZ _))
  rw [FreeSemigroup.wrapList_def]; by_cases hr : r = []
  · subst hr; rwa [show FreeSemigroup.appendList (FreeSemigroup.prependList l u) [] =
      FreeSemigroup.prependList l u from FreeSemigroup.toList_injective (by simp)]
  · rw [show FreeSemigroup.appendList (FreeSemigroup.prependList l u) r =
      FreeSemigroup.prependList l u * FreeSemigroup.ofList r hr from
      FreeSemigroup.toList_injective (by simp)]
    exact ((derives_aiZeroAiAxioms_wordZeroTerm_mul _ (.ofList r hr)).mono hAi).trans
      ((derives_mulTerm₀ hp (.refl _)).trans (derives_mul_zero_left hZ _))

private def listOrDefaultTerm {α : Type*} (l : List α) (d : addIdempSemiring.Term α) :
    addIdempSemiring.Term α := if hl : l = [] then d else (FreeSemigroup.ofList l hl).toTerm
private lemma mulFinset_singleton {α : Type*} [DecidableEq α] (a b : FreeSemigroup α) :
    AddIdempSemiring.mulFinset {a} {b} = {a * b} := by
  ext z; simp [AddIdempSemiring.mem_mulFinset, eq_comm]
private lemma wordSupport_optWrapTerm_list {α : Type*} [DecidableEq α] (l : List α)
    (w : FreeSemigroup α) (r : List α) (d : addIdempSemiring.Term α) :
    (optWrapTerm (!l.isEmpty) (!r.isEmpty) (listOrDefaultTerm l d) w.toTerm
      (listOrDefaultTerm r d)).wordSupport = {FreeSemigroup.wrapList l w r} := by
  by_cases hl : l = [] <;> by_cases hr : r = []
  · subst hl hr; simp [Term.wordSupport_toTerm]
  · subst hl; simp only [List.isEmpty_nil, Bool.not_true, List.isEmpty_eq_false_iff.mpr hr,
      Bool.not_false, optWrapTerm_ft, listOrDefaultTerm, dite_eq_right, hr, not_false_eq_true,
      Term.wordSupport_mulTerm, Term.wordSupport_toTerm, mulFinset_singleton]
    exact congrArg singleton (FreeSemigroup.toList_injective (by simp))
  · subst hr; simp only [List.isEmpty_eq_false_iff.mpr hl, Bool.not_false, List.isEmpty_nil,
      Bool.not_true, optWrapTerm_tf, listOrDefaultTerm, dite_eq_right, hl, not_false_eq_true,
      Term.wordSupport_mulTerm, Term.wordSupport_toTerm, mulFinset_singleton]
    exact congrArg singleton (FreeSemigroup.toList_injective (by simp))
  · simp only [List.isEmpty_eq_false_iff.mpr hl, List.isEmpty_eq_false_iff.mpr hr, Bool.not_false,
      optWrapTerm_tt, listOrDefaultTerm, dite_eq_right, hl, hr, not_false_eq_true,
      Term.wordSupport_mulTerm, Term.wordSupport_toTerm, mulFinset_singleton]
    exact congrArg singleton (FreeSemigroup.toList_injective (by simp [List.append_assoc]))
private lemma derives_basisC_of_lift_wordSupport {α : Type u} [DecidableEq α]
    {s₁ s₂ : addIdempSemiring.Term α} (hws : s₁.wordSupport = s₂.wordSupport) :
    Derives (basisC : Set aiZeroLang.FinEquation) (liftTerm s₁) (liftTerm s₂) :=
  (derives_aiZeroAiAxioms_of_derives_aiAxioms
    (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq hws)).mono coe_aiZeroAiAxioms_subset_basisC

/-- Word-context splicing derivation from `(M)` in `basisC`. -/
theorem derives_basisC_splice_M {α : Type u} (l₁ r₁ l₂ r₂ : List α) (x : α) :
    let w₁ := FreeSemigroup.wrapList l₁ (.of x) r₁
    let w₂ := FreeSemigroup.wrapList l₂ (.of x) r₂
    let w₃ := FreeSemigroup.wrapList l₁ (.of x) r₂
    Derives (basisC : Set aiZeroLang.FinEquation) (addTerm₀ (wordZeroTerm w₁) (wordZeroTerm w₂))
      (addTerm₀ (addTerm₀ (wordZeroTerm w₁) (wordZeroTerm w₂)) (wordZeroTerm w₃)) := by
  classical
  intro w₁ w₂ w₃; let d : addIdempSemiring.Term α := (.of x : FreeSemigroup α).toTerm
  let σ : Fin 5 → addIdempSemiring.Term α := ![d, listOrDefaultTerm l₁ d,
    listOrDefaultTerm r₁ d, listOrDefaultTerm l₂ d, listOrDefaultTerm r₂ d]
  have hstep : Derives (basisC : Set aiZeroLang.FinEquation)
      (liftTerm ((aiIdentityMLhs (!l₁.isEmpty) (!r₁.isEmpty) (!l₂.isEmpty) (!r₂.isEmpty)).subst
        σ))
      (liftTerm ((aiIdentityMRhs (!l₁.isEmpty) (!r₁.isEmpty) (!l₂.isEmpty) (!r₂.isEmpty)).subst
        σ)) := by
    rw [liftTerm_subst, liftTerm_subst]
    exact derives_subst_of_eq (Finset.mem_coe.mpr (identityM_mem_basisC _ _ _ _))
      (by rw [identityM_def, liftFinEq_def, aiIdentityM_def]) (fun i ↦ liftTerm (σ i))
  have hl := derives_basisC_of_lift_wordSupport (s₁ := addTerm w₁.toTerm w₂.toTerm)
    (s₂ := (aiIdentityMLhs _ _ _ _).subst σ) (by
      simp only [aiIdentityMLhs_def, subst_addTerm, subst_optWrapTerm, Term.subst,
        Term.wordSupport_addTerm, Term.wordSupport_toTerm]
      exact (congrArg₂ (· ∪ ·) (wordSupport_optWrapTerm_list l₁ (.of x) r₁ d)
        (wordSupport_optWrapTerm_list l₂ (.of x) r₂ d)).symm)
  have hr := derives_basisC_of_lift_wordSupport (s₁ := (aiIdentityMRhs _ _ _ _).subst σ)
    (s₂ := addTerm (addTerm w₁.toTerm w₂.toTerm) w₃.toTerm) (by
      simp only [aiIdentityMRhs_def, aiIdentityMLhs_def, subst_addTerm, subst_optWrapTerm,
        Term.subst, Term.wordSupport_addTerm, Term.wordSupport_toTerm]
      exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (wordSupport_optWrapTerm_list l₁ (.of x) r₁ d)
        (wordSupport_optWrapTerm_list l₂ (.of x) r₂ d))
        (wordSupport_optWrapTerm_list l₁ (.of x) r₂ d))
  simpa only [wordZeroTerm_def, liftTerm_addTerm] using (hl.trans hstep).trans hr

/-- Polynomial absorption form of `(M)` over `basisC`. -/
theorem derives_basisC_poly_absorb_M {α : Type u} {P : Finset (FreeSemigroup α)} (hP : P.Nonempty)
    (l₁ r₁ l₂ r₂ : List α) (x : α)
    (h₁ : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (FreeSemigroup.wrapList l₁ (.of x) r₁))))
    (h₂ : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (FreeSemigroup.wrapList l₂ (.of x) r₂)))) :
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (FreeSemigroup.wrapList l₁ (.of x) r₂))) :=
  derives_absorb_of_absorb_step coe_aiZeroAiAxioms_subset_basisC
    (derives_absorb_add coe_aiZeroAiAxioms_subset_basisC h₁ h₂)
    (derives_basisC_splice_M l₁ r₁ l₂ r₂ x)

/-- Word-context transitivity derivation from `(R)` in `basisC`: `(uv + pv) + pq` absorbs `uq`. -/
theorem derives_basisC_trans_R {α : Type u} (u v p q : FreeSemigroup α) :
    let lhs := addTerm₀ (addTerm₀ (wordZeroTerm (u * v)) (wordZeroTerm (p * v)))
      (wordZeroTerm (p * q))
    Derives (basisC : Set aiZeroLang.FinEquation) lhs (addTerm₀ lhs (wordZeroTerm (u * q))) := by
  classical
  intro lhs; let σ : Fin 4 → addIdempSemiring.Term α := ![u.toTerm, v.toTerm, p.toTerm, q.toTerm]
  have hstep : Derives (basisC : Set aiZeroLang.FinEquation) (liftTerm (aiIdentityRLhs.subst σ))
      (liftTerm ((addTerm aiIdentityRLhs (mulTerm (.var 0) (.var 3))).subst σ)) := by
    rw [liftTerm_subst, liftTerm_subst]
    exact derives_subst_of_eq (Finset.mem_coe.mpr identityR_mem_basisC)
      (by rw [identityR_def, liftFinEq_def, aiIdentityR_def]) (fun i ↦ liftTerm (σ i))
  let lt := addTerm (addTerm (u * v).toTerm (p * v).toTerm) (p * q).toTerm
  simpa only [lhs, lt, wordZeroTerm_def, liftTerm_addTerm] using
    (derives_basisC_of_lift_wordSupport (s₁ := lt) (s₂ := aiIdentityRLhs.subst σ) (by
      simp [lt, aiIdentityRLhs_def, subst_addTerm, subst_mulTerm, Term.wordSupport_addTerm,
        Term.wordSupport_mulTerm, Term.wordSupport_toTerm, mulFinset_singleton, σ])).trans
      (hstep.trans (derives_basisC_of_lift_wordSupport
        (s₁ := (addTerm aiIdentityRLhs (mulTerm (.var 0) (.var 3))).subst σ)
        (s₂ := addTerm lt (u * q).toTerm) (by
          simp [lt, aiIdentityRLhs_def, subst_addTerm, subst_mulTerm, Term.wordSupport_addTerm,
            Term.wordSupport_mulTerm, Term.wordSupport_toTerm, mulFinset_singleton, σ])))

/-- Polynomial absorption form of `(R)` over `basisC`. -/
theorem derives_basisC_poly_absorb_R {α : Type u} {P : Finset (FreeSemigroup α)} (hP : P.Nonempty)
    (u v p q : FreeSemigroup α)
    (huv : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (u * v))))
    (hpv : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (p * v))))
    (hpq : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (p * q)))) :
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (u * q))) :=
  derives_absorb_of_absorb_step coe_aiZeroAiAxioms_subset_basisC
    (derives_absorb_add coe_aiZeroAiAxioms_subset_basisC
      (derives_absorb_add coe_aiZeroAiAxioms_subset_basisC huv hpv) hpq)
    (derives_basisC_trans_R u v p q)

private lemma derives_basisC_conflict_wrap {α : Type u} [DecidableEq α]
    (l₁ r₁ l₂ r₂ : List α) (x : α) {e : aiZeroLang.FinEquation} (he : e ∈ basisC)
    (s : addIdempSemiring.Term (Fin 4)) (hs : e = ⟨4, liftTerm s, zeroTerm⟩)
    (σ : Fin 4 → addIdempSemiring.Term α)
    (hws : (s.subst σ).wordSupport =
      {FreeSemigroup.wrapList l₁ (.of x) r₁, FreeSemigroup.wrapList l₂ (.of x) r₂}) :
    Derives (basisC : Set aiZeroLang.FinEquation)
      (addTerm₀ (wordZeroTerm (FreeSemigroup.wrapList l₁ (.of x) r₁))
        (wordZeroTerm (FreeSemigroup.wrapList l₂ (.of x) r₂))) zeroTerm := by
  have hstep : Derives (basisC : Set aiZeroLang.FinEquation) (liftTerm (s.subst σ)) zeroTerm := by
    simpa [liftTerm_subst, subst_zeroTerm] using
      derives_subst_of_eq (Finset.mem_coe.mpr he) hs (fun i ↦ liftTerm (σ i))
  rw [wordZeroTerm_def, wordZeroTerm_def, ← liftTerm_addTerm]
  refine (derives_basisC_of_lift_wordSupport ?_).trans hstep
  rw [Term.wordSupport_addTerm, Term.wordSupport_toTerm, Term.wordSupport_toTerm, hws]; ext; simp

/-- Left boundary conflict derivation from `(L)` in `basisC`: `xu + vxz ≈ 0`. -/
theorem derives_basisC_conflict_L {α : Type u} (x : α) (u : List α) (v : FreeSemigroup α)
    (z : List α) : Derives (basisC : Set aiZeroLang.FinEquation)
      (addTerm₀ (wordZeroTerm (FreeSemigroup.appendList (.of x) u))
        (wordZeroTerm (FreeSemigroup.wrapList v.toList (.of x) z))) zeroTerm := by
  classical
  let d : addIdempSemiring.Term α := (.of x : FreeSemigroup α).toTerm
  rw [show FreeSemigroup.appendList (.of x) u = FreeSemigroup.wrapList [] (.of x) u from
    FreeSemigroup.toList_injective (by simp)]
  refine derives_basisC_conflict_wrap [] u v.toList z x (identityL_mem_basisC _ _)
    (aiIdentityLLhs (!u.isEmpty) (!z.isEmpty)) (identityL_def _ _)
    ![d, listOrDefaultTerm u d, v.toTerm, listOrDefaultTerm z d] ?_
  have h1 := wordSupport_optWrapTerm_list [] (.of x) u d
  have h2 := wordSupport_optWrapTerm_list v.toList (.of x) z d
  have hv : listOrDefaultTerm v.toList d = v.toTerm := by simp [listOrDefaultTerm, v.toList_ne_nil]
  rw [List.isEmpty_nil, Bool.not_true] at h1
  rw [List.isEmpty_eq_false_iff.mpr v.toList_ne_nil, Bool.not_false, hv] at h2
  simp only [aiIdentityLLhs_def, subst_addTerm, subst_optWrapTerm, Term.subst,
    Term.wordSupport_addTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show optWrapTerm false (!u.isEmpty) (listOrDefaultTerm u d) d (listOrDefaultTerm u d) =
    optWrapTerm false (!u.isEmpty) (listOrDefaultTerm [] d) d (listOrDefaultTerm u d) by
      cases (!u.isEmpty) <;> rfl, h1, h2]; ext; simp [or_comm]

/-- Right boundary conflict derivation from `(E)` in `basisC`: `ux + vxz ≈ 0`. -/
theorem derives_basisC_conflict_E {α : Type u} (x : α) (u v : List α) (z : FreeSemigroup α) :
    Derives (basisC : Set aiZeroLang.FinEquation)
      (addTerm₀ (wordZeroTerm (FreeSemigroup.prependList u (.of x)))
        (wordZeroTerm (FreeSemigroup.wrapList v (.of x) z.toList))) zeroTerm := by
  classical
  let d : addIdempSemiring.Term α := (.of x : FreeSemigroup α).toTerm
  rw [show FreeSemigroup.prependList u (.of x) = FreeSemigroup.wrapList u (.of x) [] from
    FreeSemigroup.toList_injective (by simp)]
  refine derives_basisC_conflict_wrap u [] v z.toList x (identityE_mem_basisC _ _)
    (aiIdentityELhs (!u.isEmpty) (!v.isEmpty)) (identityE_def _ _)
    ![d, listOrDefaultTerm u d, listOrDefaultTerm v d, z.toTerm] ?_
  have h1 := wordSupport_optWrapTerm_list u (.of x) [] d
  have h2 := wordSupport_optWrapTerm_list v (.of x) z.toList d
  have hz : listOrDefaultTerm z.toList d = z.toTerm := by simp [listOrDefaultTerm, z.toList_ne_nil]
  rw [List.isEmpty_nil, Bool.not_true] at h1
  rw [List.isEmpty_eq_false_iff.mpr z.toList_ne_nil, Bool.not_false, hz] at h2
  simp only [aiIdentityELhs_def, subst_addTerm, subst_optWrapTerm, Term.subst,
    Term.wordSupport_addTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show optWrapTerm (!u.isEmpty) false (listOrDefaultTerm u d) d (listOrDefaultTerm u d) =
    optWrapTerm (!u.isEmpty) false (listOrDefaultTerm u d) d (listOrDefaultTerm [] d) by
      cases (!u.isEmpty) <;> rfl, h1, h2]; ext; simp [or_comm]

/-! ### 3. Long-Word `(N_m)`, Repeated-Letter `(J)`, and Mixed-Word `(H_m)` Derivations -/

private lemma termListProd_cons {α : Type*} (t : addIdempSemiring.Term α)
    {ts : List (addIdempSemiring.Term α)} (hts : ts ≠ []) :
    termListProd (t :: ts) (List.cons_ne_nil t ts) = mulTerm t (termListProd ts hts) := by
  cases ts with | nil => exact (hts rfl).elim | cons _ _ => rfl
private lemma subst_termListProd {α β : Type*} (l : List (addIdempSemiring.Term α)) (hl : l ≠ [])
    (σ : α → addIdempSemiring.Term β) :
    (termListProd l hl).subst σ = termListProd (l.map (·.subst σ)) (by simp [hl]) := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons t ts ih => cases ts with
    | nil => simp [termListProd_singleton]
    | cons t₂ ts' => rw [termListProd_cons_cons, subst_mulTerm, ih (List.cons_ne_nil t₂ ts')]; rfl
private lemma wordSupport_termListProd_toTerm {α : Type*} [DecidableEq α] :
    ∀ (ws : List (FreeSemigroup α)) (hws : ws ≠ []),
      (termListProd (ws.map FreeSemigroup.toTerm) (by simpa using hws)).wordSupport =
        {AddIdempSemiring.listProd ws hws}
  | [], hws => (hws rfl).elim
  | [u], _ => by simp [termListProd_singleton, AddIdempSemiring.listProd_singleton]
  | u :: v :: vs, _ => by
    have ih := wordSupport_termListProd_toTerm (v :: vs) (List.cons_ne_nil v vs)
    change (termListProd (u.toTerm :: (v :: vs).map FreeSemigroup.toTerm) _).wordSupport = _
    rw [termListProd_cons u.toTerm (by simp), Term.wordSupport_mulTerm,
      Term.wordSupport_toTerm, ih, mulFinset_singleton, AddIdempSemiring.listProd_cons_cons]
private lemma listProd_map_of {α : Type*} : ∀ (l : List α) (hl : l ≠ []),
    AddIdempSemiring.listProd (l.map FreeSemigroup.of) (by simpa using hl) =
      FreeSemigroup.ofList l hl
  | [], hl => (hl rfl).elim
  | [_], _ => FreeSemigroup.toList_injective (by simp [AddIdempSemiring.listProd_singleton])
  | a :: b :: ts, _ => FreeSemigroup.toList_injective (by
    have ih := congrArg FreeSemigroup.toList (listProd_map_of (b :: ts) (List.cons_ne_nil b ts))
    simp only [FreeSemigroup.toList_ofList] at ih
    rw [show AddIdempSemiring.listProd ((a :: b :: ts).map FreeSemigroup.of) (by simp) =
      .of a * AddIdempSemiring.listProd ((b :: ts).map FreeSemigroup.of) (by simp) from
      AddIdempSemiring.listProd_cons_cons _ _ _, FreeSemigroup.toList_mul, FreeSemigroup.toList_of,
      ih]; simp)

/-- Long-word `(N_m)` derivation: every word `w` with `m + 1 ≤ w.length` reduces to `0`. -/
theorem derives_basisFin_word_zero_of_length_gt {α : Type u} {m : ℕ} {w : FreeSemigroup α}
    (hw : m + 1 ≤ w.length) :
    Derives (basisFin m : Set aiZeroLang.FinEquation) (wordZeroTerm w) zeroTerm := by
  classical
  have hwL : m + 1 ≤ w.toList.length := by rwa [FreeSemigroup.length_toList]
  have hdrop : w.toList.drop m ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
  let ws := (w.toList.take m).map FreeSemigroup.of ++ [FreeSemigroup.ofList (w.toList.drop m) hdrop]
  have hws_len : ws.length = m + 1 := by simp [ws, List.length_take]; omega
  have hws_ne : ws ≠ [] := List.ne_nil_of_length_pos (by omega)
  let σ : Fin (m + 1) → addIdempSemiring.Term α := fun i ↦ (ws[i.1]'(by omega)).toTerm
  have hstep : Derives (basisFin m : Set aiZeroLang.FinEquation)
      (liftTerm ((aiIdentityNLhs m).subst σ)) zeroTerm := by
    simpa [liftTerm_subst, subst_zeroTerm] using derives_subst_of_eq
      (Finset.mem_coe.mpr (identityN_mem_basisFin m)) (identityN_def m) (fun i ↦ liftTerm (σ i))
  have hprod : AddIdempSemiring.listProd ws hws_ne = w := by
    cases m with
    | zero => exact FreeSemigroup.toList_injective (by simp [ws])
    | succ k =>
      have htn : w.toList.take (k + 1) ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
      have hws' : AddIdempSemiring.listProd ws hws_ne =
          AddIdempSemiring.listProd ((w.toList.take (k + 1)).map FreeSemigroup.of) (by simp) *
            AddIdempSemiring.listProd [FreeSemigroup.ofList (w.toList.drop (k + 1)) hdrop]
              (by simp) := by
        simpa [ws] using AddIdempSemiring.listProd_append ((w.toList.take (k + 1)).map
          FreeSemigroup.of) [FreeSemigroup.ofList (w.toList.drop (k + 1)) hdrop] (by simp) (by simp)
      rw [hws', listProd_map_of _ htn, AddIdempSemiring.listProd_singleton]
      exact FreeSemigroup.toList_injective (by simp [List.take_append_drop])
  have hmap : (((List.finRange (m + 1)).map Term.var).map (·.subst σ)) =
      ws.map FreeSemigroup.toTerm := by apply List.ext_getElem <;> simp [hws_len, σ]
  refine Derives.trans ?_ hstep; rw [wordZeroTerm_def]
  refine (derives_aiZeroAiAxioms_of_derives_aiAxioms
    (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq ?_)).mono
    (coe_aiZeroAiAxioms_subset_basisC.trans (coe_basisC_subset_basisFin m))
  rw [aiIdentityNLhs_def, subst_termListProd, show termListProd (((List.finRange (m + 1)).map
    Term.var).map (·.subst σ)) (by simp) = termListProd (ws.map FreeSemigroup.toTerm)
    (by simpa using hws_ne) from by congr 1, wordSupport_termListProd_toTerm ws hws_ne, hprod,
    Term.wordSupport_toTerm]

/-- Repeated-letter `(J)` derivation: `l x mid x r ≈ 0` modulo `basisInf`. -/
theorem derives_basisInf_word_zero_of_repeat {α : Type u} (x : α) (l mid r : List α) :
    Derives (basisInf : Set aiZeroLang.FinEquation)
      (wordZeroTerm (FreeSemigroup.wrapList l (FreeSemigroup.appendList (.of x) (mid ++ [x])) r))
      zeroTerm := by
  have hAi := coe_aiZeroAiAxioms_subset_basisC.trans coe_basisC_subset_basisInf
  refine derives_wrapList_wordZeroTerm_zero hAi
    (coe_zeroLaws_subset_basisC.trans coe_basisC_subset_basisInf) ?_ l r
  by_cases hmid : mid = []
  · subst hmid; rw [show FreeSemigroup.appendList (.of x) ([] ++ [x]) = .of x * .of x from
      FreeSemigroup.toList_injective (by simp)]
    have hj2 := derives_subst_of_eq (Finset.mem_coe.mpr identityJ2_mem_basisInf) identityJ2_def
      ![(.var x : aiZeroLang.Term α)]
    simp only [liftTerm_mulTerm, liftTerm_var, subst_mulTerm₀, Term.subst,
      Matrix.cons_val_zero, subst_zeroTerm] at hj2
    have hm := (derives_aiZeroAiAxioms_wordZeroTerm_mul (.of x) (.of x)).mono hAi
    rw [wordZeroTerm_of] at hm; exact hm.trans hj2
  · let u := FreeSemigroup.ofList mid hmid
    rw [show FreeSemigroup.appendList (.of x) (mid ++ [x]) = (.of x * u) * .of x from
      FreeSemigroup.toList_injective (by simp [u])]
    have hj3 := derives_subst_of_eq (Finset.mem_coe.mpr identityJ3_mem_basisInf) identityJ3_def
      ![(.var x : aiZeroLang.Term α), wordZeroTerm u]
    simp only [liftTerm_mulTerm, liftTerm_var, subst_mulTerm₀, Term.subst,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, subst_zeroTerm] at hj3
    have hm₁ := (derives_aiZeroAiAxioms_wordZeroTerm_mul (.of x * u) (.of x)).mono hAi
    have hm₂ := (derives_aiZeroAiAxioms_wordZeroTerm_mul (.of x) u).mono hAi
    rw [wordZeroTerm_of] at hm₁ hm₂
    exact (hm₁.trans (derives_mulTerm₀ hm₂ (.refl _))).trans hj3

private lemma exists_decomp_of_not_nodup {α : Type*} :
    ∀ {L : List α}, ¬ L.Nodup → ∃ (l mid r : List α) (x : α), L = l ++ (x :: (mid ++ [x])) ++ r
  | [], h => (h List.nodup_nil).elim
  | a :: tail, h => by
    rw [List.nodup_cons, not_and_or] at h; rcases h with ha | htail
    · obtain ⟨mid, r, hmr⟩ := List.append_of_mem (Classical.not_not.mp ha)
      exact ⟨[], mid, r, a, by simp [hmr, List.append_assoc]⟩
    · obtain ⟨l, mid, r, x, hd⟩ := exists_decomp_of_not_nodup htail
      exact ⟨a :: l, mid, r, x, by simp [hd, List.append_assoc]⟩

/-- Any non-linear word (`¬ w.toList.Nodup`) reduces to `0` modulo `basisInf`. -/
theorem derives_basisInf_word_zero_of_not_nodup {α : Type u} {w : FreeSemigroup α}
    (hw : ¬ w.toList.Nodup) :
    Derives (basisInf : Set aiZeroLang.FinEquation) (wordZeroTerm w) zeroTerm := by
  obtain ⟨l, mid, r, x, hd⟩ := exists_decomp_of_not_nodup hw
  rw [show w = FreeSemigroup.wrapList l (FreeSemigroup.appendList (.of x) (mid ++ [x])) r from
    FreeSemigroup.toList_injective (by simp [hd, List.append_assoc])]
  exact derives_basisInf_word_zero_of_repeat x l mid r

/-- Substitution mapping the `2 * m` variables of `aiIdentityH m` to the letters of `u` and `v`. -/
def mixSubst {α : Type*} {m : ℕ} (u v : FreeSemigroup α) (hu : u.length = m) (hv : v.length = m)
    (k : Fin (2 * m)) : addIdempSemiring.Term α :=
  if hk : k.1 < m then .var (u.toList[k.1]'(by rw [FreeSemigroup.length_toList, hu]; exact hk))
  else .var (v.toList[k.1 - m]'(by rw [FreeSemigroup.length_toList, hv]; omega))
theorem mixSubst_def {α : Type*} {m : ℕ} (u v : FreeSemigroup α) (hu : u.length = m)
    (hv : v.length = m) (k : Fin (2 * m)) : mixSubst u v hu hv k = if hk : k.1 < m then
    .var (u.toList[k.1]'(by rw [FreeSemigroup.length_toList, hu]; exact hk))
  else .var (v.toList[k.1 - m]'(by rw [FreeSemigroup.length_toList, hv]; omega)) := (rfl)

private def pairAddTerms {α : Type*} (xs ys : List α) : List (addIdempSemiring.Term α) :=
  List.zipWith (fun a b ↦ addTerm (.var a) (.var b)) xs ys
private lemma pairAddTerms_ne_nil {α : Type*} {xs ys : List α} (hxy : xs.length = ys.length)
    (hne : xs ≠ []) : pairAddTerms xs ys ≠ [] := List.ne_nil_of_length_pos (by
  simp [pairAddTerms, List.length_zipWith, ← hxy, List.length_pos_iff_ne_nil.mpr hne])

private lemma mem_wordSupport_zipWith_pairAdd {α : Type*} [DecidableEq α] :
    ∀ (xs ys : List α) (hxy : xs.length = ys.length) (hne : xs ≠ []) {w : FreeSemigroup α},
      w ∈ (termListProd (pairAddTerms xs ys) (pairAddTerms_ne_nil hxy hne)).wordSupport ↔
      ∃ hlen : w.toList.length = xs.length, ∀ (i : ℕ) (hi : i < xs.length),
        w.toList[i]'(hlen ▸ hi) = xs[i]'hi ∨ w.toList[i]'(hlen ▸ hi) = ys[i]'(hxy ▸ hi)
  | [], _, _, hne, _ => (hne rfl).elim
  | [a], ys, hxy, _, w => by
    rcases ys with _ | ⟨b, _ | _⟩ <;> simp at hxy
    simp only [pairAddTerms, List.zipWith_cons_cons, List.zipWith_nil_left,
      termListProd_singleton, Term.wordSupport_addTerm, Term.wordSupport_var, Finset.mem_union,
      Finset.mem_singleton, List.length_singleton]
    constructor
    · rintro (rfl | rfl) <;> refine ⟨by simp, fun i hi ↦ ?_⟩ <;>
        rcases Nat.lt_one_iff.mp hi with rfl <;> simp
    · rintro ⟨hlen, h0⟩; rcases w with ⟨c, tail⟩
      obtain rfl : tail = [] := List.length_eq_zero_iff.mp (by
        simpa [FreeSemigroup.toList_def] using hlen)
      have hc := h0 0 Nat.zero_lt_one; simp only [FreeSemigroup.toList_def, List.getElem_cons_zero]
        at hc
      rcases hc with rfl | rfl <;> [left; right] <;> rfl
  | a :: a' :: s₁, ys, hxy, _, w => by
    rcases ys with _ | ⟨b, _ | ⟨b', s₂⟩⟩ <;> try (simp at hxy; done)
    have hxy' : (a' :: s₁).length = (b' :: s₂).length := Nat.succ.inj hxy
    have hne' : a' :: s₁ ≠ [] := List.cons_ne_nil a' s₁
    let t' := termListProd (pairAddTerms (a' :: s₁) (b' :: s₂)) (pairAddTerms_ne_nil hxy' hne')
    change w ∈ (mulTerm (addTerm (.var a) (.var b)) t').wordSupport ↔ _
    rw [Term.wordSupport_mulTerm, Term.wordSupport_addTerm, Term.wordSupport_var,
      Term.wordSupport_var, AddIdempSemiring.mem_mulFinset]
    constructor
    · rintro ⟨u, hu, w', hw', rfl⟩
      obtain ⟨hw'len, hw'c⟩ :=
        (mem_wordSupport_zipWith_pairAdd (a' :: s₁) (b' :: s₂) hxy' hne').mp hw'
      rcases Finset.mem_union.mp hu with hu | hu <;> rw [Finset.mem_singleton] at hu <;>
        subst hu <;> refine ⟨by simp [hw'len], fun i hi ↦ ?_⟩ <;> cases i with
        | zero => simp | succ j => simpa using hw'c j (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hlen, hcoord⟩; rcases w with ⟨c, tail⟩
      have htn : tail.length = (a' :: s₁).length := by simpa [FreeSemigroup.toList_def] using hlen
      have hne_t : tail ≠ [] := List.ne_nil_of_length_pos (by rw [htn]; simp)
      let w' := FreeSemigroup.ofList tail hne_t
      have hw'_mem : w' ∈ t'.wordSupport :=
        (mem_wordSupport_zipWith_pairAdd (a' :: s₁) (b' :: s₂) hxy' hne').mpr
          ⟨by simp [w', htn], fun j hj ↦ by
            have h1 := hcoord (j + 1) (Nat.succ_lt_succ hj)
            simp only [FreeSemigroup.toList_def, List.getElem_cons_succ] at h1; simpa [w'] using h1⟩
      have hc := hcoord 0 (Nat.zero_lt_succ _)
      simp only [FreeSemigroup.toList_def, List.getElem_cons_zero] at hc
      rcases hc with rfl | rfl <;> refine ⟨.of c, by simp, w', hw'_mem,
        FreeSemigroup.toList_injective ?_⟩ <;>
        · rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, FreeSemigroup.toList_ofList]; rfl

/-- Exact characterization of `wordSupport` of the substituted RHS of `(H_m)`. -/
theorem mem_wordSupport_aiIdentityH_rhs_subst_iff {α : Type*} [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) {u v : FreeSemigroup α} (hu : u.length = m) (hv : v.length = m)
    {w : FreeSemigroup α} :
    w ∈ ((aiIdentityHRhs m hm).subst (mixSubst u v hu hv)).wordSupport ↔
      ∃ hw : w.length = m, ∀ (i : ℕ) (hi : i < m),
        w.toList[i]'(by rw [FreeSemigroup.length_toList, hw]; exact hi) =
          u.toList[i]'(by rw [FreeSemigroup.length_toList, hu]; exact hi) ∨
        w.toList[i]'(by rw [FreeSemigroup.length_toList, hw]; exact hi) =
          v.toList[i]'(by rw [FreeSemigroup.length_toList, hv]; exact hi) := by
  have hxy : u.toList.length = v.toList.length := by simp [hu, hv]
  have hmap : (((List.finRange m).map fun i : Fin m ↦
      addTerm (.var (⟨i.1, by omega⟩ : Fin (2 * m))) (.var ⟨m + i.1, by omega⟩)).map
      (·.subst (mixSubst u v hu hv))) = pairAddTerms u.toList v.toList := by
    apply List.ext_getElem; · simp [pairAddTerms, hu, hv]
    · intro i hi₁ _; have him : i < m := by simpa using hi₁
      simp [pairAddTerms, mixSubst_def, him, show ¬ m + i < m by omega, show m + i - m = i by omega]
  rw [aiIdentityHRhs_def, subst_termListProd, show termListProd ((((List.finRange m).map fun i :
    Fin m ↦ addTerm (.var (⟨i.1, by omega⟩ : Fin (2 * m))) (.var ⟨m + i.1, by omega⟩))).map
    (·.subst (mixSubst u v hu hv))) (by simp; omega) = termListProd (pairAddTerms u.toList v.toList)
    (pairAddTerms_ne_nil hxy u.toList_ne_nil) from by congr 1,
    mem_wordSupport_zipWith_pairAdd u.toList v.toList hxy u.toList_ne_nil]
  simp only [FreeSemigroup.length_toList, hu]

private lemma wordSupport_aiIdentityH_lhs_subst {α : Type*} [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) {u v : FreeSemigroup α} (hu : u.length = m) (hv : v.length = m) :
    ((aiIdentityHLhs m hm).subst (mixSubst u v hu hv)).wordSupport = {u, v} := by
  have hxs : (((List.finRange m).map fun i : Fin m ↦ (Term.var ⟨i.1, by omega⟩ :
      addIdempSemiring.Term (Fin (2 * m)))).map (·.subst (mixSubst u v hu hv))) =
      (u.toList.map FreeSemigroup.of).map FreeSemigroup.toTerm := by
    apply List.ext_getElem; · simp [hu]
    · intro i hi₁ _; simp [mixSubst_def, show i < m by simpa using hi₁]
  have hys : (((List.finRange m).map fun i : Fin m ↦ (Term.var ⟨m + i.1, by omega⟩ :
      addIdempSemiring.Term (Fin (2 * m)))).map (·.subst (mixSubst u v hu hv))) =
      (v.toList.map FreeSemigroup.of).map FreeSemigroup.toTerm := by
    apply List.ext_getElem; · simp [hv]
    · intro i hi₁ _; have him : i < m := by simpa using hi₁
      simp [mixSubst_def, show ¬ m + i < m by omega, show m + i - m = i by omega]
  rw [aiIdentityHLhs_def, subst_addTerm, subst_termListProd, subst_termListProd,
    Term.wordSupport_addTerm, show termListProd ((((List.finRange m).map fun i : Fin m ↦
    (Term.var ⟨i.1, by omega⟩ : addIdempSemiring.Term (Fin (2 * m))))).map
    (·.subst (mixSubst u v hu hv))) (by simp; omega) =
    termListProd ((u.toList.map FreeSemigroup.of).map FreeSemigroup.toTerm) (by simp) from
    by congr 1, show termListProd ((((List.finRange m).map fun i : Fin m ↦
    (Term.var ⟨m + i.1, by omega⟩ : addIdempSemiring.Term (Fin (2 * m))))).map
    (·.subst (mixSubst u v hu hv))) (by simp; omega) =
    termListProd ((v.toList.map FreeSemigroup.of).map FreeSemigroup.toTerm) (by simp) from
    by congr 1, wordSupport_termListProd_toTerm _ (by simp),
    wordSupport_termListProd_toTerm _ (by simp), listProd_map_of u.toList u.toList_ne_nil,
    listProd_map_of v.toList v.toList_ne_nil, FreeSemigroup.ofList_toList,
    FreeSemigroup.ofList_toList]; ext z; simp

/-- Mixed-word `(H_m)` derivation: `u + v` absorbs any length-`m` choice word `w`. -/
theorem derives_basisFin_add_mix_choice {α : Type u} {m : ℕ} (hm : 1 ≤ m)
    {u v w : FreeSemigroup α} (hu : u.length = m) (hv : v.length = m) (hw : w.length = m)
    (hchoice : ∀ (i : ℕ) (hi : i < m),
      w.toList[i]'(by rw [FreeSemigroup.length_toList, hw]; exact hi) =
        u.toList[i]'(by rw [FreeSemigroup.length_toList, hu]; exact hi) ∨
      w.toList[i]'(by rw [FreeSemigroup.length_toList, hw]; exact hi) =
        v.toList[i]'(by rw [FreeSemigroup.length_toList, hv]; exact hi)) :
    Derives (basisFin m : Set aiZeroLang.FinEquation)
      (addTerm₀ (wordZeroTerm u) (wordZeroTerm v))
      (addTerm₀ (addTerm₀ (wordZeroTerm u) (wordZeroTerm v)) (wordZeroTerm w)) := by
  classical
  have hAi := coe_aiZeroAiAxioms_subset_basisC.trans (coe_basisC_subset_basisFin m)
  let σ := mixSubst u v hu hv; let L := (aiIdentityHLhs m hm).subst σ
  let R := (aiIdentityHRhs m hm).subst σ
  have hH : Derives (basisFin m : Set aiZeroLang.FinEquation) (liftTerm L) (liftTerm R) := by
    change Derives _ (liftTerm ((aiIdentityHLhs m hm).subst σ))
      (liftTerm ((aiIdentityHRhs m hm).subst σ))
    rw [liftTerm_subst, liftTerm_subst]
    exact derives_subst_of_eq (Finset.mem_coe.mpr (identityH_mem_basisFin m))
      (by rw [identityH_of_one_le hm, liftFinEq_def, aiIdentityH_def]) (fun i ↦ liftTerm (σ i))
  have huv_L : Derives (basisFin m : Set aiZeroLang.FinEquation)
      (addTerm₀ (wordZeroTerm u) (wordZeroTerm v)) (liftTerm L) := by
    rw [wordZeroTerm_def, wordZeroTerm_def, ← liftTerm_addTerm]
    refine (derives_aiZeroAiAxioms_of_derives_aiAxioms
      (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq ?_)).mono hAi
    rw [wordSupport_aiIdentityH_lhs_subst hm hu hv, Term.wordSupport_addTerm,
      Term.wordSupport_toTerm, Term.wordSupport_toTerm]; ext z; simp
  have hR_add : Derives (basisFin m : Set aiZeroLang.FinEquation)
      (liftTerm R) (addTerm₀ (liftTerm R) (wordZeroTerm w)) := by
    rw [wordZeroTerm_def, ← liftTerm_addTerm]
    refine (derives_aiZeroAiAxioms_of_derives_aiAxioms
      (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq ?_)).mono hAi
    rw [Term.wordSupport_addTerm, Term.wordSupport_toTerm, Finset.union_singleton,
      Finset.insert_eq_of_mem ((mem_wordSupport_aiIdentityH_rhs_subst_iff hm hu hv).mpr
        ⟨hw, hchoice⟩)]
  exact ((huv_L.trans hH).trans hR_add).trans (derives_addTerm₀ (huv_L.trans hH).symm (.refl _))

/-- Polynomial absorption form of `(H_m)` over `basisFin m`. -/
theorem derives_basisFin_poly_absorb_H {α : Type u} {m : ℕ} (hm : 1 ≤ m)
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) {u v w : FreeSemigroup α}
    (hu : u.length = m) (hv : v.length = m) (hw : w.length = m)
    (hchoice : ∀ (i : ℕ) (hi : i < m),
      w.toList[i]'(by rw [FreeSemigroup.length_toList, hw]; exact hi) =
        u.toList[i]'(by rw [FreeSemigroup.length_toList, hu]; exact hi) ∨
      w.toList[i]'(by rw [FreeSemigroup.length_toList, hw]; exact hi) =
        v.toList[i]'(by rw [FreeSemigroup.length_toList, hv]; exact hi))
    (hPu : Derives (basisFin m : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm u)))
    (hPv : Derives (basisFin m : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm v))) :
    Derives (basisFin m : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm w)) :=
  let hAi := coe_aiZeroAiAxioms_subset_basisC.trans (coe_basisC_subset_basisFin m)
  derives_absorb_of_absorb_step hAi (derives_absorb_add hAi hPu hPv)
    (derives_basisFin_add_mix_choice hm hu hv hw hchoice)

/-! ### 4. Semantic Soundness (Lemma 2.2) and Equational Theory Intersection -/

private lemma intervalInf_add_eq_interval {s₁ s₂ : IntervalSemiringInf} {a b : ℕ}
    {hab : a < b} (h : s₁ + s₂ = IntervalSemiringInf.interval a b hab) :
    s₁ = IntervalSemiringInf.interval a b hab ∧ s₂ = IntervalSemiringInf.interval a b hab := by
  have h12 : s₁ = s₂ := by
    by_contra hd
    exact IntervalSemiringInf.interval_ne_zero a b hab (h ▸ IntervalSemiringInf.add_eq_of_ne hd)
  rw [← h12, AddIdempSemiring.add_self] at h; exact ⟨h, h12.symm.trans h⟩

private lemma intervalInf_mul_eq {y z : IntervalSemiringInf} {a b : ℕ} {hab : a < b}
    (h : y * z = IntervalSemiringInf.interval a b hab) :
    ∃ (c : ℕ) (hac : a < c) (hcb : c < b),
      y = IntervalSemiringInf.interval a c hac ∧ z = IntervalSemiringInf.interval c b hcb := by
  rcases y with _ | ⟨i, j, hij⟩
  · rw [IntervalSemiringInf.zero_eq, zero_mul] at h
    exact absurd h (IntervalSemiringInf.zero_ne_interval a b hab)
  rcases z with _ | ⟨c, d, hcd⟩
  · rw [IntervalSemiringInf.zero_eq, mul_zero] at h
    exact absurd h (IntervalSemiringInf.zero_ne_interval a b hab)
  by_cases hjc : j = c
  · subst hjc; rw [IntervalSemiringInf.mul_interval_of_eq hij hcd rfl] at h
    rcases IntervalSemiringInf.interval_inj.mp h with ⟨rfl, rfl⟩; exact ⟨j, hij, hcd, rfl, rfl⟩
  · rw [IntervalSemiringInf.mul_interval_of_ne hij hcd hjc] at h
    exact absurd h (IntervalSemiringInf.zero_ne_interval a b hab)

private lemma realize_optWrapTerm {α : Type*} (bl br : Bool) (l x r : addIdempSemiring.Term α)
    (v : α → IntervalSemiringInf) :
    (optWrapTerm bl br l x r).realize v =
      if br then (if bl then l.realize v * x.realize v else x.realize v) * r.realize v
      else if bl then l.realize v * x.realize v else x.realize v := by
  cases bl <;> cases br <;> simp [optWrapTerm_def]

private lemma optWrap_realize_inf (bl br : Bool) (l x r : IntervalSemiringInf) {a b : ℕ}
    {hab : a < b}
    (h : (if br then (if bl then l * x else x) * r else if bl then l * x else x) =
      IntervalSemiringInf.interval a b hab) :
    ∃ (p q : ℕ) (hpq : p < q) (hap : a ≤ p),
      x = IntervalSemiringInf.interval p q hpq ∧
      (if bl then l * x else x) = IntervalSemiringInf.interval a q (Nat.lt_of_le_of_lt hap hpq) ∧
      (bl = false → p = a) ∧ (bl = true → a < p) ∧
      (br = false → q = b) ∧ (br = true → q < b) := by
  have hr : ∃ (q : ℕ) (haq : a < q),
      (if bl then l * x else x) = IntervalSemiringInf.interval a q haq ∧
      (br = false → q = b) ∧ (br = true → q < b) := by
    cases br
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨b, hab, h, fun _ ↦ rfl, fun hc ↦ absurd hc (by decide)⟩
    · simp only [↓reduceIte] at h; obtain ⟨q, haq, hqb, h1, _⟩ := intervalInf_mul_eq h
      exact ⟨q, haq, h1, fun hc ↦ absurd hc (by decide), fun _ ↦ hqb⟩
  obtain ⟨q, haq, hy, hrf, hrt⟩ := hr
  cases bl
  · simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
    exact ⟨a, q, haq, le_rfl, hy, hy, fun _ ↦ rfl, fun hc ↦ absurd hc (by decide), hrf, hrt⟩
  · simp only [↓reduceIte] at hy ⊢
    obtain ⟨p, hap, hpq, _, hx⟩ := intervalInf_mul_eq hy
    exact ⟨p, q, hpq, hap.le, hx, hy, fun hc ↦ absurd hc (by decide), fun _ ↦ hap, hrf, hrt⟩

private lemma optWrap_add_eq_zero_of_conflict (b₁ b₂ b₃ b₄ : Bool)
    (l₁ x r₁ l₂ r₂ : IntervalSemiringInf)
    (hdisj : (b₁ = false ∧ b₃ = true) ∨ (b₂ = false ∧ b₄ = true)) :
    (if b₂ then (if b₁ then l₁ * x else x) * r₁ else if b₁ then l₁ * x else x) +
      (if b₄ then (if b₃ then l₂ * x else x) * r₂ else if b₃ then l₂ * x else x) = 0 := by
  let s₁ := if b₂ then (if b₁ then l₁ * x else x) * r₁ else if b₁ then l₁ * x else x
  let s₂ := if b₄ then (if b₃ then l₂ * x else x) * r₂ else if b₃ then l₂ * x else x
  cases hs : s₁ + s₂ with
  | zero => exact IntervalSemiringInf.zero_eq
  | interval a b hab =>
    obtain ⟨h1, h2⟩ := intervalInf_add_eq_interval hs
    obtain ⟨_, _, _, _, hx₁, _, hpf₁, _, hrf₁, _⟩ := optWrap_realize_inf b₁ b₂ l₁ x r₁ h1
    obtain ⟨_, _, _, _, hx₂, _, _, hpt₂, _, hrt₂⟩ := optWrap_realize_inf b₃ b₄ l₂ x r₂ h2
    rcases IntervalSemiringInf.interval_inj.mp (hx₁.symm.trans hx₂) with ⟨rfl, rfl⟩
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := hpf₁ rfl; have := hpt₂ rfl; omega
    · have := hrf₁ rfl; have := hrt₂ rfl; omega

/-- Every identity in `basisC` holds in `IntervalSemiringInf` (Lemma 2.2 for `A_∞` on `C`). -/
theorem satisfies_basisC_intervalInf :
    ∀ e ∈ basisC, SatisfiesEquation IntervalSemiringInf e.2.1 e.2.2 := by
  intro e he; rcases mem_basisC_iff.mp he with hAi | hZ | hM | rfl | hL | hE
  · exact satisfies_aiZeroAiAxioms e hAi
  · rcases mem_zeroLaws_iff.mp hZ with rfl | rfl | rfl
    · rw [zeroAddEq_def, satisfiesEquation_iff]; intro v; simp
    · rw [zeroMulEq_def, satisfiesEquation_iff]; intro v; simp
    · rw [mulZeroEq_def, satisfiesEquation_iff]; intro v; simp
  · rcases mem_identitiesM_iff.mp hM with ⟨bu, bv, bp, bq, rfl⟩
    rw [identityM_def, liftFinEq_def, aiIdentityM_def, satisfiesEquation_liftTerm_iff,
      satisfiesEquation_iff]; intro v
    simp only [aiIdentityMRhs_def, aiIdentityMLhs_def, realize_addTerm, realize_optWrapTerm,
      Term.realize]
    cases hs : (if bv then (if bu then v 1 * v 0 else v 0) * v 2
        else if bu then v 1 * v 0 else v 0) +
        (if bq then (if bp then v 3 * v 0 else v 0) * v 4
        else if bp then v 3 * v 0 else v 0) with
    | zero => rw [IntervalSemiringInf.zero_eq, IntervalSemiringInf.zero_add]
    | interval a b hab =>
      obtain ⟨h1, h2⟩ := intervalInf_add_eq_interval hs
      obtain ⟨_, _, _, _, hx₁, hy₁, _, _, _, _⟩ := optWrap_realize_inf bu bv (v 1) (v 0) (v 2) h1
      obtain ⟨_, _, _, _, hx₂, hy₂, _, _, hrf₂, _⟩ := optWrap_realize_inf bp bq (v 3) (v 0) (v 4) h2
      rcases IntervalSemiringInf.interval_inj.mp (hx₁.symm.trans hx₂) with ⟨rfl, rfl⟩
      have h3 : (if bq then (if bu then v 1 * v 0 else v 0) * v 4
          else if bu then v 1 * v 0 else v 0) = IntervalSemiringInf.interval a b hab := by
        cases bq
        · simp only [Bool.false_eq_true, ↓reduceIte] at hy₁ ⊢; cases hrf₂ rfl; exact hy₁
        · simp only [↓reduceIte] at h2 ⊢; rw [hy₁, ← hy₂]; exact h2
      rw [h3, AddIdempSemiring.add_self]
  · rw [identityR_def, liftFinEq_def, aiIdentityR_def, satisfiesEquation_liftTerm_iff,
      satisfiesEquation_iff]; intro v
    simp only [aiIdentityRLhs_def, realize_addTerm, realize_mulTerm, Term.realize]
    cases hlhs : v 0 * v 1 + v 2 * v 1 + v 2 * v 3 with
    | zero => rw [IntervalSemiringInf.zero_eq, IntervalSemiringInf.zero_add]
    | interval a b hab =>
      obtain ⟨h12, h3⟩ := intervalInf_add_eq_interval hlhs
      obtain ⟨h1, h2⟩ := intervalInf_add_eq_interval h12
      have h02 : v 0 = v 2 := IntervalSemiringInf.mul_right_cancel_of_ne_zero (h1.trans h2.symm)
        (by rw [h1]; exact IntervalSemiringInf.interval_ne_zero a b hab)
      rw [h02, ← h3, AddIdempSemiring.add_self]
  · rcases mem_identitiesL_iff.mp hL with ⟨bu, bz, rfl⟩
    rw [identityL_def, satisfiesEquation_iff]; intro v
    simpa [realize_liftTerm, realize_zeroTerm, aiIdentityLLhs_def, realize_addTerm,
      realize_optWrapTerm] using optWrap_add_eq_zero_of_conflict
      false bu true bz (v 1) (v 0) (v 1) (v 2) (v 3) (Or.inl ⟨rfl, rfl⟩)
  · rcases mem_identitiesE_iff.mp hE with ⟨bu, bv, rfl⟩
    rw [identityE_def, satisfiesEquation_iff]; intro v
    simpa [realize_liftTerm, realize_zeroTerm, aiIdentityELhs_def, realize_addTerm,
      realize_optWrapTerm] using optWrap_add_eq_zero_of_conflict
      bu false bv true (v 1) (v 0) (v 1) (v 2) (v 3) (Or.inr ⟨rfl, rfl⟩)

/-- Canonical `aiZeroLang`-embedding `A_m ↪ A_∞`. -/
def intervalFinToInfZeroEmbedding (m : ℕ) :
    IntervalSemiringFin m ↪[aiZeroLang] IntervalSemiringInf :=
  liftZeroEmbedding (intervalFinToInfEmbedding m) (intervalFinToInfEmbedding_zero m)
@[simp, grind =] theorem intervalFinToInfZeroEmbedding_apply (m : ℕ) (x : IntervalSemiringFin m) :
    intervalFinToInfZeroEmbedding m x = intervalFinToInfEmbedding m x := by
  rw [intervalFinToInfZeroEmbedding, liftZeroEmbedding_apply]

/-- Every identity in `basisC` holds in `IntervalSemiringFin m` for all `m : ℕ`. -/
theorem satisfies_basisC_intervalFin (m : ℕ) :
    ∀ e ∈ basisC, SatisfiesEquation (IntervalSemiringFin m) e.2.1 e.2.2 := fun e he ↦
  mem_finEqTheory_iff.mp (finEqTheory_subset_of_embedding (intervalFinToInfZeroEmbedding m)
    (mem_finEqTheory_iff.mpr (satisfies_basisC_intervalInf e he)))

private lemma listProd_eq_zero_of_mem_zero {S : Type*} [SemigroupWithZero S] :
    ∀ (l : List S) (hl : l ≠ []), (0 : S) ∈ l → AddIdempSemiring.listProd l hl = 0
  | [], hl, _ => (hl rfl).elim
  | [_], _, hmem => by simp only [List.mem_singleton] at hmem; subst hmem; rfl
  | _ :: b :: ts, _, hmem => by
    rw [AddIdempSemiring.listProd_cons_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact zero_mul _
    · rw [listProd_eq_zero_of_mem_zero (b :: ts) (List.cons_ne_nil b ts) htail, mul_zero]

private lemma listProd_intervalFin_tight_factors {m : ℕ} :
    ∀ (l : List (IntervalSemiringFin m)) (hl : l ≠ []) {a b : ℕ} {hab : a < b} {hbm : b ≤ m},
      AddIdempSemiring.listProd l hl = IntervalSemiringFin.interval a b hab hbm →
        a + l.length ≤ b ∧ ∀ (htight : a + l.length = b) (k : ℕ) (hk : k < l.length),
          l[k]'hk = IntervalSemiringFin.interval (a + k) (a + k + 1)
            (Nat.lt_succ_self (a + k)) (by omega)
  | [], hl, _, _, _, _, _ => (hl rfl).elim
  | [_], _, a, b, hab, hbm, hprod => by
    rw [AddIdempSemiring.listProd_singleton] at hprod; subst hprod
    refine ⟨by simp; omega, fun htight k hk ↦ ?_⟩
    simp only [List.length_singleton] at htight hk; obtain rfl : k = 0 := by omega
    exact IntervalSemiringFin.interval_inj.mpr ⟨by omega, by omega⟩
  | x :: y :: ts, _, a, b, hab, hbm, hprod => by
    rw [AddIdempSemiring.listProd_cons_cons] at hprod
    rcases x with _ | ⟨i, c, hic, hcm⟩
    · rw [IntervalSemiringFin.zero_eq, zero_mul] at hprod
      exact absurd hprod (IntervalSemiringFin.zero_ne_interval a b hab hbm)
    cases hr : AddIdempSemiring.listProd (y :: ts) (List.cons_ne_nil y ts) with
    | zero =>
      rw [hr, IntervalSemiringFin.zero_eq, mul_zero] at hprod
      exact absurd hprod (IntervalSemiringFin.zero_ne_interval a b hab hbm)
    | interval c' b' hc'b' hb'm =>
      rw [hr] at hprod; by_cases hcc' : c = c'
      · subst hcc'; rw [IntervalSemiringFin.mul_interval_of_eq hic hcm hc'b' hb'm rfl] at hprod
        obtain ⟨hia, hbb'⟩ := IntervalSemiringFin.interval_inj.mp hprod; subst hia hbb'
        obtain ⟨hw, hf⟩ := listProd_intervalFin_tight_factors (y :: ts) (List.cons_ne_nil y ts) hr
        have hlen : (IntervalSemiringFin.interval i c hic hcm :: y :: ts).length =
            (y :: ts).length + 1 := rfl
        refine ⟨by rw [hlen]; omega, fun htight k hk ↦ ?_⟩
        rw [hlen] at htight hk; obtain rfl : c = i + 1 := by omega
        cases k with
        | zero => exact IntervalSemiringFin.interval_inj.mpr ⟨by omega, by omega⟩
        | succ j =>
          simp only [List.getElem_cons_succ]; rw [hf (by omega) j (by omega)]
          exact IntervalSemiringFin.interval_inj.mpr ⟨by omega, by omega⟩
      · rw [IntervalSemiringFin.mul_interval_of_ne hic hcm hc'b' hb'm hcc'] at hprod
        exact absurd hprod (IntervalSemiringFin.zero_ne_interval a b hab hbm)

private lemma satisfies_aiIdentityH {m : ℕ} (hm : 1 ≤ m) :
    SatisfiesEquation (IntervalSemiringFin m) (aiIdentityHLhs m hm) (aiIdentityHRhs m hm) := by
  rw [satisfiesEquation_iff]; intro v
  simp only [aiIdentityHLhs_def, aiIdentityHRhs_def, realize_addTerm, realize_termListProd]
  set lx := (((List.finRange m).map fun i : Fin m ↦
    (Term.var ⟨i.1, by omega⟩ : addIdempSemiring.Term (Fin (2 * m)))).map (Term.realize v))
  set ly := (((List.finRange m).map fun i : Fin m ↦
    (Term.var ⟨m + i.1, by omega⟩ : addIdempSemiring.Term (Fin (2 * m)))).map (Term.realize v))
  set lxy := (((List.finRange m).map fun i : Fin m ↦ addTerm (.var (⟨i.1, by omega⟩ :
    Fin (2 * m))) (.var ⟨m + i.1, by omega⟩)).map (Term.realize v))
  have hlx_ne : lx ≠ [] := by simp [lx]; omega
  have hly_ne : ly ≠ [] := by simp [ly]; omega
  have hlxy_ne : lxy ≠ [] := by simp [lxy]; omega
  by_cases hall : ∀ i : Fin m, v ⟨i.1, by omega⟩ = v ⟨m + i.1, by omega⟩
  · have hlxy : lxy = lx := by
      dsimp only [lxy, lx]; rw [List.map_map, List.map_map]
      exact List.map_congr_left fun i _ ↦ by
        simp [Function.comp_apply, realize_addTerm, Term.realize, ← hall i]
    have hly : ly = lx := by
      dsimp only [ly, lx]; rw [List.map_map, List.map_map]
      exact List.map_congr_left fun i _ ↦ by simp [Function.comp_apply, Term.realize, ← hall i]
    rw [AddIdempSemiring.listProd_eq_of_eq hly hly_ne hlx_ne,
      AddIdempSemiring.listProd_eq_of_eq hlxy hlxy_ne hlx_ne, AddIdempSemiring.add_self]
  · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
    have h0_mem : (0 : IntervalSemiringFin m) ∈ lxy := by
      dsimp only [lxy]; rw [List.map_map, List.mem_map]; refine ⟨i₀, List.mem_finRange i₀, ?_⟩
      simpa [Function.comp_apply, realize_addTerm, Term.realize] using
        IntervalSemiringFin.add_eq_of_ne hi₀
    rw [listProd_eq_zero_of_mem_zero lxy hlxy_ne h0_mem]
    by_contra hsum_ne
    set px := AddIdempSemiring.listProd lx hlx_ne; set py := AddIdempSemiring.listProd ly hly_ne
    have hpxy : px = py := by by_contra hne; exact hsum_ne (IntervalSemiringFin.add_eq_of_ne hne)
    have hpx_ne : px ≠ 0 := fun h0 ↦ hsum_ne (by rw [← hpxy, h0, AddIdempSemiring.add_self])
    cases hpx : px with
    | zero => exact hpx_ne hpx
    | interval a b hab hbm =>
      have hpy : py = IntervalSemiringFin.interval a b hab hbm := hpxy.symm.trans hpx
      have hlx_len : lx.length = m := by simp [lx]
      have hly_len : ly.length = m := by simp [ly]
      obtain ⟨hwx, hfx⟩ := listProd_intervalFin_tight_factors lx hlx_ne hpx
      obtain ⟨hwy, hfy⟩ := listProd_intervalFin_tight_factors ly hly_ne hpy
      have hx_i := hfx (by omega) i₀.1 (by omega); have hy_i := hfy (by omega) i₀.1 (by omega)
      have hx_val : lx[i₀.1]'(by omega) = v ⟨i₀.1, by omega⟩ := by simp [lx]
      have hy_val : ly[i₀.1]'(by omega) = v ⟨m + i₀.1, by omega⟩ := by simp [ly]
      exact hi₀ ((hx_val.symm.trans hx_i).trans (hy_i.symm.trans hy_val))

/-- For every `1 ≤ m`, `IntervalSemiringFin m` satisfies `basisFin m` (Lemma 2.2 for `A_m`). -/
theorem satisfies_basisFin_intervalFin {m : ℕ} (hm : 1 ≤ m) :
    ∀ e ∈ basisFin m, SatisfiesEquation (IntervalSemiringFin m) e.2.1 e.2.2 := by
  intro e he; rcases mem_basisFin_iff.mp he with hC | rfl | rfl
  · exact satisfies_basisC_intervalFin m e hC
  · rw [identityN_def, satisfiesEquation_iff]; intro v
    simp only [realize_liftTerm, realize_zeroTerm, aiIdentityNLhs_def, realize_termListProd]
    have hnilp := (@isNilpotentOf_def (IntervalSemiringFin m) _
      (IntervalSemiringFin.isFlatSemiring hm) (m + 1) |>.mp
      (isNilpotentOf_intervalSemiringFin hm)).2
    rw [hnilp _ _ (by simp), IntervalSemiringFin.flatZero_eq hm]
  · rw [identityH_of_one_le hm, liftFinEq_def, aiIdentityH_def, satisfiesEquation_liftTerm_iff]
    exact satisfies_aiIdentityH hm

/-- `IntervalSemiringInf` satisfies `basisInf` (Lemma 2.2 for `A_∞`). -/
theorem satisfies_basisInf_intervalInf :
    ∀ e ∈ basisInf, SatisfiesEquation IntervalSemiringInf e.2.1 e.2.2 := by
  intro e he; rcases mem_basisInf_iff.mp he with hC | rfl | rfl
  · exact satisfies_basisC_intervalInf e hC
  · rw [identityJ2_def, satisfiesEquation_iff]; intro v
    simp only [realize_liftTerm, realize_zeroTerm, realize_mulTerm, Term.realize]
    rcases v 0 with _ | ⟨i, j, hij⟩; · exact zero_mul _
    · exact IntervalSemiringInf.mul_interval_of_ne hij hij hij.ne'
  · rw [identityJ3_def, satisfiesEquation_iff]; intro v
    simp only [realize_liftTerm, realize_zeroTerm, realize_mulTerm, Term.realize]
    rcases v 0 with _ | ⟨i, j, hij⟩; · rw [IntervalSemiringInf.zero_eq, zero_mul, zero_mul]
    rcases v 1 with _ | ⟨k, l, hkl⟩; · rw [IntervalSemiringInf.zero_eq, mul_zero, zero_mul]
    by_cases hjk : j = k
    · subst hjk; rw [IntervalSemiringInf.mul_interval_of_eq hij hkl rfl]
      exact IntervalSemiringInf.mul_interval_of_ne (hij.trans hkl) hij (hij.trans hkl).ne'
    · rw [IntervalSemiringInf.mul_interval_of_ne hij hkl hjk, zero_mul]

/-- Equational theory of `A_∞` in expanded signature `(+, *, 0)` equals `⋂_{m ≥ 1} Id(A_m)`. -/
theorem finEqTheory_aiZero_intervalInf_eq_iInter :
    finEqTheory aiZeroLang IntervalSemiringInf =
      ⋂ m : ℕ, ⋂ (_ : 1 ≤ m), finEqTheory aiZeroLang (IntervalSemiringFin m) := by
  refine Set.Subset.antisymm (Set.subset_iInter fun m ↦ Set.subset_iInter fun _ ↦
    finEqTheory_subset_of_embedding (intervalFinToInfZeroEmbedding m)) ?_
  intro ⟨n, t₁, t₂⟩ he; rw [mem_finEqTheory_iff, satisfiesEquation_iff]; intro v
  obtain ⟨m, hm, v', hcomp⟩ := exists_intervalFinToInfEmbedding_comp_fin v
  have hcomp₀ : (intervalFinToInfZeroEmbedding m : _ → _) ∘ v' = v := by
    funext i; rw [Function.comp_apply, intervalFinToInfZeroEmbedding_apply]; exact congrFun hcomp i
  subst hcomp₀
  have hsat := mem_finEqTheory_iff.mp ((Set.mem_iInter.mp (Set.mem_iInter.mp he m)) hm)
  simp only [HomClass.realize_term]
  exact congrArg (intervalFinToInfZeroEmbedding m) (satisfiesEquation_iff.mp hsat v')

/-! ### 5. Non-Vacuity Witness -/

section NonVacuityWitness

private theorem finiteBases_nonvacuity_witness :
    identitiesM.card = 16 ∧ identitiesL.card = 4 ∧ identitiesE.card = 4 ∧
    (∀ e ∈ basisFin 3, SatisfiesEquation (IntervalSemiringFin 3) e.2.1 e.2.2) ∧
    (∀ e ∈ basisInf, SatisfiesEquation IntervalSemiringInf e.2.1 e.2.2) ∧
    ¬ SatisfiesEquation IntervalSemiringInf (identityN 1).2.1 (identityN 1).2.2 := by
  refine ⟨card_identitiesM, card_identitiesL, card_identitiesE,
    satisfies_basisFin_intervalFin (by decide), satisfies_basisInf_intervalInf, ?_⟩
  rw [identityN_def, satisfiesEquation_iff]; push Not
  refine ⟨![IntervalSemiringInf.interval 0 1 (by decide),
    IntervalSemiringInf.interval 1 2 (by decide)], ?_⟩
  simp [aiIdentityNLhs_def, List.finRange_succ, termListProd_cons_cons, termListProd_singleton]

end NonVacuityWitness

end Papers.arxiv_2609_14349
