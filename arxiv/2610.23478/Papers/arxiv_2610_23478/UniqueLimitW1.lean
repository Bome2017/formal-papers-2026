module

public import PaperLib.Algebra.Semiring.LimitVariety
public import Papers.arxiv_2610_23478.SR6NFB
public import Papers.arxiv_2610_23478.W1EtaSlice

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Unique Limit Subvariety of `W_1` (§5.3)

This module formalizes Lemma `lem:limit-fold` and Theorem `thm:unique-limit` of
`arXiv:2610.23478`:

1. `subset_slice_of_not_variety_sr6_subset` (`lem:limit-fold`): any subvariety `K ⊆ W_1` not
   containing `V(SR_6)` is contained in at least one of the four hereditarily finitely based
   slices `W_1[λ]`, `W_1[σ]`, `W_1[ρ]`, `W_1[η]`.
2. `isHereditarilyFinitelyBased_of_not_variety_sr6_subset` (`thm:unique-limit`, HFB reduction):
   every subvariety `K ⊆ W_1` with `V(SR_6) ⊈ K` is hereditarily finitely based.
3. `isLimitVariety_variety_sr6`, `eq_variety_sr6_of_isLimitVariety`, and `eq_variety_sr6`
   (`thm:unique-limit`, unconditional): `V(SR_6)` is a limit variety and is the unique limit
   subvariety of `W_1`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### `SR_6` Evaluation and Bipartite Coloring Helpers -/

section SR6Helpers

private lemma sr6_natLE_e1 (a : SR6) : natLE a SR6.e1 := by
  rw [natLE_iff, SR6.add_eq_addOp, SR6.addOp_def]
  cases a <;> rfl

private lemma eq_e1_of_e1_natLE {a : SR6} (h : natLE SR6.e1 a) : a = SR6.e1 := by
  rw [natLE_iff, SR6.add_eq_addOp, SR6.addOp_def] at h
  cases a <;> first | rfl | cases h

private lemma sr6_triple_mul (a b c : SR6) : a * b * c = SR6.e1 := by
  simp only [SR6.mul_eq_mulOp, SR6.mulOp_def]
  cases a <;> cases b <;> cases c <;> rfl

private lemma sr6_lift_three_le {α : Type*} (v : α → SR6) {w : FreeSemigroup α}
    (hw : 3 ≤ w.length) : FreeSemigroup.lift v w = SR6.e1 := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp [FreeSemigroup.length_of] at hw
  | ih2 a u _ =>
    induction u using FreeSemigroup.recOnMul with
    | ih1 _ => simp [FreeSemigroup.length] at hw
    | ih2 b r _ =>
      rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, ← mul_assoc]
      exact sr6_triple_mul _ _ _

private def sr6Side : SR6 → Option Bool
  | .e2 => some false
  | .e5 => some false
  | .e4 => some true
  | .e6 => some true
  | _ => none

private lemma sr6_mul_ne_e1_side {a b : SR6} (h : a * b ≠ SR6.e1) :
    a * b = SR6.e3 ∧ ∃ c : Bool, sr6Side a = some c ∧ sr6Side b = some (!c) := by
  simp only [SR6.mul_eq_mulOp, SR6.mulOp_def] at h ⊢
  cases a <;> cases b <;>
    first
    | exact (h rfl).elim
    | exact ⟨rfl, false, rfl, rfl⟩
    | exact ⟨rfl, true, rfl, rfl⟩

private lemma sr6_add_e3_eq_e1 {a : SR6} (ha : a ≠ SR6.e3) : a + SR6.e3 = SR6.e1 := by
  simp only [SR6.add_eq_addOp, SR6.addOp_def]
  cases a <;> first | exact (ha rfl).elim | rfl

end SR6Helpers

/-! ### `W_1` Slice Reduction Lemmas -/

section W1ReductionHelpers

private lemma w1_sq_mul_sq {T : Type*} [Semigroup T]
    (hcomm : ∀ a b : T, a * b = b * a)
    (hcub : ∀ a b c : T, a * b * c = a * a * a * b * c)
    (hpow : ∀ a : T, a * a * a = a * a * a * a) (x y : T) :
    x * x * y = (x * x) * (y * y) := by
  have hsqc := w1_sq_cube hcub hpow
  calc x * x * y = y * (x * x) := hcomm _ _
    _ = y * y * y * (x * x) := by rw [← mul_assoc y x x, hcub y x x, mul_assoc]
    _ = (x * x * x) * (y * y * y) := by rw [hcomm _ (x * x), hsqc x (y * y * y)]
    _ = (y * y) * (x * x * x) := by rw [hcomm (x * x * x), ← hsqc y (x * x * x)]
    _ = (x * x) * (y * y) := by rw [hcomm (y * y), ← hsqc x (y * y)]

private lemma w1_lift_bool_three_le {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (s t : T) (w : FreeSemigroup Bool) (hw : 3 ≤ w.length) :
    let val : Bool → T := fun b ↦ if b then t else s
    (w.vars = {false} → FreeSemigroup.lift val w = s * s * s) ∧
    (w.vars = {true} → FreeSemigroup.lift val w = t * t * t) ∧
    (w.vars = {false, true} → FreeSemigroup.lift val w = s * s * t) := by
  obtain ⟨hcomm, hcub, hsq, _, _, _⟩ := w1_laws_of_sat hW1
  have hpow := w1_derived_power hsq
  have hsw := w1_sq_swap hcomm hcub hpow
  have hsqc := w1_sq_cube hcub hpow
  have hsq2 := w1_sq_mul_sq hcomm hcub hpow
  let val : Bool → T := fun b ↦ if b then t else s
  have h_s_s3 : s * (s * s * s) = s * s * s := by rw [hcomm s, ← hpow s]
  have h_t_t3 : t * (t * t * t) = t * t * t := by rw [hcomm t, ← hpow t]
  have h_t_s3 : t * (s * s * s) = s * s * t := by rw [hcomm t, ← hsqc s t]
  have h_s_t3 : s * (t * t * t) = s * s * t := by
    rw [hcomm s, ← hsqc t s, hcomm (t * t) s, hsw s t]
  have h_s_s2t : s * (s * s * t) = s * s * t := by
    rw [hsqc s t, ← mul_assoc s (s * s * s) t, hcomm s (s * s * s), ← hpow s, ← hsqc s t]
  have h_t_s2t : t * (s * s * t) = s * s * t := by
    rw [hcomm t (s * s * t), mul_assoc (s * s) t t, ← hsq2 s t]
  have h_bool_vars : ∀ u : FreeSemigroup Bool,
      u.vars = {false} ∨ u.vars = {true} ∨ u.vars = {false, true} := by
    intro u
    by_cases hf : false ∈ u.vars <;> by_cases ht : true ∈ u.vars
    · right; right; ext b; cases b <;> simp [hf, ht]
    · left; ext b; cases b <;> simp [hf, ht]
    · right; left; ext b; cases b <;> simp [hf, ht]
    · exfalso; obtain ⟨b, hb⟩ := u.vars_nonempty
      cases b <;> simp [hf, ht] at hb
  dsimp only
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp [FreeSemigroup.length_of] at hw
  | ih2 a u _ ih =>
    have hu_len : 2 ≤ u.length := by
      have : (FreeSemigroup.of a * u).length = 1 + u.length := by
        simp [FreeSemigroup.length_mul, FreeSemigroup.length_of]
      omega
    rcases Nat.lt_or_eq_of_le hu_len with hu3 | hu2
    · obtain ⟨ihf, iht, ihft⟩ := ih hu3
      rw [map_mul, FreeSemigroup.lift_of]
      rcases h_bool_vars u with huf | hut | huft
      · have hvf : FreeSemigroup.lift val u = s * s * s := ihf huf
        cases a
        · have hv : (FreeSemigroup.of false * u).vars = {false} := by
            rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, huf]; simp
          refine ⟨?_, ?_, ?_⟩
          · intro _; simp [val, hvf, h_s_s3]
          · intro h; rw [hv] at h; exact absurd h (by decide)
          · intro h; rw [hv] at h; exact absurd h (by decide)
        · have hv : (FreeSemigroup.of true * u).vars = {false, true} := by
            rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, huf]
            ext b; cases b <;> simp
          refine ⟨?_, ?_, ?_⟩
          · intro h; rw [hv] at h; exact absurd h (by decide)
          · intro h; rw [hv] at h; exact absurd h (by decide)
          · intro _; simp [val, hvf, h_t_s3]
      · have hvt : FreeSemigroup.lift val u = t * t * t := iht hut
        cases a
        · have hv : (FreeSemigroup.of false * u).vars = {false, true} := by
            rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, hut]
            ext b; cases b <;> simp
          refine ⟨?_, ?_, ?_⟩
          · intro h; rw [hv] at h; exact absurd h (by decide)
          · intro h; rw [hv] at h; exact absurd h (by decide)
          · intro _; simp [val, hvt, h_s_t3]
        · have hv : (FreeSemigroup.of true * u).vars = {true} := by
            rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, hut]; simp
          refine ⟨?_, ?_, ?_⟩
          · intro h; rw [hv] at h; exact absurd h (by decide)
          · intro _; simp [val, hvt, h_t_t3]
          · intro h; rw [hv] at h; exact absurd h (by decide)
      · have hvft : FreeSemigroup.lift val u = s * s * t := ihft huft
        have hv : (FreeSemigroup.of a * u).vars = {false, true} := by
          rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, huft]
          ext x; cases a <;> cases x <;> simp
        refine ⟨?_, ?_, ?_⟩
        · intro h; rw [hv] at h; exact absurd h (by decide)
        · intro h; rw [hv] at h; exact absurd h (by decide)
        · intro _
          cases a
          · simp [val, hvft, h_s_s2t]
          · simp [val, hvft, h_t_s2t]
    · obtain ⟨b, c, rfl⟩ := word_length_two_cases u hu2.symm
      rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
      have hvars : (FreeSemigroup.of a * (FreeSemigroup.of b * FreeSemigroup.of c)).vars =
          {a, b, c} := by
        simp [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.insert_comm]
      cases a <;> cases b <;> cases c <;>
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        rw [hvars] at h <;>
        first
        | exact absurd h (by decide)
        | simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hcomm s (s * s)
      · exact (mul_assoc s s t).symm
      · rw [hcomm t s, ← mul_assoc]
      · exact (hsw s t).symm
      · exact hcomm t (s * s)
      · rw [← mul_assoc, hcomm t s, mul_assoc, ← hsw s t]
      · rw [← mul_assoc, hcomm (t * t) s, ← hsw s t]
      · exact hcomm t (t * t)

private lemma w1_realize_lift_bool {T α : Type*} [AddIdempSemiring T]
    (s t : T) (f : α → FreeSemigroup Bool) (w : FreeSemigroup α) :
    let val : Bool → T := fun b ↦ if b then t else s
    FreeSemigroup.lift (fun z ↦ FreeSemigroup.lift val (f z)) w =
      FreeSemigroup.lift val (FreeSemigroup.lift f w) := by
  dsimp only
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp
  | ih2 a u _ ih =>
    rw [map_mul, map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, ih]

private lemma w1_realize_bipartite_eq {T : Type*} [AddIdempSemiring T] {m : ℕ}
    {u : addIdempSemiring.Term (Fin m)} (hu_len : ∀ w ∈ u.wordSupport, w.length ≤ 2)
    {s t : T} (g : Fin m → T)
    (hL : ∀ z ∈ u.linearVars, g z = s * t)
    (hE : ∀ a b : Fin m, etaEdge₀ u a b → g a * g b = s * t) :
    u.realize g = s * t := by
  rw [realize_eq_finsetSum_wordSupport]
  refine finsetSum_const_val u.wordSupport_nonempty fun w hw ↦ ?_
  have hw1 : 1 ≤ w.length := by
    rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
  rcases Nat.lt_or_eq_of_le (hu_len w hw) with hlt2 | hlen2
  · have h1 : w.length = 1 := by omega
    rw [word_length_one_eq w h1, FreeSemigroup.lift_of]
    exact hL w.head ((Term.mem_linearVars_iff_of_mem_wordSupport u w.head).mpr
      (word_length_one_eq w h1 ▸ hw))
  · obtain ⟨a, b, rfl⟩ := word_length_two_cases w hlen2
    rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
    exact hE a b ⟨_, hw, hlen2, by simp [FreeSemigroup.vars_mul]⟩

private lemma w1_lambda_of_lin {T : Type*} [AddIdempSemiring T]
    (h : ∀ s t : T, natLE s (s * t)) :
    SatisfiesEquation T lambdaEq.2.1 lambdaEq.2.2 := by
  rw [lambdaEq_def]
  intro v
  simpa using natLE_iff.mp (h (v 0) (v 1))

private lemma w1_lambda_of_cube {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (h : ∀ s t : T, natLE (s * s * s) (s * t)) :
    SatisfiesEquation T lambdaEq.2.1 lambdaEq.2.2 := by
  obtain ⟨_, _, hsq, _, _, _⟩ := w1_laws_of_sat hW1
  exact w1_lambda_of_lin fun s t ↦ natLE_trans (w1_le_cube hsq s) (h s t)

private lemma w1_sigma_of_sq {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (h : ∀ s t : T, natLE (s * s) (s * t)) :
    SatisfiesEquation T sigmaEq.2.1 sigmaEq.2.2 := by
  obtain ⟨hcomm, _, _, _, _, hquad⟩ := w1_laws_of_sat hW1
  rw [sigmaEq_def]
  intro v
  have h1 : natLE (v 0 * v 0) (v 0 * v 1) := h (v 0) (v 1)
  have h2 : natLE (v 1 * v 1) (v 0 * v 1) := by
    rw [hcomm (v 0) (v 1)]; exact h (v 1) (v 0)
  have hle₁ : natLE (v 0 * v 0 + v 1 * v 1) (v 0 * v 1) := add_natLE_iff.mpr ⟨h1, h2⟩
  have hle₂ : natLE (v 0 * v 1) (v 0 * v 0 + v 1 * v 1) := by
    rw [natLE_iff, add_comm]; exact (hquad (v 0) (v 1)).symm
  simpa using (natLE_antisymm hle₂ hle₁)

private lemma w1_rho_of_sq_mul {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (h : ∀ s t : T, natLE (s * s * t) (s * t)) :
    SatisfiesEquation T rhoEq.2.1 rhoEq.2.2 := by
  obtain ⟨_, hcub, hsq, _, _, _⟩ := w1_laws_of_sat hW1
  have hsqc := w1_sq_cube hcub (w1_derived_power hsq)
  rw [rhoEq_def]
  intro v
  have hle₁ : natLE (v 0 * v 0 * v 1) (v 0 * v 1) := h (v 0) (v 1)
  have hle₂ : natLE (v 0 * v 1) (v 0 * v 0 * v 1) := by
    rw [natLE_iff, add_comm, ← right_distrib, add_comm (v 0 * v 0) (v 0),
      hsq (v 0), ← hsqc (v 0) (v 1)]
  simpa using (natLE_antisymm hle₂ hle₁)

end W1ReductionHelpers

/-! ### Main Results: `lem:limit-fold` and `thm:unique-limit` -/

section UniqueLimitTheorem

private lemma sat_of_varietyW1_absorb {K : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hKW : K ⊆ varietyW 1) {m : ℕ} {q : FreeSemigroup (Fin m)} {u : addIdempSemiring.Term (Fin m)}
    (hKq : ∀ A ∈ K, SatisfiesEquation A (addTerm q.toTerm u) u)
    (eq : addIdempSemiring.FinEquation)
    (hstep : ∀ (T : Type) [AddIdempSemiring T],
      (∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2) →
      SatisfiesEquation T (addTerm q.toTerm u) u →
      SatisfiesEquation T eq.2.1 eq.2.2) :
    K ⊆ varietyW1With eq := by
  intro A hAK
  rw [mem_varietyW1With_iff]
  refine ⟨hKW hAK, ?_⟩
  obtain ⟨inst, hstr, hw1⟩ := bundled_w1_laws A (hKW hAK)
  have hAq := hKq A hAK
  rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAq ⊢
  exact @hstep A inst hw1 hAq

/-- **Lemma `lem:limit-fold`**: Every subvariety `K ⊆ W_1` not containing `V(SR_6)` is contained
in at least one of `W_1[λ]`, `W_1[σ]`, `W_1[ρ]`, or `W_1[η]`. -/
theorem subset_slice_of_not_variety_sr6_subset
    {K : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hKvar : IsEquationalVariety K) (hKW : K ⊆ varietyW 1)
    (hSR6 : ¬ (AddIdempSemiring.variety SR6 ⊆ K)) :
    K ⊆ varietyW1With lambdaEq ∨ K ⊆ varietyW1With sigmaEq ∨
      K ⊆ varietyW1With rhoEq ∨ K ⊆ varietyW1With etaEq := by
  have hSR6_notMem : bundled SR6 ∉ K := by
    intro hmem
    apply hSR6
    have hcl := isEquationalVariety_iff_closed.mp hKvar
    rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
      Set.singleton_subset_iff]
    exact hmem
  obtain ⟨m, q, u, hKq, hnotSR6⟩ := exists_absorb_refutation hSR6_notMem hKvar hKW
  have hnot_ex : ∃ ν : Fin m → SR6, ¬ natLE (FreeSemigroup.lift ν q) (u.realize ν) := by
    by_contra h
    push Not at h
    exact hnotSR6 fun ν ↦ by
      rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff]; exact h ν
  obtain ⟨ν, hν⟩ := hnot_ex
  have hu_ne_e1 : u.realize ν ≠ SR6.e1 := fun he1 ↦
    hν (he1 ▸ sr6_natLE_e1 _)
  have hw_ne_e1 : ∀ w ∈ u.wordSupport, FreeSemigroup.lift ν w ≠ SR6.e1 := by
    intro w hw hwe1
    apply hu_ne_e1
    apply eq_e1_of_e1_natLE
    rw [← hwe1, realize_eq_finsetSum_wordSupport]
    exact natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift ν) hw
  have hu_len : ∀ w ∈ u.wordSupport, w.length ≤ 2 := by
    intro w hw
    by_contra hlt
    exact hw_ne_e1 w hw (sr6_lift_three_le ν (by omega))
  have hedge_side : ∀ a b : Fin m, etaEdge₀ u a b →
      ν a * ν b = SR6.e3 ∧ ∃ c : Bool, sr6Side (ν a) = some c ∧ sr6Side (ν b) = some (!c) := by
    intro a b hab
    obtain ⟨hcommSR, _, _, _, _, _⟩ := w1_laws_of_sat sr6_satisfies_w1RelAxioms
    obtain ⟨w, hw, hwv⟩ := etaEdge₀_lift_eq hcommSR ν hab
    exact sr6_mul_ne_e1_side (hwv ▸ hw_ne_e1 w hw)
  have hlin_disj : Disjoint u.linearVars (etaVerts u) := by
    rw [Finset.disjoint_left]
    intro x hxL hxV
    rw [etaVerts_mem_iff] at hxV
    obtain ⟨y, hxy⟩ := hxV
    obtain ⟨hmul3, c, hx_side, _⟩ := hedge_side x y hxy
    have hxw : FreeSemigroup.of x ∈ u.wordSupport :=
      (Term.mem_linearVars_iff_of_mem_wordSupport u x).mp hxL
    have hle_x : natLE (ν x) (u.realize ν) := by
      rw [realize_eq_finsetSum_wordSupport]
      simpa using natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift ν) hxw
    obtain ⟨hcommSR, _, _, _, _, _⟩ := w1_laws_of_sat sr6_satisfies_w1RelAxioms
    obtain ⟨w, hw, hwv⟩ := etaEdge₀_lift_eq hcommSR ν hxy
    have hle_xy : natLE SR6.e3 (u.realize ν) := by
      rw [← hmul3, ← hwv, realize_eq_finsetSum_wordSupport]
      exact natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift ν) hw
    have hx_ne3 : ν x ≠ SR6.e3 := by
      intro hx3; rw [hx3] at hx_side; cases hx_side
    have hle1 : natLE SR6.e1 (u.realize ν) := by
      rw [← sr6_add_e3_eq_e1 hx_ne3]
      exact add_natLE_iff.mpr ⟨hle_x, hle_xy⟩
    exact hu_ne_e1 (eq_e1_of_e1_natLE hle1)
  have hwalk_side : ∀ {b : Bool} {x y : Fin m},
      WalkParity (etaEdge₀ u) b x y →
      (b = false → sr6Side (ν x) = sr6Side (ν y)) ∧
      (b = true → ∃ c : Bool, sr6Side (ν x) = some c ∧ sr6Side (ν y) = some (!c)) := by
    intro b x y h
    induction h with
    | refl _ => exact ⟨fun _ ↦ rfl, fun ht ↦ by cases ht⟩
    | @step b₀ a c d hac hcd ih =>
      obtain ⟨_, c₀, ha_s, hc_s⟩ := hedge_side a c hac
      cases b₀
      · refine ⟨fun ht ↦ (by cases ht), fun _ ↦ ?_⟩
        have hcd_eq := ih.1 rfl
        exact ⟨c₀, ha_s, hcd_eq ▸ hc_s⟩
      · refine ⟨fun _ ↦ ?_, fun hf ↦ (by cases hf)⟩
        obtain ⟨c₁, hc_s', hd_s⟩ := ih.2 rfl
        have hc_eq : (!c₀) = c₁ := Option.some.inj (hc_s.symm.trans hc_s')
        rw [ha_s, hd_s, ← hc_eq, Bool.not_not]
  have hloop_empty : etaLoop u = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [etaLoop_mem_iff] at hx
    obtain ⟨c, hc1, hc2⟩ := (hwalk_side hx.2).2 rfl
    have heq : c = !c := Option.some.inj (hc1.symm.trans hc2)
    cases c <;> cases heq
  have hbip_eq : etaBipVerts u = etaVerts u := by
    rw [etaBipVerts_def, hloop_empty, Finset.sdiff_empty]
  have hverts_side : ∀ x ∈ etaVerts u, ∃ c : Bool, sr6Side (ν x) = some c := by
    intro x hx
    rw [etaVerts_mem_iff] at hx
    obtain ⟨y, hxy⟩ := hx
    obtain ⟨_, c, hc, _⟩ := hedge_side x y hxy
    exact ⟨c, hc⟩
  by_cases hq1 : q.length = 1
  · left
    obtain ⟨a, ha_eq⟩ : ∃ a, q = FreeSemigroup.of a := ⟨q.head, word_length_one_eq q hq1⟩
    have haL : a ∉ u.linearVars := by
      intro hL
      have haw : FreeSemigroup.of a ∈ u.wordSupport :=
        (Term.mem_linearVars_iff_of_mem_wordSupport u a).mp hL
      apply hν
      rw [ha_eq, FreeSemigroup.lift_of, realize_eq_finsetSum_wordSupport]
      exact natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift ν) haw
    let c₀ : Bool := match sr6Side (ν a) with | some b => b | none => false
    have ha_c₀ : a ∈ etaVerts u → sr6Side (ν a) = some c₀ := fun haV ↦ by
      obtain ⟨c, hc⟩ := hverts_side a haV
      simp [c₀, hc]
    refine sat_of_varietyW1_absorb hKW hKq lambdaEq fun T _ hW1 hT ↦ ?_
    refine w1_lambda_of_lin fun s t ↦ ?_
    let g : Fin m → T := fun z ↦
      if z ∈ u.linearVars then s * t
      else if z ∈ etaVerts u then if sr6Side (ν z) = some c₀ then s else t
      else s
    have hgu : u.realize g = s * t := by
      obtain ⟨hcomm, _, _, _, _, _⟩ := w1_laws_of_sat hW1
      refine w1_realize_bipartite_eq hu_len g (fun z hz ↦ by simp [g, hz]) fun x y hxy ↦ ?_
      have hxV : x ∈ etaVerts u := (etaVerts_of_edge hxy).1
      have hyV : y ∈ etaVerts u := (etaVerts_of_edge hxy).2
      have hxL : x ∉ u.linearVars := Finset.disjoint_right.mp hlin_disj hxV
      have hyL : y ∉ u.linearVars := Finset.disjoint_right.mp hlin_disj hyV
      obtain ⟨_, c, hxc, hyc⟩ := hedge_side x y hxy
      simp only [g, hxL, hyL, hxV, hyV, ↓reduceIte, hxc, hyc]
      by_cases hcc : c = c₀
      · subst hcc; simp
      · simp only [Option.some.injEq]
        clear_value c₀
        cases c <;> cases c₀
        · exact absurd rfl hcc
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          exact hcomm t s
        · simp only [Bool.not_true, ↓reduceIte, Bool.true_eq_false]
          exact hcomm t s
        · exact absurd rfl hcc
    have hgq : FreeSemigroup.lift g q = s := by
      rw [ha_eq, FreeSemigroup.lift_of]
      by_cases haV : a ∈ etaVerts u
      · simp [g, haL, haV, ha_c₀ haV]
      · simp [g, haL, haV]
    have hle := hT g
    rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff, hgu, hgq] at hle
    exact hle
  · have hq_ge2 : 2 ≤ q.length := by
      have hq1' : 1 ≤ q.length := by
        rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr q.toList_ne_nil
      omega
    let f₀ : Fin m → FreeSemigroup Bool := fun z ↦
      if z ∈ u.linearVars then FreeSemigroup.of false * FreeSemigroup.of true
      else if z ∈ etaVerts u then
        if sr6Side (ν z) = some true then FreeSemigroup.of true else FreeSemigroup.of false
      else FreeSemigroup.of false
    let w₀ : FreeSemigroup Bool := FreeSemigroup.lift f₀ q
    have hw₀_len_all :
        ∀ s : FreeSemigroup (Fin m), s.length ≤ (FreeSemigroup.lift f₀ s).length := by
      intro s
      induction s using FreeSemigroup.recOnMul with
      | ih1 a =>
        simp only [FreeSemigroup.lift_of, FreeSemigroup.length_of]
        dsimp only [f₀]
        split_ifs <;> simp [FreeSemigroup.length_mul, FreeSemigroup.length_of]
      | ih2 a r _ ih =>
        have ha1 : 1 ≤ (f₀ a).length := by
          rw [← FreeSemigroup.length_toList]
          exact List.length_pos_iff_ne_nil.mpr (f₀ a).toList_ne_nil
        rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, map_mul, FreeSemigroup.length_mul,
          FreeSemigroup.lift_of]
        omega
    have hw₀_len : q.length ≤ w₀.length := hw₀_len_all q
    have hf₀_real : ∀ (T : Type) [AddIdempSemiring T],
        (∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2) →
        ∀ (s t : T), u.realize (fun z ↦ FreeSemigroup.lift (fun b ↦ if b then t else s) (f₀ z)) =
          s * t := by
      intro T _ hW1 s t
      obtain ⟨hcomm, _, _, _, _, _⟩ := w1_laws_of_sat hW1
      refine w1_realize_bipartite_eq hu_len _ (fun z hz ↦ by simp [f₀, hz]) fun x y hxy ↦ ?_
      have hxV : x ∈ etaVerts u := (etaVerts_of_edge hxy).1
      have hyV : y ∈ etaVerts u := (etaVerts_of_edge hxy).2
      have hxL : x ∉ u.linearVars := Finset.disjoint_right.mp hlin_disj hxV
      have hyL : y ∉ u.linearVars := Finset.disjoint_right.mp hlin_disj hyV
      obtain ⟨_, c, hxc, hyc⟩ := hedge_side x y hxy
      simp only [f₀, hxL, hyL, hxV, hyV, ↓reduceIte, hxc, hyc]
      cases c <;> simp [hcomm]
    have h_bool_vars : w₀.vars = {false} ∨ w₀.vars = {true} ∨ w₀.vars = {false, true} := by
      by_cases hf : false ∈ w₀.vars <;> by_cases ht : true ∈ w₀.vars
      · right; right; ext b; cases b <;> simp [hf, ht]
      · left; ext b; cases b <;> simp [hf, ht]
      · right; left; ext b; cases b <;> simp [hf, ht]
      · exfalso; obtain ⟨b, hb⟩ := w₀.vars_nonempty
        cases b <;> simp [hf, ht] at hb
    by_cases hw3 : 3 ≤ w₀.length
    · rcases h_bool_vars with hwf | hwt | hwft
      · left
        refine sat_of_varietyW1_absorb hKW hKq lambdaEq fun T _ hW1 hT ↦ ?_
        refine w1_lambda_of_cube hW1 fun s t ↦ ?_
        let g : Fin m → T := fun z ↦ FreeSemigroup.lift (fun b ↦ if b then t else s) (f₀ z)
        have hle := hT g
        rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff, hf₀_real T hW1 s t,
          w1_realize_lift_bool] at hle
        rwa [(w1_lift_bool_three_le hW1 s t w₀ hw3).1 hwf] at hle
      · left
        refine sat_of_varietyW1_absorb hKW hKq lambdaEq fun T _ hW1 hT ↦ ?_
        refine w1_lambda_of_cube hW1 fun s t ↦ ?_
        obtain ⟨hcomm, _, _, _, _, _⟩ := w1_laws_of_sat hW1
        let g : Fin m → T := fun z ↦ FreeSemigroup.lift (fun b ↦ if b then s else t) (f₀ z)
        have hle := hT g
        rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff, hf₀_real T hW1 t s,
          w1_realize_lift_bool, hcomm t s] at hle
        rwa [(w1_lift_bool_three_le hW1 t s w₀ hw3).2.1 hwt] at hle
      · right; right; left
        refine sat_of_varietyW1_absorb hKW hKq rhoEq fun T _ hW1 hT ↦ ?_
        refine w1_rho_of_sq_mul hW1 fun s t ↦ ?_
        let g : Fin m → T := fun z ↦ FreeSemigroup.lift (fun b ↦ if b then t else s) (f₀ z)
        have hle := hT g
        rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff, hf₀_real T hW1 s t,
          w1_realize_lift_bool] at hle
        rwa [(w1_lift_bool_three_le hW1 s t w₀ hw3).2.2 hwft] at hle
    · have hq2 : q.length = 2 := by omega
      obtain ⟨x, y, hq_eq⟩ := word_length_two_cases q hq2
      by_cases hxy_eq : x = y
      · right; left
        refine sat_of_varietyW1_absorb hKW hKq sigmaEq fun T _ hW1 hT ↦ ?_
        refine w1_sigma_of_sq hW1 fun s t ↦ ?_
        obtain ⟨hcomm, _, _, _, _, _⟩ := w1_laws_of_sat hW1
        have hf_len1 : (f₀ x).length = 1 := by
          have hw_eq : w₀ = f₀ x * f₀ x := by
            simp only [w₀, hq_eq, hxy_eq, map_mul, FreeSemigroup.lift_of]
          have : w₀.length = (f₀ x).length + (f₀ x).length := by
            rw [hw_eq, FreeSemigroup.length_mul]
          omega
        by_cases hx_true : (x ∉ u.linearVars ∧ x ∈ etaVerts u ∧ sr6Side (ν x) = some true)
        · let g : Fin m → T := fun z ↦ FreeSemigroup.lift (fun b ↦ if b then s else t) (f₀ z)
          have hfy : f₀ y = FreeSemigroup.of true := by
            rw [← hxy_eq]
            simp [f₀, hx_true.1, hx_true.2.1, hx_true.2.2]
          have hgy : g y = s := by
            dsimp only [g]
            rw [hfy, FreeSemigroup.lift_of]
            rfl
          have hle := hT g
          rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff, hf₀_real T hW1 t s,
            hcomm t s, hq_eq, hxy_eq, map_mul, FreeSemigroup.lift_of] at hle
          change g y * g y + s * t = s * t at hle
          rwa [hgy] at hle
        · let g : Fin m → T := fun z ↦ FreeSemigroup.lift (fun b ↦ if b then t else s) (f₀ z)
          have hfy : f₀ y = FreeSemigroup.of false := by
            rw [← hxy_eq]
            dsimp only [f₀]
            split_ifs with h1 h2 h3
            · exfalso
              simp only [f₀, h1, ↓reduceIte, FreeSemigroup.length_mul,
                FreeSemigroup.length_of] at hf_len1
              omega
            · exact absurd ⟨h1, h2, h3⟩ hx_true
            · rfl
            · rfl
          have hgy : g y = s := by
            dsimp only [g]
            rw [hfy, FreeSemigroup.lift_of]
            rfl
          have hle := hT g
          rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff, hf₀_real T hW1 s t,
            hq_eq, hxy_eq, map_mul, FreeSemigroup.lift_of] at hle
          change g y * g y + s * t = s * t at hle
          rwa [hgy] at hle
      · by_cases heps : (x ∈ u.linearVars ∨ x ∉ etaVerts u) ∨
            (y ∈ u.linearVars ∨ y ∉ etaVerts u)
        · right; right; left
          refine sat_of_varietyW1_absorb hKW hKq rhoEq fun T _ hW1 hT ↦ ?_
          refine w1_rho_of_sq_mul hW1 fun s t ↦ ?_
          obtain ⟨hcomm, _, _, _, _, _⟩ := w1_laws_of_sat hW1
          let f₁ : Fin m → FreeSemigroup Bool := fun z ↦
            if z ∈ u.linearVars then FreeSemigroup.of false * FreeSemigroup.of true
            else if z ∈ etaVerts u then
              if sr6Side (ν z) = some true then FreeSemigroup.of true else FreeSemigroup.of false
            else FreeSemigroup.of false * FreeSemigroup.of true
          let w₁ := FreeSemigroup.lift f₁ q
          have hw₁_3 : 3 ≤ w₁.length := by
            have ha1 : ∀ z, 1 ≤ (f₁ z).length := fun z ↦ by
              rw [← FreeSemigroup.length_toList]
              exact List.length_pos_iff_ne_nil.mpr (f₁ z).toList_ne_nil
            have hfx_or_y : (f₁ x).length = 2 ∨ (f₁ y).length = 2 := by
              rcases heps with (hxL | hxV) | (hyL | hyV)
              · left; simp [f₁, hxL, FreeSemigroup.length_mul, FreeSemigroup.length_of]
              · left; dsimp only [f₁]
                split_ifs <;> simp [FreeSemigroup.length_mul, FreeSemigroup.length_of]
              · right; simp [f₁, hyL, FreeSemigroup.length_mul, FreeSemigroup.length_of]
              · right; dsimp only [f₁]
                split_ifs <;> simp [FreeSemigroup.length_mul, FreeSemigroup.length_of]
            have hlen : w₁.length = (f₁ x).length + (f₁ y).length := by
              simp [w₁, hq_eq, FreeSemigroup.length_mul]
            rcases hfx_or_y with hx2 | hy2 <;> [have := ha1 y; have := ha1 x] <;> omega
          have hw₁_vars : w₁.vars = {false, true} := by
            have hft_sub : ∀ z, z ∈ u.linearVars ∨ z ∉ etaVerts u →
                (f₁ z).vars = {false, true} := fun z hz ↦ by
              rcases hz with hL | hV
              · simp [f₁, hL, FreeSemigroup.vars_mul, FreeSemigroup.vars_of]
              · dsimp only [f₁]
                split_ifs <;> simp [FreeSemigroup.vars_mul, FreeSemigroup.vars_of]
            have hw1v : w₁.vars = (f₁ x).vars ∪ (f₁ y).vars := by
              simp [w₁, hq_eq, FreeSemigroup.vars_mul]
            ext b
            rw [hw1v, Finset.mem_union]
            rcases heps with hx_out | hy_out
            · rw [hft_sub x hx_out]; cases b <;> simp
            · rw [hft_sub y hy_out]; cases b <;> simp
          have hu_real : u.realize
              (fun z ↦ FreeSemigroup.lift (fun b ↦ if b then t else s) (f₁ z)) = s * t := by
            refine w1_realize_bipartite_eq hu_len _ (fun z hz ↦ by simp [f₁, hz]) fun a b hab ↦ ?_
            have haV : a ∈ etaVerts u := (etaVerts_of_edge hab).1
            have hbV : b ∈ etaVerts u := (etaVerts_of_edge hab).2
            have haL : a ∉ u.linearVars := Finset.disjoint_right.mp hlin_disj haV
            have hbL : b ∉ u.linearVars := Finset.disjoint_right.mp hlin_disj hbV
            obtain ⟨_, c, hac, hbc⟩ := hedge_side a b hab
            simp only [f₁, haL, hbL, haV, hbV, ↓reduceIte, hac, hbc]
            cases c <;> simp [hcomm]
          let g : Fin m → T := fun z ↦ FreeSemigroup.lift (fun b ↦ if b then t else s) (f₁ z)
          have hle := hT g
          rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff, hu_real,
            w1_realize_lift_bool] at hle
          rwa [(w1_lift_bool_three_le hW1 s t w₁ hw₁_3).2.2 hw₁_vars] at hle
        · push Not at heps
          have hxB : x ∈ etaBipVerts u := hbip_eq ▸ heps.1.2
          have hyB : y ∈ etaBipVerts u := hbip_eq ▸ heps.2.2
          by_cases hsame : y ∉ etaComp u x ∨ y ∈ etaShore₀ u x
          · right; left
            obtain ⟨bx, hbx⟩ := hverts_side x heps.1.2
            let c₁ : Fin m → Bool := fun z ↦
              if y ∈ etaShore₀ u x then decide (sr6Side (ν z) ≠ some bx)
              else if z ∈ etaComp u y then decide (z ∈ etaShore₁ u y)
              else decide (sr6Side (ν z) ≠ some bx)
            have hc₁_x : c₁ x = false := by
              by_cases hy0 : y ∈ etaShore₀ u x
              · simp [c₁, hy0, hbx]
              · have hyc : y ∉ etaComp u x := hsame.elim id fun h ↦ (hy0 h).elim
                have hxc : x ∉ etaComp u y := fun hxcy ↦
                  hyc ((etaComp_eq_of_mem hxcy).1 ▸ etaComp_mem_self hyB)
                simp [c₁, hy0, hxc, hbx]
            have hc₁_y : c₁ y = false := by
              by_cases hy0 : y ∈ etaShore₀ u x
              · have hy0' : y ∈ etaShore₀ u x := hy0
                rw [etaShore₀_mem_iff] at hy0
                have hxy_s := (hwalk_side hy0.2).1 rfl
                simp [c₁, hy0', ← hxy_s, hbx]
              · have hy_n1 : y ∉ etaShore₁ u y :=
                  Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hyB)
                    (etaShore₀_mem_self hyB)
                simp [c₁, hy0, etaComp_mem_self hyB, hy_n1]
            have hc₁_edge : ∀ a b : Fin m, etaEdge₀ u a b → c₁ a ≠ c₁ b := by
              intro a b hab
              obtain ⟨_, c, hac, hbc⟩ := hedge_side a b hab
              by_cases hy0 : y ∈ etaShore₀ u x
              · simp only [c₁, hy0, ↓reduceIte, hac, hbc]
                cases c <;> cases bx <;> decide
              · have haV : a ∈ etaVerts u := (etaVerts_of_edge hab).1
                have hbV : b ∈ etaVerts u := (etaVerts_of_edge hab).2
                have haB : a ∈ etaBipVerts u := hbip_eq ▸ haV
                have hbB : b ∈ etaBipVerts u := hbip_eq ▸ hbV
                have hab_comp : a ∈ etaComp u y ↔ b ∈ etaComp u y := by
                  have hba := WalkParity.step hab (WalkParity.refl b)
                  have hab' := WalkParity.step (etaEdge₀_symm u hab) (WalkParity.refl a)
                  constructor <;> intro hm
                  · rcases (etaComp_eq_of_mem hm).2 with ⟨ha0, _, h1⟩ | ⟨ha1, _, h0⟩
                    · exact Finset.mem_union_right _
                        (h1 ▸ (etaShore₁_mem_iff u a b).mpr ⟨hbB, hba⟩)
                    · exact Finset.mem_union_left _
                        (h0 ▸ (etaShore₁_mem_iff u a b).mpr ⟨hbB, hba⟩)
                  · rcases (etaComp_eq_of_mem hm).2 with ⟨hb0, _, h1⟩ | ⟨hb1, _, h0⟩
                    · exact Finset.mem_union_right _
                        (h1 ▸ (etaShore₁_mem_iff u b a).mpr ⟨haB, hab'⟩)
                    · exact Finset.mem_union_left _
                        (h0 ▸ (etaShore₁_mem_iff u b a).mpr ⟨haB, hab'⟩)
                by_cases haC : a ∈ etaComp u y
                · have hbC : b ∈ etaComp u y := hab_comp.mp haC
                  simp only [c₁, hy0, ↓reduceIte, haC, hbC]
                  have hstep : WalkParity (etaEdge₀ u) true a b :=
                    WalkParity.step hab (WalkParity.refl b)
                  rcases (etaComp_eq_of_mem haC).2 with ⟨ha0, _, _⟩ | ⟨ha1, _, _⟩
                  · have ha_n1 : a ∉ etaShore₁ u y :=
                      Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hyB) ha0
                    have hb_1 : b ∈ etaShore₁ u y := by
                      rw [etaShore₀_mem_iff] at ha0
                      rw [etaShore₁_mem_iff]
                      exact ⟨hbB, (by decide : xor false true = true) ▸
                        walkParity_trans ha0.2 hstep⟩
                    simp [ha_n1, hb_1]
                  · have hb_0 : b ∈ etaShore₀ u y := by
                      rw [etaShore₁_mem_iff] at ha1
                      rw [etaShore₀_mem_iff]
                      exact ⟨hbB, (by decide : xor true true = false) ▸
                        walkParity_trans ha1.2 hstep⟩
                    have hb_n1 : b ∉ etaShore₁ u y :=
                      Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hyB) hb_0
                    simp [ha1, hb_n1]
                · have hbC : b ∉ etaComp u y := fun hbC ↦ haC (hab_comp.mpr hbC)
                  simp only [c₁, hy0, ↓reduceIte, haC, hbC, hac, hbc]
                  cases c <;> cases bx <;> decide
            refine sat_of_varietyW1_absorb hKW hKq sigmaEq fun T _ hW1 hT ↦ ?_
            refine w1_sigma_of_sq hW1 fun s t ↦ ?_
            obtain ⟨hcomm, _, _, _, _, _⟩ := w1_laws_of_sat hW1
            let g : Fin m → T := fun z ↦
              if z ∈ u.linearVars then s * t else if c₁ z then t else s
            have hgu : u.realize g = s * t := by
              refine w1_realize_bipartite_eq hu_len g (fun z hz ↦ by simp [g, hz]) fun a b hab ↦ ?_
              have haL : a ∉ u.linearVars :=
                Finset.disjoint_right.mp hlin_disj (etaVerts_of_edge hab).1
              have hbL : b ∉ u.linearVars :=
                Finset.disjoint_right.mp hlin_disj (etaVerts_of_edge hab).2
              have hne := hc₁_edge a b hab
              simp only [g, haL, hbL, ↓reduceIte]
              cases hca : c₁ a <;> cases hcb : c₁ b
              · exact (hne (hca.trans hcb.symm)).elim
              · simp
              · simp [hcomm]
              · exact (hne (hca.trans hcb.symm)).elim
            have hgq : FreeSemigroup.lift g q = s * s := by
              rw [hq_eq, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
              simp [g, heps.1.1, heps.2.1, hc₁_x, hc₁_y]
            have hle := hT g
            rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff, hgu, hgq] at hle
            exact hle
          · right; right; right
            push Not at hsame
            have hy_not_edge : ¬ etaEdge₀ u x y := by
              intro hxy_e
              obtain ⟨hcommSR, _, _, _, _, _⟩ := w1_laws_of_sat sr6_satisfies_w1RelAxioms
              obtain ⟨w, hw, hwv⟩ := etaEdge₀_lift_eq hcommSR ν hxy_e
              apply hν
              rw [hq_eq, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, ← hwv,
                realize_eq_finsetSum_wordSupport]
              exact natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift ν) hw
            have hy1 : y ∈ etaShore₁ u x := by
              rcases Finset.mem_union.mp (hsame.1) with hy0 | hy1
              · exact (hsame.2 hy0).elim
              · exact hy1
            refine sat_of_varietyW1_absorb hKW hKq etaEq fun T _ hW1 hT ↦ ?_
            obtain ⟨hcomm, _, _, _, _, _⟩ := w1_laws_of_sat hW1
            rw [etaEq_def]
            intro v
            let g : Fin m → T := fun z ↦
              if z = x then v 0
              else if z = y then v 3
              else if z ∈ u.linearVars then v 1 * v 2
              else if z ∈ etaComp u x then (if z ∈ etaShore₀ u x then v 2 else v 1)
              else if sr6Side (ν z) = some false then v 2 else v 1
            let bound : T := v 0 * v 1 + v 1 * v 2 + v 2 * v 3
            have hbound12 : natLE (v 0 * v 1) bound :=
              natLE_trans (natLE_add_left _ _) (natLE_add_left _ _)
            have hbound23 : natLE (v 1 * v 2) bound :=
              natLE_trans (natLE_add_right _ _) (natLE_add_left _ _)
            have hbound34 : natLE (v 2 * v 3) bound := natLE_add_right _ _
            have hu_le : natLE (u.realize g) bound := by
              rw [realize_eq_finsetSum_wordSupport, finsetSum_natLE_iff]
              intro w hw
              have hw1 : 1 ≤ w.length := by
                rw [← FreeSemigroup.length_toList]
                exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
              rcases Nat.lt_or_eq_of_le (hu_len w hw) with hlt2 | hlen2
              · have h1 : w.length = 1 := by omega
                rw [word_length_one_eq w h1, FreeSemigroup.lift_of]
                have hzL : w.head ∈ u.linearVars :=
                  (Term.mem_linearVars_iff_of_mem_wordSupport u w.head).mpr
                    (word_length_one_eq w h1 ▸ hw)
                have hzx : w.head ≠ x := fun h ↦ heps.1.1 (h ▸ hzL)
                have hzy : w.head ≠ y := fun h ↦ heps.2.1 (h ▸ hzL)
                simpa [g, hzx, hzy, hzL] using hbound23
              · obtain ⟨a, b, rfl⟩ := word_length_two_cases w hlen2
                have hab : etaEdge₀ u a b := ⟨_, hw, hlen2, by simp [FreeSemigroup.vars_mul]⟩
                have haV : a ∈ etaVerts u := (etaVerts_of_edge hab).1
                have hbV : b ∈ etaVerts u := (etaVerts_of_edge hab).2
                have haB : a ∈ etaBipVerts u := hbip_eq ▸ haV
                have hbB : b ∈ etaBipVerts u := hbip_eq ▸ hbV
                have haL : a ∉ u.linearVars := Finset.disjoint_right.mp hlin_disj haV
                have hbL : b ∉ u.linearVars := Finset.disjoint_right.mp hlin_disj hbV
                rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
                by_cases haC : a ∈ etaComp u x
                · have hbC : b ∈ etaComp u x := by
                    have hstep : WalkParity (etaEdge₀ u) true a b :=
                      WalkParity.step hab (WalkParity.refl b)
                    rcases (etaComp_eq_of_mem haC).2 with ⟨ha0, _, _⟩ | ⟨ha1, _, _⟩
                    · rw [etaShore₀_mem_iff] at ha0
                      exact Finset.mem_union_right _ ((etaShore₁_mem_iff u x b).mpr
                        ⟨hbB, (by decide : xor false true = true) ▸
                          walkParity_trans ha0.2 hstep⟩)
                    · rw [etaShore₁_mem_iff] at ha1
                      exact Finset.mem_union_left _ ((etaShore₀_mem_iff u x b).mpr
                        ⟨hbB, (by decide : xor true true = false) ▸
                          walkParity_trans ha1.2 hstep⟩)
                  have hpair : ∀ {p r : Fin m}, etaEdge₀ u p r →
                      p ∈ etaShore₀ u x → r ∈ etaShore₁ u x →
                      natLE (g p * g r) bound := by
                    intro p r hpr hp0 hr1
                    have hpV : p ∈ etaVerts u := (etaVerts_of_edge hpr).1
                    have hrV : r ∈ etaVerts u := (etaVerts_of_edge hpr).2
                    have hpL : p ∉ u.linearVars := Finset.disjoint_right.mp hlin_disj hpV
                    have hrL : r ∉ u.linearVars := Finset.disjoint_right.mp hlin_disj hrV
                    have hpC : p ∈ etaComp u x := Finset.mem_union_left _ hp0
                    have hrC : r ∈ etaComp u x := Finset.mem_union_right _ hr1
                    have hpy : p ≠ y := fun h ↦
                      Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hxB) hp0 (h ▸ hy1)
                    have hrx : r ≠ x := fun h ↦
                      Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hxB)
                        (etaShore₀_mem_self hxB) (h ▸ hr1)
                    have hr_n0 : r ∉ etaShore₀ u x :=
                      Finset.disjoint_right.mp (etaShore₀_disjoint_etaShore₁ hxB) hr1
                    by_cases hpx : p = x
                    · have hry : r ≠ y := fun h ↦ hy_not_edge (hpx ▸ h ▸ hpr)
                      simpa [g, hpx, hxy_eq, hrx, hry, hrL, hrC, hr_n0] using hbound12
                    · by_cases hry : r = y
                      · simpa [g, hpx, hpy, hpL, hpC, hp0, hry, Ne.symm hxy_eq] using hbound34
                      · rw [hcomm (g p) (g r)]
                        simpa [g, hpx, hpy, hpL, hpC, hp0, hrx, hry, hrL, hrC, hr_n0] using hbound23
                  have hstep : WalkParity (etaEdge₀ u) true a b :=
                    WalkParity.step hab (WalkParity.refl b)
                  rcases (etaComp_eq_of_mem haC).2 with ⟨ha0, _, _⟩ | ⟨ha1, _, _⟩
                  · have hb1 : b ∈ etaShore₁ u x := by
                      rw [etaShore₀_mem_iff] at ha0
                      exact (etaShore₁_mem_iff u x b).mpr
                        ⟨hbB, (by decide : xor false true = true) ▸ walkParity_trans ha0.2 hstep⟩
                    exact hpair hab ha0 hb1
                  · have hb0 : b ∈ etaShore₀ u x := by
                      rw [etaShore₁_mem_iff] at ha1
                      exact (etaShore₀_mem_iff u x b).mpr
                        ⟨hbB, (by decide : xor true true = false) ▸ walkParity_trans ha1.2 hstep⟩
                    rw [hcomm (g a) (g b)]
                    exact hpair (etaEdge₀_symm u hab) hb0 ha1
                · have hbC : b ∉ etaComp u x := fun hbC ↦ by
                    apply haC
                    have hstep : WalkParity (etaEdge₀ u) true b a :=
                      WalkParity.step (etaEdge₀_symm u hab) (WalkParity.refl a)
                    rcases (etaComp_eq_of_mem hbC).2 with ⟨hb0, _, _⟩ | ⟨hb1, _, _⟩
                    · rw [etaShore₀_mem_iff] at hb0
                      exact Finset.mem_union_right _ ((etaShore₁_mem_iff u x a).mpr
                        ⟨haB, (by decide : xor false true = true) ▸ walkParity_trans hb0.2 hstep⟩)
                    · rw [etaShore₁_mem_iff] at hb1
                      exact Finset.mem_union_left _ ((etaShore₀_mem_iff u x a).mpr
                        ⟨haB, (by decide : xor true true = false) ▸ walkParity_trans hb1.2 hstep⟩)
                  have hax : a ≠ x := fun h ↦ haC (by rw [h]; exact etaComp_mem_self hxB)
                  have hay : a ≠ y := fun h ↦ haC (by rw [h]; exact Finset.mem_union_right _ hy1)
                  have hbx : b ≠ x := fun h ↦ hbC (by rw [h]; exact etaComp_mem_self hxB)
                  have hby : b ≠ y := fun h ↦ hbC (by rw [h]; exact Finset.mem_union_right _ hy1)
                  obtain ⟨_, c, hac, hbc⟩ := hedge_side a b hab
                  simp only [g, hax, hay, hbx, hby, haL, hbL, haC, hbC, ↓reduceIte, hac, hbc]
                  cases c
                  · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq,
                      Bool.true_eq_false]
                    rw [hcomm]
                    exact hbound23
                  · simp only [Bool.not_true, ↓reduceIte, Option.some.injEq,
                      Bool.true_eq_false]
                    exact hbound23
            have hgq : FreeSemigroup.lift g q = v 0 * v 3 := by
              rw [hq_eq, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
              simp [g, Ne.symm hxy_eq]
            have hle := hT g
            rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff, hgq] at hle
            have hle' : v 0 * v 3 + bound = bound := natLE_iff.mp (natLE_trans hle hu_le)
            dsimp only [bound] at hle'
            simp only [realize_addTerm, realize_mulTerm, Term.realize_var]
            conv_lhs => rw [← hle']
            ac_rfl

/-- **Theorem `thm:unique-limit` (unconditional part)**: Every subvariety `K ⊆ W_1` not containing
`V(SR_6)` is hereditarily finitely based. -/
theorem isHereditarilyFinitelyBased_of_not_variety_sr6_subset
    {K : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hKvar : IsEquationalVariety K) (hKW : K ⊆ varietyW 1)
    (hSR6 : ¬ (AddIdempSemiring.variety SR6 ⊆ K)) :
    IsHereditarilyFinitelyBasedClass K := by
  rcases subset_slice_of_not_variety_sr6_subset hKvar hKW hSR6 with h | h | h | h
  · exact IsHereditarilyFinitelyBasedClass.mono h isHereditarilyFinitelyBased_varietyW1_lambda
  · exact IsHereditarilyFinitelyBasedClass.mono h isHereditarilyFinitelyBased_varietyW1_sigma
  · exact IsHereditarilyFinitelyBasedClass.mono h isHereditarilyFinitelyBased_varietyW1_rho
  · exact IsHereditarilyFinitelyBasedClass.mono h isHereditarilyFinitelyBased_varietyW1_eta

/-- **Theorem `thm:unique-limit` (unique limit characterization)**: Assuming `V(SR_6)` is a limit
variety, `V(SR_6)` is the unique limit subvariety of `W_1`. -/
theorem eq_variety_sr6_of_isLimitVariety
    (hSR6 : IsLimitVariety (AddIdempSemiring.variety SR6))
    {K : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hK : IsLimitVariety K) (hKW : K ⊆ varietyW 1) :
    K = AddIdempSemiring.variety SR6 := by
  by_contra hne
  have hnsub := (incomparable_of_isLimitVariety_ne hK hSR6 hne).2
  have hHFB :=
    isHereditarilyFinitelyBased_of_not_variety_sr6_subset hK.isEquationalVariety hKW hnsub
  exact hK.not_isFinitelyBasedClass (hHFB.isFinitelyBasedClass hK.isEquationalVariety)

/-- `AddIdempSemiring.variety SR6` is a limit variety, unconditionally under standard Lean
axioms. -/
theorem isLimitVariety_variety_sr6 : IsLimitVariety (AddIdempSemiring.variety SR6) := by
  rw [isLimitVariety_iff]
  refine ⟨isEquationalVariety_variety SR6, not_isFinitelyBasedClass_variety_sr6, ?_⟩
  intro X hXvar hXsub
  exact (isHereditarilyFinitelyBased_of_not_variety_sr6_subset hXvar
    (hXsub.subset.trans variety_sr6_subset_varietyW_one)
    hXsub.not_subset).isFinitelyBasedClass hXvar

/-- **Theorem `thm:unique-limit` (unconditional)**: `V(SR_6)` is the unique limit subvariety of
`W_1`. -/
theorem eq_variety_sr6 {K : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hK : IsLimitVariety K) (hKW : K ⊆ varietyW 1) :
    K = AddIdempSemiring.variety SR6 :=
  eq_variety_sr6_of_isLimitVariety isLimitVariety_variety_sr6 hK hKW

end UniqueLimitTheorem

end Papers.arxiv_2610_23478
