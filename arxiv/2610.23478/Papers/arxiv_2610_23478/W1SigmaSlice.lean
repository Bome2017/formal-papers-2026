module

public import PaperLib.Order.WellQuasiOrder.Basic
public import Papers.arxiv_2610_23478.W1Slices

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
# The `σ`-Slice `W_1[σ] = V_1` and Hereditary Finite Basability (§5.2)

This module formalizes the `σ`-branch (`σ : xy ≈ x^2 + y^2`) of Proposition
`lem:limit-small-slices` of `arXiv:2610.23478`:

1. Normal forms `F(L, Q)` and `c = x^3` in `W_1[σ]` and separation in `A_1`, proving
   `varietyW1_sigma_eq_varietyV_one` (`W_1[σ] = V_1`).
2. Dickson well-quasi-order finite-basis reduction on marked normal-form encodings `SigmaEnc`,
   proving `isHereditarilyFinitelyBased_varietyW1_sigma`
   (`IsHereditarilyFinitelyBasedClass W_1[σ]`).
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Branch 2: `W_1[σ] = V_1` and Hereditary Finite Basability -/

section SigmaSlice

private lemma sigma_algebra {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hsig : SatisfiesEquation T sigmaEq.2.1 sigmaEq.2.2) :
    (∀ x y : T, x * y = x * x + y * y) ∧ (∀ x y : T, x * x * x = y * y * y) ∧
    (∀ x y : T, x * x * x + y = x * x * x) ∧ (∀ x y : T, x * x * x * y = x * x * x) ∧
    (∀ x y z : T, x * y * z = x * x * x) := by
  obtain ⟨hcomm, hcub, hsq, _, habs, _⟩ := w1_laws_of_sat hW1
  have hpow := w1_derived_power hsq
  have hsw := w1_sq_swap hcomm hcub hpow
  have hsqc := w1_sq_cube hcub hpow
  have hs : ∀ x y : T, x * y = x * x + y * y := fun x y ↦ by
    have := hsig ![x, y]; simpa [sigmaEq_def] using this
  have hsq_sq : ∀ x y : T, (x * x) * (y * y) = x * x * x * y := fun x y ↦ by
    calc (x * x) * (y * y) = x * (x * (y * y)) := mul_assoc _ _ _
      _ = x * (x * x * y) := by rw [← hsw x y]
      _ = x * x * x * y := by rw [← mul_assoc, ← mul_assoc x x x]
  have hcube_sum : ∀ x y : T, x * x * x + y * y * y = x * x * x * y := fun x y ↦ by
    calc x * x * x + y * y * y = (x * x) * (x * x) + (y * y) * (y * y) := by
          rw [← mul_assoc (x * x) x x, ← hpow x, ← mul_assoc (y * y) y y, ← hpow y]
      _ = (x * x) * (y * y) := (hs (x * x) (y * y)).symm
      _ = x * x * x * y := hsq_sq x y
  have hcube_le : ∀ x y : T, natLE (y * y * y) (x * x * x) := fun x y ↦ by
    have h1 : natLE (x * x * x * y) (x * x * x) := by
      rw [← hsqc x y, natLE_iff, add_comm, mul_assoc x x y]; exact habs x (x * y)
    rw [← hcube_sum x y] at h1
    exact (add_natLE_iff.mp h1).2
  have hcube_eq : ∀ x y : T, x * x * x = y * y * y := fun x y ↦
    natLE_antisymm (hcube_le y x) (hcube_le x y)
  have htop : ∀ x y : T, x * x * x + y = x * x * x := fun x y ↦ by
    rw [hcube_eq x y, add_comm]; exact natLE_iff.mp (w1_le_cube hsq y)
  have hcmul : ∀ x y : T, x * x * x * y = x * x * x := fun x y ↦ by
    rw [← hcube_sum x y, ← hcube_eq x y, add_self]
  have hmul3 : ∀ x y z : T, x * y * z = x * x * x := fun x y z ↦ by
    rw [hcub x y z, mul_assoc (x * x * x) y z, hcmul x (y * z)]
  exact ⟨hs, hcube_eq, htop, hcmul, hmul3⟩

private lemma sigma_lift_three_le {T α : Type*} [AddIdempSemiring T]
    (hcube_eq : ∀ x y : T, x * x * x = y * y * y)
    (hmul3 : ∀ x y z : T, x * y * z = x * x * x)
    (v : α → T) {w : FreeSemigroup α} (hw : 3 ≤ w.length) (x : T) :
    FreeSemigroup.lift v w = x * x * x := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp [FreeSemigroup.length_of] at hw
  | ih2 a u _ =>
    induction u using FreeSemigroup.recOnMul with
    | ih1 _ => simp [FreeSemigroup.length] at hw
    | ih2 b r _ =>
      have hl : FreeSemigroup.lift v (FreeSemigroup.of a * (FreeSemigroup.of b * r)) =
          (v a * v b) * FreeSemigroup.lift v r := by
        rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, mul_assoc]
      rw [hl, hmul3, hcube_eq (v a) x]

private def sigmaQVars {n : ℕ} (t : addIdempSemiring.Term (Fin n)) : Finset (Fin n) :=
  (t.wordSupport.filter fun w ↦ w.length = 2).biUnion FreeSemigroup.vars

private noncomputable def sigmaNormal {n : ℕ} (t : addIdempSemiring.Term (Fin n)) :
    Option (Finset (Fin n) × Finset (Fin n)) := by
  classical
  exact if (∃ w ∈ t.wordSupport, 3 ≤ w.length) ∨ ¬ Disjoint t.linearVars (sigmaQVars t) then
    none
  else
    some (t.linearVars, sigmaQVars t)

private lemma sigmaNormal_eq_some_iff {n : ℕ} {t : addIdempSemiring.Term (Fin n)}
    {L Q : Finset (Fin n)} :
    sigmaNormal t = some (L, Q) ↔
      (∀ w ∈ t.wordSupport, w.length ≤ 2) ∧ Disjoint t.linearVars (sigmaQVars t) ∧
        L = t.linearVars ∧ Q = sigmaQVars t := by
  classical
  unfold sigmaNormal
  split_ifs with h
  · simp only [false_iff, not_and]
    intro hlen hdisj _ _
    rcases h with ⟨w, hw, hw3⟩ | hnd
    · have := hlen w hw; omega
    · exact hnd hdisj
  · push Not at h
    rcases h with ⟨h2, hdisj⟩
    refine ⟨fun heq ↦ ?_, fun ⟨_, _, hL, hQ⟩ ↦ by rw [hL, hQ]⟩
    injection heq with hp
    have hL : t.linearVars = L := congrArg Prod.fst hp
    have hQ : sigmaQVars t = Q := congrArg Prod.snd hp
    exact ⟨fun w hw ↦ Nat.lt_succ_iff.mp (h2 w hw), hdisj, hL.symm, hQ.symm⟩

private lemma sigmaNormal_nonempty {n : ℕ} {t : addIdempSemiring.Term (Fin n)}
    {L Q : Finset (Fin n)} (h : sigmaNormal t = some (L, Q)) :
    (L ∪ Q).Nonempty ∧ Disjoint L Q := by
  obtain ⟨hlen, hdisj, rfl, rfl⟩ := sigmaNormal_eq_some_iff.mp h
  refine ⟨?_, hdisj⟩
  obtain ⟨w, hw⟩ := t.wordSupport_nonempty
  have hw2 := hlen w hw
  have hw1 : 1 ≤ w.length := by
    rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
  rcases Nat.lt_or_eq_of_le hw2 with hwlt | hweq
  · have hw1' : w.length = 1 := by omega
    have hw_of : w = FreeSemigroup.of w.head := word_length_one_eq w hw1'
    refine ⟨w.head, Finset.mem_union_left _ ?_⟩
    exact (Term.mem_linearVars_iff_of_mem_wordSupport t w.head).mpr (hw_of ▸ hw)
  · refine ⟨w.head, Finset.mem_union_right _ ?_⟩
    rw [sigmaQVars, Finset.mem_biUnion]
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, hweq⟩,
      FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def])⟩

private lemma sigma_realize_none {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hsig : SatisfiesEquation T sigmaEq.2.1 sigmaEq.2.2)
    {n : ℕ} {t : addIdempSemiring.Term (Fin n)} (ht : sigmaNormal t = none)
    (v : Fin n → T) (i₀ : Fin n) :
    t.realize v = v i₀ * v i₀ * v i₀ := by
  classical
  obtain ⟨_, _, hsq, _, _⟩ := w1_laws_of_sat hW1
  obtain ⟨hs, hcube_eq, htop, _, hmul3⟩ := sigma_algebra hW1 hsig
  unfold sigmaNormal at ht
  split_ifs at ht with h
  · refine natLE_antisymm ?_ ?_
    · rw [realize_eq_finsetSum_wordSupport, finsetSum_natLE_iff]
      intro w _
      rw [natLE_iff, add_comm]
      exact htop (v i₀) _
    · rcases h with ⟨w, hw, hw3⟩ | hnd
      · have hle := natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift v) hw
        rw [sigma_lift_three_le hcube_eq hmul3 v hw3 (v i₀),
          ← realize_eq_finsetSum_wordSupport] at hle
        exact hle
      · obtain ⟨x, hxL, hxQ⟩ := Finset.not_disjoint_iff.mp hnd
        have hx_w : FreeSemigroup.of x ∈ t.wordSupport :=
          (Term.mem_linearVars_iff_of_mem_wordSupport t x).mp hxL
        rw [sigmaQVars, Finset.mem_biUnion] at hxQ
        rcases hxQ with ⟨w, hw_f, hxw⟩
        rcases Finset.mem_filter.mp hw_f with ⟨hw, hw2⟩
        obtain ⟨a, b, rfl⟩ := word_length_two_cases w hw2
        have hle_x : natLE (v x) (t.realize v) := by
          rw [realize_eq_finsetSum_wordSupport]
          simpa using natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift v) hx_w
        have hle_sq : natLE (v x * v x) (t.realize v) := by
          have hle_w : natLE (v a * v b) (t.realize v) := by
            rw [realize_eq_finsetSum_wordSupport]
            simpa using natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift v) hw
          have hxab : x = a ∨ x = b := by simpa [FreeSemigroup.vars_mul] using hxw
          rw [hs] at hle_w
          rcases hxab with rfl | rfl
          · exact natLE_trans (natLE_add_left _ _) hle_w
          · exact natLE_trans (natLE_add_right _ _) hle_w
        have hle_c := add_natLE_iff.mpr ⟨hle_x, hle_sq⟩
        rwa [hsq (v x), hcube_eq (v x) (v i₀)] at hle_c

private lemma sigma_realize_some {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hsig : SatisfiesEquation T sigmaEq.2.1 sigmaEq.2.2)
    {n : ℕ} {t : addIdempSemiring.Term (Fin n)} {L Q : Finset (Fin n)}
    (ht : sigmaNormal t = some (L, Q)) (v : Fin n → T) :
    t.realize v = finsetSum (L ∪ Q) (sigmaNormal_nonempty ht).1
      (fun z ↦ if z ∈ L then v z else v z * v z) := by
  obtain ⟨hlen, hdisj, rfl, rfl⟩ := sigmaNormal_eq_some_iff.mp ht
  obtain ⟨hs, _, _, _, _⟩ := sigma_algebra hW1 hsig
  let hne := (sigmaNormal_nonempty ht).1
  let f : Fin n → T := fun z ↦ if z ∈ t.linearVars then v z else v z * v z
  refine natLE_antisymm ?_ ?_
  · rw [realize_eq_finsetSum_wordSupport, finsetSum_natLE_iff]
    intro w hw
    have hw2 := hlen w hw
    have hw1 : 1 ≤ w.length := by
      rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
    rcases Nat.lt_or_eq_of_le hw2 with hwlt | hweq
    · have hw1' : w.length = 1 := by omega
      rw [word_length_one_eq w hw1', FreeSemigroup.lift_of]
      have hx : w.head ∈ t.linearVars :=
        (Term.mem_linearVars_iff_of_mem_wordSupport t w.head).mpr (word_length_one_eq w hw1' ▸ hw)
      have hfx : f w.head = v w.head := by simp [f, hx]
      rw [← hfx]
      exact natLE_finsetSum hne f (Finset.mem_union_left _ hx)
    · obtain ⟨x, y, rfl⟩ := word_length_two_cases w hweq
      rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, hs (v x) (v y)]
      have hxQ : x ∈ sigmaQVars t := by
        rw [sigmaQVars, Finset.mem_biUnion]
        exact ⟨_, Finset.mem_filter.mpr ⟨hw, hweq⟩, by simp⟩
      have hyQ : y ∈ sigmaQVars t := by
        rw [sigmaQVars, Finset.mem_biUnion]
        exact ⟨_, Finset.mem_filter.mpr ⟨hw, hweq⟩, by simp⟩
      have hxL : x ∉ t.linearVars := Finset.disjoint_right.mp hdisj hxQ
      have hyL : y ∉ t.linearVars := Finset.disjoint_right.mp hdisj hyQ
      have hfx : f x = v x * v x := by simp [f, hxL]
      have hfy : f y = v y * v y := by simp [f, hyL]
      exact add_natLE_iff.mpr ⟨hfx ▸ natLE_finsetSum hne f (Finset.mem_union_right _ hxQ),
        hfy ▸ natLE_finsetSum hne f (Finset.mem_union_right _ hyQ)⟩
  · rw [finsetSum_natLE_iff]
    intro z hz
    rcases Finset.mem_union.mp hz with hzL | hzQ
    · simp only [hzL, ↓reduceIte]
      rw [realize_eq_finsetSum_wordSupport]
      simpa using natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift v)
        ((Term.mem_linearVars_iff_of_mem_wordSupport t z).mp hzL)
    · have hzL : z ∉ t.linearVars := Finset.disjoint_right.mp hdisj hzQ
      simp only [hzL, ↓reduceIte]
      rw [sigmaQVars, Finset.mem_biUnion] at hzQ
      rcases hzQ with ⟨w, hw_f, hzw⟩
      rcases Finset.mem_filter.mp hw_f with ⟨hw, hw2⟩
      obtain ⟨x, y, rfl⟩ := word_length_two_cases w hw2
      have hle_w : natLE (v x * v y) (t.realize v) := by
        rw [realize_eq_finsetSum_wordSupport]
        simpa using natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift v) hw
      have hzxy : z = x ∨ z = y := by simpa [FreeSemigroup.vars_mul] using hzw
      rw [hs] at hle_w
      rcases hzxy with rfl | rfl
      · exact natLE_trans (natLE_add_left _ _) hle_w
      · exact natLE_trans (natLE_add_right _ _) hle_w

private lemma a1Flat_satisfies_w1_and_sigma :
    (∀ eq0 ∈ w1RelAxioms, SatisfiesEquation A1Flat eq0.2.1 eq0.2.2) ∧
      SatisfiesEquation A1Flat sigmaEq.2.1 sigmaEq.2.2 := by
  have hc : ∀ x y : A1Flat, x * y = y * x := by decide
  have hcb : ∀ x y z : A1Flat, x * y * z = x * x * x * y * z := by decide
  have hsq : ∀ x : A1Flat, x + x * x = x * x * x := by decide
  have hmx : ∀ x y : A1Flat, x + x * y = x + x * y + x * x * x * y := by decide
  have hab : ∀ x y : A1Flat, x * x * x + x * y = x * x * x := by decide
  have hqd : ∀ x y : A1Flat, x * x + y * y = x * x + y * y + x * y := by decide
  have hsg : ∀ x y : A1Flat, x * y = x * x + y * y := by decide
  refine ⟨fun eq0 heq ↦ ?_, by rw [sigmaEq_def]; exact fun v ↦ by simpa using hsg (v 0) (v 1)⟩
  simp only [w1RelAxioms_def, Finset.mem_insert, Finset.mem_singleton] at heq
  rcases heq with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [w1CommEq_def]; exact fun v ↦ by simpa using hc (v 0) (v 1)
  · rw [w1CubicEq_def]; exact fun v ↦ by simpa [mul_assoc] using hcb (v 0) (v 1) (v 2)
  · rw [w1SquareEq_def]; exact fun v ↦ by simpa using hsq (v 0)
  · rw [w1MixedEq_def]; exact fun v ↦ by simpa using hmx (v 0) (v 1)
  · rw [w1AbsorbEq_def]; exact fun v ↦ by simpa using hab (v 0) (v 1)
  · rw [w1QuadraticEq_def]; exact fun v ↦ by simpa using hqd (v 0) (v 1)

private lemma sigmaNormal_eq_of_A1Flat {n : ℕ} {t₁ t₂ : addIdempSemiring.Term (Fin n)}
    (h : SatisfiesEquation A1Flat t₁ t₂) : sigmaNormal t₁ = sigmaNormal t₂ := by
  have hW1 := a1Flat_satisfies_w1_and_sigma.1
  have hsig := a1Flat_satisfies_w1_and_sigma.2
  let i₀ : Fin n := (varFinset_nonempty t₁).choose
  have hval : ∀ {L Q : Finset (Fin n)} {t : addIdempSemiring.Term (Fin n)}
      (ht : sigmaNormal t = some (L, Q)),
      t.realize (fun z ↦ if z ∈ L then A1Flat.b else if z ∈ Q then A1Flat.a else A1Flat.infty) =
        A1Flat.b := fun {L Q t} ht ↦ by
    rw [sigma_realize_some hW1 hsig ht]
    refine finsetSum_const_val (sigmaNormal_nonempty ht).1 fun z hz ↦ ?_
    rcases Finset.mem_union.mp hz with hzL | hzQ
    · simp [hzL]
    · have hzL : z ∉ L := Finset.disjoint_right.mp (sigmaNormal_nonempty ht).2 hzQ
      simp [hzL, hzQ]
  have hsub : ∀ {s₁ s₂ : addIdempSemiring.Term (Fin n)}
      (hs : SatisfiesEquation A1Flat s₁ s₂)
      {L₁ Q₁ L₂ Q₂ : Finset (Fin n)}
      (ht₁ : sigmaNormal s₁ = some (L₁, Q₁)) (ht₂ : sigmaNormal s₂ = some (L₂, Q₂)),
      L₂ ⊆ L₁ ∧ Q₂ ⊆ Q₁ := fun {s₁ s₂} hs {L₁ Q₁ L₂ Q₂} ht₁ ht₂ ↦ by
    let ν : Fin n → A1Flat := fun z ↦
      if z ∈ L₁ then A1Flat.b else if z ∈ Q₁ then A1Flat.a else A1Flat.infty
    have heq : s₁.realize ν = s₂.realize ν := hs ν
    rw [hval ht₁, sigma_realize_some hW1 hsig ht₂] at heq
    have hle : ∀ z ∈ L₂ ∪ Q₂, natLE (if z ∈ L₂ then ν z else ν z * ν z) A1Flat.b := fun z hz ↦
      heq ▸ natLE_finsetSum (S := A1Flat) (sigmaNormal_nonempty ht₂).1
        (fun z ↦ if z ∈ L₂ then ν z else ν z * ν z) hz
    refine ⟨fun z hzL₂ ↦ ?_, fun z hzQ₂ ↦ ?_⟩
    · have h1 := hle z (Finset.mem_union_left _ hzL₂)
      simp only [hzL₂, ↓reduceIte, A1Flat.natLE_iff_eq_or_infty, reduceCtorEq, or_false] at h1
      dsimp only [ν] at h1
      by_cases hzL₁ : z ∈ L₁
      · exact hzL₁
      · by_cases hzQ₁ : z ∈ Q₁ <;> simp [hzL₁, hzQ₁] at h1
    · have hzL₂ : z ∉ L₂ := Finset.disjoint_right.mp (sigmaNormal_nonempty ht₂).2 hzQ₂
      have h1 := hle z (Finset.mem_union_right _ hzQ₂)
      simp only [hzL₂, ↓reduceIte, A1Flat.natLE_iff_eq_or_infty, reduceCtorEq, or_false] at h1
      have hmul : ∀ x : A1Flat, x * x = A1Flat.b → x = A1Flat.a := by decide
      have hν := hmul (ν z) h1
      dsimp only [ν] at hν
      by_cases hzL₁ : z ∈ L₁
      · simp [hzL₁] at hν
      · by_cases hzQ₁ : z ∈ Q₁
        · exact hzQ₁
        · simp [hzL₁, hzQ₁] at hν
  cases hs1 : sigmaNormal t₁ with
  | none =>
    cases hs2 : sigmaNormal t₂ with
    | none => rfl
    | some p₂ =>
      exfalso
      let ν : Fin n → A1Flat := fun z ↦
        if z ∈ p₂.1 then A1Flat.b else if z ∈ p₂.2 then A1Flat.a else A1Flat.infty
      have hv := h ν
      rw [sigma_realize_none hW1 hsig hs1 ν i₀, A1Flat.triple_mul, hval hs2] at hv
      cases hv
  | some p₁ =>
    cases hs2 : sigmaNormal t₂ with
    | none =>
      exfalso
      let ν : Fin n → A1Flat := fun z ↦
        if z ∈ p₁.1 then A1Flat.b else if z ∈ p₁.2 then A1Flat.a else A1Flat.infty
      have hv := h ν
      rw [sigma_realize_none hW1 hsig hs2 ν i₀, A1Flat.triple_mul, hval hs1] at hv
      cases hv
    | some p₂ =>
      have h21 := hsub h hs1 hs2
      have h12 := hsub (fun v ↦ (h v).symm) hs2 hs1
      rw [Prod.ext (Finset.Subset.antisymm h12.1 h21.1) (Finset.Subset.antisymm h12.2 h21.2)]

private lemma varietyV_eq (n : ℕ) :
    varietyV n = AddIdempSemiring.variety (MirrorWordFlatSemiring n) := rfl

/-- `W_1[σ] = V_1`. -/
theorem varietyW1_sigma_eq_varietyV_one :
    varietyW1With sigmaEq = varietyV 1 := by
  rw [varietyV_eq, ← AddIdempSemiring.variety_eq_of_equiv a1FlatEquiv]
  refine Set.Subset.antisymm ?_ ?_
  · intro A hA
    rw [AddIdempSemiring.mem_variety_iff]
    intro eq0 heq
    obtain ⟨inst, hstr, hw1, hsig⟩ := bundled_varietyW1With_laws A hA
    rw [satisfiesEquation_iff_of_toStructure_eq hstr]
    let _ : AddIdempSemiring A := inst
    have hn := sigmaNormal_eq_of_A1Flat heq
    cases hs1 : sigmaNormal eq0.2.1 with
    | none =>
      have hs2 := hs1 ▸ hn
      intro v
      rcases varFinset_nonempty eq0.2.1 with ⟨i₀, _⟩
      rw [sigma_realize_none hw1 hsig hs1 v i₀, sigma_realize_none hw1 hsig hs2.symm v i₀]
    | some p =>
      have hs2 := (hs1 ▸ hn).symm
      intro v
      rw [sigma_realize_some hw1 hsig hs1 v, sigma_realize_some hw1 hsig hs2 v]
  · have hcl := isEquationalVariety_iff_closed.mp (isEquationalVariety_varietyW1With sigmaEq)
    rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
      Set.singleton_subset_iff, varietyW1With_def, mem_modelsFinEquations_iff]
    rintro eq0 (heq | heq)
    · rw [w1Basis_def] at heq
      rcases heq with hai | hw1
      · exact satisfies_aiAxioms (S := A1Flat) eq0 (Finset.mem_coe.mp hai)
      · exact a1Flat_satisfies_w1_and_sigma.1 eq0 (Finset.mem_coe.mp hw1)
    · rw [Set.mem_singleton_iff.mp heq]
      exact a1Flat_satisfies_w1_and_sigma.2

private inductive SigmaState : Type
  | linInL | linInQ | linOut | sqInL | sqInQ | sqOut | cube
  deriving DecidableEq

private instance : Fintype SigmaState :=
  ⟨{.linInL, .linInQ, .linOut, .sqInL, .sqInQ, .sqOut, .cube},
    fun x ↦ by cases x <;> simp⟩

private def SigmaState.isLin : SigmaState → Bool
  | .linInL | .linInQ | .linOut => true
  | _ => false

private def SigmaState.isSq : SigmaState → Bool
  | .sqInL | .sqInQ | .sqOut => true
  | _ => false

private def SigmaState.markInL : SigmaState → Bool
  | .linInL | .sqInL => true
  | _ => false

private def SigmaState.markInQ : SigmaState → Bool
  | .linInQ | .sqInQ => true
  | _ => false

private def SigmaState.isOut : SigmaState → Bool
  | .linOut | .sqOut | .cube => true
  | _ => false

private def SigmaValid (p : SigmaState × ℕ × ℕ) : Prop :=
  p.1.isOut = true → 0 < p.2.1 + p.2.2

private abbrev SigmaEnc := { p : SigmaState × ℕ × ℕ // SigmaValid p }

private def sigmaLSet (c : SigmaEnc) : Finset (Fin (1 + c.1.2.1 + c.1.2.2)) :=
  (if c.1.1.markInL then {0} else ∅) ∪
    Finset.univ.filter fun i ↦ 1 ≤ i.1 ∧ i.1 ≤ c.1.2.1

private def sigmaQSet (c : SigmaEnc) : Finset (Fin (1 + c.1.2.1 + c.1.2.2)) :=
  (if c.1.1.markInQ then {0} else ∅) ∪
    Finset.univ.filter fun i ↦ 1 + c.1.2.1 ≤ i.1

private def sigmaRhsWords (c : SigmaEnc) :
    Finset (FreeSemigroup (Fin (1 + c.1.2.1 + c.1.2.2))) :=
  (sigmaLSet c).image FreeSemigroup.of ∪
    (sigmaQSet c).image fun z ↦ FreeSemigroup.of z * FreeSemigroup.of z

private lemma sigmaRhsWords_nonempty (c : SigmaEnc) : (sigmaRhsWords c).Nonempty := by
  by_cases hL : c.1.1.markInL = true
  · exact ⟨FreeSemigroup.of 0, Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_union_left _ (by simp [hL])))⟩
  · by_cases hQ : c.1.1.markInQ = true
    · exact ⟨FreeSemigroup.of 0 * FreeSemigroup.of 0, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_union_left _ (by simp [hQ])))⟩
    · have hout : c.1.1.isOut = true := by
        cases hc : c.1.1 <;> rw [hc] at hL hQ <;>
          first | exact rfl | exact (hL rfl).elim | exact (hQ rfl).elim
      have hpos := c.2 hout
      by_cases hl : 0 < c.1.2.1
      · refine ⟨FreeSemigroup.of ⟨1, by omega⟩, Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_union_right _ ?_))⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_refl _, hl⟩
      · refine ⟨FreeSemigroup.of ⟨1 + c.1.2.1, by omega⟩ *
            FreeSemigroup.of ⟨1 + c.1.2.1, by omega⟩, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_union_right _ ?_))⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_refl _⟩

private noncomputable def sigmaRhsTerm (c : SigmaEnc) :
    addIdempSemiring.Term (Fin (1 + c.1.2.1 + c.1.2.2)) :=
  finsetToTerm (sigmaRhsWords c) (sigmaRhsWords_nonempty c)

private def sigmaLhsTerm (c : SigmaEnc) :
    addIdempSemiring.Term (Fin (1 + c.1.2.1 + c.1.2.2)) :=
  if c.1.1.isLin then .var 0
  else if c.1.1.isSq then mulTerm (.var 0) (.var 0)
  else powSuccTerm (.var 0) 2

private noncomputable def sigmaToEq (c : SigmaEnc) : addIdempSemiring.FinEquation :=
  ⟨1 + c.1.2.1 + c.1.2.2, addTerm (sigmaLhsTerm c) (sigmaRhsTerm c), sigmaRhsTerm c⟩

private lemma sigmaRhsTerm_realize {S : Type*} [AddIdempSemiring S] (c : SigmaEnc)
    (v : Fin (1 + c.1.2.1 + c.1.2.2) → S) {b : S} :
    natLE ((sigmaRhsTerm c).realize v) b ↔
      (∀ z ∈ sigmaLSet c, natLE (v z) b) ∧ (∀ z ∈ sigmaQSet c, natLE (v z * v z) b) := by
  rw [sigmaRhsTerm, realize_finsetToTerm, finsetSum_natLE_iff]
  simp only [sigmaRhsWords, Finset.mem_union, Finset.mem_image]
  constructor
  · intro h
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simpa using h (FreeSemigroup.of z) (Or.inl ⟨z, hz, rfl⟩)
    · simpa using h (FreeSemigroup.of z * FreeSemigroup.of z) (Or.inr ⟨z, hz, rfl⟩)
  · rintro ⟨hL, hQ⟩ w (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · simpa using hL z hz
    · simpa using hQ z hz

private lemma sigmaToEq_mono_of {T : Type*} [AddIdempSemiring T] :
    ∀ ⦃c₁ c₂ : SigmaEnc⦄,
    (c₁.1.1 = c₂.1.1 ∧ c₁.1.2.1 ≤ c₂.1.2.1 ∧ c₁.1.2.2 ≤ c₂.1.2.2) →
    SatisfiesEquation T (sigmaToEq c₁).2.1 (sigmaToEq c₁).2.2 →
    SatisfiesEquation T (sigmaToEq c₂).2.1 (sigmaToEq c₂).2.2 := by
  rintro ⟨⟨st₁, l₁, q₁⟩, h1⟩ ⟨⟨st₂, l₂, q₂⟩, h2⟩ ⟨hst, hl, hq⟩ hsat
  dsimp only at hst hl hq
  subst hst
  dsimp only [sigmaToEq] at hsat ⊢
  let θ : Fin (1 + l₁ + q₁) → Fin (1 + l₂ + q₂) := fun i ↦
    if i.1 = 0 then ⟨0, by omega⟩
    else if h : i.1 ≤ l₁ then ⟨i.1, by omega⟩
    else ⟨1 + l₂ + (i.1 - (1 + l₁)), by omega⟩
  intro v
  have h1v := hsat (v ∘ θ)
  simp only [realize_addTerm] at h1v ⊢
  rw [← natLE_iff] at h1v ⊢
  have hle_lhs : (sigmaLhsTerm ⟨(st₁, l₁, q₁), h1⟩).realize (v ∘ θ) =
      (sigmaLhsTerm ⟨(st₁, l₂, q₂), h2⟩).realize v := by
    have hθ0 : θ 0 = 0 := by simp [θ]
    cases st₁ <;> simp [sigmaLhsTerm, SigmaState.isLin, SigmaState.isSq, hθ0]
  have hle_rhs : natLE ((sigmaRhsTerm ⟨(st₁, l₁, q₁), h1⟩).realize (v ∘ θ))
      ((sigmaRhsTerm ⟨(st₁, l₂, q₂), h2⟩).realize v) := by
    rw [sigmaRhsTerm_realize ⟨(st₁, l₁, q₁), h1⟩]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hz2 : θ z ∈ sigmaLSet ⟨(st₁, l₂, q₂), h2⟩ := by
        simp only [sigmaLSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hz ⊢
        rcases hz with h0 | ⟨hlo, hhi⟩
        · split_ifs at h0 with hm
          · rw [Finset.mem_singleton.mp h0]; exact Or.inl (by simp [hm, θ])
          · simp at h0
        · right
          have hne : z.1 ≠ 0 := by omega
          simp only [θ, hne, ↓reduceIte, hhi, ↓reduceDIte]
          omega
      exact ((sigmaRhsTerm_realize ⟨(st₁, l₂, q₂), h2⟩ v).mp (natLE_refl _)).1 (θ z) hz2
    · have hz2 : θ z ∈ sigmaQSet ⟨(st₁, l₂, q₂), h2⟩ := by
        simp only [sigmaQSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hz ⊢
        rcases hz with h0 | hlo
        · split_ifs at h0 with hm
          · rw [Finset.mem_singleton.mp h0]; exact Or.inl (by simp [hm, θ])
          · simp at h0
        · right
          have hne : z.1 ≠ 0 := by omega
          have hnot : ¬ z.1 ≤ l₁ := by omega
          simp only [θ, hne, ↓reduceIte, hnot, ↓reduceDIte]
          omega
      exact ((sigmaRhsTerm_realize ⟨(st₁, l₂, q₂), h2⟩ v).mp (natLE_refl _)).2 (θ z) hz2
  exact natLE_trans (hle_lhs ▸ h1v) hle_rhs

private lemma sigmaToEq_mono : ∀ ⦃c₁ c₂ : SigmaEnc⦄,
    (c₁.1.1 = c₂.1.1 ∧ c₁.1.2.1 ≤ c₂.1.2.1 ∧ c₁.1.2.2 ≤ c₂.1.2.2) →
    ∀ A : Bundled.{0} addIdempSemiring.Structure, A ∈ varietyW1With sigmaEq →
      SatisfiesEquation A (sigmaToEq c₁).2.1 (sigmaToEq c₁).2.2 →
      SatisfiesEquation A (sigmaToEq c₂).2.1 (sigmaToEq c₂).2.2 := by
  intro c₁ c₂ hrel A hA hsat
  obtain ⟨inst, hstr, _, _⟩ := bundled_varietyW1With_laws A hA
  rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hsat ⊢
  exact @sigmaToEq_mono_of A inst c₁ c₂ hrel hsat

private def sigmaMap {n : ℕ} (m : Fin n) (L Q : Finset (Fin n))
    (i : Fin (1 + L.card + Q.card)) : Fin n :=
  if h0 : i.1 = 0 then m
  else if h1 : i.1 - 1 < L.card then
    (L.sort (· ≤ ·))[i.1 - 1]'(by simpa [L.length_sort] using h1)
  else (Q.sort (· ≤ ·))[i.1 - 1 - L.card]'(by have := i.isLt; rw [Q.length_sort]; omega)

private lemma sigmaMap_injOn_pos {n : ℕ} (m : Fin n) {L Q : Finset (Fin n)} (hdisj : Disjoint L Q)
    {i j : Fin (1 + L.card + Q.card)} (hi : 1 ≤ i.1) (hj : 1 ≤ j.1)
    (heq : sigmaMap m L Q i = sigmaMap m L Q j) : i = j := by
  have hi0 : i.1 ≠ 0 := by omega
  have hj0 : j.1 ≠ 0 := by omega
  simp only [sigmaMap, hi0, hj0, ↓reduceDIte] at heq
  split_ifs at heq with hiL hjL hjL
  · have hget := (L.sort_nodup (· ≤ ·)).getElem_inj_iff
      (hi := by rw [L.length_sort]; exact hiL)
      (hj := by rw [L.length_sort]; exact hjL)
    have hij := hget.mp heq
    exact Fin.ext (by omega)
  · exfalso
    have hiL' : i.1 - 1 < (L.sort (· ≤ ·)).length := by rw [L.length_sort]; exact hiL
    have hjQ' : j.1 - 1 - L.card < (Q.sort (· ≤ ·)).length := by
      rw [Q.length_sort]; have := j.isLt; omega
    have hL : (L.sort (· ≤ ·))[i.1 - 1]'hiL' ∈ L :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hQ : (Q.sort (· ≤ ·))[j.1 - 1 - L.card]'hjQ' ∈ Q :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    exact Finset.disjoint_left.mp hdisj hL (heq ▸ hQ)
  · exfalso
    have hiQ' : i.1 - 1 - L.card < (Q.sort (· ≤ ·)).length := by
      rw [Q.length_sort]; have := i.isLt; omega
    have hjL' : j.1 - 1 < (L.sort (· ≤ ·)).length := by rw [L.length_sort]; exact hjL
    have hQ : (Q.sort (· ≤ ·))[i.1 - 1 - L.card]'hiQ' ∈ Q :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hL : (L.sort (· ≤ ·))[j.1 - 1]'hjL' ∈ L :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    exact Finset.disjoint_left.mp hdisj hL (heq.symm ▸ hQ)
  · have hiQ : i.1 - 1 - L.card < (Q.sort (· ≤ ·)).length := by
      rw [Q.length_sort]; have := i.isLt; omega
    have hjQ : j.1 - 1 - L.card < (Q.sort (· ≤ ·)).length := by
      rw [Q.length_sort]; have := j.isLt; omega
    have hget := (Q.sort_nodup (· ≤ ·)).getElem_inj_iff (hi := hiQ) (hj := hjQ)
    have hij := hget.mp heq
    exact Fin.ext (by omega)

private lemma sigmaMap_mem_L {n : ℕ} (m : Fin n) {L Q : Finset (Fin n)} {z : Fin n} (hz : z ∈ L) :
    ∃ i : Fin (1 + L.card + Q.card), 1 ≤ i.1 ∧ i.1 ≤ L.card ∧ sigmaMap m L Q i = z := by
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hz)
  rw [L.length_sort] at hk
  refine ⟨⟨1 + k, by omega⟩, show 1 ≤ 1 + k by omega, show 1 + k ≤ L.card by omega, ?_⟩
  simp [sigmaMap, hk, hkz]

private lemma sigmaMap_mem_Q {n : ℕ} (m : Fin n) {L Q : Finset (Fin n)} {z : Fin n} (hz : z ∈ Q) :
    ∃ i : Fin (1 + L.card + Q.card), 1 + L.card ≤ i.1 ∧ sigmaMap m L Q i = z := by
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hz)
  rw [Q.length_sort] at hk
  refine ⟨⟨1 + L.card + k, by omega⟩, show 1 + L.card ≤ 1 + L.card + k by omega, ?_⟩
  have h1 : 1 + L.card + k ≠ 0 := by omega
  have h2 : ¬ (1 + L.card + k - 1 < L.card) := by omega
  simp only [sigmaMap, h1, h2, ↓reduceDIte]
  simpa [show 1 + L.card + k - 1 - L.card = k by omega] using hkz

private lemma sigmaMap_mem_L_or_Q {n : ℕ} (m : Fin n) {L Q : Finset (Fin n)}
    (i : Fin (1 + L.card + Q.card)) (hi : 1 ≤ i.1) :
    (i.1 ≤ L.card ∧ sigmaMap m L Q i ∈ L) ∨ (1 + L.card ≤ i.1 ∧ sigmaMap m L Q i ∈ Q) := by
  have hi0 : i.1 ≠ 0 := by omega
  simp only [sigmaMap, hi0, ↓reduceDIte]
  split_ifs with hL
  · exact Or.inl ⟨by omega, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)⟩
  · exact Or.inr ⟨by omega, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)⟩

private def sigmaStateOf (isLin bL bQ : Bool) : SigmaState :=
  match isLin, bL, bQ with
  | true, true, _ => .linInL
  | true, false, true => .linInQ
  | true, false, false => .linOut
  | false, true, _ => .sqInL
  | false, false, true => .sqInQ
  | false, false, false => .sqOut

private abbrev mkSigmaLinSq (isLin : Bool) {n : ℕ} (m : Fin n) (L Q : Finset (Fin n))
    (hne : (L ∪ Q).Nonempty) : SigmaEnc :=
  ⟨(sigmaStateOf isLin (decide (m ∈ L)) (decide (m ∈ Q)), (L.erase m).card, (Q.erase m).card),
    fun hout ↦ by
      have hmL : m ∉ L := fun hL ↦ by
        have hb : decide (m ∈ L) = true := decide_eq_true hL
        cases isLin <;> cases hQ : decide (m ∈ Q) <;>
          simp [sigmaStateOf, hb, hQ, SigmaState.isOut] at hout
      have hmQ : m ∉ Q := fun hQ ↦ by
        have hb : decide (m ∈ Q) = true := decide_eq_true hQ
        cases isLin <;> cases hL : decide (m ∈ L) <;>
          simp [sigmaStateOf, hL, hb, SigmaState.isOut] at hout
      rw [Finset.erase_eq_of_notMem hmL, Finset.erase_eq_of_notMem hmQ]
      rcases hne with ⟨z, hz⟩
      rcases Finset.mem_union.mp hz with hz | hz
      · exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨z, hz⟩) (Nat.le_add_right _ _)
      · exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨z, hz⟩) (Nat.le_add_left _ _)⟩

private abbrev mkSigmaCube {n : ℕ} (L Q : Finset (Fin n)) (hne : (L ∪ Q).Nonempty) : SigmaEnc :=
  ⟨(.cube, L.card, Q.card), fun _ ↦ by
    rcases hne with ⟨z, hz⟩
    rcases Finset.mem_union.mp hz with hz | hz
    · exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨z, hz⟩) (Nat.le_add_right _ _)
    · exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨z, hz⟩) (Nat.le_add_left _ _)⟩

private lemma mkSigmaLinSq_sat_iff {n : ℕ} (isLin : Bool) (m : Fin n) {L Q : Finset (Fin n)}
    (hdisj : Disjoint L Q) (hne : (L ∪ Q).Nonempty)
    {T : Type*} [AddIdempSemiring T] :
    SatisfiesEquation T (sigmaToEq (mkSigmaLinSq isLin m L Q hne)).2.1
      (sigmaToEq (mkSigmaLinSq isLin m L Q hne)).2.2 ↔
      ∀ v : Fin n → T, natLE (if isLin then v m else v m * v m)
        (finsetSum (L ∪ Q) hne fun z ↦ if z ∈ L then v z else v z * v z) := by
  dsimp only [sigmaToEq]
  have hdisj' : Disjoint (L.erase m) (Q.erase m) :=
    hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  let φ := sigmaMap m (L.erase m) (Q.erase m)
  have hinj : Function.Injective φ := fun i j hij ↦ by
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · exfalso
      have hi : i = 0 := Fin.ext hi0
      rw [hi] at hij
      have hm : φ 0 = m := by simp [φ, sigmaMap]
      rcases sigmaMap_mem_L_or_Q m j (by omega) with ⟨_, hjL⟩ | ⟨_, hjQ⟩
      · change φ j ∈ L.erase m at hjL
        rw [← hij, hm] at hjL; exact (Finset.notMem_erase m L) hjL
      · change φ j ∈ Q.erase m at hjQ
        rw [← hij, hm] at hjQ; exact (Finset.notMem_erase m Q) hjQ
    · exfalso
      have hj : j = 0 := Fin.ext hj0
      rw [hj] at hij
      have hm : φ 0 = m := by simp [φ, sigmaMap]
      rcases sigmaMap_mem_L_or_Q m i (by omega) with ⟨_, hiL⟩ | ⟨_, hiQ⟩
      · change φ i ∈ L.erase m at hiL
        rw [hij, hm] at hiL; exact (Finset.notMem_erase m L) hiL
      · change φ i ∈ Q.erase m at hiQ
        rw [hij, hm] at hiQ; exact (Finset.notMem_erase m Q) hiQ
    · exact sigmaMap_injOn_pos m hdisj' (by omega) (by omega) hij
  have hc_isLin : (mkSigmaLinSq isLin m L Q hne).1.1.isLin = isLin := by
    cases isLin <;> cases hL : decide (m ∈ L) <;> cases hQ : decide (m ∈ Q) <;>
      simp [sigmaStateOf, hL, hQ, SigmaState.isLin]
  have hc_isSq : (mkSigmaLinSq isLin m L Q hne).1.1.isSq = !isLin := by
    cases isLin <;> cases hL : decide (m ∈ L) <;> cases hQ : decide (m ∈ Q) <;>
      simp [sigmaStateOf, hL, hQ, SigmaState.isSq]
  have hc_inL : (mkSigmaLinSq isLin m L Q hne).1.1.markInL = decide (m ∈ L) := by
    cases isLin <;> cases hL : decide (m ∈ L) <;> cases hQ : decide (m ∈ Q) <;>
      simp [sigmaStateOf, hL, hQ, SigmaState.markInL]
  have hc_inQ : (mkSigmaLinSq isLin m L Q hne).1.1.markInQ = decide (m ∈ Q) := by
    by_cases hQ : m ∈ Q
    · have hL : m ∉ L := Finset.disjoint_right.mp hdisj hQ
      cases isLin <;> simp [sigmaStateOf, hL, hQ, SigmaState.markInQ]
    · cases isLin <;> cases hL : decide (m ∈ L) <;>
        simp [sigmaStateOf, hL, hQ, SigmaState.markInQ]
  have hrhs : ∀ (w : Fin n → T) (v : Fin (1 + (L.erase m).card + (Q.erase m).card) → T),
      (∀ i, v i = w (φ i)) →
      (sigmaRhsTerm (mkSigmaLinSq isLin m L Q hne)).realize v =
        finsetSum (L ∪ Q) hne fun z ↦ if z ∈ L then w z else w z * w z := by
    intro w v hvw
    refine natLE_antisymm ?_ ?_
    · rw [sigmaRhsTerm_realize (mkSigmaLinSq isLin m L Q hne)]
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [hvw z]
        have hmem : φ z ∈ L := by
          simp only [sigmaLSet, hc_inL, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and] at hz
          rcases hz with h0 | ⟨h1, h2⟩
          · split_ifs at h0 with hmL
            · rw [Finset.mem_singleton.mp h0]; simpa [φ, sigmaMap] using of_decide_eq_true hmL
            · simp at h0
          · rcases sigmaMap_mem_L_or_Q m z h1 with ⟨_, hzL⟩ | ⟨hlo, _⟩
            · exact Finset.erase_subset _ _ hzL
            · change _ ≤ (L.erase m).card at h2; omega
        simpa [hmem] using natLE_finsetSum hne
          (fun x ↦ if x ∈ L then w x else w x * w x) (Finset.mem_union_left _ hmem)
      · rw [hvw z]
        have hmem : φ z ∈ Q := by
          simp only [sigmaQSet, hc_inQ, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and] at hz
          rcases hz with h0 | h1
          · split_ifs at h0 with hmQ
            · rw [Finset.mem_singleton.mp h0]; simpa [φ, sigmaMap] using of_decide_eq_true hmQ
            · simp at h0
          · rcases sigmaMap_mem_L_or_Q m z
                (by change 1 + (L.erase m).card ≤ z.1 at h1; omega) with
              ⟨hhi, _⟩ | ⟨_, hzQ⟩
            · change 1 + (L.erase m).card ≤ z.1 at h1; omega
            · exact Finset.erase_subset _ _ hzQ
        have hnotL : φ z ∉ L := Finset.disjoint_right.mp hdisj hmem
        simpa [hnotL] using natLE_finsetSum hne
          (fun x ↦ if x ∈ L then w x else w x * w x) (Finset.mem_union_right _ hmem)
    · rw [finsetSum_natLE_iff]
      intro z hz
      rcases Finset.mem_union.mp hz with hzL | hzQ
      · simp only [hzL, ↓reduceIte]
        by_cases hzm : z = m
        · have hmL : m ∈ L := hzm ▸ hzL
          have h0L : (0 : Fin (1 + (L.erase m).card + (Q.erase m).card)) ∈
              sigmaLSet (mkSigmaLinSq isLin m L Q hne) := by
            refine Finset.mem_union_left _ ?_
            have htrue : (mkSigmaLinSq isLin m L Q hne).1.1.markInL = true :=
              hc_inL.trans (decide_eq_true hmL)
            simp [htrue]
          have h0 :=
            ((sigmaRhsTerm_realize (mkSigmaLinSq isLin m L Q hne) v).mp (natLE_refl _)).1 0 h0L
          have hφ0 : φ 0 = z := by simp [φ, sigmaMap, hzm]
          rwa [hvw 0, hφ0] at h0
        · obtain ⟨i, hi1, hi2, hi_eq⟩ :=
            sigmaMap_mem_L m (Q := Q.erase m) (Finset.mem_erase.mpr ⟨hzm, hzL⟩)
          have hiL : i ∈ sigmaLSet (mkSigmaLinSq isLin m L Q hne) := by
            simp only [sigmaLSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr ⟨hi1, hi2⟩
          simpa [hvw i, φ, hi_eq] using
            ((sigmaRhsTerm_realize (mkSigmaLinSq isLin m L Q hne) v).mp (natLE_refl _)).1 i hiL
      · have hzL : z ∉ L := Finset.disjoint_right.mp hdisj hzQ
        simp only [hzL, ↓reduceIte]
        by_cases hzm : z = m
        · have hmQ : m ∈ Q := hzm ▸ hzQ
          have h0Q : (0 : Fin (1 + (L.erase m).card + (Q.erase m).card)) ∈
              sigmaQSet (mkSigmaLinSq isLin m L Q hne) := by
            refine Finset.mem_union_left _ ?_
            have htrue : (mkSigmaLinSq isLin m L Q hne).1.1.markInQ = true :=
              hc_inQ.trans (decide_eq_true hmQ)
            simp [htrue]
          have h0 :=
            ((sigmaRhsTerm_realize (mkSigmaLinSq isLin m L Q hne) v).mp (natLE_refl _)).2 0 h0Q
          have hφ0 : φ 0 = z := by simp [φ, sigmaMap, hzm]
          rwa [hvw 0, hφ0] at h0
        · obtain ⟨i, hi1, hi_eq⟩ :=
            sigmaMap_mem_Q m (L := L.erase m) (Finset.mem_erase.mpr ⟨hzm, hzQ⟩)
          have hiQ : i ∈ sigmaQSet (mkSigmaLinSq isLin m L Q hne) := by
            simp only [sigmaQSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr hi1
          simpa [hvw i, φ, hi_eq] using
            ((sigmaRhsTerm_realize (mkSigmaLinSq isLin m L Q hne) v).mp (natLE_refl _)).2 i hiQ
  have hlhs : ∀ (w : Fin n → T) (v : Fin (1 + (L.erase m).card + (Q.erase m).card) → T),
      v 0 = w m →
      (sigmaLhsTerm (mkSigmaLinSq isLin m L Q hne)).realize v =
        if isLin then w m else w m * w m := by
    intro w v hv0
    cases isLin <;> simp [sigmaLhsTerm, hc_isLin, hc_isSq, realize_mulTerm, Term.realize_var, hv0]
  constructor
  · intro hsat w
    have hsat' := hsat (w ∘ φ)
    simp only [realize_addTerm, ← natLE_iff] at hsat'
    have hφ0 : (w ∘ φ) 0 = w m := by simp [φ, sigmaMap]
    rwa [hlhs w (w ∘ φ) hφ0, hrhs w (w ∘ φ) (fun _ ↦ rfl)] at hsat'
  · intro hsat v
    let w : Fin n → T := fun z ↦
      if h : ∃ i, φ i = z then v (Classical.choose h) else v 0
    have hw : ∀ i, v i = w (φ i) := fun i ↦ by
      have hex : ∃ j, φ j = φ i := ⟨i, rfl⟩
      simp only [w, hex, ↓reduceDIte]
      exact congrArg v (hinj (Classical.choose_spec hex)).symm
    have hwm : v 0 = w m := by
      have hφ0 : φ 0 = m := by simp [φ, sigmaMap]
      exact (hw 0).trans (congrArg w hφ0)
    rw [realize_addTerm, ← natLE_iff, hlhs w v hwm, hrhs w v hw]
    exact hsat w

private lemma mkSigmaCube_sat_iff {n : ℕ} {L Q : Finset (Fin n)} (hdisj : Disjoint L Q)
    (hne : (L ∪ Q).Nonempty) {T : Type*} [AddIdempSemiring T]
    (hcube_eq : ∀ x y : T, x * x * x = y * y * y) (i₀ : Fin n) :
    SatisfiesEquation T (sigmaToEq (mkSigmaCube L Q hne)).2.1
      (sigmaToEq (mkSigmaCube L Q hne)).2.2 ↔
      ∀ v : Fin n → T, natLE (v i₀ * v i₀ * v i₀)
        (finsetSum (L ∪ Q) hne fun z ↦ if z ∈ L then v z else v z * v z) := by
  dsimp only [sigmaToEq]
  let φ := sigmaMap i₀ L Q
  have hrhs : ∀ (w : Fin n → T) (v : Fin (1 + L.card + Q.card) → T),
      (∀ i : Fin (1 + L.card + Q.card), 1 ≤ i.1 → v i = w (φ i)) →
      (sigmaRhsTerm (mkSigmaCube L Q hne)).realize v =
        finsetSum (L ∪ Q) hne fun z ↦ if z ∈ L then w z else w z * w z := by
    intro w v hvw
    refine natLE_antisymm ?_ ?_
    · rw [sigmaRhsTerm_realize (mkSigmaCube L Q hne)]
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · simp only [sigmaLSet, mkSigmaCube, SigmaState.markInL, Bool.false_eq_true, ↓reduceIte,
          Finset.empty_union, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [hvw z hz.1]
        rcases sigmaMap_mem_L_or_Q i₀ z hz.1 with ⟨_, hzL⟩ | ⟨hlo, _⟩
        · simpa [hzL] using natLE_finsetSum hne
            (fun x ↦ if x ∈ L then w x else w x * w x) (Finset.mem_union_left _ hzL)
        · omega
      · simp only [sigmaQSet, mkSigmaCube, SigmaState.markInQ, Bool.false_eq_true, ↓reduceIte,
          Finset.empty_union, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hz1 : 1 ≤ z.1 := by change 1 + L.card ≤ z.1 at hz; omega
        rw [hvw z hz1]
        rcases sigmaMap_mem_L_or_Q i₀ z hz1 with ⟨hhi, _⟩ | ⟨_, hzQ⟩
        · change 1 + L.card ≤ z.1 at hz; omega
        · have hnotL : φ z ∉ L := Finset.disjoint_right.mp hdisj hzQ
          simpa [φ, hnotL] using natLE_finsetSum hne
            (fun x ↦ if x ∈ L then w x else w x * w x) (Finset.mem_union_right _ hzQ)
    · rw [finsetSum_natLE_iff]
      intro z hz
      rcases Finset.mem_union.mp hz with hzL | hzQ
      · simp only [hzL, ↓reduceIte]
        obtain ⟨i, hi1, hi2, hi_eq⟩ := sigmaMap_mem_L i₀ (Q := Q) hzL
        have hiL : i ∈ sigmaLSet (mkSigmaCube L Q hne) := by
          simp only [sigmaLSet, mkSigmaCube, SigmaState.markInL, Bool.false_eq_true, ↓reduceIte,
            Finset.empty_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hi1, hi2⟩
        simpa [hvw i hi1, φ, hi_eq] using
          ((sigmaRhsTerm_realize (mkSigmaCube L Q hne) v).mp (natLE_refl _)).1 i hiL
      · have hzL : z ∉ L := Finset.disjoint_right.mp hdisj hzQ
        simp only [hzL, ↓reduceIte]
        obtain ⟨i, hi1, hi_eq⟩ := sigmaMap_mem_Q i₀ (L := L) hzQ
        have hiQ : i ∈ sigmaQSet (mkSigmaCube L Q hne) := by
          simp only [sigmaQSet, mkSigmaCube, SigmaState.markInQ, Bool.false_eq_true, ↓reduceIte,
            Finset.empty_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hi1
        simpa [hvw i (by omega), φ, hi_eq] using
          ((sigmaRhsTerm_realize (mkSigmaCube L Q hne) v).mp (natLE_refl _)).2 i hiQ
  have hlhs : ∀ (w : Fin n → T) (v : Fin (1 + L.card + Q.card) → T),
      (sigmaLhsTerm (mkSigmaCube L Q hne)).realize v = w i₀ * w i₀ * w i₀ := fun w v ↦ by
    simp only [sigmaLhsTerm, mkSigmaCube, SigmaState.isLin, SigmaState.isSq, Bool.false_eq_true,
      ↓reduceIte, realize_powSuccTerm]
    exact hcube_eq (v 0) (w i₀)
  constructor
  · intro hsat w
    have hsat' := hsat (w ∘ φ)
    simp only [realize_addTerm, ← natLE_iff] at hsat'
    rwa [hlhs w (w ∘ φ), hrhs w (w ∘ φ) (fun _ _ ↦ rfl)] at hsat'
  · intro hsat v
    let w : Fin n → T := fun z ↦
      if h : ∃ i : Fin (1 + L.card + Q.card), 1 ≤ i.1 ∧ φ i = z then
        v (Classical.choose h)
      else v 0
    have hw : ∀ i : Fin (1 + L.card + Q.card), 1 ≤ i.1 → v i = w (φ i) := fun i hi ↦ by
      have hex : ∃ j : Fin (1 + L.card + Q.card), 1 ≤ j.1 ∧ φ j = φ i := ⟨i, hi, rfl⟩
      simp only [w, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      exact congrArg v (sigmaMap_injOn_pos i₀ hdisj hspec.1 hi hspec.2).symm
    rw [realize_addTerm, ← natLE_iff, hlhs w v, hrhs w v hw]
    exact hsat w

private noncomputable def sigmaEncAbsorb {n : ℕ} (_i₀ : Fin n)
    (w : FreeSemigroup (Fin n)) (u : addIdempSemiring.Term (Fin n)) : Finset SigmaEnc :=
  match sigmaNormal u with
  | none => ∅
  | some p =>
    if hne : (p.1 ∪ p.2).Nonempty then
      if w.length = 1 then {mkSigmaLinSq true w.head p.1 p.2 hne}
      else if w.length = 2 then
        if w.vars.card = 1 then {mkSigmaLinSq false w.head p.1 p.2 hne}
        else {mkSigmaLinSq false (w.vars.min' w.vars_nonempty) p.1 p.2 hne,
          mkSigmaLinSq false (w.vars.max' w.vars_nonempty) p.1 p.2 hne}
      else {mkSigmaCube p.1 p.2 hne}
    else ∅

private lemma sigma_min_lt_max {n : ℕ} {w : FreeSemigroup (Fin n)} (hcard : w.vars.card ≠ 1) :
    w.vars.min' w.vars_nonempty ≠ w.vars.max' w.vars_nonempty := fun heq ↦ by
  apply hcard
  rw [Finset.card_eq_one]
  refine ⟨w.vars.min' w.vars_nonempty, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.min'_mem _ _, fun z hz ↦ le_antisymm
      ((Finset.le_max' _ _ hz).trans heq.symm.le) (Finset.min'_le _ _ hz)⟩⟩

private lemma sigma_encAbsorb_valid {T : Type*} [AddIdempSemiring T]
    (hw1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hsig : SatisfiesEquation T sigmaEq.2.1 sigmaEq.2.2)
    {n : ℕ} (i₀ : Fin n) (w : FreeSemigroup (Fin n)) (u : addIdempSemiring.Term (Fin n))
    (hwu : SatisfiesEquation T (addTerm w.toTerm u) u) :
    ∀ c ∈ sigmaEncAbsorb i₀ w u, SatisfiesEquation T (sigmaToEq c).2.1 (sigmaToEq c).2.2 := by
  classical
  intro c hc
  obtain ⟨hs, hcube_eq, _, _, hmul3⟩ := sigma_algebra hw1 hsig
  have hwu_le : ∀ v : Fin n → T, natLE (FreeSemigroup.lift v w) (u.realize v) := fun v ↦ by
    have := hwu v; rwa [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff] at this
  dsimp only [sigmaEncAbsorb] at hc
  cases hn : sigmaNormal u with
  | none => rw [hn] at hc; simp at hc
  | some p =>
    rw [hn] at hc
    have hne := (sigmaNormal_nonempty hn).1
    have hdisj := (sigmaNormal_nonempty hn).2
    simp only [hne, ↓reduceDIte] at hc
    have hreal : ∀ v : Fin n → T, u.realize v =
        finsetSum (p.1 ∪ p.2) hne fun z ↦ if z ∈ p.1 then v z else v z * v z :=
      sigma_realize_some hw1 hsig hn
    split_ifs at hc with h1 h2 hc1
    · rw [Finset.mem_singleton.mp hc, mkSigmaLinSq_sat_iff true w.head hdisj hne]
      intro v
      have hle := hwu_le v
      rw [word_length_one_eq w h1, FreeSemigroup.lift_of, hreal v] at hle
      exact hle
    · rw [Finset.mem_singleton.mp hc, mkSigmaLinSq_sat_iff false w.head hdisj hne]
      intro v
      have hle := hwu_le v
      obtain ⟨x, y, hxy⟩ := word_length_two_cases w h2
      have hxw : x = w.head := by
        have := congrArg FreeSemigroup.head hxy; simpa using this.symm
      have hyw : y = w.head := by
        have hmem : y ∈ w.vars := by rw [hxy]; simp
        rw [Finset.card_eq_one] at hc1
        rcases hc1 with ⟨z, hz⟩
        have hm : w.head ∈ ({z} : Finset (Fin n)) := hz ▸ FreeSemigroup.mem_vars.mpr
          (by simp [FreeSemigroup.toList_def])
        rw [hz, Finset.mem_singleton] at hmem; rw [Finset.mem_singleton] at hm
        exact hmem.trans hm.symm
      rw [hxy, hxw, hyw, map_mul, FreeSemigroup.lift_of, hreal v] at hle
      exact hle
    · have hsub_sq : ∀ {z : Fin n}, z ∈ w.vars → ∀ v : Fin n → T,
          natLE (v z * v z) (u.realize v) := fun {z} hz v ↦ by
        obtain ⟨x, y, rfl⟩ := word_length_two_cases w h2
        have hle := hwu_le v
        rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, hs (v x) (v y)] at hle
        have hzxy : z = x ∨ z = y := by simpa [FreeSemigroup.vars_mul] using hz
        rcases hzxy with rfl | rfl
        · exact natLE_trans (natLE_add_left _ _) hle
        · exact natLE_trans (natLE_add_right _ _) hle
      rw [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · rw [mkSigmaLinSq_sat_iff false _ hdisj hne]
        intro v; rw [← hreal v]; exact hsub_sq (Finset.min'_mem _ _) v
      · rw [mkSigmaLinSq_sat_iff false _ hdisj hne]
        intro v; rw [← hreal v]; exact hsub_sq (Finset.max'_mem _ _) v
    · have hw3 : 3 ≤ w.length := by
        have hw1' : 1 ≤ w.length := by
          rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
        omega
      rw [Finset.mem_singleton.mp hc, mkSigmaCube_sat_iff hdisj hne hcube_eq i₀]
      intro v
      have hle := hwu_le v
      rw [sigma_lift_three_le hcube_eq hmul3 v hw3 (v i₀), hreal v] at hle
      exact hle

private lemma sigma_encAbsorb_suff {T : Type*} [AddIdempSemiring T]
    (hw1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hsig : SatisfiesEquation T sigmaEq.2.1 sigmaEq.2.2)
    {n : ℕ} (i₀ : Fin n) (w : FreeSemigroup (Fin n)) (u : addIdempSemiring.Term (Fin n))
    (hS : ∀ c ∈ sigmaEncAbsorb i₀ w u, SatisfiesEquation T (sigmaToEq c).2.1 (sigmaToEq c).2.2) :
    SatisfiesEquation T (addTerm w.toTerm u) u := by
  classical
  obtain ⟨hs, hcube_eq, htop, _, hmul3⟩ := sigma_algebra hw1 hsig
  intro v
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff]
  cases hn : sigmaNormal u with
  | none =>
    rw [sigma_realize_none hw1 hsig hn v i₀, natLE_iff, add_comm]
    exact htop (v i₀) _
  | some p =>
    have hne := (sigmaNormal_nonempty hn).1
    have hdisj := (sigmaNormal_nonempty hn).2
    rw [sigma_realize_some hw1 hsig hn v]
    have hS' : ∀ c ∈ sigmaEncAbsorb i₀ w u,
        SatisfiesEquation T (sigmaToEq c).2.1 (sigmaToEq c).2.2 := hS
    dsimp only [sigmaEncAbsorb] at hS'
    rw [hn] at hS'
    simp only [hne, ↓reduceDIte] at hS'
    split_ifs at hS' with h1 h2 hc1
    · rw [word_length_one_eq w h1, FreeSemigroup.lift_of]
      exact (mkSigmaLinSq_sat_iff true w.head hdisj hne).mp
        (hS' _ (Finset.mem_singleton_self _)) v
    · obtain ⟨x, y, hxy⟩ := word_length_two_cases w h2
      have hxw : x = w.head := by
        have := congrArg FreeSemigroup.head hxy; simpa using this.symm
      have hyw : y = w.head := by
        have hmem : y ∈ w.vars := by rw [hxy]; simp
        rw [Finset.card_eq_one] at hc1
        rcases hc1 with ⟨z, hz⟩
        have hm : w.head ∈ ({z} : Finset (Fin n)) :=
          hz ▸ FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def])
        rw [hz, Finset.mem_singleton] at hmem; rw [Finset.mem_singleton] at hm
        exact hmem.trans hm.symm
      rw [hxy, hxw, hyw, map_mul, FreeSemigroup.lift_of]
      exact (mkSigmaLinSq_sat_iff false w.head hdisj hne).mp
        (hS' _ (Finset.mem_singleton_self _)) v
    · obtain ⟨x, y, hxy⟩ := word_length_two_cases w h2
      set a := w.vars.min' w.vars_nonempty
      set b := w.vars.max' w.vars_nonempty
      have ha := (mkSigmaLinSq_sat_iff false a hdisj hne).mp
        (hS' _ (Finset.mem_insert_self _ _)) v
      have hb := (mkSigmaLinSq_sat_iff false b hdisj hne).mp
        (hS' _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) v
      have hab_ne : a ≠ b := sigma_min_lt_max hc1
      have hw_vars : w.vars = {x, y} := by rw [hxy]; simp [FreeSemigroup.vars_mul]
      have hsub : {a, b} ⊆ w.vars := Finset.insert_subset_iff.mpr
        ⟨Finset.min'_mem _ _, Finset.singleton_subset_iff.mpr (Finset.max'_mem _ _)⟩
      have hcard2 : w.vars.card ≤ 2 := by rw [hw_vars]; exact Finset.card_le_two
      have heq_ab : w.vars = {a, b} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab_ne]; exact hcard2)).symm
      have hxa : x = a ∨ x = b := by
        have hx : x ∈ w.vars := by rw [hw_vars]; simp
        rw [heq_ab, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
      have hya : y = a ∨ y = b := by
        have hy : y ∈ w.vars := by rw [hw_vars]; simp
        rw [heq_ab, Finset.mem_insert, Finset.mem_singleton] at hy; exact hy
      rw [hxy, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, hs (v x) (v y)]
      refine add_natLE_iff.mpr ⟨?_, ?_⟩
      · rcases hxa with rfl | rfl <;> [exact ha; exact hb]
      · rcases hya with rfl | rfl <;> [exact ha; exact hb]
    · have hw3 : 3 ≤ w.length := by
        have hw1' : 1 ≤ w.length := by
          rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
        omega
      rw [sigma_lift_three_le hcube_eq hmul3 v hw3 (v i₀)]
      exact (mkSigmaCube_sat_iff hdisj hne hcube_eq i₀).mp
        (hS' _ (Finset.mem_singleton_self _)) v

private lemma sat_wordSupport_absorb_of {T : Type*} [AddIdempSemiring T] {α : Type*}
    [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α) (h : SatisfiesEquation T t₁ t₂) :
    (∀ w ∈ t₁.wordSupport, SatisfiesEquation T (addTerm w.toTerm t₂) t₂) ∧
    (∀ w ∈ t₂.wordSupport, SatisfiesEquation T (addTerm w.toTerm t₁) t₁) :=
  (AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb t₁ t₂).mp h

private lemma sat_of_wordSupport_absorb {T : Type*} [AddIdempSemiring T] {α : Type*}
    [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α)
    (h₁ : ∀ w ∈ t₁.wordSupport, SatisfiesEquation T (addTerm w.toTerm t₂) t₂)
    (h₂ : ∀ w ∈ t₂.wordSupport, SatisfiesEquation T (addTerm w.toTerm t₁) t₁) :
    SatisfiesEquation T t₁ t₂ :=
  (AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb t₁ t₂).mpr ⟨h₁, h₂⟩

/-- Every subvariety of `W_1[σ] = V_1` is finitely based. -/
theorem isHereditarilyFinitelyBased_varietyW1_sigma :
    IsHereditarilyFinitelyBasedClass (varietyW1With sigmaEq) := by
  classical
  rw [isHereditarilyFinitelyBasedClass_iff]
  intro X hXvar hXW
  let r : SigmaEnc → SigmaEnc → Prop := fun c₁ c₂ ↦
    c₁.1.1 = c₂.1.1 ∧ c₁.1.2.1 ≤ c₂.1.2.1 ∧ c₁.1.2.2 ≤ c₂.1.2.2
  have hr₀ : WellQuasiOrdered (fun a b : SigmaState × ℕ × ℕ ↦
      a.1 = b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2) :=
    (Finite.wellQuasiOrdered (· = ·)).prod_rel (wellQuasiOrdered_le.prod_rel wellQuasiOrdered_le)
  have hr : WellQuasiOrdered r := hr₀.onFun Subtype.val fun _ _ h ↦ h
  refine isFinitelyBasedClass_of_wqo_absorb (finite_w1Basis.insert sigmaEq)
    (by simp [varietyW1With_def]) hXvar hXW hr sigmaToEq ?_ sigmaToEq_mono
  intro eq0 heqK
  obtain ⟨i₀, _⟩ := varFinset_nonempty eq0.2.1
  let S : Finset SigmaEnc :=
    (eq0.2.1.wordSupport.biUnion fun w ↦ sigmaEncAbsorb i₀ w eq0.2.2) ∪
      (eq0.2.2.wordSupport.biUnion fun w ↦ sigmaEncAbsorb i₀ w eq0.2.1)
  refine ⟨S, ?_, ?_⟩
  · intro c hc
    simp only [S, Finset.mem_union, Finset.mem_biUnion] at hc
    rcases hc with ⟨w, hw, hcw⟩ | ⟨w, hw, hcw⟩
    · intro A hAX
      obtain ⟨inst, hstr, hw1, hsig⟩ := bundled_varietyW1With_laws A (hXW hAX)
      have hAeq := heqK A hAX
      rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAeq ⊢
      exact @sigma_encAbsorb_valid A inst hw1 hsig eq0.1 i₀ w eq0.2.2
        ((@sat_wordSupport_absorb_of A inst _ _ eq0.2.1 eq0.2.2 hAeq).1 w hw) c hcw
    · intro A hAX
      obtain ⟨inst, hstr, hw1, hsig⟩ := bundled_varietyW1With_laws A (hXW hAX)
      have hAeq := heqK A hAX
      rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAeq ⊢
      exact @sigma_encAbsorb_valid A inst hw1 hsig eq0.1 i₀ w eq0.2.1
        ((@sat_wordSupport_absorb_of A inst _ _ eq0.2.1 eq0.2.2 hAeq).2 w hw) c hcw
  · intro A hA hSA
    obtain ⟨instA, hstrA, hw1A, hsigA⟩ := bundled_varietyW1With_laws A hA
    have hSA1 : ∀ w ∈ eq0.2.1.wordSupport,
        @SatisfiesEquation _ A (@toStructure A instA) _ (addTerm w.toTerm eq0.2.2) eq0.2.2 :=
      fun w hw ↦ @sigma_encAbsorb_suff A instA hw1A hsigA eq0.1 i₀ w eq0.2.2 fun c hc ↦ by
        have hcA := hSA c (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, hw, hc⟩))
        rwa [satisfiesEquation_iff_of_toStructure_eq hstrA] at hcA
    have hSA2 : ∀ w ∈ eq0.2.2.wordSupport,
        @SatisfiesEquation _ A (@toStructure A instA) _ (addTerm w.toTerm eq0.2.1) eq0.2.1 :=
      fun w hw ↦ @sigma_encAbsorb_suff A instA hw1A hsigA eq0.1 i₀ w eq0.2.1 fun c hc ↦ by
        have hcA := hSA c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hc⟩))
        rwa [satisfiesEquation_iff_of_toStructure_eq hstrA] at hcA
    rw [satisfiesEquation_iff_of_toStructure_eq hstrA]
    exact @sat_of_wordSupport_absorb A instA _ _ eq0.2.1 eq0.2.2 hSA1 hSA2

end SigmaSlice

end Papers.arxiv_2610_23478
