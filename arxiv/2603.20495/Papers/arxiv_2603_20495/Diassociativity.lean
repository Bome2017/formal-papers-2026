module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Chapman, Ilan Levin, "Central Products
   of Cayley-Dickson Loops", arXiv:2603.20495, https://arxiv.org/abs/2603.20495v3, DOI:
   https://doi.org/10.46298/jonas.17802. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20495.CentralProduct

/-!
# Basis Anticommutativity and Di-Associativity of Cayley–Dickson Loops

This module formalizes basis anticommutativity, alternativity, and di-associativity of `n`-fold
Cayley–Dickson loops and their central products from Sections 2–3 of Adam Chapman and Ilan Levin,
*"Central Products of Cayley-Dickson Loops"*
(`arXiv:2603.20495v3`, *Journal of Non-Associative Structures* 1(1), 2026, `jonas18583.tex`):

1. **Basis anticommutativity and commutator sign (`§3, L58`)**:
   - The boolean predicate `idxAnticomm u v` testing whether distinct nonzero basis indices
     `u, v : Fin (2 ^ n)` anti-commute, together with the commutation/anticommutation relation
     `loopMulCoeff_comm_sign`.
2. **Alternativity and di-associativity (`§2, L47`)**:
   - Left and right alternativity of `loopMulCoeff` for all `n`-fold Cayley–Dickson loops over
     any field `F` and subgroup `Z ≤ Fˣ` containing `-1`, and the 2-generator associativity
     cocycle identity `loopMulCoeff_assoc_of_two_gen`.
   - Di-associativity of every `n`-fold Cayley–Dickson loop (`diassociative_cayleyDicksonLoop`,
     `isDiassociativeLoop_cayleyDicksonLoop`) and every central product
     (`diassociative_centralProduct`, `isDiassociativeLoop_centralProduct`).
-/

public section

namespace Papers.arxiv_2603_20495

open PaperLib.CayleyDickson

/-! ### 1. Basis anticommutativity and commutator sign (§3, L58) -/

/-- Boolean predicate on basis indices `u, v : Fin (2 ^ n)` testing whether the corresponding
Cayley–Dickson basis monomials anti-commute (`u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v`). -/
def idxAnticomm {n : ℕ} (u v : Fin (2 ^ n)) : Bool :=
  decide (u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v)

@[simp]
theorem idxAnticomm_eq_true_iff {n : ℕ} {u v : Fin (2 ^ n)} :
    idxAnticomm u v = true ↔ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
  simp [idxAnticomm]

@[simp]
theorem idxAnticomm_eq_false_iff {n : ℕ} {u v : Fin (2 ^ n)} :
    idxAnticomm u v = false ↔ u = 0 ∨ v = 0 ∨ u = v := by
  simp only [idxAnticomm, decide_eq_false_iff_not, not_and_or, not_ne_iff]

@[simp]
theorem idxAnticomm_zero_left {n : ℕ} (v : Fin (2 ^ n)) :
    idxAnticomm 0 v = false := by
  simp [idxAnticomm]

@[simp]
theorem idxAnticomm_zero_right {n : ℕ} (u : Fin (2 ^ n)) :
    idxAnticomm u 0 = false := by
  simp [idxAnticomm]

@[simp]
theorem idxAnticomm_self {n : ℕ} (u : Fin (2 ^ n)) :
    idxAnticomm u u = false := by
  simp [idxAnticomm]

theorem idxAnticomm_comm {n : ℕ} (u v : Fin (2 ^ n)) :
    idxAnticomm u v = idxAnticomm v u := by
  by_cases h : u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v
  · have h' : v ≠ 0 ∧ u ≠ 0 ∧ v ≠ u := ⟨h.2.1, h.1, h.2.2.symm⟩
    simp [idxAnticomm, h, h']
  · have h' : ¬ (v ≠ 0 ∧ u ≠ 0 ∧ v ≠ u) := fun ⟨hv, hu, hvu⟩ ↦ h ⟨hu, hv, hvu.symm⟩
    simp [idxAnticomm, h, h']

section SingleLoopComm

variable {F : Type*} [Field F] {n : ℕ} {Z : Subgroup Fˣ} {hneg : (-1 : Fˣ) ∈ Z}

/-- Fundamental commutation/anticommutation relation for `loopMulCoeff`:
`σ(u, v) = (-1)^{idxAnticomm u v} · σ(v, u)` (`jonas18583.tex`, §3, L58). -/
theorem loopMulCoeff_comm_sign (γ : Fin n → Z) (u v : Fin (2 ^ n)) :
    loopMulCoeff hneg γ u.val v.val =
      (if idxAnticomm u v then (⟨-1, hneg⟩ : Z) else 1) * loopMulCoeff hneg γ v.val u.val := by
  by_cases hanti : idxAnticomm u v = true
  · simp only [hanti, ↓reduceIte]
    rcases idxAnticomm_eq_true_iff.mp hanti with ⟨hu0, hv0, huv⟩
    have hu_pos : 0 < (u : ℕ) := Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h)
    have hv_pos : 0 < (v : ℕ) := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
    let eu : CayleyDicksonLoop F n Z hneg γ := ⟨1, u⟩
    let ev : CayleyDicksonLoop F n Z hneg γ := ⟨1, v⟩
    have htower : CayleyDicksonLoop.toTower (eu * ev) =
        CayleyDicksonLoop.toTower (CayleyDicksonLoop.negOne * (ev * eu)) := by
      rw [CayleyDicksonLoop.toTower_mul, CayleyDicksonLoop.toTower_mul,
        CayleyDicksonLoop.toTower_mul, CayleyDicksonLoop.toTower_negOne,
        CayleyDicksonLoop.toTower_def eu, CayleyDicksonLoop.toTower_def ev]
      dsimp [eu, ev]
      rw [one_smul, one_smul, neg_one_mul]
      exact Tower.basis_mul_anticomm (CayleyDicksonLoop.fieldParams γ) hu_pos hv_pos huv
    have heq := CayleyDicksonLoop.toTower_injective htower
    have hcoeff := congrArg CayleyDicksonLoop.coeff heq
    simp only [eu, ev, CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.negOne_coeff,
      CayleyDicksonLoop.negOne_idx, one_mul, Fin.val_zero] at hcoeff
    rw [loopMulCoeff_zero_left hneg γ ((ev * eu).idx.isLt), mul_one] at hcoeff
    exact hcoeff
  · have hfalse : idxAnticomm u v = false := Bool.eq_false_iff.mpr hanti
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rcases idxAnticomm_eq_false_iff.mp hfalse with rfl | rfl | rfl
    · simp [loopMulCoeff_zero_left hneg γ v.isLt, loopMulCoeff_zero_right hneg γ v.isLt]
    · simp [loopMulCoeff_zero_left hneg γ u.isLt, loopMulCoeff_zero_right hneg γ u.isLt]
    · rfl

end SingleLoopComm

/-! ### 2. Alternativity and di-associativity (§2, L47) -/

section Alternativity

variable {F : Type*} [Field F] {Z : Subgroup Fˣ}

private def cdSign (hneg : (-1 : Fˣ) ∈ Z) (k : ℕ) : Z :=
  if k = 0 then 1 else ⟨-1, hneg⟩

private lemma cdSign_mul_self (hneg : (-1 : Fˣ) ∈ Z) (k : ℕ) :
    cdSign hneg k * cdSign hneg k = 1 := by
  dsimp [cdSign]
  split_ifs
  · exact mul_one 1
  · apply Subtype.ext
    apply Units.ext
    simp

private lemma testBit_two_pow_add {t a k : ℕ} (ha : a < 2 ^ t) :
    (2 ^ t + a).testBit k = (decide (k = t) || a.testBit k) := by
  by_cases hkt : k < t
  · have hne : decide (k = t) = false := decide_eq_false (Nat.ne_of_lt hkt)
    rw [hne, Bool.false_or]
    have hdiv : 2 ^ k ∣ 2 ^ t := Nat.pow_dvd_pow 2 (Nat.le_of_lt hkt)
    have hquot : 2 ^ t / 2 ^ k = 2 ^ (t - k) := Nat.pow_div (Nat.le_of_lt hkt) (by decide)
    have h2dvd : 2 ∣ 2 ^ (t - k) := by
      have hpos : 1 ≤ t - k := by omega
      simpa using Nat.pow_dvd_pow 2 hpos
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.add_div_of_dvd_right hdiv, hquot, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2dvd,
      Nat.zero_add, Nat.mod_mod]
  · by_cases heq : k = t
    · subst heq
      have hdiv : (2 ^ k + a) / 2 ^ k = 1 := by
        rw [Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (Nat.two_pow_pos k),
          Nat.div_eq_of_lt ha]
      simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    · have hgt : t < k := by omega
      have hle : 2 ^ (t + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hgt
      have hlt1 : 2 ^ t + a < 2 ^ k := by
        have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
        omega
      have hlt2 : a < 2 ^ k := by omega
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2, decide_eq_false heq]
      rfl

private lemma xor_sub_two_pow_left {t i j : ℕ} (hi : i < 2 ^ t) (hj : 2 ^ t ≤ j)
    (hjlt : j < 2 ^ (t + 1)) :
    2 ^ t ≤ i ^^^ j ∧ (i ^^^ j) - 2 ^ t = i ^^^ (j - 2 ^ t) := by
  have hj' : j = 2 ^ t + (j - 2 ^ t) := by omega
  have hjlt' : j - 2 ^ t < 2 ^ t := by
    have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
    omega
  have hxor : i ^^^ j = 2 ^ t + (i ^^^ (j - 2 ^ t)) := by
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    rw [Nat.testBit_xor]
    have hlt_xor : i ^^^ (j - 2 ^ t) < 2 ^ t := Nat.xor_lt_two_pow hi hjlt'
    rw [testBit_two_pow_add hlt_xor]
    conv_lhs => rw [hj', testBit_two_pow_add hjlt']
    rw [Nat.testBit_xor]
    by_cases hkt : k = t
    · subst hkt
      simp [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hjlt']
    · simp [hkt]
  exact ⟨by omega, by omega⟩

private lemma xor_sub_two_pow_both {t i j : ℕ} (hi : 2 ^ t ≤ i) (hilt : i < 2 ^ (t + 1))
    (hj : 2 ^ t ≤ j) (hjlt : j < 2 ^ (t + 1)) :
    i ^^^ j = (i - 2 ^ t) ^^^ (j - 2 ^ t) ∧ i ^^^ j < 2 ^ t := by
  have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
  have hilt' : i - 2 ^ t < 2 ^ t := by omega
  have hjlt' : j - 2 ^ t < 2 ^ t := by omega
  have hi' : i = 2 ^ t + (i - 2 ^ t) := by omega
  have hj' : j = 2 ^ t + (j - 2 ^ t) := by omega
  have heq : i ^^^ j = (i - 2 ^ t) ^^^ (j - 2 ^ t) := by
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    rw [Nat.testBit_xor, Nat.testBit_xor]
    conv_lhs => rw [hi', hj', testBit_two_pow_add hilt', testBit_two_pow_add hjlt']
    by_cases hkt : k = t
    · subst hkt
      simp [Nat.testBit_lt_two_pow hilt', Nat.testBit_lt_two_pow hjlt']
    · simp [hkt]
  exact ⟨heq, heq ▸ Nat.xor_lt_two_pow hilt' hjlt'⟩

private lemma cdSign_mul_xor_comm_sign (hneg : (-1 : Fˣ) ∈ Z) {t : ℕ} (γ : Fin t → Z)
    {a b : ℕ} (ha : a < 2 ^ t) (hb : b < 2 ^ t) :
    cdSign hneg b * cdSign hneg (a ^^^ b) * loopMulCoeff hneg γ a b =
      cdSign hneg a * loopMulCoeff hneg γ b a := by
  have hcomm := loopMulCoeff_comm_sign (F := F) (hneg := hneg) γ ⟨a, ha⟩ ⟨b, hb⟩
  have hba_lt : a ^^^ b < 2 ^ t := Nat.xor_lt_two_pow ha hb
  by_cases hb0 : b = 0
  · subst hb0
    simp [cdSign, loopMulCoeff_zero_left hneg γ ha, loopMulCoeff_zero_right hneg γ ha]
  · by_cases ha0 : a = 0
    · subst ha0
      have hss := cdSign_mul_self hneg b
      simp only [Nat.zero_xor, cdSign, ↓reduceIte, hb0] at hss ⊢
      rw [loopMulCoeff_zero_left hneg γ hb, loopMulCoeff_zero_right hneg γ hb, mul_one, mul_one]
      exact hss
    · by_cases hab : a = b
      · subst hab
        simp [cdSign, Nat.xor_self]
      · have hxor0 : a ^^^ b ≠ 0 := fun h ↦ by
          have : a = b := by
            have := congrArg (fun x ↦ x ^^^ b) h
            simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using this
          exact hab this
        have hanti : idxAnticomm (⟨a, ha⟩ : Fin (2 ^ t)) ⟨b, hb⟩ = true := by
          rw [idxAnticomm_eq_true_iff]
          exact ⟨fun h ↦ ha0 (congrArg Fin.val h), fun h ↦ hb0 (congrArg Fin.val h),
            fun h ↦ hab (congrArg Fin.val h)⟩
        rw [hanti] at hcomm
        simp only [↓reduceIte] at hcomm
        rw [hcomm]
        simp only [cdSign, hb0, hxor0, ha0, ↓reduceIte]
        have hsq : (⟨-1, hneg⟩ : Z) * ⟨-1, hneg⟩ = 1 := by
          apply Subtype.ext; apply Units.ext; simp
        rw [hsq, one_mul]

/-- Simultaneous left and right alternativity identities for `loopMulCoeff`:
`σ(i, j) · σ(i, i ⊕ j) = σ(i, i)` and `σ(j, i) · σ(j ⊕ i, i) = σ(i, i)`. -/
private lemma loopMulCoeff_alt (hneg : (-1 : Fˣ) ∈ Z) :
    ∀ {t : ℕ} (γ : Fin t → Z) {i j : ℕ}, i < 2 ^ t → j < 2 ^ t →
      loopMulCoeff hneg γ i j * loopMulCoeff hneg γ i (i ^^^ j) = loopMulCoeff hneg γ i i ∧
      loopMulCoeff hneg γ j i * loopMulCoeff hneg γ (j ^^^ i) i = loopMulCoeff hneg γ i i
  | 0, _, _, _, _, _ => ⟨by simp, by simp⟩
  | t + 1, γ, i, j, hi, hj => by
    have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
    by_cases hit : i < 2 ^ t
    · by_cases hjt : j < 2 ^ t
      · have hij : i ^^^ j < 2 ^ t := Nat.xor_lt_two_pow hit hjt
        have hji : j ^^^ i < 2 ^ t := Nat.xor_lt_two_pow hjt hit
        have ih := loopMulCoeff_alt hneg (Fin.init γ) hit hjt
        exact ⟨by simp [loopMulCoeff_succ, hit, hjt, hij, ih.1],
          by simp [loopMulCoeff_succ, hit, hjt, hji, ih.2]⟩
      · have hjge : 2 ^ t ≤ j := Nat.le_of_not_lt hjt
        have hjl : j - 2 ^ t < 2 ^ t := by omega
        have ⟨hij_ge, hij_sub⟩ := xor_sub_two_pow_left hit hjge hj
        have hji_eq : j ^^^ i = i ^^^ j := Nat.xor_comm j i
        have hij_nlt : ¬ i ^^^ j < 2 ^ t := by omega
        have ih := loopMulCoeff_alt hneg (Fin.init γ) hit hjl
        constructor
        · simp only [loopMulCoeff_succ, hit, hjt, hij_nlt, ↓reduceIte, hij_sub]
          rw [Nat.xor_comm i (j - 2 ^ t)]
          exact ih.2
        · simp only [loopMulCoeff_succ, hit, hjt, hji_eq, hij_nlt, ↓reduceIte, hij_sub]
          change cdSign hneg i * loopMulCoeff hneg (Fin.init γ) (j - 2 ^ t) i *
              (cdSign hneg i * loopMulCoeff hneg (Fin.init γ) (i ^^^ (j - 2 ^ t)) i) =
            loopMulCoeff hneg (Fin.init γ) i i
          calc
            cdSign hneg i * loopMulCoeff hneg (Fin.init γ) (j - 2 ^ t) i *
                (cdSign hneg i * loopMulCoeff hneg (Fin.init γ) (i ^^^ (j - 2 ^ t)) i)
              = (cdSign hneg i * cdSign hneg i) *
                  (loopMulCoeff hneg (Fin.init γ) (j - 2 ^ t) i *
                    loopMulCoeff hneg (Fin.init γ) ((j - 2 ^ t) ^^^ i) i) := by
                  rw [Nat.xor_comm i (j - 2 ^ t)]; ac_rfl
            _ = loopMulCoeff hneg (Fin.init γ) i i := by
                  rw [cdSign_mul_self, one_mul, ih.2]
    · have hige : 2 ^ t ≤ i := Nat.le_of_not_lt hit
      have hil : i - 2 ^ t < 2 ^ t := by omega
      by_cases hjt : j < 2 ^ t
      · have ⟨hji_ge, hji_sub⟩ := xor_sub_two_pow_left hjt hige hi
        have hij_eq : i ^^^ j = j ^^^ i := Nat.xor_comm i j
        have hji_nlt : ¬ j ^^^ i < 2 ^ t := by omega
        have ih := loopMulCoeff_alt hneg (Fin.init γ) hil hjt
        constructor
        · simp only [loopMulCoeff_succ, hit, hjt, hij_eq, hji_nlt, ↓reduceIte, hji_sub]
          change cdSign hneg j * loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) j *
              (γ (Fin.last t) * cdSign hneg (j ^^^ (i - 2 ^ t)) *
                loopMulCoeff hneg (Fin.init γ) (j ^^^ (i - 2 ^ t)) (i - 2 ^ t)) =
            γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
              loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (i - 2 ^ t)
          have hsign := cdSign_mul_xor_comm_sign hneg (Fin.init γ) hil hjt
          calc
            cdSign hneg j * loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) j *
                (γ (Fin.last t) * cdSign hneg (j ^^^ (i - 2 ^ t)) *
                  loopMulCoeff hneg (Fin.init γ) (j ^^^ (i - 2 ^ t)) (i - 2 ^ t))
              = γ (Fin.last t) *
                  (cdSign hneg j * cdSign hneg ((i - 2 ^ t) ^^^ j) *
                    loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) j) *
                  loopMulCoeff hneg (Fin.init γ) (j ^^^ (i - 2 ^ t)) (i - 2 ^ t) := by
                  rw [Nat.xor_comm j (i - 2 ^ t)]; ac_rfl
            _ = γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
                  (loopMulCoeff hneg (Fin.init γ) j (i - 2 ^ t) *
                    loopMulCoeff hneg (Fin.init γ) (j ^^^ (i - 2 ^ t)) (i - 2 ^ t)) := by
                  rw [hsign]; ac_rfl
            _ = γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
                  loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (i - 2 ^ t) := by
                  rw [ih.2]
        · simp only [loopMulCoeff_succ, hit, hjt, hji_nlt, ↓reduceIte, hji_sub]
          change loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) j *
              (γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
                loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (j ^^^ (i - 2 ^ t))) =
            γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
              loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (i - 2 ^ t)
          calc
            loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) j *
                (γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
                  loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (j ^^^ (i - 2 ^ t)))
              = γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
                  (loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) j *
                    loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) ((i - 2 ^ t) ^^^ j)) := by
                  rw [Nat.xor_comm j (i - 2 ^ t)]; ac_rfl
            _ = γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
                  loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (i - 2 ^ t) := by
                  rw [ih.1]
      · have hjge : 2 ^ t ≤ j := Nat.le_of_not_lt hjt
        have hjl : j - 2 ^ t < 2 ^ t := by omega
        have ⟨hij_eq, _⟩ := xor_sub_two_pow_both hige hi hjge hj
        have hji_eq : j ^^^ i = (i - 2 ^ t) ^^^ (j - 2 ^ t) := by
          rw [Nat.xor_comm j i, hij_eq]
        have hlt' : (i - 2 ^ t) ^^^ (j - 2 ^ t) < 2 ^ t := Nat.xor_lt_two_pow hil hjl
        have ih := loopMulCoeff_alt hneg (Fin.init γ) hil hjl
        constructor
        · simp only [loopMulCoeff_succ, hit, hjt, hij_eq, hlt', ↓reduceIte]
          change γ (Fin.last t) * cdSign hneg (j - 2 ^ t) *
              loopMulCoeff hneg (Fin.init γ) (j - 2 ^ t) (i - 2 ^ t) *
              (cdSign hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t)) *
                loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) ((i - 2 ^ t) ^^^ (j - 2 ^ t))) =
            γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
              loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (i - 2 ^ t)
          have hsign := cdSign_mul_xor_comm_sign hneg (Fin.init γ) hil hjl
          have hsign' :
              cdSign hneg (j - 2 ^ t) * cdSign hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t)) *
                loopMulCoeff hneg (Fin.init γ) (j - 2 ^ t) (i - 2 ^ t) =
              cdSign hneg (i - 2 ^ t) *
                loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (j - 2 ^ t) := by
            have hsq1 := cdSign_mul_self hneg (j - 2 ^ t)
            have hsq2 := cdSign_mul_self hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t))
            have hsq3 := cdSign_mul_self hneg (i - 2 ^ t)
            calc
              cdSign hneg (j - 2 ^ t) * cdSign hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t)) *
                  loopMulCoeff hneg (Fin.init γ) (j - 2 ^ t) (i - 2 ^ t)
                = (cdSign hneg (i - 2 ^ t) * cdSign hneg (i - 2 ^ t)) *
                    (cdSign hneg (j - 2 ^ t) * cdSign hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t)) *
                      loopMulCoeff hneg (Fin.init γ) (j - 2 ^ t) (i - 2 ^ t)) := by
                    rw [hsq3, one_mul]
              _ = cdSign hneg (i - 2 ^ t) *
                    (cdSign hneg (j - 2 ^ t) * cdSign hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t)) *
                      (cdSign hneg (i - 2 ^ t) *
                        loopMulCoeff hneg (Fin.init γ) (j - 2 ^ t) (i - 2 ^ t))) := by ac_rfl
              _ = cdSign hneg (i - 2 ^ t) *
                    (cdSign hneg (j - 2 ^ t) * cdSign hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t)) *
                      (cdSign hneg (j - 2 ^ t) * cdSign hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t)) *
                        loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (j - 2 ^ t))) := by rw [← hsign]
              _ = cdSign hneg (i - 2 ^ t) *
                    ((cdSign hneg (j - 2 ^ t) * cdSign hneg (j - 2 ^ t)) *
                      (cdSign hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t)) *
                        cdSign hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t))) *
                      loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (j - 2 ^ t)) := by ac_rfl
              _ = cdSign hneg (i - 2 ^ t) *
                    loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (j - 2 ^ t) := by
                    rw [hsq1, hsq2, one_mul, one_mul]
          calc
            γ (Fin.last t) * cdSign hneg (j - 2 ^ t) *
                loopMulCoeff hneg (Fin.init γ) (j - 2 ^ t) (i - 2 ^ t) *
                (cdSign hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t)) *
                  loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) ((i - 2 ^ t) ^^^ (j - 2 ^ t)))
              = γ (Fin.last t) *
                  (cdSign hneg (j - 2 ^ t) * cdSign hneg ((i - 2 ^ t) ^^^ (j - 2 ^ t)) *
                    loopMulCoeff hneg (Fin.init γ) (j - 2 ^ t) (i - 2 ^ t)) *
                  loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) ((i - 2 ^ t) ^^^ (j - 2 ^ t)) := by
                  ac_rfl
            _ = γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
                  (loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (j - 2 ^ t) *
                    loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) ((i - 2 ^ t) ^^^ (j - 2 ^ t))) := by
                  rw [hsign']; ac_rfl
            _ = γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
                  loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (i - 2 ^ t) := by
                  rw [ih.1]
        · simp only [loopMulCoeff_succ, hit, hjt, hji_eq, hlt', ↓reduceIte]
          change γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
              loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (j - 2 ^ t) *
              loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) ((i - 2 ^ t) ^^^ (j - 2 ^ t)) =
            γ (Fin.last t) * cdSign hneg (i - 2 ^ t) *
              loopMulCoeff hneg (Fin.init γ) (i - 2 ^ t) (i - 2 ^ t)
          rw [mul_assoc, ih.1]

/-- Any three indices `a, b, c` lying in the 2-generator subspace `{0, x, y, x ⊕ y}` satisfy the
associativity cocycle identity for `loopMulCoeff` (`jonas18583.tex`, §2, L47). -/
theorem loopMulCoeff_assoc_of_two_gen (hneg : (-1 : Fˣ) ∈ Z) {n : ℕ} (γ : Fin n → Z)
    (x y a b c : Fin (2 ^ n))
    (ha : a.val = 0 ∨ a.val = x.val ∨ a.val = y.val ∨ a.val = x.val ^^^ y.val)
    (hb : b.val = 0 ∨ b.val = x.val ∨ b.val = y.val ∨ b.val = x.val ^^^ y.val)
    (hc : c.val = 0 ∨ c.val = x.val ∨ c.val = y.val ∨ c.val = x.val ^^^ y.val) :
    loopMulCoeff hneg γ a.val b.val * loopMulCoeff hneg γ (a.val ^^^ b.val) c.val =
      loopMulCoeff hneg γ b.val c.val * loopMulCoeff hneg γ a.val (b.val ^^^ c.val) := by
  by_cases ha0 : a.val = 0
  · rw [ha0, Nat.zero_xor, loopMulCoeff_zero_left hneg γ b.isLt,
      loopMulCoeff_zero_left hneg γ (Nat.xor_lt_two_pow b.isLt c.isLt), one_mul, mul_one]
  · by_cases hb0 : b.val = 0
    · rw [hb0, Nat.xor_zero, Nat.zero_xor, loopMulCoeff_zero_right hneg γ a.isLt,
        loopMulCoeff_zero_left hneg γ c.isLt, one_mul]
    · by_cases hc0 : c.val = 0
      · rw [hc0, Nat.xor_zero, loopMulCoeff_zero_right hneg γ b.isLt,
          loopMulCoeff_zero_right hneg γ (Nat.xor_lt_two_pow a.isLt b.isLt), mul_one, one_mul]
      · by_cases hab : a.val = b.val
        · rw [hab, Nat.xor_self, loopMulCoeff_zero_left hneg γ c.isLt, mul_one]
          exact (loopMulCoeff_alt hneg γ b.isLt c.isLt).1.symm
        · by_cases hbc : b.val = c.val
          · rw [← hbc, Nat.xor_self, loopMulCoeff_zero_right hneg γ a.isLt, mul_one]
            exact (loopMulCoeff_alt hneg γ b.isLt a.isLt).2
          · by_cases hac : a.val = c.val
            · rw [← hac, Nat.xor_comm b.val a.val]
              have hanti1 : idxAnticomm a b = true := by
                rw [idxAnticomm_eq_true_iff]
                exact ⟨fun h ↦ ha0 (congrArg Fin.val h), fun h ↦ hb0 (congrArg Fin.val h),
                  fun h ↦ hab (congrArg Fin.val h)⟩
              let ab : Fin (2 ^ n) := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩
              have hab0 : ab.val ≠ 0 := fun h ↦ hab (by
                have := congrArg (fun k ↦ k ^^^ b.val) h
                simpa [ab, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using this)
              have haba : ab.val ≠ a.val := fun h ↦ hb0 (by
                have := congrArg (fun k ↦ a.val ^^^ k) h
                simpa [ab, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this)
              have hanti2 : idxAnticomm ab a = true := by
                rw [idxAnticomm_eq_true_iff]
                exact ⟨fun h ↦ hab0 (congrArg Fin.val h), fun h ↦ ha0 (congrArg Fin.val h),
                  fun h ↦ haba (congrArg Fin.val h)⟩
              have hc1 := loopMulCoeff_comm_sign (F := F) (hneg := hneg) γ a b
              have hc2 := loopMulCoeff_comm_sign (F := F) (hneg := hneg) γ ab a
              rw [hanti1] at hc1
              rw [hanti2] at hc2
              simp only [↓reduceIte, ab] at hc1 hc2
              rw [hc1, hc2]
              have hsq : (⟨-1, hneg⟩ : Z) * ⟨-1, hneg⟩ = 1 := by
                apply Subtype.ext; apply Units.ext; simp
              calc
                (⟨-1, hneg⟩ : Z) * loopMulCoeff hneg γ b.val a.val *
                    (⟨-1, hneg⟩ * loopMulCoeff hneg γ a.val (a.val ^^^ b.val))
                  = ((⟨-1, hneg⟩ : Z) * ⟨-1, hneg⟩) *
                      (loopMulCoeff hneg γ b.val a.val *
                        loopMulCoeff hneg γ a.val (a.val ^^^ b.val)) := by ac_rfl
                _ = loopMulCoeff hneg γ b.val a.val *
                      loopMulCoeff hneg γ a.val (a.val ^^^ b.val) := by rw [hsq, one_mul]
            · have habc : a.val ^^^ b.val = c.val := by
                rcases ha with ha | ha | ha | ha <;> try exact absurd ha ha0
                · rcases hb with hb | hb | hb | hb <;> try exact absurd hb hb0
                  · exact absurd (ha.trans hb.symm) hab
                  · rcases hc with hc | hc | hc | hc <;> try exact absurd hc hc0
                    · exact absurd (ha.trans hc.symm) hac
                    · exact absurd (hb.trans hc.symm) hbc
                    · rw [ha, hb, hc]
                  · rcases hc with hc | hc | hc | hc <;> try exact absurd hc hc0
                    · exact absurd (ha.trans hc.symm) hac
                    · rw [ha, hb, hc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
                    · exact absurd (hb.trans hc.symm) hbc
                · rcases hb with hb | hb | hb | hb <;> try exact absurd hb hb0
                  · rcases hc with hc | hc | hc | hc <;> try exact absurd hc hc0
                    · exact absurd (hb.trans hc.symm) hbc
                    · exact absurd (ha.trans hc.symm) hac
                    · rw [ha, hb, hc, Nat.xor_comm]
                  · exact absurd (ha.trans hb.symm) hab
                  · rcases hc with hc | hc | hc | hc <;> try exact absurd hc hc0
                    · rw [ha, hb, hc, Nat.xor_comm x.val y.val, ← Nat.xor_assoc, Nat.xor_self,
                        Nat.zero_xor]
                    · exact absurd (ha.trans hc.symm) hac
                    · exact absurd (hb.trans hc.symm) hbc
                · rcases hb with hb | hb | hb | hb <;> try exact absurd hb hb0
                  · rcases hc with hc | hc | hc | hc <;> try exact absurd hc hc0
                    · exact absurd (hb.trans hc.symm) hbc
                    · rw [ha, hb, hc, Nat.xor_comm x.val y.val, Nat.xor_assoc, Nat.xor_self,
                        Nat.xor_zero]
                    · exact absurd (ha.trans hc.symm) hac
                  · rcases hc with hc | hc | hc | hc <;> try exact absurd hc hc0
                    · rw [ha, hb, hc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                    · exact absurd (hb.trans hc.symm) hbc
                    · exact absurd (ha.trans hc.symm) hac
                  · exact absurd (ha.trans hb.symm) hab
              have hbc_eq : b.val ^^^ c.val = a.val := by
                rw [← habc, Nat.xor_comm a.val b.val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
              have hleft := (loopMulCoeff_alt hneg γ a.isLt b.isLt).1
              have hright := (loopMulCoeff_alt hneg γ c.isLt b.isLt).2
              rw [habc] at hleft ⊢
              rw [hbc_eq] at hright ⊢
              rw [← hright, ← hleft]
              ac_rfl

/-- Every `n`-fold Cayley–Dickson loop is di-associative: the subloop generated by any two
elements `x, y` is associative, and hence forms a group via `Loop.groupOfMulAssoc`
(`jonas18583.tex`, §2, L47). -/
theorem diassociative_cayleyDicksonLoop {n : ℕ} {hneg : (-1 : Fˣ) ∈ Z} {γ : Fin n → Z}
    (x y : CayleyDicksonLoop F n Z hneg γ) :
    ∀ a ∈ Loop.subloopClosure ({x, y} : Set (CayleyDicksonLoop F n Z hneg γ)),
      ∀ b ∈ Loop.subloopClosure ({x, y} : Set (CayleyDicksonLoop F n Z hneg γ)),
        ∀ c ∈ Loop.subloopClosure ({x, y} : Set (CayleyDicksonLoop F n Z hneg γ)),
          (a * b) * c = a * (b * c) := by
  let S : Set (CayleyDicksonLoop F n Z hneg γ) :=
    {w | w.idx.val = 0 ∨ w.idx.val = x.idx.val ∨ w.idx.val = y.idx.val ∨
      w.idx.val = x.idx.val ^^^ y.idx.val}
  have hxor_closed : ∀ {u v : ℕ},
      (u = 0 ∨ u = x.idx.val ∨ u = y.idx.val ∨ u = x.idx.val ^^^ y.idx.val) →
      (v = 0 ∨ v = x.idx.val ∨ v = y.idx.val ∨ v = x.idx.val ^^^ y.idx.val) →
      (u ^^^ v = 0 ∨ u ^^^ v = x.idx.val ∨ u ^^^ v = y.idx.val ∨
        u ^^^ v = x.idx.val ^^^ y.idx.val) := by
    intro u v hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · left; exact Nat.xor_self 0
    · right; left; exact Nat.zero_xor _
    · right; right; left; exact Nat.zero_xor _
    · right; right; right; exact Nat.zero_xor _
    · right; left; exact Nat.xor_zero _
    · left; exact Nat.xor_self _
    · right; right; right; rfl
    · right; right; left; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · right; right; left; exact Nat.xor_zero _
    · right; right; right; exact Nat.xor_comm _ _
    · left; exact Nat.xor_self _
    · right; left; rw [Nat.xor_comm x.idx.val y.idx.val, ← Nat.xor_assoc, Nat.xor_self,
        Nat.zero_xor]
    · right; right; right; exact Nat.xor_zero _
    · right; right; left; rw [Nat.xor_comm x.idx.val y.idx.val, Nat.xor_assoc, Nat.xor_self,
        Nat.xor_zero]
    · right; left; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · left; exact Nat.xor_self _
  have hS : Loop.IsSubloop S := by
    refine ⟨Or.inl rfl,
      fun a b ha hb ↦ by
        change (a * b).idx.val = 0 ∨ _
        rw [CayleyDicksonLoop.mul_idx_val]
        exact hxor_closed ha hb,
      fun a b ha hb ↦ by
        change (Quasigroup.ldiv a b).idx.val = 0 ∨ _
        rw [CayleyDicksonLoop.ldiv_idx_val]
        exact hxor_closed ha hb,
      fun a b ha hb ↦ by
        change (Quasigroup.rdiv a b).idx.val = 0 ∨ _
        rw [CayleyDicksonLoop.rdiv_idx_val]
        exact hxor_closed ha hb⟩
  have hsub : Loop.subloopClosure ({x, y} : Set (CayleyDicksonLoop F n Z hneg γ)) ⊆ S :=
    Loop.subloopClosure_minimal hS fun w hw ↦ by
      rcases hw with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  intro a ha b hb c hc
  apply CayleyDicksonLoop.ext
  · simp only [CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.mul_idx_val]
    have hassoc := loopMulCoeff_assoc_of_two_gen hneg γ x.idx y.idx a.idx b.idx c.idx
      (hsub ha) (hsub hb) (hsub hc)
    calc
      a.coeff * b.coeff * loopMulCoeff hneg γ a.idx.val b.idx.val * c.coeff *
          loopMulCoeff hneg γ (a.idx.val ^^^ b.idx.val) c.idx.val
        = a.coeff * b.coeff * c.coeff *
            (loopMulCoeff hneg γ a.idx.val b.idx.val *
              loopMulCoeff hneg γ (a.idx.val ^^^ b.idx.val) c.idx.val) := by ac_rfl
      _ = a.coeff * b.coeff * c.coeff *
            (loopMulCoeff hneg γ b.idx.val c.idx.val *
              loopMulCoeff hneg γ a.idx.val (b.idx.val ^^^ c.idx.val)) := by rw [hassoc]
      _ = a.coeff * (b.coeff * c.coeff * loopMulCoeff hneg γ b.idx.val c.idx.val) *
            loopMulCoeff hneg γ a.idx.val (b.idx.val ^^^ c.idx.val) := by ac_rfl
  · exact Fin.ext (Nat.xor_assoc a.idx.val b.idx.val c.idx.val)

/-- Every central product `D_1 ∗ ⋯ ∗ D_m` of `n`-fold Cayley–Dickson loops is di-associative:
any two elements generate an associative subloop (`jonas18583.tex`, §2, L47). -/
theorem diassociative_centralProduct {m n : ℕ} {hneg : (-1 : Fˣ) ∈ Z} {γ : Fin m → Fin n → Z}
    (x y : CentralProduct F m n Z hneg γ) :
    ∀ a ∈ Loop.subloopClosure ({x, y} : Set (CentralProduct F m n Z hneg γ)),
      ∀ b ∈ Loop.subloopClosure ({x, y} : Set (CentralProduct F m n Z hneg γ)),
        ∀ c ∈ Loop.subloopClosure ({x, y} : Set (CentralProduct F m n Z hneg γ)),
          (a * b) * c = a * (b * c) := by
  let S : Set (CentralProduct F m n Z hneg γ) :=
    {w | ∀ r : Fin m, (w.idx r).val = 0 ∨ (w.idx r).val = (x.idx r).val ∨
      (w.idx r).val = (y.idx r).val ∨ (w.idx r).val = (x.idx r).val ^^^ (y.idx r).val}
  have hxor_closed : ∀ (r : Fin m) {u v : ℕ},
      (u = 0 ∨ u = (x.idx r).val ∨ u = (y.idx r).val ∨ u = (x.idx r).val ^^^ (y.idx r).val) →
      (v = 0 ∨ v = (x.idx r).val ∨ v = (y.idx r).val ∨ v = (x.idx r).val ^^^ (y.idx r).val) →
      (u ^^^ v = 0 ∨ u ^^^ v = (x.idx r).val ∨ u ^^^ v = (y.idx r).val ∨
        u ^^^ v = (x.idx r).val ^^^ (y.idx r).val) := by
    intro r u v hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · left; exact Nat.xor_self 0
    · right; left; exact Nat.zero_xor _
    · right; right; left; exact Nat.zero_xor _
    · right; right; right; exact Nat.zero_xor _
    · right; left; exact Nat.xor_zero _
    · left; exact Nat.xor_self _
    · right; right; right; rfl
    · right; right; left; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · right; right; left; exact Nat.xor_zero _
    · right; right; right; exact Nat.xor_comm _ _
    · left; exact Nat.xor_self _
    · right; left; rw [Nat.xor_comm (x.idx r).val (y.idx r).val, ← Nat.xor_assoc, Nat.xor_self,
        Nat.zero_xor]
    · right; right; right; exact Nat.xor_zero _
    · right; right; left; rw [Nat.xor_comm (x.idx r).val (y.idx r).val, Nat.xor_assoc,
        Nat.xor_self, Nat.xor_zero]
    · right; left; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · left; exact Nat.xor_self _
  have hS : Loop.IsSubloop S := by
    refine ⟨fun _ ↦ Or.inl rfl,
      fun a b ha hb r ↦ by
        rw [CentralProduct.mul_idx, CentralProduct.xorIdx_apply_val]
        exact hxor_closed r (ha r) (hb r),
      fun a b ha hb r ↦ by
        rw [CentralProduct.ldiv_idx, CentralProduct.xorIdx_apply_val]
        exact hxor_closed r (ha r) (hb r),
      fun a b ha hb r ↦ by
        rw [CentralProduct.rdiv_idx, CentralProduct.xorIdx_apply_val]
        exact hxor_closed r (ha r) (hb r)⟩
  have hsub : Loop.subloopClosure ({x, y} : Set (CentralProduct F m n Z hneg γ)) ⊆ S :=
    Loop.subloopClosure_minimal hS fun w hw r ↦ by
      rcases hw with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  intro a ha b hb c hc
  apply CentralProduct.ext
  · simp only [CentralProduct.mul_coeff, CentralProduct.mul_idx]
    have hprod :
        CentralProduct.prodMulCoeff hneg γ a.idx b.idx *
          CentralProduct.prodMulCoeff hneg γ (CentralProduct.xorIdx a.idx b.idx) c.idx =
        CentralProduct.prodMulCoeff hneg γ b.idx c.idx *
          CentralProduct.prodMulCoeff hneg γ a.idx (CentralProduct.xorIdx b.idx c.idx) := by
      rw [CentralProduct.prodMulCoeff_def, CentralProduct.prodMulCoeff_def,
        CentralProduct.prodMulCoeff_def, CentralProduct.prodMulCoeff_def,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [CentralProduct.xorIdx_apply_val, CentralProduct.xorIdx_apply_val]
      exact loopMulCoeff_assoc_of_two_gen hneg (γ r) (x.idx r) (y.idx r) (a.idx r) (b.idx r)
        (c.idx r) (hsub ha r) (hsub hb r) (hsub hc r)
    calc
      a.coeff * b.coeff * CentralProduct.prodMulCoeff hneg γ a.idx b.idx * c.coeff *
          CentralProduct.prodMulCoeff hneg γ (CentralProduct.xorIdx a.idx b.idx) c.idx
        = a.coeff * b.coeff * c.coeff *
            (CentralProduct.prodMulCoeff hneg γ a.idx b.idx *
              CentralProduct.prodMulCoeff hneg γ (CentralProduct.xorIdx a.idx b.idx) c.idx) := by
          ac_rfl
      _ = a.coeff * b.coeff * c.coeff *
            (CentralProduct.prodMulCoeff hneg γ b.idx c.idx *
              CentralProduct.prodMulCoeff hneg γ a.idx (CentralProduct.xorIdx b.idx c.idx)) := by
          rw [hprod]
      _ = a.coeff *
            (b.coeff * c.coeff * CentralProduct.prodMulCoeff hneg γ b.idx c.idx) *
            CentralProduct.prodMulCoeff hneg γ a.idx (CentralProduct.xorIdx b.idx c.idx) := by
          ac_rfl
  · funext r
    apply Fin.ext
    simp only [CentralProduct.mul_idx, CentralProduct.xorIdx_apply_val]
    exact Nat.xor_assoc (a.idx r).val (b.idx r).val (c.idx r).val

end Alternativity

/-- Canonical `Loop.IsDiassociativeLoop` theorem for any `n`-fold Cayley–Dickson loop
(`jonas18583.tex`, §2, L47). -/
theorem isDiassociativeLoop_cayleyDicksonLoop {F : Type*} [Field F] {n : ℕ}
    {Z : Subgroup Fˣ} {hneg : (-1 : Fˣ) ∈ Z} {γ : Fin n → Z} :
    Loop.IsDiassociativeLoop (CayleyDicksonLoop F n Z hneg γ) :=
  Loop.isDiassociativeLoop_iff.mpr fun x y a b c ha hb hc ↦
    diassociative_cayleyDicksonLoop x y a ha b hb c hc

/-- Canonical `Loop.IsDiassociativeLoop` theorem for any central product
`D_1 ∗ ⋯ ∗ D_m` of `n`-fold Cayley–Dickson loops (`jonas18583.tex`, §2, L47). -/
theorem isDiassociativeLoop_centralProduct {F : Type*} [Field F] {m n : ℕ}
    {Z : Subgroup Fˣ} {hneg : (-1 : Fˣ) ∈ Z} {γ : Fin m → Fin n → Z} :
    Loop.IsDiassociativeLoop (CentralProduct F m n Z hneg γ) :=
  Loop.isDiassociativeLoop_iff.mpr fun x y a b c ha hb hc ↦
    diassociative_centralProduct x y a ha b hb c hc

end Papers.arxiv_2603_20495
