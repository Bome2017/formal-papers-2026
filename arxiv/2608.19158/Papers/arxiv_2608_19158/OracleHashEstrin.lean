module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.OracleHashCore
public import Papers.arxiv_2608_19158.OracleRestrictEval

import Mathlib.Data.List.GetD

/-!
# Estrin Level Invariant for Trinomial-Hash Oracle Substitution

This module defines `trinomialHashOracle` and proves the main divide-and-conquer level invariant
`estrin_level_eval` for the polylogarithmic-depth Estrin polynomial-evaluation circuit over
`TrinomialField s` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.trinomialHashOracle`: oracle evaluating the trinomial polynomial
  hash specified by `coeffs : List (List Bool)` on `encodeQueryNat w`.

## Main results

* `Papers.arxiv_2608_19158.estrin_level_eval`
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Probability

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Trinomial Hash Oracle and Classical Helpers -/

/-- Oracle induced by a list of bit-string coefficients over `TrinomialField s`: evaluates the
degree-`< coeffs.length` polynomial at `encodeQueryNat w` and returns the least significant bit. -/
def trinomialHashOracle (s : ℕ) (coeffs : List (List Bool)) : Oracle :=
  fun w ↦ decide (trinomialHornerEval s (coeffs.map lsbValue) (encodeQueryNat w) % 2 = 1)

lemma trinomialHashOracle_eq (s : ℕ) (coeffs : List (List Bool)) (w : List Bool) :
    trinomialHashOracle s coeffs w =
      decide (trinomialHornerEval s (coeffs.map lsbValue) (encodeQueryNat w) % 2 = 1) := by
  unfold trinomialHashOracle; rfl

/-- Classical execution preserves every wire never targeted by any gate in `gs`. -/
lemma readBit_classicalRun_eq_of_target_ne' {m : ℕ} {gs : List GateCode} {q : ℕ}
    (hne : ∀ g ∈ gs, g.2.1 ≠ q) (x : Fin m → Bool) :
    readBit (GateCode.classicalRun gs x) q = readBit x q := by
  induction gs generalizing x with
  | nil => rfl
  | cons g rest ih =>
    rw [GateCode.classicalRun_cons, ih fun g' hg' ↦ hne g' (List.mem_cons_of_mem _ hg')]
    rw [GateCode.readBit_classicalStep]
    have hg : g.2.1 ≠ q := hne g (List.mem_cons_self ..)
    have hq : ¬(q = g.target ∧ g.target < m) := fun h ↦ hg h.1.symm
    rw [decide_eq_false hq, Bool.false_and, Bool.xor_false]

/-- Classical execution of filtered `X` gates flips precisely the selected wires
in `[base, base + n)`. -/
lemma readBit_classicalRun_not_filter_range {m n base : ℕ} (f : ℕ → Bool)
    (hlt : base + n ≤ m) (x : Fin m → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun (((List.range n).filter f).map fun i ↦
      ((false, base + i, []) : GateCode)) x) q =
      if base ≤ q ∧ q < base + n ∧ f (q - base) = true then !readBit x q else readBit x q := by
  have hgen : ∀ (l : List ℕ) (y : Fin m → Bool), l.Nodup → (∀ i ∈ l, i < n) →
      readBit (GateCode.classicalRun (l.map fun i ↦ ((false, base + i, []) : GateCode)) y) q =
        if base ≤ q ∧ q - base ∈ l then !readBit y q else readBit y q := by
    intro l
    induction l with
    | nil => intro y _ _; simp
    | cons a rest ih =>
      intro y hnd hlt'
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hrest_nd⟩
      have ha_lt : a < n := hlt' a (List.mem_cons_self ..)
      rw [List.map_cons, GateCode.classicalRun_cons,
        ih _ hrest_nd (fun i hi ↦ hlt' i (List.mem_cons_of_mem _ hi))]
      rw [GateCode.readBit_classicalStep]
      change (if base ≤ q ∧ q - base ∈ rest then
          !(readBit y q ^^ (decide (q = base + a ∧ base + a < m) && true))
        else readBit y q ^^ (decide (q = base + a ∧ base + a < m) && true)) = _
      by_cases hqa : q = base + a
      · subst hqa
        have hnot_rest : ¬(base ≤ base + a ∧ base + a - base ∈ rest) := by
          intro ⟨_, hm⟩; rw [Nat.add_sub_cancel_left] at hm; exact ha_not hm
        have hmem : base ≤ base + a ∧ base + a - base ∈ a :: rest := by
          rw [Nat.add_sub_cancel_left]; exact ⟨Nat.le_add_right _ _, List.mem_cons_self ..⟩
        rw [ite_eq_right hnot_rest, ite_eq_left hmem, decide_eq_true ⟨rfl, by omega⟩,
          Bool.true_and, Bool.xor_true]
      · have hdec : decide (q = base + a ∧ base + a < m) = false :=
          decide_eq_false fun h ↦ hqa h.1
        rw [hdec, Bool.false_and, Bool.xor_false]
        have hiff : (base ≤ q ∧ q - base ∈ rest) ↔ (base ≤ q ∧ q - base ∈ a :: rest) := by
          simp only [List.mem_cons]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
          · rintro ⟨h1, rfl | h2⟩
            · exact absurd (by omega) hqa
            · exact ⟨h1, h2⟩
        by_cases h : base ≤ q ∧ q - base ∈ rest
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hiff.mpr h'))]
  rw [hgen _ x (List.nodup_range.filter _) (fun i hi ↦ List.mem_range.mp (List.mem_filter.mp hi).1)]
  simp only [List.mem_filter, List.mem_range]
  have hiff : (base ≤ q ∧ q - base < n ∧ f (q - base) = true) ↔
      (base ≤ q ∧ q < base + n ∧ f (q - base) = true) :=
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩⟩
  by_cases h : base ≤ q ∧ q < base + n ∧ f (q - base) = true
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

/-- A bit list has LSB value zero iff every bit is `false`. -/
lemma lsbValue_eq_zero_iff (l : List Bool) :
    lsbValue l = 0 ↔ ∀ b ∈ l, b = false := by
  induction l with
  | nil => simp [lsbValue]
  | cons a rest ih =>
    simp only [lsbValue, List.mem_cons, forall_eq_or_imp]
    cases a <;> simp [Bool.toNat, ih]

/-- Unfolded recurrence chain for the Estrin hash-slot ancilla offsets. -/
lemma hOff_chain' (m r k : ℕ) :
    hOffSqAnc r k = (hLk k + 1) * (2 * r) ∧
    hOffVal r k = hOffSqAnc r k + hLk k * gfMulAncSize r ∧
    hOffUFan r k = hOffVal r k + (hLk k + 1) * hPk k * (2 * r) ∧
    hOffUCopy r k = hOffUFan r k + hLk k * (2 * r) * hPk k ∧
    hOffEstAnc r k = hOffUCopy r k + hLk k * hPk k * (2 * r) ∧
    hOffNzIn r k = hOffEstAnc r k + hLk k * hPk k * gfMulAncSize r ∧
    hOffNzAnd m r k = hOffNzIn r k + hPm m ∧
    hAndSz m = max (hLm m) 1 * hPm m ∧
    hashSlotStride m r k = hOffNzAnd m r k + hAndSz m + 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Part 2: Exact Classical Evaluation of `slotHashPreLayers` -/

/-- **Estrin divide-and-conquer level invariant**: one level `e < hLk k` combines pairs of
partial evaluations `val[e, 2*j]` and `val[e, 2*j + 1]` using `uF ^ (2 ^ e)` into
`val[e + 1, j]`. -/
theorem estrin_level_eval {W m s k base e : ℕ}
    (he : e < hLk k) (hbase_lt : base + hashSlotStride m (3 ^ s) k ≤ W)
    (uF : TrinomialField s) (cF : ℕ → TrinomialField s)
    (y : Fin W → Bool)
    (huPow : readNat y (base + e * (2 * 3 ^ s)) (2 * 3 ^ s) =
      (TrinomialField.equivFin s (uF ^ 2 ^ e)).val)
    (hval_e : ∀ j < 2 ^ (hLk k - e),
      readNat y (base + hOffVal (3 ^ s) k + (e * hPk k + j) * (2 * 3 ^ s)) (2 * 3 ^ s) =
        (TrinomialField.equivFin s
          (∑ i ∈ Finset.range (2 ^ e), cF (j * 2 ^ e + i) * uF ^ i)).val)
    (hclean_val : ∀ q,
      base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) ≤ q →
      q < base + hOffUFan (3 ^ s) k → readBit y q = false)
    (hclean_fan : ∀ q,
      base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k ≤ q →
      q < base + hOffUCopy (3 ^ s) k → readBit y q = false)
    (hclean_cp : ∀ q,
      base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s) ≤ q →
      q < base + hOffEstAnc (3 ^ s) k → readBit y q = false)
    (hclean_anc : ∀ q,
      base + hOffEstAnc (3 ^ s) k + e * hPk k * gfMulAncSize (3 ^ s) ≤ q →
      q < base + hOffNzIn (3 ^ s) k → readBit y q = false) :
    let yF := GateCode.classicalRun (hStageEstrinLevel (3 ^ s) k base e).flatten y
    (∀ j < 2 ^ (hLk k - (e + 1)),
      readNat yF (base + hOffVal (3 ^ s) k + ((e + 1) * hPk k + j) * (2 * 3 ^ s)) (2 * 3 ^ s) =
        (TrinomialField.equivFin s
          (∑ i ∈ Finset.range (2 ^ (e + 1)), cF (j * 2 ^ (e + 1) + i) * uF ^ i)).val) ∧
    (∀ q, q < base + hOffVal (3 ^ s) k → readBit yF q = readBit y q) ∧
    (∀ q, base + hOffVal (3 ^ s) k + (e + 2) * hPk k * (2 * 3 ^ s) ≤ q →
      q < base + hOffUFan (3 ^ s) k → readBit yF q = false) ∧
    (∀ q, base + hOffUFan (3 ^ s) k + (e + 1) * (2 * 3 ^ s) * hPk k ≤ q →
      q < base + hOffUCopy (3 ^ s) k → readBit yF q = false) ∧
    (∀ q, base + hOffUCopy (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) ≤ q →
      q < base + hOffEstAnc (3 ^ s) k → readBit yF q = false) ∧
    (∀ q, base + hOffEstAnc (3 ^ s) k + (e + 1) * hPk k * gfMulAncSize (3 ^ s) ≤ q →
      q < base + hOffNzIn (3 ^ s) k → readBit yF q = false) ∧
    (∀ q, base + hOffNzIn (3 ^ s) k ≤ q → readBit yF q = readBit y q) := by
  intro yF
  have hr : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by norm_num)
  have hDpos : 0 < 2 * 3 ^ s := by omega
  obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ := hOff_chain' m (3 ^ s) k
  have hPk_eq' : hPk k = 2 ^ hLk k := hPk_eq k
  have hPk1 : 1 ≤ hPk k := one_le_hPk k
  have hcapK : 2 ^ hLk k ≤ 2 * max k 1 + 2 := two_pow_clog_le_two_mul_add_two (max k 1)
  have hhalf_eq : cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) = 2 ^ (hLk k - 1 - e) :=
    hHalf_eq he
  have h2half : 2 * cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) ≤ hPk k :=
    two_mul_hHalf_le_hPk he
  have hfan_e_le : (e + 1) * (2 * 3 ^ s) * hPk k ≤ hLk k * (2 * 3 ^ s) * hPk k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
  have hfan_e_split : (e + 1) * (2 * 3 ^ s) * hPk k =
      e * (2 * 3 ^ s) * hPk k + (2 * 3 ^ s) * hPk k := by ring
  have hcp_e_le : (e + 1) * hPk k * (2 * 3 ^ s) ≤ hLk k * hPk k * (2 * 3 ^ s) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
  have hcp_e_split : (e + 1) * hPk k * (2 * 3 ^ s) =
      e * hPk k * (2 * 3 ^ s) + hPk k * (2 * 3 ^ s) := by ring
  have hhalf_D_le : cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s) ≤
      hPk k * (2 * 3 ^ s) := Nat.mul_le_mul_right _ (by omega)
  have hdiv_mod_D : ∀ {q₁ r₁ q₂ r₂ : ℕ}, r₁ < 2 * 3 ^ s → r₂ < 2 * 3 ^ s →
      q₁ * (2 * 3 ^ s) + r₁ = q₂ * (2 * 3 ^ s) + r₂ → q₁ = q₂ ∧ r₁ = r₂ :=
    fun {q₁ r₁ q₂ r₂} hr₁ hr₂ heq ↦ by
      have heq' : r₁ + q₁ * (2 * 3 ^ s) = r₂ + q₂ * (2 * 3 ^ s) := by omega
      have hrem : r₁ = r₂ := by
        have := congrArg (· % (2 * 3 ^ s)) heq'
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at this
      have hquo : q₁ = q₂ := by
        have := congrArg (· / (2 * 3 ^ s)) heq'
        rwa [Nat.add_mul_div_right _ _ hDpos, Nat.add_mul_div_right _ _ hDpos,
          Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, zero_add, zero_add] at this
      exact ⟨hquo, hrem⟩
  set y1 := GateCode.classicalRun (hStageEstrinFanU (3 ^ s) k base e).flatten y
  set y2 := GateCode.classicalRun (hStageEstrinCopyU (3 ^ s) k base e) y1
  set y3 := GateCode.classicalRun (hStageEstrinMul (3 ^ s) k base e).flatten y2
  have hyF_eq : yF = GateCode.classicalRun (hStageEstrinAdd (3 ^ s) k base e) y3 := by
    simp only [yF, y3, y2, y1, hStageEstrinLevel_eq]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      GateCode.classicalRun_append]
  -- 4a: `y1` fans out `uPow[e]` into `uFan[e, b][j]`
  have hy1_eq : ∀ q, readBit y1 q =
      if base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k ≤ q ∧
         q < base + hOffUFan (3 ^ s) k + (e + 1) * (2 * 3 ^ s) * hPk k then
        readBit y (base + e * (2 * 3 ^ s) +
          (q - (base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k)) / hPk k)
      else readBit y q := by
    have htr1 : y1 = GateCode.classicalRun
        (((List.range (2 * 3 ^ s)).map fun b ↦
          fanOutTreeLayers (2 * max k 1 + 2) (base + e * (2 * 3 ^ s) + b)
            (base + hOffUFan (3 ^ s) k + (e * (2 * 3 ^ s) + b) * hPk k)
            (hLk k)).flatMap List.flatten) y := by
      refine classicalRun_transposeBlocks ?_ ?_ ?_ ?_ y
      · intro B hB; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hB
        simp [fanOutTreeLayers_eq]
      · intro B hB l hl; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
        have hb' := List.mem_range.mp hb
        have hm1 : (e + 1) * (2 * 3 ^ s) ≤ (hLk k + 1) * (2 * 3 ^ s) :=
          Nat.mul_le_mul_right _ (by omega)
        have hm2 : (e * (2 * 3 ^ s) + b + 1) * hPk k ≤ (hLk k * (2 * 3 ^ s)) * hPk k := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * (2 * 3 ^ s) ≤ hLk k * (2 * 3 ^ s) := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm1 hm2
        exact (isClassical_fanOutTreeLayers hcapK (by omega) (by rw [← hPk_eq']; omega)
          (Or.inl (by omega))).1 l hl
      · intro B hB l hl g hg; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
        have hb' := List.mem_range.mp hb
        have hm1 : (e + 1) * (2 * 3 ^ s) ≤ (hLk k + 1) * (2 * 3 ^ s) :=
          Nat.mul_le_mul_right _ (by omega)
        have hm2 : (e * (2 * 3 ^ s) + b + 1) * hPk k ≤ (hLk k * (2 * 3 ^ s)) * hPk k := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * (2 * 3 ^ s) ≤ hLk k * (2 * 3 ^ s) := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm1 hm2
        exact (isClassical_fanOutTreeLayers (m := W) hcapK (by omega) (by rw [← hPk_eq']; omega)
          (Or.inl (by omega))).2 l hl g hg
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {b₁ b₂} hb₁ hb₂ hne ↦ ?_) List.nodup_range
        have hb₁' := List.mem_range.mp hb₁; have hb₂' := List.mem_range.mp hb₂
        intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
        have h1 := mem_gateCodeWires_fanOutTreeLayers hcapK hl₁ hg₁ hw₁
        have h2 := mem_gateCodeWires_fanOutTreeLayers hcapK hl₂ hg₂ hw₂
        rw [← hPk_eq'] at h1 h2
        have hme : (e + 1) * (2 * 3 ^ s) ≤ (hLk k + 1) * (2 * 3 ^ s) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hme
        rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
        · omega
        · omega
        · omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (e * (2 * 3 ^ s) + b₁ + 1) * hPk k ≤ (e * (2 * 3 ^ s) + b₂) * hPk k :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega
          · have : (e * (2 * 3 ^ s) + b₂ + 1) * hPk k ≤ (e * (2 * 3 ^ s) + b₁) * hPk k :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega
    have hind : ∀ t ≤ 2 * 3 ^ s, ∀ q,
        readBit (GateCode.classicalRun
          (((List.range t).map fun b ↦
            fanOutTreeLayers (2 * max k 1 + 2) (base + e * (2 * 3 ^ s) + b)
              (base + hOffUFan (3 ^ s) k + (e * (2 * 3 ^ s) + b) * hPk k)
              (hLk k)).flatMap List.flatten) y) q =
        if base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k ≤ q ∧
           q < base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k + t * hPk k then
          readBit y (base + e * (2 * 3 ^ s) +
            (q - (base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k)) / hPk k)
        else readBit y q := by
      intro t
      induction t with
      | zero => intro _ q; simp
      | succ t ih =>
        intro ht q
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
          List.flatMap_singleton, GateCode.classicalRun_append]
        have hm1 : (e + 1) * (2 * 3 ^ s) ≤ (hLk k + 1) * (2 * 3 ^ s) :=
          Nat.mul_le_mul_right _ (by omega)
        have hm2 : (e * (2 * 3 ^ s) + t + 1) * hPk k ≤ (hLk k * (2 * 3 ^ s)) * hPk k := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * (2 * 3 ^ s) ≤ hLk k * (2 * 3 ^ s) := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        have hadd_dist : (e * (2 * 3 ^ s) + t) * hPk k = e * (2 * 3 ^ s) * hPk k + t * hPk k := by
          ring
        rw [Nat.add_mul, one_mul] at hm1 hm2
        have hrb := readBit_classicalRun_fanOutTreeLayers (m := W) hcapK
          (src := base + e * (2 * 3 ^ s) + t)
          (dstBase := base + hOffUFan (3 ^ s) k + (e * (2 * 3 ^ s) + t) * hPk k)
          (by rw [← hPk_eq']; omega) (Or.inl (by omega))
          (fun j hj ↦ by
            rw [ih (by omega), ite_eq_right (by omega)]
            exact hclean_fan _ (by omega) (by rw [← hPk_eq'] at hj; omega)) q
        rw [hrb, ← hPk_eq']
        by_cases hin : base + hOffUFan (3 ^ s) k + (e * (2 * 3 ^ s) + t) * hPk k ≤ q ∧
            q < base + hOffUFan (3 ^ s) k + (e * (2 * 3 ^ s) + t) * hPk k + hPk k
        · rw [ite_eq_left hin,
            ite_eq_left (by rw [Nat.add_mul, one_mul]; omega :
              base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k ≤ q ∧
              q < base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k + (t + 1) * hPk k)]
          rw [ih (by omega), ite_eq_right (by omega)]
          have hdiv : (q - (base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k)) / hPk k = t := by
            have hqeq : q - (base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k) =
                (q - (base + hOffUFan (3 ^ s) k + (e * (2 * 3 ^ s) + t) * hPk k)) + t * hPk k := by
              omega
            rw [hqeq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          rw [hdiv]
        · rw [ite_eq_right hin, ih (by omega)]
          have hiff :
              (base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k ≤ q ∧
               q < base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k + t * hPk k) ↔
              (base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k ≤ q ∧
               q < base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k + (t + 1) * hPk k) := by
            rw [Nat.add_mul, one_mul]; omega
          simp only [hiff]
    intro q
    rw [htr1, hind (2 * 3 ^ s) le_rfl q]
    have heq : e * (2 * 3 ^ s) * hPk k + 2 * 3 ^ s * hPk k = (e + 1) * (2 * 3 ^ s) * hPk k := by
      ring
    simp only [add_assoc, heq]
  -- 4b: `y2` copies `uFan[e]` into contiguous `uCopy[e, j]` (`j < half`)
  have hy2_eq : ∀ q, readBit y2 q =
      if base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s) ≤ q ∧
         q < base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s) +
             cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s) then
        readBit y (base + e * (2 * 3 ^ s) +
          (q - (base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s))) % (2 * 3 ^ s))
      else readBit y1 q := by
    intro q
    simp only [y2, hStageEstrinCopyU_eq]
    rw [readBit_classicalRun_cnot_range (m := W)
      (n := cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s))
      (fun idx hidx ↦ by
        have hj : idx / (2 * 3 ^ s) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)
        have hb : idx % (2 * 3 ^ s) < 2 * 3 ^ s := Nat.mod_lt _ hDpos
        generalize idx / (2 * 3 ^ s) = j at hj ⊢; generalize idx % (2 * 3 ^ s) = b at hb ⊢
        have hm1 : (e * hPk k + j + 1) * (2 * 3 ^ s) ≤ (hLk k * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm1; omega)
      (fun idx₁ _ idx₂ _ heq ↦ by
        have hb₁ : idx₁ % (2 * 3 ^ s) < 2 * 3 ^ s := Nat.mod_lt _ hDpos
        have hb₂ : idx₂ % (2 * 3 ^ s) < 2 * 3 ^ s := Nat.mod_lt _ hDpos
        have hrec : idx₁ / (2 * 3 ^ s) = idx₂ / (2 * 3 ^ s) →
            idx₁ % (2 * 3 ^ s) = idx₂ % (2 * 3 ^ s) → idx₁ = idx₂ := fun hq hr' ↦ by
          rw [← Nat.div_add_mod idx₁ (2 * 3 ^ s), ← Nat.div_add_mod idx₂ (2 * 3 ^ s), hq, hr']
        generalize idx₁ / (2 * 3 ^ s) = j₁ at heq hrec
        generalize idx₁ % (2 * 3 ^ s) = b₁ at hb₁ heq hrec
        generalize idx₂ / (2 * 3 ^ s) = j₂ at heq hrec
        generalize idx₂ % (2 * 3 ^ s) = b₂ at hb₂ heq hrec
        obtain ⟨hq, hr'⟩ := hdiv_mod_D hb₁ hb₂ (by omega :
          (e * hPk k + j₁) * (2 * 3 ^ s) + b₁ = (e * hPk k + j₂) * (2 * 3 ^ s) + b₂)
        exact hrec (by omega) hr')
      (fun _ _ idx₂ h₂ ↦ by
        have hj₂ : idx₂ / (2 * 3 ^ s) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h₂)
        have hb₂ : idx₂ % (2 * 3 ^ s) < 2 * 3 ^ s := Nat.mod_lt _ hDpos
        generalize idx₂ / (2 * 3 ^ s) = j₂ at hj₂ ⊢; generalize idx₂ % (2 * 3 ^ s) = b₂ at hb₂ ⊢
        have hm1 : (e * (2 * 3 ^ s) + b₂ + 1) * hPk k ≤ (hLk k * (2 * 3 ^ s)) * hPk k := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * (2 * 3 ^ s) ≤ hLk k * (2 * 3 ^ s) := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm1; omega)]
    have hidx_eq : ∀ idx,
        base + hOffUCopy (3 ^ s) k + (e * hPk k + idx / (2 * 3 ^ s)) * (2 * 3 ^ s) +
          idx % (2 * 3 ^ s) =
        base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s) + idx := fun idx ↦ by
      have hdm := Nat.div_add_mod idx (2 * 3 ^ s)
      rw [Nat.add_mul, mul_comm (idx / (2 * 3 ^ s))]; omega
    simp_rw [hidx_eq]
    by_cases hin : base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s) ≤ q ∧
        q < base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s) +
            cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s)
    · rw [ite_eq_left hin]
      set idx₀ := q - (base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s))
      have hfind : ((List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s))).find?
          fun idx ↦ base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s) + idx == q) =
          some idx₀ := by
        cases hf : (List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s))).find?
            fun idx ↦ base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s) + idx == q with
        | none =>
          exfalso
          have := List.find?_eq_none.mp hf idx₀ (List.mem_range.mpr (by omega))
          simp [idx₀] at this; omega
        | some idx =>
          have hsat := List.find?_some hf; simp only [beq_iff_eq] at hsat
          congr 1; omega
      rw [hfind]
      dsimp only
      have hhalf_le : cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s) ≤
          hPk k * (2 * 3 ^ s) := Nat.mul_le_mul_right _ (by omega)
      have hcp_le : (e + 1) * hPk k * (2 * 3 ^ s) ≤ hLk k * hPk k * (2 * 3 ^ s) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
      have hcp_dist : (e + 1) * hPk k * (2 * 3 ^ s) =
          e * hPk k * (2 * 3 ^ s) + hPk k * (2 * 3 ^ s) := by ring
      have hclean_q : readBit y1 q = false := by
        rw [hy1_eq, ite_eq_right (by omega)]
        exact hclean_cp q (by omega) (by omega)
      rw [hclean_q, Bool.false_xor, hy1_eq]
      have hj₀ : idx₀ / (2 * 3 ^ s) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hb₀ : idx₀ % (2 * 3 ^ s) < 2 * 3 ^ s := Nat.mod_lt _ hDpos
      generalize idx₀ / (2 * 3 ^ s) = j₀ at hj₀ ⊢
      generalize idx₀ % (2 * 3 ^ s) = b₀ at hb₀ ⊢
      have hfan_dist : (e * (2 * 3 ^ s) + b₀) * hPk k =
          e * (2 * 3 ^ s) * hPk k + b₀ * hPk k := by ring
      have hfan_ub : (b₀ + 1) * hPk k ≤ (2 * 3 ^ s) * hPk k :=
        Nat.mul_le_mul_right _ hb₀
      rw [Nat.add_mul, one_mul] at hfan_ub
      rw [ite_eq_left (by omega)]
      have hdiv_fan : (base + hOffUFan (3 ^ s) k + (e * (2 * 3 ^ s) + b₀) * hPk k +
          j₀ - (base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k)) / hPk k = b₀ := by
        have hqeq : base + hOffUFan (3 ^ s) k + (e * (2 * 3 ^ s) + b₀) * hPk k +
            j₀ - (base + hOffUFan (3 ^ s) k + e * (2 * 3 ^ s) * hPk k) =
            j₀ + b₀ * hPk k := by omega
        rw [hqeq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv_fan]
    · rw [ite_eq_right hin]
      have hnone : ((List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s))).find?
          fun idx ↦ base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s) + idx == q) = none := by
        rw [List.find?_eq_none]; intro idx hidx
        have := List.mem_range.mp hidx; simp only [beq_iff_eq]; omega
      rw [hnone]
  -- 4c: `y3` runs `half` parallel `gfMulLayers`
  have hy3_spec :
      (∀ j < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e),
        readNat y3 (base + hOffVal (3 ^ s) k + ((e + 1) * hPk k + j) * (2 * 3 ^ s)) (2 * 3 ^ s) =
          (TrinomialField.equivFin s
            ((∑ i ∈ Finset.range (2 ^ e), cF ((2 * j + 1) * 2 ^ e + i) * uF ^ i) *
              uF ^ 2 ^ e)).val) ∧
      (∀ q,
        (q < base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) ∨
         base + hOffVal (3 ^ s) k + ((e + 1) * hPk k +
           cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e)) * (2 * 3 ^ s) ≤ q) →
        (q < base + hOffEstAnc (3 ^ s) k + e * hPk k * gfMulAncSize (3 ^ s) ∨
         base + hOffEstAnc (3 ^ s) k +
           (e * hPk k + cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e)) * gfMulAncSize (3 ^ s) ≤ q) →
        readBit y3 q = readBit y2 q) := by
    have htr3 : y3 = GateCode.classicalRun
        (((List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e))).map fun j ↦
          gfMulLayers (3 ^ s)
            (base + hOffVal (3 ^ s) k + (e * hPk k + (2 * j + 1)) * (2 * 3 ^ s))
            (base + hOffUCopy (3 ^ s) k + (e * hPk k + j) * (2 * 3 ^ s))
            (base + hOffVal (3 ^ s) k + ((e + 1) * hPk k + j) * (2 * 3 ^ s))
            (base + hOffEstAnc (3 ^ s) k + (e * hPk k + j) * gfMulAncSize (3 ^ s))).flatMap
          List.flatten) y2 := by
      refine classicalRun_transposeBlocks ?_ ?_ ?_ ?_ y2
      · intro B hB; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB; exact length_gfMulLayers ..
      · intro B hB l hl; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
        have hj' := List.mem_range.mp hj
        have hm_odd : (e * hPk k + (2 * j + 1) + 1) * (2 * 3 ^ s) ≤
            ((hLk k + 1) * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        have hm_nxt : ((e + 1) * hPk k + j + 1) * (2 * 3 ^ s) ≤
            ((hLk k + 1) * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
          have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
          omega
        have hm_cp : (e * hPk k + j + 1) * (2 * 3 ^ s) ≤ (hLk k * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        have hm_anc : (e * hPk k + j + 1) * gfMulAncSize (3 ^ s) ≤
            (hLk k * hPk k) * gfMulAncSize (3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm_odd hm_nxt hm_cp hm_anc
        exact (isClassical_gfMulLayers hr (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).1 l hl
      · intro B hB l hl g hg; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
        have hj' := List.mem_range.mp hj
        have hm_odd : (e * hPk k + (2 * j + 1) + 1) * (2 * 3 ^ s) ≤
            ((hLk k + 1) * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        have hm_nxt : ((e + 1) * hPk k + j + 1) * (2 * 3 ^ s) ≤
            ((hLk k + 1) * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
          have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
          omega
        have hm_cp : (e * hPk k + j + 1) * (2 * 3 ^ s) ≤ (hLk k * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        have hm_anc : (e * hPk k + j + 1) * gfMulAncSize (3 ^ s) ≤
            (hLk k * hPk k) * gfMulAncSize (3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm_odd hm_nxt hm_cp hm_anc
        exact (isClassical_gfMulLayers (m := W) hr (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).2 l hl g hg
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hne ↦ ?_) List.nodup_range
        have hj₁' := List.mem_range.mp hj₁; have hj₂' := List.mem_range.mp hj₂
        intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
        have h1 := mem_gateCodeWires_gfMulLayers hr hl₁ hg₁ hw₁
        have h2 := mem_gateCodeWires_gfMulLayers hr hl₂ hg₂ hw₂
        have hodd_le : ∀ j < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e),
            (e * hPk k + (2 * j + 1) + 1) * (2 * 3 ^ s) ≤ ((e + 1) * hPk k) * (2 * 3 ^ s) := by
          intro j hj; refine Nat.mul_le_mul_right _ ?_; rw [Nat.add_mul, one_mul]; omega
        have hnxt_le : ∀ j < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e),
            ((e + 1) * hPk k + j + 1) * (2 * 3 ^ s) ≤ ((hLk k + 1) * hPk k) * (2 * 3 ^ s) := by
          intro j hj; refine Nat.mul_le_mul_right _ ?_
          have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
          have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
          omega
        have hcp_le : ∀ j < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e),
            (e * hPk k + j + 1) * (2 * 3 ^ s) ≤ (hLk k * hPk k) * (2 * 3 ^ s) := by
          intro j hj; refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        have h1o := hodd_le j₁ hj₁'; have h2o := hodd_le j₂ hj₂'
        have h1n := hnxt_le j₁ hj₁'; have h2n := hnxt_le j₂ hj₂'
        have h1c := hcp_le j₁ hj₁'; have h2c := hcp_le j₂ hj₂'
        rw [Nat.add_mul, one_mul] at h1o h2o h1n h2n h1c h2c
        have he_le : ((e + 1) * hPk k) * (2 * 3 ^ s) ≤ ((hLk k + 1) * hPk k) * (2 * 3 ^ s) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        have hdisj_blk : ∀ (off a b sz : ℕ), a ≠ b →
            ¬ (off + a * sz ≤ w ∧ w < off + a * sz + sz ∧
               off + b * sz ≤ w ∧ w < off + b * sz + sz) := by
          intro off a b sz hab ⟨h1a, h2a, h1b, h2b⟩
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have : (a + 1) * sz ≤ b * sz := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, one_mul] at this; omega
          · have : (b + 1) * sz ≤ a * sz := Nat.mul_le_mul_right _ hgt
            rw [Nat.add_mul, one_mul] at this; omega
        rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
        · exact hdisj_blk (base + hOffVal (3 ^ s) k) (e * hPk k + (2 * j₁ + 1))
            (e * hPk k + (2 * j₂ + 1)) (2 * 3 ^ s) (by omega) ⟨h1.1, h1.2, h2.1, h2.2⟩
        · omega
        · have : ((e + 1) * hPk k) * (2 * 3 ^ s) ≤ ((e + 1) * hPk k + j₂) * (2 * 3 ^ s) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · omega
        · omega
        · exact hdisj_blk (base + hOffUCopy (3 ^ s) k) (e * hPk k + j₁) (e * hPk k + j₂)
            (2 * 3 ^ s) (by omega) ⟨h1.1, h1.2, h2.1, h2.2⟩
        · omega
        · omega
        · have : ((e + 1) * hPk k) * (2 * 3 ^ s) ≤ ((e + 1) * hPk k + j₁) * (2 * 3 ^ s) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · omega
        · exact hdisj_blk (base + hOffVal (3 ^ s) k) ((e + 1) * hPk k + j₁)
            ((e + 1) * hPk k + j₂) (2 * 3 ^ s) (by omega) ⟨h1.1, h1.2, h2.1, h2.2⟩
        · omega
        · omega
        · omega
        · omega
        · exact hdisj_blk (base + hOffEstAnc (3 ^ s) k) (e * hPk k + j₁) (e * hPk k + j₂)
            (gfMulAncSize (3 ^ s)) (by omega) ⟨h1.1, h1.2, h2.1, h2.2⟩
    have hind : ∀ t ≤ cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e),
        let z := GateCode.classicalRun
          (((List.range t).map fun j ↦
            gfMulLayers (3 ^ s)
              (base + hOffVal (3 ^ s) k + (e * hPk k + (2 * j + 1)) * (2 * 3 ^ s))
              (base + hOffUCopy (3 ^ s) k + (e * hPk k + j) * (2 * 3 ^ s))
              (base + hOffVal (3 ^ s) k + ((e + 1) * hPk k + j) * (2 * 3 ^ s))
              (base + hOffEstAnc (3 ^ s) k + (e * hPk k + j) * gfMulAncSize (3 ^ s))).flatMap
            List.flatten) y2
        (∀ j < t,
          readNat z (base + hOffVal (3 ^ s) k + ((e + 1) * hPk k + j) * (2 * 3 ^ s)) (2 * 3 ^ s) =
            (TrinomialField.equivFin s
              ((∑ i ∈ Finset.range (2 ^ e), cF ((2 * j + 1) * 2 ^ e + i) * uF ^ i) *
                uF ^ 2 ^ e)).val) ∧
        (∀ q,
          (q < base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) ∨
           base + hOffVal (3 ^ s) k + ((e + 1) * hPk k + t) * (2 * 3 ^ s) ≤ q) →
          (q < base + hOffEstAnc (3 ^ s) k + e * hPk k * gfMulAncSize (3 ^ s) ∨
           base + hOffEstAnc (3 ^ s) k + (e * hPk k + t) * gfMulAncSize (3 ^ s) ≤ q) →
          readBit z q = readBit y2 q) := by
      intro t
      induction t with
      | zero => intro _; exact ⟨fun _ hj ↦ by omega, fun _ _ _ ↦ rfl⟩
      | succ t ih =>
        intro ht
        obtain ⟨ih_val, ih_fix⟩ := ih (by omega)
        set zPrev := GateCode.classicalRun
          (((List.range t).map fun j ↦
            gfMulLayers (3 ^ s)
              (base + hOffVal (3 ^ s) k + (e * hPk k + (2 * j + 1)) * (2 * 3 ^ s))
              (base + hOffUCopy (3 ^ s) k + (e * hPk k + j) * (2 * 3 ^ s))
              (base + hOffVal (3 ^ s) k + ((e + 1) * hPk k + j) * (2 * 3 ^ s))
              (base + hOffEstAnc (3 ^ s) k + (e * hPk k + j) * gfMulAncSize (3 ^ s))).flatMap
            List.flatten) y2
        have hm_odd : (e * hPk k + (2 * t + 1) + 1) * (2 * 3 ^ s) ≤
            ((e + 1) * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_; rw [Nat.add_mul, one_mul]; omega
        have he_le : ((e + 1) * hPk k) * (2 * 3 ^ s) ≤ ((hLk k + 1) * hPk k) * (2 * 3 ^ s) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        have hm_nxt : ((e + 1) * hPk k + t + 1) * (2 * 3 ^ s) ≤
            ((hLk k + 1) * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
          have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
          omega
        have hm_cp : (e * hPk k + t + 1) * (2 * 3 ^ s) ≤ (hLk k * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        have hm_anc : (e * hPk k + t + 1) * gfMulAncSize (3 ^ s) ≤
            (hLk k * hPk k) * gfMulAncSize (3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm_odd hm_nxt hm_cp hm_anc
        have hstep := classicalRun_gfMulLayers (m := W) (s := s)
          (aBase := base + hOffVal (3 ^ s) k + (e * hPk k + (2 * t + 1)) * (2 * 3 ^ s))
          (bBase := base + hOffUCopy (3 ^ s) k + (e * hPk k + t) * (2 * 3 ^ s))
          (outBase := base + hOffVal (3 ^ s) k + ((e + 1) * hPk k + t) * (2 * 3 ^ s))
          (ancBase := base + hOffEstAnc (3 ^ s) k + (e * hPk k + t) * gfMulAncSize (3 ^ s))
          (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (x := zPrev)
          (fun q hq1 hq2 ↦ by
            rw [ih_fix q (Or.inr hq1) (Or.inl (by omega)), hy2_eq, ite_eq_right (by omega),
              hy1_eq, ite_eq_right (by omega)]
            have hle_t : (e + 1) * hPk k * (2 * 3 ^ s) ≤ ((e + 1) * hPk k + t) * (2 * 3 ^ s) :=
              Nat.mul_le_mul_right _ (by omega)
            exact hclean_val q (by omega) (by omega))
          (fun q hq1 hq2 ↦ by
            rw [ih_fix q (Or.inr (by omega)) (Or.inr hq1), hy2_eq, ite_eq_right (by omega),
              hy1_eq, ite_eq_right (by omega)]
            have hle_t : e * hPk k * gfMulAncSize (3 ^ s) ≤
                (e * hPk k + t) * gfMulAncSize (3 ^ s) := Nat.mul_le_mul_right _ (by omega)
            exact hclean_anc q (by omega) (by omega))
        dsimp only at hstep ⊢
        constructor
        · intro j hj
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
            List.flatMap_singleton, GateCode.classicalRun_append]
          by_cases hjt : j = t
          · subst hjt
            have ha_eq : readNat zPrev
                (base + hOffVal (3 ^ s) k + (e * hPk k + (2 * j + 1)) * (2 * 3 ^ s)) (2 * 3 ^ s) =
                (TrinomialField.equivFin s
                  (∑ i ∈ Finset.range (2 ^ e), cF ((2 * j + 1) * 2 ^ e + i) * uF ^ i)).val := by
              have h2j_lt : 2 * j + 1 < 2 ^ (hLk k - e) := by
                have : 2 * 2 ^ (hLk k - 1 - e) = 2 ^ (hLk k - e) := by
                  rw [← pow_succ', show hLk k - 1 - e + 1 = hLk k - e by omega]
                omega
              rw [← hval_e (2 * j + 1) h2j_lt]
              refine readNat_eq_of_testBit (readNat_lt _ _ _) fun b hb ↦ ?_
              rw [testBit_readNat, ite_eq_left hb,
                ih_fix _ (Or.inl (by omega)) (Or.inl (by omega)), hy2_eq,
                ite_eq_right (by omega), hy1_eq, ite_eq_right (by omega)]
            have hb_eq : readNat zPrev
                (base + hOffUCopy (3 ^ s) k + (e * hPk k + j) * (2 * 3 ^ s)) (2 * 3 ^ s) =
                (TrinomialField.equivFin s (uF ^ 2 ^ e)).val := by
              rw [← huPow]
              refine readNat_eq_of_testBit (readNat_lt _ _ _) fun b hb ↦ ?_
              rw [testBit_readNat, ite_eq_left hb]
              have hcp_dist : (e * hPk k + j) * (2 * 3 ^ s) =
                  e * hPk k * (2 * 3 ^ s) + j * (2 * 3 ^ s) := by ring
              have hj_ub : (j + 1) * (2 * 3 ^ s) ≤
                  cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at hj_ub
              rw [ih_fix _ (Or.inr (by omega)) (Or.inl (by omega)), hy2_eq,
                ite_eq_left (by omega)]
              have hmod : (base + hOffUCopy (3 ^ s) k + (e * hPk k + j) * (2 * 3 ^ s) + b -
                  (base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s))) % (2 * 3 ^ s) = b := by
                have hqeq : base + hOffUCopy (3 ^ s) k + (e * hPk k + j) * (2 * 3 ^ s) + b -
                    (base + hOffUCopy (3 ^ s) k + e * hPk k * (2 * 3 ^ s)) =
                    b + j * (2 * 3 ^ s) := by omega
                rw [hqeq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
              rw [hmod]
            rw [hstep.1, ha_eq, hb_eq, ← TrinomialField.val_equivFin_mul]
          · rw [← ih_val j (by omega)]
            refine readNat_eq_of_testBit (readNat_lt _ _ _) fun b hb ↦ ?_
            rw [testBit_readNat, ite_eq_left hb]
            have hmul_j : ((e + 1) * hPk k + j + 1) * (2 * 3 ^ s) ≤
                ((e + 1) * hPk k + t) * (2 * 3 ^ s) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at hmul_j
            exact hstep.2 _ (Or.inl (by omega)) (Or.inl (by omega))
        · intro q hq1 hq2
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
            List.flatMap_singleton, GateCode.classicalRun_append]
          have h1d : ((e + 1) * hPk k + (t + 1)) * (2 * 3 ^ s) =
              ((e + 1) * hPk k + t) * (2 * 3 ^ s) + 2 * 3 ^ s := by ring
          have h2d : (e * hPk k + (t + 1)) * gfMulAncSize (3 ^ s) =
              (e * hPk k + t) * gfMulAncSize (3 ^ s) + gfMulAncSize (3 ^ s) := by ring
          have hle1 : (e + 1) * hPk k * (2 * 3 ^ s) ≤ ((e + 1) * hPk k + t) * (2 * 3 ^ s) :=
            Nat.mul_le_mul_right _ (by omega)
          have hle2 : e * hPk k * gfMulAncSize (3 ^ s) ≤
              (e * hPk k + t) * gfMulAncSize (3 ^ s) := Nat.mul_le_mul_right _ (by omega)
          rw [hstep.2 q (by omega) (by omega), ih_fix q (by omega) (by omega)]
    rw [htr3]
    exact hind (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e)) le_rfl
  -- 4d: `yF` XORs `val[e, 2*j]` into `val[e + 1, j]`
  have hyF_bit : ∀ q, readBit yF q =
      if base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) ≤ q ∧
         q < base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) +
             cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s) then
        let idx := q - (base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s))
        readBit y3 q ^^
          readBit y3 (base + hOffVal (3 ^ s) k +
            (e * hPk k + 2 * (idx / (2 * 3 ^ s))) * (2 * 3 ^ s) + idx % (2 * 3 ^ s))
      else readBit y3 q := by
    intro q
    rw [hyF_eq]
    simp only [hStageEstrinAdd_eq]
    rw [readBit_classicalRun_cnot_range (m := W)
      (n := cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s))
      (fun idx hidx ↦ by
        have hj : idx / (2 * 3 ^ s) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)
        have hb : idx % (2 * 3 ^ s) < 2 * 3 ^ s := Nat.mod_lt _ hDpos
        generalize idx / (2 * 3 ^ s) = j at hj ⊢; generalize idx % (2 * 3 ^ s) = b at hb ⊢
        have hm1 : ((e + 1) * hPk k + j + 1) * (2 * 3 ^ s) ≤
            ((hLk k + 1) * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
          have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
          omega
        rw [Nat.add_mul, one_mul] at hm1; omega)
      (fun idx₁ _ idx₂ _ heq ↦ by
        have hb₁ : idx₁ % (2 * 3 ^ s) < 2 * 3 ^ s := Nat.mod_lt _ hDpos
        have hb₂ : idx₂ % (2 * 3 ^ s) < 2 * 3 ^ s := Nat.mod_lt _ hDpos
        have hrec : idx₁ / (2 * 3 ^ s) = idx₂ / (2 * 3 ^ s) →
            idx₁ % (2 * 3 ^ s) = idx₂ % (2 * 3 ^ s) → idx₁ = idx₂ := fun hq hr' ↦ by
          rw [← Nat.div_add_mod idx₁ (2 * 3 ^ s), ← Nat.div_add_mod idx₂ (2 * 3 ^ s), hq, hr']
        generalize idx₁ / (2 * 3 ^ s) = j₁ at heq hrec
        generalize idx₁ % (2 * 3 ^ s) = b₁ at hb₁ heq hrec
        generalize idx₂ / (2 * 3 ^ s) = j₂ at heq hrec
        generalize idx₂ % (2 * 3 ^ s) = b₂ at hb₂ heq hrec
        obtain ⟨hq, hr'⟩ := hdiv_mod_D hb₁ hb₂ (by omega :
          ((e + 1) * hPk k + j₁) * (2 * 3 ^ s) + b₁ =
            ((e + 1) * hPk k + j₂) * (2 * 3 ^ s) + b₂)
        exact hrec (by omega) hr')
      (fun idx₁ _ idx₂ h₂ ↦ by
        have hj₂ : idx₂ / (2 * 3 ^ s) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h₂)
        have hb₂ : idx₂ % (2 * 3 ^ s) < 2 * 3 ^ s := Nat.mod_lt _ hDpos
        generalize idx₁ / (2 * 3 ^ s) = j₁; generalize idx₁ % (2 * 3 ^ s) = b₁
        generalize idx₂ / (2 * 3 ^ s) = j₂ at hj₂ ⊢; generalize idx₂ % (2 * 3 ^ s) = b₂ at hb₂ ⊢
        have hm1 : (e * hPk k + 2 * j₂ + 1) * (2 * 3 ^ s) ≤ ((e + 1) * hPk k) * (2 * 3 ^ s) := by
          refine Nat.mul_le_mul_right _ ?_; rw [Nat.add_mul, one_mul]; omega
        have hm2 : ((e + 1) * hPk k) * (2 * 3 ^ s) ≤ ((e + 1) * hPk k + j₁) * (2 * 3 ^ s) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hm1; omega)]
    have hidx_eq : ∀ idx,
        base + hOffVal (3 ^ s) k + ((e + 1) * hPk k + idx / (2 * 3 ^ s)) * (2 * 3 ^ s) +
          idx % (2 * 3 ^ s) =
        base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) + idx := fun idx ↦ by
      have hdm := Nat.div_add_mod idx (2 * 3 ^ s)
      rw [Nat.add_mul, mul_comm (idx / (2 * 3 ^ s))]; omega
    simp_rw [hidx_eq]
    by_cases hin : base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) ≤ q ∧
        q < base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) +
            cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s)
    · rw [ite_eq_left hin]
      set idx₀ := q - (base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s))
      have hfind : ((List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s))).find?
          fun idx ↦ base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) + idx == q) =
          some idx₀ := by
        cases hf : (List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s))).find?
            fun idx ↦ base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) + idx == q with
        | none =>
          exfalso
          have := List.find?_eq_none.mp hf idx₀ (List.mem_range.mpr (by omega))
          simp [idx₀] at this; omega
        | some idx =>
          have hsat := List.find?_some hf; simp only [beq_iff_eq] at hsat
          congr 1; omega
      rw [hfind]
    · rw [ite_eq_right hin]
      have hnone : ((List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s))).find?
          fun idx ↦ base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s) + idx == q) =
          none := by
        rw [List.find?_eq_none]; intro idx hidx
        have := List.mem_range.mp hidx; simp only [beq_iff_eq]; omega
      rw [hnone]
  -- Assemble all 7 postconditions
  have hhalf_le_Pk : cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) ≤ hPk k := by omega
  have hval_split : (e + 2) * hPk k * (2 * 3 ^ s) =
      (e + 1) * hPk k * (2 * 3 ^ s) + hPk k * (2 * 3 ^ s) := by ring
  have hcp_split : (e + 1) * hPk k * (2 * 3 ^ s) =
      e * hPk k * (2 * 3 ^ s) + hPk k * (2 * 3 ^ s) := by ring
  have hest_split : (e + 1) * hPk k * gfMulAncSize (3 ^ s) =
      e * hPk k * gfMulAncSize (3 ^ s) + hPk k * gfMulAncSize (3 ^ s) := by ring
  have hhalf_D : cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s) ≤
      hPk k * (2 * 3 ^ s) := Nat.mul_le_mul_right _ hhalf_le_Pk
  have hhalf_anc : cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * gfMulAncSize (3 ^ s) ≤
      hPk k * gfMulAncSize (3 ^ s) := Nat.mul_le_mul_right _ hhalf_le_Pk
  have hval_add : ((e + 1) * hPk k + cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e)) * (2 * 3 ^ s) =
      (e + 1) * hPk k * (2 * 3 ^ s) +
        cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s) := by ring
  have hest_add :
      (e * hPk k + cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e)) * gfMulAncSize (3 ^ s) =
      e * hPk k * gfMulAncSize (3 ^ s) +
        cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * gfMulAncSize (3 ^ s) := by ring
  have he_le_val : (e + 2) * hPk k * (2 * 3 ^ s) ≤ (hLk k + 1) * hPk k * (2 * 3 ^ s) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have he_le_fan : (e + 1) * (2 * 3 ^ s) * hPk k ≤ hLk k * (2 * 3 ^ s) * hPk k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
  have he_le_cp : (e + 1) * hPk k * (2 * 3 ^ s) ≤ hLk k * hPk k * (2 * 3 ^ s) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
  have he_le_anc : (e + 1) * hPk k * gfMulAncSize (3 ^ s) ≤ hLk k * hPk k * gfMulAncSize (3 ^ s) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Estrin algebraic identity for level `e + 1`
    intro j hj
    have hj_half : j < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) := by
      rw [hhalf_eq, show hLk k - 1 - e = hLk k - (e + 1) by omega]; exact hj
    set evenF : TrinomialField s := ∑ i ∈ Finset.range (2 ^ e), cF ((2 * j) * 2 ^ e + i) * uF ^ i
    set oddF : TrinomialField s :=
      ∑ i ∈ Finset.range (2 ^ e), cF ((2 * j + 1) * 2 ^ e + i) * uF ^ i
    have hsum_eq :
        ∑ i ∈ Finset.range (2 ^ (e + 1)), cF (j * 2 ^ (e + 1) + i) * uF ^ i =
          evenF + oddF * uF ^ 2 ^ e := by
      have h2e : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [pow_succ]; omega
      rw [h2e, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2; ring
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [add_comm (2 ^ e) i, pow_add, mul_assoc]
        congr 2; ring
    rw [hsum_eq]
    refine readNat_eq_of_testBit (TrinomialField.equivFin s _).isLt fun b hb ↦ ?_
    rw [TrinomialField.val_equivFin_add, Nat.testBit_xor, Bool.xor_comm, hyF_bit]
    have hdist : ((e + 1) * hPk k + j) * (2 * 3 ^ s) =
        (e + 1) * hPk k * (2 * 3 ^ s) + j * (2 * 3 ^ s) := by ring
    have hj_ub : (j + 1) * (2 * 3 ^ s) ≤
        cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * 3 ^ s) :=
      Nat.mul_le_mul_right _ hj_half
    rw [Nat.add_mul, one_mul] at hj_ub
    rw [ite_eq_left (by omega)]
    dsimp only
    have hidx_v : base + hOffVal (3 ^ s) k + ((e + 1) * hPk k + j) * (2 * 3 ^ s) + b -
        (base + hOffVal (3 ^ s) k + (e + 1) * hPk k * (2 * 3 ^ s)) = b + j * (2 * 3 ^ s) := by
      omega
    have hdiv_j : (b + j * (2 * 3 ^ s)) / (2 * 3 ^ s) = j := by
      rw [Nat.add_mul_div_right _ _ hDpos, Nat.div_eq_of_lt hb, zero_add]
    have hmod_b : (b + j * (2 * 3 ^ s)) % (2 * 3 ^ s) = b := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    rw [hidx_v, hdiv_j, hmod_b]
    have h1 : readBit y3 (base + hOffVal (3 ^ s) k + ((e + 1) * hPk k + j) * (2 * 3 ^ s) + b) =
        (TrinomialField.equivFin s (oddF * uF ^ 2 ^ e)).val.testBit b := by
      rw [← hy3_spec.1 j hj_half, testBit_readNat, ite_eq_left hb]
    have h2 : readBit y3 (base + hOffVal (3 ^ s) k + (e * hPk k + 2 * j) * (2 * 3 ^ s) + b) =
        (TrinomialField.equivFin s evenF).val.testBit b := by
      have hm_ev : (e * hPk k + 2 * j + 1) * (2 * 3 ^ s) ≤ ((e + 1) * hPk k) * (2 * 3 ^ s) := by
        refine Nat.mul_le_mul_right _ ?_; rw [Nat.add_mul, one_mul]; omega
      rw [Nat.add_mul, one_mul] at hm_ev
      have h2j_lt : 2 * j < 2 ^ (hLk k - e) := by
        have : 2 * 2 ^ (hLk k - 1 - e) = 2 ^ (hLk k - e) := by
          rw [← pow_succ', show hLk k - 1 - e + 1 = hLk k - e by omega]
        omega
      rw [hy3_spec.2 _ (Or.inl (by omega)) (Or.inl (by omega)), hy2_eq, ite_eq_right (by omega),
        hy1_eq, ite_eq_right (by omega), ← hval_e (2 * j) h2j_lt, testBit_readNat, ite_eq_left hb]
    rw [h1, h2]
  · intro q hq
    rw [hyF_bit, ite_eq_right (by omega), hy3_spec.2 q (Or.inl (by omega)) (Or.inl (by omega)),
      hy2_eq, ite_eq_right (by omega), hy1_eq, ite_eq_right (by omega)]
  · intro q hq1 hq2
    rw [hyF_bit, ite_eq_right (by omega), hy3_spec.2 q (Or.inr (by omega)) (Or.inl (by omega)),
      hy2_eq, ite_eq_right (by omega), hy1_eq, ite_eq_right (by omega)]
    exact hclean_val q (by omega) hq2
  · intro q hq1 hq2
    rw [hyF_bit, ite_eq_right (by omega), hy3_spec.2 q (Or.inr (by omega)) (Or.inl (by omega)),
      hy2_eq, ite_eq_right (by omega), hy1_eq, ite_eq_right (by omega)]
    exact hclean_fan q (by omega) hq2
  · intro q hq1 hq2
    rw [hyF_bit, ite_eq_right (by omega), hy3_spec.2 q (Or.inr (by omega)) (Or.inl (by omega)),
      hy2_eq, ite_eq_right (by omega), hy1_eq, ite_eq_right (by omega)]
    exact hclean_cp q (by omega) hq2
  · intro q hq1 hq2
    rw [hyF_bit, ite_eq_right (by omega), hy3_spec.2 q (Or.inr (by omega)) (Or.inr (by omega)),
      hy2_eq, ite_eq_right (by omega), hy1_eq, ite_eq_right (by omega)]
    exact hclean_anc q (by omega) hq2
  · intro q hq
    rw [hyF_bit, ite_eq_right (by omega), hy3_spec.2 q (Or.inr (by omega)) (Or.inr (by omega)),
      hy2_eq, ite_eq_right (by omega), hy1_eq, ite_eq_right (by omega)]


end Papers.arxiv_2608_19158
