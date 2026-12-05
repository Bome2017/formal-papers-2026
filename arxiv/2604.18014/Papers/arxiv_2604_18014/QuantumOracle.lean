module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde
   Guo, Song Lin, "Exponential quantum space advantage for Shannon entropy estimation in data
   streams", arXiv:2604.18014, https://arxiv.org/abs/2604.18014. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18014.Defs
public import Papers.arxiv_2604_18014.EntropyEstimator
public import Papers.arxiv_2604_18014.StreamingQAE
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Streaming Oracle `O` (Algorithm 1, Lemma 2) and QIPC (`arXiv:2604.18014`)

This module formalizes the two core streaming quantum subroutines of `arXiv:2604.18014`:

- **Algorithm 1 & Lemma 2 (`lemma_oracle_construction`, `main.tex:270-272, 486-544`)**:
  2-pass left-to-right `QuantumStreamUnitary` (`oracleStreamUnitary`) and its exact 2-pass
  left-to-right adjoint (`oracleStreamAdjointUnitary`) on `O(log m + log n)` qubits realizing
  `O |q, 0, 0⟩ = |q, 0, X_q⟩`.
- **QIPC and left-to-right 1-pass inverse `QIPC†` (Supplemental Note 3, `main.tex:640-760`)**:
  1-pass forward permutation `qipcForwardPerm` mapping `{q < m - m_x}` bijectively onto
  `{p : A p ≠ x}` (`qipcForwardPerm_lt_iff`), together with its exact 1-pass left-to-right
  inverse `qipcInvPrefixPerm_full` on `Fin m × Fin (m + 1)`.
-/

public section

namespace Papers.arxiv_2604_18014

open Finset Real Complex

/-! ### Algorithm 1 & Lemma 2: Two-Pass Streaming Oracle `O` (`main.tex:270-272, 486-544`) -/

/-- Basis index type `Fin m × Fin n × Fin (m + 1)` for the two-pass streaming oracle `O`
(position `q`, temporary element register `v`, suffix counter `r`). -/
abbrev OracleBasis (m n : ℕ) := Fin m × Fin n × Fin (m + 1)

/-- Number of qubits required for `OracleBasis m n`: `⌈log₂(m * n * (m + 1))⌉`. -/
def oracleQubits (m n : ℕ) : ℕ :=
  Nat.clog 2 (m * n * (m + 1))

theorem card_oracleBasis_le (m n : ℕ) :
    Fintype.card (OracleBasis m n) ≤ 2 ^ oracleQubits m n := by
  simp only [OracleBasis, Fintype.card_prod, Fintype.card_fin, oracleQubits, mul_assoc]
  have hrew : m * (n * (m + 1)) = m * n * (m + 1) := by ring
  rw [hrew]
  exact Nat.le_pow_clog (by norm_num) _

/-- Helper: `⌈log₂ K⌉ ≤ log₂ K + 1` for every `K ≥ 1`. -/
theorem clog_two_le_logb_add_one {K : ℕ} (hK : 1 ≤ K) :
    (Nat.clog 2 K : ℝ) ≤ Real.logb 2 K + 1 := by
  rcases eq_or_lt_of_le hK with rfl | hK2
  · simp
  · have hc_pos : 1 ≤ Nat.clog 2 K :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by simpa using hK2)
    have hpow_lt : 2 ^ (Nat.clog 2 K - 1) < K :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hpow_real : (2 : ℝ) ^ (Nat.clog 2 K - 1) < (K : ℝ) := by exact_mod_cast hpow_lt
    have hlog : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 K - 1)) ≤ Real.logb 2 (K : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_real.le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_sub hc_pos, Nat.cast_one] at hlog
    linarith

/-- Explicit qubit bound for `oracleQubits`: at most `2 * log₂ m + log₂ n + 2` for `m, n ≥ 1`. -/
theorem oracleQubits_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (oracleQubits m n : ℝ) ≤ 2 * Real.logb 2 m + Real.logb 2 n + 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod_pos : 1 ≤ m * n * (m + 1) :=
    Nat.mul_pos (Nat.mul_pos hm hn) (Nat.succ_pos m)
  have h1 := clog_two_le_logb_add_one hprod_pos
  have hle : ((m * n * (m + 1) : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 2 * (n : ℝ) := by
    push_cast
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm_add : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    calc (m : ℝ) * (n : ℝ) * ((m : ℝ) + 1)
        ≤ (m : ℝ) * (n : ℝ) * (2 * (m : ℝ)) := by gcongr
      _ = 2 * (m : ℝ) ^ 2 * (n : ℝ) := by ring
  have h2 : Real.logb 2 ((m * n * (m + 1) : ℕ) : ℝ) ≤
      Real.logb 2 (2 * (m : ℝ) ^ 2 * (n : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  rw [Real.logb_mul (by positivity) hn_pos.ne', Real.logb_mul (by norm_num) (by positivity),
    Real.logb_self_eq_one (by norm_num), Real.logb_pow] at h2
  push_cast at h1 h2
  unfold oracleQubits
  linarith

/-- Permutation on `OracleBasis m n` that adds `x` into the element register `v` iff `q = j`. -/
def oracleEncodePerm {m n : ℕ} (hn : 0 < n) (j : Fin m) (x : Fin n) :
    Equiv.Perm (OracleBasis m n) where
  toFun p := if p.1 = j then (p.1, finAddPerm hn x.val p.2.1, p.2.2) else p
  invFun p := if p.1 = j then (p.1, (finAddPerm hn x.val).symm p.2.1, p.2.2) else p
  left_inv := fun ⟨q, v, r⟩ => by
    by_cases h : q = j <;> simp [h]
  right_inv := fun ⟨q, v, r⟩ => by
    by_cases h : q = j <;> simp [h]

/-- Permutation on `OracleBasis m n` that increments (`dir = true`) or decrements (`dir = false`)
the counter register `r` modulo `m + 1` iff `q ≤ j` and `v = x`. -/
def oracleCountPerm {m n : ℕ} (j : Fin m) (x : Fin n) (dir : Bool) :
    Equiv.Perm (OracleBasis m n) where
  toFun p :=
    if p.1 ≤ j ∧ p.2.1 = x then
      (p.1, p.2.1,
        if dir then finAddPerm (Nat.succ_pos m) 1 p.2.2
        else (finAddPerm (Nat.succ_pos m) 1).symm p.2.2)
    else p
  invFun p :=
    if p.1 ≤ j ∧ p.2.1 = x then
      (p.1, p.2.1,
        if dir then (finAddPerm (Nat.succ_pos m) 1).symm p.2.2
        else finAddPerm (Nat.succ_pos m) 1 p.2.2)
    else p
  left_inv := fun ⟨q, v, r⟩ => by
    by_cases h : q ≤ j ∧ v = x
    · cases dir <;> simp [h]
    · simp [h]
  right_inv := fun ⟨q, v, r⟩ => by
    by_cases h : q ≤ j ∧ v = x
    · cases dir <;> simp [h]
    · simp [h]

/-- **Algorithm 1 (`main.tex:486-537`)**: 2-pass left-to-right `QuantumStreamUnitary` realizing
the oracle `O` (`dir = true`) or its exact adjoint `O†` (`dir = false`). -/
@[expose] noncomputable def oracleStreamCore (m n : ℕ) (hn : 0 < n) (dir : Bool) :
    QuantumStreamUnitary (Fin n) (OracleBasis m n) where
  passes := 2
  streamLen := m
  qubits := oracleQubits m n
  card_le_two_pow := card_oracleBasis_le m n
  stepUnitary p j x :=
    if p.val = 0 then
      permUnitary ((oracleEncodePerm hn j x).trans (oracleCountPerm j x dir))
    else
      permUnitary (oracleEncodePerm hn j x).symm
  postPass _ := LinearIsometry.id

/-- Two-pass quantum streaming unitary implementing Oracle `O` (Algorithm 1). -/
@[expose] noncomputable def oracleStreamUnitary (m n : ℕ) (hn : 0 < n) :
    QuantumStreamUnitary (Fin n) (OracleBasis m n) :=
  oracleStreamCore m n hn true

/-- Two-pass left-to-right quantum streaming unitary implementing the exact adjoint `O†`. -/
@[expose] noncomputable def oracleStreamAdjointUnitary (m n : ℕ) (hn : 0 < n) :
    QuantumStreamUnitary (Fin n) (OracleBasis m n) :=
  oracleStreamCore m n hn false

/-- Exact action of `oracleStreamCore m n hn dir` on every computational basis state `|q, v, r⟩`. -/
theorem oracleStreamCore_run_ket {m n : ℕ} (hn : 0 < n) (dir : Bool) (A : Fin m → Fin n)
    (q : Fin m) (v : Fin n) (r : Fin (m + 1)) :
    let v' := finAddPerm hn (A q).val v
    let cnt := (Finset.univ.filter fun j : Fin m => q ≤ j ∧ A j = v').card
    (oracleStreamCore m n hn dir).run A (Cslib.Quantum.ket (q, v, r)) =
      Cslib.Quantum.ket (q, v,
        if dir then finAddPerm (Nat.succ_pos m) cnt r
        else (finAddPerm (Nat.succ_pos m) cnt).symm r) := by
  intro v' cnt
  let U := oracleStreamCore m n hn dir
  let A' : Fin U.streamLen → Fin n := A
  let p0 : Fin U.passes := ⟨0, show 0 < U.passes from Nat.zero_lt_two⟩
  let p1 : Fin U.passes := ⟨1, show 1 < U.passes from Nat.one_lt_two⟩
  -- Pass 0 prefix invariant: after processing items `0 .. k - 1`.
  have hpass0 : ∀ (k : ℕ) (hk : k ≤ U.streamLen),
      U.runPassPrefix p0 A' k hk (Cslib.Quantum.ket (q, v, r)) =
      let vCur := if q.val < k then v' else v
      let cCur := (Finset.univ.filter fun j : Fin m => j.val < k ∧ q ≤ j ∧ A j = v').card
      Cslib.Quantum.ket (q, vCur,
        if dir then finAddPerm (Nat.succ_pos m) cCur r
        else (finAddPerm (Nat.succ_pos m) cCur).symm r) := by
    intro k hk
    induction k with
    | zero =>
      rw [U.runPassPrefix_zero]
      have hsymm1 : (1 : Equiv.Perm (Fin (m + 1))).symm r = r := rfl
      simp only [LinearIsometry.id_apply, Nat.not_lt_zero, ↓reduceIte, false_and,
        Finset.filter_false, Finset.card_empty, finAddPerm_zero, Equiv.Perm.one_apply, hsymm1,
        ite_self]
    | succ k ih =>
      have hk_m : k < m := hk
      rw [U.runPassPrefix_succ, LinearIsometry.coe_comp, Function.comp_apply,
        ih (Nat.le_of_succ_le hk)]
      change permUnitary ((oracleEncodePerm hn ⟨k, hk_m⟩ (A ⟨k, hk_m⟩)).trans
        (oracleCountPerm ⟨k, hk_m⟩ (A ⟨k, hk_m⟩) dir)) _ = _
      rw [permUnitary_ket, Equiv.trans_apply]
      set j : Fin m := ⟨k, hk_m⟩
      have hcard_split :
          (Finset.univ.filter fun i : Fin m => i.val < k + 1 ∧ q ≤ i ∧ A i = v').card =
            (Finset.univ.filter fun i : Fin m => i.val < k ∧ q ≤ i ∧ A i = v').card +
              if q ≤ j ∧ A j = v' then 1 else 0 := by
        have hset :
            (Finset.univ.filter fun i : Fin m => i.val < k + 1 ∧ q ≤ i ∧ A i = v') =
              (Finset.univ.filter fun i : Fin m => i.val < k ∧ q ≤ i ∧ A i = v') ∪
                (if q ≤ j ∧ A j = v' then {j} else ∅) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hij : i = j
          · subst hij
            by_cases hcond : q ≤ j ∧ A j = v'
            · simp [hcond, j]
            · simp [hcond, j]
          · have hne : i.val ≠ k := fun h => hij (Fin.ext h)
            split_ifs <;> simp [hij] <;> omega
        have hdisj :
            Disjoint (Finset.univ.filter fun i : Fin m => i.val < k ∧ q ≤ i ∧ A i = v')
              (if q ≤ j ∧ A j = v' then {j} else ∅) := by
          split_ifs
          · simp [j]
          · exact Finset.disjoint_empty_right _
        rw [hset, Finset.card_union_of_disjoint hdisj]
        split_ifs <;> simp
      have hstep_perm : ∀ (c : ℕ),
          (if dir then finAddPerm (Nat.succ_pos m) 1 (finAddPerm (Nat.succ_pos m) c r)
           else (finAddPerm (Nat.succ_pos m) 1).symm ((finAddPerm (Nat.succ_pos m) c).symm r)) =
          (if dir then finAddPerm (Nat.succ_pos m) (c + 1) r
           else (finAddPerm (Nat.succ_pos m) (c + 1)).symm r) := by
        intro c
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have htr := finAddPerm_trans (Nat.succ_pos m) 1 c
          rw [Nat.add_comm 1 c] at htr
          rw [← htr, Equiv.symm_trans_apply]
        · simp only [↓reduceIte]
          rw [← finAddPerm_trans (Nat.succ_pos m) c 1, Equiv.trans_apply]
      rw [hcard_split]
      rcases lt_trichotomy q.val k with hlt | heq | hgt
      · have hqj_ne : q ≠ j := fun h => by have : q.val = k := congrArg Fin.val h; omega
        have hqj_le : q ≤ j := le_of_lt hlt
        have hlt1 : q.val < k + 1 := by omega
        simp only [hlt, ↓reduceIte, hlt1, oracleEncodePerm, Equiv.coe_fn_mk, hqj_ne,
          oracleCountPerm, hqj_le, true_and]
        by_cases hAv : A j = v'
        · rw [hAv]
          simp only [↓reduceIte]
          congr 1; congr 1; congr 1
          cases dir <;> simpa using hstep_perm _
        · have hne' : v' ≠ A j := Ne.symm hAv
          simp [hAv, hne']
      · have hqj : q = j := Fin.ext heq
        have hqj_le : q ≤ j := hqj ▸ le_rfl
        have hlt1 : q.val < k + 1 := by omega
        have hnotlt : ¬ q.val < k := by omega
        simp only [hnotlt, hlt1, ↓reduceIte]
        simp only [oracleEncodePerm, Equiv.coe_fn_mk, hqj, oracleCountPerm, le_rfl, true_and,
          ↓reduceIte]
        have hv_eq : finAddPerm hn (A j).val v = v' := by rw [← hqj]
        rw [hv_eq]
        by_cases hAv : A j = v'
        · rw [hAv]
          simp only [↓reduceIte]
          congr 1; congr 1; congr 1
          cases dir <;> simpa using hstep_perm _
        · have hne' : v' ≠ A j := Ne.symm hAv
          simp [hAv, hne']
      · have hqj_ne : q ≠ j := fun h => by have : q.val = k := congrArg Fin.val h; omega
        have hnotle : ¬ q ≤ j := not_le.mpr hgt
        have hnotlt : ¬ q.val < k := by omega
        have hnotlt1 : ¬ q.val < k + 1 := by omega
        simp [hnotlt, hnotlt1, oracleEncodePerm, hqj_ne, oracleCountPerm, hnotle]
  -- Pass 1 prefix invariant: uncomputes `v'` back to `v` at `j = q`.
  have hpass1 : ∀ (r' : Fin (m + 1)) (k : ℕ) (hk : k ≤ U.streamLen),
      U.runPassPrefix p1 A' k hk (Cslib.Quantum.ket (q, v', r')) =
      Cslib.Quantum.ket (q, if q.val < k then v else v', r') := by
    intro r' k hk
    induction k with
    | zero =>
      rw [U.runPassPrefix_zero]
      simp
    | succ k ih =>
      have hk_m : k < m := hk
      rw [U.runPassPrefix_succ, LinearIsometry.coe_comp, Function.comp_apply,
        ih (Nat.le_of_succ_le hk)]
      change permUnitary (oracleEncodePerm hn ⟨k, hk_m⟩ (A ⟨k, hk_m⟩)).symm _ = _
      rw [permUnitary_ket]
      rcases lt_trichotomy q.val k with hlt | heq | hgt
      · have hne : q ≠ ⟨k, hk_m⟩ := fun h => by have : q.val = k := congrArg Fin.val h; omega
        have hlt1 : q.val < k + 1 := by omega
        simp [hlt, hlt1, oracleEncodePerm, hne]
      · have hqj : q = ⟨k, hk_m⟩ := Fin.ext heq
        have hnotlt : ¬ q.val < k := by omega
        have hlt1 : q.val < k + 1 := by omega
        simp only [hnotlt, hlt1, ↓reduceIte]
        simp only [oracleEncodePerm, Equiv.coe_fn_symm_mk, hqj, ↓reduceIte]
        congr 1; congr 1
        simp only [v', hqj, Equiv.symm_apply_apply]
      · have hne : q ≠ ⟨k, hk_m⟩ := fun h => by have : q.val = k := congrArg Fin.val h; omega
        have hnotlt : ¬ q.val < k := by omega
        have hnotlt1 : ¬ q.val < k + 1 := by omega
        simp [hnotlt, hnotlt1, oracleEncodePerm, hne]
  have hrun : U.run A' (Cslib.Quantum.ket (q, v, r)) =
      U.runPass p1 A' (U.runPass p0 A' (Cslib.Quantum.ket (q, v, r))) := by
    rw [U.run_eq_runPassesPrefix]
    change U.runPassesPrefix A' 2 (show 2 ≤ U.passes from le_rfl) _ = _
    rw [U.runPassesPrefix_succ A' 1 (show 1 + 1 ≤ U.passes from le_rfl),
      U.runPassesPrefix_succ A' 0 (show 0 + 1 ≤ U.passes from (by decide : 0 + 1 ≤ 2)),
      U.runPassesPrefix_zero]
    rfl
  change U.run A' (Cslib.Quantum.ket (q, v, r)) = _
  rw [hrun, U.runPass_eq_postPass_comp, U.runPass_eq_postPass_comp]
  have hpost0 : U.postPass p0 = LinearIsometry.id := rfl
  have hpost1 : U.postPass p1 = LinearIsometry.id := rfl
  rw [hpost0, hpost1]
  simp only [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.id_apply]
  rw [hpass0 U.streamLen le_rfl]
  have hqm : q.val < U.streamLen := q.isLt
  have hfilt : (Finset.univ.filter fun j : Fin m => j.val < U.streamLen ∧ q ≤ j ∧ A j = v') =
      (Finset.univ.filter fun j : Fin m => q ≤ j ∧ A j = v') := by
    ext j; simp [show j.val < U.streamLen from j.isLt]
  simp only [hqm, ↓reduceIte, hfilt]
  rw [hpass1 _ U.streamLen le_rfl]
  simp only [hqm, ↓reduceIte]
  rfl

/-- Exact inversion `O† ∘ O = id` on `EuclideanSpace ℂ (OracleBasis m n)`. -/
theorem oracleStreamAdjoint_comp {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n) :
    ((oracleStreamAdjointUnitary m n hn).run A).comp ((oracleStreamUnitary m n hn).run A) =
      LinearIsometry.id := by
  have hket : ∀ p : OracleBasis m n,
      (oracleStreamAdjointUnitary m n hn).run A
        ((oracleStreamUnitary m n hn).run A (Cslib.Quantum.ket p)) = Cslib.Quantum.ket p := by
    rintro ⟨q, v, r⟩
    dsimp only [oracleStreamUnitary, oracleStreamAdjointUnitary]
    rw [oracleStreamCore_run_ket, oracleStreamCore_run_ket]
    simp
  ext ψ p
  have hdecomp : ψ = ∑ b : OracleBasis m n, ψ.ofLp b • Cslib.Quantum.ket b := by
    ext x
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single x]
    · simp [Cslib.Quantum.ket_apply]
    · intro b _ hb; simp [Cslib.Quantum.ket_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hdecomp]
  simp only [LinearIsometry.coe_comp, Function.comp_apply, map_sum, map_smul, hket]
  rw [← hdecomp]
  rfl

/-- Exact inversion in the opposite order: `O ∘ O† = id`. -/
theorem oracleStream_comp_adjoint {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n) :
    ((oracleStreamUnitary m n hn).run A).comp ((oracleStreamAdjointUnitary m n hn).run A) =
      LinearIsometry.id := by
  have hket : ∀ p : OracleBasis m n,
      (oracleStreamUnitary m n hn).run A
        ((oracleStreamAdjointUnitary m n hn).run A (Cslib.Quantum.ket p)) =
      Cslib.Quantum.ket p := by
    rintro ⟨q, v, r⟩
    dsimp only [oracleStreamUnitary, oracleStreamAdjointUnitary]
    rw [oracleStreamCore_run_ket, oracleStreamCore_run_ket]
    simp
  ext ψ p
  have hdecomp : ψ = ∑ b : OracleBasis m n, ψ.ofLp b • Cslib.Quantum.ket b := by
    ext x
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single x]
    · simp [Cslib.Quantum.ket_apply]
    · intro b _ hb; simp [Cslib.Quantum.ket_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hdecomp]
  simp only [LinearIsometry.coe_comp, Function.comp_apply, map_sum, map_smul, hket]
  rw [← hdecomp]
  rfl

/-- Connection between `suffixCount (List.ofFn A) q` and the filter cardinality counted by `O`. -/
theorem suffixCount_ofFn_eq_card {m : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin m → α) (q : Fin m) :
    suffixCount (List.ofFn A) ⟨q.val, by simp⟩ =
      (Finset.univ.filter fun j : Fin m => q ≤ j ∧ A j = A q).card := by
  rw [suffixCount_eq_drop_count, List.getElem_ofFn]
  have hdrop : (List.ofFn A).drop q.val =
      List.ofFn (fun i : Fin (m - q.val) => A ⟨q.val + i.val, by omega⟩) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [List.getElem_drop, List.getElem_ofFn]
  rw [hdrop, ← card_filter_getElem_eq]
  have hcard1 :
      (Finset.univ.filter fun i : Fin (List.ofFn (fun t : Fin (m - q.val) =>
          A ⟨q.val + t.val, by omega⟩)).length =>
        (List.ofFn (fun t : Fin (m - q.val) => A ⟨q.val + t.val, by omega⟩))[i.val] = A q).card =
      (Finset.univ.filter fun t : Fin (m - q.val) => A ⟨q.val + t.val, by omega⟩ = A q).card := by
    refine Finset.card_bij (fun i _ => ⟨i.val, by simpa using i.isLt⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      have hv := congrArg Fin.val h
      exact Fin.ext hv
    · intro t ht
      refine ⟨⟨t.val, by simp⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn] at ht ⊢
      exact ht
  rw [hcard1]
  refine Finset.card_bij (fun t _ => ⟨q.val + t.val, by omega⟩) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨Nat.le_add_right _ _, ht⟩
  · intro t₁ _ t₂ _ h
    have hv := congrArg Fin.val h
    dsimp only at hv
    ext; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val - q.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : (⟨q.val + (j.val - q.val), by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      rw [this]; exact hj.2
    · ext; dsimp only; omega

/-- The `QuantumQueryOracle` instance realized by Algorithm 1 (`oracleStreamUnitary`) on stream `A`.
Its output register stores `r_q : Fin (m + 1)`, which uniquely encodes `X_q = suffixEstimator m r_q`
(since `suffixEstimator_injOn`). -/
@[expose] noncomputable def oracleOfStream {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n) :
    QuantumQueryOracle m (Fin n) (Fin (m + 1)) where
  val q := streamSuffixEstimator (List.ofFn A) ⟨q.val, by simp⟩
  qubits := oracleQubits m n
  card_le_two_pow := card_oracleBasis_le m n
  ancZero := ⟨0, hn⟩
  valZero := 0
  encodePos q := ⟨suffixCount (List.ofFn A) ⟨q.val, by simp⟩,
    Nat.lt_succ_of_le (by simpa using suffixCount_le_length (List.ofFn A) ⟨q.val, by simp⟩)⟩
  decodeVal r := suffixEstimator m r.val
  decode_encodePos q := by
    simp only [streamSuffixEstimator_eq, List.length_ofFn]
  op := (oracleStreamUnitary m n hn).run A
  op_ket q := by
    have hrun := oracleStreamCore_run_ket hn true A q ⟨0, hn⟩ 0
    simp only [↓reduceIte] at hrun
    change (oracleStreamCore m n hn true).run A (Cslib.Quantum.ket (q, ⟨0, hn⟩, 0)) = _
    rw [hrun]
    congr 1; congr 1; congr 1
    ext
    have hv' : finAddPerm hn (A q).val ⟨0, hn⟩ = A q := by
      ext
      rw [finAddPerm_val]
      simp [Nat.mod_eq_of_lt (A q).isLt]
    rw [hv', ← suffixCount_ofFn_eq_card A q]
    have hlt : suffixCount (List.ofFn A) ⟨q.val, by simp⟩ < m + 1 :=
      Nat.lt_succ_of_le (by simpa using suffixCount_le_length (List.ofFn A) ⟨q.val, by simp⟩)
    rw [finAddPerm_val]
    simp [Nat.mod_eq_of_lt hlt]

theorem oracleOfStream_val {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n) (q : Fin m) :
    (oracleOfStream hn A).val q = streamSuffixEstimator (List.ofFn A) ⟨q.val, by simp⟩ :=
  rfl

theorem oracleOfStream_ancZero {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n) :
    (oracleOfStream hn A).ancZero = ⟨0, hn⟩ :=
  rfl

theorem oracleOfStream_valZero {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n) :
    (oracleOfStream hn A).valZero = 0 :=
  rfl

/-- **Lemma 2 (Oracle `O`, `main.tex:270-272`, Supplemental Note 2 `main.tex:539-544`)**:
for any stream `A : Fin m → Fin n` (`m, n ≥ 1`), the 2-pass quantum streaming unitary
`oracleStreamUnitary` implements the oracle `O |q, 0, 0⟩ = |q, 0, X_q⟩` (`oracleOfStream`)
using at most `2 * log₂ m + log₂ n + 2` qubits and `2` passes over the stream (with exact 2-pass
left-to-right adjoint `oracleStreamAdjointUnitary`). -/
theorem lemma_oracle_construction {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Fin m → Fin n) :
    (oracleStreamUnitary m n hn).passes = 2 ∧
    (oracleStreamAdjointUnitary m n hn).passes = 2 ∧
    ((oracleStreamUnitary m n hn).qubits : ℝ) ≤ 2 * Real.logb 2 m + Real.logb 2 n + 2 ∧
    (∀ q : Fin m,
      (oracleStreamUnitary m n hn).run A
        (Cslib.Quantum.ket (q, (oracleOfStream hn A).ancZero, (oracleOfStream hn A).valZero)) =
      Cslib.Quantum.ket (q, (oracleOfStream hn A).ancZero, (oracleOfStream hn A).encodePos q)) ∧
    ((oracleStreamAdjointUnitary m n hn).run A).comp ((oracleStreamUnitary m n hn).run A) =
      LinearIsometry.id :=
  ⟨rfl, rfl, oracleQubits_le hm hn, (oracleOfStream hn A).op_ket, oracleStreamAdjoint_comp hn A⟩

/-! ### QIPC and Left-to-Right 1-Pass Inverse `QIPC†` (Supplemental Note 3, `main.tex:640-760`) -/

/-- Forward QIPC cyclic-right-shift permutation `π_j` on `Fin m` (`main.tex:716-722`, 0-indexed):
fixes `q < j`, maps `q ↦ q + 1` for `j ≤ q < m - 1`, and maps `m - 1 ↦ j`. -/
def qipcStepPerm {m : ℕ} (j : Fin m) : Equiv.Perm (Fin m) where
  toFun q :=
    if h1 : q.val < j.val then q
    else if h2 : q.val + 1 < m then ⟨q.val + 1, h2⟩
    else j
  invFun q :=
    if h1 : q.val < j.val then q
    else if h2 : q.val = j.val then ⟨m - 1, by omega⟩
    else ⟨q.val - 1, by omega⟩
  left_inv q := by
    ext
    dsimp only
    by_cases h1 : q.val < j.val
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : q.val + 1 < m
      · have hne1 : ¬ (q.val + 1 < j.val) := by omega
        have hne2 : q.val + 1 ≠ j.val := by omega
        simp only [h1, h2, ↓reduceDIte, hne1, hne2]
        omega
      · have hne1 : ¬ (j.val < j.val) := lt_irrefl _
        have hqm : q.val = m - 1 := by omega
        simp only [h1, h2, ↓reduceDIte, hne1]
        exact hqm.symm
  right_inv q := by
    ext
    dsimp only
    by_cases h1 : q.val < j.val
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : q.val = j.val
      · have hne1 : ¬ (m - 1 < j.val) := by omega
        have hne2 : ¬ (m - 1 + 1 < m) := by omega
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        simp only [hne1, hne2, ↓reduceDIte]
      · have hne1 : ¬ (q.val - 1 < j.val) := by omega
        have hlt2 : q.val - 1 + 1 < m := by omega
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        simp only [hne1, hlt2, ↓reduceDIte]
        omega

/-- Cyclic left shift on the subinterval `[a, b]` of `Fin m` (`a ≤ b < m`):
maps `a ↦ b`, `t ↦ t - 1` for `a < t ≤ b`, and fixes all other indices. -/
def cycLeftPerm {m : ℕ} (a b : ℕ) (hab : a ≤ b) (hbm : b < m) : Equiv.Perm (Fin m) where
  toFun q :=
    if h1 : q.val < a ∨ b < q.val then q
    else if h2 : q.val = a then ⟨b, hbm⟩
    else ⟨q.val - 1, by omega⟩
  invFun q :=
    if h1 : q.val < a ∨ b < q.val then q
    else if h2 : q.val = b then ⟨a, by omega⟩
    else ⟨q.val + 1, by omega⟩
  left_inv q := by
    ext
    dsimp only
    by_cases h1 : q.val < a ∨ b < q.val
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : q.val = a
      · have hnot : ¬ (b < a ∨ b < b) := by omega
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        simp only [hnot, ↓reduceDIte]
      · have hnot : ¬ (q.val - 1 < a ∨ b < q.val - 1) := by omega
        have hneb : q.val - 1 ≠ b := by omega
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        simp only [hnot, hneb, ↓reduceDIte]
        omega
  right_inv q := by
    ext
    dsimp only
    by_cases h1 : q.val < a ∨ b < q.val
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : q.val = b
      · have hnot : ¬ (a < a ∨ b < a) := by omega
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        simp only [hnot, ↓reduceDIte]
      · have hnot : ¬ (q.val + 1 < a ∨ b < q.val + 1) := by omega
        have hnea : q.val + 1 ≠ a := by omega
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        simp only [hnot, hnea, ↓reduceDIte]
        omega

/-- Prefix composition of forward QIPC permutations over stream positions `0 .. k - 1`. -/
@[expose] def qipcPrefixPerm {m : ℕ} {α : Type*} [DecidableEq α] (A : Fin m → α) (x : α) :
    (k : ℕ) → k ≤ m → Equiv.Perm (Fin m)
  | 0, _ => 1
  | k + 1, hk =>
      (qipcPrefixPerm A x k (Nat.le_of_succ_le hk)).trans
        (if A ⟨k, hk⟩ = x then qipcStepPerm ⟨k, hk⟩ else 1)

theorem qipcPrefixPerm_zero {m : ℕ} {α : Type*} [DecidableEq α] (A : Fin m → α) (x : α)
    (h0 : 0 ≤ m) : qipcPrefixPerm A x 0 h0 = 1 :=
  rfl

theorem qipcPrefixPerm_succ {m : ℕ} {α : Type*} [DecidableEq α] (A : Fin m → α) (x : α)
    (k : ℕ) (hk : k + 1 ≤ m) :
    qipcPrefixPerm A x (k + 1) hk =
      (qipcPrefixPerm A x k (Nat.le_of_succ_le hk)).trans
        (if A ⟨k, hk⟩ = x then qipcStepPerm ⟨k, hk⟩ else 1) :=
  rfl

/-- The full forward QIPC permutation `F_m` on `Fin m` for stream `A` and excluded element `x`. -/
@[expose] def qipcForwardPerm {m : ℕ} {α : Type*} [DecidableEq α] (A : Fin m → α) (x : α) :
    Equiv.Perm (Fin m) :=
  qipcPrefixPerm A x m le_rfl

/-- Number of occurrences of `x` in `A[0..k-1]`. -/
def prefixCountEq {m : ℕ} {α : Type*} [DecidableEq α] (A : Fin m → α) (x : α) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i = x).card

/-- Number of non-`x` items in `A[0..k-1]`. -/
def prefixCountNe {m : ℕ} {α : Type*} [DecidableEq α] (A : Fin m → α) (x : α) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i ≠ x).card

/-- Prefix count recurrence for `prefixCountEq`. -/
private theorem prefixCountEq_succ {m : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin m → α) (x : α) {k : ℕ} (hk : k < m) :
    prefixCountEq A x (k + 1) = prefixCountEq A x k + if A ⟨k, hk⟩ = x then 1 else 0 := by
  unfold prefixCountEq
  have hset :
      (Finset.univ.filter fun i : Fin m => i.val < k + 1 ∧ A i = x) =
        (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i = x) ∪
          (if A ⟨k, hk⟩ = x then {⟨k, hk⟩} else ∅) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hij : i = ⟨k, hk⟩
    · subst hij
      by_cases hAx : A ⟨k, hk⟩ = x <;> simp [hAx]
    · have hne : i.val ≠ k := fun h => hij (Fin.ext h)
      split_ifs <;> simp [hij] <;> omega
  have hdisj :
      Disjoint (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i = x)
        (if A ⟨k, hk⟩ = x then {⟨k, hk⟩} else ∅) := by
    split_ifs
    · simp
    · exact Finset.disjoint_empty_right _
  rw [hset, Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp

/-- Prefix count recurrence for `prefixCountNe`. -/
private theorem prefixCountNe_succ {m : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin m → α) (x : α) {k : ℕ} (hk : k < m) :
    prefixCountNe A x (k + 1) = prefixCountNe A x k + if A ⟨k, hk⟩ ≠ x then 1 else 0 := by
  unfold prefixCountNe
  have hset :
      (Finset.univ.filter fun i : Fin m => i.val < k + 1 ∧ A i ≠ x) =
        (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i ≠ x) ∪
          (if A ⟨k, hk⟩ ≠ x then {⟨k, hk⟩} else ∅) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hij : i = ⟨k, hk⟩
    · subst hij
      by_cases hAx : A ⟨k, hk⟩ ≠ x <;> simp [hAx]
    · have hne : i.val ≠ k := fun h => hij (Fin.ext h)
      split_ifs <;> simp [hij] <;> omega
  have hdisj :
      Disjoint (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i ≠ x)
        (if A ⟨k, hk⟩ ≠ x then {⟨k, hk⟩} else ∅) := by
    split_ifs
    · simp
    · exact Finset.disjoint_empty_right _
  rw [hset, Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp

/-- **Forward QIPC invariant (Supplemental Note 3, `main.tex:742-753`)**:
after `k` steps of QIPC, `qipcPrefixPerm A x k hk` maps:
- `q < u_k` to a position `< k` with `A p ≠ x` and `prefixCountNe A x p = q`,
- `u_k ≤ q < m - r_k` to `q + r_k`,
- `m - r_k ≤ q` to a position `< k` with `A p = x` and `prefixCountEq A x p = m - 1 - q`. -/
theorem qipcPrefixPerm_spec {m : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin m → α) (x : α) (k : ℕ) (hk : k ≤ m) (q : Fin m) :
    let p := qipcPrefixPerm A x k hk q
    let u := prefixCountNe A x k
    let r := prefixCountEq A x k
    (q.val < u → p.val < k ∧ A p ≠ x ∧ prefixCountNe A x p.val = q.val) ∧
    (u ≤ q.val → q.val < m - r → p.val = q.val + r) ∧
    (m - r ≤ q.val → p.val < k ∧ A p = x ∧ prefixCountEq A x p.val = m - 1 - q.val) := by
  induction k with
  | zero =>
    have hu0 : prefixCountNe A x 0 = 0 := by simp [prefixCountNe]
    have hr0 : prefixCountEq A x 0 = 0 := by simp [prefixCountEq]
    simp only [qipcPrefixPerm, Equiv.Perm.one_apply, hu0, hr0, Nat.not_lt_zero, false_implies,
      Nat.sub_zero, add_zero, true_and]
    exact ⟨fun _ _ => trivial, fun h => absurd h (not_le_of_gt q.isLt)⟩
  | succ k ih =>
    have hk_lt : k < m := hk
    have hsum : prefixCountNe A x k + prefixCountEq A x k = k := by
      have h1 :
          (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i ≠ x).card +
            (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i = x).card =
          (Finset.univ.filter fun i : Fin m => i.val < k).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          exact hi1.2 hi2.2
      have h2 : (Finset.univ.filter fun i : Fin m => i.val < k).card = k := by
        have hbij : (Finset.univ.filter fun i : Fin m => i.val < k) =
            (Finset.univ : Finset (Fin k)).image (fun i => ⟨i.val, lt_trans i.isLt hk_lt⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
        rw [hbij, Finset.card_image_of_injective
          (f := fun i : Fin k => (⟨i.val, lt_trans i.isLt hk_lt⟩ : Fin m)) _
          (fun a b h => Fin.ext (show a.val = b.val from congrArg (Fin.val (n := m)) h))]
        simp
      exact h1.trans h2
    obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.le_of_succ_le hk)
    set p0 := qipcPrefixPerm A x k (Nat.le_of_succ_le hk) q
    set u := prefixCountNe A x k
    set r := prefixCountEq A x k
    have hu_succ := prefixCountNe_succ A x hk_lt
    have hr_succ := prefixCountEq_succ A x hk_lt
    by_cases hAx : A ⟨k, hk_lt⟩ = x
    · have hp_eq : qipcPrefixPerm A x (k + 1) hk q = qipcStepPerm ⟨k, hk_lt⟩ p0 := by
        simp [qipcPrefixPerm, hAx, p0]
      rw [hp_eq]
      have hu1 : prefixCountNe A x (k + 1) = u := by simpa [hAx, u] using hu_succ
      have hr1 : prefixCountEq A x (k + 1) = r + 1 := by simpa [hAx, r] using hr_succ
      rw [hu1, hr1]
      refine ⟨?_, ?_, ?_⟩
      · intro hqu
        obtain ⟨hp_lt, hp_ne, hp_cnt⟩ := ih1 hqu
        have hfix : qipcStepPerm ⟨k, hk_lt⟩ p0 = p0 := by simp [qipcStepPerm, hp_lt]
        rw [hfix]
        exact ⟨Nat.lt_succ_of_lt hp_lt, hp_ne, hp_cnt⟩
      · intro hqu hqmr
        have hp0_val : p0.val = q.val + r := ih2 hqu (by omega)
        have hnotlt : ¬ p0.val < k := by omega
        have hsucc_lt : p0.val + 1 < m := by omega
        have hstep : (qipcStepPerm ⟨k, hk_lt⟩ p0).val = p0.val + 1 := by
          simp [qipcStepPerm, hnotlt, hsucc_lt]
        rw [hstep, hp0_val]; omega
      · intro hqmr
        by_cases hq_eq : q.val = m - 1 - r
        · have hp0_val : p0.val = m - 1 := by
            have := ih2 (by omega) (by omega)
            omega
          have hnotlt : ¬ p0.val < k := by omega
          have hnot_succ : ¬ p0.val + 1 < m := by omega
          have hstep : qipcStepPerm ⟨k, hk_lt⟩ p0 = ⟨k, hk_lt⟩ := by
            simp [qipcStepPerm, hnotlt, hnot_succ]
          rw [hstep]
          refine ⟨Nat.lt_succ_self k, hAx, ?_⟩
          change r = m - 1 - q.val
          omega
        · obtain ⟨hp_lt, hp_eqx, hp_cnt⟩ := ih3 (by omega)
          have hfix : qipcStepPerm ⟨k, hk_lt⟩ p0 = p0 := by simp [qipcStepPerm, hp_lt]
          rw [hfix]
          exact ⟨Nat.lt_succ_of_lt hp_lt, hp_eqx, hp_cnt⟩
    · have hp_eq : qipcPrefixPerm A x (k + 1) hk q = p0 := by
        simp [qipcPrefixPerm, hAx, p0]
      rw [hp_eq]
      have hu1 : prefixCountNe A x (k + 1) = u + 1 := by simpa [hAx, u] using hu_succ
      have hr1 : prefixCountEq A x (k + 1) = r := by simpa [hAx, r] using hr_succ
      rw [hu1, hr1]
      refine ⟨?_, ?_, ?_⟩
      · intro hqu
        by_cases hq_eq : q.val = u
        · have hp0_val : p0.val = k := by
            have := ih2 (by omega) (by omega)
            omega
          have hp0_eq : p0 = ⟨k, hk_lt⟩ := Fin.ext hp0_val
          rw [hp0_eq]
          exact ⟨Nat.lt_succ_self k, hAx, hq_eq.symm⟩
        · obtain ⟨hp_lt, hp_ne, hp_cnt⟩ := ih1 (by omega)
          exact ⟨Nat.lt_succ_of_lt hp_lt, hp_ne, hp_cnt⟩
      · intro hqu hqmr
        exact ih2 (by omega) hqmr
      · intro hqmr
        obtain ⟨hp_lt, hp_eqx, hp_cnt⟩ := ih3 hqmr
        exact ⟨Nat.lt_succ_of_lt hp_lt, hp_eqx, hp_cnt⟩

/-- **Main correctness theorem for QIPC (`main.tex:750-758`)**:
`qipcForwardPerm A x` maps `{q : Fin m | q.val < m - m_x}` onto `{p : Fin m | A p ≠ x}`. -/
theorem qipcForwardPerm_lt_iff {m : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin m → α) (x : α) (q : Fin m) :
    let m_x := (Finset.univ.filter fun j : Fin m => A j = x).card
    A (qipcForwardPerm A x q) ≠ x ↔ q.val < m - m_x := by
  intro m_x
  have hr_eq : prefixCountEq A x m = m_x := by
    unfold prefixCountEq; congr 1; ext i; simp
  have hsum : prefixCountNe A x m + prefixCountEq A x m = m := by
    have h1 :
        (Finset.univ.filter fun i : Fin m => i.val < m ∧ A i ≠ x).card +
          (Finset.univ.filter fun i : Fin m => i.val < m ∧ A i = x).card =
        (Finset.univ.filter fun i : Fin m => i.val < m).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact hi1.2 hi2.2
    simpa [prefixCountNe, prefixCountEq, Fin.is_lt] using h1
  have hu_eq : prefixCountNe A x m = m - m_x := by omega
  obtain ⟨h1, _, h3⟩ := qipcPrefixPerm_spec A x m le_rfl q
  rw [hu_eq] at h1
  rw [hr_eq] at h3
  constructor
  · intro hne
    by_contra hge
    push Not at hge
    exact hne (h3 hge).2.1
  · intro hlt
    exact (h1 hlt).2.1

/-- Explicit characterization of `qipcForwardPerm⁻¹`:
`F_m⁻¹(p) = prefixCountNe A x p` for `A p ≠ x`, and `m - 1 - prefixCountEq A x p` for `A p = x`. -/
theorem qipcForwardPerm_symm_val {m : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin m → α) (x : α) (p : Fin m) :
    ((qipcForwardPerm A x).symm p).val =
      if A p ≠ x then prefixCountNe A x p.val else m - 1 - prefixCountEq A x p.val := by
  set q := (qipcForwardPerm A x).symm p
  have hq : qipcPrefixPerm A x m le_rfl q = p := Equiv.apply_symm_apply _ _
  have hr_eq : prefixCountEq A x m = (Finset.univ.filter fun j : Fin m => A j = x).card := by
    unfold prefixCountEq; congr 1; ext i; simp
  have hsum : prefixCountNe A x m + prefixCountEq A x m = m := by
    have h1 :
        (Finset.univ.filter fun i : Fin m => i.val < m ∧ A i ≠ x).card +
          (Finset.univ.filter fun i : Fin m => i.val < m ∧ A i = x).card =
        (Finset.univ.filter fun i : Fin m => i.val < m).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact hi1.2 hi2.2
    simpa [prefixCountNe, prefixCountEq, Fin.is_lt] using h1
  have hu_eq : prefixCountNe A x m = m - prefixCountEq A x m := by omega
  obtain ⟨h1, _, h3⟩ := qipcPrefixPerm_spec A x m le_rfl q
  rw [hq] at h1 h3
  by_cases hne : A p ≠ x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
    have hlt : q.val < prefixCountNe A x m := by
      by_contra hge; push Not at hge
      exact hne (h3 (by omega)).2.1
    exact (h1 hlt).2.2.symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    have hge : m - prefixCountEq A x m ≤ q.val := by
      by_contra hlt; push Not at hlt
      exact hne (h1 (by omega)).2.1
    have hc := (h3 hge).2.2
    have hltm : q.val < m := q.isLt
    omega

/-- One-pass left-to-right inverse step permutation on `Fin m × Fin (m + 1)`:
when item `x` arrives at `j`, conditioned on `R ≤ j`, applies `cycLeftPerm (j - R) (m - 1 - R)`
to register `I` and increments register `R` modulo `m + 1`. -/
def qipcInvStepPerm {m : ℕ} (j : Fin m) : Equiv.Perm (Fin m × Fin (m + 1)) :=
  let shiftPerm : Equiv.Perm (Fin m × Fin (m + 1)) :=
    { toFun := fun p =>
        if h : p.2.val ≤ j.val then
          (cycLeftPerm (j.val - p.2.val) (m - 1 - p.2.val) (by omega) (by omega) p.1, p.2)
        else p
      invFun := fun p =>
        if h : p.2.val ≤ j.val then
          ((cycLeftPerm (j.val - p.2.val) (m - 1 - p.2.val) (by omega) (by omega)).symm p.1, p.2)
        else p
      left_inv := fun p => by by_cases h : p.2.val ≤ j.val <;> simp [h]
      right_inv := fun p => by by_cases h : p.2.val ≤ j.val <;> simp [h] }
  let incPerm : Equiv.Perm (Fin m × Fin (m + 1)) :=
    { toFun := fun p => (p.1, finAddPerm (Nat.succ_pos m) 1 p.2)
      invFun := fun p => (p.1, (finAddPerm (Nat.succ_pos m) 1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  shiftPerm.trans incPerm

/-- Prefix composition of `qipcInvStepPerm` over positions `0 .. k - 1`. -/
@[expose] def qipcInvPrefixPerm {m : ℕ} {α : Type*} [DecidableEq α] (A : Fin m → α) (x : α) :
    (k : ℕ) → k ≤ m → Equiv.Perm (Fin m × Fin (m + 1))
  | 0, _ => 1
  | k + 1, hk =>
      (qipcInvPrefixPerm A x k (Nat.le_of_succ_le hk)).trans
        (if A ⟨k, hk⟩ = x then qipcInvStepPerm ⟨k, hk⟩ else 1)

theorem qipcInvPrefixPerm_zero {m : ℕ} {α : Type*} [DecidableEq α] (A : Fin m → α) (x : α)
    (h0 : 0 ≤ m) : qipcInvPrefixPerm A x 0 h0 = 1 :=
  rfl

theorem qipcInvPrefixPerm_succ {m : ℕ} {α : Type*} [DecidableEq α] (A : Fin m → α) (x : α)
    (k : ℕ) (hk : k + 1 ≤ m) :
    qipcInvPrefixPerm A x (k + 1) hk =
      (qipcInvPrefixPerm A x k (Nat.le_of_succ_le hk)).trans
        (if A ⟨k, hk⟩ = x then qipcInvStepPerm ⟨k, hk⟩ else 1) :=
  rfl

/-- **Left-to-right 1-pass inverse QIPC invariant**:
starting from `(p, 0)`, after processing `A[0..k-1]`, register `R` holds `prefixCountEq A x k`
and register `I` holds:
- `prefixCountNe A x p` if `p < k ∧ A p ≠ x`,
- `m - 1 - prefixCountEq A x p` if `p < k ∧ A p = x`,
- `p - prefixCountEq A x k` if `k ≤ p`. -/
theorem qipcInvPrefixPerm_spec {m : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin m → α) (x : α) (k : ℕ) (hk : k ≤ m) (p : Fin m) :
    let res := qipcInvPrefixPerm A x k hk (p, 0)
    res.2.val = prefixCountEq A x k ∧
    res.1.val =
      if p.val < k then
        if A p ≠ x then prefixCountNe A x p.val else m - 1 - prefixCountEq A x p.val
      else p.val - prefixCountEq A x k := by
  induction k with
  | zero =>
    simp [qipcInvPrefixPerm, prefixCountEq]
  | succ k ih =>
    have hk_lt : k < m := hk
    obtain ⟨ihR, ihI⟩ := ih (Nat.le_of_succ_le hk)
    set res0 := qipcInvPrefixPerm A x k (Nat.le_of_succ_le hk) (p, 0)
    set r := prefixCountEq A x k
    set u := prefixCountNe A x k
    have hsum : u + r = k := by
      have h1 :
          (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i ≠ x).card +
            (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i = x).card =
          (Finset.univ.filter fun i : Fin m => i.val < k).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          exact hi1.2 hi2.2
      have h2 : (Finset.univ.filter fun i : Fin m => i.val < k).card = k := by
        have hbij : (Finset.univ.filter fun i : Fin m => i.val < k) =
            (Finset.univ : Finset (Fin k)).image (fun i => ⟨i.val, lt_trans i.isLt hk_lt⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
        rw [hbij, Finset.card_image_of_injective
          (f := fun i : Fin k => (⟨i.val, lt_trans i.isLt hk_lt⟩ : Fin m)) _
          (fun a b h => Fin.ext (show a.val = b.val from congrArg (Fin.val (n := m)) h))]
        simp
      exact h1.trans h2
    have hr_succ := prefixCountEq_succ A x hk_lt
    by_cases hAx : A ⟨k, hk_lt⟩ = x
    · have hstep : qipcInvPrefixPerm A x (k + 1) hk (p, 0) = qipcInvStepPerm ⟨k, hk_lt⟩ res0 := by
        simp [qipcInvPrefixPerm, hAx, res0]
      rw [hstep]
      have hr1 : prefixCountEq A x (k + 1) = r + 1 := by simpa [hAx, r] using hr_succ
      rw [hr1]
      have hr_le : r ≤ k := by omega
      have hR_next : (qipcInvStepPerm ⟨k, hk_lt⟩ res0).2.val = r + 1 := by
        simp only [qipcInvStepPerm, Equiv.trans_apply, Equiv.coe_fn_mk, finAddPerm_val, ihR,
          hr_le, ↓reduceDIte]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨hR_next, ?_⟩
      have hI_next : (qipcInvStepPerm ⟨k, hk_lt⟩ res0).1.val =
          (cycLeftPerm (k - r) (m - 1 - r) (by omega) (by omega) res0.1).val := by
        simp only [qipcInvStepPerm, Equiv.trans_apply, Equiv.coe_fn_mk, ihR, hr_le, ↓reduceDIte]
      rw [hI_next]
      rcases lt_trichotomy p.val k with hlt | heq | hgt
      · have hlt1 : p.val < k + 1 := by omega
        simp only [hlt, ↓reduceIte] at ihI
        simp only [hlt1, ↓reduceIte]
        by_cases hAp : A p ≠ x
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hAp)] at ihI ⊢
          have hcnt_lt : prefixCountNe A x p.val < u := by
            unfold prefixCountNe
            have hsub : (Finset.univ.filter fun i : Fin m => i.val < p.val ∧ A i ≠ x) ⊂
                (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i ≠ x) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨p, by simp [hlt, hAp], by simp⟩
              · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact ⟨lt_trans hi.1 hlt, hi.2⟩
            exact Finset.card_lt_card hsub
          have hout : res0.1.val < k - r ∨ m - 1 - r < res0.1.val := Or.inl (by omega)
          change (if h : res0.1.val < k - r ∨ m - 1 - r < res0.1.val then res0.1 else _).val = _
          simp only [hout, ↓reduceDIte]
          exact ihI
        · push Not at hAp
          simp only [hAp, ne_eq, not_true_eq_false, ↓reduceIte] at ihI ⊢
          have hcnt_lt : prefixCountEq A x p.val < r := by
            unfold prefixCountEq
            have hsub : (Finset.univ.filter fun i : Fin m => i.val < p.val ∧ A i = x) ⊂
                (Finset.univ.filter fun i : Fin m => i.val < k ∧ A i = x) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨p, by simp [hlt, hAp], by simp⟩
              · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact ⟨lt_trans hi.1 hlt, hi.2⟩
            exact Finset.card_lt_card hsub
          have hout : res0.1.val < k - r ∨ m - 1 - r < res0.1.val := Or.inr (by omega)
          change (if h : res0.1.val < k - r ∨ m - 1 - r < res0.1.val then res0.1 else _).val = _
          simp only [hout, ↓reduceDIte]
          exact ihI
      · have hpk : p = ⟨k, hk_lt⟩ := Fin.ext heq
        have hnotlt : ¬ p.val < k := by omega
        have hlt1 : p.val < k + 1 := by omega
        simp only [hnotlt, ↓reduceIte] at ihI
        have hAp : A p = x := hpk ▸ hAx
        simp only [hlt1, hAp, ne_eq, not_true_eq_false, ↓reduceIte]
        have hval_eq : res0.1.val = k - r := by omega
        have hnotout : ¬ (res0.1.val < k - r ∨ m - 1 - r < res0.1.val) := by omega
        change (if h1 : res0.1.val < k - r ∨ m - 1 - r < res0.1.val then res0.1
          else if h2 : res0.1.val = k - r then ⟨m - 1 - r, by omega⟩
          else ⟨res0.1.val - 1, by omega⟩).val = _
        simp only [hnotout, ↓reduceDIte]
        simp only [hval_eq, ↓reduceDIte]
        rw [heq]
      · have hnotlt : ¬ p.val < k := by omega
        have hnotlt1 : ¬ p.val < k + 1 := by omega
        simp only [hnotlt, ↓reduceIte] at ihI
        simp only [hnotlt1, ↓reduceIte]
        have hnotout : ¬ (res0.1.val < k - r ∨ m - 1 - r < res0.1.val) := by omega
        have hne_a : res0.1.val ≠ k - r := by omega
        change (if h1 : res0.1.val < k - r ∨ m - 1 - r < res0.1.val then res0.1
          else if h2 : res0.1.val = k - r then ⟨m - 1 - r, by omega⟩
          else ⟨res0.1.val - 1, by omega⟩).val = _
        simp only [hnotout, ↓reduceDIte]
        simp only [hne_a, ↓reduceDIte]
        omega
    · have hstep : qipcInvPrefixPerm A x (k + 1) hk (p, 0) = res0 := by
        simp [qipcInvPrefixPerm, hAx, res0]
      rw [hstep]
      have hr1 : prefixCountEq A x (k + 1) = r := by simpa [hAx, r] using hr_succ
      rw [hr1]
      refine ⟨ihR, ?_⟩
      rcases lt_trichotomy p.val k with hlt | heq | hgt
      · have hlt1 : p.val < k + 1 := by omega
        simpa [hlt, hlt1] using ihI
      · have hpk : p = ⟨k, hk_lt⟩ := Fin.ext heq
        have hnotlt : ¬ p.val < k := by omega
        have hlt1 : p.val < k + 1 := by omega
        have hAp : A p ≠ x := hpk ▸ hAx
        simp only [hnotlt, ↓reduceIte] at ihI
        simp only [hlt1, ↓reduceIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hAp)]
        have hu_p : prefixCountNe A x p.val = u := by rw [heq]
        rw [ihI, hu_p]
        omega
      · have hnotlt : ¬ p.val < k := by omega
        have hnotlt1 : ¬ p.val < k + 1 := by omega
        simpa [hnotlt, hnotlt1] using ihI

/-- At `k = m`, subtracting `m_x` from `R` gives `(qipcForwardPerm A x)⁻¹(p)` with `R = 0`! -/
theorem qipcInvPrefixPerm_full {m : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin m → α) (x : α) (p : Fin m) :
    let res := qipcInvPrefixPerm A x m le_rfl (p, 0)
    let m_x := (Finset.univ.filter fun j : Fin m => A j = x).card
    res.1 = (qipcForwardPerm A x).symm p ∧
    (finAddPerm (Nat.succ_pos m) m_x).symm res.2 = 0 := by
  intro res m_x
  obtain ⟨hR, hI⟩ := qipcInvPrefixPerm_spec A x m le_rfl p
  have hr_eq : prefixCountEq A x m = m_x := by
    unfold prefixCountEq; congr 1; ext i; simp
  refine ⟨Fin.ext ?_, ?_⟩
  · rw [qipcForwardPerm_symm_val]
    simpa [p.isLt] using hI
  · have hres2 : res.2 = finAddPerm (Nat.succ_pos m) m_x 0 := by
      ext
      rw [hR, hr_eq, finAddPerm_val, Fin.val_zero, zero_add]
      have hle : m_x ≤ m := by
        simpa [m_x] using (Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => A j = x))
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hres2, Equiv.symm_apply_apply]

end Papers.arxiv_2604_18014
