module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.Monomials
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Naive Constructions for General Boolean Oracles (`arXiv:2607.28402`, §4.1)

This module proves the Section 4.1 general Boolean oracle constructions over `nctGateSet`:

* `lem_general_from_monomial` (`lem:general_from_monomial`, `main.tex:262-267`): computing any
  Boolean function from all `2^n` monomials in `O(2^n)` size, `O(n)` depth, and `0` ancilla.
* `thm_general_naive_rich` (`thm:general_naive_rich`, `main.tex:269-274`): `O(2^n)` size and
  `O(n)` depth with `2^n` clean ancillas.
* `thm_general_naive_limited` (`thm:general_naive_limited`, `main.tex:277-298`): `O(2^n)` size
  and depth with `n` clean ancillas.
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private theorem fin_ne_go {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

/-! ### Computing `f` from all `2^n` monomials (`lem:general_from_monomial`, `main.tex:262-267`) -/

/-- Circuit on `2^n + 1` qubits computing `t ← t ⊕ f(x)` from the `2^n` monomial wires `0 .. 2^n-1`
into target wire `2^n` with `0` ancilla, size `≤ 2 * 2^n`, depth `≤ 2 * n + 1`. -/
noncomputable def fromMonomialCircuit {n : ℕ} (f : (Fin n → Bool) → Bool) : Circuit (2 ^ n + 1) :=
  let active : List (Fin (2 ^ n)) := (List.finRange (2 ^ n)).filter fun m => anfCoeffBit f m
  let k := active.length
  let e : Fin (k + 1) ↪ Fin (2 ^ n + 1) :=
    finEmb (fun i =>
      if h : i.val < k then ⟨(active.get ⟨i.val, h⟩).val, by omega⟩
      else ⟨2 ^ n, by omega⟩) (by
      intro a b hab
      have hnd : active.Nodup := (List.nodup_finRange (2 ^ n)).filter _
      by_cases ha : a.val < k <;> by_cases hb : b.val < k <;>
        simp only [ha, hb, ↓reduceDIte] at hab
      · have hv := congrArg Fin.val hab; dsimp at hv
        have hidx : (⟨a.val, ha⟩ : Fin k) = ⟨b.val, hb⟩ :=
          (List.nodup_iff_injective_get.mp hnd) (Fin.ext hv)
        have hv2 := congrArg Fin.val hidx; dsimp at hv2
        exact Fin.ext hv2
      · have hv := congrArg Fin.val hab; dsimp at hv
        have := (active.get ⟨a.val, ha⟩).isLt; omega
      · have hv := congrArg Fin.val hab; dsimp at hv
        have := (active.get ⟨b.val, hb⟩).isLt; omega
      · exact Fin.ext (by have := a.isLt; have := b.isLt; omega))
  Circuit.mapWires e (faninCircuit k)

/-- `fromMonomialCircuit f` uses only gates from `nctGateSet`. -/
theorem isOver_fromMonomialCircuit {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Circuit.IsOver nctGateSet (fromMonomialCircuit f) := by
  unfold fromMonomialCircuit; exact isOver_mapWires _ (isOver_faninCircuit _)

/-- Size and depth bounds for `fromMonomialCircuit f`. -/
theorem fromMonomialCircuit_resources {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (fromMonomialCircuit f).length ≤ 2 * 2 ^ n ∧
    circuitDepth (fromMonomialCircuit f) ≤ 2 * n + 1 := by
  unfold fromMonomialCircuit
  dsimp only
  let active : List (Fin (2 ^ n)) := (List.finRange (2 ^ n)).filter fun m => anfCoeffBit f m
  have hk_le : active.length ≤ 2 ^ n :=
    (List.length_filter_le _ _).trans (by simp)
  constructor
  · have h := (faninCircuit_resources active.length).1
    simp only [Circuit.mapWires, List.length_map]
    exact h.trans (by omega)
  · rw [circuitDepth_mapWires]
    have h := (faninCircuit_resources active.length).2
    have hclog : Nat.clog 2 active.length ≤ n :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr hk_le
    exact h.trans (by omega)

/-- Classical action of `fromMonomialCircuit f`:
when wires `0 .. 2^n - 1` hold the monomials `monomialBit n x m`, toggles wire `2^n` by `f x`
and leaves wires `0 .. 2^n - 1` untouched. -/
theorem eval_fromMonomialCircuit {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (w : Fin (2 ^ n + 1) → Bool)
    (hw : ∀ m : Fin (2 ^ n), w ⟨m.val, by omega⟩ = monomialBit n x m.val) :
    Circuit.eval (fromMonomialCircuit f) (ket w) =
      ket (Function.update w ⟨2 ^ n, by omega⟩ (xor (w ⟨2 ^ n, by omega⟩) (f x))) := by
  unfold fromMonomialCircuit
  dsimp only
  let active : List (Fin (2 ^ n)) := (List.finRange (2 ^ n)).filter fun m => anfCoeffBit f m
  let k := active.length
  let e : Fin (k + 1) ↪ Fin (2 ^ n + 1) :=
    finEmb (fun i =>
      if h : i.val < k then ⟨(active.get ⟨i.val, h⟩).val, by omega⟩
      else ⟨2 ^ n, by omega⟩) (by
      intro a b hab
      have hnd : active.Nodup := (List.nodup_finRange (2 ^ n)).filter _
      by_cases ha : a.val < k <;> by_cases hb : b.val < k <;>
        simp only [ha, hb, ↓reduceDIte] at hab
      · have hv := congrArg Fin.val hab; dsimp at hv
        have hidx : (⟨a.val, ha⟩ : Fin k) = ⟨b.val, hb⟩ :=
          (List.nodup_iff_injective_get.mp hnd) (Fin.ext hv)
        have hv2 := congrArg Fin.val hidx; dsimp at hv2
        exact Fin.ext hv2
      · have hv := congrArg Fin.val hab; dsimp at hv
        have := (active.get ⟨a.val, ha⟩).isLt; omega
      · have hv := congrArg Fin.val hab; dsimp at hv
        have := (active.get ⟨b.val, hb⟩).isLt; omega
      · exact Fin.ext (by have := a.isLt; have := b.isLt; omega))
  rw [(computesClassical_mapWires e (computesClassical_faninCircuit k)).eval w]
  congr 1; funext q
  have helast : e ⟨k, by omega⟩ = ⟨2 ^ n, by omega⟩ := by
    ext; dsimp only [e]; rw [finEmb_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
  by_cases hq : q = ⟨2 ^ n, by omega⟩
  · subst hq
    rw [← helast, glue_apply_emb, Function.update_self, Function.update_self]
    simp only [Function.comp_apply, helast]
    congr 1
    rw [eq_general_polynomial f x]
    apply boolZ2_injective
    rw [boolZ2_finXor, boolZ2_finXor]
    have hnd : active.Nodup := (List.nodup_finRange (2 ^ n)).filter _
    have hsum_get : (∑ i : Fin k, boolZ2 (w (e ⟨i.val, by omega⟩))) =
        ∑ m ∈ active.toFinset, boolZ2 (monomialBit n x m.val) := by
      have hbij : Finset.sum (Finset.univ : Finset (Fin k))
            (fun i => boolZ2 (w (e ⟨i.val, by omega⟩))) =
          Finset.sum active.toFinset (fun m => boolZ2 (monomialBit n x m.val)) := by
        refine Finset.sum_bij (fun i _ => active.get i) ?_ ?_ ?_ ?_
        · intro i _; exact List.mem_toFinset.mpr (List.get_mem active i)
        · intro i₁ _ i₂ _ h; exact (List.nodup_iff_injective_get.mp hnd) h
        · intro m hm
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hm)
          exact ⟨i, Finset.mem_univ _, rfl⟩
        · intro i _
          have hei : e ⟨i.val, by omega⟩ = ⟨(active.get i).val, by omega⟩ := by
            ext; dsimp only [e]; rw [finEmb_apply]
            dsimp; split_ifs <;> first | rfl | (dsimp; omega)
          rw [hei, hw]
      exact hbij
    rw [hsum_get]
    have hact : active.toFinset =
        Finset.univ.filter (fun m : Fin (2 ^ n) => anfCoeffBit f m = true) := by
      ext m; simp [active]
    rw [hact, Finset.sum_filter]
    have h0 : boolZ2 false = 0 := by simpa using boolZ2_finXor (N := 0) Fin.elim0
    refine Finset.sum_congr rfl fun m _ => ?_
    cases anfCoeffBit f m <;> simp [h0]
  · rw [Function.update_of_ne hq]
    by_cases hmem : ∃ i, e i = q
    · rcases hmem with ⟨i, rfl⟩
      have hne : i ≠ ⟨k, by omega⟩ := fun h => hq (by rw [h, helast])
      rw [glue_apply_emb, Function.update_of_ne hne]; rfl
    · push Not at hmem; exact glue_of_not e _ w hmem

/-- **Lemma (`lem:general_from_monomial`, `main.tex:262-267`)**:
Given all `2^n` monomials `π_S(x)`, any Boolean function `f : (Fin n → Bool) → Bool` can be
computed in `O(2^n)` size, `O(n)` depth, and `0` ancilla. -/
theorem lem_general_from_monomial :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ f : (Fin n → Bool) → Bool,
        ∃ C : Circuit (2 ^ n + 1),
          Circuit.IsOver nctGateSet C ∧
          (∀ (x : Fin n → Bool) (w : Fin (2 ^ n + 1) → Bool),
            (∀ m : Fin (2 ^ n), w ⟨m.val, by omega⟩ = monomialBit n x m.val) →
            Circuit.eval C (ket w) =
              ket (Function.update w ⟨2 ^ n, by omega⟩ (xor (w ⟨2 ^ n, by omega⟩) (f x)))) ∧
          (C.length : ℝ) ≤ C_s * (2 : ℝ) ^ n ∧
          (circuitDepth C : ℝ) ≤ C_d * n := by
  refine ⟨2, 3, by norm_num, by norm_num, fun n hn f => ?_⟩
  refine ⟨fromMonomialCircuit f, isOver_fromMonomialCircuit f, eval_fromMonomialCircuit f, ?_, ?_⟩
  · exact_mod_cast (fromMonomialCircuit_resources f).1
  · have h : (circuitDepth (fromMonomialCircuit f) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      exact_mod_cast (fromMonomialCircuit_resources f).2
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

/-! ### Naive rich-ancilla oracle (`thm:general_naive_rich`, `main.tex:269-274`) -/

/-- **Theorem (`thm:general_naive_rich`, `main.tex:269-274`)**:
Any Boolean function `f : (Fin n → Bool) → Bool` can be implemented over `nctGateSet` in `O(2^n)`
size and `O(n)` depth, with `2^n` clean ancillas. -/
theorem thm_general_naive_rich :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ f : (Fin n → Bool) → Bool,
        ∃ C : Circuit (n + 1 + 2 ^ n),
          Circuit.IsOver nctGateSet C ∧
          ImplementsBooleanOracle (fun x (_ : Fin 1) => f x) C ∧
          (C.length : ℝ) ≤ C_s * (2 : ℝ) ^ n ∧
          (circuitDepth C : ℝ) ≤ C_d * n := by
  refine ⟨12, 24, by norm_num, by norm_num, fun n hn f => ?_⟩
  let n' := n - 1
  have hn_eq : n = n' + 1 := by omega
  have h2n : 2 ^ n = 2 ^ n' + 2 ^ n' := by rw [hn_eq]; ring
  have h2n'_pos : 1 ≤ 2 ^ n' := Nat.one_le_two_pow
  let g₀ : (Fin n' → Bool) → Bool := fun y =>
    f (fun i => if hi : i.val < n' then y ⟨i.val, hi⟩ else false)
  let g₁ : (Fin n' → Bool) → Bool := fun y =>
    xor (g₀ y) (f (fun i => if hi : i.val < n' then y ⟨i.val, hi⟩ else true))
  have hf_split : ∀ x : Fin n → Bool,
      f x = xor (g₀ (fun i : Fin n' => x ⟨i.val, by omega⟩))
        (x ⟨n', by omega⟩ && g₁ (fun i : Fin n' => x ⟨i.val, by omega⟩)) := by
    intro x
    have hfalse : g₀ (fun i : Fin n' => x ⟨i.val, by omega⟩) =
        f (Function.update x ⟨n', by omega⟩ false) := by
      dsimp only [g₀]; congr 1; funext i
      by_cases hi : i.val < n'
      · have hne : i ≠ ⟨n', by omega⟩ := fin_ne_go (by dsimp; omega)
        simp [hi, Function.update_of_ne hne]
      · have heq : i = ⟨n', by omega⟩ := Fin.ext (by dsimp; omega)
        rw [dite_eq_right hi, heq, Function.update_self]
    have htrue : f (fun i => if hi : i.val < n' then x ⟨i.val, by omega⟩ else true) =
        f (Function.update x ⟨n', by omega⟩ true) := by
      congr 1; funext i
      by_cases hi : i.val < n'
      · have hne : i ≠ ⟨n', by omega⟩ := fin_ne_go (by dsimp; omega)
        simp [hi, Function.update_of_ne hne]
      · have heq : i = ⟨n', by omega⟩ := Fin.ext (by dsimp; omega)
        rw [dite_eq_right hi, heq, Function.update_self]
    cases hx : x ⟨n', by omega⟩
    · have hupd : Function.update x ⟨n', by omega⟩ false = x := by
        rw [← hx]; exact Function.update_eq_self _ _
      simp [hfalse, hupd]
    · have hupd : Function.update x ⟨n', by omega⟩ true = x := by
        rw [← hx]; exact Function.update_eq_self _ _
      simp only [g₁, Bool.true_and, htrue, hupd]
      cases g₀ (fun i : Fin n' => x ⟨i.val, by omega⟩) <;> cases f x <;> rfl
  let N := n + 1 + 2 ^ n
  let eMon : Fin (n' + 2 ^ n' + (2 ^ n' - 1)) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < n' then ⟨i.val, by omega⟩
      else ⟨n + 1 + (i.val - n'), by have := i.isLt; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let eG0 : Fin (2 ^ n' + 1) ↪ Fin N :=
    finEmb (fun i => if h : i.val < 2 ^ n' then ⟨n + 1 + i.val, by omega⟩ else ⟨n, by omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let eG1 : Fin (2 ^ n' + 1) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < 2 ^ n' then ⟨n + 1 + i.val, by omega⟩ else ⟨n + 2 ^ n, by omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let Cmon := Circuit.mapWires eMon (monomialCircuit n')
  let Cg0 := Circuit.mapWires eG0 (fromMonomialCircuit g₀)
  let Cg1 := Circuit.mapWires eG1 (fromMonomialCircuit g₁)
  let Ctof : Circuit N :=
    [toffoliGate ⟨n', by omega⟩ ⟨n + 2 ^ n, by omega⟩ ⟨n, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  let C := Cmon ++ Cg0 ++ Cg1 ++ Ctof ++ Cg1 ++ Cmon.reverse
  have hOverMon : Circuit.IsOver nctGateSet Cmon :=
    isOver_mapWires eMon (isOver_monomialCircuit n')
  have hOverG0 : Circuit.IsOver nctGateSet Cg0 :=
    isOver_mapWires eG0 (isOver_fromMonomialCircuit g₀)
  have hOverG1 : Circuit.IsOver nctGateSet Cg1 :=
    isOver_mapWires eG1 (isOver_fromMonomialCircuit g₁)
  have hOverTof : Circuit.IsOver nctGateSet Ctof := isOver_toffoliGate _ _ _ _ _ _
  refine ⟨C, isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_append hOverMon hOverG0) hOverG1) hOverTof) hOverG1) (isOver_reverse hOverMon),
    ?_, ?_, ?_⟩
  · rw [implementsBooleanOracle_iff]
    intro x y
    let w0 := padZero (n + 1) (2 ^ n) (Fin.append x y)
    let xPref : Fin n' → Bool := fun i => x ⟨i.val, by omega⟩
    let w1 : Fin N → Bool := fun q =>
      if q.val < n + 1 then w0 q
      else if q.val < n + 1 + 2 ^ n' then monomialBit n' xPref (q.val - (n + 1))
      else false
    have hMonEval : ∀ (y' : Fin 1 → Bool),
        Circuit.eval Cmon (ket (padZero (n + 1) (2 ^ n) (Fin.append x y'))) =
          ket (fun q =>
            if q.val < n + 1 then padZero (n + 1) (2 ^ n) (Fin.append x y') q
            else if q.val < n + 1 + 2 ^ n' then monomialBit n' xPref (q.val - (n + 1))
            else false) := by
      intro y'
      let wInit := padZero (n + 1) (2 ^ n) (Fin.append x y')
      have hsub := eval_monomialCircuit n' (wInit ∘ eMon)
        (fun m => by
          have he : eMon ⟨n' + m.val, by omega⟩ = ⟨n + 1 + m.val, by omega⟩ := by
            ext; dsimp only [eMon]; rw [finEmb_apply]
            dsimp; split_ifs <;> (dsimp; omega)
          simp only [Function.comp_apply, he, wInit]
          exact padZero_append_anc x y' ⟨m.val, by omega⟩)
        (fun a => by
          have he : eMon ⟨n' + 2 ^ n' + a.val, by have := a.isLt; omega⟩ =
              ⟨n + 1 + 2 ^ n' + a.val, by have := a.isLt; omega⟩ := by
            ext; dsimp only [eMon]; rw [finEmb_apply]
            dsimp; split_ifs <;> (dsimp; omega)
          simp only [Function.comp_apply, he, wInit]
          have := padZero_append_anc x y' (m := 2 ^ n) ⟨2 ^ n' + a.val, by have := a.isLt; omega⟩
          convert this using 2; ext; dsimp; omega)
      rw [eval_mapWires_ket eMon (monomialCircuit n') wInit _ hsub]
      congr 1; funext q
      by_cases h1 : q.val < n'
      · have hqe : q = eMon ⟨q.val, by omega⟩ := by
          ext; dsimp only [eMon]; rw [finEmb_apply]
          dsimp; rw [dite_eq_left h1]
        have hlt : q.val < n + 1 := by omega
        rw [ite_eq_left hlt, hqe, glue_apply_emb, dite_eq_left h1]; rfl
      · by_cases h2 : q.val < n + 1
        · have hnot : ∀ i, eMon i ≠ q := fun i hi => by
            have hv := congrArg Fin.val hi
            dsimp only [eMon] at hv; rw [finEmb_apply] at hv
            split_ifs at hv <;> (dsimp at hv; omega)
          rw [glue_of_not eMon _ wInit hnot, ite_eq_left h2]
        · by_cases h3 : q.val < n + 1 + 2 ^ n'
          · have hqe : q = eMon ⟨n' + (q.val - (n + 1)), by omega⟩ := by
              ext; dsimp only [eMon]; rw [finEmb_apply]
              dsimp; split_ifs <;> (dsimp; omega)
            rw [ite_eq_right h2, ite_eq_left h3]
            conv_lhs => rw [hqe]; rw [glue_apply_emb]
            rw [dite_eq_right (show ¬ (n' + (q.val - (n + 1)) < n') by omega)]
            rw [ite_eq_left (show n' + (q.val - (n + 1)) < n' + 2 ^ n' by omega)]
            congr 1
            · funext i
              have hei : eMon ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
                ext; dsimp only [eMon]; rw [finEmb_apply]
                dsimp; split_ifs <;> first | rfl | (dsimp; omega)
              simp only [Function.comp_apply, hei, wInit, xPref]
              exact padZero_append_in x y' ⟨i.val, by omega⟩
            · dsimp; omega
          · by_cases h4 : q.val < n + 2 ^ n
            · have hqe : q = eMon ⟨n' + (q.val - (n + 1)), by omega⟩ := by
                ext; dsimp only [eMon]; rw [finEmb_apply]
                dsimp; split_ifs <;> (dsimp; omega)
              rw [ite_eq_right h2, ite_eq_right h3, hqe, glue_apply_emb]
              rw [dite_eq_right (show ¬ (n' + (q.val - (n + 1)) < n') by omega)]
              rw [ite_eq_right (show ¬ (n' + (q.val - (n + 1)) < n' + 2 ^ n') by omega)]
            · have hnot : ∀ i, eMon i ≠ q := fun i hi => by
                have hv := congrArg Fin.val hi
                dsimp only [eMon] at hv; rw [finEmb_apply] at hv
                have := i.isLt
                split_ifs at hv <;> (dsimp at hv; omega)
              rw [glue_of_not eMon _ wInit hnot, ite_eq_right h2, ite_eq_right h3]
              have := padZero_append_anc x y' (m := 2 ^ n)
                ⟨q.val - (n + 1), by have := q.isLt; omega⟩
              convert this using 2; ext; dsimp; omega
    have hEvalG0 : ∀ (u : Fin N → Bool),
        (∀ m : Fin (2 ^ n'), u ⟨n + 1 + m.val, by omega⟩ = monomialBit n' xPref m.val) →
        Circuit.eval Cg0 (ket u) =
          ket (Function.update u ⟨n, by omega⟩ (xor (u ⟨n, by omega⟩) (g₀ xPref))) := by
      intro u hu
      have hsub := eval_fromMonomialCircuit g₀ xPref (u ∘ eG0) (fun m => by
        have he : eG0 ⟨m.val, by omega⟩ = ⟨n + 1 + m.val, by omega⟩ := by
          ext; dsimp only [eG0]; rw [finEmb_apply]
          dsimp; split_ifs <;> first | rfl | (dsimp; omega)
        simp [he, hu m])
      rw [eval_mapWires_ket eG0 (fromMonomialCircuit g₀) u _ hsub]
      congr 1; funext q
      have helast : eG0 ⟨2 ^ n', by omega⟩ = ⟨n, by omega⟩ := by
        ext; dsimp only [eG0]; rw [finEmb_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
      by_cases hq : q = ⟨n, by omega⟩
      · subst hq; rw [← helast, glue_apply_emb, Function.update_self, Function.update_self]
        simp [helast]
      · rw [Function.update_of_ne hq]
        by_cases hmem : ∃ i, eG0 i = q
        · rcases hmem with ⟨i, rfl⟩
          have hne : i ≠ ⟨2 ^ n', by omega⟩ := fun h => hq (by rw [h, helast])
          rw [glue_apply_emb, Function.update_of_ne hne]; rfl
        · push Not at hmem; exact glue_of_not eG0 _ u hmem
    have hEvalG1 : ∀ (u : Fin N → Bool),
        (∀ m : Fin (2 ^ n'), u ⟨n + 1 + m.val, by omega⟩ = monomialBit n' xPref m.val) →
        Circuit.eval Cg1 (ket u) =
          ket (Function.update u ⟨n + 2 ^ n, by omega⟩
            (xor (u ⟨n + 2 ^ n, by omega⟩) (g₁ xPref))) := by
      intro u hu
      have hsub := eval_fromMonomialCircuit g₁ xPref (u ∘ eG1) (fun m => by
        have he : eG1 ⟨m.val, by omega⟩ = ⟨n + 1 + m.val, by omega⟩ := by
          ext; dsimp only [eG1]; rw [finEmb_apply]
          dsimp; split_ifs <;> first | rfl | (dsimp; omega)
        simp [he, hu m])
      rw [eval_mapWires_ket eG1 (fromMonomialCircuit g₁) u _ hsub]
      congr 1; funext q
      have helast : eG1 ⟨2 ^ n', by omega⟩ = ⟨n + 2 ^ n, by omega⟩ := by
        ext; dsimp only [eG1]; rw [finEmb_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
      by_cases hq : q = ⟨n + 2 ^ n, by omega⟩
      · subst hq; rw [← helast, glue_apply_emb, Function.update_self, Function.update_self]
        simp [helast]
      · rw [Function.update_of_ne hq]
        by_cases hmem : ∃ i, eG1 i = q
        · rcases hmem with ⟨i, rfl⟩
          have hne : i ≠ ⟨2 ^ n', by omega⟩ := fun h => hq (by rw [h, helast])
          rw [glue_apply_emb, Function.update_of_ne hne]; rfl
        · push Not at hmem; exact glue_of_not eG1 _ u hmem
    simp only [C, Circuit.eval_append]
    change Circuit.eval Cmon.reverse (Circuit.eval Cg1 (Circuit.eval Ctof (Circuit.eval Cg1
      (Circuit.eval Cg0 (Circuit.eval Cmon (ket w0)))))) = _
    rw [hMonEval y]
    have hw1_mon : ∀ m : Fin (2 ^ n'), w1 ⟨n + 1 + m.val, by omega⟩ = monomialBit n' xPref m.val :=
      fun m => by
        dsimp only [w1]
        rw [ite_eq_right (show ¬ (n + 1 + m.val < n + 1) by omega),
          ite_eq_left (show n + 1 + m.val < n + 1 + 2 ^ n' by have := m.isLt; omega)]
        congr 1; omega
    rw [hEvalG0 w1 hw1_mon]
    let w2 := Function.update w1 ⟨n, by omega⟩ (xor (w1 ⟨n, by omega⟩) (g₀ xPref))
    have hw2_mon : ∀ m : Fin (2 ^ n'), w2 ⟨n + 1 + m.val, by omega⟩ = monomialBit n' xPref m.val :=
      fun m => by
        dsimp only [w2]
        rw [Function.update_of_ne (fin_ne_go (by dsimp; omega))]
        exact hw1_mon m
    rw [hEvalG1 w2 hw2_mon]
    let w3 := Function.update w2 ⟨n + 2 ^ n, by omega⟩ (xor (w2 ⟨n + 2 ^ n, by omega⟩) (g₁ xPref))
    rw [(computesClassical_toffoliGate (N := N) ⟨n', by omega⟩ ⟨n + 2 ^ n, by omega⟩ ⟨n, by omega⟩
      (fin_ne_go (by dsimp; omega)) (fin_ne_go (by dsimp; omega))
      (fin_ne_go (by dsimp; omega))).eval w3]
    let w4 := Function.update w3 ⟨n, by omega⟩
      (xor (w3 ⟨n, by omega⟩) (w3 ⟨n', by omega⟩ && w3 ⟨n + 2 ^ n, by omega⟩))
    have hw4_mon : ∀ m : Fin (2 ^ n'), w4 ⟨n + 1 + m.val, by omega⟩ = monomialBit n' xPref m.val :=
      fun m => by
        dsimp only [w4, w3]
        rw [Function.update_of_ne (fin_ne_go (by dsimp; omega)),
          Function.update_of_ne (fin_ne_go (by dsimp; omega))]
        exact hw2_mon m
    rw [hEvalG1 w4 hw4_mon]
    let yOut : Fin 1 → Bool := fun j => xor (y j) (f x)
    have hEqFinal : Function.update w4 ⟨n + 2 ^ n, by omega⟩
        (xor (w4 ⟨n + 2 ^ n, by omega⟩) (g₁ xPref)) =
        (fun q =>
          if q.val < n + 1 then padZero (n + 1) (2 ^ n) (Fin.append x yOut) q
          else if q.val < n + 1 + 2 ^ n' then monomialBit n' xPref (q.val - (n + 1))
          else false) := by
      have hw1_n : w1 ⟨n, by omega⟩ = y 0 := by
        simp only [w1, show n < n + 1 by omega, ↓reduceIte, w0]
        exact padZero_append_out x y ⟨0, by omega⟩
      have hw1_n' : w1 ⟨n', by omega⟩ = x ⟨n', by omega⟩ := by
        simp only [w1, show n' < n + 1 by omega, ↓reduceIte, w0]
        exact padZero_append_in x y ⟨n', by omega⟩
      have hw1_a : w1 ⟨n + 2 ^ n, by omega⟩ = false := by
        dsimp only [w1]
        rw [ite_eq_right (show ¬ (n + 2 ^ n < n + 1) by omega),
          ite_eq_right (show ¬ (n + 2 ^ n < n + 1 + 2 ^ n') by omega)]
      funext q
      by_cases hqa : q = ⟨n + 2 ^ n, by omega⟩
      · subst hqa
        rw [Function.update_self]
        have hw4a : w4 ⟨n + 2 ^ n, by omega⟩ = g₁ xPref := by
          dsimp only [w4, w3, w2]
          rw [Function.update_of_ne (fin_ne_go (by dsimp; omega)), Function.update_self,
            Function.update_of_ne (fin_ne_go (by dsimp; omega)), hw1_a, Bool.false_xor]
        rw [hw4a, Bool.xor_self, ite_eq_right (show ¬ (n + 2 ^ n < n + 1) by omega),
          ite_eq_right (show ¬ (n + 2 ^ n < n + 1 + 2 ^ n') by omega)]
      · rw [Function.update_of_ne hqa]
        by_cases hqn : q = ⟨n, by omega⟩
        · subst hqn
          have hw3_n : w3 ⟨n, by omega⟩ = xor (y 0) (g₀ xPref) := by
            dsimp only [w3, w2]
            rw [Function.update_of_ne (fin_ne_go (by dsimp; omega)), Function.update_self, hw1_n]
          have hw3_n' : w3 ⟨n', by omega⟩ = x ⟨n', by omega⟩ := by
            dsimp only [w3, w2]
            rw [Function.update_of_ne (fin_ne_go (by dsimp; omega)),
              Function.update_of_ne (fin_ne_go (by dsimp; omega)), hw1_n']
          have hw3_a : w3 ⟨n + 2 ^ n, by omega⟩ = g₁ xPref := by
            dsimp only [w3, w2]
            rw [Function.update_self, Function.update_of_ne (fin_ne_go (by dsimp; omega)),
              hw1_a, Bool.false_xor]
          dsimp only [w4]
          rw [Function.update_self, hw3_n, hw3_n', hw3_a, ite_eq_left (show n < n + 1 by omega)]
          have hout := padZero_append_out x yOut (m := 2 ^ n) ⟨0, by omega⟩
          have heq_n : (⟨n + 0, by omega⟩ : Fin N) = ⟨n, by omega⟩ := rfl
          rw [heq_n] at hout
          rw [hout]
          simp only [yOut, hf_split x, xPref, Bool.xor_assoc]
          rfl
        · simp only [w4, w3, w2, Function.update_of_ne hqn, Function.update_of_ne hqa, w1]
          by_cases h1 : q.val < n + 1
          · simp only [h1, ↓reduceIte, w0]
            have hlt : q.val < n := by
              by_contra hge; apply hqn; ext; dsimp; omega
            rw [padZero_append_in x y ⟨q.val, hlt⟩, padZero_append_in x yOut ⟨q.val, hlt⟩]
          · simp [h1]
    rw [hEqFinal, ← hMonEval yOut, eval_reverse_eval_of_isOver_nct hOverMon]
  · have h1 : Cmon.length ≤ 5 * 2 ^ n' := by
      simpa [Cmon, Circuit.mapWires] using (monomialCircuit_resources n').1
    have h2 : Cg0.length ≤ 2 * 2 ^ n' := by
      simpa [Cg0, Circuit.mapWires] using (fromMonomialCircuit_resources g₀).1
    have h3 : Cg1.length ≤ 2 * 2 ^ n' := by
      simpa [Cg1, Circuit.mapWires] using (fromMonomialCircuit_resources g₁).1
    have htot : C.length ≤ 12 * 2 ^ n := by
      simp only [C, Ctof, List.length_append, List.length_reverse, List.length_singleton]
      omega
    exact_mod_cast htot
  · have h1 : circuitDepth Cmon ≤ 5 * n' + 3 := by
      rw [circuitDepth_mapWires]; exact (monomialCircuit_resources n').2
    have h2 : circuitDepth Cg0 ≤ 2 * n' + 1 := by
      rw [circuitDepth_mapWires]; exact (fromMonomialCircuit_resources g₀).2
    have h3 : circuitDepth Cg1 ≤ 2 * n' + 1 := by
      rw [circuitDepth_mapWires]; exact (fromMonomialCircuit_resources g₁).2
    have hrev : circuitDepth Cmon.reverse = circuitDepth Cmon :=
      circuitDepth_reverse Cmon (arity_pos_of_isOver_nct hOverMon)
    have htof : circuitDepth Ctof = 1 := circuitDepth_singleton _ (by simp)
    have hd1 := circuitDepth_append_le (Cmon ++ Cg0 ++ Cg1 ++ Ctof ++ Cg1) Cmon.reverse
    have hd2 := circuitDepth_append_le (Cmon ++ Cg0 ++ Cg1 ++ Ctof) Cg1
    have hd3 := circuitDepth_append_le (Cmon ++ Cg0 ++ Cg1) Ctof
    have hd4 := circuitDepth_append_le (Cmon ++ Cg0) Cg1
    have hd5 := circuitDepth_append_le Cmon Cg0
    have htot : circuitDepth C ≤ 24 * n := by dsimp only [C]; omega
    exact_mod_cast htot

/-! ### Limited-ancilla oracle (`thm:general_naive_limited`, `main.tex:277-298`) -/

/-- Recursive controlled Boolean oracle circuit on `1 + n + n + 1 = 2n + 2` qubits
(wire `0` is control `c`, wires `1 .. n` are inputs `x`, wires `n + 1 .. 2n` are clean ancillas,
wire `2n + 1` is target `t`), implementing `t ← t ⊕ (c ∧ f(x))` in `≤ 3 * 2^n` gates with all `n`
ancillas restored to `0` (`main.tex:283-297`). -/
noncomputable def ctrlOracleLimited :
    (n : ℕ) → ((Fin n → Bool) → Bool) → Circuit (2 * n + 2)
  | 0, f =>
    if f Fin.elim0 then [cnotGate ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)] else []
  | n + 1, f =>
    let N := 2 * (n + 1) + 2
    let f₂ : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
    let f₁ : (Fin n → Bool) → Bool := fun y => xor (f (Fin.cons false y)) (f (Fin.cons true y))
    let gTof : Circuit N :=
      [toffoliGate ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n + 2, by omega⟩
        (by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega)
        (by intro h; have hv : (0 : ℕ) = n + 2 := congrArg Fin.val h; omega)
        (by intro h; have hv : (1 : ℕ) = n + 2 := congrArg Fin.val h; omega)]
    let e1 : Fin (2 * n + 2) ↪ Fin N :=
      finEmb (fun i =>
        if h0 : i.val = 0 then ⟨n + 2, by omega⟩
        else if h1 : i.val < n + 1 then ⟨i.val + 1, by omega⟩
        else ⟨i.val + 2, by omega⟩) (by
        intro a b hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
    let e2 : Fin (2 * n + 2) ↪ Fin N :=
      finEmb (fun i =>
        if h0 : i.val = 0 then ⟨0, by omega⟩
        else if h1 : i.val < n + 1 then ⟨i.val + 1, by omega⟩
        else ⟨i.val + 2, by omega⟩) (by
        intro a b hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
    gTof ++ Circuit.mapWires e1 (ctrlOracleLimited n f₁) ++ gTof ++
      Circuit.mapWires e2 (ctrlOracleLimited n f₂)

/-- `ctrlOracleLimited n f` uses only gates from `nctGateSet`. -/
theorem isOver_ctrlOracleLimited (n : ℕ) (f : (Fin n → Bool) → Bool) :
    Circuit.IsOver nctGateSet (ctrlOracleLimited n f) := by
  induction n with
  | zero =>
    unfold ctrlOracleLimited
    split_ifs
    · exact isOver_cnotGate _ _ _
    · intro g hg; cases hg
  | succ n ih =>
    unfold ctrlOracleLimited
    exact isOver_append
      (isOver_append (isOver_append (isOver_toffoliGate _ _ _ _ _ _)
        (isOver_mapWires _ (ih _))) (isOver_toffoliGate _ _ _ _ _ _))
      (isOver_mapWires _ (ih _))

/-- Size and depth bound for `ctrlOracleLimited n f`: both `≤ 3 * 2^n`. -/
theorem ctrlOracleLimited_resources (n : ℕ) (f : (Fin n → Bool) → Bool) :
    (ctrlOracleLimited n f).length ≤ 3 * 2 ^ n ∧
    circuitDepth (ctrlOracleLimited n f) ≤ 3 * 2 ^ n := by
  suffices hlen : (ctrlOracleLimited n f).length ≤ 3 * 2 ^ n - 2 by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    exact ⟨by omega, (circuitDepth_le_length _).trans (by omega)⟩
  induction n with
  | zero =>
    unfold ctrlOracleLimited
    split_ifs <;> simp
  | succ n ih =>
    unfold ctrlOracleLimited
    have h1 := ih (fun y => xor (f (Fin.cons false y)) (f (Fin.cons true y)))
    have h2 := ih (fun y => f (Fin.cons false y))
    simp only [List.length_append, List.length_singleton, Circuit.mapWires, List.length_map]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Correctness of `ctrlOracleLimited n f`:
when ancillas `n + 1 .. 2n` start at `false`, leaves all wires unchanged except toggling target
`2n + 1` by `w 0 && f (fun i => w (i + 1))`. -/
theorem eval_ctrlOracleLimited (n : ℕ) (f : (Fin n → Bool) → Bool)
    (w : Fin (2 * n + 2) → Bool)
    (hanc : ∀ a : Fin n, w ⟨n + 1 + a.val, by omega⟩ = false) :
    Circuit.eval (ctrlOracleLimited n f) (ket w) =
      ket (Function.update w ⟨2 * n + 1, by omega⟩
        (xor (w ⟨2 * n + 1, by omega⟩)
          (w ⟨0, by omega⟩ && f (fun i => w ⟨i.val + 1, by omega⟩)))) := by
  induction n with
  | zero =>
    unfold ctrlOracleLimited
    have hf : f (fun i : Fin 0 => w ⟨i.val + 1, by omega⟩) = f Fin.elim0 := by
      congr 1; funext i; exact Fin.elim0 i
    rw [hf]
    cases hf0 : f Fin.elim0
    · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_nil, Bool.and_false, Bool.xor_false,
        Function.update_eq_self]
    · simp only [↓reduceIte, Bool.and_true]
      exact (computesClassical_cnotGate (N := 2) ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)).eval w
  | succ n ih =>
    unfold ctrlOracleLimited
    dsimp only
    let N := 2 * (n + 1) + 2
    let f₂ : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
    let f₁ : (Fin n → Bool) → Bool := fun y => xor (f (Fin.cons false y)) (f (Fin.cons true y))
    let gTof : Circuit N :=
      [toffoliGate ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n + 2, by omega⟩
        (by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega)
        (by intro h; have hv : (0 : ℕ) = n + 2 := congrArg Fin.val h; omega)
        (by intro h; have hv : (1 : ℕ) = n + 2 := congrArg Fin.val h; omega)]
    let e1 : Fin (2 * n + 2) ↪ Fin N :=
      finEmb (fun i =>
        if h0 : i.val = 0 then ⟨n + 2, by omega⟩
        else if h1 : i.val < n + 1 then ⟨i.val + 1, by omega⟩
        else ⟨i.val + 2, by omega⟩) (by
        intro a b hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
    let e2 : Fin (2 * n + 2) ↪ Fin N :=
      finEmb (fun i =>
        if h0 : i.val = 0 then ⟨0, by omega⟩
        else if h1 : i.val < n + 1 then ⟨i.val + 1, by omega⟩
        else ⟨i.val + 2, by omega⟩) (by
        intro a b hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
    let xTail : Fin n → Bool := fun i => w ⟨i.val + 2, by omega⟩
    have hf_decomp : f (fun i : Fin (n + 1) => w ⟨i.val + 1, by omega⟩) =
        xor (w ⟨1, by omega⟩ && f₁ xTail) (f₂ xTail) := by
      have hcons : (fun i : Fin (n + 1) => w ⟨i.val + 1, by omega⟩) =
          Fin.cons (w ⟨1, by omega⟩) xTail := by
        funext i; refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl
      rw [hcons]
      cases w ⟨1, by omega⟩
      · simp [f₂]
      · simp only [Bool.true_and, f₁, f₂]
        cases f (Fin.cons false xTail) <;> cases f (Fin.cons true xTail) <;> rfl
    have ha0 : w ⟨n + 2, by omega⟩ = false := hanc ⟨0, by omega⟩
    have hTof_eval : ∀ (u : Fin N → Bool), Circuit.eval gTof (ket u) =
        ket (Function.update u ⟨n + 2, by omega⟩
          (xor (u ⟨n + 2, by omega⟩) (u ⟨0, by omega⟩ && u ⟨1, by omega⟩))) := fun u =>
      (computesClassical_toffoliGate (N := N) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n + 2, by omega⟩
        (by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega)
        (by intro h; have hv : (0 : ℕ) = n + 2 := congrArg Fin.val h; omega)
        (by intro h; have hv : (1 : ℕ) = n + 2 := congrArg Fin.val h; omega)).eval u
    rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, hTof_eval w]
    set w1 := Function.update w ⟨n + 2, by omega⟩
      (xor (w ⟨n + 2, by omega⟩) (w ⟨0, by omega⟩ && w ⟨1, by omega⟩))
    have hanc1 : ∀ a : Fin n, (w1 ∘ e1) ⟨n + 1 + a.val, by omega⟩ = false := fun a => by
      have he : e1 ⟨n + 1 + a.val, by omega⟩ = ⟨n + 3 + a.val, by omega⟩ := by
        ext; dsimp only [e1]; rw [finEmb_apply]; dsimp; split_ifs <;> (dsimp; omega)
      simp only [Function.comp_apply, he, w1]
      rw [Function.update_of_ne (fin_ne_go (by dsimp; omega))]
      convert hanc ⟨a.val + 1, by omega⟩ using 2; ext; dsimp; omega
    have hsub1 := ih f₁ (w1 ∘ e1) hanc1
    rw [eval_mapWires_ket e1 (ctrlOracleLimited n f₁) w1 _ hsub1]
    have hglue1 : glue e1 (Function.update (w1 ∘ e1) ⟨2 * n + 1, by omega⟩
          (xor ((w1 ∘ e1) ⟨2 * n + 1, by omega⟩)
            ((w1 ∘ e1) ⟨0, by omega⟩ && f₁ fun i => (w1 ∘ e1) ⟨i.val + 1, by omega⟩))) w1 =
        Function.update w1 ⟨2 * n + 3, by omega⟩
          (xor (w ⟨2 * n + 3, by omega⟩) ((w ⟨0, by omega⟩ && w ⟨1, by omega⟩) && f₁ xTail)) := by
      have helast : e1 ⟨2 * n + 1, by omega⟩ = ⟨2 * n + 3, by omega⟩ := by
        ext; dsimp only [e1]; rw [finEmb_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
      have he0 : e1 ⟨0, by omega⟩ = ⟨n + 2, by omega⟩ := by
        ext; dsimp only [e1]; rw [finEmb_apply]; rfl
      have hetail : (fun i : Fin n => (w1 ∘ e1) ⟨i.val + 1, by omega⟩) = xTail := by
        funext i
        have hei : e1 ⟨i.val + 1, by omega⟩ = ⟨i.val + 2, by omega⟩ := by
          ext; dsimp only [e1]; rw [finEmb_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
        simp only [Function.comp_apply, hei, w1, xTail]
        rw [Function.update_of_ne (fin_ne_go (by dsimp; omega))]
      funext q
      by_cases hq : q = ⟨2 * n + 3, by omega⟩
      · subst hq
        rw [← helast, glue_apply_emb, Function.update_self, Function.update_self, hetail]
        simp only [Function.comp_apply, helast, he0, w1, Function.update_self, ha0, Bool.false_xor]
        rw [Function.update_of_ne (fin_ne_go (by dsimp; omega))]
      · rw [Function.update_of_ne hq]
        by_cases hmem : ∃ i, e1 i = q
        · rcases hmem with ⟨i, rfl⟩
          have hne : i ≠ ⟨2 * n + 1, by omega⟩ := fun h => hq (by rw [h, helast])
          rw [glue_apply_emb, Function.update_of_ne hne]; rfl
        · push Not at hmem; exact glue_of_not e1 _ w1 hmem
    rw [hglue1, hTof_eval]
    set w2 := Function.update
      (Function.update w1 ⟨2 * n + 3, by omega⟩
        (xor (w ⟨2 * n + 3, by omega⟩) ((w ⟨0, by omega⟩ && w ⟨1, by omega⟩) && f₁ xTail)))
      ⟨n + 2, by omega⟩ _
    have hw2_eq : w2 = Function.update w ⟨2 * n + 3, by omega⟩
        (xor (w ⟨2 * n + 3, by omega⟩) ((w ⟨0, by omega⟩ && w ⟨1, by omega⟩) && f₁ xTail)) := by
      funext q
      by_cases hqa : q = ⟨n + 2, by omega⟩
      · subst hqa
        have hne_0 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2 * n + 3, by omega⟩ :=
          fin_ne_go (show (0 : ℕ) ≠ 2 * n + 3 by omega)
        have hne_1 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2 * n + 3, by omega⟩ :=
          fin_ne_go (show (1 : ℕ) ≠ 2 * n + 3 by omega)
        have hne_a : (⟨n + 2, by omega⟩ : Fin N) ≠ ⟨2 * n + 3, by omega⟩ :=
          fin_ne_go (show n + 2 ≠ 2 * n + 3 by omega)
        have hne_0a : (⟨0, by omega⟩ : Fin N) ≠ ⟨n + 2, by omega⟩ :=
          fin_ne_go (show (0 : ℕ) ≠ n + 2 by omega)
        have hne_1a : (⟨1, by omega⟩ : Fin N) ≠ ⟨n + 2, by omega⟩ :=
          fin_ne_go (show (1 : ℕ) ≠ n + 2 by omega)
        simp only [w2, Function.update_self, Function.update_of_ne hne_a,
          Function.update_of_ne hne_0, Function.update_of_ne hne_1, w1,
          Function.update_of_ne hne_0a, Function.update_of_ne hne_1a,
          ha0, Bool.false_xor, Bool.xor_self]
      · simp only [w2, Function.update_of_ne hqa]
        by_cases hqt : q = ⟨2 * n + 3, by omega⟩
        · subst hqt; simp
        · simp [w1, Function.update_of_ne hqt, Function.update_of_ne hqa]
    rw [hw2_eq]
    set w3 := Function.update w ⟨2 * n + 3, by omega⟩
      (xor (w ⟨2 * n + 3, by omega⟩) ((w ⟨0, by omega⟩ && w ⟨1, by omega⟩) && f₁ xTail))
    have hanc2 : ∀ a : Fin n, (w3 ∘ e2) ⟨n + 1 + a.val, by omega⟩ = false := fun a => by
      have he : e2 ⟨n + 1 + a.val, by omega⟩ = ⟨n + 3 + a.val, by omega⟩ := by
        ext; dsimp only [e2]; rw [finEmb_apply]; dsimp; split_ifs <;> (dsimp; omega)
      simp only [Function.comp_apply, he, w3]
      rw [Function.update_of_ne (fin_ne_go (by dsimp; omega))]
      convert hanc ⟨a.val + 1, by omega⟩ using 2; ext; dsimp; omega
    have hsub2 := ih f₂ (w3 ∘ e2) hanc2
    rw [eval_mapWires_ket e2 (ctrlOracleLimited n f₂) w3 _ hsub2]
    congr 1; funext q
    have helast : e2 ⟨2 * n + 1, by omega⟩ = ⟨2 * n + 3, by omega⟩ := by
      ext; dsimp only [e2]; rw [finEmb_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
    have he0 : e2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      ext; dsimp only [e2]; rw [finEmb_apply]; rfl
    have hetail : (fun i : Fin n => (w3 ∘ e2) ⟨i.val + 1, by omega⟩) = xTail := by
      funext i
      have hei : e2 ⟨i.val + 1, by omega⟩ = ⟨i.val + 2, by omega⟩ := by
        ext; dsimp only [e2]; rw [finEmb_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
      simp only [Function.comp_apply, hei, w3, xTail]
      rw [Function.update_of_ne (fin_ne_go (by dsimp; omega))]
    have ht_eq : (⟨2 * (n + 1) + 1, by omega⟩ : Fin N) = ⟨2 * n + 3, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ht_eq]
    by_cases hq : q = ⟨2 * n + 3, by omega⟩
    · subst hq
      rw [← helast, glue_apply_emb, Function.update_self, Function.update_self, hetail]
      have hne_0 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2 * n + 3, by omega⟩ :=
        fin_ne_go (show (0 : ℕ) ≠ 2 * n + 3 by omega)
      simp only [Function.comp_apply, helast, he0, w3, Function.update_self,
        Function.update_of_ne hne_0, hf_decomp]
      cases w ⟨2 * n + 3, by omega⟩ <;> cases w ⟨0, by omega⟩ <;> cases w ⟨1, by omega⟩ <;>
        cases f₁ xTail <;> cases f₂ xTail <;> rfl
    · rw [Function.update_of_ne hq]
      by_cases hmem : ∃ i, e2 i = q
      · rcases hmem with ⟨i, rfl⟩
        have hne : i ≠ ⟨2 * n + 1, by omega⟩ := fun h => hq (by rw [h, helast])
        rw [glue_apply_emb, Function.update_of_ne hne, Function.comp_apply]
        exact Function.update_of_ne hq _ _
      · push Not at hmem
        rw [glue_of_not e2 _ w3 hmem]
        exact Function.update_of_ne hq _ _

/-- **Theorem (`thm:general_naive_limited`, `main.tex:277-298`)**:
Any Boolean function `f : (Fin n → Bool) → Bool` can be implemented over `nctGateSet` in `O(2^n)`
size and depth, with `n` clean ancillas. -/
theorem thm_general_naive_limited :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      ∃ C : Circuit (n + 1 + n),
        Circuit.IsOver nctGateSet C ∧
        ImplementsBooleanOracle (fun x (_ : Fin 1) => f x) C ∧
        (C.length : ℝ) ≤ C_s * (2 : ℝ) ^ n ∧
        (circuitDepth C : ℝ) ≤ C_d * (2 : ℝ) ^ n := by
  refine ⟨4, 4, by norm_num, by norm_num, fun n f => ?_⟩
  cases n with
  | zero =>
    refine ⟨if f Fin.elim0 then [notGate ⟨0, by omega⟩] else [], ?_, ?_, ?_, ?_⟩
    · split_ifs
      · exact isOver_notGate _
      · intro g hg; cases hg
    · rw [implementsBooleanOracle_iff]; intro x y
      have hfx : f x = f Fin.elim0 := by congr 1; funext i; exact Fin.elim0 i
      rw [hfx]
      cases hf0 : f Fin.elim0
      · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_nil]
        congr 1; funext q; fin_cases q; simp
      · simp only [↓reduceIte]
        rw [(computesClassical_notGate (N := 1) ⟨0, by omega⟩).eval _]
        congr 1; funext q; fin_cases q
        rw [Function.update_self]
        have h1 : padZero (0 + 1) 0 (Fin.append x y) 0 = y 0 :=
          padZero_append_out x y (m := 0) ⟨0, by omega⟩
        have h2 : padZero (0 + 1) 0 (Fin.append x fun j => xor (y j) true) 0 = xor (y 0) true :=
          padZero_append_out x (fun j => xor (y j) true) (m := 0) ⟨0, by omega⟩
        change (!padZero (0 + 1) 0 (Fin.append x y) 0) =
          padZero (0 + 1) 0 (Fin.append x fun j => xor (y j) true) 0
        rw [h1, h2]; cases y 0 <;> rfl
    · split_ifs <;> norm_num
    · split_ifs
      · rw [circuitDepth_singleton _ (by simp)]; norm_num
      · simp [circuitDepth_nil]
  | succ n' =>
    let N := (n' + 1) + 1 + (n' + 1)
    let f₂ : (Fin n' → Bool) → Bool := fun y => f (Fin.cons false y)
    let f₁ : (Fin n' → Bool) → Bool := fun y => xor (f (Fin.cons false y)) (f (Fin.cons true y))
    let e1 : Fin (2 * n' + 2) ↪ Fin N :=
      finEmb (fun i =>
        if h0 : i.val = 0 then ⟨0, by omega⟩
        else if h1 : i.val < n' + 1 then ⟨i.val, by omega⟩
        else if h2 : i.val < 2 * n' + 1 then ⟨i.val + 2, by omega⟩
        else ⟨n' + 1, by omega⟩) (by
        intro a b hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
    let e2 : Fin (2 * n' + 2) ↪ Fin N :=
      finEmb (fun i =>
        if h0 : i.val = 0 then ⟨n' + 2, by omega⟩
        else if h1 : i.val < n' + 1 then ⟨i.val, by omega⟩
        else if h2 : i.val < 2 * n' + 1 then ⟨i.val + 2, by omega⟩
        else ⟨n' + 1, by omega⟩) (by
        intro a b hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
    let C1 := Circuit.mapWires e1 (ctrlOracleLimited n' f₁)
    let Cnot : Circuit N := [notGate ⟨n' + 2, by omega⟩]
    let C2 := Circuit.mapWires e2 (ctrlOracleLimited n' f₂)
    let C := C1 ++ Cnot ++ C2 ++ Cnot
    refine ⟨C, isOver_append (isOver_append (isOver_append
        (isOver_mapWires e1 (isOver_ctrlOracleLimited n' f₁)) (isOver_notGate _))
        (isOver_mapWires e2 (isOver_ctrlOracleLimited n' f₂))) (isOver_notGate _), ?_, ?_, ?_⟩
    · rw [implementsBooleanOracle_iff]; intro x y
      let w0 := padZero ((n' + 1) + 1) (n' + 1) (Fin.append x y)
      let xTail : Fin n' → Bool := fun i => x i.succ
      have hf_decomp : f x = xor (x 0 && f₁ xTail) (f₂ xTail) := by
        have hx : x = Fin.cons (x 0) xTail := (Fin.cons_self_tail x).symm
        conv_lhs => rw [hx]
        cases x 0
        · simp [f₂]
        · simp only [Bool.true_and, f₁, f₂]
          cases f (Fin.cons false xTail) <;> cases f (Fin.cons true xTail) <;> rfl
      have hanc1 : ∀ a : Fin n', (w0 ∘ e1) ⟨n' + 1 + a.val, by omega⟩ = false := fun a => by
        have he : e1 ⟨n' + 1 + a.val, by omega⟩ = ⟨n' + 3 + a.val, by omega⟩ := by
          ext; dsimp only [e1]; rw [finEmb_apply]; dsimp; split_ifs <;> (dsimp; omega)
        simp only [Function.comp_apply, he, w0]
        have := padZero_append_anc x y (m := n' + 1) ⟨a.val + 1, by omega⟩
        convert this using 2; ext; dsimp; omega
      simp only [C, Circuit.eval_append]
      rw [eval_mapWires_ket e1 _ w0 _ (eval_ctrlOracleLimited n' f₁ (w0 ∘ e1) hanc1)]
      have h1_eq : glue e1 (Function.update (w0 ∘ e1) ⟨2 * n' + 1, by omega⟩
            (xor ((w0 ∘ e1) ⟨2 * n' + 1, by omega⟩)
              ((w0 ∘ e1) ⟨0, by omega⟩ && f₁ fun i => (w0 ∘ e1) ⟨i.val + 1, by omega⟩))) w0 =
          Function.update w0 ⟨n' + 1, by omega⟩ (xor (y 0) (x 0 && f₁ xTail)) := by
        have helast : e1 ⟨2 * n' + 1, by omega⟩ = ⟨n' + 1, by omega⟩ := by
          ext; dsimp only [e1]; rw [finEmb_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
        have he0 : e1 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          ext; dsimp only [e1]; rw [finEmb_apply]; rfl
        have hetail : (fun i : Fin n' => (w0 ∘ e1) ⟨i.val + 1, by omega⟩) = xTail := by
          funext i
          have hei : e1 ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
            ext; dsimp only [e1]; rw [finEmb_apply]
            dsimp; split_ifs <;> first | rfl | (dsimp; omega)
          simp only [Function.comp_apply, hei, w0, xTail]
          exact padZero_append_in x y i.succ
        funext q
        by_cases hq : q = ⟨n' + 1, by omega⟩
        · subst hq
          rw [← helast, glue_apply_emb, Function.update_self, Function.update_self, hetail]
          simp only [Function.comp_apply, helast, he0, w0]
          have ho := padZero_append_out x y (m := n' + 1) ⟨0, by omega⟩
          have hi := padZero_append_in x y (m := n' + 1) ⟨0, by omega⟩
          have ho_eq : (⟨n' + 1 + 0, by omega⟩ : Fin N) = ⟨n' + 1, by omega⟩ := rfl
          rw [ho_eq] at ho; rw [ho, hi]; rfl
        · rw [Function.update_of_ne hq]
          by_cases hmem : ∃ i, e1 i = q
          · rcases hmem with ⟨i, rfl⟩
            have hne : i ≠ ⟨2 * n' + 1, by omega⟩ := fun h => hq (by rw [h, helast])
            rw [glue_apply_emb, Function.update_of_ne hne]; rfl
          · push Not at hmem; exact glue_of_not e1 _ w0 hmem
      rw [h1_eq, (computesClassical_notGate (N := N) ⟨n' + 2, by omega⟩).eval _]
      set w1 := Function.update (Function.update w0 ⟨n' + 1, by omega⟩
        (xor (y 0) (x 0 && f₁ xTail))) ⟨n' + 2, by omega⟩ _
      have hanc2 : ∀ a : Fin n', (w1 ∘ e2) ⟨n' + 1 + a.val, by omega⟩ = false := fun a => by
        have he : e2 ⟨n' + 1 + a.val, by omega⟩ = ⟨n' + 3 + a.val, by omega⟩ := by
          ext; dsimp only [e2]; rw [finEmb_apply]; dsimp; split_ifs <;> (dsimp; omega)
        simp only [Function.comp_apply, he, w1]
        rw [Function.update_of_ne (fin_ne_go (by dsimp; omega)),
          Function.update_of_ne (fin_ne_go (by dsimp; omega))]
        have h := padZero_append_anc x y (m := n' + 1) ⟨a.val + 1, by omega⟩
        have heq : (⟨n' + 1 + 1 + (a.val + 1), by omega⟩ : Fin N) = ⟨n' + 3 + a.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at h; exact h
      rw [eval_mapWires_ket e2 _ w1 _ (eval_ctrlOracleLimited n' f₂ (w1 ∘ e2) hanc2),
        (computesClassical_notGate (N := N) ⟨n' + 2, by omega⟩).eval _]
      congr 1; funext q
      have helast : e2 ⟨2 * n' + 1, by omega⟩ = ⟨n' + 1, by omega⟩ := by
        ext; dsimp only [e2]; rw [finEmb_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
      have he0 : e2 ⟨0, by omega⟩ = ⟨n' + 2, by omega⟩ := by
        ext; dsimp only [e2]; rw [finEmb_apply]; rfl
      have hetail : (fun i : Fin n' => (w1 ∘ e2) ⟨i.val + 1, by omega⟩) = xTail := by
        funext i
        have hei : e2 ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
          ext; dsimp only [e2]; rw [finEmb_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
        simp only [Function.comp_apply, hei, w1, xTail]
        rw [Function.update_of_ne (fin_ne_go (by dsimp; omega)),
          Function.update_of_ne (fin_ne_go (by dsimp; omega))]
        exact padZero_append_in x y i.succ
      have hw1_a : w1 ⟨n' + 2, by omega⟩ = true := by
        simp only [w1, Function.update_self]
        rw [Function.update_of_ne (fin_ne_go (by dsimp; omega))]
        dsimp only [w0]
        have h := padZero_append_anc x y (m := n' + 1) ⟨0, by omega⟩
        have heq : (⟨n' + 1 + 1 + 0, by omega⟩ : Fin N) = ⟨n' + 2, by omega⟩ := rfl
        rw [heq] at h; rw [h]; rfl
      by_cases hqa : q = ⟨n' + 2, by omega⟩
      · subst hqa
        rw [Function.update_self, ← he0, glue_apply_emb,
          Function.update_of_ne (fin_ne_go (by dsimp; omega))]
        simp only [Function.comp_apply, he0, hw1_a, Bool.not_true]
        have h := padZero_append_anc x (fun j => xor (y j) (f x)) (m := n' + 1) ⟨0, by omega⟩
        have heq : (⟨n' + 1 + 1 + 0, by omega⟩ : Fin N) = ⟨n' + 2, by omega⟩ := rfl
        rw [heq] at h; exact h.symm
      · rw [Function.update_of_ne hqa]
        by_cases hqt : q = ⟨n' + 1, by omega⟩
        · subst hqt
          rw [← helast, glue_apply_emb, Function.update_self, hetail]
          simp only [Function.comp_apply, helast, he0, hw1_a, Bool.true_and, w1,
            Function.update_of_ne hqa, Function.update_self]
          have ho := padZero_append_out x (fun j => xor (y j) (f x)) (m := n' + 1) ⟨0, by omega⟩
          have heq : (⟨n' + 1 + 0, by omega⟩ : Fin N) = ⟨n' + 1, by omega⟩ := rfl
          rw [heq] at ho; rw [ho, hf_decomp, Bool.xor_assoc]; rfl
        · by_cases hmem : ∃ i, e2 i = q
          · rcases hmem with ⟨i, rfl⟩
            have hne : i ≠ ⟨2 * n' + 1, by omega⟩ := fun h => hqt (by rw [h, helast])
            rw [glue_apply_emb, Function.update_of_ne hne, Function.comp_apply]
            simp only [w1, Function.update_of_ne hqa, Function.update_of_ne hqt, w0]
            by_cases hlt : (e2 i).val < n' + 1
            · rw [padZero_append_in x y ⟨(e2 i).val, hlt⟩,
                padZero_append_in x _ ⟨(e2 i).val, hlt⟩]
            · have hne1 : (e2 i).val ≠ n' + 1 := fun h => hqt (Fin.ext h)
              have hge : n' + 2 ≤ (e2 i).val := by omega
              have h1 := padZero_append_anc x y (m := n' + 1)
                ⟨(e2 i).val - (n' + 2), by have := (e2 i).isLt; omega⟩
              have h2 := padZero_append_anc x (fun j => xor (y j) (f x)) (m := n' + 1)
                ⟨(e2 i).val - (n' + 2), by have := (e2 i).isLt; omega⟩
              have heq : (⟨n' + 1 + 1 + ((e2 i).val - (n' + 2)), by have := (e2 i).isLt; omega⟩ :
                  Fin N) = e2 i := Fin.ext (by dsimp; omega)
              rw [heq] at h1 h2; rw [h1, h2]
          · push Not at hmem
            rw [glue_of_not e2 _ w1 hmem]
            simp only [w1, Function.update_of_ne hqa, Function.update_of_ne hqt, w0]
            by_cases hlt : q.val < n' + 1
            · rw [padZero_append_in x y ⟨q.val, hlt⟩, padZero_append_in x _ ⟨q.val, hlt⟩]
            · have hne1 : q.val ≠ n' + 1 := fun h => hqt (Fin.ext h)
              have hge : n' + 2 ≤ q.val := by omega
              have h1 := padZero_append_anc x y (m := n' + 1)
                ⟨q.val - (n' + 2), by have := q.isLt; omega⟩
              have h2 := padZero_append_anc x (fun j => xor (y j) (f x)) (m := n' + 1)
                ⟨q.val - (n' + 2), by have := q.isLt; omega⟩
              have heq : (⟨n' + 1 + 1 + (q.val - (n' + 2)),
                  by have := q.isLt; omega⟩ : Fin N) = q :=
                Fin.ext (by dsimp; omega)
              rw [heq] at h1 h2; rw [h1, h2]
    · have h1 : C1.length ≤ 3 * 2 ^ n' := by
        simpa [C1, Circuit.mapWires] using (ctrlOracleLimited_resources n' f₁).1
      have h2 : C2.length ≤ 3 * 2 ^ n' := by
        simpa [C2, Circuit.mapWires] using (ctrlOracleLimited_resources n' f₂).1
      have hpow : 2 ^ (n' + 1) = 2 * 2 ^ n' := by ring
      have hpos : 1 ≤ 2 ^ n' := Nat.one_le_two_pow
      have htot : C.length ≤ 4 * 2 ^ (n' + 1) := by
        simp only [C, Cnot, List.length_append, List.length_singleton]; omega
      exact_mod_cast htot
    · have h1 : C1.length ≤ 3 * 2 ^ n' := by
        simpa [C1, Circuit.mapWires] using (ctrlOracleLimited_resources n' f₁).1
      have h2 : C2.length ≤ 3 * 2 ^ n' := by
        simpa [C2, Circuit.mapWires] using (ctrlOracleLimited_resources n' f₂).1
      have hpow : 2 ^ (n' + 1) = 2 * 2 ^ n' := by ring
      have hpos : 1 ≤ 2 ^ n' := Nat.one_le_two_pow
      have htot : circuitDepth C ≤ 4 * 2 ^ (n' + 1) := by
        refine (circuitDepth_le_length C).trans ?_
        simp only [C, Cnot, List.length_append, List.length_singleton]; omega
      exact_mod_cast htot

end Papers.arxiv_2607_28402
