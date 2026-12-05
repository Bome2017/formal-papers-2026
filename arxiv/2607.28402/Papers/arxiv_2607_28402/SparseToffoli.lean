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
public import Papers.arxiv_2607_28402.MultiToffoli
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Oracle Toffoli (`arXiv:2607.28402`, §6.1)

This module formalizes Lemma `lem:sparse_Toffoli_oracle` (`main.tex:486-498`):

* `exists_sparse_toffoli_oracle` — exact Nat-level sequential-oracle conjunction construction
* `lem_sparse_Toffoli_oracle` (`lem:sparse_Toffoli_oracle`, `main.tex:486-498`)
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private lemma fin_ne_sm {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private lemma nat_clog_le_logb_add_one {k : ℕ} (hk : 2 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := by
  have hgt : 0 < Nat.clog 2 k := Nat.clog_pos (by omega) (by omega)
  have hlt : 2 ^ (Nat.clog 2 k - 1) < k := by
    have hnot : ¬ k ≤ 2 ^ (Nat.clog 2 k - 1) :=
      (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).not.mp (by omega)
    omega
  have hR : ((2 : ℝ) ^ (Nat.clog 2 k - 1)) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hlt
  have hlog : ((Nat.clog 2 k - 1 : ℕ) : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < k))]
    exact_mod_cast hR
  have hcast : ((Nat.clog 2 k - 1 : ℕ) : ℝ) = (Nat.clog 2 k : ℝ) - 1 := by
    rw [Nat.cast_sub hgt, Nat.cast_one]
  linarith

private lemma nat_cube_le_four_mul_two_pow (r : ℕ) : r ^ 3 ≤ 4 * 2 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    by_cases hr : r ≤ 5
    · interval_cases r <;> norm_num
    · have h1 : (r + 1) ^ 3 ≤ 2 * r ^ 3 := by
        have hr6 : 6 ≤ r := by omega
        have : 3 * r ^ 2 + 3 * r + 1 ≤ r ^ 3 := by nlinarith
        nlinarith
      calc (r + 1) ^ 3 ≤ 2 * r ^ 3 := h1
        _ ≤ 2 * (4 * 2 ^ r) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (r + 1) := by ring

private lemma r_mul_logb_two_r_le {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) * Real.logb 2 (2 * (r : ℝ)) ≤ 8 * ((2 : ℝ) ^ r / (2 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlog_le : Real.logb 2 (2 * (r : ℝ)) ≤ (r : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have hnat : ∀ m : ℕ, 2 ≤ m → 2 * m ≤ 2 ^ m := fun m => by
      induction m with
      | zero => omega
      | succ k ih =>
        intro hk
        by_cases h1 : k = 1
        · subst h1; norm_num
        · have h2 := ih (by omega)
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega
    exact_mod_cast hnat r hr
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have hcube : ((r : ℝ) ^ 3) ≤ 4 * (2 : ℝ) ^ r := by
    exact_mod_cast nat_cube_le_four_mul_two_pow r
  have h1 : (r : ℝ) * Real.logb 2 (2 * (r : ℝ)) * (2 * (r : ℝ)) ≤ 2 * (r : ℝ) ^ 3 := by
    have hmul : (r : ℝ) * Real.logb 2 (2 * (r : ℝ)) * (2 * (r : ℝ)) ≤
        (r : ℝ) * (r : ℝ) * (2 * (r : ℝ)) := by nlinarith
    have hpow : (r : ℝ) * (r : ℝ) * (2 * (r : ℝ)) = 2 * (r : ℝ) ^ 3 := by ring
    linarith
  linarith

/-! ### Sequential Oracle Toffoli (`lem:sparse_Toffoli_oracle`, `main.tex:486-498`) -/

/-- Exact constructive version of `lem:sparse_Toffoli_oracle`: given `ν ≥ 1` Boolean oracle
circuits `Os j` acting on `n` input wires, `1` output wire, and `m_o` reusable clean ancillas,
implements the conjunction oracle `|z, b⟩ ↦ |z, b ⊕ ⋀_j fs j z⟩` over `nctGateSet` using
`Nat.clog 2 ν + 3 + m_o` clean ancillas (register `B` of `⌈log₂ ν⌉` bits, flag `A`, query wire `q`,
1 clean ancilla `s` for the pattern-Toffoli step, plus the `m_o` oracle ancillas), `4 * ν` oracle
calls (forward + uncomputation), and `O(ν · (⌈log₂ ν⌉ + 1))` non-oracle gate/depth overhead. -/
theorem exists_sparse_toffoli_oracle {n ν m_o : ℕ}
    (fs : Fin ν → (Fin n → Bool) → Bool)
    (Os : Fin ν → Circuit (n + 1 + m_o))
    (hOver : ∀ j, Circuit.IsOver nctGateSet (Os j))
    (hImpl : ∀ j, ImplementsBooleanOracle (fun z (_ : Fin 1) => fs j z) (Os j)) :
    ∃ C : Circuit (n + 1 + (Nat.clog 2 ν + 3 + m_o)),
      Circuit.IsOver nctGateSet C ∧
      ImplementsBooleanOracle (fun z (_ : Fin 1) => finAll fun j => fs j z) C ∧
      C.length ≤
        4 * (∑ j : Fin ν, (Os j).length) + ν * (326 * Nat.clog 2 ν + 460) + 3 ∧
      circuitDepth C ≤
        4 * (∑ j : Fin ν, circuitDepth (Os j)) + ν * (322 * Nat.clog 2 ν + 1100) + 3 := by
  let k := Nat.clog 2 ν
  have hν_le_pow : ν ≤ 2 ^ k := Nat.le_pow_clog (by omega) ν
  let N := n + 1 + (k + 3 + m_o)
  let tW : Fin N := ⟨n, by omega⟩
  let qW : Fin N := ⟨n + 1, by omega⟩
  let aW : Fin N := ⟨n + 2, by omega⟩
  let sW : Fin N := ⟨n + 3 + k, by omega⟩
  let eO : Fin (n + 1 + m_o) ↪ Fin N :=
    finEmb (fun i =>
      if h1 : i.val < n then ⟨i.val, by omega⟩
      else if h2 : i.val = n then qW
      else ⟨n + 4 + k + (i.val - (n + 1)), by have := i.isLt; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp [qW] at hv; exact Fin.ext (by omega)))
  let Oemb : Fin ν → Circuit N := fun j => Circuit.mapWires eO (Os j)
  -- `writeB j`: when `q = false ∧ A = false`, XOR binary representation of `j.val` into `B`.
  let writeB : Fin ν → Circuit N := fun j =>
    let tofs : Circuit N := ((List.finRange k).filter fun p => j.val.testBit p.val).map fun p =>
      toffoliGate qW aW ⟨n + 3 + p.val, by have := p.isLt; omega⟩
        (fin_ne_sm (by dsimp [qW, aW]; omega))
        (fin_ne_sm (by dsimp [qW]; omega))
        (fin_ne_sm (by dsimp [aW]; omega))
    [notGate qW, notGate aW] ++ tofs ++ [notGate aW, notGate qW]
  -- `flipA j`: flip `A` iff `q = false` and `B` holds the `k`-bit encoding of `j.val`.
  let patOf : Fin ν → Fin (k + 1) → Bool := fun j i =>
    if h0 : i.val = 0 then false else j.val.testBit (i.val - 1)
  have hPatTof : ∀ j : Fin ν,
      ∃ C : Circuit (k + 1 + 2),
        Circuit.IsOver nctGateSet C ∧
        (∀ x : Fin (k + 1 + 2) → Bool, x ⟨k + 2, by omega⟩ = false →
          Circuit.eval C (ket x) =
            ket (Function.update x ⟨k + 1, by omega⟩
              (xor (x ⟨k + 1, by omega⟩)
                (decide (∀ i : Fin (k + 1), x ⟨i.val, by omega⟩ = patOf j i))))) ∧
        C.length ≤ 162 * (k + 1) + 64 ∧
        circuitDepth C ≤ 160 * Nat.clog 2 (k + 3) + 66 :=
    fun j => exists_pattern_toffoli_one_ancilla (k + 1) (patOf j)
  choose Cpat hOverPat hEvalPat hLenPat hDepPat using hPatTof
  let ePat : Fin (k + 1 + 2) ↪ Fin N :=
    finEmb (fun i =>
      if h0 : i.val = 0 then qW
      else if h1 : i.val < k + 1 then ⟨n + 3 + (i.val - 1), by omega⟩
      else if h2 : i.val = k + 1 then aW
      else sW) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp [qW, aW, sW] at hv; exact Fin.ext (by omega)))
  let flipA : Fin ν → Circuit N := fun j => Circuit.mapWires ePat (Cpat j)
  let step : Fin ν → Circuit N := fun j => Oemb j ++ writeB j ++ flipA j ++ Oemb j
  let F : Circuit N := (List.finRange ν).flatMap step
  let Cmid : Circuit N := [notGate aW, cnotGate aW tW (fin_ne_sm (by dsimp [aW, tW]; omega)),
    notGate aW]
  let C : Circuit N := F ++ Cmid ++ F.reverse
  -- Gate-set membership.
  have hOverWrite : ∀ j, Circuit.IsOver nctGateSet (writeB j) := by
    intro j
    refine isOver_append (isOver_append ?_ ?_) ?_
    · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact notGate_mem_nctGateSet _
    · intro g hg; rcases List.mem_map.mp hg with ⟨p, _, rfl⟩
      exact toffoliGate_mem_nctGateSet _ _ _ _ _ _
    · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact notGate_mem_nctGateSet _
  have hOverStep : ∀ j, Circuit.IsOver nctGateSet (step j) := fun j =>
    isOver_append (isOver_append (isOver_append (isOver_mapWires _ (hOver j)) (hOverWrite j))
      (isOver_mapWires _ (hOverPat j))) (isOver_mapWires _ (hOver j))
  have hOverF : Circuit.IsOver nctGateSet F := isOver_flatMap _ _ fun j _ => hOverStep j
  have hOverMid : Circuit.IsOver nctGateSet Cmid := by
    intro g hg; simp only [Cmid, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact notGate_mem_nctGateSet _
    · exact cnotGate_mem_nctGateSet _ _ _
    · exact notGate_mem_nctGateSet _
  have hOverC : Circuit.IsOver nctGateSet C :=
    isOver_append (isOver_append hOverF hOverMid) (isOver_reverse hOverF)
  -- Helper actions for `Oemb`, `writeB`, and `flipA`.
  have hActO : ∀ (j : Fin ν) (w : Fin N → Bool),
      (∀ r : Fin m_o, w ⟨n + 4 + k + r.val, by have := r.isLt; omega⟩ = false) →
      Circuit.eval (Oemb j) (ket w) =
        ket (Function.update w qW (xor (w qW) (fs j (fun i => w ⟨i.val, by omega⟩)))) := by
    intro j w hanc
    let x : Fin n → Bool := fun i => w ⟨i.val, by omega⟩
    let q0 : Fin 1 → Bool := fun _ => w qW
    have hcomp : w ∘ eO = padZero (n + 1) m_o (Fin.append x q0) := by
      funext i
      rw [Function.comp_apply]; dsimp only [eO]; rw [finEmb_apply]
      by_cases h1 : i.val < n
      · rw [dite_eq_left h1]
        have hi' : i = ⟨i.val, by omega⟩ := rfl
        conv_rhs => rw [hi']; rw [padZero_append_in x q0 ⟨i.val, h1⟩]
      · rw [dite_eq_right h1]
        by_cases h2 : i.val = n
        · rw [dite_eq_left h2]
          have hi' : i = ⟨n + (0 : Fin 1).val, by omega⟩ := Fin.ext (by dsimp; omega)
          conv_rhs => rw [hi']; rw [padZero_append_out x q0 0]
        · rw [dite_eq_right h2]
          have hi' : i = ⟨n + 1 + (i.val - (n + 1)), by have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp; omega)
          conv_rhs =>
            rw [hi']; rw [padZero_append_anc x q0 ⟨i.val - (n + 1), by have := i.isLt; omega⟩]
          exact hanc ⟨i.val - (n + 1), by have := i.isLt; omega⟩
    have hsub := ((implementsBooleanOracle_iff _ _).mp (hImpl j)) x q0
    rw [← hcomp] at hsub
    rw [eval_mapWires_ket eO (Os j) w _ hsub]
    congr 1; funext i
    by_cases h1 : i.val < n
    · have hie : i = eO ⟨i.val, by omega⟩ := by
        ext; dsimp only [eO]; rw [finEmb_apply]; dsimp; rw [dite_eq_left h1]
      rw [hie, glue_apply_emb, Function.update_of_ne (by
        rw [← hie]; exact fin_ne_sm (by dsimp [qW]; omega))]
      have h' : (⟨i.val, by omega⟩ : Fin (n + 1 + m_o)) = ⟨i.val, by omega⟩ := rfl
      rw [padZero_append_in x _ ⟨i.val, h1⟩]; rw [← hie]
    · by_cases h2 : i = qW
      · subst h2
        have hqe : qW = eO ⟨n, by omega⟩ := by
          ext; dsimp only [eO]; rw [finEmb_apply]; dsimp
          rw [dite_eq_right (by omega), dite_eq_left rfl]
        rw [hqe, glue_apply_emb, ← hqe, Function.update_self]
        have h' : (⟨n, by omega⟩ : Fin (n + 1 + m_o)) = ⟨n + (0 : Fin 1).val, by omega⟩ := rfl
        rw [h', padZero_append_out x _ 0]
      · by_cases h3 : n + 4 + k ≤ i.val
        · have hie : i = eO ⟨n + 1 + (i.val - (n + 4 + k)), by have := i.isLt; omega⟩ := by
            ext; dsimp only [eO]; rw [finEmb_apply]; dsimp
            split_ifs <;> (dsimp [qW]; omega)
          rw [hie, glue_apply_emb, Function.update_of_ne (by rw [← hie]; exact h2)]
          rw [padZero_append_anc x _ ⟨i.val - (n + 4 + k), by have := i.isLt; omega⟩]
          have := hanc ⟨i.val - (n + 4 + k), by have := i.isLt; omega⟩
          rw [← hie]; convert this.symm using 2; ext; dsimp; omega
        · have hnot : ∀ r, eO r ≠ i := fun r hr => by
            have hv := congrArg Fin.val hr; dsimp only [eO] at hv; rw [finEmb_apply] at hv
            split_ifs at hv <;> (dsimp [qW] at hv; first | exact h2 (Fin.ext hv.symm) | omega)
          rw [glue_of_not eO _ w hnot, Function.update_of_ne h2]
  have hActWrite : ∀ (j : Fin ν),
      ComputesClassical (writeB j) (fun w i =>
        if h : n + 3 ≤ i.val ∧ i.val < n + 3 + k then
          xor (w i) (!w qW && !w aW && j.val.testBit (i.val - (n + 3)))
        else w i) := by
    intro j
    have htofs : ∀ (l : List (Fin k)), l.Nodup →
        ComputesClassical
          (l.map fun p => toffoliGate qW aW ⟨n + 3 + p.val, by have := p.isLt; omega⟩
            (fin_ne_sm (by dsimp [qW, aW]; omega))
            (fin_ne_sm (by dsimp [qW]; omega))
            (fin_ne_sm (by dsimp [aW]; omega)))
          (fun w i =>
            if h : n + 3 ≤ i.val ∧ i.val < n + 3 + k then
              if (⟨i.val - (n + 3), by omega⟩ : Fin k) ∈ l then xor (w i) (w qW && w aW) else w i
            else w i) := by
      intro l hl
      induction l with
      | nil =>
        rw [computesClassical_iff]; intro w
        have : (fun i : Fin N =>
            if h : n + 3 ≤ i.val ∧ i.val < n + 3 + k then
              if (⟨i.val - (n + 3), by omega⟩ : Fin k) ∈ ([] : List (Fin k)) then
                xor (w i) (w qW && w aW) else w i
            else w i) = w := by
          funext i; by_cases h : n + 3 ≤ i.val ∧ i.val < n + 3 + k <;> simp [h]
        rw [this]; exact computesClassical_nil.eval w
      | cons p l ih =>
        obtain ⟨hp, hl'⟩ := List.nodup_cons.mp hl
        have h1 := computesClassical_toffoliGate qW aW ⟨n + 3 + p.val, by have := p.isLt; omega⟩
          (fin_ne_sm (by dsimp [qW, aW]; omega))
          (fin_ne_sm (by dsimp [qW]; omega))
          (fin_ne_sm (by dsimp [aW]; omega))
        have hcomp := computesClassical_append h1 (ih hl')
        rw [computesClassical_iff]; intro w
        rw [List.map_cons, ← List.singleton_append, hcomp.eval w]
        congr 1; funext i
        simp only [Function.comp_apply]
        have hqp : qW ≠ ⟨n + 3 + p.val, by have := p.isLt; omega⟩ :=
          fin_ne_sm (by dsimp [qW]; omega)
        have hap : aW ≠ ⟨n + 3 + p.val, by have := p.isLt; omega⟩ :=
          fin_ne_sm (by dsimp [aW]; omega)
        by_cases h : n + 3 ≤ i.val ∧ i.val < n + 3 + k
        · rw [dite_eq_left h, dite_eq_left h]
          by_cases hip : i = ⟨n + 3 + p.val, by have := p.isLt; omega⟩
          · have hfin : (⟨i.val - (n + 3), by omega⟩ : Fin k) = p :=
              Fin.ext (by have := congrArg Fin.val hip; dsimp at this ⊢; omega)
            simp only [hfin, hp, ↓reduceIte, List.mem_cons_self]
            rw [hip, Function.update_self]
          · rw [Function.update_of_ne hip, Function.update_of_ne hqp, Function.update_of_ne hap]
            have hne : (⟨i.val - (n + 3), by omega⟩ : Fin k) ≠ p := fun heq =>
              hip (Fin.ext (by dsimp; have := congrArg Fin.val heq; dsimp at this; omega))
            by_cases hmem : (⟨i.val - (n + 3), by omega⟩ : Fin k) ∈ l
            · simp [hmem, List.mem_cons_of_mem p hmem]
            · have hnot : ¬ (⟨i.val - (n + 3), by omega⟩ : Fin k) ∈ p :: l := by
                intro hm; rcases List.mem_cons.mp hm with h1 | h2
                · exact hne h1
                · exact hmem h2
              simp [hmem, hnot]
        · rw [dite_eq_right h, dite_eq_right h]
          exact Function.update_of_ne
            (fin_ne_sm (by dsimp; have := p.isLt; omega)) _ _
    have hnot_pre : ComputesClassical ([notGate qW, notGate aW] : Circuit N)
        (fun w i => if i = qW ∨ i = aW then !(w i) else w i) := by
      have h1 := computesClassical_notGate qW
      have h2 := computesClassical_notGate aW
      have hcomp := computesClassical_append h1 h2
      rw [computesClassical_iff]; intro w
      change Circuit.eval ([notGate qW] ++ [notGate aW]) (ket w) = _
      rw [hcomp.eval w]; congr 1; funext i
      simp only [Function.comp_apply]
      by_cases hi : i = aW
      · subst hi
        have hne : aW ≠ qW := fin_ne_sm (by dsimp [qW, aW]; omega)
        simp [Function.update_self, Function.update_of_ne hne]
      · rw [Function.update_of_ne hi]
        by_cases hiq : i = qW
        · subst hiq; simp [Function.update_self]
        · rw [Function.update_of_ne hiq]; simp [hiq, hi]
    have hnot_post : ComputesClassical ([notGate aW, notGate qW] : Circuit N)
        (fun w i => if i = qW ∨ i = aW then !(w i) else w i) := by
      have h1 := computesClassical_notGate aW
      have h2 := computesClassical_notGate qW
      have hcomp := computesClassical_append h1 h2
      rw [computesClassical_iff]; intro w
      change Circuit.eval ([notGate aW] ++ [notGate qW]) (ket w) = _
      rw [hcomp.eval w]; congr 1; funext i
      simp only [Function.comp_apply]
      by_cases hiq : i = qW
      · subst hiq
        have hne : qW ≠ aW := fin_ne_sm (by dsimp [qW, aW]; omega)
        simp [Function.update_self, Function.update_of_ne hne]
      · rw [Function.update_of_ne hiq]
        by_cases hi : i = aW
        · subst hi; simp [Function.update_self]
        · rw [Function.update_of_ne hi]; simp [hiq, hi]
    rw [computesClassical_iff]; intro w
    dsimp only [writeB]
    rw [Circuit.eval_append, Circuit.eval_append, hnot_pre.eval w,
      (htofs _ ((List.nodup_finRange k).filter _)).eval _, hnot_post.eval _]
    congr 1; funext i
    have hq_notB : ¬ (n + 3 ≤ qW.val ∧ qW.val < n + 3 + k) := by dsimp [qW]; omega
    have ha_notB : ¬ (n + 3 ≤ aW.val ∧ aW.val < n + 3 + k) := by dsimp [aW]; omega
    by_cases h : n + 3 ≤ i.val ∧ i.val < n + 3 + k
    · have hiq : i ≠ qW := fin_ne_sm (by dsimp [qW]; omega)
      have hia : i ≠ aW := fin_ne_sm (by dsimp [aW]; omega)
      simp only [h, hiq, hia, or_self, ↓reduceIte, ↓reduceDIte, List.mem_filter,
        List.mem_finRange, true_and, true_or, or_true]
      cases j.val.testBit (i.val - (n + 3)) <;> simp
    · simp only [h, ↓reduceDIte]
      by_cases hqa : i = qW ∨ i = aW
      · simp [hqa]
      · simp [hqa]
  have hActFlip : ∀ (j : Fin ν) (w : Fin N → Bool), w sW = false →
      Circuit.eval (flipA j) (ket w) =
        ket (Function.update w aW (xor (w aW)
          (decide (w qW = false ∧ ∀ p : Fin k,
            w ⟨n + 3 + p.val, by have := p.isLt; omega⟩ = j.val.testBit p.val)))) := by
    intro j w hs0
    have hes : ePat ⟨k + 2, by omega⟩ = sW := by
      ext; dsimp only [ePat]; rw [finEmb_apply]; dsimp
      split_ifs <;> first | rfl | (dsimp [qW, aW, sW]; omega)
    have hsub := hEvalPat j (w ∘ ePat) (by simp only [Function.comp_apply, hes, hs0])
    rw [eval_mapWires_ket ePat (Cpat j) w _ hsub]
    congr 1; funext i
    by_cases hia : i = aW
    · subst hia
      have hea : aW = ePat ⟨k + 1, by omega⟩ := by
        ext; dsimp only [ePat]; rw [finEmb_apply]; dsimp
        split_ifs <;> first | rfl | (dsimp [qW, aW, sW]; omega)
      rw [hea, glue_apply_emb, ← hea, Function.update_self, Function.update_self,
        Function.comp_apply, ← hea]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Function.comp_apply]
      constructor
      · intro hall
        refine ⟨?_, fun p => ?_⟩
        · have h0 := hall ⟨0, by omega⟩
          have he0 : ePat ⟨0, by omega⟩ = qW := by
            ext; dsimp only [ePat]; rw [finEmb_apply]; dsimp
          rw [he0] at h0
          simpa [patOf] using h0
        · have hp := hall ⟨p.val + 1, by have := p.isLt; omega⟩
          have hep : ePat ⟨p.val + 1, by have := p.isLt; omega⟩ =
              ⟨n + 3 + p.val, by have := p.isLt; omega⟩ := by
            ext; dsimp only [ePat]; rw [finEmb_apply]; dsimp
            split_ifs <;> first | rfl | (dsimp [qW, aW, sW]; omega)
          rw [hep] at hp
          simpa [patOf] using hp
      · rintro ⟨hq0, hB⟩ r
        by_cases hr0 : r.val = 0
        · have he0 : ePat ⟨r.val, by have := r.isLt; omega⟩ = qW := by
            ext; dsimp only [ePat]; rw [finEmb_apply]; dsimp; rw [ite_eq_left hr0]
          rw [he0]; dsimp only [patOf]; rw [dite_eq_left hr0]; exact hq0
        · have hep : ePat ⟨r.val, by have := r.isLt; omega⟩ =
              ⟨n + 3 + (r.val - 1), by have := r.isLt; omega⟩ := by
            ext; dsimp only [ePat]; rw [finEmb_apply]; dsimp
            rw [ite_eq_right hr0, dite_eq_left r.isLt]
          rw [hep]; dsimp only [patOf]; rw [dite_eq_right hr0]
          exact hB ⟨r.val - 1, by have := r.isLt; omega⟩
    · rw [Function.update_of_ne hia]
      by_cases hex : ∃ r : Fin (k + 1 + 2), ePat r = i
      · rcases hex with ⟨r, rfl⟩
        rw [glue_apply_emb]
        have hr_ne : r ≠ ⟨k + 1, by omega⟩ := by
          intro h; apply hia; subst h
          ext; dsimp only [ePat]; rw [finEmb_apply]; dsimp
          split_ifs <;> first | rfl | (dsimp [qW, aW, sW]; omega)
        rw [Function.update_of_ne hr_ne, Function.comp_apply]
      · exact glue_of_not ePat _ w fun r hr => hex ⟨r, hr⟩
  -- Correctness of `C` via inductive invariant on the first false index.
  refine ⟨C, hOverC, ?_, ?_, ?_⟩
  · rw [implementsBooleanOracle_iff]
    intro z b
    let firstFalse : (m : ℕ) → m ≤ ν → Option (Fin ν) := fun m hm =>
      ((List.finRange m).map fun r => (⟨r.val, by have := r.isLt; omega⟩ : Fin ν)).find?
        (fun j => !fs j z)
    let st : (m : ℕ) → m ≤ ν → Bool → Fin N → Bool := fun m hm t0 i =>
      if h1 : i.val < n then z ⟨i.val, h1⟩
      else if h2 : i.val = n then t0
      else if h3 : i.val = n + 2 then (firstFalse m hm).isSome
      else if h4 : n + 3 ≤ i.val ∧ i.val < n + 3 + k then
        match firstFalse m hm with
        | none => false
        | some j₀ => j₀.val.testBit (i.val - (n + 3))
      else false
    have hFirst_step : ∀ (m : ℕ) (hm : m + 1 ≤ ν),
        firstFalse (m + 1) hm =
          match firstFalse m (by omega) with
          | some j₀ => some j₀
          | none => if fs ⟨m, by omega⟩ z then none else some ⟨m, by omega⟩ := by
      intro m hm
      dsimp only [firstFalse]
      have hmap : ((List.finRange (m + 1)).map fun r =>
            (⟨r.val, by have := r.isLt; omega⟩ : Fin ν)) =
          ((List.finRange m).map fun r => (⟨r.val, by have := r.isLt; omega⟩ : Fin ν)) ++
          [⟨m, by omega⟩] := by
        rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
        rfl
      rw [hmap, List.find?_append]
      cases h : ((List.finRange m).map fun r =>
          (⟨r.val, by have := r.isLt; omega⟩ : Fin ν)).find? (fun j => !fs j z) with
      | some j₀ => rfl
      | none =>
        simp only [Option.none_or, List.find?_cons, List.find?_nil]
        cases fs ⟨m, by omega⟩ z <;> rfl
    have hFirst_lt : ∀ (m : ℕ) (hm : m ≤ ν) (j₀ : Fin ν),
        firstFalse m hm = some j₀ → j₀.val < m := by
      intro m hm j₀ h
      have hmem := List.mem_of_find?_eq_some h
      rcases List.mem_map.mp hmem with ⟨r, _, hr⟩
      have := congrArg Fin.val hr; dsimp at this; have := r.isLt; omega
    have hFwd : ∀ (m : ℕ) (hm : m ≤ ν) (t0 : Bool),
        Circuit.eval ((List.finRange m).flatMap fun r => step ⟨r.val, by have := r.isLt; omega⟩)
          (ket (st 0 (Nat.zero_le ν) t0)) = ket (st m hm t0) := by
      intro m hm t0
      induction m with
      | zero => simp [Circuit.eval_nil]
      | succ m ih =>
        have hflat : ((List.finRange (m + 1)).flatMap fun r =>
              step ⟨r.val, by have := r.isLt; omega⟩) =
            ((List.finRange m).flatMap fun r => step ⟨r.val, by have := r.isLt; omega⟩) ++
            step ⟨m, by omega⟩ := by
          rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.flatMap_map]; rfl
        rw [hflat, Circuit.eval_append, ih (by omega)]
        let j : Fin ν := ⟨m, by omega⟩
        change Circuit.eval (Oemb j ++ writeB j ++ flipA j ++ Oemb j) (ket (st m (by omega) t0)) = _
        have hanc0 : ∀ r : Fin m_o,
            st m (by omega) t0 ⟨n + 4 + k + r.val, by have := r.isLt; omega⟩ = false := fun r => by
          simp only [st, show ¬ (n + 4 + k + r.val < n) by omega,
            show ¬ (n + 4 + k + r.val = n) by omega, show ¬ (n + 4 + k + r.val = n + 2) by omega,
            show ¬ (n + 3 ≤ n + 4 + k + r.val ∧ n + 4 + k + r.val < n + 3 + k) by omega,
            ↓reduceDIte]
        have hz_eq : (fun i : Fin n => st m (by omega) t0 ⟨i.val, by omega⟩) = z := by
          funext i; simp [st, i.isLt]
        have hq0 : st m (by omega) t0 qW = false := by simp [st, qW]
        rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
          hActO j _ hanc0, hz_eq, hq0, Bool.false_xor, (hActWrite j).eval _]
        have hs0 : (fun i =>
            if h : n + 3 ≤ i.val ∧ i.val < n + 3 + k then
              xor (Function.update (st m (by omega) t0) qW (fs j z) i)
                (!(Function.update (st m (by omega) t0) qW (fs j z) qW) &&
                  !(Function.update (st m (by omega) t0) qW (fs j z) aW) &&
                  j.val.testBit (i.val - (n + 3)))
            else Function.update (st m (by omega) t0) qW (fs j z) i) sW = false := by
          dsimp only
          rw [dite_eq_right (by dsimp [sW]; omega),
            Function.update_of_ne (fin_ne_sm (by dsimp [sW, qW]; omega))]
          simp only [st, sW, show ¬ (n + 3 + k < n) by omega,
            show ¬ (n + 3 + k = n) by omega, show ¬ (n + 3 + k = n + 2) by omega,
            show ¬ (n + 3 ≤ n + 3 + k ∧ n + 3 + k < n + 3 + k) by omega, ↓reduceDIte]
        rw [hActFlip j _ hs0]
        have hanc1 : ∀ (v : Bool) (r : Fin m_o),
            Function.update (fun i =>
              if h : n + 3 ≤ i.val ∧ i.val < n + 3 + k then
                xor (Function.update (st m (by omega) t0) qW (fs j z) i)
                  (!(Function.update (st m (by omega) t0) qW (fs j z) qW) &&
                    !(Function.update (st m (by omega) t0) qW (fs j z) aW) &&
                    j.val.testBit (i.val - (n + 3)))
              else Function.update (st m (by omega) t0) qW (fs j z) i) aW v
              ⟨n + 4 + k + r.val, by have := r.isLt; omega⟩ = false := by
          intro v r
          rw [Function.update_of_ne (fin_ne_sm (by dsimp [aW]; omega))]
          simp only [show ¬ (n + 3 ≤ n + 4 + k + r.val ∧ n + 4 + k + r.val < n + 3 + k) by omega,
            ↓reduceDIte]
          rw [Function.update_of_ne (fin_ne_sm (by dsimp [qW]; omega))]
          exact hanc0 r
        rw [hActO j _ (hanc1 _)]
        congr 1; funext i
        have hqa_ne : aW ≠ qW := fin_ne_sm (by dsimp [aW, qW]; omega)
        have hfs_same : ∀ (v : Bool), (fun r : Fin n =>
            Function.update (fun u =>
              if h : n + 3 ≤ u.val ∧ u.val < n + 3 + k then
                xor (Function.update (st m (by omega) t0) qW (fs j z) u)
                  (!(Function.update (st m (by omega) t0) qW (fs j z) qW) &&
                    !(Function.update (st m (by omega) t0) qW (fs j z) aW) &&
                    j.val.testBit (u.val - (n + 3)))
              else Function.update (st m (by omega) t0) qW (fs j z) u) aW v
              ⟨r.val, by omega⟩) = z := by
          intro v; funext r
          rw [Function.update_of_ne (fin_ne_sm (by dsimp [aW]; have := r.isLt; omega))]
          simp only [show ¬ (n + 3 ≤ r.val ∧ r.val < n + 3 + k) by have := r.isLt; omega,
            ↓reduceDIte]
          rw [Function.update_of_ne (fin_ne_sm (by dsimp [qW]; have := r.isLt; omega))]
          simp [st, r.isLt]
        rw [hfs_same _]
        by_cases hiq : i = qW
        · subst hiq
          rw [Function.update_self, Function.update_of_ne hqa_ne.symm]
          simp only [show ¬ (n + 3 ≤ qW.val ∧ qW.val < n + 3 + k) by dsimp [qW]; omega,
            ↓reduceDIte, Function.update_self, Bool.xor_self]
          simp [st, qW]
        · rw [Function.update_of_ne hiq]
          cases hff : firstFalse m (by omega) with
          | none =>
            have hff' : firstFalse (m + 1) hm =
                if fs j z then none else some j := by
              rw [hFirst_step m hm, hff]
            have ha0 : st m (by omega) t0 aW = false := by simp [st, aW, hff]
            have hB0 : ∀ p : Fin k,
                st m (by omega) t0 ⟨n + 3 + p.val, by have := p.isLt; omega⟩ = false := fun p => by
              simp [st, p.isLt, hff, show ¬ (n + 3 + p.val < n) by omega,
                show ¬ (n + 3 + p.val = n) by omega]
            cases hfj : fs j z
            · -- `fs j z = false`: `writeB` writes `j`, `flipA` sets `A = true`.
              have hff_some : firstFalse (m + 1) hm = some j := by rw [hff', hfj]; rfl
              by_cases hia : i = aW
              · subst hia
                rw [Function.update_self]
                simp only [show ¬ (n + 3 ≤ aW.val ∧ aW.val < n + 3 + k) by dsimp [aW]; omega,
                  ↓reduceDIte, Function.update_of_ne hqa_ne, ha0, Bool.false_xor]
                simp only [st, aW, show ¬ (n + 2 < n) by omega, show ¬ (n + 2 = n) by omega,
                  ↓reduceDIte, hff_some, Option.isSome_some, decide_eq_true_eq]
                refine ⟨by simp [qW, Function.update_self], fun p => ?_⟩
                have hqB : (⟨n + 3 + p.val, by have := p.isLt; omega⟩ : Fin N) ≠ qW :=
                  fin_ne_sm (by dsimp [qW]; omega)
                rw [dite_eq_left (show n + 3 ≤ n + 3 + p.val ∧ n + 3 + p.val < n + 3 + k by
                  have := p.isLt; omega)]
                rw [Function.update_of_ne hqB, Function.update_self]
                simp only [hff, show ¬ (n + 3 + p.val < n) by omega,
                  show ¬ (n + 3 + p.val = n) by omega, show ¬ (n + 3 + p.val = n + 2) by omega,
                  show n + 3 ≤ n + 3 + p.val ∧ n + 3 + p.val < n + 3 + k by have := p.isLt; omega,
                  and_self, ↓reduceDIte, Bool.not_false, Bool.true_and, Bool.false_xor,
                  Nat.add_sub_cancel_left]
              · rw [Function.update_of_ne hia]
                by_cases hB : n + 3 ≤ i.val ∧ i.val < n + 3 + k
                · rw [dite_eq_left hB]
                  simp only [Function.update_of_ne hiq, Function.update_self,
                    Function.update_of_ne hqa_ne, ha0, Bool.not_false, Bool.true_and]
                  have hi0 : st m (by omega) t0 i = false := by
                    simp [st, hff, hB, show ¬ i.val < n by omega, show ¬ i.val = n by omega,
                      show ¬ i.val = n + 2 by omega]
                  rw [hi0, Bool.false_xor]
                  simp [st, hff_some, hB, show ¬ i.val < n by omega, show ¬ i.val = n by omega,
                    show ¬ i.val = n + 2 by omega]
                · rw [dite_eq_right hB, Function.update_of_ne hiq]
                  dsimp only [st]
                  by_cases h1 : i.val < n
                  · simp [h1]
                  · by_cases h2 : i.val = n
                    · simp [h2]
                    · have h3 : i.val ≠ n + 2 := fun h => hia (Fin.ext (by dsimp [aW]; omega))
                      simp [h1, h2, h3, hB]
            · -- `fs j z = true`: `q = true`, both `writeB` and `flipA` are no-ops.
              have hff_none : firstFalse (m + 1) hm = none := by rw [hff', hfj]; rfl
              by_cases hia : i = aW
              · subst hia
                rw [Function.update_self]
                simp only [show ¬ (n + 3 ≤ aW.val ∧ aW.val < n + 3 + k) by dsimp [aW]; omega,
                  ↓reduceDIte, Function.update_of_ne hqa_ne, ha0, Bool.false_xor,
                  show ¬ (n + 3 ≤ qW.val ∧ qW.val < n + 3 + k) by dsimp [qW]; omega,
                  Function.update_self, Bool.true_eq_false, false_and, decide_false]
                simp [st, aW, hff_none]
              · rw [Function.update_of_ne hia]
                by_cases hB : n + 3 ≤ i.val ∧ i.val < n + 3 + k
                · rw [dite_eq_left hB]
                  simp only [Function.update_of_ne hiq, Function.update_self,
                    Bool.not_true, Bool.false_and, Bool.xor_false]
                  simp [st, hff, hff_none]
                · rw [dite_eq_right hB, Function.update_of_ne hiq]
                  simp [st, hff, hff_none]
          | some j₀ =>
            have hff' : firstFalse (m + 1) hm = some j₀ := by rw [hFirst_step m hm, hff]
            have ha1 : st m (by omega) t0 aW = true := by simp [st, aW, hff]
            have hj₀_lt : j₀.val < m := hFirst_lt m (by omega) j₀ hff
            by_cases hia : i = aW
            · subst hia
              rw [Function.update_self]
              simp only [show ¬ (n + 3 ≤ aW.val ∧ aW.val < n + 3 + k) by dsimp [aW]; omega,
                ↓reduceDIte, Function.update_of_ne hqa_ne, ha1]
              have hne_B : ¬ ∀ p : Fin k,
                  (if h : n + 3 ≤ n + 3 + p.val ∧ n + 3 + p.val < n + 3 + k then
                    xor (Function.update (st m (by omega) t0) qW (fs j z)
                        ⟨n + 3 + p.val, by have := p.isLt; omega⟩)
                      (!(Function.update (st m (by omega) t0) qW (fs j z) qW) && !true &&
                        j.val.testBit (n + 3 + p.val - (n + 3)))
                  else Function.update (st m (by omega) t0) qW (fs j z)
                    ⟨n + 3 + p.val, by have := p.isLt; omega⟩) = j.val.testBit p.val := by
                intro hall
                have heq_val : j₀.val = j.val := by
                  apply Nat.eq_of_testBit_eq; intro p
                  by_cases hp : p < k
                  · have h1 := hall ⟨p, hp⟩
                    have hqB : (⟨n + 3 + p, by omega⟩ : Fin N) ≠ qW :=
                      fin_ne_sm (by dsimp [qW]; omega)
                    rw [dite_eq_left (show n + 3 ≤ n + 3 + p ∧ n + 3 + p < n + 3 + k by omega)]
                      at h1
                    simp only [Function.update_of_ne hqB, Bool.not_true, Bool.and_false,
                      Bool.false_and, Bool.xor_false] at h1
                    have hst : st m (by omega) t0 ⟨n + 3 + p, by omega⟩ = j₀.val.testBit p := by
                      simp [st, hff, show ¬ (n + 3 + p < n) by omega,
                        show ¬ (n + 3 + p = n) by omega, show ¬ (n + 3 + p = n + 2) by omega,
                        show n + 3 ≤ n + 3 + p ∧ n + 3 + p < n + 3 + k by omega]
                    rw [← hst]; exact h1
                  · have h1 : j₀.val < 2 ^ p :=
                      lt_of_lt_of_le (lt_of_lt_of_le j₀.isLt hν_le_pow)
                        (Nat.pow_le_pow_right (by omega) (by omega))
                    have h2 : j.val < 2 ^ p :=
                      lt_of_lt_of_le (lt_of_lt_of_le j.isLt hν_le_pow)
                        (Nat.pow_le_pow_right (by omega) (by omega))
                    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
                dsimp only [j] at heq_val; omega
              rw [decide_eq_false (fun ⟨_, hB⟩ => hne_B hB), Bool.xor_false]
              simp [st, aW, hff']
            · rw [Function.update_of_ne hia]
              by_cases hB : n + 3 ≤ i.val ∧ i.val < n + 3 + k
              · rw [dite_eq_left hB]
                simp only [Function.update_of_ne hiq, Function.update_of_ne hqa_ne,
                  ha1, Bool.not_true, Bool.and_false, Bool.false_and, Bool.xor_false]
                simp [st, hff, hff']
              · rw [dite_eq_right hB, Function.update_of_ne hiq]
                simp [st, hff, hff']
    -- Evaluate `C = F ++ Cmid ++ F.reverse`.
    have hF_eq : F = (List.finRange ν).flatMap fun r => step ⟨r.val, r.isLt⟩ := rfl
    have hInit : ∀ t0 : Bool,
        padZero (n + 1) (k + 3 + m_o) (Fin.append z (fun _ => t0)) =
          st 0 (Nat.zero_le ν) t0 := by
      intro t0; funext i
      by_cases h1 : i.val < n
      · have hi' : i = ⟨i.val, by omega⟩ := rfl
        rw [hi', padZero_append_in z _ ⟨i.val, h1⟩]; simp [st, h1]
      · by_cases h2 : i.val = n
        · have hi' : i = ⟨n + (0 : Fin 1).val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi', padZero_append_out z _ 0]
          simp only [st, Fin.val_zero, add_zero, show ¬ (n < n) by omega, ↓reduceDIte]
        · have hi' : i = ⟨n + 1 + (i.val - (n + 1)), by have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hi', padZero_append_anc z _ ⟨i.val - (n + 1), by have := i.isLt; omega⟩]
          simp only [st, firstFalse, show ¬ (n + 1 + (i.val - (n + 1)) < n) by omega,
            show ¬ (n + 1 + (i.val - (n + 1)) = n) by omega, ↓reduceDIte, List.finRange_zero,
            List.map_nil, List.find?_nil, Option.isSome_none]
          split_ifs <;> rfl
    have hAll_iff : (firstFalse ν le_rfl).isSome = !(finAll fun j => fs j z) := by
      apply Bool.eq_iff_iff.mpr
      rw [Option.isSome_iff_exists, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        finAll_eq_true_iff]
      constructor
      · rintro ⟨j₀, hj₀⟩ hall
        have hp := List.find?_some hj₀
        have := hall j₀; simp [this] at hp
      · intro hnot
        have hex : ∃ j : Fin ν, fs j z = false := by
          by_contra hall; push Not at hall
          exact hnot fun j => Bool.eq_true_of_not_eq_false (hall j)
        have hne : firstFalse ν le_rfl ≠ none := by
          dsimp only [firstFalse]
          rw [ne_eq, List.find?_eq_none]
          rcases hex with ⟨j, hj⟩
          push Not
          exact ⟨j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, by simp [hj]⟩
        cases hf : firstFalse ν le_rfl with
        | none => exact absurd hf hne
        | some j₀ => exact ⟨j₀, rfl⟩
    have hMidAct : Circuit.eval Cmid (ket (st ν le_rfl (b 0))) =
        ket (st ν le_rfl (xor (b 0) (finAll fun j => fs j z))) := by
      have h1 := computesClassical_notGate aW
      have h2 := computesClassical_cnotGate aW tW (fin_ne_sm (by dsimp [aW, tW]; omega))
      have hcomp := computesClassical_append (computesClassical_append h1 h2) h1
      change Circuit.eval (([notGate aW] ++ [cnotGate aW tW _]) ++ [notGate aW]) _ = _
      rw [hcomp.eval _]; congr 1; funext i
      simp only [Function.comp_apply]
      by_cases hia : i = aW
      · subst hia
        rw [Function.update_self, Function.update_of_ne (fin_ne_sm (by dsimp [aW, tW]; omega)),
          Function.update_self, Bool.not_not]
        simp [st, aW]
      · rw [Function.update_of_ne hia]
        by_cases hit : i = tW
        · subst hit
          rw [Function.update_self, Function.update_self,
            Function.update_of_ne (fin_ne_sm (by dsimp [aW, tW]; omega))]
          simp only [st, tW, aW, show ¬ (n < n) by omega, show ¬ (n + 2 < n) by omega,
            show ¬ (n + 2 = n) by omega, ↓reduceDIte, hAll_iff, Bool.not_not]
        · rw [Function.update_of_ne hit, Function.update_of_ne hia]
          have hne_n : i.val ≠ n := fun h => hit (Fin.ext h)
          simp [st, hne_n]
    have hTarget : padZero (n + 1) (k + 3 + m_o)
          (Fin.append z (fun j => xor (b j) (finAll fun r => fs r z))) =
        st 0 (Nat.zero_le ν) (xor (b 0) (finAll fun r => fs r z)) := by
      have hfun : (fun j : Fin 1 => xor (b j) (finAll fun r => fs r z)) =
          (fun _ : Fin 1 => xor (b 0) (finAll fun r => fs r z)) := by
        funext j; rw [Fin.eq_zero j]
      rw [hfun, hInit]
    have hInit0 : padZero (n + 1) (k + 3 + m_o) (Fin.append z b) =
        st 0 (Nat.zero_le ν) (b 0) := by
      have hfun : b = fun _ : Fin 1 => b 0 := by funext j; rw [Fin.eq_zero j]
      rw [hfun, hInit]
    rw [hInit0, hTarget]
    dsimp only [C]
    rw [Circuit.eval_append, Circuit.eval_append, hF_eq, hFwd ν le_rfl (b 0), hMidAct,
      ← hFwd ν le_rfl (xor (b 0) (finAll fun r => fs r z)),
      ← hF_eq, eval_reverse_eval_of_isOver_nct hOverF]
  -- Size bound.
  · have hLenWrite : ∀ j : Fin ν, (writeB j).length ≤ k + 4 := by
      intro j; dsimp only [writeB]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
      have h1 : ((List.finRange k).filter fun p => j.val.testBit p.val).length ≤ k :=
        (List.length_filter_le _ _).trans (by simp)
      omega
    have hLenStep : ∀ j : Fin ν, (step j).length ≤ 2 * (Os j).length + (163 * k + 230) := by
      intro j; dsimp only [step, Oemb, flipA]
      simp only [List.length_append, Circuit.mapWires, List.length_map]
      have h1 := hLenWrite j; have h2 := hLenPat j; omega
    have hLenF : F.length ≤ 2 * (∑ j : Fin ν, (Os j).length) + ν * (163 * k + 230) := by
      dsimp only [F]; rw [List.length_flatMap]
      calc ((List.finRange ν).map fun j => (step j).length).sum
          = ∑ j : Fin ν, (step j).length := by rw [← Fin.sum_univ_def]
        _ ≤ ∑ j : Fin ν, (2 * (Os j).length + (163 * k + 230)) :=
            Finset.sum_le_sum fun j _ => hLenStep j
        _ = 2 * (∑ j : Fin ν, (Os j).length) + ν * (163 * k + 230) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    dsimp only [C, Cmid]
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    have hmul : 2 * (ν * (163 * k + 230)) = ν * (326 * Nat.clog 2 ν + 460) := by
      dsimp only [k]; ring
    omega
  -- Depth bound.
  · have hDepWrite : ∀ j : Fin ν, circuitDepth (writeB j) ≤ k + 4 := fun j =>
      (circuitDepth_le_length _).trans (by
        dsimp only [writeB]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
        have h1 : ((List.finRange k).filter fun p => j.val.testBit p.val).length ≤ k :=
          (List.length_filter_le _ _).trans (by simp)
        omega)
    have hclog_k : Nat.clog 2 (k + 3) ≤ k + 3 := by
      have hle : k + 3 ≤ 2 ^ (k + 3) := le_of_lt Nat.lt_two_pow_self
      exact (Nat.clog_le_iff_le_pow (by omega)).mpr hle
    have hDepStep : ∀ j : Fin ν,
        circuitDepth (step j) ≤ 2 * circuitDepth (Os j) + (161 * k + 550) := by
      intro j
      dsimp only [step]
      have d1 := circuitDepth_append_le (Oemb j ++ writeB j ++ flipA j) (Oemb j)
      have d2 := circuitDepth_append_le (Oemb j ++ writeB j) (flipA j)
      have d3 := circuitDepth_append_le (Oemb j) (writeB j)
      have dO : circuitDepth (Oemb j) = circuitDepth (Os j) := circuitDepth_mapWires _ _
      have dP : circuitDepth (flipA j) = circuitDepth (Cpat j) := circuitDepth_mapWires _ _
      have hdw := hDepWrite j
      have hdp := hDepPat j
      omega
    have hDepF : circuitDepth F ≤ 2 * (∑ j : Fin ν, circuitDepth (Os j)) + ν * (161 * k + 550) := by
      refine (circuitDepth_flatMap_le_sum (List.finRange ν) step).trans ?_
      calc ((List.finRange ν).map fun j => circuitDepth (step j)).sum
          = ∑ j : Fin ν, circuitDepth (step j) := by rw [← Fin.sum_univ_def]
        _ ≤ ∑ j : Fin ν, (2 * circuitDepth (Os j) + (161 * k + 550)) :=
            Finset.sum_le_sum fun j _ => hDepStep j
        _ = 2 * (∑ j : Fin ν, circuitDepth (Os j)) + ν * (161 * k + 550) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    have hDepFrev : circuitDepth F.reverse = circuitDepth F :=
      circuitDepth_reverse F (arity_pos_of_isOver_nct hOverF)
    have hDepMid : circuitDepth Cmid ≤ 3 :=
      (circuitDepth_le_length Cmid).trans (by simp [Cmid])
    have hd1 := circuitDepth_append_le (F ++ Cmid) F.reverse
    have hd2 := circuitDepth_append_le F Cmid
    have hmul : 2 * (ν * (161 * k + 550)) = ν * (322 * Nat.clog 2 ν + 1100) := by
      dsimp only [k]; ring
    dsimp only [C] at hd1 hd2 ⊢
    omega

/-- **Lemma (`lem:sparse_Toffoli_oracle`, `main.tex:486-498`)**:
Given `ν ≥ 2` Boolean oracle circuits `Os j` acting on `n` input wires, `1` output wire, and `m_o`
reusable clean ancillas, the conjunction oracle `⋀_j fs j z` can be implemented over `nctGateSet`
with `⌈log₂ ν⌉ + 3 + m_o` ancillas, `4 * ν` oracle calls, and `O(ν log₂ ν)` extra size and
depth. -/
theorem lem_sparse_Toffoli_oracle :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧
      ∀ (n ν m_o : ℕ), 2 ≤ ν →
        ∀ (fs : Fin ν → (Fin n → Bool) → Bool)
          (Os : Fin ν → Circuit (n + 1 + m_o)),
          (∀ j, Circuit.IsOver nctGateSet (Os j)) →
          (∀ j, ImplementsBooleanOracle (fun z (_ : Fin 1) => fs j z) (Os j)) →
          ∃ C : Circuit (n + 1 + (Nat.clog 2 ν + 3 + m_o)),
            Circuit.IsOver nctGateSet C ∧
            ImplementsBooleanOracle (fun z (_ : Fin 1) => finAll fun j => fs j z) C ∧
            (C.length : ℝ) ≤
              4 * (∑ j : Fin ν, ((Os j).length : ℝ)) +
                C_s * ((ν : ℝ) * Real.logb 2 (ν : ℝ)) ∧
            (circuitDepth C : ℝ) ≤
              4 * (∑ j : Fin ν, (circuitDepth (Os j) : ℝ)) +
                C_d * ((ν : ℝ) * Real.logb 2 (ν : ℝ)) := by
  refine ⟨1200, 1800, by norm_num, by norm_num, fun n ν m_o hν fs Os hOver hImpl => ?_⟩
  obtain ⟨C, hOverC, hImplC, hLen, hDep⟩ :=
    exists_sparse_toffoli_oracle fs Os hOver hImpl
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (ν : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hν_pos]; norm_num; exact_mod_cast hν
  have hclog : (Nat.clog 2 ν : ℝ) ≤ 2 * Real.logb 2 (ν : ℝ) := by
    linarith [nat_clog_le_logb_add_one hν]
  have hν_ge2 : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  refine ⟨C, hOverC, hImplC, ?_, ?_⟩
  · have hR : (C.length : ℝ) ≤
        4 * (∑ j : Fin ν, ((Os j).length : ℝ)) +
          (ν : ℝ) * (326 * (Nat.clog 2 ν : ℝ) + 460) + 3 := by
      exact_mod_cast hLen
    nlinarith
  · have hR : (circuitDepth C : ℝ) ≤
        4 * (∑ j : Fin ν, (circuitDepth (Os j) : ℝ)) +
          (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) + 3 := by
      exact_mod_cast hDep
    nlinarith


end Papers.arxiv_2607_28402
