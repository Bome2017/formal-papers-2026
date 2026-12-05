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

public import Papers.arxiv_2607_28402.LargeSpaceTradeoff
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth–Ancilla Tradeoffs for General & Reversible Oracles (`arXiv:2607.28402`, §4.3)

This module completes Section 4.3 of `arXiv:2607.28402`:

* `thm_general_tradeoff` (`thm:general_tradeoff`, `main.tex:71-73, 344-360`)
* `cor_reversible_tradeoff` (`cor:reversible_tradeoff`, `main.tex:76-78, 364-370`)
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private theorem fin_ne'' {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem boolZ2_false_eq : boolZ2 false = 0 := by
  have h := boolZ2_xor false false
  simp only [Bool.xor_false] at h
  have h0 : boolZ2 false + 0 = boolZ2 false + boolZ2 false := by rw [add_zero]; exact h
  exact (add_left_cancel h0).symm

/-! ### Theorem `thm:general_tradeoff` (`main.tex:71-73, 344-360`) -/

/-- Helper: depth-1 NOT layer on wires `{off + i : i < len, pat i = true}`. -/
private noncomputable def patNotLayer {N : ℕ} (off len : ℕ) (hlen : off + len ≤ N)
    (pat : Fin len → Bool) : Circuit N :=
  ((List.finRange len).filter fun i => pat i).map fun i =>
    notGate ⟨off + i.val, by have := i.isLt; omega⟩

private theorem isOver_patNotLayer {N : ℕ} (off len : ℕ) (hlen : off + len ≤ N)
    (pat : Fin len → Bool) : Circuit.IsOver nctGateSet (patNotLayer off len hlen pat) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  exact notGate_mem_nctGateSet _

private theorem patNotLayer_resources {N : ℕ} (off len : ℕ) (hlen : off + len ≤ N)
    (pat : Fin len → Bool) :
    (patNotLayer off len hlen pat).length ≤ len ∧
    circuitDepth (patNotLayer off len hlen pat) ≤ 1 := by
  unfold patNotLayer
  constructor
  · rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  · set active := (List.finRange len).filter fun i => pat i
    have hflat : active.map (fun i => notGate (N := N) ⟨off + i.val, by have := i.isLt; omega⟩) =
        active.flatMap fun i => [notGate ⟨off + i.val, by have := i.isLt; omega⟩] := by
      induction active with | nil => rfl | cons a l ih => simp [ih]
    rw [hflat]
    refine circuitDepth_flatMap_le_of_pairwise_disjoint _ _
      (fun _ _ => le_of_eq (circuitDepth_singleton _ (by simp))) ?_
    refine List.Pairwise.imp_of_mem ?_ ((List.nodup_finRange len).filter _)
    intro a b _ _ hne
    rw [circuitsDisjoint_iff, Finset.disjoint_left]
    intro q hq1 hq2
    rcases mem_circuitWires.mp hq1 with ⟨g1, hg1, hq1⟩
    rcases mem_circuitWires.mp hq2 with ⟨g2, hg2, hq2⟩
    rw [List.mem_singleton] at hg1 hg2; subst hg1; subst hg2
    rw [wireSet_notGate] at hq1 hq2
    simp only [Finset.mem_singleton] at hq1 hq2
    exact hne (Fin.ext (by have := congrArg Fin.val (hq1.symm.trans hq2); dsimp at this; omega))

private theorem computesClassical_patNotLayer {N : ℕ} (off len : ℕ) (hlen : off + len ≤ N)
    (pat : Fin len → Bool) :
    ComputesClassical (patNotLayer off len hlen pat)
      (fun u q =>
        if h : off ≤ q.val ∧ q.val < off + len then
          xor (u q) (pat ⟨q.val - off, by omega⟩)
        else u q) := by
  unfold patNotLayer
  suffices hlist : ∀ (l : List (Fin len)), l.Nodup →
      ComputesClassical (l.map fun i => notGate (N := N) ⟨off + i.val, by have := i.isLt; omega⟩)
        (fun u q =>
          if h : off ≤ q.val ∧ q.val < off + len then
            if (⟨q.val - off, by omega⟩ : Fin len) ∈ l then !u q else u q
          else u q) by
    rw [computesClassical_iff]; intro u
    rw [(hlist _ ((List.nodup_finRange len).filter _)).eval u]
    congr 1; funext q
    by_cases h : off ≤ q.val ∧ q.val < off + len
    · rw [dite_eq_left h, dite_eq_left h]
      cases hp : pat ⟨q.val - off, by omega⟩ <;> simp [List.mem_filter, List.mem_finRange, hp]
    · rw [dite_eq_right h, dite_eq_right h]
  intro l hl
  induction l with
  | nil =>
    rw [computesClassical_iff]; intro u
    have : (fun q : Fin N =>
        if h : off ≤ q.val ∧ q.val < off + len then
          if (⟨q.val - off, by omega⟩ : Fin len) ∈ ([] : List (Fin len)) then !u q else u q
        else u q) = u := by
      funext q; by_cases h : off ≤ q.val ∧ q.val < off + len <;> simp [h]
    rw [this]; exact computesClassical_nil.eval u
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    have hcomp := computesClassical_append
      (computesClassical_notGate (N := N) ⟨off + a.val, by have := a.isLt; omega⟩) (ih hl')
    rw [computesClassical_iff]; intro u
    rw [List.map_cons, ← List.singleton_append, hcomp.eval u]
    congr 1; funext q
    simp only [Function.comp_apply]
    by_cases h : off ≤ q.val ∧ q.val < off + len
    · rw [dite_eq_left h, dite_eq_left h]
      by_cases hqa : q = ⟨off + a.val, by have := a.isLt; omega⟩
      · have hfin : (⟨q.val - off, by omega⟩ : Fin len) = a :=
          Fin.ext (by have := congrArg Fin.val hqa; dsimp at this ⊢; omega)
        rw [hfin, ite_eq_right ha, ite_eq_left List.mem_cons_self]
        exact ((congrArg (Function.update u _ _) hqa).trans (Function.update_self _ _ _)).trans
          (congrArg Bool.not (congrArg u hqa.symm))
      · rw [Function.update_of_ne hqa]
        have hne : (⟨q.val - off, by omega⟩ : Fin len) ≠ a := fun he =>
          hqa (Fin.ext (by have := congrArg Fin.val he; dsimp at this ⊢; omega))
        by_cases hm : (⟨q.val - off, by omega⟩ : Fin len) ∈ l
        · simp [hm, List.mem_cons_of_mem a hm]
        · have hm' : ¬ (⟨q.val - off, by omega⟩ : Fin len) ∈ a :: l :=
            fun hh => (List.mem_cons.mp hh).elim hne hm
          simp [hm, hm']
    · rw [dite_eq_right h, dite_eq_right h]
      exact Function.update_of_ne
        (fun hh => h (by rw [hh]; exact ⟨by dsimp; omega, by have := a.isLt; dsimp; omega⟩)) _ _

/-- Helper: binary-integer encoding of a bitvector `b : Fin M → Bool` is `< 2^M`. -/
private theorem bitSum_lt : ∀ {M : ℕ} (b : Fin M → Bool),
    (∑ k : Fin M, if b k then 2 ^ k.val else 0) < 2 ^ M
  | 0, _ => by simp
  | M + 1, b => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have h1 := bitSum_lt (fun k : Fin M => b k.castSucc)
    have h2 : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by ring
    change (∑ k : Fin M, if b k.castSucc then 2 ^ k.val else 0) +
      (if b (Fin.last M) then 2 ^ M else 0) < 2 ^ (M + 1)
    cases b (Fin.last M) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Helper: bit `i` of the binary-integer encoding of `b : Fin M → Bool` recovers `b i`. -/
private theorem testBit_bitSum : ∀ {M : ℕ} (b : Fin M → Bool) (i : Fin M),
    (∑ k : Fin M, if b k then 2 ^ k.val else 0).testBit i.val = b i
  | 0, _, i => Fin.elim0 i
  | M + 1, b, i => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    set S' := ∑ k : Fin M, if b k.castSucc then 2 ^ k.val else 0
    have hSlt : S' < 2 ^ M := bitSum_lt (fun k : Fin M => b k.castSucc)
    have hadd : ((∑ k : Fin M, if b k.castSucc then 2 ^ k.castSucc.val else 0) +
        if b (Fin.last M) then 2 ^ M else 0) =
        if b (Fin.last M) then 2 ^ M + S' else S' := by
      change S' + (if b (Fin.last M) then 2 ^ M else 0) = _
      cases b (Fin.last M) <;> simp [Nat.add_comm]
    rw [hadd]
    by_cases hil : i.val < M
    · have hi_eq : i = (⟨i.val, hil⟩ : Fin M).castSucc := Fin.ext rfl
      cases hbl : b (Fin.last M)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hi_eq]; exact testBit_bitSum (fun k : Fin M => b k.castSucc) ⟨i.val, hil⟩
      · simp only [↓reduceIte, testBit_two_pow_add hSlt,
          show decide (i.val = M) = false by simp; omega, Bool.false_or]
        rw [hi_eq]; exact testBit_bitSum (fun k : Fin M => b k.castSucc) ⟨i.val, hil⟩
    · have hi_last : i = Fin.last M := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega)
      subst hi_last
      cases hbl : b (Fin.last M)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq, Fin.val_last, Nat.div_eq_of_lt hSlt]; rfl
      · simp only [↓reduceIte, testBit_two_pow_add hSlt,
          Fin.val_last, decide_true, Bool.true_or]

/-- Single pattern-term circuit using **only `1` clean ancilla** (for `p ≥ lupanovAncilla q + 3`,
`p ≥ 4`, `p + q = n`): toggles target `n` iff `x[0..p-1] = pat` and `fS(x[p..n-1]) = true`,
restoring the single clean ancilla `n + 1` to `false`. -/
private theorem exists_one_ancilla_pattern_term {n p q : ℕ} (hpq : p + q = n) (hq1 : 1 ≤ q)
    (hp4 : 4 ≤ p) (hp_anc : lupanovAncilla q + 3 ≤ p)
    (pat : Fin p → Bool) (fS : (Fin q → Bool) → Bool)
    {C_L D_L : ℝ}
    (hLup : ∃ Cq : Circuit (q + 1 + lupanovAncilla q),
      Circuit.IsOver nctGateSet Cq ∧
      ImplementsBooleanOracle (fun y (_ : Fin 1) => fS y) Cq ∧
      (Cq.length : ℝ) ≤ C_L * ((2 : ℝ) ^ q / (q : ℝ)) ∧
      (circuitDepth Cq : ℝ) ≤ D_L * (q : ℝ)) :
    ∃ Cterm : Circuit (n + 1 + 1),
      Circuit.IsOver nctGateSet Cterm ∧
      ImplementsBooleanOracle
        (fun x (_ : Fin 1) =>
          decide (∀ i : Fin p, x ⟨i.val, by omega⟩ = pat i) &&
            fS (fun j => x ⟨p + j.val, by omega⟩)) Cterm ∧
      (Cterm.length : ℝ) ≤ 660 * (p : ℝ) + 300 + 4 * C_L * ((2 : ℝ) ^ q / (q : ℝ)) ∧
      (circuitDepth Cterm : ℝ) ≤ 650 * (Nat.clog 2 (p + 2) : ℝ) + 300 + 4 * D_L * (q : ℝ) := by
  obtain ⟨Cq, hOverQ, hImplQ, hLenQ, hDepQ⟩ := hLup
  let N := n + 2
  -- Step 1: `CbootA` computes `A (wire n+1) ← A ⊕ (x₀ = pat 0 ∧ x₁ = pat 1 ∧ x₂ = pat 2)`
  -- using `x₃` as dirty ancilla via `barencoDirtyToffoli 3`.
  let eBoot3 : Fin 5 ↪ Fin N :=
    finEmb (fun i =>
      if i.val < 4 then ⟨i.val, by omega⟩ else ⟨n + 1, by omega⟩) (by
      intro a b hab
      have ha := a.isLt; have hb := b.isLt
      split_ifs at hab <;>
        (have hv := congrArg (Fin.val (n := N)) hab; dsimp at hv; exact Fin.ext (by omega)))
  let Cnot3 : Circuit N := patNotLayer 0 3 (by omega) (fun i => !pat ⟨i.val, by omega⟩)
  let CbootA : Circuit N := Cnot3 ++ Circuit.mapWires eBoot3 (barencoDirtyToffoli 3 le_rfl) ++ Cnot3
  have hOverBootA : Circuit.IsOver nctGateSet CbootA :=
    isOver_append (isOver_append (isOver_patNotLayer _ _ _ _)
      (isOver_mapWires _ (isOver_barencoDirtyToffoli 3 le_rfl))) (isOver_patNotLayer _ _ _ _)
  have hBootA_act : ComputesClassical CbootA
      (fun u => Function.update u ⟨n + 1, by omega⟩
        (xor (u ⟨n + 1, by omega⟩)
          (decide (∀ i : Fin 3, u ⟨i.val, by omega⟩ = pat ⟨i.val, by omega⟩)))) := by
    have h1 := computesClassical_patNotLayer (N := N) 0 3 (by omega)
      (fun i => !pat ⟨i.val, by omega⟩)
    have h2 := computesClassical_mapWires eBoot3 (computesClassical_barencoDirtyToffoli 3 le_rfl)
    have hcomp := computesClassical_append (computesClassical_append h1 h2) h1
    rw [computesClassical_iff]; intro u
    rw [hcomp.eval u]; congr 1; funext r
    simp only [Function.comp_apply]
    have he4 : eBoot3 ⟨4, by omega⟩ = ⟨n + 1, by omega⟩ := by
      ext; dsimp only [eBoot3]; rw [finEmb_apply]; simp
    have he_lt : ∀ i : Fin 3, eBoot3 ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := fun i => by
      ext; dsimp only [eBoot3]; rw [finEmb_apply]; simp [show i.val < 4 by have := i.isLt; omega]
    by_cases hr : r = ⟨n + 1, by omega⟩
    · subst hr
      simp only [show ¬ (0 ≤ n + 1 ∧ n + 1 < 0 + 3) by omega, ↓reduceDIte, Function.update_self]
      rw [← he4, glue_apply_emb, Function.update_self]
      simp only [he4, show ¬ (0 ≤ n + 1 ∧ n + 1 < 0 + 3) by omega, ↓reduceDIte]
      congr 1; apply Bool.eq_iff_iff.mpr
      rw [prefixAnd_eq_true_iff, decide_eq_true_eq]
      constructor
      · intro h i
        have hi := h i
        have hband : 0 ≤ i.val ∧ i.val < 0 + 3 := by have := i.isLt; omega
        simp only [Function.comp_apply, he_lt i] at hi
        rw [dite_eq_left hband] at hi
        simp only [Nat.sub_zero] at hi
        cases hpi : pat ⟨i.val, by omega⟩ <;> cases hui : u ⟨i.val, by omega⟩ <;>
          simp [hpi, hui] at hi ⊢
      · intro h i
        have hband : 0 ≤ i.val ∧ i.val < 0 + 3 := by have := i.isLt; omega
        simp only [Function.comp_apply, he_lt i]
        rw [dite_eq_left hband]
        simp only [Nat.sub_zero, h i]
        cases pat ⟨i.val, by omega⟩ <;> rfl
    · rw [Function.update_of_ne hr]
      have hglue_id : ∀ (v : Fin N → Bool) (b : Bool),
          glue eBoot3 (Function.update (v ∘ eBoot3) ⟨2 * 3 - 2, by omega⟩ b) v r = v r := by
        intro v b
        by_cases hmem : ∃ i, eBoot3 i = r
        · rcases hmem with ⟨i, rfl⟩
          have hne : i ≠ ⟨2 * 3 - 2, by omega⟩ := fun h => hr (by rw [h]; exact he4)
          rw [glue_apply_emb, Function.update_of_ne hne]; rfl
        · push Not at hmem; exact glue_of_not eBoot3 _ v hmem
      rw [hglue_id]
      by_cases h3 : 0 ≤ r.val ∧ r.val < 0 + 3
      · rw [dite_eq_left h3, dite_eq_left h3, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right h3, dite_eq_right h3]
  -- Step 2: Build inner circuit `V₀ : Circuit n` (lives on wires `0 .. n - 1`, avoiding `t` & `A`).
  -- `V₁`: flip `0, 1, 2` by `pat[0..2]` so when `A = 1`, `x₀ = x₁ = x₂ = false`.
  let V₁ : Circuit n := patNotLayer 0 3 (by omega) (fun i => pat ⟨i.val, by omega⟩)
  -- `V₂`: pattern-Toffoli on `x₃..x_{p-1}` (`p - 3` controls) on target `x₀`, ancilla `x₁`.
  obtain ⟨Cpat, hOverPat, hEvalPat, hLenPat, hDepPat⟩ :=
    exists_pattern_toffoli_one_ancilla (p - 3) (fun i => pat ⟨3 + i.val, by omega⟩)
  let ePat : Fin ((p - 3) + 2) ↪ Fin n :=
    finEmb (fun i =>
      if h1 : i.val < p - 3 then ⟨3 + i.val, by omega⟩
      else if h2 : i.val = p - 3 then ⟨0, by omega⟩
      else ⟨1, by omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; have := a.isLt; have := b.isLt;
         exact Fin.ext (by omega)))
  let V₂ : Circuit n := Circuit.mapWires ePat Cpat
  -- `W₀ : Circuit (n - 2)` lives on `x₁, x₃ .. x_{n-1}` (avoiding `x₀` and `x₂`!).
  -- Layout of `W₀` on `Fin (n - 2)`:
  --   `0`: target `x₁`,
  --   `1 .. p - 3`: `x₃ .. x_{p-1}` (`p - 3 ≥ lupanovAncilla q` wires),
  --   `p - 2 .. n - 3`: `x_p .. x_{n-1}` (`q` input wires).
  let eW : Fin (n - 2) ↪ Fin n :=
    finEmb (fun i =>
      if h0 : i.val = 0 then ⟨1, by omega⟩ else ⟨2 + i.val, by have := i.isLt; omega⟩) (by
      intro a b hab
      split_ifs at hab <;> (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let W₁ : Circuit (n - 2) := patNotLayer 1 (p - 3) (by omega) (fun i => pat ⟨3 + i.val, by omega⟩)
  let eQinW : Fin (q + 1 + lupanovAncilla q) ↪ Fin (n - 2) :=
    finEmb (fun i =>
      if h1 : i.val < q then ⟨p - 2 + i.val, by omega⟩
      else if h2 : i.val = q then ⟨0, by omega⟩
      else ⟨1 + (i.val - (q + 1)), by have := i.isLt; omega⟩) (by
      intro a b hab
      split_ifs at hab <;> (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let W₀ : Circuit (n - 2) := W₁ ++ Circuit.mapWires eQinW Cq
  have hOverW₀ : Circuit.IsOver nctGateSet W₀ :=
    isOver_append (isOver_patNotLayer _ _ _ _) (isOver_mapWires _ hOverQ)
  let W : Circuit n := Circuit.mapWires eW W₀
  let Vmid : Circuit n :=
    W ++ [toffoliGate ⟨0, by omega⟩ (eW ⟨0, by omega⟩) ⟨2, by omega⟩
      (fin_ne'' (by dsimp [eW]; rw [finEmb_apply]; simp))
      (fin_ne'' (by dsimp; omega))
      (fin_ne'' (by dsimp [eW]; rw [finEmb_apply]; simp))] ++ W.reverse
  let V₀ : Circuit n := V₁ ++ V₂ ++ Vmid
  have hOverV₀ : Circuit.IsOver nctGateSet V₀ :=
    isOver_append (isOver_append (isOver_patNotLayer _ _ _ _) (isOver_mapWires _ hOverPat))
      (isOver_append (isOver_append (isOver_mapWires _ hOverW₀)
        (isOver_toffoliGate _ _ _ _ _ _)) (isOver_reverse (isOver_mapWires _ hOverW₀)))
  let eV : Fin n ↪ Fin N :=
    finEmb (fun i => ⟨i.val, by omega⟩) (fun a b h => Fin.ext (congrArg (Fin.val (n := N)) h))
  let V : Circuit N := Circuit.mapWires eV V₀
  let Cterm : Circuit N :=
    CbootA ++ (V ++ [toffoliGate ⟨n + 1, by omega⟩ (eV ⟨2, by omega⟩) ⟨n, by omega⟩
      (fin_ne'' (by dsimp [eV]; rw [finEmb_apply]; dsimp; omega))
      (fin_ne'' (by dsimp; omega))
      (fin_ne'' (by dsimp [eV]; rw [finEmb_apply]; dsimp; omega))] ++ V.reverse) ++ CbootA.reverse
  have hOverTerm : Circuit.IsOver nctGateSet Cterm :=
    isOver_append (isOver_append hOverBootA
      (isOver_append (isOver_append (isOver_mapWires _ hOverV₀) (isOver_toffoliGate _ _ _ _ _ _))
        (isOver_reverse (isOver_mapWires _ hOverV₀)))) (isOver_reverse hOverBootA)
  refine ⟨Cterm, hOverTerm, ?_, ?_, ?_⟩
  · rw [implementsBooleanOracle_iff]; intro x t
    set w0 := padZero (n + 1) 1 (Fin.append x t)
    have hA0 : w0 ⟨n + 1, by omega⟩ = false := padZero_append_anc x t 0
    have hw0_in : ∀ i : Fin n, w0 ⟨i.val, by omega⟩ = x i := fun i => padZero_append_in x t i
    let p3 : Bool := decide (∀ i : Fin 3, x ⟨i.val, by omega⟩ = pat ⟨i.val, by omega⟩)
    let pRest : Bool :=
      decide (∀ i : Fin (p - 3), x ⟨3 + i.val, by omega⟩ = pat ⟨3 + i.val, by omega⟩)
    have hpat_split : decide (∀ i : Fin p, x ⟨i.val, by omega⟩ = pat i) = (p3 && pRest) := by
      apply Bool.eq_iff_iff.mpr
      simp only [p3, pRest, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h; exact ⟨fun i => h ⟨i.val, by omega⟩, fun i => h ⟨3 + i.val, by omega⟩⟩
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i.val < 3
        · exact h1 ⟨i.val, hi⟩
        · have h2i := h2 ⟨i.val - 3, by omega⟩
          have h1e : (⟨3 + (i.val - 3), by omega⟩ : Fin n) = ⟨i.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2e : (⟨3 + (i.val - 3), by omega⟩ : Fin p) = i :=
            Fin.ext (by dsimp; omega)
          rwa [h1e, h2e] at h2i
    let u1 := Function.update w0 ⟨n + 1, by omega⟩ p3
    have hBoot1 : Circuit.eval CbootA (ket w0) = ket u1 := by
      rw [hBootA_act.eval w0, hA0, Bool.false_xor]
      congr 1; congr 1; dsimp only [p3]; congr 1
      exact propext (forall_congr' fun i => by rw [hw0_in ⟨i.val, by omega⟩])
    have heV_notA : ∀ i : Fin n, eV i ≠ ⟨n + 1, by omega⟩ := fun i =>
      fin_ne'' (by dsimp [eV]; rw [finEmb_apply]; dsimp; have := i.isLt; omega)
    have heV_notT : ∀ i : Fin n, eV i ≠ ⟨n, by omega⟩ := fun i =>
      fin_ne'' (by dsimp [eV]; rw [finEmb_apply]; dsimp; have := i.isLt; omega)
    have hConjOut := eval_controlled_conj eV hOverV₀ ⟨n + 1, by omega⟩ ⟨2, by omega⟩ ⟨n, by omega⟩
      heV_notA heV_notT (fin_ne'' (by dsimp; omega)) u1
    simp only [Cterm, Circuit.eval_append]
    rw [hBoot1]
    cases hp3 : p3
    · have hu1A : u1 ⟨n + 1, by omega⟩ = false := by simp [u1, hp3]
      have hmid := hConjOut.1 hu1A
      simp only [Circuit.eval_append] at hmid
      rw [hmid, ← hBoot1, eval_reverse_eval_of_isOver_nct hOverBootA]
      dsimp only [w0]; congr 1; congr 1; congr 1; funext j
      rw [hpat_split, hp3, Bool.false_and, Bool.false_and, Bool.xor_false]
    · -- Active branch `p3 = true`: evaluate `V₀` on `u1 ∘ eV = x`!
      have hx3 : ∀ i : Fin 3, x ⟨i.val, by omega⟩ = pat ⟨i.val, by omega⟩ := by
        simpa [p3] using hp3
      have hu1_eV : u1 ∘ eV = x := by
        funext i
        have hei : eV i = ⟨i.val, by omega⟩ := by ext; dsimp only [eV]; rw [finEmb_apply]
        simp only [Function.comp_apply, hei, u1]
        rw [Function.update_of_ne (fin_ne'' (by dsimp; have := i.isLt; omega)), hw0_in i]
      let x1 : Fin n → Bool := fun i =>
        if i.val < 3 then false else x i
      have hV1_act : Circuit.eval V₁ (ket x) = ket x1 := by
        rw [(computesClassical_patNotLayer 0 3 (by omega) _).eval x]
        congr 1; funext i
        by_cases hi : i.val < 3
        · have hband : 0 ≤ i.val ∧ i.val < 0 + 3 := by omega
          rw [dite_eq_left hband]
          simp only [x1, hi, ↓reduceIte, Nat.sub_zero, hx3 ⟨i.val, hi⟩, Bool.xor_self]
        · have hnot : ¬ (0 ≤ i.val ∧ i.val < 0 + 3) := by omega
          rw [dite_eq_right hnot]; simp [x1, hi]
      let x2 : Fin n → Bool := Function.update x1 ⟨0, by omega⟩ pRest
      have hV2_act : Circuit.eval V₂ (ket x1) = ket x2 := by
        have hePat_0 : ePat ⟨p - 3, by omega⟩ = ⟨0, by omega⟩ := by
          ext; dsimp only [ePat]; rw [finEmb_apply]; simp
        have hePat_1 : ePat ⟨p - 3 + 1, by omega⟩ = ⟨1, by omega⟩ := by
          ext; dsimp only [ePat]; rw [finEmb_apply]; simp
        have hePat_lt : ∀ i : Fin (p - 3), ePat ⟨i.val, by omega⟩ = ⟨3 + i.val, by omega⟩ :=
          fun i => by ext; dsimp only [ePat]; rw [finEmb_apply]; simp [i.isLt]
        have hsub := hEvalPat (x1 ∘ ePat) (by
          simp only [Function.comp_apply, hePat_1, x1, show 1 < 3 by omega, ↓reduceIte])
        rw [eval_mapWires_ket ePat Cpat x1 _ hsub]
        congr 1; funext i
        have hdec : decide (∀ j : Fin (p - 3), (x1 ∘ ePat) ⟨j.val, by omega⟩ =
            pat ⟨3 + j.val, by omega⟩) = pRest := by
          dsimp only [pRest]; congr 1
          exact propext (forall_congr' fun j => by
            simp only [Function.comp_apply, hePat_lt j, x1,
              show ¬ (3 + j.val < 3) by omega, ↓reduceIte])
        dsimp only [x2]
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi
          rw [← hePat_0, glue_apply_emb, Function.update_self, Function.update_self, hdec]
          simp only [Function.comp_apply, hePat_0, x1, show 0 < 3 by omega, ↓reduceIte,
            Bool.false_xor]
        · rw [Function.update_of_ne hi]
          by_cases hmem : ∃ j, ePat j = i
          · rcases hmem with ⟨j, rfl⟩
            have hne : j ≠ ⟨p - 3, by omega⟩ := fun h => hi (by rw [h, hePat_0])
            rw [glue_apply_emb, Function.update_of_ne hne]; rfl
          · push Not at hmem; exact glue_of_not ePat _ x1 hmem
      have heW_not0 : ∀ i : Fin (n - 2), eW i ≠ ⟨0, by omega⟩ := fun i =>
        fin_ne'' (by
          dsimp only [eW]; rw [finEmb_apply]
          by_cases h : i.val = 0
          · simp [h]
          · simp [h])
      have heW_not2 : ∀ i : Fin (n - 2), eW i ≠ ⟨2, by omega⟩ := fun i =>
        fin_ne'' (by
          dsimp only [eW]; rw [finEmb_apply]
          by_cases h : i.val = 0
          · simp [h]
          · simp [h])
      have hConjIn := eval_controlled_conj eW hOverW₀ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩
        heW_not0 heW_not2 (fin_ne'' (by dsimp; omega)) x2
      let yFinal : Fin n → Bool :=
        Function.update x2 ⟨2, by omega⟩ (pRest && fS (fun j => x ⟨p + j.val, by omega⟩))
      have hVmid_act : Circuit.eval Vmid (ket x2) = ket yFinal := by
        cases hpr : pRest
        · have hx20 : x2 ⟨0, by omega⟩ = false := by simp [x2, hpr]
          rw [hConjIn.1 hx20]
          congr 1; dsimp only [yFinal]
          rw [hpr, Bool.false_and]
          have hx22 : x2 ⟨2, by omega⟩ = false := by
            dsimp only [x2]; rw [Function.update_of_ne (fin_ne'' (by dsimp; omega))]; simp [x1]
          rw [← hx22, Function.update_eq_self]
        · have hxRest : ∀ j : Fin (p - 3), x ⟨3 + j.val, by omega⟩ = pat ⟨3 + j.val, by omega⟩ := by
            simpa [pRest] using hpr
          have hx20 : x2 ⟨0, by omega⟩ = true := by simp [x2, hpr]
          let xSuff : Fin q → Bool := fun j => x ⟨p + j.val, by omega⟩
          let wIn1 : Fin (n - 2) → Bool := fun i =>
            if hi : i.val < p - 2 then false else x ⟨2 + i.val, by have := i.isLt; omega⟩
          have hW1_act : Circuit.eval W₁ (ket (x2 ∘ eW)) = ket wIn1 := by
            rw [(computesClassical_patNotLayer 1 (p - 3) (by omega) _).eval _]
            congr 1; funext i
            by_cases hi0 : i.val = 0
            · have hei : eW i = ⟨1, by omega⟩ := by
                ext; dsimp only [eW]; rw [finEmb_apply]; simp [hi0]
              have hnot : ¬ (1 ≤ i.val ∧ i.val < 1 + (p - 3)) := by omega
              rw [dite_eq_right hnot]
              simp only [Function.comp_apply, hei, x2, wIn1,
                show i.val < p - 2 by omega, ↓reduceDIte]
              rw [Function.update_of_ne (fin_ne'' (by dsimp; omega))]; simp [x1]
            · by_cases hi1 : i.val < p - 2
              · have hei : eW i = ⟨2 + i.val, by have := i.isLt; omega⟩ := by
                  ext; dsimp only [eW]; rw [finEmb_apply]; simp [hi0]
                have hband : 1 ≤ i.val ∧ i.val < 1 + (p - 3) := by omega
                rw [dite_eq_left hband]
                simp only [Function.comp_apply, hei, x2]
                rw [Function.update_of_ne (fin_ne'' (by dsimp; omega))]
                simp only [x1, show ¬ (2 + i.val < 3) by omega, ↓reduceIte, wIn1, hi1, ↓reduceDIte]
                have hxeq := hxRest ⟨i.val - 1, by omega⟩
                have hidx : (⟨3 + (i.val - 1), by omega⟩ : Fin n) =
                    ⟨2 + i.val, by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx] at hxeq; rw [hxeq, Bool.xor_self]
              · have hei : eW i = ⟨2 + i.val, by have := i.isLt; omega⟩ := by
                  ext; dsimp only [eW]; rw [finEmb_apply]; simp [hi0]
                have hnot : ¬ (1 ≤ i.val ∧ i.val < 1 + (p - 3)) := by omega
                rw [dite_eq_right hnot]
                simp only [Function.comp_apply, hei, x2]
                rw [Function.update_of_ne (fin_ne'' (by dsimp; omega))]
                simp only [x1, show ¬ (2 + i.val < 3) by omega, ↓reduceIte, wIn1, hi1, ↓reduceDIte]
          let wIn2 : Fin (n - 2) → Bool := Function.update wIn1 ⟨0, by omega⟩ (fS xSuff)
          have hW0_act : Circuit.eval W₀ (ket (x2 ∘ eW)) = ket wIn2 := by
            rw [Circuit.eval_append, hW1_act]
            have hcomp : wIn1 ∘ eQinW =
                padZero (q + 1) (lupanovAncilla q) (Fin.append xSuff (fun _ => false)) := by
              funext i
              by_cases h1 : i.val < q
              · have hi : eQinW i = ⟨p - 2 + i.val, by omega⟩ := by
                  ext; dsimp only [eQinW]; rw [finEmb_apply]; simp [h1]
                have hi' : i = ⟨i.val, by omega⟩ := rfl
                simp only [Function.comp_apply, hi, wIn1, show ¬ (p - 2 + i.val < p - 2) by omega,
                  ↓reduceDIte]
                conv_rhs => rw [hi']
                rw [padZero_append_in xSuff _ ⟨i.val, h1⟩]
                dsimp only [xSuff]; congr 1; ext; dsimp; omega
              · by_cases h2 : i.val = q
                · have hi : eQinW i = ⟨0, by omega⟩ := by
                    ext; dsimp only [eQinW]; rw [finEmb_apply]; simp [h2]
                  have hi' : i = ⟨q + (0 : Fin 1).val, by omega⟩ := Fin.ext (by dsimp; omega)
                  simp only [Function.comp_apply, hi, wIn1, show 0 < p - 2 by omega, ↓reduceDIte]
                  conv_rhs => rw [hi']; rw [padZero_append_out xSuff _ 0]
                · have hi : eQinW i = ⟨1 + (i.val - (q + 1)), by have := i.isLt; omega⟩ := by
                    ext; dsimp only [eQinW]; rw [finEmb_apply]; simp [h1, h2]
                  have hi' : i = ⟨q + 1 + (i.val - (q + 1)), by have := i.isLt; omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  simp only [Function.comp_apply, hi, wIn1,
                    show 1 + (i.val - (q + 1)) < p - 2 by have := i.isLt; omega, ↓reduceDIte]
                  conv_rhs => rw [hi']
                  rw [padZero_append_anc xSuff _ ⟨i.val - (q + 1), by have := i.isLt; omega⟩]
            have hsub := ((implementsBooleanOracle_iff _ _).mp hImplQ) xSuff (fun _ => false)
            rw [← hcomp] at hsub
            rw [eval_mapWires_ket eQinW Cq wIn1 _ hsub]
            congr 1; funext r
            have heQq : eQinW ⟨q, by omega⟩ = ⟨0, by omega⟩ := by
              ext; dsimp only [eQinW]; rw [finEmb_apply]; simp
            dsimp only [wIn2]
            by_cases hr : r = ⟨0, by omega⟩
            · subst hr
              rw [← heQq, glue_apply_emb, Function.update_self]
              have hq0 : (⟨q, by omega⟩ : Fin (q + 1 + lupanovAncilla q)) =
                  ⟨q + (0 : Fin 1).val, by omega⟩ := Fin.ext (by simp)
              rw [hq0, padZero_append_out xSuff _ 0, Bool.false_xor]
            · rw [Function.update_of_ne hr]
              by_cases hmem : ∃ i, eQinW i = r
              · rcases hmem with ⟨i, rfl⟩
                rw [glue_apply_emb]
                have hne : i ≠ ⟨q, by omega⟩ := fun h => hr (by rw [h, heQq])
                have hval : i.val ≠ q := fun h => hne (Fin.ext h)
                by_cases h1 : i.val < q
                · have hi1 : eQinW i = ⟨p - 2 + i.val, by omega⟩ := by
                    ext; dsimp only [eQinW]; rw [finEmb_apply]; simp [h1]
                  have hi' : i = ⟨i.val, by omega⟩ := rfl
                  rw [hi1]; conv_lhs => rw [hi']
                  rw [padZero_append_in xSuff _ ⟨i.val, h1⟩]
                  simp only [wIn1, show ¬ (p - 2 + i.val < p - 2) by omega, ↓reduceDIte, xSuff]
                  congr 1; ext; dsimp; omega
                · have hi1 : eQinW i = ⟨1 + (i.val - (q + 1)), by have := i.isLt; omega⟩ := by
                    ext; dsimp only [eQinW]; rw [finEmb_apply]; simp [h1, hval]
                  have hi' : i = ⟨q + 1 + (i.val - (q + 1)), by have := i.isLt; omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hi1]; conv_lhs => rw [hi']
                  rw [padZero_append_anc xSuff _ ⟨i.val - (q + 1), by have := i.isLt; omega⟩]
                  simp [wIn1, show 1 + (i.val - (q + 1)) < p - 2 by have := i.isLt; omega]
              · push Not at hmem; exact glue_of_not eQinW _ wIn1 hmem
          rw [hConjIn.2 wIn2 hx20 hW0_act]
          congr 1; dsimp only [yFinal, wIn2]
          have hx22 : x2 ⟨2, by omega⟩ = false := by
            dsimp only [x2]; rw [Function.update_of_ne (fin_ne'' (by dsimp; omega))]; simp [x1]
          rw [hx22, Bool.false_xor, Function.update_self, hpr, Bool.true_and]
      have hV0_act : Circuit.eval V₀ (ket (u1 ∘ eV)) = ket yFinal := by
        change Circuit.eval ((V₁ ++ V₂) ++ Vmid) (ket (u1 ∘ eV)) = ket yFinal
        rw [hu1_eV, Circuit.eval_append (V₁ ++ V₂) Vmid, Circuit.eval_append V₁ V₂,
          hV1_act, hV2_act, hVmid_act]
      have hu1A : u1 ⟨n + 1, by omega⟩ = true := by simp [u1, hp3]
      have hmid := hConjOut.2 yFinal hu1A hV0_act
      simp only [Circuit.eval_append] at hmid
      rw [hmid]
      have hy2 : yFinal ⟨2, by omega⟩ = (pRest && fS (fun j => x ⟨p + j.val, by omega⟩)) := by
        dsimp only [yFinal]; rw [Function.update_self]
      have hu1t : u1 ⟨n, by omega⟩ = t 0 := by
        dsimp only [u1]
        rw [Function.update_of_ne (fin_ne'' (by dsimp; omega))]
        exact padZero_append_out x t 0
      rw [hy2, hu1t]
      let t' : Fin 1 → Bool := fun _ =>
        xor (t 0) (decide (∀ i : Fin p, x ⟨i.val, by omega⟩ = pat i) &&
          fS (fun j => x ⟨p + j.val, by omega⟩))
      have hupd_eq : Function.update u1 ⟨n, by omega⟩
            (xor (t 0) (pRest && fS (fun j => x ⟨p + j.val, by omega⟩))) =
          Function.update (padZero (n + 1) 1 (Fin.append x t')) ⟨n + 1, by omega⟩ p3 := by
        funext r
        by_cases hrn : r = ⟨n, by omega⟩
        · subst hrn
          have hn0 : (⟨n, by omega⟩ : Fin (n + 1 + 1)) = ⟨n + (0 : Fin 1).val, by omega⟩ :=
            Fin.ext rfl
          rw [Function.update_self, Function.update_of_ne (fin_ne'' (by dsimp; omega)),
            hn0, padZero_append_out x t' 0]
          dsimp only [t']; rw [hpat_split, hp3, Bool.true_and]
        · rw [Function.update_of_ne hrn]
          by_cases hra : r = ⟨n + 1, by omega⟩
          · subst hra; simp [u1]
          · simp only [u1, Function.update_of_ne hra, w0]
            have hlt : r.val < n := by
              have := r.isLt
              have h1 : r.val ≠ n := fun h => hrn (Fin.ext h)
              have h2 : r.val ≠ n + 1 := fun h => hra (Fin.ext h)
              omega
            rw [padZero_append_in x t ⟨r.val, hlt⟩, padZero_append_in x t' ⟨r.val, hlt⟩]
      have hBoot2 : Circuit.eval CbootA (ket (padZero (n + 1) 1 (Fin.append x t'))) =
          ket (Function.update (padZero (n + 1) 1 (Fin.append x t')) ⟨n + 1, by omega⟩ p3) := by
        have hn1 : (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) =
            ⟨n + 1 + (0 : Fin 1).val, by omega⟩ := Fin.ext rfl
        rw [hBootA_act.eval _, hn1, padZero_append_anc x t' 0, Bool.false_xor]
        congr 1; congr 1; dsimp only [p3]; congr 1
        exact propext (forall_congr' fun i => by rw [padZero_append_in x t' ⟨i.val, by omega⟩])
      rw [hupd_eq, ← hBoot2, eval_reverse_eval_of_isOver_nct hOverBootA]
      congr 1; funext r
      have ht_eq : (fun j : Fin 1 => xor (t j)
          (decide (∀ i : Fin p, x ⟨i.val, by omega⟩ = pat i) &&
            fS (fun j => x ⟨p + j.val, by omega⟩))) = t' := by
        funext j; fin_cases j; rfl
      rw [ht_eq]
  -- Size bound on `Cterm`:
  · have hBootLen : CbootA.length ≤ 10 := by
      have h1 : Cnot3.length ≤ 3 := (patNotLayer_resources (N := N) 0 3 (by omega)
        (fun i => !pat ⟨i.val, by omega⟩)).1
      have h2 := (barencoDirtyToffoli_resources 3 le_rfl).1
      simp only [CbootA, List.length_append, Circuit.mapWires, List.length_map]; omega
    have hV1Len : V₁.length ≤ 3 := (patNotLayer_resources 0 3 (by omega) _).1
    have hV2Len : V₂.length ≤ 162 * (p - 3) + 64 := by
      simpa [V₂, Circuit.mapWires] using hLenPat
    have hW1Len : W₁.length ≤ p - 3 := (patNotLayer_resources 1 (p - 3) (by omega) _).1
    have hWLen : (W.length : ℝ) ≤ (p : ℝ) + C_L * ((2 : ℝ) ^ q / (q : ℝ)) := by
      have h1 : W.length = W₁.length + Cq.length := by
        simp [W, W₀, Circuit.mapWires]
      have h2 : (W₁.length : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : W₁.length ≤ p)
      rw [h1, Nat.cast_add]; linarith
    have hVLen : (V.length : ℝ) ≤ 3 + (162 * (p : ℝ) + 64) + 2 * (W.length : ℝ) + 1 := by
      have h1 : V.length = V₁.length + V₂.length + (W.length + 1 + W.length) := by
        simp [V, V₀, Vmid, Circuit.mapWires]; omega
      have h2 : (V₂.length : ℝ) ≤ 162 * (p : ℝ) + 64 := by
        exact_mod_cast (by omega : V₂.length ≤ 162 * p + 64)
      have h3 : (V₁.length : ℝ) ≤ 3 := by exact_mod_cast hV1Len
      rw [h1]; push_cast; linarith
    have hTot : (Cterm.length : ℝ) = 2 * CbootA.length + 2 * V.length + 1 := by
      have : Cterm.length = 2 * CbootA.length + 2 * V.length + 1 := by
        simp [Cterm]; omega
      exact_mod_cast this
    have hBL : (CbootA.length : ℝ) ≤ 10 := by exact_mod_cast hBootLen
    linarith
  -- Depth bound on `Cterm`:
  · have hBootDep : circuitDepth CbootA ≤ 6 := by
      have h1 : circuitDepth Cnot3 ≤ 1 := (patNotLayer_resources (N := N) 0 3 (by omega)
        (fun i => !pat ⟨i.val, by omega⟩)).2
      have h2 : circuitDepth (Circuit.mapWires eBoot3 (barencoDirtyToffoli 3 le_rfl)) ≤ 4 := by
        rw [circuitDepth_mapWires]; exact (barencoDirtyToffoli_resources 3 le_rfl).2
      have d1 := circuitDepth_append_le
        (Cnot3 ++ Circuit.mapWires eBoot3 (barencoDirtyToffoli 3 le_rfl)) Cnot3
      have d2 := circuitDepth_append_le Cnot3
        (Circuit.mapWires eBoot3 (barencoDirtyToffoli 3 le_rfl))
      dsimp only [CbootA]; omega
    have hV1Dep : circuitDepth V₁ ≤ 1 := (patNotLayer_resources 0 3 (by omega) _).2
    have hV2Dep : circuitDepth V₂ ≤ 160 * Nat.clog 2 (p + 2) + 66 := by
      have hclog : Nat.clog 2 ((p - 3) + 2) ≤ Nat.clog 2 (p + 2) :=
        Nat.clog_mono_right 2 (by omega)
      dsimp only [V₂]; rw [circuitDepth_mapWires]; omega
    have hWDep : (circuitDepth W : ℝ) ≤ 1 + D_L * (q : ℝ) := by
      have h1 : circuitDepth W = circuitDepth W₀ := circuitDepth_mapWires eW W₀
      have h2 : circuitDepth W₀ ≤ circuitDepth W₁ + circuitDepth (Circuit.mapWires eQinW Cq) :=
        circuitDepth_append_le _ _
      have h3 : circuitDepth W₁ ≤ 1 := (patNotLayer_resources 1 (p - 3) (by omega) _).2
      have h4 : circuitDepth (Circuit.mapWires eQinW Cq) = circuitDepth Cq :=
        circuitDepth_mapWires eQinW Cq
      have h5 : (circuitDepth W : ℝ) ≤ 1 + (circuitDepth Cq : ℝ) := by
        rw [h1]; exact_mod_cast (by omega : circuitDepth W₀ ≤ 1 + circuitDepth Cq)
      linarith
    have hVmidDep : (circuitDepth Vmid : ℝ) ≤ 2 * (circuitDepth W : ℝ) + 1 := by
      have hr : circuitDepth W.reverse = circuitDepth W :=
        circuitDepth_reverse W (arity_pos_of_isOver_nct (isOver_mapWires eW hOverW₀))
      have dt : circuitDepth [toffoliGate (N := n) ⟨0, by omega⟩ (eW ⟨0, by omega⟩) ⟨2, by omega⟩
          (fin_ne'' (by dsimp [eW]; rw [finEmb_apply]; simp)) (fin_ne'' (by dsimp; omega))
          (fin_ne'' (by dsimp [eW]; rw [finEmb_apply]; simp))] = 1 :=
        circuitDepth_singleton _ (by simp)
      have hsub : circuitDepth Vmid ≤ 2 * circuitDepth W + 1 := by
        have h1 : circuitDepth Vmid ≤ circuitDepth W + 1 + circuitDepth W.reverse := by
          dsimp only [Vmid]
          exact (circuitDepth_append_le _ _).trans
            (Nat.add_le_add_right ((circuitDepth_append_le _ _).trans (by rw [dt])) _)
        omega
      exact_mod_cast hsub
    have hVDep : (circuitDepth V : ℝ) ≤
        1 + (160 * (Nat.clog 2 (p + 2) : ℝ) + 66) + (circuitDepth Vmid : ℝ) := by
      have h1 : circuitDepth V = circuitDepth V₀ := circuitDepth_mapWires eV V₀
      have d1 := circuitDepth_append_le (V₁ ++ V₂) Vmid
      have d2 := circuitDepth_append_le V₁ V₂
      have h2 : (circuitDepth V : ℝ) ≤ (circuitDepth V₁ : ℝ) + (circuitDepth V₂ : ℝ) +
          (circuitDepth Vmid : ℝ) := by
        rw [h1]; exact_mod_cast (d1.trans (Nat.add_le_add_right d2 _))
      have h1R : (circuitDepth V₁ : ℝ) ≤ 1 := by exact_mod_cast hV1Dep
      have h2R : (circuitDepth V₂ : ℝ) ≤ 160 * (Nat.clog 2 (p + 2) : ℝ) + 66 := by
        exact_mod_cast hV2Dep
      linarith
    have hTot : (circuitDepth Cterm : ℝ) ≤ 2 * circuitDepth CbootA + 2 * circuitDepth V + 1 := by
      have hr1 : circuitDepth CbootA.reverse = circuitDepth CbootA :=
        circuitDepth_reverse CbootA (arity_pos_of_isOver_nct hOverBootA)
      have hr2 : circuitDepth V.reverse = circuitDepth V :=
        circuitDepth_reverse V (arity_pos_of_isOver_nct (isOver_mapWires eV hOverV₀))
      have dt : circuitDepth [toffoliGate (N := N) ⟨n + 1, by omega⟩ (eV ⟨2, by omega⟩)
          ⟨n, by omega⟩ (fin_ne'' (by dsimp [eV]; rw [finEmb_apply]; dsimp; omega))
          (fin_ne'' (by dsimp; omega))
          (fin_ne'' (by dsimp [eV]; rw [finEmb_apply]; dsimp; omega))] = 1 :=
        circuitDepth_singleton _ (by simp)
      have hsub : circuitDepth Cterm ≤ 2 * circuitDepth CbootA + 2 * circuitDepth V + 1 := by
        have h1 : circuitDepth Cterm ≤
            circuitDepth CbootA + (circuitDepth V + 1 + circuitDepth V.reverse) +
              circuitDepth CbootA.reverse := by
          dsimp only [Cterm]
          refine (circuitDepth_append_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (circuitDepth_append_le _ _).trans (Nat.add_le_add_left ?_ _)
          refine (circuitDepth_append_le _ _).trans (Nat.add_le_add_right ?_ _)
          exact (circuitDepth_append_le _ _).trans (by rw [dt])
        omega
      exact_mod_cast hsub
    have hBD : (circuitDepth CbootA : ℝ) ≤ 6 := by exact_mod_cast hBootDep
    linarith

/-- Single-bit `thm_general_tradeoff` for `64 ≤ n` and `1 ≤ m < n` (proved via `m = 1`
conditionally clean ancillas and padded to `m`). -/
private theorem general_tradeoff_small_space (n m : ℕ) (hn64 : 64 ≤ n) (hm1 : 1 ≤ m) (hmn : m < n)
    (f : (Fin n → Bool) → Bool)
    {C_L D_L : ℝ} (hCL : 0 < C_L) (hDL : 0 < D_L)
    (hLup : ∀ (r : ℕ), 1 ≤ r → ∀ g : (Fin r → Bool) → Bool,
      ∃ Cr : Circuit (r + 1 + lupanovAncilla r),
        Circuit.IsOver nctGateSet Cr ∧
        ImplementsBooleanOracle (fun y (_ : Fin 1) => g y) Cr ∧
        (Cr.length : ℝ) ≤ C_L * ((2 : ℝ) ^ r / (r : ℝ)) ∧
        (circuitDepth Cr : ℝ) ≤ D_L * (r : ℝ)) :
    ∃ C : Circuit (n + 1 + m),
      Circuit.IsOver nctGateSet C ∧
      ImplementsBooleanOracle (fun x (_ : Fin 1) => f x) C ∧
      (C.length : ℝ) ≤
        11 * (660 * 512 + 300 + 4 * C_L) * ((2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) ∧
      (circuitDepth C : ℝ) ≤
        1024 * (650 * 12 + 300 + 4 * D_L) * ((2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by
  -- Pick maximal `q ≥ 1` with `lupanovAncilla q + q + 3 ≤ n`.
  have hS1 : lupanovAncilla 1 + 1 + 3 ≤ n := by
    have : lupanovAncilla 1 = 9 := by rw [lupanovAncilla_eq]; norm_num
    omega
  let S := (Finset.Icc 1 n).filter fun r => lupanovAncilla r + r + 3 ≤ n
  have hSne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hS1⟩⟩
  let q := S.max' hSne
  have hqmem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqmem.1).1
  have hq_ok : lupanovAncilla q + q + 3 ≤ n := hqmem.2
  have hqn : q < n := by omega
  have hq_next : n < lupanovAncilla (q + 1) + (q + 1) + 3 := by
    by_contra hle; push Not at hle
    have : q + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
    have := Finset.le_max' S (q + 1) this; omega
  let p := n - q
  have hpq : p + q = n := by omega
  have hp_anc : lupanovAncilla q + 3 ≤ p := by omega
  have hp4 : 4 ≤ p := by have := lupanovAncilla_ge_self q; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
  have hlognm_pos : 0 < Real.logb 2 ((n + m : ℕ) : ℝ) := by
    have hge2 : (2 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + m)
    have h1 : (1 : ℝ) ≤ Real.logb 2 ((n + m : ℕ) : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hnm_pos, Real.rpow_one]; exact hge2
    linarith
  -- Key bound: `n ≤ 256 * (2^q / q)`!
  have hn_le_q : (n : ℝ) ≤ 256 * ((2 : ℝ) ^ q / (q : ℝ)) := by
    have hq1_le : q + 1 ≤ lupanovAncilla (q + 1) := lupanovAncilla_ge_self (q + 1)
    have hstep1 : (n : ℝ) ≤ 2 * ((lupanovAncilla (q + 1) + 5 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (lupanovAncilla (q + 1) + 5))
    have hstep2 := lupanovAncilla_le_mul_div (q + 1) (by omega)
    have hstep3 : (2 : ℝ) ^ (q + 1) / ((q + 1 : ℕ) : ℝ) ≤ 2 * ((2 : ℝ) ^ q / (q : ℝ)) := by
      rw [pow_succ, mul_div_assoc', div_le_div_iff₀ (by positivity) hq_pos]
      have hqle : (q : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q ≤ q + 1)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q]
    linarith
  have hnm_le_q : ((n + m : ℕ) : ℝ) ≤ 512 * ((2 : ℝ) ^ q / (q : ℝ)) := by
    have : ((n + m : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + m ≤ 2 * n)
    linarith
  have hlognm_le_q : Real.logb 2 ((n + m : ℕ) : ℝ) ≤ 11 * (q : ℝ) := by
    have hpow : ((n + m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q + 9) := by
      have h1 : (2 : ℝ) ^ q / (q : ℝ) ≤ (2 : ℝ) ^ q :=
        div_le_self (by positivity) (by exact_mod_cast hq1)
      calc ((n + m : ℕ) : ℝ) ≤ 512 * ((2 : ℝ) ^ q / (q : ℝ)) := hnm_le_q
        _ ≤ 512 * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (2 : ℝ) ^ (q + 9) := by rw [pow_add]; norm_num; ring
    have h2 : Real.logb 2 ((n + m : ℕ) : ℝ) ≤ ((q + 9 : ℕ) : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hnm_pos]; exact_mod_cast hpow
    have h2' : ((q + 9 : ℕ) : ℝ) = (q : ℝ) + 9 := by push_cast; ring
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith
  have hclog_p : (Nat.clog 2 (p + 2) : ℝ) ≤ 12 * (q : ℝ) := by
    have hp2 : p + 2 ≤ 2 ^ (q + 9) := by
      have hp2R : (p + 2 : ℝ) ≤ (2 : ℝ) ^ (q + 9) := by
        have h1 : (2 : ℝ) ^ q / (q : ℝ) ≤ (2 : ℝ) ^ q :=
          div_le_self (by positivity) (by exact_mod_cast hq1)
        have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast Nat.one_le_two_pow (n := q)
        have hpn : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : p ≤ n)
        calc (p + 2 : ℝ) ≤ 256 * (2 : ℝ) ^ q + 2 * (2 : ℝ) ^ q := by linarith
          _ ≤ 512 * (2 : ℝ) ^ q := by linarith
          _ = (2 : ℝ) ^ (q + 9) := by rw [pow_add]; norm_num; ring
      exact_mod_cast hp2R
    have h2 : Nat.clog 2 (p + 2) ≤ q + 9 := (Nat.clog_le_iff_le_pow (by omega)).mpr hp2
    have h2R : (Nat.clog 2 (p + 2) : ℝ) ≤ (q : ℝ) + 9 := by exact_mod_cast h2
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith
  have h2p_mul_q : (2 : ℝ) ^ p * (q : ℝ) ≤ 512 * ((2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hnm_pos]
    have hmq : ((n + m : ℕ) : ℝ) * (q : ℝ) ≤ 512 * (2 : ℝ) ^ q := by
      rwa [mul_div_assoc', le_div_iff₀ hq_pos] at hnm_le_q
    calc (2 : ℝ) ^ p * (q : ℝ) * ((n + m : ℕ) : ℝ) =
          (2 : ℝ) ^ p * (((n + m : ℕ) : ℝ) * (q : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ p * (512 * (2 : ℝ) ^ q) := mul_le_mul_of_nonneg_left hmq (by positivity)
      _ = 512 * ((2 : ℝ) ^ p * (2 : ℝ) ^ q) := by ring
      _ = 512 * (2 : ℝ) ^ n := by rw [← pow_add, hpq]
  -- Enumerate all `2^p` patterns `s : Fin (2 ^ p)` with `1` ancilla!
  let patOf : Fin (2 ^ p) → Fin p → Bool := fun s i => s.val.testBit i.val
  let fS : Fin (2 ^ p) → (Fin q → Bool) → Bool := fun s y =>
    f (fun i => if hi : i.val < p then patOf s ⟨i.val, hi⟩ else y ⟨i.val - p, by omega⟩)
  have hTerms : ∀ s : Fin (2 ^ p),
      ∃ Ct : Circuit (n + 1 + 1),
        Circuit.IsOver nctGateSet Ct ∧
        ImplementsBooleanOracle
          (fun x (_ : Fin 1) =>
            decide (∀ i : Fin p, x ⟨i.val, by omega⟩ = patOf s i) &&
              fS s (fun j => x ⟨p + j.val, by omega⟩)) Ct ∧
        (Ct.length : ℝ) ≤ 660 * (p : ℝ) + 300 + 4 * C_L * ((2 : ℝ) ^ q / (q : ℝ)) ∧
        (circuitDepth Ct : ℝ) ≤ 650 * (Nat.clog 2 (p + 2) : ℝ) + 300 + 4 * D_L * (q : ℝ) :=
    fun s => exists_one_ancilla_pattern_term hpq hq1 hp4 hp_anc (patOf s) (fS s)
      (hLup q hq1 (fS s))
  choose Cs hOverS hImplS hLenS hDepS using hTerms
  let C1 := (List.finRange (2 ^ p)).flatMap Cs
  have hOverC1 : Circuit.IsOver nctGateSet C1 := isOver_flatMap _ _ fun s _ => hOverS s
  have hImplC1 : ImplementsBooleanOracle (fun x (_ : Fin 1) => f x) C1 := by
    have hfold := implementsBooleanOracle_fold_xor _ Cs hImplS
    rw [implementsBooleanOracle_iff] at hfold ⊢
    intro x t
    rw [hfold x t]
    congr 1; congr 1; congr 1; funext j; congr 1
    let xPref : Fin p → Bool := fun i => x ⟨i.val, by omega⟩
    let s0 : Fin (2 ^ p) := ⟨∑ i : Fin p, if xPref i then 2 ^ i.val else 0, bitSum_lt xPref⟩
    have hs0_bit : ∀ i : Fin p, patOf s0 i = xPref i := testBit_bitSum xPref
    apply boolZ2_injective
    rw [boolZ2_finXor, Finset.sum_eq_single s0]
    · have hdec : decide (∀ i : Fin p, x ⟨i.val, by omega⟩ = patOf s0 i) = true :=
        decide_eq_true fun i => (hs0_bit i).symm
      rw [hdec, Bool.true_and]
      congr 1; dsimp only [fS]; congr 1; funext i
      by_cases hi : i.val < p
      · simp only [hi, ↓reduceDIte, hs0_bit ⟨i.val, hi⟩, xPref]
      · simp only [hi, ↓reduceDIte]; congr 1; ext; dsimp; omega
    · intro s _ hne
      have hnot : ¬ ∀ i : Fin p, x ⟨i.val, by omega⟩ = patOf s i := by
        intro hall; apply hne; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < p
        · have h1 := hall ⟨k, hk⟩
          have h2 := hs0_bit ⟨k, hk⟩
          exact h1.symm.trans h2.symm
        · have h1 : s.val < 2 ^ k :=
            lt_of_lt_of_le s.isLt (Nat.pow_le_pow_right (by omega) (by omega))
          have h2 : s0.val < 2 ^ k :=
            lt_of_lt_of_le s0.isLt (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
      rw [decide_eq_false hnot, Bool.false_and, boolZ2_false_eq]
    · intro h; exact absurd (Finset.mem_univ s0) h
  obtain ⟨C, hOverC, hImplC, hLenC, hDepC⟩ :=
    implementsBooleanOracle_padAncilla hm1 hOverC1 hImplC1
  refine ⟨C, hOverC, hImplC, ?_, ?_⟩
  · rw [hLenC]
    have hsum : (C1.length : ℝ) ≤ (2 : ℝ) ^ p *
        (660 * (p : ℝ) + 300 + 4 * C_L * ((2 : ℝ) ^ q / (q : ℝ))) := by
      have h1 : (C1.length : ℝ) = ∑ s : Fin (2 ^ p), ((Cs s).length : ℝ) := by
        dsimp only [C1]
        rw [List.length_flatMap, Nat.cast_list_sum, List.map_map, ← Fin.sum_univ_def]
        rfl
      rw [h1]
      calc ∑ s : Fin (2 ^ p), ((Cs s).length : ℝ)
          ≤ ∑ _s : Fin (2 ^ p), (660 * (p : ℝ) + 300 + 4 * C_L * ((2 : ℝ) ^ q / (q : ℝ))) :=
            Finset.sum_le_sum fun s _ => hLenS s
        _ = (2 : ℝ) ^ p * (660 * (p : ℝ) + 300 + 4 * C_L * ((2 : ℝ) ^ q / (q : ℝ))) := by
            simp; ring
    have h1_le_div : (1 : ℝ) ≤ (2 : ℝ) ^ q / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos, one_mul]; exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := q))
    have hp_le : (p : ℝ) ≤ 512 * ((2 : ℝ) ^ q / (q : ℝ)) := by
      have : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : p ≤ n)
      linarith
    have hper : 660 * (p : ℝ) + 300 + 4 * C_L * ((2 : ℝ) ^ q / (q : ℝ)) ≤
        (660 * 512 + 300 + 4 * C_L) * ((2 : ℝ) ^ q / (q : ℝ)) := by nlinarith
    have htot : (C1.length : ℝ) ≤ (660 * 512 + 300 + 4 * C_L) * ((2 : ℝ) ^ n / (q : ℝ)) := by
      calc (C1.length : ℝ)
          ≤ (2 : ℝ) ^ p * ((660 * 512 + 300 + 4 * C_L) * ((2 : ℝ) ^ q / (q : ℝ))) :=
            hsum.trans (mul_le_mul_of_nonneg_left hper (by positivity))
        _ = (660 * 512 + 300 + 4 * C_L) * (((2 : ℝ) ^ p * (2 : ℝ) ^ q) / (q : ℝ)) := by ring
        _ = (660 * 512 + 300 + 4 * C_L) * ((2 : ℝ) ^ n / (q : ℝ)) := by rw [← pow_add, hpq]
    have hq_log : (2 : ℝ) ^ n / (q : ℝ) ≤
        11 * ((2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hq_pos hlognm_pos]
      calc (2 : ℝ) ^ n * Real.logb 2 ((n + m : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * (11 * (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hlognm_le_q (by positivity)
        _ = 11 * (2 : ℝ) ^ n * (q : ℝ) := by ring
    calc (C1.length : ℝ) ≤ (660 * 512 + 300 + 4 * C_L) * ((2 : ℝ) ^ n / (q : ℝ)) := htot
      _ ≤ (660 * 512 + 300 + 4 * C_L) *
            (11 * ((2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hq_log (by positivity)
      _ = 11 * (660 * 512 + 300 + 4 * C_L) * ((2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) := by
          ring
  · rw [hDepC]
    have hsum : (circuitDepth C1 : ℝ) ≤ (2 : ℝ) ^ p *
        (650 * (Nat.clog 2 (p + 2) : ℝ) + 300 + 4 * D_L * (q : ℝ)) := by
      have hd := circuitDepth_flatMap_le_sum (List.finRange (2 ^ p)) Cs
      have h1 : (circuitDepth C1 : ℝ) ≤ ∑ s : Fin (2 ^ p), (circuitDepth (Cs s) : ℝ) := by
        have hR : (circuitDepth C1 : ℝ) ≤
            (((List.finRange (2 ^ p)).map fun s => circuitDepth (Cs s)).sum : ℕ) := by
          exact_mod_cast hd
        rw [Nat.cast_list_sum, List.map_map, ← Fin.sum_univ_def] at hR; exact hR
      calc (circuitDepth C1 : ℝ) ≤ ∑ s : Fin (2 ^ p), (circuitDepth (Cs s) : ℝ) := h1
        _ ≤ ∑ _s : Fin (2 ^ p),
              (650 * (Nat.clog 2 (p + 2) : ℝ) + 300 + 4 * D_L * (q : ℝ)) :=
            Finset.sum_le_sum fun s _ => hDepS s
        _ = (2 : ℝ) ^ p * (650 * (Nat.clog 2 (p + 2) : ℝ) + 300 + 4 * D_L * (q : ℝ)) := by
            simp; ring
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hper : 650 * (Nat.clog 2 (p + 2) : ℝ) + 300 + 4 * D_L * (q : ℝ) ≤
        (650 * 12 + 300 + 4 * D_L) * (q : ℝ) := by nlinarith
    calc (circuitDepth C1 : ℝ)
        ≤ (2 : ℝ) ^ p * ((650 * 12 + 300 + 4 * D_L) * (q : ℝ)) :=
          hsum.trans (mul_le_mul_of_nonneg_left hper (by positivity))
      _ = (650 * 12 + 300 + 4 * D_L) * ((2 : ℝ) ^ p * (q : ℝ)) := by ring
      _ ≤ (650 * 12 + 300 + 4 * D_L) * (512 * ((2 : ℝ) ^ n / ((n + m : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h2p_mul_q (by positivity)
      _ ≤ 1024 * (650 * 12 + 300 + 4 * D_L) * ((2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by
          have : 0 ≤ (650 * 12 + 300 + 4 * D_L) * ((2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by positivity
          linarith

/-- **Theorem (`thm:general_tradeoff`, `main.tex:71-73, 344-360`)**:
For any upper-bound constant `c_max > 0`, any Boolean function `f : (Fin n → Bool) → (Fin b → Bool)`
(`n ≥ 1`, `b ≥ 1`) with `1 ≤ m ≤ c_max · 2^n / n` clean ancillas can be implemented over
`nctGateSet` in `O(b · 2^n / log₂(n + m))` size and `O(b · 2^n / (n + m))` depth. -/
theorem thm_general_tradeoff (c_max : ℝ) (hc : 0 < c_max) :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧
      ∀ (n b m : ℕ), 1 ≤ n → 1 ≤ b → 1 ≤ m → (m : ℝ) ≤ c_max * ((2 : ℝ) ^ n / (n : ℝ)) →
        ∀ f : (Fin n → Bool) → (Fin b → Bool),
          ∃ C : Circuit (n + b + m),
            Circuit.IsOver nctGateSet C ∧
            ImplementsBooleanOracle f C ∧
            (C.length : ℝ) ≤ C_s * ((b : ℝ) * (2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) ∧
            (circuitDepth C : ℝ) ≤ C_d * ((b : ℝ) * (2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by
  obtain ⟨C_lg, D_lg, hClg, hDlg, hLarge⟩ := lem_general_tradeoff_large_space c_max hc
  obtain ⟨C_L, D_L, hCL, hDL, hLup⟩ := thm_general_optimal_size
  let C_sm_sp : ℝ := 11 * (660 * 512 + 300 + 4 * C_L)
  let D_sm_sp : ℝ := 1024 * (650 * 12 + 300 + 4 * D_L)
  let C_bdd : ℝ := (162 * 64 + 64) * (65 + max 0 (Real.logb 2 (1 + c_max)))
  let D_bdd : ℝ := (160 * 7 + 66) * (64 + c_max * (2 : ℝ) ^ 64)
  refine ⟨max (max (2 * C_lg) C_sm_sp) C_bdd, max (max (2 * D_lg) D_sm_sp) D_bdd,
    by positivity, by positivity, fun n b m hn hb hm hm_ub f => ?_⟩
  -- Prove single-bit bound per `j : Fin b`, then combine via multi-bit composition.
  have hSingle : ∀ j : Fin b,
      ∃ Cj : Circuit (n + 1 + m),
        Circuit.IsOver nctGateSet Cj ∧
        ImplementsBooleanOracle (fun x (_ : Fin 1) => f x j) Cj ∧
        (Cj.length : ℝ) ≤
          max (max (2 * C_lg) C_sm_sp) C_bdd *
            ((2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) ∧
        (circuitDepth Cj : ℝ) ≤
          max (max (2 * D_lg) D_sm_sp) D_bdd *
            ((2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by
    intro j
    let fj : (Fin n → Bool) → Bool := fun x => f x j
    have hnm_ge2 : 2 ≤ n + m := by omega
    have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
    have hlognm_pos : 0 < Real.logb 2 ((n + m : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ Real.logb 2 ((n + m : ℕ) : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hnm_pos]; norm_num; exact_mod_cast hnm_ge2
      linarith
    by_cases hn64 : n < 64
    · -- Bounded `n < 64`: enumerate all `2^n` patterns with `exists_pattern_toffoli_one_ancilla n`!
      let patOf : Fin (2 ^ n) → Fin n → Bool := fun s i => s.val.testBit i.val
      have hOne : ∀ s : Fin (2 ^ n),
          ∃ Ct : Circuit (n + 1 + 1),
            Circuit.IsOver nctGateSet Ct ∧
            ImplementsBooleanOracle
              (fun x (_ : Fin 1) =>
                decide (∀ i : Fin n, x i = patOf s i) && fj (patOf s)) Ct ∧
            Ct.length ≤ 162 * n + 64 ∧ circuitDepth Ct ≤ 160 * Nat.clog 2 (n + 2) + 66 := by
        intro s
        by_cases hval : fj (patOf s) = true
        · obtain ⟨Ct, hOv, hEv, hL, hD⟩ := exists_pattern_toffoli_one_ancilla n (patOf s)
          refine ⟨Ct, hOv, ?_, hL, hD⟩
          rw [implementsBooleanOracle_iff]; intro x t
          rw [hEv _ (padZero_append_anc x t 0)]
          congr 1; funext r
          by_cases hrn : r = ⟨n, by omega⟩
          · subst hrn
            have hn0 : (⟨n, by omega⟩ : Fin (n + 1 + 1)) = ⟨n + (0 : Fin 1).val, by omega⟩ :=
              Fin.ext rfl
            rw [Function.update_self, hn0, padZero_append_out x t 0, padZero_append_out x _ 0,
              hval, Bool.and_true]
            simp_rw [padZero_append_in x t]
          · rw [Function.update_of_ne hrn]
            by_cases hlt : r.val < n
            · rw [padZero_append_in x t ⟨r.val, hlt⟩, padZero_append_in x _ ⟨r.val, hlt⟩]
            · have hra : r = ⟨n + 1 + (0 : Fin 1).val, by omega⟩ := Fin.ext (by
                have hlt' := r.isLt
                have hne : r.val ≠ n := fun h => hrn (Fin.ext h)
                change r.val = n + 1 + 0; omega)
              rw [hra, padZero_append_anc x t 0, padZero_append_anc x _ 0]
        · have hf0 : fj (patOf s) = false := Bool.eq_false_iff.mpr hval
          refine ⟨[], isOver_nil _, ?_, by simp, by simp [circuitDepth_nil]⟩
          rw [implementsBooleanOracle_iff]; intro x t
          simp only [Circuit.eval_nil, hf0, Bool.and_false, Bool.xor_false]
      choose Ts hOverT hImplT hLenT hDepT using hOne
      let C1 := (List.finRange (2 ^ n)).flatMap Ts
      have hImplC1 : ImplementsBooleanOracle (fun x (_ : Fin 1) => fj x) C1 := by
        have hfold := implementsBooleanOracle_fold_xor _ Ts hImplT
        rw [implementsBooleanOracle_iff] at hfold ⊢
        intro x t; rw [hfold x t]
        congr 1; congr 1; congr 1; funext j'; congr 1
        let s0 : Fin (2 ^ n) := ⟨∑ i : Fin n, if x i then 2 ^ i.val else 0, bitSum_lt x⟩
        have hs0 : ∀ i : Fin n, patOf s0 i = x i := testBit_bitSum x
        apply boolZ2_injective
        rw [boolZ2_finXor, Finset.sum_eq_single s0]
        · have hd : decide (∀ i : Fin n, x i = patOf s0 i) = true :=
            decide_eq_true fun i => (hs0 i).symm
          rw [hd, Bool.true_and, show patOf s0 = x from funext hs0]
        · intro s _ hne
          have hnot : ¬ ∀ i : Fin n, x i = patOf s i := by
            intro hall; apply hne; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < n
            · exact (hall ⟨k, hk⟩).symm.trans (hs0 ⟨k, hk⟩).symm
            · have h1 : s.val < 2 ^ k :=
                lt_of_lt_of_le s.isLt (Nat.pow_le_pow_right (by omega) (by omega))
              have h2 : s0.val < 2 ^ k :=
                lt_of_lt_of_le s0.isLt (Nat.pow_le_pow_right (by omega) (by omega))
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
          rw [decide_eq_false hnot, Bool.false_and, boolZ2_false_eq]
        · intro h; exact absurd (Finset.mem_univ s0) h
      obtain ⟨Cj, hOverJ, hImplJ, hLenJ, hDepJ⟩ :=
        implementsBooleanOracle_padAncilla hm (isOver_flatMap _ _ fun s _ => hOverT s) hImplC1
      refine ⟨Cj, hOverJ, hImplJ, ?_, ?_⟩
      · rw [hLenJ]
        have hlen1 : C1.length ≤ 2 ^ n * (162 * 64 + 64) := by
          dsimp only [C1]; rw [List.length_flatMap]
          calc ((List.finRange (2 ^ n)).map fun s => (Ts s).length).sum
              ≤ ((List.finRange (2 ^ n)).map fun _ : Fin (2 ^ n) => 162 * 64 + 64).sum :=
                List.sum_le_sum fun s _ => (hLenT s).trans (by omega)
            _ = 2 ^ n * (162 * 64 + 64) := by simp
        have hnm_le : ((n + m : ℕ) : ℝ) ≤ (1 + c_max) * (2 : ℝ) ^ 64 := by
          have hm1' : (m : ℝ) ≤ c_max * (2 : ℝ) ^ 64 := by
            refine hm_ub.trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt hc))
            calc (2 : ℝ) ^ n / (n : ℝ) ≤ (2 : ℝ) ^ n :=
                  div_le_self (by positivity) (by exact_mod_cast hn)
              _ ≤ (2 : ℝ) ^ 64 := by
                  exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n ≤ 64)
          have hn1' : (n : ℝ) ≤ (2 : ℝ) ^ 64 := by
            have : n ≤ 2 ^ 64 := by omega
            exact_mod_cast this
          push_cast; linarith
        have hlog_bd : Real.logb 2 ((n + m : ℕ) : ℝ) ≤
            65 + max 0 (Real.logb 2 (1 + c_max)) := by
          calc Real.logb 2 ((n + m : ℕ) : ℝ) ≤ Real.logb 2 ((1 + c_max) * (2 : ℝ) ^ 64) :=
                Real.logb_le_logb_of_le (by norm_num) hnm_pos hnm_le
            _ = Real.logb 2 (1 + c_max) + Real.logb 2 ((2 : ℝ) ^ 64) :=
                Real.logb_mul (by positivity) (by positivity)
            _ = Real.logb 2 (1 + c_max) + 64 := by
                rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
            _ ≤ 65 + max 0 (Real.logb 2 (1 + c_max)) := by
                linarith [le_max_right (0 : ℝ) (Real.logb 2 (1 + c_max))]
        have h1 : (C1.length : ℝ) ≤ C_bdd * ((2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hlognm_pos]
          have hlenR : (C1.length : ℝ) ≤ (2 : ℝ) ^ n * (162 * 64 + 64) := by exact_mod_cast hlen1
          calc (C1.length : ℝ) * Real.logb 2 ((n + m : ℕ) : ℝ)
              ≤ (2 : ℝ) ^ n * (162 * 64 + 64) * (65 + max 0 (Real.logb 2 (1 + c_max))) :=
                mul_le_mul hlenR hlog_bd (le_of_lt hlognm_pos) (by positivity)
            _ = C_bdd * (2 : ℝ) ^ n := by dsimp only [C_bdd]; ring
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · rw [hDepJ]
        have hclog7 : Nat.clog 2 (n + 2) ≤ 7 :=
          (Nat.clog_le_iff_le_pow (by omega)).mpr (by norm_num; omega)
        have hdep1 : circuitDepth C1 ≤ 2 ^ n * (160 * 7 + 66) := by
          refine (circuitDepth_flatMap_le_sum (List.finRange (2 ^ n)) Ts).trans ?_
          calc ((List.finRange (2 ^ n)).map fun s => circuitDepth (Ts s)).sum
              ≤ ((List.finRange (2 ^ n)).map fun _ : Fin (2 ^ n) => 160 * 7 + 66).sum :=
                List.sum_le_sum fun s _ => (hDepT s).trans (by omega)
            _ = 2 ^ n * (160 * 7 + 66) := by simp
        have hnm_le : ((n + m : ℕ) : ℝ) ≤ 64 + c_max * (2 : ℝ) ^ 64 := by
          have hm1' : (m : ℝ) ≤ c_max * (2 : ℝ) ^ 64 := by
            refine hm_ub.trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt hc))
            calc (2 : ℝ) ^ n / (n : ℝ) ≤ (2 : ℝ) ^ n :=
                  div_le_self (by positivity) (by exact_mod_cast hn)
              _ ≤ (2 : ℝ) ^ 64 := by
                  exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n ≤ 64)
          have hn1' : (n : ℝ) ≤ 64 := by exact_mod_cast (by omega : n ≤ 64)
          push_cast; linarith
        have h1 : (circuitDepth C1 : ℝ) ≤ D_bdd * ((2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hnm_pos]
          have hdepR : (circuitDepth C1 : ℝ) ≤ (2 : ℝ) ^ n * (160 * 7 + 66) := by
            exact_mod_cast hdep1
          calc (circuitDepth C1 : ℝ) * ((n + m : ℕ) : ℝ)
              ≤ (2 : ℝ) ^ n * (160 * 7 + 66) * (64 + c_max * (2 : ℝ) ^ 64) :=
                mul_le_mul hdepR hnm_le (le_of_lt hnm_pos) (by positivity)
            _ = D_bdd * (2 : ℝ) ^ n := by dsimp only [D_bdd]; ring
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · have hn64' : 64 ≤ n := by omega
      by_cases hnm : n ≤ m
      · obtain ⟨Cj, hOverJ, hImplJ, hLenJ, hDepJ⟩ := hLarge n m (by omega) hnm hm_ub fj
        refine ⟨Cj, hOverJ, hImplJ, ?_, ?_⟩
        · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hlogm_ge1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) hm_pos]; norm_num
            exact_mod_cast (by omega : 2 ≤ m)
          have hlog_cmp : Real.logb 2 ((n + m : ℕ) : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
            have h1 : ((n + m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
              exact_mod_cast (by omega : n + m ≤ 2 * m)
            calc Real.logb 2 ((n + m : ℕ) : ℝ) ≤ Real.logb 2 (2 * (m : ℝ)) :=
                  Real.logb_le_logb_of_le (by norm_num) hnm_pos h1
              _ = 1 + Real.logb 2 (m : ℝ) := by
                  rw [Real.logb_mul (by norm_num) (ne_of_gt hm_pos),
                    Real.logb_self_eq_one (by norm_num)]
              _ ≤ 2 * Real.logb 2 (m : ℝ) := by linarith
          have hdiv : (2 : ℝ) ^ n / Real.logb 2 (m : ℝ) ≤
              2 * ((2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hlognm_pos]
            calc (2 : ℝ) ^ n * Real.logb 2 ((n + m : ℕ) : ℝ)
                ≤ (2 : ℝ) ^ n * (2 * Real.logb 2 (m : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog_cmp (by positivity)
              _ = 2 * (2 : ℝ) ^ n * Real.logb 2 (m : ℝ) := by ring
          calc (Cj.length : ℝ) ≤ C_lg * ((2 : ℝ) ^ n / Real.logb 2 (m : ℝ)) := hLenJ
            _ ≤ C_lg * (2 * ((2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hdiv (le_of_lt hClg)
            _ = (2 * C_lg) * ((2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
                ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
        · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hdiv : (2 : ℝ) ^ n / (m : ℝ) ≤ 2 * ((2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by
            rw [mul_div_assoc', div_le_div_iff₀ hm_pos hnm_pos]
            have h1 : ((n + m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
              exact_mod_cast (by omega : n + m ≤ 2 * m)
            calc (2 : ℝ) ^ n * ((n + m : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * (2 * (m : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 2 * (2 : ℝ) ^ n * (m : ℝ) := by ring
          calc (circuitDepth Cj : ℝ) ≤ D_lg * ((2 : ℝ) ^ n / (m : ℝ)) := hDepJ
            _ ≤ D_lg * (2 * ((2 : ℝ) ^ n / ((n + m : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hdiv (le_of_lt hDlg)
            _ = (2 * D_lg) * ((2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
                ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
      · obtain ⟨Cj, hOverJ, hImplJ, hLenJ, hDepJ⟩ :=
          general_tradeoff_small_space n m hn64' hm (by omega) fj hCL hDL hLup
        refine ⟨Cj, hOverJ, hImplJ, ?_, ?_⟩
        · exact hLenJ.trans (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
        · exact hDepJ.trans (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  choose Cs hOverS hImplS hLenS hDepS using hSingle
  obtain ⟨C, hOverC, hImplC, hLenC, hDepC⟩ :=
    implementsBooleanOracle_multi_of_single f Cs hOverS hImplS
  refine ⟨C, hOverC, hImplC, ?_, ?_⟩
  · have h1 : (C.length : ℝ) = ∑ j : Fin b, ((Cs j).length : ℝ) := by
      rw [hLenC, Nat.cast_list_sum, List.map_map, ← Fin.sum_univ_def]; rfl
    rw [h1]
    calc ∑ j : Fin b, ((Cs j).length : ℝ)
        ≤ ∑ _j : Fin b, max (max (2 * C_lg) C_sm_sp) C_bdd *
            ((2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j _ => hLenS j
      _ = max (max (2 * C_lg) C_sm_sp) C_bdd *
            ((b : ℝ) * (2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) := by
          simp; ring
  · have h1 : (circuitDepth C : ℝ) ≤ ∑ j : Fin b, (circuitDepth (Cs j) : ℝ) := by
      have hR : (circuitDepth C : ℝ) ≤
          (((List.finRange b).map fun j => circuitDepth (Cs j)).sum : ℕ) := by
        exact_mod_cast hDepC
      rw [Nat.cast_list_sum, List.map_map, ← Fin.sum_univ_def] at hR; exact hR
    calc (circuitDepth C : ℝ) ≤ ∑ j : Fin b, (circuitDepth (Cs j) : ℝ) := h1
      _ ≤ ∑ _j : Fin b, max (max (2 * D_lg) D_sm_sp) D_bdd *
            ((2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j _ => hDepS j
      _ = max (max (2 * D_lg) D_sm_sp) D_bdd *
            ((b : ℝ) * (2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by
          simp; ring

/-! ### Corollary `cor:reversible_tradeoff` (`main.tex:76-78, 364-370`) -/

/-- **Corollary (`cor:reversible_tradeoff`, `main.tex:76-78, 364-370`)**:
For any upper-bound constant `c_max > 0`, any reversible (bijective) Boolean function
`f : (Fin n → Bool) → (Fin n → Bool)` (`n ≥ 1`) can be implemented in-place
over `nctGateSet` in `O(n · 2^n / log₂(n + m))` size and `O(n · 2^n / (n + m))` depth, with
`n + 1 ≤ m ≤ c_max · 2^n / n` clean ancillas. -/
theorem cor_reversible_tradeoff (c_max : ℝ) (hc : 0 < c_max) :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧
      ∀ (n m : ℕ), 1 ≤ n → n + 1 ≤ m → (m : ℝ) ≤ c_max * ((2 : ℝ) ^ n / (n : ℝ)) →
        ∀ f : (Fin n → Bool) → (Fin n → Bool), Function.Bijective f →
          ∃ C : Circuit (n + m),
            Circuit.IsOver nctGateSet C ∧
            (∀ x : Fin n → Bool, Circuit.eval C (ket (padZero n m x)) =
              ket (padZero n m (f x))) ∧
            (C.length : ℝ) ≤ C_s * ((n : ℝ) * (2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) ∧
            (circuitDepth C : ℝ) ≤ C_d * ((n : ℝ) * (2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by
  obtain ⟨C_tr, D_tr, hCtr, hDtr, hTrade⟩ := thm_general_tradeoff c_max hc
  let Lc : ℝ := 1 + max 0 (Real.logb 2 c_max)
  refine ⟨4 * C_tr + 3 * (Lc + 1), 4 * D_tr + 6 * c_max,
    by positivity, by positivity, fun n m hn hmn hm_ub f hbij => ?_⟩
  let m' := m - n
  have hm'1 : 1 ≤ m' := by omega
  have hm'_ub : (m' : ℝ) ≤ c_max * ((2 : ℝ) ^ n / (n : ℝ)) := by
    have : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m' ≤ m)
    exact this.trans hm_ub
  let fInv : (Fin n → Bool) → (Fin n → Bool) := (Equiv.ofBijective f hbij).symm
  have hfInv : ∀ x, fInv (f x) = x := fun x => (Equiv.ofBijective f hbij).symm_apply_apply x
  obtain ⟨Cf, hOverF, hImplF, hLenF, hDepF⟩ := hTrade n n m' hn hn hm'1 hm'_ub f
  obtain ⟨Ci, hOverI, hImplI, hLenI, hDepI⟩ := hTrade n n m' hn hn hm'1 hm'_ub fInv
  have hN : n + n + m' = n + m := by omega
  let e1 : Fin (n + n + m') ↪ Fin (n + m) :=
    finEmb (fun i => ⟨i.val, by have := i.isLt; omega⟩)
      (fun a b h => Fin.ext (congrArg (Fin.val (n := n + m)) h))
  let e2 : Fin (n + n + m') ↪ Fin (n + m) :=
    finEmb (fun i =>
      if h1 : i.val < n then ⟨n + i.val, by omega⟩
      else if h2 : i.val < 2 * n then ⟨i.val - n, by omega⟩
      else ⟨i.val, by have := i.isLt; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg (Fin.val (n := n + m)) hab; dsimp at hv; exact Fin.ext (by omega)))
  let eSw : Fin (2 * n) ↪ Fin (n + m) :=
    finEmb (fun i => ⟨i.val, by have := i.isLt; omega⟩)
      (fun a b h => Fin.ext (congrArg (Fin.val (n := n + m)) h))
  let C1 := Circuit.mapWires e1 Cf
  let C2 := Circuit.mapWires e2 Ci
  let Csw := Circuit.mapWires eSw (swapRegisterCircuit n)
  let C := C1 ++ C2 ++ Csw
  refine ⟨C, isOver_append (isOver_append (isOver_mapWires _ hOverF) (isOver_mapWires _ hOverI))
      (isOver_mapWires _ (isOver_swapRegisterCircuit n)), ?_, ?_, ?_⟩
  · intro x
    let z0 : Fin n → Bool := fun _ => false
    have hpad0 : padZero n m x ∘ e1 = padZero (n + n) m' (Fin.append x z0) := by
      funext i
      have hei : e1 i = ⟨i.val, by have := i.isLt; omega⟩ := by
        ext; dsimp only [e1]; rw [finEmb_apply]
      rw [Function.comp_apply, hei, padZero_apply]
      by_cases h1 : i.val < n
      · have hi' : i = ⟨i.val, by omega⟩ := rfl
        rw [dite_eq_left h1]; conv_rhs => rw [hi']; rw [padZero_append_in x z0 ⟨i.val, h1⟩]
      · rw [dite_eq_right h1]
        by_cases h2 : i.val < n + n
        · have hi' : i = ⟨n + (i.val - n), by omega⟩ := Fin.ext (by dsimp; omega)
          conv_rhs => rw [hi']; rw [padZero_append_out x z0 ⟨i.val - n, by omega⟩]; rfl
        · have hi' : i = ⟨n + n + (i.val - (n + n)), by have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp; omega)
          conv_rhs =>
            rw [hi']
            rw [padZero_append_anc x z0 ⟨i.val - (n + n), by have := i.isLt; omega⟩]
    let w1 : Fin (n + m) → Bool := fun q =>
      if h1 : q.val < n then x ⟨q.val, h1⟩
      else if h2 : q.val < 2 * n then f x ⟨q.val - n, by omega⟩
      else false
    have hStep1 : Circuit.eval C1 (ket (padZero n m x)) = ket w1 := by
      have hsub := ((implementsBooleanOracle_iff _ _).mp hImplF) x z0
      rw [← hpad0] at hsub
      rw [eval_mapWires_ket e1 Cf _ _ hsub]
      congr 1; funext q
      have hqe : q = e1 ⟨q.val, by have := q.isLt; omega⟩ := by
        ext; dsimp only [e1]; rw [finEmb_apply]
      conv_lhs => rw [hqe]; rw [glue_apply_emb]
      by_cases h1 : q.val < n
      · have hq1 : (⟨q.val, by have := q.isLt; omega⟩ : Fin (n + n + m')) = ⟨q.val, by omega⟩ := rfl
        rw [hq1, padZero_append_in x _ ⟨q.val, h1⟩]
        simp [w1, h1]
      · by_cases h2 : q.val < 2 * n
        · have hq1 : (⟨q.val, by have := q.isLt; omega⟩ : Fin (n + n + m')) =
              ⟨n + (q.val - n), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hq1, padZero_append_out x _ ⟨q.val - n, by omega⟩]
          simp [w1, h1, h2, z0]
        · have hq1 : (⟨q.val, by have := q.isLt; omega⟩ : Fin (n + n + m')) =
              ⟨n + n + (q.val - (n + n)), by have := q.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hq1, padZero_append_anc x _ ⟨q.val - (n + n), by have := q.isLt; omega⟩]
          simp [w1, h1, h2]
    have hw1_comp : w1 ∘ e2 = padZero (n + n) m' (Fin.append (f x) x) := by
      funext i
      by_cases h1 : i.val < n
      · have hi : e2 i = ⟨n + i.val, by omega⟩ := by
          ext; dsimp only [e2]; rw [finEmb_apply]; simp [h1]
        have hi' : i = ⟨i.val, by omega⟩ := rfl
        simp only [Function.comp_apply, hi, w1, show ¬ (n + i.val < n) by omega,
          show n + i.val < 2 * n by omega, ↓reduceDIte]
        conv_rhs => rw [hi']; rw [padZero_append_in (f x) x ⟨i.val, h1⟩]
        congr 1; ext; dsimp; omega
      · by_cases h2 : i.val < 2 * n
        · have hi : e2 i = ⟨i.val - n, by omega⟩ := by
            ext; dsimp only [e2]; rw [finEmb_apply]; simp [h1, h2]
          have hi' : i = ⟨n + (i.val - n), by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [Function.comp_apply, hi, w1, show i.val - n < n by omega, ↓reduceDIte]
          conv_rhs => rw [hi']; rw [padZero_append_out (f x) x ⟨i.val - n, by omega⟩]
        · have hi : e2 i = ⟨i.val, by have := i.isLt; omega⟩ := by
            ext; dsimp only [e2]; rw [finEmb_apply]; simp [h1, h2]
          have hi' : i = ⟨n + n + (i.val - (n + n)), by have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp; omega)
          simp only [Function.comp_apply, hi, w1, show ¬ i.val < n by omega,
            show ¬ i.val < 2 * n by omega, ↓reduceDIte]
          conv_rhs =>
            rw [hi']
            rw [padZero_append_anc (f x) x ⟨i.val - (n + n), by have := i.isLt; omega⟩]
    let w2 : Fin (n + m) → Bool := fun q =>
      if h1 : q.val < n then false
      else if h2 : q.val < 2 * n then f x ⟨q.val - n, by omega⟩
      else false
    have hStep2 : Circuit.eval C2 (ket w1) = ket w2 := by
      have hsub := ((implementsBooleanOracle_iff _ _).mp hImplI) (f x) x
      rw [← hw1_comp] at hsub
      rw [eval_mapWires_ket e2 Ci w1 _ hsub]
      congr 1; funext q
      by_cases h1 : q.val < n
      · have hqe : q = e2 ⟨n + q.val, by omega⟩ := by
          ext; dsimp only [e2]; rw [finEmb_apply]; dsimp
          split_ifs <;> (dsimp; omega)
        conv_lhs => rw [hqe]; rw [glue_apply_emb]
        rw [padZero_append_out (f x) _ ⟨q.val, h1⟩, hfInv x, Bool.xor_self]
        simp [w2, h1]
      · by_cases h2 : q.val < 2 * n
        · have hqe : q = e2 ⟨q.val - n, by omega⟩ := by
            ext; dsimp only [e2]; rw [finEmb_apply]; dsimp
            split_ifs <;> (dsimp; omega)
          conv_lhs => rw [hqe]; rw [glue_apply_emb]
          rw [padZero_append_in (f x) _ ⟨q.val - n, by omega⟩]
          simp [w2, h1, h2]
        · have hqe : q = e2 ⟨q.val, by have := q.isLt; omega⟩ := by
            ext; dsimp only [e2]; rw [finEmb_apply]; simp [h1, h2]
          conv_lhs => rw [hqe]; rw [glue_apply_emb]
          have hq' : (⟨q.val, by have := q.isLt; omega⟩ : Fin (n + n + m')) =
              ⟨n + n + (q.val - (n + n)), by have := q.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hq', padZero_append_anc (f x) _ ⟨q.val - (n + n), by have := q.isLt; omega⟩]
          simp [w2, h1, h2]
    rw [Circuit.eval_append, Circuit.eval_append, hStep1, hStep2,
      (computesClassical_mapWires eSw (computesClassical_swapRegisterCircuit n)).eval w2]
    congr 1; funext q
    rw [padZero_apply]
    by_cases h1 : q.val < n
    · have hqe : q = eSw ⟨q.val, by omega⟩ := by ext; dsimp only [eSw]; rw [finEmb_apply]
      conv_lhs => rw [hqe]; rw [glue_apply_emb]
      rw [dite_eq_left h1]
      have he2 : eSw ⟨n + q.val, by omega⟩ = ⟨n + q.val, by omega⟩ := by
        ext; dsimp only [eSw]; rw [finEmb_apply]
      simp only [Function.comp_apply, h1, ↓reduceDIte, he2, w2, show ¬ (n + q.val < n) by omega,
        show n + q.val < 2 * n by omega]
      congr 1; exact Fin.ext (by dsimp; omega)
    · by_cases h2 : q.val < 2 * n
      · have hqe : q = eSw ⟨q.val, by omega⟩ := by ext; dsimp only [eSw]; rw [finEmb_apply]
        conv_lhs => rw [hqe]; rw [glue_apply_emb]
        have he2 : eSw ⟨q.val - n, by omega⟩ = ⟨q.val - n, by omega⟩ := by
          ext; dsimp only [eSw]; rw [finEmb_apply]
        simp only [Function.comp_apply, show ¬ q.val < n by omega, ↓reduceDIte, he2, w2,
          show q.val - n < n by omega]
      · have hnot : ∀ i, eSw i ≠ q := fun i hi => by
          have hv := congrArg Fin.val hi; dsimp only [eSw] at hv; rw [finEmb_apply] at hv
          have := i.isLt; dsimp at hv; omega
        rw [glue_of_not eSw _ w2 hnot]
        simp [w2, h1, h2]
  -- Size & depth bounds: `n + m' = m`, `n + m < 2 * m`, `2 ≤ m`.
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
    have hlogm_ge1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hm_pos]; norm_num
      exact_mod_cast (by omega : 2 ≤ m)
    have hlog_cmp : Real.logb 2 ((n + m : ℕ) : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
      have h1 : ((n + m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n + m ≤ 2 * m)
      calc Real.logb 2 ((n + m : ℕ) : ℝ) ≤ Real.logb 2 (2 * (m : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hnm_pos h1
        _ = 1 + Real.logb 2 (m : ℝ) := by
            rw [Real.logb_mul (by norm_num) (ne_of_gt hm_pos), Real.logb_self_eq_one (by norm_num)]
        _ ≤ 2 * Real.logb 2 (m : ℝ) := by linarith
    have hlognm_pos : 0 < Real.logb 2 ((n + m : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ Real.logb 2 ((n + m : ℕ) : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hnm_pos]; norm_num
        exact_mod_cast (by omega : 2 ≤ n + m)
      linarith
    have heq_nm' : ((n + m' : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : n + m' = m)
    rw [heq_nm'] at hLenF hLenI
    have hdiv : (n : ℝ) * (2 : ℝ) ^ n / Real.logb 2 (m : ℝ) ≤
        2 * ((n : ℝ) * (2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hlognm_pos]
      calc (n : ℝ) * (2 : ℝ) ^ n * Real.logb 2 ((n + m : ℕ) : ℝ)
          ≤ (n : ℝ) * (2 : ℝ) ^ n * (2 * Real.logb 2 (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_cmp (by positivity)
        _ = 2 * ((n : ℝ) * (2 : ℝ) ^ n) * Real.logb 2 (m : ℝ) := by ring
    have hlognm_le : Real.logb 2 ((n + m : ℕ) : ℝ) ≤ (Lc + 1) * (2 : ℝ) ^ n := by
      have hm_le_pow : (m : ℝ) ≤ c_max * (2 : ℝ) ^ n := by
        refine hm_ub.trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt hc))
        exact div_le_self (by positivity) (by exact_mod_cast hn)
      have hnm_le : ((n + m : ℕ) : ℝ) ≤ 2 * c_max * (2 : ℝ) ^ n := by
        have : ((n + m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n + m ≤ 2 * m)
        linarith
      have h1 : Real.logb 2 ((n + m : ℕ) : ℝ) ≤ 1 + Real.logb 2 c_max + (n : ℝ) := by
        calc Real.logb 2 ((n + m : ℕ) : ℝ) ≤ Real.logb 2 (2 * c_max * (2 : ℝ) ^ n) :=
              Real.logb_le_logb_of_le (by norm_num) hnm_pos hnm_le
          _ = Real.logb 2 (2 * c_max) + Real.logb 2 ((2 : ℝ) ^ n) :=
              Real.logb_mul (by positivity) (by positivity)
          _ = (1 + Real.logb 2 c_max) + (n : ℝ) := by
              rw [Real.logb_mul (by norm_num) (ne_of_gt hc),
                Real.logb_self_eq_one (by norm_num), Real.logb_pow,
                Real.logb_self_eq_one (by norm_num), mul_one]
          _ = 1 + Real.logb 2 c_max + (n : ℝ) := by ring
      have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n))
      have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_two_pow (n := n)
      have hLc_nn : 0 ≤ Lc := by positivity
      calc Real.logb 2 ((n + m : ℕ) : ℝ) ≤ Lc * 1 + (n : ℝ) := by
            dsimp only [Lc]; linarith [le_max_right (0 : ℝ) (Real.logb 2 c_max)]
        _ ≤ Lc * (2 : ℝ) ^ n + (2 : ℝ) ^ n := by nlinarith
        _ = (Lc + 1) * (2 : ℝ) ^ n := by ring
    have hsw_bd : (3 * (n : ℝ)) ≤
        3 * (Lc + 1) * ((n : ℝ) * (2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hlognm_pos]
      calc 3 * (n : ℝ) * Real.logb 2 ((n + m : ℕ) : ℝ)
          ≤ 3 * (n : ℝ) * ((Lc + 1) * (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hlognm_le (by positivity)
        _ = 3 * (Lc + 1) * ((n : ℝ) * (2 : ℝ) ^ n) := by ring
    have hlenC : (C.length : ℝ) = Cf.length + Ci.length + 3 * n := by
      have h1 : C1.length = Cf.length := by simp [C1, Circuit.mapWires]
      have h2 : C2.length = Ci.length := by simp [C2, Circuit.mapWires]
      have h3 : Csw.length = 3 * n := by
        simpa [Csw, Circuit.mapWires] using (swapRegisterCircuit_resources n).1
      have : C.length = Cf.length + Ci.length + 3 * n := by
        simp only [C, List.length_append, h1, h2, h3]
      exact_mod_cast this
    rw [hlenC]
    nlinarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
    have heq_nm' : ((n + m' : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : n + m' = m)
    rw [heq_nm'] at hDepF hDepI
    have hdiv : (n : ℝ) * (2 : ℝ) ^ n / (m : ℝ) ≤
        2 * ((n : ℝ) * (2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hm_pos hnm_pos]
      have h1 : ((n + m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n + m ≤ 2 * m)
      calc (n : ℝ) * (2 : ℝ) ^ n * ((n + m : ℕ) : ℝ)
          ≤ (n : ℝ) * (2 : ℝ) ^ n * (2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * ((n : ℝ) * (2 : ℝ) ^ n) * (m : ℝ) := by ring
    have h3_bd : (3 : ℝ) ≤ 6 * c_max * ((n : ℝ) * (2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hnm_pos]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h1 : ((n + m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n + m ≤ 2 * m)
      have h2 : (m : ℝ) * (n : ℝ) ≤ c_max * (2 : ℝ) ^ n := by
        rwa [mul_div_assoc', le_div_iff₀ hn_pos] at hm_ub
      have h3 : (m : ℝ) ≤ c_max * ((n : ℝ) * (2 : ℝ) ^ n) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        calc (m : ℝ) ≤ (m : ℝ) * (n : ℝ) := le_mul_of_one_le_right (le_of_lt hm_pos) hn1
          _ ≤ c_max * (2 : ℝ) ^ n := h2
          _ ≤ c_max * ((n : ℝ) * (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hn1) (le_of_lt hc)
      linarith
    have hdepC : (circuitDepth C : ℝ) ≤ circuitDepth Cf + circuitDepth Ci + 3 := by
      have d1 := circuitDepth_append_le (C1 ++ C2) Csw
      have d2 := circuitDepth_append_le C1 C2
      have h1 : circuitDepth C1 = circuitDepth Cf := circuitDepth_mapWires e1 Cf
      have h2 : circuitDepth C2 = circuitDepth Ci := circuitDepth_mapWires e2 Ci
      have h3 : circuitDepth Csw ≤ 3 := by
        dsimp only [Csw]; rw [circuitDepth_mapWires]; exact (swapRegisterCircuit_resources n).2
      have : circuitDepth C ≤ circuitDepth Cf + circuitDepth Ci + 3 := by
        dsimp only [C]; omega
      exact_mod_cast this
    nlinarith

end Papers.arxiv_2607_28402
