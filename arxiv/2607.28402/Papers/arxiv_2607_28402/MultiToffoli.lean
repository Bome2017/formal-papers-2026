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

public import Papers.arxiv_2607_28402.Staircase
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Linear-Size Logarithmic-Depth Multi-Controlled Toffoli (`arXiv:2607.28402`, §2.2)

This module gives an unconditional proof under standard Lean axioms of `thm_toffoli`
(`thm:Toffoli`, `main.tex:185-187`, citing Nie–Zi–Sun 2024): any `n`-controlled Toffoli gate
(and its negated-control pattern variant `exists_pattern_toffoli_one_ancilla`) can be implemented
over `nctGateSet` in `O(n)` size, `O(log n)` depth, and `1` clean ancilla.
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

/-! ### Theorem `thm:Toffoli` (`main.tex:185-187`, citing Nie–Zi–Sun 2024) -/

private def finEmb' {m n : ℕ} (f : Fin m → Fin n) (h : ∀ a b, f a = f b → a = b) :
    Fin m ↪ Fin n := ⟨f, fun _ _ hab => h _ _ hab⟩

private theorem finEmb'_apply {m n : ℕ} (f : Fin m → Fin n) (h) (x : Fin m) :
    finEmb' f h x = f x := rfl

private theorem fin_ne {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab => h (congrArg Fin.val hab)

private theorem exists_toffoli_one_ancilla_mid (n : ℕ) (hn4 : 4 ≤ n) (hn64 : n < 64) :
    ∃ C : Circuit (n + 2),
      Circuit.IsOver nctGateSet C ∧
      (∀ (x : Fin (n + 2) → Bool), x ⟨n + 1, by omega⟩ = false →
        Circuit.eval C (ket x) =
          ket (Function.update x ⟨n, by omega⟩
            (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))))) ∧
      C.length ≤ 160 * n + 64 ∧
      circuitDepth C ≤ 160 * Nat.clog 2 (n + 2) + 64 := by
  let k₁ := n / 2
  let k₂ := n - k₁
  have hC1 : ∃ C₁ : Circuit (n + 2), Circuit.IsOver nctGateSet C₁ ∧
      ComputesClassical C₁ (fun x => Function.update x ⟨n + 1, by omega⟩
        (xor (x ⟨n + 1, by omega⟩) (prefixAnd x k₁ (by omega)))) ∧
      C₁.length ≤ 4 * k₁ ∧ circuitDepth C₁ ≤ 4 * k₁ := by
    by_cases hk1_2 : k₁ = 2
    · refine ⟨[toffoliGate ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n + 1, by omega⟩
          (by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega)
          (by intro h; have hv : (0 : ℕ) = n + 1 := congrArg Fin.val h; omega)
          (by intro h; have hv : (1 : ℕ) = n + 1 := congrArg Fin.val h; omega)],
        isOver_toffoliGate _ _ _ _ _ _, computesClassical_iff.mpr fun x => ?_,
        by simp; omega, ?_⟩
      · rw [(computesClassical_toffoliGate _ _ _ _ _ _).eval x]
        congr 1; congr 2
        apply Bool.eq_iff_iff.mpr
        rw [prefixAnd_eq_true_iff, Bool.and_eq_true]
        constructor
        · rintro ⟨h0, h1⟩ i
          have hi : i.val = 0 ∨ i.val = 1 := by omega
          rcases hi with h | h <;> simpa [h]
        · intro h
          exact ⟨h ⟨0, by omega⟩, h ⟨1, by omega⟩⟩
      · rw [circuitDepth_singleton _ (by simp)]; omega
    · have hk1_3 : 3 ≤ k₁ := by omega
      let e1 : Fin (2 * k₁ - 1) ↪ Fin (n + 2) :=
        finEmb' (fun i =>
          if h : i.val < 2 * k₁ - 2 then ⟨i.val, by omega⟩ else ⟨n + 1, by omega⟩) (by
          intro a b hab
          split_ifs at hab <;>
            (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
      refine ⟨Circuit.mapWires e1 (barencoDirtyToffoli k₁ hk1_3),
        isOver_mapWires e1 (isOver_barencoDirtyToffoli k₁ hk1_3),
        computesClassical_iff.mpr fun x => ?_,
        by have := (barencoDirtyToffoli_resources k₁ hk1_3).1; simp [Circuit.mapWires]; omega,
        by rw [circuitDepth_mapWires]; have := (barencoDirtyToffoli_resources k₁ hk1_3).2; omega⟩
      rw [(computesClassical_mapWires e1 (computesClassical_barencoDirtyToffoli k₁ hk1_3)).eval x]
      congr 1; funext q
      have helast : e1 ⟨2 * k₁ - 2, by omega⟩ = ⟨n + 1, by omega⟩ := by
        ext; dsimp only [e1]; rw [finEmb'_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
      by_cases hq : q = ⟨n + 1, by omega⟩
      · subst hq
        rw [← helast, glue_apply_emb, Function.update_self, Function.update_self]
        simp only [Function.comp_apply, helast]
        congr 1
        exact prefixAnd_congr (by omega) (by omega) fun i => by
          have hi : e1 ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
            ext; dsimp only [e1]; rw [finEmb'_apply]
            dsimp; split_ifs <;> first | rfl | (dsimp; omega)
          rw [Function.comp_apply, hi]
      · rw [Function.update_of_ne hq]
        by_cases hmem : ∃ i, e1 i = q
        · rcases hmem with ⟨i, rfl⟩
          have hne : i ≠ ⟨2 * k₁ - 2, by omega⟩ := fun h => hq (by rw [h, helast])
          rw [glue_apply_emb, Function.update_of_ne hne]; rfl
        · push Not at hmem; exact glue_of_not e1 _ x hmem
  have hk2_3 : 3 ≤ k₂ + 1 := by omega
  let e2 : Fin (2 * (k₂ + 1) - 1) ↪ Fin (n + 2) :=
    finEmb' (fun i =>
      if h1 : i.val < k₂ then ⟨k₁ + i.val, by omega⟩
      else if h2 : i.val = k₂ then ⟨n + 1, by omega⟩
      else if h3 : i.val < 2 * k₂ then ⟨i.val - (k₂ + 1), by omega⟩
      else ⟨n, by omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let C₂ := Circuit.mapWires e2 (barencoDirtyToffoli (k₂ + 1) hk2_3)
  have hC2_act : ComputesClassical C₂ (fun x => Function.update x ⟨n, by omega⟩
      (xor (x ⟨n, by omega⟩)
        (x ⟨n + 1, by omega⟩ && finAll (fun j : Fin k₂ => x ⟨k₁ + j.val, by omega⟩)))) := by
    rw [computesClassical_iff]
    intro x
    rw [(computesClassical_mapWires e2 (computesClassical_barencoDirtyToffoli (k₂ +
      1) hk2_3)).eval x]
    congr 1; funext q
    have helast : e2 ⟨2 * (k₂ + 1) - 2, by omega⟩ = ⟨n, by omega⟩ := by
      ext; dsimp only [e2]; rw [finEmb'_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
    by_cases hq : q = ⟨n, by omega⟩
    · subst hq
      rw [← helast, glue_apply_emb, Function.update_self, Function.update_self]
      simp only [Function.comp_apply, helast]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [prefixAnd_eq_true_iff, Bool.and_eq_true, finAll_eq_true_iff]
      constructor
      · intro h
        refine ⟨?_, fun j => ?_⟩
        · have := h ⟨k₂, by omega⟩
          have hek : e2 ⟨k₂, by omega⟩ = ⟨n + 1, by omega⟩ := by
            ext; dsimp only [e2]; rw [finEmb'_apply]
            dsimp; split_ifs <;> first | rfl | (dsimp; omega)
          simpa [hek] using this
        · have := h ⟨j.val, by omega⟩
          have hej : e2 ⟨j.val, by omega⟩ = ⟨k₁ + j.val, by omega⟩ := by
            ext; dsimp only [e2]; rw [finEmb'_apply]
            dsimp; split_ifs <;> first | rfl | (dsimp; omega)
          simpa [hej] using this
      · rintro ⟨ha, hj⟩ i
        by_cases hi : i.val < k₂
        · have hei : e2 ⟨i.val, by omega⟩ = ⟨k₁ + i.val, by omega⟩ := by
            ext; dsimp only [e2]; rw [finEmb'_apply]; simp [hi]
          simpa [hei] using hj ⟨i.val, hi⟩
        · have hei : e2 ⟨i.val, by omega⟩ = ⟨n + 1, by omega⟩ := by
            ext; dsimp only [e2]; rw [finEmb'_apply]
            dsimp; split_ifs <;> first | rfl | (dsimp; omega)
          simpa [hei] using ha
    · rw [Function.update_of_ne hq]
      by_cases hmem : ∃ i, e2 i = q
      · rcases hmem with ⟨i, rfl⟩
        have hne : i ≠ ⟨2 * (k₂ + 1) - 2, by omega⟩ := fun h => hq (by rw [h, helast])
        rw [glue_apply_emb, Function.update_of_ne hne]; rfl
      · push Not at hmem; exact glue_of_not e2 _ x hmem
  obtain ⟨C₁, hOver1, hAct1, hLen1, hDep1⟩ := hC1
  have hOver2 : Circuit.IsOver nctGateSet C₂ :=
    isOver_mapWires e2 (isOver_barencoDirtyToffoli (k₂ + 1) hk2_3)
  have hLen2 : C₂.length ≤ 4 * (k₂ + 1) - 8 := by
    have := (barencoDirtyToffoli_resources (k₂ + 1) hk2_3).1
    simp only [C₂, Circuit.mapWires, List.length_map]; omega
  have hDep2 : circuitDepth C₂ ≤ 4 * (k₂ + 1) - 8 := by
    rw [show circuitDepth C₂ = circuitDepth (barencoDirtyToffoli (k₂ + 1) hk2_3) from
      circuitDepth_mapWires e2 _]
    exact (barencoDirtyToffoli_resources (k₂ + 1) hk2_3).2
  have hAll := computesClassical_append (computesClassical_append hAct1 hC2_act) hAct1
  refine ⟨C₁ ++ C₂ ++ C₁, isOver_append (isOver_append hOver1 hOver2) hOver1,
    fun x hx_anc => ?_, ?_, ?_⟩
  · rw [hAll.eval x]; congr 1; funext q
    simp only [Function.comp_apply]
    have hpref_split : (prefixAnd x k₁ (by omega) &&
        finAll (fun j : Fin k₂ => x ⟨k₁ + j.val, by omega⟩)) = prefixAnd x n (by omega) := by
      apply Bool.eq_iff_iff.mpr
      simp only [prefixAnd_eq_true_iff, Bool.and_eq_true, finAll_eq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i.val < k₁
        · exact h1 ⟨i.val, hi⟩
        · convert h2 ⟨i.val - k₁, by omega⟩ using 2; ext; dsimp; omega
      · intro h
        exact ⟨fun i => h ⟨i.val, by omega⟩, fun j => h ⟨k₁ + j.val, by omega⟩⟩
    have hne_nt : (⟨n, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hpref1_same : ∀ y : Fin (n + 2) → Bool,
        (∀ i : Fin k₁, y ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩) →
        prefixAnd y k₁ (by omega) = prefixAnd x k₁ (by omega) := fun y hy =>
      prefixAnd_congr (by omega) (by omega) hy
    have hfin2_same : finAll (fun j : Fin k₂ =>
        Function.update x ⟨n + 1, by omega⟩ (xor (x ⟨n + 1, by omega⟩) (prefixAnd x k₁ (by omega)))
          ⟨k₁ + j.val, by omega⟩) =
        finAll (fun j : Fin k₂ => x ⟨k₁ + j.val, by omega⟩) := by
      congr 1; funext j
      exact Function.update_of_ne (fin_ne (by dsimp; omega)) _ _
    by_cases hqa : q = ⟨n + 1, by omega⟩
    · subst hqa
      set y1 := Function.update x ⟨n + 1, by omega⟩
        (xor (x ⟨n + 1, by omega⟩) (prefixAnd x k₁ (by omega)))
      set y2 := Function.update y1 ⟨n, by omega⟩
        (xor (y1 ⟨n, by omega⟩)
          (y1 ⟨n + 1, by omega⟩ && finAll (fun j : Fin k₂ => y1 ⟨k₁ + j.val, by omega⟩)))
      have hy2_a : y2 ⟨n + 1, by omega⟩ = prefixAnd x k₁ (by omega) := by
        simp [y2, y1, hx_anc]
      have hp : prefixAnd y2 k₁ (by omega) = prefixAnd x k₁ (by omega) :=
        hpref1_same y2 fun i => by
          have hi1 : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ ⟨n, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hi2 : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [y2, y1, Function.update_of_ne hi1, Function.update_of_ne hi2]
      simp only [Function.update_self, Function.update_of_ne hne_nt.symm]
      change xor (y2 ⟨n + 1, by omega⟩) (prefixAnd y2 k₁ (by omega)) = x ⟨n + 1, by omega⟩
      rw [hy2_a, hp, Bool.xor_self, hx_anc]
    · by_cases hqt : q = ⟨n, by omega⟩
      · subst hqt
        set y1 := Function.update x ⟨n + 1, by omega⟩
          (xor (x ⟨n + 1, by omega⟩) (prefixAnd x k₁ (by omega)))
        have hy1_n : y1 ⟨n, by omega⟩ = x ⟨n, by omega⟩ :=
          Function.update_of_ne hne_nt _ _
        have hy1_a : y1 ⟨n + 1, by omega⟩ = prefixAnd x k₁ (by omega) := by
          simp [y1, hx_anc]
        simp only [Function.update_of_ne hne_nt, Function.update_self]
        change xor (y1 ⟨n, by omega⟩)
          (y1 ⟨n + 1, by omega⟩ && finAll (fun j : Fin k₂ => y1 ⟨k₁ + j.val, by omega⟩)) =
          xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))
        rw [hy1_n, hy1_a, hfin2_same, hpref_split]
      · simp [Function.update_of_ne hqa, Function.update_of_ne hqt]
  · simp only [List.length_append]; omega
  · have hd1 := circuitDepth_append_le (C₁ ++ C₂) C₁
    have hd2 := circuitDepth_append_le C₁ C₂
    have hclog2 : 2 ≤ Nat.clog 2 (n + 2) := by
      have h1 : 2 < n + 2 := by omega
      have h2 : 1 < Nat.clog 2 (n + 2) := by
        rw [Nat.lt_clog_iff_pow_lt (by omega)]; norm_num; omega
      omega
    have hclog_bd : 8 * k₁ + 4 * (k₂ + 1) - 8 ≤ 160 * Nat.clog 2 (n + 2) + 64 := by
      by_cases h16 : n < 16
      · omega
      · have hclog5 : 5 ≤ Nat.clog 2 (n + 2) := by
          have : 2 ^ 4 < n + 2 := by norm_num; omega
          have := (Nat.lt_clog_iff_pow_lt (by omega)).mpr this
          omega
        omega
    omega

private theorem exists_staircase_block (n L o : ℕ) (hL4 : 4 ≤ L)
    (hko : L + 4 ≤ o) (hoM : o + (2 ^ (L + 1) - 2) ≤ n) (b : Fin 4) :
    ∃ B : Circuit (n + 2),
      Circuit.IsOver nctGateSet B ∧
      B.length ≤ 12 * 2 ^ L + 4 * L ∧
      circuitDepth B ≤ 16 * L ∧
      ∃ φ : (Fin (n + 2) → Bool) → Fin (n + 2) → Bool,
        ComputesClassical B φ ∧
        (∀ x q, (q = ⟨n, by omega⟩ ∨ q = ⟨n + 1, by omega⟩) → φ x q = x q) ∧
        (∀ x, (∀ i : Fin L, x ⟨i.val, by omega⟩ = false) →
          φ x = Function.update x ⟨L + b.val, by omega⟩
            (xor (x ⟨L + b.val, by omega⟩)
              (finAll (fun i : Fin (2 ^ (L + 1) - 2) => x ⟨o + i.val, by omega⟩)))) := by
  let M := 2 ^ (L + 1) - 2
  have hL3 : 3 ≤ L := by omega
  have hL_le_M : L ≤ M := by
    have h2L : L + 4 ≤ 2 ^ L := by
      have : ∀ m, 4 ≤ m → m + 4 ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm4 : 4 ≤ m
          · have := ih hm4
            have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
            omega
          · have : m = 3 := by omega
            subst this; norm_num
      exact this L hL4
    have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    dsimp [M]; omega
  let eStair : Fin (stairWidth L) ↪ Fin (n + 2) :=
    finEmb' (fun i =>
      if h : i.val < L then ⟨i.val, by omega⟩
      else ⟨o + (i.val - L), by
        have := Nat.lt_of_lt_of_eq i.isLt (stairWidth_eq L); omega⟩) (by
      intro u v huv
      split_ifs at huv <;>
        (have hv := congrArg Fin.val huv; dsimp at hv; exact Fin.ext (by omega)))
  let eAgg : Fin (2 * L - 1) ↪ Fin (n + 2) :=
    finEmb' (fun i =>
      if h1 : i.val < L then ⟨i.val, by omega⟩
      else if h2 : i.val < 2 * L - 2 then ⟨o + (i.val - L), by omega⟩
      else ⟨L + b.val, by omega⟩) (by
      intro u v huv
      split_ifs at huv <;>
        (have hv := congrArg Fin.val huv; dsimp at hv; exact Fin.ext (by omega)))
  let S := Circuit.mapWires eStair (pipelinedStaircase L)
  let A := Circuit.mapWires eAgg (barencoDirtyToffoli L hL3)
  have hOverS : Circuit.IsOver nctGateSet S :=
    isOver_mapWires eStair (isOver_pipelinedStaircase L)
  have hOverA : Circuit.IsOver nctGateSet A :=
    isOver_mapWires eAgg (isOver_barencoDirtyToffoli L hL3)
  have hLenS : S.length ≤ 6 * 2 ^ L := by
    simpa [S, Circuit.mapWires] using length_pipelinedStaircase L
  have hLenA : A.length ≤ 4 * L - 8 := by
    simpa [A, Circuit.mapWires] using (barencoDirtyToffoli_resources L hL3).1
  have hDepS : circuitDepth S ≤ 6 * L := by
    rw [circuitDepth_mapWires]; exact circuitDepth_pipelinedStaircase L
  have hDepA : circuitDepth A ≤ 4 * L - 8 := by
    rw [circuitDepth_mapWires]; exact (barencoDirtyToffoli_resources L hL3).2
  refine ⟨S ++ A ++ S.reverse,
    isOver_append (isOver_append hOverS hOverA) (isOver_reverse hOverS), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse]; omega
  · have hd1 := circuitDepth_append_le (S ++ A) S.reverse
    have hd2 := circuitDepth_append_le S A
    have hdrev := circuitDepth_reverse S (arity_pos_of_isOver_nct hOverS)
    omega
  · obtain ⟨φS, hCS, hSspec⟩ := computesClassical_pipelinedStaircase L
    have hCS_map := computesClassical_mapWires eStair hCS
    obtain ⟨ψS, hleftS, hrightS, hCSrev⟩ := exists_computesClassical_reverse hOverS hCS_map
    have hCA_map : ComputesClassical A (fun y => Function.update y ⟨L + b.val, by omega⟩
        (xor (y ⟨L + b.val, by omega⟩) (prefixAnd y L (by omega)))) := by
      rw [computesClassical_iff]
      intro y
      rw [(computesClassical_mapWires eAgg (computesClassical_barencoDirtyToffoli L hL3)).eval y]
      congr 1; funext q
      have helast : eAgg ⟨2 * L - 2, by omega⟩ = ⟨L + b.val, by omega⟩ := by
        ext; dsimp only [eAgg]; rw [finEmb'_apply]
        dsimp; split_ifs <;> first | rfl | (dsimp; omega)
      by_cases hq : q = ⟨L + b.val, by omega⟩
      · subst hq
        rw [← helast, glue_apply_emb, Function.update_self, Function.update_self]
        simp only [Function.comp_apply, helast]
        congr 1
        exact prefixAnd_congr (by omega) (by omega) fun i => by
          have hi : eAgg ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
            ext; dsimp only [eAgg]; rw [finEmb'_apply]
            dsimp; split_ifs <;> first | rfl | (dsimp; omega)
          rw [Function.comp_apply, hi]
      · rw [Function.update_of_ne hq]
        by_cases hmem : ∃ i, eAgg i = q
        · rcases hmem with ⟨i, rfl⟩
          have hne : i ≠ ⟨2 * L - 2, by omega⟩ := fun h => hq (by rw [h, helast])
          rw [glue_apply_emb, Function.update_of_ne hne]; rfl
        · push Not at hmem; exact glue_of_not eAgg _ y hmem
    have hComb := computesClassical_append (computesClassical_append hCS_map hCA_map) hCSrev
    refine ⟨_, hComb, ?_, ?_⟩
    · intro x q hq
      have hq_notS : ∀ i, eStair i ≠ q := fun i hi => by
        have hv := congrArg Fin.val hi
        dsimp only [eStair] at hv; rw [finEmb'_apply] at hv
        have hiLt : i.val < L + M := i.isLt
        rcases hq with rfl | rfl <;> (split_ifs at hv <;> (dsimp at hv; omega))
      have hq_ne_flag : q ≠ ⟨L + b.val, by omega⟩ := by
        rcases hq with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hψ_fix : ∀ u, ψS u q = u q := fun u => by
        have h1 := congrFun (hrightS u) q
        rw [glue_of_not eStair _ _ hq_notS] at h1
        exact h1
      simp only [Function.comp_apply]
      rw [hψ_fix, Function.update_of_ne hq_ne_flag, glue_of_not eStair _ _ hq_notS]
    · intro x hx0
      have hflag_notS : ∀ i, eStair i ≠ ⟨L + b.val, by omega⟩ := fun i hi => by
        have hv := congrArg Fin.val hi
        dsimp only [eStair] at hv; rw [finEmb'_apply] at hv
        have hiLt : i.val < L + M := i.isLt
        split_ifs at hv <;> (dsimp at hv; omega)
      have hbit_eq : prefixAnd (glue eStair (φS (x ∘ eStair)) x) L (by omega) =
          finAll (fun i : Fin M => x ⟨o + i.val, by omega⟩) := by
        apply Bool.eq_iff_iff.mpr
        simp only [prefixAnd_eq_true_iff, finAll_eq_true_iff]
        have hx0_sub : ∀ s : Fin L, (x ∘ eStair) ⟨s.val, lt_stairWidth_of_lt s.isLt⟩ = false := by
          intro s
          have hes : eStair ⟨s.val, lt_stairWidth_of_lt s.isLt⟩ = ⟨s.val, by omega⟩ := by
            ext; dsimp only [eStair]; rw [finEmb'_apply]; simp [s.isLt]
          simp [hes, hx0 s]
        have hspec := hSspec (x ∘ eStair) hx0_sub
        have hglue_anc : ∀ s : Fin L, glue eStair (φS (x ∘ eStair)) x ⟨s.val, by omega⟩ =
            φS (x ∘ eStair) ⟨s.val, lt_stairWidth_of_lt s.isLt⟩ := fun s => by
          have hes : eStair ⟨s.val, lt_stairWidth_of_lt s.isLt⟩ = ⟨s.val, by omega⟩ := by
            ext; dsimp only [eStair]; rw [finEmb'_apply]; simp [s.isLt]
          rw [← hes, glue_apply_emb]
        simp_rw [hglue_anc]
        rw [hspec]
        simp only [layerAllEq_iff]
        constructor
        · intro hlay i
          have hj_ex : ∃ j r, ∃ (hj : j < L) (hr : r < 2 ^ (j + 1)),
              2 ^ (j + 1) - 2 + r = i.val := by
            let j := Nat.log 2 (i.val + 2) - 1
            have hi2 : 2 ≤ i.val + 2 := by omega
            have hlog1 : 1 ≤ Nat.log 2 (i.val + 2) :=
              (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by norm_num)
            have hpow_le_i : 2 ^ (j + 1) ≤ i.val + 2 := by
              rw [show j + 1 = Nat.log 2 (i.val + 2) by omega]
              exact Nat.pow_log_le_self 2 (by omega)
            have hi_lt_pow : i.val + 2 < 2 ^ (j + 2) := by
              rw [show j + 2 = Nat.log 2 (i.val + 2) + 1 by omega]
              exact Nat.lt_pow_succ_log_self (by omega) (i.val + 2)
            have hjL : j < L := by
              have hlt : i.val + 2 < 2 ^ (L + 1) := by have := i.isLt; dsimp [M] at this; omega
              have : Nat.log 2 (i.val + 2) < L + 1 :=
                (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
              omega
            have hr : i.val + 2 - 2 ^ (j + 1) < 2 ^ (j + 1) := by
              have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
              omega
            refine ⟨j, i.val + 2 - 2 ^ (j + 1), hjL, hr, ?_⟩
            have h2 : 2 ≤ 2 ^ (j + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          rcases hj_ex with ⟨j, r, hj, hr, heq⟩
          have hval := hlay j hj r hr
          have hew : eStair (stairWire L j r hj hr) = ⟨o + i.val, by omega⟩ := by
            ext
            have hsw : (stairWire L j r hj hr).val = L + (2 ^ (j + 1) - 2) + r :=
              stairWire_val L j r hj hr
            dsimp only [eStair]; rw [finEmb'_apply]
            split_ifs <;> (dsimp; omega)
          simpa [hew] using hval
        · intro hall j hj r hr
          have hidx : 2 ^ (j + 1) - 2 + r < M := by
            have hpow : 2 ^ (j + 1) + 2 ^ (j + 1) ≤ 2 ^ (L + 1) := by
              calc 2 ^ (j + 1) + 2 ^ (j + 1) = 2 ^ (j + 2) := by ring
                _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ≤ 2 ^ (j + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            dsimp [M]; omega
          have hew : eStair (stairWire L j r hj hr) =
              ⟨o + (2 ^ (j + 1) - 2 + r), by omega⟩ := by
            ext
            have hsw : (stairWire L j r hj hr).val = L + (2 ^ (j + 1) - 2) + r :=
              stairWire_val L j r hj hr
            dsimp only [eStair]; rw [finEmb'_apply]
            split_ifs <;> (dsimp; omega)
          simpa [hew] using hall ⟨2 ^ (j + 1) - 2 + r, hidx⟩
      let target := Function.update x ⟨L + b.val, by omega⟩
        (xor (x ⟨L + b.val, by omega⟩) (finAll (fun i : Fin M => x ⟨o + i.val, by omega⟩)))
      have hglue_eq : glue eStair (φS (target ∘ eStair)) target =
          Function.update (glue eStair (φS (x ∘ eStair)) x) ⟨L + b.val, by omega⟩
            (xor ((glue eStair (φS (x ∘ eStair)) x) ⟨L + b.val, by omega⟩)
              (prefixAnd (glue eStair (φS (x ∘ eStair)) x) L (by omega))) := by
        have hcomp : target ∘ eStair = x ∘ eStair := by
          funext i; exact Function.update_of_ne (hflag_notS i) _ _
        funext q
        by_cases hq : q = ⟨L + b.val, by omega⟩
        · subst hq
          rw [glue_of_not eStair _ _ hflag_notS, Function.update_self,
            glue_of_not eStair _ _ hflag_notS, hbit_eq]
          simp [target]
        · rw [Function.update_of_ne hq]
          by_cases hmem : ∃ i, eStair i = q
          · rcases hmem with ⟨i, rfl⟩
            rw [glue_apply_emb, glue_apply_emb, hcomp]
          · push Not at hmem
            rw [glue_of_not eStair _ _ hmem, glue_of_not eStair _ _ hmem]
            exact Function.update_of_ne hq _ _
      simp only [Function.comp_apply]
      rw [← hglue_eq, hleftS target]

private theorem exists_toffoli_one_ancilla_large (n : ℕ) (hn64 : 64 ≤ n) :
    ∃ C : Circuit (n + 2),
      Circuit.IsOver nctGateSet C ∧
      (∀ (x : Fin (n + 2) → Bool), x ⟨n + 1, by omega⟩ = false →
        Circuit.eval C (ket x) =
          ket (Function.update x ⟨n, by omega⟩
            (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))))) ∧
      C.length ≤ 160 * n + 64 ∧
      circuitDepth C ≤ 160 * Nat.clog 2 (n + 2) + 64 := by
  let logN := Nat.log 2 n
  have hlogN6 : 6 ≤ logN := by
    have : 2 ^ 6 ≤ n := by norm_num; omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
  have hpow_le : 2 ^ logN ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : n < 2 ^ (logN + 1) := Nat.lt_pow_succ_log_self (by omega) n
  let L := logN - 2
  have hL4 : 4 ≤ L := by omega
  have hL2 : L + 2 = logN := by omega
  have hpowL2 : 2 ^ (L + 2) ≤ n := by rw [hL2]; exact hpow_le
  have hltL3 : n < 2 ^ (L + 3) := by rw [show L + 3 = logN + 1 by omega]; exact hlt_pow
  have h2L_ge : L + 4 ≤ 2 ^ L := by
    have : ∀ m, 4 ≤ m → m + 4 ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm4 : 4 ≤ m
        · have := ih hm4
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        · have : m = 3 := by omega
          subst this; norm_num
    exact this L hL4
  let k := L + 4
  let M := 2 ^ (L + 1) - 2
  have h2L1 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
  have h2L2 : 2 ^ (L + 2) = 4 * 2 ^ L := by ring
  have h2L3 : 2 ^ (L + 3) = 4 * 2 ^ (L + 1) := by ring
  have hM_le_nk : M ≤ n - k := by omega
  have hnk_lt_4M : n - k < 4 * M := by omega
  have hk_le_half : 2 * k - 2 ≤ n := by omega
  have hL_le_M : L ≤ M := by omega
  have hk3 : 3 ≤ k := by omega
  let eBoot : Fin (2 * k - 1) ↪ Fin (n + 2) :=
    finEmb' (fun i =>
      if h : i.val < 2 * k - 2 then ⟨i.val, by omega⟩ else ⟨n + 1, by omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let Cboot := Circuit.mapWires eBoot (barencoDirtyToffoli k hk3)
  have hOverBoot : Circuit.IsOver nctGateSet Cboot :=
    isOver_mapWires eBoot (isOver_barencoDirtyToffoli k hk3)
  have hBootAct : ComputesClassical Cboot (fun x => Function.update x ⟨n + 1, by omega⟩
      (xor (x ⟨n + 1, by omega⟩) (prefixAnd x k (by omega)))) := by
    rw [computesClassical_iff]
    intro x
    rw [(computesClassical_mapWires eBoot (computesClassical_barencoDirtyToffoli k hk3)).eval x]
    congr 1; funext q
    have helast : eBoot ⟨2 * k - 2, by omega⟩ = ⟨n + 1, by omega⟩ := by
      ext; dsimp only [eBoot]; rw [finEmb'_apply]; dsimp; split_ifs <;> first | rfl | (dsimp; omega)
    by_cases hq : q = ⟨n + 1, by omega⟩
    · subst hq
      rw [← helast, glue_apply_emb, Function.update_self, Function.update_self]
      simp only [Function.comp_apply, helast]
      congr 1
      exact prefixAnd_congr (by omega) (by omega) fun i => by
        have hi : eBoot ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
          ext; dsimp only [eBoot]; rw [finEmb'_apply]
          dsimp; split_ifs <;> first | rfl | (dsimp; omega)
        rw [Function.comp_apply, hi]
    · rw [Function.update_of_ne hq]
      by_cases hmem : ∃ i, eBoot i = q
      · rcases hmem with ⟨i, rfl⟩
        have hne : i ≠ ⟨2 * k - 2, by omega⟩ := fun h => hq (by rw [h, helast])
        rw [glue_apply_emb, Function.update_of_ne hne]; rfl
      · push Not at hmem; exact glue_of_not eBoot _ x hmem
  let eFan : Fin (1 + k) ↪ Fin (n + 2) :=
    finEmb' (fun i =>
      if h : i.val = 0 then ⟨n + 1, by omega⟩ else ⟨i.val - 1, by omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let Cfan := Circuit.mapWires eFan (fanoutCircuit k)
  have hOverFan : Circuit.IsOver nctGateSet Cfan := isOver_mapWires eFan (isOver_fanoutCircuit k)
  have hFanAct : ComputesClassical Cfan
      (fun x q => if q.val < k then xor (x q) (x ⟨n + 1, by omega⟩) else x q) := by
    rw [computesClassical_iff]
    intro x
    rw [(computesClassical_mapWires eFan (computesClassical_fanoutCircuit k)).eval x]
    congr 1; funext q
    have he0 : eFan ⟨0, by omega⟩ = ⟨n + 1, by omega⟩ := by
      ext; dsimp only [eFan]; rw [finEmb'_apply]; rfl
    by_cases hqk : q.val < k
    · have hqe : q = eFan ⟨q.val + 1, by omega⟩ := by
        ext; dsimp only [eFan]; rw [finEmb'_apply]; simp
      rw [ite_eq_left hqk, hqe, glue_apply_emb]
      simp only [Function.comp_apply, show (q.val + 1) ≠ 0 by omega, ↓reduceIte, he0]
    · rw [ite_eq_right hqk]
      by_cases hqa : q = ⟨n + 1, by omega⟩
      · rw [hqa, ← he0, glue_apply_emb]; simp
      · exact glue_of_not eFan _ x fun i hi => by
          have hv := congrArg Fin.val hi
          dsimp only [eFan] at hv; rw [finEmb'_apply] at hv
          have hiLt := i.isLt
          have hq_ge : k ≤ q.val := Nat.le_of_not_lt hqk
          split_ifs at hv
          · exact hqa (Fin.ext (by dsimp at hv ⊢; omega))
          · dsimp at hv; omega
  let o0 := k
  let o1 := min (k + M) (n - M)
  let o2 := min (k + 2 * M) (n - M)
  let o3 := n - M
  have ho0 : k ≤ o0 ∧ o0 + M ≤ n := ⟨le_rfl, by omega⟩
  have ho1 : k ≤ o1 ∧ o1 + M ≤ n := by dsimp only [o1]; omega
  have ho2 : k ≤ o2 ∧ o2 + M ≤ n := by dsimp only [o2]; omega
  have ho3 : k ≤ o3 ∧ o3 + M ≤ n := by dsimp only [o3]; omega
  obtain ⟨B0, hOv0, hLen0, hDep0, φ0, hC0, hFix0, hSpec0⟩ :=
    exists_staircase_block n L o0 hL4 ho0.1 ho0.2 0
  obtain ⟨B1, hOv1, hLen1, hDep1, φ1, hC1, hFix1, hSpec1⟩ :=
    exists_staircase_block n L o1 hL4 ho1.1 ho1.2 1
  obtain ⟨B2, hOv2, hLen2, hDep2, φ2, hC2, hFix2, hSpec2⟩ :=
    exists_staircase_block n L o2 hL4 ho2.1 ho2.2 2
  obtain ⟨B3, hOv3, hLen3, hDep3, φ3, hC3, hFix3, hSpec3⟩ :=
    exists_staircase_block n L o3 hL4 ho3.1 ho3.2 3
  let U := B0 ++ B1 ++ B2 ++ B3
  have hOverU : Circuit.IsOver nctGateSet U :=
    isOver_append (isOver_append (isOver_append hOv0 hOv1) hOv2) hOv3
  have hCU : ComputesClassical U (φ3 ∘ φ2 ∘ φ1 ∘ φ0) :=
    computesClassical_append (computesClassical_append (computesClassical_append hC0 hC1) hC2) hC3
  obtain ⟨ψU, hleftU, hrightU, hCUrev⟩ := exists_computesClassical_reverse hOverU hCU
  let eMid : Fin 9 ↪ Fin (n + 2) :=
    ⟨fun i =>
      match i.val with
      | 0 => ⟨n + 1, by omega⟩
      | 1 => ⟨L, by omega⟩
      | 2 => ⟨L + 1, by omega⟩
      | 3 => ⟨L + 2, by omega⟩
      | 4 => ⟨L + 3, by omega⟩
      | 5 => ⟨0, by omega⟩
      | 6 => ⟨1, by omega⟩
      | 7 => ⟨2, by omega⟩
      | _ => ⟨n, by omega⟩, by
      intro u v huv
      rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
      dsimp only at huv
      interval_cases u <;> interval_cases v <;>
        first | rfl | (have hval := congrArg Fin.val huv; simp at hval; done) |
          (have hval := congrArg Fin.val huv; simp at hval; omega)⟩
  let Cmid := Circuit.mapWires eMid (barencoDirtyToffoli 5 (by omega))
  have hOverMid : Circuit.IsOver nctGateSet Cmid :=
    isOver_mapWires eMid (isOver_barencoDirtyToffoli 5 (by omega))
  have hMidAct : ComputesClassical Cmid (fun y => Function.update y ⟨n, by omega⟩
      (xor (y ⟨n, by omega⟩) (y ⟨n + 1, by omega⟩ &&
        (y ⟨L, by omega⟩ && y ⟨L + 1, by omega⟩ && y ⟨L + 2, by omega⟩ && y ⟨L +
          3, by omega⟩)))) := by
    rw [computesClassical_iff]
    intro y
    rw [(computesClassical_mapWires eMid
      (computesClassical_barencoDirtyToffoli 5 (by omega))).eval y]
    congr 1; funext q
    have he8 : eMid ⟨8, by omega⟩ = ⟨n, by omega⟩ := rfl
    by_cases hq : q = ⟨n, by omega⟩
    · subst hq
      rw [← he8, glue_apply_emb, Function.update_self, Function.update_self]
      simp only [Function.comp_apply, he8]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [prefixAnd_eq_true_iff]
      simp only [Bool.and_eq_true, Function.comp_apply]
      constructor
      · intro h
        refine ⟨by simpa [eMid] using h ⟨0, by omega⟩,
          ⟨⟨⟨by simpa [eMid] using h ⟨1, by omega⟩, by simpa [eMid] using h ⟨2, by omega⟩⟩,
            by simpa [eMid] using h ⟨3, by omega⟩⟩, by simpa [eMid] using h ⟨4, by omega⟩⟩⟩
      · rintro ⟨h0, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ ⟨i, hi⟩
        interval_cases i <;> simpa [eMid]
    · rw [Function.update_of_ne hq]
      by_cases hmem : ∃ i, eMid i = q
      · rcases hmem with ⟨i, rfl⟩
        have hne : i ≠ ⟨8, by omega⟩ := fun h => hq (by rw [h, he8])
        rw [glue_apply_emb, Function.update_of_ne hne]; rfl
      · push Not at hmem; exact glue_of_not eMid _ y hmem
  let Cfull := Cboot ++ Cfan ++ U ++ Cmid ++ U.reverse ++ Cfan ++ Cboot
  have hOverFull : Circuit.IsOver nctGateSet Cfull :=
    isOver_append (isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_append hOverBoot hOverFan) hOverU) hOverMid)
        (isOver_reverse hOverU)) hOverFan) hOverBoot
  have hFullAct :=
    computesClassical_append
      (computesClassical_append
        (computesClassical_append
          (computesClassical_append
            (computesClassical_append
              (computesClassical_append hBootAct hFanAct) hCU) hMidAct) hCUrev) hFanAct) hBootAct
  refine ⟨Cfull, hOverFull, fun x hx_anc => ?_, ?_, ?_⟩
  · rw [hFullAct.eval x]
    congr 1
    set p_k := prefixAnd x k (by omega)
    set x1 := Function.update x ⟨n + 1, by omega⟩ p_k
    have hx1_eq : Function.update x ⟨n + 1, by omega⟩ (xor (x ⟨n + 1, by omega⟩) p_k) = x1 := by
      simp [x1, hx_anc]
    set x2 : Fin (n + 2) → Bool := fun q => if q.val < k then xor (x1 q) p_k else x1 q
    have hx2_eq : (fun q => if q.val < k then xor (x1 q) (x1 ⟨n + 1, by omega⟩) else x1 q) =
      x2 := by
      funext q; simp [x2, x1]
    have hx2_a : x2 ⟨n + 1, by omega⟩ = p_k := by
      simp [x2, x1, show ¬ (n + 1 < k) by omega]
    have hU_fix_a : ∀ y, (φ3 ∘ φ2 ∘ φ1 ∘ φ0) y ⟨n + 1, by omega⟩ = y ⟨n + 1, by omega⟩ := by
      intro y; simp [hFix3 _ _ (Or.inr rfl), hFix2 _ _ (Or.inr rfl), hFix1 _ _ (Or.inr rfl),
        hFix0 _ _ (Or.inr rfl)]
    cases hpk : p_k
    · have hx1_id : x1 = x := by
        funext q; by_cases hq : q = ⟨n + 1, by omega⟩
        · subst hq; simp [x1, hpk, hx_anc]
        · simp [x1, Function.update_of_ne hq]
      have hx2_id : x2 = x := by
        funext q; simp [x2, hx1_id, hpk]
      have hmid_id : Function.update (φ3 (φ2 (φ1 (φ0 x2)))) ⟨n, by omega⟩
          (xor (φ3 (φ2 (φ1 (φ0 x2))) ⟨n, by omega⟩)
            (φ3 (φ2 (φ1 (φ0 x2))) ⟨n + 1, by omega⟩ &&
              (φ3 (φ2 (φ1 (φ0 x2))) ⟨L, by omega⟩ &&
               φ3 (φ2 (φ1 (φ0 x2))) ⟨L + 1, by omega⟩ &&
               φ3 (φ2 (φ1 (φ0 x2))) ⟨L + 2, by omega⟩ &&
               φ3 (φ2 (φ1 (φ0 x2))) ⟨L + 3, by omega⟩))) = φ3 (φ2 (φ1 (φ0 x2))) := by
        have hfa : φ3 (φ2 (φ1 (φ0 x2))) ⟨n + 1, by omega⟩ = false := by
          simpa only [Function.comp_apply, hx2_a, hpk] using hU_fix_a x2
        rw [hfa, Bool.false_and, Bool.xor_false, Function.update_eq_self]
      have hpref_false : prefixAnd x n (by omega) = false := by
        by_contra htrue
        have ht : prefixAnd x n (by omega) = true := Bool.eq_true_of_not_eq_false htrue
        rw [prefixAnd_eq_true_iff] at ht
        have hkt : prefixAnd x k (by omega) = true :=
          (prefixAnd_eq_true_iff _ _ _).mpr fun i => ht ⟨i.val, by omega⟩
        exact Bool.noConfusion (hpk.symm.trans hkt)
      have hleftU' : ψU (φ3 (φ2 (φ1 (φ0 x2)))) = x2 := hleftU x2
      simp only [Function.comp_apply]
      rw [hx1_eq, hx2_eq, hmid_id, hleftU', hx2_id]
      have hfan_id : (fun q => if q.val < k then xor (x q) (x ⟨n + 1, by omega⟩) else x q) = x := by
        funext q; simp [hx_anc]
      rw [hfan_id]
      dsimp only [p_k] at hpk
      simp only [show ¬ (n + 1 < k) by omega, ↓reduceIte, hpk, hpref_false,
        Bool.xor_false, Function.update_eq_self]
    · have hx_k_true : ∀ i : Fin k, x ⟨i.val, by omega⟩ = true := by
        have := hpk; simp only [p_k, prefixAnd_eq_true_iff] at this; exact this
      have hx2_zero : ∀ i : Fin k, x2 ⟨i.val, by omega⟩ = false := fun i => by
        have hne : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [x2, x1, i.isLt, Function.update_of_ne hne, hx_k_true i, hpk]
      have hx2_ge : ∀ (q : Fin (n + 2)), k ≤ q.val → q.val < n + 1 → x2 q = x q := fun q h1 h2 => by
        have hne : q ≠ ⟨n + 1, by omega⟩ := by intro h; rw [h] at h2; dsimp at h2; omega
        simp [x2, x1, show ¬ (q.val < k) by omega, Function.update_of_ne hne]
      let b0 := finAll (fun i : Fin M => x ⟨o0 + i.val, by omega⟩)
      let b1 := finAll (fun i : Fin M => x ⟨o1 + i.val, by omega⟩)
      let b2 := finAll (fun i : Fin M => x ⟨o2 + i.val, by omega⟩)
      let b3 := finAll (fun i : Fin M => x ⟨o3 + i.val, by omega⟩)
      have hstep0 : φ0 x2 = Function.update x2 ⟨L, by omega⟩ b0 := by
        rw [hSpec0 x2 (fun i => hx2_zero ⟨i.val, by omega⟩)]
        have h0 : x2 ⟨L, by omega⟩ = false := hx2_zero ⟨L, by omega⟩
        have hb : finAll (fun i : Fin (2 ^ (L + 1) - 2) => x2 ⟨o0 + i.val, by omega⟩) = b0 := by
          congr 1; funext i; have := i.isLt; exact hx2_ge _ (by dsimp; omega) (by dsimp; omega)
        have hL0 : (⟨L + (0 : Fin 4).val, by omega⟩ : Fin (n + 2)) = ⟨L, by omega⟩ :=
          Fin.ext (by simp)
        rw [hb, hL0, h0, Bool.false_xor]
      have hstep1 : φ1 (φ0 x2) = Function.update (φ0 x2) ⟨L + 1, by omega⟩ b1 := by
        rw [hSpec1 (φ0 x2) (fun i => by
          rw [hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact hx2_zero ⟨i.val, by omega⟩)]
        have h1 : φ0 x2 ⟨L + 1, by omega⟩ = false := by
          rw [hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact hx2_zero ⟨L + 1, by omega⟩
        have hb : finAll (fun i : Fin (2 ^ (L + 1) - 2) => φ0 x2 ⟨o1 + i.val, by omega⟩) = b1 := by
          congr 1; funext i; have := i.isLt
          rw [hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact hx2_ge _ (by dsimp; omega) (by dsimp; omega)
        have hL1 : (⟨L + (1 : Fin 4).val, by omega⟩ : Fin (n + 2)) = ⟨L + 1, by omega⟩ :=
          Fin.ext (by simp)
        rw [hb, hL1, h1, Bool.false_xor]
      have hstep2 : φ2 (φ1 (φ0 x2)) = Function.update (φ1 (φ0 x2)) ⟨L + 2, by omega⟩ b2 := by
        rw [hSpec2 _ (fun i => by
          rw [hstep1, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact hx2_zero ⟨i.val, by omega⟩)]
        have h2 : φ1 (φ0 x2) ⟨L + 2, by omega⟩ = false := by
          rw [hstep1, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact hx2_zero ⟨L + 2, by omega⟩
        have hb : finAll (fun i : Fin (2 ^ (L + 1) - 2) =>
            φ1 (φ0 x2) ⟨o2 + i.val, by omega⟩) = b2 := by
          congr 1; funext i; have := i.isLt
          rw [hstep1, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact hx2_ge _ (by dsimp; omega) (by dsimp; omega)
        have hL2 : (⟨L + (2 : Fin 4).val, by omega⟩ : Fin (n + 2)) = ⟨L + 2, by omega⟩ :=
          Fin.ext (by simp)
        rw [hb, hL2, h2, Bool.false_xor]
      have hstep3 : φ3 (φ2 (φ1 (φ0 x2))) =
        Function.update (φ2 (φ1 (φ0 x2))) ⟨L + 3, by omega⟩ b3 := by
        rw [hSpec3 _ (fun i => by
          rw [hstep2, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep1, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact hx2_zero ⟨i.val, by omega⟩)]
        have h3 : φ2 (φ1 (φ0 x2)) ⟨L + 3, by omega⟩ = false := by
          rw [hstep2, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep1, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact hx2_zero ⟨L + 3, by omega⟩
        have hb : finAll (fun i : Fin (2 ^ (L + 1) - 2) =>
            φ2 (φ1 (φ0 x2)) ⟨o3 + i.val, by omega⟩) = b3 := by
          congr 1; funext i; have := i.isLt
          rw [hstep2, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep1, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact hx2_ge _ (by dsimp; omega) (by dsimp; omega)
        have hL3 : (⟨L + (3 : Fin 4).val, by omega⟩ : Fin (n + 2)) = ⟨L + 3, by omega⟩ :=
          Fin.ext (by simp)
        rw [hb, hL3, h3, Bool.false_xor]
      have hb_eq : (b0 && b1 && b2 && b3) = prefixAnd x n (by omega) := by
        apply Bool.eq_iff_iff.mpr
        simp only [b0, b1, b2, b3, prefixAnd_eq_true_iff, Bool.and_eq_true, finAll_eq_true_iff]
        constructor
        · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i
          by_cases hik : i.val < k
          · exact hx_k_true ⟨i.val, hik⟩
          · by_cases hi0 : i.val < k + M
            · have hi := h0 ⟨i.val - k, by omega⟩
              exact (congrArg x (Fin.ext (by dsimp [o0]; omega))).symm.trans hi
            · by_cases hi1 : i.val < k + 2 * M
              · by_cases hlt1 : k + M ≤ n - M
                · have hi := h1 ⟨i.val - (k + M), by omega⟩
                  have ho1_eq : o1 = k + M := Nat.min_eq_left hlt1
                  exact (congrArg x (Fin.ext (by dsimp; omega))).symm.trans hi
                · have hi := h3 ⟨i.val - (n - M), by omega⟩
                  exact (congrArg x (Fin.ext (by dsimp [o3]; omega))).symm.trans hi
              · by_cases hi2 : i.val < k + 3 * M
                · by_cases hlt2 : k + 2 * M ≤ n - M
                  · have hi := h2 ⟨i.val - (k + 2 * M), by omega⟩
                    have ho2_eq : o2 = k + 2 * M := Nat.min_eq_left hlt2
                    exact (congrArg x (Fin.ext (by dsimp; omega))).symm.trans hi
                  · have hi := h3 ⟨i.val - (n - M), by omega⟩
                    exact (congrArg x (Fin.ext (by dsimp [o3]; omega))).symm.trans hi
                · have hi := h3 ⟨i.val - (n - M), by omega⟩
                  exact (congrArg x (Fin.ext (by dsimp [o3]; omega))).symm.trans hi
        · intro hall
          exact ⟨⟨⟨fun i => hall ⟨o0 + i.val, by have := i.isLt; omega⟩,
            fun i => hall ⟨o1 + i.val, by have := i.isLt; omega⟩⟩,
            fun i => hall ⟨o2 + i.val, by have := i.isLt; omega⟩⟩,
            fun i => hall ⟨o3 + i.val, by have := i.isLt; omega⟩⟩
      set U_x2 := (φ3 ∘ φ2 ∘ φ1 ∘ φ0) x2
      have hUx2_vals :
          U_x2 ⟨n + 1, by omega⟩ = true ∧
          U_x2 ⟨L, by omega⟩ = b0 ∧ U_x2 ⟨L + 1, by omega⟩ = b1 ∧
          U_x2 ⟨L + 2, by omega⟩ = b2 ∧ U_x2 ⟨L + 3, by omega⟩ = b3 ∧
          U_x2 ⟨n, by omega⟩ = x ⟨n, by omega⟩ := by
        refine ⟨by dsimp only [U_x2]; rw [hU_fix_a, hx2_a, hpk], ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [U_x2, Function.comp_apply]
          rw [hstep3, hstep2, hstep1, hstep0,
            Function.update_of_ne (fin_ne (by dsimp; omega)),
            Function.update_of_ne (fin_ne (by dsimp; omega)),
            Function.update_of_ne (fin_ne (by dsimp; omega)),
            Function.update_self]
        · dsimp only [U_x2, Function.comp_apply]
          rw [hstep3, hstep2, hstep1,
            Function.update_of_ne (fin_ne (by dsimp; omega)),
            Function.update_of_ne (fin_ne (by dsimp; omega)),
            Function.update_self]
        · dsimp only [U_x2, Function.comp_apply]
          rw [hstep3, hstep2,
            Function.update_of_ne (fin_ne (by dsimp; omega)),
            Function.update_self]
        · dsimp only [U_x2, Function.comp_apply]
          rw [hstep3, Function.update_self]
        · have : U_x2 ⟨n, by omega⟩ = x2 ⟨n, by omega⟩ := by
            simp only [U_x2, Function.comp_apply, hFix3 _ _ (Or.inl rfl),
              hFix2 _ _ (Or.inl rfl), hFix1 _ _ (Or.inl rfl), hFix0 _ _ (Or.inl rfl)]
          rw [this, hx2_ge ⟨n, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      let x2' := Function.update x2 ⟨n, by omega⟩ (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega)))
      have hU_x2' : (φ3 ∘ φ2 ∘ φ1 ∘ φ0) x2' =
          Function.update U_x2 ⟨n, by omega⟩ (xor (x ⟨n,
            by omega⟩) (prefixAnd x n (by omega))) := by
        have h0' : φ0 x2' = Function.update (φ0 x2) ⟨n, by omega⟩
            (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) := by
          have hx2'_zero : ∀ i : Fin L, x2' ⟨i.val, by omega⟩ = false := fun i => by
            dsimp only [x2']
            rw [Function.update_of_ne (fin_ne (by dsimp; omega))]
            exact hx2_zero ⟨i.val, by omega⟩
          rw [hSpec0 x2' hx2'_zero, hSpec0 x2 (fun i => hx2_zero ⟨i.val, by omega⟩)]
          have hb0' : finAll (fun i : Fin (2 ^ (L + 1) - 2) => x2' ⟨o0 + i.val, by omega⟩) =
              finAll (fun i : Fin (2 ^ (L + 1) - 2) => x2 ⟨o0 + i.val, by omega⟩) := by
            congr 1; funext i; have := i.isLt
            exact Function.update_of_ne (fin_ne (by dsimp; omega)) _ _
          have hL' : x2' ⟨L + (0 : Fin 4).val, by omega⟩ = x2 ⟨L + (0 : Fin 4).val, by omega⟩ :=
            Function.update_of_ne (fin_ne (by dsimp; omega)) _ _
          rw [hb0', hL']
          exact Function.update_comm (fin_ne (by dsimp; omega)) _ _ _
        have h1' : φ1 (φ0 x2') = Function.update (φ1 (φ0 x2)) ⟨n, by omega⟩
            (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) := by
          rw [h0']
          have hzero1 : ∀ i : Fin L, Function.update (φ0 x2) ⟨n, by omega⟩
              (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) ⟨i.val, by omega⟩ = false :=
                fun i => by
            rw [Function.update_of_ne (fin_ne (by dsimp; omega)),
              hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
            exact hx2_zero ⟨i.val, by omega⟩
          rw [hSpec1 _ hzero1, hSpec1 (φ0 x2) (fun i => by
            rw [hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
            exact hx2_zero ⟨i.val, by omega⟩)]
          have hb1' : finAll (fun i : Fin (2 ^ (L + 1) - 2) =>
              Function.update (φ0 x2) ⟨n, by omega⟩
                (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) ⟨o1 + i.val, by omega⟩) =
              finAll (fun i : Fin (2 ^ (L + 1) - 2) => φ0 x2 ⟨o1 + i.val, by omega⟩) := by
            congr 1; funext i; have := i.isLt
            exact Function.update_of_ne (fin_ne (by dsimp; omega)) _ _
          have hL1' : Function.update (φ0 x2) ⟨n, by omega⟩
              (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) ⟨L + (1 : Fin 4).val, by omega⟩ =
              φ0 x2 ⟨L + (1 : Fin 4).val, by omega⟩ :=
            Function.update_of_ne (fin_ne (by dsimp; omega)) _ _
          rw [hb1', hL1']
          exact Function.update_comm (fin_ne (by dsimp; omega)) _ _ _
        have h2' : φ2 (φ1 (φ0 x2')) = Function.update (φ2 (φ1 (φ0 x2))) ⟨n, by omega⟩
            (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) := by
          rw [h1']
          have hzero2 : ∀ i : Fin L, Function.update (φ1 (φ0 x2)) ⟨n, by omega⟩
              (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) ⟨i.val, by omega⟩ = false :=
                fun i => by
            rw [Function.update_of_ne (fin_ne (by dsimp; omega)),
              hstep1, Function.update_of_ne (fin_ne (by dsimp; omega)),
              hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
            exact hx2_zero ⟨i.val, by omega⟩
          rw [hSpec2 _ hzero2, hSpec2 (φ1 (φ0 x2)) (fun i => by
            rw [hstep1, Function.update_of_ne (fin_ne (by dsimp; omega)),
              hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
            exact hx2_zero ⟨i.val, by omega⟩)]
          have hb2' : finAll (fun i : Fin (2 ^ (L + 1) - 2) =>
              Function.update (φ1 (φ0 x2)) ⟨n, by omega⟩
                (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) ⟨o2 + i.val, by omega⟩) =
              finAll (fun i : Fin (2 ^ (L + 1) - 2) => φ1 (φ0 x2) ⟨o2 + i.val, by omega⟩) := by
            congr 1; funext i; have := i.isLt
            exact Function.update_of_ne (fin_ne (by dsimp; omega)) _ _
          have hL2' : Function.update (φ1 (φ0 x2)) ⟨n, by omega⟩
              (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) ⟨L + (2 : Fin 4).val, by omega⟩ =
              φ1 (φ0 x2) ⟨L + (2 : Fin 4).val, by omega⟩ :=
            Function.update_of_ne (fin_ne (by dsimp; omega)) _ _
          rw [hb2', hL2']
          exact Function.update_comm (fin_ne (by dsimp; omega)) _ _ _
        simp only [U_x2, Function.comp_apply, h2']
        have hzero3 : ∀ i : Fin L, Function.update (φ2 (φ1 (φ0 x2))) ⟨n, by omega⟩
            (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) ⟨i.val, by omega⟩ = false :=
              fun i => by
          rw [Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep2, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep1, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact hx2_zero ⟨i.val, by omega⟩
        rw [hSpec3 _ hzero3, hSpec3 (φ2 (φ1 (φ0 x2))) (fun i => by
          rw [hstep2, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep1, Function.update_of_ne (fin_ne (by dsimp; omega)),
            hstep0, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact hx2_zero ⟨i.val, by omega⟩)]
        have hb3' : finAll (fun i : Fin (2 ^ (L + 1) - 2) =>
            Function.update (φ2 (φ1 (φ0 x2))) ⟨n, by omega⟩
              (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) ⟨o3 + i.val, by omega⟩) =
            finAll (fun i : Fin (2 ^ (L + 1) - 2) => φ2 (φ1 (φ0 x2)) ⟨o3 + i.val, by omega⟩) := by
          congr 1; funext i; have := i.isLt
          exact Function.update_of_ne (fin_ne (by dsimp; omega)) _ _
        have hL3' : Function.update (φ2 (φ1 (φ0 x2))) ⟨n, by omega⟩
            (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) ⟨L + (3 : Fin 4).val, by omega⟩ =
            φ2 (φ1 (φ0 x2)) ⟨L + (3 : Fin 4).val, by omega⟩ :=
          Function.update_of_ne (fin_ne (by dsimp; omega)) _ _
        rw [hb3', hL3']
        exact Function.update_comm (fin_ne (by dsimp; omega)) _ _ _
      simp only [Function.comp_apply]
      rw [hx1_eq, hx2_eq]
      have hmid_val : Function.update U_x2 ⟨n, by omega⟩
          (xor (U_x2 ⟨n, by omega⟩) (U_x2 ⟨n + 1, by omega⟩ &&
            (U_x2 ⟨L, by omega⟩ && U_x2 ⟨L + 1, by omega⟩ &&
             U_x2 ⟨L + 2, by omega⟩ && U_x2 ⟨L + 3, by omega⟩))) =
          Function.update U_x2 ⟨n, by omega⟩
            (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))) := by
        rw [hUx2_vals.1, hUx2_vals.2.1, hUx2_vals.2.2.1, hUx2_vals.2.2.2.1,
          hUx2_vals.2.2.2.2.1, hUx2_vals.2.2.2.2.2, Bool.true_and, hb_eq]
      have hmid_val' : Function.update (φ3 (φ2 (φ1 (φ0 x2)))) ⟨n, by omega⟩
          (xor (φ3 (φ2 (φ1 (φ0 x2))) ⟨n, by omega⟩) (φ3 (φ2 (φ1 (φ0 x2))) ⟨n + 1, by omega⟩ &&
            (φ3 (φ2 (φ1 (φ0 x2))) ⟨L, by omega⟩ && φ3 (φ2 (φ1 (φ0 x2))) ⟨L + 1, by omega⟩ &&
             φ3 (φ2 (φ1 (φ0 x2))) ⟨L + 2, by omega⟩ && φ3 (φ2 (φ1 (φ0 x2))) ⟨L + 3, by omega⟩))) =
          φ3 (φ2 (φ1 (φ0 x2'))) := by
        simpa only [U_x2, Function.comp_apply] using hmid_val.trans hU_x2'.symm
      have hleftU' : ψU (φ3 (φ2 (φ1 (φ0 x2')))) = x2' := hleftU x2'
      rw [hmid_val', hleftU']
      have hx2'_a : x2' ⟨n + 1, by omega⟩ = true := by
        dsimp only [x2']
        rw [Function.update_of_ne (fin_ne (by dsimp; omega)), hx2_a, hpk]
      have hfan_back : (fun q => if q.val < k then xor (x2' q) (x2' ⟨n + 1, by omega⟩) else x2' q) =
          Function.update (Function.update x ⟨n, by omega⟩
            (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega)))) ⟨n + 1, by omega⟩ true := by
        funext q
        by_cases hqk : q.val < k
        · have hne_n : q ≠ ⟨n, by omega⟩ := fin_ne (by dsimp; omega)
          have hne_a : q ≠ ⟨n + 1, by omega⟩ := fin_ne (by dsimp; omega)
          rw [ite_eq_left hqk, hx2'_a]
          simp only [Bool.xor_true, x2', Function.update_of_ne hne_n,
            Function.update_of_ne hne_a, x2, x1, hpk, hqk, ↓reduceIte]
          cases x q <;> rfl
        · by_cases hqa : q = ⟨n + 1, by omega⟩
          · rw [ite_eq_right hqk, hqa, Function.update_self, hx2'_a]
          · by_cases hqn : q = ⟨n, by omega⟩
            · rw [ite_eq_right hqk, Function.update_of_ne hqa, hqn]
              simp [x2']
            · simp [hqk, x2', Function.update_of_ne hqa, Function.update_of_ne hqn, x2, x1]
      rw [hfan_back]
      have hpref_back : prefixAnd (Function.update (Function.update x ⟨n, by omega⟩
          (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega)))) ⟨n + 1, by omega⟩ true) k (by omega) =
          true := by
        rw [prefixAnd_eq_true_iff]
        intro i
        rw [Function.update_of_ne (fin_ne (by dsimp; omega)),
          Function.update_of_ne (fin_ne (by dsimp; omega))]
        exact hx_k_true i
      rw [hpref_back]
      funext q
      by_cases hqa : q = ⟨n + 1, by omega⟩
      · subst hqa
        rw [Function.update_self, Function.update_of_ne (fin_ne (by dsimp; omega)),
          ite_eq_right (show ¬ (n + 1 < k) by omega), hx2'_a, hx_anc]
        rfl
      · simp [Function.update_of_ne hqa]
  · have hLenBoot : Cboot.length ≤ 4 * k - 8 := by
      simpa [Cboot, Circuit.mapWires] using (barencoDirtyToffoli_resources k hk3).1
    have hLenFan : Cfan.length ≤ 2 * k := by
      simpa [Cfan, Circuit.mapWires] using (fanoutCircuit_resources k).1
    have hLenMid : Cmid.length ≤ 12 := by
      simpa [Cmid, Circuit.mapWires] using (barencoDirtyToffoli_resources 5 (by omega)).1
    have hLenU : U.length ≤ 48 * 2 ^ L + 16 * L := by
      have : U.length = B0.length + B1.length + B2.length + B3.length := by
        simp only [U, List.length_append]
      omega
    simp only [Cfull, List.length_append, List.length_reverse]
    omega
  · have hDepBoot : circuitDepth Cboot ≤ 4 * k - 8 := by
      rw [circuitDepth_mapWires]; exact (barencoDirtyToffoli_resources k hk3).2
    have hDepFan : circuitDepth Cfan ≤ 2 * Nat.clog 2 k + 1 := by
      rw [circuitDepth_mapWires]; exact (fanoutCircuit_resources k).2
    have hDepMid : circuitDepth Cmid ≤ 12 := by
      rw [circuitDepth_mapWires]; exact (barencoDirtyToffoli_resources 5 (by omega)).2
    have hDepU : circuitDepth U ≤ 64 * L := by
      have h1 := circuitDepth_append_le (B0 ++ B1 ++ B2) B3
      have h2 := circuitDepth_append_le (B0 ++ B1) B2
      have h3 := circuitDepth_append_le B0 B1
      dsimp only [U] at h1 h2 h3 ⊢
      omega
    have hDepUrev : circuitDepth U.reverse = circuitDepth U :=
      circuitDepth_reverse U (arity_pos_of_isOver_nct hOverU)
    have hDepTot : circuitDepth Cfull ≤
        2 * circuitDepth Cboot + 2 * circuitDepth Cfan + 2 * circuitDepth U +
          circuitDepth Cmid := by
      have h1 := circuitDepth_append_le (Cboot ++ Cfan ++ U ++ Cmid ++ U.reverse ++ Cfan) Cboot
      have h2 := circuitDepth_append_le (Cboot ++ Cfan ++ U ++ Cmid ++ U.reverse) Cfan
      have h3 := circuitDepth_append_le (Cboot ++ Cfan ++ U ++ Cmid) U.reverse
      have h4 := circuitDepth_append_le (Cboot ++ Cfan ++ U) Cmid
      have h5 := circuitDepth_append_le (Cboot ++ Cfan) U
      have h6 := circuitDepth_append_le Cboot Cfan
      dsimp only [Cfull]; omega
    have hclog_k : Nat.clog 2 k ≤ L := (Nat.clog_le_iff_le_pow (by omega)).mpr h2L_ge
    have hL_le_clog : L + 2 ≤ Nat.clog 2 (n + 2) := by
      have hlt : 2 ^ (L + 1) < n + 2 := by omega
      have := (Nat.lt_clog_iff_pow_lt (by omega)).mpr hlt
      omega
    omega

/-- Exact 1-clean-ancilla `n`-controlled Toffoli on `n + 2` qubits
(controls `0 .. n - 1`, target `n`, clean ancilla `n + 1`), unconditionally constructed in
`O(n)` size and `O(log n)` depth over `nctGateSet`. -/
theorem exists_toffoli_one_ancilla (n : ℕ) :
    ∃ C : Circuit (n + 2),
      Circuit.IsOver nctGateSet C ∧
      (∀ (x : Fin (n + 2) → Bool), x ⟨n + 1, by omega⟩ = false →
        Circuit.eval C (ket x) =
          ket (Function.update x ⟨n, by omega⟩
            (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))))) ∧
      C.length ≤ 160 * n + 64 ∧
      circuitDepth C ≤ 160 * Nat.clog 2 (n + 2) + 64 := by
  by_cases hn_small : n < 64
  · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ (4 ≤ n ∧ n < 64) by omega) with
      rfl | rfl | rfl | rfl | ⟨hn4, hn64⟩
    · refine ⟨[notGate ⟨0, by omega⟩], isOver_notGate _, fun x _ => ?_,
        by simp, by rw [circuitDepth_singleton _ (by simp)]; omega⟩
      rw [(computesClassical_notGate _).eval x]
      congr 1; funext q
      fin_cases q <;> simp [Function.update, prefixAnd_zero]
    · refine ⟨[cnotGate ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)], isOver_cnotGate _ _ _,
        fun x _ => ?_, by simp, by rw [circuitDepth_singleton _ (by simp)]; omega⟩
      rw [(computesClassical_cnotGate _ _ _).eval x]
      congr 1; funext q
      fin_cases q <;> simp [Function.update, prefixAnd_succ, prefixAnd_zero]
    · refine ⟨[toffoliGate ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by decide) (by decide) (by decide)], isOver_toffoliGate _ _ _ _ _ _,
        fun x _ => ?_, by simp, by rw [circuitDepth_singleton _ (by simp)]; omega⟩
      rw [(computesClassical_toffoliGate _ _ _ _ _ _).eval x]
      congr 1; funext q
      fin_cases q <;> simp [Function.update, prefixAnd_succ, prefixAnd_zero]
    · let C : Circuit 5 :=
        [toffoliGate ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩ (by decide) (by decide) (by decide),
         toffoliGate ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) (by decide),
         toffoliGate ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩ (by decide) (by decide) (by decide)]
      have h1 := computesClassical_toffoliGate (N := 5) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩
        (by decide) (by decide) (by decide)
      have h2 := computesClassical_toffoliGate (N := 5) ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩
        (by decide) (by decide) (by decide)
      have h123 := computesClassical_append (computesClassical_append h1 h2) h1
      refine ⟨C, isOver_append (isOver_toffoliGate _ _ _ _ _ _)
          (isOver_append (isOver_toffoliGate _ _ _ _ _ _) (isOver_toffoliGate _ _ _ _ _ _)),
        fun x hx4 => ?_, by simp [C], ?_⟩
      · have hstep := h123.eval x
        change Circuit.eval C (ket x) = _ at hstep
        have hx4' : x 4 = false := hx4
        rw [hstep]; congr 1; funext q
        fin_cases q <;>
          simp [Function.update, hx4', prefixAnd_succ, prefixAnd_zero, Bool.and_comm,
            Bool.and_assoc]
      · have hd := circuitDepth_append_le
          ([toffoliGate (N := 5) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩
              (by decide) (by decide) (by decide)] ++
           [toffoliGate (N := 5) ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩
              (by decide) (by decide) (by decide)])
          [toffoliGate (N := 5) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩
              (by decide) (by decide) (by decide)]
        have hd2 := circuitDepth_append_le
          [toffoliGate (N := 5) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩
              (by decide) (by decide) (by decide)]
          [toffoliGate (N := 5) ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩
              (by decide) (by decide) (by decide)]
        rw [circuitDepth_singleton _ (by simp)] at hd hd2
        rw [circuitDepth_singleton _ (by simp)] at hd2
        have hCeq : C =
            ([toffoliGate (N := 5) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩
                (by decide) (by decide) (by decide)] ++
             [toffoliGate (N := 5) ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩
                (by decide) (by decide) (by decide)]) ++
            [toffoliGate (N := 5) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩
                (by decide) (by decide) (by decide)] := rfl
        rw [hCeq]
        omega
    · exact exists_toffoli_one_ancilla_mid n hn4 hn64
  · exact exists_toffoli_one_ancilla_large n (by omega)

/-! ### Negated-control multi-Toffoli (`σ_S` pattern matching) -/

/-- Circuit matching a fixed bit pattern `s : Fin n → Bool` on `n` controls with `1` clean ancilla
(size `≤ 162 * n + 64`, depth `≤ 160 * ⌈log₂(n + 2)⌉ + 66`). -/
theorem exists_pattern_toffoli_one_ancilla (n : ℕ) (s : Fin n → Bool) :
    ∃ C : Circuit (n + 2),
      Circuit.IsOver nctGateSet C ∧
      (∀ (x : Fin (n + 2) → Bool), x ⟨n + 1, by omega⟩ = false →
        Circuit.eval C (ket x) =
          ket (Function.update x ⟨n, by omega⟩
            (xor (x ⟨n, by omega⟩) (decide (∀ i : Fin n, x ⟨i.val, by omega⟩ = s i))))) ∧
      C.length ≤ 162 * n + 64 ∧
      circuitDepth C ≤ 160 * Nat.clog 2 (n + 2) + 66 := by
  obtain ⟨Ctof, hOverTof, hEvalTof, hLenTof, hDepTof⟩ := exists_toffoli_one_ancilla n
  let maskList : List (Fin n) := (List.finRange n).filter (fun i => !s i)
  let Cnot : Circuit (n + 2) := maskList.map (fun i => notGate ⟨i.val, by omega⟩)
  have hOverNot : Circuit.IsOver nctGateSet Cnot := by
    intro g hg
    rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
    exact notGate_mem_nctGateSet _
  have hLenNot : Cnot.length ≤ n := by
    calc Cnot.length = maskList.length := List.length_map _
      _ ≤ (List.finRange n).length := List.length_filter_le _ _
      _ = n := List.length_finRange
  have hDepNot : circuitDepth Cnot ≤ 1 := by
    have hflat : Cnot = maskList.flatMap (fun i => [notGate (N := n + 2) ⟨i.val, by omega⟩]) := by
      dsimp only [Cnot]
      induction maskList with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [hflat]
    refine circuitDepth_flatMap_le_of_pairwise_disjoint maskList _ ?_ ?_
    · intro i _; exact le_of_eq (circuitDepth_singleton _ (by simp))
    · refine List.Pairwise.imp_of_mem ?_ ((List.nodup_finRange n).filter _)
      intro a b _ _ hab
      rw [circuitsDisjoint_iff, Finset.disjoint_left]
      intro q hqa hqb
      rw [mem_circuitWires] at hqa hqb
      rcases hqa with ⟨g₁, hg₁, hqa⟩
      rcases hqb with ⟨g₂, hg₂, hqb⟩
      rw [List.mem_singleton] at hg₁ hg₂
      subst hg₁; subst hg₂
      rw [wireSet_notGate] at hqa hqb
      simp only [Finset.mem_singleton] at hqa hqb
      subst hqa
      have hv := congrArg Fin.val hqb; dsimp at hv
      exact hab (Fin.ext hv)
  let φNot : (Fin (n + 2) → Bool) → Fin (n + 2) → Bool := fun x q =>
    if hq : q.val < n then xor (x q) (!s ⟨q.val, hq⟩) else x q
  have hActNot : ComputesClassical Cnot φNot := by
    suffices h : ∀ (l : List (Fin n)), l.Nodup →
        ComputesClassical (l.map fun i => notGate (N := n + 2) ⟨i.val, by omega⟩)
          (fun x q => if hq : q.val < n then if (⟨q.val, hq⟩ : Fin n) ∈ l then !(x q) else x q
            else x q) by
      rw [computesClassical_iff]
      intro x
      rw [(h maskList ((List.nodup_finRange n).filter _)).eval x]
      congr 1; funext q
      by_cases hq : q.val < n
      · simp only [φNot, hq, ↓reduceDIte, maskList, List.mem_filter, List.mem_finRange, true_and]
        cases s ⟨q.val, hq⟩ <;> cases x q <;> rfl
      · simp [φNot, hq]
    intro l hl
    induction l with
    | nil =>
      rw [computesClassical_iff]
      intro x
      have : (fun q : Fin (n + 2) =>
          if hq : q.val < n then
            if (⟨q.val, hq⟩ : Fin n) ∈ ([] : List (Fin n)) then !(x q) else x q
          else x q) = x := by funext q; simp
      rw [this]; exact computesClassical_nil.eval x
    | cons a l ih =>
      obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
      have h1 := computesClassical_notGate (N := n + 2) ⟨a.val, by omega⟩
      have h2 := ih hl'
      rw [computesClassical_iff]
      intro x
      have hcomp := (computesClassical_append h1 h2).eval x
      change Circuit.eval _ (ket x) = _ at hcomp
      rw [List.map_cons, ← List.singleton_append, hcomp]
      congr 1; funext q
      simp only [Function.comp_apply]
      by_cases hqa : q = ⟨a.val, by omega⟩
      · subst hqa
        have hnot : ¬ (⟨a.val, a.isLt⟩ : Fin n) ∈ l := ha
        simp [a.isLt, hnot, Function.update_self]
      · rw [Function.update_of_ne hqa]
        by_cases hqn : q.val < n
        · simp only [hqn, ↓reduceDIte]
          by_cases hql : (⟨q.val, hqn⟩ : Fin n) ∈ l
          · have hmem : (⟨q.val, hqn⟩ : Fin n) ∈ a :: l := List.mem_cons_of_mem a hql
            simp [hql, hmem]
          · have hnot : ¬ (⟨q.val, hqn⟩ : Fin n) ∈ a :: l := by
              intro hmem
              rcases List.mem_cons.mp hmem with heq | hml
              · apply hqa; ext; have := congrArg Fin.val heq; dsimp at this; omega
              · exact hql hml
            simp [hql, hnot]
        · simp [hqn]
  refine ⟨Cnot ++ Ctof ++ Cnot,
    isOver_append (isOver_append hOverNot hOverTof) hOverNot, ?_, ?_, ?_⟩
  · intro x hx
    rw [Circuit.eval_append, Circuit.eval_append, hActNot.eval x]
    have hanc' : φNot x ⟨n + 1, by omega⟩ = false := by
      simp [φNot, hx]
    rw [hEvalTof (φNot x) hanc', hActNot.eval]
    congr 1; funext q
    by_cases hqn : q = ⟨n, by omega⟩
    · subst hqn
      simp only [φNot, show ¬ n < n by omega, ↓reduceDIte, Function.update_self]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [prefixAnd_eq_true_iff, decide_eq_true_eq]
      constructor
      · intro h i
        have hi := h i
        simp only [i.isLt, ↓reduceDIte] at hi
        cases hx' : x ⟨i.val, by omega⟩ <;> cases hs' : s i <;> simp_all
      · intro h i
        simp only [i.isLt, ↓reduceDIte, h i]
        cases s i <;> rfl
    · rw [Function.update_of_ne hqn]
      by_cases hlt : q.val < n
      · simp only [φNot, hlt, ↓reduceDIte, Function.update_of_ne hqn]
        cases x q <;> cases s ⟨q.val, hlt⟩ <;> rfl
      · simp [φNot, hlt, Function.update_of_ne hqn]
  · simp only [List.length_append]
    omega
  · have h1 := circuitDepth_append_le (Cnot ++ Ctof) Cnot
    have h2 := circuitDepth_append_le Cnot Ctof
    omega

/-! ### Theorem `thm:Toffoli` (`main.tex:185-187`) -/

/-- **Theorem (`thm:Toffoli`, `main.tex:185-187`, citing Nie–Zi–Sun 2024)**:
Unconditional proof under standard Lean axioms that an `n`-controlled Toffoli gate can be
implemented over `nctGateSet` in `O(n)` size, `O(log n)` depth, and `1` clean ancilla. -/
theorem thm_toffoli :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ C : Circuit (n + 2),
        Circuit.IsOver nctGateSet C ∧
        (∀ (x : Fin (n + 2) → Bool), x ⟨n + 1, by omega⟩ = false →
          Circuit.eval C (ket x) =
            ket (Function.update x ⟨n, by omega⟩
              (xor (x ⟨n, by omega⟩) (prefixAnd x n (by omega))))) ∧
        (C.length : ℝ) ≤ C_s * n ∧
        (circuitDepth C : ℝ) ≤ C_d * Real.logb 2 n := by
  refine ⟨224, 544, by norm_num, by norm_num, fun n hn => ?_⟩
  obtain ⟨C, hOver, hEval, hLen, hDep⟩ := exists_toffoli_one_ancilla n
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num; exact_mod_cast hn
  have hclog : (Nat.clog 2 (n + 2) : ℝ) ≤ Real.logb 2 n + 2 := by
    have hpos : 1 ≤ Nat.clog 2 (n + 2) := by
      have := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (show 2 ^ 0 < n + 2 by norm_num)
      omega
    have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 :=
      (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    have hle2n : n + 2 ≤ 2 * n := by omega
    have hlt2n : 2 ^ (Nat.clog 2 (n + 2) - 1) < 2 * n := lt_of_lt_of_le hlt hle2n
    have hreal : (2 : ℝ) ^ (Nat.clog 2 (n + 2) - 1) < 2 * (n : ℝ) := by exact_mod_cast hlt2n
    have hlog_gt : ((Nat.clog 2 (n + 2) - 1 : ℕ) : ℝ) < Real.logb 2 (2 * n) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
      simpa [Real.rpow_natCast] using hreal
    have hlog2 : Real.logb 2 (2 * (n : ℝ)) = 1 + Real.logb 2 n := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    have hcast : ((Nat.clog 2 (n + 2) - 1 : ℕ) : ℝ) = (Nat.clog 2 (n + 2) : ℝ) - 1 :=
      by simpa using Nat.cast_sub (R := ℝ) hpos
    linarith
  refine ⟨C, hOver, hEval, ?_, ?_⟩
  · have hLenR : (C.length : ℝ) ≤ 160 * (n : ℝ) + 64 := by exact_mod_cast hLen
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · have hDepR : (circuitDepth C : ℝ) ≤ 160 * (Nat.clog 2 (n + 2) : ℝ) + 64 := by
      exact_mod_cast hDep
    linarith

end Papers.arxiv_2607_28402
