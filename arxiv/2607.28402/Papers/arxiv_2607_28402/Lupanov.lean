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

public import Papers.arxiv_2607_28402.AllBoolFuncs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lupanov Optimal-Size Boolean Oracle (`arXiv:2607.28402`, §4.2)

This module proves `thm_general_optimal_size` (`thm:general_optimal_size`, `main.tex:307-326`,
citing Lupanov 1970): any Boolean function `f : (Fin n → Bool) → Bool` can be implemented over
`nctGateSet` in `O(2^n / n)` size and `O(n)` depth using `⌊4 · 2^n / n⌋ + n · 2^(n / 2)`
clean ancillas.
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private theorem fin_ne' {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab => h (congrArg Fin.val hab)

/-! ### Two-bit equality flag gadget -/

/-- Circuit on `3` wires toggling wire `2` iff `(w 0 == b₀) && (w 1 == b₁)`. -/
noncomputable def twoBitFlagCircuit (b₀ b₁ : Bool) : Circuit 3 :=
  let pre0 : Circuit 3 := if b₀ then [] else [notGate ⟨0, by omega⟩]
  let pre1 : Circuit 3 := if b₁ then [] else [notGate ⟨1, by omega⟩]
  let tof : Circuit 3 :=
    [toffoliGate ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide) (by decide)]
  pre0 ++ pre1 ++ tof ++ pre1 ++ pre0

private theorem isOver_twoBitFlagCircuit (b₀ b₁ : Bool) :
    Circuit.IsOver nctGateSet (twoBitFlagCircuit b₀ b₁) := by
  unfold twoBitFlagCircuit
  have h0 : Circuit.IsOver nctGateSet
      (if b₀ then ([] : Circuit 3) else [notGate ⟨0, by omega⟩]) := by
    cases b₀ <;> simp [isOver_notGate, isOver_nil]
  have h1 : Circuit.IsOver nctGateSet
      (if b₁ then ([] : Circuit 3) else [notGate ⟨1, by omega⟩]) := by
    cases b₁ <;> simp [isOver_notGate, isOver_nil]
  exact isOver_append (isOver_append (isOver_append (isOver_append h0 h1)
    (isOver_toffoliGate _ _ _ _ _ _)) h1) h0

private theorem twoBitFlagCircuit_resources (b₀ b₁ : Bool) :
    (twoBitFlagCircuit b₀ b₁).length ≤ 5 ∧ circuitDepth (twoBitFlagCircuit b₀ b₁) ≤ 5 := by
  have hlen : (twoBitFlagCircuit b₀ b₁).length ≤ 5 := by
    unfold twoBitFlagCircuit
    cases b₀ <;> cases b₁ <;> simp
  exact ⟨hlen, (circuitDepth_le_length _).trans hlen⟩

private theorem computesClassical_twoBitFlagCircuit (b₀ b₁ : Bool) :
    ComputesClassical (twoBitFlagCircuit b₀ b₁)
      (fun w => Function.update w ⟨2, by omega⟩
        (xor (w ⟨2, by omega⟩) ((w ⟨0, by omega⟩ == b₀) && (w ⟨1, by omega⟩ == b₁)))) := by
  rw [computesClassical_iff]; intro w
  unfold twoBitFlagCircuit
  have h0 : ComputesClassical (if b₀ then ([] : Circuit 3) else [notGate ⟨0, by omega⟩])
      (fun z => Function.update z ⟨0, by omega⟩ (z ⟨0, by omega⟩ == b₀)) := by
    cases b₀
    · simpa using computesClassical_notGate (N := 3) ⟨0, by omega⟩
    · rw [computesClassical_iff]; intro z
      have : Function.update z ⟨0, by omega⟩ (z ⟨0, by omega⟩ == true) = z := by
        funext i; by_cases hi : i = ⟨0, by omega⟩
        · subst hi; cases z ⟨0, by omega⟩ <;> simp
        · simp
      rw [ite_eq_left rfl, this]; exact computesClassical_nil.eval z
  have h1 : ComputesClassical (if b₁ then ([] : Circuit 3) else [notGate ⟨1, by omega⟩])
      (fun z => Function.update z ⟨1, by omega⟩ (z ⟨1, by omega⟩ == b₁)) := by
    cases b₁
    · simpa using computesClassical_notGate (N := 3) ⟨1, by omega⟩
    · rw [computesClassical_iff]; intro z
      have : Function.update z ⟨1, by omega⟩ (z ⟨1, by omega⟩ == true) = z := by
        funext i; by_cases hi : i = ⟨1, by omega⟩
        · subst hi; cases z ⟨1, by omega⟩ <;> simp
        · simp
      rw [ite_eq_left rfl, this]; exact computesClassical_nil.eval z
  have htof := computesClassical_toffoliGate (N := 3) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (by decide) (by decide) (by decide)
  have hcomp := computesClassical_append (computesClassical_append (computesClassical_append
    (computesClassical_append h0 h1) htof) h1) h0
  rw [hcomp.eval w]; congr 1; funext i
  fin_cases i <;> cases b₀ <;> cases b₁ <;>
    cases hw0 : w 0 <;> cases hw1 : w 1 <;> cases hw2 : w 2 <;> simp_all

/-! ### Theorem `thm:general_optimal_size` (`main.tex:307-326`, Lupanov 1970) -/

/-- Exact integer ancilla budget `⌊4 * 2^n / n⌋ + n * 2^(n / 2)` from `thm:general_optimal_size`. -/
@[expose] def lupanovAncilla (n : ℕ) : ℕ := 4 * 2 ^ n / n + n * 2 ^ (n / 2)

/-- Closed-form characterization of `lupanovAncilla`. -/
theorem lupanovAncilla_eq (n : ℕ) :
    lupanovAncilla n = 4 * 2 ^ n / n + n * 2 ^ (n / 2) := rfl

private theorem mul_two_pow_half_le (n : ℕ) (hn : 16 ≤ n) : n * 2 ^ (n / 2) ≤ 2 ^ n := by
  have hhalf : ∀ k : ℕ, 8 ≤ k → (2 * k + 1) * 2 ^ k ≤ 2 ^ (2 * k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk8 : 8 ≤ k
      · have h1 := ih hk8
        have h2 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by ring
        have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        have h4 : (2 * (k + 1) + 1) * (2 * 2 ^ k) ≤ 4 * ((2 * k + 1) * 2 ^ k) := by
          have : 2 * (k + 1) + 1 ≤ 2 * (2 * k + 1) := by omega
          calc (2 * (k + 1) + 1) * (2 * 2 ^ k)
              ≤ (2 * (2 * k + 1)) * (2 * 2 ^ k) := Nat.mul_le_mul_right _ this
            _ = 4 * ((2 * k + 1) * 2 ^ k) := by ring
        rw [h2, h3]; exact h4.trans (Nat.mul_le_mul_left 4 h1)
      · have hk7 : k = 7 := by omega
        subst hk7; norm_num
  have h8 : 8 ≤ n / 2 := by omega
  have h1 := hhalf (n / 2) h8
  have h2 : n ≤ 2 * (n / 2) + 1 := by omega
  have h3 : 2 ^ (2 * (n / 2)) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  exact (Nat.mul_le_mul_right _ h2).trans (h1.trans h3)

/-- Core Lupanov construction for `n ≥ 16`: implements any `f : (Fin n → Bool) → Bool` over
`nctGateSet` with `lupanovAncilla n` clean ancillas, size `≤ 256 * (2^n / n)`, depth `≤ 120 * n`. -/
private theorem lupanov_large (n : ℕ) (hn : 16 ≤ n) (f : (Fin n → Bool) → Bool) :
    ∃ C : Circuit (n + 1 + lupanovAncilla n),
      Circuit.IsOver nctGateSet C ∧
      ImplementsBooleanOracle (fun x (_ : Fin 1) => f x) C ∧
      (C.length : ℝ) ≤ 256 * ((2 : ℝ) ^ n / (n : ℝ)) ∧
      (circuitDepth C : ℝ) ≤ 120 * (n : ℝ) := by
  let q := Nat.log 2 n - 1
  have hlog4 : 4 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by norm_num; omega)
  have hq3 : 3 ≤ q := by omega
  have hq1_eq : q + 1 = Nat.log 2 n := by omega
  have h2q1_le : 2 ^ (q + 1) ≤ n := by rw [hq1_eq]; exact Nat.pow_log_le_self 2 (by omega)
  have hn_lt_2q2 : n < 2 ^ (q + 2) := by
    rw [show q + 2 = Nat.log 2 n + 1 by omega]; exact Nat.lt_pow_succ_log_self (by omega) n
  have hK_half : 2 ^ q ≤ n / 2 := by
    have : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
    omega
  have hq_lt_half : q + 2 < n := by
    have : q < 2 ^ q := Nat.lt_two_pow_self
    omega
  let p' := n - q - 2
  have hp'_add : p' + 2 + q = n := by omega
  let K := 2 ^ q
  let G := 2 ^ K
  let M := 2 ^ p'
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hKG : K ≤ G := le_of_lt Nat.lt_two_pow_self
  have hG1 : 1 ≤ G := by omega
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hG_le : G ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) hK_half
  have hMn_lt : M * n < 2 ^ n := by
    calc M * n < M * 2 ^ (q + 2) := Nat.mul_lt_mul_of_pos_left hn_lt_2q2 (by omega)
      _ = 2 ^ (p' + (q + 2)) := by dsimp only [M]; rw [← Nat.pow_add]
      _ = 2 ^ n := by rw [show p' + (q + 2) = n by omega]
  have hM_le_div : M ≤ 2 ^ n / n := (Nat.le_div_iff_mul_le (by omega)).mpr (le_of_lt hMn_lt)
  have hG_le_div : G ≤ 2 ^ n / n :=
    (Nat.le_div_iff_mul_le (by omega)).mpr
      ((Nat.mul_le_mul_right _ hG_le).trans (by
        rw [Nat.mul_comm]; exact mul_two_pow_half_le n hn))
  -- Ancilla layout on `M_used = G + (K + (G - 1)) + M + M + 2 ≤ lupanovAncilla n`.
  let M_used := G + (K + (G - 1)) + M + M + 2
  have hM_used_le : M_used ≤ lupanovAncilla n := by
    unfold lupanovAncilla
    have h1 : 2 * M ≤ 4 * 2 ^ n / n := by
      have : 2 * M * n ≤ 4 * 2 ^ n := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    have h2 : 2 * G + K + 1 ≤ n * 2 ^ (n / 2) := by
      have h2half : 1 ≤ 2 ^ (n / 2) := Nat.one_le_two_pow
      have hK_le_2half : K ≤ 2 ^ (n / 2) := hKG.trans hG_le
      have : 4 * 2 ^ (n / 2) ≤ n * 2 ^ (n / 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    dsimp only [M_used]; omega
  -- Construct circuit on `N = n + 1 + M_used` and pad to `lupanovAncilla n`.
  let N := n + 1 + M_used
  -- Wire offsets:
  -- `0..p'-1`: xLow, `p'`: x_{p'}, `p'+1`: x_{p'+1}, `p'+2..n-1`: y (`q` bits), `n`: target `t`
  -- `offG = n + 1`: `G[0..G-1]`
  -- `offQ = n + 1 + G`: `K + (G - 1)` scratch wires for `allBoolFuncsCircuit q`
  -- `offM = n + 1 + G + K + (G - 1)`: `M[0..M-1]` (monomials on `xLow`)
  -- `offF = offM + M`: `F[0..M-1]` (reused as `M - 1` scratch for `monomialCircuit p'`)
  -- `wFlag = offF + M`, `wAcc = offF + M + 1`
  let offG := n + 1
  let offQ := n + 1 + G
  let offM := n + 1 + G + (K + (G - 1))
  let offF := offM + M
  let wFlag := offF + M
  let wAcc := offF + M + 1
  let eAll : Fin (q + G + (K + (G - 1))) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < q then ⟨p' + 2 + i.val, by dsimp only [N, M_used]; omega⟩
      else ⟨n + 1 + (i.val - q), by have := i.isLt; dsimp only [N, M_used]; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let Call := Circuit.mapWires eAll (allBoolFuncsCircuit q)
  let eMonP : Fin (p' + M + (M - 1)) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < p' then ⟨i.val, by dsimp only [N, M_used]; omega⟩
      else ⟨offM + (i.val - p'), by have := i.isLt; dsimp only [N, M_used, offM]; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let CmonP := Circuit.mapWires eMonP (monomialCircuit p')
  -- Assemble `Fin n → Bool` from `(xLow, b₀, b₁, y)`.
  let assemble : (Fin p' → Bool) → Bool → Bool → (Fin q → Bool) → Fin n → Bool :=
    fun xLow b₀ b₁ y i =>
      if h1 : i.val < p' then xLow ⟨i.val, h1⟩
      else if h2 : i.val = p' then b₀
      else if h3 : i.val = p' + 1 then b₁
      else y ⟨i.val - (p' + 2), by have := i.isLt; omega⟩
  let idxOf : Bool → Bool → Fin M → Fin G := fun b₀ b₁ m =>
    anfMask (fun y => anfCoeffBit (fun xLow => f (assemble xLow b₀ b₁ y)) m)
  let eFanF : Fin (G + M) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < G then ⟨offG + i.val, by dsimp only [N, M_used, offG]; omega⟩
      else ⟨offF + (i.val - G), by have := i.isLt; dsimp only [N, M_used, offF, offM]; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let eTofIn : Fin (2 * M + 1) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < 2 * M then ⟨offM + i.val, by dsimp only [N, M_used, offM]; omega⟩
      else ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let eFlag : Fin 3 ↪ Fin N :=
    finEmb (fun i =>
      if h0 : i.val = 0 then ⟨p', by dsimp only [N, M_used]; omega⟩
      else if h1 : i.val = 1 then ⟨p' + 1, by dsimp only [N, M_used]; omega⟩
      else ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let Ctrig : Circuit N :=
    [toffoliGate ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩
      ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩
      ⟨n, by dsimp only [N, M_used]; omega⟩
      (fin_ne' (by dsimp [wFlag, wAcc]; omega))
      (fin_ne' (by dsimp [wFlag, offF, offM]; omega))
      (fin_ne' (by dsimp [wAcc, offF, offM]; omega))]
  let passCirc : Bool → Bool → Circuit N := fun b₀ b₁ =>
    let CfanF := Circuit.mapWires eFanF (indexedFanoutCircuit (idxOf b₀ b₁))
    let Ctfi := Circuit.mapWires eTofIn (toffoliFaninCircuit M)
    let Cflg := Circuit.mapWires eFlag (twoBitFlagCircuit b₀ b₁)
    CfanF ++ Ctfi ++ Cflg ++ Ctrig ++ Cflg ++ Ctfi ++ CfanF
  let Ccore : Circuit N :=
    Call ++ CmonP ++ passCirc false false ++ passCirc false true ++
      passCirc true false ++ passCirc true true ++ CmonP.reverse ++ Call.reverse
  have hOverAll : Circuit.IsOver nctGateSet Call :=
    isOver_mapWires eAll (isOver_allBoolFuncsCircuit q)
  have hOverMonP : Circuit.IsOver nctGateSet CmonP :=
    isOver_mapWires eMonP (isOver_monomialCircuit p')
  have hOverPass : ∀ b₀ b₁, Circuit.IsOver nctGateSet (passCirc b₀ b₁) := fun b₀ b₁ =>
    isOver_append (isOver_append (isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_mapWires eFanF (isOver_indexedFanoutCircuit _))
      (isOver_mapWires eTofIn (isOver_toffoliFaninCircuit M)))
      (isOver_mapWires eFlag (isOver_twoBitFlagCircuit b₀ b₁)))
      (isOver_toffoliGate _ _ _ _ _ _))
      (isOver_mapWires eFlag (isOver_twoBitFlagCircuit b₀ b₁)))
      (isOver_mapWires eTofIn (isOver_toffoliFaninCircuit M)))
      (isOver_mapWires eFanF (isOver_indexedFanoutCircuit _))
  have hOverCore : Circuit.IsOver nctGateSet Ccore :=
    isOver_append (isOver_append (isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_append hOverAll hOverMonP) (hOverPass false false)) (hOverPass false true))
      (hOverPass true false)) (hOverPass true true)) (isOver_reverse hOverMonP))
      (isOver_reverse hOverAll)
  -- Correctness of `Ccore` as a Boolean oracle on `n + 1 + M_used` wires.
  have hImplCore : ImplementsBooleanOracle (fun x (_ : Fin 1) => f x) Ccore := by
    rw [implementsBooleanOracle_iff]; intro x t
    let xLow : Fin p' → Bool := fun i => x ⟨i.val, by omega⟩
    let y : Fin q → Bool := fun j => x ⟨p' + 2 + j.val, by omega⟩
    have hx_assem : x = assemble xLow (x ⟨p', by omega⟩) (x ⟨p' + 1, by omega⟩) y := by
      funext i; dsimp only [assemble, xLow, y]
      split_ifs with h1 h2 h3
      · rfl
      · congr 1; exact Fin.ext h2
      · congr 1; exact Fin.ext h3
      · congr 1; exact Fin.ext (by dsimp; omega)
    let prepared : (Fin 1 → Bool) → Fin N → Bool := fun t' i =>
      if h1 : i.val < n then x ⟨i.val, h1⟩
      else if h2 : i.val = n then t' 0
      else if h3 : i.val < offQ then evalAnfMask q (i.val - offG) y
      else if h4 : i.val < offM then false
      else if h5 : i.val < offF then monomialBit p' xLow (i.val - offM)
      else false
    -- Stage 1+2: `Call ++ CmonP` maps `padZero (n + 1) M_used (Fin.append x t')` to `prepared t'`.
    have hPrep : ∀ t' : Fin 1 → Bool,
        Circuit.eval (Call ++ CmonP) (ket (padZero (n + 1) M_used (Fin.append x t'))) =
          ket (prepared t') := by
      intro t'
      set w0 := padZero (n + 1) M_used (Fin.append x t')
      have hCall_sub := eval_allBoolFuncsCircuit q (w0 ∘ eAll) (fun r => by
        have hr_lt := r.isLt
        have he : eAll ⟨q + r.val, by dsimp only [G, K]; omega⟩ =
            ⟨n + 1 + r.val, by dsimp only [N, M_used, G, K]; omega⟩ := by
          ext; dsimp only [eAll]; rw [finEmb_apply]; dsimp
          split_ifs <;> (dsimp; omega)
        simp only [Function.comp_apply, he, w0]
        exact padZero_append_anc x t' ⟨r.val, by dsimp only [M_used, G, K]; omega⟩)
      rw [Circuit.eval_append, eval_mapWires_ket eAll (allBoolFuncsCircuit q) w0 _ hCall_sub]
      let w1 : Fin N → Bool := fun i =>
        if h1 : i.val < n then x ⟨i.val, h1⟩
        else if h2 : i.val = n then t' 0
        else if h3 : i.val < offQ then evalAnfMask q (i.val - offG) y
        else false
      let wAll : Fin (q + G + (K + (G - 1))) → Bool := fun i =>
        if h1 : i.val < q then (w0 ∘ eAll) i
        else if _ : i.val < q + 2 ^ (2 ^ q) then
          evalAnfMask q (i.val - q) (fun j => (w0 ∘ eAll) ⟨j.val, by omega⟩)
        else false
      have hw1_eq : glue eAll wAll w0 = w1 := by
        funext i
        by_cases h1 : i.val < p' + 2
        · have hnot : ∀ j, eAll j ≠ i := fun j hj => by
            have hv := congrArg Fin.val hj
            dsimp only [eAll] at hv; rw [finEmb_apply] at hv
            split_ifs at hv <;> (dsimp at hv; omega)
          rw [glue_of_not eAll _ w0 hnot]
          simp only [w1, show i.val < n by omega, ↓reduceDIte, w0]
          exact padZero_append_in x t' ⟨i.val, by omega⟩
        · by_cases h2 : i.val < n
          · have hie : i = eAll ⟨i.val - (p' + 2), by omega⟩ := by
              ext; dsimp only [eAll]; rw [finEmb_apply]; dsimp
              split_ifs <;> (dsimp; omega)
            conv_lhs => rw [hie]; rw [glue_apply_emb]
            dsimp only [wAll, w1, w0]
            rw [dite_eq_left (show i.val - (p' + 2) < q by omega), dite_eq_left h2]
            simp only [Function.comp_apply, ← hie]
            exact padZero_append_in x t' ⟨i.val, h2⟩
          · by_cases h3 : i.val = n
            · have hnot : ∀ j, eAll j ≠ i := fun j hj => by
                have hv := congrArg Fin.val hj
                dsimp only [eAll] at hv; rw [finEmb_apply] at hv
                split_ifs at hv <;> (dsimp at hv; omega)
              rw [glue_of_not eAll _ w0 hnot]
              dsimp only [w1, w0]
              rw [dite_eq_right h2, dite_eq_left h3]
              have hi_eq : i = ⟨n + (0 : Fin 1).val, by dsimp only [N, M_used]; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hi_eq]; exact padZero_append_out x t' 0
            · by_cases h4 : i.val < offM
              · have hie : i = eAll ⟨q + (i.val - (n + 1)), by dsimp only [offM] at h4; omega⟩ := by
                  ext; dsimp only [eAll]; rw [finEmb_apply]; dsimp
                  split_ifs <;> (dsimp; omega)
                conv_lhs => rw [hie]; rw [glue_apply_emb]
                dsimp only [wAll, w1]
                rw [dite_eq_right (show ¬ (q + (i.val - (n + 1)) < q) by omega),
                  dite_eq_right h2, dite_eq_right h3]
                by_cases h5 : i.val < offQ
                · rw [dite_eq_left (show q + (i.val - (n + 1)) < q + 2 ^ (2 ^ q) by
                      dsimp only [offQ, G, K] at *; omega), dite_eq_left h5]
                  congr 1
                  · dsimp only [offG]; omega
                  · funext j
                    have hej : eAll ⟨j.val, by omega⟩ =
                        ⟨p' + 2 + j.val, by dsimp only [N, M_used]; omega⟩ := by
                      ext; dsimp only [eAll]; rw [finEmb_apply]; dsimp
                      split_ifs <;> first | rfl | (dsimp; omega)
                    simp only [Function.comp_apply, hej, w0, y]
                    exact padZero_append_in x t' ⟨p' + 2 + j.val, by omega⟩
                · rw [dite_eq_right (show ¬ (q + (i.val - (n + 1)) < q + 2 ^ (2 ^ q)) by
                      dsimp only [offQ, G, K] at *; omega), dite_eq_right h5]
              · have hnot : ∀ j, eAll j ≠ i := fun j hj => by
                  have hv := congrArg Fin.val hj
                  dsimp only [eAll] at hv; rw [finEmb_apply] at hv
                  have := j.isLt; dsimp only [offM] at h4
                  split_ifs at hv <;> (dsimp at hv; omega)
                rw [glue_of_not eAll _ w0 hnot]
                simp only [w1, h2, h3, show ¬ i.val < offQ by dsimp only [offQ, offM] at *; omega,
                  ↓reduceDIte, w0]
                have := padZero_append_anc x t' (m := M_used)
                  ⟨i.val - (n + 1), by have := i.isLt; dsimp only [N] at this; omega⟩
                convert this using 2; ext; dsimp; omega
      rw [hw1_eq]
      have hMon_sub := eval_monomialCircuit p' (w1 ∘ eMonP)
        (fun m => by
          have he : eMonP ⟨p' + m.val, by omega⟩ =
              ⟨offM + m.val, by dsimp only [N, M_used, offM]; omega⟩ := by
            ext; dsimp only [eMonP]; rw [finEmb_apply]; dsimp
            split_ifs <;> (dsimp; omega)
          dsimp only [Function.comp_apply]; rw [he]; dsimp only [w1]
          rw [dite_eq_right (by dsimp only [offM]; omega),
            dite_eq_right (by dsimp only [offM]; omega),
            dite_eq_right (by dsimp only [offM, offQ]; omega)])
        (fun a => by
          have he : eMonP ⟨p' + M + a.val, by have := a.isLt; omega⟩ =
              ⟨offM + M + a.val, by have := a.isLt; dsimp only [N, M_used, offM]; omega⟩ := by
            ext; dsimp only [eMonP]; rw [finEmb_apply]; dsimp
            split_ifs <;> (dsimp; omega)
          dsimp only [Function.comp_apply]; rw [he]; dsimp only [w1]
          rw [dite_eq_right (by dsimp only [offM]; omega),
            dite_eq_right (by dsimp only [offM]; omega),
            dite_eq_right (by dsimp only [offM, offQ]; omega)])
      rw [eval_mapWires_ket eMonP (monomialCircuit p') w1 _ hMon_sub]
      congr 1; funext i
      by_cases h1 : i.val < p'
      · have hie : i = eMonP ⟨i.val, by omega⟩ := by
          ext; dsimp only [eMonP]; rw [finEmb_apply]; dsimp
          rw [dite_eq_left h1]
        rw [hie, glue_apply_emb]
        simp only [Function.comp_apply, h1, ↓reduceDIte, ← hie, w1, prepared,
          show i.val < n by omega]
      · by_cases h2 : i.val < offM
        · have hnot : ∀ j, eMonP j ≠ i := fun j hj => by
            have hv := congrArg Fin.val hj
            dsimp only [eMonP] at hv; rw [finEmb_apply] at hv
            split_ifs at hv <;> (dsimp at hv; omega)
          rw [glue_of_not eMonP _ w1 hnot]
          by_cases hn1 : i.val < n
          · simp [w1, prepared, hn1]
          · by_cases hn2 : i.val = n
            · simp [w1, prepared, hn2]
            · by_cases hn3 : i.val < offQ
              · simp [w1, prepared, hn1, hn2, hn3]
              · simp [w1, prepared, hn1, hn2, hn3, h2]
        · by_cases h3 : i.val < offF
          · have hie : i = eMonP ⟨p' + (i.val - offM), by dsimp only [offF] at h3; omega⟩ := by
              ext; dsimp only [eMonP]; rw [finEmb_apply]; dsimp
              split_ifs <;> (dsimp; omega)
            conv_lhs => rw [hie]; rw [glue_apply_emb]
            dsimp only [prepared]
            rw [dite_eq_right (show ¬ (p' + (i.val - offM) < p') by omega),
              ite_eq_left (show p' + (i.val - offM) < p' + 2 ^ p' by
                dsimp only [offF, M] at *; omega),
              dite_eq_right (show ¬ i.val < n by dsimp only [offM] at h2; omega),
              dite_eq_right (show i.val ≠ n by dsimp only [offM] at h2; omega),
              dite_eq_right (show ¬ i.val < offQ by dsimp only [offM, offQ] at *; omega),
              dite_eq_right h2, dite_eq_left h3]
            congr 1
            · funext j
              have hej : eMonP ⟨j.val, by omega⟩ =
                  ⟨j.val, by dsimp only [N, M_used]; omega⟩ := by
                ext; dsimp only [eMonP]; rw [finEmb_apply]; dsimp
                split_ifs <;> first | rfl | (dsimp; omega)
              simp [hej, w1, show j.val < n by omega, xLow]
            · omega
          · by_cases h4 : i.val < offF + (M - 1)
            · have hie : i = eMonP ⟨p' + (i.val - offM), by dsimp only [offF] at h4; omega⟩ := by
                ext; dsimp only [eMonP]; rw [finEmb_apply]; dsimp
                split_ifs <;> (dsimp; omega)
              conv_lhs => rw [hie]; rw [glue_apply_emb]
              dsimp only [prepared]
              rw [dite_eq_right (show ¬ (p' + (i.val - offM) < p') by omega),
                ite_eq_right (show ¬ (p' + (i.val - offM) < p' + 2 ^ p') by
                  dsimp only [offF, M] at *; omega),
                dite_eq_right (show ¬ i.val < n by dsimp only [offM] at h2; omega),
                dite_eq_right (show i.val ≠ n by dsimp only [offM] at h2; omega),
                dite_eq_right (show ¬ i.val < offQ by dsimp only [offM, offQ] at *; omega),
                dite_eq_right h2, dite_eq_right h3]
            · have hnot : ∀ j, eMonP j ≠ i := fun j hj => by
                have hv := congrArg Fin.val hj
                dsimp only [eMonP] at hv; rw [finEmb_apply] at hv
                have := j.isLt; dsimp only [offF] at h4
                split_ifs at hv <;> (dsimp at hv; omega)
              rw [glue_of_not eMonP _ w1 hnot]
              simp [w1, prepared, h2, h3,
                show ¬ i.val < n by dsimp only [offM] at h2; omega,
                show i.val ≠ n by dsimp only [offM] at h2; omega,
                show ¬ i.val < offQ by dsimp only [offM, offQ] at *; omega]
    -- Each pass toggles `t' 0` by `((x p' == b₀) && (x (p'+1) == b₁)) && f_c(xLow, y)`.
    have hPass : ∀ (b₀ b₁ : Bool) (t' : Fin 1 → Bool),
        Circuit.eval (passCirc b₀ b₁) (ket (prepared t')) =
          ket (prepared (fun _ => xor (t' 0)
            (((x ⟨p', by omega⟩ == b₀) && (x ⟨p' + 1, by omega⟩ == b₁)) &&
              f (assemble xLow b₀ b₁ y)))) := by
      intro b₀ b₁ t'
      dsimp only [passCirc]
      let CfanF := Circuit.mapWires eFanF (indexedFanoutCircuit (idxOf b₀ b₁))
      let Ctfi := Circuit.mapWires eTofIn (toffoliFaninCircuit M)
      let Cflg := Circuit.mapWires eFlag (twoBitFlagCircuit b₀ b₁)
      let flgVal : Bool := (x ⟨p', by omega⟩ == b₀) && (x ⟨p' + 1, by omega⟩ == b₁)
      let fcVal : Bool := f (assemble xLow b₀ b₁ y)
      let s1 : Fin N → Bool := fun i =>
        if hF : offF ≤ i.val ∧ i.val < offF + M then
          anfCoeffBit (fun xl => f (assemble xl b₀ b₁ y)) ⟨i.val - offF, by omega⟩
        else prepared t' i
      -- `evalAnfMask q (idxOf b₀ b₁ m) y = anfCoeffBit (fun xl => f (assemble xl b₀ b₁ y)) m`
      have hidx_eval : ∀ m : Fin M,
          evalAnfMask q (idxOf b₀ b₁ m).val y =
            anfCoeffBit (fun xl => f (assemble xl b₀ b₁ y)) m := fun m =>
        evalAnfMask_anfMask (fun y' => anfCoeffBit (fun xl => f (assemble xl b₀ b₁ y')) m) y
      have hFanF_act : ∀ (u : Fin N → Bool),
          (∀ j : Fin G, u ⟨offG + j.val, by dsimp only [N, M_used, offG]; omega⟩ =
            evalAnfMask q j.val y) →
          Circuit.eval CfanF (ket u) =
            ket (fun i =>
              if hF : offF ≤ i.val ∧ i.val < offF + M then
                xor (u i) (anfCoeffBit (fun xl => f (assemble xl b₀ b₁ y))
                  ⟨i.val - offF, by omega⟩)
              else u i) := by
        intro u huG
        rw [(computesClassical_mapWires eFanF
          (computesClassical_indexedFanoutCircuit (idxOf b₀ b₁))).eval u]
        congr 1; funext i
        by_cases hF : offF ≤ i.val ∧ i.val < offF + M
        · have hie : i = eFanF ⟨G + (i.val - offF), by omega⟩ := by
            ext; dsimp only [eFanF]; rw [finEmb_apply]; dsimp
            split_ifs <;> (dsimp; omega)
          rw [hie, glue_apply_emb]
          simp only [hF, and_self, ↓reduceDIte, show G ≤ G + (i.val - offF) by omega,
            Function.comp_apply, ← hie]
          have hidx_eq : idxOf b₀ b₁ ⟨G + (i.val - offF) - G, by omega⟩ =
              idxOf b₀ b₁ ⟨i.val - offF, by omega⟩ := by congr 1; ext; dsimp; omega
          have harg_eq : (⟨(idxOf b₀ b₁ ⟨G + (i.val - offF) - G, by omega⟩).val,
              by have := (idxOf b₀ b₁ ⟨G + (i.val - offF) - G, by omega⟩).isLt; omega⟩ :
              Fin (G + M)) =
              ⟨(idxOf b₀ b₁ ⟨i.val - offF, by omega⟩).val,
                by have := (idxOf b₀ b₁ ⟨i.val - offF, by omega⟩).isLt; omega⟩ :=
            Fin.ext (by dsimp; rw [hidx_eq])
          rw [harg_eq]
          have he_src : eFanF ⟨(idxOf b₀ b₁ ⟨i.val - offF, by omega⟩).val,
              by have := (idxOf b₀ b₁ ⟨i.val - offF, by omega⟩).isLt; omega⟩ =
              ⟨offG + (idxOf b₀ b₁ ⟨i.val - offF, by omega⟩).val,
                by have := (idxOf b₀ b₁ ⟨i.val - offF, by omega⟩).isLt
                   dsimp only [N, M_used, offG]; omega⟩ := by
            ext; dsimp only [eFanF]; rw [finEmb_apply]; dsimp
            rw [dite_eq_left (idxOf b₀ b₁ ⟨i.val - offF, by omega⟩).isLt]
          rw [he_src, huG, hidx_eval]
        · simp only [hF, ↓reduceDIte]
          by_cases hG : offG ≤ i.val ∧ i.val < offG + G
          · have hie : i = eFanF ⟨i.val - offG, by omega⟩ := by
              ext; dsimp only [eFanF]; rw [finEmb_apply]; dsimp
              split_ifs <;> (dsimp; omega)
            rw [hie, glue_apply_emb]
            simp [show ¬ (G ≤ i.val - offG) by omega, ← hie]
          · refine glue_of_not eFanF _ u fun j hj => ?_
            have hv := congrArg Fin.val hj
            dsimp only [eFanF] at hv; rw [finEmb_apply] at hv
            have := j.isLt
            split_ifs at hv
            · exact hG ⟨by dsimp at hv; omega, by dsimp at hv; omega⟩
            · exact hF ⟨by dsimp at hv; omega, by dsimp at hv; omega⟩
      have hTfi_act : ∀ (u : Fin N → Bool),
          (∀ m : Fin M, u ⟨offM + m.val, by dsimp only [N, M_used, offM]; omega⟩ =
            monomialBit p' xLow m.val) →
          (∀ m : Fin M, u ⟨offF + m.val, by dsimp only [N, M_used, offF, offM]; omega⟩ =
            anfCoeffBit (fun xl => f (assemble xl b₀ b₁ y)) m) →
          Circuit.eval Ctfi (ket u) =
            ket (Function.update u ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩
              (xor (u ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩) fcVal)) := by
        intro u huM huF
        rw [(computesClassical_mapWires eTofIn (computesClassical_toffoliFaninCircuit M)).eval u]
        congr 1; funext i
        have helast : eTofIn ⟨2 * M, by omega⟩ =
            ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩ := by
          ext; dsimp only [eTofIn]; rw [finEmb_apply]; dsimp
          split_ifs <;> first | rfl | (dsimp; omega)
        by_cases hi : i = ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩
        · subst hi
          rw [← helast, glue_apply_emb, Function.update_self, Function.update_self]
          simp only [Function.comp_apply, helast]
          congr 1
          dsimp only [fcVal]
          rw [eq_general_polynomial (fun xl => f (assemble xl b₀ b₁ y)) xLow]
          congr 1; funext m
          have he1 : eTofIn ⟨m.val, by omega⟩ =
              ⟨offM + m.val, by dsimp only [N, M_used, offM]; omega⟩ := by
            ext; dsimp only [eTofIn]; rw [finEmb_apply]; dsimp
            split_ifs <;> first | rfl | (dsimp; omega)
          have he2 : eTofIn ⟨M + m.val, by omega⟩ =
              ⟨offF + m.val, by dsimp only [N, M_used, offF, offM]; omega⟩ := by
            ext; dsimp only [eTofIn]; rw [finEmb_apply]; dsimp
            split_ifs <;> (dsimp; omega)
          rw [he1, he2, huM m, huF m, Bool.and_comm]
        · rw [Function.update_of_ne hi]
          by_cases hmem : ∃ j, eTofIn j = i
          · rcases hmem with ⟨j, rfl⟩
            have hne : j ≠ ⟨2 * M, by omega⟩ := fun h => hi (by rw [h, helast])
            rw [glue_apply_emb, Function.update_of_ne hne]; rfl
          · push Not at hmem; exact glue_of_not eTofIn _ u hmem
      have hFlg_act : ∀ (u : Fin N → Bool),
          u ⟨p', by dsimp only [N, M_used]; omega⟩ = x ⟨p', by omega⟩ →
          u ⟨p' + 1, by dsimp only [N, M_used]; omega⟩ = x ⟨p' + 1, by omega⟩ →
          Circuit.eval Cflg (ket u) =
            ket (Function.update u ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩
              (xor (u ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩) flgVal)) := by
        intro u hup0 hup1
        rw [(computesClassical_mapWires eFlag (computesClassical_twoBitFlagCircuit b₀ b₁)).eval u]
        congr 1; funext i
        have he0 : eFlag ⟨0, by omega⟩ = ⟨p', by dsimp only [N, M_used]; omega⟩ := by
          ext; dsimp only [eFlag]; rw [finEmb_apply]; simp
        have he1 : eFlag ⟨1, by omega⟩ = ⟨p' + 1, by dsimp only [N, M_used]; omega⟩ := by
          ext; dsimp only [eFlag]; rw [finEmb_apply]; simp
        have he2 : eFlag ⟨2, by omega⟩ =
            ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩ := by
          ext; dsimp only [eFlag]; rw [finEmb_apply]; simp
        by_cases hi : i = ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩
        · subst hi
          rw [← he2, glue_apply_emb, Function.update_self, Function.update_self]
          simp only [Function.comp_apply, he0, he1, he2, hup0, hup1, flgVal]
        · rw [Function.update_of_ne hi]
          by_cases hmem : ∃ j, eFlag j = i
          · rcases hmem with ⟨j, rfl⟩
            have hne : j ≠ ⟨2, by omega⟩ := fun h => hi (by rw [h, he2])
            rw [glue_apply_emb, Function.update_of_ne hne]; rfl
          · push Not at hmem; exact glue_of_not eFlag _ u hmem
      have huG0 : ∀ j : Fin G, prepared t' ⟨offG + j.val, by dsimp only [N, M_used, offG]; omega⟩ =
          evalAnfMask q j.val y := fun j => by
        have := j.isLt
        simp only [prepared, show ¬ (offG + j.val < n) by dsimp only [offG]; omega,
          show offG + j.val ≠ n by dsimp only [offG]; omega,
          show offG + j.val < offQ by dsimp only [offG, offQ]; omega, ↓reduceDIte]
        congr 1; omega
      have hs1_eq : (fun i : Fin N =>
          if hF : offF ≤ i.val ∧ i.val < offF + M then
            xor (prepared t' i)
              (anfCoeffBit (fun xl => f (assemble xl b₀ b₁ y)) ⟨i.val - offF, by omega⟩)
          else prepared t' i) = s1 := by
        funext i; by_cases hF : offF ≤ i.val ∧ i.val < offF + M
        · have h0 : prepared t' i = false := by
            simp [prepared,
              show ¬ i.val < n by dsimp only [offF, offM] at hF; omega,
              show i.val ≠ n by dsimp only [offF, offM] at hF; omega,
              show ¬ i.val < offQ by dsimp only [offF, offM, offQ] at *; omega,
              show ¬ i.val < offM by dsimp only [offF, offM] at hF; omega,
              show ¬ i.val < offF by omega]
          simp [s1, hF, h0]
        · simp [s1, hF]
      have hs1_M : ∀ m : Fin M, s1 ⟨offM + m.val, by dsimp only [N, M_used, offM]; omega⟩ =
          monomialBit p' xLow m.val := fun m => by
        have := m.isLt
        simp only [s1, show ¬ (offF ≤ offM + m.val ∧ offM + m.val < offF + M) by
          dsimp only [offF]; omega, ↓reduceDIte, prepared,
          show ¬ (offM + m.val < n) by dsimp only [offM]; omega,
          show offM + m.val ≠ n by dsimp only [offM]; omega,
          show ¬ (offM + m.val < offQ) by dsimp only [offM, offQ]; omega,
          show ¬ (offM + m.val < offM) by omega,
          show offM + m.val < offF by dsimp only [offF]; omega]
        congr 1; omega
      have hs1_F : ∀ m : Fin M, s1 ⟨offF + m.val, by dsimp only [N, M_used, offF, offM]; omega⟩ =
          anfCoeffBit (fun xl => f (assemble xl b₀ b₁ y)) m := fun m => by
        have := m.isLt
        dsimp only [s1]
        rw [dite_eq_left (by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
      have hs1_acc : s1 ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩ = false := by
        dsimp only [s1]; rw [dite_eq_right (by dsimp only [wAcc]; omega)]
        dsimp only [prepared]
        rw [dite_eq_right (by dsimp only [wAcc, offF, offM]; omega),
          dite_eq_right (by dsimp only [wAcc, offF, offM]; omega),
          dite_eq_right (by dsimp only [wAcc, offF, offM, offQ]; omega),
          dite_eq_right (by dsimp only [wAcc, offF, offM]; omega),
          dite_eq_right (by dsimp only [wAcc]; omega)]
      have hs1_flg : s1 ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩ = false := by
        dsimp only [s1]; rw [dite_eq_right (by dsimp only [wFlag]; omega)]
        dsimp only [prepared]
        rw [dite_eq_right (by dsimp only [wFlag, offF, offM]; omega),
          dite_eq_right (by dsimp only [wFlag, offF, offM]; omega),
          dite_eq_right (by dsimp only [wFlag, offF, offM, offQ]; omega),
          dite_eq_right (by dsimp only [wFlag, offF, offM]; omega),
          dite_eq_right (by dsimp only [wFlag]; omega)]
      have hs1_p0 : s1 ⟨p', by dsimp only [N, M_used]; omega⟩ = x ⟨p', by omega⟩ := by
        dsimp only [s1]; rw [dite_eq_right (by dsimp only [offF, offM]; omega)]
        dsimp only [prepared]; rw [dite_eq_left (by omega)]
      have hs1_p1 : s1 ⟨p' + 1, by dsimp only [N, M_used]; omega⟩ = x ⟨p' + 1, by omega⟩ := by
        dsimp only [s1]; rw [dite_eq_right (by dsimp only [offF, offM]; omega)]
        dsimp only [prepared]; rw [dite_eq_left (by omega)]
      have hFlagAcc : (⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩ : Fin N) ≠
          ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩ :=
        fin_ne' (by dsimp only [wFlag, wAcc]; omega)
      have hFlagN : (⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩ : Fin N) ≠
          ⟨n, by dsimp only [N, M_used]; omega⟩ :=
        fin_ne' (by dsimp only [wFlag, offF, offM]; omega)
      have hAccN : (⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩ : Fin N) ≠
          ⟨n, by dsimp only [N, M_used]; omega⟩ :=
        fin_ne' (by dsimp only [wAcc, offF, offM]; omega)
      simp only [Circuit.eval_append]
      rw [hFanF_act (prepared t') huG0, hs1_eq, hTfi_act s1 hs1_M hs1_F, hs1_acc, Bool.false_xor]
      set s2 := Function.update s1 ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩ fcVal
      have hs2_p0 : s2 ⟨p', by dsimp only [N, M_used]; omega⟩ = x ⟨p', by omega⟩ := by
        dsimp only [s2]
        rw [Function.update_of_ne (fin_ne' (by dsimp only [wAcc, offF, offM]; omega)), hs1_p0]
      have hs2_p1 : s2 ⟨p' + 1, by dsimp only [N, M_used]; omega⟩ = x ⟨p' + 1, by omega⟩ := by
        dsimp only [s2]
        rw [Function.update_of_ne (fin_ne' (by dsimp only [wAcc, offF, offM]; omega)), hs1_p1]
      have hs2_flg : s2 ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩ = false := by
        dsimp only [s2]; rw [Function.update_of_ne hFlagAcc, hs1_flg]
      rw [hFlg_act s2 hs2_p0 hs2_p1, hs2_flg, Bool.false_xor]
      set s3 := Function.update s2
        ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩ flgVal
      rw [(computesClassical_toffoliGate (N := N)
        ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩
        ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩
        ⟨n, by dsimp only [N, M_used]; omega⟩ hFlagAcc hFlagN hAccN).eval s3]
      set s4 := Function.update s3 ⟨n, by dsimp only [N, M_used]; omega⟩
        (xor (s3 ⟨n, by dsimp only [N, M_used]; omega⟩)
          (s3 ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩ &&
            s3 ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩))
      have hs4_p0 : s4 ⟨p', by dsimp only [N, M_used]; omega⟩ = x ⟨p', by omega⟩ := by
        dsimp only [s4, s3]
        rw [Function.update_of_ne (fin_ne' (by dsimp; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [wFlag, offF, offM]; omega)), hs2_p0]
      have hs4_p1 : s4 ⟨p' + 1, by dsimp only [N, M_used]; omega⟩ = x ⟨p' + 1, by omega⟩ := by
        dsimp only [s4, s3]
        rw [Function.update_of_ne (fin_ne' (by dsimp; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [wFlag, offF, offM]; omega)), hs2_p1]
      rw [hFlg_act s4 hs4_p0 hs4_p1]
      set s5 := Function.update s4
        ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩
        (xor (s4 ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩) flgVal)
      have hs5_M : ∀ m : Fin M, s5 ⟨offM + m.val, by dsimp only [N, M_used, offM]; omega⟩ =
          monomialBit p' xLow m.val := fun m => by
        have := m.isLt; dsimp only [s5, s4, s3, s2]
        rw [Function.update_of_ne (fin_ne' (by dsimp only [wFlag, offF]; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [offM]; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [wFlag, offF]; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [wAcc, offF]; omega)), hs1_M m]
      have hs5_F : ∀ m : Fin M, s5 ⟨offF + m.val, by dsimp only [N, M_used, offF, offM]; omega⟩ =
          anfCoeffBit (fun xl => f (assemble xl b₀ b₁ y)) m := fun m => by
        have := m.isLt; dsimp only [s5, s4, s3, s2]
        rw [Function.update_of_ne (fin_ne' (by dsimp only [wFlag]; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [offF, offM]; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [wFlag]; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [wAcc]; omega)), hs1_F m]
      rw [hTfi_act s5 hs5_M hs5_F]
      set s6 := Function.update s5
        ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩
        (xor (s5 ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩) fcVal)
      have hs6_G : ∀ j : Fin G, s6 ⟨offG + j.val, by dsimp only [N, M_used, offG]; omega⟩ =
          evalAnfMask q j.val y := fun j => by
        have := j.isLt; dsimp only [s6, s5, s4, s3, s2]
        rw [Function.update_of_ne (fin_ne' (by dsimp only [wAcc, offF, offM, offG]; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [wFlag, offF, offM, offG]; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [offG]; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [wFlag, offF, offM, offG]; omega)),
          Function.update_of_ne (fin_ne' (by dsimp only [wAcc, offF, offM, offG]; omega))]
        simp only [s1, show ¬ (offF ≤ offG + j.val ∧ offG + j.val < offF + M) by
          dsimp only [offF, offM, offG]; omega, ↓reduceDIte, huG0 j]
      rw [hFanF_act s6 hs6_G]
      congr 1; funext i
      by_cases hiF : offF ≤ i.val ∧ i.val < offF + M
      · simp only [hiF, and_self, ↓reduceDIte]
        have hs6_i : s6 i = anfCoeffBit (fun xl => f (assemble xl b₀ b₁ y))
            ⟨i.val - offF, by omega⟩ := by
          have hi_eq : i = ⟨offF + (i.val - offF), by dsimp only [N, M_used, offF, offM]; omega⟩ :=
            Fin.ext (by dsimp; omega)
          conv_lhs => rw [hi_eq]; dsimp only [s6]
          rw [Function.update_of_ne (fin_ne' (by dsimp only [wAcc]; omega))]
          exact hs5_F ⟨i.val - offF, by omega⟩
        rw [hs6_i, Bool.xor_self]
        dsimp only [prepared]
        rw [dite_eq_right (by dsimp only [offF, offM] at hiF; omega),
          dite_eq_right (by dsimp only [offF, offM] at hiF; omega),
          dite_eq_right (by dsimp only [offF, offM, offQ] at *; omega),
          dite_eq_right (by dsimp only [offF, offM] at hiF; omega),
          dite_eq_right (by omega)]
      · simp only [hiF, ↓reduceDIte]
        by_cases hiAcc : i = ⟨wAcc, by dsimp only [N, M_used, wAcc, offF, offM]; omega⟩
        · subst hiAcc
          simp only [s6, Function.update_self, s5, s4, s3, s2,
            Function.update_of_ne hFlagAcc.symm, Function.update_of_ne hAccN, Bool.xor_self]
          dsimp only [prepared]
          rw [dite_eq_right (by dsimp only [wAcc, offF, offM]; omega),
            dite_eq_right (by dsimp only [wAcc, offF, offM]; omega),
            dite_eq_right (by dsimp only [wAcc, offF, offM, offQ]; omega),
            dite_eq_right (by dsimp only [wAcc, offF, offM]; omega),
            dite_eq_right (by dsimp only [wAcc]; omega)]
        · dsimp only [s6]; rw [Function.update_of_ne hiAcc]
          by_cases hiFlg : i = ⟨wFlag, by dsimp only [N, M_used, wFlag, offF, offM]; omega⟩
          · subst hiFlg
            simp only [s5, Function.update_self, s4, s3, Function.update_of_ne hFlagN,
              Bool.xor_self]
            dsimp only [prepared]
            rw [dite_eq_right (by dsimp only [wFlag, offF, offM]; omega),
              dite_eq_right (by dsimp only [wFlag, offF, offM]; omega),
              dite_eq_right (by dsimp only [wFlag, offF, offM, offQ]; omega),
              dite_eq_right (by dsimp only [wFlag, offF, offM]; omega),
              dite_eq_right (by dsimp only [wFlag]; omega)]
          · dsimp only [s5]; rw [Function.update_of_ne hiFlg]
            by_cases hiN : i = ⟨n, by dsimp only [N, M_used]; omega⟩
            · subst hiN
              simp only [s4, Function.update_self, s3, s2,
                Function.update_of_ne hFlagN.symm, Function.update_of_ne hAccN.symm,
                Function.update_of_ne hFlagAcc.symm,
                s1, show ¬ (offF ≤ n ∧ n < offF + M) by dsimp only [offF, offM]; omega, ↓reduceDIte,
                prepared, show ¬ (n < n) by omega]
              rfl
            · simp only [s4, s3, s2, s1, Function.update_of_ne hiN, Function.update_of_ne hiFlg,
                Function.update_of_ne hiAcc, hiF, ↓reduceDIte, prepared]
              by_cases h1 : i.val < n
              · simp [h1]
              · have h2 : i.val ≠ n := fun h => hiN (Fin.ext h)
                simp [h1, h2]
    -- Combine all 4 passes and uncompute `CmonP` and `Call`.
    let tFinal : Fin 1 → Bool := fun _ => xor (t 0) (f x)
    have h4passes :
        xor (xor (xor (xor (t 0)
            (((x ⟨p', by omega⟩ == false) && (x ⟨p' + 1, by omega⟩ == false)) &&
              f (assemble xLow false false y)))
            (((x ⟨p', by omega⟩ == false) && (x ⟨p' + 1, by omega⟩ == true)) &&
              f (assemble xLow false true y)))
            (((x ⟨p', by omega⟩ == true) && (x ⟨p' + 1, by omega⟩ == false)) &&
              f (assemble xLow true false y)))
            (((x ⟨p', by omega⟩ == true) && (x ⟨p' + 1, by omega⟩ == true)) &&
              f (assemble xLow true true y)) = xor (t 0) (f x) := by
      conv_rhs => rw [hx_assem]
      cases x ⟨p', by omega⟩ <;> cases x ⟨p' + 1, by omega⟩ <;> simp
    have hCoreRun :
        Circuit.eval (Call ++ CmonP ++ passCirc false false ++ passCirc false true ++
            passCirc true false ++ passCirc true true)
          (ket (padZero (n + 1) M_used (Fin.append x t))) =
        Circuit.eval (Call ++ CmonP) (ket (padZero (n + 1) M_used (Fin.append x tFinal))) := by
      have hEval5 : ∀ (A B C D E : Circuit N) v,
          Circuit.eval (A ++ B ++ C ++ D ++ E) v =
            Circuit.eval E (Circuit.eval D (Circuit.eval C (Circuit.eval B (Circuit.eval A v)))) :=
        fun _ _ _ _ _ _ => by simp only [Circuit.eval_append]
      let stepT : Bool → Bool → (Fin 1 → Bool) → Fin 1 → Bool := fun b₀ b₁ t' _ =>
        xor (t' 0) (((x ⟨p', by omega⟩ == b₀) && (x ⟨p' + 1, by omega⟩ == b₁)) &&
          f (assemble xLow b₀ b₁ y))
      let t1 := stepT false false t
      let t2 := stepT false true t1
      let t3 := stepT true false t2
      have hp1 : Circuit.eval (passCirc false false) (ket (prepared t)) = ket (prepared t1) :=
        hPass false false t
      have hp2 : Circuit.eval (passCirc false true) (ket (prepared t1)) = ket (prepared t2) :=
        hPass false true t1
      have hp3 : Circuit.eval (passCirc true false) (ket (prepared t2)) = ket (prepared t3) :=
        hPass true false t2
      have hp4 : Circuit.eval (passCirc true true) (ket (prepared t3)) =
          ket (prepared (stepT true true t3)) := hPass true true t3
      rw [hEval5 (Call ++ CmonP) (passCirc false false) (passCirc false true)
        (passCirc true false) (passCirc true true),
        hPrep t, hp1, hp2, hp3, hp4, hPrep tFinal]
      congr 1; funext i
      dsimp only [prepared, tFinal, t3, t2, t1, stepT]
      by_cases h1 : i.val < n
      · rw [dite_eq_left h1, dite_eq_left h1]
      · by_cases h2 : i.val = n
        · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_left h2, dite_eq_left h2]
          exact h4passes
        · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h2, dite_eq_right h2]
    have hCcore_eq : Ccore = (Call ++ CmonP ++ passCirc false false ++ passCirc false true ++
        passCirc true false ++ passCirc true true) ++ (Call ++ CmonP).reverse := by
      simp [Ccore, List.append_assoc]
    rw [hCcore_eq, Circuit.eval_append, hCoreRun,
      eval_reverse_eval_of_isOver_nct (isOver_append hOverAll hOverMonP)]
    congr 1; funext i
    have ht_eq : (fun j : Fin 1 => xor (t j) (f x)) = tFinal := by
      funext j; fin_cases j; rfl
    rw [ht_eq]
  -- Resource bounds on `Ccore`, then pad ancillas to `lupanovAncilla n`.
  have hLenAll : Call.length ≤ 16 * G := by
    simpa [Call, Circuit.mapWires] using (allBoolFuncsCircuit_resources q).1
  have hDepAll : circuitDepth Call ≤ 16 * K + 8 := by
    rw [circuitDepth_mapWires]; exact (allBoolFuncsCircuit_resources q).2
  have hLenMonP : CmonP.length ≤ 5 * M := by
    simpa [CmonP, Circuit.mapWires] using (monomialCircuit_resources p').1
  have hDepMonP : circuitDepth CmonP ≤ 5 * p' + 3 := by
    rw [circuitDepth_mapWires]; exact (monomialCircuit_resources p').2
  have hPassRes : ∀ b₀ b₁, (passCirc b₀ b₁).length ≤ 16 * M + 13 ∧
      circuitDepth (passCirc b₀ b₁) ≤ 20 * p' + 31 := by
    intro b₀ b₁
    have hF1 : (Circuit.mapWires eFanF (indexedFanoutCircuit (idxOf b₀ b₁))).length ≤ 2 * M := by
      simpa [Circuit.mapWires] using (indexedFanoutCircuit_resources (idxOf b₀ b₁)).1
    have hF2 : circuitDepth (Circuit.mapWires eFanF (indexedFanoutCircuit (idxOf b₀ b₁))) ≤
        2 * p' + 1 := by
      rw [circuitDepth_mapWires]
      have h := (indexedFanoutCircuit_resources (idxOf b₀ b₁)).2
      rw [show Nat.clog 2 M = p' from Nat.clog_pow 2 p' (by omega)] at h; exact h
    have hT1 : (Circuit.mapWires eTofIn (toffoliFaninCircuit M)).length ≤ 6 * M + 1 := by
      simpa [Circuit.mapWires] using (toffoliFaninCircuit_resources M).1
    have hT2 : circuitDepth (Circuit.mapWires eTofIn (toffoliFaninCircuit M)) ≤ 8 * p' + 9 := by
      rw [circuitDepth_mapWires]
      have h := (toffoliFaninCircuit_resources M).2
      rw [show Nat.clog 2 M = p' from Nat.clog_pow 2 p' (by omega)] at h; exact h
    have hB1 : (Circuit.mapWires eFlag (twoBitFlagCircuit b₀ b₁)).length ≤ 5 := by
      simpa [Circuit.mapWires] using (twoBitFlagCircuit_resources b₀ b₁).1
    have hB2 : circuitDepth (Circuit.mapWires eFlag (twoBitFlagCircuit b₀ b₁)) ≤ 5 := by
      rw [circuitDepth_mapWires]; exact (twoBitFlagCircuit_resources b₀ b₁).2
    have hTr2 : circuitDepth Ctrig = 1 := circuitDepth_singleton _ (by simp)
    constructor
    · simp only [passCirc, Ctrig, List.length_append, List.length_singleton]; omega
    · let c1 := Circuit.mapWires eFanF (indexedFanoutCircuit (idxOf b₀ b₁))
      let c2 := Circuit.mapWires eTofIn (toffoliFaninCircuit M)
      let c3 := Circuit.mapWires eFlag (twoBitFlagCircuit b₀ b₁)
      change circuitDepth c1 ≤ _ at hF2
      change circuitDepth c2 ≤ _ at hT2
      change circuitDepth c3 ≤ _ at hB2
      have d1 := circuitDepth_append_le (c1 ++ c2 ++ c3 ++ Ctrig ++ c3 ++ c2) c1
      have d2 := circuitDepth_append_le (c1 ++ c2 ++ c3 ++ Ctrig ++ c3) c2
      have d3 := circuitDepth_append_le (c1 ++ c2 ++ c3 ++ Ctrig) c3
      have d4 := circuitDepth_append_le (c1 ++ c2 ++ c3) Ctrig
      have d5 := circuitDepth_append_le (c1 ++ c2) c3
      have d6 := circuitDepth_append_le c1 c2
      change circuitDepth (c1 ++ c2 ++ c3 ++ Ctrig ++ c3 ++ c2 ++ c1) ≤ _
      omega
  have hLenCore : Ccore.length ≤ 32 * G + 74 * M + 52 := by
    have p1 := (hPassRes false false).1
    have p2 := (hPassRes false true).1
    have p3 := (hPassRes true false).1
    have p4 := (hPassRes true true).1
    simp only [Ccore, List.length_append, List.length_reverse]; omega
  have hDepCore : circuitDepth Ccore ≤ 120 * n := by
    have p1 := (hPassRes false false).2
    have p2 := (hPassRes false true).2
    have p3 := (hPassRes true false).2
    have p4 := (hPassRes true true).2
    have hr1 : circuitDepth CmonP.reverse = circuitDepth CmonP :=
      circuitDepth_reverse CmonP (arity_pos_of_isOver_nct hOverMonP)
    have hr2 : circuitDepth Call.reverse = circuitDepth Call :=
      circuitDepth_reverse Call (arity_pos_of_isOver_nct hOverAll)
    have hstep : circuitDepth Ccore ≤
        circuitDepth Call + circuitDepth CmonP + circuitDepth (passCirc false false) +
        circuitDepth (passCirc false true) + circuitDepth (passCirc true false) +
        circuitDepth (passCirc true true) + circuitDepth CmonP.reverse +
        circuitDepth Call.reverse := by
      have h7 := circuitDepth_append_le (Call ++ CmonP ++ passCirc false false ++
        passCirc false true ++ passCirc true false ++ passCirc true true ++ CmonP.reverse)
        Call.reverse
      have h6 := circuitDepth_append_le (Call ++ CmonP ++ passCirc false false ++
        passCirc false true ++ passCirc true false ++ passCirc true true) CmonP.reverse
      have h5 := circuitDepth_append_le (Call ++ CmonP ++ passCirc false false ++
        passCirc false true ++ passCirc true false) (passCirc true true)
      have h4 := circuitDepth_append_le (Call ++ CmonP ++ passCirc false false ++
        passCirc false true) (passCirc true false)
      have h3 := circuitDepth_append_le (Call ++ CmonP ++ passCirc false false)
        (passCirc false true)
      have h2 := circuitDepth_append_le (Call ++ CmonP) (passCirc false false)
      have h1 := circuitDepth_append_le Call CmonP
      dsimp only [Ccore]; omega
    omega
  obtain ⟨C, hOverC, hImplC, hLenC, hDepC⟩ :=
    implementsBooleanOracle_padAncilla hM_used_le hOverCore hImplCore
  refine ⟨C, hOverC, hImplC, ?_, ?_⟩
  · rw [hLenC]
    have hdiv_ge : 1 ≤ 2 ^ n / n := hM1.trans hM_le_div
    have hnat : Ccore.length ≤ 256 * (2 ^ n / n) := by omega
    have hR1 : (Ccore.length : ℝ) ≤ (256 * (2 ^ n / n) : ℕ) := by exact_mod_cast hnat
    have hdiv_R : ((2 ^ n / n : ℕ) : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < n))]
      have hmul : (2 ^ n / n) * n ≤ 2 ^ n := Nat.div_mul_le_self _ _
      exact_mod_cast hmul
    push_cast at hR1
    linarith
  · rw [hDepC]; exact_mod_cast hDepCore

/-- **Theorem (`thm:general_optimal_size`, `main.tex:307-326`, citing Lupanov 1970)**:
Any Boolean function `f : (Fin n → Bool) → Bool` (`n ≥ 1`) can be implemented over `nctGateSet`
in `O(2^n / n)` size and `O(n)` depth, with `⌊4 · 2^n / n⌋ + n · 2^(n / 2)` clean ancillas. -/
theorem thm_general_optimal_size :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ f : (Fin n → Bool) → Bool,
        ∃ C : Circuit (n + 1 + lupanovAncilla n),
          Circuit.IsOver nctGateSet C ∧
          ImplementsBooleanOracle (fun x (_ : Fin 1) => f x) C ∧
          (C.length : ℝ) ≤ C_s * ((2 : ℝ) ^ n / (n : ℝ)) ∧
          (circuitDepth C : ℝ) ≤ C_d * (n : ℝ) := by
  obtain ⟨Cs0, Cd0, hCs0, hCd0, hLim⟩ := thm_general_naive_limited
  refine ⟨max 256 (16 * Cs0), max 120 (Cd0 * (2 : ℝ) ^ 15),
    by positivity, by positivity, fun n hn f => ?_⟩
  by_cases hn16 : 16 ≤ n
  · obtain ⟨C, hOver, hImpl, hLen, hDep⟩ := lupanov_large n hn16 f
    refine ⟨C, hOver, hImpl, ?_, ?_⟩
    · refine hLen.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · refine hDep.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · obtain ⟨C0, hOver0, hImpl0, hLen0, hDep0⟩ := hLim n f
    have hn_le_anc : n ≤ lupanovAncilla n := by
      unfold lupanovAncilla
      have h1 : 1 ≤ 2 ^ (n / 2) := Nat.one_le_two_pow
      have h2 : n ≤ n * 2 ^ (n / 2) := Nat.le_mul_of_pos_right n (by omega)
      exact h2.trans (Nat.le_add_left _ _)
    obtain ⟨C, hOver, hImpl, hLen, hDep⟩ :=
      implementsBooleanOracle_padAncilla hn_le_anc hOver0 hImpl0
    refine ⟨C, hOver, hImpl, ?_, ?_⟩
    · rw [hLen]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_le16 : (n : ℝ) ≤ 16 := by exact_mod_cast (by omega : n ≤ 16)
      have h1 : Cs0 * (2 : ℝ) ^ n ≤ (16 * Cs0) * ((2 : ℝ) ^ n / (n : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hn_pos]
        have : (n : ℝ) * (Cs0 * (2 : ℝ) ^ n) ≤ 16 * (Cs0 * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hn_le16 (by positivity)
        linarith
      exact hLen0.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · rw [hDep]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 15 := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n ≤ 15)
      have h1 : Cd0 * (2 : ℝ) ^ n ≤ Cd0 * (2 : ℝ) ^ 15 * (n : ℝ) := by
        calc Cd0 * (2 : ℝ) ^ n ≤ Cd0 * (2 : ℝ) ^ 15 :=
              mul_le_mul_of_nonneg_left hpow (le_of_lt hCd0)
          _ = Cd0 * (2 : ℝ) ^ 15 * 1 := by ring
          _ ≤ Cd0 * (2 : ℝ) ^ 15 * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hn_ge1 (by positivity)
      exact hDep0.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end Papers.arxiv_2607_28402
