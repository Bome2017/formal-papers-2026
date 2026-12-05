module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.CopyComplexity
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic $\mathsf{QAC}^0$ Parity with $n^{3/2} / \mathrm{polylog}(n)$ Copies

Proves the probabilistic parity theorem of `arXiv:2601.03243` (Appendix C.2).

## Main definitions

* `Papers.arxiv_2601_03243.parityCopyLift`: the `m`-copy parity function `\Parity^{\uparrow m}`.

## Main results

* `Papers.arxiv_2601_03243.thm_probabilistic_parity`: probabilistic `QAC^0` ensemble computing
  `\Parity^{\uparrow m}` with `m = n^{3/2} / polylog(n)` copies and error `≤ 2^{-polylog(n)}`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset
open scoped BigOperators

/-! ### Part 3: Probabilistic Parity with `n^{3/2} / polylog(n)` Copies (§C.2) -/

/-- The `m`-copy parity function `\Parity^{\uparrow m} : ({0,1}^n)^m → {0,1}` (`arXiv:2601.03243`,
§C.2): outputs `Parity(y_1)` if `y_1 = ⋯ = y_m` and `false` otherwise. -/
abbrev parityCopyLift (m n : ℕ) : BitString (m * n) → Bool :=
  copyLift (Cslib.parity n) m

/-- Bitwise XOR of two `n`-bit strings. -/
private def xorStr {n : ℕ} (y r : BitString n) : BitString n :=
  fun i => y i ^^ r i

/-- Parity is a homomorphism with respect to bitwise XOR. -/
private theorem parity_xorStr {n : ℕ} (y r : BitString n) :
    Cslib.parity n (xorStr y r) = (Cslib.parity n y ^^ Cslib.parity n r) := by
  have hgen : ∀ S : Finset (Fin n),
      Cslib.parityOn S (xorStr y r) = (Cslib.parityOn S y ^^ Cslib.parityOn S r) := by
    intro S
    induction S using Finset.induction with
    | empty => simp [Cslib.parityOn_empty]
    | @insert a S ha ih =>
      rw [Cslib.parityOn_insert ha, Cslib.parityOn_insert ha, Cslib.parityOn_insert ha, ih]
      dsimp only [xorStr]
      cases y a <;> cases r a <;> cases Cslib.parityOn S y <;> cases Cslib.parityOn S r <;> rfl
  exact hgen Finset.univ

/-- Exactly half (`2 ^ (n - 1)`) of all `n`-bit strings have even parity for `n ≥ 1`. -/
private theorem card_even_bitstrings {n : ℕ} (hn : 1 ≤ n) :
    #(Finset.univ.filter fun r : BitString n => Cslib.parity n r = false) = 2 ^ (n - 1) := by
  let flip0 (r : BitString n) : BitString n := Function.update r ⟨0, hn⟩ (!(r ⟨0, hn⟩))
  have hflip_inv : ∀ r : BitString n, flip0 (flip0 r) = r := fun r => by
    funext i; dsimp only [flip0]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have hflip_par : ∀ r : BitString n, Cslib.parity n (flip0 r) = !(Cslib.parity n r) := fun r => by
    have hxor : flip0 r = xorStr r (basisVec ⟨0, hn⟩) := by
      funext i; dsimp only [flip0, xorStr]
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp [basisVec_apply]
      · simp [basisVec_apply, hi]
    have hpar_e0 : Cslib.parity n (basisVec ⟨0, hn⟩) = true := by
      rw [parity_eq_odd_weight]
      have hw : weight (basisVec (⟨0, hn⟩ : Fin n)) = 1 := by
        rw [weight]
        have hf : (Finset.univ.filter fun i : Fin n => basisVec ⟨0, hn⟩ i = true) = {⟨0, hn⟩} := by
          ext i; simp [basisVec_apply, eq_comm]
        rw [hf, Finset.card_singleton]
      rw [hw]; decide
    rw [hxor, parity_xorStr, hpar_e0, Bool.xor_true]
  let E := Finset.univ.filter fun r : BitString n => Cslib.parity n r = false
  let O := Finset.univ.filter fun r : BitString n => Cslib.parity n r = true
  have heq : #E = #O := by
    refine Finset.card_bij (fun r _ => flip0 r)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hflip_par, (Finset.mem_filter.mp hr).2]; rfl⟩)
      (fun r₁ _ r₂ _ h => by rw [← hflip_inv r₁, ← hflip_inv r₂, h])
      (fun r hr => ⟨flip0 r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hflip_par, (Finset.mem_filter.mp hr).2]; rfl⟩, hflip_inv r⟩)
  have hun : E ∪ O = Finset.univ := by
    ext r; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases Cslib.parity n r <;> simp
  have hdisj : Disjoint E O :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
  have hsum : #E + #O = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => rw [pow_succ', Nat.add_sub_cancel]
  dsimp only [E] at heq hsum
  omega

/-- Hoeffding tail bound on Hamming weights of uniformly random `n`-bit strings, proved directly
from `Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le`. -/
private theorem card_weight_far_from_half_le {n W : ℕ} (hn : 1 ≤ n) :
    (#(Finset.univ.filter fun u : BitString n =>
        2 * W < Int.natAbs (2 * (weight u : ℤ) - (n : ℤ))) : ℝ) ≤
      (2 : ℝ) ^ n * (2 * Real.exp (-2 * (W : ℝ) ^ 2 / (n : ℝ))) := by
  let s : Bool → ℝ := fun b => if b then (1 : ℝ) else -1
  have hs : ∀ b : Bool, |s b| ≤ 1 := fun b => by cases b <;> norm_num [s]
  have hexp0 : (𝔼 a : Bool, s a) = 0 := by
    rw [Finset.expect_univ, Fintype.card_bool, Fintype.sum_bool]
    norm_num [s]
  let γ : ℝ := (2 * (W : ℝ)) / (n : ℝ)
  have hγ : 0 ≤ γ := by positivity
  have hhoeff := Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le (m := n) s hs hγ
  have htoR : ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
      {ω : Fin n → Bool | γ ≤ |(∑ j : Fin n, s (ω j)) / (n : ℝ) - 𝔼 a : Bool, s a|}).toReal ≤
      2 * Real.exp (-((n : ℝ) * γ ^ 2) / 2) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hhoeff
  have hcard_hoeff : (#(Finset.univ.filter fun ω : Fin n → Bool =>
        γ ≤ |(∑ j : Fin n, s (ω j)) / (n : ℝ) - 𝔼 a : Bool, s a|) : ℝ) ≤
      (Fintype.card (Fin n → Bool) : ℝ) * (2 * Real.exp (-((n : ℝ) * γ ^ 2) / 2)) :=
    Cslib.Probability.PMF.card_filter_univ_le_of_toOuterMeasure_uniformOfFintype_le _ htoR
  have hsub : (Finset.univ.filter fun u : BitString n =>
        2 * W < Int.natAbs (2 * (weight u : ℤ) - (n : ℤ))) ⊆
      (Finset.univ.filter fun ω : Fin n → Bool =>
        γ ≤ |(∑ j : Fin n, s (ω j)) / (n : ℝ) - 𝔼 a : Bool, s a|) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [hexp0, sub_zero]
    have hsum_s : (∑ j : Fin n, s (u j)) = 2 * (weight u : ℝ) - (n : ℝ) := by
      have h1 : ∀ j : Fin n, s (u j) = 2 * (if u j = true then (1 : ℝ) else 0) - 1 := fun j => by
        cases u j <;> norm_num [s]
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_boole, weight]
    rw [hsum_s, abs_div, abs_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)]
    dsimp only [γ]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hcast : (2 * W : ℝ) ≤ (Int.natAbs (2 * (weight u : ℤ) - (n : ℤ)) : ℝ) := by
      exact_mod_cast hu.le
    have habs : (Int.natAbs (2 * (weight u : ℤ) - (n : ℤ)) : ℝ) =
        |2 * (weight u : ℝ) - (n : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
    rw [← habs]; exact hcast
  have hcard_le : (#(Finset.univ.filter fun u : BitString n =>
        2 * W < Int.natAbs (2 * (weight u : ℤ) - (n : ℤ))) : ℝ) ≤
      (#(Finset.univ.filter fun ω : Fin n → Bool =>
        γ ≤ |(∑ j : Fin n, s (ω j)) / (n : ℝ) - 𝔼 a : Bool, s a|) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcard_tot : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hexp_eq : -((n : ℝ) * γ ^ 2) / 2 = -2 * (W : ℝ) ^ 2 / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp only [γ]; field_simp [hn_ne]
  rw [hcard_tot, hexp_eq] at hcard_hoeff
  exact hcard_le.trans hcard_hoeff

/-- Prepends a depth-1 `X`-layer flipping each coordinate `i` with `r i = true` across all `m`
copies of the `n`-bit input. -/
private theorem prepend_xor_copies {n m a : ℕ} (hn : 1 ≤ n) (r : BitString n)
    (Q : LayeredCircuit (m * n + a + 1)) (hQB : Q.IsOver QACGateSet) :
    ∃ C : LayeredCircuit (m * n + a + 1),
      C.IsOver QACGateSet ∧ C.depth ≤ Q.depth + 1 ∧
      C.gateCount = Q.gateCount + (m * n + a + 1) ∧
      ∀ y : BitString n, acceptProb C (repeatCopies m y) =
        acceptProb Q (repeatCopies m (xorStr y r)) := by
  let N := m * n + a + 1
  let xGates (q : Fin N) : Gate 1 :=
    if hq : q.1 < m * n then
      if r ⟨q.1 % n, Nat.mod_lt q.1 hn⟩ then Gate.not else 1
    else 1
  let Lx : LayeredCircuit N := singleLayer xGates
  let C : LayeredCircuit N := Lx.comp Q
  refine ⟨C,
    LayeredCircuit.isOver_comp (singleLayer_isOver _ fun _ => single_mem_QACGateSet _) hQB,
    by simp only [C, Lx, LayeredCircuit.depth_comp, singleLayer_depth]; omega,
    by simp only [C, Lx, LayeredCircuit.gateCount_comp, singleLayer_gateCount]; omega,
    fun y => ?_⟩
  have hLx : Lx.eval (ket (initBasis (a := a) (repeatCopies m y))) =
      ket (initBasis (a := a) (repeatCopies m (xorStr y r))) := by
    ext z
    rw [show Lx = singleLayer xGates from rfl, singleLayer_eval_ket_apply, ket_apply]
    have hfac : ∀ q : Fin N,
        (xGates q).1 (fun _ => z q) (fun _ => initBasis (a := a) (repeatCopies m y) q) =
          if z q = initBasis (a := a) (repeatCopies m (xorStr y r)) q then 1 else 0 := fun q => by
      dsimp only [xGates]
      by_cases hq : q.1 < m * n
      · rw [dite_eq_left hq]
        have hidx : (⟨q.1, hq⟩ : Fin (m * n)) =
            ⟨(q.1 / n) * n + q.1 % n, by
              have hdm := Nat.div_add_mod q.1 n; rw [mul_comm] at hdm; omega⟩ :=
          Fin.ext (by dsimp only; have hdm := Nat.div_add_mod q.1 n; rw [mul_comm] at hdm; omega)
        have hdiv : q.1 / n < m :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (mul_comm _ _))
        have hmod : q.1 % n < n := Nat.mod_lt q.1 hn
        have hy : initBasis (a := a) (repeatCopies m y) q = y ⟨q.1 % n, hmod⟩ := by
          rw [initBasis_apply, dite_eq_left hq, hidx]
          exact repeatCopies_apply y ⟨q.1 / n, hdiv⟩ ⟨q.1 % n, hmod⟩ _
        have hyr : initBasis (a := a) (repeatCopies m (xorStr y r)) q =
            (y ⟨q.1 % n, hmod⟩ ^^ r ⟨q.1 % n, hmod⟩) := by
          rw [initBasis_apply, dite_eq_left hq, hidx]
          exact repeatCopies_apply (xorStr y r) ⟨q.1 / n, hdiv⟩ ⟨q.1 % n, hmod⟩ _
        rw [hy, hyr]
        cases hrq : r ⟨q.1 % n, hmod⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
          change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) _ _ = _
          rw [Matrix.one_apply]
          exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
        · simp only [↓reduceIte, Bool.xor_true, Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
          exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
      · rw [dite_eq_right hq, initBasis_apply, initBasis_apply, dite_eq_right hq, dite_eq_right hq]
        change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) _ _ = _
        rw [Matrix.one_apply]
        exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
    simp_rw [hfac]
    by_cases hz : z = initBasis (a := a) (repeatCopies m (xorStr y r))
    · rw [hz, ite_eq_left rfl]; exact Finset.prod_eq_one fun q _ => by simp
    · rw [ite_eq_right hz]
      have hex : ∃ q : Fin N, z q ≠ initBasis (a := a) (repeatCopies m (xorStr y r)) q := by
        by_contra hall; push Not at hall; exact hz (funext hall)
      obtain ⟨q₀, hq₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by rw [ite_eq_right hq₀])
  rw [acceptProb_eq_measureProb, acceptProb_eq_measureProb,
    LayeredCircuit.run_eq_eval_ket, LayeredCircuit.run_eq_eval_ket]
  dsimp only [C]
  rw [LayeredCircuit.eval_comp, hLx]

/-- Pad `Clift` from `aLift ≤ aFix` ancillas to fixed `aFix` ancillas, preserving acceptance
probabilities. -/
private theorem pad_ancillas_acceptProb {M aLift aFix : ℕ} (hle : aLift ≤ aFix)
    (Clift : LayeredCircuit (M + aLift + 1)) (hB : Clift.IsOver QACGateSet) :
    ∃ Cr : LayeredCircuit (M + aFix + 1),
      Cr.IsOver QACGateSet ∧ Cr.depth = Clift.depth ∧ Cr.gateCount = Clift.gateCount ∧
      ∀ z : BitString M, acceptProb Cr z = acceptProb Clift z := by
  let ePad : Fin (M + aLift + 1) ↪ Fin (M + aFix + 1) :=
    ⟨fun s =>
      if hs : s.1 < M + aLift then ⟨s.1, by omega⟩
      else Fin.last (M + aFix),
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases h1 : s₁.1 < M + aLift <;> by_cases h2 : s₂.1 < M + aLift <;>
        simp only [h1, h2, ↓reduceDIte, Fin.val_last] at hv <;> exact Fin.ext (by omega)⟩
  have hePad_apply : ∀ s : Fin (M + aLift + 1), ePad s =
      if hs : s.1 < M + aLift then ⟨s.1, by omega⟩ else Fin.last (M + aFix) := fun _ => rfl
  let Cr : LayeredCircuit (M + aFix + 1) := Clift.mapWires ePad
  refine ⟨Cr, LayeredCircuit.isOver_mapWires ePad hB,
    LayeredCircuit.depth_mapWires _ _, LayeredCircuit.gateCount_mapWires _ _, fun z => ?_⟩
  rw [acceptProb_eq_measureProb, acceptProb_eq_measureProb,
    LayeredCircuit.run_eq_eval_ket, LayeredCircuit.run_eq_eval_ket]
  have hcomp : initBasis (a := aFix) z ∘ ePad = initBasis (a := aLift) z := funext fun s => by
    rw [Function.comp_apply, initBasis_apply, hePad_apply]
    by_cases hs : s.1 < M + aLift
    · rw [dite_eq_left hs, initBasis_apply]
    · rw [dite_eq_right hs, initBasis_apply, dite_eq_right (by simp only [Fin.val_last]; omega),
        dite_eq_right (by omega)]
  have hinit : ket (initBasis (a := aFix) z) =
      embedState ePad (zeroStr _) (ket (initBasis (a := aLift) z)) := by
    rw [embedState_ket]; congr 1; funext q
    by_cases hmem : ∃ s, ePad s = q
    · obtain ⟨s, rfl⟩ := hmem
      rw [glue_apply_emb, ← hcomp, Function.comp_apply]
    · rw [glue_of_not ePad _ _ (forall_not_of_not_exists hmem), zeroStr_apply,
        initBasis_apply, dite_eq_right]
      intro hlt
      exact hmem ⟨⟨q.1, by omega⟩, Fin.ext (by rw [hePad_apply, dite_eq_left (by dsimp; omega)])⟩
  dsimp only [Cr]
  rw [hinit, LayeredCircuit.eval_mapWires_embedState, measureProb, measureProb]
  have heL : ePad (Fin.last (M + aLift)) = Fin.last (M + aFix) := by
    apply Fin.ext; rw [hePad_apply, dite_eq_right (by simp only [Fin.val_last]; omega)]
  have hterm : ∀ w ∈ lastQubitEvent M aFix true,
      ‖(embedState ePad (zeroStr _) (Clift.eval (ket (initBasis z)))).ofLp w‖ ^ 2 =
        if AgreeOff ePad w (zeroStr _) then
          ‖(Clift.eval (ket (initBasis z))).ofLp (w ∘ ePad)‖ ^ 2
        else 0 := fun w _ => by rw [embedState_apply]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun y _ => glue ePad y (zeroStr _))
    (fun y hy => Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← heL, glue_apply_emb]; exact (Finset.mem_filter.mp hy).2⟩,
        agreeOff_glue ePad y (zeroStr _)⟩)
    (fun y₁ _ y₂ _ h => funext fun s => by
      have := congrFun h (ePad s); rwa [glue_apply_emb, glue_apply_emb] at this)
    (fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hwE, hag⟩
      refine ⟨w ∘ ePad, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        glue_comp_of_agreeOff hag⟩
      rw [Function.comp_apply, heL]; exact (Finset.mem_filter.mp hwE).2)
    (fun y _ => by rw [show glue ePad y (zeroStr _) ∘ ePad = y from funext fun s =>
      glue_apply_emb ePad y (zeroStr _) s])

/-- Copy-count arithmetic bound for `thm_probabilistic_parity`:
`max 1 K * m1 ≤ n^{3/2} / (log₂ n + 1)^c` when `K ≤ 2 * (√(2 n (L + 3)) + 1) + 1` and
`m1 ≤ n / (log₂ n + 1)^(2 c + 2)`. -/
private theorem prob_parity_copy_bound {c n K m1 : ℕ} (hc : 1 ≤ c) (hn4 : 4 ≤ n)
    (hK_le_win : K ≤ 2 * (Nat.sqrt (2 * n * ((Nat.log 2 n + 1) ^ c + 3)) + 1) + 1)
    (hm1_bd : (m1 : ℝ) ≤ (n : ℝ) / ((Nat.log 2 n + 1 : ℝ) ^ (2 * c + 2))) :
    ((max 1 K * m1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) / ((Nat.log 2 n + 1 : ℝ) ^ c) := by
  let L : ℕ := (Nat.log 2 n + 1) ^ c
  let W : ℕ := Nat.sqrt (2 * n * (L + 3)) + 1
  have hlog2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  let b : ℕ := Nat.log 2 n + 1
  have hb3 : 3 ≤ b := by dsimp only [b]; omega
  have hL_ge3 : 3 ≤ L := by
    dsimp only [L]
    calc 3 ≤ b ^ 1 := by simp [b]; omega
      _ ≤ b ^ c := Nat.pow_le_pow_right (by omega) hc
  have hK_le : (max 1 K : ℝ) ≤ 7 * Real.sqrt ((n : ℝ) * (L : ℝ)) := by
    have hK1 : max 1 K ≤ 2 * W + 1 := max_le (by omega) hK_le_win
    have hsq : (Nat.sqrt (2 * n * (L + 3)) : ℝ) ≤ Real.sqrt ((2 * n * (L + 3) : ℕ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le (2 * n * (L + 3))
    have h2nL : ((2 * n * (L + 3) : ℕ) : ℝ) ≤ 4 * ((n : ℝ) * (L : ℝ)) := by
      have hnat : 2 * n * (L + 3) ≤ 4 * (n * L) := by
        have : L + 3 ≤ 2 * L := by omega
        have := Nat.mul_le_mul_left (2 * n) this
        linarith
      exact_mod_cast hnat
    have hrt : Real.sqrt ((2 * n * (L + 3) : ℕ)) ≤ 2 * Real.sqrt ((n : ℝ) * (L : ℝ)) := by
      calc Real.sqrt ((2 * n * (L + 3) : ℕ))
          ≤ Real.sqrt (4 * ((n : ℝ) * (L : ℝ))) := Real.sqrt_le_sqrt h2nL
        _ = Real.sqrt 4 * Real.sqrt ((n : ℝ) * (L : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt ((n : ℝ) * (L : ℝ)) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have h1_le_rt : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * (L : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : 1 ≤ n * L := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hW_le : (W : ℝ) ≤ 3 * Real.sqrt ((n : ℝ) * (L : ℝ)) := by
      dsimp only [W]; push_cast; linarith
    have hK1R : (max 1 K : ℝ) ≤ 2 * (W : ℝ) + 1 := by exact_mod_cast hK1
    linarith
  have hm1_bd' : (m1 : ℝ) ≤ (n : ℝ) / ((b : ℝ) ^ (2 * c + 2)) := by
    have hb_eq : (b : ℝ) = (Nat.log 2 n : ℝ) + 1 := by dsimp only [b]; push_cast; rfl
    rwa [hb_eq]
  have hprod_le : (max 1 K : ℝ) * (m1 : ℝ) ≤
      (7 * Real.sqrt ((n : ℝ) * (L : ℝ))) * ((n : ℝ) / ((b : ℝ) ^ (2 * c + 2))) :=
    mul_le_mul hK_le hm1_bd' (Nat.cast_nonneg _) (by positivity)
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hL_eq : (b : ℝ) ^ (2 * c + 2) = ((L : ℝ) ^ 2) * (b : ℝ) ^ 2 := by
    dsimp only [L, b]; push_cast; rw [pow_add, pow_mul, pow_right_comm]
  have hrt_mul : Real.sqrt ((n : ℝ) * (L : ℝ)) = Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ) :=
    Real.sqrt_mul (Nat.cast_nonneg n) _
  have hrtL_le : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hb2_ge : (7 : ℝ) ≤ (b : ℝ) ^ 2 := by
    have hb3R : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
    nlinarith
  have hstep : (7 * Real.sqrt ((n : ℝ) * (L : ℝ))) * ((n : ℝ) / ((b : ℝ) ^ (2 * c + 2))) ≤
      (n : ℝ) ^ (3 / 2 : ℝ) / ((b : ℝ) ^ c) := by
    rw [hrpow, hL_eq, hrt_mul]
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hb2pos : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
    have hL_def : (b : ℝ) ^ c = (L : ℝ) := by dsimp only [L, b]; push_cast; rfl
    rw [hL_def, mul_div_assoc', div_le_div_iff₀ (by positivity) hLpos]
    have h1 : 7 * Real.sqrt (L : ℝ) ≤ (b : ℝ) ^ 2 * (L : ℝ) :=
      mul_le_mul hb2_ge hrtL_le (Real.sqrt_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤
      (n : ℝ) * Real.sqrt (n : ℝ) * (L : ℝ) by positivity)
    linarith
  have hb_eq : (b : ℝ) = (Nat.log 2 n : ℝ) + 1 := by dsimp only [b]; push_cast; rfl
  rw [hb_eq] at hprod_le hstep
  push_cast
  exact hprod_le.trans hstep

/-- Error arithmetic for the disjoint-child OR circuit in `thm_probabilistic_parity`:
`4 * √(K * exp(-T)) ≤ (1 / 2) * 2^{-L}` when `K ≤ n + 1` and `T = 2 * L + 2 * (log₂ n + 1) + 8`. -/
private theorem prob_parity_base_err_arith {n K L : ℕ} (hKn : K ≤ n + 1) :
    4 * Real.sqrt ((K : ℝ) * Real.exp (-((2 * L + 2 * (Nat.log 2 n + 1) + 8 : ℕ) : ℝ))) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-((L : ℕ) : ℝ)) := by
  let T : ℕ := 2 * L + 2 * (Nat.log 2 n + 1) + 8
  have hK_le_exp : (K : ℝ) ≤ Real.exp ((Nat.log 2 n : ℝ) + 1) := by
    have hnat : K ≤ 2 ^ (Nat.log 2 n + 1) := by
      have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
      omega
    have hcast : (K : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hnat
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (K : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := hcast
      _ ≤ (Real.exp 1) ^ (Nat.log 2 n + 1) := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp ((Nat.log 2 n : ℝ) + 1) := by
        rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
  have hprod : (K : ℝ) * Real.exp (-(T : ℝ)) ≤ Real.exp (-2 * (L : ℝ) - 8) := by
    calc (K : ℝ) * Real.exp (-(T : ℝ))
        ≤ Real.exp ((Nat.log 2 n : ℝ) + 1) * Real.exp (-(T : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_le_exp (Real.exp_pos _).le
      _ = Real.exp (((Nat.log 2 n : ℝ) + 1) - (T : ℝ)) := by
          rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-2 * (L : ℝ) - 8) := by
          apply Real.exp_le_exp.mpr
          dsimp only [T]; push_cast
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  have hsqrt : Real.sqrt ((K : ℝ) * Real.exp (-(T : ℝ))) ≤ Real.exp (-((L : ℕ) : ℝ) - 4) := by
    calc Real.sqrt ((K : ℝ) * Real.exp (-(T : ℝ)))
        ≤ Real.sqrt (Real.exp (-2 * (L : ℝ) - 8)) := Real.sqrt_le_sqrt hprod
      _ = Real.exp (-((L : ℕ) : ℝ) - 4) := by
          rw [show (-2 * (L : ℝ) - 8) = (-((L : ℕ) : ℝ) - 4) + (-((L : ℕ) : ℝ) - 4) by ring,
            Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  have h4e4 : 4 * Real.exp (-4 : ℝ) ≤ 1 / 2 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he4 : (16 : ℝ) ≤ Real.exp 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg]
    have hinv : (Real.exp 4)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he4
    linarith
  have hexp_split : Real.exp (-((L : ℕ) : ℝ) - 4) =
      Real.exp (-4 : ℝ) * Real.exp (-((L : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2le := exp_neg_le_two_rpow_neg (Nat.cast_nonneg L)
  calc 4 * Real.sqrt ((K : ℝ) * Real.exp (-(T : ℝ)))
      ≤ 4 * Real.exp (-((L : ℕ) : ℝ) - 4) :=
        mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ = (4 * Real.exp (-4 : ℝ)) * Real.exp (-((L : ℕ) : ℝ)) := by rw [hexp_split]; ring
    _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((L : ℕ) : ℝ)) :=
        mul_le_mul h4e4 h2le (Real.exp_pos _).le (by norm_num)

/-- Natural-number size bound for each randomized circuit `Cr` in `thm_probabilistic_parity`. -/
private theorem prob_parity_size_arith {n K m s1 aDisj gBase gLift : ℕ}
    (hn2 : 2 ≤ n) (hKn : K ≤ n + 1) (haDisj : aDisj ≤ K * (s1 + 1))
    (hgBase : gBase ≤ K * s1 + (2 * K + 3))
    (hgLift : gLift ≤ gBase + (m * n + aDisj + 1) + n * (2 * m + 6) + 2) :
    m * n + (aDisj + n + 2) + 1 + gLift ≤ 10 * (n + 2) * (s1 + m * n + n + 4) + 20 := by
  have h1 : K * s1 ≤ (n + 2) * s1 := Nat.mul_le_mul_right s1 (by omega)
  have h2 : K * (s1 + 1) ≤ (n + 2) * (s1 + 1) := Nat.mul_le_mul_right (s1 + 1) (by omega)
  have h3 : m * n ≤ (n + 2) * (m * n) := Nat.le_mul_of_pos_left (m * n) (by omega)
  have h4 : n ≤ (n + 2) * n := Nat.le_mul_of_pos_left n (by omega)
  nlinarith

/-- Hoeffding averaging step for `thm_probabilistic_parity`: if `prob r ∈ [0, 1]` exceeds
`1 - (1/2) * 2^{-L}` for every even-parity mask `r ∈ R` whose shifted weight `weight (xorStr y r)`
lies within `W` of `n/2`, with `W = √(2 n (L + 3)) + 1`, then the average over `R` exceeds
`1 - 2^{-L}`. -/
private theorem prob_parity_hoeffding_avg {n L : ℕ} (hn : 1 ≤ n) (y : BitString n)
    (prob : BitString n → ℝ) (hprob_nn : ∀ r, 0 ≤ prob r)
    (hGood_prob : ∀ r : BitString n, Cslib.parity n r = false →
      Int.natAbs (2 * (weight (xorStr y r) : ℤ) - (n : ℤ)) ≤
        2 * (Nat.sqrt (2 * n * (L + 3)) + 1) →
      1 - (1 / 2 : ℝ) * (2 : ℝ) ^ (-((L : ℕ) : ℝ)) ≤ prob r) :
    let R := Finset.univ.filter fun r : BitString n => Cslib.parity n r = false
    1 - (2 : ℝ) ^ (-((L : ℕ) : ℝ)) ≤ ((#R : ℝ)⁻¹) * ∑ r ∈ R, prob r := by
  intro R
  let W : ℕ := Nat.sqrt (2 * n * (L + 3)) + 1
  have hR_card : #R = 2 ^ (n - 1) := card_even_bitstrings hn
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by rw [hR_card]; positivity)
  let Good := R.filter fun r =>
    Int.natAbs (2 * (weight (xorStr y r) : ℤ) - (n : ℤ)) ≤ 2 * W
  let Bad := R.filter fun r =>
    2 * W < Int.natAbs (2 * (weight (xorStr y r) : ℤ) - (n : ℤ))
  have hBad_card : (#Bad : ℝ) ≤ (2 : ℝ) ^ n * (2 * Real.exp (-2 * (W : ℝ) ^ 2 / (n : ℝ))) := by
    have hinj : Set.InjOn (fun r : BitString n => xorStr y r) Bad := fun r₁ _ r₂ _ h =>
      funext fun i => by
        have hi := congrFun h i; dsimp only [xorStr] at hi
        cases hyi : y i <;> cases h1 : r₁ i <;> cases h2 : r₂ i <;> simp [hyi, h1, h2] at hi ⊢
    have hsub : Bad.image (fun r => xorStr y r) ⊆
        Finset.univ.filter fun u : BitString n =>
          2 * W < Int.natAbs (2 * (weight u : ℤ) - (n : ℤ)) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    have hle1 : #Bad ≤ #(Finset.univ.filter fun u : BitString n =>
        2 * W < Int.natAbs (2 * (weight u : ℤ) - (n : ℤ))) := by
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
    exact (by exact_mod_cast hle1 : (#Bad : ℝ) ≤ _).trans (card_weight_far_from_half_le hn)
  have hR_pos : (0 : ℝ) < (#R : ℝ) := by exact_mod_cast hR_ne.card_pos
  have hBad_frac : (#Bad : ℝ) / (#R : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((L : ℕ) : ℝ)) := by
    have hR_pow : (#R : ℝ) = (2 : ℝ) ^ n / 2 := by
      rw [hR_card]
      have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        cases n with | zero => omega | succ m => rw [pow_succ', Nat.add_sub_cancel]
      push_cast; linarith
    have hW_sq : 2 * (n : ℝ) * ((L : ℝ) + 3) ≤ (W : ℝ) ^ 2 := by
      have hnat : 2 * n * (L + 3) < W * W := by dsimp only [W]; exact Nat.lt_succ_sqrt _
      have hR : ((2 * n * (L + 3) : ℕ) : ℝ) ≤ ((W * W : ℕ) : ℝ) := by exact_mod_cast hnat.le
      push_cast at hR; nlinarith
    have hexp_W : 4 * Real.exp (-2 * (W : ℝ) ^ 2 / (n : ℝ)) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-((L : ℕ) : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hexp_le1 : -2 * (W : ℝ) ^ 2 / (n : ℝ) ≤ -4 * (L : ℝ) - 12 := by
        rw [div_le_iff₀ hn_pos]; nlinarith
      have hexp_le2 : Real.exp (-2 * (W : ℝ) ^ 2 / (n : ℝ)) ≤
          Real.exp (-12 : ℝ) * Real.exp (-((L : ℕ) : ℝ)) := by
        calc Real.exp (-2 * (W : ℝ) ^ 2 / (n : ℝ))
            ≤ Real.exp (-4 * (L : ℝ) - 12) := Real.exp_le_exp.mpr hexp_le1
          _ ≤ Real.exp (-((L : ℕ) : ℝ) - 12) :=
              Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) L])
          _ = Real.exp (-12 : ℝ) * Real.exp (-((L : ℕ) : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
      have h4e12 : 4 * Real.exp (-12 : ℝ) ≤ 1 / 2 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he12 : (16 : ℝ) ≤ Real.exp 12 := by
          calc (16 : ℝ) ≤ 2 ^ 12 := by norm_num
            _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) h2e 12
            _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
        rw [Real.exp_neg]
        have hinv : (Real.exp 12)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he12
        linarith
      have h2le := exp_neg_le_two_rpow_neg (Nat.cast_nonneg L)
      calc 4 * Real.exp (-2 * (W : ℝ) ^ 2 / (n : ℝ))
          ≤ (4 * Real.exp (-12 : ℝ)) * Real.exp (-((L : ℕ) : ℝ)) := by linarith
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((L : ℕ) : ℝ)) :=
            mul_le_mul h4e12 h2le (Real.exp_pos _).le (by norm_num)
    rw [div_le_iff₀ hR_pos, hR_pow]
    calc (#Bad : ℝ) ≤ (2 : ℝ) ^ n * (2 * Real.exp (-2 * (W : ℝ) ^ 2 / (n : ℝ))) := hBad_card
      _ = (4 * Real.exp (-2 * (W : ℝ) ^ 2 / (n : ℝ))) * ((2 : ℝ) ^ n / 2) := by ring
      _ ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ (-((L : ℕ) : ℝ))) * ((2 : ℝ) ^ n / 2) :=
          mul_le_mul_of_nonneg_right hexp_W (by positivity)
  have hpart : #Good + #Bad = #R := by
    have hun : Good ∪ Bad = R := by
      ext r; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hc : Int.natAbs (2 * (weight (xorStr y r) : ℤ) - (n : ℤ)) ≤ 2 * W
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, by omega⟩
    have hdisj : Disjoint Good Bad := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hsum_ge : (#Good : ℝ) * (1 - (1 / 2 : ℝ) * (2 : ℝ) ^ (-((L : ℕ) : ℝ))) ≤
      ∑ r ∈ R, prob r := by
    calc (#Good : ℝ) * (1 - (1 / 2 : ℝ) * (2 : ℝ) ^ (-((L : ℕ) : ℝ)))
        = ∑ _r ∈ Good, (1 - (1 / 2 : ℝ) * (2 : ℝ) ^ (-((L : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Good, prob r := Finset.sum_le_sum fun r hr =>
          hGood_prob r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
            (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ R, prob r := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset
            (fun r => Int.natAbs (2 * (weight (xorStr y r) : ℤ) - (n : ℤ)) ≤ 2 * W) R)
          fun r _ _ => hprob_nn r
  have hGood_frac : 1 - (#Bad : ℝ) / (#R : ℝ) = (#Good : ℝ) / (#R : ℝ) := by
    have hpartR : (#Good : ℝ) + (#Bad : ℝ) = (#R : ℝ) := by exact_mod_cast hpart
    field_simp [hR_pos.ne']; linarith
  let ε : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-((L : ℕ) : ℝ))
  have havg_ge : (1 - ε) * (1 - ε) ≤ ((#R : ℝ)⁻¹) * ∑ r ∈ R, prob r := by
    have h1 : 1 - ε ≤ (#Good : ℝ) / (#R : ℝ) := by rw [← hGood_frac]; dsimp only [ε]; linarith
    have h1mε_nn : 0 ≤ 1 - ε := by
      have h2le : (2 : ℝ) ^ (-((L : ℕ) : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by norm_num)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _))
      dsimp only [ε]; linarith
    calc (1 - ε) * (1 - ε)
        ≤ ((#Good : ℝ) / (#R : ℝ)) * (1 - ε) := mul_le_mul_of_nonneg_right h1 h1mε_nn
      _ = ((#R : ℝ)⁻¹) * ((#Good : ℝ) * (1 - ε)) := by ring
      _ ≤ ((#R : ℝ)⁻¹) * ∑ r ∈ R, prob r :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hR_pos.le)
  have h2ε : 2 * ε = (2 : ℝ) ^ (-((L : ℕ) : ℝ)) := by dsimp only [ε]; ring
  nlinarith [sq_nonneg ε]

/-- **Probabilistic $\mathsf{QAC}^0$ Parity with $n^{3/2}/\mathrm{polylog}(n)$ Copies**
(`arXiv:2601.03243`, Appendix C.2 Theorem): for every `c ≥ 1`, there exist a constant depth `D`,
polynomially bounded size `s(n)` and copy count `m(n) ≥ 1` with
`m(n) ≤ n^{3/2} / (Nat.log 2 n + 1)^c` for all sufficiently large `n`, such that for every `n ≥ 1`,
sampling `r` uniformly at random from the nonempty set `R` of even-parity `n`-bit strings gives a
depth-`≤ D`, size-`≤ s n` $\mathsf{QAC}$ circuit `C r` on `m(n) * n` input qubits satisfying
`Pr_{r ∈ R}[C_r(z) = Parity^{↑ m(n)}(z)] ≥ 1 - 2^{-(Nat.log 2 n + 1)^c}` for every `z`. -/
theorem thm_probabilistic_parity (c : ℕ) (hc : 1 ≤ c) :
    ∃ (D : ℕ) (s m : ℕ → ℕ) (N₀ : ℕ),
      PolynomiallyBounded s ∧ PolynomiallyBounded m ∧
      (∀ n, 1 ≤ m n) ∧
      (∀ n : ℕ, N₀ ≤ n →
        (m n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) / ((Nat.log 2 n + 1 : ℝ) ^ c)) ∧
      ∀ n : ℕ, 1 ≤ n →
        let R := Finset.univ.filter fun r : BitString n => Cslib.parity n r = false
        R.Nonempty ∧
        ∃ (a : ℕ) (C : BitString n → LayeredCircuit (m n * n + a + 1)),
          (∀ r ∈ R, (C r).IsOver QACGateSet ∧ (C r).depth ≤ D ∧ (C r).size ≤ s n) ∧
          ∀ z : BitString (m n * n),
            1 - (2 : ℝ) ^ (-((Nat.log 2 n + 1 : ℝ) ^ c)) ≤
              ((#R : ℝ)⁻¹) * ∑ r ∈ R,
                measureProb ((C r).run (initBasis z))
                  (lastQubitEvent (m n * n) a (parityCopyLift (m n) n z)) := by
  let cSave : ℕ := 2 * c + 2
  obtain ⟨D1, s1, m1, N₀, hs1_poly, hm1_poly, hm1_pos, hN₀_ge, hN₀_bd, hrun1⟩ :=
    cor_parallel_rep_trunc_amp c cSave hc (by omega)
  let Lfn (n : ℕ) : ℕ := (Nat.log 2 n + 1) ^ c
  let Wfn (n : ℕ) : ℕ := Nat.sqrt (2 * n * (Lfn n + 3)) + 1
  -- List of odd weights `k ∈ [0, n]` within window `|2k - n| ≤ 2 W`:
  let winList (n : ℕ) : List ℕ :=
    (List.range (n + 1)).filter fun k =>
      Odd k ∧ Int.natAbs (2 * (k : ℤ) - (n : ℤ)) ≤ 2 * Wfn n
  let Kfn (n : ℕ) : ℕ := (winList n).length
  have hK_le_win : ∀ n : ℕ, Kfn n ≤ 2 * Wfn n + 1 := fun n => by
    have hnd : (winList n).Nodup := (List.nodup_range).filter _
    have hsub : (winList n).toFinset ⊆ Finset.Icc (n / 2 - Wfn n) (n / 2 + Wfn n + 1) := by
      intro k hk
      have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hk)).2
      simp only [decide_eq_true_eq] at hmem
      have habs : (Int.natAbs (2 * (k : ℤ) - (n : ℤ)) : ℤ) ≤ (2 * Wfn n : ℤ) := by
        exact_mod_cast hmem.2
      have hle := abs_le.mp (by simpa [Int.natCast_natAbs] using habs)
      simp only [Finset.mem_Icc]; omega
    have hcard_to : #(winList n).toFinset = Kfn n := List.toFinset_card_of_nodup hnd
    have hodd_half : ∀ a b : ℕ,
        #(Finset.filter Odd (Finset.Icc a b)) ≤ (b - a) / 2 + 1 := by
      intro a b
      let S := Finset.filter Odd (Finset.Icc a b)
      have hsub2 : S.image (fun k => (k - a) / 2) ⊆ Finset.range ((b - a) / 2 + 1) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
        have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        rw [Finset.mem_range]
        have := Nat.div_le_div_right (c := 2) (show k - a ≤ b - a by omega)
        omega
      have hinj : Set.InjOn (fun k => (k - a) / 2) S := by
        intro k₁ hk₁ k₂ hk₂ h
        dsimp only at h
        have hI1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1
        have hI2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1
        obtain ⟨u₁, hu₁⟩ := (Finset.mem_filter.mp hk₁).2
        obtain ⟨u₂, hu₂⟩ := (Finset.mem_filter.mp hk₂).2
        omega
      calc #S = #(S.image fun k => (k - a) / 2) := (Finset.card_image_of_injOn hinj).symm
        _ ≤ #(Finset.range ((b - a) / 2 + 1)) := Finset.card_le_card hsub2
        _ = (b - a) / 2 + 1 := Finset.card_range _
    have hsubO : (winList n).toFinset ⊆
        Finset.filter Odd (Finset.Icc (n / 2 - Wfn n) (n / 2 + Wfn n + 1)) := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨hsub hk, ?_⟩
      have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hk)).2
      simp only [decide_eq_true_eq] at hmem
      exact hmem.1
    calc Kfn n = #(winList n).toFinset := hcard_to.symm
      _ ≤ #(Finset.filter Odd (Finset.Icc (n / 2 - Wfn n) (n / 2 + Wfn n + 1))) :=
          Finset.card_le_card hsubO
      _ ≤ (n / 2 + Wfn n + 1 - (n / 2 - Wfn n)) / 2 + 1 := hodd_half _ _
      _ ≤ 2 * Wfn n + 1 := by omega
  have hK_le_n1 : ∀ n : ℕ, Kfn n ≤ n + 1 := fun n => by
    dsimp only [Kfn, winList]
    exact (List.length_filter_le _ _).trans (by simp)
  let mFn (n : ℕ) : ℕ := if n ≤ 1 then 1 else max 1 (Kfn n) * m1 n
  have hm_pos : ∀ n, 1 ≤ mFn n := fun n => by
    dsimp only [mFn]; split_ifs
    · exact le_rfl
    · exact Nat.mul_pos (le_max_left 1 _) (hm1_pos n)
  have hm_poly : PolynomiallyBounded mFn :=
    (((PolynomiallyBounded.id.add (PolynomiallyBounded.const 2)).mul hm1_poly).add
      (PolynomiallyBounded.const 1)).mono (Filter.Eventually.of_forall fun n => by
        dsimp only [mFn]; split_ifs
        · omega
        · have h1 : max 1 (Kfn n) ≤ n + 2 := max_le (by omega) (le_trans (hK_le_n1 n) (by omega))
          have h2 := Nat.mul_le_mul_right (m1 n) h1
          omega)
  -- Size bound `sTop`: covers `K * s1 n`, `orCircuit K`, `prepend_xor_copies`,
  -- `lem_copy_lift_exact`!
  let sTop (n : ℕ) : ℕ :=
    10 * (n + 2) * (s1 n + mFn n * n + n + 4) + 20
  have hsTop_poly : PolynomiallyBounded sTop :=
    (((PolynomiallyBounded.const 10).mul
        (PolynomiallyBounded.id.add (PolynomiallyBounded.const 2))).mul
      (((hs1_poly.add (hm_poly.mul PolynomiallyBounded.id)).add PolynomiallyBounded.id).add
        (PolynomiallyBounded.const 4))).add (PolynomiallyBounded.const 20)
  refine ⟨max (D1 + 12) 2, sTop, mFn, N₀, hsTop_poly, hm_poly, hm_pos, ?_, ?_⟩
  · intro n hn
    have hn4 : 4 ≤ n := le_trans hN₀_ge hn
    dsimp only [mFn]; rw [ite_eq_right (by omega : ¬(n ≤ 1))]
    exact prob_parity_copy_bound hc hn4 (hK_le_win n) (hN₀_bd n hn)
  · -- Construct the circuit ensemble `{C_r}_{r ∈ R}` for every `n ≥ 1`:
    intro n hn
    let R := Finset.univ.filter fun r : BitString n => Cslib.parity n r = false
    have hR_card : #R = 2 ^ (n - 1) := card_even_bitstrings hn
    have hR_ne : R.Nonempty := Finset.card_pos.mp (by rw [hR_card]; positivity)
    refine ⟨hR_ne, ?_⟩
    by_cases hn1 : n = 1
    · -- Trivial case `n = 1`: `mFn 1 = 1`, `parityCopyLift 1 1 z = z 0`, computed by `CNOT`.
      subst hn1
      have hm1 : mFn 1 = 1 := by simp [mFn]
      obtain ⟨C1, hC1B, hC1d, hC1sz, hC1acc⟩ := exact_ex_one_bit 1 le_rfl
      let e : Fin (1 + 0 + 1) ↪ Fin (mFn 1 * 1 + 0 + 1) :=
        ⟨fun s => ⟨s.1, by have := s.2; simp [hm1]; omega⟩,
          fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have he_apply : ∀ s : Fin (1 + 0 + 1),
          e s = ⟨s.1, by have := s.2; simp [hm1]; omega⟩ := fun _ => rfl
      let C : LayeredCircuit (mFn 1 * 1 + 0 + 1) := C1.mapWires e
      refine ⟨0, fun _ => C, fun _ _ => ⟨LayeredCircuit.isOver_mapWires _ hC1B,
        by rw [LayeredCircuit.depth_mapWires]; omega,
        by rw [LayeredCircuit.size_eq_gateCount_add, LayeredCircuit.gateCount_mapWires]
           rw [LayeredCircuit.size_eq_gateCount_add] at hC1sz
           dsimp only [sTop]; simp only [hm1, one_mul]; omega⟩,
        fun z => ?_⟩
      have hsurj : ∀ q : Fin (mFn 1 * 1 + 0 + 1), ∃ s : Fin (1 + 0 + 1), e s = q :=
        fun q => ⟨⟨q.1, by have := q.2; simp [hm1] at this; omega⟩, Fin.ext rfl⟩
      let x : BitString 1 := fun i => z ⟨i.1, by have := i.2; simp [hm1]⟩
      have hacc_eq : acceptProb (n := mFn 1 * 1) (a := 0) C z =
          if weight x = 1 then 1 else 0 := by
        rw [← hC1acc x, acceptProb_eq_measureProb, acceptProb_eq_measureProb,
          LayeredCircuit.run_eq_eval_ket,
          LayeredCircuit.run_eq_eval_ket]
        have hinit : ket (initBasis (a := 0) z) =
            embedState e (zeroStr _) (ket (initBasis (a := 0) x)) := by
          rw [embedState_ket]; congr 1; funext q
          obtain ⟨s, rfl⟩ := hsurj q
          rw [glue_apply_emb, initBasis_apply, initBasis_apply, he_apply]
          by_cases hs : s.1 < 1
          · rw [dite_eq_left (by simp [hm1, hs]), dite_eq_left hs]
          · rw [dite_eq_right (by simp [hm1, hs]), dite_eq_right hs]
        dsimp only [C]
        rw [hinit, LayeredCircuit.eval_mapWires_embedState, measureProb, measureProb]
        have heL : e (Fin.last (1 + 0)) = Fin.last (mFn 1 * 1 + 0) :=
          Fin.ext (by rw [he_apply]; simp [hm1])
        refine Finset.sum_bij (fun w _ => w ∘ e)
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Function.comp_apply, heL]; exact (Finset.mem_filter.mp hw).2⟩)
          (fun w₁ _ w₂ _ h => funext fun q => by obtain ⟨s, rfl⟩ := hsurj q; exact congrFun h s)
          (fun y hy => ⟨fun q => y ⟨q.1, by have := q.2; simp [hm1] at this; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h1 := (Finset.mem_filter.mp hy).2
              have : (⟨(Fin.last (mFn 1 * 1 + 0) : ℕ), by simp [hm1]⟩ : Fin (1 + 0 + 1)) =
                  Fin.last (1 + 0) := Fin.ext (by simp [hm1])
              dsimp only; rwa [this]⟩, funext fun s => rfl⟩)
          (fun w _ => by
            have hag : AgreeOff e w (zeroStr _) := fun q hq => by
              obtain ⟨s, rfl⟩ := hsurj q; exact absurd rfl (hq s)
            rw [embedState_apply, ite_eq_left hag])
      have hpar : parityCopyLift (mFn 1) 1 z = decide (weight x = 1) := by
        have h1 : parityCopyLift (mFn 1) 1 z = Cslib.parity 1 x := by
          dsimp only [parityCopyLift]
          refine copyLift_eq_of_eq (hm_pos 1) (Cslib.parity 1) z x fun r i => ?_
          simp [x]
        rw [h1, parity_eq_odd_weight]
        have hwle : weight x ≤ 1 := weight_le_length x
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨t, ht⟩; omega
        · intro h; exact ⟨0, by omega⟩
      have hprob1 : measureProb (C.run (initBasis (n := mFn 1 * 1) (a := 0) z))
          (lastQubitEvent (mFn 1 * 1) 0 (parityCopyLift (mFn 1) 1 z)) = 1 := by
        rw [hpar]
        by_cases hw : weight x = 1
        · rw [decide_eq_true hw, ← acceptProb_eq_measureProb (n := mFn 1 * 1) (a := 0), hacc_eq,
            ite_eq_left hw]
        · rw [decide_eq_false hw, rejectProb_eq_one_sub_acceptProb (n := mFn 1 * 1) (a := 0),
            hacc_eq, ite_eq_right hw]; ring
      rw [Finset.sum_congr rfl fun _ _ => hprob1, Finset.sum_const, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (by exact_mod_cast hR_ne.card_pos.ne')]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-((Nat.log 2 1 + 1 : ℝ) ^ c)) := by positivity
      linarith
    · -- Main case `n ≥ 2`:
      have hn2 : 2 ≤ n := by omega
      have hgt : ¬(n ≤ 1) := by omega
      have hm_eq : mFn n = max 1 (Kfn n) * m1 n := by dsimp only [mFn]; rw [ite_eq_right hgt]
      let K : ℕ := Kfn n
      have hK_pos : 1 ≤ K := by
        -- Since `Wfn n ≥ 1` and `n ≥ 2`, `1` (or `n/2` adjusted to odd) lies in `winList n`!
        let k0 : ℕ := if Odd (n / 2) then n / 2 else n / 2 + 1
        have hk0_mem : k0 ∈ winList n := by
          rw [List.mem_filter, List.mem_range]
          refine ⟨by dsimp only [k0]; split_ifs <;> omega, ?_⟩
          rw [decide_eq_true_eq]
          refine ⟨?_, ?_⟩
          · dsimp only [k0]
            split_ifs with ho
            · exact ho
            · rw [Nat.not_odd_iff_even] at ho; obtain ⟨t, ht⟩ := ho; exact ⟨t, by omega⟩
          · have hW1 : 1 ≤ Wfn n := by dsimp only [Wfn]; omega
            dsimp only [k0]; split_ifs <;> omega
        exact List.length_pos_of_mem hk0_mem
      have hmaxK : max 1 K = K := max_eq_right hK_pos
      have hm_eqK : mFn n = K * m1 n := by rw [hm_eq, hmaxK]
      let kAt (j : Fin K) : ℕ := (winList n)[j.1]'j.2
      have hkAt_le : ∀ j : Fin K, kAt j ≤ n := fun j => by
        have hmem := List.getElem_mem (l := winList n) j.2
        have hlt := List.mem_range.mp (List.mem_filter.mp hmem).1
        dsimp only [kAt]; omega
      -- Build the `K` amplified `EX_{k_j}` circuits on `m1 n * n` input qubits each!
      have hex_child : ∀ j : Fin K,
          ∃ (aJ : ℕ) (CJ : LayeredCircuit (m1 n * n + aJ + 1)),
            CJ.IsOver QACGateSet ∧ CJ.depth ≤ D1 ∧ CJ.size ≤ s1 n ∧
            ∀ y : BitString n,
              (weight y = kAt j →
                1 - Real.exp (-((2 * Lfn n + 2 * (Nat.log 2 n + 1) + 8 : ℕ) : ℝ)) ≤
                  acceptProb CJ (repeatCopies (m1 n) y)) ∧
              (weight y ≠ kAt j →
                acceptProb CJ (repeatCopies (m1 n) y) ≤
                  Real.exp (-((2 * Lfn n + 2 * (Nat.log 2 n + 1) + 8 : ℕ) : ℝ))) :=
        fun j => hrun1 n (kAt j) hn2 (hkAt_le j)
      choose aJ CJ hCJB hCJd hCJsz hCJprob using hex_child
      -- Combine the `K` children with `orCircuit K` via `compose_disjoint_children`!
      let Qor : LayeredCircuit (K + 0 + 1) := orCircuit K
      have hQorB : Qor.IsOver QACGateSet := orCircuit_isOver subset_rfl K
      have hQor_clean : CleanComputes (n := K) (a := 0) Qor
          (fun v : BitString K => decide (∃ j : Fin K, v j = true)) := by
        rw [cleanComputes_iff]
        intro v b
        rw [LayeredCircuit.run_eq_eval_ket, show Qor = orCircuit K from rfl, orCircuit_eval_ket]
        congr 1; funext q
        rw [show Fin.last (K + 0) = Fin.last K from rfl]
        by_cases hq : q = Fin.last K
        · subst hq
          rw [Function.update_self, Function.update_self, Function.update_self]
          congr 1; apply decide_eq_decide.mpr
          refine exists_congr fun j => ?_
          rw [Function.update_of_ne (Fin.castSucc_ne_last j), initBasis_apply, Fin.val_castSucc,
            dite_eq_left j.2]
        · rw [Function.update_of_ne hq, Function.update_of_ne hq, Function.update_of_ne hq]
      obtain ⟨Cdisj, hCdisjB, hCdisjd, hCdisjg, hCdisjNoisy, _⟩ :=
        compose_disjoint_children (K := K) (aQ := 0) (fun _ => m1 n * n) aJ CJ hCJB Qor hQorB
      let inTot : ℕ := ∑ _j : Fin K, m1 n * n
      let aDisj : ℕ := (∑ j : Fin K, (aJ j + 1)) + 0
      have hin_eq : inTot = mFn n * n := by
        dsimp only [inTot]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ← mul_assoc, hm_eqK]
      let eCast : Fin (inTot + aDisj + 1) ↪ Fin (mFn n * n + aDisj + 1) :=
        ⟨fun s => ⟨s.1, by omega⟩, fun s₁ s₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have heCast_apply : ∀ s : Fin (inTot + aDisj + 1), eCast s = ⟨s.1, by omega⟩ := fun _ => rfl
      let Qbase : LayeredCircuit (mFn n * n + aDisj + 1) := Cdisj.mapWires eCast
      have hQbaseB : Qbase.IsOver QACGateSet := LayeredCircuit.isOver_mapWires eCast hCdisjB
      have hQbaseD : Qbase.depth ≤ D1 + 3 := by
        dsimp only [Qbase]; rw [LayeredCircuit.depth_mapWires]
        have hsup : (Finset.univ.sup fun j : Fin K => (CJ j).depth) ≤ D1 :=
          Finset.sup_le fun j _ => hCJd j
        have hQd : Qor.depth ≤ 3 := orCircuit_depth_le K
        omega
      have hQbase_a : aDisj ≤ K * (s1 n + 1) := by
        dsimp only [aDisj]; rw [add_zero]
        calc ∑ j : Fin K, (aJ j + 1)
            ≤ ∑ _j : Fin K, (s1 n + 1) := Finset.sum_le_sum fun j _ => by
              have h1 := hCJsz j; rw [LayeredCircuit.size_eq_gateCount_add] at h1; omega
          _ = K * (s1 n + 1) := by simp
      have hQbaseG : Qbase.gateCount ≤ K * s1 n + (2 * K + 3) := by
        dsimp only [Qbase]; rw [LayeredCircuit.gateCount_mapWires, hCdisjg]
        have hsumG : ∑ j : Fin K, (CJ j).gateCount ≤ K * s1 n := by
          calc ∑ j : Fin K, (CJ j).gateCount
              ≤ ∑ _j : Fin K, s1 n := Finset.sum_le_sum fun j _ => by
                have h1 := hCJsz j; rw [LayeredCircuit.size_eq_gateCount_add] at h1; omega
            _ = K * s1 n := by simp
        have hQg : Qor.gateCount ≤ 2 * K + 3 := orCircuit_gateCount_le K
        omega
      -- Define windowed parity `fWin y`:
      let fWin (y : BitString n) : Bool := decide (∃ j : Fin K, weight y = kAt j)
      have hfWin_eq : ∀ y : BitString n,
          Int.natAbs (2 * (weight y : ℤ) - (n : ℤ)) ≤ 2 * Wfn n →
          fWin y = Cslib.parity n y := fun y hwin => by
        rw [parity_eq_odd_weight]
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨j, hj⟩
          have hmem := (List.mem_filter.mp (List.getElem_mem (l := winList n) j.2)).2
          simp only [decide_eq_true_eq] at hmem
          rw [hj]; exact hmem.1
        · intro hodd
          have hmem : weight y ∈ winList n := by
            rw [List.mem_filter, List.mem_range]
            exact ⟨Nat.lt_succ_of_le (weight_le_length y), decide_eq_true ⟨hodd, hwin⟩⟩
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
          exact ⟨⟨idx, hidx⟩, hget.symm⟩
      -- Show `Qbase` computes `fWin y` on `repeatCopies (mFn n) y` with error `≤ (1/2) * 2^{-L}`!
      let T : ℕ := 2 * Lfn n + 2 * (Nat.log 2 n + 1) + 8
      have hQbase_err : ∀ y : BitString n,
          1 - (1 / 2 : ℝ) * (2 : ℝ) ^ (-((Lfn n : ℕ) : ℝ)) ≤
            measureProb (Qbase.run (initBasis (repeatCopies (mFn n) y)))
              (lastQubitEvent (mFn n * n) aDisj (fWin y)) := by
        intro y
        let yIn : BitString inTot := fun q => repeatCopies (mFn n) y ⟨q.1, by omega⟩
        have hmeas_cast : measureProb (Qbase.run (initBasis (repeatCopies (mFn n) y)))
              (lastQubitEvent (mFn n * n) aDisj (fWin y)) =
            measureProb (Cdisj.run (initBasis (a := aDisj) yIn))
              (lastQubitEvent inTot aDisj (fWin y)) := by
          rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.run_eq_eval_ket]
          have hsurj : ∀ q : Fin (mFn n * n + aDisj + 1), ∃ s : Fin (inTot + aDisj + 1),
              eCast s = q := fun q => ⟨⟨q.1, by omega⟩, Fin.ext rfl⟩
          have hinit : ket (initBasis (a := aDisj) (repeatCopies (mFn n) y)) =
              embedState eCast (zeroStr _) (ket (initBasis (a := aDisj) yIn)) := by
            rw [embedState_ket]; congr 1; funext q
            obtain ⟨s, rfl⟩ := hsurj q
            rw [glue_apply_emb, initBasis_apply, initBasis_apply, heCast_apply]
            by_cases h1 : s.1 < inTot
            · rw [dite_eq_left (by dsimp; omega), dite_eq_left h1]
            · rw [dite_eq_right (by dsimp; omega), dite_eq_right h1]
          dsimp only [Qbase]
          rw [hinit, LayeredCircuit.eval_mapWires_embedState, measureProb, measureProb]
          have heL : eCast (Fin.last (inTot + aDisj)) = Fin.last (mFn n * n + aDisj) :=
            Fin.ext (by rw [heCast_apply]; simp [hin_eq])
          refine Finset.sum_bij (fun z _ => z ∘ eCast)
            (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Function.comp_apply, heL]; exact (Finset.mem_filter.mp hz).2⟩)
            (fun z₁ _ z₂ _ h => funext fun q => by obtain ⟨s, rfl⟩ := hsurj q; exact congrFun h s)
            (fun w hw => ⟨fun q => w ⟨q.1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h1 := (Finset.mem_filter.mp hw).2
                have : (⟨(Fin.last (mFn n * n + aDisj) : ℕ), by omega⟩ :
                    Fin (inTot + aDisj + 1)) = Fin.last (inTot + aDisj) :=
                  Fin.ext (by simp [hin_eq])
                dsimp only; rwa [this]⟩, funext fun s => rfl⟩)
            (fun z _ => by
              have hag : AgreeOff eCast z (zeroStr _) := fun q hq => by
                obtain ⟨s, rfl⟩ := hsurj q; exact absurd rfl (hq s)
              rw [embedState_apply, ite_eq_left hag])
        rw [hmeas_cast]
        let v : BitString K := fun j => decide (weight y = kAt j)
        have hblk : ∀ j : Fin K,
            (fun i : Fin (m1 n * n) => yIn ⟨prefixSum (fun _ : Fin K => m1 n * n) j.1 + i.1, by
              have h1 := prefixSum_mono (fun _ : Fin K => m1 n * n) (show j.1 + 1 ≤ K from j.2)
              rw [prefixSum_succ, prefixSum_full] at h1; omega⟩) = repeatCopies (m1 n) y :=
                fun j => by
          funext i
          have hp : prefixSum (fun _ : Fin K => m1 n * n) j.1 = j.1 * (m1 n * n) := by
            have hgen : ∀ l ≤ K, prefixSum (fun _ : Fin K => m1 n * n) l = l * (m1 n * n) :=
              fun l hl => by
              induction l with
              | zero => simp [prefixSum_zero]
              | succ l ih =>
                rw [prefixSum_succ (fun _ : Fin K => m1 n * n) ⟨l, by omega⟩, ih (by omega),
                  Nat.succ_mul]
            exact hgen j.1 j.2.le
          dsimp only [yIn]
          let r0 : ℕ := i.1 / n
          let c0 : ℕ := i.1 % n
          have hr0 : r0 < m1 n := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.2 (mul_comm _ _))
          have hc0 : c0 < n := Nat.mod_lt i.1 (by omega)
          have hdm : r0 * n + c0 = i.1 := by
            have := Nat.div_add_mod i.1 n; rw [mul_comm] at this; exact this
          have hidx1 : (⟨prefixSum (fun _ : Fin K => m1 n * n) j.1 + i.1, by
              rw [hp, hm_eqK, mul_assoc]; exact tpr_mul_add_lt j.2 i.2⟩ :
              Fin (mFn n * n)) = ⟨(j.1 * m1 n + r0) * n + c0, by
                have h1 := tpr_mul_add_lt j.2 hr0
                have h2 := tpr_mul_add_lt h1 hc0
                rw [hm_eqK]; exact h2⟩ := by
            apply Fin.ext; dsimp only; rw [hp, add_mul, mul_assoc, add_assoc, hdm]
          have hidx2 : i = ⟨r0 * n + c0, tpr_mul_add_lt hr0 hc0⟩ := Fin.ext hdm.symm
          rw [hidx1, repeatCopies_apply y ⟨j.1 * m1 n + r0, by
            rw [hm_eqK]; exact tpr_mul_add_lt j.2 hr0⟩ ⟨c0, hc0⟩,
            hidx2, repeatCopies_apply y ⟨r0, hr0⟩ ⟨c0, hc0⟩]
        have hchild_bd : ∀ j : Fin K,
            1 - Real.exp (-(T : ℝ)) ≤
              measureProb ((CJ j).run (initBasis fun i : Fin (m1 n * n) =>
                yIn ⟨prefixSum (fun _ : Fin K => m1 n * n) j.1 + i.1, by
                  have h1 := prefixSum_mono (fun _ : Fin K => m1 n * n) (show j.1 + 1 ≤ K from j.2)
                  rw [prefixSum_succ, prefixSum_full] at h1; omega⟩))
                (lastQubitEvent (m1 n * n) (aJ j) (v j)) := fun j => by
          rw [hblk j]
          dsimp only [v]
          by_cases hw : weight y = kAt j
          · rw [decide_eq_true hw, ← acceptProb_eq_measureProb]
            exact (hCJprob j y).1 hw
          · rw [decide_eq_false hw, rejectProb_eq_one_sub_acceptProb]
            linarith [(hCJprob j y).2 hw]
        have hQor_bd : 1 - (0 : ℝ) ≤
            measureProb (Qor.run (initBasis (a := 0) v)) (lastQubitEvent K 0 (fWin y)) := by
          have hinit_f : Function.update (initBasis (a := 0) v) (Fin.last (K + 0)) false =
              initBasis (a := 0) v := by
            funext q
            rw [show Fin.last (K + 0) = Fin.last K from rfl]
            by_cases hq : q = Fin.last K <;> simp [hq, initBasis_apply]
          have hc := (cleanComputes_iff (n := K) (a := 0) Qor _).mp hQor_clean v false
          rw [hinit_f, Bool.false_xor] at hc
          have hgv : decide (∃ j : Fin K, v j = true) = fWin y := by
            apply decide_eq_decide.mpr; exact exists_congr fun j => by simp [v]
          rw [hc, measureProb_ket, hgv, ite_eq_left (by simp)]; norm_num
        have hnoisy := hCdisjNoisy yIn v (fWin y) (fun _ => Real.exp (-(T : ℝ))) 0
          (fun _ => (Real.exp_pos _).le) le_rfl hchild_bd hQor_bd
        have hsum_eps : (∑ _j : Fin K, Real.exp (-(T : ℝ))) + 0 =
          (K : ℝ) * Real.exp (-(T : ℝ)) := by
          simp
        rw [hsum_eps] at hnoisy
        have h4sqrt := prob_parity_base_err_arith (L := Lfn n) (hK_le_n1 n)
        linarith
      -- For each `r : BitString n`, prepend the depth-1 `X`-layer flipping `r` and apply
      -- `lem_copy_lift_exact`, then pad ancillas to fixed `aFix := aDisj + n + 2`.
      let aFix : ℕ := aDisj + n + 2
      have hex_Cr : ∀ r : BitString n,
          ∃ Cr : LayeredCircuit (mFn n * n + aFix + 1),
            Cr.IsOver QACGateSet ∧ Cr.depth ≤ max (D1 + 12) 2 ∧ Cr.size ≤ sTop n ∧
            ∀ z : BitString (mFn n * n),
              let block (t : Fin (mFn n)) : BitString n := fun i =>
                z ⟨t.1 * n + i.1, tpr_mul_add_lt t.2 i.2⟩
              (if ∀ t : Fin (mFn n), block t = block ⟨0, hm_pos n⟩ then
                acceptProb Qbase (repeatCopies (mFn n) (xorStr (block ⟨0, hm_pos n⟩) r))
              else 0) = acceptProb Cr z := by
        intro r
        obtain ⟨Qxor, hQxorB, hQxorD, hQxorG, hQxorAcc⟩ :=
          prepend_xor_copies (by omega : 1 ≤ n) r Qbase hQbaseB
        obtain ⟨aLift, Clift, hCliftB, hCliftD, hCliftA, hCliftG, hCliftAcc⟩ :=
          lem_copy_lift_exact (hm_pos n) Qxor hQxorB
        obtain ⟨Cr, hCrB, hCrD, hCrG, hpad_acc⟩ :=
          pad_ancillas_acceptProb hCliftA Clift hCliftB
        refine ⟨Cr, hCrB, by omega, ?_, fun z => ?_⟩
        · rw [LayeredCircuit.size_eq_gateCount_add, hCrG, add_comm]; dsimp only [sTop, aFix]
          exact prob_parity_size_arith (m := mFn n) (gLift := Clift.gateCount)
            hn2 (hK_le_n1 n) hQbase_a hQbaseG (by omega)
        · rw [hpad_acc z, ← hCliftAcc z]
          let block (t : Fin (mFn n)) : BitString n := fun i =>
            z ⟨t.1 * n + i.1, tpr_mul_add_lt t.2 i.2⟩
          dsimp only
          by_cases hall : ∀ t : Fin (mFn n), block t = block ⟨0, hm_pos n⟩
          · rw [ite_eq_left hall, ite_eq_left hall]
            have hz_rep : z = repeatCopies (mFn n) (block ⟨0, hm_pos n⟩) := by
              funext q
              let t : Fin (mFn n) :=
                ⟨q.1 / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.2 (mul_comm _ _))⟩
              let i : Fin n := ⟨q.1 % n, Nat.mod_lt q.1 (by omega)⟩
              have hq : q = ⟨t.1 * n + i.1, tpr_mul_add_lt t.2 i.2⟩ :=
                Fin.ext (by have := Nat.div_add_mod q.1 n; rw [mul_comm] at this; exact this.symm)
              rw [hq, repeatCopies_apply]
              exact congrFun (hall t) i
            conv_rhs => rw [hz_rep]
            rw [hQxorAcc]
          · rw [ite_eq_right hall, ite_eq_right hall]
      choose C hCB hCD hCSz hCAcc using hex_Cr
      refine ⟨aFix, C, fun r _ => ⟨hCB r, hCD r, hCSz r⟩, fun z => ?_⟩
      let block (t : Fin (mFn n)) : BitString n := fun i =>
        z ⟨t.1 * n + i.1, tpr_mul_add_lt t.2 i.2⟩
      by_cases hall : ∀ t : Fin (mFn n), block t = block ⟨0, hm_pos n⟩
      · -- All `m` blocks equal `y := block 0`: average over `r ∈ R` via Hoeffding + union bound!
        let y : BitString n := block ⟨0, hm_pos n⟩
        have hz_rep : z = repeatCopies (mFn n) y := by
          funext q
          let t : Fin (mFn n) :=
            ⟨q.1 / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.2 (mul_comm _ _))⟩
          let i : Fin n := ⟨q.1 % n, Nat.mod_lt q.1 (by omega)⟩
          have hq : q = ⟨t.1 * n + i.1, tpr_mul_add_lt t.2 i.2⟩ :=
            Fin.ext (by have := Nat.div_add_mod q.1 n; rw [mul_comm] at this; exact this.symm)
          rw [hq, repeatCopies_apply]
          exact congrFun (hall t) i
        have hpar_z : parityCopyLift (mFn n) n z = Cslib.parity n y := by
          dsimp only [parityCopyLift]
          rw [hz_rep]
          exact copyLift_eq_of_eq (hm_pos n) (Cslib.parity n) (repeatCopies (mFn n) y) y
            (fun r i => repeatCopies_apply y r i _)
        rw [hpar_z]
        have hcastL : ((Lfn n : ℕ) : ℝ) = (Nat.log 2 n + 1 : ℝ) ^ c := by
          dsimp only [Lfn]; push_cast; rfl
        rw [← hcastL]
        refine prob_parity_hoeffding_avg (L := Lfn n) hn y
          (fun r => measureProb ((C r).run (initBasis z))
            (lastQubitEvent (mFn n * n) aFix (Cslib.parity n y)))
          (fun _ => measureProb_nonneg _ _) (fun r hrEven hrWin => ?_)
        have hf_eq : fWin (xorStr y r) = Cslib.parity n y := by
          rw [hfWin_eq _ hrWin, parity_xorStr, hrEven, Bool.xor_false]
        have hAcc := hCAcc r z
        dsimp only at hAcc
        rw [ite_eq_left hall] at hAcc
        have hbase := hQbase_err (xorStr y r)
        rw [hf_eq] at hbase
        cases hp : Cslib.parity n y with
        | true =>
          rw [hp] at hbase
          rw [← acceptProb_eq_measureProb] at hbase ⊢
          rwa [← hAcc]
        | false =>
          rw [hp] at hbase
          rw [rejectProb_eq_one_sub_acceptProb] at hbase ⊢
          rwa [← hAcc]
      · -- Not all `m` blocks equal: `parityCopyLift = false`, every `C r` outputs `false` w.p. 1.
        have hpar_f : parityCopyLift (mFn n) n z = false := by
          dsimp only [parityCopyLift]
          rw [copyLift_eq_ite (by have := hm_pos n; omega), ite_eq_right hall]
        rw [hpar_f]
        have hprob1 : ∀ r ∈ R,
            measureProb ((C r).run (initBasis z)) (lastQubitEvent (mFn n * n) aFix false) = 1 :=
          fun r _ => by
            have hAcc := hCAcc r z
            dsimp only at hAcc
            rw [ite_eq_right hall] at hAcc
            rw [rejectProb_eq_one_sub_acceptProb, ← hAcc]; ring
        rw [Finset.sum_congr rfl hprob1, Finset.sum_const, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (by exact_mod_cast hR_ne.card_pos.ne')]
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (-((Nat.log 2 n + 1 : ℝ) ^ c)) := by positivity
        linarith

end Papers.arxiv_2601_03243
