module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Mandar Juvekar, Samuel King, "QMA
   Lower Bounds for Batch Verification via Approximate Degree", arXiv:2607.08888,
   https://arxiv.org/abs/2607.08888, DOI: https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.69.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08888.QMADTBatchVer

import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 4.2: QMA Query Complexity Lower Bounds for Natural Functions

This module formalizes **Theorem 4.4** (`t:qma-dt-lower-bounds`, `qma-dt-batch-ver.tex:118-154`)
of `arXiv:2607.08888`, proving QMA query complexity lower bounds for the two-level AND–OR tree
(with a compiling counterexample to the unconstrained literal statement at `m = 1` and the sharp
`n ≤ m²` repair), surjectivity (`SURJ`), and `k`-element distinctness (`kED`).
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString Cslib.Quantum PaperLib.QueryComplexity

namespace Papers.arxiv_2607_08888

/-! ### Section 4.2: Theorem `t:qma-dt-lower-bounds` (AND–OR, SURJ, kED) -/

/-- Compiling counterexample to the unconstrained literal Part 1 of **Theorem 4.4**
(`t:qma-dt-lower-bounds`, `qma-dt-batch-ver.tex:120`): for `m = 1` and every `n ≥ 1`,
`AND_1 ∘ OR_n^1` has a `1`-query QMA protocol with witness length `⌈log₂ n⌉`, so
`qmaQueryComplexity (AND_1 ∘ OR_n^1) ≤ ⌈log₂ n⌉ + 1`, refuting `Ω((1 · n)^{1/3})`. -/
theorem qma_dt_lower_bounds_andOr_unconstrained_counterexample :
    (∀ {n : ℕ}, 1 ≤ n →
      qmaQueryComplexity (blockComp (andFun 1) (orFun n)) ≤ Nat.clog 2 n + 1) ∧
    (∀ C : ℝ, 0 < C →
      ∃ n : ℕ, 1 ≤ n ∧
        (qmaQueryComplexity (blockComp (andFun 1) (orFun n)) : ℝ) <
          C * ((1 : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ)) := by
  have hupper : ∀ {n : ℕ}, 1 ≤ n →
      qmaQueryComplexity (blockComp (andFun 1) (orFun n)) ≤ Nat.clog 2 n + 1 := by
    intro n hn
    let w := Nat.clog 2 n
    let jOf (u : BitString w) : Fin (1 * n) :=
      if h : (decodeFin w u).1 < 1 * n then ⟨(decodeFin w u).1, h⟩ else ⟨0, by omega⟩
    let move0ToJ : Equiv.Perm (Fin (1 * n) × Bool × (BitString w × Unit)) :=
      { toFun := fun p => (Equiv.swap ⟨0, by omega⟩ (jOf p.2.2.1) p.1, p.2)
        invFun := fun p => (Equiv.swap ⟨0, by omega⟩ (jOf p.2.2.1) p.1, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    let hadCtrlE : State (1 * n) (BitString w × Unit) ≃ₗᵢ[ℂ] State (1 * n) (BitString w × Unit) :=
      LinearIsometryEquiv.ofSurjective hadCtrl
        (LinearMap.injective_iff_surjective.mp
          (show Function.Injective (hadCtrl (N := 1 * n) (W := BitString w × Unit)).toLinearMap
            from (hadCtrl (N := 1 * n) (W := BitString w × Unit)).injective))
    have hhadE : ∀ ξ, hadCtrlE ξ = hadCtrl ξ := fun _ => rfl
    let P : QMAQueryProtocol (1 * n) w :=
      { Work := Unit
        queries := 1
        unitary := fun t => if t = 0 then (permute move0ToJ).trans hadCtrlE else hadCtrlE
        initWork := (⟨0, by omega⟩, false, ())
        accept := Finset.univ.filter fun p => p.2.1 = true }
    have hacc : ∀ (x : BitString (1 * n)) (ψ : EuclideanSpace ℂ (BitString w)),
        P.acceptProb x ψ = ∑ u : BitString w, ‖ψ.ofLp u‖ ^ 2 * (if x (jOf u) =
          true then 1 else 0) := by
      intro x ψ
      have hrun : P.runState x ψ =
          WithLp.toLp 2 fun p : Fin (1 * n) × Bool × (BitString w × Unit) =>
            if p.1 = jOf p.2.2.1 ∧ p.2.1 = x (jOf p.2.2.1) then ψ.ofLp p.2.2.1 else 0 := by
        rw [QMAQueryProtocol.runState_eq_run]
        simp only [P, Cslib.Quantum.run, ↓reduceIte, show 0 + 1 ≠ 0 by omega,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply, hhadE]
        rw [hadCtrl_phaseOracle_hadCtrl_eq_permute]
        ext p
        simp only [permute_apply, bitFlip, move0ToJ, Equiv.coe_fn_symm_mk,
          QMAQueryProtocol.embedWitness_apply]
        by_cases hp1 : p.1 = jOf p.2.2.1
        · simp only [hp1, Equiv.swap_apply_right, true_and]
          by_cases hb : p.2.1 = x (jOf p.2.2.1)
          · have hu : p.2.2.2 = () := rfl
            simp only [hb, Bool.xor_self, hu, ↓reduceIte]
          · have hxor : (p.2.1 ^^ x (jOf p.2.2.1)) ≠ false := by
              cases hA : p.2.1 <;> cases hB : x (jOf p.2.2.1) <;> simp_all
            have hne : ((⟨0, by omega⟩ : Fin (1 * n)), (p.2.1 ^^ x (jOf p.2.2.1)), p.2.2.2) ≠
                (⟨0, by omega⟩, false, ()) := fun h => hxor (congrArg (fun q => q.2.1) h)
            simp only [hb, hne, ↓reduceIte]
        · have hsw : Equiv.swap (⟨0, by omega⟩ : Fin (1 * n)) (jOf p.2.2.1) p.1 ≠
            ⟨0, by omega⟩ := by
            intro h; apply hp1
            have := congrArg (Equiv.swap (⟨0, by omega⟩ : Fin (1 * n)) (jOf p.2.2.1)) h
            simpa using this
          have hne : (Equiv.swap (⟨0, by omega⟩ : Fin (1 * n)) (jOf p.2.2.1) p.1,
              p.2.1 ^^ x p.1, p.2.2.2) ≠ (⟨0, by omega⟩, false, ()) :=
            fun h => hsw (congrArg Prod.fst h)
          simp only [hp1, hne, false_and, ↓reduceIte]
      rw [QMAQueryProtocol.acceptProb_eq_measureProb, hrun, measureProb]
      rw [Finset.sum_filter]
      let e : (Fin (1 * n) × Bool × (BitString w × Unit)) ≃ BitString w × (Fin (1 * n) × Bool) :=
        { toFun := fun p => (p.2.2.1, (p.1, p.2.1))
          invFun := fun q => (q.2.1, q.2.2, (q.1, ()))
          left_inv := fun ⟨_, _, _, ()⟩ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e
        (fun p => if p.2.1 = true then
          ‖if p.1 = jOf p.2.2.1 ∧ p.2.1 = x (jOf p.2.2.1) then ψ.ofLp p.2.2.1 else 0‖ ^ 2
        else 0)
        (fun q => if q.2.2 = true then
          ‖if q.2.1 = jOf q.1 ∧ q.2.2 = x (jOf q.1) then ψ.ofLp q.1 else 0‖ ^ 2
        else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (jOf u)]
      · simp only [Fintype.sum_bool, ↓reduceIte, true_and, Bool.false_eq_true, add_zero]
        cases x (jOf u) <;> simp
      · intro j _ hj; simp [hj]
      · simp
    have hcomp : P.Computes (blockComp (andFun 1) (orFun n)) (1 / 3) (1 / 3) := by
      constructor
      · intro x hx
        have hex : ∃ j : Fin n, x (finProdFinEquiv (0, j)) = true := by
          by_contra hall; push Not at hall
          have hfalse : blockComp (andFun 1) (orFun n) x = false := by
            simp only [blockComp_apply, andFun_apply, orFun_apply, decide_eq_false_iff_not, not_le]
            have h0 : weight (fun i : Fin 1 =>
                decide (1 ≤ weight (fun j : Fin n => x (finProdFinEquiv (i, j))))) = 0 := by
              refine Finset.card_eq_zero.mpr ?_
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, decide_eq_true_eq, not_le]
              have hi0 : i = 0 := Subsingleton.elim i 0
              subst hi0
              have hw0 : weight (fun j : Fin n => x (finProdFinEquiv (0, j))) = 0 :=
                Finset.card_eq_zero.mpr (by ext j; simp [hall j])
              omega
            omega
          rw [hfalse] at hx; exact Bool.false_ne_true hx
        obtain ⟨j₀, hj₀⟩ := hex
        let idx : Fin (1 * n) := finProdFinEquiv (0, j₀)
        have hlt : idx.1 < 2 ^ w := lt_of_lt_of_le (by simpa [one_mul] using idx.2)
          (Nat.le_pow_clog (by norm_num : 1 < 2) n)
        let u₀ : BitString w := encodeFin w ⟨idx.1, hlt⟩
        have hjof : jOf u₀ = idx := by
          simp only [jOf, u₀, decodeFin_encodeFin, idx.2, ↓reduceDIte]
        refine ⟨ket u₀, norm_ket u₀, ?_⟩
        rw [hacc, Finset.sum_eq_single u₀]
        · simp only [ket_apply, ↓reduceIte, norm_one, one_pow, one_mul, hjof, idx, hj₀]
          norm_num
        · intro u _ hu; simp [ket, hu]
        · simp
      · intro x hx ψ _
        have hall : ∀ p : Fin (1 * n), x p = false := by
          intro p
          by_contra h
          have hpt : x p = true := Bool.eq_true_of_not_eq_false h
          have htrue : blockComp (andFun 1) (orFun n) x = true := by
            simp only [blockComp_apply, andFun_apply, orFun_apply, decide_eq_true_eq]
            have hp0 : (finProdFinEquiv.symm p).1 = 0 := Subsingleton.elim _ 0
            have h1 : 1 ≤ weight (fun j : Fin n => x (finProdFinEquiv (0, j))) := by
              have hmem : (finProdFinEquiv.symm p).2 ∈
                  Finset.univ.filter (fun j : Fin n => x (finProdFinEquiv (0, j)) = true) := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [← hp0, Equiv.apply_symm_apply]; exact hpt
              exact Finset.card_pos.mpr ⟨_, hmem⟩
            have hfull : (Finset.univ.filter fun i : Fin 1 =>
                decide (1 ≤ weight (fun j : Fin n => x (finProdFinEquiv (i, j)))) = true) =
                  Finset.univ := by
              ext i; simp [Subsingleton.elim i 0, h1]
            rw [weight, hfull, Finset.card_univ, Fintype.card_fin]
          rw [htrue] at hx; exact Bool.false_ne_true hx.symm
        rw [hacc]
        have h0 : ∑ u : BitString w, ‖ψ.ofLp u‖ ^ 2 * (if x (jOf u) = true then (1 : ℝ) else 0) =
          0 :=
          Finset.sum_eq_zero fun u _ => by simp [hall (jOf u)]
        rw [h0]; norm_num
    exact qmaQueryComplexity_le P hcomp
  refine ⟨hupper, ?_⟩
  intro C hC
  -- Pick `n = 2 ^ k` large enough that `k + 1 < C * 2^(k/3)` (e.g., since `2^(k/3) ≥ (k/3)^2 / 2`).
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ((k + 1 : ℕ) : ℝ) < C * (2 : ℝ) ^ ((k : ℝ) / 3) := by
    let K : ℕ := ⌈(36 : ℝ) / C⌉₊ + 10
    refine ⟨3 * K, by omega, ?_⟩
    have hK_ge : 36 / C ≤ (K : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈36 / C⌉₊ ≤ K))
    have hpow : ((K : ℝ) ^ 2) / 2 ≤ (2 : ℝ) ^ K := by
      have h1 : (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ K := by
        have hnat : K ^ 2 ≤ 2 ^ K := by
          have : ∀ r : ℕ, 4 ≤ r → r ^ 2 ≤ 2 ^ r := by
            intro r hr
            induction r with
            | zero => omega
            | succ r ih =>
              rcases Nat.lt_or_ge r 4 with hlt | hge
              · interval_cases r <;> omega
              · have h1 := ih hge
                have h2 : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by
                  calc (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) := by ring
                    _ ≤ r ^ 2 + r ^ 2 := by nlinarith
                    _ = 2 * r ^ 2 := by ring
                calc (r + 1) ^ 2 ≤ 2 * r ^ 2 := h2
                  _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 h1
                  _ = 2 ^ (r + 1) := by rw [pow_succ, mul_comm]
          exact this K (by omega)
        exact_mod_cast hnat
      linarith [sq_nonneg (K : ℝ)]
    have hCK : 36 ≤ C * (K : ℝ) := by
      have := mul_le_mul_of_nonneg_left hK_ge hC.le
      rwa [mul_div_cancel₀ _ hC.ne'] at this
    have h3K : ((3 * K + 1 : ℕ) : ℝ) < C * (2 : ℝ) ^ (((3 * K : ℕ) : ℝ) / 3) := by
      have hdiv : ((3 * K : ℕ) : ℝ) / 3 = (K : ℝ) := by push_cast; ring
      rw [hdiv, Real.rpow_natCast]
      have hK10 : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 10 ≤ K)
      push_cast; nlinarith
    exact h3K
  obtain ⟨k, hk, hlt⟩ := hex
  refine ⟨2 ^ k, Nat.one_le_pow k 2 (by norm_num), ?_⟩
  have hle : (qmaQueryComplexity (blockComp (andFun 1) (orFun (2 ^ k))) : ℝ) ≤
    ((k + 1 : ℕ) : ℝ) := by
    have h1 := hupper (n := 2 ^ k) (Nat.one_le_pow k 2 (by norm_num))
    rw [Nat.clog_pow 2 k (by norm_num)] at h1
    exact_mod_cast h1
  have hpow : ((1 : ℝ) * ((2 ^ k : ℕ) : ℝ)) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ ((k : ℝ) / 3) := by
    rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hpow]; linarith

/-- Sharp `n ≤ m²` repair of **Theorem 4.4, Part 1** (`t:qma-dt-lower-bounds`,
`qma-dt-batch-ver.tex:120`): there exist universal constants `C > 0` and `N₀ : ℕ` such that for
all `m, n ≥ 1` with `n ≤ m²` and `N₀ ≤ m * n`,
`C * (m * n)^{1/3} ≤ qmaQueryComplexity (AND_m ∘ OR_n^m)`.
In particular, `qmaQueryComplexity (AND_N ∘ OR_{N²}^N) = Ω(N)`. -/
theorem qma_dt_lower_bounds_andOr :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → n ≤ m ^ 2 → N₀ ≤ m * n →
        C * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤
          (qmaQueryComplexity (blockComp (andFun m) (orFun n)) : ℝ) := by
  obtain ⟨c_q, m₀, hc_q, hsmall⟩ := qma_dt_lb_small_error.2
  let M₀ : ℕ := max m₀ 16
  let N₀ : ℕ := (2 * M₀ + 4) ^ 3 + 48 ^ 3
  refine ⟨min (1 / 4) (c_q / 48), N₀, lt_min (by norm_num) (by positivity), ?_⟩
  intro m n hm hn hnm hmn
  have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by positivity
  let m' : ℕ := ⌊((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  have hm'_ge_M0 : M₀ ≤ m' := by
    have h1 : ((M₀ : ℝ)) ^ (3 : ℕ) ≤ (m : ℝ) * (n : ℝ) := by
      have hnat : M₀ ^ 3 ≤ m * n := by
        have hM3 : M₀ ^ 3 ≤ N₀ :=
          (Nat.pow_le_pow_left (by omega : M₀ ≤ 2 * M₀ + 4) 3).trans (Nat.le_add_right _ _)
        omega
      exact_mod_cast hnat
    have h2 : (M₀ : ℝ) ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
      simpa using this
    exact Nat.le_floor h2
  have hm'_le_m : m' ≤ m := by
    have h1 : (m : ℝ) * (n : ℝ) ≤ (m : ℝ) ^ (3 : ℕ) := by
      have hnat : m * n ≤ m ^ 3 := by nlinarith
      exact_mod_cast hnat
    have h2 : ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (m : ℝ) := by
      have := Real.rpow_le_rpow hmn_pos.le h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
      simpa using this
    have hm'_r : (m' : ℝ) ≤ (m : ℝ) := (Nat.floor_le (by positivity)).trans h2
    exact_mod_cast hm'_r
  let q : ℕ := m / m'
  have hq_pos : 1 ≤ q := Nat.div_pos hm'_le_m (by omega)
  have hmq_le : m' * q ≤ m := Nat.mul_div_le m m'
  have hmq_ge : m ≤ 2 * (m' * q) := by
    have hmod : m % m' < m' := Nat.mod_lt m (by omega)
    have hdiv : m' * q + m % m' = m := Nat.div_add_mod m m'
    have h1 : m' ≤ m' * q := Nat.le_mul_of_pos_right m' hq_pos
    linarith
  -- Literal bit restriction `φ : BitString (m' * (q * n)) → BitString (m * n)` embedding
  -- `AND_{m'} ∘ (AND_q ∘ OR_n^q)^{m'}` into `AND_m ∘ OR_n^m` (fixing unused blocks to `true`)!
  let φ : BitString (m' * (q * n)) → BitString (m * n) := fun x p =>
    let ij := finProdFinEquiv.symm p
    if h : ij.1.1 < m' * q then
      let ab := finProdFinEquiv.symm (⟨ij.1.1, h⟩ : Fin (m' * q))
      x (finProdFinEquiv (ab.1, finProdFinEquiv (ab.2, ij.2)))
    else true
  have hφ_lit : ∀ p : Fin (m * n),
      (∃ c : Bool, ∀ x, φ x p = c) ∨ (∃ r : Fin (m' * (q * n)), ∀ x, φ x p = x r) := by
    intro p; unfold φ; dsimp only; split_ifs with h
    · exact Or.inr ⟨_, fun _ => rfl⟩
    · exact Or.inl ⟨true, fun _ => rfl⟩
  have hφ_eq : ∀ x : BitString (m' * (q * n)),
      blockComp (andFun m) (orFun n) (φ x) =
        blockComp (andFun m') (blockComp (andFun q) (orFun n)) x := by
    intro x
    simp only [blockComp_apply, andFun_apply, orFun_apply]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have hall : ∀ (k : ℕ) (g : Fin k → Bool), k ≤ weight g ↔ ∀ i : Fin k, g i = true := by
      intro k g; constructor
      · intro hw i
        have hfull := Finset.eq_univ_of_card _ ((le_antisymm ((Finset.card_le_univ _).trans_eq
          (Fintype.card_fin k)) hw).trans (Fintype.card_fin k).symm)
        have := Finset.ext_iff.mp hfull i; simpa using this
      · intro h
        have hfull : (Finset.univ.filter fun i : Fin k => g i = true) = Finset.univ := by
          ext i; simp [h i]
        rw [weight, hfull, Finset.card_univ, Fintype.card_fin]
    rw [hall, hall]
    simp only [decide_eq_true_eq, hall]
    constructor
    · intro h a b
      let idx : Fin m :=
        ⟨(finProdFinEquiv (a, b)).1, lt_of_lt_of_le (finProdFinEquiv (a, b)).2 hmq_le⟩
      have hidx := h idx
      have hlt : idx.1 < m' * q := (finProdFinEquiv (a, b)).2
      have hrew : ∀ j : Fin n, φ x (finProdFinEquiv (idx, j)) =
          x (finProdFinEquiv (a, finProdFinEquiv (b, j))) := fun j => by
        simp only [φ, Equiv.symm_apply_apply, hlt, ↓reduceDIte]
        have hfin : (⟨idx.1, hlt⟩ : Fin (m' * q)) = finProdFinEquiv (a, b) := by ext; rfl
        rw [hfin, Equiv.symm_apply_apply]
      simpa [hrew] using hidx
    · intro h i
      by_cases hlt : i.1 < m' * q
      · let ab := finProdFinEquiv.symm (⟨i.1, hlt⟩ : Fin (m' * q))
        have hrew : ∀ j : Fin n, φ x (finProdFinEquiv (i, j)) =
            x (finProdFinEquiv (ab.1, finProdFinEquiv (ab.2, j))) := fun j => by
          simp only [φ, Equiv.symm_apply_apply, hlt, ↓reduceDIte]; rfl
        simpa [hrew] using h ab.1 ab.2
      · have hrew : ∀ j : Fin n, φ x (finProdFinEquiv (i, j)) = true := fun j => by
          simp only [φ, Equiv.symm_apply_apply, hlt, ↓reduceDIte]
        have hw : weight (fun j : Fin n => φ x (finProdFinEquiv (i, j))) = n := by
          simp [weight, hrew]
        rw [hw]; exact hn
  -- Now lower-bound every `QMAQueryProtocol (m * n) w` computing `AND_m ∘ OR_n^m`!
  refine le_qmaQueryComplexity (Nat.mul_pos hm hn) fun {w} P hP => ?_
  have hm'_pos : 0 < m' * (q * n) := Nat.mul_pos (by omega) (Nat.mul_pos hq_pos hn)
  let P' := P.comapLiteral hm'_pos φ
  have hP'_comp : P'.Computes (blockComp (andFun m') (blockComp (andFun q) (orFun n))) (1 / 3)
    (1 / 3) := by
    constructor
    · intro x hx
      obtain ⟨ψ, hψ, hacc⟩ := hP.1 (φ x) (by rw [hφ_eq]; exact hx)
      exact ⟨ψ, hψ, by rw [QMAQueryProtocol.acceptProb_comapLiteral hm'_pos P φ hφ_lit]; exact hacc⟩
    · intro x hx ψ hψ
      rw [QMAQueryProtocol.acceptProb_comapLiteral hm'_pos P φ hφ_lit]
      exact hP.2 (φ x) (by rw [hφ_eq]; exact hx) ψ hψ
  have hP'_q : P'.queries = P.queries := P.queries_comapLiteral hm'_pos φ
  have hm'_r : (1 / 2 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (m' : ℝ) := by
    have hlt := Nat.lt_floor_add_one (((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ))
    have h2 : (2 : ℝ) ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) := by
      have : (M₀ : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_ge_M0
      have hfl := Nat.floor_le (show (0 : ℝ) ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) by positivity)
      have h16 : (16 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (le_max_right m₀ 16)
      linarith
    linarith
  by_cases hw : w ≤ m' - 3
  · -- Apply `qma_dt_lb_small_error.2` + `andOr_signApproxDegree_lower`!
    have hdeg := andOr_signApproxDegree_lower hq_pos hn
    have hqn_ge : ((m : ℝ) * (n : ℝ)) ^ (2 / 3 : ℝ) / 2 ≤ (q : ℝ) * (n : ℝ) := by
      have h1 : (m : ℝ) ≤ 2 * (m' : ℝ) * (q : ℝ) := by
        have : (m : ℝ) ≤ (2 * (m' * q) : ℕ) := by exact_mod_cast hmq_ge
        push_cast at this; linarith
      have h2 : (m' : ℝ) ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have h3 : (m : ℝ) * (n : ℝ) ≤
        2 * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) * ((q : ℝ) * (n : ℝ)) := by
        nlinarith [show (0 : ℝ) ≤ (q : ℝ) * (n : ℝ) by positivity]
      have hpow_split : ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (2 / 3 : ℝ) =
          (m : ℝ) * (n : ℝ) := by
        rw [← Real.rpow_add hmn_pos]; norm_num
      nlinarith [show (0 : ℝ) < ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) by positivity]
    have hsqrt_qn : (1 / 2 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤
        Real.sqrt ((q : ℝ) * (n : ℝ)) := by
      have hsq : ((1 / 2 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 ≤ (q : ℝ) * (n : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ)),
          ← Real.rpow_mul hmn_pos.le]
        norm_num; linarith [Real.rpow_nonneg hmn_pos.le (2 / 3 : ℝ)]
      exact (Real.sqrt_sq (show (0 : ℝ) ≤ (1 / 2 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) by
        positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hdeg_ge : (1 / 24 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤
        (signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) : ℝ) := by
      linarith
    have hdeg_ge2 : (2 : ℝ) ≤ (signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) : ℝ) := by
      have h48 : (48 : ℝ) ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) := by
        have h1 : (48 : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) * (n : ℝ) := by
          have hnat : 48 ^ 3 ≤ m * n := by simp only [N₀] at hmn; omega
          exact_mod_cast hnat
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
        simpa using h2
      linarith
    let d := signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) - 1
    have hd1 : 1 ≤ d := by
      have : 2 ≤ signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) := by
        exact_mod_cast hdeg_ge2
      omega
    have hd_lt : d < signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) := by omega
    have hq_lb := hsmall (le_trans (le_max_left m₀ 16) hm'_ge_M0) hd1 hw hd_lt P' hP'_comp
    rw [hP'_q] at hq_lb
    have hd_r : (1 / 48 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (d : ℝ) := by
      have hpos : 1 ≤ signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) := by omega
      simp only [d, Nat.cast_sub hpos, Nat.cast_one]
      linarith
    have hq_ge : (c_q / 48) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (P.queries : ℝ) := by
      have hrew : (c_q / 48) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) =
          c_q * ((1 / 48 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ)) := by ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left hd_r hc_q.le).trans hq_lb
    have hmin_le : min (1 / 4 : ℝ) (c_q / 48) ≤ c_q / 48 := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_right hmin_le
      (show 0 ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) by positivity)
    linarith [show (0 : ℝ) ≤ (w : ℝ) from Nat.cast_nonneg w]
  · push Not at hw
    have hw_ge : (m' : ℝ) - 3 ≤ (w : ℝ) := by
      have : m' - 2 ≤ w := by omega
      have hcast : ((m' - 2 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast this
      have hm'2 : 2 ≤ m' := by have := le_trans (le_max_right m₀ 16) hm'_ge_M0; omega
      rw [Nat.cast_sub hm'2] at hcast; push_cast at hcast; linarith
    have hm'_16 : (16 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (le_trans (le_max_right m₀ 16) hm'_ge_M0)
    have hw_X : (1 / 4 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (w : ℝ) := by linarith
    have hmin_le : min (1 / 4 : ℝ) (c_q / 48) ≤ 1 / 4 := min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_right hmin_le
      (show 0 ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) by positivity)
    linarith [show (0 : ℝ) ≤ (P.queries : ℝ) from Nat.cast_nonneg P.queries]

/-- Explicit balanced consequence of **Theorem 4.4, Part 1** (`qma-dt-batch-ver.tex:120`):
`qmaQueryComplexity (AND_N ∘ OR_{N²}^N) = Ω(N)`. -/
theorem qma_dt_lower_bounds_andOr_balanced :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ N : ℕ, N₀ ≤ N →
        C * (N : ℝ) ≤ (qmaQueryComplexity (blockComp (andFun N) (orFun (N ^ 2))) : ℝ) := by
  obtain ⟨C, N₀, hC, h⟩ := qma_dt_lower_bounds_andOr
  refine ⟨C, max N₀ 1, hC, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N * N ^ 2 := by
    have h1 : N ≤ N * N ^ 2 := Nat.le_mul_of_pos_right N (by positivity)
    exact le_trans (le_max_left _ _) (hN.trans h1)
  have hres := h hN1 (Nat.one_le_pow 2 N hN1) le_rfl hN0
  have hpow : ((N : ℝ) * ((N ^ 2 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) = (N : ℝ) := by
    rw [Nat.cast_pow, show (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ (3 : ℕ) by ring,
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  rwa [hpow] at hres

/-- **Theorem 4.4, Part 2** (`t:qma-dt-lower-bounds`, `qma-dt-batch-ver.tex:121`):
`QMA^dt(SURJ_{2^{b+1}, 2^b}) = Ω̃((2^{b+1})^{3/7})`.

Proved unconditionally under standard Lean axioms using `bkt_surj_apdeg_lower`
(Bun–Kothari–Thaler, *Theory of Computing* 2020). -/
theorem qma_dt_lower_bounds_surj :
    ∃ (C : ℝ) (p b₀ : ℕ), 0 < C ∧
      ∀ b : ℕ, b₀ ≤ b →
        C * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) ≤
          (qmaQueryComplexity (surjFun (2 ^ (b + 1)) b) : ℝ) := by
  obtain ⟨c_q, m₁, hc_q, hsmall⟩ := qma_dt_lb_small_error.2
  obtain ⟨C₀, p, b₁, hC₀, hb₁, hbkt⟩ := bkt_surj_apdeg_lower
  -- Choose `b₀` large enough so that `a := 3 * b / 7` and `b' := b - a` satisfy:
  -- `2^a ≥ max m₁ 16`, `b' ≥ b₁`, and `C₀ * (2^{b'+1})^{3/4} / (b')^p ≥ 2`!
  have hex_b0 : ∃ b₀ : ℕ, 1 ≤ b₀ ∧
      ∀ b : ℕ, b₀ ≤ b →
        max m₁ 16 ≤ 2 ^ (3 * b / 7) ∧
        b₁ ≤ b - 3 * b / 7 ∧
        (2 : ℝ) ≤ C₀ * ((2 : ℝ) ^ (b - 3 * b / 7 +
          1)) ^ (3 / 4 : ℝ) / ((b - 3 * b / 7 : ℕ) : ℝ) ^ p := by
    have hpow_poly : ∀ (q : ℕ) (A : ℝ), ∃ r₀ : ℕ, 1 ≤ r₀ ∧
        ∀ r : ℕ, r₀ ≤ r → A * ((r : ℝ) ^ q) ≤ (2 : ℝ) ^ ((3 : ℝ) / 4 * (r : ℝ)) := by
      intro q A
      -- `2^{(3/4) r} = ((2^{3/4})^r)` grows faster than any polynomial `A * r^q`:
      -- use `(2^{3/4} - 1)^m * C(r, m) ≥ ...` via `Real.exp` (`exp(x) ≥ x^{q+1}/(q+1)!`)!
      have hlog : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) * Real.log 2 := by linarith [Real.log_two_gt_d9]
      let B : ℝ := max A 1 * ((Nat.factorial (q + 1) : ℝ) * (2 : ℝ) ^ (q + 1)) + 1
      refine ⟨⌈B⌉₊ + 2, by omega, fun r hr => ?_⟩
      have hr_ge : B ≤ (r : ℝ) := le_trans (Nat.le_ceil B) (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ r))
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) / 2 by positivity) (q + 2)
      have hterm : ((r : ℝ) / 2) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) ≤ Real.exp ((r : ℝ) / 2) :=
        (Finset.single_le_sum (fun _ _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans hexp
      have hexp_le : Real.exp ((r : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 / 4 : ℝ) * (r : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h1 : A * (r : ℝ) ^ q ≤ ((r : ℝ) / 2) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) := by
        rw [div_pow, div_div, le_div_iff₀ (by positivity)]
        have hA_le : A ≤ max A 1 := le_max_left _ _
        have hB1 : max A 1 * ((Nat.factorial (q + 1) : ℝ) * (2 : ℝ) ^ (q + 1)) ≤ (r : ℝ) := by
          have : max A 1 * ((Nat.factorial (q + 1) : ℝ) * (2 : ℝ) ^ (q + 1)) ≤ B := by
            simp only [B]; linarith
          linarith
        calc A * (r : ℝ) ^ q * ((2 : ℝ) ^ (q + 1) * (Nat.factorial (q + 1) : ℝ))
            ≤ max A 1 * ((Nat.factorial (q + 1) : ℝ) * (2 : ℝ) ^ (q + 1)) * (r : ℝ) ^ q := by
              have : A * (r : ℝ) ^ q * ((2 : ℝ) ^ (q + 1) * (Nat.factorial (q + 1) : ℝ)) =
                  A * ((Nat.factorial (q + 1) : ℝ) * (2 : ℝ) ^ (q + 1)) * (r : ℝ) ^ q := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hA_le (by positivity)) (by positivity)
          _ ≤ (r : ℝ) * (r : ℝ) ^ q := mul_le_mul_of_nonneg_right hB1 (by positivity)
          _ = (r : ℝ) ^ (q + 1) := by rw [pow_succ, mul_comm]
      exact (h1.trans hterm).trans hexp_le
    obtain ⟨r₀, hr₀, hgr⟩ := hpow_poly p (2 / C₀)
    refine ⟨max (3 * (max m₁ 16) + 7) (max (3 * b₁ + 7) (3 * r₀ + 7)), by omega, fun b hb => ?_⟩
    have ha_ge : max m₁ 16 ≤ 3 * b / 7 := by
      have : 3 * (max m₁ 16) + 7 ≤ b := le_trans (le_max_left _ _) hb; omega
    have hb'_ge1 : b₁ ≤ b - 3 * b / 7 := by
      have : 3 * b₁ + 7 ≤ b := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb); omega
    have hb'_ger : r₀ ≤ b - 3 * b / 7 := by
      have : 3 * r₀ + 7 ≤ b := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb); omega
    refine ⟨le_trans ha_ge (Nat.le_of_lt (Nat.lt_two_pow_self)), hb'_ge1, ?_⟩
    set r := b - 3 * b / 7
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have h1 := hgr r hb'_ger
    have h2 : (2 : ℝ) ^ ((3 / 4 : ℝ) * (r : ℝ)) ≤ ((2 : ℝ) ^ (r + 1)) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have h3 : (2 / C₀) * (r : ℝ) ^ p ≤ ((2 : ℝ) ^ (r + 1)) ^ (3 / 4 : ℝ) := h1.trans h2
    rw [le_div_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left h3 hC₀.le
    rw [← mul_assoc, mul_div_cancel₀ _ hC₀.ne'] at h4
    linarith
  obtain ⟨b₀, hb₀, hb₀_spec⟩ := hex_b0
  refine ⟨min (1 / 8) (c_q * C₀ / 4), p, max b₀ 14, lt_min (by norm_num) (by positivity), ?_⟩
  intro b hb
  have hb_b0 : b₀ ≤ b := le_trans (le_max_left _ _) hb
  have hb14 : 14 ≤ b := le_trans (le_max_right _ _) hb
  obtain ⟨hm_ge, hb'_ge, hdeg2⟩ := hb₀_spec b hb_b0
  set a : ℕ := 3 * b / 7
  set b' : ℕ := b - a
  have hab : a + b' = b := by omega
  have hN_eq : 2 ^ a * 2 ^ (b' + 1) = 2 ^ (b + 1) := by rw [← pow_add]; congr 1; omega
  -- Literal bit-restriction `φ` combining `disjointRangeEmbed a b' (2^(b'+1))` with `hN_eq` and
  -- `hab`!
  let φ : BitString (2 ^ a * (2 ^ (b' + 1) * b')) → BitString (2 ^ (b + 1) * b) := fun x q =>
    let ij := finProdFinEquiv.symm q
    disjointRangeEmbed a b' (2 ^ (b' + 1)) x
      (finProdFinEquiv (Fin.cast hN_eq.symm ij.1, Fin.cast hab.symm ij.2))
  have hφ_lit : ∀ q : Fin (2 ^ (b + 1) * b),
      (∃ c : Bool, ∀ x, φ x q = c) ∨
        (∃ r : Fin (2 ^ a * (2 ^ (b' + 1) * b')), ∀ x, φ x q = x r) := by
    intro q; exact disjointRangeEmbed_is_literal a b' (2 ^ (b' + 1)) _
  have hφ_eq : ∀ x : BitString (2 ^ a * (2 ^ (b' + 1) * b')),
      surjFun (2 ^ (b + 1)) b (φ x) =
        blockComp (andFun (2 ^ a)) (surjFun (2 ^ (b' + 1)) b') x := by
    intro x
    rw [← surjFun_disjointRangeEmbed a b' (2 ^ (b' + 1)) x]
    rw [Bool.eq_iff_iff, surjFun_eq_true_iff, surjFun_eq_true_iff]
    have hdec : ∀ (i : Fin (2 ^ a * 2 ^ (b' + 1))),
        (decodeTuple (2 ^ (b + 1)) b (φ x) (Fin.cast hN_eq i)).1 =
        (decodeTuple (2 ^ a * 2 ^ (b' + 1)) (a + b') (disjointRangeEmbed a b' (2 ^ (b' +
          1)) x) i).1 := by
      intro i
      simp only [decodeTuple_apply, decodeFin_val_eq_sum, φ]
      refine Fintype.sum_equiv (Fin.castOrderIso hab).symm.toEquiv _ _ fun j => ?_
      simp
    constructor
    · intro h r
      obtain ⟨i, hi⟩ := h (Fin.cast (congrArg (2 ^ ·) hab) r)
      refine ⟨Fin.cast hN_eq.symm i, Fin.ext ?_⟩
      have h2 := hdec (Fin.cast hN_eq.symm i)
      rw [show Fin.cast hN_eq (Fin.cast hN_eq.symm i) = i by ext; rfl] at h2
      rw [← h2, hi]; rfl
    · intro h r
      obtain ⟨i, hi⟩ := h (Fin.cast (congrArg (2 ^ ·) hab.symm) r)
      refine ⟨Fin.cast hN_eq i, Fin.ext ?_⟩
      rw [hdec i, hi]; rfl
  refine le_qmaQueryComplexity (Nat.mul_pos (by positivity) (by omega)) fun {w} P hP => ?_
  have hdom_pos : 0 < 2 ^ a * (2 ^ (b' + 1) * b') :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) (by omega))
  let P' := P.comapLiteral hdom_pos φ
  have hP'_comp : P'.Computes (blockComp (andFun (2 ^ a)) (surjFun (2 ^ (b' +
    1)) b')) (1 / 3) (1 / 3) := by
    constructor
    · intro x hx
      obtain ⟨ψ, hψ, hacc⟩ := hP.1 (φ x) (by rw [hφ_eq]; exact hx)
      exact ⟨ψ, hψ, by
        rw [QMAQueryProtocol.acceptProb_comapLiteral hdom_pos P φ hφ_lit]; exact hacc⟩
    · intro x hx ψ hψ
      rw [QMAQueryProtocol.acceptProb_comapLiteral hdom_pos P φ hφ_lit]
      exact hP.2 (φ x) (by rw [hφ_eq]; exact hx) ψ hψ
  -- Compare `2^a` and `(2^{b'+1})^{3/4}` with `(2^{b+1})^{3/7}`!
  have h2a_ge : (1 / 4 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) ≤ (2 : ℝ) ^ a := by
    have hexp : (3 / 7 : ℝ) * ((b : ℝ) + 1) - 2 ≤ (a : ℝ) := by
      have hnat : 3 * b ≤ 7 * a + 6 := by omega
      have hcast : (3 : ℝ) * (b : ℝ) ≤ 7 * (a : ℝ) + 6 := by exact_mod_cast hnat
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [Real.rpow_sub (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
      mul_comm (3 / 7 : ℝ), Real.rpow_mul (by norm_num),
      show (b : ℝ) + 1 = ((b + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast] at hpow
    linarith
  have h2b'_ge : (1 / 2 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) ≤
      ((2 : ℝ) ^ (b' + 1)) ^ (3 / 4 : ℝ) := by
    have hexp : (3 / 7 : ℝ) * ((b : ℝ) + 1) ≤ (3 / 4 : ℝ) * ((b' : ℝ) + 1) := by
      have hnat : 4 * b ≤ 7 * b' := by omega
      have hcast : (4 : ℝ) * (b : ℝ) ≤ 7 * (b' : ℝ) := by exact_mod_cast hnat
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [mul_comm (3 / 7 : ℝ), Real.rpow_mul (by norm_num), mul_comm (3 / 4 : ℝ),
      Real.rpow_mul (by norm_num),
      show (b : ℝ) + 1 = ((b + 1 : ℕ) : ℝ) by push_cast; ring,
      show (b' : ℝ) + 1 = ((b' + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast] at hpow
    have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) := by positivity
    linarith
  have hbp_le : ((b' : ℝ) ^ p) ≤ ((b : ℝ) ^ p) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : b' ≤ b)) p
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr (by omega)) p
  have hb'_pos : (0 : ℝ) < (b' : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr (by omega)) p
  by_cases hw : w ≤ 2 ^ a - 3
  · have hdeg := hbkt b' hb'_ge
    let d := signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') - 1
    have hd1 : 1 ≤ d := by
      have : (2 : ℝ) ≤ (signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') : ℝ) :=
        hdeg2.trans hdeg
      have : 2 ≤ signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') := by exact_mod_cast this
      omega
    have hd_lt : d < signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') := by omega
    have hq_lb := hsmall (le_trans (le_max_left m₁ 16) hm_ge) hd1 hw hd_lt P' hP'_comp
    have hd_half : (signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') : ℝ) / 2 ≤ (d : ℝ) := by
      have hpos : 1 ≤ signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') := by omega
      simp only [d, Nat.cast_sub hpos, Nat.cast_one]
      have : (2 : ℝ) ≤ (signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') : ℝ) :=
        hdeg2.trans hdeg
      linarith
    -- Clean `hd_r`: `(c_q * C₀ / 4) * ... ≤ P.queries`!
    have hd_r : (C₀ / 4) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) ≤ (d : ℝ) := by
      have h1 : C₀ * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ)) / ((b : ℝ) ^ p) ≤
          (signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') : ℝ) :=
        (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left h2b'_ge hC₀.le) hb'_pos hbp_le).trans hdeg
      have h2 : (C₀ / 4) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) =
          (C₀ * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ)) / ((b : ℝ) ^ p)) / 2 := by ring
      linarith
    have hq_ge := (mul_le_mul_of_nonneg_left hd_r hc_q.le).trans hq_lb
    have hmin_le : min (1 / 8 : ℝ) (c_q * C₀ / 4) ≤ c_q * C₀ / 4 := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_right hmin_le
      (show 0 ≤ ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) by positivity)
    have hP'q : (P'.queries : ℝ) = (P.queries : ℝ) := by
      rw [P.queries_comapLiteral hdom_pos φ]
    rw [hP'q] at hq_ge
    have hrew : (c_q * C₀ / 4) * (((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / (b : ℝ) ^ p) =
        c_q * ((C₀ / 4) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / (b : ℝ) ^ p) := by ring
    rw [hrew] at h1
    have hq_final : min (1 / 8 : ℝ) (c_q * C₀ / 4) *
        ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / (b : ℝ) ^ p ≤ (P.queries : ℝ) := by
      rw [mul_div_assoc]
      exact h1.trans hq_ge
    linarith [show (0 : ℝ) ≤ (w : ℝ) from Nat.cast_nonneg w]
  · push Not at hw
    have h2a16 : (16 : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast (le_trans (le_max_right m₁ 16) hm_ge)
    have hw_ge : (1 / 8 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) ≤ (w : ℝ) := by
      have : 2 ^ a - 2 ≤ w := by omega
      have hcast : ((2 ^ a - 2 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast this
      have h2ge : 2 ≤ 2 ^ a := by have := le_trans (le_max_right m₁ 16) hm_ge; omega
      rw [Nat.cast_sub h2ge, Nat.cast_pow, Nat.cast_ofNat] at hcast
      linarith
    have hbp1 : (1 : ℝ) ≤ (b : ℝ) ^ p := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
    have hdiv_le : ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) ≤
      ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) :=
      div_le_self (by positivity) hbp1
    have hmin_le : min (1 / 8 : ℝ) (c_q * C₀ / 4) ≤ 1 / 8 := min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_right hmin_le
      (show 0 ≤ ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) by positivity)
    have h2 : (1 / 8 : ℝ) * (((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p)) ≤
        (1 / 8 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    rw [mul_div_assoc]
    linarith [show (0 : ℝ) ≤ (P.queries : ℝ) from Nat.cast_nonneg P.queries]

/-- **Theorem 4.4, Part 3** (`t:qma-dt-lower-bounds`, `qma-dt-batch-ver.tex:122`):
for every integer `k ≥ 2`, `QMA^dt(kED_{2^b, 2^b}) = Ω̃((2^b)^{(3k-1)/(7k-1)})`.

Proved unconditionally under standard Lean axioms using `mtz_kED_apdeg_lower`
(Mande–Thaler–Zhu, *TQC 2020*). -/
theorem qma_dt_lower_bounds_kED {k : ℕ} (hk : 2 ≤ k) :
    ∃ (C : ℝ) (p b₀ : ℕ), 0 < C ∧
      ∀ b : ℕ, b₀ ≤ b →
        C * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p) ≤
          (qmaQueryComplexity (kEDFun k (2 ^ b) b) : ℝ) := by
  obtain ⟨c_q, m₁, hc_q, hsmall⟩ := qma_dt_lb_small_error.2
  obtain ⟨C₀, p, b₁, hC₀, hb₁, hmtz⟩ := mtz_kED_apdeg_lower k hk
  have hex_b0 : ∃ b₀ : ℕ, 1 ≤ b₀ ∧
      ∀ b : ℕ, b₀ ≤ b →
        max m₁ 16 ≤ 2 ^ (((3 * k - 1) * b) / (7 * k - 1)) ∧
        b₁ ≤ b - ((3 * k - 1) * b) / (7 * k - 1) ∧
        (2 : ℝ) ≤ C₀ * ((2 : ℝ) ^ (b - ((3 * k - 1) * b) / (7 * k - 1))) ^
            (3 / 4 - 1 / (4 * (k : ℝ))) /
          ((b - ((3 * k - 1) * b) / (7 * k - 1) : ℕ) : ℝ) ^ p := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hexp_pos : (1 / 2 : ℝ) ≤ 3 / 4 - 1 / (4 * (k : ℝ)) := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have : 1 / (4 * (k : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hpow_poly : ∀ (q : ℕ) (A : ℝ), ∃ r₀ : ℕ, 1 ≤ r₀ ∧
        ∀ r : ℕ, r₀ ≤ r → A * ((r : ℝ) ^ q) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ)) := by
      intro q A
      have hlog : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 := by linarith [Real.log_two_gt_d9]
      let B : ℝ := max A 1 * ((Nat.factorial (q + 1) : ℝ) * (4 : ℝ) ^ (q + 1)) + 1
      refine ⟨⌈B⌉₊ + 2, by omega, fun r hr => ?_⟩
      have hr_ge : B ≤ (r : ℝ) := le_trans (Nat.le_ceil B) (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ r))
      have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) / 4 by positivity) (q + 2)
      have hterm : ((r : ℝ) / 4) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) ≤ Real.exp ((r : ℝ) / 4) :=
        (Finset.single_le_sum (fun _ _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans hexp
      have hexp_le : Real.exp ((r : ℝ) / 4) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h1 : A * (r : ℝ) ^ q ≤ ((r : ℝ) / 4) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) := by
        rw [div_pow, div_div, le_div_iff₀ (by positivity)]
        have hA_le : A ≤ max A 1 := le_max_left _ _
        have hB1 : max A 1 * ((Nat.factorial (q + 1) : ℝ) * (4 : ℝ) ^ (q + 1)) ≤ (r : ℝ) := by
          have : max A 1 * ((Nat.factorial (q + 1) : ℝ) * (4 : ℝ) ^ (q + 1)) ≤ B := by
            simp only [B]; linarith
          linarith
        calc A * (r : ℝ) ^ q * ((4 : ℝ) ^ (q + 1) * (Nat.factorial (q + 1) : ℝ))
            ≤ max A 1 * ((Nat.factorial (q + 1) : ℝ) * (4 : ℝ) ^ (q + 1)) * (r : ℝ) ^ q := by
              have : A * (r : ℝ) ^ q * ((4 : ℝ) ^ (q + 1) * (Nat.factorial (q + 1) : ℝ)) =
                  A * ((Nat.factorial (q + 1) : ℝ) * (4 : ℝ) ^ (q + 1)) * (r : ℝ) ^ q := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hA_le (by positivity)) (by positivity)
          _ ≤ (r : ℝ) * (r : ℝ) ^ q := mul_le_mul_of_nonneg_right hB1 (by positivity)
          _ = (r : ℝ) ^ (q + 1) := by rw [pow_succ, mul_comm]
      exact (h1.trans hterm).trans hexp_le
    obtain ⟨r₀, hr₀, hgr⟩ := hpow_poly p (2 / C₀)
    refine ⟨max (3 * (max m₁ 16) + 7 * k) (max (3 * b₁ + 7 * k) (3 * r₀ + 7 * k)), by omega,
      fun b hb => ?_⟩
    have hden : 7 * k - 1 ≤ 3 * (3 * k - 1) := by omega
    have hnum : 4 * k ≤ 7 * k - 1 := by omega
    have ha_ge : max m₁ 16 ≤ ((3 * k - 1) * b) / (7 * k - 1) := by
      have h1 : 3 * (max m₁ 16) + 7 * k ≤ b := le_trans (le_max_left _ _) hb
      have h2 : (max m₁ 16) * (7 * k - 1) ≤ (3 * k - 1) * b := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h2
    have hb'_ge1 : b₁ ≤ b - ((3 * k - 1) * b) / (7 * k - 1) := by
      have h1 : 3 * b₁ + 7 * k ≤ b := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
      have hsub_k : 4 * k + (3 * k - 1) = 7 * k - 1 := by omega
      have hkb : 4 * k * b + (3 * k - 1) * b = (7 * k - 1) * b := by rw [← add_mul, hsub_k]
      have h2 : (7 * k - 1) * (((3 * k - 1) * b) / (7 * k - 1)) ≤ (3 * k - 1) * b :=
        Nat.mul_div_le _ _
      have h3 : 4 * k * b ≤ (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := by
        rw [Nat.mul_sub]; omega
      have h7_le : 7 * k - 1 ≤ 12 * k := by omega
      have hmul1 : (7 * k - 1) * b₁ ≤
          (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := by
        calc (7 * k - 1) * b₁ ≤ 12 * k * b₁ := Nat.mul_le_mul_right _ h7_le
          _ = 4 * k * (3 * b₁) := by ring
          _ ≤ 4 * k * b := Nat.mul_le_mul_left _ (by omega)
          _ ≤ (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := h3
      exact Nat.le_of_mul_le_mul_left hmul1 (by omega)
    have hb'_ger : r₀ ≤ b - ((3 * k - 1) * b) / (7 * k - 1) := by
      have h1 : 3 * r₀ + 7 * k ≤ b := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)
      have hsub_k : 4 * k + (3 * k - 1) = 7 * k - 1 := by omega
      have hkb : 4 * k * b + (3 * k - 1) * b = (7 * k - 1) * b := by rw [← add_mul, hsub_k]
      have h2 : (7 * k - 1) * (((3 * k - 1) * b) / (7 * k - 1)) ≤ (3 * k - 1) * b :=
        Nat.mul_div_le _ _
      have h3 : 4 * k * b ≤ (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := by
        rw [Nat.mul_sub]; omega
      have h7_le : 7 * k - 1 ≤ 12 * k := by omega
      have hmul1 : (7 * k - 1) * r₀ ≤
          (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := by
        calc (7 * k - 1) * r₀ ≤ 12 * k * r₀ := Nat.mul_le_mul_right _ h7_le
          _ = 4 * k * (3 * r₀) := by ring
          _ ≤ 4 * k * b := Nat.mul_le_mul_left _ (by omega)
          _ ≤ (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := h3
      exact Nat.le_of_mul_le_mul_left hmul1 (by omega)
    refine ⟨le_trans ha_ge (Nat.le_of_lt (Nat.lt_two_pow_self)), hb'_ge1, ?_⟩
    set r := b - ((3 * k - 1) * b) / (7 * k - 1)
    have h1 := hgr r hb'_ger
    have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ)) ≤ ((2 : ℝ) ^ r) ^ (3 / 4 - 1 / (4 * (k : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (r : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hexp_pos (Nat.cast_nonneg r))
    have h3 : (2 / C₀) * (r : ℝ) ^ p ≤ ((2 : ℝ) ^ r) ^ (3 / 4 - 1 / (4 * (k : ℝ))) := h1.trans h2
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) p)]
    have h4 := mul_le_mul_of_nonneg_left h3 hC₀.le
    rw [← mul_assoc, mul_div_cancel₀ _ hC₀.ne'] at h4
    linarith
  obtain ⟨b₀, hb₀, hb₀_spec⟩ := hex_b0
  refine ⟨min (1 / 4) (c_q * C₀ / 4), p, max b₀ 14, lt_min (by norm_num) (by positivity), ?_⟩
  intro b hb
  have hb_b0 : b₀ ≤ b := le_trans (le_max_left _ _) hb
  have hb14 : 14 ≤ b := le_trans (le_max_right _ _) hb
  obtain ⟨hm_ge, hb'_ge, hdeg2⟩ := hb₀_spec b hb_b0
  set a : ℕ := ((3 * k - 1) * b) / (7 * k - 1)
  set b' : ℕ := b - a
  have hab : a + b' = b := by
    have : a ≤ b := Nat.div_le_of_le_mul (Nat.mul_le_mul_right b (by omega : 3 * k - 1 ≤ 7 * k - 1))
    omega
  have hN_eq : 2 ^ a * 2 ^ b' = 2 ^ b := by rw [← pow_add, hab]
  let φ : BitString (2 ^ a * (2 ^ b' * b')) → BitString (2 ^ b * b) := fun x q =>
    let ij := finProdFinEquiv.symm q
    disjointRangeEmbed a b' (2 ^ b') x
      (finProdFinEquiv (Fin.cast hN_eq.symm ij.1, Fin.cast hab.symm ij.2))
  have hφ_lit : ∀ q : Fin (2 ^ b * b),
      (∃ c : Bool, ∀ x, φ x q = c) ∨ (∃ r : Fin (2 ^ a * (2 ^ b' * b')), ∀ x, φ x q = x r) :=
    fun q => disjointRangeEmbed_is_literal a b' (2 ^ b') _
  have hφ_eq : ∀ x : BitString (2 ^ a * (2 ^ b' * b')),
      kEDFun k (2 ^ b) b (φ x) = blockComp (andFun (2 ^ a)) (kEDFun k (2 ^ b') b') x := by
    intro x
    rw [← kEDFun_disjointRangeEmbed k a b' (2 ^ b') x]
    rw [Bool.eq_iff_iff, kEDFun_eq_true_iff, kEDFun_eq_true_iff]
    have hdec : ∀ (i : Fin (2 ^ a * 2 ^ b')),
        (decodeTuple (2 ^ b) b (φ x) (Fin.cast hN_eq i)).1 =
        (decodeTuple (2 ^ a * 2 ^ b') (a + b') (disjointRangeEmbed a b' (2 ^ b') x) i).1 := by
      intro i
      simp only [decodeTuple_apply, decodeFin_val_eq_sum, φ]
      refine Fintype.sum_equiv (Fin.castOrderIso hab).symm.toEquiv _ _ fun j => ?_
      simp
    have hcard_eq : ∀ r : Fin (2 ^ (a + b')),
        #{i : Fin (2 ^ b) | decodeTuple (2 ^ b) b (φ x) i = Fin.cast (congrArg (2 ^ ·) hab) r} =
        #{i : Fin (2 ^ a * 2 ^ b') |
          decodeTuple (2 ^ a * 2 ^ b') (a + b') (disjointRangeEmbed a b' (2 ^ b') x) i = r} := by
      intro r
      refine Finset.card_bij (fun i _ => Fin.cast hN_eq.symm i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩)
        (fun i₁ _ i₂ _ h => by simpa using congrArg (Fin.cast hN_eq) h)
        (fun i hi => ⟨Fin.cast hN_eq i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩,
          by simp⟩)
      · have h1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
        have h2 := hdec (Fin.cast hN_eq.symm i)
        rw [show Fin.cast hN_eq (Fin.cast hN_eq.symm i) = i by ext; rfl] at h2
        rw [← h2, h1]; rfl
      · have h1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
        rw [hdec i, h1]; rfl
    constructor
    · intro h r
      rw [← hcard_eq r]; exact h _
    · intro h r
      have h' := h (Fin.cast (congrArg (2 ^ ·) hab.symm) r)
      rw [← hcard_eq] at h'
      convert h' using 2; ext; rfl
  refine le_qmaQueryComplexity (Nat.mul_pos (by positivity) (by omega)) fun {w} P hP => ?_
  have hdom_pos : 0 < 2 ^ a * (2 ^ b' * b') :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) (by omega))
  let P' := P.comapLiteral hdom_pos φ
  have hP'_comp : P'.Computes (blockComp (andFun (2 ^ a)) (kEDFun k (2 ^ b') b')) (1 / 3) (1 / 3)
    := by
    constructor
    · intro x hx
      obtain ⟨ψ, hψ, hacc⟩ := hP.1 (φ x) (by rw [hφ_eq]; exact hx)
      exact ⟨ψ, hψ, by
        rw [QMAQueryProtocol.acceptProb_comapLiteral hdom_pos P φ hφ_lit]; exact hacc⟩
    · intro x hx ψ hψ
      rw [QMAQueryProtocol.acceptProb_comapLiteral hdom_pos P φ hφ_lit]
      exact hP.2 (φ x) (by rw [hφ_eq]; exact hx) ψ hψ
  have h2a_ge : (1 / 2 : ℝ) * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) ≤
    (2 : ℝ) ^ a := by
    have hexp : (3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1) * (b : ℝ) - 1 ≤ (a : ℝ) := by
      have hdiv : (7 * k - 1) * a + ((3 * k - 1) * b) % (7 * k - 1) = (3 * k - 1) * b :=
        Nat.div_add_mod ((3 * k - 1) * b) (7 * k - 1)
      have hmod := Nat.mod_lt ((3 * k - 1) * b) (show 0 < 7 * k - 1 by omega)
      have hnat : (3 * k - 1) * b ≤ (7 * k - 1) * a + (7 * k - 1) := by omega
      have hcast : ((3 * (k : ℝ) - 1) * (b : ℝ)) ≤
        (7 * (k : ℝ) - 1) * (a : ℝ) + (7 * (k : ℝ) - 1) := by
        have hc : (((3 * k - 1) * b : ℕ) : ℝ) ≤ (((7 * k - 1) * a + (7 * k - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)] at hc
        push_cast at hc; linarith
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ (by linarith)]
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [Real.rpow_sub (by norm_num), Real.rpow_one,
      mul_comm ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)),
      Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast] at hpow
    linarith
  have h2b'_ge : ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) ≤
      ((2 : ℝ) ^ b') ^ (3 / 4 - 1 / (4 * (k : ℝ))) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hden_pos : (0 : ℝ) < 7 * (k : ℝ) - 1 := by linarith
    have hk_pos : (0 : ℝ) < k := by positivity
    have hexp : (3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1) * (b : ℝ) ≤
        (3 / 4 - 1 / (4 * (k : ℝ))) * (b' : ℝ) := by
      have hsub_k : 4 * k + (3 * k - 1) = 7 * k - 1 := by omega
      have hkb : 4 * k * b + (3 * k - 1) * b = (7 * k - 1) * b := by rw [← add_mul, hsub_k]
      have hmul : (7 * k - 1) * a ≤ (3 * k - 1) * b := Nat.mul_div_le _ _
      have hnat : 4 * k * b ≤ (7 * k - 1) * b' := by
        have : (7 * k - 1) * b' = (7 * k - 1) * b - (7 * k - 1) * a := by rw [Nat.mul_sub]
        omega
      have hcast : 4 * (k : ℝ) * (b : ℝ) ≤ (7 * (k : ℝ) - 1) * (b' : ℝ) := by
        have hc : ((4 * k * b : ℕ) : ℝ) ≤ (((7 * k - 1) * b' : ℕ) : ℝ) := by exact_mod_cast hnat
        simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ 7 * k by omega), Nat.cast_ofNat,
          Nat.cast_one] at hc
        linarith
      have hfrac : 3 / 4 - 1 / (4 * (k : ℝ)) = (3 * (k : ℝ) - 1) / (4 * (k : ℝ)) := by
        field_simp [hk_pos.ne']
      rw [hfrac, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (by positivity)]
      have h3k : 0 ≤ 3 * (k : ℝ) - 1 := by linarith
      nlinarith only [hcast, h3k]
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rwa [mul_comm ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)), Real.rpow_mul (by norm_num),
      mul_comm (3 / 4 - 1 / (4 * (k : ℝ))), Real.rpow_mul (by norm_num),
      Real.rpow_natCast, Real.rpow_natCast] at hpow
  have hbp_le : ((b' : ℝ) ^ p) ≤ ((b : ℝ) ^ p) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le b a) p
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr (by omega)) p
  have hb'_pos : (0 : ℝ) < (b' : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr (by omega)) p
  by_cases hw : w ≤ 2 ^ a - 3
  · have hdeg := hmtz b' hb'_ge
    let d := signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') - 1
    have hd1 : 1 ≤ d := by
      have : (2 : ℝ) ≤ (signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') : ℝ) := hdeg2.trans hdeg
      have : 2 ≤ signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') := by exact_mod_cast this
      omega
    have hd_lt : d < signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') := by omega
    have hq_lb := hsmall (le_trans (le_max_left m₁ 16) hm_ge) hd1 hw hd_lt P' hP'_comp
    have hd_r : (C₀ / 2) * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p) ≤
      (d : ℝ) := by
      have hpos : 1 ≤ signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') := by omega
      have hhalf : (signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') : ℝ) / 2 ≤ (d : ℝ) := by
        simp only [d, Nat.cast_sub hpos, Nat.cast_one]
        have : (2 : ℝ) ≤ (signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') : ℝ) := hdeg2.trans hdeg
        linarith
      have h1 : C₀ * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p) ≤
          (signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') : ℝ) :=
        (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left h2b'_ge hC₀.le) hb'_pos hbp_le).trans hdeg
      have h2 : (C₀ / 2) * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p) =
          (C₀ * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p)) / 2 := by
            ring
      linarith
    have hq_ge := (mul_le_mul_of_nonneg_left hd_r hc_q.le).trans hq_lb
    have hmin_le : min (1 / 4 : ℝ) (c_q * C₀ / 4) ≤ c_q * C₀ / 2 :=
      (min_le_right _ _).trans (by linarith [mul_pos hc_q hC₀])
    have h1 := mul_le_mul_of_nonneg_right hmin_le
      (show 0 ≤ ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) -
        1)) / ((b : ℝ) ^ p) by positivity)
    have hP'q : (P'.queries : ℝ) = (P.queries : ℝ) := by
      rw [P.queries_comapLiteral hdom_pos φ]
    rw [hP'q] at hq_ge
    have hrew : (c_q * C₀ / 2) *
        (((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / (b : ℝ) ^ p) =
        c_q * ((C₀ / 2) *
          ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / (b : ℝ) ^ p) := by ring
    rw [hrew] at h1
    have hq_final : min (1 / 4 : ℝ) (c_q * C₀ / 4) *
        ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / (b : ℝ) ^ p ≤
          (P.queries : ℝ) := by
      rw [mul_div_assoc]
      exact h1.trans hq_ge
    linarith [show (0 : ℝ) ≤ (w : ℝ) from Nat.cast_nonneg w]
  · push Not at hw
    have h2a16 : (16 : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast (le_trans (le_max_right m₁ 16) hm_ge)
    have hw_ge : (1 / 4 : ℝ) * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) ≤
      (w : ℝ) := by
      have : 2 ^ a - 2 ≤ w := by omega
      have hcast : ((2 ^ a - 2 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast this
      have h2ge : 2 ≤ 2 ^ a := by have := le_trans (le_max_right m₁ 16) hm_ge; omega
      rw [Nat.cast_sub h2ge, Nat.cast_pow, Nat.cast_ofNat] at hcast
      linarith
    have hbp1 : (1 : ℝ) ≤ (b : ℝ) ^ p := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
    have hdiv_le : ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p) ≤
        ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) :=
      div_le_self (by positivity) hbp1
    have hmin_le : min (1 / 4 : ℝ) (c_q * C₀ / 4) ≤ 1 / 4 := min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_right hmin_le
      (show 0 ≤ ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) -
        1)) / ((b : ℝ) ^ p) by positivity)
    have h2 : (1 / 4 : ℝ) *
        (((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p)) ≤
        (1 / 4 : ℝ) * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    rw [mul_div_assoc]
    linarith [show (0 : ℝ) ≤ (P.queries : ℝ) from Nat.cast_nonneg P.queries]

end Papers.arxiv_2607_08888
