module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19505.Defs
public import Papers.arxiv_2608_19505.MaxAntichainTM
public import Papers.arxiv_2608_19505.Branch1DP
public import Papers.arxiv_2608_19505.Branch2DP
public import Papers.arxiv_2608_19505.ProfileDecoding
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2608_19505.ChainPartition
import Papers.arxiv_2608_19505.StateCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Algorithm and Theorem 1: Counting Linear Extensions in $O^*(1.89^n)$ Time

This module combines Branch 1 (`countBranch1`, order-ideal dynamic program) and Branch 2
(`countBranch2`, first-upper-element pattern enumeration and deadline dynamic program) at the
threshold $\alpha = 99/500 = 0.198$ (`main.tex`, Section 5) to establish Theorem 1 (`thm:main`):
for every finite $n$-element poset $P$, its number of linear extensions $e(P)$ is deterministically
computable on a multi-tape Turing machine in time $O^*(1.89^n)$, breaking the $2^n$ barrier.

## Main definitions

* `useBranch1`: polynomial-time threshold test deciding $k \ge \frac{99}{500} n$, where
  $k = n - \mathrm{width}(P)$.
* `countLinearExtensions`: the complete deterministic exact linear-extension counting algorithm.

## Main results

* `countLinearExtensions_eq`: exact correctness `countLinearExtensions P = P.numLinearExtensions`.
* `countLinearExtensions_ofEquiv`: correctness for any finite poset `(V, ≤)` enumerated by
  `e : Fin n ≃ V`.
* `countLinearExtensions_computableInTimeO`: **Theorem 1 (`thm:main`)** in $O^*(1.89^n)$ form:
  $\exists e,\ \mathrm{ComputableInTimeO}\ e(P)\ (1.89^n \cdot (n + 1)^e)$.
* `countLinearExtensions_computableInExpTime`: **Theorem 1 (`thm:main`)** in
  `Cslib.Complexity.ComputableInExpTime` form with exponent $\log_2(1.89) < 1$.
* `real_logb_189_lt_one`, `exists_expTime_lt_one`: strict $2^n$-barrier breakthrough.
* `witness_branch1_and_branch2`: non-degenerate concrete 6-element witnesses exercising both
  branches, nontrivial upper/lower cores, and multiple distinct consistent patterns.
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

section MainAlgorithm

/-! ## Complete algorithm and exact correctness -/

/-- Branch selector at threshold $\alpha = 99/500$: returns `true` iff
$500 (n - \mathrm{width}(P)) \ge 99 n$, choosing the order-ideal DP (Branch 1) over the
deadline DP (Branch 2). -/
def useBranch1 (P : FinitePoset) : Bool :=
  decide (99 * P.n ≤ 500 * (P.n - (maxAntichainList P).length))

/-- Semantic characterization of `useBranch1`. -/
theorem useBranch1_iff (P : FinitePoset) :
    useBranch1 P = true ↔ 99 * P.n ≤ 500 * P.coreSize := by
  unfold useBranch1
  rw [decide_eq_true_eq, length_maxAntichainList P, P.coreSize_eq]

/-- Complete deterministic exact algorithm for counting linear extensions (`main.tex`, §5). -/
def countLinearExtensions (P : FinitePoset) : ℕ :=
  if useBranch1 P then countBranch1 P else countBranch2 P

/-- **Exact correctness of `countLinearExtensions`:** computes `P.numLinearExtensions` for every
finite poset `P`. -/
theorem countLinearExtensions_eq (P : FinitePoset) :
    countLinearExtensions P = P.numLinearExtensions := by
  unfold countLinearExtensions
  split_ifs
  · exact countBranch1_eq P
  · exact countBranch2_eq P

/-- **Exact correctness on arbitrary enumerated finite posets:** for any `e : Fin n ≃ V`,
`countLinearExtensions (FinitePoset.ofEquiv e) = numLinearExtensionsOf V`. -/
theorem countLinearExtensions_ofEquiv {V : Type*} {n : ℕ} [PartialOrder V] [DecidableLT V]
    (e : Fin n ≃ V) :
    countLinearExtensions (FinitePoset.ofEquiv e) = numLinearExtensionsOf V :=
  (countLinearExtensions_eq _).trans (FinitePoset.numLinearExtensions_ofEquiv e)

/-- Polynomial-time certificate for the branch selector `useBranch1`. -/
theorem useBranch1_polyTime :
    ComputableInPolyTime useBranch1 encFinitePoset encBool := by
  unfold useBranch1
  have hr : ComputableInPolyTime (fun P : FinitePoset => (maxAntichainList P).length)
      encFinitePoset encUnary :=
    (ComputableInPolyTime.length_list encNat).comp maxAntichainList_computableInPolyTime
  have hk : ComputableInPolyTime (fun P : FinitePoset => P.n - (maxAntichainList P).length)
      encFinitePoset encUnary :=
    ComputableInPolyTime.unary_sub' n_computableInPolyTime hr
  have hlhs : ComputableInPolyTime (fun P : FinitePoset => 99 * P.n)
      encFinitePoset encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 99) n_computableInPolyTime
  have hrhs : ComputableInPolyTime
      (fun P : FinitePoset => 500 * (P.n - (maxAntichainList P).length))
      encFinitePoset encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 500) hk
  exact ComputableInPolyTime.unary_le' hlhs hrhs

/-! ## Theorem 1 (`thm:main`): $O^*(1.89^n)$ deterministic multi-tape TM complexity -/

private theorem countLinearExtensions_inO_real :
    ∃ (t S : FinitePoset → ℕ) (c e : ℕ),
      ComputableInO FinitePoset.numLinearExtensions encFinitePoset encNat t S ∧
      ∀ P : FinitePoset,
        (t P : ℝ) ≤ c * (((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e) := by
  obtain ⟨Tc, Sc, hTc, hSc, hCondO⟩ := useBranch1_polyTime.exists_computableInO
  obtain ⟨cc, dc, hTcLe⟩ := hTc.exists_le
  obtain ⟨D1, hB1O⟩ := countBranch1_inO
  obtain ⟨D2, hB2O⟩ := countBranch2_inO
  have hIte := ComputableInO.ite hCondO hB1O hB2O
  have hAlg : ComputableInO FinitePoset.numLinearExtensions encFinitePoset encNat
      (fun P => Tc P + if useBranch1 P then (numOrderIdeals P.Elem + 1) * (P.n + 1) ^ D1
        else (branch2StateBound P + 1) * (P.n + 1) ^ D2)
      (fun P => Sc P + if useBranch1 P then (numOrderIdeals P.Elem + 1) * (P.n + 1) ^ D1
        else (branch2StateBound P + 1) * (P.n + 1) ^ D2) :=
    hIte.of_enc_eq fun P => congrArg encNat (countLinearExtensions_eq P).symm
  let e := max (2 * dc) (max D1 (D2 + 1))
  let c := cc * 3 ^ dc + 4
  refine ⟨_, _, c, e, hAlg, fun P => ?_⟩
  have h189ge1 : (1 : ℝ) ≤ ((189 : ℝ) / 100) ^ P.n := one_le_pow₀ (by norm_num)
  have hNge1 : (1 : ℝ) ≤ (P.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) P.n]
  have hEncLen : (encFinitePoset P).length + 1 ≤ 3 * (P.n + 1) ^ 2 := by
    rw [length_encFinitePoset]; nlinarith
  have hTcBound : (Tc P : ℝ) ≤
      (cc * 3 ^ dc : ℕ) * (((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e) := by
    have hnat : Tc P ≤ cc * 3 ^ dc * (P.n + 1) ^ e := by
      have hpow : ((encFinitePoset P).length + 1) ^ dc ≤ 3 ^ dc * (P.n + 1) ^ (2 * dc) := by
        calc ((encFinitePoset P).length + 1) ^ dc
            ≤ (3 * (P.n + 1) ^ 2) ^ dc := Nat.pow_le_pow_left hEncLen dc
          _ = 3 ^ dc * ((P.n + 1) ^ 2) ^ dc := mul_pow _ _ _
          _ = 3 ^ dc * (P.n + 1) ^ (2 * dc) := by rw [← pow_mul]
      have hpowE : (P.n + 1) ^ (2 * dc) ≤ (P.n + 1) ^ e :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      calc Tc P ≤ cc * ((encFinitePoset P).length + 1) ^ dc := hTcLe P
        _ ≤ cc * (3 ^ dc * (P.n + 1) ^ (2 * dc)) := Nat.mul_le_mul_left _ hpow
        _ ≤ cc * (3 ^ dc * (P.n + 1) ^ e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpowE)
        _ = cc * 3 ^ dc * (P.n + 1) ^ e := by ring
    have hreal : (Tc P : ℝ) ≤ (cc * 3 ^ dc : ℕ) * ((P.n : ℝ) + 1) ^ e := by
      exact_mod_cast hnat
    have hmul : ((P.n : ℝ) + 1) ^ e ≤ ((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e :=
      le_mul_of_one_le_left (by positivity) h189ge1
    exact hreal.trans (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _))
  have hBranchBound :
      ((if useBranch1 P then (numOrderIdeals P.Elem + 1) * (P.n + 1) ^ D1
        else (branch2StateBound P + 1) * (P.n + 1) ^ D2 : ℕ) : ℝ) ≤
      4 * (((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e) := by
    by_cases hcond : useBranch1 P = true
    · rw [ite_eq_left hcond]
      have hk : 99 * P.n ≤ 500 * P.coreSize := (useBranch1_iff P).mp hcond
      have hId : (numOrderIdeals P.Elem : ℝ) ≤ ((189 : ℝ) / 100) ^ P.n := by
        have h1 := numOrderIdeals_le_pow_three_fourths (V := P.Elem)
        rw [P.card_elem, ← P.width_eq, ← P.coreSize_eq] at h1
        exact h1.trans (branch1_bound_le hk)
      have hpow : ((P.n : ℝ) + 1) ^ D1 ≤ ((P.n : ℝ) + 1) ^ e :=
        pow_le_pow_right₀ hNge1 ((le_max_left D1 (D2 + 1)).trans (le_max_right _ _))
      push_cast
      calc ((numOrderIdeals P.Elem : ℝ) + 1) * ((P.n : ℝ) + 1) ^ D1
          ≤ (((189 : ℝ) / 100) ^ P.n + ((189 : ℝ) / 100) ^ P.n) * ((P.n : ℝ) + 1) ^ e :=
            mul_le_mul (add_le_add hId h189ge1) hpow (by positivity) (by positivity)
        _ = 2 * (((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e) := by ring
        _ ≤ 4 * (((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e) := by
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ ((189 : ℝ) / 100) ^ P.n by positivity)
              (show (0 : ℝ) ≤ ((P.n : ℝ) + 1) ^ e by positivity)]
    · rw [ite_eq_right hcond]
      have hk : 500 * P.coreSize < 99 * P.n := by
        have hnot := mt (useBranch1_iff P).mpr hcond
        omega
      have hkHalf : 2 * P.coreSize < P.n := by omega
      have hsb : branch2StateBound P = (P.n + 1) * (2 ^ P.coreSize * P.n.choose P.coreSize) := by
        rw [branch2StateBound_eq, ite_eq_left hkHalf]
      rw [hsb]
      have h2b : (2 : ℝ) ^ P.coreSize * (P.n.choose P.coreSize : ℝ) ≤ ((189 : ℝ) / 100) ^ P.n :=
        branch2_bound_le hk
      have hpow : ((P.n : ℝ) + 1) ^ (D2 + 1) ≤ ((P.n : ℝ) + 1) ^ e :=
        pow_le_pow_right₀ hNge1 ((le_max_right D1 (D2 + 1)).trans (le_max_right _ _))
      have hS1 : (((P.n + 1) * (2 ^ P.coreSize * P.n.choose P.coreSize) + 1 : ℕ) : ℝ) ≤
          2 * (((P.n : ℝ) + 1) * ((189 : ℝ) / 100) ^ P.n) := by
        push_cast
        have h1 : ((P.n : ℝ) + 1) * ((2 : ℝ) ^ P.coreSize * (P.n.choose P.coreSize : ℝ)) ≤
            ((P.n : ℝ) + 1) * ((189 : ℝ) / 100) ^ P.n :=
          mul_le_mul_of_nonneg_left h2b (by positivity)
        have h2 : (1 : ℝ) ≤ ((P.n : ℝ) + 1) * ((189 : ℝ) / 100) ^ P.n :=
          one_le_mul_of_one_le_of_one_le hNge1 h189ge1
        linarith
      calc (((P.n + 1) * (2 ^ P.coreSize * P.n.choose P.coreSize) + 1) * (P.n + 1) ^ D2 : ℕ)
          = (((P.n + 1) * (2 ^ P.coreSize * P.n.choose P.coreSize) + 1 : ℕ) : ℝ) *
              ((P.n : ℝ) + 1) ^ D2 := by push_cast; ring
        _ ≤ (2 * (((P.n : ℝ) + 1) * ((189 : ℝ) / 100) ^ P.n)) * ((P.n : ℝ) + 1) ^ D2 :=
            mul_le_mul_of_nonneg_right hS1 (by positivity)
        _ = 2 * (((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ (D2 + 1)) := by
            rw [pow_succ]; ring
        _ ≤ 2 * (((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow (by positivity)) (by norm_num)
        _ ≤ 4 * (((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e) := by
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ ((189 : ℝ) / 100) ^ P.n by positivity)
              (show (0 : ℝ) ≤ ((P.n : ℝ) + 1) ^ e by positivity)]
  rw [Nat.cast_add]
  calc (Tc P : ℝ) + _
      ≤ (cc * 3 ^ dc : ℕ) * (((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e) +
          4 * (((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e) :=
        add_le_add hTcBound hBranchBound
    _ = (c : ℝ) * (((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e) := by
        dsimp only [c]; push_cast; ring

/-- **Theorem 1 (`thm:main`, `main.tex`, lines 64–66):** for every $n$-element poset $P$, the
number of linear extensions $e(P)$ is deterministically computable on a multi-tape Turing machine
in time $O^*(1.89^n) = O(1.89^n \cdot (n + 1)^e)$. -/
theorem countLinearExtensions_computableInTimeO :
    ∃ e : ℕ, Cslib.Complexity.ComputableInTimeO
      FinitePoset.numLinearExtensions encFinitePoset encNat
      (fun P => ((189 : ℝ) / 100) ^ P.n * ((P.n : ℝ) + 1) ^ e) := by
  obtain ⟨t, S, c, e, hO, hbound⟩ := countLinearExtensions_inO_real
  refine ⟨e, (Cslib.Complexity.ComputableInTimeO.of_computableInO hO hbound).mono c
    (fun _ => le_add_of_nonneg_right c.cast_nonneg) (fun _ => by positivity)⟩

/-- Strict barrier inequality: $\log_2(1.89) < 1$. -/
theorem real_logb_189_lt_one : Real.logb 2 ((189 : ℝ) / 100) < 1 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

/-- **Theorem 1 (`thm:main`) in `ComputableInExpTime` form:** `FinitePoset.numLinearExtensions`
is deterministically computable in time $2^{\log_2(1.89) \cdot n} \cdot \mathrm{poly}(|P|)$ on
a multi-tape Turing machine. -/
theorem countLinearExtensions_computableInExpTime :
    Cslib.Complexity.ComputableInExpTime
      FinitePoset.numLinearExtensions encFinitePoset encNat
      FinitePoset.n (Real.logb 2 ((189 : ℝ) / 100)) := by
  obtain ⟨t, S, c, e, hO, hbound⟩ := countLinearExtensions_inO_real
  refine Cslib.Complexity.ComputableInExpTime.of_computableInO hO c e fun P => ?_
  have hbase : (2 : ℝ) ^ (Real.logb 2 ((189 : ℝ) / 100) * (P.n : ℝ)) =
      ((189 : ℝ) / 100) ^ P.n := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_natCast]
  have hlen : ((P.n : ℝ) + 1) ^ e ≤ (((encFinitePoset P).length : ℝ) + 1) ^ e := by
    have hn : (P.n : ℝ) ≤ ((encFinitePoset P).length : ℝ) :=
      Nat.cast_le.mpr (n_le_length_encFinitePoset P)
    exact pow_le_pow_left₀ (by positivity) (by linarith) e
  rw [hbase]
  exact (hbound P).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen (by positivity)) (Nat.cast_nonneg _))

/-- Breaking the $2^n$ barrier (`main.tex`, abstract & Theorem 1): there exists $\delta < 1$
such that exact linear-extension counting lies in $\mathrm{ComputableInExpTime}(n, \delta)$. -/
theorem exists_expTime_lt_one :
    ∃ δ : ℝ, δ < 1 ∧
      Cslib.Complexity.ComputableInExpTime
        FinitePoset.numLinearExtensions encFinitePoset encNat FinitePoset.n δ :=
  ⟨Real.logb 2 ((189 : ℝ) / 100), real_logb_189_lt_one, countLinearExtensions_computableInExpTime⟩

end MainAlgorithm

/-! ## Non-degenerate concrete witnesses (non-vacuity) -/

section ConcreteWitnesses

/-- Concrete 6-element poset $P_6$ with maximum antichain $B = \{0, 1, 2\}$ (width $r = 3$,
core $X = \{3, 4, 5\}$ of size $k = 3$), lower core $X^- = \{3\}$, upper core $X^+ = \{4, 5\}$,
$3 < 0, 1 < 4, 5$, and $2$ isolated. Exercises Branch 1 (`useBranch1 P₆ = true`) and admits two
distinct consistent first-upper-element patterns. -/
private def witnessPosetB1 : FinitePoset where
  n := 6
  lt := fun p =>
    (p.1.val == 3 && (p.2.val == 0 || p.2.val == 1 || p.2.val == 4 || p.2.val == 5)) ||
    ((p.1.val == 0 || p.1.val == 1) && (p.2.val == 4 || p.2.val == 5))
  irrefl := by decide
  trans := by decide

/-- Concrete 6-element poset $Q_6$ with maximum antichain $B = \{0, 1, 2, 3, 4\}$ (width $r = 5$,
core $X = \{5\}$ of size $k = 1$) and strict relations $0 < 5$, $1 < 5$. Satisfies
$500 k = 500 < 594 = 99 n$ and therefore directly exercises Branch 2 (`useBranch1 Q₆ = false`). -/
private def witnessPosetB2 : FinitePoset where
  n := 6
  lt := fun p => (p.1.val == 0 || p.1.val == 1) && p.2.val == 5
  irrefl := by decide
  trans := by decide

private theorem width_le_of_chainColor {V : Type*} [Fintype V] [PartialOrder V] {r : ℕ}
    (f : V → Fin r)
    (hf : ∀ c : Fin r, IsChain (· ≤ ·) (f ⁻¹' {c})) : posetWidth V ≤ r := by
  classical
  obtain ⟨A, hA, hcard⟩ := exists_max_antichain V
  rw [← hcard]
  have hinj : Set.InjOn f (A : Set V) := by
    intro x hx y hy hxy
    by_contra hne
    rcases hf (f x) (show x ∈ f ⁻¹' {f x} from rfl)
        (show y ∈ f ⁻¹' {f x} from hxy.symm) hne with hle | hle
    · exact hA hx hy hne hle
    · exact hA hy hx (Ne.symm hne) hle
  calc A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
    _ = r := Fintype.card_fin r

private def b1Elem (k : Fin 6) : witnessPosetB1.Elem := ⟨k⟩

private def b2Elem (k : Fin 6) : witnessPosetB2.Elem := ⟨k⟩

private theorem b1Elem_inj : Function.Injective b1Elem :=
  fun _ _ h => congrArg FinitePoset.Elem.val h

private theorem b2Elem_inj : Function.Injective b2Elem :=
  fun _ _ h => congrArg FinitePoset.Elem.val h

private theorem witnessPosetB1_width : witnessPosetB1.width = 3 := by
  rw [witnessPosetB1.width_eq]
  apply le_antisymm
  · refine width_le_of_chainColor
      (fun x => match x.val.val with
        | 3 | 0 | 4 => (0 : Fin 3)
        | 1 | 5 => 1
        | _ => 2)
      (fun c x hx y hy _ => ?_)
    have hxc : (match x.val.val with | 3 | 0 | 4 => (0 : Fin 3) | 1 | 5 => 1 | _ => 2) = c := hx
    have hyc : (match y.val.val with | 3 | 0 | 4 => (0 : Fin 3) | 1 | 5 => 1 | _ => 2) = c := hy
    have hEq := hxc.trans hyc.symm
    clear hx hy hxc hyc
    rcases x with ⟨⟨xi, hxi⟩⟩
    rcases y with ⟨⟨yi, hyi⟩⟩
    change xi < 6 at hxi; change yi < 6 at hyi
    dsimp only at hEq ⊢
    rw [FinitePoset.elem_le_iff, FinitePoset.elem_le_iff]
    interval_cases xi <;> interval_cases yi <;> simp [witnessPosetB1] at hEq ⊢
  · let A : Finset witnessPosetB1.Elem := ({0, 1, 2} : Finset (Fin 6)).image b1Elem
    have hA : IsAntichain (· ≤ ·) (A : Set witnessPosetB1.Elem) := by
      intro x hx y hy hne hle
      simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hx hy
      obtain ⟨a, rfl | rfl | rfl, rfl⟩ := hx <;> obtain ⟨b, rfl | rfl | rfl, rfl⟩ := hy <;>
        rw [FinitePoset.elem_le_iff] at hle <;> simp_all [witnessPosetB1, b1Elem]
    have hcard : A.card = 3 := by
      rw [Finset.card_image_of_injective _ b1Elem_inj]; decide
    exact hcard ▸ card_le_posetWidth_of_isAntichain hA

private theorem witnessPosetB2_width : witnessPosetB2.width = 5 := by
  rw [witnessPosetB2.width_eq]
  apply le_antisymm
  · refine width_le_of_chainColor
      (fun x => match x.val.val with
        | 0 | 5 => (0 : Fin 5)
        | 1 => 1
        | 2 => 2
        | 3 => 3
        | _ => 4)
      (fun c x hx y hy _ => ?_)
    have hxc : (match x.val.val with | 0 | 5 => (0 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4) =
      c := hx
    have hyc : (match y.val.val with | 0 | 5 => (0 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4) =
      c := hy
    have hEq := hxc.trans hyc.symm
    clear hx hy hxc hyc
    rcases x with ⟨⟨xi, hxi⟩⟩
    rcases y with ⟨⟨yi, hyi⟩⟩
    change xi < 6 at hxi; change yi < 6 at hyi
    dsimp only at hEq ⊢
    rw [FinitePoset.elem_le_iff, FinitePoset.elem_le_iff]
    interval_cases xi <;> interval_cases yi <;> simp [witnessPosetB2] at hEq ⊢
  · let A : Finset witnessPosetB2.Elem := ({0, 1, 2, 3, 4} : Finset (Fin 6)).image b2Elem
    have hA : IsAntichain (· ≤ ·) (A : Set witnessPosetB2.Elem) := by
      intro x hx y hy hne hle
      simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hx hy
      obtain ⟨a, rfl | rfl | rfl | rfl | rfl, rfl⟩ := hx <;>
        obtain ⟨b, rfl | rfl | rfl | rfl | rfl, rfl⟩ := hy <;>
        rw [FinitePoset.elem_le_iff] at hle <;> simp_all [witnessPosetB2, b2Elem]
    have hcard : A.card = 5 := by
      rw [Finset.card_image_of_injective _ b2Elem_inj]; decide
    exact hcard ▸ card_le_posetWidth_of_isAntichain hA

/-- **Joint non-degenerate non-vacuity witness:** exhibits two concrete 6-element posets
`P₁, P₂` with:
* `P₁` having width `3`, core size `3`, `useBranch1 P₁ = true` (Branch 1), a maximum antichain
  `B₁` with nontrivial lower and upper cores and two distinct consistent patterns `R₁ ≠ R₂`, and
  positive linear-extension count matching `countLinearExtensions P₁ = countBranch1 P₁ =
  countBranch2 P₁`;
* `P₂` having width `5`, core size `1`, `useBranch1 P₂ = false` (Branch 2), and positive
  linear-extension count matching `countLinearExtensions P₂ = countBranch1 P₂ =
  countBranch2 P₂`. -/
theorem witness_branch1_and_branch2 :
    ∃ (P₁ P₂ : FinitePoset),
      P₁.n = 6 ∧ P₁.width = 3 ∧ P₁.coreSize = 3 ∧ useBranch1 P₁ = true ∧
      0 < P₁.numLinearExtensions ∧
      countLinearExtensions P₁ = P₁.numLinearExtensions ∧
      (∃ (B₁ : Finset P₁.Elem), IsAntichain (· ≤ ·) (B₁ : Set P₁.Elem) ∧
        B₁.card = P₁.width ∧
        ∃ (R₁ R₂ : Pattern B₁), R₁ ≠ R₂ ∧ R₁.IsConsistent B₁ ∧ R₂.IsConsistent B₁) ∧
      P₂.n = 6 ∧ P₂.width = 5 ∧ P₂.coreSize = 1 ∧ useBranch1 P₂ = false ∧
      0 < P₂.numLinearExtensions ∧
      countLinearExtensions P₂ = P₂.numLinearExtensions := by
  refine ⟨witnessPosetB1, witnessPosetB2, rfl, witnessPosetB1_width, ?_, ?_,
    witnessPosetB1.numLinearExtensions_pos, countLinearExtensions_eq witnessPosetB1, ?_,
    rfl, witnessPosetB2_width, ?_, ?_,
    witnessPosetB2.numLinearExtensions_pos, countLinearExtensions_eq witnessPosetB2⟩
  · rw [witnessPosetB1.coreSize_eq, witnessPosetB1_width]; rfl
  · rw [useBranch1_iff, witnessPosetB1.coreSize_eq, witnessPosetB1_width]; decide
  · let B₁ : Finset witnessPosetB1.Elem := ({0, 1, 2} : Finset (Fin 6)).image b1Elem
    have hB₁ : IsAntichain (· ≤ ·) (B₁ : Set witnessPosetB1.Elem) := by
      intro x hx y hy hne hle
      simp only [B₁, Finset.mem_coe, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hx hy
      obtain ⟨a, rfl | rfl | rfl, rfl⟩ := hx <;> obtain ⟨b, rfl | rfl | rfl, rfl⟩ := hy <;>
        rw [FinitePoset.elem_le_iff] at hle <;> simp_all [witnessPosetB1, b1Elem]
    have hBcard : B₁.card = witnessPosetB1.width := by
      rw [witnessPosetB1_width, Finset.card_image_of_injective _ b1Elem_inj]; decide
    have h4C : b1Elem 4 ∉ B₁ := by simp [B₁, b1Elem_inj.eq_iff]
    have h5C : b1Elem 5 ∉ B₁ := by simp [B₁, b1Elem_inj.eq_iff]
    have hAct : ∀ b ∈ activeAntichain B₁,
        b1Elem 4 ∈ upperCore B₁ b ∧ b1Elem 5 ∈ upperCore B₁ b := by
      intro b hb
      obtain ⟨hbB, x, hxU⟩ := mem_activeAntichain.mp hb
      have hxLt := (mem_upperCore.mp hxU).2
      simp only [B₁, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hbB
      obtain ⟨a, rfl | rfl | rfl, rfl⟩ := hbB
      · exact ⟨mem_upperCore.mpr ⟨h4C, by rw [FinitePoset.elem_lt_iff]; decide⟩,
          mem_upperCore.mpr ⟨h5C, by rw [FinitePoset.elem_lt_iff]; decide⟩⟩
      · exact ⟨mem_upperCore.mpr ⟨h4C, by rw [FinitePoset.elem_lt_iff]; decide⟩,
          mem_upperCore.mpr ⟨h5C, by rw [FinitePoset.elem_lt_iff]; decide⟩⟩
      · exfalso
        rw [FinitePoset.elem_lt_iff] at hxLt
        rcases x with ⟨⟨xi, hxi⟩⟩
        change xi < 6 at hxi
        interval_cases xi <;> simp [witnessPosetB1, b1Elem] at hxLt
    let R₁ : Pattern B₁ := ⟨fun _ _ => b1Elem 4, fun b hb => (hAct b hb).1⟩
    let R₂ : Pattern B₁ := ⟨fun _ _ => b1Elem 5, fun b hb => (hAct b hb).2⟩
    have h0Act : b1Elem 0 ∈ activeAntichain B₁ :=
      mem_activeAntichain.mpr ⟨by simp [B₁, b1Elem_inj.eq_iff], b1Elem 4,
        mem_upperCore.mpr ⟨h4C, by rw [FinitePoset.elem_lt_iff]; decide⟩⟩
    have hRne : R₁ ≠ R₂ := by
      intro hEq
      have h45 : R₁.choice (b1Elem 0) h0Act = R₂.choice (b1Elem 0) h0Act := by rw [hEq]
      have hval := congrArg (fun x : witnessPosetB1.Elem => x.val.val) h45
      simp [R₁, R₂, b1Elem] at hval
    have hCons₁ : R₁.IsConsistent B₁ := by
      rw [Pattern.isConsistent_iff]
      let rk : witnessPosetB1.Elem → ℕ := fun x =>
        match x.val.val with | 3 => 0 | 2 => 1 | 0 => 2 | 1 => 3 | 4 => 4 | _ => 5
      have hedge : ∀ u v : witnessPosetB1.Elem, patternEdge B₁ R₁ u v → rk u < rk v := by
        intro u v huv
        rw [patternEdge_iff] at huv
        rcases huv with hlt | ⟨b, hb, rfl, hvU, hvne⟩
        · rw [FinitePoset.elem_lt_iff] at hlt
          rcases u with ⟨⟨ui, hui⟩⟩; rcases v with ⟨⟨vi, hvi⟩⟩
          change ui < 6 at hui; change vi < 6 at hvi
          interval_cases ui <;> interval_cases vi <;> simp_all [witnessPosetB1, rk]
        · have hbB := (mem_activeAntichain.mp hb).1
          have hvLt := (mem_upperCore.mp hvU).2
          rw [FinitePoset.elem_lt_iff] at hvLt
          have hne4 : v.val.val ≠ 4 := fun h => hvne (FinitePoset.Elem.ext (Fin.ext h))
          simp only [B₁, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hbB
          rcases v with ⟨⟨vi, hvi⟩⟩; change vi < 6 at hvi
          obtain ⟨a, rfl | rfl | rfl, rfl⟩ := hbB <;> interval_cases vi <;>
            simp [witnessPosetB1, R₁, b1Elem, rk] at hvLt hne4 ⊢
      have htc : ∀ u v : witnessPosetB1.Elem, patternTC B₁ R₁ u v → rk u < rk v := by
        intro u v h
        rw [patternTC_iff] at h
        induction h with
        | single h1 => exact hedge _ _ h1
        | tail _ h2 ih => exact Nat.lt_trans ih (hedge _ _ h2)
      intro x hx
      exact Nat.lt_irrefl (rk x) (htc x x hx)
    have hCons₂ : R₂.IsConsistent B₁ := by
      rw [Pattern.isConsistent_iff]
      let rk : witnessPosetB1.Elem → ℕ := fun x =>
        match x.val.val with | 3 => 0 | 2 => 1 | 0 => 2 | 1 => 3 | 5 => 4 | _ => 5
      have hedge : ∀ u v : witnessPosetB1.Elem, patternEdge B₁ R₂ u v → rk u < rk v := by
        intro u v huv
        rw [patternEdge_iff] at huv
        rcases huv with hlt | ⟨b, hb, rfl, hvU, hvne⟩
        · rw [FinitePoset.elem_lt_iff] at hlt
          rcases u with ⟨⟨ui, hui⟩⟩; rcases v with ⟨⟨vi, hvi⟩⟩
          change ui < 6 at hui; change vi < 6 at hvi
          interval_cases ui <;> interval_cases vi <;> simp_all [witnessPosetB1, rk]
        · have hbB := (mem_activeAntichain.mp hb).1
          have hvLt := (mem_upperCore.mp hvU).2
          rw [FinitePoset.elem_lt_iff] at hvLt
          have hne5 : v.val.val ≠ 5 := fun h => hvne (FinitePoset.Elem.ext (Fin.ext h))
          simp only [B₁, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hbB
          rcases v with ⟨⟨vi, hvi⟩⟩; change vi < 6 at hvi
          obtain ⟨a, rfl | rfl | rfl, rfl⟩ := hbB <;> interval_cases vi <;>
            simp [witnessPosetB1, R₂, b1Elem, rk] at hvLt hne5 ⊢
      have htc : ∀ u v : witnessPosetB1.Elem, patternTC B₁ R₂ u v → rk u < rk v := by
        intro u v h
        rw [patternTC_iff] at h
        induction h with
        | single h1 => exact hedge _ _ h1
        | tail _ h2 ih => exact Nat.lt_trans ih (hedge _ _ h2)
      intro x hx
      exact Nat.lt_irrefl (rk x) (htc x x hx)
    exact ⟨B₁, hB₁, hBcard, R₁, R₂, hRne, hCons₁, hCons₂⟩
  · rw [witnessPosetB2.coreSize_eq, witnessPosetB2_width]; rfl
  · rw [Bool.eq_false_iff]
    intro h
    have hle := (useBranch1_iff witnessPosetB2).mp h
    rw [witnessPosetB2.coreSize_eq, witnessPosetB2_width] at hle
    norm_num [witnessPosetB2] at hle

end ConcreteWitnesses

end Papers.arxiv_2608_19505
