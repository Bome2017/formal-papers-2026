module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjan Cornelissen, Nikhil S. Mande, Nithish
   Raja, "Subcube Stifling", arXiv:2607.04850, https://arxiv.org/abs/2607.04850. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import Papers.arxiv_2607_04850.Defs

import CslibFrontier.Computability.QueryComplexity.Quantum.AmbainisAdversary
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic
import Papers.arxiv_2607_04850.DualAdversary
import Papers.arxiv_2607_04850.DualAdversaryCompose
import Papers.arxiv_2607_04850.SherstovComposition
import Papers.arxiv_2607_04850.SherstovRobust

/-!
# Quantum Query Complexity of `SW_k` and Approximate Degree Lifting (Theorems 2.8, 2.12, and 1.3)

This module formalizes Theorems 2.8, 2.12, and 1.3 (Section 3) of Arjan Cornelissen, Nikhil S.
Mande, and Nithish Raja, *Subcube Stifling* (`arXiv:2607.04850`):

## Main results

* `Papers.arxiv_2607_04850.approxDegree_le_two_mul_quantumQueries`: Theorem 2.8
  (`thm:polynomial_method`, Beals–Buhrman–Cleve–Mosca–de Wolf 2001, Theorem 4.8), recalled from
  `Cslib.Quantum.approxDegree_le_two_mul`.
* `Papers.arxiv_2607_04850.exists_quantum_algorithm_searchWithBoundedWildcards`: Theorem 2.12
  (`thm:cmprs`, upper bound): `SW_k` is computed with two-sided error `≤ 1 / 6` by an explicit
  `Cslib.Quantum.run` algorithm making `T ≤ 24 n / √k` queries.
* `Papers.arxiv_2607_04850.searchWithBoundedWildcards_quantum_lower_bound`: Theorem 2.12
  (`thm:cmprs`, lower bound): any bounded-error quantum query algorithm for `SW_k` makes
  `Ω(n / √k)` queries (via Ambainis's adversary method).
* `Papers.arxiv_2607_04850.sqrt_subcubeStiflingNumber_mul_approxDegree_le_compose`: **Main
  Theorem 1.3 (`thm: subcube stifling adeg lifting`)**: for all Boolean functions `f` and `g`,
  `√(μ(f)) · adeg(g) ≤ 955000 · adeg(f ∘ g)`.
* `Papers.arxiv_2607_04850.approxDegree_compose_le_of_robust`: Sherstov's composition upper
  bound `adeg(f ∘ g) = O(adeg(f) · adeg(g))`, completing tight composition
  `adeg(f ∘ g) = Θ(adeg(f) · adeg(g))` whenever `adeg(f) = O(√μ(f))`.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2607_04850

open Cslib Cslib.BitString Cslib.Quantum Cslib.QueryComplexity Finset

/-! ### Theorem 2.8: Polynomial method (Beals–Buhrman–Cleve–Mosca–de Wolf 2001) -/

/-- **Theorem 2.8 (`thm:polynomial_method`, Beals–Buhrman–Cleve–Mosca–de Wolf 2001, Theorem 4.8)**:
if a `T`-query quantum algorithm approximates `f` to error `ε`, then `adeg_ε(f) ≤ 2 T`. -/
theorem approxDegree_le_two_mul_quantumQueries {n : ℕ} {W : Type*} [Fintype W]
    {f : BooleanFunction n} {ε : ℝ≥0}
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) (ψ₀ : State n W) (T : ℕ)
    (S : Finset (Fin n × Bool × W))
    (h : ∀ x, |measureProb (run U ψ₀ x T) S - bitVal ℝ (f x)| ≤ ε) :
    approxDegree ε f ≤ 2 * T :=
  Cslib.Quantum.approxDegree_le_two_mul U ψ₀ T S h

/-! ### Combinatorial identities for the single-block wildcard dual adversary witness -/

private theorem sum_inv_sqrt_Icc_le (m : ℕ) :
    ∑ s ∈ Icc 1 m, (1 : ℝ) / √(s : ℝ) ≤ 2 * √(m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext s; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [hIcc, sum_insert hnot]
    have hstep : (1 : ℝ) / √((m + 1 : ℕ) : ℝ) ≤
        2 * (√((m + 1 : ℕ) : ℝ) - √(m : ℝ)) := by
      have hm1_pos : (0 : ℝ) < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hm_nn : (0 : ℝ) ≤ √(m : ℝ) := Real.sqrt_nonneg _
      have hsum_pos : (0 : ℝ) < √((m + 1 : ℕ) : ℝ) + √(m : ℝ) := by linarith
      have hdiff_mul : (√((m + 1 : ℕ) : ℝ) - √(m : ℝ)) * (√((m + 1 : ℕ) : ℝ) + √(m : ℝ)) = 1 := by
        have hsq1 : √((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
        have hsq2 : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        nlinarith
      have hle_sum : √((m + 1 : ℕ) : ℝ) + √(m : ℝ) ≤ 2 * √((m + 1 : ℕ) : ℝ) := by
        have hmono : √(m : ℝ) ≤ √((m + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
        linarith
      rw [div_le_iff₀ hm1_pos]
      nlinarith
    linarith

private theorem sum_range_choose_hockey (m d : ℕ) :
    ∑ t ∈ range m, t.choose d = m.choose (d + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private theorem choose_cross_identity {m d s : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m)
    (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    d * (m - d).choose (s - 1) * m.choose d = s * m.choose s * (m - s).choose (d - 1) := by
  by_cases hds : d + s ≤ m + 1
  · have hstep : ∀ {a b : ℕ}, 1 ≤ b → b ≤ a → b * a.choose b = a * (a - 1).choose (b - 1) := by
      intro a b hb1 hba
      have hpos : 0 < (b - 1).factorial * (a - b).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      have ha1 := Nat.choose_mul_factorial_mul_factorial hba
      have ha2 := Nat.choose_mul_factorial_mul_factorial (show b - 1 ≤ a - 1 by omega)
      rw [show (a - 1) - (b - 1) = a - b by omega] at ha2
      have hbf : b * (b - 1).factorial = b.factorial := by
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        simpa [Nat.add_sub_cancel] using (Nat.factorial_succ b').symm
      have haf : a * (a - 1).factorial = a.factorial := by
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        simpa [Nat.add_sub_cancel] using (Nat.factorial_succ a').symm
      calc b * a.choose b * ((b - 1).factorial * (a - b).factorial)
          = a.choose b * (b * (b - 1).factorial) * (a - b).factorial := by ring
        _ = a.choose b * b.factorial * (a - b).factorial := by rw [hbf]
        _ = a.factorial := ha1
        _ = a * (a - 1).factorial := haf.symm
        _ = a * ((a - 1).choose (b - 1) * (b - 1).factorial * (a - b).factorial) := by rw [ha2]
        _ = a * (a - 1).choose (b - 1) * ((b - 1).factorial * (a - b).factorial) := by ring
    have h1 : d * m.choose d = m * (m - 1).choose (d - 1) := hstep hd1 hdm
    have h2 : s * m.choose s = m * (m - 1).choose (s - 1) := hstep hs1 hsm
    have hmid : (m - 1).choose (d - 1) * (m - d).choose (s - 1) =
        (m - 1).choose (s - 1) * (m - s).choose (d - 1) := by
      have hfac_pos : 0 < (d - 1).factorial * (s - 1).factorial * (m + 1 - d - s).factorial :=
        Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
          (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hfac_pos
      have hL : (m - 1).choose (d - 1) * (m - d).choose (s - 1) *
          ((d - 1).factorial * (s - 1).factorial * (m + 1 - d - s).factorial) =
          (m - 1).factorial := by
        have hsub1 : (m - 1) - (d - 1) = m - d := by omega
        have hsub2 : (m - d) - (s - 1) = m + 1 - d - s := by omega
        have ha := Nat.choose_mul_factorial_mul_factorial (show d - 1 ≤ m - 1 by omega)
        have hb := Nat.choose_mul_factorial_mul_factorial (show s - 1 ≤ m - d by omega)
        rw [hsub1] at ha
        rw [hsub2] at hb
        calc (m - 1).choose (d - 1) * (m - d).choose (s - 1) *
              ((d - 1).factorial * (s - 1).factorial * (m + 1 - d - s).factorial)
            = (m - 1).choose (d - 1) * (d - 1).factorial *
                ((m - d).choose (s - 1) * (s - 1).factorial * (m + 1 - d - s).factorial) := by
              ring
          _ = (m - 1).choose (d - 1) * (d - 1).factorial * (m - d).factorial := by rw [hb]
          _ = (m - 1).factorial := ha
      have hR : (m - 1).choose (s - 1) * (m - s).choose (d - 1) *
          ((d - 1).factorial * (s - 1).factorial * (m + 1 - d - s).factorial) =
          (m - 1).factorial := by
        have hsub1 : (m - 1) - (s - 1) = m - s := by omega
        have hsub2 : (m - s) - (d - 1) = m + 1 - d - s := by omega
        have ha := Nat.choose_mul_factorial_mul_factorial (show s - 1 ≤ m - 1 by omega)
        have hb := Nat.choose_mul_factorial_mul_factorial (show d - 1 ≤ m - s by omega)
        rw [hsub1] at ha
        rw [hsub2] at hb
        calc (m - 1).choose (s - 1) * (m - s).choose (d - 1) *
              ((d - 1).factorial * (s - 1).factorial * (m + 1 - d - s).factorial)
            = (m - 1).choose (s - 1) * (s - 1).factorial *
                ((m - s).choose (d - 1) * (d - 1).factorial * (m + 1 - d - s).factorial) := by
              ring
          _ = (m - 1).choose (s - 1) * (s - 1).factorial * (m - s).factorial := by rw [hb]
          _ = (m - 1).factorial := ha
      exact hL.trans hR.symm
    calc d * (m - d).choose (s - 1) * m.choose d
        = (d * m.choose d) * (m - d).choose (s - 1) := by ring
      _ = m * ((m - 1).choose (d - 1) * (m - d).choose (s - 1)) := by rw [h1, mul_assoc]
      _ = m * ((m - 1).choose (s - 1) * (m - s).choose (d - 1)) := by rw [hmid]
      _ = (m * (m - 1).choose (s - 1)) * (m - s).choose (d - 1) := by ring
      _ = s * m.choose s * (m - s).choose (d - 1) := by rw [h2]
  · have h0L : (m - d).choose (s - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h0R : (m - s).choose (d - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0L, h0R]; simp

/-! ### Explicit 1-dimensional dual adversary witness for single-block `XOR_m` (`1 ≤ m ≤ k`) -/

private noncomputable def sbUVal {m k : ℕ} (x : BitString m) (q : WildcardQuery m k) : ℝ :=
  if 1 ≤ #q.coords ∧ ∀ i : q.coords, x i.1 = q.vals i then
    1 / ((#q.coords : ℝ) ^ (1 / 4 : ℝ) * √(m.choose #q.coords : ℝ))
  else 0

private noncomputable def sbVVal {m k : ℕ} (y : BitString m) (q : WildcardQuery m k) : ℝ :=
  if 1 ≤ #q.coords ∧ #(Finset.univ.filter fun i : q.coords => y i.1 ≠ q.vals i) = 1 then
    1 / ((#q.coords : ℝ) ^ (3 / 4 : ℝ) * √(m.choose #q.coords : ℝ))
  else 0

private def sbQueryEquiv {m k : ℕ} (hmk : m ≤ k) :
    WildcardQuery m k ≃ Σ S : Finset (Fin m), (S → Bool) where
  toFun q := ⟨q.coords, q.vals⟩
  invFun p := ⟨p.1, (Finset.card_le_univ p.1).trans ((Fintype.card_fin m).le.trans hmk), p.2⟩
  left_inv q := by rcases q with ⟨S, h, v⟩; rfl
  right_inv p := by rcases p with ⟨S, v⟩; rfl

private theorem singleBlock_inner_eq_one {m k : ℕ} (_hm1 : 1 ≤ m) (hmk : m ≤ k)
    {x y : BitString m} (hxy_ne : x ≠ y) :
    ∑ q : WildcardQuery m k,
      (if wildcardEncoding m k x q ≠ wildcardEncoding m k y q then
        sbUVal x q * sbVVal y q else 0) = 1 := by
  classical
  let diff : Finset (Fin m) := Finset.univ.filter fun i => x i ≠ y i
  let d : ℕ := #diff
  have hd1 : 1 ≤ d := by
    have hne : diff.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hxy_ne; funext i
      by_contra hni
      have hi : i ∈ diff := mem_filter.mpr ⟨mem_univ i, hni⟩
      rw [h] at hi; exact notMem_empty i hi
    exact card_pos.mpr hne
  have hdm : d ≤ m := (Finset.card_le_univ diff).trans_eq (Fintype.card_fin m)
  rw [← Equiv.sum_comp (sbQueryEquiv hmk).symm, Fintype.sum_sigma]
  have hsum_S : ∀ S : Finset (Fin m),
      ∑ b : S → Bool,
        (if wildcardEncoding m k x ((sbQueryEquiv hmk).symm ⟨S, b⟩) ≠
            wildcardEncoding m k y ((sbQueryEquiv hmk).symm ⟨S, b⟩)
          then sbUVal x ((sbQueryEquiv hmk).symm ⟨S, b⟩) *
            sbVVal y ((sbQueryEquiv hmk).symm ⟨S, b⟩)
          else 0) =
        if #(S ∩ diff) = 1 then (1 : ℝ) / ((#S : ℝ) * (m.choose #S : ℝ)) else 0 := by
    intro S
    dsimp only [sbQueryEquiv, Equiv.coe_fn_symm_mk]
    let b0 : S → Bool := fun i => x i.1
    rw [Finset.sum_eq_single b0]
    · have hcard_inter : #(Finset.univ.filter fun i : S => y i.1 ≠ b0 i) = #(S ∩ diff) := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          have hne : y i.1 ≠ x i.1 := (mem_filter.mp hi).2
          exact mem_inter.mpr ⟨i.2, mem_filter.mpr ⟨mem_univ _, hne.symm⟩⟩
        · intro i₁ _ i₂ _ h; exact Subtype.ext h
        · intro i hi
          obtain ⟨hiS, hiD⟩ := mem_inter.mp hi
          exact ⟨⟨i, hiS⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hiD).2.symm⟩, rfl⟩
      by_cases h1 : #(S ∩ diff) = 1
      · have hS_pos : 1 ≤ #S := by
          have := Finset.card_le_card (inter_subset_left (s₁ := S) (s₂ := diff)); omega
        let q0 : WildcardQuery m k := (sbQueryEquiv hmk).symm ⟨S, b0⟩
        have hzx_t : wildcardEncoding m k x q0 = true :=
          wildcardEncoding_eq_true_iff.mpr fun _ => rfl
        have hzy_f : wildcardEncoding m k y q0 = false := by
          rw [Bool.eq_false_iff, ne_eq, wildcardEncoding_eq_true_iff]
          intro hall
          have h0 : #(Finset.univ.filter fun i : S => y i.1 ≠ b0 i) = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _
            have hi := hall i
            dsimp [q0, sbQueryEquiv] at hi
            simp [hi]
          omega
        have hne_z : wildcardEncoding m k x q0 ≠ wildcardEncoding m k y q0 := by
          rw [hzx_t, hzy_f]; decide
        have hall : ∀ i : S, x i.1 = b0 i := fun _ => rfl
        have hU : sbUVal x q0 =
            1 / ((#S : ℝ) ^ (1 / 4 : ℝ) * √(m.choose #S : ℝ)) := by
          unfold sbUVal
          simp only [q0, sbQueryEquiv, Equiv.coe_fn_symm_mk, hS_pos, hall, implies_true,
            and_self, ↓reduceIte]
        have hV : sbVVal y q0 =
            1 / ((#S : ℝ) ^ (3 / 4 : ℝ) * √(m.choose #S : ℝ)) := by
          dsimp only [q0, sbQueryEquiv, Equiv.coe_fn_symm_mk]
          unfold sbVVal; dsimp only
          refine ite_eq_left_iff.mpr fun hcond => (hcond ⟨hS_pos, ?_⟩).elim
          convert hcard_inter.trans h1
        change (if wildcardEncoding m k x q0 ≠ wildcardEncoding m k y q0 then
            sbUVal x q0 * sbVVal y q0 else 0) = _
        rw [show (if wildcardEncoding m k x q0 ≠ wildcardEncoding m k y q0 then
            sbUVal x q0 * sbVVal y q0 else 0) = sbUVal x q0 * sbVVal y q0 from
          ite_eq_left_iff.mpr fun h => (h hne_z).elim]
        simp only [h1, ↓reduceIte, hU, hV]
        have hS_posR : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS_pos
        have hch_pos : (0 : ℝ) ≤ (m.choose #S : ℝ) := Nat.cast_nonneg _
        have hrpow : (#S : ℝ) ^ (1 / 4 : ℝ) * (#S : ℝ) ^ (3 / 4 : ℝ) = (#S : ℝ) := by
          rw [← Real.rpow_add hS_posR]; norm_num
        have hsq : √(m.choose #S : ℝ) * √(m.choose #S : ℝ) = (m.choose #S : ℝ) :=
          Real.mul_self_sqrt hch_pos
        rw [one_div_mul_one_div]
        congr 1
        calc (#S : ℝ) ^ (1 / 4 : ℝ) * √(m.choose #S : ℝ) *
              ((#S : ℝ) ^ (3 / 4 : ℝ) * √(m.choose #S : ℝ))
            = ((#S : ℝ) ^ (1 / 4 : ℝ) * (#S : ℝ) ^ (3 / 4 : ℝ)) *
                (√(m.choose #S : ℝ) * √(m.choose #S : ℝ)) := by ring
          _ = (#S : ℝ) * (m.choose #S : ℝ) := by rw [hrpow, hsq]
      · simp only [h1, ↓reduceIte, sbVVal, hcard_inter, and_false, mul_zero, ite_self]
    · intro b _ hb
      have hnot : ¬ ∀ i : S, x i.1 = b i := fun h => hb (funext fun i => (h i).symm)
      simp only [sbUVal, hnot, and_false, ↓reduceIte, zero_mul, ite_self]
    · intro hnot; exact (hnot (mem_univ b0)).elim
  rw [sum_congr rfl fun S _ => hsum_S S]
  have hpart : ∑ S : Finset (Fin m),
      (if #(S ∩ diff) = 1 then (1 : ℝ) / ((#S : ℝ) * (m.choose #S : ℝ)) else 0) =
      ∑ s ∈ Icc 1 m,
        (#((Finset.univ.powersetCard s).filter fun S : Finset (Fin m) => #(S ∩ diff) = 1) : ℝ) *
          ((1 : ℝ) / ((s : ℝ) * (m.choose s : ℝ))) := by
    have hcard_range : ∀ S : Finset (Fin m),
        #(S ∩ diff) = 1 → #S ∈ Icc 1 m := fun S h1 => by
      refine mem_Icc.mpr ⟨?_, (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)⟩
      have := Finset.card_le_card (inter_subset_left (s₁ := S) (s₂ := diff)); omega
    rw [← Finset.sum_filter]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun S : Finset (Fin m) =>
        #(S ∩ diff) = 1) (t := Icc 1 m) (g := Finset.card)
        (f := fun S => (1 : ℝ) / ((#S : ℝ) * (m.choose #S : ℝ)))
        (fun S hS => hcard_range S (mem_filter.mp hS).2)
    rw [← hfib]
    refine sum_congr rfl fun s _ => ?_
    have hfilt_eq : {S ∈ Finset.univ.filter (fun S : Finset (Fin m) => #(S ∩ diff) = 1) |
        #S = s} =
        (Finset.univ.powersetCard s).filter fun S : Finset (Fin m) => #(S ∩ diff) = 1 := by
      ext S; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]; tauto
    rw [hfilt_eq]
    have hconst : ∀ S ∈ (Finset.univ.powersetCard s).filter (fun S : Finset (Fin m) =>
        #(S ∩ diff) = 1), (1 : ℝ) / ((#S : ℝ) * (m.choose #S : ℝ)) =
        (1 : ℝ) / ((s : ℝ) * (m.choose s : ℝ)) := fun S hS => by
      rw [(mem_powersetCard.mp (mem_filter.mp hS).1).2]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  rw [hpart]
  have hcount_s : ∀ s ∈ Icc 1 m,
      #((Finset.univ.powersetCard s).filter fun S : Finset (Fin m) => #(S ∩ diff) = 1) =
        d * (m - d).choose (s - 1) := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
    have hbij : #((Finset.univ.powersetCard s).filter fun S : Finset (Fin m) =>
          #(S ∩ diff) = 1) = #(diff ×ˢ (diffᶜ).powersetCard (s - 1)) := by
      refine Finset.card_bij
        (fun S hS =>
          let i := (Finset.card_eq_one.mp (mem_filter.mp hS).2).choose
          (i, S.erase i)) ?_ ?_ ?_
      · intro S hS
        have h1 := (mem_filter.mp hS).2
        have hSc : #S = s := (mem_powersetCard.mp (mem_filter.mp hS).1).2
        let i := (Finset.card_eq_one.mp h1).choose
        have hi_eq : S ∩ diff = {i} := (Finset.card_eq_one.mp h1).choose_spec
        have hi_mem : i ∈ S ∩ diff := by rw [hi_eq]; exact mem_singleton_self i
        have hiS : i ∈ S := (mem_inter.mp hi_mem).1
        have hiD : i ∈ diff := (mem_inter.mp hi_mem).2
        refine mem_product.mpr ⟨hiD, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · intro j hj
          obtain ⟨hji, hjS⟩ := mem_erase.mp hj
          refine Finset.mem_compl.mpr fun hjD => hji ?_
          have : j ∈ S ∩ diff := mem_inter.mpr ⟨hjS, hjD⟩
          rw [hi_eq] at this
          exact mem_singleton.mp this
        · rw [card_erase_of_mem hiS, hSc]
      · intro S₁ hS₁ S₂ hS₂ h
        have hi1 : (Finset.card_eq_one.mp (mem_filter.mp hS₁).2).choose ∈ S₁ := by
          have hspec := (Finset.card_eq_one.mp (mem_filter.mp hS₁).2).choose_spec
          exact (mem_inter.mp (hspec ▸ mem_singleton_self _)).1
        have hi2 : (Finset.card_eq_one.mp (mem_filter.mp hS₂).2).choose ∈ S₂ := by
          have hspec := (Finset.card_eq_one.mp (mem_filter.mp hS₂).2).choose_spec
          exact (mem_inter.mp (hspec ▸ mem_singleton_self _)).1
        have hfst := congrArg Prod.fst h
        have hsnd := congrArg Prod.snd h
        dsimp at hfst hsnd
        rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, hsnd, hfst]
      · intro p hp
        obtain ⟨hiD, hT⟩ := mem_product.mp hp
        obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT
        have hi_notT : p.1 ∉ p.2 := fun hiT => (Finset.mem_compl.mp (hTsub hiT)) hiD
        have hinter : insert p.1 p.2 ∩ diff = {p.1} := by
          ext j
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | hjT, hjD⟩
            · rfl
            · exact ((Finset.mem_compl.mp (hTsub hjT)) hjD).elim
          · rintro rfl; exact ⟨Or.inl rfl, hiD⟩
        have hmem_lhs : insert p.1 p.2 ∈ (Finset.univ.powersetCard s).filter
            (fun S : Finset (Fin m) => #(S ∩ diff) = 1) := by
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
          · rw [card_insert_of_notMem hi_notT, hTcard]; omega
          · rw [hinter, card_singleton]
        refine ⟨insert p.1 p.2, hmem_lhs, ?_⟩
        have hchoose : (Finset.card_eq_one.mp (mem_filter.mp hmem_lhs).2).choose = p.1 := by
          let c := (Finset.card_eq_one.mp (mem_filter.mp hmem_lhs).2).choose
          have hspec : insert p.1 p.2 ∩ diff = {c} :=
            (Finset.card_eq_one.mp (mem_filter.mp hmem_lhs).2).choose_spec
          exact (Finset.singleton_injective (hinter.symm.trans hspec)).symm
        exact Prod.ext hchoose (by dsimp; rw [hchoose, erase_insert hi_notT])
    rw [hbij, card_product, card_powersetCard, Finset.card_compl, Fintype.card_fin]
  have hterm_eq : ∀ s ∈ Icc 1 m,
      (#((Finset.univ.powersetCard s).filter fun S : Finset (Fin m) => #(S ∩ diff) = 1) : ℝ) *
          ((1 : ℝ) / ((s : ℝ) * (m.choose s : ℝ))) =
        ((m - s).choose (d - 1) : ℝ) / (m.choose d : ℝ) := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
    have hsm : s ≤ m := (mem_Icc.mp hs).2
    rw [hcount_s s hs]
    have hcross : ((d * (m - d).choose (s - 1) * m.choose d : ℕ) : ℝ) =
        ((s * m.choose s * (m - s).choose (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast choose_cross_identity hd1 hdm hs1 hsm
    have hmd_pos : (m.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdm).ne'
    have hs_pos : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hms_pos : (m.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsm).ne'
    push_cast at hcross ⊢
    field_simp [hmd_pos, hs_pos, hms_pos]
    linarith
  rw [sum_congr rfl hterm_eq, ← sum_div]
  have hhockey : ∑ s ∈ Icc 1 m, ((m - s).choose (d - 1) : ℝ) = (m.choose d : ℝ) := by
    have hnat : ∑ s ∈ Icc 1 m, (m - s).choose (d - 1) = m.choose d := by
      have hbij : ∑ s ∈ Icc 1 m, (m - s).choose (d - 1) = ∑ t ∈ range m, t.choose (d - 1) := by
        refine Finset.sum_bij (fun s _ => m - s) ?_ ?_ ?_ ?_
        · intro s hs; simp only [mem_Icc] at hs; exact mem_range.mpr (by omega)
        · intro s₁ h1 s₂ h2 h; simp only [mem_Icc] at h1 h2; omega
        · intro t ht; exact ⟨m - t, mem_Icc.mpr ⟨by have := mem_range.mp ht; omega,
            Nat.sub_le m t⟩, by have := mem_range.mp ht; omega⟩
        · intro _ _; rfl
      rw [hbij, sum_range_choose_hockey, Nat.sub_add_cancel hd1]
    exact_mod_cast hnat
  rw [hhockey, div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hdm).ne')]

private theorem singleBlock_sum_inv_sqrt_sets (m : ℕ) :
    ∑ S : Finset (Fin m),
      (if 1 ≤ #S then (1 : ℝ) / (√(#S : ℝ) * (m.choose #S : ℝ)) else 0) =
      ∑ s ∈ Icc 1 m, (1 : ℝ) / √(s : ℝ) := by
  rw [← Finset.sum_filter]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun S : Finset (Fin m) => 1 ≤ #S) (t := Icc 1 m)
    (g := Finset.card) (f := fun S => (1 : ℝ) / (√(#S : ℝ) * (m.choose #S : ℝ)))
    (fun S hS => mem_Icc.mpr ⟨(mem_filter.mp hS).2,
      (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)⟩)
  rw [← hfib]
  refine sum_congr rfl fun s hs => ?_
  have hsm : s ≤ m := (mem_Icc.mp hs).2
  have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
  have hfilt : {S ∈ Finset.univ.filter (fun S : Finset (Fin m) => 1 ≤ #S) | #S = s} =
      Finset.univ.powersetCard s := by
    ext S; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hs1, h⟩⟩
  rw [hfilt]
  have hconst : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
      (1 : ℝ) / (√(#S : ℝ) * (m.choose #S : ℝ)) =
      (1 : ℝ) / (√(s : ℝ) * (m.choose s : ℝ)) := fun S hS => by
    rw [(mem_powersetCard.mp hS).2]
  rw [sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hch_ne : (m.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsm).ne'
  field_simp [hch_ne]

private theorem singleBlock_u_norm_sq_le {m k : ℕ} (hmk : m ≤ k) (x : BitString m) :
    ∑ q : WildcardQuery m k, sbUVal x q ^ 2 ≤ 2 * √(m : ℝ) := by
  classical
  rw [← Equiv.sum_comp (sbQueryEquiv hmk).symm, Fintype.sum_sigma]
  have hS_val : ∀ S : Finset (Fin m),
      ∑ b : S → Bool, sbUVal x ((sbQueryEquiv hmk).symm ⟨S, b⟩) ^ 2 =
        if 1 ≤ #S then (1 : ℝ) / (√(#S : ℝ) * (m.choose #S : ℝ)) else 0 := by
    intro S
    dsimp only [sbQueryEquiv, Equiv.coe_fn_symm_mk]
    let b0 : S → Bool := fun i => x i.1
    rw [Finset.sum_eq_single b0]
    · by_cases hS1 : 1 ≤ #S
      · have hall : ∀ i : S, x i.1 = b0 i := fun _ => rfl
        simp only [sbUVal, hS1, hall, implies_true, and_self, ↓reduceIte]
        have hS_nn : (0 : ℝ) ≤ (#S : ℝ) := Nat.cast_nonneg _
        have hch_nn : (0 : ℝ) ≤ (m.choose #S : ℝ) := Nat.cast_nonneg _
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hch_nn,
          ← Real.rpow_natCast ((#S : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hS_nn]
        rw [show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      · simp only [sbUVal, hS1, false_and, ↓reduceIte]; norm_num
    · intro b _ hb
      have hnot : ¬ ∀ i : S, x i.1 = b i := fun h => hb (funext fun i => (h i).symm)
      simp only [sbUVal, hnot, and_false, ↓reduceIte]; norm_num
    · intro hnot; exact (hnot (mem_univ b0)).elim
  rw [sum_congr rfl fun S _ => hS_val S, singleBlock_sum_inv_sqrt_sets]
  exact sum_inv_sqrt_Icc_le m

private theorem singleBlock_v_norm_sq_le {m k : ℕ} (hmk : m ≤ k) (y : BitString m) :
    ∑ q : WildcardQuery m k, sbVVal y q ^ 2 ≤ 2 * √(m : ℝ) := by
  classical
  rw [← Equiv.sum_comp (sbQueryEquiv hmk).symm, Fintype.sum_sigma]
  have hS_val : ∀ S : Finset (Fin m),
      ∑ b : S → Bool, sbVVal y ((sbQueryEquiv hmk).symm ⟨S, b⟩) ^ 2 =
        if 1 ≤ #S then (1 : ℝ) / (√(#S : ℝ) * (m.choose #S : ℝ)) else 0 := by
    intro S
    dsimp only [sbQueryEquiv, Equiv.coe_fn_symm_mk]
    by_cases hS1 : 1 ≤ #S
    · simp only [hS1, ↓reduceIte, sbVVal, true_and]
      have hcnt : #(Finset.univ.filter fun b : S → Bool =>
          #(Finset.univ.filter fun i : S => y i.1 ≠ b i) = 1) = #S := by
        have hbij : #(Finset.univ.filter fun b : S → Bool =>
            #(Finset.univ.filter fun i : S => y i.1 ≠ b i) = 1) = Fintype.card S := by
          refine Finset.card_bij
            (fun b hb => (Finset.card_eq_one.mp (mem_filter.mp hb).2).choose) ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro b₁ hb₁ b₂ hb₂ h
            have hs1 := (Finset.card_eq_one.mp (mem_filter.mp hb₁).2).choose_spec
            have hs2 := (Finset.card_eq_one.mp (mem_filter.mp hb₂).2).choose_spec
            funext i
            have h1 : y i.1 ≠ b₁ i ↔ i = (Finset.card_eq_one.mp (mem_filter.mp hb₁).2).choose := by
              have := Finset.ext_iff.mp hs1 i; simpa using this
            have h2 : y i.1 ≠ b₂ i ↔ i = (Finset.card_eq_one.mp (mem_filter.mp hb₂).2).choose := by
              have := Finset.ext_iff.mp hs2 i; simpa using this
            rw [h] at h1
            have hiff : (y i.1 ≠ b₁ i) ↔ (y i.1 ≠ b₂ i) := h1.trans h2.symm
            cases hb1 : b₁ i <;> cases hb2 : b₂ i <;>
              first | rfl | (exfalso; cases hyi : y i.1 <;> simp [hyi, hb1, hb2] at hiff)
          · intro i₀ _
            let b : S → Bool := fun i => if i = i₀ then !y i.1 else y i.1
            have hfilt : Finset.univ.filter (fun i : S => y i.1 ≠ b i) = {i₀} := by
              ext i
              simp only [mem_filter, mem_univ, true_and, mem_singleton, b]
              by_cases hi : i = i₀
              · subst hi; simp
              · simp [hi]
            have hb_mem : b ∈ Finset.univ.filter (fun b : S → Bool =>
                #(Finset.univ.filter fun i : S => y i.1 ≠ b i) = 1) :=
              mem_filter.mpr ⟨mem_univ b, by rw [hfilt, card_singleton]⟩
            refine ⟨b, hb_mem, ?_⟩
            let c := (Finset.card_eq_one.mp (mem_filter.mp hb_mem).2).choose
            have hspec : Finset.univ.filter (fun i : S => y i.1 ≠ b i) = {c} :=
              (Finset.card_eq_one.mp (mem_filter.mp hb_mem).2).choose_spec
            exact (Finset.singleton_injective (hfilt.symm.trans hspec)).symm
        simpa using hbij
      have hrew : ∑ b : S → Bool,
          (if #(Finset.univ.filter fun i : S => y i.1 ≠ b i) = 1 then
            (1 : ℝ) / ((#S : ℝ) ^ (3 / 4 : ℝ) * √(m.choose #S : ℝ)) else 0) ^ 2 =
          ∑ _b ∈ Finset.univ.filter (fun b : S → Bool =>
            #(Finset.univ.filter fun i : S => y i.1 ≠ b i) = 1),
            ((1 : ℝ) / ((#S : ℝ) ^ (3 / 4 : ℝ) * √(m.choose #S : ℝ))) ^ 2 := by
        calc ∑ b : S → Bool,
              (if #(Finset.univ.filter fun i : S => y i.1 ≠ b i) = 1 then
                (1 : ℝ) / ((#S : ℝ) ^ (3 / 4 : ℝ) * √(m.choose #S : ℝ)) else 0) ^ 2
            = ∑ b : S → Bool,
                if #(Finset.univ.filter fun i : S => y i.1 ≠ b i) = 1 then
                  ((1 : ℝ) / ((#S : ℝ) ^ (3 / 4 : ℝ) * √(m.choose #S : ℝ))) ^ 2 else 0 :=
              sum_congr rfl fun b _ => by split_ifs <;> simp
          _ = ∑ _b ∈ Finset.univ.filter (fun b : S → Bool =>
                #(Finset.univ.filter fun i : S => y i.1 ≠ b i) = 1),
                ((1 : ℝ) / ((#S : ℝ) ^ (3 / 4 : ℝ) * √(m.choose #S : ℝ))) ^ 2 := by
              rw [← Finset.sum_filter]
      rw [hrew, sum_const, hcnt, nsmul_eq_mul]
      have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS1
      have hch_nn : (0 : ℝ) ≤ (m.choose #S : ℝ) := Nat.cast_nonneg _
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hch_nn,
        ← Real.rpow_natCast ((#S : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hS_pos.le]
      have h32 : (#S : ℝ) ^ ((3 / 4 : ℝ) * (2 : ℕ)) = (#S : ℝ) * √(#S : ℝ) := by
        rw [show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by norm_num, Real.rpow_add hS_pos,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [h32]
      field_simp [hS_pos.ne']
    · simp only [sbVVal, hS1, false_and, ↓reduceIte]; norm_num
  rw [sum_congr rfl fun S _ => hS_val S, singleBlock_sum_inv_sqrt_sets]
  exact sum_inv_sqrt_Icc_le m

/-- For `1 ≤ m ≤ k`, the single-block wildcard parity problem `SW_k` on `m` bits admits a
`1`-dimensional dual adversary witness of cost `2 √m`. -/
private noncomputable def singleBlockWildcardWitness {m k : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    let eQ := Fintype.equivFin (WildcardQuery m k)
    DualAdversaryWitness
      (Set.range fun x : BitString m => wildcardEncoding m k x ∘ eQ.symm)
      (fun z => searchWithBoundedWildcards m k (z ∘ eQ)) := by
  classical
  intro eQ
  have hk1 : 1 ≤ k := hm1.trans hmk
  let D : Set (BitString (Fintype.card (WildcardQuery m k))) :=
    Set.range fun x : BitString m => wildcardEncoding m k x ∘ eQ.symm
  have hdecode : ∀ x : BitString m,
      (show wildcardEncoding m k x ∘ eQ.symm ∈ D from ⟨x, rfl⟩).choose = x := fun x => by
    have hspec := (show wildcardEncoding m k x ∘ eQ.symm ∈ D from ⟨x, rfl⟩).choose_spec
    apply wildcardEncoding_injective hk1
    funext q
    have := congrFun hspec (eQ q)
    simpa using this
  refine
    { hdim := 1
      cost := 2 * √(m : ℝ)
      cost_nonneg := by positivity
      u := fun z p _ => if hz : z ∈ D then sbUVal hz.choose (eQ.symm p) else 0
      v := fun z p _ => if hz : z ∈ D then sbVVal hz.choose (eQ.symm p) else 0
      inner_eq_one := ?_
      u_norm_sq_le := ?_
      v_norm_sq_le := ?_ }
  · intro zx hzx hfx zy hzy hfy
    obtain ⟨x, rfl⟩ := hzx
    obtain ⟨y, rfl⟩ := hzy
    have hxor_x : booleanXor m x = true := by
      have h := searchWithBoundedWildcards_wildcardEncoding (k := k) hk1 x
      have hcomp : (wildcardEncoding m k x ∘ eQ.symm) ∘ eQ = wildcardEncoding m k x := by
        funext q; simp
      rw [hcomp, h] at hfx; exact hfx
    have hxor_y : booleanXor m y = false := by
      have h := searchWithBoundedWildcards_wildcardEncoding (k := k) hk1 y
      have hcomp : (wildcardEncoding m k y ∘ eQ.symm) ∘ eQ = wildcardEncoding m k y := by
        funext q; simp
      rw [hcomp, h] at hfy; exact hfy
    have hxy_ne : x ≠ y := fun h => by rw [h, hxor_y] at hxor_x; exact Bool.noConfusion hxor_x
    rw [← Equiv.sum_comp eQ]
    simp only [Equiv.symm_apply_apply, Function.comp_apply, Fintype.sum_unique,
      show wildcardEncoding m k x ∘ eQ.symm ∈ D from ⟨x, rfl⟩,
      show wildcardEncoding m k y ∘ eQ.symm ∈ D from ⟨y, rfl⟩, ↓reduceDIte, hdecode x, hdecode y]
    exact singleBlock_inner_eq_one hm1 hmk hxy_ne
  · intro zx hzx _
    obtain ⟨x, rfl⟩ := hzx
    rw [← Equiv.sum_comp eQ]
    simp only [Equiv.symm_apply_apply, Fintype.sum_unique,
      show wildcardEncoding m k x ∘ eQ.symm ∈ D from ⟨x, rfl⟩, ↓reduceDIte, hdecode x]
    exact singleBlock_u_norm_sq_le hmk x
  · intro zy hzy _
    obtain ⟨y, rfl⟩ := hzy
    rw [← Equiv.sum_comp eQ]
    simp only [Equiv.symm_apply_apply, Fintype.sum_unique,
      show wildcardEncoding m k y ∘ eQ.symm ∈ D from ⟨y, rfl⟩, ↓reduceDIte, hdecode y]
    exact singleBlock_v_norm_sq_le hmk y

/-! ### Theorem 2.12 (`thm:cmprs`): Quantum query complexity `Q(SW_k) = Θ(n / √k)` -/

/-- Embedding `WildcardQuery m k ↪ WildcardQuery n k` induced by an injective coordinate map
`ι : Fin m ↪ Fin n`. -/
private noncomputable def embedWildcardQuery {m n k : ℕ} (ι : Fin m ↪ Fin n) :
    WildcardQuery m k ↪ WildcardQuery n k where
  toFun q :=
    { coords := q.coords.map ι
      card_le := by rw [card_map]; exact q.card_le
      vals := fun i => q.vals ⟨(mem_map.mp i.2).choose, (mem_map.mp i.2).choose_spec.1⟩ }
  inj' := by
    intro q₁ q₂ h
    have hc : q₁.coords.map ι = q₂.coords.map ι := congrArg WildcardQuery.coords h
    have hcoords : q₁.coords = q₂.coords := by
      ext j
      have := Finset.ext_iff.mp hc (ι j)
      simpa using this
    rcases q₁ with ⟨S₁, h1, v₁⟩
    rcases q₂ with ⟨S₂, h2, v₂⟩
    dsimp at hcoords
    subst hcoords
    have hvals_fn :
        (fun i : S₁.map ι => v₁ ⟨(mem_map.mp i.2).choose, (mem_map.mp i.2).choose_spec.1⟩) =
        (fun i : S₁.map ι => v₂ ⟨(mem_map.mp i.2).choose, (mem_map.mp i.2).choose_spec.1⟩) :=
      eq_of_heq (WildcardQuery.mk.inj h).2
    have hvals : v₁ = v₂ := by
      funext j
      let hmem : ι j.1 ∈ S₁.map ι := mem_map.mpr ⟨j.1, j.2, rfl⟩
      have hval_eq :
          v₁ ⟨(mem_map.mp hmem).choose, (mem_map.mp hmem).choose_spec.1⟩ =
          v₂ ⟨(mem_map.mp hmem).choose, (mem_map.mp hmem).choose_spec.1⟩ :=
        congrFun hvals_fn ⟨ι j.1, hmem⟩
      have hj_eq : (⟨(mem_map.mp hmem).choose, (mem_map.mp hmem).choose_spec.1⟩ : S₁) = j :=
        Subtype.ext (ι.injective (mem_map.mp hmem).choose_spec.2)
      rwa [hj_eq] at hval_eq
    subst hvals; rfl

private theorem wildcardEncoding_embedWildcardQuery {m n k : ℕ} (ι : Fin m ↪ Fin n)
    (x : BitString n) (q : WildcardQuery m k) :
    wildcardEncoding n k x (embedWildcardQuery ι q) = wildcardEncoding m k (x ∘ ι) q := by
  apply Bool.eq_iff_iff.mpr
  simp only [wildcardEncoding_eq_true_iff, embedWildcardQuery, Function.comp_apply]
  constructor
  · intro h j
    let hmem : ι j.1 ∈ q.coords.map ι := mem_map.mpr ⟨j.1, j.2, rfl⟩
    have h1 : x (ι j.1) =
        q.vals ⟨(mem_map.mp hmem).choose, (mem_map.mp hmem).choose_spec.1⟩ :=
      h ⟨ι j.1, hmem⟩
    have hj_eq : (⟨(mem_map.mp hmem).choose, (mem_map.mp hmem).choose_spec.1⟩ : q.coords) = j :=
      Subtype.ext (ι.injective (mem_map.mp hmem).choose_spec.2)
    rwa [hj_eq] at h1
  · intro h i
    have hspec := (mem_map.mp i.2).choose_spec
    have h1 := h ⟨(mem_map.mp i.2).choose, hspec.1⟩
    change x i.1 = q.vals ⟨(mem_map.mp i.2).choose, hspec.1⟩
    simpa [hspec.2] using h1

/-- **Theorem 2.12 (`thm:cmprs`, upper bound — Cornelissen–Mande–Patro–Raja–Sanyal 2025,
Theorem 4.2)**: for all `1 ≤ k ≤ n`, there exists an explicit `Cslib.Quantum.run` algorithm
computing `SW_k` on `wildcardDomain n k` with two-sided error at most `1 / 6` using at most
`T ≤ 24 n / √k` queries. -/
theorem exists_quantum_algorithm_searchWithBoundedWildcards {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let eQ := Fintype.equivFin (WildcardQuery n k)
    ∃ (Wsp : Type) (_ : Fintype Wsp)
      (U : ℕ → State (Fintype.card (WildcardQuery n k)) Wsp →ₗᵢ[ℂ]
        State (Fintype.card (WildcardQuery n k)) Wsp)
      (ψ₀ : State (Fintype.card (WildcardQuery n k)) Wsp)
      (S_acc : Finset (Fin (Fintype.card (WildcardQuery n k)) × Bool × Wsp))
      (T : ℕ),
      ‖ψ₀‖ = 1 ∧
      (T : ℝ) ≤ 24 * (n : ℝ) / √(k : ℝ) ∧
      ∀ x : BitString n,
        |measureProb (run U ψ₀ (wildcardEncoding n k x ∘ eQ.symm) T) S_acc -
          bitVal ℝ (booleanXor n x)| ≤ 1 / 6 := by
  classical
  intro eQ
  let N := Fintype.card (WildcardQuery n k)
  have hN1 : 1 ≤ N := by
    have hnonempty : Nonempty (WildcardQuery n k) :=
      ⟨⟨∅, by simp, fun i => False.elim (Finset.notMem_empty i.1 i.2)⟩⟩
    exact Fintype.card_pos
  let Dn : Set (BitString N) :=
    Set.range fun x : BitString n => wildcardEncoding n k x ∘ eQ.symm
  -- Partition `Fin n` into `B = (n + k - 1) / k` blocks of sizes `len r ∈ [1, k]`.
  let B : ℕ := (n + k - 1) / k
  have hB_pos : 1 ≤ B := by
    dsimp [B]; exact Nat.div_pos (by omega) hk1
  have hB_le : (B : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
    have hnat : B * k ≤ n + k - 1 := Nat.div_mul_le_self (n + k - 1) k
    have hR : (B : ℝ) * (k : ℝ) ≤ (n : ℝ) + (k : ℝ) := by
      have : B * k ≤ n + k := by omega
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    rw [← le_div_iff₀ hk_pos] at hR
    have : ((n : ℝ) + (k : ℝ)) / (k : ℝ) = (n : ℝ) / (k : ℝ) + 1 := by
      rw [add_div, div_self hk_pos.ne']
    linarith
  let len : Fin B → ℕ := fun r => min k (n - r.1 * k)
  have hlen_pos : ∀ r : Fin B, 1 ≤ len r := by
    intro r
    have hlt : r.1 * k < n := by
      have hr : r.1 + 1 ≤ B := r.2
      have hmul : (r.1 + 1) * k ≤ n + k - 1 :=
        (Nat.mul_le_mul_right k hr).trans (Nat.div_mul_le_self (n + k - 1) k)
      have : r.1 * k + k ≤ n + k - 1 := by linarith
      omega
    dsimp [len]; omega
  have hlen_le : ∀ r : Fin B, len r ≤ k := fun r => Nat.min_le_left _ _
  let ι : ∀ r : Fin B, Fin (len r) ↪ Fin n := fun r =>
    ⟨fun j => ⟨r.1 * k + j.1, by have := j.2; dsimp [len] at this; omega⟩,
      fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let wBlock : ∀ r : Fin B,
      DualAdversaryWitness Dn
        (fun z => searchWithBoundedWildcards (len r) k
          (z ∘ eQ ∘ embedWildcardQuery (ι r))) := fun r =>
    let eQr := Fintype.equivFin (WildcardQuery (len r) k)
    let emb : Fin (Fintype.card (WildcardQuery (len r) k)) ↪ Fin N :=
      eQr.symm.toEmbedding.trans ((embedWildcardQuery (ι r)).trans eQ.toEmbedding)
    let w0 := singleBlockWildcardWitness (hlen_pos r) (hlen_le r)
    let w1 := w0.pullback emb Dn (by
      rintro z ⟨x, rfl⟩
      refine ⟨x ∘ ι r, ?_⟩
      funext p
      simp only [Function.comp_apply, emb, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      exact (wildcardEncoding_embedWildcardQuery (ι r) x (eQr.symm p)).symm)
    { hdim := w1.hdim
      cost := w1.cost
      cost_nonneg := w1.cost_nonneg
      u := w1.u
      v := w1.v
      inner_eq_one := fun x hx hfx y hy hfy => by
        refine w1.inner_eq_one x hx ?_ y hy ?_
        · convert hfx using 2; funext q; simp [emb, eQr]
        · convert hfy using 2; funext q; simp [emb, eQr]
      u_norm_sq_le := fun x hx hfx => by
        refine w1.u_norm_sq_le x hx ?_
        convert hfx using 2; funext q; simp [emb, eQr]
      v_norm_sq_le := fun y hy hfy => by
        refine w1.v_norm_sq_le y hy ?_
        convert hfy using 2; funext q; simp [emb, eQr] }
  let wTotal := DualAdversaryWitness.xorComposeSameOracle wBlock
  have hcost_le : wTotal.cost ≤ 4 * (n : ℝ) / √(k : ℝ) := by
    have hsum : wTotal.cost ≤ (B : ℝ) * (2 * √(k : ℝ)) := by
      rw [show wTotal.cost = ∑ r : Fin B, (wBlock r).cost from
        DualAdversaryWitness.xorComposeSameOracle_cost wBlock]
      calc ∑ r : Fin B, (wBlock r).cost
          = ∑ r : Fin B, 2 * √((len r : ℕ) : ℝ) :=
            sum_congr rfl fun r _ => DualAdversaryWitness.pullback_cost _ _ _ _
        _ ≤ ∑ _r : Fin B, 2 * √(k : ℝ) :=
            sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hlen_le r))
                (by norm_num)
        _ = (B : ℝ) * (2 * √(k : ℝ)) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsqrt_k_pos : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
    have hsqrt_sq : √(k : ℝ) * √(k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg k)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2B : (B : ℝ) * (2 * √(k : ℝ)) ≤ 2 * (n : ℝ) / √(k : ℝ) + 2 * √(k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hB_le (by positivity : (0 : ℝ) ≤ 2 * √(k : ℝ))
      have h2 : ((n : ℝ) / (k : ℝ) + 1) * (2 * √(k : ℝ)) =
          2 * (n : ℝ) / √(k : ℝ) + 2 * √(k : ℝ) := by
        field_simp [hk_ne, hsqrt_k_pos.ne']
        nlinarith [hsqrt_sq]
      linarith
    have hsqrt_le : √(k : ℝ) ≤ (n : ℝ) / √(k : ℝ) := by
      rw [le_div_iff₀ hsqrt_k_pos, hsqrt_sq]; exact_mod_cast hkn
    have h4 : 2 * (n : ℝ) / √(k : ℝ) + 2 * ((n : ℝ) / √(k : ℝ)) = 4 * (n : ℝ) / √(k : ℝ) := by
      ring
    linarith
  -- Run the general dual adversary algorithm on `wTotal`.
  obtain ⟨Wsp, hFin, U, ψ₀, S_acc, hψ₀, halg⟩ :=
    exists_quantum_algorithm_of_dualAdversaryWitness hN1 wTotal
  let T : ℕ := Nat.ceil (6 * max wTotal.cost 1) - 1
  refine ⟨Wsp, hFin, U, ψ₀, S_acc, T, hψ₀, ?_, ?_⟩
  · -- Bound `T ≤ 24 n / √k`.
    have hsqrt_k_pos : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
    have hge1 : (1 : ℝ) ≤ (n : ℝ) / √(k : ℝ) := by
      rw [le_div_iff₀ hsqrt_k_pos, one_mul]
      calc √(k : ℝ) ≤ (k : ℝ) := by
            have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            nlinarith [Real.sq_sqrt (Nat.cast_nonneg k), Real.sqrt_nonneg (k : ℝ)]
        _ ≤ (n : ℝ) := by exact_mod_cast hkn
    have hmax_le : max wTotal.cost 1 ≤ 4 * (n : ℝ) / √(k : ℝ) :=
      max_le hcost_le (by rw [mul_div_assoc]; linarith)
    have hceil_pos : 1 ≤ Nat.ceil (6 * max wTotal.cost 1) := by
      have : (0 : ℝ) < 6 * max wTotal.cost 1 := by
        have : (1 : ℝ) ≤ max wTotal.cost 1 := le_max_right _ _
        linarith
      exact Nat.ceil_pos.mpr this
    have hT_le : (T : ℝ) < 6 * max wTotal.cost 1 := by
      dsimp [T]
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 6 * max wTotal.cost 1)
      linarith
    have h24 : 6 * (4 * (n : ℝ) / √(k : ℝ)) = 24 * (n : ℝ) / √(k : ℝ) := by ring
    linarith
  · -- Show `wTotal`'s target function on `z(x)` equals `booleanXor n x`.
    intro x
    have hmem : wildcardEncoding n k x ∘ eQ.symm ∈ Dn := ⟨x, rfl⟩
    have hbound := halg (wildcardEncoding n k x ∘ eQ.symm) hmem
    have hval_eq : booleanXor B (fun r => searchWithBoundedWildcards (len r) k
        ((wildcardEncoding n k x ∘ eQ.symm) ∘ eQ ∘ embedWildcardQuery (ι r))) =
        booleanXor n x := by
      have hblock_val : ∀ r : Fin B,
          searchWithBoundedWildcards (len r) k
            ((wildcardEncoding n k x ∘ eQ.symm) ∘ eQ ∘ embedWildcardQuery (ι r)) =
          booleanXor (len r) (x ∘ ι r) := fun r => by
        have hcomp : (wildcardEncoding n k x ∘ eQ.symm) ∘ eQ ∘ embedWildcardQuery (ι r) =
            wildcardEncoding (len r) k (x ∘ ι r) := by
          funext q
          simp only [Function.comp_apply, Equiv.symm_apply_apply]
          exact wildcardEncoding_embedWildcardQuery (ι r) x q
        rw [hcomp, searchWithBoundedWildcards_wildcardEncoding hk1]
      simp_rw [hblock_val]
      -- Verify `XOR` over the partition of `Fin n` into `B` contiguous blocks equals `XOR_n x`.
      let hpart_bij : Fin n ≃ Σ r : Fin B, Fin (len r) :=
        { toFun := fun i =>
            let r : Fin B := ⟨i.1 / k, by
              have hi : i.1 < n := i.2
              have hdiv : i.1 / k < B := by
                dsimp [B]
                have h1 : (i.1 / k) * k ≤ i.1 := Nat.div_mul_le_self i.1 k
                have h2 : i.1 + 1 ≤ n := hi
                have h3 : (i.1 / k + 1) * k ≤ n + k - 1 := by
                  have : (i.1 / k + 1) * k = (i.1 / k) * k + k := by ring
                  omega
                exact Nat.lt_of_succ_le (Nat.le_div_iff_mul_le hk1 |>.mpr h3)
              exact hdiv⟩
            ⟨r, ⟨i.1 % k, by
              have hmod : i.1 % k < k := Nat.mod_lt i.1 hk1
              have hdivmod : i.1 / k * k + i.1 % k = i.1 := by
                rw [mul_comm]; exact Nat.div_add_mod i.1 k
              dsimp [len, r]; omega⟩⟩
          invFun := fun p => ι p.1 p.2
          left_inv := fun i => Fin.ext (by
            change (i.1 / k) * k + i.1 % k = i.1
            rw [mul_comm]; exact Nat.div_add_mod i.1 k)
          right_inv := fun ⟨r, j⟩ => by
            have hj_lt : j.1 < k := lt_of_lt_of_le j.2 (hlen_le r)
            have hdiv : (r.1 * k + j.1) / k = r.1 := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk1,
                Nat.div_eq_of_lt hj_lt, zero_add]
            have hmod : (r.1 * k + j.1) % k = j.1 := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt]
            have hheq : ∀ {a b : ℕ} (hab : a = b) (u : Fin a) (v : Fin b),
                u.1 = v.1 → HEq u v := fun hab u v h => by subst hab; exact heq_of_eq (Fin.ext h)
            refine Sigma.ext (Fin.ext hdiv) ?_
            exact hheq (congrArg len (Fin.ext hdiv)) _ j hmod }
      have hwt_eq : weight x = ∑ r : Fin B, weight (x ∘ ι r) := by
        simp only [weight, Finset.card_filter]
        rw [← Equiv.sum_comp hpart_bij.symm, Fintype.sum_sigma]
        exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => rfl
      have hpar_eq : ∀ (m : ℕ) (u : BitString m), booleanXor m u = decide (Odd (weight u)) :=
        fun _ _ => rfl
      -- Compare parity via `ZMod 2` sum of bits.
      have hparity_zmod : ∀ (m : ℕ) (u : BitString m),
          (if booleanXor m u then (1 : ZMod 2) else 0) = (weight u : ZMod 2) := fun m u => by
        rw [hpar_eq]
        rcases Nat.even_or_odd (weight u) with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hnot : ¬ Odd (weight u) := by rw [Nat.not_odd_iff_even]; exact ⟨t, ht⟩
          simp only [decide_eq_true_eq, hnot, ↓reduceIte]
          rw [ht, Nat.cast_add]
          have : ∀ z : ZMod 2, z + z = 0 := by decide
          exact (this (t : ZMod 2)).symm
        · have hodd : Odd (weight u) := ⟨t, ht⟩
          simp only [decide_eq_true_eq, hodd, ↓reduceIte]
          rw [ht]
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]
      have hsum_zmod : (if booleanXor B (fun r => booleanXor (len r) (x ∘ ι r)) then (1 : ZMod 2)
            else 0) = (if booleanXor n x then (1 : ZMod 2) else 0) := by
        rw [hparity_zmod, hparity_zmod, hwt_eq, Nat.cast_sum]
        have hwt_B : (weight (fun r : Fin B => booleanXor (len r) (x ∘ ι r)) : ZMod 2) =
            ∑ r : Fin B, (if booleanXor (len r) (x ∘ ι r) then (1 : ZMod 2) else 0) := by
          simp only [weight, Finset.card_filter, Nat.cast_sum]
          exact sum_congr rfl fun r _ => by split_ifs <;> simp
        rw [hwt_B]
        exact sum_congr rfl fun r _ => hparity_zmod (len r) (x ∘ ι r)
      cases h1 : booleanXor B (fun r => booleanXor (len r) (x ∘ ι r)) <;>
        cases h2 : booleanXor n x <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hsum_zmod ⊢ <;>
        exact absurd hsum_zmod (by decide)
    simpa [T, hval_eq] using hbound

/-- **Theorem 2.12 (`thm:cmprs`, lower bound — Cornelissen–Mande–Patro–Raja–Sanyal 2025,
Theorem 4.2)**: any `T`-query quantum algorithm computing `SW_k` (`1 ≤ k ≤ n`) with two-sided error
`ε ≤ 1 / 2` satisfies `(1 - 2 √(ε (1 - ε))) · n ≤ 2 T √k`, i.e., `T = Ω(n / √k)`. -/
theorem searchWithBoundedWildcards_quantum_lower_bound {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {Wsp : Type*} [Fintype Wsp]
    (U : ℕ → State (Fintype.card (WildcardQuery n k)) Wsp →ₗᵢ[ℂ]
      State (Fintype.card (WildcardQuery n k)) Wsp)
    {ψ₀ : State (Fintype.card (WildcardQuery n k)) Wsp} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin (Fintype.card (WildcardQuery n k)) × Bool × Wsp)) {ε : ℝ}
    (hε : 2 * ε ≤ 1)
    (halg : ∀ x : BitString n,
      |measureProb (run U ψ₀ (wildcardEncoding n k x ∘ (Fintype.equivFin _).symm) T) S_acc -
        bitVal ℝ (booleanXor n x)| ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * (n : ℝ) ≤ 2 * (T : ℝ) * √(k : ℝ) := by
  classical
  let eQ := Fintype.equivFin (WildcardQuery n k)
  let N := Fintype.card (WildcardQuery n k)
  let enc : BitString n → BitString N := fun x => wildcardEncoding n k x ∘ eQ.symm
  have henc_inj : Function.Injective enc := fun x y h => by
    apply wildcardEncoding_injective hk1
    funext q
    have := congrFun h (eQ q)
    simpa [enc] using this
  have hflip_xor : ∀ (x : BitString n) (j : Fin n),
      booleanXor n (Function.update x j (!x j)) = !booleanXor n x := by
    intro x j
    exact Cslib.parity_update_not x j
  let A : Finset (BitString n) := Finset.univ.filter fun x => booleanXor n x = true
  let R : Finset (BitString N × BitString N) :=
    (A ×ˢ (Finset.univ : Finset (Fin n))).image fun p =>
      (enc p.1, enc (Function.update p.1 p.2 (!p.1 p.2)))
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hR_ne : R.Nonempty := by
    let x0 : BitString n := fun i => decide (i = ⟨0, hn1⟩)
    have hx0 : x0 ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change parityOn Finset.univ x0 = true
      rw [parityOn_eq_sum, Finset.sum_eq_single (⟨0, hn1⟩ : Fin n)]
      · simp [x0]
      · intro i _ hne; simp [x0, hne]; rfl
      · intro h; exact (h (mem_univ _)).elim
    exact ⟨(enc x0, enc (Function.update x0 ⟨0, hn1⟩ (!x0 ⟨0, hn1⟩))),
      mem_image.mpr ⟨(x0, ⟨0, hn1⟩), mem_product.mpr ⟨hx0, mem_univ _⟩, rfl⟩⟩
  have hδ : ∀ p ∈ R, ‖inner ℂ (run U ψ₀ p.1 T) (run U ψ₀ p.2 T)‖ ≤ 2 * √(ε * (1 - ε)) := by
    intro p hp
    obtain ⟨⟨x, j⟩, hmem, rfl⟩ := mem_image.mp hp
    have hxA : booleanXor n x = true := (mem_filter.mp (mem_product.mp hmem).1).2
    have hyB : booleanXor n (Function.update x j (!x j)) = false := by
      rw [hflip_xor, hxA]; rfl
    have h1 := halg x
    rw [hxA, bitVal_true] at h1
    have h2 := halg (Function.update x j (!x j))
    rw [hyB, bitVal_false, sub_zero] at h2
    refine norm_inner_le_two_mul_sqrt_of_measureProb (by rw [norm_run, hψ₀]) (by rw [norm_run, hψ₀])
      (by linarith [(abs_le.mp h1).1]) (by linarith [(abs_le.mp h2).2]) hε
  have hm : ∀ p ∈ R, n ≤ #{q ∈ R | q.1 = p.1} := by
    intro p hp
    obtain ⟨⟨x, j₀⟩, hmem, rfl⟩ := mem_image.mp hp
    have hxA : x ∈ A := (mem_product.mp hmem).1
    have hle := Finset.card_le_card_of_injOn
      (f := fun j : Fin n => (enc x, enc (Function.update x j (!x j))))
      (s := (Finset.univ : Finset (Fin n)))
      (t := {q ∈ R | q.1 = enc x})
      (fun j _ => mem_filter.mpr ⟨mem_image.mpr ⟨(x, j), mem_product.mpr ⟨hxA, mem_univ j⟩, rfl⟩,
        rfl⟩)
      (fun j₁ _ j₂ _ h => BitString.update_not_injective x (henc_inj (congrArg Prod.snd h)))
    simpa using hle
  have hm' : ∀ p ∈ R, n ≤ #{q ∈ R | q.2 = p.2} := by
    intro p hp
    obtain ⟨⟨x, j₀⟩, hmem, rfl⟩ := mem_image.mp hp
    let y := Function.update x j₀ (!x j₀)
    have hyB : booleanXor n y = false := by
      rw [hflip_xor, (mem_filter.mp (mem_product.mp hmem).1).2]; rfl
    have hle := Finset.card_le_card_of_injOn
      (f := fun j : Fin n => (enc (Function.update y j (!y j)), enc y))
      (s := (Finset.univ : Finset (Fin n)))
      (t := {q ∈ R | q.2 = enc y})
      (fun j _ => by
        refine mem_filter.mpr ⟨mem_image.mpr ⟨(Function.update y j (!y j), j),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [hflip_xor, hyB]; rfl⟩, mem_univ j⟩,
          Prod.ext rfl (congrArg enc (by simp))⟩, rfl⟩)
      (fun j₁ _ j₂ _ h => BitString.update_not_injective y (henc_inj (congrArg Prod.fst h)))
    simpa using hle
  have hL : ∀ p ∈ R, ∀ i : Fin N, p.1 i ≠ p.2 i →
      #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1} * #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2} ≤ k := by
    intro p hp i hpi
    obtain ⟨⟨x, j₀⟩, hmem, rfl⟩ := mem_image.mp hp
    let y := Function.update x j₀ (!x j₀)
    let wq : WildcardQuery n k := eQ.symm i
    have htrue_left : wildcardEncoding n k x wq = true →
        #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = enc x} ≤ #wq.coords := by
      intro hx_t
      refine (Finset.card_le_card (t := wq.coords.image fun j =>
          (enc x, enc (Function.update x j (!x j)))) ?_).trans card_image_le
      intro q hq
      obtain ⟨hqR, hqi, hq1⟩ := mem_filter.mp hq
      obtain ⟨⟨x', j⟩, _, rfl⟩ := mem_image.mp hqR
      have hxx : x' = x := henc_inj hq1
      subst hxx
      have hj_in : j ∈ wq.coords := by
        by_contra hnot
        apply hqi
        simp only [enc, Function.comp_apply]
        apply Bool.eq_iff_iff.mpr
        simp only [wildcardEncoding_eq_true_iff]
        refine ⟨fun h l => ?_, fun h l => ?_⟩
        · have hne : l.1 ≠ j := fun heq => hnot (heq ▸ l.2)
          rw [Function.update_of_ne hne]; exact h l
        · have hne : l.1 ≠ j := fun heq => hnot (heq ▸ l.2)
          have := h l; rwa [Function.update_of_ne hne] at this
      exact mem_image.mpr ⟨j, hj_in, rfl⟩
    have htrue_right : wildcardEncoding n k y wq = true →
        #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = enc y} ≤ #wq.coords := by
      intro hy_t
      refine (Finset.card_le_card (t := wq.coords.image fun j =>
          (enc (Function.update y j (!y j)), enc y)) ?_).trans card_image_le
      intro q hq
      obtain ⟨hqR, hqi, hq2⟩ := mem_filter.mp hq
      obtain ⟨⟨x', j⟩, _, rfl⟩ := mem_image.mp hqR
      have hyy : Function.update x' j (!x' j) = y := henc_inj hq2
      have hx'_eq : x' = Function.update y j (!y j) := by rw [← hyy]; simp
      have hj_in : j ∈ wq.coords := by
        by_contra hnot
        apply hqi
        simp only [enc, Function.comp_apply]
        rw [hx'_eq]
        have hupd_inv : Function.update (Function.update y j (!y j)) j
            (!(Function.update y j (!y j) j)) = y := by simp
        rw [hupd_inv]
        apply Bool.eq_iff_iff.mpr
        simp only [wildcardEncoding_eq_true_iff]
        refine ⟨fun h l => ?_, fun h l => ?_⟩
        · have hne : l.1 ≠ j := fun heq => hnot (heq ▸ l.2)
          have := h l; rwa [Function.update_of_ne hne] at this
        · have hne : l.1 ≠ j := fun heq => hnot (heq ▸ l.2)
          rw [Function.update_of_ne hne]; exact h l
      exact mem_image.mpr ⟨j, hj_in, Prod.ext (congrArg enc hx'_eq.symm) (congrArg enc hyy.symm)⟩
    have hfalse_right : wildcardEncoding n k x wq = true → wildcardEncoding n k y wq = false →
        #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = enc y} ≤ 1 := by
      intro hx_t hy_f
      refine card_le_one_iff_subset_singleton.mpr ⟨(enc x, enc y), fun q hq => ?_⟩
      obtain ⟨hqR, hqi, hq2⟩ := mem_filter.mp hq
      obtain ⟨⟨x', j⟩, _, rfl⟩ := mem_image.mp hqR
      have hyy : Function.update x' j (!x' j) = y := henc_inj hq2
      have hx'_eq : x' = Function.update y j (!y j) := by rw [← hyy]; simp
      have hx'_t : wildcardEncoding n k x' wq = true := by
        simp only [enc, Function.comp_apply, hyy] at hqi
        cases h' : wildcardEncoding n k x' wq
        · rw [h', hy_f] at hqi; exact (hqi rfl).elim
        · rfl
      have hj0_in : j₀ ∈ wq.coords := by
        by_contra hnot
        have : wildcardEncoding n k y wq = true := by
          rw [wildcardEncoding_eq_true_iff]
          intro l
          have hne : l.1 ≠ j₀ := fun h => hnot (h ▸ l.2)
          simp only [y, Function.update_of_ne hne]
          exact wildcardEncoding_eq_true_iff.mp hx_t l
        rw [this] at hy_f; exact Bool.noConfusion hy_f
      have hjj0 : j = j₀ := by
        by_contra hne
        have h1 := wildcardEncoding_eq_true_iff.mp hx'_t ⟨j₀, hj0_in⟩
        have h2 := wildcardEncoding_eq_true_iff.mp hx_t ⟨j₀, hj0_in⟩
        rw [hx'_eq, Function.update_of_ne (Ne.symm hne)] at h1
        simp only [y, Function.update_self] at h1
        rw [← h1] at h2
        cases x j₀ <;> simp at h2
      subst hjj0
      have hx'_x : x' = x := by rw [hx'_eq]; simp [y]
      exact mem_singleton.mpr (Prod.ext (congrArg enc hx'_x) (congrArg enc hyy))
    have hfalse_left : wildcardEncoding n k x wq = false → wildcardEncoding n k y wq = true →
        #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = enc x} ≤ 1 := by
      intro hx_f hy_t
      refine card_le_one_iff_subset_singleton.mpr ⟨(enc x, enc y), fun q hq => ?_⟩
      obtain ⟨hqR, hqi, hq1⟩ := mem_filter.mp hq
      obtain ⟨⟨x', j⟩, _, rfl⟩ := mem_image.mp hqR
      have hxx : x' = x := henc_inj hq1
      subst x'
      have hy'_t : wildcardEncoding n k (Function.update x j (!x j)) wq = true := by
        simp only [enc, Function.comp_apply] at hqi
        cases h' : wildcardEncoding n k (Function.update x j (!x j)) wq
        · rw [hx_f, h'] at hqi; exact (hqi rfl).elim
        · rfl
      have hj0_in : j₀ ∈ wq.coords := by
        by_contra hnot
        have : wildcardEncoding n k x wq = true := by
          rw [wildcardEncoding_eq_true_iff]
          intro l
          have hne : l.1 ≠ j₀ := fun h => hnot (h ▸ l.2)
          have := wildcardEncoding_eq_true_iff.mp hy_t l
          simpa [y, Function.update_of_ne hne] using this
        rw [this] at hx_f; exact Bool.noConfusion hx_f
      have hjj0 : j = j₀ := by
        by_contra hne
        have h1 := wildcardEncoding_eq_true_iff.mp hy'_t ⟨j₀, hj0_in⟩
        have h2 := wildcardEncoding_eq_true_iff.mp hy_t ⟨j₀, hj0_in⟩
        rw [Function.update_of_ne (Ne.symm hne)] at h1
        simp only [y, Function.update_self] at h2
        rw [← h1] at h2
        cases x j₀ <;> simp at h2
      subst hjj0
      exact mem_singleton.mpr rfl
    cases hx_w : wildcardEncoding n k x wq <;> cases hy_w : wildcardEncoding n k y wq
    · change wildcardEncoding n k x wq ≠ wildcardEncoding n k y wq at hpi
      rw [hx_w, hy_w] at hpi; exact (hpi rfl).elim
    · exact (Nat.mul_le_mul (hfalse_left hx_w hy_w) ((htrue_right hy_w).trans wq.card_le)).trans_eq
        (one_mul k)
    · exact (Nat.mul_le_mul ((htrue_left hx_w).trans wq.card_le) (hfalse_right hx_w hy_w)).trans_eq
        (mul_one k)
    · change wildcardEncoding n k x wq ≠ wildcardEncoding n k y wq at hpi
      rw [hx_w, hy_w] at hpi; exact (hpi rfl).elim
  have hadv := Cslib.Quantum.one_sub_mul_sqrt_le_two_mul_mul_sqrt U hψ₀ T hR_ne hδ hm hm' hL
  have hsqrt_nn : √((n : ℝ) * (n : ℝ)) = (n : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg n)
  simpa only [Nat.cast_mul, hsqrt_nn] using hadv

/-! ### Substituting low-degree polynomials into a multivariate polynomial -/

private theorem eval_mvPolynomial_mem_lowDegree {N M D : ℕ}
    (P : MvPolynomial (Fin N) ℝ) (r : Fin N → BitString M → ℝ)
    (hr : ∀ q, r q ∈ lowDegree ℝ (Fin M) D) :
    (fun x => MvPolynomial.eval (fun q => r q x) P) ∈
      lowDegree ℝ (Fin M) (P.totalDegree * D) := by
  have hasSum : (fun x => MvPolynomial.eval (fun q => r q x) P) =
      ∑ s ∈ P.support, fun x =>
        P.coeff s * ∏ q ∈ s.support, (r q x) ^ (s q) := by
    funext x
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.sum_apply]
    refine sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.eval_monomial]
    rfl
  rw [hasSum]
  refine sum_mem_lowDegree _ fun s hs => ?_
  have hdeg_s : ∑ q ∈ s.support, s q ≤ P.totalDegree := by
    have := MvPolynomial.le_totalDegree hs
    simpa [Finsupp.sum] using this
  have hprod : ∀ T : Finset (Fin N),
      (fun x => ∏ q ∈ T, (r q x) ^ (s q)) ∈ lowDegree ℝ (Fin M) ((∑ q ∈ T, s q) * D) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simpa using const_mem_lowDegree (R := ℝ) (ι := Fin M) 0 (1 : ℝ)
    | insert a T ha ih =>
      have hpow : (fun x => (r a x) ^ (s a)) ∈ lowDegree ℝ (Fin M) (s a * D) :=
        pow_mem_lowDegree (hr a) (s a)
      have hmul := mul_mem_lowDegree hpow ih
      have heq : s a * D + (∑ q ∈ T, s q) * D = (∑ q ∈ insert a T, s q) * D := by
        rw [sum_insert ha, Nat.add_mul]
      rw [heq] at hmul
      convert hmul using 1
      funext x; simp [prod_insert ha]
  have hterm : (fun x => P.coeff s * ∏ q ∈ s.support, (r q x) ^ (s q)) ∈
      lowDegree ℝ (Fin M) ((∑ q ∈ s.support, s q) * D) :=
    Submodule.smul_mem _ (P.coeff s) (hprod s.support)
  exact lowDegree_mono (Nat.mul_le_mul_right D hdeg_s) hterm

/-! ### Main Theorem 1.3 (`thm: subcube stifling adeg lifting`) -/

/-- **Main Theorem 1.3 (`thm: subcube stifling adeg lifting`, Section 3 of `arXiv:2607.04850`)**:
for every pair of Boolean functions `f : {0, 1}^n → {0, 1}` and `g : {0, 1}^m → {0, 1}`,
`√(μ(f)) · adeg(g) ≤ 955000 · adeg(f ∘ g)`, i.e., `adeg(f ∘ g) = Ω(√(μ(f)) · adeg(g))`. -/
theorem sqrt_subcubeStiflingNumber_mul_approxDegree_le_compose {n m : ℕ}
    (f : BooleanFunction n) (g : BooleanFunction m) :
    √(subcubeStiflingNumber f : ℝ) * (approxDegree (1 / 3) g : ℝ) ≤
      955000 * (approxDegree (1 / 3) (compose f g) : ℝ) := by
  classical
  let k : ℕ := subcubeStiflingNumber f
  by_cases hk0 : k = 0
  · rw [show subcubeStiflingNumber f = 0 from hk0]
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]
    positivity
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hkn : k ≤ n := subcubeStiflingNumber_le_card f
  have hn1 : 1 ≤ n := hk1.trans hkn
  by_cases hg0 : approxDegree (1 / 3) g = 0
  · rw [hg0]; simp only [Nat.cast_zero, mul_zero]; positivity
  -- Since `adeg(g) ≥ 1`, `g` is non-constant: pick `a0, a1 : BitString m` with `g a0 = false`,
  -- `g a1 = true`.
  have hg_nonconst : (∃ a0 : BitString m, g a0 = false) ∧ (∃ a1 : BitString m, g a1 = true) := by
    constructor
    · by_contra hall
      push Not at hall
      have htrue : ∀ x : BitString m, g x = true := fun x =>
        Bool.eq_true_of_not_eq_false (hall x)
      have hle0 : approxDegree (1 / 3) g ≤ 0 :=
        approxDegree_le_of_mem_lowDegree (const_mem_lowDegree 0 (1 : ℝ)) fun x => by
          simp [htrue x]
      exact hg0 (Nat.le_zero.mp hle0)
    · by_contra hall
      push Not at hall
      have hfalse : ∀ x : BitString m, g x = false := fun x =>
        Bool.eq_false_of_not_eq_true (hall x)
      have hle0 : approxDegree (1 / 3) g ≤ 0 :=
        approxDegree_le_of_mem_lowDegree (const_mem_lowDegree 0 (0 : ℝ)) fun x => by
          simp [hfalse x]
      exact hg0 (Nat.le_zero.mp hle0)
  obtain ⟨a0, ha0⟩ := hg_nonconst.1
  obtain ⟨a1, ha1⟩ := hg_nonconst.2
  -- Step 1: Quantum algorithm for `SW_k` (Theorem 2.12) with error `≤ 1/6` and `T ≤ 24 n / √k`.
  let eQ := Fintype.equivFin (WildcardQuery n k)
  let N := Fintype.card (WildcardQuery n k)
  obtain ⟨Wsp, _, U, ψ₀, S_acc, T, hψ₀, hT_le, halg⟩ :=
    exists_quantum_algorithm_searchWithBoundedWildcards hk1 hkn
  -- Step 2: Polynomial method (Theorem 2.8): `p_alg` has degree `≤ 2 T` and values in `[0, 1]`.
  let p_alg : BitString N → ℝ := fun z => measureProb (run U ψ₀ z T) S_acc
  have hp_alg_deg : p_alg ∈ lowDegree ℝ (Fin N) (2 * T) :=
    measureProb_run_mem_lowDegree U ψ₀ T S_acc
  have hp_alg_range : ∀ z : BitString N, -1 / 3 ≤ p_alg z ∧ p_alg z ≤ 4 / 3 := fun z => by
    have hnn : 0 ≤ p_alg z := measureProb_nonneg _ _
    have hle1 : p_alg z ≤ 1 := by
      have h := measureProb_le_measureProb_univ (run U ψ₀ z T) S_acc
      rw [measureProb_univ, norm_run, hψ₀, one_pow] at h
      exact h
    exact ⟨by linarith, by linarith⟩
  -- Step 3: Robust polynomialization (Theorem 2.9): `p_rob` of degree `≤ 2002*(2T) + 10010`
  -- with error `≤ 1/6` on `‖Δ‖_∞ ≤ 1/3`.
  obtain ⟨p_rob, hp_rob_deg, hp_rob_err⟩ :=
    exists_robust_mvPolynomial_sixth hp_alg_deg hp_alg_range
  -- Step 4: Approximate every wildcard query `q = (S, b)` to error `1/3` with degree
  -- `D = adeg(f∘g)` by stifling `f` outside `S` and plugging `a0`/`a1` into `g`.
  let D : ℕ := approxDegree (1 / 3) (compose f g)
  obtain ⟨p_fg, hp_fg_deg, hp_fg_err⟩ :=
    exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := compose f g)
  have hstif_k : IsSubcubeStifled f k := isSubcubeStifled_of_pos_le_subcubeStiflingNumber hk1 le_rfl
  have hwild_poly : ∀ q : WildcardQuery n k, ∃ r : BitString (n * m) → ℝ,
      r ∈ lowDegree ℝ (Fin (n * m)) D ∧
      ∀ w : BitString (n * m),
        |r w - bitVal ℝ (wildcardEncoding n k (fun i => g (unflatten w i)) q)| ≤ 1 / 3 := by
    intro q
    obtain ⟨c, hc⟩ := hstif_k q.coords q.card_le q.vals
    let sub : BitString (n * m) → BitString (n * m) := fun w =>
      flatten fun i : Fin n =>
        if hi : i ∈ q.coords then unflatten w i
        else if c ⟨i, Finset.mem_compl.mpr hi⟩ then a1 else a0
    have hsub_deg : ∀ idx : Fin (n * m),
        (fun w : BitString (n * m) => bitVal ℝ (sub w idx)) ∈ lowDegree ℝ (Fin (n * m)) 1 := by
      intro idx
      let i := (finProdFinEquiv.symm idx).1
      let j := (finProdFinEquiv.symm idx).2
      have hfl : ∀ w : BitString (n * m), sub w idx =
          (if hi' : i ∈ q.coords then unflatten w i
            else if c ⟨i, Finset.mem_compl.mpr hi'⟩ then a1 else a0) j :=
        fun w => flatten_apply _ idx
      by_cases hi : i ∈ q.coords
      · have hfun : (fun w : BitString (n * m) => bitVal ℝ (sub w idx)) =
            fun w => bitVal ℝ (w (finProdFinEquiv (i, j))) := by
          funext w; rw [hfl w]; simp only [hi, ↓reduceDIte, unflatten_apply]
        rw [hfun]
        exact bitVal_mem_lowDegree (finProdFinEquiv (i, j))
      · have hfun : (fun w : BitString (n * m) => bitVal ℝ (sub w idx)) =
            fun _ => bitVal ℝ ((if c ⟨i, Finset.mem_compl.mpr hi⟩ then a1 else a0) j) := by
          funext w; rw [hfl w]; simp only [hi, ↓reduceDIte]
        rw [hfun]
        exact const_mem_lowDegree 1 _
    refine ⟨fun w => p_fg (sub w), comp_mem_lowDegree hsub_deg hp_fg_deg, fun w => ?_⟩
    have hfg_eq : compose f g (sub w) =
        wildcardEncoding n k (fun i => g (unflatten w i)) q := by
      have h1 : compose f g (sub w) = f (fun i : Fin n =>
          g (if hi : i ∈ q.coords then unflatten w i
            else if c ⟨i, Finset.mem_compl.mpr hi⟩ then a1 else a0)) := by
        dsimp [sub]; rw [compose_flatten]
      have harg : (fun i : Fin n =>
            g (if hi : i ∈ q.coords then unflatten w i
              else if c ⟨i, Finset.mem_compl.mpr hi⟩ then a1 else a0)) =
          patchString q.coords (fun i : q.coords => g (unflatten w i.1)) c := by
        funext i
        by_cases hi : i ∈ q.coords
        · simp [hi, patchString_of_mem]
        · rw [patchString_of_notMem hi]
          simp only [hi, ↓reduceDIte]
          cases hc_i : c ⟨i, Finset.mem_compl.mpr hi⟩ <;> simp [ha0, ha1]
      rw [h1, harg]
      have hres := congrFun hc (fun i : q.coords => g (unflatten w i.1))
      rw [restrictOutside_apply, pointIndicator_apply] at hres
      rw [hres]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, wildcardEncoding_eq_true_iff, funext_iff]
    simpa [hfg_eq] using hp_fg_err (sub w)
  choose r hr_deg hr_err using hwild_poly
  -- Step 5: Compose `p_rob` with `r` to `1/3`-approximate `XOR_n ∘ g` with degree
  -- `≤ deg(p_rob) * D`.
  let P_comp : BitString (n * m) → ℝ := fun w =>
    MvPolynomial.eval (fun p : Fin N => r (eQ.symm p) w) p_rob
  have hP_comp_deg : P_comp ∈ lowDegree ℝ (Fin (n * m)) (p_rob.totalDegree * D) :=
    eval_mvPolynomial_mem_lowDegree p_rob (fun p => r (eQ.symm p)) (fun p => hr_deg (eQ.symm p))
  have hP_comp_err : ∀ w : BitString (n * m),
      |P_comp w - bitVal ℝ (compose (booleanXor n) g w)| ≤ ((1 / 3 : ℝ≥0) : ℝ) := by
    intro w
    let x : BitString n := fun i => g (unflatten w i)
    let z : BitString N := wildcardEncoding n k x ∘ eQ.symm
    let Δ : Fin N → ℝ := fun p => r (eQ.symm p) w - bitVal ℝ (z p)
    have hΔ : ∀ p : Fin N, |Δ p| ≤ 1 / 3 := fun p => hr_err (eQ.symm p) w
    have h1 : |P_comp w - p_alg z| ≤ 1 / 6 := by
      have h := hp_rob_err z Δ hΔ
      have harg : (fun p : Fin N => bitVal ℝ (z p) + Δ p) = fun p => r (eQ.symm p) w := by
        funext p; dsimp [Δ]; ring
      simpa [P_comp, harg] using h
    have h2 : |p_alg z - bitVal ℝ (booleanXor n x)| ≤ 1 / 6 := halg x
    have hcomp_eq : compose (booleanXor n) g w = booleanXor n x := by
      rw [compose_apply]; congr 1; funext i; congr 1; funext j; exact (unflatten_apply w i j).symm
    rw [hcomp_eq]
    have htri : |P_comp w - bitVal ℝ (booleanXor n x)| ≤
        |P_comp w - p_alg z| + |p_alg z - bitVal ℝ (booleanXor n x)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (P_comp w - p_alg z)
        (p_alg z - bitVal ℝ (booleanXor n x))
    norm_num at h1 h2 ⊢
    linarith
  have hadeg_xor_le : approxDegree (1 / 3) (compose (booleanXor n) g) ≤ p_rob.totalDegree * D :=
    approxDegree_le_of_mem_lowDegree hP_comp_deg hP_comp_err
  -- Step 6: Combine with Sherstov's XOR composition lower bound (Theorem 2.10) and cancel `n`.
  have hxor_lb := mul_approxDegree_le_compose_booleanXor (n := n) g
  have hcomb_nat : n * approxDegree (1 / 3) g ≤ 9 * (p_rob.totalDegree * D) :=
    hxor_lb.trans (Nat.mul_le_mul_left 9 hadeg_xor_le)
  have hcomb_R : (n : ℝ) * (approxDegree (1 / 3) g : ℝ) ≤
      9 * ((p_rob.totalDegree : ℝ) * (D : ℝ)) := by exact_mod_cast hcomb_nat
  have hsqrt_k_pos : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h1_le_ratio : (1 : ℝ) ≤ (n : ℝ) / √(k : ℝ) := by
    rw [le_div_iff₀ hsqrt_k_pos, one_mul]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hsq : √(k : ℝ) ≤ (k : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg k), Real.sqrt_nonneg (k : ℝ)]
    exact hsq.trans (by exact_mod_cast hkn)
  have hdeg_rob_R : (p_rob.totalDegree : ℝ) ≤ 106106 * ((n : ℝ) / √(k : ℝ)) := by
    have h1 : (p_rob.totalDegree : ℝ) ≤ 2002 * (2 * (T : ℝ)) + 10010 := by
      exact_mod_cast hp_rob_deg
    have h2 : (T : ℝ) ≤ 24 * ((n : ℝ) / √(k : ℝ)) := by
      simpa [mul_div_assoc] using hT_le
    linarith
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hprod_le : (n : ℝ) * (approxDegree (1 / 3) g : ℝ) ≤
      955000 * ((n : ℝ) / √(k : ℝ)) * (D : ℝ) := by
    have h1 : 9 * ((p_rob.totalDegree : ℝ) * (D : ℝ)) ≤
        9 * (106106 * ((n : ℝ) / √(k : ℝ)) * (D : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdeg_rob_R hD_nn) (by norm_num)
    have hpos : (0 : ℝ) ≤ (n : ℝ) / √(k : ℝ) * (D : ℝ) := by positivity
    linarith
  -- Multiply by `√k` and divide by `n > 0`.
  have hmul_sqrt : (n : ℝ) * (√(k : ℝ) * (approxDegree (1 / 3) g : ℝ)) ≤
      (n : ℝ) * (955000 * (D : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hprod_le hsqrt_k_pos.le
    have hlhs : √(k : ℝ) * ((n : ℝ) * (approxDegree (1 / 3) g : ℝ)) =
        (n : ℝ) * (√(k : ℝ) * (approxDegree (1 / 3) g : ℝ)) := by ring
    have hrhs : √(k : ℝ) * (955000 * ((n : ℝ) / √(k : ℝ)) * (D : ℝ)) =
        (n : ℝ) * (955000 * (D : ℝ)) := by field_simp [hsqrt_k_pos.ne']
    linarith
  exact le_of_mul_le_mul_left hmul_sqrt hn_pos

/-! ### Sherstov's composition upper bound (`adeg(f ∘ g) = O(adeg(f) · adeg(g))`) -/

private theorem exists_approx_sixth_of_third {n : ℕ} (f : BooleanFunction n) :
    ∃ pf6 : BitString n → ℝ,
      pf6 ∈ lowDegree ℝ (Fin n) (81 * approxDegree (1 / 3) f) ∧
      ∀ x : BitString n, |pf6 x - bitVal ℝ (f x)| ≤ 1 / 6 := by
  let df : ℕ := approxDegree (1 / 3) f
  obtain ⟨pf, hpf_deg, hpf_err⟩ := exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := f)
  let amp : ℝ → ℝ := fun u => (3 * u - u ^ 3) / 2
  have hamp_mono : ∀ x y : ℝ, -1 ≤ x → x ≤ y → y ≤ 1 → amp x ≤ amp y := by
    intro x y hx hxy hy
    have hdiff : amp y - amp x = (y - x) * (3 - (x ^ 2 + x * y + y ^ 2)) / 2 := by
      dsimp [amp]; ring
    have hbd : x ^ 2 + x * y + y ^ 2 ≤ 3 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
    have : 0 ≤ (y - x) * (3 - (x ^ 2 + x * y + y ^ 2)) / 2 := by nlinarith
    linarith
  have hamp_odd : ∀ u : ℝ, amp (-u) = -amp u := fun u => by dsimp [amp]; ring
  have hamp_one : amp 1 = 1 := by dsimp [amp]; norm_num
  have hamp_step : ∀ {d : ℕ} {h : BitString n → ℝ},
      h ∈ lowDegree ℝ (Fin n) d → (fun x => amp (h x)) ∈ lowDegree ℝ (Fin n) (3 * d) := by
    intro d h hh
    have h3 : (fun x => h x ^ 3) ∈ lowDegree ℝ (Fin n) (3 * d) := pow_mem_lowDegree hh 3
    have h1 : h ∈ lowDegree ℝ (Fin n) (3 * d) := lowDegree_mono (by omega) hh
    have hcomb : (fun x => (3 / 2 : ℝ) * h x - (1 / 2 : ℝ) * h x ^ 3) ∈
        lowDegree ℝ (Fin n) (3 * d) :=
      Submodule.sub_mem _ (Submodule.smul_mem _ (3 / 2 : ℝ) h1)
        (Submodule.smul_mem _ (1 / 2 : ℝ) h3)
    convert hcomb using 1
    funext x; dsimp [amp]; ring
  let q0 : BitString n → ℝ := fun x => (3 / 5 : ℝ) * (2 * pf x - 1)
  have hq0_deg : q0 ∈ lowDegree ℝ (Fin n) df := by
    have h1 : (fun x => (6 / 5 : ℝ) * pf x - (3 / 5 : ℝ)) ∈ lowDegree ℝ (Fin n) df :=
      Submodule.sub_mem _ (Submodule.smul_mem _ (6 / 5 : ℝ) hpf_deg)
        (const_mem_lowDegree df (3 / 5 : ℝ))
    convert h1 using 1
    funext x; dsimp [q0]; ring
  let q4 : BitString n → ℝ := fun x => amp (amp (amp (amp (q0 x))))
  have hq4_deg : q4 ∈ lowDegree ℝ (Fin n) (81 * df) := by
    have h1 := hamp_step hq0_deg
    have h2 := hamp_step h1
    have h3 := hamp_step h2
    have h4 := hamp_step h3
    exact lowDegree_mono (by omega) h4
  let pf6 : BitString n → ℝ := fun x => (1 + q4 x) / 2
  have hpf6_deg : pf6 ∈ lowDegree ℝ (Fin n) (81 * df) := by
    have h1 : (fun x => (1 / 2 : ℝ) + (1 / 2 : ℝ) * q4 x) ∈ lowDegree ℝ (Fin n) (81 * df) :=
      Submodule.add_mem _ (const_mem_lowDegree (81 * df) (1 / 2 : ℝ))
        (Submodule.smul_mem _ (1 / 2 : ℝ) hq4_deg)
    convert h1 using 1
    funext x; dsimp [pf6]; ring
  have hamp4_pos : ∀ u : ℝ, 1 / 5 ≤ u → u ≤ 1 → 2 / 3 ≤ amp (amp (amp (amp u))) ∧
      amp (amp (amp (amp u))) ≤ 1 := by
    intro u hu1 hu2
    have h1 : 29 / 100 ≤ amp u ∧ amp u ≤ 1 := by
      have ha := hamp_mono (1 / 5) u (by norm_num) hu1 hu2
      have hb := hamp_mono u 1 (by linarith) hu2 le_rfl
      have hval : (29 / 100 : ℝ) ≤ amp (1 / 5) := by dsimp [amp]; norm_num
      exact ⟨hval.trans ha, hb.trans_eq hamp_one⟩
    have h2 : 42 / 100 ≤ amp (amp u) ∧ amp (amp u) ≤ 1 := by
      have ha := hamp_mono (29 / 100) (amp u) (by norm_num) h1.1 h1.2
      have hb := hamp_mono (amp u) 1 (by linarith) h1.2 le_rfl
      have hval : (42 / 100 : ℝ) ≤ amp (29 / 100) := by dsimp [amp]; norm_num
      exact ⟨hval.trans ha, hb.trans_eq hamp_one⟩
    have h3 : 59 / 100 ≤ amp (amp (amp u)) ∧ amp (amp (amp u)) ≤ 1 := by
      have ha := hamp_mono (42 / 100) (amp (amp u)) (by norm_num) h2.1 h2.2
      have hb := hamp_mono (amp (amp u)) 1 (by linarith) h2.2 le_rfl
      have hval : (59 / 100 : ℝ) ≤ amp (42 / 100) := by dsimp [amp]; norm_num
      exact ⟨hval.trans ha, hb.trans_eq hamp_one⟩
    have ha := hamp_mono (59 / 100) (amp (amp (amp u))) (by norm_num) h3.1 h3.2
    have hb := hamp_mono (amp (amp (amp u))) 1 (by linarith) h3.2 le_rfl
    have hval : (2 / 3 : ℝ) ≤ amp (59 / 100) := by dsimp [amp]; norm_num
    exact ⟨hval.trans ha, hb.trans_eq hamp_one⟩
  refine ⟨pf6, hpf6_deg, fun x => ?_⟩
  have herr := abs_le.mp (hpf_err x)
  norm_num at herr
  cases hfx : f x
  · rw [hfx, bitVal_false] at herr
    rw [bitVal_false]
    have hq : 1 / 5 ≤ -q0 x ∧ -q0 x ≤ 1 := by dsimp [q0]; constructor <;> linarith
    have h4 := hamp4_pos (-q0 x) hq.1 hq.2
    have hneg : q4 x = -amp (amp (amp (amp (-q0 x)))) := by
      dsimp [q4]; simp [hamp_odd]
    rw [abs_le]; dsimp [pf6]; constructor <;> linarith
  · rw [hfx, bitVal_true] at herr
    rw [bitVal_true]
    have hq : 1 / 5 ≤ q0 x ∧ q0 x ≤ 1 := by dsimp [q0]; constructor <;> linarith
    have h4 := hamp4_pos (q0 x) hq.1 hq.2
    rw [abs_le]; dsimp [pf6, q4]; constructor <;> linarith

/-- **Sherstov's approximate degree composition upper bound** (Sherstov 2013, cited in §1):
for all Boolean functions `f : {0, 1}^n → {0, 1}` and `g : {0, 1}^m → {0, 1}`,
`adeg(f ∘ g) ≤ (162162 · adeg(f) + 10010) · adeg(g)`. Together with
`sqrt_subcubeStiflingNumber_mul_approxDegree_le_compose`, this yields tight composition
`adeg(f ∘ g) = Θ(adeg(f) · adeg(g))` whenever `adeg(f) = O(√μ(f))`. -/
theorem approxDegree_compose_le_of_robust {n m : ℕ}
    (f : BooleanFunction n) (g : BooleanFunction m) :
    approxDegree (1 / 3) (compose f g) ≤
      (162162 * approxDegree (1 / 3) f + 10010) * approxDegree (1 / 3) g := by
  let dg : ℕ := approxDegree (1 / 3) g
  obtain ⟨pf6, hpf6_deg, hpf6_err⟩ := exists_approx_sixth_of_third f
  obtain ⟨pg, hpg_deg, hpg_err⟩ := exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := g)
  have hpf6_range : ∀ x : BitString n, -1 / 3 ≤ pf6 x ∧ pf6 x ≤ 4 / 3 := fun x => by
    have h := abs_le.mp (hpf6_err x)
    cases hfx : f x <;> rw [hfx] at h
    · rw [bitVal_false] at h; constructor <;> linarith
    · rw [bitVal_true] at h; constructor <;> linarith
  -- Apply Sherstov's robust polynomial theorem (Theorem 2.9) to `pf6`.
  obtain ⟨p_rob, hp_rob_deg, hp_rob_err⟩ :=
    exists_robust_mvPolynomial_sixth hpf6_deg hpf6_range
  let rBlock : Fin n → BitString (n * m) → ℝ := fun i w => pg (unflatten w i)
  have hrBlock_deg : ∀ i : Fin n, rBlock i ∈ lowDegree ℝ (Fin (n * m)) dg := by
    intro i
    have hcoord : ∀ j : Fin m,
        (fun w : BitString (n * m) => bitVal ℝ (unflatten w i j)) ∈
          lowDegree ℝ (Fin (n * m)) 1 := fun j => by
      have hfun : (fun w : BitString (n * m) => bitVal ℝ (unflatten w i j)) =
          fun w => bitVal ℝ (w (finProdFinEquiv (i, j))) :=
        funext fun w => congrArg (bitVal ℝ) (unflatten_apply w i j)
      rw [hfun]
      exact bitVal_mem_lowDegree (finProdFinEquiv (i, j))
    exact comp_mem_lowDegree hcoord hpg_deg
  let P : BitString (n * m) → ℝ := fun w => MvPolynomial.eval (fun i => rBlock i w) p_rob
  have hP_deg : P ∈ lowDegree ℝ (Fin (n * m)) (p_rob.totalDegree * dg) :=
    eval_mvPolynomial_mem_lowDegree p_rob rBlock hrBlock_deg
  have hP_err : ∀ w : BitString (n * m),
      |P w - bitVal ℝ (compose f g w)| ≤ ((1 / 3 : ℝ≥0) : ℝ) := by
    intro w
    let x : BitString n := fun i => g (unflatten w i)
    let Δ : Fin n → ℝ := fun i => rBlock i w - bitVal ℝ (x i)
    have hΔ : ∀ i : Fin n, |Δ i| ≤ 1 / 3 := fun i => by
      have h := hpg_err (unflatten w i)
      norm_num at h
      exact h
    have h1 : |P w - pf6 x| ≤ 1 / 6 := by
      have h := hp_rob_err x Δ hΔ
      have harg : (fun i : Fin n => bitVal ℝ (x i) + Δ i) = fun i => rBlock i w := by
        funext i; dsimp [Δ]; ring
      simpa [P, harg] using h
    have h2 : |pf6 x - bitVal ℝ (f x)| ≤ 1 / 6 := hpf6_err x
    have hcomp_eq : compose f g w = f x := by
      rw [compose_apply]; congr 1; funext i; congr 1; funext j; exact (unflatten_apply w i j).symm
    rw [hcomp_eq]
    have htri : |P w - bitVal ℝ (f x)| ≤ |P w - pf6 x| + |pf6 x - bitVal ℝ (f x)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (P w - pf6 x) (pf6 x - bitVal ℝ (f x))
    norm_num
    linarith
  have hle : approxDegree (1 / 3) (compose f g) ≤ p_rob.totalDegree * dg :=
    approxDegree_le_of_mem_lowDegree hP_deg hP_err
  exact hle.trans (Nat.mul_le_mul_right dg (hp_rob_deg.trans (by omega)))

end Papers.arxiv_2607_04850
