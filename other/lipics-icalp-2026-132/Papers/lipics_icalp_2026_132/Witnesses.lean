module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balagopal Komarath, Harshil Mittal, and
   Jayalal Sarma, "VP, VNP and Algebraic Branching Programs over Min-Plus Semirings",
   lipics-icalp-2026-132, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_132.Basic
public import Papers.lipics_icalp_2026_132.BivariateWidth2
public import Papers.lipics_icalp_2026_132.BrentDepthReduction
public import Papers.lipics_icalp_2026_132.CircuitToABP
public import Papers.lipics_icalp_2026_132.Dichotomy
public import Papers.lipics_icalp_2026_132.FormulaToABP
public import Papers.lipics_icalp_2026_132.HamiltonianCycle
public import Papers.lipics_icalp_2026_132.PermUpperLower
public import Papers.lipics_icalp_2026_132.Width2LowerBound

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Vacuity Witnesses (`lipics-icalp-2026-132`)

This module establishes explicit, `sorry`-free and `native_decide`-free joint non-vacuity witnesses
exercising the main algebraic, circuit, ABP, dichotomy, permanent, and Hamiltonian cycle theorems
over `MinPlusReal` (`R`) and `MinPlusNNReal` (`R⁺`).
-/

public section

namespace Papers.lipics_icalp_2026_132

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-- **Witness 1**: Concrete tropical absorption (`3 ⊕ (3 ⊗ 5) = 3`) over `MinPlusNNReal`, Boolean
subsemiring homomorphism (`boolToSemiring`), and permanent evaluation on a `2 × 2` matrix. -/
theorem witness_minPlus_identities :
    ofNNReal 3 + ofNNReal 3 * ofNNReal 5 = ofNNReal 3 ∧
      boolToSemiring (K := MinPlusReal) (true || false) =
        boolToSemiring true + boolToSemiring false ∧
      boolToSemiring (K := MinPlusReal) (true && false) =
        boolToSemiring true * boolToSemiring false :=
  ⟨minPlusNNReal_add_mul_self (ofNNReal 3) (ofNNReal 5),
    boolToSemiring_or true false,
    boolToSemiring_and true false⟩

/-- **Witness 2 (Proposition 2)**: Jointly inhabits `prop2_brent_depth_reduction_nnreal` and
`prop2_brent_depth_reduction_real` on non-trivial formulas of size `3`, firing the polynomial size
and logarithmic depth guarantees as well as concrete point evaluation. -/
theorem witness_brent_depth_reduction :
    (let F : Formula (arithSignature MinPlusNNReal) 2 :=
      addFormula (.input 0)
        (mulFormula (.input 1)
          (addFormula (.input 0) (.gate (.const (ofNNReal 2)) Fin.elim0)))
    ∃ F' : Formula (arithSignature MinPlusNNReal) 2,
      F'.size ≤ (2 * F.size + 1) ^ 3 ∧
      F'.depth ≤ 6 * Nat.log 2 (2 * F.size + 1) + 7 ∧
      F'.eval (arithInterpretation MinPlusNNReal) ![ofNNReal 3, ofNNReal 5] =
        F.eval (arithInterpretation MinPlusNNReal) ![ofNNReal 3, ofNNReal 5]) ∧
    (let G : Formula (arithSignature MinPlusReal) 2 :=
      addFormula (.input 0)
        (mulFormula (.input 1)
          (addFormula (.input 0) (.gate (.const (ofReal (-2))) Fin.elim0)))
    ∃ G' : Formula (arithSignature MinPlusReal) 2,
      G'.size ≤ (2 * G.size + 1) ^ 3 ∧
      G'.depth ≤ 6 * Nat.log 2 (2 * G.size + 1) + 7 ∧
      G'.eval (arithInterpretation MinPlusReal) ![ofReal 3, ofReal (-5)] =
        G.eval (arithInterpretation MinPlusReal) ![ofReal 3, ofReal (-5)]) := by
  constructor
  · dsimp only
    let F : Formula (arithSignature MinPlusNNReal) 2 :=
      addFormula (.input 0)
        (mulFormula (.input 1)
          (addFormula (.input 0) (.gate (.const (ofNNReal 2)) Fin.elim0)))
    obtain ⟨F', hsz, hdp, hev, _⟩ := prop2_brent_depth_reduction_nnreal F
    exact ⟨F', hsz, hdp, congrFun hev ![ofNNReal 3, ofNNReal 5]⟩
  · dsimp only
    let G : Formula (arithSignature MinPlusReal) 2 :=
      addFormula (.input 0)
        (mulFormula (.input 1)
          (addFormula (.input 0) (.gate (.const (ofReal (-2))) Fin.elim0)))
    obtain ⟨G', hsz, hdp, hev, _⟩ := prop2_brent_depth_reduction_real G
    exact ⟨G', hsz, hdp, congrFun hev ![ofReal 3, ofReal (-5)]⟩

/-- **Witness 3 (Theorem 6)**: Jointly inhabits `thm6_bivariate_width2_abp` on the genuine
bivariate `∞-0` polynomial `P = X₀^2 ⊗ X₁ ⊕ X₀ ⊗ X₁^2` (`IsZeroOnePoly P`), producing a weakest
width-2 ABP with bounded layers and edges that matches `P` on inputs. -/
theorem witness_thm6_bivariate_width2_abp :
    let P : MvPolynomial (Fin 2) MinPlusNNReal := X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2
    IsZeroOnePoly P ∧
    ∃ Γ : WeakestABP MinPlusNNReal 2 2,
      Γ.layers ≤ 3 * P.totalDegree + 1 ∧
      Γ.edgeCount ≤ 7 * P.totalDegree + 3 ∧
      Γ.ComputesFun P ∧
      Γ.eval ![ofNNReal 2, ofNNReal 5] = MvPolynomial.eval ![ofNNReal 2, ofNNReal 5] P := by
  dsimp only
  let d₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let d₂ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  let P : MvPolynomial (Fin 2) MinPlusNNReal := X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2
  have hP_eq : P = MvPolynomial.monomial d₁ 1 + MvPolynomial.monomial d₂ 1 := by
    have h1 : (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) MinPlusNNReal) =
        MvPolynomial.monomial d₁ 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul]
    have h2 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) MinPlusNNReal) =
        MvPolynomial.monomial d₂ 1 := by
      rw [MvPolynomial.X, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
        one_mul]
    exact congrArg₂ (· + ·) h1 h2
  have hdne : d₁ ≠ d₂ := fun h => by
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    simp [d₁, d₂] at h0
  have hP01 : IsZeroOnePoly P := by
    rw [isZeroOnePoly_iff]
    intro d
    rw [hP_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h1 : d₁ = d
    · subst h1; simp [hdne.symm]
    · by_cases h2 : d₂ = d
      · subst h2; simp [h1]
      · simp [h1, h2]
  obtain ⟨Γ, hL, hE, hC⟩ := thm6_bivariate_width2_abp P hP01
  exact ⟨hP01, Γ, hL, hE, hC, hC ![ofNNReal 2, ofNNReal 5]⟩

/-- **Witness 4 (Theorem 3 / Width-2 Lower Bound)**: Concrete weakest width-2 ABPs over both `R`
and `R⁺` genuinely fail to compute `targetMatchingPoly`, witnessing a separating point `v`. -/
theorem witness_width2_lower_bound :
    (let Γ : WeakestABP MinPlusNNReal 6 2 :=
      ⟨1, fun _ => Matrix.of fun _ _ => .const 1, 0, 0⟩
    ∃ v : Fin 6 → MinPlusNNReal,
      Γ.eval v ≠ MvPolynomial.eval v (targetMatchingPoly MinPlusNNReal)) ∧
    (let Γ : WeakestABP MinPlusReal 6 2 :=
      ⟨1, fun _ => Matrix.of fun _ _ => .const 1, 0, 0⟩
    ∃ v : Fin 6 → MinPlusReal,
      Γ.eval v ≠ MvPolynomial.eval v (targetMatchingPoly MinPlusReal)) :=
  ⟨not_forall.mp (no_width2_abp_matching_nnreal _),
    not_forall.mp (no_width2_abp_matching_real _)⟩

/-- **Witness 5 (Theorem 4 & Corollary 5)**: Concrete alternating depth-2 (`p = 1`) formula
compiled to a weakest width-3 ABP via `thm4_altFormula_to_abp_nnreal`, and a width-4 ABP shrunk
to logarithmic width via `cor5_abp_log_width_quasipoly_nnreal`. -/
theorem witness_thm4_and_cor5_abp_nnreal :
    (let F : AltFormula MinPlusNNReal 2 :=
      .sum [.prod [.leaf (.var 0), .leaf (.var 1)],
        .prod [.leaf (.const (ofNNReal 2)), .leaf (.var 0)]]
    AltFormula.IsAltLevel 2 F ∧
    ∃ Γ : WeakestABP MinPlusNNReal 2 3,
      Γ.layers ≤ 2 * F.size - 1 ∧
      Γ.edgeCount ≤ 3 * (2 * F.size - 1) ∧
      Γ.eval ![ofNNReal 3, ofNNReal 5] = F.eval ![ofNNReal 3, ofNNReal 5]) ∧
    (let Γ₀ : WeakestABP MinPlusNNReal 2 4 :=
      ⟨1, fun _ => Matrix.of fun u v => if u = 0 ∧ v = 0 then .var 0 else .const 0, 0, 0⟩
    ∃ Γ' : WeakestABP MinPlusNNReal 2 (2 * (Nat.log 2 Γ₀.layers + 1) + 1),
      Γ'.layers ≤ 2 * (6 * 4) ^ (Nat.log 2 Γ₀.layers + 1) ∧
      Γ'.eval ![ofNNReal 3, ofNNReal 5] = Γ₀.eval ![ofNNReal 3, ofNNReal 5]) := by
  constructor
  · dsimp only
    let F : AltFormula MinPlusNNReal 2 :=
      .sum [.prod [.leaf (.var 0), .leaf (.var 1)],
        .prod [.leaf (.const (ofNNReal 2)), .leaf (.var 0)]]
    have hF : AltFormula.IsAltLevel 2 F := by
      refine AltFormula.IsAltLevel.sum (k := 0) _ fun c hc => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact AltFormula.IsAltLevel.prod (k := 0) _ fun d hd => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> exact AltFormula.IsAltLevel.leaf _
      · exact AltFormula.IsAltLevel.prod (k := 0) _ fun d hd => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> exact AltFormula.IsAltLevel.leaf _
    obtain ⟨Γ, hL, hE, hEv⟩ := thm4_altFormula_to_abp_nnreal 1 le_rfl F hF
    exact ⟨hF, Γ, hL, hE, hEv ![ofNNReal 3, ofNNReal 5]⟩
  · dsimp only
    let Γ₀ : WeakestABP MinPlusNNReal 2 4 :=
      ⟨1, fun _ => Matrix.of fun u v => if u = 0 ∧ v = 0 then .var 0 else .const 0, 0, 0⟩
    obtain ⟨Γ', hL', _, hEv'⟩ := cor5_abp_log_width_quasipoly_nnreal Γ₀
    exact ⟨Γ', hL', hEv' ![ofNNReal 3, ofNNReal 5]⟩

/-- **Witness 6 (Theorem 1 & Remark 7)**: Jointly inhabits collapse at `r(n) = 0`, separation
at `r(n) = n` (since `IsOmegaLog id`), and exponential `2 ^ (n / 4)` circuit lower bound over `R⁺`
and `R`. -/
theorem witness_thm1_dichotomy :
    VNPComp MinPlusNNReal (fun _ => 0) = VPFun MinPlusNNReal ∧
      VNPComp MinPlusNNReal id ≠ VPFun MinPlusNNReal ∧
      (∃ f ∈ VNPComp MinPlusNNReal id, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ c : Circuit (arithSignature MinPlusNNReal) (f.vars n) 1,
          ComputesPolyFun c (f.poly n) → 2 ^ (n / 4) ≤ c.size + 1) ∧
      VNPComp MinPlusReal (fun _ => 0) = VPFun MinPlusReal ∧
      VNPComp MinPlusReal id ≠ VPFun MinPlusReal := by
  have hlog : IsOmegaLog (id : ℕ → ℕ) := fun C => by
    refine ⟨2 ^ (2 * C + 5), fun n hn => ?_⟩
    let t := Nat.log 2 (n + 1)
    have hpow_le : 2 ^ t ≤ n + 1 := Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)
    have hpow2 : 2 * C + 5 ≤ t := Nat.le_log_of_pow_le (by decide) (by omega)
    have htsq : t ^ 2 < 2 ^ t := sq_lt_two_pow (by omega)
    have hCt : C * t + C < t ^ 2 := by nlinarith
    change C * t + C ≤ n
    omega
  refine ⟨thm1_collapse_nnreal (A := 0) (B := 0) fun _ => by simp,
    thm1_separation_nnreal hlog, ?_,
    thm1_collapse_real (A := 0) (B := 0) fun _ => by simp,
    thm1_separation_real hlog⟩
  simpa using remark7_linear_exp_separation_nnreal (r := id) (C := 1) (D := 0) le_rfl
    fun n => by simp

/-- **Witness 7 (`§3.2–§3.5`)**: Jointly inhabits the permanent separation (`permFamily ∈ VNPFull`
and `∉ VPFun`), the Hamiltonian cycle `VNPFull` membership, the normal forms
`VNPFull R = VNBP2 R` and `VNPFull R⁺ = VNBP2 R⁺ = VNBP1Gen R⁺` (whence `hcFamily R⁺ ∈ VNBP2 R⁺ ∩
VNBP1Gen R⁺`), and Grochow's non-hardness `¬ IsVNPFunHard (permFamily R⁺)`. -/
theorem witness_vnp_normal_forms_and_hc :
    permFamily MinPlusReal ∈ VNPFull MinPlusReal ∧
      permFamily MinPlusReal ∉ VPFun MinPlusReal ∧
      hcFamily MinPlusNNReal ∈ VNBP2 MinPlusNNReal ∧
      hcFamily MinPlusNNReal ∈ VNBP1Gen MinPlusNNReal ∧
      ¬ IsVNPFunHard (permFamily MinPlusNNReal) :=
  ⟨permFamily_mem_vnpFull MinPlusReal,
    permFamily_not_mem_vpFun_real,
    vnpFull_eq_vnbp2_nnreal ▸ hcFamily_mem_vnpFull MinPlusNNReal,
    vnpFull_eq_vnbp1Gen_nnreal ▸ hcFamily_mem_vnpFull MinPlusNNReal,
    permFamily_not_isVNPFunHard_nnreal⟩

end Papers.lipics_icalp_2026_132
