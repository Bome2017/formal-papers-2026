module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev \\ Steklov Mathematical
   Institute of Russian Academy of Sciences, "Combinatorics of Hamiltonian Normal Forms",
   arXiv:2605.02839 (v2), https://arxiv.org/abs/2605.02839, DOI:
   https://doi.org/10.1134/s1560354726050035. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2605_02839.Defs
public import Papers.arxiv_2605_02839.OneDegreeOfFreedom
import PaperLib.Combinatorics.Analytic.LagrangeInversion
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import all Papers.arxiv_2605_02839.Defs
import all Papers.arxiv_2605_02839.OneDegreeOfFreedom

/-!
# One-Degree-of-Freedom Formal Symplectic Flows, Birkhoff Normal Form, and Inversion

Sections 2.1 and 3 of D. Treschev, *Combinatorics of Hamiltonian Normal Forms*
(`arXiv:2605.02839`):

- Formal symplectic flows (`IsFormalHamFlow`) and Lie exponential (`lieExp1`) preserving
  $H_2 = \lambda x y$, with **Theorem 4** (`\label{theo:1dof}`, `theo_1dof_sym_inv`,
  `theo_1dof_lieExp_inv`).
- Lift of 1-DOF normal forms (`liftXY`) and Birkhoff normal form existence
  (`exists_birkhoffNormalForm_1dof`).
- **Theorem 1** (`\label{theo:NF_1dof}`, `hamcomb05.tex:267-275`, `theo_NF_1dof_inv`) and
  **Corollary 3.1** (`\label{cor:lin}`, `cor_lin`, `cor_lin_lieExp`).
- Periodic time averaging (Lemma 2.1) is formalized in `OneDofTimeAverage.lean`, and the
  explicit inversion formulas of equation (2.4) are in `OneDofInversion.lean`.
-/

namespace Papers.arxiv_2605_02839

open scoped BigOperators
open MvPowerSeries

public section

/-! ## 1. Auxiliary 1-DOF Bracket, Order, and Calculus Helpers -/

private theorem varX_eq_X (j : Fin 1) : varX j = MvPowerSeries.X (Sum.inl j) := by rfl
private theorem varY_eq_X (j : Fin 1) : varY j = MvPowerSeries.X (Sum.inr j) := by rfl
private theorem pderivX_eq (j : Fin 1) : pderivX j = MvPowerSeries.pderiv (Sum.inl j) := by rfl
private theorem pderivY_eq (j : Fin 1) : pderivY j = MvPowerSeries.pderiv (Sum.inr j) := by rfl
private theorem lieVarPerturbation_eq (lam : ℂ) (F H : FormalSeries 1) :
    lieVarPerturbation lam F H = -opD (lam1 lam) F + poissonBracket F H := by rfl
private theorem lieVarPow_eq_smul (lam : ℂ) (F H : FormalSeries 1) (m : ℕ) :
    lieVarPow lam F H m = (m : ℂ) • (lieVarPerturbation lam F H * H ^ (m - 1)) := by rfl
private theorem lieVarOpSTerm_eq (lam : ℂ) (F H : FormalSeries 1) (m : ℕ) :
    lieVarOpSTerm lam F H m = if m = 0 then 0 else
      ((-1 : ℂ) ^ (m - 1) / (lam ^ (m - 1) * (m.factorial : ℂ))) •
        ((derivW ^[m - 1]) (aver1dof (lieVarPow lam F H m))) := by rfl

private theorem varX_mul_varY_eq :
    varX (0 : Fin 1) * varY 0 = MvPowerSeries.monomial (monom1 1 1) (1 : ℂ) := by
  rw [varX_eq_X, varY_eq_X, MvPowerSeries.X_def, MvPowerSeries.X_def,
    MvPowerSeries.monomial_mul_monomial, one_mul, single_inl_eq_monom1, single_inr_eq_monom1,
    ← monom1_add]
private theorem coeff_quadHamiltonian_1dof (lam : ℂ) (d : PhaseVar 1 →₀ ℕ) :
    coeff d (quadHamiltonian (lam1 lam)) = if d = monom1 1 1 then lam else 0 := by
  rw [quadHamiltonian_def, Fin.sum_univ_one, lam1_apply, map_smul, smul_eq_mul, varX_mul_varY_eq,
    MvPowerSeries.coeff_monomial]; split_ifs <;> simp
private theorem coeff_quadHamiltonian_1dof_of_totalDeg_lt (lam : ℂ) {d : PhaseVar 1 →₀ ℕ}
    (hd : totalDeg d < 2) : coeff d (quadHamiltonian (lam1 lam)) = 0 := by
  rw [coeff_quadHamiltonian_1dof]; split_ifs with h
  · subst h; simp at hd
  · rfl
private theorem coeff_varX_mul_pderivX_1dof (F : FormalSeries 1) (p q : ℕ) :
    coeff (monom1 p q) (varX 0 * pderivX 0 F) = (p : ℂ) * coeff (monom1 p q) F := by
  rw [varX_eq_X, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, single_inl_eq_monom1]
  cases p with
  | zero =>
    simp [show ¬monom1 1 0 ≤ monom1 0 q from fun h => by have := h (Sum.inl 0); simp at this]
  | succ p =>
    have hle : monom1 1 0 ≤ monom1 (p + 1) q := fun v => by rcases v with j | j <;> simp
    have hsub : monom1 (p + 1) q - monom1 1 0 = monom1 p q := by ext v; rcases v with j | j <;> simp
    simp only [hle, ↓reduceIte, one_mul, hsub, coeff_monom1_pderivX]; push_cast; ring
private theorem coeff_varY_mul_pderivY_1dof (F : FormalSeries 1) (p q : ℕ) :
    coeff (monom1 p q) (varY 0 * pderivY 0 F) = (q : ℂ) * coeff (monom1 p q) F := by
  rw [varY_eq_X, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, single_inr_eq_monom1]
  cases q with
  | zero =>
    simp [show ¬monom1 0 1 ≤ monom1 p 0 from fun h => by have := h (Sum.inr 0); simp at this]
  | succ q =>
    have hle : monom1 0 1 ≤ monom1 p (q + 1) := fun v => by rcases v with j | j <;> simp
    have hsub : monom1 p (q + 1) - monom1 0 1 = monom1 p q := by ext v; rcases v with j | j <;> simp
    simp only [hle, ↓reduceIte, one_mul, hsub, coeff_monom1_pderivY]; push_cast; ring
private theorem poissonBracket_quadHamiltonian_1dof (lam : ℂ) (F : FormalSeries 1) :
    poissonBracket F (quadHamiltonian (lam1 lam)) = -opD (lam1 lam) F := by
  have hpx : pderivX (0 : Fin 1) (quadHamiltonian (lam1 lam)) = lam • varY 0 := by
    rw [quadHamiltonian_def, Fin.sum_univ_one, lam1_apply, Derivation.map_smul, Derivation.leibniz,
      pderivX_eq, varX_eq_X, varY_eq_X, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_of_ne (by simp : (Sum.inr (0 : Fin 1) : PhaseVar 1) ≠ Sum.inl 0)]; simp
  have hpy : pderivY (0 : Fin 1) (quadHamiltonian (lam1 lam)) = lam • varX 0 := by
    rw [quadHamiltonian_def, Fin.sum_univ_one, lam1_apply, Derivation.map_smul, Derivation.leibniz,
      pderivY_eq, varX_eq_X, varY_eq_X, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_of_ne (by simp : (Sum.inl (0 : Fin 1) : PhaseVar 1) ≠ Sum.inr 0)]; simp
  ext d
  rw [eq_monom1 d, poissonBracket_1dof, hpx, hpy, mul_smul_comm, mul_smul_comm,
    mul_comm (pderivY 0 F) (varY 0), mul_comm (pderivX 0 F) (varX 0), map_sub, map_smul, map_smul,
    coeff_varY_mul_pderivY_1dof, coeff_varX_mul_pderivX_1dof, map_neg, coeff_opD,
    freqPairing_monom1, smul_eq_mul, smul_eq_mul]; ring
private theorem coeff_mul_eq_zero_of_order {f₁ f₂ : FormalSeries 1} {k₁ k₂ : ℕ}
    (hf₁ : ∀ e, totalDeg e < k₁ → coeff e f₁ = 0)
    (hf₂ : ∀ e, totalDeg e < k₂ → coeff e f₂ = 0)
    {d : PhaseVar 1 →₀ ℕ} (hd : totalDeg d < k₁ + k₂) : coeff d (f₁ * f₂) = 0 := by
  rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp => ?_
  have hdeg := congrArg totalDeg (Finset.mem_antidiagonal.mp hp); rw [totalDeg_add] at hdeg
  by_cases h1 : totalDeg p.1 < k₁
  · rw [hf₁ p.1 h1, zero_mul]
  · rw [hf₂ p.2 (by omega), mul_zero]
private theorem coeff_poissonBracket_eq_zero_of_left_order {F G : FormalSeries 1} {k₁ : ℕ}
    (hF : ∀ d : PhaseVar 1 →₀ ℕ, totalDeg d < k₁ → coeff d F = 0)
    (d : PhaseVar 1 →₀ ℕ) (hd : totalDeg d + 1 < k₁) : coeff d (poissonBracket F G) = 0 := by
  rw [poissonBracket_1dof, map_sub,
    coeff_mul_eq_zero_of_order (k₁ := k₁ - 1) (k₂ := 0)
      (fun e he => by rw [coeff_pderivY, hF _ (by rw [totalDeg_add, totalDeg_single_inr]; omega),
        zero_mul]) (fun _ h => absurd h (Nat.not_lt_zero _)) (by omega),
    coeff_mul_eq_zero_of_order (k₁ := k₁ - 1) (k₂ := 0)
      (fun e he => by rw [coeff_pderivX, hF _ (by rw [totalDeg_add, totalDeg_single_inl]; omega),
        zero_mul]) (fun _ h => absurd h (Nat.not_lt_zero _)) (by omega), sub_zero]
private theorem coeff_poissonBracket_eq_zero_of_order {F G : FormalSeries 1} {k₁ k₂ : ℕ}
    (hF : ∀ d : PhaseVar 1 →₀ ℕ, totalDeg d < k₁ → coeff d F = 0)
    (hG : ∀ d : PhaseVar 1 →₀ ℕ, totalDeg d < k₂ → coeff d G = 0)
    (d : PhaseVar 1 →₀ ℕ) (hd : totalDeg d + 2 < k₁ + k₂) :
    coeff d (poissonBracket F G) = 0 := by
  rw [poissonBracket_1dof, map_sub,
    coeff_mul_eq_zero_of_order (k₁ := k₁ - 1) (k₂ := k₂ - 1)
      (fun e he => by rw [coeff_pderivY, hF _ (by rw [totalDeg_add, totalDeg_single_inr]; omega),
        zero_mul])
      (fun e he => by rw [coeff_pderivX, hG _ (by rw [totalDeg_add, totalDeg_single_inl]; omega),
        zero_mul]) (by omega),
    coeff_mul_eq_zero_of_order (k₁ := k₁ - 1) (k₂ := k₂ - 1)
      (fun e he => by rw [coeff_pderivX, hF _ (by rw [totalDeg_add, totalDeg_single_inl]; omega),
        zero_mul])
      (fun e he => by rw [coeff_pderivY, hG _ (by rw [totalDeg_add, totalDeg_single_inr]; omega),
        zero_mul]) (by omega), sub_zero]
private theorem eq_of_hasDerivWithinAt_zero_Icc {f : ℝ → ℂ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Set.Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : f t = f 0 :=
  (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hf s hs).differentiableWithinAt)
    (fun s hs => by
      simpa using (hf s hs).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs))
    ht (Set.left_mem_Icc.mpr zero_le_one)
private theorem hasDerivWithinAt_coeff_mul {A B : ℝ → FormalSeries 1} {A' B' : FormalSeries 1}
    {s : Set ℝ} {t : ℝ}
    (hA : ∀ e, HasDerivWithinAt (fun r => coeff e (A r)) (coeff e A') s t)
    (hB : ∀ e, HasDerivWithinAt (fun r => coeff e (B r)) (coeff e B') s t)
    (d : PhaseVar 1 →₀ ℕ) :
    HasDerivWithinAt (fun r => coeff d (A r * B r)) (coeff d (A' * B t + A t * B')) s t := by
  rw [show (fun r => coeff d (A r * B r)) =
      fun r => ∑ p ∈ Finset.antidiagonal d, coeff p.1 (A r) * coeff p.2 (B r) from
      funext fun r => MvPowerSeries.coeff_mul d (A r) (B r),
    map_add, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun p _ => (hA p.1).mul (hB p.2)
private theorem Icc_one_eq_map_range (n : ℕ) :
    Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
  ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun hm => ⟨m - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ => by omega⟩
theorem choose_eq_factorial_div (a b : ℕ) :
    (Nat.choose (a + b) b : ℂ) =
      ((a + b).factorial : ℂ) / ((b.factorial : ℂ) * (a.factorial : ℂ)) := by
  have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b a)
  rw [Nat.add_sub_cancel] at hnat
  refine (eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)))).mpr ?_
  simpa only [Nat.cast_mul, Nat.add_comm b a, mul_assoc] using congrArg (Nat.cast (R := ℂ)) hnat

/-! ## 2. Formal Symplectic Flow Group $Sym$ and Theorem 4 -/

/-- A time-dependent formal Hamiltonian $F(x, y, t) \in \mathcal{F}$ and a formal pullback
trajectory $\gamma(t) = H \circ \phi^t$ satisfying
$\frac{d}{dt} \gamma(t) = \{F(t), \gamma(t)\}$ coefficientwise on $t \in [0, 1]$
(Section 3.1). -/
def IsFormalHamFlow (F : ℝ → FormalSeries 1) (γ : ℝ → FormalSeries 1) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, F t ∈ HigherOrderSeries 1) ∧
  (∀ d : PhaseVar 1 →₀ ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun s => coeff d (γ s))
      (coeff d (poissonBracket (F t) (γ t))) (Set.Icc 0 1) t)

theorem isFormalHamFlow_iff (F : ℝ → FormalSeries 1) (γ : ℝ → FormalSeries 1) :
    IsFormalHamFlow F γ ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, F t ∈ HigherOrderSeries 1) ∧
      (∀ d : PhaseVar 1 →₀ ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => coeff d (γ s))
          (coeff d (poissonBracket (F t) (γ t))) (Set.Icc 0 1) t) := by rfl

/-- Any formal Hamiltonian flow generated by $F(t) \in \mathcal{F}$ preserves the quadratic part
$H_2 = \lambda x y$: if $\gamma(0) - H_2 \in \mathcal{F}$, then $\gamma(t) - H_2 \in \mathcal{F}$
for all $t \in [0, 1]$. -/
theorem mem_higherOrderSeries_sub_quadHamiltonian_of_flow {lam : ℂ}
    {F γ : ℝ → FormalSeries 1} (hflow : IsFormalHamFlow F γ)
    (h0 : γ 0 - quadHamiltonian (lam1 lam) ∈ HigherOrderSeries 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t - quadHamiltonian (lam1 lam) ∈ HigherOrderSeries 1 := by
  have hlt2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ d : PhaseVar 1 →₀ ℕ,
      totalDeg d < 2 → coeff d (γ t) = 0 := fun t ht d hd => by
    have hd0 : coeff d (γ 0) = 0 := by
      have hsub := (mem_higherOrderSeries_iff.mp h0) d (by omega)
      rwa [map_sub, coeff_quadHamiltonian_1dof_of_totalDeg_lt lam hd, sub_zero] at hsub
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => coeff d (γ r)) 0 (Set.Icc 0 1) s := fun s hs => by
      have hbr := coeff_poissonBracket_eq_zero_of_left_order (k₁ := 3) (G := γ s)
        (mem_higherOrderSeries_iff.mp (hflow.1 s hs)) d (by omega)
      simpa [hbr] using hflow.2 d s hs
    rw [eq_of_hasDerivWithinAt_zero_Icc hderiv ht, hd0]
  intro t ht; rw [mem_higherOrderSeries_iff]; intro d hd
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => coeff d (γ r)) 0 (Set.Icc 0 1) s := fun s hs => by
    have hbr := coeff_poissonBracket_eq_zero_of_order (k₁ := 3) (k₂ := 2)
      (mem_higherOrderSeries_iff.mp (hflow.1 s hs)) (hlt2 s hs) d (by omega)
    simpa [hbr] using hflow.2 d s hs
  rw [map_sub, eq_of_hasDerivWithinAt_zero_Icc hderiv ht, ← map_sub]
  exact (mem_higherOrderSeries_iff.mp h0) d hd

/-- Coefficientwise differentiation of $S[\gamma(t) - H_2]$ along a formal Hamiltonian flow
$\gamma(t)$ generated by $F(t) \in \mathcal{F}$ yields `lieVarOpS`. -/
theorem hasDerivWithinAt_coeff_opS_flow {lam : ℂ} {F γ : ℝ → FormalSeries 1}
    (hflow : IsFormalHamFlow F γ) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun s => PowerSeries.coeff j (opS lam (γ s - quadHamiltonian (lam1 lam))))
      (PowerSeries.coeff j (lieVarOpS lam (F t) (γ t - quadHamiltonian (lam1 lam))))
      (Set.Icc 0 1) t := by
  let H : ℝ → FormalSeries 1 := fun s => γ s - quadHamiltonian (lam1 lam)
  have hH : ∀ d : PhaseVar 1 →₀ ℕ, HasDerivWithinAt (fun s => coeff d (H s))
      (coeff d (lieVarPerturbation lam (F t) (H t))) (Set.Icc 0 1) t := fun d => by
    have hlie : poissonBracket (F t) (γ t) = lieVarPerturbation lam (F t) (H t) := by
      conv_lhs => rw [show γ t = quadHamiltonian (lam1 lam) + H t by simp [H]]
      rw [poissonBracket_add_right, poissonBracket_quadHamiltonian_1dof, lieVarPerturbation_eq]
    rw [show (fun s => coeff d (H s)) =
        fun s => coeff d (γ s) - coeff d (quadHamiltonian (lam1 lam)) from
        funext fun s => map_sub (coeff d) (γ s) (quadHamiltonian (lam1 lam)), ← hlie]
    simpa only [sub_zero] using (hflow.2 d t ht).fun_sub
      (hasDerivWithinAt_const t (Set.Icc 0 1) (coeff d (quadHamiltonian (lam1 lam))))
  have hpow : ∀ (m : ℕ) (d : PhaseVar 1 →₀ ℕ), HasDerivWithinAt (fun s => coeff d ((H s) ^ m))
      (coeff d (lieVarPow lam (F t) (H t) m)) (Set.Icc 0 1) t := by
    intro m; induction m with
    | zero =>
      intro d; simp only [pow_zero, lieVarPow_zero, map_zero]
      exact hasDerivWithinAt_const t (Set.Icc 0 1) (coeff d 1)
    | succ m ih =>
      intro d
      have hrhs : lieVarPow lam (F t) (H t) m * H t +
          (H t) ^ m * lieVarPerturbation lam (F t) (H t) =
          lieVarPow lam (F t) (H t) (m + 1) := by
        cases m with
        | zero => simp [lieVarPow_eq_smul]
        | succ m =>
          simp only [lieVarPow_eq_smul, Nat.add_sub_cancel]
          rw [smul_mul_assoc, mul_assoc, ← pow_succ, mul_comm ((H t) ^ (m + 1)),
            Nat.cast_add (m + 1) 1, Nat.cast_one, add_smul, one_smul]
      rw [show (fun s => coeff d ((H s) ^ (m + 1))) = fun s => coeff d ((H s) ^ m * H s) from
        funext fun s => by rw [pow_succ], ← hrhs]
      exact hasDerivWithinAt_coeff_mul ih hH d
  rw [show (fun s => PowerSeries.coeff j (opS lam (H s))) =
      fun s => ∑ m ∈ Finset.Icc 1 (2 * j - 2), PowerSeries.coeff j (opSTerm lam (H s) m) from
    funext fun s => coeff_opS lam (H s) j, coeff_lieVarOpS]
  refine HasDerivWithinAt.fun_sum fun m hm => ?_
  rw [Finset.mem_Icc] at hm; have hm0 : m ≠ 0 := by omega
  let c : ℂ := ((-1 : ℂ) ^ (m - 1) / (lam ^ (m - 1) * (m.factorial : ℂ))) *
    (((j + (m - 1)).factorial : ℂ) / (j.factorial : ℂ))
  rw [show (fun s => PowerSeries.coeff j (opSTerm lam (H s) m)) =
      fun s => c * coeff (monom1 (j + (m - 1)) (j + (m - 1))) ((H s) ^ m) from
      funext fun s => by rw [coeff_opSTerm lam (H s) hm.1 j, coeff_aver1dof],
    show PowerSeries.coeff j (lieVarOpSTerm lam (F t) (H t) m) =
      c * coeff (monom1 (j + (m - 1)) (j + (m - 1))) (lieVarPow lam (F t) (H t) m) by
      simp only [lieVarOpSTerm_eq, hm0, ↓reduceIte, map_smul, smul_eq_mul, coeff_iterate_derivW,
        coeff_aver1dof, c, mul_assoc]]
  exact (hpow m (monom1 (j + (m - 1)) (j + (m - 1)))).const_mul c

/-- **Theorem 4** (`\label{theo:1dof}`, Section 3.1):
The nonlinear operator $H \mapsto S[H]$ is $Sym$-invariant: along any formal Hamiltonian flow
$\gamma(t)$ generated by $F(t) \in \mathcal{F}$ starting at $\gamma(0) = \lambda x y + H_0$
($\lambda \ne 0$, $H_0 \in \mathcal{F}$), we have $S[\gamma(1) - \lambda x y] = S[H_0]$. -/
theorem theo_1dof_sym_inv {lam : ℂ} (hlam : lam ≠ 0) {F γ : ℝ → FormalSeries 1}
    {H₀ : FormalSeries 1} (hH₀ : H₀ ∈ HigherOrderSeries 1)
    (hflow : IsFormalHamFlow F γ) (hinit : γ 0 = quadHamiltonian (lam1 lam) + H₀) :
    opS lam (γ 1 - quadHamiltonian (lam1 lam)) = opS lam H₀ := by
  have hmem := mem_higherOrderSeries_sub_quadHamiltonian_of_flow (lam := lam) hflow
    (by simpa [hinit] using hH₀)
  ext j
  have hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun s => PowerSeries.coeff j (opS lam (γ s - quadHamiltonian (lam1 lam))))
        0 (Set.Icc 0 1) t := fun t ht => by
    have hd := hasDerivWithinAt_coeff_opS_flow (lam := lam) hflow j ht
    rwa [lieVariation_opS_eq_zero hlam (hflow.1 t ht) (hmem t ht), map_zero] at hd
  simpa [hinit] using eq_of_hasDerivWithinAt_zero_Icc hzero (Set.right_mem_Icc.mpr zero_le_one)

/-- Iterated Poisson bracket $\mathrm{ad}_F^k(H) = \{F, \ldots, \{F, H\}\ldots\}$ in 1-DOF. -/
noncomputable def adIter1 (F H : FormalSeries 1) : ℕ → FormalSeries 1
  | 0 => H
  | k + 1 => poissonBracket F (adIter1 F H k)
@[simp] theorem adIter1_zero (F H : FormalSeries 1) : adIter1 F H 0 = H := by rfl
@[simp] theorem adIter1_succ (F H : FormalSeries 1) (k : ℕ) :
    adIter1 F H (k + 1) = poissonBracket F (adIter1 F H k) := by rfl

theorem adIter1_smul_left (c : ℂ) (F H : FormalSeries 1) (k : ℕ) :
    adIter1 (c • F) H k = c ^ k • adIter1 F H k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adIter1_succ, ih, poissonBracket_smul_left, poissonBracket_smul_right, smul_smul,
      pow_succ', adIter1_succ]

theorem coeff_adIter1_eq_zero_of_totalDeg_lt {F : FormalSeries 1}
    (hF : F ∈ HigherOrderSeries 1) (H : FormalSeries 1) {k : ℕ} (hk : 1 ≤ k)
    {d : PhaseVar 1 →₀ ℕ} (hd : totalDeg d < k + 1) :
    coeff d (adIter1 F H k) = 0 := by
  induction k generalizing d with
  | zero => omega
  | succ k ih => cases k with
    | zero =>
      exact coeff_poissonBracket_eq_zero_of_left_order (k₁ := 3)
        (mem_higherOrderSeries_iff.mp hF) d (by omega)
    | succ k =>
      exact coeff_poissonBracket_eq_zero_of_order (k₁ := 3) (k₂ := k + 2)
        (mem_higherOrderSeries_iff.mp hF) (fun e he => ih (by omega) he) d (by omega)

/-- Formal Lie exponential
$\exp(\mathrm{ad}_F)(H) = \sum_{k=0}^\infty \frac{1}{k!} \mathrm{ad}_F^k(H)$
for an autonomous formal Hamiltonian generator $F \in \mathcal{F}$ in 1-DOF. -/
noncomputable def lieExp1 (F H : FormalSeries 1) : FormalSeries 1 :=
  fun d => ∑ k ∈ Finset.range (totalDeg d + 1), (1 / (k.factorial : ℂ)) * coeff d (adIter1 F H k)
@[simp] theorem coeff_lieExp1 (F H : FormalSeries 1) (d : PhaseVar 1 →₀ ℕ) :
    coeff d (lieExp1 F H) =
      ∑ k ∈ Finset.range (totalDeg d + 1), (1 / (k.factorial : ℂ)) * coeff d (adIter1 F H k) := by
  rfl

theorem coeff_lieExp1_eq_sum_range {F : FormalSeries 1} (hF : F ∈ HigherOrderSeries 1)
    (H : FormalSeries 1) (d : PhaseVar 1 →₀ ℕ) {N : ℕ} (hN : totalDeg d + 1 ≤ N) :
    coeff d (lieExp1 F H) =
      ∑ k ∈ Finset.range N, (1 / (k.factorial : ℂ)) * coeff d (adIter1 F H k) := by
  rw [coeff_lieExp1]
  refine Finset.sum_subset (Finset.range_mono hN) fun k hk hnot => ?_
  rw [Finset.mem_range] at hk hnot
  rw [coeff_adIter1_eq_zero_of_totalDeg_lt hF H (by omega) (by omega), mul_zero]

@[simp] theorem lieExp1_zero (H : FormalSeries 1) : lieExp1 0 H = H := by
  ext d; rw [coeff_lieExp1, Finset.sum_eq_single 0
    (fun k _ hk0 => by cases k with | zero => exact (hk0 rfl).elim | succ k => simp [adIter1_succ])
    (fun h0 => (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim)]; simp

private theorem coeff_poissonBracket_congr_right (F G₁ G₂ : FormalSeries 1) (d : PhaseVar 1 →₀ ℕ)
    (hG : ∀ e : PhaseVar 1 →₀ ℕ, totalDeg e ≤ totalDeg d + 1 → coeff e G₁ = coeff e G₂) :
    coeff d (poissonBracket F G₁) = coeff d (poissonBracket F G₂) := by
  rw [poissonBracket_1dof, poissonBracket_1dof, map_sub, map_sub, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun p hp => ?_ <;>
    have hdeg : totalDeg p.1 + totalDeg p.2 = totalDeg d := by
      rw [← totalDeg_add, Finset.mem_antidiagonal.mp hp]
  · rw [coeff_pderivX, coeff_pderivX, hG _ (by rw [totalDeg_add, totalDeg_single_inl]; omega)]
  · rw [coeff_pderivY, coeff_pderivY, hG _ (by rw [totalDeg_add, totalDeg_single_inr]; omega)]

private theorem poissonBracket_sum_right {ι : Type*} (s : Finset ι) (F : FormalSeries 1)
    (g : ι → FormalSeries 1) :
    poissonBracket F (∑ i ∈ s, g i) = ∑ i ∈ s, poissonBracket F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, poissonBracket_add_right, ih, Finset.sum_insert ha]

/-- For an autonomous generator $F \in \mathcal{F}$, the curve $t \mapsto \exp(t\,\mathrm{ad}_F)(H)$
is a formal Hamiltonian flow generated by $F$. -/
theorem isFormalHamFlow_lieExp1 {F : FormalSeries 1} (hF : F ∈ HigherOrderSeries 1)
    (H : FormalSeries 1) :
    IsFormalHamFlow (fun _ => F) (fun t => lieExp1 ((t : ℂ) • F) H) := by
  refine ⟨fun _ _ => hF, fun d t _ => ?_⟩
  let N := totalDeg d + 2
  have hfun : (fun s : ℝ => coeff d (lieExp1 ((s : ℂ) • F) H)) =
      fun s : ℝ => ∑ k ∈ Finset.range (totalDeg d + 1),
        (1 / (k.factorial : ℂ)) * ((s : ℂ) ^ k * coeff d (adIter1 F H k)) :=
    funext fun s => by
      rw [coeff_lieExp1]
      exact Finset.sum_congr rfl fun k _ => by rw [adIter1_smul_left, map_smul, smul_eq_mul]
  have hbr : coeff d (poissonBracket F (lieExp1 ((t : ℂ) • F) H)) =
      ∑ k ∈ Finset.range (totalDeg d + 1),
        (1 / (k.factorial : ℂ)) * (((k : ℂ) * (t : ℂ) ^ (k - 1)) * coeff d (adIter1 F H k)) := by
    let G_trunc : FormalSeries 1 :=
      ∑ k ∈ Finset.range N, ((t : ℂ) ^ k / (k.factorial : ℂ)) • adIter1 F H k
    have hcongr : ∀ e, totalDeg e ≤ totalDeg d + 1 →
        coeff e (lieExp1 ((t : ℂ) • F) H) = coeff e G_trunc := fun e he => by
      rw [coeff_lieExp1_eq_sum_range ((HigherOrderSeries 1).smul_mem (t : ℂ) hF) H e (N := N)
        (by omega)]
      simp only [G_trunc, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [adIter1_smul_left, map_smul, smul_eq_mul]; ring
    rw [coeff_poissonBracket_congr_right F _ G_trunc d hcongr]
    simp only [G_trunc, poissonBracket_sum_right, poissonBracket_smul_right, map_sum, map_smul,
      smul_eq_mul, ← adIter1_succ]
    rw [Finset.sum_range_succ' (fun k =>
      (1 / (k.factorial : ℂ)) * (((k : ℂ) * (t : ℂ) ^ (k - 1)) * coeff d (adIter1 F H k)))]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [show (∑ k ∈ Finset.range N,
        ((t : ℂ) ^ k / (k.factorial : ℂ)) * coeff d (adIter1 F H (k + 1))) =
      ∑ k ∈ Finset.range (totalDeg d),
        ((t : ℂ) ^ k / (k.factorial : ℂ)) * coeff d (adIter1 F H (k + 1)) from
      (Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => by
        rw [Finset.mem_range] at hk hnot
        rw [coeff_adIter1_eq_zero_of_totalDeg_lt hF H (by omega) (by omega), mul_zero]).symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]; field_simp [hk1, hfac]
  rw [hfun, hbr]
  refine HasDerivWithinAt.fun_sum fun k _ => ?_
  have hpow : HasDerivWithinAt (fun s : ℝ => (s : ℂ) ^ k)
      ((k : ℂ) * (t : ℂ) ^ (k - 1)) (Set.Icc 0 1) t := by
    simpa [Complex.ofReal_pow] using ((hasDerivAt_pow k t).hasDerivWithinAt).ofReal_comp
  exact (hpow.mul_const (coeff d (adIter1 F H k))).const_mul (1 / (k.factorial : ℂ))

/-- **Theorem 4 (autonomous Lie exponential form)**:
For $\lambda \ne 0$ and $F, H_0 \in \mathcal{F}$,
$S[\exp(\mathrm{ad}_F)(\lambda x y + H_0) - \lambda x y] = S[H_0]$. -/
theorem theo_1dof_lieExp_inv {lam : ℂ} (hlam : lam ≠ 0) {F H₀ : FormalSeries 1}
    (hF : F ∈ HigherOrderSeries 1) (hH₀ : H₀ ∈ HigherOrderSeries 1) :
    opS lam (lieExp1 F (quadHamiltonian (lam1 lam) + H₀) - quadHamiltonian (lam1 lam)) =
      opS lam H₀ := by
  simpa using theo_1dof_sym_inv hlam hH₀
    (isFormalHamFlow_lieExp1 hF (quadHamiltonian (lam1 lam) + H₀)) (by simp)

/-! ## 3. Lift of 1-DOF Normal Forms $\nu(xy)$ and Existence of Birkhoff Normal Form -/

/-- Lift a univariate formal power series $f(w) = \sum_k f_k w^k \in \mathbb{C}\llbracket w
\rrbracket$ to the resonant formal Hamiltonian $f(xy) = \sum_k f_k x^k y^k$. -/
noncomputable def liftXY (f : PowerSeries ℂ) : FormalSeries 1 :=
  fun d => if alphaOf d 0 = betaOf d 0 then PowerSeries.coeff (alphaOf d 0) f else 0
@[simp] theorem coeff_liftXY (f : PowerSeries ℂ) (d : PhaseVar 1 →₀ ℕ) :
    coeff d (liftXY f) =
      if alphaOf d 0 = betaOf d 0 then PowerSeries.coeff (alphaOf d 0) f else 0 := by rfl
theorem coeff_monom1_liftXY (f : PowerSeries ℂ) (p q : ℕ) :
    coeff (monom1 p q) (liftXY f) = if p = q then PowerSeries.coeff p f else 0 := by
  simp [coeff_liftXY]
@[simp] theorem liftXY_zero : liftXY 0 = 0 := by ext d; simp
@[simp] theorem liftXY_one : liftXY 1 = 1 := by
  ext d; rw [eq_monom1 d, coeff_monom1_liftXY, MvPowerSeries.coeff_one]
  by_cases h : d (Sum.inl 0) = d (Sum.inr 0)
  · simp only [h, ↓reduceIte, PowerSeries.coeff_one]
    by_cases h0 : d (Sum.inr 0) = 0
    · simp [h0]
    · simp [h0, show monom1 (d (Sum.inr 0)) (d (Sum.inr 0)) ≠ 0 from fun heq => by
        rw [← monom1_zero, monom1_inj] at heq; exact h0 heq.1]
  · simp [h, show monom1 (d (Sum.inl 0)) (d (Sum.inr 0)) ≠ 0 from fun heq => by
      rw [← monom1_zero, monom1_inj] at heq; exact h (heq.1.trans heq.2.symm)]
theorem liftXY_add (f g : PowerSeries ℂ) : liftXY (f + g) = liftXY f + liftXY g := by
  ext d; simp only [coeff_liftXY, map_add]; split_ifs <;> simp
theorem liftXY_sub (f g : PowerSeries ℂ) : liftXY (f - g) = liftXY f - liftXY g := by
  ext d; simp only [coeff_liftXY, map_sub]; split_ifs <;> simp
theorem liftXY_smul (c : ℂ) (f : PowerSeries ℂ) : liftXY (c • f) = c • liftXY f := by
  ext d; simp only [coeff_liftXY, map_smul, smul_eq_mul]; split_ifs <;> simp
theorem liftXY_mul (f g : PowerSeries ℂ) : liftXY (f * g) = liftXY f * liftXY g := by
  ext d; rw [eq_monom1 d, coeff_monom1_liftXY, coeff_monom1_mul]
  generalize d (Sum.inl 0) = p; generalize d (Sum.inr 0) = q
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba]) (fun h => (h ha).elim)]; simp
  · rw [ite_eq_right hpq]; symm
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at ha hb
    simp only [coeff_monom1_liftXY]; split_ifs <;> first | omega | simp
theorem liftXY_pow (f : PowerSeries ℂ) (m : ℕ) : liftXY (f ^ m) = (liftXY f) ^ m := by
  induction m with | zero => simp | succ m ih => rw [pow_succ, pow_succ, liftXY_mul, ih]
@[simp] theorem liftXY_C (c : ℂ) : liftXY (PowerSeries.C c) = MvPowerSeries.C c := by
  rw [show PowerSeries.C c = c • (1 : PowerSeries ℂ) from by rw [Algebra.smul_def, mul_one]; rfl,
    liftXY_smul, liftXY_one, Algebra.smul_def, mul_one]; rfl
@[simp] theorem liftXY_X : liftXY PowerSeries.X = varX 0 * varY 0 := by
  ext d; rw [eq_monom1 d, coeff_monom1_liftXY, varX_mul_varY_eq, MvPowerSeries.coeff_monomial]
  by_cases h1 : d (Sum.inl 0) = 1 ∧ d (Sum.inr 0) = 1
  · simp [h1.1, h1.2]
  · rw [ite_eq_right (fun h => h1 (monom1_inj.mp h))]; split_ifs with heq
    · rw [PowerSeries.coeff_X]; simp [show d (Sum.inl 0) ≠ 1 from fun h => h1 ⟨h, heq.symm.trans h⟩]
    · rfl
@[simp] theorem aver1dof_liftXY (f : PowerSeries ℂ) : aver1dof (liftXY f) = f := by
  ext k; simp [coeff_aver1dof]
theorem opA_eq_liftXY_aver1dof {lam : ℂ} (hlam : lam ≠ 0) (G : FormalSeries 1) :
    opA (lam1 lam) G = liftXY (aver1dof G) := by
  ext d; rw [eq_monom1 d, coeff_opA_monom1 hlam, coeff_monom1_liftXY]
theorem liftXY_mem_higherOrderSeries_iff (f : PowerSeries ℂ) :
    liftXY f ∈ HigherOrderSeries 1 ↔
      PowerSeries.coeff 0 f = 0 ∧ PowerSeries.coeff 1 f = 0 := by
  rw [mem_higherOrderSeries_iff]
  refine ⟨fun h => ⟨by simpa using h (monom1 0 0) (by simp),
      by simpa using h (monom1 1 1) (by simp)⟩, fun ⟨h0, h1⟩ d hd => ?_⟩
  rw [eq_monom1 d] at hd ⊢; rw [totalDeg_monom1] at hd; rw [coeff_monom1_liftXY]
  split_ifs with heq
  · rcases (by omega : d (Sum.inl 0) = 0 ∨ d (Sum.inl 0) = 1) with h | h <;> simp [h, h0, h1]
  · rfl
theorem quadHamiltonian_add_liftXY (lam : ℂ) (N_star : PowerSeries ℂ) :
    quadHamiltonian (lam1 lam) + liftXY N_star =
      liftXY (PowerSeries.C lam * PowerSeries.X + N_star) := by
  rw [liftXY_add, liftXY_mul, liftXY_C, liftXY_X, quadHamiltonian_def, Fin.sum_univ_one,
    lam1_apply, Algebra.smul_def]; rfl

private theorem coeff_adIter1_add_sub {F G H : FormalSeries 1} {m : ℕ} (hm : 3 ≤ m)
    (hF : F ∈ HigherOrderSeries 1)
    (hG : ∀ d : PhaseVar 1 →₀ ℕ, totalDeg d < m → coeff d G = 0)
    (hH : ∀ d : PhaseVar 1 →₀ ℕ, totalDeg d < 2 → coeff d H = 0)
    {k : ℕ} (hk : 2 ≤ k) {d : PhaseVar 1 →₀ ℕ} (hd : totalDeg d ≤ m) :
    coeff d (adIter1 (F + G) H k - adIter1 F H k) = 0 := by
  have hF' := mem_higherOrderSeries_iff.mp hF
  have h1F : ∀ e, totalDeg e < 3 → coeff e (adIter1 F H 1) = 0 := fun e he =>
    coeff_poissonBracket_eq_zero_of_order (k₁ := 3) (k₂ := 2) hF' hH e (by omega)
  have h1G : ∀ e, totalDeg e < m → coeff e (adIter1 (F + G) H 1 - adIter1 F H 1) = 0 :=
    fun e he => by
      rw [adIter1_succ, adIter1_zero, adIter1_succ, adIter1_zero, poissonBracket_add_left,
        add_sub_cancel_left]
      exact coeff_poissonBracket_eq_zero_of_order (k₁ := m) (k₂ := 2) hG hH e (by omega)
  induction k generalizing d with
  | zero => omega
  | succ k ih => cases k with
    | zero => omega
    | succ k =>
      rw [show adIter1 (F + G) H (k + 2) - adIter1 F H (k + 2) =
          poissonBracket F (adIter1 (F + G) H (k + 1) - adIter1 F H (k + 1)) +
          poissonBracket G (adIter1 F H (k + 1)) +
          poissonBracket G (adIter1 (F + G) H (k + 1) - adIter1 F H (k + 1)) by
        simp only [adIter1_succ, poissonBracket_add_left, poissonBracket_sub_right]; abel,
        map_add, map_add]
      cases k with
      | zero =>
        rw [coeff_poissonBracket_eq_zero_of_order (k₁ := 3) (k₂ := m) hF' h1G d (by omega),
          coeff_poissonBracket_eq_zero_of_order (k₁ := m) (k₂ := 3) hG h1F d (by omega),
          coeff_poissonBracket_eq_zero_of_order (k₁ := m) (k₂ := m) hG h1G d (by omega)]; ring
      | succ k =>
        have hr : ∀ e, totalDeg e < 3 → coeff e (adIter1 F H (k + 2)) = 0 := fun e he =>
          coeff_adIter1_eq_zero_of_totalDeg_lt hF H (by omega) (by omega)
        have hΔ : ∀ e, totalDeg e < m + 1 →
            coeff e (adIter1 (F + G) H (k + 2) - adIter1 F H (k + 2)) = 0 :=
          fun e he => ih (by omega) (by omega)
        rw [coeff_poissonBracket_eq_zero_of_order (k₁ := 3) (k₂ := m + 1) hF' hΔ d (by omega),
          coeff_poissonBracket_eq_zero_of_order (k₁ := m) (k₂ := 3) hG hr d (by omega),
          coeff_poissonBracket_eq_zero_of_order (k₁ := m) (k₂ := m + 1) hG hΔ d (by omega)]; ring

private theorem coeff_lieExp1_add_eq {lam : ℂ} {F G H₀ : FormalSeries 1} {m : ℕ} (hm : 3 ≤ m)
    (hF : F ∈ HigherOrderSeries 1) (hH₀ : H₀ ∈ HigherOrderSeries 1)
    (hG : ∀ d : PhaseVar 1 →₀ ℕ, totalDeg d < m → coeff d G = 0)
    {d : PhaseVar 1 →₀ ℕ} (hd : totalDeg d ≤ m) :
    coeff d (lieExp1 (F + G) (quadHamiltonian (lam1 lam) + H₀)) =
      coeff d (lieExp1 F (quadHamiltonian (lam1 lam) + H₀)) - coeff d (opD (lam1 lam) G) := by
  let H := quadHamiltonian (lam1 lam) + H₀; have hH₀' := mem_higherOrderSeries_iff.mp hH₀
  have hH2 : ∀ e, totalDeg e < 2 → coeff e H = 0 := fun e he => by
    rw [map_add, coeff_quadHamiltonian_1dof_of_totalDeg_lt lam he, hH₀' e (by omega), add_zero]
  have hFG : F + G ∈ HigherOrderSeries 1 :=
    (HigherOrderSeries 1).add_mem hF (mem_higherOrderSeries_iff.mpr fun e he => hG e (by omega))
  rw [coeff_lieExp1_eq_sum_range hFG H d (by omega : totalDeg d + 1 ≤ m + 1),
    coeff_lieExp1_eq_sum_range hF H d (by omega : totalDeg d + 1 ≤ m + 1)]
  suffices hdiff :
      (∑ k ∈ Finset.range (m + 1), (1 / (k.factorial : ℂ)) * coeff d (adIter1 (F + G) H k)) -
      (∑ k ∈ Finset.range (m + 1), (1 / (k.factorial : ℂ)) * coeff d (adIter1 F H k)) =
      -coeff d (opD (lam1 lam) G) by linear_combination hdiff
  rw [← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun k _ => by rw [← mul_sub, ← map_sub], Finset.sum_eq_single 1]
  · have hGH0 := coeff_poissonBracket_eq_zero_of_order (k₁ := m) (k₂ := 3) hG hH₀' d (by omega)
    rw [Nat.factorial_one, Nat.cast_one, div_one, one_mul, adIter1_succ, adIter1_zero,
      adIter1_succ, adIter1_zero, poissonBracket_add_left, add_sub_cancel_left]
    simp only [H, poissonBracket_add_right, poissonBracket_quadHamiltonian_1dof, map_add,
      map_neg, hGH0, add_zero]
  · intro k _ hk1; cases k with
    | zero => simp
    | succ k => cases k with
      | zero => exact (hk1 rfl).elim
      | succ k => rw [coeff_adIter1_add_sub hm hF hG hH2 (by omega) hd, mul_zero]
  · intro h1; exact (h1 (Finset.mem_range.mpr (by omega))).elim

private noncomputable def bnfGenTrunc (lam : ℂ) (H₀ : FormalSeries 1) : ℕ → FormalSeries 1
  | 0 => 0
  | m + 1 => if m + 1 < 3 then 0 else bnfGenTrunc lam H₀ m +
      opB (lam1 lam)
        (homPart (m + 1) (lieExp1 (bnfGenTrunc lam H₀ m) (quadHamiltonian (lam1 lam) + H₀)))
private theorem bnfGenTrunc_mem (lam : ℂ) (H₀ : FormalSeries 1) (m : ℕ) :
    bnfGenTrunc lam H₀ m ∈ HigherOrderSeries 1 := by
  induction m with
  | zero => exact (HigherOrderSeries 1).zero_mem
  | succ m ih =>
    simp only [bnfGenTrunc]; split_ifs
    · exact (HigherOrderSeries 1).zero_mem
    · exact (HigherOrderSeries 1).add_mem ih (opB_mem_higherOrderSeries_1dof lam
        (mem_higherOrderSeries_iff.mpr fun d hd => by
          rw [coeff_homPart]; simp [show totalDeg d ≠ m + 1 by omega]))
private theorem coeff_bnfGenTrunc_eq_of_le (lam : ℂ) (H₀ : FormalSeries 1) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) {d : PhaseVar 1 →₀ ℕ} (hd : totalDeg d ≤ m₁) :
    coeff d (bnfGenTrunc lam H₀ m₂) = coeff d (bnfGenTrunc lam H₀ m₁) := by
  induction m₂, hle using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih]; simp only [bnfGenTrunc]; split_ifs with hlt
    · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp [bnfGenTrunc]
    · rw [map_add, coeff_opB, coeff_homPart, ite_eq_right (by omega : totalDeg d ≠ m + 1)]; simp

/-- **Existence of 1-DOF Birkhoff Normal Form**:
For any $\lambda \ne 0$ and any $H_0 \in \mathcal{F}$, there exist $F \in \mathcal{F}$ and
$N_* \in \mathbb{C}\llbracket w \rrbracket$ with $N_0 = N_1 = 0$ such that
$\exp(\mathrm{ad}_F)(\lambda x y + H_0) = \lambda x y + N_*(xy)$. -/
theorem exists_birkhoffNormalForm_1dof {lam : ℂ} (hlam : lam ≠ 0) {H₀ : FormalSeries 1}
    (hH₀ : H₀ ∈ HigherOrderSeries 1) :
    ∃ (F : FormalSeries 1) (N_star : PowerSeries ℂ),
      F ∈ HigherOrderSeries 1 ∧ PowerSeries.coeff 0 N_star = 0 ∧ PowerSeries.coeff 1 N_star = 0 ∧
      lieExp1 F (quadHamiltonian (lam1 lam) + H₀) =
        quadHamiltonian (lam1 lam) + liftXY N_star := by
  let F : FormalSeries 1 := fun d => coeff d (bnfGenTrunc lam H₀ (totalDeg d))
  have hF_mem : F ∈ HigherOrderSeries 1 := mem_higherOrderSeries_iff.mpr fun d hd =>
    (mem_higherOrderSeries_iff.mp (bnfGenTrunc_mem lam H₀ (totalDeg d))) d hd
  have hF_sub : ∀ m d, totalDeg d < m + 1 → coeff d (F - bnfGenTrunc lam H₀ m) = 0 :=
    fun m d hd => by
      rw [map_sub]
      change coeff d (bnfGenTrunc lam H₀ (totalDeg d)) - coeff d (bnfGenTrunc lam H₀ m) = 0
      rw [coeff_bnfGenTrunc_eq_of_le lam H₀ (by omega : totalDeg d ≤ m) le_rfl, sub_self]
  let N_full := lieExp1 F (quadHamiltonian (lam1 lam) + H₀) - quadHamiltonian (lam1 lam)
  have hN_mem : N_full ∈ HigherOrderSeries 1 := by
    simpa [N_full] using mem_higherOrderSeries_sub_quadHamiltonian_of_flow (lam := lam)
      (isFormalHamFlow_lieExp1 hF_mem (quadHamiltonian (lam1 lam) + H₀))
      (by simpa using hH₀) 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hN_res : ∀ d : PhaseVar 1 →₀ ℕ, alphaOf d 0 ≠ betaOf d 0 → coeff d N_full = 0 := by
    intro d hab
    by_cases hd3 : totalDeg d < 3
    · exact (mem_higherOrderSeries_iff.mp hN_mem) d hd3
    · push Not at hd3; set m := totalDeg d with hm_def
      have h1 : coeff d (lieExp1 F (quadHamiltonian (lam1 lam) + H₀)) =
          coeff d (lieExp1 (bnfGenTrunc lam H₀ m) (quadHamiltonian (lam1 lam) + H₀)) := by
        conv_lhs => rw [show F = bnfGenTrunc lam H₀ m + (F - bnfGenTrunc lam H₀ m) by abel]
        rw [coeff_lieExp1_add_eq (m := m + 1) (by omega) (bnfGenTrunc_mem lam H₀ m) hH₀
          (hF_sub m) (by omega), coeff_opD, hF_sub m d (by omega), mul_zero, sub_zero]
      let R := homPart m (lieExp1 (bnfGenTrunc lam H₀ (m - 1)) (quadHamiltonian (lam1 lam) + H₀))
      have htrunc : bnfGenTrunc lam H₀ m = bnfGenTrunc lam H₀ (m - 1) + opB (lam1 lam) R := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm1]
        simp only [bnfGenTrunc, ← hm1, show ¬m < 3 by omega, ↓reduceIte, R]
      have h2 : coeff d (lieExp1 (bnfGenTrunc lam H₀ m) (quadHamiltonian (lam1 lam) + H₀)) =
          coeff d (opA (lam1 lam) R) := by
        rw [htrunc, coeff_lieExp1_add_eq (m := m) hd3 (bnfGenTrunc_mem lam H₀ (m - 1)) hH₀
            (fun e he => by
              rw [coeff_opB, coeff_homPart, ite_eq_right (by omega : totalDeg e ≠ m)]; simp) le_rfl,
          opD_comp_opB_1dof, map_sub,
          show coeff d R =
            coeff d (lieExp1 (bnfGenTrunc lam H₀ (m - 1)) (quadHamiltonian (lam1 lam) + H₀)) by
              simp [R, hm_def]]
        ring
      have hq : coeff d (quadHamiltonian (lam1 lam)) = 0 := by
        rw [coeff_quadHamiltonian_1dof, ite_eq_right]; intro heq; subst heq; simp at hab
      have hfreq : freqPairing (lam1 lam) d ≠ 0 := by
        rw [eq_monom1 d, Ne, freqPairing_monom1_eq_zero_iff hlam]; exact hab
      simp only [N_full, map_sub, h1, h2, hq, sub_zero, coeff_opA, ite_eq_right hfreq]
  refine ⟨F, aver1dof N_full, hF_mem, coeff_aver1dof_zero_of_mem_higherOrderSeries hN_mem,
    coeff_aver1dof_one_of_mem_higherOrderSeries hN_mem, ?_⟩
  have hlift : liftXY (aver1dof N_full) = N_full := by
    ext d; rw [coeff_liftXY]; split_ifs with h
    · rw [coeff_aver1dof, show monom1 (alphaOf d 0) (alphaOf d 0) = d from
        (congrArg (monom1 _) h).trans (eq_monom1 d).symm]
    · exact (hN_res d h).symm
  rw [hlift]; simp [N_full]

/-! ## 4. Negative Binomial Expansion and Theorem 1 -/

/-- Shift a univariate power series $f = \sum_{k \ge 1} f_k X^k$ by dividing by $X$:
$(\mathrm{shiftDivX}\, f)_k = f_{k+1}$. -/
noncomputable def shiftDivX (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => PowerSeries.coeff (k + 1) f
@[simp] theorem coeff_shiftDivX (f : PowerSeries ℂ) (k : ℕ) :
    PowerSeries.coeff k (shiftDivX f) = PowerSeries.coeff (k + 1) f := by simp [shiftDivX]
theorem X_mul_shiftDivX {f : PowerSeries ℂ} (h0 : PowerSeries.coeff 0 f = 0) :
    PowerSeries.X * shiftDivX f = f := by
  ext k; cases k with | zero => simp [h0] | succ k => simp [PowerSeries.coeff_succ_X_mul]

theorem coeff_pow_eq_zero_of_constantCoeff_zero {v : PowerSeries ℂ}
    (hv : PowerSeries.constantCoeff v = 0) :
    ∀ (m k : ℕ), k < m → PowerSeries.coeff k (v ^ m) = 0 := by
  intro m; induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk; rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_; rw [Finset.mem_antidiagonal] at hp
    by_cases h2 : p.2 = 0
    · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hv, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]
private theorem coeff_pow_eq_zero_of_lt_two_mul {f : PowerSeries ℂ}
    (h0 : PowerSeries.coeff 0 f = 0) (h1 : PowerSeries.coeff 1 f = 0) :
    ∀ (m k : ℕ), k < 2 * m → PowerSeries.coeff k (f ^ m) = 0 := by
  intro m; induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk; rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_; rw [Finset.mem_antidiagonal] at hp
    by_cases h2 : p.2 < 2
    · rcases (by omega : p.2 = 0 ∨ p.2 = 1) with h | h <;> simp [h, h0, h1]
    · rw [ih p.1 (by omega), zero_mul]

/-- Negative binomial formal power series
$(1 + v)^{-s} = \sum_{m=0}^{\infty} (-1)^m \binom{s - 1 + m}{m} v^m$
for a formal power series $v \in \mathbb{C}\llbracket X \rrbracket$
(used when $v$ has zero constant term). -/
noncomputable def negBinomSeries (s : ℕ) (v : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => ∑ m ∈ Finset.range (k + 1),
    (-1 : ℂ) ^ m * (Nat.choose (s - 1 + m) m : ℂ) * PowerSeries.coeff k (v ^ m)
private theorem coeff_negBinomSeries_eq_sum {s : ℕ} {v : PowerSeries ℂ}
    (hv : PowerSeries.constantCoeff v = 0) (k M : ℕ) (hM : k ≤ M) :
    PowerSeries.coeff k (negBinomSeries s v) = ∑ m ∈ Finset.range (M + 1),
      (-1 : ℂ) ^ m * (Nat.choose (s - 1 + m) m : ℂ) * PowerSeries.coeff k (v ^ m) := by
  simp only [negBinomSeries, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot => ?_
  rw [Finset.mem_range] at hm hnot
  rw [coeff_pow_eq_zero_of_constantCoeff_zero hv m k (by omega), mul_zero]
theorem coeff_negBinomSeries_eq_sum_Icc {s : ℕ} {v : PowerSeries ℂ}
    (hv : PowerSeries.constantCoeff v = 0) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k (negBinomSeries s v) = ∑ m ∈ Finset.Icc 1 k,
      (-1 : ℂ) ^ m * (Nat.choose (s - 1 + m) m : ℂ) * PowerSeries.coeff k (v ^ m) := by
  rw [coeff_negBinomSeries_eq_sum hv k k le_rfl,
    Finset.sum_range_succ' (fun m =>
      (-1 : ℂ) ^ m * (Nat.choose (s - 1 + m) m : ℂ) * PowerSeries.coeff k (v ^ m)),
    Icc_one_eq_map_range, Finset.sum_map]
  simp only [pow_zero, PowerSeries.coeff_one, show k ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero,
    Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
private theorem coeff_v_mul_negBinomSeries {s : ℕ} {v : PowerSeries ℂ}
    (hv : PowerSeries.constantCoeff v = 0) (k : ℕ) :
    PowerSeries.coeff k (v * negBinomSeries s v) = ∑ m ∈ Finset.range (k + 1),
      (-1 : ℂ) ^ m * (Nat.choose (s - 1 + m) m : ℂ) * PowerSeries.coeff k (v ^ (m + 1)) := by
  have hsub : ∀ p ∈ Finset.antidiagonal k,
      PowerSeries.coeff p.1 v * PowerSeries.coeff p.2 (negBinomSeries s v) =
      ∑ m ∈ Finset.range (k + 1), (-1 : ℂ) ^ m * (Nat.choose (s - 1 + m) m : ℂ) *
        (PowerSeries.coeff p.1 v * PowerSeries.coeff p.2 (v ^ m)) := fun p hp => by
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_negBinomSeries_eq_sum hv p.2 k (by omega), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [PowerSeries.coeff_mul, Finset.sum_congr rfl hsub, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => by rw [← Finset.mul_sum, pow_succ', PowerSeries.coeff_mul]
private theorem one_add_mul_negBinomSeries_one {v : PowerSeries ℂ}
    (hv : PowerSeries.constantCoeff v = 0) : (1 + v) * negBinomSeries 1 v = 1 := by
  ext k; rw [add_mul, one_mul, map_add, coeff_negBinomSeries_eq_sum hv k k le_rfl,
    coeff_v_mul_negBinomSeries hv k]
  simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, mul_one]
  rw [Finset.sum_range_succ' (fun m => (-1 : ℂ) ^ m * PowerSeries.coeff k (v ^ m)),
    Finset.sum_range_succ (fun m => (-1 : ℂ) ^ m * PowerSeries.coeff k (v ^ (m + 1))),
    coeff_pow_eq_zero_of_constantCoeff_zero hv (k + 1) k (Nat.lt_succ_self k), mul_zero, add_zero]
  have hcancel :
      (∑ m ∈ Finset.range k, (-1 : ℂ) ^ (m + 1) * PowerSeries.coeff k (v ^ (m + 1))) +
      (∑ m ∈ Finset.range k, (-1 : ℂ) ^ m * PowerSeries.coeff k (v ^ (m + 1))) = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun m _ => by rw [pow_succ]; ring
  simp only [pow_zero, one_mul]; linear_combination hcancel
private theorem one_add_mul_negBinomSeries_succ {s : ℕ} (hs : 1 ≤ s) {v : PowerSeries ℂ}
    (hv : PowerSeries.constantCoeff v = 0) :
    (1 + v) * negBinomSeries (s + 1) v = negBinomSeries s v := by
  ext k; rw [add_mul, one_mul, map_add, coeff_negBinomSeries_eq_sum hv k k le_rfl,
    coeff_v_mul_negBinomSeries hv k, coeff_negBinomSeries_eq_sum hv k k le_rfl]
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ' (fun m =>
      (-1 : ℂ) ^ m * (Nat.choose (s + m) m : ℂ) * PowerSeries.coeff k (v ^ m)),
    Finset.sum_range_succ (fun m =>
      (-1 : ℂ) ^ m * (Nat.choose (s + m) m : ℂ) * PowerSeries.coeff k (v ^ (m + 1))),
    coeff_pow_eq_zero_of_constantCoeff_zero hv (k + 1) k (Nat.lt_succ_self k), mul_zero, add_zero,
    Finset.sum_range_succ' (fun m =>
      (-1 : ℂ) ^ m * (Nat.choose (s - 1 + m) m : ℂ) * PowerSeries.coeff k (v ^ m))]
  simp only [pow_zero, one_mul, add_zero, Nat.choose_zero_right, Nat.cast_one]
  have hsum :
      (∑ m ∈ Finset.range k, (-1 : ℂ) ^ (m + 1) * (Nat.choose (s + (m + 1)) (m + 1) : ℂ) *
        PowerSeries.coeff k (v ^ (m + 1))) +
      (∑ m ∈ Finset.range k, (-1 : ℂ) ^ m * (Nat.choose (s + m) m : ℂ) *
        PowerSeries.coeff k (v ^ (m + 1))) =
      ∑ m ∈ Finset.range k, (-1 : ℂ) ^ (m + 1) * (Nat.choose (s - 1 + (m + 1)) (m + 1) : ℂ) *
        PowerSeries.coeff k (v ^ (m + 1)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [show s + (m + 1) = (s + m) + 1 by omega, show s - 1 + (m + 1) = s + m by omega,
      Nat.choose_succ_succ (s + m) m, Nat.cast_add, pow_succ]; ring
  linear_combination hsum
theorem eq_negBinomSeries_of_mul_one_add_pow {s : ℕ} (hs : 1 ≤ s) {v w : PowerSeries ℂ}
    (hv : PowerSeries.constantCoeff v = 0) (h : (1 + v) ^ s * w = 1) :
    w = negBinomSeries s v := by
  have hone : (1 + v) ^ s * negBinomSeries s v = 1 := by
    clear h; induction s with
    | zero => omega
    | succ s ih => cases s with
      | zero => simpa using one_add_mul_negBinomSeries_one hv
      | succ s =>
        rw [pow_succ, mul_assoc, one_add_mul_negBinomSeries_succ (by omega) hv, ih (by omega)]
  calc w = (1 + v) ^ s * negBinomSeries s v * w := by rw [hone, one_mul]
    _ = ((1 + v) ^ s * w) * negBinomSeries s v := by ring
    _ = negBinomSeries s v := by rw [h, one_mul]
theorem coeff_subst_C_mul_X (c : ℂ) (f : PowerSeries ℂ) (k : ℕ) :
    PowerSeries.coeff k (f.subst (PowerSeries.C c * PowerSeries.X)) =
      c ^ k * PowerSeries.coeff k f := by
  rw [show f.subst (PowerSeries.C c * PowerSeries.X) = PowerSeries.rescale c f from by
    rw [PowerSeries.rescale_eq_subst, Algebra.smul_def]; rfl, PowerSeries.coeff_rescale]
theorem exists_inv_of_isUnit_constantCoeff {ψ : PowerSeries ℂ}
    (hψ : IsUnit (PowerSeries.constantCoeff ψ)) :
    ∃ φ : PowerSeries ℂ, φ * ψ = 1 ∧ IsUnit (PowerSeries.constantCoeff φ) := by
  let U : (PowerSeries ℂ)ˣ := (PowerSeries.isUnit_iff_constantCoeff.2 hψ).unit
  exact ⟨↑(U⁻¹),
    by rw [← IsUnit.unit_spec (PowerSeries.isUnit_iff_constantCoeff.2 hψ)]; exact U.inv_mul,
    PowerSeries.isUnit_iff_constantCoeff.1 U⁻¹.isUnit⟩

/-- **Theorem 1** (`\label{theo:NF_1dof}`, Section 2.1, `hamcomb05.tex:267-275` & Section 3.2):
Let $\lambda \ne 0$, $H_0 \in \mathcal{F}$, and let $\nu(z) = \lambda z + N_*(z)$ (with
$N_0 = N_1 = 0$) be the 1-DOF Birkhoff normal form of $\lambda x y + H_0$ reached by a formal
symplectic flow $\gamma$. Then
$$\nu^{-1}(w) = \frac{w}{\lambda} - \frac{1}{\lambda} S[H_0]\!\left(\frac{w}{\lambda}\right)$$
is the two-sided compositional inverse of $\nu(z)$ in $\mathbb{C}\llbracket w \rrbracket$. -/
theorem theo_NF_1dof_inv {lam : ℂ} (hlam : lam ≠ 0) {F γ : ℝ → FormalSeries 1}
    {H₀ : FormalSeries 1} (hH₀ : H₀ ∈ HigherOrderSeries 1) {N_star : PowerSeries ℂ}
    (hN0 : PowerSeries.coeff 0 N_star = 0) (hN1 : PowerSeries.coeff 1 N_star = 0)
    (hflow : IsFormalHamFlow F γ) (hinit : γ 0 = quadHamiltonian (lam1 lam) + H₀)
    (hend : γ 1 = quadHamiltonian (lam1 lam) + liftXY N_star) :
    let ν : PowerSeries ℂ := PowerSeries.C lam * PowerSeries.X + N_star
    let nuInv : PowerSeries ℂ :=
      PowerSeries.C lam⁻¹ * PowerSeries.X -
        PowerSeries.C lam⁻¹ * (opS lam H₀).subst (PowerSeries.C lam⁻¹ * PowerSeries.X)
    ν.subst nuInv = PowerSeries.X ∧ nuInv.subst ν = PowerSeries.X := by
  intro ν nuInv
  have hS_inv : opS lam (liftXY N_star) = opS lam H₀ := by
    simpa [hend] using theo_1dof_sym_inv hlam hH₀ hflow hinit
  let u : PowerSeries ℂ := shiftDivX N_star
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftDivX, hN1]
  have hNu : N_star = PowerSeries.X * u := (X_mul_shiftDivX hN0).symm
  let ψ : PowerSeries ℂ := PowerSeries.C lam + u
  have hψ0 : PowerSeries.constantCoeff ψ = lam := by simp [ψ, hu0]
  rcases exists_inv_of_isUnit_constantCoeff
      (by rw [hψ0]; exact isUnit_iff_ne_zero.mpr hlam : IsUnit (PowerSeries.constantCoeff ψ)) with
    ⟨φ, hφ_mul, hφ_unit⟩
  have hφ0 : PowerSeries.constantCoeff φ = lam⁻¹ := by
    have h := congrArg PowerSeries.constantCoeff hφ_mul
    rw [map_mul, map_one, hψ0] at h; exact eq_inv_of_mul_eq_one_left h
  have hLP : PowerSeries.lagrangeParam φ hφ_unit = ν := by
    refine (PowerSeries.isUnit_iff_constantCoeff.2 hφ_unit).mul_right_cancel ?_
    rw [PowerSeries.lagrangeParam_mul_self,
      show ν = PowerSeries.X * ψ by simp only [ν, ψ, hNu]; ring,
      mul_assoc, mul_comm ψ φ, hφ_mul, mul_one]
  let T : PowerSeries ℂ := PowerSeries.lagrangeSeries φ hφ_unit
  have hT_eq : nuInv = T := by
    ext s; cases s with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply (φ := T),
        PowerSeries.constantCoeff_lagrangeSeries]
      simp only [nuInv, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X,
        coeff_subst_C_mul_X, coeff_opS_zero, mul_zero, sub_zero]
    | succ n => cases n with
      | zero =>
        change PowerSeries.coeff 1 nuInv = PowerSeries.coeff 1 T
        simp only [nuInv, T, map_sub, PowerSeries.coeff_one_lagrangeSeries, hφ0,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one, coeff_subst_C_mul_X,
          coeff_opS_one, mul_zero, sub_zero]
      | succ k =>
        set s := k + 2 with hs_def
        have hT_coeff : PowerSeries.coeff s T =
            (1 / (s : ℂ)) * PowerSeries.coeff (k + 1) (φ ^ s) := by
          have hcast : algebraMap ℚ ℂ (1 / ((k + 1 : ℕ) + 1 : ℚ)) = 1 / (s : ℂ) := by
            simp only [map_div₀, map_one, map_add, map_natCast, hs_def, Nat.cast_add]; ring
          simpa only [T, hs_def, hcast] using
            PowerSeries.coeff_succ_lagrangeSeries φ hφ_unit (k + 1)
        let v : PowerSeries ℂ := PowerSeries.C lam⁻¹ * u
        have hv0 : PowerSeries.constantCoeff v = 0 := by simp [v, hu0]
        have hψ_v : ψ = PowerSeries.C lam * (1 + v) := by
          simp only [ψ, v, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam,
            map_one, one_mul]
        have hφ_pow : φ ^ s = PowerSeries.C (lam⁻¹ ^ s) * negBinomSeries s v := by
          have h2 : PowerSeries.C (lam ^ s) * φ ^ s = negBinomSeries s v :=
            eq_negBinomSeries_of_mul_one_add_pow (by omega) hv0 (by
              calc (1 + v) ^ s * (PowerSeries.C (lam ^ s) * φ ^ s)
                  = (PowerSeries.C lam * (1 + v)) ^ s * φ ^ s := by rw [mul_pow, ← map_pow]; ring
                _ = (ψ * φ) ^ s := by rw [← hψ_v, mul_pow]
                _ = 1 := by rw [mul_comm ψ φ, hφ_mul, one_pow])
          rw [← h2, ← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hlam, one_pow, map_one,
            one_mul]
        have htrunc_S :
            (∑ m ∈ Finset.Icc 1 (2 * s - 2), PowerSeries.coeff s (opSTerm lam (liftXY N_star) m)) =
            ∑ m ∈ Finset.Icc 1 (k + 1), PowerSeries.coeff s (opSTerm lam (liftXY N_star) m) :=
          (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun m hm hnot => by
            rw [Finset.mem_Icc] at hm hnot; push Not at hnot; have := hnot hm.1
            rw [coeff_opSTerm lam (liftXY N_star) hm.1 s, ← liftXY_pow, aver1dof_liftXY,
              coeff_pow_eq_zero_of_lt_two_mul hN0 hN1 m (s + (m - 1)) (by omega), mul_zero]).symm
        rw [hT_coeff, hφ_pow, PowerSeries.coeff_C_mul,
          coeff_negBinomSeries_eq_sum_Icc hv0 (Nat.succ_pos k),
          show PowerSeries.coeff s nuInv =
            -lam⁻¹ * (lam⁻¹ ^ s * PowerSeries.coeff s (opS lam (liftXY N_star))) by
            rw [hS_inv]
            simp only [nuInv, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
              show s ≠ 1 by omega, ↓reduceIte, mul_zero, zero_sub, coeff_subst_C_mul_X]; ring,
          coeff_opS, htrunc_S, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        rw [coeff_opSTerm lam (liftXY N_star) hm.1 s, ← liftXY_pow, aver1dof_liftXY]
        have hv_pow : PowerSeries.coeff (k + 1) (v ^ m) =
            lam⁻¹ ^ m * PowerSeries.coeff (s + (m - 1)) (N_star ^ m) := by
          rw [show v ^ m = PowerSeries.C (lam⁻¹ ^ m) * u ^ m by
                rw [show v = PowerSeries.C lam⁻¹ * u from rfl, mul_pow, map_pow],
            PowerSeries.coeff_C_mul, hNu, mul_pow, show s + (m - 1) = m + (k + 1) by omega,
            PowerSeries.coeff_X_pow_mul']; simp
        have hsfac : (s.factorial : ℂ) = (s : ℂ) * ((s - 1).factorial : ℂ) := by
          have hs1 : s = (s - 1) + 1 := by omega
          conv_lhs => rw [hs1, Nat.factorial_succ, Nat.cast_mul, ← hs1]
        have hsign : (-1 : ℂ) ^ m = -((-1 : ℂ) ^ (m - 1)) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          ring
        have hlam_pow : lam⁻¹ ^ m = lam⁻¹ * (lam ^ (m - 1))⁻¹ := by
          rw [← inv_pow]; conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        rw [hv_pow, show s + (m - 1) = s - 1 + m by omega, hsfac, hsign, hlam_pow,
          choose_eq_factorial_div (s - 1) m]
        field_simp [hlam, (Nat.cast_ne_zero.mpr (by omega) : (s : ℂ) ≠ 0),
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℂ) ≠ 0),
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - 1)) : ((s - 1).factorial : ℂ) ≠ 0)]
  rw [hT_eq, ← hLP]
  exact ⟨PowerSeries.subst_lagrangeSeries_right φ hφ_unit,
    PowerSeries.subst_lagrangeSeries_left φ hφ_unit⟩

/-! ## 5. Corollary 3.1: Formal Linearizability Criterion -/

/-- **Corollary 3.1 (autonomous Lie exponential form)**:
For $\lambda \ne 0$ and $H_0 \in \mathcal{F}$, there exists $F \in \mathcal{F}$ with
$\exp(\mathrm{ad}_F)(\lambda x y + H_0) = \lambda x y$ if and only if $S[H_0] = 0$. -/
theorem cor_lin_lieExp {lam : ℂ} (hlam : lam ≠ 0) {H₀ : FormalSeries 1}
    (hH₀ : H₀ ∈ HigherOrderSeries 1) :
    (∃ F : FormalSeries 1, F ∈ HigherOrderSeries 1 ∧
      lieExp1 F (quadHamiltonian (lam1 lam) + H₀) = quadHamiltonian (lam1 lam)) ↔
      opS lam H₀ = 0 := by
  constructor
  · rintro ⟨F, hF, hlin⟩
    have h := theo_1dof_lieExp_inv hlam hF hH₀
    rw [hlin, sub_self, opS_zero] at h; exact h.symm
  · intro hS0
    rcases exists_birkhoffNormalForm_1dof hlam hH₀ with ⟨F, N_star, hF, hN0, hN1, hbnf⟩
    have hleft := (theo_NF_1dof_inv hlam hH₀ hN0 hN1
      (isFormalHamFlow_lieExp1 hF (quadHamiltonian (lam1 lam) + H₀)) (by simp)
      (by simpa using hbnf)).2
    have hhs_inv : PowerSeries.HasSubst (PowerSeries.C lam⁻¹ * PowerSeries.X) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    rw [hS0, show (0 : PowerSeries ℂ).subst (PowerSeries.C lam⁻¹ * PowerSeries.X) = 0 by
      rw [← PowerSeries.coe_substAlgHom hhs_inv, map_zero], mul_zero, sub_zero] at hleft
    have hhs : PowerSeries.HasSubst (PowerSeries.C lam * PowerSeries.X + N_star) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by
        rw [map_add, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_add]; simpa using hN0)
    rw [← PowerSeries.coe_substAlgHom hhs, map_mul, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_C, PowerSeries.subst_X hhs] at hleft
    change PowerSeries.C lam⁻¹ * (PowerSeries.C lam * PowerSeries.X + N_star) =
      PowerSeries.X at hleft
    have hNzero : N_star = 0 := by
      have hmul := congrArg (PowerSeries.C lam * ·) hleft
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam, map_one, one_mul] at hmul
      exact add_left_cancel (hmul.trans (add_zero _).symm)
    exact ⟨F, hF, by rw [hbnf, hNzero, liftXY_zero, add_zero]⟩

/-- **Corollary 3.1** (`\label{cor:lin}`, Section 3.1):
For $\lambda \ne 0$ and $H_0 \in \mathcal{F}$, the 1-DOF Hamiltonian $\lambda x y + H_0$ is
formally linearizable by a formal symplectic flow in $Sym$ if and only if $S[H_0] = 0$. -/
theorem cor_lin {lam : ℂ} (hlam : lam ≠ 0) {H₀ : FormalSeries 1}
    (hH₀ : H₀ ∈ HigherOrderSeries 1) :
    (∃ (F γ : ℝ → FormalSeries 1), IsFormalHamFlow F γ ∧
      γ 0 = quadHamiltonian (lam1 lam) + H₀ ∧ γ 1 = quadHamiltonian (lam1 lam)) ↔
      opS lam H₀ = 0 := by
  constructor
  · rintro ⟨F, γ, hflow, hinit, hend⟩
    have h := theo_1dof_sym_inv hlam hH₀ hflow hinit
    rw [hend, sub_self, opS_zero] at h; exact h.symm
  · intro hS0
    rcases (cor_lin_lieExp hlam hH₀).mpr hS0 with ⟨F, hF, hlin⟩
    exact ⟨fun _ => F, fun t => lieExp1 ((t : ℂ) • F) (quadHamiltonian (lam1 lam) + H₀),
      isFormalHamFlow_lieExp1 hF _, by simp, by simpa using hlin⟩

end

end Papers.arxiv_2605_02839
