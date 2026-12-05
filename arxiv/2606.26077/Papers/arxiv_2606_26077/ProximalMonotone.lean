module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Jaewook J. Suh, Edward Duc Hien
   Nguyen, Bicheng Ying, Shiqian Ma, "Toward a Systematic Understanding and Interactive Search
   of Lyapunov-Style Proofs in Optimization", arXiv:2606.26077,
   https://arxiv.org/abs/2606.26077. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Yosida
public import Papers.arxiv_2606_26077.Theory

/-!
# Existing Lyapunov-Style Analyses for Proximal Monotone Inclusion Algorithms

Formalization under standard Lean axioms of the three existing proximal monotone and strongly
monotone inclusion analyses in Section 4.1 of Yoon, Suh, Nguyen, Ying, and Ma
(`arXiv:2606.26077`), generalized from $\mathbb{R}^d$ to arbitrary complete real inner product
spaces $H$:

1. **APPM / OHM** (Proposition 2): equivalence of the accelerated proximal point method and
   optimal Halpern method, closed-form and partial-sum Lyapunov functions, step difference
   identity, monotonicity, and the tight $O(1/N^2)$ squared residual and nonexpansive fixed-point
   rates.
2. **Dual-OHM** (Proposition 3): dual optimal Halpern method, shifted Lyapunov function vanishing
   at $N - 1$, step difference identity, monotonicity, and tight $O(1/N^2)$ squared residual and
   nonexpansive fixed-point rates.
3. **OS-PPM / OC-Halpern** (Proposition 4): optimal contractive Halpern method for maximally
   $\mu$-strongly monotone operators ($\mu \ge 0$) via the shared Cayley operator `cayleyOp`,
   uniform sum-based polynomials $\varphi_k$ and $\Gamma_N$, step difference identity, full
   telescoped PEP certificate, and tight $\Gamma_N^{-2}$ operator and contractive fixed-point
   rates.

The new proximal monotone inclusion analyses from Sections 5.3 and 5.4 (`PPM` and
`Dual-OC-Halpern`) are formalized in `Papers/arxiv_2606_26077/NewProximalMonotone.lean`.

## Main declarations

- APPM & OHM: `ohmIter`, `appmIter`, `ohmX`, `ohmRes`, `ohmLyapunov`, `appmIter_eq_ohm`,
  `ohmLyapunov_zero`, `ohmLyapunov_sub_succ`, `ohmLyapunov_eq_partialSum`, `ohm_terminal_eq`,
  `ohm_rate`, `ohmFixedPointIter`, `ohmFixedPoint_rate`.
- Dual-OHM: `dualOhmIter`, `dualOhmTPrev`, `dualOhmX`, `dualOhmRes`, `dualOhmLyapunov`,
  `dualOhmLyapunov_last`, `dualOhmLyapunov_sub_succ`, `dualOhm_rate`, `dualOhmFixedPointIter`,
  `dualOhmFixedPoint_rate`.
- OC-Halpern: `ocPhi`, `ocGamma`, `ocHalpernIter`, `ocHalpernX`, `ocHalpernRes`,
  `ocHalpernLambda`, `ocHalpernLyapunov`, `ocHalpernLyapunov_zero`,
  `ocHalpernLyapunov_sub_succ`, `oc_terminal_identity`, `ocHalpernLyapunov_last_eq`,
  `ocHalpern_full_pep_certificate`, `ocHalpern_rate`, `ocHalpernFixedPointIter`,
  `ocHalpernFixedPointIter_cayleyOp`, `ocHalpernFixedPoint_rate`.

## Source correspondence

Anchored to `arXiv:2606.26077`:
- `sections/3_theory.tex`.
- `sections/4_existing_lyapunov_analyses.tex`:
  - `\label{section:appm-ohm}` (Proposition 2).
  - `\label{section:dual-ohm}` (`\label{alg:dual-ohm}`, Proposition 3).
  - `\label{section:os-ppm-and-oc-halpern}` (`\label{alg:oc-halpern}`,
    Proposition 4).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
open MonotoneOperator

namespace Papers.arxiv_2606_26077

/-! ### Inner-Product Expansion Helper Lemma -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ohm_terminal_identity {N : ℝ} (hN : N ≠ 0) (g u v : H) :
    ‖g‖ ^ 2 - (1 / N ^ 2) * ‖u + v‖ ^ 2 =
      (2 * ‖g‖ ^ 2 - (2 / N) * ⟪g, u⟫_ℝ) - (2 / N) * ⟪g, v⟫_ℝ -
        ‖g - (1 / N) • (u + v)‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u g, real_inner_comm v g, real_inner_comm v u]
  field_simp; ring

end Helpers

/-! ### Reflected Operator and Section 4.1.1: APPM and OHM -/

section ReflectedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The reflected resolvent operator $T_{\mathrm{refl}} = 2 J_A - I$ of $A$ with step size $1$. -/
noncomputable def reflectedResolvent (A : H → Set H) (y : H) : H :=
  (2 : ℝ) • resolvent A 1 y - y

/-- Definitional unfolding of `reflectedResolvent`. -/
theorem reflectedResolvent_def (A : H → Set H) (y : H) :
    reflectedResolvent A y = (2 : ℝ) • resolvent A 1 y - y := rfl

/-- Pointwise evaluation formula for `reflectedResolvent`. -/
@[simp, grind =] theorem reflectedResolvent_apply (A : H → Set H) (y : H) :
    reflectedResolvent A y = (2 : ℝ) • resolvent A 1 y - y := rfl

end ReflectedOperator

section AppmAndOhm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The accelerated proximal point method (APPM) iterate pair `(x_k, y_k)` starting from
$x_0 = y_0$. -/
noncomputable def appmIter (A : H → Set H) (y₀ : H) (k : ℕ) : H × H :=
  let st : H × H × H := Nat.rec (motive := fun _ ↦ H × H × H) (y₀, y₀, y₀)
    (fun j st ↦
      let xNext := resolvent A 1 st.2.1
      let c : ℝ := (j : ℝ) / (j + 2 : ℝ)
      (xNext, xNext + c • (xNext - st.1) - c • (st.1 - st.2.2), st.2.1)) k
  (st.1, st.2.1)

/-- The optimal Halpern method (OHM) sequence $y_k$ generated with reflected resolvent
$2 J_A - I$. -/
noncomputable def ohmIter (A : H → Set H) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 =>
    (1 / (k + 2 : ℝ)) • y₀ + ((k + 1 : ℝ) / (k + 2 : ℝ)) • reflectedResolvent A (ohmIter A y₀ k)

/-- Definitional equation for `ohmIter` at index `0`. -/
@[simp, grind =] theorem ohmIter_zero (A : H → Set H) (y₀ : H) :
    ohmIter A y₀ 0 = y₀ := rfl

/-- Recursive step equation for `ohmIter`. -/
@[simp, grind =] theorem ohmIter_succ (A : H → Set H) (y₀ : H) (k : ℕ) :
    ohmIter A y₀ (k + 1) =
      (1 / (k + 2 : ℝ)) • y₀ +
        ((k + 1 : ℝ) / (k + 2 : ℝ)) • reflectedResolvent A (ohmIter A y₀ k) := rfl

/-- The proximal iterate $x_k$ of OHM/APPM ($x_0 = y_0$, $x_{k+1} = J_A(y_k)$). -/
noncomputable def ohmX (A : H → Set H) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 => resolvent A 1 (ohmIter A y₀ k)

/-- Definitional equation for `ohmX` at index `0`. -/
@[simp, grind =] theorem ohmX_zero (A : H → Set H) (y₀ : H) : ohmX A y₀ 0 = y₀ := rfl

/-- Recursive formula for `ohmX` at successor indices. -/
@[simp, grind =] theorem ohmX_succ (A : H → Set H) (y₀ : H) (k : ℕ) :
    ohmX A y₀ (k + 1) = resolvent A 1 (ohmIter A y₀ k) := rfl

/-- The selected operator residual $\tilde{A} x_k = y_{k-1} - x_k$ for $k \ge 1$ (and `0` at
`k = 0`). -/
noncomputable def ohmRes (A : H → Set H) (y₀ : H) : ℕ → H
  | 0 => 0
  | k + 1 => ohmIter A y₀ k - ohmX A y₀ (k + 1)

/-- Evaluation of `ohmRes` at successor indices. -/
@[simp, grind =] theorem ohmRes_succ (A : H → Set H) (y₀ : H) (k : ℕ) :
    ohmRes A y₀ (k + 1) = ohmIter A y₀ k - ohmX A y₀ (k + 1) := rfl

private lemma appmAux_eq (A : H → Set H) (y₀ : H) :
    ∀ k : ℕ,
      let st : H × H × H := Nat.rec (motive := fun _ ↦ H × H × H) (y₀, y₀, y₀)
        (fun j st ↦
          let xNext := resolvent A 1 st.2.1
          let c : ℝ := (j : ℝ) / (j + 2 : ℝ)
          (xNext, xNext + c • (xNext - st.1) - c • (st.1 - st.2.2), st.2.1)) k
      st.1 = ohmX A y₀ k ∧ st.2.1 = ohmIter A y₀ k ∧ (1 ≤ k → st.2.2 = ohmIter A y₀ (k - 1))
  | 0 => ⟨rfl, rfl, fun h ↦ by omega⟩
  | k + 1 => by
    obtain ⟨hxk, hyk, hyprev⟩ := appmAux_eq A y₀ k; dsimp only
    refine ⟨by simp [hyk], ?_, fun _ ↦ by simpa using hyk⟩
    rw [hyk, hxk]
    rcases k with _ | k
    · simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, sub_zero]
      rw [ohmIter_succ, reflectedResolvent_apply, ohmIter_zero]; norm_num; module
    · rw [hyprev (by omega), Nat.add_sub_cancel, ohmIter_succ, ohmIter_succ,
        reflectedResolvent_apply, reflectedResolvent_apply, ← ohmX_succ, ← ohmX_succ]
      set yk := ohmIter A y₀ k; set x1 := ohmX A y₀ (k + 1); set x2 := ohmX A y₀ (k + 2)
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      rw [show (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 2 : ℝ)) = ((k : ℝ) + 1) / ((k : ℝ) + 3) by
          push_cast; ring,
        show (1 / (((k + 1 : ℕ) : ℝ) + 2)) = 1 / ((k : ℝ) + 3) by push_cast; ring,
        show ((((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + 2)) =
            ((k : ℝ) + 2) / ((k : ℝ) + 3) by push_cast; ring]
      have hl : x2 + (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (x2 - x1) -
          (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (x1 - yk) =
          (1 + ((k : ℝ) + 1) / ((k : ℝ) + 3)) • x2 +
            (-((k : ℝ) + 1) / ((k : ℝ) + 3) - ((k : ℝ) + 1) / ((k : ℝ) + 3)) • x1 +
            (((k : ℝ) + 1) / ((k : ℝ) + 3)) • yk := by module
      have hr : (1 / ((k : ℝ) + 3)) • y₀ + (((k : ℝ) + 2) / ((k : ℝ) + 3)) •
          ((2 : ℝ) • x2 - ((1 / ((k : ℝ) + 2)) • y₀ +
            (((k : ℝ) + 1) / ((k : ℝ) + 2)) • ((2 : ℝ) • x1 - yk))) =
          ((1 / ((k : ℝ) + 3) - ((k : ℝ) + 2) / ((k : ℝ) + 3) * (1 / ((k : ℝ) + 2)))) • y₀ +
            (((k : ℝ) + 2) / ((k : ℝ) + 3) * 2) • x2 +
            (-(((k : ℝ) + 2) / ((k : ℝ) + 3) * (((k : ℝ) + 1) / ((k : ℝ) + 2) * 2))) • x1 +
            (((k : ℝ) + 2) / ((k : ℝ) + 3) * (((k : ℝ) + 1) / ((k : ℝ) + 2))) • yk := by module
      change x2 + (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (x2 - x1) -
          (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (x1 - yk) =
        (1 / ((k : ℝ) + 3)) • y₀ + (((k : ℝ) + 2) / ((k : ℝ) + 3)) •
          ((2 : ℝ) • x2 - ((1 / ((k : ℝ) + 2)) • y₀ +
            (((k : ℝ) + 1) / ((k : ℝ) + 2)) • ((2 : ℝ) • x1 - yk)))
      rw [hl, hr,
        show (1 : ℝ) / ((k : ℝ) + 3) - ((k : ℝ) + 2) / ((k : ℝ) + 3) * (1 / ((k : ℝ) + 2)) = 0 by
          field_simp; ring,
        zero_smul, zero_add,
        show 1 + ((k : ℝ) + 1) / ((k : ℝ) + 3) = ((k : ℝ) + 2) / ((k : ℝ) + 3) * 2 by
          field_simp; ring,
        show -((k : ℝ) + 1) / ((k : ℝ) + 3) - ((k : ℝ) + 1) / ((k : ℝ) + 3) =
          -(((k : ℝ) + 2) / ((k : ℝ) + 3) * (((k : ℝ) + 1) / ((k : ℝ) + 2) * 2)) by
          field_simp; ring,
        show ((k : ℝ) + 1) / ((k : ℝ) + 3) =
          ((k : ℝ) + 2) / ((k : ℝ) + 3) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) by field_simp]

/-- The accelerated proximal point method (`appmIter`) and the optimal Halpern method (`ohmIter`,
`ohmX`) generate identical sequences $x_k$ and $y_k$. -/
theorem appmIter_eq_ohm (A : H → Set H) (y₀ : H) (k : ℕ) :
    (appmIter A y₀ k).1 = ohmX A y₀ k ∧ (appmIter A y₀ k).2 = ohmIter A y₀ k := by
  dsimp only [appmIter]; exact ⟨(appmAux_eq A y₀ k).1, (appmAux_eq A y₀ k).2.1⟩

/-- For maximally monotone $A$, the residual satisfies
$\tilde{A} x_k = y_{k-1} - x_k \in A(x_k)$ for all $k \ge 1$. -/
theorem ohmRes_mem [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (y₀ : H) {k : ℕ} (hk : 1 ≤ k) : ohmRes A y₀ k ∈ A (ohmX A y₀ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using hA.sub_resolvent_mem zero_lt_one (ohmIter A y₀ m)

/-- Closed-form Lyapunov function $V_k$ for APPM/OHM with horizon $N$. -/
noncomputable def ohmLyapunov (A : H → Set H) (N : ℕ) (y₀ : H) (k : ℕ) : ℝ :=
  2 * (k + 1 : ℝ) ^ 2 / (N : ℝ) ^ 2 * ‖ohmRes A y₀ (k + 1)‖ ^ 2 -
    2 * (k + 1 : ℝ) / (N : ℝ) ^ 2 * ⟪ohmRes A y₀ (k + 1), y₀ - ohmX A y₀ (k + 1)⟫_ℝ

/-- Definitional unfolding of `ohmLyapunov`. -/
theorem ohmLyapunov_def (A : H → Set H) (N : ℕ) (y₀ : H) (k : ℕ) :
    ohmLyapunov A N y₀ k =
      2 * (k + 1 : ℝ) ^ 2 / (N : ℝ) ^ 2 * ‖ohmRes A y₀ (k + 1)‖ ^ 2 -
        2 * (k + 1 : ℝ) / (N : ℝ) ^ 2 * ⟪ohmRes A y₀ (k + 1), y₀ - ohmX A y₀ (k + 1)⟫_ℝ := rfl

/-- Initial value of the APPM/OHM Lyapunov function: $V_0 = 0$. -/
@[simp, grind =] theorem ohmLyapunov_zero (A : H → Set H) (N : ℕ) (y₀ : H) :
    ohmLyapunov A N y₀ 0 = 0 := by simp [ohmLyapunov_def]

/-- Exact one-step Lyapunov difference identity for APPM/OHM. -/
theorem ohmLyapunov_sub_succ (A : H → Set H) (N : ℕ) (y₀ : H) (k : ℕ) :
    ohmLyapunov A N y₀ k - ohmLyapunov A N y₀ (k + 1) =
      2 * (k + 1 : ℝ) * (k + 2 : ℝ) / (N : ℝ) ^ 2 *
        ⟪ohmRes A y₀ (k + 1) - ohmRes A y₀ (k + 2), ohmX A y₀ (k + 1) - ohmX A y₀ (k + 2)⟫_ℝ := by
  set u := y₀ - ohmX A y₀ (k + 1); set g₁ := ohmRes A y₀ (k + 1); set g₂ := ohmRes A y₀ (k + 2)
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hy_k : ohmIter A y₀ k = ohmX A y₀ (k + 1) + g₁ := by simp only [g₁, ohmRes_succ]; abel
  have hy_k1 : ohmIter A y₀ (k + 1) = ohmX A y₀ (k + 2) + g₂ := by simp only [g₂, ohmRes_succ]; abel
  have hrel : ((k : ℝ) + 2) • (ohmX A y₀ (k + 2) + g₂) =
      y₀ + ((k : ℝ) + 1) • (ohmX A y₀ (k + 1) - g₁) := by
    rw [← hy_k1, ohmIter_succ, reflectedResolvent_apply, ← ohmX_succ, hy_k]
    have hc1 : ((k : ℝ) + 2) * (1 / ((k : ℝ) + 2)) = 1 := by field_simp
    have hc2 : ((k : ℝ) + 2) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) = (k : ℝ) + 1 := by field_simp
    calc _ = (((k : ℝ) + 2) * (1 / ((k : ℝ) + 2))) • y₀ +
          (((k : ℝ) + 2) * (((k : ℝ) + 1) / ((k : ℝ) + 2))) • (ohmX A y₀ (k + 1) - g₁) := by
            module
      _ = _ := by rw [hc1, hc2, one_smul]
  have hx12 : ohmX A y₀ (k + 1) - ohmX A y₀ (k + 2) =
      (-1 / ((k : ℝ) + 2)) • u + (((k : ℝ) + 1) / ((k : ℝ) + 2)) • g₁ + g₂ := by
    apply smul_right_injective H hk2; dsimp only
    have hsub := eq_sub_of_add_eq (by simpa [smul_add] using hrel :
      ((k : ℝ) + 2) • ohmX A y₀ (k + 2) + ((k : ℝ) + 2) • g₂ =
        y₀ + ((k : ℝ) + 1) • (ohmX A y₀ (k + 1) - g₁))
    have hl : ((k : ℝ) + 2) • (ohmX A y₀ (k + 1) - ohmX A y₀ (k + 2)) =
        (-1 : ℝ) • u + ((k : ℝ) + 1) • g₁ + ((k : ℝ) + 2) • g₂ := by
      rw [smul_sub, hsub]; dsimp only [u]; module
    have hr : ((k : ℝ) + 2) • ((-1 / ((k : ℝ) + 2)) • u + (((k : ℝ) + 1) / ((k : ℝ) + 2)) • g₁ +
        g₂) = (((k : ℝ) + 2) * (-1 / ((k : ℝ) + 2))) • u +
          (((k : ℝ) + 2) * (((k : ℝ) + 1) / ((k : ℝ) + 2))) • g₁ + ((k : ℝ) + 2) • g₂ := by
      module
    rw [hl, hr, show ((k : ℝ) + 2) * (-1 / ((k : ℝ) + 2)) = -1 by field_simp,
      show ((k : ℝ) + 2) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) = (k : ℝ) + 1 by field_simp]
  have hu2 : y₀ - ohmX A y₀ (k + 2) = u + (ohmX A y₀ (k + 1) - ohmX A y₀ (k + 2)) := by
    dsimp [u]; abel
  dsimp only [ohmLyapunov]; push_cast
  rw [show ohmRes A y₀ (k + 1) = g₁ from rfl, show y₀ - ohmX A y₀ (k + 1) = u from rfl,
    show ohmRes A y₀ (k + 1 + 1) = g₂ from rfl, hu2, hx12]
  simp only [← real_inner_self_eq_norm_sq, inner_add_right, inner_sub_left,
    real_inner_smul_right, real_inner_comm g₂ g₁]
  field_simp; ring

/-- Partial-sum representation of the APPM/OHM Lyapunov function $V_k$. -/
theorem ohmLyapunov_eq_partialSum (A : H → Set H) (N : ℕ) (y₀ : H) (k : ℕ) :
    ohmLyapunov A N y₀ k =
      - ∑ j ∈ Finset.range k, (2 * (j + 1 : ℝ) * (j + 2 : ℝ) / (N : ℝ) ^ 2) *
          ⟪ohmRes A y₀ (j + 1) - ohmRes A y₀ (j + 2),
            ohmX A y₀ (j + 1) - ohmX A y₀ (j + 2)⟫_ℝ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, neg_add, ← ih]; linarith [ohmLyapunov_sub_succ A N y₀ k]

/-- One-step monotonicity $V_{k+1} \le V_k$ for APPM/OHM under maximal monotonicity of $A$. -/
theorem ohmLyapunov_succ_le [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (N : ℕ) (y₀ : H) (k : ℕ) : ohmLyapunov A N y₀ (k + 1) ≤ ohmLyapunov A N y₀ k := by
  have hm := hA.isSetMonotone (ohmRes_mem hA y₀ (Nat.succ_pos k))
    (ohmRes_mem hA y₀ (Nat.succ_pos (k + 1)))
  rw [real_inner_comm] at hm
  have hc : 0 ≤ 2 * (k + 1 : ℝ) * (k + 2 : ℝ) / (N : ℝ) ^ 2 := by positivity
  linarith [ohmLyapunov_sub_succ A N y₀ k, mul_nonneg hc hm]

/-- Nonpositivity $V_k \le 0$ of the APPM/OHM Lyapunov function for all $k$. -/
theorem ohmLyapunov_nonpos [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (N : ℕ) (y₀ : H) (k : ℕ) : ohmLyapunov A N y₀ k ≤ 0 := by
  induction k with
  | zero => simp
  | succ k ih => exact (ohmLyapunov_succ_le hA N y₀ k).trans ih

/-- Terminal PEP identity for APPM/OHM at horizon $N \ge 1$. -/
theorem ohm_terminal_eq (A : H → Set H) {N : ℕ} (hN : 1 ≤ N) (y₀ xStar : H) :
    ‖ohmRes A y₀ N‖ ^ 2 - (1 / (N : ℝ) ^ 2) * ‖y₀ - xStar‖ ^ 2 =
      ohmLyapunov A N y₀ (N - 1) -
        (2 / (N : ℝ)) * ⟪ohmRes A y₀ N, ohmX A y₀ N - xStar⟫_ℝ -
        ‖ohmRes A y₀ N - (1 / (N : ℝ)) • (y₀ - xStar)‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV : ohmLyapunov A N y₀ (N - 1) =
      2 * ‖ohmRes A y₀ N‖ ^ 2 - (2 / (N : ℝ)) * ⟪ohmRes A y₀ N, y₀ - ohmX A y₀ N⟫_ℝ := by
    have hpred : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
    dsimp only [ohmLyapunov]; rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, hpred]
    rw [show 2 * (N : ℝ) ^ 2 / (N : ℝ) ^ 2 = 2 by field_simp,
      show 2 * (N : ℝ) / (N : ℝ) ^ 2 = 2 / (N : ℝ) by field_simp]
  have hid := ohm_terminal_identity hN0 (ohmRes A y₀ N) (y₀ - ohmX A y₀ N) (ohmX A y₀ N - xStar)
  rwa [show (y₀ - ohmX A y₀ N) + (ohmX A y₀ N - xStar) = y₀ - xStar by abel, ← hV] at hid

/-- Tight $O(1/N^2)$ last-iterate squared residual rate for APPM/OHM:
$\|\tilde{A} x_N\|^2 \le \frac{1}{N^2} \|y_0 - x_\star\|^2$. -/
theorem ohm_rate [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {N : ℕ} (hN : 1 ≤ N) {y₀ xStar : H} (hx : xStar ∈ zeroSet A) :
    ‖ohmRes A y₀ N‖ ^ 2 ≤ (1 / (N : ℝ) ^ 2) * ‖y₀ - xStar‖ ^ 2 := by
  have hV := ohmLyapunov_nonpos hA N y₀ (N - 1)
  have hmono : 0 ≤ ⟪ohmRes A y₀ N, ohmX A y₀ N - xStar⟫_ℝ := by
    have hm := hA.isSetMonotone (ohmRes_mem hA y₀ hN) hx; rwa [sub_zero, real_inner_comm] at hm
  have hNpos : 0 ≤ 2 / (N : ℝ) := by positivity
  have hsq : 0 ≤ ‖ohmRes A y₀ N - (1 / (N : ℝ)) • (y₀ - xStar)‖ ^ 2 := sq_nonneg _
  linarith [ohm_terminal_eq A hN y₀ xStar, mul_nonneg hNpos hmono]

/-- Fixed-point form of the optimal Halpern method (OHM) for a single-valued operator $T$. -/
noncomputable def ohmFixedPointIter (T : H → H) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 => (1 / (k + 2 : ℝ)) • y₀ + ((k + 1 : ℝ) / (k + 2 : ℝ)) • T (ohmFixedPointIter T y₀ k)

/-- Definitional equation for `ohmFixedPointIter` at index `0`. -/
@[simp, grind =] theorem ohmFixedPointIter_zero (T : H → H) (y₀ : H) :
    ohmFixedPointIter T y₀ 0 = y₀ := rfl

/-- Recursive step equation for `ohmFixedPointIter`. -/
@[simp, grind =] theorem ohmFixedPointIter_succ (T : H → H) (y₀ : H) (k : ℕ) :
    ohmFixedPointIter T y₀ (k + 1) =
      (1 / (k + 2 : ℝ)) • y₀ + ((k + 1 : ℝ) / (k + 2 : ℝ)) • T (ohmFixedPointIter T y₀ k) := rfl

/-- Tight $O(1/N^2)$ last-iterate fixed-point residual rate for OHM on any nonexpansive operator
$T : H \to H$ with a fixed point $y_\star$:
$\|y_{N-1} - T(y_{N-1})\|^2 \le \frac{4}{N^2}\|y_0 - y_\star\|^2$. -/
theorem ohmFixedPoint_rate [CompleteSpace H] {T : H → H} (hT : LipschitzWith 1 T)
    {N : ℕ} (hN : 1 ≤ N) {y₀ yStar : H} (hy : Function.IsFixedPt T yStar) :
    ‖ohmFixedPointIter T y₀ (N - 1) - T (ohmFixedPointIter T y₀ (N - 1))‖ ^ 2 ≤
      (4 / (N : ℝ) ^ 2) * ‖y₀ - yStar‖ ^ 2 := by
  have hT0 : ∀ x y : H, ‖T x - T y‖ ≤ (1 / (1 + 2 * (0 : ℝ))) * ‖x - y‖ := fun x y ↦ by
    have hd := hT.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hd
    simpa using hd
  let A := cayleyInverseOp T 0
  obtain ⟨hmax, _, _, hTcay, hfix⟩ := isMaximalMonotone_cayleyInverseOp le_rfl hT0
  have hrefl : ∀ y : H, (2 : ℝ) • resolvent A 1 y - y = T y := fun y ↦ by
    rw [← cayleyOp_zero_param, hTcay]
  have hiter : ∀ k : ℕ, ohmIter A y₀ k = ohmFixedPointIter T y₀ k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [ohmIter_succ, reflectedResolvent_apply, hrefl, ih, ohmFixedPointIter_succ]
  have hresN : ohmFixedPointIter T y₀ (N - 1) - T (ohmFixedPointIter T y₀ (N - 1)) =
      (2 : ℝ) • ohmRes A y₀ N := by
    have hpred : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
    rw [← hiter (N - 1), ← hrefl,
      show ohmRes A y₀ N = ohmIter A y₀ (N - 1) - resolvent A 1 (ohmIter A y₀ (N - 1)) by
        conv_lhs => rw [← hpred]; simp [ohmRes_succ, ohmX_succ],
      two_smul, two_smul]
    abel
  have hnorm : ‖ohmFixedPointIter T y₀ (N - 1) - T (ohmFixedPointIter T y₀ (N - 1))‖ ^ 2 =
      4 * ‖ohmRes A y₀ N‖ ^ 2 := by rw [hresN, norm_smul, Real.norm_ofNat]; ring
  have hrate := ohm_rate hmax hN ((hfix yStar).mp hy) (y₀ := y₀)
  calc _ = 4 * ‖ohmRes A y₀ N‖ ^ 2 := hnorm
    _ ≤ 4 * ((1 / (N : ℝ) ^ 2) * ‖y₀ - yStar‖ ^ 2) := by linarith
    _ = (4 / (N : ℝ) ^ 2) * ‖y₀ - yStar‖ ^ 2 := by ring

end AppmAndOhm

/-! ### Section 4.1.2: Dual Optimal Halpern Method (Dual-OHM) -/

section DualOhm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The dual optimal Halpern method (Dual-OHM) sequence $y_k$ with horizon $N$ and
$T_{\mathrm{refl}}(y_{-1}) = y_0$. -/
noncomputable def dualOhmIter (A : H → Set H) (N : ℕ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | 1 => y₀ + (((N : ℝ) - 1) / (N : ℝ)) • (reflectedResolvent A y₀ - y₀)
  | k + 2 =>
    let yk1 := dualOhmIter A N y₀ (k + 1)
    let yk := dualOhmIter A N y₀ k
    yk1 + (((N : ℝ) - (k + 1 : ℕ) - 1) / ((N : ℝ) - (k + 1 : ℕ))) •
      (reflectedResolvent A yk1 - reflectedResolvent A yk)

/-- Previous reflected iterate $T_{\mathrm{refl}}(y_{k-1})$, with
$T_{\mathrm{refl}}(y_{-1}) = y_0$. -/
noncomputable def dualOhmTPrev (A : H → Set H) (N : ℕ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 => reflectedResolvent A (dualOhmIter A N y₀ k)

/-- Definitional equation for `dualOhmIter` at index `0`. -/
@[simp, grind =] theorem dualOhmIter_zero (A : H → Set H) (N : ℕ) (y₀ : H) :
    dualOhmIter A N y₀ 0 = y₀ := rfl

/-- Definitional equation for `dualOhmTPrev` at index `0`. -/
@[simp, grind =] theorem dualOhmTPrev_zero (A : H → Set H) (N : ℕ) (y₀ : H) :
    dualOhmTPrev A N y₀ 0 = y₀ := rfl

/-- Evaluation of `dualOhmTPrev` at successor indices. -/
@[simp, grind =] theorem dualOhmTPrev_succ (A : H → Set H) (N : ℕ) (y₀ : H) (k : ℕ) :
    dualOhmTPrev A N y₀ (k + 1) = reflectedResolvent A (dualOhmIter A N y₀ k) := rfl

/-- Uniform recursive step identity for `dualOhmIter` at every $k \ge 0$. -/
theorem dualOhmIter_succ (A : H → Set H) (N : ℕ) (y₀ : H) (k : ℕ) :
    dualOhmIter A N y₀ (k + 1) =
      dualOhmIter A N y₀ k + (((N : ℝ) - k - 1) / ((N : ℝ) - k)) •
        (reflectedResolvent A (dualOhmIter A N y₀ k) - dualOhmTPrev A N y₀ k) := by
  cases k <;> simp [dualOhmIter, dualOhmTPrev]

/-- Proximal iterate $x_k$ of Dual-OHM ($x_0 = y_0$, $x_{k+1} = J_A(y_k)$). -/
noncomputable def dualOhmX (A : H → Set H) (N : ℕ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 => resolvent A 1 (dualOhmIter A N y₀ k)

/-- Recursive formula for `dualOhmX` at successor indices. -/
@[simp, grind =] theorem dualOhmX_succ (A : H → Set H) (N : ℕ) (y₀ : H) (k : ℕ) :
    dualOhmX A N y₀ (k + 1) = resolvent A 1 (dualOhmIter A N y₀ k) := rfl

/-- Selected operator residual $\tilde{A} x_k = y_{k-1} - x_k$ of Dual-OHM for $k \ge 1$. -/
noncomputable def dualOhmRes (A : H → Set H) (N : ℕ) (y₀ : H) : ℕ → H
  | 0 => 0
  | k + 1 => dualOhmIter A N y₀ k - dualOhmX A N y₀ (k + 1)

/-- Evaluation of `dualOhmRes` at successor indices. -/
@[simp, grind =] theorem dualOhmRes_succ (A : H → Set H) (N : ℕ) (y₀ : H) (k : ℕ) :
    dualOhmRes A N y₀ (k + 1) = dualOhmIter A N y₀ k - dualOhmX A N y₀ (k + 1) := rfl

/-- For maximally monotone $A$, `dualOhmRes A N y₀ k ∈ A (dualOhmX A N y₀ k)` for $k \ge 1$. -/
theorem dualOhmRes_mem [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (N : ℕ) (y₀ : H) {k : ℕ} (hk : 1 ≤ k) : dualOhmRes A N y₀ k ∈ A (dualOhmX A N y₀ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using hA.sub_resolvent_mem zero_lt_one (dualOhmIter A N y₀ m)

/-- Shifted Lyapunov function $\widetilde{V}_k$ for Dual-OHM. -/
noncomputable def dualOhmLyapunov (A : H → Set H) (N : ℕ) (y₀ : H) (k : ℕ) : ℝ :=
  -(((N : ℝ) - k + 1) / (2 * ((N : ℝ) - k))) *
      ‖dualOhmIter A N y₀ k - dualOhmIter A N y₀ (N - 1)‖ ^ 2 +
    ⟪dualOhmIter A N y₀ k - dualOhmIter A N y₀ (N - 1),
      dualOhmTPrev A N y₀ k - dualOhmTPrev A N y₀ N⟫_ℝ -
    (((N : ℝ) - k - 1) / (2 * ((N : ℝ) - k))) *
      ‖dualOhmTPrev A N y₀ k - dualOhmTPrev A N y₀ N‖ ^ 2

/-- Definitional unfolding of `dualOhmLyapunov`. -/
theorem dualOhmLyapunov_def (A : H → Set H) (N : ℕ) (y₀ : H) (k : ℕ) :
    dualOhmLyapunov A N y₀ k =
      -(((N : ℝ) - k + 1) / (2 * ((N : ℝ) - k))) *
          ‖dualOhmIter A N y₀ k - dualOhmIter A N y₀ (N - 1)‖ ^ 2 +
        ⟪dualOhmIter A N y₀ k - dualOhmIter A N y₀ (N - 1),
          dualOhmTPrev A N y₀ k - dualOhmTPrev A N y₀ N⟫_ℝ -
        (((N : ℝ) - k - 1) / (2 * ((N : ℝ) - k))) *
          ‖dualOhmTPrev A N y₀ k - dualOhmTPrev A N y₀ N‖ ^ 2 := rfl

/-- Terminal value of the shifted Dual-OHM Lyapunov function: $\widetilde{V}_{N-1} = 0$. -/
@[simp, grind =] theorem dualOhmLyapunov_last (A : H → Set H) {N : ℕ} (hN : 1 ≤ N) (y₀ : H) :
    dualOhmLyapunov A N y₀ (N - 1) = 0 := by
  dsimp only [dualOhmLyapunov]
  rw [show ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 by rw [Nat.cast_sub hN, Nat.cast_one],
    sub_self, norm_zero, inner_zero_left]
  ring

private lemma dualOhm_pair_eq (A : H → Set H) {N : ℕ} (hN : 1 ≤ N) (y₀ : H) (k : ℕ) :
    let u : H := dualOhmIter A N y₀ k - dualOhmIter A N y₀ (N - 1)
    let w : H := dualOhmTPrev A N y₀ (k + 1) - dualOhmTPrev A N y₀ N
    dualOhmRes A N y₀ (k + 1) - dualOhmRes A N y₀ N = (1 / 2 : ℝ) • u + (-1 / 2 : ℝ) • w ∧
      dualOhmX A N y₀ (k + 1) - dualOhmX A N y₀ N = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w := by
  intro u w; have hpred : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
  have hg : ∀ j : ℕ, dualOhmRes A N y₀ (j + 1) =
      (1 / 2 : ℝ) • (dualOhmIter A N y₀ j - dualOhmTPrev A N y₀ (j + 1)) := fun j ↦ by
    rw [dualOhmRes_succ, dualOhmX_succ, dualOhmTPrev_succ, reflectedResolvent_apply]
    rw [show dualOhmIter A N y₀ j - ((2 : ℝ) • resolvent A 1 (dualOhmIter A N y₀ j) -
        dualOhmIter A N y₀ j) = (2 : ℝ) • (dualOhmIter A N y₀ j -
          resolvent A 1 (dualOhmIter A N y₀ j)) by module, smul_smul]; norm_num
  have hx : ∀ j : ℕ, dualOhmX A N y₀ (j + 1) =
      (1 / 2 : ℝ) • (dualOhmIter A N y₀ j + dualOhmTPrev A N y₀ (j + 1)) := fun j ↦ by
    rw [dualOhmX_succ, dualOhmTPrev_succ, reflectedResolvent_apply]
    rw [show dualOhmIter A N y₀ j + ((2 : ℝ) • resolvent A 1 (dualOhmIter A N y₀ j) -
        dualOhmIter A N y₀ j) = (2 : ℝ) • resolvent A 1 (dualOhmIter A N y₀ j) by abel,
      smul_smul]; norm_num
  have hgN := (congrArg (dualOhmRes A N y₀) hpred.symm).trans (by rw [hg (N - 1), hpred])
  have hxN := (congrArg (dualOhmX A N y₀) hpred.symm).trans (by rw [hx (N - 1), hpred])
  rw [hg k, hgN, hx k, hxN]; dsimp only [u, w]; constructor <;> module

/-- Exact one-step Lyapunov difference identity for Dual-OHM ($0 \le k \le N - 2$). -/
theorem dualOhmLyapunov_sub_succ (A : H → Set H) {N : ℕ} (y₀ : H) {k : ℕ}
    (hk : k + 1 < N) :
    dualOhmLyapunov A N y₀ k - dualOhmLyapunov A N y₀ (k + 1) =
      (2 / (((N : ℝ) - k) * ((N : ℝ) - k - 1))) *
        ⟪dualOhmRes A N y₀ (k + 1) - dualOhmRes A N y₀ N,
          dualOhmX A N y₀ (k + 1) - dualOhmX A N y₀ N⟫_ℝ := by
  have hN : 1 ≤ N := by omega
  set u := dualOhmIter A N y₀ k - dualOhmIter A N y₀ (N - 1)
  set v := dualOhmTPrev A N y₀ k - dualOhmTPrev A N y₀ N
  set w := dualOhmTPrev A N y₀ (k + 1) - dualOhmTPrev A N y₀ N
  set m : ℝ := (N : ℝ) - k
  have hm0 : m ≠ 0 := by
    have : (k : ℝ) < N := by exact_mod_cast (by omega : k < N)
    dsimp [m]; linarith
  have hm1 : m - 1 ≠ 0 := by
    have : (k : ℝ) + 1 < N := by exact_mod_cast hk
    dsimp [m]; linarith
  have hu1 : dualOhmIter A N y₀ (k + 1) - dualOhmIter A N y₀ (N - 1) =
      u + (-((m - 1) / m)) • v + ((m - 1) / m) • w := by
    rw [dualOhmIter_succ, ← dualOhmTPrev_succ]; dsimp only [u, v, w, m]; module
  obtain ⟨hg_eq, hx_eq⟩ := dualOhm_pair_eq A hN y₀ k
  dsimp only [dualOhmLyapunov]
  have hmk : (N : ℝ) - ((k + 1 : ℕ) : ℝ) = m - 1 := by push_cast; dsimp [m]; ring
  rw [hmk, show (N : ℝ) - k = m from rfl,
    show dualOhmIter A N y₀ k - dualOhmIter A N y₀ (N - 1) = u from rfl,
    show dualOhmTPrev A N y₀ k - dualOhmTPrev A N y₀ N = v from rfl,
    show dualOhmTPrev A N y₀ (k + 1) - dualOhmTPrev A N y₀ N = w from rfl,
    hu1, hg_eq, hx_eq]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
  field_simp; ring

/-- One-step monotonicity $\widetilde{V}_{k+1} \le \widetilde{V}_k$ for Dual-OHM
($0 \le k \le N - 2$). -/
theorem dualOhmLyapunov_succ_le [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {N : ℕ} (y₀ : H) {k : ℕ} (hk : k + 1 < N) :
    dualOhmLyapunov A N y₀ (k + 1) ≤ dualOhmLyapunov A N y₀ k := by
  have hN : 1 ≤ N := by omega
  have hm := hA.isSetMonotone (dualOhmRes_mem hA N y₀ (Nat.succ_pos k)) (dualOhmRes_mem hA N y₀ hN)
  rw [real_inner_comm] at hm
  have hklt1 : (k : ℝ) + 1 < N := by exact_mod_cast hk
  have hden : 0 ≤ 2 / (((N : ℝ) - k) * ((N : ℝ) - k - 1)) := by
    have h1 : 0 < (N : ℝ) - k := by linarith
    have h2 : 0 < (N : ℝ) - k - 1 := by linarith
    positivity
  linarith [dualOhmLyapunov_sub_succ A y₀ hk, mul_nonneg hden hm]

/-- Nonnegativity $0 \le \widetilde{V}_k$ of the Dual-OHM Lyapunov function for $k < N$. -/
theorem dualOhmLyapunov_nonneg [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {N : ℕ} (y₀ : H) {k : ℕ} (hk : k < N) :
    0 ≤ dualOhmLyapunov A N y₀ k := by
  have hN : 1 ≤ N := by omega
  obtain ⟨m, _⟩ := Nat.exists_eq_add_of_le (show k ≤ N - 1 by omega)
  induction m generalizing k with
  | zero => rw [show k = N - 1 by omega, dualOhmLyapunov_last A hN]
  | succ m ih =>
    have hlt : k + 1 < N := by omega
    exact (ih hlt (by omega)).trans (dualOhmLyapunov_succ_le hA y₀ hlt)

/-- Simplified initial value $\widetilde{V}_0$ for Dual-OHM at horizon $N \ge 1$. -/
theorem dualOhmLyapunov_zero_eq (A : H → Set H) {N : ℕ} (hN : 1 ≤ N) (y₀ : H) :
    dualOhmLyapunov A N y₀ 0 =
      (2 / (N : ℝ)) * ⟪dualOhmRes A N y₀ N, y₀ - dualOhmIter A N y₀ (N - 1)⟫_ℝ -
        (2 * ((N : ℝ) - 1) / (N : ℝ)) * ‖dualOhmRes A N y₀ N‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpred : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
  set u := y₀ - dualOhmIter A N y₀ (N - 1); set g := dualOhmRes A N y₀ N
  have hgN : g = dualOhmIter A N y₀ (N - 1) - dualOhmX A N y₀ N := by
    dsimp only [g]
    rw [congrArg (dualOhmRes A N y₀) hpred.symm, dualOhmRes_succ,
      congrArg (dualOhmX A N y₀) hpred.symm, hpred]
  have hTPN : dualOhmTPrev A N y₀ 0 - dualOhmTPrev A N y₀ N = u + (2 : ℝ) • g := by
    have hTN : dualOhmTPrev A N y₀ N = dualOhmIter A N y₀ (N - 1) - (2 : ℝ) • g := by
      rw [congrArg (dualOhmTPrev A N y₀) hpred.symm, dualOhmTPrev_succ, reflectedResolvent_apply,
        ← dualOhmX_succ, ← congrArg (dualOhmX A N y₀) hpred.symm, hgN]; module
    rw [dualOhmTPrev_zero, hTN]; dsimp only [u]; module
  dsimp only [dualOhmLyapunov]
  rw [Nat.cast_zero, sub_zero, hTPN,
    show dualOhmIter A N y₀ 0 - dualOhmIter A N y₀ (N - 1) = u from rfl]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm g u]
  field_simp; ring

/-- Tight $O(1/N^2)$ last-iterate squared residual rate for Dual-OHM:
$\|\tilde{A} x_N\|^2 \le \frac{1}{N^2}\|y_0 - x_\star\|^2$. -/
theorem dualOhm_rate [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {N : ℕ} (hN : 1 ≤ N) {y₀ xStar : H} (hx : xStar ∈ zeroSet A) :
    ‖dualOhmRes A N y₀ N‖ ^ 2 ≤ (1 / (N : ℝ) ^ 2) * ‖y₀ - xStar‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpred : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
  have hyx : y₀ - dualOhmIter A N y₀ (N - 1) = (y₀ - dualOhmX A N y₀ N) - dualOhmRes A N y₀ N := by
    rw [show dualOhmRes A N y₀ N = dualOhmIter A N y₀ (N - 1) - dualOhmX A N y₀ N by
      rw [congrArg (dualOhmRes A N y₀) hpred.symm, dualOhmRes_succ,
        congrArg (dualOhmX A N y₀) hpred.symm, hpred]]; abel
  have hV0_alt : - dualOhmLyapunov A N y₀ 0 =
      2 * ‖dualOhmRes A N y₀ N‖ ^ 2 -
        (2 / (N : ℝ)) * ⟪dualOhmRes A N y₀ N, y₀ - dualOhmX A N y₀ N⟫_ℝ := by
    rw [dualOhmLyapunov_zero_eq A hN y₀, hyx, inner_sub_right, real_inner_self_eq_norm_sq]
    field_simp; ring
  have hid := ohm_terminal_identity hN0 (dualOhmRes A N y₀ N)
    (y₀ - dualOhmX A N y₀ N) (dualOhmX A N y₀ N - xStar)
  rw [show (y₀ - dualOhmX A N y₀ N) + (dualOhmX A N y₀ N - xStar) = y₀ - xStar by abel,
    ← hV0_alt] at hid
  have hV0 := dualOhmLyapunov_nonneg hA y₀ hN
  have hmono : 0 ≤ ⟪dualOhmRes A N y₀ N, dualOhmX A N y₀ N - xStar⟫_ℝ := by
    have hm := hA.isSetMonotone (dualOhmRes_mem hA N y₀ hN) hx
    rwa [sub_zero, real_inner_comm] at hm
  have hNpos : 0 ≤ 2 / (N : ℝ) := by positivity
  have hsq : 0 ≤ ‖dualOhmRes A N y₀ N - (1 / (N : ℝ)) • (y₀ - xStar)‖ ^ 2 := sq_nonneg _
  linarith [hid, mul_nonneg hNpos hmono]

/-- Fixed-point form of Dual-OHM for a single-valued operator $T$. -/
noncomputable def dualOhmFixedPointIter (T : H → H) (N : ℕ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | 1 => y₀ + (((N : ℝ) - 1) / (N : ℝ)) • (T y₀ - y₀)
  | k + 2 =>
    let yk1 := dualOhmFixedPointIter T N y₀ (k + 1)
    let yk := dualOhmFixedPointIter T N y₀ k
    yk1 + (((N : ℝ) - (k + 1 : ℕ) - 1) / ((N : ℝ) - (k + 1 : ℕ))) • (T yk1 - T yk)

/-- Tight $O(1/N^2)$ last-iterate fixed-point residual rate for Dual-OHM on any nonexpansive
operator $T : H \to H$ with a fixed point $y_\star$:
$\|y_{N-1} - T(y_{N-1})\|^2 \le \frac{4}{N^2}\|y_0 - y_\star\|^2$. -/
theorem dualOhmFixedPoint_rate [CompleteSpace H] {T : H → H} (hT : LipschitzWith 1 T)
    {N : ℕ} (hN : 1 ≤ N) {y₀ yStar : H} (hy : Function.IsFixedPt T yStar) :
    ‖dualOhmFixedPointIter T N y₀ (N - 1) - T (dualOhmFixedPointIter T N y₀ (N - 1))‖ ^ 2 ≤
      (4 / (N : ℝ) ^ 2) * ‖y₀ - yStar‖ ^ 2 := by
  have hT0 : ∀ x y : H, ‖T x - T y‖ ≤ (1 / (1 + 2 * (0 : ℝ))) * ‖x - y‖ := fun x y ↦ by
    have hd := hT.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hd
    simpa using hd
  let A := cayleyInverseOp T 0
  obtain ⟨hmax, _, _, hTcay, hfix⟩ := isMaximalMonotone_cayleyInverseOp le_rfl hT0
  have hrefl : ∀ y : H, (2 : ℝ) • resolvent A 1 y - y = T y := fun y ↦ by
    rw [← cayleyOp_zero_param, hTcay]
  have hiter : ∀ k : ℕ, dualOhmIter A N y₀ k = dualOhmFixedPointIter T N y₀ k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · rfl
      · simp [dualOhmIter, dualOhmFixedPointIter, reflectedResolvent_apply, hrefl]
      · simp only [dualOhmIter, dualOhmFixedPointIter, reflectedResolvent_apply, hrefl]
        rw [ih (k + 1) (by omega), ih k (by omega)]
  have hresN : dualOhmFixedPointIter T N y₀ (N - 1) - T (dualOhmFixedPointIter T N y₀ (N - 1)) =
      (2 : ℝ) • dualOhmRes A N y₀ N := by
    have hpred : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
    rw [← hiter (N - 1), ← hrefl,
      show dualOhmRes A N y₀ N =
          dualOhmIter A N y₀ (N - 1) - resolvent A 1 (dualOhmIter A N y₀ (N - 1)) by
        rw [congrArg (dualOhmRes A N y₀) hpred.symm, dualOhmRes_succ, dualOhmX_succ]]
    module
  have hnorm :
      ‖dualOhmFixedPointIter T N y₀ (N - 1) - T (dualOhmFixedPointIter T N y₀ (N - 1))‖ ^ 2 =
        4 * ‖dualOhmRes A N y₀ N‖ ^ 2 := by rw [hresN, norm_smul, Real.norm_ofNat]; ring
  have hrate := dualOhm_rate hmax hN ((hfix yStar).mp hy) (y₀ := y₀)
  calc _ = 4 * ‖dualOhmRes A N y₀ N‖ ^ 2 := hnorm
    _ ≤ 4 * ((1 / (N : ℝ) ^ 2) * ‖y₀ - yStar‖ ^ 2) := by linarith
    _ = (4 / (N : ℝ) ^ 2) * ‖y₀ - yStar‖ ^ 2 := by ring

end DualOhm

/-! ### Section 4.1.3: OS-PPM and Optimal Contractive Halpern (OC-Halpern) -/

section OcHalpern

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Geometric-sum denominator polynomial $\varphi_k = \sum_{i=0}^k (1 + 2\mu)^{2i}$. -/
def ocPhi (μ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (1 + 2 * μ) ^ (2 * i)

/-- Contractive Halpern normalization polynomial $\Gamma_N = \sum_{i=0}^{N-1} (1 + 2\mu)^i$. -/
def ocGamma (μ : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (1 + 2 * μ) ^ i

/-- Value of `ocPhi` at `k = 0`. -/
@[simp, grind =] theorem ocPhi_zero (μ : ℝ) : ocPhi μ 0 = 1 := by
  simp [ocPhi]

/-- Recurrence relation $\varphi_{k+1} = 1 + (1 + 2\mu)^2 \varphi_k$. -/
theorem ocPhi_succ (μ : ℝ) (k : ℕ) :
    ocPhi μ (k + 1) = 1 + (1 + 2 * μ) ^ 2 * ocPhi μ k := by
  rw [ocPhi, Finset.sum_range_succ', mul_zero, pow_zero, add_comm _ 1]
  congr 1; rw [ocPhi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show 2 * (i + 1) = 2 + 2 * i by ring, pow_add]

/-- Consecutive difference $\varphi_{k+1} - \varphi_k = (1 + 2\mu)^{2(k+1)}$. -/
theorem ocPhi_succ_sub (μ : ℝ) (k : ℕ) :
    ocPhi μ (k + 1) - ocPhi μ k = (1 + 2 * μ) ^ (2 * (k + 1)) := by
  simp [ocPhi, Finset.sum_range_succ]

/-- Lower bound $1 \le \varphi_k$ for all $\mu \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem one_le_ocPhi (μ : ℝ) (k : ℕ) : 1 ≤ ocPhi μ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ocPhi_succ]
    linarith [mul_nonneg (sq_nonneg (1 + 2 * μ)) (by linarith : 0 ≤ ocPhi μ k)]

/-- Value of `ocGamma` at `N = 0`. -/
@[simp, grind =] theorem ocGamma_zero (μ : ℝ) : ocGamma μ 0 = 0 := by simp [ocGamma]

/-- Recurrence $\Gamma_{N+1} = \Gamma_N + (1 + 2\mu)^N$. -/
theorem ocGamma_succ (μ : ℝ) (N : ℕ) :
    ocGamma μ (N + 1) = ocGamma μ N + (1 + 2 * μ) ^ N := by simp [ocGamma, Finset.sum_range_succ]

/-- Shifted recurrence $\Gamma_{N+1} = 1 + (1 + 2\mu)\Gamma_N$. -/
theorem ocGamma_succ' (μ : ℝ) (N : ℕ) :
    ocGamma μ (N + 1) = 1 + (1 + 2 * μ) * ocGamma μ N := by
  rw [ocGamma, Finset.sum_range_succ', pow_zero, add_comm _ 1]
  congr 1; rw [ocGamma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']

/-- Lower bound $1 \le \Gamma_N$ for $\mu \ge 0$ and $N \ge 1$. -/
theorem one_le_ocGamma {μ : ℝ} (hμ : 0 ≤ μ) {N : ℕ} (hN : 1 ≤ N) : 1 ≤ ocGamma μ N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [ocGamma_succ']
  have hnn : 0 ≤ ocGamma μ m := Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _
  nlinarith

/-- Telescoping identity $2\mu \Gamma_N = (1 + 2\mu)^N - 1$, valid for all $\mu$ (including
$\mu = 0$). -/
theorem two_mul_ocGamma (μ : ℝ) (N : ℕ) : (2 * μ) * ocGamma μ N = (1 + 2 * μ) ^ N - 1 := by
  induction N with | zero => simp | succ N ih =>
    rw [ocGamma_succ', pow_succ]
    calc _ = 2 * μ + (1 + 2 * μ) * (2 * μ * ocGamma μ N) := by ring
      _ = 2 * μ + (1 + 2 * μ) * ((1 + 2 * μ) ^ N - 1) := by rw [ih]
      _ = _ := by ring

/-- Polynomial identity $(1 + \gamma)\varphi_{N-1} = (1 + \gamma^N)\Gamma_N$ for
$\gamma = 1 + 2\mu$ and $N \ge 1$, valid uniformly at $\mu = 0$ and $\mu > 0$. -/
theorem mul_ocPhi_pred_eq (μ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (1 + (1 + 2 * μ)) * ocPhi μ (N - 1) = (1 + (1 + 2 * μ) ^ N) * ocGamma μ N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  induction m with
  | zero => rw [ocPhi_zero, ocGamma_succ', ocGamma_zero]; ring
  | succ m ih =>
    rw [ocPhi_succ, ocGamma_succ', pow_succ (1 + 2 * μ) (m + 1)]
    have hgam : (1 + 2 * μ) ^ (m + 1) = 1 + 2 * μ * ocGamma μ (m + 1) := by
      linarith [two_mul_ocGamma μ (m + 1)]
    calc _ = (1 + (1 + 2 * μ)) + (1 + 2 * μ) ^ 2 * ((1 + (1 + 2 * μ)) * ocPhi μ m) := by ring
      _ = (1 + (1 + 2 * μ)) +
            (1 + 2 * μ) ^ 2 * ((1 + (1 + 2 * μ) ^ (m + 1)) * ocGamma μ (m + 1)) := by
            rw [ih (Nat.succ_pos m)]
      _ = _ := by rw [hgam]; ring

/-- Optimal contractive Halpern (OC-Halpern) sequence $y_k$. -/
noncomputable def ocHalpernIter (A : H → Set H) (μ : ℝ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 =>
    (1 - 1 / ocPhi μ (k + 1)) • cayleyOp A μ (ocHalpernIter A μ y₀ k) +
      (1 / ocPhi μ (k + 1)) • y₀

/-- Definitional equation for `ocHalpernIter` at index `0`. -/
@[simp, grind =] theorem ocHalpernIter_zero (A : H → Set H) (μ : ℝ) (y₀ : H) :
    ocHalpernIter A μ y₀ 0 = y₀ := rfl

/-- Recursive step equation for `ocHalpernIter`. -/
@[simp, grind =] theorem ocHalpernIter_succ (A : H → Set H) (μ : ℝ) (y₀ : H) (k : ℕ) :
    ocHalpernIter A μ y₀ (k + 1) =
      (1 - 1 / ocPhi μ (k + 1)) • cayleyOp A μ (ocHalpernIter A μ y₀ k) +
        (1 / ocPhi μ (k + 1)) • y₀ :=
  rfl

/-- Proximal iterate $x_k$ of OC-Halpern ($x_0 = y_0$, $x_{k+1} = J_A(y_k)$). -/
noncomputable def ocHalpernX (A : H → Set H) (μ : ℝ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 => resolvent A 1 (ocHalpernIter A μ y₀ k)

/-- Recursive formula for `ocHalpernX` at successor indices. -/
@[simp, grind =] theorem ocHalpernX_succ (A : H → Set H) (μ : ℝ) (y₀ : H) (k : ℕ) :
    ocHalpernX A μ y₀ (k + 1) = resolvent A 1 (ocHalpernIter A μ y₀ k) := rfl

/-- Selected operator residual $\tilde{A} x_k = y_{k-1} - x_k$ of OC-Halpern for $k \ge 1$. -/
noncomputable def ocHalpernRes (A : H → Set H) (μ : ℝ) (y₀ : H) : ℕ → H
  | 0 => 0
  | k + 1 => ocHalpernIter A μ y₀ k - ocHalpernX A μ y₀ (k + 1)

/-- Evaluation of `ocHalpernRes` at successor indices. -/
@[simp, grind =] theorem ocHalpernRes_succ (A : H → Set H) (μ : ℝ) (y₀ : H) (k : ℕ) :
    ocHalpernRes A μ y₀ (k + 1) = ocHalpernIter A μ y₀ k - ocHalpernX A μ y₀ (k + 1) := rfl

/-- For maximally monotone $A$, `ocHalpernRes A μ y₀ k ∈ A (ocHalpernX A μ y₀ k)` for $k \ge 1$.
-/
theorem ocHalpernRes_mem [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (μ : ℝ) (y₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ocHalpernRes A μ y₀ k ∈ A (ocHalpernX A μ y₀ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using hA.sub_resolvent_mem zero_lt_one (ocHalpernIter A μ y₀ m)

/-- Strong-monotonicity multiplier $\lambda_{j,j+1}$ for OC-Halpern. -/
noncomputable def ocHalpernLambda (μ : ℝ) (N j : ℕ) : ℝ :=
  let γ : ℝ := 1 + 2 * μ
  2 * (1 + γ) / ((1 + 1 / γ ^ N) * (ocGamma μ N) ^ 2) *
    (1 / γ ^ (2 * j)) * ocPhi μ j * ocPhi μ (j - 1)

/-- Definitional unfolding of `ocHalpernLambda`. -/
theorem ocHalpernLambda_def (μ : ℝ) (N j : ℕ) :
    ocHalpernLambda μ N j =
      2 * (1 + (1 + 2 * μ)) / ((1 + 1 / (1 + 2 * μ) ^ N) * (ocGamma μ N) ^ 2) *
        (1 / (1 + 2 * μ) ^ (2 * j)) * ocPhi μ j * ocPhi μ (j - 1) := rfl

/-- Lyapunov function $V_k$ for OS-PPM / OC-Halpern with horizon $N$ and monotonicity $\mu \ge 0$.
-/
noncomputable def ocHalpernLyapunov (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) (k : ℕ) : ℝ :=
  let γ : ℝ := 1 + 2 * μ
  (1 + γ) / ((1 + 1 / γ ^ N) * (ocGamma μ N) ^ 2) *
    (1 / γ ^ (2 * (k + 1))) * ocPhi μ k *
    ((1 + γ) * ocPhi μ k * ‖ocHalpernRes A μ y₀ (k + 1)‖ ^ 2 -
      2 * ⟪ocHalpernRes A μ y₀ (k + 1), y₀ - ocHalpernX A μ y₀ (k + 1)⟫_ℝ -
      2 * μ * ‖y₀ - ocHalpernX A μ y₀ (k + 1)‖ ^ 2)

/-- Definitional unfolding of `ocHalpernLyapunov`. -/
theorem ocHalpernLyapunov_def (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) (k : ℕ) :
    ocHalpernLyapunov A μ N y₀ k =
      (1 + (1 + 2 * μ)) / ((1 + 1 / (1 + 2 * μ) ^ N) * (ocGamma μ N) ^ 2) *
        (1 / (1 + 2 * μ) ^ (2 * (k + 1))) * ocPhi μ k *
        ((1 + (1 + 2 * μ)) * ocPhi μ k * ‖ocHalpernRes A μ y₀ (k + 1)‖ ^ 2 -
          2 * ⟪ocHalpernRes A μ y₀ (k + 1), y₀ - ocHalpernX A μ y₀ (k + 1)⟫_ℝ -
          2 * μ * ‖y₀ - ocHalpernX A μ y₀ (k + 1)‖ ^ 2) := rfl

/-- Initial value of the OC-Halpern Lyapunov function: $V_0 = 0$. -/
@[simp, grind =] theorem ocHalpernLyapunov_zero (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) :
    ocHalpernLyapunov A μ N y₀ 0 = 0 := by
  dsimp only [ocHalpernLyapunov]
  rw [ocPhi_zero, show y₀ - ocHalpernX A μ y₀ 1 = ocHalpernRes A μ y₀ 1 by simp [ocHalpernRes_succ],
    real_inner_self_eq_norm_sq]; ring

/-- Exact one-step Lyapunov difference identity for OC-Halpern. -/
theorem ocHalpernLyapunov_sub_succ (A : H → Set H) {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) (y₀ : H)
    (k : ℕ) :
    ocHalpernLyapunov A μ N y₀ k - ocHalpernLyapunov A μ N y₀ (k + 1) =
      ocHalpernLambda μ N (k + 1) *
        (⟪ocHalpernRes A μ y₀ (k + 1) - ocHalpernRes A μ y₀ (k + 2),
            ocHalpernX A μ y₀ (k + 1) - ocHalpernX A μ y₀ (k + 2)⟫_ℝ -
          μ * ‖ocHalpernX A μ y₀ (k + 1) - ocHalpernX A μ y₀ (k + 2)‖ ^ 2) := by
  set γ : ℝ := 1 + 2 * μ; have hγ : 0 < γ := by dsimp [γ]; linarith
  set φ : ℝ := ocPhi μ k; have hφ_pos : 0 < φ := by linarith [one_le_ocPhi μ k]
  have hφ1_eq : ocPhi μ (k + 1) = 1 + γ ^ 2 * φ := ocPhi_succ μ k
  have hφ1_pos : 0 < 1 + γ ^ 2 * φ := by positivity
  set u := y₀ - ocHalpernX A μ y₀ (k + 1)
  set g₁ := ocHalpernRes A μ y₀ (k + 1); set g₂ := ocHalpernRes A μ y₀ (k + 2)
  have hT_eq : cayleyOp A μ (ocHalpernIter A μ y₀ k) =
      ocHalpernX A μ y₀ (k + 1) - (1 / γ) • g₁ := by
    have hyk : ocHalpernIter A μ y₀ k = ocHalpernX A μ y₀ (k + 1) + g₁ := by simp [g₁]
    rw [cayleyOp_apply, ← ocHalpernX_succ, hyk]; module
  have hu2 : y₀ - ocHalpernX A μ y₀ (k + 2) =
      (γ ^ 2 * φ / (1 + γ ^ 2 * φ)) • u + (γ * φ / (1 + γ ^ 2 * φ)) • g₁ + g₂ := by
    have hyk1 : ocHalpernIter A μ y₀ (k + 1) = ocHalpernX A μ y₀ (k + 2) + g₂ := by simp [g₂]
    rw [show y₀ - ocHalpernX A μ y₀ (k + 2) = y₀ - ocHalpernIter A μ y₀ (k + 1) + g₂ by
      rw [hyk1]; abel, ocHalpernIter_succ, hT_eq, hφ1_eq]
    have hc1 : 1 - 1 / (1 + γ ^ 2 * φ) = γ ^ 2 * φ / (1 + γ ^ 2 * φ) := by field_simp; ring
    have hc2 : (γ ^ 2 * φ / (1 + γ ^ 2 * φ)) * (1 / γ) = γ * φ / (1 + γ ^ 2 * φ) := by field_simp
    calc _ = (1 - 1 / (1 + γ ^ 2 * φ)) • u + ((1 - 1 / (1 + γ ^ 2 * φ)) * (1 / γ)) • g₁ + g₂ := by
          dsimp [u]; module
      _ = _ := by rw [hc1, hc2]
  have hx12 : ocHalpernX A μ y₀ (k + 1) - ocHalpernX A μ y₀ (k + 2) =
      (y₀ - ocHalpernX A μ y₀ (k + 2)) - u := by dsimp [u]; abel
  have hμ_sub : μ = (γ - 1) / 2 := by dsimp [γ]; ring
  rw [show μ * ‖ocHalpernX A μ y₀ (k + 1) - ocHalpernX A μ y₀ (k + 2)‖ ^ 2 =
      ((γ - 1) / 2) * ‖ocHalpernX A μ y₀ (k + 1) - ocHalpernX A μ y₀ (k + 2)‖ ^ 2 by
    rw [hμ_sub]]
  dsimp only [ocHalpernLyapunov, ocHalpernLambda]
  rw [Nat.add_sub_cancel, show (k + 1) + 1 = k + 2 from rfl,
    show 2 * ((k + 1 : ℕ) + 1) = 2 * (k + 1) + 2 by ring, pow_add,
    show 1 + 2 * μ = γ from rfl, show 2 * μ = γ - 1 by dsimp [γ]; ring,
    hφ1_eq, show ocPhi μ k = φ from rfl,
    show ocHalpernRes A μ y₀ (k + 1) = g₁ from rfl,
    show ocHalpernRes A μ y₀ (k + 2) = g₂ from rfl,
    show y₀ - ocHalpernX A μ y₀ (k + 1) = u from rfl,
    hx12, hu2]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm g₁ u, real_inner_comm g₂ u, real_inner_comm g₂ g₁]
  field_simp; ring

/-- Partial-sum representation of the OC-Halpern Lyapunov function $V_k$. -/
theorem ocHalpernLyapunov_eq_partialSum (A : H → Set H) {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ)
    (y₀ : H) (k : ℕ) :
    ocHalpernLyapunov A μ N y₀ k =
      - ∑ j ∈ Finset.range k, ocHalpernLambda μ N (j + 1) *
          (⟪ocHalpernRes A μ y₀ (j + 1) - ocHalpernRes A μ y₀ (j + 2),
              ocHalpernX A μ y₀ (j + 1) - ocHalpernX A μ y₀ (j + 2)⟫_ℝ -
            μ * ‖ocHalpernX A μ y₀ (j + 1) - ocHalpernX A μ y₀ (j + 2)‖ ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, neg_add, ← ih]
    linarith [ocHalpernLyapunov_sub_succ A hμ N y₀ k]

/-- One-step monotonicity $V_{k+1} \le V_k$ for OC-Halpern under $\mu$-strong monotonicity. -/
theorem ocHalpernLyapunov_succ_le [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμ : 0 ≤ μ) (hstrong : IsSetStronglyMonotone μ A) (N : ℕ) (y₀ : H) (k : ℕ) :
    ocHalpernLyapunov A μ N y₀ (k + 1) ≤ ocHalpernLyapunov A μ N y₀ k := by
  have hm := hstrong (ocHalpernRes_mem hA μ y₀ (Nat.succ_pos k))
    (ocHalpernRes_mem hA μ y₀ (Nat.succ_pos (k + 1)))
  rw [real_inner_comm] at hm
  have hlam : 0 ≤ ocHalpernLambda μ N (k + 1) := by
    dsimp only [ocHalpernLambda]
    have hγ : 0 ≤ 1 + 2 * μ := by linarith
    have h1 : 0 ≤ ocPhi μ (k + 1) := by linarith [one_le_ocPhi μ (k + 1)]
    have h2 : 0 ≤ ocPhi μ k := by linarith [one_le_ocPhi μ k]
    have h5 : 0 ≤ 1 + 1 / (1 + 2 * μ) ^ N :=
      add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg hγ _))
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg (by linarith) (mul_nonneg h5 (sq_nonneg _)))
      (div_nonneg zero_le_one (pow_nonneg hγ _))) h1) h2
  linarith [ocHalpernLyapunov_sub_succ A hμ N y₀ k, mul_nonneg hlam (sub_nonneg.mpr hm)]

/-- Nonpositivity $V_k \le 0$ of the OC-Halpern Lyapunov function for all $k$. -/
theorem ocHalpernLyapunov_nonpos [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμ : 0 ≤ μ) (hstrong : IsSetStronglyMonotone μ A) (N : ℕ) (y₀ : H) (k : ℕ) :
    ocHalpernLyapunov A μ N y₀ k ≤ 0 := by
  induction k with
  | zero => simp
  | succ k ih => exact (ocHalpernLyapunov_succ_le hA hμ hstrong N y₀ k).trans ih

/-- Terminal algebraic identity decomposing $\|g\|^2 - \Gamma_N^{-2}\|u + v\|^2$ into the
terminal quadratic expression, the anchor strong-monotonicity term, and the single sum-of-squares
norm term. -/
theorem oc_terminal_identity {μ : ℝ} (N : ℕ) (hN : 1 ≤ N) (hμ : 0 ≤ μ) (g u v : H) :
    let γ : ℝ := 1 + 2 * μ
    let Γ : ℝ := ocGamma μ N
    ‖g‖ ^ 2 - (1 / Γ ^ 2) * ‖u + v‖ ^ 2 =
      ((1 + 1 / γ ^ N) * ‖g‖ ^ 2 - (2 / (Γ * γ ^ N)) * ⟪g, u⟫_ℝ -
          (2 * μ / (Γ * γ ^ N)) * ‖u‖ ^ 2) -
        (2 / Γ) * (⟪g, v⟫_ℝ - μ * ‖v‖ ^ 2) -
        (1 / (γ ^ N * Γ ^ 2)) * ‖Γ • g + (-1 : ℝ) • u + (-γ ^ N) • v‖ ^ 2 := by
  intro γ Γ
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hΓ : 0 < Γ := by linarith [one_le_ocGamma hμ hN]
  have hpow : γ ^ N = (γ - 1) * Γ + 1 := by
    have h2 : 2 * μ = γ - 1 := by dsimp [γ]; ring
    linarith [two_mul_ocGamma μ N]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u g, real_inner_comm v g, real_inner_comm v u]
  field_simp; rw [hpow]; dsimp only [γ]; ring

/-- Simplified expression of $V_{N-1}$ for OC-Halpern at horizon $N \ge 1$. -/
theorem ocHalpernLyapunov_last_eq (A : H → Set H) {μ : ℝ} (hμ : 0 ≤ μ) {N : ℕ} (hN : 1 ≤ N)
    (y₀ : H) :
    let γ : ℝ := 1 + 2 * μ
    let Γ : ℝ := ocGamma μ N
    ocHalpernLyapunov A μ N y₀ (N - 1) =
      (1 + 1 / γ ^ N) * ‖ocHalpernRes A μ y₀ N‖ ^ 2 -
        (2 / (Γ * γ ^ N)) * ⟪ocHalpernRes A μ y₀ N, y₀ - ocHalpernX A μ y₀ N⟫_ℝ -
        (2 * μ / (Γ * γ ^ N)) * ‖y₀ - ocHalpernX A μ y₀ N‖ ^ 2 := by
  intro γ Γ
  have hpred : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hΓ : 0 < Γ := by linarith [one_le_ocGamma hμ hN]
  have hphi := mul_ocPhi_pred_eq μ hN
  change _ = _; dsimp only [ocHalpernLyapunov]
  rw [show 1 + 2 * μ = γ from rfl, show ocGamma μ N = Γ from rfl,
    hpred, show γ ^ (2 * N) = (γ ^ N) ^ 2 by rw [← pow_mul, mul_comm 2 N]]
  have hphi' : ocPhi μ (N - 1) = (1 + γ ^ N) * Γ / (1 + γ) := by
    have h1γ : 1 + γ ≠ 0 := by positivity
    field_simp; linarith [hphi]
  rw [hphi']; field_simp; ring

/-- Exact full PEP identity for OS-PPM / OC-Halpern at horizon $N \ge 1$, obtained by
telescoping the one-step Lyapunov differences from $0$ to $N - 1$. -/
theorem ocHalpern_full_pep_certificate (A : H → Set H) {μ : ℝ} (hμ : 0 ≤ μ)
    {N : ℕ} (hN : 1 ≤ N) (y₀ xStar : H) :
    ‖ocHalpernRes A μ y₀ N‖ ^ 2 - (1 / (ocGamma μ N) ^ 2) * ‖y₀ - xStar‖ ^ 2 =
      -(∑ k ∈ Finset.Ico 1 N, ocHalpernLambda μ N k *
          (⟪ocHalpernRes A μ y₀ k - ocHalpernRes A μ y₀ (k + 1),
              ocHalpernX A μ y₀ k - ocHalpernX A μ y₀ (k + 1)⟫_ℝ -
            μ * ‖ocHalpernX A μ y₀ k - ocHalpernX A μ y₀ (k + 1)‖ ^ 2)) -
        (2 / ocGamma μ N) *
          (⟪ocHalpernRes A μ y₀ N, ocHalpernX A μ y₀ N - xStar⟫_ℝ -
            μ * ‖ocHalpernX A μ y₀ N - xStar‖ ^ 2) -
        (((1 + 2 * μ) ^ N)⁻¹ / (ocGamma μ N) ^ 2) *
          ‖ocGamma μ N • ocHalpernRes A μ y₀ N + (ocHalpernX A μ y₀ N - y₀) -
            (1 + 2 * μ) ^ N • (ocHalpernX A μ y₀ N - xStar)‖ ^ 2 := by
  set γ : ℝ := 1 + 2 * μ; set Γ : ℝ := ocGamma μ N
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hΓ : 0 < Γ := by linarith [one_le_ocGamma hμ hN]
  have hsum : ocHalpernLyapunov A μ N y₀ (N - 1) =
      -(∑ k ∈ Finset.Ico 1 N, ocHalpernLambda μ N k *
          (⟪ocHalpernRes A μ y₀ k - ocHalpernRes A μ y₀ (k + 1),
              ocHalpernX A μ y₀ k - ocHalpernX A μ y₀ (k + 1)⟫_ℝ -
            μ * ‖ocHalpernX A μ y₀ k - ocHalpernX A μ y₀ (k + 1)‖ ^ 2)) := by
    rw [ocHalpernLyapunov_eq_partialSum A hμ N y₀ (N - 1), Finset.sum_Ico_eq_sum_range]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_comm 1 j]
  have hid := oc_terminal_identity N hN hμ (ocHalpernRes A μ y₀ N)
    (y₀ - ocHalpernX A μ y₀ N) (ocHalpernX A μ y₀ N - xStar)
  dsimp only at hid
  rw [show (y₀ - ocHalpernX A μ y₀ N) + (ocHalpernX A μ y₀ N - xStar) = y₀ - xStar by abel,
    ← ocHalpernLyapunov_last_eq A hμ hN y₀, hsum] at hid
  have hvec : Γ • ocHalpernRes A μ y₀ N + (-1 : ℝ) • (y₀ - ocHalpernX A μ y₀ N) +
      (-γ ^ N) • (ocHalpernX A μ y₀ N - xStar) =
      Γ • ocHalpernRes A μ y₀ N + (ocHalpernX A μ y₀ N - y₀) -
        γ ^ N • (ocHalpernX A μ y₀ N - xStar) := by module
  have hcoef : 1 / (γ ^ N * Γ ^ 2) = (γ ^ N)⁻¹ / Γ ^ 2 := by field_simp
  rw [hvec, hcoef] at hid
  exact hid

/-- Tight last-iterate squared residual rate for OS-PPM / OC-Halpern under $\mu$-strong
monotonicity ($\mu \ge 0$):
$\|\tilde{A} x_N\|^2 \le \frac{1}{\Gamma_N^2}\|y_0 - x_\star\|^2$. -/
theorem ocHalpern_rate [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμ : 0 ≤ μ) (hstrong : IsSetStronglyMonotone μ A)
    {N : ℕ} (hN : 1 ≤ N) {y₀ xStar : H} (hx : xStar ∈ zeroSet A) :
    ‖ocHalpernRes A μ y₀ N‖ ^ 2 ≤ (1 / (ocGamma μ N) ^ 2) * ‖y₀ - xStar‖ ^ 2 := by
  set γ : ℝ := 1 + 2 * μ; set Γ : ℝ := ocGamma μ N
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hΓ : 0 < Γ := by linarith [one_le_ocGamma hμ hN]
  have hid := oc_terminal_identity N hN hμ (ocHalpernRes A μ y₀ N)
    (y₀ - ocHalpernX A μ y₀ N) (ocHalpernX A μ y₀ N - xStar)
  dsimp only at hid
  rw [show (y₀ - ocHalpernX A μ y₀ N) + (ocHalpernX A μ y₀ N - xStar) = y₀ - xStar by abel,
    ← ocHalpernLyapunov_last_eq A hμ hN y₀] at hid
  have hV := ocHalpernLyapunov_nonpos hA hμ hstrong N y₀ (N - 1)
  have hm : 0 ≤ ⟪ocHalpernRes A μ y₀ N, ocHalpernX A μ y₀ N - xStar⟫_ℝ -
      μ * ‖ocHalpernX A μ y₀ N - xStar‖ ^ 2 := by
    have hst := hstrong (ocHalpernRes_mem hA μ y₀ hN) hx
    rw [sub_zero, real_inner_comm] at hst; linarith
  have hgam : 0 ≤ 2 / Γ := by positivity
  have hsq : 0 ≤ (1 / (γ ^ N * Γ ^ 2)) *
      ‖Γ • ocHalpernRes A μ y₀ N + (-1 : ℝ) • (y₀ - ocHalpernX A μ y₀ N) +
        (-γ ^ N) • (ocHalpernX A μ y₀ N - xStar)‖ ^ 2 := by positivity
  linarith [mul_nonneg hgam hm]

/-- Contractive fixed-point form of OC-Halpern for a single-valued operator $T$. -/
noncomputable def ocHalpernFixedPointIter (T : H → H) (μ : ℝ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 =>
    (1 - 1 / ocPhi μ (k + 1)) • T (ocHalpernFixedPointIter T μ y₀ k) +
      (1 / ocPhi μ (k + 1)) • y₀

/-- Definitional equation for `ocHalpernFixedPointIter` at index `0`. -/
@[simp, grind =] theorem ocHalpernFixedPointIter_zero (T : H → H) (μ : ℝ) (y₀ : H) :
    ocHalpernFixedPointIter T μ y₀ 0 = y₀ := rfl

/-- Recursive step equation for `ocHalpernFixedPointIter`. -/
@[simp, grind =] theorem ocHalpernFixedPointIter_succ (T : H → H) (μ : ℝ) (y₀ : H) (k : ℕ) :
    ocHalpernFixedPointIter T μ y₀ (k + 1) =
      (1 - 1 / ocPhi μ (k + 1)) • T (ocHalpernFixedPointIter T μ y₀ k) +
        (1 / ocPhi μ (k + 1)) • y₀ := rfl

/-- For `T = cayleyOp A μ`, `ocHalpernFixedPointIter` coincides with `ocHalpernIter`. -/
theorem ocHalpernFixedPointIter_cayleyOp (A : H → Set H) (μ : ℝ) (y₀ : H) (k : ℕ) :
    ocHalpernFixedPointIter (cayleyOp A μ) μ y₀ k = ocHalpernIter A μ y₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Tight last-iterate fixed-point residual rate for OC-Halpern on any $(1 + 2\mu)^{-1}$-Lipschitz
operator $T : H \to H$ ($\mu \ge 0$) with a fixed point $y_\star$:
$\|y_{N-1} - T(y_{N-1})\|^2 \le \left(\frac{1 + (1 + 2\mu)^{-1}}{\Gamma_N}\right)^2
\|y_0 - y_\star\|^2$. -/
theorem ocHalpernFixedPoint_rate [CompleteSpace H] {μ : ℝ} (hμ : 0 ≤ μ)
    {T : H → H} (hT : ∀ x y : H, ‖T x - T y‖ ≤ (1 / (1 + 2 * μ)) * ‖x - y‖)
    {N : ℕ} (hN : 1 ≤ N) {y₀ yStar : H} (hy : Function.IsFixedPt T yStar) :
    ‖ocHalpernFixedPointIter T μ y₀ (N - 1) -
        T (ocHalpernFixedPointIter T μ y₀ (N - 1))‖ ^ 2 ≤
      ((1 + 1 / (1 + 2 * μ)) / ocGamma μ N) ^ 2 * ‖y₀ - yStar‖ ^ 2 := by
  let A := cayleyInverseOp T μ
  obtain ⟨hmax, hstrong, _, hTcay, hfix⟩ := isMaximalMonotone_cayleyInverseOp hμ hT
  have hpred : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
  have hresN : ocHalpernFixedPointIter T μ y₀ (N - 1) -
      T (ocHalpernFixedPointIter T μ y₀ (N - 1)) =
      (1 + 1 / (1 + 2 * μ)) • ocHalpernRes A μ y₀ N := by
    have hT0 : ocHalpernFixedPointIter T μ y₀ (N - 1) -
        T (ocHalpernFixedPointIter T μ y₀ (N - 1)) =
        ocHalpernFixedPointIter (cayleyOp A μ) μ y₀ (N - 1) -
          cayleyOp A μ (ocHalpernFixedPointIter (cayleyOp A μ) μ y₀ (N - 1)) := by
      rw [hTcay]
    rw [hT0, ocHalpernFixedPointIter_cayleyOp, sub_cayleyOp_eq, proxResidual_apply,
      ← ocHalpernX_succ, ← ocHalpernRes_succ, hpred]
  have hc_nn : 0 ≤ 1 + 1 / (1 + 2 * μ) := by
    have : 0 < 1 + 2 * μ := by linarith
    positivity
  have hnorm : ‖ocHalpernFixedPointIter T μ y₀ (N - 1) -
      T (ocHalpernFixedPointIter T μ y₀ (N - 1))‖ ^ 2 =
      (1 + 1 / (1 + 2 * μ)) ^ 2 * ‖ocHalpernRes A μ y₀ N‖ ^ 2 := by
    rw [hresN, norm_smul, Real.norm_of_nonneg hc_nn, mul_pow]
  have hrate := ocHalpern_rate hmax hμ hstrong hN ((hfix yStar).mp hy) (y₀ := y₀)
  calc ‖ocHalpernFixedPointIter T μ y₀ (N - 1) -
          T (ocHalpernFixedPointIter T μ y₀ (N - 1))‖ ^ 2
      = (1 + 1 / (1 + 2 * μ)) ^ 2 * ‖ocHalpernRes A μ y₀ N‖ ^ 2 := hnorm
    _ ≤ (1 + 1 / (1 + 2 * μ)) ^ 2 * ((1 / (ocGamma μ N) ^ 2) * ‖y₀ - yStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hrate (sq_nonneg _)
    _ = ((1 + 1 / (1 + 2 * μ)) / ocGamma μ N) ^ 2 * ‖y₀ - yStar‖ ^ 2 := by ring

end OcHalpern

end Papers.arxiv_2606_26077
