module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Suhan Zhong, Jinling Zhou, Jiawang Nie, and Xindong Tang, "Sparse Copositive Polynomial
Optimization", arXiv:2604.00180 (v1), https://arxiv.org/abs/2604.00180. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2604_00180.Problem
public import PaperLib.Optimization.SumOfSquares.MomentCone

/-!
# Sparse Copositive Polynomial Optimization: Tightness Characterizations and Rank-One Extraction

Formalizes Section 3 (`\label{thm:tight:char}`, `\label{thm:rank1_tight}`, and Example 3.3) of
Zhong–Zhou–Nie–Tang, *Sparse Copositive Polynomial Optimization* (`arXiv:2604.00180v1`) under
standard Lean axioms:

1. **Primal SOS weak duality & Theorem 3.1 (`\label{thm:tight:char}`)**:
   - Unconditional primal upper bound `P.sosOptVal k ≤ P.optVal`.
   - Part (i) (`sos_tight_attained_iff_exists_decomp`): attainment of `r` in the `k`-th sparse SOS
     relaxation if and only if `P.f i + p i ∈ \mathrm{Qmod}_{Δ_i}[x_{Δ_i}]_{2k}` with
     `∑ i, liftPoly (P.Δ i) (p i) + g(x; λ, μ) + r = 0` and `μ ≥ 0`.
   - Part (ii) (`optVal_attained_iff_exists_common_zero`): under such a decomposition at
     `P.optVal = (r : EReal)`, attainment of the primal optimum if and only if there exists
     `u ∈ P.feasibleSet` with `g(u; λ, μ) = 0` and `(P.f i + p i)(u_{Δ_i}) = 0` for all `i`.
   - Part (iii) (`isSOSTight_iff_forall_eps`): for `1 ≤ m` and `P.optVal = (r : EReal)`,
     `P.IsSOSTight k` if and only if for every `ε > 0` there exist `p_i`, `λ`, and `μ ≥ 0` with
     `∑ i, liftPoly (P.Δ i) (p i) + g(x; λ, μ) + r = 0` and
     `P.f i + p i + C ε ∈ \mathrm{Qmod}_{Δ_i}[x_{Δ_i}]_{2k}`.
2. **Rank-one moment tightness & global minimizer extraction (Theorem 3.2,
   `\label{thm:rank1_tight}`)**:
   - `isMomentTight_and_isMinimizer_of_rank_eq_one` and
     `isMomentTight_and_isMinimizer_of_rank_le_one`: when a moment minimizer `yStar` of order
     `k ≥ max P.initOrder 1` satisfies `rank M_{Δ_i}^{(k₀)}[yStar_{Δ_i}] = 1` for every clique
     `i`, `P.IsMomentTight k` holds and `projVec P.Δ yStar` is a global minimizer of `P`.
3. **Illustrative three-clique quartic example (Example 3.3)**:
   - `example33Problem`, `example33_isCliqueCover`, `example33_initOrder`, `example33_sos_feasible`,
     and `example33_isMinimizer_and_tight` certifying `f_min = 4`, global minimizer `(1, 1, 1)`,
     tightness at order `k = 2`, and rank-one clique moment matrices.

## Main declarations

- `Papers.«arxiv-2604.00180».SparseCopositiveProblem.sosFeasible_le_eval_of_mem_feasibleSet`,
  `Papers.«arxiv-2604.00180».SparseCopositiveProblem.sosOptVal_le_optVal`,
  `Papers.«arxiv-2604.00180».SparseCopositiveProblem.sos_tight_attained_iff_exists_decomp`,
  `Papers.«arxiv-2604.00180».SparseCopositiveProblem.optVal_attained_iff_exists_common_zero`,
  `Papers.«arxiv-2604.00180».SparseCopositiveProblem.isSOSTight_iff_forall_eps`.
- `Papers.«arxiv-2604.00180».SparseCopositiveProblem.isMomentTight_and_isMinimizer_of_rank_le_one`,
  `Papers.«arxiv-2604.00180».SparseCopositiveProblem.isMomentTight_and_isMinimizer_of_rank_eq_one`.
- `Papers.«arxiv-2604.00180».example33Delta`, `Papers.«arxiv-2604.00180».example33F`,
  `Papers.«arxiv-2604.00180».example33Problem`,
  `Papers.«arxiv-2604.00180».example33_isCliqueCover`,
  `Papers.«arxiv-2604.00180».example33_initOrder`,
  `Papers.«arxiv-2604.00180».example33_sos_feasible`,
  `Papers.«arxiv-2604.00180».example33_isMinimizer_and_tight`.

## Source correspondence

- Sec. 3, Theorem 3.1 (`\label{thm:tight:char}`, `SpaCop_arXiv_1st.tex:550-658`):
  `SparseCopositiveProblem.sosFeasible_le_eval_of_mem_feasibleSet`,
  `SparseCopositiveProblem.sosOptVal_le_optVal`,
  `SparseCopositiveProblem.sos_tight_attained_iff_exists_decomp`,
  `SparseCopositiveProblem.optVal_attained_iff_exists_common_zero`,
  `SparseCopositiveProblem.isSOSTight_iff_forall_eps`.
- Sec. 3, Theorem 3.2 (`\label{thm:rank1_tight}`, `SpaCop_arXiv_1st.tex:664-687`):
  `SparseCopositiveProblem.isMomentTight_and_isMinimizer_of_rank_le_one`,
  `SparseCopositiveProblem.isMomentTight_and_isMinimizer_of_rank_eq_one`.
- Sec. 3, Example 3.3 (`SpaCop_arXiv_1st.tex:693-736`):
  `example33Delta`, `example33F`, `example33Problem`, `example33_isCliqueCover`,
  `example33_initOrder`, `example33_sos_feasible`, `example33_isMinimizer_and_tight`.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2604_00180

/-! ### 1. Sparse SOS Tightness Characterizations (Theorem 3.1) -/

namespace SparseCopositiveProblem

section TightnessChar

variable {n m m₁ m₂ : ℕ}

/-- Any SOS-feasible lower bound `γ` satisfies `γ ≤ eval x P.objective` for every feasible
point `x ∈ P.feasibleSet`. -/
theorem sosFeasible_le_eval_of_mem_feasibleSet
    {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ} {γ : ℝ} {lam : Fin m₁ → ℝ}
    {mu : Fin m₂ → ℝ} (hsos : P.IsSOSFeasible k γ lam mu) {x : Fin n → ℝ}
    (hx : x ∈ P.feasibleSet) : γ ≤ eval x P.objective := by
  have hq : 0 ≤ eval x (P.objective - P.lagrangePoly lam mu - MvPolynomial.C γ) :=
    hsos.2.eval_nonneg hx.2.2
  simp only [map_sub, eval_C] at hq
  linarith [lagrangePoly_nonneg_of_isFeasible (lam := lam) hsos.1 hx]

/-- **Primal SOS Relaxation Weak Duality** (`f_k^{spa} ≤ f_{min}`): the order-`k` sparse SOS
relaxation value never exceeds `P.optVal`. -/
theorem sosOptVal_le_optVal (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ) :
    P.sosOptVal k ≤ P.optVal :=
  P.sosOptVal_le_iff.mpr fun _ _ _ hsos ↦
    coe_le_optVal_iff.mpr fun _ hx ↦ P.sosFeasible_le_eval_of_mem_feasibleSet hsos hx

/-- **Theorem 3.1(i)** (`\label{thm:tight:char}`): for any `r : ℝ` and relaxation order `k`,
the order-`k` sparse SOS relaxation achieves value `r` if and only if there exist
`p_i ∈ ℝ[x_{Δ_i}]`, `λ ∈ ℝ^{m₁}`, and `μ ∈ ℝ_+^{m₂}` such that
`∑ i, liftPoly (P.Δ i) (p i) + g(x; λ, μ) + r = 0` and
`P.f i + p i ∈ \mathrm{Qmod}_{Δ_i}[x_{Δ_i}]_{2k}` for every `i`. -/
theorem sos_tight_attained_iff_exists_decomp
    (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ) (r : ℝ) :
    (∃ (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ), P.IsSOSFeasible k r lam mu) ↔
      ∃ (p : (i : Fin m) → MvPolynomial (P.Δ i) ℝ) (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ),
        (∀ r', 0 ≤ mu r') ∧
        (∑ i, liftPoly (P.Δ i) (p i)) + P.lagrangePoly lam mu + MvPolynomial.C r = 0 ∧
        ∀ i, IsNonnegOrthantQMod k (P.f i + p i) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, mu, hmu, q, hq, hdecomp⟩
    refine ⟨fun i ↦ q i - P.f i, lam, mu, hmu, ?_, fun i ↦ ?_⟩
    · simp only [map_sub, Finset.sum_sub_distrib, ← objective_def]
      rw [← hdecomp]
      abel
    · rw [add_sub_cancel]
      exact hq i
  · rintro ⟨p, lam, mu, hmu, hsum, hq⟩
    refine ⟨lam, mu, hmu, fun i ↦ P.f i + p i, hq, ?_⟩
    simp only [map_add, Finset.sum_add_distrib, ← objective_def]
    have hneg : ∑ i, liftPoly (P.Δ i) (p i) = -P.lagrangePoly lam mu - MvPolynomial.C r := by
      calc ∑ i, liftPoly (P.Δ i) (p i)
          = (∑ i, liftPoly (P.Δ i) (p i)) + P.lagrangePoly lam mu + MvPolynomial.C r -
              P.lagrangePoly lam mu - MvPolynomial.C r := by abel
        _ = -P.lagrangePoly lam mu - MvPolynomial.C r := by rw [hsum, zero_sub]
    rw [hneg]
    abel

private lemma eval_objective_sub_eq_of_decomp
    {P : SparseCopositiveProblem n m m₁ m₂} {r : ℝ}
    {p : (i : Fin m) → MvPolynomial (P.Δ i) ℝ} {lam : Fin m₁ → ℝ} {mu : Fin m₂ → ℝ}
    (hdecomp : (∑ i, liftPoly (P.Δ i) (p i)) + P.lagrangePoly lam mu + MvPolynomial.C r = 0)
    (x : Fin n → ℝ) :
    eval x P.objective - r =
      (∑ i, eval (restrictVec (P.Δ i) x) (P.f i + p i)) + eval x (P.lagrangePoly lam mu) := by
  have hev := congrArg (eval x) hdecomp
  simp only [map_add, map_sum, eval_liftPoly, eval_C, map_zero] at hev
  simp only [eval_objective, map_add, Finset.sum_add_distrib]
  linarith

/-- **Theorem 3.1(ii)** (`\label{thm:tight:char}`): suppose `P.optVal = (r : EReal)` and
`∑ i, liftPoly (P.Δ i) (p i) + g(x; λ, μ) + r = 0` with `μ ≥ 0` and
`P.f i + p i ∈ \mathrm{Qmod}_{Δ_i}[x_{Δ_i}]_{2k}` for all `i`. Then the optimal value of `P`
is attained if and only if there exists `u ∈ P.feasibleSet` such that `g(u; λ, μ) = 0` and
`(P.f i + p i)(u_{Δ_i}) = 0` for all `i`. -/
theorem optVal_attained_iff_exists_common_zero
    {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ} {r : ℝ}
    (hopt : P.optVal = (r : EReal))
    {p : (i : Fin m) → MvPolynomial (P.Δ i) ℝ} {lam : Fin m₁ → ℝ} {mu : Fin m₂ → ℝ}
    (hmu : ∀ r', 0 ≤ mu r')
    (hdecomp : (∑ i, liftPoly (P.Δ i) (p i)) + P.lagrangePoly lam mu + MvPolynomial.C r = 0)
    (hq : ∀ i, IsNonnegOrthantQMod k (P.f i + p i)) :
    (∃ u, P.IsMinimizer u) ↔
      ∃ u ∈ P.feasibleSet, eval u (P.lagrangePoly lam mu) = 0 ∧
        ∀ i, eval (restrictVec (P.Δ i) u) (P.f i + p i) = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hu_eq : eval u P.objective = r := by
      have hcoe : ((eval u P.objective : ℝ) : EReal) = (r : EReal) :=
        hu.optVal_eq.symm.trans hopt
      exact EReal.coe_eq_coe_iff.mp hcoe
    have hsum0 :
        (∑ i, eval (restrictVec (P.Δ i) u) (P.f i + p i)) +
          eval u (P.lagrangePoly lam mu) = 0 := by
      rw [← eval_objective_sub_eq_of_decomp hdecomp u, hu_eq, sub_self]
    have hterm_nn : ∀ i, 0 ≤ eval (restrictVec (P.Δ i) u) (P.f i + p i) := fun i ↦
      (hq i).eval_nonneg fun j ↦ hu.1.2.2 j.1
    have hlag_nn : 0 ≤ eval u (P.lagrangePoly lam mu) :=
      lagrangePoly_nonneg_of_isFeasible (lam := lam) hmu hu.1
    have hsum_nn : 0 ≤ ∑ i, eval (restrictVec (P.Δ i) u) (P.f i + p i) :=
      Finset.sum_nonneg fun i _ ↦ hterm_nn i
    have hlag0 : eval u (P.lagrangePoly lam mu) = 0 := by linarith
    have hsum_each0 : ∑ i, eval (restrictVec (P.Δ i) u) (P.f i + p i) = 0 := by linarith
    refine ⟨u, hu.1, hlag0, fun i ↦ ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp
      hsum_each0 i (Finset.mem_univ i)
  · rintro ⟨u, hu, hlag0, hq0⟩
    have hu_eq : eval u P.objective = r := by
      have hdiff := eval_objective_sub_eq_of_decomp hdecomp u
      simp only [hq0, Finset.sum_const_zero, hlag0, add_zero, sub_eq_zero] at hdiff
      exact hdiff
    refine ⟨u, hu, fun z hz ↦ ?_⟩
    have hle : (r : EReal) ≤ ((eval z P.objective : ℝ) : EReal) := hopt ▸ optVal_le_of_mem hz
    rw [hu_eq]
    exact EReal.coe_le_coe_iff.mp hle

private lemma isNonnegOrthantQMod_C_of_nonneg {σ : Type*} [Fintype σ] (k : ℕ) {c : ℝ}
    (hc : 0 ≤ c) : IsNonnegOrthantQMod k (MvPolynomial.C c : MvPolynomial σ ℝ) := by
  refine isNonnegOrthantQMod_of_isBoundedDegreeSOS
    ⟨1, fun _ ↦ MvPolynomial.C (Real.sqrt c), fun _ ↦ by simp, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq, ← map_mul,
    Real.mul_self_sqrt hc]

/-- **Theorem 3.1(iii)** (`\label{thm:tight:char}`): when `1 ≤ m` and `P.optVal = (r : EReal)`,
the order-`k` sparse SOS relaxation is tight (`P.IsSOSTight k`) if and only if for every `ε > 0`
there exist `p_i ∈ ℝ[x_{Δ_i}]`, `λ ∈ ℝ^{m₁}`, and `μ ∈ ℝ_+^{m₂}` such that
`∑ i, liftPoly (P.Δ i) (p i) + g(x; λ, μ) + r = 0` and
`P.f i + p i + C ε ∈ \mathrm{Qmod}_{Δ_i}[x_{Δ_i}]_{2k}` for every `i`. -/
theorem isSOSTight_iff_forall_eps
    {P : SparseCopositiveProblem n m m₁ m₂} (hm : 1 ≤ m) {k : ℕ} {r : ℝ}
    (hopt : P.optVal = (r : EReal)) :
    P.IsSOSTight k ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (p : (i : Fin m) → MvPolynomial (P.Δ i) ℝ) (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ),
          (∀ r', 0 ≤ mu r') ∧
          (∑ i, liftPoly (P.Δ i) (p i)) + P.lagrangePoly lam mu + MvPolynomial.C r = 0 ∧
          ∀ i, IsNonnegOrthantQMod k (P.f i + p i + MvPolynomial.C ε) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨?_, ?_⟩
  · intro htight ε hε
    have hlt : ((r - (m : ℝ) * ε : ℝ) : EReal) < P.sosOptVal k := by
      rw [htight, hopt, EReal.coe_lt_coe_iff]
      linarith [mul_pos hm_pos hε]
    rw [sosOptVal_def, lt_sSup_iff] at hlt
    obtain ⟨_, ⟨γ, ⟨lam, mu, hmu, q, hq, hdecomp⟩, rfl⟩, hγ⟩ := hlt
    rw [EReal.coe_lt_coe_iff] at hγ
    let δ : ℝ := γ - (r - (m : ℝ) * ε)
    have hδ : 0 < δ := sub_pos.mpr hγ
    let i₀ : Fin m := ⟨0, hm⟩
    let p : (i : Fin m) → MvPolynomial (P.Δ i) ℝ := fun i ↦
      if i = i₀ then q i - P.f i - MvPolynomial.C ε + MvPolynomial.C δ
      else q i - P.f i - MvPolynomial.C ε
    refine ⟨p, lam, mu, hmu, ?_, fun i ↦ ?_⟩
    · have hsum_p : ∑ i, liftPoly (P.Δ i) (p i) =
          (∑ i, liftPoly (P.Δ i) (q i - P.f i - MvPolynomial.C ε)) +
            liftPoly (P.Δ i₀) (MvPolynomial.C δ) := by
        have hite : ∀ i : Fin m, liftPoly (P.Δ i) (p i) =
            liftPoly (P.Δ i) (q i - P.f i - MvPolynomial.C ε) +
              if i = i₀ then liftPoly (P.Δ i₀) (MvPolynomial.C δ) else 0 := fun i ↦ by
          dsimp only [p]
          split_ifs with h
          · subst h; rw [map_add]
          · rw [add_zero]
        simp_rw [hite]
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
      rw [hsum_p]
      simp only [map_sub, liftPoly_C, Finset.sum_sub_distrib, ← objective_def, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast, ← map_mul]
      rw [← hdecomp]
      have hC_alg : (-MvPolynomial.C γ - MvPolynomial.C ((m : ℝ) * ε) + MvPolynomial.C δ +
          MvPolynomial.C r : MvPolynomial (Fin n) ℝ) =
          MvPolynomial.C (-γ - (m : ℝ) * ε + δ + r) := by
        simp only [map_add, map_sub, map_neg]
      have hzero : -γ - (m : ℝ) * ε + δ + r = 0 := by dsimp [δ]; ring
      calc P.objective - P.lagrangePoly lam mu - MvPolynomial.C γ - P.objective -
              MvPolynomial.C ((m : ℝ) * ε) + MvPolynomial.C δ +
              P.lagrangePoly lam mu + MvPolynomial.C r
          = -MvPolynomial.C γ - MvPolynomial.C ((m : ℝ) * ε) +
              MvPolynomial.C δ + MvPolynomial.C r := by abel
        _ = MvPolynomial.C (-γ - (m : ℝ) * ε + δ + r) := hC_alg
        _ = 0 := by rw [hzero, map_zero]
    · dsimp only [p]
      split_ifs with h
      · have hsimp : P.f i + (q i - P.f i - MvPolynomial.C ε + MvPolynomial.C δ) +
            MvPolynomial.C ε = q i + MvPolynomial.C δ := by abel
        rw [hsimp]
        exact (hq i).add (isNonnegOrthantQMod_C_of_nonneg k hδ.le)
      · have hsimp : P.f i + (q i - P.f i - MvPolynomial.C ε) + MvPolynomial.C ε = q i := by abel
        rw [hsimp]
        exact hq i
  · intro h
    rw [isSOSTight_iff, hopt]
    have hle : P.sosOptVal k ≤ (r : EReal) := hopt ▸ P.sosOptVal_le_optVal k
    have hge_eps : ∀ ε : ℝ, 0 < ε → ((r - (m : ℝ) * ε : ℝ) : EReal) ≤ P.sosOptVal k := by
      intro ε hε
      obtain ⟨p, lam, mu, hmu, hsum, hq⟩ := h ε hε
      refine le_sosOptVal_of_isSOSFeasible (lam := lam) (mu := mu)
        ⟨hmu, fun i ↦ P.f i + p i + MvPolynomial.C ε, hq, ?_⟩
      simp only [map_add, liftPoly_C, Finset.sum_add_distrib, ← objective_def, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast, ← map_mul]
      have hneg : ∑ i, liftPoly (P.Δ i) (p i) = -P.lagrangePoly lam mu - MvPolynomial.C r := by
        calc ∑ i, liftPoly (P.Δ i) (p i)
            = (∑ i, liftPoly (P.Δ i) (p i)) + P.lagrangePoly lam mu + MvPolynomial.C r -
                P.lagrangePoly lam mu - MvPolynomial.C r := by abel
          _ = -P.lagrangePoly lam mu - MvPolynomial.C r := by rw [hsum, zero_sub]
      rw [hneg]
      have hC_sub : (MvPolynomial.C (r - (m : ℝ) * ε) : MvPolynomial (Fin n) ℝ) =
          MvPolynomial.C r - MvPolynomial.C ((m : ℝ) * ε) :=
        map_sub MvPolynomial.C r ((m : ℝ) * ε)
      rw [hC_sub]
      abel
    cases hsos : P.sosOptVal k with
    | bot =>
      have h1 := hge_eps 1 zero_lt_one
      rw [hsos] at h1
      exact False.elim (not_le_of_gt (EReal.bot_lt_coe _) h1)
    | top =>
      rw [hsos] at hle
      exact absurd hle (by simp)
    | coe s =>
      rw [hsos] at hle
      have hsr : s ≤ r := EReal.coe_le_coe_iff.mp hle
      suffices hrs : r ≤ s from congrArg ((↑) : ℝ → EReal) (le_antisymm hsr hrs)
      by_contra hlt
      push Not at hlt
      let ε : ℝ := (r - s) / (2 * (m : ℝ))
      have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
      have hbound := hge_eps ε hε
      rw [hsos, EReal.coe_le_coe_iff] at hbound
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have heq : r - (m : ℝ) * ε = (r + s) / 2 := by
        dsimp [ε]
        field_simp [hm_ne]
        ring
      linarith

end TightnessChar

/-! ### 2. Rank-One Moment Tightness and Global Minimizer Extraction (Theorem 3.2) -/

section RankOneTightness

variable {n m m₁ m₂ : ℕ}

private lemma exists_add_boundedDegreeIndex_of_degree_le_aux {σ : Type*} {d : ℕ} :
    ∀ {k : ℕ} {γ : σ →₀ ℕ}, Finsupp.degree γ = k → k ≤ 2 * d →
      ∃ α β : BoundedDegreeIndex σ d, α.1 + β.1 = γ
  | 0, γ, hdeg, _ => by
    have hγ0 : γ = 0 := Finsupp.ext fun s ↦ by
      rw [Finsupp.zero_apply]
      by_contra hne
      have hle : γ s ≤ Finsupp.degree γ :=
        Finset.single_le_sum (f := fun j ↦ γ j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hne)
      omega
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, by simp [hγ0]⟩
  | k + 1, γ, hdeg, hle => by
    obtain ⟨s, hs⟩ : γ.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
      rw [h, map_zero] at hdeg
      omega
    have hpos : 0 < γ s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
    let γ' : σ →₀ ℕ := γ - Finsupp.single s (1 : ℕ)
    have hsplit : γ' + Finsupp.single s (1 : ℕ) = γ := by
      ext j
      simp only [γ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hj : s = j
      · subst hj; simp; omega
      · simp [hj]
    have hγ'_deg : Finsupp.degree γ' = k := by
      have hsum : Finsupp.degree γ' + Finsupp.degree (Finsupp.single s (1 : ℕ)) = k + 1 := by
        rw [← map_add, hsplit, hdeg]
      simp only [Finsupp.degree_single] at hsum
      omega
    have hk_le : k ≤ 2 * d := by omega
    obtain ⟨α', β', hαβ'⟩ := exists_add_boundedDegreeIndex_of_degree_le_aux hγ'_deg hk_le
    have hα'_deg : Finsupp.degree α'.1 ≤ d := α'.2
    have hβ'_deg : Finsupp.degree β'.1 ≤ d := β'.2
    have hsum_deg : Finsupp.degree α'.1 + Finsupp.degree β'.1 = k := by
      rw [← map_add, hαβ', hγ'_deg]
    by_cases hα_lt : Finsupp.degree α'.1 < d
    · have hα_deg : Finsupp.degree (α'.1 + Finsupp.single s (1 : ℕ)) ≤ d := by
        rw [map_add, Finsupp.degree_single]; omega
      exact ⟨⟨α'.1 + Finsupp.single s (1 : ℕ), hα_deg⟩, β',
        by rw [add_right_comm, hαβ', hsplit]⟩
    · have hβ_deg : Finsupp.degree (β'.1 + Finsupp.single s (1 : ℕ)) ≤ d := by
        rw [map_add, Finsupp.degree_single]; omega
      exact ⟨α', ⟨β'.1 + Finsupp.single s (1 : ℕ), hβ_deg⟩,
        by rw [← add_assoc, hαβ', hsplit]⟩

private lemma exists_add_boundedDegreeIndex_of_degree_le {σ : Type*} {d : ℕ}
    {γ : σ →₀ ℕ} (hγ : γ.degree ≤ 2 * d) :
    ∃ α β : BoundedDegreeIndex σ d, α.1 + β.1 = γ :=
  exists_add_boundedDegreeIndex_of_degree_le_aux rfl hγ

private lemma subRiesz_eq_eval_of_rank_le_one {P : SparseCopositiveProblem n m m₁ m₂}
    {k : ℕ} (hk : 1 ≤ k) (hk₀ : P.initOrder ≤ k) {yStar : SparseTms P.Δ k}
    (hyStar : P.IsMomentFeasible k yStar)
    (hrank : ∀ i, (momentMat (truncTms P.initOrder hk₀ yStar) i).rank ≤ 1)
    (i : Fin m) {p : MvPolynomial (P.Δ i) ℝ} (hp : p.totalDegree ≤ 2 * P.initOrder) :
    subRiesz yStar i p = eval (restrictVec (P.Δ i) (projVec P.Δ yStar)) p := by
  rcases Nat.eq_zero_or_pos P.initOrder with hk₀_zero | hk₀_pos
  · have hp0 : p.totalDegree = 0 := by omega
    have hpc : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0
    rw [hpc, C_eq_smul_one, map_smul, subRiesz_one, hyStar.2.2.2.2, smul_eq_mul, mul_one,
      ← C_eq_smul_one, eval_C]
  · have hy_trunc := hyStar.truncTms hk₀_pos hk₀
    have hmat_eq : momentMatrix P.initOrder (subRiesz yStar i) =
        momentMat (truncTms P.initOrder hk₀ yStar) i :=
      (momentMat_truncTms hk₀ yStar i).symm
    have hpsd : (momentMatrix P.initOrder (subRiesz yStar i)).PosSemidef := by
      rw [hmat_eq]; exact hy_trunc.2.2.1 i
    have h00 : momentMatrix P.initOrder (subRiesz yStar i) ⟨0, by simp⟩ ⟨0, by simp⟩ = 1 := by
      simp [momentMatrix_apply, subRiesz_one, hyStar.2.2.2.2]
    have hrank' : (momentMatrix P.initOrder (subRiesz yStar i)).rank ≤ 1 := by
      rw [hmat_eq]; exact hrank i
    have hpt := eq_pointEvalMatrix_firstMoment_of_rank_le_one hk₀_pos hpsd h00 hrank'
    have hfirst : (fun j : P.Δ i ↦ subRiesz yStar i (X j)) =
        restrictVec (P.Δ i) (projVec P.Δ yStar) :=
      funext fun j ↦ (projVec_eq_subRiesz_X hk yStar j.2).symm
    rw [hfirst] at hpt
    conv_lhs => rw [p.as_sum, map_sum]
    conv_rhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hmon_eq : monomial γ (p.coeff γ) = p.coeff γ • monomial γ (1 : ℝ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hmon_eq, map_smul, smul_eq_mul, smul_eq_C_mul, map_mul, eval_C]
    congr 1
    obtain ⟨α, β, hαβ⟩ :=
      exists_add_boundedDegreeIndex_of_degree_le ((le_totalDegree hγ).trans hp)
    have hentry := congrFun (congrFun hpt α) β
    simp only [momentMatrix_apply, pointEvalMatrix_apply, hαβ] at hentry
    exact hentry

/-- **Theorem 3.2 (Rank-At-Most-One Form)** (`\label{thm:rank1_tight}`): if `yStar` is a
minimizer of the order-`k` sparse moment relaxation (`1 ≤ k`, `P.initOrder ≤ k`,
`IsCliqueCover P.Δ`, and `∀ i, (P.f i).totalDegree ≤ 2 * P.initOrder`) whose order-`k₀`
truncated clique moment matrices all satisfy `rank ≤ 1`, then `P.IsMomentTight k` holds and
`projVec P.Δ yStar` is a global minimizer of `P`. -/
theorem isMomentTight_and_isMinimizer_of_rank_le_one
    {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ} (hk : 1 ≤ k) (hk₀ : P.initOrder ≤ k)
    (hΔ : IsCliqueCover P.Δ) (hfdeg : ∀ i, (P.f i).totalDegree ≤ 2 * P.initOrder)
    {yStar : SparseTms P.Δ k} (hyStar : P.IsMomentMinimizer k yStar)
    (hrank : ∀ i, (momentMat (truncTms P.initOrder hk₀ yStar) i).rank ≤ 1) :
    P.IsMomentTight k ∧ P.IsMinimizer (projVec P.Δ yStar) := by
  let xStar : Fin n → ℝ := projVec P.Δ yStar
  have hxStar_feas : xStar ∈ P.feasibleSet :=
    ⟨hyStar.1.1, hyStar.1.2.1, projVec_nonneg_of_posSemidef hk hΔ hyStar.1.2.2.2.1⟩
  have heval_eq : P.evalTms yStar = eval xStar P.objective := by
    rw [evalTms_def, eval_objective]
    exact Finset.sum_congr rfl fun i _ ↦
      subRiesz_eq_eval_of_rank_le_one hk hk₀ hyStar.1 hrank i (hfdeg i)
  have hmom_le : P.momentOptVal k ≤ P.optVal := momentOptVal_le_optVal hk hΔ hk₀
  have hopt_le : P.optVal ≤ P.momentOptVal k := by
    rw [hyStar.momentOptVal_eq, heval_eq]
    exact optVal_le_of_mem hxStar_feas
  have hmom_tight : P.IsMomentTight k := le_antisymm hmom_le hopt_le
  have hopt_eq : P.optVal = ((eval xStar P.objective : ℝ) : EReal) := by
    rw [← hmom_tight, hyStar.momentOptVal_eq, heval_eq]
  refine ⟨hmom_tight, hxStar_feas, fun z hz ↦ ?_⟩
  have hle : ((eval xStar P.objective : ℝ) : EReal) ≤ ((eval z P.objective : ℝ) : EReal) :=
    hopt_eq ▸ optVal_le_of_mem hz
  exact EReal.coe_le_coe_iff.mp hle

/-- **Theorem 3.2** (`\label{thm:rank1_tight}`): if `yStar` is a minimizer of the order-`k`
sparse moment relaxation (`1 ≤ k`, `P.initOrder ≤ k`, `IsCliqueCover P.Δ`, and
`∀ i, (P.f i).totalDegree ≤ 2 * P.initOrder`) whose order-`k₀` truncated clique moment matrices
all satisfy `rank = 1`, then `P.IsMomentTight k` holds and `projVec P.Δ yStar` is a global
minimizer of `P`. -/
theorem isMomentTight_and_isMinimizer_of_rank_eq_one
    {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ} (hk : 1 ≤ k) (hk₀ : P.initOrder ≤ k)
    (hΔ : IsCliqueCover P.Δ) (hfdeg : ∀ i, (P.f i).totalDegree ≤ 2 * P.initOrder)
    {yStar : SparseTms P.Δ k} (hyStar : P.IsMomentMinimizer k yStar)
    (hrank : ∀ i, (momentMat (truncTms P.initOrder hk₀ yStar) i).rank = 1) :
    P.IsMomentTight k ∧ P.IsMinimizer (projVec P.Δ yStar) :=
  isMomentTight_and_isMinimizer_of_rank_le_one hk hk₀ hΔ hfdeg hyStar fun i ↦ (hrank i).le

end RankOneTightness

end SparseCopositiveProblem

/-! ### 3. Illustrative Three-Clique Quartic Problem (Example 3.3) -/

section Example33

/-- The three-clique cover `Δ₁ = {0, 1}`, `Δ₂ = {1, 2}`, `Δ₃ = {0, 2}` of `Fin 3` in
Example 3.3 (`SpaCop_arXiv_1st.tex:693-736`). -/
def example33Delta : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}

/-- Definitional formula for `Papers.«arxiv-2604.00180».example33Delta`. -/
theorem example33Delta_def : example33Delta = fun
    | (0 : Fin 3) => ({0, 1} : Finset (Fin 3))
    | 1 => {1, 2}
    | 2 => {0, 2} := by
  funext i; fin_cases i <;> rfl

/-- `example33Delta` is a clique cover of `Fin 3`. -/
theorem example33_isCliqueCover : IsCliqueCover example33Delta := by
  intro j; fin_cases j
  · exact ⟨0, by simp [example33Delta]⟩
  · exact ⟨0, by simp [example33Delta]⟩
  · exact ⟨1, by simp [example33Delta]⟩

/-- The three quartic clique objective polynomials `f₁, f₂, f₃` of Example 3.3. -/
noncomputable def example33F : (i : Fin 3) → MvPolynomial (example33Delta i) ℝ
  | 0 =>
      let x₁ : MvPolynomial (example33Delta 0) ℝ := X ⟨0, by simp [example33Delta]⟩
      let x₂ : MvPolynomial (example33Delta 0) ℝ := X ⟨1, by simp [example33Delta]⟩
      x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 - 2 * x₁ ^ 2 * x₂ - 2 * x₁ * x₂ + x₂ ^ 2 + x₁
  | 1 =>
      let x₂ : MvPolynomial (example33Delta 1) ℝ := X ⟨1, by simp [example33Delta]⟩
      let x₃ : MvPolynomial (example33Delta 1) ℝ := X ⟨2, by simp [example33Delta]⟩
      x₂ ^ 4 + x₂ ^ 2 * x₃ ^ 2 - 2 * x₂ ^ 2 * x₃ - 2 * x₂ * x₃ + x₃ ^ 2 + 3 * x₂
  | 2 =>
      let x₁ : MvPolynomial (example33Delta 2) ℝ := X ⟨0, by simp [example33Delta]⟩
      let x₃ : MvPolynomial (example33Delta 2) ℝ := X ⟨2, by simp [example33Delta]⟩
      x₃ ^ 4 + x₁ ^ 2 * x₃ ^ 2 - 2 * x₁ * x₃ ^ 2 - 2 * x₁ * x₃ + x₁ ^ 2 + 3 * x₃

/-- The sparse copositive polynomial optimization problem of Example 3.3
(`SpaCop_arXiv_1st.tex:693-736`). -/
noncomputable def example33Problem : SparseCopositiveProblem 3 3 2 0 where
  Δ := example33Delta
  f := example33F
  A := !![1, 1, 1; 2, 1, 1]
  b := ![3, 4]
  C := 0
  d := 0

/-- Definitional formula for `Papers.«arxiv-2604.00180».example33Problem`. -/
theorem example33Problem_def :
    example33Problem =
      { Δ := example33Delta, f := example33F, A := !![1, 1, 1; 2, 1, 1],
        b := ![3, 4], C := 0, d := 0 } := rfl

private lemma totalDegree_add_le_const {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (totalDegree_add p q).trans (max_le hp hq)

private lemma totalDegree_sub_le_const {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d := by
  rw [sub_eq_add_neg, show -q = (-1 : ℝ) • q by simp]
  exact (totalDegree_add p ((-1 : ℝ) • q)).trans
    (max_le hp ((totalDegree_smul_le (-1 : ℝ) q).trans hq))

private lemma totalDegree_mul_le_const {σ : Type*} {p q : MvPolynomial σ ℝ} {d₁ d₂ d : ℕ}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) (h : d₁ + d₂ ≤ d) :
    (p * q).totalDegree ≤ d :=
  (totalDegree_mul p q).trans (by omega)

private lemma totalDegree_X_pow_le_const {σ : Type*} (u : σ) (k d : ℕ) (hk : k ≤ d) :
    ((X u : MvPolynomial σ ℝ) ^ k).totalDegree ≤ d :=
  (totalDegree_pow _ k).trans (by simp [totalDegree_X, hk])

private lemma totalDegree_ofNat_le_const {σ : Type*} (m d : ℕ) [m.AtLeastTwo] :
    (OfNat.ofNat m : MvPolynomial σ ℝ).totalDegree ≤ d := by
  change (MvPolynomial.C (OfNat.ofNat m : ℝ)).totalDegree ≤ d
  simp

private lemma totalDegree_quartic_block {σ : Type*} (u v : σ) (c : ℕ) [c.AtLeastTwo] :
    ((X u : MvPolynomial σ ℝ) ^ 4 + (X u) ^ 2 * (X v) ^ 2 -
      2 * (X u) ^ 2 * (X v) - 2 * (X u) * (X v) + (X v) ^ 2 +
      OfNat.ofNat c * (X u)).totalDegree ≤ 4 := by
  have hu1 : (X u : MvPolynomial σ ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  have hv1 : (X v : MvPolynomial σ ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  have hu2 : ((X u : MvPolynomial σ ℝ) ^ 2).totalDegree ≤ 2 :=
    totalDegree_X_pow_le_const u 2 2 le_rfl
  have hv2 : ((X v : MvPolynomial σ ℝ) ^ 2).totalDegree ≤ 2 :=
    totalDegree_X_pow_le_const v 2 2 le_rfl
  have hu4 : ((X u : MvPolynomial σ ℝ) ^ 4).totalDegree ≤ 4 :=
    totalDegree_X_pow_le_const u 4 4 le_rfl
  have hc0 : (OfNat.ofNat c : MvPolynomial σ ℝ).totalDegree ≤ 0 := totalDegree_ofNat_le_const c 0
  have h20 : (2 : MvPolynomial σ ℝ).totalDegree ≤ 0 := totalDegree_ofNat_le_const 2 0
  refine totalDegree_add_le_const (totalDegree_add_le_const
    (totalDegree_sub_le_const (totalDegree_sub_le_const (totalDegree_add_le_const hu4
      ((totalDegree_mul _ _).trans (Nat.add_le_add hu2 hv2)))
      ((totalDegree_mul _ _).trans (by
        have h := (totalDegree_mul _ _).trans (Nat.add_le_add h20 hu2)
        have h' := Nat.add_le_add h hv1; omega)))
      ((totalDegree_mul _ _).trans (by
        have h := (totalDegree_mul _ _).trans (Nat.add_le_add h20 hu1)
        have h' := Nat.add_le_add h hv1; omega)))
    (hv2.trans (by omega)))
    ((totalDegree_mul _ _).trans (by have h := Nat.add_le_add hc0 hu1; omega))

private lemma totalDegree_quartic_block_swapped {σ : Type*} (u v : σ) (c : ℕ) [c.AtLeastTwo] :
    ((X u : MvPolynomial σ ℝ) ^ 4 + (X v) ^ 2 * (X u) ^ 2 -
      2 * (X v) * (X u) ^ 2 - 2 * (X v) * (X u) + (X v) ^ 2 +
      OfNat.ofNat c * (X u)).totalDegree ≤ 4 := by
  have hu1 : (X u : MvPolynomial σ ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  have hv1 : (X v : MvPolynomial σ ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  have hu2 : ((X u : MvPolynomial σ ℝ) ^ 2).totalDegree ≤ 2 :=
    totalDegree_X_pow_le_const u 2 2 le_rfl
  have hv2 : ((X v : MvPolynomial σ ℝ) ^ 2).totalDegree ≤ 2 :=
    totalDegree_X_pow_le_const v 2 2 le_rfl
  have hu4 : ((X u : MvPolynomial σ ℝ) ^ 4).totalDegree ≤ 4 :=
    totalDegree_X_pow_le_const u 4 4 le_rfl
  have hc0 : (OfNat.ofNat c : MvPolynomial σ ℝ).totalDegree ≤ 0 := totalDegree_ofNat_le_const c 0
  have h20 : (2 : MvPolynomial σ ℝ).totalDegree ≤ 0 := totalDegree_ofNat_le_const 2 0
  refine totalDegree_add_le_const (totalDegree_add_le_const
    (totalDegree_sub_le_const (totalDegree_sub_le_const (totalDegree_add_le_const hu4
      ((totalDegree_mul _ _).trans (Nat.add_le_add hv2 hu2)))
      ((totalDegree_mul _ _).trans (by
        have h := (totalDegree_mul _ _).trans (Nat.add_le_add h20 hv1)
        have h' := Nat.add_le_add h hu2; omega)))
      ((totalDegree_mul _ _).trans (by
        have h := (totalDegree_mul _ _).trans (Nat.add_le_add h20 hv1)
        have h' := Nat.add_le_add h hu1; omega)))
    (hv2.trans (by omega)))
    ((totalDegree_mul _ _).trans (by have h := Nat.add_le_add hc0 hu1; omega))

private lemma example33_f_totalDegree_le (i : Fin 3) :
    (example33Problem.f i).totalDegree ≤ 4 := by
  change (example33F i).totalDegree ≤ 4
  rw [← liftPoly_totalDegree]
  fin_cases i
  · dsimp only [example33F]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, liftPoly_X]
    have hu1 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
    have hv1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
    have hu2 : ((X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 2).totalDegree ≤ 2 :=
      totalDegree_X_pow_le_const 0 2 2 le_rfl
    have hv2 : ((X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 2).totalDegree ≤ 2 :=
      totalDegree_X_pow_le_const 1 2 2 le_rfl
    have hu4 : ((X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 4).totalDegree ≤ 4 :=
      totalDegree_X_pow_le_const 0 4 4 le_rfl
    have h20 : (2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 0 := totalDegree_ofNat_le_const 2 0
    refine totalDegree_add_le_const (totalDegree_add_le_const
      (totalDegree_sub_le_const (totalDegree_sub_le_const (totalDegree_add_le_const hu4
        ((totalDegree_mul _ _).trans (Nat.add_le_add hu2 hv2)))
        ((totalDegree_mul _ _).trans (by
          have h := (totalDegree_mul _ _).trans (Nat.add_le_add h20 hu2)
          have h' := Nat.add_le_add h hv1; omega)))
        ((totalDegree_mul _ _).trans (by
          have h := (totalDegree_mul _ _).trans (Nat.add_le_add h20 hu1)
          have h' := Nat.add_le_add h hv1; omega)))
      (hv2.trans (by omega)))
      (hu1.trans (by omega))
  · dsimp only [example33F]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, liftPoly_X]
    exact totalDegree_quartic_block (1 : Fin 3) 2 3
  · dsimp only [example33F]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, liftPoly_X]
    exact totalDegree_quartic_block_swapped (2 : Fin 3) 0 3

private lemma coeff_monomial_eq_zero_of_ne {s α : Fin 3 →₀ ℕ} (c : ℝ) (h : s ≠ α) :
    (monomial s c).coeff α = 0 := by
  rw [coeff_monomial, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

/-- The initial relaxation order of `example33Problem` equals `2`. -/
theorem example33_initOrder : example33Problem.initOrder = 2 := by
  have hle : example33Problem.objective.totalDegree ≤ 4 := by
    rw [SparseCopositiveProblem.objective_def]
    exact totalDegree_finsetSum_le fun i _ ↦ by
      rw [liftPoly_totalDegree]
      exact example33_f_totalDegree_le i
  have hge : 4 ≤ example33Problem.objective.totalDegree := by
    let α₀ : Fin 3 →₀ ℕ := Finsupp.single 0 4
    have hcoeff : example33Problem.objective.coeff α₀ = 1 := by
      rw [SparseCopositiveProblem.objective_def, Fin.sum_univ_three]
      change (liftPoly (example33Delta 0) (example33F 0) +
        liftPoly (example33Delta 1) (example33F 1) +
        liftPoly (example33Delta 2) (example33F 2)).coeff α₀ = 1
      dsimp only [example33F]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, liftPoly_X]
      have hsub : ∀ p q : MvPolynomial (Fin 3) ℝ, (p - q).coeff α₀ = p.coeff α₀ - q.coeff α₀ :=
        fun _ _ ↦ rfl
      have hadd : ∀ p q : MvPolynomial (Fin 3) ℝ, (p + q).coeff α₀ = p.coeff α₀ + q.coeff α₀ :=
        fun _ _ ↦ rfl
      simp only [hadd, hsub]
      have hX_mon : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single i 1) 1 :=
        fun _ ↦ rfl
      have h2_mon : (2 : MvPolynomial (Fin 3) ℝ) = monomial 0 2 := map_ofNat MvPolynomial.C 2
      have h3_mon : (3 : MvPolynomial (Fin 3) ℝ) = monomial 0 3 := map_ofNat MvPolynomial.C 3
      simp only [hX_mon, h2_mon, h3_mon, monomial_pow, monomial_mul_monomial, one_pow, mul_one]
      have hsame : (monomial (4 • Finsupp.single (0 : Fin 3) 1) (1 : ℝ)).coeff α₀ = 1 := by
        have heq : 4 • Finsupp.single (0 : Fin 3) 1 = α₀ := by
          ext j; fin_cases j <;> simp [α₀]
        rw [heq, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hne_0 : ∀ (s : Fin 3 →₀ ℕ) (c : ℝ), s 0 ≠ 4 → (monomial s c).coeff α₀ = 0 :=
        fun s c hs ↦ coeff_monomial_eq_zero_of_ne c fun h ↦ hs (by rw [h]; simp [α₀])
      rw [hsame]
      repeat rw [hne_0 _ _ (by simp)]
      norm_num
    have hmem : α₀ ∈ example33Problem.objective.support :=
      mem_support_iff.mpr (by rw [hcoeff]; norm_num)
    have hdeg_le : α₀.degree ≤ example33Problem.objective.totalDegree := le_totalDegree hmem
    have hα₀_deg : α₀.degree = 4 := Finsupp.degree_single 0 4
    omega
  rw [SparseCopositiveProblem.initOrder_def, polyHalfDegree_def]
  omega

private noncomputable def example33SOSBlock : (i : Fin 3) → MvPolynomial (example33Delta i) ℝ
  | 0 =>
      let x₁ : MvPolynomial (example33Delta 0) ℝ := X ⟨0, by simp [example33Delta]⟩
      let x₂ : MvPolynomial (example33Delta 0) ℝ := X ⟨1, by simp [example33Delta]⟩
      (x₁ ^ 2 - x₂) ^ 2 + (x₁ * x₂ - 1) ^ 2
  | 1 =>
      let x₂ : MvPolynomial (example33Delta 1) ℝ := X ⟨1, by simp [example33Delta]⟩
      let x₃ : MvPolynomial (example33Delta 1) ℝ := X ⟨2, by simp [example33Delta]⟩
      (x₂ ^ 2 - x₃) ^ 2 + (x₂ * x₃ - 1) ^ 2
  | 2 =>
      let x₁ : MvPolynomial (example33Delta 2) ℝ := X ⟨0, by simp [example33Delta]⟩
      let x₃ : MvPolynomial (example33Delta 2) ℝ := X ⟨2, by simp [example33Delta]⟩
      (x₃ ^ 2 - x₁) ^ 2 + (x₁ * x₃ - 1) ^ 2

private lemma example33SOSBlock_mem_qmod (i : Fin 3) :
    IsNonnegOrthantQMod 2 (example33SOSBlock i) := by
  have hdeg1 : ∀ {σ : Type} (u v : σ),
      ((X u : MvPolynomial σ ℝ) ^ 2 - X v).totalDegree ≤ 2 := fun u v ↦
    totalDegree_sub_le_const
      (totalDegree_X_pow_le_const u 2 2 le_rfl)
      (by simp [totalDegree_X])
  have hdeg2 : ∀ {σ : Type} (u v : σ),
      ((X u : MvPolynomial σ ℝ) * X v - 1).totalDegree ≤ 2 := fun u v ↦
    totalDegree_sub_le_const
      (totalDegree_mul_le_const (d₁ := 1) (d₂ := 1)
        (by simp [totalDegree_X]) (by simp [totalDegree_X]) (by omega))
      (by simp)
  fin_cases i
  · change IsNonnegOrthantQMod 2 (example33SOSBlock 0)
    dsimp only [example33SOSBlock]
    let a : MvPolynomial (example33Delta 0) ℝ :=
      X ⟨0, by simp [example33Delta]⟩ ^ 2 - X ⟨1, by simp [example33Delta]⟩
    let b : MvPolynomial (example33Delta 0) ℝ :=
      X ⟨0, by simp [example33Delta]⟩ * X ⟨1, by simp [example33Delta]⟩ - 1
    refine isNonnegOrthantQMod_of_isBoundedDegreeSOS
      ⟨2, ![a, b], fun j ↦ ?_,
        by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl⟩
    fin_cases j
    · exact hdeg1 _ _
    · exact hdeg2 _ _
  · change IsNonnegOrthantQMod 2 (example33SOSBlock 1)
    dsimp only [example33SOSBlock]
    let a : MvPolynomial (example33Delta 1) ℝ :=
      X ⟨1, by simp [example33Delta]⟩ ^ 2 - X ⟨2, by simp [example33Delta]⟩
    let b : MvPolynomial (example33Delta 1) ℝ :=
      X ⟨1, by simp [example33Delta]⟩ * X ⟨2, by simp [example33Delta]⟩ - 1
    refine isNonnegOrthantQMod_of_isBoundedDegreeSOS
      ⟨2, ![a, b], fun j ↦ ?_,
        by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl⟩
    fin_cases j
    · exact hdeg1 _ _
    · exact hdeg2 _ _
  · change IsNonnegOrthantQMod 2 (example33SOSBlock 2)
    dsimp only [example33SOSBlock]
    let a : MvPolynomial (example33Delta 2) ℝ :=
      X ⟨2, by simp [example33Delta]⟩ ^ 2 - X ⟨0, by simp [example33Delta]⟩
    let b : MvPolynomial (example33Delta 2) ℝ :=
      X ⟨0, by simp [example33Delta]⟩ * X ⟨2, by simp [example33Delta]⟩ - 1
    refine isNonnegOrthantQMod_of_isBoundedDegreeSOS
      ⟨2, ![a, b], fun j ↦ ?_,
        by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl⟩
    fin_cases j
    · exact hdeg1 _ _
    · exact hdeg2 _ _

/-- **Example 3.3 SOS Feasibility**: `γ = 4` and `λ = (5, -2)` are feasible for the order-`2`
sparse SOS relaxation of `example33Problem`. -/
theorem example33_sos_feasible : example33Problem.IsSOSFeasible 2 4 ![5, -2] 0 := by
  refine ⟨fun r ↦ r.elim0, example33SOSBlock, example33SOSBlock_mem_qmod, ?_⟩
  rw [SparseCopositiveProblem.objective_def, SparseCopositiveProblem.lagrangePoly_def]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_zero, add_zero]
  have hA00 : (!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 0 0 = 1 := rfl
  have hA01 : (!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 0 1 = 1 := rfl
  have hA02 : (!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 0 2 = 1 := rfl
  have hA10 : (!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 1 0 = 2 := rfl
  have hA11 : (!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 1 1 = 1 := rfl
  have hA12 : (!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 1 2 = 1 := rfl
  have hb0 : (![3, 4] : Fin 2 → ℝ) 0 = 3 := rfl
  have hb1 : (![3, 4] : Fin 2 → ℝ) 1 = 4 := rfl
  have hl0 : (![5, -2] : Fin 2 → ℝ) 0 = 5 := rfl
  have hl1 : (![5, -2] : Fin 2 → ℝ) 1 = -2 := rfl
  change (liftPoly (example33Delta 0) (example33F 0) +
      liftPoly (example33Delta 1) (example33F 1) +
      liftPoly (example33Delta 2) (example33F 2)) -
      (MvPolynomial.C ((![5, -2] : Fin 2 → ℝ) 0) *
        (MvPolynomial.C ((!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 0 0) * X 0 +
          MvPolynomial.C ((!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 0 1) * X 1 +
          MvPolynomial.C ((!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 0 2) * X 2 -
          MvPolynomial.C ((![3, 4] : Fin 2 → ℝ) 0)) +
       MvPolynomial.C ((![5, -2] : Fin 2 → ℝ) 1) *
        (MvPolynomial.C ((!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 1 0) * X 0 +
          MvPolynomial.C ((!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 1 1) * X 1 +
          MvPolynomial.C ((!![1, 1, 1; 2, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) 1 2) * X 2 -
          MvPolynomial.C ((![3, 4] : Fin 2 → ℝ) 1))) - MvPolynomial.C 4 =
    liftPoly (example33Delta 0) (example33SOSBlock 0) +
      liftPoly (example33Delta 1) (example33SOSBlock 1) +
      liftPoly (example33Delta 2) (example33SOSBlock 2)
  rw [hA00, hA01, hA02, hA10, hA11, hA12, hb0, hb1, hl0, hl1]
  dsimp only [example33F, example33SOSBlock]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, liftPoly_X]
  ring

/-- **Example 3.3 Tightness and Global Minimizer** (`SpaCop_arXiv_1st.tex:693-736`):
for `example33Problem`, `![1, 1, 1]` is a global minimizer with optimal value `4`, both the
order-`2` sparse SOS and sparse moment relaxations are tight, and
`yStar = pointEvalSparseTms example33Problem.Δ 2 ![1, 1, 1]` is a moment minimizer with
rank-one order-`2` clique moment matrices and `projVec _ yStar = ![1, 1, 1]`. -/
theorem example33_isMinimizer_and_tight :
    example33Problem.IsMinimizer ![1, 1, 1] ∧
    example33Problem.optVal = (4 : EReal) ∧
    example33Problem.IsSOSTight 2 ∧
    example33Problem.IsMomentTight 2 ∧
    example33Problem.IsHierarchyTight ∧
    let yStar := pointEvalSparseTms example33Problem.Δ 2 ![1, 1, 1]
    example33Problem.IsMomentMinimizer 2 yStar ∧
    projVec example33Problem.Δ yStar = ![1, 1, 1] ∧
    ∀ i, (momentMat (truncTms 2 le_rfl yStar) i).rank = 1 := by
  have hx_feas : (![1, 1, 1] : Fin 3 → ℝ) ∈ example33Problem.feasibleSet := by
    refine ⟨?_, fun r ↦ r.elim0, fun j ↦ ?_⟩
    · ext r; fin_cases r
      · change (!![1, 1, 1; 2, 1, 1] *ᵥ (![1, 1, 1] : Fin 3 → ℝ)) 0 = (![3, 4] : Fin 2 → ℝ) 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
      · change (!![1, 1, 1; 2, 1, 1] *ᵥ (![1, 1, 1] : Fin 3 → ℝ)) 1 = (![3, 4] : Fin 2 → ℝ) 1
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    · fin_cases j <;> norm_num
  have heval : eval ![1, 1, 1] example33Problem.objective = 4 := by
    rw [SparseCopositiveProblem.eval_objective, Fin.sum_univ_three]
    change eval (restrictVec (example33Delta 0) ![1, 1, 1]) (example33F 0) +
      eval (restrictVec (example33Delta 1) ![1, 1, 1]) (example33F 1) +
      eval (restrictVec (example33Delta 2) ![1, 1, 1]) (example33F 2) = 4
    dsimp only [example33F]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, restrictVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  let yStar := pointEvalSparseTms example33Problem.Δ 2 ![1, 1, 1]
  have hy_feas : example33Problem.IsMomentFeasible 2 yStar :=
    pointEvalSparseTms_isMomentFeasible (by omega) example33_isCliqueCover hx_feas
  have hk₀ : example33Problem.initOrder ≤ 2 := by rw [example33_initOrder]
  have hy_eval : example33Problem.evalTms yStar = 4 := by
    rw [evalTms_pointEvalSparseTms example33Problem hk₀, heval]
  have hsos_le : ((4 : ℝ) : EReal) ≤ example33Problem.sosOptVal 2 :=
    SparseCopositiveProblem.le_sosOptVal_of_isSOSFeasible example33_sos_feasible
  have hwd : example33Problem.sosOptVal 2 ≤ example33Problem.momentOptVal 2 :=
    sosOptVal_le_momentOptVal (by omega) example33_isCliqueCover
  have hmom_le : example33Problem.momentOptVal 2 ≤ example33Problem.optVal :=
    momentOptVal_le_optVal (by omega) example33_isCliqueCover hk₀
  have hopt_le : example33Problem.optVal ≤ ((4 : ℝ) : EReal) := by
    simpa only [heval] using optVal_le_of_mem hx_feas
  have hopt_eq : example33Problem.optVal = ((4 : ℝ) : EReal) :=
    le_antisymm hopt_le (hsos_le.trans (hwd.trans hmom_le))
  have hsos_eq : example33Problem.sosOptVal 2 = ((4 : ℝ) : EReal) :=
    le_antisymm ((hwd.trans hmom_le).trans hopt_le) hsos_le
  have hmom_eq : example33Problem.momentOptVal 2 = ((4 : ℝ) : EReal) :=
    le_antisymm (hmom_le.trans hopt_le) (hsos_le.trans hwd)
  have hmin : example33Problem.IsMinimizer ![1, 1, 1] := by
    refine ⟨hx_feas, fun z hz ↦ ?_⟩
    have hle : ((4 : ℝ) : EReal) ≤ ((eval z example33Problem.objective : ℝ) : EReal) :=
      hopt_eq ▸ optVal_le_of_mem hz
    rw [heval]
    exact EReal.coe_le_coe_iff.mp hle
  have hymom_min : example33Problem.IsMomentMinimizer 2 yStar := by
    refine ⟨hy_feas, fun z hz ↦ ?_⟩
    have hle : ((4 : ℝ) : EReal) ≤ ((example33Problem.evalTms z : ℝ) : EReal) :=
      hmom_eq ▸ SparseCopositiveProblem.momentOptVal_le_of_isMomentFeasible hz
    rw [hy_eval]
    exact EReal.coe_le_coe_iff.mp hle
  have hrank : ∀ i, (momentMat (truncTms 2 le_rfl yStar) i).rank = 1 := by
    intro i
    have hmat : momentMat (truncTms 2 le_rfl yStar) i =
        pointEvalMatrix 2 (restrictVec (example33Problem.Δ i) ![1, 1, 1]) := by
      ext α β
      rw [truncTms_pointEvalSparseTms, momentMat_apply, pointEvalMatrix_apply]
      have hdeg : (α.1 + β.1).degree ≤ 2 * 2 := by
        rw [map_add]; have := α.2; have := β.2; omega
      exact subRiesz_pointEvalSparseTms ![1, 1, 1] i
        ((totalDegree_monomial_le _ _).trans hdeg)
    rw [hmat, rank_pointEvalMatrix]
  exact ⟨hmin, hopt_eq, hsos_eq.trans hopt_eq.symm, hmom_eq.trans hopt_eq.symm,
    ⟨2, by omega, hk₀, hsos_eq.trans hopt_eq.symm, hmom_eq.trans hopt_eq.symm⟩,
    hymom_min, projVec_pointEvalSparseTms (by omega) example33_isCliqueCover ![1, 1, 1], hrank⟩

end Example33

end Papers.arxiv_2604_00180

end
