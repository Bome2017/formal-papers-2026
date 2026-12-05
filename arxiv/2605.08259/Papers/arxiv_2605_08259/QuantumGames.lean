module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pete Rigas, "Multiplayer parallel
   repetition without dependency-breaking and anchoring variables: monotonic, concave
   amplification", arXiv:2605.08259 (v1), https://arxiv.org/abs/2605.08259. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08259.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sound Concave Amplification Properties, Game Values, and Anchored Optimal Value

Establishes the mathematically valid properties in Section 1 of `arXiv:2605.08259v1`:
1. Monotonicity and concavity of `multConcave` ($\Psi_{\mathrm{Mult}}$) and its diagonal
   restriction `diagMultConcave`, together with inverse identities for `diagMultConcaveInv`.
2. Nonnegativity, upper bound `≤ 1`, and deterministic/entangled strategy bounds for
   `quantumCondWinProb`, `quantumWinProb`, and `quantumOptimalValue`.
3. The two-player $\alpha$-anchored optimal value identity
   $\omega^*(G_\bot) = 1 - (1 - \alpha)^2 (1 - \omega^*(G))$ (`sn-article.tex`, L601).

## Main declarations

- `Papers.arxiv_2605_08259.monotoneOn_multConcave`,
  `Papers.arxiv_2605_08259.concaveOn_multConcave`,
  `Papers.arxiv_2605_08259.strictMonoOn_diagMultConcave`,
  `Papers.arxiv_2605_08259.concaveOn_diagMultConcave`,
  `Papers.arxiv_2605_08259.diagMultConcaveInv_diagMultConcave`,
  `Papers.arxiv_2605_08259.diagMultConcave_diagMultConcaveInv`: monotonicity, concavity, and
  inverse relations for $\Psi_{\mathrm{Mult}}$ and its diagonal restriction.
- `Papers.arxiv_2605_08259.quantumCondWinProb_mem_Icc`,
  `Papers.arxiv_2605_08259.quantumWinProb_mem_Icc`,
  `Papers.arxiv_2605_08259.quantumWinProb_le_quantumOptimalValue`,
  `Papers.arxiv_2605_08259.quantumOptimalValue_mem_Icc`,
  `Papers.arxiv_2605_08259.deterministicStrategy`: bounds on quantum winning probabilities and
  optimal game values.
- `Papers.arxiv_2605_08259.omega_anchoredGame_two_player`: exact two-player $\alpha$-anchored
  optimal value identity.

## Source correspondence

Corresponds to `sn-article.tex`:
- Section 1.1 (L334–340): `monotoneOn_multConcave`, `concaveOn_multConcave`,
  `strictMonoOn_diagMultConcave`, `concaveOn_diagMultConcave`.
- Section 1.4.2 (L601): `omega_anchoredGame_two_player`.

## Formalization Notes

None for the results proved in this file; false or misstated claims from Section 1.4.1 and
Section 2 are handled in `LanzenbergerMaurer.lean`, `Refutations.lean`, and
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08259

open scoped BigOperators ComplexOrder ENNReal Matrix.Norms.Frobenius InnerProductSpace MatrixOrder
open ProbabilityTheory

/-! ### 1. Monotonicity, concavity, and inverse of `Ψ_Mult` -/

section MultConcaveProperties

/-- For nonnegative weights `q`, `multConcave q` is monotone on `Set.univ` (hence on `[0, 1]^N`). -/
theorem monotoneOn_multConcave {N : ℕ} {q : Fin N → ℝ} (hq : ∀ i, 0 ≤ q i) :
    MonotoneOn (multConcave q) Set.univ := by
  intro x _ y _ hxy
  rw [multConcave_def, multConcave_def]
  refine sub_le_sub_left ?_ _
  refine Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
  rw [Real.exp_le_exp]
  nlinarith [hq i, hxy i]

/-- For every `q : Fin N → ℝ`, `multConcave q` is concave on `Set.univ` (hence on `[0, 1]^N`). -/
theorem concaveOn_multConcave {N : ℕ} (q : Fin N → ℝ) :
    ConcaveOn ℝ Set.univ (multConcave q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [multConcave_def, multConcave_def, multConcave_def]
  have hL : (∑ i : Fin N, -q i * (a • x + b • y) i) =
      a • (∑ i : Fin N, -q i * x i) + b • (∑ i : Fin N, -q i * y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hexp : Real.exp (∑ i : Fin N, -q i * (a • x + b • y) i) ≤
      a * Real.exp (∑ i : Fin N, -q i * x i) + b * Real.exp (∑ i : Fin N, -q i * y i) := by
    rw [hL]
    have hc := convexOn_exp.2 (Set.mem_univ (∑ i : Fin N, -q i * x i))
      (Set.mem_univ (∑ i : Fin N, -q i * y i)) ha hb hab
    simpa only [smul_eq_mul] using hc
  simp only [← Real.exp_sum]
  calc a • ((N : ℝ) - Real.exp (∑ i : Fin N, -q i * x i)) +
        b • ((N : ℝ) - Real.exp (∑ i : Fin N, -q i * y i))
      = (a + b) * (N : ℝ) - (a * Real.exp (∑ i : Fin N, -q i * x i) +
          b * Real.exp (∑ i : Fin N, -q i * y i)) := by
        simp only [smul_eq_mul]; ring
    _ = (N : ℝ) - (a * Real.exp (∑ i : Fin N, -q i * x i) +
          b * Real.exp (∑ i : Fin N, -q i * y i)) := by rw [hab, one_mul]
    _ ≤ (N : ℝ) - Real.exp (∑ i : Fin N, -q i * (a • x + b • y) i) := sub_le_sub_left hexp _

/-- When `0 < ∑ i, q i`, the diagonal restriction `diagMultConcave q` is strictly increasing on
`Set.univ`. -/
theorem strictMonoOn_diagMultConcave {N : ℕ} {q : Fin N → ℝ} (hq : 0 < ∑ i, q i) :
    StrictMonoOn (diagMultConcave q) Set.univ := by
  intro x _ y _ hxy
  rw [diagMultConcave_eq_sub_exp, diagMultConcave_eq_sub_exp]
  refine sub_lt_sub_left ?_ _
  rw [Real.exp_lt_exp]
  nlinarith

/-- For every `q : Fin N → ℝ`, `diagMultConcave q` is concave on `Set.univ`. -/
theorem concaveOn_diagMultConcave {N : ℕ} (q : Fin N → ℝ) :
    ConcaveOn ℝ Set.univ (diagMultConcave q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := (concaveOn_multConcave q).2 (Set.mem_univ (fun _ ↦ x)) (Set.mem_univ (fun _ ↦ y))
    ha hb hab
  simpa [diagMultConcave_def, multConcave_def, smul_eq_mul] using h

/-- Left-inverse identity `diagMultConcaveInv q (diagMultConcave q x) = x` when `∑ q ≠ 0`. -/
lemma diagMultConcaveInv_diagMultConcave {N : ℕ} {q : Fin N → ℝ} (hq : ∑ i, q i ≠ 0) (x : ℝ) :
    diagMultConcaveInv q (diagMultConcave q x) = x := by
  rw [diagMultConcaveInv_def, diagMultConcave_eq_sub_exp, sub_sub_cancel, Real.log_exp]
  field_simp [hq]

/-- Right-inverse identity `diagMultConcave q (diagMultConcaveInv q y) = y` for `y < N`. -/
lemma diagMultConcave_diagMultConcaveInv {N : ℕ} {q : Fin N → ℝ} (hq : ∑ i, q i ≠ 0) {y : ℝ}
    (hy : y < (N : ℝ)) :
    diagMultConcave q (diagMultConcaveInv q y) = y := by
  rw [diagMultConcave_eq_sub_exp, diagMultConcaveInv_def]
  have hmul : -(∑ i : Fin N, q i) * -(Real.log ((N : ℝ) - y) / ∑ i : Fin N, q i) =
      Real.log ((N : ℝ) - y) := by
    field_simp [hq]
  rw [hmul, Real.exp_log (sub_pos.mpr hy)]
  ring

end MultConcaveProperties

/-! ### 2. Quantum game probabilities and optimal values -/

section GameBounds

private lemma posSemidef_re_trace_mul_nonneg {m : Type*} [Fintype m] {A B : Matrix m m ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  have h : 0 ≤ RCLike.re ⟪A, B⟫_ℂ := hA.re_frobenius_inner_nonneg hB
  rwa [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hA.isHermitian.eq] at h

private lemma sum_piKronecker_povm_eq_one {N : ℕ} (G : MultiplayerGame N) (S : QuantumStrategy G)
    (q : ∀ i, G.Q i) :
    ∑ a : ∀ i, G.A i, Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) = 1 := by
  classical
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [Matrix.piKronecker_apply]
  rw [← Fintype.prod_sum fun i ai ↦ S.povm i (q i) ai (σ i) (τ i)]
  have h1 : (fun i ↦ ∑ ai : G.A i, S.povm i (q i) ai (σ i) (τ i)) =
      fun i ↦ (1 : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) (σ i) (τ i) := by
    funext i
    rw [← Matrix.sum_apply, (S.isPOVM i (q i)).2]
  rw [h1]
  have hpi := congr_fun₂ (Matrix.piKronecker_one (ι := Fin N) (R := ℂ)
    (α := fun i ↦ Fin (S.dim i))) σ τ
  simpa [Matrix.piKronecker_apply] using hpi

private lemma sum_re_trace_piKronecker_mul_rho {N : ℕ} (G : MultiplayerGame N)
    (S : QuantumStrategy G) (q : ∀ i, G.Q i) :
    ∑ a : ∀ i, G.A i,
      RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) * S.rho).trace) = 1 := by
  have hlin : (∑ a : ∀ i, G.A i,
      RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) * S.rho).trace)) =
      RCLike.re (((∑ a : ∀ i, G.A i,
        Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i))) * S.rho).trace) := by
    rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
  rw [hlin, sum_piKronecker_povm_eq_one, one_mul, S.isDensity.re_trace]

/-- Each summand of `quantumCondWinProb` is nonnegative. -/
lemma re_trace_piKronecker_povm_mul_rho_nonneg {N : ℕ} (G : MultiplayerGame N)
    (S : QuantumStrategy G) (q : ∀ i, G.Q i) (a : ∀ i, G.A i) :
    0 ≤ RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) * S.rho).trace) :=
  posSemidef_re_trace_mul_nonneg
    (Matrix.PosSemidef.piKronecker fun i ↦ (S.isPOVM i (q i)).1 (a i))
    S.isDensity.posSemidef

/-- Conditional winning probability of any quantum strategy lies in `[0, 1]`. -/
lemma quantumCondWinProb_mem_Icc {N : ℕ} (G : MultiplayerGame N) (S : QuantumStrategy G)
    (q : ∀ i, G.Q i) :
    quantumCondWinProb G S q ∈ Set.Icc 0 1 := by
  rw [quantumCondWinProb_def]
  refine ⟨Finset.sum_nonneg fun a _ ↦ ?_, ?_⟩
  · split_ifs
    · exact re_trace_piKronecker_povm_mul_rho_nonneg G S q a
    · exact le_rfl
  · calc (∑ a : ∀ i, G.A i,
          if G.pred q a then
            RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) * S.rho).trace)
          else 0)
        ≤ ∑ a : ∀ i, G.A i,
            RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) * S.rho).trace) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact re_trace_piKronecker_povm_mul_rho_nonneg G S q a
      _ = 1 := sum_re_trace_piKronecker_mul_rho G S q

/-- Conditional winning probability is nonnegative. -/
lemma quantumCondWinProb_nonneg {N : ℕ} (G : MultiplayerGame N) (S : QuantumStrategy G)
    (q : ∀ i, G.Q i) :
    0 ≤ quantumCondWinProb G S q :=
  (quantumCondWinProb_mem_Icc G S q).1

/-- Conditional winning probability is at most `1`. -/
lemma quantumCondWinProb_le_one {N : ℕ} (G : MultiplayerGame N) (S : QuantumStrategy G)
    (q : ∀ i, G.Q i) :
    quantumCondWinProb G S q ≤ 1 :=
  (quantumCondWinProb_mem_Icc G S q).2

/-- Joint expectation of any function bounded in `[0, 1]` lies in `[0, 1]`. -/
lemma multJointExp_mem_Icc {N : ℕ} {Q : Fin N → Type*} [∀ i, Fintype (Q i)]
    (p : ∀ i, PMF (Q i)) {μ : (∀ i, Q i) → ℝ}
    (h0 : ∀ q, 0 ≤ μ q) (h1 : ∀ q, μ q ≤ 1) :
    multJointExp p μ ∈ Set.Icc 0 1 := by
  rw [multJointExp_def]
  refine ⟨Finset.sum_nonneg fun q _ ↦ mul_nonneg ENNReal.toReal_nonneg (h0 q), ?_⟩
  calc ∑ q : ∀ i, Q i, (prodPMF p q).toReal * μ q
      ≤ ∑ q : ∀ i, Q i, (prodPMF p q).toReal * 1 :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (h1 q) ENNReal.toReal_nonneg
    _ = 1 := by
        simp_rw [mul_one, toReal_prodPMF_apply]
        rw [← Fintype.prod_sum fun i qi ↦ (p i qi).toReal]
        simp [PMF.sum_toReal_eq_one]

/-- Total winning probability of any quantum strategy lies in `[0, 1]`. -/
lemma quantumWinProb_mem_Icc {N : ℕ} (G : MultiplayerGame N) (S : QuantumStrategy G) :
    quantumWinProb G S ∈ Set.Icc 0 1 := by
  rw [quantumWinProb_def]
  exact multJointExp_mem_Icc G.dist (quantumCondWinProb_nonneg G S) (quantumCondWinProb_le_one G S)

/-- Total winning probability is nonnegative. -/
lemma quantumWinProb_nonneg {N : ℕ} (G : MultiplayerGame N) (S : QuantumStrategy G) :
    0 ≤ quantumWinProb G S :=
  (quantumWinProb_mem_Icc G S).1

/-- Total winning probability is at most `1`. -/
lemma quantumWinProb_le_one {N : ℕ} (G : MultiplayerGame N) (S : QuantumStrategy G) :
    quantumWinProb G S ≤ 1 :=
  (quantumWinProb_mem_Icc G S).2

/-- Construct a classical deterministic strategy from local answer functions `f`. -/
def deterministicStrategy {N : ℕ} (G : MultiplayerGame N) (f : ∀ i, G.Q i → G.A i) :
    QuantumStrategy G where
  dim _ := 1
  rho := 1
  povm i q a := by classical exact if a = f i q then 1 else 0
  isDensity := Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one, by simp⟩
  isPOVM i q := by
    classical
    refine ⟨fun a ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact Matrix.PosSemidef.one
      · exact Matrix.PosSemidef.zero
    · simp

/-- Conditional winning probability of `deterministicStrategy G f`. -/
lemma quantumCondWinProb_deterministicStrategy {N : ℕ} (G : MultiplayerGame N)
    (f : ∀ i, G.Q i → G.A i) (q : ∀ i, G.Q i) :
    quantumCondWinProb G (deterministicStrategy G f) q =
      if G.pred q (fun i ↦ f i (q i)) = true then 1 else 0 := by
  classical
  let S := deterministicStrategy G f
  have hdim : ∀ i, S.dim i = 1 := fun _ ↦ rfl
  have hrho : S.rho = 1 := rfl
  have hpovm : ∀ i qi ai, S.povm i qi ai = if ai = f i qi then 1 else 0 := fun _ _ _ ↦ rfl
  have hcard : Fintype.card (∀ i : Fin N, Fin (S.dim i)) = 1 := by
    simp [hdim]
  rw [quantumCondWinProb_def]
  have hterm (a : ∀ i, G.A i) :
      RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) * S.rho).trace) =
        if a = (fun i ↦ f i (q i)) then 1 else 0 := by
    rw [hrho, mul_one]
    by_cases ha : a = (fun i ↦ f i (q i))
    · subst ha
      have h1 : (fun i ↦ S.povm i (q i) (f i (q i))) =
          fun i ↦ (1 : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) := by
        funext i
        rw [hpovm, ite_eq_left rfl]
      rw [h1, Matrix.piKronecker_one, Matrix.trace_one]
      simp [hcard]
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
      have hzero : Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) = 0 := by
        ext σ τ
        rw [Matrix.piKronecker_apply, Matrix.zero_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [hpovm, ite_eq_right hi₀, Matrix.zero_apply]
      simp [ha, hzero]
  have hsum : (∑ a : ∀ i, G.A i,
      if G.pred q a then
        RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) * S.rho).trace)
      else 0) =
      ∑ a : ∀ i, G.A i,
        if a = (fun i ↦ f i (q i)) then (if G.pred q a = true then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hterm a]
    split_ifs <;> rfl
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Every quantum strategy's winning probability is bounded above by `quantumOptimalValue G`. -/
lemma quantumWinProb_le_quantumOptimalValue {N : ℕ} (G : MultiplayerGame N)
    (S : QuantumStrategy G) :
    quantumWinProb G S ≤ quantumOptimalValue G := by
  rw [quantumOptimalValue_def]
  refine le_csSup ?_ ⟨S, rfl⟩
  refine ⟨1, fun p ⟨S', hp⟩ ↦ ?_⟩
  rw [← hp]
  exact quantumWinProb_le_one G S'

/-- Any uniform upper bound on `quantumWinProb G S` bounds `quantumOptimalValue G`. -/
lemma quantumOptimalValue_le_of_forall {N : ℕ} (G : MultiplayerGame N) {b : ℝ}
    (hb : ∀ S : QuantumStrategy G, quantumWinProb G S ≤ b) :
    quantumOptimalValue G ≤ b := by
  rw [quantumOptimalValue_def]
  let f : ∀ i, G.Q i → G.A i := fun i _ ↦ Classical.arbitrary (G.A i)
  refine csSup_le ⟨_, ⟨deterministicStrategy G f, rfl⟩⟩ ?_
  rintro p ⟨S, rfl⟩
  exact hb S

/-- `quantumOptimalValue G` lies in `[0, 1]`. -/
lemma quantumOptimalValue_mem_Icc {N : ℕ} (G : MultiplayerGame N) :
    quantumOptimalValue G ∈ Set.Icc 0 1 := by
  let f : ∀ i, G.Q i → G.A i := fun i _ ↦ Classical.arbitrary (G.A i)
  refine ⟨le_trans (quantumWinProb_nonneg G (deterministicStrategy G f))
    (quantumWinProb_le_quantumOptimalValue G (deterministicStrategy G f)),
    quantumOptimalValue_le_of_forall G (quantumWinProb_le_one G)⟩

/-- If `G.pred` is identically `false`, then `quantumOptimalValue G = 0`. -/
lemma quantumOptimalValue_eq_zero_of_pred_false {N : ℕ} (G : MultiplayerGame N)
    (hfalse : ∀ q a, G.pred q a = false) :
    quantumOptimalValue G = 0 := by
  refine le_antisymm ?_ (quantumOptimalValue_mem_Icc G).1
  refine quantumOptimalValue_le_of_forall G fun S ↦ ?_
  rw [quantumWinProb_def, multJointExp_def]
  refine le_of_eq (Finset.sum_eq_zero fun q _ ↦ ?_)
  have hcond : quantumCondWinProb G S q = 0 := by
    rw [quantumCondWinProb_def]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [hfalse q a]
  simp [hcond]

end GameBounds

/-! ### 3. Two-player `α`-anchored optimal value formula (`sn-article.tex`, L601) -/

section AnchoredTwoPlayer

private def fin2Pair {Q : Fin 2 → Type*} (q0 : Q 0) (q1 : Q 1) : ∀ i : Fin 2, Q i
  | 0 => q0
  | 1 => q1

@[simp]
private lemma fin2Pair_zero {Q : Fin 2 → Type*} (q0 : Q 0) (q1 : Q 1) :
    fin2Pair q0 q1 0 = q0 := by rfl

@[simp]
private lemma fin2Pair_one {Q : Fin 2 → Type*} (q0 : Q 0) (q1 : Q 1) :
    fin2Pair q0 q1 1 = q1 := by rfl

private lemma prodPMF_fin2_toReal {Q : Fin 2 → Type*} [∀ i, Fintype (Q i)]
    (p : ∀ i, PMF (Q i)) (q0 : Q 0) (q1 : Q 1) :
    (prodPMF p (fin2Pair q0 q1)).toReal = (p 0 q0).toReal * (p 1 q1).toReal := by
  rw [toReal_prodPMF_apply, Fin.prod_univ_two, fin2Pair_zero, fin2Pair_one]

private lemma sum_fin2_profile {Q : Fin 2 → Type*} [∀ i, Fintype (Q i)]
    (f : (∀ i : Fin 2, Q i) → ℝ) :
    (∑ q : ∀ i, Q i, f q) = ∑ q0 : Q 0, ∑ q1 : Q 1, f (fin2Pair q0 q1) := by
  let e : (Q 0 × Q 1) ≃ (∀ i : Fin 2, Q i) :=
    { toFun := fun x ↦ fin2Pair x.1 x.2
      invFun := fun q ↦ (q 0, q 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun q ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

private def anchoredPair {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (q0 : Option (G.Q 0)) (q1 : Option (G.Q 1)) : ∀ i : Fin 2, (anchoredGame G hα0 hα1).Q i
  | 0 => q0
  | 1 => q1

private def anchoredEquivA {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (∀ i : Fin 2, (anchoredGame G hα0 hα1).A i) ≃ (∀ i : Fin 2, G.A i) where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl

private lemma prodPMF_anchored_toReal {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (q0 : Option (G.Q 0)) (q1 : Option (G.Q 1)) :
    (prodPMF (anchoredGame G hα0 hα1).dist (anchoredPair hα0 hα1 q0 q1)).toReal =
      (anchoredPMF (G.dist 0) hα0 hα1 q0).toReal *
        (anchoredPMF (G.dist 1) hα0 hα1 q1).toReal := by
  rw [toReal_prodPMF_apply, Fin.prod_univ_two]
  rfl

private lemma sum_anchored_profile {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f : (∀ i : Fin 2, (anchoredGame G hα0 hα1).Q i) → ℝ) :
    (∑ q : ∀ i, (anchoredGame G hα0 hα1).Q i, f q) =
      ∑ q0 : Option (G.Q 0), ∑ q1 : Option (G.Q 1), f (anchoredPair hα0 hα1 q0 q1) := by
  let e : (Option (G.Q 0) × Option (G.Q 1)) ≃ (∀ i : Fin 2, (anchoredGame G hα0 hα1).Q i) :=
    { toFun := fun x ↦ anchoredPair hα0 hα1 x.1 x.2
      invFun := fun q ↦ (q 0, q 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun q ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

private lemma anchoredGame_pred_none_left {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (q1 : Option (G.Q 1)) (a : ∀ i, (anchoredGame G hα0 hα1).A i) :
    (anchoredGame G hα0 hα1).pred (anchoredPair hα0 hα1 none q1) a = true := by
  have hnot : ¬ ∀ i : Fin 2,
      (fin2Pair (Q := fun i ↦ Option (G.Q i)) none q1 i).isSome = true := by
    intro h
    have h0 := h 0
    simp at h0
  change (if h : ∀ i : Fin 2,
      (fin2Pair (Q := fun i ↦ Option (G.Q i)) none q1 i).isSome = true then
      G.pred (fun i ↦ Option.get _ (h i)) a else true) = true
  rw [dite_eq_right hnot]

private lemma anchoredGame_pred_none_right {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (q0 : G.Q 0) (a : ∀ i, (anchoredGame G hα0 hα1).A i) :
    (anchoredGame G hα0 hα1).pred (anchoredPair hα0 hα1 (some q0) none) a = true := by
  have hnot : ¬ ∀ i : Fin 2,
      (fin2Pair (Q := fun i ↦ Option (G.Q i)) (some q0) none i).isSome = true := by
    intro h
    have h1 := h 1
    simp at h1
  change (if h : ∀ i : Fin 2,
      (fin2Pair (Q := fun i ↦ Option (G.Q i)) (some q0) none i).isSome = true then
      G.pred (fun i ↦ Option.get _ (h i)) a else true) = true
  rw [dite_eq_right hnot]

private lemma quantumCondWinProb_anchoredGame_none_left {G : MultiplayerGame 2}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (S : QuantumStrategy (anchoredGame G hα0 hα1)) (q1 : Option (G.Q 1)) :
    quantumCondWinProb (anchoredGame G hα0 hα1) S (anchoredPair hα0 hα1 none q1) = 1 := by
  rw [quantumCondWinProb_def]
  simp_rw [anchoredGame_pred_none_left]
  simpa using
    sum_re_trace_piKronecker_mul_rho (anchoredGame G hα0 hα1) S (anchoredPair hα0 hα1 none q1)

private lemma quantumCondWinProb_anchoredGame_none_right {G : MultiplayerGame 2}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (S : QuantumStrategy (anchoredGame G hα0 hα1)) (q0 : G.Q 0) :
    quantumCondWinProb (anchoredGame G hα0 hα1) S (anchoredPair hα0 hα1 (some q0) none) = 1 := by
  rw [quantumCondWinProb_def]
  simp_rw [anchoredGame_pred_none_right]
  simpa using sum_re_trace_piKronecker_mul_rho (anchoredGame G hα0 hα1) S
    (anchoredPair hα0 hα1 (some q0) none)

private def restrictAnchoredStrategy {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (S : QuantumStrategy (anchoredGame G hα0 hα1)) : QuantumStrategy G where
  dim := S.dim
  rho := S.rho
  povm i q := S.povm i (some q)
  isDensity := S.isDensity
  isPOVM i q := S.isPOVM i (some q)

private def liftAnchoredStrategy {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (S : QuantumStrategy G) : QuantumStrategy (anchoredGame G hα0 hα1) where
  dim := S.dim
  rho := S.rho
  povm i o a := by
    classical
    exact match o with
      | some q => S.povm i q a
      | none => if a = Classical.arbitrary ((anchoredGame G hα0 hα1).A i) then 1 else 0
  isDensity := S.isDensity
  isPOVM i o := by
    classical
    cases o with
    | some q => exact S.isPOVM i q
    | none =>
      refine ⟨fun a ↦ ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact Matrix.PosSemidef.one
        · exact Matrix.PosSemidef.zero
      · dsimp only
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

private lemma anchoredGame_pred_some {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (q0 : G.Q 0) (q1 : G.Q 1) (a : ∀ i, (anchoredGame G hα0 hα1).A i) :
    (anchoredGame G hα0 hα1).pred (anchoredPair hα0 hα1 (some q0) (some q1)) a =
      G.pred (fin2Pair q0 q1) (anchoredEquivA hα0 hα1 a) := by
  have hsome : ∀ i : Fin 2,
      (fin2Pair (Q := fun i ↦ Option (G.Q i)) (some q0) (some q1) i).isSome = true := by
    intro i; fin_cases i <;> rfl
  change (if h : ∀ i : Fin 2,
      (fin2Pair (Q := fun i ↦ Option (G.Q i)) (some q0) (some q1) i).isSome = true then
      G.pred (fun i ↦ Option.get _ (h i)) (anchoredEquivA hα0 hα1 a) else true) =
      G.pred (fin2Pair q0 q1) (anchoredEquivA hα0 hα1 a)
  rw [dite_eq_left hsome]
  congr 1
  ext i
  fin_cases i <;> rfl

private lemma anchoredGame_povm_some {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (S : QuantumStrategy (anchoredGame G hα0 hα1)) (q0 : G.Q 0) (q1 : G.Q 1)
    (a : ∀ i, (anchoredGame G hα0 hα1).A i) :
    RCLike.re ((Matrix.piKronecker (fun i ↦
      S.povm i (anchoredPair hα0 hα1 (some q0) (some q1) i) (a i)) * S.rho).trace) =
      RCLike.re ((Matrix.piKronecker (fun i ↦
        (restrictAnchoredStrategy hα0 hα1 S).povm i (fin2Pair q0 q1 i)
          (anchoredEquivA hα0 hα1 a i)) *
        (restrictAnchoredStrategy hα0 hα1 S).rho).trace) := by
  have hpovm : (fun i : Fin 2 ↦
      S.povm i (anchoredPair hα0 hα1 (some q0) (some q1) i) (a i)) =
      fun i : Fin 2 ↦
        (restrictAnchoredStrategy hα0 hα1 S).povm i (fin2Pair q0 q1 i)
          (anchoredEquivA hα0 hα1 a i) := by
    ext i
    fin_cases i <;> rfl
  rw [hpovm]
  rfl

private lemma quantumCondWinProb_anchoredGame_some {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (S : QuantumStrategy (anchoredGame G hα0 hα1)) (q0 : G.Q 0) (q1 : G.Q 1) :
    quantumCondWinProb (anchoredGame G hα0 hα1) S (anchoredPair hα0 hα1 (some q0) (some q1)) =
      quantumCondWinProb G (restrictAnchoredStrategy hα0 hα1 S) (fin2Pair q0 q1) := by
  rw [quantumCondWinProb_def, quantumCondWinProb_def]
  refine Fintype.sum_equiv (anchoredEquivA hα0 hα1) _ _ fun a ↦ ?_
  simp_rw [anchoredGame_pred_some, anchoredGame_povm_some]

private lemma quantumWinProb_anchoredGame_eq {G : MultiplayerGame 2} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (S : QuantumStrategy (anchoredGame G hα0 hα1)) :
    quantumWinProb (anchoredGame G hα0 hα1) S =
      1 - (1 - α) ^ 2 * (1 - quantumWinProb G (restrictAnchoredStrategy hα0 hα1 S)) := by
  rw [quantumWinProb_def, multJointExp_def, sum_anchored_profile]
  have hterm :
      (∑ q0 : Option (G.Q 0), ∑ q1 : Option (G.Q 1),
          (prodPMF (anchoredGame G hα0 hα1).dist (anchoredPair hα0 hα1 q0 q1)).toReal *
            quantumCondWinProb (anchoredGame G hα0 hα1) S (anchoredPair hα0 hα1 q0 q1)) =
        α * α + α * ((1 - α) * 1) + (1 - α) * (1 * α) +
          (1 - α) ^ 2 * quantumWinProb G (restrictAnchoredStrategy hα0 hα1 S) := by
    rw [Fintype.sum_option]
    have hnone :
        (∑ q1 : Option (G.Q 1),
            (prodPMF (anchoredGame G hα0 hα1).dist (anchoredPair hα0 hα1 none q1)).toReal *
              quantumCondWinProb (anchoredGame G hα0 hα1) S (anchoredPair hα0 hα1 none q1)) =
          α * α + α * ((1 - α) * 1) := by
      rw [Fintype.sum_option]
      simp_rw [prodPMF_anchored_toReal, quantumCondWinProb_anchoredGame_none_left]
      simp only [toReal_anchoredPMF_none, toReal_anchoredPMF_some, mul_one]
      rw [← Finset.mul_sum, ← Finset.mul_sum, PMF.sum_toReal_eq_one]
      ring
    have hsome :
        (∑ q0 : G.Q 0, ∑ q1 : Option (G.Q 1),
            (prodPMF (anchoredGame G hα0 hα1).dist
              (anchoredPair hα0 hα1 (some q0) q1)).toReal *
              quantumCondWinProb (anchoredGame G hα0 hα1) S
                (anchoredPair hα0 hα1 (some q0) q1)) =
          (1 - α) * (1 * α) +
            (1 - α) ^ 2 * quantumWinProb G (restrictAnchoredStrategy hα0 hα1 S) := by
      have hinner (q0 : G.Q 0) :
          (∑ q1 : Option (G.Q 1),
              (prodPMF (anchoredGame G hα0 hα1).dist
                (anchoredPair hα0 hα1 (some q0) q1)).toReal *
                quantumCondWinProb (anchoredGame G hα0 hα1) S
                  (anchoredPair hα0 hα1 (some q0) q1)) =
            (1 - α) * ((G.dist 0 q0).toReal * α) +
              (1 - α) ^ 2 * ∑ q1 : G.Q 1, (G.dist 0 q0).toReal * (G.dist 1 q1).toReal *
                quantumCondWinProb G (restrictAnchoredStrategy hα0 hα1 S) (fin2Pair q0 q1) := by
        rw [Fintype.sum_option]
        simp_rw [prodPMF_anchored_toReal, quantumCondWinProb_anchoredGame_none_right,
          quantumCondWinProb_anchoredGame_some]
        simp only [toReal_anchoredPMF_some, toReal_anchoredPMF_none, mul_one]
        rw [Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun q1 _ ↦ by ring
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one]
      congr 2
      rw [quantumWinProb_def, multJointExp_def, sum_fin2_profile]
      refine Finset.sum_congr rfl fun q0 _ ↦ Finset.sum_congr rfl fun q1 _ ↦ ?_
      rw [prodPMF_fin2_toReal]
    rw [hnone, hsome]
    ring
  rw [hterm]
  ring

/-- **Two-player $\alpha$-anchored optimal value identity** (`sn-article.tex`, L601): for any
two-player game `G` and `α ∈ [0, 1]`,
$\omega^*(G_\bot) = 1 - (1 - \alpha)^2 (1 - \omega^*(G))$. -/
theorem omega_anchoredGame_two_player (G : MultiplayerGame 2) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    quantumOptimalValue (anchoredGame G hα0 hα1) =
      1 - (1 - α) ^ 2 * (1 - quantumOptimalValue G) := by
  apply le_antisymm
  · refine quantumOptimalValue_le_of_forall _ fun S ↦ ?_
    rw [quantumWinProb_anchoredGame_eq hα0 hα1 S]
    have hle := quantumWinProb_le_quantumOptimalValue G (restrictAnchoredStrategy hα0 hα1 S)
    have hsq : 0 ≤ (1 - α) ^ 2 := sq_nonneg _
    nlinarith
  · by_cases hαeq : α = 1
    · subst hαeq
      let f : ∀ i, (anchoredGame G hα0 hα1).Q i → (anchoredGame G hα0 hα1).A i :=
        fun i _ ↦ Classical.arbitrary (G.A i)
      have hwin := quantumWinProb_anchoredGame_eq hα0 hα1 (deterministicStrategy _ f)
      have hle := quantumWinProb_le_quantumOptimalValue (anchoredGame G hα0 hα1)
        (deterministicStrategy _ f)
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        sub_zero] at hwin ⊢
      linarith
    · have hpos : 0 < (1 - α) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hαeq))
      rw [← sub_le_sub_iff_left (1 : ℝ)]
      have hrewrite :
          1 - (1 - (1 - α) ^ 2 * (1 - quantumOptimalValue G)) =
            (1 - α) ^ 2 * (1 - quantumOptimalValue G) := by ring
      rw [hrewrite, ← div_le_iff₀' hpos, le_sub_comm]
      refine quantumOptimalValue_le_of_forall G fun S ↦ ?_
      have hS := quantumWinProb_le_quantumOptimalValue (anchoredGame G hα0 hα1)
        (liftAnchoredStrategy hα0 hα1 S)
      have hwin := quantumWinProb_anchoredGame_eq hα0 hα1 (liftAnchoredStrategy hα0 hα1 S)
      have hrest : restrictAnchoredStrategy hα0 hα1 (liftAnchoredStrategy hα0 hα1 S) = S := by
        cases S
        rfl
      rw [hrest] at hwin
      rw [hwin] at hS
      rw [le_sub_comm, div_le_iff₀' hpos]
      linarith

end AnchoredTwoPlayer

end Papers.arxiv_2605_08259

end
