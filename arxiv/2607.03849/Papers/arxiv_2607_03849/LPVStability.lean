module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Juan-Pablo Ortega,
   Florian Rossmannek, Bálint Daróczy, "Stability of input-output maps and their minimal
   realizations in state-linear, state-affine, LPV, and linear switched systems",
   arXiv:2607.03849, https://arxiv.org/abs/2607.03849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03849.LPVRealization
public import Papers.arxiv_2607_03849.SLSStability

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# Stability of LPV-SSAs and Uniform Decay of Impulse Response Representations

Formalizes global uniform exponential stability (`GUES`) for `LPVSSA`s via convex hull reduction
to the associated `SLS`, uniform decay (`IRR-UD`) and uniform exponential decay (`IRR-UED`) of
impulse response windows, the equivalence with `IsUD`/`IsUED` of `lpvAssocΨ S_sub`, the
realizability-stability corollaries, and the counterexample showing that finite Hankel rank cannot
be omitted in the converse of the minimal-realization rate-preservation theorem.

## Main declarations

- `Papers.arxiv_2607_03849.LPVSSA.IsGUESWith`, `Papers.arxiv_2607_03849.LPVSSA.IsGUES`,
  `Papers.arxiv_2607_03849.LPVSSA.isGUESWith_iff_strict`,
  `Papers.arxiv_2607_03849.lpv_isGUESWith_iff_assocSLS`: GUES equivalence via convex hull.
- `Papers.arxiv_2607_03849.IsIRR_UD`,
  `Papers.arxiv_2607_03849.isIRR_UD_iff_tendsto_zero_of_subset`,
  `Papers.arxiv_2607_03849.IsIRR_UEDWith`,
  `Papers.arxiv_2607_03849.isIRR_UEDWith_iff_strict`, `Papers.arxiv_2607_03849.IsIRR_UED`,
  `Papers.arxiv_2607_03849.isIRR_UD_iff_isUD`,
  `Papers.arxiv_2607_03849.isIRR_UEDWith_iff_isUEDWith`: decay definitions and bridges.
- `Papers.arxiv_2607_03849.isIRR_UED_of_finite_hankel_isIRR_UD`,
  `Papers.arxiv_2607_03849.exists_gues_lpv_iff`,
  `Papers.arxiv_2607_03849.minimal_lpv_isGUESWith_of_isIRR_UEDWith`,
  `Papers.arxiv_2607_03849.isIRR_UEDWith_iff_minimal_isGUESWith`: stability/realization
  corollaries.
- `Papers.arxiv_2607_03849.irr_infinite_hankel_not_ued_counterexample`: finite-Hankel-rank
  necessity counterexample.

## Source correspondence

Corresponds to Section 4.2 (`\label{lem:lpv:IRR-UD}`,
and the LPV GUES / IRR-UD / IRR-UED definitions at `1679-1712`) of `arXiv:2607.03849`.

## Formalization Notes

In `arXiv:2607.03849`, the converse direction of `\label{cor:lpv}`(C) omits the finite
Hankel-rank (or existence-of-minimal-realization) hypothesis: if `lpvAssocΨ S_sub` has
infinite-dimensional Hankel space, then no finite-dimensional `LPVSSA` realization exists, so
the universal quantification over minimal realizations holds vacuously even when `IRR-UED` fails
(witnessed by `irr_infinite_hankel_not_ued_counterexample`). Under finite Hankel rank, the full
equivalence holds (`isIRR_UEDWith_iff_minimal_isGUESWith`).
-/

public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix

/-! ### 1. GUES Equivalence via Convex Hull of Simplex Vertices -/

section GUES

/-- Global uniform exponential stability (GUES) of an `LPVSSA` `S` over scheduling set `P` with
decay rate `β ∈ (0, 1)`: `∃ C_g ≥ 1, ∀ t p, ‖A(p(t-1)) ⋯ A(p(0))‖₂ ≤ C_g β^t`. -/
def LPVSSA.IsGUESWith {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (P : Set (Fin np → ℝ)) (β : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ ∃ Cg : ℝ, 1 ≤ Cg ∧
    ∀ (t : ℕ) (p : Fin t → ↥P),
      l2Norm (wordProd (fun x : ↥P ↦ S.evalA x.1) (List.ofFn p)) ≤ Cg * β ^ t

/-- Unfolded definition of `LPVSSA.IsGUESWith`. -/
theorem LPVSSA.isGUESWith_def {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (P : Set (Fin np → ℝ)) (β : ℝ) :
    S.IsGUESWith P β ↔ 0 < β ∧ β < 1 ∧ ∃ Cg : ℝ, 1 ≤ Cg ∧
      ∀ (t : ℕ) (p : Fin t → ↥P),
        l2Norm (wordProd (fun x : ↥P ↦ S.evalA x.1) (List.ofFn p)) ≤ Cg * β ^ t := Iff.rfl

/-- An `LPVSSA` is GUES over `P` if it is GUES over `P` with some decay rate `β ∈ (0, 1)`. -/
def LPVSSA.IsGUES {np m n ny : ℕ} (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ)) : Prop :=
  ∃ β : ℝ, S.IsGUESWith P β

/-- Unfolded definition of `LPVSSA.IsGUES`. -/
theorem LPVSSA.isGUES_def {np m n ny : ℕ} (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ)) :
    S.IsGUES P ↔ ∃ β : ℝ, S.IsGUESWith P β := Iff.rfl

/-- Strict-inequality characterization of `LPVSSA.IsGUESWith` for `k > 0` matching the
formulation `‖A(p(k-1)) ⋯ A(p(0))‖₂ < C β^k`. -/
theorem LPVSSA.isGUESWith_iff_strict {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (P : Set (Fin np → ℝ)) (β : ℝ) :
    S.IsGUESWith P β ↔ 0 < β ∧ β < 1 ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (k : ℕ) (_hk : 0 < k) (p : Fin k → ↥P),
        l2Norm (wordProd (fun x : ↥P ↦ S.evalA x.1) (List.ofFn p)) < C * β ^ k := by
  rw [LPVSSA.isGUESWith_def]
  constructor
  · rintro ⟨hβ0, hβ1, Cg, hCg1, hAw⟩
    refine ⟨hβ0, hβ1, Cg + 1, by linarith, fun k _ p ↦ ?_⟩
    exact (hAw k p).trans_lt (mul_lt_mul_of_pos_right (by linarith) (pow_pos hβ0 k))
  · rintro ⟨hβ0, hβ1, C, hC1, hAw⟩
    refine ⟨hβ0, hβ1, C, hC1, fun t p ↦ ?_⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp only [List.ofFn_zero, wordProd_nil, pow_zero, mul_one]
      exact l2Norm_one_le.trans hC1
    · exact (hAw t ht p).le

/-- Autonomous state trajectories of a GUES `LPVSSA` decay exponentially:
`‖x(t; x₀, p, 0)‖₂ ≤ C_g β^t ‖x₀‖₂`. -/
theorem LPVSSA.IsGUESWith.state_bound {np m n ny : ℕ} {S : LPVSSA np m n ny}
    {P : Set (Fin np → ℝ)} {β : ℝ} (h : S.IsGUESWith P β) :
    ∃ Cg : ℝ, 1 ≤ Cg ∧ ∀ (t : ℕ) (p : Fin t → ↥P) (x₀ : Fin n → ℝ),
      euclidNorm ((S.toSSR P).state x₀ (List.ofFn fun i ↦ (p i, 0))) ≤
        Cg * β ^ t * euclidNorm x₀ := by
  rw [LPVSSA.isGUESWith_def] at h
  obtain ⟨_, _, Cg, hCg1, hAw⟩ := h
  refine ⟨Cg, hCg1, fun t p x₀ ↦ ?_⟩
  rw [lpv_toSSR_state_ofFn S P x₀ t p (fun _ ↦ 0)]
  simp only [Matrix.mulVec_zero, Finset.sum_const_zero, add_zero]
  exact (l2Norm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (hAw t p) (euclidNorm_nonneg x₀))

private lemma sum_prod_simplex_eq_one {np t : ℕ} {P : Set (Fin np → ℝ)}
    (hP_sub : P ⊆ stdSimplexSet np) (p : Fin t → ↥P) :
    (∑ s : Fin t → Fin np, ∏ i : Fin t, (p i).1 (s i)) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ ((mem_stdSimplexSet_iff _).mp (hP_sub (p i).2)).2

private lemma l2Norm_simplex_sum_le {np t a b : ℕ} {P : Set (Fin np → ℝ)}
    (hP_sub : P ⊆ stdSimplexSet np) (p : Fin t → ↥P)
    (F : (Fin t → Fin np) → Matrix (Fin a) (Fin b) ℝ)
    {B : ℝ} (hF : ∀ s, l2Norm (F s) ≤ B) :
    l2Norm (∑ s : Fin t → Fin np, (∏ i : Fin t, (p i).1 (s i)) • F s) ≤ B := by
  have hnn : ∀ s : Fin t → Fin np, 0 ≤ ∏ i : Fin t, (p i).1 (s i) := fun s ↦
    Finset.prod_nonneg fun i _ ↦ ((mem_stdSimplexSet_iff _).mp (hP_sub (p i).2)).1 (s i)
  calc l2Norm (∑ s : Fin t → Fin np, (∏ i : Fin t, (p i).1 (s i)) • F s)
      ≤ ∑ s : Fin t → Fin np, l2Norm ((∏ i : Fin t, (p i).1 (s i)) • F s) := l2Norm_sum_le _ _
    _ = ∑ s : Fin t → Fin np, (∏ i : Fin t, (p i).1 (s i)) * l2Norm (F s) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [l2Norm_smul, abs_of_nonneg (hnn s)]
    _ ≤ ∑ s : Fin t → Fin np, (∏ i : Fin t, (p i).1 (s i)) * B :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hF s) (hnn s)
    _ = (∑ s : Fin t → Fin np, ∏ i : Fin t, (p i).1 (s i)) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [sum_prod_simplex_eq_one hP_sub p, one_mul]

/-- An `LPVSSA` `S` is GUES over an admissible scheduling set `P` with rate `β` if and only if
its associated SLS `S.lpvAssocSLS` is GUES with rate `β`. -/
theorem lpv_isGUESWith_iff_assocSLS {np m n ny : ℕ} (S : LPVSSA np m n ny)
    {P : Set (Fin np → ℝ)} (hP : IsAdmissibleScheduling P) (β : ℝ) :
    S.IsGUESWith P β ↔ S.lpvAssocSLS.IsGUESWith β := by
  rw [LPVSSA.isGUESWith_def, SLS.isGUESWith_def]; constructor
  · rintro ⟨hβ0, hβ1, Cg, hCg1, hAw⟩
    let M := ∑ q : Fin np, ∑ l : Fin m, euclidNorm (S.lpvAssocSLS.B (q, l))
    refine ⟨hβ0, hβ1, ⟨M, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      euclidNorm_nonneg _, fun ⟨q, l⟩ ↦ (Finset.single_le_sum (fun l' _ ↦
        euclidNorm_nonneg (S.lpvAssocSLS.B (q, l'))) (Finset.mem_univ l)).trans
          (Finset.single_le_sum (fun q' _ ↦ Finset.sum_nonneg fun l' _ ↦
            euclidNorm_nonneg (S.lpvAssocSLS.B (q', l'))) (Finset.mem_univ q))⟩,
      Cg, hCg1, fun w ↦ ?_⟩
    let p : Fin w.length → ↥P := fun i ↦ ⟨Pi.single w[i.1] 1, hP.single_mem w[i.1]⟩
    have hmap : ∀ (u : List (Fin np)), wordProd S.lpvAssocSLS.A u =
        wordProd (fun x : ↥P ↦ S.evalA x.1)
          (u.map fun a ↦ ⟨Pi.single a 1, hP.single_mem a⟩) := fun u ↦ by
      induction u with
      | nil => simp [wordProd_nil]
      | cons a u ih =>
        rw [List.map_cons, wordProd_cons, wordProd_cons, ih, LPVSSA.evalA_single,
          LPVSSA.lpvAssocSLS_A]
    rw [hmap w, show w.map (fun a ↦ (⟨Pi.single a (1 : ℝ), hP.single_mem a⟩ : ↥P)) =
        List.ofFn p from List.ext_getElem (by simp) (by simp [p])]
    exact hAw w.length p
  · rintro ⟨hβ0, hβ1, _, Cg, hCg1, hAw⟩
    refine ⟨hβ0, hβ1, Cg, hCg1, fun t p ↦ ?_⟩
    have hmap_wp : ∀ l : List ↥P, wordProd (fun x : ↥P ↦ S.evalA x.1) l =
        wordProd (fun x : Fin np → ℝ ↦ S.evalA x) (l.map Subtype.val) := fun l ↦ by
      induction l with | nil => simp [wordProd_nil] | cons a l ih => simp [wordProd_cons, ih]
    rw [hmap_wp, show (List.ofFn p).map Subtype.val = List.ofFn fun i : Fin t ↦ (p i).1 by
      simp [List.map_ofFn, Function.comp_def], wordProd_evalA_ofFn]
    exact l2Norm_simplex_sum_le hP.subset p (fun s ↦ wordProd S.A (List.ofFn s)) fun s ↦ by
      simpa [List.length_ofFn, LPVSSA.lpvAssocSLS_A_eq] using hAw (List.ofFn s)

/-- An `LPVSSA` `S` is GUES over an admissible scheduling set `P` iff `S.lpvAssocSLS` is GUES. -/
theorem lpv_isGUES_iff_assocSLS {np m n ny : ℕ} (S : LPVSSA np m n ny)
    {P : Set (Fin np → ℝ)} (hP : IsAdmissibleScheduling P) :
    S.IsGUES P ↔ S.lpvAssocSLS.IsGUES := by
  rw [LPVSSA.isGUES_def]
  exact exists_congr fun β ↦ lpv_isGUESWith_iff_assocSLS S hP β

end GUES

/-! ### 2. Uniform Decay (`IRR-UD` / `IRR-UED`), Realizability Corollaries, and Counterexample -/

section IRRDecay

/-- Uniform decay (`IRR-UD`) of sub-Markov windows `impulseWindow S_sub (k + 1) p` over `P`. -/
def IsIRR_UD {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) : Prop :=
  (∃ M : ℝ, 0 ≤ M ∧ ∀ (k : ℕ) (p : Fin (k + 2) → ↥P),
    l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1)) ≤ M) ∧
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ k ≥ T, ∀ (p : Fin (k + 2) → ↥P),
    l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1)) ≤ ε

/-- Unfolded definition of `IsIRR_UD`. -/
theorem isIRR_UD_def {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) : IsIRR_UD P S_sub ↔
      (∃ M : ℝ, 0 ≤ M ∧ ∀ (k : ℕ) (p : Fin (k + 2) → ↥P),
        l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1)) ≤ M) ∧
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ k ≥ T, ∀ (p : Fin (k + 2) → ↥P),
        l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1)) ≤ ε := Iff.rfl

/-- Uniform exponential decay (`IRR-UED`) with rate `β ∈ (0, 1)` over `P`. -/
def IsIRR_UEDWith {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) (β : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ ∃ Ced : ℝ, 0 < Ced ∧ ∀ (k : ℕ) (p : Fin (k + 2) → ↥P),
    l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1)) ≤ Ced * β ^ (k + 1)

/-- Unfolded definition of `IsIRR_UEDWith`. -/
theorem isIRR_UEDWith_def {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) (β : ℝ) :
    IsIRR_UEDWith P S_sub β ↔ 0 < β ∧ β < 1 ∧ ∃ Ced : ℝ, 0 < Ced ∧
      ∀ (k : ℕ) (p : Fin (k + 2) → ↥P),
        l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1)) ≤ Ced * β ^ (k + 1) := Iff.rfl

/-- Strict-inequality characterization of `IsIRR_UEDWith` with exponent `N - 1 = k`:
`‖(h ⋄ p)(N + τ, τ)‖₂ < C β^{N - 1}`. -/
theorem isIRR_UEDWith_iff_strict {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) (β : ℝ) :
    IsIRR_UEDWith P S_sub β ↔ 0 < β ∧ β < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (p : Fin (k + 2) → ↥P),
        l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1)) < C * β ^ k := by
  rw [isIRR_UEDWith_def]
  constructor
  · rintro ⟨hβ0, hβ1, Ced, hCed, hbd⟩
    refine ⟨hβ0, hβ1, Ced + 1, by linarith, fun k p ↦ ?_⟩
    have hpow : β ^ (k + 1) ≤ β ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hβ0.le k) hβ1.le
    calc l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1))
        ≤ Ced * β ^ (k + 1) := hbd k p
      _ ≤ Ced * β ^ k := mul_le_mul_of_nonneg_left hpow hCed.le
      _ < (Ced + 1) * β ^ k :=
          mul_lt_mul_of_pos_right (by linarith) (pow_pos hβ0 k)
  · rintro ⟨hβ0, hβ1, C, hC, hbd⟩
    refine ⟨hβ0, hβ1, C / β, div_pos hC hβ0, fun k p ↦ ?_⟩
    have heq : C / β * β ^ (k + 1) = C * β ^ k := by
      rw [pow_succ']
      field_simp [hβ0.ne']
    rw [heq]
    exact (hbd k p).le

/-- Uniform exponential decay (`IRR-UED`) with some rate `β ∈ (0, 1)`. -/
def IsIRR_UED {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) : Prop :=
  ∃ β : ℝ, IsIRR_UEDWith P S_sub β

/-- Unfolded definition of `IsIRR_UED`. -/
theorem isIRR_UED_def {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) :
    IsIRR_UED P S_sub ↔ ∃ β : ℝ, IsIRR_UEDWith P S_sub β := Iff.rfl

/-- `IsIRR_UEDWith` implies `IsIRR_UD`. -/
theorem IsIRR_UEDWith.isIRR_UD {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    {S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ} {β : ℝ} (h : IsIRR_UEDWith P S_sub β) :
    IsIRR_UD P S_sub := by
  rw [isIRR_UEDWith_def] at h
  rw [isIRR_UD_def]
  obtain ⟨hβ0, hβ1, Ced, hCed, hbd⟩ := h
  refine ⟨⟨Ced, hCed.le, fun k p ↦
    (hbd k p).trans (mul_le_of_le_one_right hCed.le (pow_le_one₀ hβ0.le hβ1.le))⟩, fun ε hε ↦ ?_⟩
  have htend : Filter.Tendsto (fun k : ℕ ↦ Ced * β ^ (k + 1)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).comp
      (Filter.tendsto_add_atTop_nat 1)).const_mul Ced
  rw [Metric.tendsto_atTop] at htend; obtain ⟨T, hT⟩ := htend ε hε
  refine ⟨T, fun k hk p ↦ ?_⟩; have h1 := hT k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCed.le (pow_nonneg hβ0.le _))] at h1
  exact (hbd k p).trans h1.le

/-- `IsIRR_UED` implies `IsIRR_UD`. -/
theorem IsIRR_UED.isIRR_UD {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    {S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ} (h : IsIRR_UED P S_sub) :
    IsIRR_UD P S_sub := let ⟨_, hβ⟩ := h; hβ.isIRR_UD

/-- Convex-simplex bound `\eqref{eq:pf:lpv1}`. -/
theorem l2Norm_impulseWindow_le_of_bound {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    (hP_sub : P ⊆ stdSimplexSet np) (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    {k : ℕ} (p : Fin (k + 2) → ↥P) {B : ℝ}
    (hbd : ∀ s : Fin (k + 2) → Fin np, l2Norm (S_sub (List.ofFn s)) ≤ B) :
    l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1)) ≤ B := by
  rw [impulseWindow_def]; exact l2Norm_simplex_sum_le hP_sub p (fun s ↦ S_sub (List.ofFn s)) hbd

/-- When `P ⊆ stdSimplexSet np`, uniform boundedness in `IsIRR_UD` follows automatically from
uniform convergence to `0` as window length grows. -/
theorem isIRR_UD_iff_tendsto_zero_of_subset {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    (hP_sub : P ⊆ stdSimplexSet np)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) :
    IsIRR_UD P S_sub ↔ ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ k ≥ T, ∀ (p : Fin (k + 2) → ↥P),
      l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1)) ≤ ε := by
  rw [isIRR_UD_def]
  refine ⟨fun h ↦ h.2, fun hlim ↦ ⟨?_, hlim⟩⟩
  obtain ⟨T, hT⟩ := hlim 1 one_pos
  let B : ℕ → ℝ := fun j ↦ ∑ s : Fin (j + 2) → Fin np, l2Norm (S_sub (List.ofFn s))
  let M : ℝ := 1 + ∑ j ∈ Finset.range T, B j
  have hB0 : ∀ j, 0 ≤ B j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ l2Norm_nonneg _
  have hM0 : 0 ≤ M := add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ hB0 j)
  refine ⟨M, hM0, fun k p ↦ ?_⟩
  by_cases hk : T ≤ k
  · exact (hT k hk p).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hB0 j))
  · have hlt : k ∈ Finset.range T := Finset.mem_range.mpr (by omega)
    refine l2Norm_impulseWindow_le_of_bound hP_sub S_sub p fun s ↦ ?_
    have hs1 : l2Norm (S_sub (List.ofFn s)) ≤ B k :=
      Finset.single_le_sum (fun s' _ ↦ l2Norm_nonneg (S_sub (List.ofFn s'))) (Finset.mem_univ s)
    have hs2 : B k ≤ ∑ j ∈ Finset.range T, B j :=
      Finset.single_le_sum (f := B) (fun j _ ↦ hB0 j) hlt
    linarith

/-- Sub-Markov / `lpvAssocΨ` norm bridge (`\label{lem:lpv:IRR-UD}`, part 1). -/
theorem euclidNorm_lpvAssocΨ_le_sum_l2Norm {np m ny : ℕ}
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (q₁ : Fin np) (l : Fin m) (v : List (Fin np)) :
    euclidNorm (lpvAssocΨ S_sub (q₁, l) v) ≤
      ∑ q₂ : Fin np, l2Norm (S_sub ([q₁] ++ v ++ [q₂])) := by
  rw [show lpvAssocΨ S_sub (q₁, l) v = ∑ q₂ : Fin np, fun row ↦
    if (finProdFinEquiv.symm row).1 = q₂ then lpvAssocΨ S_sub (q₁, l) v row else 0 from by
    ext row; simp]
  refine (euclidNorm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ _ ↦ ?_)
  have hcol : euclidNorm (fun row ↦
      if (finProdFinEquiv.symm row).1 = q₂ then lpvAssocΨ S_sub (q₁, l) v row else 0) =
      euclidNorm (fun r : Fin ny ↦ S_sub ([q₁] ++ v ++ [q₂]) r l) := by
    refine (sq_eq_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp ?_
    rw [euclidNorm_sq_eq, ← Fintype.sum_equiv finProdFinEquiv
      (fun x ↦ (if x.1 = q₂ then S_sub ([q₁] ++ v ++ [x.1]) x.2 l else 0) ^ 2)
      (fun row ↦ (if (finProdFinEquiv.symm row).1 = q₂ then
        lpvAssocΨ S_sub (q₁, l) v row else 0) ^ 2)
      (fun ⟨a, b⟩ ↦ by simp [lpvAssocΨ_apply]), Fintype.sum_prod_type]
    simp [euclidNorm_sq_eq]
  rw [hcol]; exact euclidNorm_col_le_l2Norm _ l

/-- Sub-Markov / `lpvAssocΨ` norm bridge (`\label{lem:lpv:IRR-UD}`, part 2). -/
theorem l2Norm_word_le_sum_euclidNorm_lpvAssocΨ {np m ny : ℕ}
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (q₁ q₂ : Fin np) (v : List (Fin np)) :
    l2Norm (S_sub ([q₁] ++ v ++ [q₂])) ≤
      ∑ l : Fin m, euclidNorm (lpvAssocΨ S_sub (q₁, l) v) := by
  refine (l2Norm_le_sum_euclidNorm_cols _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  refine (sq_le_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp ?_
  rw [euclidNorm_sq_eq, euclidNorm_sq_eq, ← Fintype.sum_equiv finProdFinEquiv
    (fun x ↦ (lpvAssocΨ S_sub (q₁, l) v (finProdFinEquiv x)) ^ 2)
    (fun row ↦ (lpvAssocΨ S_sub (q₁, l) v row) ^ 2) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simpa [lpvAssocΨ_apply] using Finset.single_le_sum
    (fun x _ ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg (S_sub ([q₁] ++ v ++ [x]) r l))
    (Finset.mem_univ q₂)

private lemma impulseWindow_irrBasisWord {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    (hP : IsAdmissibleScheduling P) (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (q₁ q₂ : Fin np) (v : List (Fin np)) :
    S_sub ([q₁] ++ v ++ [q₂]) = impulseWindow S_sub (v.length + 1)
      (fun i ↦ (⟨Pi.single (irrBasisWord q₁ q₂ v i) 1, hP.single_mem _⟩ : ↥P).1) := by
  rw [impulseWindow_single, list_ofFn_irrBasisWord]

/-- `IsIRR_UD P S_sub` holds if and only if `IsUD (lpvAssocΨ S_sub)`. -/
theorem isIRR_UD_iff_isUD {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    (hP : IsAdmissibleScheduling P) (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) :
    IsIRR_UD P S_sub ↔ IsUD (lpvAssocΨ S_sub) := by
  rw [isIRR_UD_def, isUD_def]; constructor
  · rintro ⟨⟨M, hM0, hbd⟩, hlim⟩
    refine ⟨⟨(np : ℝ) * M, mul_nonneg (Nat.cast_nonneg np) hM0, fun ⟨q₁, l⟩ v ↦ ?_⟩,
        fun ε hε ↦ ?_⟩
    · refine (euclidNorm_lpvAssocΨ_le_sum_l2Norm S_sub q₁ l v).trans ?_
      calc ∑ q₂ : Fin np, l2Norm (S_sub ([q₁] ++ v ++ [q₂]))
          ≤ ∑ _q₂ : Fin np, M := Finset.sum_le_sum fun q₂ _ ↦ by
            rw [impulseWindow_irrBasisWord hP S_sub q₁ q₂ v]; exact hbd v.length _
        _ = (np : ℝ) * M := by simp
    · let c : ℝ := max 1 (np : ℝ)
      have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
      obtain ⟨T, hT⟩ := hlim (ε / c) (div_pos hε hc)
      refine ⟨T, fun t ht v hv ⟨q₁, l⟩ ↦
        (euclidNorm_lpvAssocΨ_le_sum_l2Norm S_sub q₁ l v).trans ?_⟩
      calc ∑ q₂ : Fin np, l2Norm (S_sub ([q₁] ++ v ++ [q₂]))
          ≤ ∑ _q₂ : Fin np, (ε / c) := Finset.sum_le_sum fun q₂ _ ↦ by
            rw [impulseWindow_irrBasisWord hP S_sub q₁ q₂ v]; exact hT v.length (hv ▸ ht) _
        _ = (np : ℝ) * (ε / c) := by simp
        _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ hc, mul_comm (np : ℝ) ε]
                    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le
  · rintro ⟨⟨M, hM0, hbd⟩, hlim⟩
    refine ⟨⟨(m : ℝ) * M, mul_nonneg (Nat.cast_nonneg m) hM0, fun k p ↦ ?_⟩, fun ε hε ↦ ?_⟩
    · refine l2Norm_impulseWindow_le_of_bound hP.subset S_sub p fun s ↦ ?_
      rw [list_ofFn_split_first_last s]
      exact (l2Norm_word_le_sum_euclidNorm_lpvAssocΨ S_sub _ _ _).trans
        ((Finset.sum_le_sum fun l _ ↦ hbd _ _).trans_eq (by simp))
    · let c : ℝ := max 1 (m : ℝ)
      have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
      obtain ⟨T, hT⟩ := hlim (ε / c) (div_pos hε hc)
      refine ⟨T, fun k hk p ↦ l2Norm_impulseWindow_le_of_bound hP.subset S_sub p fun s ↦ ?_⟩
      rw [list_ofFn_split_first_last s]
      refine (l2Norm_word_le_sum_euclidNorm_lpvAssocΨ S_sub _ _ _).trans ?_
      calc ∑ l : Fin m, euclidNorm (lpvAssocΨ S_sub (s 0, l)
            (List.ofFn fun j : Fin k ↦ s ⟨j.1 + 1, by omega⟩))
          ≤ ∑ _l : Fin m, (ε / c) := Finset.sum_le_sum fun l _ ↦ hT k hk _ (by simp) (s 0, l)
        _ = (m : ℝ) * (ε / c) := by simp
        _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ hc, mul_comm (m : ℝ) ε]
                    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le

/-- `IsIRR_UEDWith P S_sub β` holds iff `IsUEDWith (lpvAssocΨ S_sub) β`. -/
theorem isIRR_UEDWith_iff_isUEDWith {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    (hP : IsAdmissibleScheduling P) (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (β : ℝ) :
    IsIRR_UEDWith P S_sub β ↔ IsUEDWith (lpvAssocΨ S_sub) β := by
  rw [isIRR_UEDWith_def, isUEDWith_def]; constructor
  · rintro ⟨hβ0, hβ1, Ced, hCed, hbd⟩
    refine ⟨hβ0, hβ1, max 1 ((np : ℝ) * Ced * β), le_max_left _ _, fun ⟨q₁, l⟩ v ↦ ?_⟩
    refine (euclidNorm_lpvAssocΨ_le_sum_l2Norm S_sub q₁ l v).trans ?_
    calc ∑ q₂ : Fin np, l2Norm (S_sub ([q₁] ++ v ++ [q₂]))
        ≤ ∑ _q₂ : Fin np, Ced * β ^ (v.length + 1) := Finset.sum_le_sum fun q₂ _ ↦ by
          rw [impulseWindow_irrBasisWord hP S_sub q₁ q₂ v]; exact hbd v.length _
      _ = ((np : ℝ) * Ced * β) * β ^ v.length := by simp [pow_succ]; ring
      _ ≤ max 1 ((np : ℝ) * Ced * β) * β ^ v.length :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hβ0.le _)
  · rintro ⟨hβ0, hβ1, Ced, hCed, hbd⟩
    refine ⟨hβ0, hβ1, (m : ℝ) * Ced / β + 1, by positivity, fun k p ↦ ?_⟩
    refine l2Norm_impulseWindow_le_of_bound hP.subset S_sub p fun s ↦ ?_
    rw [list_ofFn_split_first_last s]
    refine (l2Norm_word_le_sum_euclidNorm_lpvAssocΨ S_sub _ _ _).trans ?_
    calc ∑ l : Fin m, euclidNorm (lpvAssocΨ S_sub (s 0, l)
          (List.ofFn fun j : Fin k ↦ s ⟨j.1 + 1, by omega⟩))
        ≤ ∑ _l : Fin m, Ced * β ^ k :=
          Finset.sum_le_sum fun l _ ↦ (hbd (s 0, l) _).trans_eq (by simp)
      _ = ((m : ℝ) * Ced / β) * β ^ (k + 1) := by simp [pow_succ]; field_simp [hβ0.ne']
      _ ≤ ((m : ℝ) * Ced / β + 1) * β ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hβ0.le _)

/-- `IsIRR_UED P S_sub` holds if and only if `IsUED (lpvAssocΨ S_sub)`. -/
theorem isIRR_UED_iff_isUED {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    (hP : IsAdmissibleScheduling P) (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) :
    IsIRR_UED P S_sub ↔ IsUED (lpvAssocΨ S_sub) := by
  rw [isIRR_UED_def]
  exact exists_congr fun β ↦ isIRR_UEDWith_iff_isUEDWith hP S_sub β

/-- Corollary (`\label{cor:lpv}` A): finite Hankel rank plus `IRR-UD` implies `IRR-UED`. -/
theorem isIRR_UED_of_finite_hankel_isIRR_UD {np m ny : ℕ} [NeZero np] {P : Set (Fin np → ℝ)}
    (hP : IsAdmissibleScheduling P) (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (hfin : Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub))) (hud : IsIRR_UD P S_sub) :
    IsIRR_UED P S_sub :=
  (isIRR_UED_iff_isUED hP S_sub).mpr
    (isUED_of_finite_hankel_isUD (lpvAssocΨ S_sub) hfin ((isIRR_UD_iff_isUD hP S_sub).mp hud))

/-- Corollary (`\label{cor:lpv}` B): existence of a GUES `LPVSSA` realization iff `IRR-UD` and
finite Hankel rank. -/
theorem exists_gues_lpv_iff {np m ny : ℕ} [NeZero np] {P : Set (Fin np → ℝ)}
    (hP : IsAdmissibleScheduling P)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) (hIRR : IsIRRWith P H S_sub) :
    (∃ (n : ℕ) (S : LPVSSA np m n ny), S.Realizes P H ∧ S.IsGUES P) ↔
      IsIRR_UD P S_sub ∧ Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub)) := by
  have heq : (∃ (n : ℕ) (S : LPVSSA np m n ny), S.Realizes P H ∧ S.IsGUES P) ↔
      (∃ (n : ℕ) (R : SLS (Fin np) n (np * ny) (Fin np × Fin m)),
        R.Realizes (lpvAssocΨ S_sub) ∧ R.IsGUES) := by
    refine ⟨fun ⟨n, S, hr, hg⟩ ↦ ⟨n, S.lpvAssocSLS,
      (S.realizes_iff_assocSLS hP.single_mem H S_sub hIRR).mp hr,
      (lpv_isGUES_iff_assocSLS S hP).mp hg⟩, fun ⟨n, R, hr, hg⟩ ↦ ⟨n, lpvOfSLS R, ?_, ?_⟩⟩
    · rwa [(lpvOfSLS R).realizes_iff_assocSLS hP.single_mem H S_sub hIRR, lpvAssocSLS_lpvOfSLS]
    · rwa [lpv_isGUES_iff_assocSLS (lpvOfSLS R) hP, lpvAssocSLS_lpvOfSLS]
  rw [heq, exists_gues_sls_iff, isIRR_UD_iff_isUD hP S_sub]

/-- Corollary (`\label{cor:lpv}` C forward): `IRR-UED` with rate `β` implies every minimal
`LPVSSA` realization is GUES with rate `β`. -/
theorem minimal_lpv_isGUESWith_of_isIRR_UEDWith {np m ny : ℕ} [NeZero np]
    {P : Set (Fin np → ℝ)} (hP : IsAdmissibleScheduling P)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (hIRR : IsIRRWith P H S_sub) {β : ℝ} (hued : IsIRR_UEDWith P S_sub β)
    {n : ℕ} (S : LPVSSA np m n ny) (hmin : S.IsMinimal P H) : S.IsGUESWith P β :=
  (lpv_isGUESWith_iff_assocSLS S hP β).mpr (minimal_sls_isGUESWith (lpvAssocΨ S_sub)
    ((isIRR_UEDWith_iff_isUEDWith hP S_sub β).mp hued) S.lpvAssocSLS
    ((S.isMinimal_iff_assocSLS hP.single_mem H S_sub hIRR).mp hmin))

/-- Corollary (`\label{cor:lpv}` C converse under finite Hankel rank): if
`hankelSpace (lpvAssocΨ S_sub)` is finite-dimensional and every minimal `LPVSSA` realization
is GUES with rate `β`, then `IsIRR_UEDWith P S_sub β`. -/
theorem isIRR_UEDWith_iff_minimal_isGUESWith {np m ny : ℕ} [NeZero np]
    {P : Set (Fin np → ℝ)} (hP : IsAdmissibleScheduling P)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) (hIRR : IsIRRWith P H S_sub)
    (hfin : Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub))) (β : ℝ) :
    IsIRR_UEDWith P S_sub β ↔
      ∀ {n : ℕ} (S : LPVSSA np m n ny), S.IsMinimal P H → S.IsGUESWith P β := by
  refine ⟨fun hued _ S hmin ↦
    minimal_lpv_isGUESWith_of_isIRR_UEDWith hP H S_sub hIRR hued S hmin, fun hall ↦ ?_⟩
  have hex : ∃ n : ℕ, ∃ S : LPVSSA np m n ny, S.Realizes P H :=
    (realizes_lpv_iff_finite_hankelSpace hP.single_mem H S_sub hIRR).mpr hfin
  classical
  let n₀ := Nat.find hex; obtain ⟨S₀, hS₀⟩ := Nat.find_spec hex
  have hmin : S₀.IsMinimal P H :=
    (LPVSSA.isMinimal_def S₀ P H).mpr ⟨hS₀, fun {n'} S' hS' ↦ Nat.find_min' hex ⟨S', hS'⟩⟩
  exact (isIRR_UEDWith_iff_isUEDWith hP S_sub β).mpr
    (sls_guesWith_implies_isUEDWith S₀.lpvAssocSLS (lpvAssocΨ S_sub)
      ((S₀.realizes_iff_assocSLS hP.single_mem H S_sub hIRR).mp hS₀)
      ((lpv_isGUESWith_iff_assocSLS S₀ hP β).mp (hall S₀ hmin)))

private lemma pow_two_add_pow_two_iff (a b : ℕ) :
    (∃ k : ℕ, 2 ^ a + 2 ^ b = 2 ^ k) ↔ a = b := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h ▸ ⟨a + 1, by rw [pow_succ]; ring⟩⟩
  by_contra hne
  have hlt : ∀ x y : ℕ, x < y → 2 ^ x + 2 ^ y = 2 ^ k → False := fun x y hxy hsum ↦ by
    have hk1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (hsum ▸ Nat.lt_add_of_pos_left (by positivity))
    have h2 : 2 ^ k < 2 ^ (y + 1) := by
      rw [← hsum, Nat.pow_succ, mul_two]
      exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega) hxy) _
    have hk2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2
    omega
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact hlt a b hab hk
  · exact hlt b a hba (by rw [add_comm, hk])

/-- Counterexample showing the converse of `\label{cor:lpv}`(C) fails without finite Hankel rank:
there exist `P` (`IsAdmissibleScheduling P`), `H`, and `S_sub` satisfying `IsIRRWith P H S_sub`
such that no finite-dimensional `LPVSSA` realization exists (so
`∀ S, S.IsMinimal P H → S.IsGUESWith P β` holds vacuously for any `β`), while
`¬ IsIRR_UED P S_sub`. -/
theorem irr_infinite_hankel_not_ued_counterexample :
    ∃ (H : List (↥(stdSimplexSet 1) × (Fin 1 → ℝ)) →
        (↥(stdSimplexSet 1) × (Fin 1 → ℝ)) → Fin 1 → ℝ)
      (S_sub : List (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
      IsIRRWith (stdSimplexSet 1) H S_sub ∧
      ¬ Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub)) ∧
      (∀ (β : ℝ) {n : ℕ} (S : LPVSSA 1 1 n 1),
        S.IsMinimal (stdSimplexSet 1) H → S.IsGUESWith (stdSimplexSet 1) β) ∧
      ¬ IsIRR_UED (stdSimplexSet 1) S_sub := by
  classical
  let P : Set (Fin 1 → ℝ) := stdSimplexSet 1
  let S_sub : List (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun w ↦
    if ∃ k : ℕ, w.length = 2 ^ k + 2 then 1 else 0
  let H : List (↥P × (Fin 1 → ℝ)) → (↥P × (Fin 1 → ℝ)) → Fin 1 → ℝ := fun pref _ ↦
    ∑ τ : Fin pref.length, S_sub (List.replicate (pref.length + 1 - τ.1) 0) *ᵥ (pref[τ.1]).2
  have hP_uniq : ∀ (N : ℕ) (p : Fin (N + 1) → ↥P),
      impulseWindow S_sub N (fun i ↦ (p i).1) = S_sub (List.replicate (N + 1) 0) :=
    fun N p ↦ by
      have hp0 : (fun i : Fin (N + 1) ↦ (p i).1) = fun _ ↦ Pi.single 0 (1 : ℝ) :=
        funext fun i ↦ by
          ext j; obtain rfl : j = 0 := Subsingleton.elim _ _
          simpa using ((mem_stdSimplexSet_iff _).mp (p i).2).2
      rw [hp0, impulseWindow_single, List.ofFn_const]
  have hIRR : IsIRRWith P H S_sub := by
    rw [isIRRWith_def]
    intro t ht p v
    have hlen : (seqPrefix t p v).length = t - 1 := seqPrefix_length t p v
    change H (seqPrefix t p v) (seqLast t p v ht) = _; dsimp only [H]
    refine Finset.sum_bij (fun τ _ ↦ ⟨τ.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun τ _ ↦ ⟨⟨τ.1, by omega⟩, Finset.mem_univ _, rfl⟩) fun τ _ ↦ ?_
    have hτ : τ.1 < t - 1 := hlen ▸ τ.isLt
    rw [hP_uniq, (congrArg (· + 1 - τ.1) hlen).trans
      (by omega : t - 1 + 1 - τ.1 = t - 1 - τ.1 + 1)]
    rw [seqPrefix_getElem]
  have hinf : ¬ Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub)) := fun hfin ↦ by
    let N := Module.finrank ℝ (hankelSpace (lpvAssocΨ S_sub)) + 1
    let g : Fin N → hankelSpace (lpvAssocΨ S_sub) := fun i ↦
      ⟨shift (List.replicate (2 ^ i.1) 0) (lpvAssocΨ S_sub (0, 0)), shift_mem_hankelSpace _ _ _⟩
    have hli : LinearIndependent ℝ g := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      have h0 := congrFun (congrArg (fun x ↦ x.1 (List.replicate (2 ^ j.1) 0)) hc)
        (finProdFinEquiv (0, 0))
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, g, shift_apply] at h0
      have hentry : ∀ i : Fin N,
          lpvAssocΨ S_sub (0, 0) (List.replicate (2 ^ i.1) 0 ++ List.replicate (2 ^ j.1) 0)
            (finProdFinEquiv (0, 0)) = if i = j then (1 : ℝ) else 0 := fun i ↦ by
        rw [lpvAssocΨ_apply]; dsimp only [S_sub]
        have hlen : ([(0 : Fin 1)] ++
            (List.replicate (2 ^ i.1) 0 ++ List.replicate (2 ^ j.1) 0) ++ [0]).length =
            2 ^ i.1 + 2 ^ j.1 + 2 := by
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
          omega
        by_cases hij : i = j
        · subst hij; simp only [ite_true]; split_ifs with h
          · rfl
          · exact False.elim (h ⟨i.1 + 1, by rw [hlen, pow_succ]; ring⟩)
        · have hne : ¬ ∃ k : ℕ, 2 ^ i.1 + 2 ^ j.1 = 2 ^ k := by
            rw [pow_two_add_pow_two_iff]; exact Fin.val_ne_of_ne hij
          simp [hne, hij]
      simp_rw [hentry, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        at h0
      exact h0
    have hle := hli.fintype_card_le_finrank; simp [N] at hle
  refine ⟨H, S_sub, hIRR, hinf, fun β n S hmin ↦ False.elim (hinf
    ((realizes_lpv_iff_finite_hankelSpace (isAdmissibleScheduling_stdSimplexSet 1).single_mem
      H S_sub hIRR).mp ⟨n, S, hmin.realizes⟩)), ?_⟩
  rw [isIRR_UED_def]
  rintro ⟨β, hβ⟩
  rw [isIRR_UEDWith_def] at hβ
  obtain ⟨hβ0, hβ1, Ced, _, hbd⟩ := hβ
  have hpow : Filter.Tendsto (fun r : ℕ ↦ 2 ^ r + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by
      have : r < 2 ^ r := Nat.lt_pow_self (by omega : 1 < 2); omega⟩
  have htend : Filter.Tendsto (fun r : ℕ ↦ Ced * β ^ (2 ^ r + 1)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).comp hpow).const_mul Ced
  rw [Metric.tendsto_atTop] at htend; obtain ⟨r, hr⟩ := htend (1 / 2) (by norm_num)
  have h1 := hr r le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (pow_nonneg hβ0.le _))] at h1
  let p : Fin (2 ^ r + 2) → ↥P := fun _ ↦ ⟨Pi.single 0 1, single_mem_stdSimplexSet 0⟩
  have hwin : l2Norm (impulseWindow S_sub (2 ^ r + 1) (fun i ↦ (p i).1)) = 1 := by
    rw [hP_uniq (2 ^ r + 1) p]
    have hmatch : S_sub (List.replicate (2 ^ r + 1 + 1) 0) = 1 := by
      dsimp only [S_sub]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨r, by simp⟩)
    rw [hmatch, l2Norm_one]
  linarith [hbd (2 ^ r) p]

end IRRDecay

end

end Papers.arxiv_2607_03849
