module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, Saurav
   Samantaray, "Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the
   Anelastic Limit of the Isentropic Euler Equations with Gravity", arXiv:2604.11573,
   https://arxiv.org/abs/2604.11573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11573.HigherOrderTime

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

/-!
# Weak and Strong Asymptotic Consistency of Higher-Order IMEX-RK Schemes

Formalization of the asymptotic consistency results in Sections 3.2 and 3.3 of Artiano, Ranocha,
and Samantaray, *Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the
Anelastic Limit of the Isentropic Euler Equations with Gravity* (`arXiv:2604.11573`):

- `higherOrder_weak_asymptotic_consistency_of_dirk`, `higherOrder_weak_asymptotic_consistency`, and
  `higherOrder_weak_asymptotic_consistency_of_typeCK`: single-step weak asymptotic consistency for
  both Type-A and Type-CK DIRK-GSA schemes (covering `ARS(1,1,1)`, `DP-A(1,2,1)`, and
  `DP2-A(2,4,2)`) starting from well-prepared initial data;
- `higherOrder_strong_asymptotic_consistency_two_steps`: two-step strong asymptotic consistency
  for Type-A DIRK-GSA schemes starting from ill-prepared initial data
  with matching total leading mass $\int_\Omega \rho^n_{(0)} = \int_\Omega \rho_{\mathrm{eq}}$;
- `typeCK_first_stage_not_projected`: remark in Section 3.3 showing that Type-CK schemes fail to
  project stage $0$ onto $\rho_{\mathrm{eq}}$ when $\rho^n_{(0)} \neq \rho_{\mathrm{eq}}$.

## Main declarations

- `Papers.arxiv_2604_11573.higherOrder_weak_asymptotic_consistency_of_dirk`.
- `Papers.arxiv_2604_11573.higherOrder_weak_asymptotic_consistency`.
- `Papers.arxiv_2604_11573.higherOrder_weak_asymptotic_consistency_of_typeCK`.
- `Papers.arxiv_2604_11573.higherOrder_strong_asymptotic_consistency_two_steps`.
- `Papers.arxiv_2604_11573.typeCK_first_stage_not_projected`.

## Source correspondence

- `ex_article.tex`:
  - Section 3.2 (`ex_article.tex:520–525`): weak asymptotic consistency for Type-A and Type-CK
    DIRK-GSA schemes.
  - Section 3.3 (`ex_article.tex:566–597`): strong asymptotic consistency after two time steps
    for Type-A schemes and failure of single-stage density projection for Type-CK schemes.

## Formalization Notes

- Section 3.3 (`ex_article.tex:566–594`): strong asymptotic consistency requires conservation of
  total leading mass $\int_\Omega \rho^n_{(0)} = \int_\Omega \rho_{\mathrm{eq}}$ on the periodic
  or no-flux domain $\Omega$ (in addition to `\label{def:illprep_id}`) to fix the integration
  constant $K = 1$ in $\rho^k_{(0)} = K \rho_{\mathrm{eq}}$; see `AsymptoticLimit.lean` for an
  explicit counterexample when this hypothesis is omitted.
-/

open MeasureTheory
open scoped Gradient

namespace Papers.arxiv_2604_11573

public section

section HigherOrderAsymptotics

variable {d s : ℕ}

private lemma isOpen_image_boxOpen {n : ℕ} (a' b' : Fin (n + 1) → ℝ) :
    IsOpen (WithLp.toLp 2 '' Set.pi Set.univ fun i ↦ Set.Ioo (a' i) (b' i)) := by
  let eL : (Fin (n + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearEquiv
  have hpre :
      (WithLp.toLp 2 '' Set.pi Set.univ fun i ↦ Set.Ioo (a' i) (b' i)) =
        eL.symm ⁻¹' (Set.pi Set.univ fun i ↦ Set.Ioo (a' i) (b' i)) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨eL.symm y, hy, eL.apply_symm_apply y⟩
  rw [hpre]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage eL.symm.continuous

private lemma image_Icc_subset_boxOpen {n : ℕ} {a' a b b' : Fin (n + 1) → ℝ}
    (ha'a : ∀ i, a' i < a i) (hbb' : ∀ i, b i < b' i) :
    WithLp.toLp 2 '' Set.Icc a b ⊆
      WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, fun i _ ↦ ⟨lt_of_lt_of_le (ha'a i) (hx.1 i), lt_of_le_of_lt (hx.2 i) (hbb' i)⟩, rfl⟩

/-- Weak asymptotic consistency for any DIRK-GSA scheme satisfying $a_{k,k} \neq 0$ for all
$k > 0$ (covering both Type-A and Type-CK schemes such as `ARS(1,1,1)`): starting from
well-prepared data $(\rho^n, \mathbf{u}^n)$ on an open box
$U = \prod_{i=1}^{d+1} (a'_i, b'_i)$ containing $\Omega = \prod_{i=1}^{d+1} [a_i, b_i]$, after a
single time step $t^n \to t^{n+1}$ every stage satisfies $\rho^k_{(0)} = \rho_{\mathrm{eq}}$ and
$\nabla \cdot (\rho^k_{(0)} \mathbf{u}^k_{(0)}) = 0$, so $(\rho^{n+1}, \mathbf{u}^{n+1})$ is
well-prepared and satisfies the consistent higher-order IMEX-RK discretization of the
variable-density anelastic limit system (`\label{eq:ane_lim_div}`–`\label{eq:ane_lim_mom}`). -/
theorem higherOrder_weak_asymptotic_consistency_of_dirk
    {T : IMEXButcherTableau (s + 1)}
    (hdiag_succ : ∀ k : Fin (s + 1), k ≠ 0 → T.implicit.matrix k k ≠ 0)
    {γ dt : ℝ} (hdt : dt ≠ 0)
    {a' a b b' : Fin (d + 1) → ℝ}
    (ha'a : ∀ i, a' i < a i) (hlt : ∀ i, a i < b i) (hbb' : ∀ i, b i < b' i)
    {φ ρeq : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀ₙ u₁ₙ u₀ₙ₁ u₁ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀stg : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hwp_n : IsWellPrepared
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ uₙ ρ₀ₙ ρ₂ₙ u₀ₙ u₁ₙ)
    (hdec_rho : ∀ ε x, ρₙ₁ ε x = ρ₀ₙ₁ x + ε ^ 2 * ρ₂ₙ₁ x)
    (hdec_u : ∀ ε x, uₙ₁ ε x = u₀ₙ₁ x + ε • u₁ₙ₁ x)
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      0 < ρeq x)
    (hρeq_cont : ContinuousOn ρeq
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i))))
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      DifferentiableAt ℝ ρeq x)
    (hρeq_hb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHydrostaticBalance γ φ ρeq x)
    (hρeq_lhb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsLinearHydrostaticBalance ρeq ρeq x)
    (hρ₀stg_diff : ∀ k x,
      x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
        DifferentiableAt ℝ (ρ₀stg k) x)
    (hq_c1 : ∀ k x, x ∈ WithLp.toLp 2 '' Set.Icc a b →
      ContDiffAt ℝ 1 (fun y ↦ ρ₀stg k y • u₀stg k y) x)
    (hbc : ∀ k,
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hlim : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
        ρ₀stg ρ₂stg u₀stg x) :
    IsWellPrepared (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ₁ uₙ₁ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ₁ u₁ₙ₁ ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0 ∧
      ρ₀ₙ₁ x • u₀ₙ₁ x = ρ₀ₙ x • u₀ₙ x -
        dt • ∑ ℓ ∈ Finset.univ.filter (· < Fin.last s),
          T.explicit.matrix (Fin.last s) ℓ •
            (tensorDivergence (ρ₀stg ℓ) (u₀stg ℓ) x +
              (∇ (fun y ↦ ρ₂stg ℓ y * isentropicPressureDeriv γ (ρ₀stg ℓ y)) x +
                ρ₂stg ℓ x • ∇ φ x) -
              (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) -
        dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ Fin.last s),
          T.implicit.matrix (Fin.last s) ℓ •
            (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) := by
  let boxOpen : Set (Fin (d + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a' i) (b' i)
  let U := WithLp.toLp 2 '' boxOpen
  let Ω := WithLp.toLp 2 '' Set.Icc a b
  let eL : (Fin (d + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearEquiv
  have hU_open : IsOpen U := isOpen_image_boxOpen a' b'
  have hΩU : Ω ⊆ U := image_Icc_subset_boxOpen ha'a hbb'
  have hρeq_box_cont : ContinuousOn
      (fun x : Fin (d + 1) → ℝ ↦ ρeq (WithLp.toLp 2 x)) (Set.Icc a b) :=
    (hρeq_cont.mono hΩU).comp eL.continuous.continuousOn fun x hx ↦ ⟨x, hx, rfl⟩
  have hρ₀ₙ_int :
      IntegrableOn (fun x : Fin (d + 1) → ℝ ↦ ρ₀ₙ (WithLp.toLp 2 x)) (Set.Icc a b) := by
    refine hρeq_box_cont.integrableOn_Icc.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
    exact (hwp_n.2.2.1 _ (hΩU ⟨x, hx, rfl⟩)).symm
  have hmass_init :
      (∫ x in Set.Icc a b, ρ₀ₙ (WithLp.toLp 2 x)) =
      (∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x)) :=
    setIntegral_congr_fun measurableSet_Icc fun x hx ↦ hwp_n.2.2.1 _ (hΩU ⟨x, hx, rfl⟩)
  by_cases ha0 : T.implicit.matrix 0 0 ≠ 0
  · have hdiag : ∀ k : Fin (s + 1), T.implicit.matrix k k ≠ 0 := fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact ha0
      · exact hdiag_succ k hk0
    obtain ⟨hρ_stg, hρ_n1⟩ := higherOrder_stage_density_eq_rhoeq hdiag ha'a hlt hbb'
      hρeq_pos hρeq_cont hρeq_diff hρeq_hb hρeq_lhb hρ₀ₙ_int hmass_init
      hρ₀stg_diff hq_c1 hbc hlim
    obtain ⟨_, hdiv_n1⟩ := higherOrder_stage_divergence_eq_zero hdiag hdt hU_open
      hwp_n.2.2.1 hρ_stg hlim
    refine ⟨⟨hdec_rho, hdec_u, hρ_n1, hdiv_n1⟩, fun x hx ↦ ⟨hdiv_n1 x hx, ?_⟩⟩
    have hmom := (hlim x hx).2.2.1 (Fin.last s)
    rwa [← (hlim x hx).2.2.2.1, ← (hlim x hx).2.2.2.2.2] at hmom
  · push Not at ha0
    have h0_ρ : ∀ x ∈ U, ρ₀stg 0 x = ρeq x := by
      intro x hx
      have hm := (hlim x hx).2.1 0
      have hf0 : Finset.univ.filter (· ≤ (0 : Fin (s + 1))) = {0} := by ext ℓ; simp
      rw [hf0, Finset.sum_singleton, ha0, zero_mul, mul_zero, sub_zero] at hm
      rw [hm, hwp_n.2.2.1 x hx]
    have h0_div : ∀ x ∈ U, divergence (fun y ↦ ρ₀stg 0 y • u₀stg 0 y) x = 0 := by
      intro x hx
      have hev : (fun y ↦ ρ₀stg 0 y • u₀stg 0 y) =ᶠ[nhds x] (fun y ↦ ρ₀ₙ y • u₀ₙ y) := by
        refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds hx) fun y hy ↦ ?_
        have hm := (hlim y hy).2.2.1 0
        have hf0_lt : Finset.univ.filter (· < (0 : Fin (s + 1))) = ∅ := by ext ℓ; simp
        have hf0_le : Finset.univ.filter (· ≤ (0 : Fin (s + 1))) = {0} := by ext ℓ; simp
        rw [hf0_lt, hf0_le, Finset.sum_empty, smul_zero, sub_zero,
          Finset.sum_singleton, ha0, zero_smul, smul_zero, sub_zero] at hm
        exact hm
      have hdiv_eq : divergence (fun y ↦ ρ₀stg 0 y • u₀stg 0 y) x =
          divergence (fun y ↦ ρ₀ₙ y • u₀ₙ y) x := by
        simp only [divergence_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hev_i : (fun y ↦ (ρ₀stg 0 y • u₀stg 0 y).ofLp i) =ᶠ[nhds x]
            (fun y ↦ (ρ₀ₙ y • u₀ₙ y).ofLp i) :=
          hev.fun_comp (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v.ofLp i)
        rw [hev_i.fderiv_eq]
      rw [hdiv_eq, hwp_n.2.2.2 x hx]
    have hstages_nat : ∀ n : ℕ, ∀ (hn : n < s + 1), ∀ x ∈ U, ρ₀stg ⟨n, hn⟩ x = ρeq x := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        cases n with
        | zero => exact h0_ρ
        | succ m =>
          let k : Fin (s + 1) := ⟨m + 1, hn⟩
          have hk0 : k ≠ 0 := by simp [k, Fin.ext_iff]
          exact higherOrder_stage_density_step k (hdiag_succ k hk0) ha'a hlt hbb' hρeq_pos
            hρeq_cont hρeq_diff hρeq_hb hρeq_lhb hρ₀ₙ_int hmass_init (hρ₀stg_diff k) hq_c1
            hbc hlim fun ℓ hℓ ↦ ih ℓ.1 hℓ ℓ.2
    have hρ_stg : ∀ k : Fin (s + 1), ∀ x ∈ U, ρ₀stg k x = ρeq x :=
      fun k ↦ hstages_nat k.1 k.2
    have hρ_n1 : ∀ x ∈ U, ρ₀ₙ₁ x = ρeq x := fun x hx ↦ by
      rw [(hlim x hx).2.2.2.1, hρ_stg (Fin.last s) x hx]
    have hdiv_nat : ∀ n : ℕ, ∀ (hn : n < s + 1), ∀ x ∈ U,
        divergence (fun y ↦ ρ₀stg ⟨n, hn⟩ y • u₀stg ⟨n, hn⟩ y) x = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        cases n with
        | zero => exact h0_div
        | succ m =>
          let k : Fin (s + 1) := ⟨m + 1, hn⟩
          have hk0 : k ≠ 0 := by simp [k, Fin.ext_iff]
          exact higherOrder_stage_divergence_step k (hdiag_succ k hk0) hdt hwp_n.2.2.1
            (hρ_stg k) hlim fun ℓ hℓ ↦ ih ℓ.1 hℓ ℓ.2
    have hdiv_n1 : ∀ x ∈ U, divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0 := by
      intro x hx
      have hev : (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) =ᶠ[nhds x]
          (fun y ↦ ρ₀stg (Fin.last s) y • u₀stg (Fin.last s) y) := by
        refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds hx) fun y hy ↦ ?_
        rw [(hlim y hy).2.2.2.1, (hlim y hy).2.2.2.2.2]
      have hdiv_congr : divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x =
          divergence (fun y ↦ ρ₀stg (Fin.last s) y • u₀stg (Fin.last s) y) x := by
        simp only [divergence_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hev_i : (fun y ↦ (ρ₀ₙ₁ y • u₀ₙ₁ y).ofLp i) =ᶠ[nhds x]
            (fun y ↦ (ρ₀stg (Fin.last s) y • u₀stg (Fin.last s) y).ofLp i) :=
          hev.fun_comp (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v.ofLp i)
        rw [hev_i.fderiv_eq]
      rw [hdiv_congr]
      exact hdiv_nat s (Nat.lt_succ_self s) x hx
    refine ⟨⟨hdec_rho, hdec_u, hρ_n1, hdiv_n1⟩, fun x hx ↦ ⟨hdiv_n1 x hx, ?_⟩⟩
    have hmom := (hlim x hx).2.2.1 (Fin.last s)
    rwa [← (hlim x hx).2.2.2.1, ← (hlim x hx).2.2.2.2.2] at hmom

/-- Proposition in Section 3.2 (Weak asymptotic consistency of higher-order Type-A DIRK-GSA
schemes): specialization of `higherOrder_weak_asymptotic_consistency_of_dirk` to Type-A tableaux. -/
theorem higherOrder_weak_asymptotic_consistency
    {T : IMEXButcherTableau (s + 1)}
    (hdirk : T.IsDIRKExplicit)
    (htypeA : IsTypeAIMEX T)
    {γ dt : ℝ} (hdt : dt ≠ 0)
    {a' a b b' : Fin (d + 1) → ℝ}
    (ha'a : ∀ i, a' i < a i) (hlt : ∀ i, a i < b i) (hbb' : ∀ i, b i < b' i)
    {φ ρeq : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀ₙ u₁ₙ u₀ₙ₁ u₁ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀stg : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hwp_n : IsWellPrepared
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ uₙ ρ₀ₙ ρ₂ₙ u₀ₙ u₁ₙ)
    (hdec_rho : ∀ ε x, ρₙ₁ ε x = ρ₀ₙ₁ x + ε ^ 2 * ρ₂ₙ₁ x)
    (hdec_u : ∀ ε x, uₙ₁ ε x = u₀ₙ₁ x + ε • u₁ₙ₁ x)
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      0 < ρeq x)
    (hρeq_cont : ContinuousOn ρeq
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i))))
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      DifferentiableAt ℝ ρeq x)
    (hρeq_hb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHydrostaticBalance γ φ ρeq x)
    (hρeq_lhb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsLinearHydrostaticBalance ρeq ρeq x)
    (hρ₀stg_diff : ∀ k x,
      x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
        DifferentiableAt ℝ (ρ₀stg k) x)
    (hq_c1 : ∀ k x, x ∈ WithLp.toLp 2 '' Set.Icc a b →
      ContDiffAt ℝ 1 (fun y ↦ ρ₀stg k y • u₀stg k y) x)
    (hbc : ∀ k,
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hlim : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
        ρ₀stg ρ₂stg u₀stg x) :
    IsWellPrepared (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ₁ uₙ₁ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ₁ u₁ₙ₁ ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0 ∧
      ρ₀ₙ₁ x • u₀ₙ₁ x = ρ₀ₙ x • u₀ₙ x -
        dt • ∑ ℓ ∈ Finset.univ.filter (· < Fin.last s),
          T.explicit.matrix (Fin.last s) ℓ •
            (tensorDivergence (ρ₀stg ℓ) (u₀stg ℓ) x +
              (∇ (fun y ↦ ρ₂stg ℓ y * isentropicPressureDeriv γ (ρ₀stg ℓ y)) x +
                ρ₂stg ℓ x • ∇ φ x) -
              (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) -
        dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ Fin.last s),
          T.implicit.matrix (Fin.last s) ℓ •
            (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) :=
  higherOrder_weak_asymptotic_consistency_of_dirk
    (fun k _ ↦ (isTypeAIMEX_iff_diag_ne_zero_of_dirk hdirk.1).mp htypeA k)
    hdt ha'a hlt hbb' hwp_n hdec_rho hdec_u hρeq_pos hρeq_cont hρeq_diff hρeq_hb hρeq_lhb
    hρ₀stg_diff hq_c1 hbc hlim

/-- Weak asymptotic consistency for Type-CK DIRK schemes (such as `ARS(1,1,1)` in
`\label{eq:ars_dp}`). -/
theorem higherOrder_weak_asymptotic_consistency_of_typeCK
    {T : IMEXButcherTableau (s + 2)}
    (hdirk : T.IsDIRKExplicit)
    (htypeCK : IsTypeCKIMEX T)
    {γ dt : ℝ} (hdt : dt ≠ 0)
    {a' a b b' : Fin (d + 1) → ℝ}
    (ha'a : ∀ i, a' i < a i) (hlt : ∀ i, a i < b i) (hbb' : ∀ i, b i < b' i)
    {φ ρeq : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀ₙ u₁ₙ u₀ₙ₁ u₁ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀stg ρ₂stg : Fin (s + 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀stg : Fin (s + 2) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hwp_n : IsWellPrepared
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ uₙ ρ₀ₙ ρ₂ₙ u₀ₙ u₁ₙ)
    (hdec_rho : ∀ ε x, ρₙ₁ ε x = ρ₀ₙ₁ x + ε ^ 2 * ρ₂ₙ₁ x)
    (hdec_u : ∀ ε x, uₙ₁ ε x = u₀ₙ₁ x + ε • u₁ₙ₁ x)
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      0 < ρeq x)
    (hρeq_cont : ContinuousOn ρeq
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i))))
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      DifferentiableAt ℝ ρeq x)
    (hρeq_hb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHydrostaticBalance γ φ ρeq x)
    (hρeq_lhb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsLinearHydrostaticBalance ρeq ρeq x)
    (hρ₀stg_diff : ∀ k x,
      x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
        DifferentiableAt ℝ (ρ₀stg k) x)
    (hq_c1 : ∀ k x, x ∈ WithLp.toLp 2 '' Set.Icc a b →
      ContDiffAt ℝ 1 (fun y ↦ ρ₀stg k y • u₀stg k y) x)
    (hbc : ∀ k,
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hlim : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
        ρ₀stg ρ₂stg u₀stg x) :
    IsWellPrepared (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ₁ uₙ₁ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ₁ u₁ₙ₁ ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0 ∧
      ρ₀ₙ₁ x • u₀ₙ₁ x = ρ₀ₙ x • u₀ₙ x -
        dt • ∑ ℓ ∈ Finset.univ.filter (· < Fin.last (s + 1)),
          T.explicit.matrix (Fin.last (s + 1)) ℓ •
            (tensorDivergence (ρ₀stg ℓ) (u₀stg ℓ) x +
              (∇ (fun y ↦ ρ₂stg ℓ y * isentropicPressureDeriv γ (ρ₀stg ℓ y)) x +
                ρ₂stg ℓ x • ∇ φ x) -
              (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) -
        dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ Fin.last (s + 1)),
          T.implicit.matrix (Fin.last (s + 1)) ℓ •
            (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) := by
  have hdiag_succ : ∀ k : Fin (s + 2), k ≠ 0 → T.implicit.matrix k k ≠ 0 := by
    intro k hk0
    have hsub_tri : (T.implicit.matrix.submatrix Fin.succ Fin.succ).IsLowerTriangular := by
      intro i j hij
      exact hdirk.1 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    have hunit : IsUnit (T.implicit.matrix.submatrix Fin.succ Fin.succ).det := htypeCK.2
    rw [Matrix.det_of_isLowerTriangular _ hsub_tri, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff] at hunit
    obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.mpr hk0
    exact hunit m (Finset.mem_univ m)
  exact higherOrder_weak_asymptotic_consistency_of_dirk hdiag_succ hdt ha'a hlt hbb'
    hwp_n hdec_rho hdec_u hρeq_pos hρeq_cont hρeq_diff hρeq_hb hρeq_lhb
    hρ₀stg_diff hq_c1 hbc hlim

/-- Proposition in Section 3.3 (Strong asymptotic consistency after two time steps for Type-A
DIRK-GSA schemes): starting from **ill-prepared** initial data $(\rho^n, \mathbf{u}^n)$ with
matching total leading mass $\int_\Omega \rho^n_{(0)} =
\int_\Omega \rho_{\mathrm{eq}}$, after Step 1 ($t^n \to t^{n+1}$) the density becomes
well-prepared ($\rho^{n+1}_{(0)} = \rho_{\mathrm{eq}}$), and after Step 2 ($t^{n+1} \to
t^{n+2}$) the full state $(\rho^{n+2}, \mathbf{u}^{n+2})$ is **well-prepared** and reduces to a
consistent discretization of the variable-density
anelastic limit system (`\label{eq:ane_lim_div}`–`\label{eq:ane_lim_mom}`). -/
theorem higherOrder_strong_asymptotic_consistency_two_steps
    {T : IMEXButcherTableau (s + 1)}
    (hdirk : T.IsDIRKExplicit)
    (htypeA : IsTypeAIMEX T)
    {γ dt : ℝ} (hdt : dt ≠ 0)
    {a' a b b' : Fin (d + 1) → ℝ}
    (ha'a : ∀ i, a' i < a i) (hlt : ∀ i, a i < b i) (hbb' : ∀ i, b i < b' i)
    {φ ρeq : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρₙ ρₙ₂ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {uₙ uₙ₂ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ ρ₀ₙ₂ ρ₂ₙ₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀ₙ u₁ₙ u₀ₙ₁ u₀ₙ₂ u₁ₙ₂ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀stg₁ ρ₂stg₁ ρ₀stg₂ ρ₂stg₂ : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀stg₁ u₀stg₂ : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hill_n : IsIllPrepared a b ρₙ uₙ ρ₀ₙ ρ₂ₙ u₀ₙ u₁ₙ)
    (hdec_rho₂ : ∀ ε x, ρₙ₂ ε x = ρ₀ₙ₂ x + ε ^ 2 * ρ₂ₙ₂ x)
    (hdec_u₂ : ∀ ε x, uₙ₂ ε x = u₀ₙ₂ x + ε • u₁ₙ₂ x)
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      0 < ρeq x)
    (hρeq_cont : ContinuousOn ρeq
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i))))
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      DifferentiableAt ℝ ρeq x)
    (hρeq_hb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHydrostaticBalance γ φ ρeq x)
    (hρeq_lhb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsLinearHydrostaticBalance ρeq ρeq x)
    (hmass_init :
      (∫ x in Set.Icc a b, ρ₀ₙ (WithLp.toLp 2 x)) =
      (∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x)))
    (hρ₀stg₁_diff : ∀ k x,
      x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
        DifferentiableAt ℝ (ρ₀stg₁ k) x)
    (hρ₀stg₂_diff : ∀ k x,
      x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
        DifferentiableAt ℝ (ρ₀stg₂ k) x)
    (hq₁_c1 : ∀ k x, x ∈ WithLp.toLp 2 '' Set.Icc a b →
      ContDiffAt ℝ 1 (fun y ↦ ρ₀stg₁ k y • u₀stg₁ k y) x)
    (hq₂_c1 : ∀ k x, x ∈ WithLp.toLp 2 '' Set.Icc a b →
      ContDiffAt ℝ 1 (fun y ↦ ρ₀stg₂ k y • u₀stg₂ k y) x)
    (hbc₁ : ∀ k,
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hbc₂ : ∀ k,
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hlim₁ : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
        ρ₀stg₁ ρ₂stg₁ u₀stg₁ x)
    (hlim₂ : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ₁ ρ₀ₙ₂ ρ₂ₙ₂ u₀ₙ₁ u₀ₙ₂
        ρ₀stg₂ ρ₂stg₂ u₀stg₂ x) :
    (∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)), ρ₀ₙ₁ x = ρeq x) ∧
    IsWellPrepared (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ₂ uₙ₂ ρ₀ₙ₂ ρ₂ₙ₂ u₀ₙ₂ u₁ₙ₂ ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      divergence (fun y ↦ ρ₀ₙ₂ y • u₀ₙ₂ y) x = 0 ∧
      ρ₀ₙ₂ x • u₀ₙ₂ x = ρ₀ₙ₁ x • u₀ₙ₁ x -
        dt • ∑ ℓ ∈ Finset.univ.filter (· < Fin.last s),
          T.explicit.matrix (Fin.last s) ℓ •
            (tensorDivergence (ρ₀stg₂ ℓ) (u₀stg₂ ℓ) x +
              (∇ (fun y ↦ ρ₂stg₂ ℓ y * isentropicPressureDeriv γ (ρ₀stg₂ ℓ y)) x +
                ρ₂stg₂ ℓ x • ∇ φ x) -
              (∇ (ρ₂stg₂ ℓ) x - (ρ₂stg₂ ℓ x / ρeq x) • ∇ ρeq x)) -
        dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ Fin.last s),
          T.implicit.matrix (Fin.last s) ℓ •
            (∇ (ρ₂stg₂ ℓ) x - (ρ₂stg₂ ℓ x / ρeq x) • ∇ ρeq x)) := by
  let boxOpen : Set (Fin (d + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a' i) (b' i)
  let U := WithLp.toLp 2 '' boxOpen
  let eL : (Fin (d + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearEquiv
  have hU_open : IsOpen U := isOpen_image_boxOpen a' b'
  have hΩU : WithLp.toLp 2 '' Set.Icc a b ⊆ U := image_Icc_subset_boxOpen ha'a hbb'
  have hdiag : ∀ k : Fin (s + 1), T.implicit.matrix k k ≠ 0 :=
    (isTypeAIMEX_iff_diag_ne_zero_of_dirk hdirk.1).mp htypeA
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hρ₀ₙ_int :
      IntegrableOn (fun x : Fin (d + 1) → ℝ ↦ ρ₀ₙ (WithLp.toLp 2 x)) (Set.Icc a b) :=
    hill_n.2.2.1.integrable one_le_two
  -- Step 1 (tⁿ → tⁿ⁺¹): project ρ₀ₙ₁ onto ρeq on U
  obtain ⟨_, hρ_n1⟩ := higherOrder_stage_density_eq_rhoeq hdiag ha'a hlt hbb'
    hρeq_pos hρeq_cont hρeq_diff hρeq_hb hρeq_lhb hρ₀ₙ_int hmass_init
    hρ₀stg₁_diff hq₁_c1 hbc₁ hlim₁
  -- Step 2 (tⁿ⁺¹ → tⁿ⁺²): project both ρ₀ₙ₂ onto ρeq and ∇·(ρ₀ₙ₂ u₀ₙ₂) onto 0 on U
  have hρeq_box_cont : ContinuousOn
      (fun x : Fin (d + 1) → ℝ ↦ ρeq (WithLp.toLp 2 x)) (Set.Icc a b) :=
    (hρeq_cont.mono hΩU).comp eL.continuous.continuousOn fun x hx ↦ ⟨x, hx, rfl⟩
  have hρ₀ₙ₁_int : IntegrableOn
      (fun x : Fin (d + 1) → ℝ ↦ ρ₀ₙ₁ (WithLp.toLp 2 x)) (Set.Icc a b) := by
    refine hρeq_box_cont.integrableOn_Icc.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
    exact (hρ_n1 _ (hΩU ⟨x, hx, rfl⟩)).symm
  have hmass_n1 :
      (∫ x in Set.Icc a b, ρ₀ₙ₁ (WithLp.toLp 2 x)) =
      (∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x)) :=
    setIntegral_congr_fun measurableSet_Icc fun x hx ↦ hρ_n1 _ (hΩU ⟨x, hx, rfl⟩)
  obtain ⟨hρ_stg₂, hρ_n2⟩ := higherOrder_stage_density_eq_rhoeq hdiag ha'a hlt hbb'
    hρeq_pos hρeq_cont hρeq_diff hρeq_hb hρeq_lhb hρ₀ₙ₁_int hmass_n1
    hρ₀stg₂_diff hq₂_c1 hbc₂ hlim₂
  obtain ⟨_, hdiv_n2⟩ := higherOrder_stage_divergence_eq_zero hdiag hdt hU_open
    hρ_n1 hρ_stg₂ hlim₂
  refine ⟨hρ_n1, ⟨hdec_rho₂, hdec_u₂, hρ_n2, hdiv_n2⟩, fun x hx ↦ ⟨hdiv_n2 x hx, ?_⟩⟩
  have hmom := (hlim₂ x hx).2.2.1 (Fin.last s)
  rwa [← (hlim₂ x hx).2.2.2.1, ← (hlim₂ x hx).2.2.2.2.2] at hmom

/-- Remark in Section 3.3: for any Type-CK IMEX-RK tableau, $a_{0,0} = 0$,
so starting from ill-prepared data $\rho^n_{(0)} \neq \rho_{\mathrm{eq}}$ the first stage equation
forces $\rho^0_{(0)} = \rho^n_{(0)}$ directly, failing to project stage $0$ onto
$\rho_{\mathrm{eq}}$. -/
theorem typeCK_first_stage_not_projected
    {T : IMEXButcherTableau (s + 2)} (hck : IsTypeCKIMEX T)
    {γ dt : ℝ} {φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ₙ u₀ₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀stg ρ₂stg : Fin (s + 2) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀stg : Fin (s + 2) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hlim : IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
      ρ₀stg ρ₂stg u₀stg x) :
    ρ₀stg 0 x = ρ₀ₙ x := by
  have hm := hlim.2.1 0
  have hf0 : Finset.univ.filter (· ≤ (0 : Fin (s + 2))) = {(0 : Fin (s + 2))} := by
    ext ℓ
    simp
  rw [hf0, Finset.sum_singleton, hck.1 0, zero_mul, mul_zero, sub_zero] at hm
  exact hm

end HigherOrderAsymptotics

end

end Papers.arxiv_2604_11573
