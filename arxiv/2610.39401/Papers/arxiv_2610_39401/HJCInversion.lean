module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, Efe Serbest, "Pöschl-Teller type of Jaynes-Cummings Hamiltonians: SUSY
   transformations", arXiv:2610.39401 (v1), https://arxiv.org/abs/2610.39401v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39401.HyperbolicPT

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Atomic Inversion for Hyperbolic Pöschl–Teller Jaynes–Cummings Hamiltonians

Formalization of §3.3 (`lines 920–1017`) of `arXiv:2610.39401v1` under standard Lean axioms:
Fock dressed decompositions (`\ref{phys12h}`), `k`-partner hJC evolution (`\ref{phys12hh}`),
exact Fock atomic inversion (`\ref{wnh}`, `\ref{wnh1}`), resonant case and generalized Rabi
frequency, and Klauder–Perelomov coherent-state evolution and finite-sum inversion
(`\ref{cohh}`, `\ref{wa}`).

## Main declarations

* `hjcPartnerDetuning`, `hjcInitialFock`, `hjcDressedNorm`, `hjcDressedLp`,
  `hjcInitialFock_eq_dressed_sub`, `hjcSmoothInitialFock_eq_dressed_sub`.
* `hjcFockEvolution`, `hjcFockEvolution_zero`, `hjcFockEvolution_eq_dressed`,
  `hjcSmoothEvolution`, `hjcSmoothEvolution_hasDerivAt`.
* `hjcAtomicInversion`, `hjcAtomicInversion_eq`, `abs_hjcAtomicInversion_le_one`,
  `hjcAtomicInversion_resonant_zero`, `hjcRabiFreq`.
* `hjcCoherentInitial`, `hjcCoherentEvolution`, `hjcCoherentInversion`,
  `hjcCoherentInversion_eq_inner`, `abs_hjcCoherentInversion_le_one`.

## Source correspondence

- `26_JC_PT_29octubre_arxiv.tex` §3.3 (`lines 920–1017`): `\ref{phys12h}` (`lines 925–932`,
  all `n < ℓ`), `\ref{phys12hh}` (`lines 933–938`), `\ref{wnh}`–`\ref{wnh1}` (`lines 940–949`),
  resonant limit (`line 952`), Rabi frequency (`lines 956–961`), and `\ref{cohh}`/`\ref{wa}`
  (`lines 966–1000`) truncated to the bound-state range `n < ℓ + k` (`Finset.range (ℓ + k)`),
  matching `W_ℓ^n(t, k, δ)` in `fig4a.pdf`/`fig4b.pdf` rather than the formal `∞` limits and
  `W_{ℓ+k}^n(t, δ)` typo in `lines 973, 987, 999`.
-/

public section

open Filter MeasureTheory Complex Matrix
open scoped ComplexConjugate

namespace Papers.arxiv_2610_39401

/-! ### 1. Partner Detuning, Fock Initial States, and Dressed Decomposition -/

/-- Signed partner detuning: `δ` at `k = 0`, and `decPartnerDetuning` for `k ≠ 0`. -/
noncomputable def hjcPartnerDetuning (ℓ : ℕ) (k : ℤ) (δ β : ℝ) : ℝ :=
  if k = 0 then δ else decPartnerDetuning hptHierarchy ((ℓ : ℤ) + 1) δ β k

/-- Defining equality for `hjcPartnerDetuning`. -/
theorem hjcPartnerDetuning_def : hjcPartnerDetuning = fun (ℓ : ℕ) (k : ℤ) (δ β : ℝ) ↦
    if k = 0 then δ else decPartnerDetuning hptHierarchy ((ℓ : ℤ) + 1) δ β k :=
  funext fun ℓ ↦ funext fun k ↦ funext fun δ ↦ funext fun β ↦ hjcPartnerDetuning.eq_1 ℓ k δ β

/-- Pointwise evaluation of `hjcPartnerDetuning`. -/
@[simp] theorem hjcPartnerDetuning_apply (ℓ : ℕ) (k : ℤ) (δ β : ℝ) :
    hjcPartnerDetuning ℓ k δ β =
      if k = 0 then δ else decPartnerDetuning hptHierarchy ((ℓ : ℤ) + 1) δ β k :=
  hjcPartnerDetuning.eq_1 ℓ k δ β

/-- At `k = 0`, `hjcPartnerDetuning` recovers the signed detuning `δ`. -/
theorem hjcPartnerDetuning_zero (ℓ : ℕ) (δ β : ℝ) : hjcPartnerDetuning ℓ 0 δ β = δ := by simp

/-- For `k ≠ 0`, `hjcPartnerDetuning` coincides with `decPartnerDetuning`. -/
theorem hjcPartnerDetuning_of_ne_zero (ℓ : ℕ) {k : ℤ} (hk : k ≠ 0) (δ β : ℝ) :
    hjcPartnerDetuning ℓ k δ β = decPartnerDetuning hptHierarchy ((ℓ : ℤ) + 1) δ β k := by
  simp [hk]

/-- Squared partner detuning identity whenever the radicand is nonnegative. -/
theorem hjcPartnerDetuning_sq (ℓ : ℕ) (k : ℤ) (δ β : ℝ)
    (hdet : 0 ≤ δ ^ 2 + β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - ((ℓ : ℤ) + k + 1 : ℝ) ^ 2)) :
    hjcPartnerDetuning ℓ k δ β ^ 2 =
      δ ^ 2 + β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - ((ℓ : ℤ) + k + 1 : ℝ) ^ 2) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (hptHierarchy.lam ((ℓ : ℤ) + 1) -
        hptHierarchy.lam ((ℓ : ℤ) + 1 + k)) := by
      rw [hptHierarchy_lam, hptHierarchy_lam]; push_cast
      simpa [add_assoc, add_comm, add_left_comm] using hdet
    rw [hjcPartnerDetuning_of_ne_zero ℓ hk,
      decPartnerDetuning_sq hptHierarchy ((ℓ : ℤ) + 1) δ β k hnonneg,
      hptHierarchy_lam, hptHierarchy_lam]; push_cast; ring

private lemma norm_withLp_fst_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : E} (hu : ‖u‖ = 1) : ‖WithLp.toLp 2 (u, (0 : E))‖ = 1 := by
  have h1 : inner ℂ (WithLp.toLp 2 (u, (0 : E))) (WithLp.toLp 2 (u, (0 : E))) = 1 := by
    rw [WithLp.prod_inner_apply, inner_zero_right, add_zero, inner_self_eq_norm_sq_to_K, hu]
    norm_num
  have hsq : ((‖WithLp.toLp 2 (u, (0 : E))‖ : ℝ) : ℂ) ^ 2 = 1 :=
    (inner_self_eq_norm_sq_to_K _).symm.trans h1
  nlinarith [norm_nonneg (WithLp.toLp 2 (u, (0 : E))), (by exact_mod_cast hsq :
    ‖WithLp.toLp 2 (u, (0 : E))‖ ^ 2 = 1)]

/-- Initial excited Fock state `Ψ_ℓ^n = (ψ_ℓ^n, 0)` in `WithLp 2 (L²(ℝ) × L²(ℝ))`. -/
noncomputable def hjcInitialFock (ℓ n : ℕ) :
    WithLp 2 (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)) :=
  WithLp.toLp 2 (hptBoundLp ℓ n, 0)

/-- Defining equality for `hjcInitialFock`. -/
theorem hjcInitialFock_def : hjcInitialFock = fun (ℓ n : ℕ) ↦
    WithLp.toLp 2 (hptBoundLp ℓ n, (0 : Lp ℂ 2 (volume : Measure ℝ))) :=
  funext fun ℓ ↦ funext fun n ↦ hjcInitialFock.eq_1 ℓ n

/-- Pointwise evaluation of `hjcInitialFock`. -/
@[simp] theorem hjcInitialFock_apply (ℓ n : ℕ) :
    hjcInitialFock ℓ n = WithLp.toLp 2 (hptBoundLp ℓ n, 0) := hjcInitialFock.eq_1 ℓ n

/-- Unit normalization `‖hjcInitialFock ℓ n‖ = 1` for `n < ℓ`. -/
theorem norm_hjcInitialFock {ℓ n : ℕ} (hn : n < ℓ) : ‖hjcInitialFock ℓ n‖ = 1 := by
  rw [hjcInitialFock_apply]; exact norm_withLp_fst_zero (norm_hptBoundLp hn)

/-- Dressed-eigenstate denominator `b_{ℓ,n} = √(δ² + ((ℓ+1)² - (ℓ-n)²) β²)` (`line 932`). -/
noncomputable def hjcDressedNorm (ℓ n : ℕ) (δ β : ℝ) : ℝ :=
  Real.sqrt (δ ^ 2 + (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2) * β ^ 2)

/-- Defining equality for `hjcDressedNorm`. -/
theorem hjcDressedNorm_def : hjcDressedNorm = fun (ℓ n : ℕ) (δ β : ℝ) ↦
    Real.sqrt (δ ^ 2 + (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2) * β ^ 2) :=
  funext fun ℓ ↦ funext fun n ↦ funext fun δ ↦ funext fun β ↦ hjcDressedNorm.eq_1 ℓ n δ β

/-- Pointwise evaluation of `hjcDressedNorm`. -/
@[simp] theorem hjcDressedNorm_apply (ℓ n : ℕ) (δ β : ℝ) : hjcDressedNorm ℓ n δ β =
    Real.sqrt (δ ^ 2 + (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2) * β ^ 2) :=
  hjcDressedNorm.eq_1 ℓ n δ β

private lemma hpt_gap_pos {m n : ℕ} (hn : n < m) :
    0 < ((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2 := by
  have hlt : ((m - n : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m - n < m + 1)
  nlinarith [show (0 : ℝ) ≤ ((m - n : ℕ) : ℝ) from Nat.cast_nonneg _]

/-- Strict positivity of `hjcDressedNorm ℓ n δ β` whenever `n < ℓ` and `δ ≠ 0 ∨ β ≠ 0`. -/
theorem hjcDressedNorm_pos {ℓ n : ℕ} (hn : n < ℓ) {δ β : ℝ} (hδβ : δ ≠ 0 ∨ β ≠ 0) :
    0 < hjcDressedNorm ℓ n δ β := by
  rw [hjcDressedNorm_apply, Real.sqrt_pos]
  rcases hδβ with hδ | hβ
  · linarith [sq_pos_of_ne_zero hδ, mul_nonneg (hpt_gap_pos hn).le (sq_nonneg β)]
  · linarith [sq_nonneg δ, mul_pos (hpt_gap_pos hn) (sq_pos_of_ne_zero hβ)]

/-- Dressed eigenstate `Ψ_{ℓ+1}^{(n+1),±}` in `WithLp 2 (L²(ℝ) × L²(ℝ))` (`\ref{Psipm1d}`). -/
noncomputable def hjcDressedLp (ℓ n : ℕ) (δ β sgn : ℝ) :
    WithLp 2 (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)) :=
  WithLp.toLp 2 (((δ + sgn * hjcDressedNorm ℓ n δ β : ℝ) : ℂ) • hptBoundLp ℓ n,
    ((β * Real.sqrt (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) •
      hptBoundLp (ℓ + 1) (n + 1))

/-- Defining equality for `hjcDressedLp`. -/
theorem hjcDressedLp_def : hjcDressedLp = fun (ℓ n : ℕ) (δ β sgn : ℝ) ↦ WithLp.toLp 2
    (((δ + sgn * hjcDressedNorm ℓ n δ β : ℝ) : ℂ) • hptBoundLp ℓ n,
      ((β * Real.sqrt (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) •
        hptBoundLp (ℓ + 1) (n + 1)) :=
  funext fun ℓ ↦ funext fun n ↦ funext fun δ ↦ funext fun β ↦ funext fun sgn ↦
    hjcDressedLp.eq_1 ℓ n δ β sgn

/-- Pointwise evaluation of `hjcDressedLp`. -/
@[simp] theorem hjcDressedLp_apply (ℓ n : ℕ) (δ β sgn : ℝ) : hjcDressedLp ℓ n δ β sgn =
    WithLp.toLp 2 (((δ + sgn * hjcDressedNorm ℓ n δ β : ℝ) : ℂ) • hptBoundLp ℓ n,
      ((β * Real.sqrt (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) •
        hptBoundLp (ℓ + 1) (n + 1)) := hjcDressedLp.eq_1 ℓ n δ β sgn

/-- Almost-everywhere agreement of `hjcDressedLp` with `decDressedState` on `hptHierarchy`. -/
theorem hjcDressedLp_ae_eq_decDressedState {ℓ n : ℕ} (hn : n < ℓ) (δ β sgn : ℝ) :
    let j : ℤ := ((ℓ - n : ℕ) : ℤ)
    let ds := decDressedState hptHierarchy hptGroundSmooth j n δ β sgn
    (WithLp.ofLp (hjcDressedLp ℓ n δ β sgn)).1 =ᵐ[volume] (fun x : ℝ ↦ ds.1 x) ∧
      (WithLp.ofLp (hjcDressedLp ℓ n δ β sgn)).2 =ᵐ[volume] (fun x : ℝ ↦ ds.2 x) := by
  intro j ds
  have hj_eq : hptHierarchy.lam (shiftZ j n + 1) - hptHierarchy.lam j =
      ((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2 := by
    rw [hptHierarchy_lam, hptHierarchy_lam, (by rw [shiftZ_eq]; dsimp [j]; omega :
      shiftZ j n = (ℓ : ℤ))]; push_cast [j]; ring
  rw [hjcDressedLp_apply, WithLp.ofLp_toLp]; refine ⟨?_, ?_⟩
  · let c₁ : ℂ := ((δ + sgn * hjcDressedNorm ℓ n δ β : ℝ) : ℂ)
    filter_upwards [hptBoundLp_ae_eq hn, Lp.coeFn_smul c₁ (hptBoundLp ℓ n)] with x hx hsm
    rw [hsm, Pi.smul_apply, hx, smul_eq_mul]; simp only [ds, decDressedState_fst,
      SmoothHPT.smul_apply]; dsimp only [c₁]
    rw [decEigenstate_hptHierarchy_eq hn, hj_eq, hjcDressedNorm_apply, mul_comm (β ^ 2)]
  · have hn1 : n + 1 < ℓ + 1 := Nat.succ_lt_succ hn
    let c₂ : ℂ := ((β * Real.sqrt (((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2) : ℝ) : ℂ)
    filter_upwards [hptBoundLp_ae_eq hn1,
      Lp.coeFn_smul c₂ (hptBoundLp (ℓ + 1) (n + 1))] with x hx hsm
    rw [hsm, Pi.smul_apply, hx, smul_eq_mul]; simp only [ds, decDressedState_snd,
      SmoothHPT.smul_apply]; dsimp only [c₂]
    rw [show (decEigenstate hptHierarchy hptGroundSmooth j (n + 1)) x =
        (hptBoundFn (ℓ + 1) (n + 1) x : ℂ) from by
      rw [← (by dsimp [j]; omega : ((ℓ + 1 - (n + 1) : ℕ) : ℤ) = j)]
      exact decEigenstate_hptHierarchy_eq hn1 x, hj_eq]

/-- Fock initial-state decomposition (`\ref{phys12h}`, `lines 925–932`, valid for all `n < ℓ`). -/
theorem hjcInitialFock_eq_dressed_sub {ℓ n : ℕ} (hn : n < ℓ) {δ β : ℝ} (hδβ : δ ≠ 0 ∨ β ≠ 0) :
    hjcInitialFock ℓ n = ((1 / (2 * hjcDressedNorm ℓ n δ β) : ℝ) : ℂ) •
      (hjcDressedLp ℓ n δ β 1 - hjcDressedLp ℓ n δ β (-1)) := by
  have hbne : hjcDressedNorm ℓ n δ β ≠ 0 := (hjcDressedNorm_pos hn hδβ).ne'
  have hcoeff : ((1 / (2 * hjcDressedNorm ℓ n δ β) : ℝ) : ℂ) *
      (((δ + 1 * hjcDressedNorm ℓ n δ β : ℝ) : ℂ) -
        ((δ + -1 * hjcDressedNorm ℓ n δ β : ℝ) : ℂ)) = 1 := by
    exact_mod_cast (by field_simp [hbne]; ring : (1 / (2 * hjcDressedNorm ℓ n δ β)) *
      ((δ + 1 * hjcDressedNorm ℓ n δ β) - (δ + -1 * hjcDressedNorm ℓ n δ β)) = 1)
  apply WithLp.ofLp_injective 2
  rw [hjcInitialFock_apply, hjcDressedLp_apply, hjcDressedLp_apply, WithLp.ofLp_smul,
    WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  refine Prod.ext ?_ (by simp)
  simp only [Prod.smul_fst, Prod.fst_sub]; rw [← sub_smul, smul_smul, hcoeff, one_smul]

/-- Smooth Fock initial-state decomposition (`\ref{phys12h}`) in terms of `decDressedState` on
`hptHierarchy` at `j := ((ℓ - n : ℕ) : ℤ)` (`shiftZ j n = ℓ`). -/
theorem hjcSmoothInitialFock_eq_dressed_sub {ℓ n : ℕ} (hn : n < ℓ) {δ β : ℝ}
    (hδβ : δ ≠ 0 ∨ β ≠ 0) :
    let j : ℤ := ((ℓ - n : ℕ) : ℤ)
    (decEigenstate hptHierarchy hptGroundSmooth j n, (0 : SmoothHPT)) =
      ((1 / (2 * hjcDressedNorm ℓ n δ β) : ℝ) : ℂ) •
        (decDressedState hptHierarchy hptGroundSmooth j n δ β 1 -
          decDressedState hptHierarchy hptGroundSmooth j n δ β (-1)) := by
  intro j
  have hlam : hptHierarchy.lam (shiftZ j n + 1) - hptHierarchy.lam j =
      ((ℓ + 1 : ℕ) : ℝ) ^ 2 - ((ℓ - n : ℕ) : ℝ) ^ 2 := by
    rw [hptHierarchy_lam, hptHierarchy_lam, (by rw [shiftZ_eq]; dsimp [j]; omega :
      shiftZ j n = (ℓ : ℤ))]; push_cast [j]; ring
  have hR : Real.sqrt (δ ^ 2 + β ^ 2 * (hptHierarchy.lam (shiftZ j n + 1) -
      hptHierarchy.lam j)) = hjcDressedNorm ℓ n δ β := by
    rw [hlam, hjcDressedNorm_apply, mul_comm (β ^ 2)]
  let off : ℝ := β * Real.sqrt (hptHierarchy.lam (shiftZ j n + 1) - hptHierarchy.lam j)
  have hoffsq : off ^ 2 = β ^ 2 * (hptHierarchy.lam (shiftZ j n + 1) - hptHierarchy.lam j) := by
    dsimp [off]; rw [mul_pow, Real.sq_sqrt (by rw [hlam]; exact (hpt_gap_pos hn).le)]
  have hpos' : 0 < δ ^ 2 + off ^ 2 := by
    rw [hoffsq, hlam, mul_comm (β ^ 2)]
    simpa [hjcDressedNorm_apply, Real.sqrt_pos] using hjcDressedNorm_pos hn hδβ
  have hds := congrArg (twoStateMap (decEigenstate hptHierarchy hptGroundSmooth j n)
      (decEigenstate hptHierarchy hptGroundSmooth j (n + 1)))
    (twoStateEvolution_eq_dressed_superposition (-hptHierarchy.lam j) δ off 0 hpos')
  rw [twoStateEvolution_eval_zero, twoStateMap_apply] at hds
  simp only [one_smul, zero_smul, map_smul, map_sub, twoStateMap_apply, Complex.ofReal_zero,
    mul_zero, zero_mul, Complex.exp_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    hoffsq, hR] at hds
  rw [decDressedState_def, decDressedState_def, hR]
  simpa [off, ← hlam, sub_eq_add_neg] using hds

/-! ### 2. Unitary Fock Evolution, Smooth ODE, and Atomic Inversion -/

/-- Unitary time evolution `Ψ_{ℓ+k}^n(t)` in `WithLp 2 (L²(ℝ) × L²(ℝ))`. -/
noncomputable def hjcFockEvolution (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) :
    WithLp 2 (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)) :=
  let m := ((ℓ : ℤ) + k).toNat
  twoStateLp (hptBoundLp m n) (hptBoundLp (m + 1) (n + 1))
    (twoStateEvolution (-(((m - n : ℕ) : ℝ) ^ 2)) (hjcPartnerDetuning ℓ k δ β)
      (β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2)) t)

/-- Defining equality for `hjcFockEvolution`. -/
theorem hjcFockEvolution_def : hjcFockEvolution = fun (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) ↦
    let m := ((ℓ : ℤ) + k).toNat
    twoStateLp (hptBoundLp m n) (hptBoundLp (m + 1) (n + 1))
      (twoStateEvolution (-(((m - n : ℕ) : ℝ) ^ 2)) (hjcPartnerDetuning ℓ k δ β)
        (β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2)) t) :=
  funext fun ℓ ↦ funext fun n ↦ funext fun k ↦ funext fun δ ↦ funext fun β ↦ funext fun t ↦
    hjcFockEvolution.eq_1 ℓ n k δ β t

/-- Pointwise evaluation of `hjcFockEvolution`. -/
@[simp] theorem hjcFockEvolution_apply (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) :
    hjcFockEvolution ℓ n k δ β t =
      let m := ((ℓ : ℤ) + k).toNat
      twoStateLp (hptBoundLp m n) (hptBoundLp (m + 1) (n + 1))
        (twoStateEvolution (-(((m - n : ℕ) : ℝ) ^ 2)) (hjcPartnerDetuning ℓ k δ β)
          (β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2)) t) :=
  hjcFockEvolution.eq_1 ℓ n k δ β t

/-- Initial condition at `t = 0`: `hjcFockEvolution ℓ n k δ β 0 = hjcInitialFock m n`. -/
theorem hjcFockEvolution_zero (ℓ n : ℕ) (k : ℤ) (δ β : ℝ) :
    hjcFockEvolution ℓ n k δ β 0 = hjcInitialFock ((ℓ : ℤ) + k).toNat n := by
  rw [hjcFockEvolution_apply]; dsimp only
  rw [twoStateEvolution_eval_zero, twoStateLp_apply, hjcInitialFock_apply]; simp

private lemma twoStateEvolution_norm_sq (E δ off t : ℝ) :
    ‖twoStateEvolution E δ off t 0‖ ^ 2 + ‖twoStateEvolution E δ off t 1‖ ^ 2 = 1 := by
  have hexp : ‖Complex.exp (-I * (t : ℂ) * (E : ℂ))‖ = 1 := by
    rw [show -I * (t : ℂ) * (E : ℂ) = ((-t * E : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  by_cases hpos : 0 < δ ^ 2 + off ^ 2
  · set R := Real.sqrt (δ ^ 2 + off ^ 2)
    have hRsq : R ^ 2 = δ ^ 2 + off ^ 2 := Real.sq_sqrt hpos.le
    have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [twoStateEvolution_of_pos E δ off t hpos, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [norm_mul, norm_mul, hexp, one_mul, one_mul,
      show ‖(Real.cos (R * t) : ℂ) - I * (((δ / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ)‖ ^ 2 =
          Real.cos (R * t) ^ 2 + (δ / R) ^ 2 * Real.sin (R * t) ^ 2 by
        rw [show (Real.cos (R * t) : ℂ) - I * (((δ / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ) =
            ((Real.cos (R * t) : ℝ) : ℂ) + (((-(δ / R * Real.sin (R * t)) : ℝ) : ℂ) * I) by
              push_cast; ring, Complex.sq_norm, Complex.normSq_add_mul_I]; ring,
      show ‖-I * (((off / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ)‖ ^ 2 =
          (off / R) ^ 2 * Real.sin (R * t) ^ 2 by
        rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring]
    field_simp [hR_ne]
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq (R * t) - Real.sin (R * t) ^ 2 * hRsq
  · have hsum0 : δ ^ 2 + off ^ 2 = 0 := le_antisymm (not_lt.mp hpos) (by positivity)
    obtain ⟨rfl, rfl⟩ : δ = 0 ∧ off = 0 :=
      ⟨by nlinarith [sq_nonneg δ, sq_nonneg off], by nlinarith [sq_nonneg δ, sq_nonneg off]⟩
    rw [twoStateEvolution_zero]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_mul]
    rw [show -(I * (t : ℂ) * (E : ℂ)) = ((-t * E : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]

/-- Dressed-state time evolution (`\ref{phys12hh}`, `lines 933–938`) for the `k`-partner Fock
state in `WithLp 2 (L²(ℝ) × L²(ℝ))`. -/
theorem hjcFockEvolution_eq_dressed {ℓ n : ℕ} {k : ℤ} (hn : n < ((ℓ : ℤ) + k).toNat)
    (δ β t : ℝ)
    (hpos : 0 < hjcDressedNorm ((ℓ : ℤ) + k).toNat n (hjcPartnerDetuning ℓ k δ β) β) :
    let m := ((ℓ : ℤ) + k).toNat
    let δ' := hjcPartnerDetuning ℓ k δ β
    let b := hjcDressedNorm m n δ' β
    let j : ℤ := ((m - n : ℕ) : ℤ)
    hjcFockEvolution ℓ n k δ β t = ((1 / (2 * b : ℝ) : ℝ) : ℂ) •
      (Complex.exp (-I * (t : ℂ) *
          (decDressedEnergy hptHierarchy ((m : ℤ) + 1) j δ' β 1 : ℂ)) •
            hjcDressedLp m n δ' β 1 -
        Complex.exp (-I * (t : ℂ) *
          (decDressedEnergy hptHierarchy ((m : ℤ) + 1) j δ' β (-1) : ℂ)) •
            hjcDressedLp m n δ' β (-1)) := by
  intro m δ' b j
  let E : ℝ := -(((m - n : ℕ) : ℝ) ^ 2)
  let off : ℝ := β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2)
  have hoffsq : off ^ 2 = (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2) * β ^ 2 := by
    dsimp [off]; rw [mul_pow, Real.sq_sqrt (hpt_gap_pos hn).le]; ring
  have hrad_pos : 0 < δ' ^ 2 + off ^ 2 := by
    rw [hoffsq]; rw [hjcDressedNorm_apply, Real.sqrt_pos] at hpos; exact hpos
  have hR_eq : Real.sqrt (δ' ^ 2 + off ^ 2) = b := by dsimp [b]; rw [hoffsq, hjcDressedNorm_apply]
  have hE (sgn : ℝ) : decDressedEnergy hptHierarchy ((m : ℤ) + 1) j δ' β sgn = E + sgn * b := by
    rw [decDressedEnergy_def, hptHierarchy_lam, hptHierarchy_lam,
      show δ' ^ 2 + β ^ 2 * ((((m : ℤ) + 1 : ℤ) : ℝ) ^ 2 - (j : ℝ) ^ 2) =
        δ' ^ 2 + (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2) * β ^ 2 by
          push_cast [j]; ring, ← hjcDressedNorm_apply m n δ' β]; push_cast [E, b, j]; ring
  rw [hjcFockEvolution_apply]; dsimp only
  change twoStateLp (hptBoundLp m n) (hptBoundLp (m + 1) (n + 1))
    (twoStateEvolution E δ' off t) = _
  rw [twoStateEvolution_eq_dressed_superposition E δ' off t hrad_pos, hR_eq, map_smul, map_sub,
    map_smul, map_smul, hE 1, hE (-1), one_mul, neg_one_mul, ← sub_eq_add_neg]
  congr 1; apply WithLp.ofLp_injective 2
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, twoStateLp_apply, hjcDressedLp_apply, off, b]
  refine Prod.ext ?_ (by simp only [Prod.smul_snd, Prod.snd_sub, Matrix.cons_val_one,
    Matrix.cons_val_zero, smul_smul, ← sub_smul])
  simp only [Prod.smul_fst, Prod.fst_sub, Matrix.cons_val_zero, smul_smul, ← sub_smul]
  congr 1; push_cast; ring

/-- Exact `k = 0` specialization of `hjcFockEvolution_eq_dressed` (`\ref{phys12hh}`). -/
theorem hjcFockEvolution_zero_eq_dressed {ℓ n : ℕ} (hn : n < ℓ) {δ β : ℝ}
    (hδβ : δ ≠ 0 ∨ β ≠ 0) (t : ℝ) :
    let b := hjcDressedNorm ℓ n δ β
    let j : ℤ := ((ℓ - n : ℕ) : ℤ)
    hjcFockEvolution ℓ n 0 δ β t = ((1 / (2 * b : ℝ) : ℝ) : ℂ) •
      (Complex.exp (-I * (t : ℂ) *
          (decDressedEnergy hptHierarchy ((ℓ : ℤ) + 1) j δ β 1 : ℂ)) •
            hjcDressedLp ℓ n δ β 1 -
        Complex.exp (-I * (t : ℂ) *
          (decDressedEnergy hptHierarchy ((ℓ : ℤ) + 1) j δ β (-1) : ℂ)) •
            hjcDressedLp ℓ n δ β (-1)) := by
  simpa using hjcFockEvolution_eq_dressed (by simpa using hn : n < ((ℓ : ℤ) + (0 : ℤ)).toNat)
    δ β t (by simpa using hjcDressedNorm_pos hn hδβ)

/-- Smooth two-component time evolution `Ψ_{ℓ+k}^n(t)` in `SmoothHPT × SmoothHPT`. -/
noncomputable def hjcSmoothEvolution (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) : SmoothHPT × SmoothHPT :=
  let m := ((ℓ : ℤ) + k).toNat
  twoStateMap (decEigenstate hptHierarchy hptGroundSmooth ((m - n : ℕ) : ℤ) n)
    (decEigenstate hptHierarchy hptGroundSmooth ((m - n : ℕ) : ℤ) (n + 1))
    (twoStateEvolution (-(((m - n : ℕ) : ℝ) ^ 2)) (hjcPartnerDetuning ℓ k δ β)
      (β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2)) t)

/-- Defining equality for `hjcSmoothEvolution`. -/
theorem hjcSmoothEvolution_def : hjcSmoothEvolution = fun (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) ↦
    let m := ((ℓ : ℤ) + k).toNat
    twoStateMap (decEigenstate hptHierarchy hptGroundSmooth ((m - n : ℕ) : ℤ) n)
      (decEigenstate hptHierarchy hptGroundSmooth ((m - n : ℕ) : ℤ) (n + 1))
      (twoStateEvolution (-(((m - n : ℕ) : ℝ) ^ 2)) (hjcPartnerDetuning ℓ k δ β)
        (β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2)) t) :=
  funext fun ℓ ↦ funext fun n ↦ funext fun k ↦ funext fun δ ↦ funext fun β ↦ funext fun t ↦
    hjcSmoothEvolution.eq_1 ℓ n k δ β t

/-- Pointwise evaluation of `hjcSmoothEvolution`. -/
@[simp] theorem hjcSmoothEvolution_apply (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) :
    hjcSmoothEvolution ℓ n k δ β t =
      let m := ((ℓ : ℤ) + k).toNat
      twoStateMap (decEigenstate hptHierarchy hptGroundSmooth ((m - n : ℕ) : ℤ) n)
        (decEigenstate hptHierarchy hptGroundSmooth ((m - n : ℕ) : ℤ) (n + 1))
        (twoStateEvolution (-(((m - n : ℕ) : ℝ) ^ 2)) (hjcPartnerDetuning ℓ k δ β)
          (β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2)) t) :=
  hjcSmoothEvolution.eq_1 ℓ n k δ β t

/-- Pointwise Schrödinger ODE `∂_t Ψ(t, x) = -i (decGJCHam hptHierarchy m δ' β Ψ(t))(x)`. -/
theorem hjcSmoothEvolution_hasDerivAt {ℓ n : ℕ} {k : ℤ}
    (hn : n < ((ℓ : ℤ) + k).toNat) (δ β t x : ℝ) :
    let m := ((ℓ : ℤ) + k).toNat
    let δ' := hjcPartnerDetuning ℓ k δ β
    HasDerivAt
      (fun s ↦ ((hjcSmoothEvolution ℓ n k δ β s).1 x, (hjcSmoothEvolution ℓ n k δ β s).2 x))
      ((-I) • ((decGJCHam hptHierarchy (m : ℤ) δ' β (hjcSmoothEvolution ℓ n k δ β t)).1 x,
        (decGJCHam hptHierarchy (m : ℤ) δ' β (hjcSmoothEvolution ℓ n k δ β t)).2 x))
      t := by
  intro m δ'
  let j : ℤ := ((m - n : ℕ) : ℤ)
  let E : ℝ := -(((m - n : ℕ) : ℝ) ^ 2)
  let off : ℝ := β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2)
  let u := decEigenstate hptHierarchy hptGroundSmooth j n
  let v := decEigenstate hptHierarchy hptGroundSmooth j (n + 1)
  have hshift : shiftZ j n = (m : ℤ) := by rw [shiftZ_eq]; dsimp [j]; omega
  have hgap : 0 < hptHierarchy.lam (shiftZ j n + 1) - hptHierarchy.lam j := by
    rw [hptHierarchy_lam, hptHierarchy_lam, hshift]
    have hlt := hpt_gap_pos hn; push_cast [j] at hlt ⊢; exact hlt
  have hE : -hptHierarchy.lam j = E := by rw [hptHierarchy_lam]; push_cast [E, j]; ring
  have hoff : β * Real.sqrt (hptHierarchy.lam ((m : ℤ) + 1) - hptHierarchy.lam j) = off := by
    rw [hptHierarchy_lam, hptHierarchy_lam]; push_cast [off, j]; ring
  let evalL : (Fin 2 → ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    LinearMap.prod ((LinearMap.proj 0).smulRight (u x)) ((LinearMap.proj 1).smulRight (v x))
  let evalCL : (Fin 2 → ℂ) →L[ℝ] (ℂ × ℂ) := evalL.toContinuousLinearMap.restrictScalars ℝ
  have heval : (fun s ↦ ((hjcSmoothEvolution ℓ n k δ β s).1 x,
      (hjcSmoothEvolution ℓ n k δ β s).2 x)) = fun s ↦ evalCL (twoStateEvolution E δ' off s) := by
    funext s; rw [hjcSmoothEvolution_apply]; dsimp only; rw [twoStateMap_apply]
    change ((twoStateEvolution E δ' off s 0 • u).toFun x,
        (twoStateEvolution E δ' off s 1 • v).toFun x) =
      (twoStateEvolution E δ' off s 0 * u.toFun x, twoStateEvolution E δ' off s 1 * v.toFun x)
    ext <;> simp
  rw [heval]
  refine (HasFDerivAt.comp_hasDerivAt t evalCL.hasFDerivAt
    (hasDerivAt_twoStateEvolution E δ' off t)).congr_deriv ?_
  have hham := decGJCHam_twoStateMap_apply hptHierarchy (hptOpSmooth_hptGroundSmooth j) hgap δ' β
    (twoStateEvolution E δ' off t)
  rw [hshift, hE, hoff] at hham
  change evalL ((-I) • ((twoStateMatrix E δ' off) *ᵥ twoStateEvolution E δ' off t)) =
    (-I) • ((decGJCHam hptHierarchy (m : ℤ) δ' β (hjcSmoothEvolution ℓ n k δ β t)).1 x,
      (decGJCHam hptHierarchy (m : ℤ) δ' β (hjcSmoothEvolution ℓ n k δ β t)).2 x)
  rw [map_smul, hjcSmoothEvolution_apply]; dsimp only; congr 1
  change decGJCHam hptHierarchy (m : ℤ) δ' β (twoStateMap u v (twoStateEvolution E δ' off t)) =
    twoStateMap u v (twoStateMatrix E δ' off *ᵥ twoStateEvolution E δ' off t) at hham
  change _ = ((decGJCHam hptHierarchy (m : ℤ) δ' β
      (twoStateMap u v (twoStateEvolution E δ' off t))).1 x,
    (decGJCHam hptHierarchy (m : ℤ) δ' β
      (twoStateMap u v (twoStateEvolution E δ' off t))).2 x)
  rw [hham]; ext <;> simp [evalL, twoStateMap_apply]

/-- Atomic inversion `W_ℓ^n(t, k, δ) = ⟪Ψ_{ℓ+k}^n(t), σ₃ Ψ_{ℓ+k}^n(t)⟫` (`\ref{wnh}`). -/
noncomputable def hjcAtomicInversion (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) : ℝ :=
  (inner ℂ (hjcFockEvolution ℓ n k δ β t) (sigma3Lp _ _ (hjcFockEvolution ℓ n k δ β t))).re

/-- Defining equality for `hjcAtomicInversion`. -/
theorem hjcAtomicInversion_def : hjcAtomicInversion = fun (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) ↦
    (inner ℂ (hjcFockEvolution ℓ n k δ β t) (sigma3Lp _ _ (hjcFockEvolution ℓ n k δ β t))).re :=
  funext fun ℓ ↦ funext fun n ↦ funext fun k ↦ funext fun δ ↦ funext fun β ↦ funext fun t ↦
    hjcAtomicInversion.eq_1 ℓ n k δ β t

/-- Pointwise evaluation of `hjcAtomicInversion`. -/
@[simp] theorem hjcAtomicInversion_apply (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) :
    hjcAtomicInversion ℓ n k δ β t =
      (inner ℂ (hjcFockEvolution ℓ n k δ β t) (sigma3Lp _ _ (hjcFockEvolution ℓ n k δ β t))).re :=
  hjcAtomicInversion.eq_1 ℓ n k δ β t

/-- Expectation value `⟪Ψ_{ℓ+k}^n(t), σ₃ Ψ_{ℓ+k}^n(t)⟫` when the Rabi radicand is positive. -/
theorem inner_sigma3Lp_hjcFockEvolution {ℓ n : ℕ} {k : ℤ}
    (hn : n < ((ℓ : ℤ) + k).toNat) (δ β t : ℝ)
    (hpos : 0 < hjcPartnerDetuning ℓ k δ β ^ 2 +
      (β * Real.sqrt (((((ℓ : ℤ) + k).toNat + 1 : ℕ) : ℝ) ^ 2 -
        ((((ℓ : ℤ) + k).toNat - n : ℕ) : ℝ) ^ 2)) ^ 2) :
    let m := ((ℓ : ℤ) + k).toNat
    let δ' := hjcPartnerDetuning ℓ k δ β
    let off := β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2)
    let R := Real.sqrt (δ' ^ 2 + off ^ 2)
    inner ℂ (hjcFockEvolution ℓ n k δ β t) (sigma3Lp _ _ (hjcFockEvolution ℓ n k δ β t)) =
      (((δ' ^ 2 + off ^ 2 * Real.cos (2 * R * t)) / (δ' ^ 2 + off ^ 2) : ℝ) : ℂ) := by
  rw [hjcFockEvolution_apply]
  exact twoStateLp_evolution_atomicInversion (norm_hptBoundLp hn)
    (norm_hptBoundLp (Nat.succ_lt_succ hn)) _ _ _ t hpos

/-- Closed-form atomic inversion `W_ℓ^n(t, k, δ)` (`\ref{wnh1}`, `lines 944–949`). -/
theorem hjcAtomicInversion_eq {ℓ n : ℕ} {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k)
    (hn : (n : ℤ) < (ℓ : ℤ) + k) (δ β t : ℝ)
    (hdet : 0 ≤ δ ^ 2 + β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - ((ℓ : ℤ) + k + 1 : ℝ) ^ 2))
    (hpos : 0 < β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - ((k : ℝ) - (n : ℝ) + (ℓ : ℝ)) ^ 2) + δ ^ 2) :
    hjcAtomicInversion ℓ n k δ β t =
      (β ^ 2 * (((n + 1 : ℕ) : ℝ) * (-2 * (k : ℝ) + (n : ℝ) - 2 * (ℓ : ℝ) - 1) *
          Real.cos (2 * t * Real.sqrt (β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 -
            ((k : ℝ) - (n : ℝ) + (ℓ : ℝ)) ^ 2) + δ ^ 2)) +
          (k : ℝ) * ((k : ℝ) + 2 * (ℓ : ℝ) + 2)) - δ ^ 2) /
        (β ^ 2 * (((k : ℝ) - (n : ℝ) - 1) * ((k : ℝ) - (n : ℝ) + 2 * (ℓ : ℝ) + 1)) - δ ^ 2) := by
  set m := ((ℓ : ℤ) + k).toNat
  have hmR : (m : ℝ) = (ℓ : ℝ) + (k : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega) : (m : ℤ) = (ℓ : ℤ) + k)
  have hn_lt : n < m := by omega
  have hmnR : ((m - n : ℕ) : ℝ) = (ℓ : ℝ) + (k : ℝ) - (n : ℝ) := by
    rw [Nat.cast_sub (by omega : n ≤ m), hmR]
  set δ' := hjcPartnerDetuning ℓ k δ β
  set off := β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2)
  set rad := β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - ((k : ℝ) - (n : ℝ) + (ℓ : ℝ)) ^ 2) + δ ^ 2
  have hoffsq : off ^ 2 = β ^ 2 * (((m : ℝ) + 1) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2) := by
    dsimp [off]; rw [mul_pow, Real.sq_sqrt (hpt_gap_pos hn_lt).le]; push_cast; ring
  have hsum_eq : δ' ^ 2 + off ^ 2 = rad := by
    rw [hjcPartnerDetuning_sq ℓ k δ β hdet, hoffsq, hmR, hmnR]; dsimp only [rad]; push_cast; ring
  rw [hjcAtomicInversion_apply, inner_sigma3Lp_hjcFockEvolution hn_lt δ β t (by rwa [hsum_eq]),
    Complex.ofReal_re, hsum_eq]
  have hden_eq : β ^ 2 * (((k : ℝ) - (n : ℝ) - 1) * ((k : ℝ) - (n : ℝ) + 2 * (ℓ : ℝ) + 1)) -
      δ ^ 2 = -rad := by dsimp only [rad]; ring
  have hnum_eq : δ' ^ 2 + off ^ 2 * Real.cos (2 * Real.sqrt rad * t) =
      -(β ^ 2 * (((n + 1 : ℕ) : ℝ) * (-2 * (k : ℝ) + (n : ℝ) - 2 * (ℓ : ℝ) - 1) *
          Real.cos (2 * t * Real.sqrt rad) + (k : ℝ) * ((k : ℝ) + 2 * (ℓ : ℝ) + 2)) - δ ^ 2) := by
    rw [show 2 * Real.sqrt rad * t = 2 * t * Real.sqrt rad by ring,
      hjcPartnerDetuning_sq ℓ k δ β hdet, hoffsq, hmR, hmnR]; dsimp only [rad]; push_cast; ring
  dsimp only [rad] at hden_eq hnum_eq; rw [hnum_eq, hden_eq, neg_div, div_neg]

/-- Boundedness `|W_ℓ^n(t, k, δ)| ≤ 1` for every bound state `n < ((ℓ : ℤ) + k).toNat`. -/
theorem abs_hjcAtomicInversion_le_one {ℓ n : ℕ} {k : ℤ} (hn : n < ((ℓ : ℤ) + k).toNat)
    (δ β t : ℝ) : |hjcAtomicInversion ℓ n k δ β t| ≤ 1 := by
  set m := ((ℓ : ℤ) + k).toNat
  set δ' := hjcPartnerDetuning ℓ k δ β
  set off := β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2)
  by_cases hpos : 0 < δ' ^ 2 + off ^ 2
  · rw [hjcAtomicInversion_apply, inner_sigma3Lp_hjcFockEvolution hn δ β t hpos,
      Complex.ofReal_re, abs_div, abs_of_pos hpos, div_le_one hpos]
    have hcos := Real.abs_cos_le_one (2 * Real.sqrt (δ' ^ 2 + off ^ 2) * t)
    rw [abs_le] at hcos ⊢; constructor <;> nlinarith [sq_nonneg δ', sq_nonneg off]
  · have hsum0 : δ' ^ 2 + off ^ 2 = 0 := le_antisymm (not_lt.mp hpos) (by positivity)
    obtain ⟨hδ', hoff⟩ : δ' = 0 ∧ off = 0 :=
      ⟨by nlinarith [sq_nonneg δ', sq_nonneg off], by nlinarith [sq_nonneg δ', sq_nonneg off]⟩
    rw [hjcAtomicInversion_apply, hjcFockEvolution_apply]; dsimp only
    rw [show hjcPartnerDetuning ℓ k δ β = δ' from rfl,
      show β * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 - ((m - n : ℕ) : ℝ) ^ 2) = off from rfl, hδ',
      hoff, twoStateLp_evolution_atomicInversion_zero (norm_hptBoundLp hn)
        (norm_hptBoundLp (Nat.succ_lt_succ hn)) (-(((m - n : ℕ) : ℝ) ^ 2)) t,
      Complex.one_re, abs_one]

/-- Resonant special case (`k = 0`, `δ = 0`, `β ≠ 0`, `n < ℓ`, `line 952`). -/
theorem hjcAtomicInversion_resonant_zero {ℓ n : ℕ} (hn : n < ℓ) {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    hjcAtomicInversion ℓ n 0 0 β t =
      Real.cos (2 * t * Real.sqrt (β ^ 2 * ((n + 1 : ℕ) : ℝ) * (2 * (ℓ : ℝ) - (n : ℝ) + 1))) := by
  have hpos_fac : 0 < ((n + 1 : ℕ) : ℝ) * (2 * (ℓ : ℝ) - (n : ℝ) + 1) := by
    have : (n : ℝ) < (ℓ : ℝ) := Nat.cast_lt.mpr hn
    have : (0 : ℝ) < 2 * (ℓ : ℝ) - (n : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    positivity
  have hpos : 0 < β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 -
      (((0 : ℤ) : ℝ) - (n : ℝ) + (ℓ : ℝ)) ^ 2) + (0 : ℝ) ^ 2 := by
    rw [show (((ℓ : ℝ) + 1) ^ 2 - (((0 : ℤ) : ℝ) - (n : ℝ) + (ℓ : ℝ)) ^ 2) =
      ((n + 1 : ℕ) : ℝ) * (2 * (ℓ : ℝ) - (n : ℝ) + 1) by push_cast; ring]
    nlinarith [sq_pos_of_ne_zero hβ, hpos_fac]
  rw [hjcAtomicInversion_eq (by omega) (by omega) 0 β t (by simp) hpos]
  simp only [Int.cast_zero, zero_sub, zero_add, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero]
  have hden : β ^ 2 * ((-(n : ℝ) - 1) * (-(n : ℝ) + 2 * (ℓ : ℝ) + 1)) ≠ 0 := by
    rw [show (-(n : ℝ) - 1) * (-(n : ℝ) + 2 * (ℓ : ℝ) + 1) =
      -(((n + 1 : ℕ) : ℝ) * (2 * (ℓ : ℝ) - (n : ℝ) + 1)) by push_cast; ring]
    exact mul_ne_zero (sq_pos_of_ne_zero hβ).ne' (neg_ne_zero.mpr hpos_fac.ne')
  rw [show β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - (-(n : ℝ) + (ℓ : ℝ)) ^ 2) =
    β ^ 2 * ((n + 1 : ℕ) : ℝ) * (2 * (ℓ : ℝ) - (n : ℝ) + 1) by push_cast; ring, div_eq_iff hden]
  push_cast; ring

/-- Generalized Rabi frequency `Ω(ℓ, n, k, δ, β) = 2 √(β² ((ℓ+1)² - (k - n + ℓ)²) + δ²)`
appearing in `W_ℓ^n(t, k, δ)` (`\ref{wnh1}`) and the `k`-partner splitting (`lines 956–961`). -/
noncomputable def hjcRabiFreq (ℓ n : ℕ) (k : ℤ) (δ β : ℝ) : ℝ :=
  2 * Real.sqrt (β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - ((k : ℝ) - (n : ℝ) + (ℓ : ℝ)) ^ 2) + δ ^ 2)

/-- Defining equality for `hjcRabiFreq`. -/
theorem hjcRabiFreq_def : hjcRabiFreq = fun (ℓ n : ℕ) (k : ℤ) (δ β : ℝ) ↦
    2 * Real.sqrt (β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - ((k : ℝ) - (n : ℝ) + (ℓ : ℝ)) ^ 2) + δ ^ 2) :=
  funext fun ℓ ↦ funext fun n ↦ funext fun k ↦ funext fun δ ↦ funext fun β ↦
    hjcRabiFreq.eq_1 ℓ n k δ β

/-- Pointwise evaluation of `hjcRabiFreq`. -/
@[simp] theorem hjcRabiFreq_apply (ℓ n : ℕ) (k : ℤ) (δ β : ℝ) : hjcRabiFreq ℓ n k δ β =
    2 * Real.sqrt (β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - ((k : ℝ) - (n : ℝ) + (ℓ : ℝ)) ^ 2) + δ ^ 2) :=
  hjcRabiFreq.eq_1 ℓ n k δ β

/-- Equality of `hjcRabiFreq` with the `k`-partner dressed-energy splitting (`line 960`). -/
theorem hjcRabiFreq_eq_dressedEnergy_diff {ℓ n : ℕ} {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k)
    (hn : (n : ℤ) < (ℓ : ℤ) + k) (δ β : ℝ)
    (hdet : 0 ≤ δ ^ 2 + β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - ((ℓ : ℤ) + k + 1 : ℝ) ^ 2)) :
    let m := ((ℓ : ℤ) + k).toNat
    let j : ℤ := ((m - n : ℕ) : ℤ)
    let δ' := hjcPartnerDetuning ℓ k δ β
    hjcRabiFreq ℓ n k δ β = decDressedEnergy hptHierarchy ((m : ℤ) + 1) j δ' β 1 -
      decDressedEnergy hptHierarchy ((m : ℤ) + 1) j δ' β (-1) := by
  intro m j δ'
  have hm_eq : (m : ℤ) = (ℓ : ℤ) + k := Int.toNat_of_nonneg (by omega)
  have hjR : ((j : ℤ) : ℝ) = (ℓ : ℝ) + (k : ℝ) - (n : ℝ) := by
    push_cast [j]; rw [Nat.cast_sub (by omega : n ≤ m), show (m : ℝ) = (ℓ : ℝ) + (k : ℝ) by
      exact_mod_cast hm_eq]
  rw [decDressedEnergy_def, decDressedEnergy_def, hptHierarchy_lam, hptHierarchy_lam,
    hjcPartnerDetuning_sq ℓ k δ β hdet, hjR, hjcRabiFreq_apply,
    show (((m : ℤ) + 1 : ℤ) : ℝ) = (ℓ : ℝ) + (k : ℝ) + 1 by push_cast [hm_eq]; ring,
    show δ ^ 2 + β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - ((ℓ : ℤ) + k + 1 : ℝ) ^ 2) +
      β ^ 2 * (((ℓ : ℝ) + (k : ℝ) + 1) ^ 2 - ((ℓ : ℝ) + (k : ℝ) - (n : ℝ)) ^ 2) =
      β ^ 2 * (((ℓ : ℝ) + 1) ^ 2 - ((k : ℝ) - (n : ℝ) + (ℓ : ℝ)) ^ 2) + δ ^ 2 by
      push_cast; ring]; ring

/-- Reduction of `hjcRabiFreq` at `k = 0, δ = 0` (`line 956`). -/
theorem hjcRabiFreq_resonant_zero (ℓ n : ℕ) (β : ℝ) : hjcRabiFreq ℓ n 0 0 β =
    2 * Real.sqrt (β ^ 2 * ((n + 1 : ℕ) : ℝ) * (2 * (ℓ : ℝ) - (n : ℝ) + 1)) := by
  rw [hjcRabiFreq_apply]; congr 2; push_cast; ring

/-! ### 3. Klauder–Perelomov Coherent-State Evolution and Finite-Sum Inversion -/

/-- Initial Klauder–Perelomov coherent state `(ψ_ξ^{hPT}, 0)` at level `m` (`\ref{cohh}`). -/
noncomputable def hjcCoherentInitial (m : ℕ) (ξ : ℂ) :
    WithLp 2 (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)) :=
  WithLp.toLp 2 (hptCoherentState m ξ, 0)

/-- Defining equality for `hjcCoherentInitial`. -/
theorem hjcCoherentInitial_def : hjcCoherentInitial = fun (m : ℕ) (ξ : ℂ) ↦
    WithLp.toLp 2 (hptCoherentState m ξ, (0 : Lp ℂ 2 (volume : Measure ℝ))) :=
  funext fun m ↦ funext fun ξ ↦ hjcCoherentInitial.eq_1 m ξ

/-- Pointwise evaluation of `hjcCoherentInitial`. -/
@[simp] theorem hjcCoherentInitial_apply (m : ℕ) (ξ : ℂ) :
    hjcCoherentInitial m ξ = WithLp.toLp 2 (hptCoherentState m ξ, 0) :=
  hjcCoherentInitial.eq_1 m ξ

/-- Finite bound-state expansion `\ref{cohh}` (`n < m`):
`Ψ_m^{hPT} = ∑_{n < m} C_m^n(ξ) Ψ_m^n`. -/
theorem hjcCoherentInitial_eq_sum (m : ℕ) (ξ : ℂ) :
    hjcCoherentInitial m ξ =
      ∑ n ∈ Finset.range m, hptCoherentCoeff m ξ n • hjcInitialFock m n := by
  apply WithLp.ofLp_injective 2
  rw [hjcCoherentInitial_apply, WithLp.ofLp_toLp, hptCoherentState_def, WithLp.ofLp_sum]
  simp only [WithLp.ofLp_smul, hjcInitialFock_apply]; rw [Prod.ext_iff]
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero,
    Finset.sum_const_zero, and_self]

/-- Unit normalization `‖hjcCoherentInitial m ξ‖ = 1` for `1 ≤ m`. -/
theorem norm_hjcCoherentInitial {m : ℕ} (hm : 1 ≤ m) (ξ : ℂ) :
    ‖hjcCoherentInitial m ξ‖ = 1 := by
  rw [hjcCoherentInitial_apply]; exact norm_withLp_fst_zero (norm_hptCoherentState hm ξ)

/-- Evolved Klauder–Perelomov coherent state for the `k`-partner hJC Hamiltonian (`n < ℓ + k`). -/
noncomputable def hjcCoherentEvolution (ℓ : ℕ) (k : ℤ) (ξ : ℂ) (δ β t : ℝ) :
    WithLp 2 (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)) :=
  ∑ n ∈ Finset.range ((ℓ : ℤ) + k).toNat,
    hptCoherentCoeff ((ℓ : ℤ) + k).toNat ξ n • hjcFockEvolution ℓ n k δ β t

/-- Defining equality for `hjcCoherentEvolution`. -/
theorem hjcCoherentEvolution_def :
    hjcCoherentEvolution = fun (ℓ : ℕ) (k : ℤ) (ξ : ℂ) (δ β t : ℝ) ↦
      ∑ n ∈ Finset.range ((ℓ : ℤ) + k).toNat,
        hptCoherentCoeff ((ℓ : ℤ) + k).toNat ξ n • hjcFockEvolution ℓ n k δ β t :=
  funext fun ℓ ↦ funext fun k ↦ funext fun ξ ↦ funext fun δ ↦ funext fun β ↦ funext fun t ↦
    hjcCoherentEvolution.eq_1 ℓ k ξ δ β t

/-- Pointwise evaluation of `hjcCoherentEvolution`. -/
@[simp] theorem hjcCoherentEvolution_apply (ℓ : ℕ) (k : ℤ) (ξ : ℂ) (δ β t : ℝ) :
    hjcCoherentEvolution ℓ k ξ δ β t = ∑ n ∈ Finset.range ((ℓ : ℤ) + k).toNat,
      hptCoherentCoeff ((ℓ : ℤ) + k).toNat ξ n • hjcFockEvolution ℓ n k δ β t :=
  hjcCoherentEvolution.eq_1 ℓ k ξ δ β t

private lemma inner_twoStateLp_hptBoundLp {m n₁ n₂ : ℕ} (h₁ : n₁ < m) (h₂ : n₂ < m)
    (c₁ c₂ : Fin 2 → ℂ) :
    inner ℂ (twoStateLp (hptBoundLp m n₁) (hptBoundLp (m + 1) (n₁ + 1)) c₁)
        (twoStateLp (hptBoundLp m n₂) (hptBoundLp (m + 1) (n₂ + 1)) c₂) =
      if n₁ = n₂ then star (c₁ 0) * c₂ 0 + star (c₁ 1) * c₂ 1 else 0 := by
  rw [twoStateLp_apply, twoStateLp_apply, WithLp.prod_inner_apply]
  simp only [inner_smul_left, inner_smul_right]
  by_cases h : n₁ = n₂
  · subst h; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_hptBoundLp h₁,
      norm_hptBoundLp (Nat.succ_lt_succ h₁)]; simp [mul_comm]
  · rw [inner_hptBoundLp_eq_zero h₁ h₂ h,
      inner_hptBoundLp_eq_zero (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂) (by omega)]; simp [h]

private lemma inner_hjcFockEvolution_sigma3Lp_eq_zero {ℓ : ℕ} {k : ℤ} {n₁ n₂ : ℕ}
    (h₁ : n₁ < ((ℓ : ℤ) + k).toNat) (h₂ : n₂ < ((ℓ : ℤ) + k).toNat) (hne : n₁ ≠ n₂)
    (δ β t : ℝ) : inner ℂ (hjcFockEvolution ℓ n₁ k δ β t)
      (sigma3Lp _ _ (hjcFockEvolution ℓ n₂ k δ β t)) = 0 := by
  rw [hjcFockEvolution_apply, hjcFockEvolution_apply]; dsimp only
  rw [twoStateLp_apply, twoStateLp_apply, sigma3Lp_apply, WithLp.prod_inner_apply]
  simp only [inner_neg_right, inner_smul_left, inner_smul_right]
  rw [inner_hptBoundLp_eq_zero h₁ h₂ hne,
    inner_hptBoundLp_eq_zero (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂) (by omega)]; simp

/-- Orthonormality of `{ Ψ_{ℓ+k}^n(t) | n < (ℓ + k).toNat }` in `WithLp 2 (L²(ℝ) × L²(ℝ))`. -/
theorem orthonormal_hjcFockEvolution (ℓ : ℕ) (k : ℤ) (δ β t : ℝ) :
    Orthonormal ℂ (fun n : Fin ((ℓ : ℤ) + k).toNat ↦ hjcFockEvolution ℓ n k δ β t) := by
  rw [orthonormal_iff_ite]; intro i j
  split_ifs with hij
  · subst hij; rw [hjcFockEvolution_apply, inner_twoStateLp_hptBoundLp i.isLt i.isLt]
    simp only [↓reduceIte, RCLike.star_def, Complex.conj_mul']
    exact_mod_cast twoStateEvolution_norm_sq _ _ _ t
  · rw [hjcFockEvolution_apply, hjcFockEvolution_apply,
      inner_twoStateLp_hptBoundLp i.isLt j.isLt, ite_eq_right_iff]
    exact fun h ↦ absurd (Fin.ext h) hij

/-- Exact unit normalization `‖hjcCoherentEvolution ℓ k ξ δ β t‖ = 1` for `1 ≤ (ℓ : ℤ) + k`. -/
theorem norm_hjcCoherentEvolution {ℓ : ℕ} {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k)
    (ξ : ℂ) (δ β t : ℝ) : ‖hjcCoherentEvolution ℓ k ξ δ β t‖ = 1 := by
  set m := ((ℓ : ℤ) + k).toNat
  have hinner : inner ℂ (hjcCoherentEvolution ℓ k ξ δ β t) (hjcCoherentEvolution ℓ k ξ δ β t) =
      ∑ n : Fin m, ((‖hptCoherentCoeff m ξ n‖ ^ 2 : ℝ) : ℂ) := by
    rw [hjcCoherentEvolution_apply, ← Fin.sum_univ_eq_sum_range
        (fun n ↦ hptCoherentCoeff m ξ n • hjcFockEvolution ℓ n k δ β t),
      (orthonormal_hjcFockEvolution ℓ k δ β t).inner_sum _ _ Finset.univ]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Complex.conj_mul', Complex.ofReal_pow]
  have hsum : ∑ n : Fin m, ((‖hptCoherentCoeff m ξ n‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, Fin.sum_univ_eq_sum_range (fun n ↦ ‖hptCoherentCoeff m ξ n‖ ^ 2),
      sum_norm_sq_hptCoherentCoeff (by omega : 1 ≤ m) ξ, Complex.ofReal_one]
  have hsq : ((‖hjcCoherentEvolution ℓ k ξ δ β t‖ : ℝ) : ℂ) ^ 2 = 1 :=
    (inner_self_eq_norm_sq_to_K _).symm.trans (hinner.trans hsum)
  nlinarith [norm_nonneg (hjcCoherentEvolution ℓ k ξ δ β t),
    (by exact_mod_cast hsq : ‖hjcCoherentEvolution ℓ k ξ δ β t‖ ^ 2 = 1)]

/-- Initial condition at `t = 0`:
`hjcCoherentEvolution ℓ k ξ δ β 0 = hjcCoherentInitial ((ℓ : ℤ) + k).toNat ξ`. -/
theorem hjcCoherentEvolution_zero (ℓ : ℕ) (k : ℤ) (ξ : ℂ) (δ β : ℝ) :
    hjcCoherentEvolution ℓ k ξ δ β 0 = hjcCoherentInitial ((ℓ : ℤ) + k).toNat ξ := by
  rw [hjcCoherentEvolution_apply, hjcCoherentInitial_eq_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [hjcFockEvolution_zero]

/-- Finite-sum coherent-state atomic inversion (`\ref{wa}`, truncated to `n < (ℓ + k).toNat`). -/
noncomputable def hjcCoherentInversion (ℓ : ℕ) (k : ℤ) (ξ : ℂ) (δ β t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ((ℓ : ℤ) + k).toNat,
    ‖hptCoherentCoeff ((ℓ : ℤ) + k).toNat ξ n‖ ^ 2 * hjcAtomicInversion ℓ n k δ β t

/-- Defining equality for `hjcCoherentInversion`. -/
theorem hjcCoherentInversion_def :
    hjcCoherentInversion = fun (ℓ : ℕ) (k : ℤ) (ξ : ℂ) (δ β t : ℝ) ↦
      ∑ n ∈ Finset.range ((ℓ : ℤ) + k).toNat,
        ‖hptCoherentCoeff ((ℓ : ℤ) + k).toNat ξ n‖ ^ 2 * hjcAtomicInversion ℓ n k δ β t :=
  funext fun ℓ ↦ funext fun k ↦ funext fun ξ ↦ funext fun δ ↦ funext fun β ↦ funext fun t ↦
    hjcCoherentInversion.eq_1 ℓ k ξ δ β t

/-- Pointwise evaluation of `hjcCoherentInversion`. -/
@[simp] theorem hjcCoherentInversion_apply (ℓ : ℕ) (k : ℤ) (ξ : ℂ) (δ β t : ℝ) :
    hjcCoherentInversion ℓ k ξ δ β t = ∑ n ∈ Finset.range ((ℓ : ℤ) + k).toNat,
      ‖hptCoherentCoeff ((ℓ : ℤ) + k).toNat ξ n‖ ^ 2 * hjcAtomicInversion ℓ n k δ β t :=
  hjcCoherentInversion.eq_1 ℓ k ξ δ β t

/-- Exact identity between `hjcCoherentInversion` and `⟪Ψ^C(t), σ₃ Ψ^C(t)⟫.re`. -/
theorem hjcCoherentInversion_eq_inner (ℓ : ℕ) (k : ℤ) (ξ : ℂ) (δ β t : ℝ) :
    hjcCoherentInversion ℓ k ξ δ β t =
      (inner ℂ (hjcCoherentEvolution ℓ k ξ δ β t)
        (sigma3Lp _ _ (hjcCoherentEvolution ℓ k ξ δ β t))).re := by
  set m := ((ℓ : ℤ) + k).toNat
  have hsig : sigma3Lp _ _ (hjcCoherentEvolution ℓ k ξ δ β t) = ∑ j ∈ Finset.range m,
      hptCoherentCoeff m ξ j • sigma3Lp _ _ (hjcFockEvolution ℓ j k δ β t) := by
    rw [hjcCoherentEvolution_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  have hinner :
      inner ℂ (hjcCoherentEvolution ℓ k ξ δ β t)
          (sigma3Lp _ _ (hjcCoherentEvolution ℓ k ξ δ β t)) =
        ∑ i ∈ Finset.range m, ((‖hptCoherentCoeff m ξ i‖ ^ 2 : ℝ) : ℂ) *
          inner ℂ (hjcFockEvolution ℓ i k δ β t)
            (sigma3Lp _ _ (hjcFockEvolution ℓ i k δ β t)) := by
    rw [hsig, hjcCoherentEvolution_apply, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right]; dsimp only [m]
      rw [← mul_assoc, Complex.conj_mul', Complex.ofReal_pow]
    · intro j hj hne
      rw [inner_smul_left, inner_smul_right, inner_hjcFockEvolution_sigma3Lp_eq_zero
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne.symm δ β t, mul_zero, mul_zero]
    · exact fun hnot ↦ absurd hi hnot
  rw [hjcCoherentInversion_apply, hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl

/-- Boundedness `|W_ℓ^C(t, k, δ)| ≤ 1` for all `ℓ, k, ξ, δ, β, t`. -/
theorem abs_hjcCoherentInversion_le_one (ℓ : ℕ) (k : ℤ) (ξ : ℂ) (δ β t : ℝ) :
    |hjcCoherentInversion ℓ k ξ δ β t| ≤ 1 := by
  set m := ((ℓ : ℤ) + k).toNat
  by_cases hm : 1 ≤ m
  · rw [hjcCoherentInversion_apply]
    calc |∑ n ∈ Finset.range m, ‖hptCoherentCoeff m ξ n‖ ^ 2 * hjcAtomicInversion ℓ n k δ β t|
        ≤ ∑ n ∈ Finset.range m,
            |‖hptCoherentCoeff m ξ n‖ ^ 2 * hjcAtomicInversion ℓ n k δ β t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range m, ‖hptCoherentCoeff m ξ n‖ ^ 2 * 1 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (abs_hjcAtomicInversion_le_one (Finset.mem_range.mp hn) δ β t) (sq_nonneg _)
      _ = 1 := by simp only [mul_one, sum_norm_sq_hptCoherentCoeff hm ξ]
  · have hm0 : m = 0 := by omega
    rw [hjcCoherentInversion_apply]
    change |∑ n ∈ Finset.range m,
      ‖hptCoherentCoeff m ξ n‖ ^ 2 * hjcAtomicInversion ℓ n k δ β t| ≤ 1
    rw [hm0, Finset.range_zero, Finset.sum_empty, abs_zero]; exact zero_le_one

end Papers.arxiv_2610_39401
