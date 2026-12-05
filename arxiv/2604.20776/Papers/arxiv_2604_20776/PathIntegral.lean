module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo A. Pachon, Andres D. Gomez, "Path
   integral formulation of finite-dimensional quantum mechanics in discrete phase space",
   arXiv:2604.20776 (v1), https://arxiv.org/abs/2604.20776. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2604_20776.WignerPropagator

import Mathlib.Analysis.Matrix.Normed

/-!
# Discrete Phase-Space Path Integral Formulation

Composition law, time slicing, symbol-level short-time expansion and quadratic Moyal remainder,
exactness for diagonal Hamiltonians, discrete Marinov phase-space action
$S_{\mathtt{W}}[\gamma,\xi,t]$, sum-over-paths representation, $\xi = 0$ sector analysis, and
linearized pseudo-classical commensurability regime on $(\mathbb{Z}_d)^{2n}$.

## Main declarations

- `Papers.arxiv_2604_20776.wignerPropagator_mul`,
  `Papers.arxiv_2604_20776.wignerPropagator_pow`: semigroup composition law and $N$-step time
  slicing of the discrete Wigner propagator.
- `Papers.arxiv_2604_20776.shortTimeSymbol`,
  `Papers.arxiv_2604_20776.phaseSpaceFn_exp_sub_shortTimeSymbol_isBigO`,
  `Papers.arxiv_2604_20776.phaseSpaceFn_exp_diagonal_eq_shortTimeSymbol`: symbol-level
  short-time expansion $\exp(-i\tau H_{\mathtt{W}}/\hbar)$, $O(\tau^3)$ Moyal-discrepancy
  remainder, and exactness at all orders for diagonal Hamiltonians.
- `Papers.arxiv_2604_20776.shortTimeKernel`,
  `Papers.arxiv_2604_20776.shortTimeKernel_eq_subst`,
  `Papers.arxiv_2604_20776.shortTimeKernel_eq_midpoint`: single-step short-time propagator and
  its midpoint form.
- `Papers.arxiv_2604_20776.PhasePoint`, `Papers.arxiv_2604_20776.multiSymplecticProd`,
  `Papers.arxiv_2604_20776.discreteMarinovAction`,
  `Papers.arxiv_2604_20776.pathSum_eq_sum_exp_discreteMarinovAction`: $n$-qudit discrete
  Marinov action $S_{\mathtt{W}}[\gamma,\xi,t]$ and sum-over-paths identity.
- `Papers.arxiv_2604_20776.xiZeroSector`,
  `Papers.arxiv_2604_20776.xiZeroSector_eq_sum`,
  `Papers.arxiv_2604_20776.xiZeroSector_im_ne_zero`,
  `Papers.arxiv_2604_20776.tendsto_xiZeroSector_atTop`: closed-form $\xi = 0$ sector, finite-$N$
  non-reality, and $N \to \infty$ uniform collapse $1/d^{2n}$.
- `Papers.arxiv_2604_20776.liftedAffineSymbol`,
  `Papers.arxiv_2604_20776.IsStrictlyCommensurate`,
  `Papers.arxiv_2604_20776.liftedShortTimeKernel_of_isStrictlyCommensurate`: linearized action
  and deterministic toroidal shift under strict commensurability.

## Source correspondence

Corresponds to Section 5 of `fdHspd.tex`
(`arXiv:2604.20776v1`):
- `\label{eq:composition}`, `\label{eq:slicing}`: `wignerPropagator_mul`, `wignerPropagator_pow`.
- `\label{eq:shorttime}`, `\label{eq:shorttimeerror}`: `shortTimeSymbol`,
  `phaseSpaceFn_exp_sub_shortTimeSymbol_isBigO`, `phaseSpaceFn_exp_diagonal_eq_shortTimeSymbol`.
- `\label{eq:shorttimeK}`: `shortTimeKernel`, `shortTimeKernel_eq_subst`,
  `shortTimeKernel_eq_midpoint`.
- `\label{eq:pathsum}`, `\label{eq:discreteaction}`: `PhasePoint`,
  `multiSymplecticProd`, `discreteMarinovAction`, `pathSum_eq_sum_exp_discreteMarinovAction`.
- `\label{eq:xizero}`: `xiZeroSector`, `xiZeroSector_eq_sum`, `xiZeroSector_im_ne_zero`,
  `tendsto_xiZeroSector_atTop`.
- `\label{sec:classicallimit}`, `\label{eq:linearH_diff}`–`\label{eq:discreteHamilton}`:
  `liftedAffineSymbol`, `liftedAffineSymbol_diff`, `IsStrictlyCommensurate`,
  `liftedShortTimeKernel_of_isStrictlyCommensurate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_20776

open Complex Matrix WeylHeisenberg Filter Asymptotics

/-! ### 1. Composition law and time slicing -/

section CompositionAndSlicing

variable {d : ℕ}

/-- Semigroup composition law for the discrete Wigner propagator:
`G_W(U₁ U₂; m'', n''; m, n) = ∑_{m', n'} G_W(U₁; m'', n''; m', n') G_W(U₂; m', n'; m, n)`
for odd `d`. -/
theorem wignerPropagator_mul [NeZero d] (hd : Odd d)
    (U₁ U₂ : Matrix (ZMod d) (ZMod d) ℂ) (m'' n'' m n : ZMod d) :
    wignerPropagator (U₁ * U₂) m'' n'' m n =
      ∑ m' : ZMod d, ∑ n' : ZMod d,
        wignerPropagator U₁ m'' n'' m' n' * wignerPropagator U₂ m' n' m n := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h1 := wignerFnComplex_conj_conjTranspose_eq_sum_wignerPropagator hd (U₁ * U₂)
    (phasePointOp m n) m'' n''
  have hpoint : ∀ a b : ZMod d,
      wignerFnComplex (phasePointOp (d := d) m n) a b =
        if a = m ∧ b = n then 1 else 0 := fun a b ↦ by
    rw [wignerFnComplex_eq_inv_card_mul_trace_phasePointOp hd, Matrix.trace_mul_comm,
      trace_phasePointOp_mul hd]
    by_cases hab : a = m ∧ b = n
    · simp [hab, inv_mul_cancel₀ hd_ne]
    · simp [hab]
  simp_rw [hpoint] at h1
  rw [Finset.sum_eq_single m] at h1
  · rw [Finset.sum_eq_single n] at h1
    · simp only [and_self, ite_true, mul_one] at h1
      rw [← h1]
      have hassoc : (U₁ * U₂) * phasePointOp m n * (U₁ * U₂)ᴴ =
          U₁ * (U₂ * phasePointOp m n * U₂ᴴ) * U₁ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hassoc, wignerFnComplex_conj_conjTranspose_eq_sum_wignerPropagator hd U₁]
      refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
      congr 1
      have h2 := wignerFnComplex_conj_conjTranspose_eq_sum_wignerPropagator hd U₂
        (phasePointOp m n) m' n'
      simp_rw [hpoint] at h2
      rw [Finset.sum_eq_single m] at h2
      · rw [Finset.sum_eq_single n] at h2
        · simp only [and_self, ite_true, mul_one] at h2
          exact h2
        · intro b _ hb; simp [hb]
        · intro h0; exact (h0 (Finset.mem_univ n)).elim
      · intro a _ ha; simp [ha]
      · intro h0; exact (h0 (Finset.mem_univ m)).elim
    · intro b _ hb; simp [hb]
    · intro h0; exact (h0 (Finset.mem_univ n)).elim
  · intro a _ ha; simp [ha]
  · intro h0; exact (h0 (Finset.mem_univ m)).elim

/-- Path evaluation at slice index `i : Fin (N + 2)` given endpoints `μ₀, μ_N` and `N`
intermediate phase-space points `γ : Fin N → ZMod d × ZMod d`. -/
def slicePoint {d N : ℕ} (μ₀ μ_N : ZMod d × ZMod d)
    (γ : Fin N → ZMod d × ZMod d) (i : Fin (N + 2)) : ZMod d × ZMod d :=
  Fin.cases μ₀ (Fin.lastCases μ_N γ) i

@[simp]
theorem slicePoint_zero {d N : ℕ} (μ₀ μ_N : ZMod d × ZMod d)
    (γ : Fin N → ZMod d × ZMod d) :
    slicePoint μ₀ μ_N γ 0 = μ₀ := rfl

@[simp]
theorem slicePoint_last {d N : ℕ} (μ₀ μ_N : ZMod d × ZMod d)
    (γ : Fin N → ZMod d × ZMod d) :
    slicePoint μ₀ μ_N γ (Fin.last (N + 1)) = μ_N := by
  rw [← Fin.succ_last, slicePoint, Fin.cases_succ, Fin.lastCases_last]

@[simp]
theorem slicePoint_succ_castSucc {d N : ℕ} (μ₀ μ_N : ZMod d × ZMod d)
    (γ : Fin N → ZMod d × ZMod d) (j : Fin N) :
    slicePoint μ₀ μ_N γ j.castSucc.succ = γ j := by
  simp [slicePoint, Fin.lastCases_castSucc]

/-- Time-sliced propagator identity for `N + 1` steps:
`G_W(U^{N+1}; μ, μ₀) = ∑_{μ₁,…,μ_N} ∏_{i=0}^{N} G_W(U; μ_{i+1}, μ_i)`. -/
theorem wignerPropagator_pow [NeZero d] (hd : Odd d)
    (U : Matrix (ZMod d) (ZMod d) ℂ) (N : ℕ) (μ μ₀ : ZMod d × ZMod d) :
    wignerPropagator (U ^ (N + 1)) μ.1 μ.2 μ₀.1 μ₀.2 =
      ∑ γ : Fin N → ZMod d × ZMod d,
        ∏ i : Fin (N + 1),
          wignerPropagator U
            (slicePoint μ₀ μ γ i.succ).1 (slicePoint μ₀ μ γ i.succ).2
            (slicePoint μ₀ μ γ i.castSucc).1 (slicePoint μ₀ μ γ i.castSucc).2 := by
  induction N generalizing μ with
  | zero =>
    have huniq : Unique (Fin 0 → ZMod d × ZMod d) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique, Fin.prod_univ_one]
    simp only [zero_add, pow_one]
    rfl
  | succ N ih =>
    rw [pow_succ', wignerPropagator_mul hd U (U ^ (N + 1)) μ.1 μ.2 μ₀.1 μ₀.2]
    have hprod_sum :
        (∑ m' : ZMod d, ∑ n' : ZMod d,
          wignerPropagator U μ.1 μ.2 m' n' *
            wignerPropagator (U ^ (N + 1)) m' n' μ₀.1 μ₀.2) =
        ∑ μ' : ZMod d × ZMod d,
          wignerPropagator U μ.1 μ.2 μ'.1 μ'.2 *
            wignerPropagator (U ^ (N + 1)) μ'.1 μ'.2 μ₀.1 μ₀.2 := by
      rw [Fintype.sum_prod_type]
    rw [hprod_sum]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (N + 1) ↦ ZMod d × ZMod d))
      _ _ fun ⟨μ', γ'⟩ ↦ ?_
    set γ : Fin (N + 1) → ZMod d × ZMod d := Fin.snoc γ' μ'
    have hγ_last : γ (Fin.last N) = μ' :=
      Fin.snoc_last (α := fun _ : Fin (N + 1) ↦ ZMod d × ZMod d) μ' γ'
    have hγ_init : Fin.init γ = γ' :=
      Fin.init_snoc (α := fun _ : Fin (N + 1) ↦ ZMod d × ZMod d) μ' γ'
    dsimp only [Fin.snocEquiv, Equiv.coe_fn_mk]
    change wignerPropagator U μ.1 μ.2 μ'.1 μ'.2 *
        ∏ i : Fin (N + 1),
          wignerPropagator U
            (slicePoint μ₀ μ' γ' i.succ).1 (slicePoint μ₀ μ' γ' i.succ).2
            (slicePoint μ₀ μ' γ' i.castSucc).1 (slicePoint μ₀ μ' γ' i.castSucc).2 =
      ∏ i : Fin (N + 2),
        wignerPropagator U
          (slicePoint μ₀ μ γ i.succ).1 (slicePoint μ₀ μ γ i.succ).2
          (slicePoint μ₀ μ γ i.castSucc).1 (slicePoint μ₀ μ γ i.castSucc).2
    symm
    rw [Fin.prod_univ_castSucc]
    have hlast :
        wignerPropagator U
          (slicePoint μ₀ μ γ (Fin.last (N + 1)).succ).1
          (slicePoint μ₀ μ γ (Fin.last (N + 1)).succ).2
          (slicePoint μ₀ μ γ (Fin.last (N + 1)).castSucc).1
          (slicePoint μ₀ μ γ (Fin.last (N + 1)).castSucc).2 =
        wignerPropagator U μ.1 μ.2 μ'.1 μ'.2 := by
      have h1 : slicePoint μ₀ μ γ (Fin.last (N + 2)) = μ := slicePoint_last μ₀ μ γ
      have h2 : slicePoint μ₀ μ γ (Fin.last (N + 1)).castSucc = μ' := by
        have hcast : (Fin.last (N + 1)).castSucc = ((Fin.last N : Fin (N + 1)).castSucc).succ := by
          ext; simp
        rw [hcast]
        change Fin.lastCases μ γ (Fin.last N).castSucc = μ'
        rw [Fin.lastCases_castSucc, hγ_last]
      change wignerPropagator U
        (slicePoint μ₀ μ γ (Fin.last (N + 2))).1
        (slicePoint μ₀ μ γ (Fin.last (N + 2))).2
        (slicePoint μ₀ μ γ (Fin.last (N + 1)).castSucc).1
        (slicePoint μ₀ μ γ (Fin.last (N + 1)).castSucc).2 = _
      rw [h1, h2]
    rw [hlast, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hfront : ∀ k : Fin (N + 2),
        slicePoint μ₀ μ' γ' k = slicePoint μ₀ μ γ k.castSucc := by
      intro k
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro j
        by_cases hj : j = Fin.last N
        · subst hj
          have h1 : slicePoint μ₀ μ' γ' (Fin.last N).succ = μ' := slicePoint_last μ₀ μ' γ'
          have h2 : (Fin.last N).succ.castSucc = ((Fin.last N : Fin (N + 1)).castSucc).succ := by
            ext; simp
          rw [h1, h2, slicePoint_succ_castSucc, hγ_last]
        · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
          have h1 : slicePoint μ₀ μ' γ' r.castSucc.succ = γ' r :=
            slicePoint_succ_castSucc μ₀ μ' γ' r
          have h2 : r.castSucc.succ.castSucc = (r.castSucc.castSucc).succ := by
            ext; simp
          rw [h1, h2, slicePoint_succ_castSucc, ← hγ_init]
          rfl
    rw [hfront i.succ, hfront i.castSucc]
    rfl

end CompositionAndSlicing

/-! ### 2. Symbol-level short-time expansion, Moyal remainder, and diagonal exactness -/

section ShortTimeExpansion

variable {d : ℕ}

/-- Symbol-level short-time propagator `G_W^approx(m, n) = exp(-(i / ℏ) H_W(m, n) τ)`. -/
def shortTimeSymbol [NeZero d] (H : Matrix (ZMod d) (ZMod d) ℂ) (τ hbar : ℂ) (m n : ZMod d) : ℂ :=
  Complex.exp (-(Complex.I / hbar) * phaseSpaceFn H m n * τ)

/-- Definitional expansion of `shortTimeSymbol`. -/
theorem shortTimeSymbol_def [NeZero d] (H : Matrix (ZMod d) (ZMod d) ℂ)
    (τ hbar : ℂ) (m n : ZMod d) :
    shortTimeSymbol H τ hbar m n =
      Complex.exp (-(Complex.I / hbar) * phaseSpaceFn H m n * τ) := rfl

/-- The phase-space function of the identity operator is identically `1` for odd `d`. -/
@[simp]
theorem phaseSpaceFn_one [NeZero d] (hd : Odd d) (m n : ZMod d) :
    phaseSpaceFn (1 : Matrix (ZMod d) (ZMod d) ℂ) m n = 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [phaseSpaceFn_eq_trace_mul_phasePointOp hd, Matrix.one_mul, phasePointOp_def,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  simp_rw [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, dispOp_conjTranspose hd,
    trace_dispOp hd]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp only [neg_zero, zero_mul, sub_zero, rootOfUnity_zero, one_mul]
      exact inv_mul_cancel₀ hd_ne
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ 0)).elim

/-- Phase-space function of a diagonal operator `diag(E)` equals `E m` for odd `d`. -/
theorem phaseSpaceFn_diagonal [NeZero d] (hd : Odd d) (E : ZMod d → ℂ) (m n : ZMod d) :
    phaseSpaceFn (Matrix.diagonal E) m n = E m := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [phaseSpaceFn_def, Finset.sum_comm]
  have hinner : ∀ j : ZMod d,
      (∑ k : ZMod d, weylSymbol (Matrix.diagonal E) k j * rootOfUnity (j * n - k * m)) =
      if j = 0 then (d : ℂ) * E m else 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj
      have hterm : ∀ k : ZMod d,
          weylSymbol (Matrix.diagonal E) k 0 * rootOfUnity (0 * n - k * m) =
          ∑ r : ZMod d, E r * rootOfUnity (k * (r - m)) := fun k ↦ by
        simp only [weylSymbol_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.diagonal_apply, dispOp_apply hd, add_zero, zero_mul, zero_sub]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · simp only [ite_true]
          rw [mul_assoc, ← rootOfUnity_add]
          congr 2; ring
        · intro s _ hs; simp [Ne.symm hs]
        · intro h; exact (h (Finset.mem_univ r)).elim
      simp_rw [ite_true, hterm]
      rw [Finset.sum_comm]
      have hdiag : ∀ r : ZMod d,
          (∑ k : ZMod d, E r * rootOfUnity (k * (r - m))) =
          E r * ∑ k : ZMod d, rootOfUnity ((r - m) * k) := fun r ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 2; ring
      simp_rw [hdiag, sum_rootOfUnity_mul]
      rw [Finset.sum_eq_single m]
      · simp [mul_comm]
      · intro r _ hr
        have hrm : r - m ≠ 0 := sub_ne_zero.mpr hr
        simp [hrm]
      · intro h; exact (h (Finset.mem_univ m)).elim
    · simp only [hj, ite_false]
      simp only [weylSymbol_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, dispOp_apply hd]
      have hzero : ∀ k : ZMod d,
          (∑ r : ZMod d, ∑ s : ZMod d,
            (if r = s then E r else 0) *
              if s = r + j then rootOfUnity (k * r + k * j * (2 : ZMod d)⁻¹) else 0) = 0 := by
        intro k
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs with hrs hsr
        · exfalso
          apply hj
          calc j = (r + j) - r := by ring
            _ = s - r := by rw [← hsr]
            _ = r - r := by rw [← hrs]
            _ = 0 := sub_self r
        · simp
        · simp
        · simp
      simp_rw [hzero]
      simp
  simp_rw [hinner]
  rw [Finset.sum_eq_single 0]
  · simp only [ite_true]
    field_simp [hd_ne]
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ 0)).elim

private theorem hasSum_exp_normed {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] (x : E) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • x ^ k) (NormedSpace.exp x) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  simpa [NormedSpace.expSeries_apply_eq] using
    (NormedSpace.expSeries_summable (𝕂 := ℂ) x).hasSum

/-- Exactness of the symbol-level short-time expansion at all orders in `τ` for any
diagonal Hamiltonian `H = diag(E)` and odd `d`. -/
theorem phaseSpaceFn_exp_diagonal_eq_shortTimeSymbol [NeZero d] (hd : Odd d)
    (E : ZMod d → ℂ) (τ hbar : ℂ) (m n : ZMod d) :
    phaseSpaceFn (NormedSpace.exp ((-(Complex.I / hbar) * τ) • Matrix.diagonal E)) m n =
      shortTimeSymbol (Matrix.diagonal E) τ hbar m n := by
  have hsmul : (-(Complex.I / hbar) * τ) • Matrix.diagonal E =
      Matrix.diagonal (fun r : ZMod d ↦ -(Complex.I / hbar) * E r * τ) := by
    ext r s
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hsmul, Matrix.exp_diagonal, phaseSpaceFn_diagonal hd, shortTimeSymbol_def,
    phaseSpaceFn_diagonal hd, Complex.exp_eq_exp_ℂ]
  have hpi := Pi.hasSum.mp
    (hasSum_exp_normed (fun r : ZMod d ↦ -(Complex.I / hbar) * E r * τ)) m
  rw [← hpi.tsum_eq, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  refine tsum_congr fun k ↦ ?_
  simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul]

/-- Series expansion of `phaseSpaceFn (NormedSpace.exp (z • H)) m n` in powers of `z`. -/
theorem hasSum_phaseSpaceFn_exp [NeZero d] (H : Matrix (ZMod d) (ZMod d) ℂ)
    (z : ℂ) (m n : ZMod d) :
    HasSum
      (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * z ^ k * phaseSpaceFn (H ^ k) m n)
      (phaseSpaceFn (NormedSpace.exp (z • H)) m n) := by
  rw [phaseSpaceFn_def]
  have hweyl : ∀ k j : ZMod d,
      HasSum
        (fun r : ℕ ↦ (r.factorial : ℂ)⁻¹ * z ^ r * weylSymbol (H ^ r) k j *
          rootOfUnity (j * n - k * m))
        (weylSymbol (NormedSpace.exp (z • H)) k j * rootOfUnity (j * n - k * m)) := fun k j ↦ by
    have hdisp : ∀ a b : ZMod d,
        HasSum
          (fun r : ℕ ↦ (r.factorial : ℂ)⁻¹ * z ^ r * ((H ^ r) a b * dispOp k j b a))
          (NormedSpace.exp (z • H) a b * dispOp k j b a) := fun a b ↦ by
      open scoped Norms.Operator in
      have hexp_ab : HasSum (fun r : ℕ ↦ ((r.factorial : ℂ)⁻¹ • (z • H) ^ r) a b)
          (NormedSpace.exp (z • H) a b) :=
        Pi.hasSum.mp (Pi.hasSum.mp (hasSum_exp_normed (z • H)) a) b
      have hs := hexp_ab.mul_right (dispOp k j b a)
      refine hs.congr_fun fun r ↦ ?_
      rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have htr := hasSum_sum fun a (_ : a ∈ Finset.univ) ↦
      hasSum_sum fun b (_ : b ∈ Finset.univ) ↦ hdisp a b
    have htr' := htr.mul_right (rootOfUnity (j * n - k * m))
    refine htr'.congr_fun fun r ↦ ?_
    simp only [weylSymbol_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul]
  have houter := (hasSum_sum fun k (_ : k ∈ Finset.univ) ↦
    hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ hweyl k j).mul_left ((d : ℂ)⁻¹)
  refine houter.congr_fun fun r ↦ ?_
  simp only [phaseSpaceFn_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic Moyal-discrepancy expansion of the short-time propagator symbol:
`G_W(m, n) - exp(-i τ H_W(m, n)/ℏ) + (τ² / 2ℏ²)(H_W ⋆ H_W - H_W²)(m, n) = O(τ³)` as `τ → 0`. -/
theorem phaseSpaceFn_exp_sub_shortTimeSymbol_isBigO [NeZero d] (hd : Odd d)
    (H : Matrix (ZMod d) (ZMod d) ℂ) (hbar : ℝ) (hhbar : hbar ≠ 0) (m n : ZMod d) :
    (fun τ : ℝ ↦
      phaseSpaceFn (NormedSpace.exp ((-(Complex.I / (hbar : ℂ)) * (τ : ℂ)) • H)) m n -
        shortTimeSymbol H (τ : ℂ) (hbar : ℂ) m n +
        ((τ : ℂ) ^ 2 / (2 * (hbar : ℂ) ^ 2)) *
          (moyalStar (phaseSpaceFn H) (phaseSpaceFn H) m n -
            (phaseSpaceFn H m n) ^ 2))
    =O[nhds (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 3) := by
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let B : ℝ := 1 + ∑ r : ZMod d, ∑ s : ZMod d, ‖H r s‖
  have hB_pos : 0 < B := by
    dsimp only [B]
    have : 0 ≤ ∑ r : ZMod d, ∑ s : ZMod d, ‖H r s‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hB_ge_one : 1 ≤ B := by
    dsimp only [B]
    have : 0 ≤ ∑ r : ZMod d, ∑ s : ZMod d, ‖H r s‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hH_col : ∀ s : ZMod d, ∑ t : ZMod d, ‖H t s‖ ≤ B := fun s ↦ by
    dsimp only [B]
    have hsum : ∑ t : ZMod d, ‖H t s‖ ≤ ∑ t : ZMod d, ∑ u : ZMod d, ‖H t u‖ :=
      Finset.sum_le_sum fun t _ ↦
        Finset.single_le_sum (fun u _ ↦ norm_nonneg _) (Finset.mem_univ s)
    linarith
  have hpow_entry : ∀ (k : ℕ) (r s : ZMod d), ‖(H ^ k) r s‖ ≤ B ^ k := by
    intro k
    induction k with
    | zero =>
      intro r s
      rw [pow_zero, pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      intro r s
      rw [pow_succ, Matrix.mul_apply]
      calc ‖∑ t : ZMod d, (H ^ k) r t * H t s‖
          ≤ ∑ t : ZMod d, ‖(H ^ k) r t * H t s‖ := norm_sum_le _ _
        _ ≤ ∑ t : ZMod d, B ^ k * ‖H t s‖ := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (ih r t) (norm_nonneg _)
        _ = B ^ k * ∑ t : ZMod d, ‖H t s‖ := by rw [← Finset.mul_sum]
        _ ≤ B ^ k * B := mul_le_mul_of_nonneg_left (hH_col s) (pow_nonneg hB_pos.le k)
        _ = B ^ (k + 1) := by ring
  have hps_pow : ∀ k : ℕ, ‖phaseSpaceFn (H ^ k) m n‖ ≤ (d : ℝ) ^ 3 * B ^ k := by
    intro k
    rw [phaseSpaceFn_eq_trace_mul_phasePointOp hd]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hpp_entry : ∀ s r : ZMod d, ‖phasePointOp m n s r‖ ≤ (d : ℝ) := by
      intro s r
      rw [phasePointOp_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul,
        norm_inv, Complex.norm_natCast]
      have hro : ∀ x : ZMod d, ‖rootOfUnity x‖ = 1 := fun x ↦ by
        rw [rootOfUnity_def, Complex.norm_exp]
        have hre : (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (d : ℂ)).re = 0 := by
          have hrew : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (d : ℂ) =
              (((2 * Real.pi * (x.val : ℝ) / (d : ℝ) : ℝ)) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hrew, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
        rw [hre, Real.exp_zero]
      have hsum : ‖∑ a : ZMod d, (∑ b : ZMod d,
          rootOfUnity (a * m - b * n) • (dispOp a b)ᴴ) s r‖ ≤ (d : ℝ) ^ 2 := by
        calc ‖∑ a : ZMod d, (∑ b : ZMod d,
              rootOfUnity (a * m - b * n) • (dispOp a b)ᴴ) s r‖
            ≤ ∑ a : ZMod d, ‖(∑ b : ZMod d,
                rootOfUnity (a * m - b * n) • (dispOp a b)ᴴ) s r‖ := norm_sum_le _ _
          _ ≤ ∑ a : ZMod d, ∑ b : ZMod d,
                ‖(rootOfUnity (a * m - b * n) • (dispOp a b)ᴴ) s r‖ := by
                refine Finset.sum_le_sum fun a _ ↦ ?_
                rw [Matrix.sum_apply]
                exact norm_sum_le _ _
          _ ≤ ∑ _ : ZMod d, ∑ _ : ZMod d, (1 : ℝ) := by
                refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
                rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.conjTranspose_apply,
                  dispOp_apply hd, hro]
                split_ifs
                · simp [hro]
                · simp
          _ = (d : ℝ) ^ 2 := by simp [sq]
      calc ((d : ℝ)⁻¹) * ‖∑ c : ZMod d, (∑ j : ZMod d,
              rootOfUnity (c * m - j * n) • (dispOp c j)ᴴ) s r‖
          ≤ ((d : ℝ)⁻¹) * (d : ℝ) ^ 2 := by
              gcongr
        _ = (d : ℝ) := by field_simp [hd_pos.ne']
    rw [Matrix.trace]
    calc ‖∑ r : ZMod d, ((H ^ k) * phasePointOp m n) r r‖
        ≤ ∑ r : ZMod d, ‖((H ^ k) * phasePointOp m n) r r‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ZMod d, (d : ℝ) ^ 2 * B ^ k := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [Matrix.mul_apply]
          calc ‖∑ s : ZMod d, (H ^ k) r s * phasePointOp m n s r‖
              ≤ ∑ s : ZMod d, ‖(H ^ k) r s * phasePointOp m n s r‖ := norm_sum_le _ _
            _ ≤ ∑ _ : ZMod d, B ^ k * (d : ℝ) := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [norm_mul]
                exact mul_le_mul (hpow_entry k r s) (hpp_entry s r)
                  (norm_nonneg _) (pow_nonneg hB_pos.le k)
            _ = (d : ℝ) ^ 2 * B ^ k := by simp [sq]; ring
      _ = (d : ℝ) ^ 3 * B ^ k := by simp [pow_succ]; ring
  let K : ℝ := max B ‖phaseSpaceFn H m n‖
  have hK_ge_one : 1 ≤ K := le_trans hB_ge_one (le_max_left B _)
  let C : ℝ := ((d : ℝ) ^ 3 + 1) * (‖c‖ * K) ^ 3 * Real.exp (‖c‖ * K)
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
  let z : ℂ := c * (τ : ℂ)
  have hzK_norm : ‖z‖ * K ≤ (‖c‖ * K) * |τ| := by
    refine le_of_eq ?_
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hzK_le : ‖z‖ * K ≤ ‖c‖ * K := by
    calc ‖z‖ * K ≤ (‖c‖ * K) * |τ| := hzK_norm
      _ ≤ (‖c‖ * K) * 1 := mul_le_mul_of_nonneg_left hτ.le (by positivity)
      _ = ‖c‖ * K := mul_one _
  have h1 := hasSum_phaseSpaceFn_exp H z m n
  have h2 : HasSum
      (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * (z * phaseSpaceFn H m n) ^ k)
      (shortTimeSymbol H (τ : ℂ) (hbar : ℂ) m n) := by
    rw [shortTimeSymbol_def, Complex.exp_eq_exp_ℂ]
    have hs := hasSum_exp_normed (z * phaseSpaceFn H m n)
    have harg : -(Complex.I / (hbar : ℂ)) * phaseSpaceFn H m n * (τ : ℂ) =
        z * phaseSpaceFn H m n := by simp only [z, c]; ring
    rw [harg]
    simpa [smul_eq_mul] using hs
  have hdiff := (hasSum_nat_add_iff' 3).mpr (h1.sub h2)
  have h012 :
      (∑ k ∈ Finset.range 3,
        ((k.factorial : ℂ)⁻¹ * z ^ k * phaseSpaceFn (H ^ k) m n -
         (k.factorial : ℂ)⁻¹ * (z * phaseSpaceFn H m n) ^ k)) =
      -((τ : ℂ) ^ 2 / (2 * (hbar : ℂ) ^ 2)) *
        (moyalStar (phaseSpaceFn H) (phaseSpaceFn H) m n - (phaseSpaceFn H m n) ^ 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, pow_two, inv_one, one_mul, phaseSpaceFn_one hd,
      moyalStar_phaseSpaceFn_mul hd, z, c]
    field_simp [hhbar]
    rw [Complex.I_sq]
    ring
  rw [h012] at hdiff
  have hdiff' : HasSum
      (fun k : ℕ ↦
        ((k + 3).factorial : ℂ)⁻¹ * z ^ (k + 3) * phaseSpaceFn (H ^ (k + 3)) m n -
        ((k + 3).factorial : ℂ)⁻¹ * (z * phaseSpaceFn H m n) ^ (k + 3))
      (phaseSpaceFn (NormedSpace.exp ((-(Complex.I / (hbar : ℂ)) * (τ : ℂ)) • H)) m n -
        shortTimeSymbol H (τ : ℂ) (hbar : ℂ) m n +
        ((τ : ℂ) ^ 2 / (2 * (hbar : ℂ) ^ 2)) *
          (moyalStar (phaseSpaceFn H) (phaseSpaceFn H) m n - (phaseSpaceFn H m n) ^ 2)) := by
    convert hdiff using 1
    ring
  rw [← hdiff'.tsum_eq]
  have hterm_le : ∀ k : ℕ,
      ‖((k + 3).factorial : ℂ)⁻¹ * z ^ (k + 3) * phaseSpaceFn (H ^ (k + 3)) m n -
       ((k + 3).factorial : ℂ)⁻¹ * (z * phaseSpaceFn H m n) ^ (k + 3)‖ ≤
      ((d : ℝ) ^ 3 + 1) * (‖c‖ * K) ^ 3 * |τ ^ 3| * ((‖c‖ * K) ^ k / (k.factorial : ℝ)) := by
    intro k
    have hfac : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k 3)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfac_inv : (((k + 3).factorial : ℝ)⁻¹) ≤ ((k.factorial : ℝ)⁻¹) :=
      inv_anti₀ hfac_pos hfac
    have hzK3 : (‖z‖ * K) ^ (k + 3) ≤ (‖c‖ * K) ^ 3 * |τ ^ 3| * (‖c‖ * K) ^ k := by
      calc (‖z‖ * K) ^ (k + 3) = (‖z‖ * K) ^ 3 * (‖z‖ * K) ^ k := by ring
        _ ≤ ((‖c‖ * K) * |τ|) ^ 3 * (‖c‖ * K) ^ k :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hzK_norm 3)
              (pow_le_pow_left₀ (by positivity) hzK_le k) (by positivity) (by positivity)
        _ = (‖c‖ * K) ^ 3 * |τ ^ 3| * (‖c‖ * K) ^ k := by rw [abs_pow]; ring
    have h1_le :
        ‖((k + 3).factorial : ℂ)⁻¹ * z ^ (k + 3) * phaseSpaceFn (H ^ (k + 3)) m n‖ ≤
        (d : ℝ) ^ 3 * (‖c‖ * K) ^ 3 * |τ ^ 3| * ((‖c‖ * K) ^ k / (k.factorial : ℝ)) := by
      simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      have hps3 : ‖phaseSpaceFn (H ^ (k + 3)) m n‖ ≤ (d : ℝ) ^ 3 * K ^ (k + 3) :=
        (hps_pow _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hB_pos.le (le_max_left B _) _) (by positivity))
      calc (((k + 3).factorial : ℝ)⁻¹) * ‖z‖ ^ (k + 3) * ‖phaseSpaceFn (H ^ (k + 3)) m n‖
          ≤ ((k.factorial : ℝ)⁻¹) * ‖z‖ ^ (k + 3) * ((d : ℝ) ^ 3 * K ^ (k + 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac_inv (by positivity))
              hps3 (norm_nonneg _) (by positivity)
        _ = (d : ℝ) ^ 3 * ((‖z‖ * K) ^ (k + 3)) * ((k.factorial : ℝ)⁻¹) := by
            rw [mul_pow]; ring
        _ ≤ (d : ℝ) ^ 3 * ((‖c‖ * K) ^ 3 * |τ ^ 3| * (‖c‖ * K) ^ k) * ((k.factorial : ℝ)⁻¹) := by
            gcongr
        _ = (d : ℝ) ^ 3 * (‖c‖ * K) ^ 3 * |τ ^ 3| * ((‖c‖ * K) ^ k / (k.factorial : ℝ)) := by
            rw [div_eq_mul_inv]; ring
    have h2_le :
        ‖((k + 3).factorial : ℂ)⁻¹ * (z * phaseSpaceFn H m n) ^ (k + 3)‖ ≤
        1 * (‖c‖ * K) ^ 3 * |τ ^ 3| * ((‖c‖ * K) ^ k / (k.factorial : ℝ)) := by
      simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      calc (((k + 3).factorial : ℝ)⁻¹) * (‖z‖ * ‖phaseSpaceFn H m n‖) ^ (k + 3)
          ≤ ((k.factorial : ℝ)⁻¹) * (‖z‖ * K) ^ (k + 3) :=
            mul_le_mul hfac_inv
              (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left (le_max_right B _) (norm_nonneg z)) _)
              (by positivity) (by positivity)
        _ ≤ ((k.factorial : ℝ)⁻¹) * ((‖c‖ * K) ^ 3 * |τ ^ 3| * (‖c‖ * K) ^ k) := by
            gcongr
        _ = 1 * (‖c‖ * K) ^ 3 * |τ ^ 3| * ((‖c‖ * K) ^ k / (k.factorial : ℝ)) := by
            rw [div_eq_mul_inv]; ring
    calc ‖((k + 3).factorial : ℂ)⁻¹ * z ^ (k + 3) * phaseSpaceFn (H ^ (k + 3)) m n -
          ((k + 3).factorial : ℂ)⁻¹ * (z * phaseSpaceFn H m n) ^ (k + 3)‖
        ≤ ‖((k + 3).factorial : ℂ)⁻¹ * z ^ (k + 3) * phaseSpaceFn (H ^ (k + 3)) m n‖ +
          ‖((k + 3).factorial : ℂ)⁻¹ * (z * phaseSpaceFn H m n) ^ (k + 3)‖ := norm_sub_le _ _
      _ ≤ ((d : ℝ) ^ 3 + 1) * (‖c‖ * K) ^ 3 * |τ ^ 3| * ((‖c‖ * K) ^ k / (k.factorial : ℝ)) := by
          linarith [h1_le, h2_le]
  have hsum_maj : HasSum
      (fun k : ℕ ↦
        ((d : ℝ) ^ 3 + 1) * (‖c‖ * K) ^ 3 * |τ ^ 3| * ((‖c‖ * K) ^ k / (k.factorial : ℝ)))
      (C * |τ ^ 3|) := by
    have hexp0 : HasSum (fun k : ℕ ↦ (‖c‖ * K) ^ k / (k.factorial : ℝ)) (Real.exp (‖c‖ * K)) := by
      have hser1 : ∀ k : ℕ,
          (‖c‖ * K) ^ k / (k.factorial : ℝ) =
            (k.factorial : ℝ)⁻¹ • (‖c‖ * K) ^ k := fun k ↦ by
        rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
      have hser2 : ∀ k : ℕ,
          (NormedSpace.expSeries ℝ ℝ k fun _ ↦ ‖c‖ * K) =
            (k.factorial : ℝ)⁻¹ • (‖c‖ * K) ^ k := fun k ↦
        NormedSpace.expSeries_apply_eq (‖c‖ * K) k
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      have hs := (NormedSpace.expSeries_summable (𝕂 := ℝ) (‖c‖ * K)).hasSum
      rw [funext hser2] at hs
      exact hs.congr_fun hser1
    have hexp := hexp0.mul_left (((d : ℝ) ^ 3 + 1) * (‖c‖ * K) ^ 3 * |τ ^ 3|)
    convert hexp using 1
    simp only [C]; ring
  rw [Real.norm_eq_abs]
  have hsum_lhs : Summable fun k : ℕ ↦
      ‖((k + 3).factorial : ℂ)⁻¹ * z ^ (k + 3) * phaseSpaceFn (H ^ (k + 3)) m n -
        ((k + 3).factorial : ℂ)⁻¹ * (z * phaseSpaceFn H m n) ^ (k + 3)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_maj.summable
  exact (norm_tsum_le_tsum_norm hsum_lhs).trans
    ((hsum_lhs.tsum_le_tsum hterm_le hsum_maj.summable).trans hsum_maj.tsum_eq.le)

end ShortTimeExpansion

/-! ### 3. Short-time propagator kernel and midpoint representation -/

section ShortTimeKernel

variable {d : ℕ}

/-- Single-step short-time Wigner propagator:
`K(μ_i, μ_{i-1}) = (1/d²) ∑_{μ̃} ω^{-2 Δμ_i ∧ μ̃} exp((i/ℏ)[H_W(μ_i+μ̃) - H_W(μ_{i-1}-μ̃)] τ)`. -/
def shortTimeKernel [NeZero d] (H : Matrix (ZMod d) (ZMod d) ℂ) (τ hbar : ℂ)
    (μ' μ : ZMod d × ZMod d) : ℂ :=
  ((d : ℂ)⁻¹) ^ 2 * ∑ μt : ZMod d × ZMod d,
    rootOfUnity (-(2 : ZMod d) * symplecticProd (μ'.1 - μ.1, μ'.2 - μ.2) μt) *
      Complex.exp ((Complex.I / hbar) *
        (phaseSpaceFn H (μ'.1 + μt.1) (μ'.2 + μt.2) -
         phaseSpaceFn H (μ.1 - μt.1) (μ.2 - μt.2)) * τ)

/-- Substituting `shortTimeSymbol` into `wignerPropagator_eq_symplectic` yields `shortTimeKernel`
under `μ̃ ↦ -μ̃` for real `τ, ℏ` and real-valued symbol `H_W` (e.g., Hermitian `H`). -/
theorem shortTimeKernel_eq_subst [NeZero d] (H : Matrix (ZMod d) (ZMod d) ℂ)
    (hH_real : ∀ m n : ZMod d, (phaseSpaceFn H m n).im = 0)
    (τ hbar : ℝ) (μ' μ : ZMod d × ZMod d) :
    ((d : ℂ)⁻¹) ^ 2 * ∑ μt : ZMod d × ZMod d,
      rootOfUnity ((2 : ZMod d) * symplecticProd (μ'.1 - μ.1, μ'.2 - μ.2) μt) *
        shortTimeSymbol H (τ : ℂ) (hbar : ℂ) (μ.1 + μt.1) (μ.2 + μt.2) *
        star (shortTimeSymbol H (τ : ℂ) (hbar : ℂ) (μ'.1 - μt.1) (μ'.2 - μt.2)) =
      shortTimeKernel H (τ : ℂ) (hbar : ℂ) μ' μ := by
  rw [shortTimeKernel]
  congr 1
  refine (Fintype.sum_equiv (Equiv.neg (ZMod d × ZMod d)) _ _ fun μt ↦ ?_)
  simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, shortTimeSymbol_def,
    ← Complex.exp_conj, Complex.star_def, sub_neg_eq_add, ← sub_eq_add_neg]
  have hexp1 : (2 : ZMod d) * symplecticProd (μ'.1 - μ.1, μ'.2 - μ.2) μt =
      -(2 : ZMod d) * symplecticProd (μ'.1 - μ.1, μ'.2 - μ.2) (-μt.1, -μt.2) := by
    rw [symplecticProd_apply (μ'.1 - μ.1) (μ'.2 - μ.2) μt.1 μt.2,
      symplecticProd_apply (μ'.1 - μ.1) (μ'.2 - μ.2) (-μt.1) (-μt.2)]
    ring
  rw [hexp1, mul_assoc, ← Complex.exp_add]
  congr 2
  have hconj1 : (starRingEnd ℂ) (phaseSpaceFn H (μ'.1 - μt.1) (μ'.2 - μt.2)) =
      phaseSpaceFn H (μ'.1 - μt.1) (μ'.2 - μt.2) :=
    Complex.conj_eq_iff_im.mpr (hH_real _ _)
  simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  rw [hconj1]
  ring

/-- Equivalent midpoint form of `shortTimeKernel` for odd `d` under `μ̃ ↦ μ̃ + 2⁻¹ Δμ`,
with midpoint `μ̄ = (2⁻¹ (μ'.1 + μ.1), 2⁻¹ (μ'.2 + μ.2))`. -/
theorem shortTimeKernel_eq_midpoint [NeZero d] (hd : Odd d)
    (H : Matrix (ZMod d) (ZMod d) ℂ) (τ hbar : ℂ) (μ' μ : ZMod d × ZMod d) :
    shortTimeKernel H τ hbar μ' μ =
      ((d : ℂ)⁻¹) ^ 2 * ∑ μt : ZMod d × ZMod d,
        rootOfUnity (-(2 : ZMod d) * symplecticProd (μ'.1 - μ.1, μ'.2 - μ.2) μt) *
          Complex.exp ((Complex.I / hbar) *
            (phaseSpaceFn H ((2 : ZMod d)⁻¹ * (μ'.1 + μ.1) + μt.1)
              ((2 : ZMod d)⁻¹ * (μ'.2 + μ.2) + μt.2) -
             phaseSpaceFn H ((2 : ZMod d)⁻¹ * (μ'.1 + μ.1) - μt.1)
              ((2 : ZMod d)⁻¹ * (μ'.2 + μ.2) - μt.2)) * τ) := by
  set inv2 : ZMod d := (2 : ZMod d)⁻¹
  have h2 : (2 : ZMod d) * inv2 = 1 := two_mul_two_inv_zmod hd
  let shift : ZMod d × ZMod d := (inv2 * (μ'.1 - μ.1), inv2 * (μ'.2 - μ.2))
  rw [shortTimeKernel]
  congr 1
  refine (Fintype.sum_equiv (Equiv.addRight shift) _ _ fun μt ↦ ?_)
  simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, shift]
  have hsymp : symplecticProd (μ'.1 - μ.1, μ'.2 - μ.2)
      (μt + (inv2 * (μ'.1 - μ.1), inv2 * (μ'.2 - μ.2))) =
      symplecticProd (μ'.1 - μ.1, μ'.2 - μ.2) μt := by
    rw [symplecticProd_apply (μ'.1 - μ.1) (μ'.2 - μ.2)
        (μt + (inv2 * (μ'.1 - μ.1), inv2 * (μ'.2 - μ.2))).1
        (μt + (inv2 * (μ'.1 - μ.1), inv2 * (μ'.2 - μ.2))).2,
      symplecticProd_apply (μ'.1 - μ.1) (μ'.2 - μ.2) μt.1 μt.2]
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  have hm1 : inv2 * (μ'.1 + μ.1) + (μt.1 + inv2 * (μ'.1 - μ.1)) = μ'.1 + μt.1 := by
    calc inv2 * (μ'.1 + μ.1) + (μt.1 + inv2 * (μ'.1 - μ.1))
        = ((2 : ZMod d) * inv2) * μ'.1 + μt.1 := by ring
      _ = μ'.1 + μt.1 := by rw [h2]; ring
  have hn1 : inv2 * (μ'.2 + μ.2) + (μt.2 + inv2 * (μ'.2 - μ.2)) = μ'.2 + μt.2 := by
    calc inv2 * (μ'.2 + μ.2) + (μt.2 + inv2 * (μ'.2 - μ.2))
        = ((2 : ZMod d) * inv2) * μ'.2 + μt.2 := by ring
      _ = μ'.2 + μt.2 := by rw [h2]; ring
  have hm2 : inv2 * (μ'.1 + μ.1) - (μt.1 + inv2 * (μ'.1 - μ.1)) = μ.1 - μt.1 := by
    calc inv2 * (μ'.1 + μ.1) - (μt.1 + inv2 * (μ'.1 - μ.1))
        = ((2 : ZMod d) * inv2) * μ.1 - μt.1 := by ring
      _ = μ.1 - μt.1 := by rw [h2]; ring
  have hn2 : inv2 * (μ'.2 + μ.2) - (μt.2 + inv2 * (μ'.2 - μ.2)) = μ.2 - μt.2 := by
    calc inv2 * (μ'.2 + μ.2) - (μt.2 + inv2 * (μ'.2 - μ.2))
        = ((2 : ZMod d) * inv2) * μ.2 - μt.2 := by ring
      _ = μ.2 - μt.2 := by rw [h2]; ring
  rw [hsymp, hm1, hn1, hm2, hn2]

end ShortTimeKernel

/-! ### 4. Multi-qudit discrete Marinov action, sum over paths, and ξ = 0 sector -/

section MultiQuditPathIntegral

/-- Discrete phase space `(ℤ_d)^{2n}` of an `n`-qudit system. -/
abbrev PhasePoint (n d : ℕ) := Fin n → ZMod d × ZMod d

/-- Multi-qudit discrete symplectic form `μ ∧ ν = ∑_{a=1}^n (m_a ν_{a,2} - n_a ν_{a,1})`
on `(ℤ_d)^{2n}`. -/
def multiSymplecticProd {n d : ℕ} (μ ν : PhasePoint n d) : ZMod d :=
  ∑ a : Fin n, symplecticProd (μ a) (ν a)

@[simp]
theorem multiSymplecticProd_zero_right {n d : ℕ} (μ : PhasePoint n d) :
    multiSymplecticProd μ 0 = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [← Prod.mk.eta (p := μ a), Pi.zero_apply, ← Prod.mk_zero_zero, symplecticProd_apply]
  ring

/-- Multi-qudit single-step short-time propagator on `(ℤ_d)^{2n}`. -/
def multiShortTimeKernel {n d : ℕ} [NeZero d] (H_W : PhasePoint n d → ℂ) (τ hbar : ℂ)
    (μ' μ : PhasePoint n d) : ℂ :=
  ((d : ℂ)⁻¹) ^ (2 * n) * ∑ ξ : PhasePoint n d,
    rootOfUnity (-(2 : ZMod d) * multiSymplecticProd (μ' - μ) ξ) *
      Complex.exp ((Complex.I / hbar) * (H_W (μ' + ξ) - H_W (μ - ξ)) * τ)

/-- Discrete Marinov phase-space action:
`S_W[γ, ξ, t] = -(4π/d) ∑_i (Δγ_i ∧ ξ_i) + (1/ℏ) ∑_i [H_W(γ_i+ξ_i) - H_W(γ_{i-1}-ξ_i)] τ`
with `τ = t / N`. -/
def discreteMarinovAction {n d : ℕ} (H_W : PhasePoint n d → ℂ)
    (t hbar : ℝ) (N : ℕ) (γ : Fin (N + 1) → PhasePoint n d)
    (ξ : Fin N → PhasePoint n d) : ℝ :=
  -(4 * Real.pi / (d : ℝ)) *
      (∑ i : Fin N, ((multiSymplecticProd (γ i.succ - γ i.castSucc) (ξ i)).val : ℝ)) +
    (1 / hbar) * (∑ i : Fin N, (H_W (γ i.succ + ξ i) - H_W (γ i.castSucc - ξ i)).re) *
      (t / (N : ℝ))

/-- Bridge between the real angle `-(4π / d) · k.val` in `discreteMarinovAction` and the
`d`-th root of unity `ω^{-2 k}` in the time-sliced product. -/
theorem exp_neg_four_pi_div_mul_val_eq_rootOfUnity {d : ℕ} [NeZero d] (k : ZMod d) :
    Complex.exp (Complex.I * ((-(4 * Real.pi / (d : ℝ)) * (k.val : ℝ) : ℝ) : ℂ)) =
      rootOfUnity (-(2 : ZMod d) * k) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [rootOfUnity_def, Complex.exp_eq_exp_iff_exists_int]
  have hmod : (((-(2 : ZMod d) * k).val : ℤ) - (-2 * (k.val : ℤ))) % (d : ℤ) = 0 := by
    rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hmod
  refine ⟨-m, ?_⟩
  have hm_cast : (((-(2 : ZMod d) * k).val : ℂ)) = -2 * (k.val : ℂ) + (d : ℂ) * (m : ℂ) := by
    exact_mod_cast (by linear_combination hm : ((-(2 : ZMod d) * k).val : ℤ) = -2 * k.val + d * m)
  push_cast
  rw [hm_cast]
  field_simp [hd_ne]
  ring

/-- Sum-over-paths identity:
the `(1 / d^{2n})^N`-normalized sum of `exp(i S_W[γ, ξ, t])` over all discrete paths
`(γ, ξ)` with fixed endpoints `(μ₀, μ)` equals the time-sliced product of `multiShortTimeKernel`
at `τ = t / N` for every `N ≥ 1`. -/
theorem pathSum_eq_sum_exp_discreteMarinovAction {n d : ℕ} [NeZero d]
    (H_W : PhasePoint n d → ℂ) (hH_real : ∀ x : PhasePoint n d, (H_W x).im = 0)
    (t hbar : ℝ) (N : ℕ) (hN : N ≠ 0) (μ₀ μ : PhasePoint n d) :
    ((d : ℂ)⁻¹) ^ (2 * n * N) *
      ∑ γ_int : Fin (N - 1) → PhasePoint n d, ∑ ξ : Fin N → PhasePoint n d,
        Complex.exp (Complex.I *
          (discreteMarinovAction H_W t hbar N
            (Fin.cases μ₀ (Fin.lastCases μ
              (fun j : Fin (N - 1) ↦ γ_int j)) ∘ Fin.cast (by omega)) ξ : ℂ)) =
      ∑ γ_int : Fin (N - 1) → PhasePoint n d,
        ∏ i : Fin N,
          multiShortTimeKernel H_W ((t : ℂ) / (N : ℂ)) (hbar : ℂ)
            ((Fin.cases μ₀ (Fin.lastCases μ γ_int) ∘ Fin.cast (by omega)) i.succ)
            ((Fin.cases μ₀ (Fin.lastCases μ γ_int) ∘ Fin.cast (by omega)) i.castSucc) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ_int _ ↦ ?_
  set γ : Fin (N + 1) → PhasePoint n d :=
    Fin.cases μ₀ (Fin.lastCases μ γ_int) ∘ Fin.cast (by omega)
  simp only [multiShortTimeKernel, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, Fintype.prod_sum]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [← Complex.exp_sum]
  simp only [discreteMarinovAction, ofReal_add, ofReal_mul, ofReal_neg, ofReal_div,
    ofReal_natCast, ofReal_ofNat, ofReal_sum, ofReal_one]
  have hsymp_prod :
      (∏ i : Fin N,
        rootOfUnity (-(2 : ZMod d) * multiSymplecticProd (γ i.succ - γ i.castSucc) (ξ i))) =
      Complex.exp (Complex.I * (-(4 * (Real.pi : ℂ) / (d : ℂ)) *
        ∑ i : Fin N, ((multiSymplecticProd (γ i.succ - γ i.castSucc) (ξ i)).val : ℂ))) := by
    simp_rw [← exp_neg_four_pi_div_mul_val_eq_rootOfUnity, ← Complex.exp_sum]
    congr 1
    simp only [ofReal_mul, ofReal_neg, ofReal_div, ofReal_natCast, ofReal_ofNat, Finset.mul_sum]
  rw [hsymp_prod, ← Complex.exp_add]
  congr 1
  have hre_sum :
      (∑ i : Fin N, ((H_W (γ i.succ + ξ i) - H_W (γ i.castSucc - ξ i)).re : ℂ)) =
      ∑ i : Fin N, (H_W (γ i.succ + ξ i) - H_W (γ i.castSucc - ξ i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    apply Complex.ext
    · simp
    · simp [hH_real]
  rw [hre_sum, mul_add]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
  field_simp [hN_ne]

/-- Closed-form `ξ = 0` boundary sector of the discrete path integral:
`K^{ξ=0}(γ_N, t; γ_0, 0) = (1 / d^{2n}) exp(i t [H_W(γ_N) - H_W(γ_0)] / (N ℏ))`. -/
def xiZeroSector {n d : ℕ} (H_W : PhasePoint n d → ℂ) (t hbar : ℂ) (N : ℕ)
    (μ_N μ_0 : PhasePoint n d) : ℂ :=
  ((d : ℂ)⁻¹) ^ (2 * n) * Complex.exp ((Complex.I * t / ((N : ℂ) * hbar)) * (H_W μ_N - H_W μ_0))

/-- Evaluation of the `ξ = 0` slice of the path integral:
telescoping the action over `N ≥ 1` steps and summing freely over the `N - 1` intermediate
phase-space points yields `xiZeroSector`. -/
theorem xiZeroSector_eq_sum {n d : ℕ} [NeZero d]
    (H_W : PhasePoint n d → ℂ) (hH_real : ∀ x : PhasePoint n d, (H_W x).im = 0)
    (t hbar : ℝ) (N : ℕ) (hN : N ≠ 0) (μ_0 μ_N : PhasePoint n d) :
    ((d : ℂ)⁻¹) ^ (2 * n * N) *
      ∑ γ_int : Fin (N - 1) → PhasePoint n d,
        Complex.exp (Complex.I *
          (discreteMarinovAction H_W t hbar N
            (Fin.cases μ_0 (Fin.lastCases μ_N γ_int) ∘ Fin.cast (by omega)) 0 : ℂ)) =
      xiZeroSector H_W (t : ℂ) (hbar : ℂ) N μ_N μ_0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hterm : ∀ γ_int : Fin (N - 1) → PhasePoint n d,
      Complex.exp (Complex.I *
        (discreteMarinovAction H_W t hbar N
          (Fin.cases μ_0 (Fin.lastCases μ_N γ_int) ∘ Fin.cast (by omega)) 0 : ℂ)) =
      Complex.exp ((Complex.I * (t : ℂ) / ((N : ℂ) * (hbar : ℂ))) * (H_W μ_N - H_W μ_0)) := by
    intro γ_int
    set γ : Fin (N + 1) → PhasePoint n d :=
      Fin.cases μ_0 (Fin.lastCases μ_N γ_int) ∘ Fin.cast (by omega)
    have htele_aux : ∀ (M : ℕ) (f : Fin (M + 1) → ℝ),
        (∑ i : Fin M, (f i.succ - f i.castSucc)) = f (Fin.last M) - f 0 := by
      intro M f
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Fin.sum_univ_castSucc]
        have ih' := ih (fun k ↦ f k.castSucc)
        simp only [Fin.castSucc_succ] at ih'
        rw [ih']
        simp [Fin.succ_last, Fin.castSucc_zero]
    have htele :
        (∑ i : Fin N, (H_W (γ i.succ + 0) - H_W (γ i.castSucc - 0)).re) =
        (H_W μ_N - H_W μ_0).re := by
      simp only [add_zero, sub_zero, Complex.sub_re]
      rw [htele_aux N (fun i : Fin (N + 1) ↦ (H_W (γ i)).re)]
      congr 1
      have hlast : γ (Fin.last N) = μ_N := by
        simp only [γ, Function.comp_apply]
        have hcast : Fin.cast (by omega : N + 1 = (N - 1) + 2) (Fin.last N) =
            (Fin.last (N - 1)).succ := by
          ext; simp
        rw [hcast, Fin.cases_succ, Fin.lastCases_last]
      rw [hlast]
    have hre : (((H_W μ_N - H_W μ_0).re : ℝ) : ℂ) = H_W μ_N - H_W μ_0 := by
      apply Complex.ext
      · simp
      · simp [hH_real]
    simp only [discreteMarinovAction, Pi.zero_apply, multiSymplecticProd_zero_right, ZMod.val_zero,
      Nat.cast_zero, Finset.sum_const_zero, mul_zero, zero_add, htele, ofReal_mul, ofReal_one,
      ofReal_div, ofReal_natCast, hre]
    congr 1
    field_simp [hN_ne]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
    ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, xiZeroSector]
  have hpow_d : ((d : ℂ) * (d : ℂ)) ^ (n * (N - 1)) = (d : ℂ) ^ (2 * n * (N - 1)) := by
    rw [← sq, ← pow_mul]
    congr 1; ring
  rw [← pow_mul, hpow_d, ← mul_assoc]
  congr 1
  have hN_split : 2 * n * N = 2 * n + 2 * n * (N - 1) := by
    calc 2 * n * N = 2 * n * (1 + (N - 1)) := by congr 1; omega
      _ = 2 * n + 2 * n * (N - 1) := by ring
  rw [hN_split, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hd_ne, one_pow, mul_one]

/-- Failure mode (i) of the `ξ = 0` sector: at finite `N ≥ 1`, `xiZeroSector` has nonzero
imaginary part whenever `sin((t / (N ℏ)) · (H_W(μ_N) - H_W(μ_0))) ≠ 0`, violating reality
of the true Wigner propagator. -/
theorem xiZeroSector_im_ne_zero {n d : ℕ} [NeZero d]
    (H_W : PhasePoint n d → ℂ) (hH_real : ∀ x : PhasePoint n d, (H_W x).im = 0)
    (t hbar : ℝ) (N : ℕ) (μ_N μ_0 : PhasePoint n d)
    (hsin : Real.sin ((t / ((N : ℝ) * hbar)) * (H_W μ_N - H_W μ_0).re) ≠ 0) :
    (xiZeroSector H_W (t : ℂ) (hbar : ℂ) N μ_N μ_0).im ≠ 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hdiff : H_W μ_N - H_W μ_0 = (((H_W μ_N - H_W μ_0).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hH_real]
  rw [xiZeroSector, hdiff]
  have harg : (Complex.I * (t : ℂ) / ((N : ℂ) * (hbar : ℂ))) *
      (((H_W μ_N - H_W μ_0).re : ℝ) : ℂ) =
      (((t / ((N : ℝ) * hbar)) * (H_W μ_N - H_W μ_0).re : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]
  have hpref : (((d : ℂ)⁻¹) ^ (2 * n)) = (((((d : ℝ)⁻¹) ^ (2 * n) : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hpref]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, zero_add]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd_pos.ne')) hsin

/-- Failure mode (ii) of the `ξ = 0` sector: in the continuum limit `N → ∞`, `xiZeroSector`
collapses to the trivial uniform kernel `1 / d^{2n}` independent of `μ_N` and `μ_0`. -/
theorem tendsto_xiZeroSector_atTop {n d : ℕ}
    (H_W : PhasePoint n d → ℂ) (t hbar : ℂ) (μ_N μ_0 : PhasePoint n d) :
    Tendsto (fun N : ℕ ↦ xiZeroSector H_W t hbar N μ_N μ_0) atTop
      (nhds (((d : ℂ)⁻¹) ^ (2 * n))) := by
  have hzero : Tendsto
      (fun N : ℕ ↦ (Complex.I * t / ((N : ℂ) * hbar)) * (H_W μ_N - H_W μ_0))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_inv, Complex.norm_natCast]
      exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrew : (fun N : ℕ ↦ (Complex.I * t / ((N : ℂ) * hbar)) * (H_W μ_N - H_W μ_0)) =
        fun N : ℕ ↦ ((N : ℂ))⁻¹ * ((Complex.I * t / hbar) * (H_W μ_N - H_W μ_0)) := by
      ext N; ring
    rw [hrew]
    simpa using hinv.mul_const ((Complex.I * t / hbar) * (H_W μ_N - H_W μ_0))
  simpa [xiZeroSector] using
    (Complex.continuous_exp.continuousAt.tendsto.comp hzero).const_mul (((d : ℂ)⁻¹) ^ (2 * n))

end MultiQuditPathIntegral

/-! ### 5. Linearized action and strict commensurability deterministic shift -/

section LinearizedCommensurability

/-- Lifted affine phase-space symbol `H_W(m, n) = a m + b n + c` on `ℤ × ℤ`. -/
def liftedAffineSymbol (a b c : ℝ) (m n : ℤ) : ℝ :=
  a * (m : ℝ) + b * (n : ℝ) + c

/-- Symbol-level finite difference for an affine Hamiltonian:
`H_W(m_i + m̃_i, n_i + ñ_i) - H_W(m_{i-1} - m̃_i, n_{i-1} - ñ_i)` equals
`a (Δm_i + 2 m̃_i) + b (Δn_i + 2 ñ_i)`. -/
theorem liftedAffineSymbol_diff (a b c : ℝ) (m_i n_i m_prev n_prev mt nt : ℤ) :
    liftedAffineSymbol a b c (m_i + mt) (n_i + nt) -
      liftedAffineSymbol a b c (m_prev - mt) (n_prev - nt) =
    a * (((m_i - m_prev) : ℤ) + 2 * (mt : ℝ)) +
      b * (((n_i - n_prev) : ℤ) + 2 * (nt : ℝ)) := by
  simp only [liftedAffineSymbol, Int.cast_add, Int.cast_sub]
  ring

/-- Strict commensurability condition:
`a τ / ℏ ∈ (2π / d) ℤ` and `b τ / ℏ ∈ (2π / d) ℤ` (equivalently `K_a, K_b ∈ 2 ℤ`
where `K_a = a d τ / (π ℏ)` and `K_b = b d τ / (π ℏ)`). -/
def IsStrictlyCommensurate (d : ℕ) (a b τ hbar : ℝ) : Prop :=
  (∃ ka : ℤ, a * τ / hbar = (2 * Real.pi / (d : ℝ)) * (ka : ℝ)) ∧
  (∃ kb : ℤ, b * τ / hbar = (2 * Real.pi / (d : ℝ)) * (kb : ℝ))

/-- Lifted single-step short-time propagator for an affine symbol `H_W(m, n) = a m + b n + c`
evaluated on canonical representatives `m.val, n.val ∈ {0, …, d - 1}`. -/
def liftedShortTimeKernel (d : ℕ) [NeZero d] (a b c τ hbar : ℝ)
    (m_i n_i m_prev n_prev : ZMod d) : ℂ :=
  ((d : ℂ)⁻¹) ^ 2 * ∑ mt : ZMod d, ∑ nt : ZMod d,
    rootOfUnity (-(2 : ZMod d) * ((m_i - m_prev) * nt - (n_i - n_prev) * mt)) *
      Complex.exp ((Complex.I / (hbar : ℂ)) *
        ((liftedAffineSymbol a b c ((m_i.val : ℤ) + (mt.val : ℤ))
            ((n_i.val : ℤ) + (nt.val : ℤ)) -
          liftedAffineSymbol a b c ((m_prev.val : ℤ) - (mt.val : ℤ))
            ((n_prev.val : ℤ) - (nt.val : ℤ)) : ℝ) : ℂ) * (τ : ℂ))

/-- Under strict commensurability `a τ / ℏ = (2π / d) k_a` and `b τ / ℏ = (2π / d) k_b`
(with `K_a = 2 k_a, K_b = 2 k_b` even) for odd `d`, the fluctuation sum collapses to a deterministic
toroidal shift `Δm_i ≡ k_b (mod d)` and `Δn_i ≡ -k_a (mod d)`. -/
theorem liftedShortTimeKernel_of_isStrictlyCommensurate {d : ℕ} [NeZero d]
    (hd_odd : Odd d) {a b c τ hbar : ℝ} (hhbar : hbar ≠ 0) (ka kb : ℤ)
    (ha : a * τ / hbar = (2 * Real.pi / (d : ℝ)) * (ka : ℝ))
    (hb : b * τ / hbar = (2 * Real.pi / (d : ℝ)) * (kb : ℝ))
    (m_i n_i m_prev n_prev : ZMod d) :
    liftedShortTimeKernel d a b c τ hbar m_i n_i m_prev n_prev =
      if m_i - m_prev = (kb : ZMod d) ∧ n_i - n_prev = -(ka : ZMod d) then
        Complex.exp ((Complex.I / (hbar : ℂ)) *
          ((a * (((m_i.val : ℤ) - (m_prev.val : ℤ) : ℤ) : ℝ) +
            b * (((n_i.val : ℤ) - (n_prev.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * (τ : ℂ))
      else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h2_unit : IsUnit (2 : ZMod d) := isUnit_two_zmod hd_odd
  rw [liftedShortTimeKernel]
  have hphase_m : ∀ mt : ZMod d,
      Complex.exp ((Complex.I / (hbar : ℂ)) * ((a * (2 * (mt.val : ℝ)) : ℝ) : ℂ) * (τ : ℂ)) =
      rootOfUnity ((2 : ZMod d) * (ka : ZMod d) * mt) := by
    intro mt
    have ha_c : (a : ℂ) * (τ : ℂ) / (hbar : ℂ) =
        (2 * (Real.pi : ℂ) / (d : ℂ)) * (ka : ℂ) := by
      exact_mod_cast ha
    rw [rootOfUnity_def, Complex.exp_eq_exp_iff_exists_int]
    have hmod : ((((2 : ZMod d) * (ka : ZMod d) * mt).val : ℤ) -
        (2 * ka * (mt.val : ℤ))) % (d : ℤ) = 0 := by
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
    refine ⟨-q, ?_⟩
    have hq_c : ((((2 : ZMod d) * (ka : ZMod d) * mt).val : ℂ)) =
        2 * (ka : ℂ) * (mt.val : ℂ) + (d : ℂ) * (q : ℂ) := by
      exact_mod_cast
        (by linear_combination hq :
          (((2 : ZMod d) * (ka : ZMod d) * mt).val : ℤ) = 2 * ka * mt.val + d * q)
    push_cast
    rw [hq_c]
    have h1 : (Complex.I / (hbar : ℂ)) * ((a : ℂ) * (2 * (mt.val : ℂ))) * (τ : ℂ) =
        2 * (mt.val : ℂ) * Complex.I * ((a : ℂ) * (τ : ℂ) / (hbar : ℂ)) := by
      field_simp [hhbar]
    rw [h1, ha_c]
    field_simp [hd_ne]
    ring
  have hphase_n : ∀ nt : ZMod d,
      Complex.exp ((Complex.I / (hbar : ℂ)) * ((b * (2 * (nt.val : ℝ)) : ℝ) : ℂ) * (τ : ℂ)) =
      rootOfUnity ((2 : ZMod d) * (kb : ZMod d) * nt) := by
    intro nt
    have hb_c : (b : ℂ) * (τ : ℂ) / (hbar : ℂ) =
        (2 * (Real.pi : ℂ) / (d : ℂ)) * (kb : ℂ) := by
      exact_mod_cast hb
    rw [rootOfUnity_def, Complex.exp_eq_exp_iff_exists_int]
    have hmod : ((((2 : ZMod d) * (kb : ZMod d) * nt).val : ℤ) -
        (2 * kb * (nt.val : ℤ))) % (d : ℤ) = 0 := by
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
    refine ⟨-q, ?_⟩
    have hq_c : ((((2 : ZMod d) * (kb : ZMod d) * nt).val : ℂ)) =
        2 * (kb : ℂ) * (nt.val : ℂ) + (d : ℂ) * (q : ℂ) := by
      exact_mod_cast
        (by linear_combination hq :
          (((2 : ZMod d) * (kb : ZMod d) * nt).val : ℤ) = 2 * kb * nt.val + d * q)
    push_cast
    rw [hq_c]
    have h1 : (Complex.I / (hbar : ℂ)) * ((b : ℂ) * (2 * (nt.val : ℂ))) * (τ : ℂ) =
        2 * (nt.val : ℂ) * Complex.I * ((b : ℂ) * (τ : ℂ) / (hbar : ℂ)) := by
      field_simp [hhbar]
    rw [h1, hb_c]
    field_simp [hd_ne]
    ring
  set base : ℂ := Complex.exp ((Complex.I / (hbar : ℂ)) *
    ((a * (((m_i.val : ℤ) - (m_prev.val : ℤ) : ℤ) : ℝ) +
      b * (((n_i.val : ℤ) - (n_prev.val : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * (τ : ℂ))
  have hterm : ∀ mt nt : ZMod d,
      rootOfUnity (-(2 : ZMod d) * ((m_i - m_prev) * nt - (n_i - n_prev) * mt)) *
        Complex.exp ((Complex.I / (hbar : ℂ)) *
          ((liftedAffineSymbol a b c ((m_i.val : ℤ) + (mt.val : ℤ))
              ((n_i.val : ℤ) + (nt.val : ℤ)) -
            liftedAffineSymbol a b c ((m_prev.val : ℤ) - (mt.val : ℤ))
              ((n_prev.val : ℤ) - (nt.val : ℤ)) : ℝ) : ℂ) * (τ : ℂ)) =
      base *
        (rootOfUnity ((2 : ZMod d) * ((ka : ZMod d) + (n_i - n_prev)) * mt) *
         rootOfUnity ((2 : ZMod d) * ((kb : ZMod d) - (m_i - m_prev)) * nt)) := by
    intro mt nt
    rw [liftedAffineSymbol_diff a b c (m_i.val : ℤ) (n_i.val : ℤ) (m_prev.val : ℤ)
      (n_prev.val : ℤ) (mt.val : ℤ) (nt.val : ℤ)]
    have hsplit :
        Complex.exp ((Complex.I / (hbar : ℂ)) *
          ((a * ((((m_i.val : ℤ) - (m_prev.val : ℤ) : ℤ) : ℝ) + 2 * (((mt.val : ℤ) : ℝ))) +
            b * ((((n_i.val : ℤ) - (n_prev.val : ℤ) : ℤ) : ℝ) + 2 * (((nt.val : ℤ) : ℝ))) : ℝ) :
              ℂ) * (τ : ℂ)) =
        base *
          Complex.exp
            ((Complex.I / (hbar : ℂ)) * ((a * (2 * (mt.val : ℝ)) : ℝ) : ℂ) * (τ : ℂ)) *
          Complex.exp
            ((Complex.I / (hbar : ℂ)) * ((b * (2 * (nt.val : ℝ)) : ℝ) : ℂ) * (τ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast, ofReal_intCast,
        Int.cast_natCast]
      ring
    rw [hsplit, hphase_m mt, hphase_n nt]
    have hexp :
        rootOfUnity (-(2 : ZMod d) * ((m_i - m_prev) * nt - (n_i - n_prev) * mt)) *
          (rootOfUnity ((2 : ZMod d) * (ka : ZMod d) * mt) *
           rootOfUnity ((2 : ZMod d) * (kb : ZMod d) * nt)) =
        rootOfUnity ((2 : ZMod d) * ((ka : ZMod d) + (n_i - n_prev)) * mt) *
          rootOfUnity ((2 : ZMod d) * ((kb : ZMod d) - (m_i - m_prev)) * nt) := by
      rw [← rootOfUnity_add, ← rootOfUnity_add, ← rootOfUnity_add]
      congr 1; ring
    calc rootOfUnity (-(2 : ZMod d) * ((m_i - m_prev) * nt - (n_i - n_prev) * mt)) *
          (base * rootOfUnity ((2 : ZMod d) * (ka : ZMod d) * mt) *
            rootOfUnity ((2 : ZMod d) * (kb : ZMod d) * nt))
        = base *
            (rootOfUnity (-(2 : ZMod d) * ((m_i - m_prev) * nt - (n_i - n_prev) * mt)) *
              (rootOfUnity ((2 : ZMod d) * (ka : ZMod d) * mt) *
               rootOfUnity ((2 : ZMod d) * (kb : ZMod d) * nt))) := by ring
      _ = base *
            (rootOfUnity ((2 : ZMod d) * ((ka : ZMod d) + (n_i - n_prev)) * mt) *
             rootOfUnity ((2 : ZMod d) * ((kb : ZMod d) - (m_i - m_prev)) * nt)) := by rw [hexp]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_rootOfUnity_mul]
  have hiff1 : (2 : ZMod d) * ((ka : ZMod d) + (n_i - n_prev)) = 0 ↔
      n_i - n_prev = -(ka : ZMod d) := by
    rw [h2_unit.mul_right_eq_zero]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have hiff2 : (2 : ZMod d) * ((kb : ZMod d) - (m_i - m_prev)) = 0 ↔
      m_i - m_prev = (kb : ZMod d) := by
    rw [h2_unit.mul_right_eq_zero]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  by_cases hm : m_i - m_prev = (kb : ZMod d)
  · by_cases hn : n_i - n_prev = -(ka : ZMod d)
    · simp only [hm, hn, and_self, ite_true, add_neg_cancel, sub_self, mul_zero]
      field_simp [hd_ne]
    · have hn' : (2 : ZMod d) * ((ka : ZMod d) + (n_i - n_prev)) ≠ 0 := mt hiff1.mp hn
      simp [hm, hn, hn']
  · have hm' : (2 : ZMod d) * ((kb : ZMod d) - (m_i - m_prev)) ≠ 0 := mt hiff2.mp hm
    simp [hm, hm']

end LinearizedCommensurability

end Papers.arxiv_2604_20776
