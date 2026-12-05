module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Birken and Niklas Kotarsky, "Dirichlet--Neumann waveform relaxation for heterogeneous heat
equations: fully discrete l^2 analysis", arXiv:2610.01475v1, https://arxiv.org/abs/2610.01475v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_01475/README.md. -/

public import Papers.arxiv_2610_01475.ModelProblem

/-!
# Finite-Horizon DNWR Error Iterates and Causal $\mathbb{Z}$-Indexed Extensions

This module constructs the finite-horizon fully discrete DNWR error iterates on
`EuclideanSpace ℝ (Fin N)` and their causal zero-extensions to $\mathbb{Z}$, proving that the
extended sequences satisfy the discrete PDE, boundary, interface, and relaxation equations on all
of $\mathbb{Z}$ and agree with the finite-horizon iterates on $\{1, \ldots, N\}$.

## Main declarations

* `Papers.arxiv_2610_01475.sub1March`, `Papers.arxiv_2610_01475.sub2March`,
  `Papers.arxiv_2610_01475.dnwrFDErrorIter`, `Papers.arxiv_2610_01475.dnwrFDErrorIter_zero`,
  `Papers.arxiv_2610_01475.isInhomDNWRSol_hom_step_eq_dnwrFDErrorIter`
* `Papers.arxiv_2610_01475.dnwrFDErrorSeq`, `Papers.arxiv_2610_01475.dnwrSub1Seq`,
  `Papers.arxiv_2610_01475.dnwrSub2Seq`, `Papers.arxiv_2610_01475.dnwrFDErrorSeq_nonpos`,
  `Papers.arxiv_2610_01475.dnwrSub1Seq_nonpos`, `Papers.arxiv_2610_01475.dnwrSub2Seq_nonpos`,
  `Papers.arxiv_2610_01475.dnwrSub1Seq_zero_left`,
  `Papers.arxiv_2610_01475.dnwrSub1Seq_interface`,
  `Papers.arxiv_2610_01475.dnwrSub1Seq_stencil`,
  `Papers.arxiv_2610_01475.dnwrSub2Seq_zero_left`,
  `Papers.arxiv_2610_01475.dnwrSub2Seq_stencil`,
  `Papers.arxiv_2610_01475.dnwrSub2Seq_flux`, `Papers.arxiv_2610_01475.dnwrFDErrorSeq_succ`,
  `Papers.arxiv_2610_01475.dnwrFDErrorSeq_coe_succ_eq_dnwrFDErrorIter`

## Source correspondence

* `modelProblem.tex`:
  * Fully discrete DNWR iteration `\eqref{eq:DNWRFullyDisc}` (lines 74--85): `dnwrFDErrorIter`.
* `fullyDiscreteEstimates.tex`:
  * Causal extension to $\mathbb{Z}$ (lines 23--27): `dnwrFDErrorSeq`, `dnwrSub1Seq`,
    `dnwrSub2Seq`, `dnwrFDErrorSeq_coe_succ_eq_dnwrFDErrorIter`.
-/

@[expose] public section

namespace Papers.arxiv_2610_01475

/-! ### 4. Finite-Horizon Error Iterate and Causal Infinite-Horizon Extension -/

section CausalExtension

/-- Time-marching homogeneous Domain 1 implicit Euler solution driven by `h : ℕ → ℝ`. -/
noncomputable def sub1March (α₁ lam₁ a Δt : ℝ) (n₁ : ℕ) (h : ℕ → ℝ) :
    ℕ → Fin (n₁ + 2) → ℝ
  | 0 => 0
  | m + 1 =>
      dnwrSubproblem1Step α₁ lam₁ (a / (n₁ : ℝ)) Δt n₁ (sub1March α₁ lam₁ a Δt n₁ h m) (h (m + 1))

/-- Recursive step equation for `sub1March`. -/
lemma sub1March_succ (α₁ lam₁ a Δt : ℝ) (n₁ : ℕ) (h : ℕ → ℝ) (m : ℕ) :
    sub1March α₁ lam₁ a Δt n₁ h (m + 1) =
      dnwrSubproblem1Step α₁ lam₁ (a / (n₁ : ℝ)) Δt n₁
        (sub1March α₁ lam₁ a Δt n₁ h m) (h (m + 1)) :=
  rfl

/-- Time-marching homogeneous Domain 2 implicit Euler solution driven by `sub1March`. -/
noncomputable def sub2March (α₁ α₂ lam₁ lam₂ a b Δt : ℝ) (n₁ n₂ : ℕ) (h : ℕ → ℝ) :
    ℕ → Fin (n₂ + 2) → ℝ
  | 0 => 0
  | m + 1 =>
      let u₁ := sub1March α₁ lam₁ a Δt n₁ h (m + 1)
      let flux :=
        lam₁ * (u₁ ⟨n₁ + 1, by omega⟩ - u₁ ⟨n₁ - 1, by omega⟩) / (2 * (a / (n₁ : ℝ)))
      dnwrSubproblem2Step α₂ lam₂ (b / (n₂ : ℝ)) Δt n₂
        (sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ h m) flux

/-- Recursive step equation for `sub2March`. -/
lemma sub2March_succ (α₁ α₂ lam₁ lam₂ a b Δt : ℝ) (n₁ n₂ : ℕ) (h : ℕ → ℝ) (m : ℕ) :
    sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ h (m + 1) =
      let u₁ := sub1March α₁ lam₁ a Δt n₁ h (m + 1)
      let flux :=
        lam₁ * (u₁ ⟨n₁ + 1, by omega⟩ - u₁ ⟨n₁ - 1, by omega⟩) / (2 * (a / (n₁ : ℝ)))
      dnwrSubproblem2Step α₂ lam₂ (b / (n₂ : ℝ)) Δt n₂
        (sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ h m) flux :=
  rfl

private lemma sub1March_congr {α₁ lam₁ a Δt : ℝ} {n₁ : ℕ} {h₁ h₂ : ℕ → ℝ} {m : ℕ}
    (hc : ∀ r, 1 ≤ r ∧ r ≤ m → h₁ r = h₂ r) :
    sub1March α₁ lam₁ a Δt n₁ h₁ m = sub1March α₁ lam₁ a Δt n₁ h₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [sub1March]
      rw [ih (fun r hr ↦ hc r ⟨hr.1, Nat.le_succ_of_le hr.2⟩),
        hc (m + 1) ⟨by omega, le_rfl⟩]

private lemma sub2March_congr {α₁ α₂ lam₁ lam₂ a b Δt : ℝ} {n₁ n₂ : ℕ} {h₁ h₂ : ℕ → ℝ} {m : ℕ}
    (hc : ∀ r, 1 ≤ r ∧ r ≤ m → h₁ r = h₂ r) :
    sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ h₁ m = sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ h₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [sub2March]
      rw [ih (fun r hr ↦ hc r ⟨hr.1, Nat.le_succ_of_le hr.2⟩),
        sub1March_congr (h₁ := h₁) (h₂ := h₂) hc]

/-- Finite-horizon fully discrete DNWR error iterates on `EuclideanSpace ℝ (Fin N)` starting from
`h₀` at `k = 0`, stepping through `N` implicit Euler time steps at each waveform iteration. -/
noncomputable def dnwrFDErrorIter (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => h₀
  | k + 1 =>
      let hk := dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k
      let hExt : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m ∧ m ≤ N then hk ⟨m - 1, by omega⟩ else 0
      WithLp.toLp 2 fun j : Fin N ↦
        (1 - θ) * hk j +
          θ * sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ hExt (j.1 + 1) ⟨n₂, by omega⟩

/-- At iteration `0`, `Papers.arxiv_2610_01475.dnwrFDErrorIter` returns `h₀`. -/
@[simp]
lemma dnwrFDErrorIter_zero (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) :
    dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 = h₀ :=
  rfl

/-- Recursive step equation for `dnwrFDErrorIter`. -/
lemma dnwrFDErrorIter_succ (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ (k + 1) =
      let hk := dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k
      let hExt : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m ∧ m ≤ N then hk ⟨m - 1, by omega⟩ else 0
      WithLp.toLp 2 fun j : Fin N ↦
        (1 - θ) * hk j +
          θ * sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ hExt (j.1 + 1) ⟨n₂, by omega⟩ :=
  rfl

/-- Any homogeneous error solution satisfying `Papers.arxiv_2610_01475.IsInhomDNWRSol` (with zero
forcing, zero outer boundary data, and zero initial states) evolves its interface vector according
to one step of `Papers.arxiv_2610_01475.dnwrFDErrorIter` when all discretization parameters are
positive. -/
lemma isInhomDNWRSol_hom_step_eq_dnwrFDErrorIter
    {α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ} {n₁ n₂ N : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {hCurrVec : EuclideanSpace ℝ (Fin N)} {hNext : Fin N → ℝ}
    {u₁ : Fin (N + 1) → Fin (n₁ + 2) → ℝ} {u₂ : Fin (N + 1) → Fin (n₂ + 2) → ℝ}
    (hSol : IsInhomDNWRSol α₁ α₂ lam₁ lam₂ (a / (n₁ : ℝ)) (b / (n₂ : ℝ)) Δt θ n₁ n₂ N
      0 0 0 0 0 0 (fun j ↦ hCurrVec j) hNext u₁ u₂) :
    WithLp.toLp 2 hNext =
      dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N hCurrVec 1 := by
  have hΔx₁ : 0 < a / (n₁ : ℝ) := div_pos ha (Nat.cast_pos.mpr hn₁)
  have hΔx₂ : 0 < b / (n₂ : ℝ) := div_pos hb (Nat.cast_pos.mpr hn₂)
  let hExt : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m ∧ m ≤ N then hCurrVec ⟨m - 1, by omega⟩ else 0
  have hu1Eq : ∀ (m : ℕ) (hm : m ≤ N),
      u₁ ⟨m, by omega⟩ = sub1March α₁ lam₁ a Δt n₁ hExt m := by
    intro m
    induction m with
    | zero => intro _; simpa [sub1March] using hSol.1
    | succ m ih =>
        intro hm
        have hm' : m < N := by omega
        have hStep := (hSol.2.2 ⟨m, hm'⟩).1
        have hPrev : u₁ (Fin.castSucc ⟨m, hm'⟩) = sub1March α₁ lam₁ a Δt n₁ hExt m :=
          ih (by omega)
        have hh : (fun j ↦ hCurrVec j) ⟨m, hm'⟩ = hExt (m + 1) := by
          simp [hExt, show 1 ≤ m + 1 ∧ m + 1 ≤ N by omega]
        rw [hPrev, hh] at hStep
        exact eq_dnwrSubproblem1Step_of_isSubproblem1StepSol hα₁ hlam₁ hΔx₁ hΔt hn₁ hStep
  have hu2Eq : ∀ (m : ℕ) (hm : m ≤ N),
      u₂ ⟨m, by omega⟩ = sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ hExt m := by
    intro m
    induction m with
    | zero => intro _; simpa [sub2March] using hSol.2.1
    | succ m ih =>
        intro hm
        have hm' : m < N := by omega
        have hStep := (hSol.2.2 ⟨m, hm'⟩).2.1
        have hPrev : u₂ (Fin.castSucc ⟨m, hm'⟩) =
            sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ hExt m := ih (by omega)
        have hu1s : u₁ (Fin.succ ⟨m, hm'⟩) = sub1March α₁ lam₁ a Δt n₁ hExt (m + 1) :=
          hu1Eq (m + 1) hm
        rw [hPrev, hu1s] at hStep
        exact eq_dnwrSubproblem2Step_of_isSubproblem2StepSol hα₂ hlam₂ hΔx₂ hΔt hn₂ hStep
  ext j
  have hRec := (hSol.2.2 j).2.2
  have hj2 : u₂ j.succ = sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ hExt (j.1 + 1) :=
    hu2Eq (j.1 + 1) (by omega)
  simp only [dnwrFDErrorIter, hRec, hj2]
  rfl

mutual
/-- Causal infinite-horizon interface error sequence on `ℤ` extending
`Papers.arxiv_2610_01475.dnwrFDErrorIter` by zero for `n ≤ 0` and for `n > N` at `k = 0`. -/
noncomputable def dnwrFDErrorSeq (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) : ℕ → ℤ → ℝ
  | 0, n => if h : 1 ≤ n ∧ n ≤ (N : ℤ) then h₀ ⟨(n - 1).toNat, by omega⟩ else 0
  | k + 1, n =>
      (1 - θ) * dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n +
        θ * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂, by omega⟩

/-- Causal infinite-horizon Domain 1 error sequence on `ℤ` driven by
`Papers.arxiv_2610_01475.dnwrFDErrorSeq`. -/
noncomputable def dnwrSub1Seq (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (n : ℤ) : Fin (n₁ + 2) → ℝ :=
  if n ≤ 0 then 0
  else sub1March α₁ lam₁ a Δt n₁ (fun m ↦ dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k m)
    n.toNat

/-- Causal infinite-horizon Domain 2 error sequence on `ℤ` driven by
`Papers.arxiv_2610_01475.dnwrSub1Seq`. -/
noncomputable def dnwrSub2Seq (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (n : ℤ) : Fin (n₂ + 2) → ℝ :=
  if n ≤ 0 then 0
  else sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂
    (fun m ↦ dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k m) n.toNat
end

/-- Explicit formula for `Papers.arxiv_2610_01475.dnwrFDErrorSeq` at iteration `k = 0`. -/
lemma dnwrFDErrorSeq_zero_eq (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (n : ℤ) :
    dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 n =
      if h : 1 ≤ n ∧ n ≤ (N : ℤ) then h₀ ⟨(n - 1).toNat, by omega⟩ else 0 := by
  simp [dnwrFDErrorSeq]

/-- Vanishing of `Papers.arxiv_2610_01475.dnwrSub1Seq` for nonpositive time indices `n ≤ 0`. -/
lemma dnwrSub1Seq_nonpos (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) {n : ℤ} (hn : n ≤ 0) :
    dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n = 0 := by
  simp [dnwrSub1Seq, hn]

/-- Vanishing of `Papers.arxiv_2610_01475.dnwrSub2Seq` for nonpositive time indices `n ≤ 0`. -/
lemma dnwrSub2Seq_nonpos (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) {n : ℤ} (hn : n ≤ 0) :
    dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n = 0 := by
  simp [dnwrSub2Seq, hn]

/-- Vanishing of `Papers.arxiv_2610_01475.dnwrFDErrorSeq` for nonpositive time indices `n ≤ 0`. -/
lemma dnwrFDErrorSeq_nonpos (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) {n : ℤ} (hn : n ≤ 0) :
    dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n = 0 := by
  induction k with
  | zero =>
      rw [dnwrFDErrorSeq_zero_eq]
      simp [show ¬ (1 ≤ n ∧ n ≤ (N : ℤ)) by omega]
  | succ k ih =>
      simp only [dnwrFDErrorSeq, ih, dnwrSub2Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn,
        Pi.zero_apply, mul_zero, add_zero]

/-- Vanishing of `Papers.arxiv_2610_01475.dnwrFDErrorSeq` at iteration `0` for `n > N`. -/
lemma dnwrFDErrorSeq_zero_gt (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) {n : ℤ} (hn : (N : ℤ) < n) :
    dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 n = 0 := by
  rw [dnwrFDErrorSeq_zero_eq]
  simp [show ¬ (1 ≤ n ∧ n ≤ (N : ℤ)) by omega]

/-- Left outer Dirichlet boundary condition for `dnwrSub1Seq` on all of `ℤ`. -/
@[simp]
lemma dnwrSub1Seq_zero_left (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (n : ℤ) :
    dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n 0 = 0 := by
  by_cases hn : n ≤ 0
  · rw [dnwrSub1Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn, Pi.zero_apply]
  · have hpos : 0 < n.toNat := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    simp [dnwrSub1Seq, hn, hm, sub1March]

/-- Interface Dirichlet condition for `Papers.arxiv_2610_01475.dnwrSub1Seq` on all of `ℤ` under
positivity of the Domain 1 parameters. -/
lemma dnwrSub1Seq_interface {α₁ lam₁ a Δt : ℝ} {n₁ : ℕ}
    (hα₁ : 0 < α₁) (hlam₁ : 0 < lam₁) (ha : 0 < a) (hΔt : 0 < Δt) (hn₁ : 0 < n₁)
    (α₂ lam₂ b θ : ℝ) (n₂ N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (n : ℤ) :
    dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁, by omega⟩ =
      dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n := by
  by_cases hn : n ≤ 0
  · rw [dnwrSub1Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn,
      dnwrFDErrorSeq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn, Pi.zero_apply]
  · have hΔx₁ : 0 < a / (n₁ : ℝ) := div_pos ha (Nat.cast_pos.mpr hn₁)
    have hpos : 0 < n.toNat := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hmn : ((m + 1 : ℕ) : ℤ) = n := by omega
    simp only [dnwrSub1Seq, hn, ↓reduceIte, hm, sub1March]
    rw [dnwrSubproblem1Step_interface hα₁ hlam₁ hΔx₁ hΔt hn₁, hmn]

private lemma dnwrSub1Seq_sub_one_eq {α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ} {n₁ n₂ N : ℕ}
    {h₀ : EuclideanSpace ℝ (Fin N)} {k : ℕ} {n : ℤ} (hn : ¬ n ≤ 0) :
    dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) =
      sub1March α₁ lam₁ a Δt n₁ (fun m ↦ dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k m)
        (n.toNat - 1) := by
  by_cases h1 : n - 1 ≤ 0
  · have hn1 : n = 1 := by omega
    subst hn1
    simp [dnwrSub1Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k le_rfl, sub1March]
  · have hEq : (n - 1).toNat = n.toNat - 1 := by omega
    simp [dnwrSub1Seq, h1, hEq]

private lemma dnwrSub2Seq_sub_one_eq {α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ} {n₁ n₂ N : ℕ}
    {h₀ : EuclideanSpace ℝ (Fin N)} {k : ℕ} {n : ℤ} (hn : ¬ n ≤ 0) :
    dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) =
      sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂
        (fun m ↦ dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k m) (n.toNat - 1) := by
  by_cases h1 : n - 1 ≤ 0
  · have hn1 : n = 1 := by omega
    subst hn1
    simp [dnwrSub2Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k le_rfl, sub2March]
  · have hEq : (n - 1).toNat = n.toNat - 1 := by omega
    simp [dnwrSub2Seq, h1, hEq]

/-- Centered implicit Euler stencil for `Papers.arxiv_2610_01475.dnwrSub1Seq` on all of `ℤ`. -/
lemma dnwrSub1Seq_stencil (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (n : ℤ) (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₁) :
    let uCurr := dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n
    let uPrev := dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1)
    α₁ * (uCurr ⟨i, by omega⟩ - uPrev ⟨i, by omega⟩) / Δt -
      (lam₁ / (a / (n₁ : ℝ)) ^ 2) *
        (uCurr ⟨i + 1, by omega⟩ - 2 * uCurr ⟨i, by omega⟩ + uCurr ⟨i - 1, by omega⟩) = 0 := by
  by_cases hn : n ≤ 0
  · simp [dnwrSub1Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn,
      dnwrSub1Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (by omega : n - 1 ≤ 0)]
  · have hpos : 0 < n.toNat := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hm' : n.toNat - 1 = m := by omega
    have hPrev :
        dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) =
          sub1March α₁ lam₁ a Δt n₁
            (fun r ↦ dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r) m := by
      rw [dnwrSub1Seq_sub_one_eq hn, hm']
    have hCurr :
        dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n =
          dnwrSubproblem1Step α₁ lam₁ (a / (n₁ : ℝ)) Δt n₁
            (sub1March α₁ lam₁ a Δt n₁
              (fun r ↦ dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r) m)
            (dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (m + 1)) := by
      simp [dnwrSub1Seq, hn, hm, sub1March]
    by_cases hcond : 0 < α₁ ∧ 0 < lam₁ ∧ 0 < a / (n₁ : ℝ) ∧ 0 < Δt ∧ 0 < n₁
    · dsimp only; rw [hCurr, hPrev]
      exact dnwrSubproblem1Step_stencil hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
        _ _ i hi
    · dsimp only; rw [hCurr, hPrev]
      have hZero : ∀ uP hC, dnwrSubproblem1Step α₁ lam₁ (a / (n₁ : ℝ)) Δt n₁ uP hC = 0 :=
        dnwrSubproblem1Step_eq_zero_of_not_pos hcond
      have hPrev0 :
          sub1March α₁ lam₁ a Δt n₁
            (fun r ↦ dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r) m = 0 := by
        cases m with | zero => rfl | succ m' => exact hZero _ _
      rw [hZero, hPrev0]; simp

/-- Right outer Dirichlet boundary condition for `dnwrSub2Seq` on all of `ℤ`. -/
@[simp]
lemma dnwrSub2Seq_zero_left (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (n : ℤ) :
    dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n 0 = 0 := by
  by_cases hn : n ≤ 0
  · rw [dnwrSub2Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn, Pi.zero_apply]
  · have hpos : 0 < n.toNat := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    simp [dnwrSub2Seq, hn, hm, sub2March]

/-- Centered implicit Euler stencil for `Papers.arxiv_2610_01475.dnwrSub2Seq` on all of `ℤ`. -/
lemma dnwrSub2Seq_stencil (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (n : ℤ) (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₂) :
    let vCurr := dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n
    let vPrev := dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1)
    α₂ * (vCurr ⟨i, by omega⟩ - vPrev ⟨i, by omega⟩) / Δt -
      (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
        (vCurr ⟨i + 1, by omega⟩ - 2 * vCurr ⟨i, by omega⟩ + vCurr ⟨i - 1, by omega⟩) = 0 := by
  by_cases hn : n ≤ 0
  · simp [dnwrSub2Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn,
      dnwrSub2Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (by omega : n - 1 ≤ 0)]
  · have hpos : 0 < n.toNat := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hm' : n.toNat - 1 = m := by omega
    have hPrev :
        dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) =
          sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂
            (fun r ↦ dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r) m := by
      rw [dnwrSub2Seq_sub_one_eq hn, hm']
    let u₁ := sub1March α₁ lam₁ a Δt n₁
      (fun r ↦ dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r) (m + 1)
    let flux := lam₁ * (u₁ ⟨n₁ + 1, by omega⟩ - u₁ ⟨n₁ - 1, by omega⟩) / (2 * (a / (n₁ : ℝ)))
    have hCurr :
        dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n =
          dnwrSubproblem2Step α₂ lam₂ (b / (n₂ : ℝ)) Δt n₂
            (sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂
              (fun r ↦ dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r) m)
            flux := by
      simp [dnwrSub2Seq, hn, hm, sub2March, u₁, flux]
    by_cases hcond : 0 < α₂ ∧ 0 < lam₂ ∧ 0 < b / (n₂ : ℝ) ∧ 0 < Δt ∧ 0 < n₂
    · dsimp only; rw [hCurr, hPrev]
      exact dnwrSubproblem2Step_stencil hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
        _ _ i hi
    · dsimp only; rw [hCurr, hPrev]
      have hZero : ∀ vP fl, dnwrSubproblem2Step α₂ lam₂ (b / (n₂ : ℝ)) Δt n₂ vP fl = 0 :=
        dnwrSubproblem2Step_eq_zero_of_not_pos hcond
      have hPrev0 :
          sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂
            (fun r ↦ dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r) m = 0 := by
        cases m with | zero => rfl | succ m' => exact hZero _ _
      rw [hZero, hPrev0]; simp

/-- Interface flux continuity between `dnwrSub2Seq` and `dnwrSub1Seq` on all of `ℤ` under
positivity of the Domain 2 parameters. -/
lemma dnwrSub2Seq_flux {α₂ lam₂ b Δt : ℝ} {n₂ : ℕ}
    (hα₂ : 0 < α₂) (hlam₂ : 0 < lam₂) (hb : 0 < b) (hΔt : 0 < Δt) (hn₂ : 0 < n₂)
    (α₁ lam₁ a θ : ℝ) (n₁ N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (n : ℤ) :
    let u₁ := dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n
    let u₂ := dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n
    lam₂ * (u₂ ⟨n₂ + 1, by omega⟩ - u₂ ⟨n₂ - 1, by omega⟩) / (2 * (b / (n₂ : ℝ))) +
      lam₁ * (u₁ ⟨n₁ + 1, by omega⟩ - u₁ ⟨n₁ - 1, by omega⟩) / (2 * (a / (n₁ : ℝ))) = 0 := by
  by_cases hn : n ≤ 0
  · simp [dnwrSub1Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn,
      dnwrSub2Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn]
  · have hΔx₂ : 0 < b / (n₂ : ℝ) := div_pos hb (Nat.cast_pos.mpr hn₂)
    have hpos : 0 < n.toNat := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    simp only [dnwrSub1Seq, dnwrSub2Seq, hn, ↓reduceIte, hm, sub2March]
    exact dnwrSubproblem2Step_flux hα₂ hlam₂ hΔx₂ hΔt hn₂ _ _

/-- Relaxation recurrence `h^{k+1} = (1 - θ) h^k + θ u₂^k(n₂)` for
`Papers.arxiv_2610_01475.dnwrFDErrorSeq` on all of `ℤ`. -/
lemma dnwrFDErrorSeq_succ (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (n : ℤ) :
    dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ (k + 1) n =
      (1 - θ) * dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n +
        θ * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂, by omega⟩ := by
  simp [dnwrFDErrorSeq]

/-- Exact causal agreement between `Papers.arxiv_2610_01475.dnwrFDErrorSeq` on `{1, ..., N}` and
`Papers.arxiv_2610_01475.dnwrFDErrorIter` for every iteration `k : ℕ` and every time index
`j : Fin N`. -/
theorem dnwrFDErrorSeq_coe_succ_eq_dnwrFDErrorIter (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (j : Fin N) :
    dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ((j.1 : ℤ) + 1) =
      dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k j := by
  induction k generalizing j with
  | zero =>
      rw [dnwrFDErrorSeq_zero_eq, dnwrFDErrorIter_zero]
      have hIn : 1 ≤ (j.1 : ℤ) + 1 ∧ (j.1 : ℤ) + 1 ≤ (N : ℤ) := by omega
      simp only [hIn, and_self, ↓reduceDIte]
      have hjLt : ((j.1 : ℤ) + 1 - 1).toNat < N := by omega
      have hIdx : (⟨((j.1 : ℤ) + 1 - 1).toNat, hjLt⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
      rw [hIdx]
  | succ k ih =>
      rw [dnwrFDErrorSeq_succ, ih j]
      simp only [dnwrFDErrorIter]
      have hpos : ¬ ((j.1 : ℤ) + 1 ≤ 0) := by omega
      have hToNat : ((j.1 : ℤ) + 1).toNat = j.1 + 1 := by omega
      have hSub2 :
          dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ((j.1 : ℤ) + 1) =
            sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂
              (fun m ↦
                if hm : 1 ≤ m ∧ m ≤ N then
                  dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨m - 1, by omega⟩
                else 0)
              (j.1 + 1) := by
        simp only [dnwrSub2Seq, hpos, ↓reduceIte, hToNat]
        refine sub2March_congr ?_
        intro r hr
        have hrIn : 1 ≤ r ∧ r ≤ N := ⟨hr.1, le_trans hr.2 (by omega)⟩
        simp only [hrIn, and_self, ↓reduceDIte]
        have hrLt : r - 1 < N := by omega
        have hr1 : (r : ℤ) = ((⟨r - 1, hrLt⟩ : Fin N).1 : ℤ) + 1 := by dsimp; omega
        rw [hr1, ih ⟨r - 1, hrLt⟩]
      rw [hSub2]

end CausalExtension

end Papers.arxiv_2610_01475

end
