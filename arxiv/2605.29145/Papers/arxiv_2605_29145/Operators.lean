module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Maroncelli, "On the solvability of
   the discrete nonlinear Schrodinger equation with subcubic potential", arXiv:2605.29145 (v1),
   https://arxiv.org/abs/2605.29145v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Periodic Lattice Banach Space and Operators for the Discrete Nonlinear Schrödinger Equation

This module formalizes the functional-analytic framework for the discrete nonlinear Schrödinger
equation (DNLS) on periodic two-dimensional integer lattices, proved in Lean with standard axioms.

Given periods $T, K \in \mathbb{N}$, we study complex-valued lattice fields
$\varphi : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$ satisfying
$\varphi(t + T, k) = \varphi(t, k)$ and $\varphi(t, k + K) = \varphi(t, k)$ for all
$(t, k) \in \mathbb{Z} \times \mathbb{Z}$, together with the discrete nonlinear Schrödinger
equation
$$
  i \beta (\Delta_t + \nabla_t)\varphi(t, k) + \gamma |\varphi(t, k)|^2 \varphi(t, k)
    + \varepsilon \Delta_k^2 \varphi(t, k - 1) = g(t, \varphi(t, k)),
$$
and its time-independent spatial steady-state reduction
$$
  \varepsilon \Delta_k^2 u(k - 1) + \gamma |u(k)|^2 u(k) = h(u(k)).
$$

## Main declarations

* `Papers.arxiv_2605_29145.IsDoublyPeriodic`: $(T, K)$-periodicity of a lattice function
  $\varphi : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$.
* `Papers.arxiv_2605_29145.IsTimePeriodic`: $T$-periodicity in time of a nonlinear potential
  $g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$.
* `Papers.arxiv_2605_29145.rawForwardDiffT`, `Papers.arxiv_2605_29145.rawBackwardDiffT`,
  `Papers.arxiv_2605_29145.rawForwardDiffK`, `Papers.arxiv_2605_29145.rawDiscreteLaplacianK`:
  pointwise finite-difference and spatial discrete Laplacian operators on
  $\mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$.
* `Papers.arxiv_2605_29145.IsDNLSSolution`: pointwise solution predicate for the two-variable
  discrete nonlinear Schrödinger equation.
* `Papers.arxiv_2605_29145.rawForwardDiff1D`, `Papers.arxiv_2605_29145.rawDiscreteLaplacian1D`,
  `Papers.arxiv_2605_29145.IsSteadyStateDNLSSolution`: one-dimensional spatial difference
  operators and steady-state DNLS solution predicate, together with steady-state reduction lemmas.
* `Papers.arxiv_2605_29145.PeriodicSpace`: the space $X_{T,K}$ of $(T, K)$-periodic lattice
  functions, equipped (when `NeZero T` and `NeZero K`) with the supremum norm
  $\|\varphi\| = \sup_{(t,k) \in \mathbb{Z} \times \mathbb{Z}} |\varphi(t, k)|$, finite-dimensional
  Banach space structure, and $\mathbb{C}$-linear isometric equivalences to
  $\mathrm{Fin}\,T \times \mathrm{Fin}\,K \to \mathbb{C}$ and $\mathrm{Fin}\,(T K) \to \mathbb{C}$.
* `Papers.arxiv_2605_29145.forwardDiffT`, `Papers.arxiv_2605_29145.backwardDiffT`,
  `Papers.arxiv_2605_29145.forwardDiffK`, `Papers.arxiv_2605_29145.linearOp`,
  `Papers.arxiv_2605_29145.cubicOp`, `Papers.arxiv_2605_29145.nemitskiiOp`: the linear
  difference operator $L$, the odd cubic operator $F$ satisfying
  $\|F(\varphi)\| = |\gamma| \|\varphi\|^3$, and the Nemitskii forcing operator $G$ on $X_{T,K}$.
* `Papers.arxiv_2605_29145.isDNLSSolution_iff_operator_eq`: equivalence between $(T, K)$-periodic
  DNLS solutions and the operator equation $L\varphi = F(\varphi) + G(\varphi)$ in $X_{T,K}$.
* `Papers.arxiv_2605_29145.continuous_linearOp`, `Papers.arxiv_2605_29145.continuous_cubicOp`,
  `Papers.arxiv_2605_29145.continuous_nemitskiiOp`,
  `Papers.arxiv_2605_29145.continuous_operators`: continuity of $L$, $F$, and $G$ on $X_{T,K}$.
* `Papers.arxiv_2605_29145.linearOpCLM`, `Papers.arxiv_2605_29145.linearOpRealCLM`,
  `Papers.arxiv_2605_29145.shiftedLinearOpCLE`,
  `Papers.arxiv_2605_29145.nemitskiiOp_subcubic_bound`: continuous linear operator bundles,
  invertibility of $A = L - sI$ for $s > \|L\|$, and uniform subcubic bounds on $G$.

## Source correspondence

* Section 1, Equation (1.1): `IsDNLSSolution` and `isDNLSSolution_iff_expanded`.
* Section 2.1, Remark 2.1: `IsDoublyPeriodic` and `PeriodicSpace`.
* Section 2.1, Lemma 2.2: `periodicSpaceLinearIsometryEquiv`, `periodicSpaceEquivFinMul`,
  `PeriodicSpace.finiteDimensional_complex`, `PeriodicSpace.completeSpace`, and
  `finrank_complex_periodicSpace`.
* Section 2.1, Equations (2.1)–(2.4) and Remark 2.3: `forwardDiffT`, `backwardDiffT`,
  `forwardDiffK`, `linearOp`, `cubicOp`, `rawForwardDiffK_sq_shift_eq_laplacian`, and
  `forwardDiffK_sq_shift_eq_laplacian`.
* Section 2.1, Equations (2.5)–(2.6): `IsTimePeriodic`, `nemitskiiOp`,
  `isDNLSSolution_iff_operator_eq`, and `exists_periodic_dnlsSolution_iff_operator_eq`.
* Section 2.1, Theorem 2.4: `continuous_linearOp`, `continuous_cubicOp`, `continuous_nemitskiiOp`,
  and `continuous_operators`.
* Section 2.2, Equation (2.12): `IsSteadyStateDNLSSolution`, `isDNLSSolution_const_time_iff`, and
  `IsDoublyPeriodic.eq_zero_left_of_one`.
-/

public section

namespace Papers.arxiv_2605_29145

/-! ### Periodicity predicates and discrete-time continuity -/

private theorem int_periodic_emod {α : Type*} {f : ℤ → α} {c : ℤ}
    (hf : Function.Periodic f c) (x : ℤ) : f (x % c) = f x := by
  have h := hf.zsmul (x / c) (x % c)
  have hx : x % c + (x / c) • c = x := by
    rw [zsmul_eq_mul, Int.cast_id, mul_comm, Int.emod_add_mul_ediv]
  rwa [hx, eq_comm] at h

private def modFin (N : ℕ) [NeZero N] (x : ℤ) : Fin N :=
  ⟨(x % (N : ℤ)).toNat, by
    have hN : (0 : ℤ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have h0 : 0 ≤ x % (N : ℤ) := Int.emod_nonneg x hN.ne'
    have hlt : x % (N : ℤ) < N := Int.emod_lt_of_pos x hN
    omega⟩

private theorem coe_modFin (N : ℕ) [NeZero N] (x : ℤ) :
    ((modFin N x : ℕ) : ℤ) = x % (N : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (Nat.cast_pos.mpr (NeZero.pos N)).ne')

private theorem modFin_add_period (N : ℕ) [NeZero N] (x : ℤ) :
    modFin N (x + N) = modFin N x := by
  ext
  have h : (x + (N : ℤ)) % (N : ℤ) = x % (N : ℤ) := by
    rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
  simp [modFin, h]

private theorem modFin_natCast (N : ℕ) [NeZero N] (i : Fin N) :
    modFin N i = i := by
  ext
  have hi : (i : ℤ) % (N : ℤ) = i :=
    Int.emod_eq_of_lt (Nat.cast_nonneg i) (Nat.cast_lt.mpr i.isLt)
  simp [modFin, hi]

/-- A complex-valued lattice function $\varphi : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$ is
$(T, K)$-periodic if $\varphi(t + T, k) = \varphi(t, k)$ and $\varphi(t, k + K) = \varphi(t, k)$
for all $t, k \in \mathbb{Z}$. -/
def IsDoublyPeriodic (T K : ℕ) (φ : ℤ × ℤ → ℂ) : Prop :=
  (∀ t k : ℤ, φ (t + T, k) = φ (t, k)) ∧ (∀ t k : ℤ, φ (t, k + K) = φ (t, k))

/-- Explicit unfolding of `IsDoublyPeriodic`. -/
theorem isDoublyPeriodic_def (T K : ℕ) (φ : ℤ × ℤ → ℂ) :
    IsDoublyPeriodic T K φ =
      ((∀ t k : ℤ, φ (t + T, k) = φ (t, k)) ∧ (∀ t k : ℤ, φ (t, k + K) = φ (t, k))) := by rfl

/-- Characterization of $(T, K)$-periodicity by shift invariance in both coordinates. -/
@[simp, grind =]
theorem isDoublyPeriodic_iff {T K : ℕ} {φ : ℤ × ℤ → ℂ} :
    IsDoublyPeriodic T K φ ↔
      (∀ t k : ℤ, φ (t + T, k) = φ (t, k)) ∧ (∀ t k : ℤ, φ (t, k + K) = φ (t, k)) := by rfl

namespace IsDoublyPeriodic

/-- A $(T, K)$-periodic function is `Function.Periodic` in its first argument with period $T$. -/
theorem periodic_left {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (k : ℤ) :
    Function.Periodic (fun t ↦ φ (t, k)) T := fun t ↦ h.1 t k

/-- A $(T, K)$-periodic function is `Function.Periodic` in its second argument with period $K$. -/
theorem periodic_right {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (t : ℤ) :
    Function.Periodic (fun k ↦ φ (t, k)) K := fun k ↦ h.2 t k

/-- Shifting the first coordinate by $+T$ preserves a $(T, K)$-periodic function. -/
theorem add_natCast_left {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (t k : ℤ) :
    φ (t + T, k) = φ (t, k) := h.1 t k

/-- Shifting the second coordinate by $+K$ preserves a $(T, K)$-periodic function. -/
theorem add_natCast_right {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (t k : ℤ) :
    φ (t, k + K) = φ (t, k) := h.2 t k

/-- Shifting the first coordinate by $-T$ preserves a $(T, K)$-periodic function. -/
theorem sub_natCast_left {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (t k : ℤ) :
    φ (t - T, k) = φ (t, k) := (h.periodic_left k).sub_eq t

/-- Shifting the second coordinate by $-K$ preserves a $(T, K)$-periodic function. -/
theorem sub_natCast_right {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (t k : ℤ) :
    φ (t, k - K) = φ (t, k) := (h.periodic_right t).sub_eq k

/-- Shifting the first coordinate by any integer multiple of $T$ preserves periodicity. -/
theorem add_int_mul_left {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (t k m : ℤ) :
    φ (t + m * T, k) = φ (t, k) := (h.periodic_left k).int_mul m t

/-- Shifting the second coordinate by any integer multiple of $K$ preserves periodicity. -/
theorem add_int_mul_right {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (t k n : ℤ) :
    φ (t, k + n * K) = φ (t, k) := (h.periodic_right t).int_mul n k

/-- Shifting both coordinates by integer multiples of $(T, K)$ preserves periodicity. -/
theorem add_int_mul {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (t k m n : ℤ) :
    φ (t + m * T, k + n * K) = φ (t, k) :=
  (h.add_int_mul_left t (k + n * K) m).trans (h.add_int_mul_right t k n)

/-- Reducing the first coordinate modulo $T$ preserves a $(T, K)$-periodic function. -/
theorem emod_left {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (t k : ℤ) :
    φ (t % T, k) = φ (t, k) := int_periodic_emod (h.periodic_left k) t

/-- Reducing the second coordinate modulo $K$ preserves a $(T, K)$-periodic function. -/
theorem emod_right {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (t k : ℤ) :
    φ (t, k % K) = φ (t, k) := int_periodic_emod (h.periodic_right t) k

/-- Reducing both coordinates modulo $(T, K)$ preserves a $(T, K)$-periodic function; when
$1 \le T$ and $1 \le K$, $(t \bmod T, k \bmod K)$ lies in $\{0, \dots, T - 1\} \times
\{0, \dots, K - 1\}$. -/
theorem emod {T K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic T K φ) (t k : ℤ) :
    φ (t % T, k % K) = φ (t, k) := (h.emod_left t (k % K)).trans (h.emod_right t k)

/-- A $(1, K)$-periodic function on $\mathbb{Z} \times \mathbb{Z}$ is independent of its first
coordinate $t$. -/
theorem eq_zero_left_of_one {K : ℕ} {φ : ℤ × ℤ → ℂ} (h : IsDoublyPeriodic 1 K φ) (t k : ℤ) :
    φ (t, k) = φ (0, k) := by simpa using (h.emod_left t k).symm

/-- The zero lattice function is $(T, K)$-periodic. -/
theorem zero (T K : ℕ) : IsDoublyPeriodic T K 0 := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Pointwise sum of two $(T, K)$-periodic functions is $(T, K)$-periodic. -/
theorem add {T K : ℕ} {φ ψ : ℤ × ℤ → ℂ} (hφ : IsDoublyPeriodic T K φ)
    (hψ : IsDoublyPeriodic T K ψ) : IsDoublyPeriodic T K (φ + ψ) :=
  ⟨fun t k ↦ congrArg₂ (· + ·) (hφ.1 t k) (hψ.1 t k),
    fun t k ↦ congrArg₂ (· + ·) (hφ.2 t k) (hψ.2 t k)⟩

/-- Pointwise negation of a $(T, K)$-periodic function is $(T, K)$-periodic. -/
theorem neg {T K : ℕ} {φ : ℤ × ℤ → ℂ} (hφ : IsDoublyPeriodic T K φ) :
    IsDoublyPeriodic T K (-φ) :=
  ⟨fun t k ↦ congrArg Neg.neg (hφ.1 t k), fun t k ↦ congrArg Neg.neg (hφ.2 t k)⟩

/-- Pointwise difference of two $(T, K)$-periodic functions is $(T, K)$-periodic. -/
theorem sub {T K : ℕ} {φ ψ : ℤ × ℤ → ℂ} (hφ : IsDoublyPeriodic T K φ)
    (hψ : IsDoublyPeriodic T K ψ) : IsDoublyPeriodic T K (φ - ψ) :=
  ⟨fun t k ↦ congrArg₂ (· - ·) (hφ.1 t k) (hψ.1 t k),
    fun t k ↦ congrArg₂ (· - ·) (hφ.2 t k) (hψ.2 t k)⟩

/-- Scalar multiple of a $(T, K)$-periodic function is $(T, K)$-periodic. -/
theorem smul {R : Type*} [SMul R ℂ] {T K : ℕ} {φ : ℤ × ℤ → ℂ}
    (c : R) (hφ : IsDoublyPeriodic T K φ) : IsDoublyPeriodic T K (c • φ) :=
  ⟨fun t k ↦ congrArg (c • ·) (hφ.1 t k), fun t k ↦ congrArg (c • ·) (hφ.2 t k)⟩

/-- Lattice translation of a $(T, K)$-periodic function remains $(T, K)$-periodic. -/
theorem shift {T K : ℕ} {φ : ℤ × ℤ → ℂ} (hφ : IsDoublyPeriodic T K φ) (a b : ℤ) :
    IsDoublyPeriodic T K (fun p ↦ φ (p.1 + a, p.2 + b)) :=
  ⟨fun t k ↦ by simpa only [add_right_comm t (T : ℤ) a] using hφ.1 (t + a) (k + b),
    fun t k ↦ by simpa only [add_right_comm k (K : ℤ) b] using hφ.2 (t + a) (k + b)⟩

end IsDoublyPeriodic

/-- A potential $g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$ is $T$-periodic in its first
component if $g(t + T, z) = g(t, z)$ for all $t \in \mathbb{Z}$ and $z \in \mathbb{C}$. -/
def IsTimePeriodic (T : ℕ) (g : ℤ × ℂ → ℂ) : Prop :=
  ∀ (t : ℤ) (z : ℂ), g (t + T, z) = g (t, z)

/-- Explicit unfolding of `IsTimePeriodic`. -/
theorem isTimePeriodic_def (T : ℕ) (g : ℤ × ℂ → ℂ) :
    IsTimePeriodic T g = ∀ (t : ℤ) (z : ℂ), g (t + T, z) = g (t, z) := by rfl

/-- Characterization of `IsTimePeriodic` by invariance under shifting $t$ by $T$. -/
@[simp, grind =]
theorem isTimePeriodic_iff {T : ℕ} {g : ℤ × ℂ → ℂ} :
    IsTimePeriodic T g ↔ ∀ (t : ℤ) (z : ℂ), g (t + T, z) = g (t, z) := by rfl

namespace IsTimePeriodic

/-- For fixed $z \in \mathbb{C}$, a time-periodic potential is `Function.Periodic` in $t$ with
period $T$. -/
theorem periodic_left {T : ℕ} {g : ℤ × ℂ → ℂ} (h : IsTimePeriodic T g) (z : ℂ) :
    Function.Periodic (fun t ↦ g (t, z)) T := fun t ↦ h t z

/-- Shifting $t$ by $+T$ preserves a $T$-time-periodic potential. -/
theorem add_natCast {T : ℕ} {g : ℤ × ℂ → ℂ} (h : IsTimePeriodic T g) (t : ℤ) (z : ℂ) :
    g (t + T, z) = g (t, z) := h t z

/-- Shifting $t$ by $-T$ preserves a $T$-time-periodic potential. -/
theorem sub_natCast {T : ℕ} {g : ℤ × ℂ → ℂ} (h : IsTimePeriodic T g) (t : ℤ) (z : ℂ) :
    g (t - T, z) = g (t, z) := (h.periodic_left z).sub_eq t

/-- Shifting $t$ by any integer multiple of $T$ preserves a $T$-time-periodic potential. -/
theorem add_int_mul {T : ℕ} {g : ℤ × ℂ → ℂ} (h : IsTimePeriodic T g) (t m : ℤ) (z : ℂ) :
    g (t + m * T, z) = g (t, z) := (h.periodic_left z).int_mul m t

/-- Reducing $t$ modulo $T$ preserves a $T$-time-periodic potential. -/
theorem apply_emod {T : ℕ} {g : ℤ × ℂ → ℂ} (h : IsTimePeriodic T g) (t : ℤ) (z : ℂ) :
    g (t % T, z) = g (t, z) := int_periodic_emod (h.periodic_left z) t

end IsTimePeriodic

/-- Because $\mathbb{Z}$ carries the discrete topology, a function
$g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$ is continuous if and only if each time slice
$z \mapsto g(t, z)$ is continuous on $\mathbb{C}$. -/
theorem continuous_prod_int_iff {g : ℤ × ℂ → ℂ} :
    Continuous g ↔ ∀ t : ℤ, Continuous (fun z ↦ g (t, z)) := by
  constructor
  · exact fun hg t ↦ hg.comp (continuous_const.prodMk continuous_id)
  · intro hg
    rw [continuous_iff_continuousAt]
    rintro ⟨t, z⟩
    have hopen : IsOpen ({t} ×ˢ (Set.univ : Set ℂ)) := (isOpen_discrete {t}).prod isOpen_univ
    have hcont : ContinuousOn (fun p : ℤ × ℂ ↦ g (t, p.2)) ({t} ×ˢ Set.univ) :=
      ((hg t).comp continuous_snd).continuousOn
    exact (hcont.congr fun ⟨t', _⟩ hm ↦ by rw [show t' = t from hm.1]).continuousAt
      (hopen.mem_nhds ⟨rfl, trivial⟩)

/-- Continuity of an uncurried map $\mathbb{Z} \times \mathbb{C} \to \mathbb{C}$ is equivalent to
slicewise continuity on $\mathbb{C}$ for every $t \in \mathbb{Z}$. -/
theorem continuous_uncurry_int_iff {g : ℤ → ℂ → ℂ} :
    Continuous (Function.uncurry g) ↔ ∀ t : ℤ, Continuous (g t) :=
  continuous_prod_int_iff

/-! ### Pointwise difference operators and DNLS equations on lattices -/

/-- Pointwise forward time-difference operator $(\Delta_t \varphi)(t, k) = \varphi(t + 1, k) -
\varphi(t, k)$ on $\mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$. -/
def rawForwardDiffT (φ : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ := φ (p.1 + 1, p.2) - φ p

/-- Explicit unfolding of `rawForwardDiffT`. -/
theorem rawForwardDiffT_def (φ : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    rawForwardDiffT φ p = φ (p.1 + 1, p.2) - φ p := by rfl

/-- Evaluation of `rawForwardDiffT` at a lattice pair $(t, k)$. -/
@[simp, grind =]
theorem rawForwardDiffT_apply (φ : ℤ × ℤ → ℂ) (t k : ℤ) :
    rawForwardDiffT φ (t, k) = φ (t + 1, k) - φ (t, k) := by rfl

/-- Pointwise backward time-difference operator $(\nabla_t \varphi)(t, k) = \varphi(t, k) -
\varphi(t - 1, k)$ on $\mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$. -/
def rawBackwardDiffT (φ : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ := φ p - φ (p.1 - 1, p.2)

/-- Explicit unfolding of `rawBackwardDiffT`. -/
theorem rawBackwardDiffT_def (φ : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    rawBackwardDiffT φ p = φ p - φ (p.1 - 1, p.2) := by rfl

/-- Evaluation of `rawBackwardDiffT` at a lattice pair $(t, k)$. -/
@[simp, grind =]
theorem rawBackwardDiffT_apply (φ : ℤ × ℤ → ℂ) (t k : ℤ) :
    rawBackwardDiffT φ (t, k) = φ (t, k) - φ (t - 1, k) := by rfl

/-- Pointwise forward spatial-difference operator $(\Delta_k \varphi)(t, k) = \varphi(t, k + 1) -
\varphi(t, k)$ on $\mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$. -/
def rawForwardDiffK (φ : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ := φ (p.1, p.2 + 1) - φ p

/-- Explicit unfolding of `rawForwardDiffK`. -/
theorem rawForwardDiffK_def (φ : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    rawForwardDiffK φ p = φ (p.1, p.2 + 1) - φ p := by rfl

/-- Evaluation of `rawForwardDiffK` at a lattice pair $(t, k)$. -/
@[simp, grind =]
theorem rawForwardDiffK_apply (φ : ℤ × ℤ → ℂ) (t k : ℤ) :
    rawForwardDiffK φ (t, k) = φ (t, k + 1) - φ (t, k) := by rfl

/-- Pointwise discrete spatial Laplacian $(\Delta \varphi)(t, k) = \varphi(t, k + 1) -
2\varphi(t, k) + \varphi(t, k - 1)$ on $\mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$. -/
def rawDiscreteLaplacianK (φ : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  φ (p.1, p.2 + 1) - 2 * φ p + φ (p.1, p.2 - 1)

/-- Explicit unfolding of `rawDiscreteLaplacianK`. -/
theorem rawDiscreteLaplacianK_def (φ : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    rawDiscreteLaplacianK φ p = φ (p.1, p.2 + 1) - 2 * φ p + φ (p.1, p.2 - 1) := by rfl

/-- Evaluation of `rawDiscreteLaplacianK` at a lattice pair $(t, k)$. -/
@[simp, grind =]
theorem rawDiscreteLaplacianK_apply (φ : ℤ × ℤ → ℂ) (t k : ℤ) :
    rawDiscreteLaplacianK φ (t, k) = φ (t, k + 1) - 2 * φ (t, k) + φ (t, k - 1) := by rfl

/-- Sum of the forward and backward time-difference operators telescopes to the centered two-step
time difference $\varphi(t + 1, k) - \varphi(t - 1, k)$. -/
theorem rawForwardDiffT_add_rawBackwardDiffT_apply (φ : ℤ × ℤ → ℂ) (t k : ℤ) :
    (rawForwardDiffT φ + rawBackwardDiffT φ) (t, k) = φ (t + 1, k) - φ (t - 1, k) := by
  simp only [Pi.add_apply, rawForwardDiffT_apply, rawBackwardDiffT_apply]; ring

/-- Shifted second iterate of the forward spatial difference equals the discrete spatial Laplacian:
$(\Delta_k^2 \varphi)(t, k - 1) = \varphi(t, k + 1) - 2\varphi(t, k) + \varphi(t, k - 1)$. -/
theorem rawForwardDiffK_sq_shift_eq_laplacian (φ : ℤ × ℤ → ℂ) (t k : ℤ) :
    rawForwardDiffK (rawForwardDiffK φ) (t, k - 1) = rawDiscreteLaplacianK φ (t, k) := by
  simp only [rawForwardDiffK_apply, rawDiscreteLaplacianK_apply, sub_add_cancel]; ring

/-- A lattice field $\varphi : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$ is a solution of the
discrete nonlinear Schrödinger equation with parameters $\beta, \varepsilon, \gamma \in \mathbb{R}$
and potential $g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$ if
$i \beta (\Delta_t + \nabla_t)\varphi(t, k) + \gamma |\varphi(t, k)|^2 \varphi(t, k) +
\varepsilon \Delta_k^2 \varphi(t, k - 1) = g(t, \varphi(t, k))$ for all $t, k \in \mathbb{Z}$. -/
def IsDNLSSolution (β ε γ : ℝ) (g : ℤ × ℂ → ℂ) (φ : ℤ × ℤ → ℂ) : Prop :=
  ∀ t k : ℤ,
    Complex.I * (β : ℂ) * (rawForwardDiffT φ (t, k) + rawBackwardDiffT φ (t, k)) +
      (γ : ℂ) * (‖φ (t, k)‖ ^ 2 : ℂ) * φ (t, k) +
      (ε : ℂ) * rawForwardDiffK (rawForwardDiffK φ) (t, k - 1) =
    g (t, φ (t, k))

/-- Explicit unfolding of `IsDNLSSolution`. -/
theorem isDNLSSolution_def (β ε γ : ℝ) (g : ℤ × ℂ → ℂ) (φ : ℤ × ℤ → ℂ) :
    IsDNLSSolution β ε γ g φ =
      ∀ t k : ℤ,
        Complex.I * (β : ℂ) * (rawForwardDiffT φ (t, k) + rawBackwardDiffT φ (t, k)) +
          (γ : ℂ) * (‖φ (t, k)‖ ^ 2 : ℂ) * φ (t, k) +
          (ε : ℂ) * rawForwardDiffK (rawForwardDiffK φ) (t, k - 1) =
        g (t, φ (t, k)) := by rfl

/-- Pointwise characterization of `IsDNLSSolution`. -/
@[simp, grind =]
theorem isDNLSSolution_iff {β ε γ : ℝ} {g : ℤ × ℂ → ℂ} {φ : ℤ × ℤ → ℂ} :
    IsDNLSSolution β ε γ g φ ↔
      ∀ t k : ℤ,
        Complex.I * (β : ℂ) * (rawForwardDiffT φ (t, k) + rawBackwardDiffT φ (t, k)) +
          (γ : ℂ) * (‖φ (t, k)‖ ^ 2 : ℂ) * φ (t, k) +
          (ε : ℂ) * rawForwardDiffK (rawForwardDiffK φ) (t, k - 1) =
        g (t, φ (t, k)) := by rfl

/-- Explicit five-point lattice stencil form of `IsDNLSSolution`. -/
theorem isDNLSSolution_iff_expanded {β ε γ : ℝ} {g : ℤ × ℂ → ℂ} {φ : ℤ × ℤ → ℂ} :
    IsDNLSSolution β ε γ g φ ↔
      ∀ t k : ℤ,
        Complex.I * (β : ℂ) * (φ (t + 1, k) - φ (t - 1, k)) +
          (γ : ℂ) * (‖φ (t, k)‖ ^ 2 : ℂ) * φ (t, k) +
          (ε : ℂ) * (φ (t, k + 1) - 2 * φ (t, k) + φ (t, k - 1)) =
        g (t, φ (t, k)) := by
  rw [isDNLSSolution_iff]
  refine forall₂_congr fun t k ↦ ?_
  have hT : rawForwardDiffT φ (t, k) + rawBackwardDiffT φ (t, k) = φ (t + 1, k) - φ (t - 1, k) :=
    rawForwardDiffT_add_rawBackwardDiffT_apply φ t k
  rw [hT, rawForwardDiffK_sq_shift_eq_laplacian, rawDiscreteLaplacianK_apply]

/-- One-dimensional forward spatial-difference operator $(\Delta_k u)(k) = u(k + 1) - u(k)$ on
$\mathbb{Z} \to \mathbb{C}$. -/
def rawForwardDiff1D (u : ℤ → ℂ) (k : ℤ) : ℂ := u (k + 1) - u k

/-- Explicit unfolding of `rawForwardDiff1D`. -/
theorem rawForwardDiff1D_def (u : ℤ → ℂ) (k : ℤ) : rawForwardDiff1D u k = u (k + 1) - u k := by rfl

/-- Evaluation of `rawForwardDiff1D` at $k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem rawForwardDiff1D_apply (u : ℤ → ℂ) (k : ℤ) : rawForwardDiff1D u k = u (k + 1) - u k := by
  rfl

/-- One-dimensional discrete spatial Laplacian $(\Delta u)(k) = u(k + 1) - 2 u(k) + u(k - 1)$ on
$\mathbb{Z} \to \mathbb{C}$. -/
def rawDiscreteLaplacian1D (u : ℤ → ℂ) (k : ℤ) : ℂ := u (k + 1) - 2 * u k + u (k - 1)

/-- Explicit unfolding of `rawDiscreteLaplacian1D`. -/
theorem rawDiscreteLaplacian1D_def (u : ℤ → ℂ) (k : ℤ) :
    rawDiscreteLaplacian1D u k = u (k + 1) - 2 * u k + u (k - 1) := by rfl

/-- Evaluation of `rawDiscreteLaplacian1D` at $k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem rawDiscreteLaplacian1D_apply (u : ℤ → ℂ) (k : ℤ) :
    rawDiscreteLaplacian1D u k = u (k + 1) - 2 * u k + u (k - 1) := by rfl

/-- Shifted second iterate of `rawForwardDiff1D` equals the one-dimensional discrete Laplacian. -/
theorem rawForwardDiff1D_sq_shift_eq_laplacian (u : ℤ → ℂ) (k : ℤ) :
    rawForwardDiff1D (rawForwardDiff1D u) (k - 1) = rawDiscreteLaplacian1D u k := by
  simp only [rawForwardDiff1D_apply, rawDiscreteLaplacian1D_apply, sub_add_cancel]; ring

/-- A spatial profile $u : \mathbb{Z} \to \mathbb{C}$ solves the steady-state discrete nonlinear
Schrödinger equation with parameters $\varepsilon, \gamma \in \mathbb{R}$ and nonlinearity
$h : \mathbb{C} \to \mathbb{C}$ if
$\varepsilon \Delta_k^2 u(k - 1) + \gamma |u(k)|^2 u(k) = h(u(k))$ for all $k \in \mathbb{Z}$. -/
def IsSteadyStateDNLSSolution (ε γ : ℝ) (h : ℂ → ℂ) (u : ℤ → ℂ) : Prop :=
  ∀ k : ℤ,
    (ε : ℂ) * rawForwardDiff1D (rawForwardDiff1D u) (k - 1) +
      (γ : ℂ) * (‖u k‖ ^ 2 : ℂ) * u k = h (u k)

/-- Explicit unfolding of `IsSteadyStateDNLSSolution`. -/
theorem isSteadyStateDNLSSolution_def (ε γ : ℝ) (h : ℂ → ℂ) (u : ℤ → ℂ) :
    IsSteadyStateDNLSSolution ε γ h u =
      ∀ k : ℤ,
        (ε : ℂ) * rawForwardDiff1D (rawForwardDiff1D u) (k - 1) +
          (γ : ℂ) * (‖u k‖ ^ 2 : ℂ) * u k = h (u k) := by rfl

/-- Pointwise characterization of `IsSteadyStateDNLSSolution`. -/
@[simp, grind =]
theorem isSteadyStateDNLSSolution_iff {ε γ : ℝ} {h : ℂ → ℂ} {u : ℤ → ℂ} :
    IsSteadyStateDNLSSolution ε γ h u ↔
      ∀ k : ℤ,
        (ε : ℂ) * rawForwardDiff1D (rawForwardDiff1D u) (k - 1) +
          (γ : ℂ) * (‖u k‖ ^ 2 : ℂ) * u k = h (u k) := by rfl

/-- Explicit three-point spatial stencil form of `IsSteadyStateDNLSSolution`. -/
theorem isSteadyStateDNLSSolution_iff_expanded {ε γ : ℝ} {h : ℂ → ℂ} {u : ℤ → ℂ} :
    IsSteadyStateDNLSSolution ε γ h u ↔
      ∀ k : ℤ,
        (ε : ℂ) * (u (k + 1) - 2 * u k + u (k - 1)) + (γ : ℂ) * (‖u k‖ ^ 2 : ℂ) * u k =
          h (u k) := by
  rw [isSteadyStateDNLSSolution_iff]
  refine forall_congr' fun k ↦ ?_
  rw [rawForwardDiff1D_sq_shift_eq_laplacian, rawDiscreteLaplacian1D_apply]

/-- Any time-independent potential $(t, z) \mapsto h(z)$ is $T$-periodic in time. -/
theorem isTimePeriodic_const_time (T : ℕ) (h : ℂ → ℂ) : IsTimePeriodic T (fun p ↦ h p.2) :=
  fun _ _ ↦ rfl

/-- A time-independent lattice field $(t, k) \mapsto u(k)$ is $(T, K)$-periodic if and only if
$u$ is $K$-periodic on $\mathbb{Z}$. -/
theorem isDoublyPeriodic_const_time_iff {T K : ℕ} {u : ℤ → ℂ} :
    IsDoublyPeriodic T K (fun p ↦ u p.2) ↔ Function.Periodic u K := by
  simp only [isDoublyPeriodic_iff, true_and, forall_const, Function.Periodic]

/-- For a time-independent potential $(t, z) \mapsto h(z)$ and a time-independent profile
$(t, k) \mapsto u(k)$, the two-variable DNLS equation is equivalent to the one-dimensional
steady-state DNLS equation. -/
theorem isDNLSSolution_const_time_iff (β ε γ : ℝ) (h : ℂ → ℂ) (u : ℤ → ℂ) :
    IsDNLSSolution β ε γ (fun p ↦ h p.2) (fun p ↦ u p.2) ↔
      IsSteadyStateDNLSSolution ε γ h u := by
  rw [isDNLSSolution_iff_expanded, isSteadyStateDNLSSolution_iff_expanded]
  simp only [sub_self, mul_zero, zero_add, forall_const, add_comm]

/-! ### The Banach space $X_{T,K}$ (`PeriodicSpace T K`) -/

/-- The space $X_{T,K}$ of $(T, K)$-periodic complex-valued functions on the integer lattice
$\mathbb{Z} \times \mathbb{Z}$. -/
structure PeriodicSpace (T K : ℕ) where
  /-- Underlying complex-valued lattice function $\mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$. -/
  toFun : ℤ × ℤ → ℂ
  /-- Proof that `toFun` is $(T, K)$-periodic. -/
  isDoublyPeriodic' : IsDoublyPeriodic T K toFun

namespace PeriodicSpace

instance instFunLike (T K : ℕ) : FunLike (PeriodicSpace T K) (ℤ × ℤ) ℂ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

/-- Coercing a `PeriodicSpace` element to a function agrees with its `toFun` field. -/
@[simp]
theorem toFun_eq_coe {T K : ℕ} (φ : PeriodicSpace T K) : φ.toFun = ⇑φ := by rfl

/-- Evaluating a constructed element of `PeriodicSpace T K` evaluates its underlying function. -/
@[simp, grind =]
theorem mk_apply {T K : ℕ} (f : ℤ × ℤ → ℂ) (hf : IsDoublyPeriodic T K f) (p : ℤ × ℤ) :
    (⟨f, hf⟩ : PeriodicSpace T K) p = f p := by rfl

/-- Extensionality for `PeriodicSpace T K` via pointwise equality on $\mathbb{Z} \times \mathbb{Z}$.
-/
@[ext]
theorem ext {T K : ℕ} {φ ψ : PeriodicSpace T K} (h : ∀ p : ℤ × ℤ, φ p = ψ p) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Pairwise coordinate extensionality for `PeriodicSpace T K`. -/
theorem ext_pair {T K : ℕ} {φ ψ : PeriodicSpace T K} (h : ∀ t k : ℤ, φ (t, k) = ψ (t, k)) :
    φ = ψ := ext fun ⟨t, k⟩ ↦ h t k

/-- Every element of `PeriodicSpace T K` is $(T, K)$-periodic. -/
theorem isDoublyPeriodic {T K : ℕ} (φ : PeriodicSpace T K) : IsDoublyPeriodic T K φ :=
  φ.isDoublyPeriodic'

/-- Shifting the first coordinate by $+T$ leaves an element of `PeriodicSpace T K` invariant. -/
@[simp]
theorem apply_add_natCast_left {T K : ℕ} (φ : PeriodicSpace T K) (t k : ℤ) :
    φ (t + T, k) = φ (t, k) := φ.isDoublyPeriodic.add_natCast_left t k

/-- Shifting the second coordinate by $+K$ leaves an element of `PeriodicSpace T K` invariant. -/
@[simp]
theorem apply_add_natCast_right {T K : ℕ} (φ : PeriodicSpace T K) (t k : ℤ) :
    φ (t, k + K) = φ (t, k) := φ.isDoublyPeriodic.add_natCast_right t k

/-- Shifting the first coordinate by $-T$ leaves an element of `PeriodicSpace T K` invariant. -/
@[simp]
theorem apply_sub_natCast_left {T K : ℕ} (φ : PeriodicSpace T K) (t k : ℤ) :
    φ (t - T, k) = φ (t, k) := φ.isDoublyPeriodic.sub_natCast_left t k

/-- Shifting the second coordinate by $-K$ leaves an element of `PeriodicSpace T K` invariant. -/
@[simp]
theorem apply_sub_natCast_right {T K : ℕ} (φ : PeriodicSpace T K) (t k : ℤ) :
    φ (t, k - K) = φ (t, k) := φ.isDoublyPeriodic.sub_natCast_right t k

/-- Reducing both coordinates modulo $(T, K)$ leaves an element of `PeriodicSpace T K` invariant.
-/
theorem apply_emod {T K : ℕ} (φ : PeriodicSpace T K) (t k : ℤ) :
    φ (t % T, k % K) = φ (t, k) := φ.isDoublyPeriodic.emod t k

instance instZero (T K : ℕ) : Zero (PeriodicSpace T K) := ⟨⟨0, IsDoublyPeriodic.zero T K⟩⟩
instance instAdd (T K : ℕ) : Add (PeriodicSpace T K) :=
  ⟨fun φ ψ ↦ ⟨φ + ψ, φ.isDoublyPeriodic.add ψ.isDoublyPeriodic⟩⟩
instance instNeg (T K : ℕ) : Neg (PeriodicSpace T K) := ⟨fun φ ↦ ⟨-φ, φ.isDoublyPeriodic.neg⟩⟩
instance instSub (T K : ℕ) : Sub (PeriodicSpace T K) :=
  ⟨fun φ ψ ↦ ⟨φ - ψ, φ.isDoublyPeriodic.sub ψ.isDoublyPeriodic⟩⟩
instance instSMulNat (T K : ℕ) : SMul ℕ (PeriodicSpace T K) :=
  ⟨fun n φ ↦ ⟨n • ⇑φ, φ.isDoublyPeriodic.smul n⟩⟩
instance instSMulInt (T K : ℕ) : SMul ℤ (PeriodicSpace T K) :=
  ⟨fun n φ ↦ ⟨n • ⇑φ, φ.isDoublyPeriodic.smul n⟩⟩
instance instSMulComplex (T K : ℕ) : SMul ℂ (PeriodicSpace T K) :=
  ⟨fun c φ ↦ ⟨c • ⇑φ, φ.isDoublyPeriodic.smul c⟩⟩

/-- Evaluating `0 : PeriodicSpace T K` at any lattice point gives `0`. -/
@[simp, grind =]
theorem zero_apply {T K : ℕ} (p : ℤ × ℤ) : (0 : PeriodicSpace T K) p = 0 := by rfl

/-- Evaluating `φ + ψ` in `PeriodicSpace T K` adds values pointwise. -/
@[simp, grind =]
theorem add_apply {T K : ℕ} (φ ψ : PeriodicSpace T K) (p : ℤ × ℤ) : (φ + ψ) p = φ p + ψ p := by rfl

/-- Evaluating `-φ` in `PeriodicSpace T K` negates values pointwise. -/
@[simp, grind =]
theorem neg_apply {T K : ℕ} (φ : PeriodicSpace T K) (p : ℤ × ℤ) : (-φ) p = -φ p := by rfl

/-- Evaluating `φ - ψ` in `PeriodicSpace T K` subtracts values pointwise. -/
@[simp, grind =]
theorem sub_apply {T K : ℕ} (φ ψ : PeriodicSpace T K) (p : ℤ × ℤ) : (φ - ψ) p = φ p - ψ p := by rfl

/-- Evaluating complex scalar multiplication `c • φ` in `PeriodicSpace T K` multiplies pointwise.
-/
@[simp, grind =]
theorem smul_apply {T K : ℕ} (c : ℂ) (φ : PeriodicSpace T K) (p : ℤ × ℤ) :
    (c • φ) p = c * φ p := by rfl

/-- Coercion to lattice functions sends `0` to `0`. -/
@[simp]
theorem coe_zero (T K : ℕ) : ⇑(0 : PeriodicSpace T K) = 0 := by rfl

/-- Coercion to lattice functions preserves addition. -/
@[simp]
theorem coe_add {T K : ℕ} (φ ψ : PeriodicSpace T K) : ⇑(φ + ψ) = ⇑φ + ⇑ψ := by rfl

/-- Coercion to lattice functions preserves negation. -/
@[simp]
theorem coe_neg {T K : ℕ} (φ : PeriodicSpace T K) : ⇑(-φ) = -⇑φ := by rfl

/-- Coercion to lattice functions preserves subtraction. -/
@[simp]
theorem coe_sub {T K : ℕ} (φ ψ : PeriodicSpace T K) : ⇑(φ - ψ) = ⇑φ - ⇑ψ := by rfl

/-- Coercion to lattice functions preserves complex scalar multiplication. -/
@[simp]
theorem coe_smul {T K : ℕ} (c : ℂ) (φ : PeriodicSpace T K) : ⇑(c • φ) = c • ⇑φ := by rfl

instance instAddCommGroup (T K : ℕ) : AddCommGroup (PeriodicSpace T K) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplex (T K : ℕ) : Module ℂ (PeriodicSpace T K) :=
  Function.Injective.module ℂ
    { toFun := (⇑·), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- Evaluating real scalar multiplication `r • φ` in `PeriodicSpace T K` multiplies by `(r : ℂ)`
pointwise. -/
@[simp, grind =]
theorem real_smul_apply {T K : ℕ} (r : ℝ) (φ : PeriodicSpace T K) (p : ℤ × ℤ) :
    (r • φ) p = (r : ℂ) * φ p := by rfl

/-- Constant $(T, K)$-periodic lattice function taking the value $c \in \mathbb{C}$ everywhere. -/
def const (T K : ℕ) (c : ℂ) : PeriodicSpace T K :=
  ⟨fun _ ↦ c, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- Evaluating `PeriodicSpace.const T K c` at any lattice point returns `c`. -/
@[simp, grind =]
theorem const_apply {T K : ℕ} (c : ℂ) (p : ℤ × ℤ) : const T K c p = c := by rfl

instance instNontrivial (T K : ℕ) : Nontrivial (PeriodicSpace T K) :=
  ⟨⟨const T K 1, 0, fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
    (by simpa using DFunLike.congr_fun h (0, 0))⟩⟩

/-- Restriction of $(T, K)$-periodic lattice functions to the fundamental domain
$\mathrm{Fin}\,T \times \mathrm{Fin}\,K$ is a $\mathbb{C}$-linear equivalence onto
$\mathrm{Fin}\,T \times \mathrm{Fin}\,K \to \mathbb{C}$. -/
def toFinGridLinearEquiv (T K : ℕ) [NeZero T] [NeZero K] :
    PeriodicSpace T K ≃ₗ[ℂ] (Fin T × Fin K → ℂ) where
  toFun φ i := φ (i.1, i.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨fun p ↦ v (modFin T p.1, modFin K p.2),
      ⟨fun t k ↦ by simp only [modFin_add_period],
        fun t k ↦ by simp only [modFin_add_period]⟩⟩
  left_inv φ := by
    ext ⟨t, k⟩
    change φ (↑(modFin T t : ℕ), ↑(modFin K k : ℕ)) = φ (t, k)
    rw [coe_modFin, coe_modFin]
    exact φ.apply_emod t k
  right_inv v := by
    funext ⟨i, j⟩
    change v (modFin T i, modFin K j) = v (i, j)
    rw [modFin_natCast, modFin_natCast]

/-- Evaluating `toFinGridLinearEquiv` at `(i, j)` evaluates the periodic function at `(i, j)`. -/
@[simp, grind =]
theorem toFinGridLinearEquiv_apply {T K : ℕ} [NeZero T] [NeZero K]
    (φ : PeriodicSpace T K) (i : Fin T × Fin K) :
    toFinGridLinearEquiv T K φ i = φ (i.1, i.2) := by rfl

noncomputable instance instNormedAddCommGroup (T K : ℕ) [NeZero T] [NeZero K] :
    NormedAddCommGroup (PeriodicSpace T K) :=
  NormedAddCommGroup.induced (PeriodicSpace T K) (Fin T × Fin K → ℂ)
    (toFinGridLinearEquiv T K) (toFinGridLinearEquiv T K).injective

noncomputable instance instNormedSpaceComplex (T K : ℕ) [NeZero T] [NeZero K] :
    NormedSpace ℂ (PeriodicSpace T K) :=
  NormedSpace.induced ℂ (PeriodicSpace T K) (Fin T × Fin K → ℂ) (toFinGridLinearEquiv T K)

instance instFiniteDimensionalComplex (T K : ℕ) [NeZero T] [NeZero K] :
    FiniteDimensional ℂ (PeriodicSpace T K) :=
  Module.Finite.equiv (toFinGridLinearEquiv T K).symm

/-- Canonical $\mathbb{C}$-linear isometric equivalence from `PeriodicSpace T K` onto
$\mathrm{Fin}\,T \times \mathrm{Fin}\,K \to \mathbb{C}$ equipped with the supremum norm. -/
noncomputable def linearIsometryEquivFinProd (T K : ℕ) [NeZero T] [NeZero K] :
    PeriodicSpace T K ≃ₗᵢ[ℂ] (Fin T × Fin K → ℂ) :=
  { toFinGridLinearEquiv T K with norm_map' := fun _ ↦ rfl }

/-- Evaluating `linearIsometryEquivFinProd` at `(i, j)` evaluates $\varphi(i, j)$. -/
@[simp, grind =]
theorem linearIsometryEquivFinProd_apply {T K : ℕ} [NeZero T] [NeZero K]
    (φ : PeriodicSpace T K) (i : Fin T × Fin K) :
    linearIsometryEquivFinProd T K φ i = φ (i.1, i.2) := by rfl

private noncomputable def finProdPiLinearIsometryEquiv (T K : ℕ) :
    (Fin T × Fin K → ℂ) ≃ₗᵢ[ℂ] (Fin (T * K) → ℂ) where
  toFun v m := v (finProdFinEquiv.symm m)
  invFun w p := w (finProdFinEquiv p)
  left_inv v := funext fun p ↦ congrArg v (finProdFinEquiv.symm_apply_apply p)
  right_inv w := funext fun m ↦ congrArg w (finProdFinEquiv.apply_symm_apply m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    change ‖(fun m ↦ v (finProdFinEquiv.symm m))‖ = ‖v‖
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
      exact fun m ↦ norm_le_pi_norm v (finProdFinEquiv.symm m)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (fun m ↦ v (finProdFinEquiv.symm m)))]
      intro p
      simpa using norm_le_pi_norm (fun m ↦ v (finProdFinEquiv.symm m)) (finProdFinEquiv p)

/-- Canonical $\mathbb{C}$-linear isometric equivalence from `PeriodicSpace T K` onto
$\mathbb{C}^{T K}$ (`Fin (T * K) → ℂ`) equipped with the supremum norm. -/
noncomputable def linearIsometryEquivFinMul (T K : ℕ) [NeZero T] [NeZero K] :
    PeriodicSpace T K ≃ₗᵢ[ℂ] (Fin (T * K) → ℂ) :=
  (linearIsometryEquivFinProd T K).trans (finProdPiLinearIsometryEquiv T K)

/-- Continuous $\mathbb{C}$-linear isomorphism between `PeriodicSpace T K` ($X_{T,K}$) and
$\mathbb{C}^{T K}$ (`Fin (T * K) → ℂ`). -/
noncomputable def continuousLinearEquivFinMul (T K : ℕ) [NeZero T] [NeZero K] :
    PeriodicSpace T K ≃L[ℂ] (Fin (T * K) → ℂ) :=
  (linearIsometryEquivFinMul T K).toContinuousLinearEquiv

/-- The space $X_{T,K}$ is finite-dimensional over $\mathbb{C}$ whenever $T \ge 1$ and $K \ge 1$.
-/
theorem finiteDimensional_complex (T K : ℕ) [NeZero T] [NeZero K] :
    FiniteDimensional ℂ (PeriodicSpace T K) := inferInstance

/-- The space $X_{T,K}$ is finite-dimensional over $\mathbb{R}$ whenever $T \ge 1$ and $K \ge 1$.
-/
theorem finiteDimensional_real (T K : ℕ) [NeZero T] [NeZero K] :
    FiniteDimensional ℝ (PeriodicSpace T K) := inferInstance

/-- The normed space $X_{T,K}$ is complete (hence a Banach space) whenever $T \ge 1$ and
$K \ge 1$. -/
theorem completeSpace (T K : ℕ) [NeZero T] [NeZero K] :
    CompleteSpace (PeriodicSpace T K) := inferInstance

/-- The complex dimension of $X_{T,K}$ equals $T K$. -/
@[simp]
theorem finrank_complex (T K : ℕ) [NeZero T] [NeZero K] :
    Module.finrank ℂ (PeriodicSpace T K) = T * K := by
  rw [(linearIsometryEquivFinMul T K).toLinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- The real dimension of $X_{T,K}$ equals $2 T K$. -/
@[simp]
theorem finrank_real (T K : ℕ) [NeZero T] [NeZero K] :
    Module.finrank ℝ (PeriodicSpace T K) = 2 * (T * K) := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (PeriodicSpace T K), Complex.finrank_real_complex,
    finrank_complex]

/-- The norm of `φ : PeriodicSpace T K` equals the supremum norm of its restriction to
`Fin T × Fin K`. -/
theorem norm_eq_grid_norm {T K : ℕ} [NeZero T] [NeZero K] (φ : PeriodicSpace T K) :
    ‖φ‖ = ‖toFinGridLinearEquiv T K φ‖ := by rfl

/-- At every lattice point $p \in \mathbb{Z} \times \mathbb{Z}$, $|\varphi(p)| \le \|\varphi\|$. -/
theorem norm_apply_le {T K : ℕ} [NeZero T] [NeZero K] (φ : PeriodicSpace T K) (p : ℤ × ℤ) :
    ‖φ p‖ ≤ ‖φ‖ := by
  rcases p with ⟨t, k⟩
  have heq : φ (t, k) = toFinGridLinearEquiv T K φ (modFin T t, modFin K k) := by
    change φ (t, k) = φ (↑(modFin T t : ℕ), ↑(modFin K k : ℕ))
    rw [coe_modFin, coe_modFin, φ.apply_emod]
  rw [heq, norm_eq_grid_norm]
  exact norm_le_pi_norm (toFinGridLinearEquiv T K φ) (modFin T t, modFin K k)

/-- For $M \ge 0$, $\|\varphi\| \le M$ holds if and only if $|\varphi(t, k)| \le M$ for all
$t, k \in \mathbb{Z}$. -/
theorem norm_le_iff {T K : ℕ} [NeZero T] [NeZero K] {φ : PeriodicSpace T K} {M : ℝ} (hM : 0 ≤ M) :
    ‖φ‖ ≤ M ↔ ∀ t k : ℤ, ‖φ (t, k)‖ ≤ M := by
  rw [norm_eq_grid_norm, pi_norm_le_iff_of_nonneg hM]
  refine ⟨fun h t k ↦ ?_, fun h i ↦ h i.1 i.2⟩
  have heq : φ (t, k) = toFinGridLinearEquiv T K φ (modFin T t, modFin K k) := by
    change φ (t, k) = φ (↑(modFin T t : ℕ), ↑(modFin K k : ℕ))
    rw [coe_modFin, coe_modFin, φ.apply_emod]
  rw [heq]
  exact h (modFin T t, modFin K k)

/-- For $M > 0$, $\|\varphi\| < M$ holds if and only if $|\varphi(t, k)| < M$ for all
$t, k \in \mathbb{Z}$. -/
theorem norm_lt_iff {T K : ℕ} [NeZero T] [NeZero K] {φ : PeriodicSpace T K} {M : ℝ} (hM : 0 < M) :
    ‖φ‖ < M ↔ ∀ t k : ℤ, ‖φ (t, k)‖ < M := by
  rw [norm_eq_grid_norm, pi_norm_lt_iff hM]
  refine ⟨fun h t k ↦ ?_, fun h i ↦ h i.1 i.2⟩
  have heq : φ (t, k) = toFinGridLinearEquiv T K φ (modFin T t, modFin K k) := by
    change φ (t, k) = φ (↑(modFin T t : ℕ), ↑(modFin K k : ℕ))
    rw [coe_modFin, coe_modFin, φ.apply_emod]
  rw [heq]
  exact h (modFin T t, modFin K k)

/-- Every $\varphi \in X_{T,K}$ attains its supremum norm on the fundamental rectangle
$\{0, \dots, T - 1\} \times \{0, \dots, K - 1\}$. -/
theorem exists_norm_eq {T K : ℕ} [NeZero T] [NeZero K] (φ : PeriodicSpace T K) :
    ∃ t k : ℤ, 0 ≤ t ∧ t < T ∧ 0 ≤ k ∧ k < K ∧ ‖φ (t, k)‖ = ‖φ‖ := by
  have hne : (Finset.univ : Finset (Fin T × Fin K)).Nonempty := by
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp (NeZero.pos T)
    have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp (NeZero.pos K)
    exact Finset.univ_nonempty
  obtain ⟨⟨i, j⟩, -, hij⟩ :=
    Finset.exists_mem_eq_sup Finset.univ hne
      (fun p : Fin T × Fin K ↦ ‖toFinGridLinearEquiv T K φ p‖₊)
  refine ⟨i, j, Nat.cast_nonneg i, Nat.cast_lt.mpr i.isLt, Nat.cast_nonneg j,
    Nat.cast_lt.mpr j.isLt, ?_⟩
  have hnorm : ‖φ‖ = ↑(Finset.univ.sup fun p : Fin T × Fin K ↦ ‖toFinGridLinearEquiv T K φ p‖₊) :=
    Pi.norm_def (toFinGridLinearEquiv T K φ)
  rw [hnorm, hij]; rfl

/-- The norm on `PeriodicSpace T K` equals $\sup_{(t, k) \in \mathbb{Z} \times \mathbb{Z}}
|\varphi(t, k)|$ expressed via `sSup`. -/
theorem norm_eq_sSup {T K : ℕ} [NeZero T] [NeZero K] (φ : PeriodicSpace T K) :
    ‖φ‖ = sSup (Set.range fun p : ℤ × ℤ ↦ ‖φ p‖) := by
  obtain ⟨t, k, -, -, -, -, htk⟩ := exists_norm_eq φ
  have hgreat : IsGreatest (Set.range fun p : ℤ × ℤ ↦ ‖φ p‖) ‖φ‖ :=
    ⟨⟨(t, k), htk⟩, by rintro _ ⟨p, rfl⟩; exact norm_apply_le φ p⟩
  exact hgreat.csSup_eq.symm

/-- The norm on `PeriodicSpace T K` equals $\bigsqcup_{p \in \mathbb{Z} \times \mathbb{Z}}
|\varphi(p)|$ expressed via `iSup`. -/
theorem norm_eq_ciSup {T K : ℕ} [NeZero T] [NeZero K] (φ : PeriodicSpace T K) :
    ‖φ‖ = ⨆ p : ℤ × ℤ, ‖φ p‖ := by rw [iSup, norm_eq_sSup]

/-- Pointwise evaluation at $p \in \mathbb{Z} \times \mathbb{Z}$ as a continuous $\mathbb{C}$-linear
functional on `PeriodicSpace T K`. -/
noncomputable def evalCLM {T K : ℕ} [NeZero T] [NeZero K] (p : ℤ × ℤ) :
    PeriodicSpace T K →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun φ ↦ by simpa using norm_apply_le φ p)

/-- Evaluating `evalCLM p` at `φ` returns `φ p`. -/
@[simp, grind =]
theorem evalCLM_apply {T K : ℕ} [NeZero T] [NeZero K] (p : ℤ × ℤ) (φ : PeriodicSpace T K) :
    evalCLM p φ = φ p := by rfl

/-- Pointwise evaluation $\varphi \mapsto \varphi(p)$ is continuous on `PeriodicSpace T K`. -/
@[fun_prop]
theorem continuous_eval {T K : ℕ} [NeZero T] [NeZero K] (p : ℤ × ℤ) :
    Continuous (fun φ : PeriodicSpace T K ↦ φ p) := (evalCLM p).continuous

/-- Continuity of a map into `PeriodicSpace T K` is equivalent to continuity of all its pointwise
lattice evaluations. -/
theorem continuous_iff_forall_eval {α : Type*} [TopologicalSpace α] {T K : ℕ} [NeZero T] [NeZero K]
    {f : α → PeriodicSpace T K} :
    Continuous f ↔ ∀ t k : ℤ, Continuous (fun a ↦ f a (t, k)) := by
  refine ⟨fun hf t k ↦ (continuous_eval (t, k)).comp hf, fun hf ↦ ?_⟩
  have hgrid : Continuous (fun a ↦ linearIsometryEquivFinProd T K (f a)) :=
    continuous_pi fun i ↦ hf i.1 i.2
  exact ((linearIsometryEquivFinProd T K).symm.continuous.comp hgrid).congr fun a ↦
    (linearIsometryEquivFinProd T K).symm_apply_apply (f a)

end PeriodicSpace

/-- Canonical $\mathbb{C}$-linear isometric equivalence between $X_{T,K}$ and
$\mathrm{Fin}\,T \times \mathrm{Fin}\,K \to \mathbb{C}$. -/
noncomputable abbrev periodicSpaceLinearIsometryEquiv (T K : ℕ) [NeZero T] [NeZero K] :
    PeriodicSpace T K ≃ₗᵢ[ℂ] (Fin T × Fin K → ℂ) :=
  PeriodicSpace.linearIsometryEquivFinProd T K

/-- Canonical $\mathbb{C}$-linear isometric equivalence between $X_{T,K}$ and $\mathbb{C}^{T K}$
(`Fin (T * K) → ℂ`). -/
noncomputable abbrev periodicSpaceEquivFinMul (T K : ℕ) [NeZero T] [NeZero K] :
    PeriodicSpace T K ≃ₗᵢ[ℂ] (Fin (T * K) → ℂ) :=
  PeriodicSpace.linearIsometryEquivFinMul T K

/-- Complex dimension of $X_{T,K}$ equals $T K$. -/
theorem finrank_complex_periodicSpace (T K : ℕ) [NeZero T] [NeZero K] :
    Module.finrank ℂ (PeriodicSpace T K) = T * K := PeriodicSpace.finrank_complex T K

/-- Real dimension of $X_{T,K}$ equals $2 T K$. -/
theorem finrank_real_periodicSpace (T K : ℕ) [NeZero T] [NeZero K] :
    Module.finrank ℝ (PeriodicSpace T K) = 2 * (T * K) := PeriodicSpace.finrank_real T K

/-! ### Difference, linear, cubic, and Nemitskii operators on $X_{T,K}$ -/

/-- Forward time-difference $\mathbb{C}$-linear operator $\Delta_t : X_{T,K} \to X_{T,K}$ given by
$(\Delta_t \varphi)(t, k) = \varphi(t + 1, k) - \varphi(t, k)$. -/
def forwardDiffT {T K : ℕ} : PeriodicSpace T K →ₗ[ℂ] PeriodicSpace T K where
  toFun φ :=
    ⟨rawForwardDiffT φ,
      ⟨fun t k ↦ by
        simp only [rawForwardDiffT_apply, add_right_comm t (T : ℤ) 1, φ.apply_add_natCast_left],
        fun t k ↦ by simp only [rawForwardDiffT_apply, φ.apply_add_natCast_right]⟩⟩
  map_add' φ ψ := by
    ext ⟨t, k⟩
    change (φ + ψ) (t + 1, k) - (φ + ψ) (t, k) =
      (φ (t + 1, k) - φ (t, k)) + (ψ (t + 1, k) - ψ (t, k))
    simp only [PeriodicSpace.add_apply]; ring
  map_smul' c φ := by
    ext ⟨t, k⟩
    change (c • φ) (t + 1, k) - (c • φ) (t, k) = c * (φ (t + 1, k) - φ (t, k))
    simp only [PeriodicSpace.smul_apply]; ring

/-- Underlying lattice function of `forwardDiffT φ` equals `rawForwardDiffT φ`. -/
@[simp]
theorem coe_forwardDiffT {T K : ℕ} (φ : PeriodicSpace T K) :
    ⇑(forwardDiffT φ) = rawForwardDiffT φ := by rfl

/-- Pointwise evaluation of `forwardDiffT` at $(t, k)$. -/
@[simp, grind =]
theorem forwardDiffT_apply {T K : ℕ} (φ : PeriodicSpace T K) (t k : ℤ) :
    forwardDiffT φ (t, k) = φ (t + 1, k) - φ (t, k) := by rfl

/-- Backward time-difference $\mathbb{C}$-linear operator $\nabla_t : X_{T,K} \to X_{T,K}$ given by
$(\nabla_t \varphi)(t, k) = \varphi(t, k) - \varphi(t - 1, k)$. -/
def backwardDiffT {T K : ℕ} : PeriodicSpace T K →ₗ[ℂ] PeriodicSpace T K where
  toFun φ :=
    ⟨rawBackwardDiffT φ,
      ⟨fun t k ↦ by
        have hshift : t + (T : ℤ) - 1 = t - 1 + (T : ℤ) := by ring
        simp only [rawBackwardDiffT_apply, hshift, φ.apply_add_natCast_left],
        fun t k ↦ by simp only [rawBackwardDiffT_apply, φ.apply_add_natCast_right]⟩⟩
  map_add' φ ψ := by
    ext ⟨t, k⟩
    change (φ + ψ) (t, k) - (φ + ψ) (t - 1, k) =
      (φ (t, k) - φ (t - 1, k)) + (ψ (t, k) - ψ (t - 1, k))
    simp only [PeriodicSpace.add_apply]; ring
  map_smul' c φ := by
    ext ⟨t, k⟩
    change (c • φ) (t, k) - (c • φ) (t - 1, k) = c * (φ (t, k) - φ (t - 1, k))
    simp only [PeriodicSpace.smul_apply]; ring

/-- Underlying lattice function of `backwardDiffT φ` equals `rawBackwardDiffT φ`. -/
@[simp]
theorem coe_backwardDiffT {T K : ℕ} (φ : PeriodicSpace T K) :
    ⇑(backwardDiffT φ) = rawBackwardDiffT φ := by rfl

/-- Pointwise evaluation of `backwardDiffT` at $(t, k)$. -/
@[simp, grind =]
theorem backwardDiffT_apply {T K : ℕ} (φ : PeriodicSpace T K) (t k : ℤ) :
    backwardDiffT φ (t, k) = φ (t, k) - φ (t - 1, k) := by rfl

/-- Forward spatial-difference $\mathbb{C}$-linear operator $\Delta_k : X_{T,K} \to X_{T,K}$ given
by $(\Delta_k \varphi)(t, k) = \varphi(t, k + 1) - \varphi(t, k)$. -/
def forwardDiffK {T K : ℕ} : PeriodicSpace T K →ₗ[ℂ] PeriodicSpace T K where
  toFun φ :=
    ⟨rawForwardDiffK φ,
      ⟨fun t k ↦ by simp only [rawForwardDiffK_apply, φ.apply_add_natCast_left],
        fun t k ↦ by
          simp only [rawForwardDiffK_apply, add_right_comm k (K : ℤ) 1,
            φ.apply_add_natCast_right]⟩⟩
  map_add' φ ψ := by
    ext ⟨t, k⟩
    change (φ + ψ) (t, k + 1) - (φ + ψ) (t, k) =
      (φ (t, k + 1) - φ (t, k)) + (ψ (t, k + 1) - ψ (t, k))
    simp only [PeriodicSpace.add_apply]; ring
  map_smul' c φ := by
    ext ⟨t, k⟩
    change (c • φ) (t, k + 1) - (c • φ) (t, k) = c * (φ (t, k + 1) - φ (t, k))
    simp only [PeriodicSpace.smul_apply]; ring

/-- Underlying lattice function of `forwardDiffK φ` equals `rawForwardDiffK φ`. -/
@[simp]
theorem coe_forwardDiffK {T K : ℕ} (φ : PeriodicSpace T K) :
    ⇑(forwardDiffK φ) = rawForwardDiffK φ := by rfl

/-- Pointwise evaluation of `forwardDiffK` at $(t, k)$. -/
@[simp, grind =]
theorem forwardDiffK_apply {T K : ℕ} (φ : PeriodicSpace T K) (t k : ℤ) :
    forwardDiffK φ (t, k) = φ (t, k + 1) - φ (t, k) := by rfl

/-- On `PeriodicSpace T K`, the shifted second spatial forward difference $(\Delta_k^2 \varphi)(t,
k - 1)$ agrees with the discrete spatial Laplacian. -/
theorem forwardDiffK_sq_shift_eq_laplacian {T K : ℕ} (φ : PeriodicSpace T K) (t k : ℤ) :
    forwardDiffK (forwardDiffK φ) (t, k - 1) = rawDiscreteLaplacianK φ (t, k) :=
  rawForwardDiffK_sq_shift_eq_laplacian φ t k

/-- The linear DNLS difference operator $L : X_{T,K} \to X_{T,K}$ defined by
$(L \varphi)(t, k) = i \beta (\Delta_t + \nabla_t)(\varphi)(t, k) +
\varepsilon (\Delta_k^2 \varphi)(t, k - 1)$. -/
def linearOp {T K : ℕ} (β ε : ℝ) : PeriodicSpace T K →ₗ[ℂ] PeriodicSpace T K where
  toFun φ :=
    ⟨fun p ↦
        Complex.I * (β : ℂ) * (forwardDiffT φ p + backwardDiffT φ p) +
          (ε : ℂ) * (forwardDiffK (forwardDiffK φ) (p.1, p.2 - 1)),
      ⟨fun t k ↦ by
        dsimp only
        rw [(forwardDiffT φ).apply_add_natCast_left, (backwardDiffT φ).apply_add_natCast_left,
          (forwardDiffK (forwardDiffK φ)).apply_add_natCast_left],
        fun t k ↦ by
          dsimp only
          have hshift : k + (K : ℤ) - 1 = k - 1 + (K : ℤ) := by ring
          rw [(forwardDiffT φ).apply_add_natCast_right, (backwardDiffT φ).apply_add_natCast_right,
            hshift, (forwardDiffK (forwardDiffK φ)).apply_add_natCast_right]⟩⟩
  map_add' φ ψ := by
    ext ⟨t, k⟩
    change
      Complex.I * (β : ℂ) * (forwardDiffT (φ + ψ) (t, k) + backwardDiffT (φ + ψ) (t, k)) +
          (ε : ℂ) * forwardDiffK (forwardDiffK (φ + ψ)) (t, k - 1) =
        (Complex.I * (β : ℂ) * (forwardDiffT φ (t, k) + backwardDiffT φ (t, k)) +
            (ε : ℂ) * forwardDiffK (forwardDiffK φ) (t, k - 1)) +
          (Complex.I * (β : ℂ) * (forwardDiffT ψ (t, k) + backwardDiffT ψ (t, k)) +
            (ε : ℂ) * forwardDiffK (forwardDiffK ψ) (t, k - 1))
    simp only [map_add, PeriodicSpace.add_apply]; ring
  map_smul' c φ := by
    ext ⟨t, k⟩
    change
      Complex.I * (β : ℂ) * (forwardDiffT (c • φ) (t, k) + backwardDiffT (c • φ) (t, k)) +
          (ε : ℂ) * forwardDiffK (forwardDiffK (c • φ)) (t, k - 1) =
        c * (Complex.I * (β : ℂ) * (forwardDiffT φ (t, k) + backwardDiffT φ (t, k)) +
          (ε : ℂ) * forwardDiffK (forwardDiffK φ) (t, k - 1))
    simp only [map_smul, PeriodicSpace.smul_apply]; ring

/-- Pointwise evaluation of `linearOp β ε φ` at $(t, k)$. -/
@[simp, grind =]
theorem linearOp_apply {T K : ℕ} (β ε : ℝ) (φ : PeriodicSpace T K) (t k : ℤ) :
    linearOp β ε φ (t, k) =
      Complex.I * (β : ℂ) * (forwardDiffT φ (t, k) + backwardDiffT φ (t, k)) +
        (ε : ℂ) * (forwardDiffK (forwardDiffK φ) (t, k - 1)) := by rfl

/-- Pointwise evaluation of `linearOp β ε φ` written via `forwardDiffT + backwardDiffT`. -/
theorem linearOp_apply_sum {T K : ℕ} (β ε : ℝ) (φ : PeriodicSpace T K) (t k : ℤ) :
    linearOp β ε φ (t, k) =
      Complex.I * (β : ℂ) *
          (((forwardDiffT + backwardDiffT : PeriodicSpace T K →ₗ[ℂ] PeriodicSpace T K) φ) (t, k)) +
        (ε : ℂ) * (forwardDiffK (forwardDiffK φ) (t, k - 1)) := by rfl

/-- Explicit five-point lattice formula for `linearOp β ε φ (t, k)`. -/
theorem linearOp_apply_expanded {T K : ℕ} (β ε : ℝ) (φ : PeriodicSpace T K) (t k : ℤ) :
    linearOp β ε φ (t, k) =
      Complex.I * (β : ℂ) * (φ (t + 1, k) - φ (t - 1, k)) +
        (ε : ℂ) * (φ (t, k + 1) - 2 * φ (t, k) + φ (t, k - 1)) := by
  rw [linearOp_apply, forwardDiffT_apply, backwardDiffT_apply,
    forwardDiffK_sq_shift_eq_laplacian, rawDiscreteLaplacianK_apply]
  ring

/-- The local cubic nonlinear operator $F : X_{T,K} \to X_{T,K}$ defined by
$(F(\varphi))(t, k) = -\gamma |\varphi(t, k)|^2 \varphi(t, k)$. -/
noncomputable def cubicOp {T K : ℕ} (γ : ℝ) (φ : PeriodicSpace T K) : PeriodicSpace T K :=
  ⟨fun p ↦ -(γ : ℂ) * (‖φ p‖ ^ 2 : ℂ) * φ p,
    ⟨fun t k ↦ by dsimp only; rw [φ.apply_add_natCast_left],
      fun t k ↦ by dsimp only; rw [φ.apply_add_natCast_right]⟩⟩

/-- Underlying lattice function of `cubicOp γ φ`. -/
theorem cubicOp_def {T K : ℕ} (γ : ℝ) (φ : PeriodicSpace T K) :
    ⇑(cubicOp γ φ) = fun p ↦ -(γ : ℂ) * (‖φ p‖ ^ 2 : ℂ) * φ p := by rfl

/-- Pointwise evaluation of `cubicOp γ φ` at $(t, k)$. -/
@[simp, grind =]
theorem cubicOp_apply {T K : ℕ} (γ : ℝ) (φ : PeriodicSpace T K) (t k : ℤ) :
    cubicOp γ φ (t, k) = -(γ : ℂ) * (‖φ (t, k)‖ ^ 2 : ℂ) * φ (t, k) := by rfl

/-- The cubic operator $F$ maps $0$ to $0$. -/
@[simp]
theorem cubicOp_zero {T K : ℕ} (γ : ℝ) : cubicOp (T := T) (K := K) γ 0 = 0 := by
  ext ⟨t, k⟩; simp

/-- The cubic operator $F$ is odd: $F(-\varphi) = -F(\varphi)$. -/
@[simp]
theorem cubicOp_neg {T K : ℕ} (γ : ℝ) (φ : PeriodicSpace T K) :
    cubicOp γ (-φ) = -cubicOp γ φ := by
  ext ⟨t, k⟩
  simp only [cubicOp_apply, PeriodicSpace.neg_apply, norm_neg, mul_neg]

/-- Pointwise modulus of `cubicOp γ φ (t, k)` equals $|\gamma| |\varphi(t, k)|^3$. -/
theorem norm_cubicOp_apply {T K : ℕ} (γ : ℝ) (φ : PeriodicSpace T K) (t k : ℤ) :
    ‖cubicOp γ φ (t, k)‖ = |γ| * ‖φ (t, k)‖ ^ 3 := by
  rw [cubicOp_apply, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  ring

/-- Supremum norm identity for the cubic operator on $X_{T,K}$:
$\|F(\varphi)\| = |\gamma| \|\varphi\|^3$. -/
@[simp]
theorem norm_cubicOp {T K : ℕ} [NeZero T] [NeZero K] (γ : ℝ) (φ : PeriodicSpace T K) :
    ‖cubicOp γ φ‖ = |γ| * ‖φ‖ ^ 3 := by
  apply le_antisymm
  · rw [PeriodicSpace.norm_le_iff (by positivity)]
    intro t k
    rw [norm_cubicOp_apply]
    gcongr
    exact PeriodicSpace.norm_apply_le φ (t, k)
  · obtain ⟨t, k, -, -, -, -, htk⟩ := PeriodicSpace.exists_norm_eq φ
    calc
      |γ| * ‖φ‖ ^ 3 = |γ| * ‖φ (t, k)‖ ^ 3 := by rw [htk]
      _ = ‖cubicOp γ φ (t, k)‖ := (norm_cubicOp_apply γ φ t k).symm
      _ ≤ ‖cubicOp γ φ‖ := PeriodicSpace.norm_apply_le (cubicOp γ φ) (t, k)

/-- The Nemitskii forcing operator $G : X_{T,K} \to X_{T,K}$ associated with a $T$-time-periodic
potential $g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$, defined by
$(G(\varphi))(t, k) = g(t, \varphi(t, k))$. -/
def nemitskiiOp {T K : ℕ} (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g)
    (φ : PeriodicSpace T K) : PeriodicSpace T K :=
  ⟨fun p ↦ g (p.1, φ p),
    ⟨fun t k ↦ by dsimp only; rw [φ.apply_add_natCast_left, hg_per t (φ (t, k))],
      fun t k ↦ by dsimp only; rw [φ.apply_add_natCast_right]⟩⟩

/-- Underlying lattice function of `nemitskiiOp g hg_per φ`. -/
theorem nemitskiiOp_def {T K : ℕ} (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g)
    (φ : PeriodicSpace T K) :
    ⇑(nemitskiiOp g hg_per φ) = fun p ↦ g (p.1, φ p) := by rfl

/-- Pointwise evaluation of `nemitskiiOp g hg_per φ` at $(t, k)$. -/
@[simp, grind =]
theorem nemitskiiOp_apply {T K : ℕ} (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g)
    (φ : PeriodicSpace T K) (t k : ℤ) :
    nemitskiiOp g hg_per φ (t, k) = g (t, φ (t, k)) := by rfl

/-- For $\varphi \in X_{T,K}$ and a $T$-time-periodic potential $g$, $\varphi$ solves the discrete
nonlinear Schrödinger equation on $\mathbb{Z} \times \mathbb{Z}$ if and only if
$L \varphi = F(\varphi) + G(\varphi)$ holds in $X_{T,K}$. -/
theorem isDNLSSolution_iff_operator_eq {T K : ℕ} (β ε γ : ℝ) (g : ℤ × ℂ → ℂ)
    (hg_per : IsTimePeriodic T g) (φ : PeriodicSpace T K) :
    IsDNLSSolution β ε γ g φ ↔ linearOp β ε φ = cubicOp γ φ + nemitskiiOp g hg_per φ := by
  rw [isDNLSSolution_iff, PeriodicSpace.ext_iff]
  constructor
  · intro h ⟨t, k⟩
    have htk := h t k
    simp only [linearOp_apply, PeriodicSpace.add_apply, forwardDiffT_apply,
      backwardDiffT_apply, coe_forwardDiffK, cubicOp_apply, nemitskiiOp_apply]
    simp only [rawForwardDiffT_apply, rawBackwardDiffT_apply] at htk
    linear_combination htk
  · intro h t k
    have htk := h (t, k)
    simp only [linearOp_apply, PeriodicSpace.add_apply, forwardDiffT_apply,
      backwardDiffT_apply, coe_forwardDiffK, cubicOp_apply, nemitskiiOp_apply] at htk
    simp only [rawForwardDiffT_apply, rawBackwardDiffT_apply]
    linear_combination htk

/-- Existence of a $(T, K)$-periodic lattice solution to the DNLS equation on
$\mathbb{Z} \times \mathbb{Z}$ is equivalent to existence of a solution $\varphi \in X_{T,K}$ to
$L \varphi = F(\varphi) + G(\varphi)$. -/
theorem exists_periodic_dnlsSolution_iff_operator_eq {T K : ℕ} (β ε γ : ℝ) (g : ℤ × ℂ → ℂ)
    (hg_per : IsTimePeriodic T g) :
    (∃ φ : ℤ × ℤ → ℂ, IsDoublyPeriodic T K φ ∧ IsDNLSSolution β ε γ g φ) ↔
      ∃ φ : PeriodicSpace T K, linearOp β ε φ = cubicOp γ φ + nemitskiiOp g hg_per φ :=
  ⟨fun ⟨φ, hper, hsol⟩ ↦
    ⟨⟨φ, hper⟩, (isDNLSSolution_iff_operator_eq β ε γ g hg_per ⟨φ, hper⟩).mp hsol⟩,
    fun ⟨φ, hop⟩ ↦
      ⟨φ, φ.isDoublyPeriodic, (isDNLSSolution_iff_operator_eq β ε γ g hg_per φ).mpr hop⟩⟩

/-! ### Continuity of $L$, $F$, and $G$, continuous linear bundles, and subcubic estimates -/

/-- The linear difference operator $L : X_{T,K} \to X_{T,K}$ is continuous on the
finite-dimensional Banach space $X_{T,K}$. -/
@[fun_prop]
theorem continuous_linearOp {T K : ℕ} [NeZero T] [NeZero K] (β ε : ℝ) :
    Continuous (linearOp (T := T) (K := K) β ε) :=
  (linearOp β ε).continuous_of_finiteDimensional

/-- The cubic nonlinear operator $F : X_{T,K} \to X_{T,K}$ is continuous on $X_{T,K}$. -/
@[fun_prop]
theorem continuous_cubicOp {T K : ℕ} [NeZero T] [NeZero K] (γ : ℝ) :
    Continuous (cubicOp (T := T) (K := K) γ) := by
  rw [PeriodicSpace.continuous_iff_forall_eval]
  intro t k
  simp only [cubicOp_apply]
  have heval : Continuous (fun φ : PeriodicSpace T K ↦ φ (t, k)) :=
    PeriodicSpace.continuous_eval (t, k)
  have hnorm : Continuous (fun φ : PeriodicSpace T K ↦ (‖φ (t, k)‖ : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.comp (continuous_norm.comp heval)).pow 2
  have h1 : Continuous (fun φ : PeriodicSpace T K ↦ -(γ : ℂ) * (‖φ (t, k)‖ : ℂ) ^ 2) :=
    continuous_mul.comp (continuous_const.prodMk hnorm)
  exact continuous_mul.comp (h1.prodMk heval)

/-- For any continuous $T$-time-periodic potential $g : \mathbb{Z} \times \mathbb{C} \to
\mathbb{C}$, the Nemitskii operator $G : X_{T,K} \to X_{T,K}$ is continuous on $X_{T,K}$. -/
@[fun_prop]
theorem continuous_nemitskiiOp {T K : ℕ} [NeZero T] [NeZero K] (g : ℤ × ℂ → ℂ)
    (hg_per : IsTimePeriodic T g) (hg_cont : Continuous g) :
    Continuous (nemitskiiOp (T := T) (K := K) g hg_per) := by
  rw [PeriodicSpace.continuous_iff_forall_eval]
  intro t k
  simp only [nemitskiiOp_apply]
  exact hg_cont.comp (continuous_const.prodMk (PeriodicSpace.continuous_eval (t, k)))

/-- Combined continuity statement for the linear operator $L$, the cubic operator $F$, and the
Nemitskii operator $G$ on $X_{T,K}$. -/
theorem continuous_operators {T K : ℕ} [NeZero T] [NeZero K] (β ε γ : ℝ) (g : ℤ × ℂ → ℂ)
    (hg_per : IsTimePeriodic T g) (hg_cont : Continuous g) :
    Continuous (linearOp (T := T) (K := K) β ε) ∧
      Continuous (cubicOp (T := T) (K := K) γ) ∧
      Continuous (nemitskiiOp (T := T) (K := K) g hg_per) :=
  ⟨continuous_linearOp β ε, continuous_cubicOp γ, continuous_nemitskiiOp g hg_per hg_cont⟩

/-- Forward time-difference operator $\Delta_t$ bundled as a continuous $\mathbb{C}$-linear map on
$X_{T,K}$. -/
noncomputable def forwardDiffTCLM {T K : ℕ} [NeZero T] [NeZero K] :
    PeriodicSpace T K →L[ℂ] PeriodicSpace T K := forwardDiffT.toContinuousLinearMap

/-- Backward time-difference operator $\nabla_t$ bundled as a continuous $\mathbb{C}$-linear map on
$X_{T,K}$. -/
noncomputable def backwardDiffTCLM {T K : ℕ} [NeZero T] [NeZero K] :
    PeriodicSpace T K →L[ℂ] PeriodicSpace T K := backwardDiffT.toContinuousLinearMap

/-- Forward spatial-difference operator $\Delta_k$ bundled as a continuous $\mathbb{C}$-linear map
on $X_{T,K}$. -/
noncomputable def forwardDiffKCLM {T K : ℕ} [NeZero T] [NeZero K] :
    PeriodicSpace T K →L[ℂ] PeriodicSpace T K := forwardDiffK.toContinuousLinearMap

/-- Pointwise evaluation of `forwardDiffTCLM`. -/
@[simp, grind =]
theorem forwardDiffTCLM_apply {T K : ℕ} [NeZero T] [NeZero K] (φ : PeriodicSpace T K) (t k : ℤ) :
    forwardDiffTCLM φ (t, k) = φ (t + 1, k) - φ (t, k) := by rfl

/-- Pointwise evaluation of `backwardDiffTCLM`. -/
@[simp, grind =]
theorem backwardDiffTCLM_apply {T K : ℕ} [NeZero T] [NeZero K] (φ : PeriodicSpace T K) (t k : ℤ) :
    backwardDiffTCLM φ (t, k) = φ (t, k) - φ (t - 1, k) := by rfl

/-- Pointwise evaluation of `forwardDiffKCLM`. -/
@[simp, grind =]
theorem forwardDiffKCLM_apply {T K : ℕ} [NeZero T] [NeZero K] (φ : PeriodicSpace T K) (t k : ℤ) :
    forwardDiffKCLM φ (t, k) = φ (t, k + 1) - φ (t, k) := by rfl

/-- The linear DNLS operator $L$ bundled as a continuous $\mathbb{C}$-linear endomorphism of
$X_{T,K}$. -/
noncomputable def linearOpCLM {T K : ℕ} [NeZero T] [NeZero K] (β ε : ℝ) :
    PeriodicSpace T K →L[ℂ] PeriodicSpace T K := (linearOp β ε).toContinuousLinearMap

/-- Coercing `linearOpCLM β ε` to a function agrees with `linearOp β ε`. -/
@[simp]
theorem coe_linearOpCLM {T K : ℕ} [NeZero T] [NeZero K] (β ε : ℝ) :
    ⇑(linearOpCLM (T := T) (K := K) β ε) = ⇑(linearOp β ε) := by rfl

/-- Pointwise evaluation of `linearOpCLM β ε φ` at $(t, k)$. -/
@[grind =]
theorem linearOpCLM_apply {T K : ℕ} [NeZero T] [NeZero K] (β ε : ℝ)
    (φ : PeriodicSpace T K) (t k : ℤ) :
    linearOpCLM β ε φ (t, k) = linearOp β ε φ (t, k) := by rfl

/-- The linear DNLS operator $L$ viewed as a continuous $\mathbb{R}$-linear endomorphism of
$X_{T,K}$ via scalar restriction. -/
noncomputable def linearOpRealCLM {T K : ℕ} [NeZero T] [NeZero K] (β ε : ℝ) :
    PeriodicSpace T K →L[ℝ] PeriodicSpace T K := (linearOpCLM β ε).restrictScalars ℝ

/-- Pointwise evaluation of `linearOpRealCLM` agrees with `linearOpCLM`. -/
@[simp, grind =]
theorem linearOpRealCLM_apply {T K : ℕ} [NeZero T] [NeZero K] (β ε : ℝ)
    (φ : PeriodicSpace T K) : linearOpRealCLM β ε φ = linearOpCLM β ε φ := by rfl

/-- Restricting scalars from $\mathbb{C}$ to $\mathbb{R}$ preserves the operator norm of $L$. -/
@[simp]
theorem norm_linearOpRealCLM {T K : ℕ} [NeZero T] [NeZero K] (β ε : ℝ) :
    ‖linearOpRealCLM (T := T) (K := K) β ε‖ = ‖linearOpCLM (T := T) (K := K) β ε‖ :=
  ContinuousLinearMap.norm_restrictScalars (linearOpCLM β ε)

/-- Equivalence between `IsDNLSSolution` and the continuous-linear operator equation
$L \varphi = F(\varphi) + G(\varphi)$ in $X_{T,K}$. -/
theorem isDNLSSolution_iff_operator_clm_eq {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ : ℝ) (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g) (φ : PeriodicSpace T K) :
    IsDNLSSolution β ε γ g φ ↔ linearOpCLM β ε φ = cubicOp γ φ + nemitskiiOp g hg_per φ :=
  isDNLSSolution_iff_operator_eq β ε γ g hg_per φ

/-- For any real shift $s > \|L\|$, the shifted linear operator $A = L - s I$ is a continuous
$\mathbb{C}$-linear automorphism of $X_{T,K}$. -/
noncomputable def shiftedLinearOpCLE {T K : ℕ} [NeZero T] [NeZero K] (β ε s : ℝ)
    (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s) :
    PeriodicSpace T K ≃L[ℂ] PeriodicSpace T K :=
  let A : PeriodicSpace T K →ₗ[ℂ] PeriodicSpace T K := linearOp β ε - (s : ℂ) • LinearMap.id
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    by_contra hne
    have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hne
    have heq : linearOpCLM β ε φ = (s : ℂ) • φ := sub_eq_zero.mp hφ
    have hspos : 0 ≤ s := (norm_nonneg _).trans hs.le
    have h1 : s * ‖φ‖ = ‖linearOpCLM β ε φ‖ := by
      rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hspos]
    have h2 : ‖linearOpCLM β ε φ‖ ≤ ‖linearOpCLM (T := T) (K := K) β ε‖ * ‖φ‖ :=
      (linearOpCLM β ε).le_opNorm φ
    have hlt : ‖linearOpCLM (T := T) (K := K) β ε‖ * ‖φ‖ < s * ‖φ‖ :=
      mul_lt_mul_of_pos_right hs hpos
    linarith
  (LinearEquiv.ofBijective A ⟨hinj, LinearMap.surjective_of_injective hinj⟩)
    |>.toContinuousLinearEquiv

/-- Applying `shiftedLinearOpCLE β ε s hs` evaluates $(L - s I)\varphi$. -/
@[simp, grind =]
theorem shiftedLinearOpCLE_apply {T K : ℕ} [NeZero T] [NeZero K] (β ε s : ℝ)
    (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s) (φ : PeriodicSpace T K) :
    shiftedLinearOpCLE β ε s hs φ = linearOpCLM β ε φ - (s : ℂ) • φ := by rfl

/-- Applying `shiftedLinearOpCLE` agrees with real scalar multiplication $L \varphi - s \cdot
\varphi$. -/
theorem shiftedLinearOpCLE_apply_real_smul {T K : ℕ} [NeZero T] [NeZero K] (β ε s : ℝ)
    (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s) (φ : PeriodicSpace T K) :
    shiftedLinearOpCLE β ε s hs φ = linearOpCLM β ε φ - s • φ := by
  ext ⟨t, k⟩; simp

/-- On $X_{T,K}$, the shifted operator $A = L - s I$ has strictly positive operator norm. -/
theorem shiftedLinearOpCLE_norm_pos {T K : ℕ} [NeZero T] [NeZero K] (β ε s : ℝ)
    (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s) :
    0 < ‖(shiftedLinearOpCLE (T := T) (K := K) β ε s hs :
      PeriodicSpace T K →L[ℂ] PeriodicSpace T K)‖ := by
  let A := shiftedLinearOpCLE (T := T) (K := K) β ε s hs
  obtain ⟨φ, hφ⟩ := exists_ne (0 : PeriodicSpace T K)
  have hAφ : 0 < ‖A φ‖ := norm_pos_iff.mpr (A.map_ne_zero_iff.mpr hφ)
  have hle := (A : PeriodicSpace T K →L[ℂ] PeriodicSpace T K).le_opNorm φ
  exact pos_of_mul_pos_left (hAφ.trans_le hle) (norm_nonneg φ)

/-- On $X_{T,K}$, the inverse $(L - s I)^{-1}$ has strictly positive operator norm. -/
theorem shiftedLinearOpCLE_symm_norm_pos {T K : ℕ} [NeZero T] [NeZero K] (β ε s : ℝ)
    (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s) :
    0 < ‖((shiftedLinearOpCLE (T := T) (K := K) β ε s hs).symm :
      PeriodicSpace T K →L[ℂ] PeriodicSpace T K)‖ := by
  let A := (shiftedLinearOpCLE (T := T) (K := K) β ε s hs).symm
  obtain ⟨φ, hφ⟩ := exists_ne (0 : PeriodicSpace T K)
  have hAφ : 0 < ‖A φ‖ := norm_pos_iff.mpr (A.map_ne_zero_iff.mpr hφ)
  have hle := (A : PeriodicSpace T K →L[ℂ] PeriodicSpace T K).le_opNorm φ
  exact pos_of_mul_pos_left (hAφ.trans_le hle) (norm_nonneg φ)

/-- Lower bound $\|A\|^{-1} \|\psi\| \le \|A^{-1} \psi\|$ for $A = L - s I$ on $X_{T,K}$. -/
theorem div_norm_le_norm_shiftedLinearOpCLE_symm {T K : ℕ} [NeZero T] [NeZero K]
    (β ε s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s) (ψ : PeriodicSpace T K) :
    ‖ψ‖ / ‖(shiftedLinearOpCLE (T := T) (K := K) β ε s hs :
      PeriodicSpace T K →L[ℂ] PeriodicSpace T K)‖ ≤
      ‖(shiftedLinearOpCLE (T := T) (K := K) β ε s hs).symm ψ‖ := by
  let A := shiftedLinearOpCLE (T := T) (K := K) β ε s hs
  rw [div_le_iff₀' (shiftedLinearOpCLE_norm_pos β ε s hs)]
  calc
    ‖ψ‖ = ‖A (A.symm ψ)‖ := by rw [A.apply_symm_apply]
    _ ≤ ‖(A : PeriodicSpace T K →L[ℂ] PeriodicSpace T K)‖ * ‖A.symm ψ‖ :=
      (A : PeriodicSpace T K →L[ℂ] PeriodicSpace T K).le_opNorm (A.symm ψ)

/-- A continuous $T$-time-periodic potential $g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$
($T \ge 1$) is uniformly bounded on $\mathbb{Z} \times \{z \in \mathbb{C} \mid \|z\| \le R\}$ for
every radius $R \in \mathbb{R}$. -/
theorem IsTimePeriodic.exists_norm_bound_on_closedBall {T : ℕ} [NeZero T] {g : ℤ × ℂ → ℂ}
    (hg_per : IsTimePeriodic T g) (hg_cont : Continuous g) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℤ) (z : ℂ), ‖z‖ ≤ R → ‖g (t, z)‖ ≤ M := by
  have hg_slice : ∀ i : Fin T, ∃ M : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖g (i, z)‖ ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image
      (continuous_norm.comp ((continuous_prod_int_iff.mp hg_cont) i)).continuousOn
    exact ⟨M, fun z hz ↦ hM ⟨z, hz, rfl⟩⟩
  choose Mf hMf using hg_slice
  refine ⟨Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, NeZero.pos T⟩⟩)
      (fun i : Fin T ↦ max 0 (Mf i)),
    le_trans (le_max_left 0 (Mf ⟨0, NeZero.pos T⟩))
      (Finset.le_sup' (fun i : Fin T ↦ max 0 (Mf i)) (Finset.mem_univ _)), fun t z hz ↦ ?_⟩
  have hgt : g (t, z) = g (modFin T t, z) := by rw [coe_modFin, hg_per.apply_emod]
  rw [hgt]
  exact (hMf (modFin T t) z (by simpa using hz)).trans <|
    (le_max_right 0 (Mf (modFin T t))).trans
      (Finset.le_sup' (fun j : Fin T ↦ max 0 (Mf j)) (Finset.mem_univ _))

/-- If $g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$ is continuous, $T$-time-periodic
($T \ge 1$), and subcubic at infinity ($\lim_{|z| \to \infty} g(t, z) / |z|^3 = 0$ for every
$t \in \mathbb{Z}$), then for every $\delta > 0$ there exists $M \ge 0$ such that
$\|G(\varphi)\| \le M + \delta \|\varphi\|^3$ for all $\varphi \in X_{T,K}$. -/
theorem nemitskiiOp_subcubic_bound {T K : ℕ} [NeZero T] [NeZero K] {g : ℤ × ℂ → ℂ}
    (hg_per : IsTimePeriodic T g) (hg_cont : Continuous g)
    (hg_sub : ∀ t : ℤ,
      Filter.Tendsto (fun z : ℂ ↦ g (t, z) / (‖z‖ : ℂ) ^ 3) (Bornology.cobounded ℂ) (nhds 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ φ : PeriodicSpace T K,
      ‖nemitskiiOp (T := T) (K := K) g hg_per φ‖ ≤ M + δ * ‖φ‖ ^ 3 := by
  have hthresh : ∀ i : Fin T, ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖g (i, z)‖ ≤ δ * ‖z‖ ^ 3 := by
    intro i
    have htend : Filter.Tendsto (fun z : ℂ ↦ ‖g (i, z) / (‖z‖ : ℂ) ^ 3‖)
        (Filter.comap norm Filter.atTop) (nhds 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp (hg_sub i))
    obtain ⟨S, hS, hsub⟩ := Filter.mem_comap.mp (htend.eventually (gt_mem_nhds hδ))
    obtain ⟨R₀, hR₀⟩ := Filter.mem_atTop_sets.mp hS
    refine ⟨max 1 R₀, by positivity, fun z hz ↦ ?_⟩
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 R₀).trans hz)
    have hlt : ‖g (i, z) / (‖z‖ : ℂ) ^ 3‖ < δ := hsub (hR₀ ‖z‖ ((le_max_right 1 R₀).trans hz))
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_lt_iff₀ (pow_pos hzpos 3)] at hlt
    exact hlt.le
  choose Rf _ hRf using hthresh
  let Rstar : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, NeZero.pos T⟩⟩) Rf
  obtain ⟨M, hM0, hM⟩ := hg_per.exists_norm_bound_on_closedBall hg_cont Rstar
  refine ⟨M, hM0, fun φ ↦ ?_⟩
  rw [PeriodicSpace.norm_le_iff (by positivity)]
  intro t k
  rw [nemitskiiOp_apply]
  by_cases hz : ‖φ (t, k)‖ ≤ Rstar
  · exact (hM t (φ (t, k)) hz).trans (le_add_of_nonneg_right (by positivity))
  · push Not at hz
    have hgt : g (t, φ (t, k)) = g (modFin T t, φ (t, k)) := by
      rw [coe_modFin, hg_per.apply_emod]
    have hRi : Rf (modFin T t) ≤ ‖φ (t, k)‖ :=
      (Finset.le_sup' Rf (Finset.mem_univ (modFin T t))).trans hz.le
    rw [hgt]
    calc
      ‖g (modFin T t, φ (t, k))‖ ≤ δ * ‖φ (t, k)‖ ^ 3 := hRf (modFin T t) (φ (t, k)) hRi
      _ ≤ δ * ‖φ‖ ^ 3 := by gcongr; exact PeriodicSpace.norm_apply_le φ (t, k)
      _ ≤ M + δ * ‖φ‖ ^ 3 := le_add_of_nonneg_left hM0

end Papers.arxiv_2605_29145
