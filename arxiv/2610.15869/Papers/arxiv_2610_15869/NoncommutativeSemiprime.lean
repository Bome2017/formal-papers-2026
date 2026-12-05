module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Cimprič, "Semiprime and real
   submodules of arbitrary modules are intersections of prime and real prime submodules",
   arXiv:2610.15869v1, https://arxiv.org/abs/2610.15869v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_2610_15869.SemiprimeDefs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Semiprime and Prime Submodules over Noncommutative Rings

This module formalizes the noncommutative semiprime and prime submodule theory from Section 6
(`\label{rem:ncsemi}`) of Jakob Cimprič, *Semiprime and real submodules of arbitrary modules are
intersections of prime and real prime submodules* (`arXiv:2610.15869`).

For a left module $M$ over a (not necessarily commutative) unital ring $R$ and a submodule
$N \le M$, the elementwise colon ideal $(N : m)$ is replaced by the two-sided residual ideal
$\langle N : m \rangle := \{r \in R : r R m \subseteq N\}$, defined as `twoSidedColon N m`. A
submodule $N \le M$ is two-sided semiprime (`IsTwoSidedSemiprime`) if
$m \in \langle N : m \rangle M$ implies $m \in N$, and a module $M$ is two-sided semiprime
(`IsTwoSidedSemiprimeModule`) if $\bot \le M$ is two-sided semiprime. We prove the annihilator
quotient identity, quotient characterization, coordinate criterion on `Fin n → R`, classical
left-ideal equivalence $a R a \subseteq I \implies a \in I$, commutative bridges to
`IsColonSemiprime` and `IsColonSemiprimeModule`, comparisons with Dauns' prime submodules
(`IsTwoSidedPrime`), Koh's left ideals of prime type, and Dauns/Saraç semiprime submodules
(`IsDaunsSemiprime`), and the $2 \times 2$ matrix witness over a field showing that replacing
$\langle N : m \rangle$ by $(N : m)$ is strictly too strong.

## Main declarations

- `twoSidedColon`, `twoSidedColon_def`, `mem_twoSidedColon_iff`, `instIsTwoSidedTwoSidedColon`,
  `twoSidedColon_eq_annihilator_quotient`, `bot_twoSidedColon_mkQ`,
  `bot_twoSidedColon_quotient_mk`, `twoSided_smul_top_self`, `twoSidedColon_eq_colon_singleton`:
  two-sided residual ideal $\langle N : m \rangle$ and its commutative collapse to $(N : m)$.
- `IsTwoSidedSemiprimeModule`, `isTwoSidedSemiprimeModule_def`, `isTwoSidedSemiprimeModule_iff`,
  `IsTwoSidedSemiprimeModule.eq_zero_of_mem_twoSidedColon_smul_top`,
  `isTwoSidedSemiprimeModule_of_subsingleton`, `IsTwoSidedSemiprime`, `isTwoSidedSemiprime_def`,
  `isTwoSidedSemiprime_iff`, `IsTwoSidedSemiprime.mem_of_mem_twoSidedColon_smul_top`,
  `isTwoSidedSemiprime_bot_iff`, `isTwoSidedSemiprime_top`, `isTwoSidedSemiprime_iff_quotient`,
  `mem_smul_top_pi_twoSided_iff`, `isTwoSidedSemiprime_pi_iff`, `isTwoSidedSemiprime_ideal_iff`,
  `isTwoSidedSemiprime_iff_isColonSemiprime`,
  `isTwoSidedSemiprimeModule_iff_isColonSemiprimeModule`: noncommutative semiprime modules and
  submodules, coordinate criterion on $R^n$, classical left-ideal criterion, and commutative
  bridges.
- `IsTwoSidedPrime`, `isTwoSidedPrime_def`, `isTwoSidedPrime_iff`, `IsTwoSidedPrime.ne_top`,
  `isTwoSidedPrime_ideal_iff`, `IsTwoSidedPrime.isTwoSidedSemiprime`,
  `isTwoSidedPrime_iff_isPrime`, `IsDaunsSemiprime`, `isDaunsSemiprime_def`,
  `isDaunsSemiprime_iff`, `IsDaunsSemiprime.ne_top`, `IsTwoSidedSemiprime.isDaunsSemiprime`,
  `isTwoSidedSemiprime_ideal_iff_isDaunsSemiprime`, `isDaunsSemiprime_iff_isSemiprime`:
  Dauns' prime submodules, Koh's prime-type left ideals, Dauns/Saraç semiprime submodules, and
  commutative comparisons with `Submodule.IsPrime` and `Submodule.IsSemiprime`.
- `forall_mul_mul_eq_zero_matrix_two`, `isTwoSidedSemiprime_bot_matrix_two`,
  `single_zero_one_ne_zero`, `single_zero_one_mem_colon_singleton_smul_top`,
  `not_elementwise_colon_semiprime_bot_matrix_two`: $2 \times 2$ matrix witness over a field
  showing $(0 : E_{12}) M_2(k)$ contains $E_{12} \neq 0$ while $\bot \le M_2(k)$ is two-sided
  semiprime.

## Source correspondence

- Section 6 (`\label{sec:remarks}`, `\label{rem:ncsemi}`, lines 358–363):
  - Two-sided residual $\langle N : m \rangle$: `twoSidedColon`, `mem_twoSidedColon_iff`,
    `instIsTwoSidedTwoSidedColon`, `twoSidedColon_eq_annihilator_quotient`,
    `twoSidedColon_eq_colon_singleton`.
  - Noncommutative semiprime modules and submodules: `IsTwoSidedSemiprimeModule`,
    `IsTwoSidedSemiprime`, `isTwoSidedSemiprime_iff_quotient`, `mem_smul_top_pi_twoSided_iff`,
    `isTwoSidedSemiprime_pi_iff`, `isTwoSidedSemiprime_ideal_iff`,
    `isTwoSidedSemiprime_iff_isColonSemiprime`,
    `isTwoSidedSemiprimeModule_iff_isColonSemiprimeModule`.
  - $2 \times 2$ matrix witness against elementwise colon: `forall_mul_mul_eq_zero_matrix_two`,
    `isTwoSidedSemiprime_bot_matrix_two`, `single_zero_one_ne_zero`,
    `single_zero_one_mem_colon_singleton_smul_top`,
    `not_elementwise_colon_semiprime_bot_matrix_two`.
  - Prime and Dauns/Saraç semiprime comparisons: `IsTwoSidedPrime`, `isTwoSidedPrime_ideal_iff`,
    `IsTwoSidedPrime.isTwoSidedSemiprime`, `isTwoSidedPrime_iff_isPrime`, `IsDaunsSemiprime`,
    `IsTwoSidedSemiprime.isDaunsSemiprime`, `isTwoSidedSemiprime_ideal_iff_isDaunsSemiprime`,
    `isDaunsSemiprime_iff_isSemiprime`.
-/

public section

namespace Papers.arxiv_2610_15869

open Submodule

/-! ### 1. Two-sided residual ideal -/

section TwoSidedColon

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The two-sided residual ideal $\langle N : m \rangle := \{r \in R : r R m \subseteq N\}$ of an
element $m \in M$ with respect to a submodule $N \le M$, defined as the colon ideal of the cyclic
submodule $R m$ inside $N$. -/
def twoSidedColon (N : Submodule R M) (m : M) : Ideal R :=
  N.colon (Submodule.span R {m} : Set M)

/-- Definitional unfolding of `twoSidedColon`. -/
theorem twoSidedColon_def (N : Submodule R M) (m : M) :
    twoSidedColon N m = N.colon (Submodule.span R {m} : Set M) := by
  rfl

/-- An element $r \in R$ lies in `twoSidedColon N m` if and only if $(r s) \cdot m \in N$ for
every $s \in R$. -/
@[simp, grind =]
theorem mem_twoSidedColon_iff {N : Submodule R M} {m : M} {r : R} :
    r ∈ twoSidedColon N m ↔ ∀ s : R, (r * s) • m ∈ N := by
  rw [twoSidedColon_def, mem_colon]
  refine ⟨fun h s ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [mul_smul]
    exact h (s • m) (smul_mem _ s (mem_span_singleton_self m))
  · obtain ⟨s, rfl⟩ := mem_span_singleton.mp hx
    rw [← mul_smul]
    exact h s

/-- The residual ideal `twoSidedColon N m` is always a two-sided ideal of $R$. -/
instance instIsTwoSidedTwoSidedColon (N : Submodule R M) (m : M) :
    (twoSidedColon N m).IsTwoSided :=
  inferInstanceAs ((N.colon (Submodule.span R {m} : Set M)).IsTwoSided)

/-- The two-sided residual `twoSidedColon N m` equals the annihilator of the cyclic submodule
$R(m + N)$ in the quotient module $M / N$. -/
theorem twoSidedColon_eq_annihilator_quotient (N : Submodule R M) (m : M) :
    twoSidedColon N m = (Submodule.span R {N.mkQ m}).annihilator := by
  have hmap : (Submodule.span R ({m} : Set M)).map N.mkQ = Submodule.span R {N.mkQ m} := by
    rw [map_span, Set.image_singleton]
  rw [← hmap, annihilator_map_mkQ_eq_colon, twoSidedColon_def]

/-- In a quotient module $M / N$, the two-sided residual of $\bot$ at $N.\mathrm{mkQ}\,m$
coincides with `twoSidedColon N m`. -/
theorem bot_twoSidedColon_mkQ (N : Submodule R M) (m : M) :
    twoSidedColon (⊥ : Submodule R (M ⧸ N)) (N.mkQ m) = twoSidedColon N m := by
  rw [twoSidedColon_def, bot_colon, twoSidedColon_eq_annihilator_quotient]

/-- In a quotient module $M / N$, the two-sided residual of $\bot$ at the coset
`Submodule.Quotient.mk m` coincides with `twoSidedColon N m`. -/
@[simp]
theorem bot_twoSidedColon_quotient_mk (N : Submodule R M) (m : M) :
    twoSidedColon (⊥ : Submodule R (M ⧸ N)) (Submodule.Quotient.mk m) = twoSidedColon N m :=
  bot_twoSidedColon_mkQ N m

/-- For a two-sided ideal $J$ of a unital ring $R$, acting on $\top \le R$ yields $J$ itself. -/
theorem twoSided_smul_top_self (J : Ideal R) [J.IsTwoSided] :
    J • (⊤ : Submodule R R) = J := by
  refine le_antisymm (smul_le.mpr fun r hr s _ ↦ J.mul_mem_right s hr) fun r hr ↦ ?_
  have hmem : r • (1 : R) ∈ J • (⊤ : Submodule R R) := smul_mem_smul hr mem_top
  simpa only [smul_eq_mul, mul_one] using hmem

end TwoSidedColon

section TwoSidedColonCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring $R$, the two-sided residual ideal `twoSidedColon N m` coincides with
the elementwise colon ideal `N.colon {m}`. -/
theorem twoSidedColon_eq_colon_singleton (N : Submodule R M) (m : M) :
    twoSidedColon N m = N.colon {m} := by
  rw [twoSidedColon_def, colon_span]

end TwoSidedColonCommRing

/-! ### 2. Two-sided semiprime modules and submodules -/

section SemiprimeModuleDefs

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- A left $R$-module $M$ over a (not necessarily commutative) ring $R$ is *two-sided semiprime*
if for every $m \in M$, belonging to $\mathrm{Ann}_R(R m) \cdot M$ forces $m = 0$. -/
def IsTwoSidedSemiprimeModule : Prop :=
  ∀ m : M, m ∈ (twoSidedColon (⊥ : Submodule R M) m) • (⊤ : Submodule R M) → m = 0

/-- Definitional unfolding of `IsTwoSidedSemiprimeModule` in terms of `twoSidedColon`. -/
theorem isTwoSidedSemiprimeModule_def :
    IsTwoSidedSemiprimeModule R M =
      ∀ m : M, m ∈ (twoSidedColon (⊥ : Submodule R M) m) • (⊤ : Submodule R M) → m = 0 := by
  rfl

end SemiprimeModuleDefs

section SemiprimeModuleAPI

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Characterization of `IsTwoSidedSemiprimeModule`. -/
@[grind =]
theorem isTwoSidedSemiprimeModule_iff :
    IsTwoSidedSemiprimeModule R M ↔
      ∀ m : M, m ∈ (twoSidedColon (⊥ : Submodule R M) m) • (⊤ : Submodule R M) → m = 0 := by
  rfl

/-- If $M$ is two-sided semiprime and $m \in \mathrm{Ann}_R(R m) \cdot M$, then $m = 0$. -/
theorem IsTwoSidedSemiprimeModule.eq_zero_of_mem_twoSidedColon_smul_top
    (hM : IsTwoSidedSemiprimeModule R M) {m : M}
    (hm : m ∈ (twoSidedColon (⊥ : Submodule R M) m) • (⊤ : Submodule R M)) : m = 0 :=
  hM m hm

/-- Every subsingleton $R$-module is two-sided semiprime. -/
theorem isTwoSidedSemiprimeModule_of_subsingleton [Subsingleton M] :
    IsTwoSidedSemiprimeModule R M :=
  fun m _ ↦ Subsingleton.elim m 0

end SemiprimeModuleAPI

section SemiprimeRing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A submodule $N \le M$ over a (not necessarily commutative) ring $R$ is *two-sided semiprime*
if $m \in \langle N : m \rangle M$ implies $m \in N$ for every $m \in M$. -/
def IsTwoSidedSemiprime (N : Submodule R M) : Prop :=
  ∀ m : M, m ∈ (twoSidedColon N m) • (⊤ : Submodule R M) → m ∈ N

/-- Definitional unfolding of `IsTwoSidedSemiprime`. -/
theorem isTwoSidedSemiprime_def (N : Submodule R M) :
    IsTwoSidedSemiprime N = ∀ m : M, m ∈ (twoSidedColon N m) • (⊤ : Submodule R M) → m ∈ N := by
  rfl

/-- Characterization of `IsTwoSidedSemiprime`. -/
@[grind =]
theorem isTwoSidedSemiprime_iff {N : Submodule R M} :
    IsTwoSidedSemiprime N ↔ ∀ m : M, m ∈ (twoSidedColon N m) • (⊤ : Submodule R M) → m ∈ N := by
  rfl

/-- If $N$ is two-sided semiprime and $m \in \langle N : m \rangle M$, then $m \in N$. -/
theorem IsTwoSidedSemiprime.mem_of_mem_twoSidedColon_smul_top {N : Submodule R M}
    (hN : IsTwoSidedSemiprime N) {m : M} (hm : m ∈ (twoSidedColon N m) • (⊤ : Submodule R M)) :
    m ∈ N :=
  hN m hm

/-- The zero submodule $\bot \le M$ is two-sided semiprime if and only if $M$ is a two-sided
semiprime $R$-module. -/
theorem isTwoSidedSemiprime_bot_iff :
    IsTwoSidedSemiprime (⊥ : Submodule R M) ↔ IsTwoSidedSemiprimeModule R M := by
  simp only [isTwoSidedSemiprime_iff, isTwoSidedSemiprimeModule_iff, mem_bot]

/-- The improper submodule $\top \le M$ is always two-sided semiprime. -/
@[simp]
theorem isTwoSidedSemiprime_top : IsTwoSidedSemiprime (⊤ : Submodule R M) :=
  fun _ _ ↦ mem_top

/-- A submodule $N \le M$ is two-sided semiprime if and only if the quotient module $M / N$ is
two-sided semiprime. -/
theorem isTwoSidedSemiprime_iff_quotient (N : Submodule R M) :
    IsTwoSidedSemiprime N ↔ IsTwoSidedSemiprimeModule R (M ⧸ N) := by
  rw [isTwoSidedSemiprimeModule_iff, isTwoSidedSemiprime_iff]
  have htop : (⊤ : Submodule R (M ⧸ N)) = (⊤ : Submodule R M).map N.mkQ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr (mkQ_surjective N)]
  refine ⟨fun hN q hq ↦ ?_, fun hQ m hm ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := mkQ_surjective N q
    rw [bot_twoSidedColon_mkQ, htop, ← map_smul''] at hq
    obtain ⟨m', hm', hmm'⟩ := mem_map.mp hq
    have hcol : twoSidedColon N m' = twoSidedColon N m := by
      rw [← bot_twoSidedColon_mkQ, hmm', bot_twoSidedColon_mkQ]
    have hm'N : m' ∈ N := hN m' (hcol ▸ hm')
    rw [← hmm', mkQ_apply, Quotient.mk_eq_zero]
    exact hm'N
  · rw [← Quotient.mk_eq_zero, ← mkQ_apply]
    apply hQ (N.mkQ m)
    rw [bot_twoSidedColon_mkQ, htop, ← map_smul'']
    exact mem_map_of_mem hm

end SemiprimeRing

section SemiprimeSpecializations

variable {R : Type*} [Ring R]

/-- For a two-sided left ideal $I$ of $R$, a vector $m \in R^n$ (`Fin n → R`) belongs to
$I \cdot \top$ if and only if every coordinate $m_i$ belongs to $I$. -/
theorem mem_smul_top_pi_twoSided_iff {n : ℕ} (I : Ideal R) [I.IsTwoSided] {m : Fin n → R} :
    m ∈ I • (⊤ : Submodule R (Fin n → R)) ↔ ∀ i : Fin n, m i ∈ I := by
  refine ⟨fun hm ↦ smul_induction_on hm (fun r hr x _ i ↦ I.mul_mem_right (x i) hr)
    (fun x y hx hy i ↦ I.add_mem (hx i) (hy i)), fun hm ↦ ?_⟩
  have heq : (∑ i : Fin n, (m i) • Pi.single i (1 : R)) = m := by
    ext j
    simp [Pi.single_apply]
  rw [← heq]
  exact sum_mem fun i _ ↦ smul_mem_smul (hm i) mem_top

/-- Coordinate characterization of two-sided semiprime submodules of `Fin n → R`:
$N$ is two-sided semiprime iff $(m_i s) \cdot m \in N$ for all $i$ and $s \in R$ implies
$m \in N$. -/
theorem isTwoSidedSemiprime_pi_iff {n : ℕ} {N : Submodule R (Fin n → R)} :
    IsTwoSidedSemiprime N ↔
      ∀ m : Fin n → R, (∀ i : Fin n, ∀ s : R, (m i * s) • m ∈ N) → m ∈ N := by
  simp only [isTwoSidedSemiprime_iff, mem_smul_top_pi_twoSided_iff, mem_twoSidedColon_iff]

/-- For a left ideal $I$ of a unital ring $R$ viewed as a submodule of $R$, two-sided
semiprimality coincides with $(\forall r \in R,\, a r a \in I) \implies a \in I$. -/
theorem isTwoSidedSemiprime_ideal_iff {I : Ideal R} :
    IsTwoSidedSemiprime (I : Submodule R R) ↔ ∀ a : R, (∀ r : R, a * r * a ∈ I) → a ∈ I := by
  rw [isTwoSidedSemiprime_iff]
  refine forall_congr' fun a ↦ ?_
  rw [twoSided_smul_top_self, mem_twoSidedColon_iff]
  simp only [smul_eq_mul]

end SemiprimeSpecializations

section SemiprimeCommRingBridges

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring $R$, `IsTwoSidedSemiprime` coincides with `IsColonSemiprime`. -/
theorem isTwoSidedSemiprime_iff_isColonSemiprime {N : Submodule R M} :
    IsTwoSidedSemiprime N ↔ IsColonSemiprime N := by
  simp only [isTwoSidedSemiprime_iff, isColonSemiprime_iff, twoSidedColon_eq_colon_singleton]

/-- Over a commutative ring $R$, `IsTwoSidedSemiprimeModule` coincides with
`IsColonSemiprimeModule`. -/
theorem isTwoSidedSemiprimeModule_iff_isColonSemiprimeModule :
    IsTwoSidedSemiprimeModule R M ↔ IsColonSemiprimeModule R M := by
  simp only [isTwoSidedSemiprimeModule_iff, isColonSemiprimeModule_iff,
    twoSidedColon_eq_colon_singleton]

end SemiprimeCommRingBridges

/-! ### 3. Noncommutative prime submodules and Dauns/Saraç semiprime submodules -/

section PrimeAndDaunsRing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A submodule $P \le M$ of a left $R$-module $M$ over a (not necessarily commutative) ring $R$
is *two-sided prime* (in the sense of Dauns) if $P \neq \top$ and $r R m \subseteq P$ implies
$m \in P$ or $r M \subseteq P$. -/
def IsTwoSidedPrime (P : Submodule R M) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃m : M⦄, (∀ s : R, (r * s) • m ∈ P) → m ∈ P ∨ r ∈ P.colon Set.univ

/-- Definitional unfolding of `IsTwoSidedPrime`. -/
theorem isTwoSidedPrime_def (P : Submodule R M) :
    IsTwoSidedPrime P =
      (P ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃m : M⦄, (∀ s : R, (r * s) • m ∈ P) → m ∈ P ∨ r ∈ P.colon Set.univ) := by
  rfl

/-- Characterization of `IsTwoSidedPrime`. -/
@[grind =]
theorem isTwoSidedPrime_iff {P : Submodule R M} :
    IsTwoSidedPrime P ↔
      P ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃m : M⦄, (∀ s : R, (r * s) • m ∈ P) → m ∈ P ∨ r ∈ P.colon Set.univ := by
  rfl

/-- A two-sided prime submodule is proper. -/
theorem IsTwoSidedPrime.ne_top {P : Submodule R M} (hP : IsTwoSidedPrime P) : P ≠ ⊤ :=
  hP.1

/-- For a left ideal $I$ of a unital ring $R$ viewed as a submodule of $R$, `IsTwoSidedPrime`
coincides with Koh's condition for a left ideal of prime type: $I \neq \top$ and
$(\forall r \in R,\, a r b \in I) \implies a \in I \vee b \in I$. -/
theorem isTwoSidedPrime_ideal_iff {I : Ideal R} :
    IsTwoSidedPrime (I : Submodule R R) ↔
      I ≠ ⊤ ∧ ∀ a b : R, (∀ r : R, a * r * b ∈ I) → a ∈ I ∨ b ∈ I := by
  rw [isTwoSidedPrime_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · rcases h hab with hb | ha
    · exact Or.inr hb
    · have ha1 : a • (1 : R) ∈ I := mem_colon_univ_iff.mp ha 1
      exact Or.inl (by simpa only [smul_eq_mul, mul_one] using ha1)
  · refine or_iff_not_imp_left.mpr fun hb ↦ mem_colon_univ_iff.mpr fun x ↦ ?_
    have hax : ∀ r : R, (a * x) * r * b ∈ I := fun r ↦ by
      have heq : (a * x) * r * b = (a * (x * r)) • b := by
        simp only [smul_eq_mul, mul_assoc]
      rw [heq]
      exact hab (x * r)
    exact (h (a * x) b hax).resolve_right hb

/-- Every two-sided prime submodule is two-sided semiprime. -/
theorem IsTwoSidedPrime.isTwoSidedSemiprime {P : Submodule R M} (hP : IsTwoSidedPrime P) :
    IsTwoSidedSemiprime P := by
  intro m hm
  by_cases hmP : m ∈ P
  · exact hmP
  · have hle : twoSidedColon P m ≤ P.colon Set.univ := fun r hr ↦
      (hP.2 (mem_twoSidedColon_iff.mp hr)).resolve_left hmP
    have hsmul : (P.colon Set.univ) • (⊤ : Submodule R M) ≤ P :=
      smul_le.mpr fun r hr x _ ↦ mem_colon_univ_iff.mp hr x
    exact hsmul (smul_mono_left hle hm)

/-- A submodule $N \le M$ over a (not necessarily commutative) ring $R$ is *Dauns-semiprime* (the
semiprime condition studied by Dauns and Saraç) if $N \neq \top$ and $r R r m \subseteq N$ implies
$r \cdot m \in N$. -/
def IsDaunsSemiprime (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃m : M⦄, (∀ s : R, (r * s * r) • m ∈ N) → r • m ∈ N

/-- Definitional unfolding of `IsDaunsSemiprime`. -/
theorem isDaunsSemiprime_def (N : Submodule R M) :
    IsDaunsSemiprime N =
      (N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃m : M⦄, (∀ s : R, (r * s * r) • m ∈ N) → r • m ∈ N) := by
  rfl

/-- Characterization of `IsDaunsSemiprime`. -/
@[grind =]
theorem isDaunsSemiprime_iff {N : Submodule R M} :
    IsDaunsSemiprime N ↔
      N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃m : M⦄, (∀ s : R, (r * s * r) • m ∈ N) → r • m ∈ N := by
  rfl

/-- A Dauns-semiprime submodule is proper. -/
theorem IsDaunsSemiprime.ne_top {N : Submodule R M} (hN : IsDaunsSemiprime N) : N ≠ ⊤ :=
  hN.1

/-- Every proper two-sided semiprime submodule satisfies Dauns/Saraç's semiprime condition. -/
theorem IsTwoSidedSemiprime.isDaunsSemiprime {N : Submodule R M} (hN : IsTwoSidedSemiprime N)
    (hne : N ≠ ⊤) : IsDaunsSemiprime N := by
  refine ⟨hne, fun {r m} hr ↦ hN (r • m) ?_⟩
  refine smul_mem_smul (mem_twoSidedColon_iff.mpr fun s ↦ ?_) mem_top
  rw [← mul_smul]
  exact hr s

/-- For a proper left ideal $I \neq \top$ of a unital ring $R$, two-sided semiprimality and
Dauns/Saraç semiprimality coincide. -/
theorem isTwoSidedSemiprime_ideal_iff_isDaunsSemiprime {I : Ideal R} (hI : I ≠ ⊤) :
    IsTwoSidedSemiprime (I : Submodule R R) ↔ IsDaunsSemiprime (I : Submodule R R) := by
  refine ⟨fun h ↦ h.isDaunsSemiprime hI, fun h ↦ isTwoSidedSemiprime_ideal_iff.mpr fun a ha ↦ ?_⟩
  have ha1 : a • (1 : R) ∈ I := h.2 (m := (1 : R)) fun s ↦ by
    simpa only [smul_eq_mul, mul_one] using ha s
  simpa only [smul_eq_mul, mul_one] using ha1

end PrimeAndDaunsRing

section PrimeAndDaunsCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring $R$, `IsTwoSidedPrime` coincides with `Submodule.IsPrime`. -/
theorem isTwoSidedPrime_iff_isPrime {P : Submodule R M} :
    IsTwoSidedPrime P ↔ P.IsPrime := by
  rw [isTwoSidedPrime_iff, Submodule.isPrime_iff]
  refine and_congr_right fun _ ↦
    forall₂_congr fun r m ↦ imp_congr_left ⟨fun h ↦ ?_, fun h s ↦ ?_⟩
  · simpa only [mul_one] using h 1
  · rw [mul_comm, mul_smul]
    exact P.smul_mem s h

/-- Over a commutative ring $R$, `IsDaunsSemiprime` coincides with `Submodule.IsSemiprime`. -/
theorem isDaunsSemiprime_iff_isSemiprime {N : Submodule R M} :
    IsDaunsSemiprime N ↔ N.IsSemiprime := by
  rw [isDaunsSemiprime_iff, Submodule.isSemiprime_iff]
  refine and_congr_right fun _ ↦
    forall₂_congr fun r m ↦ imp_congr_left ⟨fun h ↦ ?_, fun h s ↦ ?_⟩
  · simpa only [sq, mul_one] using h 1
  · have heq : r * s * r = s * r ^ 2 := by ring
    rw [heq, mul_smul]
    exact N.smul_mem s h

end PrimeAndDaunsCommRing

/-! ### 4. Two-by-two matrix witness against the naive elementwise colon ideal -/

section MatrixFieldWitness

variable (k : Type*) [Field k]

/-- In $M_2(k)$ over a field $k$, $(A B A = 0 \text{ for all } B) \implies A = 0$. -/
theorem forall_mul_mul_eq_zero_matrix_two (A : Matrix (Fin 2) (Fin 2) k)
    (h : ∀ B : Matrix (Fin 2) (Fin 2) k, A * B * A = 0) : A = 0 := by
  ext i j
  have hij : (A * Matrix.single j i (1 : k) * A) i j = 0 := congr($(h (Matrix.single j i 1)) i j)
  have hsq : A i j * A i j = 0 := by
    fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using hij
  simpa only [Matrix.zero_apply] using mul_self_eq_zero.mp hsq

/-- For a field $k$, the zero submodule $\bot$ of $M_2(k)$ over itself is two-sided semiprime. -/
theorem isTwoSidedSemiprime_bot_matrix_two :
    IsTwoSidedSemiprime
      (⊥ : Submodule (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)) := by
  rw [isTwoSidedSemiprime_ideal_iff]
  intro A hA
  exact forall_mul_mul_eq_zero_matrix_two k A fun B ↦ (mem_bot _).mp (hA B)

/-- The elementary matrix $E_{12} := \mathrm{single}\,0\,1\,1 \in M_2(k)$ over a field $k$ is
nonzero. -/
theorem single_zero_one_ne_zero :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k)) ≠ 0 := by
  intro h
  have h01 : (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k)) 0 1 = 0 := congr($h 0 1)
  simp at h01

/-- In $M_2(k)$ over a field $k$, the nonzero nilpotent matrix $E_{12} = \mathrm{single}\,0\,1\,1$
belongs to $((0 : \{E_{12}\}) \cdot M_2(k))$, demonstrating that replacing $\langle N : m \rangle$
by the elementwise colon $(N : m)$ is strictly too strong on noncommutative rings. -/
theorem single_zero_one_mem_colon_singleton_smul_top :
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) ∈
      ((⊥ : Submodule (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)).colon
        {Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k)}) •
        (⊤ : Submodule (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)) := by
  have hsq :
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) *
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) = 0 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hcol :
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) ∈
        (⊥ : Submodule (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)).colon
          {Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k)} := by
    rw [mem_colon_singleton, smul_eq_mul, mem_bot]
    exact hsq
  have hmem :
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) • (1 : Matrix (Fin 2) (Fin 2) k) ∈
        ((⊥ : Submodule (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)).colon
          {Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k)}) •
          (⊤ : Submodule (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)) :=
    smul_mem_smul hcol mem_top
  simpa only [smul_eq_mul, mul_one] using hmem

/-- The naive elementwise colon condition $m \in (0 :_R \{m\}) R \implies m \in 0$ fails on
$R = M_2(k)$ over any field $k$, even though $\bot \le M_2(k)$ is two-sided semiprime. -/
theorem not_elementwise_colon_semiprime_bot_matrix_two :
    ¬ ∀ m : Matrix (Fin 2) (Fin 2) k,
      m ∈ ((⊥ : Submodule (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)).colon {m}) •
        (⊤ : Submodule (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)) →
      m ∈ (⊥ : Submodule (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)) := by
  intro h
  exact single_zero_one_ne_zero k ((mem_bot _).mp
    (h (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k))
      (single_zero_one_mem_colon_singleton_smul_top k)))

end MatrixFieldWitness

end Papers.arxiv_2610_15869
