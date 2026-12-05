module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Nowak-Kępczyk, "Long-Lived
   Carpet-Like Transients in Time-Dependent Modular Discrete Laplacian Dynamics",
   arXiv:2609.20416, https://arxiv.org/abs/2609.20416v1, DOI:
   https://doi.org/10.1016/j.chaos.2026.119230. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic

/-!
# Core Modular Discrete Laplacian Dynamics and Schedules

This module formalizes the foundational lattice configurations, neighborhood masks, discrete mask
Laplacians, modular reduction representatives, time-dependent modular evolution, schedule classes,
canonical seed families, and recurrence predicates for modular discrete Laplacian dynamics on
$\mathbb{Z}^2$.

## Main declarations

- **Configurations, Masks, and Discrete Laplacian**: `configFigure`, `IsMask`, `maskNeighborhood`,
  `maskLaplacian`, `IsBinaryConfig`, `maskLaplacian_eq_sum_sub_degree`,
  `maskLaplacian_mem_Icc_of_isBinaryConfig`.
- **Modular Representative and Time-Dependent Evolution**: `modRep`, `modularStep`, `evolve`,
  `zmod_cast_modRep`, `modRep_modRep_of_dvd`, `support_modularStep_subset`,
  `finite_support_evolve`, `evolve_add`.
- **Modulus Schedules**: `IsModulusSchedule`, `periodicSchedule`, `IsPeriodicSchedule`,
  `constSchedule`, `singleInsertSchedule`, `not_isPeriodicSchedule_singleInsertSchedule`,
  `periodicInsertSchedule`, `period_dvd_of_periodicInsertSchedule`,
  `periodicInsertSchedule_insertion_step`, `periodicInsertSchedule_binary_between`.
- **Concrete Masks, Seed Size Classes, Canonical Seeds, and Recurrence**: `vonNeumannMask`,
  `diagNeumannMask`, `mooreMask`, `ContainedInSquare`, `IsSmallSeed`, `IsMediumSeed`,
  `IsLargeSeed`, `indicatorSeed`, `pointSeed`, `mooreSeed`, `square2Seed`, `HasExactRecurrence`,
  `HasTranslatedRecurrence`, `ConfigsCoincide`.

## Source correspondence

- Section 2.1:
  `IsMask`, `maskNeighborhood`, `maskLaplacian`, `modRep`, `modularStep`, `evolve`.
- Section 2.2: `IsModulusSchedule`, `periodicSchedule`, `IsPeriodicSchedule`, `constSchedule`,
  `singleInsertSchedule`, `not_isPeriodicSchedule_singleInsertSchedule`, `periodicInsertSchedule`,
  `period_dvd_of_periodicInsertSchedule`, `periodicInsertSchedule_insertion_step`,
  `periodicInsertSchedule_binary_between`.
- Section 2.3: `configFigure`, `vonNeumannMask`, `diagNeumannMask`, `mooreMask`,
  `ContainedInSquare`, `IsSmallSeed`, `IsMediumSeed`, `IsLargeSeed`, `indicatorSeed`, `pointSeed`,
  `mooreSeed`, `square2Seed`.
- Section 2.4: `HasExactRecurrence`, `HasTranslatedRecurrence`, `ConfigsCoincide`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace ModularLaplacian

/-! ### Configurations, Support, and Neighborhood Masks -/

/-- The geometric figure associated with a lattice configuration $u : \mathbb{Z}^2 \to \mathbb{N}$,
defined as its support $\{p \in \mathbb{Z}^2 : u(p) \neq 0\}$. -/
def configFigure (u : ℤ × ℤ → ℕ) : Set (ℤ × ℤ) :=
  Function.support u

theorem configFigure_def (u : ℤ × ℤ → ℕ) : configFigure u = Function.support u :=
  rfl

@[simp, grind =]
theorem configFigure_eq_support (u : ℤ × ℤ → ℕ) : configFigure u = Function.support u :=
  rfl

/-- A finite subset $M \subseteq \mathbb{Z}^2$ is a neighborhood mask when it excludes the central
origin $(0, 0)$. -/
def IsMask (M : Finset (ℤ × ℤ)) : Prop :=
  (0, 0) ∉ M

theorem isMask_def (M : Finset (ℤ × ℤ)) : IsMask M ↔ (0, 0) ∉ M :=
  Iff.rfl

@[simp, grind =]
theorem isMask_iff {M : Finset (ℤ × ℤ)} : IsMask M ↔ (0, 0) ∉ M :=
  Iff.rfl

/-- The translated neighborhood $N_M(p) = \{p + v : v \in M\}$ of a site $p \in \mathbb{Z}^2$
determined by a finite mask $M$. -/
def maskNeighborhood (M : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  M.image (fun v ↦ p + v)

theorem maskNeighborhood_def (M : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    maskNeighborhood M p = M.image (fun v ↦ p + v) :=
  rfl

/-- Existence characterization of membership in the translated neighborhood $N_M(p)$. -/
theorem mem_maskNeighborhood_iff_exists {M : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} :
    q ∈ maskNeighborhood M p ↔ ∃ v ∈ M, p + v = q := by
  simp [maskNeighborhood_def]

@[simp, grind =]
theorem mem_maskNeighborhood_iff {M : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} :
    q ∈ maskNeighborhood M p ↔ q - p ∈ M := by
  rw [mem_maskNeighborhood_iff_exists]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro h
    exact ⟨q - p, h, add_sub_cancel p q⟩

@[simp, grind =]
theorem card_maskNeighborhood (M : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    (maskNeighborhood M p).card = M.card :=
  Finset.card_image_of_injective M (add_right_injective p)

/-- A lattice site $p$ is excluded from its own translated neighborhood $N_M(p)$ if and only if $M$
is a neighborhood mask. -/
theorem self_notMem_maskNeighborhood_iff {M : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∉ maskNeighborhood M p ↔ IsMask M := by
  rw [mem_maskNeighborhood_iff, sub_self, isMask_iff]
  rfl

/-- The discrete integer mask Laplacian $(L_M u)(p) = \sum_{q \in N_M(p)} (u(q) - u(p))$ at a
lattice site $p \in \mathbb{Z}^2$. -/
def maskLaplacian (M : Finset (ℤ × ℤ)) (u : ℤ × ℤ → ℕ) (p : ℤ × ℤ) : ℤ :=
  ∑ q ∈ maskNeighborhood M p, ((u q : ℤ) - (u p : ℤ))

theorem maskLaplacian_def (M : Finset (ℤ × ℤ)) (u : ℤ × ℤ → ℕ) (p : ℤ × ℤ) :
    maskLaplacian M u p = ∑ q ∈ maskNeighborhood M p, ((u q : ℤ) - (u p : ℤ)) :=
  rfl

/-- Decomposition of the discrete mask Laplacian into the neighbor sum minus $d_M u(p)$, where
$d_M = |M|$. -/
theorem maskLaplacian_eq_sum_sub_degree (M : Finset (ℤ × ℤ)) (u : ℤ × ℤ → ℕ) (p : ℤ × ℤ) :
    maskLaplacian M u p =
      (∑ q ∈ maskNeighborhood M p, (u q : ℤ)) - (M.card : ℤ) * (u p : ℤ) := by
  rw [maskLaplacian_def, Finset.sum_sub_distrib, Finset.sum_const, card_maskNeighborhood,
    nsmul_eq_mul]

/-- Representation of the discrete mask Laplacian by summing over mask offsets $v \in M$. -/
theorem maskLaplacian_eq_sum_mask_sub_degree (M : Finset (ℤ × ℤ)) (u : ℤ × ℤ → ℕ) (p : ℤ × ℤ) :
    maskLaplacian M u p = (∑ v ∈ M, (u (p + v) : ℤ)) - (M.card : ℤ) * (u p : ℤ) := by
  rw [maskLaplacian_eq_sum_sub_degree, maskNeighborhood_def,
    Finset.sum_image (fun _ _ _ _ h ↦ add_right_injective p h)]

@[simp, grind =]
theorem maskLaplacian_zero (M : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    maskLaplacian M 0 p = 0 := by
  simp [maskLaplacian_def]

/-- The mask Laplacian vanishes at $p$ whenever $u$ vanishes at $p$ and at every neighbor $p + v$
for $v \in M$. -/
theorem maskLaplacian_eq_zero_of_outside {M : Finset (ℤ × ℤ)} {u : ℤ × ℤ → ℕ} {p : ℤ × ℤ}
    (hp : u p = 0) (hN : ∀ v ∈ M, u (p + v) = 0) :
    maskLaplacian M u p = 0 := by
  rw [maskLaplacian_eq_sum_mask_sub_degree, hp]
  have hsum : ∑ v ∈ M, (u (p + v) : ℤ) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by simp [hN v hv]
  simp [hsum]

/-- A lattice configuration $u : \mathbb{Z}^2 \to \mathbb{N}$ is binary if every site takes value at
most $1$. -/
def IsBinaryConfig (u : ℤ × ℤ → ℕ) : Prop :=
  ∀ p, u p ≤ 1

theorem isBinaryConfig_def (u : ℤ × ℤ → ℕ) : IsBinaryConfig u ↔ ∀ p, u p ≤ 1 :=
  Iff.rfl

/-- A configuration is binary if and only if every site takes value $0$ or $1$. -/
theorem isBinaryConfig_iff_mem {u : ℤ × ℤ → ℕ} :
    IsBinaryConfig u ↔ ∀ p, u p = 0 ∨ u p = 1 := by
  rw [isBinaryConfig_def]
  exact forall_congr' fun p ↦ by omega

@[simp]
theorem isBinaryConfig_zero : IsBinaryConfig 0 :=
  fun _ ↦ Nat.zero_le 1

/-- For any binary configuration $u$ and finite mask $M$, the integer Laplacian $(L_M u)(p)$ lies in
the symmetric interval $[-|M|, |M|]$. -/
theorem maskLaplacian_mem_Icc_of_isBinaryConfig {M : Finset (ℤ × ℤ)} {u : ℤ × ℤ → ℕ}
    (hu : IsBinaryConfig u) (p : ℤ × ℤ) :
    maskLaplacian M u p ∈ Set.Icc (-(M.card : ℤ)) (M.card : ℤ) := by
  rw [maskLaplacian_eq_sum_mask_sub_degree]
  have hsum_nonneg : (0 : ℤ) ≤ ∑ v ∈ M, (u (p + v) : ℤ) :=
    Finset.sum_nonneg fun v _ ↦ Nat.cast_nonneg _
  have hsum_le : ∑ v ∈ M, (u (p + v) : ℤ) ≤ (M.card : ℤ) := by
    calc
      ∑ v ∈ M, (u (p + v) : ℤ) ≤ ∑ _v ∈ M, (1 : ℤ) :=
        Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hu (p + v)
      _ = (M.card : ℤ) := by simp
  have hup_le : (u p : ℤ) ≤ 1 := by exact_mod_cast hu p
  have hup_nonneg : (0 : ℤ) ≤ (u p : ℤ) := Nat.cast_nonneg _
  have hdeg_nonneg : (0 : ℤ) ≤ (M.card : ℤ) := Nat.cast_nonneg _
  have hmul_nonneg : (0 : ℤ) ≤ (M.card : ℤ) * (u p : ℤ) := mul_nonneg hdeg_nonneg hup_nonneg
  have hmul_le : (M.card : ℤ) * (u p : ℤ) ≤ (M.card : ℤ) := by
    simpa using mul_le_mul_of_nonneg_left hup_le hdeg_nonneg
  exact ⟨by omega, by omega⟩

/-- For any binary configuration $u$ and finite mask $M$, $|(L_M u)(p)| \le |M|$. -/
theorem abs_maskLaplacian_le_card_of_isBinaryConfig {M : Finset (ℤ × ℤ)} {u : ℤ × ℤ → ℕ}
    (hu : IsBinaryConfig u) (p : ℤ × ℤ) :
    |maskLaplacian M u p| ≤ (M.card : ℤ) :=
  abs_le.mpr (maskLaplacian_mem_Icc_of_isBinaryConfig hu p)

/-! ### Standard Modular Representative and Time-Dependent Evolution -/

/-- The standard nonnegative modular representative $[x]_k \in \{0, \ldots, k - 1\}$ of an integer
$x \in \mathbb{Z}$ modulo $k$. -/
def modRep (x : ℤ) (k : ℕ) : ℕ :=
  (x % (k : ℤ)).toNat

theorem modRep_def (x : ℤ) (k : ℕ) : modRep x k = (x % (k : ℤ)).toNat :=
  rfl

@[simp, grind =]
theorem modRep_zero (k : ℕ) : modRep 0 k = 0 := by
  simp [modRep_def]

/-- For every positive modulus $k > 0$, the modular representative $[x]_k$ is strictly less than
$k$. -/
theorem modRep_lt (x : ℤ) {k : ℕ} (hk : 0 < k) : modRep x k < k := by
  rw [modRep_def]
  have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hnonneg : 0 ≤ x % (k : ℤ) := Int.emod_nonneg x hk'.ne'
  have hlt : x % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos x hk'
  omega

/-- Casting $[x]_k$ back to $\mathbb{Z}$ recovers the Euclidean remainder $x \bmod k$ whenever
$k > 0$. -/
theorem intCast_modRep_eq_emod (x : ℤ) {k : ℕ} (hk : 0 < k) :
    (modRep x k : ℤ) = x % (k : ℤ) := by
  rw [modRep_def]
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  exact Int.toNat_of_nonneg (Int.emod_nonneg x hk')

/-- For $k > 0$, the integer cast of $[x]_k$ is congruent to $x$ modulo $k$. -/
theorem intCast_modRep_modEq (x : ℤ) {k : ℕ} (hk : 0 < k) :
    (modRep x k : ℤ) ≡ x [ZMOD (k : ℤ)] := by
  rw [intCast_modRep_eq_emod x hk]
  exact Int.mod_modEq x (k : ℤ)

/-- Uniqueness characterization of $[x]_k$ as the unique natural number $r < k$ congruent to $x$
modulo $k$. -/
theorem eq_modRep_iff {x : ℤ} {k r : ℕ} (hk : 0 < k) :
    r = modRep x k ↔ r < k ∧ (r : ℤ) ≡ x [ZMOD (k : ℤ)] := by
  constructor
  · rintro rfl
    exact ⟨modRep_lt x hk, intCast_modRep_modEq x hk⟩
  · rintro ⟨hrk, hmod⟩
    have hr_emod : (r : ℤ) % (k : ℤ) = (r : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hrk)
    have heq : (r : ℤ) = (modRep x k : ℤ) := by
      rw [intCast_modRep_eq_emod x hk, ← hmod.eq, hr_emod]
    exact_mod_cast heq

@[simp]
theorem modRep_natCast_of_lt {n k : ℕ} (h : n < k) : modRep (n : ℤ) k = n := by
  symm
  exact (eq_modRep_iff (Nat.zero_lt_of_lt h)).mpr ⟨h, Int.ModEq.refl _⟩

/-- When $0 \le x < k$, the modular representative $[x]_k$ equals $x$. -/
theorem modRep_of_nonneg_of_lt {x : ℤ} {k : ℕ} (hx0 : 0 ≤ x) (hxk : x < (k : ℤ)) :
    (modRep x k : ℤ) = x := by
  have hk : 0 < k := by omega
  rw [intCast_modRep_eq_emod x hk, Int.emod_eq_of_lt hx0 hxk]

/-- When $-k \le x < 0$, the modular representative $[x]_k$ equals $k + x$. -/
theorem modRep_of_neg_of_neg_le {x : ℤ} {k : ℕ} (hxk : -(k : ℤ) ≤ x) (hx0 : x < 0) :
    (modRep x k : ℤ) = (k : ℤ) + x := by
  have hk : 0 < k := by omega
  rw [intCast_modRep_eq_emod x hk]
  have hadd : (k : ℤ) + x = x + (k : ℤ) := add_comm _ _
  have hmod : (x + (k : ℤ)) % (k : ℤ) = x % (k : ℤ) := Int.add_emod_right x (k : ℤ)
  rw [← hmod, ← hadd]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Casting $[x]_k$ into $\mathrm{ZMod}\;k$ agrees with the canonical projection of $x$. -/
theorem zmod_cast_modRep (x : ℤ) (k : ℕ) [NeZero k] :
    ((modRep x k : ℕ) : ZMod k) = (x : ZMod k) := by
  have hk : 0 < k := NeZero.pos k
  have hcast : ((modRep x k : ℕ) : ZMod k) = ((modRep x k : ℤ) : ZMod k) :=
    (Int.cast_natCast (modRep x k)).symm
  rw [hcast, ZMod.intCast_eq_intCast_iff]
  exact intCast_modRep_modEq x hk

/-- For nonzero $k$, $[x]_k$ equals the canonical representative value in $\mathrm{ZMod}\;k$. -/
theorem modRep_eq_zmod_val (x : ℤ) (k : ℕ) [NeZero k] :
    modRep x k = (x : ZMod k).val := by
  have hk : 0 < k := NeZero.pos k
  rw [← zmod_cast_modRep x k, ZMod.val_natCast_of_lt (modRep_lt x hk)]

/-- Tower compatibility of modular representatives: reducing modulo $k$ and then modulo a divisor
$d \mid k$ agrees with reducing directly modulo $d$. -/
theorem modRep_modRep_of_dvd (x : ℤ) {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d ∣ k) :
    modRep (modRep x k : ℤ) d = modRep x d := by
  apply (eq_modRep_iff hd).mpr
  refine ⟨modRep_lt _ hd, ?_⟩
  have h1 : (modRep (modRep x k : ℤ) d : ℤ) ≡ (modRep x k : ℤ) [ZMOD (d : ℤ)] :=
    intCast_modRep_modEq _ hd
  have h2 : (modRep x k : ℤ) ≡ x [ZMOD (d : ℤ)] :=
    (intCast_modRep_modEq x hk).of_dvd (Int.natCast_dvd_natCast.mpr hdk)
  exact h1.trans h2

/-- Natural-number remainder compatibility of $[x]_k$ under a positive divisor $d \mid k$. -/
theorem modRep_mod_of_dvd (x : ℤ) {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d ∣ k) :
    modRep x k % d = modRep x d := by
  rw [← modRep_modRep_of_dvd x hd hk hdk]
  apply (eq_modRep_iff hd).mpr
  refine ⟨Nat.mod_lt _ hd, ?_⟩
  rw [Int.natCast_emod]
  exact Int.mod_modEq (modRep x k : ℤ) (d : ℤ)

/-- One modular discrete Laplacian update $u \mapsto [(L_M u)]_k$ with mask $M$ and modulus $k$. -/
def modularStep (M : Finset (ℤ × ℤ)) (k : ℕ) (u : ℤ × ℤ → ℕ) (p : ℤ × ℤ) : ℕ :=
  modRep (maskLaplacian M u p) k

theorem modularStep_def (M : Finset (ℤ × ℤ)) (k : ℕ) (u : ℤ × ℤ → ℕ) :
    modularStep M k u = fun p ↦ modRep (maskLaplacian M u p) k :=
  rfl

@[simp, grind =]
theorem modularStep_apply (M : Finset (ℤ × ℤ)) (k : ℕ) (u : ℤ × ℤ → ℕ) (p : ℤ × ℤ) :
    modularStep M k u p = modRep (maskLaplacian M u p) k :=
  rfl

@[simp]
theorem modularStep_zero (M : Finset (ℤ × ℤ)) (k : ℕ) :
    modularStep M k 0 = 0 := by
  ext p
  simp

/-- Every value of a modular step modulo $k > 0$ lies strictly below $k$. -/
theorem modularStep_lt {M : Finset (ℤ × ℤ)} {k : ℕ} (hk : 0 < k) (u : ℤ × ℤ → ℕ) (p : ℤ × ℤ) :
    modularStep M k u p < k :=
  modRep_lt (maskLaplacian M u p) hk

/-- Any modular update with modulus $2$ produces a binary configuration. -/
theorem isBinaryConfig_modularStep_two (M : Finset (ℤ × ℤ)) (u : ℤ × ℤ → ℕ) :
    IsBinaryConfig (modularStep M 2 u) := by
  intro p
  have hlt : modularStep M 2 u p < 2 := modularStep_lt (by decide) u p
  omega

/-- The support after one modular step is contained in $\mathrm{supp}(u) + ((-M) \cup \{0\})$. -/
theorem support_modularStep_subset (M : Finset (ℤ × ℤ)) (k : ℕ) (u : ℤ × ℤ → ℕ) :
    Function.support (modularStep M k u) ⊆
      Function.support u + (-(M : Set (ℤ × ℤ)) ∪ {0}) := by
  intro p hp
  rw [Function.mem_support, modularStep_apply] at hp
  by_cases hup : u p = 0
  · have hexists : ∃ v ∈ M, u (p + v) ≠ 0 := by
      by_contra! hall
      exact hp (by rw [maskLaplacian_eq_zero_of_outside hup hall, modRep_zero])
    rcases hexists with ⟨v, hvM, hvne⟩
    have hpv : p + v ∈ Function.support u := hvne
    have hnegv : -v ∈ -(M : Set (ℤ × ℤ)) ∪ {0} :=
      Or.inl (Set.neg_mem_neg.mpr (Finset.mem_coe.mpr hvM))
    simpa using Set.add_mem_add hpv hnegv
  · have hp_supp : p ∈ Function.support u := hup
    have hzero : (0 : ℤ × ℤ) ∈ -(M : Set (ℤ × ℤ)) ∪ {0} := Or.inr rfl
    simpa using Set.add_mem_add hp_supp hzero

/-- Modular Laplacian updates preserve finiteness of configuration support. -/
theorem finite_support_modularStep (M : Finset (ℤ × ℤ)) (k : ℕ) {u : ℤ × ℤ → ℕ}
    (hu : (Function.support u).Finite) :
    (Function.support (modularStep M k u)).Finite := by
  have hmask : (-(M : Set (ℤ × ℤ)) ∪ {0}).Finite :=
    M.finite_toSet.neg.union (Set.finite_singleton 0)
  exact (hu.add hmask).subset (support_modularStep_subset M k u)

/-- Time-dependent modular discrete Laplacian evolution $u_t$ from initial seed $u_0$ under mask $M$
and modulus schedule $k : \mathbb{N} \to \mathbb{N}$, where step $t \ge 1$ uses modulus $k_t$. -/
def evolve (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) : ℕ → (ℤ × ℤ → ℕ)
  | 0 => u₀
  | t + 1 => modularStep M (k (t + 1)) (evolve M k u₀ t)

@[simp, grind =]
theorem evolve_zero (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) :
    evolve M k u₀ 0 = u₀ :=
  rfl

@[simp, grind =]
theorem evolve_succ (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) (t : ℕ) :
    evolve M k u₀ (t + 1) = modularStep M (k (t + 1)) (evolve M k u₀ t) :=
  rfl

/-- Pointwise recurrence equation $u_t(p) = [(L_M u_{t - 1})(p)]_{k_t}$ for positive iteration times
$t \ge 1$. -/
theorem evolve_pos_apply {M : Finset (ℤ × ℤ)} {k : ℕ → ℕ} {u₀ : ℤ × ℤ → ℕ} {t : ℕ}
    (ht : 1 ≤ t) (p : ℤ × ℤ) :
    evolve M k u₀ t p = modRep (maskLaplacian M (evolve M k u₀ (t - 1)) p) (k t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp

/-- The configuration at time $t$ depends only on the schedule values $k_1, \ldots, k_t$. -/
theorem evolve_congr_schedule {M : Finset (ℤ × ℤ)} {k₁ k₂ : ℕ → ℕ} {u₀ : ℤ × ℤ → ℕ} {t : ℕ}
    (h : ∀ s, 1 ≤ s → s ≤ t → k₁ s = k₂ s) :
    evolve M k₁ u₀ t = evolve M k₂ u₀ t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    have ih' : evolve M k₁ u₀ n = evolve M k₂ u₀ n :=
      ih fun s hs1 hsn ↦ h s hs1 (Nat.le_succ_of_le hsn)
    rw [evolve_succ, evolve_succ, ih', h (n + 1) (by omega) (le_refl _)]

/-- At any positive step $t \ge 1$ with positive modulus $k_t > 0$, all residue values of $u_t$ lie
strictly below $k_t$. -/
theorem evolve_lt {M : Finset (ℤ × ℤ)} {k : ℕ → ℕ} {u₀ : ℤ × ℤ → ℕ} {t : ℕ}
    (ht : 1 ≤ t) (hk : 0 < k t) (p : ℤ × ℤ) :
    evolve M k u₀ t p < k t := by
  rw [evolve_pos_apply ht]
  exact modRep_lt _ hk

/-- Whenever $k_t = 2$ at a positive time $t \ge 1$, the evolved configuration $u_t$ is binary. -/
theorem isBinaryConfig_evolve_of_eq_two {M : Finset (ℤ × ℤ)} {k : ℕ → ℕ} {u₀ : ℤ × ℤ → ℕ} {t : ℕ}
    (ht : 1 ≤ t) (hk : k t = 2) :
    IsBinaryConfig (evolve M k u₀ t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [evolve_succ, hk]
  exact isBinaryConfig_modularStep_two M _

/-- Time-dependent modular evolution preserves finite support at all iterations $t \ge 0$. -/
theorem finite_support_evolve (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) {u₀ : ℤ × ℤ → ℕ}
    (hu₀ : (Function.support u₀).Finite) (t : ℕ) :
    (Function.support (evolve M k u₀ t)).Finite := by
  induction t with
  | zero => exact hu₀
  | succ n ih => exact finite_support_modularStep M (k (n + 1)) ih

/-- Semigroup-like composition law for time-dependent modular evolution under time shifts of the
modulus schedule. -/
theorem evolve_add (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) (s r : ℕ) :
    evolve M k u₀ (s + r) = evolve M (fun t ↦ k (s + t)) (evolve M k u₀ s) r := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, evolve_succ, evolve_succ, ih, Nat.add_assoc]

/-! ### Modular Schedules -/

/-- A sequence $k : \mathbb{N} \to \mathbb{N}$ is a valid modulus schedule when $k_t \ge 2$ for
every step $t \ge 1$. -/
def IsModulusSchedule (k : ℕ → ℕ) : Prop :=
  ∀ t ≥ 1, 2 ≤ k t

theorem isModulusSchedule_def (k : ℕ → ℕ) : IsModulusSchedule k ↔ ∀ t ≥ 1, 2 ≤ k t :=
  Iff.rfl

@[simp, grind =]
theorem isModulusSchedule_iff {k : ℕ → ℕ} : IsModulusSchedule k ↔ ∀ t ≥ 1, 2 ≤ k t :=
  Iff.rfl

/-- Periodic modulus schedule $[b_1, \ldots, b_P]^\infty$ generated by repeating a finite block $B$,
indexed from $t = 1$ via $b_{1 + ((t - 1) \bmod P)}$. -/
def periodicSchedule (B : List ℕ) (t : ℕ) : ℕ :=
  B.getD ((t - 1) % B.length) 0

theorem periodicSchedule_def (B : List ℕ) (t : ℕ) :
    periodicSchedule B t = B.getD ((t - 1) % B.length) 0 :=
  rfl

/-- Indexing formula for `periodicSchedule B t` when the generating block $B$ is nonempty. -/
theorem periodicSchedule_getElem {B : List ℕ} (hB : B ≠ []) {t : ℕ} :
    periodicSchedule B t =
      B[(t - 1) % B.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hB)) := by
  rw [periodicSchedule_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hB)), Option.getD_some]

/-- Shifting time by the block length $|B|$ leaves `periodicSchedule B` invariant for $t \ge 1$. -/
theorem periodicSchedule_add_length {B : List ℕ} {t : ℕ} (ht : 1 ≤ t) :
    periodicSchedule B (t + B.length) = periodicSchedule B t := by
  by_cases hB : B = []
  · subst hB
    simp
  · rw [periodicSchedule_getElem hB, periodicSchedule_getElem hB]
    have hidx : (t + B.length - 1) % B.length = (t - 1) % B.length := by
      have hsub : t + B.length - 1 = t - 1 + B.length := by omega
      rw [hsub, Nat.add_mod_right]
    simp [hidx]

/-- A schedule $k : \mathbb{N} \to \mathbb{N}$ is periodic on $t \ge 1$ if it admits a positive
period $P > 0$ such that $k_{t + P} = k_t$ for all $t \ge 1$. -/
def IsPeriodicSchedule (k : ℕ → ℕ) : Prop :=
  ∃ P > 0, ∀ t ≥ 1, k (t + P) = k t

theorem isPeriodicSchedule_def (k : ℕ → ℕ) :
    IsPeriodicSchedule k ↔ ∃ P > 0, ∀ t ≥ 1, k (t + P) = k t :=
  Iff.rfl

/-- Every schedule generated by repeating a nonempty finite block $B$ is periodic. -/
theorem isPeriodicSchedule_periodicSchedule {B : List ℕ} (hB : B ≠ []) :
    IsPeriodicSchedule (periodicSchedule B) :=
  ⟨B.length, List.length_pos_iff.mpr hB, fun _ ht ↦ periodicSchedule_add_length ht⟩

private lemma periodic_shift_mul {k : ℕ → ℕ} {P : ℕ}
    (hper : ∀ t ≥ 1, k (t + P) = k t) {t : ℕ} (ht : 1 ≤ t) (q : ℕ) :
    k (t + P * q) = k t := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hper (t + P * n) (by omega), ih]

/-- A schedule is periodic on $t \ge 1$ if and only if it agrees on $t \ge 1$ with the repetition of
some nonempty finite block $B$. -/
theorem isPeriodicSchedule_iff_exists_block {k : ℕ → ℕ} :
    IsPeriodicSchedule k ↔ ∃ B : List ℕ, B ≠ [] ∧ ∀ t ≥ 1, k t = periodicSchedule B t := by
  constructor
  · rintro ⟨P, hP, hper⟩
    let B : List ℕ := (List.range P).map (fun i ↦ k (i + 1))
    have hlen : B.length = P := by simp [B]
    have hB : B ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨B, hB, fun t ht ↦ ?_⟩
    rw [periodicSchedule_getElem hB]
    simp only [B, hlen, List.getElem_map, List.getElem_range]
    have hdiv : (t - 1) % P + P * ((t - 1) / P) = t - 1 := Nat.mod_add_div (t - 1) P
    have ht_eq : t = ((t - 1) % P + 1) + P * ((t - 1) / P) := by omega
    conv_lhs => rw [ht_eq]
    exact periodic_shift_mul hper (by omega) ((t - 1) / P)
  · rintro ⟨B, hB, hk⟩
    refine ⟨B.length, List.length_pos_iff.mpr hB, fun t ht ↦ ?_⟩
    rw [hk (t + B.length) (by omega), hk t ht, periodicSchedule_add_length ht]

/-- Constant modulus schedule $[m]^\infty = (m, m, m, \ldots)$. -/
def constSchedule (m : ℕ) : ℕ → ℕ :=
  fun _ ↦ m

theorem constSchedule_def (m : ℕ) : constSchedule m = fun _ ↦ m :=
  rfl

@[simp, grind =]
theorem constSchedule_apply (m t : ℕ) : constSchedule m t = m :=
  rfl

@[simp]
theorem periodicSchedule_singleton (m t : ℕ) :
    periodicSchedule [m] t = constSchedule m t := by
  rw [periodicSchedule_getElem (List.cons_ne_nil m [])]
  simp

/-- Every constant modulus schedule is periodic. -/
theorem isPeriodicSchedule_constSchedule (m : ℕ) : IsPeriodicSchedule (constSchedule m) :=
  ⟨1, Nat.zero_lt_one, fun _ _ ↦ rfl⟩

/-- Single non-binary insertion schedule $\eta_k = (2, k, 2, 2, 2, \ldots)$ applying modulus $k$ at
$t = 2$ and modulus $2$ at all other steps. -/
def singleInsertSchedule (k : ℕ) (t : ℕ) : ℕ :=
  if t = 2 then k else 2

theorem singleInsertSchedule_def (k t : ℕ) :
    singleInsertSchedule k t = if t = 2 then k else 2 :=
  rfl

@[simp]
theorem singleInsertSchedule_one (k : ℕ) : singleInsertSchedule k 1 = 2 :=
  rfl

@[simp]
theorem singleInsertSchedule_two (k : ℕ) : singleInsertSchedule k 2 = k :=
  rfl

/-- For every time step $t \ge 3$, the single-insertion schedule $\eta_k$ reverts to modulus $2$. -/
theorem singleInsertSchedule_of_three_le {k t : ℕ} (ht : 3 ≤ t) :
    singleInsertSchedule k t = 2 := by
  have hne : t ≠ 2 := by omega
  simp [singleInsertSchedule_def, hne]

/-- For any modulus $k \neq 2$, the single-insertion schedule $\eta_k$ is not periodic. -/
theorem not_isPeriodicSchedule_singleInsertSchedule {k : ℕ} (hk : k ≠ 2) :
    ¬ IsPeriodicSchedule (singleInsertSchedule k) := by
  rintro ⟨P, hP, hper⟩
  have h2 := hper 2 (by omega)
  rw [singleInsertSchedule_two, singleInsertSchedule_of_three_le (by omega)] at h2
  exact hk h2.symm

/-- Periodic non-binary insertion schedule $\sigma_{k, s} = [2, k, 2^s]^\infty$ consisting of one
binary step, one modulo-$k$ step, and $s$ trailing binary steps per block of length $s + 2$. -/
def periodicInsertSchedule (k s : ℕ) : ℕ → ℕ :=
  periodicSchedule ([2, k] ++ List.replicate s 2)

theorem periodicInsertSchedule_def (k s : ℕ) :
    periodicInsertSchedule k s = periodicSchedule ([2, k] ++ List.replicate s 2) :=
  rfl

@[simp]
theorem periodicInsertSchedule_zero (k : ℕ) :
    periodicInsertSchedule k 0 = periodicSchedule [2, k] :=
  rfl

@[simp]
theorem periodicInsertSchedule_one (k : ℕ) :
    periodicInsertSchedule k 1 = periodicSchedule [2, k, 2] :=
  rfl

@[simp]
theorem periodicInsertSchedule_two (k : ℕ) :
    periodicInsertSchedule k 2 = periodicSchedule [2, k, 2, 2] :=
  rfl

/-- Closed-form conditional evaluation of $\sigma_{k, s}$ at step $t \ge 1$. -/
theorem periodicInsertSchedule_eq_ite (k s : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    periodicInsertSchedule k s t = if (t - 1) % (s + 2) = 1 then k else 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [periodicInsertSchedule_def, periodicSchedule_def]
  set B : List ℕ := [2, k] ++ List.replicate s 2
  have hlen : B.length = s + 2 := by simp [B]
  rw [Nat.add_sub_cancel, hlen]
  generalize hr : n % (s + 2) = r
  have hr_lt : r < s + 2 := by
    rw [← hr]
    exact Nat.mod_lt _ (by omega)
  rcases r with _ | _ | m
  · simp [B]
  · simp [B]
  · have hm : m < s := by omega
    have hltB : m + 2 < B.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltB, Option.getD_some]
    have hget : B[m + 2]'hltB = 2 := by simp [B]
    rw [hget]
    simp

/-- The schedule $\sigma_{k, s}$ is invariant under shifting time by $s + 2$ for $t \ge 1$. -/
theorem periodicInsertSchedule_add_period (k s : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    periodicInsertSchedule k s (t + (s + 2)) = periodicInsertSchedule k s t := by
  rw [periodicInsertSchedule_def]
  have hlen : ([2, k] ++ List.replicate s 2).length = s + 2 := by simp
  rw [← hlen]
  exact periodicSchedule_add_length ht

/-- Every periodic-insertion schedule $\sigma_{k, s}$ is periodic. -/
theorem isPeriodicSchedule_periodicInsertSchedule (k s : ℕ) :
    IsPeriodicSchedule (periodicInsertSchedule k s) :=
  ⟨s + 2, by omega, fun _ ht ↦ periodicInsertSchedule_add_period k s ht⟩

/-- Every positive period $P$ of $\sigma_{k, s}$ with $k \neq 2$ is a multiple of $s + 2$. -/
theorem period_dvd_of_periodicInsertSchedule {k s P : ℕ} (hk : k ≠ 2) (hP : 0 < P)
    (hper : ∀ t ≥ 1, periodicInsertSchedule k s (t + P) = periodicInsertSchedule k s t) :
    (s + 2) ∣ P := by
  have h2 := hper 2 (by omega)
  rw [periodicInsertSchedule_eq_ite k s (by omega),
    periodicInsertSchedule_eq_ite k s (by omega)] at h2
  have hmod1 : (2 - 1) % (s + 2) = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [hmod1, ↓reduceIte] at h2
  have hrem1 : (2 + P - 1) % (s + 2) = 1 := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h2
    exact hk h2.symm
  have hsub : 2 + P - 1 = P + 1 := by omega
  rw [hsub] at hrem1
  have hdiv : (s + 2) * (P / (s + 2)) + P % (s + 2) = P := Nat.div_add_mod P (s + 2)
  have hlt : P % (s + 2) < s + 2 := Nat.mod_lt P (by omega)
  have hmodP1 : (P + 1) % (s + 2) = (P % (s + 2) + 1) % (s + 2) := by
    conv_lhs => rw [← hdiv]
    have hassoc : (s + 2) * (P / (s + 2)) + P % (s + 2) + 1 =
        (P % (s + 2) + 1) + (s + 2) * (P / (s + 2)) := by omega
    rw [hassoc, Nat.add_mul_mod_self_left]
  rw [hmodP1] at hrem1
  have hmod0 : P % (s + 2) = 0 := by
    by_cases htop : P % (s + 2) + 1 = s + 2
    · rw [htop, Nat.mod_self] at hrem1
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hrem1
      omega
  exact Nat.dvd_of_mod_eq_zero hmod0

/-- The minimal positive period of $\sigma_{k, s}$ for $k \neq 2$ is $s + 2$. -/
theorem le_of_isPeriod_periodicInsertSchedule {k s P : ℕ} (hk : k ≠ 2) (hP : 0 < P)
    (hper : ∀ t ≥ 1, periodicInsertSchedule k s (t + P) = periodicInsertSchedule k s t) :
    s + 2 ≤ P :=
  Nat.le_of_dvd hP (period_dvd_of_periodicInsertSchedule hk hP hper)

/-- Under $\sigma_{k, s}$, the modulus at step $m(s + 2) + 2$ equals $k$ for every block index
$m \ge 0$. -/
theorem periodicInsertSchedule_insertion_step (k s m : ℕ) :
    periodicInsertSchedule k s (m * (s + 2) + 2) = k := by
  rw [periodicInsertSchedule_eq_ite k s (by omega)]
  have hidx : (m * (s + 2) + 2 - 1) % (s + 2) = 1 := by
    have hsub : m * (s + 2) + 2 - 1 = 1 + (s + 2) * m := by
      rw [Nat.mul_comm]
      omega
    rw [hsub, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hidx]
  simp

/-- Successive modulo-$k$ steps in $\sigma_{k, s}$ are separated by $s + 1$ consecutive binary
updates. -/
theorem periodicInsertSchedule_binary_between (k s m j : ℕ) (hj1 : 1 ≤ j) (hjs : j ≤ s + 1) :
    periodicInsertSchedule k s (m * (s + 2) + 2 + j) = 2 := by
  rw [periodicInsertSchedule_eq_ite k s (by omega)]
  have hidx : (m * (s + 2) + 2 + j - 1) % (s + 2) = (j + 1) % (s + 2) := by
    have hsub : m * (s + 2) + 2 + j - 1 = (j + 1) + (s + 2) * m := by
      rw [Nat.mul_comm]
      omega
    rw [hsub, Nat.add_mul_mod_self_left]
  have hne : (j + 1) % (s + 2) ≠ 1 := by
    by_cases htop : j + 1 = s + 2
    · rw [htop, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hidx]
  simp [hne]

/-! ### Concrete Neighborhood Masks, Seed Size Classes, Canonical Seeds, and Recurrence -/

/-- The four-neighbor axial von Neumann mask $\{(1, 0), (-1, 0), (0, 1), (0, -1)\}$. -/
def vonNeumannMask : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1)}

theorem vonNeumannMask_def :
    vonNeumannMask = {(1, 0), (-1, 0), (0, 1), (0, -1)} :=
  rfl

/-- `vonNeumannMask` excludes the central cell $(0, 0)$. -/
theorem isMask_vonNeumannMask : IsMask vonNeumannMask := by
  rw [isMask_iff]
  decide

@[simp, grind =]
theorem card_vonNeumannMask : vonNeumannMask.card = 4 := by
  decide

@[simp, grind =]
theorem mem_vonNeumannMask_iff {v : ℤ × ℤ} :
    v ∈ vonNeumannMask ↔ v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1) := by
  simp [vonNeumannMask_def]

/-- The four-neighbor diagonal Neumann mask $\{(1, 1), (1, -1), (-1, 1), (-1, -1)\}$. -/
def diagNeumannMask : Finset (ℤ × ℤ) :=
  {(1, 1), (1, -1), (-1, 1), (-1, -1)}

theorem diagNeumannMask_def :
    diagNeumannMask = {(1, 1), (1, -1), (-1, 1), (-1, -1)} :=
  rfl

/-- `diagNeumannMask` excludes the central cell $(0, 0)$. -/
theorem isMask_diagNeumannMask : IsMask diagNeumannMask := by
  rw [isMask_iff]
  decide

@[simp, grind =]
theorem card_diagNeumannMask : diagNeumannMask.card = 4 := by
  decide

@[simp, grind =]
theorem mem_diagNeumannMask_iff {v : ℤ × ℤ} :
    v ∈ diagNeumannMask ↔ v = (1, 1) ∨ v = (1, -1) ∨ v = (-1, 1) ∨ v = (-1, -1) := by
  simp [diagNeumannMask_def]

/-- The eight-neighbor Moore mask $(\{-1, 0, 1\} \times \{-1, 0, 1\}) \setminus \{(0, 0)\}$. -/
def mooreMask : Finset (ℤ × ℤ) :=
  (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).erase (0, 0)

theorem mooreMask_def :
    mooreMask = (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).erase (0, 0) :=
  rfl

/-- `mooreMask` excludes the central cell $(0, 0)$. -/
theorem isMask_mooreMask : IsMask mooreMask := by
  rw [isMask_iff]
  decide

@[simp, grind =]
theorem card_mooreMask : mooreMask.card = 8 := by
  decide

@[simp, grind =]
theorem mem_mooreMask_iff {v : ℤ × ℤ} :
    v ∈ mooreMask ↔ v ≠ (0, 0) ∧ -1 ≤ v.1 ∧ v.1 ≤ 1 ∧ -1 ≤ v.2 ∧ v.2 ≤ 1 := by
  simp [mooreMask_def, and_assoc]

/-- The Moore mask decomposes as the union of the von Neumann and diagonal Neumann masks. -/
theorem mooreMask_eq_union : mooreMask = vonNeumannMask ∪ diagNeumannMask := by
  decide

/-- A configuration $u$ is contained in an $L \times L$ lattice square when its support lies inside
$[x_0, x_0 + L) \times [y_0, y_0 + L)$ for some base corner $(x_0, y_0) \in \mathbb{Z}^2$. -/
def ContainedInSquare (L : ℕ) (u : ℤ × ℤ → ℕ) : Prop :=
  ∃ x₀ y₀ : ℤ, Function.support u ⊆ Set.Ico x₀ (x₀ + (L : ℤ)) ×ˢ Set.Ico y₀ (y₀ + (L : ℤ))

theorem containedInSquare_def (L : ℕ) (u : ℤ × ℤ → ℕ) :
    ContainedInSquare L u ↔
      ∃ x₀ y₀ : ℤ, Function.support u ⊆ Set.Ico x₀ (x₀ + (L : ℤ)) ×ˢ Set.Ico y₀ (y₀ + (L : ℤ)) :=
  Iff.rfl

/-- Monotonicity of square containment in the side length $L$. -/
theorem ContainedInSquare.mono {L₁ L₂ : ℕ} {u : ℤ × ℤ → ℕ}
    (hu : ContainedInSquare L₁ u) (h : L₁ ≤ L₂) :
    ContainedInSquare L₂ u := by
  rcases hu with ⟨x₀, y₀, hsub⟩
  refine ⟨x₀, y₀, hsub.trans (Set.prod_mono ?_ ?_)⟩
  · exact Set.Ico_subset_Ico_right (by omega)
  · exact Set.Ico_subset_Ico_right (by omega)

/-- Every configuration contained in a finite $L \times L$ lattice square has finite support. -/
theorem ContainedInSquare.finite_support {L : ℕ} {u : ℤ × ℤ → ℕ}
    (hu : ContainedInSquare L u) :
    (Function.support u).Finite := by
  rcases hu with ⟨x₀, y₀, hsub⟩
  exact ((Set.finite_Ico _ _).prod (Set.finite_Ico _ _)).subset hsub

/-- Small seed class: configurations whose support fits in a $3 \times 3$ lattice square. -/
def IsSmallSeed (u : ℤ × ℤ → ℕ) : Prop :=
  ContainedInSquare 3 u

theorem isSmallSeed_def (u : ℤ × ℤ → ℕ) : IsSmallSeed u ↔ ContainedInSquare 3 u :=
  Iff.rfl

@[simp, grind =]
theorem isSmallSeed_iff {u : ℤ × ℤ → ℕ} : IsSmallSeed u ↔ ContainedInSquare 3 u :=
  Iff.rfl

/-- Medium seed class: configurations whose support fits in an $18 \times 18$ lattice square. -/
def IsMediumSeed (u : ℤ × ℤ → ℕ) : Prop :=
  ContainedInSquare 18 u

theorem isMediumSeed_def (u : ℤ × ℤ → ℕ) : IsMediumSeed u ↔ ContainedInSquare 18 u :=
  Iff.rfl

@[simp, grind =]
theorem isMediumSeed_iff {u : ℤ × ℤ → ℕ} : IsMediumSeed u ↔ ContainedInSquare 18 u :=
  Iff.rfl

/-- Large seed class: configurations whose support fits in an $84 \times 84$ lattice square. -/
def IsLargeSeed (u : ℤ × ℤ → ℕ) : Prop :=
  ContainedInSquare 84 u

theorem isLargeSeed_def (u : ℤ × ℤ → ℕ) : IsLargeSeed u ↔ ContainedInSquare 84 u :=
  Iff.rfl

@[simp, grind =]
theorem isLargeSeed_iff {u : ℤ × ℤ → ℕ} : IsLargeSeed u ↔ ContainedInSquare 84 u :=
  Iff.rfl

/-- The binary indicator seed $\mathbf{1}_S : \mathbb{Z}^2 \to \mathbb{N}$ of a finite lattice
subset $S$. -/
def indicatorSeed (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  if p ∈ S then 1 else 0

theorem indicatorSeed_def (S : Finset (ℤ × ℤ)) :
    indicatorSeed S = fun p ↦ if p ∈ S then 1 else 0 :=
  rfl

@[simp, grind =]
theorem indicatorSeed_apply (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    indicatorSeed S p = if p ∈ S then 1 else 0 :=
  rfl

@[simp, grind =]
theorem support_indicatorSeed (S : Finset (ℤ × ℤ)) :
    Function.support (indicatorSeed S) = (S : Set (ℤ × ℤ)) := by
  ext p
  simp [Function.mem_support]

/-- Every indicator seed of a finite lattice set has finite support. -/
theorem finite_support_indicatorSeed (S : Finset (ℤ × ℤ)) :
    (Function.support (indicatorSeed S)).Finite := by
  rw [support_indicatorSeed]
  exact S.finite_toSet

/-- Every indicator seed is a binary configuration. -/
theorem isBinaryConfig_indicatorSeed (S : Finset (ℤ × ℤ)) :
    IsBinaryConfig (indicatorSeed S) := by
  intro p
  rw [indicatorSeed_apply]
  split_ifs <;> omega

/-- The single-site point seed supported at $(0, 0)$. -/
def pointSeed : ℤ × ℤ → ℕ :=
  indicatorSeed {(0, 0)}

theorem pointSeed_def : pointSeed = indicatorSeed {(0, 0)} :=
  rfl

@[simp, grind =]
theorem pointSeed_apply (p : ℤ × ℤ) : pointSeed p = if p = (0, 0) then 1 else 0 := by
  simp [pointSeed_def]

@[simp]
theorem support_pointSeed : Function.support pointSeed = {(0, 0)} := by
  simp [pointSeed_def]

/-- The point seed has nonempty support. -/
theorem nonempty_support_pointSeed : (Function.support pointSeed).Nonempty := by
  rw [support_pointSeed]
  exact Set.singleton_nonempty (0, 0)

/-- The point seed belongs to the small ($3 \times 3$) seed class. -/
theorem isSmallSeed_pointSeed : IsSmallSeed pointSeed := by
  rw [isSmallSeed_def, containedInSquare_def, support_pointSeed]
  refine ⟨0, 0, ?_⟩
  rw [Set.singleton_subset_iff]
  simp

/-- The $3 \times 3$ filled Moore block seed supported on $\{-1, 0, 1\} \times \{-1, 0, 1\}$. -/
def mooreSeed : ℤ × ℤ → ℕ :=
  indicatorSeed (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1)

theorem mooreSeed_def :
    mooreSeed = indicatorSeed (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1) :=
  rfl

@[simp, grind =]
theorem mooreSeed_apply (p : ℤ × ℤ) :
    mooreSeed p = if -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 then 1 else 0 := by
  rw [mooreSeed_def, indicatorSeed_apply]
  congr 1
  simp only [Finset.mem_product, Finset.mem_Icc, propext_iff]
  omega

@[simp]
theorem support_mooreSeed :
    Function.support mooreSeed = Set.Icc (-1 : ℤ) 1 ×ˢ Set.Icc (-1 : ℤ) 1 := by
  rw [mooreSeed_def, support_indicatorSeed, Finset.coe_product, Finset.coe_Icc]

/-- The $3 \times 3$ Moore block seed belongs to the small ($3 \times 3$) seed class. -/
theorem isSmallSeed_mooreSeed : IsSmallSeed mooreSeed := by
  rw [isSmallSeed_def, containedInSquare_def, support_mooreSeed]
  refine ⟨-1, -1, ?_⟩
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  refine ⟨⟨hx1, by omega⟩, ⟨hy1, by omega⟩⟩

/-- The $2 \times 2$ square block seed supported on $\{(0, 0), (1, 0), (0, 1), (1, 1)\}$. -/
def square2Seed : ℤ × ℤ → ℕ :=
  indicatorSeed {(0, 0), (1, 0), (0, 1), (1, 1)}

theorem square2Seed_def :
    square2Seed = indicatorSeed {(0, 0), (1, 0), (0, 1), (1, 1)} :=
  rfl

@[simp, grind =]
theorem square2Seed_apply (p : ℤ × ℤ) :
    square2Seed p =
      if p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) then 1 else 0 := by
  simp only [square2Seed_def, indicatorSeed_apply, Finset.mem_insert, Finset.mem_singleton]

@[simp]
theorem support_square2Seed :
    Function.support square2Seed = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
  rw [square2Seed_def, support_indicatorSeed]
  simp

/-- The $2 \times 2$ square block seed belongs to the small ($3 \times 3$) seed class. -/
theorem isSmallSeed_square2Seed : IsSmallSeed square2Seed := by
  rw [isSmallSeed_def, containedInSquare_def, support_square2Seed]
  refine ⟨0, 0, ?_⟩
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp

/-- Exact configuration-level recurrence: existence of $t_0 \ge 0$ and $\tau > 0$ such that
$u_{t_0 + \tau}(p) = u_{t_0}(p)$ for every $p \in \mathbb{Z}^2$. -/
def HasExactRecurrence (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) : Prop :=
  ∃ t₀ τ : ℕ, 0 < τ ∧ ∀ p : ℤ × ℤ, evolve M k u₀ (t₀ + τ) p = evolve M k u₀ t₀ p

theorem hasExactRecurrence_def (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) :
    HasExactRecurrence M k u₀ ↔
      ∃ t₀ τ : ℕ, 0 < τ ∧ ∀ p : ℤ × ℤ, evolve M k u₀ (t₀ + τ) p = evolve M k u₀ t₀ p :=
  Iff.rfl

/-- Translated configuration-level recurrence: existence of $t_0 \ge 0$, $\tau > 0$, and $v$ with
$u_{t_0 + \tau}(p) = u_{t_0}(p - v)$ for every $p \in \mathbb{Z}^2$. -/
def HasTranslatedRecurrence (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) : Prop :=
  ∃ t₀ τ : ℕ, 0 < τ ∧ ∃ v : ℤ × ℤ,
    ∀ p : ℤ × ℤ, evolve M k u₀ (t₀ + τ) p = evolve M k u₀ t₀ (p - v)

theorem hasTranslatedRecurrence_def (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) :
    HasTranslatedRecurrence M k u₀ ↔
      ∃ t₀ τ : ℕ, 0 < τ ∧ ∃ v : ℤ × ℤ,
        ∀ p : ℤ × ℤ, evolve M k u₀ (t₀ + τ) p = evolve M k u₀ t₀ (p - v) :=
  Iff.rfl

/-- Every exact configuration recurrence is a translated recurrence with zero shift $v = 0$. -/
theorem HasExactRecurrence.hasTranslatedRecurrence {M : Finset (ℤ × ℤ)} {k : ℕ → ℕ}
    {u₀ : ℤ × ℤ → ℕ} (h : HasExactRecurrence M k u₀) :
    HasTranslatedRecurrence M k u₀ := by
  rcases h with ⟨t₀, τ, hτ, hp⟩
  exact ⟨t₀, τ, hτ, 0, fun p ↦ by simpa using hp p⟩

/-- The identically zero configuration exhibits exact recurrence at period $\tau = 1$ under any mask
and modulus schedule. -/
theorem hasExactRecurrence_zero (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) :
    HasExactRecurrence M k 0 :=
  ⟨0, 1, Nat.zero_lt_one, fun _ ↦ by simp⟩

/-- Pointwise exact coincidence of two lattice configurations across all $x \in \mathbb{Z}^2$. -/
def ConfigsCoincide (u₁ u₂ : ℤ × ℤ → ℕ) : Prop :=
  ∀ x : ℤ × ℤ, u₁ x = u₂ x

theorem configsCoincide_def (u₁ u₂ : ℤ × ℤ → ℕ) :
    ConfigsCoincide u₁ u₂ ↔ ∀ x : ℤ × ℤ, u₁ x = u₂ x :=
  Iff.rfl

@[simp, grind =]
theorem configsCoincide_iff_eq {u₁ u₂ : ℤ × ℤ → ℕ} :
    ConfigsCoincide u₁ u₂ ↔ u₁ = u₂ :=
  funext_iff.symm

end ModularLaplacian
