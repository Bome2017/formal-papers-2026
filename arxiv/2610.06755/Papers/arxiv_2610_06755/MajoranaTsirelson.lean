module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Papers.arxiv_2610_06755.Preliminaries

/-!
# Majorana Fermion Operators, Maximally Entangled States, and Tsirelson's Theorem

This module formalizes the Jordan–Wigner Majorana fermion representation, the
maximally entangled bipartite state $|\psi^+_{2^m}\rangle$, and Tsirelson's theorem for
two-player XOR games over measurable question spaces from
arXiv:2610.06755v1:

1. **Majorana Operators and the Maximally Entangled State**:
   - `jwPrefixSign`, `majoranaMat`, `majoranaVec`: the $2m$ Jordan–Wigner Majorana matrices
     $\gamma_1, \dots, \gamma_{2m} \in \mathrm{M}_{2^m}(\mathbb{C})$ and their linear combinations
     $\gamma(x) = \sum_i x_i \gamma_i$, satisfying $\gamma_i^\dagger = \gamma_i$,
     $\gamma_i \gamma_j + \gamma_j \gamma_i = 2\delta_{ij} I$, $\mathrm{tr}(\gamma_i) = 0$, and
     $\gamma(x)\gamma(y) + \gamma(y)\gamma(x) = 2\langle x, y \rangle I$.
   - `maxEntangledState`, `norm_maxEntangledState`, `inner_maxEntangledState_kronecker`,
     `inner_maxEntangledState_majoranaVec`: the maximally entangled state
     $|\psi^+_{2^m}\rangle = 2^{-m/2} \sum_z |z\rangle \otimes |z\rangle$ and its correlation
     identity $\langle \psi^+_{2^m} | \gamma(x) \otimes \overline{\gamma(y)} | \psi^+_{2^m} \rangle
     = \langle x, y \rangle_{\mathbb{R}}$.
2. **Tsirelson's Theorem**:
   - `quantumStrategy_to_vectorStrategy`, `vectorStrategy_to_quantumStrategy`,
     `XORGame.optQuantumBias_eq_optVectorBias`: exact correlation correspondence between quantum and
     vector strategies over arbitrary measurable question spaces, yielding
     $\beta_{\mathrm{q}}(G) = \beta_{\mathrm{vec}}(G)$.

## Source correspondence

- `preliminaries.tex`:
  - Section 2.1 (lines 110–133): `quantumStrategy_to_vectorStrategy`,
    `vectorStrategy_to_quantumStrategy`, `XORGame.optQuantumBias_eq_optVectorBias`.
- `intro.tex` (lines 18–26, 70–76) and
  `self-testing.tex` (lines 201–221):
  - , , :
    `majoranaMat`, `majoranaMat_isHermitian`, `majoranaMat_mul_self`, `majoranaMat_anticomm`,
    `majoranaMat_trace`, `majoranaMat_mul_trace`, `majoranaVec`, `majoranaVec_isHermitian`,
    `majoranaVec_anticomm`, `majoranaVec_mul_self`, `maxEntangledState`,
    `inner_maxEntangledState_kronecker`, `inner_maxEntangledState_majoranaVec`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2610_06755

attribute [local instance] ClassicalStrategy.isProb
/-! ### 1. Majorana Fermion Operators and the Maximally Entangled State -/

/-- Helper lemma: coordinate evaluation of `Matrix.toEuclideanLin M v`. -/
private lemma toEuclideanLin_ofLp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    (Matrix.toEuclideanLin M v).ofLp i = ∑ j : ι, M i j * v.ofLp j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The Jordan–Wigner prefix Pauli-$Z$ string sign $\prod_{j < k} \mathrm{bitSpin}(x_j) \in
\{\pm 1\}$ on an $m$-bit string $x : \mathrm{Fin}\,m \to \mathrm{Bool}$ before site $k$. -/
def jwPrefixSign {m : ℕ} (k : Fin m) (x : Fin m → Bool) : ℝ :=
  ∏ j ∈ Finset.univ.filter (· < k), QuantumInformation.bitSpin (x j)

/-- Definitional expansion of `jwPrefixSign`. -/
lemma jwPrefixSign_def {m : ℕ} (k : Fin m) (x : Fin m → Bool) :
    jwPrefixSign k x = ∏ j ∈ Finset.univ.filter (· < k), QuantumInformation.bitSpin (x j) :=
  rfl

/-- The Jordan–Wigner prefix sign squares to $1$: $\mathrm{jwPrefixSign}_k(x)^2 = 1$. -/
@[simp, grind =]
lemma jwPrefixSign_mul_self {m : ℕ} (k : Fin m) (x : Fin m → Bool) :
    jwPrefixSign k x * jwPrefixSign k x = 1 := by
  rw [jwPrefixSign_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ QuantumInformation.bitSpin_mul_self (x j)

/-- Flipping a bit at site $l \ge k$ leaves the Jordan–Wigner prefix sign before site $k$
unchanged. -/
lemma jwPrefixSign_bitFlip_of_le {m : ℕ} {k l : Fin m} (hkl : k ≤ l) (x : Fin m → Bool) :
    jwPrefixSign k (QuantumInformation.bitFlip l x) = jwPrefixSign k x := by
  rw [jwPrefixSign_def, jwPrefixSign_def]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjk : j < k := (Finset.mem_filter.mp hj).2
  rw [QuantumInformation.bitFlip_ne x (ne_of_lt (lt_of_lt_of_le hjk hkl))]

/-- Flipping a bit at site $l < k$ negates the Jordan–Wigner prefix sign before site $k$. -/
lemma jwPrefixSign_bitFlip_of_lt {m : ℕ} {k l : Fin m} (hlk : l < k) (x : Fin m → Bool) :
    jwPrefixSign k (QuantumInformation.bitFlip l x) = -jwPrefixSign k x := by
  rw [jwPrefixSign_def, jwPrefixSign_def]
  have hl : l ∈ Finset.univ.filter (· < k) := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlk⟩
  rw [← Finset.mul_prod_erase (Finset.univ.filter (· < k)) _ hl,
    ← Finset.mul_prod_erase (Finset.univ.filter (· < k)) _ hl]
  rw [QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not, neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [QuantumInformation.bitFlip_ne x (Finset.ne_of_mem_erase hj)]

/-- The $i$-th Jordan–Wigner Majorana matrix $\gamma_i \in \mathrm{M}_{2^m}(\mathbb{C})$ on the
$m$-qubit computational basis $\mathrm{Fin}\,m \to \mathrm{Bool}$, for $i \in \mathrm{Fin}(2m)$:
at site $k = \lfloor i / 2 \rfloor$, $\gamma_{2k} = Z^{\otimes k} \otimes X \otimes I^{\otimes
(m - k - 1)}$ and $\gamma_{2k+1} = Z^{\otimes k} \otimes Y \otimes I^{\otimes (m - k - 1)}$. -/
noncomputable def majoranaMat (m : ℕ) (i : Fin (2 * m)) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  let k : Fin m := ⟨i.val / 2, by omega⟩
  fun x y ↦
    if i.val % 2 = 0 then
      if x = QuantumInformation.bitFlip k y then (jwPrefixSign k y : ℂ) else 0
    else
      if x = QuantumInformation.bitFlip k y then
        -(Complex.I * (jwPrefixSign k y : ℂ) * (QuantumInformation.bitSpin (y k) : ℂ))
      else 0

/-- Helper definition: the qubit site index $k = \lfloor i / 2 \rfloor \in \mathrm{Fin}\,m$ of the
$i$-th Majorana operator. -/
private def majoranaSite (m : ℕ) (i : Fin (2 * m)) : Fin m :=
  ⟨i.val / 2, by omega⟩

/-- Helper definition: the nonzero monomial phase entry of `majoranaMat m i` in column $y$. -/
private noncomputable def majoranaPhase (m : ℕ) (i : Fin (2 * m)) (y : Fin m → Bool) : ℂ :=
  let k := majoranaSite m i
  if i.val % 2 = 0 then (jwPrefixSign k y : ℂ)
  else -(Complex.I * (jwPrefixSign k y : ℂ) * (QuantumInformation.bitSpin (y k) : ℂ))

/-- Helper lemma: monomial form of `majoranaMat m i x y`. -/
private lemma majoranaMat_eq_ite_majoranaPhase (m : ℕ) (i : Fin (2 * m))
    (x y : Fin m → Bool) :
    majoranaMat m i x y =
      if x = QuantumInformation.bitFlip (majoranaSite m i) y then majoranaPhase m i y else 0 := by
  dsimp [majoranaMat, majoranaPhase, majoranaSite]
  split_ifs <;> rfl

/-- Helper lemma: two Majorana indices $i, j \in \mathrm{Fin}(2m)$ are equal if and only if their
qubit sites and parities agree. -/
private lemma majorana_index_eq_iff {m : ℕ} (i j : Fin (2 * m)) :
    i = j ↔ majoranaSite m i = majoranaSite m j ∧ i.val % 2 = j.val % 2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hsite, hpar⟩
    ext
    have hdiv : i.val / 2 = j.val / 2 := congrArg Fin.val hsite
    omega

/-- Helper lemma: product of two Majorana matrices in monomial form. -/
private lemma majoranaMat_mul_apply (m : ℕ) (i j : Fin (2 * m)) (x z : Fin m → Bool) :
    (majoranaMat m i * majoranaMat m j) x z =
      if x = QuantumInformation.bitFlip (majoranaSite m i)
          (QuantumInformation.bitFlip (majoranaSite m j) z) then
        majoranaPhase m i (QuantumInformation.bitFlip (majoranaSite m j) z) * majoranaPhase m j z
      else 0 := by
  simp only [Matrix.mul_apply, majoranaMat_eq_ite_majoranaPhase]
  rw [Finset.sum_eq_single (QuantumInformation.bitFlip (majoranaSite m j) z)]
  · simp only [↓reduceIte, ite_mul, zero_mul]
  · intro y _ hy
    simp [hy]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Helper lemma: complex conjugation of `majoranaPhase` after flipping at `majoranaSite m i`. -/
private lemma star_majoranaPhase_bitFlip (m : ℕ) (i : Fin (2 * m)) (y : Fin m → Bool) :
    star (majoranaPhase m i (QuantumInformation.bitFlip (majoranaSite m i) y)) =
      majoranaPhase m i y := by
  dsimp [majoranaPhase]
  rw [jwPrefixSign_bitFlip_of_le le_rfl, QuantumInformation.bitFlip_same,
    QuantumInformation.bitSpin_not]
  split_ifs with h
  · simp
  · simp only [Complex.ofReal_neg, map_neg, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring

/-- Helper lemma: `majoranaPhase` satisfies the involution identity along `bitFlip`. -/
private lemma majoranaPhase_bitFlip_mul_self (m : ℕ) (i : Fin (2 * m)) (y : Fin m → Bool) :
    majoranaPhase m i (QuantumInformation.bitFlip (majoranaSite m i) y) *
      majoranaPhase m i y = 1 := by
  dsimp [majoranaPhase]
  rw [jwPrefixSign_bitFlip_of_le le_rfl, QuantumInformation.bitFlip_same,
    QuantumInformation.bitSpin_not]
  have h1 :
      (jwPrefixSign (majoranaSite m i) y : ℂ) * (jwPrefixSign (majoranaSite m i) y : ℂ) = 1 := by
    exact_mod_cast jwPrefixSign_mul_self (majoranaSite m i) y
  have h2 : (QuantumInformation.bitSpin (y (majoranaSite m i)) : ℂ) *
      (QuantumInformation.bitSpin (y (majoranaSite m i)) : ℂ) = 1 := by
    exact_mod_cast QuantumInformation.bitSpin_mul_self (y (majoranaSite m i))
  split_ifs with h
  · exact h1
  · simp only [Complex.ofReal_neg]
    calc -(Complex.I * (jwPrefixSign (majoranaSite m i) y : ℂ) *
            -(QuantumInformation.bitSpin (y (majoranaSite m i)) : ℂ)) *
          -(Complex.I * (jwPrefixSign (majoranaSite m i) y : ℂ) *
            (QuantumInformation.bitSpin (y (majoranaSite m i)) : ℂ))
        = -(Complex.I * Complex.I) *
            ((jwPrefixSign (majoranaSite m i) y : ℂ) * (jwPrefixSign (majoranaSite m i) y : ℂ)) *
            ((QuantumInformation.bitSpin (y (majoranaSite m i)) : ℂ) *
              (QuantumInformation.bitSpin (y (majoranaSite m i)) : ℂ)) := by ring
      _ = 1 := by rw [Complex.I_mul_I, h1, h2]; ring

/-- Helper lemma: when $k_i < k_j$, flipping at $k_j$ preserves `majoranaPhase m i` while flipping
at $k_i$ negates `majoranaPhase m j`. -/
private lemma majoranaPhase_bitFlip_of_lt {m : ℕ} {i j : Fin (2 * m)}
    (hlt : majoranaSite m i < majoranaSite m j) (z : Fin m → Bool) :
    majoranaPhase m i (QuantumInformation.bitFlip (majoranaSite m j) z) = majoranaPhase m i z ∧
      majoranaPhase m j (QuantumInformation.bitFlip (majoranaSite m i) z) =
        -majoranaPhase m j z := by
  constructor
  · dsimp [majoranaPhase]
    rw [jwPrefixSign_bitFlip_of_le hlt.le, QuantumInformation.bitFlip_ne z hlt.ne]
  · dsimp [majoranaPhase]
    rw [jwPrefixSign_bitFlip_of_lt hlt, QuantumInformation.bitFlip_ne z hlt.ne']
    split_ifs <;> simp [Complex.ofReal_neg]

/-- Every Jordan–Wigner Majorana matrix $\gamma_i$ is Hermitian ($\gamma_i^\dagger = \gamma_i$). -/
theorem majoranaMat_isHermitian (m : ℕ) (i : Fin (2 * m)) :
    (majoranaMat m i).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, majoranaMat_eq_ite_majoranaPhase]
  have hiff : (y = QuantumInformation.bitFlip (majoranaSite m i) x) ↔
      (x = QuantumInformation.bitFlip (majoranaSite m i) y) := by
    constructor <;> (rintro rfl; rw [QuantumInformation.bitFlip_bitFlip])
  simp only [hiff]
  split_ifs with h
  · subst h
    exact star_majoranaPhase_bitFlip m i y
  · exact star_zero ℂ

/-- Every Jordan–Wigner Majorana matrix $\gamma_i$ squares to the identity matrix:
$\gamma_i^2 = I$. -/
@[simp, grind =]
theorem majoranaMat_mul_self (m : ℕ) (i : Fin (2 * m)) :
    majoranaMat m i * majoranaMat m i = 1 := by
  ext x z
  rw [majoranaMat_mul_apply, QuantumInformation.bitFlip_bitFlip,
    majoranaPhase_bitFlip_mul_self, Matrix.one_apply]

/-- Canonical anticommutation relations for the Jordan–Wigner Majorana matrices:
$\gamma_i \gamma_j + \gamma_j \gamma_i = 2\delta_{ij} I$. -/
theorem majoranaMat_anticomm (m : ℕ) (i j : Fin (2 * m)) :
    majoranaMat m i * majoranaMat m j + majoranaMat m j * majoranaMat m i =
      (if i = j then (2 : ℂ) else 0) • (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, majoranaMat_mul_self, two_smul]
  · simp only [hij, ↓reduceIte, zero_smul]
    ext x z
    simp only [Matrix.add_apply, Matrix.zero_apply, majoranaMat_mul_apply,
      QuantumInformation.bitFlip_comm (majoranaSite m i) (majoranaSite m j) z]
    split_ifs with hx
    · rcases lt_trichotomy (majoranaSite m i) (majoranaSite m j) with hlt | heq | hgt
      · obtain ⟨h1, h2⟩ := majoranaPhase_bitFlip_of_lt hlt z
        rw [h1, h2]
        ring
      · dsimp [majoranaPhase]
        rw [heq, jwPrefixSign_bitFlip_of_le le_rfl, QuantumInformation.bitFlip_same,
          QuantumInformation.bitSpin_not]
        have hpar : i.val % 2 ≠ j.val % 2 := fun hp ↦
          hij ((majorana_index_eq_iff i j).mpr ⟨heq, hp⟩)
        rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1 <;>
          rcases Nat.mod_two_eq_zero_or_one j.val with hj0 | hj1
        · exact (hpar (hi0.trans hj0.symm)).elim
        · simp only [hi0, hj1, ↓reduceIte, one_ne_zero, Complex.ofReal_neg]
          ring
        · simp only [hi1, hj0, ↓reduceIte, one_ne_zero, Complex.ofReal_neg]
          ring
        · exact (hpar (hi1.trans hj1.symm)).elim
      · obtain ⟨h1, h2⟩ := majoranaPhase_bitFlip_of_lt hgt z
        rw [h1, h2]
        ring
    · ring

/-- Every Jordan–Wigner Majorana matrix has trace zero: $\mathrm{tr}(\gamma_i) = 0$. -/
@[simp, grind =]
theorem majoranaMat_trace (m : ℕ) (i : Fin (2 * m)) :
    (majoranaMat m i).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hne : x ≠ QuantumInformation.bitFlip (majoranaSite m i) x :=
    fun h ↦ QuantumInformation.bitFlip_ne_self _ x h.symm
  simp [Matrix.diag_apply, majoranaMat_eq_ite_majoranaPhase, hne]

/-- Orthogonality of the Jordan–Wigner Majorana matrices under the Hilbert–Schmidt trace inner
product: $\mathrm{tr}(\gamma_i \gamma_j) = 2^m \delta_{ij}$. -/
theorem majoranaMat_mul_trace (m : ℕ) (i j : Fin (2 * m)) :
    (majoranaMat m i * majoranaMat m j).trace = if i = j then (2 ^ m : ℂ) else 0 := by
  have htr := congrArg Matrix.trace (majoranaMat_anticomm m i j)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (majoranaMat m j), ← two_mul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_pi_const, Fintype.card_bool] at htr
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at htr ⊢
    exact mul_left_cancel₀ two_ne_zero htr
  · simp only [hij, ↓reduceIte, zero_smul] at htr ⊢
    exact (mul_eq_zero.mp htr).resolve_left two_ne_zero

/-- The linear combination $\gamma(x) = \sum_{i=1}^{2m} x_i \gamma_i \in
\mathrm{M}_{2^m}(\mathbb{C})$ of Jordan–Wigner Majorana matrices associated with a real vector
$x \in \mathbb{R}^{2m}$. -/
noncomputable def majoranaVec (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  ∑ i : Fin (2 * m), (x i : ℂ) • majoranaMat m i

/-- Definitional expansion of `majoranaVec`. -/
lemma majoranaVec_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    majoranaVec m x = ∑ i : Fin (2 * m), (x i : ℂ) • majoranaMat m i :=
  rfl

/-- For every real vector $x \in \mathbb{R}^{2m}$, the Majorana linear combination $\gamma(x)$ is
Hermitian ($\gamma(x)^\dagger = \gamma(x)$). -/
theorem majoranaVec_isHermitian (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    (majoranaVec m x).IsHermitian := by
  rw [Matrix.IsHermitian, majoranaVec_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (majoranaMat_isHermitian m i).eq]

/-- For every real vector $x \in \mathbb{R}^{2m}$, $\mathrm{tr}(\gamma(x)) = 0$. -/
@[simp, grind =]
theorem majoranaVec_trace (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    (majoranaVec m x).trace = 0 := by
  rw [majoranaVec_def, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.trace_smul, majoranaMat_trace, smul_zero]

/-- Anticommutation relation for Majorana linear combinations:
$\gamma(x)\gamma(y) + \gamma(y)\gamma(x) = 2\langle x, y \rangle_{\mathbb{R}} I$. -/
theorem majoranaVec_anticomm (m : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * m))) :
    majoranaVec m x * majoranaVec m y + majoranaVec m y * majoranaVec m x =
      ((2 * ⟪x, y⟫_ℝ : ℝ) : ℂ) • (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
  have hxy : majoranaVec m x * majoranaVec m y =
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        ((x i : ℂ) * (y j : ℂ)) • (majoranaMat m i * majoranaMat m j) := by
    rw [majoranaVec_def, majoranaVec_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hyx : majoranaVec m y * majoranaVec m x =
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        ((x i : ℂ) * (y j : ℂ)) • (majoranaMat m j * majoranaMat m i) := by
    rw [majoranaVec_def, majoranaVec_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (y j : ℂ) (x i : ℂ)]
  rw [hxy, hyx, ← Finset.sum_add_distrib]
  have hsum : (∑ i : Fin (2 * m), (∑ j : Fin (2 * m),
        ((x i : ℂ) * (y j : ℂ)) • (majoranaMat m i * majoranaMat m j) +
      ∑ j : Fin (2 * m),
        ((x i : ℂ) * (y j : ℂ)) • (majoranaMat m j * majoranaMat m i))) =
      ∑ i : Fin (2 * m), (((x i : ℂ) * (y i : ℂ)) * (2 : ℂ)) •
        (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    have hinner : (∑ j : Fin (2 * m),
          (((x i : ℂ) * (y j : ℂ)) • (majoranaMat m i * majoranaMat m j) +
            ((x i : ℂ) * (y j : ℂ)) • (majoranaMat m j * majoranaMat m i))) =
        ∑ j : Fin (2 * m),
          ((x i : ℂ) * (y j : ℂ)) •
            ((if i = j then (2 : ℂ) else 0) • (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_add, majoranaMat_anticomm]
    rw [hinner, Finset.sum_eq_single i]
    · simp [smul_smul]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsum, ← Finset.sum_smul]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- For every real vector $x \in \mathbb{R}^{2m}$, $\gamma(x)^2 = \|x\|_2^2 I$. -/
theorem majoranaVec_mul_self (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    majoranaVec m x * majoranaVec m x =
      ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
  have h := majoranaVec_anticomm m x x
  rw [← two_smul ℂ (majoranaVec m x * majoranaVec m x), real_inner_self_eq_norm_sq,
    Complex.ofReal_mul, Complex.ofReal_ofNat, ← smul_smul] at h
  ext a b
  have hab := congrArg (fun M ↦ M a b) h
  simp only [Matrix.smul_apply, smul_eq_mul] at hab ⊢
  exact mul_left_cancel₀ two_ne_zero hab

/-- For every unit vector $x \in S^{2m-1}$, the Majorana observable $\gamma(x)$ is an involution:
$\gamma(x)^2 = I$. -/
@[simp, grind =]
theorem majoranaVec_mul_self_of_mem_sphere (m : ℕ) (x : Sphere (2 * m)) :
    majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) *
      majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) = 1 := by
  rw [majoranaVec_mul_self, norm_coe_sphere, one_pow, Complex.ofReal_one, one_smul]

/-- Hilbert–Schmidt trace identity for Majorana linear combinations:
$\mathrm{tr}(\gamma(x)\gamma(y)) = 2^m \langle x, y \rangle_{\mathbb{R}}$. -/
theorem majoranaVec_mul_trace (m : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * m))) :
    (majoranaVec m x * majoranaVec m y).trace = (2 ^ m : ℂ) * (⟪x, y⟫_ℝ : ℂ) := by
  have htr := congrArg Matrix.trace (majoranaVec_anticomm m x y)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (majoranaVec m y), ← two_mul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_pi_const, Fintype.card_bool] at htr
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at htr
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  calc 2 * (majoranaVec m x * majoranaVec m y).trace
      = 2 * (⟪x, y⟫_ℝ : ℂ) * (2 ^ m : ℂ) := htr
    _ = 2 * ((2 ^ m : ℂ) * (⟪x, y⟫_ℝ : ℂ)) := by ring

/-- The $2^m$-dimensional maximally entangled bipartite state
$|\psi^+_{2^m}\rangle = 2^{-m/2} \sum_{z \in \{0, 1\}^m} |z\rangle \otimes |z\rangle \in
\mathbb{C}^{2^m} \otimes \mathbb{C}^{2^m}$. -/
noncomputable def maxEntangledState (m : ℕ) :
    EuclideanSpace ℂ ((Fin m → Bool) × (Fin m → Bool)) :=
  WithLp.toLp 2 (fun p : (Fin m → Bool) × (Fin m → Bool) ↦
    if p.1 = p.2 then ((Real.sqrt (2 ^ m) : ℝ)⁻¹ : ℂ) else 0)

/-- Coordinate evaluation of `maxEntangledState m`. -/
@[simp, grind =]
lemma maxEntangledState_ofLp (m : ℕ) (p : (Fin m → Bool) × (Fin m → Bool)) :
    (maxEntangledState m).ofLp p =
      if p.1 = p.2 then ((Real.sqrt (2 ^ m) : ℝ)⁻¹ : ℂ) else 0 :=
  rfl

/-- The maximally entangled state $|\psi^+_{2^m}\rangle$ has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_maxEntangledState (m : ℕ) :
    ‖maxEntangledState m‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsq : ‖maxEntangledState m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_prod_type]
    have hinner (x : Fin m → Bool) :
        (∑ y : Fin m → Bool, ‖(maxEntangledState m).ofLp (x, y)‖ ^ 2) = ((2 : ℝ) ^ m)⁻¹ := by
      rw [Finset.sum_eq_single x]
      · simp only [maxEntangledState_ofLp, ↓reduceIte, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hpos.le]
      · intro y _ hyx
        simp [maxEntangledState_ofLp, Ne.symm hyx]
      · intro hx
        exact (hx (Finset.mem_univ x)).elim
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_pi_const,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (maxEntangledState m)]

/-- Expectation identity for a Kronecker product $A \otimes B$ in the maximally entangled state
$|\psi^+_{2^m}\rangle$:
$\langle \psi^+_{2^m} | A \otimes B | \psi^+_{2^m} \rangle = 2^{-m} \mathrm{tr}(A B^{\mathsf{T}})$.
-/
theorem inner_maxEntangledState_kronecker (m : ℕ)
    (A B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    ⟪maxEntangledState m, Matrix.toEuclideanLin (A ⊗ₖ B) (maxEntangledState m)⟫_ℂ =
      ((2 : ℂ) ^ m)⁻¹ * (A * Bᵀ).trace := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  let c : ℂ := ((Real.sqrt (2 ^ m) : ℝ)⁻¹ : ℂ)
  have hc_sq : c * c = ((2 : ℂ) ^ m)⁻¹ := by
    dsimp [c]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
    push_cast
    rfl
  simp only [PiLp.inner_apply, toEuclideanLin_ofLp_apply, RCLike.inner_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  have hrow (x : Fin m → Bool) :
      (∑ x₂ : Fin m → Bool,
        (∑ y : Fin m → Bool, ∑ y₂ : Fin m → Bool,
          A x y * B x₂ y₂ * (maxEntangledState m).ofLp (y, y₂)) *
          starRingEnd ℂ ((maxEntangledState m).ofLp (x, x₂))) =
      (c * c) * ∑ y : Fin m → Bool, A x y * B x y := by
    rw [Finset.sum_eq_single x]
    · have hstar : starRingEnd ℂ ((maxEntangledState m).ofLp (x, x)) = c := by
        simp [maxEntangledState_ofLp, c]
      rw [hstar]
      have hcol (y : Fin m → Bool) :
          (∑ y₂ : Fin m → Bool, A x y * B x y₂ * (maxEntangledState m).ofLp (y, y₂)) =
          A x y * B x y * c := by
        rw [Finset.sum_eq_single y]
        · simp [maxEntangledState_ofLp, c]
        · intro y₂ _ hy₂
          simp [maxEntangledState_ofLp, Ne.symm hy₂]
        · intro hy
          exact (hy (Finset.mem_univ y)).elim
      simp_rw [hcol]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    · intro x₂ _ hx₂
      simp [maxEntangledState_ofLp, Ne.symm hx₂]
    · intro hx
      exact (hx (Finset.mem_univ x)).elim
  simp_rw [hrow, ← Finset.mul_sum, hc_sq]
  congr 1

/-- Correlation identity for the Majorana observables $\gamma(x)$ and $\overline{\gamma(y)}$ in the
maximally entangled state $|\psi^+_{2^m}\rangle$:
$\langle \psi^+_{2^m} | \gamma(x) \otimes \overline{\gamma(y)} | \psi^+_{2^m} \rangle =
\langle x, y \rangle_{\mathbb{R}}$. -/
theorem inner_maxEntangledState_majoranaVec (m : ℕ)
    (x y : EuclideanSpace ℝ (Fin (2 * m))) :
    ⟪maxEntangledState m,
      Matrix.toEuclideanLin (majoranaVec m x ⊗ₖ (majoranaVec m y).map star)
        (maxEntangledState m)⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  rw [inner_maxEntangledState_kronecker]
  have htrans : ((majoranaVec m y).map star)ᵀ = majoranaVec m y :=
    (majoranaVec_isHermitian m y).eq
  have hpow : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero m two_ne_zero
  rw [htrans, majoranaVec_mul_trace, inv_mul_cancel_left₀ hpow]

/-! ### 2. Tsirelson's Theorem for Continuous-Question XOR Games -/

section Tsirelson

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Helper equivalence indexing the real and imaginary coordinates of `dA × dB` by
`Fin (2 * (Fintype.card dA * Fintype.card dB))`. -/
private noncomputable def complexRealCoordEquiv (dA dB : Type*) [Fintype dA] [Fintype dB] :
    (dA × dB) ⊕ (dA × dB) ≃ Fin (2 * (Fintype.card dA * Fintype.card dB)) :=
  (Fintype.equivFin ((dA × dB) ⊕ (dA × dB))).trans
    (Equiv.cast (by congr 1; simp [Fintype.card_sum, Fintype.card_prod, two_mul]))

/-- Helper embedding viewing a complex vector in `EuclideanSpace ℂ (dA × dB)` as a real vector in
`EuclideanSpace ℝ (Fin (2 * (Fintype.card dA * Fintype.card dB)))`. -/
private noncomputable def complexToRealVec {dA dB : Type*} [Fintype dA] [Fintype dB]
    (v : EuclideanSpace ℂ (dA × dB)) :
    EuclideanSpace ℝ (Fin (2 * (Fintype.card dA * Fintype.card dB))) :=
  WithLp.toLp 2 fun k ↦
    match (complexRealCoordEquiv dA dB).symm k with
    | Sum.inl p => (v.ofLp p).re
    | Sum.inr p => (v.ofLp p).im

/-- Helper lemma: the real inner product of `complexToRealVec u` and `complexToRealVec v` equals
the real part of the complex inner product $\mathrm{Re}\langle u, v \rangle_{\mathbb{C}}$. -/
private lemma inner_complexToRealVec {dA dB : Type*} [Fintype dA] [Fintype dB]
    (u v : EuclideanSpace ℂ (dA × dB)) :
    ⟪complexToRealVec u, complexToRealVec v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.re_sum]
  rw [← Equiv.sum_comp (complexRealCoordEquiv dA dB)]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [complexToRealVec, WithLp.ofLp_toLp, Equiv.symm_apply_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Helper lemma: `complexToRealVec` preserves the Euclidean norm. -/
private lemma norm_complexToRealVec {dA dB : Type*} [Fintype dA] [Fintype dB]
    (u : EuclideanSpace ℂ (dA × dB)) :
    ‖complexToRealVec u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, inner_complexToRealVec]
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) u).symm

/-- Helper lemma: a map into `EuclideanSpace 𝕜 ι` is measurable if each coordinate is measurable. -/
private lemma measurable_toLp_of_coord {α 𝕜 ι : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Finite ι] {f : α → ι → 𝕜}
    (hf : ∀ i, Measurable (fun a ↦ f a i)) :
    Measurable (fun a ↦ (WithLp.toLp 2 (f a) : EuclideanSpace 𝕜 ι)) := by
  have := Fintype.ofFinite ι
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ 𝕜)).measurable.comp (measurable_pi_iff.mpr hf)

/-- **Tsirelson's Theorem, Quantum-to-Vector Direction**: every finite-dimensional quantum strategy
$S = (A, B, |\psi\rangle)$ on measurable question spaces $\mathcal{X}$ and $\mathcal{Y}$ induces a
unit-sphere vector strategy $S_{\mathrm{vec}}$ of dimension $N = 2 d_A d_B \ge 1$ with identical
pointwise correlations $\langle a(x), b(y) \rangle_{\mathbb{R}} =
\mathrm{Re}\langle \psi | A(x) \otimes B(y) | \psi \rangle$. -/
theorem quantumStrategy_to_vectorStrategy {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy X Y dA dB) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (S_vec : VectorStrategy X Y N),
      ∀ (x : X) (y : Y), S_vec.corr x y = S.corr x y := by
  have hne : Nonempty (dA × dB) := by
    by_contra h
    have : IsEmpty (dA × dB) := not_nonempty_iff.mp h
    have h0 : S.ψ = 0 := Subsingleton.elim _ _
    have h1 := S.norm_ψ
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  let N := 2 * (Fintype.card dA * Fintype.card dB)
  have hN : 1 ≤ N := by
    have hpos : 0 < Fintype.card (dA × dB) := Fintype.card_pos_iff.mpr hne
    rw [Fintype.card_prod] at hpos
    omega
  have ha_mem (x : X) :
      complexToRealVec (S.aliceVec x) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_complexToRealVec, S.norm_aliceVec]
  have hb_mem (y : Y) :
      complexToRealVec (S.bobVec y) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_complexToRealVec, S.norm_bobVec]
  have ha_meas :
      Measurable (fun x ↦ (⟨complexToRealVec (S.aliceVec x), ha_mem x⟩ : Sphere N)) := by
    refine Measurable.subtype_mk (measurable_toLp_of_coord fun k ↦ ?_)
    cases h : (complexRealCoordEquiv dA dB).symm k with
    | inl p =>
      simp only [QuantumStrategy.aliceVec_def, toEuclideanLin_ofLp_apply,
        Matrix.kroneckerMap_apply]
      refine Complex.continuous_re.measurable.comp ?_
      exact Finset.measurable_sum Finset.univ fun q _ ↦
        ((S.measurable_A.eval_matrix.mul measurable_const).mul measurable_const)
    | inr p =>
      simp only [QuantumStrategy.aliceVec_def, toEuclideanLin_ofLp_apply,
        Matrix.kroneckerMap_apply]
      refine Complex.continuous_im.measurable.comp ?_
      exact Finset.measurable_sum Finset.univ fun q _ ↦
        ((S.measurable_A.eval_matrix.mul measurable_const).mul measurable_const)
  have hb_meas :
      Measurable (fun y ↦ (⟨complexToRealVec (S.bobVec y), hb_mem y⟩ : Sphere N)) := by
    refine Measurable.subtype_mk (measurable_toLp_of_coord fun k ↦ ?_)
    cases h : (complexRealCoordEquiv dA dB).symm k with
    | inl p =>
      simp only [QuantumStrategy.bobVec_def, toEuclideanLin_ofLp_apply,
        Matrix.kroneckerMap_apply]
      refine Complex.continuous_re.measurable.comp ?_
      exact Finset.measurable_sum Finset.univ fun q _ ↦
        ((measurable_const.mul S.measurable_B.eval_matrix).mul measurable_const)
    | inr p =>
      simp only [QuantumStrategy.bobVec_def, toEuclideanLin_ofLp_apply,
        Matrix.kroneckerMap_apply]
      refine Complex.continuous_im.measurable.comp ?_
      exact Finset.measurable_sum Finset.univ fun q _ ↦
        ((measurable_const.mul S.measurable_B.eval_matrix).mul measurable_const)
  refine ⟨N, hN, ⟨fun x ↦ ⟨complexToRealVec (S.aliceVec x), ha_mem x⟩,
    fun y ↦ ⟨complexToRealVec (S.bobVec y), hb_mem y⟩, ha_meas, hb_meas⟩, fun x y ↦ ?_⟩
  rw [VectorStrategy.corr_apply, S.corr_eq_re_inner_aliceVec_bobVec]
  exact inner_complexToRealVec (S.aliceVec x) (S.bobVec y)

/-- Zero-padding embedding $\mathbb{R}^N \hookrightarrow \mathbb{R}^{2N}$ into the first $N$
coordinates. -/
private noncomputable def padVecToTwoMul (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  WithLp.toLp 2 fun i : Fin (2 * N) ↦ if h : i.val < N then v.ofLp ⟨i.val, h⟩ else 0

/-- Coordinate evaluation of `padVecToTwoMul N v`. -/
private lemma padVecToTwoMul_ofLp (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) (i : Fin (2 * N)) :
    (padVecToTwoMul N v).ofLp i = if h : i.val < N then v.ofLp ⟨i.val, h⟩ else 0 :=
  rfl

/-- Helper lemma: `padVecToTwoMul N` preserves the real inner product. -/
private lemma inner_padVecToTwoMul (N : ℕ) (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪padVecToTwoMul N u, padVecToTwoMul N v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, padVecToTwoMul_ofLp, RCLike.inner_apply, conj_trivial]
  let emb : Fin N ↪ Fin (2 * N) := Fin.castLEEmb (by omega)
  have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin (2 * N))) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [emb, i.isLt]
  · intro i _ hi
    have hnot : ¬ i.val < N := fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [hnot]

/-- Helper lemma: `padVecToTwoMul N` preserves the Euclidean norm. -/
private lemma norm_padVecToTwoMul (N : ℕ) (u : EuclideanSpace ℝ (Fin N)) :
    ‖padVecToTwoMul N u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, inner_padVecToTwoMul, ← norm_eq_sqrt_real_inner]

/-- Reindexing a `QuantumStrategy X Y dA dB` along bijections `eA : dA ≃ dA'` and
`eB : dB ≃ dB'` preserves all correlations. -/
noncomputable def QuantumStrategy.reindex {dA dB dA' dB' : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dA'] [DecidableEq dA'] [Fintype dB'] [DecidableEq dB']
    (S : QuantumStrategy X Y dA dB) (eA : dA ≃ dA') (eB : dB ≃ dB') :
    QuantumStrategy X Y dA' dB' where
  ψ := WithLp.toLp 2 fun p : dA' × dB' ↦ S.ψ.ofLp (eA.symm p.1, eB.symm p.2)
  norm_ψ := by
    have hsq : ‖(WithLp.toLp 2 fun p : dA' × dB' ↦ S.ψ.ofLp (eA.symm p.1, eB.symm p.2) :
        EuclideanSpace ℂ (dA' × dB'))‖ ^ 2 = ‖S.ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp (eA.prodCongr eB).symm (fun p ↦ ‖S.ψ.ofLp p‖ ^ 2)
    rw [S.norm_ψ, one_pow] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 fun p : dA' × dB' ↦
      S.ψ.ofLp (eA.symm p.1, eB.symm p.2) : EuclideanSpace ℂ (dA' × dB'))]
  A x := Matrix.reindex eA eA (S.A x)
  B y := Matrix.reindex eB eB (S.B y)
  measurable_A := Measurable.of_eval_matrix _ fun i j ↦ S.measurable_A.eval_matrix
  measurable_B := Measurable.of_eval_matrix _ fun i j ↦ S.measurable_B.eval_matrix
  isHermitian_A x := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun (S.isHermitian_A x) (eA.symm i)) (eA.symm j)
  sq_A x := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, S.sq_A x, Matrix.submatrix_one_equiv]
  isHermitian_B y := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun (S.isHermitian_B y) (eB.symm i)) (eB.symm j)
  sq_B y := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, S.sq_B y, Matrix.submatrix_one_equiv]

/-- Reindexing a quantum strategy preserves its correlation function `corr`. -/
lemma QuantumStrategy.corr_reindex {dA dB dA' dB' : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dA'] [DecidableEq dA'] [Fintype dB'] [DecidableEq dB']
    (S : QuantumStrategy X Y dA dB) (eA : dA ≃ dA') (eB : dB ≃ dB') (x : X) (y : Y) :
    (S.reindex eA eB).corr x y = S.corr x y := by
  simp only [corr_apply, reindex, PiLp.inner_apply, toEuclideanLin_ofLp_apply,
    RCLike.inner_apply, Matrix.kroneckerMap_apply]
  congr 1
  refine Fintype.sum_equiv (eA.prodCongr eB).symm _ _ fun p ↦ ?_
  congr 1
  refine Fintype.sum_equiv (eA.prodCongr eB).symm _ _ fun q ↦ ?_
  rfl

/-- **Tsirelson's Theorem, Vector-to-Quantum Direction**: every unit-sphere vector strategy
$S = (a, b)$ of dimension $N$ on measurable question spaces $\mathcal{X}$ and $\mathcal{Y}$ induces
a finite-dimensional quantum strategy $S_{\mathrm{q}}$ of local dimension $2^N$ (constructed from
the Majorana observables $\gamma(a(x))$ and $\overline{\gamma(b(y))}$ on the maximally entangled
state $|\psi^+_{2^N}\rangle$) with identical pointwise correlations
$c_{S_{\mathrm{q}}}(x, y) = \langle a(x), b(y) \rangle_{\mathbb{R}}$. -/
theorem vectorStrategy_to_quantumStrategy {N : ℕ} (S : VectorStrategy X Y N) :
    ∃ S_q : QuantumStrategy X Y (Fin (2 ^ N)) (Fin (2 ^ N)),
      ∀ (x : X) (y : Y), S_q.corr x y = S.corr x y := by
  have hpad_sphere (u : Sphere N) :
      ‖padVecToTwoMul N (u : EuclideanSpace ℝ (Fin N))‖ = 1 := by
    rw [norm_padVecToTwoMul, norm_coe_sphere]
  have ha_meas : Measurable (fun x : X ↦
      majoranaVec N (padVecToTwoMul N (S.a x : EuclideanSpace ℝ (Fin N)))) := by
    refine Measurable.of_eval_matrix _ fun u v ↦ ?_
    simp only [majoranaVec_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    refine (Complex.continuous_ofReal.measurable.comp ?_).mul measurable_const
    simp only [padVecToTwoMul, WithLp.ofLp_toLp]
    by_cases hi : i.val < N
    · simp only [hi, ↓reduceDIte]
      exact (PiLp.continuous_ofLp 2 _).measurable.eval.comp
        (measurable_subtype_coe.comp S.measurable_a)
    · simp [hi, measurable_const]
  have hb_meas : Measurable (fun y : Y ↦
      (majoranaVec N (padVecToTwoMul N (S.b y : EuclideanSpace ℝ (Fin N)))).map star) := by
    refine Measurable.of_eval_matrix _ fun u v ↦ ?_
    simp only [Matrix.map_apply, majoranaVec_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Complex.continuous_conj.measurable.comp ?_
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    refine (Complex.continuous_ofReal.measurable.comp ?_).mul measurable_const
    simp only [padVecToTwoMul, WithLp.ofLp_toLp]
    by_cases hi : i.val < N
    · simp only [hi, ↓reduceDIte]
      exact (PiLp.continuous_ofLp 2 _).measurable.eval.comp
        (measurable_subtype_coe.comp S.measurable_b)
    · simp [hi, measurable_const]
  let S_bool : QuantumStrategy X Y (Fin N → Bool) (Fin N → Bool) :=
    { ψ := maxEntangledState N
      norm_ψ := norm_maxEntangledState N
      A := fun x ↦ majoranaVec N (padVecToTwoMul N (S.a x : EuclideanSpace ℝ (Fin N)))
      B := fun y ↦
        (majoranaVec N (padVecToTwoMul N (S.b y : EuclideanSpace ℝ (Fin N)))).map star
      measurable_A := ha_meas
      measurable_B := hb_meas
      isHermitian_A := fun x ↦ majoranaVec_isHermitian N _
      sq_A := fun x ↦ by
        rw [majoranaVec_mul_self, hpad_sphere (S.a x), one_pow, Complex.ofReal_one, one_smul]
      isHermitian_B := fun y ↦ by
        have hH :=
          majoranaVec_isHermitian N (padVecToTwoMul N (S.b y : EuclideanSpace ℝ (Fin N)))
        ext u v
        simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
        have huv := congrFun (congrFun hH v) u
        simp only [Matrix.conjTranspose_apply] at huv
        exact huv.symm
      sq_B := fun y ↦ by
        have hsq : majoranaVec N (padVecToTwoMul N (S.b y : EuclideanSpace ℝ (Fin N))) *
            majoranaVec N (padVecToTwoMul N (S.b y : EuclideanSpace ℝ (Fin N))) = 1 := by
          rw [majoranaVec_mul_self, hpad_sphere (S.b y), one_pow, Complex.ofReal_one, one_smul]
        change (majoranaVec N (padVecToTwoMul N (S.b y : EuclideanSpace ℝ (Fin N)))).map
            (starRingEnd ℂ) *
          (majoranaVec N (padVecToTwoMul N (S.b y : EuclideanSpace ℝ (Fin N)))).map
            (starRingEnd ℂ) = 1
        rw [← Matrix.map_mul, hsq]
        ext u v
        simp [Matrix.one_apply] }
  let e : (Fin N → Bool) ≃ Fin (2 ^ N) :=
    (Fintype.equivFin (Fin N → Bool)).trans (Equiv.cast (by simp))
  refine ⟨S_bool.reindex e e, fun x y ↦ ?_⟩
  rw [QuantumStrategy.corr_reindex, QuantumStrategy.corr_apply]
  dsimp only [S_bool]
  rw [inner_maxEntangledState_majoranaVec, Complex.ofReal_re, inner_padVecToTwoMul,
    VectorStrategy.corr_apply]

/-- Every quantum strategy $S$ on any finite local spaces `dA` and `dB` has bias at most the
optimal vector bias $\beta_{\mathrm{vec}}(G)$. -/
theorem XORGame.quantumBias_le_optVectorBias {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (G : XORGame X Y) (S : QuantumStrategy X Y dA dB) :
    G.quantumBias S ≤ G.optVectorBias := by
  obtain ⟨N, hN, S_vec, hcorr⟩ := quantumStrategy_to_vectorStrategy S
  have hbias : G.quantumBias S = G.vectorBias S_vec := by
    simp only [quantumBias_def, vectorBias_def, hcorr]
  rw [hbias]
  exact G.vectorBias_le_optVectorBias hN S_vec

/-- The set of quantum strategy biases of an XOR game is bounded above by $1$. -/
lemma XORGame.bddAbove_quantumBias (G : XORGame X Y) :
    BddAbove
      {r : ℝ | ∃ (nA nB : ℕ) (S : QuantumStrategy X Y (Fin nA) (Fin nB)), G.quantumBias S = r} :=
  ⟨1, by rintro _ ⟨nA, nB, S, rfl⟩; exact (abs_le.mp (G.abs_quantumBias_le_one S)).2⟩

/-- **Tsirelson's Theorem on Optimal Biases**: for every XOR game $G$ with measurable question
spaces $\mathcal{X}$ and $\mathcal{Y}$, the optimal quantum bias equals the optimal vector bias:
$\beta_{\mathrm{q}}(G) = \beta_{\mathrm{vec}}(G)$. -/
theorem XORGame.optQuantumBias_eq_optVectorBias (G : XORGame X Y) :
    G.optQuantumBias = G.optVectorBias := by
  have hvec_const : Nonempty (VectorStrategy X Y 1) :=
    ⟨{ a := fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩
       b := fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩
       measurable_a := measurable_const
       measurable_b := measurable_const }⟩
  obtain ⟨S0_vec⟩ := hvec_const
  obtain ⟨S0_q, _⟩ := vectorStrategy_to_quantumStrategy S0_vec
  have hne_q : ({r : ℝ | ∃ (nA nB : ℕ) (S : QuantumStrategy X Y (Fin nA) (Fin nB)),
      G.quantumBias S = r}).Nonempty := ⟨G.quantumBias S0_q, 2 ^ 1, 2 ^ 1, S0_q, rfl⟩
  have hne_vec : ({r : ℝ | ∃ (N : ℕ) (_ : 1 ≤ N) (S : VectorStrategy X Y N),
      G.vectorBias S = r}).Nonempty := ⟨G.vectorBias S0_vec, 1, le_rfl, S0_vec, rfl⟩
  apply le_antisymm
  · refine csSup_le hne_q ?_
    rintro _ ⟨nA, nB, S, rfl⟩
    exact G.quantumBias_le_optVectorBias S
  · refine csSup_le hne_vec ?_
    rintro _ ⟨N, _, S_vec, rfl⟩
    obtain ⟨S_q, hcorr⟩ := vectorStrategy_to_quantumStrategy S_vec
    have hbias : G.vectorBias S_vec = G.quantumBias S_q := by
      simp only [vectorBias_def, quantumBias_def, hcorr]
    rw [hbias]
    exact le_csSup G.bddAbove_quantumBias ⟨2 ^ N, 2 ^ N, S_q, rfl⟩

/-- Every quantum strategy $S$ on any finite local spaces `dA` and `dB` has bias at most the
optimal quantum bias $\beta_{\mathrm{q}}(G)$. -/
theorem XORGame.quantumBias_le_optQuantumBias {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (G : XORGame X Y) (S : QuantumStrategy X Y dA dB) :
    G.quantumBias S ≤ G.optQuantumBias := by
  rw [G.optQuantumBias_eq_optVectorBias]
  exact G.quantumBias_le_optVectorBias S

end Tsirelson

end Papers.arxiv_2610_06755
