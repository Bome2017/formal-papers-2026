module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daksh Pandey, "Cryptanalysis of the
   Legendre Pseudorandom Function over Extension Fields", arXiv:2604.04833 (v3),
   https://arxiv.org/abs/2604.04833. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2604_04833.Preliminaries

/-!
# Base-$p$ Polynomial Input Encoding and Periodicity Constraint

This module formalizes Subsection 2.1 of Daksh Pandey's *Cryptanalysis of the Legendre Pseudorandom
Function over Extension Fields* (`arXiv:2604.04833v3`, `main.tex`),
defining the base-$p$ polynomial input encoding $\phi : \mathbb{Z}_{p^r} \to \mathbb{F}_{p^r}$
and proving the periodicity constraint for sequential counter queries
(Proposition 1).

## Main declarations

- **Base-$p$ digits**: `basePDigit`, `basePDigit_def`, `basePDigit_lt`, `basePDigit_mod_pow`,
  `basePDigit_add_pow`, `sum_basePDigit_mul_pow`.
- **Base-$p$ polynomial encoding**: `polyEncode`, `polyEncode_def`,
  `extCoeff_polyEncode`, `polyEncode_zero`, `polyEncode_mod`, `polyEncode_add_pow`,
  `polyEncode_periodic`, `polyEncode_eq_iff_mod_eq`, `polyEncode_injOn_Iio`,
  `polyEncode_bijective_fin`, `polyEncodeZMod`, `polyEncodeZMod_def`, `polyEncodeEquiv`,
  `polyEncodeEquiv_apply`, `polyEncode_deg_one`.
- **Counter-mode keystream and periodicity constraint (Proposition 1)**: `counterKeystream`,
  `counterKeystream_def`, `counterKeystream_mod`, `counterKeystream_add_pow`,
  `counterKeystream_periodic`, `polyEncode_least_period`, `counterKeystream_period_dvd`,
  `periodicity_constraint_wrap`, `periodicity_constraint_collision`.
- **Non-degenerate $\mathbb{F}_9$ witness**: `polyEncode_F9_witness`,
  `counterKeystream_F9_periodic_witness`.

## Source correspondence

- `main.tex` (Subsection 2.1, `arXiv:2604.04833v3`):
  - Definition (`\label{def:encoding}`, "Base-$p$ Polynomial Encoding"): `basePDigit`,
    `sum_basePDigit_mul_pow`, `polyEncode`, `polyEncode_def`, `extCoeff_polyEncode`,
    `polyEncodeZMod`, `polyEncodeEquiv`, `polyEncode_bijective_fin`.
  - Proposition ("Periodicity Constraint"): `polyEncode_periodic`, `polyEncode_least_period`,
    `counterKeystream`, `counterKeystream_periodic`, `counterKeystream_period_dvd`,
    `periodicity_constraint_wrap`, `periodicity_constraint_collision`.
-/

public section

open Polynomial

namespace Papers.arxiv_2604_04833

open scoped Papers.arxiv_2604_04833

/-! ### 1. Base-$p$ Digit Expansion -/

section BasePDigits

/-- The $i$-th base-$p$ digit $d_i(n) = \lfloor n / p^i \rfloor \bmod p$ of a natural number
$n$. -/
def basePDigit (p i n : ℕ) : ℕ :=
  (n / p ^ i) % p

/-- Unfolding lemma for `basePDigit`. -/
theorem basePDigit_def (p i n : ℕ) :
    basePDigit p i n = (n / p ^ i) % p := by
  rfl

/-- Every base-$p$ digit is strictly less than $p$ when $0 < p$. -/
theorem basePDigit_lt {p : ℕ} (hp : 0 < p) (i n : ℕ) :
    basePDigit p i n < p :=
  Nat.mod_lt _ hp

@[simp]
theorem basePDigit_zero_arg (p i : ℕ) :
    basePDigit p i 0 = 0 := by
  simp [basePDigit_def]

/-- For $i < r$, the $i$-th base-$p$ digit of $n$ depends only on $n \bmod p^r$. -/
theorem basePDigit_mod_pow {p r i : ℕ} (hi : i < r) (n : ℕ) :
    basePDigit p i (n % p ^ r) = basePDigit p i n := by
  rw [basePDigit_def, basePDigit_def]
  have hpow : p ^ r = p ^ i * p ^ (r - i) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
  have h1 : r - i = 1 + (r - i - 1) := by omega
  have hdiv : (n % (p ^ i * p ^ (r - i))) / p ^ i = (n / p ^ i) % p ^ (r - i) := by
    rw [Nat.mod_mul_right_div_self]
  rw [hpow, hdiv]
  have hdvd : p ∣ p ^ (r - i) := by
    rw [h1, pow_add, pow_one]
    exact dvd_mul_right p _
  exact Nat.mod_mod_of_dvd (n / p ^ i) hdvd

/-- Adding $p^r$ leaves all base-$p$ digits at positions $i < r$ unchanged. -/
theorem basePDigit_add_pow {p r i : ℕ} (hi : i < r) (n : ℕ) :
    basePDigit p i (n + p ^ r) = basePDigit p i n := by
  rw [← basePDigit_mod_pow hi (n + p ^ r), Nat.add_mod_right, basePDigit_mod_pow hi n]

/-- Truncated base-$p$ expansion identity: $\sum_{i < r} d_i(n)\, p^i = n \bmod p^r$. -/
theorem sum_basePDigit_mul_pow (p r n : ℕ) :
    ∑ i : Fin r, basePDigit p (i : ℕ) n * p ^ (i : ℕ) = n % p ^ r := by
  induction r with
  | zero =>
    simp [Nat.mod_one]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, basePDigit_def]
    have hmod : n % p ^ (r + 1) = n % p ^ r + p ^ r * ((n / p ^ r) % p) := by
      rw [pow_succ, Nat.mod_mul]
    rw [hmod, mul_comm (p ^ r)]

/-- Uniqueness of base-$p$ digits modulo $p^r$: two integers have the same first $r$ base-$p$
digits if and only if they are congruent modulo $p^r$. -/
theorem basePDigit_eq_iff_mod_eq (p r m n : ℕ) :
    (∀ i : Fin r, basePDigit p (i : ℕ) m = basePDigit p (i : ℕ) n) ↔ m % p ^ r = n % p ^ r := by
  constructor
  · intro h
    rw [← sum_basePDigit_mul_pow p r m, ← sum_basePDigit_mul_pow p r n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h i]
  · intro h i
    rw [← basePDigit_mod_pow i.isLt m, ← basePDigit_mod_pow i.isLt n, h]

end BasePDigits

/-! ### 2. Base-$p$ Polynomial Encoding -/

section PolyEncode

/-- **Base-$p$ Polynomial Encoding**: maps a natural number $n$ with
base-$p$ digits $d_0, \dots, d_{r-1}$ to $\sum_{i=0}^{r-1} d_i x^i \in \mathbb{F}_{p^r}$. -/
noncomputable def polyEncode (p : ℕ) (I : (ZMod p)[X]) (r n : ℕ) : ExtField p I :=
  ∑ i : Fin r, algebraMap (ZMod p) (ExtField p I) ((basePDigit p (i : ℕ) n : ℕ) : ZMod p) *
    (extGen p : ExtField p I) ^ (i : ℕ)

/-- Unfolding lemma for `polyEncode`. -/
theorem polyEncode_def (p : ℕ) (I : (ZMod p)[X]) (r n : ℕ) :
    polyEncode p I r n =
      ∑ i : Fin r, algebraMap (ZMod p) (ExtField p I) ((basePDigit p (i : ℕ) n : ℕ) : ZMod p) *
        (extGen p : ExtField p I) ^ (i : ℕ) := by
  rfl

/-- The $i$-th polynomial coefficient of `polyEncode p I r n` is the $i$-th base-$p$ digit
$d_i(n) \in \mathbb{F}_p$. -/
@[simp]
theorem extCoeff_polyEncode {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (n : ℕ) (i : Fin r) :
    extCoeff hI hr (polyEncode p I r n) i = ((basePDigit p (i : ℕ) n : ℕ) : ZMod p) := by
  rw [polyEncode_def, extCoeff_sum]

@[simp]
theorem polyEncode_zero (p : ℕ) (I : (ZMod p)[X]) (r : ℕ) :
    polyEncode p I r 0 = 0 := by
  simp [polyEncode_def]

/-- `polyEncode p I r` depends only on $n \bmod p^r$. -/
@[simp]
theorem polyEncode_mod (p : ℕ) (I : (ZMod p)[X]) (r n : ℕ) :
    polyEncode p I r (n % p ^ r) = polyEncode p I r n := by
  rw [polyEncode_def, polyEncode_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basePDigit_mod_pow i.isLt n]

/-- Adding $p^r$ leaves `polyEncode p I r` unchanged. -/
@[simp]
theorem polyEncode_add_pow (p : ℕ) (I : (ZMod p)[X]) (r n : ℕ) :
    polyEncode p I r (n + p ^ r) = polyEncode p I r n := by
  rw [← polyEncode_mod, Nat.add_mod_right, polyEncode_mod]

/-- The polynomial encoding $n \mapsto X_n$ is periodic with period $p^r$. -/
theorem polyEncode_periodic (p : ℕ) (I : (ZMod p)[X]) (r : ℕ) :
    Function.Periodic (polyEncode p I r) (p ^ r) :=
  fun n ↦ polyEncode_add_pow p I r n

/-- Two natural numbers encode to the same field element in $\mathbb{F}_{p^r}$ if and only if they
are congruent modulo $p^r$. -/
theorem polyEncode_eq_iff_mod_eq {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (m n : ℕ) :
    polyEncode p I r m = polyEncode p I r n ↔ m % p ^ r = n % p ^ r := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  constructor
  · intro h
    rw [← basePDigit_eq_iff_mod_eq]
    intro i
    have hcoeff := congrArg (fun A ↦ extCoeff hI hr A i) h
    rw [extCoeff_polyEncode hI hr m i, extCoeff_polyEncode hI hr n i] at hcoeff
    have hval := congrArg ZMod.val hcoeff
    rw [ZMod.val_natCast_of_lt (basePDigit_lt hp _ m),
      ZMod.val_natCast_of_lt (basePDigit_lt hp _ n)] at hval
    exact hval
  · intro h
    rw [← polyEncode_mod p I r m, ← polyEncode_mod p I r n, h]

/-- The encoding `polyEncode p I r` is injective on $[0, p^r - 1]$. -/
theorem polyEncode_injOn_Iio {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) :
    Set.InjOn (polyEncode p I r) (Set.Iio (p ^ r)) := by
  intro m hm n hn hmn
  rw [Set.mem_Iio] at hm hn
  rw [polyEncode_eq_iff_mod_eq hI hr, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at hmn
  exact hmn

/-- The encoding `polyEncode p I r` restricts to a bijection $\mathrm{Fin}(p^r) \to
\mathbb{F}_{p^r}$. -/
theorem polyEncode_bijective_fin {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X]) [Fact (Irreducible I)]
    {r : ℕ} (hr : I.natDegree = r) :
    Function.Bijective (fun n : Fin (p ^ r) ↦ polyEncode p I r (n : ℕ)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro m n hmn
    exact Fin.ext (polyEncode_injOn_Iio Fact.out hr m.isLt n.isLt hmn)
  · rw [Fintype.card_fin, card_extField Fact.out hr]

/-- The encoding map $\phi : \mathbb{Z}_{p^r} \to \mathbb{F}_{p^r}$ of Definition
`\label{def:encoding}` on `ZMod (p ^ r)`. -/
noncomputable def polyEncodeZMod (p : ℕ) (I : (ZMod p)[X]) (r : ℕ) (n : ZMod (p ^ r)) :
    ExtField p I :=
  polyEncode p I r n.val

/-- Unfolding lemma for `polyEncodeZMod`. -/
theorem polyEncodeZMod_def (p : ℕ) (I : (ZMod p)[X]) (r : ℕ) (n : ZMod (p ^ r)) :
    polyEncodeZMod p I r n = polyEncode p I r n.val := by
  rfl

/-- Compatibility of `polyEncodeZMod` with natural-number coercion into $\mathbb{Z}_{p^r}$. -/
@[simp]
theorem polyEncodeZMod_natCast {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X]) (r n : ℕ) :
    polyEncodeZMod p I r (n : ZMod (p ^ r)) = polyEncode p I r n := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  rw [polyEncodeZMod_def, ZMod.val_natCast, polyEncode_mod]

/-- Bijective equivalence $\phi : \mathbb{Z}_{p^r} \simeq \mathbb{F}_{p^r}$ induced by base-$p$
polynomial encoding. -/
noncomputable def polyEncodeEquiv {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X]) [Fact (Irreducible I)]
    {r : ℕ} (hr : I.natDegree = r) : ZMod (p ^ r) ≃ ExtField p I := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  refine Equiv.ofBijective (polyEncodeZMod p I r) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro a b hab
    rw [polyEncodeZMod_def, polyEncodeZMod_def, polyEncode_eq_iff_mod_eq Fact.out hr,
      Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at hab
    exact ZMod.val_injective (p ^ r) hab
  · rw [ZMod.card, card_extField Fact.out hr]

@[simp]
theorem polyEncodeEquiv_apply {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X]) [Fact (Irreducible I)]
    {r : ℕ} (hr : I.natDegree = r) (n : ZMod (p ^ r)) :
    polyEncodeEquiv I hr n = polyEncodeZMod p I r n := by
  rfl

/-- For degree $r = 1$, base-$p$ polynomial encoding reduces to the canonical scalar embedding
$\mathbb{N} \to \mathbb{F}_p \hookrightarrow \mathbb{F}_p[x]/(I(x))$. -/
theorem polyEncode_deg_one (p : ℕ) (I : (ZMod p)[X]) (n : ℕ) :
    polyEncode p I 1 n = algebraMap (ZMod p) (ExtField p I) (n : ZMod p) := by
  rw [polyEncode_def, Fin.sum_univ_one]
  simp [basePDigit_def, ZMod.natCast_mod]

end PolyEncode

/-! ### 3. Counter-Mode Keystream and Periodicity Constraint -/

section PeriodicityConstraint

/-- Sequential counter-mode Legendre PRF keystream $S(n) = \mathrm{PRF}_K(X_n)$ over
$\mathbb{F}_{p^r}$. -/
noncomputable def counterKeystream (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (r : ℕ) (K : ExtField p I) (n : ℕ) : Fin 2 :=
  legendrePRF (ExtField p I) K (polyEncode p I r n)

/-- Unfolding lemma for `counterKeystream`. -/
theorem counterKeystream_def (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X]) [Fact (Irreducible I)]
    (r : ℕ) (K : ExtField p I) (n : ℕ) :
    counterKeystream p I r K n = legendrePRF (ExtField p I) K (polyEncode p I r n) := by
  rfl

@[simp]
theorem counterKeystream_mod (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X]) [Fact (Irreducible I)]
    (r : ℕ) (K : ExtField p I) (n : ℕ) :
    counterKeystream p I r K (n % p ^ r) = counterKeystream p I r K n := by
  rw [counterKeystream_def, counterKeystream_def, polyEncode_mod]

@[simp]
theorem counterKeystream_add_pow (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X]) [Fact (Irreducible I)]
    (r : ℕ) (K : ExtField p I) (n : ℕ) :
    counterKeystream p I r K (n + p ^ r) = counterKeystream p I r K n := by
  rw [counterKeystream_def, counterKeystream_def, polyEncode_add_pow]

/-- **Periodicity of the Counter-Mode Keystream**: the sequential keystream $n \mapsto
\mathrm{PRF}_K(X_n)$ is perfectly periodic with period $p^r$. -/
theorem counterKeystream_periodic (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X]) [Fact (Irreducible I)]
    (r : ℕ) (K : ExtField p I) :
    Function.Periodic (counterKeystream p I r K) (p ^ r) :=
  fun n ↦ counterKeystream_add_pow p I r K n

/-- No positive integer $T < p^r$ is a period of the input sequence `polyEncode p I r`; thus
$p^r$ is the exact least positive period of $n \mapsto X_n$. -/
theorem polyEncode_least_period {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) {T : ℕ} (hT_pos : 0 < T)
    (hper : Function.Periodic (polyEncode p I r) T) :
    p ^ r ≤ T := by
  by_contra hlt
  push Not at hlt
  have h0 : polyEncode p I r (0 + T) = polyEncode p I r 0 := hper 0
  rw [zero_add, polyEncode_eq_iff_mod_eq hI hr, Nat.mod_eq_of_lt hlt, Nat.zero_mod] at h0
  omega

/-- Every positive period of a $p^r$-periodic sequence divides $p^r$ when chosen minimal: if $T$ is
the least positive period of `counterKeystream p I r K`, then $T \mid p^r$ and $T \leq p^r$. -/
theorem counterKeystream_period_dvd {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (K : ExtField p I) {T : ℕ} (hT_pos : 0 < T)
    (hT_per : Function.Periodic (counterKeystream p I r K) T)
    (hT_min : ∀ T' : ℕ, 0 < T' → Function.Periodic (counterKeystream p I r K) T' → T ≤ T') :
    T ∣ p ^ r ∧ T ≤ p ^ r := by
  have hpr_pos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hT_le : T ≤ p ^ r := hT_min (p ^ r) hpr_pos (counterKeystream_periodic p I r K)
  refine ⟨?_, hT_le⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hrem
  have hrem_pos : 0 < p ^ r % T := Nat.pos_of_ne_zero hrem
  have hrem_lt : p ^ r % T < T := Nat.mod_lt (p ^ r) hT_pos
  have hrem_per : Function.Periodic (counterKeystream p I r K) (p ^ r % T) := by
    intro n
    have hq : ∀ m q : ℕ,
        counterKeystream p I r K (m + q * T) = counterKeystream p I r K m := by
      intro m q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, ← add_assoc, hT_per, ih]
    have hsplit : n + p ^ r % T + (p ^ r / T) * T = n + p ^ r := by
      have hdiv := Nat.div_add_mod (p ^ r) T
      rw [mul_comm (p ^ r / T) T]
      omega
    calc
      counterKeystream p I r K (n + p ^ r % T)
          = counterKeystream p I r K (n + p ^ r % T + (p ^ r / T) * T) :=
              (hq (n + p ^ r % T) (p ^ r / T)).symm
      _ = counterKeystream p I r K (n + p ^ r) := by rw [hsplit]
      _ = counterKeystream p I r K n := counterKeystream_add_pow p I r K n
  have hle := hT_min (p ^ r % T) hrem_pos hrem_per
  omega

/-- **Periodicity Constraint (Wrap-Around at $M \geq p^r$)**: if $M \geq p^r$, the $p^r$-th query
wraps silently to $X_{p^r} = X_0 = 0$ and the keystream is $p^r$-periodic with maximum minimal
period $p^r$. -/
theorem periodicity_constraint_wrap {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r M : ℕ} (hM : p ^ r ≤ M) (K : ExtField p I) :
    p ^ r ∈ Finset.Icc 1 M ∧
      polyEncode p I r (p ^ r) = 0 ∧
      counterKeystream p I r K (p ^ r) = counterKeystream p I r K 0 ∧
      Function.Periodic (counterKeystream p I r K) (p ^ r) := by
  have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p (Fact.out : p.Prime).pos
  refine ⟨Finset.mem_Icc.mpr ⟨hpr_pos, hM⟩, ?_, ?_, counterKeystream_periodic p I r K⟩
  · simpa using polyEncode_add_pow p I r 0
  · simpa using counterKeystream_add_pow p I r K 0

/-- **Periodicity Constraint (Repeated Outputs for $M > p^r$)**: when $M > p^r$, there exist
distinct indices $n_1 < n_2$ in $\{0, \dots, M - 1\}$ with identical encoded inputs and identical
keystream outputs. -/
theorem periodicity_constraint_collision {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r M : ℕ} (hM : p ^ r < M) (K : ExtField p I) :
    ∃ n₁ n₂ : ℕ, n₁ < n₂ ∧ n₂ < M ∧
      polyEncode p I r n₁ = polyEncode p I r n₂ ∧
      counterKeystream p I r K n₁ = counterKeystream p I r K n₂ := by
  refine ⟨0, p ^ r, pow_pos (Fact.out : p.Prime).pos r, hM, ?_, ?_⟩
  · simpa using (polyEncode_add_pow p I r 0).symm
  · simpa using (counterKeystream_add_pow p I r K 0).symm

end PeriodicityConstraint

/-! ### 4. Non-Degenerate Witness over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ -/

section WitnessF9

/-- Concrete evaluation of `polyEncode` in $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$: $X_0 = 0$,
$X_1 = 1$, $X_3 = x$, $X_4 = x + 1$, and $X_9 = 0 = X_0$. -/
theorem polyEncode_F9_witness :
    polyEncode 3 (X ^ 2 + 1) 2 0 = 0 ∧
      polyEncode 3 (X ^ 2 + 1) 2 1 = 1 ∧
      polyEncode 3 (X ^ 2 + 1) 2 3 = extGen 3 ∧
      polyEncode 3 (X ^ 2 + 1) 2 4 = extGen 3 + 1 ∧
      polyEncode 3 (X ^ 2 + 1) 2 9 = 0 := by
  refine ⟨polyEncode_zero 3 (X ^ 2 + 1) 2, ?_, ?_, ?_, ?_⟩
  · rw [polyEncode_def, Fin.sum_univ_two]
    simp [basePDigit_def]
  · rw [polyEncode_def, Fin.sum_univ_two]
    simp [basePDigit_def]
  · rw [polyEncode_def, Fin.sum_univ_two]
    simp [basePDigit_def, add_comm]
  · simpa using polyEncode_add_pow 3 (X ^ 2 + 1) 2 0

/-- Concrete periodicity witness in $\mathbb{F}_9$: for key $K = 1$, the keystream evaluates to
`1` at $n = 3$ ($X_3 = x$, $X_3 + 1 = x + 1$) and repeats identically at $n = 12 = 3 + 3^2$. -/
theorem counterKeystream_F9_periodic_witness :
    counterKeystream 3 (X ^ 2 + 1) 2 1 3 = 1 ∧
      counterKeystream 3 (X ^ 2 + 1) 2 1 12 = 1 := by
  have h3 : counterKeystream 3 (X ^ 2 + 1) 2 1 3 = 1 := by
    rw [counterKeystream_def, polyEncode_F9_witness.2.2.1]
    exact legendrePRF_F9_witness.2.1
  refine ⟨h3, ?_⟩
  rw [show (12 : ℕ) = 3 + 3 ^ 2 by decide, counterKeystream_add_pow, h3]

end WitnessF9

end Papers.arxiv_2604_04833
