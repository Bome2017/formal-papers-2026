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

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2604_04833.Preliminaries

/-!
# Active Cryptanalysis via Geometric Sequences

This module formalizes Subsection 4.1 and the algebraic key-extraction mechanism of Subsection 4.2
of Daksh Pandey's *Cryptanalysis of the Legendre Pseudorandom Function over Extension Fields*
(`arXiv:2604.04833v3`, `main.tex`), establishing multiplicative
homomorphism of geometric query sequences and deterministic table-collision key recovery for the
single-degree ($d = 1$) Legendre PRF over finite extension fields
$\mathbb{F}_{p^r} = \mathbb{F}_p[x]/(I(x))$ under standard Lean axioms.

## Main declarations

- **Geometric query sequences, discrete logarithms & $K = 0$ completeness**:
  `exists_primitiveRoot_of_finiteField`, `exists_primitiveRoot_extField`, `geomQuery`,
  `geomQuery_def`, `geomQuery_periodic_of_isPrimitiveRoot`, `geomQuery_mod_of_isPrimitiveRoot`,
  `geomQuery_periodic`, `existsUnique_discreteLog`, `existsUnique_discreteLog_inv`,
  `genLegendre_primitiveRoot_eq_neg_one`, `genLegendre_primitiveRoot_pow`,
  `prfBit_primitiveRoot_pow`, `legendrePRF_geomQuery_zero_key`,
  `legendrePRF_geomQuery_zero_key_extField`.
- **Factoring identity**:
  `referencePRF`, `referencePRF_def`, `referencePRF_periodic`, `referencePRF_periodic_extField`,
  `referencePRF_mod_of_isPrimitiveRoot`, `geomQuery_add_key_eq_key_mul`,
  `factoringIdentity_symbol`, `factoringIdentity_extField`, `factoringIdentity_prfBit_pos`,
  `factoringIdentity_prfBit_neg`, `factoringIdentity_prfBit`.
- **Geometric windows & deterministic collision recovery**:
  `bitComplement`, `bitComplement_def`, `bitComplement_apply`, `bitComplement_bitComplement`,
  `bitComplement_injective`, `geomWindow`, `geomWindow_def`, `geomWindow_apply`,
  `geomWindow_periodic`, `refWindow`, `refWindow_def`, `refWindow_apply`, `refWindow_periodic`,
  `geomWindow_eq_refWindow`, `geomWindow_eq_bitComplement_refWindow`, `activeKeyRecover`,
  `activeKeyRecover_def`, `activeKeyRecover_eq_key`, `activeKeyRecovery_collision`,
  `activeKeyRecovery_collision_extField`.

## Source correspondence

- `main.tex` (Section 4, `arXiv:2604.04833v3`):
  - Subsection 4.1 ("Multiplicative Homomorphism over $\mathbb{F}_{p^r}^*$"):
    `exists_primitiveRoot_extField`, `geomQuery`, `geomQuery_periodic`,
    `existsUnique_discreteLog_inv`, `legendrePRF_geomQuery_zero_key`, `referencePRF`,
    `factoringIdentity_symbol`, `factoringIdentity_extField`,
    `factoringIdentity_prfBit`.
  - Subsection 4.2 ("Geometric Table Collision Attack", deterministic window alignment and
    inversion extraction in `\label{thm:active}`):
    `geomWindow`, `refWindow`, `bitComplement`, `geomWindow_eq_refWindow`,
    `geomWindow_eq_bitComplement_refWindow`, `activeKeyRecover`, `activeKeyRecover_eq_key`,
    `activeKeyRecovery_collision`, `activeKeyRecovery_collision_extField`.
-/

public section

open Polynomial

namespace Papers.arxiv_2604_04833

open scoped Papers.arxiv_2604_04833

/-! ### 1. Geometric Query Sequence, Discrete Logarithms, and $K = 0$ Completeness -/

section GeometricSetup

/-- Every finite field $F$ admits a primitive root of order $|F| - 1$ generating $F^\times$. -/
theorem exists_primitiveRoot_of_finiteField (F : Type*) [Field F] [Fintype F] :
    ∃ g : F, IsPrimitiveRoot g (Fintype.card F - 1) := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf u = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units]
  refine ⟨(u : F), IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  rw [IsPrimitiveRoot.iff_orderOf]
  exact hord

/-- For any prime $p$ and irreducible polynomial $I \in \mathbb{F}_p[x]$ of degree $r$, the
extension field $\mathbb{F}_{p^r} = \mathbb{F}_p[x]/(I(x))$ admits a primitive generator
$g \in \mathbb{F}_{p^r}^\times$ of order $p^r - 1$. -/
theorem exists_primitiveRoot_extField {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r) :
    ∃ g : ExtField p I, IsPrimitiveRoot g (p ^ r - 1) := by
  obtain ⟨g, hg⟩ := exists_primitiveRoot_of_finiteField (ExtField p I)
  rw [card_extField (Fact.out : Irreducible I) hr] at hg
  exact ⟨g, hg⟩

/-- The $i$-th geometric query element $X_i = g^i$ in a monoid $F$. -/
def geomQuery (F : Type*) [Monoid F] (g : F) (i : ℕ) : F :=
  g ^ i

/-- Unfolding lemma for `geomQuery`. -/
theorem geomQuery_def (F : Type*) [Monoid F] (g : F) (i : ℕ) :
    geomQuery F g i = g ^ i := by
  rfl

@[simp]
theorem geomQuery_zero (F : Type*) [Monoid F] (g : F) :
    geomQuery F g 0 = 1 := by
  rw [geomQuery_def, pow_zero]

@[simp]
theorem geomQuery_one (F : Type*) [Monoid F] (g : F) :
    geomQuery F g 1 = g := by
  rw [geomQuery_def, pow_one]

@[simp]
theorem geomQuery_add (F : Type*) [Monoid F] (g : F) (i j : ℕ) :
    geomQuery F g (i + j) = geomQuery F g i * geomQuery F g j := by
  rw [geomQuery_def, geomQuery_def, geomQuery_def, pow_add]

/-- Periodicity of `geomQuery` under a primitive $n$-th root of unity. -/
theorem geomQuery_periodic_of_isPrimitiveRoot {F : Type*} [CommMonoid F] {g : F} {n : ℕ}
    (hg : IsPrimitiveRoot g n) (i : ℕ) :
    geomQuery F g (i + n) = geomQuery F g i := by
  rw [geomQuery_def, geomQuery_def, pow_add, hg.pow_eq_one, mul_one]

/-- Reduction of `geomQuery` exponents modulo $n$ for a primitive $n$-th root of unity. -/
theorem geomQuery_mod_of_isPrimitiveRoot {F : Type*} [CommMonoid F] {g : F} {n : ℕ}
    (hg : IsPrimitiveRoot g n) (i : ℕ) :
    geomQuery F g (i % n) = geomQuery F g i := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp
  · conv_rhs => rw [← Nat.div_add_mod i n, geomQuery_def, pow_add, pow_mul, hg.pow_eq_one,
      one_pow, one_mul, ← geomQuery_def]

/-- Periodicity of the geometric query sequence $X_i = g^i$ over $\mathbb{F}_{p^r}$ with period
$p^r - 1$ for any nonzero element $g \in \mathbb{F}_{p^r}^\times$. -/
theorem geomQuery_periodic {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : g ≠ 0) (i : ℕ) :
    geomQuery (ExtField p I) g (i + (p ^ r - 1)) = geomQuery (ExtField p I) g i := by
  have hpow : g ^ (p ^ r - 1) = 1 := by
    rw [← card_extField (Fact.out : Irreducible I) hr]
    exact FiniteField.pow_card_sub_one_eq_one g hg
  rw [geomQuery_def, geomQuery_def, pow_add, hpow, mul_one]

/-- Existence and uniqueness of the discrete logarithm of any nonzero element $A \in F^\times$
with respect to a primitive generator $g$ of order $|F| - 1$. -/
theorem existsUnique_discreteLog {F : Type*} [Field F] [Fintype F] {g : F}
    (hg : IsPrimitiveRoot g (Fintype.card F - 1)) {A : F} (hA : A ≠ 0) :
    ∃! j : ℕ, j < Fintype.card F - 1 ∧ g ^ j = A := by
  have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have _ : NeZero (Fintype.card F - 1) := ⟨Nat.ne_of_gt hpos⟩
  have hpow : A ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one A hA
  obtain ⟨j, hj_lt, hj_eq⟩ := hg.eq_pow_of_pow_eq_one hpow
  refine ⟨j, ⟨hj_lt, hj_eq⟩, ?_⟩
  rintro j' ⟨hj'_lt, hj'_eq⟩
  exact hg.pow_inj hj'_lt hj_lt (hj'_eq.trans hj_eq.symm)

/-- Discrete logarithm of $K^{-1}$ with respect to a primitive generator $g$ of $F^\times$: for
any nonzero $K \in F$, there exists a unique exponent $j < |F| - 1$ such that $g^j = K^{-1}$. -/
theorem existsUnique_discreteLog_inv {F : Type*} [Field F] [Fintype F] {g : F}
    (hg : IsPrimitiveRoot g (Fintype.card F - 1)) {K : F} (hK : K ≠ 0) :
    ∃! j : ℕ, j < Fintype.card F - 1 ∧ g ^ j = K⁻¹ :=
  existsUnique_discreteLog hg (inv_ne_zero hK)

/-- In any finite field $F$ of odd characteristic, every primitive $(|F| - 1)$-th root of unity
$g$ is a quadratic non-residue, so its generalized Legendre symbol is $-1$. -/
theorem genLegendre_primitiveRoot_eq_neg_one {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {g : F} (hg : IsPrimitiveRoot g (Fintype.card F - 1)) :
    genLegendre F g = -1 := by
  rw [genLegendre_eq_neg_one_iff]
  rintro ⟨y, rfl⟩
  have hmod : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  set k := (Fintype.card F - 1) / 2
  have hk_pos : 0 < k := by omega
  have h2k : Fintype.card F - 1 = 2 * k := by omega
  have hy : y ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hg
    exact hg.ne_zero (by omega) rfl
  have hgk : (y * y) ^ k = 1 := by
    calc
      (y * y) ^ k = (y ^ 2) ^ k := by rw [sq]
      _ = y ^ (Fintype.card F - 1) := by rw [← pow_mul, ← h2k]
      _ = 1 := FiniteField.pow_card_sub_one_eq_one y hy
  have hdvd : Fintype.card F - 1 ∣ k := hg.dvd_of_pow_eq_one k hgk
  have hle : Fintype.card F - 1 ≤ k := Nat.le_of_dvd hk_pos hdvd
  omega

/-- Along powers of a primitive generator $g$ of $F^\times$ in odd characteristic, the
generalized Legendre symbol alternates strictly as $L(g^i) = (-1)^i$. -/
theorem genLegendre_primitiveRoot_pow {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {g : F} (hg : IsPrimitiveRoot g (Fintype.card F - 1)) (i : ℕ) :
    genLegendre F (g ^ i) = (-1) ^ i := by
  rw [genLegendre_pow, genLegendre_primitiveRoot_eq_neg_one hchar hg]

/-- Along powers of a primitive generator $g$ of $F^\times$ in odd characteristic, `prfBit`
alternates with period $2$: `0` at even exponents and `1` at odd exponents. -/
theorem prfBit_primitiveRoot_pow {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {g : F} (hg : IsPrimitiveRoot g (Fintype.card F - 1)) (i : ℕ) :
    prfBit F (g ^ i) = if i % 2 = 0 then 0 else 1 := by
  have hsym := genLegendre_primitiveRoot_pow hchar hg i
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hi
    have hpos1 : genLegendre F (g ^ i) = 1 := by
      rw [hsym, hk, pow_mul]
      norm_num
    simp only [hi, ↓reduceIte]
    exact (prfBit_eq_zero_iff F _).mpr (Or.inr hpos1)
  · have hne2 : i % 2 ≠ 0 := by omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, i = 2 * k + 1 := ⟨i / 2, by omega⟩
    have hneg1 : genLegendre F (g ^ i) = -1 := by
      rw [hsym, hk, Odd.neg_one_pow ⟨k, rfl⟩]
    simp only [hne2, ↓reduceIte]
    exact (prfBit_eq_one_iff F _).mpr hneg1

/-- Degenerate zero-key completeness on geometric queries: for $K = 0$ over any finite field $F$
of odd characteristic and primitive generator $g$ of $F^\times$, the geometric keystream
$\mathrm{PRF}_0(g^i)$ is the alternating sequence `if i % 2 = 0 then 0 else 1`. -/
theorem legendrePRF_geomQuery_zero_key {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {g : F} (hg : IsPrimitiveRoot g (Fintype.card F - 1)) (i : ℕ) :
    legendrePRF F 0 (g ^ i) = if i % 2 = 0 then 0 else 1 := by
  rw [legendrePRF_def, add_zero]
  exact prfBit_primitiveRoot_pow hchar hg i

/-- Extension-field zero-key completeness: over $\mathbb{F}_{p^r}$ with odd prime $p \neq 2$ and
primitive generator $g$ of order $p^r - 1$, $\mathrm{PRF}_0(g^i)$ alternates strictly as
`if i % 2 = 0 then 0 else 1`. -/
theorem legendrePRF_geomQuery_zero_key_extField {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {I : (ZMod p)[X]} [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1)) (i : ℕ) :
    legendrePRF (ExtField p I) 0 (g ^ i) = if i % 2 = 0 then 0 else 1 := by
  have hchar : ringChar (ExtField p I) ≠ 2 := by
    rw [ringChar.eq (ExtField p I) p]
    exact hp2
  have hg' : IsPrimitiveRoot g (Fintype.card (ExtField p I) - 1) := by
    rwa [card_extField (Fact.out : Irreducible I) hr]
  exact legendrePRF_geomQuery_zero_key hchar hg' i

end GeometricSetup

/-! ### 2. Factoring Identity of the Legendre PRF -/

section FactoringIdentity

/-- The universal, keyless reference sequence $L_0(m) = \mathrm{PRF}(g^m + 1)$ over a finite
field $F$. -/
noncomputable def referencePRF (F : Type*) [Field F] [Fintype F] (g : F) (m : ℕ) : Fin 2 :=
  prfBit F (g ^ m + 1)

/-- Unfolding lemma for `referencePRF`. -/
theorem referencePRF_def (F : Type*) [Field F] [Fintype F] (g : F) (m : ℕ) :
    referencePRF F g m = prfBit F (g ^ m + 1) := by
  rfl

/-- Periodicity of `referencePRF F g` with period $|F| - 1$ for any nonzero $g \in F^\times$. -/
theorem referencePRF_periodic (F : Type*) [Field F] [Fintype F] {g : F} (hg : g ≠ 0) (m : ℕ) :
    referencePRF F g (m + (Fintype.card F - 1)) = referencePRF F g m := by
  rw [referencePRF_def, referencePRF_def, pow_add,
    FiniteField.pow_card_sub_one_eq_one g hg, mul_one]

/-- Periodicity of `referencePRF` over $\mathbb{F}_{p^r}$ with period $p^r - 1$. -/
theorem referencePRF_periodic_extField {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : g ≠ 0) (m : ℕ) :
    referencePRF (ExtField p I) g (m + (p ^ r - 1)) = referencePRF (ExtField p I) g m := by
  have h := referencePRF_periodic (ExtField p I) hg m
  rwa [card_extField (Fact.out : Irreducible I) hr] at h

/-- Reduction of `referencePRF` exponents modulo $n$ for a primitive $n$-th root of unity. -/
theorem referencePRF_mod_of_isPrimitiveRoot (F : Type*) [Field F] [Fintype F] {g : F} {n : ℕ}
    (hg : IsPrimitiveRoot g n) (m : ℕ) :
    referencePRF F g (m % n) = referencePRF F g m := by
  rw [referencePRF_def, referencePRF_def, ← geomQuery_def F g (m % n), ← geomQuery_def F g m,
    geomQuery_mod_of_isPrimitiveRoot hg m]

private theorem pow_add_key_eq_key_mul {F : Type*} [Field F] (g : F) {K : F} (hK : K ≠ 0)
    {j : ℕ} (hj : g ^ j = K⁻¹) (i : ℕ) :
    g ^ i + K = K * (g ^ (i + j) + 1) := by
  calc
    g ^ i + K = 1 * g ^ i + K := by rw [one_mul]
    _ = (K * K⁻¹) * g ^ i + K * 1 := by rw [mul_inv_cancel₀ hK, mul_one]
    _ = K * (g ^ i * g ^ j + 1) := by rw [hj]; ring
    _ = K * (g ^ (i + j) + 1) := by rw [pow_add]

/-- Multiplicative factoring of the shifted geometric query $X_i + K = K \cdot (X_{i+j} + 1)$
whenever $K \neq 0$ and $g^j = K^{-1}$. -/
theorem geomQuery_add_key_eq_key_mul {F : Type*} [Field F] (g : F) {K : F} (hK : K ≠ 0)
    {j : ℕ} (hj : g ^ j = K⁻¹) (i : ℕ) :
    geomQuery F g i + K = K * (geomQuery F g (i + j) + 1) := by
  rw [geomQuery_def, geomQuery_def]
  exact pow_add_key_eq_key_mul g hK hj i

/-- **Factoring Identity of the Generalized Legendre Symbol**: for any nonzero key
$K \in F^\times$ and exponent $j$ with $g^j = K^{-1}$, the symbol $L(g^i + K)$ factors as
$L(K) \cdot L(g^{i+j} + 1)$ for every $i \in \mathbb{N}$. -/
theorem factoringIdentity_symbol (F : Type*) [Field F] [Fintype F] (g : F) {K : F} (hK : K ≠ 0)
    {j : ℕ} (hj : g ^ j = K⁻¹) (i : ℕ) :
    genLegendre F (g ^ i + K) = genLegendre F K * genLegendre F (g ^ (i + j) + 1) := by
  rw [pow_add_key_eq_key_mul g hK hj i, genLegendre_mul]

/-- **Factoring Identity over $\mathbb{F}_{p^r}$**: for any primitive generator $g$ of
$\mathbb{F}_{p^r}^\times$ and nonzero key $K \in \mathbb{F}_{p^r}^\times$, there exists a
discrete logarithm shift $j < p^r - 1$ with $g^j = K^{-1}$ such that
$L(g^i + K) = L(K) \cdot L(g^{i+j} + 1)$ for all $i \in \mathbb{N}$. -/
theorem factoringIdentity_extField {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1))
    {K : ExtField p I} (hK : K ≠ 0) :
    ∃ j < p ^ r - 1, g ^ j = K⁻¹ ∧
      ∀ i : ℕ, genLegendre (ExtField p I) (g ^ i + K) =
        genLegendre (ExtField p I) K * genLegendre (ExtField p I) (g ^ (i + j) + 1) := by
  have hg' : IsPrimitiveRoot g (Fintype.card (ExtField p I) - 1) := by
    rwa [card_extField (Fact.out : Irreducible I) hr]
  obtain ⟨j, ⟨hj_lt, hj_eq⟩, _⟩ := existsUnique_discreteLog_inv hg' hK
  rw [card_extField (Fact.out : Irreducible I) hr] at hj_lt
  exact ⟨j, hj_lt, hj_eq, fun i ↦ factoringIdentity_symbol (ExtField p I) g hK hj_eq i⟩

/-- When $L(K) = 1$, the geometric Legendre PRF sequence equals the shifted reference sequence
`referencePRF F g (i + j)` for all $i \in \mathbb{N}$. -/
theorem factoringIdentity_prfBit_pos (F : Type*) [Field F] [Fintype F] (g : F)
    {K : F} (hK : K ≠ 0) {j : ℕ} (hj : g ^ j = K⁻¹)
    (hLK : genLegendre F K = 1) (i : ℕ) :
    legendrePRF F K (g ^ i) = referencePRF F g (i + j) := by
  rw [legendrePRF_def, referencePRF_def, prfBit_def, prfBit_def,
    factoringIdentity_symbol F g hK hj i, hLK, one_mul]

/-- When $L(K) = -1$ and $g^{i+j} + 1 \neq 0$, the geometric Legendre PRF evaluation equals the
bitwise complement $1 - \mathrm{referencePRF}(g, i + j)$. -/
theorem factoringIdentity_prfBit_neg (F : Type*) [Field F] [Fintype F] (g : F)
    {K : F} (hK : K ≠ 0) {j : ℕ} (hj : g ^ j = K⁻¹)
    (hLK : genLegendre F K = -1) {i : ℕ} (hne : g ^ (i + j) + 1 ≠ 0) :
    legendrePRF F K (g ^ i) = 1 - referencePRF F g (i + j) := by
  rw [legendrePRF_def, referencePRF_def]
  have hsym := factoringIdentity_symbol F g hK hj i
  rw [hLK] at hsym
  rcases genLegendre_values F (g ^ (i + j) + 1) with h0 | h1 | hm1
  · exact absurd ((genLegendre_eq_zero_iff F _).mp h0) hne
  · have hneg1 : genLegendre F (g ^ i + K) = -1 := by rw [hsym, h1]; norm_num
    rw [(prfBit_eq_one_iff F _).mpr hneg1, (prfBit_eq_zero_iff F _).mpr (Or.inr h1)]
    decide
  · have hpos1 : genLegendre F (g ^ i + K) = 1 := by rw [hsym, hm1]; norm_num
    rw [(prfBit_eq_zero_iff F _).mpr (Or.inr hpos1), (prfBit_eq_one_iff F _).mpr hm1]
    decide

/-- **Factoring Identity on Binary PRF Outputs**: for $K \neq 0$ and $g^j = K^{-1}$, the
geometric sequence $\mathrm{PRF}_K(g^i)$ equals `referencePRF F g (i + j)` when $L(K) = 1$, and
equals `1 - referencePRF F g (i + j)` when $L(K) = -1$ and $g^{i+j} + 1 \neq 0$. -/
theorem factoringIdentity_prfBit (F : Type*) [Field F] [Fintype F] (g : F)
    {K : F} (hK : K ≠ 0) {j : ℕ} (hj : g ^ j = K⁻¹) :
    (genLegendre F K = 1 → ∀ i : ℕ, legendrePRF F K (g ^ i) = referencePRF F g (i + j)) ∧
    (genLegendre F K = -1 → ∀ i : ℕ, g ^ (i + j) + 1 ≠ 0 →
      legendrePRF F K (g ^ i) = 1 - referencePRF F g (i + j)) :=
  ⟨fun hLK i ↦ factoringIdentity_prfBit_pos F g hK hj hLK i,
   fun hLK _ hne ↦ factoringIdentity_prfBit_neg F g hK hj hLK hne⟩

end FactoringIdentity

/-! ### 3. Geometric Windows and Deterministic Collision Key Recovery -/

section ActiveKeyRecovery

/-- Bitwise complement of a binary window $w : \mathrm{Fin}\,U \to \mathrm{Fin}\,2$. -/
def bitComplement {U : ℕ} (w : Fin U → Fin 2) : Fin U → Fin 2 :=
  fun t ↦ 1 - w t

/-- Unfolding lemma for `bitComplement`. -/
theorem bitComplement_def {U : ℕ} (w : Fin U → Fin 2) :
    bitComplement w = fun t ↦ 1 - w t := by
  rfl

@[simp]
theorem bitComplement_apply {U : ℕ} (w : Fin U → Fin 2) (t : Fin U) :
    bitComplement w t = 1 - w t := by
  rfl

/-- Applying `bitComplement` twice yields the original binary window. -/
@[simp]
theorem bitComplement_bitComplement {U : ℕ} (w : Fin U → Fin 2) :
    bitComplement (bitComplement w) = w := by
  ext t
  simp only [bitComplement_apply]
  omega

/-- Bitwise complementation on $U$-bit windows is injective. -/
theorem bitComplement_injective {U : ℕ} :
    Function.Injective (bitComplement (U := U)) := by
  intro w₁ w₂ h
  have h' := congrArg bitComplement h
  simpa using h'

/-- Contiguous $U$-bit target window of the geometric keystream starting at index $i$:
$t \mapsto \mathrm{PRF}_K(g^{i+t})$. -/
noncomputable def geomWindow (F : Type*) [Field F] [Fintype F] (g K : F) (U i : ℕ) :
    Fin U → Fin 2 :=
  fun (t : Fin U) ↦ legendrePRF F K (g ^ (i + (t : ℕ)))

/-- Unfolding lemma for `geomWindow`. -/
theorem geomWindow_def (F : Type*) [Field F] [Fintype F] (g K : F) (U i : ℕ) :
    geomWindow F g K U i = fun (t : Fin U) ↦ legendrePRF F K (g ^ (i + (t : ℕ))) := by
  rfl

@[simp]
theorem geomWindow_apply (F : Type*) [Field F] [Fintype F] (g K : F) (U i : ℕ) (t : Fin U) :
    geomWindow F g K U i t = legendrePRF F K (g ^ (i + (t : ℕ))) := by
  rfl

/-- Periodicity of `geomWindow` in its starting index $i$ with period $|F| - 1$ for $g \neq 0$. -/
theorem geomWindow_periodic (F : Type*) [Field F] [Fintype F] {g : F} (hg : g ≠ 0)
    (K : F) (U i : ℕ) :
    geomWindow F g K U (i + (Fintype.card F - 1)) = geomWindow F g K U i := by
  ext t
  rw [geomWindow_apply, geomWindow_apply, add_right_comm i (Fintype.card F - 1) (t : ℕ),
    pow_add, FiniteField.pow_card_sub_one_eq_one g hg, mul_one]

/-- Contiguous $U$-bit reference window starting at exponent $m$:
$t \mapsto \mathrm{referencePRF}(g, m + t)$. -/
noncomputable def refWindow (F : Type*) [Field F] [Fintype F] (g : F) (U m : ℕ) :
    Fin U → Fin 2 :=
  fun (t : Fin U) ↦ referencePRF F g (m + (t : ℕ))

/-- Unfolding lemma for `refWindow`. -/
theorem refWindow_def (F : Type*) [Field F] [Fintype F] (g : F) (U m : ℕ) :
    refWindow F g U m = fun (t : Fin U) ↦ referencePRF F g (m + (t : ℕ)) := by
  rfl

@[simp]
theorem refWindow_apply (F : Type*) [Field F] [Fintype F] (g : F) (U m : ℕ) (t : Fin U) :
    refWindow F g U m t = referencePRF F g (m + (t : ℕ)) := by
  rfl

/-- Periodicity of `refWindow` in its starting exponent $m$ with period $|F| - 1$ for
$g \neq 0$. -/
theorem refWindow_periodic (F : Type*) [Field F] [Fintype F] {g : F} (hg : g ≠ 0) (U m : ℕ) :
    refWindow F g U (m + (Fintype.card F - 1)) = refWindow F g U m := by
  ext t
  rw [refWindow_apply, refWindow_apply, add_right_comm m (Fintype.card F - 1) (t : ℕ),
    referencePRF_periodic F hg (m + (t : ℕ))]

private theorem pow_eq_of_modEq_card_sub_one {F : Type*} [Field F] [Fintype F] {g : F}
    (hg : g ≠ 0) {a b : ℕ} (hab : a ≡ b [MOD Fintype.card F - 1]) :
    g ^ a = g ^ b := by
  have hpow : g ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one g hg
  have hmod : a % (Fintype.card F - 1) = b % (Fintype.card F - 1) := hab
  have ha : g ^ a = g ^ (a % (Fintype.card F - 1)) := by
    conv_lhs => rw [← Nat.div_add_mod a (Fintype.card F - 1), pow_add, pow_mul, hpow,
      one_pow, one_mul]
  have hb : g ^ b = g ^ (b % (Fintype.card F - 1)) := by
    conv_lhs => rw [← Nat.div_add_mod b (Fintype.card F - 1), pow_add, pow_mul, hpow,
      one_pow, one_mul]
  rw [ha, hb, hmod]

/-- When $L(K) = 1$ and $m \equiv i + j \pmod{|F| - 1}$, the geometric target window of length
$U$ starting at $i$ agrees identically with the reference window starting at $m$. -/
theorem geomWindow_eq_refWindow {F : Type*} [Field F] [Fintype F] {g K : F}
    (hg : g ≠ 0) (hK : K ≠ 0) {j : ℕ} (hj : g ^ j = K⁻¹)
    (hLK : genLegendre F K = 1) (U i m : ℕ)
    (hm : m ≡ i + j [MOD Fintype.card F - 1]) :
    geomWindow F g K U i = refWindow F g U m := by
  ext t
  rw [geomWindow_apply, refWindow_apply,
    factoringIdentity_prfBit_pos F g hK hj hLK (i + (t : ℕ)),
    referencePRF_def, referencePRF_def]
  have hmt : m + (t : ℕ) ≡ i + j + (t : ℕ) [MOD Fintype.card F - 1] :=
    Nat.ModEq.add_right (t : ℕ) hm
  rw [pow_eq_of_modEq_card_sub_one hg hmt, add_right_comm i (t : ℕ) j]

/-- When $L(K) = -1$, $m \equiv i + j \pmod{|F| - 1}$, and the target window has no zero entry
($g^{i+t} + K \neq 0$ for all $t < U$), the geometric target window equals the bitwise complement
of the reference window starting at $m$. -/
theorem geomWindow_eq_bitComplement_refWindow {F : Type*} [Field F] [Fintype F] {g K : F}
    (hg : g ≠ 0) (hK : K ≠ 0) {j : ℕ} (hj : g ^ j = K⁻¹)
    (hLK : genLegendre F K = -1) (U i m : ℕ)
    (hm : m ≡ i + j [MOD Fintype.card F - 1])
    (hnonzero : ∀ t : Fin U, g ^ (i + (t : ℕ)) + K ≠ 0) :
    geomWindow F g K U i = bitComplement (refWindow F g U m) := by
  ext t
  have hne_ref : g ^ (i + (t : ℕ) + j) + 1 ≠ 0 := by
    intro hzero
    have hmul := pow_add_key_eq_key_mul g hK hj (i + (t : ℕ))
    rw [hzero, mul_zero] at hmul
    exact hnonzero t hmul
  rw [geomWindow_apply, bitComplement_apply, refWindow_apply,
    factoringIdentity_prfBit_neg F g hK hj hLK hne_ref, referencePRF_def, referencePRF_def]
  have hmt : m + (t : ℕ) ≡ i + (t : ℕ) + j [MOD Fintype.card F - 1] := by
    rw [add_right_comm i (t : ℕ) j]
    exact Nat.ModEq.add_right (t : ℕ) hm
  rw [pow_eq_of_modEq_card_sub_one hg hmt]

/-- Algebraic key-extraction formula from a target index $i$ and matching reference index $m$:
$K = (g^{(m - i) \bmod (|F| - 1)})^{-1}$. -/
def activeKeyRecover (F : Type*) [Field F] [Fintype F] (g : F) (m i : ℕ) : F :=
  (g ^ (((m : ℤ) - (i : ℤ)).natMod (Fintype.card F - 1)))⁻¹

/-- Unfolding lemma for `activeKeyRecover`. -/
theorem activeKeyRecover_def (F : Type*) [Field F] [Fintype F] (g : F) (m i : ℕ) :
    activeKeyRecover F g m i = (g ^ (((m : ℤ) - (i : ℤ)).natMod (Fintype.card F - 1)))⁻¹ := by
  rfl

/-- Correctness of `activeKeyRecover`: whenever $g$ is a primitive $(|F| - 1)$-th root of unity,
$K \neq 0$, $g^j = K^{-1}$, and $m \equiv i + j \pmod{|F| - 1}$, we have
`activeKeyRecover F g m i = K`. -/
theorem activeKeyRecover_eq_key {F : Type*} [Field F] [Fintype F] {g : F}
    (hg : IsPrimitiveRoot g (Fintype.card F - 1)) {K : F} (hK : K ≠ 0)
    {j : ℕ} (hj : g ^ j = K⁻¹) {m i : ℕ}
    (hm : m ≡ i + j [MOD Fintype.card F - 1]) :
    activeKeyRecover F g m i = K := by
  have hN_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hg_ne : g ≠ 0 := hg.ne_zero (Nat.ne_of_gt hN_pos)
  let e : ℕ := ((m : ℤ) - (i : ℤ)).natMod (Fintype.card F - 1)
  have he_def : e = (((m : ℤ) - (i : ℤ)) % ((Fintype.card F : ℤ) - 1)).toNat := rfl
  have hN_cast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
  have he_int : (e : ℤ) = ((m : ℤ) - (i : ℤ)) % ((Fintype.card F - 1 : ℕ) : ℤ) := by
    rw [he_def, ← hN_cast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have hm_int : (m : ℤ) ≡ (i : ℤ) + (j : ℤ) [ZMOD ((Fintype.card F - 1 : ℕ) : ℤ)] := by
    exact_mod_cast hm
  have hsub_int : (m : ℤ) - (i : ℤ) ≡ (j : ℤ) [ZMOD ((Fintype.card F - 1 : ℕ) : ℤ)] := by
    simpa using hm_int.sub_right (i : ℤ)
  have he_mod : e ≡ j [MOD Fintype.card F - 1] := by
    rw [← Int.natCast_modEq_iff]
    change (e : ℤ) % ((Fintype.card F - 1 : ℕ) : ℤ) = (j : ℤ) % ((Fintype.card F - 1 : ℕ) : ℤ)
    rw [he_int, Int.emod_emod]
    exact hsub_int
  have hge : g ^ e = K⁻¹ := by
    rw [pow_eq_of_modEq_card_sub_one hg_ne he_mod, hj]
  have hmul : g ^ e * K = 1 := by
    rw [hge, inv_mul_cancel₀ hK]
  rw [activeKeyRecover_def]
  exact (eq_inv_of_mul_eq_one_right hmul).symm

/-- **Deterministic Active Key Recovery via Table Collision**: if $(i, m)$ is a collision between
the geometric keystream window and either the reference window or its bitwise complement, the
target window has no zero entry, and $m$ uniquely identifies that window (up to complement) modulo
$|F| - 1$, then `activeKeyRecover F g m i = K`. -/
theorem activeKeyRecovery_collision {F : Type*} [Field F] [Fintype F] {g : F}
    (hg : IsPrimitiveRoot g (Fintype.card F - 1)) {K : F} (hK : K ≠ 0)
    {U i m : ℕ}
    (hnonzero : ∀ t : Fin U, g ^ (i + (t : ℕ)) + K ≠ 0)
    (hcoll : geomWindow F g K U i = refWindow F g U m ∨
      geomWindow F g K U i = bitComplement (refWindow F g U m))
    (huniq : ∀ m' : ℕ,
      (refWindow F g U m' = refWindow F g U m ∨
        bitComplement (refWindow F g U m') = refWindow F g U m) →
        m' ≡ m [MOD Fintype.card F - 1]) :
    activeKeyRecover F g m i = K := by
  have hN_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hg_ne : g ≠ 0 := hg.ne_zero (Nat.ne_of_gt hN_pos)
  obtain ⟨j, ⟨_, hj_eq⟩, _⟩ := existsUnique_discreteLog_inv hg hK
  have hij_mod : i + j ≡ m [MOD Fintype.card F - 1] := by
    rcases genLegendre_values F K with hL0 | hL1 | hLm1
    · exact absurd ((genLegendre_eq_zero_iff F K).mp hL0) hK
    · have hw : geomWindow F g K U i = refWindow F g U (i + j) :=
        geomWindow_eq_refWindow hg_ne hK hj_eq hL1 U i (i + j) rfl
      rcases hcoll with hc | hc
      · exact huniq (i + j) (Or.inl (hw.symm.trans hc))
      · have hc' : bitComplement (refWindow F g U (i + j)) = refWindow F g U m := by
          rw [← hw, hc, bitComplement_bitComplement]
        exact huniq (i + j) (Or.inr hc')
    · have hw : geomWindow F g K U i = bitComplement (refWindow F g U (i + j)) :=
        geomWindow_eq_bitComplement_refWindow hg_ne hK hj_eq hLm1 U i (i + j) rfl hnonzero
      rcases hcoll with hc | hc
      · exact huniq (i + j) (Or.inr (hw.symm.trans hc))
      · have hc' : refWindow F g U (i + j) = refWindow F g U m :=
          bitComplement_injective (hw.symm.trans hc)
        exact huniq (i + j) (Or.inl hc')
  exact activeKeyRecover_eq_key hg hK hj_eq hij_mod.symm

/-- Extension-field table-collision key recovery over $\mathbb{F}_{p^r}$: if $g$ is a primitive
$(p^r - 1)$-th root of unity, $K \neq 0$, the target $U$-bit window at $i$ is non-zero and
collides with `refWindow` at $m$ (or its bitwise complement), and $m$ is unicity-identifiable
modulo $p^r - 1$, then `activeKeyRecover` extracts $K$. -/
theorem activeKeyRecovery_collision_extField {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1))
    {K : ExtField p I} (hK : K ≠ 0) {U i m : ℕ}
    (hnonzero : ∀ t : Fin U, g ^ (i + (t : ℕ)) + K ≠ 0)
    (hcoll : geomWindow (ExtField p I) g K U i = refWindow (ExtField p I) g U m ∨
      geomWindow (ExtField p I) g K U i =
        bitComplement (refWindow (ExtField p I) g U m))
    (huniq : ∀ m' : ℕ,
      (refWindow (ExtField p I) g U m' = refWindow (ExtField p I) g U m ∨
        bitComplement (refWindow (ExtField p I) g U m') =
          refWindow (ExtField p I) g U m) → m' ≡ m [MOD p ^ r - 1]) :
    activeKeyRecover (ExtField p I) g m i = K := by
  have hcard := card_extField (Fact.out : Irreducible I) hr
  have hg' : IsPrimitiveRoot g (Fintype.card (ExtField p I) - 1) := by rwa [hcard]
  have huniq' : ∀ m' : ℕ,
      (refWindow (ExtField p I) g U m' = refWindow (ExtField p I) g U m ∨
        bitComplement (refWindow (ExtField p I) g U m') =
          refWindow (ExtField p I) g U m) →
        m' ≡ m [MOD Fintype.card (ExtField p I) - 1] := by
    rwa [hcard]
  exact activeKeyRecovery_collision hg' hK hnonzero hcoll huniq'

end ActiveKeyRecovery

end Papers.arxiv_2604_04833
