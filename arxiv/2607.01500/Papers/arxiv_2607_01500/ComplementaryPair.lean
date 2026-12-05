module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Chun-Kit Lai,
   Kailing Lai, Jinjun Li, "Spectrality of factors of product spectral measures",
   arXiv:2607.01500v1, https://arxiv.org/abs/2607.01500v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01500.Defs

/-!
# Complementary Pairs and C. Long's Characterization Theorem

Formalization of integer complementary pairs and C. Long's 1967 characterization theorem used in
Section 3 of `arXiv:2607.01500` (*"Spectrality of factors of product spectral measures"* by Mihail
N. Kolountzakis, Chun-Kit Lai, Kailing Lai, and Jinjun Li) under standard Lean axioms:

1. **Integer complementary pairs**: `natPrefixSet` ($\mathbb{N}_n = \{0, \dots, n - 1\}$),
   `notMultipleSet` ($\mathbb{O}_n = \mathbb{Z} \setminus n\mathbb{Z}$), `notMultipleSet_mul`
   ($\mathbb{O}_{ab} = \mathbb{O}_a \cup a\mathbb{O}_b$), and `IsComplementaryPair`
   ($A \oplus B = \{0, \dots, N - 1\}$ uniquely), with symmetry, cardinality product
   $A.\mathrm{card} \cdot B.\mathrm{card} = N$, and non-negative translation normalization
   (`IsComplementaryPair.exists_nonneg_shift`).
2. **C. Long's characterization theorem (1967)**: `LongDecomposition`, mixed-radix partial sums
   (`LongDecomposition.longOddSet`, `LongDecomposition.longEvenSet`), sufficiency
   (`isComplementaryPair_longOddSet_longEvenSet`), and necessity
   (`exists_longDecomposition_of_isComplementaryPair`).

## Main declarations

* `Papers.«arxiv-2607.01500».natPrefixSet`, `Papers.«arxiv-2607.01500».notMultipleSet`,
  `Papers.«arxiv-2607.01500».notMultipleSet_mul`
* `Papers.«arxiv-2607.01500».IsComplementaryPair`,
  `Papers.«arxiv-2607.01500».IsComplementaryPair.symm`,
  `Papers.«arxiv-2607.01500».IsComplementaryPair.card_mul`,
  `Papers.«arxiv-2607.01500».IsComplementaryPair.exists_nonneg_shift`
* `Papers.«arxiv-2607.01500».LongDecomposition`,
  `Papers.«arxiv-2607.01500».LongDecomposition.prefixProd`,
  `Papers.«arxiv-2607.01500».LongDecomposition.prefixProdBefore`,
  `Papers.«arxiv-2607.01500».LongDecomposition.longOddSet`,
  `Papers.«arxiv-2607.01500».LongDecomposition.longEvenSet`,
  `Papers.«arxiv-2607.01500».isComplementaryPair_longOddSet_longEvenSet`,
  `Papers.«arxiv-2607.01500».exists_longDecomposition_of_isComplementaryPair`

## Source correspondence

* `factor.tex`:
  * §1.5 (lines 354–358) and §3 (lines 735–741, 743–747, 765–768): `natPrefixSet`,
    `notMultipleSet`, `notMultipleSet_mul`, `IsComplementaryPair`, `LongDecomposition`,
    `isComplementaryPair_longOddSet_longEvenSet`, `exists_longDecomposition_of_isComplementaryPair`
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_01500

/-! ### 1. Initial segments, non-multiples, and complementary pairs -/

section ComplementaryPairs

/-- The initial segment $\mathbb{N}_n = \{0, 1, \dots, n - 1\}$ of natural numbers. -/
@[expose] def natPrefixSet (n : ℕ) : Finset ℕ := Finset.range n
lemma natPrefixSet_def (n : ℕ) : natPrefixSet n = Finset.range n := rfl
@[simp, grind =] lemma mem_natPrefixSet_iff {n x : ℕ} : x ∈ natPrefixSet n ↔ x < n :=
  Finset.mem_range
@[simp] lemma card_natPrefixSet (n : ℕ) : (natPrefixSet n).card = n := Finset.card_range n

/-- The set $\mathbb{O}_n = \mathbb{Z} \setminus n\mathbb{Z}$ of integers not divisible by $n$. -/
@[expose] def notMultipleSet (n : ℕ) : Set ℤ := {z : ℤ | ¬ ((n : ℤ) ∣ z)}
lemma notMultipleSet_def (n : ℕ) : notMultipleSet n = {z : ℤ | ¬ ((n : ℤ) ∣ z)} := rfl
@[simp, grind =] lemma mem_notMultipleSet_iff {n : ℕ} {z : ℤ} :
    z ∈ notMultipleSet n ↔ ¬ ((n : ℤ) ∣ z) := Iff.rfl

/-- Multiplicative decomposition $\mathbb{O}_{ab} = \mathbb{O}_a \cup a\,\mathbb{O}_b$ for
$a \ge 1$. -/
lemma notMultipleSet_mul {a b : ℕ} (ha : 1 ≤ a) :
    notMultipleSet (a * b) =
      notMultipleSet a ∪ ((fun z : ℤ ↦ (a : ℤ) * z) '' notMultipleSet b) := by
  ext z
  simp only [mem_notMultipleSet_iff, Set.mem_union, Set.mem_image, Nat.cast_mul]
  constructor
  · intro h
    by_cases hda : (a : ℤ) ∣ z
    · obtain ⟨w, rfl⟩ := hda
      exact Or.inr ⟨w, fun hdb ↦ h (mul_dvd_mul_left _ hdb), rfl⟩
    · exact Or.inl hda
  · rintro (hda | ⟨w, hdb, rfl⟩)
    · exact fun hab ↦ hda (dvd_trans (dvd_mul_right _ _) hab)
    · exact fun hab ↦ hdb ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (by omega))).mp hab)

/-- A pair $(A, B)$ of finite subsets of $\mathbb{Z}$ is a **complementary pair** for $N$ if
$A \oplus B = \{0, 1, \dots, N - 1\}$ with unique representation $x = a + b$ for each
$0 \le x < N$. -/
@[expose] def IsComplementaryPair (N : ℕ) (A B : Finset ℤ) : Prop :=
  (∀ a ∈ A, ∀ b ∈ B, 0 ≤ a + b ∧ a + b < (N : ℤ)) ∧
    ∀ x : ℤ, 0 ≤ x → x < (N : ℤ) → ∃! p : A × B, p.1.1 + p.2.1 = x

lemma isComplementaryPair_def (N : ℕ) (A B : Finset ℤ) :
    IsComplementaryPair N A B =
      ((∀ a ∈ A, ∀ b ∈ B, 0 ≤ a + b ∧ a + b < (N : ℤ)) ∧
        ∀ x : ℤ, 0 ≤ x → x < (N : ℤ) → ∃! p : A × B, p.1.1 + p.2.1 = x) := rfl

@[simp, grind =] lemma isComplementaryPair_iff {N : ℕ} {A B : Finset ℤ} :
    IsComplementaryPair N A B ↔
      (∀ a ∈ A, ∀ b ∈ B, 0 ≤ a + b ∧ a + b < (N : ℤ)) ∧
        ∀ x : ℤ, 0 ≤ x → x < (N : ℤ) → ∃! p : A × B, p.1.1 + p.2.1 = x := Iff.rfl

/-- Symmetry of complementary pairs: if $(A, B)$ is a complementary pair for $N$, then so is
$(B, A)$. -/
theorem IsComplementaryPair.symm {N : ℕ} {A B : Finset ℤ} (h : IsComplementaryPair N A B) :
    IsComplementaryPair N B A := by
  refine ⟨fun b hb a ha ↦ by simpa [add_comm] using h.1 a ha b hb, fun x hx0 hxN ↦ ?_⟩
  obtain ⟨⟨a, b⟩, hab, huniq⟩ := h.2 x hx0 hxN
  refine ⟨(b, a), by simpa [add_comm] using hab, fun ⟨b', a'⟩ hab' ↦ ?_⟩
  have h1 := huniq (a', b') (by simpa [add_comm] using hab')
  exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)

/-- The cardinalities of a complementary pair for $N$ multiply to $N$. -/
theorem IsComplementaryPair.card_mul {N : ℕ} {A B : Finset ℤ} (h : IsComplementaryPair N A B) :
    A.card * B.card = N := by
  have hcard : Fintype.card (A × B) = Fintype.card (Finset.Ico (0 : ℤ) (N : ℤ)) := by
    refine Fintype.card_of_bijective
      (f := fun p : A × B ↦ (⟨p.1.1 + p.2.1, Finset.mem_Ico.mpr (h.1 p.1.1 p.1.2 p.2.1 p.2.2)⟩ :
        Finset.Ico (0 : ℤ) (N : ℤ))) ⟨fun p₁ p₂ heq ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨p, _, huniq⟩ := h.2 (p₁.1.1 + p₁.2.1)
        (h.1 p₁.1.1 p₁.1.2 p₁.2.1 p₁.2.2).1 (h.1 p₁.1.1 p₁.1.2 p₁.2.1 p₁.2.2).2
      have hval : p₁.1.1 + p₁.2.1 = p₂.1.1 + p₂.2.1 := congrArg Subtype.val heq
      exact (huniq p₁ rfl).trans (huniq p₂ hval.symm).symm
    · obtain ⟨hx0, hxN⟩ := Finset.mem_Ico.mp y.2
      obtain ⟨p, hp, _⟩ := h.2 y.1 hx0 hxN
      exact ⟨p, Subtype.ext hp⟩
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Int.card_Ico,
    sub_zero, Int.toNat_natCast] at hcard
  exact hcard

/-- Shifting a complementary pair by $(-c, +c)$ preserves the complementary pair property. -/
lemma IsComplementaryPair.shift {N : ℕ} {A B : Finset ℤ} (h : IsComplementaryPair N A B) (c : ℤ) :
    IsComplementaryPair N (A.image (· - c)) (B.image (· + c)) := by
  refine ⟨?_, ?_⟩
  · intro a' ha' b' hb'
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
    simpa [sub_add_add_cancel] using h.1 a ha b hb
  · intro x hx0 hxN
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, huniq⟩ := h.2 x hx0 hxN
    refine ⟨(⟨a - c, Finset.mem_image_of_mem _ ha⟩, ⟨b + c, Finset.mem_image_of_mem _ hb⟩),
      by simpa [sub_add_add_cancel] using hab, ?_⟩
    rintro ⟨⟨_, ha'⟩, ⟨_, hb'⟩⟩ hab'
    rcases Finset.mem_image.mp ha' with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b₀, hb₀, rfl⟩
    have h1 := huniq (⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩) (by simpa [sub_add_add_cancel] using hab')
    exact Prod.ext (Subtype.ext (congrArg (fun q ↦ q.1.1 - c) h1))
      (Subtype.ext (congrArg (fun q ↦ q.2.1 + c) h1))

/-- Every complementary pair $(A, B)$ for $N \ge 1$ can be translated by a constant
$c \in \mathbb{Z}$ so that both $A - c$ and $B + c$ lie in $\mathbb{N}$. -/
theorem IsComplementaryPair.exists_nonneg_shift {N : ℕ} {A B : Finset ℤ} (hN : 1 ≤ N)
    (h : IsComplementaryPair N A B) :
    ∃ c : ℤ, IsComplementaryPair N (A.image (· - c)) (B.image (· + c)) ∧
      (∀ a ∈ A.image (· - c), 0 ≤ a) ∧ (∀ b ∈ B.image (· + c), 0 ≤ b) := by
  obtain ⟨⟨⟨a₀, ha₀⟩, _⟩, _, _⟩ := h.2 0 le_rfl (Nat.cast_pos.mpr (by omega))
  have hAne : A.Nonempty := ⟨a₀, ha₀⟩
  let c := A.min' hAne
  refine ⟨c, h.shift c, ?_, ?_⟩
  · intro a' ha'
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    exact sub_nonneg.mpr (Finset.min'_le A a ha)
  · intro b' hb'
    rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
    have h0 := (h.1 c (Finset.min'_mem A hAne) b hb).1
    linarith

private lemma isComplementaryPair_nat_iff {N : ℕ} {A B : Finset ℕ} :
    IsComplementaryPair N (A.image (Nat.cast : ℕ → ℤ)) (B.image (Nat.cast : ℕ → ℤ)) ↔
      (∀ a ∈ A, ∀ b ∈ B, a + b < N) ∧
        ∀ x < N, ∃! p : A × B, p.1.1 + p.2.1 = x := by
  rw [isComplementaryPair_iff]
  constructor
  · rintro ⟨hbnd, huniq⟩
    refine ⟨fun a ha b hb ↦ ?_, fun x hxN ↦ ?_⟩
    · have h1 := (hbnd (a : ℤ) (Finset.mem_image_of_mem _ ha)
        (b : ℤ) (Finset.mem_image_of_mem _ hb)).2
      exact_mod_cast h1
    · obtain ⟨⟨⟨_, ha'⟩, ⟨_, hb'⟩⟩, hab, hu⟩ :=
        huniq (x : ℤ) (Nat.cast_nonneg x) (Nat.cast_lt.mpr hxN)
      rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      dsimp at hab
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), by exact_mod_cast hab, fun ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ hab₁ ↦ ?_⟩
      dsimp at hab₁
      have h1 := hu (⟨(a₁ : ℤ), Finset.mem_image_of_mem _ ha₁⟩,
        ⟨(b₁ : ℤ), Finset.mem_image_of_mem _ hb₁⟩) (by dsimp; exact_mod_cast hab₁)
      exact Prod.ext (Subtype.ext (Nat.cast_inj.mp (congrArg (fun q ↦ q.1.1) h1)))
        (Subtype.ext (Nat.cast_inj.mp (congrArg (fun q ↦ q.2.1) h1)))
  · rintro ⟨hbnd, huniq⟩
    refine ⟨?_, fun x hx0 hxN ↦ ?_⟩
    · intro a' ha' b' hb'
      rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      exact ⟨by positivity, by exact_mod_cast hbnd a ha b hb⟩
    · lift x to ℕ using hx0
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, hu⟩ := huniq x (Nat.cast_lt.mp hxN)
      dsimp at hab
      refine ⟨(⟨(a : ℤ), Finset.mem_image_of_mem _ ha⟩,
        ⟨(b : ℤ), Finset.mem_image_of_mem _ hb⟩), by dsimp; exact_mod_cast hab, ?_⟩
      rintro ⟨⟨_, ha'⟩, ⟨_, hb'⟩⟩ hab'
      rcases Finset.mem_image.mp ha' with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨b₁, hb₁, rfl⟩
      dsimp at hab'
      have h1 := hu (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) (by dsimp; exact_mod_cast hab')
      exact Prod.ext (Subtype.ext (congrArg (fun q ↦ (q.1.1 : ℤ)) h1))
        (Subtype.ext (congrArg (fun q ↦ (q.2.1 : ℤ)) h1))

end ComplementaryPairs

/-! ### 2. C. Long's characterization theorem (1967) -/

section LongCharacterization

/-- A mixed-radix factorization $N = n_0 n_1 \cdots n_{k-1}$ with $n_j > 1$ for all $j$. -/
structure LongDecomposition (N : ℕ) where
  /-- The number of radix factors in the decomposition. -/
  k : ℕ
  /-- The sequence of radix factors $n_0, \dots, n_{k-1}$. -/
  digits : Fin k → ℕ
  digits_gt_one : ∀ j, 1 < digits j
  prod_eq : ∏ j, digits j = N

/-- The inclusive prefix product $\mathbf{m}_j = \prod_{i \le j} n_i$. -/
@[expose] def LongDecomposition.prefixProd {N : ℕ} (D : LongDecomposition N) (j : Fin D.k) : ℕ :=
  ∏ i ∈ Finset.Iic j, D.digits i

/-- The strict prefix product $\prod_{i < j} n_i$ (which equals $1$ at $j = 0$ and
$\mathbf{m}_{j-1}$ for $j > 0$). -/
@[expose] def LongDecomposition.prefixProdBefore {N : ℕ} (D : LongDecomposition N)
    (j : Fin D.k) : ℕ :=
  ∏ i ∈ Finset.Iio j, D.digits i

lemma LongDecomposition.prefixProd_def {N : ℕ} (D : LongDecomposition N) (j : Fin D.k) :
    D.prefixProd j = ∏ i ∈ Finset.Iic j, D.digits i := rfl

lemma LongDecomposition.prefixProdBefore_def {N : ℕ} (D : LongDecomposition N) (j : Fin D.k) :
    D.prefixProdBefore j = ∏ i ∈ Finset.Iio j, D.digits i := rfl

lemma LongDecomposition.prefixProd_eq_prefixProdBefore_mul {N : ℕ} (D : LongDecomposition N)
    (j : Fin D.k) : D.prefixProd j = D.prefixProdBefore j * D.digits j := by
  rw [prefixProd_def, prefixProdBefore_def]
  have hIic : Finset.Iic j = insert j (Finset.Iio j) := by
    ext x; simp [le_iff_lt_or_eq, or_comm]
  rw [hIic, Finset.prod_insert Finset.notMem_Iio_self, mul_comm]

lemma LongDecomposition.prefixProd_pos {N : ℕ} (D : LongDecomposition N) (j : Fin D.k) :
    0 < D.prefixProd j :=
  Finset.prod_pos fun i _ ↦ lt_trans zero_lt_one (D.digits_gt_one i)

lemma LongDecomposition.prefixProdBefore_pos {N : ℕ} (D : LongDecomposition N) (j : Fin D.k) :
    0 < D.prefixProdBefore j :=
  Finset.prod_pos fun i _ ↦ lt_trans zero_lt_one (D.digits_gt_one i)

lemma LongDecomposition.prefixProd_dvd_prod {N : ℕ} (D : LongDecomposition N) (j : Fin D.k) :
    D.prefixProd j ∣ N := by
  have hdvd := Finset.prod_dvd_prod_of_subset (Finset.Iic j) Finset.univ D.digits
    (Finset.subset_univ _)
  rw [D.prod_eq] at hdvd
  exact hdvd

lemma LongDecomposition.prefixProd_dvd_prefixProdBefore_of_lt {N : ℕ} (D : LongDecomposition N)
    {i j : Fin D.k} (hij : i < j) : D.prefixProd i ∣ D.prefixProdBefore j := by
  rw [prefixProd_def, prefixProdBefore_def]
  exact Finset.prod_dvd_prod_of_subset _ _ _ fun x hx ↦
    Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hx) hij)

lemma LongDecomposition.prefixProd_mul_digits_dvd_prefixProd_of_lt {N : ℕ}
    (D : LongDecomposition N) {i j : Fin D.k} (hij : i < j) :
    D.prefixProd i * D.digits j ∣ D.prefixProd j := by
  rw [D.prefixProd_eq_prefixProdBefore_mul j]
  exact mul_dvd_mul_right (D.prefixProd_dvd_prefixProdBefore_of_lt hij) _

/-- The mixed-radix partial sum set $\sum_{j \in S} (\prod_{i < j} n_i)\,\mathbb{N}_{n_j}$ for a
subset $S \subseteq \{0, \dots, k - 1\}$. -/
@[expose] def LongDecomposition.partialSumSet {N : ℕ} (D : LongDecomposition N)
    (S : Finset (Fin D.k)) : Finset ℕ :=
  (Fintype.piFinset fun j : S ↦ natPrefixSet (D.digits j.1)).image
    fun c ↦ ∑ j : S, D.prefixProdBefore j.1 * c j

/-- The odd-digit Long factor $A = \sum_{j\text{ odd}} \mathbf{m}_{j-1}\mathbb{N}_{n_j}$. -/
@[expose] def LongDecomposition.longOddSet {N : ℕ} (D : LongDecomposition N) : Finset ℕ :=
  D.partialSumSet (Finset.univ.filter fun j : Fin D.k ↦ Odd j.1)

/-- The even-digit Long factor $B = \sum_{j\text{ even}} \mathbf{m}_{j-1}\mathbb{N}_{n_j}$. -/
@[expose] def LongDecomposition.longEvenSet {N : ℕ} (D : LongDecomposition N) : Finset ℕ :=
  D.partialSumSet (Finset.univ.filter fun j : Fin D.k ↦ Even j.1)

lemma LongDecomposition.partialSumSet_def {N : ℕ} (D : LongDecomposition N)
    (S : Finset (Fin D.k)) :
    D.partialSumSet S =
      (Fintype.piFinset fun j : S ↦ natPrefixSet (D.digits j.1)).image
        fun c ↦ ∑ j : S, D.prefixProdBefore j.1 * c j := rfl

lemma LongDecomposition.longOddSet_def {N : ℕ} (D : LongDecomposition N) :
    D.longOddSet = D.partialSumSet (Finset.univ.filter fun j : Fin D.k ↦ Odd j.1) := rfl

lemma LongDecomposition.longEvenSet_def {N : ℕ} (D : LongDecomposition N) :
    D.longEvenSet = D.partialSumSet (Finset.univ.filter fun j : Fin D.k ↦ Even j.1) := rfl

private def mixedRadixVal {k : ℕ} (d : Fin k → ℕ) (c : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, (∏ i ∈ Finset.Iio j, d i) * c j

private lemma mixedRadixVal_succ {k : ℕ} (d : Fin (k + 1) → ℕ) (c : Fin (k + 1) → ℕ) :
    mixedRadixVal d c = c 0 + d 0 * mixedRadixVal (d ∘ Fin.succ) (c ∘ Fin.succ) := by
  unfold mixedRadixVal
  rw [Fin.sum_univ_succ]
  have hIio0 : Finset.Iio (0 : Fin (k + 1)) = ∅ := by ext x; simp
  rw [hIio0, Finset.prod_empty, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hIio : Finset.Iio j.succ = insert 0 ((Finset.Iio j).map (Fin.succEmb k)) := by
    ext x
    refine Fin.cases ?_ ?_ x <;> simp
  rw [hIio, Finset.prod_insert (by simp), Finset.prod_map, mul_assoc]
  rfl

private lemma mixedRadixVal_lt {k : ℕ} (d : Fin k → ℕ) (c : Fin k → ℕ)
    (hc : ∀ j, c j < d j) : mixedRadixVal d c < ∏ j, d j := by
  induction k with
  | zero => simp [mixedRadixVal]
  | succ k ih =>
    rw [mixedRadixVal_succ, Fin.prod_univ_succ]
    have hrec := ih (d ∘ Fin.succ) (c ∘ Fin.succ) (fun j ↦ hc j.succ)
    dsimp only [Function.comp_apply] at hrec
    have h0 := hc 0
    have hmul : d 0 * mixedRadixVal (d ∘ Fin.succ) (c ∘ Fin.succ) + d 0 ≤
        d 0 * ∏ j : Fin k, d j.succ := by
      rw [← mul_add_one]
      exact Nat.mul_le_mul_left _ hrec
    omega

private lemma mixedRadixVal_inj {k : ℕ} (d : Fin k → ℕ) {c₁ c₂ : Fin k → ℕ}
    (h₁ : ∀ j, c₁ j < d j) (h₂ : ∀ j, c₂ j < d j)
    (heq : mixedRadixVal d c₁ = mixedRadixVal d c₂) : c₁ = c₂ := by
  induction k with
  | zero => ext j; exact j.elim0
  | succ k ih =>
    rw [mixedRadixVal_succ, mixedRadixVal_succ] at heq
    have hd0 : 0 < d 0 := lt_of_le_of_lt (Nat.zero_le _) (h₁ 0)
    have hc0 : c₁ 0 = c₂ 0 := by
      have hmod := congrArg (· % d 0) heq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h₁ 0), Nat.mod_eq_of_lt (h₂ 0)] using hmod
    have htail : mixedRadixVal (d ∘ Fin.succ) (c₁ ∘ Fin.succ) =
        mixedRadixVal (d ∘ Fin.succ) (c₂ ∘ Fin.succ) := by
      apply Nat.eq_of_mul_eq_mul_left hd0
      omega
    have hsucc := ih (d ∘ Fin.succ) (fun j ↦ h₁ j.succ) (fun j ↦ h₂ j.succ) htail
    ext j
    refine Fin.cases hc0 (fun j ↦ congrFun hsucc j) j

private lemma exists_mixedRadixVal {k : ℕ} (d : Fin k → ℕ) (hd : ∀ j, 0 < d j) {x : ℕ}
    (hx : x < ∏ j, d j) : ∃ c : Fin k → ℕ, (∀ j, c j < d j) ∧ mixedRadixVal d c = x := by
  induction k generalizing x with
  | zero =>
    simp only [Fin.prod_univ_zero, Nat.lt_one_iff] at hx
    exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, by simp [mixedRadixVal, hx]⟩
  | succ k ih =>
    rw [Fin.prod_univ_succ] at hx
    have hdiv : x / d 0 < ∏ j : Fin k, (d ∘ Fin.succ) j :=
      (Nat.div_lt_iff_lt_mul (hd 0)).mpr (by simpa [mul_comm] using hx)
    obtain ⟨ct, hct_lt, hct_eq⟩ := ih (d ∘ Fin.succ) (fun j ↦ hd j.succ) hdiv
    refine ⟨Fin.cons (x % d 0) ct, ?_, ?_⟩
    · intro j; refine Fin.cases (Nat.mod_lt x (hd 0)) hct_lt j
    · rw [mixedRadixVal_succ]
      change x % d 0 + d 0 * mixedRadixVal (d ∘ Fin.succ) ct = x
      rw [hct_eq, Nat.mod_add_div]

lemma LongDecomposition.partialSumSet_injOn {N : ℕ} (D : LongDecomposition N)
    (S : Finset (Fin D.k)) :
    Set.InjOn (fun c : S → ℕ ↦ ∑ j : S, D.prefixProdBefore j.1 * c j)
      (Fintype.piFinset fun j : S ↦ natPrefixSet (D.digits j.1)) := by
  intro c₁ hc₁ c₂ hc₂ heq
  simp only [Finset.mem_coe, Fintype.mem_piFinset, mem_natPrefixSet_iff] at hc₁ hc₂
  let e₁ : Fin D.k → ℕ := fun j ↦ if hj : j ∈ S then c₁ ⟨j, hj⟩ else 0
  let e₂ : Fin D.k → ℕ := fun j ↦ if hj : j ∈ S then c₂ ⟨j, hj⟩ else 0
  have he₁ : ∀ j, e₁ j < D.digits j := fun j ↦ by
    dsimp only [e₁]; split_ifs with hj
    · exact hc₁ ⟨j, hj⟩
    · exact lt_trans zero_lt_one (D.digits_gt_one j)
  have he₂ : ∀ j, e₂ j < D.digits j := fun j ↦ by
    dsimp only [e₂]; split_ifs with hj
    · exact hc₂ ⟨j, hj⟩
    · exact lt_trans zero_lt_one (D.digits_gt_one j)
  have hval : mixedRadixVal D.digits e₁ = mixedRadixVal D.digits e₂ := by
    have hsum : ∀ e : Fin D.k → ℕ, (∀ j ∉ S, e j = 0) →
        mixedRadixVal D.digits e = ∑ j : S, D.prefixProdBefore j.1 * e j.1 := fun e he0 ↦ by
      unfold mixedRadixVal
      rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by simp [he0 j hjS],
        ← Finset.sum_coe_sort S (fun j ↦ (∏ i ∈ Finset.Iio j, D.digits i) * e j)]
      rfl
    rw [hsum e₁ (fun j hj ↦ by simp [e₁, hj]), hsum e₂ (fun j hj ↦ by simp [e₂, hj])]
    have he₁_sub : ∀ j : S, e₁ j.1 = c₁ j := fun j ↦ dite_eq_left j.2
    have he₂_sub : ∀ j : S, e₂ j.1 = c₂ j := fun j ↦ dite_eq_left j.2
    simp only [he₁_sub, he₂_sub]
    exact heq
  have hfun := mixedRadixVal_inj D.digits he₁ he₂ hval
  ext ⟨j, hj⟩
  have h := congrFun hfun j
  simpa [e₁, e₂, hj] using h

@[simp] lemma LongDecomposition.card_partialSumSet {N : ℕ} (D : LongDecomposition N)
    (S : Finset (Fin D.k)) :
    (D.partialSumSet S).card = ∏ j ∈ S, D.digits j := by
  rw [partialSumSet_def, Finset.card_image_of_injOn (D.partialSumSet_injOn S),
    Fintype.card_piFinset, Finset.univ_eq_attach]
  simp [Finset.prod_attach S (fun j ↦ D.digits j)]

/-- **Sufficiency in C. Long's theorem**: for any mixed-radix decomposition $D$ of $N$,
$(A, B) = (\mathrm{longOddSet}(D), \mathrm{longEvenSet}(D))$ is a complementary pair for $N$. -/
theorem isComplementaryPair_longOddSet_longEvenSet {N : ℕ} (D : LongDecomposition N) :
    IsComplementaryPair N (D.longOddSet.image (Nat.cast : ℕ → ℤ))
      (D.longEvenSet.image (Nat.cast : ℕ → ℤ)) := by
  rw [isComplementaryPair_nat_iff]
  let Sodd := Finset.univ.filter fun j : Fin D.k ↦ Odd j.1
  let Seven := Finset.univ.filter fun j : Fin D.k ↦ Even j.1
  have hsplit : ∀ c : Fin D.k → ℕ,
      mixedRadixVal D.digits c =
        (∑ j : Sodd, D.prefixProdBefore j.1 * c j.1) +
          (∑ j : Seven, D.prefixProdBefore j.1 * c j.1) := fun c ↦ by
    unfold mixedRadixVal
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D.k ↦ Odd j.1)]
    have hnotOdd : Finset.univ.filter (fun j : Fin D.k ↦ ¬ Odd j.1) = Seven := by
      ext j; simp [Seven, Nat.not_odd_iff_even]
    rw [hnotOdd, ← Finset.sum_coe_sort Sodd (fun j ↦ (∏ i ∈ Finset.Iio j, D.digits i) * c j),
      ← Finset.sum_coe_sort Seven (fun j ↦ (∏ i ∈ Finset.Iio j, D.digits i) * c j)]
    rfl
  refine ⟨?_, ?_⟩
  · intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨ca, hca, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, hcb, rfl⟩
    simp only [Fintype.mem_piFinset, mem_natPrefixSet_iff] at hca hcb
    let c : Fin D.k → ℕ := fun j ↦
      if hj : Odd j.1 then ca ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      else cb ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_odd_iff_even.mp hj⟩⟩
    have hc_lt : ∀ j, c j < D.digits j := fun j ↦ by
      dsimp only [c]; split_ifs with hj
      · exact hca _
      · exact hcb _
    have heq : (∑ j : Sodd, D.prefixProdBefore j.1 * ca j) +
        (∑ j : Seven, D.prefixProdBefore j.1 * cb j) = mixedRadixVal D.digits c := by
      rw [hsplit c]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · have hj : Odd j.val.val := (Finset.mem_filter.mp j.2).2
        simp [c, hj]
      · have hj : ¬ Odd j.val.val := Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp j.2).2
        simp [c, hj]
    have hlt := mixedRadixVal_lt D.digits c hc_lt
    rwa [← heq, D.prod_eq] at hlt
  · intro x hxN
    obtain ⟨c, hc_lt, hc_eq⟩ := exists_mixedRadixVal D.digits
      (fun j ↦ lt_trans zero_lt_one (D.digits_gt_one j)) (D.prod_eq.symm ▸ hxN)
    let ca : Sodd → ℕ := fun j ↦ c j.1
    let cb : Seven → ℕ := fun j ↦ c j.1
    have hca_mem : ∑ j : Sodd, D.prefixProdBefore j.1 * ca j ∈ D.longOddSet :=
      Finset.mem_image.mpr ⟨ca, Fintype.mem_piFinset.mpr fun j ↦
        mem_natPrefixSet_iff.mpr (hc_lt j.1), rfl⟩
    have hcb_mem : ∑ j : Seven, D.prefixProdBefore j.1 * cb j ∈ D.longEvenSet :=
      Finset.mem_image.mpr ⟨cb, Fintype.mem_piFinset.mpr fun j ↦
        mem_natPrefixSet_iff.mpr (hc_lt j.1), rfl⟩
    refine ⟨(⟨_, hca_mem⟩, ⟨_, hcb_mem⟩), (hsplit c).symm.trans hc_eq, ?_⟩
    rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab'
    dsimp at hab'
    rcases Finset.mem_image.mp ha' with ⟨ca', hca', rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨cb', hcb', rfl⟩
    simp only [Fintype.mem_piFinset, mem_natPrefixSet_iff] at hca' hcb'
    let c' : Fin D.k → ℕ := fun j ↦
      if hj : Odd j.1 then ca' ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      else cb' ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_odd_iff_even.mp hj⟩⟩
    have hc'_lt : ∀ j, c' j < D.digits j := fun j ↦ by
      dsimp only [c']; split_ifs with hj
      · exact hca' _
      · exact hcb' _
    have hval' : mixedRadixVal D.digits c' = mixedRadixVal D.digits c := by
      rw [hsplit c', hc_eq, ← hab']
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · have hj : Odd j.val.val := (Finset.mem_filter.mp j.2).2
        simp [c', hj]
      · have hj : ¬ Odd j.val.val := Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp j.2).2
        simp [c', hj]
    have hceq := mixedRadixVal_inj D.digits hc'_lt hc_lt hval'
    have hca_eq : ca' = ca := funext fun j ↦ by
      have hj : Odd j.val.val := (Finset.mem_filter.mp j.2).2
      have h := congrFun hceq j.1
      simpa [c', hj, ca] using h
    have hcb_eq : cb' = cb := funext fun j ↦ by
      have hj : ¬ Odd j.val.val := Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp j.2).2
      have h := congrFun hceq j.1
      simpa [c', hj, cb] using h
    exact Prod.ext (Subtype.ext (by dsimp; rw [hca_eq])) (Subtype.ext (by dsimp; rw [hcb_eq]))

private lemma long_step_dvd_and_blocks {N n₀ : ℕ} {A B : Finset ℕ}
    (hbnd : ∀ a ∈ A, ∀ b ∈ B, a + b < N)
    (huniq : ∀ x < N, ∃! p : A × B, p.1.1 + p.2.1 = x)
    (hn₀_gt : 1 < n₀) (hn₀_lt : n₀ < N)
    (hB_init : ∀ r < n₀, r ∈ B) (hn₀_notB : n₀ ∉ B) :
    (∀ a ∈ A, n₀ ∣ a) ∧
      ∀ q r, r < n₀ → q * n₀ + r < N → (q * n₀ + r ∈ B ↔ q * n₀ ∈ B) := by
  have hn₀_pos : 0 < n₀ := lt_trans zero_lt_one hn₀_gt
  have h0A : 0 ∈ A := by
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := huniq 0 (lt_trans hn₀_pos hn₀_lt)
    dsimp at hab
    have : a = 0 := by omega
    rwa [← this]
  have hn₀A : n₀ ∈ A := by
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := huniq n₀ hn₀_lt
    dsimp at hab
    by_cases hb0 : b = 0
    · have : a = n₀ := by omega
      rwa [← this]
    · exfalso
      have ha_lt : a < n₀ := by omega
      have ha_pos : 0 < a := by
        by_cases ha0 : a = 0
        · have hb_eq : b = n₀ := by omega
          exact False.elim (hn₀_notB (hb_eq ▸ hb))
        · exact Nat.pos_of_ne_zero ha0
      obtain ⟨_, _, hu⟩ := huniq a (lt_trans ha_lt hn₀_lt)
      have h1 := hu (⟨a, ha⟩, ⟨0, hB_init 0 hn₀_pos⟩) (by simp)
      have h2 := hu (⟨0, h0A⟩, ⟨a, hB_init a ha_lt⟩) (by simp)
      have h0eq : a = 0 := congrArg (fun p : A × B ↦ p.1.1) (h1.trans h2.symm)
      omega
  have hA_dvd : ∀ a ∈ A, n₀ ∣ a := by
    by_contra hnot
    push Not at hnot
    let Sbad := A.filter fun a ↦ ¬ (n₀ ∣ a)
    have hSbad : Sbad.Nonempty := by
      obtain ⟨a, ha, hnd⟩ := hnot; exact ⟨a, Finset.mem_filter.mpr ⟨ha, hnd⟩⟩
    let a₀ := Sbad.min' hSbad
    have ha₀_mem : a₀ ∈ Sbad := Finset.min'_mem Sbad hSbad
    have ha₀A : a₀ ∈ A := (Finset.mem_filter.mp ha₀_mem).1
    have ha₀_nd : ¬ (n₀ ∣ a₀) := (Finset.mem_filter.mp ha₀_mem).2
    have ha₀_min : ∀ a ∈ A, a < a₀ → n₀ ∣ a := fun a ha hlt ↦ by
      by_contra hnd
      exact not_lt_of_ge (Finset.min'_le Sbad a (Finset.mem_filter.mpr ⟨ha, hnd⟩)) hlt
    have ha₀_ltN : a₀ < N := by simpa using hbnd a₀ ha₀A 0 (hB_init 0 hn₀_pos)
    let q := a₀ / n₀
    let r := a₀ % n₀
    have hr_lt : r < n₀ := Nat.mod_lt a₀ hn₀_pos
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ ha₀_nd (Nat.dvd_of_mod_eq_zero hr0)
    have ha₀_eq : q * n₀ + r = a₀ := by
      simpa [q, r, mul_comm] using Nat.div_add_mod a₀ n₀
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · exfalso
        have ha₀_lt_n₀ : a₀ < n₀ := by
          rw [← ha₀_eq, hq0, zero_mul, zero_add]
          exact hr_lt
        obtain ⟨_, _, hu⟩ := huniq a₀ ha₀_ltN
        have h1 := hu (⟨a₀, ha₀A⟩, ⟨0, hB_init 0 hn₀_pos⟩) (by simp)
        have h2 := hu (⟨0, h0A⟩, ⟨a₀, hB_init a₀ ha₀_lt_n₀⟩) (by simp)
        have h0eq : a₀ = 0 := congrArg (fun p : A × B ↦ p.1.1) (h1.trans h2.symm)
        omega
      · exact hqpos
    have hblock_below : ∀ m < q, ∀ j < n₀, (m * n₀ + j ∈ B ↔ m * n₀ ∈ B) := by
      intro m hm
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro j hj
        have hrep : ∀ i < n₀, ∃ u v, u * n₀ ∈ A ∧ v * n₀ + i ∈ B ∧ u + v = m := fun i hi ↦ by
          have hxi : m * n₀ + i < a₀ := by
            have : (m + 1) * n₀ ≤ q * n₀ := Nat.mul_le_mul_right n₀ hm
            nlinarith
          obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := huniq (m * n₀ + i) (lt_trans hxi ha₀_ltN)
          dsimp at hab
          obtain ⟨u, hu⟩ := ha₀_min a ha (by omega)
          rw [mul_comm] at hu
          subst hu
          have hlt : u * n₀ < (m + 1) * n₀ := by
            have : (m + 1) * n₀ = m * n₀ + n₀ := by ring
            linarith
          have hu_le : u ≤ m := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
          have hbv : b = (m - u) * n₀ + i := by
            zify [hu_le] at hab ⊢
            linarith
          exact ⟨u, m - u, ha, hbv ▸ hb, by omega⟩
        have huniq_pair : ∀ i < n₀, ∀ u₁ v₁ u₂ v₂,
            u₁ * n₀ ∈ A → v₁ * n₀ + i ∈ B → u₁ + v₁ = m →
            u₂ * n₀ ∈ A → v₂ * n₀ + i ∈ B → u₂ + v₂ = m → u₁ = u₂ ∧ v₁ = v₂ :=
          fun i hi u₁ v₁ u₂ v₂ ha₁ hb₁ hs₁ ha₂ hb₂ hs₂ ↦ by
            have hxi : m * n₀ + i < a₀ := by
              have : (m + 1) * n₀ ≤ q * n₀ := Nat.mul_le_mul_right n₀ hm
              nlinarith
            obtain ⟨_, _, hu⟩ := huniq (m * n₀ + i) (lt_trans hxi ha₀_ltN)
            have h1 := hu (⟨u₁ * n₀, ha₁⟩, ⟨v₁ * n₀ + i, hb₁⟩) (by dsimp; nlinarith)
            have h2 := hu (⟨u₂ * n₀, ha₂⟩, ⟨v₂ * n₀ + i, hb₂⟩) (by dsimp; nlinarith)
            have haeq : u₁ * n₀ = u₂ * n₀ := congrArg (fun p : A × B ↦ p.1.1) (h1.trans h2.symm)
            have hu_eq : u₁ = u₂ := Nat.eq_of_mul_eq_mul_right hn₀_pos haeq
            exact ⟨hu_eq, by omega⟩
        obtain ⟨u₀, v₀, ha₀', hb₀', hs₀⟩ := hrep 0 hn₀_pos
        obtain ⟨uj, vj, haj', hbj', hsj⟩ := hrep j hj
        by_cases hv₀ : v₀ < m
        · have hv₀j : v₀ * n₀ + j ∈ B :=
            (ihm v₀ hv₀ (lt_trans hv₀ hm) j hj).mpr (by simpa using hb₀')
          have heq_uv := huniq_pair j hj u₀ v₀ uj vj ha₀' hv₀j hs₀ haj' hbj' hsj
          have hnot_mj : m * n₀ + j ∉ B := fun hmj ↦ by
            have h2 := huniq_pair j hj 0 m uj vj (by simpa using h0A) (by simpa using hmj)
              (zero_add m) haj' hbj' hsj
            omega
          have hnot_m0 : m * n₀ ∉ B := fun hm0 ↦ by
            have h2 := huniq_pair 0 hn₀_pos 0 m u₀ v₀ (by simpa using h0A) (by simpa using hm0)
              (zero_add m) ha₀' hb₀' hs₀
            omega
          exact iff_of_false hnot_mj hnot_m0
        · have hv₀_eq : v₀ = m := by omega
          have hm0 : m * n₀ ∈ B := by simpa [hv₀_eq] using hb₀'
          by_cases hvj : vj < m
          · exfalso
            have hvj0 : vj * n₀ ∈ B := (ihm vj hvj (lt_trans hvj hm) j hj).mp hbj'
            have h2 := huniq_pair 0 hn₀_pos 0 m uj vj (by simpa using h0A) (by simpa using hm0)
              (zero_add m) haj' (by simpa using hvj0) hsj
            omega
          · have hvj_eq : vj = m := by omega
            have hmj : m * n₀ + j ∈ B := by simpa [hvj_eq] using hbj'
            exact iff_of_true hmj hm0
    have hq_lt_a₀ : q * n₀ < a₀ := by omega
    obtain ⟨⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩, hab₁, _⟩ := huniq (q * n₀) (lt_trans hq_lt_a₀ ha₀_ltN)
    dsimp at hab₁
    obtain ⟨u₁, hu₁⟩ := ha₀_min a₁ ha₁ (by omega)
    rw [mul_comm] at hu₁
    subst hu₁
    have hb₁_eq : b₁ = (q - u₁) * n₀ := by
      have hlt : u₁ * n₀ < (q + 1) * n₀ := by
        have : (q + 1) * n₀ = q * n₀ + n₀ := by ring
        linarith
      have hu_le : u₁ ≤ q := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
      zify [hu_le] at hab₁ ⊢
      linarith
    have hv₁_eq : q - u₁ = q := by
      by_contra hne
      have hv_lt : q - u₁ < q := by omega
      have hbr : (q - u₁) * n₀ + r ∈ B := (hblock_below (q - u₁) hv_lt r hr_lt).mpr (hb₁_eq ▸ hb₁)
      obtain ⟨_, _, hu⟩ := huniq a₀ ha₀_ltN
      have h1 := hu (⟨a₀, ha₀A⟩, ⟨0, hB_init 0 hn₀_pos⟩) (by simp)
      have h2 := hu (⟨u₁ * n₀, ha₁⟩, ⟨(q - u₁) * n₀ + r, hbr⟩) (by dsimp; nlinarith)
      have hbeq : (0 : ℕ) = (q - u₁) * n₀ + r :=
        congrArg (fun p : A × B ↦ p.2.1) (h1.trans h2.symm)
      omega
    have hqn₀B : q * n₀ ∈ B := by
      have : b₁ = q * n₀ := by rw [hb₁_eq, hv₁_eq]
      rwa [← this]
    have hq1_ltN : (q + 1) * n₀ < N := by
      have hsum := hbnd n₀ hn₀A (q * n₀) hqn₀B
      linarith
    have hnr_lt : n₀ - r < n₀ := Nat.sub_lt hn₀_pos hr_pos
    obtain ⟨_, _, hu⟩ := huniq ((q + 1) * n₀) hq1_ltN
    have h1 := hu (⟨n₀, hn₀A⟩, ⟨q * n₀, hqn₀B⟩) (by dsimp; ring)
    have h2 := hu (⟨a₀, ha₀A⟩, ⟨n₀ - r, hB_init (n₀ - r) hnr_lt⟩) (by
      dsimp
      rw [← ha₀_eq]
      have : (q + 1) * n₀ = q * n₀ + n₀ := by ring
      omega)
    have haeq : n₀ = a₀ := congrArg (fun p : A × B ↦ p.1.1) (h1.trans h2.symm)
    exact ha₀_nd (haeq ▸ dvd_refl n₀)
  refine ⟨hA_dvd, fun q ↦ ?_⟩
  induction q using Nat.strongRecOn with
  | ind q ihq =>
    intro r hr hqrN
    have hrep : ∀ i < n₀, q * n₀ + i < N →
        ∃ u v, u * n₀ ∈ A ∧ v * n₀ + i ∈ B ∧ u + v = q := fun i hi hqiN ↦ by
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := huniq (q * n₀ + i) hqiN
      dsimp at hab
      obtain ⟨u, hu⟩ := hA_dvd a ha
      rw [mul_comm] at hu
      subst hu
      have hlt : u * n₀ < (q + 1) * n₀ := by
        have : (q + 1) * n₀ = q * n₀ + n₀ := by ring
        linarith
      have hu_le : u ≤ q := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
      have hbv : b = (q - u) * n₀ + i := by
        zify [hu_le] at hab ⊢
        linarith
      exact ⟨u, q - u, ha, hbv ▸ hb, by omega⟩
    have huniq_pair : ∀ i < n₀, q * n₀ + i < N → ∀ u₁ v₁ u₂ v₂,
        u₁ * n₀ ∈ A → v₁ * n₀ + i ∈ B → u₁ + v₁ = q →
        u₂ * n₀ ∈ A → v₂ * n₀ + i ∈ B → u₂ + v₂ = q → u₁ = u₂ ∧ v₁ = v₂ :=
      fun i hi hqiN u₁ v₁ u₂ v₂ ha₁ hb₁ hs₁ ha₂ hb₂ hs₂ ↦ by
        obtain ⟨_, _, hu⟩ := huniq (q * n₀ + i) hqiN
        have h1 := hu (⟨u₁ * n₀, ha₁⟩, ⟨v₁ * n₀ + i, hb₁⟩) (by dsimp; nlinarith)
        have h2 := hu (⟨u₂ * n₀, ha₂⟩, ⟨v₂ * n₀ + i, hb₂⟩) (by dsimp; nlinarith)
        have haeq : u₁ * n₀ = u₂ * n₀ := congrArg (fun p : A × B ↦ p.1.1) (h1.trans h2.symm)
        have hu_eq : u₁ = u₂ := Nat.eq_of_mul_eq_mul_right hn₀_pos haeq
        exact ⟨hu_eq, by omega⟩
    have hq0N : q * n₀ < N := by omega
    have h0n₀A : 0 * n₀ ∈ A := by simpa using h0A
    constructor
    · intro hqrB
      obtain ⟨u₀, v₀, ha₀, hb₀, hs₀⟩ := hrep 0 hn₀_pos (by simpa using hq0N)
      by_cases hv₀ : v₀ = q
      · simpa [hv₀] using hb₀
      · exfalso
        have hv₀_lt : v₀ < q := by omega
        have hv₀_ltN : v₀ * n₀ + r < N := by nlinarith
        have hvrB : v₀ * n₀ + r ∈ B :=
          (ihq v₀ hv₀_lt r hr hv₀_ltN).mpr (by simpa using hb₀)
        have h1 := huniq_pair r hr hqrN 0 q u₀ v₀ h0n₀A (by simpa using hqrB) (zero_add q)
          ha₀ hvrB hs₀
        omega
    · intro hq0B
      obtain ⟨ur, vr, har, hbr, hsr⟩ := hrep r hr hqrN
      by_cases hvr : vr = q
      · simpa [hvr] using hbr
      · exfalso
        have hvr_lt : vr < q := by omega
        have hvr_ltN : vr * n₀ + r < N := by nlinarith
        have hvr0 : vr * n₀ ∈ B := (ihq vr hvr_lt r hr hvr_ltN).mp hbr
        have h1 := huniq_pair 0 hn₀_pos (by simpa using hq0N) 0 q ur vr h0n₀A
          (by simpa using hq0B) (zero_add q) har (by simpa using hvr0) hsr
        omega

@[reducible] private def consLongDecomposition {N n₀ : ℕ} (hn₀ : 1 < n₀)
    (D : LongDecomposition N) : LongDecomposition (n₀ * N) where
  k := D.k + 1
  digits := Fin.cons n₀ D.digits
  digits_gt_one := Fin.cases hn₀ D.digits_gt_one
  prod_eq := by rw [Fin.prod_univ_succ, Fin.cons_zero]; simp [D.prod_eq]

private lemma consLongDecomposition_prefixProdBefore_zero {N n₀ : ℕ} (hn₀ : 1 < n₀)
    (D : LongDecomposition N) :
    (consLongDecomposition hn₀ D).prefixProdBefore (0 : Fin (D.k + 1)) = 1 := by
  rw [LongDecomposition.prefixProdBefore_def]
  have hIio0 : Finset.Iio (0 : Fin (D.k + 1)) = ∅ := by ext x; simp
  rw [hIio0, Finset.prod_empty]

private lemma consLongDecomposition_prefixProdBefore_succ {N n₀ : ℕ} (hn₀ : 1 < n₀)
    (D : LongDecomposition N) (j : Fin D.k) :
    (consLongDecomposition hn₀ D).prefixProdBefore j.succ = n₀ * D.prefixProdBefore j := by
  rw [LongDecomposition.prefixProdBefore_def, LongDecomposition.prefixProdBefore_def]
  have hIio : Finset.Iio j.succ = insert 0 ((Finset.Iio j).map (Fin.succEmb D.k)) := by
    ext x
    refine Fin.cases ?_ ?_ x <;> simp
  rw [hIio, Finset.prod_insert (by simp), Finset.prod_map]
  rfl

private lemma consLongDecomposition_longEvenSet {N n₀ : ℕ} (hn₀ : 1 < n₀)
    (D : LongDecomposition N) :
    (consLongDecomposition hn₀ D).longEvenSet =
      (natPrefixSet n₀).biUnion fun r ↦ D.longOddSet.image fun a ↦ r + n₀ * a := by
  have hn₀_pos : 0 < n₀ := lt_trans zero_lt_one hn₀
  have hcard_eq : (consLongDecomposition hn₀ D).longEvenSet.card =
      ((natPrefixSet n₀).biUnion fun r ↦ D.longOddSet.image fun a ↦ r + n₀ * a).card := by
    rw [LongDecomposition.longEvenSet_def, LongDecomposition.card_partialSumSet]
    have hdisj : ((natPrefixSet n₀ : Set ℕ)).PairwiseDisjoint
        fun r ↦ D.longOddSet.image fun a ↦ r + n₀ * a := by
      intro r₁ hr₁ r₂ hr₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨a₂, _, h2⟩
      simp only [Finset.mem_coe, mem_natPrefixSet_iff] at hr₁ hr₂
      have hmod := congrArg (· % n₀) h2
      simp [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
      exact hne hmod.symm
    rw [Finset.card_biUnion hdisj]
    have hcard_img : ∀ r ∈ natPrefixSet n₀,
        (D.longOddSet.image fun a ↦ r + n₀ * a).card = D.longOddSet.card := fun r _ ↦
      Finset.card_image_of_injective _ fun a₁ a₂ h ↦
        Nat.eq_of_mul_eq_mul_left hn₀_pos (by omega)
    rw [Finset.sum_congr rfl hcard_img, Finset.sum_const, card_natPrefixSet, smul_eq_mul,
      LongDecomposition.longOddSet_def, LongDecomposition.card_partialSumSet]
    have hfilt : (Finset.univ.filter fun j : Fin (D.k + 1) ↦ Even j.1) =
        insert 0 ((Finset.univ.filter fun j : Fin D.k ↦ Odd j.1).map (Fin.succEmb D.k)) := by
      ext j
      refine Fin.cases ?_ ?_ j <;> simp [Nat.even_add_one, Nat.not_even_iff_odd]
    change (∏ j ∈ Finset.univ.filter (fun j : Fin (D.k + 1) ↦ Even j.1),
      (consLongDecomposition hn₀ D).digits j) =
      n₀ * ∏ j ∈ Finset.univ.filter (fun j : Fin D.k ↦ Odd j.1), D.digits j
    rw [hfilt, Finset.prod_insert (by simp), Finset.prod_map]
    rfl
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) hcard_eq.ge
  rw [LongDecomposition.longEvenSet_def, LongDecomposition.partialSumSet_def,
    Finset.mem_image] at hx
  rcases hx with ⟨c, hc, rfl⟩
  simp only [Fintype.mem_piFinset, mem_natPrefixSet_iff] at hc
  let Seven' := Finset.univ.filter fun j : Fin (D.k + 1) ↦ Even j.1
  let Sodd := Finset.univ.filter fun j : Fin D.k ↦ Odd j.1
  have h0_mem : (0 : Fin (D.k + 1)) ∈ Seven' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Even.zero⟩
  let r := c ⟨0, h0_mem⟩
  have hr : r ∈ natPrefixSet n₀ := mem_natPrefixSet_iff.mpr (hc ⟨0, h0_mem⟩)
  let ca : Sodd → ℕ := fun j ↦ c ⟨j.1.succ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Nat.even_add_one.mpr
      (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp j.2).2)⟩⟩
  have hca_mem : ∑ j : Sodd, D.prefixProdBefore j.1 * ca j ∈ D.longOddSet :=
    Finset.mem_image.mpr ⟨ca, Fintype.mem_piFinset.mpr fun j ↦
      mem_natPrefixSet_iff.mpr (hc _), rfl⟩
  refine Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨_, hca_mem, ?_⟩⟩
  let e : Option Sodd ≃ Seven' :=
    { toFun := fun
        | none => ⟨0, h0_mem⟩
        | some j => ⟨j.1.succ, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.even_add_one.mpr
              (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp j.2).2)⟩⟩
      invFun := fun j ↦
        if hj0 : j.1 = 0 then none
        else some ⟨j.1.pred hj0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hev := (Finset.mem_filter.mp j.2).2
          have hsucc : (j.1.pred hj0).succ = j.1 := Fin.succ_pred _ _
          rw [← hsucc, Fin.val_succ, Nat.even_add_one] at hev
          exact Nat.not_even_iff_odd.mp hev⟩⟩
      left_inv := fun
        | none => by simp
        | some j => by
          have hs : j.1.succ ≠ 0 := Fin.succ_ne_zero j.1
          simp only [hs, ↓reduceDIte, Option.some.injEq]
          exact Subtype.ext (Fin.ext (by simp))
      right_inv := fun j ↦ by
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceDIte]; exact Subtype.ext hj0.symm
        · simp only [hj0, ↓reduceDIte]; exact Subtype.ext (Fin.succ_pred j.1 hj0) }
  rw [← e.sum_comp (fun j : Seven' ↦ (consLongDecomposition hn₀ D).prefixProdBefore j.1 * c j),
    Fintype.sum_option, Finset.mul_sum]
  simp only [e, Equiv.coe_fn_mk]
  rw [consLongDecomposition_prefixProdBefore_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [consLongDecomposition_prefixProdBefore_succ, mul_assoc]

private lemma consLongDecomposition_longOddSet {N n₀ : ℕ} (hn₀ : 1 < n₀)
    (D : LongDecomposition N) :
    (consLongDecomposition hn₀ D).longOddSet = D.longEvenSet.image (n₀ * ·) := by
  let Sodd' := Finset.univ.filter fun j : Fin (D.k + 1) ↦ Odd j.1
  let Seven := Finset.univ.filter fun j : Fin D.k ↦ Even j.1
  let e : Seven ≃ Sodd' :=
    { toFun := fun j ↦ ⟨j.1.succ, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.odd_add_one.mpr
          (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp j.2).2)⟩⟩
      invFun := fun j ↦
        have hj0 : j.1 ≠ 0 := fun h0 ↦ by
          have hodd := (Finset.mem_filter.mp j.2).2
          simp [h0] at hodd
        ⟨j.1.pred hj0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hodd := (Finset.mem_filter.mp j.2).2
          have hsucc : (j.1.pred hj0).succ = j.1 := Fin.succ_pred _ _
          rw [← hsucc, Fin.val_succ, Nat.odd_add_one] at hodd
          exact Nat.not_odd_iff_even.mp hodd⟩⟩
      left_inv := fun j ↦ Subtype.ext (Fin.ext (by simp))
      right_inv := fun j ↦ Subtype.ext (Fin.succ_pred j.1 (fun h0 ↦ by
        have hodd := (Finset.mem_filter.mp j.2).2
        simp [h0] at hodd)) }
  ext x
  simp only [LongDecomposition.longOddSet_def, LongDecomposition.longEvenSet_def,
    LongDecomposition.partialSumSet_def, Finset.mem_image, Fintype.mem_piFinset,
    mem_natPrefixSet_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨∑ j : Seven, D.prefixProdBefore j.1 * c (e j), ⟨fun j ↦ c (e j), fun j ↦ hc _, rfl⟩, ?_⟩
    rw [← e.sum_comp (fun j : Sodd' ↦ (consLongDecomposition hn₀ D).prefixProdBefore j.1 * c j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change n₀ * (D.prefixProdBefore j.1 * c (e j)) =
      (consLongDecomposition hn₀ D).prefixProdBefore j.1.succ * c (e j)
    rw [consLongDecomposition_prefixProdBefore_succ, mul_assoc]
  · rintro ⟨_, ⟨cb, hcb, rfl⟩, rfl⟩
    refine ⟨fun j ↦ cb (e.symm j), fun j ↦ ?_, ?_⟩
    · have heq : (e (e.symm j)).1 = j.1 := congrArg Subtype.val (e.apply_symm_apply j)
      have hd : (consLongDecomposition hn₀ D).digits j.1 = D.digits (e.symm j).1 := by
        rw [← heq]; rfl
      change cb (e.symm j) < (consLongDecomposition hn₀ D).digits j.1
      rw [hd]
      exact hcb (e.symm j)
    · rw [← e.sum_comp (fun j : Sodd' ↦
          (consLongDecomposition hn₀ D).prefixProdBefore j.1 * cb (e.symm j)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsymm : e.symm (e j) = j := e.symm_apply_apply j
      change (consLongDecomposition hn₀ D).prefixProdBefore j.1.succ * cb (e.symm (e j)) =
        n₀ * (D.prefixProdBefore j.1 * cb j)
      rw [hsymm, consLongDecomposition_prefixProdBefore_succ, mul_assoc]

private theorem exists_longDecomposition_of_one_mem {N : ℕ} (hN_gt : 1 < N)
    (ihN : ∀ m < N, 1 ≤ m → ∀ (A B : Finset ℕ),
      IsComplementaryPair m (A.image (Nat.cast : ℕ → ℤ)) (B.image (Nat.cast : ℕ → ℤ)) →
      ∃ D : LongDecomposition m,
        (A = D.longOddSet ∧ B = D.longEvenSet) ∨ (A = D.longEvenSet ∧ B = D.longOddSet))
    (A₁ B₁ : Finset ℕ)
    (hbnd₁ : ∀ a ∈ A₁, ∀ b ∈ B₁, a + b < N)
    (huniq₁ : ∀ x < N, ∃! p : A₁ × B₁, p.1.1 + p.2.1 = x)
    (h0A₁ : 0 ∈ A₁) (h0B₁ : 0 ∈ B₁) (h1B₁ : 1 ∈ B₁) :
    ∃ D : LongDecomposition N, A₁ = D.longOddSet ∧ B₁ = D.longEvenSet := by
  have hnot_all : ∃ n ∈ Finset.Icc 1 N, n ∉ B₁ :=
    ⟨N, Finset.mem_Icc.mpr ⟨le_of_lt hN_gt, le_rfl⟩,
      fun hNB ↦ by have := hbnd₁ 0 h0A₁ N hNB; omega⟩
  let Snot := (Finset.Icc 1 N).filter fun n ↦ n ∉ B₁
  have hSnot : Snot.Nonempty := by
    obtain ⟨n, hn1, hn2⟩ := hnot_all; exact ⟨n, Finset.mem_filter.mpr ⟨hn1, hn2⟩⟩
  let n₀ := Snot.min' hSnot
  have hn₀_mem : n₀ ∈ Snot := Finset.min'_mem Snot hSnot
  have hn₀_leN : n₀ ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₀_mem).1).2
  have hn₀_notB : n₀ ∉ B₁ := (Finset.mem_filter.mp hn₀_mem).2
  have hB_init : ∀ r < n₀, r ∈ B₁ := fun r hr ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact h0B₁
    · by_contra hrB
      have hr_mem : r ∈ Snot := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr_pos, le_trans (le_of_lt hr) hn₀_leN⟩, hrB⟩
      exact not_lt_of_ge (Finset.min'_le Snot r hr_mem) hr
  have hn₀_gt : 1 < n₀ := by
    by_contra hle
    have hn₀_le1 : n₀ ≤ 1 := by omega
    have hn₀_ge1 : 1 ≤ n₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₀_mem).1).1
    have : n₀ = 1 := by omega
    exact hn₀_notB (this ▸ h1B₁)
  rcases eq_or_lt_of_le hn₀_leN with hn₀_eqN | hn₀_ltN
  · have hB_eq : B₁ = natPrefixSet n₀ :=
      Finset.eq_of_subset_of_card_le
        (fun b hb ↦ mem_natPrefixSet_iff.mpr (by
          have := hbnd₁ 0 h0A₁ b hb; rw [hn₀_eqN]; omega))
        (Finset.card_le_card fun r hr ↦ hB_init r (mem_natPrefixSet_iff.mp hr))
    have hcardA : A₁.card = 1 := by
      have hcm : A₁.card * B₁.card = N := by
        have hpair : IsComplementaryPair N (A₁.image (Nat.cast : ℕ → ℤ))
            (B₁.image (Nat.cast : ℕ → ℤ)) := isComplementaryPair_nat_iff.mpr ⟨hbnd₁, huniq₁⟩
        have hcm' := hpair.card_mul
        rw [Finset.card_image_of_injective _ Nat.cast_injective,
          Finset.card_image_of_injective _ Nat.cast_injective] at hcm'
        exact hcm'
      rw [hB_eq, card_natPrefixSet, hn₀_eqN] at hcm
      exact Nat.eq_of_mul_eq_mul_right (lt_trans zero_lt_one hN_gt) (by simpa using hcm)
    have hA_eq : A₁ = {0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨h0A₁, fun a ha ↦ Finset.card_eq_one.mp hcardA |>.elim fun x hx ↦ by
        rw [hx] at ha h0A₁
        simp only [Finset.mem_singleton] at ha h0A₁
        rw [ha, h0A₁]⟩
    let D1 : LongDecomposition n₀ := ⟨1, fun _ ↦ n₀, fun _ ↦ hn₀_gt, by simp⟩
    have hodd1 : D1.longOddSet = {0} := by
      ext x
      simp only [LongDecomposition.longOddSet_def, LongDecomposition.partialSumSet_def,
        Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨c, _, rfl⟩
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hodd := (Finset.mem_filter.mp j.2).2
        fin_cases j
      · rintro rfl
        refine ⟨fun _ ↦ 0, Fintype.mem_piFinset.mpr fun j ↦
          mem_natPrefixSet_iff.mpr (lt_trans zero_lt_one (D1.digits_gt_one j.1)), by simp⟩
    have heven1 : D1.longEvenSet = natPrefixSet n₀ := by
      ext x
      simp only [LongDecomposition.longEvenSet_def, LongDecomposition.partialSumSet_def,
        Finset.mem_image, Fintype.mem_piFinset, mem_natPrefixSet_iff]
      have h0e : (0 : Fin 1) ∈ Finset.univ.filter fun j : Fin 1 ↦ Even j.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Even.zero⟩
      have hp0 : D1.prefixProdBefore 0 = 1 := by
        rw [LongDecomposition.prefixProdBefore_def]; simp
      have hsum_single : ∀ f : (Finset.univ.filter fun j : Fin 1 ↦ Even j.1) → ℕ,
          (∑ j : Finset.univ.filter fun j : Fin 1 ↦ Even j.1, f j) = f ⟨0, h0e⟩ := fun f ↦ by
        refine Finset.sum_eq_single (⟨0, h0e⟩ : Finset.univ.filter fun j : Fin 1 ↦ Even j.1) ?_ ?_
        · rintro ⟨j, hj⟩ _ hne
          fin_cases j
          exact absurd rfl hne
        · intro h; exact absurd (Finset.mem_univ _) h
      constructor
      · rintro ⟨c, hc, rfl⟩
        have hc0 := hc ⟨⟨0, Nat.zero_lt_one⟩, h0e⟩
        rw [hsum_single]
        simpa [hp0] using hc0
      · intro hx
        refine ⟨(fun _ ↦ x : (Finset.univ.filter fun j : Fin 1 ↦ Even j.1) → ℕ),
          fun _ ↦ hx, ?_⟩
        rw [hsum_single (fun j ↦ D1.prefixProdBefore j.1 * x)]
        simp [hp0]
    rw [← hn₀_eqN]
    exact ⟨D1, hA_eq.trans hodd1.symm, hB_eq.trans heven1.symm⟩
  · obtain ⟨hA_dvd, hB_blk⟩ :=
      long_step_dvd_and_blocks hbnd₁ huniq₁ hn₀_gt hn₀_ltN hB_init hn₀_notB
    have hn₀_pos : 0 < n₀ := lt_trans zero_lt_one hn₀_gt
    have hn₀A₁ : n₀ ∈ A₁ := by
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := huniq₁ n₀ hn₀_ltN
      dsimp at hab
      by_cases hb0 : b = 0
      · have : a = n₀ := by omega
        rwa [← this]
      · exfalso
        have ha_lt : a < n₀ := by omega
        have ha_pos : 0 < a := by
          by_cases ha0 : a = 0
          · have hb_eq : b = n₀ := by omega
            exact False.elim (hn₀_notB (hb_eq ▸ hb))
          · exact Nat.pos_of_ne_zero ha0
        obtain ⟨_, _, hu⟩ := huniq₁ a (lt_trans ha_lt hn₀_ltN)
        have h1 := hu (⟨a, ha⟩, ⟨0, hB_init 0 hn₀_pos⟩) (by simp)
        have h2 := hu (⟨0, h0A₁⟩, ⟨a, hB_init a ha_lt⟩) (by simp)
        have h0eq : a = 0 := congrArg (fun p : A₁ × B₁ ↦ p.1.1) (h1.trans h2.symm)
        omega
    let A' : Finset ℕ := A₁.image (· / n₀)
    let B' : Finset ℕ := (Finset.range N).filter fun q ↦ q * n₀ ∈ B₁
    have hA_eq_img : A₁ = A'.image (n₀ * ·) := by
      ext a
      simp only [A', Finset.mem_image]
      constructor
      · intro ha
        obtain ⟨u, rfl⟩ := hA_dvd a ha
        exact ⟨(n₀ * u) / n₀, ⟨n₀ * u, ha, rfl⟩,
          by rw [Nat.mul_div_cancel_left _ hn₀_pos]⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        obtain ⟨u, rfl⟩ := hA_dvd a ha
        rwa [Nat.mul_div_cancel_left _ hn₀_pos]
    have hB_eq_biUnion : B₁ = (natPrefixSet n₀).biUnion fun r ↦ B'.image fun q ↦ r + q * n₀ := by
      ext b
      simp only [Finset.mem_biUnion, mem_natPrefixSet_iff, Finset.mem_image, B',
        Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hb
        have hbN : b < N := by simpa using hbnd₁ 0 h0A₁ b hb
        have hdiv_lt : b / n₀ < N := lt_of_le_of_lt (Nat.div_le_self b n₀) hbN
        have hmod_lt : b % n₀ < n₀ := Nat.mod_lt b hn₀_pos
        have hb_decomp : (b / n₀) * n₀ + b % n₀ = b := by
          simpa [mul_comm] using Nat.div_add_mod b n₀
        have hq0B : (b / n₀) * n₀ ∈ B₁ :=
          (hB_blk (b / n₀) (b % n₀) hmod_lt (hb_decomp.symm ▸ hbN)).mp (hb_decomp.symm ▸ hb)
        exact ⟨b % n₀, hmod_lt, b / n₀, ⟨hdiv_lt, hq0B⟩, by omega⟩
      · rintro ⟨r, hr, q, ⟨_, hq0B⟩, rfl⟩
        have hqrN : q * n₀ + r < N := by
          have hsum := hbnd₁ n₀ hn₀A₁ (q * n₀) hq0B
          omega
        have hmem := (hB_blk q r hr hqrN).mpr hq0B
        rwa [add_comm]
    have hcardB : B₁.card = n₀ * B'.card := by
      rw [hB_eq_biUnion, Finset.card_biUnion]
      · have hci : ∀ r ∈ natPrefixSet n₀,
            (B'.image fun q ↦ r + q * n₀).card = B'.card := fun r _ ↦
          Finset.card_image_of_injective _ fun q₁ q₂ h ↦
            Nat.eq_of_mul_eq_mul_right hn₀_pos (by omega)
        rw [Finset.sum_congr rfl hci, Finset.sum_const, card_natPrefixSet, smul_eq_mul]
      · intro r₁ hr₁ r₂ hr₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨q₂, _, h2⟩
        simp only [Finset.mem_coe, mem_natPrefixSet_iff] at hr₁ hr₂
        have hmod := congrArg (· % n₀) h2
        simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
        exact hne hmod.symm
    have hcardA : A₁.card = A'.card := by
      rw [hA_eq_img, Finset.card_image_of_injective _ (mul_right_injective₀ hn₀_pos.ne')]
    have hpair1 : IsComplementaryPair N (A₁.image (Nat.cast : ℕ → ℤ))
        (B₁.image (Nat.cast : ℕ → ℤ)) := isComplementaryPair_nat_iff.mpr ⟨hbnd₁, huniq₁⟩
    have hcm1 := hpair1.card_mul
    rw [Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_image_of_injective _ Nat.cast_injective, hcardA, hcardB] at hcm1
    have hn₀_dvd_N : n₀ ∣ N := ⟨A'.card * B'.card, by linarith⟩
    obtain ⟨N', hN_eq⟩ := hn₀_dvd_N
    have hN'_ge1 : 1 ≤ N' := by
      rcases Nat.eq_zero_or_pos N' with rfl | hp
      · simp [hN_eq] at hn₀_ltN
      · exact hp
    have hN'_lt : N' < N := by rw [hN_eq]; nlinarith
    have hpair' : IsComplementaryPair N' (B'.image (Nat.cast : ℕ → ℤ))
        (A'.image (Nat.cast : ℕ → ℤ)) := by
      rw [isComplementaryPair_nat_iff]
      refine ⟨fun q hq a ha ↦ ?_, fun x hxN' ↦ ?_⟩
      · have hq0B : q * n₀ ∈ B₁ := (Finset.mem_filter.mp hq).2
        have ha1 : n₀ * a ∈ A₁ := hA_eq_img ▸ Finset.mem_image_of_mem _ ha
        have hsum := hbnd₁ (n₀ * a) ha1 (q * n₀) hq0B
        rw [hN_eq] at hsum
        nlinarith
      · have hxn₀N : x * n₀ < N := by rw [hN_eq]; nlinarith
        obtain ⟨⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩, hab1, hu1⟩ := huniq₁ (x * n₀) hxn₀N
        dsimp at hab1
        obtain ⟨u, rfl⟩ := hA_dvd a1 ha1
        have hb1_dvd : n₀ ∣ b1 := by
          have : (x * n₀) % n₀ = 0 := Nat.mul_mod_left x n₀
          rw [← hab1, Nat.mul_add_mod_self_left] at this
          exact Nat.dvd_of_mod_eq_zero this
        obtain ⟨v, rfl⟩ := hb1_dvd
        have huA' : u ∈ A' := Finset.mem_image.mpr
          ⟨n₀ * u, ha1, Nat.mul_div_cancel_left _ hn₀_pos⟩
        have hvB' : v ∈ B' := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by nlinarith), by simpa [mul_comm] using hb1⟩
        refine ⟨(⟨v, hvB'⟩, ⟨u, huA'⟩), by dsimp; nlinarith, ?_⟩
        rintro ⟨⟨v₂, hv₂⟩, ⟨u₂, hu₂⟩⟩ hvu₂
        dsimp at hvu₂
        have ha₂ : n₀ * u₂ ∈ A₁ := hA_eq_img ▸ Finset.mem_image_of_mem _ hu₂
        have hb₂ : n₀ * v₂ ∈ B₁ := by
          simpa [mul_comm] using (Finset.mem_filter.mp hv₂).2
        have heq12 := hu1 (⟨n₀ * u₂, ha₂⟩, ⟨n₀ * v₂, hb₂⟩) (by dsimp; nlinarith)
        have haeq : n₀ * u₂ = n₀ * u := congrArg (fun p : A₁ × B₁ ↦ p.1.1) heq12
        have hbeq : n₀ * v₂ = n₀ * v := congrArg (fun p : A₁ × B₁ ↦ p.2.1) heq12
        exact Prod.ext (Subtype.ext (Nat.eq_of_mul_eq_mul_left hn₀_pos hbeq))
          (Subtype.ext (Nat.eq_of_mul_eq_mul_left hn₀_pos haeq))
    obtain ⟨D', hD'_cases⟩ := ihN N' hN'_lt hN'_ge1 B' A' hpair'
    have h1A' : 1 ∈ A' := by
      obtain ⟨⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩, hab1, _⟩ := huniq₁ n₀ hn₀_ltN
      dsimp at hab1
      obtain ⟨u, rfl⟩ := hA_dvd a1 ha1
      have hb1_lt : b1 < n₀ := by
        by_cases hu0 : u = 0
        · subst hu0
          simp only [mul_zero, zero_add] at hab1
          exact absurd (hab1 ▸ hb1) hn₀_notB
        · have hpos : 1 ≤ u := Nat.pos_of_ne_zero hu0
          nlinarith
      have hb1_eq : b1 = 0 := by
        by_contra hb1_ne
        have hb1_pos : 0 < b1 := Nat.pos_of_ne_zero hb1_ne
        obtain ⟨_, _, hu⟩ := huniq₁ b1 (lt_trans hb1_lt hn₀_ltN)
        have he1 := hu (⟨0, h0A₁⟩, ⟨b1, hb1⟩) (by simp)
        have he2 := hu (⟨0, h0A₁⟩, ⟨b1, hB_init b1 hb1_lt⟩) (by simp)
        have hu0 : u = 0 := by
          have hu_le1 : u ≤ 1 := Nat.le_of_mul_le_mul_left (by nlinarith) hn₀_pos
          by_cases hu0' : u = 0
          · exact hu0'
          · have hu1 : u = 1 := by omega
            subst hu1; simp at hab1; omega
        subst hu0; simp at hab1; omega
      have hu1 : u = 1 := Nat.eq_of_mul_eq_mul_left hn₀_pos (by omega)
      rw [hu1, mul_one] at ha1
      exact Finset.mem_image.mpr ⟨n₀, ha1, Nat.div_self hn₀_pos⟩
    have h1_not_odd : (1 : ℕ) ∉ D'.longOddSet := by
      intro h1_mem
      rw [LongDecomposition.longOddSet_def, LongDecomposition.partialSumSet_def,
        Finset.mem_image] at h1_mem
      rcases h1_mem with ⟨c, _, hc1⟩
      rcases eq_or_lt_of_le (Nat.zero_le D'.k) with hk0 | hk_pos
      · have hemp : IsEmpty (Finset.univ.filter fun j : Fin D'.k ↦ Odd j.1) :=
          ⟨fun j ↦ Fin.elim0 (hk0 ▸ j.1)⟩
        rw [Fintype.sum_empty] at hc1
        omega
      · let j0 : Fin D'.k := ⟨0, hk_pos⟩
        have hd0_dvd_sum : D'.digits j0 ∣
            ∑ j : Finset.univ.filter (fun j : Fin D'.k ↦ Odd j.1),
              D'.prefixProdBefore j.1 * c j := by
          refine Finset.dvd_sum fun j _ ↦ ?_
          have hodd := (Finset.mem_filter.mp j.2).2
          have hj_pos : 0 < j.1.1 := by obtain ⟨m, hm⟩ := hodd; omega
          have hj0_mem : j0 ∈ Finset.Iio j.1 := Finset.mem_Iio.mpr hj_pos
          rw [LongDecomposition.prefixProdBefore_def]
          exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hj0_mem) _
        rw [hc1] at hd0_dvd_sum
        exact absurd (Nat.le_of_dvd zero_lt_one hd0_dvd_sum)
          (not_le_of_gt (D'.digits_gt_one j0))
    have hBA' : B' = D'.longOddSet ∧ A' = D'.longEvenSet := by
      rcases hD'_cases with h1 | h2
      · exact h1
      · exact absurd (h2.2 ▸ h1A') h1_not_odd
    rw [hN_eq]
    refine ⟨consLongDecomposition hn₀_gt D', ?_, ?_⟩
    · rw [consLongDecomposition_longOddSet, ← hBA'.2]
      exact hA_eq_img
    · rw [consLongDecomposition_longEvenSet, ← hBA'.1, hB_eq_biUnion]
      refine Finset.biUnion_congr rfl fun r _ ↦ Finset.image_congr fun q _ ↦ ?_
      ring

private theorem exists_longDecomposition_nat :
    ∀ (N : ℕ), 1 ≤ N → ∀ (A B : Finset ℕ),
      IsComplementaryPair N (A.image (Nat.cast : ℕ → ℤ)) (B.image (Nat.cast : ℕ → ℤ)) →
      ∃ D : LongDecomposition N,
        (A = D.longOddSet ∧ B = D.longEvenSet) ∨ (A = D.longEvenSet ∧ B = D.longOddSet) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ihN =>
    intro hN A B hAB
    rw [isComplementaryPair_nat_iff] at hAB
    rcases hAB with ⟨hbnd, huniq⟩
    obtain ⟨⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩, hab₀, _⟩ := huniq 0 hN
    dsimp at hab₀
    have h0A : 0 ∈ A := (show a₀ = 0 by omega) ▸ ha₀
    have h0B : 0 ∈ B := (show b₀ = 0 by omega) ▸ hb₀
    rcases eq_or_lt_of_le hN with rfl | hN_gt
    · have hA1 : A = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h0A, fun a ha ↦ by have := hbnd a ha 0 h0B; omega⟩
      have hB1 : B = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h0B, fun b hb ↦ by have := hbnd 0 h0A b hb; omega⟩
      let D0 : LongDecomposition 1 := ⟨0, Fin.elim0, fun j ↦ j.elim0, rfl⟩
      have hodd0 : D0.longOddSet = {0} := by
        ext x; simp [LongDecomposition.longOddSet_def, LongDecomposition.partialSumSet_def]
      have heven0 : D0.longEvenSet = {0} := by
        ext x; simp [LongDecomposition.longEvenSet_def, LongDecomposition.partialSumSet_def]
      exact ⟨D0, Or.inl ⟨hA1.trans hodd0.symm, hB1.trans heven0.symm⟩⟩
    · by_cases h1B : 1 ∈ B
      · obtain ⟨D, hA_eq, hB_eq⟩ :=
          exists_longDecomposition_of_one_mem hN_gt ihN A B hbnd huniq h0A h0B h1B
        exact ⟨D, Or.inl ⟨hA_eq, hB_eq⟩⟩
      · obtain ⟨⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩, hab1, _⟩ := huniq 1 hN_gt
        dsimp at hab1
        have h1A : 1 ∈ A := by
          by_cases ha1_zero : a1 = 0
          · have : b1 = 1 := by omega
            exact False.elim (h1B (this ▸ hb1))
          · have : a1 = 1 := by omega
            exact this ▸ ha1
        obtain ⟨D, hB_eq, hA_eq⟩ := exists_longDecomposition_of_one_mem hN_gt ihN B A
          (fun b hb a ha ↦ by simpa [add_comm] using hbnd a ha b hb)
          (fun x hxN ↦ by
            obtain ⟨⟨a, b⟩, hab, hu⟩ := huniq x hxN
            refine ⟨(b, a), by simpa [add_comm] using hab, fun ⟨b', a'⟩ hab' ↦ ?_⟩
            have h1 := hu (a', b') (by simpa [add_comm] using hab')
            exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1))
          h0B h0A h1A
        exact ⟨D, Or.inr ⟨hA_eq, hB_eq⟩⟩

/-- **C. Long's characterization theorem (1967):** for every complementary pair $(A, B)$ for
$N \ge 1$, there exist an integer shift $c \in \mathbb{Z}$ and a mixed-radix decomposition
$N = n_0 n_1 \cdots n_{k-1}$ ($n_j > 1$) such that, up to swapping $A - c$ and $B + c$,
$(A - c, B + c) = (\mathrm{longOddSet}(D), \mathrm{longEvenSet}(D))$. -/
theorem exists_longDecomposition_of_isComplementaryPair {N : ℕ} {A B : Finset ℤ} (hN : 1 ≤ N)
    (h : IsComplementaryPair N A B) :
    ∃ (c : ℤ) (D : LongDecomposition N),
      (A.image (· - c) = D.longOddSet.image (Nat.cast : ℕ → ℤ) ∧
        B.image (· + c) = D.longEvenSet.image (Nat.cast : ℕ → ℤ)) ∨
      (A.image (· - c) = D.longEvenSet.image (Nat.cast : ℕ → ℤ) ∧
        B.image (· + c) = D.longOddSet.image (Nat.cast : ℕ → ℤ)) := by
  obtain ⟨c, hshift, hAnonneg, hBnonneg⟩ := h.exists_nonneg_shift hN
  let A₀ : Finset ℕ := (A.image (· - c)).image Int.toNat
  let B₀ : Finset ℕ := (B.image (· + c)).image Int.toNat
  have hA₀_cast : A₀.image (Nat.cast : ℕ → ℤ) = A.image (· - c) := by
    ext z
    simp only [A₀, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [Int.ofNat_toNat, max_eq_left (hAnonneg w (Finset.mem_image.mpr hw))]
      exact hw
    · intro hz
      refine ⟨z.toNat, ⟨z, hz, rfl⟩, ?_⟩
      rw [Int.ofNat_toNat, max_eq_left (hAnonneg z (Finset.mem_image.mpr hz))]
  have hB₀_cast : B₀.image (Nat.cast : ℕ → ℤ) = B.image (· + c) := by
    ext z
    simp only [B₀, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [Int.ofNat_toNat, max_eq_left (hBnonneg w (Finset.mem_image.mpr hw))]
      exact hw
    · intro hz
      refine ⟨z.toNat, ⟨z, hz, rfl⟩, ?_⟩
      rw [Int.ofNat_toNat, max_eq_left (hBnonneg z (Finset.mem_image.mpr hz))]
  rw [← hA₀_cast, ← hB₀_cast] at hshift
  obtain ⟨D, hcases⟩ := exists_longDecomposition_nat N hN A₀ B₀ hshift
  refine ⟨c, D, ?_⟩
  rcases hcases with ⟨hAeq, hBeq⟩ | ⟨hAeq, hBeq⟩
  · exact Or.inl ⟨by rw [← hA₀_cast, hAeq], by rw [← hB₀_cast, hBeq]⟩
  · exact Or.inr ⟨by rw [← hA₀_cast, hAeq], by rw [← hB₀_cast, hBeq]⟩

end LongCharacterization

end Papers.arxiv_2607_01500

