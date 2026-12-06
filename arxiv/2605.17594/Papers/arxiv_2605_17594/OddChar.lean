module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William M. Kantor, "MUBs from bent
   functions", arXiv:2605.17594, https://arxiv.org/abs/2605.17594. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MutuallyUnbiasedBases
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# MUBs from Bent Functions in Odd Characteristic

Formalization of the core construction and main theorem in Section 2 ("Odd characteristic") of
William M. Kantor's preprint *"MUBs from bent functions"* (`arXiv:2605.17594v1`), proved under
standard Lean axioms.

Let $V = (\mathbb{Z}/p\mathbb{Z})^n$ for a prime $p$ and $N = p^n$. A function
$B : V \to \mathbb{Z}/p\mathbb{Z}$ is *bent* if for every $u \ne 0$, the difference map
$v \mapsto B(v + u) - B(v)$ takes each value in $\mathbb{Z}/p\mathbb{Z}$ exactly $|V|/p = p^{n-1}$
times. A *mubent set* is a set $\beth$ of $|V|$ functions $V \to \mathbb{Z}/p\mathbb{Z}$ whose
pairwise differences are bent. Fixing a primitive $p$-th root of unity $\zeta \in \mathbb{C}$,
each $B \in \beth$ defines an orthonormal basis
$\mathfrak{M}_B = \{ N^{-1/2} \sum_{v \in V} \zeta^{a \cdot v + B(v)} e_v \mid a \in V \}$ of
$\mathbb{C}^N$, and $\{\mathfrak{M}_\infty\} \cup \{\mathfrak{M}_B \mid B \in \beth\}$ is a
complete set of $N + 1$ mutually unbiased bases (MUBs).

## Main declarations

* `Papers.arxiv_2605_17594.IsBentModP`, `Papers.arxiv_2605_17594.IsMubentSetModP`:
  bent functions and mubent sets $V \to \mathbb{Z}/p\mathbb{Z}$.
* `Papers.arxiv_2605_17594.stdMUBBasis`, `Papers.arxiv_2605_17594.oddBentVec`,
  `Papers.arxiv_2605_17594.oddBentBasis`, `Papers.arxiv_2605_17594.oddMUBCollection`:
  standard and bent-function MUB bases in `EuclideanSpace ℂ (Fin n → ZMod p)`.
* `Papers.arxiv_2605_17594.inner_oddBentVec`,
  `Papers.arxiv_2605_17594.norm_sq_inner_oddBentVec_eq`,
  `Papers.arxiv_2605_17594.isOrthonormalBasisSet_oddBentBasis`,
  `Papers.arxiv_2605_17594.areMutuallyUnbiased_stdMUBBasis_oddBentBasis`,
  `Papers.arxiv_2605_17594.areMutuallyUnbiased_oddBentBasis_of_isBentModP`,
  `Papers.arxiv_2605_17594.pairwise_areMutuallyUnbiased_oddMUBCollection`,
  `Papers.arxiv_2605_17594.main_bent`: inner product identities, mutual unbiasedness, and
  completeness of `oddMUBCollection` for any mubent set.

## Source correspondence

Corresponds to Section 2 of `arXiv:2605.17594v1`:
* Bent / mubent definitions (lines 479–485): `IsBentModP`, `IsMubentSetModP`.
* MUB construction & Theorem 2.1 (lines 486–548): `stdMUBBasis`, `oddBentVec`,
  `oddBentBasis`, `oddMUBCollection`, `isOrthonormalBasisSet_oddBentBasis`,
  `areMutuallyUnbiased_stdMUBBasis_oddBentBasis`, `areMutuallyUnbiased_oddBentBasis_of_isBentModP`,
  `main_bent`.

## Formalization Notes

- Positive dimension (`hn : 1 ≤ n`, so $N = p^n \ge 2$) is assumed explicitly in
  `pairwise_areMutuallyUnbiased_oddMUBCollection` and `main_bent` (implicitly assumed in the
  preprint so that $|V|/p$ is an integer and distinct MUBs do not collapse in $\mathbb{C}^1$).
-/

public section

namespace Papers.arxiv_2605_17594

open scoped InnerProductSpace Matrix

section BentAndMubent

/-! ### 1. Bent functions and mubent sets modulo $p$ -/

/-- A function $B : (\mathrm{Fin}\,n \to \mathbb{Z}/p\mathbb{Z}) \to \mathbb{Z}/p\mathbb{Z}$ is
*bent* if for every $u \ne 0$, the difference $v \mapsto B(v + u) - B(v)$ attains every value
$y \in \mathbb{Z}/p\mathbb{Z}$ exactly $|V| / p$ times, phrased multiplicatively as
$\mathrm{card} \cdot p = |V|$. -/
@[nolint defsWithUnderscore]
def IsBentModP (p n : ℕ) [NeZero p] (B : (Fin n → ZMod p) → ZMod p) : Prop :=
  ∀ u : Fin n → ZMod p, u ≠ 0 → ∀ y : ZMod p,
    (Finset.univ.filter fun v ↦ B (v + u) - B v = y).card * p =
      Fintype.card (Fin n → ZMod p)

/-- Definitional expansion of `IsBentModP`. -/
lemma isBentModP_def (p n : ℕ) [NeZero p] (B : (Fin n → ZMod p) → ZMod p) :
    IsBentModP p n B =
      (∀ u : Fin n → ZMod p, u ≠ 0 → ∀ y : ZMod p,
        (Finset.univ.filter fun v ↦ B (v + u) - B v = y).card * p =
          Fintype.card (Fin n → ZMod p)) := by
  rfl

/-- Unfolding characterization of `IsBentModP`. -/
@[simp, grind =]
lemma isBentModP_iff (p n : ℕ) [NeZero p] (B : (Fin n → ZMod p) → ZMod p) :
    IsBentModP p n B ↔
      ∀ u : Fin n → ZMod p, u ≠ 0 → ∀ y : ZMod p,
        (Finset.univ.filter fun v ↦ B (v + u) - B v = y).card * p =
          Fintype.card (Fin n → ZMod p) := by
  rfl

/-- When $n \ge 1$, a function $B : (\mathrm{Fin}\,n \to \mathbb{Z}/p\mathbb{Z}) \to
\mathbb{Z}/p\mathbb{Z}$ is bent if and only if each difference fiber has cardinality $p^{n - 1}$. -/
theorem isBentModP_iff_card_eq_pow {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (B : (Fin n → ZMod p) → ZMod p) :
    IsBentModP p n B ↔
      ∀ u : Fin n → ZMod p, u ≠ 0 → ∀ y : ZMod p,
        (Finset.univ.filter fun v ↦ B (v + u) - B v = y).card = p ^ (n - 1) := by
  have hp_pos : 0 < p := NeZero.pos p
  have hcard : Fintype.card (Fin n → ZMod p) = p ^ (n - 1) * p := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_succ, Nat.sub_add_cancel hn]
  simp only [isBentModP_iff, hcard, Nat.mul_left_inj hp_pos.ne']

/-- Negation preserves bentness modulo $p$. -/
lemma IsBentModP.neg {p n : ℕ} [NeZero p] {B : (Fin n → ZMod p) → ZMod p}
    (hB : IsBentModP p n B) : IsBentModP p n (-B) := by
  intro u hu y
  have hfilter : (Finset.univ.filter fun v ↦ (-B) (v + u) - (-B) v = y) =
      Finset.univ.filter fun v ↦ B (v + u) - B v = -y := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
    constructor <;> intro h <;> linear_combination -h
  rw [hfilter]
  exact hB u hu (-y)

/-- Equivalence between bentness of $-B$ and bentness of $B$. -/
lemma isBentModP_neg_iff {p n : ℕ} [NeZero p] (B : (Fin n → ZMod p) → ZMod p) :
    IsBentModP p n (-B) ↔ IsBentModP p n B :=
  ⟨fun h ↦ neg_neg B ▸ h.neg, IsBentModP.neg⟩

/-- Adding a constant preserves bentness modulo $p$. -/
lemma IsBentModP.add_const {p n : ℕ} [NeZero p] {B : (Fin n → ZMod p) → ZMod p}
    (hB : IsBentModP p n B) (c : ZMod p) : IsBentModP p n (fun v ↦ B v + c) := by
  intro u hu y
  have hfilter : (Finset.univ.filter fun v ↦ (B (v + u) + c) - (B v + c) = y) =
      Finset.univ.filter fun v ↦ B (v + u) - B v = y := by
    ext v
    simp [add_sub_add_right_eq_sub]
  rw [hfilter]
  exact hB u hu y

/-- For $p \ge 2$ and $n \ge 1$, the zero function is not bent modulo $p$. -/
theorem not_isBentModP_zero {p n : ℕ} [NeZero p] (hp : 1 < p) (hn : 1 ≤ n) :
    ¬ IsBentModP p n (0 : (Fin n → ZMod p) → ZMod p) := by
  intro h
  have : Fact (1 < p) := ⟨hp⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let u : Fin n → ZMod p := Pi.single i₀ 1
  have hu : u ≠ 0 := by
    intro hu0
    have hi := congr_fun hu0 i₀
    simp [u] at hi
  have hcard := h u hu 1
  have hfilt : (Finset.univ.filter fun v ↦
      (0 : (Fin n → ZMod p) → ZMod p) (v + u) -
        (0 : (Fin n → ZMod p) → ZMod p) v = 1) = ∅ := by
    ext v
    simp
  rw [hfilt, Finset.card_empty, zero_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  have hpos : 0 < p ^ n := pow_pos (by omega) n
  omega

/-- A *mubent set* of functions $(\mathrm{Fin}\,n \to \mathbb{Z}/p\mathbb{Z}) \to
\mathbb{Z}/p\mathbb{Z}$ is a set $\beth$ of cardinality $|V| = p^n$ such that the difference of any
two distinct members of $\beth$ is bent. -/
@[nolint defsWithUnderscore]
def IsMubentSetModP (p n : ℕ) [NeZero p]
    (beth : Set ((Fin n → ZMod p) → ZMod p)) : Prop :=
  beth.ncard = Fintype.card (Fin n → ZMod p) ∧
    beth.Pairwise (fun B₁ B₂ ↦ IsBentModP p n (B₁ - B₂))

/-- Definitional expansion of `IsMubentSetModP`. -/
lemma isMubentSetModP_def (p n : ℕ) [NeZero p]
    (beth : Set ((Fin n → ZMod p) → ZMod p)) :
    IsMubentSetModP p n beth =
      (beth.ncard = Fintype.card (Fin n → ZMod p) ∧
        beth.Pairwise (fun B₁ B₂ ↦ IsBentModP p n (B₁ - B₂))) := by
  rfl

/-- Unfolding characterization of `IsMubentSetModP`. -/
@[simp, grind =]
lemma isMubentSetModP_iff (p n : ℕ) [NeZero p]
    (beth : Set ((Fin n → ZMod p) → ZMod p)) :
    IsMubentSetModP p n beth ↔
      beth.ncard = Fintype.card (Fin n → ZMod p) ∧
        beth.Pairwise (fun B₁ B₂ ↦ IsBentModP p n (B₁ - B₂)) := by
  rfl

/-- A mubent set has cardinality $p^n$. -/
lemma IsMubentSetModP.ncard_eq {p n : ℕ} [NeZero p]
    {beth : Set ((Fin n → ZMod p) → ZMod p)} (hbeth : IsMubentSetModP p n beth) :
    beth.ncard = Fintype.card (Fin n → ZMod p) :=
  hbeth.1

/-- Distinct elements of a mubent set have a bent difference. -/
lemma IsMubentSetModP.pairwise {p n : ℕ} [NeZero p]
    {beth : Set ((Fin n → ZMod p) → ZMod p)} (hbeth : IsMubentSetModP p n beth) :
    beth.Pairwise (fun B₁ B₂ ↦ IsBentModP p n (B₁ - B₂)) :=
  hbeth.2

/-- Translating every function in a mubent set by a fixed function $f$ preserves mubentness. -/
lemma IsMubentSetModP.translate {p n : ℕ} [NeZero p]
    {beth : Set ((Fin n → ZMod p) → ZMod p)} (hbeth : IsMubentSetModP p n beth)
    (f : (Fin n → ZMod p) → ZMod p) :
    IsMubentSetModP p n ((fun B ↦ B + f) '' beth) := by
  have hinj : Function.Injective (fun B : (Fin n → ZMod p) → ZMod p ↦ B + f) :=
    fun _ _ h ↦ add_right_cancel h
  refine ⟨(Set.ncard_image_of_injective beth hinj).trans hbeth.1, ?_⟩
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
  have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg (· + f) h)
  rw [show (B₁ + f) - (B₂ + f) = B₁ - B₂ by ext v; simp]
  exact hbeth.2 hB₁ hB₂ hBne

end BentAndMubent

section MUBConstruction

/-! ### 2. MUB bases from bent functions and `main_bent` -/

/-- The standard computational basis $\mathfrak{M}_\infty = \{e_a \mid a \in V\}$ in
`EuclideanSpace ℂ (Fin n → ZMod p)`. -/
@[nolint defsWithUnderscore]
noncomputable def stdMUBBasis (p n : ℕ) : Set (EuclideanSpace ℂ (Fin n → ZMod p)) :=
  Set.range fun a : Fin n → ZMod p ↦ EuclideanSpace.single a (1 : ℂ)

/-- Definitional expansion of `stdMUBBasis`. -/
lemma stdMUBBasis_def (p n : ℕ) :
    stdMUBBasis p n = Set.range fun a : Fin n → ZMod p ↦ EuclideanSpace.single a (1 : ℂ) := by
  rfl

/-- `stdMUBBasis p n` is an orthonormal basis set of `EuclideanSpace ℂ (Fin n → ZMod p)`. -/
theorem isOrthonormalBasisSet_stdMUBBasis (p n : ℕ) [NeZero p] :
    QuantumInformation.IsOrthonormalBasisSet (EuclideanSpace ℂ (Fin n → ZMod p))
      (stdMUBBasis p n) :=
  QuantumInformation.isOrthonormalBasisSet_euclideanSpace_single (Fin n → ZMod p)

/-- The unnormalized bent-function basis vector
$e_{a, B} = \sum_{v \in V} \zeta^{a \cdot v + B(v)} e_v$ in
`EuclideanSpace ℂ (Fin n → ZMod p)`. -/
@[nolint defsWithUnderscore]
noncomputable def oddBentVec (p n : ℕ) [NeZero p] (ζ : ℂ) (a : Fin n → ZMod p)
    (B : (Fin n → ZMod p) → ZMod p) : EuclideanSpace ℂ (Fin n → ZMod p) :=
  ∑ v : Fin n → ZMod p, (ζ ^ (dotProduct a v + B v).val) • EuclideanSpace.single v (1 : ℂ)

/-- Definitional expansion of `oddBentVec`. -/
lemma oddBentVec_def (p n : ℕ) [NeZero p] (ζ : ℂ) (a : Fin n → ZMod p)
    (B : (Fin n → ZMod p) → ZMod p) :
    oddBentVec p n ζ a B =
      ∑ v : Fin n → ZMod p,
        (ζ ^ (dotProduct a v + B v).val) • EuclideanSpace.single v (1 : ℂ) := by
  rfl

/-- Coordinate evaluation of `oddBentVec`: its $v$-th entry is $\zeta^{(a \cdot v + B(v))}$. -/
@[simp, grind =]
lemma oddBentVec_apply (p n : ℕ) [NeZero p] (ζ : ℂ) (a : Fin n → ZMod p)
    (B : (Fin n → ZMod p) → ZMod p) (v : Fin n → ZMod p) :
    (oddBentVec p n ζ a B).ofLp v = ζ ^ (dotProduct a v + B v).val := by
  classical
  have h1 : (oddBentVec p n ζ a B).ofLp v =
      ⟪EuclideanSpace.single v (1 : ℂ), oddBentVec p n ζ a B⟫_ℂ := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [h1, oddBentVec_def, inner_sum, Finset.sum_eq_single v]
  · simp [EuclideanSpace.inner_single_left]
  · intro w _ hw
    rw [inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul,
      PiLp.single_apply, ite_eq_right (fun h ↦ hw h.symm), mul_zero]
  · intro h
    exact (h (Finset.mem_univ v)).elim

/-- The orthonormal basis $\mathfrak{M}_B = \{ N^{-1/2} e_{a, B} \mid a \in V \}$ associated with
$B : V \to \mathbb{Z}/p\mathbb{Z}$ and $\zeta \in \mathbb{C}$. -/
@[nolint defsWithUnderscore]
noncomputable def oddBentBasis (p n : ℕ) [NeZero p] (ζ : ℂ)
    (B : (Fin n → ZMod p) → ZMod p) : Set (EuclideanSpace ℂ (Fin n → ZMod p)) :=
  Set.range fun a : Fin n → ZMod p ↦
    (((Real.sqrt (p ^ n : ℕ))⁻¹ : ℝ) : ℂ) • oddBentVec p n ζ a B

/-- Definitional expansion of `oddBentBasis`. -/
lemma oddBentBasis_def (p n : ℕ) [NeZero p] (ζ : ℂ) (B : (Fin n → ZMod p) → ZMod p) :
    oddBentBasis p n ζ B =
      Set.range fun a : Fin n → ZMod p ↦
        (((Real.sqrt (p ^ n : ℕ))⁻¹ : ℝ) : ℂ) • oddBentVec p n ζ a B := by
  rfl

/-- The MUB collection $\{\mathfrak{M}_\infty\} \cup \{\mathfrak{M}_B \mid B \in \beth\}$ in
`EuclideanSpace ℂ (Fin n → ZMod p)`. -/
@[nolint defsWithUnderscore]
noncomputable def oddMUBCollection (p n : ℕ) [NeZero p] (ζ : ℂ)
    (beth : Set ((Fin n → ZMod p) → ZMod p)) :
    Set (Set (EuclideanSpace ℂ (Fin n → ZMod p))) :=
  insert (stdMUBBasis p n) (oddBentBasis p n ζ '' beth)

/-- Definitional expansion of `oddMUBCollection`. -/
lemma oddMUBCollection_def (p n : ℕ) [NeZero p] (ζ : ℂ)
    (beth : Set ((Fin n → ZMod p) → ZMod p)) :
    oddMUBCollection p n ζ beth = insert (stdMUBBasis p n) (oddBentBasis p n ζ '' beth) := by
  rfl

private lemma zmodPow_add {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (x y : ZMod p) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  have hval : x.val + y.val = (x + y).val + p * ((x.val + y.val) / p) := by
    rw [ZMod.val_add, Nat.mod_add_div]
  rw [← pow_add, hval, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private lemma zmodPow_neg {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (x : ZMod p) :
    starRingEnd ℂ (ζ ^ x.val) = ζ ^ (-x).val := by
  have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one (NeZero.ne p)
  have hmul : ζ ^ x.val * ζ ^ (-x).val = 1 := by
    rw [← zmodPow_add hζ, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hconj : ζ ^ x.val * starRingEnd ℂ (ζ ^ x.val) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hnorm, one_pow, one_pow,
      Complex.ofReal_one]
  have hne : ζ ^ x.val ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hconj.trans hmul.symm)

private lemma zmodPow_sub {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (x y : ZMod p) :
    starRingEnd ℂ (ζ ^ x.val) * ζ ^ y.val = ζ ^ (y - x).val := by
  rw [zmodPow_neg hζ, ← zmodPow_add hζ, neg_add_eq_sub]

private lemma sum_zmodPow_eq_zero {p : ℕ} [NeZero p] (hp : 1 < p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) :
    ∑ y : ZMod p, ζ ^ y.val = 0 := by
  let e : Fin p ≃ ZMod p :=
    { toFun := fun i ↦ (i : ZMod p)
      invFun := fun y ↦ ⟨y.val, ZMod.val_lt y⟩
      left_inv := fun i ↦ Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2])
      right_inv := fun y ↦ ZMod.natCast_zmod_val y }
  have hsum : ∑ y : ZMod p, ζ ^ y.val = ∑ i : Fin p, ζ ^ (i : ℕ) := by
    refine (Fintype.sum_equiv e (fun i ↦ ζ ^ (i : ℕ)) (fun y ↦ ζ ^ y.val) ?_).symm
    intro i
    simp [e, ZMod.val_natCast, Nat.mod_eq_of_lt i.2]
  rw [hsum, Fin.sum_univ_eq_sum_range]
  exact hζ.geom_sum_eq_zero hp

/-- Exact inner product formula between two unnormalized bent vectors `oddBentVec`. -/
theorem inner_oddBentVec {p n : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (a a' : Fin n → ZMod p) (B B' : (Fin n → ZMod p) → ZMod p) :
    ⟪oddBentVec p n ζ a B, oddBentVec p n ζ a' B'⟫_ℂ =
      ∑ v : Fin n → ZMod p, ζ ^ (dotProduct (a' - a) v + (B' - B) v).val := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [RCLike.inner_apply, mul_comm, oddBentVec_apply, oddBentVec_apply, zmodPow_sub hζ]
  congr 2
  simp only [Pi.sub_apply, sub_dotProduct]
  ring

private lemma sum_zmodPow_dotProduct_eq_zero {p n : ℕ} [NeZero p] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {d : Fin n → ZMod p} (hd : d ≠ 0) :
    ∑ v : Fin n → ZMod p, ζ ^ (dotProduct d v).val = 0 := by
  classical
  have hex : ∃ i : Fin n, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let w : Fin n → ZMod p := Pi.single i₀ 1
  have hdw : dotProduct d w = d i₀ := by
    simp [w, dotProduct_single]
  have hshift : ζ ^ (dotProduct d w).val * ∑ v : Fin n → ZMod p, ζ ^ (dotProduct d v).val =
      ∑ v : Fin n → ZMod p, ζ ^ (dotProduct d v).val := by
    rw [Finset.mul_sum]
    have hcongr : ∀ v : Fin n → ZMod p,
        ζ ^ (dotProduct d w).val * ζ ^ (dotProduct d v).val =
          ζ ^ (dotProduct d (v + w)).val := fun v ↦ by
      rw [← zmodPow_add hζ, dotProduct_add, add_comm (dotProduct d v)]
    simp_rw [hcongr]
    exact Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ ↦ rfl
  have hne : ζ ^ (dotProduct d w).val ≠ 1 := by
    rw [hdw]
    have hpos : (d i₀).val ≠ 0 := fun h0 ↦ hi₀ ((ZMod.val_eq_zero (d i₀)).mp h0)
    exact hζ.pow_ne_one_of_pos_of_lt hpos (ZMod.val_lt (d i₀))
  have hsub : (ζ ^ (dotProduct d w).val - 1) * ∑ v : Fin n → ZMod p, ζ ^ (dotProduct d v).val =
      0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Inner product of two unnormalized vectors from the same `oddBentBasis p n ζ B`: orthogonal
when $a \ne a'$ and equal to $p^n$ when $a = a'$. -/
theorem inner_oddBentVec_same {p n : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (a a' : Fin n → ZMod p) (B : (Fin n → ZMod p) → ZMod p) :
    ⟪oddBentVec p n ζ a B, oddBentVec p n ζ a' B⟫_ℂ =
      if a = a' then ((p ^ n : ℕ) : ℂ) else 0 := by
  rw [inner_oddBentVec hζ]
  have hBsub : ∀ v : Fin n → ZMod p, (B - B) v = 0 := fun v ↦ sub_self (B v)
  simp_rw [hBsub, add_zero]
  by_cases ha : a = a'
  · subst ha
    simp [ZMod.card, Fintype.card_fin]
  · rw [sum_zmodPow_dotProduct_eq_zero hζ (sub_ne_zero.mpr (Ne.symm ha)), ite_eq_right ha]

/-- Squared overlap magnitude between two unnormalized bent vectors whose difference $B' - B$ is
bent equals $p^n$. -/
theorem norm_sq_inner_oddBentVec_eq {p n : ℕ} [NeZero p] (hp : 1 < p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (a a' : Fin n → ZMod p)
    {B B' : (Fin n → ZMod p) → ZMod p} (hB : IsBentModP p n (B' - B)) :
    ‖⟪oddBentVec p n ζ a B, oddBentVec p n ζ a' B'⟫_ℂ‖ ^ 2 = (p ^ n : ℝ) := by
  classical
  set d : Fin n → ZMod p := a' - a
  set Δ : (Fin n → ZMod p) → ZMod p := B' - B
  set α : ℂ := ∑ v : Fin n → ZMod p, ζ ^ (dotProduct d v + Δ v).val
  have hinner : ⟪oddBentVec p n ζ a B, oddBentVec p n ζ a' B'⟫_ℂ = α :=
    inner_oddBentVec hζ a a' B B'
  rw [hinner]
  have hprod : α * starRingEnd ℂ α = ((p ^ n : ℕ) : ℂ) := by
    have hconj : starRingEnd ℂ α =
        ∑ v : Fin n → ZMod p, ζ ^ (-(dotProduct d v + Δ v)).val := by
      simp only [α, map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ zmodPow_neg hζ _
    rw [hconj, Finset.sum_mul_sum, Finset.sum_comm]
    have hrew : (∑ v : Fin n → ZMod p, ∑ v' : Fin n → ZMod p,
        ζ ^ (dotProduct d v' + Δ v').val * ζ ^ (-(dotProduct d v + Δ v)).val) =
        ∑ u : Fin n → ZMod p, ζ ^ (dotProduct d u).val *
          ∑ v : Fin n → ZMod p, ζ ^ (Δ (v + u) - Δ v).val := by
      have hinner_eq : ∀ v : Fin n → ZMod p,
          (∑ v' : Fin n → ZMod p,
            ζ ^ (dotProduct d v' + Δ v').val * ζ ^ (-(dotProduct d v + Δ v)).val) =
            ∑ u : Fin n → ZMod p, ζ ^ (dotProduct d u).val *
              ζ ^ (Δ (v + u) - Δ v).val := fun v ↦ by
        refine (Fintype.sum_equiv (Equiv.addLeft v) _ _ fun u ↦ ?_).symm
        change ζ ^ (dotProduct d u).val * ζ ^ (Δ (v + u) - Δ v).val =
          ζ ^ (dotProduct d (v + u) + Δ (v + u)).val * ζ ^ (-(dotProduct d v + Δ v)).val
        rw [← zmodPow_add hζ, ← zmodPow_add hζ]
        congr 2
        rw [dotProduct_add]
        ring
      simp_rw [hinner_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hrew, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → ZMod p))]
    have hzero_term : ζ ^ (dotProduct d 0).val *
        ∑ v : Fin n → ZMod p, ζ ^ (Δ (v + 0) - Δ v).val = ((p ^ n : ℕ) : ℂ) := by
      simp [ZMod.card, Fintype.card_fin]
    have hnonzero_sum : ∑ u ∈ Finset.univ.erase (0 : Fin n → ZMod p),
        ζ ^ (dotProduct d u).val * ∑ v : Fin n → ZMod p, ζ ^ (Δ (v + u) - Δ v).val = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      have hinner0 : ∑ v : Fin n → ZMod p, ζ ^ (Δ (v + u) - Δ v).val = 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun v ↦ Δ (v + u) - Δ v)
          (fun _ _ ↦ Finset.mem_univ _)]
        have hn_pos : 1 ≤ n := by
          by_contra hn0
          have hzero : n = 0 := by omega
          subst hzero
          exact hu0 (Subsingleton.elim u 0)
        have hfib := (isBentModP_iff_card_eq_pow hn_pos Δ).mp hB u hu0
        have hconst : ∀ y : ZMod p,
            ∑ v ∈ Finset.univ.filter (fun v ↦ Δ (v + u) - Δ v = y), ζ ^ (Δ (v + u) - Δ v).val =
              ((p ^ (n - 1) : ℕ) : ℂ) * ζ ^ y.val := fun y ↦ by
          rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
            Finset.sum_const, nsmul_eq_mul, hfib y]
        simp_rw [hconst, ← Finset.mul_sum, sum_zmodPow_eq_zero hp hζ, mul_zero]
      rw [hinner0, mul_zero]
    rw [hzero_term, hnonzero_sum, add_zero]
  have hreal : (‖α‖ ^ 2 : ℂ) = ((p ^ n : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hprod
    simpa [Complex.ofReal_natCast] using hprod
  exact_mod_cast hreal

/-- For any function $B : V \to \mathbb{Z}/p\mathbb{Z}$ and primitive $p$-th root of unity $\zeta$,
the set $\mathfrak{M}_B$ is an orthonormal basis set of `EuclideanSpace ℂ (Fin n → ZMod p)`. -/
theorem isOrthonormalBasisSet_oddBentBasis {p n : ℕ} [NeZero p] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (B : (Fin n → ZMod p) → ZMod p) :
    QuantumInformation.IsOrthonormalBasisSet (EuclideanSpace ℂ (Fin n → ZMod p))
      (oddBentBasis p n ζ B) := by
  let s : ℂ := (((Real.sqrt (p ^ n : ℕ))⁻¹ : ℝ) : ℂ)
  let f : (Fin n → ZMod p) → EuclideanSpace ℂ (Fin n → ZMod p) :=
    fun a ↦ s • oddBentVec p n ζ a B
  have hpow_pos : (0 : ℝ) < (p ^ n : ℕ) := by exact_mod_cast pow_pos (NeZero.pos p) n
  have hs_mul : starRingEnd ℂ s * s = ((p ^ n : ℕ) : ℂ)⁻¹ := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hpow_pos.le]
    push_cast
    rfl
  have horth : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro a a'
    rw [inner_smul_left, inner_smul_right, inner_oddBentVec_same hζ]
    have hmul : starRingEnd ℂ s * (s * if a = a' then ((p ^ n : ℕ) : ℂ) else 0) =
        (starRingEnd ℂ s * s) * if a = a' then ((p ^ n : ℕ) : ℂ) else 0 := by ring
    rw [hmul, hs_mul]
    by_cases ha : a = a'
    · subst ha
      simp only [↓reduceIte]
      have hne : ((p ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpow_pos.ne'
      exact inv_mul_cancel₀ hne
    · simp [ha]
  have hcard : Fintype.card (Fin n → ZMod p) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ZMod p)) := by
    rw [finrank_euclideanSpace]
  exact QuantumInformation.isOrthonormalBasisSet_of_orthonormal_of_card_eq_finrank horth hcard

/-- For any function $B : V \to \mathbb{Z}/p\mathbb{Z}$ and primitive $p$-th root of unity $\zeta$,
the standard basis $\mathfrak{M}_\infty$ and $\mathfrak{M}_B$ are mutually unbiased in
`EuclideanSpace ℂ (Fin n → ZMod p)`. -/
theorem areMutuallyUnbiased_stdMUBBasis_oddBentBasis {p n : ℕ} [NeZero p]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (B : (Fin n → ZMod p) → ZMod p) :
    QuantumInformation.AreMutuallyUnbiased (EuclideanSpace ℂ (Fin n → ZMod p))
      (stdMUBBasis p n) (oddBentBasis p n ζ B) := by
  have hdim_pos : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ZMod p)) := by
    rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact pow_pos (NeZero.pos p) n
  rw [QuantumInformation.areMutuallyUnbiased_iff]
  refine ⟨hdim_pos, isOrthonormalBasisSet_stdMUBBasis p n,
    isOrthonormalBasisSet_oddBentBasis hζ B, ?_⟩
  rintro _ ⟨v, rfl⟩ _ ⟨a, rfl⟩
  rw [inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul, oddBentVec_apply,
    norm_mul, norm_pow, hζ.norm'_eq_one (NeZero.ne p), one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), finrank_euclideanSpace,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- If $B' - B$ is bent modulo $p$, then $\mathfrak{M}_B$ and $\mathfrak{M}_{B'}$ are mutually
unbiased bases in `EuclideanSpace ℂ (Fin n → ZMod p)`. -/
theorem areMutuallyUnbiased_oddBentBasis_of_isBentModP {p n : ℕ} [NeZero p] (hp : 1 < p)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {B B' : (Fin n → ZMod p) → ZMod p}
    (hB : IsBentModP p n (B' - B)) :
    QuantumInformation.AreMutuallyUnbiased (EuclideanSpace ℂ (Fin n → ZMod p))
      (oddBentBasis p n ζ B) (oddBentBasis p n ζ B') := by
  have hdim_pos : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ZMod p)) := by
    rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact pow_pos (NeZero.pos p) n
  rw [QuantumInformation.areMutuallyUnbiased_iff_norm_sq]
  refine ⟨hdim_pos, isOrthonormalBasisSet_oddBentBasis hζ B,
    isOrthonormalBasisSet_oddBentBasis hζ B', ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
  have hpow_pos : (0 : ℝ) < (p ^ n : ℕ) := by exact_mod_cast pow_pos (NeZero.pos p) n
  have hs_norm : ‖(((Real.sqrt (p ^ n : ℕ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((p ^ n : ℝ))⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hpow_pos.le]
    norm_cast
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj, mul_pow, mul_pow,
    hs_norm, norm_sq_inner_oddBentVec_eq hp hζ a a' hB, finrank_euclideanSpace,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hne : (p : ℝ) ^ n ≠ 0 := by exact_mod_cast hpow_pos.ne'
  field_simp [hne]
  norm_cast

/-- Any set $S$ of functions $V \to \mathbb{Z}/p\mathbb{Z}$ whose pairwise differences are bent
(for $p > 1$, $n \ge 1$, and a primitive $p$-th root of unity $\zeta$) produces a set of
$|S| + 1$ pairwise mutually unbiased orthonormal basis sets in $\mathbb{C}^{p^n}$. -/
theorem pairwise_areMutuallyUnbiased_oddMUBCollection {p n : ℕ} [NeZero p] (hp : 1 < p)
    (hn : 1 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {S : Set ((Fin n → ZMod p) → ZMod p)}
    (hS : S.Pairwise (fun B₁ B₂ ↦ IsBentModP p n (B₁ - B₂))) :
    (∀ M ∈ oddMUBCollection p n ζ S,
      QuantumInformation.IsOrthonormalBasisSet (EuclideanSpace ℂ (Fin n → ZMod p)) M) ∧
      (oddMUBCollection p n ζ S).Pairwise
        (QuantumInformation.AreMutuallyUnbiased (EuclideanSpace ℂ (Fin n → ZMod p))) ∧
      (oddMUBCollection p n ζ S).ncard = S.ncard + 1 := by
  classical
  have hd : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ZMod p)) := by
    rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hp2 : 2 ≤ p := hp
    have hp1 : 2 ≤ p ^ 1 := by simpa using hp2
    exact hp1.trans (Nat.pow_le_pow_right (by omega) hn)
  have hfinS : S.Finite := Set.toFinite S
  have hinj : Set.InjOn (oddBentBasis p n ζ) S := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    have hmub := areMutuallyUnbiased_oddBentBasis_of_isBentModP hp hζ
      (hS hB₂ hB₁ (Ne.symm hne))
    rw [heq] at hmub
    exact QuantumInformation.not_areMutuallyUnbiased_self hd _ hmub
  have hnot : stdMUBBasis p n ∉ oddBentBasis p n ζ '' S := by
    rintro ⟨B, _, heq⟩
    have hmub := areMutuallyUnbiased_stdMUBBasis_oddBentBasis hζ B
    rw [heq] at hmub
    exact QuantumInformation.not_areMutuallyUnbiased_self hd _ hmub
  refine ⟨?_, ?_, ?_⟩
  · rintro M (rfl | ⟨B, _, rfl⟩)
    · exact isOrthonormalBasisSet_stdMUBBasis p n
    · exact isOrthonormalBasisSet_oddBentBasis hζ B
  · rintro M₁ (rfl | ⟨B₁, hB₁, rfl⟩) M₂ (rfl | ⟨B₂, hB₂, rfl⟩) hne
    · exact (hne rfl).elim
    · exact areMutuallyUnbiased_stdMUBBasis_oddBentBasis hζ B₂
    · exact (areMutuallyUnbiased_stdMUBBasis_oddBentBasis hζ B₁).symm
    · have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg (oddBentBasis p n ζ) h)
      exact areMutuallyUnbiased_oddBentBasis_of_isBentModP hp hζ (hS hB₂ hB₁ hBne.symm)
  · rw [oddMUBCollection_def, Set.ncard_insert_of_notMem hnot (hfinS.image _), hinj.ncard_image]

/-- **Kantor's bent-function MUB theorem**: for any prime $p$, dimension $n \ge 1$, primitive
$p$-th root of unity $\zeta \in \mathbb{C}$, and mubent set $\beth$ of functions
$(\mathrm{Fin}\,n \to \mathbb{Z}/p\mathbb{Z}) \to \mathbb{Z}/p\mathbb{Z}$, the collection
$\{\mathfrak{M}_\infty\} \cup \{\mathfrak{M}_B \mid B \in \beth\}$ is a complete set of mutually
unbiased bases in `EuclideanSpace ℂ (Fin n → ZMod p)`. -/
theorem main_bent {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {beth : Set ((Fin n → ZMod p) → ZMod p)} (hbeth : IsMubentSetModP p n beth) :
    QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin n → ZMod p))
      (oddMUBCollection p n ζ beth) := by
  have hdim_pos : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ZMod p)) := by
    rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact pow_pos (Fact.out : p.Prime).pos n
  obtain ⟨hbasis, hpair, hcard⟩ :=
    pairwise_areMutuallyUnbiased_oddMUBCollection (Fact.out : p.Prime).one_lt hn hζ hbeth.2
  rw [QuantumInformation.isCompleteMUBSet_iff]
  refine ⟨hdim_pos, hbasis, hpair, ?_⟩
  rw [hcard, hbeth.1, finrank_euclideanSpace]

end MUBConstruction

end Papers.arxiv_2605_17594
