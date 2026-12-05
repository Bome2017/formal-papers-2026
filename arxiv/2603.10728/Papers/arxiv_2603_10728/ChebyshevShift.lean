module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On the leading and penultimate leading coefficients for NRS(2) applied to a cubic
polynomial", arXiv:2603.10728 (2026-03-11), https://arxiv.org/abs/2603.10728. Original paper
copyright (c) 2026 Mario DeFranco, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2603_10728.Defs

/-!
# Chebyshev Positive Cone and the Shift Ring $\tilde{\mathrm{CH}}_2$

Develops the Chebyshev-positive cone $\mathrm{CH}_2^+$ in $\mathbb{Z}[X]$ and the non-commutative
Chebyshev shift ring $\tilde{\mathrm{CH}}_2$ from Section 2 of Mario DeFranco, *On the leading and
penultimate leading coefficients for NRS(2) applied to a cubic polynomial* (`arXiv:2603.10728`),
building on `Papers.«arxiv-2603.10728».Defs`.

## Main declarations

- **Chebyshev positive cone** (`Papers.«arxiv-2603.10728»`): `chebyshevS_mul_chebyshevS`
  (Clebsch–Gordan expansion) and closure of `IsCHPos` under `0`, `1`, `Chebyshev.S`, `+`, sums,
  `ℕ`-scaling, and `*`.
- **Shift ring** (`Papers.«arxiv-2603.10728».ChebyshevShift`):
  - Basis and shifts: `ti_injective`, `eq_sum_ti`, `lhom_ext`, `shift_ti`, `shift_zero`,
    `shift_comp_shift`, `shift_shift`.
  - $R[X]$-action ($X \mapsto S_{-1} + S_1$): `instModulePolynomial`, `X_smul`, `X_smul_ti`,
    `polynomialC_smul`, `shift_smul`, `chebyshevS_smul_ti_nat`, `chebyshevS_neg_one_smul`,
    `chebyshevS_neg_sub_two_smul`.
  - Projection `proj` ($\tilde{h}_i \mapsto S_i$) and Laurent equivalence `toLaurent`
    ($\tilde{h}_i \mapsto T^i$) with cancellation of $T - T^{-1}$.
  - Non-unital ring via `g₁ * g₂ = proj R g₁ • g₂` (Section 2, Lemma 3 `\label{l action}`):
    `mul_eq_proj_smul`, `chebyshevS_smul_eq_ti_mul` (valid for all $i \in \mathbb{Z}$, generalizing
    the $i \ge 0$ statement at line 122 of `NRS_2_d3_pen.tex`), `proj_mul`, `ti_zero_mul`,
    `shift_mul`, `ti_mul_ti_nat`, `ti_neg_one_mul`, `ti_neg_sub_two_mul`.
-/

namespace Papers.arxiv_2603_10728

open Polynomial
open scoped Polynomial LaurentPolynomial

public section

/-! ### 1. Chebyshev positive cone in `ℤ[X]` -/

section ChebyshevCone

/-- Clebsch–Gordan product expansion for rescaled Chebyshev polynomials of the second kind over
any commutative ring `R`. -/
theorem chebyshevS_mul_chebyshevS {R : Type*} [CommRing R] (a b : ℕ) :
    Polynomial.Chebyshev.S R a * Polynomial.Chebyshev.S R b =
      ∑ j ∈ Finset.range (min a b + 1),
        Polynomial.Chebyshev.S R (↑((a : ℤ) - b).natAbs + 2 * (j : ℤ)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [mul_comm, this b a (Nat.le_of_not_ge hab), min_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((a : ℤ) - b).natAbs = ((b : ℤ) - a).natAbs by omega]
  rw [min_eq_left hab]
  have hdiff : ∀ j : ℕ, ↑((a : ℤ) - b).natAbs + 2 * (j : ℤ) =
      ((b - a : ℕ) : ℤ) + 2 * (j : ℤ) := fun j ↦ by omega
  simp_rw [hdiff]
  clear hdiff
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rcases a with _ | _ | a
    · simp
    · simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one,
        Polynomial.Chebyshev.S_one, Nat.cast_zero, mul_zero, add_zero, Nat.cast_sub hab]
      rw [show (b : ℤ) - 1 + 2 * 1 = (b : ℤ) + 1 by ring]
      linear_combination -(Polynomial.Chebyshev.S_add_one R b)
    · have ih1 := ih (a + 1) (by omega) b (by omega)
      have ih0 := ih a (by omega) b (by omega)
      push_cast at ih1 ih0 ⊢
      rw [show (a : ℤ) + 1 + 1 = (a : ℤ) + 2 by ring, Polynomial.Chebyshev.S_add_two, sub_mul,
        mul_assoc, ih1, ih0, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (a + 2),
          X * Polynomial.Chebyshev.S R (((b - (a + 1) : ℕ) : ℤ) + 2 * (j : ℤ)) =
            Polynomial.Chebyshev.S R (((b - (a + 2) : ℕ) : ℤ) + 2 * ((j + 1 : ℕ) : ℤ)) +
              Polynomial.Chebyshev.S R (((b - (a + 2) : ℕ) : ℤ) + 2 * (j : ℤ)) := fun j _ ↦ by
        have hs := Polynomial.Chebyshev.S_add_one R (((b - (a + 1) : ℕ) : ℤ) + 2 * (j : ℤ))
        rw [show (((b - (a + 1) : ℕ) : ℤ) + 2 * (j : ℤ)) + 1 =
            ((b - (a + 2) : ℕ) : ℤ) + 2 * ((j + 1 : ℕ) : ℤ) by omega,
          show (((b - (a + 1) : ℕ) : ℤ) + 2 * (j : ℤ)) - 1 =
            ((b - (a + 2) : ℕ) : ℤ) + 2 * (j : ℤ) by omega] at hs
        linear_combination -hs
      have hshift :
          ∑ j ∈ Finset.range (a + 2),
              Polynomial.Chebyshev.S R (((b - (a + 2) : ℕ) : ℤ) + 2 * ((j + 1 : ℕ) : ℤ)) =
            (∑ j ∈ Finset.range (a + 1),
              Polynomial.Chebyshev.S R (((b - a : ℕ) : ℤ) + 2 * (j : ℤ))) +
              Polynomial.Chebyshev.S R (((b - (a + 2) : ℕ) : ℤ) + 2 * ((a + 2 : ℕ) : ℤ)) := by
        rw [Finset.sum_range_succ (n := a + 1)]
        exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ congrArg _ (by omega))
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hshift,
        Finset.sum_range_succ _ (a + 2)]
      abel

/-- Characterization of `IsCHPos` in terms of `ℕ`-indexed multisets. -/
theorem isCHPos_iff_exists_multisetNat (p : ℤ[X]) :
    IsCHPos p ↔ ∃ M : Multiset ℕ, p = (M.map fun i : ℕ ↦ Polynomial.Chebyshev.S ℤ i).sum := by
  rw [isCHPos_def]
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨M.map Int.toNat, ?_⟩
    rw [Multiset.map_map]
    exact congrArg Multiset.sum
      (Multiset.map_congr rfl fun i hi ↦ by simp [Int.toNat_of_nonneg (hM i hi)])
  · rintro ⟨M, rfl⟩
    exact ⟨M.map Nat.cast, fun i hi ↦ by
      rcases Multiset.mem_map.mp hi with ⟨n, _, rfl⟩; exact Int.natCast_nonneg n,
      by rw [Multiset.map_map]; rfl⟩

@[simp] theorem isCHPos_zero : IsCHPos 0 :=
  (isCHPos_def 0).mpr ⟨0, fun _ h ↦ absurd h (Multiset.notMem_zero _), by simp⟩

/-- Every nonnegative-index `Polynomial.Chebyshev.S ℤ i` belongs to `IsCHPos`. -/
theorem isCHPos_chebyshevS (i : ℕ) : IsCHPos (Polynomial.Chebyshev.S ℤ i) :=
  (isCHPos_def _).mpr
    ⟨{(i : ℤ)}, fun j hj ↦ by rw [Multiset.mem_singleton.mp hj]; exact Int.natCast_nonneg i,
      by simp⟩

/-- One belongs to `IsCHPos`, since `1 = Polynomial.Chebyshev.S ℤ 0`. -/
theorem isCHPos_one : IsCHPos 1 := by simpa using isCHPos_chebyshevS 0

/-- `IsCHPos` is closed under addition. -/
theorem IsCHPos.add {p q : ℤ[X]} (hp : IsCHPos p) (hq : IsCHPos q) : IsCHPos (p + q) := by
  rcases (isCHPos_def p).mp hp with ⟨M₁, hM₁, rfl⟩
  rcases (isCHPos_def q).mp hq with ⟨M₂, hM₂, rfl⟩
  exact (isCHPos_def _).mpr
    ⟨M₁ + M₂, fun i hi ↦ (Multiset.mem_add.mp hi).elim (hM₁ i) (hM₂ i), by simp⟩

/-- `IsCHPos` is closed under finite sums. -/
theorem IsCHPos.sum {ι : Type*} (s : Finset ι) {f : ι → ℤ[X]} (hf : ∀ i ∈ s, IsCHPos (f i)) :
    IsCHPos (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `IsCHPos` is closed under natural-number scalar multiplication. -/
theorem IsCHPos.smul_nat {p : ℤ[X]} (n : ℕ) (hp : IsCHPos p) : IsCHPos (n • p) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact ih.add hp

/-- `IsCHPos` is closed under polynomial multiplication. -/
theorem IsCHPos.mul {p q : ℤ[X]} (hp : IsCHPos p) (hq : IsCHPos q) : IsCHPos (p * q) := by
  have mul_cheb : ∀ a b : ℕ, IsCHPos (Polynomial.Chebyshev.S ℤ a * Polynomial.Chebyshev.S ℤ b) :=
    fun a b ↦ by
      rw [chebyshevS_mul_chebyshevS]
      refine IsCHPos.sum _ fun j _ ↦ ?_
      rw [show ↑((a : ℤ) - b).natAbs + 2 * (j : ℤ) =
          (((a : ℤ) - b).natAbs + 2 * j : ℕ) by push_cast; ring]
      exact isCHPos_chebyshevS _
  have mul_left : ∀ (a : ℕ) (M : Multiset ℕ),
      IsCHPos
        (Polynomial.Chebyshev.S ℤ a * (M.map fun i : ℕ ↦ Polynomial.Chebyshev.S ℤ i).sum) :=
    fun a M ↦ by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons b M ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, mul_add]
        exact (mul_cheb a b).add ih
  rcases (isCHPos_iff_exists_multisetNat p).mp hp with ⟨M₁, rfl⟩
  rcases (isCHPos_iff_exists_multisetNat q).mp hq with ⟨M₂, rfl⟩
  clear hp hq
  induction M₁ using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_mul]
    exact (mul_left a M₂).add ih

end ChebyshevCone

/-! ### 2. The Chebyshev shift ring `ChebyshevShift R` -/

namespace ChebyshevShift

noncomputable section

section BasisAndShift

variable (R : Type*) [Semiring R]

/-- Over a nontrivial semiring, the basis elements `ti R i` are pairwise distinct. -/
theorem ti_injective [Nontrivial R] : Function.Injective (ti R) :=
  fun _ _ h ↦ Finsupp.single_left_injective (one_ne_zero (α := R))
    (congrArg ChebyshevShift.toFinsupp h)

/-- Expansion of any element of `ChebyshevShift R` in the basis `ti R i`. -/
theorem eq_sum_ti (g : ChebyshevShift R) :
    g = ∑ i ∈ g.toFinsupp.support, g.toFinsupp i • ti R i := by
  apply toFinsupp_injective
  rw [toFinsupp_sum]
  conv_lhs => rw [← Finsupp.sum_single g.toFinsupp]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [toFinsupp_smul, toFinsupp_ti, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Two `R`-linear maps out of `ChebyshevShift R` agree iff they agree on all `ti R i`. -/
theorem lhom_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : ChebyshevShift R →ₗ[R] M} (h : ∀ i : ℤ, f (ti R i) = g (ti R i)) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  rw [eq_sum_ti R x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, h i]

@[simp, grind =] theorem shift_ti (k i : ℤ) : shift R k (ti R i) = ti R (i + k) := by
  ext; simp [shift_def, Finsupp.mapDomain_single]

@[simp, grind =] theorem shift_zero (g : ChebyshevShift R) : shift R 0 g = g := by
  ext i; simp [shift_def]

/-- Composition of two shift operators adds their offsets. -/
theorem shift_comp_shift (k₁ k₂ : ℤ) : (shift R k₁).comp (shift R k₂) = shift R (k₁ + k₂) :=
  lhom_ext R fun i ↦ by simp [add_assoc, add_comm k₂ k₁]

@[simp, grind =] theorem shift_shift (k₁ k₂ : ℤ) (g : ChebyshevShift R) :
    shift R k₁ (shift R k₂ g) = shift R (k₁ + k₂) g :=
  DFunLike.congr_fun (shift_comp_shift R k₁ k₂) g

end BasisAndShift

section PolynomialAction

variable (R : Type*) [CommSemiring R]

/-- The $R[X]$-module structure on `ChebyshevShift R` induced by `Polynomial.aeval (actX R)`. -/
instance instModulePolynomial : Module R[X] (ChebyshevShift R) :=
  Module.compHom (ChebyshevShift R) (Polynomial.aeval (actX R)).toRingHom

/-- Scalar compatibility between `R`, `R[X]`, and `ChebyshevShift R`. -/
instance instIsScalarTowerPolynomial : IsScalarTower R R[X] (ChebyshevShift R) where
  smul_assoc r p g := by
    change (Polynomial.aeval (actX R) (r • p)) g = r • (Polynomial.aeval (actX R) p) g
    rw [map_smul]; rfl

variable {R}

/-- Action of `Polynomial.X` on `ChebyshevShift R`. -/
theorem X_smul (g : ChebyshevShift R) :
    (Polynomial.X : R[X]) • g = shift R (-1) g + shift R 1 g := by
  change (Polynomial.aeval (actX R) Polynomial.X) g = _
  rw [Polynomial.aeval_X]; rfl

@[simp, grind =] theorem X_smul_ti (i : ℤ) :
    (Polynomial.X : R[X]) • ti R i = ti R (i - 1) + ti R (i + 1) := by
  rw [X_smul, shift_ti, shift_ti, ← sub_eq_add_neg]

@[simp] theorem polynomialC_smul (r : R) (g : ChebyshevShift R) :
    (Polynomial.C r : R[X]) • g = r • g := by
  rw [Polynomial.C_eq_algebraMap, algebraMap_smul]

/-- Shift operators commute with the `R[X]`-module action on `ChebyshevShift R`. -/
theorem shift_smul (k : ℤ) (p : R[X]) (g : ChebyshevShift R) :
    shift R k (p • g) = p • shift R k g := by
  have hX : ∀ x : ChebyshevShift R,
      shift R k ((Polynomial.X : R[X]) • x) = (Polynomial.X : R[X]) • shift R k x := fun x ↦ by
    simp only [X_smul, map_add, shift_shift, add_comm k (-1), add_comm k 1]
  induction p using Polynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [add_smul, map_add, hp, hq]
  | monomial n r ih =>
    have hmul : Polynomial.C r * Polynomial.X ^ (n + 1) =
        Polynomial.X * (Polynomial.C r * Polynomial.X ^ n) := by ring
    rw [hmul, mul_smul Polynomial.X, hX, ih, ← mul_smul Polynomial.X]

end PolynomialAction

section ChebyshevAction

variable {R : Type*} [CommRing R]

/-- Action of a nonnegative-index Chebyshev polynomial `S R n` on `ti R k`. -/
theorem chebyshevS_smul_ti_nat (n : ℕ) (k : ℤ) :
    Polynomial.Chebyshev.S R n • ti R k =
      ∑ j ∈ Finset.range (n + 1), ti R (k - (n : ℤ) + 2 * (j : ℤ)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Finset.sum_range_succ, sub_eq_add_neg]; ring_nf
  | more n ih0 ih1 =>
    push_cast at ih1 ⊢
    rw [Polynomial.Chebyshev.S_add_two, sub_smul, mul_smul, ih1, ih0, Finset.smul_sum]
    have hX : ∀ j ∈ Finset.range (n + 2),
        (Polynomial.X : R[X]) • ti R (k - ((n : ℤ) + 1) + 2 * (j : ℤ)) =
          ti R (k - ((n : ℤ) + 2) + 2 * (j : ℤ)) +
            ti R (k - (n : ℤ) + 2 * (j : ℤ)) := fun j _ ↦ by
      rw [X_smul_ti]; congr 2 <;> ring
    have hs2 :
        ∑ j ∈ Finset.range (n + 2), ti R (k - (n : ℤ) + 2 * (j : ℤ)) =
          (∑ j ∈ Finset.range (n + 1), ti R (k - (n : ℤ) + 2 * (j : ℤ))) +
            ti R (k - (n : ℤ) + 2 * ((n + 1 : ℕ) : ℤ)) := Finset.sum_range_succ _ (n + 1)
    have htop : ti R (k - (n : ℤ) + 2 * ((n + 1 : ℕ) : ℤ)) =
        ti R (k - ((n : ℤ) + 2) + 2 * ((n + 2 : ℕ) : ℤ)) := by
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, hs2, htop,
      Finset.sum_range_succ _ (n + 2)]
    abel

/-- `Polynomial.Chebyshev.S R (-1)` annihilates every element of `ChebyshevShift R`. -/
theorem chebyshevS_neg_one_smul (g : ChebyshevShift R) :
    Polynomial.Chebyshev.S R (-1) • g = 0 := by simp

/-- Reflection identity `S R (-n - 2) • g = -(S R n • g)` in `ChebyshevShift R`. -/
theorem chebyshevS_neg_sub_two_smul (n : ℤ) (g : ChebyshevShift R) :
    Polynomial.Chebyshev.S R (-n - 2) • g = -(Polynomial.Chebyshev.S R n • g) := by
  simp [neg_smul]

end ChebyshevAction

section ProjectionAndLaurent

variable (R : Type*) [CommRing R]

/-- The canonical $R[X]$-linear projection $L : \tilde{\mathrm{CH}}_2 \to R[X]$ sending each
generator $\tilde{h}_i$ to `Polynomial.Chebyshev.S R i`. -/
@[expose] def proj : ChebyshevShift R →ₗ[R[X]] R[X] where
  toFun g := Finsupp.linearCombination R (Polynomial.Chebyshev.S R) g.toFinsupp
  map_add' f g := by simp [map_add]
  map_smul' p g := by
    let f : ChebyshevShift R →ₗ[R] R[X] :=
      (Finsupp.linearCombination R (Polynomial.Chebyshev.S R)).comp
        (linearEquivFinsupp R).toLinearMap
    change f (p • g) = p * f g
    have hti : ∀ i : ℤ, f (ti R i) = Polynomial.Chebyshev.S R i := fun i ↦ by
      simp [f, toFinsupp_ti]
    have hX : ∀ x : ChebyshevShift R, f ((Polynomial.X : R[X]) • x) = X * f x := fun x ↦ by
      have hx : f.comp (actX R) = (LinearMap.mulLeft R (Polynomial.X : R[X])).comp f := by
        refine lhom_ext R fun i ↦ ?_
        simp only [LinearMap.comp_apply, actX_def, map_add, shift_ti, hti,
          LinearMap.mulLeft_apply, ← sub_eq_add_neg]
        linear_combination Polynomial.Chebyshev.S_add_one R i
      simpa [X_smul, actX_def] using DFunLike.congr_fun hx x
    induction p using Polynomial.induction_on with
    | C r => simp [f, Polynomial.C_mul']
    | add p q hp hq => simp only [add_smul, map_add, hp, hq, add_mul]
    | monomial n r ih =>
      have hmul : Polynomial.C r * Polynomial.X ^ (n + 1) =
          Polynomial.X * (Polynomial.C r * Polynomial.X ^ n) := by ring
      rw [hmul, mul_smul, hX, ih]; ring

/-- Definitional unfolding of the canonical projection `proj R`. -/
theorem proj_def (g : ChebyshevShift R) :
    proj R g = g.toFinsupp.sum fun i c ↦ c • Polynomial.Chebyshev.S R i :=
  Finsupp.linearCombination_apply _ _

@[simp, grind =] theorem proj_ti (i : ℤ) : proj R (ti R i) = Polynomial.Chebyshev.S R i := by
  change Finsupp.linearCombination R (Polynomial.Chebyshev.S R) (ti R i).toFinsupp = _
  simp [toFinsupp_ti]

/-- The generator `ti R (-1)` lies in the kernel of `proj R`. -/
theorem proj_ti_neg_one : proj R (ti R (-1)) = 0 := by simp

/-- For `0 ≤ i`, `proj R (ti R i)` equals `Polynomial.Chebyshev.S R i.toNat`. -/
theorem proj_ti_of_nonneg {i : ℤ} (hi : 0 ≤ i) :
    proj R (ti R i) = Polynomial.Chebyshev.S R (i.toNat : ℤ) := by
  rw [proj_ti, Int.toNat_of_nonneg hi]

/-- For `i < -1`, `proj R (ti R i) = -Polynomial.Chebyshev.S R ((-i - 2).toNat : ℤ)`. -/
theorem proj_ti_of_lt_neg_one {i : ℤ} (hi : i < -1) :
    proj R (ti R i) = -Polynomial.Chebyshev.S R ((-i - 2).toNat : ℤ) := by
  have hnn : 0 ≤ -i - 2 := by omega
  have heq : i = -(-i - 2) - 2 := by omega
  rw [proj_ti, Int.toNat_of_nonneg hnn]
  conv_lhs => rw [heq, Polynomial.Chebyshev.S_neg_sub_two]

/-- `proj R` is `R[X]`-linear. -/
theorem proj_smul_poly (p : R[X]) (g : ChebyshevShift R) :
    proj R (p • g) = p * proj R g := (proj R).map_smul p g

end ProjectionAndLaurent

section LaurentBridge

/-- The canonical `R`-linear isomorphism from `ChebyshevShift R` to `R[T;T⁻¹]` sending `ti R i`
to `LaurentPolynomial.T i`. -/
@[expose] def toLaurent (R : Type*) [Semiring R] : ChebyshevShift R ≃ₗ[R] R[T;T⁻¹] where
  toFun g := AddMonoidAlgebra.ofCoeff g.toFinsupp
  invFun p := ⟨p.coeff⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `toLaurent R`. -/
theorem toLaurent_def {R : Type*} [Semiring R] (g : ChebyshevShift R) :
    toLaurent R g = AddMonoidAlgebra.ofCoeff g.toFinsupp := rfl

@[simp, grind =] theorem toLaurent_ti {R : Type*} [Semiring R] (i : ℤ) :
    toLaurent R (ti R i) = LaurentPolynomial.T i := rfl

@[simp, grind =] theorem toLaurent_symm_T {R : Type*} [Semiring R] (i : ℤ) :
    (toLaurent R).symm (LaurentPolynomial.T i) = ti R i := rfl

@[simp] theorem toLaurent_shift {R : Type*} [Semiring R] (k : ℤ) (g : ChebyshevShift R) :
    toLaurent R (shift R k g) = LaurentPolynomial.T k * toLaurent R g := by
  rw [eq_sum_ti R g]
  simp only [map_sum, map_smul, shift_ti, toLaurent_ti, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [LaurentPolynomial.T_mul, smul_mul_assoc, ← LaurentPolynomial.T_mul,
      ← LaurentPolynomial.T_add, add_comm k i]

/-- Under `toLaurent R`, the `R[X]`-module action becomes multiplication by
`Polynomial.eval₂ LaurentPolynomial.C (T 1 + T (-1)) p`. -/
theorem toLaurent_smul_poly {R : Type*} [CommSemiring R] (p : R[X]) (g : ChebyshevShift R) :
    toLaurent R (p • g) =
      Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) p *
        toLaurent R g := by
  have hX : ∀ x : ChebyshevShift R,
      toLaurent R ((Polynomial.X : R[X]) • x) =
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * toLaurent R x := fun x ↦ by
    rw [X_smul, map_add, toLaurent_shift, toLaurent_shift, add_comm]; ring
  induction p using Polynomial.induction_on with
  | C r => simp [LaurentPolynomial.smul_eq_C_mul]
  | add p q hp hq => simp only [add_smul, map_add, Polynomial.eval₂_add, add_mul, hp, hq]
  | monomial n r ih =>
    have hmul : Polynomial.C r * Polynomial.X ^ (n + 1) =
        Polynomial.X * (Polynomial.C r * Polynomial.X ^ n) := by ring
    rw [hmul, mul_smul Polynomial.X, hX, ih]
    conv_rhs => rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]
    ring

private theorem coeff_T_mul {R : Type*} [Ring R] (m k : ℤ) (p : R[T;T⁻¹]) :
    (LaurentPolynomial.T m * p).coeff k = p.coeff (k - m) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | C_mul_T n a =>
    rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add, add_comm n m,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> first | rfl | omega

/-- Over any ring `R`, left multiplication by `LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)` in
`R[T;T⁻¹]` is injective. -/
theorem T_one_sub_T_neg_one_mul_left_cancel {R : Type*} [Ring R] {p q : R[T;T⁻¹]}
    (h : (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * p =
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * q) : p = q := by
  suffices hzero : ∀ r : R[T;T⁻¹],
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * r = 0 → r = 0 from
    sub_eq_zero.mp (hzero (p - q) (by rw [mul_sub, h, sub_self]))
  intro r hr
  by_contra hr0
  have hne : r.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 ↦ hr0 (AddMonoidAlgebra.ext h0)
  let n := r.coeff.support.max' hne
  have hc := congrArg (fun x : R[T;T⁻¹] ↦ x.coeff (n + 1)) hr
  rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T_mul, coeff_T_mul,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, show n + 1 - 1 = n by omega,
    show n + 1 - -1 = n + 2 by omega] at hc
  have hnot : n + 2 ∉ r.coeff.support := fun hmem ↦ by
    have hle := r.coeff.support.le_max' (n + 2) hmem; omega
  rw [Finsupp.notMem_support_iff.mp hnot, sub_zero] at hc
  exact Finsupp.mem_support_iff.mp (r.coeff.support.max'_mem hne) hc

/-- Over any commutative ring `R`, `LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)` is regular
in `R[T;T⁻¹]`. -/
theorem isRegular_T_one_sub_T_neg_one (R : Type*) [CommRing R] :
    IsRegular (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : R[T;T⁻¹]) := by
  refine isRegular_iff.mpr ⟨fun _ _ h ↦ T_one_sub_T_neg_one_mul_left_cancel h, fun p q h ↦ ?_⟩
  dsimp only at h
  rw [mul_comm p, mul_comm q] at h
  exact T_one_sub_T_neg_one_mul_left_cancel h

end LaurentBridge

section RingStructure

variable {R : Type*} [CommRing R]

/-- Non-commutative multiplication on `ChebyshevShift R` defined by `g₁ * g₂ = proj R g₁ • g₂`. -/
instance instMul : Mul (ChebyshevShift R) := ⟨fun g₁ g₂ ↦ proj R g₁ • g₂⟩

/-- Multiplication in `ChebyshevShift R` equals left scalar action by `proj R`:
`g₁ * g₂ = proj R g₁ • g₂`. -/
theorem mul_eq_proj_smul (g₁ g₂ : ChebyshevShift R) : g₁ * g₂ = proj R g₁ • g₂ := rfl

/-- Non-unital ring structure on `ChebyshevShift R`. -/
instance instNonUnitalRing : NonUnitalRing (ChebyshevShift R) :=
  { instAddCommGroup with
    left_distrib := fun _ _ _ ↦ by simp only [mul_eq_proj_smul, smul_add]
    right_distrib := fun _ _ _ ↦ by simp only [mul_eq_proj_smul, map_add, add_smul]
    zero_mul := fun _ ↦ by simp only [mul_eq_proj_smul, map_zero, zero_smul]
    mul_zero := fun _ ↦ by simp only [mul_eq_proj_smul, smul_zero]
    mul_assoc := fun _ _ _ ↦ by simp only [mul_eq_proj_smul, proj_smul_poly, mul_smul] }

/-- Commutativity of scalar multiplication by `R` with right multiplication in `ChebyshevShift R`.
-/
instance instSMulCommClass :
    SMulCommClass R (ChebyshevShift R) (ChebyshevShift R) where
  smul_comm r g₁ g₂ := by
    simp only [smul_eq_mul, mul_eq_proj_smul]
    conv_rhs => rw [← polynomialC_smul r g₂, ← mul_smul, mul_comm (proj R g₁) (Polynomial.C r),
      mul_smul, polynomialC_smul]

/-- Associativity of scalar multiplication by `R` with left multiplication in `ChebyshevShift R`.
-/
instance instIsScalarTower :
    IsScalarTower R (ChebyshevShift R) (ChebyshevShift R) where
  smul_assoc r g₁ g₂ := by
    simp only [smul_eq_mul, mul_eq_proj_smul]; rw [LinearMap.map_smul_of_tower, smul_assoc]

/-- Left action of `Polynomial.Chebyshev.S R i` equals left multiplication by `ti R i`. -/
theorem chebyshevS_smul_eq_ti_mul (i : ℤ) (g : ChebyshevShift R) :
    Polynomial.Chebyshev.S R i • g = ti R i * g := by rw [mul_eq_proj_smul, proj_ti]

@[simp, grind =] theorem proj_mul (g₁ g₂ : ChebyshevShift R) :
    proj R (g₁ * g₂) = proj R g₁ * proj R g₂ := by rw [mul_eq_proj_smul, proj_smul_poly]

@[simp, grind =] theorem ti_zero_mul (g : ChebyshevShift R) : ti R 0 * g = g := by
  rw [mul_eq_proj_smul, proj_ti, Polynomial.Chebyshev.S_zero, one_smul]

/-- Shift operators commute with left multiplication in `ChebyshevShift R`. -/
theorem shift_mul (k : ℤ) (g₁ g₂ : ChebyshevShift R) :
    shift R k (g₁ * g₂) = g₁ * shift R k g₂ := by
  rw [mul_eq_proj_smul, shift_smul, ← mul_eq_proj_smul]

/-- Explicit expansion of `ti R a * ti R b` for `a : ℕ` and `b : ℤ`. -/
theorem ti_mul_ti_nat (a : ℕ) (b : ℤ) :
    ti R a * ti R b = ∑ j ∈ Finset.range (a + 1), ti R (b - (a : ℤ) + 2 * (j : ℤ)) := by
  rw [mul_eq_proj_smul, proj_ti, chebyshevS_smul_ti_nat]

@[simp, grind =] theorem ti_neg_one_mul (g : ChebyshevShift R) : ti R (-1) * g = 0 := by
  rw [mul_eq_proj_smul, proj_ti_neg_one, zero_smul]

/-- Reflection identity `ti R (-n - 2) * g = -(ti R n * g)`. -/
theorem ti_neg_sub_two_mul (n : ℤ) (g : ChebyshevShift R) :
    ti R (-n - 2) * g = -(ti R n * g) := by
  rw [mul_eq_proj_smul, proj_ti, chebyshevS_neg_sub_two_smul, ← chebyshevS_smul_eq_ti_mul]

end RingStructure

end

end ChebyshevShift

end

end Papers.arxiv_2603_10728
