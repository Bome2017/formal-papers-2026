module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril, José L. Ramírez, Samuel
   Ramírez, "Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections",
   arXiv:2609.30097, https://arxiv.org/abs/2609.30097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30097.Polyominoes
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Catalytic and First-Column Generating Functions for Fibonacci Polyominoes

This module formalizes the catalytic and area-semiperimeter generating functions, the infinite
$q$-series quotient formula, the area-first-column rational generating function, and exact
Fibonacci enumerations of Section 2 (through Corollary 2.2) of Jean-Luc Baril, José L. Ramírez,
and Samuel Ramírez, *Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections*
(`arXiv:2609.30097`), under standard Lean axioms. Corollary 2.3 and Subsections 2.1–2.2 are
formalized in `Papers.arxiv_2609_30097.AreaSeries` and
`Papers.arxiv_2609_30097.PerimeterSeries`.

## Main declarations
- `Papers.arxiv_2609_30097.fibCatalyticGF`, `Papers.arxiv_2609_30097.fibAreaPerimGF`,
  `Papers.arxiv_2609_30097.shiftCatalytic`,
  `Papers.arxiv_2609_30097.fibCatalyticGF_functional_eq`,
  `Papers.arxiv_2609_30097.fibAreaPerimGF_eq`: catalytic generating function $F(x, y, q; s)$,
  trivariate area-semiperimeter generating function $F(x, y, q)$, catalytic functional equation,
  and infinite $q$-series quotient formula.
- `Papers.arxiv_2609_30097.fibAreaGF`, `Papers.arxiv_2609_30097.fibPolysOfArea_card`,
  `Papers.arxiv_2609_30097.fibAreaFirstColGF`, `Papers.arxiv_2609_30097.fibAreaFirstColGF_eq`,
  `Papers.arxiv_2609_30097.fibPolysOfAreaFirstCol_card_diag`,
  `Papers.arxiv_2609_30097.fibPolysOfAreaFirstCol_card_of_ge`: area and first-column generating
  functions and exact Fibonacci enumerations.

## Source correspondence
- `main-2.tex`:
  - Section 2: `fibCatalyticGF`,
    `fibAreaPerimGF`, `fibCatalyticGF_functional_eq`, `fibAreaPerimGF_eq`.
  - Section 2, Corollary 2.2: `fibAreaGF`, `fibPolysOfArea_card`,
    `fibAreaFirstColGF`, `fibAreaFirstColGF_eq`, `fibPolysOfAreaFirstCol_card_diag`,
    `fibPolysOfAreaFirstCol_card_of_ge`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30097

open scoped PowerSeries

section CatalyticAndAreaPerim

private lemma invOfUnit_one_sub_C_mul_X {R : Type*} [CommRing R] (a : R) :
    PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 =
      PowerSeries.mk fun m ↦ a ^ m := by
  have h1 : PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X) = ((1 : Rˣ) : R) := by
    simp
  have hmul : (1 - PowerSeries.C a * PowerSeries.X) * (PowerSeries.mk fun m ↦ a ^ m) = 1 := by
    ext n; cases n with
    | zero => simp
    | succ m =>
      have hcomm : PowerSeries.C a * PowerSeries.X * (PowerSeries.mk fun k ↦ a ^ k) =
          (PowerSeries.C a * PowerSeries.mk fun k ↦ a ^ k) * PowerSeries.X := by ring
      rw [sub_mul, one_mul, map_sub, hcomm, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ', sub_self]
      simp [PowerSeries.coeff_one]
  calc PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1
      = PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 *
          ((1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk fun m ↦ a ^ m) := by
        rw [hmul, mul_one]
    _ = PowerSeries.mk fun m ↦ a ^ m := by
        rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 h1, one_mul]

/-- Every Fibonacci polyomino in `fibPolysOfPerim m n` belongs to `fibPolysOfAreaPerim m n k`
for a unique area $1 \le k \le m n$. -/
lemma fibPolysOfPerim_eq_biUnion_area (m n : ℕ) :
    fibPolysOfPerim m n = (Finset.Icc 1 (m * n)).biUnion (fibPolysOfAreaPerim m n) := by
  ext P
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_fibPolysOfAreaPerim, mem_fibPolysOfPerim]
  refine ⟨fun ⟨hx, hy⟩ ↦ ⟨P.area, ⟨P.area_pos, ?_⟩, hx, hy, rfl⟩, fun ⟨_, _, hx, hy, _⟩ ↦ ⟨hx, hy⟩⟩
  rw [P.area_eq_sum_colHeight]
  calc ∑ k ∈ Finset.range P.numCols, P.colHeight k
      ≤ ∑ _ ∈ Finset.range P.numCols, n :=
        Finset.sum_le_sum fun k _ ↦ (P.colHeight_le_yper k).trans_eq hy
    _ = m * n := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← P.xper_eq_numCols, hx]

/-- Generating function $F_h(x, y, q)$ for Fibonacci polyominoes of first-column height `h`. -/
noncomputable def fibFirstColSliceGF (h : ℕ) : (MvPolynomial (Fin 2) ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ P ∈ fibPolysOfAreaFirstCol n h,
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ P.xper *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ P.yper

lemma fibFirstColSliceGF_def (h : ℕ) : fibFirstColSliceGF h = PowerSeries.mk fun n ↦
    ∑ P ∈ fibPolysOfAreaFirstCol n h, (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ P.xper *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ P.yper := rfl

@[simp, grind =] lemma coeff_fibFirstColSliceGF (h n : ℕ) :
    PowerSeries.coeff n (fibFirstColSliceGF h) = ∑ P ∈ fibPolysOfAreaFirstCol n h,
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ P.xper *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ P.yper := PowerSeries.coeff_mk n _

/-- Generating function $F(x, y, q)$ for nonempty Fibonacci polyominoes by `xper`, `yper`, and
area. -/
noncomputable def fibAreaPerimGF : (MvPolynomial (Fin 2) ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ P ∈ fibPolysOfArea n,
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ P.xper *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ P.yper

lemma fibAreaPerimGF_def : fibAreaPerimGF = PowerSeries.mk fun n ↦ ∑ P ∈ fibPolysOfArea n,
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ P.xper *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ P.yper := rfl

@[simp, grind =] lemma coeff_fibAreaPerimGF (n : ℕ) : PowerSeries.coeff n fibAreaPerimGF =
    ∑ P ∈ fibPolysOfArea n, (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ P.xper *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ P.yper := PowerSeries.coeff_mk n _

@[simp, grind =] lemma fibPolysOfArea_zero : fibPolysOfArea 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP; have := mem_fibPolysOfArea.mp hP; have := P.area_pos; omega

@[simp, grind =] lemma constantCoeff_fibAreaPerimGF :
    PowerSeries.constantCoeff fibAreaPerimGF = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fibAreaPerimGF, fibPolysOfArea_zero,
    Finset.sum_empty]

/-- Extracting $[x^m y^r q^n] F(x, y, q)$ recovers `(fibPolysOfAreaPerim m r n).card`. -/
theorem coeff_monomial_fibAreaPerimGF (m r n : ℕ) :
    (PowerSeries.coeff n fibAreaPerimGF).coeff
      (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) r) =
      ((fibPolysOfAreaPerim m r n).card : ℤ) := by
  rw [coeff_fibAreaPerimGF, MvPolynomial.coeff_sum]
  have hterm : ∀ P : FibonacciPolyomino,
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ P.xper *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ P.yper).coeff
        (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) r) =
        if P.xper = m ∧ P.yper = r then 1 else 0 := fun P ↦ by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    congr 1; apply propext; refine ⟨fun heq ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  simp_rw [hterm]; rw [Finset.sum_boole]; norm_cast; congr 1; ext P
  simp [mem_fibPolysOfAreaPerim, mem_fibPolysOfArea, and_comm, and_left_comm]

/-- Catalytic generating function $F(x, y, q; s)$ for nonempty Fibonacci polyominoes by `xper`,
`yper`, first-column height, and area. -/
noncomputable def fibCatalyticGF : (MvPolynomial (Fin 3) ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ P ∈ fibPolysOfArea n,
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ P.xper *
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ) ^ P.yper *
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ P.colHeight 0

lemma fibCatalyticGF_def : fibCatalyticGF = PowerSeries.mk fun n ↦ ∑ P ∈ fibPolysOfArea n,
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ P.xper *
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ) ^ P.yper *
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ P.colHeight 0 := rfl

@[simp, grind =] lemma coeff_fibCatalyticGF (n : ℕ) : PowerSeries.coeff n fibCatalyticGF =
    ∑ P ∈ fibPolysOfArea n, (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ P.xper *
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ) ^ P.yper *
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ P.colHeight 0 := PowerSeries.coeff_mk n _

@[simp, grind =] lemma constantCoeff_fibCatalyticGF :
    PowerSeries.constantCoeff fibCatalyticGF = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fibCatalyticGF, fibPolysOfArea_zero,
    Finset.sum_empty]

/-- Embedding $\mathbb{Z}[x, y] \to \mathbb{Z}[x, y, s]$ sending `X 0 ↦ X 0` and `X 1 ↦ X 1`. -/
noncomputable def mvEmbedXY : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1]

@[simp] lemma mvEmbedXY_X_zero :
    mvEmbedXY (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [mvEmbedXY]

@[simp] lemma mvEmbedXY_X_one :
    mvEmbedXY (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [mvEmbedXY]

/-- Specialization $\mathbb{Z}[x, y, s] \to \mathbb{Z}[x, y]$ setting $s = 1$ (`X 2 ↦ 1`). -/
noncomputable def mvEvalSOne : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, 1]

@[simp] lemma mvEvalSOne_comp_mvEmbedXY : mvEvalSOne.comp mvEmbedXY = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext'
  · ext n; simp [mvEvalSOne, mvEmbedXY]
  · intro i; fin_cases i <;> simp [mvEvalSOne]

/-- Specializing $s = 1$ in $F(x, y, q; s)$ recovers $F(x, y, q)$. -/
theorem map_mvEvalSOne_fibCatalyticGF :
    PowerSeries.map mvEvalSOne fibCatalyticGF = fibAreaPerimGF := by
  apply PowerSeries.ext; intro n; simp [mvEvalSOne, map_sum]

/-- Decomposing $F(x, y, q; s)$ at area $n$ by first-column height $h$ recovers
$\sum_{h=1}^n F_h(x, y, q) s^h$. -/
theorem coeff_fibCatalyticGF_eq_sum_slice (n : ℕ) :
    PowerSeries.coeff n fibCatalyticGF = ∑ h ∈ Finset.Icc 1 n,
      mvEmbedXY (PowerSeries.coeff n (fibFirstColSliceGF h)) *
        (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ h := by
  rw [coeff_fibCatalyticGF]
  have hpart : fibPolysOfArea n = (Finset.Icc 1 n).biUnion (fibPolysOfAreaFirstCol n) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_fibPolysOfAreaFirstCol,
      mem_fibPolysOfArea]
    refine ⟨fun hP ↦ ⟨P.colHeight 0, ⟨P.one_le_colHeight P.numCols_pos,
      (P.colHeight_le_area 0).trans_eq hP⟩, hP, rfl⟩, fun ⟨_, _, hP, _⟩ ↦ hP⟩
  have hdisj : ((Finset.Icc 1 n : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fibPolysOfAreaFirstCol n) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ hP₁ hP₂ ↦ hne <| by
      rw [← (mem_fibPolysOfAreaFirstCol.mp hP₁).2, (mem_fibPolysOfAreaFirstCol.mp hP₂).2]
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [coeff_fibFirstColSliceGF, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ hP ↦ by
    rw [(mem_fibPolysOfAreaFirstCol.mp hP).2]; simp [mvEmbedXY]

/-- Coefficient homomorphism $\mathbb{Z}[x, y, s] \to (\mathbb{Z}[x, y, s])⟦q⟧$ sending
$s \mapsto s q$. -/
noncomputable def shiftCoeffHom : MvPolynomial (Fin 3) ℤ →+* (MvPolynomial (Fin 3) ℤ)⟦X⟧ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ((MvPolynomial (Fin 3) ℤ)⟦X⟧))
    ![PowerSeries.C (MvPolynomial.X 0), PowerSeries.C (MvPolynomial.X 1),
      PowerSeries.C (MvPolynomial.X 2) * PowerSeries.X]

/-- Ring endomorphism of $(\mathbb{Z}[x, y, s])⟦q⟧$ implementing $s \mapsto s q$. -/
noncomputable def shiftCatalytic :
    (MvPolynomial (Fin 3) ℤ)⟦X⟧ →+* (MvPolynomial (Fin 3) ℤ)⟦X⟧ where
  toFun G := PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (shiftCoeffHom (PowerSeries.coeff m G))
  map_one' := by
    apply PowerSeries.ext; intro n; rw [PowerSeries.coeff_mk]
    cases n with
    | zero => simp [PowerSeries.coeff_one]
    | succ n =>
      rw [Finset.sum_range_succ', Nat.sub_zero, PowerSeries.coeff_zero_one, map_one,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), add_zero]
      exact Finset.sum_eq_zero fun m _ ↦ by simp [PowerSeries.coeff_one]
  map_add' _ _ := by apply PowerSeries.ext; intro n; simp [map_add, Finset.sum_add_distrib]
  map_zero' := by apply PowerSeries.ext; intro n; simp
  map_mul' G H := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    trans ∑ m ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (m + 1),
        ∑ u ∈ Finset.range (n - m + 1),
          PowerSeries.coeff u (shiftCoeffHom (PowerSeries.coeff a G)) *
            PowerSeries.coeff (n - m - u) (shiftCoeffHom (PowerSeries.coeff (m - a) H))
    · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [map_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    · simp_rw [Finset.sum_mul_sum, Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ ↦ ⟨x.2.1 + x.2.2, ⟨x.2.1, x.1 - x.2.1⟩⟩) ?_ ?_ ?_ ?_
      · rintro ⟨m, a, u⟩ hmem; simp only [Finset.mem_sigma, Finset.mem_range] at hmem ⊢; omega
      · rintro ⟨m₁, a₁, u₁⟩ h₁ ⟨m₂, a₂, u₂⟩ h₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
        obtain ⟨hi, heq'⟩ := Sigma.mk.injEq _ _ _ _ ▸ heq; dsimp only at hi
        have hpair : (⟨a₁, m₁ - a₁⟩ : (_ : ℕ) × ℕ) = ⟨a₂, m₂ - a₂⟩ := eq_of_heq heq'
        have ha := congrArg Sigma.fst hpair; have hb := congrArg Sigma.snd hpair
        dsimp only at ha hb
        have hm : m₁ = m₂ := by omega
        have hu : u₁ = u₂ := by omega
        subst hm ha hu; rfl
      · rintro ⟨i, a, b⟩ hmem; simp only [Finset.mem_sigma, Finset.mem_range] at hmem
        exact ⟨⟨a + b, a, i - a⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
          Sigma.ext (by dsimp only; omega)
            (heq_of_eq (Sigma.ext rfl (heq_of_eq (by dsimp only; omega))))⟩
      · rintro ⟨m, a, u⟩ hmem; simp only [Finset.mem_sigma, Finset.mem_range] at hmem
        rw [show a + u - a = u by omega, show n - (a + u) - (m - a) = n - m - u by omega]

lemma coeff_shiftCatalytic (G : (MvPolynomial (Fin 3) ℤ)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (shiftCatalytic G) = ∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - m) (shiftCoeffHom (PowerSeries.coeff m G)) := by
  simp [shiftCatalytic]

@[simp] lemma shiftCatalytic_X :
    shiftCatalytic PowerSeries.X = (PowerSeries.X : (MvPolynomial (Fin 3) ℤ)⟦X⟧) := by
  apply PowerSeries.ext; intro n; rw [coeff_shiftCatalytic, PowerSeries.coeff_X]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_eq_single 1 (fun m _ hm1 ↦ by
        rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hm1, map_zero, map_zero])
      (by simp)]
    simp only [Nat.add_sub_cancel, PowerSeries.coeff_one_X, map_one, PowerSeries.coeff_one]
    by_cases hn0 : n = 0 <;> simp [hn0]

@[simp] lemma shiftCatalytic_C (p : MvPolynomial (Fin 3) ℤ) :
    shiftCatalytic (PowerSeries.C p) = shiftCoeffHom p := by
  apply PowerSeries.ext; intro n
  rw [coeff_shiftCatalytic, Finset.sum_eq_single 0 (fun m _ hm0 ↦ by
    rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hm0, map_zero, map_zero])
    (by simp)]
  simp

/-- Any series without the catalytic variable $s$ is fixed by `shiftCatalytic`. -/
@[simp] lemma shiftCatalytic_map_mvEmbedXY (G : (MvPolynomial (Fin 2) ℤ)⟦X⟧) :
    shiftCatalytic (PowerSeries.map mvEmbedXY G) = PowerSeries.map mvEmbedXY G := by
  have hcomp : shiftCoeffHom.comp mvEmbedXY = PowerSeries.C.comp mvEmbedXY := by
    apply MvPolynomial.ringHom_ext'
    · ext r; simp [shiftCoeffHom, mvEmbedXY]
    · intro i; fin_cases i <;> simp [shiftCoeffHom, mvEmbedXY]
  apply PowerSeries.ext; intro n; rw [coeff_shiftCatalytic, Finset.sum_eq_single n]
  · have hfun := RingHom.congr_fun hcomp (PowerSeries.coeff n G)
    simp only [RingHom.comp_apply] at hfun
    rw [Nat.sub_self, PowerSeries.coeff_map, hfun, PowerSeries.coeff_zero_C]
  · intro m hm hne
    rw [Finset.mem_range] at hm
    have hfun := RingHom.congr_fun hcomp (PowerSeries.coeff m G)
    simp only [RingHom.comp_apply] at hfun
    rw [PowerSeries.coeff_map, hfun, PowerSeries.coeff_C, ite_eq_right_iff.mpr fun _ ↦ by omega]
  · simp

/-- Explicit $q^n$-coefficient of `shiftCatalytic fibCatalyticGF`: a polyomino $Q$ of area $k$
and first-column height $h$ contributes at $n = k + h$. -/
lemma coeff_shiftCatalytic_fibCatalyticGF (n : ℕ) :
    PowerSeries.coeff n (shiftCatalytic fibCatalyticGF) =
      ∑ k ∈ Finset.range (n + 1), ∑ Q ∈ fibPolysOfAreaFirstCol k (n - k),
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ Q.xper *
          (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ) ^ Q.yper *
          (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ Q.colHeight 0 := by
  rw [coeff_shiftCatalytic]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_fibCatalyticGF, map_sum, map_sum, fibPolysOfAreaFirstCol_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  have hterm : shiftCoeffHom ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ Q.xper *
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ) ^ Q.yper *
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ Q.colHeight 0) =
      PowerSeries.C ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ Q.xper *
        (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ) ^ Q.yper *
        (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ Q.colHeight 0) *
      PowerSeries.X ^ Q.colHeight 0 := by simp [shiftCoeffHom, mul_pow, mul_assoc]
  rw [hterm, PowerSeries.coeff_C_mul_X_pow]
  by_cases hEq : Q.colHeight 0 = n - k <;> simp [hEq, Ne.symm]

private lemma coeff_mk_pow_mul_shiftCatalytic (a : MvPolynomial (Fin 3) ℤ) (d : ℕ) :
    PowerSeries.coeff d ((PowerSeries.mk fun m ↦ a ^ m) * shiftCatalytic fibCatalyticGF) =
      ∑ k ∈ Finset.Icc 1 d, ∑ Q ∈ fibPolysOfArea k,
        if Q.colHeight 0 ≤ d - k then a ^ (d - k - Q.colHeight 0) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ Q.xper *
            (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ) ^ Q.yper *
            (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ Q.colHeight 0)
        else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; dsimp only
  conv_lhs =>
    tactic => simp_rw [PowerSeries.coeff_mk, coeff_shiftCatalytic_fibCatalyticGF, Finset.mul_sum,
      Finset.sum_sigma']
  conv_rhs => tactic => simp_rw [← Finset.sum_filter, Finset.sum_sigma']
  have hfilt : (Finset.Icc 1 d).sigma (fun k ↦ (fibPolysOfArea k).filter
        fun Q ↦ Q.colHeight 0 ≤ d - k) =
      ((Finset.Icc 1 d).sigma fibPolysOfArea).filter (fun p ↦ p.2.colHeight 0 ≤ d - p.1) := by
    ext ⟨k, Q⟩; simp [and_assoc]
  rw [hfilt]
  refine Finset.sum_bij' (fun x _ ↦ ⟨x.2.1, x.2.2⟩)
    (fun y _ ↦ ⟨d - y.1 - y.2.colHeight 0, y.1, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, k, Q⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range,
      mem_fibPolysOfAreaFirstCol, Finset.mem_filter, Finset.mem_Icc, mem_fibPolysOfArea] at hx ⊢
    rcases hx with ⟨_, _, hQa, _⟩; have := Q.area_pos; exact ⟨⟨⟨by omega, by omega⟩, hQa⟩, by omega⟩
  · rintro ⟨k, Q⟩ hy; simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc,
      mem_fibPolysOfArea, Finset.mem_range, mem_fibPolysOfAreaFirstCol] at hy ⊢
    rcases hy with ⟨⟨⟨_, _⟩, hQa⟩, _⟩; exact ⟨by omega, by omega, hQa, by omega⟩
  · rintro ⟨j, k, Q⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range,
      mem_fibPolysOfAreaFirstCol] at hx
    ext1; · dsimp only; omega
    · rfl
  · rintro ⟨k, Q⟩ _; rfl
  · rintro ⟨j, k, Q⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range,
      mem_fibPolysOfAreaFirstCol] at hx
    dsimp only; rw [show d - k - Q.colHeight 0 = j by omega]

lemma area_filter_one_eq_singleCol {n : ℕ} (hn : 1 ≤ n) :
    ((fibPolysOfArea n).filter fun P ↦ P.numCols = 1) =
      {FibonacciPolyomino.singleCol n hn} := by
  ext P; simp only [Finset.mem_filter, mem_fibPolysOfArea, Finset.mem_singleton]
  refine ⟨fun ⟨harea, hcols⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have hmem : P ∈ fibPolysOfPerim 1 n := by
    rw [mem_fibPolysOfPerim]; refine ⟨by rwa [P.xper_eq_numCols], ?_⟩
    have hy := P.yper_eq_heights; have ha := P.area_eq_sum_colHeight
    rw [hcols] at hy ha; simp at hy ha; omega
  rwa [fibPolysOfPerim_one_left hn, Finset.mem_singleton] at hmem

/-- Functional equation for the catalytic generating function $F(s) = F(x, y, q; s)$ in
$(\mathbb{Z}[x, y, s])⟦q⟧$:
$$F(s) = \frac{x y q s}{1 - y q s} + \frac{x y (q s)^2}{1 - q s} F(1) +
\left(\frac{x (y q s)^2}{1 - y q s} - \frac{x y (q s)^2}{1 - q s}\right) F(s q).$$ -/
theorem fibCatalyticGF_functional_eq :
    let x : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 0)
    let y : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 1)
    let s : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 2)
    let q : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.X
    let uYS := PowerSeries.invOfUnit (1 - y * q * s) 1
    let uS := PowerSeries.invOfUnit (1 - q * s) 1
    fibCatalyticGF =
      x * y * q * s * uYS +
        x * y * (q * s) ^ 2 * uS * PowerSeries.map mvEmbedXY fibAreaPerimGF +
        (x * (y * q * s) ^ 2 * uYS - x * y * (q * s) ^ 2 * uS) *
          shiftCatalytic fibCatalyticGF := by
  intro x y s q uYS uS
  let X0 : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let X2 : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have huYS : uYS = PowerSeries.mk fun m ↦ (X1 * X2) ^ m := by
    have hEq : 1 - y * q * s = 1 - PowerSeries.C (X1 * X2) * PowerSeries.X := by
      simp only [y, s, q, X1, X2, map_mul]; ring
    dsimp only [uYS]; rw [hEq, invOfUnit_one_sub_C_mul_X]
  have huS : uS = PowerSeries.mk fun m ↦ X2 ^ m := by
    have hEq : 1 - q * s = 1 - PowerSeries.C X2 * PowerSeries.X := by simp only [s, q, X2]; ring
    dsimp only [uS]; rw [hEq, invOfUnit_one_sub_C_mul_X]
  have hRHS_rearrange :
      x * y * q * s * uYS + x * y * (q * s) ^ 2 * uS * PowerSeries.map mvEmbedXY fibAreaPerimGF +
        (x * (y * q * s) ^ 2 * uYS - x * y * (q * s) ^ 2 * uS) * shiftCatalytic fibCatalyticGF =
      x * y * q * s * uYS +
        x * y * (q * s) ^ 2 * uS *
          (PowerSeries.map mvEmbedXY fibAreaPerimGF - shiftCatalytic fibCatalyticGF) +
        x * (y * q * s) ^ 2 * uYS * shiftCatalytic fibCatalyticGF := by ring
  rw [hRHS_rearrange]; apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [x, y, s, q]
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    have hsplit : fibPolysOfArea n =
        ((fibPolysOfArea n).filter fun P ↦ P.numCols = 1) ∪
          ((fibPolysOfArea n).filter fun P ↦ 2 ≤ P.numCols) := by
      ext P; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hP ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have := P.one_le_numCols
      by_cases hc : P.numCols = 1 <;> [exact Or.inl ⟨hP, hc⟩; exact Or.inr ⟨hP, by omega⟩]
    have hdisj : Disjoint ((fibPolysOfArea n).filter fun P ↦ P.numCols = 1)
        ((fibPolysOfArea n).filter fun P ↦ 2 ≤ P.numCols) :=
      Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
    have hLHS : PowerSeries.coeff n fibCatalyticGF =
        X0 * (X1 * X2) ^ n + ∑ k ∈ Finset.Icc 1 (n - 2), ∑ Q ∈ fibPolysOfArea k,
          X0 ^ (Q.xper + 1) * X1 ^ (Q.yper + 1 + ((n - k) - Q.colHeight 0 - 1)) *
            X2 ^ (n - k) := by
      rw [coeff_fibCatalyticGF, hsplit, Finset.sum_union hdisj, area_filter_one_eq_singleCol hn,
        Finset.sum_singleton, FibonacciPolyomino.xper_singleCol n hn,
        FibonacciPolyomino.yper_singleCol n hn, FibonacciPolyomino.colHeight_zero_singleCol n hn]
      congr 1
      · simp only [X0, X1, X2]; ring
      · conv_rhs => rw [Finset.sum_sigma']
        let unprep (P : FibonacciPolyomino) (hP2 : 2 ≤ P.numCols) :=
          FibonacciPolyomino.prependEquiv.symm ⟨P, hP2⟩
        have hunprep (P : FibonacciPolyomino) (hPa : P.area = n) (hP2 : 2 ≤ P.numCols) :
            FibonacciPolyomino.prependCol (unprep P hP2).1.1 (unprep P hP2).1.2 (unprep P hP2).2 =
              P ∧ (unprep P hP2).1.1 + (unprep P hP2).2.area = n := by
          have heq : FibonacciPolyomino.prependCol (unprep P hP2).1.1 (unprep P hP2).1.2
              (unprep P hP2).2 = P :=
            congrArg Subtype.val (FibonacciPolyomino.prependEquiv.apply_symm_apply ⟨P, hP2⟩)
          exact ⟨heq, by
            rw [← FibonacciPolyomino.area_prependCol (unprep P hP2).1.1 (unprep P hP2).1.2
              (unprep P hP2).2, heq, hPa]⟩
        refine Finset.sum_bij'
          (fun P hP ↦ ⟨(unprep P (Finset.mem_filter.mp hP).2).2.area,
            (unprep P (Finset.mem_filter.mp hP).2).2⟩)
          (fun p hp ↦ FibonacciPolyomino.prependCol (n - p.1)
            (by have := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1; omega) p.2)
          ?_ ?_ ?_ ?_ ?_
        · intro P hP
          obtain ⟨hPa, hP2⟩ := Finset.mem_filter.mp hP
          obtain ⟨_, hsum⟩ := hunprep P (mem_fibPolysOfArea.mp hPa) hP2
          have := (unprep P hP2).1.2; have := (unprep P hP2).2.area_pos
          simp only [Finset.mem_sigma, Finset.mem_Icc, mem_fibPolysOfArea]
          exact ⟨⟨by omega, by omega⟩, trivial⟩
        · intro p hp
          obtain ⟨hk, hQ⟩ := Finset.mem_sigma.mp hp; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
          rw [mem_fibPolysOfArea] at hQ
          simp only [Finset.mem_filter, mem_fibPolysOfArea, FibonacciPolyomino.area_prependCol,
            FibonacciPolyomino.numCols_prependCol, hQ]
          have := p.2.one_le_numCols; exact ⟨by omega, by omega⟩
        · intro P hP
          obtain ⟨hPa, hP2⟩ := Finset.mem_filter.mp hP
          obtain ⟨hP_eq, hsum⟩ := hunprep P (mem_fibPolysOfArea.mp hPa) hP2
          apply FibonacciPolyomino.heights_injective; dsimp only
          rw [FibonacciPolyomino.heights_prependCol,
            show n - (unprep P hP2).2.area = (unprep P hP2).1.1 by omega,
            ← FibonacciPolyomino.heights_prependCol (unprep P hP2).1.1 (unprep P hP2).1.2
              (unprep P hP2).2, hP_eq]
        · intro p hp
          obtain ⟨hk, hQ⟩ := Finset.mem_sigma.mp hp; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
          rw [mem_fibPolysOfArea] at hQ; have hi2 : 2 ≤ n - p.1 := by omega
          have hpair : FibonacciPolyomino.prependEquiv.symm
              ⟨FibonacciPolyomino.prependCol (n - p.1) hi2 p.2,
                by rw [FibonacciPolyomino.numCols_prependCol]; have := p.2.one_le_numCols; omega⟩ =
              (⟨n - p.1, hi2⟩, p.2) :=
            FibonacciPolyomino.prependEquiv.symm_apply_apply (⟨n - p.1, hi2⟩, p.2)
          ext1; · dsimp only [unprep]; rw [hpair, hQ]
          · exact heq_of_eq (by dsimp only [unprep]; rw [hpair])
        · intro P hP
          obtain ⟨hPa, hP2⟩ := Finset.mem_filter.mp hP
          obtain ⟨hP_eq, hsum⟩ := hunprep P (mem_fibPolysOfArea.mp hPa) hP2
          dsimp only
          conv_lhs => rw [← hP_eq]
          rw [FibonacciPolyomino.xper_prependCol, FibonacciPolyomino.yper_prependCol,
            FibonacciPolyomino.colHeight_zero_prependCol,
            show n - (unprep P hP2).2.area = (unprep P hP2).1.1 by omega]
    have hTerm1 : PowerSeries.coeff n (x * y * q * s * uYS) = X0 * (X1 * X2) ^ n := by
      have hxy : x * y * q * s * uYS = (PowerSeries.C (X0 * X1 * X2) * uYS) * PowerSeries.X := by
        simp only [x, y, s, q, X0, X1, X2, map_mul]; ring
      rw [hxy, show n = m + 1 from rfl, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul,
        huYS, PowerSeries.coeff_mk]; ring
    have hTerm2 : PowerSeries.coeff n (x * y * (q * s) ^ 2 * uS *
          (PowerSeries.map mvEmbedXY fibAreaPerimGF - shiftCatalytic fibCatalyticGF)) =
        ∑ k ∈ Finset.Icc 1 (n - 2), ∑ Q ∈ fibPolysOfArea k,
          if n - k ≤ Q.colHeight 0 + 1 then
            X0 ^ (Q.xper + 1) * X1 ^ (Q.yper + 1) * X2 ^ (n - k) else 0 := by
      have hfac : x * y * (q * s) ^ 2 * uS *
          (PowerSeries.map mvEmbedXY fibAreaPerimGF - shiftCatalytic fibCatalyticGF) =
          PowerSeries.C (X0 * X1 * X2 ^ 2) *
            (uS * PowerSeries.map mvEmbedXY fibAreaPerimGF - uS * shiftCatalytic fibCatalyticGF) *
            PowerSeries.X ^ 2 := by simp only [x, y, s, q, X0, X1, X2, map_mul, map_pow]; ring
      rw [hfac, PowerSeries.coeff_mul_X_pow']
      by_cases hn2 : 2 ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn2 h, PowerSeries.coeff_C_mul, map_sub, huS,
          coeff_mk_pow_mul_shiftCatalytic X2 (n - 2)]
        have hF1 : PowerSeries.coeff (n - 2)
            ((PowerSeries.mk fun j ↦ X2 ^ j) * PowerSeries.map mvEmbedXY fibAreaPerimGF) =
            ∑ k ∈ Finset.Icc 1 (n - 2), ∑ Q ∈ fibPolysOfArea k,
              X0 ^ Q.xper * X1 ^ Q.yper * X2 ^ (n - 2 - k) := by
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          simp_rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, coeff_fibAreaPerimGF, map_sum]
          trans ∑ k ∈ Finset.range (n - 2 + 1), ∑ Q ∈ fibPolysOfArea k,
              X0 ^ Q.xper * X1 ^ Q.yper * X2 ^ (n - 2 - k)
          · refine Finset.sum_bij (fun j _ ↦ n - 2 - j)
              (fun _ hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
              (fun _ h₁ _ h₂ _ ↦ by
                have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
              (fun k hk ↦ ⟨n - 2 - k, Finset.mem_range.mpr
                (by have := Finset.mem_range.mp hk; omega),
                by have := Finset.mem_range.mp hk; omega⟩) fun j hj ↦ ?_
            rw [show n - 2 - (n - 2 - j) = j by have := Finset.mem_range.mp hj; omega,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun Q _ ↦ ?_
            simp only [mvEmbedXY, map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
              Matrix.cons_val_one, X0, X1, X2]; ring
          · have hIco : Finset.Ico 1 (n - 2 + 1) = Finset.Icc 1 (n - 2) := by ext; simp
            rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (n - 2)),
              fibPolysOfArea_zero, Finset.sum_empty, zero_add, hIco]
        rw [hF1, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n - 2 := (Finset.mem_Icc.mp hk).2
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        split_ifs with h1 h2 h2
        · omega
        · have heq : X2 ^ (n - 2 - k - Q.colHeight 0) *
              (X0 ^ Q.xper * X1 ^ Q.yper * X2 ^ Q.colHeight 0) =
              X0 ^ Q.xper * X1 ^ Q.yper * X2 ^ (n - 2 - k) := by
            conv_rhs => rw [← Nat.sub_add_cancel h1, pow_add]
            ring
          rw [heq, sub_self, mul_zero]
        · rw [sub_zero]
          conv_rhs => rw [pow_succ, pow_succ, show n - k = 2 + (n - 2 - k) by omega, pow_add]
          ring
        · omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn2, show n - 2 = 0 by omega]; simp
    have hTerm3 : PowerSeries.coeff n (x * (y * q * s) ^ 2 * uYS * shiftCatalytic fibCatalyticGF) =
        ∑ k ∈ Finset.Icc 1 (n - 2), ∑ Q ∈ fibPolysOfArea k,
          if Q.colHeight 0 + 2 ≤ n - k then
            X0 ^ (Q.xper + 1) * X1 ^ (Q.yper + 1 + ((n - k) - Q.colHeight 0 - 1)) * X2 ^ (n - k)
          else 0 := by
      have hfac : x * (y * q * s) ^ 2 * uYS * shiftCatalytic fibCatalyticGF =
          PowerSeries.C (X0 * X1 ^ 2 * X2 ^ 2) * (uYS * shiftCatalytic fibCatalyticGF) *
            PowerSeries.X ^ 2 := by simp only [x, y, s, q, X0, X1, X2, map_mul, map_pow]; ring
      rw [hfac, PowerSeries.coeff_mul_X_pow']
      by_cases hn2 : 2 ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn2 h, PowerSeries.coeff_C_mul, huYS,
          coeff_mk_pow_mul_shiftCatalytic (X1 * X2) (n - 2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n - 2 := (Finset.mem_Icc.mp hk).2
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ ↦ ?_
        split_ifs with h1 h2 h2
        · rw [mul_pow, show Q.yper + 1 + ((n - k) - Q.colHeight 0 - 1) =
              2 + (n - 2 - k - Q.colHeight 0) + Q.yper by omega,
            show n - k = 2 + (n - 2 - k - Q.colHeight 0) + Q.colHeight 0 by omega,
            pow_add, pow_add, pow_add, pow_add, pow_one]; ring
        · omega
        · omega
        · exact mul_zero _
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn2, show n - 2 = 0 by omega]; simp
    rw [map_add, map_add, hLHS, hTerm1, hTerm2, hTerm3, add_assoc]; congr 1
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun Q _ ↦ ?_
    by_cases hle : n - k ≤ Q.colHeight 0 + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, ite_eq_right_iff.mpr fun _ ↦ by omega,
        add_zero, show (n - k) - Q.colHeight 0 - 1 = 0 by omega, add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, ite_eq_left_iff.mpr fun _ ↦ by omega,
        zero_add]

/-- Cleared-denominator polynomial form of the catalytic functional equation in
$(\mathbb{Z}[x, y, s])⟦q⟧$. -/
theorem fibCatalyticGF_cleared_functional_eq :
    let x : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 0)
    let y : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 1)
    let s : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 2)
    let q : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.X
    (1 - y * q * s) * (1 - q * s) * fibCatalyticGF =
      x * y * q * s * (1 - q * s) +
        x * y * (q * s) ^ 2 * (1 - y * q * s) * PowerSeries.map mvEmbedXY fibAreaPerimGF +
        (x * (y * q * s) ^ 2 * (1 - q * s) - x * y * (q * s) ^ 2 * (1 - y * q * s)) *
          shiftCatalytic fibCatalyticGF := by
  intro x y s q
  have h1 : (1 - y * q * s) * PowerSeries.invOfUnit (1 - y * q * s) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp [y, s, q])
  have h2 : (1 - q * s) * PowerSeries.invOfUnit (1 - q * s) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp [s, q])
  have hfe := fibCatalyticGF_functional_eq; dsimp only at hfe
  linear_combination (1 - y * q * s) * (1 - q * s) * hfe +
    (x * y * q * s * (1 - q * s) + x * (y * q * s) ^ 2 * (1 - q * s) *
      shiftCatalytic fibCatalyticGF) * h1 +
    (x * y * (q * s) ^ 2 * (1 - y * q * s) * PowerSeries.map mvEmbedXY fibAreaPerimGF -
      x * y * (q * s) ^ 2 * (1 - y * q * s) * shiftCatalytic fibCatalyticGF) * h2

end CatalyticAndAreaPerim

section Theorem21ClosedForm

/-- Numerator summand at index $\ell \ge 0$ in the $q$-series formula for $F(x, y, q)$. -/
noncomputable def fibAreaPerimNumTerm (ℓ : ℕ) : (MvPolynomial (Fin 2) ℤ)⟦X⟧ :=
  let x : (MvPolynomial (Fin 2) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 0)
  let y : (MvPolynomial (Fin 2) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 1)
  let q : (MvPolynomial (Fin 2) ℤ)⟦X⟧ := PowerSeries.X
  (x * y) ^ (ℓ + 1) * q ^ ((ℓ + 1) ^ 2) * (y - 1) ^ ℓ *
    PowerSeries.invOfUnit (1 - y * q ^ (ℓ + 1)) 1 *
    ∏ i ∈ Finset.range ℓ, PowerSeries.invOfUnit ((1 - y * q ^ (i + 1)) * (1 - q ^ (i + 1))) 1

/-- Denominator summand at index $\ell \ge 0$ in the $q$-series formula for $F(x, y, q)$. -/
noncomputable def fibAreaPerimDenTerm (ℓ : ℕ) : (MvPolynomial (Fin 2) ℤ)⟦X⟧ :=
  let x : (MvPolynomial (Fin 2) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 0)
  let y : (MvPolynomial (Fin 2) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 1)
  let q : (MvPolynomial (Fin 2) ℤ)⟦X⟧ := PowerSeries.X
  (x * y) ^ (ℓ + 1) * q ^ ((ℓ + 1) * (ℓ + 2)) * (y - 1) ^ ℓ *
    PowerSeries.invOfUnit (1 - q ^ (ℓ + 1)) 1 *
    ∏ i ∈ Finset.range ℓ, PowerSeries.invOfUnit ((1 - y * q ^ (i + 1)) * (1 - q ^ (i + 1))) 1

private lemma coeff_eq_zero_of_X_pow_dvd {R : Type*} [CommRing R] {G : R⟦X⟧} {m n : ℕ}
    (h : PowerSeries.X ^ m ∣ G) (hlt : n < m) : PowerSeries.coeff n G = 0 := by
  rcases h with ⟨H, rfl⟩
  rw [mul_comm, PowerSeries.coeff_mul_X_pow', ite_eq_right_iff.mpr fun _ ↦ by omega]

private lemma coeff_fibAreaPerimNumTerm_eq_zero {ℓ n : ℕ} (h : n < (ℓ + 1) ^ 2) :
    PowerSeries.coeff n (fibAreaPerimNumTerm ℓ) = 0 :=
  coeff_eq_zero_of_X_pow_dvd
    (by
      unfold fibAreaPerimNumTerm; dsimp only
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
        _)
    h

private lemma coeff_fibAreaPerimDenTerm_eq_zero {ℓ n : ℕ} (h : n < (ℓ + 1) * (ℓ + 2)) :
    PowerSeries.coeff n (fibAreaPerimDenTerm ℓ) = 0 :=
  coeff_eq_zero_of_X_pow_dvd
    (by
      unfold fibAreaPerimDenTerm; dsimp only
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
        _)
    h

/-- Numerator infinite series $\sum_{\ell \ge 0} \mathrm{fibAreaPerimNumTerm}(\ell)$ in
$(\mathbb{Z}[x, y])⟦q⟧$. -/
noncomputable def fibAreaPerimNumerator : (MvPolynomial (Fin 2) ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ᶠ ℓ : ℕ, PowerSeries.coeff n (fibAreaPerimNumTerm ℓ)

/-- Denominator series $1 - \sum_{\ell \ge 0} \mathrm{fibAreaPerimDenTerm}(\ell)$ in
$(\mathbb{Z}[x, y])⟦q⟧$. -/
noncomputable def fibAreaPerimDenominator : (MvPolynomial (Fin 2) ℤ)⟦X⟧ :=
  1 - PowerSeries.mk fun n ↦ ∑ᶠ ℓ : ℕ, PowerSeries.coeff n (fibAreaPerimDenTerm ℓ)

lemma coeff_fibAreaPerimNumerator_eq_sum {n N : ℕ} (hN : n ≤ N) :
    PowerSeries.coeff n fibAreaPerimNumerator =
      PowerSeries.coeff n (∑ ℓ ∈ Finset.range N, fibAreaPerimNumTerm ℓ) := by
  rw [fibAreaPerimNumerator, PowerSeries.coeff_mk, map_sum,
    finsum_eq_sum_of_support_subset _ (s := Finset.range N)]
  intro ℓ hℓ; rw [Function.mem_support] at hℓ; rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge; exact hℓ (coeff_fibAreaPerimNumTerm_eq_zero (by nlinarith))

lemma coeff_fibAreaPerimDenominator_eq_sum {n N : ℕ} (hN : n ≤ N) :
    PowerSeries.coeff n fibAreaPerimDenominator =
      PowerSeries.coeff n (1 - ∑ ℓ ∈ Finset.range N, fibAreaPerimDenTerm ℓ) := by
  rw [fibAreaPerimDenominator, map_sub, map_sub, PowerSeries.coeff_mk, map_sum,
    finsum_eq_sum_of_support_subset _ (s := Finset.range N)]
  intro ℓ hℓ; rw [Function.mem_support] at hℓ; rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge; exact hℓ (coeff_fibAreaPerimDenTerm_eq_zero (by nlinarith))

@[simp] lemma constantCoeff_fibAreaPerimDenominator :
    PowerSeries.constantCoeff fibAreaPerimDenominator = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_fibAreaPerimDenominator_eq_sum (N := 0) (le_refl 0)]; simp

private noncomputable def shiftCatalyticIter :
    ℕ → ((MvPolynomial (Fin 3) ℤ)⟦X⟧ →+* (MvPolynomial (Fin 3) ℤ)⟦X⟧)
  | 0 => RingHom.id _
  | k + 1 => shiftCatalytic.comp (shiftCatalyticIter k)

private noncomputable def evalShiftHom (k : ℕ) :
    (MvPolynomial (Fin 3) ℤ)⟦X⟧ →+* (MvPolynomial (Fin 2) ℤ)⟦X⟧ :=
  (PowerSeries.map mvEvalSOne).comp (shiftCatalyticIter k)

private lemma evalShiftHom_invOfUnit {k : ℕ} {G : (MvPolynomial (Fin 3) ℤ)⟦X⟧}
    (hG : PowerSeries.constantCoeff G = 1)
    (hkG : PowerSeries.constantCoeff (evalShiftHom k G) = 1) :
    evalShiftHom k (PowerSeries.invOfUnit G 1) = PowerSeries.invOfUnit (evalShiftHom k G) 1 := by
  have hmul : evalShiftHom k G * evalShiftHom k (PowerSeries.invOfUnit G 1) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit G 1 (by simpa using hG), map_one]
  rw [← one_mul (evalShiftHom k _), ← PowerSeries.invOfUnit_mul _ 1 (by simpa using hkG),
    mul_assoc, hmul, mul_one]

/-- Polynomial-in-units relation `fibAreaPerimGF * fibAreaPerimDenominator = fibAreaPerimNumerator`
in $(\mathbb{Z}[x, y])⟦q⟧$. -/
theorem fibAreaPerimGF_mul_denominator :
    fibAreaPerimGF * fibAreaPerimDenominator = fibAreaPerimNumerator := by
  let x3 : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 0)
  let y3 : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 1)
  let s3 : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 2)
  let q3 : (MvPolynomial (Fin 3) ℤ)⟦X⟧ := PowerSeries.X
  let t3 := q3 * s3
  let A0 := x3 * y3 * t3 * PowerSeries.invOfUnit (1 - y3 * t3) 1
  let B0 := x3 * y3 * t3 ^ 2 * PowerSeries.invOfUnit (1 - t3) 1
  let C0 := x3 * (y3 * t3) ^ 2 * PowerSeries.invOfUnit (1 - y3 * t3) 1 - B0
  let F1 := PowerSeries.map mvEmbedXY fibAreaPerimGF
  have hC0_eq : C0 = x3 * y3 * t3 ^ 2 * (y3 - 1) *
      PowerSeries.invOfUnit ((1 - y3 * t3) * (1 - t3)) 1 := by
    have h1 : (1 - y3 * t3) * PowerSeries.invOfUnit (1 - y3 * t3) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp [y3, t3, q3, s3])
    have h2 : (1 - t3) * PowerSeries.invOfUnit (1 - t3) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp [t3, q3, s3])
    have h12' : ((1 - y3 * t3) * (1 - t3)) * C0 = x3 * y3 * t3 ^ 2 * (y3 - 1) := by
      dsimp only [C0, B0]
      linear_combination x3 * (y3 * t3) ^ 2 * (1 - t3) * h1 - x3 * y3 * t3 ^ 2 * (1 - y3 * t3) * h2
    conv_lhs =>
      rw [← one_mul C0, ← PowerSeries.invOfUnit_mul ((1 - y3 * t3) * (1 - t3)) 1
        (by simp [y3, t3, q3, s3]), mul_assoc, h12']
    ring
  have hstep : ∀ k : ℕ, shiftCatalyticIter k fibCatalyticGF =
      shiftCatalyticIter k A0 + shiftCatalyticIter k B0 * F1 +
        shiftCatalyticIter k C0 * shiftCatalyticIter (k + 1) fibCatalyticGF := fun k ↦ by
    induction k with
    | zero =>
      have hfe := fibCatalyticGF_functional_eq; dsimp only at hfe
      simpa only [A0, B0, C0, F1, t3, x3, y3, s3, q3, shiftCatalyticIter, RingHom.id_apply,
        RingHom.comp_apply, mul_assoc] using hfe
    | succ k ih =>
      change shiftCatalytic (shiftCatalyticIter k fibCatalyticGF) = _
      rw [ih]; simp only [map_add, map_mul, F1, shiftCatalytic_map_mvEmbedXY]; rfl
  have hiter : ∀ N : ℕ, fibCatalyticGF =
      (∑ ℓ ∈ Finset.range N, shiftCatalyticIter ℓ A0 *
        ∏ i ∈ Finset.range ℓ, shiftCatalyticIter i C0) +
      (∑ ℓ ∈ Finset.range N, shiftCatalyticIter ℓ B0 *
        ∏ i ∈ Finset.range ℓ, shiftCatalyticIter i C0) * F1 +
      (∏ i ∈ Finset.range N, shiftCatalyticIter i C0) * shiftCatalyticIter N fibCatalyticGF := by
    intro N; induction N with
    | zero => simp [shiftCatalyticIter]
    | succ N ih =>
      rw [hstep N] at ih; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.prod_range_succ]
      linear_combination ih
  let x2 : (MvPolynomial (Fin 2) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 0)
  let y2 : (MvPolynomial (Fin 2) ℤ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 1)
  let q2 : (MvPolynomial (Fin 2) ℤ)⟦X⟧ := PowerSeries.X
  have hitX : ∀ k, shiftCatalyticIter k x3 = x3 := fun k ↦ by
    induction k with
    | zero => rfl | succ k ih => change shiftCatalytic _ = _; rw [ih]; simp [x3, shiftCoeffHom]
  have hitY : ∀ k, shiftCatalyticIter k y3 = y3 := fun k ↦ by
    induction k with
    | zero => rfl | succ k ih => change shiftCatalytic _ = _; rw [ih]; simp [y3, shiftCoeffHom]
  have hitT : ∀ k, shiftCatalyticIter k t3 = t3 * q3 ^ k := fun k ↦ by
    induction k with
    | zero => simp [shiftCatalyticIter]
    | succ k ih =>
      change shiftCatalytic _ = _; rw [ih, map_mul, map_pow]; dsimp only [t3, q3, s3]
      rw [map_mul, shiftCatalytic_X, shiftCatalytic_C]
      simp only [shiftCoeffHom, MvPolynomial.eval₂Hom_X', Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, pow_succ']; ring
  have hxE : ∀ k, evalShiftHom k x3 = x2 := fun k ↦ by
    simp [evalShiftHom, hitX, x3, x2, mvEvalSOne]
  have hyE : ∀ k, evalShiftHom k y3 = y2 := fun k ↦ by
    simp [evalShiftHom, hitY, y3, y2, mvEvalSOne]
  have htE : ∀ k, evalShiftHom k t3 = q2 ^ (k + 1) := fun k ↦ by
    simp [evalShiftHom, hitT, t3, q3, s3, q2, mvEvalSOne, pow_succ']
  have hC_eval : ∀ i : ℕ, evalShiftHom i C0 = (x2 * y2) * q2 ^ (2 * i + 2) * (y2 - 1) *
        PowerSeries.invOfUnit ((1 - y2 * q2 ^ (i + 1)) * (1 - q2 ^ (i + 1))) 1 := fun i ↦ by
    have hden : evalShiftHom i ((1 - y3 * t3) * (1 - t3)) =
        (1 - y2 * q2 ^ (i + 1)) * (1 - q2 ^ (i + 1)) := by
      simp only [map_mul, map_sub, map_one, hyE, htE]
    rw [hC0_eq, map_mul, evalShiftHom_invOfUnit (by simp [y3, t3, q3, s3])
      (by rw [hden]; simp [q2]), hden]
    simp only [map_mul, map_pow, map_sub, map_one, hxE, hyE, htE]
    rw [← pow_mul, show (i + 1) * 2 = 2 * i + 2 by omega]
  have hprodC : ∀ ℓ : ℕ, ∏ i ∈ Finset.range ℓ, evalShiftHom i C0 =
      (x2 * y2) ^ ℓ * q2 ^ (ℓ * (ℓ + 1)) * (y2 - 1) ^ ℓ *
        ∏ i ∈ Finset.range ℓ,
          PowerSeries.invOfUnit ((1 - y2 * q2 ^ (i + 1)) * (1 - q2 ^ (i + 1))) 1 := fun ℓ ↦ by
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, hC_eval ℓ,
        show q2 ^ ((ℓ + 1) * (ℓ + 2)) = q2 ^ (ℓ * (ℓ + 1)) * q2 ^ (2 * ℓ + 2) by
          rw [← pow_add]; congr 1; ring, pow_succ (x2 * y2), pow_succ (y2 - 1)]; ring
  have hNum_term : ∀ ℓ : ℕ, PowerSeries.map mvEvalSOne
      (shiftCatalyticIter ℓ A0 * ∏ i ∈ Finset.range ℓ, shiftCatalyticIter i C0) =
      fibAreaPerimNumTerm ℓ := fun ℓ ↦ by
    rw [map_mul, map_prod]
    change evalShiftHom ℓ A0 * (∏ i ∈ Finset.range ℓ, evalShiftHom i C0) = _
    rw [hprodC ℓ]
    have hden : evalShiftHom ℓ (1 - y3 * t3) = 1 - y2 * q2 ^ (ℓ + 1) := by
      simp only [map_sub, map_one, map_mul, hyE, htE]
    dsimp only [A0]
    rw [map_mul, evalShiftHom_invOfUnit (by simp [y3, t3, q3, s3]) (by rw [hden]; simp [q2]), hden]
    simp only [map_mul, hxE, hyE, htE]; unfold fibAreaPerimNumTerm; dsimp only
    rw [show q2 ^ ((ℓ + 1) ^ 2) = q2 ^ (ℓ + 1) * q2 ^ (ℓ * (ℓ + 1)) by
      rw [← pow_add]; congr 1; ring, pow_succ (x2 * y2)]; ring
  have hDen_term : ∀ ℓ : ℕ, PowerSeries.map mvEvalSOne
      (shiftCatalyticIter ℓ B0 * ∏ i ∈ Finset.range ℓ, shiftCatalyticIter i C0) =
      fibAreaPerimDenTerm ℓ := fun ℓ ↦ by
    rw [map_mul, map_prod]
    change evalShiftHom ℓ B0 * (∏ i ∈ Finset.range ℓ, evalShiftHom i C0) = _
    rw [hprodC ℓ]
    have hden : evalShiftHom ℓ (1 - t3) = 1 - q2 ^ (ℓ + 1) := by simp only [map_sub, map_one, htE]
    dsimp only [B0]
    rw [map_mul, evalShiftHom_invOfUnit (by simp [t3, q3, s3]) (by rw [hden]; simp [q2]), hden]
    simp only [map_mul, map_pow, hxE, hyE, htE]; unfold fibAreaPerimDenTerm; dsimp only
    rw [show q2 ^ ((ℓ + 1) * (ℓ + 2)) = (q2 ^ (ℓ + 1)) ^ 2 * q2 ^ (ℓ * (ℓ + 1)) by
      rw [← pow_mul, ← pow_add]; congr 1; ring, pow_succ (x2 * y2)]; ring
  apply PowerSeries.ext; intro n
  have hN := congrArg (PowerSeries.map mvEvalSOne) (hiter (n + 1))
  have hF1_eval : PowerSeries.map mvEvalSOne F1 = fibAreaPerimGF := by
    apply PowerSeries.ext; intro k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← RingHom.comp_apply,
      mvEvalSOne_comp_mvEmbedXY, RingHom.id_apply]
  simp only [map_mvEvalSOne_fibCatalyticGF, map_add, map_mul, map_sum, map_prod,
    hNum_term, hDen_term, hF1_eval] at hN
  have hrem_zero : PowerSeries.coeff n
      ((∏ i ∈ Finset.range (n + 1), PowerSeries.map mvEvalSOne (shiftCatalyticIter i C0)) *
        PowerSeries.map mvEvalSOne (shiftCatalyticIter (n + 1) fibCatalyticGF)) = 0 := by
    change PowerSeries.coeff n ((∏ i ∈ Finset.range (n + 1), evalShiftHom i C0) * _) = 0
    rw [hprodC (n + 1)]
    refine coeff_eq_zero_of_X_pow_dvd (m := (n + 1) * (n + 2)) ?_ (by nlinarith)
    dsimp only [q2]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hcoeff := congrArg (PowerSeries.coeff n) hN
  rw [map_add, map_add, hrem_zero, add_zero] at hcoeff
  have hden_eq : PowerSeries.coeff n (fibAreaPerimGF * fibAreaPerimDenominator) =
      PowerSeries.coeff n
        (fibAreaPerimGF * (1 - ∑ ℓ ∈ Finset.range (n + 1), fibAreaPerimDenTerm ℓ)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_fibAreaPerimDenominator_eq_sum (N := n + 1) (by omega)]
  rw [hden_eq, coeff_fibAreaPerimNumerator_eq_sum (N := n + 1) (by omega),
    show fibAreaPerimGF * (1 - ∑ ℓ ∈ Finset.range (n + 1), fibAreaPerimDenTerm ℓ) =
      fibAreaPerimGF - (∑ ℓ ∈ Finset.range (n + 1), fibAreaPerimDenTerm ℓ) * fibAreaPerimGF by ring,
    map_sub]
  linear_combination hcoeff

/-- Closed-form infinite $q$-series quotient formula for $F(x, y, q)$ in $(\mathbb{Z}[x, y])⟦q⟧$. -/
theorem fibAreaPerimGF_eq :
    fibAreaPerimGF = fibAreaPerimNumerator * PowerSeries.invOfUnit fibAreaPerimDenominator 1 := by
  rw [← fibAreaPerimGF_mul_denominator, mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (by simp [constantCoeff_fibAreaPerimDenominator]), mul_one]

end Theorem21ClosedForm

section AreaAndFirstColumnGF

private lemma cancel_unit_left {R : Type*} [CommRing R] {U G : R⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 1) (h : U * G = 0) : G = 0 := by
  rw [← one_mul G, ← PowerSeries.invOfUnit_mul U 1 (by simpa using hU), mul_assoc, h, mul_zero]

/-- Generating function $F(1, 1, q) = \sum_{n \ge 1} |\mathcal{F}_n| q^n$ by area. -/
noncomputable def fibAreaGF : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ ((fibPolysOfArea n).card : ℤ)

lemma fibAreaGF_def : fibAreaGF = PowerSeries.mk fun n ↦ ((fibPolysOfArea n).card : ℤ) := rfl

@[simp, grind =] lemma coeff_fibAreaGF (n : ℕ) :
    PowerSeries.coeff n fibAreaGF = ((fibPolysOfArea n).card : ℤ) := PowerSeries.coeff_mk n _

@[simp, grind =] lemma constantCoeff_fibAreaGF : PowerSeries.constantCoeff fibAreaGF = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fibAreaGF, fibPolysOfArea_zero]; rfl

private noncomputable def mvEvalAllOne : MvPolynomial (Fin 3) ℤ →+* ℤ :=
  MvPolynomial.eval₂Hom (RingHom.id ℤ) ![1, 1, 1]

/-- Rational functional identity $(1 - q - q^2) F(1, 1, q) = q$ in $\mathbb{Z}⟦q⟧$. -/
theorem fibAreaGF_cleared_eq :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) * fibAreaGF = PowerSeries.X := by
  have hcat : PowerSeries.map mvEvalAllOne fibCatalyticGF = fibAreaGF := by
    apply PowerSeries.ext; intro n; simp [mvEvalAllOne, map_sum]
  have hemb : PowerSeries.map mvEvalAllOne (PowerSeries.map mvEmbedXY fibAreaPerimGF) =
      fibAreaGF := by apply PowerSeries.ext; intro n; simp [mvEvalAllOne, mvEmbedXY, map_sum]
  have hfe := congrArg (PowerSeries.map mvEvalAllOne) fibCatalyticGF_cleared_functional_eq
  simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    hcat, hemb] at hfe
  simp only [mvEvalAllOne, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_one] at hfe
  exact sub_eq_zero.mp (cancel_unit_left (U := 1 - PowerSeries.X) (by simp)
    (by linear_combination hfe))

/-- Quotient form $F(1, 1, q) = q (1 - q - q^2)^{-1}$ in $\mathbb{Z}⟦q⟧$. -/
theorem fibAreaGF_eq :
    fibAreaGF = PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 :=
  calc fibAreaGF
      = PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 *
          ((1 - PowerSeries.X - PowerSeries.X ^ 2) * fibAreaGF) := by
        rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]
    _ = PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 := by
        rw [fibAreaGF_cleared_eq, mul_comm]

private lemma fibPolysOfArea_card_pair (n : ℕ) :
    (fibPolysOfArea n).card = Nat.fib n ∧ (fibPolysOfArea (n + 1)).card = Nat.fib (n + 1) := by
  have hmul : (1 - PowerSeries.X - PowerSeries.X ^ 2) * fibAreaGF =
      fibAreaGF - fibAreaGF * PowerSeries.X - fibAreaGF * PowerSeries.X ^ 2 := by ring
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    have h1 := congrArg (PowerSeries.coeff 1) fibAreaGF_cleared_eq
    rw [hmul, map_sub, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow'] at h1
    simp only [Nat.not_ofNat_le_one, ↓reduceIte, sub_zero, coeff_fibAreaGF, fibPolysOfArea_zero,
      Finset.card_empty, Nat.cast_zero, PowerSeries.coeff_one_X] at h1
    change (fibPolysOfArea 1).card = 1; omega
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hk := congrArg (PowerSeries.coeff (k + 2)) fibAreaGF_cleared_eq
    rw [hmul, map_sub, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow',
      ite_eq_left_iff.mpr fun hle ↦ absurd (Nat.le_add_left 2 k) hle, Nat.add_sub_cancel,
      coeff_fibAreaGF, coeff_fibAreaGF, coeff_fibAreaGF, PowerSeries.coeff_X,
      ite_eq_right_iff.mpr (by omega)] at hk
    change (fibPolysOfArea (k + 2)).card = Nat.fib (k + 2)
    rw [Nat.fib_add_two]; have := ih.1; have := ih.2; omega

/-- The number of Fibonacci polyominoes of area $n$ equals the $n$-th Fibonacci number $F_n$. -/
@[simp, grind =] theorem fibPolysOfArea_card (n : ℕ) :
    (fibPolysOfArea n).card = Nat.fib n := (fibPolysOfArea_card_pair n).1

/-- Generating function $H(q, s) = F(1, 1, q; s)$ by area and first-column height. -/
noncomputable def fibAreaFirstColGF : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ P ∈ fibPolysOfArea n, (Polynomial.X : Polynomial ℤ) ^ P.colHeight 0

lemma fibAreaFirstColGF_def : fibAreaFirstColGF = PowerSeries.mk fun n ↦
    ∑ P ∈ fibPolysOfArea n, (Polynomial.X : Polynomial ℤ) ^ P.colHeight 0 := rfl

@[simp, grind =] lemma coeff_fibAreaFirstColGF (n : ℕ) : PowerSeries.coeff n fibAreaFirstColGF =
    ∑ P ∈ fibPolysOfArea n, (Polynomial.X : Polynomial ℤ) ^ P.colHeight 0 :=
  PowerSeries.coeff_mk n _

@[simp, grind =] lemma constantCoeff_fibAreaFirstColGF :
    PowerSeries.constantCoeff fibAreaFirstColGF = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fibAreaFirstColGF, fibPolysOfArea_zero,
    Finset.sum_empty]

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (h : ℕ) :
    (∑ i ∈ s, f i).coeff h = ∑ i ∈ s, (f i).coeff h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

/-- Extracting $[q^n s^h] H(q, s)$ recovers `(fibPolysOfAreaFirstCol n h).card`. -/
@[grind =] theorem coeff_s_coeff_q_fibAreaFirstColGF (n h : ℕ) :
    (PowerSeries.coeff n fibAreaFirstColGF).coeff h = ((fibPolysOfAreaFirstCol n h).card : ℤ) := by
  rw [coeff_fibAreaFirstColGF, poly_coeff_sum]; simp_rw [Polynomial.coeff_X_pow]
  rw [show (∑ P ∈ fibPolysOfArea n, if h = P.colHeight 0 then (1 : ℤ) else 0) =
      ∑ P ∈ fibPolysOfArea n, if P.colHeight 0 = h then (1 : ℤ) else 0 from
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega,
    Finset.sum_boole, ← fibPolysOfAreaFirstCol_def]

private noncomputable def mvEvalXYOneS : MvPolynomial (Fin 3) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, 1, Polynomial.X]

/-- Linear identity $(1 - s q) H(q, s) = s q + (s q)^2 F(1, 1, q)$ in $(\mathbb{Z}[s])⟦q⟧$. -/
theorem one_sub_s_q_mul_fibAreaFirstColGF :
    (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * fibAreaFirstColGF =
      PowerSeries.C Polynomial.X * PowerSeries.X +
        (PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2 *
          PowerSeries.map Polynomial.C fibAreaGF := by
  have hcat : PowerSeries.map mvEvalXYOneS fibCatalyticGF = fibAreaFirstColGF := by
    apply PowerSeries.ext; intro n; simp [mvEvalXYOneS, map_sum]
  have hemb : PowerSeries.map mvEvalXYOneS (PowerSeries.map mvEmbedXY fibAreaPerimGF) =
      PowerSeries.map Polynomial.C fibAreaGF := by
    apply PowerSeries.ext; intro n; simp [mvEvalXYOneS, mvEmbedXY, map_sum]
  have hfe := congrArg (PowerSeries.map mvEvalXYOneS) fibCatalyticGF_cleared_functional_eq
  simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    hcat, hemb] at hfe
  simp only [mvEvalXYOneS, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_one] at hfe
  exact sub_eq_zero.mp (cancel_unit_left (U := 1 - PowerSeries.C Polynomial.X * PowerSeries.X)
    (by simp) (by linear_combination hfe))

/-- Cleared-denominator rational identity for $H(q, s) = F(1, 1, q; s)$ in $(\mathbb{Z}[s])⟦q⟧$. -/
theorem fibAreaFirstColGF_cleared_eq :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) *
      (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * fibAreaFirstColGF =
      PowerSeries.X * PowerSeries.C Polynomial.X *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 * (1 - PowerSeries.C Polynomial.X)) := by
  have hfib := congrArg (PowerSeries.map (Polynomial.C : ℤ →+* Polynomial ℤ)) fibAreaGF_cleared_eq
  simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X] at hfib
  linear_combination (1 - PowerSeries.X - PowerSeries.X ^ 2) * one_sub_s_q_mul_fibAreaFirstColGF +
    (PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2 * hfib

/-- Rational generating function formula for $H(q, s) = F(1, 1, q; s)$ in $(\mathbb{Z}[s])⟦q⟧$. -/
theorem fibAreaFirstColGF_eq :
    fibAreaFirstColGF = PowerSeries.X * PowerSeries.C Polynomial.X *
      (1 - PowerSeries.X - PowerSeries.X ^ 2 * (1 - PowerSeries.C Polynomial.X)) *
      PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) *
        (1 - PowerSeries.C Polynomial.X * PowerSeries.X)) 1 := by
  rw [← fibAreaFirstColGF_cleared_eq, mul_comm _ (PowerSeries.invOfUnit _ 1), ← mul_assoc,
    PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]

private lemma fibPolysOfAreaFirstCol_one (n : ℕ) :
    (fibPolysOfAreaFirstCol n 1).card = if n = 1 then 1 else 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    have heq : fibPolysOfAreaFirstCol 1 1 = fibPolysOfArea 1 := by
      ext P; simp only [mem_fibPolysOfAreaFirstCol, mem_fibPolysOfArea, and_iff_left_iff_imp]
      intro harea; have := P.one_le_colHeight P.numCols_pos
      have := (P.colHeight_le_area 0).trans_eq harea; omega
    rw [heq, fibPolysOfArea_card]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro P hP; obtain ⟨ha, hh⟩ := mem_fibPolysOfAreaFirstCol.mp hP
    by_cases hc : P.numCols = 1
    · rw [P.area_eq_sum_colHeight, hc, Finset.range_one, Finset.sum_singleton, hh] at ha; omega
    · have := P.one_le_numCols; have := P.two_le_colHeight (k := 0) (by omega); omega

private lemma coeff_firstCol_step (n h : ℕ) :
    ((fibPolysOfAreaFirstCol (n + 1) (h + 1)).card : ℤ) -
      ((fibPolysOfAreaFirstCol n h).card : ℤ) =
      (if n = 0 ∧ h = 0 then 1 else 0) +
        (if 1 ≤ n ∧ h = 1 then (Nat.fib (n - 1) : ℤ) else 0) := by
  have hid := congrArg (fun G ↦ (PowerSeries.coeff (n + 1) G).coeff (h + 1))
    one_sub_s_q_mul_fibAreaFirstColGF
  have hLHS : (PowerSeries.coeff (n + 1)
      ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) * fibAreaFirstColGF)).coeff (h + 1) =
      ((fibPolysOfAreaFirstCol (n + 1) (h + 1)).card : ℤ) -
        ((fibPolysOfAreaFirstCol n h).card : ℤ) := by
    rw [show (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * fibAreaFirstColGF =
        fibAreaFirstColGF - (PowerSeries.C Polynomial.X * fibAreaFirstColGF) * PowerSeries.X by
        ring, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_mul, coeff_s_coeff_q_fibAreaFirstColGF, coeff_s_coeff_q_fibAreaFirstColGF]
  rw [← hLHS, hid, show PowerSeries.C Polynomial.X * PowerSeries.X +
        (PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2 * PowerSeries.map Polynomial.C fibAreaGF =
      PowerSeries.C Polynomial.X * PowerSeries.X +
        (PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.map Polynomial.C fibAreaGF) *
          PowerSeries.X ^ 2 by simp only [map_pow]; ring,
    (PowerSeries.coeff (n + 1)).map_add, Polynomial.coeff_add]
  congr 1
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp [Polynomial.coeff_X] <;> omega
  · rw [PowerSeries.coeff_mul_X_pow']
    by_cases hn1 : 1 ≤ n
    · rw [ite_eq_left_iff.mpr fun _ ↦ by omega, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
        coeff_fibAreaGF, fibPolysOfArea_card, show n + 1 - 2 = n - 1 by omega,
        Polynomial.X_pow_mul, Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> omega
    · rw [ite_eq_right_iff.mpr fun _ ↦ by omega, Polynomial.coeff_zero]; split_ifs <;> omega

/-- Unique Fibonacci polyomino of area $m + 2$ with first-column height $m + 2$. -/
theorem fibPolysOfAreaFirstCol_card_diag (m : ℕ) :
    (fibPolysOfAreaFirstCol (m + 2) (m + 2)).card = 1 := by
  induction m with
  | zero =>
    have h := coeff_firstCol_step 1 1
    rw [fibPolysOfAreaFirstCol_one 1, show (1 : ℕ) + 1 = 2 from rfl] at h
    simp only [↓reduceIte, Nat.cast_one, one_ne_zero, and_self, le_refl, Nat.sub_self,
      Nat.fib_zero, Nat.cast_zero, add_zero] at h
    change (fibPolysOfAreaFirstCol 2 2).card = 1; omega
  | succ m ih =>
    have h := coeff_firstCol_step (m + 2) (m + 2)
    simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, show m + 2 ≠ 1 by omega, add_zero] at h
    rw [show m + 1 + 2 = m + 3 by omega, show m + 2 + 1 = m + 3 by omega] at h ⊢; omega

/-- Generating-function form $[q^{m+2} s^{m+2}] H(q, s) = 1$ for $m \ge 0$. -/
theorem coeff_fibAreaFirstColGF_diag (m : ℕ) :
    (PowerSeries.coeff (m + 2) fibAreaFirstColGF).coeff (m + 2) = 1 := by
  rw [coeff_s_coeff_q_fibAreaFirstColGF, fibPolysOfAreaFirstCol_card_diag, Nat.cast_one]

/-- For $m \ge 0$ and $n \ge m + 3$, `(fibPolysOfAreaFirstCol n (m + 2)).card = F_{n - m - 2}`. -/
theorem fibPolysOfAreaFirstCol_card_of_ge (m n : ℕ) (hn : m + 3 ≤ n) :
    (fibPolysOfAreaFirstCol n (m + 2)).card = Nat.fib (n - m - 2) := by
  induction m generalizing n with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have h := coeff_firstCol_step (k + 2) 1
    rw [fibPolysOfAreaFirstCol_one (k + 2), ite_eq_right_iff.mpr (by omega),
      show k + 2 + 1 = k + 3 by omega, show (1 : ℕ) + 1 = 2 from rfl] at h
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show 1 ≤ k + 2 by omega, and_self, show k + 2 - 1 = k + 1 by omega,
      show k + 3 - 0 - 2 = k + 1 by omega, Nat.cast_zero, sub_zero, zero_add] at h ⊢
    omega
  | succ m ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := coeff_firstCol_step k (m + 2); have hrec := ih k (by omega)
    simp only [show ¬(k = 0 ∧ m + 2 = 0) by omega, ↓reduceIte,
      show m + 2 ≠ 1 by omega, and_false, add_zero] at h
    rw [show m + 2 + 1 = m + 3 by omega] at h
    rw [show m + 1 + 2 = m + 3 by omega, show k + 1 - (m + 1) - 2 = k - m - 2 by omega]; omega

/-- Generating-function form $[q^n s^{m+2}] H(q, s) = F_{n - m - 2}$ for $n \ge m + 3$. -/
theorem coeff_fibAreaFirstColGF_of_ge (m n : ℕ) (hn : m + 3 ≤ n) :
    (PowerSeries.coeff n fibAreaFirstColGF).coeff (m + 2) = (Nat.fib (n - m - 2) : ℤ) := by
  rw [coeff_s_coeff_q_fibAreaFirstColGF, fibPolysOfAreaFirstCol_card_of_ge m n hn]

end AreaAndFirstColumnGF

end Papers.arxiv_2609_30097
