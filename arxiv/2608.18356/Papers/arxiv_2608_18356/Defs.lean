module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ataleshvara Bhargava, "Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem",
arXiv:2608.18356 (staged 2026-08-18), https://arxiv.org/abs/2608.18356. Original paper
copyright (c) 2026 Ataleshvara Bhargava, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.NumberTheory.Analytic.VinogradovMeanValue.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Definitions and Core Primitives for Real-Exponent Waring Mean Value Estimates

Foundational definitions, counting finsets, exponential sums, real binomial coefficients,
subinterval partitions, and threshold functions for Ataleshvara Bhargava, *Mean Value Estimates
for a Real-Exponent Analogue of Waring's Problem* (`arXiv:2608.18356`,
`MeanValEstimates.tex`).

## Main declarations

- **Integer intervals & exponential sums**: `Papers.«arxiv-2608.18356».intFinsetIoc`,
  `Papers.«arxiv-2608.18356».realExpSum`,
  `Papers.«arxiv-2608.18356».realExpSumOn`, `Papers.«arxiv-2608.18356».mixedExpPoly`,
  `Papers.«arxiv-2608.18356».mixedExpPolySet`.
- **Real binomial coefficients**: `Papers.«arxiv-2608.18356».realBinom`,
  `Papers.«arxiv-2608.18356».iteratedDeriv_rpow_eq_factorial_mul_realBinom`.
- **Admissible Diophantine pairs**: `Papers.«arxiv-2608.18356».diopairSolFinset`,
  `Papers.«arxiv-2608.18356».IsAdmissibleDiophantinePair`,
  `Papers.«arxiv-2608.18356».not_isAdmissibleDiophantinePair_zero`,
  `Papers.«arxiv-2608.18356».isAdmissibleDiophantinePair_one_two`.
- **Mixed moment counting functions**: `Papers.«arxiv-2608.18356».mixedMomentSolFinset`,
  `Papers.«arxiv-2608.18356».mixedMomentCount`,
  `Papers.«arxiv-2608.18356».mixedMomentIntervalCount`,
  `Papers.«arxiv-2608.18356».mixedMomentDiagCount`.
- **Subinterval partitions**: `Papers.«arxiv-2608.18356».dyadicCellStart`,
  `Papers.«arxiv-2608.18356».dyadicCell`,
  `Papers.«arxiv-2608.18356».subintervalCover_exists`.
- **Waring counts & thresholds**: `Papers.«arxiv-2608.18356».ineqWaringCount`,
  `Papers.«arxiv-2608.18356».floorWaringCount`,
  `Papers.«arxiv-2608.18356».expectedIneqWaringConst`,
  `Papers.«arxiv-2608.18356».expectedFloorWaringConst`,
  `Papers.«arxiv-2608.18356».HasIneqWaringAsymptotic`,
  `Papers.«arxiv-2608.18356».HasFloorWaringAsymptotic`,
  `Papers.«arxiv-2608.18356».minVarsIneqWaring`, `Papers.«arxiv-2608.18356».minVarsFloorWaring`.

## Source correspondence

Corresponds to `MeanValEstimates.tex` (`arXiv:2608.18356`):
- Lines 105, 148, 224--229: `Papers.«arxiv-2608.18356».intFinsetIoc`,
  `Papers.«arxiv-2608.18356».realExpSum`,
  `Papers.«arxiv-2608.18356».realExpSumOn`, `Papers.«arxiv-2608.18356».mixedExpPoly`,
  `Papers.«arxiv-2608.18356».mixedExpPolySet`.
- Line 156: `Papers.«arxiv-2608.18356».realBinom`,
  `Papers.«arxiv-2608.18356».iteratedDeriv_rpow_eq_factorial_mul_realBinom`.
- `\label{def:diopair}` (lines 108--115): `Papers.«arxiv-2608.18356».diopairSolFinset`,
  `Papers.«arxiv-2608.18356».IsAdmissibleDiophantinePair`.
- `\label{eq:append}` (lines 209--223): `Papers.«arxiv-2608.18356».mixedMomentSolFinset`,
  `Papers.«arxiv-2608.18356».mixedMomentCount`,
  `Papers.«arxiv-2608.18356».mixedMomentIntervalCount`,
  `Papers.«arxiv-2608.18356».mixedMomentDiagCount`.
- Lines 339--348: `Papers.«arxiv-2608.18356».dyadicCellStart`,
  `Papers.«arxiv-2608.18356».dyadicCell`,
  `Papers.«arxiv-2608.18356».subintervalCover_exists`.
- Lines 123--145 (`\label{eq:maindioph}`): `Papers.«arxiv-2608.18356».ineqWaringCount`,
  `Papers.«arxiv-2608.18356».floorWaringCount`, `Papers.«arxiv-2608.18356».expectedIneqWaringConst`,
  `Papers.«arxiv-2608.18356».expectedFloorWaringConst`,
  `Papers.«arxiv-2608.18356».HasIneqWaringAsymptotic`,
  `Papers.«arxiv-2608.18356».HasFloorWaringAsymptotic`,
  `Papers.«arxiv-2608.18356».minVarsIneqWaring`,
  `Papers.«arxiv-2608.18356».minVarsFloorWaring`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_18356

open CircleMethod

/-! ### 1. Integer intervals and exponential sums -/

/-- The finite set of integers $x \in \mathbb{Z}$ satisfying $a < x \le b$. -/
noncomputable def intFinsetIoc (a b : ℝ) : Finset ℤ := Finset.Ioc ⌊a⌋ ⌊b⌋

theorem intFinsetIoc_def (a b : ℝ) : intFinsetIoc a b = Finset.Ioc ⌊a⌋ ⌊b⌋ := rfl

@[simp, grind =]
theorem mem_intFinsetIoc {a b : ℝ} {x : ℤ} :
    x ∈ intFinsetIoc a b ↔ a < (x : ℝ) ∧ (x : ℝ) ≤ b := by
  simp only [intFinsetIoc_def, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]

theorem intFinsetIoc_eq_empty_of_le {a b : ℝ} (hab : b ≤ a) : intFinsetIoc a b = ∅ := by
  rw [intFinsetIoc_def, Finset.Ioc_eq_empty (not_lt.mpr (Int.floor_mono hab))]

@[simp, grind =]
theorem intFinsetIoc_self (a : ℝ) : intFinsetIoc a a = ∅ := intFinsetIoc_eq_empty_of_le le_rfl

/-- Every integer in `Papers.«arxiv-2608.18356».intFinsetIoc a b` with `0 ≤ a` is strictly
positive. -/
theorem pos_of_mem_intFinsetIoc {a b : ℝ} (ha : 0 ≤ a) {x : ℤ} (hx : x ∈ intFinsetIoc a b) :
    0 < x := Int.cast_pos.mp (lt_of_le_of_lt ha (mem_intFinsetIoc.mp hx).1)

theorem intFinsetIoc_subset_intFinsetIoc {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    intFinsetIoc a₁ b₁ ⊆ intFinsetIoc a₂ b₂ := fun _ hx ↦
  mem_intFinsetIoc.mpr ⟨lt_of_le_of_lt ha (mem_intFinsetIoc.mp hx).1,
    le_trans (mem_intFinsetIoc.mp hx).2 hb⟩

theorem disjoint_intFinsetIoc_of_le {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≤ a₂) :
    Disjoint (intFinsetIoc a₁ b₁) (intFinsetIoc a₂ b₂) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂; rw [mem_intFinsetIoc] at hx₁ hx₂; linarith

/-- Cardinality upper bound `((intFinsetIoc a b).card : ℝ) ≤ b - a + 1` for `a ≤ b`. -/
theorem card_intFinsetIoc_le {a b : ℝ} (hab : a ≤ b) :
    ((intFinsetIoc a b).card : ℝ) ≤ b - a + 1 := by
  rw [intFinsetIoc_def, Int.card_Ioc]
  have hcast : ((⌊b⌋ - ⌊a⌋).toNat : ℝ) = (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) := by
    exact_mod_cast (by rw [Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono hab)),
      Int.cast_sub] : (((⌊b⌋ - ⌊a⌋).toNat : ℤ) : ℝ) = (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ))
  rw [hcast]; linarith [Int.floor_le b, Int.sub_one_lt_floor a]

/-- For `0 ≤ a`, `intFinsetIoc a b = (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).map Nat.castEmbedding`. -/
theorem intFinsetIoc_eq_map_nat {a b : ℝ} (ha : 0 ≤ a) :
    intFinsetIoc a b = (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).map Nat.castEmbedding := by
  ext x; simp only [mem_intFinsetIoc, Finset.mem_map, Finset.mem_Ioc, Nat.castEmbedding_apply]
  constructor
  · rintro ⟨hax, hxb⟩
    have hx_nn : 0 ≤ x := (Int.cast_pos.mp (lt_of_le_of_lt ha hax)).le
    have hnx : (x.toNat : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx_nn
    exact ⟨x.toNat, ⟨(Nat.floor_lt ha).mpr (hnx.symm ▸ hax),
      (Nat.le_floor_iff (le_trans ha (le_trans hax.le hxb))).mpr (hnx.symm ▸ hxb)⟩,
      Int.toNat_of_nonneg hx_nn⟩
  · rintro ⟨n, ⟨han, hnb⟩, rfl⟩
    refine ⟨(Nat.floor_lt ha).mp han, ?_⟩
    by_cases hb0 : 0 ≤ b
    · exact (Nat.le_floor_iff hb0).mp hnb
    · have hn0 : n = 0 := by rw [Nat.floor_of_nonpos (le_of_not_ge hb0)] at hnb; omega
      exact False.elim (lt_irrefl (0 : ℝ) (by
        simpa [hn0] using lt_of_le_of_lt ha ((Nat.floor_lt ha).mp han)))

/-- The real-exponent exponential sum $g(\alpha; X) = \sum_{X < x \le 2X} e(\alpha x^\theta)$. -/
noncomputable def realExpSum (θ X : ℝ) (α : ℝ) : ℂ :=
  ∑ x ∈ intFinsetIoc X (2 * X), stdExp (α * (x : ℝ) ^ θ)

theorem realExpSum_def (θ X α : ℝ) :
    realExpSum θ X α = ∑ x ∈ intFinsetIoc X (2 * X), stdExp (α * (x : ℝ) ^ θ) := rfl

theorem realExpSum_of_nonpos {θ X : ℝ} (hX : X ≤ 0) (α : ℝ) : realExpSum θ X α = 0 := by
  rw [realExpSum_def, intFinsetIoc_eq_empty_of_le (by linarith), Finset.sum_empty]

@[simp, grind =]
theorem realExpSum_zero_right (θ α : ℝ) : realExpSum θ 0 α = 0 := realExpSum_of_nonpos le_rfl α

/-- For `0 ≤ X`, `realExpSum θ X α` equals the sum over `Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊`. -/
theorem realExpSum_eq_sum_nat {θ X : ℝ} (hX : 0 ≤ X) (α : ℝ) :
    realExpSum θ X α = ∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (α * (x : ℝ) ^ θ) := by
  rw [realExpSum_def, intFinsetIoc_eq_map_nat hX, Finset.sum_map]; simp

theorem norm_realExpSum_le (θ X α : ℝ) : ‖realExpSum θ X α‖ ≤ (intFinsetIoc X (2 * X)).card := by
  rw [realExpSum_def]; exact (norm_sum_le _ _).trans (by simp)

/-- Continuity of `Papers.«arxiv-2608.18356».realExpSum θ X` in `α`. -/
@[fun_prop]
theorem continuous_realExpSum (θ X : ℝ) : Continuous (realExpSum θ X) := by
  rw [show realExpSum θ X = fun α ↦ ∑ x ∈ intFinsetIoc X (2 * X), stdExp (α * (x : ℝ) ^ θ) from
    funext (realExpSum_def θ X)]; fun_prop

theorem measurable_realExpSum (θ X : ℝ) : Measurable (realExpSum θ X) :=
  (continuous_realExpSum θ X).measurable

/-- The real-exponent exponential sum $g(\alpha; I) = \sum_{x \in I} e(\alpha x^\theta)$. -/
noncomputable def realExpSumOn (θ : ℝ) (I : Finset ℤ) (α : ℝ) : ℂ :=
  ∑ x ∈ I, stdExp (α * (x : ℝ) ^ θ)

theorem realExpSumOn_def (θ : ℝ) (I : Finset ℤ) (α : ℝ) :
    realExpSumOn θ I α = ∑ x ∈ I, stdExp (α * (x : ℝ) ^ θ) := rfl

@[simp, grind =]
theorem realExpSumOn_empty (θ α : ℝ) : realExpSumOn θ ∅ α = 0 := by simp [realExpSumOn_def]

theorem realExpSum_eq_realExpSumOn (θ X α : ℝ) :
    realExpSum θ X α = realExpSumOn θ (intFinsetIoc X (2 * X)) α := rfl

theorem norm_realExpSumOn_le (θ : ℝ) (I : Finset ℤ) (α : ℝ) : ‖realExpSumOn θ I α‖ ≤ I.card := by
  rw [realExpSumOn_def]; exact (norm_sum_le _ _).trans (by simp)

/-- Continuity of `Papers.«arxiv-2608.18356».realExpSumOn θ I` in `α`. -/
@[fun_prop]
theorem continuous_realExpSumOn (θ : ℝ) (I : Finset ℤ) : Continuous (realExpSumOn θ I) := by
  rw [show realExpSumOn θ I = fun α ↦ ∑ x ∈ I, stdExp (α * (x : ℝ) ^ θ) from
    funext (realExpSumOn_def θ I)]; fun_prop

theorem measurable_realExpSumOn (θ : ℝ) (I : Finset ℤ) : Measurable (realExpSumOn θ I) :=
  (continuous_realExpSumOn θ I).measurable

/-- Mixed exponential polynomial
$H(\alpha, \boldsymbol{\beta}_n; I) = \sum_{x \in I} e(\alpha x^\theta + \sum_{j=1}^n \beta_j x^j)$.
-/
noncomputable def mixedExpPoly (θ : ℝ) (n : ℕ) (I : Finset ℤ) (α : ℝ) (β : Fin n → ℝ) : ℂ :=
  ∑ x ∈ I, stdExp (α * (x : ℝ) ^ θ + ∑ j : Fin n, β j * (x : ℝ) ^ (j.val + 1))

theorem mixedExpPoly_def (θ : ℝ) (n : ℕ) (I : Finset ℤ) (α : ℝ) (β : Fin n → ℝ) :
    mixedExpPoly θ n I α β =
      ∑ x ∈ I, stdExp (α * (x : ℝ) ^ θ + ∑ j : Fin n, β j * (x : ℝ) ^ (j.val + 1)) := rfl

@[simp, grind =]
theorem mixedExpPoly_empty (θ : ℝ) (n : ℕ) (α : ℝ) (β : Fin n → ℝ) :
    mixedExpPoly θ n ∅ α β = 0 := by simp [mixedExpPoly_def]

@[simp, grind =]
theorem mixedExpPoly_zero_deg (θ : ℝ) (I : Finset ℤ) (α : ℝ) (β : Fin 0 → ℝ) :
    mixedExpPoly θ 0 I α β = realExpSumOn θ I α := by simp [mixedExpPoly_def, realExpSumOn_def]

theorem norm_mixedExpPoly_le (θ : ℝ) (n : ℕ) (I : Finset ℤ) (α : ℝ) (β : Fin n → ℝ) :
    ‖mixedExpPoly θ n I α β‖ ≤ I.card := by
  rw [mixedExpPoly_def]; exact (norm_sum_le _ _).trans (by simp)

/-- Additivity of `Papers.«arxiv-2608.18356».mixedExpPoly` over a pairwise-disjoint
`Finset.biUnion`. -/
theorem mixedExpPoly_biUnion {ι : Type*} (θ : ℝ) (n : ℕ) (s : Finset ι) (f : ι → Finset ℤ)
    (hs : (s : Set ι).PairwiseDisjoint f) (α : ℝ) (β : Fin n → ℝ) :
    mixedExpPoly θ n (s.biUnion f) α β = ∑ q ∈ s, mixedExpPoly θ n (f q) α β := by
  rw [mixedExpPoly_def, Finset.sum_biUnion hs]; rfl

/-- Joint continuity of `Papers.«arxiv-2608.18356».mixedExpPoly θ n I` on `ℝ × (Fin n → ℝ)`. -/
@[fun_prop]
theorem continuous_mixedExpPoly (θ : ℝ) (n : ℕ) (I : Finset ℤ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ mixedExpPoly θ n I p.1 p.2) := by
  rw [show (fun p : ℝ × (Fin n → ℝ) ↦ mixedExpPoly θ n I p.1 p.2) =
      fun p ↦ ∑ x ∈ I, stdExp (p.1 * (x : ℝ) ^ θ + ∑ j : Fin n, p.2 j * (x : ℝ) ^ (j.val + 1))
    from funext fun p ↦ mixedExpPoly_def θ n I p.1 p.2]; fun_prop

theorem measurable_mixedExpPoly (θ : ℝ) (n : ℕ) (I : Finset ℤ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦ mixedExpPoly θ n I p.1 p.2) :=
  (continuous_mixedExpPoly θ n I).measurable

/-- Restricted-pair exponential polynomial $H_{\mathcal{S}}(\alpha, \boldsymbol{\beta}_n)$
over $\mathcal{S} \subseteq \mathbb{Z}^h \times \mathbb{Z}^h$. -/
noncomputable def mixedExpPolySet (θ : ℝ) (h n : ℕ)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (α : ℝ) (β : Fin n → ℝ) : ℂ :=
  ∑ p ∈ S,
    stdExp (α * ∑ i : Fin h, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ) +
      ∑ j : Fin n, β j * ∑ i : Fin h, ((p.1 i : ℝ) ^ (j.val + 1) - (p.2 i : ℝ) ^ (j.val + 1)))

theorem mixedExpPolySet_def (θ : ℝ) (h n : ℕ) (S : Finset ((Fin h → ℤ) × (Fin h → ℤ)))
    (α : ℝ) (β : Fin n → ℝ) :
    mixedExpPolySet θ h n S α β =
      ∑ p ∈ S,
        stdExp (α * ∑ i : Fin h, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ) +
          ∑ j : Fin n,
            β j * ∑ i : Fin h, ((p.1 i : ℝ) ^ (j.val + 1) - (p.2 i : ℝ) ^ (j.val + 1))) := rfl

@[simp, grind =]
theorem mixedExpPolySet_empty (θ : ℝ) (h n : ℕ) (α : ℝ) (β : Fin n → ℝ) :
    mixedExpPolySet θ h n ∅ α β = 0 := by simp [mixedExpPolySet_def]

private lemma prod_stdExp_eq_stdExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, stdExp (f i) = stdExp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, stdExp_add]

/-- On `I₁^h ×ˢ I₁^h`, `mixedExpPolySet` factors as `mixedExpPoly ^ h * star mixedExpPoly ^ h`. -/
theorem mixedExpPolySet_product (θ : ℝ) (h n : ℕ) (I₁ : Finset ℤ) (α : ℝ) (β : Fin n → ℝ) :
    mixedExpPolySet θ h n
        ((Fintype.piFinset fun _ : Fin h ↦ I₁) ×ˢ (Fintype.piFinset fun _ : Fin h ↦ I₁))
        α β =
      mixedExpPoly θ n I₁ α β ^ h * star (mixedExpPoly θ n I₁ α β) ^ h := by
  let B := Fintype.piFinset fun _ : Fin h ↦ I₁
  let e : ℤ → ℂ := fun x ↦ stdExp (α * (x : ℝ) ^ θ + ∑ j : Fin n, β j * (x : ℝ) ^ (j.val + 1))
  have h1 : mixedExpPoly θ n I₁ α β ^ h = ∑ x ∈ B, ∏ i : Fin h, e (x i) := by
    rw [mixedExpPoly_def]
    simpa [B, e] using Finset.prod_univ_sum (fun (_ : Fin h) ↦ I₁) (fun _ ↦ e)
  have h2 : star (mixedExpPoly θ n I₁ α β) ^ h = ∑ y ∈ B, ∏ i : Fin h, star (e (y i)) := by
    rw [mixedExpPoly_def, star_sum]
    simpa [B] using Finset.prod_univ_sum (fun (_ : Fin h) ↦ I₁) (fun _ (y : ℤ) ↦ star (e y))
  rw [h1, h2, Finset.sum_mul_sum, ← Finset.sum_product', mixedExpPolySet_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfst : ∏ i : Fin h, e (p.1 i) = stdExp (∑ i : Fin h,
      (α * (p.1 i : ℝ) ^ θ + ∑ j : Fin n, β j * (p.1 i : ℝ) ^ (j.val + 1))) :=
    prod_stdExp_eq_stdExp_sum Finset.univ _
  have hsnd : ∏ i : Fin h, star (e (p.2 i)) = stdExp (- ∑ i : Fin h,
      (α * (p.2 i : ℝ) ^ θ + ∑ j : Fin n, β j * (p.2 i : ℝ) ^ (j.val + 1))) := by
    simp only [fun y ↦ star_stdExp _, e, prod_stdExp_eq_stdExp_sum, Finset.sum_neg_distrib]
  rw [hfst, hsnd, ← stdExp_add]; congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ β j * (p.1 i : ℝ) ^ (j.val + 1)),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ β j * (p.2 i : ℝ) ^ (j.val + 1))]; ring

theorem norm_mixedExpPolySet_le_card (θ : ℝ) (h n : ℕ)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (α : ℝ) (β : Fin n → ℝ) :
    ‖mixedExpPolySet θ h n S α β‖ ≤ S.card := by
  rw [mixedExpPolySet_def]; exact (norm_sum_le _ _).trans (by simp)

/-- Joint continuity of `Papers.«arxiv-2608.18356».mixedExpPolySet θ h n S` on `ℝ × (Fin n → ℝ)`. -/
@[fun_prop]
theorem continuous_mixedExpPolySet (θ : ℝ) (h n : ℕ)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ mixedExpPolySet θ h n S p.1 p.2) := by
  rw [show (fun p : ℝ × (Fin n → ℝ) ↦ mixedExpPolySet θ h n S p.1 p.2) = fun q ↦ ∑ p ∈ S,
      stdExp (q.1 * ∑ i : Fin h, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ) + ∑ j : Fin n,
        q.2 j * ∑ i : Fin h, ((p.1 i : ℝ) ^ (j.val + 1) - (p.2 i : ℝ) ^ (j.val + 1)))
    from funext fun q ↦ mixedExpPolySet_def θ h n S q.1 q.2]; fun_prop

theorem measurable_mixedExpPolySet (θ : ℝ) (h n : ℕ)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦ mixedExpPolySet θ h n S p.1 p.2) :=
  (continuous_mixedExpPolySet θ h n S).measurable

/-! ### 2. Real binomial coefficients -/

/-- Generalized real binomial coefficient
$\binom{\theta}{i} = \frac{1}{i!} \prod_{j=0}^{i-1} (\theta - j)$. -/
noncomputable def realBinom (θ : ℝ) (i : ℕ) : ℝ :=
  (∏ j ∈ Finset.range i, (θ - (j : ℝ))) / (i.factorial : ℝ)

theorem realBinom_def (θ : ℝ) (i : ℕ) :
    realBinom θ i = (∏ j ∈ Finset.range i, (θ - (j : ℝ))) / (i.factorial : ℝ) := rfl

@[simp, grind =]
theorem realBinom_zero (θ : ℝ) : realBinom θ 0 = 1 := by simp [realBinom_def]

@[simp, grind =]
theorem realBinom_one (θ : ℝ) : realBinom θ 1 = θ := by simp [realBinom_def]

/-- Successor recurrence `realBinom θ (i + 1) = realBinom θ i * (θ - i) / (i + 1)`. -/
theorem realBinom_succ (θ : ℝ) (i : ℕ) :
    realBinom θ (i + 1) = realBinom θ i * (θ - (i : ℝ)) / ((i + 1 : ℕ) : ℝ) := by
  rw [realBinom_def, realBinom_def, Finset.prod_range_succ, Nat.factorial_succ]
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hsucc : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hfac, hsucc]

theorem factorial_mul_realBinom (θ : ℝ) (i : ℕ) :
    (i.factorial : ℝ) * realBinom θ i = ∏ j ∈ Finset.range i, (θ - (j : ℝ)) := by
  rw [realBinom_def]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)]

/-- When `θ` is not an integer, `Papers.«arxiv-2608.18356».realBinom θ i` is nonzero for every
`i : ℕ`. -/
theorem realBinom_ne_zero_of_not_intCast {θ : ℝ} (hθ : ∀ k : ℤ, θ ≠ (k : ℝ)) (i : ℕ) :
    realBinom θ i ≠ 0 := by
  rw [realBinom_def]
  exact div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (by simpa using hθ j))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))

/-- When `(i : ℝ) - 1 < θ`, `Papers.«arxiv-2608.18356».realBinom θ i` is strictly positive. -/
theorem realBinom_pos_of_lt {θ : ℝ} {i : ℕ} (hi : (i : ℝ) - 1 < θ) : 0 < realBinom θ i := by
  rw [realBinom_def]
  refine div_pos (Finset.prod_pos fun j hj ↦ ?_) (Nat.cast_pos.mpr (Nat.factorial_pos i))
  have hj1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
  linarith

/-- For a natural number `n : ℕ`,
`Papers.«arxiv-2608.18356».realBinom (n : ℝ) i = (Nat.choose n i : ℝ)`. -/
theorem realBinom_natCast (n i : ℕ) : realBinom (n : ℝ) i = (Nat.choose n i : ℝ) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i) : (i.factorial : ℝ) ≠ 0)
  rw [factorial_mul_realBinom]
  by_cases hi : i ≤ n
  · have hprod : (∏ j ∈ Finset.range i, ((n : ℝ) - (j : ℝ))) =
        ((Nat.descFactorial n i : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun j hj ↦
        (Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hi)).symm
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  · have hni : n < i := lt_of_not_ge hi
    rw [Nat.choose_eq_zero_of_lt hni, Nat.cast_zero, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hni) (sub_self (n : ℝ))

/-- At any `T > 0`, `iteratedDeriv i (fun t : ℝ ↦ t ^ θ) T = i! * realBinom θ i * T ^ (θ - i)`.
-/
theorem iteratedDeriv_rpow_eq_factorial_mul_realBinom {θ T : ℝ} (hT : 0 < T) (i : ℕ) :
    iteratedDeriv i (fun t : ℝ ↦ t ^ θ) T =
      (i.factorial : ℝ) * realBinom θ i * T ^ (θ - (i : ℝ)) := by
  induction i generalizing T with
  | zero => simp [realBinom_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have hev : (iteratedDeriv i (fun t : ℝ ↦ t ^ θ)) =ᶠ[nhds T]
        fun t : ℝ ↦ (i.factorial : ℝ) * realBinom θ i * t ^ (θ - (i : ℝ)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hT] with t ht; exact ih ht
    rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (p := θ - (i : ℝ))
      (Or.inl hT.ne')).const_mul ((i.factorial : ℝ) * realBinom θ i)).deriv,
      realBinom_succ, Nat.factorial_succ]
    have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; rw [show θ - ((i : ℝ) + 1) = θ - (i : ℝ) - 1 by ring]; field_simp [hi1]

/-! ### 3. Admissible Diophantine pairs -/

private lemma abs_intCast_le_iff_mem_Icc_floor {x : ℤ} {R : ℝ} :
    |(x : ℝ)| ≤ R ↔ x ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
  rw [abs_le, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith)),
    Int.le_floor.mpr h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have h1' : ((-x : ℤ) : ℝ) ≤ R := Int.le_floor.mp (neg_le.mp h1)
  push_cast at h1'; exact ⟨by linarith, Int.le_floor.mp h2⟩

/-- The finite set $\mathcal{C}_{m,k}(Y)$ of integer pairs `(x, y)` with coordinates bounded by
`C₀ * Y` satisfying `|∑ j, (x j ^ (i + 1) - y j ^ (i + 1))| ≤ C i * Y ^ ((i + 1) * (1 - 1 / k))`
for all `i : Fin (k - 1)`. -/
noncomputable def diopairSolFinset (m k : ℕ) (C₀ : ℝ) (C : Fin (k - 1) → ℝ) (Y : ℝ) :
    Finset ((Fin m → ℤ) × (Fin m → ℤ)) :=
  let box := Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-⌊C₀ * Y⌋) ⌊C₀ * Y⌋
  (box ×ˢ box).filter fun p ↦ ∀ i : Fin (k - 1),
    |((∑ j : Fin m, (p.1 j ^ (i.val + 1) - p.2 j ^ (i.val + 1)) : ℤ) : ℝ)| ≤
      C i * Y ^ ((i.val + 1 : ℝ) * (1 - (k : ℝ)⁻¹))

theorem diopairSolFinset_def (m k : ℕ) (C₀ : ℝ) (C : Fin (k - 1) → ℝ) (Y : ℝ) :
    diopairSolFinset m k C₀ C Y =
      ((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-⌊C₀ * Y⌋) ⌊C₀ * Y⌋) ×ˢ
        (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-⌊C₀ * Y⌋) ⌊C₀ * Y⌋)).filter fun p ↦
          ∀ i : Fin (k - 1),
            |((∑ j : Fin m, (p.1 j ^ (i.val + 1) - p.2 j ^ (i.val + 1)) : ℤ) : ℝ)| ≤
              C i * Y ^ ((i.val + 1 : ℝ) * (1 - (k : ℝ)⁻¹)) := rfl

@[simp, grind =]
theorem mem_diopairSolFinset {m k : ℕ} {C₀ : ℝ} {C : Fin (k - 1) → ℝ} {Y : ℝ}
    {p : (Fin m → ℤ) × (Fin m → ℤ)} :
    p ∈ diopairSolFinset m k C₀ C Y ↔
      (∀ j : Fin m, |(p.1 j : ℝ)| ≤ C₀ * Y) ∧ (∀ j : Fin m, |(p.2 j : ℝ)| ≤ C₀ * Y) ∧
        ∀ i : Fin (k - 1),
          |((∑ j : Fin m, (p.1 j ^ (i.val + 1) - p.2 j ^ (i.val + 1)) : ℤ) : ℝ)| ≤
            C i * Y ^ ((i.val + 1 : ℝ) * (1 - (k : ℝ)⁻¹)) := by
  simp only [diopairSolFinset_def, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    ← abs_intCast_le_iff_mem_Icc_floor]; tauto

theorem diopairSolFinset_mono {m k : ℕ} {C₀ C₀' : ℝ} {C C' : Fin (k - 1) → ℝ} {Y : ℝ}
    (hC₀ : C₀ ≤ C₀') (hC : ∀ i, C i ≤ C' i) (hY : 0 ≤ Y) :
    diopairSolFinset m k C₀ C Y ⊆ diopairSolFinset m k C₀' C' Y := fun _ hp ↦ by
  rw [mem_diopairSolFinset] at hp ⊢
  exact ⟨fun j ↦ (hp.1 j).trans (mul_le_mul_of_nonneg_right hC₀ hY),
    fun j ↦ (hp.2.1 j).trans (mul_le_mul_of_nonneg_right hC₀ hY),
    fun i ↦ (hp.2.2 i).trans (mul_le_mul_of_nonneg_right (hC i) (Real.rpow_nonneg hY _))⟩

/-- Bridge from `CircleMethod.vinogradovCenteredCount` to
`Papers.«arxiv-2608.18356».diopairSolFinset`. -/
theorem vinogradovCenteredCount_le_card_diopairSolFinset (m k : ℕ) {C₀ : ℝ}
    {C : Fin (k - 1) → ℝ} {Y : ℝ} (hC₀ : 0 ≤ C₀) (hC : ∀ i, 0 ≤ C i) (hY : 0 ≤ Y) :
    vinogradovCenteredCount m (k - 1) C₀ Y ≤ (diopairSolFinset m k C₀ C Y).card := by
  rw [vinogradovCenteredCount_def]; refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_vinogradovSolFinset] at hp; rw [mem_diopairSolFinset]
  have hfl_le : (⌊C₀ * Y⌋₊ : ℝ) ≤ C₀ * Y := Nat.floor_le (mul_nonneg hC₀ hY)
  have hbd : ∀ x ∈ Finset.Icc (-(⌊C₀ * Y⌋₊ : ℤ)) (⌊C₀ * Y⌋₊ : ℤ), |(x : ℝ)| ≤ C₀ * Y :=
    fun x hx ↦ by
      rw [Finset.mem_Icc] at hx; rw [abs_le]
      have h1 : -((⌊C₀ * Y⌋₊ : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
      have h2 : (x : ℝ) ≤ ((⌊C₀ * Y⌋₊ : ℤ) : ℝ) := by exact_mod_cast hx.2
      push_cast at h1 h2; exact ⟨by linarith, by linarith⟩
  refine ⟨fun j ↦ hbd _ (hp.1 j), fun j ↦ hbd _ (hp.2.1 j), fun i ↦ ?_⟩
  have hi := hp.2.2 i; simp only [Pi.zero_apply, add_zero] at hi
  rw [show ∑ j : Fin m, (p.1 j ^ (i.val + 1) - p.2 j ^ (i.val + 1)) = 0 by
    rw [Finset.sum_sub_distrib, hi, sub_self], Int.cast_zero, abs_zero]
  exact mul_nonneg (hC i) (Real.rpow_nonneg hY _)

/-- A pair `(m, k)` with `2 ≤ k` is an *admissible Diophantine pair* if for all positive
`C₀`, `C : Fin (k - 1) → ℝ`, and `ε > 0`, `(diopairSolFinset m k C₀ C Y).card` is
$O_{C_0, C, \varepsilon}(Y^{2m - (k - 1)/2 + \varepsilon})$ for `Y ≥ 1`. -/
def IsAdmissibleDiophantinePair (m k : ℕ) : Prop :=
  2 ≤ k ∧ ∀ (C₀ : ℝ) (C : Fin (k - 1) → ℝ), 0 < C₀ → (∀ i, 0 < C i) → ∀ {ε : ℝ}, 0 < ε →
    ∃ A > 0, ∀ Y : ℝ, 1 ≤ Y →
      ((diopairSolFinset m k C₀ C Y).card : ℝ) ≤ A * Y ^ ((2 * m : ℝ) - ((k - 1 : ℝ) / 2) + ε)

theorem isAdmissibleDiophantinePair_def (m k : ℕ) :
    IsAdmissibleDiophantinePair m k ↔ 2 ≤ k ∧ ∀ (C₀ : ℝ) (C : Fin (k - 1) → ℝ), 0 < C₀ →
      (∀ i, 0 < C i) → ∀ {ε : ℝ}, 0 < ε → ∃ A > 0, ∀ Y : ℝ, 1 ≤ Y →
        ((diopairSolFinset m k C₀ C Y).card : ℝ) ≤ A * Y ^ ((2 * m : ℝ) - ((k - 1 : ℝ) / 2) + ε) :=
  Iff.rfl

/-- Intended-domain negative witness: for `2 ≤ k`, `(0, k)` is not an admissible Diophantine pair.
-/
theorem not_isAdmissibleDiophantinePair_zero {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsAdmissibleDiophantinePair 0 k := by
  intro hadm
  obtain ⟨A, -, hA⟩ := ((isAdmissibleDiophantinePair_def 0 k).mp hadm).2
    1 (fun _ ↦ 1) one_pos (fun _ ↦ one_pos) (ε := (1 / 4 : ℝ)) (by norm_num)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlim : Filter.Tendsto (fun Y : ℝ ↦ A * Y ^ (-((k - 1 : ℝ) / 2 - 1 / 4)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (k - 1 : ℝ) / 2 - 1 / 4)).const_mul A
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let Y := max 1 Y₀
  have hY_small := hY₀ Y (le_max_right 1 Y₀)
  have hcard1 : (diopairSolFinset 0 k 1 (fun _ ↦ 1) Y).card = 1 := by
    have huniv : diopairSolFinset 0 k 1 (fun _ ↦ 1) Y = Finset.univ := by
      ext p; simp only [mem_diopairSolFinset, IsEmpty.forall_iff, Finset.univ_eq_empty,
        Finset.sum_empty, Int.cast_zero, abs_zero, one_mul, true_and, Finset.mem_univ, iff_true]
      exact fun _ ↦ Real.rpow_nonneg (le_trans zero_le_one (le_max_left 1 Y₀)) _
    rw [huniv, Finset.card_univ]; simp
  have hY_bound := hA Y (le_max_left 1 Y₀)
  rw [hcard1, Nat.cast_one, show (2 * (0 : ℕ) : ℝ) - ((k - 1 : ℝ) / 2) + (1 / 4 : ℝ) =
    -((k - 1 : ℝ) / 2 - 1 / 4) by norm_num; ring] at hY_bound
  linarith

/-- Intended-domain positive witness: `(1, 2)` is an admissible Diophantine pair. -/
theorem isAdmissibleDiophantinePair_one_two : IsAdmissibleDiophantinePair 1 2 := by
  refine ⟨le_rfl, fun C₀ C hC₀ hC ε hε ↦ ?_⟩
  have hC0 : 0 < C 0 := hC 0
  refine ⟨(2 * C₀ + 1) * (2 * C 0 + 1), by positivity, fun Y hY ↦ ?_⟩
  let R₁ := C₀ * Y; let R₂ := C 0 * Y ^ (1 / 2 : ℝ)
  have hR₁ : 0 ≤ R₁ := mul_nonneg hC₀.le (by linarith)
  have hR₂ : 0 ≤ R₂ := mul_nonneg hC0.le (Real.rpow_nonneg (by linarith) _)
  let box₁ := Finset.Icc (-⌊R₁⌋) ⌊R₁⌋
  let emb : ℤ → ℤ ↪ ℤ × ℤ := fun x ↦ ⟨fun y ↦ (x, y), fun _ _ h ↦ congr_arg Prod.snd h⟩
  let target := box₁.biUnion fun x ↦ (Finset.Icc (x - ⌊R₂⌋) (x + ⌊R₂⌋)).map (emb x)
  have hle_target : (diopairSolFinset 1 2 C₀ C Y).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 0, p.2 0)) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, mem_diopairSolFinset] at hp
      have hdiff := hp.2.2 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.val_zero, zero_add,
        pow_one, Finset.sum_singleton, Int.cast_sub, Nat.cast_ofNat] at hdiff
      rw [show ((0 : ℕ) + 1 : ℝ) * (1 - (2 : ℝ)⁻¹) = 1 / 2 by norm_num] at hdiff
      have hsub := Finset.mem_Icc.mp (abs_intCast_le_iff_mem_Icc_floor.mp
        (by push_cast; simpa [R₂] using hdiff : |((p.1 0 - p.2 0 : ℤ) : ℝ)| ≤ R₂))
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p.1 0,
        abs_intCast_le_iff_mem_Icc_floor.mp (hp.1 0),
        Finset.mem_map.mpr ⟨p.2 0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩)
    · intro p _ q _ hpq; ext i <;> fin_cases i <;>
        [exact congr_arg Prod.fst hpq; exact congr_arg Prod.snd hpq]
  have htarget_le : target.card ≤ box₁.card * (2 * ⌊R₂⌋₊ + 1) := by
    refine Finset.card_biUnion_le.trans_eq ?_
    calc ∑ x ∈ box₁, ((Finset.Icc (x - ⌊R₂⌋) (x + ⌊R₂⌋)).map (emb x)).card
        = ∑ _x ∈ box₁, (2 * ⌊R₂⌋₊ + 1) := Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.card_map, Int.card_Icc, (Int.natCast_floor_eq_floor hR₂).symm]; omega
      _ = box₁.card * (2 * ⌊R₂⌋₊ + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hbox₁_le : (box₁.card : ℝ) ≤ (2 * C₀ + 1) * Y := by
    have hc : box₁.card = 2 * ⌊R₁⌋₊ + 1 := by
      dsimp [box₁]; rw [Int.card_Icc, (Int.natCast_floor_eq_floor hR₁).symm]; omega
    rw [hc]; push_cast; nlinarith [Nat.floor_le hR₁]
  have hbox₂_le : ((2 * ⌊R₂⌋₊ + 1 : ℕ) : ℝ) ≤ (2 * C 0 + 1) * Y ^ (1 / 2 : ℝ) := by
    have hY_half : 1 ≤ Y ^ (1 / 2 : ℝ) := Real.one_le_rpow hY (by norm_num)
    push_cast; nlinarith [Nat.floor_le hR₂]
  have hY32 : Y * Y ^ (1 / 2 : ℝ) = Y ^ (3 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one Y]; rw [← Real.rpow_add (by linarith)]; norm_num
  have hle1 : ((diopairSolFinset 1 2 C₀ C Y).card : ℝ) ≤
      (box₁.card : ℝ) * ((2 * ⌊R₂⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hle_target.trans htarget_le
  calc ((diopairSolFinset 1 2 C₀ C Y).card : ℝ)
      ≤ ((2 * C₀ + 1) * Y) * ((2 * C 0 + 1) * Y ^ (1 / 2 : ℝ)) :=
        hle1.trans (mul_le_mul hbox₁_le hbox₂_le (Nat.cast_nonneg _) (by positivity))
    _ = (2 * C₀ + 1) * (2 * C 0 + 1) * Y ^ (3 / 2 : ℝ) := by rw [← hY32]; ring
    _ ≤ (2 * C₀ + 1) * (2 * C 0 + 1) * Y ^ ((2 * (1 : ℕ) : ℝ) - ((2 - 1 : ℝ) / 2) + ε) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by norm_num; linarith))
        (by positivity)

/-! ### 4. Mixed moment counting functions -/

/-- The finite set of solutions `(x, y) : (Fin r → ℤ) × (Fin r → ℤ)` (empty when `r < h`) to the
mixed system $|x_1^\theta + \cdots - y_r^\theta| < \delta$, $\sum (x_i^n - y_i^n) = m$, and
$\sum (x_i^j - y_i^j) = 0$ ($1 \le j < n$) when $n \ge 1$, with head in `S` and tail in `I₂`. -/
noncomputable def mixedMomentSolFinset (θ : ℝ) (r h n : ℕ)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) (δ : ℝ) (m : ℤ) :
    Finset ((Fin r → ℤ) × (Fin r → ℤ)) :=
  if h_le : h ≤ r then
    let box1 := (S.biUnion fun p ↦ Finset.univ.image p.1 ∪ Finset.univ.image p.2) ∪ I₂
    let fullBox :=
      (Fintype.piFinset fun _ : Fin r ↦ box1) ×ˢ (Fintype.piFinset fun _ : Fin r ↦ box1)
    @Finset.filter _ (fun p ↦
      (fun i : Fin h ↦ p.1 ⟨i.val, lt_of_lt_of_le i.isLt h_le⟩,
       fun i : Fin h ↦ p.2 ⟨i.val, lt_of_lt_of_le i.isLt h_le⟩) ∈ S ∧
      (∀ i : Fin r, h ≤ i.val → p.1 i ∈ I₂ ∧ p.2 i ∈ I₂) ∧
      |∑ i : Fin r, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)| < δ ∧
      (1 ≤ n → (∑ i : Fin r, (p.1 i ^ n - p.2 i ^ n) = m) ∧
        ∀ j ∈ Finset.Ico 1 n, ∑ i : Fin r, (p.1 i ^ j - p.2 i ^ j) = 0))
      (Classical.decPred _) fullBox
  else ∅

@[simp, grind =]
theorem mixedMomentSolFinset_of_lt {θ : ℝ} {r h n : ℕ} (hrh : r < h)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) (δ : ℝ) (m : ℤ) :
    mixedMomentSolFinset θ r h n S I₂ δ m = ∅ := by
  simp only [mixedMomentSolFinset, dite_eq_right_iff]; intro hle; omega

@[simp, grind =]
theorem mem_mixedMomentSolFinset {θ : ℝ} {r h n : ℕ}
    {S : Finset ((Fin h → ℤ) × (Fin h → ℤ))} {I₂ : Finset ℤ} {δ : ℝ} {m : ℤ}
    {p : (Fin r → ℤ) × (Fin r → ℤ)} :
    p ∈ mixedMomentSolFinset θ r h n S I₂ δ m ↔ ∃ h_le : h ≤ r,
      (fun i : Fin h ↦ p.1 ⟨i.val, lt_of_lt_of_le i.isLt h_le⟩,
       fun i : Fin h ↦ p.2 ⟨i.val, lt_of_lt_of_le i.isLt h_le⟩) ∈ S ∧
      (∀ i : Fin r, h ≤ i.val → p.1 i ∈ I₂ ∧ p.2 i ∈ I₂) ∧
      |∑ i : Fin r, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)| < δ ∧
      (1 ≤ n → (∑ i : Fin r, (p.1 i ^ n - p.2 i ^ n) = m) ∧
        ∀ j ∈ Finset.Ico 1 n, ∑ i : Fin r, (p.1 i ^ j - p.2 i ^ j) = 0) := by
  by_cases h_le : h ≤ r
  · rw [mixedMomentSolFinset, dite_eq_left_of_eq_true (eq_true h_le),
      @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product, Fintype.mem_piFinset,
      Fintype.mem_piFinset]
    refine ⟨fun ⟨_, hS, hI, hδ, hn⟩ ↦ ⟨h_le, hS, hI, hδ, hn⟩, fun ⟨_, hS, hI, hδ, hn⟩ ↦
      ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, hS, hI, hδ, hn⟩⟩
    · by_cases hi : i.val < h
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hS, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩)⟩)
      · exact Finset.mem_union_right _ (hI i (le_of_not_gt hi)).1
    · by_cases hi : i.val < h
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hS, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩)⟩)
      · exact Finset.mem_union_right _ (hI i (le_of_not_gt hi)).2
  · simp [mixedMomentSolFinset_of_lt (lt_of_not_ge h_le), h_le]

theorem mem_mixedMomentSolFinset_of_le {θ : ℝ} {r h n : ℕ} (h_le : h ≤ r)
    {S : Finset ((Fin h → ℤ) × (Fin h → ℤ))} {I₂ : Finset ℤ} {δ : ℝ} {m : ℤ}
    {p : (Fin r → ℤ) × (Fin r → ℤ)} :
    p ∈ mixedMomentSolFinset θ r h n S I₂ δ m ↔
      (fun i : Fin h ↦ p.1 ⟨i.val, lt_of_lt_of_le i.isLt h_le⟩,
       fun i : Fin h ↦ p.2 ⟨i.val, lt_of_lt_of_le i.isLt h_le⟩) ∈ S ∧
      (∀ i : Fin r, h ≤ i.val → p.1 i ∈ I₂ ∧ p.2 i ∈ I₂) ∧
      |∑ i : Fin r, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)| < δ ∧
      (1 ≤ n → (∑ i : Fin r, (p.1 i ^ n - p.2 i ^ n) = m) ∧
        ∀ j ∈ Finset.Ico 1 n, ∑ i : Fin r, (p.1 i ^ j - p.2 i ^ j) = 0) := by
  rw [mem_mixedMomentSolFinset]
  exact ⟨fun ⟨_, h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h_le, h1, h2, h3, h4⟩⟩

theorem mixedMomentSolFinset_of_nonpos {θ : ℝ} {r h n : ℕ}
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) {δ : ℝ} (hδ : δ ≤ 0) (m : ℤ) :
    mixedMomentSolFinset θ r h n S I₂ δ m = ∅ := by
  ext p; simp only [mem_mixedMomentSolFinset, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro _ _ _ hlt _; exact absurd (lt_of_le_of_lt (abs_nonneg _) hlt) (not_lt.mpr hδ)

theorem mixedMomentSolFinset_mono {θ : ℝ} {r h n : ℕ}
    {S S' : Finset ((Fin h → ℤ) × (Fin h → ℤ))} {I₂ I₂' : Finset ℤ} {δ δ' : ℝ} {m : ℤ}
    (hS : S ⊆ S') (hI₂ : I₂ ⊆ I₂') (hδ : δ ≤ δ') :
    mixedMomentSolFinset θ r h n S I₂ δ m ⊆ mixedMomentSolFinset θ r h n S' I₂' δ' m := by
  intro p hp; rcases mem_mixedMomentSolFinset.mp hp with ⟨h_le, hpS, hpI₂, hpδ, hpn⟩
  exact mem_mixedMomentSolFinset.mpr
    ⟨h_le, hS hpS, fun i hi ↦ ⟨hI₂ (hpI₂ i hi).1, hI₂ (hpI₂ i hi).2⟩, lt_of_lt_of_le hpδ hδ, hpn⟩

/-- The mixed counting function $V_{r,h}^n(\mathcal{S}, I_2; \delta, m)$. -/
noncomputable def mixedMomentCount (θ : ℝ) (r h n : ℕ)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) (δ : ℝ) (m : ℤ) : ℕ :=
  (mixedMomentSolFinset θ r h n S I₂ δ m).card

theorem mixedMomentCount_def (θ : ℝ) (r h n : ℕ)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) (δ : ℝ) (m : ℤ) :
    mixedMomentCount θ r h n S I₂ δ m = (mixedMomentSolFinset θ r h n S I₂ δ m).card := rfl

@[simp, grind =]
theorem mixedMomentCount_of_lt {θ : ℝ} {r h n : ℕ} (hrh : r < h)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) (δ : ℝ) (m : ℤ) :
    mixedMomentCount θ r h n S I₂ δ m = 0 := by simp [mixedMomentCount_def, hrh]

theorem mixedMomentCount_of_nonpos {θ : ℝ} {r h n : ℕ}
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) {δ : ℝ} (hδ : δ ≤ 0) (m : ℤ) :
    mixedMomentCount θ r h n S I₂ δ m = 0 := by
  rw [mixedMomentCount_def, mixedMomentSolFinset_of_nonpos S I₂ hδ m, Finset.card_empty]

theorem mixedMomentCount_mono {θ : ℝ} {r h n : ℕ}
    {S S' : Finset ((Fin h → ℤ) × (Fin h → ℤ))} {I₂ I₂' : Finset ℤ} {δ δ' : ℝ} {m : ℤ}
    (hS : S ⊆ S') (hI₂ : I₂ ⊆ I₂') (hδ : δ ≤ δ') :
    mixedMomentCount θ r h n S I₂ δ m ≤ mixedMomentCount θ r h n S' I₂' δ' m :=
  Finset.card_le_card (mixedMomentSolFinset_mono hS hI₂ hδ)

/-- Degree-slicing identity: for `1 ≤ n`, if every solution counted in
`mixedMomentCount θ r h (n - 1) S I₂ δ 0` satisfies `|∑ i, (x_i^n - y_i^n)| ≤ M`, then
`mixedMomentCount θ r h (n - 1) S I₂ δ 0 = ∑ m ∈ Icc (-M) M, mixedMomentCount θ r h n S I₂ δ m`.
-/
theorem mixedMomentCount_eq_sum_target {θ : ℝ} {r h n : ℕ} (hn : 1 ≤ n)
    {S : Finset ((Fin h → ℤ) × (Fin h → ℤ))} {I₂ : Finset ℤ} {δ : ℝ} {M : ℤ}
    (hM : ∀ p ∈ mixedMomentSolFinset θ r h (n - 1) S I₂ δ 0,
      |∑ i : Fin r, (p.1 i ^ n - p.2 i ^ n)| ≤ M) :
    mixedMomentCount θ r h (n - 1) S I₂ δ 0 =
      ∑ m ∈ Finset.Icc (-M) M, mixedMomentCount θ r h n S I₂ δ m := by
  rw [mixedMomentCount_def, Finset.card_eq_sum_card_fiberwise
    (f := fun p : (Fin r → ℤ) × (Fin r → ℤ) ↦ ∑ i : Fin r, (p.1 i ^ n - p.2 i ^ n))
    (fun p hp ↦ Finset.mem_Icc.mpr (abs_le.mp (hM p hp)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mixedMomentCount_def]; congr 1; ext p
  simp only [Finset.mem_filter, mem_mixedMomentSolFinset]
  constructor
  · rintro ⟨⟨h_le, hpS, hpI₂, hpδ, hprev⟩, hfm⟩
    refine ⟨h_le, hpS, hpI₂, hpδ, fun _ ↦ ⟨hfm, fun j hj ↦ ?_⟩⟩
    rw [Finset.mem_Ico] at hj
    rcases lt_or_eq_of_le (by omega : j ≤ n - 1) with hj_lt | rfl
    · exact (hprev (by omega)).2 j (Finset.mem_Ico.mpr ⟨hj.1, hj_lt⟩)
    · exact (hprev (by omega)).1
  · rintro ⟨h_le, hpS, hpI₂, hpδ, hcurr⟩
    refine ⟨⟨h_le, hpS, hpI₂, hpδ, fun h1 ↦ ⟨(hcurr hn).2 (n - 1)
      (Finset.mem_Ico.mpr ⟨h1, by omega⟩), fun j hj ↦ ?_⟩⟩, (hcurr hn).1⟩
    rw [Finset.mem_Ico] at hj; exact (hcurr hn).2 j (Finset.mem_Ico.mpr ⟨hj.1, by omega⟩)

/-- The interval mixed counting function $V_{r,h}^n(I_1, I_2; \delta, m)$ with
$\mathcal{S} = I_1^h \times I_1^h$. -/
noncomputable def mixedMomentIntervalCount (θ : ℝ) (r h n : ℕ) (I₁ I₂ : Finset ℤ)
    (δ : ℝ) (m : ℤ) : ℕ :=
  mixedMomentCount θ r h n
    ((Fintype.piFinset fun _ : Fin h ↦ I₁) ×ˢ (Fintype.piFinset fun _ : Fin h ↦ I₁)) I₂ δ m

theorem mixedMomentIntervalCount_def (θ : ℝ) (r h n : ℕ) (I₁ I₂ : Finset ℤ) (δ : ℝ) (m : ℤ) :
    mixedMomentIntervalCount θ r h n I₁ I₂ δ m =
      mixedMomentCount θ r h n
        ((Fintype.piFinset fun _ : Fin h ↦ I₁) ×ˢ (Fintype.piFinset fun _ : Fin h ↦ I₁))
        I₂ δ m := rfl

theorem mixedMomentIntervalCount_mono {θ : ℝ} {r h n : ℕ} {I₁ I₁' I₂ I₂' : Finset ℤ}
    {δ δ' : ℝ} {m : ℤ} (hI₁ : I₁ ⊆ I₁') (hI₂ : I₂ ⊆ I₂') (hδ : δ ≤ δ') :
    mixedMomentIntervalCount θ r h n I₁ I₂ δ m ≤
      mixedMomentIntervalCount θ r h n I₁' I₂' δ' m := by
  refine mixedMomentCount_mono ?_ hI₂ hδ
  intro p hp; simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
  exact ⟨fun i ↦ hI₁ (hp.1 i), fun i ↦ hI₁ (hp.2 i)⟩

/-- Domination of `mixedMomentCount` by `mixedMomentIntervalCount` when `S ⊆ I₁^h ×ˢ I₁^h`. -/
theorem mixedMomentCount_le_mixedMomentIntervalCount {θ : ℝ} {r h n : ℕ}
    {S : Finset ((Fin h → ℤ) × (Fin h → ℤ))} {I₁ I₂ : Finset ℤ}
    (hS : S ⊆ (Fintype.piFinset fun _ : Fin h ↦ I₁) ×ˢ (Fintype.piFinset fun _ : Fin h ↦ I₁))
    (δ : ℝ) (m : ℤ) :
    mixedMomentCount θ r h n S I₂ δ m ≤ mixedMomentIntervalCount θ r h n I₁ I₂ δ m :=
  mixedMomentCount_mono hS Finset.Subset.rfl le_rfl

/-- Diagonal mixed counting function $V_r^n(I; \delta, m) = V_{r,r}^n(I, I; \delta, m)$. -/
noncomputable def mixedMomentDiagCount (θ : ℝ) (r n : ℕ) (I : Finset ℤ) (δ : ℝ) (m : ℤ) : ℕ :=
  mixedMomentIntervalCount θ r r n I I δ m

theorem mixedMomentDiagCount_def (θ : ℝ) (r n : ℕ) (I : Finset ℤ) (δ : ℝ) (m : ℤ) :
    mixedMomentDiagCount θ r n I δ m = mixedMomentIntervalCount θ r r n I I δ m := rfl

theorem mixedMomentDiagCount_mono {θ : ℝ} {r n : ℕ} {I I' : Finset ℤ} {δ δ' : ℝ} {m : ℤ}
    (hI : I ⊆ I') (hδ : δ ≤ δ') :
    mixedMomentDiagCount θ r n I δ m ≤ mixedMomentDiagCount θ r n I' δ' m :=
  mixedMomentIntervalCount_mono hI hI hδ

/-- When $I_1 = I_2 = I$ and $h \le r$, `mixedMomentIntervalCount` equals `mixedMomentDiagCount`. -/
theorem mixedMomentIntervalCount_self_eq_diag (θ : ℝ) {r h n : ℕ} (h_le : h ≤ r)
    (I : Finset ℤ) (δ : ℝ) (m : ℤ) :
    mixedMomentIntervalCount θ r h n I I δ m = mixedMomentDiagCount θ r n I δ m := by
  rw [mixedMomentIntervalCount_def, mixedMomentDiagCount_def, mixedMomentIntervalCount_def,
    mixedMomentCount_def, mixedMomentCount_def]; congr 1; ext p
  rw [mem_mixedMomentSolFinset_of_le h_le, mem_mixedMomentSolFinset_of_le le_rfl]
  simp only [Finset.mem_product, Fintype.mem_piFinset]
  refine ⟨fun ⟨⟨h1, h2⟩, htail, hδ, hn⟩ ↦
      ⟨⟨fun i ↦ if hi : i.val < h then h1 ⟨i.val, hi⟩ else (htail i (le_of_not_gt hi)).1,
        fun i ↦ if hi : i.val < h then h2 ⟨i.val, hi⟩ else (htail i (le_of_not_gt hi)).2⟩,
      fun i hi ↦ absurd i.isLt (not_lt.mpr hi), hδ, hn⟩,
    fun ⟨⟨h1, h2⟩, _, hδ, hn⟩ ↦ ⟨⟨fun i ↦ h1 ⟨i.val, lt_of_lt_of_le i.isLt h_le⟩,
      fun i ↦ h2 ⟨i.val, lt_of_lt_of_le i.isLt h_le⟩⟩, fun i _ ↦ ⟨h1 i, h2 i⟩, hδ, hn⟩⟩

/-- Splitting inequality $V_r^n(I; \delta, m) \le V_{r,h}^n(I, I'; \delta, m)$ when
$I \subseteq I'$ and $h \le r$. -/
theorem mixedMomentIntervalCount_diag_le_split (θ : ℝ) {r h n : ℕ} (h_le : h ≤ r)
    {I I' : Finset ℤ} (hI : I ⊆ I') (δ : ℝ) (m : ℤ) :
    mixedMomentDiagCount θ r n I δ m ≤ mixedMomentIntervalCount θ r h n I I' δ m := by
  rw [← mixedMomentIntervalCount_self_eq_diag θ h_le I δ m]
  exact mixedMomentIntervalCount_mono Finset.Subset.rfl hI le_rfl

/-- Degree-slicing identity for `Papers.«arxiv-2608.18356».mixedMomentDiagCount`. -/
theorem mixedMomentDiagCount_eq_sum_target {θ : ℝ} {r n : ℕ} (hn : 1 ≤ n)
    {I : Finset ℤ} {δ : ℝ} {M : ℤ}
    (hM : ∀ p ∈ mixedMomentSolFinset θ r r (n - 1)
        ((Fintype.piFinset fun _ : Fin r ↦ I) ×ˢ (Fintype.piFinset fun _ : Fin r ↦ I)) I δ 0,
      |∑ i : Fin r, (p.1 i ^ n - p.2 i ^ n)| ≤ M) :
    mixedMomentDiagCount θ r (n - 1) I δ 0 =
      ∑ m ∈ Finset.Icc (-M) M, mixedMomentDiagCount θ r n I δ m :=
  mixedMomentCount_eq_sum_target hn hM

/-! ### 5. Subinterval partitions -/

private lemma cell_index_bounds {x A B ℓ : ℝ} (hAx : A < x) (hxB : x ≤ B) (hℓ : 0 < ℓ) :
    let j : ℕ := ⌈(x - A) / ℓ⌉₊ - 1
    (j : ℝ) ≤ (B - A) / ℓ ∧ A + (j : ℝ) * ℓ < x ∧ x ≤ A + ((j + 1 : ℕ) : ℝ) * ℓ := by
  set t : ℝ := (x - A) / ℓ
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hAx) hℓ
  have ht_le : t ≤ (B - A) / ℓ := div_le_div_of_nonneg_right (sub_le_sub_right hxB A) hℓ.le
  have hceil_pos : 1 ≤ ⌈t⌉₊ := Nat.one_le_ceil_iff.mpr ht_pos
  set j : ℕ := ⌈t⌉₊ - 1
  have hj_lt_t : (j : ℝ) < t := by
    by_contra hnot; push Not at hnot; have : ⌈t⌉₊ ≤ j := Nat.ceil_le.mpr hnot; omega
  have ht_le_j1 : t ≤ ((j + 1 : ℕ) : ℝ) := by rw [show j + 1 = ⌈t⌉₊ by omega]; exact Nat.le_ceil t
  have htl : t * ℓ = x - A := div_mul_cancel₀ _ hℓ.ne'
  exact ⟨(hj_lt_t.trans_le ht_le).le, by linarith [mul_lt_mul_of_pos_right hj_lt_t hℓ],
    by linarith [mul_le_mul_of_nonneg_right ht_le_j1 hℓ.le]⟩

/-- Left endpoint $X_{\mathbf{q}^{(v)}} = X + \sum_{i=1}^v q_i X^{\gamma_i}$ of the level-`v`
subinterval cell. -/
noncomputable def dyadicCellStart (X : ℝ) (γ : ℕ → ℝ) (v : ℕ) (q : ℕ → ℕ) : ℝ :=
  X + ∑ i ∈ Finset.Icc 1 v, (q i : ℝ) * X ^ γ i

theorem dyadicCellStart_def (X : ℝ) (γ : ℕ → ℝ) (v : ℕ) (q : ℕ → ℕ) :
    dyadicCellStart X γ v q = X + ∑ i ∈ Finset.Icc 1 v, (q i : ℝ) * X ^ γ i := rfl

@[simp, grind =]
theorem dyadicCellStart_zero (X : ℝ) (γ : ℕ → ℝ) (q : ℕ → ℕ) :
    dyadicCellStart X γ 0 q = X := by simp [dyadicCellStart_def]

theorem dyadicCellStart_succ_update (X : ℝ) (γ : ℕ → ℝ) (v j : ℕ) (q : ℕ → ℕ) :
    dyadicCellStart X γ (v + 1) (Function.update q (v + 1) j) =
      dyadicCellStart X γ v q + (j : ℝ) * X ^ γ (v + 1) := by
  rw [dyadicCellStart_def, dyadicCellStart_def]
  have hIcc : Finset.Icc 1 (v + 1) = insert (v + 1) (Finset.Icc 1 v) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Function.update_self, Finset.sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (by simp only [Finset.mem_Icc] at hi; omega)]]
  ring

/-- The level-`v` integer subinterval cell
$I(\mathbf{q}^{(v)}) = (X_{\mathbf{q}^{(v)}}, X_{\mathbf{q}^{(v)}} + X^{\gamma_v}] \cap \mathbb{Z}$.
-/
noncomputable def dyadicCell (X : ℝ) (γ : ℕ → ℝ) (v : ℕ) (q : ℕ → ℕ) : Finset ℤ :=
  intFinsetIoc (dyadicCellStart X γ v q) (dyadicCellStart X γ v q + X ^ γ v)

theorem dyadicCell_def (X : ℝ) (γ : ℕ → ℝ) (v : ℕ) (q : ℕ → ℕ) :
    dyadicCell X γ v q =
      intFinsetIoc (dyadicCellStart X γ v q) (dyadicCellStart X γ v q + X ^ γ v) := rfl

theorem dyadicCell_zero {X : ℝ} {γ : ℕ → ℝ} (hγ : γ 0 = 1) (q : ℕ → ℕ) :
    dyadicCell X γ 0 q = intFinsetIoc X (2 * X) := by
  rw [dyadicCell_def, dyadicCellStart_zero, hγ, Real.rpow_one, two_mul]

/-- Children `dyadicCell X γ (v + 1) (Function.update q (v + 1) j)` are pairwise disjoint for
`0 < X`. -/
theorem dyadicCell_pairwiseDisjoint {X : ℝ} (hX : 0 < X) (γ : ℕ → ℝ) (v : ℕ) (q : ℕ → ℕ) :
    Pairwise fun j k : ℕ ↦
      Disjoint (dyadicCell X γ (v + 1) (Function.update q (v + 1) j))
        (dyadicCell X γ (v + 1) (Function.update q (v + 1) k)) := by
  have hlt : ∀ {j k : ℕ}, j < k → Disjoint (dyadicCell X γ (v + 1) (Function.update q (v + 1) j))
      (dyadicCell X γ (v + 1) (Function.update q (v + 1) k)) := fun {j k} hjk ↦ by
    rw [dyadicCell_def, dyadicCell_def, dyadicCellStart_succ_update, dyadicCellStart_succ_update]
    refine disjoint_intFinsetIoc_of_le ?_
    have hpow_nn : 0 ≤ X ^ γ (v + 1) := Real.rpow_nonneg hX.le _
    have hjkR : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    push_cast at hjkR; nlinarith
  intro j k hne; rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact hlt hjk
  · exact (hlt hkj).symm

/-- Covering inclusion
$I(\mathbf{q}^{(v)}) \subseteq \bigsqcup_{j=0}^{\lfloor X^{\gamma_v - \gamma_{v+1}} \rfloor_+}
I(\mathbf{q}^{(v+1)} | j)$ for `0 < X`. -/
theorem dyadicCell_subset_biUnion {X : ℝ} (hX : 0 < X) (γ : ℕ → ℝ) (v : ℕ) (q : ℕ → ℕ) :
    dyadicCell X γ v q ⊆
      (Finset.range (⌊X ^ (γ v - γ (v + 1))⌋₊ + 1)).biUnion fun j ↦
        dyadicCell X γ (v + 1) (Function.update q (v + 1) j) := by
  intro x hx; rw [dyadicCell_def, mem_intFinsetIoc] at hx
  let A := dyadicCellStart X γ v q; let ℓ := X ^ γ (v + 1)
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hX _
  obtain ⟨hj_le, hlow, hhigh⟩ := cell_index_bounds hx.1 hx.2 hℓ
  have hj_bound : ⌈((x : ℝ) - A) / ℓ⌉₊ - 1 ≤ ⌊X ^ (γ v - γ (v + 1))⌋₊ := by
    apply Nat.le_floor; rw [Real.rpow_sub hX (γ v) (γ (v + 1))]
    simpa [A, ℓ, add_sub_cancel_left] using hj_le
  refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_bound), ?_⟩
  rw [dyadicCell_def, mem_intFinsetIoc, dyadicCellStart_succ_update]
  push_cast at hhigh; exact ⟨hlow, by dsimp [A, ℓ] at hhigh ⊢; linarith⟩

/-- **General subinterval cover**: any half-open integer interval `intFinsetIoc A B` with
`A ≤ B` and `B - A ≤ L` can be partitioned into `m ≤ ⌊L / ℓ⌋₊ + 1` pairwise disjoint
subintervals `intFinsetIoc (a k) (b k)` with `[a k, b k] ⊆ [A, B]` and real width `b k - a k ≤ ℓ`.
-/
theorem subintervalCover_exists {A B L ℓ : ℝ} (hAB : A ≤ B) (hL : B - A ≤ L) (hℓ : 0 < ℓ) :
    ∃ (m : ℕ) (a b : Fin m → ℝ),
      m ≤ ⌊L / ℓ⌋₊ + 1 ∧
      (∀ k : Fin m, A ≤ a k ∧ a k ≤ b k ∧ b k ≤ B ∧ b k - a k ≤ ℓ) ∧
      Pairwise (fun j k ↦ Disjoint (intFinsetIoc (a j) (b j)) (intFinsetIoc (a k) (b k))) ∧
      intFinsetIoc A B = Finset.univ.biUnion fun k : Fin m ↦ intFinsetIoc (a k) (b k) := by
  let m : ℕ := ⌊(B - A) / ℓ⌋₊ + 1
  let a : Fin m → ℝ := fun k ↦ A + (k.val : ℝ) * ℓ
  let b : Fin m → ℝ := fun k ↦ min (A + ((k.val + 1 : ℕ) : ℝ) * ℓ) B
  refine ⟨m, a, b, Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right hL hℓ.le)),
    fun k ↦ ?_, ?_, ?_⟩
  · have hk_real : (k.val : ℝ) ≤ (B - A) / ℓ := (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)).trans
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hAB) hℓ.le))
    have hak_le_B : a k ≤ B := by have := (le_div_iff₀ hℓ).mp hk_real; dsimp [a]; linarith
    have hA_le_ak : A ≤ a k := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
    have hak_step : a k ≤ A + ((k.val + 1 : ℕ) : ℝ) * ℓ := by dsimp [a]; push_cast; nlinarith
    have hmin := min_le_left (A + ((k.val + 1 : ℕ) : ℝ) * ℓ) B
    dsimp [a, b] at hmin ⊢; push_cast at hmin
    exact ⟨hA_le_ak, le_min hak_step hak_le_B, min_le_right _ _, by push_cast; linarith⟩
  · have hlt : ∀ {j k : Fin m}, j < k →
        Disjoint (intFinsetIoc (a j) (b j)) (intFinsetIoc (a k) (b k)) := fun {j k} hjk ↦ by
      refine disjoint_intFinsetIoc_of_le ?_
      have hmin := min_le_left (A + ((j.val + 1 : ℕ) : ℝ) * ℓ) B
      have hjkR : ((j.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hjk
      dsimp [a, b] at hmin ⊢; nlinarith
    intro j k hne; rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact hlt hjk
    · exact (hlt hkj).symm
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_intFinsetIoc]
    refine ⟨fun ⟨hAx, hxB⟩ ↦ ?_, fun ⟨k, hax, hxb⟩ ↦ ?_⟩
    · obtain ⟨hk_le, hlow, hhigh⟩ := cell_index_bounds hAx hxB hℓ
      exact ⟨⟨⌈((x : ℝ) - A) / ℓ⌉₊ - 1, Nat.lt_succ_of_le (Nat.le_floor hk_le)⟩,
        hlow, le_min hhigh hxB⟩
    · have hA_le_ak : A ≤ a k := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
      exact ⟨lt_of_le_of_lt hA_le_ak hax, le_trans hxb (min_le_right _ _)⟩

/-! ### 6. Waring inequality and floor counts and threshold functions -/

/-- The representation count $R_{s,\theta,\tau}(\Lambda)$ of positive integer tuples
`(x₁, ..., xₛ)` satisfying $|\sum_{i=1}^s x_i^\theta - \Lambda| < \tau$. -/
noncomputable def ineqWaringCount (s : ℕ) (θ τ Λ : ℝ) : ℕ :=
  Set.ncard {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ |∑ i : Fin s, (x i : ℝ) ^ θ - Λ| < τ}

theorem ineqWaringCount_def (s : ℕ) (θ τ Λ : ℝ) :
    ineqWaringCount s θ τ Λ =
      Set.ncard {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ |∑ i : Fin s, (x i : ℝ) ^ θ - Λ| < τ} := rfl

theorem ineqWaringCount_of_nonpos_tau {s : ℕ} {θ τ Λ : ℝ} (hτ : τ ≤ 0) :
    ineqWaringCount s θ τ Λ = 0 := by
  have hemp : {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ |∑ i : Fin s, (x i : ℝ) ^ θ - Λ| < τ} = ∅ := by
    ext x; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hlt; exact absurd (lt_of_le_of_lt (abs_nonneg _) hlt) (not_lt.mpr hτ)
  rw [ineqWaringCount_def, hemp, Set.ncard_empty]

private lemma nat_le_floor_succ_of_rpow_lt {x : ℕ} {θ B : ℝ} (hx : 1 ≤ x) (hθ : 0 < θ)
    (hpow : (x : ℝ) ^ θ < B) : x ≤ ⌊B ^ θ⁻¹⌋₊ + 1 := by
  have hx_pos : 0 < (x : ℝ) := Nat.cast_pos.mpr hx
  have hrpow : ((x : ℝ) ^ θ) ^ θ⁻¹ < B ^ θ⁻¹ :=
    Real.rpow_lt_rpow (Real.rpow_pos_of_pos hx_pos θ).le hpow (inv_pos.mpr hθ)
  rw [← Real.rpow_mul hx_pos.le, mul_inv_cancel₀ hθ.ne', Real.rpow_one] at hrpow
  have hle_fl : x ≤ ⌊B ^ θ⁻¹⌋₊ := by
    by_contra hnot
    have hgtR : (⌊B ^ θ⁻¹⌋₊ + 1 : ℝ) ≤ x := by exact_mod_cast lt_of_not_ge hnot
    linarith [Nat.lt_floor_add_one (B ^ θ⁻¹)]
  omega

private lemma ncard_filter_of_subset_box {s : ℕ} (M : ℕ) (P : (Fin s → ℕ) → Prop)
    [DecidablePred P] (hsub : {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ P x} ⊆
      ↑(Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 M)) :
    Set.ncard {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ P x} =
      ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 M).filter P).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x
  simp only [Set.mem_ofPred, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Icc]
  refine ⟨fun ⟨hx1, hx2⟩ ↦ ⟨?_, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨fun i ↦ (hx1 i).1, hx2⟩⟩
  have hmem := hsub ⟨hx1, hx2⟩
  simpa only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc] using hmem

/-- For `0 < θ`, every solution in `ineqWaringCount s θ τ Λ` lies in
`(Icc 1 (⌊(Λ + τ) ^ θ⁻¹⌋₊ + 1)) ^ s`. -/
theorem ineqWaringSet_subset_piFinset {s : ℕ} {θ : ℝ} (hθ : 0 < θ) (τ Λ : ℝ) :
    {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ |∑ i : Fin s, (x i : ℝ) ^ θ - Λ| < τ} ⊆
      ↑(Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 (⌊(Λ + τ) ^ θ⁻¹⌋₊ + 1)) := by
  intro x hx; rw [Set.mem_ofPred] at hx
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
  have hsum_lt : ∑ j : Fin s, (x j : ℝ) ^ θ < Λ + τ := by linarith [(abs_lt.mp hx.2).2]
  have hsingle : (x i : ℝ) ^ θ ≤ ∑ j : Fin s, (x j : ℝ) ^ θ :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.mem_univ i)
  exact ⟨hx.1 i, nat_le_floor_succ_of_rpow_lt (hx.1 i) hθ (lt_of_le_of_lt hsingle hsum_lt)⟩

/-- For `0 < θ`, the solution set of `ineqWaringCount` is finite. -/
theorem finite_ineqWaringSet {s : ℕ} {θ : ℝ} (hθ : 0 < θ) (τ Λ : ℝ) :
    {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ |∑ i : Fin s, (x i : ℝ) ^ θ - Λ| < τ}.Finite :=
  ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 (⌊(Λ + τ) ^ θ⁻¹⌋₊ + 1)).finite_toSet).subset
    (ineqWaringSet_subset_piFinset hθ τ Λ)

/-- Finite-box cardinality formula for `Papers.«arxiv-2608.18356».ineqWaringCount` when `0 < θ`. -/
theorem ineqWaringCount_eq_card_filter {s : ℕ} {θ : ℝ} (hθ : 0 < θ) (τ Λ : ℝ) :
    ineqWaringCount s θ τ Λ =
      ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 (⌊(Λ + τ) ^ θ⁻¹⌋₊ + 1)).filter
        fun x ↦ |∑ i : Fin s, (x i : ℝ) ^ θ - Λ| < τ).card :=
  ncard_filter_of_subset_box _ _ (ineqWaringSet_subset_piFinset hθ τ Λ)

/-- The representation count $R_{s,\theta}(N)$ of positive integer tuples `(x₁, ..., xₛ)`
satisfying $\sum_{i=1}^s \lfloor x_i^\theta \rfloor_+ = N$. -/
noncomputable def floorWaringCount (s : ℕ) (θ : ℝ) (N : ℕ) : ℕ :=
  Set.ncard {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i : Fin s, ⌊(x i : ℝ) ^ θ⌋₊ = N}

theorem floorWaringCount_def (s : ℕ) (θ : ℝ) (N : ℕ) :
    floorWaringCount s θ N =
      Set.ncard {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i : Fin s, ⌊(x i : ℝ) ^ θ⌋₊ = N} := rfl

/-- For `0 < θ`, every solution in `floorWaringCount s θ N` lies in
`(Icc 1 (⌊((N + s : ℕ) : ℝ) ^ θ⁻¹⌋₊ + 1)) ^ s`. -/
theorem floorWaringSet_subset_piFinset {s : ℕ} {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i : Fin s, ⌊(x i : ℝ) ^ θ⌋₊ = N} ⊆
      ↑(Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 (⌊((N + s : ℕ) : ℝ) ^ θ⁻¹⌋₊ + 1)) := by
  intro x hx; rw [Set.mem_ofPred] at hx
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
  have hsingle : ⌊(x i : ℝ) ^ θ⌋₊ ≤ ∑ j : Fin s, ⌊(x j : ℝ) ^ θ⌋₊ :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le ⌊(x j : ℝ) ^ θ⌋₊) (Finset.mem_univ i)
  have hlt_N1 : (x i : ℝ) ^ θ < (N : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ (hsingle.trans_eq hx.2))
  have hs1 : 1 ≤ s := Fin.pos i
  have hcast : (N : ℝ) + 1 ≤ ((N + s : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ N + s)
  exact ⟨hx.1 i, nat_le_floor_succ_of_rpow_lt (hx.1 i) hθ (lt_of_lt_of_le hlt_N1 hcast)⟩

/-- For `0 < θ`, the solution set of `floorWaringCount` is finite. -/
theorem finite_floorWaringSet {s : ℕ} {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i : Fin s, ⌊(x i : ℝ) ^ θ⌋₊ = N}.Finite :=
  ((Fintype.piFinset fun _ : Fin s ↦
    Finset.Icc 1 (⌊((N + s : ℕ) : ℝ) ^ θ⁻¹⌋₊ + 1)).finite_toSet).subset
    (floorWaringSet_subset_piFinset hθ N)

/-- Finite-box cardinality formula for `Papers.«arxiv-2608.18356».floorWaringCount` when `0 < θ`. -/
theorem floorWaringCount_eq_card_filter {s : ℕ} {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    floorWaringCount s θ N =
      ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 (⌊((N + s : ℕ) : ℝ) ^ θ⁻¹⌋₊ + 1)).filter
        fun x ↦ ∑ i : Fin s, ⌊(x i : ℝ) ^ θ⌋₊ = N).card :=
  ncard_filter_of_subset_box _ _ (floorWaringSet_subset_piFinset hθ N)

theorem floorWaringCount_zero_of_pos {s : ℕ} (hs : 1 ≤ s) {θ : ℝ} (hθ : 0 ≤ θ) :
    floorWaringCount s θ 0 = 0 := by
  let i₀ : Fin s := ⟨0, hs⟩
  have hemp : {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i : Fin s, ⌊(x i : ℝ) ^ θ⌋₊ = 0} = ∅ := by
    ext x; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hsum
    have hfl : 1 ≤ ⌊(x i₀ : ℝ) ^ θ⌋₊ := Nat.le_floor (by
      simpa using Real.one_le_rpow (by exact_mod_cast hx i₀) hθ)
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le ⌊(x j : ℝ) ^ θ⌋₊) (Finset.mem_univ i₀)
    omega
  rw [floorWaringCount_def, hemp, Set.ncard_empty]

/-- Concrete witness: for `1 ≤ θ`, `floorWaringCount 1 θ 1 = 1`. -/
theorem floorWaringCount_one_one {θ : ℝ} (hθ : 1 ≤ θ) : floorWaringCount 1 θ 1 = 1 := by
  have hset : {x : Fin 1 → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i : Fin 1, ⌊(x i : ℝ) ^ θ⌋₊ = 1} =
      {(fun _ ↦ 1)} := by
    ext x; simp only [Set.mem_ofPred, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    refine ⟨fun ⟨hx1, hxsum⟩ ↦ ?_, fun hx ↦ by rw [hx]; simp⟩
    by_contra hne
    have h2 : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast (by omega : 2 ≤ x 0)
    have hfl : 2 ≤ ⌊(x 0 : ℝ) ^ θ⌋₊ := Nat.le_floor (by
      simpa using (Real.rpow_le_rpow_of_exponent_le one_le_two hθ).trans
        (Real.rpow_le_rpow zero_le_two h2 (by linarith)))
    omega
  rw [floorWaringCount_def, hset, Set.ncard_singleton]

/-- Expected leading constant $2\tau \Gamma(1 + \theta^{-1})^s / \Gamma(s/\theta)$ for
$R_{s,\theta,\tau}(\Lambda)$. -/
noncomputable def expectedIneqWaringConst (s : ℕ) (θ τ : ℝ) : ℝ :=
  2 * τ * (Real.Gamma (1 + θ⁻¹)) ^ s / Real.Gamma (s / θ)

theorem expectedIneqWaringConst_def (s : ℕ) (θ τ : ℝ) :
    expectedIneqWaringConst s θ τ =
      2 * τ * (Real.Gamma (1 + θ⁻¹)) ^ s / Real.Gamma (s / θ) := rfl

/-- Positivity of `Papers.«arxiv-2608.18356».expectedIneqWaringConst` when `1 ≤ s`, `0 < θ`, and
`0 < τ`. -/
theorem expectedIneqWaringConst_pos {s : ℕ} (hs : 1 ≤ s) {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) :
    0 < expectedIneqWaringConst s θ τ := by
  rw [expectedIneqWaringConst_def]
  have hg1 := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + θ⁻¹)
  have hg2 := Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hs : (0 : ℝ) < s) hθ)
  positivity

/-- Expected leading constant $\Gamma(1 + \theta^{-1})^s / \Gamma(s/\theta)$ for
$R_{s,\theta}(N)$. -/
noncomputable def expectedFloorWaringConst (s : ℕ) (θ : ℝ) : ℝ :=
  (Real.Gamma (1 + θ⁻¹)) ^ s / Real.Gamma (s / θ)

theorem expectedFloorWaringConst_def (s : ℕ) (θ : ℝ) :
    expectedFloorWaringConst s θ = (Real.Gamma (1 + θ⁻¹)) ^ s / Real.Gamma (s / θ) := rfl

/-- Positivity of `Papers.«arxiv-2608.18356».expectedFloorWaringConst` when `1 ≤ s` and `0 < θ`. -/
theorem expectedFloorWaringConst_pos {s : ℕ} (hs : 1 ≤ s) {θ : ℝ} (hθ : 0 < θ) :
    0 < expectedFloorWaringConst s θ := by
  rw [expectedFloorWaringConst_def]
  have hg1 := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + θ⁻¹)
  have hg2 := Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hs : (0 : ℝ) < s) hθ)
  positivity

theorem expectedIneqWaringConst_eq_two_mul (s : ℕ) (θ τ : ℝ) :
    expectedIneqWaringConst s θ τ = 2 * τ * expectedFloorWaringConst s θ := by
  rw [expectedIneqWaringConst_def, expectedFloorWaringConst_def, mul_div_assoc]

/-- Asymptotic formula predicate for the real-exponent Waring inequality: for every `τ > 0`,
`R_{s,θ,τ}(Λ) / Λ ^ (s / θ - 1) → expectedIneqWaringConst s θ τ` as `Λ → ∞`. -/
def HasIneqWaringAsymptotic (s : ℕ) (θ : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → Filter.Tendsto
    (fun Λ : ℝ ↦ (ineqWaringCount s θ τ Λ : ℝ) / Λ ^ ((s : ℝ) / θ - 1))
    Filter.atTop (nhds (expectedIneqWaringConst s θ τ))

theorem hasIneqWaringAsymptotic_def (s : ℕ) (θ : ℝ) :
    HasIneqWaringAsymptotic s θ ↔ ∀ τ : ℝ, 0 < τ → Filter.Tendsto
      (fun Λ : ℝ ↦ (ineqWaringCount s θ τ Λ : ℝ) / Λ ^ ((s : ℝ) / θ - 1))
      Filter.atTop (nhds (expectedIneqWaringConst s θ τ)) := Iff.rfl

/-- Asymptotic formula predicate for the floored real-exponent Waring equation:
`R_{s,θ}(N) / N ^ (s / θ - 1) → expectedFloorWaringConst s θ` as `N → ∞`. -/
def HasFloorWaringAsymptotic (s : ℕ) (θ : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ (floorWaringCount s θ N : ℝ) / (N : ℝ) ^ ((s : ℝ) / θ - 1))
    Filter.atTop (nhds (expectedFloorWaringConst s θ))

theorem hasFloorWaringAsymptotic_def (s : ℕ) (θ : ℝ) :
    HasFloorWaringAsymptotic s θ ↔ Filter.Tendsto
      (fun N : ℕ ↦ (floorWaringCount s θ N : ℝ) / (N : ℝ) ^ ((s : ℝ) / θ - 1))
      Filter.atTop (nhds (expectedFloorWaringConst s θ)) := Iff.rfl

/-- Minimum threshold $\widetilde{G}_0(\theta)$ of variables `s₀` from which
`HasIneqWaringAsymptotic s θ` holds for all `s ≥ s₀`. -/
noncomputable def minVarsIneqWaring (θ : ℝ) : ℕ :=
  sInf {s₀ : ℕ | ∀ s : ℕ, s₀ ≤ s → HasIneqWaringAsymptotic s θ}

theorem minVarsIneqWaring_def (θ : ℝ) :
    minVarsIneqWaring θ = sInf {s₀ : ℕ | ∀ s : ℕ, s₀ ≤ s → HasIneqWaringAsymptotic s θ} := rfl

/-- Upper bound `(minVarsIneqWaring θ : ℝ) ≤ B` from a genuine witness `s₀` satisfying
`(s₀ : ℝ) ≤ B` and `∀ s ≥ s₀, HasIneqWaringAsymptotic s θ`. -/
theorem minVarsIneqWaring_le_of_forall {θ B : ℝ}
    (h : ∃ s₀ : ℕ, (s₀ : ℝ) ≤ B ∧ ∀ s : ℕ, s₀ ≤ s → HasIneqWaringAsymptotic s θ) :
    (minVarsIneqWaring θ : ℝ) ≤ B := by
  rcases h with ⟨s₀, hs₀B, hs₀⟩; exact (Nat.cast_le.mpr (Nat.sInf_le hs₀)).trans hs₀B

/-- Minimum threshold $\widetilde{G}_1(\theta)$ of variables `s₀` from which
`HasFloorWaringAsymptotic s θ` holds for all `s ≥ s₀`. -/
noncomputable def minVarsFloorWaring (θ : ℝ) : ℕ :=
  sInf {s₀ : ℕ | ∀ s : ℕ, s₀ ≤ s → HasFloorWaringAsymptotic s θ}

theorem minVarsFloorWaring_def (θ : ℝ) :
    minVarsFloorWaring θ = sInf {s₀ : ℕ | ∀ s : ℕ, s₀ ≤ s → HasFloorWaringAsymptotic s θ} := rfl

/-- Upper bound `(minVarsFloorWaring θ : ℝ) ≤ B` from a genuine witness `s₀` satisfying
`(s₀ : ℝ) ≤ B` and `∀ s ≥ s₀, HasFloorWaringAsymptotic s θ`. -/
theorem minVarsFloorWaring_le_of_forall {θ B : ℝ}
    (h : ∃ s₀ : ℕ, (s₀ : ℝ) ≤ B ∧ ∀ s : ℕ, s₀ ≤ s → HasFloorWaringAsymptotic s θ) :
    (minVarsFloorWaring θ : ℝ) ≤ B := by
  rcases h with ⟨s₀, hs₀B, hs₀⟩; exact (Nat.cast_le.mpr (Nat.sInf_le hs₀)).trans hs₀B

end Papers.arxiv_2608_18356
