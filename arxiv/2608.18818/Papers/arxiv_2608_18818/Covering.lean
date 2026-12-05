module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.LaurentInf
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.NumberTheory.AddCharacter.Trace
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Function-Field Lonely Runner Model, Partial-Circulant Kernels, and Exact Fourier Support

Over a finite field $F$ of cardinality $q$, let $K_\infty = F((T^{-1}))$ (`LaurentSeries F`) and
$\mathbb{T} = T^{-1} F\llbracket T^{-1} \rrbracket$. This module develops the covering model and
exact Fourier support theory for the function-field Lonely Runner problem under standard Lean
axioms:

1. **Torus, polynomial distance, loneliness, and covering minimum**: `polyToLaurent`, `torus`,
   `polyDist`, `minPolyDist`, `loneliness` (with attainment via value discreteness),
   `projectiveThreshold`, `standardMonicFamily`, `coveringMinCard`, `minCoveringSize`, and
   `familyRank`.
2. **Coefficient pairing, partial-circulant kernels, covering equivalence, and moments**:
   `coeffPairing`, `coeffPairingEquiv`, `perpSubspace`, `circulantBlock`, `circulantKernel`,
   `loneliness_ge_iff_biUnion_circulantKernel_ne_univ`,
   `loneliness_lt_iff_biUnion_circulantKernel_eq_univ`, `coveringMult`, `expect_coveringMult`,
   `card_gt_pow_of_covering`, `probability_density_test`, `coveringMinCard_bounds`,
   `minCoveringSize_bounds`, and `expect_coveringMult_pow`.
3. **Canonical additive character and Fourier quantization**: `canonicalAddChar`, `coeffFourier`,
   `coeffFourier_indicator_circulantKernel`, `coeffFourier_coveringMult`, and
   `coveringMultFourierReal`.

## Main declarations

- `Papers.arxiv_2608_18818.polyToLaurent`, `Papers.arxiv_2608_18818.torus`,
  `Papers.arxiv_2608_18818.polyDist`, `Papers.arxiv_2608_18818.minPolyDist`,
  `Papers.arxiv_2608_18818.loneliness`, `Papers.arxiv_2608_18818.isGreatest_loneliness`,
  `Papers.arxiv_2608_18818.projectiveThreshold`, `Papers.arxiv_2608_18818.standardMonicFamily`,
  `Papers.arxiv_2608_18818.coveringMinCard`, `Papers.arxiv_2608_18818.minCoveringSize`,
  `Papers.arxiv_2608_18818.familyRank`, `Papers.arxiv_2608_18818.card_degreeLT`,
  `Papers.arxiv_2608_18818.finrank_degreeLT`
- `Papers.arxiv_2608_18818.coeffPairing`, `Papers.arxiv_2608_18818.coeffPairingEquiv`,
  `Papers.arxiv_2608_18818.perpSubspace`, `Papers.arxiv_2608_18818.circulantBlock`,
  `Papers.arxiv_2608_18818.circulantKernel`,
  `Papers.arxiv_2608_18818.loneliness_lt_iff_biUnion_circulantKernel_eq_univ`,
  `Papers.arxiv_2608_18818.coveringMult`, `Papers.arxiv_2608_18818.coveringMinCard_bounds`,
  `Papers.arxiv_2608_18818.minCoveringSize_bounds`,
  `Papers.arxiv_2608_18818.expect_coveringMult_pow`
- `Papers.arxiv_2608_18818.canonicalAddChar`, `Papers.arxiv_2608_18818.coeffFourier`,
  `Papers.arxiv_2608_18818.coeffFourier_indicator_circulantKernel`,
  `Papers.arxiv_2608_18818.coeffFourier_coveringMult`,
  `Papers.arxiv_2608_18818.coveringMultFourierReal`

## Source correspondence

In `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`:

- Section 1.2:
  `polyToLaurent`, `torus`, `polyDist`, `minPolyDist`, `loneliness`, `projectiveThreshold`,
  `coveringMinCard`, `minCoveringSize`, `familyRank`.
- Section 2.1:
  `coeffPairing`, `perpSubspace`, `circulantBlock`, `circulantKernel`, `finrank_circulantBlock`,
  `finrank_circulantKernel`, `card_circulantKernel`, `mem_circulantKernel_iff`,
  `loneliness_ge_iff_biUnion_circulantKernel_ne_univ`,
  `loneliness_lt_iff_biUnion_circulantKernel_eq_univ`, `standardMonicFamily`,
  `coveringMinCard_bounds`, `minCoveringSize_bounds`.
- Section 2.2 and Section 7.4:
  `coveringMult`, `expect_coveringMult`, `card_gt_pow_of_covering`, `probability_density_test`,
  `expect_coveringMult_pow`.
- Section 2.3:
  `canonicalAddChar`, `coeffFourier`, `coeffFourier_indicator_circulantKernel`,
  `coeffFourier_coveringMult`, `coveringMultFourierReal`, `setOf_coveringMultFourierReal_ne_zero`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_18818

/-! ### Section 1.2: Function-field torus, polynomial distance, and loneliness -/

section PolyAndTorus

variable (F : Type*) [Field F]

/-- Canonical $F$-algebra embedding $F[T] \hookrightarrow F((T^{-1}))$ at infinity. -/
noncomputable def polyToLaurent : F[X] →ₐ[F] LaurentSeries F :=
  (RatFunc.toLaurentInf F).comp (IsScalarTower.toAlgHom F F[X] (RatFunc F))
lemma polyToLaurent_def :
    polyToLaurent F =
      (RatFunc.toLaurentInf F).comp (IsScalarTower.toAlgHom F F[X] (RatFunc F)) := by rfl
theorem polyToLaurent_apply_eq (p : F[X]) :
    polyToLaurent F p = RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) p) := by rfl
@[simp, grind =] theorem coeff_polyToLaurent (p : F[X]) (n : ℤ) :
    (polyToLaurent F p).coeff n = if n ≤ 0 then p.coeff (-n).toNat else 0 := by
  exact RatFunc.coeff_toLaurentInf_poly F p n
/-- Injectivity of `polyToLaurent`. -/
theorem polyToLaurent_injective : Function.Injective (polyToLaurent F) := by
  exact (RatFunc.toLaurentInf_injective F).comp (IsFractionRing.injective F[X] (RatFunc F))
@[simp, grind =] theorem polyToLaurent_C (c : F) :
    polyToLaurent F (Polynomial.C c) = HahnSeries.C c := by
  rw [polyToLaurent_apply_eq, RatFunc.algebraMap_C, RatFunc.toLaurentInf_C]
@[simp, grind =] theorem polyToLaurent_X :
    polyToLaurent F Polynomial.X = HahnSeries.single (-1 : ℤ) 1 := by
  rw [polyToLaurent_apply_eq, RatFunc.algebraMap_X, RatFunc.toLaurentInf_X]
/-- Laurent image of a monomial $c T^n$. -/
theorem polyToLaurent_monomial (n : ℕ) (c : F) :
    polyToLaurent F (Polynomial.monomial n c) = HahnSeries.single (-(n : ℤ)) c := by
  exact RatFunc.toLaurentInf_algebraMap_monomial F n c
@[simp, grind =] theorem infPolyPart_polyToLaurent (p : F[X]) :
    LaurentSeries.infPolyPart F (polyToLaurent F p) = p := by
  exact LaurentSeries.infPolyPart_toLaurentInf_poly p
@[simp, grind =] theorem infFracPart_polyToLaurent (p : F[X]) :
    LaurentSeries.infFracPart F (polyToLaurent F p) = 0 := by
  exact LaurentSeries.infFracPart_toLaurentInf_poly p
/-- Infinity norm $|p|_\infty = q^{\deg p}$ for a nonzero polynomial $p \in F[T]$. -/
theorem infNorm_polyToLaurent (q : ℝ) {p : F[X]} (hp : p ≠ 0) :
    LaurentSeries.infNorm q (polyToLaurent F p) = q ^ p.natDegree := by
  exact LaurentSeries.infNorm_toLaurentInf_poly q hp
private lemma infFracPart_C_mul (c : F) (β : LaurentSeries F) :
    LaurentSeries.infFracPart F (HahnSeries.C c * β) =
      HahnSeries.C c * LaurentSeries.infFracPart F β := by
  ext n; simp [HahnSeries.C_apply, mul_ite, mul_zero]
/-- Function-field torus $\mathbb{T} = T^{-1} F\llbracket T^{-1} \rrbracket$. -/
def torus : Set (LaurentSeries F) := {α | ∀ n ≤ 0, α.coeff n = 0}
lemma torus_def : torus F = {α | ∀ n ≤ 0, α.coeff n = 0} := by rfl
@[simp, grind =] theorem mem_torus_iff {α : LaurentSeries F} :
    α ∈ torus F ↔ ∀ n ≤ 0, α.coeff n = 0 := by rfl
/-- The zero Laurent series belongs to `torus`. -/
theorem zero_mem_torus : (0 : LaurentSeries F) ∈ torus F := by intro _ _; rfl
/-- Closure of `torus` under negation. -/
theorem neg_mem_torus {α : LaurentSeries F} (hα : α ∈ torus F) : -α ∈ torus F := by
  intro n hn; rw [HahnSeries.coeff_neg, hα n hn, neg_zero]
/-- Closure of `torus` under addition. -/
theorem add_mem_torus {α β : LaurentSeries F} (hα : α ∈ torus F) (hβ : β ∈ torus F) :
    α + β ∈ torus F := by intro n hn; rw [HahnSeries.coeff_add, hα n hn, hβ n hn, add_zero]
/-- Closure of `torus` under subtraction. -/
theorem sub_mem_torus {α β : LaurentSeries F} (hα : α ∈ torus F) (hβ : β ∈ torus F) :
    α - β ∈ torus F := by rw [sub_eq_add_neg]; exact add_mem_torus F hα (neg_mem_torus F hβ)
/-- A negatively powered monomial $c T^{-m}$ ($m \ge 1$) lies in `torus`. -/
theorem single_mem_torus {m : ℤ} (hm : 1 ≤ m) (c : F) :
    HahnSeries.single m c ∈ torus F := by intro n hn; exact HahnSeries.coeff_single_of_ne (by omega)
/-- The fractional part `LaurentSeries.infFracPart` always lies in `torus`. -/
theorem infFracPart_mem_torus (β : LaurentSeries F) :
    LaurentSeries.infFracPart F β ∈ torus F := by
  intro n hn; rw [LaurentSeries.coeff_infFracPart, ite_eq_right (by omega)]
theorem mem_torus_iff_infPolyPart_eq_zero {α : LaurentSeries F} :
    α ∈ torus F ↔ LaurentSeries.infPolyPart F α = 0 := by
  refine ⟨fun hα ↦ ?_, fun h n hn ↦ ?_⟩
  · ext j; rw [LaurentSeries.coeff_infPolyPart, Polynomial.coeff_zero]
    exact hα (-(j : ℤ)) (by omega)
  · have hj := congrArg (fun p : F[X] ↦ p.coeff (-n).toNat) h
    rwa [LaurentSeries.coeff_infPolyPart, Polynomial.coeff_zero,
      show -((-n).toNat : ℤ) = n by omega] at hj
theorem mem_torus_iff_infFracPart_eq_self {α : LaurentSeries F} :
    α ∈ torus F ↔ LaurentSeries.infFracPart F α = α := by
  refine ⟨fun hα ↦ ?_, fun h ↦ h ▸ infFracPart_mem_torus F α⟩
  ext n; rw [LaurentSeries.coeff_infFracPart]
  split_ifs with hn <;> [rfl; exact (hα n (by omega)).symm]

end PolyAndTorus

section PolyDistAndLoneliness

variable (F : Type*) [Field F] [Fintype F]

private lemma one_lt_card_real : (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card (α := F)
private lemma card_real_pos : (0 : ℝ) < (Fintype.card F : ℝ) :=
  zero_lt_one.trans (one_lt_card_real F)
/-- Distance $\|\beta\| = |\{\beta\}|_\infty$ from $\beta \in F((T^{-1}))$ to $F[T]$. -/
noncomputable def polyDist (β : LaurentSeries F) : ℝ :=
  LaurentSeries.infNorm (Fintype.card F : ℝ) (LaurentSeries.infFracPart F β)
lemma polyDist_def (β : LaurentSeries F) :
    polyDist F β = LaurentSeries.infNorm (Fintype.card F : ℝ) (LaurentSeries.infFracPart F β) := by
  rfl
/-- Nonnegativity of `polyDist`. -/
theorem polyDist_nonneg (β : LaurentSeries F) : 0 ≤ polyDist F β := by
  rw [polyDist_def]; exact LaurentSeries.infNorm_nonneg (card_real_pos F).le _
/-- Upper bound $\|\beta\| \le q^{-1}$. -/
theorem polyDist_le_inv_card (β : LaurentSeries F) :
    polyDist F β ≤ (Fintype.card F : ℝ)⁻¹ := by
  rw [polyDist_def, ← zpow_neg_one]
  exact LaurentSeries.infNorm_infFracPart_le_zpow_neg_one (one_lt_card_real F) β
/-- Strict bound $\|\beta\| < 1$. -/
theorem polyDist_lt_one (β : LaurentSeries F) : polyDist F β < 1 := by
  rw [polyDist_def]; exact LaurentSeries.infNorm_infFracPart_lt_one (one_lt_card_real F) β
@[simp, grind =] theorem polyDist_zero : polyDist F 0 = 0 := by
  rw [polyDist_def, map_zero, LaurentSeries.infNorm_zero]
@[simp, grind =] theorem polyDist_neg (β : LaurentSeries F) :
    polyDist F (-β) = polyDist F β := by
  rw [polyDist_def, map_neg, LaurentSeries.infNorm_neg, ← polyDist_def]
@[simp, grind =] theorem polyDist_polyToLaurent (p : F[X]) :
    polyDist F (polyToLaurent F p) = 0 := by
  rw [polyDist_def, infFracPart_polyToLaurent, LaurentSeries.infNorm_zero]
@[simp, grind =] theorem polyDist_infFracPart (β : LaurentSeries F) :
    polyDist F (LaurentSeries.infFracPart F β) = polyDist F β := by
  rw [polyDist_def, LaurentSeries.infFracPart_infFracPart, ← polyDist_def]
/-- On the torus $\mathbb{T}$, `polyDist` coincides with `LaurentSeries.infNorm`. -/
theorem polyDist_eq_infNorm_of_mem_torus {α : LaurentSeries F} (hα : α ∈ torus F) :
    polyDist F α = LaurentSeries.infNorm (Fintype.card F : ℝ) α := by
  rw [polyDist_def, (mem_torus_iff_infFracPart_eq_self F).mp hα]
@[simp, grind =] theorem polyDist_add_polyToLaurent (β : LaurentSeries F) (p : F[X]) :
    polyDist F (β + polyToLaurent F p) = polyDist F β := by
  rw [polyDist_def, map_add, infFracPart_polyToLaurent, add_zero, ← polyDist_def]
@[simp, grind =] theorem polyDist_sub_polyToLaurent (β : LaurentSeries F) (p : F[X]) :
    polyDist F (β - polyToLaurent F p) = polyDist F β := by
  rw [sub_eq_add_neg, ← map_neg, polyDist_add_polyToLaurent]
/-- Ultrametric triangle inequality for `polyDist`. -/
theorem polyDist_add_le_max (α β : LaurentSeries F) :
    polyDist F (α + β) ≤ max (polyDist F α) (polyDist F β) := by
  rw [polyDist_def, polyDist_def, polyDist_def, map_add]
  exact LaurentSeries.infNorm_add_le_max (one_lt_card_real F) _ _
/-- Ultrametric subtraction inequality for `polyDist`. -/
theorem polyDist_sub_le_max (α β : LaurentSeries F) :
    polyDist F (α - β) ≤ max (polyDist F α) (polyDist F β) := by
  rw [sub_eq_add_neg, ← polyDist_neg F β]; exact polyDist_add_le_max F α (-β)
/-- Ultrametric equality for `polyDist` when distances differ. -/
theorem polyDist_add_eq_max_of_ne {α β : LaurentSeries F} (h : polyDist F α ≠ polyDist F β) :
    polyDist F (α + β) = max (polyDist F α) (polyDist F β) := by
  rw [polyDist_def] at h ⊢; rw [polyDist_def] at h; rw [map_add, polyDist_def, polyDist_def]
  exact LaurentSeries.infNorm_add_eq_max_of_ne (one_lt_card_real F) h
/-- Scaling a polynomial speed by $c \in F^\times$ leaves $\|\alpha (c f)\|$ unchanged. -/
theorem polyDist_C_mul_of_ne_zero {c : F} (hc : c ≠ 0) (α : LaurentSeries F) (f : F[X]) :
    polyDist F (α * polyToLaurent F (Polynomial.C c * f)) =
      polyDist F (α * polyToLaurent F f) := by
  have hmul : α * polyToLaurent F (Polynomial.C c * f) =
      HahnSeries.C c * (α * polyToLaurent F f) := by rw [map_mul, polyToLaurent_C, mul_left_comm]
  rw [hmul, polyDist_def, infFracPart_C_mul, LaurentSeries.infNorm_mul (card_real_pos F).ne',
    LaurentSeries.infNorm_C _ hc, one_mul, ← polyDist_def]
/-- Discreteness of `polyDist`: every value lies in $\{0\} \cup \{q^{-m} : m \ge 1\}$. -/
theorem polyDist_eq_zero_or_exists_zpow (β : LaurentSeries F) :
    polyDist F β = 0 ∨
      ∃ m : ℕ, 1 ≤ m ∧ polyDist F β = (Fintype.card F : ℝ) ^ (-(m : ℤ)) := by
  rcases eq_or_ne (LaurentSeries.infFracPart F β) 0 with h0 | hne
  · left; rw [polyDist_def, h0, LaurentSeries.infNorm_zero]
  · right
    have hle := LaurentSeries.infNorm_infFracPart_le_zpow_neg_one (one_lt_card_real F) β
    rw [LaurentSeries.infNorm_le_zpow_iff (one_lt_card_real F), or_iff_right hne] at hle
    refine ⟨(-LaurentSeries.infDeg (LaurentSeries.infFracPart F β)).toNat, by omega, ?_⟩
    rw [polyDist_def, LaurentSeries.infNorm_of_ne_zero _ hne]; congr 1; omega
/-- Strict inequality $\|\beta\| < q^{-k}$ is equivalent to $\|\beta\| \le q^{-(k+1)}$. -/
theorem polyDist_lt_zpow_neg_iff_le (β : LaurentSeries F) (k : ℕ) :
    polyDist F β < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ↔
      polyDist F β ≤ (Fintype.card F : ℝ) ^ (-(k : ℤ) - 1) := by
  have hq := one_lt_card_real F
  refine ⟨fun hlt ↦ ?_, fun hle ↦ hle.trans_lt ((zpow_lt_zpow_iff_right₀ hq).mpr (by omega))⟩
  rcases polyDist_eq_zero_or_exists_zpow F β with h0 | ⟨m, _, hm⟩
  · rw [h0]; exact zpow_nonneg (card_real_pos F).le _
  · rw [hm] at hlt ⊢
    have hmk : -(m : ℤ) < -(k : ℤ) := (zpow_lt_zpow_iff_right₀ hq).mp hlt
    exact (zpow_le_zpow_iff_right₀ hq).mpr (by omega)
theorem polyDist_lt_zpow_neg_iff_infTailCoords_eq_zero (β : LaurentSeries F) (k : ℕ) :
    polyDist F β < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ↔
      LaurentSeries.infTailCoords F k β = 0 := by
  rw [polyDist_lt_zpow_neg_iff_le, polyDist_def,
    ← LaurentSeries.infTailCoords_eq_zero_iff (one_lt_card_real F) k β]
/-- Pointwise minimum polynomial distance $\min_{f \in \mathcal{F}} \|\alpha f\|$ (`1` on `∅`). -/
noncomputable def minPolyDist (cF : Finset F[X]) (α : LaurentSeries F) : ℝ :=
  if h : cF.Nonempty then cF.inf' h (fun f ↦ polyDist F (α * polyToLaurent F f)) else 1
lemma minPolyDist_def (cF : Finset F[X]) (α : LaurentSeries F) :
    minPolyDist F cF α =
      if h : cF.Nonempty then cF.inf' h (fun f ↦ polyDist F (α * polyToLaurent F f)) else 1 := by
  rfl
@[simp, grind =] theorem minPolyDist_empty (α : LaurentSeries F) :
    minPolyDist F ∅ α = 1 := by rw [minPolyDist_def, dite_eq_right Finset.not_nonempty_empty]
@[simp, grind =] theorem minPolyDist_singleton (f : F[X]) (α : LaurentSeries F) :
    minPolyDist F {f} α = polyDist F (α * polyToLaurent F f) := by
  rw [minPolyDist_def, dite_eq_left (Finset.singleton_nonempty f), Finset.inf'_singleton]
@[simp, grind =] theorem minPolyDist_zero_of_nonempty {cF : Finset F[X]} (hne : cF.Nonempty) :
    minPolyDist F cF 0 = 0 := by
  rw [minPolyDist_def, dite_eq_left hne]; simp only [zero_mul, polyDist_zero, Finset.inf'_const]
/-- Nonnegativity of `minPolyDist`. -/
theorem minPolyDist_nonneg (cF : Finset F[X]) (α : LaurentSeries F) :
    0 ≤ minPolyDist F cF α := by
  rw [minPolyDist_def]; split_ifs with h
  · exact Finset.le_inf' h _ fun f _ ↦ polyDist_nonneg F _
  · exact zero_le_one
/-- Upper bound `minPolyDist F cF α ≤ 1`. -/
theorem minPolyDist_le_one (cF : Finset F[X]) (α : LaurentSeries F) :
    minPolyDist F cF α ≤ 1 := by
  rw [minPolyDist_def]; split_ifs with h
  · obtain ⟨f, hf⟩ := h; exact (Finset.inf'_le _ hf).trans (polyDist_lt_one F _).le
  · exact le_rfl
/-- Pointwise domination of `minPolyDist` by each member of `cF`. -/
theorem minPolyDist_le_of_mem {cF : Finset F[X]} {f : F[X]} (hf : f ∈ cF)
    (α : LaurentSeries F) : minPolyDist F cF α ≤ polyDist F (α * polyToLaurent F f) := by
  rw [minPolyDist_def, dite_eq_left ⟨f, hf⟩]; exact Finset.inf'_le _ hf
theorem le_minPolyDist_iff {cF : Finset F[X]} {α : LaurentSeries F} {r : ℝ} (hr : r ≤ 1) :
    r ≤ minPolyDist F cF α ↔ ∀ f ∈ cF, r ≤ polyDist F (α * polyToLaurent F f) := by
  rw [minPolyDist_def]; split_ifs with h
  · exact Finset.le_inf'_iff h _
  · rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp [hr]
theorem minPolyDist_lt_iff {cF : Finset F[X]} {α : LaurentSeries F} {r : ℝ} (hr : r ≤ 1) :
    minPolyDist F cF α < r ↔ ∃ f ∈ cF, polyDist F (α * polyToLaurent F f) < r := by
  rw [← not_le, le_minPolyDist_iff F hr]; push Not; rfl
theorem minPolyDist_lt_zpow_neg_iff (cF : Finset F[X]) (α : LaurentSeries F) (k : ℕ) :
    minPolyDist F cF α < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ↔
      ∃ f ∈ cF, polyDist F (α * polyToLaurent F f) < (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
  exact minPolyDist_lt_iff F (zpow_le_one_of_nonpos₀ (one_lt_card_real F).le (by omega))
/-- Discreteness of `minPolyDist` for nonempty families. -/
theorem minPolyDist_eq_zero_or_exists_zpow {cF : Finset F[X]} (hne : cF.Nonempty)
    (α : LaurentSeries F) :
    minPolyDist F cF α = 0 ∨
      ∃ m : ℕ, 1 ≤ m ∧ minPolyDist F cF α = (Fintype.card F : ℝ) ^ (-(m : ℤ)) := by
  rw [minPolyDist_def, dite_eq_left hne]
  obtain ⟨f, _, hval⟩ := Finset.exists_mem_eq_inf' hne (fun f ↦ polyDist F (α * polyToLaurent F f))
  rw [hval]; exact polyDist_eq_zero_or_exists_zpow F _
/-- Loneliness $\delta(\mathcal{F}) = \sup_{\alpha \in \mathbb{T}} \min_{f \in \mathcal{F}}
\|\alpha f\|$ of a finite family $\mathcal{F} \subset F[T]$. -/
noncomputable def loneliness (cF : Finset F[X]) : ℝ :=
  sSup (minPolyDist F cF '' torus F)
lemma loneliness_def (cF : Finset F[X]) :
    loneliness F cF = sSup (minPolyDist F cF '' torus F) := by rfl
/-- Attainment of `loneliness` at a torus element via discreteness of `polyDist`. -/
theorem isGreatest_loneliness (cF : Finset F[X]) :
    IsGreatest (minPolyDist F cF '' torus F) (loneliness F cF) := by
  suffices h : ∃ x, IsGreatest (minPolyDist F cF '' torus F) x by
    obtain ⟨x, hx⟩ := h; rwa [loneliness_def, hx.csSup_eq]
  by_cases hne : cF.Nonempty
  · by_cases hex : ∃ α ∈ torus F, 0 < minPolyDist F cF α
    · let P : Set ℕ := {m : ℕ | 1 ≤ m ∧
        ∃ α ∈ torus F, minPolyDist F cF α = (Fintype.card F : ℝ) ^ (-(m : ℤ))}
      have hP : P.Nonempty := by
        obtain ⟨α, hα, hpos⟩ := hex
        rcases minPolyDist_eq_zero_or_exists_zpow F hne α with h0 | ⟨m, hm1, hm⟩
        · linarith
        · exact ⟨m, hm1, α, hα, hm⟩
      let m₀ : ℕ := sInf P
      obtain ⟨_, α₀, hα₀, hval₀⟩ : m₀ ∈ P := Nat.sInf_mem hP
      refine ⟨(Fintype.card F : ℝ) ^ (-(m₀ : ℤ)), ⟨α₀, hα₀, hval₀⟩, ?_⟩
      rintro _ ⟨α, hα, rfl⟩
      rcases minPolyDist_eq_zero_or_exists_zpow F hne α with h0 | ⟨m, hm1, hm⟩
      · rw [h0]; exact zpow_nonneg (card_real_pos F).le _
      · rw [hm]
        have hm₀m : m₀ ≤ m := Nat.sInf_le ⟨hm1, α, hα, hm⟩
        exact (zpow_le_zpow_iff_right₀ (one_lt_card_real F)).mpr (by omega)
    · push Not at hex
      refine ⟨0, ⟨0, zero_mem_torus F, minPolyDist_zero_of_nonempty F hne⟩, ?_⟩
      rintro _ ⟨α, hα, rfl⟩; exact hex α hα
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    refine ⟨1, ⟨0, zero_mem_torus F, minPolyDist_empty F 0⟩, ?_⟩
    rintro _ ⟨α, _, rfl⟩; exact (minPolyDist_empty F α).le
@[simp, grind =] theorem loneliness_empty : loneliness F ∅ = 1 := by
  exact (isGreatest_loneliness F ∅).unique ⟨⟨0, zero_mem_torus F, minPolyDist_empty F 0⟩,
    by rintro _ ⟨α, _, rfl⟩; exact (minPolyDist_empty F α).le⟩
/-- Nonnegativity of `loneliness`. -/
theorem loneliness_nonneg (cF : Finset F[X]) : 0 ≤ loneliness F cF := by
  obtain ⟨α, -, hα⟩ := (isGreatest_loneliness F cF).1; exact hα ▸ minPolyDist_nonneg F cF α
/-- Upper bound `loneliness F cF ≤ 1`. -/
theorem loneliness_le_one (cF : Finset F[X]) : loneliness F cF ≤ 1 := by
  obtain ⟨α, -, hα⟩ := (isGreatest_loneliness F cF).1; exact hα ▸ minPolyDist_le_one F cF α
/-- Bound `minPolyDist F cF α ≤ loneliness F cF` for $\alpha \in \mathbb{T}$. -/
theorem minPolyDist_le_loneliness (cF : Finset F[X]) {α : LaurentSeries F} (hα : α ∈ torus F) :
    minPolyDist F cF α ≤ loneliness F cF := by exact (isGreatest_loneliness F cF).2 ⟨α, hα, rfl⟩
theorem loneliness_le_iff {cF : Finset F[X]} {r : ℝ} :
    loneliness F cF ≤ r ↔ ∀ α ∈ torus F, minPolyDist F cF α ≤ r := by
  refine ⟨fun h α hα ↦ (minPolyDist_le_loneliness F cF hα).trans h, fun h ↦ ?_⟩
  obtain ⟨α, hα, heq⟩ := (isGreatest_loneliness F cF).1; exact heq ▸ h α hα
theorem lt_loneliness_iff {cF : Finset F[X]} {r : ℝ} :
    r < loneliness F cF ↔ ∃ α ∈ torus F, r < minPolyDist F cF α := by
  rw [← not_le, loneliness_le_iff]; push Not; rfl
theorem loneliness_lt_iff {cF : Finset F[X]} {r : ℝ} :
    loneliness F cF < r ↔ ∀ α ∈ torus F, minPolyDist F cF α < r := by
  refine ⟨fun h α hα ↦ (minPolyDist_le_loneliness F cF hα).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨α, hα, heq⟩ := (isGreatest_loneliness F cF).1; exact heq ▸ h α hα
theorem le_loneliness_iff {cF : Finset F[X]} {r : ℝ} :
    r ≤ loneliness F cF ↔ ∃ α ∈ torus F, r ≤ minPolyDist F cF α := by
  rw [← not_lt, loneliness_lt_iff]; push Not; rfl
/-- Characterization of $\delta(\mathcal{F}) < q^{-k}$ without nonemptiness assumptions. -/
theorem loneliness_lt_zpow_neg_iff (cF : Finset F[X]) (k : ℕ) :
    loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ↔
      ∀ α ∈ torus F, ∃ f ∈ cF,
        polyDist F (α * polyToLaurent F f) < (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
  rw [loneliness_lt_iff]; exact forall₂_congr fun α _ ↦ minPolyDist_lt_zpow_neg_iff F cF α k
/-- Characterization of $\delta(\mathcal{F}) \ge q^{-k}$ for $k \ge 1$. -/
theorem zpow_neg_le_loneliness_iff (cF : Finset F[X]) {k : ℕ} (hk : 1 ≤ k) :
    (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ loneliness F cF ↔
      ∃ α ∈ torus F, ∀ f ∈ cF,
        (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ polyDist F (α * polyToLaurent F f) := by
  have hr : (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (one_lt_card_real F).le (by omega)
  rw [le_loneliness_iff]
  exact exists_congr fun α ↦ and_congr_right fun _ ↦ le_minPolyDist_iff F hr
/-- Discreteness equivalence $\delta(\mathcal{F}) < q^{-k} \iff \delta(\mathcal{F}) \le
q^{-(k+1)}$. -/
theorem loneliness_lt_zpow_neg_iff_le (cF : Finset F[X]) (k : ℕ) :
    loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ↔
      loneliness F cF ≤ (Fintype.card F : ℝ) ^ (-(k : ℤ) - 1) := by
  refine ⟨fun hlt ↦ (loneliness_le_iff F).mpr fun α hα ↦ ?_,
    fun hle ↦ hle.trans_lt ((zpow_lt_zpow_iff_right₀ (one_lt_card_real F)).mpr (by omega))⟩
  obtain ⟨f, hf, hflt⟩ := (loneliness_lt_zpow_neg_iff F cF k).mp hlt α hα
  exact (minPolyDist_le_of_mem F hf α).trans ((polyDist_lt_zpow_neg_iff_le F _ k).mp hflt)
/-- Monotonicity: enlarging a polynomial family can only decrease loneliness. -/
theorem loneliness_anti {cF₁ cF₂ : Finset F[X]} (hsub : cF₁ ⊆ cF₂) :
    loneliness F cF₂ ≤ loneliness F cF₁ := by
  rw [loneliness_le_iff]; intro α hα
  refine le_trans ?_ (minPolyDist_le_loneliness F cF₁ hα)
  by_cases hne : cF₁.Nonempty
  · rw [minPolyDist_def, dite_eq_left (hne.mono hsub), minPolyDist_def, dite_eq_left hne]
    exact Finset.le_inf' hne _ fun f hf ↦ Finset.inf'_le _ (hsub hf)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    rw [minPolyDist_empty]; exact minPolyDist_le_one F cF₂ α

end PolyDistAndLoneliness

section MonicAndProjective

/-- Normalization of a polynomial $f \in F[T]$ to $f.\mathrm{leadingCoeff}^{-1} f$. -/
noncomputable def toMonic {F : Type*} [Field F] (f : F[X]) : F[X] :=
  Polynomial.C f.leadingCoeff⁻¹ * f
lemma toMonic_def {F : Type*} [Field F] (f : F[X]) :
    toMonic f = Polynomial.C f.leadingCoeff⁻¹ * f := by rfl
/-- `toMonic f` is monic whenever $f \neq 0$. -/
theorem monic_toMonic {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) : (toMonic f).Monic := by
  rw [Polynomial.Monic.def, toMonic_def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf)]
@[simp, grind =] theorem natDegree_toMonic {F : Type*} [Field F] (f : F[X]) :
    (toMonic f).natDegree = f.natDegree := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [toMonic_def]
  · exact Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf))
/-- `toMonic f` is nonzero whenever $f \neq 0$. -/
theorem toMonic_ne_zero {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) : toMonic f ≠ 0 :=
  (monic_toMonic hf).ne_zero
/-- `toMonic` fixes monic polynomials. -/
theorem toMonic_of_monic {F : Type*} [Field F] {f : F[X]} (hf : f.Monic) : toMonic f = f := by
  rw [toMonic_def, hf.leadingCoeff, inv_one, Polynomial.C_1, one_mul]
/-- Monic normalization of a finite family $\mathcal{F} \subset F[T]$. -/
noncomputable def monicFamily (F : Type*) [Field F] (cF : Finset F[X]) : Finset F[X] := by
  classical exact cF.image toMonic
theorem mem_monicFamily_iff {F : Type*} [Field F] {cF : Finset F[X]} {g : F[X]} :
    g ∈ monicFamily F cF ↔ ∃ f ∈ cF, toMonic f = g := by classical exact Finset.mem_image
/-- Cardinality bound $|\mathrm{monicFamily}(\mathcal{F})| \le |\mathcal{F}|$. -/
theorem card_monicFamily_le {F : Type*} [Field F] (cF : Finset F[X]) :
    (monicFamily F cF).card ≤ cF.card := by classical exact Finset.card_image_le
/-- Replacing every nonzero speed $f \in \mathcal{F}$ by `toMonic f` preserves loneliness. -/
theorem loneliness_monicFamily (F : Type*) [Field F] [Fintype F] {cF : Finset F[X]}
    (hne : ∀ f ∈ cF, f ≠ 0) : loneliness F (monicFamily F cF) = loneliness F cF := by
  classical
  have hpt : ∀ α, minPolyDist F (cF.image toMonic) α = minPolyDist F cF α := fun α ↦ by
    by_cases hc : cF.Nonempty
    · rw [minPolyDist_def, dite_eq_left (hc.image toMonic), minPolyDist_def, dite_eq_left hc,
        Finset.inf'_image]
      exact Finset.inf'_congr hc rfl fun f hf ↦ polyDist_C_mul_of_ne_zero F
        (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hne f hf))) α f
    · rw [Finset.not_nonempty_iff_eq_empty] at hc; subst hc; simp
  unfold monicFamily; simp only [loneliness_def, funext hpt]
/-- Monic normalization invariance for `Finset.image toMonic`. -/
theorem loneliness_image_toMonic (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) :
    loneliness F (cF.image toMonic) = loneliness F cF := by
  have heq : cF.image toMonic = monicFamily F cF := by ext g; simp [mem_monicFamily_iff]
  rw [heq, loneliness_monicFamily F hne]
/-- Projective threshold $Q_k(q) = \sum_{i=0}^k q^i$. -/
def projectiveThreshold (k q : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), q ^ i
lemma projectiveThreshold_def (k q : ℕ) :
    projectiveThreshold k q = ∑ i ∈ Finset.range (k + 1), q ^ i := by rfl
@[simp, grind =] theorem projectiveThreshold_zero (q : ℕ) :
    projectiveThreshold 0 q = 1 := by simp [projectiveThreshold_def]
/-- Recurrence $Q_{k+1}(q) = Q_k(q) + q^{k+1}$. -/
theorem projectiveThreshold_succ (k q : ℕ) :
    projectiveThreshold (k + 1) q = projectiveThreshold k q + q ^ (k + 1) := by
  exact Finset.sum_range_succ _ (k + 1)
/-- Positivity $Q_k(q) > 0$. -/
theorem projectiveThreshold_pos (k q : ℕ) : 0 < projectiveThreshold k q := by
  induction k with
  | zero => simp
  | succ k ih => rw [projectiveThreshold_succ]; omega
/-- Geometric-sum identity $(q - 1) Q_k(q) = q^{k+1} - 1$ for $q \ge 1$. -/
theorem mul_projectiveThreshold_eq (k : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (q - 1) * projectiveThreshold k q = q ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [projectiveThreshold_succ, mul_add, ih]
    zify [hq, Nat.one_le_pow (k + 1) q hq, Nat.one_le_pow (k + 2) q hq]; ring
/-- Real division formula $Q_k(q) = (q^{k+1} - 1) / (q - 1)$ for $q \ge 2$. -/
theorem projectiveThreshold_cast_real (k : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    (projectiveThreshold k q : ℝ) = ((q : ℝ) ^ (k + 1) - 1) / ((q : ℝ) - 1) := by
  have hq1 : 1 ≤ q := by omega
  have hsub : ((q : ℝ) - 1) ≠ 0 := by have : (2 : ℝ) ≤ q := mod_cast hq; linarith
  rw [eq_div_iff hsub, mul_comm]
  have hcast : (((q - 1) * projectiveThreshold k q : ℕ) : ℝ) = ((q ^ (k + 1) - 1 : ℕ) : ℝ) :=
    mod_cast mul_projectiveThreshold_eq k hq1
  simpa [Nat.cast_sub hq1, Nat.cast_sub (Nat.one_le_pow (k + 1) q hq1)] using hcast
/-- Shift identity $Q_{k+1}(q) - 1 = q Q_k(q)$. -/
theorem projectiveThreshold_sub_one (k q : ℕ) :
    projectiveThreshold (k + 1) q - 1 = q * projectiveThreshold k q := by
  have hsplit : projectiveThreshold (k + 1) q = 1 + q * projectiveThreshold k q := by
    rw [projectiveThreshold_def, Finset.sum_range_succ', pow_zero, add_comm,
      projectiveThreshold_def, Finset.mul_sum]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ pow_succ' q i)
  omega
/-- `Fintype` instance on `Polynomial.degreeLT R n` via `Polynomial.degreeLTEquiv`. -/
noncomputable scoped instance instFintypeDegreeLT {R : Type*} [Semiring R] [Fintype R] (n : ℕ) :
    Fintype (Polynomial.degreeLT R n) :=
  Fintype.ofEquiv (Fin n → R) (Polynomial.degreeLTEquiv R n).symm.toEquiv
/-- Cardinality $|R[T]_{< n}| = |R|^n$. -/
theorem card_degreeLT (R : Type*) [Semiring R] [Fintype R] (n : ℕ) :
    Fintype.card (Polynomial.degreeLT R n) = Fintype.card R ^ n := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv R n).toEquiv, Fintype.card_fun, Fintype.card_fin]
/-- Dimension $\dim_F F[T]_{< n} = n$. -/
theorem finrank_degreeLT (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (Polynomial.degreeLT F n) = n := by
  rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F n), Fintype.card_fin]
private noncomputable def monicOfDegree (F : Type*) [Field F] [Fintype F] (i : ℕ) : Finset F[X] :=
  Finset.univ.map (((Polynomial.monicEquivDegreeLT (R := F) i).symm.toEmbedding).trans
    (Function.Embedding.subtype _))
private lemma mem_monicOfDegree_iff {F : Type*} [Field F] [Fintype F] {i : ℕ} {p : F[X]} :
    p ∈ monicOfDegree F i ↔ p.Monic ∧ p.natDegree = i := by
  simp only [monicOfDegree, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ ((Polynomial.monicEquivDegreeLT (R := F) i).symm g).2,
    fun hp ↦ ⟨Polynomial.monicEquivDegreeLT (R := F) i ⟨p, hp⟩,
      congrArg Subtype.val ((Polynomial.monicEquivDegreeLT (R := F) i).symm_apply_apply ⟨p, hp⟩)⟩⟩
private lemma pairwiseDisjoint_monicOfDegree (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint (monicOfDegree F) := by
  intro i _ j _ hij; change Disjoint (monicOfDegree F i) (monicOfDegree F j)
  rw [Finset.disjoint_left]; intro p hpi hpj
  exact hij (((mem_monicOfDegree_iff.mp hpi).2).symm.trans (mem_monicOfDegree_iff.mp hpj).2)
/-- Standard family of all monic polynomials in $F[T]$ of degree at most $k$. -/
noncomputable def standardMonicFamily (F : Type*) [Field F] [Fintype F] (k : ℕ) : Finset F[X] :=
  (Finset.range (k + 1)).disjiUnion (monicOfDegree F) (pairwiseDisjoint_monicOfDegree F k)
@[simp, grind =] theorem mem_standardMonicFamily_iff {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {p : F[X]} : p ∈ standardMonicFamily F k ↔ p.Monic ∧ p.natDegree ≤ k := by
  rw [standardMonicFamily, Finset.mem_disjiUnion]
  refine ⟨fun ⟨i, hi, hp⟩ ↦ ?_, fun ⟨hm, hd⟩ ↦ ⟨p.natDegree,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hd), mem_monicOfDegree_iff.mpr ⟨hm, rfl⟩⟩⟩
  obtain ⟨hm, hd⟩ := mem_monicOfDegree_iff.mp hp
  exact ⟨hm, hd.trans_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩
@[simp, grind =] theorem card_standardMonicFamily (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    (standardMonicFamily F k).card = projectiveThreshold k (Fintype.card F) := by
  rw [standardMonicFamily, Finset.card_disjiUnion, projectiveThreshold_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [monicOfDegree, Finset.card_map, Finset.card_univ, card_degreeLT]
/-- The standard monic family of degree $\le k$ has loneliness at most $q^{-(k+1)}$. -/
theorem loneliness_standardMonicFamily_le (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    loneliness F (standardMonicFamily F k) ≤ (Fintype.card F : ℝ) ^ (-(k : ℤ) - 1) := by
  rw [← loneliness_lt_zpow_neg_iff_le, loneliness_lt_zpow_neg_iff]
  intro α _
  let L : Polynomial.degreeLT F (k + 1) →ₗ[F] (Fin k → F) :=
    { toFun := fun g ↦ LaurentSeries.infTailCoords F k (α * polyToLaurent F g.1)
      map_add' := fun g₁ g₂ ↦ by rw [Submodule.coe_add, map_add, mul_add, map_add]
      map_smul' := fun c g ↦ by
        ext i
        rw [LaurentSeries.infTailCoords_apply, Pi.smul_apply, LaurentSeries.infTailCoords_apply,
          SetLike.val_smul, Polynomial.smul_eq_C_mul, map_mul, polyToLaurent_C, mul_left_comm α,
          smul_eq_mul, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, RingHom.id_apply] }
  have hnotinj : ¬ Function.Injective L := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_degreeLT, Module.finrank_fin_fun] at hle; omega
  unfold Function.Injective at hnotinj; push Not at hnotinj
  obtain ⟨g₁, g₂, hLeq, hne⟩ := hnotinj
  let g := g₁ - g₂
  have hg1 : g.1 ≠ 0 := fun h ↦ sub_ne_zero.mpr hne (Subtype.ext h)
  have hLg : L g = 0 := by rw [map_sub, hLeq, sub_self]
  have hgdeg : g.1.natDegree ≤ k := Nat.lt_succ_iff.mp
    ((Polynomial.natDegree_lt_iff_degree_lt hg1).mpr (Polynomial.mem_degreeLT.mp g.2))
  refine ⟨toMonic g.1, mem_standardMonicFamily_iff.mpr
    ⟨monic_toMonic hg1, (natDegree_toMonic g.1).trans_le hgdeg⟩, ?_⟩
  rw [toMonic_def, polyDist_C_mul_of_ne_zero F
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg1)),
    polyDist_lt_zpow_neg_iff_infTailCoords_eq_zero]
  exact hLg
/-- Minimum cardinality $C_k(F)$ of a family of nonzero polynomials with $\delta(\mathcal{F}) <
q^{-k}$. -/
noncomputable def coveringMinCard (F : Type*) [Field F] [Fintype F] (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ cF : Finset F[X],
    (∀ f ∈ cF, f ≠ 0) ∧ loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ∧ cF.card = n}
lemma coveringMinCard_def (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    coveringMinCard F k = sInf {n : ℕ | ∃ cF : Finset F[X],
      (∀ f ∈ cF, f ≠ 0) ∧ loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ∧ cF.card = n} := by
  rfl
private lemma coveringSet_nonempty (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    {n : ℕ | ∃ cF : Finset F[X], (∀ f ∈ cF, f ≠ 0) ∧
      loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ∧ cF.card = n}.Nonempty :=
  ⟨(standardMonicFamily F k).card, standardMonicFamily F k,
    fun _ hf ↦ ((mem_standardMonicFamily_iff.mp hf).1).ne_zero,
    (loneliness_lt_zpow_neg_iff_le F _ k).mpr (loneliness_standardMonicFamily_le F k), rfl⟩
/-- Attainment of `coveringMinCard F k` by a finite family of nonzero polynomials. -/
theorem exists_finset_loneliness_lt_and_card_eq_coveringMinCard
    (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    ∃ cF : Finset F[X], (∀ f ∈ cF, f ≠ 0) ∧
      loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ∧ cF.card = coveringMinCard F k := by
  exact Nat.sInf_mem (coveringSet_nonempty F k)
/-- Attainment of `coveringMinCard F k` by a finite family of distinct monic polynomials. -/
theorem exists_monic_finset_loneliness_lt_and_card_eq_coveringMinCard
    (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    ∃ cF : Finset F[X], (∀ f ∈ cF, f.Monic) ∧
      loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ∧ cF.card = coveringMinCard F k := by
  obtain ⟨cF, hne, hlt, hcard⟩ := exists_finset_loneliness_lt_and_card_eq_coveringMinCard F k
  have hmon : ∀ g ∈ monicFamily F cF, g.Monic := fun g hg ↦ by
    obtain ⟨f, hf, rfl⟩ := mem_monicFamily_iff.mp hg; exact monic_toMonic (hne f hf)
  have hlt' : loneliness F (monicFamily F cF) < (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
    rwa [loneliness_monicFamily F hne]
  refine ⟨monicFamily F cF, hmon, hlt', le_antisymm (hcard ▸ card_monicFamily_le cF) ?_⟩
  exact Nat.sInf_le ⟨monicFamily F cF, fun g hg ↦ (hmon g hg).ne_zero, hlt', rfl⟩
/-- Any nonzero family with $\delta(\mathcal{F}) < q^{-k}$ has size at least `coveringMinCard`. -/
theorem coveringMinCard_le_of_loneliness_lt {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ))) :
    coveringMinCard F k ≤ cF.card := by exact Nat.sInf_le ⟨cF, hne, hlt, rfl⟩
/-- Linear rank $d(\mathcal{F}) = \dim_F \mathrm{span}_F(\mathcal{F})$ of a family of polynomials.
-/
noncomputable def familyRank (F : Type*) [Field F] (cF : Finset F[X]) : ℕ :=
  Module.finrank F (Submodule.span F (cF : Set F[X]))
lemma familyRank_def (F : Type*) [Field F] (cF : Finset F[X]) :
    familyRank F cF = Module.finrank F (Submodule.span F (cF : Set F[X])) := by rfl
@[simp, grind =] theorem familyRank_empty (F : Type*) [Field F] :
    familyRank F ∅ = 0 := by simp [familyRank_def]
/-- Monotonicity of `familyRank` under inclusion. -/
theorem familyRank_mono {F : Type*} [Field F] {cF₁ cF₂ : Finset F[X]} (h : cF₁ ⊆ cF₂) :
    familyRank F cF₁ ≤ familyRank F cF₂ := by
  have _ : FiniteDimensional F (Submodule.span F (cF₂ : Set F[X])) :=
    FiniteDimensional.span_of_finite F cF₂.finite_toSet
  exact Submodule.finrank_mono (Submodule.span_mono (Finset.coe_subset.mpr h))
/-- Upper bound $d(\mathcal{F}) \le |\mathcal{F}|$. -/
theorem familyRank_le_card (F : Type*) [Field F] (cF : Finset F[X]) :
    familyRank F cF ≤ cF.card := by exact finrank_span_finset_le_card cF

end MonicAndProjective

/-! ### Section 2.1: Coefficient pairing, partial-circulant blocks & kernels, and covering -/

section PairingAndPerp

variable (F : Type*) [Field F]

/-- Symmetric nondegenerate coefficient pairing $\langle g, h \rangle = \sum_{j=0}^{M-1} g_j h_j$
on $V_M = F[T]_{< M}$. -/
noncomputable def coeffPairing (M : ℕ) :
    Polynomial.degreeLT F M →ₗ[F] Polynomial.degreeLT F M →ₗ[F] F where
  toFun g :=
    { toFun := fun h ↦ ∑ j ∈ Finset.range M, g.1.coeff j * h.1.coeff j
      map_add' := fun h₁ h₂ ↦ by
        simp only [Submodule.coe_add, Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c h ↦ by
        simp only [SetLike.val_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  map_add' g₁ g₂ := by
    ext h; simp only [Submodule.coe_add, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
  map_smul' c g := by
    ext h; simp only [SetLike.val_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
lemma coeffPairing_def (M : ℕ) (g h : Polynomial.degreeLT F M) :
    coeffPairing F M g h = ∑ j ∈ Finset.range M, g.1.coeff j * h.1.coeff j := by rfl
@[simp, grind =] theorem coeffPairing_apply (M : ℕ) (g h : Polynomial.degreeLT F M) :
    coeffPairing F M g h = ∑ j ∈ Finset.range M, g.1.coeff j * h.1.coeff j := by rfl
/-- Symmetry $\langle g, h \rangle = \langle h, g \rangle$ of `coeffPairing`. -/
theorem coeffPairing_symm (M : ℕ) (g h : Polynomial.degreeLT F M) :
    coeffPairing F M g h = coeffPairing F M h g := by simp only [coeffPairing_apply, mul_comm]
/-- Pairing with the $i$-th monomial basis element extracts the $i$-th coefficient. -/
theorem coeffPairing_basis_left {M : ℕ} (i : Fin M) (h : Polynomial.degreeLT F M) :
    coeffPairing F M (Polynomial.degreeLT.basis F M i) h = h.1.coeff i := by
  rw [coeffPairing_apply, Polynomial.degreeLT.basis_val, Finset.sum_eq_single (i : ℕ)]
  · simp
  · intro j _ hji; rw [Polynomial.coeff_X_pow, ite_eq_right hji, zero_mul]
  · intro hi; exact absurd (Finset.mem_range.mpr i.2) hi
/-- Pairing on the right with the $i$-th monomial basis element extracts the $i$-th coefficient. -/
theorem coeffPairing_basis_right {M : ℕ} (g : Polynomial.degreeLT F M) (i : Fin M) :
    coeffPairing F M g (Polynomial.degreeLT.basis F M i) = g.1.coeff i := by
  rw [coeffPairing_symm, coeffPairing_basis_left]
/-- Nondegeneracy characterization `coeffPairing F M g = 0 ↔ g = 0`. -/
@[simp] theorem coeffPairing_eq_zero_iff {M : ℕ} {g : Polynomial.degreeLT F M} :
    coeffPairing F M g = 0 ↔ g = 0 := by
  refine ⟨fun hg ↦ (Polynomial.degreeLTEquiv F M).injective ?_, fun h ↦ h ▸ map_zero _⟩
  ext i
  have hi := LinearMap.congr_fun hg (Polynomial.degreeLT.basis F M i)
  rw [LinearMap.zero_apply, coeffPairing_basis_right] at hi
  simpa [Polynomial.degreeLTEquiv] using hi
/-- Bilinear-form nondegeneracy of `coeffPairing`. -/
theorem coeffPairing_nondegenerate (M : ℕ) : (coeffPairing F M).Nondegenerate := by
  refine ⟨fun g hg ↦ (coeffPairing_eq_zero_iff F).mp (LinearMap.ext hg), fun h hh ↦ ?_⟩
  refine (coeffPairing_eq_zero_iff F).mp (LinearMap.ext fun g ↦ ?_)
  rw [coeffPairing_symm, hh g, LinearMap.zero_apply]
/-- Linear isomorphism $V_M \simeq_F V_M^*$ induced by `coeffPairing`. -/
noncomputable def coeffPairingEquiv (M : ℕ) :
    Polynomial.degreeLT F M ≃ₗ[F] Module.Dual F (Polynomial.degreeLT F M) :=
  { coeffPairing F M with
    invFun := fun φ ↦ (Polynomial.degreeLTEquiv F M).symm
      (fun i : Fin M ↦ φ (Polynomial.degreeLT.basis F M i))
    left_inv := fun g ↦ by
      change (Polynomial.degreeLTEquiv F M).symm
        (fun i : Fin M ↦ coeffPairing F M g (Polynomial.degreeLT.basis F M i)) = g
      have hfn : (fun i : Fin M ↦ coeffPairing F M g (Polynomial.degreeLT.basis F M i)) =
          Polynomial.degreeLTEquiv F M g := by ext i; exact coeffPairing_basis_right F g i
      rw [hfn, LinearEquiv.symm_apply_apply]
    right_inv := fun φ ↦ (Polynomial.degreeLT.basis F M).ext fun i ↦ by
      change coeffPairing F M _ (Polynomial.degreeLT.basis F M i) = _
      rw [coeffPairing_basis_right]
      change Polynomial.degreeLTEquiv F M ((Polynomial.degreeLTEquiv F M).symm _) i = _
      rw [LinearEquiv.apply_symm_apply] }
@[simp] theorem coeffPairingEquiv_apply {M : ℕ} (g h : Polynomial.degreeLT F M) :
    coeffPairingEquiv F M g h = coeffPairing F M g h := by rfl

variable {F}

/-- Orthogonal complement $U^\perp = \{x \in V_M \mid \forall u \in U, \langle u, x \rangle = 0\}$.
-/
noncomputable def perpSubspace {M : ℕ} (U : Submodule F (Polynomial.degreeLT F M)) :
    Submodule F (Polynomial.degreeLT F M) where
  carrier := {x | ∀ u ∈ U, coeffPairing F M u x = 0}
  add_mem' hx hy u hu := by rw [map_add, hx u hu, hy u hu, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' _ _ hx u hu := by rw [map_smul, hx u hu, smul_zero]
lemma perpSubspace_def {M : ℕ} (U : Submodule F (Polynomial.degreeLT F M)) :
    (perpSubspace U : Set (Polynomial.degreeLT F M)) =
      {x | ∀ u ∈ U, coeffPairing F M u x = 0} := by rfl
@[simp, grind =] theorem mem_perpSubspace_iff {M : ℕ} {U : Submodule F (Polynomial.degreeLT F M)}
    {x : Polynomial.degreeLT F M} :
    x ∈ perpSubspace U ↔ ∀ u ∈ U, coeffPairing F M u x = 0 := by rfl
private lemma map_coeffPairingEquiv_perpSubspace {M : ℕ}
    (U : Submodule F (Polynomial.degreeLT F M)) :
    (perpSubspace U).map (coeffPairingEquiv F M).toLinearMap = U.dualAnnihilator := by
  ext φ; simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_dualAnnihilator,
    mem_perpSubspace_iff]
  refine ⟨fun ⟨x, hx, hφ⟩ ↦ hφ ▸ fun u hu ↦ by rw [coeffPairingEquiv_apply, coeffPairing_symm,
    hx u hu], fun hφ ↦ ⟨(coeffPairingEquiv F M).symm φ, fun u hu ↦ ?_,
      (coeffPairingEquiv F M).apply_symm_apply φ⟩⟩
  rw [coeffPairing_symm, ← coeffPairingEquiv_apply, (coeffPairingEquiv F M).apply_symm_apply]
  exact hφ u hu
@[simp, grind =] theorem perpSubspace_bot {M : ℕ} :
    perpSubspace (⊥ : Submodule F (Polynomial.degreeLT F M)) = ⊤ := by ext x; simp
@[simp, grind =] theorem perpSubspace_top {M : ℕ} :
    perpSubspace (⊤ : Submodule F (Polynomial.degreeLT F M)) = ⊥ := by
  ext x; simp only [mem_perpSubspace_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  refine ⟨fun hx ↦ (coeffPairing_eq_zero_iff F).mp (LinearMap.ext fun u ↦ ?_),
    fun hx u ↦ hx ▸ map_zero _⟩
  rw [coeffPairing_symm, hx u, LinearMap.zero_apply]
/-- Antitonicity of `perpSubspace`. -/
theorem perpSubspace_antitone {M : ℕ} {U₁ U₂ : Submodule F (Polynomial.degreeLT F M)}
    (h : U₁ ≤ U₂) : perpSubspace U₂ ≤ perpSubspace U₁ := fun _ hx u hu ↦ hx u (h hu)
/-- Dimension-codimension formula $\dim_F U + \dim_F U^\perp = M$ in $V_M$. -/
theorem finrank_add_finrank_perpSubspace {M : ℕ} (U : Submodule F (Polynomial.degreeLT F M)) :
    Module.finrank F U + Module.finrank F (perpSubspace U) = M := by
  have heq : Module.finrank F (perpSubspace U) = Module.finrank F U.dualAnnihilator := by
    rw [← map_coeffPairingEquiv_perpSubspace U, LinearEquiv.finrank_map_eq]
  rw [heq, Subspace.finrank_add_finrank_dualAnnihilator_eq, finrank_degreeLT]
/-- Dimension formula $\dim_F U^\perp = M - \dim_F U$. -/
theorem finrank_perpSubspace {M : ℕ} (U : Submodule F (Polynomial.degreeLT F M)) :
    Module.finrank F (perpSubspace U) = M - Module.finrank F U := by
  have h := finrank_add_finrank_perpSubspace U; omega
/-- Double orthogonal complement identity $(U^\perp)^\perp = U$. -/
@[simp, grind =] theorem perpSubspace_perpSubspace {M : ℕ}
    (U : Submodule F (Polynomial.degreeLT F M)) : perpSubspace (perpSubspace U) = U := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (fun u hu v hv ↦ by rw [coeffPairing_symm, hv u hu]) ?_
  have h1 := finrank_add_finrank_perpSubspace U
  have h2 := finrank_add_finrank_perpSubspace (perpSubspace U); omega
/-- Orthogonal complement of a binary sum is the intersection of orthogonal complements. -/
theorem perpSubspace_sup {M : ℕ} (U₁ U₂ : Submodule F (Polynomial.degreeLT F M)) :
    perpSubspace (U₁ ⊔ U₂) = perpSubspace U₁ ⊓ perpSubspace U₂ := by
  ext x; simp only [mem_perpSubspace_iff, Submodule.mem_inf]
  refine ⟨fun hx ↦ ⟨fun u hu ↦ hx u (Submodule.mem_sup_left hu),
    fun u hu ↦ hx u (Submodule.mem_sup_right hu)⟩, fun ⟨hx₁, hx₂⟩ u hu ↦ ?_⟩
  rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  rw [map_add, LinearMap.add_apply, hx₁ u₁ hu₁, hx₂ u₂ hu₂, add_zero]
/-- Orthogonal complement of an indexed supremum is the indexed infimum of complements. -/
theorem perpSubspace_iSup {M : ℕ} {ι : Sort*}
    (U : ι → Submodule F (Polynomial.degreeLT F M)) :
    perpSubspace (⨆ i, U i) = ⨅ i, perpSubspace (U i) := by
  ext x; simp only [mem_perpSubspace_iff, Submodule.mem_iInf]
  refine ⟨fun hx i u hu ↦ hx u (Submodule.mem_iSup_of_mem i hu), fun hx u hu ↦ ?_⟩
  refine Submodule.iSup_induction U (motive := fun v ↦ coeffPairing F M v x = 0) hu
    (fun i v hv ↦ hx i v hv) (by simp) fun v₁ v₂ h₁ h₂ ↦ ?_
  rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
/-- Cardinality $|U^\perp| = q^{M - \dim_F U}$. -/
theorem card_perpSubspace [Fintype F] {M : ℕ} (U : Submodule F (Polynomial.degreeLT F M))
    [Fintype (perpSubspace U)] :
    Fintype.card (perpSubspace U) = Fintype.card F ^ (M - Module.finrank F U) := by
  rw [Module.card_eq_pow_finrank (K := F), finrank_perpSubspace]

end PairingAndPerp

section CirculantAndCovering

variable (F : Type*) [Field F]

/-- Partial-circulant block $U_f = \{g \in V_{D+k} \mid \exists a \in F[T]_{< k},\ g = f a\}$. -/
noncomputable def circulantBlock (D k : ℕ) (f : F[X]) :
    Submodule F (Polynomial.degreeLT F (D + k)) where
  carrier := {g | ∃ a ∈ Polynomial.degreeLT F k, g.1 = f * a}
  add_mem' := by
    rintro g₁ g₂ ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
    exact ⟨a₁ + a₂, Submodule.add_mem _ ha₁ ha₂, by rw [Submodule.coe_add, h₁, h₂, mul_add]⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  smul_mem' := by
    rintro c g ⟨a, ha, h⟩
    exact ⟨c • a, Submodule.smul_mem _ c ha, by rw [SetLike.val_smul, h, mul_smul_comm]⟩
lemma circulantBlock_def (D k : ℕ) (f : F[X]) :
    (circulantBlock F D k f : Set (Polynomial.degreeLT F (D + k))) =
      {g | ∃ a ∈ Polynomial.degreeLT F k, g.1 = f * a} := by rfl
@[simp, grind =] theorem mem_circulantBlock_iff {D k : ℕ} {f : F[X]}
    {g : Polynomial.degreeLT F (D + k)} :
    g ∈ circulantBlock F D k f ↔ ∃ a ∈ Polynomial.degreeLT F k, g.1 = f * a := by rfl
/-- Partial-circulant kernel $K_f = U_f^\perp \le V_{D+k}$. -/
noncomputable def circulantKernel (D k : ℕ) (f : F[X]) :
    Submodule F (Polynomial.degreeLT F (D + k)) := perpSubspace (circulantBlock F D k f)
lemma circulantKernel_def (D k : ℕ) (f : F[X]) :
    circulantKernel F D k f = perpSubspace (circulantBlock F D k f) := by rfl
@[simp, grind =] theorem perpSubspace_circulantBlock (D k : ℕ) (f : F[X]) :
    perpSubspace (circulantBlock F D k f) = circulantKernel F D k f := by rfl
@[simp, grind =] theorem perpSubspace_circulantKernel (D k : ℕ) (f : F[X]) :
    perpSubspace (circulantKernel F D k f) = circulantBlock F D k f := by
  exact perpSubspace_perpSubspace _
/-- Degree bound $f a \in F[T]_{< D+k}$ whenever $\deg f \le D$ and $a \in F[T]_{< k}$. -/
theorem mul_mem_degreeLT_of_natDegree_le {D k : ℕ} {f a : F[X]} (hdeg : f.natDegree ≤ D)
    (ha : a ∈ Polynomial.degreeLT F k) : f * a ∈ Polynomial.degreeLT F (D + k) := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rcases eq_or_ne a 0 with rfl | ha0; · simp
  rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (mul_ne_zero hf ha0),
    Nat.cast_lt, Polynomial.natDegree_mul hf ha0]
  have hak := (Polynomial.natDegree_lt_iff_degree_lt ha0).mpr (Polynomial.mem_degreeLT.mp ha)
  omega
private noncomputable def circulantMulMap {D k : ℕ} {f : F[X]} (hdeg : f.natDegree ≤ D) :
    Polynomial.degreeLT F k →ₗ[F] Polynomial.degreeLT F (D + k) where
  toFun a := ⟨f * a.1, mul_mem_degreeLT_of_natDegree_le F hdeg a.2⟩
  map_add' a₁ a₂ := Subtype.ext (mul_add f a₁.1 a₂.1)
  map_smul' c a := Subtype.ext (mul_smul_comm c f a.1)
private lemma range_circulantMulMap {D k : ℕ} {f : F[X]} (hdeg : f.natDegree ≤ D) :
    LinearMap.range (circulantMulMap F hdeg) = circulantBlock F D k f := by
  ext g; simp only [LinearMap.mem_range, mem_circulantBlock_iff, Subtype.ext_iff, circulantMulMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, a.2, ha.symm⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h.symm⟩⟩
/-- Shifted generator $T^s f \in V_{D+k}$ for $s < k$ and $\deg f \le D$. -/
noncomputable def shiftSpeed {D k : ℕ} {f : F[X]} (hdeg : f.natDegree ≤ D) (s : Fin k) :
    Polynomial.degreeLT F (D + k) :=
  ⟨f * Polynomial.X ^ (s : ℕ), mul_mem_degreeLT_of_natDegree_le F hdeg
    (Polynomial.mem_degreeLT.mpr ((Polynomial.degree_X_pow_le (s : ℕ)).trans_lt
      (Nat.cast_lt.mpr s.2)))⟩
@[simp, grind =] theorem coe_shiftSpeed {D k : ℕ} {f : F[X]} (hdeg : f.natDegree ≤ D)
    (s : Fin k) : (shiftSpeed F hdeg s : F[X]) = f * Polynomial.X ^ (s : ℕ) := by rfl
/-- When $\deg f \le D$, $U_f$ is spanned by $\{f, T f, \dots, T^{k-1} f\}$. -/
theorem circulantBlock_eq_span {D k : ℕ} {f : F[X]} (hdeg : f.natDegree ≤ D) :
    circulantBlock F D k f = Submodule.span F (Set.range (shiftSpeed F hdeg)) := by
  have hbasis : Set.range (circulantMulMap F hdeg ∘ Polynomial.degreeLT.basis F k) =
      Set.range (shiftSpeed F hdeg) := by ext g; simp [circulantMulMap, shiftSpeed]
  rw [← range_circulantMulMap F hdeg, LinearMap.range_eq_map,
    ← (Polynomial.degreeLT.basis F k).span_eq, Submodule.map_span, ← Set.range_comp, hbasis]
/-- For $f \neq 0$ with $\deg f \le D$, $\dim_F U_f = k$. -/
theorem finrank_circulantBlock {D k : ℕ} {f : F[X]} (hf : f ≠ 0) (hdeg : f.natDegree ≤ D) :
    Module.finrank F (circulantBlock F D k f) = k := by
  have hinj : Function.Injective (circulantMulMap F (k := k) hdeg) := fun a₁ a₂ h ↦
    Subtype.ext (mul_left_cancel₀ hf (congrArg Subtype.val h))
  rw [← range_circulantMulMap F hdeg, LinearMap.finrank_range_of_inj hinj, finrank_degreeLT]
/-- For $f \neq 0$ with $\deg f \le D$, $\dim_F K_f = D$. -/
theorem finrank_circulantKernel {D k : ℕ} {f : F[X]} (hf : f ≠ 0) (hdeg : f.natDegree ≤ D) :
    Module.finrank F (circulantKernel F D k f) = D := by
  rw [circulantKernel_def, finrank_perpSubspace, finrank_circulantBlock F hf hdeg]; omega
/-- For $f \neq 0$ with $\deg f \le D$, $|K_f| = q^D$. -/
theorem card_circulantKernel [Fintype F] {D k : ℕ} {f : F[X]} (hf : f ≠ 0)
    (hdeg : f.natDegree ≤ D) [Fintype (circulantKernel F D k f)] :
    Fintype.card (circulantKernel F D k f) = Fintype.card F ^ D := by
  rw [Module.card_eq_pow_finrank (K := F), finrank_circulantKernel F hf hdeg]
/-- Every scalar multiple $c f \in V_{D+k}$ lies in $U_f$ when $k \ge 1$. -/
theorem mem_circulantBlock_of_eq_C_mul {D k : ℕ} (hk : 1 ≤ k) {f : F[X]} (c : F)
    {g : Polynomial.degreeLT F (D + k)} (hg : g.1 = Polynomial.C c * f) :
    g ∈ circulantBlock F D k f := by
  refine ⟨Polynomial.C c, Polynomial.mem_degreeLT.mpr ?_, by rw [hg, mul_comm]⟩
  exact Polynomial.degree_C_le.trans_lt (WithBot.coe_pos.mpr hk)
private lemma coeffPairing_shiftSpeed {D k : ℕ} {f : F[X]} (hdeg : f.natDegree ≤ D) (s : Fin k)
    (x : Polynomial.degreeLT F (D + k)) :
    coeffPairing F (D + k) (shiftSpeed F hdeg s) x =
      ∑ i ∈ Finset.range (D + 1), f.coeff i * x.1.coeff (i + s) := by
  rw [coeffPairing_apply, coe_shiftSpeed]
  have hsum_eq : Finset.range (D + k) = Finset.range ((s : ℕ) + (D + k - s)) :=
    congrArg Finset.range (by omega)
  rw [hsum_eq, Finset.sum_range_add]
  have hleft : ∑ j ∈ Finset.range (s : ℕ), (f * Polynomial.X ^ (s : ℕ)).coeff j * x.1.coeff j =
      0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [mul_comm f, Polynomial.coeff_X_pow_mul',
      ite_eq_right (not_le.mpr (Finset.mem_range.mp hj)), zero_mul]
  rw [hleft, zero_add, ← Finset.sum_range_add_sum_Ico _ (by omega : D + 1 ≤ D + k - s)]
  have hright : ∑ i ∈ Finset.Ico (D + 1) (D + k - s),
      (f * Polynomial.X ^ (s : ℕ)).coeff ((s : ℕ) + i) * x.1.coeff ((s : ℕ) + i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hiD : D < i := by have := (Finset.mem_Ico.mp hi).1; omega
      rw [mul_comm f, Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hiD),
        zero_mul]
  rw [hright, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm f, Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, add_comm (s : ℕ) i]
/-- Partial-circulant linear equations characterizing $x \in K_f$. -/
theorem mem_circulantKernel_iff {D k : ℕ} {f : F[X]} (hdeg : f.natDegree ≤ D)
    {x : Polynomial.degreeLT F (D + k)} :
    x ∈ circulantKernel F D k f ↔
      ∀ s : Fin k, ∑ i ∈ Finset.range (D + 1), f.coeff i * x.1.coeff (i + s) = 0 := by
  rw [circulantKernel_def, circulantBlock_eq_span F hdeg, mem_perpSubspace_iff]
  refine ⟨fun hx s ↦ coeffPairing_shiftSpeed F hdeg s x ▸ hx _ (Submodule.subset_span ⟨s, rfl⟩),
    fun hx u hu ↦ Submodule.span_induction
      (fun v hv ↦ by obtain ⟨s, rfl⟩ := hv; rw [coeffPairing_shiftSpeed F hdeg s x]; exact hx s)
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero])
      (fun _ _ _ hu ↦ by rw [map_smul, LinearMap.smul_apply, hu, smul_zero]) hu⟩
private noncomputable def torusTrunc (M : ℕ) (α : LaurentSeries F) : Polynomial.degreeLT F M :=
  (Polynomial.degreeLTEquiv F M).symm (fun j : Fin M ↦ α.coeff ((j : ℤ) + 1))
private lemma coeff_torusTrunc {M : ℕ} (α : LaurentSeries F) {j : ℕ} (hj : j < M) :
    (torusTrunc F M α).1.coeff j = α.coeff ((j : ℤ) + 1) := by
  change (Polynomial.degreeLTEquiv F M (torusTrunc F M α)) ⟨j, hj⟩ = _; simp [torusTrunc]
private noncomputable def torusLift {M : ℕ} (x : Polynomial.degreeLT F M) : LaurentSeries F :=
  ∑ j : Fin M, HahnSeries.single ((j : ℤ) + 1) (x.1.coeff j)
private lemma torusLift_mem_torus {M : ℕ} (x : Polynomial.degreeLT F M) :
    torusLift F x ∈ torus F := fun n hn ↦ by
  simp only [torusLift, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun j _ ↦ HahnSeries.coeff_single_of_ne (by omega)
private lemma torusTrunc_torusLift {M : ℕ} (x : Polynomial.degreeLT F M) :
    torusTrunc F M (torusLift F x) = x := by
  apply (Polynomial.degreeLTEquiv F M).injective; ext j
  change (torusTrunc F M (torusLift F x)).1.coeff j = x.1.coeff j
  rw [coeff_torusTrunc F _ j.2]; simp only [torusLift, HahnSeries.coeff_sum]
  rw [Finset.sum_eq_single j]
  · exact HahnSeries.coeff_single_same _ _
  · intro i _ hij; exact HahnSeries.coeff_single_of_ne fun heq ↦ hij (Fin.ext (by omega))
  · intro hj; exact absurd (Finset.mem_univ j) hj
private lemma coeff_mul_polyToLaurent {D k : ℕ} (α : LaurentSeries F) {f : F[X]}
    (hdeg : f.natDegree ≤ D) (s : Fin k) :
    (α * polyToLaurent F f).coeff ((s : ℤ) + 1) =
      ∑ i ∈ Finset.range (D + 1), f.coeff i * (torusTrunc F (D + k) α).1.coeff (i + s) := by
  conv_lhs => rw [f.as_sum_range' (D + 1) (Nat.lt_succ_of_le hdeg)]
  rw [map_sum, Finset.mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have his : i + (s : ℕ) < D + k := by have := Finset.mem_range.mp hi; omega
  rw [polyToLaurent_monomial, HahnSeries.coeff_mul_single, sub_neg_eq_add, mul_comm,
    coeff_torusTrunc F α his]; congr 2; omega
private lemma polyDist_mul_lt_iff_mem_circulantKernel [Fintype F] {D k : ℕ}
    (α : LaurentSeries F) {f : F[X]} (hdeg : f.natDegree ≤ D) :
    polyDist F (α * polyToLaurent F f) < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ↔
      torusTrunc F (D + k) α ∈ circulantKernel F D k f := by
  rw [polyDist_lt_zpow_neg_iff_infTailCoords_eq_zero, funext_iff, mem_circulantKernel_iff F hdeg]
  refine forall_congr' fun s ↦ ?_
  rw [LaurentSeries.infTailCoords_apply, Pi.zero_apply, coeff_mul_polyToLaurent F α hdeg s]
/-- Covering equivalence: for a family $\mathcal{F}$ of polynomials of degree at most $D$,
$\delta(\mathcal{F}) < q^{-k}$ holds iff $\bigcup_{f \in \mathcal{F}} K_f = V_{D+k}$. -/
theorem loneliness_lt_iff_biUnion_circulantKernel_eq_univ [Fintype F] {D k : ℕ}
    {cF : Finset F[X]} (hdeg : ∀ f ∈ cF, f.natDegree ≤ D) :
    loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ↔
      (⋃ f ∈ cF, (circulantKernel F D k f : Set (Polynomial.degreeLT F (D + k)))) = Set.univ := by
  rw [loneliness_lt_zpow_neg_iff, Set.eq_univ_iff_forall]
  refine ⟨fun h x ↦ ?_, fun h α _ ↦ ?_⟩
  · obtain ⟨f, hf, hlt⟩ := h (torusLift F x) (torusLift_mem_torus F x)
    rw [polyDist_mul_lt_iff_mem_circulantKernel F _ (hdeg f hf), torusTrunc_torusLift] at hlt
    exact Set.mem_biUnion hf hlt
  · obtain ⟨f, hf, hmem⟩ := Set.mem_iUnion₂.mp (h (torusTrunc F (D + k) α))
    exact ⟨f, hf, (polyDist_mul_lt_iff_mem_circulantKernel F α (hdeg f hf)).mpr hmem⟩
/-- Contrapositive covering equivalence: for a family $\mathcal{F}$ of polynomials of degree at
most $D$, $\delta(\mathcal{F}) \ge q^{-k}$ holds iff $\bigcup_{f \in \mathcal{F}} K_f \neq
V_{D+k}$. -/
theorem loneliness_ge_iff_biUnion_circulantKernel_ne_univ [Fintype F] {D k : ℕ}
    {cF : Finset F[X]} (hdeg : ∀ f ∈ cF, f.natDegree ≤ D) :
    (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ loneliness F cF ↔
      (⋃ f ∈ cF, (circulantKernel F D k f : Set (Polynomial.degreeLT F (D + k)))) ≠ Set.univ := by
  rw [← not_lt, loneliness_lt_iff_biUnion_circulantKernel_eq_univ F hdeg]

end CirculantAndCovering

section RingIsoAndGaloisField

private lemma coveringMinCard_le_of_ringEquiv {F F' : Type*} [Field F] [Fintype F] [Field F']
    [Fintype F'] (e : F ≃+* F') (k : ℕ) : coveringMinCard F' k ≤ coveringMinCard F k := by
  obtain ⟨cF, hne, hlt, hc⟩ := exists_finset_loneliness_lt_and_card_eq_coveringMinCard F k
  rw [← hc]
  let D : ℕ := ∑ f ∈ cF, f.natDegree
  have hdeg : ∀ f ∈ cF, f.natDegree ≤ D :=
    fun f hf ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hf
  let cF' : Finset F'[X] := cF.map (Polynomial.mapEquiv e).toEquiv.toEmbedding
  have hne' : ∀ g ∈ cF', g ≠ 0 := fun g hg ↦ by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hg
    exact (map_ne_zero_iff (Polynomial.mapEquiv e) (Polynomial.mapEquiv e).injective).mpr (hne f hf)
  have hdeg' : ∀ g ∈ cF', g.natDegree ≤ D := fun g hg ↦ by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hg
    exact (Polynomial.natDegree_map_eq_of_injective e.injective f).le.trans (hdeg f hf)
  have hcov := (loneliness_lt_iff_biUnion_circulantKernel_eq_univ F hdeg).mp hlt
  have hcov' :
      (⋃ g ∈ cF', (circulantKernel F' D k g : Set (Polynomial.degreeLT F' (D + k)))) =
        Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro x'
    let x : Polynomial.degreeLT F (D + k) := ⟨x'.1.map e.symm.toRingHom,
      Polynomial.mem_degreeLT.mpr ((Polynomial.degree_map_le).trans_lt
        (Polynomial.mem_degreeLT.mp x'.2))⟩
    have hx : x ∈ ⋃ f ∈ cF, (circulantKernel F D k f : Set (Polynomial.degreeLT F (D + k))) := by
      rw [hcov]; exact Set.mem_univ x
    obtain ⟨f, hf, hmem⟩ := Set.mem_iUnion₂.mp hx
    let g : F'[X] := (Polynomial.mapEquiv e).toEquiv f
    have hg : g ∈ cF' := Finset.mem_map.mpr ⟨f, hf, rfl⟩
    refine Set.mem_biUnion hg ((mem_circulantKernel_iff F' (hdeg' g hg)).mpr fun s ↦ ?_)
    have hmap := congrArg e ((mem_circulantKernel_iff F (hdeg f hf)).mp hmem s)
    rw [map_zero, map_sum] at hmap
    exact (Finset.sum_congr rfl fun i _ ↦ by simp [g, x]).trans hmap
  simpa [cF'] using coveringMinCard_le_of_loneliness_lt hne'
    ((loneliness_lt_iff_biUnion_circulantKernel_eq_univ F' hdeg').mpr hcov')
/-- Ring-isomorphism invariance of `coveringMinCard`. -/
theorem coveringMinCard_congr {F F' : Type*} [Field F] [Fintype F] [Field F'] [Fintype F']
    (e : F ≃+* F') (k : ℕ) : coveringMinCard F k = coveringMinCard F' k :=
  le_antisymm (coveringMinCard_le_of_ringEquiv e.symm k) (coveringMinCard_le_of_ringEquiv e k)
/-- Minimum covering size $C_k(q)$ indexed by a prime power $q$ (`0` otherwise). -/
noncomputable def minCoveringSize (k q : ℕ) : ℕ :=
  if hq : IsPrimePow q then
    let p := hq.choose; let r := hq.choose_spec.choose
    have _ : Fact p.Prime := ⟨hq.choose_spec.choose_spec.1.nat_prime⟩
    let _ : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
    coveringMinCard (GaloisField p r) k
  else 0
lemma minCoveringSize_def (k q : ℕ) :
    minCoveringSize k q =
      if hq : IsPrimePow q then
        let p := hq.choose; let r := hq.choose_spec.choose
        have _ : Fact p.Prime := ⟨hq.choose_spec.choose_spec.1.nat_prime⟩
        let _ : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
        coveringMinCard (GaloisField p r) k
      else 0 := by rfl
/-- `coveringMinCard F k` coincides with `minCoveringSize k (Fintype.card F)`. -/
@[simp, grind =] theorem coveringMinCard_eq_minCoveringSize (F : Type*) [Field F] [Fintype F]
    (k : ℕ) : coveringMinCard F k = minCoveringSize k (Fintype.card F) := by
  have hq : IsPrimePow (Fintype.card F) := FiniteField.isPrimePow_card F
  rw [minCoveringSize_def, dite_eq_left hq]
  let p := hq.choose; let r := hq.choose_spec.choose
  obtain ⟨hp, hr, hpow⟩ := hq.choose_spec.choose_spec
  have _ : Fact p.Prime := ⟨hp.nat_prime⟩
  let _ : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hcard : Fintype.card F = Fintype.card (GaloisField p r) := by
    rw [Fintype.card_eq_nat_card (α := GaloisField p r), GaloisField.card p r hr.ne']
    exact hpow.symm
  exact coveringMinCard_congr (FiniteField.ringEquivOfCardEq hcard) k

end RingIsoAndGaloisField

/-! ### Section 2.2 & Section 7.4: Covering multiplicity, basic bounds, and higher moments -/

section MultiplicityAndBounds

variable (F : Type*) [Field F]

/-- Integer covering multiplicity $\Phi_{\mathbb{N}}(x) = |\{f \in \mathcal{F} : x \in K_f\}|$. -/
noncomputable def coveringMultNat (D k : ℕ) (cF : Finset F[X])
    (x : Polynomial.degreeLT F (D + k)) : ℕ := by
  classical exact (cF.filter fun f ↦ x ∈ circulantKernel F D k f).card
/-- Real covering multiplicity $\Phi(x) = \sum_{f \in \mathcal{F}} \mathbf{1}_{K_f}(x)$. -/
noncomputable def coveringMult (D k : ℕ) (cF : Finset F[X])
    (x : Polynomial.degreeLT F (D + k)) : ℝ := (coveringMultNat F D k cF x : ℝ)
lemma coveringMult_def (D k : ℕ) (cF : Finset F[X]) (x : Polynomial.degreeLT F (D + k)) :
    coveringMult F D k cF x = (coveringMultNat F D k cF x : ℝ) := by rfl
/-- Decomposition of `coveringMult` as a sum of kernel indicators. -/
theorem coveringMult_eq_sum_indicator (D k : ℕ) (cF : Finset F[X])
    (x : Polynomial.degreeLT F (D + k)) :
    coveringMult F D k cF x = ∑ f ∈ cF,
      (circulantKernel F D k f : Set (Polynomial.degreeLT F (D + k))).indicator
        (fun _ ↦ (1 : ℝ)) x := by
  classical
  rw [coveringMult_def, coveringMultNat, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hx : x ∈ circulantKernel F D k f <;> simp [Set.indicator, hx]
@[simp, grind =] theorem coveringMultNat_zero (D k : ℕ) (cF : Finset F[X]) :
    coveringMultNat F D k cF 0 = cF.card := by classical simp [coveringMultNat]
@[simp, grind =] theorem coveringMult_zero (D k : ℕ) (cF : Finset F[X]) :
    coveringMult F D k cF 0 = cF.card := by rw [coveringMult_def, coveringMultNat_zero]
/-- Nonnegativity of `coveringMult`. -/
theorem coveringMult_nonneg (D k : ℕ) (cF : Finset F[X]) (x : Polynomial.degreeLT F (D + k)) :
    0 ≤ coveringMult F D k cF x := by rw [coveringMult_def]; exact Nat.cast_nonneg _
/-- Upper bound $\Phi(x) \le |\mathcal{F}|$. -/
theorem coveringMult_le_card (D k : ℕ) (cF : Finset F[X]) (x : Polynomial.degreeLT F (D + k)) :
    coveringMult F D k cF x ≤ cF.card := by
  classical rw [coveringMult_def]; exact_mod_cast Finset.card_filter_le cF _
theorem one_le_coveringMult_iff {D k : ℕ} {cF : Finset F[X]}
    {x : Polynomial.degreeLT F (D + k)} :
    1 ≤ coveringMult F D k cF x ↔ ∃ f ∈ cF, x ∈ circulantKernel F D k f := by
  classical
  rw [coveringMult_def, Nat.one_le_cast, Nat.one_le_iff_ne_zero, coveringMultNat,
    Finset.card_ne_zero, Finset.filter_nonempty_iff]
/-- Block-incidence count $r_{\mathcal{F}}(\xi) = |\{f \in \mathcal{F} : \xi \in U_f\}|$. -/
noncomputable def blockIncidence (D k : ℕ) (cF : Finset F[X])
    (ξ : Polynomial.degreeLT F (D + k)) : ℕ := by
  classical exact (cF.filter fun f ↦ ξ ∈ circulantBlock F D k f).card
lemma blockIncidence_def (D k : ℕ) (cF : Finset F[X]) (ξ : Polynomial.degreeLT F (D + k)) :
    blockIncidence F D k cF ξ =
      by classical exact (cF.filter fun f ↦ ξ ∈ circulantBlock F D k f).card := by rfl
@[simp, grind =] theorem blockIncidence_zero (D k : ℕ) (cF : Finset F[X]) :
    blockIncidence F D k cF 0 = cF.card := by classical simp [blockIncidence]
@[simp, grind =] theorem blockIncidence_neg (D k : ℕ) (cF : Finset F[X])
    (ξ : Polynomial.degreeLT F (D + k)) :
    blockIncidence F D k cF (-ξ) = blockIncidence F D k cF ξ := by classical simp [blockIncidence]
theorem blockIncidence_pos_iff {D k : ℕ} {cF : Finset F[X]}
    {ξ : Polynomial.degreeLT F (D + k)} :
    0 < blockIncidence F D k cF ξ ↔ ∃ f ∈ cF, ξ ∈ circulantBlock F D k f := by
  classical rw [blockIncidence, Finset.card_pos, Finset.filter_nonempty_iff]
/-- Pointwise bounds $1 \le \Phi(x) \le |\mathcal{F}|$ when $\delta(\mathcal{F}) < q^{-k}$. -/
theorem coveringMult_bounds_of_loneliness_lt [Fintype F] {D k : ℕ} {cF : Finset F[X]}
    (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)))
    (x : Polynomial.degreeLT F (D + k)) :
    1 ≤ coveringMult F D k cF x ∧ coveringMult F D k cF x ≤ cF.card := by
  refine ⟨(one_le_coveringMult_iff F).mpr ?_, coveringMult_le_card F D k cF x⟩
  have hcov := (loneliness_lt_iff_biUnion_circulantKernel_eq_univ F hdeg).mp hlt
  have hx : x ∈ ⋃ f ∈ cF, (circulantKernel F D k f : Set (Polynomial.degreeLT F (D + k))) := by
    rw [hcov]; exact Set.mem_univ x
  simpa using hx
/-- Uniform expectation $\mathbb{E}_x \Phi(x) = |\mathcal{F}| q^{-k}$ for nonzero speeds of degree
$\le D$. -/
theorem expect_coveringMult [Fintype F] {D k : ℕ} {cF : Finset F[X]}
    (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D) :
    (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
        ∑ x : Polynomial.degreeLT F (D + k), coveringMult F D k cF x =
      cF.card * (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
  classical
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := (card_real_pos F).ne'
  simp_rw [coveringMult_eq_sum_indicator]; rw [Finset.sum_comm]
  have hsum : ∀ f ∈ cF, (∑ x : Polynomial.degreeLT F (D + k),
      (circulantKernel F D k f : Set (Polynomial.degreeLT F (D + k))).indicator
        (fun _ ↦ (1 : ℝ)) x) = (Fintype.card F : ℝ) ^ D := fun f hf ↦ by
    have hind : ∑ x : Polynomial.degreeLT F (D + k),
        (circulantKernel F D k f : Set (Polynomial.degreeLT F (D + k))).indicator
          (fun _ ↦ (1 : ℝ)) x =
        ((Finset.univ.filter fun x ↦ x ∈ circulantKernel F D k f).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ circulantKernel F D k f <;> simp [Set.indicator, hx]
    rw [hind, ← Fintype.card_subtype, card_circulantKernel F (k := k) (hne f hf) (hdeg f hf),
      Nat.cast_pow]
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, card_degreeLT, Nat.cast_pow,
    pow_add, zpow_neg, zpow_natCast]; field_simp
/-- Positivity of the covering excess $S = |\mathcal{F}| - q^k > 0$ for $k \ge 1$. -/
theorem card_gt_pow_of_covering [Fintype F] {D k : ℕ} (hk : 1 ≤ k) {cF : Finset F[X]}
    (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ))) :
    Fintype.card F ^ k < cF.card := by
  have h1 : ∀ x : Polynomial.degreeLT F (D + k), 1 ≤ coveringMult F D k cF x :=
    fun x ↦ (coveringMult_bounds_of_loneliness_lt F hdeg hlt x).1
  have hcard_pos : (0 : ℝ) < Fintype.card (Polynomial.degreeLT F (D + k)) := by
    rw [card_degreeLT, Nat.cast_pow]; exact pow_pos (card_real_pos F) _
  have hmean : (1 : ℝ) ≤ cF.card * (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
    rw [← expect_coveringMult F (k := k) hne hdeg, le_inv_mul_iff₀ hcard_pos, mul_one]
    simpa using Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ h1 x
  have hle_nat : Fintype.card F ^ k ≤ cF.card := by
    have hqk_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ k := pow_pos (card_real_pos F) k
    have hmul := mul_le_mul_of_nonneg_right hmean hqk_pos.le
    rw [one_mul, mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ hqk_pos.ne', mul_one] at hmul
    exact_mod_cast hmul
  refine lt_of_le_of_ne hle_nat fun heq ↦ ?_
  have hsum_eq : ∑ x : Polynomial.degreeLT F (D + k), coveringMult F D k cF x =
      ∑ _x : Polynomial.degreeLT F (D + k), (1 : ℝ) := by
    have hexp := expect_coveringMult F (k := k) hne hdeg
    rw [← heq, Nat.cast_pow, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero k (card_real_pos F).ne')] at hexp
    have hmul := congrArg ((Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ) * ·) hexp
    rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul, mul_one] at hmul
    simpa using hmul
  have h0_eq : coveringMult F D k cF 0 = 1 := by
    have hsub : ∑ x : Polynomial.degreeLT F (D + k), (coveringMult F D k cF x - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sub_nonneg.mpr (h1 x)).mp hsub
    linarith [hall 0 (Finset.mem_univ 0)]
  rw [coveringMult_zero, ← heq] at h0_eq
  have hgt1 : (1 : ℝ) < (Fintype.card F ^ k : ℕ) :=
    mod_cast Nat.one_lt_pow (by omega) (Fintype.one_lt_card (α := F))
  linarith
/-- Probability-density test: if $\delta(\mathcal{F}) < q^{-k}$ and $R \ge 0$ has mean $1$, then
$1 \le \mathbb{E}_x \Phi(x) R(x)$. -/
theorem probability_density_test [Fintype F] {D k : ℕ} {cF : Finset F[X]}
    (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)))
    {R : Polynomial.degreeLT F (D + k) → ℝ} (hR_nonneg : ∀ x, 0 ≤ R x)
    (hR_mean : (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
        ∑ x : Polynomial.degreeLT F (D + k), R x = 1) :
    1 ≤ (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
        ∑ x : Polynomial.degreeLT F (D + k), coveringMult F D k cF x * R x := by
  rw [← hR_mean]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by positivity)
  exact le_mul_of_one_le_left (hR_nonneg x)
    (coveringMult_bounds_of_loneliness_lt F hdeg hlt x).1
/-- Elementary bounds $q^k + 1 \le C_k(F) \le Q_k(q)$ for every finite field $F$ and $k \ge 1$. -/
theorem coveringMinCard_bounds [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card F ^ k + 1 ≤ coveringMinCard F k ∧
      coveringMinCard F k ≤ projectiveThreshold k (Fintype.card F) := by
  constructor
  · obtain ⟨cF, hne, hlt, hcard⟩ := exists_finset_loneliness_lt_and_card_eq_coveringMinCard F k
    rw [← hcard]; let D : ℕ := ∑ f ∈ cF, f.natDegree
    exact card_gt_pow_of_covering F (D := D) hk hne
      (fun f hf ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hf) hlt
  · rw [← card_standardMonicFamily F k]
    exact coveringMinCard_le_of_loneliness_lt
      (fun _ hf ↦ ((mem_standardMonicFamily_iff.mp hf).1).ne_zero)
      ((loneliness_lt_zpow_neg_iff_le F _ k).mpr (loneliness_standardMonicFamily_le F k))
/-- Elementary bounds $q^k + 1 \le C_k(q) \le Q_k(q)$ for every prime power $q$ and $k \ge 1$. -/
theorem minCoveringSize_bounds {k q : ℕ} (hk : 1 ≤ k) (hq : IsPrimePow q) :
    q ^ k + 1 ≤ minCoveringSize k q ∧ minCoveringSize k q ≤ projectiveThreshold k q := by
  let p := hq.choose; let r := hq.choose_spec.choose
  obtain ⟨hp, hr, hpow⟩ := hq.choose_spec.choose_spec
  have _ : Fact p.Prime := ⟨hp.nat_prime⟩
  let _ : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hcard : Fintype.card (GaloisField p r) = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p r hr.ne', hpow]
  rw [← hcard, ← coveringMinCard_eq_minCoveringSize (GaloisField p r) k]
  exact coveringMinCard_bounds (GaloisField p r) hk
/-- Exact $r$-th moment identity $\mathbb{E}_x \Phi(x)^r = \sum_{f_1, \dots, f_r \in \mathcal{F}}
q^{-\dim_F(U_{f_1} + \dots + U_{f_r})}$. -/
theorem expect_coveringMult_pow [Fintype F] (D k : ℕ) (cF : Finset F[X]) (r : ℕ) :
    (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
        ∑ x : Polynomial.degreeLT F (D + k), coveringMult F D k cF x ^ r =
      ∑ f : Fin r → cF, (Fintype.card F : ℝ) ^
        (-(Module.finrank F (⨆ i : Fin r, circulantBlock F D k (f i).1 :
          Submodule F (Polynomial.degreeLT F (D + k))) : ℤ)) := by
  classical
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := (card_real_pos F).ne'
  have hpow : ∀ x : Polynomial.degreeLT F (D + k), coveringMult F D k cF x ^ r =
      ∑ f : Fin r → cF, ∏ i : Fin r,
        (circulantKernel F D k (f i).1 : Set (Polynomial.degreeLT F (D + k))).indicator
          (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    rw [coveringMult_eq_sum_indicator, ← Finset.sum_coe_sort cF, Fintype.sum_pow]
  simp_rw [hpow]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  let W : Submodule F (Polynomial.degreeLT F (D + k)) := ⨆ i : Fin r, circulantBlock F D k (f i).1
  have hle : Module.finrank F W ≤ D + k :=
    (Submodule.finrank_le W).trans_eq (finrank_degreeLT F (D + k))
  have hprod : ∀ x : Polynomial.degreeLT F (D + k),
      (∏ i : Fin r,
        (circulantKernel F D k (f i).1 : Set (Polynomial.degreeLT F (D + k))).indicator
          (fun _ ↦ (1 : ℝ)) x) = if x ∈ perpSubspace W then 1 else 0 := fun x ↦ by
    have hmem : x ∈ perpSubspace W ↔ ∀ i : Fin r, x ∈ circulantKernel F D k (f i).1 := by
      rw [perpSubspace_iSup, Submodule.mem_iInf]; rfl
    by_cases hx : x ∈ perpSubspace W
    · rw [ite_eq_left hx]; exact Finset.prod_eq_one fun i _ ↦ by simp [Set.indicator, hmem.mp hx i]
    · rw [ite_eq_right hx]; rw [hmem] at hx; push Not at hx; obtain ⟨i, hi⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator, hi])
  simp_rw [hprod]
  rw [Finset.sum_boole, ← Fintype.card_subtype, card_perpSubspace, card_degreeLT, Nat.cast_pow,
    Nat.cast_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0]
  dsimp only [W] at hle ⊢; congr 1; omega

end MultiplicityAndBounds

/-! ### Section 2.3: Canonical additive character and Fourier quantization -/

section FourierSupport

variable (F : Type*) [Field F] [Fintype F]

/-- Canonical nontrivial additive character $\psi(u) = \exp(\frac{2\pi i}{p}
\mathrm{Tr}_{F/\mathbb{F}_p}(u))$. -/
noncomputable def canonicalAddChar : AddChar F ℂ :=
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  AddChar.traceChar F (Complex.isPrimitiveRoot_exp p hp.out.ne_zero)
lemma canonicalAddChar_def :
    canonicalAddChar F =
      let p := ringChar F
      have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
      let _ : Algebra (ZMod p) F := ZMod.algebra F p
      AddChar.traceChar F (Complex.isPrimitiveRoot_exp p hp.out.ne_zero) := by rfl
theorem canonicalAddChar_apply (u : F) :
    canonicalAddChar F u =
      let p := ringChar F
      let _ : Algebra (ZMod p) F := ZMod.algebra F p
      (Complex.exp (2 * Real.pi * Complex.I / p)) ^ (Algebra.trace (ZMod p) F u).val := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  exact AddChar.traceChar_apply (Complex.isPrimitiveRoot_exp p hp.out.ne_zero) u
/-- Nontriviality $\psi \neq 1$ of `canonicalAddChar`. -/
theorem canonicalAddChar_ne_one : canonicalAddChar F ≠ 1 := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  exact AddChar.traceChar_ne_one (Complex.isPrimitiveRoot_exp p hp.out.ne_zero)
/-- Primitivity of `canonicalAddChar`. -/
theorem canonicalAddChar_isPrimitive : (canonicalAddChar F).IsPrimitive :=
  AddChar.IsPrimitive.of_ne_one (canonicalAddChar_ne_one F)
@[simp, grind =] theorem star_canonicalAddChar (u : F) :
    starRingEnd ℂ (canonicalAddChar F u) = canonicalAddChar F (-u) := by
  have hp : 0 < ringChar F := (CharP.char_is_prime F (ringChar F)).pos
  rw [AddChar.starComp_apply hp, AddChar.inv_apply]
/-- Conjugation symmetry $\psi(-u) = \overline{\psi(u)}$. -/
theorem canonicalAddChar_neg (u : F) :
    canonicalAddChar F (-u) = starRingEnd ℂ (canonicalAddChar F u) :=
  (star_canonicalAddChar F u).symm
/-- Character orthogonality $\sum_{u \in F} \psi(c u) = 0$ for $c \neq 0$. -/
theorem sum_canonicalAddChar_eq_zero {c : F} (hc : c ≠ 0) :
    ∑ u : F, canonicalAddChar F (c * u) = 0 := by
  simpa [AddChar.mulShift_apply] using
    AddChar.sum_eq_zero_of_ne_one (canonicalAddChar_isPrimitive F hc)
/-- Normalized Fourier transform $\widehat{g}(\xi) = \mathbb{E}_{x \in V_M} g(x)
\overline{\psi(\langle \xi, x \rangle)}$. -/
noncomputable def coeffFourier {M : ℕ} (g : Polynomial.degreeLT F M → ℂ)
    (ξ : Polynomial.degreeLT F M) : ℂ :=
  (Fintype.card (Polynomial.degreeLT F M) : ℂ)⁻¹ *
    ∑ x : Polynomial.degreeLT F M,
      g x * starRingEnd ℂ (canonicalAddChar F (coeffPairing F M ξ x))
lemma coeffFourier_def {M : ℕ} (g : Polynomial.degreeLT F M → ℂ)
    (ξ : Polynomial.degreeLT F M) :
    coeffFourier F g ξ = (Fintype.card (Polynomial.degreeLT F M) : ℂ)⁻¹ *
      ∑ x : Polynomial.degreeLT F M,
        g x * starRingEnd ℂ (canonicalAddChar F (coeffPairing F M ξ x)) := by rfl
@[simp, grind =] theorem coeffFourier_apply {M : ℕ} (g : Polynomial.degreeLT F M → ℂ)
    (ξ : Polynomial.degreeLT F M) :
    coeffFourier F g ξ = (Fintype.card (Polynomial.degreeLT F M) : ℂ)⁻¹ *
      ∑ x : Polynomial.degreeLT F M,
        g x * starRingEnd ℂ (canonicalAddChar F (coeffPairing F M ξ x)) := by rfl
/-- Additivity of `coeffFourier`. -/
theorem coeffFourier_add {M : ℕ} (g₁ g₂ : Polynomial.degreeLT F M → ℂ)
    (ξ : Polynomial.degreeLT F M) :
    coeffFourier F (g₁ + g₂) ξ = coeffFourier F g₁ ξ + coeffFourier F g₂ ξ := by
  simp only [coeffFourier_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
/-- Scalar linearity of `coeffFourier`. -/
theorem coeffFourier_const_mul {M : ℕ} (c : ℂ) (g : Polynomial.degreeLT F M → ℂ)
    (ξ : Polynomial.degreeLT F M) :
    coeffFourier F (fun x ↦ c * g x) ξ = c * coeffFourier F g ξ := by
  simp only [coeffFourier_apply, mul_assoc, ← Finset.mul_sum, mul_left_comm]
/-- Zero-frequency value $\widehat{g}(0) = \mathbb{E}_x g(x)$. -/
theorem coeffFourier_zero_freq {M : ℕ} (g : Polynomial.degreeLT F M → ℂ) :
    coeffFourier F g 0 =
      (Fintype.card (Polynomial.degreeLT F M) : ℂ)⁻¹ * ∑ x : Polynomial.degreeLT F M, g x := by
  simp [coeffFourier_apply]
private lemma coeffFourier_indicator_submodule {M : ℕ}
    (W : Submodule F (Polynomial.degreeLT F M)) (ξ : Polynomial.degreeLT F M) :
    coeffFourier F ((W : Set (Polynomial.degreeLT F M)).indicator (fun _ ↦ (1 : ℂ))) ξ =
      (perpSubspace W : Set (Polynomial.degreeLT F M)).indicator
        (fun _ ↦ (Fintype.card F : ℂ) ^ ((Module.finrank F W : ℤ) - (M : ℤ))) ξ := by
  classical
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := mod_cast (Fintype.card_pos (α := F)).ne'
  rw [coeffFourier_apply]
  let χ : AddChar W ℂ :=
    { toFun := fun w ↦ starRingEnd ℂ (canonicalAddChar F (coeffPairing F M ξ w.1))
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun w₁ w₂ ↦ by
        rw [Submodule.coe_add, map_add, AddChar.map_add_eq_mul, map_mul] }
  have hsum : (∑ x : Polynomial.degreeLT F M,
      (W : Set (Polynomial.degreeLT F M)).indicator (fun _ ↦ (1 : ℂ)) x *
        starRingEnd ℂ (canonicalAddChar F (coeffPairing F M ξ x))) = ∑ w : W, χ w := by
    have hfilt : (∑ x : Polynomial.degreeLT F M,
        (W : Set (Polynomial.degreeLT F M)).indicator (fun _ ↦ (1 : ℂ)) x *
          starRingEnd ℂ (canonicalAddChar F (coeffPairing F M ξ x))) =
        ∑ x ∈ Finset.univ.filter (· ∈ W),
          starRingEnd ℂ (canonicalAddChar F (coeffPairing F M ξ x)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ W <;> simp [Set.indicator, hx]
    rw [hfilt]
    exact (Finset.sum_bij (fun (w : W) _ ↦ w.1)
      (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum]
  by_cases hξ : ξ ∈ perpSubspace W
  · have hχ1 : χ = 1 := by
      ext w; change starRingEnd ℂ (canonicalAddChar F (coeffPairing F M ξ w.1)) = 1
      rw [coeffPairing_symm, hξ w.1 w.2, AddChar.map_zero_eq_one, map_one]
    rw [AddChar.sum_eq_card_of_eq_one hχ1, Set.indicator_of_mem hξ,
      Module.card_eq_pow_finrank (K := F) (V := W), card_degreeLT, Nat.cast_pow, Nat.cast_pow,
      ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0]
    congr 1; omega
  · have hχ_ne : χ ≠ 1 := by
      rw [mem_perpSubspace_iff] at hξ; push Not at hξ; obtain ⟨w₀, hw₀, hne⟩ := hξ
      have ha : coeffPairing F M ξ w₀ ≠ 0 := by rwa [coeffPairing_symm]
      obtain ⟨u, hu⟩ := AddChar.ne_one_iff.mp (canonicalAddChar_isPrimitive F ha)
      rw [AddChar.mulShift_apply] at hu
      refine AddChar.ne_one_iff.mpr ⟨⟨(-u) • w₀, W.smul_mem (-u) hw₀⟩, ?_⟩
      change starRingEnd ℂ (canonicalAddChar F (coeffPairing F M ξ ((-u) • w₀))) ≠ 1
      rw [map_smul, smul_eq_mul, star_canonicalAddChar, neg_mul_eq_neg_mul, neg_neg, mul_comm]
      exact hu
    rw [AddChar.sum_eq_zero_of_ne_one hχ_ne, mul_zero, Set.indicator_of_notMem hξ]
/-- Subspace Fourier identity $\widehat{\mathbf{1}_{K_f}}(\xi) = q^{-k} \mathbf{1}_{U_f}(\xi)$. -/
theorem coeffFourier_indicator_circulantKernel {D k : ℕ} {f : F[X]} (hf : f ≠ 0)
    (hdeg : f.natDegree ≤ D) (ξ : Polynomial.degreeLT F (D + k)) :
    coeffFourier F
        ((circulantKernel F D k f : Set (Polynomial.degreeLT F (D + k))).indicator
          (fun _ ↦ (1 : ℂ))) ξ =
      (Fintype.card F : ℂ) ^ (-(k : ℤ)) *
        (circulantBlock F D k f : Set (Polynomial.degreeLT F (D + k))).indicator
          (fun _ ↦ (1 : ℂ)) ξ := by
  rw [coeffFourier_indicator_submodule F (circulantKernel F D k f) ξ,
    perpSubspace_circulantKernel, finrank_circulantKernel F hf hdeg]
  have hexp : (D : ℤ) - ((D + k : ℕ) : ℤ) = -(k : ℤ) := by omega
  rw [hexp]; by_cases hξ : ξ ∈ circulantBlock F D k f <;> simp [Set.indicator, hξ]
/-- Real-valued Fourier transform $q^{-k} r_{\mathcal{F}}(\xi)$ of $\Phi$. -/
noncomputable def coveringMultFourierReal (D k : ℕ) (cF : Finset F[X])
    (ξ : Polynomial.degreeLT F (D + k)) : ℝ :=
  (Fintype.card F : ℝ) ^ (-(k : ℤ)) * (blockIncidence F D k cF ξ : ℝ)
lemma coveringMultFourierReal_def (D k : ℕ) (cF : Finset F[X])
    (ξ : Polynomial.degreeLT F (D + k)) :
    coveringMultFourierReal F D k cF ξ =
      (Fintype.card F : ℝ) ^ (-(k : ℤ)) * (blockIncidence F D k cF ξ : ℝ) := by rfl
/-- Exact complex Fourier identity $\widehat{\Phi}(\xi) = q^{-k} r_{\mathcal{F}}(\xi)$. -/
theorem coeffFourier_coveringMult {D k : ℕ} {cF : Finset F[X]}
    (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (ξ : Polynomial.degreeLT F (D + k)) :
    coeffFourier F (fun x ↦ (coveringMult F D k cF x : ℂ)) ξ =
      (coveringMultFourierReal F D k cF ξ : ℂ) := by
  classical
  have hfun : (fun x : Polynomial.degreeLT F (D + k) ↦ (coveringMult F D k cF x : ℂ)) =
      fun x ↦ ∑ f ∈ cF,
        (circulantKernel F D k f : Set (Polynomial.degreeLT F (D + k))).indicator
          (fun _ ↦ (1 : ℂ)) x := by
    ext x; rw [coveringMult_eq_sum_indicator, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hx : x ∈ circulantKernel F D k f <;> simp [Set.indicator, hx]
  rw [hfun, coeffFourier_apply]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ f ∈ cF, (Fintype.card (Polynomial.degreeLT F (D + k)) : ℂ)⁻¹ *
      ∑ x : Polynomial.degreeLT F (D + k),
        (circulantKernel F D k f : Set (Polynomial.degreeLT F (D + k))).indicator
          (fun _ ↦ (1 : ℂ)) x * starRingEnd ℂ (canonicalAddChar F (coeffPairing F (D + k) ξ x)) =
      (Fintype.card F : ℂ) ^ (-(k : ℤ)) *
        (circulantBlock F D k f : Set (Polynomial.degreeLT F (D + k))).indicator
          (fun _ ↦ (1 : ℂ)) ξ :=
    fun f hf ↦ coeffFourier_indicator_circulantKernel F (hne f hf) (hdeg f hf) ξ
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hinc : (∑ f ∈ cF,
      (circulantBlock F D k f : Set (Polynomial.degreeLT F (D + k))).indicator
        (fun _ ↦ (1 : ℂ)) ξ) = (blockIncidence F D k cF ξ : ℂ) := by
    rw [blockIncidence, Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hξ : ξ ∈ circulantBlock F D k f <;> simp [Set.indicator, hξ]
  rw [hinc, coveringMultFourierReal_def]; push_cast; rfl
/-- Nonnegativity $\widehat{\Phi}(\xi) \ge 0$. -/
theorem coveringMultFourierReal_nonneg (D k : ℕ) (cF : Finset F[X])
    (ξ : Polynomial.degreeLT F (D + k)) : 0 ≤ coveringMultFourierReal F D k cF ξ := by
  rw [coveringMultFourierReal_def]
  exact mul_nonneg (zpow_nonneg (card_real_pos F).le _) (Nat.cast_nonneg _)
/-- Fourier quantization: if $\widehat{\Phi}(\xi) > 0$, then $\widehat{\Phi}(\xi) \ge q^{-k}$. -/
theorem zpow_neg_le_coveringMultFourierReal_of_pos {D k : ℕ} {cF : Finset F[X]}
    {ξ : Polynomial.degreeLT F (D + k)} (hpos : 0 < coveringMultFourierReal F D k cF ξ) :
    (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ coveringMultFourierReal F D k cF ξ := by
  rw [coveringMultFourierReal_def] at hpos ⊢
  have hqk : 0 < (Fintype.card F : ℝ) ^ (-(k : ℤ)) := zpow_pos (card_real_pos F) _
  have hinc1 : 1 ≤ blockIncidence F D k cF ξ := by
    exact_mod_cast pos_of_mul_pos_right hpos hqk.le
  exact le_mul_of_one_le_right hqk.le (by exact_mod_cast hinc1)
/-- $\ell^1$-to-$\ell^2$ quantization bound $\widehat{\Phi}(\xi) \le q^k \widehat{\Phi}(\xi)^2$. -/
theorem coveringMultFourierReal_le_pow_mul_sq (D k : ℕ) (cF : Finset F[X])
    (ξ : Polynomial.degreeLT F (D + k)) :
    coveringMultFourierReal F D k cF ξ ≤
      (Fintype.card F : ℝ) ^ k * coveringMultFourierReal F D k cF ξ ^ 2 := by
  rcases (coveringMultFourierReal_nonneg F D k cF ξ).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hq := zpow_neg_le_coveringMultFourierReal_of_pos F hpos
    have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ k * coveringMultFourierReal F D k cF ξ := by
      have hmul := mul_le_mul_of_nonneg_left hq (pow_nonneg (card_real_pos F).le k)
      rwa [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero k (card_real_pos F).ne')] at hmul
    nlinarith
@[simp, grind =] theorem coveringMultFourierReal_neg (D k : ℕ) (cF : Finset F[X])
    (ξ : Polynomial.degreeLT F (D + k)) :
    coveringMultFourierReal F D k cF (-ξ) = coveringMultFourierReal F D k cF ξ := by
  rw [coveringMultFourierReal_def, blockIncidence_neg, ← coveringMultFourierReal_def]
@[simp, grind =] theorem coveringMultFourierReal_zero (D k : ℕ) (cF : Finset F[X]) :
    coveringMultFourierReal F D k cF 0 = cF.card * (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
  rw [coveringMultFourierReal_def, blockIncidence_zero, mul_comm]
/-- Lower bound $\widehat{\Phi}(\xi) \ge q^{-k}$ whenever $\xi \in U_f$ for some $f \in
\mathcal{F}$. -/
theorem zpow_neg_le_coveringMultFourierReal_of_mem {D k : ℕ} {cF : Finset F[X]} {f : F[X]}
    (hf : f ∈ cF) {ξ : Polynomial.degreeLT F (D + k)} (hξ : ξ ∈ circulantBlock F D k f) :
    (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ coveringMultFourierReal F D k cF ξ := by
  refine zpow_neg_le_coveringMultFourierReal_of_pos F ?_
  rw [coveringMultFourierReal_def]
  exact mul_pos (zpow_pos (card_real_pos F) _)
    (Nat.cast_pos.mpr ((blockIncidence_pos_iff F).mpr ⟨f, hf, hξ⟩))
/-- Exact Fourier support $\{ \xi \mid \widehat{\Phi}(\xi) \neq 0 \} =
\bigcup_{f \in \mathcal{F}} U_f$. -/
theorem setOf_coveringMultFourierReal_ne_zero (D k : ℕ) (cF : Finset F[X]) :
    {ξ | coveringMultFourierReal F D k cF ξ ≠ 0} =
      ⋃ f ∈ cF, (circulantBlock F D k f : Set (Polynomial.degreeLT F (D + k))) := by
  ext ξ
  rw [Set.mem_ofPred_eq, coveringMultFourierReal_def,
    mul_ne_zero_iff_left (zpow_ne_zero _ (card_real_pos F).ne'), Nat.cast_ne_zero,
    ← pos_iff_ne_zero, blockIncidence_pos_iff]
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]

end FourierSupport

end Papers.arxiv_2608_18818
